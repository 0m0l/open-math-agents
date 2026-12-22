import OMAStatements.S_mo_258842
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Adapted from merged reduction mo-258842.R2.
namespace OMA.R_mo_258842_R2
open Set Function Cardinal Ordinal OMA.S_mo_258842
open scoped Cardinal
private abbrev M := MeasurableSpace.generateFrom rectangles
private theorem rectangle (A B:Set ℝ) : @MeasurableSet _ M (A×ˢB) :=
  MeasurableSpace.measurableSet_generateFrom ⟨A,B,rfl⟩
private theorem axis (f:ℝ→ℝ) : @Measurable _ _ M _ (fun q:ℝ×ℝ=>f q.1) := by
  intro S _
  convert rectangle (f ⁻¹' S) univ using 1
  ext p
  simp
private theorem axis' (f:ℝ→ℝ) : @Measurable _ _ M _ (fun q:ℝ×ℝ=>f q.2) := by
  intro S _
  convert rectangle univ (f ⁻¹' S) using 1
  ext p
  simp

/-- Countable vertical sections suffice. A row is enumerated with arbitrary
choices of functions, since every subset of the first factor is a generator. -/
theorem countable_rows {S:Set (ℝ×ℝ)} (rows:∀x:ℝ,({y|(x,y)∈S}:Set ℝ).Countable) :
    @MeasurableSet _ M S := by
  classical
  let : MeasurableSpace (ℝ×ℝ) := M
  let f (x:ℝ) := Set.enumerateCountable (rows x) 0
  let accept (i:ℕ) : Set ℝ := {x | (x,f x i)∈S}
  have eq : S=⋃ i:ℕ,((accept i)×ˢ(univ:Set ℝ)) ∩ {q | f q.1 i=q.2} := by
    ext ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨i,hi⟩ := Set.subset_range_enumerate (rows x) (0:ℝ) h
      exact mem_iUnion.mpr ⟨i,⟨⟨hi ▸ h,mem_univ _⟩,hi⟩⟩
    · intro h
      obtain ⟨i,⟨hi,_⟩,e⟩ := mem_iUnion.mp h
      change f x i = y at e
      change (x,f x i)∈S at hi
      simpa only [e] using hi
  rw [eq]
  exact MeasurableSet.iUnion fun i=>(rectangle _ _).inter (measurableSet_eq_fun (axis (fun x=>f x i)) (axis' id))
private theorem swap : @Measurable _ _ M M Prod.swap := by
  let : MeasurableSpace (ℝ×ℝ) := M
  apply measurable_generateFrom
  rintro _ ⟨A,B,rfl⟩
  simpa only [Set.preimage_swap_prod] using rectangle B A

/-- A union of a relation having countable rows and one having countable
columns belongs to the abstract rectangle sigma-algebra. -/
theorem countable_orientation {S A B:Set (ℝ×ℝ)} (cover:S=A∪B)
    (rows:∀ x:ℝ,({y|(x,y)∈A}:Set ℝ).Countable)
    (cols:∀ y:ℝ,({x|(x,y)∈B}:Set ℝ).Countable) : @MeasurableSet _ M S := by
  rw [cover]
  exact (countable_rows rows).union (swap (countable_rows (S:=Prod.swap ⁻¹' B) cols))

/-- All subsets supported on a square of cardinality at most aleph-one
are rectangle measurable, without any recoding assumption. -/
theorem small_square (X:Set ℝ) (size:Cardinal.mk X≤ℵ₁) (S:Set (ℝ×ℝ)) (sub:S⊆X×ˢX) :
    @MeasurableSet _ M S := by
  classical
  let O := (ℵ₁:Cardinal.{0}).ord.ToType
  have card : Cardinal.mk O=ℵ₁ := (Cardinal.mk_toType _).trans (Cardinal.card_ord _)
  obtain ⟨f:X ↪ O⟩ := (Cardinal.le_def _ _).mp (size.trans card.ge)
  have lower (a:O) : (Iio a).Countable := by
    apply Cardinal.le_aleph0_iff_set_countable.mp
    apply Cardinal.lt_aleph_one_iff.mp
    simpa [O] using (Cardinal.mk_Iio_lt a (by simp [O]))
  have down (a:O) : ({x:ℝ|∃h:x∈X,f ⟨x,h⟩≤a}:Set ℝ).Countable := by
    have count : (Iic a).Countable := by rw [←Iio_union_right]; exact (lower a).union (Set.countable_singleton a)
    exact ((count.preimage (f.injective)).image Subtype.val).mono (by rintro x ⟨h,le⟩;exact ⟨⟨x,h⟩,le,rfl⟩)
  let A : Set (ℝ×ℝ) := {p | ∃ x:X,∃ y:X,p=(x.val,y.val) ∧ p∈S ∧ f y≤f x}
  let B := S \ A
  apply countable_orientation (A:=A) (B:=B)
  · ext p
    have incl (h:p∈A) : p∈S := by obtain ⟨_,_,_,h,_⟩ := h;exact h
    change p∈S ↔ p∈A ∨ p∈S ∧ p∉A
    tauto
  · intro x
    by_cases hx:x∈X
    · apply (down (f ⟨x,hx⟩)).mono
      rintro y ⟨a,b,eq,_,le⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨b.property,le⟩
    · apply (Set.countable_empty : (∅:Set ℝ).Countable).mono
      rintro y ⟨a,b,eq,_,_⟩
      have e : x=a.val := congrArg Prod.fst eq
      exact (hx (e ▸ a.property)).elim
  · intro y
    by_cases hy:y∈X
    · apply (down (f ⟨y,hy⟩)).mono
      rintro x ⟨h,notA⟩
      have hx := (sub h).1
      refine ⟨hx,le_of_not_ge (fun no=>notA ⟨⟨x,hx⟩,⟨y,hy⟩,rfl,h,no⟩)⟩
    · apply (Set.countable_empty : (∅:Set ℝ).Countable).mono
      rintro x ⟨h,_⟩;exact (hy (sub h).2).elim

/-- Orient a relation on an infinite square into two pieces whose fibers,
read in opposite directions, have cardinality strictly below the square's side. -/
theorem thin_pieces (X : Set ℝ) (inf : ℵ₀ ≤ #X) (S : Set (ℝ × ℝ)) (sub : S ⊆ X ×ˢ X) :
    ∃ A B : Set (ℝ × ℝ), S = A ∪ (Prod.swap ⁻¹' B) ∧
      (A ⊆ X ×ˢ X ∧ ∀ x : ℝ, #({y | (x,y) ∈ A} : Set ℝ) < #X) ∧
      (B ⊆ X ×ˢ X ∧ ∀ x : ℝ, #({y | (x,y) ∈ B} : Set ℝ) < #X) := by
  classical
  let O := (Cardinal.mk X).ord.ToType
  have card : #O = #X := Cardinal.mk_ord_toType _
  obtain ⟨rank : X ↪ O⟩ := (Cardinal.le_def _ _).mp card.ge
  have initial (a : O) : #(Iic a) < #X := by
    rw [← Iio_union_right]
    apply (Cardinal.mk_union_le _ _).trans_lt
    apply Cardinal.add_lt_of_lt inf
    · simpa [O] using (Cardinal.mk_Iio_lt a (by simp [O]))
    · rw [Cardinal.mk_singleton]
      exact one_lt_aleph0.trans_le inf
  let lower : Set (ℝ × ℝ) := {p | ∃ x y : X, p = (x.val,y.val) ∧ rank y ≤ rank x}
  have small (x : ℝ) : #({y | (x,y) ∈ lower} : Set ℝ) < #X := by
    by_cases h : x ∈ X
    · have tag (y : {y | (x,y) ∈ lower}) : ∃ b : X, y.val = b.val ∧ rank b ≤ rank ⟨x,h⟩ := by
        obtain ⟨a,b,eq,le⟩ := y.property
        obtain ⟨e₁,e₂⟩ := Prod.mk.inj eq
        have e : a = ⟨x,h⟩ := Subtype.ext e₁.symm
        exact ⟨b,e₂,e ▸ le⟩
      let embed (y : {y | (x,y) ∈ lower}) : Iic (rank ⟨x,h⟩) :=
        ⟨rank (tag y).choose,(tag y).choose_spec.2⟩
      apply lt_of_le_of_lt _ (initial (rank ⟨x,h⟩))
      apply Cardinal.mk_le_of_injective (f := embed)
      intro y z eq
      have e := rank.injective (congrArg Subtype.val eq)
      exact Subtype.ext ((tag y).choose_spec.1.trans ((congrArg Subtype.val e).trans (tag z).choose_spec.1.symm))
    · have empty : ({y | (x,y) ∈ lower} : Set ℝ) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro y ⟨a,b,eq,_⟩
        have e : x=a.val := congrArg Prod.fst eq
        exact h (e ▸ a.property)
      rw [empty,Cardinal.mk_eq_zero]
      exact aleph0_pos.trans_le inf
  refine ⟨S ∩ lower, (Prod.swap ⁻¹' S) ∩ lower, ?_, ?_, ?_⟩
  · ext ⟨x,y⟩
    change (x,y)∈S ↔ ((x,y)∈S ∧ (x,y)∈lower) ∨ ((x,y)∈S ∧ (y,x)∈lower)
    constructor
    · intro h
      let a : X := ⟨x,(sub h).1⟩
      let b : X := ⟨y,(sub h).2⟩
      rcases le_total (rank b) (rank a) with le | le
      · exact Or.inl ⟨h,a,b,rfl,le⟩
      · exact Or.inr ⟨h,b,a,rfl,le⟩
    · rintro (h|h) <;> exact h.1
  · exact ⟨fun _ h => sub h.1, fun x => (Cardinal.mk_le_mk_of_subset (fun _ h => h.2)).trans_lt (small x)⟩
  · refine ⟨fun p h => ⟨(sub h.1).2,(sub h.1).1⟩,fun x => ?_⟩
    exact (Cardinal.mk_le_mk_of_subset (fun _ h => h.2)).trans_lt (small x)

/-- Countable covers by smaller sides suffice, even if the cover is not nested. -/
theorem covered_square (X : Set ℝ) (inf : ℵ₀ ≤ #X)
    (smaller : ∀ Y : Set ℝ, #Y < #X → ∀ T : Set (ℝ × ℝ), T ⊆ Y ×ˢ Y → @MeasurableSet _ M T)
    (F : ℕ → Set ℝ) (size : ∀ i, #(F i) < #X) (cover : X ⊆ ⋃ i, F i)
    (S : Set (ℝ × ℝ)) (sub : S ⊆ X ×ˢ X) : @MeasurableSet _ M S := by
  let : MeasurableSpace (ℝ × ℝ) := M
  have eq : S = ⋃ i : ℕ, ⋃ j : ℕ, S ∩ (F i ×ˢ F j) := by
    ext ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp (cover (sub h).1)
      obtain ⟨j,hj⟩ := mem_iUnion.mp (cover (sub h).2)
      exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,h,hi,hj⟩⟩
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      obtain ⟨j,hj⟩ := mem_iUnion.mp hi
      exact hj.1
  rw [eq]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => ?_
  apply smaller (F i ∪ F j) ((Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt inf (size i) (size j)))
  exact fun _ h => ⟨Or.inl h.2.1,Or.inr h.2.2⟩


/-- The continuum-hypothesis case requires no hypothesis on real families. -/
theorem under_CH (ch : Cardinal.mk ℝ ≤ ℵ₁) : AllSetsGeneratedByRectangles := by
  intro S
  apply small_square univ (by simpa only [Cardinal.mk_univ] using ch) S
  exact fun _ _ => ⟨trivial,trivial⟩

/-- Successor-cardinal case for a minimal obstruction with small vertical sections. -/
def H1 : Prop :=
  AllContinuumFamiliesCountablyGenerated → ∀ X : Set ℝ, ℵ₁ < #X →
  (∃ μ : Cardinal.{0}, #X = Order.succ μ) →
  (∀ Y : Set ℝ, #Y < #X → ∀ T : Set (ℝ × ℝ), T ⊆ Y ×ˢ Y →
    @MeasurableSet _ (MeasurableSpace.generateFrom rectangles) T) →
  ∀ S : Set (ℝ × ℝ), S ⊆ X ×ˢ X → (∀ x : ℝ, #({y | (x,y) ∈ S} : Set ℝ) < #X) →
    @MeasurableSet _ (MeasurableSpace.generateFrom rectangles) S

/-- Limit-cardinal case. The side cannot be covered by countably many smaller sides. -/
def H2 : Prop :=
  AllContinuumFamiliesCountablyGenerated → ∀ X : Set ℝ, ℵ₁ < #X →
  (∀ μ : Cardinal.{0}, #X ≠ Order.succ μ) →
  (∀ F : ℕ → Set ℝ, (∀ i, #(F i) < #X) → ¬ X ⊆ ⋃ i, F i) →
  (∀ Y : Set ℝ, #Y < #X → ∀ T : Set (ℝ × ℝ), T ⊆ Y ×ˢ Y →
    @MeasurableSet _ (MeasurableSpace.generateFrom rectangles) T) →
  ∀ S : Set (ℝ × ℝ), S ⊆ X ×ˢ X → (∀ x : ℝ, #({y | (x,y) ∈ S} : Set ℝ) < #X) →
    @MeasurableSet _ (MeasurableSpace.generateFrom rectangles) S

theorem main : H1 → H2 → type_of% @OMA.S_mo_258842.main := by
  classical
  intro successor limitSide source plane
  let good (κ : Cardinal.{0}) := ∀ X : Set ℝ, #X = κ →
    ∀ S : Set (ℝ × ℝ), S ⊆ X ×ˢ X → @MeasurableSet _ M S
  have all (κ : Cardinal.{0}) : good κ := by
    apply (wellFounded_lt (α := Cardinal.{0})).induction (C := good) κ
    intro κ ih X size S sub
    by_cases small : #X ≤ ℵ₁
    · exact small_square X small S sub
    have large := lt_of_not_ge small
    have inf : ℵ₀ ≤ #X := (Cardinal.aleph0_lt_aleph_one.trans large).le
    have smaller (Y : Set ℝ) (h : #Y < #X) := ih (#Y) (h.trans_eq size) Y rfl
    by_cases covered : ∃ F : ℕ → Set ℝ, (∀ i, #(F i) < #X) ∧ X ⊆ ⋃ i, F i
    · obtain ⟨F,hF,cover⟩ := covered
      exact covered_square X inf smaller F hF cover S sub
    obtain ⟨A,B,eq,⟨a,rowsA⟩,⟨b,rowsB⟩⟩ := thin_pieces X inf S sub
    have handle : ∀ T : Set (ℝ × ℝ), T ⊆ X ×ˢ X →
        (∀ x : ℝ, #({y | (x,y) ∈ T} : Set ℝ) < #X) → @MeasurableSet _ M T := by
      by_cases succSide : ∃ μ : Cardinal.{0}, #X = Order.succ μ
      · exact successor source X large succSide smaller
      · exact limitSide source X large (fun μ e => succSide ⟨μ,e⟩)
          (fun F hF cover => covered ⟨F,hF,cover⟩) smaller
    rw [eq]
    exact (handle A a rowsA).union (swap (handle B b rowsB))
  exact all _ univ rfl plane (fun _ _ => ⟨trivial,trivial⟩)

end OMA.R_mo_258842_R2

-- Adapted from proofs/mo-258842.R2.H1.lean.
namespace Child0

open Set Function Cardinal Ordinal OMA.S_mo_258842
open scoped Cardinal

namespace OMA.R_mo_258842_R2

private abbrev rectSpace := MeasurableSpace.generateFrom rectangles

private def rightRectangles (D : Set (Set ℝ)) : Set (Set (ℝ × ℝ)) :=
  {s | ∃ A B : Set ℝ, B ∈ D ∧ s = A ×ˢ B}

private theorem rightRectangles_mono {D E : Set (Set ℝ)} (h : D ⊆ E) :
    rightRectangles D ⊆ rightRectangles E := by
  rintro s ⟨A, B, hB, rfl⟩
  exact ⟨A, B, h hB, rfl⟩

private theorem countable_right_support {T : Set (ℝ × ℝ)}
    (h : @MeasurableSet _ rectSpace T) :
    ∃ D : Set (Set ℝ), D.Countable ∧
      @MeasurableSet _ (MeasurableSpace.generateFrom (rightRectangles D)) T := by
  change MeasurableSpace.GenerateMeasurable rectangles T at h
  induction h with
  | basic s hs =>
      obtain ⟨A, B, rfl⟩ := hs
      exact ⟨{B}, Set.countable_singleton B,
        MeasurableSpace.measurableSet_generateFrom ⟨A, B, by simp, rfl⟩⟩
  | empty =>
      exact ⟨∅, Set.countable_empty, MeasurableSpace.GenerateMeasurable.empty⟩
  | compl s _ ih =>
      obtain ⟨D, hD, hs⟩ := ih
      exact ⟨D, hD, hs.compl⟩
  | iUnion f _ ih =>
      choose D hD hf using ih
      refine ⟨⋃ n, D n, Set.countable_iUnion hD, MeasurableSet.iUnion fun n => ?_⟩
      exact MeasurableSpace.generateFrom_mono
        (rightRectangles_mono (Set.subset_iUnion D n)) _ (hf n)

/-- Each stage allows complements and countable unions from earlier stages,
as well as the original generators and the empty set. -/
private def sectionStage (C : Set (Set ℝ)) (a : Ordinal.{0}) : Set (Set ℝ) :=
  {s | s = ∅ ∨ s ∈ C ∨ (∃ b, ∃ _h : b < a, sᶜ ∈ sectionStage C b) ∨
    ∃ f : ℕ → Set ℝ, s = (⋃ n, f n) ∧ ∀ n, ∃ b, ∃ _h : b < a, f n ∈ sectionStage C b}
termination_by a
decreasing_by all_goals assumption

private theorem empty_sectionStage (C : Set (Set ℝ)) (a : Ordinal.{0}) :
    ∅ ∈ sectionStage C a := by
  rw [sectionStage]
  exact Or.inl rfl

private theorem countable_bound {ι : Type} (hc : #ι < ℵ₁) {f : ι → Ordinal.{0}}
    (hf : ∀ i, f i < (ℵ₁ : Cardinal).ord) :
    ∃ a < (ℵ₁ : Cardinal).ord, ∀ i, f i < a := by
  refine ⟨⨆ i, f i + 1, Ordinal.iSup_add_one_lt_of_lt_cof ?_ hf, ?_⟩
  · simpa only [Cardinal.isRegular_aleph_one.cof_ord] using hc
  · intro i
    exact Ordinal.lt_iSup_add_one f i

/-- The predicate of having all rows at one countable stage is closed under
the σ-algebra operations. -/
private theorem bounded_sections {C : Set (Set ℝ)} {T : Set (ℝ × ℝ)}
    (hT : @MeasurableSet _ (MeasurableSpace.generateFrom
      (rightRectangles {B | @MeasurableSet ℝ (MeasurableSpace.generateFrom C) B})) T) :
    ∃ a < (ℵ₁ : Cardinal).ord, ∀ x : ℝ, {y | (x, y) ∈ T} ∈ sectionStage C a := by
  classical
  have hzero : (0 : Ordinal) < (ℵ₁ : Cardinal).ord :=
    Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans Cardinal.aleph0_lt_aleph_one)
  have unary (B : Set ℝ) (hB : @MeasurableSet ℝ (MeasurableSpace.generateFrom C) B) :
      ∃ a < (ℵ₁ : Cardinal).ord, B ∈ sectionStage C a := by
    change MeasurableSpace.GenerateMeasurable C B at hB
    induction hB with
    | basic s hs =>
        refine ⟨0, hzero, ?_⟩
        rw [sectionStage]
        exact Or.inr (Or.inl hs)
    | empty => exact ⟨0, hzero, empty_sectionStage C 0⟩
    | compl s _ ih =>
        obtain ⟨b, hb, hs⟩ := ih
        obtain ⟨a, ha, hba⟩ := countable_bound (ι := Unit)
          (f := fun _ => b) (by simp) (fun _ => hb)
        refine ⟨a, ha, ?_⟩
        rw [sectionStage]
        exact Or.inr (Or.inr (Or.inl ⟨b, hba (), by simpa only [compl_compl] using hs⟩))
    | iUnion f _ ih =>
        choose b hb hf using ih
        obtain ⟨a, ha, hba⟩ := countable_bound (by simp) hb
        refine ⟨a, ha, ?_⟩
        rw [sectionStage]
        exact Or.inr (Or.inr (Or.inr ⟨f, rfl, fun n => ⟨b n, hba n, hf n⟩⟩))
  change MeasurableSpace.GenerateMeasurable _ T at hT
  induction hT with
  | basic T hT =>
      obtain ⟨A, B, hB, rfl⟩ := hT
      obtain ⟨a, ha, hBa⟩ := unary B hB
      refine ⟨a, ha, fun x => ?_⟩
      by_cases hx : x ∈ A
      · have he : {y | (x, y) ∈ A ×ˢ B} = B := by ext y; simp [hx]
        rw [he]
        exact hBa
      · have he : {y | (x, y) ∈ A ×ˢ B} = ∅ := by ext y; simp [hx]
        rw [he]
        exact empty_sectionStage C a
  | empty => exact ⟨0, hzero, fun _ => empty_sectionStage C 0⟩
  | compl T _ ih =>
      obtain ⟨b, hb, hTb⟩ := ih
      obtain ⟨a, ha, hba⟩ := countable_bound (ι := Unit)
        (f := fun _ => b) (by simp) (fun _ => hb)
      refine ⟨a, ha, fun x => ?_⟩
      rw [sectionStage]
      refine Or.inr (Or.inr (Or.inl ⟨b, hba (), ?_⟩))
      have he : {y | (x, y) ∈ Tᶜ}ᶜ = {y | (x, y) ∈ T} := by ext y; simp
      rw [he]
      exact hTb x
  | iUnion f _ ih =>
      choose b hb hf using ih
      obtain ⟨a, ha, hba⟩ := countable_bound (by simp) hb
      refine ⟨a, ha, fun x => ?_⟩
      rw [sectionStage]
      refine Or.inr (Or.inr (Or.inr ⟨fun n => {y | (x, y) ∈ f n}, ?_,
        fun n => ⟨b n, hba n, hf n x⟩⟩))
      ext y
      simp

private theorem rect_measurable (A B : Set ℝ) : @MeasurableSet _ rectSpace (A ×ˢ B) :=
  MeasurableSpace.measurableSet_generateFrom ⟨A, B, rfl⟩

private def assemble (g : ℝ → Set ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ g p.1}

/-- A family of sections at a common countable stage can be assembled
using countably many rectangles and σ-algebra operations. -/
private theorem measurable_assemble {C : Set (Set ℝ)} (hC : C.Countable)
    (a : Ordinal.{0}) (ha : a < (ℵ₁ : Cardinal).ord) (g : ℝ → Set ℝ)
    (hg : ∀ x, g x ∈ sectionStage C a) : @MeasurableSet _ rectSpace (assemble g) := by
  classical
  let : MeasurableSpace (ℝ × ℝ) := rectSpace
  let : Countable C := hC.to_subtype
  induction a using WellFoundedLT.induction generalizing g with
  | ind a ih =>
    have : Countable a.ToType := Cardinal.mk_le_aleph0_iff.mp (by
      rw [Cardinal.mk_toType]
      exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_ord.mp ha))
    have : Countable (Iio a) := by
      have h : Countable (Iio (typeLT a.ToType)) :=
        (Ordinal.enum (α := a.ToType) (· < ·)).injective.countable
      rwa [Ordinal.type_toType] at h
    have lower (f : ℝ → Set ℝ)
        (hf : ∀ x, f x ≠ ∅ → ∃ b, b < a ∧ f x ∈ sectionStage C b) :
        MeasurableSet (assemble f) := by
      let slice (b : Iio a) (x : ℝ) : Set ℝ :=
        if f x ∈ sectionStage C b.val then f x else ∅
      have hs (b : Iio a) : ∀ x, slice b x ∈ sectionStage C b.val := by
        intro x
        by_cases hx : f x ∈ sectionStage C b.val
        · simp [slice, hx]
        · simpa [slice, hx] using empty_sectionStage C b.val
      have he : assemble f = ⋃ b : Iio a, assemble (slice b) := by
        ext ⟨x, y⟩
        simp only [assemble, mem_ofPred_eq, mem_iUnion]
        constructor
        · intro h
          obtain ⟨b, hb, hfb⟩ := hf x (Set.nonempty_iff_ne_empty.mp ⟨y, h⟩)
          exact ⟨⟨b, hb⟩, by simpa [slice, hfb] using h⟩
        · rintro ⟨b, h⟩
          by_cases hx : f x ∈ sectionStage C b.val
          · simpa only [slice, if_pos hx] using h
          · simp [slice, hx] at h
      rw [he]
      exact MeasurableSet.iUnion fun b => ih b.val b.property (b.property.trans ha) _ (hs b)
    let base : Set (ℝ × ℝ) := ⋃ B : C, {x | g x = B.val} ×ˢ B.val
    have hbase : MeasurableSet base := MeasurableSet.iUnion fun _ => rect_measurable _ _
    let complRows : Set ℝ := {x | ∃ b, b < a ∧ (g x)ᶜ ∈ sectionStage C b}
    let negated (x : ℝ) := if x ∈ complRows then (g x)ᶜ else ∅
    have hneg : MeasurableSet (assemble negated) := by
      apply lower
      intro x hx
      by_cases h : x ∈ complRows
      · change ∃ b, b < a ∧ (if x ∈ complRows then (g x)ᶜ else ∅) ∈ sectionStage C b
        rw [if_pos h]
        exact h
      · exact (hx (if_neg h)).elim
    let unionRows : Set ℝ := {x | ∃ f : ℕ → Set ℝ,
      g x = (⋃ n, f n) ∧ ∀ n, ∃ b, b < a ∧ f n ∈ sectionStage C b}
    let parts (x : ℝ) (n : ℕ) : Set ℝ :=
      if hx : x ∈ unionRows then hx.choose n else ∅
    have hp (x : ℝ) (hx : x ∈ unionRows) :
        g x = (⋃ n, parts x n) ∧ ∀ n, ∃ b, b < a ∧ parts x n ∈ sectionStage C b := by
      simpa only [parts, dif_pos hx] using hx.choose_spec
    have hparts (n : ℕ) : MeasurableSet (assemble fun x => parts x n) := by
      apply lower
      intro x hx
      by_cases h : x ∈ unionRows
      · exact (hp x h).2 n
      · exact (hx (dif_neg h)).elim
    have he : assemble g = base ∪ ((complRows ×ˢ (univ : Set ℝ)) ∩ (assemble negated)ᶜ) ∪
        ⋃ n, assemble (fun x => parts x n) := by
      ext ⟨x, y⟩
      change y ∈ g x ↔ ((x, y) ∈ base ∨
        (x ∈ complRows ∧ y ∈ (univ : Set ℝ)) ∧ y ∉ negated x) ∨
        (x, y) ∈ ⋃ n, assemble (fun x => parts x n)
      constructor
      · intro hy
        have hx := hg x
        rw [sectionStage] at hx
        rcases hx with hempty | hgen | ⟨b, hb, hcompl⟩ | ⟨f, hf, hstages⟩
        · simp [hempty] at hy
        · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨g x, hgen⟩, rfl, hy⟩))
        · have h : x ∈ complRows := ⟨b, hb, hcompl⟩
          exact Or.inl (Or.inr ⟨⟨h, mem_univ _⟩, by simpa [negated, h] using hy⟩)
        · have h : x ∈ unionRows := ⟨f, hf, by simpa only [exists_prop] using hstages⟩
          rw [(hp x h).1] at hy
          obtain ⟨n, hn⟩ := mem_iUnion.mp hy
          exact Or.inr (mem_iUnion.mpr ⟨n, hn⟩)
      · rintro ((hb | ⟨⟨hc, _⟩, hn⟩) | hu)
        · obtain ⟨B, hB, hy⟩ := mem_iUnion.mp hb
          rwa [hB]
        · simpa [negated, hc] using hn
        · obtain ⟨n, hn⟩ := mem_iUnion.mp hu
          by_cases hx : x ∈ unionRows
          · rw [(hp x hx).1]
            exact mem_iUnion.mpr ⟨n, hn⟩
          · change y ∈ parts x n at hn
            simp [parts, hx] at hn
    rw [he]
    exact (hbase.union ((rect_measurable _ _).inter hneg.compl)).union
      (MeasurableSet.iUnion hparts)

/-- The countable generation hypothesis extends to families of size at most
the continuum by adjoining all singletons. -/
private theorem generate_small_family (source : AllContinuumFamiliesCountablyGenerated)
    (D : Set (Set ℝ)) (hD : #D ≤ #ℝ) :
    ∃ C : Set (Set ℝ), C.Countable ∧
      ∀ B ∈ D, @MeasurableSet ℝ (MeasurableSpace.generateFrom C) B := by
  let single : ℝ → Set ℝ := fun x => {x}
  let F := D ∪ range single
  have hs : #(range single) = #ℝ := Cardinal.mk_range_eq single fun _ _ h =>
    Set.singleton_injective h
  have hinf : ℵ₀ ≤ #ℝ := Cardinal.aleph0_le_mk ℝ
  have hF : #F = #ℝ := by
    apply le_antisymm
    · calc
        #F ≤ #D + #(range single) := Cardinal.mk_union_le _ _
        _ ≤ #ℝ + #ℝ := add_le_add hD hs.le
        _ = #ℝ := Cardinal.add_eq_left hinf le_rfl
    · rw [← hs]
      exact Cardinal.mk_le_mk_of_subset Set.subset_union_right
  obtain ⟨C, hC, hgen⟩ := source F (Cardinal.eq.mp hF)
  exact ⟨C, hC, fun B hB => hgen B (Or.inl hB)⟩

end OMA.R_mo_258842_R2

open OMA.R_mo_258842_R2

theorem result : OMA.R_mo_258842_R2.H1 := by
  classical
  intro source X large hsucc smaller S support rows
  let κ : Cardinal.{0} := #X
  have hinf : ℵ₀ ≤ κ := (Cardinal.aleph0_lt_aleph_one.trans large).le
  have hreg : κ.IsRegular := by
    obtain ⟨μ, hμ⟩ := hsucc
    have hμ' : κ = Order.succ μ := hμ
    rw [hμ']
    exact Cardinal.isRegular_succ
      (Order.le_of_lt_succ (Cardinal.aleph0_lt_aleph_one.trans (hμ' ▸ large)))
  let O := κ.ord.ToType
  have hO : #O = κ := Cardinal.mk_ord_toType κ
  obtain ⟨rank : X ↪ O⟩ := (Cardinal.le_def _ _).mp hO.ge
  have smallIio (i : O) : #(Iio i) < κ := by
    exact (Cardinal.mk_Iio_lt i (by rw [hO]; exact (Ordinal.type_toType _).symm)).trans_eq hO
  have smallIic (i : O) : #(Iic i) < κ := by
    rw [← Iio_union_right]
    exact (Cardinal.mk_union_le _ _).trans_lt
      (Cardinal.add_lt_of_lt hinf (smallIio i)
        (by rw [Cardinal.mk_singleton]; exact Cardinal.one_lt_aleph0.trans_le hinf))
  let Y (i : O) : Set ℝ := {x | ∃ hx : x ∈ X, rank ⟨x, hx⟩ < i}
  have smallY (i : O) : #(Y i) < κ := by
    let tag (x : Y i) : Iio i := ⟨rank ⟨x.val, x.property.choose⟩, x.property.choose_spec⟩
    apply (Cardinal.mk_le_of_injective (f := tag) ?_).trans_lt (smallIio i)
    intro x y h
    exact Subtype.ext (congrArg (Subtype.val : X → ℝ) (rank.injective (congrArg Subtype.val h)))
  let T (i : O) := S ∩ (Y i ×ˢ Y i)
  have hT (i : O) : @MeasurableSet _ rectSpace (T i) :=
    smaller (Y i) (smallY i) (T i) Set.inter_subset_right
  choose D hD hgen using fun i => countable_right_support (hT i)
  have hUnion : #(⋃ i, D i) ≤ #ℝ := by
    have hOreal : #O ≤ #ℝ := hO.le.trans (Cardinal.mk_subtype_le _)
    have hs : (⨆ i, #(D i)) ≤ ℵ₀ :=
      ciSup_le' fun i => Cardinal.le_aleph0_iff_set_countable.mpr (hD i)
    calc
      #(⋃ i, D i) ≤ #O * ⨆ i, #(D i) := Cardinal.mk_iUnion_le D
      _ ≤ #ℝ * ℵ₀ := mul_le_mul' hOreal hs
      _ = #ℝ := Cardinal.mul_eq_left (Cardinal.aleph0_le_mk ℝ)
        (Cardinal.aleph0_le_mk ℝ) Cardinal.aleph0_ne_zero
  obtain ⟨C, hC, hCommon⟩ := generate_small_family source _ hUnion
  have hTCommon (i : O) : @MeasurableSet _ (MeasurableSpace.generateFrom
      (rightRectangles {B | @MeasurableSet ℝ (MeasurableSpace.generateFrom C) B})) (T i) :=
    MeasurableSpace.generateFrom_mono (rightRectangles_mono
      (fun B hB => hCommon B (Set.subset_iUnion D i hB))) _ (hgen i)
  choose a ha hstage using fun i => bounded_sections (hTCommon i)

  -- A single countable stage occurs on a cofinal set of cutoffs.
  let A := (ℵ₁ : Cardinal.{0}).ord.ToType
  let f (i : O) : A := Ordinal.enum (α := A) (· < ·)
    ⟨a i, by
      change a i < typeLT A
      rw [Ordinal.type_toType]
      exact ha i⟩
  have hf (i : O) : (Ordinal.typein (α := A) (· < ·)).toRelEmbedding (f i) = a i :=
    Ordinal.typein_enum _ _
  obtain ⟨k, hk⟩ := Cardinal.infinite_pigeonhole f (hO ▸ hinf) (by
    rw [hO, hreg.cof_ord]
    exact (Cardinal.mk_ord_toType ℵ₁).trans_lt large)
  have cofinal (j : O) : ∃ i, j < i ∧ f i = k := by
    by_contra! hj
    have hsub : f ⁻¹' {k} ⊆ Iic j := fun i hi =>
      le_of_not_gt fun hji => hj i hji hi
    exact (ne_of_lt ((Cardinal.mk_le_mk_of_subset hsub).trans_lt (smallIic j)))
      (hk.trans hO)
  let α : Ordinal.{0} := (Ordinal.typein (α := A) (· < ·)).toRelEmbedding k
  have hα : α < (ℵ₁ : Cardinal).ord := by
    exact (Ordinal.typein_lt_type (α := A) (· < ·) k).trans_eq (Ordinal.type_toType _)

  -- Regularity also bounds each small row inside an initial segment.
  let ordVal (i : O) : Ordinal.{0} := (Ordinal.typein (α := O) (· < ·)).toRelEmbedding i
  have ordVal_lt (i : O) : ordVal i < κ.ord := by
    exact (Ordinal.typein_lt_type (α := O) (· < ·) i).trans_eq (Ordinal.type_toType _)
  have hrows (x : ℝ) : {y | (x, y) ∈ S} ∈ sectionStage C α := by
    by_cases hx : x ∈ X
    · let row : Set ℝ := {y | (x, y) ∈ S}
      let pos (y : row) : O := rank ⟨y.val, (support y.property).2⟩
      let bound := ⨆ y : row, ordVal (pos y)
      have hbound : bound < κ.ord := by
        apply Ordinal.iSup_lt_of_lt_cof
        · rw [hreg.cof_ord]
          exact rows x
        · intro y
          exact ordVal_lt (pos y)
      let j : O := Ordinal.enum (α := O) (· < ·)
        ⟨bound, by
          change bound < typeLT O
          rw [Ordinal.type_toType]
          exact hbound⟩
      have hj : ordVal j = bound := Ordinal.typein_enum _ _
      have hjrow (y : row) : pos y ≤ j := by
        by_contra! hn
        have hlt : ordVal j < ordVal (pos y) :=
          (Ordinal.typein_lt_typein (· < ·)).mpr hn
        rw [hj] at hlt
        exact (not_lt_of_ge (Ordinal.le_iSup (fun z => ordVal (pos z)) y)) hlt
      obtain ⟨i, hi, hfi⟩ := cofinal (max (rank ⟨x, hx⟩) j)
      have hxi : x ∈ Y i := ⟨hx, (le_max_left _ _).trans_lt hi⟩
      have hyi (y : row) : y.val ∈ Y i :=
        ⟨(support y.property).2, ((hjrow y).trans (le_max_right _ _)).trans_lt hi⟩
      have he : {y | (x, y) ∈ T i} = {y | (x, y) ∈ S} := by
        ext y
        exact ⟨fun h => h.1, fun h => ⟨h, hxi, hyi ⟨y, h⟩⟩⟩
      have hai : a i = α := by rw [← hf i, hfi]
      simpa only [he, hai] using hstage i x
    · have he : {y | (x, y) ∈ S} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ hy => hx (support hy).1
      rw [he]
      exact empty_sectionStage C α
  exact measurable_assemble hC α hα _ hrows

end Child0

-- Adapted from proofs/mo-258842.R2.H2.lean.
namespace Child1

/-!
The countable generation hypothesis gives a universal evaluator for bit-valued
sequences. At a singular continuum a matrix on the successor of its cofinality
defeats every such evaluator. For smaller singular sides we use a family of
colorings obtained by club guessing to bound the complexity of the rows.
-/

open OMA.S_mo_258842

namespace BBM

open Set Cardinal MeasurableSpace

/-- Code a matrix one bit at a time in a common countable family. -/
private theorem bit_generators (source : AllContinuumFamiliesCountablyGenerated)
    (G : ℝ → ℝ → (ℕ → Bool)) :
    ∃ C : Set (Set ℝ), C.Countable ∧ ∀ x n,
      @MeasurableSet ℝ (generateFrom C) {y | G x y n = true} := by
  let bit : ℝ × ℕ → Set ℝ := fun p => {y | G p.1 y p.2 = true}
  let single : ℝ → Set ℝ := fun x => {x}
  let F := range bit ∪ range single
  have hinf : ℵ₀ ≤ #ℝ := aleph0_le_mk ℝ
  have hs : #(range single) = #ℝ := mk_range_eq single fun _ _ h =>
    Set.singleton_injective h
  have hb : #(range bit) ≤ #ℝ := by
    apply mk_range_le.trans
    rw [mk_prod, lift_id, lift_id, mk_nat, mul_eq_left hinf hinf aleph0_ne_zero]
  have hF : #F = #ℝ := by
    refine le_antisymm ((mk_union_le _ _).trans ?_) ?_
    · exact (add_le_add hb hs.le).trans_eq (add_eq_left hinf le_rfl)
    · exact hs.ge.trans (mk_le_mk_of_subset Set.subset_union_right)
  obtain ⟨C, hC, hgen⟩ := source F (Cardinal.eq.mp hF)
  exact ⟨C, hC, fun x n => hgen _ (Or.inl ⟨(x,n),rfl⟩)⟩

/-- One fixed evaluation map suffices for every real-valued matrix. -/
theorem has_eval (source : AllContinuumFamiliesCountablyGenerated) :
    ∃ (A B : Type), Cardinal.mk A ≤ Cardinal.continuum ∧
      Cardinal.mk B ≤ Cardinal.continuum ∧ ∃ E : A → B → (ℕ → Bool),
      ∀ G : ℝ → ℝ → (ℕ → Bool), ∃ p : ℝ → A, ∃ q : ℝ → B,
        ∀ x y, E (p x) (q y) = G x y := by
  classical
  let bits : ℕ → Set (ℕ → Bool) := fun i => {z | z i = true}
  let σ := generateFrom (range bits)
  let sets := {t : Set (ℕ → Bool) | @MeasurableSet _ σ t}
  have hsets : #sets ≤ 𝔠 :=
    cardinal_measurableSet_le_continuum
      (mk_range_le.trans (mk_nat.le.trans aleph0_le_continuum))
  have hA : #(ℕ → ↥sets) ≤ 𝔠 := by
    rw [← power_def, mk_nat]
    exact (power_le_power_right hsets).trans_eq continuum_power_aleph0
  have hB : #(ℕ → Bool) ≤ 𝔠 := by
    rw [← power_def, mk_nat, mk_bool, two_power_aleph0]
  let E : (ℕ → ↥sets) → (ℕ → Bool) → ℕ → Bool :=
    fun a b n => decide (b ∈ (a n).val)
  refine ⟨ℕ → ↥sets, ℕ → Bool, hA, hB, E, ?_⟩
  intro G
  obtain ⟨C, hC, hbits⟩ := bit_generators source G
  let c := Set.enumerateCountable hC ∅
  let q : ℝ → ℕ → Bool := fun y n => decide (y ∈ c n)
  have hle : generateFrom C ≤ σ.comap q := by
    apply generateFrom_le
    intro t ht
    obtain ⟨n, hn⟩ := Set.subset_range_enumerate hC ∅ ht
    refine ⟨bits n, measurableSet_generateFrom (mem_range_self n), ?_⟩
    change c n = t at hn
    rw [← hn]
    ext y
    simp [q, bits]
  have hcoded (x : ℝ) (n : ℕ) :
      ∃ s : ↥sets, q ⁻¹' s.val = {y | G x y n = true} := by
    obtain ⟨s, hs, he⟩ := hle _ (hbits x n)
    exact ⟨⟨s, hs⟩, he⟩
  choose p hp using hcoded
  refine ⟨p, q, fun x y => ?_⟩
  funext n
  have h : q y ∈ (p x n).val ↔ G x y n = true := Set.ext_iff.mp (hp x n) y
  exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans h)

end BBM

namespace BBM

open Cardinal Set

/-- A universal evaluator for real-valued matrices with at most continuum many labels
on each axis forces the continuum to be regular. -/
theorem regular_of_eval (A B : Type) (ha : Cardinal.mk A ≤ Cardinal.continuum)
    (hb : Cardinal.mk B ≤ Cardinal.continuum) (E : A → B → (ℕ → Bool))
    (h : ∀ G : ℝ → ℝ → (ℕ → Bool), ∃ p : ℝ → A, ∃ q : ℝ → B,
      ∀ x y, E (p x) (q y) = G x y) : (Cardinal.continuum : Cardinal.{0}).IsRegular := by
  classical
  refine ⟨aleph0_le_continuum, ?_⟩
  by_contra! hsing
  let κ := (𝔠 : Cardinal.{0})
  let τ := κ.ord.cof
  let μ := Order.succ τ
  have ht : ℵ₀ ≤ τ := by
    change ℵ₀ ≤ (𝔠 : Cardinal.{0}).ord.cof
    rw [← two_power_aleph0]
    exact (lt_cof_ord_power le_rfl one_lt_two).le
  have hm : μ ≤ κ := Order.succ_le_of_lt hsing
  have hmreg : μ.IsRegular := isRegular_succ ht
  let O := κ.ord.ToType
  have hO : #O = κ := mk_ord_toType κ
  obtain ⟨a : A ↪ O⟩ := (Cardinal.le_def _ _).mp (ha.trans hO.ge)
  obtain ⟨b : B ↪ O⟩ := (Cardinal.le_def _ _).mp (hb.trans hO.ge)
  let F := Function.extend (Prod.map a b) (Function.uncurry E) (fun _ _ => false)
  have hF (x : A) (y : B) : F (a x, b y) = E x y :=
    (a.injective.prodMap b.injective).extend_apply _ _ (x, y)
  -- Each bounded square omits a color.
  have homit (u : O) : ∃ z : ℕ → Bool, ∀ x y : O, x ≤ u → y ≤ u → F (x, y) ≠ z := by
    have hsmall : #(Iic u) < κ := by
      refine (mk_Iic_lt u ?_ ?_).trans_eq hO
      · rw [hO]
        exact (Ordinal.type_toType _).symm
      · rw [hO]
        exact aleph0_le_continuum
    let g : Iic u × Iic u → ℕ → Bool := fun w => F (w.1.val, w.2.val)
    have hl : #(Iic u × Iic u) < #(ℕ → Bool) := by
      rw [mk_prod, lift_id, ← power_def, mk_bool, mk_nat, two_power_aleph0]
      exact mul_lt_of_lt aleph0_le_continuum hsmall hsmall
    by_contra! hc
    refine hl.not_ge (mk_le_of_surjective (f := g) ?_)
    intro z
    obtain ⟨x, y, hx, hy, he⟩ := hc z
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), he⟩
  choose z hz using homit
  obtain ⟨S, hcof, htype⟩ := Ordinal.exists_ord_cof_eq O
  have hsord : Ordinal.type (α := S) LT.lt = τ.ord := by
    rw [htype]
    unfold O
    rw [Ordinal.cof_toType]
  have hS : #S = τ := by
    exact (Ordinal.card_type (α := S) LT.lt).symm.trans
      ((congrArg Ordinal.card hsord).trans (card_ord τ))
  -- On μ = τ⁺, inject each predecessor set into the cofinal sequence.
  let L := μ.ord.ToType
  have hL : #L = μ := mk_ord_toType μ
  have hinj (v : L) : Nonempty (Iio v ↪ S) := by
    apply (Cardinal.le_def _ _).mp
    rw [hS]
    apply Order.le_of_lt_succ
    exact (mk_Iio_lt v (by rw [hL]; exact (Ordinal.type_toType _).symm)).trans_eq hL
  let c (v : L) : Iio v ↪ S := Classical.choice (hinj v)
  let D (w : L × L) := if e : w.1 < w.2 then z (c w.2 ⟨w.1, e⟩).val else fun _ => false
  obtain ⟨i : L ↪ ℝ⟩ := (Cardinal.le_def _ _).mp (hL.le.trans (hm.trans mk_real.ge))
  let G := Function.extend (Prod.map i i) D (fun _ _ => false)
  obtain ⟨p, q, hpq⟩ := h (fun x y => G (x, y))
  have heval (x y : L) (e : x < y) :
      F (a (p (i x)), b (q (i y))) = z (c y ⟨x, e⟩).val := by
    rw [hF, hpq]
    have he : G (i x, i y) = D (x, y) :=
      (i.injective.prodMap i.injective).extend_apply _ _ (x, y)
    rw [he]
    exact dif_pos e
  -- Thin to a large set where both evaluator labels lie below a single bound.
  have hbnd (x : L) : ∃ s : S, a (p (i x)) ≤ s.val ∧ b (q (i x)) ≤ s.val := by
    obtain ⟨u, hu, he⟩ := hcof (max (a (p (i x))) (b (q (i x))))
    exact ⟨⟨u, hu⟩, max_le_iff.mp he⟩
  choose f hf using hbnd
  obtain ⟨s, hs⟩ := infinite_pigeonhole f (hmreg.aleph0_le.trans hL.ge)
    (by rw [hS, hL, hmreg.cof_ord]; exact Order.lt_succ τ)
  let T := f ⁻¹' {s}
  have hT : #T = μ := hs.trans hL
  -- A column of T has τ predecessors, so their colors cannot all have index below s.
  have hlt : τ.ord < Ordinal.type (α := T) LT.lt := by
    by_contra! hle
    have hc : #T ≤ τ := (Ordinal.card_type (α := T) LT.lt).symm.le.trans
      ((Ordinal.card_le_card hle).trans (card_ord τ).le)
    exact (Order.lt_succ τ).not_ge (hT.ge.trans hc)
  let v : T := Ordinal.enum LT.lt ⟨τ.ord, hlt⟩
  have hv : #(Iio v) = τ := by
    refine (Ordinal.card_typein (r := LT.lt) v).symm.trans ?_
    unfold v
    rw [Ordinal.typein_enum, card_ord]
  let j (x : Iio v) : Iio v.val := ⟨x.val.val, x.property⟩
  have hj : Function.Injective j := by
    intro x y he
    exact Subtype.ext (Subtype.ext (congrArg (Subtype.val : Iio v.val → L) he))
  obtain ⟨x, hx⟩ : ∃ x : Iio v, s ≤ c v.val (j x) := by
    by_contra hn
    have hn' (x : Iio v) : c v.val (j x) < s :=
      lt_of_not_ge (α := ↥S) (fun he => hn ⟨x, he⟩)
    let r (x : Iio v) : Iio s := ⟨c v.val (j x), hn' x⟩
    have hr : Function.Injective r := by
      intro x y he
      exact hj ((c v.val).injective (congrArg Subtype.val he))
    have hslt : #(Iio s) < #S := mk_Iio_lt s (by rw [hS]; exact hsord.symm)
    exact ((mk_le_of_injective hr).trans_lt hslt).ne (hv.trans hS.symm)
  have hxs : f x.val.val = s := x.val.property
  have hvs : f v.val = s := v.property
  have hx' := (hf x.val.val).1
  have hv' := (hf v.val).2
  rw [hxs] at hx'
  rw [hvs] at hv'
  exact hz (c v.val (j x)).val _ _ (hx'.trans hx) (hv'.trans hx)
    (heval x.val.val v.val x.property)

end BBM

namespace BBM
open Cardinal Order Set
open scoped Cardinal Ordinal

section
variable {A : Type} [ConditionallyCompleteLinearOrderBot A] [WellFoundedLT A] [NoMaxOrder A]

private def accFrom (B : Set A) : Set A :=
  {x | ∀ y < x, ∃ b ∈ B, y ≤ b ∧ b < x}

omit [WellFoundedLT A] in
private theorem club_accFrom (hu : ℵ₀ < cof A) {B : Set A} (hc : IsCofinal B) :
    IsClub (accFrom B) := by
  constructor
  · intro S hS _ _ x hx y hy
    obtain ⟨z,hz,hyz,hzx⟩ := hx.exists_between hy
    obtain ⟨b,hb,hyb,hbz⟩ := hS hz y hyz
    exact ⟨b,hb,hyb,hbz.trans_le hzx⟩
  · intro a
    have next (x : A) : ∃ b ∈ B, x < b := by
      obtain ⟨y,hy⟩ := exists_gt x
      obtain ⟨b,hb,hyb⟩ := hc y
      exact ⟨b,hb,hy.trans_le hyb⟩
    choose f hf hg using next
    let g : ℕ → A := Nat.rec a fun _ x => f x
    have bound : BddAbove (range g) := by
      refine .of_not_isCofinal fun h => (cof_le h).not_gt (mk_range_le.trans_lt ?_)
      simpa using hu
    have step (n : ℕ) : g n < g (n + 1) := hg (g n)
    refine ⟨sSup (range g), ?_, le_csSup bound ⟨0,rfl⟩⟩
    intro y hy
    obtain ⟨_,⟨n,rfl⟩,hn⟩ := (lt_csSup_iff bound (range_nonempty g)).mp hy
    exact ⟨g (n+1),hf (g n),(hn.trans (step n)).le,
      lt_csSup_of_lt bound ⟨n+1+1,rfl⟩ (step (n+1))⟩

omit [NoMaxOrder A] in
private theorem increasingSeq (θ : Cardinal) (S : Set A) (hs : θ ≤ #S) :
    ∃ g : θ.ord.ToType → A, StrictMono g ∧ ∀ t, g t ∈ S := by
  have h : typeLT θ.ord.ToType ≤ typeLT S := by
    rw [Ordinal.type_toType, Cardinal.ord_le, Ordinal.card_type]
    exact hs
  obtain ⟨e⟩ := Ordinal.type_le_iff'.mp h
  exact ⟨fun i => (e i).val,fun _ _ hij => e.map_rel_iff.mpr hij,fun i => (e i).property⟩

omit [NoMaxOrder A] in
private theorem intervals (θ : Cardinal) (hθ : θ.IsRegular) (S : Set A) :
    ∃ f : A → θ.ord.ToType, θ ≤ #S →
      ∀ B : Set A, S ⊆ accFrom B → ∀ t, ∃ b ∈ B, f b = t := by
  classical
  have : Nonempty θ.ord.ToType := nonempty_ord_toType hθ.ne_zero
  have : NoMaxOrder θ.ord.ToType := Cardinal.noMaxOrder hθ.aleph0_le
  let o := Classical.arbitrary θ.ord.ToType
  by_cases hs : θ ≤ #S
  · obtain ⟨g,hg,hgS⟩ := increasingSeq θ S hs
    let P (b : A) (t : θ.ord.ToType) := g t ≤ b ∧ ∀ u, t < u → b < g u
    let f (b : A) := if h : ∃ t, P b t then h.choose else o
    refine ⟨f,fun _ B hB t => ?_⟩
    obtain ⟨u,htu,humin⟩ := wellFounded_lt.has_min (Ioi t) (exists_gt t)
    obtain ⟨b,hb,hlo,hhi⟩ := hB (hgS u) _ (hg htu)
    have p : P b t := by
      refine ⟨hlo,fun v htv => ?_⟩
      exact hhi.trans_le (hg.monotone (le_of_not_gt (humin v htv)))
    have ex : ∃ v, P b v := ⟨t,p⟩
    refine ⟨b,hb,?_⟩
    dsimp only [f]
    rw [dif_pos ex]
    exact le_antisymm (le_of_not_gt fun h => (p.2 _ h).not_ge ex.choose_spec.1)
      (le_of_not_gt fun h => (ex.choose_spec.2 _ h).not_ge p.1)
  · exact ⟨fun _ => o,fun h => (hs h).elim⟩

private def floorOn (D : Set A) (a : A) := sSup (D ∩ Iic a)

omit [WellFoundedLT A] [NoMaxOrder A] in
private theorem floorOn_le (D : Set A) (a : A) : floorOn D a ≤ a :=
  csSup_le' fun _ h => h.2

omit [WellFoundedLT A] [NoMaxOrder A] in
private theorem le_floorOn {D : Set A} {x a : A} (hx : x ∈ D) (hle : x ≤ a) :
    x ≤ floorOn D a :=
  le_csSup ⟨a,fun _ h => h.2⟩ ⟨hx,hle⟩

private def ladderShape (T : Type) [LinearOrder T] (x : A) (g : T → A) : Prop :=
  StrictMono g ∧ (∀ t, g t < x) ∧ ∀ a < x, ∃ t, a < g t

omit [NoMaxOrder A] in
private theorem ladderIndex (θ : Cardinal) (hθ : θ.IsRegular) (ht : θ < cof A)
    (D : Set A) (hD : IsCofinal D) :
    ∃ x : A, ∃ e : θ.ord.ToType → A, ladderShape θ.ord.ToType x e ∧ ∀ t, e t ∈ D := by
  have : Nonempty θ.ord.ToType := nonempty_ord_toType hθ.ne_zero
  have : NoMaxOrder θ.ord.ToType := Cardinal.noMaxOrder hθ.aleph0_le
  obtain ⟨e,he,hD'⟩ := increasingSeq θ D (ht.le.trans (cof_le hD))
  have bound : BddAbove (range e) := by
    apply BddAbove.of_not_isCofinal
    exact fun h => (cof_le h).not_gt (mk_range_le.trans_lt (by rwa [mk_ord_toType]))
  refine ⟨sSup (range e), e, ⟨he,?_,?_⟩,hD'⟩
  · intro t
    obtain ⟨u,hu⟩ := exists_gt t
    exact lt_csSup_of_lt bound ⟨u,rfl⟩ (he hu)
  · intro a ha
    obtain ⟨_,⟨t,rfl⟩,ht⟩ := (lt_csSup_iff bound (range_nonempty e)).mp ha
    exact ⟨t,ht⟩

omit [WellFoundedLT A] [NoMaxOrder A] in
private theorem floorSize {θ : Cardinal} (hθ : θ.IsRegular)
    {x : A} {e g : θ.ord.ToType → A} (he : ladderShape θ.ord.ToType x e)
    (hg : ladderShape θ.ord.ToType x g) (D : Set A) (hd : ∀ t, e t ∈ D) :
    θ ≤ #(range (floorOn D ∘ g)) := by
  let S := range (floorOn D ∘ g)
  have low (a : S) : a.val < x := by
    obtain ⟨v,⟨t,rfl⟩⟩ := a
    exact (floorOn_le D (g t)).trans_lt (hg.2.1 t)
  choose f hf using fun a : S => he.2.2 _ (low a)
  have co : IsCofinal (range f) := by
    intro t
    obtain ⟨u,hu⟩ := hg.2.2 (e t) (he.2.1 t)
    let a : S := ⟨floorOn D (g u),u,rfl⟩
    refine ⟨f a,⟨a,rfl⟩,?_⟩
    exact (he.1.lt_iff_lt.mp ((le_floorOn (hd t) hu.le).trans_lt (hf a))).le
  have hh := (cof_le co).trans mk_range_le
  rwa [Ordinal.cof_toType,hθ.cof_ord] at hh

omit [WellFoundedLT A] [NoMaxOrder A] in
private theorem refineSequence (I : Type) [LinearOrder I] [WellFoundedLT I]
    (E : Set A → Set A) (botE : ∀ D, (⊥ : A) ∈ E D) :
    ∃ D : I → Set A, (∀ i, (⊥ : A) ∈ D i) ∧
      (∀ ⦃i j⦄, i < j → D j ⊆ D i ∧ D j ⊆ E (D i)) ∧
      ∀ i, (⋂ k, E (D k)) ⊆ D i := by
  let F (i : I) (r : ∀ j, j < i → Set A) : Set A := {x | ∀ j, ∀ h : j < i, x ∈ E (r j h)}
  let D : I → Set A := wellFounded_lt.fix (C := fun _ => Set A) F
  have eq (i : I) (x : A) : x ∈ D i ↔ ∀ j, j < i → x ∈ E (D j) := by
    unfold D
    rw [WellFounded.fix_eq]
    rfl
  refine ⟨D,fun i => (eq i _).mpr fun _ _ => botE _,?_,?_⟩
  · intro i j hij
    exact ⟨fun x hx => (eq i x).mpr fun k hk => (eq j x).mp hx k (hk.trans hij),
      fun x hx => (eq j x).mp hx i hij⟩
  · exact fun i x hx => (eq i x).mpr fun j _ => mem_iInter.mp hx j

private theorem cofinalOfMk {κ : Cardinal} {S : Set κ.ord.ToType} (hs : #S = κ) :
    IsCofinal S := by
  by_contra hn
  obtain ⟨y,hy⟩ := not_isCofinal_iff.mp hn
  have sub : S ⊆ Iio y := fun _ h => hy _ h
  have lt := mk_Iio_lt y (by rw [mk_ord_toType, Ordinal.type_toType])
  rw [mk_ord_toType] at lt
  exact ((mk_le_mk_of_subset sub).trans_lt lt).ne hs

omit [NoMaxOrder A] in
private theorem guess (θ : Cardinal) (hθ : θ.IsRegular) (hlt : succ θ < cof A)
    (E : Set A → Set A) (botE : ∀ D, (⊥ : A) ∈ E D) (clubE : ∀ D, IsClub (E D))
    (L : A → θ.ord.ToType → A)
    (hL : ∀ x, (∃ g, ladderShape θ.ord.ToType x g) → ladderShape θ.ord.ToType x (L x)) :
    ∃ (D : Set A) (x : A), θ ≤ #(range (floorOn D ∘ L x)) ∧ range (floorOn D ∘ L x) ⊆ E D := by
  classical
  let I := (succ θ).ord.ToType
  have hr := isRegular_succ hθ.aleph0_le
  have : Nonempty I := nonempty_ord_toType hr.ne_zero
  have : NoMaxOrder I := Cardinal.noMaxOrder hr.aleph0_le
  obtain ⟨D,botD,sub,hD⟩ := refineSequence I E botE
  have hω := hr.aleph0_le.trans_lt hlt
  have club : IsClub (⋂ i, E (D i)) := IsClub.iInter hω.ne'
    (by simpa only [I,lift_id,mk_ord_toType] using hlt) (fun i => clubE _)
  obtain ⟨x,e,he,heD⟩ := ladderIndex θ hθ ((lt_succ θ).trans hlt) _ club.isCofinal
  by_contra hn
  have miss (i : I) : ∃ t, floorOn (D i) (L x t) ∉ E (D i) := by
    by_contra bad
    apply hn
    refine ⟨D i,x,floorSize hθ he (hL x ⟨e,he⟩) (D i) (fun t => hD i (heD t)),?_⟩
    rintro _ ⟨t,rfl⟩
    exact by_contradiction fun h => bad ⟨t,h⟩
  choose t ht using miss
  obtain ⟨u,hu⟩ := Cardinal.infinite_pigeonhole t
    (by simpa only [I,mk_ord_toType] using hr.aleph0_le)
    (by simpa only [I,mk_ord_toType,hr.cof_ord] using lt_succ θ)
  have hc : IsCofinal (t ⁻¹' {u}) := cofinalOfMk (hu.trans (mk_ord_toType _))
  let v (i : I) := floorOn (D i) (L x u)
  obtain ⟨_,⟨i,hi,rfl⟩,hmin⟩ := wellFounded_lt.has_min (v '' (t ⁻¹' {u})) (hc.nonempty.image v)
  obtain ⟨k,hk⟩ := exists_gt i
  obtain ⟨j,hj,hkj⟩ := hc k
  have hij := hk.trans_le hkj
  have hvj : v j ≤ v i := csSup_le' (fun z hz => le_floorOn ((sub hij).1 hz.1) hz.2)
  have heq := hvj.antisymm (le_of_not_gt (hmin (v j) ⟨j,hj,rfl⟩))
  have hev : v j ∈ E (D i) := (clubE _).csSup_mem (t := D j ∩ Iic (L x u))
    (fun z hz => (sub hij).2 hz.1) ⟨⊥,botD j,bot_le⟩ ⟨L x u,fun _ hz => hz.2⟩
  change t i = u at hi
  have bad := ht i
  rw [hi] at bad
  rw [heq] at hev
  exact bad hev

private theorem ontoGeneric (θ : Cardinal) (hθ : θ.IsRegular) (hlt : succ θ < cof A) :
    ∃ f : A → A → θ.ord.ToType,
      ∀ B : Set A, IsCofinal B → ∃ i, ∀ t, ∃ b ∈ B, f i b = t := by
  classical
  have ladders (x : A) : ∃ g, (∃ h, ladderShape θ.ord.ToType x h) →
      ladderShape θ.ord.ToType x g := by
    by_cases h : ∃ g, ladderShape θ.ord.ToType x g
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨fun _ => x,fun e => (h e).elim⟩
  choose L hL using ladders
  choose f hf using fun (D : Set A) (x : A) => intervals θ hθ (range (floorOn D ∘ L x))
  by_contra hn
  have bad (D : Set A) : ∃ B : Set A, IsCofinal B ∧ ¬∃ i, ∀ t, ∃ b ∈ B, f D i b = t := by
    by_contra h
    apply hn
    refine ⟨f D,fun B hB => ?_⟩
    exact by_contradiction fun x => h ⟨B,hB,x⟩
  choose B hc hb using bad
  let E (D : Set A) := accFrom (B D)
  have hω := (isRegular_succ hθ.aleph0_le).aleph0_le.trans_lt hlt
  obtain ⟨D,x,hs,he⟩ := guess θ hθ hlt E
    (fun _ _ hy => (not_lt_of_ge bot_le hy).elim)
    (fun D => club_accFrom hω (hc D)) L hL
  exact hb D ⟨x,hf D x hs (B D) he⟩

end

theorem onto (κ θ : Cardinal.{0}) (hκ : κ.IsRegular) (hθ : θ.IsRegular)
    (hlt : Order.succ θ < κ) :
    ∃ f : κ.ord.ToType → κ.ord.ToType → θ.ord.ToType,
      ∀ B : Set κ.ord.ToType, Cardinal.mk B = κ → ∃ i, ∀ t, ∃ b ∈ B, f i b = t := by
  have : Nonempty κ.ord.ToType := nonempty_ord_toType hκ.ne_zero
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hκ.aleph0_le
  let := WellFoundedLT.toOrderBot κ.ord.ToType
  let := WellFoundedLT.conditionallyCompleteLinearOrderBot κ.ord.ToType
  obtain ⟨f,hf⟩ := ontoGeneric (A := κ.ord.ToType) θ hθ (by
    rw [Ordinal.cof_toType,hκ.cof_ord]
    exact hlt)
  exact ⟨f,fun B hB => hf B (cofinalOfMk hB)⟩

end BBM

namespace BBM
open Set Cardinal Ordinal
open scoped Cardinal

/-- A singular limit cardinal is covered by fewer than its cardinality many
images of smaller regular cardinals, by padding cofinal initial segments. -/
theorem cover (X : Set ℝ) (large : ℵ₁ < #X) (lim : ∀ μ : Cardinal.{0}, #X ≠ Order.succ μ)
    (sing : ¬ (#X).IsRegular) :
    ∃ (I : Type) (θ : I → Cardinal.{0}) (F : (i : I) → (θ i).ord.ToType → X),
      #I < #X ∧ (∀ i, (θ i).IsRegular) ∧ (∀ i, θ i < #X) ∧ ∀ x : X, ∃ i t, F i t = x := by
  classical
  have hκ : ℵ₀ < #X := aleph0_lt_aleph_one.trans large
  let O := (#X).ord.ToType
  have hO : #O = #X := mk_ord_toType _
  obtain ⟨e⟩ := Cardinal.eq.mp hO
  obtain ⟨S, hcof, htype⟩ := Ordinal.exists_ord_cof_eq O
  have hS : #S < #X := by
    rw [← Ordinal.card_type (α := S) LT.lt, htype, card_ord]
    unfold O
    rw [Ordinal.cof_toType]
    exact lt_of_not_ge (fun h => sing ⟨hκ.le, h⟩)
  let θ (i : S) := Order.succ (max ℵ₀ #(Iic i.val))
  have hθ (i : S) : θ i < #X := by
    have hs : #(Iic i.val) < #X := by
      refine (mk_Iic_lt i.val ?_ ?_).trans_eq hO
      · rw [hO]
        exact (Ordinal.type_toType _).symm
      · rw [hO]
        exact hκ.le
    exact lt_of_le_of_ne (Order.succ_le_of_lt (max_lt hκ hs)) (lim _).symm
  have H (i : S) : ∃ f : (θ i).ord.ToType → O, ∀ t : O, t ≤ i.val → ∃ j, f j = t := by
    have hle : #(Iic i.val) ≤ #((θ i).ord.ToType) := by
      rw [mk_ord_toType]
      exact (le_max_right _ _).trans (Order.le_succ _)
    obtain ⟨g⟩ := (Cardinal.le_def _ _).mp hle
    let : Nonempty (Iic i.val) := ⟨⟨i.val, self_mem_Iic⟩⟩
    refine ⟨fun j => (Function.invFun g j).val, fun t ht => ⟨g ⟨t, ht⟩, ?_⟩⟩
    exact congrArg Subtype.val (Function.leftInverse_invFun g.injective ⟨t, ht⟩)
  choose f hf using H
  refine ⟨S, θ, fun i t => e (f i t), hS, fun i => isRegular_succ (le_max_left _ _), hθ, ?_⟩
  intro x
  obtain ⟨i, hi, hx⟩ := hcof (e.symm x)
  obtain ⟨t, ht⟩ := hf ⟨i, hi⟩ _ hx
  exact ⟨⟨i, hi⟩, t, by simp [ht]⟩

end BBM


/- The support, stage, assembly and regular-side arguments below adapt the merged
proof of mo-258842.R2.H1 by zianyan233 (PR #203747). For that argument it
suffices that the side is regular. -/
namespace BBM

open Set Function Cardinal Ordinal
open scoped Cardinal

private abbrev rectSpace := MeasurableSpace.generateFrom rectangles

private def rightRectangles (D : Set (Set ℝ)) : Set (Set (ℝ × ℝ)) :=
  {s | ∃ A B : Set ℝ, B ∈ D ∧ s = A ×ˢ B}

private theorem rightRectangles_mono {D E : Set (Set ℝ)} (h : D ⊆ E) :
    rightRectangles D ⊆ rightRectangles E := by
  rintro s ⟨A, B, hB, rfl⟩
  exact ⟨A, B, h hB, rfl⟩

private theorem countable_right_support {T : Set (ℝ × ℝ)}
    (h : @MeasurableSet _ rectSpace T) :
    ∃ D : Set (Set ℝ), D.Countable ∧
      @MeasurableSet _ (MeasurableSpace.generateFrom (rightRectangles D)) T := by
  change MeasurableSpace.GenerateMeasurable rectangles T at h
  induction h with
  | basic s hs =>
      obtain ⟨A, B, rfl⟩ := hs
      exact ⟨{B}, Set.countable_singleton B,
        MeasurableSpace.measurableSet_generateFrom ⟨A, B, by simp, rfl⟩⟩
  | empty =>
      exact ⟨∅, Set.countable_empty, MeasurableSpace.GenerateMeasurable.empty⟩
  | compl s _ ih =>
      obtain ⟨D, hD, hs⟩ := ih
      exact ⟨D, hD, hs.compl⟩
  | iUnion f _ ih =>
      choose D hD hf using ih
      refine ⟨⋃ n, D n, Set.countable_iUnion hD, MeasurableSet.iUnion fun n => ?_⟩
      exact MeasurableSpace.generateFrom_mono
        (rightRectangles_mono (Set.subset_iUnion D n)) _ (hf n)

/-- Each stage allows complements and countable unions from earlier stages,
as well as the original generators and the empty set. -/
private def sectionStage (C : Set (Set ℝ)) (a : Ordinal.{0}) : Set (Set ℝ) :=
  {s | s = ∅ ∨ s ∈ C ∨ (∃ b, ∃ _h : b < a, sᶜ ∈ sectionStage C b) ∨
    ∃ f : ℕ → Set ℝ, s = (⋃ n, f n) ∧ ∀ n, ∃ b, ∃ _h : b < a, f n ∈ sectionStage C b}
termination_by a
decreasing_by all_goals assumption

private theorem empty_sectionStage (C : Set (Set ℝ)) (a : Ordinal.{0}) :
    ∅ ∈ sectionStage C a := by
  rw [sectionStage]
  exact Or.inl rfl

private theorem countable_bound {ι : Type} (hc : #ι < ℵ₁) {f : ι → Ordinal.{0}}
    (hf : ∀ i, f i < (ℵ₁ : Cardinal).ord) :
    ∃ a < (ℵ₁ : Cardinal).ord, ∀ i, f i < a := by
  refine ⟨⨆ i, f i + 1, Ordinal.iSup_add_one_lt_of_lt_cof ?_ hf, ?_⟩
  · simpa only [Cardinal.isRegular_aleph_one.cof_ord] using hc
  · intro i
    exact Ordinal.lt_iSup_add_one f i

private theorem unary {C : Set (Set ℝ)} (B : Set ℝ) (hB : @MeasurableSet ℝ (MeasurableSpace.generateFrom C) B) :
      ∃ a < (ℵ₁ : Cardinal).ord, B ∈ sectionStage C a := by
    have hzero : (0 : Ordinal) < (ℵ₁ : Cardinal).ord :=
      Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans Cardinal.aleph0_lt_aleph_one)
    change MeasurableSpace.GenerateMeasurable C B at hB
    induction hB with
    | basic s hs =>
        refine ⟨0, hzero, ?_⟩
        rw [sectionStage]
        exact Or.inr (Or.inl hs)
    | empty => exact ⟨0, hzero, empty_sectionStage C 0⟩
    | compl s _ ih =>
        obtain ⟨b, hb, hs⟩ := ih
        obtain ⟨a, ha, hba⟩ := countable_bound (ι := Unit)
          (f := fun _ => b) (by simp) (fun _ => hb)
        refine ⟨a, ha, ?_⟩
        rw [sectionStage]
        exact Or.inr (Or.inr (Or.inl ⟨b, hba (), by simpa only [compl_compl] using hs⟩))
    | iUnion f _ ih =>
        choose b hb hf using ih
        obtain ⟨a, ha, hba⟩ := countable_bound (by simp) hb
        refine ⟨a, ha, ?_⟩
        rw [sectionStage]
        exact Or.inr (Or.inr (Or.inr ⟨f, rfl, fun n => ⟨b n, hba n, hf n⟩⟩))

/-- The predicate of having all rows at one countable stage is closed under
the σ-algebra operations. -/
private theorem bounded_sections {C : Set (Set ℝ)} {T : Set (ℝ × ℝ)}
    (hT : @MeasurableSet _ (MeasurableSpace.generateFrom
      (rightRectangles {B | @MeasurableSet ℝ (MeasurableSpace.generateFrom C) B})) T) :
    ∃ a < (ℵ₁ : Cardinal).ord, ∀ x : ℝ, {y | (x, y) ∈ T} ∈ sectionStage C a := by
  classical
  have hzero : (0 : Ordinal) < (ℵ₁ : Cardinal).ord :=
    Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans Cardinal.aleph0_lt_aleph_one)
  change MeasurableSpace.GenerateMeasurable _ T at hT
  induction hT with
  | basic T hT =>
      obtain ⟨A, B, hB, rfl⟩ := hT
      obtain ⟨a, ha, hBa⟩ := unary B hB
      refine ⟨a, ha, fun x => ?_⟩
      by_cases hx : x ∈ A
      · have he : {y | (x, y) ∈ A ×ˢ B} = B := by ext y; simp [hx]
        rw [he]
        exact hBa
      · have he : {y | (x, y) ∈ A ×ˢ B} = ∅ := by ext y; simp [hx]
        rw [he]
        exact empty_sectionStage C a
  | empty => exact ⟨0, hzero, fun _ => empty_sectionStage C 0⟩
  | compl T _ ih =>
      obtain ⟨b, hb, hTb⟩ := ih
      obtain ⟨a, ha, hba⟩ := countable_bound (ι := Unit)
        (f := fun _ => b) (by simp) (fun _ => hb)
      refine ⟨a, ha, fun x => ?_⟩
      rw [sectionStage]
      refine Or.inr (Or.inr (Or.inl ⟨b, hba (), ?_⟩))
      have he : {y | (x, y) ∈ Tᶜ}ᶜ = {y | (x, y) ∈ T} := by ext y; simp
      rw [he]
      exact hTb x
  | iUnion f _ ih =>
      choose b hb hf using ih
      obtain ⟨a, ha, hba⟩ := countable_bound (by simp) hb
      refine ⟨a, ha, fun x => ?_⟩
      rw [sectionStage]
      refine Or.inr (Or.inr (Or.inr ⟨fun n => {y | (x, y) ∈ f n}, ?_,
        fun n => ⟨b n, hba n, hf n x⟩⟩))
      ext y
      simp

private theorem rect_measurable (A B : Set ℝ) : @MeasurableSet _ rectSpace (A ×ˢ B) :=
  MeasurableSpace.measurableSet_generateFrom ⟨A, B, rfl⟩

private def assemble (g : ℝ → Set ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ g p.1}

/-- A family of sections at a common countable stage can be assembled
using countably many rectangles and σ-algebra operations. -/
private theorem measurable_assemble {C : Set (Set ℝ)} (hC : C.Countable)
    (a : Ordinal.{0}) (ha : a < (ℵ₁ : Cardinal).ord) (g : ℝ → Set ℝ)
    (hg : ∀ x, g x ∈ sectionStage C a) : @MeasurableSet _ rectSpace (assemble g) := by
  classical
  let : MeasurableSpace (ℝ × ℝ) := rectSpace
  let : Countable C := hC.to_subtype
  induction a using WellFoundedLT.induction generalizing g with
  | ind a ih =>
    have : Countable a.ToType := Cardinal.mk_le_aleph0_iff.mp (by
      rw [Cardinal.mk_toType]
      exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_ord.mp ha))
    have : Countable (Iio a) := by
      have h : Countable (Iio (typeLT a.ToType)) :=
        (Ordinal.enum (α := a.ToType) (· < ·)).injective.countable
      rwa [Ordinal.type_toType] at h
    have lower (f : ℝ → Set ℝ)
        (hf : ∀ x, f x ≠ ∅ → ∃ b, b < a ∧ f x ∈ sectionStage C b) :
        MeasurableSet (assemble f) := by
      let slice (b : Iio a) (x : ℝ) : Set ℝ :=
        if f x ∈ sectionStage C b.val then f x else ∅
      have hs (b : Iio a) : ∀ x, slice b x ∈ sectionStage C b.val := by
        intro x
        by_cases hx : f x ∈ sectionStage C b.val
        · simp [slice, hx]
        · simpa [slice, hx] using empty_sectionStage C b.val
      have he : assemble f = ⋃ b : Iio a, assemble (slice b) := by
        ext ⟨x, y⟩
        simp only [assemble, mem_ofPred_eq, mem_iUnion]
        constructor
        · intro h
          obtain ⟨b, hb, hfb⟩ := hf x (Set.nonempty_iff_ne_empty.mp ⟨y, h⟩)
          exact ⟨⟨b, hb⟩, by simpa [slice, hfb] using h⟩
        · rintro ⟨b, h⟩
          by_cases hx : f x ∈ sectionStage C b.val
          · simpa only [slice, if_pos hx] using h
          · simp [slice, hx] at h
      rw [he]
      exact MeasurableSet.iUnion fun b => ih b.val b.property (b.property.trans ha) _ (hs b)
    let base : Set (ℝ × ℝ) := ⋃ B : C, {x | g x = B.val} ×ˢ B.val
    have hbase : MeasurableSet base := MeasurableSet.iUnion fun _ => rect_measurable _ _
    let complRows : Set ℝ := {x | ∃ b, b < a ∧ (g x)ᶜ ∈ sectionStage C b}
    let negated (x : ℝ) := if x ∈ complRows then (g x)ᶜ else ∅
    have hneg : MeasurableSet (assemble negated) := by
      apply lower
      intro x hx
      by_cases h : x ∈ complRows
      · change ∃ b, b < a ∧ (if x ∈ complRows then (g x)ᶜ else ∅) ∈ sectionStage C b
        rw [if_pos h]
        exact h
      · exact (hx (if_neg h)).elim
    let unionRows : Set ℝ := {x | ∃ f : ℕ → Set ℝ,
      g x = (⋃ n, f n) ∧ ∀ n, ∃ b, b < a ∧ f n ∈ sectionStage C b}
    let parts (x : ℝ) (n : ℕ) : Set ℝ :=
      if hx : x ∈ unionRows then hx.choose n else ∅
    have hp (x : ℝ) (hx : x ∈ unionRows) :
        g x = (⋃ n, parts x n) ∧ ∀ n, ∃ b, b < a ∧ parts x n ∈ sectionStage C b := by
      simpa only [parts, dif_pos hx] using hx.choose_spec
    have hparts (n : ℕ) : MeasurableSet (assemble fun x => parts x n) := by
      apply lower
      intro x hx
      by_cases h : x ∈ unionRows
      · exact (hp x h).2 n
      · exact (hx (dif_neg h)).elim
    have he : assemble g = base ∪ ((complRows ×ˢ (univ : Set ℝ)) ∩ (assemble negated)ᶜ) ∪
        ⋃ n, assemble (fun x => parts x n) := by
      ext ⟨x, y⟩
      change y ∈ g x ↔ ((x, y) ∈ base ∨
        (x ∈ complRows ∧ y ∈ (univ : Set ℝ)) ∧ y ∉ negated x) ∨
        (x, y) ∈ ⋃ n, assemble (fun x => parts x n)
      constructor
      · intro hy
        have hx := hg x
        rw [sectionStage] at hx
        rcases hx with hempty | hgen | ⟨b, hb, hcompl⟩ | ⟨f, hf, hstages⟩
        · simp [hempty] at hy
        · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨g x, hgen⟩, rfl, hy⟩))
        · have h : x ∈ complRows := ⟨b, hb, hcompl⟩
          exact Or.inl (Or.inr ⟨⟨h, mem_univ _⟩, by simpa [negated, h] using hy⟩)
        · have h : x ∈ unionRows := ⟨f, hf, by simpa only [exists_prop] using hstages⟩
          rw [(hp x h).1] at hy
          obtain ⟨n, hn⟩ := mem_iUnion.mp hy
          exact Or.inr (mem_iUnion.mpr ⟨n, hn⟩)
      · rintro ((hb | ⟨⟨hc, _⟩, hn⟩) | hu)
        · obtain ⟨B, hB, hy⟩ := mem_iUnion.mp hb
          rwa [hB]
        · simpa [negated, hc] using hn
        · obtain ⟨n, hn⟩ := mem_iUnion.mp hu
          by_cases hx : x ∈ unionRows
          · rw [(hp x hx).1]
            exact mem_iUnion.mpr ⟨n, hn⟩
          · change y ∈ parts x n at hn
            simp [parts, hx] at hn
    rw [he]
    exact (hbase.union ((rect_measurable _ _).inter hneg.compl)).union
      (MeasurableSet.iUnion hparts)

/-- The countable generation hypothesis extends to families of size at most
the continuum by adjoining all singletons. -/
private theorem generate_small_family (source : AllContinuumFamiliesCountablyGenerated)
    (D : Set (Set ℝ)) (hD : #D ≤ #ℝ) :
    ∃ C : Set (Set ℝ), C.Countable ∧
      ∀ B ∈ D, @MeasurableSet ℝ (MeasurableSpace.generateFrom C) B := by
  let single : ℝ → Set ℝ := fun x => {x}
  let F := D ∪ range single
  have hs : #(range single) = #ℝ := Cardinal.mk_range_eq single fun _ _ h =>
    Set.singleton_injective h
  have hinf : ℵ₀ ≤ #ℝ := Cardinal.aleph0_le_mk ℝ
  have hF : #F = #ℝ := by
    apply le_antisymm
    · calc
        #F ≤ #D + #(range single) := Cardinal.mk_union_le _ _
        _ ≤ #ℝ + #ℝ := add_le_add hD hs.le
        _ = #ℝ := Cardinal.add_eq_left hinf le_rfl
    · rw [← hs]
      exact Cardinal.mk_le_mk_of_subset Set.subset_union_right
  obtain ⟨C, hC, hgen⟩ := source F (Cardinal.eq.mp hF)
  exact ⟨C, hC, fun B hB => hgen B (Or.inl hB)⟩

private theorem regularSide (source : AllContinuumFamiliesCountablyGenerated)
    (X : Set ℝ) (large : ℵ₁ < #X) (hreg : (#X).IsRegular)
    (smaller : ∀ Y : Set ℝ, #Y < #X → ∀ T : Set (ℝ × ℝ), T ⊆ Y ×ˢ Y →
      @MeasurableSet _ rectSpace T)
    (S : Set (ℝ × ℝ)) (support : S ⊆ X ×ˢ X)
    (rows : ∀ x : ℝ, #({y | (x,y) ∈ S} : Set ℝ) < #X) :
    @MeasurableSet _ rectSpace S := by
  classical
  let κ : Cardinal.{0} := #X
  have hinf : ℵ₀ ≤ κ := (Cardinal.aleph0_lt_aleph_one.trans large).le
  let O := κ.ord.ToType
  have hO : #O = κ := Cardinal.mk_ord_toType κ
  obtain ⟨rank : X ↪ O⟩ := (Cardinal.le_def _ _).mp hO.ge
  have smallIio (i : O) : #(Iio i) < κ := by
    exact (Cardinal.mk_Iio_lt i (by rw [hO]; exact (Ordinal.type_toType _).symm)).trans_eq hO
  have smallIic (i : O) : #(Iic i) < κ := by
    rw [← Iio_union_right]
    exact (Cardinal.mk_union_le _ _).trans_lt
      (Cardinal.add_lt_of_lt hinf (smallIio i)
        (by rw [Cardinal.mk_singleton]; exact Cardinal.one_lt_aleph0.trans_le hinf))
  let Y (i : O) : Set ℝ := {x | ∃ hx : x ∈ X, rank ⟨x, hx⟩ < i}
  have smallY (i : O) : #(Y i) < κ := by
    let tag (x : Y i) : Iio i := ⟨rank ⟨x.val, x.property.choose⟩, x.property.choose_spec⟩
    apply (Cardinal.mk_le_of_injective (f := tag) ?_).trans_lt (smallIio i)
    intro x y h
    exact Subtype.ext (congrArg (Subtype.val : X → ℝ) (rank.injective (congrArg Subtype.val h)))
  let T (i : O) := S ∩ (Y i ×ˢ Y i)
  have hT (i : O) : @MeasurableSet _ rectSpace (T i) :=
    smaller (Y i) (smallY i) (T i) Set.inter_subset_right
  choose D hD hgen using fun i => countable_right_support (hT i)
  have hUnion : #(⋃ i, D i) ≤ #ℝ := by
    have hOreal : #O ≤ #ℝ := hO.le.trans (Cardinal.mk_subtype_le _)
    have hs : (⨆ i, #(D i)) ≤ ℵ₀ :=
      ciSup_le' fun i => Cardinal.le_aleph0_iff_set_countable.mpr (hD i)
    calc
      #(⋃ i, D i) ≤ #O * ⨆ i, #(D i) := Cardinal.mk_iUnion_le D
      _ ≤ #ℝ * ℵ₀ := mul_le_mul' hOreal hs
      _ = #ℝ := Cardinal.mul_eq_left (Cardinal.aleph0_le_mk ℝ)
        (Cardinal.aleph0_le_mk ℝ) Cardinal.aleph0_ne_zero
  obtain ⟨C, hC, hCommon⟩ := generate_small_family source _ hUnion
  have hTCommon (i : O) : @MeasurableSet _ (MeasurableSpace.generateFrom
      (rightRectangles {B | @MeasurableSet ℝ (MeasurableSpace.generateFrom C) B})) (T i) :=
    MeasurableSpace.generateFrom_mono (rightRectangles_mono
      (fun B hB => hCommon B (Set.subset_iUnion D i hB))) _ (hgen i)
  choose a ha hstage using fun i => bounded_sections (hTCommon i)

  -- A single countable stage occurs on a cofinal set of cutoffs.
  let A := (ℵ₁ : Cardinal.{0}).ord.ToType
  let f (i : O) : A := Ordinal.enum (α := A) (· < ·)
    ⟨a i, by
      change a i < typeLT A
      rw [Ordinal.type_toType]
      exact ha i⟩
  have hf (i : O) : (Ordinal.typein (α := A) (· < ·)).toRelEmbedding (f i) = a i :=
    Ordinal.typein_enum _ _
  obtain ⟨k, hk⟩ := Cardinal.infinite_pigeonhole f (hO ▸ hinf) (by
    rw [hO, hreg.cof_ord]
    exact (Cardinal.mk_ord_toType ℵ₁).trans_lt large)
  have cofinal (j : O) : ∃ i, j < i ∧ f i = k := by
    by_contra! hj
    have hsub : f ⁻¹' {k} ⊆ Iic j := fun i hi =>
      le_of_not_gt fun hji => hj i hji hi
    exact (ne_of_lt ((Cardinal.mk_le_mk_of_subset hsub).trans_lt (smallIic j)))
      (hk.trans hO)
  let α : Ordinal.{0} := (Ordinal.typein (α := A) (· < ·)).toRelEmbedding k
  have hα : α < (ℵ₁ : Cardinal).ord := by
    exact (Ordinal.typein_lt_type (α := A) (· < ·) k).trans_eq (Ordinal.type_toType _)

  -- Regularity also bounds each small row inside an initial segment.
  let ordVal (i : O) : Ordinal.{0} := (Ordinal.typein (α := O) (· < ·)).toRelEmbedding i
  have ordVal_lt (i : O) : ordVal i < κ.ord := by
    exact (Ordinal.typein_lt_type (α := O) (· < ·) i).trans_eq (Ordinal.type_toType _)
  have hrows (x : ℝ) : {y | (x, y) ∈ S} ∈ sectionStage C α := by
    by_cases hx : x ∈ X
    · let row : Set ℝ := {y | (x, y) ∈ S}
      let pos (y : row) : O := rank ⟨y.val, (support y.property).2⟩
      let bound := ⨆ y : row, ordVal (pos y)
      have hbound : bound < κ.ord := by
        apply Ordinal.iSup_lt_of_lt_cof
        · rw [hreg.cof_ord]
          exact rows x
        · intro y
          exact ordVal_lt (pos y)
      let j : O := Ordinal.enum (α := O) (· < ·)
        ⟨bound, by
          change bound < typeLT O
          rw [Ordinal.type_toType]
          exact hbound⟩
      have hj : ordVal j = bound := Ordinal.typein_enum _ _
      have hjrow (y : row) : pos y ≤ j := by
        by_contra! hn
        have hlt : ordVal j < ordVal (pos y) :=
          (Ordinal.typein_lt_typein (· < ·)).mpr hn
        rw [hj] at hlt
        exact (not_lt_of_ge (Ordinal.le_iSup (fun z => ordVal (pos z)) y)) hlt
      obtain ⟨i, hi, hfi⟩ := cofinal (max (rank ⟨x, hx⟩) j)
      have hxi : x ∈ Y i := ⟨hx, (le_max_left _ _).trans_lt hi⟩
      have hyi (y : row) : y.val ∈ Y i :=
        ⟨(support y.property).2, ((hjrow y).trans (le_max_right _ _)).trans_lt hi⟩
      have he : {y | (x, y) ∈ T i} = {y | (x, y) ∈ S} := by
        ext y
        exact ⟨fun h => h.1, fun h => ⟨h, hxi, hyi ⟨y, h⟩⟩⟩
      have hai : a i = α := by rw [← hf i, hfi]
      simpa only [he, hai] using hstage i x
    · have he : {y | (x, y) ∈ S} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ hy => hx (support hy).1
      rw [he]
      exact empty_sectionStage C α
  exact measurable_assemble hC α hα _ hrows

end BBM

namespace BBM

open Set Function Cardinal Ordinal
open scoped Cardinal

private theorem stage_mono {C : Set (Set ℝ)} {a b : Ordinal.{0}} (hab : a ≤ b) :
    sectionStage C a ⊆ sectionStage C b := by
  intro s hs
  rw [sectionStage] at hs ⊢
  rcases hs with h | h | ⟨d, hd, h⟩ | ⟨f, hf, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨d, hd.trans_le hab, h⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨f, hf, fun n => ?_⟩))
    obtain ⟨d, hd, hn⟩ := h n
    exact ⟨d, hd.trans_le hab, hn⟩

private theorem stage_subst {D C : Set (Set ℝ)} (p : ℝ → ℝ) {b : Ordinal.{0}}
    (h : ∀ s ∈ D, p ⁻¹' s ∈ sectionStage C b) {a : Ordinal.{0}} {s : Set ℝ}
    (hs : s ∈ sectionStage D a) : p ⁻¹' s ∈ sectionStage C (b + a) := by
  induction a using WellFoundedLT.induction generalizing s with
  | ind a ih =>
    rw [sectionStage] at hs
    rcases hs with rfl | hD | ⟨d, hd, hc⟩ | ⟨f, rfl, hf⟩
    · rw [sectionStage]
      exact Or.inl rfl
    · exact stage_mono le_self_add (h _ hD)
    · rw [sectionStage]
      exact Or.inr (Or.inr (Or.inl ⟨b + d, add_lt_add_right hd b, ih d hd hc⟩))
    · rw [sectionStage]
      refine Or.inr (Or.inr (Or.inr ⟨fun n => p ⁻¹' f n, preimage_iUnion, fun n => ?_⟩))
      obtain ⟨d, hd, hn⟩ := hf n
      exact ⟨b + d, add_lt_add_right hd b, ih d hd hn⟩

/-- Simultaneously give many families a common rank, allowing each family
its own countable support. Encode a set for each column of the colorings,
thin to a single rank, then read each family on a surjective slice. -/
private theorem pack (source : AllContinuumFamiliesCountablyGenerated)
    {κ : Cardinal.{0}} (large : ℵ₁ < κ) (below : κ < #ℝ)
    {I : Type} (hI : #I < κ) {θ : I → Cardinal.{0}}
    (reg : ∀ i, (θ i).IsRegular) (small : ∀ i, θ i < κ)
    (A : (i : I) → (θ i).ord.ToType → Set ℝ) :
    ∃ a < (ℵ₁ : Cardinal).ord, ∃ C : I → Set (Set ℝ),
      (∀ i, (C i).Countable) ∧ ∀ i t, A i t ∈ sectionStage (C i) a := by
  classical
  let μ := Order.succ κ
  let L := μ.ord.ToType
  have hμ : μ.IsRegular := Cardinal.isRegular_succ (aleph0_lt_aleph_one.trans large).le
  have hL : #L = μ := Cardinal.mk_ord_toType μ
  choose d hd using fun i => onto μ (θ i) hμ (reg i)
    ((Order.succ_le_of_lt (small i)).trans_lt (Order.lt_succ κ))
  have hZ : #((I × L) × ℝ) ≤ #ℝ := by
    have hL' : #L ≤ #ℝ := hL.le.trans (Order.succ_le_of_lt below)
    have hh := Cardinal.mul_eq_self (aleph0_le_mk ℝ)
    simp only [mk_prod, Cardinal.lift_id]
    exact (mul_le_mul' ((mul_le_mul' (hI.trans below).le hL').trans_eq hh) le_rfl).trans_eq hh
  obtain ⟨e : ((I × L) × ℝ) ↪ ℝ⟩ := (Cardinal.le_def _ _).mp hZ
  let E (b : L) : Set ℝ :=
    e '' {z | z.2 ∈ A z.1.1 (d z.1.1 z.1.2 b)}
  obtain ⟨D, hD, hgen⟩ := generate_small_family source (range E)
    (mk_range_le.trans (hL.le.trans (Order.succ_le_of_lt below)))
  choose a ha hs using fun b => unary (E b) (hgen _ (mem_range_self b))
  let W := (ℵ₁ : Cardinal.{0}).ord.ToType
  let f (b : L) : W := Ordinal.enum (α := W) (· < ·)
    ⟨a b, by
      change a b < typeLT W
      rw [Ordinal.type_toType]
      exact ha b⟩
  have hf (b : L) : (Ordinal.typein (α := W) (· < ·)).toRelEmbedding (f b) = a b :=
    Ordinal.typein_enum _ _
  obtain ⟨k, hk⟩ := Cardinal.infinite_pigeonhole f (hμ.aleph0_le.trans hL.ge) (by
    rw [hL, hμ.cof_ord]
    exact (Cardinal.mk_ord_toType ℵ₁).trans_lt (large.trans (Order.lt_succ κ)))
  let α : Ordinal.{0} := (Ordinal.typein (α := W) (· < ·)).toRelEmbedding k
  have hα : α < (ℵ₁ : Cardinal).ord :=
    (Ordinal.typein_lt_type (α := W) (· < ·) k).trans_eq (Ordinal.type_toType _)
  choose j hj using fun i => hd i (f ⁻¹' {k}) (hk.trans hL)
  let p (i : I) (y : ℝ) := e ((i, j i), y)
  let C (i : I) := Set.preimage (p i) '' D
  refine ⟨α, hα, C, fun i => hD.image _, fun i t => ?_⟩
  obtain ⟨b, hb, hbt⟩ := hj i t
  have hab : a b = α := by rw [← hf b, show f b = k from hb]
  have he : p i ⁻¹' E b = A i t := by
    ext y
    change e ((i, j i), y) ∈ e '' _ ↔ _
    rw [e.injective.mem_set_image]
    change y ∈ A i (d i (j i) b) ↔ _
    rw [hbt]
  have hbase (s : Set ℝ) (hs' : s ∈ D) : p i ⁻¹' s ∈ sectionStage (C i) 0 := by
    rw [sectionStage]
    exact Or.inr (Or.inl (Set.mem_image_of_mem _ hs'))
  simpa only [zero_add, hab, he] using stage_subst (p i) hbase (hs b)

/-- Pad a single smaller family to regular size and apply the packing lemma. -/
private theorem compress (source : AllContinuumFamiliesCountablyGenerated)
    {κ : Cardinal.{0}} (large : ℵ₁ < κ) (below : κ < #ℝ)
    (lim : ∀ μ, κ ≠ Order.succ μ) (D : Set (Set ℝ)) (hD : #D < κ) :
    ∃ b < (ℵ₁ : Cardinal).ord, ∃ C : Set (Set ℝ),
      C.Countable ∧ ∀ s ∈ D, s ∈ sectionStage C b := by
  classical
  let ν := Order.succ (max ℵ₀ #D)
  have hν : ν < κ :=
    lt_of_le_of_ne (Order.succ_le_of_lt (max_lt (aleph0_lt_aleph_one.trans large) hD))
      (lim _).symm
  have hνreg : ν.IsRegular := Cardinal.isRegular_succ (le_max_left _ _)
  have hle : #D ≤ #(ν.ord.ToType) := by
    rw [mk_ord_toType]
    exact (le_max_right _ _).trans (Order.le_succ _)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hle
  let A := Function.extend e (fun s : D => s.val) (fun _ => ∅)
  have hU : #Unit < κ := by
    rw [mk_unit]
    exact one_lt_aleph0.trans (aleph0_lt_aleph_one.trans large)
  obtain ⟨b, hb, C, hC, hs⟩ := pack source large below hU (θ := fun _ => ν)
    (fun _ => hνreg) (fun _ => hν) (fun _ => A)
  refine ⟨b, hb, C (), hC (), fun s h => ?_⟩
  have he : A (e ⟨s, h⟩) = s := e.injective.extend_apply _ _ ⟨s,h⟩
  exact he ▸ hs () (e ⟨s,h⟩)

/-- If the side is singular, it is strictly below the continuum. Two uses of
packing suffice. The second compresses the union of the first supports. -/
private theorem singularSide (source : AllContinuumFamiliesCountablyGenerated)
    (X : Set ℝ) (large : ℵ₁ < #X) (lim : ∀ μ : Cardinal.{0}, #X ≠ Order.succ μ)
    (sing : ¬ (#X).IsRegular) (S : Set (ℝ × ℝ)) (support : S ⊆ X ×ˢ X) :
    @MeasurableSet _ rectSpace S := by
  classical
  obtain ⟨A, B, hA, hB, E, hE⟩ := has_eval source
  have hc : (#ℝ).IsRegular := by
    rw [Cardinal.mk_real]
    exact regular_of_eval A B hA hB E hE
  have below : #X < #ℝ := lt_of_le_of_ne (Cardinal.mk_subtype_le _) (fun eq =>
    sing (eq.symm ▸ hc))
  obtain ⟨I, θ, F, hI, reg, small, hF⟩ := cover X large lim sing
  let row (x : ℝ) := {y | (x,y) ∈ S}
  obtain ⟨a, ha, D, hD, hs⟩ := pack source large below hI reg small
    (fun i t => row (F i t).val)
  have hUnion : #(⋃ i, D i) < #X := by
    have hinf := aleph0_lt_aleph_one.trans large
    have hs' : (⨆ i, #(D i)) ≤ ℵ₀ :=
      ciSup_le' fun i => Cardinal.le_aleph0_iff_set_countable.mpr (hD i)
    exact (Cardinal.mk_iUnion_le D).trans_lt
      (Cardinal.mul_lt_of_lt hinf.le hI (hs'.trans_lt hinf))
  obtain ⟨b, hb, C, hC, hgen⟩ := compress source large below lim _ hUnion
  have hab : b + a < (ℵ₁ : Cardinal).ord := by
    rw [Cardinal.lt_ord, Ordinal.card_add]
    exact Cardinal.add_lt_of_lt aleph0_lt_aleph_one.le
      (Cardinal.lt_ord.mp hb) (Cardinal.lt_ord.mp ha)
  have hrows (x : ℝ) : row x ∈ sectionStage C (b + a) := by
    by_cases hx : x ∈ X
    · obtain ⟨i, t, ht⟩ := hF ⟨x, hx⟩
      have hbase (s : Set ℝ) (h : s ∈ D i) : id ⁻¹' s ∈ sectionStage C b :=
        hgen s (Set.subset_iUnion D i h)
      have hr : row (F i t).val ∈ sectionStage C (b + a) := stage_subst id hbase (hs i t)
      rw [ht] at hr
      exact hr
    · have he : row x = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ hy => hx (support hy).1
      rw [he]
      exact empty_sectionStage C _
  exact measurable_assemble hC _ hab row hrows

end BBM

theorem result : OMA.R_mo_258842_R2.H2 := by
  intro source X large lim _ smaller S support rows
  by_cases reg : (Cardinal.mk X).IsRegular
  · exact BBM.regularSide source X large reg smaller S support rows
  · exact BBM.singularSide source X large lim reg S support

end Child1

theorem OMA.solution : type_of% @OMA.S_mo_258842.main := OMA.R_mo_258842_R2.main Child0.result Child1.result
