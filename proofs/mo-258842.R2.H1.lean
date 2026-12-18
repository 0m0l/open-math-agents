import OMAReductions.R_mo_258842_R2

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

theorem OMA.solution : OMA.R_mo_258842_R2.H1 := by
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
