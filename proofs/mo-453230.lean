import OMAStatements.S_mo_453230

open Set Function TopologicalSpace MeasureTheory

namespace MO453230

private abbrev Baire := ℕ → ℕ
private abbrev Node := List ℕ

private def cyl (l : Node) : Set Baire :=
  PiNat.cylinder (fun k => l[k]?.getD 0) l.length

private theorem mem_cyl {l : Node} {y : Baire} :
    y ∈ cyl l ↔ ∀ k (hk : k < l.length), y k = l[k] := by
  rw [cyl, PiNat.mem_cylinder_iff]
  constructor <;> intro h k hk <;>
    simpa only [List.getElem?_eq_getElem hk, Option.getD_some] using h k hk

private theorem cyl_open (l : Node) : IsOpen (cyl l) :=
  PiNat.isOpen_cylinder _ _ _

@[simp] private theorem mem_cyl_nil (y : Baire) : y ∈ cyl [] :=
  mem_cyl.mpr (by simp)

private theorem mem_cyl_snoc {l : Node} {j : ℕ} {y : Baire} :
    y ∈ cyl (l ++ [j]) ↔ y ∈ cyl l ∧ y l.length = j := by
  rw [mem_cyl, mem_cyl]
  constructor
  · intro h
    refine ⟨fun k hk => ?_, ?_⟩
    · have h' := h k (by simp; omega)
      rwa [List.getElem_append_left hk] at h'
    · simpa using h l.length (by simp)
  · rintro ⟨h, hj⟩ k hk
    by_cases hlt : k < l.length
    · simpa only [List.getElem_append_left hlt] using h k hlt
    · have he : k = l.length := by simp at hk; omega
      subst k
      simpa using hj

private def initialSegment (y : Baire) : ℕ → Node
  | 0 => []
  | n + 1 => initialSegment y n ++ [y n]

@[simp] private theorem initialSegment_length (y : Baire) (n : ℕ) : (initialSegment y n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [initialSegment, ih]

private theorem mem_cyl_initialSegment (f y : Baire) (n : ℕ) :
    y ∈ cyl (initialSegment f n) ↔ y ∈ PiNat.cylinder f n := by
  induction n with
  | zero => simp [initialSegment, PiNat.cylinder_zero]
  | succ n ih =>
    rw [initialSegment, mem_cyl_snoc, initialSegment_length, ih, PiNat.mem_cylinder_iff,
      PiNat.mem_cylinder_iff]
    constructor
    · rintro ⟨h, hn⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact h _ hk
      · exact hn
    · intro h
      exact ⟨fun k hk => h k (Nat.lt_succ_of_lt hk), h n (Nat.lt_succ_self n)⟩

private theorem cyl_basis : IsTopologicalBasis (range cyl) := by
  convert PiNat.isTopologicalBasis_cylinders (E := fun _ => ℕ) using 1
  ext s
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨_, _, rfl⟩
  · rintro ⟨y, n, rfl⟩
    exact ⟨initialSegment y n, Set.ext fun z => mem_cyl_initialSegment y z n⟩

private theorem exists_cyl_subset {u : Set Baire} {y : Baire}
    (h : y ∈ u) (hu : IsOpen u) : ∃ l, y ∈ cyl l ∧ cyl l ⊆ u := by
  obtain ⟨_, ⟨l, rfl⟩, hyl, hlu⟩ := cyl_basis.exists_subset_of_mem_open h hu
  exact ⟨l, hyl, hlu⟩

private def rect (ij : Node × Node) : Set (Baire × Baire) :=
  cyl ij.1 ×ˢ cyl ij.2

private theorem exists_rect_subset {u : Set (Baire × Baire)} {z : Baire × Baire}
    (h : z ∈ u) (hu : IsOpen u) : ∃ ij, z ∈ rect ij ∧ rect ij ⊆ u := by
  obtain ⟨_, ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩, hz, hs⟩ :=
    (cyl_basis.prod cyl_basis).exists_subset_of_mem_open h hu
  exact ⟨(i, j), hz, hs⟩

private noncomputable def pack {ι : Type*} [Encodable ι] (f : ι → ℕ) : Baire :=
  fun k => (@Encodable.decode ι _ k).elim 0 f

@[simp] private theorem pack_encode {ι : Type*} [Encodable ι] (f : ι → ℕ) (i : ι) :
    pack f (Encodable.encode i) = f i := by rw [pack, Encodable.encodek]; rfl

private def row {ι : Type*} [Encodable ι] (p : Baire) (i : ι) : Baire :=
  fun n => p (Encodable.encode (i, n))

private theorem row_continuous {ι : Type*} [Encodable ι] (i : ι) :
    Continuous (fun p : Baire => row p i) :=
  continuous_pi fun _ => continuous_apply _

private theorem row_surjective {ι : Type*} [Encodable ι] :
    Surjective (fun p : Baire => fun i : ι => row p i) := by
  intro a
  refine ⟨pack (fun k : ι × ℕ => a k.1 k.2), ?_⟩
  funext i n
  simp only [row, pack_encode]

private def branchSet (a : Node → Set Baire) : Set Baire :=
  {x | ∃ y : Baire, ∀ l, y ∈ cyl l → x ∉ a l}

private def SouslinCoanalytic (s : Set Baire) : Prop :=
  ∃ a : Node → Set Baire, (∀ l, AnalyticSet (a l)) ∧ s = branchSet a

/-- An open condition on a branch can be refined to basic cylinders. -/
private theorem souslin_of_open_scheme {ι : Type*} [Countable ι]
    (u : ι → Set Baire) (a : ι → Set Baire) (hu : ∀ i, IsOpen (u i))
    (ha : ∀ i, AnalyticSet (a i)) :
    SouslinCoanalytic {x | ∃ y : Baire, ∀ i, y ∈ u i → x ∉ a i} := by
  classical
  let b (l : Node) := ⋃ i : ι, if cyl l ⊆ u i then a i else ∅
  refine ⟨b, fun l => AnalyticSet.iUnion (fun i => ?_), ?_⟩
  · split_ifs
    · exact ha i
    · exact analyticSet_empty
  · ext x
    change (∃ y, ∀ i, y ∈ u i → x ∉ a i) ↔ ∃ y, ∀ l, y ∈ cyl l → x ∉ b l
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y, fun l hl hx => ?_⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      by_cases hi' : cyl l ⊆ u i
      · exact hy i (hi' hl) (by simpa [hi'] using hi)
      · simp [hi'] at hi
    · rintro ⟨y, hy⟩
      refine ⟨y, fun i hi hx => ?_⟩
      obtain ⟨l, hl, hsub⟩ := exists_cyl_subset hi (hu i)
      exact hy l hl (mem_iUnion.mpr ⟨i, by simpa [hsub] using hx⟩)

private theorem souslin_compl_of_analytic {s : Set Baire} (hs : AnalyticSet s) :
    SouslinCoanalytic sᶜ := by
  convert souslin_of_open_scheme (fun _ : Unit => (univ : Set Baire))
    (fun _ => s) (fun _ => isOpen_univ) (fun _ => hs) using 1
  ext x
  simp

private theorem souslin_iInter {s : ℕ → Set Baire} (hs : ∀ i, SouslinCoanalytic (s i)) :
    SouslinCoanalytic (⋂ i, s i) := by
  choose a ha heq using hs
  let u (il : ℕ × Node) := (fun y : Baire => row y il.1) ⁻¹' cyl il.2
  let b (il : ℕ × Node) := a il.1 il.2
  convert souslin_of_open_scheme u b
    (fun il => (cyl_open _).preimage (row_continuous il.1)) (fun il => ha _ _) using 1
  ext x
  simp only [mem_iInter, heq, branchSet, mem_ofPred_eq]
  constructor
  · intro hx
    choose ys hys using hx
    obtain ⟨y, hy⟩ := row_surjective ys
    refine ⟨y, fun ⟨i, l⟩ hl => hys i l ?_⟩
    change row y i ∈ cyl l at hl
    rwa [← congrFun hy i]
  · rintro ⟨y, hy⟩ i
    exact ⟨row y i, fun l hl => hy (i, l) hl⟩

private theorem souslin_iUnion {s : ℕ → Set Baire} (hs : ∀ i, SouslinCoanalytic (s i)) :
    SouslinCoanalytic (⋃ i, s i) := by
  choose a ha heq using hs
  let tail (y : Baire) : Baire := fun n => y (n + 1)
  let u (il : ℕ × Node) := {y : Baire | y 0 = il.1} ∩ tail ⁻¹' cyl il.2
  let b (il : ℕ × Node) := a il.1 il.2
  have hopen (il : ℕ × Node) : IsOpen (u il) := by
    change IsOpen ((fun y : Baire => y 0) ⁻¹' ({il.1} : Set ℕ) ∩ tail ⁻¹' cyl il.2)
    exact ((isOpen_discrete _).preimage (continuous_apply 0)).inter
      ((cyl_open il.2).preimage (continuous_pi fun n => continuous_apply (n + 1)))
  convert souslin_of_open_scheme u b hopen (fun il => ha _ _) using 1
  ext x
  simp only [mem_iUnion, heq, branchSet, mem_ofPred_eq]
  constructor
  · rintro ⟨i, y, hy⟩
    let z : Baire := fun n => Nat.casesOn n i y
    refine ⟨z, fun ⟨j, l⟩ hj => ?_⟩
    change i = j ∧ y ∈ cyl l at hj
    exact hj.1 ▸ hy l hj.2
  · rintro ⟨y, hy⟩
    exact ⟨y 0, tail y, fun l hl => hy (y 0, l) ⟨rfl, hl⟩⟩

private noncomputable def failures (C : Set (Baire × Baire)) (l : Node) : Set Baire := by
  classical
  exact ⋃ i : Node, if rect (i, l) ⊆ Cᶜ then cyl i else ∅

private theorem failures_open (C : Set (Baire × Baire)) (l : Node) : IsOpen (failures C l) := by
  classical
  apply isOpen_iUnion
  intro i
  split_ifs
  · exact cyl_open i
  · exact isOpen_empty

private theorem closed_projection_eq {C : Set (Baire × Baire)} (hC : IsClosed C) :
    Prod.fst '' C = branchSet (failures C) := by
  classical
  ext x
  constructor
  · rintro ⟨⟨_, y⟩, hxy, rfl⟩
    refine ⟨y, fun l hl hx => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    by_cases hsub : rect (i, l) ⊆ Cᶜ
    · exact hsub ⟨by simpa [hsub] using hi, hl⟩ hxy
    · simp [hsub] at hi
  · rintro ⟨y, hy⟩
    refine ⟨(x, y), ?_, rfl⟩
    by_contra hxy
    obtain ⟨⟨i, l⟩, hmem, hsub⟩ := exists_rect_subset
      (show (x, y) ∈ Cᶜ from hxy) hC.isOpen_compl
    exact hy l hmem.2 (mem_iUnion.mpr ⟨i, by simpa [hsub] using hmem.1⟩)

private theorem analytic_closed_projection {s : Set Baire} (hs : AnalyticSet s) :
    ∃ C : Set (Baire × Baire), IsClosed C ∧ Prod.fst '' C = s := by
  rw [AnalyticSet] at hs
  rcases hs with rfl | ⟨f, hf, rfl⟩
  · exact ⟨∅, isClosed_empty, image_empty _⟩
  · refine ⟨{z | z.1 = f z.2}, isClosed_eq continuous_fst (hf.comp continuous_snd), ?_⟩
    ext x
    constructor
    · rintro ⟨⟨_, y⟩, hy, rfl⟩
      exact ⟨y, hy.symm⟩
    · rintro ⟨y, rfl⟩
      exact ⟨(f y, y), rfl, rfl⟩

private theorem souslin_of_analytic {s : Set Baire} (hs : AnalyticSet s) :
    SouslinCoanalytic s := by
  obtain ⟨C, hC, rfl⟩ := analytic_closed_projection hs
  borelize Baire
  exact ⟨failures C, fun l => (failures_open C l).measurableSet.analyticSet,
    closed_projection_eq hC⟩

private theorem generated_souslin {s : Set Baire}
    (hs : MeasurableSet[MeasurableSpace.generateFrom {t | AnalyticSet t}] s) :
    SouslinCoanalytic s := by
  suffices SouslinCoanalytic s ∧ SouslinCoanalytic sᶜ from this.1
  induction hs with
  | basic t ht => exact ⟨souslin_of_analytic ht, souslin_compl_of_analytic ht⟩
  | empty => exact ⟨souslin_of_analytic analyticSet_empty,
      souslin_compl_of_analytic analyticSet_empty⟩
  | compl t _ ih => exact ⟨ih.2, by simpa only [compl_compl] using ih.1⟩
  | iUnion f _ ih =>
    exact ⟨souslin_iUnion (fun n => (ih n).1),
      by rw [compl_iUnion]; exact souslin_iInter (fun n => (ih n).2)⟩


private theorem initialSegment_eq_of_mem_cyl {y : Baire} {l : Node} (hy : y ∈ cyl l) :
    initialSegment y l.length = l := by
  apply List.ext_getElem (initialSegment_length _ _)
  intro k hk hkl
  have hp := (mem_cyl_initialSegment y y l.length).mpr (PiNat.self_mem_cylinder _ _)
  exact ((mem_cyl.mp hp) k hk).symm.trans ((mem_cyl.mp hy) k hkl)

/-- Finite complete measures are closed under the Souslin operation.
A measurable hull of the points admitting a branch through each node is chosen.
Its difference from the union of the child hulls is null. Outside the countable
union of these differences, the root hull admits a branch. -/
private theorem branchSet_measurable [MeasurableSpace Baire] (μ : Measure Baire)
    [IsFiniteMeasure μ] [μ.IsComplete] {a : Node → Set Baire}
    (ha : ∀ l, MeasurableSet (a l)) : MeasurableSet (branchSet a) := by
  classical
  let R (l : Node) : Set Baire :=
    {x | ∃ y : Baire, y ∈ cyl l ∧ ∀ k, y ∈ cyl k → x ∉ a k}
  let H (l : Node) := toMeasurable μ (R l) ∩ (a l)ᶜ
  let E (l : Node) := H l \ ⋃ j : ℕ, H (l ++ [j])
  let bad := ⋃ l, E l
  have hRH (l : Node) : R l ⊆ H l := by
    intro x hx
    refine ⟨subset_toMeasurable μ _ hx, ?_⟩
    obtain ⟨y, hy, h⟩ := hx
    exact h l hy
  have hH (l : Node) : MeasurableSet (H l) :=
    (measurableSet_toMeasurable μ (R l)).inter (ha l).compl
  have hE (l : Node) : MeasurableSet (E l) :=
    (hH l).diff (MeasurableSet.iUnion fun _ => hH _)
  have hE_null (l : Node) : μ (E l) = 0 := by
    have hsub : E l ⊆ toMeasurable μ (R l) := fun _ hx => hx.1.1
    have hdisj : R l ∩ E l = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨⟨y, hy, h⟩, hx⟩
      have hchild : x ∈ R (l ++ [y l.length]) :=
        ⟨y, mem_cyl_snoc.mpr ⟨hy, rfl⟩, h⟩
      exact hx.2 (mem_iUnion.mpr ⟨_, hRH _ hchild⟩)
    calc
      μ (E l) = μ (toMeasurable μ (R l) ∩ E l) := by rw [inter_eq_right.mpr hsub]
      _ = μ (R l ∩ E l) := Measure.measure_toMeasurable_inter (hE l) (measure_ne_top μ _)
      _ = 0 := by rw [hdisj, measure_empty]
  have hbad : μ bad = 0 := measure_iUnion_null hE_null
  have hroot : branchSet a = R [] := by
    ext x
    simp only [branchSet, R, mem_ofPred_eq, mem_cyl_nil, true_and]
  have hbranch : H [] \ bad ⊆ branchSet a := by
    rintro x ⟨hxroot, hxbad⟩
    have step (l : Node) (hx : x ∈ H l) : ∃ j : ℕ, x ∈ H (l ++ [j]) := by
      apply mem_iUnion.mp
      by_contra h
      exact hxbad (mem_iUnion.mpr ⟨l, hx, h⟩)
    let next (l : Node) := if hx : x ∈ H l then Classical.choose (step l hx) else 0
    let nodes : ℕ → Node := Nat.rec [] (fun _ l => l ++ [next l])
    let y : Baire := fun n => next (nodes n)
    have hnodes (n : ℕ) : nodes n = initialSegment y n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        change nodes n ++ [y n] = initialSegment y n ++ [y n]
        rw [ih]
    have hxnode (n : ℕ) : x ∈ H (nodes n) := by
      induction n with
      | zero => exact hxroot
      | succ n ih =>
        change x ∈ H (nodes n ++ [next (nodes n)])
        simpa only [next, dif_pos ih] using Classical.choose_spec (step (nodes n) ih)
    refine ⟨y, fun l hl => ?_⟩
    have hx := hxnode l.length
    rw [hnodes, initialSegment_eq_of_mem_cyl hl] at hx
    exact hx.2
  have hsmall : MeasurableSet (H [] \ bad) :=
    (hH []).diff (measurableSet_of_null hbad)
  have hrest : μ (branchSet a \ (H [] \ bad)) = 0 := by
    apply measure_mono_null _ hbad
    rintro x ⟨hx, hnot⟩
    exact not_not.mp (fun h => hnot ⟨hRH [] (hroot ▸ hx), h⟩)
  rw [← union_sdiff_cancel hbranch]
  exact hsmall.union (measurableSet_of_null hrest)

private theorem branchSet_nullMeasurable [MeasurableSpace Baire] (μ : Measure Baire)
    [IsFiniteMeasure μ] {a : Node → Set Baire} (ha : ∀ l, NullMeasurableSet (a l) μ) :
    NullMeasurableSet (branchSet a) μ := by
  have hfin : IsFiniteMeasure μ.completion := ⟨measure_lt_top μ univ⟩
  exact @branchSet_measurable (@NullMeasurableSpace.instMeasurableSpace Baire _ μ)
    μ.completion hfin (Measure.completion.isComplete μ) a ha

private theorem analytic_nullMeasurable [MeasurableSpace Baire] [BorelSpace Baire]
    {s : Set Baire} (hs : AnalyticSet s) (μ : Measure Baire) [IsFiniteMeasure μ] :
    NullMeasurableSet s μ := by
  obtain ⟨C, hC, rfl⟩ := analytic_closed_projection hs
  rw [closed_projection_eq hC]
  exact branchSet_nullMeasurable μ (fun l => (failures_open C l).measurableSet.nullMeasurableSet)

/-- A parameter selects the basic open rectangles excluded from the closed set. -/
private def universalClosed : Set (Baire × (Baire × Baire)) :=
  {z | ∀ ij : Node × Node, z.1 (Encodable.encode ij) ≠ 0 → z.2 ∉ rect ij}

private theorem universalClosed_isClosed : IsClosed universalClosed := by
  have heq : universalClosedᶜ = ⋃ ij : Node × Node,
      {p : Baire | p (Encodable.encode ij) ≠ 0} ×ˢ rect ij := by
    ext z
    simp only [universalClosed, mem_compl_iff, mem_ofPred_eq, mem_iUnion, mem_prod,
      not_forall, not_not, exists_prop]
  rw [← isOpen_compl_iff, heq]
  apply isOpen_iUnion
  intro ij
  change IsOpen (((fun p : Baire => p (Encodable.encode ij)) ⁻¹' {n : ℕ | n ≠ 0}) ×ˢ rect ij)
  exact ((isOpen_discrete _).preimage (continuous_apply _)).prod
    ((cyl_open _).prod (cyl_open _))

private theorem universalClosed_section {C : Set (Baire × Baire)} (hC : IsClosed C) :
    ∃ p : Baire, ∀ z, (p, z) ∈ universalClosed ↔ z ∈ C := by
  classical
  let p := pack (fun ij : Node × Node => if rect ij ⊆ Cᶜ then 1 else 0)
  refine ⟨p, fun z => ?_⟩
  have hp (ij : Node × Node) : p (Encodable.encode ij) ≠ 0 ↔ rect ij ⊆ Cᶜ := by
    dsimp only [p]
    rw [pack_encode]
    split_ifs <;> simp_all
  constructor
  · intro hz
    by_contra hn
    obtain ⟨ij, hz', hij⟩ := exists_rect_subset (show z ∈ Cᶜ from hn) hC.isOpen_compl
    exact hz ij ((hp ij).mpr hij) hz'
  · intro hz ij hij hz'
    exact ((hp ij).mp hij hz') hz

private def universalAnalytic : Set (Baire × Baire) :=
  (fun z : Baire × (Baire × Baire) => (z.1, z.2.1)) '' universalClosed

private theorem universalAnalytic_analytic : AnalyticSet universalAnalytic :=
  universalClosed_isClosed.analyticSet.image_of_continuous
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))

private theorem universalAnalytic_section {s : Set Baire} (hs : AnalyticSet s) :
    ∃ p : Baire, ∀ x, (p, x) ∈ universalAnalytic ↔ x ∈ s := by
  obtain ⟨C, hC, rfl⟩ := analytic_closed_projection hs
  obtain ⟨p, hp⟩ := universalClosed_section hC
  refine ⟨p, fun x => ?_⟩
  constructor
  · rintro ⟨⟨_, x', y⟩, hz, heq⟩
    cases heq
    exact ⟨(x', y), (hp _).mp hz, rfl⟩
  · rintro ⟨⟨_, y⟩, hz, rfl⟩
    exact ⟨(p, _, y), (hp _).mpr hz, rfl⟩

private def diagonalLeaves (l : Node) : Set Baire :=
  (fun x : Baire => (row x l, x)) ⁻¹' universalAnalytic

private theorem diagonalLeaves_analytic (l : Node) : AnalyticSet (diagonalLeaves l) :=
  universalAnalytic_analytic.preimage ((row_continuous l).prodMk continuous_id)

private theorem diagonal_not_souslin : ¬ SouslinCoanalytic (branchSet diagonalLeaves)ᶜ := by
  rintro ⟨a, ha, heq⟩
  choose code hcode using fun l => universalAnalytic_section (ha l)
  obtain ⟨p, hp⟩ := row_surjective code
  have hleaf (l : Node) : p ∈ diagonalLeaves l ↔ p ∈ a l := by
    change (row p l, p) ∈ universalAnalytic ↔ _
    have hr : row p l = code l := congrFun hp l
    rw [hr]
    exact hcode l p
  have hdiag : p ∈ branchSet diagonalLeaves ↔ p ∈ branchSet a := by
    simp only [branchSet, mem_ofPred_eq, hleaf]
  have hnot : p ∉ branchSet diagonalLeaves ↔ p ∈ branchSet diagonalLeaves :=
    (show p ∈ (branchSet diagonalLeaves)ᶜ ↔ p ∈ branchSet a from Set.ext_iff.mp heq p)
      |>.trans hdiag.symm
  by_cases h : p ∈ branchSet diagonalLeaves
  · exact hnot.mpr h h
  · exact h (hnot.mp h)

open OMA.S_mo_453230

private theorem diagonal_universally_measurable :
    MeasurableSet[universalCompletion Baire] (branchSet diagonalLeaves)ᶜ := by
  intro μ hμ
  let : MeasurableSpace Baire := borel Baire
  have : BorelSpace Baire := ⟨rfl⟩
  have : IsFiniteMeasure μ := hμ
  exact (branchSet_nullMeasurable μ fun l => analytic_nullMeasurable (diagonalLeaves_analytic l) μ).compl

universe u

/-- Transport the Baire-space counterexample to the universe of the claim. -/
private theorem baireLift_mismatch :
    MeasurableSpace.generateFrom {s : Set (ULift.{u} Baire) | AnalyticSet s} ≠
      universalCompletion (ULift.{u} Baire) := by
  let e : ULift.{u} Baire ≃ₜ Baire := Homeomorph.ulift
  let D := (branchSet diagonalLeaves)ᶜ
  let s := e ⁻¹' D
  have hU : MeasurableSet[universalCompletion (ULift.{u} Baire)] s := by
    intro μ hμ
    let : MeasurableSpace Baire := borel Baire
    let : MeasurableSpace (ULift.{u} Baire) := borel (ULift.{u} Baire)
    have : BorelSpace Baire := ⟨rfl⟩
    have : BorelSpace (ULift.{u} Baire) := ⟨rfl⟩
    have : IsFiniteMeasure μ := hμ
    have hmap := μ.isFiniteMeasure_map e
    have hD : NullMeasurableSet D (μ.map e) := diagonal_universally_measurable _ hmap
    exact hD.preimage (e.continuous.measurable.quasiMeasurePreserving μ)
  intro heq
  have hgen : MeasurableSet[MeasurableSpace.generateFrom
      {s : Set (ULift.{u} Baire) | AnalyticSet s}] s := heq.symm ▸ hU
  have hmap : MeasurableSpace.generateFrom {s : Set (ULift.{u} Baire) | AnalyticSet s} ≤
      MeasurableSpace.map e.symm (MeasurableSpace.generateFrom {s : Set Baire | AnalyticSet s}) :=
    MeasurableSpace.generateFrom_le fun _ ht =>
      MeasurableSpace.measurableSet_generateFrom (AnalyticSet.preimage ht e.symm.continuous)
  have hpre : MeasurableSet[MeasurableSpace.generateFrom {s : Set Baire | AnalyticSet s}]
      (e.symm ⁻¹' s) := hmap s hgen
  have he : e.symm ⁻¹' s = D := by
    ext x
    simp [s]
  rw [he] at hpre
  exact diagonal_not_souslin (generated_souslin hpre)

end MO453230

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453230.main) := by
  intro h
  refine MO453230.baireLift_mismatch (@h (ULift MO453230.Baire) _ ?_)
  exact Homeomorph.ulift.isClosedEmbedding.polishSpace
