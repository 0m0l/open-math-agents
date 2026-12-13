import OMAStatements.S_mo_207694

open OMA.S_mo_207694

private theorem snoc_diagram_iff {A B : Type*} [LinearOrder A] [LinearOrder B]
    {n : ℕ} {a : Fin n → A} {b : Fin n → B} {x : A} {y : B} :
    Diagram (Fin.snoc a x) (Fin.snoc b y) ↔
      Diagram a b ∧ (∀ i, a i < x ↔ b i < y) ∧ (∀ i, x < a i ↔ y < b i) := by
  constructor
  · intro h
    refine ⟨fun i j => ?_, fun i => ?_, fun i => ?_⟩
    · simpa using h i.castSucc j.castSucc
    · simpa using h i.castSucc (Fin.last n)
    · simpa using h (Fin.last n) i.castSucc
  · rintro ⟨h, hl, hr⟩ i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp
      · simpa using hr j
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa using hl i
      · simpa using h i j

private noncomputable def cutValues {A : Type*} {n : ℕ} (a : Fin n → A)
    (p : Fin n → Prop) : Finset A := by
  classical
  exact (Finset.univ.filter p).image a

private theorem mem_cutValues {A : Type*} {n : ℕ} {a : Fin n → A} {p : Fin n → Prop}
    {v : A} : v ∈ cutValues a p ↔ ∃ i, p i ∧ a i = v := by
  classical
  simp [cutValues]

private theorem forall_mem_cutValues {A : Type*} {n : ℕ} {a : Fin n → A} {p : Fin n → Prop}
    {q : A → Prop} : (∀ v ∈ cutValues a p, q v) ↔ ∀ i, p i → q (a i) := by
  constructor
  · exact fun h i hi => h _ (mem_cutValues.mpr ⟨i, hi, rfl⟩)
  · intro h v hv
    obtain ⟨i, hi, rfl⟩ := mem_cutValues.mp hv
    exact h i hi

/-- Away from the parameters, the lower and upper sides of the cut determine the diagram. -/
private theorem snoc_diagram_iff_cut {A B : Type*} [LinearOrder A] [LinearOrder B]
    {n : ℕ} {a : Fin n → A} {b : Fin n → B} {x : A} {y : B}
    (h : Diagram a b) (hx : ∀ i, x ≠ a i) :
    Diagram (Fin.snoc a x) (Fin.snoc b y) ↔
      (∀ v ∈ cutValues b (fun i => a i < x), v < y) ∧
      (∀ v ∈ cutValues b (fun i => x < a i), y < v) := by
  rw [snoc_diagram_iff, forall_mem_cutValues, forall_mem_cutValues]
  refine ⟨fun ⟨_, hl, hr⟩ => ⟨fun i => (hl i).mp, fun i => (hr i).mp⟩, ?_⟩
  rintro ⟨hl, hr⟩
  refine ⟨h, fun i => ⟨hl i, ?_⟩, fun i => ⟨hr i, ?_⟩⟩
  · intro hy
    exact (lt_or_gt_of_ne (hx i)).resolve_left (fun hxi => (hr i hxi).not_gt hy)
  · intro hy
    exact (lt_or_gt_of_ne (hx i)).resolve_right (fun hix => (hl i hix).not_gt hy)

private theorem extend_diagram {A B : Type*} [LinearOrder A] [LinearOrder B]
    [DenselyOrdered B] [NoMinOrder B] [NoMaxOrder B] [Nonempty B]
    {n : ℕ} (a : Fin n → A) (b : Fin n → B) (h : Diagram a b) (x : A) :
    ∃ y, Diagram (Fin.snoc a x) (Fin.snoc b y) := by
  by_cases hx : ∃ i, x = a i
  · obtain ⟨i, rfl⟩ := hx
    exact ⟨b i, snoc_diagram_iff.mpr ⟨h, fun j => h j i, fun j => h i j⟩⟩
  · let lo := cutValues b (fun i => a i < x)
    let hi := cutValues b (fun i => x < a i)
    have separated : ∀ v ∈ lo, ∀ w ∈ hi, v < w := by
      intro v hv w hw
      obtain ⟨i, hix, rfl⟩ := mem_cutValues.mp hv
      obtain ⟨j, hxj, rfl⟩ := mem_cutValues.mp hw
      exact (h i j).mp (hix.trans hxj)
    obtain ⟨y, hy⟩ := Order.exists_between_finsets lo hi separated
    exact ⟨y, (snoc_diagram_iff_cut h (fun i heq => hx ⟨i, heq⟩)).mpr hy⟩

private theorem holds_iff_of_diagram {A B : Type*} [LinearOrder A] [LinearOrder B]
    [DenselyOrdered A] [DenselyOrdered B] [NoMinOrder A] [NoMaxOrder A]
    [NoMinOrder B] [NoMaxOrder B] [Nonempty A] [Nonempty B]
    {n : ℕ} (f : Form n) (a : Fin n → A) (b : Fin n → B) (h : Diagram a b) :
    Holds f a ↔ Holds f b := by
  induction f with
  | lt i j => exact h i j
  | neg f ih => exact not_congr (ih a b h)
  | allOf f ih => exact forall_congr' (fun k => ih k a b h)
  | ex f ih =>
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨y, hy⟩ := extend_diagram a b h x
        exact ⟨y, (ih _ _ hy).mp hx⟩
      · rintro ⟨y, hy⟩
        obtain ⟨x, hx⟩ := extend_diagram b a (fun i j => (h i j).symm) y
        exact ⟨x, (ih _ _ (fun i j => (hx i j).symm)).mpr hy⟩

private theorem optional_max {A : Type*} [LinearOrder A] (s : Finset A) :
    ∃ b : Option A, ∀ x, (∀ a ∈ b, a < x) ↔ ∀ a ∈ s, a < x := by
  by_cases hs : s.Nonempty
  · exact ⟨some (s.max' hs), fun x => by simp⟩
  · exact ⟨none, fun x => by simp [Finset.not_nonempty_iff_eq_empty.mp hs]⟩

private def orderCell {A : Type*} [LinearOrder A] {n : ℕ} (a : Fin n → A) (x : A) :
    Set A :=
  {y | Diagram (Fin.snoc a x) (Fin.snoc a y)}

private theorem orderCell_piece {A : Type*} [LinearOrder A] {n : ℕ} (a : Fin n → A)
    (x : A) : Piece (orderCell a x) := by
  by_cases hx : ∃ i, x = a i
  · obtain ⟨i, rfl⟩ := hx
    left
    refine ⟨a i, Set.ext fun y => ?_⟩
    change Diagram (Fin.snoc a (a i)) (Fin.snoc a y) ↔ y = a i
    constructor
    · intro hy
      obtain ⟨_, hl, hr⟩ := snoc_diagram_iff.mp hy
      exact le_antisymm (le_of_not_gt fun h => (lt_irrefl _) ((hl i).mpr h))
        (le_of_not_gt fun h => (lt_irrefl _) ((hr i).mpr h))
    · rintro rfl
      exact fun _ _ => Iff.rfl
  · obtain ⟨l, hl⟩ := optional_max (cutValues a (fun i => a i < x))
    obtain ⟨r, hr⟩ := optional_max (A := Aᵒᵈ) (cutValues a (fun i => x < a i))
    right
    refine ⟨l, r, Set.ext fun y => ?_⟩
    exact (snoc_diagram_iff_cut (fun _ _ => Iff.rfl) (fun i heq => hx ⟨i, heq⟩)).trans
      (and_congr (hl y).symm (hr y).symm)

private theorem finite_orderCells {A : Type*} [LinearOrder A] {n : ℕ} (a : Fin n → A) :
    (Set.range (orderCell a)).Finite := by
  let rel (t : Fin (n + 1) → A) (i j : Fin (n + 1)) : Prop := t i < t j
  let realize (d : Fin (n + 1) → Fin (n + 1) → Prop) : Set A :=
    {y : A | ∀ i j, d i j ↔ rel (Fin.snoc a y) i j}
  refine (Set.finite_range realize).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨rel (Fin.snoc a x), rfl⟩

private theorem unary_holds {A : Type*} [LinearOrder A] [DenselyOrdered A] [NoMinOrder A]
    [NoMaxOrder A] [Nonempty A] {n : ℕ} (f : Form (n + 1)) (a : Fin n → A) :
    ∃ c : Finset (Set A), (∀ s ∈ c, Piece s) ∧
      {x | Holds f (Fin.snoc a x)} = ⋃ s ∈ c, s := by
  classical
  let S : Set A := {x | Holds f (Fin.snoc a x)}
  have hCells : ((orderCell a) '' S).Finite :=
    (finite_orderCells a).subset (Set.image_subset_range _ _)
  refine ⟨hCells.toFinset, ?_, ?_⟩
  · intro s hs
    obtain ⟨x, _, rfl⟩ := hCells.mem_toFinset.mp hs
    exact orderCell_piece a x
  · ext y
    simp only [Set.mem_iUnion, hCells.mem_toFinset, exists_prop]
    change y ∈ S ↔ ∃ s ∈ (orderCell a) '' S, y ∈ s
    constructor
    · intro hy
      exact ⟨orderCell a y, ⟨y, hy, rfl⟩, fun _ _ => Iff.rfl⟩
    · rintro ⟨s, ⟨x, hx, rfl⟩, hy⟩
      exact (holds_iff_of_diagram f _ _ hy).mp hx

theorem OMA.solution : type_of% @OMA.S_mo_207694.main :=
  ⟨extend_diagram, holds_iff_of_diagram, unary_holds⟩
