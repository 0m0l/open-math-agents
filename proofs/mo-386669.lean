import OMAStatements.S_mo_386669

noncomputable section

namespace AtomSpace

open OMA.S_mo_386669 Cardinal

variable {A I : Type} [LinearOrder I]

structure Codes (A I : Type) [LinearOrder I] where
  U : I → Type
  small : ∀ i, #(U i) < #I
  code : ∀ i : I, (Set A × (∀ j : Set.Iio i, Set (U j.val))) ↪ U i
  cluster : ∀ f : I → (∀ i, U i), ∃ g : ∀ i, U i,
      ∀ i j : I, ∃ k ≥ j, ∀ l ≤ i, f k l = g l

local instance (priority := high) [WellFoundedLT I] : WellFoundedRelation I :=
  ⟨(· < ·),wellFounded_lt⟩

def stage (A : Type) [WellFoundedLT I] (i : I) : Type :=
  Set A × (∀ j : Set.Iio i, Set (stage A j.val))
termination_by i
decreasing_by exact j.property

lemma codesExist [WellFoundedLT I] (h : IndexPrinciple I) (ha : #A < #I) :
    Nonempty (Codes A I) := by
  have sm (i : I) : #(stage A i) < #I := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rw [stage]
      exact h.size A ha i _ (fun j => ih j.val j.property)
  refine ⟨stage A,sm,?_,h.branch _ sm⟩
  intro i
  let e : (Set A × (∀ j : Set.Iio i, Set (stage A j.val))) = stage A i :=
    by conv => rhs; rw [stage]
  exact (Equiv.cast e).toEmbedding

variable (C : Codes A I)

inductive Tree (C : Codes A I) where
  | node (D : Set A) (i : I) (B : Set (C.U i)) (f : B → Tree C)

def labels : Tree C → Set A
  | .node d _ _ _ => d

def children : Tree C → Set (Tree C)
  | .node _ _ _ f => Set.range f

def look [WellFoundedLT I] (i : I) (t : Tree C) : C.U i :=
  C.code i (labels C t,fun j => (look j.val) '' children C t)
termination_by i
decreasing_by exact j.property

variable [WellFoundedLT I]

lemma same_iff (i : I) (t u : Tree C) :
    look C i t = look C i u ↔ labels C t = labels C u ∧
      ∀ j < i, look C j '' children C t = look C j '' children C u := by
  rw [look,look,(C.code i).injective.eq_iff,Prod.mk.injEq]
  exact and_congr_right fun _ => ⟨fun h j hj => congrFun h ⟨j,hj⟩,
    fun h => funext fun j => h j.val j.property⟩

lemma lower {i j : I} (h : j ≤ i) {t u : Tree C} (he : look C i t = look C i u) :
    look C j t = look C j u := by
  obtain ⟨ha,hb⟩ := (same_iff C i t u).mp he
  exact (same_iff C j t u).mpr ⟨ha,fun l hl => hb l (hl.trans_le h)⟩

def Space := {x : (∀ i, C.U i) // ∀ i, ∃ t : Tree C, ∀ j ≤ i, look C j t = x j}

def val (x : Space C) (i : I) : C.U i := x.val i

def pt (t : Tree C) : Space C := ⟨fun i => look C i t, fun _ => ⟨t,fun _ _ => rfl⟩⟩

def rep (x : Space C) (i : I) : Tree C := (x.property i).choose

lemma rep_val (x : Space C) {i j : I} (h : j ≤ i) :
    look C j (rep C x i) = val C x j := (x.property i).choose_spec j h

lemma down {x y : Space C} {i j : I} (h : j ≤ i) (he : val C x i = val C y i) :
    val C x j = val C y j := by
  rw [← rep_val C x h,← rep_val C y h]
  apply lower C h
  rw [rep_val C x le_rfl,rep_val C y le_rfl,he]

lemma separate {x y : Space C} (h : ∀ i, val C x i = val C y i) : x = y :=
  Subtype.ext (funext h)

variable [Nonempty I] [NoMaxOrder I]

def low : I := Classical.ofNonempty

def above (i : I) := (exists_gt i).choose

omit [WellFoundedLT I] [Nonempty I] in
lemma higher (i : I) : i < above i := (exists_gt i).choose_spec

omit [Nonempty I] [NoMaxOrder I] in
lemma limit (f : I → Space C) :
    ∃ x : Space C, ∀ i j, ∃ k ≥ j, val C (f k) i = val C x i := by
  obtain ⟨g,hg⟩ := C.cluster (fun i => (f i).val)
  have he (i : I) : ∃ t, ∀ j ≤ i, look C j t = g j := by
    obtain ⟨k,_,hk⟩ := hg i i
    exact ⟨rep C (f k) i,fun j hj => (rep_val C (f k) hj).trans (hk j hj)⟩
  refine ⟨⟨g,he⟩,fun i j => ?_⟩
  obtain ⟨k,hk,h⟩ := hg i j
  exact ⟨k,hk,h i le_rfl⟩

def leaf (D : Set A) : Tree C :=
  .node D low ∅ (fun q => (show False from q.property).elim)

instance : Nonempty (Space C) := ⟨pt C (leaf C ∅)⟩

omit [NoMaxOrder I] in
include C in
lemma atomLimit (f : I → A) : ∃ a : A, ∀ j, ∃ k ≥ j, f k = a := by
  obtain ⟨x,hx⟩ := limit C (fun k => pt C (leaf C {f k}))
  obtain ⟨m,_,hm⟩ := hx low low
  refine ⟨f m, fun j => ?_⟩
  obtain ⟨k,hk,he⟩ := hx low j
  have hd : ({f k} : Set A) = {f m} :=
    ((same_iff C low (leaf C {f k}) (leaf C {f m})).mp (he.trans hm.symm)).1
  exact ⟨k,hk,Set.singleton_injective hd⟩

def atoms (x : Space C) := labels C (rep C x low)

def part (x : Space C) (i : I) := look C i '' children C (rep C x (above i))

omit [NoMaxOrder I] in
lemma labels_rep (x : Space C) (i : I) : labels C (rep C x i) = atoms C x := by
  let j := min i low
  exact ((same_iff C j _ _).mp
    ((rep_val C x (min_le_left i low)).trans (rep_val C x (min_le_right i low)).symm)).1

omit [Nonempty I] in
lemma part_rep (x : Space C) {j i : I} (h : j < i) :
    look C j '' children C (rep C x i) = part C x j := by
  have he : j < min i (above j) := lt_min h (higher j)
  exact ((same_iff C (min i (above j)) _ _).mp
    ((rep_val C x (min_le_left _ _)).trans (rep_val C x (min_le_right _ _)).symm)).2 j he

lemma val_eq (x y : Space C) (i : I) :
    val C x i = val C y i ↔ atoms C x = atoms C y ∧
      ∀ j < i, part C x j = part C y j := by
  rw [← rep_val C x (le_refl i),← rep_val C y (le_refl i),same_iff,labels_rep,labels_rep]
  exact and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => by
    rw [part_rep C x hj,part_rep C y hj]

def env : Universe A (Space C) where
  atm a x := a ∈ atoms C x
  mem y x := ∀ i, val C y i ∈ part C x i

omit [Nonempty I] in
lemma descend_part (x y : Space C) {i j : I} (hj : j ≤ i)
    (hp : val C y i ∈ part C x i) : val C y j ∈ part C x j := by
  rw [← part_rep C x (hj.trans_lt (higher i))]
  obtain ⟨t,ht,he⟩ := hp
  exact ⟨t,ht,down C (x := pt C t) hj he⟩

lemma realize_part (x : Space C) (i : I) (a : C.U i) (ha : a ∈ part C x i) :
    ∃ y, (env C).mem y x ∧ val C y i = a := by
  have aux (j : I) : ∃ t, look C i t = a ∧ val C (pt C t) j ∈ part C x j := by
    have hi := (le_max_left i j).trans_lt (higher (max i j))
    have hj := (le_max_right i j).trans_lt (higher (max i j))
    have hp := ha
    rw [← part_rep C x hi] at hp
    obtain ⟨t,ht,he⟩ := hp
    rw [← part_rep C x hj]
    exact ⟨t,he,t,ht,rfl⟩
  choose t ht he using aux
  obtain ⟨y,hy⟩ := limit C (fun j => pt C (t j))
  refine ⟨y,?_,?_⟩
  · intro j
    obtain ⟨k,hk,h⟩ := hy j j
    rw [← h]
    exact descend_part C x _ hk (he k)
  · obtain ⟨k,_,h⟩ := hy i i
    exact h.symm.trans (ht k)

lemma extensional (x y : Space C) (ha : ∀ a, (env C).atm a x ↔ (env C).atm a y)
    (he : ∀ z, (env C).mem z x ↔ (env C).mem z y) : x = y := by
  apply separate C
  intro i
  refine (val_eq C x y i).mpr ⟨Set.ext ha,fun j _ => ?_⟩
  ext a
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := realize_part C x j a h
    exact (he z).mp hz j
  · intro h
    obtain ⟨z,hz,rfl⟩ := realize_part C y j a h
    exact (he z).mpr hz j

def proj (F : Set (Space C)) (i : I) := (fun x => val C x i) '' F

def enc (D : Set A) (F : Set (Space C)) (i : I) :=
  C.code i (D,fun j => proj C F j.val)

omit [Nonempty I] [NoMaxOrder I] in
lemma approx (D : Set A) (F : Set (Space C)) (i : I) :
    ∃ t, ∀ j ≤ i, look C j t = enc C D F j := by
  have he (v : proj C F i) : ∃ x ∈ F, val C x i = v.val := v.property
  choose x hx hv using he
  let f := fun v => rep C (x v) i
  have ha (l : I) (hl : l ≤ i) :
      look C l '' Set.range f = proj C F l := by
    ext a
    constructor
    · rintro ⟨_,⟨v,rfl⟩,rfl⟩
      exact ⟨x v,hx v,(rep_val C (x v) hl).symm⟩
    · rintro ⟨y,hy,rfl⟩
      let v : proj C F i := ⟨val C y i,y,hy,rfl⟩
      exact ⟨f v,⟨v,rfl⟩,(rep_val C _ hl).trans (down C hl (hv v))⟩
  refine ⟨Tree.node D i (proj C F i) f,fun j hj => ?_⟩
  rw [look,enc]
  exact congrArg (C.code j) (Prod.ext rfl (funext fun l => ha l (l.property.le.trans hj)))

def hull (D : Set A) (F : Set (Space C)) : Space C := ⟨enc C D F,approx C D F⟩

lemma pieces (D : Set A) (F : Set (Space C)) (i : I) :
    atoms C (hull C D F) = D ∧ ∀ j < i, part C (hull C D F) j = proj C F j := by
  let x := hull C D F
  have he : look C i (rep C x i) = enc C D F i := rep_val C x le_rfl
  rw [look,enc,(C.code i).injective.eq_iff,Prod.mk.injEq,labels_rep] at he
  exact ⟨he.1,fun j hj => (part_rep C x hj).symm.trans (congrFun he.2 ⟨j,hj⟩)⟩

lemma in_hull (D : Set A) (F : Set (Space C)) (z : Space C) :
    (env C).mem z (hull C D F) ↔ ∀ i, ∃ y ∈ F, val C y i = val C z i := by
  change (∀ i, val C z i ∈ part C (hull C D F) i) ↔ _
  apply forall_congr'
  intro i
  rw [(pieces C D F (above i)).2 i (higher i)]
  rfl

lemma atoms_hull (D : Set A) (F : Set (Space C)) (a : A) :
    (env C).atm a (hull C D F) ↔ a ∈ D := by
  change a ∈ atoms C (hull C D F) ↔ _
  rw [(pieces C D F low).1]

lemma least_hull (D : Set A) (F : Set (Space C)) (u : Space C)
    (hu : ∀ y ∈ F, (env C).mem y u) (z : Space C) (hz : (env C).mem z (hull C D F)) :
    (env C).mem z u := by
  intro i
  obtain ⟨y,hy,he⟩ := (in_hull C D F z).mp hz i
  rw [← he]
  exact hu y hy i

def Agree (i : I) (x y : ℕ → Space C) := ∀ n, val C (x n) i = val C (y n) i

omit [Nonempty I] [NoMaxOrder I] in
lemma weaken {i j : I} (h : i ≤ j) {x y : ℕ → Space C} (he : Agree C j x y) :
    Agree C i x y := fun n => down C h (he n)

omit [Nonempty I] [NoMaxOrder I] in
lemma modify {i : I} {x y : ℕ → Space C} (he : Agree C i x y) {u v : Space C}
    (hu : val C u i = val C v i) (k : ℕ) :
    Agree C i (Function.update x k u) (Function.update y k v) := by
  intro l
  by_cases h : l = k
  · simpa [h] using hu
  · simpa [h] using he l

def ClosedP (p : Pred A (Space C)) :=
  ∀ a x, (∀ i, ∃ y, Agree C i y x ∧ p a y) → p a x

lemma posClosed {p : Pred A (Space C)} (hp : Positive (env C) p) : ClosedP C p := by
  induction hp with
  | pure p =>
    intro a x h
    obtain ⟨_,_,hp⟩ := h low
    exact hp
  | eq j k =>
    intro a x h
    apply separate C
    intro i
    obtain ⟨y,hy,he⟩ := h i
    exact (hy j).symm.trans ((congrArg (fun z => val C z i) he).trans (hy k))
  | atom j k =>
    intro a x h
    obtain ⟨y,hy,he⟩ := h low
    change a j ∈ atoms C (x k)
    rw [← ((val_eq C _ _ _).mp (hy k)).1]
    exact he
  | member j k =>
    intro a x h i
    obtain ⟨y,hy,he⟩ := h (above i)
    rw [← ((val_eq C _ _ _).mp (hy k)).2 i (higher i),
      ← down C (higher i).le (hy j)]
    exact he i
  | conj _ _ ih ig =>
    intro a x h
    choose y hy he using h
    exact ⟨ih a x (fun i => ⟨y i,hy i,(he i).1⟩),ig a x (fun i => ⟨y i,hy i,(he i).2⟩)⟩
  | @disj p q _ _ ih ig =>
    intro a x h
    by_cases hn : ∀ i, ∃ y, Agree C i y x ∧ p a y
    · exact Or.inl (ih a x hn)
    push Not at hn
    obtain ⟨j,hj⟩ := hn
    right
    apply ig
    intro i
    obtain ⟨y,hy,he⟩ := h (max i j)
    exact ⟨y,weaken C (le_max_left _ _) hy,he.resolve_left
      (hj y (weaken C (le_max_right _ _) hy))⟩
  | allS j _ ih =>
    intro a x h z
    apply ih
    intro i
    obtain ⟨y,hy,he⟩ := h i
    exact ⟨_,modify C hy (u := z) rfl j,he z⟩
  | allA j _ ih =>
    intro a x h b
    apply ih
    intro i
    obtain ⟨y,hy,he⟩ := h i
    exact ⟨_,hy,he b⟩
  | exS j _ ih =>
    intro a x h
    choose y hy z hz using h
    obtain ⟨w,hw⟩ := limit C z
    refine ⟨w,ih _ _ ?_⟩
    intro i
    obtain ⟨k,hk,he⟩ := hw i i
    exact ⟨_,modify C (weaken C hk (hy k)) he j,hz k⟩
  | exA j _ ih =>
    intro a x h
    choose y hy b hb using h
    obtain ⟨u,hu⟩ := atomLimit C b
    refine ⟨u,ih _ _ ?_⟩
    intro i
    obtain ⟨k,hk,he⟩ := hu i
    exact ⟨_,weaken C hk (hy k),he ▸ hb k⟩
  | boundedS j k _ ih =>
    intro a x h z hz
    apply ih
    intro i
    obtain ⟨y,hy,he⟩ := h (above i)
    have hpart : val C z i ∈ part C (y k) i := by
      rw [((val_eq C _ _ _).mp (hy k)).2 i (higher i)]
      exact hz i
    obtain ⟨w,hw,hv⟩ := realize_part C _ _ _ hpart
    exact ⟨_,modify C (weaken C (higher i).le hy) hv j,he w hw⟩
  | boundedA j k _ ih =>
    intro a x h b hb
    apply ih
    intro i
    obtain ⟨y,hy,he⟩ := h i
    have hu : b ∈ atoms C (y k) := by
      rw [((val_eq C _ _ _).mp (hy k)).1]
      exact hb
    exact ⟨_,hy,he b hu⟩

lemma full : Superstructure (env C) := by
  refine ⟨extensional C,?_,?_⟩
  · intro D p hp a x j
    let F : Set (Space C) := {y | p a (Function.update x j y)}
    refine ⟨hull C D F,atoms_hull C D F,fun z => ?_⟩
    rw [in_hull]
    constructor
    · intro hz
      apply posClosed C hp
      intro i
      obtain ⟨y,hy,he⟩ := hz i
      exact ⟨_,modify C (x := x) (y := x) (fun _ => rfl) he j,hy⟩
    · exact fun hz i => ⟨z,hz,rfl⟩
  · intro D F
    exact ⟨hull C D F,atoms_hull C D F,
      fun z hz => (in_hull C D F z).mpr fun _ => ⟨z,hz,rfl⟩,least_hull C D F⟩

end AtomSpace

open AtomSpace

theorem OMA.solution : type_of% @OMA.S_mo_386669.main := by
  intro I _ _ _ _ h A ha
  obtain ⟨C⟩ := codesExist h ha
  exact ⟨Space C,inferInstance,env C,full C⟩
