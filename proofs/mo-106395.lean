import OMAStatements.S_mo_106395

/-!
# All regular open events of a collapse, with empty ground traces
Source: https://mathoverflow.net/questions/106395/infinity-borel-sets-in-zfc
Credit: @Cameron-Lyons

For the collapse A^{<ω} use the single real comparing the entries of
the generic enumeration. Its rank tests are threshold tests. At i, for
every b < a there must exist a predecessor passing the threshold b.
This is the code for rank at least a. Excluding predecessors that
pass a then tests equality. Require each rank in A to occur somewhere.
This extra clause kills every old real when A is uncountable. In the
forcing semantics it costs nothing, as each value can be appended.

Disjoin the cylinders of the stems in the event. The double negation
in this disjunction gives exactly the regular open operation. No
absoluteness or forcing theorem is needed for the computation. The
pointwise lemma separately evaluates the very same syntax at any
actual surjective enumeration, as in the extension.

For I infinite, finite-address label functions bound the number of
I-branching codes by 2^|I|. At the one-letter conditions even the first
coordinate events have 2^|A| different traces. Thus a larger collapse
escapes any given branching bound, including ordinary Borel readings.

For background on generation of collapse algebras, compare Golshani,
Notes on countably generated complete Boolean algebras, arXiv:1611.02694.
The application here concerns simultaneous representation by codes
empty on all ground reals and the restriction on their branching.
-/

namespace OMA.S_mo_106395

open Set Function Cardinal
open scoped Classical

noncomputable section

/-! ## Atomic cylinders and end-extension -/

section

variable {A I : Type} {p q : List A} {i : ℕ} {a : A}

lemma read_more (h : p <+: q) (v : p[i]? = some a) : q[i]? = some a := by
  by_cases hi : i < p.length
  · exact (List.prefix_iff_getElem?.mp h i hi).trans
      ((List.getElem?_eq_getElem hi).symm.trans v)
  · simp [List.getElem?_eq_none (le_of_not_gt hi)] at v

lemma append_one (q : List A) (a : A) : (q ++ [a])[q.length]? = some a := by
  simp

lemma persists [LinearOrder A] (c : Code I) (h : p <+: q) (v : forces c p) :
    forces c q := by
  induction c with
  | empty => simp [forces] at v
  | edge i j =>
    rw [forces] at v ⊢
    obtain ⟨a,b,hi,hj,hab⟩ := v
    exact ⟨a,b,read_more h hi,read_more h hj,hab⟩
  | neg c ih =>
    rw [forces] at v ⊢
    exact fun r e => v r (h.trans e)
  | both c d ih ik =>
    rw [forces] at v ⊢
    exact ⟨ih v.1,ik v.2⟩
  | seq f ih | cap f ih =>
    rw [forces] at v ⊢
    exact fun n => ih n (v n)

end

/-! ## Infinitary operations on truth and on forcing -/

section

variable {A I : Type}

abbrev Large (A : Type) := Code (A × List A)

def truth : Code I := .neg .empty

def anyNat (f : ℕ → Code I) : Code I := .neg (.seq fun n => .neg (f n))

def allOrd (f : A → Large A) : Large A := .cap fun t => f t.1

def anyStem (f : List A → Large A) : Large A :=
  .neg (.cap fun t => .neg (f t.2))

lemma holds_any (x : ℕ → ℕ → Prop) (f : ℕ → Code I) :
    holds x (anyNat f) ↔ ∃ n, holds x (f n) := by
  simp [anyNat, holds]

lemma holds_all (x : ℕ → ℕ → Prop) (f : A → Large A) :
    holds x (allOrd f) ↔ ∀ a, holds x (f a) := by
  rw [allOrd, holds]
  exact ⟨fun h a => h (a, []), fun h t => h t.1⟩

variable [LinearOrder A]

lemma forces_any (p : List A) (f : ℕ → Code I) :
    forces (anyNat f) p ↔ ∀ q : List A, p <+: q →
      ∃ r : List A, q <+: r ∧ ∃ n, forces (f n) r := by
  simp only [anyNat, forces]
  push Not
  exact ⟨fun h q e => let ⟨n,r,v,w⟩ := h q e; ⟨r,v,n,w⟩,
    fun h q e => let ⟨r,v,n,w⟩ := h q e; ⟨n,r,v,w⟩⟩

lemma forces_all (p : List A) (f : A → Large A) :
    forces (allOrd f) p ↔ ∀ a, forces (f a) p := by
  rw [allOrd, forces]
  exact ⟨fun h a => h (a, []), fun h t => h t.1⟩

lemma forces_stem [Nonempty A] (p : List A) (f : List A → Large A) :
    forces (anyStem f) p ↔ ∀ q : List A, p <+: q →
      ∃ r : List A, q <+: r ∧ ∃ s, forces (f s) r := by
  simp only [anyStem, forces]
  push Not
  exact ⟨fun h q e => let ⟨t,r,v,w⟩ := h q e; ⟨r,v,t.2,w⟩,
    fun h q e => let ⟨r,v,s,w⟩ := h q e; ⟨(Classical.arbitrary A,s),r,v,w⟩⟩

end

/-! ## Testing a rank and killing all ground reals -/

section

variable {A : Type} [LinearOrder A] [WellFoundedLT A]

def previous (F : ℕ → Large A) (i : ℕ) : Large A :=
  anyNat fun j => .both (.edge j i) (F j)

def above : A → ℕ → Large A :=
  wellFounded_lt.fix fun a rec i =>
    allOrd fun b => if h : b < a then previous (rec b h) i else truth

lemma above_eq (a : A) (i : ℕ) :
    above a i = allOrd (fun b => if _ : b < a then previous (above b) i else truth) := by
  unfold above
  rw [WellFounded.fix_eq]

def atRank (a : A) (i : ℕ) : Large A :=
  .both (above a i) (.neg (previous (above a) i))

def exhausts (A : Type) [LinearOrder A] [WellFoundedLT A] : Large A :=
  allOrd fun a => anyNat (atRank a)

lemma unique_rank (x : ℕ → ℕ → Prop) {a b : A} {i : ℕ} (ha : holds x (atRank a i))
    (hb : holds x (atRank b i)) : a = b := by
  have f : ∀ {u v : A}, holds x (atRank u i) → holds x (atRank v i) → ¬ u < v := by
    intro u v hu hv e
    rw [atRank, holds, holds] at hu hv
    apply hu.2
    have k := hv.1
    rw [above_eq, holds_all] at k
    simpa [e] using k u
  exact le_antisymm (le_of_not_gt (f hb ha)) (le_of_not_gt (f ha hb))

lemma ground_void [Uncountable A] (x : ℕ → ℕ → Prop) : ¬ holds x (exhausts A) := by
  intro h
  simp only [exhausts, holds_all, holds_any] at h
  choose f hf using h
  have inj : Injective f := by
    intro a b e
    exact unique_rank x (hf a) (e.symm ▸ hf b)
  exact not_countable inj.countable

end

/-! ## An assigned position has the assigned rank -/

section

variable {A : Type} [LinearOrder A] [WellFoundedLT A]

def tests (F : ℕ → Large A) (a : A) :=
  ∀ {p : List A} {i : ℕ} {u : A}, p[i]? = some u → (forces (F i) p ↔ a ≤ u)

omit [WellFoundedLT A] in
lemma prev_test {F : ℕ → Large A} {a : A} (h : tests F a)
    {p : List A} {i : ℕ} {u : A} (e : p[i]? = some u) :
    forces (previous F i) p ↔ a < u := by
  rw [previous, forces_any]
  constructor
  · intro v
    obtain ⟨r,pr,j,hj⟩ := v p (List.prefix_refl _)
    rw [forces, forces] at hj
    obtain ⟨⟨b,c,hb,hc,lt⟩,w⟩ := hj
    have eu := Option.some.inj (hc.symm.trans (read_more pr e))
    exact eu ▸ lt_of_le_of_lt ((h hb).mp w) lt
  · intro lt q pq
    refine ⟨q ++ [a],List.prefix_append _ _,q.length,?_⟩
    rw [forces, forces]
    exact ⟨⟨a,u,append_one _ _,read_more (pq.trans (List.prefix_append _ _)) e,lt⟩,
      (h (append_one _ _)).mpr le_rfl⟩

lemma above_test (a : A) : tests (above a) a := by
  refine wellFounded_lt.induction (C := fun b : A => tests (above b) b) a ?_
  · intro a ih p i u e
    rw [above_eq, forces_all]
    constructor
    · intro h
      by_contra! hu
      have k := h u
      rw [dif_pos hu] at k
      exact (lt_irrefl u) ((prev_test (ih u hu) e).mp k)
    · intro le b
      split
      next bl => exact (prev_test (ih b bl) e).mpr (lt_of_lt_of_le bl le)
      next => simp [truth, forces]

lemma rank_test {p : List A} {i : ℕ} {u : A} (e : p[i]? = some u) (a : A) :
    forces (atRank a i) p ↔ u = a := by
  rw [atRank, forces, forces, above_test a e]
  constructor
  · rintro ⟨hau,hn⟩
    exact le_antisymm (le_of_not_gt fun lt =>
      hn p (List.prefix_refl _) ((prev_test (above_test a) e).mpr lt)) hau
  · rintro rfl
    exact ⟨le_rfl, fun q pq v =>
      (lt_irrefl _) ((prev_test (above_test u) (read_more pq e)).mp v)⟩

lemma generic_exhausts (p : List A) : forces (exhausts A) p := by
  rw [exhausts, forces_all]
  intro a
  rw [forces_any]
  exact fun q _ => ⟨q ++ [a],List.prefix_append _ _,q.length,
    (rank_test (append_one _ _) a).mpr rfl⟩

end

/-! ## Reading arbitrary regular open events -/

section

variable {A : Type} [LinearOrder A] [WellFoundedLT A]

def cylinder (s : List A) : Large A :=
  .seq fun i => if h : i < s.length then atRank s[i] i else truth

lemma cyl_yes {p s : List A} (e : s <+: p) : forces (cylinder s) p := by
  rw [cylinder, forces]
  intro i
  split
  next h => exact (rank_test (List.prefix_iff_getElem?.mp e i h) _).mpr rfl
  next => simp [truth, forces]

lemma cyl_extend {p s : List A} (h : forces (cylinder s) p) :
    ∃ r, p <+: r ∧ s <+: r := by
  refine ⟨p ++ s,List.prefix_append _ _,List.prefix_iff_getElem?.mpr ?_⟩
  intro i hi
  have hl : i < (p ++ s).length := by simp; omega
  have w := persists _ (List.prefix_append p s) h
  rw [cylinder, forces] at w
  have v := w i
  rw [dif_pos hi] at v
  have e := List.getElem?_eq_getElem hl
  exact e.trans (congrArg some ((rank_test e _).mp v))

def eventCode (E : List A → Prop) : Large A :=
  .both (exhausts A) (anyStem fun s => if E s then cylinder s else .empty)

lemma event_correct [Nonempty A] (E : List A → Prop) (h : regular E) :
    reads (eventCode E) E := by
  have up : ∀ {s r}, s <+: r → E s → E r := by
    intro s r sr e
    exact (h r).mpr fun t rt => (h s).mp e t (sr.trans rt)
  intro p
  rw [eventCode, forces, forces_stem]
  constructor
  · rintro ⟨_,v⟩
    apply (h p).mpr
    intro q pq
    obtain ⟨r,qr,s,w⟩ := v q pq
    split at w
    next es =>
      obtain ⟨z,rz,sz⟩ := cyl_extend w
      exact ⟨z,qr.trans rz,up sz es⟩
    next => simp [forces] at w
  · intro ep
    refine ⟨generic_exhausts p,fun q pq => ?_⟩
    obtain ⟨r,qr,er⟩ := (h p).mp ep q pq
    exact ⟨r,qr,r,by rw [if_pos er]; exact cyl_yes (List.prefix_refl r)⟩

end

/-! ## Direct interpretation on an enumerating real -/

section

variable {A : Type} [LinearOrder A] [WellFoundedLT A]
  {g : ℕ → A}

def comparison (g : ℕ → A) : ℕ → ℕ → Prop := fun j i => g j < g i

omit [WellFoundedLT A] in
lemma prev_value (hg : Surjective g) {F : ℕ → Large A} {a : A}
    (h : ∀ i, holds (comparison g) (F i) ↔ a ≤ g i) (i : ℕ) :
    holds (comparison g) (previous F i) ↔ a < g i := by
  simp only [previous, holds_any, holds, comparison] at *
  constructor
  · rintro ⟨j,lt,v⟩
    exact lt_of_le_of_lt ((h _).mp v) lt
  · intro lt
    obtain ⟨j,e⟩ := hg a
    exact ⟨j,by rw [e]; exact lt,(h _).mpr e.ge⟩

lemma above_value (hg : Surjective g) (a : A) :
    ∀ i, holds (comparison g) (above a i) ↔ a ≤ g i := by
  refine wellFounded_lt.induction
    (C := fun b : A => ∀ i, holds (comparison g) (above b i) ↔ b ≤ g i) a ?_
  intro a ih i
  rw [above_eq, holds_all]
  constructor
  · intro h
    by_contra! lt
    have k := h (g i)
    rw [dif_pos lt] at k
    exact (lt_irrefl _) ((prev_value hg (ih _ lt) i).mp k)
  · intro le b
    split
    next lt => exact (prev_value hg (ih _ lt) i).mpr (lt_of_lt_of_le lt le)
    next => simp [truth, holds]

lemma rank_value (hg : Surjective g) (a : A) (i : ℕ) :
    holds (comparison g) (atRank a i) ↔ g i = a := by
  rw [atRank,holds,holds,above_value hg,prev_value hg (above_value hg a),not_lt]
  exact ⟨fun ⟨h,k⟩ => le_antisymm k h,fun e => ⟨e.ge,e.le⟩⟩

lemma pointwise (hg : Surjective g) (E : List A → Prop) :
    holds (comparison g) (eventCode E) ↔
      ∃ s : List A, E s ∧ ∀ i, (h : i < s.length) → g i = s[i] := by
  have hx : holds (comparison g) (exhausts A) := by
    simp only [exhausts, holds_all, holds_any, rank_value hg]
    exact hg
  rw [eventCode,holds,and_iff_right hx,anyStem,holds,holds]
  simp only [holds]
  push Not
  constructor
  · rintro ⟨⟨_,s⟩,h⟩
    by_cases es : E s
    · change holds _ (if E s then _ else _) at h
      rw [if_pos es,cylinder,holds] at h
      refine ⟨s,es,fun i hi => ?_⟩
      have e := h i
      rw [dif_pos hi] at e
      exact (rank_value hg _ _).mp e
    · simp [es, holds] at h
  · rintro ⟨s,es,h⟩
    refine ⟨(g 0,s),?_⟩
    simp only [if_pos es,cylinder,holds]
    intro i
    split
    next hi => exact (rank_value hg _ _).mpr (h i hi)
    next => simp [truth,holds]

end

/-! ## A code is determined by its finite addresses -/

section

variable {I : Type}

def tree : Code I → List (ℕ ⊕ I) → ℕ × ℕ × ℕ
  | .empty, _ => (0,0,0)
  | .edge i j, _ => (1,i,j)
  | .neg _, [] => (2,0,0)
  | .neg c, _ :: l => tree c l
  | .both _ _, [] => (3,0,0)
  | .both c d, i :: l => if i = .inl 0 then tree c l else tree d l
  | .seq _, [] => (4,0,0)
  | .seq f, .inl n :: l => tree (f n) l
  | .seq _, .inr _ :: _ => (0,0,0)
  | .cap _, [] => (5,0,0)
  | .cap _, .inl _ :: _ => (0,0,0)
  | .cap f, .inr n :: l => tree (f n) l

lemma tree_inj : Injective (tree (I := I)) := by
  intro c
  induction c with
  | empty =>
    intro d h
    have e := congrFun h []
    cases d <;> simp_all [tree]
  | edge i j =>
    intro d h
    have e := congrFun h []
    cases d <;> simp [tree] at e ⊢
    exact e
  | neg c ih =>
    intro d h
    have e := congrFun h []
    cases d <;> simp [tree] at e ⊢
    apply ih
    funext l
    simpa [tree] using congrFun h (.inl 0 :: l)
  | both c d ih ik =>
    intro t h
    have e := congrFun h []
    cases t <;> simp [tree] at e ⊢
    constructor
    · apply ih
      funext l
      simpa [tree] using congrFun h (.inl 0 :: l)
    · apply ik
      funext l
      simpa [tree] using congrFun h (.inl 1 :: l)
  | seq f ih =>
    intro d h
    have e := congrFun h []
    cases d <;> simp [tree] at e ⊢
    funext n
    apply ih
    funext l
    simpa [tree] using congrFun h (.inl n :: l)
  | cap f ih =>
    intro d h
    have e := congrFun h []
    cases d <;> simp [tree] at e ⊢
    funext n
    apply ih
    funext l
    simpa [tree] using congrFun h (.inr n :: l)

end

/-! ## The branching obstruction -/

section

lemma code_bound (I : Type) [Infinite I] : #(Code I) ≤ 2 ^ #I := by
  have w := aleph0_le_mk I
  refine (mk_le_of_injective (tree_inj (I := I))).trans ?_
  simp only [mk_arrow, lift_id, mk_prod, mk_list_eq_mk, mk_sum, mk_nat,
    aleph0_mul_aleph0, add_eq_right w w]
  calc
    ℵ₀ ^ #I ≤ (2 ^ #I) ^ #I := power_le_power_right (w.trans (Cardinal.cantor _).le)
    _ = 2 ^ #I := by rw [← power_mul, mul_eq_self w]

variable {A : Type}

def firstEvent (S : Set A) (p : List A) : Prop :=
  ∀ q : List A, p <+: q → ∀ a, q[0]? = some a → a ∈ S

lemma first_regular (S : Set A) : regular (firstEvent S) := by
  intro p
  constructor
  · intro h q pq
    exact ⟨q,List.prefix_refl _,fun r qr => h r (pq.trans qr)⟩
  · intro h q pq a e
    obtain ⟨r,qr,v⟩ := h q pq
    exact v r (List.prefix_refl _) a (read_more qr e)

lemma first_single (S : Set A) (a : A) : firstEvent S [a] ↔ a ∈ S := by
  constructor
  · exact fun h => h [a] (List.prefix_refl _) a rfl
  · intro ha q pq b e
    have h : [a][0]? = some a := rfl
    have k := Option.some.inj (e.symm.trans (read_more pq h))
    exact k.symm ▸ ha

lemma separation [LinearOrder A] (I : Type) [Infinite I] (w : 2 ^ #I ≤ #A) :
    ∃ E : List A → Prop, regular E ∧ ∀ c : Code I, ¬ reads c E := by
  let t : Code I → Set A := fun c => {a | forces c [a]}
  have ns : ¬ Surjective t := by
    intro sur
    have h := (mk_le_of_surjective sur).trans ((code_bound I).trans w)
    rw [mk_set] at h
    exact (Cardinal.cantor _).not_ge h
  unfold Surjective at ns
  push Not at ns
  obtain ⟨S,hS⟩ := ns
  refine ⟨firstEvent S,first_regular S,fun c v => hS c ?_⟩
  ext a
  exact (v [a]).trans (first_single S a)

end

end

end OMA.S_mo_106395

open OMA.S_mo_106395

theorem OMA.solution : type_of% @OMA.S_mo_106395.main := by
  intro A _ _ _
  constructor
  · intro E h
    refine ⟨eventCode E,fun x v => ?_,event_correct E h⟩
    rw [eventCode,holds] at v
    exact ground_void x v.1
  · exact fun I _ w => separation I w
