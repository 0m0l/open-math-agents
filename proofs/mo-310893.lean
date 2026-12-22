import OMAStatements.S_mo_310893
import Mathlib.Data.Sum.Order

namespace OMA.P_mo_310893

open FirstOrder Language OMA.S_mo_310893

universe u v

local instance (M : Type*) [LE M] : Language.order.Structure M := Language.orderStructure M

local instance (M : Type*) [LE M] : Language.order.OrderedStructure M where
  relMap_leSymb _ := Iff.rfl

private lemma term_eq_var {α : Type*} (t : Language.order.Term α) : ∃ i, t = Term.var i := by
  cases t with
  | var i => exact ⟨i, rfl⟩
  | func f _ => exact isEmptyElim f

private lemma closed_term_eq_var {n : ℕ} (t : Language.order.Term (Empty ⊕ Fin n)) :
    ∃ i : Fin n, t = Term.var (Sum.inr i) := by
  obtain ⟨i, rfl⟩ := term_eq_var t
  cases i with
  | inl h => exact h.elim
  | inr j => exact ⟨j, rfl⟩

private abbrev Rectangles (α β : Type) := List (Language.order.Formula α × Language.order.Formula β)

private def rectRealize {α β : Type} {A B : Type*} [LE A] [LE B]
    (r : Rectangles α β) (a : α → A) (b : β → B) : Prop :=
  ∃ p ∈ r, p.1.Realize a ∧ p.2.Realize b

private def rectInter {α β : Type} (r s : Rectangles α β) : Rectangles α β :=
  r.flatMap fun p => s.map fun q => (p.1 ⊓ q.1, p.2 ⊓ q.2)

private lemma realize_inter {α β : Type} {A B : Type*} [LE A] [LE B]
    (r s : Rectangles α β) (a : α → A) (b : β → B) :
    rectRealize (rectInter r s) a b ↔ rectRealize r a b ∧ rectRealize s a b := by
  simp only [rectRealize, rectInter, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨p, hp, q, hq, rfl⟩, h⟩
    exact ⟨⟨p, hp, (Formula.realize_inf.mp h.1).1, (Formula.realize_inf.mp h.2).1⟩,
      ⟨q, hq, (Formula.realize_inf.mp h.1).2, (Formula.realize_inf.mp h.2).2⟩⟩
  · rintro ⟨⟨p, hp, hp₁, hp₂⟩, ⟨q, hq, hq₁, hq₂⟩⟩
    exact ⟨_, ⟨p, hp, q, hq, rfl⟩, Formula.realize_inf.mpr ⟨hp₁, hq₁⟩,
      Formula.realize_inf.mpr ⟨hp₂, hq₂⟩⟩

private def rectCompl {α β : Type} : Rectangles α β → Rectangles α β
  | [] => [(⊤, ⊤)]
  | p :: r => rectInter [(p.1.not, ⊤), (⊤, p.2.not)] (rectCompl r)

private lemma realize_compl {α β : Type} {A B : Type*} [LE A] [LE B]
    (r : Rectangles α β) (a : α → A) (b : β → B) :
    rectRealize (rectCompl r) a b ↔ ¬ rectRealize r a b := by
  classical
  induction r with
  | nil => simp [rectCompl, rectRealize]
  | cons p r ih =>
    rw [rectCompl, realize_inter, ih]
    simp only [rectRealize, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_left, or_and_right, exists_or, Formula.realize_not, Formula.realize_top,
      true_and, and_true]
    rw [not_or, not_and_or, or_and_right]

private lemma realize_append {α β : Type} {A B : Type*} [LE A] [LE B]
    (r s : Rectangles α β) (a : α → A) (b : β → B) :
    rectRealize (r ++ s) a b ↔ rectRealize r a b ∨ rectRealize s a b := by
  simp only [rectRealize, List.mem_append, or_and_right, exists_or]

private lemma exists_realize_unit {α : Type} {A : Type*} [LE A]
    (φ : Language.order.Formula (α ⊕ Unit)) (a : α → A) :
    (φ.iExs Unit).Realize a ↔ ∃ x : A, φ.Realize (Sum.elim a fun _ => x) := by
  rw [Formula.realize_iExs]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f (), hf⟩
  · rintro ⟨x, hx⟩
    exact ⟨fun _ => x, hx⟩

private lemma realize_exists_left {α β : Type} {A B : Type*} [LE A] [LE B]
    (r : Rectangles (α ⊕ Unit) β) (a : α → A) (b : β → B) :
    rectRealize (r.map fun p => (p.1.iExs Unit, p.2)) a b ↔
      ∃ x : A, rectRealize r (Sum.elim a fun _ => x) b := by
  simp only [rectRealize, List.mem_map]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, h₁, h₂⟩
    obtain ⟨x, hx⟩ := (exists_realize_unit _ _).1 h₁
    exact ⟨x, p, hp, hx, h₂⟩
  · rintro ⟨x, p, hp, h₁, h₂⟩
    exact ⟨_, ⟨p, hp, rfl⟩, (exists_realize_unit _ _).2 ⟨x, h₁⟩, h₂⟩

private lemma realize_exists_right {α β : Type} {A B : Type*} [LE A] [LE B]
    (r : Rectangles α (β ⊕ Unit)) (a : α → A) (b : β → B) :
    rectRealize (r.map fun p => (p.1, p.2.iExs Unit)) a b ↔
      ∃ x : B, rectRealize r a (Sum.elim b fun _ => x) := by
  simp only [rectRealize, List.mem_map]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, h₁, h₂⟩
    obtain ⟨x, hx⟩ := (exists_realize_unit _ _).1 h₂
    exact ⟨x, p, hp, h₁, hx⟩
  · rintro ⟨x, p, hp, h₁, h₂⟩
    exact ⟨_, ⟨p, hp, rfl⟩, h₁, (exists_realize_unit _ _).2 ⟨x, h₂⟩⟩

private def sumVal {α β : Type*} {A B : Type*}
    (a : α → A) (b : β → B) : α ⊕ β → A ⊕ₗ B :=
  Sum.elim (Sum.inlₗ ∘ a) (Sum.inrₗ ∘ b)

private lemma snoc_sumVal_left {α β : Type} {A B : Type*} {n : ℕ}
    (w : Fin n → α ⊕ β) (a : α → A) (b : β → B) (x : A) :
    Fin.snoc (sumVal a b ∘ w) (Sum.inlₗ x) =
      sumVal (Sum.elim a fun _ : Unit => x) b ∘
        Fin.snoc (Sum.map Sum.inl id ∘ w) (.inl (.inr ())) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [sumVal]
  · simp only [Fin.snoc_castSucc, Function.comp_apply]
    cases w i <;> rfl

private lemma snoc_sumVal_right {α β : Type} {A B : Type*} {n : ℕ}
    (w : Fin n → α ⊕ β) (a : α → A) (b : β → B) (x : B) :
    Fin.snoc (sumVal a b ∘ w) (Sum.inrₗ x) =
      sumVal a (Sum.elim b fun _ : Unit => x) ∘
        Fin.snoc (Sum.map id Sum.inl ∘ w) (.inr (.inr ())) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [sumVal]
  · simp only [Fin.snoc_castSucc, Function.comp_apply]
    cases w i <;> rfl

/-- With the summand of each variable fixed, a formula is a finite union of predicates
each given by one formula on the left and one on the right. -/
private lemma rectangles {n : ℕ} (φ : Language.order.BoundedFormula Empty n) :
    ∀ {α β : Type} (w : Fin n → α ⊕ β), ∃ r : Rectangles α β,
      ∀ {A : Type u} {B : Type v} [PartialOrder A] [PartialOrder B] (a : α → A) (b : β → B),
        φ.Realize default (sumVal a b ∘ w) ↔ rectRealize r a b := by
  classical
  induction φ with
  | falsum =>
    intro α β w
    exact ⟨[], fun a b => by simp [BoundedFormula.Realize, rectRealize]⟩
  | equal t u =>
    obtain ⟨i, rfl⟩ := closed_term_eq_var t
    obtain ⟨j, rfl⟩ := closed_term_eq_var u
    intro α β w
    cases hi : w i <;> cases hj : w j
    · rename_i k l
      refine ⟨[(Term.equal (Term.var k) (Term.var l), ⊤)], fun a b => ?_⟩
      simp [rectRealize, BoundedFormula.Realize, sumVal, hi, hj]
    · exact ⟨[], fun a b => by simp [rectRealize, BoundedFormula.Realize, sumVal, hi, hj]⟩
    · exact ⟨[], fun a b => by simp [rectRealize, BoundedFormula.Realize, sumVal, hi, hj]⟩
    · rename_i k l
      refine ⟨[(⊤, Term.equal (Term.var k) (Term.var l))], fun a b => ?_⟩
      simp [rectRealize, BoundedFormula.Realize, sumVal, hi, hj]
  | rel R ts =>
    cases R
    obtain ⟨i, hi⟩ := closed_term_eq_var (ts 0)
    obtain ⟨j, hj⟩ := closed_term_eq_var (ts 1)
    intro α β w
    have reduce {A : Type u} {B : Type v} [PartialOrder A] [PartialOrder B] (a : α → A) (b : β → B) :
        (BoundedFormula.rel (L := Language.order) orderRel.le ts).Realize default (sumVal a b ∘ w) ↔
          sumVal a b (w i) ≤ sumVal a b (w j) := by
      change ((ts 0).realize _ ≤ (ts 1).realize _) ↔ _
      simp [hi, hj]
    cases h₁ : w i <;> cases h₂ : w j
    · rename_i k l
      refine ⟨[(Relations.formula (L := Language.order) orderRel.le (fun m => Term.var (![k, l] m)), ⊤)],
        fun a b => ?_⟩
      refine (reduce a b).trans ?_
      simp [rectRealize, sumVal, h₁, h₂]
      rfl
    · exact ⟨[(⊤, ⊤)], fun a b => by refine (reduce a b).trans ?_; simp [rectRealize, sumVal, h₁, h₂]⟩
    · exact ⟨[], fun a b => by refine (reduce a b).trans ?_; simp [rectRealize, sumVal, h₁, h₂]⟩
    · rename_i k l
      refine ⟨[(⊤, Relations.formula (L := Language.order) orderRel.le (fun m => Term.var (![k, l] m)))],
        fun a b => ?_⟩
      refine (reduce a b).trans ?_
      simp [rectRealize, sumVal, h₁, h₂]
      rfl
  | imp φ ψ ihφ ihψ =>
    intro α β w
    obtain ⟨r, hr⟩ := ihφ w
    obtain ⟨s, hs⟩ := ihψ w
    refine ⟨rectCompl r ++ s, fun a b => ?_⟩
    rw [BoundedFormula.realize_imp, hr, hs, realize_append, realize_compl]
    tauto
  | all φ ih =>
    intro α β w
    obtain ⟨r, hr⟩ := ih (Fin.snoc (Sum.map Sum.inl id ∘ w) (.inl (.inr ())))
    obtain ⟨s, hs⟩ := ih (Fin.snoc (Sum.map id Sum.inl ∘ w) (.inr (.inr ())))
    refine ⟨rectCompl (((rectCompl r).map fun p => (p.1.iExs Unit, p.2)) ++
      ((rectCompl s).map fun p => (p.1, p.2.iExs Unit))), fun a b => ?_⟩
    rw [realize_compl, realize_append, realize_exists_left, realize_exists_right]
    simp only [realize_compl, not_or, not_exists, not_not, ← hr, ← hs]
    rw [BoundedFormula.realize_all]
    refine toLex.surjective.forall.trans ?_
    rw [Sum.forall]
    simp only [snoc_sumVal_left, snoc_sumVal_right]

private lemma splitVal {n : ℕ} {A B : Type*} (x : Fin n → A ⊕ₗ B) :
    ∃ (α β : Type) (w : Fin n → α ⊕ β) (a : α → A) (b : β → B), sumVal a b ∘ w = x := by
  classical
  let s : Set (Fin n) := {i | ∃ a : A, x i = Sum.inlₗ a}
  have right (i : ↥sᶜ) : ∃ b : B, x i = Sum.inrₗ b := by
    obtain ⟨z, hz⟩ := toLex.surjective (x i)
    rcases z with a | b
    · exact (i.property ⟨a, hz.symm⟩).elim
    · exact ⟨b, hz.symm⟩
  let a (i : ↥s) : A := Classical.choose i.property
  let b (i : ↥sᶜ) : B := Classical.choose (right i)
  refine ⟨↥s, ↥sᶜ, (fun i => if h : i ∈ s then .inl ⟨i, h⟩ else .inr ⟨i, h⟩), a, b, ?_⟩
  funext i
  by_cases hi : i ∈ s
  · simpa [hi, sumVal, a] using (Classical.choose_spec hi).symm
  · simpa [hi, sumVal, b] using (Classical.choose_spec (right ⟨i, hi⟩)).symm

private def elementaryOfClosed {A B : Type*} [PartialOrder A] [PartialOrder B]
    (f : A → B) (h : ∀ {n} (φ : Language.order.BoundedFormula Empty n) (x : Fin n → A),
      φ.Realize default (f ∘ x) ↔ φ.Realize default x) : A ↪ₑ[Language.order] B :=
  ⟨f, fun _ φ x => φ.realize_relabel_sumInr.symm.trans
    ((h (BoundedFormula.relabel Sum.inr φ) x).trans φ.realize_relabel_sumInr)⟩

private def sumMap {A B C D : Type*} (f : A → C) (g : B → D) (x : A ⊕ₗ B) : C ⊕ₗ D :=
  toLex (Sum.map f g (ofLex x))

/-- Ordered sums preserve elementary embeddings in both summands. -/
private def sumElementary {A C : Type u} {B D : Type v}
    [PartialOrder A] [PartialOrder B] [PartialOrder C] [PartialOrder D]
    (f : A ↪ₑ[Language.order] C) (g : B ↪ₑ[Language.order] D) : (A ⊕ₗ B) ↪ₑ[Language.order] (C ⊕ₗ D) :=
  elementaryOfClosed (sumMap f g) (by
    intro n φ x
    obtain ⟨α, β, w, a, b, rfl⟩ := splitVal x
    obtain ⟨r, hr⟩ := rectangles φ w
    have hm : sumMap f g ∘ (sumVal a b ∘ w) = sumVal (f ∘ a) (g ∘ b) ∘ w := by
      funext i
      unfold Function.comp
      cases w i <;> rfl
    rw [hm, hr, hr]
    simp only [rectRealize, ElementaryEmbedding.map_formula])

private def orderIsoElementary {A B : Type*} [PartialOrder A] [PartialOrder B] (f : A ≃o B) :
    A ↪ₑ[Language.order] B :=
  (StrongHomClass.toEquiv (L := Language.order) f).toElementaryEmbedding

private def liftIndex {I J P : Type*} [PartialOrder I] [PartialOrder J] [PartialOrder P]
    (f : I ↪o J) : (I ×ₗ P) ↪o (J ×ₗ P) :=
  OrderEmbedding.ofMapLEIff (fun z => toLex (f (ofLex z).1, (ofLex z).2))
    (fun _ _ => by simp [Prod.Lex.le_iff, f.eq_iff_eq])

private def includeIndex {X : Type*} [LinearOrder X] {s t : Set X} (h : s ⊆ t) : s ↪o t :=
  OrderEmbedding.ofMapLEIff (fun x => ⟨x, h x.property⟩) (fun _ _ => Iff.rfl)

private def fiber {I P : Type*} [PartialOrder I] [PartialOrder P] (i : I) : P ↪o (I ×ₗ P) :=
  OrderEmbedding.ofMapLEIff (fun p => toLex (i, p)) (fun _ _ => by simp [Prod.Lex.toLex_le_toLex])

private def joinEmbeddings {A B C : Type*} [PartialOrder A] [PartialOrder B] [PartialOrder C]
    (f : A ↪o C) (g : B ↪o C) (h : ∀ a b, f a < g b) : (A ⊕ₗ B) ↪o C :=
  OrderEmbedding.ofMapLEIff (fun z => Sum.elim f g (ofLex z)) (by
    intro a b
    obtain ⟨a, rfl⟩ := toLex.surjective a
    obtain ⟨b, rfl⟩ := toLex.surjective b
    cases a with
    | inl a =>
      cases b with
      | inl b => exact f.le_iff_le.trans Sum.Lex.inl_le_inl_iff.symm
      | inr b => exact iff_of_true (h a b).le (Sum.Lex.inl_le_inr a b)
    | inr a =>
      cases b with
      | inl b => exact iff_of_false (not_le_of_gt (h b a)) Sum.Lex.not_inr_le_inl
      | inr b => exact g.le_iff_le.trans Sum.Lex.inr_le_inr_iff.symm)

private theorem nearest {X : Type*} [LinearOrder X] {s : Set X} (hs : s.Finite)
    (hne : s.Nonempty) {x : X} (hx : x ∉ s) :
    ∃ y ∈ s, ∀ z ∈ s, z ≠ y → (z < y ∧ z < x) ∨ (y < z ∧ x < z) := by
  classical
  by_cases h : (s ∩ Set.Iio x).Nonempty
  · let t := s ∩ Set.Iio x
    have ht : t.Finite := hs.subset Set.inter_subset_left
    obtain ⟨y, hy, hymax⟩ := ht.toFinset.exists_max_image id (by simpa using h)
    have hyt : y ∈ t := ht.mem_toFinset.mp hy
    refine ⟨y, hyt.1, fun z hz hzy => ?_⟩
    by_cases hzx : z < x
    · have hzy' : z ≤ y := hymax z (ht.mem_toFinset.mpr ⟨hz, hzx⟩)
      exact Or.inl ⟨lt_of_le_of_ne hzy' hzy, hzx⟩
    · have hxz : x < z := lt_of_le_of_ne (le_of_not_gt hzx) (fun he => hx (he ▸ hz))
      exact Or.inr ⟨lt_trans hyt.2 hxz, hxz⟩
  · obtain ⟨y, hy, hymin⟩ := hs.toFinset.exists_min_image id (by simpa using hne)
    refine ⟨y, hs.mem_toFinset.mp hy, fun z hz hzy => Or.inr ⟨?_, ?_⟩⟩
    · exact lt_of_le_of_ne (hymin z (hs.mem_toFinset.mpr hz)) (Ne.symm hzy)
    · exact lt_of_le_of_ne (le_of_not_gt fun hzx => h ⟨z, hz, hzx⟩)
        (fun he => hx (he ▸ hz))

private noncomputable def joinThree {A B C D : Type*}
    [PartialOrder A] [PartialOrder B] [PartialOrder C] [PartialOrder D]
    (f : A ↪o D) (g : B ↪o D) (h : C ↪o D)
    (hfg : ∀ a b, f a < g b) (hfh : ∀ a c, f a < h c) (hgh : ∀ b c, g b < h c)
    (cover : ∀ d, (∃ a, f a = d) ∨ (∃ b, g b = d) ∨ (∃ c, h c = d)) :
    (A ⊕ₗ B ⊕ₗ C) ≃o D := by
  let e := joinEmbeddings f (joinEmbeddings g h hgh) (by
    intro a z
    obtain ⟨z, rfl⟩ := toLex.surjective z
    cases z with
    | inl b => exact hfg a b
    | inr c => exact hfh a c)
  refine OrderIso.ofSurjective e ?_
  intro d
  rcases cover d with ⟨a, ha⟩ | ⟨b, hb⟩ | ⟨c, hc⟩
  · exact ⟨Sum.inlₗ a, ha⟩
  · exact ⟨Sum.inrₗ (Sum.inlₗ b), hb⟩
  · exact ⟨Sum.inrₗ (Sum.inrₗ c), hc⟩

private lemma pairEmbedding {I : Type*} [LinearOrder I] {y x : I} (hne : y ≠ x) :
    ∃ e : Fin 2 ↪o I, Set.range e = {y, x} := by
  have mk (a b : I) (hab : a < b) : ∃ e : Fin 2 ↪o I, Set.range e = {a, b} := by
    let e := OrderEmbedding.ofStrictMono (![a, b] : Fin 2 → I) (by
      simp [StrictMono, Fin.forall_fin_two, hab])
    refine ⟨e, ?_⟩
    ext z
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
    change (a = z ∨ b = z) ↔ (z = a ∨ z = b)
    simp [eq_comm]
  rcases lt_or_gt_of_ne hne with h | h
  · exact mk y x h
  · rw [Set.pair_comm]
    exact mk x y h

private abbrev includeSum {X P : Type*} [LinearOrder X] [PartialOrder P] {s t : Set X}
    (h : s ⊆ t) : (s ×ₗ P) ↪o (t ×ₗ P) :=
  liftIndex (includeIndex h)

/-- Inserting a single index beside a neighboring index replaces one copy by two. -/
private theorem insertElementary {X P : Type*} [LinearOrder X] [PartialOrder P]
    (hP : SelfAdditive P) {s : Set X} (hs : s.Finite) (hne : s.Nonempty) {x : X} (hx : x ∉ s) :
    IsElementary (includeSum (P := P) (Set.subset_insert x s)) := by
  classical
  obtain ⟨y, hy, near⟩ := nearest hs hne hx
  let t : Set X := insert x s
  have hst : s ⊆ t := Set.subset_insert x s
  let y₀ : ↥s := ⟨y, hy⟩
  let y₁ : ↥t := includeIndex hst y₀
  let x₁ : ↥t := ⟨x, Set.mem_insert _ _⟩
  have hyx : y₁ ≠ x₁ := by
    intro he
    have huv : y = x := congrArg Subtype.val he
    exact hx (huv ▸ hy)
  obtain ⟨e, he⟩ := pairEmbedding hyx
  have he_cases (j : Fin 2) : e j = y₁ ∨ e j = x₁ := by
    have hj : e j ∈ ({y₁, x₁} : Set ↥t) := he ▸ Set.mem_range_self j
    simpa using hj
  have hy_range : y₁ ∈ Set.range e := he.symm ▸ (by simp : y₁ ∈ ({y₁, x₁} : Set ↥t))
  have hx_range : x₁ ∈ Set.range e := he.symm ▸ (by simp : x₁ ∈ ({y₁, x₁} : Set ↥t))
  obtain ⟨i, hi⟩ := hy_range
  obtain ⟨j, hj⟩ := hx_range
  let l : Set X := {z | z ∈ s ∧ z < y ∧ z < x}
  let r : Set X := {z | z ∈ s ∧ y < z ∧ x < z}
  have hls : l ⊆ s := fun _ hz => hz.1
  have hrs : r ⊆ s := fun _ hz => hz.1
  let fl : (l ×ₗ P) ↪o (s ×ₗ P) := includeSum hls
  let fm : P ↪o (s ×ₗ P) := fiber y₀
  let fr : (r ×ₗ P) ↪o (s ×ₗ P) := includeSum hrs
  let gl : (l ×ₗ P) ↪o (t ×ₗ P) := includeSum (hls.trans hst)
  let gm : (Fin 2 ×ₗ P) ↪o (t ×ₗ P) := liftIndex e
  let gr : (r ×ₗ P) ↪o (t ×ₗ P) := includeSum (hrs.trans hst)
  have fcover (d : s ×ₗ P) :
      (∃ a, fl a = d) ∨ (∃ b, fm b = d) ∨ (∃ c, fr c = d) := by
    obtain ⟨⟨z, p⟩, rfl⟩ := toLex.surjective d
    by_cases hz : (z : X) = y
    · exact Or.inr (Or.inl ⟨p, congrArg (fun w : ↥s => toLex (w, p)) (Subtype.ext hz.symm)⟩)
    · rcases near z z.property hz with h | h
      · exact Or.inl ⟨toLex (⟨z, z.property, h⟩, p), rfl⟩
      · exact Or.inr (Or.inr ⟨toLex (⟨z, z.property, h⟩, p), rfl⟩)
  have gcover (d : t ×ₗ P) :
      (∃ a, gl a = d) ∨ (∃ b, gm b = d) ∨ (∃ c, gr c = d) := by
    obtain ⟨⟨z, p⟩, rfl⟩ := toLex.surjective d
    rcases Set.mem_insert_iff.mp z.property with hz | hz
    · exact Or.inr (Or.inl ⟨toLex (j, p),
        congrArg (fun w : ↥t => toLex (w, p)) (hj.trans (Subtype.ext hz.symm))⟩)
    · by_cases hzy : (z : X) = y
      · exact Or.inr (Or.inl ⟨toLex (i, p),
          congrArg (fun w : ↥t => toLex (w, p)) (hi.trans (Subtype.ext hzy.symm))⟩)
      · rcases near z hz hzy with h | h
        · exact Or.inl ⟨toLex (⟨z, hz, h⟩, p), rfl⟩
        · exact Or.inr (Or.inr ⟨toLex (⟨z, hz, h⟩, p), rfl⟩)
  let f := joinThree fl fm fr
    (fun a _ => Prod.Lex.lt_iff.mpr (Or.inl (ofLex a).1.property.2.1))
    (fun a c => Prod.Lex.lt_iff.mpr (Or.inl (by
      change ((ofLex a).1 : X) < ((ofLex c).1 : X)
      exact lt_trans (ofLex a).1.property.2.1 (ofLex c).1.property.2.1)))
    (fun _ c => Prod.Lex.lt_iff.mpr (Or.inl (ofLex c).1.property.2.1)) fcover
  let g := joinThree gl gm gr
    (fun a b => Prod.Lex.lt_iff.mpr (Or.inl (by
      change ((ofLex a).1 : X) < (e (ofLex b).1 : X)
      rcases he_cases (ofLex b).1 with h | h <;> rw [h]
      · exact (ofLex a).1.property.2.1
      · exact (ofLex a).1.property.2.2)))
    (fun a c => Prod.Lex.lt_iff.mpr (Or.inl (by
      change ((ofLex a).1 : X) < ((ofLex c).1 : X)
      exact lt_trans (ofLex a).1.property.2.1 (ofLex c).1.property.2.1)))
    (fun b c => Prod.Lex.lt_iff.mpr (Or.inl (by
      change (e (ofLex b).1 : X) < ((ofLex c).1 : X)
      rcases he_cases (ofLex b).1 with h | h <;> rw [h]
      · exact (ofLex c).1.property.2.1
      · exact (ofLex c).1.property.2.2))) gcover
  obtain ⟨m, hm⟩ := hP i
  let middle := sumElementary (ElementaryEmbedding.refl Language.order (l ×ₗ P))
    (sumElementary m (ElementaryEmbedding.refl Language.order (r ×ₗ P)))
  refine ⟨(orderIsoElementary g).comp (middle.comp (orderIsoElementary f.symm)), ?_⟩
  intro d
  obtain ⟨z, rfl⟩ := f.surjective d
  simp only [ElementaryEmbedding.comp_apply]
  have hf : orderIsoElementary f.symm (f z) = z := f.symm_apply_apply z
  rw [hf]
  obtain ⟨z, rfl⟩ := toLex.surjective z
  rcases z with a | b
  · rfl
  · obtain ⟨b, rfl⟩ := toLex.surjective b
    rcases b with b | c
    · change gm (m b) = includeSum hst (fm b)
      rw [hm b]
      exact congrArg (fun w : ↥t => toLex (w, b)) hi
    · rfl

private theorem elementaryComp {A B C : Type*} [PartialOrder A] [PartialOrder B] [PartialOrder C]
    {f : A → B} {g : B → C} (hf : IsElementary f) (hg : IsElementary g) :
    IsElementary (g ∘ f) := by
  obtain ⟨e, he⟩ := hf
  obtain ⟨k, hk⟩ := hg
  exact ⟨k.comp e, fun a => by simp [he, hk]⟩

private theorem finiteElementary {X P : Type*} [LinearOrder X] [PartialOrder P]
    (hP : SelfAdditive P) {s t : Set X} (hnt : s.Nonempty) (hst : s ⊆ t) (ht : t.Finite) :
    IsElementary (includeSum (P := P) hst) := by
  have hs := ht.subset hst
  have extend (u : Set X) (hu : u.Finite) :
      ∀ h : s ⊆ s ∪ u, IsElementary (includeSum (P := P) h) := by
    induction u, hu using Set.Finite.induction_on with
    | empty =>
      rw [Set.union_empty]
      intro h
      exact ⟨ElementaryEmbedding.refl Language.order _, fun _ => rfl⟩
    | @insert x u _ hu ih =>
      rw [Set.union_insert]
      by_cases hx : x ∈ s ∪ u
      · rw [Set.insert_eq_of_mem hx]
        exact ih
      · intro h
        have hcomp := elementaryComp (ih Set.subset_union_left) (insertElementary hP (hs.union hu)
          (hnt.mono Set.subset_union_left) hx)
        exact hcomp
  have he := extend t ht
  rw [Set.union_eq_right.mpr hst] at he
  exact he hst

private theorem mapClosed {A B : Type*} [PartialOrder A] [PartialOrder B]
    (e : A ↪ₑ[Language.order] B) {n : ℕ} (φ : Language.order.BoundedFormula Empty n) (x : Fin n → A) :
    φ.Realize default (e ∘ x) ↔ φ.Realize default x := by
  simpa only [Unique.eq_default (e ∘ (default : Empty → A))] using
    e.map_boundedFormula φ default x

/-- A tuple in a nonempty finite subsum has the same formulas in every larger sum. -/
private theorem finiteRealize {X P : Type*} [LinearOrder X] [PartialOrder P]
    (hP : SelfAdditive P) {n : ℕ} (φ : Language.order.BoundedFormula Empty n) :
    ∀ {s t : Set X} (hst : s ⊆ t), s.Finite → s.Nonempty → ∀ (x : Fin n → s ×ₗ P),
      φ.Realize default (includeSum hst ∘ x) ↔ φ.Realize default x := by
  induction φ with
  | falsum => intros; rfl
  | equal a b =>
    obtain ⟨i, rfl⟩ := closed_term_eq_var a
    obtain ⟨j, rfl⟩ := closed_term_eq_var b
    intro s t hst _ _ x
    exact (includeSum hst).injective.eq_iff
  | rel R ts =>
    cases R
    obtain ⟨i, hi⟩ := closed_term_eq_var (ts 0)
    obtain ⟨j, hj⟩ := closed_term_eq_var (ts 1)
    intro s t hst _ _ x
    change ((ts 0).realize _ ≤ (ts 1).realize _) ↔
      ((ts 0).realize _ ≤ (ts 1).realize _)
    simp only [hi, hj, Term.realize_var, Sum.elim_inr, Function.comp_apply,
      OrderEmbedding.le_iff_le]
  | imp φ ψ ihφ ihψ =>
    intro s t hst hs hn x
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp, ihφ hst hs hn, ihψ hst hs hn]
  | all φ ih =>
    intro s t hst hs hn x
    simp only [BoundedFormula.realize_all]
    constructor
    · intro h a
      apply (ih hst hs hn (Fin.snoc x a)).1
      rw [Fin.comp_snoc]
      exact h (includeSum hst a)
    · intro h a
      let z := (ofLex a).1
      let s' : Set X := insert (z : X) s
      have hss' : s ⊆ s' := Set.subset_insert _ _
      have hs't : s' ⊆ t := Set.insert_subset z.property hst
      let a' : s' ×ₗ P := toLex (⟨z, Set.mem_insert _ _⟩, (ofLex a).2)
      have ha : includeSum hs't a' = a := rfl
      obtain ⟨e, he⟩ := finiteElementary hP hn hss' (hs.insert (z : X))
      have h' : (φ.all).Realize default (includeSum hss' ∘ x) := by
        simpa only [Function.comp_def, he] using (mapClosed e φ.all x).2 h
      have hv := (ih hs't (hs.insert (z : X)) (hn.mono hss')
        (Fin.snoc (includeSum hss' ∘ x) a')).2 ((BoundedFormula.realize_all.mp h') a')
      rw [Fin.comp_snoc, ha] at hv
      exact hv

private theorem subsetElementary {X P : Type*} [LinearOrder X] [PartialOrder P]
    (hP : SelfAdditive P) {s t : Set X} (hst : s ⊆ t) (hn : s.Nonempty) :
    IsElementary (includeSum (P := P) hst) := by
  refine ⟨elementaryOfClosed (includeSum hst) ?_, fun _ => rfl⟩
  intro n φ x
  obtain ⟨d, hd⟩ := hn
  let indices (i : Fin n) : X := (ofLex (x i)).1
  let r : Set X := insert d (Set.range indices)
  have hrs : r ⊆ s := Set.insert_subset hd (by
    rintro _ ⟨i, rfl⟩
    exact (ofLex (x i)).1.property)
  have hr : r.Finite := (Set.finite_range indices).insert d
  have hrn : r.Nonempty := ⟨d, Set.mem_insert _ _⟩
  let x' (i : Fin n) : r ×ₗ P :=
    toLex (⟨indices i, Set.mem_insert_of_mem _ (Set.mem_range_self i)⟩, (ofLex (x i)).2)
  exact (finiteRealize hP φ (hrs.trans hst) hr hrn x').trans
    (finiteRealize hP φ hrs hr hrn x').symm

end OMA.P_mo_310893

open FirstOrder OMA.P_mo_310893 in
theorem OMA.solution : type_of% @OMA.S_mo_310893.main := by
  intro P _ hP X _ Y hY
  let e : (↥(Set.univ : Set X) ×ₗ P) ≃o (X ×ₗ P) :=
    OrderIso.ofSurjective (liftIndex (OrderEmbedding.subtype (· ∈ (Set.univ : Set X))))
      (by
        intro z
        obtain ⟨⟨x, p⟩, rfl⟩ := toLex.surjective z
        exact ⟨toLex (⟨x, Set.mem_univ _⟩, p), rfl⟩)
  have he : OMA.S_mo_310893.IsElementary e := ⟨orderIsoElementary e, fun _ => rfl⟩
  have hcomp := elementaryComp (subsetElementary hP (Set.subset_univ Y) hY) he
  exact hcomp
