import FormalConjectures.ErdosProblems.«601»

/-!
# A set-family criterion for the ordinal path problem

We give a criterion using just the order and a closure operation on families
of subsets. It applies without cofinality, cardinality or limit assumptions.

A family F qualifies on a support S by the following inductive rules.
* On the empty support require the empty set to belong to F.
* Adjoin a new point to the support if its singleton belongs to F.
* For a disjoint partition of the support, take any qualifying family on
  each part. If F contains the product of these families (every set whose
  restrictions belong to the respective families), F qualifies.

Test the single family consisting of the subsets of order type strictly
less than the ambient ordinal. The answer is positive exactly when that
family does **not** qualify on the whole support.

We prove a general representation theorem for the closure operation.
One direction constructs a rayless witness by the inductive rules.
In the other direction, a failure of closure yields a nested sequence of
bad components and adjacent points, giving an injective infinite path.
This is a structural criterion, not a claim that all limit ordinals
pass the test.
-/

open Ordinal SimpleGraph

namespace OMA.Family601

variable {V : Type}

inductive Qualifies : Set V → Set (Set V) → Prop
  | empty {F} (h : ∅ ∈ F) : Qualifies ∅ F
  | point {S F} {x : V} (hx : x ∉ S) (hs : {x} ∈ F)
      (h : Qualifies S F) : Qualifies (insert x S) F
  | product {S F} (P : Set (Set V)) (f : Set V → Set (Set V))
      (hu : ⋃₀ P = S) (hd : P.PairwiseDisjoint id)
      (h : ∀ D ∈ P, Qualifies D (f D))
      (hf : ∀ X ⊆ S, (∀ D ∈ P, X ∩ D ∈ f D) → X ∈ F) :
      Qualifies S F

def test (α : Ordinal.{0}) : Prop :=
  ¬Qualifies (Set.univ : Set α.ToType) {X | typeLT X < α}

def rayless (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ w : ℕ → V, Function.Injective w → (∀ n, w n ∈ S) →
    (∀ n, G.Adj (w n) (w (n+1))) → False

def cone (G : SimpleGraph V) (x : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∨ (a ≠ b ∧ (a = x ∨ b = x))
  symm := by
    constructor
    rintro a b (h | ⟨hne,h⟩)
    · exact .inl h.symm
    · exact .inr ⟨hne.symm,h.symm⟩
  loopless := ⟨fun _ h => h.elim (G.irrefl ·) (fun hh => hh.1 rfl)⟩

lemma cone_rayless {G : SimpleGraph V} {S : Set V} (h : rayless G S) (x : V) :
    rayless (cone G x) (insert x S) := by
  intro w hi hs ha
  obtain ⟨m,hm⟩ : ∃ m : ℕ, ∀ i, w (m+i) ≠ x := by
    by_cases he : ∃ j, w j = x
    · obtain ⟨j,rfl⟩ := he
      exact ⟨j+1, fun i he => by have := hi he; omega⟩
    · exact ⟨0, fun i h => he ⟨_,h⟩⟩
  refine h (fun i => w (m+i)) (fun _ _ he => Nat.add_left_cancel (hi he))
    (fun i => (Set.mem_insert_iff.mp (hs _)).resolve_left (hm i)) ?_
  intro i
  exact (ha (m+i)).resolve_right fun he => he.2.elim (hm i) (hm (i+1))

def parallel (P : Set (Set V)) (G : Set V → SimpleGraph V) : SimpleGraph V where
  Adj a b := ∃ D ∈ P, a ∈ D ∧ b ∈ D ∧ (G D).Adj a b
  symm := by
    constructor
    rintro a b ⟨D,hD,ha,hb,h⟩
    exact ⟨D,hD,hb,ha,h.symm⟩
  loopless := by
    constructor
    rintro a ⟨D,_,_,_,h⟩
    exact (G D).irrefl h

lemma parallel_rayless {P : Set (Set V)} {G : Set V → SimpleGraph V}
    (hd : P.PairwiseDisjoint id) (h : ∀ D ∈ P, rayless (G D) D) (S : Set V) :
    rayless (parallel P G) S := by
  intro w hi _ ha
  obtain ⟨D,hD,h0,_⟩ := ha 0
  have step (i) (hm : w i ∈ D) : w (i+1) ∈ D ∧ (G D).Adj (w i) (w (i+1)) := by
    obtain ⟨B,hB,hb,hb',he⟩ := ha i
    have heq : B = D := Set.pairwiseDisjoint_iff.mp hd hB hD ⟨w i,hb,hm⟩
    subst B
    exact ⟨hb',he⟩
  have hw (i : ℕ) : w i ∈ D := Nat.rec h0 (fun j hj => (step j hj).1) i
  exact h D hD w hi hw (fun i => (step i (hw i)).2)

theorem represent {S : Set V} {F : Set (Set V)} (h : Qualifies S F) :
    ∃ G : SimpleGraph V, rayless G S ∧ ∀ X ⊆ S, G.IsIndepSet X → X ∈ F := by
  induction h with
  | empty he =>
    refine ⟨⊥, fun w _ hw _ => hw 0, fun X hx _ => ?_⟩
    rwa [Set.subset_empty_iff.mp hx]
  | @point S F x _ hs _ ih =>
    obtain ⟨G,hg,hx⟩ := ih
    refine ⟨cone G x, cone_rayless hg x, fun X hX hi => ?_⟩
    by_cases hm : x ∈ X
    · have he : X = {x} := by
        ext y
        rw [Set.mem_singleton_iff]
        exact ⟨fun hy => by_contra fun hne => hi hy hm hne (.inr ⟨hne,.inr rfl⟩),
          fun h => h ▸ hm⟩
      rwa [he]
    · exact hx X (fun y hy => (Set.mem_insert_iff.mp (hX hy)).resolve_left
        (fun he => hm (he ▸ hy))) (fun _ ha _ hb hne he => hi ha hb hne (.inl he))
  | @product S F P f _ hd _ hf ih =>
    choose! G hg hi using ih
    refine ⟨parallel P G, parallel_rayless hd hg S, fun X hx hind => hf X hx ?_⟩
    intro D hD
    exact hi D hD _ Set.inter_subset_right fun _ ha _ hb hne he =>
      hind ha.1 hb.1 hne ⟨D,hD,ha.2,hb.2,he⟩

section Components

variable (G : SimpleGraph V) {S : Set V} {x y z : V}

def stable (S D : Set V) : Prop :=
  ∀ a ∈ D, ∀ b ∈ S, G.Adj a b → b ∈ D

def piece (S : Set V) (x : V) : Set V :=
  {y | y ∈ S ∧ ∀ D, stable G S D → x ∈ D → y ∈ D}

lemma self_piece (hx : x ∈ S) : x ∈ piece G S x :=
  ⟨hx, fun _ _ h => h⟩

lemma stable_piece (S : Set V) (x : V) : stable G S (piece G S x) :=
  fun a ha b hb e => ⟨hb, fun D hd h => hd a (ha.2 D hd h) b hb e⟩

lemma piece_symm (hx : x ∈ S) (hy : y ∈ piece G S x) : x ∈ piece G S y := by
  refine ⟨hx, fun D hd h => ?_⟩
  have hc : stable G S (S \ D) := by
    intro a ha b hb e
    exact ⟨hb, fun hb' => ha.2 (hd b hb' a ha.1 e.symm)⟩
  exact by_contra fun h' => (hy.2 _ hc ⟨hx,h'⟩).2 h

lemma piece_eq (hx : x ∈ S) (hy : y ∈ piece G S x) :
    piece G S y = piece G S x := by
  exact Set.Subset.antisymm (fun _ hz => hz.2 _ (stable_piece G S x) hy)
    (fun _ hz => hz.2 _ (stable_piece G S y) (piece_symm G hx hy))

lemma neighbor (hx : x ∈ S) (hy : y ∈ piece G S x \ {x}) :
    ∃ z ∈ piece G (piece G S x \ {x}) y, G.Adj x z := by
  let D := piece G (piece G S x \ {x}) y
  by_contra! h
  have hd : stable G S D := by
    intro a ha b hb e
    have hbp := stable_piece G S x a ha.1.1 b hb e
    have hne : b ≠ x := by
      rintro rfl
      exact h a ha e.symm
    exact stable_piece G _ y a ha b ⟨hbp,hne⟩ e
  have hxd : x ∈ D := (piece_symm G hx hy.1).2 D hd (self_piece G hy)
  exact hxd.1.2 rfl

def independent : Set (Set V) := {X | G.IsIndepSet X}

lemma bad_piece (h : ¬ Qualifies S (independent G)) :
    ∃ x ∈ S, ¬Qualifies (piece G S x) (independent G) := by
  by_contra! hn
  apply h
  refine Qualifies.product (piece G S '' S) (fun _ => independent G) ?_ ?_ ?_ ?_
  · ext y
    constructor
    · rintro ⟨_, ⟨x,_,rfl⟩, hy⟩
      exact hy.1
    · exact fun hy => ⟨_,⟨y,hy,rfl⟩, self_piece G hy⟩
  · apply Set.pairwiseDisjoint_iff.mpr
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ⟨z,hz,hz'⟩
    exact (piece_eq G hx hz).symm.trans (piece_eq G hy hz')
  · rintro _ ⟨x,hx,rfl⟩
    exact hn x hx
  · intro X hX hp a ha b hb hne he
    have hx := hX ha
    have hm := self_piece G hx
    exact hp _ ⟨a,hx,rfl⟩ ⟨ha,hm⟩ ⟨hb,stable_piece G S a a hm b (hX hb) he⟩ hne he

def State := {z : Set V × V // z.2 ∈ z.1 ∧ ¬Qualifies (piece G z.1 z.2) (independent G)}

lemma advance (s : State G) :
    ∃ t : State G, t.val.1 ⊆ s.val.1 \ {s.val.2} ∧ G.Adj s.val.2 t.val.2 := by
  let C := piece G s.val.1 s.val.2
  let D := C \ {s.val.2}
  have hbad : ¬Qualifies D (independent G) := by
    intro h
    have hp : {s.val.2} ∈ independent G := by
      intro x hx y hy hne
      exact (hne ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm)).elim
    have hi : insert s.val.2 D = C := by
      ext x
      have hm : s.val.2 ∈ C := self_piece G s.property.1
      simp only [D, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      grind
    apply s.property.2
    rw [← show insert s.val.2 D = piece G s.val.1 s.val.2 from hi]
    exact .point (fun h => h.2 rfl) hp h
  obtain ⟨y,hy,hy'⟩ := bad_piece G hbad
  obtain ⟨z,hz,e⟩ := neighbor G s.property.1 hy
  have hb : ¬Qualifies (piece G D z) (independent G) := by
    rw [piece_eq G hy hz]
    exact hy'
  exact ⟨⟨(D,z), hz.1, hb⟩, fun _ h => ⟨h.1.1,h.2⟩, e⟩

end Components

lemma qualifies_of_rayless {G : SimpleGraph V} {S : Set V} (hr : rayless G S) :
    Qualifies S (independent G) := by
  by_contra h
  obtain ⟨x,hx,hb⟩ := bad_piece G h
  choose next hs ha using advance G
  let w (n : ℕ) := next^[n] (⟨(S,x),hx,hb⟩ : State G)
  let f (n : ℕ) := (w n).val.2
  let D (n : ℕ) := (w n).val.1
  have he (n : ℕ) : w (n+1) = next (w n) := Function.iterate_succ_apply' _ _ _
  have small (n : ℕ) : D (n+1) ⊆ D n \ {f n} := by
    unfold D
    rw [he]
    exact hs _
  have anti : Antitone D := antitone_nat_of_succ_le fun i => (small i).trans Set.sdiff_subset
  have hm (n) : f n ∈ D n := (w n).property.1
  have hne (i j : ℕ) (hij : i < j) : f i ≠ f j :=
    fun hij' => (small i (anti hij (hm j))).2 hij'.symm
  refine hr f (fun {i j} h => ?_) (fun i => anti (Nat.zero_le i) (hm i)) ?_
  · exact le_antisymm (le_of_not_gt fun hij => hne _ _ hij h.symm)
      (le_of_not_gt fun hij => hne _ _ hij h)
  · intro n
    unfold f
    rw [he]
    exact ha _

theorem representation {S : Set V} {F : Set (Set V)} :
    Qualifies S F ↔
      ∃ G : SimpleGraph V, rayless G S ∧ ∀ X ⊆ S, G.IsIndepSet X → X ∈ F := by
  refine ⟨represent, ?_⟩
  rintro ⟨G,hg,h⟩
  refine Qualifies.product {S} (fun _ => independent G) (by simp) ?_ ?_ ?_
  · exact Set.pairwiseDisjoint_singleton _ _
  · intro D hd
    rw [Set.mem_singleton_iff.mp hd]
    exact qualifies_of_rayless hg
  · intro X hx hf
    have hi := hf S (Set.mem_singleton _)
    rw [Set.inter_eq_self_of_subset_left hx] at hi
    exact h X hx hi

theorem criterion (α : Ordinal.{0}) : Erdos601.HasPathOrIndepSetOfType α ↔ test α := by
  unfold test
  rw [representation]
  constructor
  · rintro h ⟨G,hg,hi⟩
    rcases h G with ⟨w,hw,ha⟩ | ⟨X,hX,he⟩
    · exact hg w hw (fun _ => Set.mem_univ _) ha
    · have hlt : typeLT X < α := hi X (Set.subset_univ _) hX
      exact hlt.ne he
  · intro h G
    by_cases hp : ∃ w : ℕ → α.ToType, Function.Injective w ∧ ∀ n, G.Adj (w n) (w (n+1))
    · exact .inl hp
    right
    by_contra hh
    apply h
    refine ⟨G, fun w hw _ ha => hp ⟨w,hw,ha⟩, fun X _ hi => ?_⟩
    have hle : typeLT X ≤ α := (Ordinal.type_set_le _).trans (Ordinal.type_toType α).le
    exact hle.lt_of_ne fun he => hh ⟨X,hi,he⟩

end OMA.Family601

def OMA.answer : Ordinal.{0} → Prop := OMA.Family601.test

theorem OMA.solution : Erdos601.erdos_601.answer = OMA.answer →
    type_of% @Erdos601.erdos_601 := by
  intro ha
  rw [ha]
  exact fun α _ => OMA.Family601.criterion α
