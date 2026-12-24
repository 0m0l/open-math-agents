import OMAReductions.R_opg_adams_conjecture_R3
import Mathlib

/-! Delete one vertex. If there is a one-way cut, a reversal at the
deleted vertex saves at least four cycles. The two remaining regimes
concern expansion in tournaments without a separating vertex.
The dense cut threshold is motivated by @bravehon8690's asymptotic
argument on the parent board. No asymptotic claim is used here. -/

namespace OMA.R_opg_adams_conjecture_R3_H2_R2

open OMA.S_opg_adams_conjecture (cycles reverse)

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/196615 (via LTS Wiki)
-- Path definitions and gain identity copied from @zaileron's R3.
/-! ## Simple directed paths -/

/-- The simple directed paths from `x` to `y` in the digraph `adj`: the duplicate-free vertex
lists that start at `x`, end at `y`, and have every pair of consecutive vertices adjacent
(`List.IsChain` is the current name of `List.Chain'`). -/
private def pathSet {n : ℕ} (adj : Fin n → Fin n → Prop) (x y : Fin n) : Set (List (Fin n)) :=
  {l | l.Nodup ∧ l.IsChain adj ∧ l.head? = some x ∧ l.getLast? = some y}

/-- The number of simple directed paths from `x` to `y`. -/
private noncomputable def pathCount {n : ℕ} (adj : Fin n → Fin n → Prop) (x y : Fin n) : ℕ :=
  (pathSet adj x y).ncard

/-! ## List facts -/

section ListFacts

variable {α : Type*}

private theorem zip_cons_append_singleton (y : α) : ∀ (x : α) (t : List α),
    (x :: t).zip (t ++ [y]) = (x :: t).zip t ++ [((x :: t).getLast (List.cons_ne_nil x t), y)]
  | x, [] => by simp
  | x, z :: t => by
    rw [List.cons_append, List.zip_cons_cons, zip_cons_append_singleton y z t, List.zip_cons_cons]
    simp

private theorem exists_eq_cons_of_head? {l : List α} {x : α} (hx : l.head? = some x) :
    ∃ t, l = x :: t :=
  List.head?_eq_some_iff.1 hx

/-- The arcs of the closed walk along `l` are the arcs of the path `l` and the closing arc. -/
private theorem mem_zip_rotate_one {l : List α} {x y : α} (hx : l.head? = some x)
    (hy : l.getLast? = some y) (p : α × α) :
    p ∈ l.zip (l.rotate 1) ↔ p ∈ l.zip l.tail ∨ p = (y, x) := by
  obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? hx
  have hy' : (x :: t).getLast (List.cons_ne_nil x t) = y := by
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil x t)] at hy
    exact Option.some.inj hy
  have hrot : (x :: t).rotate 1 = t ++ [x] := by simp
  rw [hrot, zip_cons_append_singleton, List.mem_append, List.mem_singleton, hy', List.tail_cons]

/-- Rotating a list does not change the arcs of its closed walk. -/
private theorem mem_zip_rotate_rotate (l : List α) (k : ℕ) (p : α × α) :
    p ∈ (l.rotate k).zip ((l.rotate k).rotate 1) ↔ p ∈ l.zip (l.rotate 1) := by
  have h1 : (l.rotate k).rotate 1 = (l.rotate 1).rotate k := by
    rw [List.rotate_rotate, List.rotate_rotate, Nat.add_comm]
  rw [h1, List.zip_eq_zipWith, List.zip_eq_zipWith,
    ← List.zipWith_rotate_distrib _ _ _ _ (by simp), List.mem_rotate]

private theorem isChain_iff_forall_zip_tail (R : α → α → Prop) : ∀ l : List α,
    l.IsChain R ↔ ∀ p ∈ l.zip l.tail, R p.1 p.2
  | [] => by simp
  | [x] => by simp
  | x :: y :: t => by
    rw [List.isChain_cons_cons, isChain_iff_forall_zip_tail R (y :: t)]
    simp

/-- In a duplicate-free list, no arc of the path ends at its first vertex. -/
private theorem snd_ne_of_mem_zip_tail {l : List α} {x : α} (hl : l.Nodup) (hx : l.head? = some x)
    {p : α × α} (hp : p ∈ l.zip l.tail) : p.2 ≠ x := by
  obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? hx
  intro h
  have h2 : p.2 ∈ t := (List.of_mem_zip hp).2
  rw [h] at h2
  exact (List.nodup_cons.1 hl).1 h2

/-- A duplicate-free list is determined by its first vertex and its set of path arcs. -/
private theorem eq_of_head_of_zip_tail : ∀ (l l' : List α), l.Nodup → l'.Nodup → l.head? = l'.head? →
    (∀ p, p ∈ l.zip l.tail ↔ p ∈ l'.zip l'.tail) → l = l'
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | [x], [x'], _, _, h, _ => by simpa using h
  | [x], x' :: y' :: t', _, _, _, H => by
    exfalso
    have := (H (x', y')).2 (by simp)
    simp at this
  | x :: y :: t, [x'], _, _, _, H => by
    exfalso
    have := (H (x, y)).1 (by simp)
    simp at this
  | x :: y :: t, x' :: y' :: t', hl, hl', h, H => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    have hxy : y = y' := by
      have h1 := (H (x, y)).1 (by simp)
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, true_and] at h1
      rcases h1 with h1 | h1
      · exact h1
      · exact absurd (List.of_mem_zip h1).1 (List.nodup_cons.1 hl').1
    subst hxy
    have key : ∀ p, p ∈ (y :: t).zip (y :: t).tail ↔ p ∈ (y :: t').zip (y :: t').tail := by
      intro p
      have hp := H p
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp ⊢
      constructor
      · intro hp1
        rcases hp.1 (Or.inr hp1) with h2 | h2
        · subst h2
          exact absurd (List.of_mem_zip hp1).1 (List.nodup_cons.1 hl).1
        · exact h2
      · intro hp1
        rcases hp.2 (Or.inr hp1) with h2 | h2
        · subst h2
          exact absurd (List.of_mem_zip hp1).1 (List.nodup_cons.1 hl').1
        · exact h2
    rw [eq_of_head_of_zip_tail (y :: t) (y :: t') hl.of_cons hl'.of_cons rfl key]

/-- A duplicate-free list from `a` to `b` whose path uses the arc `(a, b)` is `[a, b]`. -/
private theorem eq_pair_of_mem_zip_tail {l : List α} {a b : α} (hl : l.Nodup) (ha : l.head? = some a)
    (hb : l.getLast? = some b) (hp : (a, b) ∈ l.zip l.tail) : l = [a, b] := by
  obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? ha
  rcases t with _ | ⟨y, t⟩
  · simp at hp
  · simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, true_and] at hp
    rcases hp with hy | hp
    · subst hy
      rcases t with _ | ⟨z, t⟩
      · rfl
      · exfalso
        have hmem : b ∈ z :: t := by
          rw [List.getLast?_cons_cons, List.getLast?_cons_cons] at hb
          exact List.mem_of_getLast? hb
        exact (List.nodup_cons.1 (List.nodup_cons.1 hl).2).1 hmem
    · exact absurd (List.of_mem_zip hp).1 (List.nodup_cons.1 hl).1

end ListFacts

/-! ## Finiteness -/

variable {n : ℕ}

private theorem pathSet_finite (adj : Fin n → Fin n → Prop) (x y : Fin n) : (pathSet adj x y).Finite := by
  apply (List.finite_length_le (Fin n) n).subset
  intro l hl
  have h := hl.1.length_le_card
  simpa using h

private theorem cycles_finite (adj : Fin n → Fin n → Prop) : (cycles adj).Finite :=
  Set.toFinite _

/-! ## Cycles -/

private theorem mem_cycles_iff (R : Fin n → Fin n → Prop) (C : Finset (Fin n × Fin n)) :
    C ∈ cycles R ↔ (∃ l : List (Fin n), l.Nodup ∧ 3 ≤ l.length ∧
      C = (l.zip (l.rotate 1)).toFinset) ∧ ∀ p ∈ C, R p.1 p.2 := by
  constructor
  · rintro ⟨l, hnd, hlen, hR, rfl⟩
    exact ⟨⟨l, hnd, hlen, rfl⟩, fun p hp => hR p (List.mem_toFinset.1 hp)⟩
  · rintro ⟨⟨l, hnd, hlen, rfl⟩, hR⟩
    exact ⟨l, hnd, hlen, fun p hp => hR p (List.mem_toFinset.2 hp), rfl⟩

/-- (i) The cycles avoiding the arc `(a, b)` are the cycles of the reversed digraph avoiding
`(b, a)`. -/
private theorem cycles_sdiff_eq (adj : Fin n → Fin n → Prop) (a b : Fin n) (hne : a ≠ b)
    (hba : ¬ adj b a) :
    cycles adj \ {C | (a, b) ∈ C} = cycles (reverse adj a b) \ {C | (b, a) ∈ C} := by
  ext C
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_cycles_iff]
  constructor
  · rintro ⟨⟨hshape, hR⟩, hC⟩
    refine ⟨⟨hshape, fun p hp => Or.inl ⟨hR p hp, ?_⟩⟩, fun h => hba (hR _ h)⟩
    rintro ⟨h1, h2⟩
    apply hC
    have : p = (a, b) := Prod.ext h1 h2
    rw [← this]
    exact hp
  · rintro ⟨⟨hshape, hR⟩, hC⟩
    refine ⟨⟨hshape, fun p hp => ?_⟩, fun h => ?_⟩
    · rcases hR p hp with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact h1
      · exfalso
        apply hC
        have : p = (b, a) := Prod.ext h1 h2
        rw [← this]
        exact hp
    · rcases hR _ h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2 ⟨rfl, rfl⟩
      · exact hne h1

private theorem three_le_length (R : Fin n → Fin n → Prop) (u v : Fin n) (hne : u ≠ v) (hvu : ¬ R v u)
    {l : List (Fin n)} (hl : l ∈ pathSet R v u) : 3 ≤ l.length := by
  obtain ⟨_, hch, hh, hlast⟩ := hl
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩
  · simp at hh
  · simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hh hlast
    exact absurd (hlast.symm.trans hh) hne
  · simp only [List.head?_cons, Option.some.injEq, List.getLast?_cons_cons,
      List.getLast?_singleton] at hh hlast
    subst hh
    subst hlast
    exact absurd (List.isChain_pair.1 hch) hvu
  · simp

/-- Closing a path from `v` to `u` into its arc set (path arcs and the arc `(u, v)`) is
injective on the paths from `v` to `u`. -/
private theorem injOn_closing (R : Fin n → Fin n → Prop) (u v : Fin n) :
    Set.InjOn (fun l : List (Fin n) => (l.zip (l.rotate 1)).toFinset) (pathSet R v u) := by
  rintro l ⟨hnd, _, hh, hlast⟩ l' ⟨hnd', _, hh', hlast'⟩ heq
  apply eq_of_head_of_zip_tail l l' hnd hnd' (hh.trans hh'.symm)
  intro p
  have hp : p ∈ l.zip (l.rotate 1) ↔ p ∈ l'.zip (l'.rotate 1) := by
    rw [← List.mem_toFinset, ← List.mem_toFinset]
    exact Iff.of_eq (congrArg (p ∈ ·) heq)
  rw [mem_zip_rotate_one hh hlast, mem_zip_rotate_one hh' hlast'] at hp
  constructor
  · intro h
    rcases hp.1 (Or.inl h) with h' | h'
    · exact h'
    · subst h'
      exact absurd rfl (snd_ne_of_mem_zip_tail hnd hh h)
  · intro h
    rcases hp.2 (Or.inl h) with h' | h'
    · exact h'
    · subst h'
      exact absurd rfl (snd_ne_of_mem_zip_tail hnd' hh' h)

/-- (ii) The cycles through the arc `(u, v)` are the closed paths from `v` to `u`. -/
private theorem cycles_inter_eq_image (R : Fin n → Fin n → Prop) (u v : Fin n) (huv : R u v)
    (hvu : ¬ R v u) :
    cycles R ∩ {C | (u, v) ∈ C} =
      (fun l : List (Fin n) => (l.zip (l.rotate 1)).toFinset) '' pathSet R v u := by
  have hne : u ≠ v := by
    rintro rfl
    exact hvu huv
  ext C
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨⟨l, hnd, -, hR, rfl⟩, huvC⟩
    have huvl : (u, v) ∈ l.zip (l.rotate 1) := List.mem_toFinset.1 huvC
    have hvl : v ∈ l := List.mem_rotate.1 (List.of_mem_zip huvl).2
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hvl
    have hrot : (s ++ v :: t).rotate s.length = v :: t ++ s := List.rotate_append_length_eq _ _
    have hmem : ∀ p, p ∈ (v :: t ++ s).zip ((v :: t ++ s).rotate 1) ↔
        p ∈ (s ++ v :: t).zip ((s ++ v :: t).rotate 1) := by
      intro p
      rw [← hrot]
      exact mem_zip_rotate_rotate _ _ _
    have hnd' : (v :: t ++ s).Nodup := by
      rw [← hrot]
      exact List.nodup_rotate.2 hnd
    have hhead : (v :: t ++ s).head? = some v := rfl
    obtain ⟨w, hw⟩ : ∃ w, (v :: t ++ s).getLast? = some w :=
      ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil v (t ++ s))⟩
    have hu : u = w := by
      rcases (mem_zip_rotate_one hhead hw (u, v)).1 ((hmem (u, v)).2 huvl) with h | h
      · exact absurd rfl (snd_ne_of_mem_zip_tail hnd' hhead h)
      · exact (Prod.ext_iff.1 h).1
    subst hu
    refine ⟨v :: t ++ s, ⟨hnd', ?_, hhead, hw⟩, ?_⟩
    · rw [isChain_iff_forall_zip_tail]
      intro p hp
      exact hR p ((hmem p).1 ((mem_zip_rotate_one hhead hw p).2 (Or.inl hp)))
    · ext p
      simp only [List.mem_toFinset]
      exact hmem p
  · rintro ⟨l, hl, rfl⟩
    have hl3 := three_le_length R u v hne hvu hl
    obtain ⟨hnd, hch, hh, hlast⟩ := hl
    refine ⟨⟨l, hnd, hl3, fun p hp => ?_, rfl⟩, ?_⟩
    · rcases (mem_zip_rotate_one hh hlast p).1 hp with h | h
      · exact (isChain_iff_forall_zip_tail R l).1 hch p h
      · subst h
        exact huv
    · exact List.mem_toFinset.2 ((mem_zip_rotate_one hh hlast (u, v)).2 (Or.inr rfl))

private theorem ncard_cycles_inter (R : Fin n → Fin n → Prop) (u v : Fin n) (huv : R u v)
    (hvu : ¬ R v u) : (cycles R ∩ {C | (u, v) ∈ C}).ncard = pathCount R v u := by
  rw [cycles_inter_eq_image R u v huv hvu, (injOn_closing R u v).ncard_image]
  rfl

/-- (iii) The paths from `a` to `b` after reversing `a -> b` are the paths from `a` to `b` other
than the single arc. -/
private theorem pathSet_reverse (adj : Fin n → Fin n → Prop) (a b : Fin n) (hne : a ≠ b) :
    pathSet (reverse adj a b) a b = pathSet adj a b \ {[a, b]} := by
  ext l
  simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hnd, hch, hh, hlast⟩
    have hch' : l.IsChain adj := by
      rw [isChain_iff_forall_zip_tail] at hch ⊢
      intro p hp
      rcases hch p hp with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · exact absurd h2 (snd_ne_of_mem_zip_tail hnd hh hp)
    refine ⟨⟨hnd, hch', hh, hlast⟩, ?_⟩
    rintro rfl
    rcases List.isChain_pair.1 hch with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2 ⟨rfl, rfl⟩
    · exact hne h1
  · rintro ⟨⟨hnd, hch, hh, hlast⟩, hne2⟩
    refine ⟨hnd, ?_, hh, hlast⟩
    rw [isChain_iff_forall_zip_tail] at hch ⊢
    intro p hp
    refine Or.inl ⟨hch p hp, ?_⟩
    rintro ⟨h1, h2⟩
    apply hne2
    have : p = (a, b) := Prod.ext h1 h2
    rw [this] at hp
    exact eq_pair_of_mem_zip_tail hnd hh hlast hp

private theorem pair_mem_pathSet (adj : Fin n → Fin n → Prop) (a b : Fin n) (hab : adj a b)
    (hne : a ≠ b) : [a, b] ∈ pathSet adj a b := by
  refine ⟨?_, List.isChain_pair.2 hab, rfl, rfl⟩
  simp [hne]

private theorem one_le_pathCount (adj : Fin n → Fin n → Prop) (hirr : ∀ i, ¬ adj i i) (a b : Fin n)
    (hab : adj a b) : 1 ≤ pathCount adj a b := by
  have hne : a ≠ b := by
    rintro rfl
    exact hirr a hab
  exact Nat.one_le_iff_ne_zero.2
    ((Set.ncard_pos (pathSet_finite adj a b)).2 ⟨_, pair_mem_pathSet adj a b hab hne⟩).ne'

private theorem pathCount_reverse (adj : Fin n → Fin n → Prop) (a b : Fin n) (hab : adj a b)
    (hne : a ≠ b) : pathCount (reverse adj a b) a b = pathCount adj a b - 1 := by
  rw [pathCount, pathSet_reverse adj a b hne,
    Set.ncard_sdiff_singleton_of_mem (pair_mem_pathSet adj a b hab hne)]
  rfl

/-! ## The gain identity -/

/-- The gain identity for any digraph and any arc `a -> b` whose reverse `b -> a` is not an arc:
the cycles through `a -> b` match the paths from `b` to `a`, and after the reversal the cycles
through `b -> a` match the paths from `a` to `b` other than the single arc. -/
private theorem gain_identity_of_not_adj {n : ℕ} (adj : Fin n → Fin n → Prop) (a b : Fin n)
    (hab : adj a b) (hba : ¬ adj b a) :
    (cycles adj).ncard + (pathCount adj a b - 1) =
      (cycles (reverse adj a b)).ncard + pathCount adj b a := by
  have hne : a ≠ b := by
    rintro rfl
    exact hba hab
  have hRba : reverse adj a b b a := Or.inr ⟨rfl, rfl⟩
  have hRab : ¬ reverse adj a b a b := by
    rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact h ⟨rfl, rfl⟩
    · exact hne h
  have hA := Set.ncard_inter_add_ncard_sdiff_eq_ncard (cycles adj) {C | (a, b) ∈ C}
    (cycles_finite adj)
  have hB := Set.ncard_inter_add_ncard_sdiff_eq_ncard (cycles (reverse adj a b)) {C | (b, a) ∈ C}
    (cycles_finite _)
  rw [ncard_cycles_inter adj a b hab hba] at hA
  rw [ncard_cycles_inter (reverse adj a b) b a hRba hRab, pathCount_reverse adj a b hab hne,
    ← cycles_sdiff_eq adj a b hne hba] at hB
  omega

/-- The gain identity: reversing the arc `a -> b` of a tournament, the number of cycles plus the
number of paths of length at least two from `a` to `b` equals the new number of cycles plus the
number of paths from `b` to `a`. -/
private theorem gain_identity {n : ℕ} (adj : Fin n → Fin n → Prop) (hirr : ∀ i, ¬ adj i i)
    (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) (a b : Fin n) (hab : adj a b) :
    (cycles adj).ncard + (pathCount adj a b - 1) =
      (cycles (reverse adj a b)).ncard + pathCount adj b a := by
  have hne : a ≠ b := by
    rintro rfl
    exact hirr a hab
  exact gain_identity_of_not_adj adj a b hab ((htour a b hne).1 hab)

/-! ## Returns through a single vertex -/

private theorem split_count {ι α : Type} (S : Finset ι) (f : ι → Set α)
    (hf : ∀ i, (f i).Finite)
    (uniq : ∀ i j z, z ∈ f i → z ∈ f j → i = j) :
    (⋃ i ∈ S, f i).ncard = ∑ i ∈ S, (f i).ncard := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hd : Disjoint (f i) (⋃ j ∈ S, f j) := by
      apply Set.disjoint_left.mpr
      intro z hz hz'
      obtain ⟨j,hj,hj'⟩ := Set.mem_iUnion₂.mp hz'
      exact hi ((uniq i j z hz hj').symm ▸ hj)
    have hf' : (⋃ j ∈ S, f j).Finite := S.finite_toSet.biUnion fun j _ ↦ hf j
    rw [Finset.sum_insert hi, ← ih]
    have he : (⋃ j ∈ insert i S, f j) = f i ∪ (⋃ j ∈ S, f j) := by
      ext z
      simp
    rw [he]
    exact (Set.ncard_union_eq_iff (hf i) hf').mpr hd

private theorem lies_inside (G : Fin n → Fin n → Prop) (g : Fin n) (X : Finset (Fin n))
    (enter : ∀ a b, a ∉ X → b ∈ X → G a b → a = g)
    (x : Fin n) (hx : x ∈ X) (l : List (Fin n)) (hg : g ∉ l)
    (hc : l.IsChain G) (he : l.getLast? = some x) : ∀ z ∈ l, z ∈ X := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil =>
      simp at he
      subst a
      simpa using hx
    | cons b t =>
      have htail := ih (fun h ↦ hg (List.mem_cons_of_mem _ h)) hc.tail
        (by simpa using he)
      have ha : a ∈ X := by
        by_contra h
        have hab := (List.isChain_cons_cons.mp hc).1
        exact hg (List.mem_cons.mpr (Or.inl (enter a b h (htail b (by simp)) hab).symm))
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ha
      exact htail z hz

private theorem split_append {X : Finset (Fin n)} {s t u v : List (Fin n)}
    (hs : ∀ z ∈ s, z ∈ X) (ht : ∀ z ∈ t, z ∉ X)
    (hu : ∀ z ∈ u, z ∈ X) (hv : ∀ z ∈ v, z ∉ X)
    (h : s ++ t = u ++ v) : s = u ∧ t = v := by
  rcases List.append_eq_append_iff.mp h with ⟨w,rfl,rfl⟩ | ⟨w,rfl,rfl⟩
  · cases w with
    | nil => simp
    | cons x w => exact (ht x (by simp) (hu x (by simp))).elim
  · cases w with
    | nil => simp
    | cons x w => exact (hv x (by simp) (hs x (by simp))).elim

/-- Suppose g is the only possible tail of an arc into X from outside.
S consists of the vertices of X that g beats. Every member of F is a
simple return path outside X ending at g, whose head is beaten by S.
Some arc g → x then removes at least |F| cycles, counting the net change. -/
private theorem many_returns (G : Fin n → Fin n → Prop) (irr : ∀ i, ¬ G i i)
    (tour : ∀ i j, i ≠ j → (G i j ↔ ¬ G j i))
    (g : Fin n) (X S : Finset (Fin n)) (hg : g ∉ X)
    (enter : ∀ a b, a ∉ X → b ∈ X → G a b → a = g)
    (hS : ∀ x, x ∈ S ↔ x ∈ X ∧ G g x) (hne : S.Nonempty)
    (F : Finset (List (Fin n))) (hf : F.Nonempty)
    (ret : ∀ l ∈ F, l.Nodup ∧ l.IsChain G ∧ l.getLast? = some g ∧
      (∀ v ∈ l, v ∉ X) ∧ ∀ w ∈ S, ∀ v ∈ l.head?, G w v) :
    ∃ x ∈ S, (cycles (reverse G g x)).ncard + F.card ≤ (cycles G).ncard := by
  classical
  let Q (u v : Fin n) := {l ∈ pathSet G u v | ∀ z ∈ l, z ∈ X}
  have hq (u v : Fin n) : (Q u v).Finite :=
    (pathSet_finite G u v).subset fun _ h ↦ h.1
  have hrow : ∃ x ∈ S, ∑ u ∈ S, (Q u x).ncard ≤ ∑ v ∈ S, (Q x v).ncard := by
    by_contra! h
    have hb := Finset.sum_lt_sum_of_nonempty hne h
    rw [Finset.sum_comm] at hb
    exact (lt_irrefl _ hb)
  obtain ⟨x,hx,hrow⟩ := hrow
  obtain ⟨hxX,hgx⟩ := (hS x).mp hx
  have hforward : pathCount G g x ≤ ∑ u ∈ S, (Q u x).ncard := by
    have hu : ∀ i j z, z ∈ Q i x → z ∈ Q j x → i = j :=
      fun i j z hi hj ↦ Option.some.inj (hi.1.2.2.1.symm.trans hj.1.2.2.1)
    rw [← split_count S (fun i ↦ Q i x) (fun i ↦ hq i x) hu]
    refine Set.ncard_le_ncard_of_injOn List.tail ?_ ?_
      (S.finite_toSet.biUnion fun i _ ↦ hq i x)
    · rintro l ⟨hnd,hc,hg',he⟩
      obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hg'
      cases t with
      | nil =>
        simp at he
        exact (hg (he.symm ▸ hxX)).elim
      | cons u t =>
        have hl : (u::t).getLast? = some x := by simpa using he
        obtain ⟨hgu,ht⟩ := List.isChain_cons_cons.mp hc
        obtain ⟨hgn,hd⟩ := List.nodup_cons.mp hnd
        have hin := lies_inside G g X enter x hxX _ hgn ht hl
        exact Set.mem_iUnion₂.mpr ⟨u,(hS u).mpr ⟨hin u (by simp),hgu⟩,
          ⟨hd,ht,rfl,hl⟩,hin⟩
    · intro l hl m hm he
      obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hl.2.2.1
      obtain ⟨u,rfl⟩ := List.head?_eq_some_iff.mp hm.2.2.1
      exact congrArg (List.cons g) (show t = u from he)
  have hback : (∑ v ∈ S, (Q x v).ncard) * F.card ≤ pathCount G x g := by
    have hu : ∀ i j z, z ∈ Q x i → z ∈ Q x j → i = j :=
      fun i j z hi hj ↦ Option.some.inj (hi.1.2.2.2.symm.trans hj.1.2.2.2)
    rw [← split_count S (Q x) (hq x) hu,
        ← Set.ncard_coe_finset F, ← Set.ncard_prod]
    refine Set.ncard_le_ncard_of_injOn (fun p ↦ p.1 ++ p.2) ?_ ?_ (pathSet_finite G x g)
    · rintro ⟨l,r⟩ ⟨hl,hr⟩
      obtain ⟨w,hw,⟨nd,hc,he,hlast⟩,hin⟩ := Set.mem_iUnion₂.mp hl
      obtain ⟨rd,rc,re,rout,hr'⟩ := ret r hr
      have dl : l.Disjoint r := fun _ h1 h2 ↦ rout _ h2 (hin _ h1)
      refine ⟨nd.append rd dl, hc.append rc ?_, ?_, ?_⟩
      · intro a ha b hb
        have ha' : a = w := by simpa [hlast,eq_comm] using ha
        exact hr' a (ha'.symm ▸ hw) b hb
      · rw [List.head?_append_of_ne_nil _ (by rintro rfl; simp at he)]
        exact he
      · rw [List.getLast?_append_of_ne_nil _ (by rintro rfl; simp at re)]
        exact re
    · rintro ⟨l,r⟩ ⟨hl,hr⟩ ⟨u,v⟩ ⟨h₁,h₂⟩ he
      obtain ⟨_,_,hl'⟩ := Set.mem_iUnion₂.mp hl
      obtain ⟨_,_,hu'⟩ := Set.mem_iUnion₂.mp h₁
      obtain ⟨rfl,rfl⟩ := split_append hl'.2 (ret r hr).2.2.2.1 hu'.2
        (ret v h₂).2.2.2.1 he
      rfl
  have hmul := (Nat.mul_le_mul_right F.card (hforward.trans hrow)).trans hback
  have hgain := gain_identity G irr tour g x hgx
  have hpos := one_le_pathCount G irr g x hgx
  have hpos' := Finset.card_pos.mpr hf
  have aux : pathCount G g x + F.card ≤ pathCount G x g + 1 := by
    nlinarith [Nat.mul_le_mul (show 1 ≤ pathCount G g x from hpos)
      (show 1 ≤ F.card from hpos')]
  exact ⟨x,hx,by omega⟩

private theorem separator (G : Fin n → Fin n → Prop)
    (irr : ∀ i, ¬ G i i) (tour : ∀ i j, i ≠ j → (G i j ↔ ¬ G j i))
    (cut : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      4 ≤ {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ G p.1 p.2}.ncard)
    (g : Fin n) (X : Finset (Fin n)) (hne : X.Nonempty) (hg : g ∉ X)
    (hout : ∃ y, y ∉ X ∧ y ≠ g)
    (enter : ∀ a b, a ∉ X → b ∈ X → G a b → a = g) :
    ∃ x ∈ X, G g x ∧ (cycles (reverse G g x)).ncard + 4 ≤ (cycles G).ncard := by
  classical
  let S := X.filter (G g)
  have hs : S.Nonempty := by
    have hc := cut Xᶜ (by exact ⟨g, by simp [hg]⟩) (by
      obtain ⟨x,hx⟩ := hne
      intro he
      have hx' : x ∈ Xᶜ := he.symm ▸ Finset.mem_univ _
      exact Finset.mem_compl.mp hx' hx)
    obtain ⟨⟨a,b⟩,ha,hb,hab⟩ := Set.nonempty_of_ncard_ne_zero
      (ne_of_gt (lt_of_lt_of_le (by decide : 0 < 4) hc))
    have hbx : b ∈ X := by simpa using hb
    have hag : a = g := enter a b (Finset.mem_compl.mp ha) hbx hab
    subst a
    exact ⟨b,Finset.mem_filter.mpr ⟨hbx,hab⟩⟩
  let Y := Xᶜ.erase g
  have hy : Y.Nonempty := by
    obtain ⟨y,hy,hy'⟩ := hout
    exact ⟨y,Finset.mem_erase.mpr ⟨hy',Finset.mem_compl.mpr hy⟩⟩
  have hyp : Y ≠ Finset.univ := by
    intro he
    exact Finset.notMem_erase g Xᶜ (show g ∈ Y by rw [he]; simp)
  let E := {p : Fin n × Fin n | p.1 ∈ Y ∧ p.2 ∉ Y ∧ G p.1 p.2}
  let f := fun p : Fin n × Fin n ↦ [p.1,p.2]
  let F := E.toFinset.image f
  have h4 : 4 ≤ F.card := by
    have hf : Function.Injective f := by
      rintro ⟨a,b⟩ ⟨c,d⟩ he
      simpa [f] using he
    rw [show F = E.toFinset.image f by rfl, Finset.card_image_of_injective _ hf,
      ← Set.ncard_eq_toFinset_card' E]
    exact cut Y hy hyp
  have ret : ∀ l ∈ F, l.Nodup ∧ l.IsChain G ∧ l.getLast? = some g ∧
      (∀ v ∈ l, v ∉ X) ∧ ∀ w ∈ S, ∀ v ∈ l.head?, G w v := by
    intro l hl
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨ha,hb,he⟩ := Set.mem_toFinset.mp hab
    obtain ⟨hag,hac⟩ := Finset.mem_erase.mp ha
    have hax := Finset.mem_compl.mp hac
    have hbg : b = g := by
      by_contra h
      have hbx : b ∈ X := by
        by_contra h'
        exact hb (Finset.mem_erase.mpr ⟨h, Finset.mem_compl.mpr h'⟩)
      exact hag (enter a b hax hbx he)
    subst b
    change a ≠ g at hag
    change a ∉ X at hax
    change G a g at he
    refine ⟨by simp [f,hag], by simp [f,he], rfl, by simp [f,hax,hg], ?_⟩
    intro w hw v hv
    have hwx := (Finset.mem_filter.mp hw).1
    have hv' : a = v := by simpa [f] using hv
    subst v
    exact (tour w a (by rintro rfl; contradiction)).mpr
      (fun haw ↦ hag (enter a w hax hwx haw))
  obtain ⟨x,hx,hgain⟩ := many_returns G irr tour g X S hg enter
    (fun x ↦ Finset.mem_filter) hs F (Finset.card_pos.mp (by omega)) ret
  obtain ⟨hx',hgx⟩ := Finset.mem_filter.mp hx
  exact ⟨x,hx',hgx,by omega⟩

/-- After deleting any single vertex every proper nonempty cut has an
entering arc. In the original tournament each cut sends at least a quarter
of the cross pairs in each direction. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : Fin n → Fin n → Prop),
    (∀ i, ¬ G i i) → (∀ i j, i ≠ j → (G i j ↔ ¬ G j i)) →
    ¬ (∀ x y z, G x y → G y z → G x z) →
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      4 ≤ {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ G p.1 p.2}.ncard) →
    (∀ (g : Fin n) (X : Finset (Fin n)), X.Nonempty → g ∉ X →
      (∃ y, y ∉ X ∧ y ≠ g) → ∃ a b, a ∉ X ∧ a ≠ g ∧ b ∈ X ∧ G a b) →
    (∀ S : Finset (Fin n), S.card * (n - S.card) ≤
      4 * {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ G p.1 p.2}.ncard) →
    ∃ a b, G a b ∧ (cycles (reverse G a b)).ncard < (cycles G).ncard

/-- The same vertex-connectivity assumption, with a sparse directed cut. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : Fin n → Fin n → Prop),
    (∀ i, ¬ G i i) → (∀ i j, i ≠ j → (G i j ↔ ¬ G j i)) →
    ¬ (∀ x y z, G x y → G y z → G x z) →
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      4 ≤ {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ G p.1 p.2}.ncard) →
    (∀ (g : Fin n) (X : Finset (Fin n)), X.Nonempty → g ∉ X →
      (∃ y, y ∉ X ∧ y ≠ g) → ∃ a b, a ∉ X ∧ a ≠ g ∧ b ∈ X ∧ G a b) →
    (∃ S : Finset (Fin n), 4 * {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ G p.1 p.2}.ncard
      < S.card * (n - S.card)) →
    ∃ a b, G a b ∧ (cycles (reverse G a b)).ncard < (cycles G).ncard

theorem main : H1 → H2 → OMA.R_opg_adams_conjecture_R3.H2 := by
  intro dense sparse n G irr tour nt cut
  by_cases strong : ∀ (g : Fin n) (X : Finset (Fin n)), X.Nonempty → g ∉ X →
      (∃ y, y ∉ X ∧ y ≠ g) → ∃ a b, a ∉ X ∧ a ≠ g ∧ b ∈ X ∧ G a b
  · by_cases expand : ∀ S : Finset (Fin n), S.card * (n - S.card) ≤
        4 * {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ G p.1 p.2}.ncard
    · exact dense n G irr tour nt cut strong expand
    · push Not at expand
      exact sparse n G irr tour nt cut strong expand
  · obtain ⟨g,hg⟩ := not_forall.mp strong
    obtain ⟨X,hX⟩ := not_forall.mp hg
    obtain ⟨hne,hX⟩ := _root_.not_imp.mp hX
    obtain ⟨hgn,hX⟩ := _root_.not_imp.mp hX
    obtain ⟨hout,hX⟩ := _root_.not_imp.mp hX
    obtain ⟨x,_,hgx,hc⟩ := separator G irr tour cut g X hne hgn hout
      (fun a b ha hb hab ↦ by
        by_contra h
        exact hX ⟨a,b,ha,h,hb,hab⟩)
    exact ⟨g,x,hgx,by omega⟩

end OMA.R_opg_adams_conjecture_R3_H2_R2
