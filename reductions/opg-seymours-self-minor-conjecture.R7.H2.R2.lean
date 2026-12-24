import OMAReductions.R_opg_seymours_self_minor_conjecture_R7

-- Reduction opg-seymours-self-minor-conjecture.R7.H2.R2 of step opg-seymours-self-minor-conjecture.R7.H2
-- Credit: @EtadidnaCainam

/-!
# From a failure of the self-minor conjecture to a descending chain of twin deletions

This is a conditional reduction of the remaining R7 branch. It proves the
implication for all countably infinite graphs, even without the restriction
on Cartesian products. Both deletion principles below are left as hypotheses.

If G had no proper self-model, adjoining one universal vertex would preserve
this property. This follows by pivoting the apex into its own branch. Let F
be obtained from G by adjoining two such vertices a, b, and let K be obtained
from F by adjoining one more. In particular K cannot be a minor of F.

Build J on pairs (x, t). Its roots (x, none) induce F. The fiber at each
root induces K, with that root as apex. At stage n remove the vertex
(f i, some a) for each i < n, where f avoids a and b. These vertices are
at distance two from the center (a, none), have disjoint closed neighborhoods,
and each has a surviving adjacent twin (f i, some b).

Any model of an earlier stage in a later one must send each intact fiber
onto an intact fiber. Indeed, it cannot project K to the core, so it
projects to a single attached copy of K and has to fill that copy.
The two intact fibers at a and b then force every core branch to meet the
core. The projected self-model of F is a permutation, taking intact indices
to intact indices. Counting the damaged indices gives the reverse inequality.

The two cases concern the absence or presence of a ray in J. In both, the
comparison requested is a minor of a later induced graph, with branch sets
written in the ambient type. It is a restricted descending-chain condition,
weaker than asking for a good pair in every sequence of countable graphs.

Source of the countable question: https://www.openproblemgarden.org/op/seymours_self_minor_conjecture
The two credited R2 lemmas below handle a branch already containing its apex.
-/

open SimpleGraph OMA.S_opg_seymours_self_minor_conjecture
namespace SeymourApex

variable {X : Type*} {K : SimpleGraph X} {B : X → Set X}

/-- Reindexing by an involution preserves a properness witness, provided
    the original model lifts edges. If an extra edge is lost by the swap,
    lifting that very source edge produces another extra edge. -/
theorem proper_reindex (h : IsSelfMinorModel K B) (p : IsProperModel K B)
    (s : X → X) (hs : Function.Involutive s) :
    IsProperModel K (fun v => B (s v)) := by
  rcases p with ⟨w, hw⟩ | ⟨v, hv⟩ | ⟨u, v, x, y, huv, hn, hx, hy, hxy⟩
  · exact Or.inl ⟨w, fun j => hw (s j)⟩
  · right; left
    exact ⟨s v, by dsimp only; rw [hs v]; exact hv⟩
  · right; right
    by_cases e : K.Adj (s u) (s v)
    · obtain ⟨a, ha, b, hb, hab⟩ := h.2.2 _ _ e
      exact ⟨u, v, a, b, huv, hn, ha, hb, hab⟩
    · exact ⟨s u, s v, x, y, fun eq => huv (hs.injective eq), e,
         by dsimp only; rw [hs u]; exact hx, by dsimp only; rw [hs v]; exact hy, hxy⟩

/-- Pivot the universal vertex into its own branch. -/
theorem pivot {a t : X} (univ : ∀ v, a ≠ v → K.Adj a v)
    (h : IsSelfMinorModel K B) (p : IsProperModel K B) (ht : a ∈ B t) :
    ∃ C, IsSelfMinorModel K C ∧ IsProperModel K C ∧ a ∈ C a := by
  classical
  let s := Equiv.swap a t
  have sa : s a = t := Equiv.swap_apply_left _ _
  have st : s t = a := Equiv.swap_apply_right _ _
  have fixed (x : X) (hx : x ≠ a) (htx : x ≠ t) : s x = x :=
    Equiv.swap_apply_of_ne_of_ne hx htx
  have star (v : X) (hv : a ≠ v) :
      ∃ x ∈ B (s a), ∃ y ∈ B (s v), K.Adj x y := by
    have ha : a ∈ B (s a) := sa.symm ▸ ht
    obtain ⟨⟨y, hy⟩⟩ := (h.1 (s v)).nonempty
    refine ⟨a, ha, y, hy, univ _ ?_⟩
    intro eq
    subst y
    exact Set.disjoint_left.mp (h.2.1 (s.injective.ne hv)) ha hy
  refine ⟨fun v => B (s v), ⟨fun v => h.1 _, fun _ _ ne => h.2.1 (s.injective.ne ne), ?_⟩,
    proper_reindex h p s (Equiv.swap_apply_self _ _), by dsimp only; rw [sa]; exact ht⟩
  intro u v e
  by_cases hu : u = a
  · subst u; exact star v e.ne
  by_cases hv : v = a
  · subst v
    obtain ⟨x, hx, y, hy, hxy⟩ := star u e.ne.symm
    exact ⟨y, hy, x, hx, hxy.symm⟩
  apply h.2.2
  by_cases tu : u = t
  · subst u
    rw [st]
    exact univ _ (st ▸ s.injective.ne e.ne)
  by_cases tv : v = t
  · subst v
    rw [st]
    exact (univ _ (st ▸ s.injective.ne e.ne.symm)).symm
  rw [fixed u hu tu, fixed v hv tv]
  exact e

/-- If the apex is omitted, replacing its branch by the singleton apex
    leaves the previous nonempty branch unused. -/
theorem restore {a : X} (univ : ∀ v, a ≠ v → K.Adj a v)
    (h : IsSelfMinorModel K B) (ho : ∀ u, a ∉ B u) :
    ∃ C, IsSelfMinorModel K C ∧ IsProperModel K C ∧ a ∈ C a := by
  classical
  let C (v : X) : Set X := if v = a then {a} else B v
  have ca : C a = {a} := if_pos rfl
  have cn {v : X} (hv : v ≠ a) : C v = B v := if_neg hv
  have hc (v : X) : (K.induce (C v)).Connected := by
    by_cases hv : v = a
    · rw [hv, ca]
      exact ⟨.of_subsingleton⟩
    · rw [cn hv]; exact h.1 v
  have hd : Pairwise (fun u v => Disjoint (C u) (C v)) := by
    intro u v ne
    by_cases hu : u = a
    · subst u; rw [ca, cn ne.symm]; exact Set.disjoint_singleton_left.mpr (ho _)
    by_cases hv : v = a
    · subst v; rw [cn hu, ca]; exact Set.disjoint_singleton_right.mpr (ho _)
    rw [cn hu, cn hv]
    exact h.2.1 ne
  have ha : a ∈ C a := by rw [ca]; exact rfl
  have star (v : X) (hv : a ≠ v) :
      ∃ x ∈ C a, ∃ y ∈ C v, K.Adj x y := by
    obtain ⟨⟨y, hy⟩⟩ := (hc v).nonempty
    refine ⟨a, ha, y, hy, univ _ ?_⟩
    intro eq; subst y; exact Set.disjoint_left.mp (hd hv) ha hy
  refine ⟨C, ⟨hc, hd, ?_⟩, ?_, ha⟩
  · intro u v e
    by_cases hu : u = a
    · subst u; exact star v e.ne
    by_cases hv : v = a
    · subst v
      obtain ⟨x, hx, y, hy, hxy⟩ := star u e.ne.symm
      exact ⟨y, hy, x, hx, hxy.symm⟩
    rw [cn hu, cn hv]
    exact h.2.2 u v e
  · obtain ⟨⟨w, hw⟩⟩ := (h.1 a).nonempty
    left
    refine ⟨w, fun v => ?_⟩
    by_cases hv : v = a
    · rw [hv, ca]
      intro eq
      exact ho a ((show w = a from eq) ▸ hw)
    rw [cn hv]
    exact Set.disjoint_left.mp (h.2.1 (Ne.symm hv)) hw

-- The next two lemmas are from @rautej1, reduction R2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d443aaf1d782102ec9980dcecaa183910fd394c0/reductions/opg-seymours-self-minor-conjecture.R2.lean#L82-L99 (via LTS Wiki)
private theorem dropConnected {V : Type} [Nonempty V] {G : SimpleGraph V}
    {K : SimpleGraph (Option V)} (hss : ∀ x y, K.Adj (some x) (some y) ↔ G.Adj x y)
    {S : Set (Option V)} (hn : none ∉ S) (hc : (K.induce S).Connected) :
    (G.induce (Option.some ⁻¹' S)).Connected := by
  classical
  let unwrap (v : S) := v.val.getD (Classical.arbitrary V)
  have hv (v : S) : some (unwrap v) = v.val := by
    rcases v with ⟨_|x,hx⟩
    · exact (hn hx).elim
    · rfl
  let φ : (K.induce S) →g (G.induce (Option.some ⁻¹' S)) :=
    ⟨fun v => ⟨unwrap v, by change some (unwrap v) ∈ S; rw [hv]; exact v.property⟩,
     fun {v w} h => by
       change G.Adj (unwrap v) (unwrap w)
       apply (hss _ _).mp
       rw [hv,hv]
       exact h⟩
  exact hc.map φ (by rintro ⟨x,hx⟩; exact ⟨⟨some x,hx⟩,rfl⟩)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d443aaf1d782102ec9980dcecaa183910fd394c0/reductions/opg-seymours-self-minor-conjecture.R2.lean#L136-L189 (via LTS Wiki)
private theorem dropModel {V : Type} [Nonempty V] (G : SimpleGraph V)
    {K : SimpleGraph (Option V)} (hns : ∀ v, K.Adj none (some v))
    (hss : ∀ x y, K.Adj (some x) (some y) ↔ G.Adj x y)
    {B : Option V → Set (Option V)} (hB : IsSelfMinorModel K B)
    (proper : IsProperModel K B) (apex : none ∈ B none) :
    ∃ D : V → Set V, IsSelfMinorModel G D ∧ IsProperModel G D := by
  classical
  let D (v : V) := Option.some ⁻¹' B (some v)
  have non {v : V} : none ∉ B (some v) :=
    Set.disjoint_left.mp (hB.2.1 (by simp : (none : Option V) ≠ some v)) apex
  have unused {v : V} (hv : some v ∈ B none) : IsProperModel G D := by
    left
    exact ⟨v,fun j => Set.disjoint_left.mp (hB.2.1 (by simp : (none : Option V) ≠ some j)) hv⟩
  refine ⟨D, ⟨fun v => dropConnected hss non (hB.1 (some v)), ?_, ?_⟩, ?_⟩
  · intro u v h
    exact (hB.2.1 (show some u ≠ some v by simpa using h)).preimage _
  · intro u v h
    obtain ⟨_|x,hx,_|y,hy,hxy⟩ := hB.2.2 (some u) (some v) ((hss _ _).mpr h)
    · exact (non hx).elim
    · exact (non hx).elim
    · exact (non hy).elim
    · exact ⟨x,hx,y,hy,(hss _ _).mp hxy⟩
  · rcases proper with ⟨_|w,hw⟩ | ⟨_|v,x,hx,y,hy,hxy⟩ | ⟨u,v,x,y,huv,hna,hx,hy,hxy⟩
    · exact (hw none apex).elim
    · exact Or.inl ⟨w,fun v => hw (some v)⟩
    · cases x with
      | some x => exact unused hx
      | none =>
        cases y with
        | some y => exact unused hy
        | none => exact (hxy rfl).elim
    · cases x with
      | none => exact (non hx).elim
      | some x =>
        cases y with
        | none => exact (non hy).elim
        | some y => exact Or.inr (Or.inl ⟨v,x,hx,y,hy,fun h => hxy (congrArg some h)⟩)
    · cases u with
      | none =>
        cases v with
        | none => exact (huv rfl).elim
        | some v => exact (hna (hns v)).elim
      | some u =>
        cases v with
        | none => exact (hna (hns u).symm).elim
        | some v =>
          cases x with
          | none => exact (non hx).elim
          | some x =>
            cases y with
            | none => exact (non hy).elim
            | some y =>
              exact Or.inr (Or.inr ⟨u,v,x,y,fun h => huv (congrArg some h),
                fun h => hna ((hss _ _).mpr h), hx,hy,(hss _ _).mp hxy⟩)

/-- Adjoining one universal vertex preserves the absence of a proper self-model.
    This direction, iterated three times, supplies both the core and its markers. -/
theorem adjoining {V : Type} [Nonempty V] (G : SimpleGraph V)
    (rigid : ¬ ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B) :
    ∃ K : SimpleGraph (Option V), (∀ v, K.Adj none (some v)) ∧
      (∀ x y, K.Adj (some x) (some y) ↔ G.Adj x y) ∧
      ¬ ∃ B, IsSelfMinorModel K B ∧ IsProperModel K B := by
  let K : SimpleGraph (Option V) :=
    { Adj := fun u v => match u,v with
        | none, none => False
        | some x, some y => G.Adj x y
        | _,_ => True
      symm := ⟨by rintro (_|x) (_|y) h <;> first | exact h | exact h.symm⟩
      loopless := ⟨by rintro (_|x) <;> first | exact id | exact G.loopless.irrefl _⟩ }
  have hns : ∀ v, K.Adj none (some v) := fun _ => True.intro
  have hss : ∀ x y, K.Adj (some x) (some y) ↔ G.Adj x y := fun _ _ => Iff.rfl
  refine ⟨K, hns, hss, ?_⟩
  rintro ⟨B, hB, hP⟩
  have univ : ∀ v, none ≠ v → K.Adj none v := by
    rintro (_|v) hv
    · exact (hv rfl).elim
    · exact hns v
  obtain ⟨C, hC, pC, ha⟩ : ∃ C, IsSelfMinorModel K C ∧
      IsProperModel K C ∧ none ∈ C none := by
    by_cases h : ∃ t, none ∈ B t
    · obtain ⟨t, ht⟩ := h
      exact pivot univ hB hP ht
    · exact restore univ hB (fun u hu => h ⟨u, hu⟩)
  exact rigid (dropModel G hns hss hC pC ha)

end SeymourApex

namespace SeymourBlocks

section Projection
variable {U W Z : Type} {P : SimpleGraph U} {L : SimpleGraph W} {Q : SimpleGraph Z}

/-- A map that can also collapse edges preserves connected vertex sets. -/
lemma image_connected (p : W → Z)
    (hp : ∀ x y, L.Adj x y → p x = p y ∨ Q.Adj (p x) (p y))
    {s : Set W} (h : (L.induce s).Connected) :
    (Q.induce (p '' s)).Connected := by
  let f (x : s) : p '' s := ⟨p x.val, x.val, x.property, rfl⟩
  have walk {x y : s} (q : Relation.ReflTransGen (L.induce s).Adj x y) :
      (Q.induce (p '' s)).Reachable (f x) (f y) := by
    induction q with
    | refl => exact .rfl
    | @tail u v _ e ih =>
      apply ih.trans
      rcases hp u.val v.val e with he | he
      · have eq : f u = f v := Subtype.ext he
        rw [eq]
      · exact SimpleGraph.Adj.reachable (show (Q.induce (p '' s)).Adj (f u) (f v) from he)
  let _ : Nonempty (p '' s) := ⟨f (Classical.choice h.nonempty)⟩
  refine ⟨?_⟩
  rintro ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩
  exact walk (((L.induce s).reachable_iff_reflTransGen _ _).mp
    (h.preconnected ⟨x, hx⟩ ⟨y, hy⟩))

/-- Projecting a model works when each projected vertex has a common
    canonical lift in its original branch. -/
lemma project_model (p : W → Z) (e : Z → W)
    (hp : ∀ x y, L.Adj x y → p x = p y ∨ Q.Adj (p x) (p y))
    (B : U → Set W) (hc : ∀ u, (L.induce (B u)).Connected)
    (hd : Pairwise fun u v => Disjoint (B u) (B v))
    (he : ∀ u v, P.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, L.Adj x y)
    (lift : ∀ u, ∀ x ∈ B u, e (p x) ∈ B u) :
    (∀ u, (Q.induce (p '' B u)).Connected) ∧
    (Pairwise fun u v => Disjoint (p '' B u) (p '' B v)) ∧
    ∀ u v, P.Adj u v → ∃ x ∈ p '' B u, ∃ y ∈ p '' B v, Q.Adj x y := by
  have dj : Pairwise fun u v => Disjoint (p '' B u) (p '' B v) := by
    intro u v ne
    apply Set.disjoint_left.mpr
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    exact Set.disjoint_left.mp (hd ne) (lift u x hx)
      (by rw [← hxy]; exact lift v y hy)
  refine ⟨fun u => image_connected p hp (hc u), dj, ?_⟩
  intro u v huv
  obtain ⟨x, hx, y, hy, hxy⟩ := he u v huv
  rcases hp x y hxy with eq | adj
  · exact (Set.disjoint_left.mp (dj huv.ne) ⟨x, hx, eq⟩ ⟨y, hy, rfl⟩).elim
  · exact ⟨p x, ⟨x, hx, rfl⟩, p y, ⟨y, hy, rfl⟩, adj⟩

/-- A connected branch avoiding a separator cannot cross from the
    inside to the outside. -/
lemma closed_in_branch {s : Set W} (hc : (L.induce s).Connected)
    (Inside : W → Prop)
    (step : ∀ x ∈ s, ∀ y ∈ s, L.Adj x y → Inside x → Inside y)
    {x y : W} (hx : x ∈ s) (hy : y ∈ s) (hin : Inside x) : Inside y := by
  have reach {a b : s} (h : Relation.ReflTransGen (L.induce s).Adj a b) :
      Inside a.val → Inside b.val := by
    induction h with
    | refl => exact id
    | @tail u v _ e ih => exact fun h0 => step u u.property v v.property e (ih h0)
  exact reach (((L.induce s).reachable_iff_reflTransGen _ _).mp
    (hc.preconnected ⟨x, hx⟩ ⟨y, hy⟩)) hin

end Projection

section Blocks

variable {A : Type} {F : SimpleGraph A} {K : SimpleGraph (Option A)}
  {J : SimpleGraph (A × Option A)}
  (shape : ∀ u v, J.Adj u v ↔
    (u.1 = v.1 ∧ K.Adj u.2 v.2) ∨ (u.2 = none ∧ v.2 = none ∧ F.Adj u.1 v.1))
include shape

/-- A branch that meets a fiber and misses its root stays inside the fiber. -/
lemma trapped {s : Set (A × Option A)} (hc : (J.induce s).Connected)
    {i : A} (avoid : (i, none) ∉ s) (hit : ∃ x ∈ s, x.1 = i) :
    ∀ y ∈ s, y.1 = i := by
  obtain ⟨x, hx, hi⟩ := hit
  have step : ∀ u ∈ s, ∀ v ∈ s, J.Adj u v → u.1 = i → v.1 = i := by
    intro u hu v _ e hui
    rcases (shape u v).mp e with ⟨eq, _⟩ | ⟨hn, _⟩
    · exact eq.symm.trans hui
    · exact (avoid (show (i, none) ∈ s from (Prod.ext hui hn : u = (i, none)) ▸ hu)).elim
  intro y hy
  exact closed_in_branch hc (fun z => z.1 = i) step hx hy hi

/-- A branch meeting the core contains the root of each fiber it meets. -/
lemma has_root {s : Set (A × Option A)} (hc : (J.induce s).Connected)
    (core : ∃ a, (a, none) ∈ s) (x : A × Option A) (hx : x ∈ s) : (x.1, none) ∈ s := by
  obtain ⟨a, ha⟩ := core
  by_contra hn
  have e : a = x.1 := trapped shape hc hn ⟨x, hx, rfl⟩ (a, none) ha
  exact hn (e ▸ ha)

/-- A branch inside one fiber and avoiding its root can only make contact
    with branches that also meet that fiber. -/
lemma neighbor_hits {s t : Set (A × Option A)} (hc : (J.induce s).Connected)
    {i : A} (avoid : (i, none) ∉ s) (hit : ∃ x ∈ s, x.1 = i)
    (e : ∃ x ∈ s, ∃ y ∈ t, J.Adj x y) : ∃ y ∈ t, y.1 = i := by
  obtain ⟨x, hx, y, hy, hxy⟩ := e
  have eq := trapped shape hc avoid hit x hx
  rcases (shape x y).mp hxy with ⟨hv, _⟩ | ⟨hn, _⟩
  · exact ⟨y, hy, hv.symm.trans eq⟩
  · have ex : x = (i, none) := Prod.ext eq hn
    exact (avoid (ex ▸ hx)).elim

/-- A model with two universal vertices either meets the core in every
    branch, or all its branches meet a common fiber. -/
lemma all_touch {U : Type} (P : SimpleGraph U) (a b : U) (ab : a ≠ b)
    (ha : ∀ x, a ≠ x → P.Adj a x) (hb : ∀ x, b ≠ x → P.Adj b x)
    (B : U → Set (A × Option A)) (hc : ∀ u, (J.induce (B u)).Connected)
    (hd : Pairwise fun u v => Disjoint (B u) (B v))
    (he : ∀ u v, P.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, J.Adj x y) :
    (∀ u, ∃ i, (i, none) ∈ B u) ∨ (∃ i, ∀ u, ∃ x ∈ B u, x.1 = i) := by
  by_cases h : ∀ u, ∃ i, (i, none) ∈ B u
  · exact .inl h
  obtain ⟨u, hu⟩ := not_forall.mp h
  obtain ⟨⟨x, hx⟩⟩ := (hc u).nonempty
  have hu0 : (x.1, none) ∉ B u := fun h0 => hu ⟨_, h0⟩
  have hu1 : ∃ y ∈ B u, y.1 = x.1 := ⟨x, hx, rfl⟩
  have star (z : U) (hz : ∀ v, z ≠ v → P.Adj z v) (h0 : (x.1, none) ∉ B z) :
      ∀ v, ∃ y ∈ B v, y.1 = x.1 := by
    have hz1 : ∃ y ∈ B z, y.1 = x.1 := by
      by_cases eq : z = u
      · subst z; exact hu1
      exact neighbor_hits shape (hc u) hu0 hu1 (he u z (hz u eq).symm)
    intro v
    by_cases eq : z = v
    · subst v; exact hz1
    exact neighbor_hits shape (hc z) h0 hz1 (he z v (hz v eq))
  right
  refine ⟨x.1, ?_⟩
  by_cases e : (x.1, none) ∈ B a
  · exact star b hb (Set.disjoint_left.mp (hd ab) e)
  exact star a ha e

/-- Project a model meeting the core to the original graph. -/
lemma on_core {U : Type} (P : SimpleGraph U) (B : U → Set (A × Option A))
    (hc : ∀ u, (J.induce (B u)).Connected)
    (hd : Pairwise fun u v => Disjoint (B u) (B v))
    (he : ∀ u v, P.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, J.Adj x y)
    (core : ∀ u, ∃ i, (i, none) ∈ B u) :
    (∀ u, (F.induce (Prod.fst '' B u)).Connected) ∧
    (Pairwise fun u v => Disjoint (Prod.fst '' B u) (Prod.fst '' B v)) ∧
    ∀ u v, P.Adj u v → ∃ x ∈ Prod.fst '' B u, ∃ y ∈ Prod.fst '' B v, F.Adj x y := by
  have hp : ∀ x y, J.Adj x y → x.1 = y.1 ∨ F.Adj x.1 y.1 := by
    intro x y h
    exact ((shape x y).mp h).imp And.left (fun e => e.2.2)
  exact project_model Prod.fst (fun i => (i, none)) hp B hc hd he
    (fun u => has_root shape (hc u) (core u))

/-- Collapse everything outside a fiber to its root. This is a retraction
    allowing contracted edges. It gives a model entirely inside that fiber. -/
lemma in_fiber (B : Option A → Set (A × Option A))
    (hc : ∀ u, (J.induce (B u)).Connected)
    (hd : Pairwise fun u v => Disjoint (B u) (B v))
    (he : ∀ u v, K.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, J.Adj x y)
    (i : A) (hit : ∀ u, ∃ x ∈ B u, x.1 = i) :
    ∃ D, IsSelfMinorModel K D ∧ ∀ u, ∀ z ∈ D u, (i, z) ∈ B u := by
  classical
  let p (x : A × Option A) := if x.1 = i then x.2 else none
  have hp : ∀ x y, J.Adj x y → p x = p y ∨ K.Adj (p x) (p y) := by
    intro x y h
    rcases (shape x y).mp h with ⟨eq, edge⟩ | ⟨hx, hy, _⟩
    · by_cases e : y.1 = i
      · right; simpa only [p, eq, if_pos e] using edge
      · left; simp only [p, eq, if_neg e]
    · left; simp [p, hx, hy]
  have lift : ∀ u, ∀ x ∈ B u, (i, p x) ∈ B u := by
    intro u x hx
    by_cases e : x.1 = i
    · have ex : (i, p x) = x := Prod.ext e.symm (if_pos e)
      rw [ex]; exact hx
    · have ep : p x = none := if_neg e
      rw [ep]
      by_contra hn
      exact e (trapped shape (hc u) hn (hit u) x hx)
  refine ⟨fun u => p '' B u, project_model p (fun z => (i, z)) hp B hc hd he lift, ?_⟩
  rintro u _ ⟨x, hx, rfl⟩
  exact lift u x hx

end Blocks

/-- A cone cannot occur in its own base as a minor if the base has
    no proper self-model. The apex branch would be an unused set. -/
lemma cone_not_below {A : Type} {F : SimpleGraph A} {K : SimpleGraph (Option A)}
    (hss : ∀ u v, K.Adj (some u) (some v) ↔ F.Adj u v)
    (rigid : ¬∃ B, IsSelfMinorModel F B ∧ IsProperModel F B)
    (B : Option A → Set A)
    (hc : ∀ u, (F.induce (B u)).Connected)
    (hd : Pairwise fun u v => Disjoint (B u) (B v))
    (he : ∀ u v, K.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, F.Adj x y) : False := by
  obtain ⟨⟨x, hx⟩⟩ := (hc none).nonempty
  refine rigid ⟨fun v => B (some v), ⟨fun _ => hc _, ?_, ?_⟩, Or.inl ⟨x, ?_⟩⟩
  · exact fun _ _ ne => hd (Option.some_injective A |>.ne ne)
  · exact fun u v huv => he _ _ ((hss u v).mpr huv)
  · exact fun v => Set.disjoint_left.mp (hd (by simp : (none : Option A) ≠ some v)) hx

section Blocks

variable {A : Type} {F : SimpleGraph A} {K : SimpleGraph (Option A)}
  {J : SimpleGraph (A × Option A)}
  (shape : ∀ u v, J.Adj u v ↔
    (u.1 = v.1 ∧ K.Adj u.2 v.2) ∨ (u.2 = none ∧ v.2 = none ∧ F.Adj u.1 v.1))
include shape

/-- Each intact attached cone has to occupy an entire target fiber.
    Its attaching vertex meets that fiber's root because it also has to
    maintain an edge to a branch outside the cone. -/
lemma full_copy
    (hns : ∀ v, K.Adj none (some v))
    (hss : ∀ u v, K.Adj (some u) (some v) ↔ F.Adj u v)
    (a : A) (ha : ∀ v, a ≠ v → F.Adj a v)
    (rf : ¬∃ B, IsSelfMinorModel F B ∧ IsProperModel F B)
    (rk : ¬∃ B, IsSelfMinorModel K B ∧ IsProperModel K B)
    (B : Option A → Set (A × Option A))
    (hc : ∀ u, (J.induce (B u)).Connected)
    (hd : Pairwise fun u v => Disjoint (B u) (B v))
    (he : ∀ u v, K.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, J.Adj x y)
    (out : ∃ x ∈ B none, ∃ y, (∀ v, y ∉ B v) ∧ J.Adj x y) :
    ∃ i, (i, none) ∈ B none ∧ ∀ z, ∃ v, (i, z) ∈ B v := by
  have hn : ∀ v, none ≠ v → K.Adj none v := by
    rintro (_|v) ne
    · exact (ne rfl).elim
    · exact hns _
  have hn' : ∀ v, some a ≠ v → K.Adj (some a) v := by
    rintro (_|v) ne
    · exact (hns a).symm
    · exact (hss a v).mpr (ha _ (fun e => ne (congrArg some e)))
  rcases all_touch shape K none (some a) (by simp) hn hn' B hc hd he with core | ⟨i, hi⟩
  · obtain ⟨cc, dd, ee⟩ := on_core shape K B hc hd he core
    exact (cone_not_below hss rf _ cc dd ee).elim
  obtain ⟨D, model, lift⟩ := in_fiber shape B hc hd he i hi
  have cover (z : Option A) : ∃ v, (i, z) ∈ B v := by
    by_contra absent
    exact rk ⟨D, model, Or.inl ⟨z, fun v hz => absent ⟨v, lift v z hz⟩⟩⟩
  refine ⟨i, ?_, cover⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := out
  by_contra avoid
  have eq := trapped shape (hc none) avoid (hi none) x hx
  rcases (shape x y).mp hxy with ⟨e, _⟩ | ⟨e, _⟩
  · obtain ⟨v, hv⟩ := cover y.2
    have ey : y = (i, y.2) := Prod.ext (e.symm.trans eq) rfl
    exact hy v (by rw [ey]; exact hv)
  · exact avoid ((show x = (i, none) from Prod.ext eq e) ▸ hx)

/-- Two distinct anchored universal vertices prevent every other
    branch from hiding inside a hanging copy. -/
lemma anchors_force_core
    (a b : A) (ab : a ≠ b) (ha : ∀ x, a ≠ x → F.Adj a x)
    (hb : ∀ x, b ≠ x → F.Adj b x)
    (B : A → Set (A × Option A)) (hc : ∀ u, (J.induce (B u)).Connected)
    (hd : Pairwise fun u v => Disjoint (B u) (B v))
    (he : ∀ u v, F.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, J.Adj x y)
    (ca : ∃ i, (i, none) ∈ B a) (cb : ∃ i, (i, none) ∈ B b) :
    ∀ u, ∃ i, (i, none) ∈ B u := by
  intro u
  by_contra hu
  obtain ⟨⟨x, hx⟩⟩ := (hc u).nonempty
  have avoid : (x.1, none) ∉ B u := fun h => hu ⟨_, h⟩
  have force (v : A) (hv : ∀ z, v ≠ z → F.Adj v z) (cv : ∃ i, (i, none) ∈ B v) :
      (x.1, none) ∈ B v := by
    have ne : v ≠ u := by intro e; subst v; exact hu cv
    obtain ⟨y, hy, ey⟩ := neighbor_hits shape (hc u) avoid ⟨x, hx, rfl⟩
      (he u v (hv u ne).symm)
    rw [← ey]
    exact has_root shape (hc v) cv y hy
  exact Set.disjoint_left.mp (hd ab) (force a ha ca) (force b hb cb)

end Blocks

/-- A self-model without any properness witness cannot carry all
    undamaged vertices to undamaged vertices after more damage. -/
lemma count_holes {A : Type} {F : SimpleGraph A}
    (rf : ¬ ∃ B, IsSelfMinorModel F B ∧ IsProperModel F B)
    (B : A → Set A) (model : IsSelfMinorModel F B)
    (f : ℕ ↪ A) (m n : ℕ)
    (marks : ∀ x, (∀ k < m, x ≠ f k) → ∃ y ∈ B x, ∀ k < n, y ≠ f k) :
    n ≤ m := by
  have owner (k : Fin n) : ∃ i : Fin m, f k ∈ B (f i) := by
    obtain ⟨x, hx⟩ : ∃ x, f k ∈ B x := by
      by_contra miss
      exact rf ⟨B, model, Or.inl ⟨f k, fun v hv => miss ⟨v, hv⟩⟩⟩
    by_cases clean : ∀ i < m, x ≠ f i
    · obtain ⟨y, hy, fresh⟩ := marks x clean
      exact (rf ⟨B, model, Or.inr (.inl ⟨x, y, hy, f k, hx, fresh k k.isLt⟩)⟩).elim
    push Not at clean
    obtain ⟨i, hi, ei⟩ := clean
    exact ⟨⟨i, hi⟩, by rw [ei] at hx; exact hx⟩
  choose g hg using owner
  have inj : Function.Injective g := by
    intro k l eq
    by_contra ne
    have ne' : f k ≠ f l := f.injective.ne (fun e => ne (Fin.ext e))
    have hl : f l ∈ B (f (g k)) := by rw [eq]; exact hg l
    exact rf ⟨B, model, Or.inr (.inl ⟨f (g k), f k, hg k, f l, hl, ne'⟩)⟩
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g inj

section Blocks

variable {A : Type} {F : SimpleGraph A} {K : SimpleGraph (Option A)}
  {J : SimpleGraph (A × Option A)}
  (shape : ∀ u v, J.Adj u v ↔
    (u.1 = v.1 ∧ K.Adj u.2 v.2) ∨ (u.2 = none ∧ v.2 = none ∧ F.Adj u.1 v.1))
include shape

lemma compare_levels
    (hns : ∀ v, K.Adj none (some v))
    (hss : ∀ u v, K.Adj (some u) (some v) ↔ F.Adj u v)
    (a b : A) (ab : a ≠ b) (ha : ∀ x, a ≠ x → F.Adj a x) (hb : ∀ x, b ≠ x → F.Adj b x)
    (rf : ¬∃ B, IsSelfMinorModel F B ∧ IsProperModel F B)
    (rk : ¬∃ B, IsSelfMinorModel K B ∧ IsProperModel K B)
    (f : ℕ ↪ A) (fa : ∀ k, a ≠ f k) (fb : ∀ k, b ≠ f k)
    (S : ℕ → Set (A × Option A)) (keep : ∀ n x, x ∈ S n ↔ ∀ k < n, x ≠ (f k, some a))
    (m n : ℕ) (M : A × Option A → Set (A × Option A))
    (mc : ∀ u ∈ S m, (J.induce (M u)).Connected ∧ M u ⊆ S n)
    (md : ∀ u ∈ S m, ∀ v ∈ S m, u ≠ v → Disjoint (M u) (M v))
    (me : ∀ u ∈ S m, ∀ v ∈ S m, J.Adj u v →
      ∃ x ∈ M u, ∃ y ∈ M v, J.Adj x y) : n ≤ m := by
  have roots (x : A) : (x, none) ∈ S m := (keep _ _).mpr (by simp)
  let B (x : A) := M (x, none)
  have hc (x : A) : (J.induce (B x)).Connected := (mc _ (roots x)).1
  have hd : Pairwise fun u v => Disjoint (B u) (B v) :=
    fun u v ne => md _ (roots u) _ (roots v) (fun e => ne (congrArg Prod.fst e))
  have he : ∀ u v, F.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, J.Adj x y :=
    fun u v e => me _ (roots u) _ (roots v) ((shape _ _).mpr (Or.inr ⟨rfl, rfl, e⟩))
  have marks (x : A) (clean : ∀ k < m, x ≠ f k) :
      ∃ y, (y, none) ∈ B x ∧ ∀ k < n, y ≠ f k := by
    have present (z : Option A) : (x, z) ∈ S m :=
      (keep _ _).mpr (fun k hk eq => clean k hk (congrArg Prod.fst eq))
    obtain ⟨v, hv⟩ : ∃ v, F.Adj x v := by
      by_cases eq : x = a
      · subst x; exact ⟨b, ha b ab⟩
      exact ⟨a, (ha x (Ne.symm eq)).symm⟩
    obtain ⟨u, hu, w, hw, huw⟩ := he x v hv
    have away (z : Option A) : w ∉ M (x, z) := by
      have ne : (v, none) ≠ (x, z) := fun eq => hv.ne.symm (congrArg Prod.fst eq)
      exact Set.disjoint_left.mp (md _ (roots v) _ (present z) ne) hw
    obtain ⟨y, hy, cover⟩ := full_copy shape hns hss a ha rf rk (fun t => M (x, t))
      (fun t => (mc _ (present t)).1)
      (fun s t ne => md _ (present s) _ (present t) (fun eq => ne (congrArg Prod.snd eq)))
      (fun s t e => me _ (present s) _ (present t) ((shape _ _).mpr (Or.inl ⟨rfl, e⟩)))
      ⟨u, hu, w, away, huw⟩
    refine ⟨y, hy, ?_⟩
    intro k hk eq
    obtain ⟨z, hz⟩ := cover (some a)
    have mem := (mc _ (present z)).2 hz
    exact (keep _ _).mp mem k hk (Prod.ext eq rfl)
  have core : ∀ x, ∃ i, (i, none) ∈ B x :=
    anchors_force_core shape a b ab ha hb B hc hd he
      (let ⟨i, hi, _⟩ := marks a (fun k _ => fa k); ⟨i, hi⟩)
      (let ⟨i, hi, _⟩ := marks b (fun k _ => fb k); ⟨i, hi⟩)
  apply count_holes rf (fun u => Prod.fst '' B u) (on_core shape F B hc hd he core) f m n
  intro x clean
  obtain ⟨y, hy, fresh⟩ := marks x clean
  exact ⟨y, ⟨(y, none), hy, rfl⟩, fresh⟩

end Blocks
end SeymourBlocks

namespace OMA.R_opg_seymours_self_minor_conjecture_R7_H2_R2

/-- A decreasing sequence in a rayless graph of radius at most two,
    deleting one of two adjacent twins in each of disjoint closed
    neighborhoods, admits a minor comparison in the reverse direction. -/
def H1 : Prop :=
  ∀ (W : Type) [Countable W] (J : SimpleGraph W) (c : W) (d t : ℕ → W),
    Function.Injective d →
    (∀ v, v = c ∨ J.Adj c v ∨ ∃ u, J.Adj c u ∧ J.Adj u v ∧ ∀ i, u ≠ d i) →
    (∀ i, d i ≠ c ∧ ¬ J.Adj c (d i)) →
    (∀ i, J.Adj (d i) (t i) ∧
      ∀ v, (v = d i ∨ J.Adj (d i) v) ↔ (v = t i ∨ J.Adj (t i) v)) →
    (∀ i j, i ≠ j → ∀ v, (v = d i ∨ J.Adj (d i) v) → ¬ (v = d j ∨ J.Adj (d j) v)) →
    (¬ ∃ r : ℕ ↪ W, ∀ n, J.Adj (r n) (r (n + 1))) →
    let S (n : ℕ) := {v : W | ∀ k < n, v ≠ d k}
    ∃ m n : ℕ, m < n ∧ ∃ M : W → Set W,
      (∀ u ∈ S m, (J.induce (M u)).Connected ∧ M u ⊆ S n) ∧
      (∀ u ∈ S m, ∀ v ∈ S m, u ≠ v → Disjoint (M u) (M v)) ∧
      ∀ u ∈ S m, ∀ v ∈ S m, J.Adj u v → ∃ x ∈ M u, ∃ y ∈ M v, J.Adj x y

/-- The deletion-chain principle for graphs containing a ray. -/
def H2 : Prop :=
  ∀ (W : Type) [Countable W] (J : SimpleGraph W) (c : W) (d t : ℕ → W),
    Function.Injective d →
    (∀ v, v = c ∨ J.Adj c v ∨ ∃ u, J.Adj c u ∧ J.Adj u v ∧ ∀ i, u ≠ d i) →
    (∀ i, d i ≠ c ∧ ¬ J.Adj c (d i)) →
    (∀ i, J.Adj (d i) (t i) ∧
      ∀ v, (v = d i ∨ J.Adj (d i) v) ↔ (v = t i ∨ J.Adj (t i) v)) →
    (∀ i j, i ≠ j → ∀ v, (v = d i ∨ J.Adj (d i) v) → ¬ (v = d j ∨ J.Adj (d j) v)) →
    (∃ r : ℕ ↪ W, ∀ n, J.Adj (r n) (r (n + 1))) →
    let S (n : ℕ) := {v : W | ∀ k < n, v ≠ d k}
    ∃ m n : ℕ, m < n ∧ ∃ M : W → Set W,
      (∀ u ∈ S m, (J.induce (M u)).Connected ∧ M u ⊆ S n) ∧
      (∀ u ∈ S m, ∀ v ∈ S m, u ≠ v → Disjoint (M u) (M v)) ∧
      ∀ u ∈ S m, ∀ v ∈ S m, J.Adj u v → ∃ x ∈ M u, ∃ y ∈ M v, J.Adj x y

/-- Assemble the graph by identifying the apex of a fresh copy of K
    with every core vertex. The two reserved universal vertices of F
    give anchors in the core and adjacent twins in each attached copy. -/
theorem no_rigid_base (rayless : H1) (withRay : H2)
    {A : Type} [Countable A] (F : SimpleGraph A) (K : SimpleGraph (Option A))
    (hns : ∀ v, K.Adj none (some v))
    (hss : ∀ u v, K.Adj (some u) (some v) ↔ F.Adj u v)
    (a b : A) (ab : a ≠ b) (ha : ∀ x, a ≠ x → F.Adj a x) (hb : ∀ x, b ≠ x → F.Adj b x)
    (rf : ¬∃ B, IsSelfMinorModel F B ∧ IsProperModel F B)
    (rk : ¬∃ B, IsSelfMinorModel K B ∧ IsProperModel K B)
    (f : ℕ ↪ A) (fa : ∀ k, a ≠ f k) (fb : ∀ k, b ≠ f k) : False := by
  classical
  let J : SimpleGraph (A × Option A) :=
    { Adj := fun u v => (u.1 = v.1 ∧ K.Adj u.2 v.2) ∨
        (u.2 = none ∧ v.2 = none ∧ F.Adj u.1 v.1)
      symm := ⟨by
        rintro u v (⟨e, h⟩ | ⟨h, g, e⟩)
        · exact Or.inl ⟨e.symm, h.symm⟩
        · exact Or.inr ⟨g, h, e.symm⟩⟩
      loopless := ⟨by
        rintro u (⟨_, h⟩ | ⟨_, _, h⟩)
        · exact K.irrefl h
        · exact F.irrefl h⟩ }
  have shape (u v) : J.Adj u v ↔
      (u.1 = v.1 ∧ K.Adj u.2 v.2) ∨ (u.2 = none ∧ v.2 = none ∧ F.Adj u.1 v.1) := Iff.rfl
  let c : A × Option A := (a, none)
  let d (i : ℕ) : A × Option A := (f i, some a)
  let t (i : ℕ) : A × Option A := (f i, some b)
  let S (n : ℕ) := {v : A × Option A | ∀ k < n, v ≠ d k}
  have inj : Function.Injective d := fun _ _ e => f.injective (congrArg Prod.fst e)
  have near (v : A × Option A) :
      v = c ∨ J.Adj c v ∨ ∃ u, J.Adj c u ∧ J.Adj u v ∧ ∀ i, u ≠ d i := by
    rcases v with ⟨x, _|y⟩
    · by_cases e : a = x
      · subst x; exact Or.inl rfl
      exact Or.inr (.inl ((shape _ _).mpr (.inr ⟨rfl, rfl, ha x e⟩)))
    · by_cases e : a = x
      · exact Or.inr (.inl ((shape _ _).mpr (.inl ⟨e, hns y⟩)))
      exact Or.inr (.inr ⟨(x, none), (shape _ _).mpr (.inr ⟨rfl, rfl, ha x e⟩),
        (shape _ _).mpr (.inl ⟨rfl, hns y⟩), fun i eq => by cases eq⟩)
  have far (i) : d i ≠ c ∧ ¬ J.Adj c (d i) := by
    refine ⟨fun eq => (fa i) (congrArg Prod.fst eq.symm), ?_⟩
    intro e
    rcases (shape _ _).mp e with ⟨eq, _⟩ | ⟨_, eq, _⟩
    · exact fa i eq
    · cases eq
  have closed (z : A) (hz : ∀ x, z ≠ x → F.Adj z x) (i : ℕ) (w : A × Option A) :
      (w = (f i, some z) ∨ J.Adj (f i, some z) w) ↔ w.1 = f i := by
    constructor
    · rintro (rfl | e)
      · rfl
      rcases (shape _ _).mp e with ⟨eq, _⟩ | ⟨eq, _⟩
      · exact eq.symm
      · cases eq
    · rcases w with ⟨x, _|y⟩
      · intro eq; exact Or.inr ((shape _ _).mpr (.inl ⟨eq.symm, (hns z).symm⟩))
      · intro eq
        by_cases e : z = y
        · exact Or.inl (Prod.ext eq (congrArg some e.symm))
        exact Or.inr ((shape _ _).mpr (.inl ⟨eq.symm, (hss _ _).mpr (hz y e)⟩))
  have twins (i) : J.Adj (d i) (t i) ∧
      ∀ v, (v = d i ∨ J.Adj (d i) v) ↔ (v = t i ∨ J.Adj (t i) v) :=
    ⟨(shape _ _).mpr (.inl ⟨rfl, (hss _ _).mpr (ha _ ab)⟩),
      fun v => (closed a ha i v).trans (closed b hb i v).symm⟩
  have apart : ∀ i j, i ≠ j → ∀ v, (v = d i ∨ J.Adj (d i) v) →
      ¬ (v = d j ∨ J.Adj (d j) v) :=
    fun i j ne v hi hj =>
      ne (f.injective (((closed a ha i v).mp hi).symm.trans ((closed a ha j v).mp hj)))
  have bad (m n) (lt : m < n) (M : A × Option A → Set (A × Option A))
      (mc : ∀ u ∈ S m, (J.induce (M u)).Connected ∧ M u ⊆ S n)
      (md : ∀ u ∈ S m, ∀ v ∈ S m, u ≠ v → Disjoint (M u) (M v))
      (me : ∀ u ∈ S m, ∀ v ∈ S m, J.Adj u v →
        ∃ x ∈ M u, ∃ y ∈ M v, J.Adj x y) : False :=
    (Nat.not_le.mpr lt) (SeymourBlocks.compare_levels shape hns hss a b ab ha hb rf rk
      f fa fb S (fun _ _ => Iff.rfl) m n M mc md me)
  by_cases r : ∃ r : ℕ ↪ (A × Option A), ∀ n, J.Adj (r n) (r (n + 1))
  · obtain ⟨m, n, lt, M, mc, md, me⟩ := withRay _ J c d t inj near far twins apart r
    exact bad m n lt M mc md me
  · obtain ⟨m, n, lt, M, mc, md, me⟩ := rayless _ J c d t inj near far twins apart r
    exact bad m n lt M mc md me

/-- The two deletion principles actually imply the full countable statement. -/
theorem from_deletion (rayless : H1) (withRay : H2) (V : Type)
    [Countable V] [Infinite V] (G : SimpleGraph V) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  by_contra bad
  obtain ⟨C, cns, _, rc⟩ := SeymourApex.adjoining G bad
  obtain ⟨F, fns, fss, rf⟩ := SeymourApex.adjoining C rc
  obtain ⟨K, kns, kss, rk⟩ := SeymourApex.adjoining F rf
  have ha : ∀ v, none ≠ v → F.Adj none v := by
    rintro (_|v) h
    · exact (h rfl).elim
    · exact fns v
  have hb : ∀ v, some none ≠ v → F.Adj (some none) v := by
    rintro (_|_|v) h
    · exact (fns _).symm
    · exact (h rfl).elim
    · exact (fss _ _).mpr (cns v)
  let e : ℕ ↪ V := Infinite.natEmbedding V
  let f : ℕ ↪ Option (Option V) :=
    ⟨fun i => some (some (e i)), fun _ _ eq => e.injective (Option.some.inj (Option.some.inj eq))⟩
  exact no_rigid_base rayless withRay F K kns kss none (some none) (by simp)
    ha hb rf rk f (fun _ eq => by cases eq) (fun _ eq => by cases eq)

theorem main : H1 → H2 → OMA.R_opg_seymours_self_minor_conjecture_R7.H2 := by
  intro rayless withRay V _ _ G _
  exact from_deletion rayless withRay V G

end OMA.R_opg_seymours_self_minor_conjecture_R7_H2_R2
