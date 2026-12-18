import OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R3
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/- Sumner's universal tournament conjecture.
Credit: @rafajero
Adapted from our proof in lefttosolve2/open-math-agents PR #286059
(commit 07799eccbd72e22083e49c6c8acfcf566ccef011) of the same conjecture.
This version proves the relation-based statement by constructing the orientation
of SimpleGraph.fromRel and using a function with explicit arc preservation.
The predicates IsTournament and IsOrientation below follow Formal Conjectures
(Digraph, Apache License 2.0, copyright 2026 The Formal Conjectures Authors).
This proof builds on the centroid-descent manuscript and Lean modules
by @neeldhara, neeldhara/open-math-agents, commit
d6e5c793951b654737fdea22a83bf0af7453a832, research/sumner/centroid-descent.
It incorporates and adapts Arborescence, ArbFinset, Copy, Host, CutTree,
Plant, Group, DrossHavet, Reach, Endgame, HostCount, Cut, Neighbour,
SinkPairs, and the forest-completion argument of @Stefano299.
The quota and descent steps of R24324 through R24326 are followed by a
two-branch placement and a counting dichotomy on the pruned largest branch.
See extraPressure, heavyQuota, deepPay, largeOut, largeIn, noNarrow. -/
section
open Finset
open scoped Classical

namespace Arborescence

structure Tree (V : Type*) where
  root : V
  parent : V → V
  rank : V → ℕ
  lower : ∀ x, x ≠ root → rank (parent x) < rank x

variable {V : Type*} (T : Tree V) {M k : ℕ} (arc : ℕ → ℕ → Prop)

def Leaf (x : V) : Prop := ¬∃ y : V, y ≠ T.root ∧ T.parent y = x

def Feedback (M : ℕ) : Prop :=
  ∀ j i, j < i → i < M → i-j ≤ 2*((Ioc j i).filter (arc j)).card

structure Partial (M k : ℕ) (f : V → ℕ) : Prop where
  root : f T.root = 0
  bound : ∀ x, f x < k ∨ f x = M
  unique : ∀ x y, f x < M → f x = f y → x = y
  edge : ∀ x, x ≠ T.root → f x < M →
      f (T.parent x) < f x ∧ arc (f (T.parent x)) (f x)
  greedy : ∀ x i, x ≠ T.root → f (T.parent x) < i → i < f x → i < k →
      arc (f (T.parent x)) i →
      ∃ y, f y = i ∧ f (T.parent y) ≤ f (T.parent x)

variable [Fintype V]

omit [Fintype V] in
theorem preferred_min (S : Finset V) (score : V → ℕ) (y : V) (hn : S.Nonempty) :
    ∃ x ∈ S, (∀ z ∈ S, score x ≤ score z) ∧ (y ∈ S → score y = 0 → x = y) := by
  by_cases h : y ∈ S ∧ score y = 0
  · exact ⟨y,h.1,fun z _ => by rw [h.2]; omega,fun _ _ => rfl⟩
  obtain ⟨x,hx,least⟩ := exists_min_image S score hn
  exact ⟨x,hx,least,fun hy hzero => (h ⟨hy,hzero⟩).elim⟩

theorem scan (p : V) (hM : 0 < M) (hk : 1 ≤ k) (hkM : k ≤ M) :
    ∃ f, Partial T arc M k f ∧
      (2 ≤ k → p ≠ T.root → T.parent p = T.root → arc 0 1 → f p = 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      let f := fun x : V => if x = T.root then 0 else M
      refine ⟨f, ⟨by simp [f], ?_, ?_, ?_, ?_⟩, by omega⟩
      · intro x
        by_cases e : x = T.root <;> simp [f,e]
      · intro x y hx he
        by_cases e : x = T.root
        · by_cases e' : y = T.root
          · exact e.trans e'.symm
          · simp [f,e,e'] at he
            omega
        · simp [f,e] at hx
      · intro x hx hlt
        simp [f,hx] at hlt
      · intro x i _ hp _ hi
        omega
    obtain ⟨f,H,pref⟩ := ih (by omega) (by omega)
    let S := univ.filter fun x : V =>
      x ≠ T.root ∧ f x = M ∧ f (T.parent x) < k ∧ arc (f (T.parent x)) k
    have active : p ≠ T.root → T.parent p = T.root → arc 0 1 →
        (p ∈ S ∧ f (T.parent p) = 0 ∧ k = 1) ∨ (f p = 1 ∧ 1 < k) := by
      intro pr pp ha
      by_cases hk : 1 < k
      · exact Or.inr ⟨pref hk pr pp ha,hk⟩
      have zero := H.root
      have hr : f p ≠ 0 := fun e => pr (H.unique p T.root (by omega) (e.trans zero.symm))
      have hp : f p = M := by have := H.bound p; omega
      have pk : k = 1 := by omega
      have par : f (T.parent p) = 0 := pp ▸ H.root
      exact Or.inl ⟨mem_filter.mpr ⟨mem_univ _,pr,hp,by omega,by rw [par,pk]; exact ha⟩,
        par,pk⟩
    by_cases hs : S.Nonempty
    · obtain ⟨y,hy,least,priority⟩ := preferred_min S (fun x => f (T.parent x)) p hs
      obtain ⟨yr,yM,yp,ya⟩ := (mem_filter.mp hy).2
      let g := fun x => if x = y then k else f x
      have prev : ∀ x, g x < k → g x = f x := by
        intro x hx
        by_cases e : x = y
        · simp [g,e] at hx
        · simp [g,e]
      have stays : ∀ x, f x < k → g x = f x := by
        intro x hx
        have e : x ≠ y := by rintro rfl; omega
        simp [g,e]
      have old : ∀ x, g x ≤ f x := by
        intro x
        by_cases e : x = y
        · simp only [g,e,if_true,yM]
          omega
        · simp [g,e]
      refine ⟨g, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [stays T.root (by rw [H.root]; omega), H.root]
      · intro x
        by_cases e : x = y
        · simp [g,e]
        · have := H.bound x
          simp only [g,e,if_false]
          omega
      · intro x z hx he
        by_cases e : x = y
        · by_cases e' : z = y
          · exact e.trans e'.symm
          · have := H.bound z
            simp [g,e,e'] at he
            omega
        · by_cases e' : z = y
          · have := H.bound x
            simp [g,e,e'] at he
            omega
          · apply H.unique x z
            · simpa [g,e] using hx
            · simpa [g,e,e'] using he
      · intro x hx hlt
        by_cases e : x = y
        · rw [e, stays _ yp]
          simpa [g] using And.intro yp ya
        · have fx : g x = f x := by simp [g,e]
          rw [fx] at hlt ⊢
          obtain ⟨hp,ha⟩ := H.edge x hx hlt
          have := H.bound x
          rw [stays _ (by omega)]
          exact ⟨hp,ha⟩
      · intro x i hx hp hlt hi ha
        have ee := prev (T.parent x) (by omega)
        rw [ee] at hp ha ⊢
        have oldx := old x
        by_cases eq : i = k
        · subst i
          have := H.bound x
          have xS : x ∈ S := mem_filter.mpr ⟨mem_univ _,hx,by omega,hp,ha⟩
          exact ⟨y,by simp [g],(old _).trans (least x xS)⟩
        obtain ⟨z,hz,hpz⟩ := H.greedy x i hx hp (by omega) (by omega) ha
        exact ⟨z,(stays z (by omega)).trans hz,(old _).trans hpz⟩
      · intro _ pr pp ha
        rcases active pr pp ha with ⟨mem,zero,one⟩ | ⟨old,lt⟩
        · have eq := priority mem zero
          simp [g,eq,one]
        · exact (stays _ (by omega)).trans old
    · refine ⟨f,⟨H.root,?_,H.unique,H.edge,?_⟩,?_⟩
      · intro x
        have := H.bound x
        omega
      · intro x i hx hp hlt hi ha
        by_cases e : i = k
        · subst i
          have := H.bound x
          exact (hs ⟨x,mem_filter.mpr ⟨mem_univ _,hx,by omega,hp,ha⟩⟩).elim
        exact H.greedy x i hx hp hlt (by omega) ha
      · intro _ pr pp ha
        rcases active pr pp ha with ⟨mem,_,_⟩ | ⟨old,_⟩
        · exact (hs ⟨p,mem⟩).elim
        · exact old

theorem crossing {f : V → ℕ} (H : Partial T arc M M f)
    (missing : ∃ x, f x = M) (i : ℕ) (hi : i < M) (free : ∀ x, f x ≠ i) :
    ∃ y : V, y ≠ T.root ∧ f (T.parent y) < i ∧ i < f y ∧
      ∀ z : V, z ≠ T.root → f (T.parent y) < f (T.parent z) →
        f (T.parent z) ≤ i → f z ≤ i := by
  let S := univ.filter fun x => i < f x
  have ne : S.Nonempty := by
    obtain ⟨x,hx⟩ := missing
    exact ⟨x, mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
  obtain ⟨x,hx,hmin⟩ := exists_min_image S T.rank ne
  have fx := (mem_filter.mp hx).2
  have xr : x ≠ T.root := by
    rintro rfl
    have := H.root
    omega
  have xp : f (T.parent x) < i := by
    have := free (T.parent x)
    by_contra hf
    have lower := T.lower x xr
    have high := hmin (T.parent x) (mem_filter.mpr ⟨mem_univ _,by omega⟩)
    omega
  let Q := univ.filter fun y =>
    y ≠ T.root ∧ f (T.parent y) < i ∧ i < f y
  have hn : Q.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,xr,xp,fx⟩⟩
  obtain ⟨y,hy,hmax⟩ := exists_max_image Q (fun y => f (T.parent y)) hn
  obtain ⟨yr,yp,fy⟩ := (mem_filter.mp hy).2
  refine ⟨y,yr,yp,fy,?_⟩
  intro z zr h1 h2
  have := free (T.parent z)
  by_contra h3
  have hz : z ∈ Q := mem_filter.mpr ⟨mem_univ _,zr,by omega,by omega⟩
  exact (not_le.mpr h1) (hmax z hz)

theorem interval {f : V → ℕ} (H : Partial T arc M M f)
    (feedback : Feedback arc M) (missing : ∃ x, f x = M)
    (i : ℕ) (hi : i < M) (free : ∀ x, f x ≠ i) :
    ∃ j < i, i-j ≤ (univ.filter fun x => j < f x ∧ f x ≤ i).card +
      ((univ.filter fun x => j < f x ∧ f x ≤ i).filter (Leaf T)).card := by
  obtain ⟨y,yr,yp,fy,closed⟩ := crossing T arc H missing i hi free
  let j := f (T.parent y)
  let B := univ.filter fun x => j < f x ∧ f x ≤ i
  let S := B.filter fun x => f (T.parent x) ≤ j
  let C := B.filter fun x => ¬ f (T.parent x) ≤ j
  let A := (Ioc j i).filter (arc j)
  let D := B.filter fun x => ¬ Leaf T x
  have hS : A.card ≤ S.card := by
    apply card_le_card_of_surjOn f
    intro s hs
    obtain ⟨hsi,ha⟩ := mem_filter.mp hs
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hsi
    obtain ⟨z,hz,hp⟩ := H.greedy y s yr hl (by omega) (by omega) ha
    exact ⟨z,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega,by omega⟩,hp⟩,hz⟩
  have hC : D.card ≤ C.card := by
    apply card_le_card_of_surjOn T.parent
    intro x hx
    obtain ⟨xb,xd⟩ := mem_filter.mp hx
    obtain ⟨xl,xr⟩ := (mem_filter.mp xb).2
    obtain ⟨z,zr,pz⟩ := not_not.mp xd
    have zp : j < f (T.parent z) := by rw [pz]; exact xl
    have zm : f z ≤ i := closed z zr zp (by rw [pz]; exact xr)
    have ze := (H.edge z zr (by omega)).1
    exact ⟨z,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega,zm⟩,
      not_le.mpr zp⟩,pz⟩
  have split : S.card + C.card = B.card :=
    card_filter_add_card_filter_not (s := B) (fun x => f (T.parent x) ≤ j)
  have leaves : (B.filter (Leaf T)).card + D.card = B.card :=
    card_filter_add_card_filter_not (s := B) (Leaf T)
  have feed : i-j ≤ 2*A.card := feedback j i yp hi
  refine ⟨j,yp,?_⟩
  change i-j ≤ B.card+(B.filter (Leaf T)).card
  omega

def beforeSet (f : V → ℕ) (k : ℕ) := univ.filter fun x => f x < k

theorem bound {f : V → ℕ} (H : Partial T arc M M f)
    (feedback : Feedback arc M) (missing : ∃ x, f x = M) (k : ℕ) (hk : k ≤ M) :
    k ≤ (beforeSet f k).card + ((beforeSet f k).filter (Leaf T)).card := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => omega
    | succ i =>
      by_cases h : ∃ x, f x = i
      · obtain ⟨x,hx⟩ := h
        have sub : beforeSet f i ⊂ beforeSet f (i+1) := by
          constructor
          · intro y hy
            exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2.trans (by omega)⟩
          · intro rev
            have hi : x ∈ beforeSet f (i+1) := mem_filter.mpr ⟨mem_univ _,by omega⟩
            have := (mem_filter.mp (rev hi)).2
            omega
        have hA := card_lt_card sub
        have hL := card_le_card (filter_subset_filter (Leaf T) sub.1)
        have := ih i (by omega) (by omega)
        omega
      · obtain ⟨j,hj,intervalCost⟩ :=
          interval T arc H feedback missing i (by omega) (not_exists.mp h)
        let B := univ.filter fun x => j < f x ∧ f x ≤ i
        have eq : beforeSet f (i+1) = beforeSet f (j+1) ∪ B := by
          ext x
          simp [beforeSet,B]
          omega
        have disj : Disjoint (beforeSet f (j+1)) B := by
          rw [disjoint_left]
          intro x hx hb
          have := (mem_filter.mp hx).2
          have := (mem_filter.mp hb).2
          omega
        have disj' : Disjoint ((beforeSet f (j+1)).filter (Leaf T)) (B.filter (Leaf T)) :=
          disj.mono (filter_subset _ _) (filter_subset _ _)
        rw [eq,filter_union,card_union_of_disjoint disj,card_union_of_disjoint disj']
        have := ih (j+1) (by omega) (by omega)
        change i-j ≤ B.card + (B.filter (Leaf T)).card at intervalCost
        omega

theorem missing_leaf {f : V → ℕ} (H : Partial T arc M M f)
    (missing : ∃ x, f x = M) : ∃ x, Leaf T x ∧ f x = M := by
  let S := univ.filter fun x => f x = M
  have ne : S.Nonempty := by
    obtain ⟨x,hx⟩ := missing
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  obtain ⟨x,hx,hmax⟩ := exists_max_image S T.rank ne
  have fx := (mem_filter.mp hx).2
  refine ⟨x,?_,fx⟩
  rintro ⟨y,yr,py⟩
  have fy : f y = M := by
    rcases H.bound y with hy | hy
    · have hp := (H.edge y yr hy).1
      rw [py] at hp
      omega
    · exact hy
  have lt := T.lower y yr
  rw [py] at lt
  exact (not_le.mpr lt) (hmax y (mem_filter.mpr ⟨mem_univ _,fy⟩))

theorem ordered (p : V) (feedback : Feedback arc M) (nonempty : 1 ≤ M)
    (size : Fintype.card V + (univ.filter (Leaf T)).card ≤ M+1) :
    ∃ f : V → ℕ, Function.Injective f ∧ f T.root = 0 ∧ (∀ x, f x < M) ∧
    (∀ x, x ≠ T.root → f (T.parent x) < f x ∧ arc (f (T.parent x)) (f x)) ∧
    (2 ≤ M → p ≠ T.root → T.parent p = T.root → f p = 1) := by
  obtain ⟨f,H,pref⟩ := scan T arc p nonempty nonempty (le_refl M)
  have full : ∀ x, f x < M := by
    intro y
    by_contra hy
    have missing : ∃ x, f x = M := ⟨y,(H.bound y).resolve_left hy⟩
    obtain ⟨x,leaf,fx⟩ := missing_leaf T arc H missing
    have hx : x ∉ beforeSet f M := by simp [beforeSet,fx]
    have h1 : beforeSet f M ⊂ univ :=
      ⟨subset_univ _,fun rev => hx (rev (mem_univ x))⟩
    have h2 : (beforeSet f M).filter (Leaf T) ⊂ univ.filter (Leaf T) :=
      ⟨filter_subset_filter (Leaf T) h1.1,fun rev =>
        hx (mem_filter.mp (rev (mem_filter.mpr ⟨mem_univ x,leaf⟩))).1⟩
    have hV := card_lt_card h1
    rw [card_univ] at hV
    have hL := card_lt_card h2
    have := bound T arc H feedback missing M (le_refl M)
    omega
  refine ⟨f,fun x y eq => H.unique x y (full x) eq,H.root,full,
    fun x hx => H.edge x hx (full x), ?_⟩
  intro hm pr pp
  apply pref hm pr pp
  by_contra bad
  have ff := feedback 0 1 (by omega) hm
  have emp : (Ioc 0 1).filter (arc 0) = ∅ := by
    ext z
    simp
    intro l r
    rw [l] at r
    exact bad r
  rw [emp,card_empty] at ff
  omega

def move (i j k : ℕ) := if k = i then j else if i < k ∧ k ≤ j then k-1 else k

theorem move_injective {i j : ℕ} (h : i < j) : Function.Injective (move i j) := by
  intro k l he
  unfold move at he
  split_ifs at he <;> omega

theorem lost {i j k l : ℕ} (h : i < j) (old : k < l)
    (rev : ¬ move i j k < move i j l) : k = i ∧ i < l ∧ l ≤ j := by
  unfold move at rev
  split_ifs at rev <;> omega

theorem gained {i j k : ℕ} (h : i < k) (h' : k ≤ j) :
    move i j k < move i j i := by
  unfold move
  split_ifs <;> omega

variable {W : Type*} [Fintype W] (R : W → W → Prop)

noncomputable def forward (g : W → Fin (Fintype.card W)) :=
  (univ : Finset (W × W)).filter fun e => R e.1 e.2 ∧ g e.1 < g e.2

theorem median (total : ∀ x y, x ≠ y → R x y ∨ R y x)
    (nonempty : 0 < Fintype.card W) :
    ∃ w : ℕ → W, (∀ i j, i < Fintype.card W → j < Fintype.card W → w i = w j → i = j)
      ∧ Feedback (fun i j => R (w i) (w j)) (Fintype.card W) := by
  let S := (univ : Finset (W → Fin (Fintype.card W))).filter Function.Injective
  have ne : S.Nonempty := ⟨Fintype.equivFin W,
    mem_filter.mpr ⟨mem_univ _,(Fintype.equivFin W).injective⟩⟩
  obtain ⟨f,hf,hmax⟩ := exists_max_image S (fun g => (forward R g).card) ne
  have inj := (mem_filter.mp hf).2
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by simp⟩
  let e := Equiv.ofBijective f bij
  let w := fun k : ℕ => e.symm (if h : k < Fintype.card W then ⟨k,h⟩ else ⟨0,nonempty⟩)
  have pos : ∀ i, i < Fintype.card W → (f (w i)).val = i := by
    intro i hi
    change (e (e.symm _)).val = i
    rw [Equiv.apply_symm_apply]
    simp [hi]
  have atPos : ∀ x, w (f x).val = x :=
    fun x => inj (Fin.val_inj.mp (pos _ (f x).isLt))
  have wu : ∀ i j, i < Fintype.card W → j < Fintype.card W → w i = w j → i = j := by
    intro i j hi hj he
    have h1 := pos i hi
    rw [he,pos _ hj] at h1
    exact h1.symm
  refine ⟨w,wu,?_⟩
  intro i j hij hj
  have hi := hij.trans hj
  have valid : ∀ k, k < Fintype.card W → move i j k < Fintype.card W := by
    intro k hk
    unfold move
    split_ifs <;> omega
  let g := fun x => (⟨move i j (f x).val,valid _ (f x).isLt⟩ : Fin (Fintype.card W))
  have ginj : Function.Injective g := by
    intro x y he
    exact inj (Fin.val_inj.mp (move_injective hij (congrArg Fin.val he)))
  have maxle := hmax g (mem_filter.mpr ⟨mem_univ _,ginj⟩)
  let A := (Ioc i j).filter fun k => R (w i) (w k)
  let B := (Ioc i j).filter fun k => ¬ R (w i) (w k)
  have hA : (forward R f \ forward R g).card ≤ A.card := by
    apply card_le_card_of_surjOn (fun k => (w i,w k))
    rintro ⟨x,y⟩ he
    obtain ⟨hfwd,hrev⟩ := mem_sdiff.mp he
    obtain ⟨hr,hxy⟩ := (mem_filter.mp hfwd).2
    have hg : ¬g x < g y := fun h => hrev (mem_filter.mpr ⟨mem_univ _,hr,h⟩)
    obtain ⟨hx,hlo,hhi⟩ := lost (k := (f x).val) (l := (f y).val) hij hxy hg
    have xx : w i = x := by rw [←hx,atPos]
    refine ⟨(f y).val,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo,hhi⟩,?_⟩,?_⟩
    · rw [xx,atPos]
      exact hr
    · simp only [xx,atPos]
  have hB : B.card ≤ (forward R g \ forward R f).card := by
    apply card_le_card_of_injOn (fun k => (w k,w i))
    · intro k hk
      obtain ⟨h0,hn⟩ := mem_filter.mp hk
      obtain ⟨hl,hu⟩ := mem_Ioc.mp h0
      have hh := hu.trans_lt hj
      have hr := (total (w i) (w k) (fun he => hl.ne (wu i k hi hh he))).resolve_left hn
      apply mem_sdiff.mpr
      constructor
      · refine mem_filter.mpr ⟨mem_univ _,hr,?_⟩
        change move i j (f (w k)).val < move i j (f (w i)).val
        rw [pos _ hh,pos _ hi]
        exact gained hl hu
      · intro bad
        have rev : (f (w k)).val < (f (w i)).val := (mem_filter.mp bad).2.2
        rw [pos _ hh,pos _ hi] at rev
        omega
    · intro k hk l hl he
      have klt := (mem_Ioc.mp (mem_filter.mp hk).1).2.trans_lt hj
      have llt := (mem_Ioc.mp (mem_filter.mp hl).1).2.trans_lt hj
      exact wu k l klt llt (congrArg Prod.fst he)
  have hm := card_sdiff_add_card (forward R f) (forward R g)
  have hn := card_sdiff_add_card (forward R g) (forward R f)
  rw [union_comm] at hn
  have eq : A.card+B.card = j-i := by
    rw [← Nat.card_Ioc]
    exact card_filter_add_card_filter_not _
  change j-i ≤ 2*A.card
  omega

theorem dross_havet_preferred (p : V)
    (total : ∀ x y, x ≠ y → R x y ∨ R y x) (nonempty : 0 < Fintype.card W)
    (size : Fintype.card V + (univ.filter (Leaf T)).card ≤ Fintype.card W+1) :
    ∃ (g : V → W) (w : ℕ → W), Function.Injective g ∧
      (∀ x, x ≠ T.root → R (g (T.parent x)) (g x)) ∧
      (∀ i j, i < Fintype.card W → j < Fintype.card W → w i = w j → i = j) ∧
      Feedback (fun i j => R (w i) (w j)) (Fintype.card W) ∧
      g T.root = w 0 ∧ (p ≠ T.root → T.parent p = T.root → g p = w 1) := by
  obtain ⟨w,wu,feedback⟩ := median R total nonempty
  obtain ⟨f,inj,root,bounded,edge,pref⟩ :=
    ordered T (fun i j => R (w i) (w j)) p feedback nonempty size
  refine ⟨fun x => w (f x),w,?_,fun x hx => (edge x hx).2,wu,feedback,?_,?_⟩
  · intro x y he
    exact inj (wu _ _ (bounded x) (bounded y) he)
  · exact congrArg w root
  · intro pr pp
    have lt := (edge p pr).1
    rw [pp,root] at lt
    have := bounded p
    exact congrArg w (pref (by omega) pr pp)

theorem dross_havet (total : ∀ x y, x ≠ y → R x y ∨ R y x)
    (nonempty : 0 < Fintype.card W)
    (size : Fintype.card V + (univ.filter (Leaf T)).card ≤ Fintype.card W+1) :
    ∃ g : V → W, Function.Injective g ∧ (∀ x, x ≠ T.root → R (g (T.parent x)) (g x)) := by
  obtain ⟨g,_,inj,edge,_⟩ := dross_havet_preferred T R T.root total nonempty size
  exact ⟨g,inj,edge⟩

end Arborescence
end

section
open Finset
open scoped Classical
namespace Arborescence
variable {V W : Type*} (S : Finset W) (top : W) (parent : W → W) (rank : W → ℕ)

def Terminal (x : W) : Prop := ¬∃ y ∈ S, y ≠ top ∧ parent y = x

structure Rooted : Prop where
  mem : top ∈ S
  closed : ∀ y ∈ S, y ≠ top → parent y ∈ S
  lower : ∀ y ∈ S, y ≠ top → rank (parent y) < rank y

variable {S top parent rank} (rooted : Rooted S top parent rank)

noncomputable def Rooted.tree : Tree S where
  root := ⟨top,rooted.mem⟩
  parent := fun x => if h : x.val = top then ⟨top,rooted.mem⟩
    else ⟨parent x,rooted.closed x x.property h⟩
  rank := fun x => rank x.val
  lower := by
    intro x hx
    have ne : x.val ≠ top := fun h => hx (Subtype.ext h)
    rw [dif_neg ne]
    exact rooted.lower x x.property ne

theorem Rooted.parent_val {x : S} (hx : x.val ≠ top) :
    (rooted.tree.parent x).val = parent x.val := by
  simp [Rooted.tree,hx]

theorem Rooted.leaf_iff (x : S) :
    Leaf rooted.tree x ↔ Terminal S top parent x.val := by
  constructor
  · intro leaf
    rintro ⟨y,hy,ne,he⟩
    have p := rooted.parent_val (x := ⟨y,hy⟩) ne
    exact leaf ⟨⟨y,hy⟩,fun e => ne (congrArg Subtype.val e),Subtype.ext (p.trans he)⟩
  · intro terminal
    rintro ⟨y,ne,he⟩
    have neq : y.val ≠ top := fun e => ne (Subtype.ext e)
    exact terminal ⟨y,y.property,neq,(rooted.parent_val neq).symm.trans
      (congrArg Subtype.val he)⟩

theorem Rooted.leaf_card :
    (univ.filter (Leaf rooted.tree)).card = (S.filter (Terminal S top parent)).card := by
  apply card_bij (fun x _ => x.val)
  · intro x hx
    exact mem_filter.mpr ⟨x.property,(rooted.leaf_iff x).mp (mem_filter.mp hx).2⟩
  · intros
    exact Subtype.ext (by assumption)
  · intro y hy
    obtain ⟨mem,term⟩ := mem_filter.mp hy
    exact ⟨⟨y,mem⟩,mem_filter.mpr ⟨mem_univ _,(rooted.leaf_iff _).mpr term⟩,rfl⟩

variable [DecidableEq V] (R : V → V → Prop) [DecidableRel R] (U : Finset V)

omit [DecidableEq V] in
theorem second_site (w : ℕ → U)
    (wu : ∀ i j, i < Fintype.card U → j < Fintype.card U → w i = w j → i = j)
    (feedback : Feedback (fun i j => R (w i).val (w j).val) (Fintype.card U)) :
    U.card - 2 ≤ 2*(U.filter (R (w 1).val)).card := by
  by_cases hs : U.card ≤ 2
  · omega
  rw [Fintype.card_coe] at feedback wu
  have ht := feedback 1 (U.card-1) (by omega) (by omega)
  let A := (Ioc 1 (U.card-1)).filter fun k => R (w 1).val (w k).val
  have le : A.card ≤ (U.filter (R (w 1).val)).card := by
    apply card_le_card_of_injOn (fun k => (w k).val)
    · intro k hk
      exact mem_filter.mpr ⟨(w k).property,(mem_filter.mp hk).2⟩
    · intro k hk l hl he
      have klt := (mem_Ioc.mp (mem_filter.mp hk).1).2
      have llt := (mem_Ioc.mp (mem_filter.mp hl).1).2
      exact wu k l (by omega) (by omega) (Subtype.ext he)
  let P := fun k : ℕ => R (w 1).val (w k).val
  have swap : @Finset.filter ℕ P (fun _ => Classical.propDecidable _) (Ioc 1 (U.card-1)) = A := by
    exact congrArg (fun d => @Finset.filter ℕ P d (Ioc 1 (U.card-1))) (Subsingleton.elim _ _)
  change U.card-1-1 ≤ 2*(@Finset.filter ℕ P (fun _ => Classical.propDecidable _)
    (Ioc 1 (U.card-1))).card at ht
  rw [swap] at ht
  omega

include rooted in
theorem plant (p : W) (hp : p ∈ S)
    (total : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → R x y ∨ R y x) (hne : U.Nonempty)
    (size : S.card + (S.filter (Terminal S top parent)).card ≤ U.card+1) :
    ∃ f : W → V, S.image f ⊆ U ∧ Set.InjOn f ↑S ∧
      (∀ x ∈ S, x ≠ top → R (f (parent x)) (f x)) ∧
      (p ≠ top → parent p = top → U.card-2 ≤ 2*(U.filter (R (f p))).card) := by
  let A := fun x y : U => R x.val y.val
  have tot : ∀ x y : U, x ≠ y → A x y ∨ A y x :=
    fun x y ne => total x x.property y y.property (fun h => ne (Subtype.ext h))
  have nonempty : 0 < Fintype.card U := by
    rw [Fintype.card_coe]
    exact card_pos.mpr hne
  have budget : Fintype.card S + (univ.filter (Leaf rooted.tree)).card ≤ Fintype.card U+1 := by
    rw [Fintype.card_coe,Fintype.card_coe,rooted.leaf_card]
    exact size
  obtain ⟨g,w,inj,edge,wu,feedback,_,pref⟩ :=
    dross_havet_preferred rooted.tree A ⟨p,hp⟩ tot nonempty budget
  let f := fun x : W => if hx : x ∈ S then (g ⟨x,hx⟩).val else (w 0).val
  have eq : ∀ x : S, f x.val = (g x).val := by
    intro x
    simp [f,x.property]
  refine ⟨f,?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [eq ⟨x,hx⟩]
    exact (g _).property
  · intro x hx y hy he
    have eqg : g ⟨x,hx⟩ = g ⟨y,hy⟩ :=
      Subtype.ext ((eq ⟨x,hx⟩).symm.trans (he.trans (eq ⟨y,hy⟩)))
    exact congrArg Subtype.val (inj eqg)
  · intro x hx ne
    let y : S := ⟨x,hx⟩
    have val : (rooted.tree.parent y).val = parent x := rooted.parent_val ne
    have adj := edge y (fun h => ne (congrArg Subtype.val h))
    rw [←val,eq]
    change R (g (rooted.tree.parent y)).val (f y.val)
    rw [eq]
    exact adj
  · intro np pp
    have ep := pref (fun h => np (congrArg Subtype.val h)) (Subtype.ext
      ((rooted.parent_val (x := ⟨p,hp⟩) np).trans pp))
    have ef : f p = (w 1).val := (eq ⟨p,hp⟩).trans (congrArg Subtype.val ep)
    rw [ef]
    exact second_site R U w wu feedback

end Arborescence
end

section
open Finset
namespace SumnerCut
variable {W V : Type*}

structure CopyOn (D : W → W → Prop) (R : V → V → Prop) (S : Finset W) (f : W → V) : Prop where
  inj : Set.InjOn f ↑S
  arcs : ∀ ⦃x y⦄, x ∈ S → y ∈ S → D x y → R (f x) (f y)

variable {D : W → W → Prop} {R : V → V → Prop} {S P : Finset W} {f : W → V}

theorem CopyOn.restrict (a : CopyOn D R S f) (sub : P ⊆ S) : CopyOn D R P f :=
  ⟨a.inj.mono sub,fun _ _ i j => a.arcs (sub i) (sub j)⟩

theorem CopyOn.size [DecidableEq V] (a : CopyOn D R S f) :
    (S.image f).card = S.card := card_image_iff.mpr a.inj

theorem CopyOn.reverse (a : CopyOn D R S f) : CopyOn (flip D) (flip R) S f :=
  ⟨a.inj,fun _ _ i j => a.arcs j i⟩

end SumnerCut
end

section
open Finset
namespace SumnerCut
variable {W V : Type*}

structure Tournament (R : V → V → Prop) (U : Finset V) : Prop where
  irrefl : ∀ ⦃x⦄, x ∈ U → ¬R x x
  arc : ∀ ⦃x⦄, x ∈ U → ∀ ⦃y⦄, y ∈ U → x ≠ y → (R x y ↔ ¬R y x)

instance decReverse (R : V → V → Prop) [DecidableRel R] : DecidableRel (flip R) :=
  fun i j => inferInstanceAs (Decidable (R j i))

def wins (R : V → V → Prop) [DecidableRel R] (U : Finset V) (x : V) :=
  U.filter (R x)

variable {R : V → V → Prop} {U A : Finset V}

theorem Tournament.reverse (tour : Tournament R U) : Tournament (flip R) U :=
  ⟨tour.irrefl,fun _ h _ k e => tour.arc k h (Ne.symm e)⟩

theorem Tournament.restrict (tour : Tournament R U) (sub : A ⊆ U) : Tournament R A :=
  ⟨fun _ x => tour.irrefl (sub x), fun _ x _ y => tour.arc (sub x) (sub y)⟩

theorem Tournament.degrees [DecidableRel R] (tour : Tournament R U) {x : V} (hx : x ∈ U) :
    (wins R U x).card + (wins (flip R) U x).card + 1 = U.card := by
  classical
  have sep : Disjoint (wins R U x) (wins (flip R) U x) := by
    rw [disjoint_left]
    intro y hy h
    obtain ⟨a,b⟩ := mem_filter.mp hy
    have ne : x ≠ y := by rintro rfl; exact tour.irrefl hx b
    exact (tour.arc hx a ne).mp b (mem_filter.mp h).2
  have whole : wins R U x ∪ wins (flip R) U x = U.erase x := by
    ext y
    simp only [mem_union,wins,mem_filter,flip,mem_erase]
    by_cases eq : x = y
    · subst y; simp [tour.irrefl hx]
    · by_cases hy : y ∈ U
      · simp [hy, tour.arc hx hy eq, Ne.symm eq, or_comm]; exact em _
      · simp [hy]
  rw [←card_union_of_disjoint sep,whole,card_erase_add_one hx]

end SumnerCut
end

section
open Finset SimpleGraph
namespace SumnerCut

variable {W : Type} {T : SimpleGraph W} {B : W → W → Finset W}

structure Cut (T : SimpleGraph W) (o x : W) (S : Finset W) : Prop where
  outside : o ∉ S
  inside : x ∈ S
  cross : ∀ ⦃u v⦄, u ∈ S → v ∉ S → T.Adj u v → u = x ∧ v = o

def Branches (T : SimpleGraph W) (B : W → W → Finset W) : Prop :=
  ∀ ⦃o x⦄, T.Adj o x → Cut T o x (B o x)

theorem exists_branches [Fintype W] (tree : T.IsTree) : ∃ B, Branches T B := by
  classical
  refine ⟨fun o x => univ.filter fun v =>
    (T.deleteEdges {s(o,x)}).Reachable x v, ?_⟩
  intro o x adj
  have bridge := isAcyclic_iff_forall_adj_isBridge.mp tree.isAcyclic adj
  refine ⟨?_,mem_filter.mpr ⟨mem_univ _,Reachable.rfl⟩,?_⟩
  · intro h
    exact isBridge_iff.mp bridge (mem_filter.mp h).2.symm
  · intro u v hu hv ha
    have a := (mem_filter.mp hu).2
    have e : s(u,v) = s(o,x) := by
      by_contra h
      have ab : (T.deleteEdges {s(o,x)}).Adj u v :=
        deleteEdges_adj.mpr ⟨ha, by simpa using h⟩
      exact hv (mem_filter.mpr ⟨mem_univ _,a.trans ab.reachable⟩)
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩ | h
    · exact (isBridge_iff.mp bridge a.symm).elim
    · exact h

theorem propagate (tree : T.IsTree) {P : W → Prop} {a : W} (base : P a)
    (step : ∀ u v, P u → T.Adj u v → P v) (b : W) : P b := by
  have along : ∀ u v, T.Walk u v → P u → P v := by
    intro u v w
    induction w with
    | nil => exact id
    | cons h _ ih => exact fun h' => ih (step _ _ h' h)
  obtain ⟨w⟩ := tree.connected.preconnected a b
  exact along _ _ w base

theorem cut_unique (tree : T.IsTree) {o x : W} {S R : Finset W}
    (c : Cut T o x S) (d : Cut T o x R) : S = R := by
  have base : o ∈ S ↔ o ∈ R := iff_of_false c.outside d.outside
  have h := propagate tree (P:=fun u => u ∈ S ↔ u ∈ R) base
  ext b
  apply h _ b
  intro u v hu a
  constructor
  · intro hv
    by_contra e
    by_cases h : u ∈ S
    · exact c.outside ((d.cross (hu.mp h) e a).2 ▸ hv)
    · exact e ((c.cross hv h a.symm).1.symm ▸ d.inside)
  · intro hv
    by_contra e
    by_cases h : u ∈ R
    · exact d.outside ((c.cross (hu.mpr h) e a).2 ▸ hv)
    · exact e ((d.cross hv h a.symm).1.symm ▸ c.inside)

theorem opposite [Fintype W] [DecidableEq W] (tree : T.IsTree)
    (cut : Branches T B) {o x : W} (e : T.Adj o x) : B x o = univ \ B o x := by
  have c := cut e
  refine cut_unique tree (cut e.symm) ⟨?_,mem_sdiff.mpr ⟨mem_univ _,c.outside⟩,?_⟩
  · intro h
    exact (mem_sdiff.mp h).2 c.inside
  · intro u v hu hv a
    have h : v ∈ B o x := by
      by_contra h
      exact hv (mem_sdiff.mpr ⟨mem_univ _,h⟩)
    exact (c.cross h (mem_sdiff.mp hu).2 a.symm).symm

theorem opposite_card [Fintype W] (tree : T.IsTree)
    (cut : Branches T B) {o x : W} (e : T.Adj o x) :
    (B o x).card + (B x o).card = Fintype.card W := by
  classical
  rw [opposite tree cut e, card_sdiff_of_subset (subset_univ _),card_univ]
  have := card_le_univ (B o x)
  omega

theorem separate (tree : T.IsTree) (cut : Branches T B)
    {o x y : W} (a : T.Adj o x) (b : T.Adj o y) (ne : x ≠ y) :
    Disjoint (B o x) (B o y) := by
  have c := cut a
  have d := cut b
  have base : ¬(o ∈ B o x ∧ o ∈ B o y) := fun h => c.outside h.1
  rw [Finset.disjoint_left]
  intro z hx hy
  suffices h : ¬ (z ∈ B o x ∧ z ∈ B o y) from h ⟨hx,hy⟩
  apply propagate tree (P:=fun u => ¬(u ∈ B o x ∧ u ∈ B o y)) base _ z
  intro u v hu e hv
  by_cases ux : u ∈ B o x
  · have uy : u ∉ B o y := fun h => hu ⟨ux,h⟩
    exact c.outside ((d.cross hv.2 uy e.symm).2 ▸ ux)
  · obtain ⟨vx,uo⟩ := c.cross hv.1 ux e.symm
    have uy : u ∉ B o y := uo.symm ▸ d.outside
    exact ne (vx.symm.trans (d.cross hv.2 uy e.symm).1)

theorem cover (tree : T.IsTree) (cut : Branches T B) (o z : W) :
    z = o ∨ ∃ x, T.Adj o x ∧ z ∈ B o x := by
  apply propagate tree (P:=fun z => z = o ∨ ∃ x, T.Adj o x ∧ z ∈ B o x)
    (a:=o) (.inl rfl) _ z
  rintro u v (rfl|⟨x,a,h⟩) e
  · exact Or.inr ⟨v,e,(cut e).inside⟩
  · by_cases hv : v ∈ B o x
    · exact Or.inr ⟨x,a,hv⟩
    · exact Or.inl ((cut a).cross h hv e).2

theorem child_smaller [Fintype W] (tree : T.IsTree) (cut : Branches T B)
    {o x y : W} (a : T.Adj o x) (b : T.Adj x y) (ne : y ≠ o) :
    B x y ⊂ B o x := by
  classical
  have h := Finset.disjoint_left.mp (separate tree cut b a.symm ne)
  refine ⟨?_, fun hs => (cut b).outside (hs (cut a).inside)⟩
  intro u hu
  by_contra hn
  exact h hu (by rw [opposite tree cut a]; exact mem_sdiff.mpr ⟨mem_univ _,hn⟩)

def Centroid [Fintype W] (T : SimpleGraph W) (B : W → W → Finset W) (o : W) :=
  ∀ ⦃x⦄, T.Adj o x → 2*(B o x).card ≤ Fintype.card W

theorem centroid [Fintype W] (tree : T.IsTree) (cut : Branches T B) :
    ∃ o, Centroid T B o := by
  classical
  obtain ⟨w⟩ := tree.connected.nonempty
  by_cases h : Centroid T B w
  · exact ⟨w,h⟩
  unfold Centroid at h
  push Not at h
  obtain ⟨v,a,large⟩ := h
  let S := (univ : Finset (W × W)).filter fun p =>
    T.Adj p.1 p.2 ∧ Fintype.card W < 2*(B p.1 p.2).card
  have hs : (w,v) ∈ S := mem_filter.mpr ⟨mem_univ _,a,large⟩
  obtain ⟨⟨o,x⟩,mem,mini⟩ := exists_min_image S (fun p => (B p.1 p.2).card) ⟨_,hs⟩
  have a' : T.Adj o x := (mem_filter.mp mem).2.1
  have big : Fintype.card W < 2*(B o x).card := (mem_filter.mp mem).2.2
  refine ⟨x,?_⟩
  intro y b
  by_cases ne : y = o
  · subst y
    have := opposite_card tree cut a'
    omega
  · by_contra! gt
    have val : (B o x).card ≤ (B x y).card :=
      mini (x,y) (mem_filter.mpr ⟨mem_univ _,b,gt⟩)
    exact (not_lt_of_ge val) (card_lt_card (child_smaller tree cut a' b ne))

end SumnerCut
end

section
open Finset
namespace SumnerCut
variable {W V : Type} [DecidableEq W] [DecidableEq V]

def Fits (D : W → W → Prop) (R : V → V → Prop) (S : Finset W) (U : Finset V) : Prop :=
  ∃ f, CopyOn D R S f ∧ S.image f ⊆ U

def Roots (D : W → W → Prop) (R : V → V → Prop)
    (S C : Finset W) (U A : Finset V) : Prop :=
  ∃ f, CopyOn D R S f ∧ S.image f ⊆ U ∧ C.image f ⊆ A

def Smaller (n : ℕ) (D : W → W → Prop) (R : V → V → Prop) : Prop :=
  ∀ (S : Finset W) (U : Finset V), S.card < n → Tournament R U →
    2*S.card-2 ≤ U.card → (S.card = 1 → U.Nonempty) → Fits D R S U

def Quota (n : ℕ) (D : W → W → Prop) (R : V → V → Prop)
    (S C : Finset W) (p : ℕ) : Prop :=
  ∀ (U A : Finset V), Tournament R U → A ⊆ U →
    n+S.card ≤ U.card+2 → S.card+p ≤ A.card → Roots D R S C U A

def Unlinked (D : W → W → Prop) (S P : Finset W) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ P → ¬D x y ∧ ¬D y x

variable {D : W → W → Prop} {R : V → V → Prop} {S P C L : Finset W}
    {U A : Finset V} {f g : W → V} {n p q : ℕ}

omit [DecidableEq W] [DecidableEq V] in
theorem CopyOn.congr (a : CopyOn D R S f) (eq : ∀ x ∈ S, g x = f x) :
    CopyOn D R S g := by
  refine ⟨?_,?_⟩
  · intro x i y j e
    exact a.inj i j (by rw [←eq x i,←eq y j]; exact e)
  · intro x y i j e
    rw [eq x i,eq y j]
    exact a.arcs i j e

theorem CopyOn.glue (a : CopyOn D R S f) (b : CopyOn D R P g)
    (sep : Disjoint S P) (free : Disjoint (S.image f) (P.image g))
    (across : ∀ x ∈ S, ∀ y ∈ P, (D x y → R (f x) (g y)) ∧
        (D y x → R (g y) (f x))) :
    ∃ l, CopyOn D R (S ∪ P) l ∧ (∀ x ∈ S, l x = f x) ∧ (∀ x ∈ P, l x = g x) := by
  let l : W → V := fun x => if x ∈ S then f x else g x
  have e (x) (i : x ∈ S) : l x = f x := if_pos i
  have d (x) (i : x ∈ P) : l x = g x := if_neg (disjoint_left.mp sep.symm i)
  have ab (x) (i : x ∈ S) (y) (j : y ∈ P) : f x ≠ g y := by
    intro h
    exact disjoint_left.mp free (mem_image_of_mem f i) (h.symm ▸ mem_image_of_mem g j)
  refine ⟨l,⟨?_,?_⟩,e,d⟩
  · intro x i y j h
    rcases mem_union.mp i with i|i <;> rcases mem_union.mp j with j|j
    · exact a.inj i j ((e x i).symm.trans (h.trans (e y j)))
    · exact (ab x i y j ((e x i).symm.trans (h.trans (d y j)))).elim
    · exact (ab y j x i ((e y j).symm.trans (h.symm.trans (d x i)))).elim
    · exact b.inj i j ((d x i).symm.trans (h.trans (d y j)))
  · intro x y i j h
    rcases mem_union.mp i with i|i <;> rcases mem_union.mp j with j|j
    · rw [e x i,e y j]; exact a.arcs i j h
    · rw [e x i,d y j]; exact (across x i y j).1 h
    · rw [d x i,e y j]; exact (across y j x i).2 h
    · rw [d x i,d y j]; exact b.arcs i j h

omit [DecidableEq W] in
theorem Smaller.reverse (ih : Smaller n D R) : Smaller n (flip D) (flip R) := by
  intro S U lt tour bound one
  obtain ⟨f,a,b⟩ := ih S U lt tour.reverse bound one
  exact ⟨f,a.reverse,b⟩

omit [DecidableEq W] in
theorem Smaller.twice (ih : Smaller n D R) (lt : S.card < n) (tour : Tournament R U)
    (wide : 2*S.card ≤ U.card) : Fits D R S U := by
  exact ih S U lt tour (by omega) (fun _ => card_pos.mp (by omega))

omit [DecidableEq W] in
theorem Smaller.elementary (ih : Smaller n D R) (lt : S.card < n) (root : C ⊆ S) :
    Quota n D R S C (S.card-2) := by
  intro U A tour sub _ wide
  obtain ⟨f,a,b⟩ := ih S A lt (tour.restrict sub) (by omega) (fun _ => card_pos.mp (by omega))
  exact ⟨f,a,b.trans sub,(image_mono f root).trans b⟩

omit [DecidableEq W] in
theorem Quota.reverse (h : Quota n D R S C p) : Quota n (flip D) (flip R) S C p := by
  intro U A tour sub u t
  obtain ⟨f,a,b,c⟩ := h U A tour.reverse sub u t
  exact ⟨f,a.reverse,b,c⟩

theorem Quota.append (a : Quota n D R S C p) (b : Quota n D R P L q)
    (root : C ⊆ S) (last : L ⊆ P) (sep : Disjoint S P) (none : Unlinked D S P) :
    Quota n D R (S ∪ P) (C ∪ L) (max (p-P.card) q) := by
  intro U A tour sub wide enough
  rw [card_union_of_disjoint sep] at wide enough
  obtain ⟨f,hf,fs,fc⟩ := a U A tour sub (by omega) (by omega)
  have us := le_card_sdiff (S.image f) U
  have ms := le_card_sdiff (S.image f) A
  have sz := hf.size
  have inc : A \ S.image f ⊆ U \ S.image f := sdiff_subset_sdiff sub (Subset.refl _)
  obtain ⟨g,hg,gs,gc⟩ := b (U \ S.image f) (A \ S.image f)
    (tour.restrict sdiff_subset) inc (by omega) (by omega)
  have free : Disjoint (S.image f) (P.image g) :=
    disjoint_left.mpr fun _ x y => (mem_sdiff.mp (gs y)).2 x
  obtain ⟨l,h,e,d⟩ := hf.glue hg sep free (fun _ i _ j =>
    ⟨fun k => ((none i j).1 k).elim,fun k => ((none i j).2 k).elim⟩)
  refine ⟨l,h,?_,?_⟩
  · rw [image_union,image_congr e,image_congr d]
    exact union_subset fs (gs.trans sdiff_subset)
  · rw [image_union,image_congr (fun x i => e x (root i)),image_congr (fun x i => d x (last i))]
    exact union_subset fc (gc.trans sdiff_subset)

omit [DecidableEq W] in
theorem Smaller.force (ih : Smaller n D R) (lt : S.card < n) (tour : Tournament R U)
    (wide : 2*S.card ≤ U.card) (sub : A ⊆ U) (low : p ≤ S.card)
    (many : S.card+p ≤ A.card) :
    ∃ f, CopyOn D R S f ∧ S.image f ⊆ U ∧ p ≤ (S.image f ∩ A).card := by
  obtain ⟨Y,hy,sz⟩ := exists_subset_card_eq many
  obtain ⟨Z,zy,zu,zz⟩ := exists_subsuperset_card_eq (hy.trans sub)
    (n:=2*S.card) (by omega) wide
  obtain ⟨f,a,b⟩ := ih.twice lt (tour.restrict zu) zz.ge
  have sum := card_union_add_card_inter (S.image f) A
  have le := card_le_card (show S.image f ∪ A ⊆ Z ∪ A from union_subset_union b (Subset.refl _))
  have bd := card_union_add_card_inter Z A
  have atLeast := card_le_card (show Y ⊆ Z ∩ A from subset_inter zy hy)
  rw [a.size] at sum
  exact ⟨f,a,b.trans zu,by omega⟩

end SumnerCut
end

section
open Finset
namespace SumnerCut
variable {W V : Type} [DecidableEq W] [DecidableEq V]

structure Arcs (T : SimpleGraph W) (D : W → W → Prop) : Prop where
  edge : ∀ ⦃x y⦄, D x y → T.Adj x y
  dir : ∀ ⦃x y⦄, T.Adj x y → (D x y ↔ ¬D y x)

def group (B : W → W → Finset W) (o : W) (C : Finset W) := C.biUnion (B o)

variable {T : SimpleGraph W} {B : W → W → Finset W}
  {D : W → W → Prop} {R : V → V → Prop}
  {o x : W} {C F : Finset W} {n p : ℕ}

omit [DecidableEq W] in
theorem Arcs.reverse (ori : Arcs T D) : Arcs T (flip D) :=
  ⟨fun _ _ e => (ori.edge e).symm,fun _ _ e => ori.dir e.symm⟩

omit [DecidableEq W] in
theorem Arcs.no (ori : Arcs T D) {x y : W} (e : D x y) : ¬D y x :=
  (ori.dir (ori.edge e)).mp e

omit [DecidableEq W] in
theorem Arcs.irr (ori : Arcs T D) (x : W) : ¬D x x :=
  fun e => ori.no e e

theorem mem_group {y : W} : y ∈ group B o C ↔ ∃ x ∈ C, y ∈ B o x := mem_biUnion

theorem group_single : group B o {x} = B o x := by simp [group]

theorem group_insert : group B o (insert x C) = B o x ∪ group B o C := by simp [group]

theorem group_union : group B o (C ∪ F) = group B o C ∪ group B o F := by
  ext z
  simp only [mem_group,mem_union]
  grind

theorem group_zero : group B o ∅ = ∅ := by simp [group]

variable (tree : T.IsTree) (cut : Branches T B)
    (adj : ∀ x ∈ C, T.Adj o x)
include cut adj

theorem group_away : o ∉ group B o C := by
  intro h
  obtain ⟨x,hx,hy⟩ := mem_group.mp h
  exact (cut (adj x hx)).outside hy

theorem group_roots : C ⊆ group B o C :=
  fun x hx => mem_group.mpr ⟨x,hx,(cut (adj x hx)).inside⟩

theorem group_cross {u v : W} (hu : u ∈ group B o C) (hv : v ∉ group B o C) (e : T.Adj u v) :
    u ∈ C ∧ v = o := by
  obtain ⟨x,hx,h⟩ := mem_group.mp hu
  have out : v ∉ B o x := fun a => hv (mem_group.mpr ⟨x,hx,a⟩)
  obtain ⟨rfl,rfl⟩ := (cut (adj x hx)).cross h out e
  exact ⟨hx,rfl⟩

include tree

theorem group_disjoint (adj' : ∀ x ∈ F, T.Adj o x) (ne : Disjoint C F) :
    Disjoint (group B o C) (group B o F) := by
  rw [disjoint_left]
  intro z zs zt
  obtain ⟨x,hx,h⟩ := mem_group.mp zs
  obtain ⟨y,hy,g⟩ := mem_group.mp zt
  have diff : x ≠ y := by rintro rfl; exact disjoint_left.mp ne hx hy
  exact disjoint_left.mp (separate tree cut (adj x hx) (adj' y hy) diff) h g

theorem group_unlinked (ori : Arcs T D) (adj' : ∀ x ∈ F, T.Adj o x) (ne : Disjoint C F) :
    Unlinked D (group B o C) (group B o F) := by
  intro u v hu hv
  have out := disjoint_left.mp (group_disjoint tree cut adj adj' ne).symm hv
  have no : ¬T.Adj u v := fun e =>
    group_away cut adj' ((group_cross cut adj hu out e).2 ▸ hv)
  exact ⟨fun e => no (ori.edge e),fun e => no (ori.edge e).symm⟩

theorem group_quota [Nonempty V] (ori : Arcs T D)
    (each : ∀ x ∈ C, Quota n D R (B o x) {x} p) :
    Quota n D R (group B o C) C p := by
  induction C using Finset.induction_on with
  | empty =>
    intro U A _ _ _ _
    rw [group_zero]
    obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨fun _ => v,⟨by simp,by simp⟩,by simp,by simp⟩
  | @insert x C ne ih =>
    have hx : T.Adj o x := adj x (mem_insert_self _ _)
    have one : ∀ y ∈ ({x} : Finset W), T.Adj o y := by simpa using hx
    have more : ∀ y ∈ C, T.Adj o y := fun y h => adj y (mem_insert_of_mem h)
    have sep : Disjoint ({x} : Finset W) C := by simpa
    have a := group_disjoint tree cut one more sep
    have b := group_unlinked tree cut one ori more sep
    rw [group_single] at a b
    have q := (each x (mem_insert_self _ _)).append
      (ih more (fun y h => each y (mem_insert_of_mem h)))
      (singleton_subset_iff.mpr (cut hx).inside) (group_roots cut more) a b
    rw [max_eq_right (Nat.sub_le _ _),singleton_union] at q
    rwa [group_insert]

theorem group_basic [Nonempty V] (ori : Arcs T D) (small : Smaller n D R)
    (lt : ∀ x ∈ C, (B o x).card < n) (cap : ∀ x ∈ C, (B o x).card ≤ p+2) :
    Quota n D R (group B o C) C p := by
  apply group_quota tree cut adj ori
  intro x hx U A tour sub size wide
  have := cap x hx
  exact small.elementary (lt x hx) (singleton_subset_iff.mpr (cut (adj x hx)).inside)
    U A tour sub size (by omega)

end SumnerCut
end

section
open Finset SimpleGraph
open scoped Classical

namespace SumnerCut

variable {W V : Type}
variable {D : W → W → Prop} {R : V → V → Prop}
variable {S : Finset W} {top : W} {U : Finset V}
variable {T : SimpleGraph W} {B : W → W → Finset W}

noncomputable def outLeaves (D : W → W → Prop) (S : Finset W) :=
  S.filter fun x => ¬ ∃ y ∈ S, D x y

structure Outward (D : W → W → Prop) (S : Finset W) (top : W) : Prop where
  root : top ∈ S
  incoming : ∀ y ∈ S, y ≠ top → ∃ x ∈ S, D x y

variable [Fintype W] (tree : T.IsTree)
  (orient : ∀ ⦃x y⦄, D x y → T.Adj x y ∧ ¬D y x)
  (out : Outward D S top)

include tree orient out

theorem Outward.root_side (cut : Branches T B)
    {x y : W} (hx : x ∈ S) (d : D x y) : top ∈ B y x := by
  have go : ∀ n : ℕ, ∀ x y, x ∈ S → D x y → (B y x).card ≤ n → top ∈ B y x := by
    intro n
    induction n with
    | zero =>
      intro x y _ xy h
      have pos := card_pos.mpr (show (B y x).Nonempty from
        ⟨x,(cut (orient xy).1.symm).inside⟩)
      omega
    | succ n ih =>
      intro x y xs xy h
      by_cases e : x = top
      · rw [←e]
        exact (cut (orient xy).1.symm).inside
      obtain ⟨z,zs,zx⟩ := out.incoming x xs e
      have ne : z ≠ y := by rintro rfl; exact (orient xy).2 zx
      have sub := child_smaller tree cut (orient xy).1.symm (orient zx).1.symm ne
      have lt := card_lt_card sub
      exact sub.1 (ih z x zs zx (by omega))
  exact go _ x y hx d le_rfl

theorem Outward.parent :
    ∃ (parent : W → W) (rank : W → ℕ),
      Arborescence.Rooted S top parent rank ∧
      ∀ x ∈ S, ∀ y ∈ S, D x y ↔ y ≠ top ∧ parent y = x := by
  obtain ⟨B,cut⟩ := exists_branches tree
  have choose : ∀ y : W, ∃ x : W, y ∈ S → y ≠ top → x ∈ S ∧ D x y := by
    intro y
    by_cases h : y ∈ S ∧ y ≠ top
    · obtain ⟨x,xs,d⟩ := out.incoming y h.1 h.2
      exact ⟨x,fun _ _ => ⟨xs,d⟩⟩
    · exact ⟨top,fun ys ne => (h ⟨ys,ne⟩).elim⟩
  let parent := fun y => Classical.choose (choose y)
  have par : ∀ y ∈ S, y ≠ top → parent y ∈ S ∧ D (parent y) y :=
    fun y => Classical.choose_spec (choose y)
  let rank := fun y => if y = top then 0 else (B y (parent y)).card
  refine ⟨parent,rank,⟨out.root,fun y ys ne => (par y ys ne).1,?_⟩,?_⟩
  · intro y ys ne
    obtain ⟨ps,py⟩ := par y ys ne
    by_cases e : parent y = top
    · have pos := card_pos.mpr (show (B y (parent y)).Nonempty from
        ⟨_,(cut (orient py).1.symm).inside⟩)
      simp only [rank,if_neg ne,if_pos e]
      exact pos
    obtain ⟨_,qp⟩ := par _ ps e
    have qne : parent (parent y) ≠ y := by
      intro he
      rw [he] at qp
      exact (orient py).2 qp
    have sub := child_smaller tree cut (orient py).1.symm (orient qp).1.symm qne
    simp only [rank,if_neg ne,if_neg e]
    exact card_lt_card sub
  · intro x xs y ys
    constructor
    · intro d
      have root := Outward.root_side tree orient out cut xs d
      have ne : y ≠ top := fun e => (cut (orient d).1.symm).outside (e.symm ▸ root)
      obtain ⟨ps,py⟩ := par y ys ne
      have root' := Outward.root_side tree orient out cut ps py
      refine ⟨ne,?_⟩
      by_contra h
      exact disjoint_left.mp (separate tree cut (orient py).1.symm (orient d).1.symm h)
        root' root
    · rintro ⟨ne,rfl⟩
      exact (par y ys ne).2

variable [DecidableEq V] [DecidableRel R] (tour : Tournament R U)
include tour

theorem Outward.plant (p : W) (hp : p ∈ S) (hne : U.Nonempty)
    (size : S.card + (outLeaves D S).card ≤ U.card+1) :
    ∃ f : W → V, CopyOn D R S f ∧ S.image f ⊆ U ∧
      (D top p → U.card-2 ≤ 2*(wins R U (f p)).card) := by
  obtain ⟨parent,rank,rooted,edge⟩ := Outward.parent tree orient out
  have leaves : outLeaves D S = S.filter (Arborescence.Terminal S top parent) := by
    ext x
    simp only [outLeaves,mem_filter,Arborescence.Terminal]
    by_cases hx : x ∈ S
    · simp only [hx,true_and]
      exact not_congr (exists_congr fun y =>
        and_congr_right fun hy => edge x hx y hy)
    · simp [hx]
  rw [leaves] at size
  have tot : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → R x y ∨ R y x := by
    intro x hx y hy ne
    exact or_iff_not_imp_left.mpr ((tour.arc hy hx ne.symm).mpr)
  obtain ⟨f,im,inj,adj,second⟩ := Arborescence.plant rooted R U p hp tot hne size
  refine ⟨f,⟨inj,?_⟩,im,?_⟩
  · intro x y hx hy d
    obtain ⟨ne,rfl⟩ := (edge x hx y hy).mp d
    exact adj y hy ne
  · intro d
    obtain ⟨ne,eq⟩ := (edge top out.root p hp).mp d
    exact second ne eq

theorem Outward.dross_havet (hne : U.Nonempty)
    (size : S.card + (outLeaves D S).card ≤ U.card+1) :
    Fits D R S U := by
  obtain ⟨f,c,im,_⟩ := Outward.plant tree orient out tour top out.root hne size
  exact ⟨f,c,im⟩

omit out in
theorem dross_havet_inward (h : Outward (flip D) S top) (hne : U.Nonempty)
    (size : S.card + (outLeaves (flip D) S).card ≤ U.card+1) :
    Fits D R S U := by
  have orient' : ∀ ⦃x y⦄, flip D x y → T.Adj x y ∧ ¬flip D y x :=
    fun _ _ d => ⟨(orient d).1.symm,(orient d).2⟩
  obtain ⟨f,c,im⟩ := Outward.dross_havet tree orient' h tour.reverse hne size
  exact ⟨f,c.reverse,im⟩

end SumnerCut
end

section
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut

variable {W : Type}

noncomputable def reach (D : W → W → Prop) (S : Finset W) (top : W) :=
  S.filter (Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ D x y) top)

noncomputable def missed (D : W → W → Prop) (S : Finset W) (top : W) :=
  S \ (reach D S top ∪ reach (flip D) S top)

noncomputable def reachQuota (D : W → W → Prop) (S : Finset W) (top : W) :=
  (outLeaves D (reach D S top)).card + (outLeaves (flip D) (reach (flip D) S top)).card
  - (missed D S top).card - 2

variable {D : W → W → Prop} {S : Finset W} {top x y : W}

theorem reach_root (h : top ∈ S) : top ∈ reach D S top :=
  mem_filter.mpr ⟨h,.refl⟩

theorem reach_subset : reach D S top ⊆ S := filter_subset _ _

theorem reach_step (hx : x ∈ reach D S top) (hy : y ∈ S) (d : D x y) :
    y ∈ reach D S top :=
  mem_filter.mpr ⟨hy,(mem_filter.mp hx).2.tail ⟨reach_subset hx,hy,d⟩⟩

theorem reach_outward (h : top ∈ S) : Outward D (reach D S top) top := by
  refine ⟨reach_root h,?_⟩
  intro y hy hne
  cases (mem_filter.mp hy).2 with
  | refl => exact (hne rfl).elim
  | tail p e => exact ⟨_,mem_filter.mpr ⟨e.1,p⟩,e.2.2⟩

theorem reach_induction {P : W → Prop} (base : P top)
    (step : ∀ u v, u ∈ reach D S top → v ∈ reach D S top → D u v → P u → P v)
    (hx : x ∈ reach D S top) : P x := by
  have p := (mem_filter.mp hx).2
  clear hx
  induction p with
  | refl => exact base
  | tail p e ih =>
    exact step _ _ (mem_filter.mpr ⟨e.1,p⟩) (mem_filter.mpr ⟨e.2.1,p.tail e⟩) e.2.2 ih

theorem reach_mono {A : Finset W} (h : top ∈ S) (sub : S ⊆ A) :
    reach D S top ⊆ reach D A top := by
  intro x hx
  exact reach_induction (P := fun x => x ∈ reach D A top) (reach_root (sub h))
    (fun _ _ _ hv d u => reach_step u (sub (reach_subset hv)) d) hx

theorem outLeaves_subset : outLeaves D S ⊆ S := filter_subset _ _

theorem outLeaves_reach (hx : x ∈ reach D S top) :
    x ∈ outLeaves D (reach D S top) ↔ ¬∃ y ∈ S, D x y := by
  rw [outLeaves,mem_filter,and_iff_right hx]
  apply not_congr
  constructor
  · rintro ⟨y,hy,d⟩
    exact ⟨y,reach_subset hy,d⟩
  · rintro ⟨y,hy,d⟩
    exact ⟨y,reach_step hx hy d,d⟩

theorem missed_reverse : missed (flip D) S top = missed D S top := by
  unfold missed
  rw [union_comm]
  rfl

theorem reachQuota_reverse : reachQuota (flip D) S top = reachQuota D S top := by
  unfold reachQuota
  rw [missed_reverse,add_comm]
  rfl

end SumnerCut
end

section
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut
variable {W V : Type} [DecidableEq W] [DecidableEq V] [Fintype W]
  {T : SimpleGraph W} {B : W → W → Finset W}
  {D : W → W → Prop} {R : V → V → Prop} {n : ℕ}
  {S C : Finset W} {top : W} {U A : Finset V}

theorem reaches_meet (tree : T.IsTree) (cut : Branches T B) (ori : Arcs T D)
    (base : top ∈ S) :
    reach D S top ∩ reach (flip D) S top = {top} := by
  ext x
  rw [mem_inter, mem_singleton]
  refine ⟨fun ⟨ho,hi⟩ => ?_,by rintro rfl; exact ⟨reach_root base,reach_root base⟩⟩
  by_contra ne
  obtain ⟨z,hz,zx⟩ := (reach_outward base).incoming x ho ne
  have dir : ∀ ⦃u v⦄, D u v → T.Adj u v ∧ ¬D v u := fun _ _ a => ⟨ori.edge a,ori.no a⟩
  have root := Outward.root_side tree dir (reach_outward base) cut hz zx
  have away : ∀ y ∈ reach (flip D) S top, y ∈ B x z := by
    intro y hy
    apply reach_induction (P:=fun t => t ∈ B x z) root _ hy
    intro a b _ _ ba ha
    by_contra hb
    obtain ⟨rfl,rfl⟩ := (cut (ori.edge zx).symm).cross ha hb (ori.edge ba).symm
    exact ori.no zx ba
  exact (cut (ori.edge zx).symm).outside (away x hi)

omit [Fintype W] in
theorem reach_away (cut : Branches T B) (ori : Arcs T D) {x y : W}
    (xy : D x y) (hy : y ∈ reach D S top) (hx : x ∉ reach D S top) :
    Disjoint (reach D S top) (B y x) := by
  have c := cut (ori.edge xy).symm
  have ht : top ∉ B y x := by
    intro hit
    apply c.outside
    apply reach_induction (P:=fun z => z ∈ B y x) hit _ hy
    intro i j hi _ ij ii
    by_contra jj
    exact hx ((c.cross ii jj (ori.edge ij)).1 ▸ hi)
  refine disjoint_left.mpr fun z hz => ?_
  apply reach_induction (P:=fun t => t ∉ B y x) ht _ hz
  intro i j _ hj ij ii jj
  exact hx ((c.cross jj ii (ori.edge ij).symm).1 ▸ hj)

theorem restore [DecidableRel R] (ori : Arcs T D) (cut : Branches T B)
    (ih : Smaller n D R) (small : S.card < n)
    (tour : Tournament R U) (big : n + S.card ≤ U.card + 2)
    {g : W → V} (cg : CopyOn D R C g) (inside : C.image g ⊆ U)
    (sub : C ⊆ S) (closed : ∀ y ∈ C, ∀ x ∈ S, D y x → x ∈ C)
    (attach : ∀ y ∈ C, ∀ x ∈ S, x ∉ C → D x y →
       Disjoint C (B y x) ∧ ∃ p, Quota n D R (S ∩ B y x) {x} p ∧
          S.card + p ≤ (wins (flip R) U (g y)).card + 1) :
    ∃ f, CopyOn D R S f ∧ S.image f ⊆ U ∧ ∀ y ∈ C, f y = g y := by
  classical
  let ok := fun F : Finset W => C ⊆ F ∧ F ⊆ S ∧
    (∀ z ∈ F, ∀ w ∈ S, w ∉ F → T.Adj z w → z ∈ C) ∧
    ∃ f, CopyOn D R F f ∧ F.image f ⊆ U ∧ ∀ y ∈ C, f y = g y
  have start : ok C := ⟨Subset.rfl,sub,fun _ h _ _ _ _ => h,g,cg,inside,fun _ _ => rfl⟩
  obtain ⟨F,hF,maxF⟩ := exists_max_image ((S.powerset).filter ok) card
    ⟨C,mem_filter.mpr ⟨mem_powerset.mpr sub,start⟩⟩
  obtain ⟨cf,fs,bound,f,hf,fu,eq⟩ := (mem_filter.mp hF).2
  have addPiece {E : Finset W} (he : ok E) {k0 : W → V} (copy : CopyOn D R E k0)
      (inu : E.image k0 ⊆ U) (fix : ∀ y ∈ C, k0 y = g y) (P : Finset W) (ps : P ⊆ S) (dis : Disjoint E P)
      (wall : ∀ z ∈ P, ∀ w ∈ S, w ∉ P → T.Adj z w → w ∈ E)
      (l : W → V) (cl : CopyOn D R P l) (lu : P.image l ⊆ U \ E.image k0)
      (across : ∀ z ∈ E, ∀ w ∈ P, (D z w → R (k0 z) (l w)) ∧
        (D w z → R (l w) (k0 z))) : (E ∪ P).card ≤ F.card := by
    obtain ⟨ec,es,bd,_⟩ := he
    obtain ⟨k,hk,kf,kl⟩ := copy.glue cl dis
      (disjoint_left.mpr fun _ a b => (mem_sdiff.mp (lu b)).2 a) across
    have next : ok (E ∪ P) := by
      refine ⟨ec.trans subset_union_left,union_subset es ps,?_,k,hk,?_,
        fun y hy => (kf y (ec hy)).trans (fix y hy)⟩
      · intro z hz w hw nw zw
        rcases mem_union.mp hz with hz|hz
        · exact bd z hz w hw (fun h => nw (mem_union_left _ h)) zw
        · exact (nw (mem_union_left _ (wall z hz w hw (fun h => nw (mem_union_right _ h)) zw))).elim
      · rw [image_union,image_congr kf,image_congr kl]
        exact union_subset inu (lu.trans sdiff_subset)
    exact maxF _ (mem_filter.mpr ⟨mem_powerset.mpr next.2.1,next⟩)
  have free := le_card_sdiff (F.image f) U
  rw [hf.size] at free
  by_cases link : ∃ y ∈ F, ∃ x ∈ S, x ∉ F ∧ T.Adj y x
  · obtain ⟨y,yf,x,xs,xf,yx⟩ := link
    have yc := bound y yf x xs xf yx
    have xy := (ori.dir yx.symm).mpr (fun a => xf (cf (closed y yc x xs a)))
    obtain ⟨away,p,quota,deg⟩ := attach y yc x xs (fun h => xf (cf h)) xy
    let P := S ∩ B y x
    have xp : x ∈ P := mem_inter.mpr ⟨xs,(cut yx).inside⟩
    have ps : P ⊆ S := inter_subset_left
    let E := F \ P
    have ok' : ok E := by
        refine ⟨fun v h => mem_sdiff.mpr ⟨cf h,fun m => disjoint_left.mp away h (mem_inter.mp m).2⟩,
          sdiff_subset.trans fs,?_,f,hf.restrict sdiff_subset,(image_mono f sdiff_subset).trans fu,eq⟩
        intro z hz w hw nw zw
        obtain ⟨zf,zp⟩ := mem_sdiff.mp hz
        apply bound z zf w hw _ zw
        intro wf
        have wp : w ∈ P := by by_contra e;exact nw (mem_sdiff.mpr ⟨wf,e⟩)
        have we := ((cut yx).cross (mem_inter.mp wp).2
          (fun h => zp (mem_inter.mpr ⟨fs zf,h⟩)) zw.symm).1
        exact xf (we ▸ wf)
    have dis : Disjoint E P := disjoint_left.mpr fun _ i j => (mem_sdiff.mp i).2 j
    have es : E ⊆ S := ok'.2.1
    have he := hf.restrict (show E ⊆ F from sdiff_subset)
    have eu := (image_mono f (show E ⊆ F from sdiff_subset)).trans fu
    have ye := ok'.1 yc
    have space := le_card_sdiff (E.image f) U
    rw [he.size] at space
    have total := (card_union_of_disjoint dis).symm.le.trans (card_le_card (union_subset es ps))
    rw [←eq y yc] at deg
    let L := wins (flip R) U (f y)
    have reserve := le_card_sdiff ((E.erase y).image f) L
    rw [(he.restrict (erase_subset y E)).size,card_erase_of_mem ye] at reserve
    have pos := card_pos.mpr (show E.Nonempty from ⟨y,ye⟩)
    have incl : L \ (E.erase y).image f ⊆ U \ E.image f := by
      intro v hv
      obtain ⟨vl,ne⟩ := mem_sdiff.mp hv
      refine mem_sdiff.mpr ⟨(mem_filter.mp vl).1,?_⟩
      rintro h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      by_cases e : z = y
      · subst z; exact tour.irrefl (eu (mem_image_of_mem _ ye)) (mem_filter.mp vl).2
      exact ne (mem_image_of_mem _ (mem_erase.mpr ⟨e,hz⟩))
    change S.card + p ≤ L.card + 1 at deg
    change Quota n D R P {x} p at quota
    obtain ⟨l,cl,lu,root⟩ := quota _ _ (tour.restrict sdiff_subset) incl (by omega) (by omega)
    have cross : ∀ z ∈ P, ∀ w ∈ S, w ∉ P → T.Adj z w → z=x ∧ w=y :=
      fun _ h _ j k a => (cut yx).cross (mem_inter.mp h).2 (fun m => k (mem_inter.mpr ⟨j,m⟩)) a
    have zero := addPiece ok' he eu eq P ps dis (fun z h w j k a => (cross z h w j k a).2.symm ▸ ye) l cl lu (by
      intro w hw z hz
      have e := fun a => cross z hz w (es hw) (disjoint_left.mp dis hw) a
      constructor
      · intro a
        obtain ⟨rfl,rfl⟩ := e (ori.edge a).symm
        exact (ori.no xy a).elim
      · intro a
        obtain ⟨rfl,rfl⟩ := e (ori.edge a)
        exact (mem_filter.mp (mem_sdiff.mp (root (mem_image_of_mem _ (mem_singleton_self _)))).1).2)
    have inc : F ⊆ E ∪ P := by
      intro i hi
      by_cases m : i ∈ P
      · exact mem_union_right _ m
      exact mem_union_left _ (mem_sdiff.mpr ⟨hi,m⟩)
    have same := eq_of_subset_of_card_le inc zero
    exact (xf (same.symm ▸ (show x ∈ E ∪ P from mem_union_right _ xp))).elim
  · let P := S \ F
    have ps : P ⊆ S := sdiff_subset
    have sz := card_sdiff_of_subset fs
    have le := card_le_card fs
    have no : ∀ z ∈ F, ∀ w ∈ P, ¬T.Adj z w :=
      fun z i w j a => link ⟨z,i,w,ps j,(mem_sdiff.mp j).2,a⟩
    obtain ⟨l,cl,lu⟩ := ih P _ (lt_of_le_of_lt (card_le_card ps) small)
      (tour.restrict (show U \ F.image f ⊆ U from sdiff_subset)) (by unfold P;omega)
      (fun h => card_pos.mp (by unfold P at h;omega))
    have zero := addPiece (mem_filter.mp hF).2 hf fu eq P ps (disjoint_left.mpr fun _ i j => (mem_sdiff.mp j).2 i)
      (fun z j w h k _ => by by_contra m; exact k (mem_sdiff.mpr ⟨h,m⟩)) l cl lu
      (fun z i w j => ⟨fun a => (no z i w j (ori.edge a)).elim,
      fun a => (no z i w j (ori.edge a).symm).elim⟩)
    rw [show F ∪ P = S by unfold P; exact union_sdiff_of_subset fs] at zero
    have same := eq_of_subset_of_card_le fs (by omega)
    rw [←same]
    exact ⟨f,hf,fu,eq⟩
end SumnerCut
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut
variable {W V : Type} [DecidableEq W] [DecidableEq V] [Fintype W]
  {T : SimpleGraph W} {B : W → W → Finset W}
  {D : W → W → Prop} {R : V → V → Prop} {n : ℕ}
  {S : Finset W} {top : W} {U A : Finset V}

def Cap (n : ℕ) (D : W → W → Prop) (R : V → V → Prop)
    (B : W → W → Finset W) (S : Finset W) (top : W) (e : ℕ) : Prop :=
  ∀ y ∈ reach D S top, ∀ x ∈ S, x ∉ reach D S top → D x y →
    Quota n D R (S ∩ B y x) {x} e

omit [Fintype W] in
theorem elementaryCap (ori : Arcs T D) (cut : Branches T B)
    (ih : Smaller n D R) (small : S.card < n) (v : W) :
    Cap n D R B S v (S.card - (reach D S v).card - 2) := by
  intro y hy x hx nx xy
  have h := reach_away cut ori xy hy nx
  have dis : Disjoint (reach D S v) (S ∩ B y x) := h.mono_right inter_subset_right
  have le := (card_union_of_disjoint dis).symm.le.trans
    (card_le_card (union_subset reach_subset inter_subset_left))
  have root : ({x} : Finset W) ⊆ S ∩ B y x :=
    singleton_subset_iff.mpr (mem_inter.mpr ⟨hx,(cut (ori.edge xy).symm).inside⟩)
  intro U A tour sub big many
  exact ih.elementary (by omega) root U A tour sub big (by omega)

def ready (R : V → V → Prop) [DecidableRel R] (U A : Finset V) (b e : ℕ) :=
  A.filter fun z => b+e ≤ (wins (flip R) U z).card+1

theorem plantReach [DecidableRel R] (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (ih : Smaller n D R) (small : S.card < n) (base : top ∈ S)
    (tour : Tournament R U) (sub : A ⊆ U) (big : n + S.card ≤ U.card+2)
    {e : ℕ} (cap : Cap n D R B S top e)
    (many : (reach D S top).card + (outLeaves D (reach D S top)).card ≤
      (ready R U A S.card e).card + 1)
    (pos : (ready R U A S.card e).Nonempty) :
    Roots D R S {top} U A := by
  have inc : ready R U A S.card e ⊆ A := filter_subset _ _
  have dir : ∀ ⦃u v⦄, D u v → T.Adj u v ∧ ¬D v u := fun _ _ a => ⟨ori.edge a,ori.no a⟩
  obtain ⟨g,cg,good⟩ := Outward.dross_havet tree dir (reach_outward base)
    (tour.restrict (inc.trans sub)) pos many
  obtain ⟨f,hf,fu,eq⟩ := restore ori cut ih small tour big cg (good.trans (inc.trans sub))
    reach_subset (fun _ h _ j => reach_step h j) (by
      intro y hy x hx nx xy
      exact ⟨reach_away cut ori xy hy nx,e,cap y hy x hx nx xy,
        (mem_filter.mp (good (mem_image_of_mem _ hy))).2⟩)
  refine ⟨f,hf,fu,?_⟩
  rw [image_singleton,eq top (reach_root base)]
  exact singleton_subset_iff.mpr (inc (good (mem_image_of_mem _ (reach_root base))))

omit [DecidableEq W] in
theorem terminal_pos (ori : Arcs T D) (tree : T.IsTree) (cut : Branches T B)
    (base : top ∈ S) : 0 < (outLeaves D (reach D S top)).card := by
  classical
  by_contra! empty
  have next (x) (hx : x ∈ reach D S top) : ∃ y ∈ reach D S top, D x y := by
    by_contra e
    exact (not_lt_of_ge empty) (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,e⟩⟩)
  obtain ⟨u,hu,tu⟩ := next top (reach_root base)
  have smaller : ∀ k : ℕ, ∀ x y, x ∈ reach D S top → y ∈ reach D S top → D x y →
      (B x y).card ≤ k → False := by
    intro k
    induction k with
    | zero =>
      intro x y _ _ xy le
      have h := card_pos.mpr (show (B x y).Nonempty from ⟨_,(cut (ori.edge xy)).inside⟩)
      omega
    | succ k ih =>
      intro x y _ hy xy le
      obtain ⟨z,hz,yz⟩ := next y hy
      have ne : z ≠ x := by rintro rfl;exact ori.no xy yz
      have lt := card_lt_card (child_smaller tree cut (ori.edge xy) (ori.edge yz) ne)
      exact ih y z hy hz yz (by omega)
  exact smaller _ top u (reach_root base) hu tu le_rfl

theorem quota_of_caps (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (ih : Smaller n D R) (small : S.card < n) (base : top ∈ S)
    {e f : ℕ} (plus : Cap n D R B S top e) (minus : Cap n (flip D) (flip R) B S top f)
    (budget : S.card+e+f ≤ n) :
    Quota n D R S {top} (reachQuota D S top) := by
  classical
  intro U A tour sub big many
  let L := ready R U A S.card e
  let H := ready (flip R) U A S.card f
  have cover : A ⊆ L ∪ H := by
    intro z hz
    have sum := tour.degrees (sub hz)
    apply mem_union.mpr
    by_cases h : S.card+e ≤ (wins (flip R) U z).card+1
    · exact Or.inl (mem_filter.mpr ⟨hz,h⟩)
    · have aux : S.card+f ≤ (wins R U z).card+1 := by omega
      exact Or.inr (mem_filter.mpr ⟨hz,aux⟩)
  have h := (card_le_card cover).trans (card_union_le _ _)
  have out := terminal_pos ori tree cut base
  have inn := terminal_pos ori.reverse tree cut base
  have op := card_pos.mpr (show (reach D S top).Nonempty from ⟨top,reach_root base⟩)
  have ip := card_pos.mpr (show (reach (flip D) S top).Nonempty from ⟨top,reach_root base⟩)
  have eq := card_union_add_card_inter (reach D S top) (reach (flip D) S top)
  rw [reaches_meet tree cut ori base,card_singleton] at eq
  have un := card_le_card (show reach D S top ∪ reach (flip D) S top ⊆ S from union_subset reach_subset reach_subset)
  have diff := card_sdiff_of_subset (show reach D S top ∪ reach (flip D) S top ⊆ S from
    union_subset reach_subset reach_subset)
  unfold reachQuota missed at many
  have cd : (missed D S top).card = S.card - (reach D S top ∪ reach (flip D) S top).card := by
    unfold missed
    convert diff using 1
    congr!
  unfold missed at cd
  by_cases a : (reach D S top).card + (outLeaves D (reach D S top)).card ≤ L.card+1
  · exact plantReach tree ori cut ih small base tour sub big plus a
      (show L.Nonempty from card_pos.mp (by omega))
  have b : (reach (flip D) S top).card + (outLeaves (flip D) (reach (flip D) S top)).card
      ≤ H.card+1 := by omega
  obtain ⟨g,hg,u,m⟩ := plantReach tree ori.reverse cut ih.reverse small base tour.reverse sub
    big minus b (show H.Nonempty from card_pos.mp (by omega))
  exact ⟨g,hg.reverse,u,m⟩

theorem quota_of_missed (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (ih : Smaller n D R) (base : top ∈ S) (half : 2*S.card ≤ n)
    (count : 2*S.card+(missed D S top).card ≤ n+5) :
    Quota n D R S {top} (reachQuota D S top) := by
  have pos := card_pos.mpr (show S.Nonempty from ⟨top,base⟩)
  have small : S.card < n := by omega
  apply quota_of_caps tree ori cut ih small base
    (elementaryCap ori cut ih small top) (elementaryCap ori.reverse cut ih.reverse small top)
  have eq := card_union_add_card_inter (reach D S top) (reach (flip D) S top)
  rw [reaches_meet tree cut ori base,card_singleton] at eq
  have un := card_le_card (show reach D S top ∪ reach (flip D) S top ⊆ S from union_subset reach_subset reach_subset)
  have diff := card_sdiff_of_subset (show reach D S top ∪ reach (flip D) S top ⊆ S from
    union_subset reach_subset reach_subset)
  unfold missed at count
  have cd : (missed D S top).card = S.card - (reach D S top ∪ reach (flip D) S top).card := by
    unfold missed
    convert diff using 1
    congr!
  unfold missed at cd
  omega

end SumnerCut
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut
variable {W V : Type} [DecidableEq W] [DecidableEq V] [Fintype W]
  {T : SimpleGraph W} {B : W → W → Finset W}
  {D : W → W → Prop} {R : V → V → Prop} {n : ℕ}
  {S C : Finset W} {top : W} {U A : Finset V}
noncomputable def neg (D : W → W → Prop) (S : Finset W) (v : W) :=
  S.filter fun x => x ≠ v ∧ (¬∃ y ∈ S, D y x) ∧
    ∀ a ∈ S, ∀ b ∈ S, D x a → D x b → a = b

theorem placeNeg [DecidableRel R] (ori : Arcs T D)
    (tour : Tournament R U) (sub : A ⊆ U) (base : top ∈ S)
    (deg : ∀ z ∈ A, S.card ≤ (wins (flip R) U z).card+1)
    (ih : Smaller n D R) (small : S.card < n)
    (en : 2*S.card ≤ A.card + 2*(neg D S top).card + 2)
    (pos : 0 < A.card) (big : S.card ≤ U.card) :
    Roots D R S {top} U A := by
  classical
  let C := S \ neg D S top
  have tc : top ∈ C := mem_sdiff.mpr ⟨base,fun m => (mem_filter.mp m).2.1 rfl⟩
  have count : C.card = S.card - (neg D S top).card := card_sdiff_of_subset (filter_subset _ _)
  obtain ⟨g,cg,ga⟩ := ih C A (by omega) (tour.restrict sub) (by omega) (fun _ => card_pos.mp pos)
  let ok := fun F : Finset W => C ⊆ F ∧ ∃ f, CopyOn D R F f ∧ F.image f ⊆ U ∧ C.image f ⊆ A
  have start : ok C := ⟨Subset.rfl,g,cg,ga.trans sub,ga⟩
  obtain ⟨F,hF,maxF⟩ := exists_max_image ((S.powerset).filter ok) card
    ⟨C,mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,start⟩⟩
  obtain ⟨fs,cf,f,hf,fu,fa⟩ := mem_filter.mp hF
  rw [mem_powerset] at fs
  by_cases eq : F=S
  · subst F
    exact ⟨f,hf,fu,(image_mono f (singleton_subset_iff.mpr tc)).trans fa⟩
  obtain ⟨x,xs,xf⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨fs,eq⟩)
  have sz := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fs,eq⟩)
  have nx : x ∈ neg D S top := by by_contra h;exact xf (cf (mem_sdiff.mpr ⟨xs,h⟩))
  obtain ⟨_,_,src,uniq⟩ := mem_filter.mp nx
  have choice : ∃ v ∈ U, v ∉ F.image f ∧ ∀ y ∈ F, D x y → R v (f y) := by
    by_cases e : ∃ y ∈ F, D x y
    · obtain ⟨y,yf,xy⟩ := e
      have yc : y ∈ C := mem_sdiff.mpr ⟨fs yf,fun h => (mem_filter.mp h).2.2.1 ⟨x,xs,xy⟩⟩
      have hy := fa (mem_image_of_mem f yc)
      have h := deg _ hy
      have size := (hf.restrict (erase_subset y F)).size
      rw [card_erase_of_mem yf] at size
      have fp := card_pos.mpr (show F.Nonempty from ⟨y,yf⟩)
      obtain ⟨v,hv,ne⟩ := exists_mem_notMem_of_card_lt_card
        (show ((F.erase y).image f).card < (wins (flip R) U (f y)).card by omega)
      refine ⟨v,(mem_filter.mp hv).1,?_,fun w hw xw => uniq y (fs yf) w (fs hw) xy xw ▸ (mem_filter.mp hv).2⟩
      intro m
      obtain ⟨w,hw,rfl⟩ := mem_image.mp m
      by_cases a : w=y
      · subst w;exact tour.irrefl (sub hy) (mem_filter.mp hv).2
      exact ne (mem_image_of_mem _ (mem_erase.mpr ⟨a,hw⟩))
    · obtain ⟨v,hv,ne⟩ := exists_mem_notMem_of_card_lt_card (show (F.image f).card < U.card by rw [hf.size];omega)
      exact ⟨v,hv,ne,fun y a b => (e ⟨y,a,b⟩).elim⟩
  obtain ⟨v,hv,ne,arc⟩ := choice
  have one : CopyOn D R {x} (fun _ => v) := by
    constructor
    · simp
    · intro i j a b d
      simp only [mem_singleton] at a b
      subst i;subst j;exact (ori.irr x d).elim
  obtain ⟨l,cl,lf,lv⟩ := hf.glue one (by simpa using xf) (by simpa using ne) (by
    intro z hz w hw
    rw [mem_singleton] at hw
    subst w
    exact ⟨fun h => (src ⟨z,fs hz,h⟩).elim,arc z hz⟩)
  have good : ok (F ∪ {x}) := by
    refine ⟨cf.trans subset_union_left,l,cl,?_,?_⟩
    · rw [image_union,image_congr lf,image_congr lv,image_singleton]
      exact union_subset fu (singleton_subset_iff.mpr hv)
    · rwa [image_congr (fun z hz => lf z (cf hz))]
  have h := maxF _ (mem_filter.mpr ⟨mem_powerset.mpr
    (union_subset fs (singleton_subset_iff.mpr xs)),good⟩)
  rw [card_union_of_disjoint (by simpa using xf),card_singleton] at h
  omega

theorem quota_of_neg (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (ih : Smaller n D R) (base : top ∈ S) (half : 2*S.card ≤ n)
    (en : S.card + (reach (flip D) S top).card +
       (outLeaves (flip D) (reach (flip D) S top)).card ≤
       2*(neg D S top).card + 4 + reachQuota D S top) :
    Quota n D R S {top} (reachQuota D S top) := by
  classical
  intro U A tour sub big many
  let I := reach (flip D) S top
  let e := S.card-I.card-2
  let H := ready (flip R) U A S.card e
  have sp := card_pos.mpr (show S.Nonempty from ⟨_,base⟩)
  have ip : 0 < I.card := card_pos.mpr ⟨_,reach_root base⟩
  have lp : 0 < (outLeaves (flip D) I).card := terminal_pos ori.reverse tree cut base
  have small : S.card < n := by omega
  by_cases a : I.card + (outLeaves (flip D) I).card ≤ H.card+1
  · obtain ⟨g,hg,u,m⟩ := plantReach tree ori.reverse cut ih.reverse small base tour.reverse sub
      big (elementaryCap ori.reverse cut ih.reverse small top) a
      (show H.Nonempty from card_pos.mp (by omega))
    exact ⟨g,hg.reverse,u,m⟩
  have hs : H ⊆ A := filter_subset _ _
  have co := card_sdiff_of_subset hs
  have good : ∀ z ∈ A \ H, S.card ≤ (wins (flip R) U z).card+1 := by
    intro z hz
    obtain ⟨za,nh⟩ := mem_sdiff.mp hz
    have l : ¬ S.card+e ≤ (wins R U z).card+1 := fun p => nh (mem_filter.mpr ⟨za,p⟩)
    have sum := tour.degrees (sub za)
    unfold e at l
    omega
  change S.card + I.card + (outLeaves (flip D) I).card ≤ _ at en
  have np : 0 < (A \ H).card := by
    by_contra! no
    have le := card_le_card (show I ⊆ S from reach_subset)
    have ll := card_le_card (show outLeaves (flip D) I ⊆ I from outLeaves_subset)
    have ha : A ⊆ H := by
      intro z hz
      by_contra nh
      exact (not_lt_of_ge no) (card_pos.mpr ⟨z,mem_sdiff.mpr ⟨hz,nh⟩⟩)
    have cap : Cap n (flip D) (flip R) B S top e := elementaryCap ori.reverse cut ih.reverse small top
    have leNeg : (neg D S top).card ≤ S.card :=
      card_le_card (filter_subset _ _)
    have low : S.card ≤ I.card + (outLeaves (flip D) I).card - 2 := by omega
    have lob := card_le_card (show outLeaves D (reach D S top) ⊆ reach D S top from outLeaves_subset)
    have pob := terminal_pos ori tree cut base
    have eq := card_union_add_card_inter (reach D S top) I
    rw [reaches_meet tree cut ori base,card_singleton] at eq
    have diff := card_sdiff_of_subset (show reach D S top ∪ I ⊆ S from union_subset reach_subset reach_subset)
    have cd : (missed D S top).card = S.card - (reach D S top ∪ I).card := by
      unfold missed
      convert diff using 1
      congr!
    unfold reachQuota at many
    dsimp [I] at *
    omega
  obtain ⟨g,hg,u,m⟩ := placeNeg ori tour (sdiff_subset.trans sub) base good ih small
    (by omega) np (by omega)
  exact ⟨g,hg,u,m.trans sdiff_subset⟩

theorem quota_of_source (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (ih : Smaller n D R) (base : top ∈ S) (half : 2*S.card ≤ n)
    (src : ∀ y ∈ S, ¬ D y top)
    (en : S.card ≤ 2*(neg D S top).card + 2) :
    Quota n D R S {top} (reachQuota D S top) := by
  have h : reach (flip D) S top ⊆ ({top} : Finset W) := by
    intro x hx
    exact reach_induction (P := fun x => x ∈ ({top} : Finset W)) (mem_singleton_self _)
      (fun y z _ hz d hy => by rw [mem_singleton] at hy;subst y;exact (src z (reach_subset hz) d).elim) hx
  have a := card_le_card h
  rw [card_singleton] at a
  have l := card_le_card (show outLeaves (flip D) (reach (flip D) S top) ⊆ reach (flip D) S top from outLeaves_subset)
  exact quota_of_neg tree ori cut ih base half (by omega)
end SumnerCut
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut
variable {W V : Type} [DecidableEq W] [DecidableEq V] [Fintype W]
  {T : SimpleGraph W} {B : W → W → Finset W}
  {D : W → W → Prop} {R : V → V → Prop} {n : ℕ}
  {S C : Finset W} {top : W} {U A : Finset V}
omit [Fintype W] [DecidableEq W] in
theorem missed_sub : missed D S top ⊆ S := sdiff_subset

theorem short_side (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (ih : Smaller n D R) (base : top ∈ S) (half : 2*S.card ≤ n)
    (range : 3*S.card ≤ n+8)
    (o : (reach D S top).card ≤ 2) (i : (reach (flip D) S top).card = 1) :
    Quota n D R S {top} (reachQuota D S top) := by
  have sp := card_pos.mpr (show S.Nonempty from ⟨_,base⟩)
  classical
  have small : S.card < n := by omega
  have ri : reach (flip D) S top = {top} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr (reach_root base)) (by rw [card_singleton,i])).symm
  have src : ∀ y ∈ S, ¬D y top := by
    intro y hy d
    have h : y ∈ reach (flip D) S top := reach_step (reach_root base) hy d
    rw [ri,mem_singleton] at h
    subst y;exact ori.irr _ d
  by_cases en : S.card ≤ 2*(neg D S top).card+2
  · exact quota_of_source tree ori cut ih base half src en
  by_cases tiny : S.card ≤ 7
  · by_cases a : (reach D S top).card = 1
    · have plus : Cap n D R B S top 0 := by
        intro y hy x hx _ xy
        have e : reach D S top = {top} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.mpr (reach_root base)) (by rw [card_singleton,a])).symm
        rw [e,mem_singleton] at hy
        subst y;exact (src x hx xy).elim
      exact quota_of_caps tree ori cut ih small base plus
        (elementaryCap ori.reverse cut ih.reverse small top) (by omega)
    have op := card_pos.mpr (show (reach D S top).Nonempty from ⟨_,reach_root base⟩)
    exact quota_of_caps tree ori cut ih small base (elementaryCap ori cut ih small top)
      (elementaryCap ori.reverse cut ih.reverse small top) (by omega)
  have minus : Cap n (flip D) (flip R) B S top (S.card-4) := by
    intro y hy x hx nx xy
    rw [ri,mem_singleton] at hy
    subst y
    change D top x at xy
    have xt := (ori.edge xy).ne.symm
    let X := S ∩ B top x
    have c := cut (ori.edge xy)
    have xx : x ∈ X := mem_inter.mpr ⟨hx,c.inside⟩
    have sub : X ⊆ S.erase top := fun z hz => mem_erase.mpr
      ⟨by rintro rfl;exact c.outside (mem_inter.mp hz).2,(mem_inter.mp hz).1⟩
    have sz := card_le_card sub
    rw [card_erase_of_mem base] at sz
    have m := card_le_card (show missed D X x ⊆ X from missed_sub)
    have q := quota_of_missed tree ori cut ih xx (by omega) (by omega)
    have ro : reach D S top = insert x {top} := by
      refine (eq_of_subset_of_card_le (insert_subset (reach_step (reach_root base) hx xy)
        (singleton_subset_iff.mpr (reach_root base))) ?_).symm
      simpa [xt] using o
    have sx : ∀ z ∈ X, ¬D x z := by
      intro z hz xz
      have l := reach_step (reach_step (reach_root base) hx xy) (mem_inter.mp hz).1 xz
      rw [ro,mem_insert,mem_singleton] at l
      rcases l with rfl|rfl
      · exact ori.irr _ xz
      · exact ori.no xy xz
    have ou : reach D X x ⊆ ({x} : Finset W) := by
      intro z hz
      exact reach_induction (P := fun z => z ∈ ({x} : Finset W)) (mem_singleton_self _)
        (fun u v _ hv d hu => by rw [mem_singleton] at hu;subst u;exact (sx v (reach_subset hv) d).elim) hz
    have ol := card_le_card (outLeaves_subset.trans ou : outLeaves D (reach D X x) ⊆ _)
    rw [card_singleton] at ol
    let L := outLeaves (flip D) (reach (flip D) X x)
    have ls : L ⊆ X := outLeaves_subset.trans reach_subset
    have bound : L.card ≤ S.card - 3 := by
      by_contra large
      have xl : x ∉ L := by
        intro l
        have a := (outLeaves_reach (D := flip D) (reach_root xx)).mp l
        have b : reach (flip D) X x ⊆ ({x} : Finset W) := by
          intro z hz
          exact reach_induction (P := fun z => z ∈ ({x} : Finset W)) (mem_singleton_self _)
            (fun u v _ hv d hu => by rw [mem_singleton] at hu;subst u;exact (a ⟨v,reach_subset hv,d⟩).elim) hz
        have le := card_le_card (show L ⊆ {x} from outLeaves_subset.trans b)
        rw [card_singleton] at le
        omega
      have eq : L = X.erase x := eq_of_subset_of_card_le
        (fun z hz => mem_erase.mpr ⟨by rintro rfl;exact xl hz,ls hz⟩)
        (by rw [card_erase_of_mem xx];omega)
      have le : L ⊆ neg D S top := by
        intro z hz
        have zX := ls hz
        have ne : z ≠ x := by rintro rfl;exact xl hz
        have nb (w) (hw : w ∈ S) (d : T.Adj z w) : w ∈ X := by
          refine mem_inter.mpr ⟨hw,?_⟩
          by_contra out
          exact ne (c.cross (mem_inter.mp zX).2 out d).1
        have single (w) (hw : w ∈ S) (d : D z w) : w=x := by
          by_contra neq
          have wl : w ∈ L := eq.symm ▸ mem_erase.mpr ⟨neq,nb w hw (ori.edge d)⟩
          exact (outLeaves_reach (D := flip D) (outLeaves_subset wl)).mp wl ⟨z,zX,d⟩
        exact mem_filter.mpr ⟨(mem_inter.mp zX).1,(mem_erase.mp (sub zX)).1,
          fun ⟨w,hw,d⟩ => (outLeaves_reach (D := flip D) (outLeaves_subset hz)).mp hz
            ⟨w,nb w hw (ori.edge d).symm,d⟩,
          fun a ha b hb da db => (single a ha da).trans (single b hb db).symm⟩
      have l := card_le_card le
      omega
    have val : reachQuota D X x ≤ S.card - 4 := by
      unfold reachQuota
      unfold L at bound
      omega
    intro U A tour sub big many
    exact q.reverse U A tour sub big (by change X.card + _ ≤ _ at many;omega)
  by_cases a : (reach D S top).card < 2
  · have plus : Cap n D R B S top 0 := by
      intro y hy x hx _ xy
      have e : reach D S top = {top} :=
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr (reach_root base)) (by rw [card_singleton];omega)).symm
      rw [e,mem_singleton] at hy
      subst y;exact (src x hx xy).elim
    exact quota_of_caps tree ori cut ih small base plus minus (by omega)
  exact quota_of_caps tree ori cut ih small base (elementaryCap ori cut ih small top) minus (by omega)

theorem quota_range (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (ih : Smaller n D R) (base : top ∈ S) (half : 2*S.card ≤ n)
    (range : 3*S.card ≤ n+8) :
    Quota n D R S {top} (reachQuota D S top) := by
  have sp := card_pos.mpr (show S.Nonempty from ⟨_,base⟩)
  have op := card_pos.mpr (show (reach D S top).Nonempty from ⟨_,reach_root base⟩)
  have ip := card_pos.mpr (show (reach (flip D) S top).Nonempty from ⟨_,reach_root base⟩)
  by_cases a : 4 ≤ (reach D S top).card + (reach (flip D) S top).card
  · have small : S.card < n := by omega
    exact quota_of_caps tree ori cut ih small base (elementaryCap ori cut ih small top)
      (elementaryCap ori.reverse cut ih.reverse small top) (by omega)
  by_cases b : (reach (flip D) S top).card = 1
  · exact short_side tree ori cut ih base half range (by omega) b
  have h := short_side tree ori.reverse cut ih.reverse base half range (by omega)
    (show (reach D S top).card = 1 by omega)
  rw [reachQuota_reverse] at h
  exact h.reverse
end SumnerCut
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut
variable {W V : Type} [DecidableEq W] [DecidableEq V] [Fintype W]
  {T : SimpleGraph W} {B : W → W → Finset W}
  {D : W → W → Prop} {R : V → V → Prop} {n : ℕ}
  {S C : Finset W} {top : W} {U A : Finset V}

noncomputable def spanR (D : W → W → Prop) (S : Finset W) (v : W) :=
  reach D S v ∪ reach (flip D) S v
omit [Fintype W] in
theorem span_sub : spanR D S top ⊆ S := union_subset reach_subset reach_subset

theorem span_bound (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (base : top ∈ S) :
    reachQuota D S top ≤ (spanR D S top).card := by
  have eq := card_union_add_card_inter (reach D S top) (reach (flip D) S top)
  rw [reaches_meet tree cut ori base,card_singleton] at eq
  have a := card_le_card (show outLeaves D (reach D S top) ⊆ reach D S top from outLeaves_subset)
  have b := card_le_card (show outLeaves (flip D) (reach (flip D) S top) ⊆ reach (flip D) S top from outLeaves_subset)
  unfold spanR reachQuota
  omega

structure Gate (D : W → W → Prop) (S : Finset W) (v y u : W) : Prop where
  parent : y ∈ reach (flip D) S v
  mem : u ∈ S
  outside : u ∉ reach (flip D) S v
  edge : D y u

variable {y u z w : W}
omit [Fintype W] in
theorem Gate.avoid (g : Gate D S top y u) (ori : Arcs T D) (cut : Branches T B) :
    Disjoint (reach (flip D) S top) (B y u) :=
  reach_away cut ori.reverse g.edge g.parent g.outside

theorem Gate.enter (g : Gate D S top y u) (tree : T.IsTree) (ori : Arcs T D)
    (cut : Branches T B) (base : top ∈ S)
    (zo : z ∈ reach D S top) (zx : z ∈ B y u) :
    y = top ∧ z ∈ reach D (S ∩ B y u) u := by
  have start := disjoint_left.mp (g.avoid ori cut) (reach_root base)
  have c := cut (ori.edge g.edge)
  revert zx
  apply reach_induction (P := fun t => t ∈ B y u → y = top ∧ t ∈ reach D (S ∩ B y u) u)
    (fun h => (start h).elim) _ zo
  intro a b ha hb d ih bx
  have bx' := mem_inter.mpr ⟨reach_subset hb,bx⟩
  by_cases ax : a ∈ B y u
  · exact ⟨(ih ax).1,reach_step (ih ax).2 bx' d⟩
  obtain ⟨rfl,rfl⟩ := c.cross bx ax (ori.edge d).symm
  have t := mem_inter.mpr ⟨ha,g.parent⟩
  rw [reaches_meet tree cut ori base,mem_singleton] at t
  exact ⟨t,reach_root bx'⟩

theorem Gate.nested (g : Gate D S top y u) (h : Gate (flip D) S top z w)
    (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B) (base : top ∈ S)
    {t : W} (tx : t ∈ spanR D (S ∩ B y u) u) (ty : t ∈ B z w)
    (zx : z ∈ B y u) : y=top ∧ z=u := by
  obtain ⟨eq,zo⟩ := g.enter tree ori cut base h.parent zx
  have c := cut (ori.edge g.edge)
  have ux := mem_inter.mpr ⟨g.mem,c.inside⟩
  have uo : u ∈ reach D S top := reach_step (eq.symm ▸ reach_root base) g.mem g.edge
  have away : Disjoint (reach D S top) (B z w) := h.avoid ori.reverse cut
  rcases mem_union.mp tx with a|a
  · have to' : t ∈ reach D S top := reach_induction (P := fun l => l ∈ reach D S top)
      uo (fun _ _ _ hl d p => reach_step p (mem_inter.mp (reach_subset hl)).1 d) a
    exact (disjoint_left.mp away to' ty).elim
  have zi : z ∈ reach (flip D) (S ∩ B y u) u := by
    by_contra bad
    apply disjoint_left.mp (show Disjoint (reach (flip D) (S ∩ B y u) u) (B z w) from ?_) a ty
    apply Finset.disjoint_left.mpr
    intro l hl
    apply reach_induction (P := fun k => k ∉ B z w) (disjoint_left.mp away uo) _ hl
    intro i j hi _ d ih jl
    have e := ((cut (ori.edge h.edge).symm).cross jl ih (ori.edge d)).2
    exact bad (e ▸ hi)
  have m := mem_inter.mpr ⟨zo,zi⟩
  rw [reaches_meet tree cut ori ux,mem_singleton] at m
  exact ⟨eq,m⟩

theorem fork_at_root (g : Gate D S top y u) (h : Gate (flip D) S top z w)
    (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B) (base : top ∈ S)
    (large : S.card < reachQuota D (S ∩ B y u) u + reachQuota (flip D) (S ∩ B z w) w) :
    (y=top ∧ z=u) ∨ (z=top ∧ y=w) := by
  have c := cut (ori.edge g.edge)
  have d := cut (ori.edge h.edge).symm
  have a := span_bound tree ori cut (mem_inter.mpr ⟨g.mem,c.inside⟩)
  have b := span_bound tree ori.reverse cut (mem_inter.mpr ⟨h.mem,d.inside⟩)
  obtain ⟨t,tx,ty⟩ : ∃ t ∈ spanR D (S ∩ B y u) u, t ∈ spanR (flip D) (S ∩ B z w) w := by
    by_contra! dis
    have le := card_le_card (union_subset
      (show spanR D (S ∩ B y u) u ⊆ S from span_sub.trans inter_subset_left)
      (show spanR (flip D) (S ∩ B z w) w ⊆ S from span_sub.trans inter_subset_left))
    rw [card_union_of_disjoint (disjoint_left.mpr dis)] at le
    omega
  have x := (mem_inter.mp (span_sub tx)).2
  have l := (mem_inter.mp (span_sub ty)).2
  by_cases zx : z ∈ B y u
  · exact Or.inl (g.nested h tree ori cut base tx l zx)
  by_cases yl : y ∈ B z w
  · exact Or.inr (h.nested g tree ori.reverse cut base ty x yl)
  have no : ¬ (t ∈ B y u ∧ t ∈ B z w) := by
    apply propagate tree (P:=fun k => ¬(k ∈ B y u ∧ k ∈ B z w))
      (a:=y) (fun m => c.outside m.1) _ t
    intro i j ne adj m
    by_cases ix : i ∈ B y u
    · have il : i ∉ B z w := fun e => ne ⟨ix,e⟩
      exact zx ((d.cross m.2 il adj.symm).2 ▸ ix)
    obtain ⟨ju,iy⟩ := c.cross m.1 ix adj.symm
    have il : i ∉ B z w := iy.symm ▸ yl
    obtain ⟨jw,iz⟩ := d.cross m.2 il adj.symm
    have yw : y=z := iy.symm.trans iz
    have uw : u=w := ju.symm.trans jw
    apply ori.no g.edge;rw [yw,uw];exact h.edge
  exact (no ⟨x,l⟩).elim
end SumnerCut
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut
variable {W V : Type} [DecidableEq W] [DecidableEq V] [Fintype W]
  {T : SimpleGraph W} {B : W → W → Finset W}
  {D : W → W → Prop} {R : V → V → Prop} {n : ℕ}
  {S C : Finset W} {top : W} {U A : Finset V}

def Peak (D : W → W → Prop) (B : W → W → Finset W) (S : Finset W) (v : W) (p : ℕ) :=
  ∀ y u, Gate D S v y u → reachQuota D (S ∩ B y u) u ≤ p

theorem peak_exists (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (S : Finset W) (v : W) :
    ∃ p ≤ S.card, Peak D B S v p ∧
      (p=0 ∨ ∃ y u, Gate D S v y u ∧ p=reachQuota D (S ∩ B y u) u) := by
  classical
  let F := (univ : Finset (W × W)).filter fun t => Gate D S v t.1 t.2
  let f := fun t : W × W => reachQuota D (S ∩ B t.1 t.2) t.2
  by_cases n : F.Nonempty
  · obtain ⟨⟨y,u⟩,m,maxi⟩ := exists_max_image F f n
    have g : Gate D S v y u := (mem_filter.mp m).2
    refine ⟨f (y,u),?_,fun i j h => maxi (i,j) (mem_filter.mpr ⟨mem_univ _,h⟩),Or.inr ⟨y,u,g,rfl⟩⟩
    exact (span_bound tree ori cut (mem_inter.mpr ⟨g.mem,(cut (ori.edge g.edge)).inside⟩)).trans
      (card_le_card (span_sub.trans inter_subset_left))
  exact ⟨0,Nat.zero_le _,fun i j h => (n ⟨(i,j),mem_filter.mpr ⟨mem_univ _,h⟩⟩).elim,Or.inl rfl⟩

def Prior (n : ℕ) (D : W → W → Prop) (R : V → V → Prop) (S : Finset W) :=
  ∀ X : Finset W, X.card < S.card → ∀ x ∈ X, Quota n D R X {x} (reachQuota D X x)

omit [DecidableEq W] [Fintype W] in
theorem Prior.rev (h : Prior n D R S) : Prior n (flip D) (flip R) S := by
  intro X lt x hx
  rw [reachQuota_reverse]
  exact (h X lt x hx).reverse

omit [Fintype W] in
theorem Peak.cap {p : ℕ} (h : Peak D B S top p) (ori : Arcs T D) (cut : Branches T B)
    (base : top ∈ S) (prior : Prior n D R S) : Cap n (flip D) (flip R) B S top p := by
  intro y hy u hu nu uy
  have g : Gate D S top y u := ⟨hy,hu,nu,uy⟩
  have lt : (S ∩ B y u).card < S.card := by
    apply card_lt_card
    exact ⟨inter_subset_left,fun sub => disjoint_left.mp (g.avoid ori cut)
      (reach_root base) (mem_inter.mp (sub base)).2⟩
  have q := prior _ lt u (mem_inter.mpr ⟨hu,(cut (ori.edge g.edge)).inside⟩)
  have le := h y u g
  intro U A tour sub big many
  exact q.reverse U A tour sub big (by omega)

structure Hard (n : ℕ) (D : W → W → Prop) (B : W → W → Finset W)
    (S : Finset W) (v u w : W) (p q : ℕ) : Prop where
  first : Gate D S v v u
  second : Gate (flip D) S v u w
  left : Peak D B S v p
  right : Peak (flip D) B S v q
  eqp : p = reachQuota D (S ∩ B v u) u
  eqq : q = reachQuota (flip D) (S ∩ B u w) w
  excessBound : n < S.card+p+q
  beyond : n+8 < 3*S.card
  missedMany : n+5 < 2*S.card+(missed D S v).card
  scarce : 2*(neg D S v).card + 4 + reachQuota D S v <
    S.card + (reach (flip D) S v).card + (outLeaves (flip D) (reach (flip D) S v)).card

def Finish (n : ℕ) (D : W → W → Prop) (R : V → V → Prop) (B : W → W → Finset W) :=
  ∀ (S : Finset W) (v u w : W) (p q : ℕ), v ∈ S → 2*S.card ≤ n → Prior n D R S →
    Hard n D B S v u w p q → Quota n D R S {v} (reachQuota D S v)

theorem close_side (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (ih : Smaller n D R) (base : top ∈ S) (half : 2*S.card ≤ n)
    (prior : Prior n D R S) (fin : Finish n D R B) {u w : W} {p q : ℕ}
    (g : Gate D S top top u) (h : Gate (flip D) S top u w)
    (a : Peak D B S top p) (b : Peak (flip D) B S top q)
    (x : p = reachQuota D (S ∩ B top u) u) (y : q = reachQuota (flip D) (S ∩ B u w) w)
    (excessBound : n < S.card+p+q) :
    Quota n D R S {top} (reachQuota D S top) := by
  by_cases r : 3*S.card ≤ n+8
  · exact quota_range tree ori cut ih base half r
  by_cases m : 2*S.card+(missed D S top).card ≤ n+5
  · exact quota_of_missed tree ori cut ih base half m
  by_cases l : S.card + (reach (flip D) S top).card +
       (outLeaves (flip D) (reach (flip D) S top)).card ≤
       2*(neg D S top).card + 4 + reachQuota D S top
  · exact quota_of_neg tree ori cut ih base half l
  exact fin S top u w p q base half prior ⟨g,h,a,b,x,y,excessBound,by omega,by omega,by omega⟩

theorem reduce_quota (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (ih : Smaller n D R) (fin : Finish n D R B) (rev : Finish n (flip D) (flip R) B)
    (base : top ∈ S) (half : 2*S.card ≤ n) :
    Quota n D R S {top} (reachQuota D S top) := by
  classical
  suffices aux : ∀ k : ℕ, ∀ X : Finset W, X.card = k → 2*k ≤ n → ∀ v ∈ X,
      Quota n D R X {v} (reachQuota D X v) from aux _ S rfl half top base
  intro k
  induction k using Nat.strong_induction_on with
  | h k ind =>
    intro X sz bound v hv
    have prior : Prior n D R X := fun Z lt => ind Z.card (by omega) Z rfl (by omega)
    obtain ⟨p,lp,a,ma⟩ := peak_exists tree ori cut X v
    obtain ⟨q,lq,b,mb⟩ := peak_exists tree ori.reverse cut X v
    have pos := card_pos.mpr (show X.Nonempty from ⟨_,hv⟩)
    by_cases budget : X.card+p+q ≤ n
    · exact quota_of_caps tree ori cut ih (by omega) hv (b.cap ori.reverse cut hv prior.rev)
        (a.cap ori cut hv prior) (by omega)
    obtain h|⟨y,u,g,x⟩ := ma
    · omega
    obtain h|⟨z,w,h,l⟩ := mb
    · omega
    rcases fork_at_root g h tree ori cut hv (by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact close_side tree ori cut ih hv (by omega) prior fin g h a b x l (by omega)
    · have t := close_side tree ori.reverse cut ih.reverse hv (by omega) prior.rev rev h g b a l x (by omega)
      rw [reachQuota_reverse] at t
      exact t.reverse

theorem Hard.light {u w z r : W} {p q : ℕ}
    (a : Hard n D B S top u w p q) (tree : T.IsTree) (ori : Arcs T D)
    (cut : Branches T B) (base : top ∈ S) (half : 2*S.card ≤ n)
    (g : Gate (flip D) S top z r) (ne : z ≠ u) :
    S.card + p + reachQuota (flip D) (S ∩ B z r) r ≤ n := by
  by_contra hi
  rw [a.eqp] at hi
  rcases fork_at_root a.first g tree ori cut base (by omega) with ⟨_,e⟩|⟨_,e⟩
  · exact ne e
  · exact g.outside (e ▸ reach_root base)

theorem Hard.restore_off {u w : W} {p q : ℕ}
    (a : Hard n D B S top u w p q) (tree : T.IsTree) (ori : Arcs T D)
    (cut : Branches T B) (base : top ∈ S) (half : 2*S.card ≤ n) (prior : Prior n D R S)
    [DecidableRel R] (ih : Smaller n D R) (tour : Tournament R U) (big : n+S.card ≤ U.card+2)
    {f : W → V} (cg : CopyOn D R (reach D S top) f) (inside : (reach D S top).image f ⊆ U)
    (deg : ∀ z ∈ reach D S top, z ≠ u → n ≤ (wins (flip R) U (f z)).card+1+p)
    (atU : S.card+q ≤ (wins (flip R) U (f u)).card+1) :
    ∃ l, CopyOn D R S l ∧ S.image l ⊆ U ∧ ∀ y ∈ reach D S top, l y = f y := by
  have sp := card_pos.mpr (show S.Nonempty from ⟨_,base⟩)
  apply restore ori cut ih (by omega) tour big cg inside reach_subset (fun _ h _ j => reach_step h j)
  intro z hz r hr nr d
  have g : Gate (flip D) S top z r := ⟨hz,hr,nr,d⟩
  have av := reach_away cut ori d hz nr
  have lt : (S ∩ B z r).card < S.card :=
    card_lt_card ⟨inter_subset_left,fun sub => disjoint_left.mp av (reach_root base) (mem_inter.mp (sub base)).2⟩
  refine ⟨av,_,prior _ lt r (mem_inter.mpr ⟨hr,(cut (ori.edge d).symm).inside⟩),?_⟩
  by_cases e : z=u
  · subst z
    have le := a.right _ _ g
    rw [reachQuota_reverse] at le
    omega
  have le := a.light tree ori cut base half g e
  rw [reachQuota_reverse] at le
  have l := deg z hz e
  omega
end SumnerCut
end

section
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut
variable {W V : Type} [DecidableEq W] [DecidableEq V] [Fintype W]
  {T : SimpleGraph W} {B : W → W → Finset W}
  {D : W → W → Prop} {R : V → V → Prop} {n : ℕ}
  {S C : Finset W} {top : W} {U A : Finset V}
variable {u w : W} {p q : ℕ}
theorem Hard.core (a : Hard n D B S top u w p q) (ori : Arcs T D) (cut : Branches T B)
    (base : top ∈ S) :
    top ∈ reach D S top \ B top u ∧ u ∈ reach D S top ∧
    S ∩ B top u ⊆ S ∧ S ∩ B top u ∪ (reach D S top \ B top u) ⊆ S :=
  ⟨mem_sdiff.mpr ⟨reach_root base,(cut (ori.edge a.first.edge)).outside⟩,
   reach_step (reach_root base) a.first.mem a.first.edge,inter_subset_left,
   union_subset inter_subset_left (sdiff_subset.trans reach_subset)⟩

theorem Hard.extendCore (a : Hard n D B S top u w p q) (tree : T.IsTree) (ori : Arcs T D)
    (cut : Branches T B) (base : top ∈ S) (half : 2*S.card ≤ n)
    [DecidableRel R] (ih : Smaller n D R) (tour : Tournament R U) (big : n+S.card ≤ U.card+2)
    (ec : C = S ∩ B top u ∪ (reach D S top \ B top u))
    {f : W → V} (cg : CopyOn D R C f) (inside : C.image f ⊆ U)
    (deg : ∀ z ∈ reach D S top \ B top u, n ≤ (wins (flip R) U (f z)).card+1+p)
    (mark : f top ∈ A) :
    Roots D R S {top} U A := by
  subst C
  obtain ⟨ot,_,_,cs⟩ := a.core ori cut base
  have c := cut (ori.edge a.first.edge)
  have sp := card_pos.mpr (show S.Nonempty from ⟨_,base⟩)
  have ps := (span_bound tree ori cut (mem_inter.mpr ⟨a.first.mem,c.inside⟩)).trans
    (card_le_card (span_sub.trans (Subset.refl _)))
  rw [←a.eqp] at ps
  have sub := card_le_card cs
  rw [card_union_of_disjoint (show Disjoint (S ∩ B top u) (reach D S top \ B top u)
    from Finset.disjoint_left.mpr fun _ i j => (mem_sdiff.mp j).2 (mem_inter.mp i).2)] at sub
  have step : ∀ z ∈ S ∩ B top u ∪ (reach D S top \ B top u), ∀ x ∈ S,
      x ∉ S ∩ B top u ∪ (reach D S top \ B top u) → T.Adj z x →
      z ∈ reach D S top \ B top u ∧ x ∉ reach D S top ∧ x ∉ B top u := by
    intro z hz x hx nx adj
    have nb : x ∉ B top u := fun h => nx (mem_union_left _ (mem_inter.mpr ⟨hx,h⟩))
    refine ⟨?_,fun h => nx (mem_union_right _ (mem_sdiff.mpr ⟨h,nb⟩)),nb⟩
    rcases mem_union.mp hz with h|h
    · exact (nx ((c.cross (mem_inter.mp h).2 nb adj).2.symm ▸ mem_union_right _ ot)).elim
    exact h
  obtain ⟨l,cl,lu,eq⟩ := restore ori cut ih (by omega) tour big cg inside cs (by
    intro z hz x hx d
    by_contra nx
    obtain ⟨m,k,_⟩ := step z hz x hx nx (ori.edge d)
    exact k (reach_step (mem_sdiff.mp m).1 hx d)) (by
    intro z hz x hx nx d
    obtain ⟨m,k,nb⟩ := step z hz x hx nx (ori.edge d).symm
    have av := reach_away cut ori d (mem_sdiff.mp m).1 k
    have dis : Disjoint (B top u) (B z x) := by
      apply Finset.disjoint_left.mpr
      intro t ht ht'
      apply propagate tree (P := fun r => ¬(r ∈ B top u ∧ r ∈ B z x))
        (a:=top) (fun j => c.outside j.1) _ t ⟨ht,ht'⟩
      intro i j ne adj both
      by_cases io : i ∈ B top u
      · have il : i ∉ B z x := fun e => ne ⟨io,e⟩
        exact (mem_sdiff.mp m).2 (((cut (ori.edge d).symm).cross both.2 il adj.symm).2 ▸ io)
      have e := c.cross both.1 io adj.symm
      have il : i ∉ B z x := e.2.symm ▸ disjoint_left.mp av (reach_root base)
      exact nb (((cut (ori.edge d).symm).cross both.2 il adj.symm).1 ▸ both.1)
    have ds := Finset.disjoint_union_left.mpr
      ⟨dis.mono_left (show S ∩ B top u ⊆ B top u from inter_subset_right),
       av.mono_left (show reach D S top \ B top u ⊆ reach D S top from sdiff_subset)⟩
    have le := card_le_card (union_subset cs (show S ∩ B z x ⊆ S from inter_subset_left))
    rw [card_union_of_disjoint (ds.mono_right inter_subset_right),card_union_of_disjoint
      (show Disjoint (S ∩ B top u) (reach D S top \ B top u)
        from Finset.disjoint_left.mpr fun _ i j => (mem_sdiff.mp j).2 (mem_inter.mp i).2)] at le
    have dd := deg z m
    exact ⟨ds,_,ih.elementary (by omega)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨hx,(cut (ori.edge d).symm).inside⟩)),by omega⟩)
  refine ⟨l,cl,lu,?_⟩
  rw [image_singleton,eq top (mem_union_right _ ot)]
  exact singleton_subset_iff.mpr mark
theorem keepNeg [DecidableRel R] (ori : Arcs T D)
    (tour : Tournament R U) (sub : A ⊆ U) (base : top ∈ S)
    (deg : ∀ z ∈ A, S.card ≤ (wins (flip R) U z).card+1)
    (ih : Smaller n D R) (small : S.card < n)
    (en : 2*S.card ≤ A.card + 2*(neg D S top).card + 2)
    (pos : 0 < A.card) (big : S.card ≤ U.card) :
    Roots D R S (S \ neg D S top) U A := by
  classical
  let C := S \ neg D S top
  have tc : top ∈ C := mem_sdiff.mpr ⟨base,fun m => (mem_filter.mp m).2.1 rfl⟩
  have count : C.card = S.card - (neg D S top).card := card_sdiff_of_subset (filter_subset _ _)
  obtain ⟨g,cg,ga⟩ := ih C A (by omega) (tour.restrict sub) (by omega) (fun _ => card_pos.mp pos)
  let ok := fun F : Finset W => C ⊆ F ∧ ∃ f, CopyOn D R F f ∧ F.image f ⊆ U ∧ C.image f ⊆ A
  have start : ok C := ⟨Subset.rfl,g,cg,ga.trans sub,ga⟩
  obtain ⟨F,hF,maxF⟩ := exists_max_image ((S.powerset).filter ok) card
    ⟨C,mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,start⟩⟩
  obtain ⟨fs,cf,f,hf,fu,fa⟩ := mem_filter.mp hF
  rw [mem_powerset] at fs
  by_cases eq : F=S
  · subst F
    exact ⟨f,hf,fu,fa⟩
  obtain ⟨x,xs,xf⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨fs,eq⟩)
  have sz := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fs,eq⟩)
  have nx : x ∈ neg D S top := by by_contra h;exact xf (cf (mem_sdiff.mpr ⟨xs,h⟩))
  obtain ⟨_,_,src,uniq⟩ := mem_filter.mp nx
  have choice : ∃ v ∈ U, v ∉ F.image f ∧ ∀ y ∈ F, D x y → R v (f y) := by
    by_cases e : ∃ y ∈ F, D x y
    · obtain ⟨y,yf,xy⟩ := e
      have yc : y ∈ C := mem_sdiff.mpr ⟨fs yf,fun h => (mem_filter.mp h).2.2.1 ⟨x,xs,xy⟩⟩
      have hy := fa (mem_image_of_mem f yc)
      have h := deg _ hy
      have size := (hf.restrict (erase_subset y F)).size
      rw [card_erase_of_mem yf] at size
      have fp := card_pos.mpr (show F.Nonempty from ⟨y,yf⟩)
      obtain ⟨v,hv,ne⟩ := exists_mem_notMem_of_card_lt_card
        (show ((F.erase y).image f).card < (wins (flip R) U (f y)).card by omega)
      refine ⟨v,(mem_filter.mp hv).1,?_,fun w hw xw => uniq y (fs yf) w (fs hw) xy xw ▸ (mem_filter.mp hv).2⟩
      intro m
      obtain ⟨w,hw,rfl⟩ := mem_image.mp m
      by_cases a : w=y
      · subst w;exact tour.irrefl (sub hy) (mem_filter.mp hv).2
      exact ne (mem_image_of_mem _ (mem_erase.mpr ⟨a,hw⟩))
    · obtain ⟨v,hv,ne⟩ := exists_mem_notMem_of_card_lt_card (show (F.image f).card < U.card by rw [hf.size];omega)
      exact ⟨v,hv,ne,fun y a b => (e ⟨y,a,b⟩).elim⟩
  obtain ⟨v,hv,ne,arc⟩ := choice
  have one : CopyOn D R {x} (fun _ => v) := by
    constructor
    · simp
    · intro i j a b d
      simp only [mem_singleton] at a b
      subst i;subst j;exact (ori.irr x d).elim
  obtain ⟨l,cl,lf,lv⟩ := hf.glue one (by simpa using xf) (by simpa using ne) (by
    intro z hz w hw
    rw [mem_singleton] at hw
    subst w
    exact ⟨fun h => (src ⟨z,fs hz,h⟩).elim,arc z hz⟩)
  have good : ok (F ∪ {x}) := by
    refine ⟨cf.trans subset_union_left,l,cl,?_,?_⟩
    · rw [image_union,image_congr lf,image_congr lv,image_singleton]
      exact union_subset fu (singleton_subset_iff.mpr hv)
    · rwa [image_congr (fun z hz => lf z (cf hz))]
  have h := maxF _ (mem_filter.mpr ⟨mem_powerset.mpr
    (union_subset fs (singleton_subset_iff.mpr xs)),good⟩)
  rw [card_union_of_disjoint (by simpa using xf),card_singleton] at h
  omega

theorem Hard.split (a : Hard n D B S top u w p q) (tree : T.IsTree) (ori : Arcs T D)
    (cut : Branches T B) (base : top ∈ S) (half : 2*S.card ≤ n)
    [DecidableRel R] (ih : Smaller n D R) (prior : Prior n D R S)
    (tour : Tournament R U) (sub : A ⊆ U) (big : n+S.card ≤ U.card+2)
    (many : S.card+reachQuota D S top ≤ A.card)
    (alt : ∀ L ⊆ A, (∀ z ∈ L, n ≤ (wins (flip R) U z).card+1+p) →
      (reach D S top).card + (outLeaves D (reach D S top)).card ≤ L.card+1 →
      A.card+2 ≤ L.card+(reach (flip D) S top).card +
        (outLeaves (flip D) (reach (flip D) S top)).card →
      Roots D R S {top} U A) : Roots D R S {top} U A := by
  let I := reach (flip D) S top
  let H := ready (flip R) U A S.card p
  have sp := card_pos.mpr (show S.Nonempty from ⟨_,base⟩)
  have ip : 0 < I.card := card_pos.mpr ⟨_,reach_root base⟩
  have lp : 0 < (outLeaves (flip D) I).card := terminal_pos ori.reverse tree cut base
  by_cases good : I.card + (outLeaves (flip D) I).card ≤ H.card+1
  · obtain ⟨g,hg,l,m⟩ := plantReach tree ori.reverse cut ih.reverse (by omega) base tour.reverse
      sub big (a.left.cap ori cut base prior) good (show H.Nonempty from card_pos.mp (by omega))
    exact ⟨g,hg.reverse,l,m⟩
  have le := card_le_card (show H ⊆ A from filter_subset _ _)
  have co := card_sdiff_of_subset (show H ⊆ A from filter_subset _ _)
  apply alt (A \ H) sdiff_subset
  · intro z hz
    obtain ⟨za,nh⟩ := mem_sdiff.mp hz
    have l : ¬ S.card+p ≤ (wins R U z).card+1 := fun m => nh (mem_filter.mpr ⟨za,m⟩)
    have sum := tour.degrees (sub za)
    omega
  · have eq := card_union_add_card_inter (reach D S top) I
    rw [reaches_meet tree cut ori base,card_singleton] at eq
    have un : reach D S top ∪ I ⊆ S := union_subset reach_subset reach_subset
    have diff := card_sdiff_of_subset un
    have cd : (missed D S top).card = S.card - (reach D S top ∪ I).card := by
      unfold missed
      convert diff using 1
      congr!
    have s := card_le_card un
    unfold reachQuota at many
    dsimp [I] at *
    omega
  · dsimp [I] at *
    omega

theorem Hard.manyLeaves (a : Hard n D B S top u w p q) (tree : T.IsTree) (ori : Arcs T D)
    (cut : Branches T B) (base : top ∈ S) (half : 2*S.card ≤ n)
    (ih : Smaller n D R) (prior : Prior n D R S)
    (ec : C = S ∩ B top u ∪ (reach D S top \ B top u))
    (en : S.card ≤ 2*(neg D C top).card+2) :
    Quota n D R S {top} (reachQuota D S top) := by
  classical
  intro U A tour sub big many
  apply a.split tree ori cut base half ih prior tour sub big many
  intro L la deg fit cnt
  obtain ⟨ot,_,_,cs⟩ := a.core ori cut base
  rw [←ec] at cs
  have op := card_pos.mpr (show (reach D S top).Nonempty from ⟨_,reach_root base⟩)
  have lp := terminal_pos ori tree cut base
  have sp := card_pos.mpr (show S.Nonempty from ⟨_,base⟩)
  have sz := card_le_card cs
  have oc : reach D S top ⊆ C := by
    rw [ec]
    intro z hz
    by_cases m : z ∈ B top u
    · exact mem_union_left _ (mem_inter.mpr ⟨reach_subset hz,m⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hz,m⟩)
  have cp : p ≤ S.card := by
    rw [a.eqp]
    exact (span_bound tree ori cut (mem_inter.mpr ⟨a.first.mem,(cut (ori.edge a.first.edge)).inside⟩)).trans
      (card_le_card (span_sub.trans inter_subset_left))
  have bound : C.card + (reach (flip D) S top).card ≤ S.card+1 := by
    have l := card_le_card (union_subset cs (show reach (flip D) S top ⊆ S from reach_subset))
    have eq := card_union_add_card_inter C (reach (flip D) S top)
    have h : C ∩ reach (flip D) S top ⊆ ({top} : Finset W) := by
      rw [ec]
      intro x hx
      obtain ⟨h,i⟩ := mem_inter.mp hx
      rcases mem_union.mp h with m|m
      · exact (disjoint_left.mp (a.first.avoid ori cut) i (mem_inter.mp m).2).elim
      rw [←reaches_meet tree cut ori base]
      exact mem_inter.mpr ⟨(mem_sdiff.mp m).1,i⟩
    have e := card_le_card h
    rw [card_singleton] at e
    omega
  have ll := card_le_card (show outLeaves (flip D) (reach (flip D) S top) ⊆ reach (flip D) S top from outLeaves_subset)
  obtain ⟨f,hf,fu,fl⟩ := keepNeg ori tour (la.trans sub) (oc (reach_root base))
    (fun z hz => by have := deg z hz;omega) ih (by omega) (by omega) (by omega) (by omega)
  have safe : ∀ z ∈ reach D S top, f z ∈ L := by
    intro z hz
    apply fl
    apply mem_image_of_mem
    refine mem_sdiff.mpr ⟨oc hz,fun h => ?_⟩
    obtain ⟨_,ne,no,_⟩ := mem_filter.mp h
    obtain ⟨r,hr,d⟩ := (reach_outward base).incoming z hz ne
    exact no ⟨r,oc hr,d⟩
  exact a.extendCore tree ori cut base half ih tour big ec hf fu
    (fun z hz => deg (f z) (safe z (mem_sdiff.mp hz).1)) (la (safe top (reach_root base)))
end SumnerCut
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut
variable {W V : Type} [DecidableEq W] [DecidableEq V] [Fintype W]
  {T : SimpleGraph W} {B : W → W → Finset W}
  {D : W → W → Prop} {R : V → V → Prop} {n : ℕ}
  {S C : Finset W} {top : W} {U A : Finset V}
variable {u w : W} {p q : ℕ}

noncomputable def down (D : W → W → Prop) (B : W → W → Finset W) (S : Finset W) (u : W) :=
  S ∩ group B u (S.filter (D u))

theorem down_info (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (tu : D top u) {P : Finset W} (ep : P = down D B S u) :
    P ⊆ S ∩ B top u ∧ u ∉ P ∧ (∀ z ∈ S, D u z → z ∈ P) ∧
    (∀ z ∈ P, ∀ y ∈ S, y ∉ P → T.Adj z y → y=u ∧ D u z) ∧
    (∀ x ∈ S, D x u → Disjoint P (B u x)) := by
  classical
  subst P
  unfold down
  have adj : ∀ x ∈ S.filter (D u), T.Adj u x := fun x hx => ori.edge (mem_filter.mp hx).2
  have sep : ∀ x, D x u → Disjoint (group B u (S.filter (D u))) (B u x) := by
    intro x d
    apply Finset.disjoint_left.mpr
    intro z hz h
    obtain ⟨y,hy,zy⟩ := mem_group.mp hz
    exact disjoint_left.mp (separate tree cut (adj y hy) (ori.edge d).symm
      (by rintro rfl;exact ori.no d (mem_filter.mp hy).2)) zy h
  refine ⟨?_,fun m => group_away cut adj (mem_inter.mp m).2,
    fun z hz d => mem_inter.mpr ⟨hz,group_roots cut adj (mem_filter.mpr ⟨hz,d⟩)⟩,?_,
    fun x _ d => (sep x d).mono_left inter_subset_right⟩
  · intro t ht
    obtain ⟨ts,tg⟩ := mem_inter.mp ht
    refine mem_inter.mpr ⟨ts,?_⟩
    by_contra nb
    apply disjoint_left.mp (sep top tu) tg
    rw [opposite tree cut (ori.edge tu)]
    exact mem_sdiff.mpr ⟨mem_univ _,nb⟩
  · intro z hz y hy ny e
    obtain ⟨m,eq⟩ := group_cross cut adj (mem_inter.mp hz).2
      (fun h => ny (mem_inter.mpr ⟨hy,h⟩)) e
    exact ⟨eq,(mem_filter.mp m).2⟩

theorem Hard.swap (a : Hard n D B S top u w p q) (tree : T.IsTree) (ori : Arcs T D)
    (cut : Branches T B) (base : top ∈ S) (half : 2*S.card ≤ n)
    (ih : Smaller n D R) (prior : Prior n D R S)
    (ec : C = S ∩ B top u ∪ (reach D S top \ B top u))
    {P : Finset W} (ep : P = down D B S u)
    (budget : C.card+p+q ≤ n+P.card) :
    Quota n D R S {top} (reachQuota D S top) := by
  classical
  intro U A tour sub big many
  apply a.split tree ori cut base half ih prior tour sub big many
  intro L la deg fit _
  obtain ⟨ot,uo,_,cs⟩ := a.core ori cut base
  rw [←ec] at cs
  have c := cut (ori.edge a.first.edge)
  have us := a.first.mem
  have op := card_pos.mpr (show (reach D S top).Nonempty from ⟨_,reach_root base⟩)
  have lp := terminal_pos ori tree cut base
  have sp := card_pos.mpr (show S.Nonempty from ⟨_,base⟩)
  have dir : ∀ ⦃x y⦄, D x y → T.Adj x y ∧ ¬D y x := fun _ _ e => ⟨ori.edge e,ori.no e⟩
  obtain ⟨f,hf,fl⟩ := Outward.dross_havet tree dir (reach_outward base)
    (tour.restrict (la.trans sub)) (card_pos.mp (by omega)) fit
  have safe (z) (hz : z ∈ reach D S top) := fl (mem_image_of_mem _ hz)
  have fu := fl.trans (la.trans sub)
  by_cases high : S.card+q ≤ (wins (flip R) U (f u)).card+1
  · obtain ⟨k,hk,ku,eq⟩ := a.restore_off tree ori cut base half prior ih tour big hf fu
      (fun z hz _ => deg _ (safe z hz)) high
    refine ⟨k,hk,ku,?_⟩
    rw [image_singleton,eq top (reach_root base)]
    exact singleton_subset_iff.mpr (la (safe top (reach_root base)))
  obtain ⟨px,nu,child,cross,sep⟩ := down_info tree ori cut a.first.edge ep
  have pc : P ⊆ C := by rw [ec];exact px.trans subset_union_left
  have ps := pc.trans cs
  have small := card_le_card cs
  have pl := card_le_card pc
  let E := reach D S top \ B top u
  let F := insert u E
  let Q := C \ P
  have ec' : E ⊆ C := by rw [ec];exact subset_union_right
  have uc : u ∈ C := by rw [ec];exact mem_union_left _ (mem_inter.mpr ⟨us,c.inside⟩)
  have fq : F ⊆ Q := insert_subset (mem_sdiff.mpr ⟨uc,nu⟩) (fun z hz =>
    mem_sdiff.mpr ⟨ec' hz,fun m => (mem_sdiff.mp hz).2 (mem_inter.mp (px m)).2⟩)
  have fo : F ⊆ reach D S top := insert_subset uo sdiff_subset
  have fs : F ⊆ S := fo.trans reach_subset
  have ue : u ∉ E := fun h => (mem_sdiff.mp h).2 c.inside
  have sz : F.card = E.card+1 := card_insert_of_notMem ue
  have total : (S ∩ B top u).card + E.card = C.card := by
    rw [ec]
    exact (card_union_of_disjoint (show Disjoint (S ∩ B top u) E from
      Finset.disjoint_left.mpr fun _ i j => (mem_sdiff.mp j).2 (mem_inter.mp i).2)).symm
  have ws := a.second.mem
  have wu : D w u := a.second.edge
  have wy := (cut (ori.edge wu).symm).inside
  have wo : top ≠ w := by rintro rfl;exact a.second.outside (reach_root base)
  have yx : S ∩ B u w ⊆ S ∩ B top u := by
    intro t ht
    refine mem_inter.mpr ⟨(mem_inter.mp ht).1,?_⟩
    by_contra out
    have d := separate tree cut (ori.edge a.first.edge).symm (ori.edge wu).symm wo
    rw [opposite tree cut (ori.edge a.first.edge)] at d
    exact disjoint_left.mp d (mem_sdiff.mpr ⟨mem_univ _,out⟩) (mem_inter.mp ht).2
  have le := card_le_card (union_subset px yx)
  rw [card_union_of_disjoint ((sep w ws wu).mono_right inter_subset_right)] at le
  have ql := (span_bound tree ori.reverse cut (mem_inter.mpr ⟨ws,wy⟩)).trans
    (card_le_card (span_sub.trans (Subset.refl _)))
  rw [←a.eqq] at ql
  let Z := wins R U (f u) \ F.image f
  have uu := fu (mem_image_of_mem _ uo)
  have sum := tour.degrees uu
  have space := le_card_sdiff (F.image f) (wins R U (f u))
  rw [(hf.restrict fo).size] at space
  have ep1 := card_pos.mpr (show E.Nonempty from ⟨_,ot⟩)
  have yp1 := card_pos.mpr (show (S ∩ B u w).Nonempty from ⟨_,mem_inter.mpr ⟨ws,wy⟩⟩)
  obtain ⟨g,hg,gz⟩ := ih.twice (show P.card < n by omega)
    (tour.restrict (show Z ⊆ U from sdiff_subset.trans (filter_subset _ _))) (by unfold Z;omega)
  let M := U \ P.image g
  have mm : M ⊆ U := sdiff_subset
  have fm : F.image f ⊆ M := by
    intro t ht
    exact mem_sdiff.mpr ⟨fu (image_mono _ fo ht),fun h => (mem_sdiff.mp (gz h)).2 ht⟩
  have indeg : wins (flip R) U (f u) ⊆ wins (flip R) M (f u) := by
    intro t ht
    obtain ⟨hu,d⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,fun j => ?_⟩,d⟩
    have ne : f u ≠ t := by rintro rfl;exact tour.irrefl uu d
    exact (tour.arc uu hu ne).mp (mem_filter.mp (mem_sdiff.mp (gz j)).1).2 d
  have sq : Q.card = C.card-P.card := card_sdiff_of_subset pc
  have sm := le_card_sdiff (P.image g) U
  rw [hg.size] at sm
  have qs : Q ⊆ S := sdiff_subset.trans cs
  have key (z) (hz : z ∈ F) (x) (hx : x ∈ Q) (nx : x ∉ F) (adj : T.Adj z x) : z=u := by
    rcases mem_insert.mp hz with e|m
    · exact e
    have bx : x ∈ B top u := by
      have v := (mem_sdiff.mp hx).1
      rw [ec] at v
      exact (mem_inter.mp ((mem_union.mp v).resolve_right (fun k => nx (mem_insert_of_mem k)))).2
    exact (nx (mem_insert.mpr (Or.inl (c.cross bx (mem_sdiff.mp m).2 adj.symm).1))).elim
  obtain ⟨l,hl,lm,eq⟩ := restore (S:=Q) ori cut ih (by omega) (tour.restrict mm)
    (by unfold M;omega) (hf.restrict fo) fm fq (by
      intro z hz x hx d
      by_contra nx
      have e := key z hz x hx nx (ori.edge d)
      subst z
      exact (mem_sdiff.mp hx).2 (child x (qs hx) d)) (by
      intro z hz x hx nx d
      have e := key z hz x hx nx (ori.edge d).symm
      subst z
      have no : x ∉ reach D S top := by
        intro xo
        have v : x ∈ B top u := by
          by_contra nb
          exact nx (mem_insert_of_mem (mem_sdiff.mpr ⟨xo,nb⟩))
        have r := (a.first.enter tree ori cut base xo v).2
        have j : x ∈ reach (flip D) (S ∩ B top u) u :=
          reach_step (reach_root (mem_inter.mpr ⟨us,c.inside⟩)) (mem_inter.mpr ⟨qs hx,v⟩) d
        have z := mem_inter.mpr ⟨r,j⟩
        rw [reaches_meet tree cut ori (mem_inter.mpr ⟨us,c.inside⟩),mem_singleton] at z
        exact (ori.edge d).ne z
      have sv := qs hx
      have av := reach_away cut ori d uo no
      have sx : Q ∩ B u x = S ∩ B u x := by
        apply Subset.antisymm (inter_subset_inter_right qs)
        intro t ht
        obtain ⟨ts,tb⟩ := mem_inter.mp ht
        have bx : t ∈ B top u := by
          by_contra out
          have ne : top ≠ x := by rintro rfl;exact no (reach_root base)
          have dis := separate tree cut (ori.edge a.first.edge).symm (ori.edge d).symm ne
          rw [opposite tree cut (ori.edge a.first.edge)] at dis
          exact disjoint_left.mp dis (mem_sdiff.mpr ⟨mem_univ _,out⟩) tb
        have tc : t ∈ C := by rw [ec];exact mem_union_left _ (mem_inter.mpr ⟨ts,bx⟩)
        exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨tc,fun j => disjoint_left.mp (sep x sv d) j tb⟩,tb⟩
      rw [sx]
      have qx : Quota n D R (S ∩ B u x) {x} q :=
        a.right.cap ori.reverse cut base prior.rev u uo x sv no d
      have dd := deg _ (safe u uo)
      have l := card_le_card indeg
      exact ⟨av.mono_left fo,q,qx,by omega⟩)
  have qp : Disjoint Q P := Finset.disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  obtain ⟨k,hk,kl,kg⟩ := hl.glue hg qp (Finset.disjoint_left.mpr fun _ h => (mem_sdiff.mp (lm h)).2) (by
    intro z hz t ht
    have e := fun (d : T.Adj t z) => cross t ht z (qs hz) (mem_sdiff.mp hz).2 d
    constructor
    · intro d
      rw [(e (ori.edge d).symm).1,eq u (mem_insert_self _ _)]
      exact (mem_filter.mp (mem_sdiff.mp (gz (mem_image_of_mem _ ht))).1).2
    · intro d
      obtain ⟨rfl,b⟩ := e (ori.edge d)
      exact (ori.no b d).elim)
  have ke : ∀ z ∈ E, k z = f z := fun z hz =>
    (kl z (fq (mem_insert_of_mem hz))).trans (eq z (mem_insert_of_mem hz))
  have kk : (Q ∪ P).image k ⊆ U := by
    rw [image_union,image_congr kl,image_congr kg]
    exact union_subset (lm.trans mm) (gz.trans (sdiff_subset.trans (filter_subset _ _)))
  have un : Q ∪ P = C := by rw [union_comm];exact union_sdiff_of_subset pc
  rw [un] at kk hk
  apply a.extendCore tree ori cut base half ih tour big ec hk kk
  · intro z hz
    rw [ke z hz]
    exact deg _ (safe z (mem_sdiff.mp hz).1)
  · rw [ke top ot]
    exact la (safe top (reach_root base))
end SumnerCut
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut
variable {W V : Type} [DecidableEq W] [DecidableEq V] [Fintype W]
  {T : SimpleGraph W} {B : W → W → Finset W}
  {D : W → W → Prop} {R : V → V → Prop} {n : ℕ}
  {S C : Finset W} {top : W} {U A : Finset V}
variable {u w : W} {p q : ℕ}

omit [Fintype W] in
theorem cross_reach {x b t : W} (ori : Arcs T D) (cut : Branches T B)
    (d : D x b) (no : t ∉ B x b) (h : b ∈ reach D S t) : x ∈ reach D S t := by
  suffices e : b ∈ B x b → x ∈ reach D S t from e (cut (ori.edge d)).inside
  apply reach_induction (P := fun z => z ∈ B x b → x ∈ reach D S t)
    (fun j => (no j).elim) _ h
  intro i j hi _ ij ih m
  by_cases l : i ∈ B x b
  · exact ih l
  exact ((cut (ori.edge d)).cross m l (ori.edge ij).symm).2 ▸ hi

omit [Fintype W] [DecidableEq W] in
theorem miss_iff {b : W} : b ∈ missed D S top ↔ b ∈ S ∧ b ∉ reach D S top ∧ b ∉ reach (flip D) S top := by
  simp only [missed,mem_sdiff,mem_union,not_or]

noncomputable def negativeLeaves (D : W → W → Prop) (S : Finset W) (v : W) :=
  (neg D S v).filter fun x => ∃ y ∈ S, D x y

theorem count_inward (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    {X K : Finset W} {r t : W} (rx : r ∈ X) (sub : X ⊆ C) (nt : top ∉ X ∨ top = r)
    (closed : ∀ z ∈ X, z ≠ r → ∀ b ∈ C, T.Adj z b → b ∈ X)
    (km : K ⊆ missed D X r)
    (avoid : ∀ z ∈ reach (flip D) X r, z ≠ t → ∀ b ∈ K, D z b → False) :
    (outLeaves (flip D) (reach (flip D) X r)).card + K.card ≤
      (negativeLeaves D C top).card + (missed D X r).card + 1 + (if t=r then 0 else 1) := by
  classical
  let I := reach (flip D) X r
  let L := outLeaves (flip D) I
  let J := negativeLeaves D C top
  let M := missed D X r
  let F := L \ insert r (insert t J)
  have orient : ∀ ⦃x y⦄, flip D x y → T.Adj x y ∧ ¬flip D y x :=
    fun _ _ a => ⟨ori.reverse.edge a,ori.reverse.no a⟩
  obtain ⟨par,rank,_,arc⟩ := Outward.parent tree orient (reach_outward (D:=flip D) rx)
  have extra : ∀ z ∈ F, ∃ b ∈ M \ K, D z b := by
    intro z hz
    obtain ⟨l,no⟩ := mem_sdiff.mp hz
    simp only [mem_insert, not_or] at no
    obtain ⟨nr,nt',nj⟩ := no
    have zi : z ∈ I := outLeaves_subset l
    have zx := reach_subset zi
    have src := (outLeaves_reach zi).mp l
    obtain ⟨b,bx,zb,bi⟩ : ∃ b ∈ X, D z b ∧ b ∉ I := by
      by_contra! all
      apply nj
      obtain ⟨y,yi,d⟩ := (reach_outward (D:=flip D) rx).incoming z zi nr
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨sub zx,?_,?_,?_⟩,y,sub (reach_subset yi),d⟩
      · intro e
        exact nt.elim (fun h => h (e ▸ zx)) (fun h => nr (e.trans h))
      · rintro ⟨b,hb,db⟩
        exact src ⟨b,closed z zx nr b hb (ori.edge db).symm,db⟩
      · intro a ha b hb da db
        have ai := all a (closed z zx nr a ha (ori.edge da)) da
        have bi := all b (closed z zx nr b hb (ori.edge db)) db
        exact ((arc a ai z zi).mp da).2.symm.trans ((arc b bi z zi).mp db).2
    have av : Disjoint I (B z b) := reach_away cut ori.reverse zb zi bi
    have bo : b ∉ reach D X r := by
      intro h
      have zo := cross_reach ori cut zb (disjoint_left.mp av (reach_root rx)) h
      have m := mem_inter.mpr ⟨zo,zi⟩
      rw [reaches_meet tree cut ori rx,mem_singleton] at m
      exact nr m
    have bm : b ∈ M := miss_iff.mpr ⟨bx,bo,bi⟩
    exact ⟨b,mem_sdiff.mpr ⟨bm,fun bk => avoid z zi nt' b bk zb⟩,zb⟩
  have bound : F.card ≤ (M \ K).card := by
    let _ : Nonempty W := ⟨r⟩
    choose! f fm fd using extra
    have inj : Set.InjOn f (↑F : Set W) := by
      intro x hx y hy eq
      have xi : x ∈ I := outLeaves_subset (mem_sdiff.mp hx).1
      have yi : y ∈ I := outLeaves_subset (mem_sdiff.mp hy).1
      have no : f x ∉ I := (miss_iff.mp (show f x ∈ M from (mem_sdiff.mp (fm x hx)).1)).2.2
      have av : Disjoint I (B x (f x)) := reach_away cut ori.reverse (fd x hx) xi no
      have d := fd y hy
      rw [←eq] at d
      have c := cut (ori.edge (fd x hx))
      exact (c.cross c.inside (disjoint_left.mp av yi) (ori.edge d).symm).2.symm
    have eq := card_image_of_injOn inj
    rw [←eq]
    exact card_le_card (image_subset_iff.mpr fm)
  have m : K ⊆ M := km
  rw [card_sdiff_of_subset m] at bound
  have s := card_le_card m
  have h := le_card_sdiff (insert r (insert t J)) L
  have j := card_insert_le r (insert t J)
  have k := card_insert_le t J
  change L.card + K.card ≤ J.card + M.card + 1 + (if t=r then 0 else 1)
  unfold F at bound
  split
  · next e =>
      subst t
      rw [insert_idem] at h bound
      omega
  · omega
end SumnerCut
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut
variable {W V : Type} [DecidableEq W] [DecidableEq V] [Fintype W]
  {T : SimpleGraph W} {B : W → W → Finset W}
  {D : W → W → Prop} {R : V → V → Prop} {n : ℕ}
  {S C : Finset W} {top : W} {U A : Finset V}
variable {u w : W} {p q : ℕ}

theorem Hard.count (a : Hard n D B S top u w p q) (tree : T.IsTree) (ori : Arcs T D)
    (cut : Branches T B) (base : top ∈ S) (half : 2*S.card ≤ n)
    (ec : C = S ∩ B top u ∪ (reach D S top \ B top u))
    {P : Finset W} (ep : P = down D B S u) :
    p + q ≤ P.card + 2*(neg D C top).card + 2 := by
  classical
  let X := S ∩ B top u
  let Y := S ∩ B u w
  let K := (outLeaves D (reach D Y w)).erase w
  obtain ⟨_,uo,_,cs⟩ := a.core ori cut base
  rw [←ec] at cs
  have c := cut (ori.edge a.first.edge)
  have us := a.first.mem
  have ws := a.second.mem
  have wu : D w u := a.second.edge
  have d := cut (ori.edge wu).symm
  have ux : u ∈ X := mem_inter.mpr ⟨us,c.inside⟩
  have wy : w ∈ Y := mem_inter.mpr ⟨ws,d.inside⟩
  have nx : top ∉ X := fun h => c.outside (mem_inter.mp h).2
  have xc : X ⊆ C := by rw [ec];exact subset_union_left
  have yx : Y ⊆ X := by
    intro t ht
    refine mem_inter.mpr ⟨(mem_inter.mp ht).1,?_⟩
    by_contra out
    have wo : top ≠ w := by rintro rfl;exact a.second.outside (reach_root base)
    have dis := separate tree cut (ori.edge a.first.edge).symm (ori.edge wu).symm wo
    rw [opposite tree cut (ori.edge a.first.edge)] at dis
    exact disjoint_left.mp dis (mem_sdiff.mpr ⟨mem_univ _,out⟩) (mem_inter.mp ht).2
  have wx := yx wy
  have wi : w ∈ reach (flip D) X u := reach_step (reach_root ux) wx wu
  have no : w ∉ reach D X u := by
    intro wo
    have e := mem_inter.mpr ⟨wo,wi⟩
    rw [reaches_meet tree cut ori ux,mem_singleton] at e
    exact (ori.edge wu).ne e
  have gate : Gate (flip D) X u u w := ⟨reach_root ux,wx,no,wu⟩
  have inter : X ∩ B u w = Y := by
    exact Subset.antisymm (fun t ht => mem_inter.mpr
      ⟨(mem_inter.mp (mem_inter.mp ht).1).1,(mem_inter.mp ht).2⟩)
      (fun t ht => mem_inter.mpr ⟨yx ht,(mem_inter.mp ht).2⟩)
  have meet (t) (ti : t ∈ reach (flip D) X u) (to' : t ∈ reach D Y w) : t=w := by
    have m := (gate.enter tree ori.reverse cut ux ti (mem_inter.mp (reach_subset to')).2).2
    rw [inter] at m
    have e := mem_inter.mpr ⟨to',m⟩
    rw [reaches_meet tree cut ori wy,mem_singleton] at e
    exact e
  have km : K ⊆ missed D X u := by
    intro b hb
    obtain ⟨ne,l⟩ := mem_erase.mp hb
    have o : b ∈ reach D Y w := outLeaves_subset l
    have by' := reach_subset o
    exact miss_iff.mpr ⟨yx by',fun bo => disjoint_left.mp (gate.avoid ori.reverse cut) bo
      (mem_inter.mp by').2,fun bi => ne (meet b bi o)⟩
  have avoid : ∀ z ∈ reach (flip D) X u, z ≠ w → ∀ b ∈ K, D z b → False := by
    intro z zi ne b bk zb
    have bi := (miss_iff.mp (km bk)).2.2
    have av := reach_away cut ori.reverse zb zi bi
    have bo : b ∈ reach D Y w := outLeaves_subset (mem_erase.mp bk).2
    exact ne (meet z zi (cross_reach ori cut zb (disjoint_left.mp av wi) bo))
  have ax := count_inward tree ori cut ux xc (Or.inl nx) (by
    intro z hz ne b bc adj
    refine mem_inter.mpr ⟨cs bc,?_⟩
    by_contra nb
    exact ne (c.cross (mem_inter.mp hz).2 nb adj).1) km avoid
  have ay := count_inward tree ori cut wy (yx.trans xc) (Or.inl (fun h => nx (yx h))) (t:=w) (by
    intro z hz ne b bc adj
    refine mem_inter.mpr ⟨cs bc,?_⟩
    by_contra nb
    exact ne (d.cross (mem_inter.mp hz).2 nb adj).1)
    (empty_subset _) (by simp)
  rw [card_empty,if_pos rfl] at ay
  rw [if_neg (ori.edge wu).ne] at ax
  obtain ⟨px,nu,child,cross,_⟩ := down_info tree ori cut a.first.edge ep
  have ox : reach D X u ⊆ insert u P := by
    intro z hz
    apply reach_induction (P := fun t => t ∈ insert u P) (mem_insert_self _ _) _ hz
    intro i j _ hj ij m
    have js := (mem_inter.mp (reach_subset hj)).1
    rcases mem_insert.mp m with eq|ip
    · subst i;exact mem_insert_of_mem (child j js ij)
    by_cases jp : j ∈ P
    · exact mem_insert_of_mem jp
    exact mem_insert.mpr (Or.inl (cross i ip j js jp (ori.edge ij)).1)
  have ol := (card_le_card (show outLeaves D (reach D X u) ⊆ insert u P from
    outLeaves_subset.trans ox)).trans (card_insert_le _ _)
  have kl : (outLeaves D (reach D Y w)).card ≤ K.card+1 := by
    unfold K
    by_cases l : w ∈ outLeaves D (reach D Y w)
    · rw [card_erase_add_one l]
    rw [erase_eq_of_notMem l]
    omega
  have xle := (span_bound tree ori cut ux).trans (card_le_card (span_sub.trans (xc.trans cs)))
  have yle := (span_bound tree ori cut wy).trans (card_le_card (span_sub.trans (yx.trans (xc.trans cs))))
  have eqp : p = reachQuota D X u := a.eqp
  have eqq : q = reachQuota D Y w := a.eqq.trans reachQuota_reverse
  have excessBound := a.excessBound
  have jj := card_le_card (show negativeLeaves D C top ⊆ neg D C top from filter_subset _ _)
  unfold reachQuota at eqp eqq xle yle
  omega

theorem finish_quota (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (ih : Smaller n D R) : Finish n D R B := by
  intro X v r t i j base half prior a
  let C := X ∩ B v r ∪ (reach D X v \ B v r)
  let P := down D B X r
  by_cases budget : C.card+i+j ≤ n+P.card
  · exact a.swap tree ori cut base half ih prior (C:=C) rfl (P:=P) rfl budget
  have h := a.count tree ori cut base half (C:=C) rfl (P:=P) rfl
  have s := card_le_card (show C ⊆ X from (a.core ori cut base).2.2.2)
  exact a.manyLeaves tree ori cut base half ih prior (C:=C) rfl (by omega)

theorem marked_root_quota (tree : T.IsTree) (ori : Arcs T D)
    (ih : Smaller n D R) (base : top ∈ S) (half : 2*S.card ≤ n) :
    Quota n D R S {top} (reachQuota D S top) := by
  obtain ⟨B,cut⟩ := exists_branches tree
  exact reduce_quota tree ori cut ih (finish_quota tree ori cut ih)
    (finish_quota tree ori.reverse cut ih.reverse) base half

end SumnerCut
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut
variable {W V : Type} [DecidableEq W] [DecidableEq V] [Fintype W]
  {T : SimpleGraph W} {B : W → W → Finset W}
  {D : W → W → Prop} {R : V → V → Prop} {n : ℕ}
  {S C : Finset W} {top : W} {U A : Finset V}

omit [Fintype W] [DecidableEq W] in
theorem sink_single (sink : ∀ x ∈ S, ¬D top x) :
    reach D S top ⊆ ({top} : Finset W) := by
  intro x hx
  exact reach_induction (P := fun y => y ∈ ({top} : Finset W)) (mem_singleton_self _)
    (fun i j _ hj d hi => by rw [mem_singleton] at hi;subst i;exact (sink j (reach_subset hj) d).elim) hx

theorem quota_bound (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (base : top ∈ S) :
    reachQuota D S top ≤ S.card - 2 - 2*(missed D S top).card := by
  let O := reach D S top
  let I := reach (flip D) S top
  let L := outLeaves D O
  let H := outLeaves (flip D) I
  have l : L ⊆ O := outLeaves_subset
  have h : H ⊆ I := outLeaves_subset
  have sub : O ∪ I ⊆ S := union_subset reach_subset reach_subset
  have diff := card_sdiff_of_subset sub
  have cd : (missed D S top).card = S.card - (O ∪ I).card := by
    unfold missed
    convert diff using 1
    congr!
  change L.card+H.card-(missed D S top).card-2 ≤ _
  by_cases d : Disjoint L H
  · have le := card_le_card (union_subset_union l h)
    rw [card_union_of_disjoint d] at le
    have size := card_le_card sub
    omega
  obtain ⟨x,xl,xh⟩ := Finset.not_disjoint_iff.mp d
  have e := mem_inter.mpr ⟨l xl,h xh⟩
  rw [reaches_meet tree cut ori base,mem_singleton] at e
  subst x
  have a := (outLeaves_reach (l xl)).mp xl
  have b := (outLeaves_reach (h xh)).mp xh
  have ll := card_le_card (l.trans (sink_single (fun y hy z => a ⟨y,hy,z⟩)))
  have hh := card_le_card (h.trans (sink_single (fun y hy z => b ⟨y,hy,z⟩)))
  rw [card_singleton] at ll hh
  omega

theorem reach_lemma (tree : T.IsTree) (ori : Arcs T D) (ih : Smaller n D R)
    (base : top ∈ S) (half : 2*S.card ≤ n) :
    Quota n D R S {top} (reachQuota D S top) ∧
    reachQuota D S top ≤ S.card - 2 - 2*(missed D S top).card := by
  obtain ⟨_,cut⟩ := exists_branches tree
  exact ⟨marked_root_quota tree ori ih base half,quota_bound tree ori cut base⟩

theorem marked_sink (tree : T.IsTree) (ori : Arcs T D) (ih : Smaller n D R)
    (base : top ∈ S) (half : 2*S.card ≤ n) (sink : ∀ x ∈ S, ¬D top x) :
    Quota n D R S {top} (reachQuota D S top) ∧
      reachQuota D S top ≤ min (S.card-2) (negativeLeaves D S top).card := by
  obtain ⟨_,cut⟩ := exists_branches tree
  obtain ⟨q,b⟩ := reach_lemma tree ori ih base half
  refine ⟨q,le_min (by omega) ?_⟩
  have h := count_inward tree ori cut base (Subset.refl S) (Or.inr rfl) (t:=top)
    (fun _ _ _ _ hy _ => hy) (empty_subset _) (by simp)
  rw [card_empty,if_pos rfl] at h
  have l := card_le_card (outLeaves_subset.trans (sink_single sink) :
    outLeaves D (reach D S top) ⊆ _)
  rw [card_singleton] at l
  unfold reachQuota
  omega
end SumnerCut
end

section
open SimpleGraph Digraph


namespace Digraph
variable {V : Type*}
def IsTournament (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u))
def IsOrientation (D : Digraph V) (H : SimpleGraph V) : Prop :=
  (∀ u v, D.Adj u v → H.Adj u v) ∧ (∀ u v, H.Adj u v → (D.Adj u v ↔ ¬ D.Adj v u))
end Digraph

namespace SumnerUniversalTournamentConjecture

def IsOrientedTree {W : Type*} (D : Digraph W) : Prop :=
  ∃ T : SimpleGraph W, T.IsTree ∧ D.IsOrientation T

def Embeds {W V : Type*} (D : Digraph W) (G : Digraph V) : Prop :=
  ∃ f : W → V, Function.Injective f ∧ ∀ i j, D.Adj i j → G.Adj (f i) (f j)


def Target : Prop :=
    ∀ (n : ℕ), 2 ≤ n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = n → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * n - 2 → G.IsTournament → Embeds D G
end SumnerUniversalTournamentConjecture

open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture
namespace SumnerCut

lemma exists_orientedTree_of_acyclic {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (D : Digraph W) {H : SimpleGraph W} (hH : H.IsAcyclic) (hO : D.IsOrientation H) :
    ∃ D' : Digraph W, (∀ u v, D.Adj u v → D'.Adj u v) ∧ (∃ T : SimpleGraph W, T.IsTree ∧ D'.IsOrientation T) := by
  classical
  have htop : (⊤ : SimpleGraph W).Connected := SimpleGraph.connected_top
  obtain ⟨F, hHF, _, hFtree⟩ := htop.exists_isTree_le_of_le_of_isAcyclic le_top hH
  let e := Fintype.equivFin W
  let D' : Digraph W := ⟨fun u v =>
    if H.Adj u v then D.Adj u v
    else F.Adj u v ∧ (e u).val < (e v).val⟩
  refine ⟨D', ?_, F, hFtree, ?_, ?_⟩
  · intro u v huv
    have hHuv : H.Adj u v := hO.1 u v huv
    simp [D', hHuv, huv]
  · intro u v huv
    dsimp [D'] at huv
    split_ifs at huv with hHuv
    · exact hHF hHuv
    · exact huv.1
  · intro u v hFuv
    dsimp [D']
    by_cases hHuv : H.Adj u v
    · have hHvu : H.Adj v u := hHuv.symm
      simp only [hHuv, hHvu, ↓reduceIte]
      exact hO.2 u v hHuv
    · have hHvu : ¬ H.Adj v u := fun h => hHuv h.symm
      have hFvu : F.Adj v u := hFuv.symm
      have hne : u ≠ v := F.ne_of_adj hFuv
      have hne' : (e u).val ≠ (e v).val := fun h => hne (e.injective (Fin.ext h))
      simp only [hHuv, hHvu, ↓reduceIte, hFuv, hFvu, true_and]
      omega

def Previous (n : ℕ) : Prop :=
  ∀ m : ℕ, 2 ≤ m → m < n →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2*m-2 → G.IsTournament → Embeds D G

theorem previous_forest {W V : Type} [DecidableEq V] [Nonempty V]
    {D : Digraph W} {R : V → V → Prop} {T : SimpleGraph W} {n : ℕ}
    (prev : Previous n) (tree : T.IsTree) (orient : D.IsOrientation T) :
    Smaller n D.Adj R := by
  classical
  let z : V := Classical.arbitrary V
  intro X E lt tour wide single
  by_cases big : 2 ≤ X.card
  · let I : Digraph ↥X := ⟨fun i j => D.Adj i.val j.val⟩
    have hi : I.IsOrientation (T.induce (↑X : Set W)) :=
      ⟨fun a b => orient.1 a b,fun a b => orient.2 a b⟩
    have : Nonempty ↥X := by
      obtain ⟨x,h⟩ := card_pos.mp (show 0 < X.card by omega)
      exact ⟨⟨x,h⟩⟩
    obtain ⟨Q,extend,ht⟩ := exists_orientedTree_of_acyclic I (tree.isAcyclic.induce _) hi
    obtain ⟨U,sub,sz⟩ := exists_subset_card_eq wide
    let H : Digraph ↥U := ⟨fun i j => R i.val j.val⟩
    have h : H.IsTournament :=
      ⟨fun x => tour.irrefl (sub x.property),fun x y ne =>
        tour.arc (sub x.property) (sub y.property) (fun e => ne (Subtype.ext e))⟩
    obtain ⟨g,inj,arcMap⟩ := prev X.card big lt Q (Fintype.card_coe X) ht H
      ((Fintype.card_coe U).trans sz) h
    let f : W → V := fun i => if p : i ∈ X then (g ⟨i,p⟩).val else z
    have atX (i : W) (hi : i ∈ X) : f i = (g ⟨i,hi⟩).val := dif_pos hi
    refine ⟨f,⟨?_,?_⟩,?_⟩
    · intro i hi j hj e
      rw [atX _ hi,atX _ hj] at e
      exact congrArg Subtype.val (inj (Subtype.ext e))
    · intro i j hi hj edge
      rw [atX _ hi,atX _ hj]
      exact arcMap _ _ (extend ⟨i,hi⟩ ⟨j,hj⟩ edge)
    · intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      rw [atX _ hi]
      exact sub (g ⟨i,hi⟩).property
  · have sm : X.card ≤ E.card := by
      by_cases h : X.card = 1
      · have := card_pos.mpr (single h)
        omega
      · omega
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α:=↥X) (β:=↥E)
      (by simpa using sm)
    let f : W → V := fun i => if p : i ∈ X then (g ⟨i,p⟩).val else z
    have atX (i : W) (hi : i ∈ X) : f i = (g ⟨i,hi⟩).val := dif_pos hi
    refine ⟨f,⟨?_,?_⟩,?_⟩
    · intro i hi j hj e
      rw [atX _ hi,atX _ hj] at e
      exact congrArg Subtype.val (g.injective (Subtype.ext e))
    · intro i j hi hj e
      have := one_lt_card.mpr ⟨i,hi,j,hj,T.ne_of_adj (orient.1 i j e)⟩
      omega
    · intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      rw [atX _ hi]
      exact (g ⟨i,hi⟩).property

structure First {W V : Type} [Fintype W] [Fintype V] [DecidableEq V]
    (T : SimpleGraph W) (B : W → W → Finset W) (D : Digraph W)
    (R : V → V → Prop) (N : ℕ) : Prop where
  tree : T.IsTree
  orient : D.IsOrientation T
  branches : Branches T B
  tournament : Tournament R univ
  order : Fintype.card W = N+1
  host : Fintype.card V = 2*N
  bound : 1 ≤ N
  ih : Smaller (N+1) D.Adj R
  missing : ¬ Fits D.Adj R univ univ

theorem First.reverse {W V : Type} [Fintype W] [Fintype V] [DecidableEq V]
    {T : SimpleGraph W} {B : W → W → Finset W} {D : Digraph W}
    {R : V → V → Prop} {N : ℕ} (a : First T B D R N) :
    First T B (⟨flip D.Adj⟩ : Digraph W) (flip R) N := by
  refine ⟨a.tree,⟨fun _ _ e => (a.orient.1 _ _ e).symm,?_⟩,
    a.branches,a.tournament.reverse,a.order,a.host,a.bound,a.ih.reverse,?_⟩
  · intro x y e
    exact a.orient.2 y x e.symm
  · rintro ⟨f,h,k⟩
    exact a.missing ⟨f,h.reverse,k⟩

theorem reduction
    (obstruction : ∀ {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
      (T : SimpleGraph W) (B : W → W → Finset W) (D : Digraph W)
      (R : V → V → Prop) (N : ℕ), First T B D R N →
        ∀ o, Centroid T B o → False) :
    Target := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn W _ _ D _ card tree V _ _ G _ sz tour
    obtain ⟨T,ht,orient⟩ := tree
    obtain ⟨B,b⟩ := exists_branches ht
    obtain ⟨o,c⟩ := centroid ht b
    have prev : Previous n := fun m ge lt => ih m lt ge
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have small : Smaller n D.Adj G.Adj := previous_forest prev ht orient
    by_cases he : Fits D.Adj G.Adj univ univ
    · obtain ⟨f,a,_⟩ := he
      refine ⟨f,?_,fun i j e => a.arcs (mem_univ i) (mem_univ j) e⟩
      intro i j e
      exact a.inj (mem_univ i) (mem_univ j) e
    · have tr : Tournament G.Adj univ := ⟨fun x _ => tour.1 x,fun x _ y _ => tour.2 x y⟩
      exact (obstruction T B D G.Adj (n-1)
        ⟨ht,orient,b,tr,by omega,by omega,by omega, by rwa [Nat.sub_add_cancel (by omega)],he⟩ o c).elim

end SumnerCut
end

section
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U : Finset V}
  {o u : W} {I O E J C : Finset W} {A P : ℕ} {f : W → V}

structure Bad (T : SimpleGraph W) (B : W → W → Finset W)
    (D : W → W → Prop) (R : V → V → Prop) (U : Finset V) (N : ℕ) : Prop where
  tree : T.IsTree
  cut : Branches T B
  ori : Arcs T D
  tour : Tournament R U
  order : Fintype.card W = N+1
  host : U.card = 2*N
  positive : 0 < N
  ih : Smaller (N+1) D R
  miss : ¬ Fits D R univ U

omit [DecidableEq W] in
theorem Bad.rev (h : Bad T B D R U N) : Bad T B (flip D) (flip R) U N := by
  refine ⟨h.tree,h.cut,h.ori.reverse,h.tour.reverse,h.order,h.host,h.positive,h.ih.reverse,?_⟩
  rintro ⟨g,c,l⟩
  exact h.miss ⟨g,c.reverse,l⟩

noncomputable def kids (D : W → W → Prop) (o : W) := univ.filter (D o)
omit [DecidableEq W] in
theorem kid : u ∈ kids D o ↔ D o u := by simp [kids]

noncomputable def side (D : W → W → Prop) (B : W → W → Finset W) (o : W) := group B o (kids D o)
variable (h : Bad T B D R U N)
include h

omit [DecidableEq W] in
theorem adj (x) (hx : x ∈ kids D o) : T.Adj o x := h.ori.edge (kid.mp hx)
theorem apart (o : W) : Disjoint (side D B o) (side (flip D) B o) := by
  apply group_disjoint h.tree h.cut (adj h) (adj h.rev)
  exact Finset.disjoint_left.mpr fun _ i j => h.ori.no (kid.mp i) ((kid (D:=flip D)).mp j)
theorem out (o : W) : o ∉ side D B o := group_away h.cut (adj h)
theorem whole (o : W) : insert o (side D B o ∪ side (flip D) B o) = univ := by
  apply eq_univ_of_forall
  intro z
  rcases cover h.tree h.cut o z with e|⟨x,a,m⟩
  · exact mem_insert.mpr (Or.inl e)
  apply mem_insert_of_mem
  by_cases b : D x o
  · exact mem_union_right _ (mem_group.mpr ⟨x,kid.mpr b,m⟩)
  exact mem_union_left _ (mem_group.mpr ⟨x,kid.mpr ((h.ori.dir a).mpr b),m⟩)
theorem sizes (o : W) : (side D B o).card + (side (flip D) B o).card = N := by
  have e := congrArg card (whole h o)
  rw [card_insert_of_notMem (fun m => (mem_union.mp m).elim (out h o) (out h.rev o)),
    card_union_of_disjoint (apart h o),card_univ,h.order] at e
  omega
theorem basic (inc : E ⊆ kids D o) (cap : ∀ x ∈ E, (B o x).card ≤ P+2) :
    Quota (N+1) D R (group B o E) E P := by
  intro M L t sub big many
  obtain ⟨v,_⟩ := card_pos.mp (show 0 < U.card by rw [h.host];exact Nat.mul_pos (by decide) h.positive)
  let _ : Nonempty V := ⟨v⟩
  apply group_basic h.tree h.cut (fun x m => adj h x (inc m)) h.ori h.ih _ cap M L t sub big many
  intro x m
  rw [←h.order,←card_univ]
  exact card_lt_card ⟨subset_univ _,fun k => (h.cut (adj h x (inc m))).outside (k (mem_univ _))⟩
omit h [Fintype W] in
theorem subset_branch (m : u ∈ E) : B o u ⊆ group B o E :=
  fun _ i => mem_group.mpr ⟨u,m,i⟩

theorem tailQ (inc : E ⊆ kids D o) :
    Quota (N+1) D R (group B o E) E ((group B o E).card-2) :=
  basic h inc (fun _ m => by have := card_le_card (subset_branch (B:=B) (o:=o) m);omega)

theorem appendQ (e : D o u) (first : Quota (N+1) D R (B o u) {u} P)
    (tail : Quota (N+1) D R (group B o ((kids D o).erase u)) ((kids D o).erase u) A) :
    Quota (N+1) D R (side D B o) (kids D o)
      (max (P-(group B o ((kids D o).erase u)).card) A) := by
  let L := (kids D o).erase u
  have one : ∀ x ∈ ({u} : Finset W), T.Adj o x := by simpa using h.ori.edge e
  have more : ∀ x ∈ L, T.Adj o x := fun x m => adj h x (mem_erase.mp m).2
  have sep : Disjoint ({u} : Finset W) L := by simp [L]
  have a := group_disjoint h.tree h.cut one more sep
  have b := group_unlinked h.tree h.cut one h.ori more sep
  rw [group_single] at a b
  have q := first.append tail (singleton_subset_iff.mpr (h.cut (h.ori.edge e)).inside)
    (group_roots h.cut more) a b
  rw [singleton_union,←group_insert,insert_erase (kid.mpr e)] at q
  exact q

theorem splitBranch (e : D o u) :
    side D B o = B o u ∪ group B o ((kids D o).erase u) ∧
    Disjoint (B o u) (group B o ((kids D o).erase u)) := by
  constructor
  · rw [←group_insert,insert_erase (kid.mpr e)];rfl
  · apply Finset.disjoint_left.mpr
    intro z hz m
    obtain ⟨x,hx,i⟩ := mem_group.mp m
    exact disjoint_left.mp (separate h.tree h.cut (adj h x (mem_erase.mp hx).2)
      (h.ori.edge e) (mem_erase.mp hx).1) i hz

theorem sizeBranch (e : D o u) : (side D B o).card =
    (B o u).card + (group B o ((kids D o).erase u)).card := by
  rw [(splitBranch h e).1,card_union_of_disjoint (splitBranch h e).2]
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U : Finset V}
  {o u : W} {I O E J C : Finset W} {A P : ℕ} {f : W → V}

omit [Fintype W] [DecidableEq W] in
theorem pair (ih : Smaller (N+1) D R)
    {L H : Finset V} {F : Finset W} (tour : Tournament R U)
    (lu : L ⊆ U) (hu : H ⊆ U) (dis : Disjoint L H)
    (q : Quota (N+1) D R I E A) (r : Quota (N+1) D R O F P)
    (ei : E ⊆ I) (fo : F ⊆ O)
    (left : I.card+A ≤ L.card) (right : O.card+P ≤ H.card)
    (sz : I.card+O.card ≤ N) (space : N+I.card+O.card ≤ U.card+1)
    (plenty : 2*I.card ≤ L.card ∨ 2*O.card ≤ H.card) :
    ∃ g k, CopyOn D R I g ∧ CopyOn D R O k ∧ I.image g ⊆ U ∧ O.image k ⊆ U ∧
      E.image g ⊆ L ∧ F.image k ⊆ H ∧ Disjoint (I.image g) (O.image k) := by
  rcases plenty with a|a
  · obtain ⟨g,cg,gl⟩ := ih.twice (show I.card < N+1 by omega) (tour.restrict lu) a
    have le := le_card_sdiff (I.image g) U
    rw [cg.size] at le
    have hl : H ⊆ U \ I.image g := fun _ m =>
      mem_sdiff.mpr ⟨hu m,fun j => disjoint_left.mp dis (gl j) m⟩
    obtain ⟨k,ck,ku,kh⟩ := r _ _ (tour.restrict sdiff_subset) hl (by omega) right
    exact ⟨g,k,cg,ck,gl.trans lu,ku.trans sdiff_subset,(image_mono _ ei).trans gl,kh,
      Finset.disjoint_left.mpr fun _ i j => (mem_sdiff.mp (ku j)).2 i⟩
  · obtain ⟨k,ck,kh⟩ := ih.twice (show O.card < N+1 by omega) (tour.restrict hu) a
    have le := le_card_sdiff (O.image k) U
    rw [ck.size] at le
    have ll : L ⊆ U \ O.image k := fun _ m =>
      mem_sdiff.mpr ⟨lu m,fun j => disjoint_left.mp dis m (kh j)⟩
    obtain ⟨g,cg,gu,gl⟩ := q _ _ (tour.restrict sdiff_subset) ll (by omega) left
    exact ⟨g,k,cg,ck,gu.trans sdiff_subset,kh.trans hu,gl,(image_mono _ fo).trans kh,
      Finset.disjoint_left.mpr fun _ i => (mem_sdiff.mp (gu i)).2⟩

variable (h : Bad T B D R U N)
include h
theorem graft [DecidableRel R] (sub : E ⊆ kids D o) (direct : CopyOn D R C f)
    (sep : Disjoint C (group B o E)) {g : W → V} (other : CopyOn D R (group B o E) g)
    (free : Disjoint (C.image f) ((group B o E).image g))
    (ok : E.image g ⊆ wins R U (f o)) :
    ∃ l, CopyOn D R (C ∪ group B o E) l ∧ (∀ z ∈ C, l z=f z) ∧
      ∀ z ∈ group B o E, l z=g z := by
  apply direct.glue other sep free
  intro z hz x hx
  have c := fun (d : T.Adj x z) => group_cross h.cut (fun y m => adj h y (sub m))
    hx (disjoint_left.mp sep hz) d
  constructor
  · intro d
    obtain ⟨m,rfl⟩ := c (h.ori.edge d).symm
    exact (mem_filter.mp (ok (mem_image_of_mem g m))).2
  · intro d
    obtain ⟨m,rfl⟩ := c (h.ori.edge d)
    exact h.ori.no (kid.mp (sub m)) d |>.elim

theorem missing_leaf [DecidableRel R] (cf : CopyOn D R C f) (fu : C.image f ⊆ U)
    (leaf : ∀ x ∉ C, (¬∃ z, D z x) ∧
      (∀ a b, D x a → D x b → a=b) ∧
      ∀ y, D x y → y ∈ C ∧ N ≤ (wins (flip R) U (f y)).card) : False := by
  let ok := fun F : Finset W => C ⊆ F ∧ ∃ g, CopyOn D R F g ∧ F.image g ⊆ U ∧ ∀ z ∈ C, g z=f z
  obtain ⟨F,m,maxi⟩ := exists_max_image (univ.filter ok) card
    ⟨C,mem_filter.mpr ⟨mem_univ _,Subset.rfl,f,cf,fu,fun _ _ => rfl⟩⟩
  obtain ⟨sub,g,cg,gu,eq⟩ := (mem_filter.mp m).2
  by_cases full : F=univ
  · subst F; exact h.miss ⟨g,cg,gu⟩
  obtain ⟨x,_,nx⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ F,full⟩)
  have sz := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ F,full⟩)
  rw [card_univ,h.order] at sz
  obtain ⟨no,uniq,deg⟩ := leaf x (fun i => nx (sub i))
  have choice : ∃ b ∈ U, b ∉ F.image g ∧ ∀ y ∈ F, D x y → R b (g y) := by
    by_cases ex : ∃ y, D x y
    · obtain ⟨y,d⟩ := ex
      obtain ⟨yc,le⟩ := deg y d
      rw [←eq y yc] at le
      have size := (cg.restrict (erase_subset y F)).size
      rw [card_erase_of_mem (sub yc)] at size
      have pos := h.positive
      obtain ⟨b,hb,ne⟩ := exists_mem_notMem_of_card_lt_card
        (show ((F.erase y).image g).card < (wins (flip R) U (g y)).card by omega)
      refine ⟨b,(mem_filter.mp hb).1,?_,fun z _ e => uniq y z d e ▸ (mem_filter.mp hb).2⟩
      intro t
      obtain ⟨z,hz,rfl⟩ := mem_image.mp t
      by_cases a : z=y
      · subst z; exact h.tour.irrefl (gu (mem_image_of_mem _ hz)) (mem_filter.mp hb).2
      exact ne (mem_image_of_mem _ (mem_erase.mpr ⟨a,hz⟩))
    obtain ⟨b,hb,ne⟩ := exists_mem_notMem_of_card_lt_card (show (F.image g).card < U.card by
      rw [cg.size,h.host];have := h.positive;omega)
    exact ⟨b,hb,ne,fun y _ d => (ex ⟨y,d⟩).elim⟩
  obtain ⟨b,hb,ne,arc⟩ := choice
  have one : CopyOn D R {x} (fun _ => b) := by
    constructor
    · simp
    · intro i j a c d
      simp only [mem_singleton] at a c
      subst i;subst j;exact (h.ori.irr x d).elim
  obtain ⟨l,cl,lf,lb⟩ := cg.glue one (by simpa using nx) (by simpa using ne) (by
    intro z hz w hw
    rw [mem_singleton] at hw
    subst w
    exact ⟨fun d => (no ⟨z,d⟩).elim,arc z hz⟩)
  have good : ok (F ∪ {x}) := by
    refine ⟨sub.trans subset_union_left,l,cl,?_,fun z hz => (lf z (sub hz)).trans (eq z hz)⟩
    rw [image_union,image_congr lf,image_congr lb,image_singleton]
    exact union_subset gu (singleton_subset_iff.mpr hb)
  have bound := maxi _ (mem_filter.mpr ⟨mem_univ _,good⟩)
  rw [card_union_of_disjoint (by simpa using nx),card_singleton] at bound
  omega
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U : Finset V}
  {o u : W} {I O E J C : Finset W} {A P : ℕ} {f : W → V}
variable [DecidableRel R]
def free (R : V → V → Prop) [DecidableRel R] (U : Finset V) (v : V) (L : Finset V) :=
  wins R U v \ L
def Leaves (D : W → W → Prop) (R : V → V → Prop) [DecidableRel R] (U : Finset V)
    (N : ℕ) (C I O : Finset W) (f : W → V) :=
  ∀ x ∉ C ∪ I ∪ O, (¬∃ z, D z x) ∧ (∀ a b, D x a → D x b → a=b) ∧
    ∀ y, D x y → y ∈ C ∧ N ≤ (wins (flip R) U (f y)).card

variable (h : Bad T B D R U N)
include h
omit [DecidableEq W] in
theorem parts {v : V} {L : Finset V} (lu : L ⊆ U) (vl : v ∈ L) :
    (free (flip R) U v L).card + (free R U v L).card = U.card - L.card ∧
    Disjoint (free (flip R) U v L) (free R U v L) := by
  have dis : Disjoint (free (flip R) U v L) (free R U v L) := by
    apply Finset.disjoint_left.mpr
    intro z hz m
    have ne : v ≠ z := by rintro rfl;exact (mem_sdiff.mp m).2 vl
    obtain ⟨zu,d⟩ := mem_filter.mp (mem_sdiff.mp m).1
    exact (h.tour.arc (lu vl) zu ne).mp d (mem_filter.mp (mem_sdiff.mp hz).1).2
  refine ⟨?_,dis⟩
  rw [←card_union_of_disjoint dis,←card_sdiff_of_subset lu]
  congr 1
  ext z
  simp only [mem_union,free,wins,mem_sdiff,mem_filter,flip]
  by_cases zl : z ∈ L
  · simp [zl]
  have ne : v ≠ z := by rintro rfl;exact zl vl
  by_cases zu : z ∈ U
  · simp [zu,zl,h.tour.arc (lu vl) zu ne,em]
  simp [zu]

theorem block (co : o ∈ C) (cf : CopyOn D R C f) (fu : C.image f ⊆ U)
    (inc : E ⊆ kids D o) (di : Disjoint C (side (flip D) B o))
    (do' : Disjoint C (group B o E))
    (qi : Quota (N+1) D R (side (flip D) B o) (kids (flip D) o) A)
    (qo : Quota (N+1) D R (group B o E) E P)
    (leaves : Leaves D R U N C (side (flip D) B o) (group B o E) f)
    (left : (side (flip D) B o).card+A ≤ (free (flip R) U (f o) (C.image f)).card)
    (right : (group B o E).card+P ≤ (free R U (f o) (C.image f)).card) : False := by
  let X := side (flip D) B o
  let Y := group B o E
  let M := U \ C.image f
  let L := free (flip R) U (f o) (C.image f)
  let H := free R U (f o) (C.image f)
  have lu : L ⊆ M := sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _)
  have hu : H ⊆ M := sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _)
  have yo : Y ⊆ side D B o := by
    intro z hz
    obtain ⟨x,hx,i⟩ := mem_group.mp hz
    exact mem_group.mpr ⟨x,inc hx,i⟩
  have xy : Disjoint X Y := (apart h o).symm.mono_right yo
  have dy : Disjoint (C ∪ X) Y := Finset.disjoint_union_left.mpr ⟨do',xy⟩
  have size := card_le_univ (C ∪ X ∪ Y)
  rw [card_union_of_disjoint dy,card_union_of_disjoint di,h.order] at size
  change C.card + X.card + Y.card ≤ N+1 at size
  have cp := card_pos.mpr (show C.Nonempty from ⟨_,co⟩)
  have ms : M.card = 2*N-C.card := by
    unfold M;rw [card_sdiff_of_subset fu,h.host,cf.size]
  obtain ⟨count,sep⟩ := parts h fu (mem_image_of_mem _ co)
  rw [h.host,cf.size] at count
  change L.card + H.card = _ at count
  obtain ⟨g,k,cg,ck,gm,km,gl,kh,sk⟩ := pair h.ih (h.tour.restrict (show M ⊆ U from sdiff_subset))
    lu hu sep qi qo (group_roots h.cut (adj h.rev)) (group_roots h.cut (fun x i => adj h x (inc i)))
    left right (by change X.card+Y.card ≤ _;omega) (by change N+X.card+Y.card ≤ _;omega)
    (by change 2*X.card ≤ L.card ∨ 2*Y.card ≤ H.card;omega)
  obtain ⟨l,cl,lf,lg⟩ := graft h.rev (Subset.refl _) cf.reverse di cg.reverse
    (Finset.disjoint_left.mpr fun _ i j => (mem_sdiff.mp (gm j)).2 i) (gl.trans sdiff_subset)
  have eq : (C ∪ X).image l = C.image f ∪ X.image g := by
    unfold X side;rw [image_union,image_congr lf,image_congr lg]
  have ds : Disjoint ((C ∪ X).image l) (Y.image k) := by
    rw [eq]
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_left.mpr fun _ i j => (mem_sdiff.mp (km j)).2 i,sk⟩
  obtain ⟨b,cb,bl,bk⟩ := graft h inc cl.reverse dy ck ds (by
    rw [lf o co];exact kh.trans sdiff_subset)
  apply missing_leaf h cb
  · rw [image_union,image_congr bl,image_congr bk]; change (C ∪ X).image l ∪ Y.image k ⊆ U;rw [eq]
    exact union_subset (union_subset fu (gm.trans sdiff_subset)) (km.trans sdiff_subset)
  · intro x nx
    obtain ⟨s,t,w⟩ := leaves x nx
    refine ⟨s,t,fun y d => ?_⟩
    obtain ⟨yc,le⟩ := w y d
    have j := mem_union_left X yc
    rw [bl y j,lf y yc]
    exact ⟨mem_union_left _ j,le⟩

theorem gap {v : V} (vu : v ∈ U)
    (qi : Quota (N+1) D R (side (flip D) B o) (kids (flip D) o) A)
    (qo : Quota (N+1) D R (side D B o) (kids D o) P)
    (ok : (side (flip D) B o).card+A ≤ (wins (flip R) U v).card) :
    (wins R U v).card < (side D B o).card+P := by
  by_contra! high
  have one : CopyOn D R {o} (fun _ => v) := by
    constructor
    · simp
    · intro i j a b d
      simp only [mem_singleton] at a b
      subst i;subst j;exact (h.ori.irr o d).elim
  apply block h (mem_singleton_self o) one (by simpa using vu) (Subset.refl _)
    (by simpa using out h.rev o) (by simpa [side] using out h o) qi qo
  · intro x nx
    have e := whole h.rev o
    rw [singleton_union,insert_union] at nx
    exact (nx (show x ∈ insert o (side (flip D) B o ∪ side (flip (flip D)) B o) by rw [e];exact mem_univ _)).elim
  · simpa only [free,image_singleton,sdiff_singleton_eq_erase,erase_eq_of_notMem
      (show v ∉ wins (flip R) U v from fun m => h.tour.irrefl vu (mem_filter.mp m).2)] using ok
  · simpa only [side,free,image_singleton,sdiff_singleton_eq_erase,erase_eq_of_notMem
      (show v ∉ wins R U v from fun m => h.tour.irrefl vu (mem_filter.mp m).2)] using high
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U : Finset V}
  {o u : W} {I O E J C : Finset W} {A P : ℕ} {f : W → V}
variable [DecidableRel R]

def low (R : V → V → Prop) [DecidableRel R] (U : Finset V) (k : ℕ) :=
  U.filter fun x => k ≤ (wins (flip R) U x).card

def Trim (D : W → W → Prop) (X J : Finset W) : Prop :=
  J ⊆ X ∧ ∀ x ∈ J, (¬∃ z, D z x) ∧ (∀ a b, D x a → D x b → a=b) ∧
    ∀ y, D x y → y ∈ X \ J

variable (h : Bad T B D R U N)
include h

theorem jumpOn {L : Finset V} (e : D o u) (mx : ∀ x ∈ kids D o, (B o x).card ≤ (B o u).card)
    (qi : Quota (N+1) D R (side (flip D) B o) (kids (flip D) o) A)
    (qa : A < (side (flip D) B o).card)
    (qo : Quota (N+1) D R (side D B o) (kids D o) P)
    (ls : L ⊆ low R U ((side (flip D) B o).card+A))
    (eligible : 2*(side D B o).card ≤ L.card + 2*J.card)
    (trim : Trim D (B o u) J)
    (high : J.Nonempty → ∀ v ∈ L,
       N ≤ (wins (flip R) U v).card) :
    N + J.card + 2 ≤ (B o u).card + A + P := by
  let Z := B o u \ J
  let K := (kids D o).erase u
  let Y := group B o K
  let C := insert o Z
  let F := C ∪ Y
  have sub : K ⊆ kids D o := erase_subset _ _
  have left := sizes h o
  have split := sizeBranch h e
  change (side D B o).card = (B o u).card + Y.card at split
  have uz : u ∈ Z := mem_sdiff.mpr ⟨(h.cut (h.ori.edge e)).inside,
    fun m => (trim.2 u m).1 ⟨o,e⟩⟩
  have zo : Z ⊆ side D B o := sdiff_subset.trans (subset_branch (kid.mpr e))
  have yo : Y ⊆ side D B o := by rw [(splitBranch h e).1];exact subset_union_right
  have co : o ∈ C := mem_insert_self _ _
  have uc : u ∈ C := mem_insert_of_mem uz
  have cf : C ⊆ F := subset_union_left
  have ci : Disjoint C (side (flip D) B o) := Finset.disjoint_left.mpr (by
    intro x m i
    rcases mem_insert.mp m with rfl|m
    · exact out h.rev _ i
    exact disjoint_left.mp (apart h _) (zo m) i)
  have cy : Disjoint C Y := Finset.disjoint_left.mpr (by
    intro x m i
    rcases mem_insert.mp m with rfl|m
    · exact out h _ (yo i)
    exact disjoint_left.mp (splitBranch h e).2 (mem_sdiff.mp m).1 i)
  have fi : Disjoint F (side (flip D) B o) :=
    Finset.disjoint_union_left.mpr ⟨ci,(apart h _).mono_left yo⟩
  have oz : o ∉ Z := fun m => out h _ (zo m)
  have zc : Z.card = (B o u).card-J.card := card_sdiff_of_subset trim.1
  have cc : C.card = Z.card+1 := card_insert_of_notMem oz
  have fc : F.card = C.card+Y.card := card_union_of_disjoint cy
  have zp := card_pos.mpr (show Z.Nonempty from ⟨u,uz⟩)
  have lu : L ⊆ U := ls.trans (filter_subset _ _)
  have jle := card_le_card trim.1
  obtain ⟨g,cg,gl⟩ := h.ih F L (by omega) (h.tour.restrict lu) (by omega)
    (fun _ => card_pos.mp (by omega))
  have gu := gl.trans lu
  have gc := cg.restrict cf
  have vo := gl (mem_image_of_mem _ (cf co))
  have vu := lu vo
  have gap' := gap h vu qi qo (mem_filter.mp (ls vo)).2
  have total := h.tour.degrees vu
  rw [h.host] at total
  have coverJ : ∀ x ∉ F ∪ side (flip D) B o, x ∈ J := by
    intro x nx
    by_contra nj
    have m : x ∈ insert o (side D B o ∪ side (flip D) B o) := by rw [whole h o];exact mem_univ _
    apply nx
    rcases mem_insert.mp m with eq|s
    · exact mem_union_left _ (cf (eq.symm ▸ co))
    rcases mem_union.mp s with r|i
    · rw [(splitBranch h e).1] at r
      rcases mem_union.mp r with t|t
      · exact mem_union_left _ (cf (mem_insert_of_mem (mem_sdiff.mpr ⟨t,nj⟩)))
      exact mem_union_left _ (mem_union_right _ t)
    exact mem_union_right _ i
  have leaf (x) (m : x ∈ J) : (¬∃ z, D z x) ∧ (∀ a b, D x a → D x b → a=b) ∧
      ∀ y, D x y → y ∈ C ∧ N ≤ (wins (flip R) U (g y)).card := by
    obtain ⟨a,b,c⟩ := trim.2 x m
    refine ⟨a,b,fun y d => ?_⟩
    have yc : y ∈ C := mem_insert_of_mem (c y d)
    exact ⟨yc,high ⟨x,m⟩ _ (gl (mem_image_of_mem _ (cf yc)))⟩
  let M := wins (flip R) U (g o)
  have full : (M \ F.image g).card < (side (flip D) B o).card + A := by
    by_contra! big
    have q0 := tailQ h (o:=o) (empty_subset _)
    apply block h (cf co) cg gu (empty_subset _) fi (by rw [group_zero];simp) qi q0 _ big
    · rw [group_zero,card_empty];omega
    intro x nx
    obtain ⟨a,b,c⟩ := leaf x (coverJ x (fun m => nx (mem_union_left _ m)))
    exact ⟨a,b,fun y d => ⟨cf (c y d).1,(c y d).2⟩⟩
  have le := le_card_sdiff (Y.image g) (M \ C.image g)
  rw [(cg.restrict (show Y ⊆ F from subset_union_right)).size,sdiff_sdiff_left] at le
  have eq : C.image g ⊔ Y.image g = F.image g := by unfold F;rw [image_union];rfl
  rw [eq] at le
  have count := (parts h ((image_mono _ cf).trans gu) (mem_image_of_mem g co)).1
  rw [gc.size,h.host] at count
  change (M \ C.image g).card + _ = _ at count
  have qy := basic h sub (P:=(B o u).card) (fun x hx => by have := mx x (sub hx);omega)
  have small : (M \ C.image g).card < (side (flip D) B o).card + A := by
    by_contra! big
    apply block h co gc ((image_mono _ cf).trans gu) sub ci cy qi qy _ big
    · change Y.card+_ ≤ _
      omega
    intro x nx
    apply leaf x
    apply coverJ x
    unfold F
    rwa [union_right_comm]
  have ne : u ≠ o := (h.ori.edge e).ne.symm
  have nov : g o ∉ M := fun t => h.tour.irrefl vu (mem_filter.mp t).2
  have nu : g u ∉ M := fun t =>
    (h.tour.arc vu (gu (mem_image_of_mem g (cf uc))) (fun l => ne (cg.inj (cf uc) (cf co) l.symm))).mp
      (gc.arcs co uc e) (mem_filter.mp t).2
  have red : M \ (Z.erase u).image g ⊆ M \ C.image g := by
    intro z m
    obtain ⟨i,j⟩ := mem_sdiff.mp m
    refine mem_sdiff.mpr ⟨i,?_⟩
    intro t
    obtain ⟨x,hx,rfl⟩ := mem_image.mp t
    rcases mem_insert.mp hx with rfl|r
    · exact nov i
    exact j (mem_image_of_mem _ (mem_erase.mpr ⟨by rintro rfl;exact nu i,r⟩))
  have reserve := (le_card_sdiff ((Z.erase u).image g) M).trans (card_le_card red)
  have zsub : Z.erase u ⊆ C := (erase_subset _ _).trans (subset_insert _ _)
  rw [(gc.restrict zsub).size,card_erase_of_mem uz] at reserve
  change (wins R U (g o)).card + M.card + 1 = _ at total
  omega
theorem jump (e : D o u) (mx : ∀ x ∈ kids D o, (B o x).card ≤ (B o u).card)
    (qi : Quota (N+1) D R (side (flip D) B o) (kids (flip D) o) A)
    (qa : A < (side (flip D) B o).card)
    (qo : Quota (N+1) D R (side D B o) (kids D o) P)
    (eligible : 2*(side D B o).card ≤ (low R U ((side (flip D) B o).card+A)).card)
    (trim : Trim D (B o u) J)
    (high : J.Nonempty → ∀ v ∈ low R U ((side (flip D) B o).card+A),
       N ≤ (wins (flip R) U v).card) :
    N + J.card + 2 ≤ (B o u).card + A + P := by
  exact jumpOn h e mx qi qa qo (Subset.refl _) (eligible.trans (Nat.le_add_right _ _)) trim high
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U : Finset V}
  {o u : W} {I O E J C : Finset W} {A P : ℕ} {f : W → V}
variable [DecidableRel R]
def eligible (D : W → W → Prop) (B : W → W → Finset W) (R : V → V → Prop)
    [DecidableRel R] (U : Finset V) (o : W) (A : ℕ) :=
  2*(side D B o).card ≤ (low R U ((side (flip D) B o).card+A)).card

variable (h : Bad T B D R U N)
include h
omit h [DecidableEq V] [DecidableRel R] in
theorem largest (pos : 0 < (side D B o).card) :
    ∃ u, D o u ∧ ∀ x ∈ kids D o, (B o x).card ≤ (B o u).card := by
  obtain ⟨z,hz⟩ := card_pos.mp pos
  obtain ⟨x,hx,_⟩ := mem_group.mp hz
  obtain ⟨u,m,a⟩ := exists_max_image (kids D o) (fun t => (B o t).card) ⟨x,hx⟩
  exact ⟨u,kid.mp m,a⟩

theorem eitherSide (o : W) (ai : A ≤ (side (flip D) B o).card) (po : P ≤ (side D B o).card) :
    eligible D B R U o A ∨ eligible (flip D) B (flip R) U o P := by
  let L := low R U ((side (flip D) B o).card+A)
  let H := low (flip R) U ((side D B o).card+P)
  have size := sizes h o
  have sub : U ⊆ L ∪ H := by
    intro z hz
    have s := h.tour.degrees hz
    rw [h.host] at s
    by_cases m : (side (flip D) B o).card+A ≤ (wins (flip R) U z).card
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,m⟩)
    have b : (side D B o).card+P ≤ (wins R U z).card := by omega
    exact mem_union_right _ (mem_filter.mpr ⟨hz,b⟩)
  have l := (card_le_card sub).trans (card_union_le _ _)
  rw [h.host] at l
  change 2*(side D B o).card ≤ L.card ∨ 2*(side (flip D) B o).card ≤ H.card
  omega

theorem twoLists {b : ℕ}
    (qi : Quota (N+1) D R (side (flip D) B o) (kids (flip D) o) A)
    (qo : Quota (N+1) D R (side D B o) (kids D o) P)
    (ai : A < (side (flip D) B o).card) (po : P < (side D B o).card)
    (maxi : ∀ x, T.Adj o x → (B o x).card ≤ b) :
    N+2 ≤ b+A+P := by
  rcases eitherSide h o ai.le po.le with el|el
  · obtain ⟨u,e,m⟩ := largest (D:=D) (B:=B) (o:=o) (by omega)
    have l := jump h e m qi ai qo el (J:=∅) ⟨empty_subset _,by simp⟩ (by simp)
    rw [card_empty] at l
    have le := maxi _ (h.ori.edge e)
    omega
  · obtain ⟨u,e,m⟩ := largest (D:=flip D) (B:=B) (o:=o) (by omega)
    have l := jump h.rev e m qo.reverse po qi.reverse el (J:=∅) ⟨empty_subset _,by simp⟩ (by simp)
    rw [card_empty] at l
    have le := maxi _ (h.ori.reverse.edge e)
    omega

omit [DecidableRel R] in
theorem trimNeg (e : D o u) :
    Trim D (B o u) (negativeLeaves D (B o u) u) := by
  have c := h.cut (h.ori.edge e)
  refine ⟨(filter_subset _ _).trans (filter_subset _ _),?_⟩
  intro x hx
  obtain ⟨xs,ne,no,uniq⟩ := mem_filter.mp (mem_filter.mp hx).1
  have near (y) (a : T.Adj x y) : y ∈ B o u := by
    by_contra out
    exact ne (c.cross xs out a).1
  refine ⟨fun ⟨z,d⟩ => no ⟨z,near _ (h.ori.edge d).symm,d⟩,
    fun a b da db => uniq a (near _ (h.ori.edge da)) b (near _ (h.ori.edge db)) da db,?_⟩
  intro y d
  exact mem_sdiff.mpr ⟨near _ (h.ori.edge d),fun m =>
    (mem_filter.mp (mem_filter.mp m).1).2.2.1 ⟨x,xs,d⟩⟩

theorem forceChild (e : D o u) (mx : ∀ x ∈ kids D o, (B o x).card ≤ (B o u).card)
    (half : 2*(B o u).card ≤ N+1)
    (qi : Quota (N+1) D R (side (flip D) B o) (kids (flip D) o) A)
    (ai : A < (side (flip D) B o).card) (el : eligible D B R U o A) :
    (∃ y, D u y) ∧ ∀ z ∈ low R U ((side (flip D) B o).card+A),
      (wins R U z).card+3 ≤ 2*(B o u).card := by
  let X := B o u
  let s := (group B o ((kids D o).erase u)).card
  let p := reachQuota D X u
  let r := max (p-s) (s-2)
  have ux : u ∈ X := (h.cut (h.ori.edge e)).inside
  obtain ⟨q,bound⟩ := reach_lemma h.tree h.ori h.ih ux half
  have qo : Quota (N+1) D R (side D B o) (kids D o) r :=
    appendQ h e q (tailQ h (erase_subset _ _))
  have first := jump h e mx qi ai qo el (J:=∅) ⟨empty_subset _,by simp⟩ (by simp)
  rw [card_empty] at first
  have split : (side D B o).card = X.card+s := sizeBranch h e
  have sz := sizes h o
  change N+0+2 ≤ X.card+A+r at first
  have large : r = p-s ∧ s+2 ≤ p := by unfold r at *;omega
  have le : p ≤ X.card-2 := bound.trans (Nat.sub_le _ _)
  have cap : ∀ z ∈ low R U ((side (flip D) B o).card+A),
      (wins R U z).card+3 ≤ 2*X.card := by
    intro z hz
    obtain ⟨zu,c⟩ := mem_filter.mp hz
    have g := gap h zu qi qo c
    omega
  refine ⟨?_,cap⟩
  by_contra! sink
  have mark := (marked_sink h.tree h.ori h.ih ux half (fun x _ => sink x)).2
  have pj : p ≤ (negativeLeaves D X u).card := mark.trans (min_le_right _ _)
  have next := jump h e mx qi ai qo el (trimNeg h e) (by
    intro _ z hz
    have c := cap z hz
    have d := h.tour.degrees (mem_filter.mp hz).1
    rw [h.host] at d
    change 2*X.card ≤ _ at half
    omega)
  change N + (negativeLeaves D X u).card + 2 ≤ X.card+A+r at next
  omega
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U : Finset V}
  {o u : W} {I O E J C : Finset W} {A P : ℕ} {f : W → V}
variable [DecidableRel R] (h : Bad T B D R U N)
include h

theorem inheritChild (e : D o u) (half : 2*(B o u).card ≤ N+1)
    (child : ∃ y, D u y) (el : eligible D B R U o A)
    (cap : ∀ z ∈ low R U ((side (flip D) B o).card+A),
      (wins R U z).card+3 ≤ 2*(B o u).card) :
    (side D B u).card < (side D B o).card ∧ 0 < (side D B u).card ∧
    (∀ x ∈ kids D u, 2*(B u x).card ≤ N+1) ∧
    ∃ a, a < (side (flip D) B u).card ∧
      Quota (N+1) D R (side (flip D) B u) (kids (flip D) u) a ∧ eligible D B R U u a := by
  obtain ⟨y,d⟩ := child
  have pos := card_pos.mpr (show (side D B u).Nonempty from
    ⟨y,group_roots h.cut (adj h) (kid.mpr d)⟩)
  have b := opposite_card h.tree h.cut (h.ori.edge e)
  rw [h.order] at b
  have ord := sizes h u
  have old := sizeBranch h e
  let K := (kids (flip D) u).erase o
  let s := (group B u K).card
  have split : (side (flip D) B u).card = (B u o).card+s := sizeBranch h.rev e
  have small (x) (m : x ∈ kids D u) : 2*(B u x).card ≤ N+1 := by
    have ne : x ≠ o := by rintro rfl;exact h.ori.no e (kid.mp m)
    have lt := card_lt_card (child_smaller h.tree h.cut (h.ori.edge e) (adj h x m) ne)
    omega
  have maxi : ∀ x, T.Adj u x → (B u x).card ≤ (B u o).card := by
    intro x hx
    by_cases ne : x=o
    · rw [ne]
    have lt := card_lt_card (child_smaller h.tree h.cut (h.ori.edge e) hx ne)
    omega
  have one := h.ih.reverse.elementary (show (B u o).card < N+1 by omega)
    (singleton_subset_iff.mpr (h.cut (h.ori.edge e).symm).inside)
  let a := max ((B u o).card-2-s) (s-2)
  have qi : Quota (N+1) D R (side (flip D) B u) (kids (flip D) u) a :=
    (appendQ h.rev (o:=u) (u:=o) e one (tailQ h.rev (erase_subset _ _))).reverse
  have qo : Quota (N+1) D R (side D B u) (kids D u) ((side D B u).card-2) :=
    tailQ h (Subset.refl _)
  have ai : a < (side (flip D) B u).card := by unfold a;omega
  have jump' := twoLists h qi qo ai (by omega) maxi
  have exactA : (side (flip D) B u).card+a+2 = 2*(B u o).card := by unfold a at *;omega
  have sub : low R U ((side (flip D) B o).card+A) ⊆ low R U ((side (flip D) B u).card+a) := by
    intro z hz
    have c := cap z hz
    have zu := (mem_filter.mp hz).1
    have total := h.tour.degrees zu
    rw [h.host] at total
    exact mem_filter.mpr ⟨zu,by omega⟩
  refine ⟨by omega,pos,small,a,ai,qi,?_⟩
  exact le_trans (show 2*(side D B u).card ≤ 2*(side D B o).card by omega)
    (le_trans el (card_le_card sub))

theorem descent (pos : 0 < (side D B o).card)
    (half : ∀ x ∈ kids D o, 2*(B o x).card ≤ N+1)
    (qi : Quota (N+1) D R (side (flip D) B o) (kids (flip D) o) A)
    (ai : A < (side (flip D) B o).card) :
    (low R U ((side (flip D) B o).card+A)).card < 2*(side D B o).card := by
  suffices go : ∀ k : ℕ, ∀ t : W, (side D B t).card = k → 0 < k →
      (∀ x ∈ kids D t, 2*(B t x).card ≤ N+1) →
      ∀ a, Quota (N+1) D R (side (flip D) B t) (kids (flip D) t) a →
      a < (side (flip D) B t).card → ¬eligible D B R U t a from
    lt_of_not_ge (go _ o rfl pos half A qi ai)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro t eq p bound a q l el
    obtain ⟨r,e,m⟩ := largest (D:=D) (B:=B) (o:=t) (by omega)
    have sm := bound r (kid.mpr e)
    obtain ⟨child,cap⟩ := forceChild h e m sm q l el
    obtain ⟨lt,p',half',a',l',q',el'⟩ := inheritChild h e sm child el cap
    exact ih _ (lt.trans_eq eq) r rfl p' half' a' q' l' el'

omit [DecidableRel R] in
theorem pure_centroid (c : Centroid T B o) :
    (∀ x, ¬D x o) ∨ (∀ x, ¬D o x) := by
  classical
  by_contra! mix
  obtain ⟨⟨x,xi⟩,⟨y,yo⟩⟩ := mix
  have i := card_pos.mpr (show (side (flip D) B o).Nonempty from
    ⟨x,group_roots h.cut (adj h.rev) (kid.mpr xi)⟩)
  have d := card_pos.mpr (show (side D B o).Nonempty from
    ⟨y,group_roots h.cut (adj h) (kid.mpr yo)⟩)
  have a : (side (flip D) B o).card-2 < (side (flip D) B o).card := by omega
  have p : (side D B o).card-2 < (side D B o).card := by omega
  rcases eitherSide h o a.le p.le with el|el
  · have q := (tailQ h.rev (o:=o) (Subset.refl _)).reverse
    exact (not_lt_of_ge el) (descent h d (fun z m => (c (adj h z m)).trans_eq h.order) q a)
  · have q := (tailQ h (o:=o) (Subset.refl _)).reverse
    exact (not_lt_of_ge el) (descent h.rev i (fun z m => (c (adj h.rev z m)).trans_eq h.order) q p)
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U : Finset V}
  {o u : W} {I O E J C : Finset W} {A P : ℕ} {f : W → V}

theorem neighbour [DecidableRel R] (h : Bad T B D R U N)
    (e : D o u) (half : 2*(B o u).card ≤ N+1) (mixed : ∃ y, D u y)
    (comp : Quota (N+1) D R (B u o) {o} A) (small : A ≤ (B u o).card-2)
    (leaves : A ≤ (negativeLeaves (flip D) (B u o) o).card) :
    (B o u).card ≤ A ∧
    (low (flip R) U N).card + 2*(negativeLeaves (flip D) (B u o) o).card <
      2*(side (flip D) B u).card ∧
    (low (flip R) U N).card+A+4 ≤ 2*(B u o).card ∧
    (A < (negativeLeaves (flip D) (B u o) o).card →
      (low (flip R) U N).card+A+6 ≤ 2*(B u o).card) := by
  obtain ⟨y,d⟩ := mixed
  have pos := card_pos.mpr (show (side D B u).Nonempty from
    ⟨y,group_roots h.cut (adj h) (kid.mpr d)⟩)
  have b := opposite_card h.tree h.cut (h.ori.edge e)
  rw [h.order] at b
  have ord := sizes h u
  let K := (kids (flip D) u).erase o
  let s := (group B u K).card
  have split : (side (flip D) B u).card = (B u o).card+s := sizeBranch h.rev e
  have bound (x) (m : x ∈ kids D u) : 2*(B u x).card ≤ N+1 := by
    have ne : x ≠ o := by rintro rfl;exact h.ori.no e (kid.mp m)
    have lt := card_lt_card (child_smaller h.tree h.cut (h.ori.edge e) (adj h x m) ne)
    omega
  have maxi : ∀ x, T.Adj u x → (B u x).card ≤ (B u o).card := by
    intro x hx
    by_cases ne : x=o
    · rw [ne]
    have lt := card_lt_card (child_smaller h.tree h.cut (h.ori.edge e) hx ne)
    omega
  let a := max (A-s) (s-2)
  have qi : Quota (N+1) D R (side (flip D) B u) (kids (flip D) u) a :=
    (appendQ h.rev (o:=u) (u:=o) e comp.reverse (tailQ h.rev (erase_subset _ _))).reverse
  have qo : Quota (N+1) D R (side D B u) (kids D u) ((side D B u).card-2) :=
    tailQ h (Subset.refl _)
  have ai : a < (side (flip D) B u).card := by unfold a;omega
  have jump' := twoLists h qi qo ai (by omega) maxi
  have aa : a+s=A ∧ 2*s+3 ≤ A := by unfold a at *;omega
  let H := low (flip R) U N
  let J := negativeLeaves (flip D) (B u o) o
  have cap : H.card + 2*J.card < 2*(side (flip D) B u).card := by
    by_contra! hi
    have mx : ∀ x ∈ kids (flip D) u, (B u x).card ≤ (B u o).card :=
      fun x m => maxi x (adj h.rev x m)
    have sub : H ⊆ low (flip R) U ((side D B u).card+((side D B u).card-2)) := by
      intro z hz
      obtain ⟨zu,c⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨zu,le_trans (by omega) c⟩
    have j := jumpOn h.rev (o:=u) (u:=o) e mx qo.reverse (by
      change (side D B u).card-2 < (side D B u).card;omega) qi.reverse sub hi
      (trimNeg h.rev (o:=u) (u:=o) e) (fun _ _ hz => (mem_filter.mp hz).2)
    unfold J at *
    omega
  have lower : (B o u).card ≤ A := by
    by_contra! lt
    have cover : U ⊆ H ∪ low R U ((side (flip D) B u).card+a) := by
      intro z hz
      have deg := h.tour.degrees hz
      rw [h.host] at deg
      by_cases c : N ≤ (wins R U z).card
      · exact mem_union_left _ (mem_filter.mpr ⟨hz,c⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hz,by omega⟩)
    have count := (card_le_card cover).trans (card_union_le _ _)
    rw [h.host] at count
    have desc := descent h pos bound qi ai
    omega
  change A ≤ J.card at leaves
  exact ⟨lower,cap,by change H.card+_+_ ≤ _;omega,fun (l : A < J.card) => by change H.card+_+_ ≤ _;omega⟩
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U : Finset V}
  {o u : W} {I O E J C : Finset W} {A P : ℕ} {f : W → V}
theorem chargeExact (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    {X : Finset W} {r : W} (rx : r ∈ X)
    (notLeaf : r ∉ outLeaves (flip D) (reach (flip D) X r)) :
    (outLeaves (flip D) (reach (flip D) X r)).card ≤
      (negativeLeaves D X r).card + (missed D X r).card := by
  classical
  let I := reach (flip D) X r
  let L := outLeaves (flip D) I
  let J := negativeLeaves D X r
  let M := missed D X r
  let F := L \ J
  have orient : ∀ ⦃x y⦄, flip D x y → T.Adj x y ∧ ¬flip D y x :=
    fun _ _ a => ⟨ori.reverse.edge a,ori.reverse.no a⟩
  obtain ⟨par,rank,_,arc⟩ := Outward.parent tree orient (reach_outward (D:=flip D) rx)
  have extra : ∀ z ∈ F, ∃ b ∈ M, D z b := by
    intro z hz
    obtain ⟨l,no⟩ := mem_sdiff.mp hz
    have nr : z ≠ r := by rintro rfl; exact notLeaf l
    have zi : z ∈ I := outLeaves_subset l
    have zx := reach_subset zi
    have src := (outLeaves_reach zi).mp l
    obtain ⟨b,bx,zb,bi⟩ : ∃ b ∈ X, D z b ∧ b ∉ I := by
      by_contra! all
      apply no
      obtain ⟨y,yi,d⟩ := (reach_outward (D:=flip D) rx).incoming z zi nr
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨zx,nr,?_,?_⟩,y,reach_subset yi,d⟩
      · rintro ⟨b,hb,db⟩
        exact src ⟨b,hb,db⟩
      · intro a ha b hb da db
        have ai := all a ha da
        have bi := all b hb db
        exact ((arc a ai z zi).mp da).2.symm.trans ((arc b bi z zi).mp db).2
    have av : Disjoint I (B z b) := reach_away cut ori.reverse zb zi bi
    have bo : b ∉ reach D X r := by
      intro h
      have zo := cross_reach ori cut zb (disjoint_left.mp av (reach_root rx)) h
      have m := mem_inter.mpr ⟨zo,zi⟩
      rw [reaches_meet tree cut ori rx,mem_singleton] at m
      exact nr m
    have bm : b ∈ M := miss_iff.mpr ⟨bx,bo,bi⟩
    exact ⟨b,bm,zb⟩
  have bound : F.card ≤ (M).card := by
    let _ : Nonempty W := ⟨r⟩
    choose! f fm fd using extra
    have inj : Set.InjOn f (↑F : Set W) := by
      intro x hx y hy eq
      have xi : x ∈ I := outLeaves_subset (mem_sdiff.mp hx).1
      have yi : y ∈ I := outLeaves_subset (mem_sdiff.mp hy).1
      have no : f x ∉ I := (miss_iff.mp (show f x ∈ M from fm x hx)).2.2
      have av : Disjoint I (B x (f x)) := reach_away cut ori.reverse (fd x hx) xi no
      have d := fd y hy
      rw [←eq] at d
      have c := cut (ori.edge (fd x hx))
      exact (c.cross c.inside (disjoint_left.mp av yi) (ori.edge d).symm).2.symm
    have eq := card_image_of_injOn inj
    rw [←eq]
    exact card_le_card (image_subset_iff.mpr fm)
  have le := le_card_sdiff J L
  change L.card ≤ J.card + M.card
  unfold F at bound
  omega

theorem sourceNeighbour [DecidableRel R] (h : Bad T B D R U N)
    (src : ∀ z, ¬D z o) (e : D o u) (half : 2*(B o u).card ≤ N+1) (mixed : ∃ y, D u y)
    (comp : Quota (N+1) D R (B u o) {o} (reachQuota D (B u o) o)) :
    (B o u).card ≤ reachQuota D (B u o) o ∧
    (low (flip R) U N).card + reachQuota D (B u o) o + 6 ≤ 2*(B u o).card := by
  let X := B u o
  let J := negativeLeaves (flip D) X o
  let a := reachQuota D X o
  have ox : o ∈ X := (h.cut (h.ori.edge e).symm).inside
  have small : a ≤ X.card-2 := (quota_bound h.tree h.ori h.cut ox).trans (Nat.sub_le _ _)
  have pos := card_pos.mpr (show (B o u).Nonempty from ⟨_,(h.cut (h.ori.edge e)).inside⟩)
  have le : a=0 ∨ a<J.card := by
    have i := card_le_card (outLeaves_subset.trans
      (sink_single (D:=flip D) (S:=X) (top:=o) (fun z _ => src z)) :
      outLeaves (flip D) (reach (flip D) X o) ⊆ _)
    rw [card_singleton] at i
    by_cases m : o ∈ outLeaves D (reach D X o)
    · have sink := (outLeaves_reach (reach_root ox)).mp m
      have l := card_le_card (outLeaves_subset.trans
        (sink_single (D:=D) (S:=X) (top:=o) (fun z hz d => sink ⟨z,hz,d⟩)) :
        outLeaves D (reach D X o) ⊆ _)
      rw [card_singleton] at l
      left; unfold a reachQuota;omega
    have k := chargeExact h.tree h.ori.reverse h.cut ox m
    rw [missed_reverse] at k
    change (outLeaves D (reach D X o)).card ≤ J.card + (missed D X o).card at k
    unfold a reachQuota
    omega
  have aj : a ≤ J.card := by omega
  obtain ⟨lower,_,_,upper⟩ := neighbour h e half mixed comp small aj
  change (B o u).card ≤ a at lower
  exact ⟨lower,upper (show a < J.card by omega)⟩

theorem balancedSink (h : Bad T B D R U N) (src : ∀ z, ¬D z o) (e : D o u)
    (equal : 2*(B o u).card = N+1) : ∀ z, ¬D u z := by
  classical
  by_contra! child
  have b := opposite_card h.tree h.cut (h.ori.edge e)
  rw [h.order] at b
  have ox := (h.cut (h.ori.edge e).symm).inside
  obtain ⟨q,bound⟩ := reach_lemma h.tree h.ori h.ih ox (by omega)
  have le := (sourceNeighbour h src e equal.le child q).1
  omega
end SumnerCut.Mixed

open Finset SimpleGraph SumnerUniversalTournamentConjecture
namespace SumnerCut.Mixed

theorem ofFirst {W V : Type} [Fintype W] [Fintype V] [DecidableEq V]
    {T : SimpleGraph W} {B : W → W → Finset W} {D : Digraph W}
    {R : V → V → Prop} {N : ℕ} (a : First T B D R N) :
    Bad T B D.Adj R univ N :=
  ⟨a.tree,a.branches,⟨fun _ _ => a.orient.1 _ _,fun _ _ => a.orient.2 _ _⟩,
    a.tournament,a.order,by rw [card_univ,a.host],a.bound,a.ih,a.missing⟩

theorem source_suffices
    (source : ∀ {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
      (T : SimpleGraph W) (B : W → W → Finset W) (D R) (N : ℕ),
      Bad T B D R (univ : Finset V) N → ∀ o, Centroid T B o → (∀ x, ¬D x o) → False) :
    ∀ (n : ℕ), 2 ≤ n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = n → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * n - 2 → G.IsTournament → Embeds D G := by
  apply reduction
  intro W V _ _ _ _ T B D R N a o c
  have bad := ofFirst a
  rcases pure_centroid bad c with s|s
  · exact source T B D.Adj R N bad o c s
  · exact source T B (flip D.Adj) (flip R) N bad.rev o c s

end SumnerCut.Mixed
end

section
namespace SumnerEnd

theorem last (N b C P p u H E : ℤ)
    (hb : 2 ≤ b) (hc : 0 ≤ C) (hN : N = 2*b+C)
    (hP : b-P ≤ C) (hp : p ≤ P-2) (hbP : P ≤ b-2)
    (hu : 0 ≤ u) (hup : u < p) (hH : H ≤ N-b+C-3)
    (lo : (N-1-u)*(N-u)+2*(N-1-u-H)*(u+1) ≤ 2*E)
    (hi : 2*E ≤ 2*(N+u)*(p-u)+2*(2*b-2*P-3)*b+(b-(p-u))^2) :
    False := by
  subst N
  have a : 0 ≤ 2*(u+1)*(2*b+C-b+C-3-H) := mul_nonneg (by omega) (by omega)
  have d : 0 ≤ (b-p)*(C+P-p-(b-p)) := mul_nonneg (by omega) (by omega)
  have c : 0 ≤ C*(4*b+C-2*p-2*u-3-(b-p)) := mul_nonneg hc (by omega)
  have e : 0 ≤ (P-p)*(4*b-(b-p)) := mul_nonneg (by omega) (by omega)
  linarith only [lo,hi,a,d,c,e,hb,hu]

theorem high (N M S h a d Q J H pa pd : ℤ)
    (s : S+M=N) (num : 0 ≤ h) (size : S+1+h=a) (tot : d+a=N)
    (quota : pa ≤ max (Q-h) h) (out : pd ≤ d)
    (sweep : N+1 < S+1+pa+pd) (leaves : Q+1 ≤ J)
    (noShort : H < 2*(a-J)) (descent : Q < M → 2*a < H) :
    M ≤ Q ∧ H ≤ 2*S-M-3 := by omega

theorem targets (N M b s i f u P Q H : ℤ)
    (size : N=M+b+s) (order : b ≤ M) (small : 2*s < b) (side : 0 ≤ s)
    (dir : i+f=b-1) (nonneg : 0 ≤ i) (quota : P ≤ b-2)
    (core : M ≤ Q ∧ H ≤ 2*(b+s)-M-3)
    (count : Q ≤ P+s ∧ Q ≤ b+s-1-2*i) (top : 0 ≤ u)
    (fail : u < M-s-2) :
    let p := M-s-2
    let C := N-2*b
    2 ≤ s ∧ s ≤ C ∧ b-P ≤ C ∧ p ≤ P-2 ∧ p ≤ f ∧ 2*i ≤ b-1 ∧
    H ≤ N-b+C-3 ∧ s-2 ≤ p ∧ 2*b-2 ≤ N+u := by dsimp; omega

theorem placement (N M b s i f u P Q H j m : ℤ)
    (size : N=M+b+s) (order : b ≤ M) (small : 2*s < b) (side : 0 ≤ s)
    (dir : i+f=b-1) (nonneg : 0 ≤ i) (quota : P ≤ b-2)
    (core : M ≤ Q ∧ H ≤ 2*(b+s)-M-3)
    (count : Q ≤ P+s ∧ Q ≤ b+s-1-2*i) (top : 0 ≤ u)
    (fail : u < M-s-2) (del : P+1-i ≤ j) (rest : m ≤ b-i-j) :
    let r := N-1-u
    let t := M-s-2-u
    m ≤ b-P-1 ∧ 2*i ≤ r-m ∧ i+t-j ≤ r-2*f+1 ∧ t-j ≤ i ∧
      b-P-1 ≤ r-b ∧ 2*i ≤ r-1 := by dsimp; omega

theorem all (N M b s i f u P Q J H h a d pa pd E g : ℤ)
    (size : N=M+b+s) (order : b ≤ M) (small : 2*s < b) (side : 0 ≤ s)
    (dir : i+f=b-1) (nonneg : 0 ≤ i) (quota : P ≤ b-2)
    (num : 0 ≤ h) (inc : b+s+1+h=a) (tot : d+a=N)
    (inq : pa ≤ max (Q-h) h) (out : pd ≤ d)
    (sweep : N+1 < b+s+1+pa+pd) (leaves : Q+1 ≤ J)
    (noShort : H < 2*(a-J)) (descent : Q < M → 2*a < H)
    (count : Q ≤ P+s ∧ Q ≤ b+s-1-2*i) (top : 0 ≤ u)
    (fail : u < M-s-2) (good : g ≤ 2*(b-P)-3)
    (lo : (N-1-u)*(N-u)+2*(N-1-u-H)*(u+1) ≤ 2*E)
    (hi : 2*E ≤ 2*(N+u)*(M-s-2-u)+2*g*b+(b-(M-s-2-u))^2) :
    False := by
  have core := high N M (b+s) h a d Q J H pa pd (by omega) num inc tot inq out
    sweep leaves noShort descent
  have ok := targets N M b s i f u P Q H size order small side dir nonneg quota
    core count top fail
  dsimp at ok
  apply last N b (N-2*b) P (M-s-2) u H E (by omega) (by omega) (by omega)
    (by omega) (by omega) quota top fail (by omega) lo
  have pos : 0 ≤ (2*b-2*P-3-g)*b := mul_nonneg (by omega) (by omega)
  linarith only [hi,pos]

end SumnerEnd
end

section
open Finset
namespace SumnerCut

variable {V : Type*}

def arcs (R : V → V → Prop) [DecidableRel R] (A B : Finset V) : ℤ :=
  ∑ x ∈ A, ((wins R B x).card : ℤ)

def high (R : V → V → Prop) [DecidableRel R] (U : Finset V) (N : ℤ) :=
  U.filter fun x => N ≤ ((wins R U x).card : ℤ)

def good (R : V → V → Prop) [DecidableRel R] (U : Finset V) (x : V) (b t : ℤ) :=
  (wins R U x).filter fun y =>
    b-1 ≤ ((wins R U y).card : ℤ) ∧ t ≤ ((wins R (wins (flip R) U x) y).card : ℤ)

variable {R : V → V → Prop} [DecidableRel R] {U A B : Finset V}

theorem arcs_flip : arcs (flip R) A B = arcs R B A := by
  have expand (D : V → V → Prop) [DecidableRel D] (P Q : Finset V) :
      arcs D P Q = ∑ i ∈ P, ∑ j ∈ Q, if D i j then (1 : ℤ) else 0 := by
    simp [arcs,wins]
  rw [expand,expand,sum_comm]
  rfl

theorem Tournament.internal (tour : Tournament R U) :
    2*arcs R U U = (U.card : ℤ)*((U.card : ℤ)-1) := by
  have h : ∀ i ∈ U, ((wins R U i).card : ℤ) + ((wins (flip R) U i).card : ℤ) =
      (U.card : ℤ)-1 := by
    intro i hi
    have := tour.degrees hi
    omega
  have total := sum_congr (s₁:=U) (s₂:=U) rfl h
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at total
  change arcs R U U + arcs (flip R) U U = _ at total
  rw [arcs_flip] at total
  linarith

theorem win_disjoint_add {D : Finset V} (hB : B ⊆ U) (hD : D ⊆ U)
    (sep : Disjoint B D) (x : V) :
    ((wins R B x).card : ℤ) + ((wins R D x).card : ℤ) ≤ ((wins R U x).card : ℤ) := by
  classical
  have ds : Disjoint (wins R B x) (wins R D x) :=
    sep.mono (filter_subset _ _) (filter_subset _ _)
  have incl : wins R B x ∪ wins R D x ⊆ wins R U x := by
    intro y hy
    rcases mem_union.mp hy with h|h
    · exact mem_filter.mpr ⟨hB (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    · exact mem_filter.mpr ⟨hD (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have n := card_le_card incl
  rw [card_union_of_disjoint ds] at n
  omega

theorem Tournament.allowance (tour : Tournament R U) (ha : A ⊆ U) (hb : B ⊆ U)
    (sep : Disjoint A B) (allow : V → ℤ) (d : ℤ)
    (cap : ∀ y ∈ A, allow y < ((wins R B y).card : ℤ) →
      ((wins R U y).card : ℤ) ≤ allow y + d-1) :
    2*arcs R A B ≤ 2*(∑ y ∈ A, allow y) + d^2 := by
  classical
  let D := A.filter fun y => allow y < ((wins R B y).card : ℤ)
  have hd : D ⊆ A := filter_subset _ _
  have hu := hd.trans ha
  have each : ∀ y ∈ A, ((wins R B y).card : ℤ) ≤
      allow y + (if y ∈ D then d-1-((wins R D y).card : ℤ) else 0) := by
    intro y hy
    split
    · rename_i h
      have c := cap y hy (mem_filter.mp h).2
      have := win_disjoint_add (R:=R) hb hu (sep.symm.mono_right hd) y
      omega
    · rename_i h
      have bad : ¬allow y < ((wins R B y).card : ℤ) :=
        fun e => h (mem_filter.mpr ⟨hy,e⟩)
      omega
  have h := sum_le_sum each
  have filt : A.filter (fun y => y ∈ D) = D := by
    ext y
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun e => hd e
  rw [sum_add_distrib,←sum_filter,filt,sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  change arcs R A B ≤ (∑ y ∈ A, allow y) + ((D.card : ℤ)*(d-1)-arcs R D D) at h
  have e := (tour.restrict hu).internal
  have q := sq_nonneg (d-(D.card : ℤ))
  have l : (0 : ℤ) ≤ D.card := by omega
  linarith only [h,e,q,l]

theorem Tournament.split_wins (tour : Tournament R U) {x : V} (hx : x ∈ U) :
    Disjoint (wins R U x) (wins (flip R) U x) ∧
    (∀ y ∈ wins (flip R) U x, ((wins (flip R) U y).card : ℤ) =
      ((wins (flip R) (wins R U x) y).card : ℤ) +
      ((wins (flip R) (wins (flip R) U x) y).card : ℤ)) := by
  classical
  have sep : Disjoint (wins R U x) (wins (flip R) U x) := by
    rw [disjoint_left]
    intro y hy h
    obtain ⟨a,b⟩ := mem_filter.mp hy
    have ne : x ≠ y := by rintro rfl; exact tour.irrefl hx b
    exact (tour.arc hx a ne).mp b (mem_filter.mp h).2
  refine ⟨sep, ?_⟩
  intro y hy
  have hds : Disjoint (wins (flip R) (wins R U x) y)
      (wins (flip R) (wins (flip R) U x) y) :=
    sep.mono (filter_subset _ _) (filter_subset _ _)
  have whole : wins (flip R) U y = wins (flip R) (wins R U x) y ∪
      wins (flip R) (wins (flip R) U x) y := by
    ext z
    simp only [wins,mem_filter,mem_union,flip]
    by_cases hz : z ∈ U
    · by_cases e : x=z
      · subst z
        have hn : ¬ R x y := by
          intro h
          exact disjoint_left.mp sep (mem_filter.mpr ⟨(mem_filter.mp hy).1,h⟩) hy
        simp [hn]
      · rw [tour.arc hx hz e]
        tauto
    · simp [hz]
  rw [whole, card_union_of_disjoint hds]
  omega

theorem sum_on_subset [DecidableEq V] (h : B ⊆ A) (d : ℤ) :
    (∑ y ∈ A, if y ∈ B then d else 0) = (B.card : ℤ)*d := by
  have eq : A.filter (fun y => y ∈ B) = B := by
    ext y
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun e => h e
  rw [←sum_filter,eq,sum_const,nsmul_eq_mul]

theorem Tournament.count_lower (tour : Tournament R U) {x : V} (hx : x ∈ U)
    {N u H : ℤ} (size : (U.card : ℤ) = 2*N)
    (top : ((wins R U x).card : ℤ) = N+u) (pos : 0 ≤ u)
    (mx : ∀ y ∈ U, ((wins R U y).card : ℤ) ≤ N+u)
    (num : ((high R U N).card : ℤ) ≤ H) :
    (N-1-u)*(N-u)+2*(N-1-u-H)*(u+1) ≤
      2 * arcs R (wins R U x) (wins (flip R) U x) := by
  classical
  let A := wins R U x
  let B := wins (flip R) U x
  let T := B ∩ high R U N
  have sub : B ⊆ U := filter_subset _ _
  have r : (B.card : ℤ) = N-1-u := by
    have := tour.degrees hx
    dsimp [B]
    omega
  have hd := (tour.split_wins hx).2
  have each : ∀ y ∈ B, N - (if y ∈ T then u+1 else 0) ≤
      ((wins (flip R) A y).card : ℤ) + ((wins (flip R) B y).card : ℤ) := by
    intro y hy
    have := tour.degrees (sub hy)
    have hm := mx y (sub hy)
    change _ ≤ ((wins (flip R) (wins R U x) y).card : ℤ) +
        ((wins (flip R) (wins (flip R) U x) y).card : ℤ)
    rw [←hd y hy]
    split
    · omega
    · rename_i e
      have hi : ¬N ≤ ((wins R U y).card : ℤ) :=
        fun n => e (mem_inter.mpr ⟨hy,mem_filter.mpr ⟨sub hy,n⟩⟩)
      omega
  have tot := sum_le_sum each
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_on_subset (show T ⊆ B from inter_subset_left),
    sum_add_distrib] at tot
  change (B.card : ℤ)*N - (T.card : ℤ)*(u+1) ≤ arcs (flip R) B A + arcs (flip R) B B at tot
  have inn := (tour.restrict sub).internal
  rw [arcs_flip,arcs_flip,r] at tot
  rw [r] at inn
  have hnum : (T.card : ℤ) ≤ H := by
    have := card_le_card (show T ⊆ high R U N from inter_subset_right)
    omega
  have mul := mul_le_mul_of_nonneg_right hnum (by omega : 0 ≤ u+1)
  change _ ≤ 2*arcs R A B
  linarith only [tot,inn,mul]

theorem Tournament.count_upper (tour : Tournament R U) {x : V} (hx : x ∈ U)
    {z b t f g : ℤ} (top : ((wins R U x).card : ℤ) = z)
    (small : f ≤ b) (pos : 0 ≤ b)
    (direct : ∀ y ∈ wins R U x, 2*f ≤ ((wins R U y).card : ℤ) →
      ((wins R (wins (flip R) U x) y).card : ℤ) < f+t)
    (num : ((good R U x b t).card : ℤ) ≤ g) :
    2 * arcs R (wins R U x) (wins (flip R) U x) ≤ 2*z*t + 2*g*b + (b-t)^2 := by
  classical
  let A := wins R U x
  let B := wins (flip R) U x
  let G := good R U x b t
  have sub : G ⊆ A := filter_subset _ _
  let allow := fun y => t + if y ∈ G then b else 0
  have cap : ∀ y ∈ A, allow y < ((wins R B y).card : ℤ) →
      ((wins R U y).card : ℤ) ≤ allow y + (b-t)-1 := by
    intro y hy e
    by_cases h : y ∈ G
    · simp only [allow,if_pos h] at *
      have d := direct y hy
      dsimp [B] at e
      omega
    · simp only [allow,if_neg h] at *
      have weak : ¬(b-1 ≤ ((wins R U y).card : ℤ) ∧ t ≤ ((wins R B y).card : ℤ)) :=
        fun n => h (mem_filter.mpr ⟨hy,n⟩)
      omega
  have result := tour.allowance (filter_subset _ _) (filter_subset _ _)
    (tour.split_wins hx).1 allow (b-t) cap
  have eq : (∑ y ∈ A, allow y) = z*t+(G.card : ℤ)*b := by
    dsimp [allow]
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_on_subset sub]
    dsimp [A]
    rw [top]
  change 2 * arcs R A B ≤ 2*(∑ y ∈ A, allow y)+(b-t)^2 at result
  rw [eq] at result
  change 2 * arcs R A B ≤ _
  have mul := mul_le_mul_of_nonneg_right num pos
  dsimp [G] at result
  linarith only [result,mul]

theorem Tournament.counts (tour : Tournament R U) {x : V} (hx : x ∈ U)
    {N u H b t f g : ℤ} (size : (U.card : ℤ) = 2*N)
    (top : ((wins R U x).card : ℤ) = N+u) (pos : 0 ≤ u)
    (mx : ∀ y ∈ U, ((wins R U y).card : ℤ) ≤ N+u)
    (num : ((high R U N).card : ℤ) ≤ H)
    (small : f ≤ b) (nn : 0 ≤ b)
    (direct : ∀ y ∈ wins R U x, 2*f ≤ ((wins R U y).card : ℤ) →
      ((wins R (wins (flip R) U x) y).card : ℤ) < f+t)
    (bound : ((good R U x b t).card : ℤ) ≤ g) :
    let E := arcs R (wins R U x) (wins (flip R) U x)
    (N-1-u)*(N-u)+2*(N-1-u-H)*(u+1) ≤ 2*E ∧
      2*E ≤ 2*(N+u)*t+2*g*b+(b-t)^2 :=
  ⟨tour.count_lower hx size top pos mx num, tour.count_upper hx top small nn direct bound⟩

theorem Tournament.endgame (tour : Tournament R U) {x : V} (hx : x ∈ U)
    {N M b s i f u P Q J h a d pa pd : ℤ}
    (host : (U.card : ℤ) = 2*N) (maxAt : ((wins R U x).card : ℤ) = N+u)
    (mx : ∀ y ∈ U, ((wins R U y).card : ℤ) ≤ N+u)
    (size : N=M+b+s) (order : b ≤ M) (small : 2*s < b) (side : 0 ≤ s)
    (dir : i+f=b-1) (nonneg : 0 ≤ i) (quota : P ≤ b-2)
    (num : 0 ≤ h) (inc : b+s+1+h=a) (tot : d+a=N)
    (inq : pa ≤ max (Q-h) h) (out : pd ≤ d)
    (sweep : N+1 < b+s+1+pa+pd) (leaves : Q+1 ≤ J)
    (noShort : ((high R U N).card : ℤ) < 2*(a-J))
    (descent : Q < M → 2*a < ((high R U N).card : ℤ))
    (count : Q ≤ P+s ∧ Q ≤ b+s-1-2*i) (top : 0 ≤ u)
    (fail : u < M-s-2)
    (direct : ∀ y ∈ wins R U x, 2*f ≤ ((wins R U y).card : ℤ) →
      ((wins R (wins (flip R) U x) y).card : ℤ) < f+(M-s-2-u))
    (bound : ((good R U x b (M-s-2-u)).card : ℤ) ≤ 2*(b-P)-3) :
    False := by
  have hgood := tour.counts hx host maxAt top mx (le_refl _) (by omega : f ≤ b)
    (by omega : 0 ≤ b) direct (le_refl _)
  exact SumnerEnd.all N M b s i f u P Q J _ h a d pa pd _ _
    size order small side dir nonneg quota num inc tot inq out sweep leaves noShort
    descent count top fail bound hgood.1 hgood.2

end SumnerCut
end

section
namespace SinkCut

theorem host (m k s d N n h : ℤ)
    (hd : d = m+s) (hN : N = m+k+s) (hn : n = N+1) (hh : h = n+(d+1)-2) :
    h = 2*d+k ∧ h-(s+2) = n+(m-1)-2 ∧
      (∀ A : ℤ, h-(N-A) = d+A) := by
  constructor
  · omega
  constructor
  · omega
  intro A
  omega

theorem quota (m k s P q : ℤ)
    (gt : 2*s < k) (lo : 3 ≤ k) (cap : m ≤ k+s+1)
    (size : P ≤ m-2) (hq : q ≤ max 0 (max (P-s) (s-2))) :
    q ≤ k-1 := by omega

theorem low (m k s N A l R : ℤ)
    (mh : 2*s < m) (kh : 2*s < k) (lo : 0 ≤ s)
    (hN : N = m+k+s) (size : A ≤ m-3) (num : m+s+1 ≤ R)
    (count : l ≤ 2*s+1) :
    2*s < N-A ∧ 2*m ≤ 2*R-(l+1) ∧ 2*s+2 ≤ R := by omega

theorem charge (P e J LP LB LF tB tF cB cF : ℤ)
    (p : P = LB-cB-1) (q : e = LP+LF-cF-2)
    (terB : LB ≤ J+tB) (terF : LF ≤ J+tF)
    (outB : tB+LP-1 ≤ cB) (outF : tF-1 ≤ cF) :
    P+e ≤ 2*J-1 := by omega

theorem leaves (m k s N d A P q J : ℤ)
    (hd : d = m+s) (hN : N = m+k+s) (gt : 2*s < k) (cap : m ≤ k+s+1)
    (size : A ≤ m-3) (hq : q ≤ P) (dlt : k < A+q)
    (charge : P+A ≤ 2*J-1) :
    k+2 ≤ 2*J ∧ s < J ∧ d-J ≤ N-A := by omega

theorem marks (m k s P q A J L d Q g h : ℤ)
    (lo : 3 ≤ k) (cap : k ≤ m+s+1) (hd : d = m+s)
    (hh : h = 2*d+k) (gq : d+Q ≤ g) (nonneg : 0 ≤ Q)
    (hq : q ≤ P) (dlt : k < A+q) (charge : P+A ≤ 2*J-1)
    (nleaves : J ≤ L) (few : 2*L < d-Q) (child : A ≤ L-1) :
    2*A ≤ d-Q-3 ∧ 6 ≤ d ∧ h < 4*(g-1) ∧ 2 ≤ g := by omega

theorem branch_X (M K s N A P q J L h δ : ℤ)
    (gt : 2*s < K) (cap : M ≤ K+s+1) (hN : N = M+K+s)
    (hh : h = 2*M+2*s+K) (hq : q ≤ P) (dlt : δ = A+q-K)
    (charge : P+A ≤ 2*J-1) (nleaves : J ≤ L)
    (few : 2*L < M+s-(s+1)) (child : A ≤ L-1) :
    δ ≤ s-2 ∧ 4*(s+δ) < 4*(N-A)-h-4 := by omega

theorem branch_Y (M K s N A P q J L h δ : ℤ)
    (gt : 2*s < K) (cap : K ≤ M) (hN : N = M+K+s)
    (hh : h = 2*K+2*s+M) (hq : q ≤ max 0 (max (P-s) (s-2)))
    (dlt : δ = A+q-M) (pos : 0 < δ) (base : A ≤ K-3)
    (charge : P+A ≤ 2*J-1) (nleaves : J ≤ L)
    (few : 2*L < K+s) (child : A ≤ L-1) :
    q ≤ s-2 ∧ 2*δ ≤ s ∧ 4*(s+δ) < 4*(N-A)-h-4 := by omega

theorem difference (a g : ℤ) : 4*a*(g-a) ≤ g*g := by
  nlinarith [sq_nonneg (2*a-g)]

theorem pair (g h D C : ℤ)
    (num : 2 ≤ g) (enough : h < 4*(g-1)) (slack : 4*C ≤ 4*D-h-4)
    (failure : 4*(D-C)*g*(g-1) ≤ h*g*g) :
    False := by
  have h₁ := mul_le_mul_of_nonneg_right (show h+4 ≤ 4*(D-C) by omega)
    (show 0 ≤ g-1 by omega)
  have h₂ := mul_lt_mul_of_pos_right (show h*g < 4*(D-C)*(g-1) by
    nlinarith only [h₁,enough]) (show 0 < g by omega)
  nlinarith only [h₂,failure]

theorem finish (m k s d A q δ : ℤ)
    (hd : d = m+s) (dlt : δ = A+q-k) :
    d+k-q-1-(s-δ) = m-1+A := by omega

theorem mixed (M K s N u Q i f p : ℤ)
    (gt : 2*s < K) (lo : 3 ≤ K) (cap : K ≤ M)
    (cent : M ≤ K+s+1) (hN : N = M+K+s) (hn : 0 ≤ s)
    (hQ : Q = s+1) (size : f = K-1-i)
    (small : p ≤ max (Q-i) i) (sweep : N+1 < N-K+1+p+f)
    (miss : u < max 0 (max (M-2-(K+s)) (max (K-2-s) (s-2))))
    (gap : N-1-u < N-K+1+i+p) : False := by omega

end SinkCut
end

section
namespace SumnerNeighbour

open Finset

variable {α β : Type*} [DecidableEq β]

def diff (F : α → Finset β) (i j : α) : ℤ := ((F i \ F j).card : ℤ)

private theorem diff_sum (U : Finset β) (F : α → Finset β)
    {i : α} (sub : F i ⊆ U) (j : α) :
    diff F i j =
      ∑ x ∈ U, if x ∈ F i then (if x ∈ F j then 0 else (1:ℤ)) else 0 := by
  have h : {x ∈ U | x ∈ F i ∧ x ∉ F j} = F i \ F j := by
    ext x
    simp only [mem_filter, mem_sdiff]
    exact ⟨fun h => h.2, fun h => ⟨sub h.1, h⟩⟩
  calc
    _ = ∑ x ∈ U, if x ∈ F i ∧ x ∉ F j then (1:ℤ) else 0 := by
      rw [sum_boole, h]
      rfl
    _ = _ := by
      refine sum_congr rfl (fun x _ => ?_)
      by_cases hi : x ∈ F i <;> by_cases hj : x ∈ F j <;> simp [hi,hj]

private theorem point_bound (I : Finset α) (F : α → Finset β) (x : β) :
    4*(∑ i ∈ I, ∑ j ∈ I,
      if x ∈ F i then (if x ∈ F j then 0 else (1:ℤ)) else 0)
      ≤ (I.card : ℤ)*I.card := by
  have h : (∑ j ∈ I, if x ∈ F j then 0 else (1:ℤ)) =
      ((I.filter fun j => x ∉ F j).card : ℤ) := by
    simp_rw [← ite_not (x ∈ F _)]
    rw [sum_boole]
  have c := card_filter_add_card_filter_not (s := I) (fun i => x ∈ F i)
  simp_rw [sum_ite_irrel, h, sum_const_zero]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hc : (I.card : ℤ) = (I.filter (fun i => x ∈ F i)).card +
      ((I.filter fun i => x ∉ F i).card : ℤ) := by omega
  rw [hc]
  nlinarith [sq_nonneg (((I.filter (fun i => x ∈ F i)).card : ℤ)
    - ((I.filter fun i => x ∉ F i).card : ℤ))]

theorem sum_diff (I : Finset α) (U : Finset β) (F : α → Finset β)
    (sub : ∀ i ∈ I, F i ⊆ U) :
    4*(∑ i ∈ I, ∑ j ∈ I, diff F i j)
      ≤ (U.card:ℤ) * ((I.card:ℤ)*I.card) := by
  have hs : (∑ i ∈ I, ∑ j ∈ I, diff F i j) =
      ∑ i ∈ I, ∑ j ∈ I, ∑ x ∈ U,
      if x ∈ F i then (if x ∈ F j then 0 else (1:ℤ)) else 0 := by
    refine sum_congr rfl (fun i hi => ?_)
    exact sum_congr rfl (fun j _ => diff_sum U F (sub i hi) j)
  rw [hs, sum_comm_cycle, mul_sum]
  calc
    _ ≤ ∑ _ ∈ U, ((I.card:ℤ)*I.card) :=
      sum_le_sum (fun x _ => point_bound I F x)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem pair (I : Finset α) (U : Finset β) (F : α → Finset β)
    (sub : ∀ i ∈ I, F i ⊆ U) (size : 2 ≤ I.card) :
    ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧
      2*((I.card:ℤ)-1)*(diff F i j + diff F j i) ≤ (U.card:ℤ)*I.card := by
  classical
  by_contra! bad
  have hpos : 0 < (I.card:ℤ)-1 := by omega
  have row (i : α) (hi : i ∈ I) :
      (U.card:ℤ)*I.card < 2*(∑ j ∈ I, (diff F i j + diff F j i)) := by
    have hn : (I.erase i).Nonempty := by
      rw [← card_pos, card_erase_of_mem hi]
      omega
    have hlt : (∑ _ ∈ I.erase i, (U.card:ℤ)*I.card) <
        ∑ j ∈ I.erase i, 2*((I.card:ℤ)-1)*(diff F i j + diff F j i) :=
      sum_lt_sum_of_nonempty hn (fun j hj =>
        bad i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm)
    have heq := sum_erase_add I (fun j => diff F i j + diff F j i) hi
    have did : diff F i i = 0 := by simp [diff]
    rw [did, zero_add, add_zero] at heq
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem hi, Int.natCast_sub (by omega),
      Int.natCast_one, ← mul_sum, heq] at hlt
    apply (mul_lt_mul_iff_right₀ hpos).mp
    nlinarith only [hlt]
  have hlt : (∑ _ ∈ I, (U.card:ℤ)*I.card) <
      ∑ i ∈ I, 2*(∑ j ∈ I, (diff F i j + diff F j i)) :=
    sum_lt_sum_of_nonempty (card_pos.mp (by omega)) row
  simp_rw [sum_add_distrib] at hlt
  rw [sum_const, nsmul_eq_mul, ← mul_sum, sum_add_distrib,
    sum_comm (f := fun i j => diff F j i)] at hlt
  nlinarith only [hlt, sum_diff I U F sub]

private theorem split (F : α → Finset β) (i j : α) :
    diff F i j + ((F i ∩ F j).card:ℤ) = (F i).card ∧
    diff F j i + ((F i ∩ F j).card:ℤ) = (F j).card := by
  have hi := card_sdiff_add_card_inter (F i) (F j)
  have hj := card_sdiff_add_card_inter (F j) (F i)
  rw [inter_comm] at hj
  unfold diff
  omega

theorem overlap (I : Finset α) (U : Finset β) (F : α → Finset β)
    (sub : ∀ i ∈ I, F i ⊆ U) (size : 2 ≤ I.card)
    (D C : ℤ) (lower : ∀ i ∈ I, D ≤ ((F i).card:ℤ))
    (avg : (U.card:ℤ)*I.card < 4*(D-C)*((I.card:ℤ)-1)) :
    ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ C < ((F i ∩ F j).card:ℤ) := by
  obtain ⟨i, hi, j, hj, ne, bd⟩ := pair I U F sub size
  refine ⟨i, hi, j, hj, ne, ?_⟩
  by_contra! fail
  have bound : 2*(D-C) ≤ diff F i j + diff F j i := by
    have := split F i j
    have := lower i hi
    have := lower j hj
    omega
  have prod := mul_le_mul_of_nonneg_left bound (show 0 ≤ (I.card:ℤ)-1 by omega)
  nlinarith only [prod, bd, avg]

theorem close (I : Finset α) (U : Finset β) (F : α → Finset β)
    (sub : ∀ i ∈ I, F i ⊆ U) (size : 2 ≤ I.card)
    (l m A : ℤ) (width : ∀ i ∈ I, l ≤ ((F i).card:ℤ) ∧ ((F i).card:ℤ) ≤ l+m)
    (avg : (U.card:ℤ)*I.card < (4*A-2*m)*((I.card:ℤ)-1)) :
    ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧
      ((F i \ F j).card:ℤ) < A ∧ ((F j \ F i).card:ℤ) < A := by
  obtain ⟨i, hi, j, hj, ne, bd⟩ := pair I U F sub size
  refine ⟨i, hi, j, hj, ne, ?_⟩
  have bound : diff F i j + diff F j i < 2*A-m := by
    by_contra! fail
    have prod := mul_le_mul_of_nonneg_left fail (show 0 ≤ (I.card:ℤ)-1 by omega)
    nlinarith only [prod, bd, avg]
  have hi' := width i hi
  have hj' := width j hj
  have hs := split F i j
  unfold diff at bound hs
  omega

private theorem score_split (R C W : Finset β) (u : β) (hu : u ∈ C)
    (free : u ∉ W) :
    ((W ∩ R).card : ℤ) ≤ C.card-1 + ((W ∩ (R \ C)).card : ℤ) := by
  have hs : W ∩ R ⊆ C.erase u ∪ (W ∩ (R \ C)) := by
    intro x hx
    obtain ⟨hw, hr⟩ := mem_inter.mp hx
    by_cases hc : x ∈ C
    · have hne : x ≠ u := by
        intro he
        exact free (he ▸ hw)
      exact mem_union.mpr (.inl (mem_erase.mpr ⟨hne,hc⟩))
    · exact mem_union.mpr (.inr (mem_inter.mpr ⟨hw,mem_sdiff.mpr ⟨hr,hc⟩⟩))
  have le := (card_le_card hs).trans (card_union_le _ _)
  have : 0 < C.card := card_pos.mpr ⟨u,hu⟩
  rw [card_erase_of_mem hu] at le
  omega

private theorem threshold (K M s S h q f A m r : ℤ)
    (sizes : S = K+s) (lo : 3 ≤ K) (major : K ≤ M)
    (rel : 4*S < 5*M) (host : h = 2*S+M) (budget : q ≤ s-2)
    (out : 0 ≤ f) (req : A = M+2*f+3) (width : m = K+q-1-A)
    (pos : 0 ≤ m) (count : S-1 ≤ 2*(r-1+2*f)) :
    2 ≤ r ∧ h*r < (4*A-2*m)*(r-1) := by
  have nr : M+12 ≤ 3*r := by omega
  have margin : 24+12*f ≤ 4*A-h-2*m := by omega
  have n : 2 ≤ r := by omega
  refine ⟨n, ?_⟩
  have t := mul_le_mul_of_nonneg_left margin (show 0 ≤ r by omega)
  nlinarith [mul_nonneg out (show 0 ≤ r-1 by omega)]

theorem complementary
    (R U : Finset β) (F : β → Finset β) (u : β)
    (K M s S h i f P q e J : ℤ)
    (sizes : S = K+s) (lo : 3 ≤ K) (major : K ≤ M) (minor : 2*s < K)
    (rel : 4*S < 5*M) (host : h = 2*S+M) (cardU : (U.card:ℤ) = h)
    (out : 0 ≤ f) (groups : i+f = K-1)
    (basic : P ≤ K-2) (last : q ≤ P) (first : q ≤ max 0 (max (P-s) (s-2)))
    (exceptional : M-q < e) (cap : e ≤ i-2)
    (charge : P+e ≤ K-i+2*J-2)
    (sub : ∀ x ∈ R, F x ⊆ U)
    (orient : ∀ x ∈ R, ∀ y ∈ R, x ≠ y →
      (y ∈ F x ∧ x ∉ F y) ∨ (x ∈ F y ∧ y ∉ F x))
    (hu : u ∈ R) (free : u ∉ F u)
    (forward : S-1 ≤ 2*((F u ∩ R).card : ℤ))
    (scores : ∀ x ∈ R, ((F x).card : ℤ) < S+q) :
    2*S-2*J ≤ S+1 ∨
    S+e ≤ h-1-(F u).card ∨
    (2*f ≤ ((F u).card:ℤ)-s ∧ i+e ≤ h-2-(F u).card-s) ∨
    (∃ x ∈ R, ∃ W : Finset β, W ⊆ F x ∩ R ∧ 2*f+1 ≤ (W.card:ℤ) ∧
      2*s ≤ ((F x).card:ℤ)-f-1 ∧
      ∀ y ∈ W, i+e ≤ h-2-(F y).card-s-f ∨
        (2*f ≤ ((F y).card:ℤ)-s ∧ i+e ≤ h-2-(F y).card-s)) ∨
    (∃ x ∈ R, ∃ y ∈ R, y ∈ F x ∧ x ∉ F y ∧ ∃ δ : ℤ,
      1 ≤ δ ∧ δ ≤ s ∧ 2*s ≤ ((F x).card:ℤ)-1 ∧
      s+δ ≤ ((F x ∩ F y).card:ℤ) ∧ 2*f ≤ ((F y).card:ℤ)-s ∧
      i+e ≤ h-2-(F y).card-(s-δ)) := by
  let A := M+2*f+3
  let C := R.filter (fun x => s+A ≤ ((F x).card:ℤ))
  have positive : 0 < q := by omega
  have slack : s ≤ M-q := by omega
  by_cases few : 2*S-2*J ≤ S+1
  · exact Or.inl few
  right
  by_cases restore : S+e ≤ h-1-(F u).card
  · exact Or.inl restore
  right
  have su := scores u hu
  have fu : 2*f ≤ ((F u).card:ℤ)-s := by omega
  by_cases replace : i+e ≤ h-2-(F u).card-s
  · exact Or.inl ⟨fu,replace⟩
  right
  have budget : q ≤ s-2 := by omega
  have uc : u ∈ C := by
    apply mem_filter.mpr
    exact ⟨hu, by dsimp [A]; omega⟩
  by_cases many : 2*f+1 ≤ ((F u ∩ (R \ C)).card:ℤ)
  · left
    refine ⟨u, hu, F u ∩ (R \ C), ?_, many, ?_, ?_⟩
    · exact inter_subset_inter (by exact Subset.rfl) sdiff_subset
    · have hc := (mem_filter.mp uc).2
      dsimp [A] at hc
      omega
    · intro y hy
      have hy' := mem_sdiff.mp (mem_inter.mp hy).2
      have low : ((F y).card:ℤ) < s+A := by
        by_contra! high
        exact hy'.2 (mem_filter.mpr ⟨hy'.1,high⟩)
      dsimp [A] at low
      omega
  right
  have rcount : S-1 ≤ 2*((C.card:ℤ)-1+2*f) := by
    have := score_split R C (F u) u uc free
    omega
  let m := K+q-1-A
  have width (x : β) (hx : x ∈ C) :
      s+A ≤ ((F x).card:ℤ) ∧ ((F x).card:ℤ) ≤ s+A+m := by
    obtain ⟨hr, lower⟩ := mem_filter.mp hx
    refine ⟨lower, ?_⟩
    have := scores x hr
    dsimp [m]
    omega
  have nm : 0 ≤ m := by
    have := width u uc
    omega
  obtain ⟨nr, avg⟩ := threshold K M s S h q f A m C.card sizes lo major
    rel host budget out rfl rfl nm rcount
  rw [← cardU] at avg
  have csub (x : β) (hx : x ∈ C) := sub x (mem_filter.mp hx).1
  obtain ⟨x, hx, y, hy, ne, dx, dy⟩ :=
    close C U F csub (by omega) (s+A) m A width avg
  have usePair (a b : β) (ha : a ∈ C) (hb : b ∈ C)
      (db : ((F b \ F a).card:ℤ) < A) :
      ∃ δ : ℤ, 1 ≤ δ ∧ δ ≤ s ∧ 2*s ≤ ((F a).card:ℤ)-1 ∧
        s+δ ≤ ((F a ∩ F b).card:ℤ) ∧ 2*f ≤ ((F b).card:ℤ)-s ∧
        i+e ≤ h-2-(F b).card-(s-δ) := by
    obtain ⟨_, da⟩ := mem_filter.mp ha
    obtain ⟨hr, eb⟩ := mem_filter.mp hb
    have sb := scores b hr
    have common := card_sdiff_add_card_inter (F b) (F a)
    rw [inter_comm] at common
    refine ⟨((F b).card:ℤ)-s-A+1, ?_⟩
    dsimp [A] at da eb db ⊢
    omega
  have xr := (mem_filter.mp hx).1
  have yr := (mem_filter.mp hy).1
  rcases orient x xr y yr ne with edge | edge
  · exact ⟨x, xr, y, yr, edge.1, edge.2, usePair x y hx hy dy⟩
  · exact ⟨y, yr, x, xr, edge.1, edge.2, usePair y x hy hx dx⟩

end SumnerNeighbour
end

section
namespace SumnerSinkPairs

open Finset

variable {β : Type*} [DecidableEq β]

def DirectedOn (R : Finset β) (F : β → Finset β) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R, x ≠ y →
    (y ∈ F x ∧ x ∉ F y) ∨ (x ∈ F y ∧ y ∉ F x)

theorem internal (L : Finset β) (F : β → Finset β)
    (orient : DirectedOn L F) (free : ∀ x ∈ L, x ∉ F x) :
    2*(∑ x ∈ L, ((F x ∩ L).card:ℤ)) = (L.card:ℤ)*(L.card-1:ℤ) := by
  let w := fun x y => if y ∈ F x then (1:ℤ) else 0
  have pair (x : β) (hx : x ∈ L) (y : β) (hy : y ∈ L) :
      w x y + w y x = 1 - (if x = y then 1 else 0) := by
    by_cases he : x = y
    · subst y
      simp [w,free x hx]
    rcases orient x hx y hy he with ⟨h,h'⟩ | ⟨h,h'⟩ <;> simp [w,h,h',he]
  have total : (∑ x ∈ L, ∑ y ∈ L, (w x y + w y x)) =
      ∑ _ ∈ L, ((L.card:ℤ)-1) := by
    refine sum_congr rfl (fun x hx => ?_)
    rw [sum_congr rfl (pair x hx), sum_sub_distrib, sum_const, nsmul_eq_mul,
      mul_one, sum_ite_eq, if_pos hx]
  have row (x : β) : (∑ y ∈ L, w x y) = ((F x ∩ L).card:ℤ) := by
    dsimp [w]
    rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_one, inter_comm]
  simp_rw [sum_add_distrib] at total
  rw [sum_const, nsmul_eq_mul, sum_comm (f := fun x y => w y x)] at total
  simp_rw [row] at total
  linarith only [total]

private theorem low_empty (R : Finset β) (F : β → Finset β)
    (orient : DirectedOn R F) (free : ∀ x ∈ R, x ∉ F x)
    (s D : ℤ) (many : 3*s+1 < (R.card:ℤ)) (large : 2*s < D)
    (avoid : ∀ x ∈ R, ∀ y ∈ R, y ∈ F x →
      2*s < ((F x).card:ℤ) → D ≤ ((F y).card:ℤ))
    (few : ((R.filter (fun x => ((F x).card:ℤ) ≤ 2*s)).card:ℤ) ≤ 2*s+1) :
    ∀ x ∈ R, 2*s < ((F x).card:ℤ) := by
  let L := R.filter (fun x => ((F x).card:ℤ) ≤ 2*s)
  change (L.card:ℤ) ≤ 2*s+1 at few
  have sub : L ⊆ R := filter_subset _ _
  have row (x : β) (hx : x ∈ L) :
      ((F x ∩ L).card:ℤ) ≤ 2*s-R.card+L.card := by
    have hlt := (mem_filter.mp hx).2
    have covers : R \ L ⊆ F x \ L := by
      intro y hy
      obtain ⟨yr, yl⟩ := mem_sdiff.mp hy
      have ne : x ≠ y := by intro e; exact yl (e ▸ hx)
      have high : 2*s < ((F y).card:ℤ) := by
        by_contra! h
        exact yl (mem_filter.mpr ⟨yr,h⟩)
      refine mem_sdiff.mpr ⟨?_, yl⟩
      rcases orient x (sub hx) y yr ne with edge | edge
      · exact edge.1
      have := avoid y yr x (sub hx) edge.1 high
      omega
    have le := card_le_card covers
    rw [card_sdiff_of_subset sub] at le
    have count := card_sdiff_add_card_inter (F x) L
    omega
  have tot := sum_le_sum row
  rw [sum_const,nsmul_eq_mul] at tot
  have inL := internal L F
    (fun x hx y hy n => orient x (sub hx) y (sub hy) n) (fun x hx => free x (sub hx))
  intro x hx
  by_contra! low
  have n : 0 < (L.card:ℤ) := by
    have p : 0 < L.card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,low⟩⟩
    omega
  have delta : 0 < 2*(R.card:ℤ)-4*s-L.card-1 := by omega
  nlinarith only [inL,tot,mul_pos n delta]

theorem sink_cut
    (R U : Finset β) (F : β → Finset β)
    (m k s d N h P q A J L Q : ℤ)
    (klo : 3 ≤ k) (nn : 0 ≤ s)
    (mgt : 2*s < m) (kgt : 2*s < k)
    (branch : (k ≤ m ∧ m ≤ k+s+1 ∧ Q = s+1 ∧ 0 < P) ∨
      (m ≤ k ∧ k ≤ m+s+1 ∧ Q = 0))
    (hd : d = m+s) (hN : N = m+k+s) (hh : h = 2*d+k)
    (cardR : (R.card:ℤ) = d+1+Q) (cardU : (U.card:ℤ) = h)
    (basic : P ≤ m-2) (last : q ≤ P) (first : q ≤ max 0 (max (P-s) (s-2)))
    (child : A ≤ m-3) (charge : 0 < A → 0 < P → P+A ≤ 2*J-1)
    (nleaves : J ≤ L) (leaves : A ≤ L-1)
    (sub : ∀ x ∈ R, F x ⊆ U)
    (orient : DirectedOn R F) (free : ∀ x ∈ R, x ∉ F x) :
    (∃ x ∈ R, d+q ≤ ((F x).card:ℤ)) ∨
    (A ≤ k-q ∧ ∀ x ∈ R, d+A ≤ h-1-(F x).card) ∨
    (∃ x ∈ R, ∃ y ∈ R, y ∈ F x ∧ 2*s+1 ≤ ((F x).card:ℤ) ∧
      d+A ≤ h-1-(F y).card) ∨
    (∃ W ⊆ R, 2*s+2 ≤ (W.card:ℤ) ∧ ∀ y ∈ W, d+A ≤ h-1-(F y).card) ∨
    (∃ W ⊆ R, 2*(d-L) ≤ (W.card:ℤ) ∧ ∀ y ∈ W,
      d-J ≤ ((F y).card:ℤ) ∧ d ≤ h-1-(F y).card) ∨
    (∃ x ∈ R, ∃ y ∈ R, y ∈ F x ∧ x ∉ F y ∧ ∃ δ : ℤ,
      1 ≤ δ ∧ δ ≤ s ∧ 2*s+1 ≤ ((F x).card:ℤ) ∧
      s+δ ≤ ((F x ∩ F y).card:ℤ) ∧ m-1+A ≤ h-2-(F y).card-(s-δ)) := by
  have cap : m ≤ k+s+1 := by omega
  have rev : k ≤ m+s+1 := by omega
  have nq : 0 ≤ Q := by omega
  have budget := SinkCut.quota m k s P q kgt klo cap basic first
  by_cases direct : ∃ x ∈ R, d+q ≤ ((F x).card:ℤ)
  · exact Or.inl direct
  right
  have low (x : β) (hx : x ∈ R) : d+k-q ≤ h-1-(F x).card := by
    have : ((F x).card:ℤ) < d+q :=
      lt_of_not_ge (fun ge => direct ⟨x,hx,ge⟩)
    omega
  by_cases enough : A ≤ k-q
  · exact Or.inl ⟨enough,fun x hx => by have := low x hx; omega⟩
  right
  by_cases adj : ∃ x ∈ R, ∃ y ∈ R, y ∈ F x ∧ 2*s+1 ≤ ((F x).card:ℤ) ∧
      d+A ≤ h-1-(F y).card
  · exact Or.inl adj
  right
  have avoid (x : β) (hx : x ∈ R) (y : β) (hy : y ∈ R)
      (edge : y ∈ F x) (score : 2*s < ((F x).card:ℤ)) :
      N-A ≤ ((F y).card:ℤ) := by
    by_contra! bad
    exact adj ⟨x,hx,y,hy,edge,by omega,by omega⟩
  let B := R.filter (fun x => ((F x).card:ℤ) ≤ 2*s)
  by_cases many : 2*s+2 ≤ (B.card:ℤ)
  · left
    refine ⟨B, filter_subset _ _, many, fun y hy => ?_⟩
    have := (mem_filter.mp hy).2
    omega
  right
  have score := low_empty R F orient free s (N-A) (by omega) (by omega)
    avoid (show (B.card:ℤ) ≤ 2*s+1 by omega)
  let G := R.filter (fun x => N-A ≤ ((F x).card:ℤ))
  have gsub : G ⊆ R := filter_subset _ _
  have ones : (R \ G).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xr,xg⟩ := mem_sdiff.mp hx
    obtain ⟨yr,yg⟩ := mem_sdiff.mp hy
    by_contra ne
    rcases orient x xr y yr ne with edge | edge
    · exact yg (mem_filter.mpr ⟨yr,avoid x xr y yr edge.1 (score x xr)⟩)
    · exact xg (mem_filter.mpr ⟨xr,avoid y yr x xr edge.1 (score y yr)⟩)
  rw [card_sdiff_of_subset gsub] at ones
  have gc : d+Q ≤ (G.card:ℤ) := by omega
  have chg := charge (by omega) (by omega)
  have restore := SinkCut.leaves m k s N d A P q J hd hN kgt cap child last
    (by omega) chg
  by_cases small : 2*(d-L) ≤ d+Q
  · left
    refine ⟨G, gsub, by omega, fun y hy => ?_⟩
    have := (mem_filter.mp hy).2
    have := low y (gsub hy)
    omega
  right
  let δ := A+q-k
  have pos : 0 < δ := by dsimp [δ]; omega
  have fmt : δ ≤ s ∧ 4*(s+δ) < 4*(N-A)-h-4 := by
    rcases branch with ⟨_,_,hq,_⟩ | ⟨le,_,hq⟩
    · have := SinkCut.branch_X m k s N A P q J L h δ kgt cap hN
        (by omega) last rfl chg nleaves (by omega) leaves
      omega
    · have := SinkCut.branch_Y k m s N A P q J L h δ mgt le (by omega)
        (by omega) first rfl pos child chg nleaves (by omega) leaves
      omega
  have bounds := SinkCut.marks m k s P q A J L d Q G.card h klo rev hd hh gc
    nq last (by omega) chg nleaves (by omega) leaves
  have avg : (U.card:ℤ)*G.card < 4*(N-A-(s+δ))*((G.card:ℤ)-1) := by
    have p := mul_le_mul_of_nonneg_right
      (show h+4 ≤ 4*(N-A-(s+δ)) by omega) (show 0 ≤ (G.card:ℤ)-1 by omega)
    rw [cardU]
    nlinarith only [p,bounds.2.2.1]
  obtain ⟨x,hx,y,hy,ne,common⟩ := SumnerNeighbour.overlap G U F
    (fun z hz => sub z (gsub hz)) (by omega) (N-A) (s+δ)
    (fun z hz => (mem_filter.mp hz).2) avg
  have xr := gsub hx
  have yr := gsub hy
  have finish (a : β) (ha : a ∈ R) : m-1+A ≤ h-2-(F a).card-(s-δ) := by
    have := low a ha
    dsimp [δ]
    omega
  rcases orient x xr y yr ne with edge | edge
  · exact ⟨x,xr,y,yr,edge.1,edge.2,δ,by omega,fmt.1,by have := score x xr; omega,
      by omega, finish y yr⟩
  · rw [inter_comm] at common
    exact ⟨y,yr,x,xr,edge.1,edge.2,δ,by omega,fmt.1,by have := score y yr; omega,
      by omega, finish x xr⟩

end SumnerSinkPairs
end

section
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}

noncomputable def ins (D : W → W → Prop) (o u : W) := (kids (flip D) u).erase o
noncomputable def rest (D : W → W → Prop) (o v u : W) := ((kids D o).erase v).erase u

variable (h : Bad T B D R H N)
include h

theorem branch_split (a : D o u) :
    B o u = insert u (side D B u ∪ group B u (ins D o u)) := by
  have dis := apart h u
  have sp := splitBranch h.rev (o:=u) (u:=o) a
  rw [sp.1] at dis
  have all := whole h u
  rw [sp.1] at all
  rw [opposite h.tree h.cut (h.ori.edge a).symm]
  ext z
  have t : z ∈ insert u (side D B u ∪ (B u o ∪ group B u (ins D o u))) := by
    unfold ins; rw [all];exact mem_univ _
  rw [mem_sdiff,and_iff_right (mem_univ _),mem_insert,mem_union]
  constructor
  · intro no
    simp only [mem_insert,mem_union] at t
    tauto
  · intro i j
    rcases i with rfl|i|i
    · exact (h.cut (h.ori.edge a).symm).outside j
    · exact disjoint_left.mp dis i (mem_union_left _ j)
    exact disjoint_left.mp sp.2 j i

theorem source_split (src : ∀ z, ¬D z o) (a : D o v) :
    B v o = insert o (group B o ((kids D o).erase v)) := by
  have sp := splitBranch h a
  have zero : side (flip D) B o = ∅ := by
    have z : kids (flip D) o = ∅ := eq_empty_iff_forall_notMem.mpr
      fun y hy => src y ((kid (D:=flip D)).mp hy)
    rw [side,z,group_zero]
  have all := whole h o
  rw [zero,union_empty,sp.1] at all
  rw [opposite h.tree h.cut (h.ori.edge a)]
  ext z
  have t := mem_univ z (α:=W)
  rw [←all,mem_insert,mem_union] at t
  rw [mem_sdiff,and_iff_right (mem_univ _),mem_insert]
  constructor
  · tauto
  · rintro (rfl|i) j
    · exact (h.cut (h.ori.edge a)).outside j
    exact disjoint_left.mp sp.2 j i

omit h [Fintype W] in
theorem monoG {a b : Finset W} (le : a ⊆ b) : group B o a ⊆ group B o b := by
  intro z hz
  obtain ⟨x,i,j⟩ := mem_group.mp hz
  exact mem_group.mpr ⟨x,le i,j⟩

theorem subOut (a : D o u) : side D B u ⊆ B o u :=
  (branch_split h a).symm ▸ (show side D B u ⊆ insert u (side D B u ∪ group B u (ins D o u))
    from subset_union_left.trans (subset_insert _ _))

theorem split_rest (a : D o u) (ne : u ≠ v) :
    group B o ((kids D o).erase v) = B o u ∪ group B o (rest D o v u) ∧
    Disjoint (B o u) (group B o (rest D o v u)) := by
  have m := mem_erase.mpr ⟨ne,kid.mpr a⟩
  constructor
  · rw [rest,←group_insert,insert_erase m]
  exact (splitBranch h a).2.mono_right (monoG (erase_subset_erase u (erase_subset _ _)))

theorem dims (a : D o u) :
    (B o u).card = (side D B u).card+(group B u (ins D o u)).card+1 := by
  have l := sizes h u
  have t := sizeBranch h.rev (o:=u) (u:=o) a
  have b := opposite_card h.tree h.cut (h.ori.edge a)
  rw [h.order] at b
  unfold ins;omega

theorem one_drop (src : ∀ z, ¬D z o) (a : D o v) (b : D o u) (ne : u ≠ v) :
    N = (B o v).card+(B o u).card+(group B o (rest D o v u)).card := by
  have g := opposite_card h.tree h.cut (h.ori.edge a)
  rw [h.order,source_split h src a,card_insert_of_notMem (fun z => out h o
    (monoG (erase_subset _ _) z)),(split_rest h b ne).1,card_union_of_disjoint (split_rest h b ne).2] at g
  omega
theorem put [DecidableRel R] (sub : E ⊆ kids D o) (direct : CopyOn D R C f)
    (sep : Disjoint C (group B o E)) {g : W → V} (other : CopyOn D R (group B o E) g)
    (free : Disjoint (C.image f) ((group B o E).image g))
    (ok : E.image g ⊆ wins R U (f o)) :
    ∃ l, CopyOn D R (C ∪ group B o E) l ∧ (∀ z ∈ C, l z=f z) ∧
      ∀ z ∈ group B o E, l z=g z := by
  apply direct.glue other sep free
  intro z hz x hx
  have c := fun (d : T.Adj x z) => group_cross h.cut (fun y m => adj h y (sub m))
    hx (disjoint_left.mp sep hz) d
  constructor
  · intro d
    obtain ⟨m,rfl⟩ := c (h.ori.edge d).symm
    exact (mem_filter.mp (ok (mem_image_of_mem g m))).2
  · intro d
    obtain ⟨m,rfl⟩ := c (h.ori.edge d)
    exact h.ori.no (kid.mp (sub m)) d |>.elim

theorem plantGroup [DecidableRel R] (inc : E ⊆ kids D o)
    (_co : o ∈ C) (cf : CopyOn D R C f) (fu : C.image f ⊆ U)
    (dis : Disjoint C (group B o E)) (tour : Tournament R U)
    (qi : Quota (N+1) D R (group B o E) E p)
    (big : N+1+C.card+(group B o E).card ≤ U.card+2)
    (marks : (group B o E).card+p ≤ (wins R U (f o) \ C.image f).card) :
    ∃ l, CopyOn D R (C ∪ group B o E) l ∧ (C ∪ group B o E).image l ⊆ U ∧ ∀ z ∈ C, l z=f z := by
  have le := le_card_sdiff (C.image f) U
  rw [cf.size] at le
  obtain ⟨g,cg,gu,gr⟩ := qi (U \ C.image f) _ (tour.restrict sdiff_subset)
    (sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _)) (by omega) marks
  obtain ⟨l,cl,lf,lg⟩ := put h inc cf dis cg
    (Finset.disjoint_left.mpr fun _ i j => (mem_sdiff.mp (gu j)).2 i) (gr.trans sdiff_subset)
  refine ⟨l,cl,?_,lf⟩
  rw [image_union,image_congr lf,image_congr lg]
  exact union_subset fu (gu.trans sdiff_subset)

theorem sourceQ [DecidableRel R] (src : ∀ z, ¬D z o) (a : D o v) (tour : Tournament R U)
    (big : N+1+(B v o).card ≤ U.card+2)
    (qi : Quota (N+1) D R (group B o ((kids D o).erase v)) ((kids D o).erase v) q)
    {x : V} (xu : x ∈ U) (xa : x ∈ A)
    (many : (B v o).card+q ≤ (wins R U x).card+1) : Roots D R (B v o) {o} U A := by
  have one : CopyOn D R {o} (fun _ => x) := by
    constructor
    · simp
    · intro i j r t d
      simp only [mem_singleton] at r t
      subst i;subst j;exact (h.ori.irr o d).elim
  have away : o ∉ group B o ((kids D o).erase v) := fun z => out h o (monoG (erase_subset _ _) z)
  rw [source_split h src a,card_insert_of_notMem away] at big many
  obtain ⟨l,cl,lu,eq⟩ := plantGroup h (erase_subset v _) (mem_singleton_self o) one
    (by simpa using xu) (by simpa using away) tour qi (by rw [card_singleton];omega) (by
      rw [image_singleton,sdiff_singleton_eq_erase,erase_eq_of_notMem
        (show x ∉ wins R U x from fun z => tour.irrefl xu (mem_filter.mp z).2)]
      omega)
  rw [singleton_union,←source_split h src a] at cl lu
  refine ⟨l,cl,lu,?_⟩
  rw [image_singleton,eq o (mem_singleton_self _)]
  exact singleton_subset_iff.mpr xa
end SumnerCut.Mixed
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable [DecidableRel R] (h : Bad T B D R H N)
include h

theorem addFree (inc : E ⊆ kids D o) (cf : CopyOn D R C f) (fu : C.image f ⊆ U)
    (dis : Disjoint C (group B o E)) (tour : Tournament R U)
    {L : Finset V} (lu : L ⊆ wins R U (f o)) (ld : Disjoint L (C.image f))
    (lt : (group B o E).card < N+1) (wide : 2*(group B o E).card ≤ L.card)
    (marks : A ⊆ L) (lo : p ≤ (group B o E).card) (en : (group B o E).card+p ≤ A.card) :
    ∃ g, CopyOn D R (C ∪ group B o E) g ∧ (C ∪ group B o E).image g ⊆ U ∧
      (∀ z ∈ C, g z=f z) ∧ (group B o E).image g ⊆ L ∧
      p ≤ ((group B o E).image g ∩ A).card := by
  have l := lu.trans (filter_subset _ _)
  obtain ⟨b,cb,bl,cnt⟩ := h.ih.force lt (tour.restrict l) wide marks lo en
  obtain ⟨g,cg,gf,gb⟩ := put h inc cf dis cb (ld.symm.mono_right bl)
    ((image_mono _ (group_roots h.cut (fun x m => adj h x (inc m)))).trans (bl.trans lu))
  refine ⟨g,cg,?_,gf,?_,?_⟩
  · rw [image_union,image_congr gf,image_congr gb];exact union_subset fu (bl.trans l)
  · rw [image_congr gb];exact bl
  rw [image_congr gb];exact cnt

theorem plug (_a : D o u) (tour : Tournament R U)
    (co : o ∈ C) (cu : u ∈ C) (cf : CopyOn D R C f) (fu : C.image f ⊆ U)
    (di : Disjoint C (group B u (ins D o u)))
    (qi : Quota (N+1) D R (group B u (ins D o u)) (ins D o u) e)
    (space : N+1+C.card+(group B u (ins D o u)).card ≤ U.card+2)
    (pred : (group B u (ins D o u)).card+e ≤ (free (flip R) U (f u) (C.image f)).card)
    (mark : f o ∈ A) :
    ∃ g, CopyOn D R (C ∪ group B u (ins D o u)) g ∧
      (C ∪ group B u (ins D o u)).image g ⊆ U ∧ g o ∈ A ∧ ∀ z ∈ C, g z=f z := by
  obtain ⟨g,cg,gu,gf⟩ := plantGroup h.rev (erase_subset o _) cu cf.reverse fu di
    tour.reverse qi.reverse space pred
  exact ⟨g,cg.reverse,gu,(gf o co).symm ▸ mark,gf⟩

theorem fork (a : D o u) (tour : Tournament R U)
    (co : o ∈ C) (cu : u ∈ C) (cf : CopyOn D R C f) (fu : C.image f ⊆ U)
    (only : ∀ z ∈ C, z ∈ B o u → z=u)
    (qi : Quota (N+1) D R (group B u (ins D o u)) (ins D o u) e)
    (space : N+C.card+(B o u).card ≤ U.card+2)
    (pred : (group B u (ins D o u)).card+e ≤ (free (flip R) U (f u) (C.image f)).card)
    (succ : 2*(side D B u).card ≤ (free R U (f u) (C.image f)).card)
    (mark : f o ∈ A) :
    ∃ g, CopyOn D R (B o u ∪ C) g ∧ (B o u ∪ C).image g ⊆ U ∧
      g o ∈ A ∧ ∀ z ∈ C, g z=f z := by
  let L := free R U (f u) (C.image f)
  have sub : L ⊆ wins R U (f u) := sdiff_subset
  have ds : Disjoint L (C.image f) := Finset.disjoint_left.mpr fun _ t => (mem_sdiff.mp t).2
  let I := group B u (ins D o u)
  let F := side D B u
  have di : Disjoint C I := by
    apply Finset.disjoint_left.mpr
    intro z hz m
    have e' := only z hz (by rw [branch_split h a];exact mem_insert_of_mem (mem_union_right _ m))
    have t : I ⊆ side (flip D) B u := monoG (erase_subset _ _)
    exact out h.rev u (e' ▸ t m)
  have df : Disjoint C F := Finset.disjoint_left.mpr fun z hz m =>
    out h u (show u ∈ F by rw [←only z hz (subOut h a m)];exact m)
  have fi : Disjoint F I := (apart h u).mono_right (monoG (erase_subset _ _))
  have sz := sizes h u
  have lt : F.card < N+1 := by unfold F;omega
  obtain ⟨l,cl,lu,lf,ll,_⟩ := addFree h (E:=kids D u) (Subset.refl _) cf fu df tour
    sub ds lt succ (Subset.refl L) (Nat.zero_le _) (by
      change F.card+0 ≤ L.card; change 2*F.card ≤ L.card at succ;omega)
  have li : free (flip R) U (f u) (C.image f) ⊆ free (flip R) U (l u) ((C ∪ F).image l) := by
    rw [lf u cu,image_union,image_congr lf]
    intro z hz
    obtain ⟨zv,ne⟩ := mem_sdiff.mp hz
    refine mem_sdiff.mpr ⟨zv,fun t => ?_⟩
    have j := sub (ll ((mem_union.mp t).resolve_left ne))
    have zu := (mem_filter.mp j).1
    have neq : f u ≠ z := by rintro rfl;exact tour.irrefl zu (mem_filter.mp j).2
    exact (tour.arc (fu (mem_image_of_mem _ cu)) zu neq).mp (mem_filter.mp j).2 (mem_filter.mp zv).2
  have size := dims h a
  obtain ⟨g,cg,gu,ga,gl⟩ := plug h a tour (mem_union_left F co) (mem_union_left F cu) cl lu
    (Finset.disjoint_union_left.mpr ⟨di,fi⟩) qi (by
      rw [card_union_of_disjoint df];unfold F;omega) (pred.trans (card_le_card li)) (by rw [lf o co];exact mark)
  have eq : C ∪ F ∪ I = B o u ∪ C := by
    rw [branch_split h a]
    ext z
    simp only [F,I,mem_union,mem_insert]
    by_cases k : z=u
    · subst z; simp [cu]
    tauto
  change CopyOn D R (C ∪ F ∪ I) g at cg
  change (C ∪ F ∪ I).image g ⊆ U at gu
  rw [eq] at cg gu
  exact ⟨g,cg,gu,ga,fun z hz => (gl z (mem_union_left _ hz)).trans (lf z hz)⟩
end SumnerCut.Mixed
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable [DecidableRel R]
omit [DecidableEq W] [Fintype W] in
theorem spare {L : Finset V} {y : V} (t : Tournament R U) (yu : y ∈ U) (yl : y ∈ L) :
    (wins (flip R) U y).card + (L ∩ wins R U y).card + 1 ≤
      (free (flip R) U y L).card + L.card := by
  let M := wins (flip R) U y
  have sub : insert y (L ∩ wins R U y) ⊆ L \ M := by
    intro z hz
    rcases mem_insert.mp hz with rfl|m
    · exact mem_sdiff.mpr ⟨yl,fun a => t.irrefl yu (mem_filter.mp a).2⟩
    obtain ⟨zl,w⟩ := mem_inter.mp m
    obtain ⟨zu,d⟩ := mem_filter.mp w
    have ne : y ≠ z := by rintro rfl;exact t.irrefl yu d
    exact mem_sdiff.mpr ⟨zl,fun a => (t.arc yu zu ne).mp d (mem_filter.mp a).2⟩
  have le := card_le_card sub
  rw [card_insert_of_notMem (show y ∉ L ∩ wins R U y from fun h => t.irrefl yu (mem_filter.mp (mem_inter.mp h).2).2)] at le
  have l := card_sdiff_add_card_inter L M
  have r := card_sdiff_add_card_inter M L
  rw [inter_comm] at l
  change M.card+_+_ ≤ (M \ L).card+_
  omega

variable (h : Bad T B D R H N)
include h
set_option maxHeartbeats 1200000 in
theorem fan (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (t : Tournament R U) (big : N+1+(B v o).card ≤ U.card+2)
    (qi : Quota (N+1) D R (group B u (ins D o u)) (ins D o u) e)
    (rs : E = group B o (rest D o v u)) (fi : F = side D B u)
    {x : V} (xa : x ∈ A) (xu : x ∈ U)
    (gsub : C ⊆ F) (cg : CopyOn D R (insert u C) f)
    (gx : (insert u C).image f ⊆ wins R U x)
    (deg : 2*E.card+C.card+1 ≤ (wins R U x).card)
    {δ : ℕ} (ds : δ ≤ E.card)
    (share : δ=0 ∨ E.card+δ+C.card ≤ (wins R U x ∩ wins R U (f u)).card)
    (en : ((C=F) ∧ (group B u (ins D o u)).card+e+E.card+C.card+1 ≤
         (wins (flip R) U (f u)).card) ∨
      (2*F.card+E.card ≤ (wins R U (f u)).card ∧
       (group B u (ins D o u)).card+e+E.card+1 ≤ (wins (flip R) U (f u)).card+δ)) :
    Roots D R (B v o) {o} U A := by
  have c := h.cut (h.ori.edge a)
  have se : rest D o v u ⊆ kids D o := (erase_subset _ _).trans (erase_subset _ _)
  have eo : o ∉ E := by rw [rs];exact fun m => out h o (monoG se m)
  have ex : Disjoint (B o u) E := by rw [rs];exact (split_rest h a ne).2
  have fs : F ⊆ B o u := by rw [fi];exact subOut h a
  have sc := insert_subset c.inside (gsub.trans fs)
  have nc : u ∉ C := fun m => out h u (fi ▸ gsub m)
  have eq : B v o = insert o (B o u ∪ E) := by rw [source_split h src av,(split_rest h a ne).1,rs]
  have sz := congrArg card eq
  rw [card_insert_of_notMem (fun m => (mem_union.mp m).elim c.outside eo),card_union_of_disjoint ex] at sz
  have sm := one_drop h src av a ne
  rw [←rs] at sm
  let Y := insert u C
  let L := wins R U x \ Y.image f
  have xx : x ∉ wins R U x := fun m => t.irrefl xu (mem_filter.mp m).2
  have one : CopyOn D R {o} (fun _ => x) := by
    constructor
    · simp
    · intro i j r l d
      simp only [mem_singleton] at r l
      subst i;subst j;exact (h.ori.irr o d).elim
  obtain ⟨b,cb,bx,bg⟩ := one.glue cg
    (by rw [disjoint_singleton_left];exact fun m => c.outside (sc m))
    (by rw [image_singleton,disjoint_singleton_left];exact fun m => xx (gx m)) (by
      intro i hi j hj
      rw [mem_singleton] at hi
      subst i
      exact ⟨fun _ => (mem_filter.mp (gx (mem_image_of_mem _ hj))).2,fun d => (src j d).elim⟩)
  have ox := bx o (mem_singleton_self _)
  have y := mem_insert_self u C
  have yu := (mem_filter.mp (gx (mem_image_of_mem _ y))).1
  have co : o ∈ {o} ∪ Y := mem_union_left _ (mem_singleton_self _)
  have cu : u ∈ {o} ∪ Y := mem_union_right _ y
  have im : ({o} ∪ Y).image b = insert x (Y.image f) := by
    unfold Y;rw [image_union,image_congr bx,image_congr bg,image_singleton,singleton_union]
  have bu : ({o} ∪ Y).image b ⊆ U := by rw [im];exact insert_subset xu (gx.trans (filter_subset _ _))
  have dl : Disjoint L (({o} ∪ Y).image b) := by
    rw [im]
    exact Finset.disjoint_left.mpr fun z hz i => (mem_insert.mp i).elim
      (fun e => xx (e ▸ (mem_sdiff.mp hz).1)) (mem_sdiff.mp hz).2
  have lc := le_card_sdiff (Y.image f) (wins R U x)
  have fy : (Y.image f).card = C.card+1 := cg.size.trans (card_insert_of_notMem nc)
  rw [fy] at lc
  let G := if δ=0 then L else L ∩ wins R U (f u)
  have gl : G ⊆ L := by unfold G;split;exact Subset.rfl;exact inter_subset_left
  have count : E.card+δ ≤ G.card := by
    unfold G
    split
    · next z => unfold L;omega
    · next z =>
        have r := share.resolve_left z
        have l := le_card_sdiff (C.image f) (wins R U x ∩ wins R U (f u))
        rw [(cg.restrict (subset_insert _ _)).size] at l
        have sub : (wins R U x ∩ wins R U (f u)) \ C.image f ⊆ L ∩ wins R U (f u) := by
          intro z hz
          obtain ⟨m,no⟩ := mem_sdiff.mp hz
          obtain ⟨i,j⟩ := mem_inter.mp m
          refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨i,?_⟩,j⟩
          unfold Y;rw [image_insert]
          intro r
          rcases mem_insert.mp r with rfl|q
          · exact t.irrefl yu (mem_filter.mp j).2
          exact no q
        exact le_trans (by omega) (l.trans (card_le_card sub))
  have sep : Disjoint ({o} ∪ Y) E := Finset.disjoint_union_left.mpr
    ⟨disjoint_singleton_left.mpr eo,ex.mono_left sc⟩
  have sub : L ⊆ wins R U (b o) := by rw [ox];exact sdiff_subset
  rw [rs] at count sep ds
  have lt : (group B o (rest D o v u)).card < N+1 := by rw [←rs];omega
  obtain ⟨g,cg',gu,gb,_,hit⟩ := addFree h se cb bu sep t sub dl lt
    (by rw [←rs];unfold L;omega) gl ds count
  rw [←rs] at cg' gu hit
  have go : g o=x := (gb o co).trans ox
  have gy : g u=f u := (gb u cu).trans (bg u y)
  let R0 := {o} ∪ Y ∪ E
  have ro : o ∈ R0 := mem_union_left _ co
  have ru : u ∈ R0 := mem_union_left _ cu
  have size : R0.card = C.card+2+E.card := by
    unfold R0
    rw [rs,card_union_of_disjoint sep,←rs,singleton_union,
      card_insert_of_notMem (fun m => c.outside (sc m))]
    rw [card_insert_of_notMem nc]
  have dims' := dims h a
  rw [←fi] at dims'
  rcases en with ⟨full,pred⟩|⟨en,pred⟩
  · have di : Disjoint R0 (group B u (ins D o u)) := by
      have bs := branch_split h a
      rw [←fi,←full] at bs
      have dx := (apart h u).mono_right (monoG (erase_subset o (kids (flip D) u)))
      rw [←fi,←full] at dx
      apply Finset.disjoint_left.mpr
      intro z hz m
      have zx : z ∈ B o u := by rw [bs];exact mem_insert_of_mem (mem_union_right _ m)
      rcases mem_union.mp hz with r|r
      · rcases mem_union.mp r with i|i
        · rw [mem_singleton] at i;exact c.outside (i ▸ zx)
        rcases mem_insert.mp i with eq|i
        · have no := out h.rev u
          apply no;have mm : z ∈ side (flip D) B u := monoG (erase_subset _ _) m;rw [eq] at mm;exact mm
        exact disjoint_left.mp dx i m
      exact disjoint_left.mp ex zx r
    have sp := spare (y:=g u) t (gy.symm ▸ yu) (mem_image_of_mem g ru)
    rw [gy,(show (R0.image g).card=R0.card from cg'.size),size] at sp
    obtain ⟨l,cl,lu,lx,_⟩ := plug h a t ro ru cg' gu di qi (by rw [size,full];omega)
      (by rw [gy];omega) (by rw [go];exact xa)
    have same : R0 ∪ group B u (ins D o u) = B v o := by
      rw [eq,branch_split h a,←fi,←full]
      unfold R0 Y
      ext; simp only [mem_union,mem_singleton,mem_insert];tauto
    rw [same] at cl lu
    exact ⟨l,cl,lu,by simpa using lx⟩
  let Z := insert o (insert u E)
  have zo : o ∈ Z := mem_insert_self _ _
  have zu : u ∈ Z := mem_insert_of_mem (mem_insert_self _ _)
  have ze : E ⊆ Z := (subset_insert _ _).trans (subset_insert _ _)
  have zsub : Z ⊆ R0 := insert_subset ro (insert_subset ru subset_union_right)
  have cz := cg'.restrict zsub
  have oz := (h.ori.edge a).ne
  have zc : Z.card = E.card+2 := by
    unfold Z
    rw [card_insert_of_notMem (by simp [oz,eo]),card_insert_of_notMem (disjoint_left.mp ex c.inside)]
  have used : δ ≤ (Z.image g ∩ wins R U (g u)).card := by
    rw [gy]
    by_cases z : δ=0
    · omega
    unfold G at hit
    rw [if_neg z] at hit
    exact hit.trans (card_le_card (inter_subset_inter (image_mono _ ze) inter_subset_right))
  have sp := spare (y:=g u) t (gy.symm ▸ yu) (mem_image_of_mem g zu)
  rw [gy,cz.size,zc] at sp
  rw [gy] at used
  have suc : 2*F.card ≤ (free R U (g u) (Z.image g)).card := by
    have l := le_card_sdiff (E.image g) (wins R U (g u))
    rw [(cz.restrict ze).size] at l
    have sub' : wins R U (g u) \ E.image g ⊆ free R U (g u) (Z.image g) := by
      intro z hz
      obtain ⟨m,no⟩ := mem_sdiff.mp hz
      refine mem_sdiff.mpr ⟨m,?_⟩
      unfold Z;rw [image_insert,image_insert]
      intro r
      rcases mem_insert.mp r with eq|r
      · rw [eq] at m
        exact (t.arc (gu (mem_image_of_mem _ ro)) (gu (mem_image_of_mem _ ru))
          (fun j => oz (cz.inj zo zu j))).mp (cz.arcs zo zu a) (mem_filter.mp m).2
      rcases mem_insert.mp r with eq|r
      · rw [eq] at m;exact t.irrefl (gu (mem_image_of_mem _ ru)) (mem_filter.mp m).2
      exact no r
    apply le_trans _ (l.trans (card_le_card sub'))
    rw [gy];omega
  have only (z) (hz : z ∈ Z) (m : z ∈ B o u) : z=u := by
    rcases mem_insert.mp hz with rfl|i
    · exact (c.outside m).elim
    exact (mem_insert.mp i).resolve_right (disjoint_left.mp ex m)
  obtain ⟨l,cl,lu,lx,_⟩ := fork h a t zo zu cz ((image_mono _ zsub).trans gu) only qi
    (by rw [zc];omega) (by rw [gy];omega) (by rw [←fi];exact suc) (by rw [go];exact xa)
  have same : B o u ∪ Z = B v o := by
    rw [eq];unfold Z;ext z;simp only [mem_insert,mem_union]
    have j : z=u → z ∈ B o u := fun k => k.symm ▸ c.inside
    tauto
  rw [same] at cl lu
  exact ⟨l,cl,lu,by simpa using lx⟩
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut
variable {W V : Type} [DecidableEq W] [DecidableEq V] [Fintype W]
  {T : SimpleGraph W} {B : W → W → Finset W}
  {D : W → W → Prop} {R : V → V → Prop} {n : ℕ}
  {S C : Finset W} {top : W} {U A : Finset V}
variable {u w : W} {p q : ℕ}
theorem twoCharge (tree : T.IsTree) (ori : Arcs T D)
    (cut : Branches T B) (base : top ∈ S) (a : D top u) (us : u ∈ S) (wu : D w u)
    (ws : w ∈ S) (wo : top ≠ w)
    (eqp : p = reachQuota D (S ∩ B top u) u) (eqq : q = reachQuota D (S ∩ B u w) w)
    (pp : 0 < p) (pq : 0 < q)
    {P : Finset W} (ep : P = down D B S u) :
    p + q ≤ P.card + 2*(neg D S top).card + 2 := by
  classical
  let C := S
  have cs : C ⊆ S := Subset.rfl
  have uo : u ∈ reach D S top := reach_step (reach_root base) us a
  let X := S ∩ B top u
  let Y := S ∩ B u w
  let K := (outLeaves D (reach D Y w)).erase w
  have c := cut (ori.edge a)
  have d := cut (ori.edge wu).symm
  have ux : u ∈ X := mem_inter.mpr ⟨us,c.inside⟩
  have wy : w ∈ Y := mem_inter.mpr ⟨ws,d.inside⟩
  have nx : top ∉ X := fun h => c.outside (mem_inter.mp h).2
  have xc : X ⊆ C := inter_subset_left
  have yx : Y ⊆ X := by
    intro t ht
    refine mem_inter.mpr ⟨(mem_inter.mp ht).1,?_⟩
    by_contra out
    have dis := separate tree cut (ori.edge a).symm (ori.edge wu).symm wo
    rw [opposite tree cut (ori.edge a)] at dis
    exact disjoint_left.mp dis (mem_sdiff.mpr ⟨mem_univ _,out⟩) (mem_inter.mp ht).2
  have wx := yx wy
  have wi : w ∈ reach (flip D) X u := reach_step (reach_root ux) wx wu
  have no : w ∉ reach D X u := by
    intro wo
    have e := mem_inter.mpr ⟨wo,wi⟩
    rw [reaches_meet tree cut ori ux,mem_singleton] at e
    exact (ori.edge wu).ne e
  have gate : Gate (flip D) X u u w := ⟨reach_root ux,wx,no,wu⟩
  have inter : X ∩ B u w = Y := by
    exact Subset.antisymm (fun t ht => mem_inter.mpr
      ⟨(mem_inter.mp (mem_inter.mp ht).1).1,(mem_inter.mp ht).2⟩)
      (fun t ht => mem_inter.mpr ⟨yx ht,(mem_inter.mp ht).2⟩)
  have meet (t) (ti : t ∈ reach (flip D) X u) (to' : t ∈ reach D Y w) : t=w := by
    have m := (gate.enter tree ori.reverse cut ux ti (mem_inter.mp (reach_subset to')).2).2
    rw [inter] at m
    have e := mem_inter.mpr ⟨to',m⟩
    rw [reaches_meet tree cut ori wy,mem_singleton] at e
    exact e
  have km : K ⊆ missed D X u := by
    intro b hb
    obtain ⟨ne,l⟩ := mem_erase.mp hb
    have o : b ∈ reach D Y w := outLeaves_subset l
    have by' := reach_subset o
    exact miss_iff.mpr ⟨yx by',fun bo => disjoint_left.mp (gate.avoid ori.reverse cut) bo
      (mem_inter.mp by').2,fun bi => ne (meet b bi o)⟩
  have avoid : ∀ z ∈ reach (flip D) X u, z ≠ w → ∀ b ∈ K, D z b → False := by
    intro z zi ne b bk zb
    have bi := (miss_iff.mp (km bk)).2.2
    have av := reach_away cut ori.reverse zb zi bi
    have bo : b ∈ reach D Y w := outLeaves_subset (mem_erase.mp bk).2
    exact ne (meet z zi (cross_reach ori cut zb (disjoint_left.mp av wi) bo))
  have ax := count_inward tree ori cut ux xc (Or.inl nx) (by
    intro z hz ne b bc adj
    refine mem_inter.mpr ⟨cs bc,?_⟩
    by_contra nb
    exact ne (c.cross (mem_inter.mp hz).2 nb adj).1) km avoid
  have ay := count_inward tree ori cut wy (yx.trans xc) (Or.inl (fun h => nx (yx h))) (t:=w) (by
    intro z hz ne b bc adj
    refine mem_inter.mpr ⟨cs bc,?_⟩
    by_contra nb
    exact ne (d.cross (mem_inter.mp hz).2 nb adj).1)
    (empty_subset _) (by simp)
  rw [card_empty,if_pos rfl] at ay
  rw [if_neg (ori.edge wu).ne] at ax
  obtain ⟨px,nu,child,cross,_⟩ := down_info tree ori cut a ep
  have ox : reach D X u ⊆ insert u P := by
    intro z hz
    apply reach_induction (P := fun t => t ∈ insert u P) (mem_insert_self _ _) _ hz
    intro i j _ hj ij m
    have js := (mem_inter.mp (reach_subset hj)).1
    rcases mem_insert.mp m with eq|ip
    · subst i;exact mem_insert_of_mem (child j js ij)
    by_cases jp : j ∈ P
    · exact mem_insert_of_mem jp
    exact mem_insert.mpr (Or.inl (cross i ip j js jp (ori.edge ij)).1)
  have ol := (card_le_card (show outLeaves D (reach D X u) ⊆ insert u P from
    outLeaves_subset.trans ox)).trans (card_insert_le _ _)
  have kl : (outLeaves D (reach D Y w)).card ≤ K.card+1 := by
    unfold K
    by_cases l : w ∈ outLeaves D (reach D Y w)
    · rw [card_erase_add_one l]
    rw [erase_eq_of_notMem l]
    omega
  have xle := (span_bound tree ori cut ux).trans (card_le_card (span_sub.trans (xc.trans cs)))
  have yle := (span_bound tree ori cut wy).trans (card_le_card (span_sub.trans (yx.trans (xc.trans cs))))
  have jj := card_le_card (show negativeLeaves D S top ⊆ neg D S top from filter_subset _ _)
  change (negativeLeaves D C top).card ≤ (neg D S top).card at jj
  change p = reachQuota D X u at eqp
  change q = reachQuota D Y w at eqq
  unfold reachQuota at eqp eqq xle yle
  omega
end SumnerCut
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable (h : Bad T B D R H N)
include h
theorem listOrder (a : D o u) (ne : u ≠ v) (half : 2*(B o u).card ≤ N+1)
    (sm : (group B o (rest D o v u)).card ≤ (B o u).card) :
    ∃ q, Quota (N+1) D R (group B o ((kids D o).erase v)) ((kids D o).erase v) q ∧
      q ≤ reachQuota D (B o u) u ∧
      q ≤ max (reachQuota D (B o u) u - (group B o (rest D o v u)).card)
        ((group B o (rest D o v u)).card-2) := by
  have one : ∀ x ∈ ({u} : Finset W), T.Adj o x := by simpa using h.ori.edge a
  have sub : rest D o v u ⊆ kids D o := (erase_subset _ _).trans (erase_subset _ _)
  have more := fun x m => adj h x (sub m)
  have sep : Disjoint ({u} : Finset W) (rest D o v u) := by simp [rest]
  have link := group_unlinked h.tree h.cut one h.ori more sep
  rw [group_single] at link
  have ds := (split_rest h a ne).2
  have base := (h.cut (h.ori.edge a)).inside
  have l := marked_root_quota h.tree h.ori h.ih base half
  have r := tailQ h sub
  have q1 := l.append r (singleton_subset_iff.mpr base) (group_roots h.cut more) ds link
  have q2 := r.append l (group_roots h.cut more) (singleton_subset_iff.mpr base) ds.symm
    (fun _ _ i j => (link j i).symm)
  rw [union_comm,union_comm _ ({u} : Finset W)] at q2
  have m := mem_erase.mpr ⟨ne,kid.mpr a⟩
  rw [singleton_union,←group_insert,rest,insert_erase m] at q1 q2
  by_cases le : (group B o (rest D o v u)).card-2 ≤ reachQuota D (B o u) u
  · exact ⟨_,q1, max_le (Nat.sub_le _ _) le,le_rfl⟩
  refine ⟨_,q2,?_,?_⟩ <;> unfold rest at * <;> omega

end SumnerCut.Mixed
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
theorem leafTotal (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (a : T.Adj u w) (sx : B u w ⊆ S) (no : o ∉ B u w) :
    reachQuota D (B u w) w ≤ (neg D S o).card+(negativeLeaves (flip D) S o).card := by
  let X := B u w
  let M := missed D X w
  let I := reach (flip D) X w
  let K := M.filter (fun b => ∃ z ∈ I, z ≠ w ∧ D z b)
  have km : K ⊆ M := filter_subset _ _
  have d := cut a
  have wx : w ∈ X := d.inside
  have closed : ∀ z ∈ X, z ≠ w → ∀ b ∈ S, T.Adj z b → b ∈ X := by
    intro z hz ne b _ e
    by_contra n
    exact ne (d.cross hz n e).1
  have l := count_inward tree ori cut wx sx (Or.inl no) closed
    (show M \ K ⊆ missed D X w from sdiff_subset) (t:=w) (by
      intro z zi ne b hb e
      exact (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨(mem_sdiff.mp hb).1,z,zi,ne,e⟩))
  have r := count_inward tree ori.reverse cut wx sx (Or.inl no) closed
    (show K ⊆ missed (flip D) X w by rw [missed_reverse];exact km) (t:=w) (by
      intro x xo _ b hb bx
      obtain ⟨bm,z,zi,nz,zb⟩ := mem_filter.mp hb
      have av := reach_away cut ori.reverse zb zi (miss_iff.mp bm).2.2
      have c := cut (ori.edge zb)
      have out : x ∉ B z b := by
        apply reach_induction (D:=D) (S:=X) (top:=w) (P:=fun y => y ∉ B z b)
          (disjoint_left.mp av (reach_root wx)) _ xo
        intro i j _ hj ij ih m
        exact (miss_iff.mp bm).2.1 (by
          by_cases e : j=b
          · exact e ▸ hj
          exact (e (c.cross m ih (ori.edge ij).symm).1).elim)
      have e := (c.cross c.inside out (ori.edge bx)).2
      have k := mem_inter.mpr ⟨show z ∈ reach D X w from e ▸ xo,zi⟩
      rw [reaches_meet tree cut ori wx,mem_singleton] at k
      exact nz k)
  rw [if_pos rfl,card_sdiff_of_subset km] at l
  rw [if_pos rfl,missed_reverse] at r
  have ll := card_le_card (show negativeLeaves D S o ⊆ neg D S o from filter_subset _ _)
  change (outLeaves D (reach D X w)).card + K.card ≤ (negativeLeaves (flip D) S o).card+M.card+1 at r
  change (outLeaves (flip D) I).card + (M.card-K.card) ≤ (negativeLeaves D S o).card+M.card+1 at l
  change (outLeaves D (reach D X w)).card + (outLeaves (flip D) I).card-M.card-2 ≤ _
  omega

variable (h : Bad T B D R H N)
include h
theorem sinkLeaves (a : D o u) (sink : ∀ z, ¬D u z)
    (sx : B o u ⊆ S) :
    reachQuota D (B o u) u ≤ (neg D S o).card := by
  have c := h.cut (h.ori.edge a)
  have i := count_inward h.tree h.ori h.cut c.inside sx (Or.inl c.outside)
    (by
      intro z hz ne b _ e
      by_contra no
      exact ne (c.cross hz no e).1) (empty_subset _) (t:=u) (by simp)
  rw [if_pos rfl,card_empty] at i
  have l := card_le_card (show outLeaves D (reach D (B o u) u) ⊆ ({u} : Finset W) from
    outLeaves_subset.trans (sink_single (fun z _ => sink z)))
  rw [card_singleton] at l
  have j := card_le_card (show negativeLeaves D S o ⊆ neg D S o from filter_subset _ _)
  unfold reachQuota
  omega

theorem innerLeaves (a : D o u) (sx : B o u ⊆ S)
    (os : o ∈ S) (half : 2*(B o u).card ≤ N+1) :
    ∃ e, Quota (N+1) D R (group B u (ins D o u)) (ins D o u) e ∧
      (∀ w ∈ ins D o u, reachQuota D (B u w) w ≤ e) ∧
      e ≤ (group B u (ins D o u)).card-2 ∧
      e ≤ (neg D S o).card+(negativeLeaves (flip D) S o).card ∧
      ∀ {p}, p=reachQuota D (B o u) u → 0<p → 0<e →
        p+e ≤ (side D B u).card+2*(neg D S o).card+2 := by
  let l (x : W) := reachQuota D (B u x) x
  let I := ins D o u
  let e := I.sup l
  have le : ∀ x ∈ I, l x ≤ e := fun _ m => le_sup m
  have d : ∀ w ∈ I, D w u := fun _ m => (kid (D:=flip D)).mp (mem_erase.mp m).2
  have sm := fun x m => child_smaller h.tree h.cut (h.ori.edge a)
    (h.ori.edge (d x m)).symm (mem_erase.mp m).1
  have b := fun x m => (h.cut (h.ori.edge (d x m)).symm).inside
  refine ⟨e,?_,le,?_,?_,?_⟩
  · obtain ⟨v,_⟩ := card_pos.mp (show 0 < H.card by rw [h.host];exact Nat.mul_pos (by decide) h.positive)
    let _ : Nonempty V := ⟨v⟩
    apply group_quota h.tree h.cut (fun x m => (h.ori.edge (d x m)).symm) h.ori
    intro w m U A t sub big many
    have sl := card_lt_card (sm w m)
    have en : (B u w).card+l w ≤ A.card := le_trans (Nat.add_le_add_left (le w m) _) many
    exact marked_root_quota h.tree h.ori h.ih (b w m) (by omega) _ _ t sub big en
  · apply Finset.sup_le
    intro w m
    have c := card_le_card (subset_branch (B:=B) (o:=u) m)
    exact (quota_bound h.tree h.ori h.cut (b w m)).trans
      ((Nat.sub_le _ _).trans (Nat.sub_le_sub_right c 2))
  · apply Finset.sup_le
    intro x m
    exact leafTotal h.tree h.ori h.cut (h.ori.edge (d x m)).symm ((sm x m).1.trans sx)
      (fun j => (h.cut (h.ori.edge a)).outside ((sm x m).1 j))
  intro p ep pp pe
  subst p
  have ne : I.Nonempty := by
    by_contra! no
    simp [e,no] at pe
  obtain ⟨w,m,eq⟩ := exists_mem_eq_sup I ne l
  have x := (sm w m).1.trans sx
  have j : down D B S u ⊆ side D B u :=
    inter_subset_right.trans (monoG (fun _ hz => kid.mpr (mem_filter.mp hz).2))
  have t := twoCharge h.tree h.ori h.cut os a (sx (h.cut (h.ori.edge a)).inside)
    (d w m) (x (b w m)) (mem_erase.mp m).1.symm
    (by rw [inter_eq_right.mpr sx]) (by rw [inter_eq_right.mpr x];exact eq) pp pe rfl
  have bound := card_le_card j
  omega
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable (h : Bad T B D R H N)
include h

theorem region (a : D o u) (os : o ∈ S) (us : u ∈ S)
    {z : W} (g : Gate (flip D) S o z w) :
    ∀ t ∈ B z w, (t ∈ B o u ↔ z ∈ B o u) := by
  have av : Disjoint (reach D S o) (B z w) := g.avoid h.ori.reverse h.cut
  have oo := disjoint_left.mp av (reach_root os)
  have uu := disjoint_left.mp av (reach_step (reach_root os) us a)
  have c := h.cut (h.ori.edge a)
  have d := h.cut (h.ori.edge g.edge).symm
  apply propagate h.tree (P:=fun t => t ∈ B z w → (t ∈ B o u ↔ z ∈ B o u))
    (a:=o) (fun m => (oo m).elim)
  intro i j ih ij m
  have same : j ∈ B o u ↔ i ∈ B o u := by
    constructor
    · intro x
      by_contra no
      exact uu ((c.cross x no ij.symm).1 ▸ m)
    intro x
    by_contra no
    exact oo ((c.cross x no ij).2 ▸ m)
  apply same.trans
  by_cases l : i ∈ B z w
  · exact ih l
  rw [(d.cross m l ij.symm).2]

theorem direct [DecidableRel R] (src : ∀ y, ¬D y o) (a : D o u)
    (os : o ∈ S) (sx : B o u ⊆ S) (sc : S.card=(B o u).card+s+1)
    (half : 2*(B o u).card ≤ N+1) (small : S.card < N+1)
    (t : Tournament R U) (big : N+1+S.card ≤ U.card+2)
    (le : ∀ w ∈ ins D o u, reachQuota D (B u w) w ≤ e)
    (cf : CopyOn D R (reach D S o) f) (fu : (reach D S o).image f ⊆ U)
    (deg : ∀ z ∈ reach D S o, S.card+s ≤ (wins (flip R) U (f z)).card+1 ∧
      S.card+(B o u).card ≤ (wins (flip R) U (f z)).card+1+reachQuota D (B o u) u)
    (ud : S.card+e ≤ (wins (flip R) U (f u)).card+1)
    (mark : f o ∈ A) : Roots D R S {o} U A := by
  have c := h.cut (h.ori.edge a)
  have us := sx c.inside
  have g : Gate D S o o u := ⟨reach_root os,us,fun m =>
    (h.ori.edge a).ne (mem_singleton.mp (sink_single (D:=flip D) (S:=S)
      (top:=o) (fun z _ => src z) m)).symm,a⟩
  obtain ⟨l,cl,lu,eq⟩ := restore h.ori h.cut h.ih small t big cf fu reach_subset
    (fun _ i _ j => reach_step i j) (by
      intro z hz w hw no d
      have gate : Gate (flip D) S o z w := ⟨hz,hw,no,d⟩
      have av : Disjoint (reach D S o) (B z w) := gate.avoid h.ori.reverse h.cut
      have b := h.cut (h.ori.edge d).symm
      have base := mem_inter.mpr ⟨hw,b.inside⟩
      have r := region h a os us gate
      have d1 := deg z hz
      refine ⟨av,?_⟩
      by_cases zx : z ∈ B o u
      · have sub : S ∩ B z w ⊆ B o u := fun x m => (r x (mem_inter.mp m).2).mpr zx
        have le' := card_le_card sub
        have q0 := marked_root_quota h.tree h.ori h.ih base (by omega)
        refine ⟨_,q0,?_⟩
        by_cases eq : z=u
        · subst z
          have wo : w ≠ o := by rintro rfl;exact no (reach_root os)
          have j := le w (mem_erase.mpr ⟨wo,(kid (D:=flip D)).mpr d⟩)
          rw [inter_eq_right.mpr ((child_smaller h.tree h.cut (h.ori.edge a)
            (h.ori.edge d).symm wo).1.trans sx)]
          omega
        have ds : Disjoint (spanR D (S ∩ B o u) u) (B z w) :=
          Finset.disjoint_left.mpr fun _ i j => eq (g.nested gate h.tree h.ori h.cut os i j zx).2
        rw [inter_eq_right.mpr sx] at ds
        have bound := card_le_card (union_subset (show spanR D (B o u) u ⊆ B o u from span_sub) sub)
        rw [card_union_of_disjoint (ds.mono_right inter_subset_right)] at bound
        have j := span_bound h.tree h.ori h.cut c.inside
        have l := (span_bound h.tree h.ori h.cut base).trans (card_le_card span_sub)
        omega
      have ds : Disjoint (insert o (B o u)) (S ∩ B z w) := by
        apply Finset.disjoint_left.mpr
        intro x i j
        rcases mem_insert.mp i with rfl|m
        · exact disjoint_left.mp av (reach_root os) (mem_inter.mp j).2
        exact zx ((r x (mem_inter.mp j).2).mp m)
      have bnd := card_le_card (union_subset (insert_subset os sx)
        (show S ∩ B z w ⊆ S from inter_subset_left))
      rw [card_union_of_disjoint ds,card_insert_of_notMem c.outside] at bnd
      exact ⟨_,h.ih.elementary (by omega) (singleton_subset_iff.mpr base),by omega⟩)
  exact ⟨l,cl,lu,by rw [image_singleton,eq o (reach_root os)];exact singleton_subset_iff.mpr mark⟩
end SumnerCut.Mixed
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable (h : Bad T B D R H N)
include h
theorem extendRegion [DecidableRel R] (a : D o u)
    (os : o ∈ S) (sx : B o u ⊆ S) (sc : S.card=(B o u).card+s+1)
    (small : S.card < N+1) (t : Tournament R U) (big : N+1+S.card ≤ U.card+2)
    (ec : C = B o u ∪ reach D S o)
    (cf : CopyOn D R C f) (fu : C.image f ⊆ U)
    (deg : ∀ z ∈ reach D S o, z ∉ B o u → S.card+s ≤ (wins (flip R) U (f z)).card+1)
    (mark : f o ∈ A) : Roots D R S {o} U A := by
  subst C
  have c := h.cut (h.ori.edge a)
  have us := sx c.inside
  have oroot : o ∈ reach D S o := reach_root os
  have step : ∀ z ∈ B o u ∪ reach D S o, ∀ w ∈ S, w ∉ B o u ∪ reach D S o →
      T.Adj z w → z ∉ B o u ∧ z ∈ reach D S o ∧ w ∉ reach D S o := by
    intro z hz w _ no d
    simp only [mem_union,not_or] at no
    have l : z ∉ B o u := fun j => no.2 ((c.cross j no.1 d).2.symm ▸ oroot)
    exact ⟨l,(mem_union.mp hz).resolve_left l,no.2⟩
  obtain ⟨l,cl,lu,eq⟩ := restore h.ori h.cut h.ih small t big cf fu (union_subset sx reach_subset)
    (by
      intro z i w j d
      by_contra no
      obtain ⟨_,k,b⟩ := step z i w j no (h.ori.edge d)
      exact b (reach_step k j d)) (by
      intro z hz w hw no d
      obtain ⟨nz,zo,nw⟩ := step z hz w hw no (h.ori.edge d).symm
      have gate : Gate (flip D) S o z w := ⟨zo,hw,nw,d⟩
      have r := region h a os us gate
      have ds : Disjoint (B o u ∪ reach D S o) (B z w) :=
        disjoint_union_left.mpr ⟨Finset.disjoint_left.mpr fun x i j => nz ((r x j).mp i),
          gate.avoid h.ori.reverse h.cut⟩
      have bound := card_le_card (union_subset (union_subset sx (show reach D S o ⊆ S from reach_subset))
        (show S ∩ B z w ⊆ S from inter_subset_left))
      rw [card_union_of_disjoint (ds.mono_right inter_subset_right)] at bound
      have lo := card_le_card (show B o u ⊆ B o u ∪ reach D S o from subset_union_left)
      have d1 := deg z zo nz
      exact ⟨ds,_,h.ih.elementary (by omega)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hw,(h.cut (h.ori.edge d).symm).inside⟩)),by omega⟩)
  refine ⟨l,cl,lu,?_⟩
  rw [image_singleton,eq o (mem_union_right _ oroot)]
  exact singleton_subset_iff.mpr mark

set_option maxHeartbeats 400000 in
theorem swapRegion [DecidableRel R] (a : D o u)
    (os : o ∈ S) (sx : B o u ⊆ S) (sc : S.card=(B o u).card+s+1)
    (small : S.card < N+1) (t : Tournament R U) (big : N+1+S.card ≤ U.card+2)
    (qi : Quota (N+1) D R (group B u (ins D o u)) (ins D o u) e)
    (cf : CopyOn D R (reach D S o) f) (fu : (reach D S o).image f ⊆ U)
    (deg : ∀ z ∈ reach D S o, S.card+s ≤ (wins (flip R) U (f z)).card+1)
    (pred : (group B u (ins D o u)).card+e+s+1 ≤ (wins (flip R) U (f u)).card)
    (succ : 2*(side D B u).card+s ≤ (wins R U (f u)).card)
    (mark : f o ∈ A) : Roots D R S {o} U A := by
  let Z := insert u (reach D S o \ B o u)
  have c := h.cut (h.ori.edge a)
  have zo : o ∈ Z := mem_insert_of_mem (mem_sdiff.mpr ⟨reach_root os,c.outside⟩)
  have zu : u ∈ Z := mem_insert_self _ _
  have only (z) (m : z ∈ Z) (j : z ∈ B o u) : z=u :=
    (mem_insert.mp m).resolve_right fun k => (mem_sdiff.mp k).2 j
  have inc : Z ⊆ reach D S o := insert_subset (reach_step (reach_root os) (sx c.inside) a) sdiff_subset
  have eq : B o u ∪ Z = B o u ∪ reach D S o := by
    ext x
    simp only [Z,mem_union,mem_insert,mem_sdiff]
    by_cases e : x=u
    · subst x;simp [c.inside]
    tauto
  have zc : Z.card ≤ s+2 := by
    have l := card_le_card (sdiff_subset_sdiff (show reach D S o ⊆ S from reach_subset) (Subset.refl (B o u)))
    rw [card_sdiff_of_subset sx] at l
    exact (card_insert_le _ _).trans (by omega)
  have cz := cf.restrict inc
  have uz := (image_mono f inc).trans fu
  have sp := spare t (uz (mem_image_of_mem _ zu)) (mem_image_of_mem f zu)
  rw [cz.size] at sp
  have pr := spare t.reverse (uz (mem_image_of_mem _ zu)) (mem_image_of_mem f zu)
  rw [cz.size] at pr
  have pos := card_pos.mpr (show (Z.image f ∩ wins (flip R) U (f u)).Nonempty from
    ⟨f o,mem_inter.mpr ⟨mem_image_of_mem _ zo,mem_filter.mpr ⟨uz (mem_image_of_mem _ zo),cz.arcs zo zu a⟩⟩⟩)
  change (wins R U (f u)).card + (Z.image f ∩ wins (flip R) U (f u)).card + 1 ≤
    (free R U (f u) (Z.image f)).card + Z.card at pr
  obtain ⟨g,cg,gu,ma,gf⟩ := fork h a t zo zu cz uz only qi (by omega) (by omega) (by omega) mark
  apply extendRegion h a os sx sc small t big eq cg gu _ ma
  intro z hz nz
  rw [gf z (mem_insert_of_mem (mem_sdiff.mpr ⟨hz,nz⟩))]
  exact deg z hz
end SumnerCut.Mixed
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable (h : Bad T B D R H N)
include h

theorem plantSource [DecidableRel R] (src : ∀ z, ¬D z o)
    (os : o ∈ S) (a : D o u) (us : u ∈ S) (t : Tournament R A)
    (many : S.card+reachQuota D S o ≤ A.card) :
    ∃ f, CopyOn D R (reach D S o) f ∧ (reach D S o).image f ⊆ A ∧
      A.card-2 ≤ 2*(wins R A (f u)).card := by
  have pos := card_pos.mpr (show S.Nonempty from ⟨_,os⟩)
  have r := reach_step (reach_root os) us a
  have i : reach (flip D) S o ⊆ reach D S o :=
    (sink_single (D:=flip D) (fun z _ => src z)).trans (singleton_subset_iff.mpr (reach_root os))
  have cd : (missed D S o).card = S.card-(reach D S o).card := by
    unfold missed
    have eq := card_sdiff_of_subset (union_subset (show reach D S o ⊆ S from reach_subset) (show reach (flip D) S o ⊆ S from reach_subset))
    conv_rhs at eq => rw [union_eq_left.mpr i]
    convert eq using 1
    congr!
  have l := terminal_pos h.ori.reverse h.tree h.cut os
  have ss := card_le_card (show reach D S o ⊆ S from reach_subset)
  have d : ∀ ⦃x y⦄, D x y → T.Adj x y ∧ ¬D y x := fun _ _ b => ⟨h.ori.edge b,h.ori.no b⟩
  unfold reachQuota at many
  obtain ⟨g,cg,gu,fw⟩ := Outward.plant h.tree d (reach_outward os) t u r
    (card_pos.mp (by omega)) (by omega)
  exact ⟨g,cg,gu,fw a⟩

variable [DecidableRel R]
theorem simpleFan (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (t : Tournament R U) (big : N+1+(B v o).card ≤ U.card+2)
    (qi : Quota (N+1) D R (group B u (ins D o u)) (ins D o u) e)
    (rs : s = (group B o (rest D o v u)).card)
    {x y : V} (xa : x ∈ A) (xu : x ∈ U) (yx : y ∈ wins R U x)
    (deg : 2*s+1 ≤ (wins R U x).card) {δ : ℕ} (ds : δ ≤ s)
    (share : δ=0 ∨ s+δ ≤ (wins R U x ∩ wins R U y).card)
    (out : 2*(side D B u).card+s ≤ (wins R U y).card)
    (pred : (group B u (ins D o u)).card+e+s+1 ≤ (wins (flip R) U y).card+δ) :
    Roots D R (B v o) {o} U A := by
  subst s
  have cg : CopyOn D R (insert u ∅) (fun _ => y) := by
    constructor
    · simp
    · intro i j r l d
      simp only [mem_insert, notMem_empty, or_false] at r l
      subst i;subst j;exact (h.ori.irr u d).elim
  exact fan h src av a ne t big qi rfl rfl xa xu (empty_subset _) cg
    (by simpa using yx) (by simpa using deg) ds (by simpa using share) (Or.inr ⟨out,pred⟩)

end SumnerCut.Mixed
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}

omit [DecidableEq W] [Fintype W] [DecidableEq V] in
theorem winsArc [DecidableRel R] (t : Tournament R U) (sub : A ⊆ U) :
    ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      (y ∈ wins R U x ∧ x ∉ wins R U y) ∨ (x ∈ wins R U y ∧ y ∉ wins R U x) := by
  intro x i y j n
  have a := t.arc (sub i) (sub j) n
  simp only [wins,mem_filter,sub i,sub j,true_and,a]
  tauto

end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
theorem fillNeg [DecidableRel R] (ori : Arcs T D)
    (tour : Tournament R U) (sub : A ⊆ U) (big : S.card ≤ U.card)
    (deg : ∀ z ∈ A, S.card ≤ (wins (flip R) U z).card+1)
    (cs : C ⊆ S) (ec : E ⊆ C) (removed : S \ C ⊆ neg D S o)
    (parents : ∀ x ∈ S \ C, ∀ y ∈ S, D x y → y ∈ E)
    (start' : Roots D R C E U A) : Roots D R S E U A := by
  obtain ⟨g,cg,gu,ga⟩ := start'
  let ok := fun F : Finset W => C ⊆ F ∧ ∃ f, CopyOn D R F f ∧ F.image f ⊆ U ∧ E.image f ⊆ A
  have start : ok C := ⟨Subset.rfl,g,cg,gu,ga⟩
  obtain ⟨F,hF,maxF⟩ := exists_max_image ((S.powerset).filter ok) card
    ⟨C,mem_filter.mpr ⟨mem_powerset.mpr cs,start⟩⟩
  obtain ⟨fs,cf,f,hf,fu,fa⟩ := mem_filter.mp hF
  rw [mem_powerset] at fs
  by_cases eq : F=S
  · subst F
    exact ⟨f,hf,fu,fa⟩
  obtain ⟨x,xs,xf⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨fs,eq⟩)
  have sz := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fs,eq⟩)
  have nx := removed (mem_sdiff.mpr ⟨xs,fun m => xf (cf m)⟩)
  obtain ⟨_,_,src,uniq⟩ := mem_filter.mp nx
  have choice : ∃ v ∈ U, v ∉ F.image f ∧ ∀ y ∈ F, D x y → R v (f y) := by
    by_cases e : ∃ y ∈ F, D x y
    · obtain ⟨y,yf,xy⟩ := e
      have yc := parents x (mem_sdiff.mpr ⟨xs,fun m => xf (cf m)⟩) y (fs yf) xy
      have hy := fa (mem_image_of_mem f yc)
      have h := deg _ hy
      have size := (hf.restrict (erase_subset y F)).size
      rw [card_erase_of_mem yf] at size
      have fp := card_pos.mpr (show F.Nonempty from ⟨y,yf⟩)
      obtain ⟨v,hv,ne⟩ := exists_mem_notMem_of_card_lt_card
        (show ((F.erase y).image f).card < (wins (flip R) U (f y)).card by omega)
      refine ⟨v,(mem_filter.mp hv).1,?_,fun w hw xw => uniq y (fs yf) w (fs hw) xy xw ▸ (mem_filter.mp hv).2⟩
      intro m
      obtain ⟨w,hw,rfl⟩ := mem_image.mp m
      by_cases a : w=y
      · subst w;exact tour.irrefl (sub hy) (mem_filter.mp hv).2
      exact ne (mem_image_of_mem _ (mem_erase.mpr ⟨a,hw⟩))
    · obtain ⟨v,hv,ne⟩ := exists_mem_notMem_of_card_lt_card (show (F.image f).card < U.card by rw [hf.size];omega)
      exact ⟨v,hv,ne,fun y a b => (e ⟨y,a,b⟩).elim⟩
  obtain ⟨v,hv,ne,arc⟩ := choice
  have one : CopyOn D R {x} (fun _ => v) := by
    constructor
    · simp
    · intro i j a b d
      simp only [mem_singleton] at a b
      subst i;subst j;exact (ori.irr x d).elim
  obtain ⟨l,cl,lf,lv⟩ := hf.glue one (by simpa using xf) (by simpa using ne) (by
    intro z hz w hw
    rw [mem_singleton] at hw
    subst w
    exact ⟨fun h => (src ⟨z,fs hz,h⟩).elim,arc z hz⟩)
  have good : ok (F ∪ {x}) := by
    refine ⟨cf.trans subset_union_left,l,cl,?_,?_⟩
    · rw [image_union,image_congr lf,image_congr lv,image_singleton]
      exact union_subset fu (singleton_subset_iff.mpr hv)
    · rwa [image_congr (fun z hz => lf z (cf (ec hz)))]
  have h := maxF _ (mem_filter.mpr ⟨mem_powerset.mpr
    (union_subset fs (singleton_subset_iff.mpr xs)),good⟩)
  rw [card_union_of_disjoint (by simpa using xf),card_singleton] at h
  omega
variable (h : Bad T B D R H N)
include h
theorem separateLeaves (av : D o v) {x y : W} (i : x ∈ neg D (B v o) o)
    (j : y ∈ negativeLeaves (flip D) (B v o) o) (d : D x y) : False := by
  have c := h.cut (h.ori.edge av).symm
  obtain ⟨xs,xn,na,uniq⟩ := mem_filter.mp i
  obtain ⟨ys,yn,nb,uniq'⟩ := mem_filter.mp (mem_filter.mp j).1
  have p : ∀ z, z ≠ x ∧ z ≠ y := by
    apply propagate h.tree (a:=o) (P:=fun z => z ≠ x ∧ z ≠ y) ⟨xn.symm,yn.symm⟩
    intro a b prev e
    constructor
    · rintro rfl
      have m : a ∈ B v o := by by_contra no;exact xn (c.cross xs no e.symm).1
      exact prev.2 (uniq _ m _ ys ((h.ori.dir e.symm).mpr (fun l => na ⟨_,m,l⟩)) d)
    rintro rfl
    have m : a ∈ B v o := by by_contra no;exact yn (c.cross ys no e.symm).1
    exact prev.1 (uniq' _ m _ xs ((h.ori.reverse.dir e.symm).mpr (fun l => nb ⟨_,m,l⟩)) d)
  exact (p x).1 rfl

theorem bothLeaves [DecidableRel R] (av : D o v) (pos : 0 < A.card) (t : Tournament R U) (sub : A ⊆ U)
    (small : (B v o).card < N+1) (big : (B v o).card ≤ U.card)
    (en : 2*(B v o).card ≤ A.card+2*((neg D (B v o) o).card+
      (negativeLeaves (flip D) (B v o) o).card)+2)
    (deg : ∀ z ∈ A, (B v o).card ≤ (wins R U z).card+(neg D (B v o) o).card+1 ∧
        (B v o).card ≤ (wins (flip R) U z).card+1) :
    Roots D R (B v o) {o} U A := by
  let S := B v o
  let J := neg D S o
  let P := negativeLeaves (flip D) S o
  let C := S \ J
  let E := C \ P
  have js : J ⊆ S := filter_subset _ _
  have ps : P ⊆ C := by
    intro x hx
    obtain ⟨m,y,i,d⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨(mem_filter.mp m).1,fun l => (mem_filter.mp l).2.2.1 ⟨y,i,d⟩⟩
  have oc : o ∈ C := mem_sdiff.mpr ⟨(h.cut (h.ori.edge av).symm).inside,
    fun m => (mem_filter.mp m).2.1 rfl⟩
  have oe : o ∈ E := mem_sdiff.mpr ⟨oc,fun m => (mem_filter.mp (mem_filter.mp m).1).2.1 rfl⟩
  have c : C.card = S.card-J.card := card_sdiff_of_subset js
  have r : E.card = C.card-P.card := card_sdiff_of_subset ps
  have j := card_le_card js
  have p := card_le_card ps
  change S.card < _ at small
  change S.card ≤ _ at big
  change 2*S.card ≤ A.card+2*(J.card+P.card)+2 at en
  obtain ⟨g,cg,ga⟩ := h.ih E A (by omega) (t.restrict sub) (by omega) (fun _ => card_pos.mp pos)
  have first : Roots (flip D) (flip R) C E U A := by
    apply fillNeg (o:=o) h.ori.reverse t.reverse sub (by omega) _ sdiff_subset (Subset.refl _) _ _
      ⟨g,cg.reverse,ga.trans sub,ga⟩
    · intro z hz
      have a : S.card ≤ (wins R U z).card+J.card+1 := (deg z hz).1
      change C.card ≤ (wins R U z).card+1
      omega
    · intro x m
      obtain ⟨xc,ne⟩ := mem_sdiff.mp m
      have xp : x ∈ P := by by_contra no;exact ne (mem_sdiff.mpr ⟨xc,no⟩)
      obtain ⟨_,n,src,l⟩ := mem_filter.mp (mem_filter.mp xp).1
      exact mem_filter.mpr ⟨xc,n,fun ⟨y,i,d⟩ => src ⟨y,(mem_sdiff.mp i).1,d⟩,
        fun a i b j => l a (mem_sdiff.mp i).1 b (mem_sdiff.mp j).1⟩
    intro x m y i d
    exact mem_sdiff.mpr ⟨i,fun l => (mem_filter.mp (mem_filter.mp l).1).2.2.1
      ⟨x,(mem_sdiff.mp (mem_sdiff.mp m).1).1,d⟩⟩
  obtain ⟨l,cl,lu,la⟩ := first
  have rj : S \ C ⊆ J := fun _ m => by
    by_contra x
    exact (mem_sdiff.mp m).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp m).1,x⟩)
  have par : ∀ x ∈ S \ C, ∀ y ∈ S, D x y → y ∈ E := by
    intro x m y i d
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨i,fun j => (mem_filter.mp j).2.2.1 ⟨x,(mem_sdiff.mp m).1,d⟩⟩,
      fun j => separateLeaves h av (rj m) j d⟩
  obtain ⟨b,cb,bu,ba⟩ := fillNeg h.ori t sub big (fun z m => (deg z m).2)
    (show C ⊆ S from sdiff_subset) (show E ⊆ C from sdiff_subset) rj par ⟨l,cl.reverse,lu,la⟩
  exact ⟨b,cb,bu,(image_mono _ (singleton_subset_iff.mpr oe)).trans ba⟩
end SumnerCut.Mixed
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
omit [DecidableEq V] in
theorem sinkSide (sink : ∀ z, ¬D u z) : side D B u = ∅ := by
  have l : kids D u = ∅ := eq_empty_iff_forall_notMem.mpr fun z j => sink z (kid.mp j)
  rw [side,l,group_zero]

variable (h : Bad T B D R H N)
include h
theorem sinkRest [DecidableRel R] (a : D o u) (sink : ∀ z, ¬D u z)
    (os : o ∈ S) (sx : B o u ⊆ S) (sc : S.card=(B o u).card+s+1)
    (small : S.card < N+1) (t : Tournament R U) (big : N+1+S.card ≤ U.card+2)
    (qi : Quota (N+1) D R (group B u (ins D o u)) (ins D o u) e)
    {L : Finset V} (lu : L ⊆ U) (la : L ⊆ A)
    (many : 2*s+2 ≤ L.card) (pred : ∀ y ∈ L, S.card+e ≤ (wins (flip R) U y).card+1) :
    Roots D R S {o} U A := by
  let Z := insert u (S \ B o u)
  have c := h.cut (h.ori.edge a)
  have zo : o ∈ Z := mem_insert_of_mem (mem_sdiff.mpr ⟨os,c.outside⟩)
  have zu : u ∈ Z := mem_insert_self _ _
  have only (z) (m : z ∈ Z) (j : z ∈ B o u) : z=u :=
    (mem_insert.mp m).resolve_right fun k => (mem_sdiff.mp k).2 j
  have eq : B o u ∪ Z = S := by
    ext x
    simp only [Z,mem_union,mem_insert,mem_sdiff]
    by_cases i : x ∈ B o u
    · simp [i,sx i]
    have ne : x ≠ u := by rintro rfl;exact i c.inside
    simp [i,ne]
  have zc : Z.card ≤ s+2 := by
    have l := card_sdiff_of_subset sx
    have p := card_pos.mpr (show (B o u).Nonempty from ⟨_,c.inside⟩)
    exact (card_insert_le _ _).trans (by omega)
  have p := card_pos.mpr (show (B o u).Nonempty from ⟨_,c.inside⟩)
  obtain ⟨g,cg,gl⟩ := h.ih Z L (by omega) (t.restrict lu) (by omega) (fun _ => card_pos.mp (by omega))
  have sp := spare t (lu (gl (mem_image_of_mem _ zu))) (mem_image_of_mem g zu)
  rw [cg.size] at sp
  have d := pred _ (gl (mem_image_of_mem _ zu))
  have si := dims h a
  rw [sinkSide sink,card_empty] at si
  obtain ⟨l,cl,ll,m,_⟩ := fork h a t zo zu cg (gl.trans lu) only qi
    (by omega) (by omega) (by rw [sinkSide sink,card_empty];omega) (la (gl (mem_image_of_mem _ zo)))
  rw [eq] at cl ll
  exact ⟨l,cl,ll,by simpa using m⟩

omit [DecidableEq W] in
theorem largeScore [DecidableRel R] : ∃ x ∈ H, N ≤ (wins R H x).card := by
  by_contra! low
  have sum := SumnerSinkPairs.internal H (wins R H) (winsArc h.tour Subset.rfl)
    (fun x hx m => h.tour.irrefl hx (mem_filter.mp m).2)
  have l : (∑ x ∈ H, ((wins R H x ∩ H).card:ℤ)) ≤ ∑ _ ∈ H, ((N:ℤ)-1) := by
    apply sum_le_sum
    intro x hx
    have le := card_le_card (show wins R H x ∩ H ⊆ wins R H x from inter_subset_left)
    have := low x hx
    omega
  rw [sum_const,nsmul_eq_mul] at l
  have c : (H.card:ℤ) = 2*(N:ℤ) := by have := h.host;omega
  have p : 0 < (N:ℤ) := by have := h.positive;omega
  rw [c] at sum l
  nlinarith
end SumnerCut.Mixed
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable (h : Bad T B D R H N)
include h
theorem allOut [DecidableRel R] (src : ∀ z, ¬D z o)
    (qo : Quota (N+1) D R (side D B o) (kids D o) q) :
    ∀ x ∈ H, (wins R H x).card < N+q := by
  intro x hx
  have z : side (flip D) B o = ∅ := sinkSide (D:=flip D) (fun z => src z)
  have l := sizes h o
  rw [z,card_empty] at l
  have qi := (tailQ h.rev (o:=o) (E:=kids (flip D) o) Subset.rfl).reverse
  have e := gap h hx qi qo (by change (side (flip D) B o).card+((side (flip D) B o).card-2) ≤ _;rw [z,card_empty];omega)
  omega

theorem lastQuota (a : D o u) (first : Quota (N+1) D R (B o u) {u} p)
    (mx : ∀ w ∈ (kids D o).erase u, (B o w).card ≤ (B o u).card+2) :
    Quota (N+1) D R (side D B o) (kids D o) p := by
  have one : ∀ x ∈ ({u} : Finset W), T.Adj o x := by simpa using h.ori.edge a
  have more := fun x (m : x ∈ (kids D o).erase u) => adj h x (mem_erase.mp m).2
  have sep : Disjoint ((kids D o).erase u) ({u} : Finset W) := by simp
  have ds := group_disjoint h.tree h.cut more one sep
  have link := group_unlinked h.tree h.cut more h.ori one sep
  rw [group_single] at ds link
  have q1 := (basic h (erase_subset _ _) mx).append first (group_roots h.cut more)
    (singleton_subset_iff.mpr (h.cut (h.ori.edge a)).inside) ds link
  rw [union_comm,union_comm _ ({u} : Finset W),singleton_union,←group_insert,
      insert_erase (kid.mpr a),Nat.sub_self,max_eq_right (Nat.zero_le _)] at q1
  exact q1

theorem quotaPos (src : ∀ z, ¬D z o) (a : D o u)
    (half : 2*(B o u).card ≤ N+1)
    (mx : ∀ w ∈ (kids D o).erase u, (B o w).card ≤ (B o u).card+2) :
    0 < reachQuota D (B o u) u := by
  classical
  have l := lastQuota h a (marked_root_quota h.tree h.ori h.ih (h.cut (h.ori.edge a)).inside half) mx
  obtain ⟨x,i,d⟩ := largeScore h
  have := allOut h src l x i
  omega

theorem mixedOfZero (a : D o u) (half : 2*(B o u).card ≤ N+1)
    (q : Quota (N+1) D R (B u o) {o} 0) : ∃ y, D u y := by
  classical
  by_contra! sink
  have l := opposite_card h.tree h.cut (h.ori.edge a)
  rw [h.order] at l
  have mx (w) (m : w ∈ (kids (flip D) u).erase o) : (B u w).card ≤ (B u o).card+2 := by
    have c := card_lt_card (child_smaller h.tree h.cut (h.ori.edge a)
      (adj h.rev _ (mem_erase.mp m).2) (mem_erase.mp m).1)
    omega
  obtain ⟨x,i,d⟩ := largeScore h.rev
  have := allOut h.rev (o:=u) (fun z => sink z)
    (lastQuota h.rev (o:=u) (u:=o) a q.reverse mx) _ i
  omega
end SumnerCut.Mixed
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U : Finset V}
  {o u : W} {I O E J C : Finset W} {A P : ℕ} {f : W → V}
theorem mixedCap [DecidableRel R] (h : Bad T B D R U N)
    (e : D o u) (half : 2*(B o u).card ≤ N+1) (mixed : ∃ y, D u y)
    (cap : ∀ x ∈ U, (wins R U x).card+A+2 ≤ N+(B o u).card)
    (comp : Quota (N+1) D R (B u o) {o} A) (small : A ≤ (B u o).card-2)
    : False := by
  obtain ⟨y,d⟩ := mixed
  have pos := card_pos.mpr (show (side D B u).Nonempty from
    ⟨y,group_roots h.cut (adj h) (kid.mpr d)⟩)
  have b := opposite_card h.tree h.cut (h.ori.edge e)
  rw [h.order] at b
  have ord := sizes h u
  let K := (kids (flip D) u).erase o
  let s := (group B u K).card
  have split : (side (flip D) B u).card = (B u o).card+s := sizeBranch h.rev e
  have bound (x) (m : x ∈ kids D u) : 2*(B u x).card ≤ N+1 := by
    have ne : x ≠ o := by rintro rfl;exact h.ori.no e (kid.mp m)
    have lt := card_lt_card (child_smaller h.tree h.cut (h.ori.edge e) (adj h x m) ne)
    omega
  have maxi : ∀ x, T.Adj u x → (B u x).card ≤ (B u o).card := by
    intro x hx
    by_cases ne : x=o
    · rw [ne]
    have lt := card_lt_card (child_smaller h.tree h.cut (h.ori.edge e) hx ne)
    omega
  let a := max (A-s) (s-2)
  have qi : Quota (N+1) D R (side (flip D) B u) (kids (flip D) u) a :=
    (appendQ h.rev (o:=u) (u:=o) e comp.reverse (tailQ h.rev (erase_subset _ _))).reverse
  have qo : Quota (N+1) D R (side D B u) (kids D u) ((side D B u).card-2) :=
    tailQ h (Subset.refl _)
  have ai : a < (side (flip D) B u).card := by unfold a;omega
  have jump' := twoLists h qi qo ai (by omega) maxi
  have aa : a+s=A ∧ 2*s+3 ≤ A := by unfold a at *;omega
  obtain ⟨x,m,dx⟩ := largeScore h
  have deg := h.tour.degrees m
  rw [h.host] at deg
  have c := cap x m
  have l := gap h m qi qo (by omega)
  omega
end SumnerCut.Mixed

namespace SumnerSinkBoth
open Finset SumnerSinkPairs
variable {β : Type*} [DecidableEq β]
private theorem low_empty (R : Finset β) (F : β → Finset β)
    (orient : DirectedOn R F) (free : ∀ x ∈ R, x ∉ F x)
    (s D : ℤ) (many : 3*s+1 < (R.card:ℤ)) (large : 2*s < D)
    (avoid : ∀ x ∈ R, ∀ y ∈ R, y ∈ F x →
      2*s < ((F x).card:ℤ) → D ≤ ((F y).card:ℤ))
    (few : ((R.filter (fun x => ((F x).card:ℤ) ≤ 2*s)).card:ℤ) ≤ 2*s+1) :
    ∀ x ∈ R, 2*s < ((F x).card:ℤ) := by
  let L := R.filter (fun x => ((F x).card:ℤ) ≤ 2*s)
  change (L.card:ℤ) ≤ 2*s+1 at few
  have sub : L ⊆ R := filter_subset _ _
  have row (x : β) (hx : x ∈ L) :
      ((F x ∩ L).card:ℤ) ≤ 2*s-R.card+L.card := by
    have hlt := (mem_filter.mp hx).2
    have covers : R \ L ⊆ F x \ L := by
      intro y hy
      obtain ⟨yr, yl⟩ := mem_sdiff.mp hy
      have ne : x ≠ y := by intro e; exact yl (e ▸ hx)
      have high : 2*s < ((F y).card:ℤ) := by
        by_contra! h
        exact yl (mem_filter.mpr ⟨yr,h⟩)
      refine mem_sdiff.mpr ⟨?_, yl⟩
      rcases orient x (sub hx) y yr ne with edge | edge
      · exact edge.1
      have := avoid y yr x (sub hx) edge.1 high
      omega
    have le := card_le_card covers
    rw [card_sdiff_of_subset sub] at le
    have count := card_sdiff_add_card_inter (F x) L
    omega
  have tot := sum_le_sum row
  rw [sum_const,nsmul_eq_mul] at tot
  have inL := internal L F
    (fun x hx y hy n => orient x (sub hx) y (sub hy) n) (fun x hx => free x (sub hx))
  intro x hx
  by_contra! low
  have n : 0 < (L.card:ℤ) := by
    have p : 0 < L.card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,low⟩⟩
    omega
  have delta : 0 < 2*(R.card:ℤ)-4*s-L.card-1 := by omega
  nlinarith only [inL,tot,mul_pos n delta]

theorem sink_cut
    (R U : Finset β) (F : β → Finset β)
    (m k s d N h P q A J L Q : ℤ)
    (klo : 3 ≤ k) (nn : 0 ≤ s)
    (mgt : 2*s < m) (kgt : 2*s < k)
    (branch : (k ≤ m ∧ m ≤ k+s+1 ∧ Q = s+1 ∧ 0 < P) ∨ (m ≤ k ∧ k ≤ m+s+1 ∧ Q = 0))
    (hd : d = m+s) (hN : N = m+k+s) (hh : h = 2*d+k)
    (cardR : (R.card:ℤ) ≥ d+1+Q) (cardU : (U.card:ℤ) = h)
    (basic : P ≤ m-2) (last : q ≤ P) (first : q ≤ max 0 (max (P-s) (s-2)))
    (child : A ≤ m-3) (charge : P ≤ J) (joint : 0 < A → 0 < P → P+A ≤ 2*J+2)
    (nleaves : J ≤ L) (leaves : A ≤ L)
    (sub : ∀ x ∈ R, F x ⊆ U)
    (orient : DirectedOn R F) (free : ∀ x ∈ R, x ∉ F x) :
    (∃ x ∈ R, d+q ≤ ((F x).card:ℤ)) ∨
    (A ≤ k-q ∧ ∀ x ∈ R, d+A ≤ h-1-(F x).card) ∨
    (∃ x ∈ R, ∃ y ∈ R, y ∈ F x ∧ 2*s+1 ≤ ((F x).card:ℤ) ∧
      d+A ≤ h-1-(F y).card) ∨
    (∃ W ⊆ R, 2*s+2 ≤ (W.card:ℤ) ∧ ∀ y ∈ W, d+A ≤ h-1-(F y).card) ∨
    (∃ W ⊆ R, 2*(d-L) ≤ (W.card:ℤ) ∧ 0 < W.card ∧ ∀ y ∈ W,
      d-J ≤ ((F y).card:ℤ) ∧ d ≤ h-1-(F y).card) ∨
    (∃ x ∈ R, ∃ y ∈ R, y ∈ F x ∧ x ∉ F y ∧ ∃ δ : ℤ,
      1 ≤ δ ∧ δ ≤ s ∧ 2*s+1 ≤ ((F x).card:ℤ) ∧
      s+δ ≤ ((F x ∩ F y).card:ℤ) ∧ m-1+A ≤ h-2-(F y).card-(s-δ)) := by
  have cap : m ≤ k+s+1 := by omega
  have rev : k ≤ m+s+1 := by omega
  have nq : 0 ≤ Q := by omega
  have budget := SinkCut.quota m k s P q kgt klo cap basic first
  by_cases direct : ∃ x ∈ R, d+q ≤ ((F x).card:ℤ)
  · exact Or.inl direct
  right
  have low (x : β) (hx : x ∈ R) : d+k-q ≤ h-1-(F x).card := by
    have : ((F x).card:ℤ) < d+q :=
      lt_of_not_ge (fun ge => direct ⟨x,hx,ge⟩)
    omega
  by_cases enough : A ≤ k-q
  · exact Or.inl ⟨enough,fun x hx => by have := low x hx; omega⟩
  right
  by_cases adj : ∃ x ∈ R, ∃ y ∈ R, y ∈ F x ∧ 2*s+1 ≤ ((F x).card:ℤ) ∧
      d+A ≤ h-1-(F y).card
  · exact Or.inl adj
  right
  have avoid (x : β) (hx : x ∈ R) (y : β) (hy : y ∈ R)
      (edge : y ∈ F x) (score : 2*s < ((F x).card:ℤ)) :
      N-A ≤ ((F y).card:ℤ) := by
    by_contra! bad
    exact adj ⟨x,hx,y,hy,edge,by omega,by omega⟩
  let B := R.filter (fun x => ((F x).card:ℤ) ≤ 2*s)
  by_cases many : 2*s+2 ≤ (B.card:ℤ)
  · left
    refine ⟨B, filter_subset _ _, many, fun y hy => ?_⟩
    have := (mem_filter.mp hy).2
    omega
  right
  have score := low_empty R F orient free s (N-A) (by omega) (by omega)
    avoid (show (B.card:ℤ) ≤ 2*s+1 by omega)
  let G := R.filter (fun x => N-A ≤ ((F x).card:ℤ))
  have gsub : G ⊆ R := filter_subset _ _
  have ones : (R \ G).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xr,xg⟩ := mem_sdiff.mp hx
    obtain ⟨yr,yg⟩ := mem_sdiff.mp hy
    by_contra ne
    rcases orient x xr y yr ne with edge | edge
    · exact yg (mem_filter.mpr ⟨yr,avoid x xr y yr edge.1 (score x xr)⟩)
    · exact xg (mem_filter.mpr ⟨xr,avoid y yr x xr edge.1 (score y yr)⟩)
  rw [card_sdiff_of_subset gsub] at ones
  have gc : d+Q ≤ (G.card:ℤ) := by omega
  have positive : 0 < P := by omega
  have chg := joint (by omega) positive
  have chg' : k+1 ≤ J+L := by omega
  by_cases small : 2*(d-L) ≤ d+Q
  · left
    refine ⟨G, gsub, by omega, by omega, fun y hy => ?_⟩
    have := (mem_filter.mp hy).2
    have := low y (gsub hy)
    omega
  right
  let δ := A+q-k
  have pos : 0 < δ := by dsimp [δ]; omega
  have fmt : δ ≤ s ∧ 4*(s+δ) < 4*(N-A)-h-4 := by
    dsimp [δ]
    omega
  have bounds : h < 4*((G.card:ℤ)-1) ∧ 2 ≤ (G.card:ℤ) := by omega
  have avg : (U.card:ℤ)*G.card < 4*(N-A-(s+δ))*((G.card:ℤ)-1) := by
    have p := mul_le_mul_of_nonneg_right
      (show h+4 ≤ 4*(N-A-(s+δ)) by omega) (show 0 ≤ (G.card:ℤ)-1 by omega)
    rw [cardU]
    nlinarith only [p,bounds.1]
  obtain ⟨x,hx,y,hy,ne,common⟩ := SumnerNeighbour.overlap G U F
    (fun z hz => sub z (gsub hz)) (by omega) (N-A) (s+δ)
    (fun z hz => (mem_filter.mp hz).2) avg
  have xr := gsub hx
  have yr := gsub hy
  have finish (a : β) (ha : a ∈ R) : m-1+A ≤ h-2-(F a).card-(s-δ) := by
    have := low a ha
    dsimp [δ]
    omega
  rcases orient x xr y yr ne with edge | edge
  · exact ⟨x,xr,y,yr,edge.1,edge.2,δ,by omega,fmt.1,by have := score x xr; omega,
      by omega, finish y yr⟩
  · rw [inter_comm] at common
    exact ⟨y,yr,x,xr,edge.1,edge.2,δ,by omega,fmt.1,by have := score y yr; omega,
      by omega, finish x xr⟩

end SumnerSinkBoth
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
set_option maxHeartbeats 1700000 in
theorem sinkQuotaBoth (h : Bad T B D R H N)
    (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (sink : ∀ z, ¬D u z)
    (lo2 : 3 ≤ (B o u).card)
    (lo : 3 ≤ (B o v).card)
    (minor : 2*(group B o (rest D o v u)).card < (B o v).card)
    (minor' : 2*(group B o (rest D o v u)).card < (B o u).card)
    (half : 2*(B o u).card ≤ N+1) (half' : 2*(B o v).card ≤ N+1)
    (choice : ((B o v).card ≤ (B o u).card ∧ p=(group B o (rest D o v u)).card+1) ∨
      ((B o u).card ≤ (B o v).card ∧ p=0)) :
    Quota (N+1) D R (B v o) {o} p := by
  classical
  intro U' A' t' sub' big' many'
  let s := (group B o (rest D o v u)).card
  let m := (B o u).card
  let k := (B o v).card
  change 3 ≤ k at lo
  change 3 ≤ m at lo2
  change (k ≤ m ∧ p=s+1) ∨ (m ≤ k ∧ p=0) at choice
  change 2*s < m at minor'
  change 2*k ≤ _ at half'
  change 2*s < k at minor
  change 2*m ≤ _ at half
  have n : N=k+m+s := one_drop h src av a ne
  have sc : (B v o).card = m+s+1 := by
    have l := opposite_card h.tree h.cut (h.ori.edge av)
    rw [h.order] at l
    change k + _ = _ at l
    omega
  have small : (B v o).card < N+1 := by omega
  have sx : B o u ⊆ B v o := by
    rw [source_split h src av,(split_rest h a ne).1];exact subset_union_left.trans (subset_insert _ _)
  have os := (h.cut (h.ori.edge av).symm).inside
  obtain ⟨q,qo,ql,qf⟩ := listOrder h a ne half (by change s ≤ m;omega)
  obtain ⟨e,qi,_,cap,le,charge⟩ := innerLeaves h a sx os half
  let P := reachQuota D (B o u) u
  have bound : P ≤ m-2 := (quota_bound h.tree h.ori h.cut
    (h.cut (h.ori.edge a)).inside).trans (Nat.sub_le _ _)
  have pos : k ≤ m → 0 < P := by
    intro major
    apply quotaPos h src a half
    intro w j
    by_cases c : w=v
    · subst w;change k ≤ m+2;omega
    have l := mem_erase.mp j
    have r : w ∈ rest D o v u := mem_erase.mpr ⟨l.1,mem_erase.mpr ⟨c,l.2⟩⟩
    have b : (B o w).card ≤ s := card_le_card (subset_branch r)
    change _ ≤ m+2;omega
  change q ≤ P at ql
  change q ≤ max (P-s) (s-2) at qf
  have side0 : side D B u = ∅ := sinkSide sink
  have z := dims h a
  rw [side0,card_empty] at z charge
  let i := (group B u (ins D o u)).card
  change m=0+i+1 at z
  change e ≤ i-2 at cap
  let J := (neg D (B v o) o).card
  let L := J+(negativeLeaves (flip D) (B v o) o).card
  have pl : P ≤ J := sinkLeaves h a sink sx
  change e ≤ L at le
  obtain ⟨A,aa,cs⟩ := exists_subset_card_eq many'
  obtain ⟨U,sub,uu,hh⟩ := exists_subsuperset_card_eq (aa.trans sub') (n:=2*(m+s)+k)
    (by omega) (by omega)
  have t := t'.restrict uu
  have big : N+1+(B v o).card ≤ U.card+2 := by omega
  suffices sol : Roots D R (B v o) {o} U A by
    obtain ⟨g,cg,gu,ga⟩ := sol
    exact ⟨g,cg,gu.trans uu,ga.trans aa⟩
  have alt := SumnerSinkBoth.sink_cut A U (wins R U) m k s (↑m+↑s) N U.card P q e J L p
    (by omega) (by omega) (by omega) (by omega) (by
      rcases choice with ⟨h,_⟩|h
      · have := pos h;omega
      omega) rfl (by omega) (by omega)
    (by omega) rfl (by omega) (by omega) (by omega) (by omega) (by omega)
    (by intro he hp; have l := charge (p:=P) rfl (by omega) (by omega);change P+e ≤ 0+2*J+2 at l;omega)
    (by unfold L;omega) (by omega) (fun _ _ => filter_subset _ _)
    (winsArc t sub) (fun _ j l => t.irrefl (sub j) (mem_filter.mp l).2)
  rcases alt with ⟨x,xa,dx⟩|⟨_,pred⟩|⟨x,xa,y,ya,xy,dx,dy⟩|⟨G,gs,len,pred⟩|
    ⟨G,gs,len,positive,degs⟩|⟨x,xa,y,ya,xy,_,δ,dl,du,dx,common,pred⟩
  · exact sourceQ h src av t big qo (sub xa) xa (by omega)
  · apply sinkRest h a sink os sx (s:=s) sc small t big qi sub Subset.rfl (by omega)
    intro y ya
    have := pred y ya
    have d := t.degrees (sub ya)
    omega
  · have d := t.degrees (sub ya)
    have cg : CopyOn D R (insert u ∅) (fun _ => y) := by
      constructor
      · simp
      · intro i j r l d
        simp only [mem_insert,notMem_empty,or_false] at r l
        subst i;subst j;exact (h.ori.irr u d).elim
    exact fan h src av a ne t big qi rfl rfl xa (sub xa) (empty_subset _) cg (by simpa using xy)
      (by rw [card_empty];change 2*s+0+1 ≤ _;omega) (Nat.zero_le _) (Or.inl rfl)
      (Or.inl ⟨side0.symm,by rw [card_empty];change i+e+s+0+1 ≤ (wins (flip R) U y).card;omega⟩)
  · apply sinkRest h a sink os sx (s:=s) sc small t big qi (gs.trans sub) gs (by omega)
    intro y ya
    have := pred y ya
    have d := t.degrees (sub (gs ya))
    omega
  · obtain ⟨g,cg,gu,gg⟩ := bothLeaves h av positive t (gs.trans sub) small (by omega)
      (by change 2*(B v o).card ≤ G.card+2*L+2;omega) (by
        intro y ya
        have l := degs y ya
        have d := t.degrees (sub (gs ya))
        change (B v o).card ≤ _+J+1 ∧ _
        omega)
    exact ⟨g,cg,gu,gg.trans gs⟩
  have d := t.degrees (sub ya)
  have ly := card_le_card (show wins R U x ∩ wins R U y ⊆ wins R U y from inter_subset_right)
  exact simpleFan h src av a ne t big qi (s:=s) rfl xa (sub xa) xy (by omega)
    (δ:=δ.toNat) (by omega) (Or.inr (by omega)) (by rw [side0,card_empty];omega)
    (by change i+e+s+1 ≤ _;omega)
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
set_option maxHeartbeats 1900000 in
theorem softQuota (h : Bad T B D R H N)
    (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (lo : 3 ≤ (B o u).card) (major : (B o u).card ≤ (B o v).card)
    (minor : 2*(group B o (rest D o v u)).card < (B o u).card) :
    Quota (N+1) D R (B v o) {o} (max (reachQuota D (B v o) o) (group B o (rest D o v u)).card) := by
  classical
  intro U A t sub big many
  let s := (group B o (rest D o v u)).card
  let m := (B o u).card
  let k := (B o v).card
  change 3 ≤ m at lo
  change m ≤ k at major
  change 2*s < m at minor
  change (B v o).card+max (reachQuota D (B v o) o) s ≤ A.card at many
  have n : N=k+m+s := one_drop h src av a ne
  have sc : (B v o).card = m+s+1 := by
    have l := opposite_card h.tree h.cut (h.ori.edge av)
    rw [h.order] at l
    change k + _ = _ at l
    omega
  have half : 2*(B o u).card ≤ N+1 := by change 2*m ≤ _;omega
  have small : (B v o).card < N+1 := by omega
  have sx : B o u ⊆ B v o := by
    rw [source_split h src av,(split_rest h a ne).1];exact subset_union_left.trans (subset_insert _ _)
  have os := (h.cut (h.ori.edge av).symm).inside
  have us := sx (h.cut (h.ori.edge a)).inside
  have uo := reach_step (reach_root os) us a
  obtain ⟨q,qo,ql,qf⟩ := listOrder h a ne half (by change s ≤ m;omega)
  obtain ⟨e,qi,le,cap,_,charge⟩ := innerLeaves h a sx os half
  let P := reachQuota D (B o u) u
  have bound : P ≤ m-2 := (quota_bound h.tree h.ori h.cut
    (h.cut (h.ori.edge a)).inside).trans (Nat.sub_le _ _)
  change q ≤ P at ql
  change q ≤ max (P-s) (s-2) at qf
  by_cases high : ∃ x ∈ A, m+s+q ≤ (wins R U x).card
  · obtain ⟨x,xa,d⟩ := high
    exact sourceQ h src av t big qo (sub xa) xa (by omega)
  push Not at high
  obtain ⟨g,cg,ga,_⟩ := plantSource h src os a us (t.restrict sub) (by omega)
  have ua := ga (mem_image_of_mem _ uo)
  have oa := ga (mem_image_of_mem _ (reach_root os))
  have excessBound (x) (i : x ∈ A) : (B v o).card+s ≤ (wins (flip R) U x).card+1 ∧
      (B v o).card+(B o u).card ≤ (wins (flip R) U x).card+1+reachQuota D (B o u) u := by
    have d := high x i
    have deg := t.degrees (sub i)
    change _ ∧ (B v o).card+m ≤ _+P
    omega
  have deg := fun z hz => excessBound (g z) (ga (mem_image_of_mem _ hz))
  have direct' := direct (A:=A) h src a os sx (s:=s) sc half small t big le cg (ga.trans sub) deg
  have d := t.degrees (sub ua)
  by_cases ok : (B v o).card+e ≤ (wins (flip R) U (g u)).card+1
  · exact direct' ok oa
  let M := U.card-2*(m+s)
  have lb : k ≤ M := by unfold M;omega
  have ex : M < q+e := by
    have z := high (g u) ua
    unfold M;omega
  let i := (group B u (ins D o u)).card
  let b := (side D B u).card
  have sz : m=b+i+1 := dims h a
  change e ≤ i-2 at cap
  have ch : P+e ≤ b+2*(neg D (B v o) o).card+2 := charge (p:=P) rfl (by omega) (by omega)
  have hh : U.card = 2*(m+s)+M := by unfold M;omega
  have score := high (g u) ua
  by_cases plenty : i+e+s+1 ≤ (wins (flip R) U (g u)).card
  · exact swapRegion h a os sx (s:=s) sc small t big qi cg (ga.trans sub) (fun z j => (deg z j).1)
      plenty (by change 2*b+s ≤ _;omega) oa
  have count : m ≤ 2*(neg D (B v o) o).card+1 := by omega
  exact placeNeg h.ori t sub os (fun x j => by have := (excessBound x j).1;omega)
    h.ih small (by omega) (by omega) (by omega)
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable (h : Bad T B D R H N)
include h
theorem abundant (src : ∀ z, ¬D z o) (a : D o u) (os : o ∈ S)
    (sx : B o u ⊆ S) (sc : S.card=(B o u).card+s+1)
    (mix : ∃ y, D u y) (pos : 0 < reachQuota D S o) :
    reachQuota D S o + 1 ≤ (negativeLeaves (flip D) (B o u) u).card+s ∧
    reachQuota D S o + 1 ≤ (side D B u).card+s := by
  have c := h.cut (h.ori.edge a)
  have us := sx c.inside
  have i := sink_single (D:=flip D) (S:=S) (top:=o) (fun z _ => src z)
  have g : Gate D S o o u := ⟨reach_root os,us,
    fun z => (h.ori.edge a).ne (mem_singleton.mp (i z)).symm,a⟩
  have k := card_le_card ((outLeaves_subset (D:=flip D)).trans i)
  rw [card_singleton] at k
  have notLeaf : o ∉ outLeaves D (reach D S o) := fun hz =>
    (outLeaves_reach (reach_root os)).mp hz ⟨u,us,a⟩
  have j := chargeExact h.tree h.ori.reverse h.cut os notLeaf
  rw [missed_reverse] at j
  have sub : insert o (B o u) ⊆ S := insert_subset os sx
  have count := card_sdiff_of_subset sub
  rw [card_insert_of_notMem c.outside] at count
  obtain ⟨y,d⟩ := mix
  have yu := (h.cut (h.ori.edge d)).inside
  have ys := sx (subOut h a (subset_branch (kid.mpr d) yu))
  have l : negativeLeaves (flip D) S o ⊆
      negativeLeaves (flip D) (B o u) u ∪ (S \ insert o (B o u)) := by
    intro z m
    obtain ⟨j',b,bm,db⟩ := mem_filter.mp m
    obtain ⟨zs,zo,no,un⟩ := mem_filter.mp j'
    by_cases zx : z ∈ B o u
    · have ne : z ≠ u := by rintro rfl;exact no ⟨y,ys,d⟩
      have bx : b ∈ B o u := by by_contra out;exact ne (c.cross zx out (h.ori.edge db).symm).1
      exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨zx,ne,
        fun ⟨b,i,e⟩ => no ⟨b,sx i,e⟩,fun i m k n => un i (sx m) k (sx n)⟩,b,bx,db⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨zs,fun z => (mem_insert.mp z).elim zo zx⟩)
  have bound := (card_le_card l).trans (card_union_le _ _)
  have sl : outLeaves D (reach D S o) ⊆ side D B u ∪ (S \ insert o (B o u)) := by
    intro z m
    have zo : z ≠ o := by rintro rfl;exact notLeaf m
    have zh := outLeaves_subset m
    by_cases zx : z ∈ B o u
    · have r := (g.enter h.tree h.ori h.cut os zh zx).2
      have nu : z ≠ u := by rintro rfl;exact (outLeaves_reach zh).mp m ⟨y,ys,d⟩
      have within : z ∈ insert u (down D B S u) := by
        obtain ⟨_,_,child,cross,_⟩ := down_info h.tree h.ori h.cut a (S:=S) rfl
        apply reach_induction (P := fun v => v ∈ insert u (down D B S u)) (mem_insert_self _ _) _ r
        intro i w _ jw ij ih
        have ws := (mem_inter.mp (reach_subset jw)).1
        rcases mem_insert.mp ih with eq|ip
        · subst i;exact mem_insert_of_mem (child w ws ij)
        by_cases wp : w ∈ down D B S u
        · exact mem_insert_of_mem wp
        exact mem_insert.mpr (Or.inl (cross i ip w ws wp (h.ori.edge ij)).1)
      have ds : down D B S u ⊆ side D B u :=
        inter_subset_right.trans (monoG (fun _ hz => kid.mpr (mem_filter.mp hz).2))
      exact mem_union_left _ (ds ((mem_insert.mp within).resolve_left nu))
    exact mem_union_right _ (mem_sdiff.mpr ⟨reach_subset zh,fun i => (mem_insert.mp i).elim zo zx⟩)
  have cap := (card_le_card sl).trans (card_union_le _ _)
  change (outLeaves D (reach D S o)).card ≤ (negativeLeaves (flip D) S o).card+(missed D S o).card at j
  unfold reachQuota at *
  omega

variable [DecidableRel R]
theorem escape (src : ∀ z, ¬D z o) (a : D o u) (av : D o v) (ne : u ≠ v)
    (sm : 2*(group B o (rest D o v u)).card < (B o u).card)
    (major : (B o u).card ≤ (B o v).card)
    (half : 2*(B o v).card ≤ N+1)
    {x : V} (xh : x ∈ H) (cf : CopyOn D R (B o u) f)
    (fu : (B o u).image f ⊆ H.erase x) (root : R x (f u))
    (pay : N+(B o v).card ≤ (wins R H x).card+(group B o (rest D o v u)).card+
      ((B o u).image f ∩ wins (flip R) H x).card+2)
    (base : N ≤ (wins R H x).card) : False := by
  have eq : rest D o u v = rest D o v u := by unfold rest;rw [erase_right_comm]
  obtain ⟨p,qi,_,le⟩ := listOrder h av ne.symm half (by rw [eq];omega)
  rw [eq] at le
  have b := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge av)).inside).trans (Nat.sub_le _ _)
  have one : CopyOn D R {o} (fun _ => x) := by
    constructor
    · simp
    · intro i j r l d
      simp only [mem_singleton] at r l
      subst i;subst j;exact (h.ori.irr o d).elim
  have c := h.cut (h.ori.edge a)
  obtain ⟨g,cg,gx,gf⟩ := one.glue cf (by simpa using c.outside)
    (by rw [image_singleton,disjoint_singleton_left];exact fun m => (mem_erase.mp (fu m)).1 rfl) (by
      intro i hi j hj
      rw [mem_singleton] at hi
      subst i
      exact ⟨fun d => by rw [(c.cross hj c.outside (h.ori.edge d).symm).1];exact root,
        fun d => (src _ d).elim⟩)
  let Z := ({o} : Finset W) ∪ B o u
  let E := (kids D o).erase u
  have oz : o ∈ Z := mem_union_left _ (mem_singleton_self _)
  have gu : Z.image g ⊆ H := by
    unfold Z;rw [image_union,image_congr gx,image_congr gf,image_singleton]
    exact union_subset (singleton_subset_iff.mpr xh) (fu.trans (erase_subset _ _))
  have ds : Disjoint Z (group B o E) := disjoint_union_left.mpr
    ⟨disjoint_singleton_left.mpr fun m => out h o (monoG (erase_subset _ _) m),(splitBranch h a).2⟩
  have all : Z ∪ group B o E = univ := by
    unfold Z E;rw [union_assoc,←(splitBranch h a).1,singleton_union]
    have t := whole h o
    rw [sinkSide (D:=flip D) (fun z => src z),union_empty] at t
    exact t
  have ord := congrArg card all
  rw [card_union_of_disjoint ds,card_univ,h.order] at ord
  have zc : Z.card = (B o u).card+1 := by unfold Z;rw [singleton_union,card_insert_of_notMem c.outside]
  have bound : (group B o E).card+p ≤ (wins R H (g o) \ Z.image g).card := by
    rw [gx o (mem_singleton_self _)]
    let L := (B o u).image f
    have dis : Disjoint (wins R H x) (wins (flip R) H x) := by
      apply Finset.disjoint_left.mpr
      intro y hy j
      have ne : x ≠ y := by rintro rfl;exact h.tour.irrefl xh (mem_filter.mp hy).2
      exact (h.tour.arc xh (mem_filter.mp hy).1 ne).mp (mem_filter.mp hy).2 (mem_filter.mp j).2
    have co := card_le_card (show (L ∩ wins R H x) ∪ (L ∩ wins (flip R) H x) ⊆ L from
      union_subset inter_subset_left inter_subset_left)
    rw [card_union_of_disjoint (dis.mono inter_subset_right inter_subset_right)] at co
    have id : L.card = (B o u).card := cf.size
    change _ ≤ _+_+(L ∩ wins (flip R) H x).card+2 at pay
    have w := card_sdiff_add_card_inter (wins R H x) L
    rw [inter_comm] at w
    unfold Z;rw [image_union,image_congr gx,image_congr gf,image_singleton,singleton_union]
    have tr : wins R H x \ L ⊆ wins R H x \ insert x L := by
      intro y m
      obtain ⟨i,j⟩ := mem_sdiff.mp m
      exact mem_sdiff.mpr ⟨i,fun e => (mem_insert.mp e).elim
        (fun eq => h.tour.irrefl xh (eq ▸ (mem_filter.mp i).2)) j⟩
    exact le_trans (by omega) (card_le_card tr)
  obtain ⟨l,cl,lu,_⟩ := plantGroup (E:=E) h (erase_subset _ _) oz cg gu ds h.tour qi
    (by have := h.host;omega) bound
  rw [all] at cl lu
  exact h.miss ⟨l,cl,lu⟩
end SumnerCut.Mixed
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
omit [Fintype W] in
set_option maxHeartbeats 600000 in
theorem saveLeaves [DecidableRel R] (ori : Arcs T D)
    {J : Finset W} {L : Finset V}
    (t : Tournament R U) (sub : A ⊆ U) (lu : L ⊆ U)
    (tr : Trim (flip D) S J) (arc : ∀ z ∈ J, ∃ y ∈ S, D y z)
    (deg : ∀ z ∈ A, S.card ≤ (wins R U z).card+1 ∧ e ≤ (wins R L z).card)
    (start' : Fits D R (S \ J) A) (en : e ≤ J.card) :
    ∃ f, CopyOn D R S f ∧ S.image f ⊆ U ∧ (S \ J).image f ⊆ A ∧
      e ≤ (S.image f ∩ L).card := by
  let C := S \ J
  obtain ⟨g,cg,ga⟩ := start'
  let ok := fun F : Finset W => C ⊆ F ∧ ∃ f, CopyOn D R F f ∧ F.image f ⊆ U ∧
    C.image f ⊆ A ∧ min e (F.card-C.card) ≤ (F.image f ∩ L).card
  have start : ok C := ⟨Subset.rfl,g,cg,ga.trans sub,ga,by simp⟩
  obtain ⟨F,hF,maxF⟩ := exists_max_image ((S.powerset).filter ok) card
    ⟨C,mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,start⟩⟩
  obtain ⟨fs,cf,f,hf,fu,fa,count⟩ := mem_filter.mp hF
  rw [mem_powerset] at fs
  by_cases eq : F=S
  · subst F
    have size : C.card = S.card-J.card := card_sdiff_of_subset tr.1
    have le := card_le_card tr.1
    exact ⟨f,hf,fu,fa,by omega⟩
  obtain ⟨z,zs,zf⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨fs,eq⟩)
  have sz := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fs,eq⟩)
  have m : z ∈ J := by by_contra no;exact zf (cf (mem_sdiff.mpr ⟨zs,no⟩))
  obtain ⟨no,uniq,par⟩ := tr.2 z m
  obtain ⟨y,_,yz⟩ := arc z m
  have yc := par y yz
  have yf := cf yc
  have hy := fa (mem_image_of_mem _ yc)
  obtain ⟨d1,d2⟩ := deg _ hy
  obtain ⟨v,hv,ne,rv,vl⟩ : ∃ v ∈ U, v ∉ F.image f ∧ R (f y) v ∧
      ((F.image f ∩ L).card < e → v ∈ L) := by
    by_cases low : (F.image f ∩ L).card < e
    · obtain ⟨v,i,n⟩ := exists_mem_notMem_of_card_lt_card (low.trans_le d2)
      obtain ⟨j,d⟩ := mem_filter.mp i
      exact ⟨v,lu j,fun k => n (mem_inter.mpr ⟨k,j⟩),d,fun _ => j⟩
    have size := (hf.restrict (erase_subset y F)).size
    rw [card_erase_of_mem yf] at size
    have fp := card_pos.mpr (show F.Nonempty from ⟨y,yf⟩)
    obtain ⟨v,hv,n⟩ := exists_mem_notMem_of_card_lt_card
      (show ((F.erase y).image f).card < (wins R U (f y)).card by omega)
    refine ⟨v,(mem_filter.mp hv).1,?_,(mem_filter.mp hv).2,fun h => (low h).elim⟩
    intro j
    obtain ⟨w,hw,rfl⟩ := mem_image.mp j
    by_cases a : w=y
    · subst w;exact t.irrefl (sub hy) (mem_filter.mp hv).2
    exact n (mem_image_of_mem _ (mem_erase.mpr ⟨a,hw⟩))
  have one : CopyOn D R {z} (fun _ => v) := by
    constructor
    · simp
    · intro i j a b d
      simp only [mem_singleton] at a b
      subst i;subst j;exact (ori.irr z d).elim
  obtain ⟨l,cl,lf,lv⟩ := hf.glue one (by simpa using zf) (by simpa using ne) (by
    intro x hx w hw
    rw [mem_singleton] at hw
    subst w
    exact ⟨fun d => by rw [uniq x y d yz];exact rv,fun h => (no ⟨x,h⟩).elim⟩)
  have ext : (F ∪ {z}).image l = insert v (F.image f) := by
    rw [image_union,image_congr lf,image_congr lv,image_singleton,union_comm,singleton_union]
  have inc : F.image f ∩ L ⊆ insert v (F.image f) ∩ L :=
    inter_subset_inter (subset_insert _ _) Subset.rfl
  have good : ok (F ∪ {z}) := by
    refine ⟨cf.trans subset_union_left,l,cl,?_,?_,?_⟩
    · rw [ext];exact insert_subset hv fu
    · rwa [image_congr (fun z hz => lf z (cf hz))]
    rw [ext,card_union_of_disjoint (by simpa using zf),card_singleton]
    by_cases k : (F.image f ∩ L).card < e
    · have le := card_le_card (insert_subset (mem_inter.mpr ⟨mem_insert_self _ _,vl k⟩) inc)
      rw [card_insert_of_notMem (fun i => ne (mem_inter.mp i).1)] at le
      omega
    exact le_trans (by omega) (card_le_card inc)
  have h := maxF _ (mem_filter.mpr ⟨mem_powerset.mpr
    (union_subset fs (singleton_subset_iff.mpr zs)),good⟩)
  rw [card_union_of_disjoint (by simpa using zf),card_singleton] at h
  omega
end SumnerCut.Mixed
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable [DecidableRel R] (h : Bad T B D R H N)
include h

theorem directPay (a : D o u) (t : Tournament R U)
    {y : V} (yu : y ∈ U) (lu : A ⊆ U)
    (wide : 2*(side D B u).card ≤ (wins R U y).card)
    (back : 2*(group B u (ins D o u)).card ≤ (wins (flip R) U y).card)
    (cost : e ≤ (side D B u).card)
    (many : (side D B u).card+e ≤ (wins R A y).card) :
    ∃ f, CopyOn D R (B o u) f ∧ (B o u).image f ⊆ U ∧ f u=y ∧
        e ≤ ((B o u).image f ∩ A).card := by
  let F := side D B u
  let I := group B u (ins D o u)
  have one : CopyOn D R {u} (fun _ => y) := by
    constructor
    · simp
    · intro i j r l d
      simp only [mem_singleton] at r l
      subst i;subst j;exact (h.ori.irr u d).elim
  have ds : Disjoint ({u} : Finset W) F := disjoint_singleton_left.mpr (out h u)
  have di : Disjoint ({u} : Finset W) I := disjoint_singleton_left.mpr
    fun j => out h.rev u (monoG (erase_subset _ _) j)
  have fi : Disjoint F I := (apart h u).mono_right (monoG (erase_subset _ _))
  have sz := sizes h u
  have lt : F.card < N+1 := by unfold F;omega
  have ii : I.card ≤ (side (flip D) B u).card := card_le_card (monoG (erase_subset _ _))
  have dy : Disjoint (wins R U y) (({u} : Finset W).image (fun _ => y)) := by
    rw [image_singleton,disjoint_singleton_right];exact fun m => t.irrefl yu (mem_filter.mp m).2
  have sub : wins R A y ⊆ wins R U y := fun _ j => mem_filter.mpr
    ⟨lu (mem_filter.mp j).1,(mem_filter.mp j).2⟩
  obtain ⟨l,cl,ll,ly,fl,paid⟩ := addFree h (E:=kids D u) Subset.rfl one
    (by simpa using yu) ds t (Subset.refl (wins R U y)) dy lt wide sub cost many
  have ly' := ly u (mem_singleton_self _)
  let L := wins (flip R) U y
  have dis : Disjoint L (({u} ∪ F).image l) := by
    rw [image_union,image_singleton,disjoint_union_right,disjoint_singleton_right,ly']
    refine ⟨fun m => t.irrefl yu (mem_filter.mp m).2,Finset.disjoint_left.mpr ?_⟩
    intro z m j
    have r := (mem_filter.mp (fl j)).2
    have ne : y ≠ z := by rintro rfl;exact t.irrefl yu r
    exact (t.arc yu (mem_filter.mp m).1 ne).mp r (mem_filter.mp m).2
  have ul : L ⊆ wins (flip R) U (l u) := by rw [ly']
  change 2*I.card ≤ L.card at back
  obtain ⟨g,cg,gu,eq,_,_⟩ := addFree h.rev (E:=ins D o u) (erase_subset _ _) cl.reverse ll
    (disjoint_union_left.mpr ⟨di,fi⟩) t.reverse ul dis
    (show I.card < N+1 by omega) back (Subset.refl _) (Nat.zero_le _) (by change I.card+0 ≤ L.card;omega)
  have same : ({u} : Finset W) ∪ F ∪ I = B o u := by
    rw [branch_split h a,union_assoc,singleton_union]
  change CopyOn (flip D) (flip R) (({u} : Finset W) ∪ F ∪ I) g at cg
  change (({u} : Finset W) ∪ F ∪ I).image g ⊆ U at gu
  rw [same] at cg gu
  have fx : F.image l ⊆ (B o u).image g := by
    rw [←same,←image_congr (show ∀ z ∈ F, g z=l z from fun _ j => eq _ (mem_union_right _ j))]
    exact image_mono g (subset_union_right.trans subset_union_left)
  exact ⟨g,cg.reverse,gu,(eq _ (mem_union_left _ (mem_singleton_self _))).trans ly',
    paid.trans (card_le_card (inter_subset_inter fx (filter_subset _ _)))⟩

theorem goodPay (a : D o u) (small : (B o u).card < N+1)
    {x : V} (xh : x ∈ H)
    (cost : e ≤ (negativeLeaves (flip D) (B o u) u).card)
    (many : 2*((B o u).card-(negativeLeaves (flip D) (B o u) u).card) ≤
      (good R H x (B o u).card e).card) :
    ∃ f, CopyOn D R (B o u) f ∧ (B o u).image f ⊆ H.erase x ∧ R x (f u) ∧
      e ≤ ((B o u).image f ∩ wins (flip R) H x).card := by
  let J := negativeLeaves (flip D) (B o u) u
  let C := B o u \ J
  let G := good R H x (B o u).card e
  have gx : G ⊆ wins R H x := filter_subset _ _
  have wu : wins R H x ⊆ H.erase x := by
    intro y hy
    refine mem_erase.mpr ⟨?_,(mem_filter.mp hy).1⟩
    rintro rfl;exact h.tour.irrefl xh (mem_filter.mp hy).2
  have lu : wins (flip R) H x ⊆ H.erase x := by
    intro y hy
    refine mem_erase.mpr ⟨?_,(mem_filter.mp hy).1⟩
    rintro rfl;exact h.tour.irrefl xh (mem_filter.mp hy).2
  have tr : Trim (flip D) (B o u) J := by
    have sub : J ⊆ B o u := (filter_subset _ _).trans (filter_subset _ _)
    have c := h.cut (h.ori.edge a)
    refine ⟨sub,?_⟩
    intro z hz
    obtain ⟨zs,ne,no,uniq⟩ := mem_filter.mp (mem_filter.mp hz).1
    have near (y) (e : T.Adj z y) : y ∈ B o u := by
      by_contra out
      exact ne (c.cross zs out e).1
    refine ⟨fun ⟨x,d⟩ => no ⟨x,near _ (h.ori.reverse.edge d).symm,d⟩,
      fun x y dx dy => uniq x (near _ (h.ori.reverse.edge dx)) y (near _ (h.ori.reverse.edge dy)) dx dy,?_⟩
    intro y d
    exact mem_sdiff.mpr ⟨near _ (h.ori.reverse.edge d),fun m =>
      (mem_filter.mp (mem_filter.mp m).1).2.2.1 ⟨z,zs,d⟩⟩
  have cc : C.card = (B o u).card-J.card := card_sdiff_of_subset tr.1
  have fit := h.ih.twice (show C.card < N+1 by omega) (h.tour.restrict (gx.trans (filter_subset _ _)))
    (by rw [cc];exact many)
  have deg : ∀ z ∈ G, (B o u).card ≤ (wins R (H.erase x) z).card+1 ∧
      e ≤ (wins R (wins (flip R) H x) z).card := by
    intro z hz
    obtain ⟨zx,l,d⟩ := mem_filter.mp hz
    have p := (mem_erase.mp (wu zx)).1
    have eq : wins R H z = wins R (H.erase x) z := by
      ext b
      simp only [wins,mem_filter,mem_erase]
      exact ⟨fun ⟨i,j⟩ => ⟨⟨by rintro rfl;exact (h.tour.arc xh (mem_filter.mp zx).1 p.symm).mp (mem_filter.mp zx).2 j,i⟩,j⟩,fun ⟨⟨_,i⟩,j⟩ => ⟨i,j⟩⟩
    rw [←eq];omega
  obtain ⟨f,cf,fu,fa,pay⟩ := saveLeaves h.ori (h.tour.restrict (erase_subset x H)) (gx.trans wu)
    lu tr (fun _ i => (mem_filter.mp i).2) deg fit cost
  have uc : u ∈ C := mem_sdiff.mpr ⟨(h.cut (h.ori.edge a)).inside,
    fun j => (mem_filter.mp (mem_filter.mp j).1).2.1 rfl⟩
  exact ⟨f,cf,fu,(mem_filter.mp (gx (fa (mem_image_of_mem _ uc)))).2,pay⟩
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable [DecidableRel R] (h : Bad T B D R H N)
include h

theorem sourceScore (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (major : (B o u).card ≤ (B o v).card) (half : 2*(B o v).card ≤ N+1)
    {x : V} (xh : x ∈ H) (sc : N ≤ (wins R H x).card) :
    (wins R H x).card+2 < N+max ((B o u).card-(group B o (rest D o v u)).card)
      (group B o (rest D o v u)).card := by
  let s := (group B o (rest D o v u)).card
  have sz : N=(B o v).card+(B o u).card+s := one_drop h src av a ne
  have E := tailQ h (o:=o) (E:=rest D o v u) ((erase_subset _ _).trans (erase_subset _ _))
  have one : ∀ w ∈ ({u} : Finset W), T.Adj o w := by simpa using h.ori.edge a
  have sub : rest D o v u ⊆ kids D o := (erase_subset _ _).trans (erase_subset _ _)
  have more := fun w m => adj h w (sub m)
  have sep : Disjoint ({u} : Finset W) (rest D o v u) := by simp [rest]
  have link := group_unlinked h.tree h.cut one h.ori more sep
  rw [group_single] at link
  have ds := (split_rest h a ne).2
  have base := (h.cut (h.ori.edge a)).inside
  have l := h.ih.elementary (S:=B o u) (by omega) (singleton_subset_iff.mpr base)
  have q1 := l.append E (singleton_subset_iff.mpr base) (group_roots h.cut more) ds link
  have m := mem_erase.mpr ⟨ne,kid.mpr a⟩
  rw [singleton_union,←group_insert,rest,insert_erase m] at q1
  have b := (h.cut (h.ori.edge av)).inside
  have j := appendQ h av (h.ih.elementary (by omega) (singleton_subset_iff.mpr b)) q1
  have d := allOut h src j x xh
  have ec := congrArg card (split_rest h a ne).1
  rw [card_union_of_disjoint ds] at ec
  unfold s rest at *
  omega

end SumnerCut.Mixed
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
set_option maxHeartbeats 900000 in
theorem bothLarge [DecidableRel R] (h : Bad T B D R H N)
    (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (lo : 3 ≤ (B o u).card) (major : (B o u).card ≤ (B o v).card)
    (half : 2*(B o v).card ≤ N+1)
    (minor : 2*(group B o (rest D o v u)).card < (B o u).card) :
    (∃ y, D v y) ∧ (∃ y, D u y) ∧
    Quota (N+1) D R (B v o) {o} (reachQuota D (B v o) o) ∧
    (B o v).card ≤ reachQuota D (B v o) o ∧
    (low (flip R) H N).card + reachQuota D (B v o) o + 6 ≤ 2*(B v o).card := by
  let s := (group B o (rest D o v u)).card
  have sz : N=(B o v).card+(B o u).card+s := one_drop h src av a ne
  have l := opposite_card h.tree h.cut (h.ori.edge av)
  have r := opposite_card h.tree h.cut (h.ori.edge a)
  rw [h.order] at l r
  have half' : 2*(B o u).card ≤ N+1 := by omega
  change 2*s < (B o u).card at minor
  have score := fun x j b => sourceScore h src av a ne major half (x:=x) j b
  have mix : ∃ y, D u y := by
    by_contra! sink
    have comp := sinkQuotaBoth h src av a ne sink lo (by omega)
      (by change 2*s < _;omega) minor half' half (p:=0) (Or.inr ⟨major,rfl⟩)
    have m := mixedOfZero h av half comp
    have e := (neighbour h av half m comp (Nat.zero_le _) (Nat.zero_le _)).1
    omega
  have vm : ∃ y, D v y := by
    by_contra! sink
    have comm : rest D o u v = rest D o v u := by unfold rest;rw [erase_right_comm]
    have c := sinkQuotaBoth h src a av ne.symm sink (by omega) lo
      (by rw [comm];exact minor) (by rw [comm]; change 2*s < _;omega)
      half half' (p:=s+1) (Or.inl ⟨major,by rw [comm]⟩)
    apply mixedCap h a half' mix _ c (by omega)
    intro x hx
    by_cases b : N ≤ (wins R H x).card
    · have d := score x hx b
      change _+2 < N+max (_-s) s at d
      omega
    omega
  have comp := softQuota h src av a ne lo major minor
  change Quota _ _ _ _ _ (max (reachQuota D (B v o) o) s) at comp
  by_cases ok : s ≤ reachQuota D (B v o) o
  · rw [max_eq_left ok] at comp
    exact ⟨vm,mix,comp,sourceNeighbour h src av half vm comp⟩
  rw [max_eq_right (le_of_not_ge ok)] at comp
  exfalso
  apply mixedCap h av half vm _ comp (by omega)
  intro x hx
  by_cases b : N ≤ (wins R H x).card
  · have d := score x hx b
    change _+2 < N+max (_-s) s at d
    omega
  omega

variable [DecidableRel R] (h : Bad T B D R H N)
include h
set_option maxHeartbeats 2000000 in
theorem excludeConcentrated (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (lo : 3 ≤ (B o u).card) (major : (B o u).card ≤ (B o v).card)
    (half : 2*(B o v).card ≤ N+1)
    (minor : 2*(group B o (rest D o v u)).card < (B o u).card)
    : False := by
  obtain ⟨_,mix,_,qlo,qhi⟩ := bothLarge h src av a ne lo major half minor
  let s := (group B o (rest D o v u)).card
  let b := (B o u).card
  let M := (B o v).card
  let Q := reachQuota D (B v o) o
  let J := (negativeLeaves (flip D) (B o u) u).card
  let F := (side D B u).card
  let I := (group B u (ins D o u)).card
  have n : N=M+b+s := one_drop h src av a ne
  have dim : b=F+I+1 := dims h a
  change 3 ≤ b at lo
  change b ≤ M at major
  change 2*M ≤ _ at half
  change 2*s < b at minor
  change M ≤ Q at qlo
  have co : (B v o).card=b+s+1 := by
    have l := opposite_card h.tree h.cut (h.ori.edge av)
    rw [h.order] at l
    change M + _ = _ at l
    omega
  have sx : B o u ⊆ B v o := by
    rw [source_split h src av,(split_rest h a ne).1];exact subset_union_left.trans (subset_insert _ _)
  have j : Q+1 ≤ J+s ∧ Q+1 ≤ F+s :=
    abundant h src a (h.cut (h.ori.edge av).symm).inside sx (s:=s) co mix (by change 0 < Q;omega)
  obtain ⟨z,zh,dz⟩ := largeScore h
  obtain ⟨x,xh,mx⟩ := exists_max_image H (fun l => (wins R H l).card) ⟨z,zh⟩
  have sc := dz.trans (mx z zh)
  let r := (wins R H x).card-N
  have dx : (wins R H x).card = N+r := by unfold r;omega
  have upper : (wins R H x).card+2 < N+max (b-s) s := sourceScore h src av a ne major half xh sc
  let p := M-s-2
  let t := p-r
  have pp : p+s+2=M := by unfold p;omega
  have tt : t+r=p := by unfold t;omega
  have sh := h.host
  have du : ∀ y ∈ H, (wins R H y).card ≤ N+r := fun y i => (mx y i).trans dx.le
  have direct : ∀ y ∈ wins R H x, 2*(b:ℤ) ≤ ((wins R H y).card:ℤ) →
      ((wins R (wins (flip R) H x) y).card:ℤ) < (b:ℤ)+t := by
    intro y hy wide
    by_contra! enough
    obtain ⟨yh,xy⟩ := mem_filter.mp hy
    have deg := h.tour.degrees yh
    have d := du y yh
    have ne' : y ≠ x := by rintro rfl;exact h.tour.irrefl xh xy
    have sub : wins (flip R) H x ⊆ H.erase x := by
      intro z hz
      refine mem_erase.mpr ⟨?_,(mem_filter.mp hz).1⟩
      rintro rfl;exact h.tour.irrefl xh (mem_filter.mp hz).2
    have inc (D : V → V → Prop) [DecidableRel D] :
        (wins D H y).card ≤ (wins D (H.erase x) y).card+1 := by
      have l : (wins D H y).erase x ⊆ wins D (H.erase x) y := by
        intro z hz
        obtain ⟨n,j⟩ := mem_erase.mp hz
        obtain ⟨i,r⟩ := mem_filter.mp j
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨n,i⟩,r⟩
      have k := card_le_card l
      rw [card_erase_eq_ite] at k
      split at k <;> omega
    have f := inc R
    have g := inc (flip R)
    obtain ⟨l,cl,lu,ly,pay⟩ := directPay h a (h.tour.restrict (erase_subset x H))
      (mem_erase.mpr ⟨ne',yh⟩) sub (by change 2*F ≤ _;omega) (by change 2*I ≤ _;omega)
      (e:=t) (by change t ≤ F;omega) (by change F+t ≤ _;omega)
    exact escape h src a av ne minor major half xh cl lu (by rw [ly];exact xy)
      (by change N+M ≤ _+s+_+2;omega) sc
  let G := good R H x b t
  have num : (G.card:ℤ) ≤ 2*((b:ℤ)-((M:ℤ)-s))-3 := by
    by_contra! many
    obtain ⟨l,cl,lu,ly,pay⟩ := goodPay h a (by change b < _;omega) xh (e:=t)
      (by change t ≤ J;omega) (by change 2*(b-J) ≤ G.card;omega)
    exact escape h src a av ne minor major half xh cl lu ly (by change N+M ≤ _+s+_+2;omega) sc
  have eq : high R H N = low (flip R) H N := by
    ext y
    change y ∈ H.filter (fun y => (N:ℤ) ≤ ((wins R H y).card:ℤ)) ↔
      y ∈ H.filter (fun y => N ≤ (wins R H y).card)
    simp
  change (low (flip R) H N).card+Q+6 ≤ 2*(B v o).card at qhi
  rw [←eq] at qhi
  have count := h.tour.counts xh (N:=N) (u:=r) (b:=b) (by omega) (by omega) (by omega)
    (by intro y i;have := du y i;omega) (le_refl _) (le_refl _) (by omega) direct num
  have tc : (t:ℤ)=(p:ℤ)-r := by omega
  rw [tc] at count
  exact SumnerEnd.last N b ((N:ℤ)-2*b) ((M:ℤ)-s) p r (high R H N).card _
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) count.1 (by simpa only [mul_sub] using count.2)
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}

variable [DecidableRel R] (h : Bad T B D R H N)
include h

theorem another (src : ∀ z, ¬D z o) (cent : Centroid T B o) (av : D o v)
    {x : V} (xh : x ∈ H) (sc : (wins R H x).card=N+p) :
    ∃ u ∈ (kids D o).erase v, p < reachQuota D (B o u) u := by
  by_contra! many
  let E := (kids D o).erase v
  have q : Quota (N+1) D R (group B o E) E p := by
    let _ : Nonempty V := ⟨x⟩
    apply group_quota h.tree h.cut (fun z m => adj h z (mem_erase.mp m).2) h.ori
    intro z j U A t sub big marks
    have e := adj h z (mem_erase.mp j).2
    have half := cent e
    rw [h.order] at half
    have l := many z j
    exact marked_root_quota h.tree h.ori h.ih (h.cut e).inside half U A t sub big (by omega)
  have size := sizes h o
  rw [sinkSide (D:=flip D) (fun z => src z),card_empty,(sizeBranch h av)] at size
  have half := cent (h.ori.edge av)
  rw [h.order] at half
  have qv := h.ih.elementary (S:=B o v) (by have := h.positive;omega)
    (singleton_subset_iff.mpr (h.cut (h.ori.edge av)).inside)
  have d := allOut h src (appendQ h av qv q) x xh
  omega

theorem sourceResidual (src : ∀ z, ¬D z o) (cent : Centroid T B o) :
    ∃ v u, D o v ∧ D o u ∧ u ≠ v ∧
      (∀ y ∈ kids D o, (B o y).card ≤ (B o v).card) ∧
      (∀ y ∈ (kids D o).erase v, (B o y).card ≤ (B o u).card) ∧
      3 ≤ (B o u).card ∧
      (B o u).card ≤ 2*(group B o (rest D o v u)).card ∧
      (∀ x ∈ H, (wins R H x).card+3 ≤ N+(B o u).card) := by
  have size := sizes h o
  rw [sinkSide (D:=flip D) (fun z => src z),card_empty] at size
  obtain ⟨v,av,mv⟩ := largest (D:=D) (B:=B) (o:=o) (by have := h.positive;omega)
  obtain ⟨x,xh,dx⟩ := largeScore h
  obtain ⟨w,wm,_⟩ := another h src cent av xh (p:=(wins R H x).card-N) (by omega)
  obtain ⟨u,um,mu⟩ := exists_max_image ((kids D o).erase v) (fun w => (B o w).card) ⟨w,wm⟩
  obtain ⟨ne,j⟩ := mem_erase.mp um
  have a := kid.mp j
  have cap (y) (yh : y ∈ H) (d : N ≤ (wins R H y).card) :
      (wins R H y).card+3 ≤ N+(B o u).card := by
    obtain ⟨z,zm,p⟩ := another h src cent av yh (p:=(wins R H y).card-N) (by omega)
    have mx := mu z zm
    have b := quota_bound h.tree h.ori h.cut (h.cut (adj h z (mem_erase.mp zm).2)).inside
    omega
  have lo : 3 ≤ (B o u).card := by have := cap x xh dx;omega
  refine ⟨v,u,av,a,ne,mv,mu,lo,?_,?_⟩
  · by_contra! minor
    have half := cent (h.ori.edge av)
    rw [h.order] at half
    exact excludeConcentrated h src av a ne lo (mv u j) half minor
  intro y yh
  by_cases d : N ≤ (wins R H y).card
  · exact cap y yh d
  omega

omit h [DecidableRel R] [Fintype W] [DecidableEq W] [DecidableEq V] in
theorem spread_suffices
    (spread : ∀ {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
      (T : SimpleGraph W) (B : W → W → Finset W) (D R) (N : ℕ),
      Bad T B D R (univ : Finset V) N → ∀ o, Centroid T B o → (∀ x, ¬D x o) →
      ∀ v u, D o v → D o u → u ≠ v →
      (∀ y ∈ kids D o, (B o y).card ≤ (B o v).card) →
      (∀ y ∈ (kids D o).erase v, (B o y).card ≤ (B o u).card) →
      3 ≤ (B o u).card → 3*(B o u).card ≤ 2*(N-(B o v).card) → False) :
    SumnerUniversalTournamentConjecture.Target := by
  classical
  apply source_suffices
  intro W V _ _ _ _ T B D R N h o cent src
  obtain ⟨v,u,av,a,ne,mv,mu,lo,bound,_⟩ := sourceResidual h src cent
  have n := one_drop h src av a ne
  exact spread T B D R N h o cent src v u av a ne mv mu lo (by omega)
end SumnerCut.Mixed
end

section
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable (h : Bad T B D R H N)
include h
variable [DecidableRel R]

theorem paidFinish (src : ∀ z, ¬D z o) (a : D o u)
    (qi : Quota (N+1) D R (group B o ((kids D o).erase u)) ((kids D o).erase u) p)
    {x : V} (xh : x ∈ H) (cf : CopyOn D R (B o u) f)
    (fu : (B o u).image f ⊆ H.erase x) (root : R x (f u))
    (pay : N+p ≤ (wins R H x).card+((B o u).image f ∩ wins (flip R) H x).card) :
    False := by
  have one : CopyOn D R {o} (fun _ => x) := by
    constructor
    · simp
    · intro i j r l d
      simp only [mem_singleton] at r l
      subst i;subst j;exact (h.ori.irr o d).elim
  have c := h.cut (h.ori.edge a)
  obtain ⟨g,cg,gx,gf⟩ := one.glue cf (by simpa using c.outside)
    (by rw [image_singleton,disjoint_singleton_left];exact fun m => (mem_erase.mp (fu m)).1 rfl) (by
      intro i hi j hj
      rw [mem_singleton] at hi
      subst i
      exact ⟨fun d => by rw [(c.cross hj c.outside (h.ori.edge d).symm).1];exact root,
        fun d => (src _ d).elim⟩)
  let Z := ({o} : Finset W) ∪ B o u
  let E := (kids D o).erase u
  have oz : o ∈ Z := mem_union_left _ (mem_singleton_self _)
  have gu : Z.image g ⊆ H := by
    unfold Z;rw [image_union,image_congr gx,image_congr gf,image_singleton]
    exact union_subset (singleton_subset_iff.mpr xh) (fu.trans (erase_subset _ _))
  have ds : Disjoint Z (group B o E) := disjoint_union_left.mpr
    ⟨disjoint_singleton_left.mpr fun m => out h o (monoG (erase_subset _ _) m),(splitBranch h a).2⟩
  have all : Z ∪ group B o E = univ := by
    unfold Z E;rw [union_assoc,←(splitBranch h a).1,singleton_union]
    have t := whole h o
    rw [sinkSide (D:=flip D) (fun z => src z),union_empty] at t
    exact t
  have ord := congrArg card all
  rw [card_union_of_disjoint ds,card_univ,h.order] at ord
  have zc : Z.card = (B o u).card+1 := by unfold Z;rw [singleton_union,card_insert_of_notMem c.outside]
  have bound : (group B o E).card+p ≤ (wins R H (g o) \ Z.image g).card := by
    rw [gx o (mem_singleton_self _)]
    let L := (B o u).image f
    have dis : Disjoint (wins R H x) (wins (flip R) H x) := by
      apply Finset.disjoint_left.mpr
      intro y hy j
      have ne : x ≠ y := by rintro rfl;exact h.tour.irrefl xh (mem_filter.mp hy).2
      exact (h.tour.arc xh (mem_filter.mp hy).1 ne).mp (mem_filter.mp hy).2 (mem_filter.mp j).2
    have co := card_le_card (show (L ∩ wins R H x) ∪ (L ∩ wins (flip R) H x) ⊆ L from
      union_subset inter_subset_left inter_subset_left)
    rw [card_union_of_disjoint (dis.mono inter_subset_right inter_subset_right)] at co
    have id : L.card = (B o u).card := cf.size
    change _ ≤ _+(L ∩ wins (flip R) H x).card at pay
    have w := card_sdiff_add_card_inter (wins R H x) L
    rw [inter_comm] at w
    unfold Z;rw [image_union,image_congr gx,image_congr gf,image_singleton,singleton_union]
    have tr : wins R H x \ L ⊆ wins R H x \ insert x L := by
      intro y m
      obtain ⟨i,j⟩ := mem_sdiff.mp m
      exact mem_sdiff.mpr ⟨i,fun e => (mem_insert.mp e).elim
        (fun eq => h.tour.irrefl xh (eq ▸ (mem_filter.mp i).2)) j⟩
    exact le_trans (by omega) (card_le_card tr)
  obtain ⟨l,cl,lu,_⟩ := plantGroup (E:=E) h (erase_subset _ _) oz cg gu ds h.tour qi
    (by have := h.host;omega) bound
  rw [all] at cl lu
  exact h.miss ⟨l,cl,lu⟩
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}

variable [DecidableRel R] (h : Bad T B D R H N)
include h
omit [DecidableEq W] in
theorem goodPred {x : V} (xh : x ∈ H) (top : (wins R H x).card = N+p)
    (mx : ∀ y ∈ H, (wins R H y).card ≤ N+p) (e : ℕ) :
    ∃ G ⊆ wins R H x, N ≤ G.card+3*p+2*e+1 ∧
      ∀ y ∈ G, e ≤ (wins (flip R) (wins (flip R) H x) y).card := by
  let L := wins (flip R) H x
  let A := wins R H x
  let G := A.filter fun y => e ≤ (wins (flip R) L y).card
  let Z := A \ G
  have sub : G ⊆ A := filter_subset _ _
  have za : Z ⊆ A := sdiff_subset
  have ah : A ⊆ H := filter_subset _ _
  have lh : L ⊆ H := filter_subset _ _
  have dis : Disjoint A L := by
    apply Finset.disjoint_left.mpr
    intro y i j
    have ne : x ≠ y := by rintro rfl;exact h.tour.irrefl xh (mem_filter.mp i).2
    exact (h.tour.arc xh (ah i) ne).mp (mem_filter.mp i).2 (mem_filter.mp j).2
  have sz : A.card+L.card+1=2*N := (h.tour.degrees xh).trans h.host
  change A.card=N+p at top
  have bound (y) (i : y ∈ Z) : ((wins R Z y).card : ℤ) ≤ 2*(p:ℤ)+e := by
    have yj := za i
    have yh := ah yj
    have bad : (wins (flip R) L y).card < e :=
      lt_of_not_ge fun m => (mem_sdiff.mp i).2 (mem_filter.mpr ⟨yj,m⟩)
    have cover : L ⊆ wins R L y ∪ wins (flip R) L y := by
      intro z hz
      have ne : y ≠ z := by rintro rfl;exact disjoint_left.mp dis yj hz
      by_cases b : R y z
      · exact mem_union_left _ (mem_filter.mpr ⟨hz,b⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hz, (h.tour.arc (lh hz) yh ne.symm).mpr b⟩)
    have l := (card_le_card cover).trans (card_union_le _ _)
    have d := win_disjoint_add (R:=R) (za.trans ah) lh (dis.mono_left za) y
    have m := mx y yh
    omega
  have ar : arcs R Z Z ≤ ∑ _ ∈ Z, (2*(p:ℤ)+e) := sum_le_sum bound
  rw [sum_const,nsmul_eq_mul] at ar
  have int := (h.tour.restrict (za.trans ah)).internal
  have sm : Z.card ≤ 4*p+2*e+1 := by
    by_contra! n
    have a : 0 < (Z.card:ℤ) := by omega
    have b : 0 < (Z.card:ℤ)-1-2*(2*(p:ℤ)+e) := by omega
    nlinarith only [mul_pos a b,ar,int]
  have c : Z.card = A.card-G.card := card_sdiff_of_subset sub
  exact ⟨G,sub,by omega,fun _ i => (mem_filter.mp i).2⟩

theorem negPay (a : D o u) (small : (B o u).card < N+1)
    {x : V} (xh : x ∈ H) (top : (wins R H x).card = N+p)
    (mx : ∀ y ∈ H, (wins R H y).card ≤ N+p)
    (wide : (B o u).card+p+1 ≤ N)
    (cost : e ≤ (negativeLeaves D (B o u) u).card)
    (many : 2*((B o u).card-(negativeLeaves D (B o u) u).card)+3*p+2*e+1 ≤ N) :
    ∃ f, CopyOn D R (B o u) f ∧ (B o u).image f ⊆ H.erase x ∧ R x (f u) ∧
      e ≤ ((B o u).image f ∩ wins (flip R) H x).card := by
  let J := negativeLeaves D (B o u) u
  let C := B o u \ J
  obtain ⟨G,gx,gc,good⟩ := goodPred h xh top mx e
  have wu : wins R H x ⊆ H.erase x := by
    intro y hy
    refine mem_erase.mpr ⟨?_,(mem_filter.mp hy).1⟩
    rintro rfl;exact h.tour.irrefl xh (mem_filter.mp hy).2
  have lu : wins (flip R) H x ⊆ H.erase x := by
    intro y hy
    refine mem_erase.mpr ⟨?_,(mem_filter.mp hy).1⟩
    rintro rfl;exact h.tour.irrefl xh (mem_filter.mp hy).2
  have tr : Trim D (B o u) J := by
    have sub : J ⊆ B o u := (filter_subset _ _).trans (filter_subset _ _)
    have c := h.cut (h.ori.edge a)
    refine ⟨sub,?_⟩
    intro z hz
    obtain ⟨zs,ne,no,uniq⟩ := mem_filter.mp (mem_filter.mp hz).1
    have near (y) (e : T.Adj z y) : y ∈ B o u := by
      by_contra out
      exact ne (c.cross zs out e).1
    refine ⟨fun ⟨x,d⟩ => no ⟨x,near _ (h.ori.edge d).symm,d⟩,
      fun x y dx dy => uniq x (near _ (h.ori.edge dx)) y (near _ (h.ori.edge dy)) dx dy,?_⟩
    intro y d
    exact mem_sdiff.mpr ⟨near _ (h.ori.edge d),fun m =>
      (mem_filter.mp (mem_filter.mp m).1).2.2.1 ⟨z,zs,d⟩⟩
  have cc : C.card = (B o u).card-J.card := card_sdiff_of_subset tr.1
  have fit := h.ih.twice (show C.card < N+1 by omega) (h.tour.restrict (gx.trans (filter_subset _ _)))
    (by rw [cc];unfold J;omega)
  have deg : ∀ z ∈ G, (B o u).card ≤ (wins (flip R) (H.erase x) z).card+1 ∧
      e ≤ (wins (flip R) (wins (flip R) H x) z).card := by
    intro z hz
    have zh := (mem_filter.mp (gx hz)).1
    have k := h.tour.degrees zh
    have m := mx z zh
    have cut : (wins (flip R) H z).erase x ⊆ wins (flip R) (H.erase x) z := by
      intro y i
      obtain ⟨n,j⟩ := mem_erase.mp i
      obtain ⟨l,d⟩ := mem_filter.mp j
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨n,l⟩,d⟩
    have size := card_le_card cut
    rw [card_erase_eq_ite] at size
    rw [h.host] at k
    exact ⟨by split at size <;> omega,good z hz⟩
  obtain ⟨f,cf,fu,fa,pay⟩ := saveLeaves h.ori.reverse (h.tour.restrict (erase_subset x H)).reverse (gx.trans wu)
    lu tr (fun _ i => (mem_filter.mp i).2) deg (by obtain ⟨g,c,l⟩ := fit;exact ⟨g,c.reverse,l⟩) cost
  have uc : u ∈ C := mem_sdiff.mpr ⟨(h.cut (h.ori.edge a)).inside,
    fun j => (mem_filter.mp (mem_filter.mp j).1).2.1 rfl⟩
  exact ⟨f,cf.reverse,fu,(mem_filter.mp (gx (fa (mem_image_of_mem _ uc)))).2,pay⟩
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable (h : Bad T B D R H N)
include h

theorem sinkMass (a : D o u) (sink : ∀ z, ¬D u z) :
    reachQuota D (B o u) u = 0 ∨
    reachQuota D (B o u) u+1 ≤ (negativeLeaves D (B o u) u).card := by
  have i := (h.cut (h.ori.edge a)).inside
  have c := card_le_card (show outLeaves D (reach D (B o u) u) ⊆ ({u} : Finset W) from
    outLeaves_subset.trans (sink_single (fun z _ => sink z)))
  rw [card_singleton] at c
  by_cases m : u ∈ outLeaves (flip D) (reach (flip D) (B o u) u)
  · have z := (outLeaves_reach (reach_root i)).mp m
    have l := card_le_card (show outLeaves (flip D) (reach (flip D) (B o u) u) ⊆ ({u} : Finset W) from
      outLeaves_subset.trans (sink_single (fun y j d => z ⟨y,j,d⟩)))
    rw [card_singleton] at l
    unfold reachQuota
    omega
  have l := chargeExact h.tree h.ori h.cut i m
  unfold reachQuota
  omega

variable [DecidableRel R]
theorem quotaFloor (src : ∀ z, ¬D z o) (a : D o u)
    (half : 2*(B o u).card ≤ N+1) {x : V}
    (xh : x ∈ H) (top : (wins R H x).card=N+p)
    (qi : Quota (N+1) D R (group B o ((kids D o).erase u)) ((kids D o).erase u) q) :
    p < q := by
  have size := sizes h o
  rw [sinkSide (D:=flip D) (fun z => src z),card_empty,(sizeBranch h a)] at size
  have qu := h.ih.elementary (S:=B o u) (by have := h.positive;omega)
    (singleton_subset_iff.mpr (h.cut (h.ori.edge a)).inside)
  have d := allOut h src (appendQ h a qu qi) x xh
  omega

theorem sinkLimit (src : ∀ z, ¬D z o) (a : D o u) (sink : ∀ z, ¬D u z)
    (half : 2*(B o u).card ≤ N+1) {x : V}
    (xh : x ∈ H) (top : (wins R H x).card=N+p)
    (mx : ∀ y ∈ H, (wins R H y).card ≤ N+p)
    (qi : Quota (N+1) D R (group B o ((kids D o).erase u)) ((kids D o).erase u) q)
    (pos : 0 < reachQuota D (B o u) u) :
    q > reachQuota D (B o u) u+p+1 ∨
    N+2*reachQuota D (B o u) u+1 < 2*(B o u).card+p+2*q := by
  have l := quotaFloor h src a half xh top qi
  have j := sinkMass h a sink
  have b := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge a)).inside).trans (Nat.sub_le _ _)
  have c := card_le_card (show negativeLeaves D (B o u) u ⊆ B o u from
    (filter_subset _ _).trans (filter_subset _ _))
  by_contra! neg
  obtain ⟨f,cf,fu,root,pay⟩ := negPay h a (by omega) xh top mx (by omega)
    (e:=q-p) (by omega) (by omega)
  exact paidFinish h src a qi xh cf fu root (by omega)
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable [DecidableRel R] (h : Bad T B D R H N)
include h
theorem sinkCheap (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (sink : ∀ z, ¬D u z)
    (lo : 3 ≤ (B o u).card) (half : 2*(B o u).card ≤ N+1)
    (mid : (group B o (rest D o v u)).card < (B o u).card)
    (qi : Quota (N+1) D R (group B o ((kids D o).erase v)) ((kids D o).erase v) q)
    (cheap : q+(B o u).card ≤ (B o v).card+3) :
    Quota (N+1) D R (B v o) {o} 0 := by
  intro U A t sub big many
  let s := (group B o (rest D o v u)).card
  have n : N=(B o v).card+(B o u).card+s := one_drop h src av a ne
  have c := opposite_card h.tree h.cut (h.ori.edge av)
  rw [h.order] at c
  have sc : (B v o).card = (B o u).card+s+1 := by omega
  have sx : B o u ⊆ B v o := by
    rw [source_split h src av,(split_rest h a ne).1];exact subset_union_left.trans (subset_insert _ _)
  have os := (h.cut (h.ori.edge av).symm).inside
  obtain ⟨e,qe,_,cap,_,_⟩ := innerLeaves h a sx os half
  have d := dims h a
  rw [sinkSide sink,card_empty] at d
  by_cases high : ∃ x ∈ A, (B v o).card+q ≤ (wins R U x).card+1
  · obtain ⟨x,j,l⟩ := high
    exact sourceQ h src av t big qi (sub j) j l
  push Not at high
  have pos := card_pos.mpr (show (B o v).Nonempty from ⟨_,(h.cut (h.ori.edge av)).inside⟩)
  apply sinkRest h a sink os sx sc (by omega) t big qe sub Subset.rfl (by change s < _ at mid;omega)
  intro x j
  have := high x j
  have g := t.degrees (sub j)
  omega

set_option maxHeartbeats 1000000 in
theorem twoSinks (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (sink : ∀ z, ¬D u z) (sv : ∀ z, ¬D v z)
    (lo : 3 ≤ (B o u).card) (major : (B o u).card ≤ (B o v).card)
    (half : 2*(B o v).card ≤ N+1)
    (upper : (B o u).card ≤ 2*(group B o (rest D o v u)).card)
    (mid : (group B o (rest D o v u)).card < (B o u).card) : False := by
  let s := (group B o (rest D o v u)).card
  let M := (B o v).card
  let K := (B o u).card
  let X := reachQuota D (B o v) v
  let Y := reachQuota D (B o u) u
  have n : N=M+K+s := one_drop h src av a ne
  have half' : 2*(B o u).card ≤ N+1 := by omega
  obtain ⟨q,qi,le,lt⟩ := listOrder h a ne half' mid.le
  have eqr : rest D o u v = rest D o v u := by unfold rest;rw [erase_right_comm]
  obtain ⟨b,bi,be,bt⟩ := listOrder h av ne.symm half (by rw [eqr];omega)
  rw [eqr] at bt
  have high : (B o v).card+3 < q+(B o u).card := by
    by_contra! c
    obtain ⟨z,zz⟩ := mixedOfZero h av half (sinkCheap h src av a ne sink lo half' mid qi c)
    exact sv z zz
  obtain ⟨z,zh,dz⟩ := largeScore h
  obtain ⟨x,xh,mx⟩ := exists_max_image H (fun l => (wins R H l).card) ⟨z,zh⟩
  have sc := dz.trans (mx z zh)
  let r := (wins R H x).card-N
  have dx : (wins R H x).card=N+r := by unfold r;omega
  have du : ∀ y ∈ H, (wins R H y).card ≤ N+r := fun y i => (mx y i).trans dx.le
  have lq := quotaFloor h src av half xh dx qi
  have lb := quotaFloor h src a half' xh dx bi
  have lx := sinkLimit h src av sv half xh dx du qi (by omega)
  have ly := sinkLimit h src a sink half' xh dx du bi (by omega)
  have cy := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge a)).inside).trans (Nat.sub_le _ _)
  change q ≤ Y at le
  change q ≤ max (Y-s) (s-2) at lt
  change b ≤ X at be
  change b ≤ max (X-s) (s-2) at bt
  change Y ≤ K-2 at cy
  change 2*M ≤ _ at half
  change 3 ≤ K at lo
  change K ≤ M at major
  change K ≤ 2*s at upper
  change M+3 < q+K at high
  change q > X+r+1 ∨ N+2*X+1 < 2*M+r+2*q at lx
  change b > Y+r+1 ∨ N+2*Y+1 < 2*K+r+2*b at ly
  have c : q ≤ s-2 := by omega
  have d : X < q ∨ N+1 < 2*M+r := by omega
  omega
end SumnerCut.Mixed

open Finset
namespace SumnerCut
variable {V : Type*} {R : V → V → Prop} [DecidableRel R] {U : Finset V}
theorem Tournament.crossMin (tour : Tournament R U) {x : V} (hx : x ∈ U)
    {N u : ℤ} (size : (U.card : ℤ) = 2*N)
    (top : ((wins R U x).card : ℤ) = N+u)
    (mx : ∀ y ∈ U, ((wins R U y).card : ℤ) ≤ N+u) :
    (N-1-u)*(N-u) ≤ 2 * arcs R (wins R U x) (wins (flip R) U x) := by
  let A := wins R U x
  let B := wins (flip R) U x
  have sub : B ⊆ U := filter_subset _ _
  have r : (B.card : ℤ) = N-1-u := by
    have := tour.degrees hx
    dsimp [B]
    omega
  have hd := (tour.split_wins hx).2
  have each : ∀ y ∈ B, N-1-u ≤
      ((wins (flip R) A y).card : ℤ) + ((wins (flip R) B y).card : ℤ) := by
    intro y hy
    have := tour.degrees (sub hy)
    have hm := mx y (sub hy)
    dsimp [A,B]
    rw [←hd y hy]
    omega
  have tot := sum_le_sum each
  rw [sum_const,nsmul_eq_mul,sum_add_distrib] at tot
  change (B.card : ℤ)*(N-1-u) ≤ arcs (flip R) B A + arcs (flip R) B B at tot
  have inn := (tour.restrict sub).internal
  rw [arcs_flip,arcs_flip,r] at tot
  rw [r] at inn
  change _ ≤ 2*arcs R A B
  linarith only [tot,inn]

theorem Tournament.countByFan (tour : Tournament R U) {x : V} (hx : x ∈ U)
    {z b t f g : ℤ} (top : ((wins R U x).card : ℤ) = z)
    (small : f ≤ b) (pos : 0 ≤ f)
    (direct : ∀ y ∈ wins R U x, 2*f ≤ ((wins R U y).card : ℤ) →
      ((wins R (wins (flip R) U x) y).card : ℤ) < f+t)
    (num : ((good R U x b t).card : ℤ) ≤ g) :
    2 * arcs R (wins R U x) (wins (flip R) U x) ≤ 2*z*t + 2*g*f + (b-t)^2 := by
  classical
  let A := wins R U x
  let B := wins (flip R) U x
  let G := good R U x b t
  have sub : G ⊆ A := filter_subset _ _
  let allow := fun y => t + if y ∈ G then f else 0
  have cap : ∀ y ∈ A, allow y < ((wins R B y).card : ℤ) →
      ((wins R U y).card : ℤ) ≤ allow y + (b-t)-1 := by
    intro y hy e
    by_cases h : y ∈ G
    · simp only [allow,if_pos h] at *
      have d := direct y hy
      dsimp [B] at e
      omega
    · simp only [allow,if_neg h] at *
      have weak : ¬(b-1 ≤ ((wins R U y).card : ℤ) ∧ t ≤ ((wins R B y).card : ℤ)) :=
        fun n => h (mem_filter.mpr ⟨hy,n⟩)
      omega
  have result := tour.allowance (filter_subset _ _) (filter_subset _ _)
    (tour.split_wins hx).1 allow (b-t) cap
  have eq : (∑ y ∈ A, allow y) = z*t+(G.card : ℤ)*f := by
    dsimp [allow]
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_on_subset sub]
    dsimp [A]
    rw [top]
  change 2 * arcs R A B ≤ 2*(∑ y ∈ A, allow y)+(b-t)^2 at result
  rw [eq] at result
  change 2 * arcs R A B ≤ _
  have mul := mul_le_mul_of_nonneg_right num pos
  dsimp [G] at result
  linarith only [result,mul]

theorem fanGap (S b p u j f : ℤ)
    (bound : 2*p+2 ≤ b-1) (wide : b ≤ S+1)
    (nn : 0 ≤ u) (small : u < p) (nj : j ≤ b) (nf : 0 ≤ f)
    (charge : 2*(f-j)+2*p+(b-1)+2 ≤ 2*b)
    (lo : (b+S-1-u)*(b+S-u) ≤ 2*(b+S+u)*(p-u)+4*(b-j)*f+(b-(p-u))^2) : False := by
  have am := sq_nonneg (b-j-f)
  have c1 := mul_nonneg (show 0 ≤ b-2*p-1-2*(f-j) by omega)
    (show 0 ≤ 5*b-2*p-1+2*(f-j) by omega)
  have c2 := mul_nonneg (show 0 ≤ S+1-b by omega) (show 0 ≤ 3*b+S-2-2*p by omega)
  have c3 := mul_nonneg (show 0 ≤ p-u-1 by omega) (show 0 ≤ 2*(b-1)-2*p-2*u+1 by omega)
  have c4 := mul_nonneg (show 0 ≤ b-1-2*p-2 by omega) (show 0 ≤ b-1 by omega)
  have c5 := sq_nonneg (b-1-4)
  linarith only [am,c1,c2,c3,c4,c5,nn,show u+1 ≤ p by omega,bound,lo]
end SumnerCut

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable (h : Bad T B D R H N)
include h
theorem chargeSide (us : u ∈ S) (sub : E ⊆ kids D u)
    (incl : ∀ z ∈ S, D u z → z ∈ E) :
    reachQuota D S u ≤ (negativeLeaves D S u).card+(group B u E).card := by
  have az := fun z m => adj h z (sub m)
  have near : reach D S u ⊆ insert u (group B u E) := by
    intro z j
    apply reach_induction (P:=fun z => z ∈ insert u (group B u E)) (mem_insert_self _ _) _ j
    intro x y _ reach edge ih
    rcases mem_insert.mp ih with eq|m
    · subst x
      exact mem_insert_of_mem (group_roots h.cut az (incl y (reach_subset reach) edge))
    by_cases yes : y ∈ group B u E
    · exact mem_insert_of_mem yes
    exact mem_insert.mpr (Or.inl (group_cross h.cut az m yes (h.ori.edge edge)).2)
  have c := (card_le_card ((outLeaves_subset (D:=D)).trans near)).trans (card_insert_le _ _)
  have i := count_inward h.tree h.ori h.cut us (Subset.refl S) (Or.inr rfl)
    (fun _ _ _ _ hb _ => hb) (empty_subset _) (t:=u) (by simp)
  rw [if_pos rfl,card_empty] at i
  unfold reachQuota
  omega

theorem splitCharge (a : D o u) :
    reachQuota D (B o u) u ≤ (negativeLeaves D (B o u) u).card+(side D B u).card ∧
    reachQuota D (B o u) u ≤ (negativeLeaves (flip D) (B o u) u).card+
      (group B u (ins D o u)).card := by
  have c := h.cut (h.ori.edge a)
  refine ⟨chargeSide h c.inside Subset.rfl (fun _ _ d => kid.mpr d),?_⟩
  rw [←reachQuota_reverse]
  exact chargeSide h.rev c.inside (erase_subset _ _)
    (fun z i d => mem_erase.mpr ⟨by rintro rfl;exact c.outside i,kid.mpr d⟩)
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable [DecidableRel R] (h : Bad T B D R H N)
include h
set_option maxHeartbeats 1100000 in
theorem outwardLimit (src : ∀ z, ¬D z o) (a : D o u)
    {x : V} (xh : x ∈ H) {r t : ℕ}
    (dx : (wins R H x).card=N+r)
    (du : ∀ y ∈ H, (wins R H y).card ≤ N+r)
    (qi : Quota (N+1) D R (group B o ((kids D o).erase u)) ((kids D o).erase u) p)
    (tt : t+r=p) (sm : (B o u).card < N+1)
    (cost : t ≤ (negativeLeaves (flip D) (B o u) u).card)
    (wide : t ≤ (side D B u).card)
    (back : 2*(group B u (ins D o u)).card+r+2 ≤ N) :
    let b : ℤ := (B o u).card
    let j : ℤ := (negativeLeaves (flip D) (B o u) u).card
    let F : ℤ := (side D B u).card
    ((N:ℤ)-1-r)*(N-r:ℤ) ≤ 2*((N:ℤ)+r)*t+4*(b-j)*F+(b-t)^2 := by
  let b := (B o u).card
  let J := (negativeLeaves (flip D) (B o u) u).card
  let F := (side D B u).card
  let I := (group B u (ins D o u)).card
  have sh := h.host
  have dim : b=F+I+1 := dims h a
  change t ≤ F at wide
  change 2*I+r+2 ≤ N at back
  change t ≤ J at cost
  have direct : ∀ y ∈ wins R H x, 2*(F:ℤ) ≤ ((wins R H y).card:ℤ) →
      ((wins R (wins (flip R) H x) y).card:ℤ) < (F:ℤ)+t := by
    intro y hy wide
    by_contra! enough
    obtain ⟨yh,xy⟩ := mem_filter.mp hy
    have deg := h.tour.degrees yh
    have d := du y yh
    have ne' : y ≠ x := by rintro rfl;exact h.tour.irrefl xh xy
    have sub : wins (flip R) H x ⊆ H.erase x := by
      intro z hz
      refine mem_erase.mpr ⟨?_,(mem_filter.mp hz).1⟩
      rintro rfl;exact h.tour.irrefl xh (mem_filter.mp hz).2
    have inc (D : V → V → Prop) [DecidableRel D] :
        (wins D H y).card ≤ (wins D (H.erase x) y).card+1 := by
      have l : (wins D H y).erase x ⊆ wins D (H.erase x) y := by
        intro z hz
        obtain ⟨n,j⟩ := mem_erase.mp hz
        obtain ⟨i,r⟩ := mem_filter.mp j
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨n,i⟩,r⟩
      have k := card_le_card l
      rw [card_erase_eq_ite] at k
      split at k <;> omega
    have f : (wins R H y).card ≤ (wins R (H.erase x) y).card := by
      apply card_le_card
      intro z hz
      obtain ⟨h0,dy⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨by rintro rfl;exact (h.tour.arc xh yh ne'.symm).mp xy dy,h0⟩,dy⟩
    have g := inc (flip R)
    obtain ⟨l,cl,lu,ly,pay⟩ := directPay h a (h.tour.restrict (erase_subset x H))
      (mem_erase.mpr ⟨ne',yh⟩) sub (by change 2*F ≤ _;omega) (by change 2*I ≤ _;omega)
      (e:=t) (by change t ≤ F;omega) (by change F+t ≤ _;omega)
    exact paidFinish h src a qi xh cl lu (by rw [ly];exact xy)
      (by omega)
  let G := good R H x b t
  have num : (G.card:ℤ) ≤ 2*((b:ℤ)-J) := by
    by_contra! many
    obtain ⟨l,cl,lu,ly,pay⟩ := goodPay h a sm xh (e:=t)
      cost (by change 2*(b-J) ≤ G.card;omega)
    exact paidFinish h src a qi xh cl lu ly (by omega)
  have lower := h.tour.crossMin xh (N:=N) (u:=r) (by omega) (by omega)
    (by intro y i;have := du y i;omega)
  have upper := h.tour.countByFan xh (z:=(N:ℤ)+r) (b:=b) (t:=t) (f:=F)
    (by omega) (by omega) (by omega) direct num
  change ((N:ℤ)-1-r)*(N-r:ℤ) ≤ 2*((N:ℤ)+r)*t+4*((b:ℤ)-J)*F+((b:ℤ)-t)^2
  linarith only [lower,upper]

set_option maxHeartbeats 1800000 in
theorem branchLimit (src : ∀ z, ¬D z o) (a : D o u)
    (half : 2*(B o u).card ≤ N+1)
    (qi : Quota (N+1) D R (group B o ((kids D o).erase u)) ((kids D o).erase u) p) :
    2*reachQuota D (B o u) u+1 < (B o u).card+2*p := by
  by_contra! big
  obtain ⟨z,zh,dz⟩ := largeScore h
  obtain ⟨x,xh,mx⟩ := exists_max_image H (fun l => (wins R H l).card) ⟨z,zh⟩
  have sc := dz.trans (mx z zh)
  let r := (wins R H x).card-N
  have dx : (wins R H x).card=N+r := by unfold r;omega
  have du : ∀ y ∈ H, (wins R H y).card ≤ N+r := fun y i => (mx y i).trans dx.le
  have lt := quotaFloor h src a half xh dx qi
  let t := p-r
  have tt : t+r=p := by unfold t;omega
  let b := (B o u).card
  let S := N-b
  let P := reachQuota D (B o u) u
  let F := (side D B u).card
  let I := (group B u (ins D o u)).card
  let J := (negativeLeaves (flip D) (B o u) u).card
  let L := (negativeLeaves D (B o u) u).card
  have bound : P ≤ b-2 := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge a)).inside).trans (Nat.sub_le _ _)
  have size : 0 < b := card_pos.mpr ⟨_,(h.cut (h.ori.edge a)).inside⟩
  have dim : b=F+I+1 := dims h a
  have pay : P ≤ L+F ∧ P ≤ J+I := splitCharge h a
  have jl : J ≤ b := card_le_card ((filter_subset _ _).trans (filter_subset _ _))
  have ll : L ≤ b := card_le_card ((filter_subset _ _).trans (filter_subset _ _))
  change b+2*p ≤ 2*P+1 at big
  change 2*b ≤ _ at half
  have sum : N=b+S := by unfold S;omega
  by_cases cheap : 2*F+r+2 ≤ S ∧ t ≤ L
  · obtain ⟨f,cf,fu,root,pay'⟩ := negPay h a (by change b < _;omega) xh dx du
      (by change b+_+_ ≤ _;omega) (e:=t) (by change t ≤ L;omega)
      (by change 2*(b-L)+_+_+_ ≤ _;omega)
    exact paidFinish h src a qi xh cf fu root (by omega)
  have out := outwardLimit h src a xh dx du qi tt (by change b < _;omega)
    (by change t ≤ J;omega) (by change t ≤ F;omega) (by change 2*I+_+_ ≤ _;omega)
  change ((N:ℤ)-1-r)*(N-r:ℤ) ≤ 2*((N:ℤ)+r)*t+4*((b:ℤ)-J)*F+((b:ℤ)-t)^2 at out
  have sz : (N:ℤ) = (b:ℤ)+S := by omega
  have tc : (t:ℤ) = (p:ℤ)-r := by omega
  rw [sz,tc] at out
  exact fanGap S b p r J F (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) out
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
set_option maxHeartbeats 1900000 in
theorem wideQuota (h : Bad T B D R H N)
    (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (lo : 3 ≤ (B o u).card) (major : (B o u).card ≤ (B o v).card)
    (minor : 2*(group B o (rest D o v u)).card ≤ (B o v).card+2)
    (mid : (group B o (rest D o v u)).card ≤ (B o u).card) :
    Quota (N+1) D R (B v o) {o} (max (reachQuota D (B v o) o) (group B o (rest D o v u)).card) := by
  classical
  intro U A t sub big many
  let s := (group B o (rest D o v u)).card
  let m := (B o u).card
  let k := (B o v).card
  change 3 ≤ m at lo
  change m ≤ k at major
  change 2*s ≤ k+2 at minor
  change s ≤ m at mid
  change (B v o).card+max (reachQuota D (B v o) o) s ≤ A.card at many
  have n : N=k+m+s := one_drop h src av a ne
  have sc : (B v o).card = m+s+1 := by
    have l := opposite_card h.tree h.cut (h.ori.edge av)
    rw [h.order] at l
    change k + _ = _ at l
    omega
  have half : 2*(B o u).card ≤ N+1 := by change 2*m ≤ _;omega
  have small : (B v o).card < N+1 := by omega
  have sx : B o u ⊆ B v o := by
    rw [source_split h src av,(split_rest h a ne).1];exact subset_union_left.trans (subset_insert _ _)
  have os := (h.cut (h.ori.edge av).symm).inside
  have us := sx (h.cut (h.ori.edge a)).inside
  have uo := reach_step (reach_root os) us a
  obtain ⟨q,qo,ql,qf⟩ := listOrder h a ne half (by change s ≤ m;omega)
  obtain ⟨e,qi,le,cap,_,charge⟩ := innerLeaves h a sx os half
  let P := reachQuota D (B o u) u
  have bound : P ≤ m-2 := (quota_bound h.tree h.ori h.cut
    (h.cut (h.ori.edge a)).inside).trans (Nat.sub_le _ _)
  change q ≤ P at ql
  change q ≤ max (P-s) (s-2) at qf
  by_cases high : ∃ x ∈ A, m+s+q ≤ (wins R U x).card
  · obtain ⟨x,xa,d⟩ := high
    exact sourceQ h src av t big qo (sub xa) xa (by omega)
  push Not at high
  obtain ⟨g,cg,ga,_⟩ := plantSource h src os a us (t.restrict sub) (by omega)
  have ua := ga (mem_image_of_mem _ uo)
  have oa := ga (mem_image_of_mem _ (reach_root os))
  have excessBound (x) (i : x ∈ A) : (B v o).card+s ≤ (wins (flip R) U x).card+1 ∧
      (B v o).card+(B o u).card ≤ (wins (flip R) U x).card+1+reachQuota D (B o u) u := by
    have d := high x i
    have deg := t.degrees (sub i)
    change _ ∧ (B v o).card+m ≤ _+P
    omega
  have deg := fun z hz => excessBound (g z) (ga (mem_image_of_mem _ hz))
  have direct' := direct (A:=A) h src a os sx (s:=s) sc half small t big le cg (ga.trans sub) deg
  have d := t.degrees (sub ua)
  by_cases ok : (B v o).card+e ≤ (wins (flip R) U (g u)).card+1
  · exact direct' ok oa
  let M := U.card-2*(m+s)
  have lb : k ≤ M := by unfold M;omega
  have ex : M < q+e := by
    have z := high (g u) ua
    unfold M;omega
  let i := (group B u (ins D o u)).card
  let b := (side D B u).card
  have sz : m=b+i+1 := dims h a
  change e ≤ i-2 at cap
  have ch : P+e ≤ b+2*(neg D (B v o) o).card+2 := charge (p:=P) rfl (by omega) (by omega)
  have hh : U.card = 2*(m+s)+M := by unfold M;omega
  have score := high (g u) ua
  by_cases plenty : i+e+s+1 ≤ (wins (flip R) U (g u)).card
  · exact swapRegion h a os sx (s:=s) sc small t big qi cg (ga.trans sub) (fun z j => (deg z j).1)
      plenty (by change 2*b+s ≤ _;omega) oa
  have count : m ≤ 2*(neg D (B v o) o).card+1 := by omega
  exact placeNeg h.ori t sub os (fun x j => by have := (excessBound x j).1;omega)
    h.ih small (by omega) (by omega) (by omega)
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}

variable [DecidableRel R] (h : Bad T B D R H N)
include h
omit [DecidableRel R] in
theorem sinkBound (src : ∀ z, ¬D z o) (a : D o u) (os : o ∈ S)
    (sx : B o u ⊆ S) (sc : S.card=(B o u).card+s+1)
    (sink : ∀ y, ¬D u y) : reachQuota D S o ≤ s := by
  have c := h.cut (h.ori.edge a)
  have us := sx c.inside
  have i := sink_single (D:=flip D) (S:=S) (top:=o) (fun z _ => src z)
  have g : Gate D S o o u := ⟨reach_root os,us,
    fun z => (h.ori.edge a).ne (mem_singleton.mp (i z)).symm,a⟩
  have k := card_le_card ((outLeaves_subset (D:=flip D)).trans i)
  rw [card_singleton] at k
  have sub : insert o (B o u) ⊆ S := insert_subset os sx
  have count := card_sdiff_of_subset sub
  rw [card_insert_of_notMem c.outside] at count
  have sl : outLeaves D (reach D S o) ⊆ insert u (S \ insert o (B o u)) := by
    intro z m
    have zh := outLeaves_subset m
    by_cases zx : z ∈ B o u
    · have r := (g.enter h.tree h.ori h.cut os zh zx).2
      exact mem_insert.mpr (Or.inl (mem_singleton.mp (sink_single (D:=D)
        (fun y _ => sink y) r)))
    have zo : z ≠ o := by
      rintro rfl
      exact (outLeaves_reach zh).mp m ⟨u,us,a⟩
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨reach_subset zh,fun i => (mem_insert.mp i).elim zo zx⟩)
  have cap := (card_le_card sl).trans (card_insert_le _ _)
  unfold reachQuota
  omega

set_option maxHeartbeats 2000000 in
theorem mixedSourceWide (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (lo : 3 ≤ (B o u).card) (major : (B o u).card ≤ (B o v).card)
    (half : 2*(B o v).card ≤ N+1)
    (minor : 2*(group B o (rest D o v u)).card ≤ (B o v).card)
    (mid : (group B o (rest D o v u)).card ≤ (B o u).card)
    (vm : ∃ y, D v y) : False := by
  have comp := wideQuota h src av a ne lo major (by omega) mid
  let s := (group B o (rest D o v u)).card
  let b := (B o u).card
  let M := (B o v).card
  let Q := reachQuota D (B v o) o
  let J := (negativeLeaves (flip D) (B o u) u).card
  let F := (side D B u).card
  let I := (group B u (ins D o u)).card
  have n : N=M+b+s := one_drop h src av a ne
  have dim : b=F+I+1 := dims h a
  change 3 ≤ b at lo
  change b ≤ M at major
  change 2*M ≤ _ at half
  change 2*s ≤ M at minor
  change s ≤ b at mid
  change Quota _ _ _ _ _ (max Q s) at comp
  have ok : s ≤ Q := by
    by_contra! lt
    rw [max_eq_right lt.le] at comp
    have ll := opposite_card h.tree h.cut (h.ori.edge av)
    rw [h.order] at ll
    change M + _ = _ at ll
    apply mixedCap h av half vm _ comp (by omega)
    intro x hx
    by_cases d : N ≤ (wins R H x).card
    · have l : (wins R H x).card+2 < N+max (b-s) s := sourceScore h src av a ne major half hx d
      change _ ≤ N+M
      omega
    change _ ≤ N+M
    omega
  rw [max_eq_left ok] at comp
  obtain ⟨qlo,qhi⟩ := sourceNeighbour h src av half vm comp
  change M ≤ Q at qlo
  have co : (B v o).card=b+s+1 := by
    have l := opposite_card h.tree h.cut (h.ori.edge av)
    rw [h.order] at l
    change M + _ = _ at l
    omega
  have sx : B o u ⊆ B v o := by
    rw [source_split h src av,(split_rest h a ne).1];exact subset_union_left.trans (subset_insert _ _)
  have mix : ∃ y, D u y := by
    by_contra! sink
    have d : Q ≤ s := sinkBound h src a (h.cut (h.ori.edge av).symm).inside sx co sink
    omega
  have eqr : rest D o u v = rest D o v u := by unfold rest;rw [erase_right_comm]
  obtain ⟨j0,qi,_,le⟩ := listOrder h av ne.symm half (by rw [eqr];change s ≤ M;omega)
  rw [eqr] at le
  have l0 := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge av)).inside).trans (Nat.sub_le _ _)
  change j0 ≤ max (_-s) (s-2) at le
  change _ ≤ M-2 at l0
  have j : Q+1 ≤ J+s ∧ Q+1 ≤ F+s :=
    abundant h src a (h.cut (h.ori.edge av).symm).inside sx (s:=s) co mix (by change 0 < Q;omega)
  obtain ⟨z,zh,dz⟩ := largeScore h
  obtain ⟨x,xh,mx⟩ := exists_max_image H (fun l => (wins R H l).card) ⟨z,zh⟩
  have sc := dz.trans (mx z zh)
  let r := (wins R H x).card-N
  have dx : (wins R H x).card = N+r := by unfold r;omega
  have upper : (wins R H x).card+2 < N+max (b-s) s := sourceScore h src av a ne major half xh sc
  let p := M-s-2
  let t := p-r
  have pp : p+s+2=M := by unfold p;omega
  have tt : t+r=p := by unfold t;omega
  have sh := h.host
  have du : ∀ y ∈ H, (wins R H y).card ≤ N+r := fun y i => (mx y i).trans dx.le
  have direct : ∀ y ∈ wins R H x, 2*(b:ℤ) ≤ ((wins R H y).card:ℤ) →
      ((wins R (wins (flip R) H x) y).card:ℤ) < (b:ℤ)+t := by
    intro y hy wide
    by_contra! enough
    obtain ⟨yh,xy⟩ := mem_filter.mp hy
    have deg := h.tour.degrees yh
    have d := du y yh
    have ne' : y ≠ x := by rintro rfl;exact h.tour.irrefl xh xy
    have sub : wins (flip R) H x ⊆ H.erase x := by
      intro z hz
      refine mem_erase.mpr ⟨?_,(mem_filter.mp hz).1⟩
      rintro rfl;exact h.tour.irrefl xh (mem_filter.mp hz).2
    have inc (D : V → V → Prop) [DecidableRel D] :
        (wins D H y).card ≤ (wins D (H.erase x) y).card+1 := by
      have l : (wins D H y).erase x ⊆ wins D (H.erase x) y := by
        intro z hz
        obtain ⟨n,j⟩ := mem_erase.mp hz
        obtain ⟨i,r⟩ := mem_filter.mp j
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨n,i⟩,r⟩
      have k := card_le_card l
      rw [card_erase_eq_ite] at k
      split at k <;> omega
    have f := inc R
    have g := inc (flip R)
    obtain ⟨l,cl,lu,ly,pay⟩ := directPay h a (h.tour.restrict (erase_subset x H))
      (mem_erase.mpr ⟨ne',yh⟩) sub (by change 2*F ≤ _;omega) (by change 2*I ≤ _;omega)
      (e:=t) (by change t ≤ F;omega) (by change F+t ≤ _;omega)
    exact paidFinish h src a qi xh cl lu (by rw [ly];exact xy)
      (by omega)
  let G := good R H x b t
  have num : (G.card:ℤ) ≤ 2*((b:ℤ)-((M:ℤ)-s))-3 := by
    by_contra! many
    obtain ⟨l,cl,lu,ly,pay⟩ := goodPay h a (by change b < _;omega) xh (e:=t)
      (by change t ≤ J;omega) (by change 2*(b-J) ≤ G.card;omega)
    exact paidFinish h src a qi xh cl lu ly (by omega)
  have eq : high R H N = low (flip R) H N := by
    ext y
    change y ∈ H.filter (fun y => (N:ℤ) ≤ ((wins R H y).card:ℤ)) ↔
      y ∈ H.filter (fun y => N ≤ (wins R H y).card)
    simp
  change (low (flip R) H N).card+Q+6 ≤ 2*(B v o).card at qhi
  rw [←eq] at qhi
  have count := h.tour.counts xh (N:=N) (u:=r) (b:=b) (by omega) (by omega) (by omega)
    (by intro y i;have := du y i;omega) (le_refl _) (le_refl _) (by omega) direct num
  have tc : (t:ℤ)=(p:ℤ)-r := by omega
  rw [tc] at count
  exact SumnerEnd.last N b ((N:ℤ)-2*b) ((M:ℤ)-s) p r (high R H N).card _
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) count.1 (by simpa only [mul_sub] using count.2)
end SumnerCut.Mixed

namespace SumnerSinkMore
open Finset SumnerSinkPairs
variable {β : Type*} [DecidableEq β]
private theorem low_empty (R : Finset β) (F : β → Finset β)
    (orient : DirectedOn R F) (free : ∀ x ∈ R, x ∉ F x)
    (s D : ℤ) (many : 3*s+1 < (R.card:ℤ)) (large : 2*s < D)
    (avoid : ∀ x ∈ R, ∀ y ∈ R, y ∈ F x →
      2*s < ((F x).card:ℤ) → D ≤ ((F y).card:ℤ))
    (few : ((R.filter (fun x => ((F x).card:ℤ) ≤ 2*s)).card:ℤ) ≤ 2*s+1) :
    ∀ x ∈ R, 2*s < ((F x).card:ℤ) := by
  let L := R.filter (fun x => ((F x).card:ℤ) ≤ 2*s)
  change (L.card:ℤ) ≤ 2*s+1 at few
  have sub : L ⊆ R := filter_subset _ _
  have row (x : β) (hx : x ∈ L) :
      ((F x ∩ L).card:ℤ) ≤ 2*s-R.card+L.card := by
    have hlt := (mem_filter.mp hx).2
    have covers : R \ L ⊆ F x \ L := by
      intro y hy
      obtain ⟨yr, yl⟩ := mem_sdiff.mp hy
      have ne : x ≠ y := by intro e; exact yl (e ▸ hx)
      have high : 2*s < ((F y).card:ℤ) := by
        by_contra! h
        exact yl (mem_filter.mpr ⟨yr,h⟩)
      refine mem_sdiff.mpr ⟨?_, yl⟩
      rcases orient x (sub hx) y yr ne with edge | edge
      · exact edge.1
      have := avoid y yr x (sub hx) edge.1 high
      omega
    have le := card_le_card covers
    rw [card_sdiff_of_subset sub] at le
    have count := card_sdiff_add_card_inter (F x) L
    omega
  have tot := sum_le_sum row
  rw [sum_const,nsmul_eq_mul] at tot
  have inL := internal L F
    (fun x hx y hy n => orient x (sub hx) y (sub hy) n) (fun x hx => free x (sub hx))
  intro x hx
  by_contra! low
  have n : 0 < (L.card:ℤ) := by
    have p : 0 < L.card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,low⟩⟩
    omega
  have delta : 0 < 2*(R.card:ℤ)-4*s-L.card-1 := by omega
  nlinarith only [inL,tot,mul_pos n delta]

theorem sink_cut
    (R U : Finset β) (F : β → Finset β)
    (m k s d N h P q A J L Q : ℤ)
    (klo : 3 ≤ k) (nn : 0 ≤ s)
    (kgt : 3*s ≤ 2*k)
    (branch : (k ≤ m ∧ m ≤ k+s+1 ∧ Q = k-s+1 ∧ 0 < P))
    (hd : d = m+s) (hN : N = m+k+s) (hh : h = 2*d+k)
    (cardR : (R.card:ℤ) ≥ d+1+Q) (cardU : (U.card:ℤ) = h)
    (basic : P ≤ m-2) (last : q ≤ P) (first : q ≤ max 0 (max (P-s) (s-2)))
    (child : A ≤ m-3) (charge : P ≤ J) (joint : 0 < A → 0 < P → P+A ≤ 2*J+2)
    (nleaves : J ≤ L) (leaves : A ≤ L)
    (sub : ∀ x ∈ R, F x ⊆ U)
    (orient : DirectedOn R F) (free : ∀ x ∈ R, x ∉ F x) :
    (∃ x ∈ R, d+q ≤ ((F x).card:ℤ)) ∨
    (A ≤ k-q ∧ ∀ x ∈ R, d+A ≤ h-1-(F x).card) ∨
    (∃ x ∈ R, ∃ y ∈ R, y ∈ F x ∧ 2*s+1 ≤ ((F x).card:ℤ) ∧
      d+A ≤ h-1-(F y).card) ∨
    (∃ W ⊆ R, 2*s+2 ≤ (W.card:ℤ) ∧ ∀ y ∈ W, d+A ≤ h-1-(F y).card) ∨
    (∃ W ⊆ R, 2*(d-L) ≤ (W.card:ℤ) ∧ 0 < W.card ∧ ∀ y ∈ W,
      d-J ≤ ((F y).card:ℤ) ∧ d ≤ h-1-(F y).card) ∨
    (∃ x ∈ R, ∃ y ∈ R, y ∈ F x ∧ x ∉ F y ∧ ∃ δ : ℤ,
      1 ≤ δ ∧ δ ≤ s ∧ 2*s+1 ≤ ((F x).card:ℤ) ∧
      s+δ ≤ ((F x ∩ F y).card:ℤ) ∧ m-1+A ≤ h-2-(F y).card-(s-δ)) := by
  have cap : m ≤ k+s+1 := by omega
  have rev : k ≤ m+s+1 := by omega
  have nq : 0 ≤ Q := by omega
  have budget : q ≤ k-1 := by omega
  by_cases direct : ∃ x ∈ R, d+q ≤ ((F x).card:ℤ)
  · exact Or.inl direct
  right
  have low (x : β) (hx : x ∈ R) : d+k-q ≤ h-1-(F x).card := by
    have : ((F x).card:ℤ) < d+q :=
      lt_of_not_ge (fun ge => direct ⟨x,hx,ge⟩)
    omega
  by_cases enough : A ≤ k-q
  · exact Or.inl ⟨enough,fun x hx => by have := low x hx; omega⟩
  right
  by_cases adj : ∃ x ∈ R, ∃ y ∈ R, y ∈ F x ∧ 2*s+1 ≤ ((F x).card:ℤ) ∧
      d+A ≤ h-1-(F y).card
  · exact Or.inl adj
  right
  have avoid (x : β) (hx : x ∈ R) (y : β) (hy : y ∈ R)
      (edge : y ∈ F x) (score : 2*s < ((F x).card:ℤ)) :
      N-A ≤ ((F y).card:ℤ) := by
    by_contra! bad
    exact adj ⟨x,hx,y,hy,edge,by omega,by omega⟩
  let B := R.filter (fun x => ((F x).card:ℤ) ≤ 2*s)
  by_cases many : 2*s+2 ≤ (B.card:ℤ)
  · left
    refine ⟨B, filter_subset _ _, many, fun y hy => ?_⟩
    have := (mem_filter.mp hy).2
    omega
  right
  have score := low_empty R F orient free s (N-A) (by omega) (by omega)
    avoid (show (B.card:ℤ) ≤ 2*s+1 by omega)
  let G := R.filter (fun x => N-A ≤ ((F x).card:ℤ))
  have gsub : G ⊆ R := filter_subset _ _
  have ones : (R \ G).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xr,xg⟩ := mem_sdiff.mp hx
    obtain ⟨yr,yg⟩ := mem_sdiff.mp hy
    by_contra ne
    rcases orient x xr y yr ne with edge | edge
    · exact yg (mem_filter.mpr ⟨yr,avoid x xr y yr edge.1 (score x xr)⟩)
    · exact xg (mem_filter.mpr ⟨xr,avoid y yr x xr edge.1 (score y yr)⟩)
  rw [card_sdiff_of_subset gsub] at ones
  have gc : d+Q ≤ (G.card:ℤ) := by omega
  have positive : 0 < P := by omega
  have chg := joint (by omega) positive
  have chg' : k+1 ≤ J+L := by omega
  by_cases small : 2*(d-L) ≤ d+Q
  · left
    refine ⟨G, gsub, by omega, by omega, fun y hy => ?_⟩
    have := (mem_filter.mp hy).2
    have := low y (gsub hy)
    omega
  right
  let δ := A+q-k
  have pos : 0 < δ := by dsimp [δ]; omega
  have upper (x) (hx : x ∈ G) :
      N-A ≤ ((F x).card:ℤ) ∧ ((F x).card:ℤ) ≤ N-A+(δ-1) := by
    have lo := (mem_filter.mp hx).2
    have hi := low x (gsub hx)
    dsimp [δ]
    omega
  let a := (δ-1)/2
  let B₁ := G.filter (fun x => ((F x).card:ℤ) ≤ N-A+a)
  have b1 : B₁ ⊆ G := filter_subset _ _
  obtain ⟨C,subC,r,l,width⟩ :
      ∃ C ⊆ G, G.card ≤ 2*C.card ∧ ∃ l : ℤ, ∀ x ∈ C,
        l ≤ ((F x).card:ℤ) ∧ ((F x).card:ℤ) ≤ l+a := by
    by_cases many : G.card ≤ 2*B₁.card
    · exact ⟨B₁,b1,many,N-A,fun x i => ⟨(upper x (b1 i)).1, (mem_filter.mp i).2⟩⟩
    refine ⟨G \ B₁,sdiff_subset,by rw [card_sdiff_of_subset b1];omega,N-A+a+1,?_⟩
    intro x i
    obtain ⟨j,no⟩ := mem_sdiff.mp i
    have high : N-A+a < ((F x).card:ℤ) := lt_of_not_ge fun k => no (mem_filter.mpr ⟨j,k⟩)
    have up := upper x j
    unfold a at *
    omega
  have fmt : δ ≤ s ∧ h+6 ≤ 4*(N-A-s)-2*a := by
    dsimp [a,δ]
    omega
  have bounds : h < 6*((C.card:ℤ)-1) ∧ 2 ≤ (C.card:ℤ) := by omega
  have avg : (U.card:ℤ)*C.card < (4*(N-A-s)-2*a)*((C.card:ℤ)-1) := by
    have p := mul_le_mul_of_nonneg_right fmt.2 (show 0 ≤ (C.card:ℤ)-1 by omega)
    rw [cardU]
    nlinarith only [p,bounds.1]
  obtain ⟨x,hx,y,hy,ne,xy,yx⟩ := SumnerNeighbour.close C U F
    (fun z hz => sub z (gsub (subC hz))) (by omega) l a (N-A-s) width avg
  have finish (i j : β) (ci : i ∈ C) (cj : j ∈ C)
      (arc : j ∈ F i ∧ i ∉ F j) (small : ((F j \ F i).card:ℤ) < N-A-s) :
      ∃ x ∈ R, ∃ y ∈ R, y ∈ F x ∧ x ∉ F y ∧ ∃ δ : ℤ,
        1 ≤ δ ∧ δ ≤ s ∧ 2*s+1 ≤ ((F x).card:ℤ) ∧
        s+δ ≤ ((F x ∩ F y).card:ℤ) ∧ m-1+A ≤ h-2-(F y).card-(s-δ) := by
    have si := score i (gsub (subC ci))
    have yb := upper j (subC cj)
    have inter := card_sdiff_add_card_inter (F j) (F i)
    rw [inter_comm] at inter
    refine ⟨i,gsub (subC ci),j,gsub (subC cj),arc.1,arc.2,((F j).card:ℤ)-(N-A)+1,?_⟩
    omega
  rcases orient x (gsub (subC hx)) y (gsub (subC hy)) ne with edge|edge
  · exact finish x y hx hy edge yx
  · exact finish y x hy hx edge xy

end SumnerSinkMore

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
set_option maxHeartbeats 1700000 in
theorem largeSinkQuota (h : Bad T B D R H N)
    (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (sink : ∀ z, ¬D u z)
    (lo2 : 3 ≤ (B o u).card)
    (lo : 3 ≤ (B o v).card)
    (minor : 3*(group B o (rest D o v u)).card ≤ 2*(B o v).card)
    (half : 2*(B o u).card ≤ N+1) (half' : 2*(B o v).card ≤ N+1)
    (order : (B o v).card ≤ (B o u).card)
    (cost : p+(group B o (rest D o v u)).card=(B o v).card+1) :
    Quota (N+1) D R (B v o) {o} p := by
  classical
  intro U' A' t' sub' big' many'
  let s := (group B o (rest D o v u)).card
  let m := (B o u).card
  let k := (B o v).card
  change 3 ≤ k at lo
  change 3 ≤ m at lo2
  change k ≤ m at order
  change p+s=k+1 at cost
  change 2*k ≤ _ at half'
  change 3*s ≤ 2*k at minor
  change 2*m ≤ _ at half
  have n : N=k+m+s := one_drop h src av a ne
  have sc : (B v o).card = m+s+1 := by
    have l := opposite_card h.tree h.cut (h.ori.edge av)
    rw [h.order] at l
    change k + _ = _ at l
    omega
  have small : (B v o).card < N+1 := by omega
  have sx : B o u ⊆ B v o := by
    rw [source_split h src av,(split_rest h a ne).1];exact subset_union_left.trans (subset_insert _ _)
  have os := (h.cut (h.ori.edge av).symm).inside
  obtain ⟨q,qo,ql,qf⟩ := listOrder h a ne half (by change s ≤ m;omega)
  obtain ⟨e,qi,_,cap,le,charge⟩ := innerLeaves h a sx os half
  let P := reachQuota D (B o u) u
  have bound : P ≤ m-2 := (quota_bound h.tree h.ori h.cut
    (h.cut (h.ori.edge a)).inside).trans (Nat.sub_le _ _)
  have pos : k ≤ m → 0 < P := by
    intro major
    apply quotaPos h src a half
    intro w j
    by_cases c : w=v
    · subst w;change k ≤ m+2;omega
    have l := mem_erase.mp j
    have r : w ∈ rest D o v u := mem_erase.mpr ⟨l.1,mem_erase.mpr ⟨c,l.2⟩⟩
    have b : (B o w).card ≤ s := card_le_card (subset_branch r)
    change _ ≤ m+2;omega
  change q ≤ P at ql
  change q ≤ max (P-s) (s-2) at qf
  have side0 : side D B u = ∅ := sinkSide sink
  have z := dims h a
  rw [side0,card_empty] at z charge
  let i := (group B u (ins D o u)).card
  change m=0+i+1 at z
  change e ≤ i-2 at cap
  let J := (neg D (B v o) o).card
  let L := J+(negativeLeaves (flip D) (B v o) o).card
  have pl : P ≤ J := sinkLeaves h a sink sx
  change e ≤ L at le
  obtain ⟨A,aa,cs⟩ := exists_subset_card_eq many'
  obtain ⟨U,sub,uu,hh⟩ := exists_subsuperset_card_eq (aa.trans sub') (n:=2*(m+s)+k)
    (by omega) (by omega)
  have t := t'.restrict uu
  have big : N+1+(B v o).card ≤ U.card+2 := by omega
  suffices sol : Roots D R (B v o) {o} U A by
    obtain ⟨g,cg,gu,ga⟩ := sol
    exact ⟨g,cg,gu.trans uu,ga.trans aa⟩
  have alt := SumnerSinkMore.sink_cut A U (wins R U) m k s (↑m+↑s) N U.card P q e J L p
    (by omega) (by omega) (by omega) (by
      have := pos order;omega) rfl (by omega) (by omega)
    (by omega) rfl (by omega) (by omega) (by omega) (by omega) (by omega)
    (by intro he hp; have l := charge (p:=P) rfl (by omega) (by omega);change P+e ≤ 0+2*J+2 at l;omega)
    (by unfold L;omega) (by omega) (fun _ _ => filter_subset _ _)
    (winsArc t sub) (fun _ j l => t.irrefl (sub j) (mem_filter.mp l).2)
  rcases alt with ⟨x,xa,dx⟩|⟨_,pred⟩|⟨x,xa,y,ya,xy,dx,dy⟩|⟨G,gs,len,pred⟩|
    ⟨G,gs,len,positive,degs⟩|⟨x,xa,y,ya,xy,_,δ,dl,du,dx,common,pred⟩
  · exact sourceQ h src av t big qo (sub xa) xa (by omega)
  · apply sinkRest h a sink os sx (s:=s) sc small t big qi sub Subset.rfl (by omega)
    intro y ya
    have := pred y ya
    have d := t.degrees (sub ya)
    omega
  · have d := t.degrees (sub ya)
    have cg : CopyOn D R (insert u ∅) (fun _ => y) := by
      constructor
      · simp
      · intro i j r l d
        simp only [mem_insert,notMem_empty,or_false] at r l
        subst i;subst j;exact (h.ori.irr u d).elim
    exact fan h src av a ne t big qi rfl rfl xa (sub xa) (empty_subset _) cg (by simpa using xy)
      (by rw [card_empty];change 2*s+0+1 ≤ _;omega) (Nat.zero_le _) (Or.inl rfl)
      (Or.inl ⟨side0.symm,by rw [card_empty];change i+e+s+0+1 ≤ (wins (flip R) U y).card;omega⟩)
  · apply sinkRest h a sink os sx (s:=s) sc small t big qi (gs.trans sub) gs (by omega)
    intro y ya
    have := pred y ya
    have d := t.degrees (sub (gs ya))
    omega
  · obtain ⟨g,cg,gu,gg⟩ := bothLeaves h av positive t (gs.trans sub) small (by omega)
      (by change 2*(B v o).card ≤ G.card+2*L+2;omega) (by
        intro y ya
        have l := degs y ya
        have d := t.degrees (sub (gs ya))
        change (B v o).card ≤ _+J+1 ∧ _
        omega)
    exact ⟨g,cg,gu,gg.trans gs⟩
  have d := t.degrees (sub ya)
  have ly := card_le_card (show wins R U x ∩ wins R U y ⊆ wins R U y from inter_subset_right)
  exact simpleFan h src av a ne t big qi (s:=s) rfl xa (sub xa) xy (by omega)
    (δ:=δ.toNat) (by omega) (Or.inr (by omega)) (by rw [side0,card_empty];omega)
    (by change i+e+s+1 ≤ _;omega)
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable [DecidableRel R] (h : Bad T B D R H N)
include h

theorem sinkSourceWide (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (lo : 3 ≤ (B o u).card) (major : (B o u).card ≤ (B o v).card)
    (half : 2*(B o v).card ≤ N+1)
    (upper : (B o u).card ≤ 2*(group B o (rest D o v u)).card)
    (mid : 3*(group B o (rest D o v u)).card ≤ 2*(B o u).card)
    (sv : ∀ z, ¬D v z) : False := by
  by_cases mix : ∃ y, D u y
  · let s := (group B o (rest D o v u)).card
    let k := (B o u).card
    have n : N=(B o v).card+k+s := one_drop h src av a ne
    have h2 : 2*(B o u).card ≤ N+1 := by omega
    have eqr : rest D o u v = rest D o v u := by unfold rest;rw [erase_right_comm]
    change 3*s ≤ 2*k at mid
    change k ≤ 2*s at upper
    change 3 ≤ k at lo
    change k ≤ _ at major
    have qi := largeSinkQuota h src a av ne.symm sv (by omega) lo
      (by rw [eqr]; exact mid) half h2 major (p:=k+1-s) (by rw [eqr];change k+1-s+s=k+1;omega)
    have l := opposite_card h.tree h.cut (h.ori.edge a)
    rw [h.order] at l
    change k+_=_ at l
    apply mixedCap h a h2 mix _ qi (by omega)
    intro x hx
    change _ ≤ N+k
    by_cases d : N ≤ (wins R H x).card
    · have c : (wins R H x).card+2 < N+max (k-s) s := sourceScore h src av a ne major half hx d
      omega
    omega
  push Not at mix
  exact twoSinks h src av a ne mix sv lo major half upper (by omega)

theorem band (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (lo : 3 ≤ (B o u).card) (major : (B o u).card ≤ (B o v).card)
    (half : 2*(B o v).card ≤ N+1)
    (high : 2*(group B o (rest D o v u)).card ≤ (B o v).card)
    (mid : 3*(group B o (rest D o v u)).card ≤ 2*(B o u).card) : False := by
  by_cases large : 2*(group B o (rest D o v u)).card < (B o u).card
  · exact excludeConcentrated h src av a ne lo major half large
  by_cases mix : ∃ z, D v z
  · exact mixedSourceWide h src av a ne lo major half high (by omega) mix
  push Not at mix
  exact sinkSourceWide h src av a ne lo major half (by omega) mid mix
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}

variable [DecidableRel R] (h : Bad T B D R H N)
include h
theorem quotaGroup (cent : Centroid T B o) (sub : E ⊆ kids D o)
    (cost : ∀ y ∈ E, reachQuota D (B o y) y ≤ p) :
    Quota (N+1) D R (group B o E) E p := by
  obtain ⟨x,_,_⟩ := largeScore h
  let _ : Nonempty V := ⟨x⟩
  apply group_quota h.tree h.cut (fun z m => adj h z (sub m)) h.ori
  intro z j U A t sub' big marks
  have e := adj h z (sub j)
  have half := cent e
  rw [h.order] at half
  have l := cost z j
  exact marked_root_quota h.tree h.ori h.ih (h.cut e).inside half U A t sub' big (by omega)

omit [DecidableRel R] in
theorem singleFirst (a : D o u) (ne : u ≠ v) (half : 2*(B o u).card ≤ N+1)
    (qr : Quota (N+1) D R (group B o (rest D o v u)) (rest D o v u) q) :
    Quota (N+1) D R (group B o ((kids D o).erase v)) ((kids D o).erase v)
      (max (reachQuota D (B o u) u - (group B o (rest D o v u)).card) q) := by
  have one : ∀ x ∈ ({u} : Finset W), T.Adj o x := by simpa using h.ori.edge a
  have sub : rest D o v u ⊆ kids D o := (erase_subset _ _).trans (erase_subset _ _)
  have more := fun x m => adj h x (sub m)
  have sep : Disjoint ({u} : Finset W) (rest D o v u) := by simp [rest]
  have link := group_unlinked h.tree h.cut one h.ori more sep
  rw [group_single] at link
  have ds := (split_rest h a ne).2
  have base := (h.cut (h.ori.edge a)).inside
  have l := marked_root_quota h.tree h.ori h.ih base half
  have q1 := l.append qr (singleton_subset_iff.mpr base) (group_roots h.cut more) ds link
  have m := mem_erase.mpr ⟨ne,kid.mpr a⟩
  rw [singleton_union,←group_insert,rest,insert_erase m] at q1
  exact q1

theorem maxSinkGap (src : ∀ z, ¬D z o) (cent : Centroid T B o)
    (av : D o v) (a : D o u) (ne : u ≠ v)
    (lo : 3 ≤ (B o u).card)
    (major : (B o u).card ≤ (B o v).card)
    (mid : (B o u).card ≤ (group B o (rest D o v u)).card)
    (great : ∀ y ∈ (kids D o).erase v, reachQuota D (B o y) y ≤ reachQuota D (B o u) u)
    (sink : ∀ z, ¬D u z) :
    (group B o (rest D o v u)).card+reachQuota D (B o u) u < reachQuota D (B o v) v ∧
    ∃ z, D v z := by
  let s := (group B o (rest D o v u)).card
  let X := reachQuota D (B o v) v
  let Y := reachQuota D (B o u) u
  let M := (B o v).card
  let K := (B o u).card
  have half := cent (h.ori.edge av)
  have half' := cent (h.ori.edge a)
  rw [h.order] at half half'
  have n : N=M+K+s := one_drop h src av a ne
  have eqr : rest D o u v = rest D o v u := by unfold rest;rw [erase_right_comm]
  have qi := quotaGroup h cent (erase_subset _ _) great
  have qr : Quota (N+1) D R (group B o (rest D o u v)) (rest D o u v) Y := by
    rw [eqr]
    exact quotaGroup h cent ((erase_subset _ _).trans (erase_subset _ _))
      (fun y j => great y (mem_erase.mp j).2)
  have bi := singleFirst h av ne.symm half qr
  rw [eqr] at bi
  obtain ⟨z,zh,dz⟩ := largeScore h
  obtain ⟨x,xh,mx⟩ := exists_max_image H (fun l => (wins R H l).card) ⟨z,zh⟩
  have sc := dz.trans (mx z zh)
  let r := (wins R H x).card-N
  have dx : (wins R H x).card=N+r := by unfold r;omega
  have du : ∀ y ∈ H, (wins R H y).card ≤ N+r := fun y i => (mx y i).trans dx.le
  have lq : r < Y := quotaFloor h src av half xh dx qi
  have ly := sinkLimit h src a sink half' xh dx du bi (by change 0 < Y;omega)
  have cy : Y ≤ K-2 := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge a)).inside).trans (Nat.sub_le _ _)
  change max (X-s) Y > Y+r+1 ∨ N+2*Y+1 < 2*K+r+2*max (X-s) Y at ly
  change K ≤ M at major
  change K ≤ s at mid
  change 3 ≤ K at lo
  change 2*M ≤ _ at half
  have l : s+Y < X := by omega
  refine ⟨l,?_⟩
  by_contra! sv
  have lx := sinkLimit h src av sv half xh dx du qi (by change 0 < X;omega)
  change Y > X+r+1 ∨ N+2*X+1 < 2*M+r+2*Y at lx
  omega
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable [DecidableRel R] (h : Bad T B D R H N)
include h
set_option maxHeartbeats 1300000 in
theorem priorityQuota (src : ∀ z, ¬D z o) (cent : Centroid T B o)
    (av : D o v) (a : D o u) (ne : u ≠ v)
    (major : (B o u).card ≤ (B o v).card)
    (great : ∀ y ∈ (kids D o).erase v, reachQuota D (B o y) y ≤ reachQuota D (B o u) u) :
    ∃ p, 0 < p ∧ p ≤ reachQuota D (B o u) u ∧
      p+2 ≤ (group B o (rest D o v u)).card ∧
      Quota (N+1) D R (group B o ((kids D o).erase v)) ((kids D o).erase v) p ∧
      Quota (N+1) D R (group B o ((kids D o).erase u)) ((kids D o).erase u)
        (reachQuota D (B o u) u) := by
  let s := (group B o (rest D o v u)).card
  let X := reachQuota D (B o v) v
  let Y := reachQuota D (B o u) u
  let M := (B o v).card
  let K := (B o u).card
  have half := cent (h.ori.edge av)
  have half' := cent (h.ori.edge a)
  rw [h.order] at half half'
  have n : N=M+K+s := one_drop h src av a ne
  have eqr : rest D o u v = rest D o v u := by unfold rest;rw [erase_right_comm]
  have qi := quotaGroup h cent (erase_subset _ _) great
  obtain ⟨z,zh,dz⟩ := largeScore h
  obtain ⟨x,xh,mx⟩ := exists_max_image H (fun l => (wins R H l).card) ⟨z,zh⟩
  have sc := dz.trans (mx z zh)
  let r := (wins R H x).card-N
  have dx : (wins R H x).card=N+r := by unfold r;omega
  have du : ∀ y ∈ H, (wins R H y).card ≤ N+r := fun y i => (mx y i).trans dx.le
  have cy : Y ≤ K-2 := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge a)).inside).trans (Nat.sub_le _ _)
  have lq : r < Y := quotaFloor h src av half xh dx qi
  have lo : 3 ≤ K := by omega
  have upper : K ≤ 2*s := by
    by_contra! large
    exact excludeConcentrated h src av a ne lo major half large
  obtain ⟨p,cp,le,lt⟩ : ∃ p, Quota (N+1) D R (group B o ((kids D o).erase v))
      ((kids D o).erase v) p ∧ p ≤ Y ∧ p+2 ≤ s := by
    by_cases b : K ≤ s
    · exact ⟨Y,qi,le_rfl,by omega⟩
    obtain ⟨p,qp,le,lt⟩ := listOrder h a ne half' (le_of_not_ge b)
    change p ≤ Y at le
    change p ≤ max (Y-s) (s-2) at lt
    exact ⟨p,qp,le,by omega⟩
  have lp := quotaFloor h src av half xh dx cp
  have qr : Quota (N+1) D R (group B o (rest D o u v)) (rest D o u v) Y := by
    rw [eqr]
    exact quotaGroup h cent ((erase_subset _ _).trans (erase_subset _ _))
      (fun y j => great y (mem_erase.mp j).2)
  have bi := singleFirst h av ne.symm half qr
  rw [eqr] at bi
  have limit : 2*X+1 < M+2*p := branchLimit h src av half cp
  have xl : X-s ≤ Y := by
    by_contra! huge
    have sm : s ≤ K := by change 2*M ≤ _ at half;omega
    have sv : ∀ z, ¬D v z := fun z d =>
      mixedSourceWide h src av a ne lo major half (by change 2*s ≤ M;omega) sm ⟨z,d⟩
    have bad := sinkLimit h src av sv half xh dx du cp (by change 0 < X;omega)
    change p > X+r+1 ∨ N+2*X+1 < 2*M+r+2*p at bad
    change 2*M ≤ _ at half
    omega
  change Quota _ _ _ _ _ (max (X-s) Y) at bi
  rw [max_eq_right xl] at bi
  exact ⟨p,by omega,le,lt,cp,bi⟩

theorem maxMixed (src : ∀ z, ¬D z o) (cent : Centroid T B o)
    (av : D o v) (a : D o u) (ne : u ≠ v)
    (major : (B o u).card ≤ (B o v).card)
    (great : ∀ y ∈ (kids D o).erase v, reachQuota D (B o y) y ≤ reachQuota D (B o u) u) :
    ∃ z, D u z := by
  obtain ⟨p,pos,le,lt,cp,bi⟩ := priorityQuota h src cent av a ne major great
  by_contra! sink
  have half := cent (h.ori.edge av)
  have half' := cent (h.ori.edge a)
  rw [h.order] at half half'
  obtain ⟨z,zh,dz⟩ := largeScore h
  obtain ⟨x,xh,mx⟩ := exists_max_image H (fun l => (wins R H l).card) ⟨z,zh⟩
  have sc := dz.trans (mx z zh)
  let r := (wins R H x).card-N
  have dx : (wins R H x).card=N+r := by unfold r;omega
  have du : ∀ y ∈ H, (wins R H y).card ≤ N+r := fun y i => (mx y i).trans dx.le
  have lp := quotaFloor h src av half xh dx cp
  have n := one_drop h src av a ne
  have bad := sinkLimit h src a sink half' xh dx du bi (by omega)
  omega
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U : Finset V}
  {o u : W} {I O E J C : Finset W} {A P : ℕ} {f : W → V}
theorem chargeReached (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    {X : Finset W} {r : W} (rx : r ∈ X)
    (notLeaf : r ∉ outLeaves (flip D) (reach (flip D) X r)) :
    (outLeaves (flip D) (reach (flip D) X r)).card ≤
      (negativeLeaves D X r ∩ reach (flip D) X r).card + (missed D X r).card := by
  classical
  let I := reach (flip D) X r
  let L := outLeaves (flip D) I
  let J := negativeLeaves D X r ∩ I
  let M := missed D X r
  let F := L \ J
  have orient : ∀ ⦃x y⦄, flip D x y → T.Adj x y ∧ ¬flip D y x :=
    fun _ _ a => ⟨ori.reverse.edge a,ori.reverse.no a⟩
  obtain ⟨par,rank,_,arc⟩ := Outward.parent tree orient (reach_outward (D:=flip D) rx)
  have extra : ∀ z ∈ F, ∃ b ∈ M, D z b := by
    intro z hz
    obtain ⟨l,no⟩ := mem_sdiff.mp hz
    have nr : z ≠ r := by rintro rfl; exact notLeaf l
    have zi : z ∈ I := outLeaves_subset l
    have zx := reach_subset zi
    have src := (outLeaves_reach zi).mp l
    obtain ⟨b,bx,zb,bi⟩ : ∃ b ∈ X, D z b ∧ b ∉ I := by
      by_contra! all
      apply no
      refine mem_inter.mpr ⟨?_,zi⟩
      obtain ⟨y,yi,d⟩ := (reach_outward (D:=flip D) rx).incoming z zi nr
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨zx,nr,?_,?_⟩,y,reach_subset yi,d⟩
      · rintro ⟨b,hb,db⟩
        exact src ⟨b,hb,db⟩
      · intro a ha b hb da db
        have ai := all a ha da
        have bi := all b hb db
        exact ((arc a ai z zi).mp da).2.symm.trans ((arc b bi z zi).mp db).2
    have av : Disjoint I (B z b) := reach_away cut ori.reverse zb zi bi
    have bo : b ∉ reach D X r := by
      intro h
      have zo := cross_reach ori cut zb (disjoint_left.mp av (reach_root rx)) h
      have m := mem_inter.mpr ⟨zo,zi⟩
      rw [reaches_meet tree cut ori rx,mem_singleton] at m
      exact nr m
    have bm : b ∈ M := miss_iff.mpr ⟨bx,bo,bi⟩
    exact ⟨b,bm,zb⟩
  have bound : F.card ≤ (M).card := by
    let _ : Nonempty W := ⟨r⟩
    choose! f fm fd using extra
    have inj : Set.InjOn f (↑F : Set W) := by
      intro x hx y hy eq
      have xi : x ∈ I := outLeaves_subset (mem_sdiff.mp hx).1
      have yi : y ∈ I := outLeaves_subset (mem_sdiff.mp hy).1
      have no : f x ∉ I := (miss_iff.mp (show f x ∈ M from fm x hx)).2.2
      have av : Disjoint I (B x (f x)) := reach_away cut ori.reverse (fd x hx) xi no
      have d := fd y hy
      rw [←eq] at d
      have c := cut (ori.edge (fd x hx))
      exact (c.cross c.inside (disjoint_left.mp av yi) (ori.edge d).symm).2.symm
    have eq := card_image_of_injOn inj
    rw [←eq]
    exact card_le_card (image_subset_iff.mpr fm)
  have le := le_card_sdiff J L
  change L.card ≤ J.card + M.card
  unfold F at bound
  omega

end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
omit [Fintype W] in
set_option maxHeartbeats 600000 in
theorem saveFrom [DecidableRel R] (ori : Arcs T D)
    {J : Finset W} {L : Finset V}
    (t : Tournament R U) (sub : A ⊆ U) (lu : L ⊆ U)
    (tr : Trim (flip D) S J) (arc : ∀ z ∈ J, ∃ y ∈ S, D y z)
    (deg : ∀ z ∈ A, S.card ≤ (wins R U z).card+1 ∧ e ≤ (wins R L z).card)
    (g : W → V) (cg : CopyOn D R (S \ J) g) (gu : (S \ J).image g ⊆ U)
    (ca : C ⊆ S \ J) (ga : C.image g ⊆ A)
    (parents : ∀ z ∈ J, ∀ y, D y z → y ∈ C)
    (pre : p ≤ ((S \ J).image g ∩ L).card) (en : e ≤ J.card+p) :
    ∃ f, CopyOn D R S f ∧ S.image f ⊆ U ∧ C.image f ⊆ A ∧
      e ≤ (S.image f ∩ L).card := by
  let Z := S \ J
  let ok := fun F : Finset W => Z ⊆ F ∧ ∃ f, CopyOn D R F f ∧ F.image f ⊆ U ∧
    C.image f ⊆ A ∧ min e (F.card-Z.card+p) ≤ (F.image f ∩ L).card
  have start : ok Z := ⟨Subset.rfl,g,cg,gu,ga,by rw [Nat.sub_self,zero_add];exact (min_le_right _ _).trans pre⟩
  obtain ⟨F,hF,maxF⟩ := exists_max_image ((S.powerset).filter ok) card
    ⟨Z,mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,start⟩⟩
  obtain ⟨fs,cf,f,hf,fu,fa,count⟩ := mem_filter.mp hF
  rw [mem_powerset] at fs
  by_cases eq : F=S
  · subst F
    have size : Z.card = S.card-J.card := card_sdiff_of_subset tr.1
    have le := card_le_card tr.1
    exact ⟨f,hf,fu,fa,by omega⟩
  obtain ⟨z,zs,zf⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨fs,eq⟩)
  have sz := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fs,eq⟩)
  have m : z ∈ J := by by_contra no;exact zf (cf (mem_sdiff.mpr ⟨zs,no⟩))
  obtain ⟨no,uniq,par⟩ := tr.2 z m
  obtain ⟨y,_,yz⟩ := arc z m
  have yc := par y yz
  have yf := cf yc
  have hy := fa (mem_image_of_mem _ (parents z m y yz))
  obtain ⟨d1,d2⟩ := deg _ hy
  obtain ⟨v,hv,ne,rv,vl⟩ : ∃ v ∈ U, v ∉ F.image f ∧ R (f y) v ∧
      ((F.image f ∩ L).card < e → v ∈ L) := by
    by_cases low : (F.image f ∩ L).card < e
    · obtain ⟨v,i,n⟩ := exists_mem_notMem_of_card_lt_card (low.trans_le d2)
      obtain ⟨j,d⟩ := mem_filter.mp i
      exact ⟨v,lu j,fun k => n (mem_inter.mpr ⟨k,j⟩),d,fun _ => j⟩
    have size := (hf.restrict (erase_subset y F)).size
    rw [card_erase_of_mem yf] at size
    have fp := card_pos.mpr (show F.Nonempty from ⟨y,yf⟩)
    obtain ⟨v,hv,n⟩ := exists_mem_notMem_of_card_lt_card
      (show ((F.erase y).image f).card < (wins R U (f y)).card by omega)
    refine ⟨v,(mem_filter.mp hv).1,?_,(mem_filter.mp hv).2,fun h => (low h).elim⟩
    intro j
    obtain ⟨w,hw,rfl⟩ := mem_image.mp j
    by_cases a : w=y
    · subst w;exact t.irrefl (sub hy) (mem_filter.mp hv).2
    exact n (mem_image_of_mem _ (mem_erase.mpr ⟨a,hw⟩))
  have one : CopyOn D R {z} (fun _ => v) := by
    constructor
    · simp
    · intro i j a b d
      simp only [mem_singleton] at a b
      subst i;subst j;exact (ori.irr z d).elim
  obtain ⟨l,cl,lf,lv⟩ := hf.glue one (by simpa using zf) (by simpa using ne) (by
    intro x hx w hw
    rw [mem_singleton] at hw
    subst w
    exact ⟨fun d => by rw [uniq x y d yz];exact rv,fun h => (no ⟨x,h⟩).elim⟩)
  have ext : (F ∪ {z}).image l = insert v (F.image f) := by
    rw [image_union,image_congr lf,image_congr lv,image_singleton,union_comm,singleton_union]
  have inc : F.image f ∩ L ⊆ insert v (F.image f) ∩ L :=
    inter_subset_inter (subset_insert _ _) Subset.rfl
  have good : ok (F ∪ {z}) := by
    refine ⟨cf.trans subset_union_left,l,cl,?_,?_,?_⟩
    · rw [ext];exact insert_subset hv fu
    · rwa [image_congr (fun z hz => lf z (cf (ca hz)))]
    rw [ext,card_union_of_disjoint (by simpa using zf),card_singleton]
    by_cases k : (F.image f ∩ L).card < e
    · have le := card_le_card (insert_subset (mem_inter.mpr ⟨mem_insert_self _ _,vl k⟩) inc)
      rw [card_insert_of_notMem (fun i => ne (mem_inter.mp i).1)] at le
      omega
    exact le_trans (by omega) (card_le_card inc)
  have h := maxF _ (mem_filter.mpr ⟨mem_powerset.mpr
    (union_subset fs (singleton_subset_iff.mpr zs)),good⟩)
  rw [card_union_of_disjoint (by simpa using zf),card_singleton] at h
  omega
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}

variable (h : Bad T B D R H N)
include h

theorem pruneSide (edge : T.Adj o u)
    (sub : E ⊆ kids (flip D) u) (incl : ∀ z ∈ B o u, D z u → z ∈ E)
    (inside : group B u E ⊆ B o u) :
    ∃ J, Trim (flip D) (B o u) J ∧ (∀ z ∈ J, ∃ y ∈ B o u, D y z) ∧
      Disjoint J (group B u E) ∧ u ∉ J ∧
      (∀ z ∈ J, ∀ y, D y z → y ∉ group B u E) ∧
      reachQuota D (B o u) u ≤ J.card+(group B u E).card := by
  let S := B o u
  let Z := reach D S u
  let J := negativeLeaves (flip D) S u ∩ Z
  let I := group B u E
  have c := h.cut edge
  have az := fun z m => adj h.rev z (sub m)
  have sep : Disjoint Z I := by
    apply Finset.disjoint_left.mpr
    intro x i j
    obtain ⟨y,ye,xy⟩ := mem_group.mp j
    have yu := (kid (D:=flip D)).mp (sub ye)
    have ys := inside (subset_branch ye (h.cut (az y ye)).inside)
    have ny : y ∉ Z := by
      intro a
      have t := mem_inter.mpr ⟨a,reach_step (D:=flip D) (reach_root c.inside) ys yu⟩
      rw [reaches_meet h.tree h.cut h.ori c.inside,mem_singleton] at t
      exact (az y ye).ne t.symm
    exact disjoint_left.mp (reach_away h.cut h.ori yu (reach_root c.inside) ny) i xy
  have tr : Trim (flip D) S J := by
    have ss : J ⊆ S := inter_subset_right.trans reach_subset
    refine ⟨ss,?_⟩
    intro z hz
    obtain ⟨zs,ne,no,uniq⟩ := mem_filter.mp (mem_filter.mp (mem_inter.mp hz).1).1
    have near (y) (e : T.Adj z y) : y ∈ S := by
      by_contra out
      exact ne (c.cross zs out e).1
    refine ⟨fun ⟨x,d⟩ => no ⟨x,near _ (h.ori.reverse.edge d).symm,d⟩,
      fun x y dx dy => uniq x (near _ (h.ori.reverse.edge dx)) y (near _ (h.ori.reverse.edge dy)) dx dy,?_⟩
    intro y d
    exact mem_sdiff.mpr ⟨near _ (h.ori.reverse.edge d),fun m =>
      (mem_filter.mp (mem_filter.mp (mem_inter.mp m).1).1).2.2.1 ⟨z,zs,d⟩⟩
  have nc : u ∉ J := fun m => (mem_filter.mp (mem_filter.mp (mem_inter.mp m).1).1).2.1 rfl
  refine ⟨J,tr,fun _ i => (mem_filter.mp (mem_inter.mp i).1).2,sep.mono_left inter_subset_right,nc,?_,?_⟩
  · intro z j y d i
    have zy : z ∉ I := disjoint_left.mp sep (mem_inter.mp j).2
    have eq := (group_cross h.cut az i zy (h.ori.edge d)).2
    exact nc (eq ▸ j)
  have near : reach (flip D) S u ⊆ insert u I := by
    intro z j
    apply reach_induction (P:=fun z => z ∈ insert u I) (mem_insert_self _ _) _ j
    intro x y _ reach edge ih
    rcases mem_insert.mp ih with eq|m
    · subst x
      exact mem_insert_of_mem (group_roots h.cut az (incl y (reach_subset reach) edge))
    by_cases yes : y ∈ I
    · exact mem_insert_of_mem yes
    exact mem_insert.mpr (Or.inl (group_cross h.cut az m yes (h.ori.reverse.edge edge)).2)
  have l := (card_le_card ((outLeaves_subset (D:=flip D)).trans near)).trans (card_insert_le _ _)
  have r : (outLeaves D Z).card ≤ J.card+(missed D S u).card+1 := by
    by_cases z : u ∈ outLeaves D Z
    · have m := (outLeaves_reach (reach_root c.inside)).mp z
      have cap := card_le_card (show outLeaves D Z ⊆ ({u} : Finset W) from
        outLeaves_subset.trans (sink_single (fun y j d => m ⟨y,j,d⟩)))
      rw [card_singleton] at cap
      omega
    have d := chargeReached h.tree h.ori.reverse h.cut c.inside z
    rw [missed_reverse] at d
    exact d.trans (Nat.le_succ _)
  change reachQuota D S u ≤ J.card+I.card
  unfold reachQuota
  unfold Z at r
  omega
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable [DecidableRel R] (h : Bad T B D R H N)
include h

theorem fund (edge : T.Adj o u)
    (sub : E ⊆ kids (flip D) u) (incl : ∀ z ∈ B o u, D z u → z ∈ E)
    (inside : group B u E ⊆ B o u) (sm : (B o u).card < N+1)
    {L : Finset V} (t : Tournament R U) (lu : L ⊆ U) (au : A ⊆ U)
    (al : Disjoint A L)
    (cost : e ≤ reachQuota D (B o u) u)
    (many : 2*((B o u).card - reachQuota D (B o u) u) ≤ A.card)
    (deg : ∀ z ∈ A, (B o u).card ≤ (wins R U z).card+1 ∧ e ≤ (wins R L z).card)
    (rev : ∀ z ∈ A, 2*(group B u E).card ≤ (wins (flip R) L z).card) :
    ∃ f, CopyOn D R (B o u) f ∧ (B o u).image f ⊆ U ∧ f u ∈ A ∧
      e ≤ ((B o u).image f ∩ L).card := by
  obtain ⟨J,tr,arc,sep,un,par,bc⟩ := pruneSide h edge sub incl inside
  let I := group B u E
  let Z := B o u \ J
  let C := Z \ I
  have iz : I ⊆ Z := fun _ j => mem_sdiff.mpr ⟨inside j, disjoint_left.mp sep.symm j⟩
  have ci : Disjoint C I := sdiff_disjoint
  have cz : C ⊆ Z := sdiff_subset
  have eq : C ∪ I = Z := sdiff_union_of_subset iz
  have uc : u ∈ C := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(h.cut edge).inside,un⟩,
    fun j => out h.rev u (monoG sub j)⟩
  have cc : C.card ≤ (B o u).card-reachQuota D (B o u) u := by
    unfold C Z I
    rw [card_sdiff_of_subset iz,card_sdiff_of_subset tr.1]
    change reachQuota D (B o u) u ≤ J.card+I.card at bc
    omega
  have m := card_le_card inside
  obtain ⟨f,cf,fa⟩ := h.ih.twice (by omega : C.card < N+1) (t.restrict au) (by omega)
  let Y := wins (flip R) L (f u)
  have yu : Y ⊆ wins (flip R) U (f u) := fun _ z =>
    mem_filter.mpr ⟨lu (mem_filter.mp z).1,(mem_filter.mp z).2⟩
  have yl : Y ⊆ L := filter_subset _ _
  have size : 2*I.card ≤ Y.card := rev _ (fa (mem_image_of_mem _ uc))
  obtain ⟨g,cg,gu,gf,gy,_⟩ := addFree h.rev sub cf.reverse (fa.trans au) ci t.reverse yu
    (al.symm.mono yl fa) (by omega) size (Subset.refl Y) (Nat.zero_le _)
    (by change I.card+0 ≤ Y.card;omega)
  change CopyOn _ _ (C ∪ I) g at cg
  change (C ∪ I).image g ⊆ U at gu
  rw [eq] at cg gu
  have pre : I.card ≤ (Z.image g ∩ L).card := by
    have i := (cg.restrict iz).size
    rw [←i]
    exact card_le_card (subset_inter (image_mono _ iz) (gy.trans yl))
  have ga : C.image g ⊆ A := by rwa [image_congr gf]
  obtain ⟨l,cl,lu',la,paid⟩ := saveFrom h.ori t au lu tr arc deg g cg.reverse gu cz ga
    (fun z j y d => mem_sdiff.mpr ⟨(tr.2 z j).2.2 y d,par z j y d⟩) pre (cost.trans bc)
  exact ⟨l,cl,lu',la (mem_image_of_mem _ uc),paid⟩
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable [DecidableRel R] (h : Bad T B D R H N)
include h

theorem directSide (outgoing : C ⊆ kids D u) (incoming : E ⊆ kids (flip D) u)
    (split : B o u = insert u (group B u C ∪ group B u E)) (t : Tournament R U)
    {y : V} (yu : y ∈ U) (lu : A ⊆ U)
    (wide : 2*(group B u C).card ≤ (wins R U y).card)
    (back : 2*(group B u (E)).card ≤ (wins (flip R) U y).card)
    (cost : e ≤ (group B u C).card)
    (many : (group B u C).card+e ≤ (wins R A y).card) :
    ∃ f, CopyOn D R (B o u) f ∧ (B o u).image f ⊆ U ∧ f u=y ∧
        e ≤ ((B o u).image f ∩ A).card := by
  let F := group B u C
  let I := group B u (E)
  have one : CopyOn D R {u} (fun _ => y) := by
    constructor
    · simp
    · intro i j r l d
      simp only [mem_singleton] at r l
      subst i;subst j;exact (h.ori.irr u d).elim
  have ds : Disjoint ({u} : Finset W) F := disjoint_singleton_left.mpr (fun j => out h u (monoG outgoing j))
  have di : Disjoint ({u} : Finset W) I := disjoint_singleton_left.mpr
    fun j => out h.rev u (monoG incoming j)
  have fi : Disjoint F I := (apart h u).mono (monoG outgoing) (monoG incoming)
  have sz := sizes h u
  have lt : F.card < N+1 := by have c : (group B u C).card ≤ (side D B u).card := card_le_card (monoG outgoing);unfold F;omega
  have ii : I.card ≤ (side (flip D) B u).card := card_le_card (monoG incoming)
  have dy : Disjoint (wins R U y) (({u} : Finset W).image (fun _ => y)) := by
    rw [image_singleton,disjoint_singleton_right];exact fun m => t.irrefl yu (mem_filter.mp m).2
  have sub : wins R A y ⊆ wins R U y := fun _ j => mem_filter.mpr
    ⟨lu (mem_filter.mp j).1,(mem_filter.mp j).2⟩
  obtain ⟨l,cl,ll,ly,fl,paid⟩ := addFree h (E:=C) outgoing one
    (by simpa using yu) ds t (Subset.refl (wins R U y)) dy lt wide sub cost many
  have ly' := ly u (mem_singleton_self _)
  let L := wins (flip R) U y
  have dis : Disjoint L (({u} ∪ F).image l) := by
    rw [image_union,image_singleton,disjoint_union_right,disjoint_singleton_right,ly']
    refine ⟨fun m => t.irrefl yu (mem_filter.mp m).2,Finset.disjoint_left.mpr ?_⟩
    intro z m j
    have r := (mem_filter.mp (fl j)).2
    have ne : y ≠ z := by rintro rfl;exact t.irrefl yu r
    exact (t.arc yu (mem_filter.mp m).1 ne).mp r (mem_filter.mp m).2
  have ul : L ⊆ wins (flip R) U (l u) := by rw [ly']
  change 2*I.card ≤ L.card at back
  obtain ⟨g,cg,gu,eq,_,_⟩ := addFree h.rev (E:=E) incoming cl.reverse ll
    (disjoint_union_left.mpr ⟨di,fi⟩) t.reverse ul dis
    (show I.card < N+1 by omega) back (Subset.refl _) (Nat.zero_le _) (by change I.card+0 ≤ L.card;omega)
  have same : ({u} : Finset W) ∪ F ∪ I = B o u := by
    rw [split,union_assoc,singleton_union]
  change CopyOn (flip D) (flip R) (({u} : Finset W) ∪ F ∪ I) g at cg
  change (({u} : Finset W) ∪ F ∪ I).image g ⊆ U at gu
  rw [same] at cg gu
  have fx : F.image l ⊆ (B o u).image g := by
    rw [←same,←image_congr (show ∀ z ∈ F, g z=l z from fun _ j => eq _ (mem_union_right _ j))]
    exact image_mono g (subset_union_right.trans subset_union_left)
  exact ⟨g,cg.reverse,gu,(eq _ (mem_union_left _ (mem_singleton_self _))).trans ly',
    paid.trans (card_le_card (inter_subset_inter fx (filter_subset _ _)))⟩

end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}

variable [DecidableRel R] (h : Bad T B D R H N)
include h
omit [DecidableEq W] in
theorem goodPredOut {x : V} (xh : x ∈ H) (top : (wins R H x).card = N+p)
    (mx : ∀ y ∈ H, (wins R H y).card ≤ N+p) (e d : ℕ) :
    ∃ G ⊆ wins R H x, N+p ≤ G.card+2*max (2*p+e) d+1 ∧
      ∀ y ∈ G, d ≤ (wins R H y).card ∧ e ≤ (wins (flip R) (wins (flip R) H x) y).card := by
  let L := wins (flip R) H x
  let A := wins R H x
  let G := A.filter fun y => d ≤ (wins R H y).card ∧ e ≤ (wins (flip R) L y).card
  let Z := A \ G
  have sub : G ⊆ A := filter_subset _ _
  have za : Z ⊆ A := sdiff_subset
  have ah : A ⊆ H := filter_subset _ _
  have lh : L ⊆ H := filter_subset _ _
  have dis : Disjoint A L := by
    apply Finset.disjoint_left.mpr
    intro y i j
    have ne : x ≠ y := by rintro rfl;exact h.tour.irrefl xh (mem_filter.mp i).2
    exact (h.tour.arc xh (ah i) ne).mp (mem_filter.mp i).2 (mem_filter.mp j).2
  have sz : A.card+L.card+1=2*N := (h.tour.degrees xh).trans h.host
  change A.card=N+p at top
  have bound (y) (i : y ∈ Z) : ((wins R Z y).card : ℤ) ≤ ((max (2*p+e) d:ℕ):ℤ) := by
    have yj := za i
    have yh := ah yj
    by_cases gd : d ≤ (wins R H y).card
    swap
    · have l := card_le_card (show wins R Z y ⊆ wins R H y from fun _ j =>
        mem_filter.mpr ⟨ah (za (mem_filter.mp j).1),(mem_filter.mp j).2⟩)
      omega
    have bad : (wins (flip R) L y).card < e :=
      lt_of_not_ge fun m => (mem_sdiff.mp i).2 (mem_filter.mpr ⟨yj,gd,m⟩)
    have cover : L ⊆ wins R L y ∪ wins (flip R) L y := by
      intro z hz
      have ne : y ≠ z := by rintro rfl;exact disjoint_left.mp dis yj hz
      by_cases b : R y z
      · exact mem_union_left _ (mem_filter.mpr ⟨hz,b⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hz, (h.tour.arc (lh hz) yh ne.symm).mpr b⟩)
    have l := (card_le_card cover).trans (card_union_le _ _)
    have d := win_disjoint_add (R:=R) (za.trans ah) lh (dis.mono_left za) y
    have m := mx y yh
    omega
  have ar : arcs R Z Z ≤ ∑ _ ∈ Z, ((max (2*p+e) d:ℕ):ℤ) := sum_le_sum bound
  rw [sum_const,nsmul_eq_mul] at ar
  have int := (h.tour.restrict (za.trans ah)).internal
  have sm : Z.card ≤ 2*max (2*p+e) d+1 := by
    by_contra! n
    have a : 0 < (Z.card:ℤ) := by omega
    have b : 0 < (Z.card:ℤ)-1-2*((max (2*p+e) d:ℕ):ℤ) := by omega
    nlinarith only [mul_pos a b,ar,int]
  have c : Z.card = A.card-G.card := card_sdiff_of_subset sub
  exact ⟨G,sub,by omega,fun _ i => (mem_filter.mp i).2⟩

end SumnerCut.Mixed
namespace SumnerCut
theorem thirdGap (N b p u : ℤ)
    (large : 5*b ≤ 2*N) (top : 0 ≤ u) (lt : u < p) (sm : p+2 ≤ b) :
    2*(N+u)*(p-u)+4*(b-p)*b+(b-(p-u))^2 < (N-1-u)*(N-u) := by
  have a := mul_nonneg (show 0 ≤ 2*N-5*b by omega) (show 0 ≤ 2*N+5*b-2-4*p by omega)
  have c := mul_nonneg (show 0 ≤ p by omega) (show 0 ≤ b-p-2 by omega)
  have d := mul_nonneg (show 0 ≤ b-3 by omega) (show 0 ≤ 3*b-1 by omega)
  linarith only [a,c,d,sq_nonneg (b-2*u),top,show 1 ≤ p by omega,sm]
end SumnerCut

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}

variable [DecidableRel R] (h : Bad T B D R H N)
include h

set_option maxHeartbeats 1300000 in
theorem launch (edge : T.Adj o u)
    (outgoing : C ⊆ kids D u) (incoming : E ⊆ kids (flip D) u)
    (incl : ∀ z ∈ B o u, D z u → z ∈ E)
    (split : B o u = insert u (group B u C ∪ group B u E))
    (dim : (B o u).card = (group B u C).card+(group B u E).card+1)
    (sm : (B o u).card < N+1)
    {L : Finset V} (t : Tournament R U) (lu : L ⊆ U) (au : A ⊆ U)
    (al : Disjoint A L) (en : 2*((B o u).card-1) ≤ L.card)
    (cost : e ≤ reachQuota D (B o u) u)
    (wide : e ≤ (group B u C).card)
    (many : 2*((B o u).card - reachQuota D (B o u) u) ≤ A.card)
    (deg : ∀ z ∈ A, (B o u).card ≤ (wins R U z).card+1 ∧ e ≤ (wins R L z).card ∧
      2*(group B u E).card ≤ (wins (flip R) U z).card) :
    ∃ f, CopyOn D R (B o u) f ∧ (B o u).image f ⊆ U ∧ f u ∈ A ∧
      e ≤ ((B o u).image f ∩ L).card := by
  have inside : group B u E ⊆ B o u := by
    rw [split]
    exact subset_union_right.trans (subset_insert _ _)
  by_cases good : ∀ z ∈ A, 2*(group B u E).card ≤ (wins (flip R) L z).card
  · exact fund h edge incoming incl inside sm t lu au al cost many
      (fun z j => ⟨(deg z j).1,(deg z j).2.1⟩) good
  push Not at good
  obtain ⟨y,i,d⟩ := good
  have cover : L ⊆ wins R L y ∪ wins (flip R) L y := by
    intro z j
    have ne : y ≠ z := by rintro rfl;exact disjoint_left.mp al i j
    by_cases b : R y z
    · exact mem_union_left _ (mem_filter.mpr ⟨j,b⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨j,(t.arc (lu j) (au i) ne.symm).mpr b⟩)
  have l := (card_le_card cover).trans (card_union_le _ _)
  have sub : wins R L y ⊆ wins R U y := fun _ j =>
    mem_filter.mpr ⟨lu (mem_filter.mp j).1,(mem_filter.mp j).2⟩
  have more := card_le_card sub
  obtain ⟨f,cf,fu,fy,w⟩ := directSide h outgoing incoming split t (au i) lu (by omega)
    (deg y i).2.2 wide (by omega)
  exact ⟨f,cf,fu,fy.symm ▸ i,w⟩

omit [DecidableEq W] in
theorem sites {x : V} (xh : x ∈ H) (r : ℕ) (top : (wins R H x).card=N+r)
    (mx : ∀ y ∈ H, (wins R H y).card ≤ N+r) :
    wins R H x ⊆ H.erase x ∧ wins (flip R) H x ⊆ H.erase x ∧
    (wins (flip R) H x).card+r+1=N ∧
    ∀ y ∈ wins R H x, (wins R H y).card = (wins R (H.erase x) y).card ∧
      N ≤ (wins (flip R) (H.erase x) y).card+r+2 := by
  have s := h.host
  have w : wins R H x ⊆ H.erase x := by
    intro z j
    refine mem_erase.mpr ⟨?_,(mem_filter.mp j).1⟩
    rintro rfl;exact h.tour.irrefl xh (mem_filter.mp j).2
  have d := h.tour.degrees xh
  refine ⟨w,?_,by omega,?_⟩
  · intro z j
    refine mem_erase.mpr ⟨?_,(mem_filter.mp j).1⟩
    rintro rfl;exact h.tour.irrefl xh (mem_filter.mp j).2
  intro y j
  obtain ⟨yh,xy⟩ := mem_filter.mp j
  have n := (mem_erase.mp (w j)).1
  have eq : wins R H y = wins R (H.erase x) y := by
    ext z
    simp only [wins,mem_filter,mem_erase]
    exact ⟨fun ⟨i,k⟩ => ⟨⟨by rintro rfl;exact (h.tour.arc xh yh n.symm).mp xy k,i⟩,k⟩,
      fun ⟨⟨_,i⟩,k⟩ => ⟨i,k⟩⟩
  have l := (h.tour.restrict (erase_subset x H)).degrees (w j)
  rw [card_erase_of_mem xh,←eq] at l
  have u := mx y yh
  exact ⟨congrArg card eq,by omega⟩
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable [DecidableRel R] (h : Bad T B D R H N)
include h
omit [DecidableEq W] in
theorem lowCount {r d : ℕ} (mx : ∀ y ∈ H, (wins R H y).card ≤ N+r)
    (small : 2*d ≤ N) :
    (H.filter fun y => (wins R H y).card < d).card ≤ 4*r+2 := by
  let Z := H.filter fun y => (wins R H y).card < d
  have sub : Z ⊆ H := filter_subset _ _
  have each (y) (j : y ∈ H) : 2*((wins R H y).card:ℤ) ≤
      2*((N:ℤ)+r)-(if y ∈ Z then (N:ℤ) else 0) := by
    split
    · rename_i i
      have := (mem_filter.mp i).2
      omega
    have := mx y j
    omega
  have a := sum_le_sum each
  rw [←mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,sum_on_subset sub] at a
  change 2*arcs R H H ≤ (H.card:ℤ)*(2*((N:ℤ)+r)) - (Z.card:ℤ)*N at a
  rw [h.tour.internal] at a
  have host : (H.card:ℤ) = 2*(N:ℤ) := by have := h.host;omega
  rw [host] at a
  change Z.card ≤ _
  by_contra! large
  have b := mul_pos (show 0 < (N:ℤ) by have := h.positive;omega)
    (show 0 < (Z.card:ℤ)-4*r-2 by omega)
  linarith only [a,b]

omit [DecidableEq W] in
theorem predSites {x : V} (xh : x ∈ H) {r t b f j : ℕ} (dx : (wins R H x).card=N+r)
    (du : ∀ y ∈ H, (wins R H y).card ≤ N+r)
    (ft : f < t) (small : 2*f < b) (p : t+r+2 ≤ b)
    (jj : t+r ≤ j) (jb : j+2 ≤ b)
    (room : 2*b+t+r+2 ≤ N ∨ (5*b ≤ 2*N ∧ 2*(t+r)+r+1 ≤ 2*j)) :
    ∃ G ⊆ wins R H x, 2*(b-j) ≤ G.card ∧ ∀ y ∈ G,
      2*f ≤ (wins R H y).card ∧ t ≤ (wins (flip R) (wins (flip R) H x) y).card := by
  by_cases low : 2*(b-j)+4*f+1 ≤ N+r
  · obtain ⟨G,ga,num,valid⟩ := goodPredOut h xh dx du t (2*f)
    exact ⟨G,ga,by omega,valid⟩
  obtain ⟨G,ga,num,valid⟩ := goodPred h xh dx du t
  let Z := H.filter fun y => (wins R H y).card < 2*f
  have c : Z.card ≤ 4*r+2 := lowCount h du (by omega)
  have l := le_card_sdiff Z G
  refine ⟨G \ Z,sdiff_subset.trans ga,by omega,?_⟩
  intro y i
  obtain ⟨j,no⟩ := mem_sdiff.mp i
  exact ⟨le_of_not_gt (fun d => no (mem_filter.mpr ⟨(mem_filter.mp (ga j)).1,d⟩)), valid y j⟩
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}

variable [DecidableRel R] (h : Bad T B D R H N)
include h
set_option maxHeartbeats 1900000 in
theorem payAt (a : D o u) {x : V} (xh : x ∈ H) {r t : ℕ}
    (dx : (wins R H x).card=N+r)
    (du : ∀ y ∈ H, (wins R H y).card ≤ N+r)
    (tt : t+r=p) (pos : 0 < t)
    (target : p ≤ reachQuota D (B o u) u)
    (en : t ≤ max (side D B u).card (group B u (ins D o u)).card)
    (large : 5*(B o u).card ≤ 2*N)
    (available : 2*(B o u).card+p+2 ≤ N ∨
      (2*(B o u).card+r+1 ≤ N ∧ 2*p+r+1 ≤ 2*reachQuota D (B o u) u)) :
    ∃ f, CopyOn D R (B o u) f ∧ (B o u).image f ⊆ H.erase x ∧ R x (f u) ∧
      t ≤ ((B o u).image f ∩ wins (flip R) H x).card := by
  let b := (B o u).card
  let J := reachQuota D (B o u) u
  let F := (side D B u).card
  let I := (group B u (ins D o u)).card
  let L := wins (flip R) H x
  have dim : b=F+I+1 := dims h a
  have bound : J ≤ b-2 := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge a)).inside).trans (Nat.sub_le _ _)
  change t ≤ max F I at en
  change p ≤ J at target
  change 5*b ≤ _ at large
  change 2*b+p+2 ≤ N ∨ (2*b+r+1 ≤ N ∧ 2*p+r+1 ≤ 2*J) at available
  have sm : (B o u).card < N+1 := by change b < _;omega
  have hsize := h.host
  obtain ⟨au,lu,sl,deg⟩ := sites h xh r dx du
  have sep := (h.tour.split_wins xh).1
  have card : 2*((B o u).card-1) ≤ L.card := by change 2*(b-1) ≤ _;unfold L;omega
  have e := h.ori.edge a
  have t0 := h.tour.restrict (erase_subset x H)
  by_cases maj : t ≤ F
  · by_cases direct : ∃ y ∈ wins R H x, 2*F ≤ (wins R H y).card ∧ F+t ≤ (wins R L y).card
    · obtain ⟨y,i,l,m⟩ := direct
      have d := deg y i
      obtain ⟨f,cf,fu,fy,pay⟩ := directPay h a t0 (au i) lu
        (by change 2*F ≤ _;omega) (by change 2*I ≤ _;omega)
        (e:=t) (by change t ≤ F;omega) m
      exact ⟨f,cf,fu,by rw [fy];exact (mem_filter.mp i).2,pay⟩
    push Not at direct
    let G := good R H x b t
    have ga : G ⊆ wins R H x := filter_subset _ _
    have count : 2*(b-p) ≤ G.card := by
      by_contra! low
      have bot := h.tour.crossMin xh (N:=N) (u:=r) (by omega) (by omega)
        (by intro y i;have := du y i;omega)
      have top := h.tour.count_upper xh (z:=(N:ℤ)+r) (b:=b) (t:=t) (f:=F) (g:=2*((b:ℤ)-p))
        (by omega) (by omega) (by omega) (by
          intro y i l
          have d := direct y i (by omega)
          unfold L at d
          omega) (by change (G.card:ℤ) ≤ _;omega)
      have gap := thirdGap N b p r (by omega) (by omega) (by omega) (by omega)
      rw [show (p:ℤ)-r=t by omega] at gap
      linarith only [top,bot,gap]
    obtain ⟨g,cg,gu,gr,paid⟩ := launch h e (C:=kids D u) Subset.rfl (E:=ins D o u)
      (erase_subset _ _) (fun z j d => mem_erase.mpr
        ⟨by rintro rfl;exact (h.cut e).outside j,(kid (D:=flip D)).mpr d⟩)
      (branch_split h a) (dims h a) sm t0 lu (ga.trans au) (sep.mono_left ga) card
      (e:=t) (by change t ≤ J;omega) (by change t ≤ F;omega)
      (by change 2*(b-J) ≤ _;omega) (by
        intro z i
        obtain ⟨_,wide,bal⟩ := mem_filter.mp i
        have d := deg z (ga i)
        change b ≤ _+1 ∧ _ ∧ 2*I ≤ _
        omega)
    exact ⟨g,cg,gu,(mem_filter.mp (ga gr)).2,paid⟩
  obtain ⟨G,ga,num,valid⟩ := predSites h xh dx du (b:=b) (f:=F) (t:=t) (j:=J)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have eq : B o u = insert u (group B u (ins D o u) ∪ group B u (kids D u)) := by
    rw [branch_split h a,union_comm];rfl
  have size : (B o u).card=(group B u (ins D o u)).card+(group B u (kids D u)).card+1 := by
    change b=I+F+1;omega
  obtain ⟨g,cg,gu,gr,paid⟩ := launch h.rev e (C:=ins D o u) (erase_subset _ _)
    (E:=kids D u) Subset.rfl (fun _ _ d => kid.mpr d)
    eq size sm t0.reverse lu (ga.trans au) (sep.mono_left ga) card (e:=t)
    (by rw [reachQuota_reverse];change t ≤ J;omega) (by change t ≤ I;omega)
    (by rw [reachQuota_reverse];change 2*(b-J) ≤ _;omega)
    (by
      intro z i
      have d := deg z (ga i)
      have l := valid z i
      exact ⟨by change b ≤ _+1;omega,l.2,by change 2*F ≤ (wins R (H.erase x) z).card;omega⟩)
  exact ⟨g,cg.reverse,gu,(mem_filter.mp (ga gr)).2,paid⟩
set_option maxHeartbeats 1900000 in
theorem smallPayment (a : D o u) {x : V} (xh : x ∈ H) {r t : ℕ}
    (dx : (wins R H x).card=N+r)
    (du : ∀ y ∈ H, (wins R H y).card ≤ N+r)
    (tt : t+r=p) (pos : 0 < t)
    (target : p ≤ reachQuota D (B o u) u)
    (en : t ≤ max (side D B u).card (group B u (ins D o u)).card)
    (large : 5*(B o u).card ≤ 2*N)
    (available : 2*(B o u).card+p+2 ≤ N) :
    ∃ f, CopyOn D R (B o u) f ∧ (B o u).image f ⊆ H.erase x ∧ R x (f u) ∧
      t ≤ ((B o u).image f ∩ wins (flip R) H x).card :=
  payAt h a xh dx du tt pos target en large (Or.inl available)
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable (h : Bad T B D R H N)
include h
variable [DecidableRel R]

theorem forestFinish (src : ∀ z, ¬D z o)
    (sub : C ⊆ kids D o) (se : E ⊆ kids D o) (part : C ∪ E = kids D o) (ds : Disjoint C E)
    (qi : Quota (N+1) D R (group B o E) E p)
    {x : V} (xh : x ∈ H) (cf : CopyOn D R (group B o C) f)
    (fu : (group B o C).image f ⊆ H.erase x) (root : C.image f ⊆ wins R H x)
    (pay : N+p ≤ (wins R H x).card+((group B o C).image f ∩ wins (flip R) H x).card) :
    False := by
  have one : CopyOn D R {o} (fun _ => x) := by
    constructor
    · simp
    · intro i j r l d
      simp only [mem_singleton] at r l
      subst i;subst j;exact (h.ori.irr o d).elim
  have no : o ∉ group B o C := fun m => out h o (monoG sub m)
  obtain ⟨g,cg,gx,gf⟩ := put h sub one (disjoint_singleton_left.mpr no) cf
    (by rw [image_singleton,disjoint_singleton_left];exact fun m => (mem_erase.mp (fu m)).1 rfl) root
  let Z := ({o} : Finset W) ∪ group B o C
  have oz : o ∈ Z := mem_union_left _ (mem_singleton_self _)
  have gu : Z.image g ⊆ H := by
    unfold Z;rw [image_union,image_congr gx,image_congr gf,image_singleton]
    exact union_subset (singleton_subset_iff.mpr xh) (fu.trans (erase_subset _ _))
  have dis : Disjoint Z (group B o E) := disjoint_union_left.mpr
    ⟨disjoint_singleton_left.mpr fun m => out h o (monoG se m),
      group_disjoint h.tree h.cut (fun y j => adj h y (sub j)) (fun y j => adj h y (se j)) ds⟩
  have all : Z ∪ group B o E = univ := by
    unfold Z
    rw [union_assoc,←group_union,part,singleton_union]
    have t := whole h o
    rw [sinkSide (D:=flip D) (fun z => src z),union_empty] at t
    exact t
  have ord := congrArg card all
  rw [card_union_of_disjoint dis,card_univ,h.order] at ord
  have zc : Z.card = (group B o C).card+1 := by unfold Z;rw [singleton_union,card_insert_of_notMem no]
  have bound : (group B o E).card+p ≤ (wins R H (g o) \ Z.image g).card := by
    rw [gx o (mem_singleton_self _)]
    let L := (group B o C).image f
    have dis : Disjoint (wins R H x) (wins (flip R) H x) := by
      apply Finset.disjoint_left.mpr
      intro y hy j
      have ne : x ≠ y := by rintro rfl;exact h.tour.irrefl xh (mem_filter.mp hy).2
      exact (h.tour.arc xh (mem_filter.mp hy).1 ne).mp (mem_filter.mp hy).2 (mem_filter.mp j).2
    have co := card_le_card (show (L ∩ wins R H x) ∪ (L ∩ wins (flip R) H x) ⊆ L from
      union_subset inter_subset_left inter_subset_left)
    rw [card_union_of_disjoint (dis.mono inter_subset_right inter_subset_right)] at co
    have id : L.card = (group B o C).card := cf.size
    change _ ≤ _+(L ∩ wins (flip R) H x).card at pay
    have w := card_sdiff_add_card_inter (wins R H x) L
    rw [inter_comm] at w
    unfold Z;rw [image_union,image_congr gx,image_congr gf,image_singleton,singleton_union]
    have tr : wins R H x \ L ⊆ wins R H x \ insert x L := by
      intro y m
      obtain ⟨i,j⟩ := mem_sdiff.mp m
      exact mem_sdiff.mpr ⟨i,fun e => (mem_insert.mp e).elim
        (fun eq => h.tour.irrefl xh (eq ▸ (mem_filter.mp i).2)) j⟩
    exact le_trans (by omega) (card_le_card tr)
  obtain ⟨l,cl,lu,_⟩ := plantGroup (E:=E) h se oz cg gu dis h.tour qi
    (by have := h.host;omega) bound
  rw [all] at cl lu
  exact h.miss ⟨l,cl,lu⟩

theorem pairFinish (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (qi : Quota (N+1) D R (group B o (rest D o v u)) (rest D o v u) p)
    {x : V} (xh : x ∈ H) {g : W → V}
    (cf : CopyOn D R (B o v) f) (fu : (B o v).image f ⊆ H.erase x) (rf : R x (f v))
    (cg : CopyOn D R (B o u) g) (gu : (B o u).image g ⊆ H.erase x \ (B o v).image f)
    (rg : R x (g u))
    (pay : N+p ≤ (wins R H x).card+((B o v).image f ∩ wins (flip R) H x).card+
       ((B o u).image g ∩ (wins (flip R) H x \ (B o v).image f)).card) : False := by
  have vu := kid.mpr av
  have uu := kid.mpr a
  have one : ∀ y ∈ ({v} : Finset W), T.Adj o y := by simpa using h.ori.edge av
  have two : ∀ y ∈ ({u} : Finset W), T.Adj o y := by simpa using h.ori.edge a
  have ds : Disjoint ({v} : Finset W) {u} := by simp [ne.symm]
  have dis := group_disjoint h.tree h.cut one two ds
  have link := group_unlinked h.tree h.cut one h.ori two ds
  rw [group_single,group_single] at dis link
  have host : Disjoint ((B o v).image f) ((B o u).image g) :=
    Finset.disjoint_left.mpr fun _ i j => (mem_sdiff.mp (gu j)).2 i
  obtain ⟨l,cl,lf,lg⟩ := cf.glue cg dis host (fun _ i _ j =>
    ⟨fun d => (link i j).1 d |>.elim,fun d => (link i j).2 d |>.elim⟩)
  have eq : group B o ({v} ∪ {u}) = B o v ∪ B o u := by rw [group_union,group_single,group_single]
  have im : (group B o ({v} ∪ {u})).image l = (B o v).image f ∪ (B o u).image g := by
    rw [eq,image_union,image_congr lf,image_congr lg]
  have roots : ({v} ∪ {u} : Finset W).image l ⊆ wins R H x := by
    have v0 := (h.cut (h.ori.edge av)).inside
    have u0 := (h.cut (h.ori.edge a)).inside
    rw [image_union,image_singleton,image_singleton,lf _ v0,lg _ u0]
    exact union_subset (singleton_subset_iff.mpr (mem_filter.mpr
      ⟨(mem_erase.mp (fu (mem_image_of_mem _ v0))).2,rf⟩)) (singleton_subset_iff.mpr
        (mem_filter.mpr ⟨(mem_erase.mp (mem_sdiff.mp (gu (mem_image_of_mem _ u0))).1).2,rg⟩))
  apply forestFinish h src (union_subset (singleton_subset_iff.mpr vu) (singleton_subset_iff.mpr uu))
    ((erase_subset _ _).trans (erase_subset _ _)) _ _ qi xh (f:=l) (by rwa [eq])
    (by rw [im]; exact union_subset fu (gu.trans sdiff_subset)) roots
  · rw [im,union_inter_distrib_right,card_union_of_disjoint (host.mono inter_subset_left inter_subset_left)]
    have le := card_le_card (inter_subset_inter (Subset.refl ((B o u).image g))
      (show wins (flip R) H x \ (B o v).image f ⊆ wins (flip R) H x from sdiff_subset))
    omega
  · rw [union_assoc,singleton_union,singleton_union,insert_erase (mem_erase.mpr ⟨ne,uu⟩),insert_erase vu]
  · simp
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
omit [Fintype W] [DecidableEq W] in
theorem freeSite [DecidableRel R] (t : Tournament R U) (sub : A ⊆ U)
    (many : 2*p+1 ≤ U.card+2*A.card) (pos : 0 < A.card)
    (mx : ∀ y ∈ U, (wins R U y).card ≤ p) (cap : U.card ≤ 2*p+1) :
    ∃ y ∈ A, U.card ≤ (wins R U y).card+p+1+(U.card-2*A.card) ∧
      U.card ≤ (wins (flip R) U y).card+p+1 := by
  by_contra! bad
  have each (y) (j : y ∈ U) : ((wins R U y).card : ℤ) ≤
      (p:ℤ) - (if y ∈ A then (2*(p:ℤ)+2-U.card+(↑(U.card-2*A.card):ℤ)) else 0) := by
    have d := mx y j
    split
    · rename_i i
      have e := t.degrees j
      by_cases ok : U.card ≤ (wins R U y).card+p+1+(U.card-2*A.card)
      · have := bad y i ok
        omega
      omega
    omega
  have l := sum_le_sum each
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_on_subset sub] at l
  change arcs R U U ≤ (U.card:ℤ)*p - (A.card:ℤ)*(2*(p:ℤ)+2-U.card+(↑(U.card-2*A.card):ℤ)) at l
  have z : 0 < (A.card:ℤ) := by omega
  by_cases more : U.card ≤ 2*A.card
  · have prod := mul_nonneg (show 0 ≤ 2*(A.card:ℤ)-U.card by omega)
      (show 0 ≤ 2*(p:ℤ)+1-U.card by omega)
    rw [Nat.sub_eq_zero_of_le more, Nat.cast_zero] at l
    linarith only [t.internal,l,prod,z]
  have prod := mul_nonneg (show 0 ≤ (U.card:ℤ)-2*A.card by omega)
    (show 0 ≤ 2*(A.card:ℤ)-(2*(p:ℤ)+1-U.card) by omega)
  rw [show (↑(U.card-2*A.card):ℤ)=(U.card:ℤ)-2*A.card by omega] at l
  linarith only [t.internal,l,prod,z]

variable [DecidableRel R] (h : Bad T B D R H N)
include h

theorem followPay (a : D o u) (t : Tournament R U)
    {L : Finset V} (lu : L ⊆ U) {y : V} (yu : y ∈ U) (no : y ∉ L)
    (size : (B o u).card-1+2*e ≤ L.card)
    (co : e ≤ (side D B u).card) (ci : e ≤ (group B u (ins D o u)).card)
    (do' : 2*(side D B u).card ≤ (wins R U y).card)
    (di : 2*(group B u (ins D o u)).card ≤ (wins (flip R) U y).card) :
    ∃ f, CopyOn D R (B o u) f ∧ (B o u).image f ⊆ U ∧ f u=y ∧
      e ≤ ((B o u).image f ∩ L).card := by
  by_cases enough : (side D B u).card+e ≤ (wins R L y).card
  · exact directPay h a t yu lu do' di co enough
  have cover : L ⊆ wins R L y ∪ wins (flip R) L y := by
    intro z j
    have ne : y ≠ z := by rintro rfl;exact no j
    by_cases b : R y z
    · exact mem_union_left _ (mem_filter.mpr ⟨j,b⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨j,(t.arc (lu j) yu ne.symm).mpr b⟩)
  have l := (card_le_card cover).trans (card_union_le _ _)
  have d := dims h a
  have eq : B o u = insert u (group B u (ins D o u) ∪ group B u (kids D u)) := by
    rw [branch_split h a,union_comm];rfl
  obtain ⟨g,cg,gu,gy,pay⟩ := directSide h.rev (C:=ins D o u) (erase_subset _ _)
    (E:=kids D u) Subset.rfl eq t.reverse yu lu di do' ci (by omega)
  exact ⟨g,cg.reverse,gu,gy,pay⟩
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
noncomputable def fanMax (D : W → W → Prop) (B : W → W → Finset W) (o u : W) : ℕ :=
  max (side D B u).card (group B u (ins D o u)).card

variable [DecidableRel R] (h : Bad T B D R H N)
include h

set_option maxHeartbeats 1800000 in
theorem secondPay (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    {x : V} (xh : x ∈ H) {r : ℕ} (dx : (wins R H x).card=N+r)
    (du : ∀ y ∈ H, (wins R H y).card ≤ N+r)
    (qi : Quota (N+1) D R (group B o (rest D o v u)) (rest D o v u) p)
    (pr : r < p)
    (bs : p+2 ≤ (B o v).card) (ks : p+2 ≤ (B o u).card)
    (st : p+2 ≤ (group B o (rest D o v u)).card)
    (bal : fanMax D B o u + r < p)
    (cf : CopyOn D R (B o v) f) (fu : (B o v).image f ⊆ H.erase x) (rf : R x (f v))
    (half : 2*(B o v).card ≤ N+1)
    (paid : (fanMax D B o v ≤ ((B o v).image f ∩ wins (flip R) H x).card ∧
      fanMax D B o u ≤ fanMax D B o v) ∨
      2*p ≤ 2*((B o v).image f ∩ wins (flip R) H x).card+3*r) : False := by
  let b := (B o v).card
  let k := (B o u).card
  let s := (group B o (rest D o v u)).card
  let L := wins (flip R) H x
  let Z := (B o v).image f
  let w := (Z ∩ L).card
  let A := wins R H x \ Z
  let U := H.erase x \ Z
  have n : N=b+k+s := one_drop h src av a ne
  change p+2 ≤ b at bs
  change p+2 ≤ k at ks
  change p+2 ≤ s at st
  change 2*b ≤ _ at half
  change (fanMax D B o v ≤ w ∧ fanMax D B o u ≤ fanMax D B o v) ∨ 2*p ≤ 2*w+3*r at paid
  have zv : Z.card=b := cf.size
  have wc : w ≤ b := (card_le_card (show Z ∩ L ⊆ Z from inter_subset_left)).trans zv.le
  have dim := dims h av
  have dim' := dims h a
  change b=_ at dim
  change k=_ at dim'
  unfold fanMax at paid bal
  have sh : U.card+b+1=2*N := by
    have l : U.card=(H.erase x).card-Z.card := card_sdiff_of_subset fu
    have d := card_le_card fu
    rw [card_erase_of_mem xh,h.host] at l d
    unfold Z at zv
    unfold Z at l
    omega
  have hh : N+r+w ≤ A.card+b := by
    have co := card_le_card (show (Z ∩ wins R H x) ∪ (Z ∩ L) ⊆ Z from
      union_subset inter_subset_left inter_subset_left)
    rw [card_union_of_disjoint ((h.tour.split_wins xh).1.mono inter_subset_right inter_subset_right)] at co
    have j : A.card + (Z ∩ wins R H x).card = (wins R H x).card := by
      rw [inter_comm];exact card_sdiff_add_card_inter _ _
    unfold w L
    omega
  obtain ⟨wu,lu,lc,_⟩ := sites h xh r dx du
  change L ⊆ H.erase x at lu
  have sub : U ⊆ H := sdiff_subset.trans (erase_subset _ _)
  have au : A ⊆ U := sdiff_subset_sdiff wu Subset.rfl
  have top (y) (j : y ∈ U) : (wins R U y).card ≤ N+r := by
    apply le_trans _ (du y (sub j))
    exact card_le_card (filter_subset_filter _ sub)
  have t := h.tour.restrict sub
  obtain ⟨y,ya,wide,back⟩ := freeSite t au (by omega) (by omega) top (by omega)
  have ly : y ∉ L \ Z := fun j => disjoint_left.mp (h.tour.split_wins xh).1
    (mem_sdiff.mp ya).1 (mem_sdiff.mp j).1
  have count : (L \ Z).card + w + r+1=N := by
    unfold w
    rw [inter_comm,card_sdiff_add_card_inter]
    exact lc
  obtain ⟨g,cg,gu,gy,pay⟩ := followPay h a t (sdiff_subset_sdiff lu Subset.rfl) (au ya) ly
    (e:=p-r-w) (by change k-1+_ ≤ _;omega) (by omega) (by omega) (by omega) (by omega)
  apply pairFinish h src av a ne qi xh cf fu rf cg gu (by rw [gy];exact (mem_filter.mp (mem_sdiff.mp ya).1).2)
  change N+p ≤ _+w+((B o u).image g ∩ (L \ Z)).card
  omega
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable [DecidableRel R] (h : Bad T B D R H N)
include h

theorem orderedTwin (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (cost : p ≤ reachQuota D (B o v) v) (pos : 0 < p)
    (ks : p+2 ≤ (B o u).card) (halfOther : 2*(B o u).card ≤ N+1)
    (st : p+2 ≤ (group B o (rest D o v u)).card)
    (large : 5*(B o v).card ≤ 2*N)
    (room : 2*(B o v).card+p+2 ≤ N)
    (order : fanMax D B o u ≤ fanMax D B o v)
    (qi : Quota (N+1) D R (group B o (rest D o v u)) (rest D o v u) p)
    (last : reachQuota D (B o u) u ≤ (group B o (rest D o v u)).card + p) : False := by
  have n := one_drop h src av a ne
  have bound := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge av)).inside).trans (Nat.sub_le _ _)
  have bs : p+2 ≤ (B o v).card := by omega
  have q := singleFirst h a ne halfOther qi
  rw [max_eq_right (Nat.sub_le_iff_le_add.mpr (by omega))] at q
  obtain ⟨z,zh,dz⟩ := largeScore h
  obtain ⟨x,xh,mx⟩ := exists_max_image H (fun l => (wins R H l).card) ⟨z,zh⟩
  have sc := dz.trans (mx z zh)
  let r := (wins R H x).card-N
  have dx : (wins R H x).card=N+r := by unfold r;omega
  have du : ∀ y ∈ H, (wins R H y).card ≤ N+r := fun y i => (mx y i).trans dx.le
  have lp := quotaFloor h src av (by omega) xh dx q
  let t := min (p-r) (fanMax D B o v)
  have c : 0 < fanMax D B o v := by have := dims h av;unfold fanMax;omega
  have paid : t ≤ fanMax D B o v := min_le_right _ _
  obtain ⟨f,cf,fu,rf,pay⟩ := smallPayment h av xh dx du (t:=t) rfl
    (by unfold t;omega) (by unfold t;omega) paid large (by unfold t;omega)
  by_cases ok : p ≤ r+t
  · exact paidFinish h src av q xh cf fu rf (by omega)
  exact secondPay h src av a ne xh dx du qi lp bs ks st
    (by unfold t at ok;omega) cf fu rf (by omega) (Or.inl ⟨by unfold t at *;omega,order⟩)

theorem excludeTwins (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (pos : 0 < p)
    (cv : p ≤ reachQuota D (B o v) v) (cu : p ≤ reachQuota D (B o u) u)
    (st : p+2 ≤ (group B o (rest D o v u)).card)
    (lv : 5*(B o v).card ≤ 2*N) (lu : 5*(B o u).card ≤ 2*N)
    (rv : 2*(B o v).card+p+2 ≤ N) (ru : 2*(B o u).card+p+2 ≤ N)
    (qi : Quota (N+1) D R (group B o (rest D o v u)) (rest D o v u) p)
    (lastV : reachQuota D (B o v) v ≤ (group B o (rest D o v u)).card + p)
    (lastU : reachQuota D (B o u) u ≤ (group B o (rest D o v u)).card + p) : False := by
  have bv := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge av)).inside).trans (Nat.sub_le _ _)
  have bu := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge a)).inside).trans (Nat.sub_le _ _)
  rcases le_total (fanMax D B o u) (fanMax D B o v) with d|d
  · exact orderedTwin h src av a ne cv pos (by omega) (by omega) st lv rv d qi lastU
  have eqr : rest D o u v = rest D o v u := by unfold rest;rw [erase_right_comm]
  exact orderedTwin h src a av ne.symm cu pos (by omega) (by omega) (by rw [eqr];exact st) lu ru d
    (by rw [eqr];exact qi) (by rw [eqr];exact lastV)

theorem thirdQuota (src : ∀ z, ¬D z o) (cent : Centroid T B o)
    (av : D o v) (a : D o u) (ne : u ≠ v)
    (mv : ∀ y ∈ kids D o, reachQuota D (B o y) y ≤ reachQuota D (B o v) v)
    (mu : ∀ y ∈ (kids D o).erase v, reachQuota D (B o y) y ≤ reachQuota D (B o u) u) :
    N < 3*(B o v).card ∨ N < 3*(B o u).card := by
  by_contra! bound
  obtain ⟨x,j,l⟩ := largeScore h
  obtain ⟨y,m,i⟩ := another h src cent av j (p:=(wins R H x).card-N) (by omega)
  have p := (i.trans_le (mu y m))
  have d := mv u (kid.mpr a)
  have bv := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge av)).inside).trans (Nat.sub_le _ _)
  have bu := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge a)).inside).trans (Nat.sub_le _ _)
  have n := one_drop h src av a ne
  have qi : Quota (N+1) D R (group B o (rest D o v u)) (rest D o v u)
      (reachQuota D (B o u) u) :=
    quotaGroup h cent ((erase_subset _ _).trans (erase_subset _ _))
      (fun z j => mu z (mem_erase.mp j).2)
  exact excludeTwins h src av a ne (by omega) d le_rfl (by omega) (by omega) (by omega)
    (by omega) (by omega) qi (by omega) (by omega)
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable [DecidableRel R] (h : Bad T B D R H N)
include h

set_option maxHeartbeats 1800000 in
theorem forcedQuota (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (major : (B o u).card ≤ (B o v).card) (half : 2*(B o v).card ≤ N+1)
    {x : V} (xh : x ∈ H) {r : ℕ} (dx : (wins R H x).card=N+r)
    (du : ∀ y ∈ H, (wins R H y).card ≤ N+r)
    (lo : 3 ≤ (B o u).card)
    (upper : (B o u).card ≤ 2*(group B o (rest D o v u)).card)
    (le : q ≤ reachQuota D (B o u) u)
    (cap : q+2 ≤ (group B o (rest D o v u)).card)
    (diff : reachQuota D (B o u) u ≤ (group B o (rest D o v u)).card+q)
    (qt : Quota (N+1) D R (group B o (rest D o v u)) (rest D o v u) q) :
    fanMax D B o u+r < q ∧ reachQuota D (B o v) v ≤ (group B o (rest D o v u)).card+q := by
  let s := (group B o (rest D o v u)).card
  let X := reachQuota D (B o v) v
  let M := (B o v).card
  let K := (B o u).card
  have n : N=M+K+s := one_drop h src av a ne
  have half' : 2*(B o u).card ≤ N+1 := by omega
  have l := singleFirst h a ne half' qt
  rw [max_eq_right (Nat.sub_le_iff_le_add.mpr (by omega))] at l
  have pr := quotaFloor h src av half xh dx l
  have lim : 2*X+1 < M+2*q := branchLimit h src av half l
  change q+2 ≤ s at cap
  change K ≤ M at major
  change 2*M ≤ _ at half
  change K ≤ 2*s at upper
  have lx : X ≤ s+q := by
    by_contra! huge
    have sv : ∀ z, ¬D v z := fun z d =>
      mixedSourceWide h src av a ne lo major half (by change 2*s ≤ M;omega)
        (by change s ≤ K;omega) ⟨z,d⟩
    have bad := sinkLimit h src av sv half xh dx du l (by change 0 < X;omega)
    change q > X+r+1 ∨ N+2*X+1 < 2*M+r+2*q at bad
    omega
  refine ⟨?_,lx⟩
  by_contra! enough
  have eqr : rest D o u v = rest D o v u := by unfold rest;rw [erase_right_comm]
  have m := singleFirst h av ne.symm half (q:=q) (by rw [eqr];exact qt)
  rw [eqr,max_eq_right (show reachQuota D (B o v) v - (group B o (rest D o v u)).card ≤ q by
    change X-s ≤ q;omega)] at m
  obtain ⟨f,cf,fu,rf,pay⟩ := smallPayment h a xh dx du (t:=q-r) (by omega) (by omega) le
    (by change q-r ≤ fanMax D B o u;omega) (by change 5*K ≤ _;omega) (by change 2*K+_+_ ≤ _;omega)
  exact paidFinish h src a m xh cf fu rf (by omega)

set_option maxHeartbeats 1300000 in
theorem forcedThird (src : ∀ z, ¬D z o) (cent : Centroid T B o)
    (av : D o v) (a : D o u) (ne : u ≠ v)
    (major : (B o u).card ≤ (B o v).card)
    (great : ∀ y ∈ (kids D o).erase v, reachQuota D (B o y) y ≤ reachQuota D (B o u) u)
    {x : V} (xh : x ∈ H) {r : ℕ} (dx : (wins R H x).card=N+r)
    (du : ∀ y ∈ H, (wins R H y).card ≤ N+r) :
    ∃ z ∈ rest D o v u, fanMax D B o u + r < reachQuota D (B o z) z := by
  let s := (group B o (rest D o v u)).card
  let b := (B o u).card
  let Y := reachQuota D (B o u) u
  have half := cent (h.ori.edge av)
  rw [h.order] at half
  have qi := quotaGroup h cent (erase_subset _ _) great
  have l : r < Y := quotaFloor h src av half xh dx qi
  have c : Y ≤ b-2 := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge a)).inside).trans (Nat.sub_le _ _)
  have lo : 3 ≤ b := by omega
  have upper : b ≤ 2*s := by
    by_contra! large
    exact excludeConcentrated h src av a ne lo major half large
  have d : b ≤ 2*fanMax D B o u + 1 := by
    have dim : b=_ := dims h a
    unfold fanMax
    omega
  let q := min (min Y (s-2)) (fanMax D B o u+r)
  have sl : 3 ≤ s := by
    obtain ⟨_,_,_,b',_,_⟩ := priorityQuota h src cent av a ne major great
    by_contra! small
    change _+2 ≤ s at b'
    omega
  by_contra! few
  have sub : rest D o v u ⊆ kids D o := (erase_subset _ _).trans (erase_subset _ _)
  have qr : Quota (N+1) D R (group B o (rest D o v u)) (rest D o v u) q := by
    apply quotaGroup h cent sub
    intro z j
    have e : reachQuota D (B o z) z ≤ Y := great z (mem_erase.mp j).2
    have f : (B o z).card ≤ s := card_le_card (subset_branch j)
    have b0 := (quota_bound h.tree h.ori h.cut (h.cut (adj h z (sub j))).inside).trans (Nat.sub_le _ _)
    have g := few z j
    unfold q;omega
  have v' := forcedQuota h src av a ne major half xh dx du lo upper
    (by change q ≤ Y;unfold q;omega) (by change q+2 ≤ s;unfold q;omega)
    (by change Y ≤ s+q;unfold q;omega) qr
  exact (not_lt_of_ge (min_le_right _ _)) v'.1
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable [DecidableRel R] (h : Bad T B D R H N)
include h
omit [DecidableRel R] in
theorem leading (a : D o u) (inside : u ∈ E) (sub : E ⊆ kids D o)
    (half : 2*(B o u).card ≤ N+1)
    (qr : Quota (N+1) D R (group B o (E.erase u)) (E.erase u) q)
    (less : reachQuota D (B o u) u ≤ (group B o (E.erase u)).card+q) :
    Quota (N+1) D R (group B o E) E q := by
  have one : ∀ x ∈ ({u} : Finset W), T.Adj o x := by simpa using h.ori.edge a
  have more := fun x (m : x ∈ E.erase u) => adj h x (sub (mem_erase.mp m).2)
  have sep : Disjoint ({u} : Finset W) (E.erase u) := by simp
  have link := group_unlinked h.tree h.cut one h.ori more sep
  have ds := group_disjoint h.tree h.cut one more sep
  rw [group_single] at ds link
  have base := (h.cut (h.ori.edge a)).inside
  have l := marked_root_quota h.tree h.ori h.ih base half
  have q1 := l.append qr (singleton_subset_iff.mpr base) (group_roots h.cut more) ds link
  rw [singleton_union,←group_insert,insert_erase inside,max_eq_right
    (Nat.sub_le_iff_le_add.mpr (by omega))] at q1
  exact q1

omit [DecidableRel R] in
theorem trimSize (a : D o u) (inside : u ∈ E) (sub : E ⊆ kids D o) :
    (group B o E).card=(B o u).card+(group B o (E.erase u)).card := by
  have one : ∀ x ∈ ({u} : Finset W), T.Adj o x := by simpa using h.ori.edge a
  have more := fun x (m : x ∈ E.erase u) => adj h x (sub (mem_erase.mp m).2)
  have sep : Disjoint ({u} : Finset W) (E.erase u) := by simp
  have ds := group_disjoint h.tree h.cut one more sep
  rw [group_single] at ds
  conv_lhs => rw [←insert_erase inside,group_insert,card_union_of_disjoint ds]

set_option maxHeartbeats 1400000 in
theorem pressure (src : ∀ z, ¬D z o) (cent : Centroid T B o)
    (av : D o v) (a : D o u) (ne : u ≠ v) (zw : w ∈ rest D o v u)
    (mv : ∀ y ∈ kids D o, (B o y).card ≤ (B o v).card)
    (great : ∀ y ∈ (kids D o).erase v, reachQuota D (B o y) y ≤ reachQuota D (B o u) u)
    (next : ∀ y ∈ rest D o v u, reachQuota D (B o y) y ≤ reachQuota D (B o w) w)
    (pos : 0 < reachQuota D (B o w) w) :
    (group B o ((rest D o v u).erase w)).card + reachQuota D (B o w) w < reachQuota D (B o v) v := by
  by_contra! cheap
  let q := reachQuota D (B o w) w
  let E := rest D o u w
  obtain ⟨wu,wm⟩ := mem_erase.mp zw
  obtain ⟨wv,wk⟩ := mem_erase.mp wm
  have aw := kid.mp wk
  have sub : E ⊆ kids D o := (erase_subset _ _).trans (erase_subset _ _)
  have ve : v ∈ E := mem_erase.mpr ⟨wv.symm,mem_erase.mpr ⟨ne.symm,kid.mpr av⟩⟩
  have eq : E.erase v = (rest D o v u).erase w := by
    unfold E rest
    ext z; simp only [mem_erase]; tauto
  have half := cent (h.ori.edge av)
  rw [h.order] at half
  have qt : Quota (N+1) D R (group B o (E.erase v)) (E.erase v) q := by
    rw [eq]
    exact quotaGroup h cent ((erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _)))
      (fun y j => next y (mem_erase.mp j).2)
  have qi := leading h av ve sub half qt (by rw [eq];exact cheap)
  have n := one_drop h src a aw wu
  have sz := trimSize h av ve sub
  have vu := mv u (kid.mpr a)
  have vw := mv w wk
  have cu := great w wm
  have bu := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge a)).inside).trans (Nat.sub_le _ _)
  have bw := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge aw)).inside).trans (Nat.sub_le _ _)
  have ub : (B o u).card ≤ 2*(group B o (rest D o v u)).card := by
    by_contra! no
    exact excludeConcentrated h src av a ne (by omega) vu half no
  have wb : (B o w).card ≤ 2*(group B o (rest D o v w)).card := by
    by_contra! no
    exact excludeConcentrated h src av aw wv (by omega) vw half no
  have n1 := one_drop h src av a ne
  have n2 := one_drop h src av aw wv
  unfold E at sz qi
  unfold q at qi
  exact excludeTwins h src a aw wu pos cu le_rfl (by omega) (by omega) (by omega)
    (by omega) (by omega) qi (by omega) (by omega)
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}

variable [DecidableRel R] (h : Bad T B D R H N)
include h

set_option maxHeartbeats 2000000 in
theorem twoFifths (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (major : (B o u).card ≤ (B o v).card) (half : 2*(B o v).card ≤ N+1)
    {x : V} (xh : x ∈ H) {r : ℕ} (dx : (wins R H x).card=N+r)
    (du : ∀ y ∈ H, (wins R H y).card ≤ N+r)
    (qi : Quota (N+1) D R (group B o (rest D o v u)) (rest D o v u) q)
    (st : q+2 ≤ (group B o (rest D o v u)).card)
    (cx : q < reachQuota D (B o v) v) (cy : q ≤ reachQuota D (B o u) u)
    (bal : fanMax D B o u+r < q) :
    2*N < 5*(B o v).card := by
  by_contra! size
  let M := (B o v).card
  let b := (B o u).card
  let s := (group B o (rest D o v u)).card
  let DX := fanMax D B o v
  let DY := fanMax D B o u
  have n : N=M+b+s := one_drop h src av a ne
  have d : M ≤ 2*DX+1 := by have c : M=_ := dims h av;unfold DX fanMax;omega
  have e : b ≤ 2*DY+1 := by have c : b=_ := dims h a;unfold DY fanMax;omega
  have bound : reachQuota D (B o u) u ≤ b-2 :=
    (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge a)).inside).trans (Nat.sub_le _ _)
  change 5*M ≤ _ at size
  change q+2 ≤ s at st
  change b ≤ M at major
  change DY+r < q at bal
  have ks : q+2 ≤ b := by omega
  have bs : q+2 ≤ M := by omega
  by_cases order : DY ≤ DX
  · let t := min DX (q-r-r/2)
    have high : t ≤ fanMax D B o v := min_le_left _ _
    have c : 0 < t := by unfold t;omega
    have pay : 2*(t+r)+r+1 ≤ 2*reachQuota D (B o v) v := by unfold t;omega
    obtain ⟨f,cf,fu,rf,paid⟩ := payAt h av xh dx du (t:=t) rfl c (by omega) high size
      (Or.inr ⟨by change 2*M+_+_ ≤ _;omega,pay⟩)
    apply secondPay h src av a ne xh dx du qi (by omega) bs ks st bal cf fu rf half
    change (DX ≤ _ ∧ DY ≤ DX) ∨ _
    unfold t at paid
    omega
  have eqr : rest D o u v = rest D o v u := by unfold rest;rw [erase_right_comm]
  have hi : 2*(B o u).card ≤ N+1 := by change 2*b ≤ _;omega
  obtain ⟨f,cf,fu,rf,paid⟩ := smallPayment h a xh dx du (t:=DY) rfl (by omega) (by omega)
    le_rfl (by change 5*b ≤ _;omega) (by change 2*b+_+_ ≤ _;omega)
  exact secondPay h src a av ne.symm xh dx du (p:=q) (by rw [eqr];exact qi) (by omega)
    ks bs (by rw [eqr];exact st) (by change DX+_ < _;omega) cf fu rf hi
    (Or.inl ⟨paid,le_of_not_ge order⟩)
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable [DecidableRel R] (h : Bad T B D R H N)
include h

set_option maxHeartbeats 1800000 in
theorem reducedTarget (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (major : (B o u).card ≤ (B o v).card) (half : 2*(B o v).card ≤ N+1)
    {x : V} (xh : x ∈ H) {r : ℕ} (dx : (wins R H x).card=N+r)
    (du : ∀ y ∈ H, (wins R H y).card ≤ N+r)
    (qi : Quota (N+1) D R (group B o (rest D o v u)) (rest D o v u) q)
    (st : q+2 ≤ (group B o (rest D o v u)).card)
    (cy : q ≤ reachQuota D (B o u) u)
    (bal : fanMax D B o u+r < q) :
    ∀ f, CopyOn D R (B o v) f → (B o v).image f ⊆ H.erase x → R x (f v) →
      ((B o v).image f ∩ wins (flip R) H x).card < q-r-r/2 := by
  have bound := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge a)).inside).trans (Nat.sub_le _ _)
  intro f cf fu rf
  by_contra! ok
  exact secondPay h src av a ne xh dx du qi (by omega) (by omega) (by omega) st bal cf fu rf half
    (Or.inr (by omega))

set_option maxHeartbeats 1300000 in
theorem heavyMixed (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (major : (B o u).card ≤ (B o v).card) (half : 2*(B o v).card ≤ N+1)
    {x : V} (xh : x ∈ H) {r : ℕ} (dx : (wins R H x).card=N+r)
    (du : ∀ y ∈ H, (wins R H y).card ≤ N+r)
    (qi : Quota (N+1) D R (group B o (rest D o v u)) (rest D o v u) q)
    (st : q+2 ≤ (group B o (rest D o v u)).card)
    (cx : q < reachQuota D (B o v) v) (cy : q ≤ reachQuota D (B o u) u)
    (bal : fanMax D B o u+r < q) :
    ∃ y, D v y := by
  have miss := reducedTarget h src av a ne major half xh dx du qi st cy bal
  have n := one_drop h src av a ne
  have bu := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge a)).inside).trans (Nat.sub_le _ _)
  by_contra! sink
  have dim := dims h a
  unfold fanMax at bal
  have j := sinkMass h av sink
  have l := card_le_card (show negativeLeaves D (B o v) v ⊆ B o v from
    (filter_subset _ _).trans (filter_subset _ _))
  obtain ⟨f,cf,fu,rf,pay⟩ := negPay h av (by omega) xh dx du (by omega) (e:=q-r-r/2)
    (by omega) (by omega)
  exact (not_lt_of_ge pay) (miss f cf fu rf)
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}

structure Narrow (B : W → W → Finset W) (D : W → W → Prop)
    (R : V → V → Prop) [DecidableRel R] (H : Finset V) (N : ℕ)
    (o v k u w : W) (x : V) (r : ℕ) : Prop where
  av : D o v
  ak : D o k
  nk : k ≠ v
  mv : ∀ y ∈ kids D o, (B o y).card ≤ (B o v).card
  runner : ∀ y ∈ (kids D o).erase v, (B o y).card ≤ (B o k).card
  mix : ∃ z, D v z
  fifth : 2*N < 5*(B o v).card
  half : 2*(B o v).card ≤ N
  tight : (B o v).card < 2*(group B o (rest D o v k)).card
  lower : 2*r+5 ≤ (B o k).card
  au : D o u
  ne : u ≠ v
  zw : w ∈ rest D o v u
  great : ∀ y ∈ (kids D o).erase v, reachQuota D (B o y) y ≤ reachQuota D (B o u) u
  nextq : ∀ y ∈ rest D o v u, reachQuota D (B o y) y ≤ reachQuota D (B o w) w
  xh : x ∈ H
  dx : (wins R H x).card = N+r
  du : ∀ y ∈ H, (wins R H y).card ≤ N+r
  bal : fanMax D B o u+r < reachQuota D (B o w) w
  press : (group B o ((rest D o v u).erase w)).card + reachQuota D (B o w) w < reachQuota D (B o v) v
  upper : 2*reachQuota D (B o v) v+1 < (B o v).card+2*reachQuota D (B o w) w
  miss : ∀ f, CopyOn D R (B o v) f → (B o v).image f ⊆ H.erase x → R x (f v) →
    ((B o v).image f ∩ wins (flip R) H x).card < reachQuota D (B o w) w-r-r/2

variable [DecidableRel R] (h : Bad T B D R H N)
include h
set_option maxHeartbeats 2000000 in
theorem hardSource (src : ∀ z, ¬D z o) (cent : Centroid T B o) :
    ∃ v k u w x r, Narrow B D R H N o v k u w x r := by
  obtain ⟨v,k,av,ak,nk,mv,mk,lo,_,_⟩ := sourceResidual h src cent
  have half := cent (h.ori.edge av)
  rw [h.order] at half
  obtain ⟨z,zh,dz⟩ := largeScore h
  obtain ⟨x,xh,mx⟩ := exists_max_image H (fun l => (wins R H l).card) ⟨z,zh⟩
  have sc := dz.trans (mx z zh)
  let r := (wins R H x).card-N
  have dx : (wins R H x).card=N+r := by unfold r;omega
  have du : ∀ y ∈ H, (wins R H y).card ≤ N+r := fun y i => (mx y i).trans dx.le
  let P := fun j => reachQuota D (B o j) j
  obtain ⟨u,um,great⟩ := exists_max_image ((kids D o).erase v) P ⟨k,mem_erase.mpr ⟨nk,kid.mpr ak⟩⟩
  obtain ⟨ne,j⟩:=mem_erase.mp um
  have a := kid.mp j
  have major:=mv u j
  obtain ⟨y,ym,yy⟩:=forcedThird h src cent av a ne major great xh dx du
  obtain ⟨w,zw,gn⟩:=exists_max_image (rest D o v u) P ⟨y,ym⟩
  let q := reachQuota D (B o w) w
  have bal : fanMax D B o u+r < q := yy.trans_le (gn y ym)
  have pos : 0 < q := by omega
  have cy : q ≤ reachQuota D (B o u) u := great w (mem_erase.mp zw).2
  have sub : rest D o v u ⊆ kids D o := (erase_subset _ _).trans (erase_subset _ _)
  have qi : Quota (N+1) D R (group B o (rest D o v u)) (rest D o v u) q := quotaGroup h cent sub gn
  have bw : q ≤ (B o w).card-2 := (quota_bound h.tree h.ori h.cut (h.cut (adj h w (sub zw))).inside).trans (Nat.sub_le _ _)
  have st : q+2 ≤ (group B o (rest D o v u)).card := by
    have g : (B o w).card ≤ (group B o (rest D o v u)).card := card_le_card (subset_branch zw)
    omega
  have low := pressure h src cent av a ne zw mv great gn pos
  have cx : q < reachQuota D (B o v) v := (Nat.le_add_left q _).trans_lt low
  have fifth := twoFifths h src av a ne major half xh dx du qi st cx cy bal
  have mix := heavyMixed h src av a ne major half xh dx du qi st cx cy bal
  have hM : 2*(B o v).card ≤ N := by
    by_contra! hi
    obtain ⟨z,d⟩:=mix
    exact balancedSink h src av (by omega) z d
  have sz := one_drop h src av ak nk
  have ms : (B o v).card < 2*(group B o (rest D o v k)).card := by
    by_contra! hi
    exact mixedSourceWide h src av ak nk lo (mv k (kid.mpr ak)) half hi (by omega) mix
  have hh:=cent (h.ori.edge a)
  rw [h.order] at hh
  have qx:=singleFirst h a ne hh qi
  have db:=dims h a
  have cap : reachQuota D (B o u) u ≤ (B o u).card-2 :=
    (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge a)).inside).trans (Nat.sub_le _ _)
  have l : reachQuota D (B o u) u - (group B o (rest D o v u)).card ≤ q := by
    unfold fanMax at bal
    omega
  rw [max_eq_right l] at qx
  have up:=branchLimit h src av half qx
  have lower : 2*r+5 ≤ (B o k).card := by
    have tmp := mk u um
    unfold fanMax at bal
    omega
  exact ⟨v,k,u,w,x,r,av,ak,nk,mv,mk,mix,fifth,hM,ms,lower,a,ne,zw,great,gn,xh,dx,du,bal,low,up,
    reducedTarget h src av a ne major half xh dx du qi st cy bal⟩

theorem sourceWindow (src : ∀ z, ¬D z o) (cent : Centroid T B o) :
    ∃ v k, D o v ∧ D o k ∧ k ≠ v ∧
      (∀ y ∈ kids D o, (B o y).card ≤ (B o v).card) ∧
      (∀ y ∈ (kids D o).erase v, (B o y).card ≤ (B o k).card) ∧
      2*N < 5*(B o v).card ∧ 2*(B o v).card ≤ N ∧
      5 ≤ (B o k).card ∧ (B o k).card ≤ (B o v).card ∧
      (B o v).card < 2*(N-(B o v).card-(B o k).card) := by
  obtain ⟨v,k,u,w,x,r,L⟩ := hardSource h src cent
  have sz := one_drop h src L.av L.ak L.nk
  have tl := L.tight
  have lb := L.lower
  exact ⟨v,k,L.av,L.ak,L.nk,L.mv,L.runner,L.fifth,L.half,by omega,L.mv k (kid.mpr L.ak),by omega⟩

omit h [DecidableRel R] [Fintype W] [DecidableEq W] [DecidableEq V] in
theorem payment_suffices
    (solve : ∀ {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
      (T : SimpleGraph W) (B : W → W → Finset W) (D : W → W → Prop)
      (R : V → V → Prop) [DecidableRel R] (N : ℕ),
      Bad T B D R (univ : Finset V) N → ∀ o, Centroid T B o → (∀ y, ¬D y o) →
      ∀ v k u w x r, Narrow B D R univ N o v k u w x r →
      ∃ f, CopyOn D R (B o v) f ∧ (B o v).image f ⊆ univ.erase x ∧ R x (f v) ∧
        reachQuota D (B o w) w-r-r/2 ≤ ((B o v).image f ∩ wins (flip R) univ x).card) :
    SumnerUniversalTournamentConjecture.Target := by
  classical
  apply source_suffices
  intro W V _ _ _ _ T B D R N h o cent src
  obtain ⟨v,k,u,w,x,r,L⟩ := hardSource h src cent
  obtain ⟨f,cf,fu,rf,ok⟩ := solve T B D R N h o cent src v k u w x r L
  exact (L.miss f cf fu rf).not_ge ok
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}

variable [DecidableRel R] (h : Bad T B D R H N)
include h

set_option maxHeartbeats 2000000 in
theorem extraPair (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    {x : V} (xh : x ∈ H) {r : ℕ} (dx : (wins R H x).card=N+r)
    (du : ∀ y ∈ H, (wins R H y).card ≤ N+r)
    (qi : Quota (N+1) D R (group B o (rest D o v u)) (rest D o v u) p)
    (cost : q ≤ reachQuota D (B o v) v)
    (bs : q+2 ≤ (B o v).card) (ks : q+2 ≤ (B o u).card)
    (st : (B o u).card ≤ (group B o (rest D o v u)).card)
    (large : 5*(B o v).card ≤ 2*N)
    (room : 2*(B o v).card+q+2 ≤ N)
    (bal : fanMax D B o u + r < q)
    (cap : 2*p+1 ≤ (B o v).card+(B o u).card+2*r)
    (gain : p+1+fanMax D B o u ≤ min (fanMax D B o v) (q-r)+(B o u).card+r) : False := by
  let t₀ := min (fanMax D B o v) (q-r)
  have head := dims h av
  have tj : 0 < t₀ := by unfold t₀ fanMax;omega
  obtain ⟨f,cf,fu,rf,paid⟩ := smallPayment h av xh dx du (t:=t₀) rfl tj
    (by unfold t₀;omega) (min_le_left _ _) large (by unfold t₀;omega)
  let b := (B o v).card
  let k := (B o u).card
  let s := (group B o (rest D o v u)).card
  let L := wins (flip R) H x
  let Z := (B o v).image f
  let w := (Z ∩ L).card
  let A := wins R H x \ Z
  let U := H.erase x \ Z
  have n : N=b+k+s := one_drop h src av a ne
  change q+2 ≤ b at bs
  change q+2 ≤ k at ks
  change k ≤ s at st
  change 2*b+q+2 ≤ N at room
  change 2*p+1 ≤ b+k+2*r at cap
  change t₀ ≤ w at paid
  change p+1+fanMax D B o u ≤ t₀+k+r at gain
  have dim := dims h av
  have dim' := dims h a
  change b=_ at dim
  change k=_ at dim'
  have gw : p+1+fanMax D B o u ≤ w+k+r := by omega
  have wc0 : b ≤ 2*w+1 ∨ q ≤ w+r := by unfold t₀ fanMax at paid;omega
  unfold fanMax at gw bal
  have wr : r ≤ w := by omega
  clear gain paid tj head dim
  have zv : Z.card=b := cf.size
  have wc : w ≤ b := (card_le_card (show Z ∩ L ⊆ Z from inter_subset_left)).trans zv.le
  have sh : U.card+b+1=2*N := by
    have l : U.card=(H.erase x).card-Z.card := card_sdiff_of_subset fu
    have d := card_le_card fu
    rw [card_erase_of_mem xh,h.host] at l d
    unfold Z at zv
    unfold Z at l
    omega
  have hh : N+r+w ≤ A.card+b := by
    have co := card_le_card (show (Z ∩ wins R H x) ∪ (Z ∩ L) ⊆ Z from
      union_subset inter_subset_left inter_subset_left)
    rw [card_union_of_disjoint ((h.tour.split_wins xh).1.mono inter_subset_right inter_subset_right)] at co
    have j : A.card + (Z ∩ wins R H x).card = (wins R H x).card := by
      rw [inter_comm];exact card_sdiff_add_card_inter _ _
    unfold w L
    omega
  obtain ⟨wu,lu,lc,_⟩ := sites h xh r dx du
  change L ⊆ H.erase x at lu
  have sub : U ⊆ H := sdiff_subset.trans (erase_subset _ _)
  have au : A ⊆ U := sdiff_subset_sdiff wu Subset.rfl
  have top (y) (j : y ∈ U) : (wins R U y).card ≤ N+r := by
    apply le_trans _ (du y (sub j))
    exact card_le_card (filter_subset_filter _ sub)
  have t := h.tour.restrict sub
  obtain ⟨y,ya,wide,back⟩ := freeSite t au (by omega) (by omega) top (by omega)
  have ly : y ∉ L \ Z := fun j => disjoint_left.mp (h.tour.split_wins xh).1
    (mem_sdiff.mp ya).1 (mem_sdiff.mp j).1
  have count : (L \ Z).card + w + r+1=N := by
    unfold w
    rw [inter_comm,card_sdiff_add_card_inter]
    exact lc
  obtain ⟨g,cg,gu,gy,pay⟩ := followPay h a t (sdiff_subset_sdiff lu Subset.rfl) (au ya) ly
    (e:=p-r-w) (by change k-1+_ ≤ _;omega) (by omega) (by omega) (by omega) (by omega)
  apply pairFinish h src av a ne qi xh cf fu rf cg gu (by rw [gy];exact (mem_filter.mp (mem_sdiff.mp ya).1).2)
  change N+p ≤ _+w+((B o u).image g ∩ (L \ Z)).card
  omega
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}

variable [DecidableRel R] (h : Bad T B D R H N)
include h
set_option maxHeartbeats 1400000 in
theorem extraPressure (src : ∀ z, ¬D z o) (cent : Centroid T B o)
    {k : W} {x : V} {r : ℕ} (L : Narrow B D R H N o v k u w x r) :
    N-(B o v).card+2*r ≤ 2*reachQuota D (B o v) v ∨
      N-(B o v).card-(B o w).card+r < reachQuota D (B o v) v := by
  let M := (B o v).card
  let b := (B o u).card
  let c := (B o w).card
  let Y := reachQuota D (B o u) u
  let q := reachQuota D (B o w) w
  let P := reachQuota D (B o v) v
  let p := r + min ((b+c-1)/2) b
  let E := rest D o u w
  obtain ⟨wu,wm⟩ := mem_erase.mp L.zw
  obtain ⟨wv,wk⟩ := mem_erase.mp wm
  have aw := kid.mp wk
  have sub : E ⊆ kids D o := (erase_subset _ _).trans (erase_subset _ _)
  have ve : v ∈ E := mem_erase.mpr ⟨wv.symm,mem_erase.mpr ⟨L.ne.symm,kid.mpr L.av⟩⟩
  have eq : E.erase v = (rest D o v u).erase w := by
    unfold E rest
    ext z; simp only [mem_erase]; tauto
  have half := cent (h.ori.edge L.av)
  rw [h.order] at half
  have n : N=b+c+(group B o E).card := one_drop h src L.au aw wu
  have sz : (group B o E).card = M+(group B o (E.erase v)).card := trimSize h L.av ve sub
  have vu : b ≤ M := L.mv u (kid.mpr L.au)
  have vw : c ≤ M := L.mv w wk
  have cu : q ≤ Y := L.great w wm
  have bu : Y ≤ b-2 := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge L.au)).inside).trans (Nat.sub_le _ _)
  have bw : q ≤ c-2 := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge aw)).inside).trans (Nat.sub_le _ _)
  have ub : b ≤ (B o k).card := L.runner u (mem_erase.mpr ⟨L.ne,kid.mpr L.au⟩)
  have wb : c ≤ (B o k).card := L.runner w wm
  have nk : N=M+(B o k).card+(group B o (rest D o v k)).card := one_drop h src L.av L.ak L.nk
  have tight : M < 2*(group B o (rest D o v k)).card := L.tight
  have fifth : 2*N < 5*M := L.fifth
  have bal : fanMax D B o u + r < q := L.bal
  have ks : q+2 ≤ b := by omega
  have bs : q+2 ≤ c := by omega
  have qp : q ≤ p := by unfold p;omega
  have cap : 2*p+1 ≤ b+c+2*r := by unfold p;omega
  have pc : p ≤ b+r := by unfold p;omega
  change N-M+2*r ≤ 2*P ∨ N-M-c+r < P
  by_contra! bad
  have cheap : P ≤ (group B o (E.erase v)).card+p := by unfold p;omega
  have qt : Quota (N+1) D R (group B o (E.erase v)) (E.erase v) p := by
    rw [eq]
    exact quotaGroup h cent ((erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _)))
      (fun y j => (L.nextq y (mem_erase.mp j).2).trans qp)
  have qi := leading h L.av ve sub half qt cheap
  have eqr : rest D o w u = E := by unfold E rest;rw [erase_right_comm]
  by_cases good : p+1+fanMax D B o u ≤ min (fanMax D B o w) (q-r)+b+r
  · exact extraPair h src aw L.au wu.symm L.xh L.dx L.du (p:=p) (by rw [eqr];exact qi)
      (q:=q) le_rfl bs ks (by rw [eqr];exact vu.trans (by omega))
      (by change 5*c ≤ _;omega) (by change 2*c+_+_ ≤ _;omega) bal (by change _ ≤ c+b+_;omega) good
  have bal' : fanMax D B o w + r < q := by omega
  exact extraPair h src L.au aw wu L.xh L.dx L.du qi cu ks bs (vw.trans (by change M ≤ (group B o E).card;omega))
    (by change 5*b ≤ _;omega) (by change 2*b+_+_ ≤ _;omega) bal' cap
    (by change _ ≤ _+c+r;omega)

theorem heavyQuota (src : ∀ z, ¬D z o) (cent : Centroid T B o)
    {k : W} {x : V} {r : ℕ} (L : Narrow B D R H N o v k u w x r) :
    (B o v).card + 2*r ≤ 2*reachQuota D (B o v) v := by
  have g := extraPressure h src cent L
  have m := L.runner w (mem_erase.mp L.zw).2
  have tot := one_drop h src L.av L.ak L.nk
  have s := L.tight
  have d := L.half
  omega
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}

omit [Fintype W] in
theorem fixedRestore [DecidableRel R] (ori : Arcs T D)
    {J : Finset W} (t : Tournament R U)
    (tr : Trim (flip D) S J) (arc : ∀ z ∈ J, ∃ y ∈ S, D y z)
    (g : W → V) (cg : CopyOn D R (S \ J) g) (gu : (S \ J).image g ⊆ U)
    (deg : ∀ z ∈ J, ∀ y, D y z → S.card ≤ (wins R U (g y)).card+1) :
    ∃ f, CopyOn D R S f ∧ S.image f ⊆ U ∧ ∀ z ∈ S \ J, f z=g z := by
  let Z := S \ J
  let ok := fun F : Finset W => Z ⊆ F ∧ ∃ f, CopyOn D R F f ∧ F.image f ⊆ U ∧ ∀ z ∈ Z, f z=g z
  have start : ok Z := ⟨Subset.rfl,g,cg,gu,fun _ _ => rfl⟩
  obtain ⟨F,hF,maxF⟩ := exists_max_image ((S.powerset).filter ok) card
    ⟨Z,mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,start⟩⟩
  obtain ⟨fs,cf,f,hf,fu,fa⟩ := mem_filter.mp hF
  rw [mem_powerset] at fs
  by_cases eq : F=S
  · subst F
    exact ⟨f,hf,fu,fa⟩
  obtain ⟨z,zs,zf⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨fs,eq⟩)
  have sz := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fs,eq⟩)
  have m : z ∈ J := by by_contra no;exact zf (cf (mem_sdiff.mpr ⟨zs,no⟩))
  obtain ⟨no,uniq,par⟩ := tr.2 z m
  obtain ⟨y,_,yz⟩ := arc z m
  have yc := par y yz
  have yf := cf yc
  have d1 := deg z m y yz
  rw [← fa y yc] at d1
  have size := (hf.restrict (erase_subset y F)).size
  rw [card_erase_of_mem yf] at size
  have fp := card_pos.mpr (show F.Nonempty from ⟨y,yf⟩)
  obtain ⟨v,hv,n⟩ := exists_mem_notMem_of_card_lt_card
    (show ((F.erase y).image f).card < (wins R U (f y)).card by omega)
  have hvu := (mem_filter.mp hv).1
  have rv := (mem_filter.mp hv).2
  have ne : v ∉ F.image f := by
    intro j
    obtain ⟨w,hw,rfl⟩ := mem_image.mp j
    by_cases a : w=y
    · subst w;exact t.irrefl (fu (mem_image_of_mem _ yf)) (mem_filter.mp hv).2
    exact n (mem_image_of_mem _ (mem_erase.mpr ⟨a,hw⟩))
  have one : CopyOn D R {z} (fun _ => v) := by
    constructor
    · simp
    · intro i j a b d
      simp only [mem_singleton] at a b
      subst i;subst j;exact (ori.irr z d).elim
  obtain ⟨l,cl,lf,lv⟩ := hf.glue one (by simpa using zf) (by simpa using ne) (by
    intro x hx w hw
    rw [mem_singleton] at hw
    subst w
    exact ⟨fun d => by rw [uniq x y d yz];exact rv,fun h => (no ⟨x,h⟩).elim⟩)
  have ext : (F ∪ {z}).image l = insert v (F.image f) := by
    rw [image_union,image_congr lf,image_congr lv,image_singleton,union_comm,singleton_union]
  have good : ok (F ∪ {z}) := by
    refine ⟨cf.trans subset_union_left,l,cl,?_,fun w j => (lf w (cf j)).trans (fa w j)⟩
    rw [ext];exact insert_subset hvu fu
  have h := maxF _ (mem_filter.mpr ⟨mem_powerset.mpr
    (union_subset fs (singleton_subset_iff.mpr zs)),good⟩)
  rw [card_union_of_disjoint (by simpa using zf),card_singleton] at h
  omega
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}

variable [DecidableRel R] (h : Bad T B D R H N)
include h
set_option maxHeartbeats 2000000 in
theorem deepPay (edge : T.Adj o u)
    (sub : E ⊆ kids (flip D) u) (incl : ∀ z ∈ B o u, D z u → z ∈ E)
    (inside : group B u E ⊆ B o u) (sm : (B o u).card < N+1)
    {L : Finset V} (t : Tournament R U) (lu : L ⊆ U)
    {y : V} (yu : y ∈ U) (deg : (B o u).card ≤ (wins R U y).card+1)
    (back : 2*(group B u E).card ≤ (wins (flip R) U y).card)
    (room : e+(group B u E).card+1 ≤ (B o u).card)
    (many : 2*e ≤ A.card)
    (wide : 2*((B o u).card - reachQuota D (B o u) u - 1) ≤ A.card)
    (ay : A ⊆ wins R L y)
    (hi : ∀ z ∈ A, (B o u).card ≤ (wins R U z).card+1) :
    ∃ f, CopyOn D R (B o u) f ∧ (B o u).image f ⊆ U ∧ f u=y ∧
      e ≤ ((B o u).image f ∩ L).card := by
  obtain ⟨J,tr,arc,sep,un,par,bc⟩ := pruneSide h edge sub incl inside
  let I := group B u E
  let d := min J.card ((B o u).card-(I.card+1+e))
  obtain ⟨K,kj,ks⟩ := exists_subset_card_eq (show d ≤ J.card from min_le_left _ _)
  have kt : Trim (flip D) (B o u) K := by
    refine ⟨kj.trans tr.1,?_⟩
    intro z j
    obtain ⟨a,b,c⟩ := tr.2 z (kj j)
    exact ⟨a,b,fun w e => sdiff_subset_sdiff Subset.rfl kj (c w e)⟩
  let Z := B o u \ K
  let C := Z \ I
  have iz : I ⊆ Z := fun _ j => mem_sdiff.mpr ⟨inside j,fun m => disjoint_left.mp sep (kj m) j⟩
  have ci : Disjoint C I := sdiff_disjoint
  have cz : C ⊆ Z := sdiff_subset
  have eq : C ∪ I = Z := sdiff_union_of_subset iz
  have uc : u ∈ C := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(h.cut edge).inside,fun i => un (kj i)⟩,
    fun j => out h.rev u (monoG sub j)⟩
  let F := C.erase u
  have fc : F ⊆ C := erase_subset _ _
  have num : e ≤ F.card ∧ 2*F.card ≤ A.card := by
    have cnt : F.card = (B o u).card - K.card - I.card - 1 := by
      unfold F
      rw [card_erase_of_mem uc, show C.card=Z.card-I.card from card_sdiff_of_subset iz,
        show Z.card = (B o u).card - K.card from card_sdiff_of_subset kt.1]
    change reachQuota D (B o u) u ≤ J.card+I.card at bc
    change e+I.card+1 ≤ _ at room
    unfold d at ks
    omega
  have al : A ⊆ L := ay.trans (filter_subset _ _)
  have au := al.trans lu
  have ft : F.card < N+1 := (card_le_card ((fc.trans cz).trans sdiff_subset)).trans_lt sm
  obtain ⟨g,cg,ga⟩ := h.ih.twice ft (t.restrict au) num.2
  have one : CopyOn D R {u} (fun _ => y) := by
    constructor
    · simp
    · intro i j a b d
      simp only [mem_singleton] at a b
      subst i;subst j;exact (h.ori.irr u d).elim
  have du : Disjoint ({u} : Finset W) F := by simp [F]
  have fr : Disjoint (({u} : Finset W).image (fun _ => y)) (F.image g) := by
    rw [image_singleton,disjoint_singleton_left]
    exact fun m => t.irrefl yu (mem_filter.mp (ay (ga m))).2
  obtain ⟨f,cf,fy,fg⟩ := one.glue cg du fr (by
    intro i hi j hj
    rw [mem_singleton] at hi
    subst i
    exact ⟨fun _ => (mem_filter.mp (ay (ga (mem_image_of_mem _ hj)))).2,fun d =>
      (mem_sdiff.mp (fc hj)).2 (subset_branch (incl j (mem_sdiff.mp (cz (fc hj))).1 d)
        (h.cut (h.ori.edge d).symm).inside) |>.elim⟩)
  have fu : f u = y := fy u (mem_singleton_self _)
  have ue : {u} ∪ F = C := by rw [singleton_union];exact insert_erase uc
  rw [ue] at cf
  have fe : C.image f = insert y (F.image g) := by
    conv_lhs => rw [←ue,image_union,image_singleton,fu,image_congr fg,singleton_union]
  have fin : C.image f ⊆ U := by rw [fe];exact insert_subset yu (ga.trans au)
  have dis : Disjoint (wins (flip R) U (f u)) (C.image f) := by
    rw [fu,fe,disjoint_insert_right]
    refine ⟨fun j => t.irrefl yu (mem_filter.mp j).2,?_⟩
    have s : F.image g ⊆ wins R U y := fun _ i =>
      mem_filter.mpr ⟨au (ga i),(mem_filter.mp (ay (ga i))).2⟩
    exact (t.split_wins yu).1.symm.mono_right s
  have lt : I.card < N+1 := (card_le_card inside).trans_lt sm
  rw [←fu] at back
  obtain ⟨l,cl,ll,lf,_,_⟩ := addFree h.rev sub cf.reverse fin ci t.reverse Subset.rfl dis
    lt back Subset.rfl (Nat.zero_le _) (by change I.card+0 ≤ _;change 2*I.card ≤ _ at back;omega)
  change CopyOn _ _ (C ∪ I) l at cl
  change (C ∪ I).image l ⊆ U at ll
  rw [eq] at cl ll
  obtain ⟨m,cm,mu,ml⟩ := fixedRestore h.ori t kt (fun z i => arc z (kj i)) l cl.reverse ll (by
    intro z j w d
    have wc : w ∈ C := mem_sdiff.mpr ⟨(kt.2 z j).2.2 w d,par z (kj j) w d⟩
    rw [lf w wc]
    by_cases q : w=u
    · rw [q,fu];exact deg
    have wf : w ∈ F := mem_erase.mpr ⟨q,wc⟩
    rw [fg w wf];exact hi _ (ga (mem_image_of_mem _ wf)))
  refine ⟨m,cm,mu,(ml _ (cz uc)).trans ((lf _ uc).trans fu),?_⟩
  have eqm : F.image m = F.image g := image_congr fun w i =>
    (ml w (cz (fc i))).trans ((lf w (fc i)).trans (fg w i))
  have subf : F.image g ⊆ (B o u).image m := by
    rw [←eqm];exact image_mono _ ((fc.trans cz).trans sdiff_subset)
  exact num.1.trans (cg.size.ge.trans (card_le_card (subset_inter subf (ga.trans al))))
end SumnerCut.Mixed

namespace SumnerCut

theorem outerGap (M S r t : ℤ)
    (ms : M ≤ S) (mx : 2*S ≤ 3*M)
    (pos : 0 ≤ r) (lo : 4*r+10 ≤ S)
    (et : 0 ≤ t) (cap : 2*t+3*r+3 ≤ S) :
    2*(M+S+r)*t+2*(M-2*r)*(S-2*r-t)+(M-t)^2 < (M+S-r-1)*(M+S-r) := by
  have a := mul_nonneg (show 0 ≤ S-3*r-3-2*t by omega)
    (show 0 ≤ 4*S+12*r-4*M+S-3*r-3+2*t by omega)
  have b := mul_nonneg (show 0 ≤ S by omega) (show 0 ≤ 4*M-2*S by omega)
  have c := mul_nonneg (show 0 ≤ S-10 by omega) (show 0 ≤ S+8 by omega)
  have d := mul_nonneg pos (show 0 ≤ 14*S-4*M-r by omega)
  linarith only [a,b,c,d,ms,pos]

theorem innerGap (M S r t : ℤ)
    (ms : M ≤ S) (mx : 2*S ≤ 3*M)
    (pos : 0 ≤ r) (lo : 4*r+10 ≤ S)
    (_et : 0 ≤ t) (cap : 2*t+3*r+3 ≤ S) :
    2*((M+S+r)*(2*r+t)+(M-2*r)*(S-2*r-t)+(4*r+2)*max 0 (t-2*r)) <
      (M+S+r)*(M+S+r-1) := by
  have a := mul_nonneg (show 0 ≤ S-3*r-3-2*t by omega)
    (show 0 ≤ S+3*r by omega)
  have b := mul_nonneg (show 0 ≤ S-3*r-3-2*t by omega)
    (show 0 ≤ S+7*r+2 by omega)
  have c := mul_nonneg (show 0 < M by omega).le (show 0 ≤ M-1-r by omega)
  have d := mul_nonneg pos (show 0 ≤ 3*M-2*S by omega)
  have f := mul_nonneg pos (show 0 ≤ M+S-r by omega)
  have g := mul_nonneg (show 0 ≤ M by omega) (show 0 ≤ M-1 by omega)
  rcases le_total (t-2*r) 0 with h|h
  · rw [max_eq_left h]
    linarith only [a,f,g,pos,lo]
  rw [max_eq_right h]
  linarith only [b,c,d,pos,sq_nonneg r]
end SumnerCut

open Finset
namespace SumnerCut
variable {V : Type} [DecidableEq V] {R : V → V → Prop} [DecidableRel R] {U : Finset V}

set_option maxHeartbeats 1400000 in
theorem Tournament.largeOut (tour : Tournament R U) {x : V} (hx : x ∈ U)
    {M S r e : ℕ} (size : U.card = 2*(M+S))
    (top : (wins R U x).card = M+S+r)
    (mx : ∀ y ∈ U, (wins R U y).card ≤ M+S+r)
    (ms : M ≤ S) (lim : 2*S ≤ 3*M) (lo : 4*r+10 ≤ S)
    (cap : 2*e+3*r+3 ≤ S) :
    let G := good R U x M e
    let L := wins (flip R) U x
    let P := L.filter (fun y => M ≤ (wins R U y).card)
    M-2*r ≤ G.card ∨ ∃ y ∈ G, S-2*r ≤ (wins R P y).card := by
  classical
  intro G L P
  by_contra! bad
  obtain ⟨few,short⟩ := bad
  let A := wins R U x
  let F := L \ P
  let z : ℤ := M+ (S:ℤ)+r
  let u : ℤ := (S:ℤ)-2*r
  let m : ℤ := (M:ℤ)-2*r
  have ga : G ⊆ A := filter_subset _ _
  have au : A ⊆ U := filter_subset _ _
  have lu : L ⊆ U := filter_subset _ _
  have fl : F ⊆ L := sdiff_subset
  have ca : (A.card:ℤ) = z := by unfold A z;omega
  have cl : (L.card:ℤ) = M+(S:ℤ)-1-r := by have := tour.degrees hx;unfold L;omega
  have each (y) (j : y ∈ L) :
      (M:ℤ)+S-1-r+(if y ∈ F then (S:ℤ) else 0) ≤
      ((wins (flip R) A y).card:ℤ)+((wins (flip R) L y).card:ℤ) := by
    have d := tour.degrees (lu j)
    have dy := mx y (lu j)
    rw [show ((wins (flip R) A y).card:ℤ)+((wins (flip R) L y).card:ℤ) = _ from
      ((tour.split_wins hx).2 y j).symm]
    split
    · rename_i i
      have h : (wins R U y).card < M :=
        lt_of_not_ge (fun h => (mem_sdiff.mp i).2 (mem_filter.mpr ⟨j,h⟩))
      omega
    omega
  have tot := sum_le_sum each
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_on_subset fl,sum_add_distrib] at tot
  change (L.card:ℤ)*(M+(S:ℤ)-1-r)+(F.card:ℤ)*S ≤ arcs (flip R) L A + arcs (flip R) L L at tot
  have inn := (tour.restrict lu).internal
  rw [arcs_flip,arcs_flip,cl] at tot
  rw [cl] at inn
  let allow := fun y => (e:ℤ) + if y ∈ G then u+F.card-e else 0
  have bound (y) (i : y ∈ A) (more : allow y < ((wins R L y).card:ℤ)) :
      ((wins R U y).card:ℤ) ≤ allow y + ((M:ℤ)-e)-1 := by
    by_cases g : y ∈ G
    · have sub : wins R L y ⊆ wins R P y ∪ F := by
        intro w j
        by_cases yes : w ∈ P
        · exact mem_union_left _ (mem_filter.mpr ⟨yes,(mem_filter.mp j).2⟩)
        exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_filter.mp j).1,yes⟩)
      have c := (card_le_card sub).trans (card_union_le _ _)
      have d := short y g
      simp only [allow,if_pos g,u] at more
      omega
    simp only [allow,if_neg g] at more ⊢
    have ng : ¬ ((M:ℤ)-1 ≤ ((wins R U y).card:ℤ) ∧ (e:ℤ) ≤ ((wins R L y).card:ℤ)) :=
      fun h => g (mem_filter.mpr ⟨i,h⟩)
    omega
  have high := tour.allowance au lu (tour.split_wins hx).1 allow ((M:ℤ)-e) bound
  have su : ∑ y ∈ A, allow y = z*e + (G.card:ℤ)*(u+F.card-e) := by
    unfold allow
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_on_subset ga,ca]
  rw [su] at high
  have mm : (G.card:ℤ) ≤ m := by unfold m;omega
  have g1 := mul_le_mul_of_nonneg_right mm (show 0 ≤ u-e by unfold u;omega)
  have g2 := mul_le_mul_of_nonneg_right (show (G.card:ℤ) ≤ S by omega) (show (0:ℤ) ≤ F.card by omega)
  have gap := outerGap M S r e (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold m u at g1
  unfold z u at high
  linarith only [high,tot,inn,gap,g1,g2]
end SumnerCut

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable [DecidableRel R] (h : Bad T B D R H N)
include h
omit [DecidableEq W] in
set_option maxHeartbeats 1800000 in
theorem largeIn {x : V} (hx : x ∈ H) {M S r t f : ℕ} (n : N=M+S)
    (top : (wins R H x).card=N+r)
    (mx : ∀ y ∈ H, (wins R H y).card ≤ N+r)
    (ms : M ≤ S) (lim : 2*S ≤ 3*M) (lo : 4*r+10 ≤ S)
    (cap : 2*t+3*r+3 ≤ S) (small : f < t) (half : 2*f < M) :
    let A := wins R H x
    let L := wins (flip R) H x
    let G := A.filter (fun y => 2*f ≤ (wins R H y).card ∧ t ≤ (wins (flip R) L y).card)
    M-2*r ≤ G.card ∨ ∃ y ∈ A, 2*f ≤ (wins R H y).card ∧ S-2*r ≤ (wins (flip R) L y).card := by
  intro A L G
  by_contra! bad
  obtain ⟨few,short⟩ := bad
  let Z := A.filter (fun y => (wins R H y).card < 2*f)
  have za : Z ⊆ A := filter_subset _ _
  have au : A ⊆ H := filter_subset _ _
  have lu : L ⊆ H := filter_subset _ _
  have ga : G ⊆ A := filter_subset _ _
  have zn : Z.card ≤ 4*r+2 := (card_le_card (filter_subset_filter _ au)).trans
    (lowCount h mx (d:=2*f) (by omega))
  have lc : L.card+r+1=N := (sites h hx r top mx).2.2.1
  have ca : (A.card:ℤ)=M+(S:ℤ)+r := by unfold A;omega
  let d : ℤ := (S:ℤ)-2*r-t
  let j : ℤ := max 0 ((t:ℤ)-2*r)
  have each (y) (i : y ∈ A) :
      ((wins R A y).card:ℤ) ≤ 2*(r:ℤ)+t+(if y ∈ G then d else 0)+(if y ∈ Z then j else 0) := by
    by_cases l : (wins R H y).card < 2*f
    · have zy : y ∈ Z := mem_filter.mpr ⟨i,l⟩
      have m := card_le_card (filter_subset_filter (R y) au)
      change (wins R A y).card ≤ (wins R H y).card at m
      rw [if_pos zy]
      unfold j d
      split <;> omega
    have hy := au i
    have cover : L ⊆ wins R L y ∪ wins (flip R) L y := by
      intro z hz
      have ne : y ≠ z := by rintro rfl;exact disjoint_left.mp (h.tour.split_wins hx).1 i hz
      by_cases b : R y z
      · exact mem_union_left _ (mem_filter.mpr ⟨hz,b⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hz,(h.tour.arc (lu hz) hy ne.symm).mpr b⟩)
    have sm := (card_le_card cover).trans (card_union_le _ _)
    have deg := win_disjoint_add (R:=R) au lu (h.tour.split_wins hx).1 y
    have m := mx y hy
    have no : y ∉ Z := fun i => l (mem_filter.mp i).2
    rw [if_neg no]
    by_cases g : y ∈ G
    · rw [if_pos g]
      have c : (wins (flip R) L y).card < S-2*r := short y i (by omega)
      unfold d;omega
    rw [if_neg g]
    have c : (wins (flip R) L y).card < t := lt_of_not_ge
      (fun k => g (mem_filter.mpr ⟨i,le_of_not_gt l,k⟩))
    omega
  have ar := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_on_subset ga,sum_on_subset za,ca] at ar
  change arcs R A A ≤ _ at ar
  have gm := mul_le_mul_of_nonneg_right (show (G.card:ℤ) ≤ (M:ℤ)-2*r by omega)
    (show 0 ≤ d by unfold d;omega)
  have zz := mul_le_mul_of_nonneg_right (show (Z.card:ℤ) ≤ 4*(r:ℤ)+2 by omega)
    (show 0 ≤ j by unfold j;omega)
  have inn := (h.tour.restrict au).internal
  rw [ca] at inn
  have gap := innerGap M S r t (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold d at gm ar
  unfold j at zz ar
  linarith only [ar,gm,zz,inn,gap]
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}

variable [DecidableRel R] (h : Bad T B D R H N)
include h

set_option maxHeartbeats 1800000 in
theorem makeOut (av : D o v)
    {x : V} (hx : x ∈ H) {M S r t : ℕ} (n : N=M+S)
    (size : M=(B o v).card)
    (top : (wins R H x).card=N+r)
    (mx : ∀ y ∈ H, (wins R H y).card ≤ N+r)
    (ms : M ≤ S) (lim : 2*S ≤ 3*M) (lo : 4*r+10 ≤ S)
    (cap : 2*t+3*r+3 ≤ S)
    (heavy : M+2*r ≤ 2*reachQuota D (B o v) v)
    (cost : t ≤ reachQuota D (B o v) v)
    (room : t ≤ (side D B v).card)
    (thin : (group B v (ins D o v)).card < t)
    (small : 2*(group B v (ins D o v)).card < M) :
    ∃ f, CopyOn D R (B o v) f ∧ (B o v).image f ⊆ H.erase x ∧ R x (f v) ∧
      t ≤ ((B o v).image f ∩ wins (flip R) H x).card := by
  let L := wins (flip R) H x
  let G := good R H x M t
  let P := L.filter (fun y => M ≤ (wins R H y).card)
  let I := group B v (ins D o v)
  have sub : ins D o v ⊆ kids (flip D) v := erase_subset _ _
  have e := h.ori.edge av
  have incl (z) (j : z ∈ B o v) (d : D z v) : z ∈ ins D o v :=
    mem_erase.mpr ⟨by rintro rfl;exact (h.cut e).outside j,(kid (D:=flip D)).mpr d⟩
  have inside : I ⊆ B o v := by rw [branch_split h av];exact subset_union_right.trans (subset_insert _ _)
  obtain ⟨au,lu,lc,deg⟩ := sites h hx r top mx
  have tour := h.tour.restrict (erase_subset x H)
  have dim := dims h av
  have sm : (B o v).card < N+1 := by omega
  have ga : G ⊆ wins R H x := filter_subset _ _
  have dis := (h.tour.split_wins hx).1
  have d (y) (i : y ∈ G) : (B o v).card ≤ (wins R (H.erase x) y).card+1 ∧ t ≤ (wins R L y).card := by
    obtain ⟨j,l,k⟩ := mem_filter.mp i
    have f := deg y j
    unfold L
    omega
  let j := max (2*t) (M-2*r)
  have bound : j ≤ S-2*r := by unfold j;omega
  by_cases deep : ∃ y ∈ G, j ≤ (wins R P y).card
  · obtain ⟨y,i,k⟩ := deep
    have a := ga i
    have back := (deg y a).2
    obtain ⟨f,cf,fu,fy,pay⟩ := deepPay h e sub incl inside sm tour lu (au a) (d y i).1
      (by omega) (e:=t) (by omega) (A:=wins R P y) (by omega) (by omega)
      (filter_subset_filter _ (filter_subset _ _)) (by
        intro z zj
        have zz := (mem_filter.mp (mem_filter.mp zj).1).2
        have eq : wins R (H.erase x) z = (wins R H z).erase x := by
          ext w;simp only [wins,mem_filter,mem_erase,and_assoc]
        have l := pred_card_le_card_erase (s:=wins R H z) (a:=x)
        rw [eq]
        omega)
    exact ⟨f,cf,fu,by rw [fy];exact (mem_filter.mp a).2,pay⟩
  have num : M-2*r ≤ G.card := (h.tour.largeOut hx (M:=M) (S:=S) (r:=r) (e:=t)
    (by have := h.host;omega) (by omega) (by intro y i;have := mx y i;omega) ms lim lo cap).resolve_right (fun ⟨y,i,k⟩ => deep ⟨y,i,bound.trans k⟩)
  by_cases direct : ∃ y ∈ G, 2*(side D B v).card ≤ (wins R H y).card ∧
      (side D B v).card+t ≤ (wins R L y).card
  · obtain ⟨y,i,f1,f2⟩ := direct
    have a := ga i
    have b := deg y a
    obtain ⟨f,cf,fu,fy,pay⟩ := directPay h av tour (au a) lu (by omega) (by omega) room f2
    exact ⟨f,cf,fu,by rw [fy];exact (mem_filter.mp a).2,pay⟩
  push Not at direct
  have rev (y) (i : y ∈ G) : 2*I.card ≤ (wins (flip R) L y).card := by
    have a := ga i
    have c : (wins R P y).card < j := lt_of_not_ge (fun g => deep ⟨y,i,g⟩)
    by_cases good : 2*I.card ≤ (wins (flip R) L y).card
    · exact good
    have cov : L ⊆ wins R L y ∪ wins (flip R) L y := by
      intro z j
      have ne : y ≠ z := by rintro rfl;exact disjoint_left.mp dis a j
      by_cases b : R y z
      · exact mem_union_left _ (mem_filter.mpr ⟨j,b⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨j,(h.tour.arc (mem_filter.mp j).1 (mem_filter.mp a).1 ne.symm).mpr b⟩)
    have l := (card_le_card cov).trans (card_union_le _ _)
    change L.card+r+1=N at lc
    change 2*I.card < M at small
    change I.card < t at thin
    have subl : wins R L y ⊆ wins R P y ∪ (H.filter (fun z => (wins R H z).card < M)) := by
      intro z m
      obtain ⟨j,d⟩ := mem_filter.mp m
      by_cases h : M ≤ (wins R H z).card
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨j,h⟩,d⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp j).1,lt_of_not_ge h⟩)
    have cc := (card_le_card subl).trans (card_union_le _ _)
    have low := lowCount h mx (d:=M) (by omega)
    have more := card_le_card (show wins R L y ⊆ wins R H y from filter_subset_filter _ (filter_subset _ _))
    have enough := direct y i
    change (B o v).card=(side D B v).card+I.card+1 at dim
    unfold j at c
    omega
  obtain ⟨f,cf,fu,fy,pay⟩ := fund h e sub incl inside sm tour lu (ga.trans au)
    (dis.mono_left ga) cost (by omega) d rev
  exact ⟨f,cf,fu,(mem_filter.mp (ga fy)).2,pay⟩
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}

variable [DecidableRel R] (h : Bad T B D R H N)
include h

set_option maxHeartbeats 1800000 in
theorem makeIn (av : D o v)
    {x : V} (hx : x ∈ H) {M S r t : ℕ} (n : N=M+S)
    (size : M=(B o v).card)
    (top : (wins R H x).card=N+r)
    (mx : ∀ y ∈ H, (wins R H y).card ≤ N+r)
    (ms : M ≤ S) (lim : 2*S ≤ 3*M) (lo : 4*r+10 ≤ S)
    (cap : 2*t+3*r+3 ≤ S)
    (heavy : M+2*r ≤ 2*reachQuota D (B o v) v)
    (cost : t ≤ reachQuota D (B o v) v)
    (room : t ≤ (group B v (ins D o v)).card)
    (thin : (side D B v).card < t)
    (small : 2*(side D B v).card < M) :
    ∃ f, CopyOn D R (B o v) f ∧ (B o v).image f ⊆ H.erase x ∧ R x (f v) ∧
      t ≤ ((B o v).image f ∩ wins (flip R) H x).card := by
  let L := wins (flip R) H x
  let A := wins R H x
  let F := (side D B v).card
  let G := A.filter (fun y => 2*F ≤ (wins R H y).card ∧ t ≤ (wins (flip R) L y).card)
  have sub : kids D v ⊆ kids (flip (flip D)) v := Subset.rfl
  have e := h.ori.edge av
  have incl (z) (_ : z ∈ B o v) (d : flip D z v) : z ∈ kids D v := kid.mpr d
  have inside : group B v (kids D v) ⊆ B o v := by
    rw [branch_split h av];exact subset_union_left.trans (subset_insert _ _)
  obtain ⟨au,lu,lc,deg⟩ := sites h hx r top mx
  have tour := h.tour.restrict (erase_subset x H)
  have dim := dims h av
  have sm : (B o v).card < N+1 := by omega
  have ga : G ⊆ A := filter_subset _ _
  have dis := (h.tour.split_wins hx).1
  have high (z) (j : z ∈ H.erase x) : (B o v).card ≤ (wins (flip R) (H.erase x) z).card+1 := by
    have l := tour.degrees j
    rw [card_erase_of_mem hx,h.host] at l
    have m := mx z (mem_erase.mp j).2
    have d : (wins R (H.erase x) z).card ≤ (wins R H z).card :=
      card_le_card (filter_subset_filter _ (erase_subset _ _))
    omega
  have d (y) (i : y ∈ G) : (B o v).card ≤ (wins (flip R) (H.erase x) y).card+1 ∧
      t ≤ (wins (flip R) L y).card :=
    ⟨high y (au (ga i)),(mem_filter.mp i).2.2⟩
  have price : t ≤ reachQuota (flip D) (B o v) v := by rw [reachQuota_reverse];exact cost
  have base : 2*((B o v).card-reachQuota (flip D) (B o v) v) ≤ M-2*r := by
    rw [reachQuota_reverse];omega
  have test : M-2*r ≤ G.card ∨ ∃ y ∈ A, 2*F ≤ (wins R H y).card ∧ S-2*r ≤ (wins (flip R) L y).card :=
    largeIn h hx n top mx ms lim lo cap thin small
  by_cases deep : ∃ y ∈ A, 2*F ≤ (wins R H y).card ∧ S-2*r ≤ (wins (flip R) L y).card
  · obtain ⟨y,i,l,k⟩ := deep
    have b := (deg y i).1
    obtain ⟨f,cf,fu,fy,pay⟩ := deepPay h.rev e sub incl inside sm tour.reverse lu (au i) (high y (au i))
      (by change 2*F ≤ (wins R (H.erase x) y).card;omega)
      (e:=t) (by change _+(side D B v).card+_ ≤ _;omega)
      (A:=wins (flip R) L y) (by omega) (by omega) Subset.rfl (by
        intro z zj;exact high z (lu (mem_filter.mp zj).1))
    exact ⟨f,cf.reverse,fu,by rw [fy];exact (mem_filter.mp i).2,pay⟩
  have num := test.resolve_right deep
  have rev (y) (i : y ∈ G) : 2*(group B v (kids D v)).card ≤ (wins (flip (flip R)) L y).card := by
    have a := ga i
    have c : (wins (flip R) L y).card < S-2*r :=
      lt_of_not_ge (fun k => deep ⟨y,a,(mem_filter.mp i).2.1,k⟩)
    have cov : L ⊆ wins R L y ∪ wins (flip R) L y := by
      intro z j
      have ne : y ≠ z := by rintro rfl;exact disjoint_left.mp dis a j
      by_cases b : R y z
      · exact mem_union_left _ (mem_filter.mpr ⟨j,b⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨j,(h.tour.arc (mem_filter.mp j).1 (mem_filter.mp a).1 ne.symm).mpr b⟩)
    have l := (card_le_card cov).trans (card_union_le _ _)
    change L.card+r+1=N at lc
    change 2*(side D B v).card ≤ (wins R L y).card
    omega
  obtain ⟨f,cf,fu,fy,pay⟩ := fund h.rev e sub incl inside sm tour.reverse lu (ga.trans au)
    (dis.mono_left ga) price (base.trans num) d rev
  exact ⟨f,cf.reverse,fu,(mem_filter.mp (ga fy)).2,pay⟩
end SumnerCut.Mixed

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}

variable [DecidableRel R] (h : Bad T B D R H N)
include h

set_option maxHeartbeats 1600000 in
theorem payLargest (av : D o v)
    {x : V} (hx : x ∈ H) {M S r t : ℕ} (n : N=M+S)
    (size : M=(B o v).card)
    (top : (wins R H x).card=N+r)
    (mx : ∀ y ∈ H, (wins R H y).card ≤ N+r)
    (ms : M ≤ S) (lim : 2*S ≤ 3*M) (lo : 4*r+10 ≤ S)
    (cap : 2*t+3*r+3 ≤ S) (bot : r ≤ 2*t)
    (heavy : M+2*r ≤ 2*reachQuota D (B o v) v)
    (cost : t ≤ reachQuota D (B o v) v)
    (room : t ≤ fanMax D B o v) :
    ∃ f, CopyOn D R (B o v) f ∧ (B o v).image f ⊆ H.erase x ∧ R x (f v) ∧
      t ≤ ((B o v).image f ∩ wins (flip R) H x).card := by
  unfold fanMax at room
  have dim := dims h av
  by_cases thin : (side D B v).card < t
  · exact makeIn h av hx n size top mx ms lim lo cap heavy cost (by omega) thin (by omega)
  by_cases slim : (group B v (ins D o v)).card < t
  · exact makeOut h av hx n size top mx ms lim lo cap heavy cost (by omega) slim (by omega)
  obtain ⟨au,lu,lc,deg⟩ := sites h hx r top mx
  have host := h.host
  have ah : wins R H x ⊆ H := filter_subset _ _
  obtain ⟨y,ya,wide,_⟩ := freeSite h.tour ah (by omega) (by omega) mx (by omega)
  have d := deg y ya
  have ly : y ∉ wins (flip R) H x := disjoint_left.mp (h.tour.split_wins hx).1 ya
  obtain ⟨f,cf,fu,fy,pay⟩ := followPay h av (h.tour.restrict (erase_subset x H)) lu
    (au ya) ly (e:=t) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨f,cf,fu,by rw [fy];exact (mem_filter.mp ya).2,pay⟩

set_option maxHeartbeats 1800000 in
theorem noNarrow (src : ∀ z, ¬D z o) (cent : Centroid T B o)
    {k : W} {x : V} {r : ℕ} (L : Narrow B D R H N o v k u w x r) : False := by
  let M := (B o v).card
  let b := (B o u).card
  let s := (group B o (rest D o v u)).card
  let S := b+s
  let q := reachQuota D (B o w) w
  let DX := fanMax D B o v
  let DY := fanMax D B o u
  have n : N=M+S := (one_drop h src L.av L.au L.ne).trans (Nat.add_assoc _ _ _)
  have nb : N=M+b+s := one_drop h src L.av L.au L.ne
  have d : M ≤ 2*DX+1 := by have c : M=_ := dims h L.av;unfold DX fanMax;omega
  have e : b ≤ 2*DY+1 := by have c : b=_ := dims h L.au;unfold DY fanMax;omega
  have half : 2*M ≤ N := L.half
  have bound : reachQuota D (B o u) u ≤ b-2 :=
    (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge L.au)).inside).trans (Nat.sub_le _ _)
  have cost : q ≤ reachQuota D (B o u) u := L.great w (mem_erase.mp L.zw).2
  have pos : DY+r < q := L.bal
  have ks : q+2 ≤ b := by omega
  have great : b ≤ M := L.mv u (kid.mpr L.au)
  have bs : q+2 ≤ M := by omega
  have fifth : 2*N < 5*M := L.fifth
  have sub : rest D o v u ⊆ kids D o := (erase_subset _ _).trans (erase_subset _ _)
  have qi : Quota (N+1) D R (group B o (rest D o v u)) (rest D o v u) q :=
    quotaGroup h cent sub L.nextq
  have st : q+2 ≤ s := by
    have l : q ≤ (B o w).card-2 :=
      (quota_bound h.tree h.ori h.cut (h.cut (adj h w (sub L.zw))).inside).trans (Nat.sub_le _ _)
    have c : (B o w).card ≤ s := card_le_card (subset_branch L.zw)
    omega
  have p : q < reachQuota D (B o v) v := (Nat.le_add_left q _).trans_lt L.press
  have hv : 2*(B o v).card ≤ N+1 := by change 2*M ≤ N+1;omega
  by_cases order : DY ≤ DX
  · let t := min DX (q-r-r/2)
    have high : t ≤ fanMax D B o v := min_le_left _ _
    obtain ⟨f,cf,fu,rf,paid⟩ := payLargest h L.av L.xh n rfl L.dx L.du
      (by omega) (by omega) (by omega) (t:=t) (by unfold t;omega) (by unfold t;omega)
      (heavyQuota h src cent L) (by unfold t;omega) high
    apply secondPay h src L.av L.au L.ne L.xh L.dx L.du qi (by omega) bs ks st L.bal cf fu rf hv
    change (DX ≤ _ ∧ DY ≤ DX) ∨ _
    unfold t at paid
    omega
  have eqr : rest D o u v = rest D o v u := by unfold rest;rw [erase_right_comm]
  have hi : 2*(B o u).card ≤ N+1 := by change 2*b ≤ _;omega
  have nk : N=M+(B o k).card+(group B o (rest D o v k)).card := one_drop h src L.av L.ak L.nk
  have tight : M < 2*(group B o (rest D o v k)).card := L.tight
  have ub : b ≤ (B o k).card := L.runner u (mem_erase.mpr ⟨L.ne,kid.mpr L.au⟩)
  obtain ⟨f,cf,fu,rf,paid⟩ := smallPayment h L.au L.xh L.dx L.du (t:=DY) rfl (by omega) (by omega)
    le_rfl (by change 5*b ≤ _;omega) (by change 2*b+_+_ ≤ _;omega)
  exact secondPay h src L.au L.av L.ne.symm L.xh L.dx L.du (p:=q) (by rw [eqr];exact qi) (by omega)
    ks bs (by rw [eqr];exact st) (by change DX+_ < _;omega) cf fu rf hi
    (Or.inl ⟨paid,le_of_not_ge order⟩)

theorem noSource (src : ∀ z, ¬D z o) (cent : Centroid T B o) : False := by
  obtain ⟨_,_,_,_,_,_,L⟩ := hardSource h src cent
  exact noNarrow h src cent L

omit h [DecidableRel R] [Fintype W] [DecidableEq W] [DecidableEq V] in
theorem sumner : SumnerUniversalTournamentConjecture.Target := by
  classical
  apply source_suffices
  intro W V _ _ _ _ T B D R N h o cent src
  exact noSource h src cent
end SumnerCut.Mixed
end

private theorem burrSumnerRelation :
    ∀ n : ℕ, 2 ≤ n →
    ∀ (T : Fin (2 * n - 2) → Fin (2 * n - 2) → Prop),
    ((∀ x, ¬ T x x) ∧ (∀ x y, x ≠ y → (T x y ∨ T y x)) ∧ (∀ x y, T x y → ¬ T y x)) →
    ∀ (O : Fin n → Fin n → Prop),
    ((∀ x, ¬ O x x) ∧ (∀ x y, O x y → ¬ O y x) ∧ (SimpleGraph.fromRel O).IsTree) →
    ∃ f : Fin n → Fin (2 * n - 2), Function.Injective f ∧ ∀ x y, O x y → T (f x) (f y) := by
  classical
  intro n hn T ht O ho
  let D : Digraph (Fin n) := ⟨O⟩
  let G : Digraph (Fin (2*n-2)) := ⟨T⟩
  have oriented : SumnerUniversalTournamentConjecture.IsOrientedTree D := by
    refine ⟨SimpleGraph.fromRel O, ho.2.2, ?_, ?_⟩
    · intro x y hxy
      exact (SimpleGraph.fromRel_adj O x y).mpr
        ⟨by intro heq; subst y; exact ho.1 x hxy, Or.inl hxy⟩
    · intro x y hxy
      exact ⟨ho.2.1 x y, fun h => ((SimpleGraph.fromRel_adj O x y).mp hxy).2.resolve_right h⟩
  have tournament : G.IsTournament :=
    ⟨ht.1, fun x y ne => ⟨ht.2.2 x y, fun h => (ht.2.1 x y ne).resolve_right h⟩⟩
  exact SumnerCut.Mixed.sumner n hn D (Fintype.card_fin n) oriented
    G (Fintype.card_fin _) tournament

-- H1 of the structural reduction #287158, using the checked relation-form proof from #286846.
theorem OMA.solution : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R3.H1 := by
  intro k hk R h0 h1 h2 T ht
  exact burrSumnerRelation k hk R ⟨h0, h1, h2⟩ T.Adj ⟨fun i h => ht.1 i i h h, ht.1, ht.2⟩
