import OMAReductions.R_opg_seymours_self_minor_conjecture_R3_H2_R1_H2_R3

-- Credit: @a458312
-- Ordered-linkage path hypothesis by @magnusbjorklof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f547c73a2e6cec3565189ed69d66e7b11eb6a21/reductions/opg-seymours-self-minor-conjecture.R3.H2.R1.H2.R3.lean

/-!
# Proper self-minors from linked path decompositions

Assign finite labels to bags using slots, incidences and separator ranks.
Use Higman's lemma with induction on the height bound to match intervals.
An infinite sequence of such matches skips all occurrences of some vertex.
The designated linkages then give the branch sets of a proper model.
-/

/-!
A word on a finite alphabet with natural-number heights on its cuts.
We order half-open intervals by subsequence embeddings in which no
skipped cut is lower than every corresponding original cut.
-/
namespace LinkedPathMinor
abbrev Interval := ℕ × ℕ
variable {A : Type} {c : ℕ → A} {w : ℕ → ℕ}

def Fits (w : ℕ → ℕ) (c : ℕ → A) (p q : Interval) : Prop :=
  ∃ f : ℕ → ℕ,
    (∀ i, p.1 ≤ i → i < p.2 → q.1 ≤ f i ∧ f i < q.2 ∧ c (f i) = c i) ∧
    ∀ i j, p.1 ≤ i → i < j → j < p.2 →
      f i < f j ∧ ∀ z, f i < z → z ≤ f j → ∃ t, i < t ∧ t ≤ j ∧ w t ≤ w z

theorem fits_refl (p : Interval) : Fits w c p p := by
  refine ⟨id, fun _ h h' => ⟨h,h',rfl⟩, ?_⟩
  exact fun _ _ _ hij _ => ⟨hij,fun z hl hr => ⟨z,hl,hr,le_rfl⟩⟩

theorem fits_trans {p q r : Interval} (u : Fits w c p q) (v : Fits w c q r) :
    Fits w c p r := by
  obtain ⟨f,hf,ef⟩ := u
  obtain ⟨g,hg,eg⟩ := v
  refine ⟨fun i => g (f i),?_,?_⟩
  · intro i h hi
    obtain ⟨a,b,t⟩ := hf i h hi
    obtain ⟨a',b',t'⟩ := hg (f i) a b
    exact ⟨a',b',t'.trans t⟩
  · intro i j h hij hj
    obtain ⟨fi,_,_⟩ := hf i h (hij.trans hj)
    obtain ⟨_,fj,_⟩ := hf j (h.trans hij.le) hj
    obtain ⟨lt,low⟩ := ef i j h hij hj
    obtain ⟨lt',low'⟩ := eg (f i) (f j) fi lt fj
    refine ⟨lt', fun z a b => ?_⟩
    obtain ⟨u,u1,u2,hu⟩ := low' z a b
    obtain ⟨t,t1,t2,ht⟩ := low u u1 u2
    exact ⟨t,t1,t2,ht.trans hu⟩

instance fitsPreorder : IsPreorder Interval (Fits w c) where
  refl := fits_refl
  trans _ _ _ := fits_trans

def High (w : ℕ → ℕ) (d : ℕ) (p : Interval) : Prop :=
  ∀ z, p.1 < z → z < p.2 → d ≤ w z

def Blocks (w : ℕ → ℕ) (d : ℕ) : Set Interval :=
  {p | p.1 < p.2 ∧ High w d p}

theorem paste {a b e i j k d : ℕ} (h : i ≤ j) (h' : j ≤ k)
    (hcut : b < e → w b = d) (hh : High w d (i,k))
    (l : Fits w c (a,b) (i,j)) (r : Fits w c (b,e) (j,k)) :
    Fits w c (a,e) (i,k) := by
  obtain ⟨f,hf,ef⟩ := l
  obtain ⟨g,hg,eg⟩ := r
  simp only [High] at hh
  dsimp only at hf hg ef eg
  refine ⟨fun x => if x < b then f x else g x,?_,?_⟩
  · intro x hx hx'
    dsimp only at hx hx' ⊢
    split
    next t =>
      obtain ⟨h1,h2,h3⟩ := hf x hx t
      exact ⟨h1,h2.trans_le h',h3⟩
    next t =>
      obtain ⟨h1,h2,h3⟩ := hg x (le_of_not_gt t) hx'
      exact ⟨h.trans h1,h2,h3⟩
  · intro x y hx hxy hy
    dsimp only at hx hy ⊢
    by_cases tx : x < b
    · rw [if_pos tx]
      by_cases ty : y < b
      · rw [if_pos ty]
        exact ef x y hx hxy ty
      rw [if_neg ty]
      obtain ⟨h1,h2,_⟩ := hf x hx tx
      obtain ⟨h3,h4,_⟩ := hg y (le_of_not_gt ty) hy
      refine ⟨h2.trans_le h3,fun z hz hz' => ⟨b,tx,le_of_not_gt ty,?_⟩⟩
      rw [hcut (by omega)]
      exact hh z (by omega) (by omega)
    · rw [if_neg tx,if_neg (by omega : ¬ y < b)]
      exact eg x y (le_of_not_gt tx) hxy hy

inductive Parts (w : ℕ → ℕ) (d : ℕ) : ℕ → ℕ → List Interval → Prop
  | nil (a : ℕ) : Parts w d a a []
  | cons {a b e : ℕ} {l : List Interval} (ab : a < b) (be : b ≤ e)
      (cut : b < e → w b = d) (tail : Parts w d b e l) :
      Parts w d a e ((a,b)::l)

theorem fit_lists {l r : List Interval} (rel : List.SublistForall₂ (Fits w c) l r) :
    ∀ {d a e i k : ℕ}, Parts w d a e l → Parts w d i k r →
      High w d (i,k) → Fits w c (a,e) (i,k) := by
  induction rel with
  | nil =>
    intro d a e i k hl hr _
    cases hl
    exact ⟨id,fun _ ha he => (not_lt_of_ge ha he).elim,
      fun _ _ ha h he => (not_lt_of_ge ha (h.trans he)).elim⟩
  | cons h _ ih =>
    intro d a e i k hl hr hh
    cases hl with
    | cons ab be cut tail =>
      cases hr with
      | cons ij jk _ rest =>
        exact paste ij.le jk cut hh h (ih tail rest (fun z hz => hh z (ij.trans hz)))
  | cons_right _ ih =>
    intro d a e i k hl hr hh
    cases hr with
    | cons ij _ _ rest =>
      obtain ⟨f,hf,ef⟩ := ih hl rest (fun z hz => hh z (ij.trans hz))
      exact ⟨f,fun x a b => ⟨ij.le.trans (hf x a b).1,(hf x a b).2⟩,ef⟩

end LinkedPathMinor

namespace LinkedPathMinor
variable {A : Type} {c : ℕ → A} {w : ℕ → ℕ}

-- Split at each internal cut of height d. The resulting pieces
-- have all their internal cuts of height at least d+1.
theorem divide (w : ℕ → ℕ) (d a e : ℕ) (ha : a < e) (h : High w d (a,e)) :
    ∃ l, Parts w d a e l ∧ ∀ x ∈ l, x ∈ Blocks w (d+1) := by
  classical
  by_cases hn : ∃ b, a < b ∧ b < e ∧ w b = d
  · let b := Nat.find hn
    obtain ⟨hb,hbe,hw⟩ : a < b ∧ b < e ∧ w b = d := Nat.find_spec hn
    obtain ⟨l,hl,hh⟩ := divide w d b e hbe (fun z hz => h z (hb.trans hz))
    refine ⟨(a,b)::l, .cons hb hbe.le (fun _ => hw) hl,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hz
    · refine ⟨hb,?_⟩
      intro z haz hzb
      have hze := lt_trans hzb hbe
      have t := h z haz hze
      have ne : w z ≠ d := fun he => Nat.find_min hn hzb ⟨haz,hze,he⟩
      omega
    · exact hh _ hz
  · refine ⟨[(a,e)], .cons ha le_rfl (fun he => (lt_irrefl _ he).elim) (.nil e),?_⟩
    intro x hx
    have := List.mem_singleton.mp hx
    subst x
    refine ⟨ha,fun z haz hze => ?_⟩
    have u := h z haz hze
    have ne : w z ≠ d := fun he => hn ⟨z,haz,hze,he⟩
    omega
termination_by e-a
decreasing_by omega

theorem finite_height [Finite A] (c : ℕ → A) (w : ℕ → ℕ) {k : ℕ} (hw : ∀ i, w i ≤ k)
    (n d : ℕ) (h : k < d+n) : (Blocks w d).PartiallyWellOrderedOn (Fits w c) := by
  induction n generalizing d with
  | zero =>
    rw [Set.partiallyWellOrderedOn_iff_exists_lt]
    intro f hf
    have one (i : ℕ) : (f i).2 = (f i).1+1 := by
      obtain ⟨h1,h2⟩ := hf i
      by_contra he
      have t := h2 ((f i).1+1) (by omega) (by omega)
      have := hw ((f i).1+1)
      omega
    have rep : ∃ i j : ℕ, i < j ∧ c (f j).1 = c (f i).1 := by
      obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun i => c (f i).1)
      rcases lt_or_gt_of_ne hij with h' | h'
      · exact ⟨i,j,h',he.symm⟩
      · exact ⟨j,i,h',he⟩
    obtain ⟨i,j,hij,he⟩ := rep
    refine ⟨i,j,hij,fun _ => (f j).1,?_,?_⟩
    · intro l hl hl'
      rw [show l = (f i).1 by have := one i; omega]
      exact ⟨le_rfl, (hf j).1, he⟩
    · intro a b ha hab hb
      have := one i
      omega
  | succ n ih =>
    rw [Set.partiallyWellOrderedOn_iff_exists_lt]
    intro f hf
    choose l part big using fun i => divide w d (f i).1 (f i).2 (hf i).1 (hf i).2
    have t := (ih (d+1) (by omega)).partiallyWellOrderedOn_sublistForall₂ (Fits w c)
    obtain ⟨i,j,hij,he⟩ := t.exists_lt (f:=l) big
    exact ⟨i,j,hij,fit_lists he (part i) (part j) (hf j).2⟩

-- A bad interval has an upper bound on the starts of all its matches.
-- Bad intervals cannot themselves start arbitrarily late.
theorem recurrent [Finite A] (c : ℕ → A) (w : ℕ → ℕ) {k : ℕ} (hw : ∀ i, w i ≤ k) :
    ∃ a : ℕ, ∀ b e : ℕ, a ≤ b → b < e → ∀ M : ℕ,
      ∃ I : Interval, M ≤ I.1 ∧ Fits w c (b,e) I := by
  by_contra! h
  choose b e hb hbe M bad using h
  let f : ℕ → ℕ := Nat.rec 0 (fun _ x => max (M x) (x+1))
  have step (i : ℕ) : f (i+1) = max (M (f i)) (f i+1) := rfl
  have sm : StrictMono f := strictMono_nat_of_lt_succ fun i => by rw [step]; omega
  have t := finite_height c w hw (k+1) 0 (by omega)
  obtain ⟨i,j,hij,hf⟩ := t.exists_lt (f:=fun i => (b (f i),e (f i)))
    (fun i => ⟨hbe _,fun _ _ _ => Nat.zero_le _⟩)
  apply bad (f i) (b (f j),e (f j)) _ hf
  exact le_trans (show M (f i) ≤ f (i+1) by rw [step]; omega)
    ((sm.monotone hij).trans (hb _))

end LinkedPathMinor

namespace LinkedPathMinor
variable {A : Type} {c : ℕ → A} {w : ℕ → ℕ}
def Low (w : ℕ → ℕ) (e : ℕ) : Prop := ∀ j, e ≤ j → w e ≤ w j

theorem later_cut (w : ℕ → ℕ) (i : ℕ) : ∃ e, i < e ∧ Low w e := by
  classical
  have hex : ∃ d, ∃ e, i < e ∧ w e = d := ⟨w (i+1),i+1,by omega,rfl⟩
  obtain ⟨e,he,h⟩ := Nat.find_spec hex
  refine ⟨e,he,fun j hj => ?_⟩
  rw [h]
  exact Nat.find_min' hex ⟨j,he.trans_le hj,rfl⟩

def Link (w : ℕ → ℕ) (i x y : ℕ) : Prop :=
  x < y ∧ ∀ z, x < z → z ≤ y → w (i+1) ≤ w z

-- A finite continuation stopping at a cut lowest on its entire tail.
def Can (w : ℕ → ℕ) (c : ℕ → A) (i x : ℕ) : Prop :=
  i ≤ x ∧ ∃ e : ℕ, i < e ∧ Low w e ∧ ∃ f : ℕ → ℕ, f i = x ∧
    (∀ j, i ≤ j → j < e → c (f j) = c j) ∧
    ∀ j, i ≤ j → j+1 < e → Link w j (f j) (f (j+1))

theorem can_color {i x : ℕ} (h : Can w c i x) : c x = c i := by
  obtain ⟨_,e,he,_,f,rfl,t,_⟩ := h
  exact t _ le_rfl he

theorem select [Finite A] (c : ℕ → A) (w : ℕ → ℕ) {k : ℕ} (hw : ∀ i, w i ≤ k) :
    ∃ a : ℕ, ∀ M : ℕ, ∃ g : ℕ → ℕ, StrictMono g ∧
      (∀ i, c (g i) = c i) ∧ (∀ i, Link w i (g i) (g (i+1))) ∧
      ∀ i, g i < a ∨ M ≤ g i := by
  classical
  obtain ⟨b,hb⟩ := recurrent c w hw
  obtain ⟨a,ba,ha⟩ := later_cut w b
  have many : ∀ i, a ≤ i → ∀ N, ∃ x : ℕ, N ≤ x ∧ Can w c i x := by
    intro i hi N
    obtain ⟨e,he,low⟩ := later_cut w i
    obtain ⟨q,hq,f,t,edge⟩ := hb i e (by omega) he (max N i)
    have h := hq.trans (t i le_rfl he).1
    refine ⟨f i,le_trans (le_max_left _ _) h,le_trans (le_max_right _ _) h,
      e,he,low,f,rfl,fun j u v => (t j u v).2.2,?_⟩
    intro j u v
    obtain ⟨s,r⟩ := edge j (j+1) u (by omega) v
    refine ⟨s,fun z hz h' => ?_⟩
    obtain ⟨l,l1,l2,l3⟩ := r z hz h'
    rwa [show l=j+1 by omega] at l3
  refine ⟨a,fun M => ?_⟩
  let ok (i x : ℕ) := (i < a ∧ x = i) ∨ (a ≤ i ∧ M ≤ x ∧ Can w c i x)
  have extend : ∀ i x, ok i x → ∃ y, ok (i+1) y ∧ Link w i x y := by
    intro i x h
    rcases h with ⟨hi,hxi⟩ | ⟨hi,hM,hx⟩
    · subst x
      by_cases s : i+1 < a
      · exact ⟨i+1,Or.inl ⟨s,rfl⟩,by omega,fun z hz h' => by rw [show z=i+1 by omega]⟩
      have e : i+1 = a := by omega
      obtain ⟨y,hy,t⟩ := many (i+1) (by omega) (max M (i+1))
      refine ⟨y, Or.inr ⟨by omega,by omega,t⟩, by omega, ?_⟩
      intro z hz _
      rw [e]
      exact ha z (by omega)
    · obtain ⟨ix,e,he,low,f,fx,t,edge⟩ := hx
      by_cases s : i+1 < e
      · have u := edge i le_rfl s
        rw [fx] at u
        have := u.1
        exact ⟨f (i+1), Or.inr ⟨by omega,by omega,by omega,e,s,low,f,rfl,
          fun j h => t j (by omega),fun j h => edge j (by omega)⟩,u⟩
      · obtain ⟨y,hy,t'⟩ := many (i+1) (by omega) (x+1)
        refine ⟨y,Or.inr ⟨by omega,by omega,t'⟩,by omega,?_⟩
        intro z hz _
        rw [show i+1=e by omega]
        exact low z (by omega)
  choose! step good using extend
  let g : ℕ → ℕ := Nat.rec 0 (fun n x => step n x)
  have hg (i : ℕ) : ok i (g i) := by
    induction i with
    | zero => exact Or.inl ⟨by omega,rfl⟩
    | succ i ih => exact (good i (g i) ih).1
  have edges (i : ℕ) : Link w i (g i) (g (i+1)) := (good i (g i) (hg i)).2
  refine ⟨g,strictMono_nat_of_lt_succ (fun i => (edges i).1),?_,edges,?_⟩
  · intro i
    rcases hg i with ⟨_,h⟩ | ⟨_,_,u⟩
    · rw [h]
    · exact can_color u
  · intro i
    rcases hg i with ⟨h,e⟩ | ⟨_,t,_⟩
    · exact Or.inl (e.symm ▸ h)
    · exact Or.inr t

end LinkedPathMinor

namespace LinkedPathMinor
variable {V : Type} {G : SimpleGraph V} {k : ℕ}

-- All the parameters are taken directly from the ordered-linkage hypothesis.
structure Bags (G : SimpleGraph V) (k : ℕ) where
  b : ℕ → Set V
  w : ℕ → ℕ
  s : ℕ → V → Fin k
  r : ℕ → V → Fin k
  cover : ∀ x, ∃ i, x ∈ b i
  between : ∀ i j l, i ≤ j → j ≤ l → ∀ x ∈ b i, x ∈ b l → x ∈ b j
  edge : ∀ x y, G.Adj x y → ∃ i, x ∈ b i ∧ y ∈ b i
  slots : ∀ i, Set.InjOn (s i) (b i)
  ranks : ∀ i, Set.InjOn (r (i+1)) (b i ∩ b (i+1))
  height : ∀ i, w i ≤ k
  paths : ∀ i j, i < j → w (i+1) = w j → (∀ z, i < z → z ≤ j → w j ≤ w z) →
    ∃ L : Fin k → Set V, (Pairwise fun a d => Disjoint (L a) (L d)) ∧
      ∀ x ∈ b i, x ∈ b (i+1) → ∀ y ∈ b j, y ∈ b (j-1) → r (i+1) x = r j y →
        x ∈ L (r (i+1) x) ∧ y ∈ L (r (i+1) x) ∧
        (G.induce (L (r (i+1) x))).Connected ∧
        ∀ z ∈ L (r (i+1) x), ∀ t, z ∈ b t → (t ≤ i → z = x) ∧ (j ≤ t → z = y)

namespace Bags
variable (D : Bags G k)

-- Some vertex has its whole interval of bags in a finite window
-- starting at or after a. Otherwise k+1 fresh vertices persist together.
theorem window [Infinite V] (a : ℕ) :
    ∃ v : V, ∃ M : ℕ, ∀ j, j < a ∨ M ≤ j → v ∉ D.b j := by
  classical
  by_contra! h
  let S := (⋃ i ∈ Set.Iio a, D.b i)ᶜ
  have hs : S.Infinite := by
    refine Set.Finite.infinite_compl ((Set.finite_Iio a).biUnion fun i _ => ?_)
    exact Set.Finite.of_injOn (Set.mapsTo_univ _ _) (D.slots i) Set.finite_univ
  let : Infinite S := hs.to_subtype
  let e := Infinite.natEmbedding S
  let x (i : Fin (k+1)) : V := (e i.val).1
  choose start hstart using fun i => D.cover (x i)
  let T := Finset.univ.sup start
  have all_in (i : Fin (k+1)) : x i ∈ D.b T := by
    obtain ⟨j,hj,hmem⟩ := h (x i) T
    have le : T ≤ j := by
      rcases hj with hj | hj
      · exact ((e i.val).2 (Set.mem_iUnion₂.mpr ⟨j,hj,hmem⟩)).elim
      exact hj
    exact D.between _ _ _ (Finset.le_sup (f:=start) (Finset.mem_univ i)) le _ (hstart i) hmem
  have inj : Function.Injective (fun i : Fin (k+1) => D.s T (x i)) := by
    intro i j ij
    exact Fin.ext (e.injective (Subtype.ext (D.slots T (all_in i) (all_in j) ij)))
  have u := Fintype.card_le_of_injective _ inj
  simp at u

abbrev Color (k : ℕ) :=
  Fin (k+1) × Fin (k+1) × Set (Fin k × Fin k × Fin k × Prop × Prop) × Set (Fin k × Fin k)

-- Keep both separator ranks, both membership bits, the edge list
-- in slot coordinates, and both adjacent cut heights.
def color (i : ℕ) : Color k :=
  (⟨D.w i,Nat.lt_succ_of_le (D.height i)⟩,
   ⟨D.w (i+1),Nat.lt_succ_of_le (D.height (i+1))⟩,
   {t | ∃ x ∈ D.b i,
      (D.s i x,D.r i x,D.r (i+1) x,x ∈ D.b (i-1),x ∈ D.b (i+1)) = t},
   {a | ∃ x ∈ D.b i, ∃ y ∈ D.b i, G.Adj x y ∧ (D.s i x,D.s i y) = a})

theorem matching [Infinite V] :
    ∃ (g : ℕ → ℕ) (v : V), StrictMono g ∧ (∀ i, D.color (g i) = D.color i) ∧
      (∀ i, Link D.w i (g i) (g (i+1))) ∧ (∀ i, v ∉ D.b (g i)) := by
  obtain ⟨a,ha⟩ := select D.color D.w D.height
  obtain ⟨v,M,hv⟩ := D.window a
  obtain ⟨g,sm,hc,links,miss⟩ := ha M
  exact ⟨g,v,sm,hc,links,fun i => hv _ (miss i)⟩

theorem same {i j : ℕ} (e : D.color j = D.color i) {x : V} (hx : x ∈ D.b i) :
    ∃ y ∈ D.b j, D.s j y = D.s i x ∧ D.r j y = D.r i x ∧ D.r (j+1) y = D.r (i+1) x ∧
      (y ∈ D.b (j-1) ↔ x ∈ D.b (i-1)) ∧ (y ∈ D.b (j+1) ↔ x ∈ D.b (i+1)) := by
  have h : (D.s i x,D.r i x,D.r (i+1) x,x ∈ D.b (i-1),x ∈ D.b (i+1)) ∈
      (D.color j).2.2.1 := by rw [e]; exact ⟨x,hx,rfl⟩
  obtain ⟨y,hy,t⟩ := h
  simp only [Prod.mk.injEq,eq_iff_iff] at t
  exact ⟨y,hy,t⟩

theorem same_edge {i j : ℕ} (e : D.color j = D.color i) {x y u v : V}
    (hx : x ∈ D.b i) (hy : y ∈ D.b i) (xy : G.Adj x y)
    (hu : u ∈ D.b j) (hv : v ∈ D.b j) (us : D.s j u = D.s i x)
    (vs : D.s j v = D.s i y) : G.Adj u v := by
  have h : (D.s i x,D.s i y) ∈ (D.color j).2.2.2 := by rw [e]; exact ⟨x,hx,y,hy,xy,rfl⟩
  obtain ⟨u',hu',v',hv',h',huv⟩ := h
  obtain ⟨p,q⟩ := Prod.mk.inj huv
  rw [D.slots j hu hu' (us.trans p.symm), D.slots j hv hv' (vs.trans q.symm)]
  exact h'

end Bags
end LinkedPathMinor

namespace LinkedPathMinor
variable {V : Type} {G : SimpleGraph V} {k : ℕ}

-- p i x is the copy of x in bag g(i), and L i x connects it
-- to the next copy whenever x occurs in both consecutive bags.
structure Route (D : Bags G k) where
  g : ℕ → ℕ
  p : ℕ → V → V
  L : ℕ → V → Set V
  v : V
  sm : StrictMono g
  omitted : ∀ i, v ∉ D.b (g i)
  loc : ∀ i x, x ∈ D.b i → p i x ∈ D.b (g i)
  inj : ∀ i, Set.InjOn (p i) (D.b i)
  next : ∀ i x, x ∈ D.b i → p i x ∈ D.b (g i+1) → x ∈ D.b (i+1)
  edge : ∀ i x y, x ∈ D.b i → y ∈ D.b i → G.Adj x y → G.Adj (p i x) (p i y)
  lanes : ∀ i x y, x ∈ D.b i ∩ D.b (i+1) → y ∈ D.b i ∩ D.b (i+1) → x ≠ y →
    Disjoint (L i x) (L i y)
  path : ∀ i x, x ∈ D.b i ∩ D.b (i+1) →
    p i x ∈ L i x ∧ p (i+1) x ∈ L i x ∧ (G.induce (L i x)).Connected ∧
    ∀ z ∈ L i x, ∀ t, z ∈ D.b t → (t ≤ g i → z = p i x) ∧ (g (i+1) ≤ t → z = p (i+1) x)

theorem Bags.route [Infinite V] (D : Bags G k) : Nonempty (Route D) := by
  classical
  obtain ⟨g,v,sm,hc,links,miss⟩ := D.matching
  choose! p mem slot left right prev next using fun i x hx => D.same (hc i) (x:=x) hx
  have wh (i : ℕ) : D.w (g i+1) = D.w (i+1) :=
    congrArg (fun t : Bags.Color k => t.2.1.val) (hc i)
  have wh' (i : ℕ) : D.w (g i) = D.w i :=
    congrArg (fun t : Bags.Color k => t.1.val) (hc i)
  have join (i : ℕ) := D.paths (g i) (g (i+1)) (links i).1
    ((wh i).trans (wh' (i+1)).symm) (by rw [wh']; exact (links i).2)
  choose L disjoint good using join
  refine ⟨⟨g,p,fun i x => L i (D.r (i+1) x),v,sm,miss,mem,?_,
    fun i x hx => (next i x hx).mp,?_,?_,?_⟩⟩
  · intro i x hx y hy e
    exact D.slots i hx hy ((slot i x hx).symm.trans (by rw [e,slot i y hy]))
  · intro i x y hx hy xy
    exact D.same_edge (hc i) hx hy xy (mem i x hx) (mem i y hy) (slot i x hx) (slot i y hy)
  · intro i x y hx hy hne
    exact disjoint i (fun e => hne (D.ranks i hx hy e))
  · intro i x hx
    have h := good i (p i x) (mem i x hx.1) ((next i x hx.1).mpr hx.2)
      (p (i+1) x) (mem (i+1) x hx.2) ((prev (i+1) x hx.2).mpr hx.1)
      ((right i x hx.1).trans (left (i+1) x hx.2).symm)
    rw [right i x hx.1] at h
    exact h

end LinkedPathMinor

namespace LinkedPathMinor.Route
variable {V : Type} {G : SimpleGraph V} {k : ℕ} {D : Bags G k} (R : Route D)
variable {i j : ℕ} {x y z : V}

def branch (x : V) : Set V :=
  {z | (∃ i, x ∈ D.b i ∧ z = R.p i x) ∨
       (∃ i, x ∈ D.b i ∩ D.b (i+1) ∧ z ∈ R.L i x)}

theorem site (i : ℕ) (x : V) (hx : x ∈ D.b i) : R.p i x ∈ R.branch x :=
  Or.inl ⟨i,hx,rfl⟩

theorem inside (i : ℕ) (x : V) (hx : x ∈ D.b i ∩ D.b (i+1)) :
    R.L i x ⊆ R.branch x := fun _ h => Or.inr ⟨i,hx,h⟩

-- A copied vertex still present in a later selected bag carries the
-- same original vertex there. Intervals give all intermediate bags,
-- and the linkage can meet its far boundary only at its endpoint.
theorem carry (ij : i ≤ j) (hx : x ∈ D.b i) :
    R.p i x ∈ D.b (R.g j) → x ∈ D.b j ∧ R.p j x = R.p i x := by
  induction j, ij using Nat.le_induction with
  | base => exact fun _ => ⟨hx,rfl⟩
  | succ j ij ih =>
    intro h
    have old := R.loc i x hx
    have h' := D.between _ _ _ (R.sm.monotone ij) (R.sm.monotone (Nat.le_succ j)) _ old h
    obtain ⟨hj,e⟩ := ih h'
    have hnext : R.p i x ∈ D.b (R.g j+1) :=
      D.between _ _ _ (Nat.le_succ _) (R.sm (Nat.lt_succ_self j)) _ h' h
    have nh := R.next j x hj (e.symm ▸ hnext)
    have link := R.path j x ⟨hj,nh⟩
    exact ⟨nh, ((link.2.2.2 (R.p i x) (e ▸ link.1) _ h).2 le_rfl).symm⟩

theorem point_point (hx : x ∈ D.b i) (hy : y ∈ D.b j) (e : R.p i x = R.p j y) :
    x = y := by
  rcases le_total i j with ij | ji
  · obtain ⟨h,t⟩ := R.carry ij hx (e.symm ▸ R.loc j y hy)
    exact R.inj j h hy (t.trans e)
  · obtain ⟨h,t⟩ := R.carry ji hy (e ▸ R.loc i x hx)
    exact R.inj i hx h (e.trans t.symm)

theorem link_point (hx : x ∈ D.b i ∩ D.b (i+1)) (hy : y ∈ D.b j)
    (h : R.p j y ∈ R.L i x) : x = y := by
  have t := (R.path i x hx).2.2.2 _ h _ (R.loc j y hy)
  rcases le_or_gt j i with ji | ij
  · exact R.point_point hx.1 hy (t.1 (R.sm.monotone ji)).symm
  · exact R.point_point hx.2 hy (t.2 (R.sm.monotone ij)).symm

theorem link_link_le (ij : i < j) (hx : x ∈ D.b i ∩ D.b (i+1))
    (hy : y ∈ D.b j ∩ D.b (j+1)) (a : z ∈ R.L i x) (b : z ∈ R.L j y) : x = y := by
  obtain ⟨t,ht⟩ := D.cover z
  rcases le_total t (R.g j) with hh | hh
  · have e := ((R.path j y hy).2.2.2 z b t ht).1 hh
    exact R.link_point hx hy.1 (e ▸ a)
  · have e := ((R.path i x hx).2.2.2 z a t ht).2 ((R.sm.monotone ij).trans hh)
    exact (R.link_point hy hx.2 (e ▸ b)).symm

theorem disjoint : Pairwise fun x y => Disjoint (R.branch x) (R.branch y) := by
  intro x y ne
  apply Set.disjoint_left.mpr
  intro z a b
  apply ne
  rcases a with ⟨i,hx,e⟩ | ⟨i,hx,t⟩ <;> rcases b with ⟨j,hy,e'⟩ | ⟨j,hy,t'⟩
  · exact R.point_point hx hy (e.symm.trans e')
  · exact (R.link_point hy hx (e ▸ t')).symm
  · exact R.link_point hx hy (e' ▸ t)
  · rcases lt_trichotomy i j with ij | eq | ji
    · exact R.link_link_le ij hx hy t t'
    · subst j
      exact (Set.disjoint_left.mp (R.lanes i x y hx hy ne) t t').elim
    · exact (R.link_link_le ji hy hx t' t).symm

end LinkedPathMinor.Route

namespace LinkedPathMinor.Route
variable {V : Type} {G : SimpleGraph V} {k : ℕ} {D : Bags G k} (R : Route D)
variable {i j : ℕ} {x y z : V}

def point {x : V} {i : ℕ} (h : x ∈ D.b i) : R.branch x := ⟨R.p i x,R.site i x h⟩

theorem reach_link (hx : x ∈ D.b i ∩ D.b (i+1)) (h : z ∈ R.L i x)
    (hz : z ∈ R.branch x) :
    (G.induce (R.branch x)).Reachable (R.point hx.1) ⟨z,hz⟩ := by
  have t := R.path i x hx
  have u := t.2.2.1.preconnected ⟨_,t.1⟩ ⟨z,h⟩
  exact u.map (SimpleGraph.induceHomOfLE G (R.inside i x hx)).toHom

theorem along (ij : i ≤ j) (hx : x ∈ D.b i) (hy : x ∈ D.b j) :
    (G.induce (R.branch x)).Reachable (R.point hx) (R.point hy) := by
  induction j, ij using Nat.le_induction with
  | base => exact SimpleGraph.Reachable.refl _
  | succ j ij ih =>
    have h := D.between i j (j+1) ij (Nat.le_succ j) x hx hy
    exact (ih h).trans (R.reach_link ⟨h,hy⟩ (R.path j x ⟨h,hy⟩).2.1 (R.site _ _ hy))

theorem reach (hx : x ∈ D.b i) (hy : x ∈ D.b j) :
    (G.induce (R.branch x)).Reachable (R.point hx) (R.point hy) := by
  rcases le_total i j with u | u
  · exact R.along u hx hy
  · exact (R.along u hy hx).symm

theorem connected (x : V) : (G.induce (R.branch x)).Connected := by
  obtain ⟨i,hi⟩ := D.cover x
  apply (G.induce (R.branch x)).connected_iff_exists_forall_reachable.mpr
  refine ⟨R.point hi,?_⟩
  rintro ⟨z,hz⟩
  have mem := hz
  rcases mem with ⟨j,hj,e⟩ | ⟨j,hj,t⟩
  · subst z
    exact R.reach hi hj
  · exact (R.reach hi hj.1).trans (R.reach_link hj t hz)

theorem edges (x y : V) (xy : G.Adj x y) :
    ∃ a ∈ R.branch x, ∃ b ∈ R.branch y, G.Adj a b := by
  obtain ⟨i,hx,hy⟩ := D.edge x y xy
  exact ⟨_,R.site i x hx,_,R.site i y hy,R.edge i x y hx hy xy⟩

-- Either the skipped vertex is unused or it lies on a linkage
-- with at least one other vertex in the same branch.
theorem proper : (∃ z, ∀ x, z ∉ R.branch x) ∨ ∃ x, (R.branch x).Nontrivial := by
  by_cases h : ∃ x, R.v ∈ R.branch x
  · obtain ⟨x,hx⟩ := h
    obtain ⟨i,hi⟩ := D.cover x
    exact Or.inr ⟨x,R.v,hx,R.p i x,R.site i x hi,fun e => R.omitted i (e.symm ▸ R.loc i x hi)⟩
  · exact Or.inl ⟨R.v,fun x hx => h ⟨x,hx⟩⟩

end LinkedPathMinor.Route

theorem OMA.solution : OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R1_H2_R3.H1 := by
  rintro V _ G ⟨k,b,w,s,r,cover,between,edge,slots,ranks,height,paths⟩
  let D : LinkedPathMinor.Bags G k := ⟨b,w,s,r,cover,between,edge,slots,ranks,height,paths⟩
  obtain ⟨R⟩ := D.route
  refine ⟨R.branch,⟨R.connected,R.disjoint,R.edges⟩,?_⟩
  rcases R.proper with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
