import OMAStatements.S_mo_350880
import Mathlib

/-!
# No bound for master conditions of a proper forcing of size ℵ₁
Source: https://mathoverflow.net/questions/350880/how-bad-a-proper-forcing-of-size-aleph-1-can-be
Credit: @Cameron-Lyons

Use the ground parameter hypotheses in the statement. For the last
Cohen extension present the tree on the ordinal ω₁ by transport along
e, so the trace is fixed solely by the height. A single old condition
can meet all the named dense traces by enumerating countably many pairs.

To defeat bounds, close the model under projected dense sets and
witnesses for them, and under pointwise lifts of all these operations.
Given a proposed master, run a recursion in the product, keeping the
second component inside the hull and the first below the proposed
master in forcing order. Evaluate all coded functions at a single
index realising the resulting countably many decisions. This produces
an end extension containing a dense set that the candidate misses.
At fixed height failures persist, so we can iterate for any countable
list. Even the base hull has a master, resolving the motivating
end-extension question negatively as well.
-/

namespace OMA.S_mo_350880

open Set Function Filter
open scoped Classical

noncomputable section

/-! ## Names on a countable forcing -/

section

theorem thread {A : Type} (a : A) (H : ℕ → A → A → Prop)
    (h : ∀ n x, ∃ y, H n x y) : ∃ s : ℕ → A, s 0 = a ∧ ∀ n, H n (s n) (s (n+1)) := by
  choose u hu using h
  exact ⟨Nat.rec a u, rfl, fun n => hu n _⟩

variable {P R I K X : Type} [PartialOrder P] [PartialOrder R] [LinearOrder K]

theorem afterCohen (hp : closedPoset P) : cohenProper P := by
  intro C _ _ _ A D hd p h
  obtain ⟨a,ha⟩ := exists_surjective_nat (ℕ × C)
  have step (n : ℕ) (s : A) : ∃ t : A, s.val ≤ t.val ∧
      ∃ d, (a n).2 ≤ d ∧ D (a n).1 d t := by
    obtain ⟨d,hl,t,ht,hst,he⟩ := hd (a n).1 (a n).2 s s.property
    exact ⟨⟨t,ht⟩,hst,d,hl,he⟩
  obtain ⟨s,hz,hs⟩ := thread ⟨p,h⟩ _ step
  obtain ⟨q,hq⟩ := hp (fun n => (s n).val) fun n => (hs n).1
  refine ⟨q, by simpa only [hz] using hq 0, ?_⟩
  intro m c
  obtain ⟨n,hn⟩ := ha (m,c)
  obtain ⟨d,hdn,hdt⟩ := (hs n).2
  rw [hn] at hdn hdt
  exact ⟨d,hdn,s (n+1),(s (n+1)).property,hq _,hdt⟩

end

/-! ## Closure and evaluation at one index -/

section

abbrev Rule (X : Type) := X → X → X → X

variable {I X : Type}

def obeys (G : Set (Rule X)) (M : Set X) :=
  ∀ f ∈ G, ∀ x ∈ M, ∀ y ∈ M, ∀ z ∈ M, f x y z ∈ M

def liftRule (v : X → I → X) (hv : Surjective v) (f : Rule X) : Rule X :=
  fun x y z => surjInv hv fun i => f (v x i) (v y i) (v z i)

theorem addLifts (v : X → I → X) (hv : Surjective v)
    (G : Set (Rule X)) (hc : G.Countable) :
    ∃ H : Set (Rule X), H.Countable ∧ G ⊆ H ∧
      ∀ M, obeys H M → ∀ i, obeys H ((fun x => v x i) '' M) := by
  let L := liftRule v hv
  let H : Set (Rule X) := ⋃ n : ℕ, (L^[n]) '' G
  refine ⟨H, countable_iUnion fun _ => hc.image _, ?_, ?_⟩
  · intro f hf
    exact mem_iUnion.mpr ⟨0,f,hf,rfl⟩
  intro M hM i f hf a ha b hb c hc'
  obtain ⟨x,hx,rfl⟩ := ha
  obtain ⟨y,hy,rfl⟩ := hb
  obtain ⟨z,hz,rfl⟩ := hc'
  have hm : L f ∈ H := by
    obtain ⟨n,g,hg,rfl⟩ := mem_iUnion.mp hf
    exact mem_iUnion.mpr ⟨n+1,g,hg,iterate_succ_apply' L n g⟩
  refine ⟨L f x y z,hM _ hm _ hx _ hy _ hz,?_⟩
  exact congrFun (surjInv_eq hv _) i

theorem limitRules {H : Set (Rule X)} {s : ℕ → Set X}
    (h : ∀ n, s n ⊆ s (n+1))
    (hs : ∀ n, ∀ f ∈ H, ∀ x ∈ s n, ∀ y ∈ s n, ∀ z ∈ s n, f x y z ∈ s (n+1)) :
    obeys H (⋃ n, s n) := by
  have hm : Monotone s := monotone_nat_of_le_succ h
  intro f hf x hx y hy z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  obtain ⟨k,hk⟩ := mem_iUnion.mp hz
  refine mem_iUnion.mpr ⟨max (max i j) k + 1,hs _ f hf x ?_ y ?_ z ?_⟩
  · exact hm (le_max_of_le_left (le_max_left _ _)) hi
  · exact hm (le_max_of_le_left (le_max_right _ _)) hj
  · exact hm (le_max_right _ _) hk

theorem startHull (H : Set (Rule X)) (hH : H.Countable) (a : X) :
    ∃ M : Set X, M.Countable ∧ M.Nonempty ∧ obeys H M := by
  let run : Rule X × X × X × X → X := fun u => u.1 u.2.1 u.2.2.1 u.2.2.2
  let T := fun M : Set X => M ∪ run '' (H ×ˢ M ×ˢ M ×ˢ M)
  let s := fun n : ℕ => T^[n] {a}
  have hs (n : ℕ) : s (n+1) = T (s n) := iterate_succ_apply' _ _ _
  have hc (n : ℕ) : (s n).Countable := by
    induction n with
    | zero => exact countable_singleton _
    | succ n ih =>
      rw [hs]
      exact ih.union ((hH.prod (ih.prod (ih.prod ih))).image _)
  refine ⟨⋃ n, s n, countable_iUnion hc, ⟨a,mem_iUnion.mpr ⟨0,rfl⟩⟩, limitRules ?_ ?_⟩
  · intro n
    rw [hs]
    exact subset_union_left
  intro n f hf x hx y hy z hz
  rw [hs]
  exact Or.inr ⟨(f,x,y,z),⟨hf,hx,hy,hz⟩,rfl⟩

end

/-! ## Dense projections and the first omitted ordinal -/

section

variable {P R I K X : Type} [PartialOrder P] [PartialOrder R] [LinearOrder K]

variable {E : P → R → Filter I} {B : I → Set P}

def projection (E : P → R → Filter I) (f : I → K) (t : R) :=
  {p : P | ∃ s, t ≤ s ∧ ∃ k, {i | f i = k} ∈ E p s}

omit [LinearOrder K] in
theorem denseProjection (h : presentation K E B) (f : I → K) (t : R) :
    dense (projection E f t) := by
  intro p
  have : ∃ k, {i | f i = k}ᶜ ∉ E p t := by
    by_contra! h0
    have hi := h.2.2.1 p t (fun k => {i | f i = k}ᶜ) h0
    have := (h.1 p t).1
    obtain ⟨i,hi⟩ := Filter.nonempty_of_mem hi
    exact (mem_iInter.mp hi (f i)) rfl
  obtain ⟨k,hk⟩ := this
  obtain ⟨q,s,hpq,hts,hq⟩ := h.2.2.2.1 p t _ hk
  exact ⟨q,⟨s,hts,k,hq⟩,hpq⟩

theorem firstGap {o : X → K} {M : Set X} (hk : omegaOne K) (hc : M.Countable)
    (h : ∀ x ∈ M, ∀ k ≤ o x, k ∈ o '' M) :
    ∃ δ : K, o '' M = Iio δ := by
  have hn : (o '' M)ᶜ.Nonempty := by
    by_contra! e
    exact hk.2.2 ((hc.image o).mono fun k _ => by
      by_contra h0
      exact (Set.nonempty_iff_ne_empty.mp ⟨k,h0⟩) e)
  obtain ⟨δ,hδ,hmin⟩ := hk.1.has_min _ hn
  refine ⟨δ,Set.ext fun k => ⟨?_,?_⟩⟩
  · rintro ⟨x,hx,rfl⟩
    exact lt_of_not_ge fun ge => hδ (h x hx _ ge)
  · intro hl
    by_contra he
    exact hmin k he hl

end

/-! ## Skolem functions and the ordinal trace -/

section

variable {P R I K X : Type} [PartialOrder P] [PartialOrder R] [LinearOrder K]

variable {E : P → R → Filter I} {B : I → Set P} {e : K ≃ P}
    {o : X → K} {d : X → Set P} {r : X → R} {v : X → I → X}

theorem restrictRules {G H : Set (Rule X)} {M : Set X}
    (h : obeys H M) (hs : G ⊆ H) : obeys G M :=
  fun f hf => h f (hs hf)

theorem basicRules (e : K ≃ P) (ho : Surjective o) (d : X → Set P)
    (F : Set (X → X → X)) (hc : F.Countable) (hk : omegaOne K) :
    ∃ G : Set (Rule X), G.Countable ∧ ∀ M, obeys G M →
      stable F M ∧ (∀ x ∈ M, ∀ k ≤ o x, k ∈ o '' M) ∧
      ∀ x ∈ M, dense (d x) → ∀ y ∈ M,
        ∃ z ∈ M, e (o y) ≤ e (o z) ∧ e (o z) ∈ d x := by
  have h₀ (k : K) := (hk.2.1 k).exists_eq_range ⟨k,le_rfl⟩
  choose a ha using h₀
  have chooseDense (x y : X) : ∃ z, dense (d x) → e (o y) ≤ e (o z) ∧ e (o z) ∈ d x := by
    by_cases h : dense (d x)
    · obtain ⟨p,hp,hq⟩ := h (e (o y))
      obtain ⟨z,hz⟩ := ho (e.symm p)
      exact ⟨z,fun _ => by simpa only [hz,e.apply_symm_apply] using And.intro hq hp⟩
    exact ⟨x,fun he => (h he).elim⟩
  choose pick hpick using chooseDense
  let ordRule : ℕ → Rule X := fun n x _ _ => surjInv ho (a (o x) n)
  let sk : (X → X → X) → Rule X := fun f x y _ => f x y
  let G := insert (sk pick) (range ordRule ∪ sk '' F)
  refine ⟨G,((countable_range _).union (hc.image _)).insert _,?_⟩
  intro M hm
  refine ⟨?_,?_,?_⟩
  · intro f hf x hx y hy
    exact hm (sk f) (Or.inr (Or.inr ⟨f,hf,rfl⟩)) x hx y hy y hy
  · intro x hx k h
    have hm' : k ∈ range (a (o x)) := (ha (o x)) ▸ (show k ∈ Iic (o x) from h)
    obtain ⟨n,rfl⟩ := hm'
    exact ⟨ordRule n x x x,hm _ (Or.inr (Or.inl (mem_range_self _))) _ hx _ hx _ hx,
      surjInv_eq ho _⟩
  · intro x hx h y hy
    exact ⟨pick x y,hm _ (mem_insert _ _) _ hx _ hy _ hy,hpick x y h⟩

end

/-! ## Rules for the product -/

section

variable {P R I K X : Type} [PartialOrder P] [PartialOrder R] [LinearOrder K]

variable {E : P → R → Filter I} {B : I → Set P} {e : K ≃ P}
    {o : X → K} {d : X → Set P} {r : X → R} {v : X → I → X}

def equipped (e : K ≃ P) (E : P → R → Filter I) (B : I → Set P)
    (o : X → K) (d : X → Set P) (r : X → R) (v : X → I → X) (M : Set X) :=
  (∀ x ∈ M, ∃ y ∈ M, v y = fun _ => x) ∧
  (∃ y ∈ M, ∀ i, d (v y i) = (B i)ᶜ) ∧
  (∀ x ∈ M, ∀ y ∈ M, ∃ z ∈ M,
    d z = projection E (o ∘ v x) (r y)) ∧
  ∀ x ∈ M, ∀ y ∈ M, ∀ z ∈ M, e (o z) ∈ projection E (o ∘ v x) (r y) →
    ∃ a ∈ M, ∃ b ∈ M, r y ≤ r a ∧ {i | o (v x i) = o b} ∈ E (e (o z)) (r a)

omit [PartialOrder P] [LinearOrder K] in
theorem setup (e : K ≃ P) (E : P → R → Filter I) (B : I → Set P)
    (ho : Surjective o) (hd : Surjective d) (hr : Surjective r) (hv : Surjective v) :
    ∃ G : Set (Rule X), G.Countable ∧ ∀ M, M.Nonempty → obeys G M →
      equipped e E B o d r v M := by
  have sel (x y z : X) : ∃ u : X × X,
      e (o z) ∈ projection E (o ∘ v x) (r y) →
      r y ≤ r u.1 ∧ {i | o (v x i) = o u.2} ∈ E (e (o z)) (r u.1) := by
    by_cases h : e (o z) ∈ projection E (o ∘ v x) (r y)
    · obtain ⟨s,hs,k,hk⟩ := h
      obtain ⟨a,ha⟩ := hr s
      obtain ⟨b,hb⟩ := ho k
      exact ⟨(a,b),fun _ => by dsimp; rw [ha,hb]; exact ⟨hs,hk⟩⟩
    exact ⟨(x,x),fun he => (h he).elim⟩
  choose u hu using sel
  let c : Rule X := fun x _ _ => surjInv hv (fun _ => x)
  let w : Rule X := fun _ _ _ => surjInv hv (fun i => surjInv hd (B i)ᶜ)
  let m : Rule X := fun x y _ => surjInv hd (projection E (o ∘ v x) (r y))
  let a : Rule X := fun x y z => (u x y z).1
  let b : Rule X := fun x y z => (u x y z).2
  let G : Set (Rule X) := {c,w,m,a,b}
  refine ⟨G,by simp [G],?_⟩
  rintro M ⟨t,ht⟩ h
  refine ⟨?_,⟨w t t t,h w (by simp [G]) t ht t ht t ht,?_⟩,?_,?_⟩
  · intro x hx
    exact ⟨c x t t,h c (by simp [G]) x hx t ht t ht,surjInv_eq hv _⟩
  · intro i
    unfold w
    rw [surjInv_eq hv,surjInv_eq hd]
  · intro x hx y hy
    exact ⟨m x y t,h m (by simp [G]) x hx y hy t ht,surjInv_eq hd _⟩
  · intro x hx y hy z hz he
    exact ⟨a x y z,h a (by simp [G]) x hx y hy z hz,b x y z,
      h b (by simp [G]) x hx y hy z hz,hu x y z he⟩

end

/-! ## Simultaneous decisions -/

section

variable {P R I K X : Type} [PartialOrder P] [PartialOrder R] [LinearOrder K]

variable {E : P → R → Filter I} {B : I → Set P} {e : K ≃ P}
    {o : X → K} {d : X → Set P} {r : X → R} {v : X → I → X}
variable {M : Set X} {q : P}

omit [LinearOrder K] in
/-- A master in the first factor suffices to decide one ordinal name
in the product while retaining a tail condition in the model. -/
theorem decideOne (h : presentation K E B) (g : equipped e E B o d r v M)
    (hm : master e o d M q) (x : M) (p : P) (hp : q ≤ p) (y : M) :
    ∃ t : P, ∃ a : M, p ≤ t ∧ r y ≤ r a ∧
      {i | o (v x i) ∈ o '' M} ∈ E t (r a) := by
  obtain ⟨z,hz,hz'⟩ := g.2.2.1 x x.property y y.property
  have hd : dense (d z) := hz' ▸ denseProjection h (o ∘ v x) (r y)
  obtain ⟨u,hu,hu',t,ht,hl⟩ := hm z hz hd p hp
  rw [hz'] at hu'
  obtain ⟨a,ha,b,hb,he,hf⟩ := g.2.2.2 _ x.property _ y.property _ hu hu'
  have ht' : {i | o (v x i) = o b} ∈ E t (r a) :=
    (h.2.1 _ _ _ _ hl le_rfl) hf
  exact ⟨t,⟨a,ha⟩,ht,he,mem_of_superset ht' fun i hi => ⟨b,hb,Eq.symm hi⟩⟩

omit [LinearOrder K] in
theorem guide (h : presentation K E B) (g : equipped e E B o d r v M)
    (hp : closedPoset P) (hr : closedPoset R)
    (hc : M.Countable) (hne : M.Nonempty) (hm : master e o d M q) :
    ∃ t : P, q ≤ t ∧ ∃ a : R, ∀ x ∈ M,
      {i | o (v x i) ∈ o '' M} ∈ E t a ∧
      (compat t (e (o x)) → e (o x) ≤ t) := by
  obtain ⟨f,hf⟩ := hc.exists_surjective hne
  let A := Ici q × M
  let p : A → P := fun w => w.1.val
  let s : A → R := fun w => r w.2.val
  have step (n : ℕ) (u : A) : ∃ w : A,
      p u ≤ p w ∧ s u ≤ s w ∧
      {i | o (v (f n) i) ∈ o '' M} ∈ E (p w) (s w) ∧
      (compat (p w) (e (o (f n))) → e (o (f n)) ≤ p w) := by
    obtain ⟨t,a,ht,ha,hd⟩ := decideOne h g hm (f n) (p u) u.1.property u.2
    have hqt : q ≤ t := le_trans u.1.property ht
    by_cases hl : compat t (e (o (f n)))
    · obtain ⟨z,hz,hz'⟩ := hl
      exact ⟨(⟨z,hqt.trans hz⟩,a),ht.trans hz,ha,h.2.1 _ _ _ _ hz le_rfl hd,fun _ => hz'⟩
    exact ⟨(⟨t,hqt⟩,a),ht,ha,hd,fun he => (hl he).elim⟩
  obtain ⟨w,_,hw⟩ := thread (⟨q,le_rfl⟩,f 0) _ step
  obtain ⟨t,ht⟩ := hp (p ∘ w) fun n => (hw n).1
  obtain ⟨a,ha⟩ := hr (s ∘ w) fun n => (hw n).2.1
  refine ⟨t,le_trans (w 0).1.property (ht 0),a,?_⟩
  intro x hx
  obtain ⟨n,hn⟩ := hf ⟨x,hx⟩
  have hxn : x = (f n).val := congrArg Subtype.val hn.symm
  rw [hxn]
  refine ⟨h.2.1 _ _ _ _ (ht (n+1)) (ha (n+1)) (hw n).2.2.1,?_⟩
  rintro ⟨b,hb,hb'⟩
  exact ((hw n).2.2.2 ⟨b,(ht _).trans hb,hb'⟩).trans (ht _)

end

/-! ## An end extension spoiling a master -/

section

variable {P R I K X : Type} [PartialOrder P] [PartialOrder R] [LinearOrder K]

variable {E : P → R → Filter I} {B : I → Set P} {e : K ≃ P}
    {o : X → K} {d : X → Set P} {r : X → R} {v : X → I → X}
variable {M : Set X} {q : P}

omit [LinearOrder K] in
/-- Realise the countably many decisions and copy the branch in one
evaluation. The complement of the branch is the new dense set. -/
theorem spoil (h : presentation K E B) (g : equipped e E B o d r v M)
    (hp : closedPoset P) (hr : closedPoset R)
    (hc : M.Countable) (hne : M.Nonempty) (hm : master e o d M q) :
    ∃ i : I, let N := (fun x => v x i) '' M
             M ⊆ N ∧ o '' N = o '' M ∧ ¬master e o d N q := by
  obtain ⟨t,hqt,a,ha⟩ := guide h g hp hr hc hne hm
  have hn := (h.1 t a).1
  have hi := (h.1 t a).2
  have all : (⋂ x ∈ M, {i | o (v x i) ∈ o '' M ∧
      (compat t (e (o x)) → e (o x) ∈ B i)}) ∈ E t a := by
    apply (countable_bInter_mem hc).mpr
    intro x hx
    refine inter_mem (ha x hx).1 ?_
    by_cases h0 : compat t (e (o x))
    · have he := h.2.1 _ _ a a ((ha x hx).2 h0) le_rfl (h.2.2.2.2.1 (e (o x)) a)
      exact mem_of_superset he fun _ hm _ => hm
    exact mem_of_superset univ_mem fun _ _ he => (h0 he).elim
  obtain ⟨i,hii⟩ := Filter.nonempty_of_mem all
  have he (x : X) (hx : x ∈ M) : o (v x i) ∈ o '' M ∧
      (compat t (e (o x)) → e (o x) ∈ B i) := mem_iInter₂.mp hii x hx
  let N := (fun x => v x i) '' M
  have sub : M ⊆ N := by
    intro x hx
    obtain ⟨y,hy,hy'⟩ := g.1 x hx
    exact ⟨y,hy,congrFun hy' i⟩
  have eq : o '' N = o '' M := by
    refine Subset.antisymm ?_ (image_mono sub)
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact (he x hx).1
  refine ⟨i,sub,eq,?_⟩
  intro hm'
  obtain ⟨w,hw,hw'⟩ := g.2.1
  have hD : dense (d (v w i)) := by rw [hw']; exact h.2.2.2.2.2 i
  obtain ⟨y,hy,hy',hc'⟩ := hm' (v w i) ⟨w,hw,rfl⟩ hD t hqt
  have hmy : o y ∈ o '' M := eq ▸ (show o y ∈ o '' N from ⟨y,hy,rfl⟩)
  obtain ⟨x,hx,hxy⟩ := hmy
  rw [hw',← hxy] at hy'
  rw [← hxy] at hc'
  exact hy' ((he x hx).2 hc')

omit [LinearOrder K] in
theorem persists {N : Set X} (hm : ¬master e o d M q)
    (h : M ⊆ N) (ho : o '' N = o '' M) : ¬master e o d N q := by
  intro hn
  apply hm
  intro x hx hd t ht
  obtain ⟨y,hy,hy',hc⟩ := hn x (h hx) hd t ht
  have hy0 : o y ∈ o '' M := ho ▸ (show o y ∈ o '' N from ⟨y,hy,rfl⟩)
  obtain ⟨z,hz,hz'⟩ := hy0
  exact ⟨z,hz,hz'.symm ▸ hy',hz'.symm ▸ hc⟩

end

/-! ## Eliminating a countable list -/

section

variable {P R I K X : Type} [PartialOrder P] [PartialOrder R] [LinearOrder K]

variable {E : P → R → Filter I} {B : I → Set P} {e : K ≃ P}
    {o : X → K} {d : X → Set P} {r : X → R} {v : X → I → X}

omit [LinearOrder K] in
theorem noList {H : Set (Rule X)} {M : Set X}
    (hc : M.Countable) (hne : M.Nonempty) (hM : obeys H M)
    (enough : ∀ S, S.Nonempty → obeys H S → equipped e E B o d r v S)
    (lifted : ∀ S, obeys H S → ∀ i, obeys H ((fun x => v x i) '' S))
    (h : presentation K E B) (hp : closedPoset P) (hr : closedPoset R)
    (f : ℕ → P) :
    ∃ N : Set X, M ⊆ N ∧ N.Countable ∧ obeys H N ∧
      o '' N = o '' M ∧ ∀ n, ¬master e o d N (f n) := by
  let A := {S : Set X // M ⊆ S ∧ S.Countable ∧ obeys H S ∧ o '' S = o '' M}
  have step (n : ℕ) (S : A) : ∃ T : A, S.val ⊆ T.val ∧ ¬master e o d T.val (f n) := by
    by_cases hm : master e o d S.val (f n)
    · obtain ⟨hm0,hs,hs',ho⟩ := S.property
      have hne' := hne.mono hm0
      obtain ⟨i,hsub,he,hbad⟩ := spoil h (enough _ hne' hs') hp hr hs hne' hm
      exact ⟨⟨_,hm0.trans hsub,hs.image _,lifted _ hs' i,he.trans ho⟩,hsub,hbad⟩
    exact ⟨S,Subset.rfl,hm⟩
  obtain ⟨s,_,hs⟩ := thread ⟨M,Subset.rfl,hc,hM,rfl⟩ _ step
  let N := ⋃ n, (s n).val
  have hi (n : ℕ) : (s n).val ⊆ N := subset_iUnion (fun k => (s k).val) n
  have hmn : M ⊆ N := (s 0).property.1.trans (hi 0)
  have he : o '' N = o '' M := by
    refine Subset.antisymm ?_ (image_mono hmn)
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    rw [← (s n).property.2.2.2]
    exact ⟨x,hn,rfl⟩
  refine ⟨N,hmn,countable_iUnion (fun n => (s n).property.2.1),?_,he,?_⟩
  · apply limitRules (s := fun n => (s n).val) (fun n => (hs n).1)
    intro n a ha x hx y hy z hz
    exact (hs n).1 ((s n).property.2.2.1 _ ha _ hx _ hy _ hz)
  intro n
  exact persists (hs n).2 (hi _) (he.trans (s (n+1)).property.2.2.2.symm)

end

/-! ## A master for the original hull -/

section

variable {P R I K X : Type} [PartialOrder P] [PartialOrder R] [LinearOrder K]

variable {E : P → R → Filter I} {B : I → Set P} {e : K ≃ P}
    {o : X → K} {d : X → Set P} {r : X → R} {v : X → I → X}

omit [LinearOrder K] in
theorem baseMaster {M : Set X} (hp : closedPoset P) (hc : M.Countable) (hne : M.Nonempty)
    (h : ∀ x ∈ M, dense (d x) → ∀ y ∈ M, ∃ z ∈ M,
      e (o y) ≤ e (o z) ∧ e (o z) ∈ d x) : ∃ q, master e o d M q := by
  obtain ⟨f,hf⟩ := hc.exists_surjective hne
  let p := fun x : M => e (o x)
  have step (n : ℕ) (y : M) : ∃ z : M, p y ≤ p z ∧
      (dense (d (f n)) → p z ∈ d (f n)) := by
    by_cases hd : dense (d (f n))
    · obtain ⟨z,hz,hy,he⟩ := h _ (f n).property hd _ y.property
      exact ⟨⟨z,hz⟩,hy,fun _ => he⟩
    exact ⟨y,le_rfl,fun he => (hd he).elim⟩
  obtain ⟨s,_,hs⟩ := thread (f 0) _ step
  obtain ⟨q,hq⟩ := hp (p ∘ s) (fun n => (hs n).1)
  refine ⟨q,?_⟩
  intro x hx hd t ht
  obtain ⟨n,hn⟩ := hf ⟨x,hx⟩
  have he : x = (f n).val := congrArg Subtype.val hn.symm
  rw [he] at hd ⊢
  exact ⟨s (n+1),(s (n+1)).property,(hs n).2 hd,t,le_rfl,(hq _).trans ht⟩

end

end

end OMA.S_mo_350880

open OMA.S_mo_350880 Set

theorem OMA.solution : type_of% @OMA.S_mo_350880.main := by
  intro K P R I _ _ _ _ e E B hk hp hr h
  refine ⟨afterCohen hp,?_⟩
  intro X o d r v ho hd hr' hv F hc
  obtain ⟨A,hA,base⟩ := basicRules e ho d F hc hk
  obtain ⟨G,hG,eqp⟩ := setup e E B ho hd hr' hv
  obtain ⟨H,hH,hsub,hl⟩ := addLifts v hv _ (hA.union hG)
  have hA' : A ⊆ H := subset_union_left.trans hsub
  have hG' : G ⊆ H := subset_union_right.trans hsub
  obtain ⟨a,_⟩ := hd ∅
  obtain ⟨M,hcM,hne,hm⟩ := startHull H hH a
  obtain ⟨hF,hinit,hdens⟩ := base _ (restrictRules hm hA')
  obtain ⟨δ,hδ⟩ := firstGap hk hcM hinit
  refine ⟨δ,M,hcM,hF,hδ,baseMaster hp hcM hne hdens,?_⟩
  intro b
  obtain ⟨k,hk'⟩ := (hk.2.1 b).exists_eq_range ⟨b,le_rfl⟩
  obtain ⟨N,hMN,hcN,hn,htrace,hbad⟩ := noList hcM hne hm
    (fun S hn hs => eqp S hn (restrictRules hs hG')) hl h hp hr (e ∘ k)
  refine ⟨N,hMN,hcN,(base _ (restrictRules hn hA')).1,htrace.trans hδ,?_⟩
  intro j hj
  have hj' : j ∈ range k := hk' ▸ (show j ∈ Iic b from hj)
  obtain ⟨n,rfl⟩ := hj'
  exact hbad n
