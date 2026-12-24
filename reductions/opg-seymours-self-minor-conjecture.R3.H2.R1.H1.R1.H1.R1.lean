import OMAReductions.R_opg_seymours_self_minor_conjecture_R3_H2_R1_H1_R1

-- Reduction opg-seymours-self-minor-conjecture.R3.H2.R1.H1.R1.H1.R1 of step opg-seymours-self-minor-conjecture.R3.H2.R1.H1.R1.H1
-- Credit: @tjark

namespace OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R1_H1_R1_H1_R1

/-!
# Separate the root component and exclude large clique minors

A clique minor as large as the first piece suffices for comparison.
In the connected case one can attach the root to a branch and permute
the branches. Thus a bad tail excludes a fixed finite clique minor.
An increasing homogeneous subsequence synchronizes comparisons of
the root components with comparisons of the complementary graphs.
-/
open SimpleGraph Set


variable {V : Type} {G : SimpleGraph V} {X Y : Set V}

/-- Connected subsets cannot cross a closed cut. -/
lemma trapped (hc : (G.induce X).Connected) (h : (X ∩ Y).Nonempty)
    (step : ∀ a ∈ X, a ∈ Y → ∀ b ∈ X, G.Adj a b → b ∈ Y) : X ⊆ Y := by
  obtain ⟨u,hu,hy⟩ := h
  have move {a b : X} (p : (G.induce X).Walk a b) (ha : a.val ∈ Y) : b.val ∈ Y := by
    induction p with
    | nil => exact ha
    | @cons a b c e p ih => exact ih (step _ a.property ha _ b.property e)
  intro v hv
  obtain ⟨p⟩ := hc.preconnected (⟨u,hu⟩ : X) ⟨v,hv⟩
  exact move p hy

lemma component (G : SimpleGraph V) (x : V) (hx : x ∈ X) :
    ∃ Y ⊆ X, x ∈ Y ∧ (G.induce Y).Connected ∧
      ∀ a ∈ Y, ∀ b ∈ X, G.Adj a b → b ∈ Y := by
  let C := (G.induce X).connectedComponentMk ⟨x,hx⟩
  let Y : Set V := Subtype.val '' C.supp
  refine ⟨Y, ?_, ⟨⟨x,hx⟩,ConnectedComponent.connectedComponentMk_mem,rfl⟩,?_,?_⟩
  · rintro _ ⟨v,_,rfl⟩
    exact v.property
  · let f : C.toSimpleGraph →g G.induce Y :=
      ⟨fun v => ⟨v.val.val, v.val, v.property, rfl⟩, fun h => h⟩
    exact C.connected_toSimpleGraph.map f (by rintro ⟨_,v,hv,rfl⟩; exact ⟨⟨v,hv⟩,rfl⟩)
  · rintro _ ⟨v,hv,rfl⟩ b hb e
    exact ⟨⟨b,hb⟩,(C.mem_supp_congr_adj (show (G.induce X).Adj v ⟨b,hb⟩ from e)).mp hv,rfl⟩

open Filter
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-seymours-self-minor-conjecture.R3.H3.R3.H2.R1.H1.R1.lean#L45-L68 (via LTS Wiki)
-- Credit: @tjark. Use the ordered version to synchronize the two comparisons.
lemma thin (R : ℕ → ℕ → Prop) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ((∀ i j, i < j → R (f i) (f j)) ∨
      ∀ i j, i < j → ¬ R (f i) (f j)) := by
  let U := (Ultrafilter.of (cofinite : Filter ℕ)).toFilter
  have select (S : ℕ → ℕ → Prop) (large : ∀ᶠ i in U, ∀ᶠ j in U, S i j) :
      ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ i j, i < j → S (f i) (f j) := by
    let P (i : ℕ) := ∀ᶠ j in U, S i j
    let T (i j : ℕ) := i < j ∧ S i j
    have extend (s : Finset ℕ) (h : ∀ i ∈ s, P i) : ∃ j, P j ∧ ∀ i ∈ s, T i j := by
      apply (large.and ((eventually_all_finset s).mpr ?_)).exists
      intro i hi
      have far : ∀ᶠ j in cofinite, i < j := by
        rw [eventually_cofinite]
        exact (finite_Iic i).subset (fun j hj => le_of_not_gt hj)
      exact (far.filter_mono (Ultrafilter.of_le cofinite)).and (h i hi)
    obtain ⟨f,_,ht⟩ := exists_seq_of_forall_finset_exists P T extend
    exact ⟨f,fun _ _ h => (ht _ _ h).1,fun i j h => (ht i j h).2⟩
  have alt : ∀ᶠ i in U, (∀ᶠ j in U, R i j) ∨ (∀ᶠ j in U, ¬ R i j) :=
    Eventually.of_forall fun i => Ultrafilter.eventually_or.mp (Eventually.of_forall fun j => em _)
  rcases Ultrafilter.eventually_or.mp alt with h | h
  · obtain ⟨f,m,t⟩ := select R h
    exact ⟨f,m,Or.inl t⟩
  · obtain ⟨f,m,t⟩ := select (fun i j => ¬ R i j) h
    exact ⟨f,m,Or.inr t⟩
lemma capture (h : (G.induce Y).Connected) (a b : V) (ha : a ∈ X) (hb : b ∈ Y)
    (B : V → Set V)
    (hc : ∀ x ∈ X, (G.induce (B x)).Connected ∧ B x ⊆ Y)
    (hd : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (B x) (B y))
    (he : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∃ z ∈ B x, ∃ w ∈ B y, G.Adj z w) :
    ∃ M : V → Set V, (∀ x ∈ X, (G.induce (M x)).Connected ∧ M x ⊆ Y) ∧
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ X, ∀ y ∈ X, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧ b ∈ M a := by
  classical
  let T := ⋃ i ∈ X, B i
  have attach : ∃ i ∈ X, ∃ S ⊆ Y, b ∈ S ∧ B i ⊆ S ∧ (G.induce S).Connected ∧
      ∀ j ∈ X, i ≠ j → Disjoint S (B j) := by
    by_cases bt : b ∈ T
    · obtain ⟨i,hi,m⟩ := mem_iUnion₂.mp bt
      exact ⟨i,hi,B i,(hc i hi).2,m,Subset.rfl,(hc i hi).1,hd i hi⟩
    obtain ⟨P,s,m,c,t⟩ := component G b (show b ∈ Y \ T from ⟨hb,bt⟩)
    have cross : ∃ x ∈ P, ∃ y ∈ T, G.Adj x y := by
      by_contra! no
      have sub : Y ⊆ P := trapped h ⟨b,hb,m⟩ (fun x _ hx y hy e =>
        t x hx y ⟨hy,fun z => no x hx y z e⟩ e)
      obtain ⟨v⟩ := (hc a ha).1.nonempty
      exact (s (sub ((hc a ha).2 v.property))).2 (mem_biUnion ha v.property)
    obtain ⟨x,hx,y,hy,e⟩ := cross
    obtain ⟨i,hi,yi⟩ := mem_iUnion₂.mp hy
    refine ⟨i,hi,P ∪ B i, union_subset (s.trans sdiff_subset) (hc i hi).2,
      Or.inl m, subset_union_right, connected_induce_union c.preconnected
        (hc i hi).1.preconnected hx yi e,?_⟩
    intro j hj ne
    apply Set.disjoint_left.mpr
    rintro z (p|q) r
    · exact (s p).2 (mem_biUnion hj r)
    · exact Set.disjoint_left.mp (hd i hi j hj ne) q r
  obtain ⟨i,hi,S,sy,bs,sub,cs,sep⟩ := attach
  let C (x : V) := if x = i then S else B x
  have inc (x : V) : B x ⊆ C x := by unfold C; split <;> subst_vars <;> first | exact sub | exact Subset.rfl
  have d (x) (hx : x ∈ X) (y) (hy : y ∈ X) (ne : x ≠ y) : Disjoint (C x) (C y) := by
    unfold C
    split <;> split <;> subst_vars
    · contradiction
    · exact sep _ hy ne
    · exact (sep _ hx ne.symm).symm
    · exact hd _ hx _ hy ne
  let f := Equiv.swap a i
  have maps (x) (hx : x ∈ X) : f x ∈ X := by
    by_cases xa : x = a
    · simpa [f,xa] using hi
    by_cases xi : x = i
    · simpa [f,xi] using ha
    simpa only [f,Equiv.swap_apply_of_ne_of_ne xa xi] using hx
  refine ⟨fun x => C (f x),?_,fun x hx y hy ne => d _ (maps x hx) _ (maps y hy) (f.injective.ne ne),?_,?_⟩
  · intro x hx
    change (G.induce (C (f x))).Connected ∧ C (f x) ⊆ Y
    have go (T : Set V) (eq : C (f x) = T) (ht : (G.induce T).Connected ∧ T ⊆ Y) :
        (G.induce (C (f x))).Connected ∧ C (f x) ⊆ Y := by subst T; exact ht
    by_cases e : f x = i
    · exact go S (if_pos e) ⟨cs,sy⟩
    · exact go (B (f x)) (if_neg e) (hc _ (maps x hx))
  · intro x hx y hy e
    obtain ⟨z,hz,w,hw,a⟩ := he _ (maps x hx) _ (maps y hy) (f.injective.ne e.ne)
    exact ⟨z,inc _ hz,w,inc _ hw,a⟩
  · simpa [f,C] using bs
/-- Unrooted comparisons under a uniform finite clique-minor exclusion. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (s : ℕ → Set V),
    (∀ i, (s i).Finite) →
    (∃ A : Set V, A.Finite ∧ ∀ j, ¬∃ M : V → Set V,
      (∀ x ∈ A, (G.induce (M x)).Connected ∧ M x ⊆ s j) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w)) →
    ∃ i j, i < j ∧ ∃ M : V → Set V,
      (∀ x ∈ s i, (G.induce (M x)).Connected ∧ M x ⊆ s j) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w)

/-- Rooted comparisons only for connected pieces excluding a fixed finite clique minor. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (s : ℕ → Set V) (l : ℕ → V),
    (∀ i, (s i).Finite ∧ l i ∈ s i ∧ (G.induce (s i)).Connected) →
    (∃ A : Set V, A.Finite ∧ ∀ j, ¬∃ M : V → Set V,
      (∀ x ∈ A, (G.induce (M x)).Connected ∧ M x ⊆ s j) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w)) →
    ∃ i j, i < j ∧ ∃ M : V → Set V,
      (∀ x ∈ s i, (G.induce (M x)).Connected ∧ M x ⊆ s j) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧ l j ∈ M (l i)

theorem main : H1 → H2 → OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R1_H1_R1.H1 := by
  classical
  intro plain rooted V G s l hs _
  choose C sub mem conn closed using fun i => component G _ (hs i).2
  let D (i : ℕ) := s i \ C i
  let K (A T : Set V) := ∃ M : V → Set V,
      (∀ x ∈ A, (G.induce (M x)).Connected ∧ M x ⊆ T) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w)
  let P (i j : ℕ) := ∃ M : V → Set V,
      (∀ x ∈ D i, (G.induce (M x)).Connected ∧ M x ⊆ D j) ∧
      (∀ x ∈ D i, ∀ y ∈ D i, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ D i, ∀ y ∈ D i, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w)
  have pair (f : ℕ → ℕ) : ∃ i j, i < j ∧ P (f i) (f j) := by
    have fin (i) : (D i).Finite := (hs i).1.subset sdiff_subset
    by_cases h : ∃ j, K (D (f 0)) (D (f (j+1)))
    · obtain ⟨j,M,a,b,c⟩ := h
      exact ⟨0,j+1,Nat.zero_lt_succ _,M,a,b,fun x hx y hy e => c _ hx _ hy e.ne⟩
    push Not at h
    obtain ⟨i,j,lt,m⟩ := plain V G (fun i => D (f (i+1))) (fun _ => fin _)
      ⟨_,fin (f 0),h⟩
    exact ⟨i+1,j+1,Nat.succ_lt_succ lt,m⟩
  obtain ⟨f,mono,yes|no⟩ := thin P
  case inr =>
    obtain ⟨i,j,lt,a⟩ := pair f
    exact (no i j lt a).elim
  let Q (i j : ℕ) := ∃ M : V → Set V,
      (∀ x ∈ C i, (G.induce (M x)).Connected ∧ M x ⊆ C j) ∧
      (∀ x ∈ C i, ∀ y ∈ C i, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ C i, ∀ y ∈ C i, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧ l j ∈ M (l i)
  have ex : ∃ i j, i < j ∧ Q (f i) (f j) := by
    have fin (i) := (hs i).1.subset (sub i)
    by_cases h : ∃ j, K (C (f 0)) (C (f (j+1)))
    · obtain ⟨j,M,a,b,c⟩ := h
      exact ⟨0,j+1,Nat.zero_lt_succ _,capture (conn _) _ _ (mem _) (mem _) M a b c⟩
    push Not at h
    obtain ⟨i,j,lt,m⟩ := rooted V G (fun i => C (f (i+1))) (fun i => l (f (i+1)))
      (fun _ => ⟨fin _,mem _,conn _⟩) ⟨_,fin (f 0),h⟩
    exact ⟨i+1,j+1,Nat.succ_lt_succ lt,m⟩
  obtain ⟨i,j,lt,B,b,d,e,r⟩ := ex
  obtain ⟨A,a,k,t⟩ := yes i j lt
  let M (x : V) := if x ∈ C (f i) then B x else A x
  have sep {x y : V} (hx : x ∈ C (f i)) (hy : y ∈ D (f i)) : Disjoint (B x) (A y) :=
    Set.disjoint_left.mpr fun _ u v => ((a _ hy).2 v).2 ((b _ hx).2 u)
  refine ⟨f i,f j,mono lt,M,?_,?_,?_,by simpa [M,mem] using r⟩
  · intro x hx
    have go (T : Set V) (eq : M x = T) (ht : (G.induce T).Connected ∧ T ⊆ s (f j)) :
        (G.induce (M x)).Connected ∧ M x ⊆ s (f j) := by subst T; exact ht
    by_cases h : x ∈ C (f i)
    · exact go (B x) (if_pos h) ⟨(b _ h).1,(b _ h).2.trans (sub _)⟩
    · exact go (A x) (if_neg h) ⟨(a x ⟨hx,h⟩).1,(a x ⟨hx,h⟩).2.trans sdiff_subset⟩
  · intro x hx y hy ne
    unfold M
    split <;> split
    · exact d _ ‹_› _ ‹_› ne
    · exact sep ‹_› ⟨hy,‹_›⟩
    · exact (sep ‹_› ⟨hx,‹_›⟩).symm
    · exact k _ ⟨hx,‹_›⟩ _ ⟨hy,‹_›⟩ ne
  · intro x hx y hy adj
    by_cases h : x ∈ C (f i)
    · have h' := closed _ x h y hy adj
      simpa only [M,h,h',if_true] using e _ h _ h' adj
    · have h' : y ∉ C (f i) := fun m => h (closed _ y m x hx adj.symm)
      simpa only [M,h,h',if_false] using t x ⟨hx,h⟩ y ⟨hy,h'⟩ adj

end OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R1_H1_R1_H1_R1
