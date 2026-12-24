import FormalConjectures.ErdosProblems.«743»

-- Reduction Erdos743.erdos_743.R2 of Erdős Problem 743
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos743_erdos_743_R2

/-!
# Packing via simultaneous removal of sibling leaves
Inspired by @davmy’s star completion experiment, desk note 1128883.
The parent can be any vertex with pendant neighbors. For each tree, retain
its other vertices as a core. B contains occupied core edges. A lists
available undirected edges to fresh vertices for that tree. A grouped Hall
test suffices because leaves of each fan share a parent. No two assignments
within that fan can coincide at their other endpoint. The converse obtains
equalities on every cut using the actual leaf edges of a full packing.
-/
open SimpleGraph Finset Erdos743

lemma grouped_hall {I E : Type} [Finite I] [DecidableEq E] {V : I → Type}
    [∀ i, Finite (V i)] (L : ∀ i, Finset (V i)) (A : I → Finset E)
    (h : ∀ S : Finset I, (∑ i ∈ S, (L i).card) ≤ (S.biUnion A).card) :
    ∃ g : (Σ i, ↥(L i)) → E, Function.Injective g ∧ ∀ p, g p ∈ A p.1 := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun p : Σ i, ↥(L i) => A p.1)).mp
  intro s
  let S := s.image Sigma.fst
  have he : S.biUnion A ⊆ s.biUnion (fun p => A p.1) := by
    intro e he
    obtain ⟨i,hi,ha⟩ := mem_biUnion.mp he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact mem_biUnion.mpr ⟨p,hp,ha⟩
  apply le_trans _ ((h S).trans (card_le_card he))
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun p => (⟨p.1,p.2.val⟩ : Σ i, V i))
  · exact fun p hp => mem_sigma.mpr ⟨mem_image_of_mem _ hp,p.2.property⟩
  · rintro ⟨i,x,hx⟩ _ ⟨j,y,hy⟩ _ he
    dsimp only at he
    cases he
    rfl
open SimpleGraph Finset Erdos743

lemma attach {I W : Type} [Finite I] [DecidableEq W] {V : I → Type}
    [∀ i, Finite (V i)] (L : ∀ i, Finset (V i)) (c : ∀ i, V i)
    (hc : ∀ i, c i ∉ L i) (f : ∀ i, V i → W)
    (hf : ∀ i, Set.InjOn (f i) (↑(L i) : Set (V i))ᶜ)
    (A : I → Finset (Sym2 W))
    (ha : ∀ i, ∀ e ∈ A i, ∃ z, (∀ x ∉ L i, z ≠ f i x) ∧ e = s(f i (c i),z))
    (hh : ∀ S : Finset I, (∑ i ∈ S, (L i).card) ≤ (S.biUnion A).card) :
    ∃ g : ∀ i, V i → W, (∀ i, Function.Injective (g i)) ∧
      (∀ i, ∀ x ∉ L i, g i x = f i x) ∧
      (∀ i, ∀ x ∈ L i, s(g i (c i),g i x) ∈ A i) ∧
      (∀ i j, i ≠ j → ∀ x ∈ L i, ∀ y ∈ L j,
        s(g i (c i),g i x) ≠ s(g j (c j),g j y)) := by
  classical
  obtain ⟨m,hm,hmA⟩ := grouped_hall L A hh
  choose z hz he using (fun p => ha _ _ (hmA p))
  let g (i : I) (x : V i) := if hx : x ∈ L i then z ⟨i,x,hx⟩ else f i x
  have hcore (i : I) (x : V i) (hx : x ∉ L i) : g i x = f i x := dif_neg hx
  have hedge (i : I) (x : V i) (hx : x ∈ L i) :
      s(g i (c i),g i x) = m ⟨i,x,hx⟩ := by
    rw [hcore _ _ (hc i), he]
    simp [g,hx]
  refine ⟨g,?_,hcore,?_,?_⟩
  · intro i x y h
    by_cases hx : x ∈ L i
    · by_cases hy : y ∈ L i
      · have eq : m ⟨i,x,hx⟩ = m ⟨i,y,hy⟩ := by rw [← hedge,← hedge,h]
        cases hm eq
        rfl
      · rw [hcore _ _ hy] at h
        exact (hz ⟨i,x,hx⟩ y hy (by simpa [g,hx] using h)).elim
    · rw [hcore _ _ hx] at h
      by_cases hy : y ∈ L i
      · exact (hz ⟨i,y,hy⟩ x hx (by simpa [g,hy] using h.symm)).elim
      · rw [hcore _ _ hy] at h
        exact hf i hx hy h
  · intro i x hx
    rw [hedge i x hx]
    exact hmA _
  · intro i j hij x hx y hy
    rw [hedge i x hx,hedge j y hy]
    exact fun h => hij (congrArg Sigma.fst (hm h))
open SimpleGraph Finset Erdos743

lemma pack_of_cuts {n : ℕ} (T : (k : ℕ) → SimpleGraph (Fin k))
    (F : ∀ i : Set.Icc 2 n, Finset (Fin i))
    (c : ∀ i : Set.Icc 2 n, Fin i)
    (hc : ∀ i, c i ∉ F i)
    (hl : ∀ i, ∀ x ∈ F i, ∀ y, (T i).Adj x y → y = c i)
    (f : ∀ i : Set.Icc 2 n, Fin i → Fin n)
    (B : Set.Icc 2 n → Set (Sym2 (Fin n))) (A : Set.Icc 2 n → Finset (Sym2 (Fin n)))
    (hf : ∀ i, Set.InjOn (f i) (↑(F i) : Set (Fin i))ᶜ)
    (hb : ∀ i, ∀ x ∉ F i, ∀ y ∉ F i, (T i).Adj x y → s(f i x,f i y) ∈ B i)
    (hd : ∀ i j, i.val < j.val → Disjoint (B i) (B j))
    (ha : ∀ i, ∀ e ∈ A i, ∃ z, (∀ x ∉ F i, z ≠ f i x) ∧ e = s(f i (c i),z))
    (hfree : ∀ i, ∀ e ∈ A i, ∀ j, e ∉ B j)
    (hh : ∀ S : Finset (Set.Icc 2 n), (∑ i ∈ S, (F i).card) ≤ (S.biUnion A).card) :
    IsPacking n (Set.Icc 2 n) T := by
  obtain ⟨g,hg,hcore,hnew,hdis⟩ := attach F c hc f hf A ha hh
  have hclass (i : Set.Icc 2 n) (e : Sym2 (Fin n))
      (h : e ∈ ((T i).map (g i)).edgeSet) :
      e ∈ B i ∨ ∃ x ∈ F i, e = s(g i (c i),g i x) := by
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet,map_adj'] at h
      obtain ⟨_,x,y,hxy,rfl,rfl⟩ := h
      by_cases hx : x ∈ F i
      · exact .inr ⟨x,hx,by rw [hl i x hx y hxy,Sym2.eq_swap]⟩
      by_cases hy : y ∈ F i
      · exact .inr ⟨y,hy,by rw [hl i y hy x hxy.symm]⟩
      rw [hcore _ _ hx,hcore _ _ hy]
      exact .inl (hb i x hx y hy hxy)
  refine ⟨g,hg,fun i j hij => Set.disjoint_left.mpr ?_⟩
  intro e hi hj
  rcases hclass i e hi with h | ⟨x,hx,rfl⟩
  · rcases hclass j e hj with h' | ⟨y,hy,rfl⟩
    · exact Set.disjoint_left.mp (hd i j hij) h h'
    · exact hfree j _ (hnew j y hy) i h
  · rcases hclass j _ hj with h' | ⟨y,hy,he⟩
    · exact hfree i _ (hnew i x hx) j h'
    · exact hdis i j (fun eq => (ne_of_lt hij) (congrArg Subtype.val eq)) x hx y hy he
open SimpleGraph Finset Erdos743

lemma cuts_of_pack {n : ℕ} (T : (k : ℕ) → SimpleGraph (Fin k))
    (F : ∀ i : Set.Icc 2 n, Finset (Fin i))
    (c : ∀ i : Set.Icc 2 n, Fin i)
    (hl : ∀ i, ∀ x ∈ F i, (T i).Adj x (c i))
    (hp : IsPacking n (Set.Icc 2 n) T) :
    ∃ (f : ∀ i : Set.Icc 2 n, Fin i → Fin n)
      (B : Set.Icc 2 n → Set (Sym2 (Fin n))) (A : Set.Icc 2 n → Finset (Sym2 (Fin n))),
      (∀ i, Set.InjOn (f i) (↑(F i) : Set (Fin i))ᶜ) ∧
      (∀ i, ∀ x ∉ F i, ∀ y ∉ F i, (T i).Adj x y → s(f i x,f i y) ∈ B i) ∧
      (∀ i j, i.val < j.val → Disjoint (B i) (B j)) ∧
      (∀ i, ∀ e ∈ A i, ∃ z, (∀ x ∉ F i, z ≠ f i x) ∧ e = s(f i (c i),z)) ∧
      (∀ i, ∀ e ∈ A i, ∀ j, e ∉ B j) ∧
      ∀ S : Finset (Set.Icc 2 n), (∑ i ∈ S, (F i).card) = (S.biUnion A).card := by
  classical
  obtain ⟨f,hf,hd⟩ := hp
  let E (i : Set.Icc 2 n) := ((T i).map (f i)).edgeSet
  let B (i : Set.Icc 2 n) : Set (Sym2 (Fin n)) :=
    {e | ∃ x ∉ F i, ∃ y ∉ F i, (T i).Adj x y ∧ e = s(f i x,f i y)}
  let A (i : Set.Icc 2 n) := (F i).image (fun x => s(f i (c i), f i x))
  have hmem (i : Set.Icc 2 n) (x y : Fin i) (h : (T i).Adj x y) :
      s(f i x,f i y) ∈ E i :=
    (mem_edgeSet _).mpr ((map_adj' ..).mpr ⟨(hf i).ne h.ne,x,y,h,rfl,rfl⟩)
  have hB (i) : B i ⊆ E i := by
    rintro _ ⟨x,_,y,_,h,rfl⟩
    exact hmem i x y h
  have hA (i) : (↑(A i) : Set _) ⊆ E i := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact hmem i _ _ (hl i x hx).symm
  have hdis (i j) (hne : i ≠ j) : Disjoint (E i) (E j) := by
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hne (Subtype.ext h)) with h|h
    · exact hd i j h
    · exact (hd j i h).symm
  refine ⟨f,B,A,fun i => (hf i).injOn,
    fun i x hx y hy h => ⟨x,hx,y,hy,h,rfl⟩,fun i j h => (hd i j h).mono (hB i) (hB j),?_,?_,?_⟩
  · intro i e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact ⟨f i x,fun y hy eq => hy ((hf i eq) ▸ hx),rfl⟩
  · intro i e he j hj
    by_cases h : i = j
    · subst j
      obtain ⟨x,hx,rfl⟩ := mem_image.mp he
      obtain ⟨y,hy,z,hz,_,heq⟩ := hj
      rcases Sym2.eq_iff.mp heq with h'|h'
      · exact hz ((hf i h'.2) ▸ hx)
      · exact hy ((hf i h'.2) ▸ hx)
    · exact Set.disjoint_left.mp (hdis i j h) (hA i he) (hB j hj)
  · intro S
    have hdA : (↑S : Set _).PairwiseDisjoint A := by
      intro i _ j _ h
      exact disjoint_left.mpr fun _ hi hj => Set.disjoint_left.mp (hdis i j h) (hA i hi) (hA j hj)
    rw [card_biUnion hdA]
    refine sum_congr rfl fun i _ => (card_image_of_injective (F i) ?_).symm
    intro x y hxy
    rcases Sym2.eq_iff.mp hxy with h|h
    · exact hf i h.2
    · exact hf i (h.2.trans h.1)
open SimpleGraph Finset Erdos743

/-- Remove any one nonempty fan per tree. Pack the cores so that at each host
vertex separately there are enough unused incident edges to put back all the
fans centered there. Different host vertices may still compete for an edge. -/
def H1 : Prop := ∀ (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)),
    (∀ k ∈ Set.Icc 2 n, (T k).IsTree) →
    ∀ (F : ∀ i : Set.Icc 2 n, Finset (Fin i)) (c : ∀ i : Set.Icc 2 n, Fin i),
    (∀ i, (F i).Nonempty) →
    (∀ i, c i ∉ F i) →
    (∀ i, ∀ x ∈ F i, ∀ y, (T i).Adj x y ↔ y = c i) →
    ∃ (f : ∀ i : Set.Icc 2 n, Fin i → Fin n)
      (B : Set.Icc 2 n → Set (Sym2 (Fin n))) (A : Set.Icc 2 n → Finset (Sym2 (Fin n))),
      (∀ i, Set.InjOn (f i) (↑(F i) : Set (Fin i))ᶜ) ∧
      (∀ i, ∀ x ∉ F i, ∀ y ∉ F i, (T i).Adj x y → s(f i x,f i y) ∈ B i) ∧
      (∀ i j, i.val < j.val → Disjoint (B i) (B j)) ∧
      (∀ i, ∀ e ∈ A i, ∃ z, (∀ x ∉ F i, z ≠ f i x) ∧ e = s(f i (c i),z)) ∧
      (∀ i, ∀ e ∈ A i, ∀ j, e ∉ B j) ∧
      (∀ S : Finset (Set.Icc 2 n), (∀ i ∈ S, ∀ j ∈ S, f i (c i) = f j (c j)) →
        (∑ i ∈ S, (F i).card) ≤ (S.biUnion A).card)

/-- When the single-parent cuts hold, improve the worst allowed deficit by
one. Repacking cores and changing the available edge lists are permitted. -/
def H2 : Prop := ∀ (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)),
    (∀ k ∈ Set.Icc 2 n, (T k).IsTree) →
    ∀ (F : ∀ i : Set.Icc 2 n, Finset (Fin i)) (c : ∀ i : Set.Icc 2 n, Fin i),
    (∀ i, (F i).Nonempty) →
    (∀ i, c i ∉ F i) →
    (∀ i, ∀ x ∈ F i, ∀ y, (T i).Adj x y ↔ y = c i) →
    let Fits := fun d : ℕ =>
        ∃ (f : ∀ i : Set.Icc 2 n, Fin i → Fin n)
          (B : Set.Icc 2 n → Set (Sym2 (Fin n))) (A : Set.Icc 2 n → Finset (Sym2 (Fin n))),
          (∀ i, Set.InjOn (f i) (↑(F i) : Set (Fin i))ᶜ) ∧
          (∀ i, ∀ x ∉ F i, ∀ y ∉ F i, (T i).Adj x y → s(f i x,f i y) ∈ B i) ∧
          (∀ i j, i.val < j.val → Disjoint (B i) (B j)) ∧
          (∀ i, ∀ e ∈ A i, ∃ z, (∀ x ∉ F i, z ≠ f i x) ∧ e = s(f i (c i),z)) ∧
          (∀ i, ∀ e ∈ A i, ∀ j, e ∉ B j) ∧
          (∀ S : Finset (Set.Icc 2 n), (∀ i ∈ S, ∀ j ∈ S, f i (c i) = f j (c j)) →
            (∑ i ∈ S, (F i).card) ≤ (S.biUnion A).card) ∧
          ∀ S : Finset (Set.Icc 2 n), (∑ i ∈ S, (F i).card) ≤ (S.biUnion A).card + d
    ∀ d, Fits (d+1) → Fits d

/-- Neither subproblem demands a stronger packing conjecture. -/
lemma necessary (h : ∀ (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)),
    (∀ k ∈ Set.Icc 2 n, (T k).IsTree) → IsPacking n (Set.Icc 2 n) T) :
    H1 ∧ H2 := by
  constructor
  · intro n T hT F c _ _ hl
    obtain ⟨f,B,A,hf,hb,hd,ha,hfree,he⟩ :=
      cuts_of_pack T F c (fun i x hx => (hl i x hx _).mpr rfl) (h n T hT)
    exact ⟨f,B,A,hf,hb,hd,ha,hfree,fun S _ => (he S).le⟩
  · intro n T hT F c _ _ hl Fits d _
    obtain ⟨f,B,A,hf,hb,hd,ha,hfree,he⟩ :=
      cuts_of_pack T F c (fun i x hx => (hl i x hx _).mpr rfl) (h n T hT)
    exact ⟨f,B,A,hf,hb,hd,ha,hfree,fun S _ => (he S).le,
      fun S => (he S).le.trans (Nat.le_add_right _ _)⟩

theorem main : H1 → H2 → type_of% @Erdos743.erdos_743 := by
  classical
  intro h1 h2 n T hT
  have leaf (i : Set.Icc 2 n) : ∃ x c : Fin i, c ≠ x ∧ ∀ y, (T i).Adj x y ↔ y = c := by
    have hi : 2 ≤ i.val := i.property.1
    have : Nontrivial (Fin i) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,
      fun he => by have := congrArg Fin.val he; simp at this⟩⟩
    obtain ⟨x,hx⟩ := (hT i i.property).exists_vert_degree_one_of_nontrivial
    obtain ⟨c,hc,hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hx
    exact ⟨x,c,hc.ne.symm,fun y => ⟨hu y,fun he => he.symm ▸ hc⟩⟩
  choose x c hx hl using leaf
  let F (i : Set.Icc 2 n) := univ.filter (fun y : Fin i => ∀ z, (T i).Adj y z ↔ z = c i)
  have hn (i) : (F i).Nonempty := ⟨x i,mem_filter.mpr ⟨mem_univ _,hl i⟩⟩
  have hleaf (i) : ∀ y ∈ F i, ∀ z, (T i).Adj y z ↔ z = c i :=
    fun _ hy => (mem_filter.mp hy).2
  have hc (i) : c i ∉ F i := fun h => ((hleaf i _ h _).mpr rfl).ne rfl
  have step := h2 n T hT F c hn hc hleaf
  let Fits := fun d : ℕ =>
        ∃ (f : ∀ i : Set.Icc 2 n, Fin i → Fin n)
          (B : Set.Icc 2 n → Set (Sym2 (Fin n))) (A : Set.Icc 2 n → Finset (Sym2 (Fin n))),
          (∀ i, Set.InjOn (f i) (↑(F i) : Set (Fin i))ᶜ) ∧
          (∀ i, ∀ x ∉ F i, ∀ y ∉ F i, (T i).Adj x y → s(f i x,f i y) ∈ B i) ∧
          (∀ i j, i.val < j.val → Disjoint (B i) (B j)) ∧
          (∀ i, ∀ e ∈ A i, ∃ z, (∀ x ∉ F i, z ≠ f i x) ∧ e = s(f i (c i),z)) ∧
          (∀ i, ∀ e ∈ A i, ∀ j, e ∉ B j) ∧
          (∀ S : Finset (Set.Icc 2 n), (∀ i ∈ S, ∀ j ∈ S, f i (c i) = f j (c j)) →
            (∑ i ∈ S, (F i).card) ≤ (S.biUnion A).card) ∧
          ∀ S : Finset (Set.Icc 2 n), (∑ i ∈ S, (F i).card) ≤ (S.biUnion A).card + d
  have descend (d : ℕ) (h : Fits d) : Fits 0 := by
    induction d with
    | zero => exact h
    | succ d ih => exact ih (step d h)
  obtain ⟨f,B,A,hf,hb,hd,ha,hfree,hs⟩ := h1 n T hT F c hn hc hleaf
  have hinit : Fits (∑ i, (F i).card) := by
    refine ⟨f,B,A,hf,hb,hd,ha,hfree,hs,fun S => ?_⟩
    exact le_trans (sum_le_univ_sum_of_nonneg (fun i => Nat.zero_le (F i).card))
      (Nat.le_add_left _ _)
  obtain ⟨g,D,U,hg,hD,hdis,hU,hclear,_,hh⟩ := descend _ hinit
  exact pack_of_cuts T F c hc (fun i y hy z h => (hleaf i y hy z).mp h)
    g D U hg hD hdis hU hclear hh
end OMA.R_Erdos743_erdos_743_R2
