import OMAReductions.R_opg_seymours_self_minor_conjecture_R3_H3_R3_H2_R1

-- Reduction opg-seymours-self-minor-conjecture.R3.H3.R3.H2.R1.H1.R1 of step opg-seymours-self-minor-conjecture.R3.H3.R3.H2.R1.H1
-- Credit: @tjark

namespace OMA.R_opg_seymours_self_minor_conjecture_R3_H3_R3_H2_R1_H1_R1

/-!
If the vertices of infinite degree form a finite set, delete them and color
the remaining vertices by their neighborhoods in the deleted set. A colored
model then lifts while fixing every deleted vertex. Otherwise the absence of
a countable clique minor forces an induced forest of countably many infinite
stars. In this case keep all the ray and attachment hypotheses of the parent.
-/

open OMA.S_opg_seymours_self_minor_conjecture

open SimpleGraph Set Filter

/-- Assign distinct representatives even when the countably many infinite sets overlap. -/
lemma fresh {V I : Type} [Countable I] [Nonempty I] (s : I → Set V)
    (hs : ∀ i, (s i).Infinite) : ∃ f : I ↪ V, ∀ i, f i ∈ s i := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat I
  let t (n : ℕ) := s (Function.invFun e n)
  have pick (n : ℕ) (g : ∀ m : ℕ, m < n → V) :
      ∃ x ∈ t n, ∀ m (h : m < n), g m h ≠ x := by
    obtain ⟨x,hx,out⟩ := (hs (Function.invFun e n)).exists_notMem_finset
      (Finset.univ.image fun i : Fin n => g i i.isLt)
    exact ⟨x,hx,fun m h eq => out (Finset.mem_image.mpr ⟨⟨m,h⟩,Finset.mem_univ _,eq⟩)⟩
  choose a ha hb using pick
  let f (n : ℕ) := Nat.strongRecOn (motive := fun _ => V) n a
  have eq (n : ℕ) : f n = a n (fun m _ => f m) := Nat.strongRecOn_eq a n
  have ne (m n : ℕ) (h : m < n) : f m ≠ f n := by
    rw [eq n]
    exact hb n (fun k _ => f k) m h
  have inj : Function.Injective f := by
    intro m n h
    exact le_antisymm (le_of_not_gt fun l => ne n m l h.symm) (le_of_not_gt fun l => ne m n l h)
  refine ⟨⟨f ∘ e,inj.comp he⟩,fun i => ?_⟩
  have h : f (e i) ∈ t (e i) := (eq _).symm ▸ ha (e i) (fun m _ => f m)
  change f (e i) ∈ s i
  simpa only [t,Function.leftInverse_invFun he i] using h

/-- Infinite Ramsey for a symmetric relation, using a free ultrafilter to choose the color. -/
lemma thin (R : ℕ → ℕ → Prop) (sym : ∀ i j, R i j → R j i) :
    ∃ f : ℕ ↪ ℕ, (Pairwise fun i j => R (f i) (f j)) ∨
      (Pairwise fun i j => ¬ R (f i) (f j)) := by
  let U := (Ultrafilter.of (cofinite : Filter ℕ)).toFilter
  have select (S : ℕ → ℕ → Prop) (hs : ∀ i j, S i j → S j i)
      (large : ∀ᶠ i in U, ∀ᶠ j in U, S i j) :
      ∃ f : ℕ ↪ ℕ, Pairwise fun i j => S (f i) (f j) := by
    let P (i : ℕ) := ∀ᶠ j in U, S i j
    let T (i j : ℕ) := i ≠ j ∧ S i j
    let _ : Std.Symm T := ⟨fun i j h => ⟨h.1.symm,hs i j h.2⟩⟩
    have extend (s : Finset ℕ) (h : ∀ i ∈ s, P i) : ∃ j, P j ∧ ∀ i ∈ s, T i j := by
      apply (large.and ((eventually_all_finset s).mpr ?_)).exists
      intro i hi
      exact (((eventually_cofinite_ne i).filter_mono (Ultrafilter.of_le cofinite)).mono
        fun _ hne => Ne.symm hne).and (h i hi)
    obtain ⟨f,_,ht⟩ := exists_seq_of_forall_finset_exists' P T extend
    exact ⟨⟨f,fun _ _ h => Classical.byContradiction fun ne => (ht ne).1 h⟩,fun _ _ ne => (ht ne).2⟩
  have alt : ∀ᶠ i in U, (∀ᶠ j in U, R i j) ∨ (∀ᶠ j in U, ¬ R i j) :=
    Eventually.of_forall fun i => Ultrafilter.eventually_or.mp (Eventually.of_forall fun j => em _)
  rcases Ultrafilter.eventually_or.mp alt with h | h
  · obtain ⟨f,hf⟩ := select R sym h
    exact ⟨f,.inl hf⟩
  · obtain ⟨f,hf⟩ := select (fun i j => ¬ R i j) (fun i j h e => h (sym j i e)) h
    exact ⟨f,.inr hf⟩


/-- Thin any sequence of disjoint connected sets to pairwise anticomplete sets. -/
lemma separate {V : Type} (G : SimpleGraph V)
    (noK : (¬∃ C : ℕ → Set V,
      (∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i j, i≠j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y)))
    (C : ℕ → Set V) (hc : ∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty)
    (hd : Pairwise fun i j => Disjoint (C i) (C j)) :
    ∃ f : ℕ ↪ ℕ, ∀ i j, i ≠ j → ∀ x ∈ C (f i), ∀ y ∈ C (f j), ¬ G.Adj x y := by
  let R (i j : ℕ) := ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y
  have sym (i j : ℕ) : R i j → R j i := by
    rintro ⟨x,hx,y,hy,h⟩
    exact ⟨y,hy,x,hx,h.symm⟩
  obtain ⟨f,all | none⟩ := thin R sym
  · exact (noK ⟨C ∘ f,fun i => hc (f i),fun _ _ h => hd (f.injective.ne h),
      fun _ _ h => all h⟩).elim
  · exact ⟨f,fun _ _ h x hx y hy e => none h ⟨x,hx,y,hy,e⟩⟩

/-- All centers and leaves are allocated at once. A second thinning inside each
neighborhood removes edges between leaves. -/
lemma star_forest {V : Type} [Countable V] (G : SimpleGraph V)
    (noK : (¬∃ C : ℕ → Set V,
      (∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i j, i≠j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y)))
    (many : {x | (G.neighborSet x).Infinite}.Infinite) :
    (∃ C : ℕ → Set V,
      (∀ i, (C i).Infinite ∧ ∃ x ∈ C i, (∀ y ∈ C i, y ≠ x → G.Adj x y) ∧
        ∀ y ∈ C i, ∀ z ∈ C i, y ≠ x → z ≠ x → ¬G.Adj y z) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i j, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, ¬G.Adj x y)) := by
  let D := {x | (G.neighborSet x).Infinite}
  let s : Option D → Set V
    | none => D
    | some x => G.neighborSet x.val
  have inf : ∀ p : Option D × ℕ, (s p.1).Infinite := by
    rintro ⟨_|x,n⟩
    · exact many
    · exact x.property
  obtain ⟨a,ha⟩ := fresh (fun p : Option D × ℕ => s p.1) inf
  let c (i : ℕ) : D := ⟨a (none,i),ha (none,i)⟩
  have ci : Function.Injective c := by
    intro i j h
    exact congrArg Prod.snd (a.injective (congrArg Subtype.val h))
  let b (i n : ℕ) := a (some (c i),n)
  have bi (i : ℕ) : Function.Injective (b i) := fun _ _ h => congrArg Prod.snd (a.injective h)
  have leaves (i : ℕ) : ∃ f : ℕ ↪ ℕ, ∀ j k, ¬G.Adj (b i (f j)) (b i (f k)) := by
    obtain ⟨f,hf⟩ := separate G noK (fun j => {b i j})
      (fun j => ⟨Connected.of_subsingleton,Set.singleton_nonempty _⟩)
      (fun _ _ h => Set.disjoint_singleton.mpr ((bi i).ne h))
    refine ⟨f,fun j k => ?_⟩
    by_cases h : j = k
    · subst k
      exact fun e => G.irrefl e
    · exact hf j k h _ rfl _ rfl
  choose f hf using leaves
  let C (i : ℕ) : Set V := insert (c i).val (Set.range (b i ∘ f i))
  have hub (i : ℕ) : (c i).val ∈ C i := Set.mem_insert _ _
  have spoke (i : ℕ) (y : V) (hy : y ∈ C i) (ne : y ≠ (c i).val) : G.Adj (c i).val y := by
    obtain ⟨j,rfl⟩ := hy.resolve_left ne
    exact ha (some (c i),f i j)
  have conn (i : ℕ) : (G.induce (C i)).Connected ∧ (C i).Nonempty := by
    refine ⟨(G.induce _).connected_iff_exists_forall_reachable.mpr ⟨⟨_,hub i⟩,?_⟩,_,hub i⟩
    intro y
    by_cases h : y.val = (c i).val
    · exact (show (⟨_,hub i⟩ : C i) = y from Subtype.ext h.symm) ▸ Reachable.rfl
    · exact Adj.reachable (show (G.induce (C i)).Adj ⟨_,hub i⟩ y from spoke i _ y.property h)
  have dis : Pairwise fun i j => Disjoint (C i) (C j) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    rintro x (h|⟨m,hm⟩) (k|⟨n,hn⟩)
    · exact ne (ci (Subtype.ext (h.symm.trans k)))
    · cases a.injective (h.symm.trans hn.symm)
    · cases a.injective (hm.trans k)
    · exact ne (ci (Option.some.inj (congrArg Prod.fst (a.injective (hm.trans hn.symm)))))
  obtain ⟨g,hg⟩ := separate G noK C conn dis
  refine ⟨C ∘ g,?_,fun _ _ h => dis (g.injective.ne h),hg⟩
  intro i
  refine ⟨(Set.infinite_range_of_injective ((bi (g i)).comp (f (g i)).injective)).mono
    (Set.subset_insert _ _), _, hub (g i),spoke (g i),?_⟩
  intro y hy z hz ny nz
  obtain ⟨m,rfl⟩ := hy.resolve_left ny
  obtain ⟨n,rfl⟩ := hz.resolve_left nz
  exact hf (g i) m n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4bdb2dcd6b95061bed4358fc5dd10eff50622b60/reductions/opg-seymours-self-minor-conjecture.R2.lean#L18-L80 (via LTS Wiki)
-- Adapted from @rautej1's component extension. Here edges crossing the cut
-- are restored by requiring a witness of the original boundary color.
lemma lift_model {V : Type} (G : SimpleGraph V) (X : Set V)
    {B : X → Set X} (hB : IsSelfMinorModel (G.induce X) B)
    (hP : IsProperModel (G.induce X) B)
    (cross : ∀ u : X, ∃ x ∈ B u, ∀ v ∉ X, G.Adj u.val v → G.Adj x.val v) :
    ∃ D : V → Set V, IsSelfMinorModel G D ∧ IsProperModel G D := by
  classical
  let D (v : V) : Set V :=
    if hv : v ∈ X then Subtype.val '' B ⟨v,hv⟩ else {v}
  have ins (v : X) : D v.val = Subtype.val '' B v := dif_pos v.property
  have outs {v : V} (hv : v ∉ X) : D v = {v} := dif_neg hv
  have same {u v w : V} (hu : w ∈ D u) (hv : w ∈ D v) : u = v := by
    by_cases a : u ∈ X <;> by_cases b : v ∈ X
    · rw [ins ⟨_,a⟩] at hu
      rw [ins ⟨_,b⟩] at hv
      obtain ⟨x,hx,rfl⟩ := hu
      obtain ⟨y,hy,e⟩ := hv
      have hxy : y = x := Subtype.ext e
      subst y
      by_contra ne
      exact Set.disjoint_left.mp (hB.2.1 (show (⟨u,a⟩ : X) ≠ ⟨v,b⟩ from fun eq => ne (congrArg Subtype.val eq))) hx hy
    · rw [ins ⟨_,a⟩] at hu
      rw [outs b, Set.mem_singleton_iff] at hv
      obtain ⟨x,_,rfl⟩ := hu
      exact False.elim (b (hv ▸ x.property))
    · rw [ins ⟨_,b⟩] at hv
      rw [outs a, Set.mem_singleton_iff] at hu
      obtain ⟨x,_,rfl⟩ := hv
      exact False.elim (a (hu ▸ x.property))
    · simp_all
  refine ⟨D, ⟨?_, fun u v huv => Set.disjoint_left.mpr fun w hu hv => huv (same hu hv), ?_⟩, ?_⟩
  · intro v
    by_cases hv : v ∈ X
    · rw [ins ⟨_,hv⟩]
      let S := B ⟨v,hv⟩
      let φ : ((G.induce X).induce S) →g (G.induce (Subtype.val '' S)) :=
        ⟨fun x => ⟨x.val.val, x.val, x.property, rfl⟩, fun h => h⟩
      exact (hB.1 ⟨v,hv⟩).map φ (by rintro ⟨_,x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩)
    · rw [outs hv]
      exact Connected.of_subsingleton
  · intro u v hadj
    by_cases hu : u ∈ X
    · by_cases hv : v ∈ X
      · obtain ⟨x,hx,y,hy,hxy⟩ := hB.2.2 ⟨u,hu⟩ ⟨v,hv⟩ hadj
        rw [ins ⟨_,hu⟩,ins ⟨_,hv⟩]
        exact ⟨x,⟨x,hx,rfl⟩,y,⟨y,hy,rfl⟩,hxy⟩
      · obtain ⟨x,hx,e⟩ := cross ⟨u,hu⟩
        rw [ins ⟨_,hu⟩,outs hv]
        exact ⟨x,⟨x,hx,rfl⟩,v,rfl,e v hv hadj⟩
    · by_cases hv : v ∈ X
      · obtain ⟨y,hy,e⟩ := cross ⟨v,hv⟩
        rw [outs hu,ins ⟨_,hv⟩]
        exact ⟨u,rfl,y,⟨y,hy,rfl⟩,(e u hu hadj.symm).symm⟩
      · rw [outs hu,outs hv]
        exact ⟨u,rfl,v,rfl,hadj⟩
  · rcases hP with ⟨w,hw⟩ | ⟨v,x,hx,y,hy,hne⟩ | ⟨u,v,x,y,huv,hna,hx,hy,hxy⟩
    · left
      refine ⟨w,fun v hv => ?_⟩
      by_cases h : v ∈ X
      · rw [ins ⟨_,h⟩] at hv
        obtain ⟨z,hz,he⟩ := hv
        exact hw ⟨v,h⟩ ((Subtype.ext he : z = w) ▸ hz)
      · rw [outs h, Set.mem_singleton_iff] at hv
        exact h (hv ▸ w.property)
    · right; left
      refine ⟨v, x, ?_, y, ?_, fun h => hne (Subtype.ext h)⟩
      · rw [ins]; exact ⟨x,hx,rfl⟩
      · rw [ins]; exact ⟨y,hy,rfl⟩
    · right; right
      refine ⟨u,v,x,y,fun h => huv (Subtype.ext h), hna, ?_, ?_,hxy⟩
      · rw [ins]; exact ⟨x,hx,rfl⟩
      · rw [ins]; exact ⟨y,hy,rfl⟩
/-- The locally finite, finite-color problem. Each infinite region with finite
external boundary must still admit arbitrarily many disjoint rays. -/
def H1 : Prop :=
  ∀ (V A : Type) [Countable V] [Infinite V] [Finite A] (G : SimpleGraph V),
    (∀ v, (G.neighborSet v).Finite) →
    (∀ X : Set V, X.Infinite →
      ∀ F : Set V, F.Finite → (∀ x ∈ X, ∀ y, G.Adj x y → y ∉ X → y ∈ F) →
      ∀ m : ℕ, ∃ r : Fin m × ℕ ↪ V, ∀ a n, r (a,n) ∈ X ∧ G.Adj (r (a,n)) (r (a,n+1))) →
    ∀ c : V → A, ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B ∧
      ∀ x, ∃ y ∈ B x, c x = c y

/-- The mixed case with a pairwise anticomplete family of induced infinite stars. -/
def H2 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.Connected →
    (∃ C : ℕ → Set V,
      (∀ i, (C i).Infinite ∧ ∃ x ∈ C i, (∀ y ∈ C i, y ≠ x → G.Adj x y) ∧
        ∀ y ∈ C i, ∀ z ∈ C i, y ≠ x → z ≠ x → ¬G.Adj y z) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i j, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, ¬G.Adj x y)) →
    (¬∃ C : ℕ → Set V,
      (∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i j, i≠j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y)) →
    (∀ r : ℕ ↪ V, (∀ n, G.Adj (r n) (r (n+1))) →
      (∃ i j, G.Adj (r i) (r j) ∧ ¬G.Adj (r (i+1)) (r (j+1))) ∨
      (∃ i x, x ∉ Set.range r ∧ G.Adj (r (i+1)) x ∧ ¬G.Adj (r (i+2)) x)) →
    (∀ X : Set V, X.Infinite → ((fun x => G.neighborSet x \ X) '' X).Finite →
      ∀ m : ℕ, ∃ r : Fin m × ℕ ↪ V, ∀ a n, r (a,n) ∈ X ∧ G.Adj (r (a,n)) (r (a,n+1))) →
    (∀ r : ℕ ↪ V, (∀ i, G.Adj (r i) (r (i+1))) →
      (∀ i j, i+1 < j → ¬G.Adj (r i) (r j)) →
      ∃ p : ℕ → ℕ, StrictMono p ∧ ∃ x : ℕ ↪ V, ∀ n, x n ∉ Set.range r ∧
        G.Adj (r (p n)) (x n) ∧ ∀ j > p n, ¬G.Adj (r j) (x n)) →
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

theorem main : H1 → H2 → OMA.R_opg_seymours_self_minor_conjecture_R3_H3_R3_H2_R1.H1 := by
  classical
  intro small large V _ _ G conn _ noK shift pack comb
  let D := {v | (G.neighborSet v).Infinite}
  rcases D.finite_or_infinite with fin | many
  · let X := Dᶜ
    have xi : X.Infinite := fin.infinite_compl
    let _ : Infinite X := xi.to_subtype
    let _ : Finite D := fin.to_subtype
    have loc (v : X) : ((G.induce X).neighborSet v).Finite := by
      have h : (G.neighborSet v.val).Finite := Set.not_infinite.mp v.property
      exact h.preimage Subtype.val_injective.injOn
    let c (x : X) : Set D := {z | G.Adj x.val z.val}
    have rays (Y : Set X) (hi : Y.Infinite) (F : Set X) (hf : F.Finite)
        (bound : ∀ x ∈ Y, ∀ y, (G.induce X).Adj x y → y ∉ Y → y ∈ F) (m : ℕ) :
        ∃ r : Fin m × ℕ ↪ X, ∀ a n, r (a,n) ∈ Y ∧ (G.induce X).Adj (r (a,n)) (r (a,n+1)) := by
      let Z := Subtype.val '' Y
      have hz : Z.Infinite := hi.image Subtype.val_injective.injOn
      have tr : ((fun x => G.neighborSet x \ Z) '' Z).Finite := by
        apply (fin.union (hf.image Subtype.val)).finite_subsets.subset
        rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ y ⟨e,ny⟩
        by_cases hy : y ∈ D
        · exact Or.inl hy
        · exact Or.inr ⟨⟨y,hy⟩,bound x hx ⟨y,hy⟩ e (fun h => ny ⟨_,h,rfl⟩),rfl⟩
      obtain ⟨r,hr⟩ := pack Z hz tr m
      have mem (p : Fin m × ℕ) : r p ∈ X := by
        obtain ⟨z,_,e⟩ := (hr p.1 p.2).1
        exact e ▸ z.property
      let q (p : Fin m × ℕ) : X := ⟨r p,mem p⟩
      refine ⟨⟨q,fun _ _ h => r.injective (congrArg Subtype.val h)⟩,fun a n => ⟨?_,(hr a n).2⟩⟩
      obtain ⟨z,hz',eq⟩ := (hr a n).1
      change q (a,n) ∈ Y
      exact (show z = q (a,n) from Subtype.ext eq) ▸ hz'
    obtain ⟨B,hB,hP,color⟩ := small X (Set D) (G.induce X) loc rays c
    apply lift_model G X hB hP
    intro u
    obtain ⟨x,hx,e⟩ := color u
    refine ⟨x,hx,fun v hv adj => ?_⟩
    let z : D := ⟨v, Classical.byContradiction hv⟩
    exact (show z ∈ c x from e ▸ (show z ∈ c u from adj))
  · exact large V G conn (star_forest G noK many) noK shift pack comb

end OMA.R_opg_seymours_self_minor_conjecture_R3_H3_R3_H2_R1_H1_R1
