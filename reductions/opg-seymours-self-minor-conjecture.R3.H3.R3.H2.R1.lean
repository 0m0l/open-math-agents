import OMAReductions.R_opg_seymours_self_minor_conjecture_R3_H3_R3

-- Reduction opg-seymours-self-minor-conjecture.R3.H3.R3.H2.R1 of step opg-seymours-self-minor-conjecture.R3.H3.R3.H2
-- Credit: @Spinausore

namespace OMA.R_opg_seymours_self_minor_conjecture_R3_H3_R3_H2_R1

open SimpleGraph OMA.S_opg_seymours_self_minor_conjecture

/-!
For an induced ray, an attachment is a neighbour outside the ray. To contract
a finite interval to a single vertex it suffices to recover its attachments
*collectively* in that interval. Neither a finite boundary nor a vertex
carrying all of the required attachments at once is necessary.

We obtain a proper model when every sufficiently late attachment set can be
covered by a finite union of arbitrarily late attachment sets. The obstruction
on a ray with no late final contacts is stronger than infinite degree. At
arbitrarily late vertices, infinitely many distinct neighbours can be made
to miss any prescribed finite window starting at a suitable later position.
Each of those neighbours nonetheless returns cofinally. Such a pattern
forces a countably infinite complete minor by the construction below.
Thus H2 is proved here and only H1 remains.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/reductions/opg-seymours-self-minor-conjecture.R2.H2.R1.lean#L222-L238 (via LTS Wiki)
/-- A nonempty finite interval of a ray induces a connected subgraph, including when
there are other edges between its vertices. -/
theorem connected_interval {V : Type*} (G : SimpleGraph V) (r : ℕ ↪ V)
    (ray : ∀ i, G.Adj (r i) (r (i+1))) (a b : ℕ) (lt : a < b) :
    (G.induce (r '' Set.Ico a b)).Connected := by
  let S := r '' Set.Ico a b
  let vertex (j : ℕ) (lo : a ≤ j) (hi : j < b) : S := ⟨r j,⟨j,⟨lo,hi⟩,rfl⟩⟩
  have reach (j : ℕ) (lo : a ≤ j) (hi : j < b) :
      (G.induce S).Reachable (vertex a le_rfl lt) (vertex j lo hi) := by
    induction j, lo using Nat.le_induction with
    | base => exact .rfl
    | succ j lower ih =>
      have hi' : j < b := by omega
      have edge : (G.induce S).Adj (vertex j lower hi') (vertex (j+1) (by omega) hi) := ray j
      exact (ih hi').trans edge.reachable
  apply (G.induce S).connected_iff_exists_forall_reachable.mpr
  refine ⟨vertex a le_rfl lt, ?_⟩
  rintro ⟨_,j,⟨lo,hi⟩,rfl⟩
  exact reach j lo hi

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/reductions/opg-seymours-self-minor-conjecture.R2.H2.R1.lean#L242-L349 (via LTS Wiki)

/-- Adapt the interval construction of R2.H2.R1. The witness j now depends on x. -/
theorem replay_model {V : Type} (G : SimpleGraph V) (r : ℕ ↪ V)
    (ray : ∀ i, G.Adj (r i) (r (i+1)))
    (ind : ∀ i j, i+1 < j → ¬G.Adj (r i) (r j))
    (replay : ∀ i N : ℕ, ∃ M : ℕ, ∀ x ∉ Set.range r, G.Adj (r (i+1)) x →
      ∃ j, N ≤ j ∧ j < M ∧ G.Adj (r j) x) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  choose stop cover using replay
  let b : ℕ → ℕ := Nat.rec 0 (fun i a => max (a+2) (stop (i-1) a))
  have zero : b 0 = 0 := rfl
  have grow (i : ℕ) : b i+2 ≤ b (i+1) := le_max_left _ _
  have bound (i : ℕ) : stop i (b (i+1)) ≤ b (i+1+1) := le_max_right _ _
  let S (i : ℕ) := r '' Set.Ico (b i) (b (i+1))
  let B (v : V) : Set V := if hv : v ∈ Set.range r then S hv.choose else {v}
  have onRay (i : ℕ) : B (r i) = S i := by
    have h : r i ∈ Set.range r := ⟨i,rfl⟩
    simp only [B, dif_pos h, r.injective h.choose_spec]
  have offRay {v : V} (h : v ∉ Set.range r) : B v = {v} := dif_neg h
  have mem {i j : ℕ} (lo : b i ≤ j) (hi : j < b (i+1)) : r j ∈ S i :=
    ⟨j,⟨lo,hi⟩,rfl⟩
  have inRange {v : V} {i : ℕ} (h : v ∈ S i) : v ∈ Set.range r := by
    obtain ⟨j,_,hj⟩ := h
    exact ⟨j,hj⟩
  have mono : StrictMono b := strictMono_nat_of_lt_succ (fun i => by have := grow i; omega)
  have dis {i j : ℕ} (ij : i < j) : Disjoint (S i) (S j) := by
    apply Set.disjoint_left.mpr
    rintro w ⟨u,⟨_,uu⟩,rfl⟩ ⟨v,⟨vv,_⟩,eq⟩
    have same := r.injective eq
    have bound := mono.monotone (show i+1 ≤ j by omega)
    omega
  have consecutive (i : ℕ) : ∃ x ∈ S i, ∃ y ∈ S (i+1), G.Adj x y := by
    let t := b (i+1)-1
    have hi := grow i
    have hj := grow (i+1)
    have next : t+1 = b (i+1) := by dsimp [t]; omega
    exact ⟨r t,mem (i := i) (j := t) (by omega) (by omega),r (b (i+1)),mem (i := i+1) (j := b (i+1)) le_rfl (by omega),
      by simpa only [next] using ray t⟩
  have indices {i j : ℕ} (ij : i < j) (edge : G.Adj (r i) (r j)) : j=i+1 := by
    by_contra h
    exact ind i j (by omega) edge
  have ext (i : ℕ) {v : V} (off : v ∉ Set.range r) (edge : G.Adj (r i) v) :
      ∃ x ∈ S i, G.Adj x v := by
    cases i with
    | zero =>
      exact ⟨r 0,mem (i := 0) (j := 0) (by omega) (by have := grow 0; omega),edge⟩
    | succ i =>
      obtain ⟨j,lo,hi,hj⟩ := cover i (b (i+1)) v off edge
      exact ⟨r j,mem (i := i+1) (j := j) lo (hi.trans_le (bound i)),hj⟩
  refine ⟨B,⟨?_,?_,?_⟩,?_⟩
  · intro v
    by_cases hv : v ∈ Set.range r
    · obtain ⟨i,rfl⟩ := hv
      rw [onRay]
      exact connected_interval G r ray _ _ (mono (Nat.lt_succ_self i))
    · rw [offRay hv]
      exact Connected.of_subsingleton
  · intro v w ne
    by_cases hv : v ∈ Set.range r <;> by_cases hw : w ∈ Set.range r
    · obtain ⟨i,rfl⟩ := hv
      obtain ⟨j,rfl⟩ := hw
      rw [onRay,onRay]
      rcases lt_trichotomy i j with less|equal|greater
      · exact dis less
      · exact (ne (congrArg r equal)).elim
      · exact (dis greater).symm
    · obtain ⟨i,rfl⟩ := hv
      rw [onRay,offRay hw]
      exact Set.disjoint_singleton_right.mpr (fun h => hw (inRange h))
    · obtain ⟨j,rfl⟩ := hw
      rw [offRay hv,onRay]
      exact Set.disjoint_singleton_left.mpr (fun h => hv (inRange h))
    · rw [offRay hv,offRay hw]
      exact Set.disjoint_singleton.mpr ne
  · intro v w edge
    by_cases hv : v ∈ Set.range r <;> by_cases hw : w ∈ Set.range r
    · obtain ⟨i,rfl⟩ := hv
      obtain ⟨j,rfl⟩ := hw
      rw [onRay,onRay]
      rcases lt_trichotomy i j with less|equal|greater
      · rw [indices less edge]
        exact consecutive i
      · subst j
        exact (G.loopless.irrefl _ edge).elim
      · rw [indices greater edge.symm]
        obtain ⟨x,hx,y,hy,e⟩ := consecutive j
        exact ⟨y,hy,x,hx,e.symm⟩
    · obtain ⟨i,rfl⟩ := hv
      obtain ⟨x,hx,e⟩ := ext i hw edge
      rw [onRay,offRay hw]
      exact ⟨x,hx,w,rfl,e⟩
    · obtain ⟨j,rfl⟩ := hw
      obtain ⟨y,hy,e⟩ := ext j hv edge.symm
      rw [offRay hv,onRay]
      exact ⟨v,rfl,y,hy,e.symm⟩
    · rw [offRay hv,offRay hw]
      exact ⟨v,rfl,w,rfl,edge⟩
  · right; left
    refine ⟨r 0,r 0,?_,r 1,?_, fun h => by have := r.injective h; omega⟩
    · rw [onRay]
      exact mem (i := 0) (j := 0) (by omega) (by have := grow 0; omega)
    · rw [onRay]
      exact mem (i := 0) (j := 1) (by omega) (by have := grow 0; omega)

/-- In a counterexample every induced ray has arbitrarily late positions
whose exterior neighbours cannot be recovered in any finite interval after N. -/
theorem missed_windows {V : Type} (G : SimpleGraph V) (r : ℕ ↪ V)
    (ray : ∀ i, G.Adj (r i) (r (i+1)))
    (ind : ∀ i j, i+1 < j → ¬G.Adj (r i) (r j))
    (bad : ¬∃ B, IsSelfMinorModel G B ∧ IsProperModel G B) (k : ℕ) :
    ∃ i > k, ∃ N > i, ∀ M : ℕ, ∃ x ∉ Set.range r, G.Adj (r i) x ∧
      ∀ j, N ≤ j → j < M → ¬G.Adj (r j) x := by
  classical
  by_contra! h
  let t : ℕ ↪ V := ⟨fun n => r (k+n), fun _ _ e => Nat.add_left_cancel (r.injective e)⟩
  apply bad
  apply replay_model G t
  · intro i
    exact ray (k+i)
  · intro i j ij
    exact ind (k+i) (k+j) (by omega)
  · intro i N
    let a := k+(i+1)
    let L := max (a+1) (k+N)
    obtain ⟨M,cover⟩ := h a (by dsimp [a]; omega) L (by dsimp [L]; omega)
    refine ⟨M, ?_⟩
    intro x off edge
    have away : x ∉ Set.range r := by
      rintro ⟨j,rfl⟩
      by_cases hj : j < k
      · exact ind j a (by dsimp [a]; omega) edge.symm
      · exact off ⟨j-k, congrArg r (by omega : k+(j-k) = j)⟩
    obtain ⟨j,lo,hi,hx⟩ := cover x away edge
    have bound : k+N ≤ j := le_trans (le_max_right _ _) lo
    refine ⟨j-k, by omega, by omega, ?_⟩
    change G.Adj (r (k+(j-k))) x
    rwa [show k+(j-k) = j by omega]

/-- If all late attachments recur, the missing sets are infinite. A finite
set of exceptions could be recovered by extending the window just once. -/
theorem infinite_delays {V : Type} (G : SimpleGraph V) (r : ℕ ↪ V)
    (ray : ∀ i, G.Adj (r i) (r (i+1)))
    (ind : ∀ i j, i+1 < j → ¬G.Adj (r i) (r j))
    (bad : ¬∃ B, IsSelfMinorModel G B ∧ IsProperModel G B) (k : ℕ)
    (returns : ∀ i > k, ∀ x ∉ Set.range r, G.Adj (r i) x →
      ∀ n : ℕ, ∃ j ≥ n, G.Adj (r j) x) (p : ℕ) :
    ∃ i > p, ∃ N > i, ∀ M : ℕ, {x | x ∉ Set.range r ∧ G.Adj (r i) x ∧
      ∀ j, N ≤ j → j < M → ¬G.Adj (r j) x}.Infinite := by
  classical
  obtain ⟨i,hi,N,hN,miss⟩ := missed_windows G r ray ind bad (max k p)
  refine ⟨i,by omega,N,hN,?_⟩
  intro M
  let S := {x | x ∉ Set.range r ∧ G.Adj (r i) x ∧
      ∀ j, N ≤ j → j < M → ¬G.Adj (r j) x}
  change ¬ S.Finite
  intro fin
  have hits (x : S) : ∃ j ≥ N, G.Adj (r j) x.val :=
    returns i (by omega) x.val x.property.1 x.property.2.1 N
  choose f after hit using hits
  let _ : Finite S := fin
  obtain ⟨U,hu⟩ := (Set.finite_range f).bddAbove
  obtain ⟨x,off,adj,none⟩ := miss (max M (U+1))
  let v : S := ⟨x,off,adj,fun j lo lt => none j lo (by omega)⟩
  have le : f v ≤ U := hu (Set.mem_range_self v)
  exact none (f v) (after v) (by omega) (hit v)

/-- Failure of unbounded final contacts implies cofinal returns on a tail. -/
theorem returns_of_no_last {V : Type} (G : SimpleGraph V) (r : ℕ ↪ V)
    (k : ℕ) (h : ∀ i > k, ∀ x ∉ Set.range r, G.Adj (r i) x →
        ∃ j > i, G.Adj (r j) x) :
    ∀ i > k, ∀ x ∉ Set.range r, G.Adj (r i) x →
      ∀ n : ℕ, ∃ j ≥ n, G.Adj (r j) x := by
  intro i hi x hx edge n
  by_contra! stop
  let S := {j : ℕ | G.Adj (r j) x}
  have fin : S.Finite := (Set.finite_Iio n).subset (fun j hj =>
    show j < n from lt_of_not_ge (fun ge => stop j ge hj))
  obtain ⟨a,ha,top⟩ := Set.exists_max_image S (fun j => j) fin ⟨i,edge⟩
  obtain ⟨j,aj,hj⟩ := h a (lt_of_lt_of_le hi (top i edge)) x hx ha
  exact (not_lt_of_ge (top j hj)) aj

/-- The first residual class has an infinite comb on every induced ray.
Each tooth has its last contact with the ray precisely at its base. -/
def H1 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.Connected →
    (∃ v, (G.neighborSet v).Infinite) →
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


/-- A ray with countably many disjoint connected sets off it, each
touching the ray arbitrarily far along it, forces a countable clique minor.
Neither the ambient graph nor the connected sets need be countable.
No single vertex in a connected set has to return infinitely often. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (r : ℕ ↪ V),
    (∀ n, G.Adj (r n) (r (n+1))) →
    ∀ A : ℕ → Set V, (∀ i, (G.induce (A i)).Connected) →
      (Pairwise fun i j => Disjoint (A i) (A j)) →
      (∀ i, Disjoint (A i) (Set.range r)) →
      (∀ i m, ∃ j ≥ m, ∃ x ∈ A i, G.Adj x (r j)) →
    ∃ C : ℕ → Set V,
      (∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i j, i ≠ j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y)

-- uses note #2504210
-- Generalizes the singleton construction of @NoahWLono in Seymour notes
-- #2504087 and #2504210 to arbitrary disjoint connected sets.
theorem H2_holds : H2 := by
  classical
  intro V G r ray A connected separate outside recurs
  choose t hlow hit using recurs
  let b : ℕ → ℕ := Nat.rec 0 (fun n m => (Finset.range (n+1)).sup (fun i => t i m) + 1)
  have upper {i n : ℕ} (h : i ≤ n) : t i (b n) < b (n+1) :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun k => t k (b n))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))
  have step (n : ℕ) : b n < b (n+1) := (hlow n _).trans_lt (upper le_rfl)
  have mono := strictMono_nat_of_lt_succ step
  let S (n : ℕ) := r '' Set.Ico (b n) (b (n+1))
  let D (n : ℕ) := A n ∪ S n
  have contact {i n : ℕ} (h : i ≤ n) : r (t i (b n)) ∈ S n :=
    ⟨_, ⟨hlow i _, upper h⟩, rfl⟩
  have off (i n : ℕ) : Disjoint (A i) (S n) := by
    apply Set.disjoint_left.mpr
    rintro z hz ⟨j,_,hj⟩
    exact Set.disjoint_left.mp (outside i) hz ⟨j,hj⟩
  have dis {i j : ℕ} (h : i < j) : Disjoint (D i) (D j) := by
    apply Set.disjoint_left.mpr
    rintro z (hz|hz) (hw|hw)
    · exact Set.disjoint_left.mp (separate h.ne) hz hw
    · exact Set.disjoint_left.mp (off i j) hz hw
    · exact Set.disjoint_left.mp (off j i) hw hz
    · obtain ⟨u,⟨_,hu⟩,rfl⟩ := hz
      obtain ⟨v,⟨hv,_⟩,eq⟩ := hw
      rw [r.injective eq] at hv
      exact hu.not_ge ((mono.monotone (Nat.succ_le_of_lt h)).trans hv)
  refine ⟨D,?_,?_,?_⟩
  · intro n
    obtain ⟨x,hx,edge⟩ := hit n (b n)
    refine ⟨?_,x,Or.inl hx⟩
    exact connected_induce_union (connected n).preconnected
      (connected_interval G r ray _ _ (step n)).preconnected hx (contact le_rfl) edge
  · intro i j ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact dis h
    · exact (dis h).symm
  · intro i j _
    rcases le_total i j with h|h
    · obtain ⟨x,hx,edge⟩ := hit i (b j)
      exact ⟨x,Or.inl hx,_,Or.inr (contact h),edge⟩
    · obtain ⟨x,hx,edge⟩ := hit j (b i)
      exact ⟨_,Or.inr (contact h),x,Or.inl hx,edge.symm⟩

theorem main : H1 → H2 → OMA.R_opg_seymours_self_minor_conjecture_R3_H3_R3.H2 := by
  classical
  intro finalContacts centers V _ _ G conn deg clique shift pack
  by_contra bad
  apply bad
  apply finalContacts V G conn deg clique shift pack
  intro r ray ind
  by_cases unbounded : ∀ k : ℕ, ∃ i > k, ∃ x ∉ Set.range r, G.Adj (r i) x ∧
      ∀ j > i, ¬G.Adj (r j) x
  · obtain ⟨p,mono,hp⟩ := Nat.exists_strictMono_subsequence unbounded
    choose x outside adj last using hp
    have ne {i j : ℕ} (lt : i < j) : x i ≠ x j := by
      intro eq
      exact last i (p j) (mono lt) (eq.symm ▸ adj j)
    have inj : Function.Injective x := by
      intro i j eq
      exact le_antisymm (le_of_not_gt fun h => ne h eq.symm) (le_of_not_gt fun h => ne h eq)
    exact ⟨p,mono,⟨x,inj⟩,fun i => ⟨outside i,adj i,last i⟩⟩
  · push Not at unbounded
    obtain ⟨k,hk⟩ := unbounded
    have ret := returns_of_no_last G r k hk
    obtain ⟨i,hi,N,_,miss⟩ := infinite_delays G r ray ind bad k ret k
    let T := {x | x ∉ Set.range r ∧ G.Adj (r i) x ∧
      ∀ j, N ≤ j → j < N → ¬G.Adj (r j) x}
    let e : ℕ ↪ T := Set.Infinite.natEmbedding T (miss N)
    let A (n : ℕ) : Set V := {(e n).val}
    exfalso
    apply clique
    refine centers V G r ray A (fun _ => Connected.of_subsingleton) ?_ ?_ ?_
    · intro a b ne
      exact Set.disjoint_singleton.mpr (fun h => ne (e.injective (Subtype.ext h)))
    · intro n
      exact Set.disjoint_singleton_left.mpr (e n).property.1
    · intro n m
      obtain ⟨j,hj,adj⟩ := ret i hi _ (e n).property.1 (e n).property.2.1 m
      exact ⟨j,hj,_,rfl,adj.symm⟩

end OMA.R_opg_seymours_self_minor_conjecture_R3_H3_R3_H2_R1
