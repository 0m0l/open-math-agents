import OMAReductions.R_opg_seymours_self_minor_conjecture_R3

/-!
# Chains of finite connected pieces in the locally finite self-minor problem

Marked finite graph minors can be assembled along any chain joined by one
bridge between consecutive pieces. The two terminals in a piece may coincide.
Uniformly bounded orders are settled here by finite adjacency tables. Only
strictly increasing orders need the labelled finite graph-minor theorem of
Robertson and Seymour, Graph Minors XXIII.
https://web.math.princeton.edu/~pds/papers/GM23/GM23.pdf
-/

-- Credit: @i-qedaudit

open Set SimpleGraph OMA.S_opg_seymours_self_minor_conjecture

universe u v

namespace OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R1

/-- The two-marked finite graph-minor theorem, expressed with finite induced
subgraphs of a common ambient graph. The two marked vertices may coincide.
Only sequences of strictly increasing orders are needed. This is the vertex-labelled minor theorem of Robertson--Seymour,
Graph Minors XXIII, specialized to two marks. -/
def H1 : Prop := ∀ (V : Type) (G : SimpleGraph V) (s : ℕ → Set V) (l r : ℕ → V),
    (∀ i, (s i).Finite ∧ l i ∈ s i ∧ r i ∈ s i) → StrictMono (fun i => (s i).ncard) →
    ∃ i j, i < j ∧ ∃ M : V → Set V,
      (∀ x ∈ s i, (G.induce (M x)).Connected ∧ M x ⊆ s j) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧
      l j ∈ M (l i) ∧ r j ∈ M (r i)

/-- The remaining locally finite graphs satisfy the hypotheses of the parent
step and admit no decomposition into finite connected levels linked only by
a single edge between consecutive levels. -/
def H2 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.Connected →
    (∀ v, (G.neighborSet v).Finite) →
    (¬∃ F : Finset V, ∀ u v : V, G.Adj u v → u ∈ F ∨ v ∈ F) →
    (¬∃ C : ℕ → Set V,
      (∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i j, i≠j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y)) →
    (∀ o : V, ∃ r : ℕ ↪ V, r 0=o ∧ (∀ n, G.Adj (r n) (r (n+1))) ∧
      (∀ n, G.dist o (r n)=n) ∧
      ∃ k : ℕ → ℕ, ∃ t : ℕ ↪ V, (∀ i, k i+6≤k (i+1)) ∧
        (∀ i, t i ∉ Set.range r ∧ ¬G.Adj (t i) (r (k i+2))) ∧
        (Pairwise fun i j => ¬G.Adj (t i) (t j)) ∧
        (∀ i j, G.Adj (t i) (r (k j+1)) ↔ i=j)) →
    (¬ ∃ (level : V → ℕ) (l r : ℕ → V),
      (∀ i, level (l i) = i ∧ level (r i) = i) ∧
      (∀ i, {x | level x = i}.Finite ∧ (G.induce {x | level x = i}).Connected) ∧
      (∀ i, G.Adj (r i) (l (i+1))) ∧
      ∀ x y, G.Adj x y → level x = level y ∨
        (x = r (level x) ∧ y = l (level y) ∧ level x+1 = level y) ∨
        (y = r (level y) ∧ x = l (level x) ∧ level y+1 = level x)) →
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

/-- In a sequence with no bad subsequence, all sufficiently late entries
are dominated at arbitrarily late indices.  Reflexivity and transitivity are
unnecessary for this direction. -/
theorem eventual_domination (R : ℕ → ℕ → Prop)
    (good : ∀ f : ℕ → ℕ, StrictMono f → ∃ i j, i < j ∧ R (f i) (f j)) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ K : ℕ, ∃ j ≥ K, R i j := by
  classical
  by_contra! bad
  choose a lower cutoff avoid using bad
  let T := Nat.rec (motive := fun _ => ℕ) 0 (fun _ t => max (a t+1) (cutoff t))
  have lt (n : ℕ) : a (T n) < T (n+1) := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have cut (n : ℕ) : cutoff (T n) ≤ T (n+1) := le_max_right _ _
  have mono : StrictMono T := strictMono_nat_of_lt_succ fun n => (lower (T n)).trans_lt (lt n)
  have amono : StrictMono (a ∘ T) := strictMono_nat_of_lt_succ fun n => (lt n).trans_le (lower (T (n+1)))
  obtain ⟨i,j,ij,yes⟩ := good (a ∘ T) amono
  exact avoid (T i) (a (T j)) (((cut i).trans (mono.monotone ij)).trans (lower (T j))) yes

/-- Keep a finite prefix unchanged and match every later index into the
tail, leaving an interval for a genuine contraction. -/
theorem shift_indices (R : ℕ → ℕ → Prop) (refl : ∀ i, R i i)
    (good : ∀ f : ℕ → ℕ, StrictMono f → ∃ i j, i < j ∧ R (f i) (f j)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ (∀ n, R n (j n)) ∧ ∃ n, j n+2 ≤ j (n+1) := by
  classical
  obtain ⟨N,late⟩ := eventual_domination R good
  let pick (i k : ℕ) := if hi : N ≤ i then (late i hi k).choose else i
  let j := Nat.rec (motive := fun _ => ℕ) 0 (fun n prev => pick (n+1) (prev+2))
  have early (i : ℕ) (hi : i < N) : j i = i := by
    cases i with
    | zero => rfl
    | succ i => exact dif_neg (not_le.mpr hi)
  have large (n : ℕ) (hn : N ≤ n+1) : j n+2 ≤ j (n+1) := by
    change j n+2 ≤ pick (n+1) (j n+2)
    simpa [pick,hn] using (late (n+1) hn (j n+2)).choose_spec.1
  refine ⟨j,strictMono_nat_of_lt_succ (fun n => ?_),?_,N,large N (Nat.le_succ N)⟩
  · by_cases hn : N ≤ n+1
    · have := large n hn
      omega
    · rw [early n (by omega),early (n+1) (by omega)]
      omega
  · intro n
    cases n with
    | zero => exact refl 0
    | succ n =>
      by_cases hn : N ≤ n+1
      · change R (n+1) (pick (n+1) (j n+2))
        simpa [pick,hn] using (late (n+1) hn (j n+2)).choose_spec.2
      · rw [early (n+1) (Nat.lt_of_not_ge hn)]
        exact refl _

/-- Attach connected consecutive levels to a connected set containing the
right terminal of the starting level. The right terminal of the last level
lies in the resulting connected branch set. -/
theorem connected_interval {V : Type u} (G : SimpleGraph V) (level : V → ℕ)
    (left right : ℕ → V) (hl : ∀ i, level (left i) = i) (hr : ∀ i, level (right i) = i)
    (conn : ∀ i, (G.induce {x | level x = i}).Connected)
    (bridge : ∀ i, G.Adj (right i) (left (i+1))) (K : Set V) (base : (G.induce K).Connected)
    (a : ℕ) (root : right a ∈ K) (m : ℕ) :
    (G.induce (K ∪ {x | a < level x ∧ level x ≤ a+m})).Connected ∧
      right (a+m) ∈ K ∪ {x | a < level x ∧ level x ≤ a+m} := by
  induction m with
  | zero =>
    have empty : {x : V | a < level x ∧ level x ≤ a+0} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact (not_lt_of_ge (show level x ≤ a from hx.2)) hx.1
    rw [empty,Set.union_empty,Nat.add_zero]
    exact ⟨base,root⟩
  | succ m ih =>
    let S := K ∪ {x | a < level x ∧ level x ≤ a+m}
    let T := {x | level x = a+m+1}
    have split : K ∪ {x | a < level x ∧ level x ≤ a+(m+1)} = S ∪ T := by
      ext z
      change (z ∈ K ∨ a < level z ∧ level z ≤ a+(m+1)) ↔
        (z ∈ K ∨ a < level z ∧ level z ≤ a+m) ∨ level z = a+m+1
      by_cases h : z ∈ K
      · simp only [h,true_or]
      · simp only [h,false_or]
        omega
    rw [split]
    refine ⟨G.connected_induce_union ih.1.preconnected (conn (a+m+1)).preconnected
      ih.2 (show left (a+m+1) ∈ T from hl _) (bridge (a+m)),?_⟩
    exact Or.inr (hr _)

/-- Splice local two-terminal minor models across a strictly increasing
index sequence. Every skipped level is absorbed into the branch containing
the preceding right terminal. -/
theorem splice_models {V : Type u} (G : SimpleGraph V) (level : V → ℕ)
    (left right : ℕ → V) (hl : ∀ i, level (left i) = i) (hr : ∀ i, level (right i) = i)
    (conn : ∀ i, (G.induce {x | level x = i}).Connected)
    (bridge : ∀ i, G.Adj (right i) (left (i+1)))
    (cross : ∀ x y, G.Adj x y → level x = level y ∨
      (x = right (level x) ∧ y = left (level y) ∧ level x+1 = level y) ∨
      (y = right (level y) ∧ x = left (level x) ∧ level y+1 = level x))
    (j : ℕ → ℕ) (mono : StrictMono j) (gap : ∃ n, j n+2 ≤ j (n+1))
    (M : ℕ → V → Set V)
    (sets : ∀ i x, level x = i → (G.induce (M i x)).Connected ∧ ∀ z ∈ M i x, level z = j i)
    (disj : ∀ i x y, level x = i → level y = i → x ≠ y → Disjoint (M i x) (M i y))
    (edge : ∀ i x y, level x = i → level y = i → G.Adj x y →
      ∃ z ∈ M i x, ∃ w ∈ M i y, G.Adj z w)
    (lmem : ∀ i, left (j i) ∈ M i (left i)) (rmem : ∀ i, right (j i) ∈ M i (right i)) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  let B (x : V) := M (level x) x ∪ {z |
    x = right (level x) ∧ j (level x) < level z ∧ level z < j (level x+1)}
  have basic (x z : V) (hz : z ∈ M (level x) x) : z ∈ B x := Or.inl hz
  have interval (x z : V) (hz : z ∈ B x) : j (level x) ≤ level z ∧ level z < j (level x+1) := by
    rcases hz with h | ⟨_,lo,hi⟩
    · rw [(sets _ x rfl).2 z h]
      exact ⟨le_rfl,mono (Nat.lt_succ_self _)⟩
    · exact ⟨lo.le,hi⟩
  have root_edge (n : ℕ) : ∃ z ∈ B (right n), ∃ w ∈ B (left (n+1)), G.Adj z w := by
    have inc : j n < j (n+1) := mono (Nat.lt_succ_self n)
    let k := j (n+1)-1
    have succ : k+1=j (n+1) := Nat.sub_add_cancel (by omega : 1 ≤ j (n+1))
    have last : right k ∈ B (right n) := by
      by_cases eq : k=j n
      · rw [eq]
        apply basic
        rw [hr]
        exact rmem n
      · right
        change right n = right (level (right n)) ∧ _ ∧ _
        rw [hr n,hr k]
        exact ⟨rfl,by omega,by omega⟩
    refine ⟨right k,last,left (j (n+1)),basic _ _ ?_,?_⟩
    · rw [hl]
      exact lmem (n+1)
    · rw [← succ]
      exact bridge k
  refine ⟨B,⟨?_,?_,?_⟩,?_⟩
  · intro x
    let n := level x
    by_cases isRoot : x = right n
    · have cap : j n < j (n+1) := mono (Nat.lt_succ_self n)
      let m := j (n+1)-j n-1
      have split : B x = M n x ∪ {z | j n < level z ∧ level z ≤ j n+m} := by
        ext z
        change (z ∈ M n x ∨ x = right n ∧ j n < level z ∧ level z < j (n+1)) ↔
          z ∈ M n x ∨ j n < level z ∧ level z ≤ j n+m
        apply or_congr Iff.rfl
        have endeq : j n+m+1 = j (n+1) := by
          change j n+(j (n+1)-j n-1)+1=j (n+1)
          omega
        constructor
        · rintro ⟨_,lo,hi⟩
          exact ⟨lo,by omega⟩
        · rintro ⟨lo,hi⟩
          exact ⟨isRoot,lo,by omega⟩
      rw [split]
      exact (connected_interval G level left right hl hr conn bridge (M n x) (sets n x rfl).1
        (j n) (by rw [isRoot]; exact rmem n) m).1
    · have plain : B x = M n x := by
        ext z
        change (z ∈ M n x ∨ x = right n ∧ _ ∧ _) ↔ z ∈ M n x
        simp [isRoot]
      rw [plain]
      exact (sets _ x rfl).1
  · intro x y ne
    apply Set.disjoint_left.mpr
    intro z hx hy
    have ix := interval x z hx
    have iy := interval y z hy
    have same : level y = level x := by
      by_contra diff
      rcases lt_or_gt_of_ne diff with h | h
      · have h' := mono.monotone (show level y+1 ≤ level x from h)
        omega
      · have h' := mono.monotone (show level x+1 ≤ level y from h)
        omega
    have e : (z ∈ M (level x) x ∨ (x = right (level x) ∧ j (level x) < level z ∧ level z < j (level x+1))) := hx
    have e' : (z ∈ M (level x) y ∨ (y = right (level x) ∧ j (level x) < level z ∧ level z < j (level x+1))) := by
      simpa only [B,same,Set.mem_union,Set.mem_ofPred_eq] using hy
    rcases e with base | extra <;> rcases e' with base' | extra'
    · exact Set.disjoint_left.mp (disj _ x y rfl same ne) base base'
    · exact extra'.2.1.ne ((sets _ x rfl).2 z base).symm
    · exact extra.2.1.ne ((sets _ y same).2 z base').symm
    · exact ne (extra.1.trans extra'.1.symm)
  · intro x y adj
    rcases cross x y adj with same | ⟨rx,ly,consecutive⟩ | ⟨ry,lx,consecutive⟩
    · obtain ⟨z,hz,w,hw,zw⟩ := edge (level x) x y rfl same.symm adj
      exact ⟨z,basic x z hz,w,basic y w (same ▸ hw),zw⟩
    · have a := root_edge (level x)
      rwa [← rx,consecutive,← ly] at a
    · obtain ⟨w,hw,z,hz,adj'⟩ := root_edge (level y)
      rw [← ry] at hw
      rw [consecutive,← lx] at hz
      exact ⟨z,hz,w,hw,adj'.symm⟩
  · obtain ⟨n,skip⟩ := gap
    refine Or.inr (Or.inl ⟨right n,right (j n),?_,left (j n+1),?_,?_⟩)
    · apply basic
      rw [hr]
      exact rmem n
    · right
      change right n = right (level (right n)) ∧ _ ∧ _
      rw [hr,hl]
      exact ⟨rfl,by omega,by omega⟩
    · intro eq
      have h := congrArg level eq
      rw [hr,hl] at h
      omega

/-- Two marks and an adjacency table on a common finite alphabet furnish
finitely many descriptions. Some two finite pieces are root-preservingly
isomorphic whenever their sizes are uniformly bounded. -/
theorem bounded_marked_pair {V : Type u} (G : SimpleGraph V) (s : ℕ → Set V) (l r : ℕ → V)
    (pieces : ∀ i, (s i).Finite ∧ l i ∈ s i ∧ r i ∈ s i) (K : ℕ)
    (bound : ∀ i, (s i).ncard ≤ K) :
    ∃ i j, i < j ∧ ∃ M : V → Set V,
      (∀ x ∈ s i, (G.induce (M x)).Connected ∧ M x ⊆ s j) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧
      l j ∈ M (l i) ∧ r j ∈ M (r i) := by
  classical
  let inst (i : ℕ) : Fintype (s i) := (pieces i).1.fintype
  have card (i : ℕ) : Fintype.card (s i) ≤ K := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact bound i
  let lab (i : ℕ) : s i ↪ Fin K := (Fintype.equivFin (s i)).toEmbedding.trans (Fin.castLEEmb (card i))
  let left (i : ℕ) : s i := ⟨l i,(pieces i).2.1⟩
  let right (i : ℕ) : s i := ⟨r i,(pieces i).2.2⟩
  let adj (i : ℕ) : Set (Fin K × Fin K) := {p | ∃ x y : s i,
    lab i x = p.1 ∧ lab i y = p.2 ∧ G.Adj x y}
  let code (i : ℕ) := (Set.range (lab i),adj i,lab i (left i),lab i (right i))
  obtain ⟨i,j,lt,eq⟩ := Finite.wellQuasiOrdered Eq code
  have range_eq : Set.range (lab i) = Set.range (lab j) := congrArg Prod.fst eq
  have adj_eq : adj i = adj j := congrArg (fun p => p.2.1) eq
  have left_eq : lab i (left i) = lab j (left j) := congrArg (fun p => p.2.2.1) eq
  have right_eq : lab i (right i) = lab j (right j) := congrArg (fun p => p.2.2.2) eq
  have match' (x : s i) : ∃ y : s j, lab j y = lab i x := by
    apply Set.mem_range.mp
    rw [← range_eq]
    exact ⟨x,rfl⟩
  let f (x : s i) : s j := (match' x).choose
  have code_f (x : s i) : lab j (f x) = lab i x := (match' x).choose_spec
  have hf : Function.Injective f := by
    intro x y h
    apply (lab i).injective
    rw [← code_f,← code_f,h]
  have edges (x y : s i) (e : G.Adj x y) : G.Adj (f x) (f y) := by
    have pair : (lab i x,lab i y) ∈ adj i := ⟨x,y,rfl,rfl,e⟩
    rw [adj_eq] at pair
    obtain ⟨x',y',hx,hy,hxy⟩ := pair
    have ex : x' = f x := (lab j).injective (hx.trans (code_f x).symm)
    have ey : y' = f y := (lab j).injective (hy.trans (code_f y).symm)
    rwa [← ex,← ey]
  let M (x : V) : Set V := if hx : x ∈ s i then {((f ⟨x,hx⟩ : s j):V)} else ∅
  have single (x : V) (hx : x ∈ s i) : M x = {((f ⟨x,hx⟩ : s j):V)} := dif_pos hx
  refine ⟨i,j,lt,M,?_,?_,?_,?_,?_⟩
  · intro x hx
    rw [single x hx]
    exact ⟨SimpleGraph.Connected.of_subsingleton,Set.singleton_subset_iff.mpr (f _).property⟩
  · intro x hx y hy ne
    rw [single x hx,single y hy]
    exact Set.disjoint_singleton.mpr (fun same => ne (congrArg Subtype.val (hf (Subtype.ext same))))
  · intro x hx y hy e
    rw [single x hx,single y hy]
    exact ⟨_,rfl,_,rfl,edges ⟨x,hx⟩ ⟨y,hy⟩ e⟩
  · rw [single _ (pieces i).2.1]
    exact congrArg Subtype.val ((lab j).injective ((code_f (left i)).trans left_eq)).symm
  · rw [single _ (pieces i).2.2]
    exact congrArg Subtype.val ((lab j).injective ((code_f (right i)).trans right_eq)).symm

/-- An unbounded sequence of natural sizes admits an increasing-index
subsequence with strictly increasing sizes. -/
theorem unbounded_sizes (a : ℕ → ℕ) (h : ¬ ∃ K, ∀ i, a i ≤ K) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ StrictMono (a ∘ f) := by
  classical
  have late (i : ℕ) : ∃ k, i < k ∧ a i < a k := by
    by_contra! stop
    let K := (Finset.range (i+1)).sup a
    apply h
    refine ⟨K,fun n => ?_⟩
    have before : ∀ m ≤ i, a m ≤ K := fun m hm => Finset.le_sup (Finset.mem_range.mpr (by omega))
    by_cases hn : n ≤ i
    · exact before n hn
    · exact (stop n (by omega)).trans (before i le_rfl)
  let f := Nat.rec (motive := fun _ => ℕ) 0 (fun _ m => (late m).choose)
  exact ⟨f,strictMono_nat_of_lt_succ (fun n => (late (f n)).choose_spec.1),
    strictMono_nat_of_lt_succ (fun n => (late (f n)).choose_spec.2)⟩

theorem chain_model {V : Type} (G : SimpleGraph V)
    (level : V → ℕ) (l r : ℕ → V) (roots : ∀ i, level (l i) = i ∧ level (r i) = i)
    (levels : ∀ i, {x | level x = i}.Finite ∧ (G.induce {x | level x = i}).Connected)
    (bridge : ∀ i, G.Adj (r i) (l (i+1)))
    (cross : ∀ x y, G.Adj x y → level x = level y ∨
      (x = r (level x) ∧ y = l (level y) ∧ level x+1 = level y) ∨
      (y = r (level y) ∧ x = l (level x) ∧ level y+1 = level x))
    (comparison : H1 ∨ ∃ K, ∀ i, {x | level x = i}.ncard ≤ K) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  let R (i j : ℕ) := ∃ M : V → Set V,
    (∀ x, level x = i → (G.induce (M x)).Connected ∧ ∀ z ∈ M x, level z = j) ∧
    (∀ x, level x = i → ∀ y, level y = i → x ≠ y → Disjoint (M x) (M y)) ∧
    (∀ x, level x = i → ∀ y, level y = i → G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧
    l j ∈ M (l i) ∧ r j ∈ M (r i)
  have self (i : ℕ) : R i i := by
    refine ⟨fun x => {x},?_,?_,?_,Set.mem_singleton _,Set.mem_singleton _⟩
    · intro x hx
      exact ⟨SimpleGraph.Connected.of_subsingleton,fun z hz => (show z=x from hz) ▸ hx⟩
    · intro x _ y _ ne
      exact Set.disjoint_singleton.mpr ne
    · exact fun x _ y _ e => ⟨x,rfl,y,rfl,e⟩
  have good (f : ℕ → ℕ) (_ : StrictMono f) : ∃ i j, i < j ∧ R (f i) (f j) := by
    let s (k : ℕ) : Set V := {x | level x = f k}
    have pieces (k : ℕ) : (s k).Finite ∧ l (f k) ∈ s k ∧ r (f k) ∈ s k :=
      ⟨(levels _).1,(roots _).1,(roots _).2⟩
    by_cases bounded : ∃ K, ∀ k, (s k).ncard ≤ K
    · obtain ⟨K,hK⟩ := bounded
      obtain ⟨i,j,lt,M,sets,disj,edge,lm,rm⟩ :=
        bounded_marked_pair G s (l ∘ f) (r ∘ f) pieces K hK
      exact ⟨i,j,lt,M,sets,disj,edge,lm,rm⟩
    · rcases comparison with finite_minor | ⟨K,cap⟩
      · obtain ⟨g,gm,sm⟩ := unbounded_sizes (fun k => (s k).ncard) bounded
        obtain ⟨i,j,lt,M,sets,disj,edge,lm,rm⟩ :=
          finite_minor V G (s ∘ g) (l ∘ f ∘ g) (r ∘ f ∘ g) (fun k => pieces (g k)) sm
        exact ⟨g i,g j,gm lt,M,sets,disj,edge,lm,rm⟩
      · exact (bounded ⟨K,fun k => cap (f k)⟩).elim
  obtain ⟨j,mono,match',gap⟩ := shift_indices R self good
  choose M sets disj edge lm rm using match'
  exact splice_models G level l r (fun i => (roots i).1) (fun i => (roots i).2)
    (fun i => (levels i).2) bridge cross j mono gap M sets
    (fun i x y hx hy => disj i x hx y hy) (fun i x y hx hy => edge i x hx y hy) lm rm

theorem bounded_chain {V : Type} (G : SimpleGraph V)
    (level : V → ℕ) (l r : ℕ → V) (roots : ∀ i, level (l i) = i ∧ level (r i) = i)
    (levels : ∀ i, {x | level x = i}.Finite ∧ (G.induce {x | level x = i}).Connected)
    (bridge : ∀ i, G.Adj (r i) (l (i+1)))
    (cross : ∀ x y, G.Adj x y → level x = level y ∨
      (x = r (level x) ∧ y = l (level y) ∧ level x+1 = level y) ∨
      (y = r (level y) ∧ x = l (level x) ∧ level y+1 = level x))
    (bound : ∃ K, ∀ i, {x | level x = i}.ncard ≤ K) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B :=
  chain_model G level l r roots levels bridge cross (Or.inr bound)

theorem main : H1 → H2 → OMA.R_opg_seymours_self_minor_conjecture_R3.H2 := by
  classical
  intro finite_minor remainder V _ _ G connected localFinite noCover noClique teeth
  by_cases h : ∃ (level : V → ℕ) (l r : ℕ → V),
      (∀ i, level (l i) = i ∧ level (r i) = i) ∧
      (∀ i, {x | level x = i}.Finite ∧ (G.induce {x | level x = i}).Connected) ∧
      (∀ i, G.Adj (r i) (l (i+1))) ∧
      ∀ x y, G.Adj x y → level x = level y ∨
        (x = r (level x) ∧ y = l (level y) ∧ level x+1 = level y) ∨
        (y = r (level y) ∧ x = l (level x) ∧ level y+1 = level x)
  · obtain ⟨level,l,r,roots,levels,bridge,cross⟩ := h
    exact chain_model G level l r roots levels bridge cross (Or.inl finite_minor)
  · exact remainder V G connected localFinite noCover noClique teeth h

end OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R1
