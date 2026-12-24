import OMAReductions.R_LovaszConjecture_lovasz_conjecture_variants_dense_R3

/-!
Two rotations on the same path. Cut at the s-th neighbour of the initial
vertex. If the last vertex has t neighbours at or after the cut, the two
rotations act independently. Otherwise take its early neighbours and the
late neighbours of the initial vertex, and use the two crossing chords.
-/

namespace PairedRotations
open SimpleGraph Finset
variable {V : Type} {G : SimpleGraph V} {l : List V} {a b : V}

private def Ends (G : SimpleGraph V) (l : List V) (x y : V) : Prop :=
  ∃ p : List V, p.Perm l ∧ p.IsChain G.Adj ∧ p.head? = some x ∧ p.getLast? = some y

private lemma join {L M : List V} (h : L.IsChain G.Adj) (k : M.IsChain G.Adj)
    (hl : L.getLast? = some a) (hm : M.head? = some b) (e : G.Adj a b) :
    (L ++ M).IsChain G.Adj := by
  apply h.append k
  rw [hl, hm]
  simpa using e

private lemma rev {L : List V} (h : L.IsChain G.Adj) : L.reverse.IsChain G.Adj :=
  List.isChain_reverse.mpr (h.imp fun _ _ e => e.symm)

private lemma atIndex (l : List V) (a : V) {i : ℕ} (h : i < l.length) :
    l[i]? = some (l.getD i a) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- Cut before positions i and j. Reverse the outer blocks for separate
rotations, or move the middle block to the front for crossing chords. -/
private lemma rotate (h : l.IsChain G.Adj) (ha : l.head? = some a)
    (hb : l.getLast? = some b) {i j : ℕ} (hi : 0 < i) (hij : i < j) (hj : j < l.length) :
    let f := fun t => l.getD t a
    (G.Adj a (f i) → G.Adj b (f (j-1)) → Ends G l (f (i-1)) (f j)) ∧
    (G.Adj b (f (i-1)) → G.Adj a (f (j-1)) → Ends G l (f i) (f j)) := by
  let L := l.take i
  let M := (l.drop i).take (j-i)
  let R := l.drop j
  have split : (L ++ M) ++ R = l := by
    unfold L M R
    rw [← List.take_add, Nat.add_sub_of_le hij.le, List.take_append_drop]
  have cl : L.IsChain G.Adj := h.take i
  have cm : M.IsChain G.Adj := (h.drop i).take (j-i)
  have cr : R.IsChain G.Adj := h.drop j
  have lh : L.head? = some a := by unfold L; rw [List.head?_take, if_neg hi.ne', ha]
  have le : L.getLast? = some (l.getD (i-1) a) := by
    unfold L
    rw [List.getLast?_take, if_neg hi.ne', atIndex l a (show i-1 < l.length by omega)]
    rfl
  have mh : M.head? = some (l.getD i a) := by
    unfold M
    rw [List.head?_take, if_neg (by omega), List.head?_drop]
    exact atIndex l a (by omega)
  have me : M.getLast? = some (l.getD (j-1) a) := by
    unfold M
    rw [List.getLast?_take, if_neg (by omega), List.getElem?_drop,
      show i + (j-i-1) = j-1 by omega, atIndex l a (show j-1 < l.length by omega)]
    rfl
  have rh : R.head? = some (l.getD j a) := by
    unfold R
    rw [List.head?_drop, atIndex l a hj]
  have re : R.getLast? = some b := by
    unfold R
    rw [List.getLast?_drop, if_neg (by omega), hb]
  constructor
  · intro ea eb
    refine ⟨(L.reverse ++ M) ++ R.reverse, ?_, ?_, ?_, ?_⟩
    · exact ((L.reverse_perm.append_right M).append R.reverse_perm).trans (by rw [split])
    · apply join (join (rev cl) cm (by rw [List.getLast?_reverse, lh]) mh ea) (rev cr) _ _ eb.symm
      · rw [List.getLast?_append, me]; rfl
      · rw [List.head?_reverse, re]
    · simp only [List.head?_append, List.head?_reverse, le]; rfl
    · rw [List.getLast?_append, List.getLast?_reverse, rh]; rfl
  · intro eb ea
    refine ⟨(M ++ L) ++ R.reverse, ?_, ?_, ?_, ?_⟩
    · exact (List.perm_append_comm.append R.reverse_perm).trans (by rw [split])
    · apply join (join cm cl me lh ea.symm) (rev cr) _ _ eb.symm
      · rw [List.getLast?_append, le]; rfl
      · rw [List.head?_reverse, re]
    · simp only [List.head?_append, mh]; rfl
    · rw [List.getLast?_append, List.getLast?_reverse, rh]; rfl

private lemma separate {A B : Finset ℕ} {s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    (ha : s+t ≤ A.card+1) (hb : s+t ≤ B.card+1) :
    ∃ I J : Finset ℕ, I.card = s ∧ J.card = t ∧
      ((I ⊆ A ∧ J ⊆ B ∧ ∀ i ∈ I, ∀ j ∈ J, i ≤ j) ∨
       (I ⊆ B ∧ J ⊆ A ∧ ∀ i ∈ I, ∀ j ∈ J, i < j)) := by
  have hex : ∃ k : ℕ, s ≤ (A.filter fun i => i ≤ k).card := by
    refine ⟨A.sup id, ?_⟩
    rw [filter_true_of_mem (fun i hi => show i ≤ A.sup id from le_sup (f:=id) hi)]
    omega
  let k := Nat.find hex
  have enough : s ≤ (A.filter fun i => i ≤ k).card := Nat.find_spec hex
  have small : (A.filter fun i => i < k).card < s := by
    by_cases hz : k = 0
    · simpa [hz] using hs
    have low : ¬ s ≤ (A.filter fun i => i ≤ k-1).card :=
      Nat.find_min hex (show k-1 < k by omega)
    rw [show (A.filter fun i => i < k) = (A.filter fun i => i ≤ k-1) by
      apply filter_congr; intro i _; omega]
    omega
  by_cases h : t ≤ (B.filter fun i => ¬ i < k).card
  · obtain ⟨I,hI,eI⟩ := exists_subset_card_eq enough
    obtain ⟨J,hJ,eJ⟩ := exists_subset_card_eq h
    refine ⟨I,J,eI,eJ,Or.inl ⟨Subset.trans hI (filter_subset _ _),
      Subset.trans hJ (filter_subset _ _),?_⟩⟩
    intro i hi j hj
    exact (mem_filter.mp (hI hi)).2.trans (le_of_not_gt (mem_filter.mp (hJ hj)).2)
  · have a := card_filter_add_card_filter_not (s:=A) fun i => i < k
    have b := card_filter_add_card_filter_not (s:=B) fun i => i < k
    obtain ⟨I,hI,eI⟩ := exists_subset_card_eq (show s ≤ (B.filter fun i => i < k).card by omega)
    obtain ⟨J,hJ,eJ⟩ := exists_subset_card_eq (show t ≤ (A.filter fun i => ¬ i < k).card by omega)
    refine ⟨I,J,eI,eJ,Or.inr ⟨Subset.trans hI (filter_subset _ _),
      Subset.trans hJ (filter_subset _ _),?_⟩⟩
    intro i hi j hj
    exact lt_of_lt_of_le (mem_filter.mp (hI hi)).2 (le_of_not_gt (mem_filter.mp (hJ hj)).2)

private lemma inject (a : V) (nd : l.Nodup) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (e : l.getD i a = l.getD j a) : i = j := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj, Option.getD_some] at e
  exact nd.getElem_inj_iff.mp e

private def Family (G : SimpleGraph V) (l : List V) (s t : ℕ) : Prop :=
  ∃ A B : Finset V, A.card = s ∧ B.card = t ∧ Disjoint A B ∧
    ∀ x ∈ A, ∀ y ∈ B, Ends G l x y

private lemma liftSets [DecidableEq V] (a : V) (nd : l.Nodup) (I J : Finset ℕ)
    (u w : ℕ → ℕ) (hu : ∀ i ∈ I, u i < l.length) (hw : ∀ j ∈ J, w j < l.length)
    (uj : Set.InjOn u I) (wj : Set.InjOn w J)
    (sep : ∀ i ∈ I, ∀ j ∈ J, u i < w j)
    (he : ∀ i ∈ I, ∀ j ∈ J, Ends G l (l.getD (u i) a) (l.getD (w j) a)) :
    Family G l I.card J.card := by
  let f i := l.getD i a
  refine ⟨I.image (f ∘ u), J.image (f ∘ w), card_image_iff.mpr ?_, card_image_iff.mpr ?_, ?_, ?_⟩
  · intro i hi j hj e
    exact uj hi hj (inject a nd (hu i hi) (hu j hj) e)
  · intro i hi j hj e
    exact wj hi hj (inject a nd (hw i hi) (hw j hj) e)
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,e⟩ := mem_image.mp hy
    exact (sep i hi j hj).ne (inject a nd (hu i hi) (hw j hj) e.symm)
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact he i hi j hj

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

private def positions (G : SimpleGraph V) [DecidableRel G.Adj] (l : List V) (a x : V) :=
  (range l.length).filter fun i => G.Adj x (l.getD i a)

private lemma many (a x : V) (h : ∀ v, G.Adj x v → v ∈ l) :
    G.minDegree ≤ (positions G l a x).card := by
  let f i := l.getD i a
  have sub : G.neighborFinset x ⊆ (positions G l a x).image f := by
    intro v hv
    have e := (G.mem_neighborFinset x v).mp hv
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (h v e)
    have d : l.getD i a = l[i] := by
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,by rw [d];exact e⟩,d⟩
  have c := G.minDegree_le_degree x
  rw [← G.card_neighborFinset_eq_degree] at c
  exact c.trans ((card_le_card sub).trans card_image_le)

omit [Fintype V] [DecidableEq V] in
private lemma interior {x : V} (ha : l.head? = some a) (hb : l.getLast? = some b)
    (ea : ¬ G.Adj x a) (eb : ¬ G.Adj x b) {i : ℕ} (hi : i ∈ positions G l a x) :
    0 < i ∧ i+1 < l.length ∧ G.Adj x (l.getD i a) := by
  obtain ⟨hl,he⟩ := mem_filter.mp hi
  replace hl := mem_range.mp hl
  have e := atIndex l a hl
  refine ⟨?_,?_,he⟩
  · by_contra! h
    rw [List.head?_eq_getElem?, show 0 = i by omega, e] at ha
    exact ea ((Option.some.inj ha) ▸ he)
  · by_contra! h
    rw [List.getLast?_eq_getElem?, show l.length-1=i by omega, e] at hb
    exact eb ((Option.some.inj hb) ▸ he)

omit [Fintype V] in
private lemma paired (h : l.IsChain G.Adj) (nd : l.Nodup)
    (ha : l.head? = some a) (hb : l.getLast? = some b) (e : ¬ G.Adj a b)
    (I J : Finset ℕ)
    (ch : (I ⊆ positions G l a a ∧ J ⊆ positions G l a b ∧ ∀ i ∈ I, ∀ j ∈ J, i ≤ j) ∨
       (I ⊆ positions G l a b ∧ J ⊆ positions G l a a ∧ ∀ i ∈ I, ∀ j ∈ J, i < j)) :
    Family G l I.card J.card := by
  have hA := fun {i} (hi : i ∈ positions G l a a) => interior ha hb G.irrefl e hi
  have hB := fun {i} (hi : i ∈ positions G l a b) =>
    interior ha hb (show ¬ G.Adj b a from fun h' => e h'.symm) G.irrefl hi
  rcases ch with ⟨u,w,d⟩ | ⟨u,w,d⟩
  · apply liftSets a nd I J (fun i => i-1) (fun j => j+1)
    · intro i hi
      have := hA (u hi)
      omega
    · exact fun _ hj => (hB (w hj)).2.1
    · intro i hi j hj eq
      have := hA (u hi)
      have := hA (u hj)
      change i-1 = j-1 at eq
      omega
    · intro i _ j _ eq
      exact Nat.add_right_cancel eq
    · intro i hi j hj
      have := d i hi j hj
      omega
    · intro i hi j hj
      obtain ⟨pos,_,ea⟩ := hA (u hi)
      obtain ⟨_,lt,eb⟩ := hB (w hj)
      exact (rotate h ha hb pos (Nat.lt_succ_of_le (d i hi j hj)) lt).1 ea eb
  · apply liftSets a nd I J (fun i => i+1) (fun j => j+1)
    · exact fun _ hi => (hB (u hi)).2.1
    · exact fun _ hj => (hA (w hj)).2.1
    · intro i _ j _ eq
      exact Nat.add_right_cancel eq
    · intro i _ j _ eq
      exact Nat.add_right_cancel eq
    · exact fun i hi j hj => Nat.succ_lt_succ (d i hi j hj)
    · intro i hi j hj
      obtain ⟨_,_,eb⟩ := hB (u hi)
      obtain ⟨_,lt,ea⟩ := hA (w hj)
      exact (rotate h ha hb (Nat.zero_lt_succ i) (Nat.succ_lt_succ (d i hi j hj)) lt).2 eb ea

end PairedRotations

open PairedRotations in
theorem OMA.solution : OMA.R_LovaszConjecture_lovasz_conjecture_variants_dense_R3.H1 := by
  intro V _ _ G _ l a b nd h ha hb e na nb s t hs ht eq
  have A := many a a na
  have B := many a b nb
  obtain ⟨I,J,rfl,rfl,ch⟩ := separate hs ht
    (eq.le.trans (Nat.add_le_add_right A 1)) (eq.le.trans (Nat.add_le_add_right B 1))
  exact paired h nd ha hb e I J ch
