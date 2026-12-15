import OMAStatements.S_mo_308506
import Mathlib

/-! Correctness of the dynamic program and of the shape enumeration. -/

namespace OMA.W308506

open OMA.S_mo_308506

/-! ## Counting orders -/

theorem orders_finite (adj : ℕ → ℕ → Bool) (s : Finset ℕ) (last : ℕ) :
    Finite (Orders adj s last) := by
  have hmem : ∀ o : Orders adj s last, o.val ∈ s.toList.permutations.toFinset := by
    intro o
    rw [List.mem_toFinset, List.mem_permutations]
    apply List.perm_of_nodup_nodup_toFinset_eq o.2.1 (Finset.nodup_toList s)
    rw [o.2.2.1, Finset.toList_toFinset]
  exact Finite.of_injective
    (fun o : Orders adj s last => (⟨o.val, hmem o⟩ : s.toList.permutations.toFinset))
    (fun a b h => by
      apply Subtype.ext
      exact congrArg (fun x : s.toList.permutations.toFinset => (x : List ℕ)) h)

theorem card_orders (adj : ℕ → ℕ → Bool) : ∀ (k : ℕ) (s : Finset ℕ) (last : ℕ), s.card = k →
    Nat.card (Orders adj s last) = walkRec adj k s last := by
  intro k
  induction k with
  | zero =>
    intro s last hs
    rw [Finset.card_eq_zero] at hs
    subst hs
    simp only [walkRec]
    split_ifs with h
    · rw [Nat.card_eq_one_iff_unique]
      refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨[], List.nodup_nil, rfl, h⟩⟩⟩
      have ha := a.2.2.1
      have hb := b.2.2.1
      rw [List.toFinset_eq_empty_iff] at ha hb
      rw [ha, hb]
    · rw [Nat.card_eq_zero]
      left
      constructor
      intro o
      have h1 := o.2.2.1
      rw [List.toFinset_eq_empty_iff] at h1
      have h2 := o.2.2.2
      rw [h1] at h2
      exact h h2
  | succ k ih =>
    intro s last hs
    simp only [walkRec]
    rw [← Finset.sum_filter]
    set T := s.filter (fun y => adj last y = true) with hTdef
    have hT : ∀ y ∈ T, y ∈ s ∧ adj last y = true := fun y hy => Finset.mem_filter.1 hy
    let g : (Σ y : T, Orders adj (s.erase y.val) y.val) → Orders adj s last := fun p =>
      ⟨p.1.val :: p.2.val, by
        obtain ⟨⟨y, hy⟩, ⟨l, hnd, hset, hpath⟩⟩ := p
        have hset' : l.toFinset = s.erase y := hset
        refine ⟨?_, ?_, ?_⟩
        · show (y :: l).Nodup
          refine List.nodup_cons.2 ⟨?_, hnd⟩
          intro hyl
          have h1 : y ∈ l.toFinset := List.mem_toFinset.2 hyl
          rw [hset'] at h1
          simp at h1
        · show (y :: l).toFinset = s
          rw [List.toFinset_cons, hset', Finset.insert_erase (hT y hy).1]
        · exact ⟨(hT y hy).2, hpath⟩⟩
    have ginj : Function.Injective g := by
      rintro ⟨⟨y1, h1⟩, ⟨l1, p1⟩⟩ ⟨⟨y2, h2⟩, ⟨l2, p2⟩⟩ h
      have h' := congrArg Subtype.val h
      simp only [g, List.cons.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      rfl
    have gsurj : Function.Surjective g := by
      rintro ⟨l, hnd, hset, hpath⟩
      cases l with
      | nil =>
        exfalso
        have h0 : s = ∅ := by rw [← hset]; rfl
        rw [h0] at hs
        simp at hs
      | cons y l =>
        have hys : y ∈ s := by rw [← hset]; simp
        obtain ⟨hadj, hpath'⟩ := hpath
        have hy : y ∈ T := Finset.mem_filter.2 ⟨hys, hadj⟩
        obtain ⟨hyl, hnd'⟩ := List.nodup_cons.1 hnd
        refine ⟨⟨⟨y, hy⟩, ⟨l, hnd', ?_, hpath'⟩⟩, rfl⟩
        rw [← hset, List.toFinset_cons, Finset.erase_insert (by simpa using hyl)]
    have hfin : ∀ y : T, Finite (Orders adj (s.erase y.val) y.val) :=
      fun y => orders_finite _ _ _
    rw [← Nat.card_congr (Equiv.ofBijective g ⟨ginj, gsurj⟩), Nat.card_sigma,
      ← Finset.sum_coe_sort T]
    apply Finset.sum_congr rfl
    intro y _
    apply ih
    rw [Finset.card_erase_of_mem (hT y.val y.2).1, hs]
    rfl

/-! ## Reversal -/

theorem pathOK_iff (adj : ℕ → ℕ → Bool) : ∀ (a : ℕ) (l : List ℕ),
    pathOK adj a l ↔ List.IsChain (fun x y => adj x y = true) (a :: (l ++ [0])) := by
  intro a l
  induction l generalizing a with
  | nil =>
    simp only [List.nil_append, List.isChain_cons_cons, List.IsChain.singleton, and_true]
    rfl
  | cons y l ih =>
    rw [List.cons_append, List.isChain_cons_cons, ← ih]
    rfl

theorem pathOK_reverse (adj : ℕ → ℕ → Bool) (hsym : ∀ x y, adj x y = adj y x) (l : List ℕ)
    (h : pathOK adj 0 l) : pathOK adj 0 l.reverse := by
  rw [pathOK_iff] at h ⊢
  have e : (0 :: (l.reverse ++ [0])) = (0 :: (l ++ [0])).reverse := by simp
  rw [e, List.isChain_reverse]
  simpa [hsym] using h

theorem head_ne_last (l : List ℕ) (hnd : l.Nodup) (hlen : 2 ≤ l.length) :
    l.head?.getD 0 ≠ l.getLast?.getD 0 := by
  match l, hnd, hlen with
  | a :: b :: l', hnd, _ =>
    simp only [List.head?_cons, Option.getD_some]
    rw [List.getLast?_cons_cons]
    have hmem : (b :: l').getLast (List.cons_ne_nil _ _) ∈ b :: l' := List.getLast_mem _
    rw [List.getLast?_eq_getLast (List.cons_ne_nil _ _), Option.getD_some]
    intro e
    rw [← e] at hmem
    exact (List.nodup_cons.1 hnd).1 hmem

theorem card_ham (adj : ℕ → ℕ → Bool) (hsym : ∀ x y, adj x y = adj y x) (s : Finset ℕ)
    (hs : 2 ≤ s.card) : Nat.card (CycleOrders adj s) = walkDP adj s 0 / 2 := by
  classical
  haveI := orders_finite adj s 0
  have htot : Nat.card (Orders adj s 0) = walkDP adj s 0 := card_orders adj _ s 0 rfl
  have hlen : ∀ o : Orders adj s 0, 2 ≤ o.val.length := by
    intro o
    rw [← List.toFinset_card_of_nodup o.2.1, o.2.2.1]
    exact hs
  let rev : Orders adj s 0 → Orders adj s 0 := fun o =>
    ⟨o.val.reverse, List.nodup_reverse.2 o.2.1, by rw [List.toFinset_reverse]; exact o.2.2.1,
      pathOK_reverse adj hsym _ o.2.2.2⟩
  have hfwd : ∀ o, forward (rev o).val ↔ ¬ forward o.val := by
    intro o
    have hne := head_ne_last o.val o.2.1 (hlen o)
    simp only [forward, rev, List.head?_reverse, List.getLast?_reverse]
    omega
  have hrr : ∀ o, rev (rev o) = o := fun o => Subtype.ext (List.reverse_reverse _)
  let e2 : CycleOrders adj s ≃ {o : Orders adj s 0 // ¬ forward o.val} :=
    { toFun := fun o => ⟨rev o.val, fun h => (hfwd o.val).1 h o.2⟩
      invFun := fun o => ⟨rev o.val, (hfwd o.val).2 o.2⟩
      left_inv := fun o => Subtype.ext (hrr o.val)
      right_inv := fun o => Subtype.ext (hrr o.val) }
  have e1 := (Equiv.sumCompl (fun o : Orders adj s 0 => forward o.val)).symm
  rw [Nat.card_congr e1, Nat.card_sum, ← Nat.card_congr e2] at htot
  have hc : Nat.card {o : Orders adj s 0 // forward o.val} = Nat.card (CycleOrders adj s) := rfl
  omega

/-! ## Sizes -/

theorem tree_size_pos (t : Tree) : 1 ≤ t.size := by
  cases t with
  | leaf => simp [Tree.size]
  | node f t => simp [Tree.size]

theorem leafForest_size (k : ℕ) : (leafForest k).size = k + 1 := by
  induction k with
  | zero => simp [leafForest, Forest.size, Tree.size]
  | succ k ih => simp [leafForest, Forest.size, Tree.size, ih]

/-! ## The shape cache -/

theorem lookup_cache (M k : ℕ) : List.lookup k (shapeCache M) =
    if 1 ≤ k ∧ k ≤ M then some (nextShapes (shapeCache (k - 1)) (k - 1)) else none := by
  induction M with
  | zero =>
    simp only [shapeCache, List.lookup]
    rw [if_neg (by omega)]
  | succ M ih =>
    simp only [shapeCache, List.lookup]
    by_cases hk : k = M + 1
    · subst hk
      simp
    · have : (k == M + 1) = false := by simpa using hk
      rw [this]
      simp only [ih]
      by_cases h1 : 1 ≤ k ∧ k ≤ M
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]

def B (k : ℕ) : ShapeBucket := nextShapes (shapeCache (k - 1)) (k - 1)

theorem bucket_in (M k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ M) : shapeBucket (shapeCache M) k = B k := by
  simp [shapeBucket, lookup_cache, h1, h2, B]

theorem bucket_out (M k : ℕ) (h : ¬ (1 ≤ k ∧ k ≤ M)) : shapeBucket (shapeCache M) k = ([], []) := by
  simp only [shapeBucket, lookup_cache, if_neg h, Option.getD_none]

theorem mem_join {X : Type} (xs : ℕ → List Forest) (ys : ℕ → List Tree) (make : Forest → Tree → X)
    (m : ℕ) (x : X) : x ∈ joinShapes xs ys make m ↔
      ∃ i, i < m + 1 ∧ ∃ f ∈ xs i, ∃ t ∈ ys (m - i), make f t = x := by
  simp [joinShapes, List.mem_flatMap, List.mem_range]

theorem sound : ∀ k, 1 ≤ k → (∀ t ∈ (B k).1, t.size = k) ∧ (∀ f ∈ (B k).2, f.size = k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  have hxs : ∀ i, ∀ f ∈ (shapeBucket (shapeCache (k - 1)) i).2, 1 ≤ i ∧ i ≤ k - 1 ∧ f.size = i := by
    intro i f hf
    by_cases h : 1 ≤ i ∧ i ≤ k - 1
    · rw [bucket_in _ _ h.1 h.2] at hf
      exact ⟨h.1, h.2, (ih i (by omega) h.1).2 f hf⟩
    · rw [bucket_out _ _ h] at hf
      simp at hf
  have hys : ∀ i, ∀ t ∈ (shapeBucket (shapeCache (k - 1)) i).1, 1 ≤ i ∧ i ≤ k - 1 ∧ t.size = i := by
    intro i t ht
    by_cases h : 1 ≤ i ∧ i ≤ k - 1
    · rw [bucket_in _ _ h.1 h.2] at ht
      exact ⟨h.1, h.2, (ih i (by omega) h.1).1 t ht⟩
    · rw [bucket_out _ _ h] at ht
      simp at ht
  have htrees : ∀ t ∈ (B k).1, t.size = k := by
    intro t ht
    simp only [B, nextShapes, List.mem_append] at ht
    rcases ht with ht | ht
    · split_ifs at ht with h0
      · simp only [List.mem_singleton] at ht
        subst ht
        simp [Tree.size]
        omega
      · simp at ht
    · obtain ⟨i, hi, f, hf, t', ht', rfl⟩ := (mem_join _ _ _ _ _).1 ht
      obtain ⟨_, _, hfs⟩ := hxs i f hf
      obtain ⟨_, _, hts⟩ := hys _ t' ht'
      simp only [Tree.size]
      omega
  refine ⟨htrees, ?_⟩
  intro f hf
  simp only [B, nextShapes, List.mem_append, List.mem_map] at hf
  rcases hf with ⟨t, ht, rfl⟩ | hf
  · simp only [Forest.size]
    exact htrees t (by simpa [B, nextShapes] using ht)
  · obtain ⟨i, hi, f', hf', t', ht', rfl⟩ := (mem_join _ _ _ _ _).1 hf
    obtain ⟨_, _, hfs⟩ := hxs i f' hf'
    obtain ⟨_, _, hts⟩ := hys _ t' ht'
    simp only [Forest.size]
    omega

theorem complete : ∀ k, 1 ≤ k →
    (∀ t : Tree, t.size = k → t ∈ (B k).1) ∧ (∀ f : Forest, f.size = k → f ∈ (B k).2) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  have htrees : ∀ t : Tree, t.size = k → t ∈ (B k).1 := by
    intro t ht
    simp only [B, nextShapes, List.mem_append]
    cases t with
    | leaf =>
      left
      simp [Tree.size] at ht
      subst ht
      simp
    | node f t' =>
      right
      simp only [Tree.size] at ht
      have hf1 := (show 1 ≤ f.size from by
        cases f with
        | single u => simpa [Forest.size] using tree_size_pos u
        | snoc g u => simp only [Forest.size]; have := tree_size_pos u; omega)
      have ht1 := tree_size_pos t'
      rw [mem_join]
      refine ⟨f.size, by omega, f, ?_, t', ?_, rfl⟩
      · rw [bucket_in _ _ hf1 (by omega)]
        exact (ih f.size (by omega) hf1).2 f rfl
      · rw [bucket_in _ _ (by omega) (by omega)]
        exact (ih _ (by omega) (by omega)).1 t' (by omega)
  refine ⟨htrees, ?_⟩
  intro f hf
  simp only [B, nextShapes, List.mem_append, List.mem_map]
  cases f with
  | single t =>
    left
    exact ⟨t, by simpa [B, nextShapes] using htrees t (by simpa [Forest.size] using hf), rfl⟩
  | snoc g u =>
    right
    simp only [Forest.size] at hf
    have hg1 : 1 ≤ g.size := by
      cases g with
      | single v => simpa [Forest.size] using tree_size_pos v
      | snoc g' v => simp only [Forest.size]; have := tree_size_pos v; omega
    have hu1 := tree_size_pos u
    rw [mem_join]
    refine ⟨g.size, by omega, g, ?_, u, ?_, rfl⟩
    · rw [bucket_in _ _ hg1 (by omega)]
      exact (ih g.size (by omega) hg1).2 g rfl
    · rw [bucket_in _ _ (by omega) (by omega)]
      exact (ih _ (by omega) (by omega)).1 u (by omega)

/-! ## The maximum -/

theorem best_spec (value : Tree → ℕ) (seed : Tree) : ∀ l : List Tree,
    bestShape value seed l ∈ seed :: l ∧ ∀ t ∈ seed :: l, value t ≤ value (bestShape value seed l) := by
  intro l
  induction l with
  | nil => simp [bestShape]
  | cons t ts ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [bestShape]
    split_ifs with h
    · refine ⟨by simp, fun x hx => ?_⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact (h2 x (by simp)).trans h.le
      · exact le_rfl
      · exact (h2 x (by simp [hx])).trans h.le
    · refine ⟨?_, fun x hx => ?_⟩
      · simp only [List.mem_cons] at h1 ⊢
        tauto
      · simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · exact h2 x (by simp)
        · omega
        · exact h2 x (by simp [hx])

/-! ## Assembly -/

theorem card_otherVertices (t : Tree) : (otherVertices t).card = t.size := by
  unfold otherVertices
  rw [Finset.card_image_of_injective _ Nat.succ_injective, Finset.card_range]

theorem ham_eq (t : Tree) (h : 2 ≤ t.size) : Nat.card (HamiltonCycles t) = graphDP t := by
  unfold HamiltonCycles graphDP
  apply card_ham
  · intro x y
    simp only [adjacent]
    apply decide_eq_decide.2
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨Ne.symm h1, Or.symm h2⟩
  · rw [card_otherVertices]; exact h

end OMA.W308506

open OMA.S_mo_308506 OMA.W308506 in
theorem OMA.solution : type_of% @OMA.S_mo_308506.main := by
  intro n hn
  have hcand : fastCandidates (n - 1) = (B (n - 1)).1 := by
    unfold fastCandidates
    rw [bucket_in _ _ (by omega) le_rfl]
  obtain ⟨hmem, hmax⟩ := best_spec graphDP (wheel n) (fastCandidates (n - 1))
  have hsize : (extremizer n).size = n - 1 := by
    unfold extremizer
    simp only [List.mem_cons] at hmem
    rcases hmem with h | h
    · rw [h]
      simp only [wheel, Tree.size, leafForest_size]
      omega
    · have h' : bestShape graphDP (wheel n) (fastCandidates (n - 1)) ∈ (B (n - 1)).1 := by
        rw [← hcand]; exact h
      exact (sound (n - 1) (by omega)).1 _ h'
  refine ⟨by omega, ?_, ?_⟩
  · unfold extremalCount
    exact ham_eq _ (by omega)
  · intro t ht
    rw [ham_eq t (by omega)]
    unfold extremalCount extremizer
    apply hmax
    rw [List.mem_cons, hcand]
    right
    exact (complete (n - 1) (by omega)).1 t (by omega)
