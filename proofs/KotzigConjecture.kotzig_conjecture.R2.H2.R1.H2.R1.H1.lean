import OMAReductions.R_KotzigConjecture_kotzig_conjecture_R2_H2_R1_H2_R1

/-!
# A cyclic labeling for the remaining radius-three trees

@TheBeems's parent reduction (#285934, desk note 2192808) assigns successive
blocks of lengths to spiders, with the longest legs first. We allow arbitrary
branching. In the first layer, give priority to the image of the grandparent
map from the third layer. In the next two layers, order vertices by their
parents' labels, including ties, as in the sorted leaf extension of
@perturbedmuffin's Kotzig R2. We also use that reduction's
`cyclic_cover_of_positive` for the reversal step.

If the layer sizes are k,l,q then at most q grandparents need priority.
Hence every second-layer vertex with a child has label at most q+k+l=n.
This lets us add the last block of lengths without exceeding 2n.

The mathematical result also follows from C. Barrientos and S. Minion,
*New Advances in Kotzig's Conjecture* (2019), Corollary 2.7,
https://doi.org/10.33401/fujma.563563. Our construction uses the three
layers directly and requires no graceful labeling of the pruned tree.
For an earlier sorted extension from a graceful base, see R. Štefanec,
*σ-valuation of trees* (2009), Theorem 3.1.
-/

namespace KotzigThreeLayers

open SimpleGraph

variable {A B C V : Type}

/-- Increasing enumeration of a finite type by an integer key. -/
private lemma order_by [Fintype A] (w : A → ℕ) :
    ∃ e : Fin (Fintype.card A) ≃ A, Monotone (w ∘ e) := by
  let a := (Fintype.equivFin A).symm
  exact ⟨(Tuple.sort (w ∘ a)).trans a, Tuple.monotone_sort (w ∘ a)⟩

/-- Put the image of the grandparent map first, even when many leaves
share the same grandparent. -/
private lemma rank_grandparents [Fintype A] [Fintype C] (grand : C → A) :
    ∃ e : A ≃ Fin (Fintype.card A), ∀ z, (e (grand z)).val < Fintype.card C := by
  classical
  let w (a : A) : ℕ := if a ∈ Set.range grand then 0 else 1
  obtain ⟨e, he⟩ := order_by w
  refine ⟨e.symm, fun z => ?_⟩
  let i := e.symm (grand z)
  have hz : w (e i) = 0 := by
    have hm : grand z ∈ Set.range grand := ⟨z, rfl⟩
    simp only [i, e.apply_symm_apply, w, if_pos hm]
  let lower (j : Fin (i.val + 1)) : Fin (Fintype.card A) :=
    ⟨j.val, by have hj := j.isLt; have hi := i.isLt; omega⟩
  have below (j : Fin (i.val + 1)) : e (lower j) ∈ Set.range grand := by
    have hj : lower j ≤ i := Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ j.isLt)
    have h : w (e (lower j)) ≤ w (e i) := he hj
    rw [hz] at h
    by_contra hno
    simp only [w, if_neg hno] at h
    omega
  let pick : Fin (i.val + 1) → Set.range grand := fun j => ⟨e (lower j), below j⟩
  have hpick : Function.Injective pick := by
    intro j k h
    have h' : lower j = lower k := e.injective (congrArg Subtype.val h)
    have hv := congrArg Fin.val h'
    exact Fin.ext hv
  have hcount := (Fintype.card_le_of_injective pick hpick).trans (Fintype.card_range_le grand)
  rw [Fintype.card_fin] at hcount
  exact hcount

/-- Assign a consecutive block of lengths in order of increasing parent label. -/
private lemma next_layer [Fintype B] (k : ℕ) (parent : B → ℕ) :
    ∃ b : B → ℕ, Function.Injective b ∧
      (∀ y, parent y + k < b y ∧ b y ≤ parent y + k + Fintype.card B) ∧
      ∀ d : ℕ, k < d → d ≤ k + Fintype.card B → ∃ y, parent y + d = b y := by
  obtain ⟨e, he⟩ := order_by parent
  let b (y : B) := parent y + k + ((e.symm y).val + 1)
  have val (i) : b (e i) = parent (e i) + k + (i.val + 1) := by
    simp only [b, e.symm_apply_apply]
  have strict : StrictMono (b ∘ e) := by
    intro i j hij
    have h₁ : parent (e i) ≤ parent (e j) := he hij.le
    have h₂ : i.val < j.val := hij
    simp only [Function.comp_apply, val]
    omega
  refine ⟨b, ?_, ?_, ?_⟩
  · intro x y h
    apply e.symm.injective
    apply strict.injective
    change b (e (e.symm x)) = b (e (e.symm y))
    rw [e.apply_symm_apply, e.apply_symm_apply]
    exact h
  · intro y
    have ht := (e.symm y).isLt
    dsimp only [b]
    omega
  · intro d hd hl
    let i : Fin (Fintype.card B) := ⟨d - k - 1, by omega⟩
    refine ⟨e i, ?_⟩
    have hv : i.val = d - k - 1 := rfl
    rw [val]
    omega

private lemma separated {a : A → ℕ} {b : B → ℕ} (ha : Function.Injective a)
    (hb : Function.Injective b) (h : ∀ x y, a x < b y) :
    Function.Injective (Sum.elim a b) := by
  rintro (x | x) (y | y) he
  · exact congrArg Sum.inl (ha he)
  · exact ((h x y).ne he).elim
  · exact ((h y x).ne he.symm).elim
  · exact congrArg Sum.inr (hb he)

/-- Positive lengths on an abstract depth-three tree, expressed by its
vertex partition and the two parent maps. -/
private lemma assign_labels [Fintype A] [Fintype B] [Fintype C]
    (T : SimpleGraph V) (n : ℕ) (s : Unit ⊕ A ⊕ B ⊕ C ≃ V)
    (p : B → A) (r : C → B)
    (h₁ : ∀ x : A, T.Adj (s (.inl ())) (s (.inr (.inl x))))
    (h₂ : ∀ y : B, T.Adj (s (.inr (.inl (p y)))) (s (.inr (.inr (.inl y)))))
    (h₃ : ∀ z : C,
      T.Adj (s (.inr (.inr (.inl (r z))))) (s (.inr (.inr (.inr z)))))
    (hsize : Fintype.card A + Fintype.card B + Fintype.card C = n)
    (hlast : Fintype.card A + Fintype.card B < n) :
    ∃ g : V ↪ Fin (2 * n + 1), ∀ d : ℕ, 0 < d → d ≤ n →
      ∃ u v, T.Adj u v ∧ (g u).val + d = (g v).val := by
  let k := Fintype.card A
  let l := Fintype.card B
  let q := Fintype.card C
  change k + l + q = n at hsize
  change k + l < n at hlast
  obtain ⟨e, he⟩ := rank_grandparents (p ∘ r)
  let a (x : A) := (e x).val + 1
  have ia : Function.Injective a := fun _ _ h => e.injective (Fin.ext (Nat.add_right_cancel h))
  have ba (x : A) : 0 < a x ∧ a x ≤ k := ⟨Nat.succ_pos _, (e x).isLt⟩
  have priority (z : C) : a (p (r z)) ≤ q := he z
  obtain ⟨b, ib, hb, covB⟩ := next_layer k (a ∘ p)
  have bb (y : B) : k < b y ∧ b y ≤ 2 * k + l := by
    have h : a (p y) + k < b y ∧ b y ≤ a (p y) + k + l := hb y
    have h' := ba (p y)
    omega
  have low (z : C) : b (r z) ≤ n := by
    have h : b (r z) ≤ a (p (r z)) + k + l := (hb (r z)).2
    have h' := priority z
    omega
  obtain ⟨c, ic, hc, covC⟩ := next_layer (k + l) (b ∘ r)
  have bc (z : C) : 2 * k + l < c z ∧ c z ≤ 2 * n := by
    have h : b (r z) + (k + l) < c z ∧ c z ≤ b (r z) + (k + l) + q := hc z
    have h' := low z
    have h'' := bb (r z)
    omega
  have lastTwo (v : B ⊕ C) : k < Sum.elim b c v ∧ Sum.elim b c v ≤ 2 * n := by
    cases v with
    | inl y => change k < b y ∧ b y ≤ 2 * n; have := bb y; omega
    | inr z => change k < c z ∧ c z ≤ 2 * n; have := bc z; omega
  have blocks (v : A ⊕ B ⊕ C) :
      0 < Sum.elim a (Sum.elim b c) v ∧ Sum.elim a (Sum.elim b c) v ≤ 2 * n := by
    cases v with
    | inl x => change 0 < a x ∧ a x ≤ 2 * n; have := ba x; omega
    | inr y =>
      change 0 < Sum.elim b c y ∧ Sum.elim b c y ≤ 2 * n
      have := lastTwo y
      omega
  let raw := Sum.elim (fun _ : Unit => 0) (Sum.elim a (Sum.elim b c))
  have inj : Function.Injective raw :=
    separated (fun _ _ _ => Subsingleton.elim _ _)
      (separated ia (separated ib ic (fun y z => (bb y).2.trans_lt (bc z).1))
        (fun x y => (ba x).2.trans_lt (lastTwo y).1))
      (fun _ y => (blocks y).1)
  have bound (v) : raw v < 2 * n + 1 := by
    cases v with
    | inl _ => exact Nat.succ_pos _
    | inr y => exact Nat.lt_succ_of_le (blocks y).2
  let g : V ↪ Fin (2 * n + 1) :=
    ⟨fun v => ⟨raw (s.symm v), bound _⟩,
      fun _ _ h => s.symm.injective (inj (congrArg Fin.val h))⟩
  have val (v) : (g (s v)).val = raw v := by
    change raw (s.symm (s v)) = _
    rw [s.symm_apply_apply]
  refine ⟨g, fun d hd hdn => ?_⟩
  by_cases hsmall : d ≤ k
  · let x := e.symm ⟨d - 1, by change d - 1 < k; omega⟩
    refine ⟨_, _, h₁ x, ?_⟩
    rw [val, val]
    change 0 + d = a x
    have h : (e x).val = d - 1 := congrArg Fin.val (e.apply_symm_apply _)
    dsimp only [a]
    omega
  by_cases hmid : d ≤ k + l
  · obtain ⟨y, hy⟩ := covB d (by omega) hmid
    refine ⟨_, _, h₂ y, ?_⟩
    rw [val, val]
    exact hy
  · obtain ⟨z, hz⟩ := covC d (by omega) (by change d ≤ k + l + q; omega)
    refine ⟨_, _, h₃ z, ?_⟩
    rw [val, val]
    exact hz

private lemma parent {T : SimpleGraph V} (ht : T.Connected) {c x : V}
    {d : ℕ} (hx : T.dist c x = d + 1) :
    ∃ y, T.dist c y = d ∧ T.Adj y x := by
  obtain ⟨w, hw⟩ := ht.exists_walk_length_eq_dist x c
  rw [dist_comm, hx] at hw
  cases w with
  | nil => simp at hw
  | @cons _ y _ hxy u =>
    refine ⟨y, ?_, hxy.symm⟩
    have h₁ : T.dist c y ≤ u.length := by rw [dist_comm]; exact dist_le u
    have h₂ : T.dist c x ≤ T.dist c y + T.dist y x := ht.dist_triangle
    have h₃ : T.dist y x = 1 := dist_eq_one_iff_adj.mpr hxy.symm
    rw [Walk.length_cons] at hw
    omega

/-- Partition by distance from the given centre. The no-radius-two hypothesis
ensures that the last block of lengths is nonempty. -/
private lemma layers [Fintype V] (T : SimpleGraph V) (ht : T.IsTree)
    (c : V) (hr : ∀ v, T.dist c v ≤ 3) (h2 : ¬∀ v, T.dist c v ≤ 2)
    (n : ℕ) (hn : T.edgeSet.ncard = n) :
    ∃ g : V ↪ Fin (2 * n + 1), ∀ d : ℕ, 0 < d → d ≤ n →
      ∃ u v, T.Adj u v ∧ (g u).val + d = (g v).val := by
  classical
  let L (i : ℕ) := {v : V // T.dist c v = i}
  let decode : Unit ⊕ L 1 ⊕ L 2 ⊕ L 3 → V
    | .inl _ => c
    | .inr (.inl v) => v.val
    | .inr (.inr (.inl v)) => v.val
    | .inr (.inr (.inr v)) => v.val
  let encode (x : V) : Unit ⊕ L 1 ⊕ L 2 ⊕ L 3 :=
    if h : T.dist c x = 1 then .inr (.inl ⟨x,h⟩)
    else if h : T.dist c x = 2 then .inr (.inr (.inl ⟨x,h⟩))
    else if h : T.dist c x = 3 then .inr (.inr (.inr ⟨x,h⟩))
    else .inl ()
  have left : Function.LeftInverse encode decode := by
    rintro (⟨⟩ | x | y | z)
    · simp [decode, encode]
    · have hx : T.dist c x.val = 1 := x.property
      simp only [decode, encode, dif_pos hx]
      rfl
    · have hy : T.dist c y.val = 2 := y.property
      have hno : T.dist c y.val ≠ 1 := by omega
      simp only [decode, encode, dif_neg hno, dif_pos hy]
      rfl
    · have hz : T.dist c z.val = 3 := z.property
      have hno₁ : T.dist c z.val ≠ 1 := by omega
      have hno₂ : T.dist c z.val ≠ 2 := by omega
      simp only [decode, encode, dif_neg hno₁, dif_neg hno₂, dif_pos hz]
      rfl
  have right : Function.RightInverse encode decode := by
    intro v
    have := hr v
    unfold encode
    split
    · rfl
    split
    · rfl
    split
    · rfl
    change c = v
    exact ht.connected.dist_eq_zero_iff.mp (by omega)
  let s : Unit ⊕ L 1 ⊕ L 2 ⊕ L 3 ≃ V := ⟨decode, encode, left, right⟩
  have parent2 (y : L 2) : ∃ x : L 1, T.Adj x.val y.val := by
    obtain ⟨x, hx, hxy⟩ := parent (c := c) (x := y.val) (d := 1) ht.connected y.property
    exact ⟨⟨x,hx⟩, hxy⟩
  have parent3 (z : L 3) : ∃ y : L 2, T.Adj y.val z.val := by
    obtain ⟨y, hy, hyz⟩ := parent (c := c) (x := z.val) (d := 2) ht.connected z.property
    exact ⟨⟨y,hy⟩, hyz⟩
  choose p hp using parent2
  choose r hr' using parent3
  have hv := ht.card_edgeFinset
  rw [← Set.ncard_coe_finset, coe_edgeFinset, hn] at hv
  have hc := Fintype.card_congr s
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit] at hc
  have hq : 0 < Fintype.card (L 3) := by
    obtain ⟨z, hz⟩ := not_forall.mp h2
    have := hr z
    exact Fintype.card_pos_iff.mpr ⟨⟨z, by omega⟩⟩
  exact assign_labels T n s p r (fun x => dist_eq_one_iff_adj.mp x.property) hp hr'
    (by omega) (by omega)

end KotzigThreeLayers

theorem OMA.solution : OMA.R_KotzigConjecture_kotzig_conjecture_R2_H2_R1_H2_R1.H1 := by
  classical
  intro V _ T ht n hn _ h2 _ hr
  let : Fintype V := Fintype.ofFinite V
  obtain ⟨c, hc⟩ := hr
  obtain ⟨g, hg⟩ := KotzigThreeLayers.layers T ht c hc (fun h => h2 ⟨c,h⟩) n hn
  exact ⟨g, OMA.R_KotzigConjecture_kotzig_conjecture_R2.cyclic_cover_of_positive T n g hg⟩
