import OMAReductions.R_Erdos1182_erdos_1182_variants_brandt_expects_R2

/-
Embedding in the complement when the independence number is large

For d = n - α > 0 choose a critical set outside a largest independent set.
Its size is at most 4d - 2 by the union/intersection inequality for maximum
independent sets. The allowed bipartite relation has a dense core.

Maximize an assignment of independent vertices into this core, placing
their whole neighbourhood in the host independent set. If the assignment
gets stuck before d vertices, the edge budget gives many degree-two
vertices with both neighbours in the assigned neighbourhood. Discard the
assignment and average over a single permutation of the host independent
set. Even if every chosen vertex has the same two neighbours, at least d
of the proposed pairs can be realized together.

This proves the large-independent-set step H2 in the R2 reduction.
-/

open Finset SimpleGraph
open scoped Classical

namespace BrandtLarge

/-- A lower bound on the vertex cover number has an induced witness on at most
twice as many vertices. The union and intersection argument is Hajnal's. -/
theorem critical {V : Type} [Fintype V] [DecidableEq V] (C : SimpleGraph V) (J : Finset V) (q : ℕ)
    (hJ : ∀ A : Finset V, A ⊆ J → (∀ x ∈ A, ∀ y ∈ A, ¬ C.Adj x y) → A.card + q ≤ J.card) :
    ∃ W : Finset V, W ⊆ J ∧ W.card ≤ 2*q ∧
      ∀ A : Finset V, A ⊆ W → (∀ x ∈ A, ∀ y ∈ A, ¬ C.Adj x y) → A.card + q ≤ W.card := by
  by_cases hzero : q = 0
  · subst q
    exact ⟨∅, empty_subset _, by simp, fun _ h _ => by simpa using card_le_card h⟩
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_contra hno
    have hlarge : 2*q < J.card :=
      Nat.lt_of_not_ge fun h => hno ⟨J, Subset.rfl, h, hJ⟩
    -- If deleting v preserves the hypothesis, apply induction. Otherwise an
    -- independent set attaining the bound already exists without v.
    have avoid (v : V) (hv : v ∈ J) :
        ∃ A : Finset V, A ⊆ J ∧ v ∉ A ∧ (∀ x ∈ A, ∀ y ∈ A, ¬ C.Adj x y) ∧
          A.card + q = J.card := by
      by_contra hn
      have hdel : ∀ A : Finset V, A ⊆ J.erase v →
          (∀ x ∈ A, ∀ y ∈ A, ¬ C.Adj x y) → A.card + q ≤ (J.erase v).card := by
        intro A hA hfree
        obtain ⟨ha, hvA⟩ := Finset.subset_erase.mp hA
        have := hJ A ha hfree
        have he := card_erase_add_one hv
        by_contra hbad
        exact hn ⟨A, ha, hvA, hfree, by omega⟩
      obtain ⟨W, hW, hw, ok⟩ := ih (J.erase v) (erase_ssubset hv) hdel
      exact hno ⟨W, hW.trans (erase_subset _ _), hw, ok⟩
    -- U is a union and T is the corresponding intersection. The sets used
    -- so far omit every vertex of S at least once.
    have collect : ∀ S : Finset V, S ⊆ J →
        ∃ U T : Finset V, U ⊆ J ∧ T ⊆ U ∧ (∀ x ∈ T, x ∉ S) ∧
          (∀ x ∈ T, ∀ y ∈ U, ¬ C.Adj x y) ∧
          2 * J.card ≤ U.card + T.card + 2*q := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < J.card by omega)
        obtain ⟨A, ha, _, hi, hc⟩ := avoid v hv
        exact ⟨A, A, ha, Subset.rfl, by simp, hi, by omega⟩
      | @insert v S _ ind =>
        intro hS
        obtain ⟨hv, hs⟩ := Finset.insert_subset_iff.mp hS
        obtain ⟨A, ha, hvA, hi, hc⟩ := avoid v hv
        obtain ⟨U, T, hu, ht, hts, htu, hsizes⟩ := ind hs
        have hsub : T ∪ (U ∩ A) ⊆ J :=
          union_subset (ht.trans hu) ((inter_subset_left).trans hu)
        have hind : ∀ x ∈ T ∪ (U ∩ A), ∀ y ∈ T ∪ (U ∩ A), ¬ C.Adj x y := by
          intro x hx y hy
          rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
          · exact htu x hx y (ht hy)
          · exact htu x hx y (mem_inter.mp hy).1
          · exact fun h => htu y hy x (mem_inter.mp hx).1 h.symm
          · exact hi x (mem_inter.mp hx).2 y (mem_inter.mp hy).2
        have hbound := hJ _ hsub hind
        refine ⟨U ∪ A, T ∩ (U ∩ A), union_subset hu ha, ?_, ?_, ?_, ?_⟩
        · intro x hx
          exact mem_union.mpr (.inl (ht (mem_inter.mp hx).1))
        · intro x hx hmem
          obtain ⟨hxt, hxua⟩ := mem_inter.mp hx
          rcases mem_insert.mp hmem with rfl | hxs
          · exact hvA (mem_inter.mp hxua).2
          · exact hts x hxt hxs
        · intro x hx y hy
          obtain ⟨hxt, hxua⟩ := mem_inter.mp hx
          rcases mem_union.mp hy with hy | hy
          · exact htu x hxt y hy
          · exact hi x (mem_inter.mp hxua).2 y hy
        · have h₁ := card_union_add_card_inter U A
          have h₂ := card_union_add_card_inter T (U ∩ A)
          omega
    obtain ⟨U, T, hu, ht, hmiss, _, hsizes⟩ := collect J Subset.rfl
    have hempty : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun x hx => hmiss x hx (hu (ht hx)))
    rw [hempty, card_empty] at hsizes
    have := card_le_card hu
    omega

end BrandtLarge

namespace BrandtLarge

/-- Every vertex of `I` has at least `2*d-1` non-neighbors in `W`.
Indeed its neighbors in `W` form an independent set. -/
theorem many_allowed {V : Type} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (I W : Finset V) (d : ℕ)
    (hc : ∀ x y z, C.Adj x y → C.Adj x z → ¬ C.Adj y z)
    (ht : ∀ A : Finset V, A ⊆ W → (∀ x ∈ A, ∀ y ∈ A, ¬ C.Adj x y) →
      A.card + (2*d-1) ≤ W.card) :
    I.card * (2*d-1) ≤ ∑ i ∈ I, (W.filter fun x => ¬ C.Adj x i).card := by
  calc
    _ = ∑ _i ∈ I, (2*d-1) := (sum_const_nat (fun _ _ => rfl)).symm
    _ ≤ _ := by
      refine sum_le_sum ?_
      intro i _
      have hn := ht (W.filter fun x => C.Adj x i) (filter_subset _ _) (by
        intro x hx y hy
        exact hc i x y (mem_filter.mp hx).2.symm (mem_filter.mp hy).2.symm)
      have hs := card_filter_add_card_filter_not (s := W) (fun x => C.Adj x i)
      omega

private lemma weightTerm (a k : ℕ) :
    4*(a-1)*k ≤ a*a + 4*(k*(k-1)) := by
  have double_le : ∀ m n : ℕ, 2*m*n ≤ m*m + n*n := by
    intro m n
    rcases le_total m n with h | h
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
  cases a with
  | zero => simp
  | succ a =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.succ_sub_one, Nat.succ_sub_one]
      nlinarith only [double_le (a+1) (2*(k+1))]

private lemma weightFinish (a d s : ℕ) (hd : 0 < d) (ha : 49*d ≤ a)
    (h : 4*(a-1)*(a*(2*d-1)) ≤ 2*(2*d-1)*(a*a) + 4*s) :
    (d-1)*a*(a-1) < s := by
  generalize he : a-1 = b at h ⊢
  generalize hg : d-1 = e
  have h₁ : a = b+1 := by omega
  have h₂ : 2*d-1 = 2*e+1 := by omega
  rw [h₁, h₂] at h
  rw [h₁]
  have h₃ := Nat.mul_lt_mul_of_pos_left (show 2*(e+1) < b+1 by omega)
    (show 0 < b+1 by omega)
  nlinarith only [h, h₃]

/-- A quadratic lower bound for the number of ordered pairs of distinct
non-neighbors, summed over the vertices of the critical set. -/
theorem weight {V : Type} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (I W : Finset V) (d : ℕ) (hd : 0 < d)
    (ha : 49*d ≤ I.card) (hw : W.card ≤ 2*(2*d-1))
    (hc : ∀ x y z, C.Adj x y → C.Adj x z → ¬ C.Adj y z)
    (ht : ∀ A : Finset V, A ⊆ W → (∀ x ∈ A, ∀ y ∈ A, ¬ C.Adj x y) →
      A.card + (2*d-1) ≤ W.card) :
    let k := fun x => (I.filter fun i => ¬ C.Adj x i).card
    (d-1)*I.card*(I.card-1) < ∑ x ∈ W, k x * (k x - 1) := by
  intro k
  have hsum : I.card * (2*d-1) ≤ ∑ x ∈ W, k x := by
    have h := many_allowed C I W d hc ht
    simp only [k, card_filter] at h ⊢
    rw [sum_comm]
    exact h
  apply weightFinish I.card d _ hd ha
  calc
    _ ≤ 4*(I.card-1)*(∑ x ∈ W, k x) := Nat.mul_le_mul_left _ hsum
    _ ≤ ∑ x ∈ W, (I.card*I.card + 4*(k x*(k x-1))) := by
      rw [mul_sum]
      exact sum_le_sum (fun x _ => weightTerm I.card (k x))
    _ = W.card*(I.card*I.card) + 4*(∑ x ∈ W, k x*(k x-1)) := by
      rw [sum_add_distrib, mul_sum W _ 4]
      congr 1
      exact sum_const_nat (fun _ _ => rfl)
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ hw) _

end BrandtLarge

namespace BrandtLarge

/-- Delete deficient rows and columns while preserving a strict incidence surplus. -/
theorem allowed_core {V : Type} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (I W : Finset V) (d : ℕ) (hd : 0 < d)
    (ha : 49 * d ≤ I.card) (hw : W.card ≤ 2 * (2 * d - 1))
    (hs : I.card * (2 * d - 1) ≤ ∑ i ∈ I, (W.filter fun x => ¬ C.Adj x i).card) :
    ∃ A B : Finset V, A ⊆ I ∧ B ⊆ W ∧ d ≤ B.card ∧
      (∀ i ∈ A, d ≤ (B.filter fun x => ¬ C.Adj x i).card) ∧
      (∀ x ∈ B, 4 * d ≤ (A.filter fun i => ¬ C.Adj x i).card) := by
  let E (A B : Finset V) := ∑ i ∈ A, (B.filter fun x => ¬ C.Adj x i).card
  let D (A B : Finset V) := (d - 1) * A.card + (4 * d - 1) * B.card
  have col_sum (A B : Finset V) :
      E A B = ∑ x ∈ B, (A.filter fun i => ¬ C.Adj x i).card := by
    simp only [E, card_eq_sum_ones, sum_filter]
    exact sum_comm
  have initial : D I W < E I W := by
    have hprod : (4 * d - 1) * W.card < d * I.card := by
      calc
        _ ≤ (4 * d) * (4 * d) := Nat.mul_le_mul (Nat.sub_le _ _) (by omega)
        _ = d * (4 * (4 * d)) := by rw [Nat.mul_comm 4 d, Nat.mul_assoc]
        _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) hd
    calc
      _ < (d - 1) * I.card + d * I.card := Nat.add_lt_add_left hprod _
      _ = I.card * (2 * d - 1) := by
        rw [← Nat.add_mul, Nat.mul_comm]
        congr 1
        omega
      _ ≤ _ := hs
  let P (n : ℕ) := ∃ A B : Finset V, A ⊆ I ∧ B ⊆ W ∧
    A.card + B.card = n ∧ D A B < E A B
  have hex : ∃ n, P n := ⟨_, I, W, Subset.rfl, Subset.rfl, rfl, initial⟩
  obtain ⟨A, B, hA, hB, hsize, hsur⟩ := Nat.find_spec hex
  have minimal (A' B' : Finset V) (ha' : A' ⊆ I) (hb' : B' ⊆ W)
      (hlt : A'.card + B'.card < A.card + B.card) : E A' B' ≤ D A' B' := by
    apply le_of_not_gt
    intro h
    exact Nat.find_min hex (hlt.trans_eq hsize) ⟨A', B', ha', hb', rfl, h⟩
  have rows (i : V) (hi : i ∈ A) : d ≤ (B.filter fun x => ¬ C.Adj x i).card := by
    have hm := minimal (A.erase i) B ((erase_subset i A).trans hA) hB
      (Nat.add_lt_add_right (card_erase_lt_of_mem hi) _)
    have he : E (A.erase i) B + (B.filter fun x => ¬ C.Adj x i).card = E A B :=
      sum_erase_add A (fun j => (B.filter fun x => ¬ C.Adj x j).card) hi
    have hc : D A B = D (A.erase i) B + (d - 1) := by
      unfold D
      rw [← card_erase_add_one hi, Nat.mul_add, Nat.mul_one]
      omega
    omega
  have cols (x : V) (hx : x ∈ B) : 4 * d ≤ (A.filter fun i => ¬ C.Adj x i).card := by
    have hm := minimal A (B.erase x) hA ((erase_subset x B).trans hB)
      (Nat.add_lt_add_left (card_erase_lt_of_mem hx) _)
    have he : E A (B.erase x) + (A.filter fun i => ¬ C.Adj x i).card = E A B := by
      rw [col_sum, col_sum]
      exact sum_erase_add B (fun y => (A.filter fun i => ¬ C.Adj y i).card) hx
    have hc : D A B = D A (B.erase x) + (4 * d - 1) := by
      unfold D
      rw [← card_erase_add_one hx, Nat.mul_add, Nat.mul_one, Nat.add_assoc]
    omega
  have hne : A.Nonempty := by
    by_contra hem
    have hz : E A B = 0 := by simp [E, not_nonempty_iff_eq_empty.mp hem]
    exact Nat.not_lt_zero _ (hsur.trans_eq hz)
  obtain ⟨i, hi⟩ := hne
  exact ⟨A, B, hA, hB, (rows i hi).trans (card_filter_le _ _), rows, cols⟩

end BrandtLarge

namespace BrandtLarge

/-- If a packing cannot be extended at a vertex of degree at most four,
there are many degree-two vertices whose two neighbors already lie in H. -/
theorem many_pairs {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (X H : Finset V) (hn : 50*d ≤ Fintype.card V)
    (he : ∑ v, G.degree v ≤ 4 * Fintype.card V + 2) (hx : X.card < d)
    (hh : H.card ≤ 4*X.card)
    (hnex : ∀ v ∈ (X ∪ H)ᶜ, G.degree v ≤ 4 → 2 ≤ (G.neighborFinset v ∩ H).card) :
    ∃ P : Finset V, 4*d ≤ P.card ∧ Disjoint P H ∧
      ∀ v ∈ P, G.degree v = 2 ∧ G.neighborFinset v ⊆ H := by
  let L := (X ∪ H)ᶜ
  let P := L.filter fun v => G.degree v = 2
  have hdisj : Disjoint L H := Finset.disjoint_left.mpr fun _ hv h =>
    (mem_compl.mp hv) (mem_union.mpr (.inr h))
  have hcap (v : V) : (G.neighborFinset v ∩ H).card ≤ G.degree v :=
    card_le_card inter_subset_left
  have hlocal (v : V) (hv : v ∈ L) :
      5 ≤ G.degree v + (G.neighborFinset v ∩ H).card + (if G.degree v = 2 then 1 else 0) := by
    by_cases hsmall : G.degree v ≤ 4
    · have h := hnex v hv hsmall
      have := hcap v
      split <;> omega
    · split <;> omega
  -- Each incidence counted from L into H is also charged to a degree in H.
  have hcross : ∑ v ∈ L, (G.neighborFinset v ∩ H).card ≤ ∑ u ∈ H, G.degree u := by
    calc
      _ = ∑ v ∈ L, ∑ u ∈ H, if G.Adj v u then 1 else (0 : ℕ) := by
        refine sum_congr rfl fun v _ => ?_
        rw [sum_boole, Nat.cast_id]
        congr 1
        ext u
        simp [and_comm]
      _ = ∑ u ∈ H, ∑ v ∈ L, if G.Adj v u then 1 else (0 : ℕ) := sum_comm
      _ ≤ _ := by
        refine sum_le_sum fun u _ => ?_
        rw [sum_boole, Nat.cast_id, ← G.card_neighborFinset_eq_degree]
        exact card_le_card fun v hv => (G.mem_neighborFinset u v).mpr (mem_filter.mp hv).2.symm
  have htotal : (∑ v ∈ L, G.degree v) + (∑ u ∈ H, G.degree u) ≤
      4 * Fintype.card V + 2 := by
    rw [← sum_union hdisj]
    exact (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans he
  have hsum := sum_le_sum hlocal
  simp only [sum_const, smul_eq_mul, sum_add_distrib, sum_boole, Nat.cast_id] at hsum
  have hcard : L.card + (X ∪ H).card = Fintype.card V := card_compl_add_card _
  have hsize := card_union_le X H
  refine ⟨P, ?_, hdisj.mono_left (filter_subset _ _), ?_⟩
  · unfold P
    omega
  · intro v hv
    obtain ⟨hL, hdeg⟩ := mem_filter.mp hv
    have hne := hnex v hL (by omega)
    have hEq : G.neighborFinset v ∩ H = G.neighborFinset v :=
      eq_of_subset_of_card_le inter_subset_left (by rw [G.card_neighborFinset_eq_degree, hdeg]; exact hne)
    exact ⟨hdeg, fun _ h => (mem_inter.mp (hEq.symm ▸ h)).2⟩

end BrandtLarge

namespace BrandtLarge

/-- Count permutations and ordered pairs of distinct elements in either order. -/
private theorem perm_pair_sum {I : Type} [Fintype I] [DecidableEq I]
    (x y : I) (hxy : x ≠ y) (T : Finset I) :
    (∑ σ : Equiv.Perm I, if σ x ∈ T ∧ σ y ∈ T then (1 : ℕ) else 0) *
        (Fintype.card I * (Fintype.card I - 1)) =
      Fintype.card (Equiv.Perm I) * (T.card * (T.card - 1)) := by
  let P := (univ : Finset I).offDiag
  let f (σ : Equiv.Perm I) (p : I × I) : ℕ :=
    if σ p.1 ∈ T ∧ σ p.2 ∈ T then 1 else 0
  have hP : P.card = Fintype.card I * (Fintype.card I - 1) := by
    rw [Nat.mul_sub_one]
    exact (offDiag_card (univ : Finset I)).trans (by rw [card_univ])
  -- Right multiplication transports the fixed ordered pair to any other column.
  have col (p : I × I) (hp : p ∈ P) :
      (∑ σ, f σ (x, y)) = ∑ σ, f σ p := by
    let τ : Equiv.Perm I := Equiv.swap p.1 x
    have hτ : τ p.1 = x := Equiv.swap_apply_left _ _
    have hne : x ≠ τ p.2 := fun e =>
      (mem_offDiag.mp hp).2.2 (τ.injective (hτ.trans e))
    let ρ : Equiv.Perm I := Equiv.swap (τ p.2) y * τ
    have h₁ : ρ p.1 = x := by
      change Equiv.swap (τ p.2) y (τ p.1) = x
      rw [hτ, Equiv.swap_apply_of_ne_of_ne hne hxy]
    have h₂ : ρ p.2 = y := Equiv.swap_apply_left _ _
    refine Fintype.sum_equiv (Equiv.mulRight ρ) _ _ ?_
    intro σ
    change f σ (x, y) = f (σ * ρ) p
    simp only [f, Equiv.Perm.mul_apply, h₁, h₂]
  -- For each permutation the qualifying pairs form the off-diagonal of its preimage.
  have row (σ : Equiv.Perm I) :
      (∑ p ∈ P, f σ p) = T.card * (T.card - 1) := by
    have hmap : (P.filter fun p => σ p.1 ∈ T ∧ σ p.2 ∈ T) =
        (T.map σ.symm.toEmbedding).offDiag := by
      ext p
      simp only [P, mem_filter, mem_offDiag, mem_univ, true_and,
        mem_map_equiv, Equiv.symm_symm]
      exact ⟨fun h => ⟨h.2.1, h.2.2, h.1⟩, fun h => ⟨h.2.2, h.1, h.2.1⟩⟩
    unfold f
    rw [sum_boole, Nat.cast_id, hmap, offDiag_card, card_map, Nat.mul_sub_one]
  change (∑ σ, f σ (x, y)) * _ = _
  calc
    _ = ∑ _p ∈ P, ∑ σ, f σ (x, y) := by
      rw [sum_const, nsmul_eq_mul, Nat.cast_id, hP, Nat.mul_comm]
    _ = ∑ p ∈ P, ∑ σ, f σ p := sum_congr rfl col
    _ = ∑ σ, ∑ p ∈ P, f σ p := sum_comm
    _ = _ := by simp only [row, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]

/-- A permutation attaining the lower bound from the average number of successful pairs. -/
theorem good_perm {I W : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    (a b : W → I) (hn : ∀ w, a w ≠ b w) (S : W → Finset I) (d : ℕ) (hp : 0 < d)
    (h : (d - 1) * Fintype.card I * (Fintype.card I - 1) <
      ∑ w, (S w).card * ((S w).card - 1)) :
    ∃ σ : Equiv.Perm I,
      d ≤ (univ.filter fun w => σ (a w) ∈ S w ∧ σ (b w) ∈ S w).card := by
  by_contra no
  let count (σ : Equiv.Perm I) :=
    (univ.filter fun w => σ (a w) ∈ S w ∧ σ (b w) ∈ S w).card
  let B := Fintype.card I * (Fintype.card I - 1)
  have small (σ : Equiv.Perm I) : count σ ≤ d - 1 := by
    apply (Nat.le_sub_iff_add_le hp).2
    exact Nat.succ_le_of_lt (lt_of_not_ge (fun hσ => no ⟨σ, hσ⟩))
  have upper : (∑ σ, count σ) ≤ Fintype.card (Equiv.Perm I) * (d - 1) := by
    calc
      _ ≤ ∑ _σ : Equiv.Perm I, (d - 1) := sum_le_sum fun σ _ => small σ
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]
  have total : (∑ σ, count σ) * B =
      Fintype.card (Equiv.Perm I) * ∑ w, (S w).card * ((S w).card - 1) := by
    have count_eq (σ : Equiv.Perm I) :
        count σ = ∑ w, if σ (a w) ∈ S w ∧ σ (b w) ∈ S w then (1 : ℕ) else 0 := by
      unfold count
      rw [card_eq_sum_ones, sum_filter]
    simp only [count_eq]
    rw [sum_comm, sum_mul, mul_sum]
    exact sum_congr rfl fun w _ => perm_pair_sum (a w) (b w) (hn w) (S w)
  have bad := Nat.mul_le_mul_right B upper
  rw [total, Nat.mul_assoc] at bad
  rw [Nat.mul_assoc] at h
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left h
    (Fintype.card_pos (α := Equiv.Perm I)))) bad

end BrandtLarge

namespace BrandtLarge

/-- Pair positions in W with degree-two vertices. One permutation of I must work
for both neighbors at each of at least d positions, even if pairs repeat. -/
theorem paired {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    [Nonempty U] (G : SimpleGraph V) [DecidableRel G.Adj] (C : SimpleGraph U)
    (P H : Finset V) (I W : Finset U) (d : ℕ) (hd : 0 < d)
    (hw : W.card ≤ P.card) (hi : H.card ≤ I.card) (hdis : Disjoint P H)
    (hne : ∀ v ∈ P, G.degree v = 2 ∧ G.neighborFinset v ⊆ H)
    (hs : let k := fun x => (I.filter fun i => ¬ C.Adj x i).card
          (d-1)*I.card*(I.card-1) < ∑ x ∈ W, k x * (k x - 1)) :
    ∃ (D : Finset V) (f g : V → U), D.card = d ∧ Disjoint D H ∧ Set.InjOn f ↑D ∧
      (∀ v ∈ D, f v ∈ W) ∧ Set.InjOn g ↑H ∧ (∀ v ∈ H, g v ∈ I) ∧
      ∀ v ∈ D, ∀ u, G.Adj v u → u ∈ H ∧ ¬ C.Adj (f v) (g u) := by
  obtain ⟨p⟩ : Nonempty (↥W ↪ ↥P) := Function.Embedding.nonempty_of_card_le (by
    simpa only [Fintype.card_coe] using hw)
  obtain ⟨e⟩ : Nonempty (↥H ↪ ↥I) := Function.Embedding.nonempty_of_card_le (by
    simpa only [Fintype.card_coe] using hi)
  let pick : W → V := fun x => p x
  have hinj : Function.Injective pick := fun _ _ h => p.injective (Subtype.ext h)
  have pair (x : W) : ∃ a b : H, a ≠ b ∧ G.neighborFinset (pick x) = {(a : V), (b : V)} := by
    obtain ⟨hdeg, hsub⟩ := hne _ (p x).property
    obtain ⟨u, v, huv, heq⟩ := Finset.card_eq_two.mp
      (show (G.neighborFinset (pick x)).card = 2 from hdeg)
    change G.neighborFinset (pick x) ⊆ H at hsub
    exact ⟨⟨u, hsub (by rw [heq]; simp)⟩, ⟨v, hsub (by rw [heq]; simp)⟩,
      fun h => huv (congrArg Subtype.val h), heq⟩
  choose a b hab hpair using pair
  let S : W → Finset I := fun x => univ.filter fun i => ¬ C.Adj x i
  let k : U → ℕ := fun x => (I.filter fun i => ¬ C.Adj x i).card
  have hsize (x : W) : (S x).card = k x := by
    refine Finset.card_bij (fun i _ => (i : U)) ?_ ?_ ?_
    · intro i hi'
      exact mem_filter.mpr ⟨i.property, (mem_filter.mp hi').2⟩
    · intro i _ j _ hij
      exact Subtype.ext hij
    · intro u hu
      obtain ⟨huI, hn⟩ := mem_filter.mp hu
      exact ⟨⟨u, huI⟩, mem_filter.mpr ⟨mem_univ _, hn⟩, rfl⟩
  have hsum : (d-1) * Fintype.card I * (Fintype.card I-1) <
      ∑ x, (S x).card * ((S x).card-1) := by
    rw [Fintype.card_coe]
    calc
      _ < ∑ x ∈ W, k x * (k x - 1) := hs
      _ = ∑ x ∈ W.attach, k x * (k x - 1) := (sum_attach W (fun x => k x * (k x - 1))).symm
      _ = _ := by
        refine sum_congr rfl fun x _ => ?_
        rw [hsize]
  obtain ⟨σ, hσ⟩ := good_perm (fun x => e (a x)) (fun x => e (b x))
    (fun x h => hab x (e.injective h)) S d hd hsum
  obtain ⟨Y, hY, hdY⟩ := exists_subset_card_eq hσ
  let D := Y.image pick
  let f : V → U := Function.extend pick (fun x => (x : U)) (fun _ => Classical.arbitrary U)
  let g : V → U := Function.extend (fun y : H => (y : V))
    (fun y => (σ (e y) : U)) (fun _ => Classical.arbitrary U)
  have hf (x : W) : f (pick x) = x := hinj.extend_apply _ _ x
  have hg (y : H) : g y = (σ (e y) : U) := Subtype.val_injective.extend_apply _ _ y
  have hsub : D ⊆ P := by
    intro v hv
    obtain ⟨x, _, rfl⟩ := mem_image.mp hv
    exact (p x).property
  refine ⟨D, f, g, (card_image_of_injective Y hinj).trans hdY,
    hdis.mono_left hsub, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv heq
    obtain ⟨x, _, rfl⟩ := mem_image.mp hu
    obtain ⟨y, _, rfl⟩ := mem_image.mp hv
    rw [hf, hf] at heq
    exact congrArg pick (Subtype.ext heq)
  · intro v hv
    obtain ⟨x, _, rfl⟩ := mem_image.mp hv
    rw [hf]
    exact x.property
  · intro u hu v hv heq
    rw [hg ⟨u, hu⟩, hg ⟨v, hv⟩] at heq
    exact congrArg Subtype.val (e.injective (σ.injective (Subtype.ext heq)))
  · intro u hu
    rw [hg ⟨u, hu⟩]
    exact (σ (e ⟨u, hu⟩)).property
  · intro v hv u hu
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    have hmem := (G.mem_neighborFinset _ _).mpr hu
    refine ⟨(hne _ (p x).property).2 hmem, ?_⟩
    have ok := (mem_filter.mp (hY hx)).2
    rw [hpair x, mem_insert, mem_singleton] at hmem
    rw [hf]
    rcases hmem with rfl | rfl
    · rw [hg]
      exact (mem_filter.mp ok.1).2
    · rw [hg]
      exact (mem_filter.mp ok.2).2

end BrandtLarge

namespace BrandtLarge

variable {V U : Type} [DecidableEq V] [DecidableEq U]

/-- Enlarge the assigned domain, sending only the fresh points into the
specified reservoir. Old images need not belong to that reservoir. -/
theorem enlarge (f : V → U) (X Y : Finset V) (T : Finset U) (hsub : X ⊆ Y)
    (hf : Set.InjOn f ↑X) (hcard : Y.card ≤ T.card) :
    ∃ g : V → U, Set.InjOn g ↑Y ∧ (∀ x ∈ X, g x = f x) ∧
      ∀ x ∈ Y, x ∉ X → g x ∈ T := by
  let F := Y \ X
  let R := T \ X.image f
  have bound : Fintype.card ↥F ≤ Fintype.card ↥R := by
    rw [Fintype.card_coe, Fintype.card_coe]
    dsimp [F, R]
    rw [card_sdiff_of_subset hsub]
    refine le_trans ?_ (le_card_sdiff _ _)
    have h := card_image_le (s := X) (f := f)
    omega
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le bound
  let g (x : V) := if hx : x ∈ F then (b ⟨x,hx⟩).val else f x
  have old (x) (hx : x ∈ X) : g x = f x := by
    have h : x ∉ F := fun h => (mem_sdiff.mp h).2 hx
    exact dif_neg h
  have fresh (x) (hx : x ∈ F) : g x ∈ R := by
    dsimp only [g]
    rw [dif_pos hx]
    exact (b ⟨x,hx⟩).property
  have sep (x y) (hx : x ∈ F) (hy : y ∈ X) : g x ≠ g y := by
    rw [old y hy]
    exact fun he => (mem_sdiff.mp (fresh x hx)).2 (he.symm ▸ mem_image_of_mem f hy)
  refine ⟨g,?_,old,fun x hx he => (mem_sdiff.mp (fresh x (mem_sdiff.mpr ⟨hx,he⟩))).1⟩
  intro x hx y hy he
  by_cases ax : x ∈ X
  · by_cases ay : y ∈ X
    · rw [old _ ax, old _ ay] at he
      exact hf ax ay he
    · exact (sep y x (mem_sdiff.mpr ⟨hy,ay⟩) ax he.symm).elim
  have bx : x ∈ F := mem_sdiff.mpr ⟨hx,ax⟩
  by_cases ay : y ∈ X
  · exact (sep x y bx ay he).elim
  have by' : y ∈ F := mem_sdiff.mpr ⟨hy,ay⟩
  dsimp only [g] at he
  rw [dif_pos bx, dif_pos by'] at he
  exact congrArg Subtype.val (b.injective (Subtype.ext he))

/-- Fill unused vertices into the host independent set. -/
theorem finish_maps [Fintype V] (G : SimpleGraph V) (C : SimpleGraph U) (I W : Finset U)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y) (hWI : Disjoint W I)
    (D H : Finset V) (f g : V → U) (hsize : Fintype.card V ≤ I.card + D.card)
    (hDH : Disjoint D H) (fi : Set.InjOn f ↑D) (fm : ∀ v ∈ D, f v ∈ W)
    (gi : Set.InjOn g ↑H) (gm : ∀ v ∈ H, g v ∈ I)
    (cross : ∀ v ∈ D, ∀ u, G.Adj v u → u ∈ H ∧ ¬ C.Adj (f v) (g u)) :
    ∃ z : V → U, Function.Injective z ∧ ∀ x y, G.Adj x y → ¬ C.Adj (z x) (z y) := by
  have sub : H ⊆ Dᶜ := fun _ hu => mem_compl.mpr (disjoint_left.mp hDH.symm hu)
  obtain ⟨k,ki,ko,kn⟩ := enlarge g H Dᶜ I sub gi (by rw [card_compl]; omega)
  let z (v : V) := if v ∈ D then f v else k v
  have fixed (x) (hx : x ∈ D) : z x = f x := if_pos hx
  have rest (x) (hx : x ∉ D) : z x ∈ I := by
    dsimp only [z]
    rw [if_neg hx]
    by_cases h : x ∈ H
    · rw [ko x h];exact gm x h
    exact kn x (mem_compl.mpr hx) h
  have sep (x y) (hx : x ∈ D) (hy : y ∉ D) : z x ≠ z y := by
    intro eq
    have hw : z x ∈ W := (fixed x hx).symm ▸ fm x hx
    exact disjoint_left.mp hWI hw (eq.symm ▸ rest y hy)
  have hit (x y) (hx : x ∈ D) (e : G.Adj x y) : ¬ C.Adj (z x) (z y) := by
    obtain ⟨hy,h⟩ := cross x hx y e
    have hne : y ∉ D := disjoint_left.mp hDH.symm hy
    dsimp only [z]
    rw [if_pos hx,if_neg hne,ko y hy]
    exact h
  refine ⟨z,?_,?_⟩
  · intro x y e
    by_cases hx : x ∈ D
    · by_cases hy : y ∈ D
      · rw [fixed _ hx,fixed _ hy] at e
        exact fi hx hy e
      · exact (sep x y hx hy e).elim
    by_cases hy : y ∈ D
    · exact (sep y x hy hx e.symm).elim
    dsimp only [z] at e
    rw [if_neg hx,if_neg hy] at e
    exact ki (mem_compl.mpr hx) (mem_compl.mpr hy) e
  · intro x y e
    by_cases hx : x ∈ D
    · exact hit x y hx e
    by_cases hy : y ∈ D
    · exact fun h => hit y x hy e.symm h.symm
    exact hI _ (rest x hx) _ (rest y hy)

end BrandtLarge

namespace BrandtLarge

variable {V U : Type} [Fintype V] [DecidableEq V] [DecidableEq U]

/-- The points in X have gone to B and all their neighbours to A.
Only the edges from X into its neighbourhood have to be checked. -/
def Placed (G : SimpleGraph V) [DecidableRel G.Adj] (C : SimpleGraph U)
    (A B : Finset U) (X : Finset V) : Prop :=
  let H := X.biUnion (fun x => G.neighborFinset x)
  H.card ≤ 4*X.card ∧ Disjoint X H ∧
    ∃ f g : V → U, Set.InjOn f ↑X ∧ (∀ x ∈ X, f x ∈ B) ∧
      Set.InjOn g ↑H ∧ (∀ v ∈ H, g v ∈ A) ∧
      ∀ x ∈ X, ∀ u, G.Adj x u → ¬ C.Adj (f x) (g u)

theorem grow (G : SimpleGraph V) [DecidableRel G.Adj] (C : SimpleGraph U)
    (A B : Finset U) (d : ℕ) (hb : d ≤ B.card)
    (hr : ∀ i ∈ A, d ≤ (B.filter fun x => ¬ C.Adj x i).card)
    (hc : ∀ x ∈ B, 4*d ≤ (A.filter fun i => ¬ C.Adj x i).card)
    (X : Finset V) (hk : X.card < d) (hp : Placed G C A B X)
    (v : V) (vx : v ∉ X) (vh : v ∉ X.biUnion (fun x => G.neighborFinset x))
    (hv : G.degree v ≤ 4) (ht : (G.neighborFinset v ∩ X.biUnion (fun x => G.neighborFinset x)).card ≤ 1) :
    Placed G C A B (insert v X) := by
  let H := X.biUnion (fun x => G.neighborFinset x)
  obtain ⟨hH,hd,f,g,fi,fm,gi,gm,ok⟩ := hp
  have ix : (X.image f).card < d := lt_of_le_of_lt card_image_le hk
  have dest : ∃ b ∈ B, b ∉ X.image f ∧
      ∀ u ∈ G.neighborFinset v ∩ H, ¬ C.Adj b (g u) := by
    by_cases h : (G.neighborFinset v ∩ H).Nonempty
    · obtain ⟨u,hu⟩ := h
      obtain ⟨b,hb',hf⟩ := exists_mem_notMem_of_card_lt_card
        (lt_of_lt_of_le ix (hr (g u) (gm u (mem_inter.mp hu).2)))
      refine ⟨b,(mem_filter.mp hb').1,hf,?_⟩
      intro y hy
      rw [card_le_one.mp ht y hy u hu]
      exact (mem_filter.mp hb').2
    · obtain ⟨b,hb',hf⟩ := exists_mem_notMem_of_card_lt_card (lt_of_lt_of_le ix hb)
      exact ⟨b,hb',hf,fun u hu => (h ⟨u,hu⟩).elim⟩
  obtain ⟨b,hb',hf,hbG⟩ := dest
  let K := G.neighborFinset v ∪ H
  have bound : K.card ≤ 4*(X.card+1) := by
    have hn := card_union_le (G.neighborFinset v) H
    rw [card_neighborFinset_eq_degree] at hn
    change H.card ≤ _ at hH
    unfold K
    omega
  have he : K.card ≤ (A.filter fun i => ¬ C.Adj b i).card :=
    le_trans bound (le_trans (Nat.mul_le_mul_left 4 hk) (hc b hb'))
  obtain ⟨g',gi',go,gn⟩ := enlarge g H K _ (subset_union_right) gi he
  have heX (x) (hx : x ∈ X) (y) (e : G.Adj x y) : y ∈ H :=
    mem_biUnion.mpr ⟨x,hx,(G.mem_neighborFinset x y).mpr e⟩
  have dis : Disjoint (insert v X) K := by
    refine disjoint_left.mpr ?_
    intro u hu hy
    rcases mem_insert.mp hu with rfl | hu
    · rcases mem_union.mp hy with ha|ha
      · exact ((G.mem_neighborFinset _ _).mp ha).ne rfl
      exact vh ha
    rcases mem_union.mp hy with ha|ha
    · exact vh (heX u hu v ((G.mem_neighborFinset _ _).mp ha).symm)
    exact disjoint_left.mp hd hu ha
  let f' (u : V) := if u = v then b else f u
  have fv : f' v = b := if_pos rfl
  have fo (u) (hu : u ∈ X) : f' u = f u :=
    if_neg (show u ≠ v from fun e => vx (e ▸ hu))
  unfold Placed
  rw [biUnion_insert]
  refine ⟨by rw [card_insert_of_notMem vx];exact bound,dis,f',g',?_,?_,gi',?_,?_⟩
  · intro u hU y hY e
    rcases mem_insert.mp hU with rfl | hu <;> rcases mem_insert.mp hY with rfl | hy
    · rfl
    · rw [fv,fo _ hy] at e
      exact (hf (e.symm ▸ mem_image_of_mem f hy)).elim
    · rw [fo _ hu,fv] at e
      exact (hf (e ▸ mem_image_of_mem f hu)).elim
    · rw [fo _ hu,fo _ hy] at e
      exact fi hu hy e
  · intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · rw [fv];exact hb'
    rw [fo _ hu];exact fm _ hu
  · intro u hu
    by_cases h : u ∈ H
    · rw [go _ h];exact gm _ h
    exact (mem_filter.mp (gn _ hu h)).1
  · intro x hx u e
    rcases mem_insert.mp hx with rfl|hx
    · rw [fv]
      have hn := (G.mem_neighborFinset _ _).mpr e
      by_cases h : u ∈ H
      · rw [go _ h];exact hbG u (mem_inter.mpr ⟨hn,h⟩)
      exact (mem_filter.mp (gn u (mem_union.mpr (.inl hn)) h)).2
    rw [fo _ hx,go _ (heX _ hx _ e)]
    exact ok _ hx _ e

end BrandtLarge

namespace BrandtLarge

theorem dense_embedding {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    [Nonempty U] (G : SimpleGraph V) [DecidableRel G.Adj] (C : SimpleGraph U)
    (I W : Finset U) (d : ℕ) (hd : 0 < d) (hs : Fintype.card V = I.card + d)
    (ha : 49*d ≤ I.card) (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y)
    (hWI : Disjoint W I) (hw : W.card ≤ 2*(2*d-1))
    (hc : ∀ x y z, C.Adj x y → C.Adj x z → ¬ C.Adj y z)
    (ht : ∀ A : Finset U, A ⊆ W → (∀ x ∈ A, ∀ y ∈ A, ¬ C.Adj x y) →
      A.card + (2*d-1) ≤ W.card)
    (he : ∑ v, G.degree v ≤ 4 * Fintype.card V + 2) :
    ∃ z : V → U, Function.Injective z ∧ ∀ x y, G.Adj x y → ¬ C.Adj (z x) (z y) := by
  obtain ⟨A,B,ai,bw,hb,hr,hb'⟩ :=
    allowed_core C I W d hd ha hw (many_allowed C I W d hc ht)
  let L := (univ : Finset V).powerset.filter fun X => X.card ≤ d ∧ Placed G C A B X
  have hl : L.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨by simp,by simp,?_⟩⟩
    obtain ⟨u⟩ := ‹Nonempty U›
    exact ⟨by simp,by simp,(fun _ => u),(fun _ => u),by simp,by simp,by simp,by simp,by simp⟩
  obtain ⟨X,hX,best⟩ := L.exists_max_image card hl
  obtain ⟨hk,hp⟩ := (mem_filter.mp hX).2
  let H := X.biUnion fun x => G.neighborFinset x
  have hh : H.card ≤ 4*X.card := hp.1
  rcases hk.eq_or_lt with hke|hlt
  · obtain ⟨_,dis,f,g,fi,fm,gi,gm,e⟩ := hp
    refine finish_maps G C I W hI hWI X H f g (by omega) dis fi
      (fun x hx => bw (fm x hx)) gi (fun v hv => ai (gm v hv)) ?_
    intro x hx u hu
    exact ⟨mem_biUnion.mpr ⟨x,hx,(G.mem_neighborFinset _ _).mpr hu⟩,e x hx u hu⟩
  have stuck (v) (hv : v ∈ (X ∪ H)ᶜ) (h4 : G.degree v ≤ 4) :
      2 ≤ (G.neighborFinset v ∩ H).card := by
    have h0 := mem_compl.mp hv
    have vx : v ∉ X := fun h => h0 (mem_union.mpr (.inl h))
    have vh : v ∉ H := fun h => h0 (mem_union.mpr (.inr h))
    by_contra! h
    have next := grow G C A B d hb hr hb' X hlt hp v vx vh h4 (by change (_ ∩ H).card ≤ 1;omega)
    have inc := card_insert_of_notMem vx
    have hle := best (insert v X) (mem_filter.mpr ⟨by simp,by omega,next⟩)
    omega
  obtain ⟨P,hP,hPH,hn⟩ := many_pairs G d X H (by omega) he hlt hh stuck
  obtain ⟨D,f,g,hD,dis,fi,fm,gi,gm,e⟩ := paired G C P H I W d hd (by omega)
    (by omega) hPH hn (weight C I W d hd ha hw hc ht)
  exact finish_maps G C I W hI hWI D H f g (by omega) dis fi fm gi gm e

theorem into_complement {n : ℕ} (G : SimpleGraph (Fin n))
    (he : G.edgeSet.ncard ≤ 2*n+1) (C : SimpleGraph (Fin (2*n-1)))
    (hc : C.CliqueFree 3) (hnum : 49*n ≤ 50*C.indepNum) : G.IsContained Cᶜ := by
  classical
  obtain ⟨I,hI⟩ := exists_isNIndepSet_indepNum (G := C)
  have indep (x) (hx : x ∈ I) (y) (hy : y ∈ I) : ¬ C.Adj x y :=
    fun e => hI.isIndepSet hx hy e.ne e
  have hi := hI.card_eq
  apply isContained_iff_exists_le_comap.mpr
  by_cases h : n ≤ I.card
  · obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin n) ≤ Fintype.card ↥I by simpa using h)
    let z : Fin n ↪ Fin (2*n-1) := ⟨fun x => (i x).val,
      fun _ _ e => i.injective (Subtype.ext e)⟩
    refine ⟨z,?_⟩
    intro x y e
    exact (compl_adj C (z x) (z y)).mpr ⟨z.injective.ne e.ne,indep _ (i x).property _ (i y).property⟩
  let d := n-I.card
  have hd : 0 < d := by omega
  have ha : 49*d ≤ I.card := by omega
  have tri (x y z) (e : C.Adj x y) (f : C.Adj x z) : ¬ C.Adj y z :=
    fun g => hc _ (is3Clique_triple_iff.mpr ⟨e,f,g⟩)
  have hJ (A) (_ : A ⊆ Iᶜ) (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ C.Adj x y) :
      A.card + (2*d-1) ≤ (Iᶜ : Finset _).card := by
    have hA' : C.IsIndepSet ↑A := fun {_} hx {_} hy _ => hA _ hx _ hy
    have hle := hA'.card_le_indepNum (t := A)
    rw [card_compl,Fintype.card_fin]
    omega
  obtain ⟨W,sub,hw,ht⟩ := critical C Iᶜ (2*d-1) hJ
  have dis : Disjoint W I := disjoint_left.mpr fun _ hx => mem_compl.mp (sub hx)
  have he' : ∑ v, G.degree v ≤ 4 * Fintype.card (Fin n) + 2 := by
    rw [sum_degrees_eq_twice_card_edges,Fintype.card_fin]
    rw [← G.coe_edgeFinset,Set.ncard_coe_finset] at he
    omega
  let _ : Nonempty (Fin (2*n-1)) := ⟨⟨0,by omega⟩⟩
  obtain ⟨z,inj,good⟩ := dense_embedding G C I W d hd (by rw [Fintype.card_fin];omega)
    ha indep dis hw tri ht he'
  refine ⟨⟨z,inj⟩,?_⟩
  intro x y e
  exact (compl_adj C (z x) (z y)).mpr ⟨inj.ne e.ne,good x y e⟩

end BrandtLarge

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R2.H2 := by
  intro n G he C hc hnum
  exact BrandtLarge.into_complement G he C hc hnum
