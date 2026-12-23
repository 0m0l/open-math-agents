import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1

/-!
Choose a proper coloring that maximizes the sum of squared class sizes.
Each vertex has a neighbor in every other class of at least its own size.
Split at half the vertices in the union of the maximal edge's two color
classes. The residual degree and weighted half-set inequalities hold in both cases.
-/

open scoped BigOperators Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H1_R1

private lemma chooseColoring {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : Nonempty (G.Coloring (Fin 4))) :
    ∃ C : G.Coloring (Fin 4), ∀ x j,
      C x ≠ j → (C.colorClass (C x)).ncard ≤ (C.colorClass j).ncard →
      ∃ y, C y = j ∧ G.Adj x y := by
  classical
  let proper (c : V → Fin 4) := ∀ x y, G.Adj x y → c x ≠ c y
  let fiber (c : V → Fin 4) (i : Fin 4) := Finset.univ.filter (fun x => c x = i)
  let score (c : V → Fin 4) := ∑ i : Fin 4, (fiber c i).card ^ 2
  let S := Finset.univ.filter proper
  have hS : S.Nonempty := by
    obtain ⟨C⟩ := h
    exact ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => C.valid⟩⟩
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image S score hS
  have hc' : proper c := (Finset.mem_filter.mp hc).2
  let C : G.Coloring (Fin 4) := SimpleGraph.Coloring.mk c (fun {x y} => hc' x y)
  refine ⟨C, ?_⟩
  intro x j hne hle
  change c x ≠ j at hne
  let i := c x
  have hi : i ≠ j := hne
  have hcard (k : Fin 4) : (C.colorClass k).ncard = (fiber c k).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext y
    change c y = k ↔ y ∈ fiber c k
    simp [fiber]
  rw [hcard, hcard] at hle
  change (fiber c i).card ≤ (fiber c j).card at hle
  by_contra hno
  have hnot (y : V) (hy : G.Adj x y) : c y ≠ j :=
    fun he => hno ⟨y, he, hy⟩
  let c' := Function.update c x j
  have hc'proper : proper c' := by
    intro y z hyz
    by_cases hy : y = x
    · subst y
      have hz : z ≠ x := hyz.ne.symm
      simpa [c', hz, eq_comm] using hnot z hyz
    · by_cases hz : z = x
      · subst z
        simpa [c', hy] using hnot y hyz.symm
      · simpa [c', hy, hz] using hc' y z hyz
  have hmax' := hmax c' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'proper⟩)
  have hxi : x ∈ fiber c i := by simp [fiber, i]
  have hxj : x ∉ fiber c j := by simp [fiber, hne]
  have hfi : fiber c' i = (fiber c i).erase x := by
    ext y
    by_cases hy : y = x
    · subst y
      simp [fiber, c', hi.symm]
    · simp [fiber, c', hy]
  have hfj : fiber c' j = insert x (fiber c j) := by
    ext y
    by_cases hy : y = x
    · subst y
      simp [fiber, c']
    · simp [fiber, c', hy]
  have hfk (k : Fin 4) (hki : k ≠ i) (hkj : k ≠ j) : fiber c' k = fiber c k := by
    ext y
    by_cases hy : y = x
    · subst y
      simp [fiber, c', hki.symm, hkj.symm, ← show i = c x from rfl]
    · simp [fiber, c', hy]
  let T := ((Finset.univ : Finset (Fin 4)).erase i).erase j
  have hj : j ∈ (Finset.univ : Finset (Fin 4)).erase i := by simp [hi.symm]
  have hs (f : V → Fin 4) :
      score f = (∑ k ∈ T, (fiber f k).card ^ 2) + (fiber f j).card ^ 2 +
        (fiber f i).card ^ 2 := by
    unfold score
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ _ hj]
  have ht : (∑ k ∈ T, (fiber c' k).card ^ 2) = ∑ k ∈ T, (fiber c k).card ^ 2 := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' := Finset.mem_erase.mp hk
    rw [hfk k (Finset.mem_erase.mp hk'.2).1 hk'.1]
  rw [hs c', hs c, ht, hfi, hfj, Finset.card_insert_of_notMem hxj] at hmax'
  have he := Finset.card_erase_add_one hxi
  zify at hmax' he hle
  nlinarith

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (C : G.Coloring (Fin 4)) (u v : V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d x := (N x).ncard
    let E S := (G.induce S).edgeSet.ncard
    let e := G.edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let a i := (C.colorClass i).ncard
    G.CliqueFree 3 → 12 ≤ n → n^2 < 8*e → 500*e < 79*n^2 →
    11240*(∑ x, d x^2)+931*n^3 < 14163*n*e →
    (∀ I, G.IsIndepSet I → 5*I.ncard < 2*n) →
    ¬ G.Colorable 3 → Function.Surjective C →
    (∀ x j, C x ≠ j → a (C x) ≤ a j → ∃ y, C y = j ∧ G.Adj x y) →
    n ≤ 2*(a (C u)+a (C v)) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1 = f y ∨ f y+1 = f x) →
    (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*(∑ x, d x^2)+n^3 →
    3*n*(∑ x, d x^2)+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∃ x, 4*d x < n) → (∀ x y, G.Adj x y → 500*(d x+d y) < 361*n) →
    (G.Adj u v ∧ d u ≤ d v ∧ n < 2*(d u+d v) ∧ 26*n < 125*d u ∧
      (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) ∧ 1000*E R < 43*n^2) →
    (∃ x y, G.Adj x y ∧ 2*(d x+d y) < n) →
    (∃ x y z, ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z ∧
      n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
    (16 ≤ n → ∃ x y z t, x ≠ z ∧ y ≠ t ∧
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
    (∀ x y, ¬ G.Adj x y → let U := N x ∪ N y
      2*(n-U.ncard)^2 < 25*E (Set.univ \ U)) →
    (∀ x ∈ R, d x+(N x ∩ R).ncard+d u+d v ≤ 2*((n-1)/2)) →
    (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w x*w y else 0)) →
    ∃ S : Set V, 2*S.ncard+1 ≥ n ∧ 50*E S ≤ n^2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (C : G.Coloring (Fin 4)) (u v : V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d x := (N x).ncard
    let E S := (G.induce S).edgeSet.ncard
    let e := G.edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let a i := (C.colorClass i).ncard
    G.CliqueFree 3 → 12 ≤ n → n^2 < 8*e → 500*e < 79*n^2 →
    11240*(∑ x, d x^2)+931*n^3 < 14163*n*e →
    (∀ I, G.IsIndepSet I → 5*I.ncard < 2*n) →
    ¬ G.Colorable 3 → Function.Surjective C →
    (∀ x j, C x ≠ j → a (C x) ≤ a j → ∃ y, C y = j ∧ G.Adj x y) →
    2*(a (C u)+a (C v)) < n →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1 = f y ∨ f y+1 = f x) →
    (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*(∑ x, d x^2)+n^3 →
    3*n*(∑ x, d x^2)+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∃ x, 4*d x < n) → (∀ x y, G.Adj x y → 500*(d x+d y) < 361*n) →
    (G.Adj u v ∧ d u ≤ d v ∧ n < 2*(d u+d v) ∧ 26*n < 125*d u ∧
      (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) ∧ 1000*E R < 43*n^2) →
    (∃ x y, G.Adj x y ∧ 2*(d x+d y) < n) →
    (∃ x y z, ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z ∧
      n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
    (16 ≤ n → ∃ x y z t, x ≠ z ∧ y ≠ t ∧
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
    (∀ x y, ¬ G.Adj x y → let U := N x ∪ N y
      2*(n-U.ncard)^2 < 25*E (Set.univ \ U)) →
    (∀ x ∈ R, d x+(N x ∩ R).ncard+d u+d v ≤ 2*((n-1)/2)) →
    (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w x*w y else 0)) →
    ∃ S : Set V, 2*S.ncard+1 ≥ n ∧ 50*E S ≤ n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1.H1 := by
  classical
  intro h1 h2 V _ G u v n e d R hTF hn hlo hhi hm hind h3 hcycle hpair
    hm2 hm3 hcomp hmin hsum hroot hlight htriple hC4 hrem hcolor
  obtain ⟨C, hmove⟩ := chooseColoring G (hcolor.elim (fun C _ => ⟨C⟩))
  have hsurj : Function.Surjective C := by
    apply SimpleGraph.le_chromaticNumber_iff_forall_surjective.mp _ C
    by_contra! h
    exact h3 (SimpleGraph.chromaticNumber_le_iff_colorable.mp (Order.le_of_lt_add_one h))
  let N := G.neighborSet
  have huv := hroot.1
  have hdis : Disjoint (N u) (N v) := by
    apply Set.disjoint_left.mpr
    intro x hux hvx
    have hu : G.Adj u x := hux
    have hv : G.Adj v x := hvx
    exact (G.isIndepSet_neighborSet_of_triangleFree hTF x) hu.symm hv.symm huv.ne huv
  have hres (x : V) (hx : x ∈ R) :
      d x + (N x ∩ R).ncard + d u + d v ≤ 2 * ((n - 1) / 2) := by
    have hxu : ¬ G.Adj x u := fun h => hx.2 (Or.inl h.symm)
    have hxv : ¬ G.Adj x v := fun h => hx.2 (Or.inr h.symm)
    have hU := hpair x u hxu
    have hV := hpair x v hxv
    have hcountU := Set.ncard_union_add_ncard_inter (N x) (N u)
    have hcountV := Set.ncard_union_add_ncard_inter (N x) (N v)
    have hsplit : (N x ∩ N u).ncard + (N x ∩ N v).ncard +
        (N x ∩ R).ncard = (N x).ncard := by
      have he := Set.ncard_inter_add_ncard_sdiff_eq_ncard (N x) (N u ∪ N v)
      rw [Set.inter_union_distrib_left, Set.ncard_union_eq
        (hdis.mono Set.inter_subset_right Set.inter_subset_right)] at he
      have hset : N x ∩ R = N x \ (N u ∪ N v) := by
        change N x ∩ (Set.univ \ (N u ∪ N v)) = _
        ext y
        simp
      rwa [hset]
    change 2 * (N x ∪ N u).ncard < n at hU
    change 2 * (N x ∪ N v).ncard < n at hV
    change (N x).ncard + _ + (N u).ncard + (N v).ncard ≤ _
    omega
  by_contra hno
  have hwcut (w : V → ℚ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
      (hmass : (↑(n / 2) : ℚ) ≤ ∑ x, w x) :
      (n : ℚ) ^ 2 < 25 * (∑ x, ∑ y, if G.Adj x y then w x * w y else 0) := by
    apply lt_of_not_ge
    intro hcost
    exact hno (OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.fractional_sparse_half
      G w hw hmass hcost)
  apply hno
  by_cases hsplit : n ≤ 2 * ((C.colorClass (C u)).ncard + (C.colorClass (C v)).ncard)
  · exact h1 V G C u v hTF hn hlo hhi hm hind h3 hsurj hmove hsplit hcycle hpair hm2 hm3
      hcomp hmin hsum hroot hlight htriple hC4 hrem hres hwcut
  · exact h2 V G C u v hTF hn hlo hhi hm hind h3 hsurj hmove (lt_of_not_ge hsplit) hcycle
      hpair hm2 hm3 hcomp hmin hsum hroot hlight htriple hC4 hrem hres hwcut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H1_R1
