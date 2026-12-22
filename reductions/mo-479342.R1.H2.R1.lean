import OMAReductions.R_mo_479342_R1

-- Reduction mo-479342.R1.H2.R1 of mo-479342.R1.H2
-- Credit: @wanghaozong88
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/225466 (@sunidhiashtekar)
-- Uses: #1804190 (@sunidhiashtekar), the reflected convolution for this band.

/-!
Write d = 4n − 2 − i for the distance from the top possible degree. The
coefficient vanishes for d < n. For d = n+j the exact reflected convolution
involves unrestricted partitions of j−r and a difference of restricted counts.
A partition injection makes every summand nonnegative when 2j ≤ n.
For j < n < 2j we derive a row-independent lower bound in the ordinary
partition numbers, by comparing a single extra length class and bounding
the full excluded tail. The two hypotheses are a bounded calculation for
j ≤ 170 and this scalar inequality for j ≥ 171.
-/

/-!
The first-column bijection (`succ_sum`, `peel`, `first_column`, and
`parts_bound`) is adapted from @sunidhiashtekar's verified argument in
https://github.com/lefttosolve2/open-math-agents/pull/225466.
-/
-- Credit: @sunidhiashtekar

namespace PartitionRows
open Finset

private theorem succ_sum (s : Multiset ℕ) :
    (s.map Nat.succ).sum = s.sum + s.card := by
  induction s using Multiset.induction with
  | empty => simp
  | cons x s ih => simp [ih]; omega

private theorem peel (s : Multiset ℕ) (pos : ∀ x ∈ s, 0 < x) :
    ∃ u : Multiset ℕ, (∀ x ∈ u, 0 < x) ∧ u.card ≤ s.card ∧
      s = u.map Nat.succ + Multiset.replicate (s.card-u.card) 1 := by
  induction s using Multiset.induction with
  | empty => exact ⟨0,by simp,by simp,by simp⟩
  | cons x s ih =>
    obtain ⟨u,hpos,hsize,he⟩ := ih (fun y hy => pos y (Multiset.mem_cons_of_mem hy))
    have hx := pos x (Multiset.mem_cons_self _ _)
    by_cases one : x = 1
    · subst x
      refine ⟨u,hpos,by simp; omega,?_⟩
      rw [Multiset.card_cons,show s.card+1-u.card = (s.card-u.card)+1 by omega,
        Multiset.replicate_succ, Multiset.add_cons,← he]
    · refine ⟨(x-1) ::ₘ u,?_,by simpa,?_⟩
      · intro y hy
        rcases Multiset.mem_cons.mp hy with rfl|h
        · omega
        · exact hpos y h
      · simp only [Multiset.card_cons, Nat.add_sub_add_right, Multiset.map_cons,
          Multiset.cons_add]
        rw [←he,show (x-1).succ=x by omega]

/-- Delete the first column of a diagram with k parts. Its remaining positive
rows form an arbitrary partition of a with at most k parts. -/
theorem first_column (a k : ℕ) :
    OMA.S_mo_479342.pnk (a+k) k = ((univ : Finset (Nat.Partition a)).filter (fun p => p.parts.card ≤ k)).card := by
  classical
  symm
  unfold OMA.S_mo_479342.pnk
  let extend (p : Nat.Partition a) (h : p.parts.card ≤ k) : Nat.Partition (a+k) :=
    ⟨p.parts.map Nat.succ + Multiset.replicate (k-p.parts.card) 1, by
      intro x hx
      rcases Multiset.mem_add.mp hx with h|h
      · obtain ⟨y,_,rfl⟩ := Multiset.mem_map.mp h
        omega
      · have := Multiset.eq_of_mem_replicate h
        omega, by simp [p.parts_sum]; omega⟩
  apply card_bij (fun p hp => extend p (mem_filter.mp hp).2)
  · intro p hp
    have h := (mem_filter.mp hp).2
    simp [extend]; omega
  · intro p hp q hq eq
    apply Nat.Partition.ext
    apply Multiset.ext.mpr
    intro x
    by_cases z : x=0
    · subst x
      rw [Multiset.count_eq_zero_of_notMem (fun h => (Nat.lt_irrefl 0) (p.parts_pos h)),Multiset.count_eq_zero_of_notMem (fun h => (Nat.lt_irrefl 0) (q.parts_pos h))]
    · have he := congrArg (fun u : Nat.Partition (a+k) => u.parts.count (x+1)) eq
      have hn : x+1 ≠ 1 := by omega
      change (p.parts.map Nat.succ + Multiset.replicate (k-p.parts.card) 1).count (Nat.succ x) =
        (q.parts.map Nat.succ + Multiset.replicate (k-q.parts.card) 1).count (Nat.succ x) at he
      simp only [Multiset.count_add,Multiset.count_map_eq_count' Nat.succ _ Nat.succ_injective,
        Multiset.count_replicate,if_neg (Ne.symm hn),add_zero] at he
      exact he
  · intro q hq
    have h := (mem_filter.mp hq).2
    obtain ⟨u,pos,sz,he⟩ := peel q.parts (fun _ hx => q.parts_pos hx)
    have sum := congrArg Multiset.sum he
    simp only [q.parts_sum,Multiset.sum_add,succ_sum,Multiset.sum_replicate,nsmul_eq_mul,Nat.cast_id,mul_one] at sum
    let p : Nat.Partition a := ⟨u,fun {_} hx => pos _ hx,by omega⟩
    have hpk : p.parts.card ≤ k := sz.trans h.le
    exact ⟨p,mem_filter.mpr ⟨mem_univ _,hpk⟩,Nat.Partition.ext (by simpa [extend,p,h] using he.symm)⟩

theorem parts_bound {a : ℕ} (p : Nat.Partition a) : p.parts.card ≤ a := by
  obtain ⟨u,_,hs,he⟩ := peel p.parts (fun _ h => p.parts_pos h)
  have e := congrArg Multiset.sum he
  simp only [p.parts_sum,Multiset.sum_add,succ_sum,Multiset.sum_replicate,nsmul_eq_mul,Nat.cast_id,mul_one] at e
  omega

theorem first_column_at_defect (s h : ℕ) (hh : h ≤ s) :
    OMA.S_mo_479342.pnk s (s-h) = (fun t k : ℕ => ((Finset.univ : Finset (Nat.Partition t)).filter (fun p => p.parts.card ≤ k)).card) h (s-h) := by
  simpa [Nat.add_sub_of_le hh] using first_column h (s-h)

theorem unrestricted (n k : ℕ) (hk : n ≤ k) :
    (fun t k : ℕ => ((Finset.univ : Finset (Nat.Partition t)).filter (fun p => p.parts.card ≤ k)).card) n k = Fintype.card (Nat.Partition n) := by
  dsimp only
  rw [filter_true_of_mem (fun p _ => (parts_bound p).trans hk), card_univ]

theorem adjacent_layers (h k : ℕ) (hk : 0 < k) :
    (fun t k : ℕ => ((Finset.univ : Finset (Nat.Partition t)).filter (fun p => p.parts.card ≤ k)).card) h k = (fun t k : ℕ => ((Finset.univ : Finset (Nat.Partition t)).filter (fun p => p.parts.card ≤ k)).card) h (k-1) + OMA.S_mo_479342.pnk h k := by
  classical
  let S := (univ : Finset (Nat.Partition h)).filter (fun p => p.parts.card ≤ k-1)
  let E := (univ : Finset (Nat.Partition h)).filter (fun p => p.parts.card = k)
  have hu : S ∪ E = (univ : Finset (Nat.Partition h)).filter (fun p => p.parts.card ≤ k) := by
    ext p
    simp [S,E]
    omega
  have hd : Disjoint S E := Finset.disjoint_left.mpr (by
    intro p hs he
    have := (mem_filter.mp hs).2
    have := (mem_filter.mp he).2
    omega)
  change ((univ : Finset (Nat.Partition h)).filter (fun p => p.parts.card ≤ k)).card =
    S.card + E.card
  rw [← hu, card_union_of_disjoint hd]

theorem adjacent_first_column (h k : ℕ) (hk : 0 < k) (hkh : k ≤ h) :
    ((fun t k : ℕ => ((Finset.univ : Finset (Nat.Partition t)).filter (fun p => p.parts.card ≤ k)).card) h k : ℤ) - (fun t k : ℕ => ((Finset.univ : Finset (Nat.Partition t)).filter (fun p => p.parts.card ≤ k)).card) h (k-1) = ((fun t k : ℕ => ((Finset.univ : Finset (Nat.Partition t)).filter (fun p => p.parts.card ≤ k)).card) (h-k) k : ℤ) := by
  have e : OMA.S_mo_479342.pnk h k = (fun t k : ℕ => ((Finset.univ : Finset (Nat.Partition t)).filter (fun p => p.parts.card ≤ k)).card) (h-k) k := by
    simpa [Nat.sub_add_cancel hkh] using first_column (h-k) k
  rw [adjacent_layers h k hk, e, Nat.cast_add]
  omega

/-- Removing one part of size one identifies the complementary class of
partitions of `r+1` with all partitions of `r`. -/
theorem count_without_one (r : ℕ) :
    Fintype.card (Nat.Partition (r+1)) =
      Fintype.card (Nat.Partition r) +
        Fintype.card {p : Nat.Partition (r+1) // 1 ∉ p.parts} := by
  classical
  let f := fun p : Nat.Partition (r+1) => 1 ∈ p.parts
  have h₁ : Fintype.card {p : Nat.Partition (r+1) // f p} =
      Fintype.card (Nat.Partition r) := by
    simpa [f] using Fintype.card_congr (Nat.Partition.partitionWithPartEquiv
      (n := r+1) (a := 1) (by decide) (by omega))
  have h₂ := Fintype.card_subtype_compl f
  have hle := Fintype.card_le_of_injective (Subtype.val : {p : Nat.Partition (r+1) // f p} → _)
    Subtype.val_injective
  change Fintype.card (Nat.Partition (r+1)) =
    Fintype.card (Nat.Partition r) + Fintype.card {p : Nat.Partition (r+1) // ¬f p}
  omega

theorem partitionCount_mono (r : ℕ) :
    Fintype.card (Nat.Partition r) ≤ Fintype.card (Nat.Partition (r+1)) := by
  rw [count_without_one]
  omega

end PartitionRows

/-!
The reflected polynomial identities and boundary comparison through
`upper_coeff` are adapted from @sunidhiashtekar's Lean proof in
https://github.com/lefttosolve2/open-math-agents/pull/225466
(commit 2cdaa54505e72cbb6baff1a53ccc6e8856d2803c).
-/

namespace PartitionTuranConv

open Finset OMA.S_mo_479342

private theorem first_column (a k : ℕ) :
    pnk (a+k) k = ((univ : Finset (Nat.Partition a)).filter (fun p => p.parts.card ≤ k)).card :=
  PartitionRows.first_column a k

private theorem parts_bound {a : ℕ} (p : Nat.Partition a) : p.parts.card ≤ a :=
  PartitionRows.parts_bound p

open Polynomial

private theorem entry (m i : ℕ) : (pPoly m).coeff i =
    if i < m then (pnk m (i+1) : ℤ) else 0 := by
  classical
  rw [pPoly,finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  split_ifs with h
  · rw [sum_eq_single (i+1)]
    · simp
    · intro b hb hn
      have hb1 := (mem_Icc.mp hb).1
      exact if_neg (by omega)
    · intro hnot
      exact (hnot (mem_Icc.mpr ⟨by omega,by omega⟩)).elim
  · refine sum_eq_zero fun b hb => if_neg ?_
    obtain ⟨h1,h2⟩ := mem_Icc.mp hb
    omega

private theorem deg (m : ℕ) : (pPoly m).natDegree ≤ m-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [entry,if_neg (by omega)]

private theorem rev_entry (m a : ℕ) (hm : 0 < m) :
    ((pPoly m).reflect (m-1)).coeff a =
      (((univ : Finset (Nat.Partition a)).filter (fun p => p.parts.card+a ≤ m)).card : ℤ) := by
  classical
  rw [coeff_reflect,entry]
  by_cases h : a ≤ m-1
  · rw [revAt_le h,if_pos (by omega),show m-1-a+1=m-a by omega]
    have hrow := first_column a (m-a)
    rw [show a+(m-a)=m by omega] at hrow
    rw [hrow]
    congr 2
    ext p
    simp only [mem_filter,mem_univ,true_and]
    omega
  · rw [revAt_eq_self_of_lt (by omega),if_neg (by omega)]
    suffices empty : (univ : Finset (Nat.Partition a)).filter (fun p => p.parts.card+a ≤ m) = ∅ by
      simp [empty]
    apply filter_eq_empty_iff.mpr
    intro p _ hp
    have z : p.parts.card = 0 := by omega
    have empty := Multiset.card_eq_zero.mp z
    have := p.parts_sum
    rw [empty,Multiset.sum_zero] at this
    omega

private theorem layer_diff (m a : ℕ) (hm : 0 < m) :
    (((univ : Finset (Nat.Partition a)).filter (fun p => p.parts.card+a ≤ m)).card : ℤ) -
      (((univ : Finset (Nat.Partition a)).filter (fun p => p.parts.card+a ≤ m-1)).card : ℤ) =
      (((univ : Finset (Nat.Partition a)).filter (fun p => p.parts.card+a = m)).card : ℤ) := by
  classical
  let L := (univ : Finset (Nat.Partition a)).filter (fun p => p.parts.card+a ≤ m-1)
  let T := (univ : Finset (Nat.Partition a)).filter (fun p => p.parts.card+a = m)
  have he : L ∪ T = (univ : Finset (Nat.Partition a)).filter (fun p => p.parts.card+a ≤ m) := by
    ext p; simp [L,T]; omega
  have hd : Disjoint L T := disjoint_left.mpr (by
    intro p h1 h2
    have := (mem_filter.mp h1).2
    have := (mem_filter.mp h2).2
    omega)
  have h := card_union_of_disjoint hd
  rw [he] at h
  dsimp [L,T] at h
  omega

/-- On a sufficiently low pair of defect indices, a nonempty boundary on one
factor makes the other factor an unrestricted partition count. -/
private theorem unrestrict (m b a : ℕ) (hpar : 2*a ≤ m ∨
    ((univ : Finset (Nat.Partition b)).filter (fun p => p.parts.card+b = m)).card = 0) :
    (((univ : Finset (Nat.Partition a)).filter (fun p => p.parts.card+a ≤ m)).card : ℤ) *
      (((univ : Finset (Nat.Partition b)).filter (fun p => p.parts.card+b = m)).card : ℤ) =
    (Fintype.card (Nat.Partition a) : ℤ) *
      (((univ : Finset (Nat.Partition b)).filter (fun p => p.parts.card+b = m)).card : ℤ) := by
  classical
  rcases hpar with small|zero
  · rw [filter_true_of_mem (fun p _ => by have := parts_bound p; omega),card_univ]
  · simp [zero]

/-- Exact signed boundary formula for all upper-half coefficients. -/
theorem upper_coeff (n d : ℕ) (hn : 1 ≤ n) (hd : d ≤ 2*n) :
    (pPoly (2*n)^2-pPoly (2*n-1)*pPoly (2*n+1)).coeff (4*n-2-d) =
    (∑ x ∈ Finset.HasAntidiagonal.antidiagonal d, (Fintype.card (Nat.Partition x.1) : ℤ) *
      ((((univ : Finset (Nat.Partition x.2)).filter (fun p => p.parts.card+x.2=2*n)).card : ℤ) -
       (((univ : Finset (Nat.Partition x.2)).filter (fun p => p.parts.card+x.2=2*n+1)).card : ℤ))) := by
  classical
  let Q := fun m : ℕ => (pPoly m).reflect (m-1)
  have hm : (2*n-1)-1 + ((2*n+1)-1) = 4*n-2 := by omega
  have he : (2*n-1)+(2*n-1)=4*n-2 := by omega
  have bal : reflect (4*n-2) (pPoly (2*n)^2) = Q (2*n)*Q (2*n) := by
    rw [sq,←he]
    exact reflect_mul _ _ (deg _) (deg _)
  have mix : reflect (4*n-2) (pPoly (2*n-1)*pPoly (2*n+1)) = Q (2*n-1)*Q (2*n+1) := by
    rw [←hm]
    exact reflect_mul _ _ (deg _) (deg _)
  rw [←revAt_le (N := 4*n-2) (i := d) (by omega), ←coeff_reflect,reflect_sub,bal,mix]
  have alg : Q (2*n)*Q (2*n)-Q (2*n-1)*Q (2*n+1) =
      Q (2*n)*(Q (2*n)-Q (2*n-1)) - Q (2*n-1)*(Q (2*n+1)-Q (2*n)) := by ring
  rw [alg,coeff_sub,coeff_mul,coeff_mul,←sum_sub_distrib]
  apply sum_congr rfl
  intro x hx
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  simp only [Q,coeff_sub, rev_entry _ _ (show 0<2*n by omega),
    rev_entry _ _ (show 0<2*n-1 by omega),rev_entry _ _ (show 0<2*n+1 by omega)]
  have next := layer_diff (2*n+1) x.2 (by omega)
  simp only [Nat.add_sub_cancel] at next
  rw [layer_diff _ _ (by omega),next,mul_sub]
  congr 1
  · apply unrestrict
    by_cases bound : 2*x.1 ≤ 2*n
    · exact Or.inl bound
    · right
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro p _ hp
      have := parts_bound p
      omega
  · by_cases bound : 2*x.1 ≤ 2*n-1
    · rw [filter_true_of_mem (fun p _ => by have h := parts_bound p; omega),card_univ]
    · have zero : ((univ : Finset (Nat.Partition x.2)).filter
          (fun p => p.parts.card+x.2=2*n+1)).card = 0 := by
        apply card_eq_zero.mpr
        apply filter_eq_empty_iff.mpr
        intro p _ hp
        have := parts_bound p
        omega
      simp [zero]

private theorem layer_eq_pnk (h m : ℕ) (hm : h ≤ m) :
    ((univ : Finset (Nat.Partition h)).filter (fun p => p.parts.card + h = m)).card =
      pnk h (m-h) := by
  unfold pnk
  congr 1
  ext p
  simp only [mem_filter, mem_univ, true_and]
  omega

/-- The upper coefficient expressed with ordinary and exact-length partitions. -/
theorem upper_convolution (n d : ℕ) (hn : 1 ≤ n) (hd : d ≤ 2*n-1) :
    (pPoly (2*n)^2-pPoly (2*n-1)*pPoly (2*n+1)).coeff (4*n-2-d) =
      ∑ h ∈ range (d+1), (Fintype.card (Nat.Partition (d-h)) : ℤ) *
        ((pnk h (2*n-h) : ℤ) - (pnk h (2*n+1-h) : ℤ)) := by
  classical
  rw [upper_coeff n d hn (by omega), Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  let f (h : ℕ) : ℤ := (Fintype.card (Nat.Partition (d-h)) : ℤ) *
    ((pnk h (2*n-h) : ℤ) - (pnk h (2*n+1-h) : ℤ))
  change _ = ∑ h ∈ range (d+1), f h
  rw [← Finset.sum_range_reflect f (d+1)]
  apply sum_congr rfl
  intro h hh
  have hk : h ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hh)
  dsimp [f]
  rw [layer_eq_pnk _ _ (by omega), layer_eq_pnk _ _ (by omega),
    show d-(d-h) = h by omega]

end PartitionTuranConv

namespace PartitionTuranDefect

open Finset OMA.S_mo_479342 PartitionRows PartitionTuranConv

private theorem exact_zero (h k : ℕ) (hk : h < k) : pnk h k = 0 := by
  unfold pnk
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro p _ he
  exact (Nat.not_lt_of_ge (he ▸ PartitionRows.parts_bound p)) hk

private theorem exact_to_atMost (s k : ℕ) (hk : k ≤ s) :
    pnk s k =
      ((univ : Finset (Nat.Partition (s-k))).filter (fun p => p.parts.card ≤ k)).card := by
  simpa only [Nat.sub_add_cancel hk] using PartitionRows.first_column (s-k) k

private theorem rowDiff_before (n h : ℕ) (hh : h < n) :
    (pnk h (2*n-h) : ℤ) - pnk h (2*n+1-h) = 0 := by
  simp [exact_zero h (2*n-h) (by omega), exact_zero h (2*n+1-h) (by omega)]

private theorem rowDiff_after (n r : ℕ) (hr : r ≤ n) :
    (pnk (n+r) (2*n-(n+r)) : ℤ) - pnk (n+r) (2*n+1-(n+r)) =
      if r = 0 then (1 : ℤ) else
        (((univ : Finset (Nat.Partition (2*r))).filter (fun p => p.parts.card ≤ n-r)).card : ℤ) -
        (((univ : Finset (Nat.Partition (2*r-1))).filter (fun p => p.parts.card ≤ n-r+1)).card : ℤ) := by
  by_cases hz : r = 0
  · subst r
    have hu : ((univ : Finset (Nat.Partition 0)).filter (fun p => p.parts.card ≤ n)).card =
        Fintype.card (Nat.Partition 0) := PartitionRows.unrestricted 0 n (by omega)
    simp only [if_true, Nat.add_zero]
    rw [show 2*n-n = n by omega, exact_zero n (2*n+1-n) (by omega),
      exact_to_atMost n n le_rfl, Nat.sub_self, hu]
    simp
  · rw [if_neg hz, exact_to_atMost (n+r) _ (by omega),
      exact_to_atMost (n+r) _ (by omega), show n+r-(2*n-(n+r)) = 2*r by omega,
      show n+r-(2*n+1-(n+r)) = 2*r-1 by omega,
      show 2*n-(n+r) = n-r by omega, show 2*n+1-(n+r) = n-r+1 by omega]

theorem upper_zero (n d : ℕ) (hn : 1 ≤ n) (hd : d < n) :
    (pPoly (2*n)^2-pPoly (2*n-1)*pPoly (2*n+1)).coeff (4*n-2-d) = 0 := by
  rw [upper_convolution n d hn (by omega)]
  apply sum_eq_zero
  intro h hh
  have hle := mem_range.mp hh
  exact mul_eq_zero_of_right _ (rowDiff_before n h (by omega))

/-- The zero summand contributes the ordinary partition count of j. -/
theorem upper_reindex (n j : ℕ) (hn : 1 ≤ n) (hj : j ≤ n-1) :
    (pPoly (2*n)^2-pPoly (2*n-1)*pPoly (2*n+1)).coeff (4*n-2-(n+j)) =
      ∑ r ∈ range (j+1), (Fintype.card (Nat.Partition (j-r)) : ℤ) *
        (if r = 0 then (1 : ℤ) else
          (((univ : Finset (Nat.Partition (2*r))).filter (fun p => p.parts.card ≤ n-r)).card : ℤ) -
          (((univ : Finset (Nat.Partition (2*r-1))).filter (fun p => p.parts.card ≤ n-r+1)).card : ℤ)) := by
  rw [upper_convolution n (n+j) hn (by omega)]
  let f (h : ℕ) : ℤ := (Fintype.card (Nat.Partition (n+j-h)) : ℤ) *
    ((pnk h (2*n-h) : ℤ) - pnk h (2*n+1-h))
  change ∑ h ∈ range (n+j+1), f h = _
  rw [Nat.add_assoc, Finset.sum_range_add]
  have h0 : ∑ h ∈ range n, f h = 0 := by
    apply sum_eq_zero
    intro h hh
    simp [f, rowDiff_before n h (mem_range.mp hh)]
  rw [h0, zero_add]
  apply sum_congr rfl
  intro r hr
  have hle := mem_range.mp hr
  simp only [f, rowDiff_after n r (by omega), Nat.add_sub_add_left]

end PartitionTuranDefect

namespace PartitionInterior

open Finset PartitionRows

/-- In the range where the part cap is at least half the even weight, each
signed bracket in the reflected coefficient is nonnegative. -/
theorem restricted_even_ge_previous (r K : ℕ) (hr : 0 < r) (hK : r ≤ K) :
    ((univ : Finset (Nat.Partition (2*r-1))).filter (fun a => a.parts.card ≤ K+1)).card ≤
    ((univ : Finset (Nat.Partition (2*r))).filter (fun a => a.parts.card ≤ K)).card := by
  let partAtMost (t k : ℕ) := ((univ : Finset (Nat.Partition t)).filter (fun a => a.parts.card ≤ k)).card
  change partAtMost (2*r-1) (K+1) ≤ partAtMost (2*r) K
  have unrestrictedLocal (t k : ℕ) (h : t ≤ k) :
      partAtMost t k = Fintype.card (Nat.Partition t) := PartitionRows.unrestricted t k h
  have adjacentLocal (t k : ℕ) (h : 0 < k) :
      partAtMost t k = partAtMost t (k-1) + OMA.S_mo_479342.pnk t k :=
    PartitionRows.adjacent_layers t k h
  let total (n : ℕ) := Fintype.card (Nat.Partition n)
  let noOneSet (n k : ℕ) : Finset (Nat.Partition n) :=
    univ.filter (fun p => p.parts.card ≤ k ∧ 1 ∉ p.parts)
  let push {n : ℕ} (a : ℕ) (ha : 0 < a) (p : Nat.Partition n) :
      Nat.Partition (n+a) :=
    ⟨a ::ₘ p.parts, by intro x hx; rcases Multiset.mem_cons.mp hx with rfl|h
                       · exact ha
                       · exact p.parts_pos h,
     by simp [p.parts_sum, Nat.add_comm]⟩
  have push_inj {n a : ℕ} (ha : 0 < a) :
      Function.Injective (push (n:=n) a ha) := by
    intro p q h
    apply Nat.Partition.ext
    exact (Multiset.cons_inj_right a).mp (congrArg Nat.Partition.parts h)
  have split_one (n k : ℕ) :
      partAtMost (n+1) (k+1) = partAtMost n k + (noOneSet (n+1) (k+1)).card := by
    classical
    let A := (univ : Finset (Nat.Partition (n+1))).filter (fun p => p.parts.card ≤ k+1)
    let B := (univ : Finset (Nat.Partition n)).filter (fun p => p.parts.card ≤ k)
    have hb : B.card = (A.filter (fun p => 1 ∈ p.parts)).card := by
      apply card_bij (fun p _ => push 1 (by decide) p)
      · intro p hp
        have hk := (mem_filter.mp hp).2
        simp [A, push, hk]
      · exact fun _ _ _ _ e => push_inj (by decide : 0 < 1) e
      · intro q hq
        obtain ⟨hq',ho⟩ := mem_filter.mp hq
        have hk := (mem_filter.mp hq').2
        have he := Multiset.cons_erase ho
        have hsum := congrArg Multiset.sum he
        simp only [Multiset.sum_cons, q.parts_sum] at hsum
        let p : Nat.Partition n :=
          ⟨q.parts.erase 1, fun hx => q.parts_pos (Multiset.mem_of_mem_erase hx), by omega⟩
        refine ⟨p, mem_filter.mpr ⟨mem_univ _, ?_⟩, Nat.Partition.ext he⟩
        have hc := congrArg Multiset.card he
        simp only [Multiset.card_cons] at hc
        change (q.parts.erase 1).card ≤ k
        omega
    have h := card_filter_add_card_filter_not (s:=A) (fun p => 1 ∈ p.parts)
    have he : A.filter (fun p => 1 ∉ p.parts) = noOneSet (n+1) (k+1) := by
      ext p; simp [A, noOneSet]
    rw [←hb, he] at h
    exact h.symm
  have total_mono : Monotone total := by
    apply monotone_nat_of_le_succ
    intro n
    exact Fintype.card_le_of_injective (push 1 (by decide)) (push_inj (by decide : 0 < 1))
  have size_of_no_ones (s : Multiset ℕ)
      (hs : ∀ x ∈ s, 2 ≤ x) : 2*s.card ≤ s.sum := by
    induction s using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      have ha := hs a (Multiset.mem_cons_self _ _)
      have ht := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
      simp only [Multiset.card_cons, Multiset.sum_cons]
      omega
  let noOne (n : ℕ) := (noOneSet n n).card
  have large_cap (n k : ℕ) (h : n ≤ 2*k) :
      (noOneSet n k).card = noOne n := by
    unfold noOne
    congr 1
    ext p
    simp only [noOneSet, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨_,ho⟩ => ⟨parts_bound p,ho⟩,?_⟩
    rintro ⟨_,ho⟩
    have ht := size_of_no_ones p.parts (by
      intro x hx
      have hpos := p.parts_pos hx
      have : x ≠ 1 := fun he => ho (he ▸ hx)
      omega)
    rw [p.parts_sum] at ht
    exact ⟨by omega, ho⟩
  have total_step (n : ℕ) : total (n+1) = total n + noOne (n+1) := by
    simpa [unrestrictedLocal _ _ le_rfl, noOne, total] using split_one n n
  have two_more (n : ℕ) : noOne n ≤ noOne (n+2) := by
    apply card_le_card_of_injOn (push 2 (by decide))
    · intro p hp
      obtain ⟨hk,ho⟩ := (mem_filter.mp hp).2
      apply mem_filter.mpr
      refine ⟨mem_univ _, parts_bound _, ?_⟩
      simpa [push] using ho
    · exact (push_inj (by decide : 0 < 2)).injOn
  have double_sum (s : Multiset ℕ) :
      (s.map (fun x => 2*x)).sum = 2*s.sum := by
    induction s using Multiset.induction with
    | empty => simp
    | cons x s ih => simp [ih, Nat.mul_add]
  let evenParts {n t : ℕ} (tag : Multiset ℕ) (hpos : ∀ x ∈ tag, 0 < x)
      (hs : tag.sum + 2*n = t) (p : Nat.Partition n) : Nat.Partition t :=
    ⟨tag + p.parts.map (fun x => 2*x), by
      intro x hx
      rcases Multiset.mem_add.mp hx with h|h
      · exact hpos _ h
      · obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp h
        have := p.parts_pos hz
        omega,
     by simp [double_sum, p.parts_sum, hs]⟩
  have evenParts_inj {n t : ℕ} (tag : Multiset ℕ) hpos hs :
      Function.Injective (evenParts (n:=n) (t:=t) tag hpos hs) := by
    intro p q h
    apply Nat.Partition.ext
    exact Multiset.map_injective (f := fun x : ℕ => 2*x) (by intro a b e; dsimp at e; omega)
      (add_left_cancel (congrArg Nat.Partition.parts h))
  have evenParts_mem {n t : ℕ} (tag : Multiset ℕ) hpos hs (ho : 1 ∉ tag)
      (p : Nat.Partition n) : evenParts (t:=t) tag hpos hs p ∈ noOneSet t t := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, parts_bound _, ?_⟩
    intro h
    rcases Multiset.mem_add.mp h with h|h
    · exact ho h
    · obtain ⟨x,_,he⟩ := Multiset.mem_map.mp h
      omega
  have even_lower (k : ℕ) : total (k+3) + total k ≤ noOne (2*(k+3)) := by
    classical
    let f := evenParts (n:=k+3) (t:=2*(k+3)) 0 (by simp) (by simp)
    let tag : Multiset ℕ := 3 ::ₘ 3 ::ₘ 0
    let g := evenParts (n:=k) (t:=2*(k+3)) tag (by simp [tag]) (by simp [tag]; omega)
    let A := (univ : Finset (Nat.Partition (k+3))).image f
    let B := (univ : Finset (Nat.Partition k)).image g
    have ha : A.card = total (k+3) := by
      rw [Finset.card_image_of_injective _ (evenParts_inj 0 (by simp) (by simp))]
      exact card_univ
    have hb : B.card = total k := by
      rw [Finset.card_image_of_injective _ (evenParts_inj tag (by simp [tag]) (by simp [tag]; omega))]
      exact card_univ
    have hd : Disjoint A B := by
      apply disjoint_left.mpr
      intro p hA hB
      obtain ⟨x,_,rfl⟩ := mem_image.mp hA
      obtain ⟨y,_,hy⟩ := mem_image.mp hB
      have hm : 3 ∈ (g y).parts := by simp [g,evenParts,tag]
      rw [hy] at hm
      change 3 ∈ 0 + x.parts.map (fun z => 2*z) at hm
      rw [zero_add] at hm
      obtain ⟨z,_,hz⟩ := Multiset.mem_map.mp hm
      omega
    rw [←ha, ←hb, ←card_union_of_disjoint hd]
    apply card_le_card
    intro p hp
    rcases mem_union.mp hp with h|h
    · obtain ⟨x,_,rfl⟩ := mem_image.mp h
      exact evenParts_mem 0 (by simp) (by simp) (by simp) x
    · obtain ⟨x,_,rfl⟩ := mem_image.mp h
      exact evenParts_mem tag (by simp [tag]) (by simp [tag]; omega) (by simp [tag]) x
  have even_alone (r : ℕ) : total r ≤ noOne (2*r) := by
    classical
    let f := evenParts (n:=r) (t:=2*r) 0 (by simp) (by simp)
    change Fintype.card _ ≤ _
    rw [← card_univ]
    exact card_le_card_of_injOn f (fun p _ => evenParts_mem 0 (by simp) (by simp) (by simp) p)
      (evenParts_inj 0 (by simp) (by simp)).injOn
  have noOne_zero : noOne 0 = total 0 := by
    have he : noOneSet 0 0 = univ := by
      ext p
      simp only [noOneSet, mem_filter, mem_univ, true_and, iff_true]
      exact ⟨parts_bound p, fun h => by have := p.le_of_mem_parts h; omega⟩
    simp [noOne, he, total]
  have interior_capacity (r : ℕ) (hr : 2 ≤ r) :
      total (r-1) + total (r-2) ≤ noOne (2*r) := by
    rcases eq_or_lt_of_le hr with rfl | h
    · have h₁ := total_step 1
      have h₂ := two_more 0
      rw [noOne_zero] at h₂
      have h₃ := even_alone 2
      norm_num at h₁ h₂ h₃ ⊢
      omega
    · let k := r-3
      have he : r = k+3 := by dsimp [k]; omega
      rw [he]
      have h₁ := total_step (k+2)
      have h₂ := total_step k
      have h₃ := two_more (k+1)
      have h₄ := even_lower k
      rw [show k+2+1 = k+3 by omega] at h₁
      rw [show k+1+2 = k+3 by omega] at h₃
      rw [show k+3-1 = k+2 by omega, show k+3-2 = k+1 by omega]
      omega
  have exact_zero {n k : ℕ} (h : n < k) : OMA.S_mo_479342.pnk n k = 0 := by
    unfold OMA.S_mo_479342.pnk
    rw [filter_eq_empty_iff.mpr, card_empty]
    intro p _ hp
    have := parts_bound p
    omega
  have exact_le_complement (n k : ℕ) : OMA.S_mo_479342.pnk n k ≤ total (n-k) := by
    rcases le_or_gt k n with h|h
    · have he := first_column_at_defect n (n-k) (Nat.sub_le _ _)
      rw [show n-(n-k)=k by omega] at he
      rw [he]
      exact (card_le_card (filter_subset _ _)).trans_eq card_univ
    · simp [exact_zero h]
  have hk : 0 < K := by omega
  have hsplit := split_one (2*r-1) (K-1)
  rw [show 2*r-1+1 = 2*r by omega, show K-1+1 = K by omega,
    large_cap _ _ (by omega)] at hsplit
  have h₁ := adjacentLocal (2*r-1) (K+1) (by omega)
  have h₂ := adjacentLocal (2*r-1) K hk
  rw [Nat.add_sub_cancel] at h₁
  have h₃ := (exact_le_complement (2*r-1) K).trans
    (total_mono (show 2*r-1-K ≤ r-1 by omega))
  by_cases h : r=1
  · subst r
    have he : OMA.S_mo_479342.pnk (2*1-1) (K+1) = 0 := exact_zero (by omega)
    have hf := two_more 0
    rw [noOne_zero] at hf
    norm_num at hsplit h₁ h₂ h₃ he hf ⊢
    omega
  · have h₄ := (exact_le_complement (2*r-1) (K+1)).trans
      (total_mono (show 2*r-1-(K+1) ≤ r-2 by omega))
    have h₅ := interior_capacity r (by omega)
    omega

end PartitionInterior

namespace PartitionEnvelope

open Finset PartitionRows

theorem atMost_le_total (t k : ℕ) : (fun t k : ℕ => ((Finset.univ : Finset (Nat.Partition t)).filter (fun p => p.parts.card ≤ k)).card) t k ≤ (fun t : ℕ => Fintype.card (Nat.Partition t)) t := by
  dsimp only
  simpa using (Finset.card_filter_le (univ : Finset (Nat.Partition t))
    (fun p => p.parts.card ≤ k))

private theorem zero_cap {t : ℕ} (ht : 0 < t) : (fun t k : ℕ => ((Finset.univ : Finset (Nat.Partition t)).filter (fun p => p.parts.card ≤ k)).card) t 0 = 0 := by
  dsimp only
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro p _ hp
  have he : p.parts = 0 := Multiset.card_eq_zero.mp (by omega)
  have hs := p.parts_sum
  rw [he, Multiset.sum_zero] at hs
  omega

theorem atMost_recurrence (t k : ℕ) (hk : 0 < k) (hkt : k ≤ t) :
    (fun t k : ℕ => ((Finset.univ : Finset (Nat.Partition t)).filter (fun p => p.parts.card ≤ k)).card) t k = (fun t k : ℕ => ((Finset.univ : Finset (Nat.Partition t)).filter (fun p => p.parts.card ≤ k)).card) t (k-1) + (fun t k : ℕ => ((Finset.univ : Finset (Nat.Partition t)).filter (fun p => p.parts.card ≤ k)).card) (t-k) k := by
  have h := adjacent_first_column t k hk hkt
  omega

/-- Increasing the sum by one preserves at least as many partitions under a
positive cap on the number of parts. -/
theorem atMost_succ_height (t k : ℕ) (hk : 0 < k) :
    (fun t k : ℕ => ((Finset.univ : Finset (Nat.Partition t)).filter (fun p => p.parts.card ≤ k)).card) t k ≤ (fun t k : ℕ => ((Finset.univ : Finset (Nat.Partition t)).filter (fun p => p.parts.card ≤ k)).card) (t+1) k := by
  induction k generalizing t with
  | zero => omega
  | succ k ihk =>
    induction t using Nat.strong_induction_on with
    | h t iht =>
      by_cases small : t < k+1
      · rw [unrestricted t _ (by omega), unrestricted (t+1) _ (by omega)]
        exact partitionCount_mono t
      · rw [atMost_recurrence t (k+1) (by omega) (by omega),
            atMost_recurrence (t+1) (k+1) (by omega) (by omega)]
        apply Nat.add_le_add
        · simp only [Nat.add_sub_cancel] 
          by_cases hzero : k = 0
          · subst k
            have h0 := zero_cap (by omega : 0 < t)
            have h1 := zero_cap (by omega : 0 < t+1)
            dsimp only at h0 h1
            omega
          · exact ihk t (by omega)
        · have e : t+1-(k+1) = t-(k+1)+1 := by omega
          rw [e]
          exact iht _ (by omega)

private theorem all_le_restricted_add (k d : ℕ) :
    (fun t : ℕ => Fintype.card (Nat.Partition t)) (k+d) ≤ (fun t k : ℕ => ((Finset.univ : Finset (Nat.Partition t)).filter (fun p => p.parts.card ≤ k)).card) (k+d) k + ∑ v ∈ range d, (fun t : ℕ => Fintype.card (Nat.Partition t)) v := by
  induction d generalizing k with
  | zero => simp [unrestricted]
  | succ d ih =>
    have h := ih (k+1)
    have hrow := atMost_recurrence (k+(d+1)) (k+1) (by omega) (by omega)
    have head := atMost_le_total d (k+1)
    rw [show k+1+d = k+(d+1) by omega] at h
    rw [show k+(d+1)-(k+1) = d by omega, Nat.add_sub_cancel] at hrow
    rw [sum_range_succ]
    dsimp only at h hrow head ⊢
    omega

/-- Bound excluded partitions by removing their first column and summing over
the possible lengths, with a separate unrestricted count at each length. -/
theorem excluded_le (t k : ℕ) :
    (fun t : ℕ => Fintype.card (Nat.Partition t)) t - (fun t k : ℕ => ((Finset.univ : Finset (Nat.Partition t)).filter (fun p => p.parts.card ≤ k)).card) t k ≤ ∑ v ∈ range (t-k), (fun t : ℕ => Fintype.card (Nat.Partition t)) v := by
  by_cases hkt : k ≤ t
  · have h := all_le_restricted_add k (t-k)
    rw [Nat.add_sub_of_le hkt] at h
    omega
  · rw [unrestricted t k (by omega)]
    simp

theorem gap_ge_neg_partition (r k : ℕ) (hr : 0 < r) :
    -(if k+1 ≤ 2*r-1 then ((fun t : ℕ => Fintype.card (Nat.Partition t)) (2*r-k-2) : ℤ) else 0) ≤ (fun r k : ℕ => ((fun t k : ℕ => ((Finset.univ : Finset (Nat.Partition t)).filter (fun p => p.parts.card ≤ k)).card) (2*r) k : ℤ) - (fun t k : ℕ => ((Finset.univ : Finset (Nat.Partition t)).filter (fun p => p.parts.card ≤ k)).card) (2*r-1) (k+1)) r k := by
  let t := 2*r-1
  have et : 2*r = t+1 := by dsimp [t]; omega
  have h : (fun t k : ℕ => ((Finset.univ : Finset (Nat.Partition t)).filter (fun p => p.parts.card ≤ k)).card) t k ≤ (fun t k : ℕ => ((Finset.univ : Finset (Nat.Partition t)).filter (fun p => p.parts.card ≤ k)).card) (t+1) k := by
    by_cases hk : 0 < k
    · exact atMost_succ_height t k hk
    · obtain rfl : k = 0 := by omega
      rw [zero_cap (by dsimp [t]; omega : 0 < t), zero_cap (by omega : 0 < t+1)]
  dsimp only
  change -(if k+1 ≤ t then ((fun t : ℕ => Fintype.card (Nat.Partition t)) (2*r-k-2) : ℤ) else 0) ≤
    ((fun t k : ℕ => ((Finset.univ : Finset (Nat.Partition t)).filter (fun p => p.parts.card ≤ k)).card) (2*r) k : ℤ) - (fun t k : ℕ => ((Finset.univ : Finset (Nat.Partition t)).filter (fun p => p.parts.card ≤ k)).card) t (k+1)
  rw [et]
  by_cases hkt : k+1 ≤ t
  · rw [if_pos hkt]
    have hh := atMost_recurrence t (k+1) (by omega) hkt
    have b := atMost_le_total (t-(k+1)) (k+1)
    rw [Nat.add_sub_cancel] at hh
    rw [show t+1-k-2 = t-(k+1) by omega]
    omega
  · rw [if_neg hkt]
    rw [unrestricted t k (by omega), unrestricted t (k+1) (by omega)] at *
    omega

theorem gap_ge_total_difference (r k : ℕ) :
    ((fun t : ℕ => Fintype.card (Nat.Partition t)) (2*r) : ℤ) - (fun t : ℕ => Fintype.card (Nat.Partition t)) (2*r-1) - (∑ v ∈ range (2*r-k), ((fun t : ℕ => Fintype.card (Nat.Partition t)) v : ℤ)) ≤ (fun r k : ℕ => ((fun t k : ℕ => ((Finset.univ : Finset (Nat.Partition t)).filter (fun p => p.parts.card ≤ k)).card) (2*r) k : ℤ) - (fun t k : ℕ => ((Finset.univ : Finset (Nat.Partition t)).filter (fun p => p.parts.card ≤ k)).card) (2*r-1) (k+1)) r k := by
  have h := excluded_le (2*r) k
  have hpos := atMost_le_total (2*r-1) (k+1)
  have hsum : (∑ v ∈ range (2*r-k), ((fun t : ℕ => Fintype.card (Nat.Partition t)) v : ℤ)) =
      ((∑ v ∈ range (2*r-k), (fun t : ℕ => Fintype.card (Nat.Partition t)) v : ℕ) : ℤ) := by simp
  dsimp only
  rw [hsum]
  dsimp only at h hpos ⊢
  omega

theorem uniform_gap_lower (n j r : ℕ) (hr : 0 < r) (hrj : r ≤ j) (hjn : j < n) :
    max (if j+3 ≤ 3*r then -((fun t : ℕ => Fintype.card (Nat.Partition t)) (3*r-(j+3)) : ℤ) else 0)
      (((fun t : ℕ => Fintype.card (Nat.Partition t)) (2*r) : ℤ) - (fun t : ℕ => Fintype.card (Nat.Partition t)) (2*r-1) - ∑ v ∈ range (3*r-(j+1)), ((fun t : ℕ => Fintype.card (Nat.Partition t)) v : ℤ))
      ≤ (fun r k : ℕ => ((fun t k : ℕ => ((Finset.univ : Finset (Nat.Partition t)).filter (fun p => p.parts.card ≤ k)).card) (2*r) k : ℤ) - (fun t k : ℕ => ((Finset.univ : Finset (Nat.Partition t)).filter (fun p => p.parts.card ≤ k)).card) (2*r-1) (k+1)) r (n-r) := by
  apply max_le
  · apply le_trans _ (gap_ge_neg_partition r (n-r) hr)
    by_cases active : n-r+1 ≤ 2*r-1
    · rw [if_pos active, if_pos (by omega : j+3 ≤ 3*r)]
      have mono : Monotone (fun t : ℕ => Fintype.card (Nat.Partition t)) := monotone_nat_of_le_succ partitionCount_mono
      have h := mono (show 2*r-(n-r)-2 ≤ 3*r-(j+3) by omega)
      exact neg_le_neg (by exact_mod_cast h)
    · rw [if_neg active]
      split_ifs <;> simp
  · apply le_trans _ (gap_ge_total_difference r (n-r))
    apply sub_le_sub_left
    apply sum_le_sum_of_subset_of_nonneg
    · apply Finset.range_mono
      omega
    · intro i _ _
      positivity

end PartitionEnvelope

namespace OMA.R_mo_479342_R1_H2_R1

open Finset OMA.S_mo_479342

/-- Exact bounded checks for the rows strictly between j and 2j, with j at most 170. -/
def H1 : Prop :=
  let F (t k : ℕ) : ℤ := ((univ : Finset (Nat.Partition t)).filter (fun a => a.parts.card ≤ k)).card
  ∀ j n : ℕ, j ≤ 170 → j < n → n < 2*j →
    0 ≤ ∑ r ∈ range (j+1), (Fintype.card (Nat.Partition (j-r)) : ℤ) *
      (if r = 0 then 1 else F (2*r) (n-r) - F (2*r-1) (n-r+1))

/-- A scalar estimate in ordinary partition numbers, independent of the row n. -/
def H2 : Prop :=
  let p (t : ℕ) : ℤ := Fintype.card (Nat.Partition t)
  ∀ j : ℕ, 171 ≤ j →
    0 ≤ ∑ r ∈ range (j+1), p (j-r) * (if r = 0 then 1 else
      max (if j+3 ≤ 3*r then -p (3*r-(j+3)) else 0)
        (p (2*r) - p (2*r-1) - ∑ v ∈ range (3*r-(j+1)), p v))

theorem main : H1 → H2 → OMA.R_mo_479342_R1.H2 := by
  intro small large n i hn hi hi'
  let d := 4*n-2-i
  have he : 4*n-2-d = i := by dsimp [d]; omega
  by_cases hd : d < n
  · rw [← he, PartitionTuranDefect.upper_zero n d (by omega) hd]
  let j := d-n
  have hj : j < n := by dsimp [j,d] at *; omega
  have he' : 4*n-2-(n+j) = i := by dsimp [j,d] at *; omega
  rw [← he', PartitionTuranDefect.upper_reindex n j (by omega) (by omega)]
  by_cases hin : 2*j ≤ n
  · apply Finset.sum_nonneg
    intro r hr
    have hrj := mem_range.mp hr
    apply mul_nonneg (by positivity)
    split_ifs with h
    · norm_num
    · apply sub_nonneg.mpr
      exact_mod_cast PartitionInterior.restricted_even_ge_previous r (n-r) (by omega) (by omega)
  by_cases hs : j ≤ 170
  · exact small j n hs hj (by omega)
  apply (large j (by omega)).trans
  apply Finset.sum_le_sum
  intro r hr
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases hz : r = 0
  · simp [hz]
  · simp only [if_neg hz]
    exact PartitionEnvelope.uniform_gap_lower n j r (by omega) (by have := mem_range.mp hr; omega) hj

end OMA.R_mo_479342_R1_H2_R1
