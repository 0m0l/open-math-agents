import OMAReductions.R_mo_479342_R1

-- Reduction mo-479342.R1.H1.R1 of mo-479342.R1.H1
-- Credit: @wanghaozong88
-- Credit: @sunidhiashtekar (reflected rows, first-column bijection)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/225466
-- Uses: #1803833 (@sunidhiashtekar), the signed correction cited in the low-degree derivation.

/-!
The first two positive degrees are resolved using partitions with at most three
parts. The remaining degrees split into a band counted down from degree 2n−2
and an exact inequality between two convolutions of restricted partition counts.
The latter identity follows by reflecting the three rows around their respective
maximum degrees and subtracting adjacent layers.
-/

namespace PartitionLowerReductionRows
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
        rw [←he,show (x-1).succ = x by omega]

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
    by_cases z : x = 0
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

end PartitionLowerReductionRows

namespace PartitionLowerReductionEnvelope

open Finset PartitionLowerReductionRows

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

end PartitionLowerReductionEnvelope

namespace PartitionLowerReduction
open Finset Polynomial OMA.S_mo_479342

private theorem small_degrees (n : ℕ) (hn : 3 ≤ n) :
    (pPoly (2*n)^2-pPoly (2*n-1)*pPoly (2*n+1)).coeff 1 = 1 ∧
    0 ≤ (pPoly (2*n)^2-pPoly (2*n-1)*pPoly (2*n+1)).coeff 2 := by
  let cap (k t : ℕ) : ℕ := ((univ : Finset (Nat.Partition t)).filter (fun p => p.parts.card ≤ k)).card
  let part (t : ℕ) : ℕ := Fintype.card (Nat.Partition t)
  have cap_large (k t : ℕ) (h : t ≤ k) : cap k t = part t := PartitionLowerReductionRows.unrestricted t k h
  have entry_cap (m i : ℕ) (hi : i < m) :
      (pPoly m).coeff i = (cap (i+1) (m-(i+1)) : ℤ) := by
    classical
    rw [pPoly, finsetSum_coeff]
    simp_rw [coeff_C_mul_X_pow]
    rw [sum_eq_single (i+1)]
    · simp only [Nat.add_sub_cancel, if_true]
      have h := PartitionLowerReductionRows.first_column (m-(i+1)) (i+1)
      rw [Nat.sub_add_cancel (by omega)] at h
      exact_mod_cast h
    · intro b hb hn
      have := (mem_Icc.mp hb).1
      exact if_neg (by omega)
    · exact fun h => (h (mem_Icc.mpr ⟨by omega,by omega⟩)).elim

  have zero_cap (t : ℕ) (ht : 0 < t) : cap 0 t = 0 := by
    unfold cap
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro q _ hq
    have e := Multiset.card_eq_zero.mp (show q.parts.card = 0 by omega)
    have hs := q.parts_sum
    simp [e] at hs
    omega

  have capRec (t k : ℕ) (hk : 0 < k) (ht : k ≤ t) :
      cap k t = cap (k-1) t + cap k (t-k) :=
    PartitionLowerReductionEnvelope.atMost_recurrence t k hk ht

  have single (t : ℕ) : cap 1 t = 1 := by
    induction t with
    | zero => simp [cap_large, part]
    | succ t ih =>
      rw [capRec _ 1 (by decide) (by omega), Nat.add_sub_cancel, zero_cap _ (by omega), zero_add]
      exact ih

  have two (t : ℕ) : cap 2 t = t/2+1 := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases ht : t < 2
      · rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> simp [cap_large,part]
      · rw [capRec _ 2 (by decide) (by omega), single, ih _ (by omega)]
        omega

  have three_inc (t : ℕ) : cap 3 (t+1) ≤ cap 3 t + (t/3+1) := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases ht : t < 3
      · rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
        · simp [cap_large,part]
        · have h := capRec 2 2 (by decide) (by decide)
          have h₂ := two 2
          rw [cap_large 2 2 le_rfl] at h₂
          simp [cap_large,part] at h₂ ⊢
          omega
        · have h := capRec 3 3 (by decide) (by decide)
          have h₂ := two 3
          have he := two 2
          rw [cap_large 2 2 le_rfl] at he
          simp [cap_large,part] at h h₂ he ⊢
          omega
      · rw [capRec (t+1) 3 (by decide) (by omega), capRec t 3 (by decide) (by omega),
          show t+1-3 = t-3+1 by omega, two, two]
        have h := ih (t-3) (by omega)
        omega
  constructor
  · rw [coeff_sub, sq, coeff_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, entry_cap (2*n) 0 (by omega), entry_cap (2*n-1) 0 (by omega),
      entry_cap (2*n+1) 0 (by omega), entry_cap (2*n) 1 (by omega), entry_cap (2*n-1) 1 (by omega),
      entry_cap (2*n+1) 1 (by omega), single, two]
    omega
  · rw [coeff_sub, sq, coeff_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ, entry_cap (2*n) 0 (by omega), entry_cap (2*n-1) 0 (by omega),
      entry_cap (2*n+1) 0 (by omega), entry_cap (2*n) 1 (by omega), entry_cap (2*n-1) 1 (by omega),
      entry_cap (2*n+1) 1 (by omega), entry_cap (2*n) 2 (by omega), entry_cap (2*n-1) 2 (by omega),
      entry_cap (2*n+1) 2 (by omega), single, two]
    have ha := PartitionLowerReductionEnvelope.atMost_succ_height (2*n-1-3) 3 (by decide)
    change cap 3 (2*n-1-3) ≤ cap 3 ((2*n-1-3)+1) at ha
    rw [show 2*n-1-3+1 = 2*n-3 by omega] at ha
    have hc := three_inc (2*n-3)
    rw [show 2*n-3+1 = 2*n+1-3 by omega] at hc
    have mid : ((2*n-2 : ℕ) : ℤ)/2+1 = n := by omega
    have pre : ((2*n-1-2 : ℕ) : ℤ)/2+1 = (n:ℤ)-1 := by omega
    have post : ((2*n+1-2 : ℕ) : ℤ)/2+1 = n := by omega
    have hz : (n:ℤ)*(n:ℤ) - ((n:ℤ)-1)*n = n := by ring
    rw [mid, pre, post]
    omega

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
  · rw [revAt_le h,if_pos (by omega),show m-1-a+1 = m-a by omega]
    have hrow := PartitionLowerReductionRows.first_column a (m-a)
    rw [show a+(m-a) = m by omega] at hrow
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



end PartitionLowerReduction

namespace PartitionLowerReduction
open Finset Polynomial OMA.S_mo_479342

/-- Reflect each partition polynomial about its maximal possible degree.
The difference between two successive reflected rows counts one exact layer. -/
private theorem reflected_signed (n d : ℕ) (hn : 1 ≤ n) (hd : d ≤ 4*n-2) :
    let R (m a : ℕ) : ℤ := ((univ : Finset (Nat.Partition a)).filter
      (fun p => p.parts.card+a ≤ m)).card
    let L (m a : ℕ) : ℤ := ((univ : Finset (Nat.Partition a)).filter
      (fun p => p.parts.card+a = m)).card
    (pPoly (2*n)^2-pPoly (2*n-1)*pPoly (2*n+1)).coeff (4*n-2-d) =
      (∑ h ∈ range (d+1), R (2*n) (d-h)*L (2*n) h) -
      ∑ h ∈ range (d+1), R (2*n-1) (d-h)*L (2*n+1) h := by
  classical
  dsimp only
  let Q := fun m : ℕ => (pPoly m).reflect (m-1)
  have hm : (2*n-1)-1+((2*n+1)-1) = 4*n-2 := by omega
  have he : (2*n-1)+(2*n-1) = 4*n-2 := by omega
  have bal : reflect (4*n-2) (pPoly (2*n)^2) = Q (2*n)*Q (2*n) := by
    rw [sq,←he]
    exact reflect_mul _ _ (deg _) (deg _)
  have mix : reflect (4*n-2) (pPoly (2*n-1)*pPoly (2*n+1)) = Q (2*n-1)*Q (2*n+1) := by
    rw [←hm]
    exact reflect_mul _ _ (deg _) (deg _)
  rw [←revAt_le (N := 4*n-2) (i := d) hd, ←coeff_reflect,reflect_sub,bal,mix]
  have alg : Q (2*n)*Q (2*n)-Q (2*n-1)*Q (2*n+1) =
      Q (2*n)*(Q (2*n)-Q (2*n-1))-Q (2*n-1)*(Q (2*n+1)-Q (2*n)) := by ring
  rw [alg,coeff_sub,coeff_mul,coeff_mul,←sum_sub_distrib,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,←sum_sub_distrib]
  conv_lhs => rw [←sum_range_reflect]
  apply sum_congr rfl
  intro h hh
  have hh' := mem_range.mp hh
  simp only [show d.succ-1 = d by omega, show d-(d-h) = h by omega, Q, coeff_sub,
    rev_entry _ _ (show 0 < 2*n by omega), rev_entry _ _ (show 0 < 2*n-1 by omega),
    rev_entry _ _ (show 0 < 2*n+1 by omega)]
  have next := layer_diff (2*n+1) h (by omega)
  simp only [Nat.add_sub_cancel] at next
  rw [layer_diff _ _ (by omega),next]

end PartitionLowerReduction

namespace OMA.R_mo_479342_R1_H1_R1
open Finset OMA.S_mo_479342

/-- Nonnegativity in the band measured down from degree 2n−2. -/
def H1 : Prop :=
  ∀ n k : ℕ, 3 ≤ n → k ≤ 2 * n - 3 →
    (k ≤ 1 ∨ 25 * k ≤ n ∨ 48 * k + 2891 ≤ 2 * n) →
    0 ≤ (pPoly (2 * n) ^ 2 - pPoly (2 * n - 1) * pPoly (2 * n + 1)).coeff (2 * n - 2 - k)

/-- On the remaining degrees, compare two finite sums over partitions of
complementary sizes. R counts a bounded number of parts and L an exact number. -/
def H2 : Prop :=
  let R (m a : ℕ) : ℤ := ((univ : Finset (Nat.Partition a)).filter
    (fun p => p.parts.card+a ≤ m)).card
  let L (m a : ℕ) : ℤ := ((univ : Finset (Nat.Partition a)).filter
    (fun p => p.parts.card+a = m)).card
  ∀ n i : ℕ, 3 ≤ n → 3 ≤ i → i ≤ 2*n-4 → 25*i < 49*n-50 → 48*i < 94*n+2795 →
    let d := 4*n-2-i
    (∑ h ∈ range (d+1), R (2*n-1) (d-h)*L (2*n+1) h) ≤
      ∑ h ∈ range (d+1), R (2*n) (d-h)*L (2*n) h

theorem main : H1 → H2 → OMA.R_mo_479342_R1.H1 := by
  intro band residual n i hn hi hu
  by_cases h1 : i = 1
  · rw [h1,(PartitionLowerReduction.small_degrees n hn).1]
    decide
  by_cases h2 : i = 2
  · rw [h2]
    exact (PartitionLowerReduction.small_degrees n hn).2
  let k := 2*n-2-i
  have hk : k ≤ 2*n-3 := by dsimp [k]; omega
  have index : 2*n-2-k = i := by dsimp [k]; omega
  by_cases hit : k ≤ 1 ∨ 25*k ≤ n ∨ 48*k+2891 ≤ 2*n
  · simpa only [index] using band n k hn hk hit
  have r := residual n i hn (by omega) (by dsimp [k] at hit; omega)
    (by dsimp [k] at hit; omega) (by dsimp [k] at hit; omega)
  let d := 4*n-2-i
  have e : 4*n-2-d = i := by dsimp [d]; omega
  rw [←e,PartitionLowerReduction.reflected_signed n d (by omega) (by dsimp [d]; omega)]
  exact sub_nonneg.mpr r

end OMA.R_mo_479342_R1_H1_R1
