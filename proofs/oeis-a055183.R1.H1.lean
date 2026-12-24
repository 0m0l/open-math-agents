import OMAReductions.R_oeis_a055183_R1

-- Problem: oeis-a055183.R1.H1 (every 1 <= m <= 184 occurs in stage 69)
-- Credit: @vidyakin

open OMA.S_oeis_a055183

private inductive Trie : Type
  | empty : Trie
  | leaf : ℕ → Trie
  | node : Trie → Trie → Trie

private def WF : ℕ → Trie → Prop
  | _, .empty => True
  | 0, .leaf _ => True
  | 0, .node _ _ => False
  | _ + 1, .leaf _ => False
  | d + 1, .node l r => WF d l ∧ WF d r

private def tget : ℕ → Trie → ℕ → ℕ
  | _, .empty, _ => 0
  | 0, .leaf v, k => if k = 0 then v else 0
  | 0, .node _ _, _ => 0
  | _ + 1, .leaf _, _ => 0
  | d + 1, .node l r, k => if k % 2 = 0 then tget d l (k / 2) else tget d r (k / 2)

private def tinc : ℕ → Trie → ℕ → Trie
  | 0, .empty, _ => .leaf 1
  | 0, .leaf v, _ => .leaf (v + 1)
  | 0, .node _ _, _ => .leaf 1
  | d + 1, .empty, k =>
    if k % 2 = 0 then .node (tinc d .empty (k / 2)) .empty
    else .node .empty (tinc d .empty (k / 2))
  | d + 1, .leaf _, k =>
    if k % 2 = 0 then .node (tinc d .empty (k / 2)) .empty
    else .node .empty (tinc d .empty (k / 2))
  | d + 1, .node l r, k =>
    if k % 2 = 0 then .node (tinc d l (k / 2)) r
    else .node l (tinc d r (k / 2))

private def stepFold (t : Trie) : ℕ → Trie → Trie
  | 0, acc => acc
  | k + 1, acc =>
    let v := tget 9 t k
    if v = 0 then stepFold t k acc else stepFold t k (tinc 9 (tinc 9 acc k) v)

private def allLt512 (t : Trie) : ℕ → Bool
  | 0 => true
  | k + 1 => decide (tget 9 t k < 512) && allLt512 t k

private def checkFrom : ℕ → Trie → Bool
  | 0, t => (List.range 184).all (fun i => decide (0 < tget 9 t (i + 1)))
  | n + 1, t => allLt512 t 512 && checkFrom n (stepFold t 512 t)

private lemma tget_ge (d : ℕ) (t : Trie) (k : ℕ) (hwf : WF d t) (hk : 2 ^ d ≤ k) :
    tget d t k = 0 := by
  induction d generalizing t k with
  | zero =>
    cases t with
    | empty => rfl
    | leaf v => simp [tget]; omega
    | node l r => cases hwf
  | succ d ih =>
    cases t with
    | empty => rfl
    | leaf v => cases hwf
    | node l r =>
      have hk2 : 2 ^ d ≤ k / 2 := by
        rw [pow_succ'] at hk; omega
      simp only [tget]
      split_ifs
      · exact ih l (k / 2) hwf.1 hk2
      · exact ih r (k / 2) hwf.2 hk2

private lemma WF_empty (d : ℕ) : WF d .empty := by
  cases d <;> trivial

private lemma WF_tinc (d : ℕ) (t : Trie) (k : ℕ) (hwf : WF d t) : WF d (tinc d t k) := by
  induction d generalizing t k with
  | zero =>
    cases t <;> simp [tinc, WF]
  | succ d ih =>
    cases t with
    | empty =>
      simp only [tinc]
      split_ifs
      · exact ⟨ih .empty (k / 2) (WF_empty d), WF_empty d⟩
      · exact ⟨WF_empty d, ih .empty (k / 2) (WF_empty d)⟩
    | leaf _ => cases hwf
    | node l r =>
      simp only [tinc]
      split_ifs
      · exact ⟨ih l (k / 2) hwf.1, hwf.2⟩
      · exact ⟨hwf.1, ih r (k / 2) hwf.2⟩

private lemma tget_tinc (d : ℕ) (t : Trie) (x y : ℕ) (hwf : WF d t) (hx : x < 2 ^ d) :
    tget d (tinc d t x) y = tget d t y + if x = y then 1 else 0 := by
  induction d generalizing t x y with
  | zero =>
    have hx0 : x = 0 := by omega
    subst hx0
    cases t with
    | empty =>
      by_cases hy : y = 0
      · subst hy; simp [tinc, tget]
      · have hy' : 0 ≠ y := fun h => hy h.symm
        simp [tinc, tget, hy, hy']
    | leaf v =>
      by_cases hy : y = 0
      · subst hy; simp [tinc, tget]
      · have hy' : 0 ≠ y := fun h => hy h.symm
        simp [tinc, tget, hy, hy']
    | node _ _ => cases hwf
  | succ d ih =>
    have hx2 : x / 2 < 2 ^ d := by rw [pow_succ'] at hx; omega
    cases t with
    | empty =>
      simp only [tinc]
      by_cases hxm : x % 2 = 0 <;> by_cases hym : y % 2 = 0 <;>
        simp only [hxm, hym, ite_true, ite_false, tget]
      · rw [ih .empty (x / 2) (y / 2) (WF_empty d) hx2]
        have hiff : x / 2 = y / 2 ↔ x = y := by omega
        simp [tget, hiff]
      · have hne : x ≠ y := by omega
        simp [hne]
      · have hne : x ≠ y := by omega
        simp [hne]
      · rw [ih .empty (x / 2) (y / 2) (WF_empty d) hx2]
        have hiff : x / 2 = y / 2 ↔ x = y := by omega
        simp [tget, hiff]
    | leaf _ => cases hwf
    | node l r =>
      simp only [tinc]
      by_cases hxm : x % 2 = 0 <;> by_cases hym : y % 2 = 0 <;>
        simp only [hxm, hym, ite_true, ite_false, tget]
      · rw [ih l (x / 2) (y / 2) hwf.1 hx2]
        have hiff : x / 2 = y / 2 ↔ x = y := by omega
        simp [hiff]
      · have hne : x ≠ y := by omega
        simp [hne]
      · have hne : x ≠ y := by omega
        simp [hne]
      · rw [ih r (x / 2) (y / 2) hwf.2 hx2]
        have hiff : x / 2 = y / 2 ↔ x = y := by omega
        simp [hiff]

private lemma WF_stepFold (t acc : Trie) (m : ℕ) (hacc : WF 9 acc) :
    WF 9 (stepFold t m acc) := by
  induction m generalizing acc with
  | zero => exact hacc
  | succ m ih =>
    simp only [stepFold]
    split_ifs
    · exact ih acc hacc
    · exact ih _ (WF_tinc 9 _ _ (WF_tinc 9 _ _ hacc))

private lemma tget_stepFold (t acc : Trie) (m y : ℕ) (hm : m ≤ 512) (hacc : WF 9 acc)
    (hbound : ∀ k < m, tget 9 t k < 512) :
    tget 9 (stepFold t m acc) y =
      tget 9 acc y +
        ∑ k ∈ Finset.range m,
          if tget 9 t k = 0 then 0 else (if k = y then 1 else 0) + (if tget 9 t k = y then 1 else 0) := by
  induction m generalizing acc with
  | zero => simp [stepFold]
  | succ m ih =>
    simp only [stepFold, Finset.sum_range_succ]
    have hm' : m ≤ 512 := by omega
    have hb' : ∀ k < m, tget 9 t k < 512 := fun k hk => hbound k (by omega)
    by_cases hv : tget 9 t m = 0
    · simp only [hv, ite_true, add_zero]
      exact ih acc hm' hacc hb'
    · simp only [hv, ite_false]
      rw [ih _ hm' (WF_tinc 9 _ _ (WF_tinc 9 _ _ hacc)) hb']
      rw [tget_tinc 9 _ (tget 9 t m) y (WF_tinc 9 _ _ hacc) (by simpa using hbound m (by omega))]
      rw [tget_tinc 9 _ m y hacc (by omega)]
      omega

private lemma allLt512_spec (t : Trie) (m : ℕ) (h : allLt512 t m = true) :
    ∀ k < m, tget 9 t k < 512 := by
  induction m with
  | zero => intro _ hk; omega
  | succ m ih =>
    simp only [allLt512, Bool.and_eq_true, decide_eq_true_eq] at h
    intro k hk
    by_cases hkm : k = m
    · rw [hkm]; exact h.1
    · exact ih h.2 k (by omega)

private lemma eraseDups_nodup (l : List ℕ) : l.eraseDups.Nodup := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | h k ih =>
    cases l with
    | nil => simp
    | cons a as =>
      rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨?_, ih (as.filter (fun b => !b == a)).length
        (by have := List.length_filter_le (fun b => !b == a) as; simp at hn; omega) _ rfl⟩
      rw [List.mem_eraseDups, List.mem_filter]
      simp

private lemma list_map_sum_eq_toFinset (l : List ℕ) (hnd : l.Nodup) (f : ℕ → ℕ) :
    (l.map f).sum = ∑ k ∈ l.toFinset, f k := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
    rw [Finset.sum_insert (by simpa using hnd.1), ih hnd.2]

private lemma count_nextSegment_eq (xs : List ℕ) (t : Trie) (hwf : WF 9 t)
    (hcnt : ∀ y, xs.count y = tget 9 t y) (y : ℕ) :
    (nextSegment xs).count y =
      ∑ k ∈ Finset.range 512,
        if tget 9 t k = 0 then 0 else (if k = y then 1 else 0) + (if tget 9 t k = y then 1 else 0) := by
  let L : List ℕ := (List.range 512).filter (fun k => decide (0 < tget 9 t k))
  have hndL : L.Nodup := (List.nodup_range).filter _
  have hperm : xs.eraseDups.Perm L := by
    rw [List.perm_ext_iff_of_nodup (eraseDups_nodup xs) hndL]
    intro x
    rw [List.mem_eraseDups, ← List.count_pos_iff, hcnt x]
    simp only [L, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · intro hpos
      refine ⟨?_, hpos⟩
      by_contra hge
      have := tget_ge 9 t x hwf (by omega)
      omega
    · exact And.right
  have hperm2 : (nextSegment xs).Perm (L.flatMap fun k => [k, xs.count k]) :=
    hperm.flatMap (fun _ _ => List.Perm.refl _)
  rw [hperm2.count_eq y]
  have hflat : ∀ (l : List ℕ),
      (l.flatMap fun k => [k, xs.count k]).count y =
        (l.map fun k => (if k = y then 1 else 0) + (if xs.count k = y then 1 else 0)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.count_append, List.count_cons, List.count_nil,
        List.map_cons, List.sum_cons, beq_iff_eq, ih]
      split_ifs <;> omega
  rw [hflat L]
  have hsumL :
      (L.map fun k => (if k = y then 1 else 0) + (if xs.count k = y then 1 else 0)).sum =
        ∑ k ∈ (Finset.range 512).filter (fun k => 0 < tget 9 t k),
          ((if k = y then 1 else 0) + (if tget 9 t k = y then 1 else 0)) := by
    have hto : (L.toFinset) = (Finset.range 512).filter (fun k => 0 < tget 9 t k) := by
      ext k
      simp only [L, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
        Finset.mem_filter, Finset.mem_range]
    rw [← hto]
    rw [list_map_sum_eq_toFinset L hndL]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcnt k]
  rw [hsumL, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hv : tget 9 t k = 0 <;> simp [hv]

private lemma checkFrom_sound (n : ℕ) :
    ∀ k t, WF 9 t → (∀ y, (stage k).count y = tget 9 t y) → checkFrom n t = true →
      ∀ m, 0 < m → m ≤ 184 → m ∈ stage (k + n) := by
  induction n with
  | zero =>
    intro k t _ hcnt hchk m hm hm184
    rw [Nat.add_zero, ← List.count_pos_iff, hcnt m]
    have hall := List.all_eq_true.mp hchk (m - 1) (List.mem_range.mpr (by omega))
    have hpos : 0 < tget 9 t (m - 1 + 1) := of_decide_eq_true hall
    have heq : m - 1 + 1 = m := by omega
    rwa [heq] at hpos
  | succ n ih =>
    intro k t hwf hcnt hchk m hm hm184
    simp only [checkFrom, Bool.and_eq_true] at hchk
    have hbound := allLt512_spec t 512 hchk.1
    have hstep_wf : WF 9 (stepFold t 512 t) := WF_stepFold t t 512 hwf
    have hstep_cnt : ∀ y, (stage (k + 1)).count y = tget 9 (stepFold t 512 t) y := by
      intro y
      rw [stage, List.count_append, hcnt y, count_nextSegment_eq _ t hwf hcnt y,
        tget_stepFold t t 512 y (le_refl _) hwf hbound]
    have hres := ih (k + 1) (stepFold t 512 t) hstep_wf hstep_cnt hchk.2 m hm hm184
    have heq : k + 1 + n = k + (n + 1) := by omega
    rwa [heq] at hres

private lemma check69_true : checkFrom 69 (tinc 9 .empty 5) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a055183_R1.H1 := by
  intro m hm hm184
  refine ⟨69, ?_⟩
  have hwf0 : WF 9 (tinc 9 .empty 5) := WF_tinc 9 .empty 5 trivial
  have hcnt0 : ∀ y, (stage 0).count y = tget 9 (tinc 9 .empty 5) y := by
    intro y
    rw [tget_tinc 9 .empty 5 y trivial (by decide)]
    by_cases h5 : 5 = y <;> simp [stage, tget, h5]
  simpa using checkFrom_sound 69 0 (tinc 9 .empty 5) hwf0 hcnt0 check69_true m hm hm184
