import OMAStatements.S_mo_400830

namespace OMA.P_mo_400830
open OMA.S_mo_400830

private lemma yield_length_pos {N : Nat} {α : Type} (t : ParseTree N α) : 0 < t.yield.length := by
  induction t with
  | leaf => simp [ParseTree.yield]
  | node _ l r _ _ => simp [ParseTree.yield]; omega

private lemma nodup_flatMap_disjoint {α β : Type} {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x, x ∈ f a → x ∉ f b) : (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hl; rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a (List.Mem.head _),
      ih hl.2 (fun x hx => hf x (List.Mem.tail _ hx))
        (fun x hx y hy hxy => hdisj x (List.Mem.tail _ hx) y (List.Mem.tail _ hy) hxy), ?_⟩
    intro x hxa y hyb heq; subst heq
    rcases List.mem_flatMap.mp hyb with ⟨b, hbt, hxb⟩
    exact hdisj a (List.Mem.head _) b (List.Mem.tail _ hbt) (fun hab => hl.1 (hab ▸ hbt)) x hxa hxb

private lemma list_map_nodup_of_inj {α β : Type} (l : List α) (f : α → β)
    (hl : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hl; rw [List.map_cons, List.nodup_cons]
    refine ⟨fun h => ?_, ih hl.2 (fun x hx y hy => hinj x (List.Mem.tail _ hx) y (List.Mem.tail _ hy))⟩
    rcases List.mem_map.mp h with ⟨b, hb, hfab⟩
    exact hl.1 (hinj b (List.Mem.tail _ hb) a (List.Mem.head _) hfab ▸ hb)

private lemma allTrees_mem_iff {N : Nat} {α : Type} (G : CNF N α) :
    ∀ (n : Nat) (A : Fin N) (t : ParseTree N α),
      t ∈ allTrees G A n ↔ ValidTree G t ∧ t.root = A ∧ t.yield.length = n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A t
    cases n with
    | zero =>
      simp only [allTrees, List.not_mem_nil, false_iff]
      rintro ⟨_, _, hlen⟩; have := yield_length_pos t; omega
    | succ n =>
      cases n with
      | zero =>
        rw [allTrees]; simp only [List.mem_map, List.mem_filter]
        constructor
        · rintro ⟨⟨A', a⟩, ⟨hmem, hA⟩, rfl⟩
          have hA' : A' = A := of_decide_eq_true hA; subst hA'
          exact ⟨hmem, rfl, rfl⟩
        · rintro ⟨hval, hroot, hlen⟩
          cases t with
          | leaf A' a =>
            dsimp [ParseTree.root] at hroot; subst hroot
            exact ⟨(A', a), ⟨hval, decide_eq_true rfl⟩, rfl⟩
          | node _ l r =>
            have hl := yield_length_pos l; have hr := yield_length_pos r
            simp [ParseTree.yield] at hlen; omega
      | succ m =>
        rw [allTrees]
        simp only [List.mem_flatMap, List.mem_filter, List.mem_range]
        constructor
        · rintro ⟨⟨A', B, C⟩, ⟨hbin, hA⟩, k, hk, hrest⟩
          rw [dif_pos hk] at hrest
          simp only [List.mem_flatMap, List.mem_map] at hrest
          rcases hrest with ⟨l, hl, r, hr, rfl⟩
          have hA' : A' = A := of_decide_eq_true hA; subst hA'
          rcases (ih (k + 1) (by omega) B l).mp hl with ⟨hvl, hrl, hlenl⟩
          rcases (ih (m + 1 - k) (by omega) C r).mp hr with ⟨hvr, hrr, hlenr⟩
          refine ⟨⟨by simpa [hrl, hrr] using hbin, hvl, hvr⟩, rfl, ?_⟩
          simp [ParseTree.yield, hlenl, hlenr]; omega
        · rintro ⟨hval, hroot, hlen⟩
          cases t with
          | leaf => simp [ParseTree.yield] at hlen
          | node A' l r =>
            dsimp [ParseTree.root] at hroot; subst hroot
            rcases hval with ⟨hbin, hvl, hvr⟩
            have hlp := yield_length_pos l; have hrp := yield_length_pos r
            simp [ParseTree.yield] at hlen
            let k := l.yield.length - 1
            have hk : k < m + 1 := by omega
            refine ⟨(A', l.root, r.root), ⟨hbin, decide_eq_true rfl⟩, k, hk, ?_⟩
            rw [dif_pos hk]
            simp only [List.mem_flatMap, List.mem_map]
            exact ⟨l, (ih (k + 1) (by omega) l.root l).mpr ⟨hvl, rfl, by omega⟩,
              r, (ih (m + 1 - k) (by omega) r.root r).mpr ⟨hvr, rfl, by omega⟩, rfl⟩

private lemma allTrees_nodup {N : Nat} {α : Type} (G : CNF N α) :
    ∀ (n : Nat) (A : Fin N), (allTrees G A n).Nodup := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A
    cases n with
    | zero => rw [allTrees]; exact List.nodup_nil
    | succ n =>
      cases n with
      | zero =>
        rw [allTrees]
        refine list_map_nodup_of_inj _ _ (G.term_nodup.filter _) fun ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq => ?_
        have ha1 : a1 = A := of_decide_eq_true (List.mem_filter.mp h1).2
        have ha2 : a2 = A := of_decide_eq_true (List.mem_filter.mp h2).2
        cases heq; subst ha1; subst ha2; rfl
      | succ m =>
        rw [allTrees]
        refine nodup_flatMap_disjoint (G.bin_nodup.filter _) (fun ⟨_, B, C⟩ _ => ?_) ?_
        · refine nodup_flatMap_disjoint List.nodup_range (fun k hk => ?_) ?_
          · have hk' := List.mem_range.mp hk
            rw [dif_pos hk']
            refine nodup_flatMap_disjoint (ih (k + 1) (by omega) B) (fun l _ => ?_) ?_
            · exact list_map_nodup_of_inj _ _ (ih (m + 1 - k) (by omega) C) fun r1 _ r2 _ h => by cases h; rfl
            · intro l1 _ l2 _ hne t ht1 ht2
              rcases List.mem_map.mp ht1 with ⟨r1, _, rfl⟩
              rcases List.mem_map.mp ht2 with ⟨r2, _, ht2⟩
              cases ht2; exact hne rfl
          · intro k1 hk1 k2 hk2 hne t ht1 ht2
            rw [dif_pos (List.mem_range.mp hk1)] at ht1
            rw [dif_pos (List.mem_range.mp hk2)] at ht2
            rcases List.mem_flatMap.mp ht1 with ⟨l1, hl1, hr1⟩
            rcases List.mem_map.mp hr1 with ⟨r1, _, rfl⟩
            rcases List.mem_flatMap.mp ht2 with ⟨l2, hl2, hr2⟩
            rcases List.mem_map.mp hr2 with ⟨r2, _, ht2⟩
            cases ht2
            have h1 := ((allTrees_mem_iff G (k1 + 1) B l1).mp hl1).2.2
            have h2 := ((allTrees_mem_iff G (k2 + 1) B l1).mp hl2).2.2
            omega
        · intro ⟨A1, B1, C1⟩ h1 ⟨A2, B2, C2⟩ h2 hne t ht1 ht2
          have hA1 : A1 = A := of_decide_eq_true (List.mem_filter.mp h1).2
          have hA2 : A2 = A := of_decide_eq_true (List.mem_filter.mp h2).2
          rcases List.mem_flatMap.mp ht1 with ⟨k1, hk1, hl1⟩
          rw [dif_pos (List.mem_range.mp hk1)] at hl1
          rcases List.mem_flatMap.mp hl1 with ⟨l1, hlt1, hr1⟩
          rcases List.mem_map.mp hr1 with ⟨r1, hrt1, rfl⟩
          rcases List.mem_flatMap.mp ht2 with ⟨k2, hk2, hl2⟩
          rw [dif_pos (List.mem_range.mp hk2)] at hl2
          rcases List.mem_flatMap.mp hl2 with ⟨l2, hlt2, hr2⟩
          rcases List.mem_map.mp hr2 with ⟨r2, hrt2, ht2⟩
          cases ht2
          have hb1 := ((allTrees_mem_iff G _ B1 l1).mp hlt1).2.1
          have hb2 := ((allTrees_mem_iff G _ B2 l1).mp hlt2).2.1
          have hc1 := ((allTrees_mem_iff G _ C1 r1).mp hrt1).2.1
          have hc2 := ((allTrees_mem_iff G _ C2 r1).mp hrt2).2.1
          subst hA1; subst hA2; subst hb1; subst hb2; subst hc1; subst hc2
          exact hne rfl

private lemma allTrees_yield_nodup {N : Nat} {α : Type} (G : CNF N α) (hun : IsUnambiguous G)
    (A : Fin N) (n : Nat) : ((allTrees G A n).map ParseTree.yield).Nodup := by
  refine list_map_nodup_of_inj (allTrees G A n) ParseTree.yield (allTrees_nodup G n A) ?_
  intro t₁ ht₁ t₂ ht₂ hy
  rcases (allTrees_mem_iff G n A t₁).mp ht₁ with ⟨hv1, hr1, _⟩
  rcases (allTrees_mem_iff G n A t₂).mp ht₂ with ⟨hv2, hr2, _⟩
  exact hun t₁ t₂ hv1 hv2 (hr1.trans hr2.symm) hy

private def findYieldIdx {N : Nat} {α : Type} [DecidableEq α] (w : List α) :
    List (ParseTree N α) → Nat
  | [] => 0
  | t :: ts => if t.yield = w then 0 else findYieldIdx w ts + 1

private lemma findYieldIdx_lt_and_eq {N : Nat} {α : Type} [DecidableEq α] (w : List α)
    (ts : List (ParseTree N α)) (hw : ∃ t ∈ ts, t.yield = w) :
    ∃ hlt : findYieldIdx w ts < ts.length, (ts[findYieldIdx w ts]'hlt).yield = w := by
  induction ts with
  | nil => rcases hw with ⟨_, h, _⟩; cases h
  | cons t ts ih =>
    simp only [findYieldIdx]
    by_cases heq : t.yield = w
    · simp only [heq, ite_true]; exact ⟨Nat.zero_lt_succ _, heq⟩
    · simp only [heq, ite_false]
      have hw' : ∃ t' ∈ ts, t'.yield = w := by
        rcases hw with ⟨t', ht', hy⟩
        rcases List.mem_cons.mp ht' with rfl | hts
        · exact False.elim (heq hy)
        · exact ⟨t', hts, hy⟩
      rcases ih hw' with ⟨hlt, hyeq⟩
      exact ⟨Nat.succ_lt_succ hlt, hyeq⟩

private lemma findYieldIdx_getElem {N : Nat} {α : Type} [DecidableEq α]
    (ts : List (ParseTree N α)) (hnodup : (ts.map ParseTree.yield).Nodup)
    (i : Nat) (hi : i < ts.length) :
    findYieldIdx (ts[i]'hi).yield ts = i := by
  induction ts generalizing i with
  | nil => simp at hi
  | cons t ts ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    cases i with
    | zero => simp [findYieldIdx]
    | succ k =>
      simp only [List.getElem_cons_succ, findYieldIdx]
      have hne : t.yield ≠ (ts[k]'(Nat.lt_of_succ_lt_succ hi)).yield := by
        intro heq; apply hnodup.1
        rw [heq]; exact List.mem_map.mpr ⟨ts[k]'(Nat.lt_of_succ_lt_succ hi), List.getElem_mem _, rfl⟩
      simp only [hne, ite_false]
      rw [ih hnodup.2 k (Nat.lt_of_succ_lt_succ hi)]

private def sliceEquiv {N : Nat} {α : Type} [DecidableEq α] (G : CNF N α)
    (hun : IsUnambiguous G) (A : Fin N) (n : Nat) :
    Fin ((allTrees G A n).length) ≃ {w : List α // InSlice G A n w} where
  toFun idx :=
    let t := (allTrees G A n)[idx.val]'idx.isLt
    have hm := (allTrees_mem_iff G n A t).mp (List.getElem_mem idx.isLt)
    ⟨t.yield, hm.2.2, ⟨t, hm.1, hm.2.1, rfl⟩⟩
  invFun w :=
    have hw : ∃ t ∈ allTrees G A n, t.yield = w.1 := by
      rcases w.2 with ⟨hlen, t, hval, hroot, hy⟩
      exact ⟨t, (allTrees_mem_iff G n A t).mpr ⟨hval, hroot, hy ▸ hlen⟩, hy⟩
    ⟨findYieldIdx w.1 (allTrees G A n), (findYieldIdx_lt_and_eq w.1 (allTrees G A n) hw).1⟩
  left_inv idx := by
    apply Fin.ext
    exact findYieldIdx_getElem (allTrees G A n) (allTrees_yield_nodup G hun A n) idx.val idx.isLt
  right_inv w := by
    apply Subtype.ext
    have hw : ∃ t ∈ allTrees G A n, t.yield = w.1 := by
      rcases w.2 with ⟨hlen, t, hval, hroot, hy⟩
      exact ⟨t, (allTrees_mem_iff G n A t).mpr ⟨hval, hroot, hy ▸ hlen⟩, hy⟩
    exact (findYieldIdx_lt_and_eq w.1 (allTrees G A n) hw).2

private lemma ambigG_not_unambig : ¬ IsUnambiguous ambigG := by
  intro hun
  let f1 : Fin 3 := ⟨1, by omega⟩
  let f2 : Fin 3 := ⟨2, by omega⟩
  let f0 : Fin 3 := ⟨0, by omega⟩
  let t₁ := ParseTree.node f0 (ParseTree.leaf f1 false) (ParseTree.leaf f2 false)
  let t₂ := ParseTree.node f0 (ParseTree.leaf f2 false) (ParseTree.leaf f1 false)
  have hv1 : ValidTree ambigG t₁ := ⟨by simp [ambigG, f0, f1, f2, ParseTree.root], by simp [ValidTree, ambigG, f1], by simp [ValidTree, ambigG, f2]⟩
  have hv2 : ValidTree ambigG t₂ := ⟨by simp [ambigG, f0, f1, f2, ParseTree.root], by simp [ValidTree, ambigG, f2], by simp [ValidTree, ambigG, f1]⟩
  have heq : t₁ = t₂ := hun t₁ t₂ hv1 hv2 rfl rfl
  dsimp [t₁, t₂] at heq
  injection heq with _ h1 _
  injection h1 with h2
  have : (1 : Nat) = 2 := congrArg Fin.val h2
  omega

private lemma unambigG_root1_leaf (t : ParseTree 2 Bool) (hv : ValidTree unambigG t)
    (hr : t.root = ⟨1, by omega⟩) : t = ParseTree.leaf ⟨1, by omega⟩ true := by
  cases t with
  | leaf A a =>
    dsimp [ParseTree.root] at hr; subst hr
    simp only [ValidTree, unambigG, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with h | h <;> cases h; rfl
  | node A _ _ =>
    dsimp [ParseTree.root] at hr; subst hr
    simp only [ValidTree, unambigG, List.mem_cons, List.not_mem_nil, or_false] at hv
    cases hv.1

private lemma unambigG_unambig : IsUnambiguous unambigG := by
  intro t₁
  induction t₁ with
  | leaf A₁ a₁ =>
    intro t₂ hv1 hv2 hr hy
    cases t₂ with
    | leaf A₂ a₂ =>
      dsimp [ParseTree.root] at hr; dsimp [ParseTree.yield] at hy
      cases hr; cases hy; rfl
    | node _ l₂ r₂ =>
      have hl := yield_length_pos l₂; have hr' := yield_length_pos r₂
      have := congrArg List.length hy
      simp [ParseTree.yield] at this; omega
  | node A₁ l₁ r₁ _ ihr1 =>
    intro t₂ hv1 hv2 hr hy
    cases t₂ with
    | leaf =>
      have hl := yield_length_pos l₁; have hr' := yield_length_pos r₁
      have := congrArg List.length hy
      simp [ParseTree.yield] at this; omega
    | node A₂ l₂ r₂ =>
      dsimp [ParseTree.root] at hr; subst hr
      rcases hv1 with ⟨hb1, hvl1, hvr1⟩
      rcases hv2 with ⟨hb2, hvl2, hvr2⟩
      simp only [unambigG, List.mem_cons, List.not_mem_nil, or_false] at hb1 hb2
      have hl1_root : l₁.root = ⟨1, by omega⟩ := (Prod.mk.inj (Prod.mk.inj hb1).2).1
      have hr1_root : r₁.root = ⟨0, by omega⟩ := (Prod.mk.inj (Prod.mk.inj hb1).2).2
      have hl2_root : l₂.root = ⟨1, by omega⟩ := (Prod.mk.inj (Prod.mk.inj hb2).2).1
      have hr2_root : r₂.root = ⟨0, by omega⟩ := (Prod.mk.inj (Prod.mk.inj hb2).2).2
      have hl1 : l₁ = ParseTree.leaf ⟨1, by omega⟩ true := unambigG_root1_leaf l₁ hvl1 hl1_root
      have hl2 : l₂ = ParseTree.leaf ⟨1, by omega⟩ true := unambigG_root1_leaf l₂ hvl2 hl2_root
      have hrl1 : r₁.root = ⟨0, by omega⟩ := hr1_root
      have hrl2 : r₂.root = ⟨0, by omega⟩ := hr2_root
      have hyr : r₁.yield = r₂.yield := by
        simp [ParseTree.yield, hl1, hl2] at hy; exact hy
      have hr_eq := ihr1 r₂ hvr1 hvr2 (hrl1.trans hrl2.symm) hyr
      rw [hl1, hl2, hr_eq]

private lemma ambigG_trees :
    allTrees ambigG ⟨0, by omega⟩ 2 =
      [ParseTree.node ⟨0, by omega⟩ (ParseTree.leaf ⟨1, by omega⟩ false) (ParseTree.leaf ⟨2, by omega⟩ false),
       ParseTree.node ⟨0, by omega⟩ (ParseTree.leaf ⟨2, by omega⟩ false) (ParseTree.leaf ⟨1, by omega⟩ false)] := by
  have hbin : ambigG.binRules.filter (fun r => decide (r.1 = ⟨0, by omega⟩)) =
      [(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩), (⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩)] := by decide
  have h1 : allTrees ambigG ⟨1, by omega⟩ 1 = [ParseTree.leaf ⟨1, by omega⟩ false] := by
    have ht : ambigG.termRules.filter (fun p => decide (p.1 = ⟨1, by omega⟩)) = [(⟨1, by omega⟩, false)] := by decide
    rw [allTrees, ht]; rfl
  have h2 : allTrees ambigG ⟨2, by omega⟩ 1 = [ParseTree.leaf ⟨2, by omega⟩ false] := by
    have ht : ambigG.termRules.filter (fun p => decide (p.1 = ⟨2, by omega⟩)) = [(⟨2, by omega⟩, false)] := by decide
    rw [allTrees, ht]; rfl
  rw [allTrees, hbin]
  simp only [List.range_succ, List.range_zero, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.nil_append]
  rw [dif_pos (by omega), h1, h2]
  rfl

private lemma unambigG_trees :
    allTrees unambigG ⟨0, by omega⟩ 3 =
      [ParseTree.node ⟨0, by omega⟩ (ParseTree.leaf ⟨1, by omega⟩ true)
        (ParseTree.node ⟨0, by omega⟩ (ParseTree.leaf ⟨1, by omega⟩ true) (ParseTree.leaf ⟨0, by omega⟩ false))] := by
  have h01 : allTrees unambigG ⟨0, by omega⟩ 1 = [ParseTree.leaf ⟨0, by omega⟩ false] := by
    have ht : unambigG.termRules.filter (fun p => decide (p.1 = ⟨0, by omega⟩)) = [(⟨0, by omega⟩, false)] := by decide
    rw [allTrees, ht]; rfl
  have h11 : allTrees unambigG ⟨1, by omega⟩ 1 = [ParseTree.leaf ⟨1, by omega⟩ true] := by
    have ht : unambigG.termRules.filter (fun p => decide (p.1 = ⟨1, by omega⟩)) = [(⟨1, by omega⟩, true)] := by decide
    rw [allTrees, ht]; rfl
  have h12 : allTrees unambigG ⟨1, by omega⟩ 2 = [] := by
    have hb : unambigG.binRules.filter (fun r => decide (r.1 = ⟨1, by omega⟩)) = [] := by decide
    rw [allTrees, hb]; rfl
  have hb0 : unambigG.binRules.filter (fun r => decide (r.1 = ⟨0, by omega⟩)) =
      [(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩)] := by decide
  have h02 : allTrees unambigG ⟨0, by omega⟩ 2 =
      [ParseTree.node ⟨0, by omega⟩ (ParseTree.leaf ⟨1, by omega⟩ true) (ParseTree.leaf ⟨0, by omega⟩ false)] := by
    rw [allTrees, hb0]
    simp only [List.range_succ, List.range_zero, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.nil_append]
    rw [dif_pos (by omega), h11, h01]
    rfl
  rw [allTrees, hb0]
  simp only [List.range_succ, List.range_zero, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append]
  rw [dif_pos (by omega), dif_pos (by omega), h11, h02, h12, h01]
  rfl

end OMA.P_mo_400830

open OMA.S_mo_400830 OMA.P_mo_400830 in
theorem OMA.solution : type_of% @OMA.S_mo_400830.main :=
  ⟨fun G A n t => ⟨allTrees_mem_iff G n A t, allTrees_nodup G n A⟩,
   fun G hun A n => ⟨allTrees_yield_nodup G hun A n, ⟨sliceEquiv G hun A n⟩⟩,
   ⟨ambigG_not_unambig, by rw [ambigG_trees]; rfl,
    fun t ht => by
      rw [ambigG_trees] at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> rfl⟩,
   ⟨unambigG_unambig, by rw [unambigG_trees]; rfl, by rw [unambigG_trees]; rfl⟩⟩
