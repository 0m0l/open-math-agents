import OMAStatements.S_mo_400830
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic

open OMA.S_mo_400830

namespace OMA.P_mo_400830

lemma pos {N α} (t : ParseTree N α) : 0 < t.yield.length := by
  induction t with
  | leaf => simp [ParseTree.yield]
  | node A l r hl hr => simp [ParseTree.yield]; omega

def chunk {N α} (G : CNF N α) (A : Fin N) (m : Nat)
    (r : Fin N × Fin N × Fin N) (k : Nat) :=
  if hk : k < m + 1 then
    (allTrees G r.2.1 (k+1)).flatMap fun l =>
      (allTrees G r.2.2 (m+1-k)).map fun rt => ParseTree.node A l rt
  else []

lemma chunk_mem {N α} (G : CNF N α) (A : Fin N) (m : Nat)
    (r : Fin N × Fin N × Fin N) (k : Nat) (t : ParseTree N α) :
    t ∈ chunk G A m r k ↔ k < m+1 ∧ ∃ l rt,
      l ∈ allTrees G r.2.1 (k+1) ∧
      rt ∈ allTrees G r.2.2 (m+1-k) ∧ ParseTree.node A l rt = t := by
  by_cases h : k < m+1
  · simp [chunk, h, List.mem_flatMap, List.mem_map]
  · simp [chunk, h]

lemma enum_spec {N α} (G : CNF N α) (n : Nat) (A : Fin N) (t : ParseTree N α) :
    t ∈ allTrees G A n ↔ ValidTree G t ∧ t.root = A ∧ t.yield.length = n := by
  induction n using Nat.strong_induction_on generalizing A t with
  | h n ih =>
    cases n with
    | zero =>
      rw [allTrees]
      simp only [List.not_mem_nil, false_iff]
      rintro ⟨_,_,hn⟩
      have := pos t
      omega
    | succ n =>
      cases n with
      | zero =>
        rw [allTrees]
        cases t with
        | leaf B b =>
          constructor
          · intro h
            obtain ⟨⟨C,c⟩,hp,he⟩ := List.mem_map.1 h
            obtain ⟨hm,ha⟩ := List.mem_filter.1 hp
            have hCA : C = A := of_decide_eq_true ha
            injection he with hAB hcb
            subst C
            subst B
            change c = b at hcb
            subst c
            exact ⟨hm,rfl,rfl⟩
          · rintro ⟨hm,hr,_⟩
            change B = A at hr
            subst B
            exact List.mem_map.2 ⟨(A,b),List.mem_filter.2 ⟨hm,by simp⟩,rfl⟩
        | node B l r =>
          have := pos l
          have := pos r
          simp [List.mem_map, ParseTree.yield]
          omega
      | succ m =>
        rw [allTrees]
        change (t ∈ (G.binRules.filter (fun r => decide (r.1 = A))).flatMap
          (fun r => (List.range (m+1)).flatMap (chunk G A m r))) ↔ _
        simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq, List.mem_range, chunk_mem]
        constructor
        · rintro ⟨r,⟨hr,ha⟩,k,hk,_,l,rt,hl,ht,rfl⟩
          obtain ⟨vl,rl,ll⟩ := (ih (k+1) (by omega) _ _).1 hl
          obtain ⟨vr,rr,lr⟩ := (ih (m+1-k) (by omega) _ _).1 ht
          refine ⟨⟨?_,vl,vr⟩,rfl,?_⟩
          · rcases r with ⟨B,C,D⟩
            simpa [ValidTree, rl, rr, ← ha] using hr
          · simp [ParseTree.yield, ll, lr]
            omega
        · rintro ⟨hv,hr,hn⟩
          cases t with
          | leaf B b => simp [ParseTree.yield] at hn
          | node B l rt =>
            simp only [ParseTree.root] at hr
            subst B
            obtain ⟨rule,vl,vr⟩ := hv
            have pl := pos l
            have pr := pos rt
            simp only [ParseTree.yield,List.length_append] at hn
            refine ⟨(A,l.root,rt.root),⟨rule,rfl⟩,l.yield.length-1,by omega,by omega,l,rt,?_,?_,rfl⟩
            · exact (ih _ (by omega) _ _).2 ⟨vl,rfl,by omega⟩
            · exact (ih _ (by omega) _ _).2 ⟨vr,rfl,by omega⟩

lemma ndFlat {α β : Type} {xs : List α} {f : α → List β} (h : xs.Nodup)
    (nd : ∀ a ∈ xs, (f a).Nodup)
    (key : ∀ a ∈ xs, ∀ b ∈ xs, ∀ t, t ∈ f a → t ∈ f b → a = b) :
    (xs.flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨nd, ?_⟩
  apply List.Pairwise.imp_of_mem _ h
  intro a b ha hb hab t ht hu
  exact hab (key a ha b hb t ht hu)

lemma enum_nd {N α} (G : CNF N α) (n : Nat) (A : Fin N) :
    (allTrees G A n).Nodup := by
  induction n using Nat.strong_induction_on generalizing A with
  | h n ih =>
    cases n with
    | zero => rw [allTrees]; simp
    | succ n =>
      cases n with
      | zero =>
        rw [allTrees]
        apply List.Nodup.map_on _ (G.term_nodup.filter _)
        intro x hx y hy h
        have hx' := (List.mem_filter.1 hx).2
        have hy' := (List.mem_filter.1 hy).2
        rcases x with ⟨X,x⟩
        rcases y with ⟨Y,y⟩
        simp at hx' hy' h
        subst X
        subst Y
        subst y
        rfl
      | succ m =>
        rw [allTrees]
        change ((G.binRules.filter (fun r => decide (r.1 = A))).flatMap
          (fun r => (List.range (m+1)).flatMap (chunk G A m r))).Nodup
        apply ndFlat (G.bin_nodup.filter _)
        · intro r _
          apply ndFlat List.nodup_range
          · intro k hk
            have hk' := List.mem_range.1 hk
            simp only [chunk, dif_pos hk']
            apply ndFlat (ih (k+1) (by omega) _)
            · intro l _
              exact (ih (m+1-k) (by omega) _).map (by intro a b h; cases h; rfl)
            · intro l _ l' _ t ht ht'
              obtain ⟨a,_,rfl⟩ := List.mem_map.1 ht
              obtain ⟨b,_,h⟩ := List.mem_map.1 ht'
              cases h
              rfl
          · intro k _ j _ t ht ht'
            obtain ⟨_,l,rt,hl,_,rfl⟩ := (chunk_mem ..).1 ht
            obtain ⟨_,l',rt',hl',_,h⟩ := (chunk_mem ..).1 ht'
            cases h
            have h1 := ((enum_spec G _ _ _).1 hl).2.2
            have h2 := ((enum_spec G _ _ _).1 hl').2.2
            omega
        · intro r hr s hs t ht ht'
          obtain ⟨k,_,hk⟩ := List.mem_flatMap.1 ht
          obtain ⟨j,_,hj⟩ := List.mem_flatMap.1 ht'
          obtain ⟨_,l,rt,hl,hrt,rfl⟩ := (chunk_mem ..).1 hk
          obtain ⟨_,l',rt',hl',hrt',h⟩ := (chunk_mem ..).1 hj
          cases h
          have h1 := ((enum_spec G _ _ _).1 hl).2.1
          have h2 := ((enum_spec G _ _ _).1 hl').2.1
          have h3 := ((enum_spec G _ _ _).1 hrt).2.1
          have h4 := ((enum_spec G _ _ _).1 hrt').2.1
          have ha := (List.mem_filter.1 hr).2
          have hb := (List.mem_filter.1 hs).2
          simp at ha hb
          exact Prod.ext (ha.trans hb.symm) (Prod.ext (h1.symm.trans h2) (h3.symm.trans h4))

lemma unique_one (t : ParseTree 2 Bool) (h : ValidTree unambigG t)
    (hr : t.root = 1) : t = ParseTree.leaf 1 true := by
  cases t <;> simp [ValidTree, unambigG, ParseTree.root] at h hr ⊢
  · aesop
  · aesop

lemma unamb : IsUnambiguous unambigG := by
  intro t u ht hu hr hy
  induction t generalizing u with
  | leaf A a =>
    cases u with
    | leaf B b => simp [ParseTree.root, ParseTree.yield] at hr hy; simp [hr,hy]
    | node B l r =>
      have := pos l
      have := pos r
      have h := congrArg List.length hy
      simp [ParseTree.yield] at h
      omega
  | node A l r il ir =>
    cases u with
    | leaf B b =>
      have := pos l
      have := pos r
      have h := congrArg List.length hy
      simp [ParseTree.yield] at h
      omega
    | node B l' r' =>
      simp only [ParseTree.root] at hr
      subst B
      obtain ⟨rule,vl,vr⟩ := ht
      obtain ⟨rule',vl',vr'⟩ := hu
      simp [unambigG] at rule rule'
      have hl := unique_one l vl rule.2.1
      have hl' := unique_one l' vl' rule'.2.1
      have hrr : r.root = r'.root := rule.2.2.trans rule'.2.2.symm
      have hy' : r.yield = r'.yield := by simpa [ParseTree.yield,hl,hl'] using hy
      rw [hl,hl',ir r' vr vr' hrr hy']

end OMA.P_mo_400830

open OMA.P_mo_400830

theorem OMA.solution : type_of% @OMA.S_mo_400830.main := by
  classical
  refine ⟨fun G A n t => ⟨enum_spec G n A t,enum_nd G n A⟩,?_,?_,?_⟩
  · intro N α _ G h A n
    have nd : ((allTrees G A n).map ParseTree.yield).Nodup := by
      apply List.Nodup.map_on _ (enum_nd G n A)
      intro x hx y hy e
      obtain ⟨hx,rx,_⟩ := (enum_spec G n A x).1 hx
      obtain ⟨hy,ry,_⟩ := (enum_spec G n A y).1 hy
      exact h x y hx hy (rx.trans ry.symm) e
    refine ⟨nd, ⟨?_⟩⟩
    have eqv := nd.getEquiv ((allTrees G A n).map ParseTree.yield)
    rw [List.length_map] at eqv
    refine eqv.trans (Equiv.subtypeEquivRight fun w => ?_)
    simp only [List.mem_map, enum_spec, InSlice]
    aesop
  · refine ⟨?_,?_,?_⟩
    · intro h
      let t : ParseTree 3 Bool := .node 0 (.leaf 1 false) (.leaf 2 false)
      let u : ParseTree 3 Bool := .node 0 (.leaf 2 false) (.leaf 1 false)
      have e := h t u (by simp [t, ValidTree, ambigG, ParseTree.root]) (by simp [u, ValidTree, ambigG, ParseTree.root]) rfl rfl
      exact (by decide : t ≠ u) e
    · simp [allTrees, ambigG, List.range_succ]
    · intro t ht
      have e : allTrees ambigG ⟨0, by omega⟩ 2 =
        [.node 0 (.leaf 1 false) (.leaf 2 false), .node 0 (.leaf 2 false) (.leaf 1 false)] := by simp [allTrees, ambigG, List.range_succ]
      rw [e] at ht
      simp at ht
      rcases ht with rfl | rfl <;> rfl
  · exact ⟨unamb, by simp [allTrees, unambigG, List.range_succ], by simp [allTrees, unambigG, List.range_succ, ParseTree.yield]⟩
