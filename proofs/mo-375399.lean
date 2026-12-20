import OMAStatements.S_mo_375399
import Mathlib.Init

open OMA.S_mo_375399

namespace OMA.P_mo_375399

/-! ### 1. General extensionality and list utilities -/

private theorem nsOperadHom_ext {P Q : NSOperad} {F G : NSOperadHom P Q}
    (hC : ∀ c : P.Color, F.onColor c = G.onColor c)
    (hO : ∀ f : P.Op, F.onOp f = G.onOp f) : F = G := by
  cases F
  cases G
  have h1 : _ = _ := funext hC
  have h2 : _ = _ := funext hO
  congr

private theorem planarDendSetHom_ext {X Y : PlanarDendSet} {α β : PlanarDendSetHom X Y}
    (h : ∀ T x, α.app T x = β.app T x) : α = β := by
  cases α
  cases β
  have h1 : _ = _ := funext (fun T => funext (h T))
  congr

private theorem treeLabeling_ext {P : NSOperad} {T : PlanarTree} {L1 L2 : TreeLabeling P T}
    (hC : ∀ e : Edge T, L1.col e = L2.col e)
    (hO : ∀ v : Vertex T, L1.op v = L2.op v) : L1 = L2 := by
  cases L1
  cases L2
  have h1 : _ = _ := funext hC
  have h2 : _ = _ := funext hO
  congr

private theorem list_flatMap_congr {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ x, x ∈ l → f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self,
        ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem flatMap_singleton_eq_map {α β : Type} (l : List α) (f : α → β) :
    l.flatMap (fun a => [f a]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, ih]

private theorem map_flatMap_eq {α β γ : Type} (l : List α) (f : α → List β) (g : β → γ) :
    (l.flatMap f).map g = l.flatMap (fun a => (f a).map g) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, List.map_append, ih]

private theorem flatMap_map_eq {α β γ : Type} (l : List α) (f : α → β) (g : β → List γ) :
    (l.map f).flatMap g = l.flatMap (fun a => g (f a)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, ih]

private theorem comp_congr {P : NSOperad} {f1 f2 g1 g2 : P.Op}
    {pre1 pre2 post1 post2 : List P.Color}
    (hf : f1 = f2) (hg : g1 = g2) (hpre : pre1 = pre2) (hpost : post1 = post2)
    (h1 : P.dom f1 = pre1 ++ P.cod g1 :: post1)
    (h2 : P.dom f2 = pre2 ++ P.cod g2 :: post2) :
    P.comp f1 g1 pre1 post1 h1 = P.comp f2 g2 pre2 post2 h2 := by
  subst hf; subst hg; subst hpre; subst hpost; rfl

/-! ### 2. Constructive planar cuts `Cut`, decidable `findCut`, and `toCut` -/

private inductive Cut : ∀ (T : PlanarTree), List (Edge T) → Edge T → Type where
  | refl {T : PlanarTree} : Cut T [Edge.root] Edge.root
  | lift {ts : List PlanarTree} (i : Fin ts.length)
      {es : List (Edge (ts.get i))} {e : Edge (ts.get i)} :
      Cut (ts.get i) es e →
      Cut (PlanarTree.node ts) (es.map (Edge.child i)) (Edge.child i e)
  | rootNode {ts : List PlanarTree}
      (ess : ∀ i : Fin ts.length, List (Edge (ts.get i))) :
      (∀ i : Fin ts.length, Cut (ts.get i) (ess i) Edge.root) →
      Cut (PlanarTree.node ts)
        ((List.finRange ts.length).flatMap (fun i => (ess i).map (Edge.child i))) Edge.root

private def Cut.cast {T : PlanarTree} {es1 es2 : List (Edge T)} {e : Edge T}
    (h : es1 = es2) (c : Cut T es1 e) : Cut T es2 e :=
  h ▸ c

private def Cut.id : ∀ {T : PlanarTree} (e : Edge T), Cut T [e] e
  | _, Edge.root => Cut.refl
  | _, Edge.child i e => Cut.lift i (Cut.id e)

private theorem edge_child_inj {ts : List PlanarTree} {i : Fin ts.length}
    {e1 e2 : Edge (ts.get i)} (h : Edge.child i e1 = Edge.child i e2) : e1 = e2 := by
  injection h

private theorem map_edge_child_inj {ts : List PlanarTree} {i : Fin ts.length}
    {l1 l2 : List (Edge (ts.get i))}
    (h : l1.map (Edge.child i) = l2.map (Edge.child i)) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a t1 ih =>
    cases l2 with
    | nil => simp at h
    | cons b t2 =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [edge_child_inj h.1, ih h.2]

private def edgeDecEq : ∀ {T : PlanarTree} (e1 e2 : Edge T), Decidable (e1 = e2)
  | _, Edge.root, Edge.root => isTrue rfl
  | _, Edge.root, Edge.child _ _ => isFalse (fun h => by cases h)
  | _, Edge.child _ _, Edge.root => isFalse (fun h => by cases h)
  | PlanarTree.node _, Edge.child i e1, Edge.child j e2 =>
    if hij : i = j then by
      subst hij
      exact match edgeDecEq e1 e2 with
        | isTrue he => isTrue (by rw [he])
        | isFalse he => isFalse (fun h => he (edge_child_inj h))
    else
      isFalse (fun h => hij (by injection h))

private def listEdgeDecEq {T : PlanarTree} : ∀ (l1 l2 : List (Edge T)), Decidable (l1 = l2)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (fun h => by cases h)
  | _ :: _, [] => isFalse (fun h => by cases h)
  | a :: t1, b :: t2 =>
    match edgeDecEq a b, listEdgeDecEq t1 t2 with
    | isTrue ha, isTrue ht => isTrue (by rw [ha, ht])
    | isFalse ha, _ => isFalse (fun h => ha (by injection h))
    | _, isFalse ht => isFalse (fun h => ht (by injection h))

private def unmapChild {ts : List PlanarTree} (i : Fin ts.length) :
    ∀ (es : List (Edge (PlanarTree.node ts))),
      Option { es' : List (Edge (ts.get i)) // es = es'.map (Edge.child i) }
  | [] => some ⟨[], rfl⟩
  | Edge.root :: _ => none
  | Edge.child j e :: rest =>
    if hij : j = i then
      match unmapChild i rest with
      | none => none
      | some ⟨rest', hr⟩ => some ⟨(hij ▸ e) :: rest', by subst hij; rw [List.map_cons, ← hr]⟩
    else
      none

private theorem unmapChild_map {ts : List PlanarTree} (i : Fin ts.length)
    (es : List (Edge (ts.get i))) :
    unmapChild i (es.map (Edge.child i)) = some ⟨es, rfl⟩ := by
  induction es with
  | nil => rfl
  | cons a t ih =>
    have h : unmapChild i (Edge.child i a :: t.map (Edge.child i)) =
        (match unmapChild i (t.map (Edge.child i)) with
        | none => none
        | some ⟨rest', hr⟩ => some ⟨a :: rest', by rw [List.map_cons, ← hr]⟩) := by
      simp only [unmapChild, ↓reduceDIte]
      cases unmapChild i (t.map (Edge.child i)) <;> rfl
    exact h.trans (by rw [ih])

private def filterChild {ts : List PlanarTree} (i : Fin ts.length) :
    List (Edge (PlanarTree.node ts)) → List (Edge (ts.get i))
  | [] => []
  | Edge.root :: rest => filterChild i rest
  | Edge.child j e :: rest =>
    if hij : j = i then (hij ▸ e) :: filterChild i rest else filterChild i rest

private theorem filterChild_append {ts : List PlanarTree} (i : Fin ts.length)
    (l1 l2 : List (Edge (PlanarTree.node ts))) :
    filterChild i (l1 ++ l2) = filterChild i l1 ++ filterChild i l2 := by
  induction l1 with
  | nil => rfl
  | cons a t ih =>
    cases a with
    | root => exact ih
    | child j e =>
      simp only [List.cons_append, filterChild]
      split
      · simp [ih]
      · exact ih

private theorem filterChild_map_same {ts : List PlanarTree} (i : Fin ts.length)
    (l : List (Edge (ts.get i))) :
    filterChild i (l.map (Edge.child i)) = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, filterChild, ↓reduceDIte, ih]

private theorem filterChild_map_ne {ts : List PlanarTree} {i j : Fin ts.length} (hne : j ≠ i)
    (l : List (Edge (ts.get j))) :
    filterChild i (l.map (Edge.child j)) = [] := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, filterChild, hne, ↓reduceDIte, ih]

private theorem filterChild_flatMap {ts : List PlanarTree}
    (ess : ∀ k : Fin ts.length, List (Edge (ts.get k)))
    (idxs : List (Fin ts.length)) (i : Fin ts.length) (hnd : idxs.Nodup) (hi : i ∈ idxs) :
    filterChild i (idxs.flatMap (fun k => (ess k).map (Edge.child k))) = ess i := by
  induction idxs with
  | nil => cases hi
  | cons a rest ih =>
    rw [List.flatMap_cons, filterChild_append]
    have hndc := List.nodup_cons.mp hnd
    by_cases hai : a = i
    · subst hai
      rw [filterChild_map_same]
      have hnil : filterChild a (rest.flatMap (fun k => (ess k).map (Edge.child k))) = [] := by
        clear ih hi hnd
        induction rest with
        | nil => rfl
        | cons b bs ihb =>
          rw [List.flatMap_cons, filterChild_append]
          have hba : b ≠ a := fun h => hndc.1 (h ▸ List.mem_cons_self)
          have hna : a ∉ bs := fun h => hndc.1 (List.mem_cons_of_mem b h)
          rw [filterChild_map_ne hba, ihb ⟨hna, (List.nodup_cons.mp hndc.2).2⟩]
          rfl
      rw [hnil, List.append_nil]
    · rw [filterChild_map_ne hai, List.nil_append]
      have hir : i ∈ rest := by
        cases hi with
        | head => exact absurd rfl hai
        | tail _ h => exact h
      exact ih hndc.2 hir

private theorem root_not_mem_flatMap {ts : List PlanarTree}
    (ess : ∀ i : Fin ts.length, List (Edge (ts.get i))) :
    Edge.root ∉ (List.finRange ts.length).flatMap (fun i => (ess i).map (Edge.child i)) := by
  intro hmem
  rw [List.mem_flatMap] at hmem
  rcases hmem with ⟨i, _, hi⟩
  rw [List.mem_map] at hi
  rcases hi with ⟨_, _, he⟩
  cases he

private theorem sizeOf_get_lt {ts : List PlanarTree} (i : Fin ts.length) :
    sizeOf (ts.get i) < sizeOf (PlanarTree.node ts) := by
  have h1 : sizeOf (ts.get i) < sizeOf ts := List.sizeOf_get ts i
  have h2 : sizeOf ts < sizeOf (PlanarTree.node ts) := by simp
  exact Nat.lt_trans h1 h2

private def optionAllFin {n : Nat} {P : Fin n → Type}
    (f : ∀ i : Fin n, Option (P i)) : Option (∀ i : Fin n, P i) :=
  match n with
  | 0 => some (fun i => Fin.elim0 i)
  | _ + 1 =>
    match f ⟨0, Nat.zero_lt_succ _⟩, optionAllFin (fun i => f i.succ) with
    | some x0, some xs =>
      some (fun i =>
        match i with
        | ⟨0, _⟩ => x0
        | ⟨k + 1, hk⟩ => xs ⟨k, Nat.lt_of_succ_lt_succ hk⟩)
    | _, _ => none

private theorem optionAllFin_isSome {n : Nat} {P : Fin n → Type}
    (f : ∀ i : Fin n, Option (P i))
    (h : ∀ i : Fin n, (f i).isSome = true) :
    (optionAllFin f).isSome = true := by
  induction n with
  | zero => rfl
  | succ _ ih =>
    unfold optionAllFin
    have h0 := h ⟨0, Nat.zero_lt_succ _⟩
    have hrest := ih (fun i => f i.succ) (fun i => h i.succ)
    cases hf0 : f ⟨0, Nat.zero_lt_succ _⟩ with
    | none => rw [hf0] at h0; cases h0
    | some _ =>
      cases hfr : optionAllFin (fun i => f i.succ) with
      | none => rw [hfr] at hrest; cases hrest
      | some _ => rfl

private def findCut : ∀ (T : PlanarTree) (es : List (Edge T)) (e : Edge T), Option (Cut T es e)
  | PlanarTree.leaf, es, Edge.root =>
    match listEdgeDecEq es [Edge.root] with
    | isTrue h => some (Cut.cast h.symm Cut.refl)
    | isFalse _ => none
  | PlanarTree.node ts, es, Edge.child i e =>
    match unmapChild i es with
    | none => none
    | some ⟨es', hes⟩ =>
      have _ : sizeOf (ts.get i) < sizeOf (PlanarTree.node ts) := sizeOf_get_lt i
      match findCut (ts.get i) es' e with
      | none => none
      | some c => some (Cut.cast hes.symm (Cut.lift i c))
  | PlanarTree.node ts, es, Edge.root =>
    match listEdgeDecEq es [Edge.root] with
    | isTrue h => some (Cut.cast h.symm Cut.refl)
    | isFalse _ =>
      let ess : ∀ i : Fin ts.length, List (Edge (ts.get i)) := fun i => filterChild i es
      match listEdgeDecEq ((List.finRange ts.length).flatMap (fun i => (ess i).map (Edge.child i))) es with
      | isFalse _ => none
      | isTrue hflat =>
        let subs : Option (∀ i : Fin ts.length, Cut (ts.get i) (ess i) Edge.root) :=
          optionAllFin (fun i =>
            have _ : sizeOf (ts.get i) < sizeOf (PlanarTree.node ts) := sizeOf_get_lt i
            findCut (ts.get i) (ess i) Edge.root)
        match subs with
        | none => none
        | some cs => some (Cut.cast hflat (Cut.rootNode ess cs))
termination_by T _ _ => sizeOf T
decreasing_by all_goals exact sizeOf_get_lt _



private theorem findCut_isSome_congr {T : PlanarTree} {es1 es2 : List (Edge T)} {e : Edge T}
    (h : es1 = es2) (hc : (findCut T es1 e).isSome = true) :
    (findCut T es2 e).isSome = true := by
  subst h; exact hc

private theorem findCut_isSome_of_cut :
    ∀ {T : PlanarTree} {es : List (Edge T)} {e : Edge T},
      Cut T es e → (findCut T es e).isSome = true
  | PlanarTree.leaf, _, _, Cut.refl => by
    rw [findCut]
    cases h : listEdgeDecEq ([Edge.root] : List (Edge PlanarTree.leaf)) [Edge.root] with
    | isTrue _ => rfl
    | isFalse hf => exact absurd rfl hf
  | PlanarTree.node ts, _, _, Cut.refl => by
    rw [findCut]
    cases h : listEdgeDecEq ([Edge.root] : List (Edge (PlanarTree.node ts))) [Edge.root] with
    | isTrue _ => rfl
    | isFalse hf => exact absurd rfl hf
  | PlanarTree.node ts, _, _, Cut.lift i c => by
    rw [findCut, unmapChild_map]
    dsimp only
    have ih := findCut_isSome_of_cut c
    cases hfc : findCut (ts.get i) _ _ with
    | none => rw [hfc] at ih; cases ih
    | some _ => rfl
  | PlanarTree.node ts, _, _, Cut.rootNode ess cs => by
    rw [findCut]
    have hne : (List.finRange ts.length).flatMap (fun i => (ess i).map (Edge.child i)) ≠ [Edge.root] := by
      intro heq
      have hmem : Edge.root ∈ (List.finRange ts.length).flatMap (fun i => (ess i).map (Edge.child i)) := by
        rw [heq]; exact List.mem_cons_self
      exact root_not_mem_flatMap ess hmem
    cases h1 : listEdgeDecEq ((List.finRange ts.length).flatMap (fun i => (ess i).map (Edge.child i))) [Edge.root] with
    | isTrue ht => exact absurd ht hne
    | isFalse _ =>
      have hfilt : ∀ i : Fin ts.length,
          filterChild i ((List.finRange ts.length).flatMap (fun k => (ess k).map (Edge.child k))) = ess i :=
        fun i => filterChild_flatMap ess (List.finRange ts.length) i (List.nodup_finRange _) (List.mem_finRange i)
      have hflat :
          (List.finRange ts.length).flatMap
            (fun i => (filterChild i ((List.finRange ts.length).flatMap (fun k => (ess k).map (Edge.child k)))).map (Edge.child i)) =
          (List.finRange ts.length).flatMap (fun i => (ess i).map (Edge.child i)) := by
        apply list_flatMap_congr
        intro i _; rw [hfilt i]
      have hsub : ∀ (es : List (Edge (PlanarTree.node ts)))
          (ess' : ∀ i : Fin ts.length, List (Edge (ts.get i)))
          (hfl : (List.finRange ts.length).flatMap (fun i => (ess' i).map (Edge.child i)) = es)
          (f : ∀ i : Fin ts.length, Option (Cut (ts.get i) (ess' i) Edge.root))
          (hf : ∀ i : Fin ts.length, (f i).isSome = true),
          (match listEdgeDecEq ((List.finRange ts.length).flatMap (fun i => (ess' i).map (Edge.child i))) es with
            | isFalse _ => none
            | isTrue h2 =>
              match optionAllFin f with
              | none => none
              | some cs' => some (Cut.cast h2 (Cut.rootNode ess' cs'))).isSome = true := by
        intro es ess' hfl f hf
        cases h2 : listEdgeDecEq _ es with
        | isFalse hn => exact absurd hfl hn
        | isTrue _ =>
          have hall := optionAllFin_isSome f hf
          cases ho : optionAllFin f with
          | none => rw [ho] at hall; cases hall
          | some _ => rfl
      exact hsub _ _ hflat _ (fun i => findCut_isSome_congr (hfilt i).symm (findCut_isSome_of_cut (cs i)))

private theorem cut_subsingleton_heq {T : PlanarTree} {es1 es2 : List (Edge T)} {e : Edge T}
    (hes : es1 = es2) (x : Cut T es1 e) (y : Cut T es2 e) : x ≍ y := by
  cases x with
  | refl =>
    cases y with
    | refl => exact HEq.rfl
    | rootNode ess _ =>
      exfalso
      have hmem : Edge.root ∈ (List.finRange _).flatMap (fun i => (ess i).map (Edge.child i)) := by
        rw [← hes]; exact List.mem_cons_self
      exact root_not_mem_flatMap ess hmem
  | lift i c1 =>
    cases y with
    | lift _ c2 =>
      have hes' := map_edge_child_inj hes
      subst hes'
      rw [eq_of_heq (cut_subsingleton_heq rfl c1 c2)]
  | @rootNode ts ess1 h1 =>
    cases y with
    | refl =>
      exfalso
      have hmem : Edge.root ∈ (List.finRange ts.length).flatMap (fun i => (ess1 i).map (Edge.child i)) := by
        rw [hes]; exact List.mem_cons_self
      exact root_not_mem_flatMap ess1 hmem
    | rootNode ess2 h2 =>
      have hess : ess1 = ess2 := by
        funext i
        have hf := congrArg (filterChild i) hes
        rw [filterChild_flatMap ess1 _ i (List.nodup_finRange _) (List.mem_finRange i),
            filterChild_flatMap ess2 _ i (List.nodup_finRange _) (List.mem_finRange i)] at hf
        exact hf
      subst hess
      have hh : h1 = h2 := funext fun i => eq_of_heq (cut_subsingleton_heq rfl (h1 i) (h2 i))
      rw [hh]

private theorem cut_subsingleton {T : PlanarTree} {es : List (Edge T)} {e : Edge T}
    (x y : Cut T es e) : x = y :=
  eq_of_heq (cut_subsingleton_heq rfl x y)

private def splitMap {α β : Type} (f : α → β) :
    ∀ (l : List α) (pre post : List β) (d : β),
      l.map f = pre ++ d :: post →
      { p : List α × α × List α //
          l = p.1 ++ p.2.1 :: p.2.2 ∧
          p.1.map f = pre ∧ f p.2.1 = d ∧ p.2.2.map f = post }
  | [], [], _, _, h => by simp at h
  | [], _ :: _, _, _, h => by simp at h
  | a :: t, [], post, d, h => by
    simp only [List.map_cons, List.nil_append, List.cons.injEq] at h
    exact ⟨([], a, t), rfl, rfl, h.1, h.2⟩
  | a :: t, b :: pre, post, d, h => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
    let recRes := splitMap f t pre post d h.2
    exact ⟨(a :: recRes.1.1, recRes.1.2.1, recRes.1.2.2),
      by simp [recRes.2.1], by simp [h.1, recRes.2.2.1], recRes.2.2.2.1, recRes.2.2.2.2⟩

private def splitFlatMap {α β : Type} (g : α → List β) :
    ∀ (l : List α) (pre post : List β) (d : β),
      l.flatMap g = pre ++ d :: post →
      { p : List α × α × List α × List β × List β //
          l = p.1 ++ p.2.1 :: p.2.2.1 ∧
          g p.2.1 = p.2.2.2.1 ++ d :: p.2.2.2.2 ∧
          pre = p.1.flatMap g ++ p.2.2.2.1 ∧
          post = p.2.2.2.2 ++ p.2.2.1.flatMap g }
  | [], pre, _, _, h => by
    cases pre <;> simp at h
  | a :: t, pre, post, d, h => by
    rw [List.flatMap_cons] at h
    by_cases hlt : pre.length < (g a).length
    · let r := (g a).drop (pre.length + 1)
      have hga_eq : g a = pre ++ d :: r := by
        have htake : (g a ++ t.flatMap g).take pre.length = pre := by
          rw [h, List.take_left]
        have htake2 : (g a ++ t.flatMap g).take pre.length = (g a).take pre.length := by
          rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
        have hpre : (g a).take pre.length = pre := htake2.symm.trans htake
        have hget : (g a ++ t.flatMap g)[pre.length]? = some d := by
          rw [h]; simp
        have hget2 : (g a)[pre.length]? = some d := by
          rw [List.getElem?_append_left hlt] at hget; exact hget
        have hdrop : (g a).drop pre.length = d :: r := by
          have h1 := List.drop_eq_getElem_cons hlt
          have hd : (g a)[pre.length] = d := by
            have h2 := List.getElem?_eq_getElem hlt
            rw [h2] at hget2; exact Option.some.inj hget2
          rw [hd] at h1; exact h1
        rw [← List.take_append_drop pre.length (g a), hpre, hdrop]
      have hpost : post = r ++ t.flatMap g := by
        rw [hga_eq, List.append_assoc, List.cons_append] at h
        have h2 := List.append_cancel_left h
        injection h2 with _ htail
        exact htail.symm
      exact ⟨([], a, t, pre, r), rfl, hga_eq, by simp, hpost⟩
    · have hle : (g a).length ≤ pre.length := Nat.le_of_not_lt hlt
      let pre' := pre.drop (g a).length
      have hpre_eq : pre = g a ++ pre' := by
        have htake : (g a ++ t.flatMap g).take (g a).length = g a := List.take_left
        rw [h, List.take_append_of_le_length hle] at htake
        rw [← List.take_append_drop (g a).length pre, htake]
      have htail : t.flatMap g = pre' ++ d :: post := by
        rw [hpre_eq, List.append_assoc] at h
        exact List.append_cancel_left h
      let recRes := splitFlatMap g t pre' post d htail
      exact ⟨(a :: recRes.1.1, recRes.1.2.1, recRes.1.2.2.1, recRes.1.2.2.2.1, recRes.1.2.2.2.2),
        by simp [recRes.2.1], recRes.2.2.1,
        by rw [List.flatMap_cons, List.append_assoc, ← recRes.2.2.2.1, ← hpre_eq],
        recRes.2.2.2.2⟩

private def cutInvChild {ts : List PlanarTree} {i : Fin ts.length}
    {ds : List (Edge (PlanarTree.node ts))} {e : Edge (ts.get i)} :
    Cut (PlanarTree.node ts) ds (Edge.child i e) →
    Σ ds' : List (Edge (ts.get i)), PLift (ds = ds'.map (Edge.child i)) × Cut (ts.get i) ds' e
  | Cut.lift _ c' => ⟨_, PLift.up rfl, c'⟩

private theorem flatMap_update_eq {α β : Type} [DecidableEq α]
    (l1 l2 : List α) (j : α) (f : α → List β) (newVal : List β)
    (hnd : (l1 ++ j :: l2).Nodup) :
    (l1 ++ j :: l2).flatMap (fun i => if i = j then newVal else f i) =
    l1.flatMap f ++ newVal ++ l2.flatMap f := by
  have hnot1 : j ∉ l1 := by
    intro hmem
    have hsplit := List.nodup_append.mp hnd
    exact hsplit.2.2 j hmem j List.mem_cons_self rfl
  have hnot2 : j ∉ l2 := by
    have hsplit := List.nodup_append.mp hnd
    exact (List.nodup_cons.mp hsplit.2.1).1
  have hf1 : l1.flatMap (fun i => if i = j then newVal else f i) = l1.flatMap f := by
    apply list_flatMap_congr
    intro i hi
    have hij : i ≠ j := fun h => hnot1 (h ▸ hi)
    simp [hij]
  have hf2 : l2.flatMap (fun i => if i = j then newVal else f i) = l2.flatMap f := by
    apply list_flatMap_congr
    intro i hi
    have hij : i ≠ j := fun h => hnot2 (h ▸ hi)
    simp [hij]
  rw [List.flatMap_append, List.flatMap_cons, if_pos rfl, hf1, hf2, List.append_assoc]

private def Cut.compAux {T : PlanarTree} {es ds : List (Edge T)} {e d : Edge T}
    (pre post : List (Edge T)) (hes : es = pre ++ d :: post)
    (c1 : Cut T es e) (c2 : Cut T ds d) : Cut T (pre ++ ds ++ post) e := by
  revert ds d pre post hes c2
  cases c1 with
  | refl =>
    intro ds d pre post hes c2
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hes
      rcases hes with ⟨hd, hpost⟩
      subst hd; subst hpost
      exact Cut.cast (by simp) c2
    | cons _ pre' =>
      simp only [List.cons_append, List.cons.injEq] at hes
      exact absurd (congrArg List.length hes.2) (by simp)
  | @lift ts i es' e' c1' =>
    intro ds d pre post hes c2
    let sp := splitMap (Edge.child i) es' pre post d hes
    have hd : Edge.child i sp.1.2.1 = d := sp.2.2.2.1
    let c2' : Cut (PlanarTree.node ts) ds (Edge.child i sp.1.2.1) := hd.symm ▸ c2
    let inv2 := cutInvChild c2'
    have hds : ds = inv2.1.map (Edge.child i) := inv2.2.1.down
    let res := Cut.compAux sp.1.1 sp.1.2.2 sp.2.1 c1' inv2.2.2
    refine Cut.cast ?_ (Cut.lift i res)
    rw [List.map_append, List.map_append, sp.2.2.1, sp.2.2.2.2, ← hds]
  | @rootNode ts ess hcuts =>
    intro ds d pre post hes c2
    let sp := splitFlatMap (fun i => (ess i).map (Edge.child i)) (List.finRange ts.length) pre post d hes
    let l1 := sp.1.1
    let j := sp.1.2.1
    let l2 := sp.1.2.2.1
    let p_j := sp.1.2.2.2.1
    let q_j := sp.1.2.2.2.2
    let spMap := splitMap (Edge.child j) (ess j) p_j q_j d sp.2.2.1
    have hd : Edge.child j spMap.1.2.1 = d := spMap.2.2.2.1
    let c2' : Cut (PlanarTree.node ts) ds (Edge.child j spMap.1.2.1) := hd.symm ▸ c2
    let inv2 := cutInvChild c2'
    let ds' := inv2.1
    have hds : ds = ds'.map (Edge.child j) := inv2.2.1.down
    let cjNew : Cut (ts.get j) (spMap.1.1 ++ ds' ++ spMap.1.2.2) Edge.root :=
      Cut.compAux spMap.1.1 spMap.1.2.2 spMap.2.1 (hcuts j) inv2.2.2
    let ess' : ∀ i : Fin ts.length, List (Edge (ts.get i)) :=
      fun i => if h : i = j then h ▸ (spMap.1.1 ++ ds' ++ spMap.1.2.2) else ess i
    have hcuts' : ∀ i : Fin ts.length, Cut (ts.get i) (ess' i) Edge.root := by
      intro i
      dsimp only [ess']
      split
      · rename_i hij; subst hij; exact cjNew
      · exact hcuts i
    refine Cut.cast ?_ (Cut.rootNode ess' hcuts')
    have hnd : (l1 ++ j :: l2).Nodup := sp.2.1 ▸ List.nodup_finRange ts.length
    have hmap_fn :
        (fun i => (ess' i).map (Edge.child i)) =
        (fun i => if i = j then (spMap.1.1 ++ ds' ++ spMap.1.2.2).map (Edge.child j)
                  else (ess i).map (Edge.child i)) := by
      funext i
      dsimp only [ess']
      split
      · rename_i hij; subst hij; rfl
      · rfl
    rw [sp.2.1, hmap_fn, flatMap_update_eq l1 l2 j (fun i => (ess i).map (Edge.child i)) _ hnd]
    rw [List.map_append, List.map_append, spMap.2.2.1, spMap.2.2.2.2, ← hds]
    have hp : l1.flatMap (fun i => (ess i).map (Edge.child i)) ++ p_j = pre := sp.2.2.2.1.symm
    have hq : q_j ++ l2.flatMap (fun i => (ess i).map (Edge.child i)) = post := sp.2.2.2.2.symm
    calc _ = (l1.flatMap (fun i => (ess i).map (Edge.child i)) ++ p_j) ++ ds ++
             (q_j ++ l2.flatMap (fun i => (ess i).map (Edge.child i))) := by
           simp only [List.append_assoc]
      _ = pre ++ ds ++ post := by rw [hp, hq]

private def Cut.comp {T : PlanarTree} {pre post ds : List (Edge T)} {d e : Edge T}
    (c1 : Cut T (pre ++ d :: post) e) (c2 : Cut T ds d) : Cut T (pre ++ ds ++ post) e :=
  Cut.compAux pre post rfl c1 c2

private def Cut.ofVertex : ∀ {T : PlanarTree} (v : Vertex T),
    Cut T (vertexInputs v) (vertexOutput v)
  | PlanarTree.node ts, Vertex.root =>
    Cut.cast (flatMap_singleton_eq_map (List.finRange ts.length) (fun i => Edge.child i Edge.root))
      (Cut.rootNode (fun _ => [Edge.root]) (fun _ => Cut.refl))
  | PlanarTree.node _, Vertex.child i v =>
    Cut.lift i (Cut.ofVertex v)

private theorem reachable_findCut_isSome {T : PlanarTree} {es : List (Edge T)} {e : Edge T}
    (h : Reachable T es e) : (findCut T es e).isSome = true := by
  induction h with
  | refl e => exact findCut_isSome_of_cut (Cut.id e)
  | vertex v => exact findCut_isSome_of_cut (Cut.ofVertex v)
  | comp _ _ ih1 ih2 =>
    exact findCut_isSome_of_cut (Cut.comp ((findCut T _ _).get ih1) ((findCut T _ _).get ih2))

private def toCut {T : PlanarTree} {es : List (Edge T)} {e : Edge T}
    (h : Reachable T es e) : Cut T es e :=
  (findCut T es e).get (reachable_findCut_isSome h)

/-! ### 3. Cast-free simultaneous composition `compMany` and `evalCut` -/

private def compMany {P : NSOperad} (pre : List P.Color) (f : P.Op) (gs : List P.Op)
    (h : P.dom f = pre ++ gs.map P.cod) : P.Op :=
  match gs with
  | [] => f
  | g :: gs' =>
    have hf : P.dom f = pre ++ P.cod g :: gs'.map P.cod := by simpa using h
    let f1 := P.comp f g pre (gs'.map P.cod) hf
    have hf1 : P.dom f1 = (pre ++ P.dom g) ++ gs'.map P.cod := P.dom_comp f g pre (gs'.map P.cod) hf
    compMany (pre ++ P.dom g) f1 gs' hf1

private theorem compMany_dom {P : NSOperad} (pre : List P.Color) (f : P.Op) (gs : List P.Op)
    (h : P.dom f = pre ++ gs.map P.cod) :
    P.dom (compMany pre f gs h) = pre ++ gs.flatMap P.dom := by
  induction gs generalizing pre f with
  | nil =>
    simp only [compMany, List.flatMap_nil]
    simpa using h
  | cons g gs' ih =>
    simp only [compMany, List.flatMap_cons]
    rw [ih, List.append_assoc]

private theorem compMany_cod {P : NSOperad} (pre : List P.Color) (f : P.Op) (gs : List P.Op)
    (h : P.dom f = pre ++ gs.map P.cod) :
    P.cod (compMany pre f gs h) = P.cod f := by
  induction gs generalizing pre f with
  | nil => rfl
  | cons g gs' ih =>
    simp only [compMany]
    rw [ih, P.cod_comp]

private theorem compMany_congr {P : NSOperad} {pre1 pre2 : List P.Color} {f1 f2 : P.Op}
    {gs1 gs2 : List P.Op}
    (hpre : pre1 = pre2) (hf : f1 = f2) (hgs : gs1 = gs2)
    (h1 : P.dom f1 = pre1 ++ gs1.map P.cod) (h2 : P.dom f2 = pre2 ++ gs2.map P.cod) :
    compMany pre1 f1 gs1 h1 = compMany pre2 f2 gs2 h2 := by
  subst hpre; subst hf; subst hgs; rfl

private theorem compMany_id {P : NSOperad} (pre : List P.Color) (f : P.Op) (cs : List P.Color)
    (h : P.dom f = pre ++ (cs.map P.id).map P.cod) :
    compMany pre f (cs.map P.id) h = f := by
  induction cs generalizing pre f with
  | nil => rfl
  | cons c cs' ih =>
    simp only [List.map_cons, compMany]
    have hcomp := P.comp_id_right f c pre ((cs'.map P.id).map P.cod) (by simpa using h)
    have hpre : pre ++ P.dom (P.id c) = pre ++ [c] := by rw [P.dom_id]
    have hdom : P.dom f = (pre ++ [c]) ++ (cs'.map P.id).map P.cod := by
      simpa [List.append_assoc, P.cod_id] using h
    rw [compMany_congr hpre hcomp rfl _ hdom]
    exact ih (pre ++ [c]) f hdom

private theorem compMany_comp_left {P : NSOperad}
    (p1 p2 : List P.Color) (f k : P.Op) (gs : List P.Op)
    (h : P.dom f = (p1 ++ P.cod k :: p2) ++ gs.map P.cod)
    (h1 : P.dom (compMany (p1 ++ P.cod k :: p2) f gs h) = p1 ++ P.cod k :: (p2 ++ gs.flatMap P.dom))
    (hfk : P.dom f = p1 ++ P.cod k :: (p2 ++ gs.map P.cod))
    (h2 : P.dom (P.comp f k p1 (p2 ++ gs.map P.cod) hfk) = (p1 ++ P.dom k ++ p2) ++ gs.map P.cod) :
    P.comp (compMany (p1 ++ P.cod k :: p2) f gs h) k p1 (p2 ++ gs.flatMap P.dom) h1 =
    compMany (p1 ++ P.dom k ++ p2) (P.comp f k p1 (p2 ++ gs.map P.cod) hfk) gs h2 := by
  induction gs generalizing p1 p2 f with
  | nil =>
    exact comp_congr rfl rfl rfl rfl _ _
  | cons g gs' ih =>
    simp only [compMany, List.flatMap_cons]
    have hpar := P.comp_assoc_par f k g p1 p2 (gs'.map P.cod)
      (by simpa [List.append_assoc] using hfk)
      (by simpa [List.append_assoc] using h)
      (by rw [P.dom_comp]; simp [List.append_assoc])
      (by rw [P.dom_comp]; simp [List.append_assoc])
    have hf1_dom : P.dom (P.comp f g (p1 ++ P.cod k :: p2) (gs'.map P.cod) (by simpa using h)) =
        (p1 ++ P.cod k :: (p2 ++ P.dom g)) ++ gs'.map P.cod := by
      rw [P.dom_comp]; simp [List.append_assoc]
    have hpre_eq : (p1 ++ P.cod k :: p2) ++ P.dom g = p1 ++ P.cod k :: (p2 ++ P.dom g) := by
      simp [List.append_assoc]
    have hf1_dom0 : P.dom (P.comp f g (p1 ++ P.cod k :: p2) (gs'.map P.cod) (by simpa using h)) =
        ((p1 ++ P.cod k :: p2) ++ P.dom g) ++ gs'.map P.cod := by
      rw [P.dom_comp]
    have hlhs :
        compMany ((p1 ++ P.cod k :: p2) ++ P.dom g)
          (P.comp f g (p1 ++ P.cod k :: p2) (gs'.map P.cod) (by simpa using h)) gs' hf1_dom0 =
        compMany (p1 ++ P.cod k :: (p2 ++ P.dom g))
          (P.comp f g (p1 ++ P.cod k :: p2) (gs'.map P.cod) (by simpa using h)) gs' hf1_dom :=
      compMany_congr hpre_eq rfl rfl hf1_dom0 hf1_dom
    have hstep1 :
        P.comp (compMany ((p1 ++ P.cod k :: p2) ++ P.dom g)
          (P.comp f g (p1 ++ P.cod k :: p2) (gs'.map P.cod) (by simpa using h)) gs' hf1_dom0)
          k p1 (p2 ++ (P.dom g ++ gs'.flatMap P.dom))
          (by rw [compMany_dom]; simp [List.append_assoc]) =
        P.comp (compMany (p1 ++ P.cod k :: (p2 ++ P.dom g))
          (P.comp f g (p1 ++ P.cod k :: p2) (gs'.map P.cod) (by simpa using h)) gs' hf1_dom)
          k p1 ((p2 ++ P.dom g) ++ gs'.flatMap P.dom)
          (by rw [compMany_dom]; simp [List.append_assoc]) :=
      comp_congr hlhs rfl rfl (List.append_assoc p2 (P.dom g) (gs'.flatMap P.dom)).symm _ _
    rw [hstep1]
    rw [ih p1 (p2 ++ P.dom g) (P.comp f g (p1 ++ P.cod k :: p2) (gs'.map P.cod) (by simpa using h)) hf1_dom
      (by rw [compMany_dom]; simp [List.append_assoc])
      (by rw [P.dom_comp]; simp [List.append_assoc])
      (by rw [P.dom_comp]; simp [List.append_assoc])]
    exact compMany_congr (by simp [List.append_assoc]) hpar.symm rfl _ _

private theorem compMany_comp_update {P : NSOperad}
    (pre : List P.Color) (f g k : P.Op) (gs1 gs2 : List P.Op) (p_j q_j : List P.Color)
    (hg : P.dom g = p_j ++ P.cod k :: q_j)
    (h : P.dom f = pre ++ (gs1 ++ g :: gs2).map P.cod)
    (h' : P.dom f = pre ++ (gs1 ++ P.comp g k p_j q_j hg :: gs2).map P.cod)
    (hcomp : P.dom (compMany pre f (gs1 ++ g :: gs2) h) =
      (pre ++ gs1.flatMap P.dom ++ p_j) ++ P.cod k :: (q_j ++ gs2.flatMap P.dom)) :
    compMany pre f (gs1 ++ P.comp g k p_j q_j hg :: gs2) h' =
    P.comp (compMany pre f (gs1 ++ g :: gs2) h) k
      (pre ++ gs1.flatMap P.dom ++ p_j) (q_j ++ gs2.flatMap P.dom) hcomp := by
  induction gs1 generalizing pre f with
  | nil =>
    simp only [List.nil_append, List.flatMap_nil, List.append_nil, compMany]
    have hseq := P.comp_assoc_seq f g k pre (gs2.map P.cod) p_j q_j
      (by simpa using h) hg (by simpa using h')
      (by rw [P.dom_comp, hg]; simp [List.append_assoc])
    have hleft := compMany_comp_left (pre ++ p_j) q_j
      (P.comp f g pre (gs2.map P.cod) (by simpa using h)) k gs2
      (by rw [P.dom_comp, hg]; simp [List.append_assoc])
      (by rw [compMany_dom]; simp [List.append_assoc])
      (by rw [P.dom_comp, hg]; simp [List.append_assoc])
      (by rw [P.dom_comp]; simp [List.append_assoc])
    have hpre1 : pre ++ P.dom (P.comp g k p_j q_j hg) = (pre ++ p_j) ++ P.dom k ++ q_j := by
      rw [P.dom_comp]; simp [List.append_assoc]
    have hpre2 : pre ++ P.dom g = (pre ++ p_j) ++ P.cod k :: q_j := by
      rw [hg]; simp [List.append_assoc]
    rw [compMany_congr hpre1 hseq rfl _ (by rw [P.dom_comp]; simp [List.append_assoc])]
    rw [← hleft]
    exact comp_congr (compMany_congr hpre2.symm rfl rfl _ _) rfl rfl rfl _ _
  | cons a t ih =>
    simp only [List.cons_append, List.flatMap_cons, compMany]
    have hstep := ih (pre ++ P.dom a)
      (P.comp f a pre ((t ++ g :: gs2).map P.cod) (by simpa using h))
      (by rw [P.dom_comp])
      (by rw [P.dom_comp]; simp [P.cod_comp])
      (by rw [compMany_dom]; simp [List.flatMap_append, List.flatMap_cons, hg, List.append_assoc])
    have hfa_eq :
        P.comp f a pre ((t ++ P.comp g k p_j q_j hg :: gs2).map P.cod) (by simpa using h') =
        P.comp f a pre ((t ++ g :: gs2).map P.cod) (by simpa using h) :=
      comp_congr rfl rfl rfl (by simp [P.cod_comp]) _ _
    rw [compMany_congr rfl hfa_eq rfl _ (by rw [P.dom_comp]; simp [P.cod_comp])]
    rw [hstep]
    exact comp_congr rfl rfl (by simp [List.append_assoc]) rfl _ _

private def childLabeling {P : NSOperad} {ts : List PlanarTree}
    (L : TreeLabeling P (PlanarTree.node ts)) (i : Fin ts.length) :
    TreeLabeling P (ts.get i) where
  col e := L.col (Edge.child i e)
  op v := L.op (Vertex.child i v)
  op_dom v := by rw [L.op_dom, vertexInputs, List.map_map]; rfl
  op_cod v := L.op_cod (Vertex.child i v)

private def evalCutPair {P : NSOperad} :
    ∀ {T : PlanarTree} (L : TreeLabeling P T) {es : List (Edge T)} {e : Edge T},
      Cut T es e → { op : P.Op // P.cod op = L.col e }
  | _, L, _, _, Cut.refl => ⟨P.id (L.col Edge.root), P.cod_id _⟩
  | _, L, _, _, Cut.lift i c => evalCutPair (childLabeling L i) c
  | PlanarTree.node ts, L, _, _, Cut.rootNode ess hcuts =>
    let pairs : ∀ i : Fin ts.length, { op : P.Op // P.cod op = L.col (Edge.child i Edge.root) } :=
      fun i =>
        have _ : sizeOf (ts.get i) < sizeOf (PlanarTree.node ts) := sizeOf_get_lt i
        evalCutPair (childLabeling L i) (hcuts i)
    let gs : List P.Op := (List.finRange ts.length).map (fun i => (pairs i).1)
    have hdom : P.dom (L.op Vertex.root) = [] ++ gs.map P.cod := by
      rw [List.nil_append, L.op_dom, vertexInputs, List.map_map, List.map_map]
      apply List.map_congr_left
      intro i _
      exact (pairs i).2.symm
    ⟨compMany [] (L.op Vertex.root) gs hdom, (compMany_cod _ _ _ _).trans (L.op_cod Vertex.root)⟩
termination_by T _ _ _ => sizeOf T
decreasing_by all_goals exact sizeOf_get_lt _

private def evalCut {P : NSOperad} {T : PlanarTree} (L : TreeLabeling P T)
    {es : List (Edge T)} {e : Edge T} (c : Cut T es e) : P.Op :=
  (evalCutPair L c).1

private theorem evalCut_refl {P : NSOperad} {T : PlanarTree} (L : TreeLabeling P T) :
    evalCut L (Cut.refl (T := T)) = P.id (L.col Edge.root) := by
  unfold evalCut; rw [evalCutPair]

private theorem evalCut_lift {P : NSOperad} {ts : List PlanarTree}
    (L : TreeLabeling P (PlanarTree.node ts)) (i : Fin ts.length)
    {es : List (Edge (ts.get i))} {e : Edge (ts.get i)} (c : Cut (ts.get i) es e) :
    evalCut L (Cut.lift i c) = evalCut (childLabeling L i) c := by
  unfold evalCut; rw [evalCutPair]

private theorem evalCut_rootNode {P : NSOperad} {ts : List PlanarTree}
    (L : TreeLabeling P (PlanarTree.node ts))
    (ess : ∀ i : Fin ts.length, List (Edge (ts.get i)))
    (hcuts : ∀ i : Fin ts.length, Cut (ts.get i) (ess i) Edge.root)
    (hdom : P.dom (L.op Vertex.root) =
      [] ++ ((List.finRange ts.length).map (fun i => evalCut (childLabeling L i) (hcuts i))).map P.cod) :
    evalCut L (Cut.rootNode ess hcuts) =
    compMany [] (L.op Vertex.root)
      ((List.finRange ts.length).map (fun i => evalCut (childLabeling L i) (hcuts i))) hdom := by
  unfold evalCut; rw [evalCutPair]

private theorem evalCut_cod {P : NSOperad} {T : PlanarTree} (L : TreeLabeling P T)
    {es : List (Edge T)} {e : Edge T} (c : Cut T es e) :
    P.cod (evalCut L c) = L.col e :=
  (evalCutPair L c).2

private theorem evalCut_dom {P : NSOperad} {T : PlanarTree} (L : TreeLabeling P T)
    {es : List (Edge T)} {e : Edge T} (c : Cut T es e) :
    P.dom (evalCut L c) = es.map L.col := by
  induction c with
  | refl => rw [evalCut_refl]; exact P.dom_id _
  | lift i _ ih =>
    rw [evalCut_lift, ih (childLabeling L i), List.map_map]
    rfl
  | @rootNode ts ess hcuts ih =>
    have hdom : P.dom (L.op Vertex.root) =
        [] ++ ((List.finRange ts.length).map (fun i => evalCut (childLabeling L i) (hcuts i))).map P.cod := by
      rw [List.nil_append, L.op_dom, vertexInputs, List.map_map, List.map_map]
      apply List.map_congr_left
      intro i _; exact (evalCut_cod (childLabeling L i) (hcuts i)).symm
    rw [evalCut_rootNode L ess hcuts hdom, compMany_dom, List.nil_append, flatMap_map_eq, map_flatMap_eq]
    apply list_flatMap_congr
    intro i _
    rw [ih i (childLabeling L i), List.map_map]
    rfl

private theorem evalCut_cast {P : NSOperad} {T : PlanarTree} (L : TreeLabeling P T)
    {es1 es2 : List (Edge T)} {e : Edge T} (h : es1 = es2) (c : Cut T es1 e) :
    evalCut L (Cut.cast h c) = evalCut L c := by
  subst h; rfl

private theorem evalCut_id {P : NSOperad} {T : PlanarTree} (L : TreeLabeling P T) (e : Edge T) :
    evalCut L (Cut.id e) = P.id (L.col e) := by
  induction e with
  | root => exact evalCut_refl L
  | child i _ ih => rw [Cut.id, evalCut_lift]; exact ih (childLabeling L i)

private theorem evalCut_ofVertex {P : NSOperad} {T : PlanarTree} (L : TreeLabeling P T)
    (v : Vertex T) :
    evalCut L (Cut.ofVertex v) = L.op v := by
  induction v with
  | @root ts =>
    change evalCut L (Cut.cast _ (Cut.rootNode _ _)) = L.op Vertex.root
    refine (evalCut_cast L _ _).trans ?_
    have hdom : P.dom (L.op Vertex.root) =
        [] ++ ((List.finRange ts.length).map (fun i => evalCut (childLabeling L i) Cut.refl)).map P.cod := by
      rw [List.nil_append, L.op_dom, vertexInputs, List.map_map, List.map_map]
      apply List.map_congr_left
      intro i _; exact (evalCut_cod (childLabeling L i) Cut.refl).symm
    rw [evalCut_rootNode L _ _ hdom]
    have hgs : (List.finRange ts.length).map (fun i => evalCut (childLabeling L i) Cut.refl) =
        ((List.finRange ts.length).map (fun i => L.col (Edge.child i Edge.root))).map P.id := by
      rw [List.map_map]
      apply List.map_congr_left
      intro i _; exact evalCut_refl (childLabeling L i)
    rw [compMany_congr rfl rfl hgs _ (by rw [← hgs]; exact hdom)]
    exact compMany_id [] (L.op Vertex.root) _ _
  | child i _ ih =>
    change evalCut L (Cut.lift i (Cut.ofVertex _)) = L.op (Vertex.child i _)
    rw [evalCut_lift]
    exact ih (childLabeling L i)

private theorem evalCut_cast_cod {P : NSOperad} {T : PlanarTree} (L : TreeLabeling P T)
    {es : List (Edge T)} {e1 e2 : Edge T} (h : e1 = e2) (c : Cut T es e1) :
    evalCut L (h ▸ c) = evalCut L c := by
  subst h; rfl

private theorem evalCut_compAux {P : NSOperad} {T : PlanarTree} (L : TreeLabeling P T)
    {es ds : List (Edge T)} {e d : Edge T}
    (pre post : List (Edge T)) (hes : es = pre ++ d :: post)
    (c1 : Cut T es e) (c2 : Cut T ds d)
    (hP : P.dom (evalCut L c1) = pre.map L.col ++ P.cod (evalCut L c2) :: post.map L.col) :
    evalCut L (Cut.compAux pre post hes c1 c2) =
    P.comp (evalCut L c1) (evalCut L c2) (pre.map L.col) (post.map L.col) hP := by
  cases c1 with
  | refl =>
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hes
      rcases hes with ⟨hd, hpost⟩
      subst hd; subst hpost
      have hcut : Cut.compAux [] [] hes Cut.refl c2 = Cut.cast (by simp) c2 :=
        cut_subsingleton _ _
      rw [hcut, evalCut_cast]
      have hcod : P.cod (evalCut L c2) = L.col Edge.root := evalCut_cod L c2
      have hid : evalCut L (Cut.refl (T := T)) = P.id (P.cod (evalCut L c2)) := by
        rw [evalCut_refl, hcod]
      rw [comp_congr hid rfl rfl rfl _ (by rw [P.dom_id]; rfl)]
      exact (P.comp_id_left (evalCut L c2) _).symm
    | cons _ pre' =>
      simp only [List.cons_append, List.cons.injEq] at hes
      exact absurd (congrArg List.length hes.2) (by simp)
  | @lift ts i es' e' c1' =>
    let sp := splitMap (Edge.child i) es' pre post d hes
    have hd : Edge.child i sp.1.2.1 = d := sp.2.2.2.1
    let c2' : Cut (PlanarTree.node ts) ds (Edge.child i sp.1.2.1) := hd.symm ▸ c2
    let inv2 := cutInvChild c2'
    have hds : ds = inv2.1.map (Edge.child i) := inv2.2.1.down
    let res := Cut.compAux sp.1.1 sp.1.2.2 sp.2.1 c1' inv2.2.2
    have hcast_eq : (sp.1.1 ++ inv2.1 ++ sp.1.2.2).map (Edge.child i) = pre ++ ds ++ post := by
      rw [List.map_append, List.map_append, sp.2.2.1, sp.2.2.2.2, ← hds]
    have hcut : Cut.compAux pre post hes (Cut.lift i c1') c2 = Cut.cast hcast_eq (Cut.lift i res) :=
      cut_subsingleton _ _
    rw [hcut, evalCut_cast, evalCut_lift]
    have hpre : sp.1.1.map (childLabeling L i).col = pre.map L.col := by
      have h1 := congrArg (List.map L.col) sp.2.2.1
      rw [← h1, List.map_map]; rfl
    have hpost : sp.1.2.2.map (childLabeling L i).col = post.map L.col := by
      have h1 := congrArg (List.map L.col) sp.2.2.2.2
      rw [← h1, List.map_map]; rfl
    have hc2_eq : evalCut (childLabeling L i) inv2.2.2 = evalCut L c2 := by
      have h1 : evalCut L c2' = evalCut L c2 := evalCut_cast_cod L hd.symm c2
      have h2 : Cut.cast hds.symm (Cut.lift i inv2.2.2) = c2' := cut_subsingleton _ _
      rw [← h1, ← h2, evalCut_cast, evalCut_lift]
    have hP' : P.dom (evalCut (childLabeling L i) c1') =
        sp.1.1.map (childLabeling L i).col ++ P.cod (evalCut (childLabeling L i) inv2.2.2) ::
        sp.1.2.2.map (childLabeling L i).col := by
      rw [hpre, hpost, hc2_eq, ← evalCut_lift L i c1']; exact hP
    rw [evalCut_compAux (childLabeling L i) sp.1.1 sp.1.2.2 sp.2.1 c1' inv2.2.2 hP']
    exact comp_congr (evalCut_lift L i c1').symm hc2_eq hpre hpost _ _
  | @rootNode ts ess hcuts =>
    let sp := splitFlatMap (fun i => (ess i).map (Edge.child i)) (List.finRange ts.length) pre post d hes
    let l1 := sp.1.1
    let j := sp.1.2.1
    let l2 := sp.1.2.2.1
    let p_j := sp.1.2.2.2.1
    let q_j := sp.1.2.2.2.2
    let spMap := splitMap (Edge.child j) (ess j) p_j q_j d sp.2.2.1
    have hd : Edge.child j spMap.1.2.1 = d := spMap.2.2.2.1
    let c2' : Cut (PlanarTree.node ts) ds (Edge.child j spMap.1.2.1) := hd.symm ▸ c2
    let inv2 := cutInvChild c2'
    let ds' := inv2.1
    have hds : ds = ds'.map (Edge.child j) := inv2.2.1.down
    let cjNew : Cut (ts.get j) (spMap.1.1 ++ ds' ++ spMap.1.2.2) Edge.root :=
      Cut.compAux spMap.1.1 spMap.1.2.2 spMap.2.1 (hcuts j) inv2.2.2
    let ess' : ∀ i : Fin ts.length, List (Edge (ts.get i)) :=
      fun i => if h : i = j then h ▸ (spMap.1.1 ++ ds' ++ spMap.1.2.2) else ess i
    let hcuts' : ∀ i : Fin ts.length, Cut (ts.get i) (ess' i) Edge.root := fun i =>
      if h : i = j then
        by subst h; exact Cut.cast (by dsimp only [ess']; rw [dif_pos rfl]) cjNew
      else
        Cut.cast (by dsimp only [ess']; rw [dif_neg h]) (hcuts i)
    have hnd : (l1 ++ j :: l2).Nodup := sp.2.1 ▸ List.nodup_finRange ts.length
    have hp : l1.flatMap (fun i => (ess i).map (Edge.child i)) ++ p_j = pre := sp.2.2.2.1.symm
    have hq : q_j ++ l2.flatMap (fun i => (ess i).map (Edge.child i)) = post := sp.2.2.2.2.symm
    have hcast_eq : (List.finRange ts.length).flatMap (fun i => (ess' i).map (Edge.child i)) = pre ++ ds ++ post := by
      have hmap_fn :
          (fun i => (ess' i).map (Edge.child i)) =
          (fun i => if i = j then (spMap.1.1 ++ ds' ++ spMap.1.2.2).map (Edge.child j)
                    else (ess i).map (Edge.child i)) := by
        funext i; dsimp only [ess']; split
        · rename_i hij; subst hij; rfl
        · rfl
      rw [sp.2.1, hmap_fn, flatMap_update_eq l1 l2 j (fun i => (ess i).map (Edge.child i)) _ hnd]
      rw [List.map_append, List.map_append, spMap.2.2.1, spMap.2.2.2.2, ← hds]
      calc _ = (l1.flatMap (fun i => (ess i).map (Edge.child i)) ++ p_j) ++ ds ++
               (q_j ++ l2.flatMap (fun i => (ess i).map (Edge.child i))) := by
             simp only [List.append_assoc]
        _ = pre ++ ds ++ post := by rw [hp, hq]
    have hcut : Cut.compAux pre post hes (Cut.rootNode ess hcuts) c2 = Cut.cast hcast_eq (Cut.rootNode ess' hcuts') :=
      cut_subsingleton _ _
    rw [hcut, evalCut_cast]
    have hc2_eq : evalCut (childLabeling L j) inv2.2.2 = evalCut L c2 := by
      have h1 : evalCut L c2' = evalCut L c2 := evalCut_cast_cod L hd.symm c2
      have h2 : Cut.cast hds.symm (Cut.lift j inv2.2.2) = c2' := cut_subsingleton _ _
      rw [← h1, ← h2, evalCut_cast, evalCut_lift]
    have hPj : P.dom (evalCut (childLabeling L j) (hcuts j)) =
        spMap.1.1.map (childLabeling L j).col ++ P.cod (evalCut (childLabeling L j) inv2.2.2) ::
        spMap.1.2.2.map (childLabeling L j).col := by
      have h1 := congrArg (List.map (childLabeling L j).col) spMap.2.1
      rw [evalCut_dom, evalCut_cod, h1, List.map_append, List.map_cons]
    have hih := evalCut_compAux (childLabeling L j) spMap.1.1 spMap.1.2.2 spMap.2.1 (hcuts j) inv2.2.2 hPj
    let gs1 : List P.Op := l1.map (fun i => evalCut (childLabeling L i) (hcuts i))
    let gs2 : List P.Op := l2.map (fun i => evalCut (childLabeling L i) (hcuts i))
    let gj : P.Op := evalCut (childLabeling L j) (hcuts j)
    let k : P.Op := evalCut (childLabeling L j) inv2.2.2
    have hgs_old : (List.finRange ts.length).map (fun i => evalCut (childLabeling L i) (hcuts i)) =
        gs1 ++ gj :: gs2 := by
      rw [sp.2.1, List.map_append, List.map_cons]
    have hnot1 : j ∉ l1 := by
      intro hm; exact (List.nodup_append.mp hnd).2.2 j hm j List.mem_cons_self rfl
    have hnot2 : j ∉ l2 := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
    have hgs_new :
        (List.finRange ts.length).map (fun i => evalCut (childLabeling L i) (hcuts' i)) =
        gs1 ++ P.comp gj k (spMap.1.1.map (childLabeling L j).col) (spMap.1.2.2.map (childLabeling L j).col) hPj :: gs2 := by
      rw [sp.2.1, List.map_append, List.map_cons]
      have hl1 : l1.map (fun i => evalCut (childLabeling L i) (hcuts' i)) = gs1 := by
        apply List.map_congr_left
        intro i hi
        have hij : i ≠ j := fun he => hnot1 (he ▸ hi)
        have hc : evalCut (childLabeling L i) (hcuts' i) = evalCut (childLabeling L i) (hcuts i) := by
          dsimp only [hcuts']; rw [dif_neg hij]; exact evalCut_cast _ _ _
        exact hc
      have hl2 : l2.map (fun i => evalCut (childLabeling L i) (hcuts' i)) = gs2 := by
        apply List.map_congr_left
        intro i hi
        have hij : i ≠ j := fun he => hnot2 (he ▸ hi)
        have hc : evalCut (childLabeling L i) (hcuts' i) = evalCut (childLabeling L i) (hcuts i) := by
          dsimp only [hcuts']; rw [dif_neg hij]; exact evalCut_cast _ _ _
        exact hc
      have hj : evalCut (childLabeling L j) (hcuts' j) =
          P.comp gj k (spMap.1.1.map (childLabeling L j).col) (spMap.1.2.2.map (childLabeling L j).col) hPj := by
        dsimp only [hcuts']; rw [dif_pos rfl, evalCut_cast]; exact hih
      rw [hl1, hl2, hj]
    have hpre_eq : [] ++ gs1.flatMap P.dom ++ spMap.1.1.map (childLabeling L j).col = pre.map L.col := by
      have hp' := congrArg (List.map L.col) hp.symm
      have h2 := congrArg (List.map L.col) spMap.2.2.1
      rw [List.nil_append, hp', List.map_append, map_flatMap_eq, ← h2, List.map_map]
      congr 1
      rw [flatMap_map_eq]
      apply list_flatMap_congr
      intro i _
      rw [evalCut_dom, List.map_map]; rfl
    have hpost_eq : spMap.1.2.2.map (childLabeling L j).col ++ gs2.flatMap P.dom = post.map L.col := by
      have hq' := congrArg (List.map L.col) hq.symm
      have h2 := congrArg (List.map L.col) spMap.2.2.2.2
      rw [hq', List.map_append, map_flatMap_eq, ← h2, List.map_map]
      congr 1
      rw [flatMap_map_eq]
      apply list_flatMap_congr
      intro i _
      rw [evalCut_dom, List.map_map]; rfl
    have hdom_old : P.dom (L.op Vertex.root) = [] ++ (gs1 ++ gj :: gs2).map P.cod := by
      rw [← hgs_old, List.nil_append, L.op_dom, vertexInputs, List.map_map, List.map_map]
      apply List.map_congr_left
      intro i _; exact (evalCut_cod (childLabeling L i) (hcuts i)).symm
    have hdom_new : P.dom (L.op Vertex.root) =
        [] ++ (gs1 ++ P.comp gj k (spMap.1.1.map (childLabeling L j).col) (spMap.1.2.2.map (childLabeling L j).col) hPj :: gs2).map P.cod := by
      simpa [P.cod_comp] using hdom_old
    have hdom_lhs : P.dom (L.op Vertex.root) =
        [] ++ ((List.finRange ts.length).map (fun i =>
          evalCut (childLabeling L i) (hcuts' i))).map P.cod := by
      rw [hgs_new]; exact hdom_new
    have hdom_rhs : P.dom (L.op Vertex.root) =
        [] ++ ((List.finRange ts.length).map (fun i => evalCut (childLabeling L i) (hcuts i))).map P.cod := by
      rw [hgs_old]; exact hdom_old
    have hrhs := evalCut_rootNode L ess hcuts hdom_rhs
    rw [evalCut_rootNode L _ _ hdom_lhs]
    rw [compMany_congr rfl rfl hgs_new _ hdom_new]
    rw [compMany_comp_update [] (L.op Vertex.root) gj k gs1 gs2 _ _ hPj hdom_old hdom_new
      (by rw [hpre_eq, hpost_eq, compMany_congr rfl rfl hgs_old.symm hdom_old hdom_rhs, ← hrhs]; dsimp only [k]; rw [hc2_eq]; exact hP)]
    exact comp_congr ((compMany_congr rfl rfl hgs_old.symm _ _).trans hrhs.symm) hc2_eq hpre_eq hpost_eq _ _

/-! ### 4. Universal property of `freeOperad T` (Strict Dendroidal Segal Theorem) -/

private def extractLabeling {P : NSOperad} {T : PlanarTree}
    (φ : NSOperadHom (freeOperad T) P) : TreeLabeling P T where
  col := φ.onColor
  op v := φ.onOp ⟨(vertexInputs v, vertexOutput v), Reachable.vertex v⟩
  op_dom v := φ.map_dom ⟨(vertexInputs v, vertexOutput v), Reachable.vertex v⟩
  op_cod v := φ.map_cod ⟨(vertexInputs v, vertexOutput v), Reachable.vertex v⟩

private def extendLabeling {P : NSOperad} {T : PlanarTree}
    (L : TreeLabeling P T) : NSOperadHom (freeOperad T) P where
  onColor := L.col
  onOp f := evalCut L (toCut f.2)
  map_dom f := evalCut_dom L (toCut f.2)
  map_cod f := evalCut_cod L (toCut f.2)
  map_id e := by
    have heq : toCut (Reachable.refl e) = Cut.id e := cut_subsingleton _ _
    exact (congrArg (evalCut L) heq).trans (evalCut_id L e)
  map_comp f g pre post h h' := by
    show evalCut L (toCut (Reachable.comp (h ▸ f.2) g.2)) = _
    have hto : toCut (Reachable.comp (h ▸ f.2) g.2) =
        Cut.compAux pre post h (toCut f.2) (toCut g.2) := cut_subsingleton _ _
    exact (congrArg (evalCut L) hto).trans (evalCut_compAux L pre post h (toCut f.2) (toCut g.2) h')

private theorem hom_eq_extend_extract {P : NSOperad} {T : PlanarTree}
    (φ : NSOperadHom (freeOperad T) P) :
    extendLabeling (extractLabeling φ) = φ := by
  apply nsOperadHom_ext
  · intro _; rfl
  rintro ⟨⟨es, e⟩, h⟩
  dsimp only at h
  induction h with
  | refl e =>
    show evalCut (extractLabeling φ) (toCut (Reachable.refl e)) = φ.onOp ((freeOperad T).id e)
    have heq : toCut (Reachable.refl e) = Cut.id e := cut_subsingleton _ _
    rw [heq, evalCut_id]
    exact (φ.map_id e).symm
  | vertex v =>
    show evalCut (extractLabeling φ) (toCut (Reachable.vertex v)) =
      φ.onOp ⟨(vertexInputs v, vertexOutput v), Reachable.vertex v⟩
    have heq : toCut (Reachable.vertex v) = Cut.ofVertex v := cut_subsingleton _ _
    rw [heq, evalCut_ofVertex]
    rfl
  | @comp pre post ds d e h1 h2 ih1 ih2 =>
    show evalCut (extractLabeling φ) (toCut (Reachable.comp h1 h2)) =
      φ.onOp ((freeOperad T).comp ⟨(pre ++ d :: post, e), h1⟩ ⟨(ds, d), h2⟩ pre post rfl)
    have heq : toCut (Reachable.comp h1 h2) =
        Cut.compAux pre post rfl (toCut h1) (toCut h2) := cut_subsingleton _ _
    rw [heq]
    have hP : P.dom (evalCut (extractLabeling φ) (toCut h1)) =
        pre.map φ.onColor ++ P.cod (evalCut (extractLabeling φ) (toCut h2)) :: post.map φ.onColor := by
      rw [evalCut_dom, evalCut_cod, List.map_append, List.map_cons]; rfl
    rw [evalCut_compAux (extractLabeling φ) pre post rfl (toCut h1) (toCut h2) hP]
    have hdom1 := φ.map_dom ⟨(pre ++ d :: post, e), h1⟩
    have hcod2 := φ.map_cod ⟨(ds, d), h2⟩
    rw [φ.map_comp ⟨(pre ++ d :: post, e), h1⟩ ⟨(ds, d), h2⟩ pre post rfl
      (by rw [hdom1, hcod2]; simp [freeOperad])]
    exact comp_congr ih1 ih2 rfl rfl _ _

private theorem extract_extend {P : NSOperad} {T : PlanarTree}
    (L : TreeLabeling P T) :
    extractLabeling (extendLabeling L) = L := by
  apply treeLabeling_ext
  · intro _; rfl
  intro v
  show evalCut L (toCut (Reachable.vertex v)) = L.op v
  have heq : toCut (Reachable.vertex v) = Cut.ofVertex v := cut_subsingleton _ _
  rw [heq, evalCut_ofVertex]

private def segalBij (P : NSOperad) (T : PlanarTree) :
    Bij ((nerve P).obj T) (TreeLabeling P T) where
  toFun := extractLabeling
  invFun := extendLabeling
  left_inv := hom_eq_extend_extract
  right_inv := extract_extend

/-! ### 5. Full and faithful planar dendroidal nerve (`nerveHom_faithful`, `nerveHom_full`) -/

private abbrev corolla (k : Nat) : PlanarTree :=
  PlanarTree.node (List.replicate k PlanarTree.leaf)

private theorem vertexInputs_root (ts : List PlanarTree) :
    vertexInputs (T := PlanarTree.node ts) Vertex.root =
    (List.finRange ts.length).map (fun i => Edge.child i Edge.root) := rfl

private theorem edge_child_root_eq {ts : List PlanarTree} {i j : Fin ts.length} (h : i = j) :
    Edge.child (ts := ts) i Edge.root = Edge.child (ts := ts) j Edge.root := by
  subst h; rfl

private theorem get_replicate {α : Type} {k : Nat} {a : α} (i : Fin (List.replicate k a).length) :
    (List.replicate k a).get i = a := by
  simp

private def fromColor {P : NSOperad} (c : P.Color) : (nerve P).obj PlanarTree.leaf :=
  extendLabeling
    { col := fun _ => c
      op := fun v => (by cases v)
      op_dom := fun v => (by cases v)
      op_cod := fun v => (by cases v) }

private def edgeIncl {T : PlanarTree} (e : Edge T) : ΩpHom PlanarTree.leaf T :=
  extendLabeling (P := freeOperad T)
    { col := fun _ => e
      op := fun v => (by cases v)
      op_dom := fun v => (by cases v)
      op_cod := fun v => (by cases v) }

private def finCorolla (k : Nat) (i : Fin (List.replicate k PlanarTree.leaf).length) : Fin k :=
  ⟨i.val, by have hl := i.isLt; simp at hl; exact hl⟩

private def fromOpLabeling {P : NSOperad} (f : P.Op) : TreeLabeling P (corolla (P.dom f).length) where
  col
    | Edge.root => P.cod f
    | Edge.child i _ => (P.dom f).get (finCorolla (P.dom f).length i)
  op
    | Vertex.root => f
    | Vertex.child i v' => by
      have hleaf := get_replicate i
      rw [hleaf] at v'; cases v'
  op_dom
    | Vertex.root => by
      symm
      apply List.ext_getElem
      · simp [corolla, vertexInputs]
      · intro i hi1 hi2
        simp [corolla, vertexInputs, finCorolla, List.get_eq_getElem]
    | Vertex.child i v' => by
      have hleaf := get_replicate i
      rw [hleaf] at v'; cases v'
  op_cod
    | Vertex.root => rfl
    | Vertex.child i v' => by
      have hleaf := get_replicate i
      rw [hleaf] at v'; cases v'

private def fromOp {P : NSOperad} (f : P.Op) : (nerve P).obj (corolla (P.dom f).length) :=
  extendLabeling (fromOpLabeling f)

private theorem fromOp_root {P : NSOperad} (f : P.Op) :
    (fromOp f).onOp ⟨(vertexInputs (T := corolla (P.dom f).length) Vertex.root, Edge.root),
      Reachable.vertex Vertex.root⟩ = f :=
  congrArg (fun L => L.op Vertex.root) (extract_extend (fromOpLabeling f))

private theorem nerveHom_faithful {P Q : NSOperad} {F G : NSOperadHom P Q}
    (h : nerveHom F = nerveHom G) : F = G := by
  apply nsOperadHom_ext
  · intro c
    exact congrArg (fun α => (α.app PlanarTree.leaf (fromColor c)).onColor Edge.root) h
  · intro f
    have happ := congrArg (fun α =>
      (α.app (corolla (P.dom f).length) (fromOp f)).onOp
        ⟨(vertexInputs (T := corolla (P.dom f).length) Vertex.root, Edge.root),
         Reachable.vertex Vertex.root⟩) h
    simp only [nerveHom, NSOperadHom.comp, fromOp_root] at happ
    exact happ

private theorem app_onColor_eq {P Q : NSOperad} (α : PlanarDendSetHom (nerve P) (nerve Q))
    {T : PlanarTree} (φ : (nerve P).obj T) (e : Edge T) :
    (α.app T φ).onColor e = (α.app PlanarTree.leaf (fromColor (φ.onColor e))).onColor Edge.root := by
  have hcomp : NSOperadHom.comp φ (edgeIncl e) = fromColor (φ.onColor e) := by
    rw [← hom_eq_extend_extract (NSOperadHom.comp φ (edgeIncl e))]
    apply congrArg extendLabeling
    apply treeLabeling_ext
    · intro x; cases x; rfl
    · intro v; cases v
  have hnat := α.naturality (edgeIncl e) φ
  change α.app PlanarTree.leaf (NSOperadHom.comp φ (edgeIncl e)) =
    NSOperadHom.comp (α.app T φ) (edgeIncl e) at hnat
  rw [hcomp] at hnat
  exact (congrArg (fun ψ => ψ.onColor Edge.root) hnat).symm

private def degen1Labeling : TreeLabeling (freeOperad PlanarTree.leaf) (corolla 1) where
  col _ := Edge.root
  op
    | Vertex.root => ⟨([Edge.root], Edge.root), Reachable.refl Edge.root⟩
    | Vertex.child i v' => by have hleaf := get_replicate i; rw [hleaf] at v'; cases v'
  op_dom
    | Vertex.root => rfl
    | Vertex.child i v' => by have hleaf := get_replicate i; rw [hleaf] at v'; cases v'
  op_cod
    | Vertex.root => rfl
    | Vertex.child i v' => by have hleaf := get_replicate i; rw [hleaf] at v'; cases v'

private def degen1 : ΩpHom (corolla 1) PlanarTree.leaf :=
  extendLabeling (P := freeOperad PlanarTree.leaf) degen1Labeling

private def vertexInclLabeling {T : PlanarTree} (v : Vertex T) :
    TreeLabeling (freeOperad T) (corolla (vertexInputs v).length) where
  col
    | Edge.root => vertexOutput v
    | Edge.child i _ => (vertexInputs v).get (finCorolla (vertexInputs v).length i)
  op
    | Vertex.root => ⟨(vertexInputs v, vertexOutput v), Reachable.vertex v⟩
    | Vertex.child i w' => by have hleaf := get_replicate i; rw [hleaf] at w'; cases w'
  op_dom
    | Vertex.root => by
      change vertexInputs v = (vertexInputs (T := corolla (vertexInputs v).length) Vertex.root).map
        (fun e : Edge (corolla (vertexInputs v).length) =>
          match e with
          | Edge.root => vertexOutput v
          | Edge.child i _ => (vertexInputs v).get (finCorolla (vertexInputs v).length i))
      symm
      apply List.ext_getElem
      · simp [corolla, vertexInputs]
      · intro i hi1 hi2
        simp [corolla, vertexInputs, finCorolla, List.get_eq_getElem]
    | Vertex.child i w' => by have hleaf := get_replicate i; rw [hleaf] at w'; cases w'
  op_cod
    | Vertex.root => rfl
    | Vertex.child i w' => by have hleaf := get_replicate i; rw [hleaf] at w'; cases w'

private def vertexIncl {T : PlanarTree} (v : Vertex T) :
    ΩpHom (corolla (vertexInputs v).length) T :=
  extendLabeling (P := freeOperad T) (vertexInclLabeling v)

private theorem vertexIncl_root {T : PlanarTree} (v : Vertex T) :
    (vertexIncl v).onOp ⟨(vertexInputs (T := corolla (vertexInputs v).length) Vertex.root, Edge.root),
      Reachable.vertex Vertex.root⟩ =
    ⟨(vertexInputs v, vertexOutput v), Reachable.vertex v⟩ :=
  congrArg (fun L => L.op Vertex.root) (extract_extend (vertexInclLabeling v))

private def graftChildren (pLen dLen qLen : Nat) : List PlanarTree :=
  List.replicate pLen PlanarTree.leaf ++ corolla dLen :: List.replicate qLen PlanarTree.leaf

private abbrev graftTree (pLen dLen qLen : Nat) : PlanarTree :=
  PlanarTree.node (graftChildren pLen dLen qLen)

private def graftIdx (pLen dLen qLen : Nat) : Fin (graftChildren pLen dLen qLen).length :=
  ⟨pLen, by simp [graftChildren]⟩

private theorem graftChildren_get_lt {pLen dLen qLen : Nat}
    (i : Fin (graftChildren pLen dLen qLen).length) (hi : i.val < pLen) :
    (graftChildren pLen dLen qLen).get i = PlanarTree.leaf := by
  rw [List.get_eq_getElem]
  simp only [graftChildren]
  rw [List.getElem_append_left (by simp [hi])]
  simp

private theorem graftChildren_get_eq (pLen dLen qLen : Nat) :
    (graftChildren pLen dLen qLen).get (graftIdx pLen dLen qLen) = corolla dLen := by
  simp only [graftChildren, graftIdx]
  rw [List.get_eq_getElem, List.getElem_append_right (by simp)]
  simp

private theorem getElem_cons_replicate {α : Type} (x a : α) (q k : Nat) (hk : 0 < k)
    (hlt : k < (x :: List.replicate q a).length) :
    (x :: List.replicate q a)[k] = a := by
  cases k with
  | zero => omega
  | succ m => simp [List.getElem_cons_succ]

private theorem graftChildren_get_gt {pLen dLen qLen : Nat}
    (i : Fin (graftChildren pLen dLen qLen).length) (hi : pLen < i.val) :
    (graftChildren pLen dLen qLen).get i = PlanarTree.leaf := by
  rw [List.get_eq_getElem]
  simp only [graftChildren]
  rw [List.getElem_append_right (by simp; omega)]
  exact getElem_cons_replicate _ _ _ _ (by simp; omega) _

private def graftInnerVertex (pLen dLen qLen : Nat) : Vertex (graftTree pLen dLen qLen) :=
  Vertex.child (graftIdx pLen dLen qLen)
    ((graftChildren_get_eq pLen dLen qLen).symm ▸ Vertex.root)

private def graftEdgeMap {P : NSOperad} (pre post ds : List P.Color) (d c : P.Color) :
    Edge (graftTree pre.length ds.length post.length) → P.Color
  | Edge.root => c
  | Edge.child i e =>
    if hlt : i.val < pre.length then
      pre.get ⟨i.val, hlt⟩
    else if heq : i.val = pre.length then
      have hcor : (graftChildren pre.length ds.length post.length).get i = corolla ds.length := by
        have hi : i = graftIdx pre.length ds.length post.length := Fin.ext heq
        rw [hi]; exact graftChildren_get_eq _ _ _
      match hcor ▸ e with
      | Edge.root => d
      | Edge.child j _ => ds.get (finCorolla ds.length j)
    else
      post.get ⟨i.val - pre.length - 1, by
        have hi := i.isLt
        simp only [graftChildren, List.length_append, List.length_replicate, List.length_cons] at hi
        omega⟩

private theorem graftEdgeMap_root_inputs {P : NSOperad} (pre post ds : List P.Color) (d c : P.Color) :
    (vertexInputs (T := graftTree pre.length ds.length post.length) Vertex.root).map
      (graftEdgeMap pre post ds d c) = pre ++ d :: post := by
  apply List.ext_getElem
  · rw [List.length_map, vertexInputs_root, List.length_map, List.length_finRange,
        graftChildren, List.length_append, List.length_replicate, List.length_cons,
        List.length_replicate, List.length_append, List.length_cons]
  · intro i hi1 hi2
    have hi' : i < (graftChildren pre.length ds.length post.length).length := by
      rw [List.length_map, vertexInputs_root, List.length_map, List.length_finRange] at hi1
      exact hi1
    have hgi : (vertexInputs (T := graftTree pre.length ds.length post.length) Vertex.root)[i]'(by rwa [List.length_map] at hi1) =
        Edge.child ⟨i, hi'⟩ Edge.root := by
      simp only [vertexInputs, List.getElem_map]
      exact edge_child_root_eq (Fin.ext (by simp))
    rw [List.getElem_map, hgi]
    simp only [graftEdgeMap]
    by_cases hlt : i < pre.length
    · rw [dif_pos hlt, List.getElem_append_left hlt]; rfl
    · rw [dif_neg hlt]
      by_cases heq : i = pre.length
      · subst heq
        rw [dif_pos rfl]
        have hroot : ∀ (T' : PlanarTree) (hT : T' = corolla ds.length),
            hT ▸ (Edge.root : Edge T') = Edge.root := by
          intro T' hT; subst hT; rfl
        rw [hroot _ _, List.getElem_append_right (Nat.le_refl _)]
        simp
      · rw [dif_neg heq, List.getElem_append_right (by omega)]
        have hsub : ∀ k (hk : 0 < k) (hlt' : k < (d :: post).length),
            (d :: post)[k] = post[k - 1]'(by simp at hlt'; omega) := by
          intro k hk hlt'; cases k with | zero => omega | succ m => rfl
        rw [hsub _ (by omega) _]; rfl

private theorem vertexInputs_cast_eq {T1 T2 : PlanarTree} (h : T1 = T2) (v : Vertex T1) :
    vertexInputs (T := T2) (h ▸ v) = (vertexInputs v).map (fun e => h ▸ e) := by
  subst h; simp

private theorem vertexOutput_cast_eq {T1 T2 : PlanarTree} (h : T1 = T2) (v : Vertex T1) :
    vertexOutput (T := T2) (h ▸ v) = h ▸ vertexOutput v := by
  subst h; rfl

private theorem cast_symm_cast {α : PlanarTree → Type} {T1 T2 : PlanarTree}
    (h : T1 = T2) (x : α T2) : h ▸ (h.symm ▸ x) = x := by
  subst h; rfl

private theorem graftEdgeMap_inner_inputs {P : NSOperad} (pre post ds : List P.Color) (d c : P.Color) :
    (vertexInputs (T := graftTree pre.length ds.length post.length)
      (graftInnerVertex pre.length ds.length post.length)).map
      (graftEdgeMap pre post ds d c) = ds := by
  have h1 : vertexInputs (T := graftTree pre.length ds.length post.length)
      (graftInnerVertex pre.length ds.length post.length) =
      (vertexInputs (T := (graftChildren pre.length ds.length post.length).get (graftIdx pre.length ds.length post.length))
        ((graftChildren_get_eq pre.length ds.length post.length).symm ▸ Vertex.root)).map
        (Edge.child (graftIdx pre.length ds.length post.length)) := rfl
  rw [h1, List.map_map,
      vertexInputs_cast_eq (graftChildren_get_eq pre.length ds.length post.length).symm Vertex.root,
      List.map_map]
  apply List.ext_getElem
  · simp [corolla, vertexInputs]
  · intro j _ _
    simp only [List.getElem_map, vertexInputs, Function.comp_apply,
      graftEdgeMap, graftIdx, Nat.lt_irrefl, ↓reduceDIte]
    rw [cast_symm_cast]
    simp [finCorolla, List.get_eq_getElem]

private theorem graftEdgeMap_inner_output {P : NSOperad} (pre post ds : List P.Color) (d c : P.Color) :
    graftEdgeMap pre post ds d c (vertexOutput (graftInnerVertex pre.length ds.length post.length)) = d := by
  have h1 : vertexOutput (T := graftTree pre.length ds.length post.length)
      (graftInnerVertex pre.length ds.length post.length) =
      Edge.child (graftIdx pre.length ds.length post.length)
        (vertexOutput ((graftChildren_get_eq pre.length ds.length post.length).symm ▸ Vertex.root)) := rfl
  rw [h1]
  simp only [graftEdgeMap, graftIdx, Nat.lt_irrefl, ↓reduceDIte]
  have hv : vertexOutput ((graftChildren_get_eq pre.length ds.length post.length).symm ▸ Vertex.root) =
      (graftChildren_get_eq pre.length ds.length post.length).symm ▸ (Edge.root : Edge (corolla ds.length)) :=
    vertexOutput_cast_eq (graftChildren_get_eq pre.length ds.length post.length).symm Vertex.root
  have hmatch : ∀ (T1 : PlanarTree) (h1 h2 : T1 = corolla ds.length) (e : Edge T1),
      e = h2.symm ▸ (Edge.root : Edge (corolla ds.length)) →
      (match h1 ▸ e with | Edge.root => d | Edge.child j _ => ds.get (finCorolla ds.length j)) = d := by
    intro T1 h1 h2 e he; subst h1; rw [he]
  exact hmatch _ _ (graftChildren_get_eq pre.length ds.length post.length) _ hv

private theorem vertex_corolla_eq_root {dLen : Nat} {T' : PlanarTree} (hT : T' = corolla dLen)
    (v' : Vertex T') : v' = hT.symm ▸ Vertex.root := by
  subst hT
  cases v' with
  | root => rfl
  | child j w =>
    have hl := get_replicate j
    rw [hl] at w; cases w

private theorem graft_vertex_cases {pLen dLen qLen : Nat} (v : Vertex (graftTree pLen dLen qLen)) :
    v = Vertex.root ∨ v = graftInnerVertex pLen dLen qLen := by
  cases v with
  | root => exact Or.inl rfl
  | child i v' =>
    by_cases hlt : i.val < pLen
    · exfalso; have hl := graftChildren_get_lt i hlt; rw [hl] at v'; cases v'
    · by_cases heq : i.val = pLen
      · right
        have hi : i = graftIdx pLen dLen qLen := Fin.ext heq
        subst hi
        exact congrArg (Vertex.child (graftIdx pLen dLen qLen))
          (vertex_corolla_eq_root (graftChildren_get_eq pLen dLen qLen) v')
      · exfalso; have hl := graftChildren_get_gt i (by omega); rw [hl] at v'; cases v'

private def fromGraftLabeling {P : NSOperad} (f g : P.Op) (pre post : List P.Color)
    (h : P.dom f = pre ++ P.cod g :: post) :
    TreeLabeling P (graftTree pre.length (P.dom g).length post.length) where
  col := graftEdgeMap pre post (P.dom g) (P.cod g) (P.cod f)
  op
    | Vertex.root => f
    | Vertex.child _ _ => g
  op_dom v := by
    rcases graft_vertex_cases v with rfl | rfl
    · change P.dom f = _
      rw [h, graftEdgeMap_root_inputs]
    · change P.dom g = _
      exact (graftEdgeMap_inner_inputs pre post (P.dom g) (P.cod g) (P.cod f)).symm
  op_cod v := by
    rcases graft_vertex_cases v with rfl | rfl
    · rfl
    · change P.cod g = _
      exact (graftEdgeMap_inner_output pre post (P.dom g) (P.cod g) (P.cod f)).symm

private def fromGraft {P : NSOperad} (f g : P.Op) (pre post : List P.Color)
    (h : P.dom f = pre ++ P.cod g :: post) :
    (nerve P).obj (graftTree pre.length (P.dom g).length post.length) :=
  extendLabeling (fromGraftLabeling f g pre post h)

private def graftPreEdges (pLen dLen qLen : Nat) : List (Edge (graftTree pLen dLen qLen)) :=
  (List.finRange pLen).map (fun i =>
    Edge.child (ts := graftChildren pLen dLen qLen) ⟨i.val, by simp [graftChildren]; omega⟩ Edge.root)

private def graftPostEdges (pLen dLen qLen : Nat) : List (Edge (graftTree pLen dLen qLen)) :=
  (List.finRange qLen).map (fun i =>
    Edge.child (ts := graftChildren pLen dLen qLen) ⟨pLen + 1 + i.val, by simp [graftChildren]; omega⟩ Edge.root)

private def graftOuterEdges (pLen dLen qLen : Nat) : List (Edge (graftTree pLen dLen qLen)) :=
  graftPreEdges pLen dLen qLen ++
  vertexInputs (T := graftTree pLen dLen qLen) (graftInnerVertex pLen dLen qLen) ++
  graftPostEdges pLen dLen qLen

private theorem graftRoot_split (pLen dLen qLen : Nat) :
    vertexInputs (T := graftTree pLen dLen qLen) Vertex.root =
    graftPreEdges pLen dLen qLen ++
    vertexOutput (graftInnerVertex pLen dLen qLen) ::
    graftPostEdges pLen dLen qLen := by
  have hout : vertexOutput (graftInnerVertex pLen dLen qLen) =
      Edge.child (graftIdx pLen dLen qLen) Edge.root := by
    have h1 : vertexOutput (T := graftTree pLen dLen qLen) (graftInnerVertex pLen dLen qLen) =
        Edge.child (graftIdx pLen dLen qLen)
          (vertexOutput ((graftChildren_get_eq pLen dLen qLen).symm ▸ Vertex.root)) := rfl
    rw [h1, vertexOutput_cast_eq]
    have hroot : ∀ (T' : PlanarTree) (hT : corolla dLen = T'),
        hT ▸ (Edge.root : Edge (corolla dLen)) = Edge.root := by
      intro T' hT; subst hT; rfl
    exact congrArg (Edge.child (graftIdx pLen dLen qLen)) (hroot _ _)
  rw [hout]
  apply List.ext_getElem
  · have hgc : (graftChildren pLen dLen qLen).length = pLen + (qLen + 1) := by
      simp [graftChildren]
    rw [vertexInputs_root, List.length_map, List.length_finRange, hgc]
    simp [graftPreEdges, graftPostEdges]
  · intro i hi1 hi2
    have hi' : i < (graftChildren pLen dLen qLen).length := by
      rw [vertexInputs_root, List.length_map, List.length_finRange] at hi1; exact hi1
    have hlhs : (vertexInputs (T := graftTree pLen dLen qLen) Vertex.root)[i]'hi1 =
        Edge.child ⟨i, hi'⟩ Edge.root := by
      simp only [vertexInputs, List.getElem_map]
      exact edge_child_root_eq (Fin.ext (by simp))
    rw [hlhs]
    have hprelen : (graftPreEdges pLen dLen qLen).length = pLen := by
      rw [graftPreEdges, List.length_map, List.length_finRange]
    by_cases hlt : i < pLen
    · rw [List.getElem_append_left (by rw [hprelen]; exact hlt)]
      simp only [graftPreEdges, List.getElem_map]
      exact edge_child_root_eq (Fin.ext (by simp))
    · by_cases heq : i = pLen
      · subst heq
        rw [List.getElem_append_right (by rw [hprelen]; exact Nat.le_refl _)]
        have h0 : i - (graftPreEdges i dLen qLen).length = 0 := by rw [hprelen]; exact Nat.sub_self _
        simp only [h0, List.getElem_cons_zero]
        exact edge_child_root_eq (Fin.ext rfl)
      · rw [List.getElem_append_right (by rw [hprelen]; omega)]
        have hsub : ∀ (x : Edge (graftTree pLen dLen qLen)) (l : List (Edge (graftTree pLen dLen qLen)))
            (k : Nat) (hk : 0 < k) (hlt' : k < (x :: l).length),
            (x :: l)[k] = l[k - 1]'(by simp at hlt'; omega) := by
          intro x l k hk hlt'; cases k with | zero => omega | succ m => rfl
        rw [hsub _ _ _ (by rw [hprelen]; omega) _]
        simp only [graftPostEdges, List.getElem_map]
        exact edge_child_root_eq (Fin.ext (by simp [hprelen]; omega))

private theorem graftOuter_reachable (pLen dLen qLen : Nat) :
    Reachable (graftTree pLen dLen qLen) (graftOuterEdges pLen dLen qLen) Edge.root := by
  have hroot : Reachable (graftTree pLen dLen qLen)
      (vertexInputs (T := graftTree pLen dLen qLen) Vertex.root) Edge.root :=
    Reachable.vertex Vertex.root
  rw [graftRoot_split pLen dLen qLen] at hroot
  exact Reachable.comp hroot (Reachable.vertex (graftInnerVertex pLen dLen qLen))

private theorem graftOuterEdges_length (pLen dLen qLen : Nat) :
    (graftOuterEdges pLen dLen qLen).length = pLen + dLen + qLen := by
  have hds : (vertexInputs (T := graftTree pLen dLen qLen) (graftInnerVertex pLen dLen qLen)).length = dLen := by
    have h1 : vertexInputs (T := graftTree pLen dLen qLen) (graftInnerVertex pLen dLen qLen) =
        (vertexInputs ((graftChildren_get_eq pLen dLen qLen).symm ▸ Vertex.root)).map
          (Edge.child (graftIdx pLen dLen qLen)) := rfl
    rw [h1, List.length_map, vertexInputs_cast_eq, List.length_map]
    simp [corolla, vertexInputs]
  simp [graftOuterEdges, graftPreEdges, graftPostEdges, hds, Nat.add_assoc]

private def graftOuterInclLabeling (pLen dLen qLen : Nat) :
    TreeLabeling (freeOperad (graftTree pLen dLen qLen)) (corolla (pLen + dLen + qLen)) where
  col
    | Edge.root => Edge.root
    | Edge.child i _ =>
      (graftOuterEdges pLen dLen qLen).get
        ⟨i.val, by rw [graftOuterEdges_length]; have hi := i.isLt; simp at hi; exact hi⟩
  op
    | Vertex.root => ⟨(graftOuterEdges pLen dLen qLen, Edge.root), graftOuter_reachable pLen dLen qLen⟩
    | Vertex.child i v' => by have hl := get_replicate i; rw [hl] at v'; cases v'
  op_dom
    | Vertex.root => by
      change graftOuterEdges pLen dLen qLen = (vertexInputs (T := corolla (pLen + dLen + qLen)) Vertex.root).map
        (fun e : Edge (corolla (pLen + dLen + qLen)) =>
          match e with
          | Edge.root => Edge.root
          | Edge.child i _ =>
            (graftOuterEdges pLen dLen qLen).get
              ⟨i.val, by rw [graftOuterEdges_length]; have hi := i.isLt; simp at hi; exact hi⟩)
      symm
      apply List.ext_getElem
      · rw [List.length_map, vertexInputs_root, List.length_map, List.length_finRange,
            List.length_replicate, graftOuterEdges_length]
      · intro i hi1 hi2
        simp [corolla, vertexInputs, List.get_eq_getElem]
    | Vertex.child i v' => by have hl := get_replicate i; rw [hl] at v'; cases v'
  op_cod
    | Vertex.root => rfl
    | Vertex.child i v' => by have hl := get_replicate i; rw [hl] at v'; cases v'

private def graftOuterIncl (pLen dLen qLen : Nat) :
    ΩpHom (corolla (pLen + dLen + qLen)) (graftTree pLen dLen qLen) :=
  extendLabeling (P := freeOperad (graftTree pLen dLen qLen)) (graftOuterInclLabeling pLen dLen qLen)

private theorem corolla_comp_eq {P : NSOperad} {T : PlanarTree}
    (φ : (nerve P).obj T) {k : Nat} (u : ΩpHom (corolla k) T) (f : P.Op)
    (hk : k = (P.dom f).length)
    (hop : φ.onOp (u.onOp ⟨(vertexInputs (T := corolla k) Vertex.root, Edge.root), Reachable.vertex Vertex.root⟩) = f) :
    NSOperadHom.comp φ u = hk ▸ fromOp f := by
  subst hk
  rw [← hom_eq_extend_extract (NSOperadHom.comp φ u)]
  apply congrArg extendLabeling
  apply treeLabeling_ext
  · intro e
    cases e with
    | root =>
      have hcod := φ.map_cod (u.onOp ⟨(vertexInputs (T := corolla (P.dom f).length) Vertex.root, Edge.root), Reachable.vertex Vertex.root⟩)
      have hucod := u.map_cod ⟨(vertexInputs (T := corolla (P.dom f).length) Vertex.root, Edge.root), Reachable.vertex Vertex.root⟩
      rw [hucod, hop] at hcod
      exact hcod.symm
    | child i a =>
      have hdom := φ.map_dom (u.onOp ⟨(vertexInputs (T := corolla (P.dom f).length) Vertex.root, Edge.root), Reachable.vertex Vertex.root⟩)
      have hudom := u.map_dom ⟨(vertexInputs (T := corolla (P.dom f).length) Vertex.root, Edge.root), Reachable.vertex Vertex.root⟩
      rw [hudom, hop, List.map_map] at hdom
      have hi : i.val < (P.dom f).length := by have h := i.isLt; simp at h; exact h
      let g : Edge (corolla (P.dom f).length) → P.Color := fun e => φ.onColor (u.onColor e)
      have hdom' : P.dom f = (vertexInputs (T := corolla (P.dom f).length) Vertex.root).map g := hdom
      have hget := congrArg (fun l => l[i.val]?) hdom'
      rw [List.getElem?_eq_getElem hi] at hget
      have hhi : i.val < ((vertexInputs (T := corolla (P.dom f).length) Vertex.root).map g).length := by
        rw [List.length_map, vertexInputs_root, List.length_map, List.length_finRange]
        exact i.isLt
      rw [List.getElem?_eq_getElem hhi] at hget
      have h2 := Option.some.inj hget.symm
      rw [List.getElem_map] at h2
      have hvi : (vertexInputs (T := corolla (P.dom f).length) Vertex.root)[i.val]'(by rwa [List.length_map] at hhi) =
          Edge.child i Edge.root := by
        simp only [vertexInputs, List.getElem_map]
        exact edge_child_root_eq (Fin.ext (by simp))
      rw [hvi] at h2
      have ha : Edge.child i a = Edge.child i Edge.root := by
        have hleaf : ∀ (T' : PlanarTree) (hT : T' = PlanarTree.leaf) (e' : Edge T'), e' = Edge.root := by
          intro T' hT e'; subst hT; cases e'; rfl
        exact congrArg (Edge.child i) (hleaf _ (get_replicate i) a)
      change g (Edge.child i a) = (P.dom f).get (finCorolla (P.dom f).length i)
      rw [ha, h2]; rfl
  · intro v
    cases v with
    | root => exact hop
    | child i v' =>
      have hl := get_replicate i
      rw [hl] at v'; cases v'

private theorem nerveHom_full {P Q : NSOperad} (α : PlanarDendSetHom (nerve P) (nerve Q)) :
    ∃ F : NSOperadHom P Q, nerveHom F = α := by
  let onC : P.Color → Q.Color := fun c =>
    (α.app PlanarTree.leaf (fromColor c)).onColor Edge.root
  let onO : P.Op → Q.Op := fun f =>
    (α.app (corolla (P.dom f).length) (fromOp f)).onOp
      ⟨(vertexInputs (T := corolla (P.dom f).length) Vertex.root, Edge.root), Reachable.vertex Vertex.root⟩
  have honC_app : ∀ {T : PlanarTree} (φ : (nerve P).obj T) (e : Edge T),
      (α.app T φ).onColor e = onC (φ.onColor e) :=
    fun φ e => app_onColor_eq α φ e
  have hmap_dom : ∀ f : P.Op, Q.dom (onO f) = (P.dom f).map onC := by
    intro f
    dsimp only [onO]
    have h1 := (α.app (corolla (P.dom f).length) (fromOp f)).map_dom
      ⟨(vertexInputs (T := corolla (P.dom f).length) Vertex.root, Edge.root), Reachable.vertex Vertex.root⟩
    dsimp only [freeOperad] at h1
    rw [h1]
    apply List.ext_getElem
    · simp [corolla, vertexInputs]
    · intro i _ _
      simp only [List.getElem_map, corolla, vertexInputs]
      rw [honC_app]
      simp [fromOp, fromOpLabeling, extendLabeling, finCorolla, List.get_eq_getElem]
  have hmap_cod : ∀ f : P.Op, Q.cod (onO f) = onC (P.cod f) := by
    intro f
    dsimp only [onO]
    have h1 := (α.app (corolla (P.dom f).length) (fromOp f)).map_cod
      ⟨(vertexInputs (T := corolla (P.dom f).length) Vertex.root, Edge.root), Reachable.vertex Vertex.root⟩
    dsimp only [freeOperad] at h1
    rw [h1, honC_app]
    rfl
  -- Key naturality lemma: for any `u : ΩpHom (corolla k) T` and `φ : (nerve P).obj T`,
  -- `(α.app T φ).onOp (u.onOp root) = onO (φ.onOp (u.onOp root))`.
  have hnat_corolla : ∀ {T : PlanarTree} (φ : (nerve P).obj T) {k : Nat} (u : ΩpHom (corolla k) T),
      (α.app T φ).onOp (u.onOp ⟨(vertexInputs (T := corolla k) Vertex.root, Edge.root), Reachable.vertex Vertex.root⟩) =
      onO (φ.onOp (u.onOp ⟨(vertexInputs (T := corolla k) Vertex.root, Edge.root), Reachable.vertex Vertex.root⟩)) := by
    intro T φ k u
    have haux : ∀ (f : P.Op) (hk : k = (P.dom f).length)
        (hf : φ.onOp (u.onOp ⟨(vertexInputs (T := corolla k) Vertex.root, Edge.root), Reachable.vertex Vertex.root⟩) = f),
        (α.app T φ).onOp (u.onOp ⟨(vertexInputs (T := corolla k) Vertex.root, Edge.root), Reachable.vertex Vertex.root⟩) =
        onO f := by
      intro f hk hf
      subst hk
      have hcomp := corolla_comp_eq φ u f rfl hf
      have hnat := α.naturality u φ
      change α.app (corolla (P.dom f).length) (NSOperadHom.comp φ u) = NSOperadHom.comp (α.app T φ) u at hnat
      rw [hcomp] at hnat
      have hop := congrArg (fun ψ =>
        ψ.onOp ⟨(vertexInputs (T := corolla (P.dom f).length) Vertex.root, Edge.root), Reachable.vertex Vertex.root⟩) hnat
      exact hop.symm
    have hk : k = (P.dom (φ.onOp (u.onOp ⟨(vertexInputs (T := corolla k) Vertex.root, Edge.root), Reachable.vertex Vertex.root⟩))).length := by
      have hdom := φ.map_dom (u.onOp ⟨(vertexInputs (T := corolla k) Vertex.root, Edge.root), Reachable.vertex Vertex.root⟩)
      have hudom := u.map_dom ⟨(vertexInputs (T := corolla k) Vertex.root, Edge.root), Reachable.vertex Vertex.root⟩
      rw [hudom] at hdom
      have hlen := congrArg List.length hdom
      simp [freeOperad, vertexInputs] at hlen
      exact hlen.symm
    exact haux _ hk rfl
  have hmap_id : ∀ c : P.Color, onO (P.id c) = Q.id (onC c) := by
    intro c
    have hdegen_root :
        degen1.onOp ⟨(vertexInputs (T := corolla 1) Vertex.root, Edge.root), Reachable.vertex Vertex.root⟩ =
        ⟨([Edge.root], Edge.root), Reachable.refl Edge.root⟩ :=
      congrArg (fun L => L.op Vertex.root) (extract_extend degen1Labeling)
    have h := hnat_corolla (fromColor c) degen1
    rw [hdegen_root] at h
    have hfc : (fromColor c).onOp ⟨([Edge.root], Edge.root), Reachable.refl Edge.root⟩ = P.id c :=
      (fromColor c).map_id Edge.root
    have hαc : (α.app PlanarTree.leaf (fromColor c)).onOp ⟨([Edge.root], Edge.root), Reachable.refl Edge.root⟩ =
        Q.id (onC c) :=
      (α.app PlanarTree.leaf (fromColor c)).map_id Edge.root
    rw [hfc, hαc] at h
    exact h.symm
  have hmap_comp : ∀ (f g : P.Op) (pre post : List P.Color)
      (h : P.dom f = pre ++ P.cod g :: post)
      (h' : Q.dom (onO f) = pre.map onC ++ Q.cod (onO g) :: post.map onC),
      onO (P.comp f g pre post h) = Q.comp (onO f) (onO g) (pre.map onC) (post.map onC) h' := by
    intro f g pre post h h'
    let T := graftTree pre.length (P.dom g).length post.length
    let Φ := fromGraft f g pre post h
    let Ψ := α.app T Φ
    have hΦroot : Φ.onOp ⟨(vertexInputs (T := T) Vertex.root, Edge.root), Reachable.vertex Vertex.root⟩ = f :=
      congrArg (fun L => L.op Vertex.root) (extract_extend (fromGraftLabeling f g pre post h))
    have hΦinner : Φ.onOp ⟨(vertexInputs (T := T) (graftInnerVertex pre.length (P.dom g).length post.length),
        vertexOutput (graftInnerVertex pre.length (P.dom g).length post.length)),
        Reachable.vertex (graftInnerVertex pre.length (P.dom g).length post.length)⟩ = g :=
      congrArg (fun L => L.op (graftInnerVertex pre.length (P.dom g).length post.length))
        (extract_extend (fromGraftLabeling f g pre post h))
    have hΨroot : Ψ.onOp ⟨(vertexInputs (T := T) Vertex.root, Edge.root), Reachable.vertex Vertex.root⟩ = onO f := by
      have h1 := hnat_corolla Φ (vertexIncl (T := T) Vertex.root)
      have h2 := vertexIncl_root (T := T) Vertex.root
      rw [h2] at h1
      exact h1.trans (congrArg onO hΦroot)
    have hΨinner : Ψ.onOp ⟨(vertexInputs (T := T) (graftInnerVertex pre.length (P.dom g).length post.length),
        vertexOutput (graftInnerVertex pre.length (P.dom g).length post.length)),
        Reachable.vertex (graftInnerVertex pre.length (P.dom g).length post.length)⟩ = onO g := by
      have h1 := hnat_corolla Φ (vertexIncl (T := T) (graftInnerVertex pre.length (P.dom g).length post.length))
      have h2 := vertexIncl_root (T := T) (graftInnerVertex pre.length (P.dom g).length post.length)
      rw [h2, hΦinner] at h1
      exact h1
    let preEdges : List (Edge T) := graftPreEdges pre.length (P.dom g).length post.length
    let postEdges : List (Edge T) := graftPostEdges pre.length (P.dom g).length post.length
    let uOut := graftOuterIncl pre.length (P.dom g).length post.length
    have huOut_root :
        uOut.onOp ⟨(vertexInputs (T := corolla (pre.length + (P.dom g).length + post.length)) Vertex.root, Edge.root),
          Reachable.vertex Vertex.root⟩ =
        (freeOperad T).comp
          ⟨(vertexInputs (T := T) Vertex.root, Edge.root), Reachable.vertex Vertex.root⟩
          ⟨(vertexInputs (T := T) (graftInnerVertex pre.length (P.dom g).length post.length),
            vertexOutput (graftInnerVertex pre.length (P.dom g).length post.length)),
            Reachable.vertex (graftInnerVertex pre.length (P.dom g).length post.length)⟩
          preEdges postEdges (graftRoot_split pre.length (P.dom g).length post.length) := by
      have h1 : uOut.onOp ⟨(vertexInputs (T := corolla (pre.length + (P.dom g).length + post.length)) Vertex.root, Edge.root),
          Reachable.vertex Vertex.root⟩ =
          ⟨(graftOuterEdges pre.length (P.dom g).length post.length, Edge.root),
           graftOuter_reachable pre.length (P.dom g).length post.length⟩ :=
        congrArg (fun L => L.op Vertex.root)
          (extract_extend (graftOuterInclLabeling pre.length (P.dom g).length post.length))
      rw [h1]
      apply Subtype.ext
      rfl
    have hΦcol : ∀ e : Edge T, Φ.onColor e = graftEdgeMap pre post (P.dom g) (P.cod g) (P.cod f) e :=
      fun _ => rfl
    let fΦ : Edge T → P.Color := fun e => Φ.onColor e
    have hpreΦ' : preEdges.map fΦ = pre := by
      apply List.ext_getElem
      · rw [List.length_map]; dsimp only [preEdges, graftPreEdges]; rw [List.length_map, List.length_finRange]
      · intro i _ hi2
        rw [List.getElem_map]
        dsimp only [fΦ]
        rw [hΦcol]
        have hgi : preEdges[i]'(by dsimp only [preEdges, graftPreEdges]; rw [List.length_map, List.length_finRange]; exact hi2) =
            Edge.child (ts := graftChildren pre.length (P.dom g).length post.length)
              ⟨i, by simp [graftChildren]; omega⟩ Edge.root := by
          dsimp only [preEdges, graftPreEdges]
          rw [List.getElem_map]
          exact edge_child_root_eq (Fin.ext (by simp))
        rw [hgi]
        simp only [graftEdgeMap, hi2, ↓reduceDIte, List.get_eq_getElem]
    have hpreΦ : preEdges.map Φ.onColor = pre := hpreΦ'
    have hpostΦ' : postEdges.map fΦ = post := by
      apply List.ext_getElem
      · rw [List.length_map]; dsimp only [postEdges, graftPostEdges]; rw [List.length_map, List.length_finRange]
      · intro i _ hi2
        rw [List.getElem_map]
        dsimp only [fΦ]
        rw [hΦcol]
        have hgi : postEdges[i]'(by dsimp only [postEdges, graftPostEdges]; rw [List.length_map, List.length_finRange]; exact hi2) =
            Edge.child (ts := graftChildren pre.length (P.dom g).length post.length)
              ⟨pre.length + 1 + i, by simp [graftChildren]; omega⟩ Edge.root := by
          dsimp only [postEdges, graftPostEdges]
          rw [List.getElem_map]
          exact edge_child_root_eq (Fin.ext (by simp))
        rw [hgi]
        have h1' : ¬ (pre.length + 1 + i < pre.length) := by omega
        have h2' : ¬ (pre.length + 1 + i = pre.length) := by omega
        simp only [graftEdgeMap, h1', h2', ↓reduceDIte, List.get_eq_getElem]
        have hsub : pre.length + 1 + i - pre.length - 1 = i := by omega
        simp [hsub]
    have hpostΦ : postEdges.map Φ.onColor = post := hpostΦ'
    have hcompΨ : ∀ l : List (Edge T), l.map Ψ.onColor = (l.map Φ.onColor).map onC := by
      intro l; induction l with
      | nil => rfl
      | cons a t ih =>
        change Ψ.onColor a :: t.map Ψ.onColor = onC (Φ.onColor a) :: (t.map Φ.onColor).map onC
        rw [ih, honC_app Φ a]
    have hpreΨ : preEdges.map Ψ.onColor = pre.map onC := by
      rw [← hpreΦ]; exact hcompΨ preEdges
    have hpostΨ : postEdges.map Ψ.onColor = post.map onC := by
      rw [← hpostΦ]; exact hcompΨ postEdges
    have hnat_out := hnat_corolla Φ uOut
    rw [huOut_root] at hnat_out
    have hΦcomp := Φ.map_comp
      ⟨(vertexInputs (T := T) Vertex.root, Edge.root), Reachable.vertex Vertex.root⟩
      ⟨(vertexInputs (T := T) (graftInnerVertex pre.length (P.dom g).length post.length),
        vertexOutput (graftInnerVertex pre.length (P.dom g).length post.length)),
        Reachable.vertex (graftInnerVertex pre.length (P.dom g).length post.length)⟩
      preEdges postEdges (graftRoot_split pre.length (P.dom g).length post.length)
      (by rw [hΦroot, hΦinner, hpreΦ, hpostΦ]; exact h)
    have hΨcomp := Ψ.map_comp
      ⟨(vertexInputs (T := T) Vertex.root, Edge.root), Reachable.vertex Vertex.root⟩
      ⟨(vertexInputs (T := T) (graftInnerVertex pre.length (P.dom g).length post.length),
        vertexOutput (graftInnerVertex pre.length (P.dom g).length post.length)),
        Reachable.vertex (graftInnerVertex pre.length (P.dom g).length post.length)⟩
      preEdges postEdges (graftRoot_split pre.length (P.dom g).length post.length)
      (by rw [hΨroot, hΨinner, hpreΨ, hpostΨ]; exact h')
    rw [hΦcomp, hΨcomp] at hnat_out
    rw [comp_congr hΦroot hΦinner hpreΦ hpostΦ _ h] at hnat_out
    rw [comp_congr hΨroot hΨinner hpreΨ hpostΨ _ h'] at hnat_out
    exact hnat_out.symm
  let F : NSOperadHom P Q :=
    { onColor := onC
      onOp := onO
      map_dom := hmap_dom
      map_cod := hmap_cod
      map_id := hmap_id
      map_comp := hmap_comp }
  refine ⟨F, planarDendSetHom_ext fun T φ => ?_⟩
  change NSOperadHom.comp F φ = α.app T φ
  rw [← hom_eq_extend_extract (NSOperadHom.comp F φ), ← hom_eq_extend_extract (α.app T φ)]
  apply congrArg extendLabeling
  apply treeLabeling_ext
  · intro e; exact (honC_app φ e).symm
  · intro v
    have h1 := hnat_corolla φ (vertexIncl v)
    rw [vertexIncl_root] at h1
    exact h1.symm

/-! ### 6. Full embedding of the simplex category `Δ ↪ Ω_p` -/

private theorem fin_eq_zero_singleton {T : PlanarTree} (i : Fin [T].length) :
    i = ⟨0, Nat.zero_lt_one⟩ := by
  apply Fin.ext
  change i.val = 0
  have h := i.isLt
  simp only [List.length_singleton] at h
  omega

private def linEdgeToFin : ∀ {n : Nat}, Edge (linearTree n) → Fin (n + 1)
  | 0, Edge.root => ⟨0, Nat.zero_lt_succ _⟩
  | _ + 1, Edge.root => ⟨0, Nat.zero_lt_succ _⟩
  | n + 1, Edge.child i e =>
    have hget : [linearTree n].get i = linearTree n := by
      rw [fin_eq_zero_singleton i]; rfl
    (linEdgeToFin (hget ▸ e)).succ

private def finToLinEdge : ∀ {n : Nat}, Fin (n + 1) → Edge (linearTree n)
  | _, ⟨0, _⟩ => Edge.root
  | n + 1, ⟨k + 1, hk⟩ =>
    Edge.child (ts := [linearTree n]) ⟨0, Nat.zero_lt_one⟩ (finToLinEdge ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

private theorem linEdgeToFin_finToLinEdge :
    ∀ {n : Nat} (k : Fin (n + 1)), linEdgeToFin (finToLinEdge k) = k
  | 0, ⟨0, _⟩ => rfl
  | _ + 1, ⟨0, _⟩ => rfl
  | n + 1, ⟨k + 1, hk⟩ => by
    simp only [finToLinEdge, linEdgeToFin]
    exact congrArg Fin.succ (linEdgeToFin_finToLinEdge (n := n) ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

private theorem finToLinEdge_linEdgeToFin :
    ∀ {n : Nat} (e : Edge (linearTree n)), finToLinEdge (linEdgeToFin e) = e
  | 0, Edge.root => rfl
  | _ + 1, Edge.root => rfl
  | n + 1, Edge.child i e => by
    have hi0 : i = ⟨0, Nat.zero_lt_one⟩ := fin_eq_zero_singleton i
    subst hi0
    simp only [linEdgeToFin]
    exact congrArg (Edge.child (ts := [linearTree n]) ⟨0, Nat.zero_lt_one⟩)
      (finToLinEdge_linEdgeToFin (n := n) e)

private def linVertex : ∀ {n : Nat}, Fin n → Vertex (linearTree n)
  | _ + 1, ⟨0, _⟩ => Vertex.root
  | n + 1, ⟨k + 1, hk⟩ =>
    Vertex.child (ts := [linearTree n]) ⟨0, Nat.zero_lt_one⟩ (linVertex ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

private theorem linVertex_output :
    ∀ {n : Nat} (k : Fin n),
      vertexOutput (linVertex k) = finToLinEdge ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
  | _ + 1, ⟨0, _⟩ => rfl
  | n + 1, ⟨k + 1, hk⟩ => by
    simp only [linVertex, vertexOutput, finToLinEdge]
    exact congrArg (Edge.child (ts := [linearTree n]) ⟨0, Nat.zero_lt_one⟩)
      (linVertex_output (n := n) ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

private theorem linVertex_inputs :
    ∀ {n : Nat} (k : Fin n),
      vertexInputs (linVertex k) = [finToLinEdge ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩]
  | n + 1, ⟨0, _⟩ => by
    dsimp only [linearTree, linVertex, finToLinEdge]
    rw [vertexInputs_root]
    cases n <;> rfl
  | n + 1, ⟨k + 1, hk⟩ => by
    have hstep : vertexInputs (T := linearTree (n + 1)) (linVertex ⟨k + 1, hk⟩) =
        (vertexInputs (T := linearTree n) (linVertex ⟨k, Nat.lt_of_succ_lt_succ hk⟩)).map
          (Edge.child (ts := [linearTree n]) ⟨0, Nat.zero_lt_one⟩) := rfl
    rw [hstep, linVertex_inputs (n := n) ⟨k, Nat.lt_of_succ_lt_succ hk⟩]
    rfl

private theorem linVertex_eq_of_vertex :
    ∀ {n : Nat} (v : Vertex (linearTree n)),
      ∃ k : Fin n, v = linVertex k
  | 0, v => by cases v
  | _ + 1, Vertex.root => ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩
  | n + 1, Vertex.child i v => by
    have hi0 : i = ⟨0, Nat.zero_lt_one⟩ := fin_eq_zero_singleton i
    subst hi0
    rcases linVertex_eq_of_vertex (n := n) v with ⟨k, rfl⟩
    exact ⟨⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, rfl⟩

private theorem reachable_linear_iff {n : Nat} {es : List (Edge (linearTree n))}
    {e : Edge (linearTree n)} (h : Reachable (linearTree n) es e) :
    ∃ e' : Edge (linearTree n), es = [e'] ∧ (linEdgeToFin e).val ≤ (linEdgeToFin e').val := by
  induction h with
  | refl e => exact ⟨e, rfl, Nat.le_refl _⟩
  | vertex v =>
    rcases linVertex_eq_of_vertex v with ⟨k, rfl⟩
    refine ⟨finToLinEdge ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, linVertex_inputs k, ?_⟩
    rw [linVertex_output, linEdgeToFin_finToLinEdge, linEdgeToFin_finToLinEdge]
    exact Nat.le_succ _
  | @comp pre post ds d e _ _ ih1 ih2 =>
    rcases ih1 with ⟨e1, he1, hle1⟩
    rcases ih2 with ⟨e2, he2, hle2⟩
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at he1
      rcases he1 with ⟨rfl, rfl⟩
      rw [he2]
      exact ⟨e2, rfl, Nat.le_trans hle1 hle2⟩
    | cons _ pre' =>
      simp only [List.cons_append, List.cons.injEq] at he1
      exact absurd (congrArg List.length he1.2) (by simp)

private theorem reachable_linear_of_le {n : Nat} {e1 e2 : Edge (linearTree n)}
    (hle : (linEdgeToFin e1).val ≤ (linEdgeToFin e2).val) :
    Reachable (linearTree n) [e2] e1 := by
  have haux : ∀ d : Nat, ∀ a : Fin (n + 1), ∀ ha : a.val + d < n + 1,
      Reachable (linearTree n) [finToLinEdge ⟨a.val + d, ha⟩] (finToLinEdge a) := by
    intro d
    induction d with
    | zero =>
      intro a _
      exact Reachable.refl (finToLinEdge a)
    | succ d ih =>
      intro a ha
      have ha' : a.val + d < n + 1 := Nat.lt_of_succ_lt ha
      have h1 := ih a ha'
      have hk : a.val + d < n := Nat.lt_of_succ_lt_succ ha
      have h2 : Reachable (linearTree n)
          [finToLinEdge ⟨a.val + d + 1, ha⟩]
          (finToLinEdge ⟨a.val + d, ha'⟩) := by
        have hv := Reachable.vertex (linVertex ⟨a.val + d, hk⟩)
        rw [linVertex_inputs, linVertex_output] at hv
        exact hv
      have hc := Reachable.comp (pre := []) (post := []) h1 h2
      have hadd : (⟨a.val + d + 1, ha⟩ : Fin (n + 1)) = ⟨a.val + (d + 1), ha⟩ := Fin.ext (Nat.add_assoc a.val d 1)
      rw [hadd] at hc
      simpa using hc
  let d := (linEdgeToFin e2).val - (linEdgeToFin e1).val
  have hsum : (linEdgeToFin e1).val + d = (linEdgeToFin e2).val := by omega
  have hlt : (linEdgeToFin e1).val + d < n + 1 := by omega
  have hreach := haux d (linEdgeToFin e1) hlt
  have he2 : finToLinEdge ⟨(linEdgeToFin e1).val + d, hlt⟩ = e2 := by
    have hfin : (⟨(linEdgeToFin e1).val + d, hlt⟩ : Fin (n + 1)) = linEdgeToFin e2 := Fin.ext hsum
    rw [hfin, finToLinEdge_linEdgeToFin]
  rw [he2, finToLinEdge_linEdgeToFin] at hreach
  exact hreach

private def omegaLinearToMono {m n : Nat} (u : ΩpHom (linearTree m) (linearTree n)) : MonoMap m n where
  toFun k := linEdgeToFin (u.onColor (finToLinEdge k))
  monotone i j hij := by
    have hreach : Reachable (linearTree m) [finToLinEdge j] (finToLinEdge i) := by
      apply reachable_linear_of_le
      rw [linEdgeToFin_finToLinEdge, linEdgeToFin_finToLinEdge]
      exact hij
    let x : (freeOperad (linearTree m)).Op := ⟨([finToLinEdge j], finToLinEdge i), hreach⟩
    have hdom : (freeOperad (linearTree n)).dom (u.onOp x) = [u.onColor (finToLinEdge j)] := u.map_dom x
    have hcod : (freeOperad (linearTree n)).cod (u.onOp x) = u.onColor (finToLinEdge i) := u.map_cod x
    rcases reachable_linear_iff (u.onOp x).2 with ⟨e', he', hle⟩
    change (u.onOp x).1.1 = [u.onColor (finToLinEdge j)] at hdom
    change (u.onOp x).1.2 = u.onColor (finToLinEdge i) at hcod
    rw [hdom] at he'
    have heq : u.onColor (finToLinEdge j) = e' := (List.cons.inj he').1
    rw [heq, ← hcod]
    exact hle

private def monoToOmegaLinear {m n : Nat} (f : MonoMap m n) : ΩpHom (linearTree m) (linearTree n) :=
  extendLabeling (P := freeOperad (linearTree n))
    { col := fun e => finToLinEdge (f.toFun (linEdgeToFin e))
      op := fun v =>
        ⟨((vertexInputs v).map (fun e => finToLinEdge (f.toFun (linEdgeToFin e))),
          finToLinEdge (f.toFun (linEdgeToFin (vertexOutput v)))), by
          rcases linVertex_eq_of_vertex v with ⟨k, rfl⟩
          rw [linVertex_inputs, linVertex_output, List.map_cons, List.map_nil,
              linEdgeToFin_finToLinEdge, linEdgeToFin_finToLinEdge]
          apply reachable_linear_of_le
          rw [linEdgeToFin_finToLinEdge, linEdgeToFin_finToLinEdge]
          exact f.monotone _ _ (Nat.le_succ _)⟩
      op_dom := fun _ => rfl
      op_cod := fun _ => rfl }

private def simplexEmbedBij (m n : Nat) :
    Bij (ΩpHom (linearTree m) (linearTree n)) (MonoMap m n) where
  toFun := omegaLinearToMono
  invFun := monoToOmegaLinear
  left_inv u := by
    apply nsOperadHom_ext
    · intro e
      dsimp only [monoToOmegaLinear, extendLabeling, omegaLinearToMono]
      rw [finToLinEdge_linEdgeToFin (n := m) e]
      exact finToLinEdge_linEdgeToFin (u.onColor e)
    · intro x
      apply Subtype.ext
      apply Prod.ext
      · change (freeOperad (linearTree n)).dom ((monoToOmegaLinear (omegaLinearToMono u)).onOp x) =
          (freeOperad (linearTree n)).dom (u.onOp x)
        rw [(monoToOmegaLinear (omegaLinearToMono u)).map_dom, u.map_dom]
        apply List.map_congr_left
        intro e _
        dsimp only [monoToOmegaLinear, extendLabeling, omegaLinearToMono]
        rw [finToLinEdge_linEdgeToFin (n := m) e]
        exact finToLinEdge_linEdgeToFin (u.onColor e)
      · change (freeOperad (linearTree n)).cod ((monoToOmegaLinear (omegaLinearToMono u)).onOp x) =
          (freeOperad (linearTree n)).cod (u.onOp x)
        rw [(monoToOmegaLinear (omegaLinearToMono u)).map_cod, u.map_cod]
        dsimp only [monoToOmegaLinear, extendLabeling, omegaLinearToMono]
        rw [finToLinEdge_linEdgeToFin (n := m) ((freeOperad (linearTree m)).cod x)]
        exact finToLinEdge_linEdgeToFin (u.onColor ((freeOperad (linearTree m)).cod x))
  right_inv f := by
    cases f with
    | mk tf mono =>
      simp only [omegaLinearToMono, monoToOmegaLinear, extendLabeling]
      congr
      funext k
      rw [linEdgeToFin_finToLinEdge, linEdgeToFin_finToLinEdge]

/-! ### 7. Genuine non-symmetry witness (`asymOperad`) -/

private theorem replicate_add_eq {α : Type} (m n : Nat) (a : α) :
    List.replicate (m + n) a = List.replicate m a ++ List.replicate n a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private def AsymRel (cs : List Bool) (c : Bool) : Prop :=
  (c = false ∧ ∃ k : Nat, cs = false :: List.replicate k true) ∨
  (c = true ∧ cs = [true])

private theorem asym_comp {pre post ds : List Bool} {d c : Bool}
    (hf : AsymRel (pre ++ d :: post) c) (hg : AsymRel ds d) :
    AsymRel (pre ++ ds ++ post) c := by
  rcases hg with ⟨hd, k2, hds⟩ | ⟨hd, hds⟩
  · subst hd; subst hds
    rcases hf with ⟨hc, k1, hpre⟩ | ⟨hc, hpre⟩
    · subst hc
      left
      refine ⟨rfl, k2 + k1, ?_⟩
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hpre
        rw [hpre.2, List.nil_append, List.cons_append, replicate_add_eq]
      | cons _ pre' =>
        simp only [List.cons_append, List.cons.injEq] at hpre
        have hmem : false ∈ pre' ++ false :: post := List.mem_append_right pre' List.mem_cons_self
        rw [hpre.2] at hmem
        have htrue := List.eq_of_mem_replicate hmem
        cases htrue
    · cases pre with
      | nil => simp at hpre
      | cons _ pre' => cases pre' <;> simp at hpre
  · subst hd; subst hds
    simpa [List.append_assoc] using hf

private def asymOperad : NSOperad where
  Color := Bool
  Op := { p : List Bool × Bool // AsymRel p.1 p.2 }
  dom x := x.1.1
  cod x := x.1.2
  id c :=
    match c with
    | false => ⟨([false], false), Or.inl ⟨rfl, 0, rfl⟩⟩
    | true => ⟨([true], true), Or.inr ⟨rfl, rfl⟩⟩
  dom_id c := by cases c <;> rfl
  cod_id c := by cases c <;> rfl
  comp f g pre post h := ⟨(pre ++ g.1.1 ++ post, f.1.2), asym_comp (h ▸ f.2) g.2⟩
  dom_comp _ _ _ _ _ := rfl
  cod_comp _ _ _ _ _ := rfl
  comp_id_right f d pre post h := by
    apply Subtype.ext; apply Prod.ext
    · dsimp only; rw [h]; cases d <;> simp
    · rfl
  comp_id_left f _ := by
    rcases f with ⟨⟨cs, c⟩, hrel⟩
    apply Subtype.ext; apply Prod.ext
    · simp
    · cases c <;> rfl
  comp_assoc_seq _ _ _ _ _ _ _ _ _ _ _ := by
    apply Subtype.ext; apply Prod.ext
    · simp [List.append_assoc]
    · rfl
  comp_assoc_par _ _ _ _ _ _ _ _ _ _ := by
    apply Subtype.ext; apply Prod.ext
    · simp [List.append_assoc]
    · rfl

private theorem asym_witness :
    ∃ (P : NSOperad) (c0 c1 : P.Color),
      (∃ f : P.Op, P.dom f = [c0, c1] ∧ P.cod f = c0) ∧
      (∀ f : P.Op, P.dom f = [c1, c0] → P.cod f ≠ c0) := by
  refine ⟨asymOperad, false, true, ⟨⟨([false, true], false), Or.inl ⟨rfl, 1, rfl⟩⟩, rfl, rfl⟩, ?_⟩
  rintro ⟨⟨cs, c⟩, hrel⟩ hdom hcod
  dsimp only [asymOperad] at hdom hcod
  subst hdom; subst hcod
  rcases hrel with ⟨_, k, hk⟩ | ⟨hf, _⟩
  · cases hk
  · cases hf

end OMA.P_mo_375399

theorem OMA.solution : type_of% @OMA.S_mo_375399.main := by
  exact ⟨fun P Q => ⟨fun _ _ h => OMA.P_mo_375399.nerveHom_faithful h, OMA.P_mo_375399.nerveHom_full⟩,
         fun P T => ⟨OMA.P_mo_375399.segalBij P T⟩,
         fun m n => ⟨OMA.P_mo_375399.simplexEmbedBij m n⟩,
         OMA.P_mo_375399.asym_witness⟩
