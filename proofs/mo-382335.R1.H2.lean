import OMAReductions.R_mo_382335_R1
import Mathlib

-- Credit: @queelius

namespace OMA.Proof_mo_382335_R1_H2

open OMA.S_mo_382335

/-! ### Part A: Basic list sum and product helpers -/

private lemma list_sum_flatMap {α : Type} (l : List α) (g : α → List Int) :
    (l.flatMap g).sum = (l.map fun a => (g a).sum).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma list_sum_mul_left {α : Type} (c : Int) (l : List α) (f : α → Int) :
    (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

private lemma list_sum_mul_right {α : Type} (l : List α) (f : α → Int) (c : Int) :
    (l.map fun a => f a * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, add_mul]

private lemma list_sum_neg {α : Type} (l : List α) (f : α → Int) :
    (l.map fun a => -(f a)).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; ring

private lemma list_prod_map_mul {α : Type} (l : List α) (f g : α → Int) :
    (l.map fun a => f a * g a).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; ring

private lemma list_prod_map_const {α : Type} (l : List α) (c : Int) :
    (l.map fun _ => c).prod = c ^ l.length := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [pow_succ']

private lemma list_prod_range (n : Nat) (g : Nat → Int) :
    ((List.range n).map g).prod = ∏ v ∈ Finset.range n, g v := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
        ih, Finset.prod_range_succ]

private lemma list_sum_fintype_comm {α β : Type} [Fintype β] (l : List α) (F : α → β → Int) :
    (l.map fun a => ∑ b : β, F a b).sum = ∑ b : β, (l.map fun a => F a b).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih, Finset.sum_add_distrib]

private lemma list_prod_eq_fintype_prod {edges : List (Nat × Nat)} (hnodup : edges.Nodup)
    (f : Nat × Nat → Int) :
    (edges.map f).prod = ∏ e : { e // e ∈ edges }, f e.1 := by
  have h1 : (edges.map f).prod = ∏ e ∈ edges.toFinset, f e := by
    rw [List.prod_toFinset _ hnodup]
  rw [h1, ← Finset.prod_coe_sort (edges.toFinset)]
  let eqv : { e : Nat × Nat // e ∈ edges.toFinset } ≃ { e : Nat × Nat // e ∈ edges } :=
    { toFun := fun x => ⟨x.1, List.mem_toFinset.mp x.2⟩
      invFun := fun x => ⟨x.1, List.mem_toFinset.mpr x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.prod_equiv eqv _ _ (fun _ => rfl)

/-! ### Part B: `Fintype` half-edge assignment reformulation of `spinorIGHom` -/

private def ValidEdges : List (Nat × Nat) → Prop
  | [] => True
  | (i, j) :: rest => i ≠ j ∧ (i, j) ∉ rest ∧ (j, i) ∉ rest ∧ ValidEdges rest

private lemma validEdges_of_isValidGraph {n : Nat} {edges : List (Nat × Nat)}
    (hv : isValidGraph n edges) : ValidEdges edges := by
  rcases hv with ⟨hnodup, hbounds, hnoopp⟩
  induction edges with
  | nil => trivial
  | cons e rest ih =>
    rcases e with ⟨i, j⟩
    rw [List.nodup_cons] at hnodup
    refine ⟨(hbounds (i, j) (by simp)).2.2, hnodup.1, ?_, ?_⟩
    · intro hmem
      exact hnoopp (i, j) (by simp) (List.mem_cons_of_mem _ hmem)
    · apply ih hnodup.2
      · intro e' he'; exact hbounds e' (List.mem_cons_of_mem _ he')
      · intro e' he' hopp
        exact hnoopp e' (List.mem_cons_of_mem _ he') (List.mem_cons_of_mem _ hopp)

private def toAssign (edges : List (Nat × Nat))
    (g : { e : Nat × Nat // e ∈ edges } → Bool × Bool) : Nat → Nat → Bool :=
  fun u v =>
    if h1 : (u, v) ∈ edges then (g ⟨(u, v), h1⟩).1
    else if h2 : (v, u) ∈ edges then (g ⟨(v, u), h2⟩).2
    else false

private lemma toAssign_edge {edges : List (Nat × Nat)} (hv : ValidEdges edges)
    (g : { e // e ∈ edges } → Bool × Bool) (e : { e // e ∈ edges }) :
    toAssign edges g e.1.1 e.1.2 = (g e).1 ∧ toAssign edges g e.1.2 e.1.1 = (g e).2 := by
  have hnoopp : ∀ x ∈ edges, (x.2, x.1) ∉ edges := by
    clear g e
    induction edges with
    | nil => intro x hx; cases hx
    | cons p rest ih =>
      rcases p with ⟨i, j⟩
      rcases hv with ⟨hij, h1, h2, hrest⟩
      intro x hx hopp
      rcases List.mem_cons.mp hx with rfl | hx'
      · rcases List.mem_cons.mp hopp with h | h
        · exact hij (Prod.mk.inj h).1.symm
        · exact h2 h
      · rcases List.mem_cons.mp hopp with h | h
        · have : x = (j, i) := by cases x; simp_all
          rw [this] at hx'
          exact h2 hx'
        · exact ih hrest x hx' h
  rcases e with ⟨⟨u, v⟩, he⟩
  constructor
  · simp [toAssign, he]
  · have hvu : (v, u) ∉ edges := hnoopp (u, v) he
    simp [toAssign, hvu, he]

private lemma sum_allEdgeAssignments_eq_fintype :
    ∀ (edges : List (Nat × Nat)), ValidEdges edges →
    ∀ (φ : (Nat → Nat → Bool) → Int),
      (∀ A B, (∀ e ∈ edges, A e.1 e.2 = B e.1 e.2 ∧ A e.2 e.1 = B e.2 e.1) → φ A = φ B) →
      ((allEdgeAssignments edges).map φ).sum =
        ∑ g : { e // e ∈ edges } → Bool × Bool, φ (toAssign edges g)
  | [], _, φ, hdep => by
    have huniq : Unique ({ e : Nat × Nat // e ∈ ([] : List (Nat × Nat)) } → Bool × Bool) :=
      ⟨⟨fun x => False.elim (by cases x.2)⟩, fun f => funext fun x => False.elim (by cases x.2)⟩
    simp only [allEdgeAssignments, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, Fintype.sum_unique]
    exact hdep _ _ (fun e he => by cases he)
  | (i, j) :: rest, ⟨hij, h1, h2, hrest⟩, φ, hdep => by
    set e0 : { e : Nat × Nat // e ∈ (i, j) :: rest } := ⟨(i, j), by simp⟩
    let upd (A : Nat → Nat → Bool) (ab : Bool × Bool) : Nat → Nat → Bool :=
      fun u v => if u == i && v == j then ab.1 else if u == j && v == i then ab.2 else A u v
    have hupd_ij : ∀ A ab, upd A ab i j = ab.1 := fun A ab => by simp [upd]
    have hupd_ji : ∀ A ab, upd A ab j i = ab.2 := fun A ab => by
      simp [upd, hij.symm]
    have hupd_rest : ∀ A ab, ∀ e ∈ rest, upd A ab e.1 e.2 = A e.1 e.2 ∧ upd A ab e.2 e.1 = A e.2 e.1 := by
      intro A ab e he
      have ne1 : (e.1 == i && e.2 == j) = false := by
        by_contra h
        have h' : e.1 = i ∧ e.2 = j := by simpa using h
        have heq : e = (i, j) := Prod.ext h'.1 h'.2
        exact h1 (heq ▸ he)
      have ne2 : (e.1 == j && e.2 == i) = false := by
        by_contra h
        have h' : e.1 = j ∧ e.2 = i := by simpa using h
        have heq : e = (j, i) := Prod.ext h'.1 h'.2
        exact h2 (heq ▸ he)
      have ne3 : (e.2 == i && e.1 == j) = false := by
        by_contra h
        have h' : e.2 = i ∧ e.1 = j := by simpa using h
        have heq : e = (j, i) := Prod.ext h'.2 h'.1
        exact h2 (heq ▸ he)
      have ne4 : (e.2 == j && e.1 == i) = false := by
        by_contra h
        have h' : e.2 = j ∧ e.1 = i := by simpa using h
        have heq : e = (i, j) := Prod.ext h'.2 h'.1
        exact h1 (heq ▸ he)
      exact ⟨by simp only [upd, ne1, ne2, Bool.false_eq_true, ↓reduceIte],
             by simp only [upd, ne3, ne4, Bool.false_eq_true, ↓reduceIte]⟩
    have hlhs :
        ((allEdgeAssignments ((i, j) :: rest)).map φ).sum =
        ∑ ab : Bool × Bool, ((allEdgeAssignments rest).map fun A => φ (upd A ab)).sum := by
      simp only [allEdgeAssignments, List.map_flatMap, list_sum_flatMap, List.map_map]
      have h4 : ∀ A,
          (([(false, false), (false, true), (true, false), (true, true)].map fun ab =>
            φ (upd A ab))).sum =
          ∑ ab : Bool × Bool, φ (upd A ab) := by
        intro A
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil]
        ring
      trans ((allEdgeAssignments rest).map fun A => ∑ ab : Bool × Bool, φ (upd A ab)).sum
      · congr 1
        apply List.map_congr_left
        intro A _
        exact h4 A
      · exact list_sum_fintype_comm _ _
    rw [hlhs]
    have hih : ∀ ab : Bool × Bool,
        ((allEdgeAssignments rest).map fun A => φ (upd A ab)).sum =
        ∑ g : { e // e ∈ rest } → Bool × Bool, φ (upd (toAssign rest g) ab) := by
      intro ab
      apply sum_allEdgeAssignments_eq_fintype rest hrest (fun A => φ (upd A ab))
      intro A B hAB
      apply hdep
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · simp [hupd_ij, hupd_ji]
      · rw [(hupd_rest A ab e he').1, (hupd_rest A ab e he').2,
            (hupd_rest B ab e he').1, (hupd_rest B ab e he').2]
        exact hAB e he'
    simp_rw [hih]
    let splitEquiv :
        (Bool × Bool) × ({ e // e ∈ rest } → Bool × Bool) ≃
        ({ e // e ∈ (i, j) :: rest } → Bool × Bool) :=
      { toFun := fun ⟨ab, g⟩ ⟨e, he⟩ =>
          if h : e = (i, j) then ab
          else g ⟨e, (List.mem_cons.mp he).resolve_left h⟩
        invFun := fun G => (G e0, fun ⟨e, he⟩ => G ⟨e, List.mem_cons_of_mem _ he⟩)
        left_inv := fun ⟨ab, g⟩ => by
          ext
          · simp [e0]
          · simp [e0]
          · rename_i e
            have hne : e.1 ≠ (i, j) := fun h => h1 (h ▸ e.2)
            simp [hne]
          · rename_i e
            have hne : e.1 ≠ (i, j) := fun h => h1 (h ▸ e.2)
            simp [hne]
        right_inv := fun G => by
          funext ⟨e, he⟩
          by_cases h : e = (i, j)
          · subst h; simp [e0]
          · simp [h] }
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv splitEquiv _ _ ?_
    intro ⟨ab, g⟩
    apply hdep
    intro e he
    have hvcons : ValidEdges ((i, j) :: rest) := ⟨hij, h1, h2, hrest⟩
    have hta := toAssign_edge hvcons (splitEquiv (ab, g)) ⟨e, he⟩
    rw [hta.1, hta.2]
    rcases List.mem_cons.mp he with rfl | he'
    · simp [hupd_ij, hupd_ji, splitEquiv]
    · have hne : e ≠ (i, j) := fun h => h1 (h ▸ he')
      have htar := toAssign_edge hrest g ⟨e, he'⟩
      rw [(hupd_rest _ ab e he').1, (hupd_rest _ ab e he').2, htar.1, htar.2]
      simp [splitEquiv, hne]

/-! ### Part C: Neighbors, permutations, and `lookupAssoc` lemmas -/

private lemma mem_neighbors_iff {n : Nat} {edges : List (Nat × Nat)}
    (hv : isValidGraph n edges) {v u : Nat} :
    u ∈ neighbors edges v ↔ (v, u) ∈ edges ∨ (u, v) ∈ edges := by
  unfold neighbors
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, b⟩, he, hres⟩
    by_cases h1 : a == v
    · simp only [h1, ↓reduceIte, Option.some.injEq] at hres
      have ha : a = v := beq_iff_eq.mp h1
      subst a
      subst hres
      exact Or.inl he
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hres
      by_cases h2 : b == v
      · simp only [h2, ↓reduceIte, Option.some.injEq] at hres
        have hb : b = v := beq_iff_eq.mp h2
        subst b
        subst hres
        exact Or.inr he
      · simp [h2] at hres
  · rintro (he | he)
    · refine ⟨(v, u), he, ?_⟩
      simp
    · refine ⟨(u, v), he, ?_⟩
      have hne : u ≠ v := (hv.2.1 (u, v) he).2.2
      have h1 : (u == v) = false := beq_false_of_ne hne
      simp [h1]

private lemma nodup_neighbors {n : Nat} {edges : List (Nat × Nat)}
    (hv : isValidGraph n edges) (v : Nat) : (neighbors edges v).Nodup := by
  rcases hv with ⟨hnodup, hbounds, hnoopp⟩
  unfold neighbors
  induction edges with
  | nil => simp
  | cons e rest ih =>
    rcases e with ⟨a, b⟩
    rw [List.nodup_cons] at hnodup
    have ih' : (List.filterMap (fun e : Nat × Nat =>
        if (e.1 == v) = true then some e.2 else if (e.2 == v) = true then some e.1 else none) rest).Nodup := by
      apply ih hnodup.2
      · intro e' he'; exact hbounds e' (List.mem_cons_of_mem _ he')
      · intro e' he' hopp; exact hnoopp e' (List.mem_cons_of_mem _ he') (List.mem_cons_of_mem _ hopp)
    simp only [List.filterMap_cons]
    cases h1 : (a == v)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases h2 : (b == v)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih'
      · simp only [↓reduceIte, List.nodup_cons]
        refine ⟨?_, ih'⟩
        intro hmem
        have hb : b = v := beq_iff_eq.mp h2
        subst b
        have hrest_v : isValidGraph n rest :=
          ⟨hnodup.2, fun e' he' => hbounds e' (List.mem_cons_of_mem _ he'),
           fun e' he' hopp => hnoopp e' (List.mem_cons_of_mem _ he') (List.mem_cons_of_mem _ hopp)⟩
        have := (mem_neighbors_iff hrest_v).mp hmem
        rcases this with h | h
        · exact hnoopp (a, v) (by simp) (List.mem_cons_of_mem _ h)
        · exact hnodup.1 h
    · simp only [↓reduceIte, List.nodup_cons]
      refine ⟨?_, ih'⟩
      intro hmem
      have ha : a = v := beq_iff_eq.mp h1
      subst a
      have hrest_v : isValidGraph n rest :=
        ⟨hnodup.2, fun e' he' => hbounds e' (List.mem_cons_of_mem _ he'),
         fun e' he' hopp => hnoopp e' (List.mem_cons_of_mem _ he') (List.mem_cons_of_mem _ hopp)⟩
      have := (mem_neighbors_iff hrest_v).mp hmem
      rcases this with h | h
      · exact hnodup.1 h
      · exact hnoopp (v, b) (by simp) (List.mem_cons_of_mem _ h)

private lemma spinorTerm_congr {n : Nat} {edges : List (Nat × Nat)}
    (hv : isValidGraph n edges) (x y : Nat → Int) (A B : Nat → Nat → Bool)
    (hAB : ∀ e ∈ edges, A e.1 e.2 = B e.1 e.2 ∧ A e.2 e.1 = B e.2 e.1) :
    omegaProd edges A * fullTensorHom n edges x y A =
    omegaProd edges B * fullTensorHom n edges x y B := by
  congr 1
  · unfold omegaProd
    congr 1
    apply List.map_congr_left
    intro e he
    rw [(hAB e he).1, (hAB e he).2]
  · unfold fullTensorHom
    congr 1
    apply List.map_congr_left
    intro v _
    unfold vertexTensorHom
    dsimp only
    congr 1
    apply List.map_congr_left
    intro p _
    congr 1
    apply List.map_congr_left
    intro jp hjp
    have hmem : jp.1 ∈ neighbors edges v := (List.of_mem_zip hjp).1
    rcases (mem_neighbors_iff hv).mp hmem with h | h
    · rw [(hAB (v, jp.1) h).1]
    · rw [(hAB (jp.1, v) h).2]

private lemma spinorIGHom_eq_fintype {n : Nat} {edges : List (Nat × Nat)}
    (hv : isValidGraph n edges) (x y : Nat → Int) :
    spinorIGHom n edges x y =
      ∑ g : { e // e ∈ edges } → Bool × Bool,
        omegaProd edges (toAssign edges g) * fullTensorHom n edges x y (toAssign edges g) :=
  sum_allEdgeAssignments_eq_fintype edges (validEdges_of_isValidGraph hv) _
    (spinorTerm_congr hv x y)

private lemma mem_insertEverywhere_perm {α : Type} (x : α) :
    ∀ (l q : List α), q ∈ insertEverywhere x l → q.Perm (x :: l)
  | [], q, hq => by
    simp [insertEverywhere] at hq
    rw [hq]
  | y :: ys, q, hq => by
    simp only [insertEverywhere, List.mem_cons, List.mem_map] at hq
    rcases hq with rfl | ⟨t, ht, rfl⟩
    · exact List.Perm.refl _
    · have hp : t.Perm (x :: ys) := mem_insertEverywhere_perm x ys t ht
      exact (List.Perm.cons y hp).trans (List.Perm.swap x y ys)

private lemma mem_perms_perm {α : Type} :
    ∀ (l p : List α), p ∈ perms l → p.Perm l
  | [], p, hp => by
    simp [perms] at hp
    rw [hp]
  | x :: xs, p, hp => by
    simp only [perms, List.mem_flatMap] at hp
    rcases hp with ⟨r, hr, hpr⟩
    exact (mem_insertEverywhere_perm x r p hpr).trans (List.Perm.cons x (mem_perms_perm xs r hr))

private lemma lookupAssoc_zip_of_nodup :
    ∀ (ks vs : List Nat), ks.Nodup → ks.length = vs.length →
      ∀ (p : Nat × Nat), p ∈ ks.zip vs → lookupAssoc (ks.zip vs) p.1 = p.2
  | [], _, _, _, _, hp => by simp at hp
  | _ :: _, [], _, hlen, _, _ => by simp at hlen
  | k :: ks, v :: vs, hnd, hlen, p, hp => by
    rw [List.nodup_cons] at hnd
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · simp [lookupAssoc]
    · have hk_ne : k ≠ p.1 := fun h => hnd.1 (h ▸ (List.of_mem_zip hp').1)
      have hbeq : (k == p.1) = false := beq_false_of_ne hk_ne
      simp only [List.zip_cons_cons, lookupAssoc, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact lookupAssoc_zip_of_nodup ks vs hnd.2 (by simpa using hlen) p hp'

private lemma map_fst_zip_eq {α β γ : Type} (l1 : List α) (l2 : List β) (hlen : l1.length = l2.length)
    (f : α → γ) :
    (l1.zip l2).map (fun p => f p.1) = l1.map f := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons a as ih =>
    cases l2 with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.zip_cons_cons, List.map_cons]
      congr 1
      exact ih bs (by simpa using hlen)

private lemma map_snd_zip_eq {α β γ : Type} (l1 : List α) (l2 : List β) (hlen : l1.length = l2.length)
    (f : β → γ) :
    (l1.zip l2).map (fun p => f p.2) = l2.map f := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases l2 with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.zip_cons_cons, List.map_cons]
      congr 1
      exact ih bs (by simpa using hlen)

/-! ### Part D: Local permutations, double-product regrouping, and Part 1 (`spinorIGHom = permIGHom`) -/

private def foldPerms (edges : List (Nat × Nat)) (vs : List Nat) : List (List (List Nat)) :=
  vs.foldr
    (fun v acc => (perms (neighbors edges v)).flatMap fun p => acc.map (p :: ·))
    [[]]

private lemma prod_map_sum_eq_sum_foldPerms (edges : List (Nat × Nat))
    (F : Nat → List Nat → Int) :
    ∀ vs : List Nat,
      (vs.map fun v => ((perms (neighbors edges v)).map (F v)).sum).prod =
      ((foldPerms edges vs).map fun ps => ((vs.zip ps).map fun vp => F vp.1 vp.2).prod).sum
  | [] => by simp [foldPerms]
  | v :: rest => by
    simp only [List.map_cons, List.prod_cons, foldPerms, List.foldr_cons]
    rw [prod_map_sum_eq_sum_foldPerms edges F rest]
    simp only [List.map_flatMap, list_sum_flatMap, List.map_map]
    rw [← list_sum_mul_right]
    congr 1
    apply List.map_congr_left
    intro p _
    rw [← list_sum_mul_left]
    rfl

private lemma mem_foldPerms_spec (edges : List (Nat × Nat)) :
    ∀ (vs : List Nat) (ps : List (List Nat)),
      ps ∈ foldPerms edges vs →
        ps.length = vs.length ∧
        ∀ (i : Nat) (hi : i < vs.length),
          ps.getD i [] ∈ perms (neighbors edges (vs[i]))
  | [], ps, hps => by
    simp [foldPerms] at hps
    rw [hps]
    exact ⟨rfl, fun i hi => by simp at hi⟩
  | v :: rest, ps, hps => by
    simp only [foldPerms, List.foldr_cons, List.mem_flatMap, List.mem_map] at hps
    rcases hps with ⟨p, hp, qs, hqs, rfl⟩
    have ⟨hqlen, hqspec⟩ := mem_foldPerms_spec edges rest qs hqs
    refine ⟨by simp [hqlen], ?_⟩
    intro i hi
    cases i with
    | zero => simpa using hp
    | succ j =>
      have hj : j < rest.length := by simpa using hi
      simpa using hqspec j hj

private lemma mem_allLocalPerms_spec {n : Nat} {edges : List (Nat × Nat)} {ps : List (List Nat)}
    (hps : ps ∈ allLocalPerms n edges) :
    ps.length = n ∧ ∀ v, v < n → ps.getD v [] ∈ perms (neighbors edges v) := by
  have ⟨hlen, hspec⟩ := mem_foldPerms_spec edges (List.range n) ps hps
  refine ⟨by simpa using hlen, ?_⟩
  intro v hv
  have h1 := hspec v (by simpa using hv)
  simpa [List.getElem_range] using h1

private lemma map_zip_range_eq {n : Nat} {ps : List (List Nat)} (hlen : ps.length = n)
    (G : Nat → List Nat → Int) :
    ((List.range n).zip ps).map (fun vp => G vp.1 vp.2) =
      (List.range n).map (fun v => G v (ps.getD v [])) := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    have hi : i < n := by simpa using h2
    have hips : i < ps.length := by omega
    simp [List.getElem_zip, List.getElem_range, List.getD_eq_getElem?_getD, hips]

private lemma prod_range_neighbors_eq_prod_edges {n : Nat} {edges : List (Nat × Nat)}
    (hv : isValidGraph n edges) (f : Nat → Nat → Int) :
    ((List.range n).map fun v => ((neighbors edges v).map fun u => f v u).prod).prod =
      (edges.map fun e => f e.1 e.2 * f e.2 e.1).prod := by
  rcases hv with ⟨hnodup, hbounds, hnoopp⟩
  induction edges with
  | nil =>
    simp [neighbors]
  | cons e rest ih =>
    rcases e with ⟨i, j⟩
    rw [List.nodup_cons] at hnodup
    have hij_bounds := hbounds (i, j) (by simp)
    have hi : i < n := hij_bounds.1
    have hj : j < n := hij_bounds.2.1
    have hij : i ≠ j := hij_bounds.2.2
    have ih' := ih hnodup.2
      (fun e' he' => hbounds e' (List.mem_cons_of_mem _ he'))
      (fun e' he' hopp => hnoopp e' (List.mem_cons_of_mem _ he') (List.mem_cons_of_mem _ hopp))
    rw [list_prod_range] at ih' ⊢
    simp only [List.map_cons, List.prod_cons, ← ih']
    let g : Nat → Int := fun v => ((neighbors rest v).map fun u => f v u).prod
    have hstep : ∀ v, ((neighbors ((i, j) :: rest) v).map fun u => f v u).prod =
        (if v = i then f i j else if v = j then f j i else 1) * g v := by
      intro v
      unfold neighbors
      simp only [List.filterMap_cons]
      by_cases hvi : v = i
      · subst v
        have h1 : (i == i) = true := by simp
        simp only [h1, ↓reduceIte, List.map_cons, List.prod_cons, g, neighbors]
      · have h1 : (i == v) = false := beq_false_of_ne (Ne.symm hvi)
        by_cases hvj : v = j
        · subst v
          have h2 : (j == j) = true := by simp
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, hvi, List.map_cons, List.prod_cons,
            g, neighbors]
        · have h2 : (j == v) = false := beq_false_of_ne (Ne.symm hvj)
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, hvi, hvj, one_mul, g, neighbors]
    calc
      ∏ v ∈ Finset.range n, ((neighbors ((i, j) :: rest) v).map fun u => f v u).prod
          = ∏ v ∈ Finset.range n, ((if v = i then f i j else if v = j then f j i else 1) * g v) := by
            apply Finset.prod_congr rfl
            intro v _
            exact hstep v
      _ = (∏ v ∈ Finset.range n, (if v = i then f i j else if v = j then f j i else 1)) *
            ∏ v ∈ Finset.range n, g v := Finset.prod_mul_distrib
      _ = f i j * f j i * ∏ v ∈ Finset.range n, g v := by
            congr 1
            rw [← Finset.mul_prod_erase (Finset.range n) _ (Finset.mem_range.mpr hi)]
            simp only [↓reduceIte]
            have hj_er : j ∈ (Finset.range n).erase i :=
              Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_range.mpr hj⟩
            rw [← Finset.mul_prod_erase _ _ hj_er]
            simp only [hij.symm, ↓reduceIte]
            have hrest1 : ∏ v ∈ ((Finset.range n).erase i).erase j,
                (if v = i then f i j else if v = j then f j i else 1) = 1 := by
              apply Finset.prod_eq_one
              intro v hv
              have hvj : v ≠ j := (Finset.mem_erase.mp hv).1
              have hvi : v ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
              simp [hvi, hvj]
            rw [hrest1, mul_one]

private lemma fullTensorHom_eq_sum_allLocalPerms {n : Nat} {edges : List (Nat × Nat)}
    (hv : isValidGraph n edges) (x y : Nat → Int) (A : Nat → Nat → Bool) :
    fullTensorHom n edges x y A =
      ((allLocalPerms n edges).map fun ps =>
        (edges.map fun e =>
          spinorHom x y (applyLocalPerm edges ps e.1 e.2) (A e.1 e.2) *
          spinorHom x y (applyLocalPerm edges ps e.2 e.1) (A e.2 e.1)).prod).sum := by
  unfold fullTensorHom vertexTensorHom
  dsimp only
  let F : Nat → List Nat → Int :=
    fun v p => (((neighbors edges v).zip p).map fun (jp : Nat × Nat) => spinorHom x y jp.2 (A v jp.1)).prod
  have h1 :
      ((List.range n).map fun v => ((perms (neighbors edges v)).map (F v)).sum).prod =
      ((allLocalPerms n edges).map fun ps =>
        (((List.range n).zip ps).map fun vp => F vp.1 vp.2).prod).sum :=
    prod_map_sum_eq_sum_foldPerms edges F (List.range n)
  rw [h1]
  congr 1
  apply List.map_congr_left
  intro ps hps
  have ⟨hlen, hps_spec⟩ := mem_allLocalPerms_spec hps
  rw [map_zip_range_eq hlen F]
  dsimp only [F]
  have hvertex :
      ((List.range n).map fun v =>
        (((neighbors edges v).zip (ps.getD v [])).map fun jp =>
          spinorHom x y jp.2 (A v jp.1)).prod) =
      ((List.range n).map fun v =>
        ((neighbors edges v).map fun u =>
          spinorHom x y (applyLocalPerm edges ps v u) (A v u)).prod) := by
    apply List.map_congr_left
    intro v hv_mem
    have hv_lt : v < n := List.mem_range.mp hv_mem
    have hperm : (ps.getD v []).Perm (neighbors edges v) :=
      mem_perms_perm _ _ (hps_spec v hv_lt)
    have hlen_v : (neighbors edges v).length = (ps.getD v []).length := hperm.length_eq.symm
    have hnd_v : (neighbors edges v).Nodup := nodup_neighbors hv v
    congr 1
    calc
      ((neighbors edges v).zip (ps.getD v [])).map (fun jp => spinorHom x y jp.2 (A v jp.1))
          = ((neighbors edges v).zip (ps.getD v [])).map
              (fun jp => spinorHom x y (applyLocalPerm edges ps v jp.1) (A v jp.1)) := by
            apply List.map_congr_left
            intro jp hjp
            unfold applyLocalPerm
            rw [lookupAssoc_zip_of_nodup (neighbors edges v) (ps.getD v []) hnd_v hlen_v jp hjp]
      _ = (neighbors edges v).map (fun u => spinorHom x y (applyLocalPerm edges ps v u) (A v u)) :=
            map_fst_zip_eq _ _ hlen_v (fun u => spinorHom x y (applyLocalPerm edges ps v u) (A v u))
  rw [hvertex]
  exact prod_range_neighbors_eq_prod_edges hv
    (fun v u => spinorHom x y (applyLocalPerm edges ps v u) (A v u))

private lemma sum_omega_spinor (x y : Nat → Int) (p q : Nat) :
    ∑ ab : Bool × Bool, omegaForm ab.1 ab.2 * (spinorHom x y p ab.1 * spinorHom x y q ab.2) =
      x p * y q - y p * x q := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, omegaForm, spinorHom,
    ↓reduceIte, Bool.false_eq_true]
  ring

theorem spinorIGHom_eq_permIGHom (n : Nat) (edges : List (Nat × Nat))
    (hv : isValidGraph n edges) (x y : Nat → Int) :
    spinorIGHom n edges x y = permIGHom n edges x y := by
  rw [spinorIGHom_eq_fintype hv]
  have hve := validEdges_of_isValidGraph hv
  have h1 :
      (∑ g : { e // e ∈ edges } → Bool × Bool,
        omegaProd edges (toAssign edges g) * fullTensorHom n edges x y (toAssign edges g)) =
      ∑ g : { e // e ∈ edges } → Bool × Bool,
        ((allLocalPerms n edges).map fun ps =>
          omegaProd edges (toAssign edges g) *
          (edges.map fun e =>
            spinorHom x y (applyLocalPerm edges ps e.1 e.2) (toAssign edges g e.1 e.2) *
            spinorHom x y (applyLocalPerm edges ps e.2 e.1) (toAssign edges g e.2 e.1)).prod).sum := by
    apply Finset.sum_congr rfl
    intro g _
    rw [fullTensorHom_eq_sum_allLocalPerms hv, ← list_sum_mul_left]
  rw [h1, ← list_sum_fintype_comm]
  unfold permIGHom
  congr 1
  apply List.map_congr_left
  intro ps _
  have hprod : ∀ g : { e // e ∈ edges } → Bool × Bool,
      omegaProd edges (toAssign edges g) *
      (edges.map fun e =>
        spinorHom x y (applyLocalPerm edges ps e.1 e.2) (toAssign edges g e.1 e.2) *
        spinorHom x y (applyLocalPerm edges ps e.2 e.1) (toAssign edges g e.2 e.1)).prod =
      ∏ e : { e // e ∈ edges },
        omegaForm (g e).1 (g e).2 *
        (spinorHom x y (applyLocalPerm edges ps e.1.1 e.1.2) (g e).1 *
         spinorHom x y (applyLocalPerm edges ps e.1.2 e.1.1) (g e).2) := by
    intro g
    unfold omegaProd
    rw [list_prod_eq_fintype_prod hv.1, list_prod_eq_fintype_prod hv.1, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro e _
    have hta := toAssign_edge hve g e
    rw [hta.1, hta.2]
  simp_rw [hprod]
  let factor : { e // e ∈ edges } → Bool × Bool → Int := fun e ab =>
    omegaForm ab.1 ab.2 *
    (spinorHom x y (applyLocalPerm edges ps e.1.1 e.1.2) ab.1 *
     spinorHom x y (applyLocalPerm edges ps e.1.2 e.1.1) ab.2)
  change (∑ g : { e // e ∈ edges } → Bool × Bool, ∏ e : { e // e ∈ edges }, factor e (g e)) = _
  rw [← Fintype.prod_sum factor]
  dsimp only [factor]
  rw [list_prod_eq_fintype_prod hv.1]
  apply Finset.prod_congr rfl
  intro e _
  exact sum_omega_spinor x y (applyLocalPerm edges ps e.1.1 e.1.2) (applyLocalPerm edges ps e.1.2 e.1.1)

/-! ### Part E: Orientation reversal (`H2` Part 2) -/

private lemma isValidGraph_flip {n : Nat} {pre post : List (Nat × Nat)} {i j : Nat}
    (hv : isValidGraph n (pre ++ (i, j) :: post)) :
    isValidGraph n (pre ++ (j, i) :: post) := by
  rcases hv with ⟨hnodup, hbounds, hnoopp⟩
  have hij_mem : (i, j) ∈ pre ++ (i, j) :: post := by simp
  have hij_b := hbounds (i, j) hij_mem
  have hji_not : (j, i) ∉ pre ++ (i, j) :: post := hnoopp (i, j) hij_mem
  have hji_not_pre : (j, i) ∉ pre := fun h => hji_not (List.mem_append_left _ h)
  have hji_not_post : (j, i) ∉ post := fun h => hji_not (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  rw [List.nodup_append] at hnodup
  rcases hnodup with ⟨hnd_pre, hnd_cons, hdisj⟩
  rw [List.nodup_cons] at hnd_cons
  have hij_not_pre : (i, j) ∉ pre := fun h => hdisj (i, j) h (i, j) (by simp) rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hnd_pre, List.nodup_cons.mpr ⟨hji_not_post, hnd_cons.2⟩, ?_⟩
    intro a ha b hb hab
    subst b
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact hji_not_pre ha
    · exact hdisj a ha a (List.mem_cons_of_mem _ hb') rfl
  · intro e he
    rcases List.mem_append.mp he with h | h
    · exact hbounds e (List.mem_append_left _ h)
    · rcases List.mem_cons.mp h with rfl | h'
      · exact ⟨hij_b.2.1, hij_b.1, hij_b.2.2.symm⟩
      · exact hbounds e (List.mem_append_right _ (List.mem_cons_of_mem _ h'))
  · intro e he hopp
    rcases List.mem_append.mp he with h1 | h1
    · rcases List.mem_append.mp hopp with h2 | h2
      · exact hnoopp e (List.mem_append_left _ h1) (List.mem_append_left _ h2)
      · rcases List.mem_cons.mp h2 with h2' | h2'
        · have heq : e = (i, j) := Prod.ext (Prod.mk.inj h2').2 (Prod.mk.inj h2').1
          exact hij_not_pre (heq ▸ h1)
        · exact hnoopp e (List.mem_append_left _ h1) (List.mem_append_right _ (List.mem_cons_of_mem _ h2'))
    · rcases List.mem_cons.mp h1 with rfl | h1'
      · rcases List.mem_append.mp hopp with h2 | h2
        · exact hij_not_pre h2
        · rcases List.mem_cons.mp h2 with h2' | h2'
          · exact hij_b.2.2 (Prod.mk.inj h2').1
          · exact hnd_cons.1 h2'
      · rcases List.mem_append.mp hopp with h2 | h2
        · exact hnoopp e (List.mem_append_right _ (List.mem_cons_of_mem _ h1')) (List.mem_append_left _ h2)
        · rcases List.mem_cons.mp h2 with h2' | h2'
          · have heq : e = (i, j) := Prod.ext (Prod.mk.inj h2').2 (Prod.mk.inj h2').1
            exact hnd_cons.1 (heq ▸ h1')
          · exact hnoopp e (List.mem_append_right _ (List.mem_cons_of_mem _ h1'))
              (List.mem_append_right _ (List.mem_cons_of_mem _ h2'))

private lemma neighbors_flip {pre post : List (Nat × Nat)} {i j : Nat} (hij : i ≠ j) (v : Nat) :
    neighbors (pre ++ (j, i) :: post) v = neighbors (pre ++ (i, j) :: post) v := by
  unfold neighbors
  simp only [List.filterMap_append, List.filterMap_cons]
  congr 1
  by_cases hvi : v = i
  · subst v
    have h1 : (j == i) = false := beq_false_of_ne hij.symm
    simp [h1]
  · by_cases hvj : v = j
    · subst v
      have h1 : (i == j) = false := beq_false_of_ne hij
      simp [h1]
    · have h1 : (i == v) = false := beq_false_of_ne (Ne.symm hvi)
      have h2 : (j == v) = false := beq_false_of_ne (Ne.symm hvj)
      simp [h1, h2]

theorem spinorIGHom_flip (n : Nat) (pre : List (Nat × Nat)) (i j : Nat) (post : List (Nat × Nat))
    (hv : isValidGraph n (pre ++ (i, j) :: post)) (x y : Nat → Int) :
    spinorIGHom n (pre ++ (j, i) :: post) x y = -spinorIGHom n (pre ++ (i, j) :: post) x y := by
  have hv' : isValidGraph n (pre ++ (j, i) :: post) := isValidGraph_flip hv
  have hij : i ≠ j := (hv.2.1 (i, j) (by simp)).2.2
  rw [spinorIGHom_eq_permIGHom n _ hv', spinorIGHom_eq_permIGHom n _ hv]
  have hnbr : neighbors (pre ++ (j, i) :: post) = neighbors (pre ++ (i, j) :: post) :=
    funext (neighbors_flip hij)
  unfold permIGHom allLocalPerms applyLocalPerm
  rw [hnbr, ← list_sum_neg]
  congr 1
  apply List.map_congr_left
  intro ps _
  simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons]
  ring

/-! ### Part F: `GL_2` covariance, homogeneity, and translation invariance (`H2` Parts 3 & 4) -/

theorem jGraphHom_gl2 (edges : List (Nat × Nat)) (a b c d : Int) (x y : Nat → Int) :
    jGraphHom edges (fun v => a * x v + b * y v) (fun v => c * x v + d * y v) =
      (a * d - b * c) ^ edges.length * jGraphHom edges x y := by
  unfold jGraphHom
  have hmap :
      (edges.map fun e =>
        (a * x e.1 + b * y e.1) * (c * x e.2 + d * y e.2) -
        (c * x e.1 + d * y e.1) * (a * x e.2 + b * y e.2)) =
      (edges.map fun e => (a * d - b * c) * (x e.1 * y e.2 - y e.1 * x e.2)) := by
    apply List.map_congr_left
    intro e _
    ring
  rw [hmap, list_prod_map_mul, list_prod_map_const]

theorem spinorIGHom_gl2 (n : Nat) (edges : List (Nat × Nat)) (hv : isValidGraph n edges)
    (a b c d : Int) (x y : Nat → Int) :
    spinorIGHom n edges (fun v => a * x v + b * y v) (fun v => c * x v + d * y v) =
      (a * d - b * c) ^ edges.length * spinorIGHom n edges x y := by
  rw [spinorIGHom_eq_permIGHom n edges hv, spinorIGHom_eq_permIGHom n edges hv]
  unfold permIGHom
  rw [← list_sum_mul_left]
  congr 1
  apply List.map_congr_left
  intro ps _
  have hmap :
      (edges.map fun e =>
        let pi_ij := applyLocalPerm edges ps e.1 e.2
        let pi_ji := applyLocalPerm edges ps e.2 e.1
        (a * x pi_ij + b * y pi_ij) * (c * x pi_ji + d * y pi_ji) -
        (c * x pi_ij + d * y pi_ij) * (a * x pi_ji + b * y pi_ji)) =
      (edges.map fun e =>
        let pi_ij := applyLocalPerm edges ps e.1 e.2
        let pi_ji := applyLocalPerm edges ps e.2 e.1
        (a * d - b * c) * (x pi_ij * y pi_ji - y pi_ij * x pi_ji)) := by
    apply List.map_congr_left
    intro e _
    ring
  rw [hmap, list_prod_map_mul, list_prod_map_const]

theorem spinorIG_homog_trans (n : Nat) (edges : List (Nat × Nat)) (hv : isValidGraph n edges)
    (c t : Int) (x : Nat → Int) :
    spinorIG n edges (fun v => c * x v) = c ^ edges.length * spinorIG n edges x ∧
    spinorIG n edges (fun v => x v + t) = spinorIG n edges x := by
  constructor
  · have h := spinorIGHom_gl2 n edges hv 1 0 0 c (fun _ => 1) x
    have h1 : (fun v => (1 : Int) * 1 + 0 * x v) = (fun _ => (1 : Int)) := by funext v; ring
    have h2 : (fun v => (0 : Int) * 1 + c * x v) = (fun v => c * x v) := by funext v; ring
    have h3 : (1 : Int) * c - 0 * 0 = c := by ring
    rw [h1, h2, h3] at h
    exact h
  · have h := spinorIGHom_gl2 n edges hv 1 0 t 1 (fun _ => 1) x
    have h1 : (fun v => (1 : Int) * 1 + 0 * x v) = (fun _ => (1 : Int)) := by funext v; ring
    have h2 : (fun v => t * 1 + 1 * x v) = (fun v => x v + t) := by funext v; ring
    have h3 : (1 : Int) * 1 - 0 * t = 1 := by ring
    rw [h1, h2, h3, one_pow, one_mul] at h
    exact h

/-! ### Part G: Projective vertex scaling (`H2` Part 5) -/

private lemma prod_edges_lam_eq_deg {n : Nat} {edges : List (Nat × Nat)}
    (hv : isValidGraph n edges) (lam : Nat → Int) :
    (edges.map fun e => lam e.1 * lam e.2).prod =
      ((List.range n).map fun v => (lam v) ^ (neighbors edges v).length).prod := by
  rw [← prod_range_neighbors_eq_prod_edges hv (fun v _ => lam v)]
  congr 1
  apply List.map_congr_left
  intro v _
  exact list_prod_map_const (neighbors edges v) (lam v)

theorem jGraphHom_scaling (n : Nat) (edges : List (Nat × Nat)) (hv : isValidGraph n edges)
    (lam x y : Nat → Int) :
    jGraphHom edges (fun v => lam v * x v) (fun v => lam v * y v) =
      ((List.range n).map fun v => (lam v) ^ (neighbors edges v).length).prod *
        jGraphHom edges x y := by
  unfold jGraphHom
  have hmap :
      (edges.map fun e =>
        (lam e.1 * x e.1) * (lam e.2 * y e.2) - (lam e.1 * y e.1) * (lam e.2 * x e.2)) =
      (edges.map fun e => (lam e.1 * lam e.2) * (x e.1 * y e.2 - y e.1 * x e.2)) := by
    apply List.map_congr_left
    intro e _
    ring
  rw [hmap, list_prod_map_mul, prod_edges_lam_eq_deg hv lam]

theorem spinorIGHom_scaling (n : Nat) (edges : List (Nat × Nat)) (hv : isValidGraph n edges)
    (lam x y : Nat → Int) :
    spinorIGHom n edges (fun v => lam v * x v) (fun v => lam v * y v) =
      ((List.range n).map fun v => (lam v) ^ (neighbors edges v).length).prod *
        spinorIGHom n edges x y := by
  rw [spinorIGHom_eq_permIGHom n edges hv, spinorIGHom_eq_permIGHom n edges hv]
  unfold permIGHom
  rw [← list_sum_mul_left]
  congr 1
  apply List.map_congr_left
  intro ps hps
  have ⟨_, hps_spec⟩ := mem_allLocalPerms_spec hps
  have hmap :
      (edges.map fun e =>
        let pi_ij := applyLocalPerm edges ps e.1 e.2
        let pi_ji := applyLocalPerm edges ps e.2 e.1
        (lam pi_ij * x pi_ij) * (lam pi_ji * y pi_ji) -
        (lam pi_ij * y pi_ij) * (lam pi_ji * x pi_ji)) =
      (edges.map fun e =>
        let pi_ij := applyLocalPerm edges ps e.1 e.2
        let pi_ji := applyLocalPerm edges ps e.2 e.1
        (lam pi_ij * lam pi_ji) * (x pi_ij * y pi_ji - y pi_ij * x pi_ji)) := by
    apply List.map_congr_left
    intro e _
    ring
  rw [hmap, list_prod_map_mul]
  congr 1
  rw [← prod_range_neighbors_eq_prod_edges hv (fun v u => lam (applyLocalPerm edges ps v u))]
  have hperm_prod :
      ((List.range n).map fun v =>
        ((neighbors edges v).map fun u => lam (applyLocalPerm edges ps v u)).prod) =
      ((List.range n).map fun v =>
        ((neighbors edges v).map fun u => lam u).prod) := by
    apply List.map_congr_left
    intro v hv_mem
    have hv_lt : v < n := List.mem_range.mp hv_mem
    have hperm : (ps.getD v []).Perm (neighbors edges v) :=
      mem_perms_perm _ _ (hps_spec v hv_lt)
    have hlen_v : (neighbors edges v).length = (ps.getD v []).length := hperm.length_eq.symm
    have hnd_v : (neighbors edges v).Nodup := nodup_neighbors hv v
    have hlist :
        ((neighbors edges v).map fun u => lam (applyLocalPerm edges ps v u)) =
        (ps.getD v []).map lam := by
      calc
        ((neighbors edges v).map fun u => lam (applyLocalPerm edges ps v u))
            = ((neighbors edges v).zip (ps.getD v [])).map
                (fun jp => lam (applyLocalPerm edges ps v jp.1)) :=
              (map_fst_zip_eq _ _ hlen_v _).symm
        _ = ((neighbors edges v).zip (ps.getD v [])).map (fun jp => lam jp.2) := by
              apply List.map_congr_left
              intro jp hjp
              unfold applyLocalPerm
              rw [lookupAssoc_zip_of_nodup (neighbors edges v) (ps.getD v []) hnd_v hlen_v jp hjp]
        _ = (ps.getD v []).map lam := map_snd_zip_eq _ _ hlen_v _
    rw [hlist]
    exact (hperm.map lam).prod_eq
  rw [hperm_prod, prod_range_neighbors_eq_prod_edges hv (fun _ u => lam u)]
  have hcomm : (edges.map fun e => lam e.2 * lam e.1) = (edges.map fun e => lam e.1 * lam e.2) := by
    apply List.map_congr_left
    intro e _
    exact mul_comm _ _
  rw [hcomm, prod_edges_lam_eq_deg hv lam]

end OMA.Proof_mo_382335_R1_H2

theorem OMA.solution : OMA.R_mo_382335_R1.H2 :=
  ⟨OMA.Proof_mo_382335_R1_H2.spinorIGHom_eq_permIGHom,
   OMA.Proof_mo_382335_R1_H2.spinorIGHom_flip,
   OMA.Proof_mo_382335_R1_H2.spinorIG_homog_trans,
   fun n edges hv a b c d x y =>
     ⟨OMA.Proof_mo_382335_R1_H2.spinorIGHom_gl2 n edges hv a b c d x y,
      OMA.Proof_mo_382335_R1_H2.jGraphHom_gl2 edges a b c d x y⟩,
   fun n edges hv lam x y =>
     ⟨OMA.Proof_mo_382335_R1_H2.spinorIGHom_scaling n edges hv lam x y,
      OMA.Proof_mo_382335_R1_H2.jGraphHom_scaling n edges hv lam x y⟩⟩
