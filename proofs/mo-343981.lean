import OMAStatements.S_mo_343981

/-!
# Disproof of MO 343981 (Higher-Dimensional Outer Space Properties)

For every rank `n = k + 3 ≥ 3`, we construct an explicit 4-cycle of trivalent maximal simplices
`S0, S1, S2, S12` in reduced projective Outer Space `CV_n` (obtained by blowing up two disjoint
non-loop edges of a `K_4` with a `k`-rung ladder in two independent ways each) sharing codim-1
faces `SF1, SF2, SF1p, SF2p`. Using cyclically reduced word lengths of two fixed elements of `F_n`
and a `ZMod 2` coboundary rank-nullity bound `|H| + 6 ≤ 6n`, we prove that all three properties
(`SeparatesAdjacentMaximal n`, `PathUniqueness n`, and `ExistsCoveringSequence n`) fail for every
`n ≥ 3`.
-/

namespace MO343981Proof

open OMA.S_mo_343981

section Walks

variable {G G₁ G₂ : SerreGraph}

private lemma isWalk_append {u v w : G.V} {p q : List G.H}
    (hp : IsWalk G u v p) (hq : IsWalk G v w q) : IsWalk G u w (p ++ q) := by
  induction p generalizing u with
  | nil =>
    simp only [IsWalk] at hp
    subst hp; exact hq
  | cons h t ih =>
    exact ⟨hp.1, ih hp.2⟩

private lemma isWalk_revWalk {u v : G.V} {p : List G.H}
    (hp : IsWalk G u v p) : IsWalk G v u (revWalk G p) := by
  induction p generalizing u with
  | nil =>
    simp only [IsWalk] at hp
    simp [revWalk, IsWalk, hp]
  | cons h t ih =>
    have hstep : IsWalk G (G.tgt h) u [G.rev h] := by
      simp [IsWalk, SerreGraph.tgt, G.rev_rev, hp.1]
    have : revWalk G (h :: t) = revWalk G t ++ [G.rev h] := by
      simp [revWalk]
    rw [this]
    exact isWalk_append (ih hp.2) hstep

private lemma revWalk_nil (G : SerreGraph) : revWalk G [] = [] := rfl

private lemma revWalk_singleton (G : SerreGraph) (h : G.H) :
    revWalk G [h] = [G.rev h] := rfl

private lemma revWalk_append (G : SerreGraph) (p q : List G.H) :
    revWalk G (p ++ q) = revWalk G q ++ revWalk G p := by
  simp [revWalk]

private lemma revWalk_revWalk (G : SerreGraph) (p : List G.H) :
    revWalk G (revWalk G p) = p := by
  simp [revWalk, List.map_reverse, Function.comp_def, G.rev_rev]

private lemma walkEquiv_refl (G : SerreGraph) (w : List G.H) : WalkEquiv G w w :=
  Relation.EqvGen.refl w

private lemma walkEquiv_symm {w₁ w₂ : List G.H} (h : WalkEquiv G w₁ w₂) :
    WalkEquiv G w₂ w₁ :=
  Relation.EqvGen.symm _ _ h

private lemma walkEquiv_trans {w₁ w₂ w₃ : List G.H}
    (h₁ : WalkEquiv G w₁ w₂) (h₂ : WalkEquiv G w₂ w₃) : WalkEquiv G w₁ w₃ :=
  Relation.EqvGen.trans _ _ _ h₁ h₂

private lemma walkEquiv_append_left (p : List G.H) {w₁ w₂ : List G.H}
    (h : WalkEquiv G w₁ w₂) : WalkEquiv G (p ++ w₁) (p ++ w₂) := by
  induction h with
  | rel x y hxy =>
    rcases hxy with ⟨a, b, e, rfl, rfl⟩
    exact Relation.EqvGen.rel _ _ ⟨p ++ a, b, e, by simp [List.append_assoc],
      by simp [List.append_assoc]⟩
  | refl => exact walkEquiv_refl _ _
  | symm _ _ _ ih => exact walkEquiv_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact walkEquiv_trans ih₁ ih₂

private lemma walkEquiv_append_right {w₁ w₂ : List G.H} (q : List G.H)
    (h : WalkEquiv G w₁ w₂) : WalkEquiv G (w₁ ++ q) (w₂ ++ q) := by
  induction h with
  | rel x y hxy =>
    rcases hxy with ⟨a, b, e, rfl, rfl⟩
    exact Relation.EqvGen.rel _ _ ⟨a, b ++ q, e, by simp [List.append_assoc],
      by simp [List.append_assoc]⟩
  | refl => exact walkEquiv_refl _ _
  | symm _ _ _ ih => exact walkEquiv_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact walkEquiv_trans ih₁ ih₂

private lemma walkEquiv_append {a₁ a₂ b₁ b₂ : List G.H}
    (ha : WalkEquiv G a₁ a₂) (hb : WalkEquiv G b₁ b₂) :
    WalkEquiv G (a₁ ++ b₁) (a₂ ++ b₂) :=
  walkEquiv_trans (walkEquiv_append_right b₁ ha) (walkEquiv_append_left a₂ hb)

private lemma walkEquiv_cancel_pair (G : SerreGraph) (h : G.H) :
    WalkEquiv G [h, G.rev h] [] :=
  Relation.EqvGen.rel _ _ ⟨[], [], h, rfl, rfl⟩

private lemma walkEquiv_append_revWalk (G : SerreGraph) (p : List G.H) :
    WalkEquiv G (p ++ revWalk G p) [] := by
  induction p with
  | nil => exact walkEquiv_refl _ _
  | cons h t ih =>
    have h1 : (h :: t) ++ revWalk G (h :: t) = [h] ++ (t ++ revWalk G t) ++ [G.rev h] := by
      simp [revWalk, List.append_assoc]
    rw [h1]
    have h2 : WalkEquiv G ([h] ++ (t ++ revWalk G t) ++ [G.rev h]) ([h] ++ [] ++ [G.rev h]) :=
      walkEquiv_append_right [G.rev h] (walkEquiv_append_left [h] ih)
    exact walkEquiv_trans h2 (walkEquiv_cancel_pair G h)

private lemma walkEquiv_revWalk_append (G : SerreGraph) (p : List G.H) :
    WalkEquiv G (revWalk G p ++ p) [] := by
  have := walkEquiv_append_revWalk G (revWalk G p)
  rwa [revWalk_revWalk] at this

private lemma walkEquiv_revWalk {w₁ w₂ : List G.H} (h : WalkEquiv G w₁ w₂) :
    WalkEquiv G (revWalk G w₁) (revWalk G w₂) := by
  induction h with
  | rel x y hxy =>
    rcases hxy with ⟨a, b, e, rfl, rfl⟩
    refine Relation.EqvGen.rel _ _ ⟨revWalk G b, revWalk G a, e, ?_, ?_⟩
    · simp [revWalk, G.rev_rev, List.append_assoc]
    · simp [revWalk, List.append_assoc]
  | refl => exact walkEquiv_refl _ _
  | symm _ _ _ ih => exact walkEquiv_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact walkEquiv_trans ih₁ ih₂

private lemma walkEquiv_map {f : G₁.H → G₂.H} (hf : ∀ h, G₂.rev (f h) = f (G₁.rev h))
    {w₁ w₂ : List G₁.H} (hw : WalkEquiv G₁ w₁ w₂) :
    WalkEquiv G₂ (w₁.map f) (w₂.map f) := by
  induction hw with
  | rel x y hxy =>
    rcases hxy with ⟨a, b, e, rfl, rfl⟩
    refine Relation.EqvGen.rel _ _ ⟨a.map f, b.map f, f e, ?_, by simp⟩
    simp [hf]
  | refl => exact walkEquiv_refl _ _
  | symm _ _ _ ih => exact walkEquiv_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact walkEquiv_trans ih₁ ih₂

private lemma revWalk_map {f : G₁.H → G₂.H} (hf : ∀ h, G₂.rev (f h) = f (G₁.rev h))
    (w : List G₁.H) : (revWalk G₁ w).map f = revWalk G₂ (w.map f) := by
  simp [revWalk, List.map_reverse, List.map_map, Function.comp_def, hf]

private lemma walkEquiv_collapseFilter (F : Finset G₁.H) (hF : ∀ h ∈ F, G₁.rev h ∈ F)
    (f : G₁.H → G₂.H) (hf : ∀ h, h ∉ F → G₂.rev (f h) = f (G₁.rev h))
    {w₁ w₂ : List G₁.H} (hw : WalkEquiv G₁ w₁ w₂) :
    letI := G₁.decEqH
    WalkEquiv G₂ ((w₁.filter (fun h => decide (h ∉ F))).map f)
      ((w₂.filter (fun h => decide (h ∉ F))).map f) := by
  letI := G₁.decEqH
  induction hw with
  | rel x y hxy =>
    rcases hxy with ⟨a, b, e, rfl, rfl⟩
    by_cases he : e ∈ F
    · have hrev : G₁.rev e ∈ F := hF e he
      simp [he, hrev]
      exact walkEquiv_refl _ _
    · have hrev : G₁.rev e ∉ F := fun hr => he (by simpa [G₁.rev_rev] using hF _ hr)
      refine Relation.EqvGen.rel _ _
        ⟨(a.filter (fun h => decide (h ∉ F))).map f,
         (b.filter (fun h => decide (h ∉ F))).map f, f e, ?_, ?_⟩
      · simp [he, hrev, hf e he, List.filter_append, List.map_append]
      · simp [List.filter_append, List.map_append]
  | refl => exact walkEquiv_refl _ _
  | symm _ _ _ ih => exact walkEquiv_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact walkEquiv_trans ih₁ ih₂

private lemma revWalk_collapseFilter (F : Finset G₁.H) (hF : ∀ h ∈ F, G₁.rev h ∈ F)
    (f : G₁.H → G₂.H) (hf : ∀ h, h ∉ F → G₂.rev (f h) = f (G₁.rev h))
    (w : List G₁.H) :
    letI := G₁.decEqH
    ((revWalk G₁ w).filter (fun h => decide (h ∉ F))).map f =
      revWalk G₂ ((w.filter (fun h => decide (h ∉ F))).map f) := by
  letI := G₁.decEqH
  induction w with
  | nil => simp [revWalk]
  | cons h t ih =>
    have hr : revWalk G₁ (h :: t) = revWalk G₁ t ++ [G₁.rev h] := by simp [revWalk]
    rw [hr, List.filter_append, List.map_append, ih]
    by_cases hh : h ∈ F
    · have hrev : G₁.rev h ∈ F := hF h hh
      simp [hh, hrev]
    · have hrev : G₁.rev h ∉ F := fun h' => hh (by simpa [G₁.rev_rev] using hF _ h')
      simp [hh, hrev, revWalk, hf h hh]

-- Reduced walks and cyclic reduction

private def IsReduced (G : SerreGraph) : List G.H → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => b ≠ G.rev a ∧ IsReduced G (b :: t)

private def consRed (G : SerreGraph) (h : G.H) : List G.H → List G.H
  | [] => [h]
  | h' :: t =>
    letI := G.decEqH
    if h' = G.rev h then t else h :: h' :: t

private def reduceWalk (G : SerreGraph) (w : List G.H) : List G.H :=
  w.foldr (consRed G) []

private lemma isReduced_tail {a : G.H} {t : List G.H} (h : IsReduced G (a :: t)) :
    IsReduced G t := by
  cases t with
  | nil => trivial
  | cons b s => exact h.2

private lemma isReduced_consRed (h : G.H) {r : List G.H} (hr : IsReduced G r) :
    IsReduced G (consRed G h r) := by
  letI := G.decEqH
  cases r with
  | nil => trivial
  | cons h' t =>
    simp only [consRed]
    split_ifs with heq
    · exact isReduced_tail hr
    · exact ⟨heq, hr⟩

private lemma isReduced_reduceWalk (G : SerreGraph) (w : List G.H) :
    IsReduced G (reduceWalk G w) := by
  induction w with
  | nil => trivial
  | cons h t ih => exact isReduced_consRed h ih

private lemma reduceWalk_of_isReduced {w : List G.H} (hw : IsReduced G w) :
    reduceWalk G w = w := by
  letI := G.decEqH
  induction w with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b s =>
      have hih := ih hw.2
      change consRed G a (reduceWalk G (b :: s)) = a :: b :: s
      rw [hih]
      simp [consRed, hw.1]

private lemma consRed_rev_cancel (h : G.H) {r : List G.H} (hr : IsReduced G r) :
    consRed G h (consRed G (G.rev h) r) = r := by
  letI := G.decEqH
  cases r with
  | nil => simp [consRed]
  | cons a t =>
    simp only [consRed, G.rev_rev]
    split_ifs with ha
    · subst ha
      cases t with
      | nil => rfl
      | cons b s =>
        simp only [consRed, hr.1, ite_false]
    · simp [consRed]

private lemma reduceWalk_elemCancel {w₁ w₂ : List G.H} (h : ElemCancel G w₁ w₂) :
    reduceWalk G w₁ = reduceWalk G w₂ := by
  rcases h with ⟨p, q, e, rfl, rfl⟩
  simp only [reduceWalk, List.foldr_append, List.foldr_cons, List.foldr_nil]
  change List.foldr (consRed G) (consRed G e (consRed G (G.rev e) (reduceWalk G q))) p =
    List.foldr (consRed G) (reduceWalk G q) p
  rw [consRed_rev_cancel e (isReduced_reduceWalk G q)]

private lemma reduceWalk_walkEquiv {w₁ w₂ : List G.H} (h : WalkEquiv G w₁ w₂) :
    reduceWalk G w₁ = reduceWalk G w₂ := by
  induction h with
  | rel _ _ hr => exact reduceWalk_elemCancel hr
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma consRed_length_le (h : G.H) (r : List G.H) :
    (consRed G h r).length ≤ r.length + 1 := by
  letI := G.decEqH
  cases r with
  | nil => simp [consRed]
  | cons a t =>
    simp only [consRed]
    split_ifs <;> simp <;> omega

private lemma reduceWalk_length_le (G : SerreGraph) (w : List G.H) :
    (reduceWalk G w).length ≤ w.length := by
  induction w with
  | nil => simp [reduceWalk]
  | cons h t ih =>
    calc (reduceWalk G (h :: t)).length
        = (consRed G h (reduceWalk G t)).length := rfl
      _ ≤ (reduceWalk G t).length + 1 := consRed_length_le h _
      _ ≤ t.length + 1 := by omega

private lemma reduceWalk_append_reduce (G : SerreGraph) (p q : List G.H) :
    reduceWalk G (p ++ reduceWalk G q) = reduceWalk G (p ++ q) := by
  simp only [reduceWalk, List.foldr_append]
  change List.foldr (consRed G) (reduceWalk G (reduceWalk G q)) p =
    List.foldr (consRed G) (reduceWalk G q) p
  rw [reduceWalk_of_isReduced (isReduced_reduceWalk G q)]

private lemma reduceWalk_cons_reduce (G : SerreGraph) (h : G.H) (q : List G.H) :
    reduceWalk G (h :: reduceWalk G q) = reduceWalk G (h :: q) :=
  reduceWalk_append_reduce G [h] q

private lemma reduceWalk_append_singleton_of_isReduced {u : List G.H} (hu : IsReduced G u)
    (x : G.H) :
    letI := G.decEqH
    (∃ m, u = m ++ [G.rev x] ∧ reduceWalk G (u ++ [x]) = m) ∨
    ((∀ m, u ≠ m ++ [G.rev x]) ∧ reduceWalk G (u ++ [x]) = u ++ [x]) := by
  letI := G.decEqH
  induction u with
  | nil =>
    right
    exact ⟨fun m hm => by simp at hm, rfl⟩
  | cons a t ih =>
    cases t with
    | nil =>
      by_cases ha : a = G.rev x
      · left
        exact ⟨[], by simp [ha], by simp [ha, reduceWalk, consRed, G.rev_rev]⟩
      · right
        refine ⟨fun m hm => ?_, ?_⟩
        · cases m with
          | nil => simp at hm; exact ha hm
          | cons b s => simp at hm
        · have hxa : x ≠ G.rev a := fun h => ha (by rw [h, G.rev_rev])
          simp [reduceWalk, consRed, hxa]
    | cons b s =>
      rcases ih hu.2 with ⟨m, hm, hred⟩ | ⟨hne, hred⟩
      · left
        refine ⟨a :: m, by simp [hm], ?_⟩
        change consRed G a (reduceWalk G ((b :: s) ++ [x])) = a :: m
        rw [hred]
        cases m with
        | nil => rfl
        | cons c r =>
          have hbc : b = c := by
            have := congrArg List.head? hm
            simpa using this
          subst hbc
          simp [consRed, hu.1]
      · right
        refine ⟨fun m hm => ?_, ?_⟩
        · cases m with
          | nil => simp at hm
          | cons c r =>
            simp at hm
            exact hne r hm.2
        · change consRed G a (reduceWalk G ((b :: s) ++ [x])) = a :: b :: (s ++ [x])
          rw [hred]
          simp [consRed, hu.1]

private lemma isReduced_append_left {a b : List G.H} (h : IsReduced G (a ++ b)) :
    IsReduced G a := by
  induction a with
  | nil => trivial
  | cons x t ih =>
    cases t with
    | nil => trivial
    | cons y s => exact ⟨h.1, ih h.2⟩

private lemma isReduced_append_right {a b : List G.H} (h : IsReduced G (a ++ b)) :
    IsReduced G b := by
  induction a with
  | nil => exact h
  | cons x t ih => exact ih (isReduced_tail h)

private def cycCore (G : SerreGraph) : List G.H → List G.H
  | [] => []
  | [a] => [a]
  | a :: b :: t =>
    match hrev : (b :: t).reverse with
    | [] => [a]
    | c :: mrev =>
      if @Decidable.decide (c = G.rev a) (G.decEqH c (G.rev a)) then
        cycCore G mrev.reverse
      else a :: b :: t
termination_by w => w.length
decreasing_by
  have h1 : (b :: t).reverse.length = (c :: mrev).length := by rw [hrev]
  simp only [List.length_reverse, List.length_cons] at h1 ⊢
  omega

private def cycPrefix (G : SerreGraph) : List G.H → List G.H
  | [] => []
  | [_] => []
  | a :: b :: t =>
    match hrev : (b :: t).reverse with
    | [] => []
    | c :: mrev =>
      if @Decidable.decide (c = G.rev a) (G.decEqH c (G.rev a)) then
        a :: cycPrefix G mrev.reverse
      else []
termination_by w => w.length
decreasing_by
  have h1 : (b :: t).reverse.length = (c :: mrev).length := by rw [hrev]
  simp only [List.length_reverse, List.length_cons] at h1 ⊢
  omega

private lemma cycCore_decomp (G : SerreGraph) (w : List G.H) :
    w = cycPrefix G w ++ cycCore G w ++ revWalk G (cycPrefix G w) := by
  letI := G.decEqH
  fun_induction cycCore G w with
  | case1 => simp [cycPrefix, revWalk]
  | case2 a => simp [cycPrefix, revWalk]
  | case3 a b t hrev =>
    have := congrArg List.length hrev
    simp at this
  | case4 a b t c mrev hrev hca ih =>
    have hca' : c = G.rev a := of_decide_eq_true hca
    have hbt : b :: t = mrev.reverse ++ [G.rev a] := by
      have := congrArg List.reverse hrev
      simpa [hca'] using this
    have hp : cycPrefix G (a :: b :: t) = a :: cycPrefix G mrev.reverse := by
      rw [cycPrefix]
      split
      · rename_i heq; rw [hrev] at heq; cases heq
      · rename_i c' mrev' heq
        rw [hrev] at heq; cases heq
        simp [hca]
    rw [hp, hbt]
    conv_lhs => rw [ih]
    simp [revWalk, List.append_assoc]
  | case5 a b t c mrev hrev hca =>
    have hp : cycPrefix G (a :: b :: t) = [] := by
      rw [cycPrefix]
      split
      · rfl
      · rename_i c' mrev' heq
        rw [hrev] at heq; cases heq
        simp [hca]
    rw [hp]
    simp [revWalk]

private lemma cycCore_length_le (G : SerreGraph) (w : List G.H) :
    (cycCore G w).length ≤ w.length := by
  have hd := congrArg List.length (cycCore_decomp G w)
  simp only [List.length_append] at hd
  omega

private lemma cycCore_cons_append (G : SerreGraph) (a : G.H) (m : List G.H) (c : G.H) :
    letI := G.decEqH
    cycCore G (a :: (m ++ [c])) = if c = G.rev a then cycCore G m else a :: (m ++ [c]) := by
  letI := G.decEqH
  cases m with
  | nil =>
    change cycCore G [a, c] = if c = G.rev a then cycCore G [] else [a, c]
    by_cases h : c = G.rev a
    · simp only [h, ite_true]
      rw [cycCore.eq_3]
      split
      · rename_i heq; simp at heq
      · rename_i c' mrev heq; simp at heq; rcases heq with ⟨rfl, rfl⟩; simp [cycCore]
    · simp only [h, ite_false]
      rw [cycCore.eq_3]
      split
      · rename_i heq; simp at heq
      · rename_i c' mrev heq; simp at heq; rcases heq with ⟨rfl, rfl⟩; simp [h]
  | cons b s =>
    change cycCore G (a :: b :: (s ++ [c])) = _
    have hrev : (b :: (s ++ [c])).reverse = c :: (b :: s).reverse := by
      simp [List.reverse_append]
    rw [cycCore]
    split
    · rename_i heq; rw [hrev] at heq; cases heq
    · rename_i c' mrev heq
      rw [hrev] at heq; cases heq
      by_cases h : c = G.rev a <;> simp [h]

private lemma cycCore_conj_step (G : SerreGraph) (h : G.H) {u : List G.H} (hu : IsReduced G u) :
    (cycCore G (reduceWalk G (h :: (u ++ [G.rev h])))).length = (cycCore G u).length := by
  letI := G.decEqH
  cases u with
  | nil =>
    simp [reduceWalk, consRed, cycCore]
  | cons a t =>
    cases t with
    | nil =>
      by_cases ha1 : a = G.rev h
      · rw [ha1]
        simp [reduceWalk, consRed, G.rev_rev, G.rev_ne, cycCore]
      · by_cases ha2 : a = h
        · rw [ha2]
          have hne : h ≠ G.rev h := fun heq => G.rev_ne h heq.symm
          simp [reduceWalk, consRed, G.rev_rev, hne, cycCore]
        · have hne1 : G.rev h ≠ G.rev a := fun heq => ha2 (by
            have := congrArg G.rev heq; simpa [G.rev_rev] using this.symm)
          have hred : reduceWalk G (h :: ([a] ++ [G.rev h])) = h :: ([a] ++ [G.rev h]) := by
            simp [reduceWalk, consRed, ha1, hne1]
          rw [hred, cycCore_cons_append]
          simp [cycCore]
    | cons b s =>
      have hdecomp : ∃ m c, b :: s = m ++ [c] := by
        cases hrv : (b :: s).reverse with
        | nil =>
          have := congrArg List.length hrv; simp at this
        | cons c mrev =>
          refine ⟨mrev.reverse, c, ?_⟩
          have := congrArg List.reverse hrv
          simpa using this
      rcases hdecomp with ⟨m, c, hmc⟩
      rw [hmc] at hu ⊢
      have hstep := reduceWalk_append_singleton_of_isReduced hu (G.rev h)
      rw [G.rev_rev] at hstep
      rcases hstep with ⟨m', hm', hred1⟩ | ⟨hne1, hred1⟩
      · have hch : c = h := by
          have := congrArg List.reverse hm'
          simp [List.reverse_append] at this
          exact this.1
        have hm'eq : m' = a :: m := by
          have := congrArg List.reverse hm'
          simp [List.reverse_append] at this
          have := congrArg List.reverse this.2
          simpa using this.symm
        rw [hch] at hu hred1 ⊢
        rw [hm'eq] at hred1
        change (cycCore G (consRed G h (reduceWalk G ((a :: (m ++ [h])) ++ [G.rev h])))).length = _
        rw [hred1]
        by_cases ha : a = G.rev h
        · rw [ha]
          simp only [consRed, ite_true]
          rw [cycCore_cons_append]
          simp [G.rev_rev]
        · simp only [consRed, ha, ite_false]
          have hcore_u : cycCore G (a :: (m ++ [h])) = a :: (m ++ [h]) := by
            rw [cycCore_cons_append]
            have : h ≠ G.rev a := fun heq => ha (by rw [heq, G.rev_rev])
            simp [this]
          rw [hcore_u]
          cases m with
          | nil =>
            have hc1 := cycCore_cons_append G h [] a
            simp only [List.nil_append, ha, ite_false] at hc1
            change (cycCore G [h, a]).length = _
            rw [hc1]; simp
          | cons d r =>
            have hlast_ne : ∀ m0 c0, d :: r = m0 ++ [c0] → c0 ≠ G.rev h := by
              intro m0 c0 h0
              rw [h0] at hu
              have hr2 : IsReduced G ([c0, h]) :=
                isReduced_append_right (a := a :: m0) (b := [c0, h]) (by
                  simpa [List.append_assoc] using hu)
              intro hc0
              exact hr2.1 (by rw [hc0, G.rev_rev])
            cases hrv : (d :: r).reverse with
            | nil => have := congrArg List.length hrv; simp at this
            | cons c0 m0rev =>
              have h0 : d :: r = m0rev.reverse ++ [c0] := by
                have := congrArg List.reverse hrv
                simpa using this
              have hc0 : c0 ≠ G.rev h := hlast_ne _ _ h0
              rw [h0]
              have h1 : h :: a :: (m0rev.reverse ++ [c0]) =
                  h :: ((a :: m0rev.reverse) ++ [c0]) := rfl
              rw [h1, cycCore_cons_append]
              simp [hc0]
      · have hch : c ≠ h := fun hc => hne1 (a :: m) (by simp [hc])
        change (cycCore G (consRed G h (reduceWalk G ((a :: (m ++ [c])) ++ [G.rev h])))).length = _
        rw [hred1]
        by_cases ha : a = G.rev h
        · rw [ha] at hu ⊢
          have hcons : consRed G h ((G.rev h :: (m ++ [c])) ++ [G.rev h]) =
              (m ++ [c]) ++ [G.rev h] := by
            change (if G.rev h = G.rev h then (m ++ [c]) ++ [G.rev h]
              else h :: G.rev h :: ((m ++ [c]) ++ [G.rev h])) = _
            simp
          rw [hcons]
          have hcore_u : cycCore G (G.rev h :: (m ++ [c])) = G.rev h :: (m ++ [c]) := by
            rw [cycCore_cons_append]
            simp [G.rev_rev, hch]
          rw [hcore_u]
          cases m with
          | nil =>
            have hne_c : G.rev h ≠ G.rev c := fun heq => hch (by
              have := congrArg G.rev heq; simpa [G.rev_rev] using this.symm)
            have hc1 := cycCore_cons_append G c [] (G.rev h)
            simp only [List.nil_append, hne_c, ite_false] at hc1
            change (cycCore G [c, G.rev h]).length = _
            rw [hc1]; simp
          | cons d r =>
            have hdh : d ≠ h := by
              have := hu.1
              simpa [G.rev_rev] using this
            have hne_d : G.rev h ≠ G.rev d := fun heq => hdh (by
              have := congrArg G.rev heq; simpa [G.rev_rev] using this.symm)
            have h1 : ((d :: r) ++ [c]) ++ [G.rev h] = d :: ((r ++ [c]) ++ [G.rev h]) := by
              simp [List.append_assoc]
            rw [h1, cycCore_cons_append]
            simp [hne_d]
        · have hcons : consRed G h ((a :: (m ++ [c])) ++ [G.rev h]) =
              h :: ((a :: (m ++ [c])) ++ [G.rev h]) := by
            change (if a = G.rev h then (m ++ [c]) ++ [G.rev h]
              else h :: a :: ((m ++ [c]) ++ [G.rev h])) = _
            simp [ha]
          rw [hcons, cycCore_cons_append]
          simp

private def cycLen (G : SerreGraph) (w : List G.H) : ℕ :=
  (cycCore G (reduceWalk G w)).length

private lemma cycLen_walkEquiv {w₁ w₂ : List G.H} (h : WalkEquiv G w₁ w₂) :
    cycLen G w₁ = cycLen G w₂ := by
  simp [cycLen, reduceWalk_walkEquiv h]

private lemma cycLen_le_length (G : SerreGraph) (w : List G.H) :
    cycLen G w ≤ w.length :=
  le_trans (cycCore_length_le G _) (reduceWalk_length_le G w)

private lemma walkEquiv_consRed (G : SerreGraph) (h : G.H) (r : List G.H) :
    WalkEquiv G (h :: r) (consRed G h r) := by
  letI := G.decEqH
  cases r with
  | nil => exact walkEquiv_refl _ _
  | cons a t =>
    simp only [consRed]
    split_ifs with ha
    · subst ha
      exact Relation.EqvGen.rel _ _ ⟨[], t, h, rfl, rfl⟩
    · exact walkEquiv_refl _ _

private lemma walkEquiv_reduceWalk (G : SerreGraph) (w : List G.H) :
    WalkEquiv G w (reduceWalk G w) := by
  induction w with
  | nil => exact walkEquiv_refl _ _
  | cons h t ih =>
    exact walkEquiv_trans (walkEquiv_append_left [h] ih) (walkEquiv_consRed G h _)

private lemma cycLen_conj (G : SerreGraph) (p w : List G.H) :
    cycLen G (p ++ w ++ revWalk G p) = cycLen G w := by
  induction p with
  | nil => simp [revWalk]
  | cons h t ih =>
    have heq : (h :: t) ++ w ++ revWalk G (h :: t) =
        h :: ((t ++ w ++ revWalk G t) ++ [G.rev h]) := by
      simp [revWalk, List.append_assoc]
    rw [heq]
    have hwe : WalkEquiv G (h :: ((t ++ w ++ revWalk G t) ++ [G.rev h]))
        (h :: (reduceWalk G (t ++ w ++ revWalk G t) ++ [G.rev h])) :=
      walkEquiv_append_left [h]
        (walkEquiv_append_right [G.rev h] (walkEquiv_reduceWalk G _))
    rw [cycLen_walkEquiv hwe]
    unfold cycLen
    rw [cycCore_conj_step G h (isReduced_reduceWalk G _)]
    exact ih

private lemma isReduced_map_inj {f : G₁.H → G₂.H} (hinj : Function.Injective f)
    (hrev : ∀ h, G₂.rev (f h) = f (G₁.rev h)) {w : List G₁.H} (hw : IsReduced G₁ w) :
    IsReduced G₂ (w.map f) := by
  induction w with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => trivial
    | cons b s =>
      refine ⟨fun heq => hw.1 (hinj (by rw [← hrev]; exact heq)), ih hw.2⟩

private lemma cycCore_map_inj {f : G₁.H → G₂.H} (hinj : Function.Injective f)
    (hrev : ∀ h, G₂.rev (f h) = f (G₁.rev h)) (w : List G₁.H) :
    cycCore G₂ (w.map f) = (cycCore G₁ w).map f := by
  letI := G₁.decEqH
  letI := G₂.decEqH
  fun_induction cycCore G₁ w with
  | case1 => simp [cycCore]
  | case2 a => simp [cycCore]
  | case3 a b t hrv =>
    have := congrArg List.length hrv; simp at this
  | case4 a b t c mrev hrv hca ih =>
    have hca' : c = G₁.rev a := of_decide_eq_true hca
    have hbt : b :: t = mrev.reverse ++ [G₁.rev a] := by
      have := congrArg List.reverse hrv; simpa [hca'] using this
    rw [hbt]
    have hm : (a :: (mrev.reverse ++ [G₁.rev a])).map f =
        f a :: (mrev.reverse.map f ++ [f (G₁.rev a)]) := by
      simp
    rw [hm, cycCore_cons_append, ← hrev]
    simp only [ite_true]
    exact ih
  | case5 a b t c mrev hrv hca =>
    have hca' : c ≠ G₁.rev a := by simpa using hca
    have hbt : b :: t = mrev.reverse ++ [c] := by
      have := congrArg List.reverse hrv; simpa using this
    rw [hbt]
    have hm : (a :: (mrev.reverse ++ [c])).map f = f a :: (mrev.reverse.map f ++ [f c]) := by
      simp
    rw [hm, cycCore_cons_append]
    have hne : f c ≠ G₂.rev (f a) := fun heq => hca' (hinj (by rw [← hrev]; exact heq))
    simp [hne]

private lemma cycLen_map_inj {f : G₁.H → G₂.H} (hinj : Function.Injective f)
    (hrev : ∀ h, G₂.rev (f h) = f (G₁.rev h)) (w : List G₁.H) :
    cycLen G₂ (w.map f) = cycLen G₁ w := by
  have h1 : WalkEquiv G₂ (w.map f) ((reduceWalk G₁ w).map f) :=
    walkEquiv_map hrev (walkEquiv_reduceWalk G₁ w)
  have h2 : reduceWalk G₂ (w.map f) = (reduceWalk G₁ w).map f := by
    rw [reduceWalk_walkEquiv h1]
    exact reduceWalk_of_isReduced (isReduced_map_inj hinj hrev (isReduced_reduceWalk G₁ w))
  unfold cycLen
  rw [h2, cycCore_map_inj hinj hrev, List.length_map]

private lemma cycLen_markedEquiv {n : ℕ} {M₁ M₂ : MarkedGraph n}
    (heq : MarkedEquiv M₁ M₂) (x : FreeGroup (Fin n)) :
    cycLen M₁.G (M₁.φ x) = cycLen M₂.G (M₂.φ x) := by
  rcases heq with ⟨eV, eH, p, _, hrev, _, hφ⟩
  rw [← cycLen_walkEquiv (hφ x), cycLen_conj, cycLen_map_inj eH.injective hrev]

private lemma cycLen_forestCollapse_le {n : ℕ} {M₂ M₁ : MarkedGraph n}
    (hc : IsForestCollapse M₂ M₁) (x : FreeGroup (Fin n)) :
    cycLen M₁.G (M₁.φ x) ≤ cycLen M₂.G (M₂.φ x) := by
  letI := M₂.G.decEqH
  rcases hc with ⟨F, fV, fH, p, hF, _, _, _, _, _, hrev, _, hφ⟩
  rw [← cycLen_walkEquiv (hφ x), cycLen_conj]
  set r := reduceWalk M₂.G (M₂.φ x)
  have hr : WalkEquiv M₂.G (M₂.φ x) r := walkEquiv_reduceWalk M₂.G (M₂.φ x)
  have hcf := walkEquiv_collapseFilter F hF.1 fH hrev hr
  rw [cycLen_walkEquiv hcf]
  have hd := cycCore_decomp M₂.G r
  conv_lhs => rw [hd]
  simp only [List.filter_append, List.map_append]
  rw [revWalk_collapseFilter F hF.1 fH hrev, cycLen_conj]
  calc cycLen M₁.G (((cycCore M₂.G r).filter (fun h => decide (h ∉ F))).map fH)
      ≤ (((cycCore M₂.G r).filter (fun h => decide (h ∉ F))).map fH).length :=
        cycLen_le_length _ _
    _ = ((cycCore M₂.G r).filter (fun h => decide (h ∉ F))).length := List.length_map _
    _ ≤ (cycCore M₂.G r).length := List.length_filter_le _ _

end Walks

section SimplexProps

private lemma isWalk_map {G₁ G₂ : SerreGraph} {fV : G₁.V → G₂.V} {fH : G₁.H → G₂.H}
    (hsrc : ∀ h, G₂.src (fH h) = fV (G₁.src h))
    (hrev : ∀ h, G₂.rev (fH h) = fH (G₁.rev h))
    {u v : G₁.V} {w : List G₁.H} (hw : IsWalk G₁ u v w) :
    IsWalk G₂ (fV u) (fV v) (w.map fH) := by
  induction w generalizing u with
  | nil =>
    simp only [IsWalk] at hw
    simp [IsWalk, hw]
  | cons h t ih =>
    refine ⟨by rw [hsrc, hw.1], ?_⟩
    have htgt : G₂.tgt (fH h) = fV (G₁.tgt h) := by
      simp [SerreGraph.tgt, hrev, hsrc]
    rw [htgt]
    exact ih hw.2

private lemma markedEquiv_refl {n : ℕ} (M : MarkedGraph n) : MarkedEquiv M M :=
  ⟨Equiv.refl _, Equiv.refl _, [], fun _ => rfl, fun _ => rfl, rfl, fun x => by
    simp [revWalk]; exact walkEquiv_refl _ _⟩

private lemma markedEquiv_symm {n : ℕ} {M₁ M₂ : MarkedGraph n} (h : MarkedEquiv M₁ M₂) :
    MarkedEquiv M₂ M₁ := by
  rcases h with ⟨eV, eH, p, hsrc, hrev, hp, hφ⟩
  have hsrc' : ∀ h, M₁.G.src (eH.symm h) = eV.symm (M₂.G.src h) := fun h => by
    apply eV.injective
    rw [← hsrc, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hrev' : ∀ h, M₁.G.rev (eH.symm h) = eH.symm (M₂.G.rev h) := fun h => by
    apply eH.injective
    rw [← hrev, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine ⟨eV.symm, eH.symm, (revWalk M₂.G p).map eH.symm, hsrc', hrev', ?_, ?_⟩
  · have := isWalk_map hsrc' hrev' (isWalk_revWalk hp)
    simpa using this
  · intro x
    have h1 := walkEquiv_map hrev' (walkEquiv_symm (hφ x))
    have h2 : ((p ++ (M₁.φ x).map eH ++ revWalk M₂.G p).map eH.symm) =
        p.map eH.symm ++ M₁.φ x ++ revWalk M₁.G (p.map eH.symm) := by
      simp [List.map_append, List.map_map, Function.comp_def, revWalk_map hrev']
    rw [h2] at h1
    have hconj := walkEquiv_append_left ((revWalk M₂.G p).map eH.symm)
      (walkEquiv_append_right (revWalk M₁.G ((revWalk M₂.G p).map eH.symm)) h1)
    have hL : revWalk M₁.G ((revWalk M₂.G p).map eH.symm) = p.map eH.symm := by
      rw [revWalk_map hrev', revWalk_revWalk]
    have hR : (revWalk M₂.G p).map eH.symm = revWalk M₁.G (p.map eH.symm) :=
      revWalk_map hrev' p
    have hstep1 : WalkEquiv M₁.G
        ((revWalk M₂.G p).map eH.symm ++
          ((p.map eH.symm ++ M₁.φ x ++ revWalk M₁.G (p.map eH.symm)) ++
          revWalk M₁.G ((revWalk M₂.G p).map eH.symm)))
        (M₁.φ x) := by
      rw [hL, hR]
      set q := p.map eH.symm
      have hassoc : revWalk M₁.G q ++ ((q ++ M₁.φ x ++ revWalk M₁.G q) ++ q) =
          (revWalk M₁.G q ++ q) ++ M₁.φ x ++ (revWalk M₁.G q ++ q) := by
        simp [List.append_assoc]
      rw [hassoc]
      have ha := walkEquiv_append (walkEquiv_append (walkEquiv_revWalk_append M₁.G q)
        (walkEquiv_refl M₁.G (M₁.φ x))) (walkEquiv_revWalk_append M₁.G q)
      simpa using ha
    exact walkEquiv_trans (by simpa [List.append_assoc] using hconj)
      (by simpa [List.append_assoc] using hstep1)

private lemma markedEquiv_trans {n : ℕ} {M₁ M₂ M₃ : MarkedGraph n}
    (h₁ : MarkedEquiv M₁ M₂) (h₂ : MarkedEquiv M₂ M₃) : MarkedEquiv M₁ M₃ := by
  rcases h₁ with ⟨eV₁, eH₁, p₁, hsrc₁, hrev₁, hp₁, hφ₁⟩
  rcases h₂ with ⟨eV₂, eH₂, p₂, hsrc₂, hrev₂, hp₂, hφ₂⟩
  refine ⟨eV₁.trans eV₂, eH₁.trans eH₂, p₂ ++ p₁.map eH₂, ?_, ?_, ?_, ?_⟩
  · intro h; simp [hsrc₂, hsrc₁]
  · intro h; simp [hrev₂, hrev₁]
  · exact isWalk_append hp₂ (isWalk_map hsrc₂ hrev₂ hp₁)
  · intro x
    have h1 := walkEquiv_map hrev₂ (hφ₁ x)
    have h2 := walkEquiv_append_right (revWalk M₃.G p₂) (walkEquiv_append_left p₂ h1)
    have h3 : p₂ ++ (p₁ ++ (M₁.φ x).map eH₁ ++ revWalk M₂.G p₁).map eH₂ ++ revWalk M₃.G p₂ =
        (p₂ ++ p₁.map eH₂) ++ (M₁.φ x).map (eH₁.trans eH₂) ++
          revWalk M₃.G (p₂ ++ p₁.map eH₂) := by
      simp [List.map_append, List.map_map, Function.comp_def, revWalk_append,
        revWalk_map hrev₂, List.append_assoc]
    rw [← h3]
    exact walkEquiv_trans h2 (hφ₂ x)

private lemma markedEquiv_equivalence (n : ℕ) : Equivalence (@MarkedEquiv n) :=
  ⟨markedEquiv_refl, markedEquiv_symm, markedEquiv_trans⟩

private lemma simplex_mk_eq_iff {n : ℕ} {M₁ M₂ : MarkedGraph n} :
    (Quot.mk (@MarkedEquiv n) M₁ : Simplex n) = Quot.mk _ M₂ ↔ MarkedEquiv M₁ M₂ := by
  constructor
  · intro h
    exact (markedEquiv_equivalence n).eqvGen_iff.mp (Quot.eq.mp h)
  · intro h; exact Quot.sound h

private lemma card_H_markedEquiv {n : ℕ} {M₁ M₂ : MarkedGraph n} (h : MarkedEquiv M₁ M₂) :
    letI := M₁.G.fintypeH
    letI := M₂.G.fintypeH
    Fintype.card M₁.G.H = Fintype.card M₂.G.H := by
  letI := M₁.G.fintypeH
  letI := M₂.G.fintypeH
  rcases h with ⟨_, eH, _⟩
  exact Fintype.card_congr eH

private lemma card_H_forestCollapse {n : ℕ} {M₂ M₁ : MarkedGraph n}
    (hc : IsForestCollapse M₂ M₁) :
    letI := M₁.G.fintypeH
    letI := M₂.G.fintypeH
    Fintype.card M₁.G.H ≤ Fintype.card M₂.G.H ∧
    (Fintype.card M₁.G.H = Fintype.card M₂.G.H → MarkedEquiv M₁ M₂) := by
  letI := M₁.G.fintypeH
  letI := M₂.G.fintypeH
  letI := M₂.G.decEqH
  rcases hc with ⟨F, fV, fH, p, hF, hsurjV, hiffV, hinjH, hsurjH, hsrcH, hrevH, hp, hφ⟩
  have hbij : Function.Bijective (fun h : {h : M₂.G.H // h ∉ F} => fH h.1) := by
    refine ⟨fun a b hab => Subtype.ext (hinjH a.1 b.1 a.2 b.2 hab), fun h' => ?_⟩
    rcases hsurjH h' with ⟨h, hh, rfl⟩
    exact ⟨⟨h, hh⟩, rfl⟩
  have hcard : Fintype.card M₁.G.H = Fintype.card {h : M₂.G.H // h ∉ F} :=
    (Fintype.card_of_bijective hbij).symm
  have hsub : Fintype.card {h : M₂.G.H // h ∉ F} + F.card = Fintype.card M₂.G.H := by
    have h1 := Fintype.card_subtype_compl (fun h : M₂.G.H => h ∈ F)
    have h2 : Fintype.card {h : M₂.G.H // h ∈ F} = F.card := Fintype.card_coe F
    have hle : F.card ≤ Fintype.card M₂.G.H := Finset.card_le_univ F
    omega
  refine ⟨by omega, fun heq => ?_⟩
  have hFempty : F = ∅ := by
    apply Finset.card_eq_zero.mp
    omega
  have hVinj : Function.Injective fV := by
    intro u v huv
    rcases (hiffV u v).mp huv with ⟨w, hw, hwF⟩
    cases w with
    | nil => exact hw
    | cons h t =>
      exfalso
      have : h ∈ F := hwF h (List.mem_cons_self ..)
      simp [hFempty] at this
  have hHbij : Function.Bijective fH := by
    refine ⟨fun a b hab => hinjH a b (by simp [hFempty]) (by simp [hFempty]) hab, fun h' => ?_⟩
    rcases hsurjH h' with ⟨h, _, rfl⟩
    exact ⟨h, rfl⟩
  apply markedEquiv_symm
  refine ⟨Equiv.ofBijective fV ⟨hVinj, hsurjV⟩, Equiv.ofBijective fH hHbij, p,
    fun h => hsrcH h (by simp [hFempty]),
    fun h => hrevH h (by simp [hFempty]), hp, fun x => ?_⟩
  have hfilt : (M₂.φ x).filter (fun h => decide (h ∉ F)) = M₂.φ x := by
    simp [hFempty]
  have hx := hφ x
  rw [hfilt] at hx
  exact hx

private lemma isFace_refl {n : ℕ} (σ : Simplex n) : IsFace σ σ := by
  induction σ using Quot.ind with
  | _ M =>
    letI := M.G.decEqH
    refine ⟨M, M, rfl, rfl, ∅, id, id, [], ?_, Function.surjective_id, ?_,
      fun _ _ _ _ h => h, fun h' => ⟨h', by simp, rfl⟩,
      fun _ _ => rfl, fun _ _ => rfl, rfl, fun x => ?_⟩
    · refine ⟨fun h hh => by simp at hh, fun v w hw hwF => ?_⟩
      cases w with
      | nil => exact walkEquiv_refl _ _
      | cons h t =>
        exfalso; have := hwF h (List.mem_cons_self ..); simp at this
    · intro u v
      constructor
      · intro huv; subst huv; exact ⟨[], rfl, fun _ hh => by simp at hh⟩
      · rintro ⟨w, hw, hwF⟩
        cases w with
        | nil => exact hw
        | cons h t => exfalso; have := hwF h (List.mem_cons_self ..); simp at this
    · simp [revWalk]
      exact walkEquiv_refl _ _

private lemma hasDim_mk_iff {n : ℕ} (M : MarkedGraph n) (d : ℕ) :
    letI := M.G.fintypeH
    HasDim (Quot.mk _ M : Simplex n) d ↔ Fintype.card M.G.H = 2 * (d + 1) := by
  letI := M.G.fintypeH
  constructor
  · rintro ⟨M', hmk, hcard⟩
    have heq := simplex_mk_eq_iff.mp hmk
    have hc := card_H_markedEquiv heq
    omega
  · intro hcard
    exact ⟨M, rfl, hcard⟩

private lemma cycLen_isFace_le {n : ℕ} {M₁ M₂ : MarkedGraph n}
    (hf : IsFace (Quot.mk _ M₁ : Simplex n) (Quot.mk _ M₂)) (x : FreeGroup (Fin n)) :
    cycLen M₁.G (M₁.φ x) ≤ cycLen M₂.G (M₂.φ x) := by
  rcases hf with ⟨N₁, N₂, h1, h2, hcol⟩
  rw [← cycLen_markedEquiv (simplex_mk_eq_iff.mp h1),
      ← cycLen_markedEquiv (simplex_mk_eq_iff.mp h2)]
  exact cycLen_forestCollapse_le hcol x

-- ZMod 2 coboundary rank proof: Fintype.card M.G.H + 6 ≤ 6 * n

private def EdgeRel (G : SerreGraph) (h₁ h₂ : G.H) : Prop :=
  h₁ = h₂ ∨ h₂ = G.rev h₁

private lemma edgeRel_equiv (G : SerreGraph) : Equivalence (EdgeRel G) := by
  refine ⟨fun _ => Or.inl rfl, fun h => ?_, fun h₁ h₂ => ?_⟩
  · rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (G.rev_rev _).symm
  · rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl (G.rev_rev _).symm

private def Edge (G : SerreGraph) : Type :=
  Quot (EdgeRel G)

private lemma edge_mk_eq_iff (G : SerreGraph) (h₁ h₂ : G.H) :
    (Quot.mk (EdgeRel G) h₁ : Edge G) = Quot.mk _ h₂ ↔ h₁ = h₂ ∨ h₂ = G.rev h₁ := by
  constructor
  · intro h
    exact (edgeRel_equiv G).eqvGen_iff.mp (Quot.eq.mp h)
  · intro h; exact Quot.sound h

private lemma edge_mk_rev (G : SerreGraph) (h : G.H) :
    (Quot.mk (EdgeRel G) (G.rev h) : Edge G) = Quot.mk _ h :=
  Quot.sound (Or.inr (G.rev_rev h).symm)

private lemma two_mul_card_edge (G : SerreGraph) :
    letI := G.fintypeH
    letI := G.decEqH
    letI : DecidableRel (EdgeRel G) := fun a b => by unfold EdgeRel; infer_instance
    letI : Fintype (Edge G) := Quotient.fintype ⟨EdgeRel G, edgeRel_equiv G⟩
    2 * Fintype.card (Edge G) = Fintype.card G.H := by
  letI := G.fintypeH
  letI := G.decEqH
  letI : DecidableRel (EdgeRel G) := fun a b => by unfold EdgeRel; infer_instance
  letI : Fintype (Edge G) := Quotient.fintype ⟨EdgeRel G, edgeRel_equiv G⟩
  letI : DecidableEq (Edge G) := Classical.decEq (Edge G)
  let mkE : G.H → Edge G := Quot.mk (EdgeRel G)
  have hfib : ∀ e : Edge G,
      (Finset.univ.filter (fun h : G.H => mkE h = e)).card = 2 := by
    intro e
    induction e using Quot.ind with
    | _ h₀ =>
      have hset : Finset.univ.filter (fun h : G.H => mkE h = mkE h₀) = {h₀, G.rev h₀} := by
        ext h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        change (Quot.mk (EdgeRel G) h : Edge G) = Quot.mk _ h₀ ↔ _
        rw [edge_mk_eq_iff]
        constructor
        · rintro (rfl | h1)
          · exact Or.inl rfl
          · exact Or.inr (by rw [h1, G.rev_rev])
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (G.rev_rev h₀).symm
      rw [hset, Finset.card_pair (G.rev_ne h₀).symm]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := mkE)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  simp only [Finset.card_univ] at hsum
  rw [hsum]
  simp [hfib, mul_comm]

private def walkSum (G : SerreGraph) (ψ : Edge G → ZMod 2) (w : List G.H) : ZMod 2 :=
  (w.map (fun h => ψ (Quot.mk (EdgeRel G) h))).sum

private lemma walkSum_append (G : SerreGraph) (ψ : Edge G → ZMod 2) (p q : List G.H) :
    walkSum G ψ (p ++ q) = walkSum G ψ p + walkSum G ψ q := by
  simp [walkSum]

private lemma walkSum_revWalk (G : SerreGraph) (ψ : Edge G → ZMod 2) (w : List G.H) :
    walkSum G ψ (revWalk G w) = walkSum G ψ w := by
  induction w with
  | nil => simp [walkSum, revWalk]
  | cons h t ih =>
    have hr : revWalk G (h :: t) = revWalk G t ++ [G.rev h] := by simp [revWalk]
    rw [hr, walkSum_append, ih]
    simp [walkSum, edge_mk_rev, add_comm]

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma zmod2_eq_of_add_eq_zero {x y : ZMod 2} (h : x + y = 0) : x = y := by
  have := congrArg (· + y) h
  simpa [add_assoc, zmod2_add_self] using this

private lemma walkSum_walkEquiv (G : SerreGraph) (ψ : Edge G → ZMod 2)
    {w₁ w₂ : List G.H} (hw : WalkEquiv G w₁ w₂) :
    walkSum G ψ w₁ = walkSum G ψ w₂ := by
  induction hw with
  | rel _ _ hr =>
    rcases hr with ⟨p, q, h, rfl, rfl⟩
    simp only [walkSum_append]
    have hc : walkSum G ψ [h, G.rev h] = 0 := by
      simp [walkSum, edge_mk_rev, zmod2_add_self]
    rw [hc, add_zero]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma card_H_le_six_mul_sub_six {n : ℕ} (M : MarkedGraph n) :
    letI := M.G.fintypeH
    Fintype.card M.G.H + 6 ≤ 6 * n := by
  letI := M.G.fintypeV
  letI := M.G.decEqV
  letI := M.G.fintypeH
  letI := M.G.decEqH
  letI : DecidableRel (EdgeRel M.G) := fun a b => by unfold EdgeRel; infer_instance
  letI : Fintype (Edge M.G) := Quotient.fintype ⟨EdgeRel M.G, edgeRel_equiv M.G⟩
  -- Degree sum bound: 3 * |V| ≤ |H|
  have hdeg_sum : ∑ v : M.G.V, M.G.degree v = Fintype.card M.G.H := by
    have := Finset.card_eq_sum_card_fiberwise (f := M.G.src) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    simpa [SerreGraph.degree] using this.symm
  have h3V : 3 * Fintype.card M.G.V ≤ Fintype.card M.G.H := by
    calc 3 * Fintype.card M.G.V
        = ∑ _v : M.G.V, 3 := by simp [mul_comm]
      _ ≤ ∑ v : M.G.V, M.G.degree v := Finset.sum_le_sum (fun v _ => M.minDeg v)
      _ = Fintype.card M.G.H := hdeg_sum
  -- Coboundary linear map d : (V → ZMod 2) →ₗ[ZMod 2] (Edge → ZMod 2)
  let d : (M.G.V → ZMod 2) →ₗ[ZMod 2] (Edge M.G → ZMod 2) :=
    { toFun := fun f e => Quot.lift (fun h => f (M.G.src h) + f (M.G.tgt h))
        (by
          intro a b hab
          rcases hab with rfl | rfl
          · rfl
          · simp [SerreGraph.tgt, M.G.rev_rev, add_comm]) e
      map_add' := fun f g => by
        ext e; induction e using Quot.ind with
        | _ h =>
          change (f (M.G.src h) + g (M.G.src h)) + (f (M.G.tgt h) + g (M.G.tgt h)) =
            (f (M.G.src h) + f (M.G.tgt h)) + (g (M.G.src h) + g (M.G.tgt h))
          ring
      map_smul' := fun c f => by
        ext e; induction e using Quot.ind with
        | _ h =>
          change c * f (M.G.src h) + c * f (M.G.tgt h) = c * (f (M.G.src h) + f (M.G.tgt h))
          ring }
  -- ker d consists of constant functions, so finrank (ker d) = 1
  have hker_d : LinearMap.ker d = Submodule.span (ZMod 2) {fun _ : M.G.V => (1 : ZMod 2)} := by
    ext f
    simp only [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hf
      refine ⟨f M.v₀, ?_⟩
      ext v
      rcases M.connected.2 M.v₀ v with ⟨w, hw⟩
      have hwalk : ∀ (u v' : M.G.V) (p : List M.G.H), IsWalk M.G u v' p → f u = f v' := by
        intro u v' p hp
        induction p generalizing u with
        | nil => exact congrArg f hp
        | cons h t ih =>
          have h0 : (d f) (Quot.mk _ h) = 0 := by rw [hf]; rfl
          change f (M.G.src h) + f (M.G.tgt h) = 0 at h0
          have hstep : f (M.G.src h) = f (M.G.tgt h) := by
            have := congrArg (· + f (M.G.tgt h)) h0
            simpa [add_assoc, zmod2_add_self] using this
          rw [← hp.1, hstep]
          exact ih _ hp.2
      have := hwalk M.v₀ v w hw
      simp [this]
    · rintro ⟨c, rfl⟩
      ext e; induction e using Quot.ind with
      | _ h =>
        change c * 1 + c * 1 = 0
        exact zmod2_add_self _
  have hfr_ker_d : Module.finrank (ZMod 2) (LinearMap.ker d) = 1 := by
    rw [hker_d]
    have hne : (fun _ : M.G.V => (1 : ZMod 2)) ≠ 0 := by
      intro h
      have := congrFun h M.v₀
      norm_num at this
    exact finrank_span_singleton hne
  -- Evaluation linear map Φ : (Edge → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)
  let Φ : (Edge M.G → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun ψ i => walkSum M.G ψ (M.φ (FreeGroup.of i))
      map_add' := fun ψ₁ ψ₂ => by
        ext i
        simp only [Pi.add_apply, walkSum]
        induction (M.φ (FreeGroup.of i)) with
        | nil => simp
        | cons h t ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          change (ψ₁ (Quot.mk _ h) + ψ₂ (Quot.mk _ h)) + (_ + _) =
            (ψ₁ (Quot.mk _ h) + _) + (ψ₂ (Quot.mk _ h) + _)
          ring
      map_smul' := fun c ψ => by
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, walkSum]
        induction (M.φ (FreeGroup.of i)) with
        | nil => simp
        | cons h t ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          change c * ψ (Quot.mk _ h) + c * _ = c * (ψ (Quot.mk _ h) + _)
          ring }
  -- Helper: walkSum (d f) w = f u + f v for any walk u → v
  have hwalkSum_d : ∀ (f : M.G.V → ZMod 2) (u v : M.G.V) (w : List M.G.H),
      IsWalk M.G u v w → walkSum M.G (d f) w = f u + f v := by
    intro f u v w hw
    induction w generalizing u with
    | nil =>
      simp only [IsWalk] at hw; subst hw
      simp [walkSum, zmod2_add_self]
    | cons h t ih =>
      simp only [walkSum, List.map_cons, List.sum_cons]
      have hih := ih (M.G.tgt h) hw.2
      simp only [walkSum] at hih
      rw [hih, ← hw.1]
      change (f (M.G.src h) + f (M.G.tgt h)) + (f (M.G.tgt h) + f v) = f (M.G.src h) + f v
      rw [add_assoc, ← add_assoc (f (M.G.tgt h)), zmod2_add_self, zero_add]
  -- Choose a walk from M.v₀ to every vertex v
  choose pathV hpathV using fun v : M.G.V => M.connected.2 M.v₀ v
  -- ker Φ = range d
  have hker_Φ : LinearMap.ker Φ = LinearMap.range d := by
    ext ψ
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hψ
      -- First prove walkSum ψ (M.φ x) = 0 for all x : FreeGroup (Fin n)
      have hall_x : ∀ x : FreeGroup (Fin n), walkSum M.G ψ (M.φ x) = 0 := by
        let g : FreeGroup (Fin n) →* Multiplicative (ZMod 2) :=
          { toFun := fun x => Multiplicative.ofAdd (walkSum M.G ψ (M.φ x))
            map_one' := by
              have h1 : WalkEquiv M.G (M.φ 1) (M.φ 1 ++ M.φ 1) := by
                simpa using M.φ_mul 1 1
              have hs := walkSum_walkEquiv M.G ψ h1
              rw [walkSum_append, zmod2_add_self] at hs
              change Multiplicative.ofAdd (walkSum M.G ψ (M.φ 1)) = Multiplicative.ofAdd 0
              rw [hs]
            map_mul' := fun x y => by
              have := walkSum_walkEquiv M.G ψ (M.φ_mul x y)
              rw [walkSum_append] at this
              change Multiplicative.ofAdd (walkSum M.G ψ (M.φ (x * y))) =
                Multiplicative.ofAdd (walkSum M.G ψ (M.φ x) + walkSum M.G ψ (M.φ y))
              rw [this] }
        have htriv : g = 1 := by
          apply FreeGroup.ext_hom
          intro i
          have hi : walkSum M.G ψ (M.φ (FreeGroup.of i)) = 0 := congrFun hψ i
          change Multiplicative.ofAdd (walkSum M.G ψ (M.φ (FreeGroup.of i))) =
            Multiplicative.ofAdd 0
          rw [hi]
        intro x
        have hx := DFunLike.congr_fun htriv x
        exact Multiplicative.ofAdd.injective hx
      -- Hence walkSum ψ w = 0 for every closed walk at M.v₀
      have hall_w : ∀ w, IsWalk M.G M.v₀ M.v₀ w → walkSum M.G ψ w = 0 := by
        intro w hw
        rcases M.φ_surj w hw with ⟨x, hx⟩
        rw [← walkSum_walkEquiv M.G ψ hx, hall_x x]
      refine ⟨fun v => walkSum M.G ψ (pathV v), ?_⟩
      ext e
      induction e using Quot.ind with
      | _ h =>
        have hcl : IsWalk M.G M.v₀ M.v₀
            (pathV (M.G.src h) ++ [h] ++ revWalk M.G (pathV (M.G.tgt h))) :=
          isWalk_append (isWalk_append (hpathV (M.G.src h)) ⟨rfl, rfl⟩)
            (isWalk_revWalk (hpathV (M.G.tgt h)))
        have h0 := hall_w _ hcl
        rw [walkSum_append, walkSum_append, walkSum_revWalk] at h0
        have hstep : walkSum M.G ψ [h] = ψ (Quot.mk _ h) := by simp [walkSum]
        rw [hstep] at h0
        change walkSum M.G ψ (pathV (M.G.src h)) + walkSum M.G ψ (pathV (M.G.tgt h)) =
          ψ (Quot.mk _ h)
        exact zmod2_eq_of_add_eq_zero (by rw [← h0]; ring)
    · rintro ⟨f, rfl⟩
      ext i
      change walkSum M.G (d f) (M.φ (FreeGroup.of i)) = 0
      rw [hwalkSum_d f M.v₀ M.v₀ _ (M.φ_walk _), zmod2_add_self]
  -- Φ is surjective
  have hsurj_Φ : Function.Surjective Φ := by
    intro c
    let evalC : FreeGroup (Fin n) →* Multiplicative (ZMod 2) :=
      FreeGroup.lift (fun i => Multiplicative.ofAdd (c i))
    have hclosed : ∀ h : M.G.H,
        IsWalk M.G M.v₀ M.v₀ (pathV (M.G.src h) ++ [h] ++ revWalk M.G (pathV (M.G.tgt h))) :=
      fun h => isWalk_append (isWalk_append (hpathV (M.G.src h)) ⟨rfl, rfl⟩)
        (isWalk_revWalk (hpathV (M.G.tgt h)))
    choose xOf hxOf using fun h : M.G.H => M.φ_surj _ (hclosed h)
    have hxRev : ∀ h : M.G.H, evalC (xOf (M.G.rev h)) = evalC (xOf h) := by
      intro h
      have hmul : WalkEquiv M.G (M.φ (xOf h * xOf (M.G.rev h))) [] := by
        have h1 := walkEquiv_trans (M.φ_mul (xOf h) (xOf (M.G.rev h)))
          (walkEquiv_append (hxOf h) (hxOf (M.G.rev h)))
        have h2 : (pathV (M.G.src h) ++ [h] ++ revWalk M.G (pathV (M.G.tgt h))) ++
            (pathV (M.G.src (M.G.rev h)) ++ [M.G.rev h] ++
              revWalk M.G (pathV (M.G.tgt (M.G.rev h)))) =
            pathV (M.G.src h) ++ ([h] ++
              (revWalk M.G (pathV (M.G.tgt h)) ++ pathV (M.G.tgt h)) ++
              [M.G.rev h]) ++ revWalk M.G (pathV (M.G.src h)) := by
          simp [SerreGraph.tgt, M.G.rev_rev, List.append_assoc]
        rw [h2] at h1
        have hmid : WalkEquiv M.G
            ([h] ++ (revWalk M.G (pathV (M.G.tgt h)) ++ pathV (M.G.tgt h)) ++ [M.G.rev h]) [] := by
          have ha := walkEquiv_append_right [M.G.rev h]
            (walkEquiv_append_left [h] (walkEquiv_revWalk_append M.G (pathV (M.G.tgt h))))
          simpa using walkEquiv_trans ha (walkEquiv_cancel_pair M.G h)
        have hout := walkEquiv_trans
          (walkEquiv_append_right (revWalk M.G (pathV (M.G.src h)))
            (walkEquiv_append_left (pathV (M.G.src h)) hmid))
          (by simpa using walkEquiv_append_revWalk M.G (pathV (M.G.src h)))
        exact walkEquiv_trans h1 hout
      have hprod : xOf h * xOf (M.G.rev h) = 1 := M.φ_inj _ hmul
      have hev : Multiplicative.toAdd (evalC (xOf h)) +
          Multiplicative.toAdd (evalC (xOf (M.G.rev h))) = 0 := by
        have := congrArg (fun z => Multiplicative.toAdd (evalC z)) hprod
        simpa [map_mul] using this
      apply Multiplicative.toAdd.injective
      exact (zmod2_eq_of_add_eq_zero hev).symm
    let ψ : Edge M.G → ZMod 2 :=
      Quot.lift (fun h => Multiplicative.toAdd (evalC (xOf h))) (by
        intro a b hab
        rcases hab with rfl | rfl
        · rfl
        · exact (hxRev a).symm ▸ rfl)
    refine ⟨ψ, ?_⟩
    ext i
    -- Prove that for any walk w from u to v,
    -- M.φ ((w.map xOf).prod) ~ pathV u ++ w ++ revWalk (pathV v)
    have htele : ∀ (u v : M.G.V) (w : List M.G.H), IsWalk M.G u v w →
        WalkEquiv M.G (M.φ (w.map xOf).prod) (pathV u ++ w ++ revWalk M.G (pathV v)) := by
      intro u v w hw
      induction w generalizing u with
      | nil =>
        simp only [IsWalk] at hw; subst hw
        have h1 : WalkEquiv M.G (M.φ 1) [] := by
          -- M.φ 1 ~ M.φ 1 ++ M.φ 1 => reduceWalk (M.φ 1) = []
          have hmul1 : WalkEquiv M.G (M.φ 1) (M.φ 1 ++ M.φ 1) := by simpa using M.φ_mul 1 1
          have hrev1 := walkEquiv_append_right (revWalk M.G (M.φ 1)) hmul1
          have hL : WalkEquiv M.G (M.φ 1 ++ revWalk M.G (M.φ 1)) [] :=
            walkEquiv_append_revWalk M.G _
          have hR : WalkEquiv M.G ((M.φ 1 ++ M.φ 1) ++ revWalk M.G (M.φ 1)) (M.φ 1) := by
            rw [List.append_assoc]
            simpa using walkEquiv_append_left (M.φ 1) (walkEquiv_append_revWalk M.G _)
          exact walkEquiv_trans (walkEquiv_symm hR) (walkEquiv_trans (walkEquiv_symm hrev1) hL)
        exact walkEquiv_trans h1
          (walkEquiv_symm (by simpa using walkEquiv_append_revWalk M.G (pathV u)))
      | cons h t ih =>
        simp only [List.map_cons, List.prod_cons]
        have h1 := walkEquiv_trans (M.φ_mul (xOf h) (t.map xOf).prod)
          (walkEquiv_append (hxOf h) (ih (M.G.tgt h) hw.2))
        have h2 : (pathV (M.G.src h) ++ [h] ++ revWalk M.G (pathV (M.G.tgt h))) ++
            (pathV (M.G.tgt h) ++ t ++ revWalk M.G (pathV v)) =
            pathV (M.G.src h) ++ [h] ++
              (revWalk M.G (pathV (M.G.tgt h)) ++ pathV (M.G.tgt h)) ++
              (t ++ revWalk M.G (pathV v)) := by
          simp [List.append_assoc]
        rw [h2] at h1
        have h3 := walkEquiv_append_right (t ++ revWalk M.G (pathV v))
          (walkEquiv_append_left (pathV (M.G.src h) ++ [h])
            (walkEquiv_revWalk_append M.G (pathV (M.G.tgt h))))
        have hres := walkEquiv_trans h1 h3
        simpa [hw.1, List.append_assoc] using hres
    -- Apply htele to w = M.φ (FreeGroup.of i), and cancel pathV M.v₀
    set w := M.φ (FreeGroup.of i)
    have ht := htele M.v₀ M.v₀ w (M.φ_walk _)
    -- Note pathV M.v₀ is a closed walk at M.v₀, so its conjugation cancels in abelianization!
    rcases M.φ_surj (pathV M.v₀) (hpathV M.v₀) with ⟨x₀, hx₀⟩
    have hconj : WalkEquiv M.G (M.φ (x₀ * FreeGroup.of i * x₀⁻¹))
        (pathV M.v₀ ++ w ++ revWalk M.G (pathV M.v₀)) := by
      have hinv : WalkEquiv M.G (M.φ x₀⁻¹) (revWalk M.G (M.φ x₀)) := by
        have hm := M.φ_mul x₀ x₀⁻¹
        rw [mul_inv_cancel] at hm
        have hφ1 : WalkEquiv M.G (M.φ 1) [] := by
          have hmul1 : WalkEquiv M.G (M.φ 1) (M.φ 1 ++ M.φ 1) := by simpa using M.φ_mul 1 1
          have hrev1 := walkEquiv_append_right (revWalk M.G (M.φ 1)) hmul1
          have hR : WalkEquiv M.G ((M.φ 1 ++ M.φ 1) ++ revWalk M.G (M.φ 1)) (M.φ 1) := by
            rw [List.append_assoc]
            simpa using walkEquiv_append_left (M.φ 1) (walkEquiv_append_revWalk M.G _)
          exact walkEquiv_trans (walkEquiv_symm hR)
            (walkEquiv_trans (walkEquiv_symm hrev1) (walkEquiv_append_revWalk M.G _))
        have hprod := walkEquiv_trans (walkEquiv_symm hm) hφ1
        have hL := walkEquiv_append_left (revWalk M.G (M.φ x₀)) hprod
        have hLL : WalkEquiv M.G (revWalk M.G (M.φ x₀) ++ (M.φ x₀ ++ M.φ x₀⁻¹)) (M.φ x₀⁻¹) := by
          rw [← List.append_assoc]
          simpa using walkEquiv_append_right (M.φ x₀⁻¹) (walkEquiv_revWalk_append M.G (M.φ x₀))
        exact walkEquiv_trans (walkEquiv_symm hLL) (by simpa using hL)
      have h1 := walkEquiv_trans (M.φ_mul (x₀ * FreeGroup.of i) x₀⁻¹)
        (walkEquiv_append (M.φ_mul x₀ (FreeGroup.of i))
          (walkEquiv_trans hinv (walkEquiv_revWalk hx₀)))
      exact walkEquiv_trans h1
        (walkEquiv_append_right _ (walkEquiv_append_right _ hx₀))
    have heq_fg : (w.map xOf).prod = x₀ * FreeGroup.of i * x₀⁻¹ := by
      have h1 : WalkEquiv M.G (M.φ ((w.map xOf).prod * (x₀ * FreeGroup.of i * x₀⁻¹)⁻¹)) [] := by
        have hsame := walkEquiv_trans ht (walkEquiv_symm hconj)
        have hinv2 : WalkEquiv M.G (M.φ (x₀ * FreeGroup.of i * x₀⁻¹)⁻¹)
            (revWalk M.G (M.φ (x₀ * FreeGroup.of i * x₀⁻¹))) := by
          have hm := M.φ_mul (x₀ * FreeGroup.of i * x₀⁻¹) (x₀ * FreeGroup.of i * x₀⁻¹)⁻¹
          rw [mul_inv_cancel] at hm
          have hφ1 : WalkEquiv M.G (M.φ 1) [] := by
            have hmul1 : WalkEquiv M.G (M.φ 1) (M.φ 1 ++ M.φ 1) := by simpa using M.φ_mul 1 1
            have hrev1 := walkEquiv_append_right (revWalk M.G (M.φ 1)) hmul1
            have hR : WalkEquiv M.G ((M.φ 1 ++ M.φ 1) ++ revWalk M.G (M.φ 1)) (M.φ 1) := by
              rw [List.append_assoc]
              simpa using walkEquiv_append_left (M.φ 1) (walkEquiv_append_revWalk M.G _)
            exact walkEquiv_trans (walkEquiv_symm hR)
              (walkEquiv_trans (walkEquiv_symm hrev1) (walkEquiv_append_revWalk M.G _))
          have hprod := walkEquiv_trans (walkEquiv_symm hm) hφ1
          set y := x₀ * FreeGroup.of i * x₀⁻¹
          have hL := walkEquiv_append_left (revWalk M.G (M.φ y)) hprod
          have hLL : WalkEquiv M.G (revWalk M.G (M.φ y) ++ (M.φ y ++ M.φ y⁻¹)) (M.φ y⁻¹) := by
            rw [← List.append_assoc]
            simpa using walkEquiv_append_right (M.φ y⁻¹) (walkEquiv_revWalk_append M.G (M.φ y))
          exact walkEquiv_trans (walkEquiv_symm hLL) (by simpa using hL)
        exact walkEquiv_trans (M.φ_mul _ _)
          (walkEquiv_trans (walkEquiv_append hsame hinv2)
            (walkEquiv_append_revWalk M.G _))
      exact mul_inv_eq_one.mp (M.φ_inj _ h1)
    change walkSum M.G ψ w = c i
    have hsum_eval : walkSum M.G ψ w = Multiplicative.toAdd (evalC (w.map xOf).prod) := by
      unfold walkSum
      induction w with
      | nil => simp
      | cons h t ih =>
        simp only [List.map_cons, List.sum_cons, List.prod_cons, map_mul, toAdd_mul, ih]
        rfl
    rw [hsum_eval, heq_fg]
    simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, evalC]
    have hof : (FreeGroup.lift (fun i => Multiplicative.ofAdd (c i))) (FreeGroup.of i) =
        Multiplicative.ofAdd (c i) := by
      simp
    rw [hof, toAdd_ofAdd]
    have hneg : -Multiplicative.toAdd (FreeGroup.lift (fun i => Multiplicative.ofAdd (c i)) x₀) =
        Multiplicative.toAdd (FreeGroup.lift (fun i => Multiplicative.ofAdd (c i)) x₀) := by
      have := zmod2_add_self (Multiplicative.toAdd
        (FreeGroup.lift (fun i => Multiplicative.ofAdd (c i)) x₀))
      exact neg_eq_of_add_eq_zero_left this
    rw [hneg, add_comm (Multiplicative.toAdd _), add_assoc, zmod2_add_self, add_zero]
  -- Combine rank-nullity identities!
  have h1 := LinearMap.finrank_range_add_finrank_ker d
  have h2 := LinearMap.finrank_range_add_finrank_ker Φ
  have hrΦ : LinearMap.range Φ = ⊤ := LinearMap.range_eq_top.mpr hsurj_Φ
  rw [hrΦ, finrank_top, hker_Φ] at h2
  rw [hfr_ker_d] at h1
  simp only [Module.finrank_pi, Fintype.card_fin] at h1 h2
  have hedge := two_mul_card_edge M.G
  omega

end SimplexProps

section SpanningTree

/-- Construct a `MarkedGraph` marking from an explicit spanning tree and `n` non-tree edges. -/
private def evalFreeWord (G : SerreGraph) {n : ℕ} (genLoop : Fin n → List G.H)
    (L : List (Fin n × Bool)) : List G.H :=
  L.flatMap (fun p => if p.2 then genLoop p.1 else revWalk G (genLoop p.1))

private lemma isWalk_evalFreeWord {G : SerreGraph} {v₀ : G.V} {n : ℕ}
    {genLoop : Fin n → List G.H} (hloop : ∀ i, IsWalk G v₀ v₀ (genLoop i))
    (L : List (Fin n × Bool)) :
    IsWalk G v₀ v₀ (evalFreeWord G genLoop L) := by
  induction L with
  | nil => rfl
  | cons p t ih =>
    simp only [evalFreeWord, List.flatMap_cons]
    refine isWalk_append ?_ ih
    cases p.2
    · exact isWalk_revWalk (hloop p.1)
    · exact hloop p.1

private lemma walkEquiv_evalFreeWord_redStep {G : SerreGraph} {n : ℕ}
    (genLoop : Fin n → List G.H) {L₁ L₂ : List (Fin n × Bool)}
    (h : FreeGroup.Red.Step L₁ L₂) :
    WalkEquiv G (evalFreeWord G genLoop L₁) (evalFreeWord G genLoop L₂) := by
  cases h with
  | @not L₁ L₂ x b =>
    simp only [evalFreeWord, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    have hc : WalkEquiv G
        ((if b then genLoop x else revWalk G (genLoop x)) ++
          (if (!b) then genLoop x else revWalk G (genLoop x))) [] := by
      cases b
      · simp; exact walkEquiv_revWalk_append G (genLoop x)
      · simp; exact walkEquiv_append_revWalk G (genLoop x)
    have := walkEquiv_append_left (evalFreeWord G genLoop L₁)
      (walkEquiv_append_right (evalFreeWord G genLoop L₂) hc)
    simpa [evalFreeWord, List.append_assoc] using this

private lemma walkEquiv_evalFreeWord_eq {G : SerreGraph} {n : ℕ}
    (genLoop : Fin n → List G.H) {L₁ L₂ : List (Fin n × Bool)}
    (h : FreeGroup.mk L₁ = FreeGroup.mk L₂) :
    WalkEquiv G (evalFreeWord G genLoop L₁) (evalFreeWord G genLoop L₂) := by
  have hr : Relation.EqvGen FreeGroup.Red.Step L₁ L₂ := Quot.eq.mp h
  clear h
  induction hr with
  | rel _ _ hstep => exact walkEquiv_evalFreeWord_redStep genLoop hstep
  | refl => exact walkEquiv_refl _ _
  | symm _ _ _ ih => exact walkEquiv_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact walkEquiv_trans ih₁ ih₂

private lemma markingOfSpanningTree {G : SerreGraph} {v₀ : G.V} {n : ℕ}
    (T : Finset G.H)
    (treePath : G.V → List G.H)
    (genEdge : Fin n → G.H)
    (extractStep : G.H → FreeGroup (Fin n))
    (htree_v0 : treePath v₀ = [])
    (htree_walk : ∀ v, IsWalk G v₀ v (treePath v))
    (htree_mem : ∀ v, ∀ h ∈ treePath v, h ∈ T)
    (htree_step : ∀ h ∈ T, WalkEquiv G (treePath (G.src h) ++ [h]) (treePath (G.tgt h)))
    (hex_T : ∀ h ∈ T, extractStep h = 1)
    (hex_gen : ∀ i, extractStep (genEdge i) = FreeGroup.of i)
    (hex_rev : ∀ h, extractStep (G.rev h) = (extractStep h)⁻¹)
    (hcover : ∀ h : G.H, h ∈ T ∨ ∃ i, h = genEdge i ∨ h = G.rev (genEdge i)) :
    let genLoop := fun i : Fin n =>
      treePath (G.src (genEdge i)) ++ [genEdge i] ++ revWalk G (treePath (G.tgt (genEdge i)))
    let φ := fun x : FreeGroup (Fin n) => evalFreeWord G genLoop x.toWord
    (∀ x, IsWalk G v₀ v₀ (φ x)) ∧
    (∀ x y, WalkEquiv G (φ (x * y)) (φ x ++ φ y)) ∧
    (∀ x, WalkEquiv G (φ x) [] → x = 1) ∧
    (∀ w, IsWalk G v₀ v₀ w → ∃ x, WalkEquiv G (φ x) w) ∧
    (∀ i, φ (FreeGroup.of i) = genLoop i) := by
  intro genLoop φ
  have hloop : ∀ i, IsWalk G v₀ v₀ (genLoop i) := fun i =>
    isWalk_append (isWalk_append (htree_walk _) ⟨rfl, rfl⟩) (isWalk_revWalk (htree_walk _))
  let extract : List G.H → FreeGroup (Fin n) := fun w => (w.map extractStep).prod
  have hex_append : ∀ a b, extract (a ++ b) = extract a * extract b := fun a b => by
    simp [extract]
  have hex_revWalk : ∀ w, extract (revWalk G w) = (extract w)⁻¹ := by
    intro w
    induction w with
    | nil => simp [extract, revWalk]
    | cons h t ih =>
      have hr : revWalk G (h :: t) = revWalk G t ++ [G.rev h] := by simp [revWalk]
      rw [hr, hex_append, ih]
      simp [extract, hex_rev, mul_inv_rev]
  have hex_walkEquiv : ∀ {w₁ w₂}, WalkEquiv G w₁ w₂ → extract w₁ = extract w₂ := by
    intro w₁ w₂ hw
    induction hw with
    | rel _ _ hr =>
      rcases hr with ⟨p, q, h, rfl, rfl⟩
      simp [extract, hex_rev]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hex_treePath : ∀ v, extract (treePath v) = 1 := by
    intro v
    have : (treePath v).map extractStep = List.replicate (treePath v).length 1 := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp [hex_T _ (htree_mem v _ (List.getElem_mem _))]
    simp [extract, this]
  have hex_genLoop : ∀ i, extract (genLoop i) = FreeGroup.of i := by
    intro i
    simp [genLoop, hex_append, hex_revWalk, hex_treePath, extract, hex_gen]
  have hex_eval : ∀ L, extract (evalFreeWord G genLoop L) = FreeGroup.mk L := by
    intro L
    induction L with
    | nil => rfl
    | cons p t ih =>
      rcases p with ⟨i, b⟩
      have heval : evalFreeWord G genLoop ((i, b) :: t) =
          (if b then genLoop i else revWalk G (genLoop i)) ++ evalFreeWord G genLoop t := rfl
      rw [heval, hex_append, ih]
      have hhead : extract (if b then genLoop i else revWalk G (genLoop i)) =
          FreeGroup.mk [(i, b)] := by
        cases b
        · simp [hex_revWalk, hex_genLoop, FreeGroup.of]; rfl
        · simp [hex_genLoop, FreeGroup.of]
      rw [hhead]
      exact FreeGroup.mul_mk
  have hex_φ : ∀ x, extract (φ x) = x := fun x => by
    rw [hex_eval, FreeGroup.mk_toWord]
  have hφ_mul : ∀ x y, WalkEquiv G (φ (x * y)) (φ x ++ φ y) := by
    intro x y
    have heq : FreeGroup.mk (x * y).toWord = FreeGroup.mk (x.toWord ++ y.toWord) := by
      rw [FreeGroup.mk_toWord, ← FreeGroup.mul_mk, FreeGroup.mk_toWord, FreeGroup.mk_toWord]
    have := walkEquiv_evalFreeWord_eq genLoop heq
    simpa [φ, evalFreeWord] using this
  have hφ_surj_gen : ∀ (u v : G.V) (w : List G.H), IsWalk G u v w →
      WalkEquiv G (treePath u ++ w) (φ (extract w) ++ treePath v) := by
    intro u v w hw
    induction w generalizing u with
    | nil =>
      simp only [IsWalk] at hw; subst hw
      have : φ 1 = [] := by simp [φ, evalFreeWord]
      simp [extract, this]; exact walkEquiv_refl _ _
    | cons h t ih =>
      have hih := ih (G.tgt h) hw.2
      rw [← hw.1]
      rcases hcover h with hT | ⟨i, rfl | rfl⟩
      · have hex_h : extract (h :: t) = extract t := by simp [extract, hex_T h hT]
        rw [hex_h]
        have hstep := walkEquiv_append_right t (htree_step h hT)
        exact walkEquiv_trans (by simpa [List.append_assoc] using hstep) hih
      · have hex_h : extract (genEdge i :: t) = FreeGroup.of i * extract t := by
          simp [extract, hex_gen]
        rw [hex_h]
        have hmul := walkEquiv_append_right (treePath v) (hφ_mul (FreeGroup.of i) (extract t))
        have hφof : φ (FreeGroup.of i) = genLoop i := by
          simp [φ, evalFreeWord, FreeGroup.toWord_of]
        rw [hφof] at hmul
        have hstep : WalkEquiv G (treePath (G.src (genEdge i)) ++ [genEdge i])
            (genLoop i ++ treePath (G.tgt (genEdge i))) := by
          have := walkEquiv_append_left (treePath (G.src (genEdge i)) ++ [genEdge i])
            (walkEquiv_revWalk_append G (treePath (G.tgt (genEdge i))))
          exact walkEquiv_symm (by simpa [genLoop, List.append_assoc] using this)
        have h1 := walkEquiv_trans
          (by simpa [List.append_assoc] using walkEquiv_append_right t hstep)
          (by simpa [List.append_assoc] using walkEquiv_append_left (genLoop i) hih)
        exact walkEquiv_trans h1 (by simpa [List.append_assoc] using walkEquiv_symm hmul)
      · have hex_h : extract (G.rev (genEdge i) :: t) = (FreeGroup.of i)⁻¹ * extract t := by
          simp [extract, hex_rev, hex_gen]
        rw [hex_h]
        have hmul := walkEquiv_append_right (treePath v) (hφ_mul (FreeGroup.of i)⁻¹ (extract t))
        have hφinv : WalkEquiv G (φ (FreeGroup.of i)⁻¹) (revWalk G (genLoop i)) := by
          have : FreeGroup.mk (FreeGroup.of i)⁻¹.toWord = FreeGroup.mk [(i, false)] := by
            rw [FreeGroup.mk_toWord]; rfl
          simpa [φ, evalFreeWord] using walkEquiv_evalFreeWord_eq genLoop this
        have hrev_gl : revWalk G (genLoop i) =
            treePath (G.tgt (genEdge i)) ++ [G.rev (genEdge i)] ++
              revWalk G (treePath (G.src (genEdge i))) := by
          simp only [genLoop, revWalk_append, revWalk_revWalk, revWalk_singleton, List.append_assoc]
        have hstep : WalkEquiv G (treePath (G.src (G.rev (genEdge i))) ++ [G.rev (genEdge i)])
            (revWalk G (genLoop i) ++ treePath (G.tgt (G.rev (genEdge i)))) := by
          have := walkEquiv_append_left
            (treePath (G.tgt (genEdge i)) ++ [G.rev (genEdge i)])
            (walkEquiv_revWalk_append G (treePath (G.src (genEdge i))))
          exact walkEquiv_symm (by
            simpa [hrev_gl, SerreGraph.tgt, G.rev_rev, List.append_assoc] using this)
        have h1 := walkEquiv_trans
          (by simpa [List.append_assoc] using walkEquiv_append_right t hstep)
          (by simpa [List.append_assoc] using walkEquiv_append_left (revWalk G (genLoop i)) hih)
        have h2 := walkEquiv_append_right (φ (extract t) ++ treePath v) (walkEquiv_symm hφinv)
        exact walkEquiv_trans h1
          (walkEquiv_trans h2 (by simpa [List.append_assoc] using walkEquiv_symm hmul))
  refine ⟨fun x => isWalk_evalFreeWord hloop x.toWord, hφ_mul, ?_, ?_, ?_⟩
  · intro x hx
    have := hex_walkEquiv hx
    rw [hex_φ] at this
    exact this
  · intro w hw
    refine ⟨extract w, ?_⟩
    have := hφ_surj_gen v₀ v₀ w hw
    rw [htree_v0] at this
    exact walkEquiv_symm (by simpa using this)
  · intro i
    simp [φ, evalFreeWord, FreeGroup.toWord_of]

end SpanningTree

-- ============================================================================
-- MODULE 4: PARAMETRIC LADDER GRAPHS AND 4-CYCLE IN CV_{k+3}
-- ============================================================================

section Ladder

private lemma isWalk_consRed {G : SerreGraph} {u v : G.V} {h : G.H} {r : List G.H}
    (hw : IsWalk G u v (h :: r)) : IsWalk G u v (consRed G h r) := by
  letI := G.decEqH
  cases r with
  | nil => exact hw
  | cons a t =>
    simp only [consRed]
    split_ifs with ha
    · rw [ha] at hw
      have h1 : G.tgt (G.rev h) = u := by simp [SerreGraph.tgt, G.rev_rev, hw.1]
      rw [← h1]
      exact hw.2.2
    · exact hw

private lemma isWalk_reduceWalk {G : SerreGraph} {u v : G.V} {w : List G.H}
    (hw : IsWalk G u v w) : IsWalk G u v (reduceWalk G w) := by
  induction w generalizing u with
  | nil => exact hw
  | cons h t ih =>
    exact isWalk_consRed ⟨hw.1, ih hw.2⟩

private lemma mem_consRed_subset {G : SerreGraph} {h : G.H} {r : List G.H} {x : G.H}
    (hx : x ∈ consRed G h r) : x = h ∨ x ∈ r := by
  letI := G.decEqH
  cases r with
  | nil => simp [consRed] at hx; exact Or.inl hx
  | cons a t =>
    simp only [consRed] at hx
    split_ifs at hx
    · exact Or.inr (List.mem_cons_of_mem a hx)
    · rcases List.mem_cons.mp hx with rfl | ht
      · exact Or.inl rfl
      · exact Or.inr ht

private lemma mem_reduceWalk_subset {G : SerreGraph} {w : List G.H} {x : G.H}
    (hx : x ∈ reduceWalk G w) : x ∈ w := by
  induction w with
  | nil => simp [reduceWalk] at hx
  | cons h t ih =>
    rcases mem_consRed_subset hx with rfl | ht
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem h (ih ht)

private lemma isForest_single_nonloop {G : SerreGraph} (e : G.H) (hne : G.src e ≠ G.tgt e) :
    letI := G.decEqH
    IsForest G {e, G.rev e} := by
  letI := G.decEqH
  refine ⟨?_, ?_⟩
  · intro h hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh ⊢
    rcases hh with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (G.rev_rev e)
  · intro v w hw hwF
    set r := reduceWalk G w
    have hr_walk : IsWalk G v v r := isWalk_reduceWalk hw
    have hr_red : IsReduced G r := isReduced_reduceWalk G w
    have hr_mem : ∀ x ∈ r, x = e ∨ x = G.rev e := fun x hx => by
      have := hwF x (mem_reduceWalk_subset hx)
      simpa using this
    have hr_nil : r = [] := by
      cases hr_eq : r with
      | nil => rfl
      | cons a t =>
        rw [hr_eq] at hr_walk hr_red hr_mem
        cases t with
        | nil =>
          exfalso
          rcases hr_mem a (List.mem_cons_self ..) with ha | ha <;> rw [ha] at hr_walk
          · exact hne (hr_walk.1.trans hr_walk.2.symm)
          · have h1 : G.tgt e = v := hr_walk.1
            have h2 : G.src e = v := by simpa [IsWalk, SerreGraph.tgt, G.rev_rev] using hr_walk.2
            exact hne (h2.trans h1.symm)
        | cons b s =>
          exfalso
          rcases hr_mem a (List.mem_cons_self ..) with ha | ha <;>
          rcases hr_mem b (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with hb | hb
          · rw [ha, hb] at hr_walk
            exact hne hr_walk.2.1
          · rw [ha, hb] at hr_red
            exact hr_red.1 rfl
          · rw [ha, hb] at hr_red
            exact hr_red.1 (G.rev_rev e).symm
          · rw [ha, hb] at hr_walk
            have h1 : G.src e = G.tgt e := by
              simpa [SerreGraph.tgt, G.rev_rev] using hr_walk.2.1.symm
            exact hne h1
    have hwe := walkEquiv_reduceWalk G w
    change WalkEquiv G w r at hwe
    rwa [hr_nil] at hwe

private lemma noSep_of_bypass {G : SerreGraph} (hconn : G.IsConnected)
    (hbypass : ∀ h : G.H, ∃ p, IsWalk G (G.src h) (G.tgt h) p ∧ h ∉ p ∧ G.rev h ∉ p) :
    G.NoSeparatingEdge := by
  intro h u v
  rcases hconn.2 u v with ⟨w, hw⟩
  rcases hbypass h with ⟨p, hp, hnp1, hnp2⟩
  have hrev_p : IsWalk G (G.tgt h) (G.src h) (revWalk G p) := isWalk_revWalk hp
  have hrev_n1 : h ∉ revWalk G p := by
    intro hm
    simp only [revWalk, List.mem_reverse, List.mem_map] at hm
    rcases hm with ⟨x, hx, hxe⟩
    have : x = G.rev h := by rw [← hxe, G.rev_rev]
    exact hnp2 (this ▸ hx)
  have hrev_n2 : G.rev h ∉ revWalk G p := by
    intro hm
    simp only [revWalk, List.mem_reverse, List.mem_map] at hm
    rcases hm with ⟨x, hx, hxe⟩
    have : x = h := by
      have := congrArg G.rev hxe
      simpa [G.rev_rev] using this
    exact hnp1 (this ▸ hx)
  letI := G.decEqH
  induction w generalizing u with
  | nil => exact ⟨[], hw, by simp, by simp⟩
  | cons a t ih =>
    rcases ih (G.tgt a) hw.2 with ⟨t', ht', hnt1, hnt2⟩
    by_cases ha1 : a = h
    · subst ha1
      refine ⟨p ++ t', isWalk_append (hw.1 ▸ hp) ht', ?_, ?_⟩
      · simp [hnp1, hnt1]
      · simp [hnp2, hnt2]
    · by_cases ha2 : a = G.rev h
      · subst ha2
        have hsrc : G.src (G.rev h) = G.tgt h := rfl
        have htgt : G.tgt (G.rev h) = G.src h := by simp [SerreGraph.tgt, G.rev_rev]
        refine ⟨revWalk G p ++ t', isWalk_append (by rw [← hw.1, hsrc]; exact hrev_p)
          (by rw [← htgt]; exact ht'), ?_, ?_⟩
        · simp [hrev_n1, hnt1]
        · simp [hrev_n2, hnt2]
      · refine ⟨a :: t', ⟨hw.1, ht'⟩, ?_, ?_⟩
        · simp [Ne.symm ha1, hnt1]
        · simp [Ne.symm ha2, hnt2]

private lemma three_le_degree_of_distinct (G : SerreGraph) (v : G.V) (h₁ h₂ h₃ : G.H)
    (hs₁ : G.src h₁ = v) (hs₂ : G.src h₂ = v) (hs₃ : G.src h₃ = v)
    (h12 : h₁ ≠ h₂) (h13 : h₁ ≠ h₃) (h23 : h₂ ≠ h₃) :
    3 ≤ G.degree v := by
  letI := G.fintypeH
  letI := G.decEqH
  letI := G.decEqV
  unfold SerreGraph.degree
  have hsub : ({h₁, h₂, h₃} : Finset G.H) ⊆ Finset.univ.filter (fun h => G.src h = v) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({h₁, h₂, h₃} : Finset G.H).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
    simp [h12, h13]
  calc 3 = ({h₁, h₂, h₃} : Finset G.H).card := hcard.symm
    _ ≤ (Finset.univ.filter (fun h => G.src h = v)).card := Finset.card_le_card hsub

-- Vertex and edge types of the parametric ladder graph for rank n = k + 3

private inductive LV (k : ℕ) (pm qm : Fin 3) : Type
  | p1 : LV k pm qm
  | p2 (h : pm ≠ 0) : LV k pm qm
  | q3 : LV k pm qm
  | q4 (h : qm ≠ 0) : LV k pm qm
  | u : Fin k → LV k pm qm
  | w : Fin k → LV k pm qm
  deriving DecidableEq

private inductive LE (k : ℕ) (pm qm : Fin 3) : Type
  | a : LE k pm qm
  | b : LE k pm qm
  | c : Fin (k + 1) → LE k pm qm
  | d : Fin (k + 1) → LE k pm qm
  | r : Fin k → LE k pm qm
  | e1 (h : pm ≠ 0) : LE k pm qm
  | e2 (h : qm ≠ 0) : LE k pm qm
  deriving DecidableEq

private abbrev LH (k : ℕ) (pm qm : Fin 3) : Type := LE k pm qm × Bool

private def lvEquiv (k : ℕ) (pm qm : Fin 3) :
    LV k pm qm ≃
      ((Unit ⊕ Fin (if pm = 0 then 0 else 1)) ⊕ (Unit ⊕ Fin (if qm = 0 then 0 else 1))) ⊕
      (Fin k ⊕ Fin k) where
  toFun
    | .p1 => .inl (.inl (.inl ()))
    | .p2 h => .inl (.inl (.inr ⟨0, by simp [h]⟩))
    | .q3 => .inl (.inr (.inl ()))
    | .q4 h => .inl (.inr (.inr ⟨0, by simp [h]⟩))
    | .u j => .inr (.inl j)
    | .w j => .inr (.inr j)
  invFun
    | .inl (.inl (.inl ())) => .p1
    | .inl (.inl (.inr ⟨_, hi⟩)) => .p2 (by intro h; simp [h] at hi)
    | .inl (.inr (.inl ())) => .q3
    | .inl (.inr (.inr ⟨_, hi⟩)) => .q4 (by intro h; simp [h] at hi)
    | .inr (.inl j) => .u j
    | .inr (.inr j) => .w j
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ((⟨⟩ | ⟨i, hi⟩) | (⟨⟩ | ⟨i, hi⟩)) | (j | j)
    · rfl
    · have hpm : pm ≠ 0 := by intro h; simp [h] at hi
      have hi0 : i = 0 := by simp [hpm] at hi; omega
      subst hi0; rfl
    · rfl
    · have hqm : qm ≠ 0 := by intro h; simp [h] at hi
      have hi0 : i = 0 := by simp [hqm] at hi; omega
      subst hi0; rfl
    · rfl
    · rfl

private def leEquiv (k : ℕ) (pm qm : Fin 3) :
    LE k pm qm ≃
      (((Unit ⊕ Unit) ⊕ (Fin (k + 1) ⊕ Fin (k + 1))) ⊕
       (Fin k ⊕ (Fin (if pm = 0 then 0 else 1) ⊕ Fin (if qm = 0 then 0 else 1)))) where
  toFun
    | .a => .inl (.inl (.inl ()))
    | .b => .inl (.inl (.inr ()))
    | .c j => .inl (.inr (.inl j))
    | .d j => .inl (.inr (.inr j))
    | .r j => .inr (.inl j)
    | .e1 h => .inr (.inr (.inl ⟨0, by simp [h]⟩))
    | .e2 h => .inr (.inr (.inr ⟨0, by simp [h]⟩))
  invFun
    | .inl (.inl (.inl ())) => .a
    | .inl (.inl (.inr ())) => .b
    | .inl (.inr (.inl j)) => .c j
    | .inl (.inr (.inr j)) => .d j
    | .inr (.inl j) => .r j
    | .inr (.inr (.inl ⟨_, hi⟩)) => .e1 (by intro h; simp [h] at hi)
    | .inr (.inr (.inr ⟨_, hi⟩)) => .e2 (by intro h; simp [h] at hi)
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ((⟨⟩ | ⟨⟩) | (j | j)) | (j | (⟨i, hi⟩ | ⟨i, hi⟩))
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · have hpm : pm ≠ 0 := by intro h; simp [h] at hi
      have hi0 : i = 0 := by simp [hpm] at hi; omega
      subst hi0; rfl
    · have hqm : qm ≠ 0 := by intro h; simp [h] at hi
      have hi0 : i = 0 := by simp [hqm] at hi; omega
      subst hi0; rfl

private instance instFintypeLV (k : ℕ) (pm qm : Fin 3) : Fintype (LV k pm qm) :=
  Fintype.ofEquiv _ (lvEquiv k pm qm).symm

private instance instFintypeLE (k : ℕ) (pm qm : Fin 3) : Fintype (LE k pm qm) :=
  Fintype.ofEquiv _ (leEquiv k pm qm).symm

private lemma card_LH (k : ℕ) (pm qm : Fin 3) :
    Fintype.card (LH k pm qm) =
      2 * (4 + 3 * k + (if pm = 0 then 0 else 1) + (if qm = 0 then 0 else 1)) := by
  have hle : Fintype.card (LE k pm qm) =
      4 + 3 * k + (if pm = 0 then 0 else 1) + (if qm = 0 then 0 else 1) := by
    rw [Fintype.card_congr (leEquiv k pm qm)]
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    omega
  simp only [LH, Fintype.card_prod, Fintype.card_bool, hle]
  omega

private def lvP2 {k : ℕ} {pm qm : Fin 3} : LV k pm qm :=
  if h : pm = 0 then .p1 else .p2 h

private def lvQ4 {k : ℕ} {pm qm : Fin 3} : LV k pm qm :=
  if h : qm = 0 then .q3 else .q4 h

private def lvPB {k : ℕ} {pm qm : Fin 3} : LV k pm qm :=
  if pm = 1 then .p1 else lvP2

private def lvQB {k : ℕ} {pm qm : Fin 3} : LV k pm qm :=
  if qm = 2 then .q3 else lvQ4

private def lvPC {k : ℕ} {pm qm : Fin 3} : LV k pm qm :=
  if pm = 2 then .p1 else lvP2

private def lvQC {k : ℕ} {pm qm : Fin 3} : LV k pm qm :=
  if qm = 1 then .q3 else lvQ4

private def ladderSrc {k : ℕ} {pm qm : Fin 3} : LH k pm qm → LV k pm qm
  | (.a, true) => .p1
  | (.a, false) => .q3
  | (.b, true) => lvPB
  | (.b, false) => lvQB
  | (.c j, true) => if h : j.1 = 0 then lvPC else .u ⟨j.1 - 1, by omega⟩
  | (.c j, false) => if h : j.1 = k then lvQC else .u ⟨j.1, by omega⟩
  | (.d j, true) => if h : j.1 = 0 then lvP2 else .w ⟨j.1 - 1, by omega⟩
  | (.d j, false) => if h : j.1 = k then lvQ4 else .w ⟨j.1, by omega⟩
  | (.r j, true) => .u j
  | (.r j, false) => .w j
  | (.e1 _, true) => .p1
  | (.e1 h, false) => .p2 h
  | (.e2 _, true) => .q3
  | (.e2 h, false) => .q4 h

private abbrev ladderGraph (k : ℕ) (pm qm : Fin 3) : SerreGraph where
  V := LV k pm qm
  H := LH k pm qm
  fintypeV := instFintypeLV k pm qm
  decEqV := inferInstance
  fintypeH := inferInstance
  decEqH := inferInstance
  src := ladderSrc
  rev := fun p => (p.1, !p.2)
  rev_rev := fun ⟨e, b⟩ => by simp
  rev_ne := fun ⟨e, b⟩ h => by
    have := congrArg Prod.snd h
    cases b <;> simp at this

private def e1Walk (k : ℕ) (pm qm : Fin 3) : List (LH k pm qm) :=
  if h : pm = 0 then [] else [(LE.e1 h, true)]

private def e2Walk (k : ℕ) (pm qm : Fin 3) : List (LH k pm qm) :=
  if h : qm = 0 then [] else [(LE.e2 h, true)]

private lemma isWalk_e1Walk (k : ℕ) (pm qm : Fin 3) :
    IsWalk (ladderGraph k pm qm) .p1 lvP2 (e1Walk k pm qm) := by
  unfold e1Walk lvP2
  split_ifs with h
  · rfl
  · exact ⟨rfl, by simp [IsWalk, SerreGraph.tgt, ladderGraph, ladderSrc]⟩

private lemma isWalk_e2Walk (k : ℕ) (pm qm : Fin 3) :
    IsWalk (ladderGraph k pm qm) .q3 lvQ4 (e2Walk k pm qm) := by
  unfold e2Walk lvQ4
  split_ifs with h
  · rfl
  · exact ⟨rfl, by simp [IsWalk, SerreGraph.tgt, ladderGraph, ladderSrc]⟩

private def cPrefix (k : ℕ) (pm qm : Fin 3) : (m : ℕ) → m ≤ k + 1 → List (LH k pm qm)
  | 0, _ => []
  | m + 1, hm => cPrefix k pm qm m (by omega) ++ [(LE.c ⟨m, by omega⟩, true)]

private def dPrefix (k : ℕ) (pm qm : Fin 3) : (m : ℕ) → m ≤ k + 1 → List (LH k pm qm)
  | 0, _ => []
  | m + 1, hm => dPrefix k pm qm m (by omega) ++ [(LE.d ⟨m, by omega⟩, true)]

private def cEndV (k : ℕ) (pm qm : Fin 3) (m : ℕ) (hm : m ≤ k + 1) : LV k pm qm :=
  if h0 : m = 0 then lvPC else if hk : m = k + 1 then lvQC else .u ⟨m - 1, by omega⟩

private def dEndV (k : ℕ) (pm qm : Fin 3) (m : ℕ) (hm : m ≤ k + 1) : LV k pm qm :=
  if h0 : m = 0 then lvP2 else if hk : m = k + 1 then lvQ4 else .w ⟨m - 1, by omega⟩

private lemma isWalk_cPrefix (k : ℕ) (pm qm : Fin 3) (m : ℕ) (hm : m ≤ k + 1) :
    IsWalk (ladderGraph k pm qm) lvPC (cEndV k pm qm m hm) (cPrefix k pm qm m hm) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [cPrefix]
    refine isWalk_append (ih (by omega)) ?_
    refine ⟨?_, ?_⟩
    · simp only [ladderGraph, ladderSrc, cEndV]
      by_cases hm0 : m = 0
      · simp [hm0]
      · have hmk : m ≠ k + 1 := by omega
        simp [hm0, hmk]
    · simp only [IsWalk, SerreGraph.tgt, ladderGraph, ladderSrc, cEndV]
      by_cases hmk : m = k
      · simp [hmk]
      · have h1 : m + 1 ≠ 0 := by omega
        have h2 : m + 1 ≠ k + 1 := by omega
        simp [hmk, h1, h2]

private lemma isWalk_dPrefix (k : ℕ) (pm qm : Fin 3) (m : ℕ) (hm : m ≤ k + 1) :
    IsWalk (ladderGraph k pm qm) lvP2 (dEndV k pm qm m hm) (dPrefix k pm qm m hm) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [dPrefix]
    refine isWalk_append (ih (by omega)) ?_
    refine ⟨?_, ?_⟩
    · simp only [ladderGraph, ladderSrc, dEndV]
      by_cases hm0 : m = 0
      · simp [hm0]
      · have hmk : m ≠ k + 1 := by omega
        simp [hm0, hmk]
    · simp only [IsWalk, SerreGraph.tgt, ladderGraph, ladderSrc, dEndV]
      by_cases hmk : m = k
      · simp [hmk]
      · have h1 : m + 1 ≠ 0 := by omega
        have h2 : m + 1 ≠ k + 1 := by omega
        simp [hmk, h1, h2]

private lemma mem_cPrefix {k : ℕ} {pm qm : Fin 3} {m : ℕ} {hm : m ≤ k + 1} {h : LH k pm qm}
    (hh : h ∈ cPrefix k pm qm m hm) : ∃ j : Fin (k + 1), j.1 < m ∧ h = (LE.c j, true) := by
  induction m with
  | zero => simp [cPrefix] at hh
  | succ m ih =>
    simp only [cPrefix, List.mem_append, List.mem_singleton] at hh
    rcases hh with h1 | rfl
    · rcases ih h1 with ⟨j, hj, rfl⟩
      exact ⟨j, by omega, rfl⟩
    · exact ⟨⟨m, by omega⟩, by dsimp; omega, rfl⟩

private lemma mem_dPrefix {k : ℕ} {pm qm : Fin 3} {m : ℕ} {hm : m ≤ k + 1} {h : LH k pm qm}
    (hh : h ∈ dPrefix k pm qm m hm) : ∃ j : Fin (k + 1), j.1 < m ∧ h = (LE.d j, true) := by
  induction m with
  | zero => simp [dPrefix] at hh
  | succ m ih =>
    simp only [dPrefix, List.mem_append, List.mem_singleton] at hh
    rcases hh with h1 | rfl
    · rcases ih h1 with ⟨j, hj, rfl⟩
      exact ⟨j, by omega, rfl⟩
    · exact ⟨⟨m, by omega⟩, by dsimp; omega, rfl⟩

private def cSuffix (k : ℕ) (pm qm : Fin 3) : (m : ℕ) → m ≤ k + 1 → List (LH k pm qm)
  | 0, _ => []
  | m + 1, hm => (LE.c ⟨k - m, by omega⟩, true) :: cSuffix k pm qm m (by omega)

private def dSuffix (k : ℕ) (pm qm : Fin 3) : (m : ℕ) → m ≤ k + 1 → List (LH k pm qm)
  | 0, _ => []
  | m + 1, hm => (LE.d ⟨k - m, by omega⟩, true) :: dSuffix k pm qm m (by omega)

private lemma isWalk_cSuffix (k : ℕ) (pm qm : Fin 3) (m : ℕ) (hm : m ≤ k + 1) :
    IsWalk (ladderGraph k pm qm) (cEndV k pm qm (k + 1 - m) (by omega)) lvQC
      (cSuffix k pm qm m hm) := by
  induction m with
  | zero =>
    simp only [cSuffix, cEndV, Nat.sub_zero, IsWalk]
    have h0 : k + 1 ≠ 0 := by omega
    simp [h0]
  | succ m ih =>
    simp only [cSuffix]
    refine ⟨?_, ?_⟩
    · simp only [ladderGraph, ladderSrc, cEndV]
      by_cases hmk : m = k
      · have h1 : k - m = 0 := by omega
        have h2 : k + 1 - (m + 1) = 0 := by omega
        simp [h1, h2]
      · have h1 : k - m ≠ 0 := by omega
        have h2 : k + 1 - (m + 1) ≠ 0 := by omega
        have h3 : k + 1 - (m + 1) ≠ k + 1 := by omega
        simp only [h1, h2, h3, dite_false]
        congr 1; apply Fin.ext; dsimp; omega
    · have htgt : (ladderGraph k pm qm).tgt (LE.c ⟨k - m, by omega⟩, true) =
          cEndV k pm qm (k + 1 - m) (by omega) := by
        simp only [SerreGraph.tgt, ladderGraph, Bool.not_true, ladderSrc, cEndV]
        by_cases hm0 : m = 0
        · have h1 : k - m = k := by omega
          have h2 : k + 1 - m ≠ 0 := by omega
          have h3 : k + 1 - m = k + 1 := by omega
          simp [h1, h2, h3]
        · have h1 : k - m ≠ k := by omega
          have h2 : k + 1 - m ≠ 0 := by omega
          have h3 : k + 1 - m ≠ k + 1 := by omega
          simp only [h1, h2, h3, dite_false]
          congr 1; apply Fin.ext; dsimp; omega
      rw [htgt]
      exact ih (by omega)

private lemma isWalk_dSuffix (k : ℕ) (pm qm : Fin 3) (m : ℕ) (hm : m ≤ k + 1) :
    IsWalk (ladderGraph k pm qm) (dEndV k pm qm (k + 1 - m) (by omega)) lvQ4
      (dSuffix k pm qm m hm) := by
  induction m with
  | zero =>
    simp only [dSuffix, dEndV, Nat.sub_zero, IsWalk]
    have h0 : k + 1 ≠ 0 := by omega
    simp [h0]
  | succ m ih =>
    simp only [dSuffix]
    refine ⟨?_, ?_⟩
    · simp only [ladderGraph, ladderSrc, dEndV]
      by_cases hmk : m = k
      · have h1 : k - m = 0 := by omega
        have h2 : k + 1 - (m + 1) = 0 := by omega
        simp [h1, h2]
      · have h1 : k - m ≠ 0 := by omega
        have h2 : k + 1 - (m + 1) ≠ 0 := by omega
        have h3 : k + 1 - (m + 1) ≠ k + 1 := by omega
        simp only [h1, h2, h3, dite_false]
        congr 1; apply Fin.ext; dsimp; omega
    · have htgt : (ladderGraph k pm qm).tgt (LE.d ⟨k - m, by omega⟩, true) =
          dEndV k pm qm (k + 1 - m) (by omega) := by
        simp only [SerreGraph.tgt, ladderGraph, Bool.not_true, ladderSrc, dEndV]
        by_cases hm0 : m = 0
        · have h1 : k - m = k := by omega
          have h2 : k + 1 - m ≠ 0 := by omega
          have h3 : k + 1 - m = k + 1 := by omega
          simp [h1, h2, h3]
        · have h1 : k - m ≠ k := by omega
          have h2 : k + 1 - m ≠ 0 := by omega
          have h3 : k + 1 - m ≠ k + 1 := by omega
          simp only [h1, h2, h3, dite_false]
          congr 1; apply Fin.ext; dsimp; omega
      rw [htgt]
      exact ih (by omega)

private lemma mem_cSuffix {k : ℕ} {pm qm : Fin 3} {m : ℕ} {hm : m ≤ k + 1} {h : LH k pm qm}
    (hh : h ∈ cSuffix k pm qm m hm) :
    ∃ j : Fin (k + 1), k + 1 - m ≤ j.1 ∧ h = (LE.c j, true) := by
  induction m with
  | zero => simp [cSuffix] at hh
  | succ m ih =>
    simp only [cSuffix, List.mem_cons] at hh
    rcases hh with rfl | h1
    · exact ⟨⟨k - m, by omega⟩, by dsimp; omega, rfl⟩
    · rcases ih h1 with ⟨j, hj, rfl⟩
      exact ⟨j, by omega, rfl⟩

private lemma mem_dSuffix {k : ℕ} {pm qm : Fin 3} {m : ℕ} {hm : m ≤ k + 1} {h : LH k pm qm}
    (hh : h ∈ dSuffix k pm qm m hm) :
    ∃ j : Fin (k + 1), k + 1 - m ≤ j.1 ∧ h = (LE.d j, true) := by
  induction m with
  | zero => simp [dSuffix] at hh
  | succ m ih =>
    simp only [dSuffix, List.mem_cons] at hh
    rcases hh with rfl | h1
    · exact ⟨⟨k - m, by omega⟩, by dsimp; omega, rfl⟩
    · rcases ih h1 with ⟨j, hj, rfl⟩
      exact ⟨j, by omega, rfl⟩

-- Spanning tree for ladderGraph k pm qm

private def ladderTreePath (k : ℕ) (pm qm : Fin 3) : LV k pm qm → List (LH k pm qm)
  | .p1 => []
  | .p2 h => [(LE.e1 h, true)]
  | .q3 => [(LE.a, true)]
  | .q4 h => [(LE.a, true), (LE.e2 h, true)]
  | .u j => (if pm = 2 then [] else e1Walk k pm qm) ++ cPrefix k pm qm (j.1 + 1) (by omega)
  | .w j => e1Walk k pm qm ++ dPrefix k pm qm (j.1 + 1) (by omega)

private def isLadderTreeEdge (k : ℕ) (pm qm : Fin 3) : LH k pm qm → Bool
  | (.a, _) => true
  | (.e1 _, _) => true
  | (.e2 _, _) => true
  | (.c j, _) => decide (j.1 < k)
  | (.d j, _) => decide (j.1 < k)
  | (.b, _) => false
  | (.r _, _) => false

private def ladderTreeSet (k : ℕ) (pm qm : Fin 3) : Finset (LH k pm qm) :=
  Finset.univ.filter (fun h => isLadderTreeEdge k pm qm h = true)

private lemma mem_ladderTreeSet {k : ℕ} {pm qm : Fin 3} {h : LH k pm qm} :
    h ∈ ladderTreeSet k pm qm ↔ isLadderTreeEdge k pm qm h = true := by
  rw [ladderTreeSet, Finset.mem_filter]
  exact ⟨fun hm => hm.2, fun hm => ⟨Finset.mem_univ _, hm⟩⟩

private def ladderGenEdge (k : ℕ) (pm qm : Fin 3) (i : Fin (k + 3)) : LH k pm qm :=
  if h0 : i.1 = 0 then (LE.b, false)
  else if h1 : i.1 = 1 then (LE.c ⟨k, by omega⟩, false)
  else if h2 : i.1 = 2 then (LE.d ⟨k, by omega⟩, false)
  else (LE.r ⟨i.1 - 3, by omega⟩, true)

private def ladderExtractStep (k : ℕ) (pm qm : Fin 3) : LH k pm qm → FreeGroup (Fin (k + 3))
  | (.b, false) => FreeGroup.of ⟨0, by omega⟩
  | (.b, true) => (FreeGroup.of ⟨0, by omega⟩)⁻¹
  | (.c j, false) => if j.1 = k then FreeGroup.of ⟨1, by omega⟩ else 1
  | (.c j, true) => if j.1 = k then (FreeGroup.of ⟨1, by omega⟩)⁻¹ else 1
  | (.d j, false) => if j.1 = k then FreeGroup.of ⟨2, by omega⟩ else 1
  | (.d j, true) => if j.1 = k then (FreeGroup.of ⟨2, by omega⟩)⁻¹ else 1
  | (.r j, true) => FreeGroup.of ⟨j.1 + 3, by omega⟩
  | (.r j, false) => (FreeGroup.of ⟨j.1 + 3, by omega⟩)⁻¹
  | (.a, _) => 1
  | (.e1 _, _) => 1
  | (.e2 _, _) => 1

private lemma isWalk_ladderTreePath (k : ℕ) (pm qm : Fin 3) (v : LV k pm qm) :
    IsWalk (ladderGraph k pm qm) .p1 v (ladderTreePath k pm qm v) := by
  cases v with
  | p1 => rfl
  | p2 h => exact ⟨rfl, by simp [IsWalk, SerreGraph.tgt, ladderGraph, ladderSrc]⟩
  | q3 => exact ⟨rfl, by simp [IsWalk, SerreGraph.tgt, ladderGraph, ladderSrc]⟩
  | q4 h => exact ⟨rfl, rfl, by simp [IsWalk, SerreGraph.tgt, ladderGraph, ladderSrc]⟩
  | u j =>
    have h1 : IsWalk (ladderGraph k pm qm) .p1 lvPC (if pm = 2 then [] else e1Walk k pm qm) := by
      by_cases h2 : pm = 2
      · simp [lvPC, h2, IsWalk]
      · simp only [lvPC, h2, ite_false]; exact isWalk_e1Walk k pm qm
    have h2 := isWalk_cPrefix k pm qm (j.1 + 1) (by omega)
    have hend : cEndV k pm qm (j.1 + 1) (by omega) = .u j := by
      unfold cEndV
      have ha : j.1 + 1 ≠ 0 := by omega
      have hb : j.1 + 1 ≠ k + 1 := by omega
      simp only [ha, hb, dite_false, Nat.add_sub_cancel, Fin.eta]
    rw [hend] at h2
    exact isWalk_append h1 h2
  | w j =>
    have h2 := isWalk_dPrefix k pm qm (j.1 + 1) (by omega)
    have hend : dEndV k pm qm (j.1 + 1) (by omega) = .w j := by
      unfold dEndV
      have ha : j.1 + 1 ≠ 0 := by omega
      have hb : j.1 + 1 ≠ k + 1 := by omega
      simp only [ha, hb, dite_false, Nat.add_sub_cancel, Fin.eta]
    rw [hend] at h2
    exact isWalk_append (isWalk_e1Walk k pm qm) h2

private lemma ladderTreePath_p2 (k : ℕ) (pm qm : Fin 3) :
    ladderTreePath k pm qm lvP2 = e1Walk k pm qm := by
  unfold lvP2 e1Walk
  split_ifs with h <;> rfl

private lemma ladderTreePath_pC (k : ℕ) (pm qm : Fin 3) :
    ladderTreePath k pm qm lvPC = if pm = 2 then [] else e1Walk k pm qm := by
  unfold lvPC
  split_ifs with h
  · rfl
  · exact ladderTreePath_p2 k pm qm

private lemma ladderTreePath_mem (k : ℕ) (pm qm : Fin 3) (v : LV k pm qm)
    (h : LH k pm qm) (hh : h ∈ ladderTreePath k pm qm v) :
    h ∈ ladderTreeSet k pm qm := by
  simp only [ladderTreeSet, Finset.mem_filter, Finset.mem_univ, true_and]
  cases v with
  | p1 => simp [ladderTreePath] at hh
  | p2 hpm => simp [ladderTreePath] at hh; subst hh; rfl
  | q3 => simp [ladderTreePath] at hh; subst hh; rfl
  | q4 hqm =>
    simp [ladderTreePath] at hh
    rcases hh with rfl | rfl <;> rfl
  | u j =>
    simp only [ladderTreePath, List.mem_append] at hh
    rcases hh with h1 | h2
    · split_ifs at h1
      · simp at h1
      · unfold e1Walk at h1; split_ifs at h1 <;> simp at h1
        subst h1; rfl
    · rcases mem_cPrefix h2 with ⟨j', hj', rfl⟩
      simp [isLadderTreeEdge]; omega
  | w j =>
    simp only [ladderTreePath, List.mem_append] at hh
    rcases hh with h1 | h2
    · unfold e1Walk at h1; split_ifs at h1 <;> simp at h1
      subst h1; rfl
    · rcases mem_dPrefix h2 with ⟨j', hj', rfl⟩
      simp [isLadderTreeEdge]; omega

private lemma ladderTree_step (k : ℕ) (pm qm : Fin 3) (h : LH k pm qm)
    (hh : h ∈ ladderTreeSet k pm qm) :
    WalkEquiv (ladderGraph k pm qm)
      (ladderTreePath k pm qm ((ladderGraph k pm qm).src h) ++ [h])
      (ladderTreePath k pm qm ((ladderGraph k pm qm).tgt h)) := by
  simp only [ladderTreeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hh
  rcases h with ⟨e, b⟩
  cases e with
  | a =>
    cases b
    · exact Relation.EqvGen.rel _ _ ⟨[], [], (LE.a, true), rfl, rfl⟩
    · exact walkEquiv_refl _ _
  | e1 hpm =>
    cases b
    · exact Relation.EqvGen.rel _ _ ⟨[], [], (LE.e1 hpm, true), rfl, rfl⟩
    · exact walkEquiv_refl _ _
  | e2 hqm =>
    cases b
    · exact Relation.EqvGen.rel _ _ ⟨[(LE.a, true)], [], (LE.e2 hqm, true), rfl, rfl⟩
    · exact walkEquiv_refl _ _
  | b => simp [isLadderTreeEdge] at hh
  | r j => simp [isLadderTreeEdge] at hh
  | c j =>
    have hjk : j.1 < k := by simpa [isLadderTreeEdge] using hh
    have hjne : j.1 ≠ k := by omega
    have hfwd : ladderTreePath k pm qm ((ladderGraph k pm qm).src (LE.c j, true)) ++
        [(LE.c j, true)] =
        ladderTreePath k pm qm ((ladderGraph k pm qm).tgt (LE.c j, true)) := by
      simp only [SerreGraph.tgt, Bool.not_true, ladderSrc, hjne, dite_false]
      by_cases hj0 : j.1 = 0
      · simp only [hj0, dite_true]
        rw [ladderTreePath_pC]
        simp only [ladderTreePath, cPrefix, List.nil_append]
        have hjz : (⟨0, by omega⟩ : Fin (k + 1)) = j := Fin.ext hj0.symm
        rw [hjz]
      · simp only [hj0, dite_false, ladderTreePath, List.append_assoc]
        congr 1
        have heq : cPrefix k pm qm (j.1 - 1 + 1) (by omega) =
            cPrefix k pm qm j.1 (by omega) := by congr 1; omega
        rw [heq]
        rfl
    cases b
    · have h1 : (ladderGraph k pm qm).src (LE.c j, false) =
          (ladderGraph k pm qm).tgt (LE.c j, true) := rfl
      have h2 : (ladderGraph k pm qm).tgt (LE.c j, false) =
          (ladderGraph k pm qm).src (LE.c j, true) := by
        simp [SerreGraph.tgt, ladderGraph]
      rw [h1, h2, ← hfwd, List.append_assoc]
      exact Relation.EqvGen.rel _ _
        ⟨ladderTreePath k pm qm ((ladderGraph k pm qm).src (LE.c j, true)),
        [], (LE.c j, true), by simp [ladderGraph], by simp⟩
    · rw [hfwd]; exact walkEquiv_refl _ _
  | d j =>
    have hjk : j.1 < k := by simpa [isLadderTreeEdge] using hh
    have hjne : j.1 ≠ k := by omega
    have hfwd : ladderTreePath k pm qm ((ladderGraph k pm qm).src (LE.d j, true)) ++
        [(LE.d j, true)] =
        ladderTreePath k pm qm ((ladderGraph k pm qm).tgt (LE.d j, true)) := by
      simp only [SerreGraph.tgt, Bool.not_true, ladderSrc, hjne, dite_false]
      by_cases hj0 : j.1 = 0
      · simp only [hj0, dite_true]
        rw [ladderTreePath_p2]
        simp only [ladderTreePath, dPrefix, List.nil_append]
        have hjz : (⟨0, by omega⟩ : Fin (k + 1)) = j := Fin.ext hj0.symm
        rw [hjz]
      · simp only [hj0, dite_false, ladderTreePath, List.append_assoc]
        congr 1
        have heq : dPrefix k pm qm (j.1 - 1 + 1) (by omega) =
            dPrefix k pm qm j.1 (by omega) := by congr 1; omega
        rw [heq]
        rfl
    cases b
    · have h1 : (ladderGraph k pm qm).src (LE.d j, false) =
          (ladderGraph k pm qm).tgt (LE.d j, true) := rfl
      have h2 : (ladderGraph k pm qm).tgt (LE.d j, false) =
          (ladderGraph k pm qm).src (LE.d j, true) := by
        simp [SerreGraph.tgt, ladderGraph]
      rw [h1, h2, ← hfwd, List.append_assoc]
      exact Relation.EqvGen.rel _ _
        ⟨ladderTreePath k pm qm ((ladderGraph k pm qm).src (LE.d j, true)),
        [], (LE.d j, true), by simp [ladderGraph], by simp⟩
    · rw [hfwd]; exact walkEquiv_refl _ _

private lemma ladder_connected (k : ℕ) (pm qm : Fin 3) :
    (ladderGraph k pm qm).IsConnected := by
  refine ⟨⟨.p1⟩, fun u v => ?_⟩
  exact ⟨revWalk _ (ladderTreePath k pm qm u) ++ ladderTreePath k pm qm v,
    isWalk_append (isWalk_revWalk (isWalk_ladderTreePath k pm qm u))
      (isWalk_ladderTreePath k pm qm v)⟩

private lemma ladder_noSep (k : ℕ) (pm qm : Fin 3) :
    (ladderGraph k pm qm).NoSeparatingEdge := by
  apply noSep_of_bypass (ladder_connected k pm qm)
  -- Helper: walk between any p-vertex and any p-vertex using only e1
  have hp_c_p2 : ∃ w, IsWalk (ladderGraph k pm qm) lvPC lvP2 w ∧
      ∀ h ∈ w, ∃ hpm, h.1 = LE.e1 hpm := by
    unfold lvPC
    split_ifs with h2
    · exact ⟨e1Walk k pm qm, isWalk_e1Walk k pm qm, fun h hh => by
        unfold e1Walk at hh
        by_cases h0 : pm = 0
        · simp [h0] at hh
        · simp only [h0, dite_false, List.mem_singleton] at hh; subst hh; exact ⟨h0, rfl⟩⟩
    · exact ⟨[], rfl, fun _ hh => by simp at hh⟩
  have hq_c_q4 : ∃ w, IsWalk (ladderGraph k pm qm) lvQC lvQ4 w ∧
      ∀ h ∈ w, ∃ hqm, h.1 = LE.e2 hqm := by
    unfold lvQC
    split_ifs with h1
    · exact ⟨e2Walk k pm qm, isWalk_e2Walk k pm qm, fun h hh => by
        unfold e2Walk at hh
        by_cases h0 : qm = 0
        · simp [h0] at hh
        · simp only [h0, dite_false, List.mem_singleton] at hh; subst hh; exact ⟨h0, rfl⟩⟩
    · exact ⟨[], rfl, fun _ hh => by simp at hh⟩
  have hcFull : IsWalk (ladderGraph k pm qm) lvPC lvQC (cPrefix k pm qm (k + 1) (le_refl _)) := by
    have := isWalk_cPrefix k pm qm (k + 1) (le_refl _)
    have he : cEndV k pm qm (k + 1) (le_refl _) = lvQC := by
      have h0 : k + 1 ≠ 0 := by omega
      simp [cEndV, h0]
    rwa [he] at this
  have hdFull : IsWalk (ladderGraph k pm qm) lvP2 lvQ4 (dPrefix k pm qm (k + 1) (le_refl _)) := by
    have := isWalk_dPrefix k pm qm (k + 1) (le_refl _)
    have he : dEndV k pm qm (k + 1) (le_refl _) = lvQ4 := by
      have h0 : k + 1 ≠ 0 := by omega
      simp [dEndV, h0]
    rwa [he] at this
  -- Only need bypass for (e, true), since revWalk of bypass works for (e, false)
  have htrue : ∀ e : LE k pm qm,
      ∃ p, IsWalk (ladderGraph k pm qm) ((ladderGraph k pm qm).src (e, true))
        ((ladderGraph k pm qm).tgt (e, true)) p ∧
        (e, true) ∉ p ∧ (e, false) ∉ p := by
    intro e
    cases e with
    | a =>
      have htgt_a : (ladderGraph k pm qm).tgt (LE.a, true) = .q3 := rfl
      rw [htgt_a]
      refine ⟨e1Walk k pm qm ++ dPrefix k pm qm (k + 1) (le_refl _) ++
          revWalk _ (e2Walk k pm qm),
        isWalk_append (isWalk_append (isWalk_e1Walk k pm qm) hdFull)
          (isWalk_revWalk (isWalk_e2Walk k pm qm)), ?_, ?_⟩
      · intro hm
        simp only [List.mem_append] at hm
        rcases hm with (h1 | h2) | h3
        · unfold e1Walk at h1; split_ifs at h1 <;> simp at h1
        · rcases mem_dPrefix h2 with ⟨_, _, h2'⟩; cases h2'
        · unfold e2Walk at h3; split_ifs at h3 <;> simp [revWalk] at h3
      · intro hm
        simp only [List.mem_append] at hm
        rcases hm with (h1 | h2) | h3
        · unfold e1Walk at h1; split_ifs at h1 <;> simp at h1
        · rcases mem_dPrefix h2 with ⟨_, _, h2'⟩; cases h2'
        · unfold e2Walk at h3; split_ifs at h3 <;> simp [revWalk] at h3
    | b =>
      -- lvPB -> p1 -a-> q3 -> lvQB using only e1, a, e2
      have hpb : ∃ w, IsWalk (ladderGraph k pm qm) lvPB .p1 w ∧
          ∀ h ∈ w, h.1 ≠ LE.b := by
        unfold lvPB
        split_ifs
        · exact ⟨[], rfl, fun _ hh => by simp at hh⟩
        · exact ⟨revWalk _ (e1Walk k pm qm), isWalk_revWalk (isWalk_e1Walk k pm qm), fun h hh => by
            unfold e1Walk at hh
            by_cases h0 : pm = 0
            · simp [h0, revWalk] at hh
            · simp [h0, revWalk] at hh; subst hh; simp⟩
      have hqb : ∃ w, IsWalk (ladderGraph k pm qm) .q3 lvQB w ∧
          ∀ h ∈ w, h.1 ≠ LE.b := by
        unfold lvQB
        split_ifs
        · exact ⟨[], rfl, fun _ hh => by simp at hh⟩
        · exact ⟨e2Walk k pm qm, isWalk_e2Walk k pm qm, fun h hh => by
            unfold e2Walk at hh
            by_cases h0 : qm = 0
            · simp [h0] at hh
            · simp [h0] at hh; subst hh; simp⟩
      rcases hpb with ⟨wp, hwp, hnp⟩
      rcases hqb with ⟨wq, hwq, hnq⟩
      refine ⟨wp ++ [(LE.a, true)] ++ wq,
        isWalk_append (isWalk_append hwp ⟨rfl, rfl⟩) hwq, ?_, ?_⟩
      · intro hm; simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with (h1 | h2) | h3
        · exact hnp _ h1 rfl
        · cases h2
        · exact hnq _ h3 rfl
      · intro hm; simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with (h1 | h2) | h3
        · exact hnp _ h1 rfl
        · cases h2
        · exact hnq _ h3 rfl
    | e1 hpm =>
      have htgt_e1 : (ladderGraph k pm qm).tgt (LE.e1 hpm, true) = .p2 hpm := rfl
      rw [htgt_e1]
      have hp2eq : (lvP2 : LV k pm qm) = .p2 hpm := by simp [lvP2, hpm]
      refine ⟨[(LE.a, true)] ++ e2Walk k pm qm ++
          revWalk _ (dPrefix k pm qm (k + 1) (le_refl _)),
        isWalk_append (isWalk_append ⟨rfl, rfl⟩ (isWalk_e2Walk k pm qm))
          (hp2eq ▸ isWalk_revWalk hdFull), ?_, ?_⟩
      · intro hm; simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with (h1 | h2) | h3
        · cases h1
        · unfold e2Walk at h2; split_ifs at h2 <;> simp at h2
        · simp only [revWalk, List.mem_reverse, List.mem_map] at h3
          rcases h3 with ⟨x, hx, hxe⟩
          rcases mem_dPrefix hx with ⟨_, _, rfl⟩
          simp [ladderGraph] at hxe
      · intro hm; simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with (h1 | h2) | h3
        · cases h1
        · unfold e2Walk at h2; split_ifs at h2 <;> simp at h2
        · simp only [revWalk, List.mem_reverse, List.mem_map] at h3
          rcases h3 with ⟨x, hx, hxe⟩
          rcases mem_dPrefix hx with ⟨_, _, rfl⟩
          simp [ladderGraph] at hxe
    | e2 hqm =>
      have htgt_e2 : (ladderGraph k pm qm).tgt (LE.e2 hqm, true) = .q4 hqm := rfl
      rw [htgt_e2]
      have hq4eq : (lvQ4 : LV k pm qm) = .q4 hqm := by simp [lvQ4, hqm]
      refine ⟨[(LE.a, false)] ++ e1Walk k pm qm ++ dPrefix k pm qm (k + 1) (le_refl _),
        isWalk_append (isWalk_append ⟨rfl, rfl⟩ (isWalk_e1Walk k pm qm)) (hq4eq ▸ hdFull), ?_, ?_⟩
      · intro hm; simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with (h1 | h2) | h3
        · cases h1
        · unfold e1Walk at h2; split_ifs at h2 <;> simp at h2
        · rcases mem_dPrefix h3 with ⟨_, _, h3'⟩; cases h3'
      · intro hm; simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with (h1 | h2) | h3
        · cases h1
        · unfold e1Walk at h2; split_ifs at h2 <;> simp at h2
        · rcases mem_dPrefix h3 with ⟨_, _, h3'⟩; cases h3'
    | c j =>
      -- src (c j, true) = cEndV j; tgt (c j, true) = cEndV (j + 1)
      have hsrc : (ladderGraph k pm qm).src (LE.c j, true) = cEndV k pm qm j.1 (by omega) := by
        simp only [ladderGraph, ladderSrc, cEndV]
        by_cases hj0 : j.1 = 0
        · simp [hj0]
        · have hjk : j.1 ≠ k + 1 := by omega
          simp [hj0, hjk]
      have htgt : (ladderGraph k pm qm).tgt (LE.c j, true) =
          cEndV k pm qm (k + 1 - (k - j.1)) (by omega) := by
        simp only [SerreGraph.tgt, ladderGraph, Bool.not_true, ladderSrc, cEndV]
        by_cases hjk : j.1 = k
        · simp [hjk]
        · have h1 : k + 1 - (k - j.1) ≠ 0 := by omega
          have h2 : k + 1 - (k - j.1) ≠ k + 1 := by omega
          simp only [hjk, h1, h2, dite_false]
          congr 1; apply Fin.ext; dsimp; omega
      rcases hp_c_p2 with ⟨we1, hwe1, hne1⟩
      rcases hq_c_q4 with ⟨we2, hwe2, hne2⟩
      set p := revWalk _ (cPrefix k pm qm j.1 (by omega)) ++ we1 ++
          dPrefix k pm qm (k + 1) (le_refl _) ++ revWalk _ we2 ++
          revWalk _ (cSuffix k pm qm (k - j.1) (by omega))
      refine ⟨p, ?_, ?_, ?_⟩
      · rw [hsrc, htgt]
        exact isWalk_append (isWalk_append (isWalk_append
          (isWalk_append (isWalk_revWalk (isWalk_cPrefix k pm qm j.1 (by omega))) hwe1)
          hdFull) (isWalk_revWalk hwe2))
          (isWalk_revWalk (isWalk_cSuffix k pm qm (k - j.1) (by omega)))
      · intro hm
        simp only [p, List.mem_append] at hm
        rcases hm with (((h1 | h2) | h3) | h4) | h5
        · simp only [revWalk, List.mem_reverse, List.mem_map] at h1
          rcases h1 with ⟨x, hx, hxe⟩; rcases mem_cPrefix hx with ⟨_, _, rfl⟩
          simp [ladderGraph] at hxe
        · rcases hne1 _ h2 with ⟨_, h⟩; cases h
        · rcases mem_dPrefix h3 with ⟨_, _, h⟩; cases h
        · simp only [revWalk, List.mem_reverse, List.mem_map] at h4
          rcases h4 with ⟨x, hx, hxe⟩; rcases hne2 x hx with ⟨_, h⟩
          have : x.1 = LE.c j := by simpa [ladderGraph] using congrArg Prod.fst hxe
          rw [h] at this; cases this
        · simp only [revWalk, List.mem_reverse, List.mem_map] at h5
          rcases h5 with ⟨x, hx, hxe⟩; rcases mem_cSuffix hx with ⟨_, _, rfl⟩
          simp [ladderGraph] at hxe
      · intro hm
        simp only [p, List.mem_append] at hm
        rcases hm with (((h1 | h2) | h3) | h4) | h5
        · simp only [revWalk, List.mem_reverse, List.mem_map] at h1
          rcases h1 with ⟨x, hx, hxe⟩; rcases mem_cPrefix hx with ⟨j', hj', rfl⟩
          have : j' = j := by simpa [ladderGraph] using hxe
          omega
        · rcases hne1 _ h2 with ⟨_, h⟩; cases h
        · rcases mem_dPrefix h3 with ⟨_, _, h⟩; cases h
        · simp only [revWalk, List.mem_reverse, List.mem_map] at h4
          rcases h4 with ⟨x, hx, hxe⟩; rcases hne2 x hx with ⟨_, h⟩
          have : x.1 = LE.c j := by simpa [ladderGraph] using congrArg Prod.fst hxe
          rw [h] at this; cases this
        · simp only [revWalk, List.mem_reverse, List.mem_map] at h5
          rcases h5 with ⟨x, hx, hxe⟩; rcases mem_cSuffix hx with ⟨j', hj', rfl⟩
          have : j' = j := by simpa [ladderGraph] using hxe
          omega
    | d j =>
      have hsrc : (ladderGraph k pm qm).src (LE.d j, true) = dEndV k pm qm j.1 (by omega) := by
        simp only [ladderGraph, ladderSrc, dEndV]
        by_cases hj0 : j.1 = 0
        · simp [hj0]
        · have hjk : j.1 ≠ k + 1 := by omega
          simp [hj0, hjk]
      have htgt : (ladderGraph k pm qm).tgt (LE.d j, true) =
          dEndV k pm qm (k + 1 - (k - j.1)) (by omega) := by
        simp only [SerreGraph.tgt, ladderGraph, Bool.not_true, ladderSrc, dEndV]
        by_cases hjk : j.1 = k
        · simp [hjk]
        · have h1 : k + 1 - (k - j.1) ≠ 0 := by omega
          have h2 : k + 1 - (k - j.1) ≠ k + 1 := by omega
          simp only [hjk, h1, h2, dite_false]
          congr 1; apply Fin.ext; dsimp; omega
      rcases hp_c_p2 with ⟨we1, hwe1, hne1⟩
      rcases hq_c_q4 with ⟨we2, hwe2, hne2⟩
      set p := revWalk _ (dPrefix k pm qm j.1 (by omega)) ++ revWalk _ we1 ++
          cPrefix k pm qm (k + 1) (le_refl _) ++ we2 ++
          revWalk _ (dSuffix k pm qm (k - j.1) (by omega))
      refine ⟨p, ?_, ?_, ?_⟩
      · rw [hsrc, htgt]
        exact isWalk_append (isWalk_append (isWalk_append
          (isWalk_append (isWalk_revWalk (isWalk_dPrefix k pm qm j.1 (by omega)))
            (isWalk_revWalk hwe1))
          hcFull) hwe2) (isWalk_revWalk (isWalk_dSuffix k pm qm (k - j.1) (by omega)))
      · intro hm
        simp only [p, List.mem_append] at hm
        rcases hm with (((h1 | h2) | h3) | h4) | h5
        · simp only [revWalk, List.mem_reverse, List.mem_map] at h1
          rcases h1 with ⟨x, hx, hxe⟩; rcases mem_dPrefix hx with ⟨_, _, rfl⟩
          simp [ladderGraph] at hxe
        · simp only [revWalk, List.mem_reverse, List.mem_map] at h2
          rcases h2 with ⟨x, hx, hxe⟩; rcases hne1 x hx with ⟨_, h⟩
          have : x.1 = LE.d j := by simpa [ladderGraph] using congrArg Prod.fst hxe
          rw [h] at this; cases this
        · rcases mem_cPrefix h3 with ⟨_, _, h⟩; cases h
        · rcases hne2 _ h4 with ⟨_, h⟩; cases h
        · simp only [revWalk, List.mem_reverse, List.mem_map] at h5
          rcases h5 with ⟨x, hx, hxe⟩; rcases mem_dSuffix hx with ⟨_, _, rfl⟩
          simp [ladderGraph] at hxe
      · intro hm
        simp only [p, List.mem_append] at hm
        rcases hm with (((h1 | h2) | h3) | h4) | h5
        · simp only [revWalk, List.mem_reverse, List.mem_map] at h1
          rcases h1 with ⟨x, hx, hxe⟩; rcases mem_dPrefix hx with ⟨j', hj', rfl⟩
          have : j' = j := by simpa [ladderGraph] using hxe
          omega
        · simp only [revWalk, List.mem_reverse, List.mem_map] at h2
          rcases h2 with ⟨x, hx, hxe⟩; rcases hne1 x hx with ⟨_, h⟩
          have : x.1 = LE.d j := by simpa [ladderGraph] using congrArg Prod.fst hxe
          rw [h] at this; cases this
        · rcases mem_cPrefix h3 with ⟨_, _, h⟩; cases h
        · rcases hne2 _ h4 with ⟨_, h⟩; cases h
        · simp only [revWalk, List.mem_reverse, List.mem_map] at h5
          rcases h5 with ⟨x, hx, hxe⟩; rcases mem_dSuffix hx with ⟨j', hj', rfl⟩
          have : j' = j := by simpa [ladderGraph] using hxe
          omega
    | r j =>
      -- u j -> p1 -> w j via treePaths (uses zero r edges!)
      refine ⟨revWalk _ (ladderTreePath k pm qm (.u j)) ++ ladderTreePath k pm qm (.w j),
        isWalk_append (isWalk_revWalk (isWalk_ladderTreePath k pm qm (.u j)))
          (isWalk_ladderTreePath k pm qm (.w j)), ?_, ?_⟩
      · intro hm
        simp only [List.mem_append] at hm
        rcases hm with h1 | h2
        · simp only [revWalk, List.mem_reverse, List.mem_map] at h1
          rcases h1 with ⟨⟨xe, xb⟩, hx, hxe⟩
          have ht := mem_ladderTreeSet.mp (ladderTreePath_mem k pm qm (.u j) (xe, xb) hx)
          have hxe1 : xe = LE.r j := by simpa [ladderGraph] using congrArg Prod.fst hxe
          subst hxe1
          simp [isLadderTreeEdge] at ht
        · have ht := mem_ladderTreeSet.mp (ladderTreePath_mem k pm qm (.w j) _ h2)
          simp [isLadderTreeEdge] at ht
      · intro hm
        simp only [List.mem_append] at hm
        rcases hm with h1 | h2
        · simp only [revWalk, List.mem_reverse, List.mem_map] at h1
          rcases h1 with ⟨⟨xe, xb⟩, hx, hxe⟩
          have ht := mem_ladderTreeSet.mp (ladderTreePath_mem k pm qm (.u j) (xe, xb) hx)
          have hxe1 : xe = LE.r j := by simpa [ladderGraph] using congrArg Prod.fst hxe
          subst hxe1
          simp [isLadderTreeEdge] at ht
        · have ht := mem_ladderTreeSet.mp (ladderTreePath_mem k pm qm (.w j) _ h2)
          simp [isLadderTreeEdge] at ht
  intro ⟨e, b⟩
  rcases htrue e with ⟨p, hp, h1, h2⟩
  cases b
  · refine ⟨revWalk _ p, isWalk_revWalk hp, ?_, ?_⟩
    · intro hm; simp only [revWalk, List.mem_reverse, List.mem_map] at hm
      rcases hm with ⟨⟨x, xb⟩, hx, hxe⟩
      simp [ladderGraph] at hxe
      rcases hxe with ⟨rfl, rfl⟩
      exact h1 hx
    · intro hm; simp only [revWalk, List.mem_reverse, List.mem_map] at hm
      rcases hm with ⟨⟨x, xb⟩, hx, hxe⟩
      simp [ladderGraph] at hxe
      rcases hxe with ⟨rfl, rfl⟩
      exact h2 hx
  · exact ⟨p, hp, h1, h2⟩

private lemma ladder_minDeg (k : ℕ) (pm qm : Fin 3) (v : LV k pm qm) :
    3 ≤ (ladderGraph k pm qm).degree v := by
  cases v with
  | p1 =>
    fin_cases pm
    · exact three_le_degree_of_distinct _ _ (LE.a, true) (LE.b, true) (LE.d ⟨0, by omega⟩, true)
        rfl (by simp [ladderGraph, ladderSrc, lvPB, lvP2])
        (by simp [ladderGraph, ladderSrc, lvP2]) (by simp) (by simp) (by simp)
    · exact three_le_degree_of_distinct _ _ (LE.a, true) (LE.b, true) (LE.e1 (by decide), true)
        rfl (by simp [ladderGraph, ladderSrc, lvPB]) rfl (by simp) (by simp) (by simp)
    · exact three_le_degree_of_distinct _ _ (LE.a, true) (LE.c ⟨0, by omega⟩, true)
        (LE.e1 (by decide), true) rfl (by simp [ladderGraph, ladderSrc, lvPC]) rfl
        (by simp) (by simp) (by simp)
  | p2 hpm =>
    fin_cases pm
    · exact absurd rfl hpm
    · exact three_le_degree_of_distinct _ _ (LE.c ⟨0, by omega⟩, true)
        (LE.d ⟨0, by omega⟩, true) (LE.e1 hpm, false)
        (by simp [ladderGraph, ladderSrc, lvPC, lvP2])
        (by simp [ladderGraph, ladderSrc, lvP2]) rfl (by simp) (by simp) (by simp)
    · exact three_le_degree_of_distinct _ _ (LE.b, true) (LE.d ⟨0, by omega⟩, true)
        (LE.e1 hpm, false) (by simp [ladderGraph, ladderSrc, lvPB, lvP2])
        (by simp [ladderGraph, ladderSrc, lvP2]) rfl (by simp) (by simp) (by simp)
  | q3 =>
    fin_cases qm
    · exact three_le_degree_of_distinct _ _ (LE.a, false) (LE.b, false)
        (LE.d ⟨k, by omega⟩, false) rfl (by simp [ladderGraph, ladderSrc, lvQB, lvQ4])
        (by simp [ladderGraph, ladderSrc, lvQ4]) (by simp) (by simp) (by simp)
    · exact three_le_degree_of_distinct _ _ (LE.a, false) (LE.c ⟨k, by omega⟩, false)
        (LE.e2 (by decide), true) rfl (by simp [ladderGraph, ladderSrc, lvQC]) rfl
        (by simp) (by simp) (by simp)
    · exact three_le_degree_of_distinct _ _ (LE.a, false) (LE.b, false)
        (LE.e2 (by decide), true) rfl (by simp [ladderGraph, ladderSrc, lvQB]) rfl
        (by simp) (by simp) (by simp)
  | q4 hqm =>
    fin_cases qm
    · exact absurd rfl hqm
    · exact three_le_degree_of_distinct _ _ (LE.b, false) (LE.d ⟨k, by omega⟩, false)
        (LE.e2 hqm, false) (by simp [ladderGraph, ladderSrc, lvQB, lvQ4])
        (by simp [ladderGraph, ladderSrc, lvQ4]) rfl (by simp) (by simp) (by simp)
    · exact three_le_degree_of_distinct _ _ (LE.c ⟨k, by omega⟩, false)
        (LE.d ⟨k, by omega⟩, false) (LE.e2 hqm, false)
        (by simp [ladderGraph, ladderSrc, lvQC, lvQ4])
        (by simp [ladderGraph, ladderSrc, lvQ4]) rfl (by simp) (by simp) (by simp)
  | u j =>
    have hjne : j.1 ≠ k := by omega
    have hjp0 : j.1 + 1 ≠ 0 := by omega
    exact three_le_degree_of_distinct _ _ (LE.c ⟨j.1, by omega⟩, false)
      (LE.c ⟨j.1 + 1, by omega⟩, true) (LE.r j, true)
      (by simp [ladderGraph, ladderSrc, hjne])
      (by simp [ladderGraph, ladderSrc, hjp0])
      rfl (by simp) (by simp) (by simp)
  | w j =>
    have hjne : j.1 ≠ k := by omega
    have hjp0 : j.1 + 1 ≠ 0 := by omega
    exact three_le_degree_of_distinct _ _ (LE.d ⟨j.1, by omega⟩, false)
      (LE.d ⟨j.1 + 1, by omega⟩, true) (LE.r j, false)
      (by simp [ladderGraph, ladderSrc, hjne])
      (by simp [ladderGraph, ladderSrc, hjp0])
      rfl (by simp) (by simp) (by simp)

private def ladderGenLoop (k : ℕ) (pm qm : Fin 3) (i : Fin (k + 3)) : List (LH k pm qm) :=
  ladderTreePath k pm qm ((ladderGraph k pm qm).src (ladderGenEdge k pm qm i)) ++
    [ladderGenEdge k pm qm i] ++
    revWalk (ladderGraph k pm qm)
      (ladderTreePath k pm qm ((ladderGraph k pm qm).tgt (ladderGenEdge k pm qm i)))

private def ladderPhi (k : ℕ) (pm qm : Fin 3) (x : FreeGroup (Fin (k + 3))) : List (LH k pm qm) :=
  evalFreeWord (ladderGraph k pm qm) (ladderGenLoop k pm qm) x.toWord

private lemma ladder_marking_props (k : ℕ) (pm qm : Fin 3) :
    (∀ x, IsWalk (ladderGraph k pm qm) .p1 .p1 (ladderPhi k pm qm x)) ∧
    (∀ x y, WalkEquiv (ladderGraph k pm qm) (ladderPhi k pm qm (x * y))
      (ladderPhi k pm qm x ++ ladderPhi k pm qm y)) ∧
    (∀ x, WalkEquiv (ladderGraph k pm qm) (ladderPhi k pm qm x) [] → x = 1) ∧
    (∀ w, IsWalk (ladderGraph k pm qm) .p1 .p1 w →
      ∃ x, WalkEquiv (ladderGraph k pm qm) (ladderPhi k pm qm x) w) ∧
    (∀ i, ladderPhi k pm qm (FreeGroup.of i) = ladderGenLoop k pm qm i) := by
  refine markingOfSpanningTree (G := ladderGraph k pm qm) (v₀ := .p1)
    (ladderTreeSet k pm qm) (ladderTreePath k pm qm) (ladderGenEdge k pm qm)
    (ladderExtractStep k pm qm) rfl (isWalk_ladderTreePath k pm qm)
    (ladderTreePath_mem k pm qm) (ladderTree_step k pm qm) ?_ ?_ ?_ ?_
  · intro ⟨e, b⟩ hh
    simp only [ladderTreeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hh
    cases e with
    | a => rfl
    | e1 _ => rfl
    | e2 _ => rfl
    | b => simp [isLadderTreeEdge] at hh
    | r _ => simp [isLadderTreeEdge] at hh
    | c j =>
      have hjk : j.1 < k := by simpa [isLadderTreeEdge] using hh
      cases b <;> simp [ladderExtractStep, show j.1 ≠ k by omega]
    | d j =>
      have hjk : j.1 < k := by simpa [isLadderTreeEdge] using hh
      cases b <;> simp [ladderExtractStep, show j.1 ≠ k by omega]
  · intro i
    by_cases h0 : i.1 = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hi]
      simp [ladderGenEdge, ladderExtractStep]
    · by_cases h1 : i.1 = 1
      · have hi : i = ⟨1, by omega⟩ := Fin.ext h1; rw [hi]
        simp [ladderGenEdge, ladderExtractStep]
      · by_cases h2 : i.1 = 2
        · have hi : i = ⟨2, by omega⟩ := Fin.ext h2; rw [hi]
          simp [ladderGenEdge, ladderExtractStep]
        · unfold ladderGenEdge
          simp only [h0, h1, h2, dite_false, ladderExtractStep]
          congr 1; apply Fin.ext; dsimp; omega
  · intro ⟨e, b⟩
    cases e <;> cases b <;> simp [ladderGraph, ladderExtractStep] <;> split_ifs <;> simp
  · intro ⟨e, b⟩
    cases e with
    | a => exact Or.inl (mem_ladderTreeSet.mpr rfl)
    | e1 _ => exact Or.inl (mem_ladderTreeSet.mpr rfl)
    | e2 _ => exact Or.inl (mem_ladderTreeSet.mpr rfl)
    | b =>
      right; refine ⟨⟨0, by omega⟩, ?_⟩
      cases b
      · exact Or.inl (by simp [ladderGenEdge])
      · exact Or.inr (by simp [ladderGenEdge, ladderGraph])
    | c j =>
      by_cases hjk : j.1 < k
      · exact Or.inl (mem_ladderTreeSet.mpr (by simp [isLadderTreeEdge, hjk]))
      · right; refine ⟨⟨1, by omega⟩, ?_⟩
        cases b
        · left; simp [ladderGenEdge, Fin.ext_iff]; omega
        · right; simp [ladderGenEdge, ladderGraph, Fin.ext_iff]; omega
    | d j =>
      by_cases hjk : j.1 < k
      · exact Or.inl (mem_ladderTreeSet.mpr (by simp [isLadderTreeEdge, hjk]))
      · right; refine ⟨⟨2, by omega⟩, ?_⟩
        cases b
        · left; simp [ladderGenEdge, Fin.ext_iff]; omega
        · right; simp [ladderGenEdge, ladderGraph, Fin.ext_iff]; omega
    | r j =>
      right; refine ⟨⟨j.1 + 3, by omega⟩, ?_⟩
      cases b
      · exact Or.inr (by simp [ladderGenEdge, ladderGraph])
      · exact Or.inl (by simp [ladderGenEdge])

private abbrev ladderMarked (k : ℕ) (pm qm : Fin 3) : MarkedGraph (k + 3) where
  G := ladderGraph k pm qm
  v₀ := .p1
  connected := ladder_connected k pm qm
  noSep := ladder_noSep k pm qm
  minDeg := ladder_minDeg k pm qm
  φ := ladderPhi k pm qm
  φ_walk := (ladder_marking_props k pm qm).1
  φ_mul := (ladder_marking_props k pm qm).2.1
  φ_inj := (ladder_marking_props k pm qm).2.2.1
  φ_surj := (ladder_marking_props k pm qm).2.2.2.1

private lemma ladder_extract_eq {k : ℕ} {pm qm : Fin 3} {w : List (LH k pm qm)}
    (hw : IsWalk (ladderGraph k pm qm) .p1 .p1 w) (x : FreeGroup (Fin (k + 3)))
    (hex : (w.map (ladderExtractStep k pm qm)).prod = x) :
    WalkEquiv (ladderGraph k pm qm) w (ladderPhi k pm qm x) := by
  rcases (ladder_marking_props k pm qm).2.2.2.1 w hw with ⟨y, hy⟩
  have hex_inv : ∀ {w₁ w₂}, WalkEquiv (ladderGraph k pm qm) w₁ w₂ →
      (w₁.map (ladderExtractStep k pm qm)).prod = (w₂.map (ladderExtractStep k pm qm)).prod := by
    intro w₁ w₂ hwe
    induction hwe with
    | rel _ _ hr =>
      rcases hr with ⟨p, q, h, rfl, rfl⟩
      have hrev : ladderExtractStep k pm qm ((ladderGraph k pm qm).rev h) =
          (ladderExtractStep k pm qm h)⁻¹ := by
        rcases h with ⟨e, b⟩
        cases e <;> cases b <;> simp [ladderGraph, ladderExtractStep] <;> split_ifs <;> simp
      simp [hrev]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hex_gen : ∀ i, ((ladderGenLoop k pm qm i).map (ladderExtractStep k pm qm)).prod =
      FreeGroup.of i := by
    intro i
    have htp : ∀ v, ((ladderTreePath k pm qm v).map (ladderExtractStep k pm qm)).prod = 1 := by
      intro v
      have : (ladderTreePath k pm qm v).map (ladderExtractStep k pm qm) =
          List.replicate (ladderTreePath k pm qm v).length 1 := by
        apply List.ext_getElem
        · simp
        · intro idx hi1 hi2
          simp only [List.getElem_map, List.getElem_replicate]
          have hmem : (ladderTreePath k pm qm v)[idx]'(by simpa using hi1) ∈
              ladderTreePath k pm qm v := List.getElem_mem _
          have hm := ladderTreePath_mem k pm qm v _ hmem
          simp only [ladderTreeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hm
          cases he : (ladderTreePath k pm qm v)[idx]'(by simpa using hi1) with
          | mk e b =>
            rw [he] at hm
            cases e with
            | a => rfl
            | e1 _ => rfl
            | e2 _ => rfl
            | b => simp [isLadderTreeEdge] at hm
            | r _ => simp [isLadderTreeEdge] at hm
            | c j =>
              have hjk : j.1 < k := by simpa [isLadderTreeEdge] using hm
              cases b <;> simp [ladderExtractStep, show j.1 ≠ k by omega]
            | d j =>
              have hjk : j.1 < k := by simpa [isLadderTreeEdge] using hm
              cases b <;> simp [ladderExtractStep, show j.1 ≠ k by omega]
      simp [this]
    have hrev_p : ∀ v, ((revWalk (ladderGraph k pm qm) (ladderTreePath k pm qm v)).map
        (ladderExtractStep k pm qm)).prod = 1 := by
      intro v
      have := hex_inv (walkEquiv_append_revWalk (ladderGraph k pm qm) (ladderTreePath k pm qm v))
      simp [htp v] at this
      exact this
    simp only [ladderGenLoop, List.map_append, List.prod_append, htp, hrev_p, one_mul, mul_one,
      List.map_singleton, List.prod_singleton]
    by_cases h0 : i.1 = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hi]
      simp [ladderGenEdge, ladderExtractStep]
    · by_cases h1 : i.1 = 1
      · have hi : i = ⟨1, by omega⟩ := Fin.ext h1; rw [hi]
        simp [ladderGenEdge, ladderExtractStep]
      · by_cases h2 : i.1 = 2
        · have hi : i = ⟨2, by omega⟩ := Fin.ext h2; rw [hi]
          simp [ladderGenEdge, ladderExtractStep]
        · unfold ladderGenEdge
          simp only [h0, h1, h2, dite_false, ladderExtractStep]
          congr 1; apply Fin.ext; dsimp; omega
  have hex_phi : ∀ z, ((ladderPhi k pm qm z).map (ladderExtractStep k pm qm)).prod = z := by
    intro z
    have hev : ∀ L, ((evalFreeWord (ladderGraph k pm qm) (ladderGenLoop k pm qm) L).map
        (ladderExtractStep k pm qm)).prod = FreeGroup.mk L := by
      intro L
      induction L with
      | nil => rfl
      | cons p t ih =>
        rcases p with ⟨i, b⟩
        have : evalFreeWord (ladderGraph k pm qm) (ladderGenLoop k pm qm) ((i, b) :: t) =
            (if b then ladderGenLoop k pm qm i else
              revWalk (ladderGraph k pm qm) (ladderGenLoop k pm qm i)) ++
            evalFreeWord (ladderGraph k pm qm) (ladderGenLoop k pm qm) t := rfl
        rw [this, List.map_append, List.prod_append, ih]
        have hhd : ((if b then ladderGenLoop k pm qm i else
            revWalk (ladderGraph k pm qm) (ladderGenLoop k pm qm i)).map
            (ladderExtractStep k pm qm)).prod = FreeGroup.mk [(i, b)] := by
          cases b
          · simp only [Bool.false_eq_true, ite_false]
            have h1 := hex_inv (walkEquiv_append_revWalk (ladderGraph k pm qm)
              (ladderGenLoop k pm qm i))
            simp only [List.map_append, List.prod_append, hex_gen i, List.map_nil,
              List.prod_nil] at h1
            have h2 := eq_inv_of_mul_eq_one_right h1
            rw [h2]; rfl
          · simp only [ite_true, hex_gen i]; rfl
        rw [hhd]
        exact FreeGroup.mul_mk
    rw [ladderPhi, hev, FreeGroup.mk_toWord]
  have hyx : y = x := by
    rw [← hex_phi y, hex_inv hy, hex]
  rw [← hyx]
  exact walkEquiv_symm hy

-- Forest collapse in P-direction: (pm, qm) -> (0, qm) for pm ≠ 0

private lemma ladderCollapseP (k : ℕ) (pm qm : Fin 3) (hpm : pm ≠ 0) :
    IsForestCollapse (ladderMarked k pm qm) (ladderMarked k 0 qm) := by
  letI := (ladderGraph k pm qm).decEqH
  let F : Finset (LH k pm qm) := {(LE.e1 hpm, true), (LE.e1 hpm, false)}
  let fV : LV k pm qm → LV k 0 qm := fun
    | .p1 => .p1
    | .p2 _ => .p1
    | .q3 => .q3
    | .q4 h => .q4 h
    | .u j => .u j
    | .w j => .w j
  let fH : LH k pm qm → LH k 0 qm := fun
    | (.a, b) => (.a, b)
    | (.b, b) => (.b, b)
    | (.c j, b) => (.c j, b)
    | (.d j, b) => (.d j, b)
    | (.r j, b) => (.r j, b)
    | (.e2 h, b) => (.e2 h, b)
    | (.e1 _, _) => (.a, true)
  refine ⟨F, fV, fH, [], ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · exact isForest_single_nonloop (G := ladderGraph k pm qm) (LE.e1 hpm, true)
      (by simp [ladderGraph, SerreGraph.tgt, ladderSrc])
  · intro v
    cases v with
    | p1 => exact ⟨.p1, rfl⟩
    | p2 h => exact absurd rfl h
    | q3 => exact ⟨.q3, rfl⟩
    | q4 h => exact ⟨.q4 h, rfl⟩
    | u j => exact ⟨.u j, rfl⟩
    | w j => exact ⟨.w j, rfl⟩
  · intro u v
    constructor
    · intro huv
      cases u <;> cases v <;> simp [fV] at huv
      · exact ⟨[], rfl, fun _ h => by simp at h⟩
      · exact ⟨[(LE.e1 hpm, true)], ⟨rfl, by simp [IsWalk, SerreGraph.tgt, ladderGraph, ladderSrc]⟩,
          fun _ hh => by simp [F] at hh ⊢; exact Or.inl hh⟩
      · exact ⟨[(LE.e1 hpm, false)],
          ⟨rfl, by simp [IsWalk, SerreGraph.tgt, ladderGraph, ladderSrc]⟩,
          fun _ hh => by simp [F] at hh ⊢; exact Or.inr hh⟩
      · exact ⟨[], rfl, fun _ h => by simp at h⟩
      · exact ⟨[], rfl, fun _ h => by simp at h⟩
      · exact ⟨[], rfl, fun _ h => by simp at h⟩
      · subst huv; exact ⟨[], rfl, fun _ h => by simp at h⟩
      · subst huv; exact ⟨[], rfl, fun _ h => by simp at h⟩
    · rintro ⟨w, hw, hwF⟩
      induction w generalizing u with
      | nil => exact congrArg fV hw
      | cons h t ih =>
        have hstep : fV u = fV ((ladderGraph k pm qm).tgt h) := by
          have hm := hwF h (List.mem_cons_self ..)
          simp only [F, Finset.mem_insert, Finset.mem_singleton] at hm
          rw [← hw.1]
          rcases hm with rfl | rfl <;> rfl
        exact hstep.trans (ih ((ladderGraph k pm qm).tgt h) hw.2
          (fun x hx => hwF x (List.mem_cons_of_mem h hx)))
  · intro ⟨e₁, b₁⟩ ⟨e₂, b₂⟩ h₁ h₂ heq
    cases e₁ <;> cases e₂ <;> simp [fH, F] at h₁ h₂ heq <;> simp [heq]
  · intro ⟨e, b⟩
    cases e with
    | a => exact ⟨(.a, b), by simp [F], rfl⟩
    | b => exact ⟨(.b, b), by simp [F], rfl⟩
    | c j => exact ⟨(.c j, b), by simp [F], rfl⟩
    | d j => exact ⟨(.d j, b), by simp [F], rfl⟩
    | r j => exact ⟨(.r j, b), by simp [F], rfl⟩
    | e1 h => exact absurd rfl h
    | e2 h => exact ⟨(.e2 h, b), by simp [F], rfl⟩
  · intro ⟨e, b⟩ he
    cases e with
    | e1 _ => exfalso; cases b <;> simp [F] at he
    | a => cases b <;> rfl
    | b => cases b <;> simp [fH, ladderGraph, ladderSrc, lvPB, lvQB, lvP2, lvQ4, fV] <;>
        split_ifs <;> rfl
    | c j => cases b <;> simp [fH, ladderGraph, ladderSrc, lvPC, lvQC, lvP2, lvQ4, fV] <;>
        split_ifs <;> rfl
    | d j => cases b <;> simp [fH, ladderGraph, ladderSrc, lvP2, lvQ4, fV] <;>
        split_ifs <;> rfl
    | r j => cases b <;> rfl
    | e2 h => cases b <;> rfl
  · intro ⟨e, b⟩ he
    cases e with
    | e1 _ => exfalso; cases b <;> simp [F] at he
    | a => rfl
    | b => rfl
    | c _ => rfl
    | d _ => rfl
    | r _ => rfl
    | e2 _ => rfl
  · intro x
    simp only [List.nil_append, revWalk, List.map_nil, List.reverse_nil, List.append_nil]
    have hwalk : ∀ (u v : LV k pm qm) (w : List (LH k pm qm)),
        IsWalk (ladderGraph k pm qm) u v w →
        IsWalk (ladderGraph k 0 qm) (fV u) (fV v)
          ((w.filter (fun h => decide (h ∉ F))).map fH) := by
      intro u v w hw
      induction w generalizing u with
      | nil => exact congrArg fV hw
      | cons h t ih =>
        by_cases hF : h ∈ F
        · have hfu : fV u = fV ((ladderGraph k pm qm).tgt h) := by
            simp only [F, Finset.mem_insert, Finset.mem_singleton] at hF
            rw [← hw.1]
            rcases hF with rfl | rfl <;> rfl
          simp only [List.filter_cons, hF, not_true_eq_false, decide_false, Bool.false_eq_true,
            ite_false]
          rw [hfu]
          exact ih ((ladderGraph k pm qm).tgt h) hw.2
        · simp only [List.filter_cons, hF, not_false_eq_true, decide_true, ite_true, List.map_cons]
          have hsrc : (ladderGraph k 0 qm).src (fH h) = fV u := by
            rw [← hw.1]
            rcases h with ⟨e, b⟩
            cases e with
            | e1 _ => exfalso; cases b <;> simp [F] at hF
            | a => cases b <;> rfl
            | b => cases b <;> simp [fH, ladderGraph, ladderSrc, lvPB, lvQB, lvP2, lvQ4, fV] <;>
                split_ifs <;> rfl
            | c j => cases b <;> simp [fH, ladderGraph, ladderSrc, lvPC, lvQC, lvP2, lvQ4, fV] <;>
                split_ifs <;> rfl
            | d j => cases b <;> simp [fH, ladderGraph, ladderSrc, lvP2, lvQ4, fV] <;>
                split_ifs <;> rfl
            | r j => cases b <;> rfl
            | e2 _ => cases b <;> rfl
          have htgt : (ladderGraph k 0 qm).tgt (fH h) = fV ((ladderGraph k pm qm).tgt h) := by
            rcases h with ⟨e, b⟩
            cases e with
            | e1 _ => exfalso; cases b <;> simp [F] at hF
            | a => cases b <;> rfl
            | b => cases b <;> simp [fH, SerreGraph.tgt, ladderGraph, ladderSrc, lvPB, lvQB,
                lvP2, lvQ4, fV] <;> split_ifs <;> rfl
            | c j => cases b <;> simp [fH, SerreGraph.tgt, ladderGraph, ladderSrc, lvPC, lvQC,
                lvP2, lvQ4, fV] <;> split_ifs <;> rfl
            | d j => cases b <;> simp [fH, SerreGraph.tgt, ladderGraph, ladderSrc, lvP2, lvQ4,
                fV] <;> split_ifs <;> rfl
            | r j => cases b <;> rfl
            | e2 _ => cases b <;> rfl
          exact ⟨hsrc, htgt ▸ ih ((ladderGraph k pm qm).tgt h) hw.2⟩
    have hex_eq : ∀ w : List (LH k pm qm),
        (((w.filter (fun h => decide (h ∉ F))).map fH).map (ladderExtractStep k 0 qm)).prod =
        (w.map (ladderExtractStep k pm qm)).prod := by
      intro w
      induction w with
      | nil => rfl
      | cons h t ih =>
        by_cases hF : h ∈ F
        · simp only [List.filter_cons, hF, not_true_eq_false, decide_false, Bool.false_eq_true,
            ite_false, ih, List.map_cons, List.prod_cons]
          simp only [F, Finset.mem_insert, Finset.mem_singleton] at hF
          rcases hF with rfl | rfl <;> simp [ladderExtractStep]
        · simp only [List.filter_cons, hF, not_false_eq_true, decide_true, ite_true,
            List.map_cons, List.prod_cons, ih]
          congr 1
          rcases h with ⟨e, b⟩
          cases e with
          | e1 _ => exfalso; cases b <;> simp [F] at hF
          | a => cases b <;> rfl
          | b => cases b <;> rfl
          | c _ => cases b <;> rfl
          | d _ => cases b <;> rfl
          | r _ => cases b <;> rfl
          | e2 _ => cases b <;> rfl
    have hex_src : ((ladderPhi k pm qm x).map (ladderExtractStep k pm qm)).prod = x := by
      have h1 := ladder_extract_eq ((ladder_marking_props k pm qm).1 x)
        ((ladderPhi k pm qm x).map (ladderExtractStep k pm qm)).prod rfl
      -- Use φ_inj on x⁻¹ * ...
      have h2 := (ladder_marking_props k pm qm).2.1 x⁻¹
        ((ladderPhi k pm qm x).map (ladderExtractStep k pm qm)).prod
      have h3 : WalkEquiv (ladderGraph k pm qm)
          (ladderPhi k pm qm (x⁻¹ * ((ladderPhi k pm qm x).map (ladderExtractStep k pm qm)).prod))
          [] := by
        have hinv : WalkEquiv (ladderGraph k pm qm) (ladderPhi k pm qm x⁻¹)
            (revWalk (ladderGraph k pm qm) (ladderPhi k pm qm x)) := by
          have hm := (ladder_marking_props k pm qm).2.1 x x⁻¹
          rw [mul_inv_cancel] at hm
          have h1e : ladderPhi k pm qm 1 = [] := by simp [ladderPhi, evalFreeWord]
          rw [h1e] at hm
          have hL := walkEquiv_append_left (revWalk _ (ladderPhi k pm qm x)) (walkEquiv_symm hm)
          have hLL := walkEquiv_append_right (ladderPhi k pm qm x⁻¹)
            (walkEquiv_revWalk_append (ladderGraph k pm qm) (ladderPhi k pm qm x))
          exact walkEquiv_trans (by simpa [List.append_assoc] using walkEquiv_symm hLL)
            (by simpa [List.append_assoc] using hL)
        exact walkEquiv_trans h2 (walkEquiv_trans
          (walkEquiv_append hinv (walkEquiv_symm h1))
          (walkEquiv_revWalk_append (ladderGraph k pm qm) _))
      have := (ladder_marking_props k pm qm).2.2.1 _ h3
      exact (inv_mul_eq_one.mp this).symm
    exact ladder_extract_eq (hwalk .p1 .p1 _ ((ladder_marking_props k pm qm).1 x)) x
      ((hex_eq _).trans hex_src)

-- Forest collapse in Q-direction: (pm, qm) -> (pm, 0) for qm ≠ 0

private lemma ladderCollapseQ (k : ℕ) (pm qm : Fin 3) (hqm : qm ≠ 0) :
    IsForestCollapse (ladderMarked k pm qm) (ladderMarked k pm 0) := by
  letI := (ladderGraph k pm qm).decEqH
  let F : Finset (LH k pm qm) := {(LE.e2 hqm, true), (LE.e2 hqm, false)}
  let fV : LV k pm qm → LV k pm 0 := fun
    | .p1 => .p1
    | .p2 h => .p2 h
    | .q3 => .q3
    | .q4 _ => .q3
    | .u j => .u j
    | .w j => .w j
  let fH : LH k pm qm → LH k pm 0 := fun
    | (.a, b) => (.a, b)
    | (.b, b) => (.b, b)
    | (.c j, b) => (.c j, b)
    | (.d j, b) => (.d j, b)
    | (.r j, b) => (.r j, b)
    | (.e1 h, b) => (.e1 h, b)
    | (.e2 _, _) => (.a, true)
  refine ⟨F, fV, fH, [], ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · exact isForest_single_nonloop (G := ladderGraph k pm qm) (LE.e2 hqm, true)
      (by simp [ladderGraph, SerreGraph.tgt, ladderSrc])
  · intro v
    cases v with
    | p1 => exact ⟨.p1, rfl⟩
    | p2 h => exact ⟨.p2 h, rfl⟩
    | q3 => exact ⟨.q3, rfl⟩
    | q4 h => exact absurd rfl h
    | u j => exact ⟨.u j, rfl⟩
    | w j => exact ⟨.w j, rfl⟩
  · intro u v
    constructor
    · intro huv
      cases u <;> cases v <;> simp [fV] at huv
      · exact ⟨[], rfl, fun _ h => by simp at h⟩
      · exact ⟨[], rfl, fun _ h => by simp at h⟩
      · exact ⟨[], rfl, fun _ h => by simp at h⟩
      · exact ⟨[(LE.e2 hqm, true)], ⟨rfl, by simp [IsWalk, SerreGraph.tgt, ladderGraph, ladderSrc]⟩,
          fun _ hh => by simp [F] at hh ⊢; exact Or.inl hh⟩
      · exact ⟨[(LE.e2 hqm, false)],
          ⟨rfl, by simp [IsWalk, SerreGraph.tgt, ladderGraph, ladderSrc]⟩,
          fun _ hh => by simp [F] at hh ⊢; exact Or.inr hh⟩
      · exact ⟨[], rfl, fun _ h => by simp at h⟩
      · subst huv; exact ⟨[], rfl, fun _ h => by simp at h⟩
      · subst huv; exact ⟨[], rfl, fun _ h => by simp at h⟩
    · rintro ⟨w, hw, hwF⟩
      induction w generalizing u with
      | nil => exact congrArg fV hw
      | cons h t ih =>
        have hstep : fV u = fV ((ladderGraph k pm qm).tgt h) := by
          have hm := hwF h (List.mem_cons_self ..)
          simp only [F, Finset.mem_insert, Finset.mem_singleton] at hm
          rw [← hw.1]
          rcases hm with rfl | rfl <;> rfl
        exact hstep.trans (ih ((ladderGraph k pm qm).tgt h) hw.2
          (fun x hx => hwF x (List.mem_cons_of_mem h hx)))
  · intro ⟨e₁, b₁⟩ ⟨e₂, b₂⟩ h₁ h₂ heq
    cases e₁ <;> cases e₂ <;> simp [fH, F] at h₁ h₂ heq <;> simp [heq]
  · intro ⟨e, b⟩
    cases e with
    | a => exact ⟨(.a, b), by simp [F], rfl⟩
    | b => exact ⟨(.b, b), by simp [F], rfl⟩
    | c j => exact ⟨(.c j, b), by simp [F], rfl⟩
    | d j => exact ⟨(.d j, b), by simp [F], rfl⟩
    | r j => exact ⟨(.r j, b), by simp [F], rfl⟩
    | e1 h => exact ⟨(.e1 h, b), by simp [F], rfl⟩
    | e2 h => exact absurd rfl h
  · intro ⟨e, b⟩ he
    cases e with
    | e2 _ => exfalso; cases b <;> simp [F] at he
    | a => cases b <;> rfl
    | b => cases b <;> simp [fH, ladderGraph, ladderSrc, lvPB, lvQB, lvP2, lvQ4, fV] <;>
        split_ifs <;> rfl
    | c j => cases b <;> simp [fH, ladderGraph, ladderSrc, lvPC, lvQC, lvP2, lvQ4, fV] <;>
        split_ifs <;> rfl
    | d j => cases b <;> simp [fH, ladderGraph, ladderSrc, lvP2, lvQ4, fV] <;>
        split_ifs <;> rfl
    | r j => cases b <;> rfl
    | e1 _ => cases b <;> rfl
  · intro ⟨e, b⟩ he
    cases e with
    | e2 _ => exfalso; cases b <;> simp [F] at he
    | a => rfl
    | b => rfl
    | c _ => rfl
    | d _ => rfl
    | r _ => rfl
    | e1 _ => rfl
  · intro x
    simp only [List.nil_append, revWalk, List.map_nil, List.reverse_nil, List.append_nil]
    have hwalk : ∀ (u v : LV k pm qm) (w : List (LH k pm qm)),
        IsWalk (ladderGraph k pm qm) u v w →
        IsWalk (ladderGraph k pm 0) (fV u) (fV v)
          ((w.filter (fun h => decide (h ∉ F))).map fH) := by
      intro u v w hw
      induction w generalizing u with
      | nil => exact congrArg fV hw
      | cons h t ih =>
        by_cases hF : h ∈ F
        · have hfu : fV u = fV ((ladderGraph k pm qm).tgt h) := by
            simp only [F, Finset.mem_insert, Finset.mem_singleton] at hF
            rw [← hw.1]
            rcases hF with rfl | rfl <;> rfl
          simp only [List.filter_cons, hF, not_true_eq_false, decide_false, Bool.false_eq_true,
            ite_false]
          rw [hfu]
          exact ih ((ladderGraph k pm qm).tgt h) hw.2
        · simp only [List.filter_cons, hF, not_false_eq_true, decide_true, ite_true, List.map_cons]
          have hsrc : (ladderGraph k pm 0).src (fH h) = fV u := by
            rw [← hw.1]
            rcases h with ⟨e, b⟩
            cases e with
            | e2 _ => exfalso; cases b <;> simp [F] at hF
            | a => cases b <;> rfl
            | b => cases b <;> simp [fH, ladderGraph, ladderSrc, lvPB, lvQB, lvP2, lvQ4, fV] <;>
                split_ifs <;> rfl
            | c j => cases b <;> simp [fH, ladderGraph, ladderSrc, lvPC, lvQC, lvP2, lvQ4, fV] <;>
                split_ifs <;> rfl
            | d j => cases b <;> simp [fH, ladderGraph, ladderSrc, lvP2, lvQ4, fV] <;>
                split_ifs <;> rfl
            | r j => cases b <;> rfl
            | e1 _ => cases b <;> rfl
          have htgt : (ladderGraph k pm 0).tgt (fH h) = fV ((ladderGraph k pm qm).tgt h) := by
            rcases h with ⟨e, b⟩
            cases e with
            | e2 _ => exfalso; cases b <;> simp [F] at hF
            | a => cases b <;> rfl
            | b => cases b <;> simp [fH, SerreGraph.tgt, ladderGraph, ladderSrc, lvPB, lvQB,
                lvP2, lvQ4, fV] <;> split_ifs <;> rfl
            | c j => cases b <;> simp [fH, SerreGraph.tgt, ladderGraph, ladderSrc, lvPC, lvQC,
                lvP2, lvQ4, fV] <;> split_ifs <;> rfl
            | d j => cases b <;> simp [fH, SerreGraph.tgt, ladderGraph, ladderSrc, lvP2, lvQ4,
                fV] <;> split_ifs <;> rfl
            | r j => cases b <;> rfl
            | e1 _ => cases b <;> rfl
          exact ⟨hsrc, htgt ▸ ih ((ladderGraph k pm qm).tgt h) hw.2⟩
    have hex_eq : ∀ w : List (LH k pm qm),
        (((w.filter (fun h => decide (h ∉ F))).map fH).map (ladderExtractStep k pm 0)).prod =
        (w.map (ladderExtractStep k pm qm)).prod := by
      intro w
      induction w with
      | nil => rfl
      | cons h t ih =>
        by_cases hF : h ∈ F
        · simp only [List.filter_cons, hF, not_true_eq_false, decide_false, Bool.false_eq_true,
            ite_false, ih, List.map_cons, List.prod_cons]
          simp only [F, Finset.mem_insert, Finset.mem_singleton] at hF
          rcases hF with rfl | rfl <;> simp [ladderExtractStep]
        · simp only [List.filter_cons, hF, not_false_eq_true, decide_true, ite_true,
            List.map_cons, List.prod_cons, ih]
          congr 1
          rcases h with ⟨e, b⟩
          cases e with
          | e2 _ => exfalso; cases b <;> simp [F] at hF
          | a => cases b <;> rfl
          | b => cases b <;> rfl
          | c _ => cases b <;> rfl
          | d _ => cases b <;> rfl
          | r _ => cases b <;> rfl
          | e1 _ => cases b <;> rfl
    have hex_src : ((ladderPhi k pm qm x).map (ladderExtractStep k pm qm)).prod = x := by
      have h1 := ladder_extract_eq ((ladder_marking_props k pm qm).1 x)
        ((ladderPhi k pm qm x).map (ladderExtractStep k pm qm)).prod rfl
      have h2 := (ladder_marking_props k pm qm).2.1 x⁻¹
        ((ladderPhi k pm qm x).map (ladderExtractStep k pm qm)).prod
      have h3 : WalkEquiv (ladderGraph k pm qm)
          (ladderPhi k pm qm (x⁻¹ * ((ladderPhi k pm qm x).map (ladderExtractStep k pm qm)).prod))
          [] := by
        have hinv : WalkEquiv (ladderGraph k pm qm) (ladderPhi k pm qm x⁻¹)
            (revWalk (ladderGraph k pm qm) (ladderPhi k pm qm x)) := by
          have hm := (ladder_marking_props k pm qm).2.1 x x⁻¹
          rw [mul_inv_cancel] at hm
          have h1e : ladderPhi k pm qm 1 = [] := by simp [ladderPhi, evalFreeWord]
          rw [h1e] at hm
          have hL := walkEquiv_append_left (revWalk _ (ladderPhi k pm qm x)) (walkEquiv_symm hm)
          have hLL := walkEquiv_append_right (ladderPhi k pm qm x⁻¹)
            (walkEquiv_revWalk_append (ladderGraph k pm qm) (ladderPhi k pm qm x))
          exact walkEquiv_trans (by simpa [List.append_assoc] using walkEquiv_symm hLL)
            (by simpa [List.append_assoc] using hL)
        exact walkEquiv_trans h2 (walkEquiv_trans
          (walkEquiv_append hinv (walkEquiv_symm h1))
          (walkEquiv_revWalk_append (ladderGraph k pm qm) _))
      have := (ladder_marking_props k pm qm).2.2.1 _ h3
      exact (inv_mul_eq_one.mp this).symm
    exact ladder_extract_eq (hwalk .p1 .p1 _ ((ladder_marking_props k pm qm).1 x)) x
      ((hex_eq _).trans hex_src)

end Ladder

-- ============================================================================
-- MODULE 5: CYCLEN COMPUTATIONS AND FINAL DISPROOF
-- ============================================================================

section FinalDisproof

private def fgX (k : ℕ) : FreeGroup (Fin (k + 3)) := FreeGroup.of ⟨0, by omega⟩
private def fgY (k : ℕ) : FreeGroup (Fin (k + 3)) := FreeGroup.of ⟨1, by omega⟩
private def fgZ (k : ℕ) : FreeGroup (Fin (k + 3)) := FreeGroup.of ⟨2, by omega⟩
private def fgW2 (k : ℕ) : FreeGroup (Fin (k + 3)) := fgY k * (fgZ k)⁻¹ * fgX k

private lemma cycLen_of_isReduced_head_last {G : SerreGraph} {a c : G.H} {m : List G.H}
    (hr : IsReduced G (a :: (m ++ [c]))) (hne : c ≠ G.rev a) :
    cycLen G (a :: (m ++ [c])) = m.length + 2 := by
  unfold cycLen
  rw [reduceWalk_of_isReduced hr, cycCore_cons_append]
  simp [hne]

private lemma isReduced_append_join {G : SerreGraph} {u v : List G.H}
    (hu : IsReduced G u) (hv : IsReduced G v)
    (hjoin : ∀ a b, u.getLast? = some a → v.head? = some b → b ≠ G.rev a) :
    IsReduced G (u ++ v) := by
  induction u with
  | nil => exact hv
  | cons x t ih =>
    cases t with
    | nil =>
      cases v with
      | nil => trivial
      | cons y s =>
        exact ⟨hjoin x y rfl rfl, hv⟩
    | cons y s =>
      refine ⟨hu.1, ih hu.2 (fun a b ha hb => hjoin a b ?_ hb)⟩
      simpa using ha

private lemma isReduced_cPrefix (k : ℕ) (pm qm : Fin 3) (m : ℕ) (hm : m ≤ k + 1) :
    IsReduced (ladderGraph k pm qm) (cPrefix k pm qm m hm) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    simp only [cPrefix]
    apply isReduced_append_join (ih (by omega)) (by trivial)
    intro a b ha hb
    have hmem : a ∈ cPrefix k pm qm m (by omega) := List.mem_of_getLast? ha
    rcases mem_cPrefix hmem with ⟨j, _, rfl⟩
    simp at hb; subst hb
    simp [ladderGraph]

private lemma isReduced_dPrefix (k : ℕ) (pm qm : Fin 3) (m : ℕ) (hm : m ≤ k + 1) :
    IsReduced (ladderGraph k pm qm) (dPrefix k pm qm m hm) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    simp only [dPrefix]
    apply isReduced_append_join (ih (by omega)) (by trivial)
    intro a b ha hb
    have hmem : a ∈ dPrefix k pm qm m (by omega) := List.mem_of_getLast? ha
    rcases mem_dPrefix hmem with ⟨j, _, rfl⟩
    simp at hb; subst hb
    simp [ladderGraph]

private lemma isReduced_revWalk {G : SerreGraph} {w : List G.H} (hw : IsReduced G w) :
    IsReduced G (revWalk G w) := by
  induction w with
  | nil => trivial
  | cons a t ih =>
    have hr : revWalk G (a :: t) = revWalk G t ++ [G.rev a] := by simp [revWalk]
    rw [hr]
    apply isReduced_append_join (ih (isReduced_tail hw)) (by trivial)
    intro x y hx hy
    simp at hy; subst hy
    cases t with
    | nil => simp [revWalk] at hx
    | cons b s =>
      have hlast : (revWalk G (b :: s)).getLast? = some (G.rev b) := by
        simp [revWalk]
      rw [hlast] at hx; simp at hx; subst hx
      intro heq
      simp only [G.rev_rev] at heq
      exact hw.1 heq.symm

private lemma length_cPrefix (k : ℕ) (pm qm : Fin 3) (m : ℕ) (hm : m ≤ k + 1) :
    (cPrefix k pm qm m hm).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [cPrefix, ih (by omega)]

private lemma length_dPrefix (k : ℕ) (pm qm : Fin 3) (m : ℕ) (hm : m ≤ k + 1) :
    (dPrefix k pm qm m hm).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [dPrefix, ih (by omega)]

private lemma cycCore_two {G : SerreGraph} (a c : G.H) (h : c ≠ G.rev a) :
    cycCore G [a, c] = [a, c] := by
  have := cycCore_cons_append G a [] c
  simpa [h] using this

private lemma cycCore_three {G : SerreGraph} (a b c : G.H) (h : c ≠ G.rev a) :
    cycCore G [a, b, c] = [a, b, c] := by
  have := cycCore_cons_append G a [b] c
  simpa [h] using this

private lemma cycCore_four {G : SerreGraph} (a b d c : G.H) (h : c ≠ G.rev a) :
    cycCore G [a, b, d, c] = [a, b, d, c] := by
  have := cycCore_cons_append G a [b, d] c
  simpa [h] using this

private lemma rev_ladderGraph (k : ℕ) (pm qm : Fin 3) (e : LE k pm qm) (b : Bool) :
    (ladderGraph k pm qm).rev (e, b) = (e, !b) := rfl

private lemma ladder_cycLen_x (k : ℕ) (pm qm : Fin 3) :
    cycLen (ladderGraph k pm qm) (ladderPhi k pm qm (fgX k)) =
      2 + (if pm = 2 then 1 else 0) + (if qm = 1 then 1 else 0) := by
  rw [fgX, (ladder_marking_props k pm qm).2.2.2.2]
  unfold ladderGenLoop ladderGenEdge
  have hsrc : (ladderGraph k pm qm).src (LE.b, false) = lvQB := rfl
  have htgt : (ladderGraph k pm qm).tgt (LE.b, false) = lvPB := rfl
  simp only [dite_true, hsrc, htgt]
  fin_cases pm <;> fin_cases qm <;>
    simp only [lvQB, lvPB, lvQ4, lvP2, ladderTreePath, revWalk, rev_ladderGraph,
      Bool.not_true, Bool.not_false, List.append_nil, List.nil_append, List.cons_append,
      List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
      Fin.reduceEq, ite_true, ite_false, dite_true, dite_false]
  · exact cycLen_of_isReduced_head_last (G := ladderGraph k 0 0) (m := [])
      (by simp [IsReduced, ladderGraph]) (by simp [ladderGraph])
  · exact cycLen_of_isReduced_head_last (G := ladderGraph k 0 1) (m := [(LE.e2 (by decide), true)])
      (by simp [IsReduced, ladderGraph]) (by simp [ladderGraph])
  · exact cycLen_of_isReduced_head_last (G := ladderGraph k 0 2) (m := [])
      (by simp [IsReduced, ladderGraph]) (by simp [ladderGraph])
  · exact cycLen_of_isReduced_head_last (G := ladderGraph k 1 0) (m := [])
      (by simp [IsReduced, ladderGraph]) (by simp [ladderGraph])
  · exact cycLen_of_isReduced_head_last (G := ladderGraph k 1 1) (m := [(LE.e2 (by decide), true)])
      (by simp [IsReduced, ladderGraph]) (by simp [ladderGraph])
  · exact cycLen_of_isReduced_head_last (G := ladderGraph k 1 2) (m := [])
      (by simp [IsReduced, ladderGraph]) (by simp [ladderGraph])
  · exact cycLen_of_isReduced_head_last (G := ladderGraph k 2 0) (m := [(LE.b, false)])
      (by simp [IsReduced, ladderGraph]) (by simp [ladderGraph])
  · exact cycLen_of_isReduced_head_last (G := ladderGraph k 2 1)
      (m := [(LE.e2 (by decide), true), (LE.b, false)])
      (by simp [IsReduced, ladderGraph]) (by simp [ladderGraph])
  · exact cycLen_of_isReduced_head_last (G := ladderGraph k 2 2) (m := [(LE.b, false)])
      (by simp [IsReduced, ladderGraph]) (by simp [ladderGraph])

private lemma ladder_cycLen_w2 (k : ℕ) (pm qm : Fin 3) :
    cycLen (ladderGraph k pm qm) (ladderPhi k pm qm (fgW2 k)) =
      4 + 2 * k + 2 * (if pm = 2 then 1 else 0) + 2 * (if qm = 2 then 1 else 0) := by
  set G := ladderGraph k pm qm
  -- Express φ(fgW2) up to WalkEquiv in terms of genLoop 1, revWalk (genLoop 2), genLoop 0
  have hmul1 := (ladder_marking_props k pm qm).2.1 (fgY k * (fgZ k)⁻¹) (fgX k)
  have hmul2 := (ladder_marking_props k pm qm).2.1 (fgY k) (fgZ k)⁻¹
  have hinvZ : WalkEquiv G (ladderPhi k pm qm (fgZ k)⁻¹)
      (revWalk G (ladderGenLoop k pm qm ⟨2, by omega⟩)) := by
    have hm := (ladder_marking_props k pm qm).2.1 (fgZ k) (fgZ k)⁻¹
    rw [mul_inv_cancel] at hm
    have h1e : ladderPhi k pm qm 1 = [] := by simp [ladderPhi, evalFreeWord]
    have hphiZ : ladderPhi k pm qm (fgZ k) = ladderGenLoop k pm qm ⟨2, by omega⟩ :=
      (ladder_marking_props k pm qm).2.2.2.2 ⟨2, by omega⟩
    rw [h1e, hphiZ] at hm
    have hL := walkEquiv_append_left (revWalk G (ladderGenLoop k pm qm ⟨2, by omega⟩))
      (walkEquiv_symm hm)
    have hLL := walkEquiv_append_right (ladderPhi k pm qm (fgZ k)⁻¹)
      (walkEquiv_revWalk_append G (ladderGenLoop k pm qm ⟨2, by omega⟩))
    exact walkEquiv_trans (by simpa [List.append_assoc] using walkEquiv_symm hLL)
      (by simpa [List.append_assoc] using hL)
  have hw_eq : WalkEquiv G (ladderPhi k pm qm (fgW2 k))
      (ladderGenLoop k pm qm ⟨1, by omega⟩ ++
        revWalk G (ladderGenLoop k pm qm ⟨2, by omega⟩) ++
        ladderGenLoop k pm qm ⟨0, by omega⟩) := by
    refine walkEquiv_trans hmul1 (walkEquiv_append ?_ ?_)
    · refine walkEquiv_trans hmul2 (walkEquiv_append ?_ hinvZ)
      rw [fgY, (ladder_marking_props k pm qm).2.2.2.2]
      exact walkEquiv_refl _ _
    · rw [fgX, (ladder_marking_props k pm qm).2.2.2.2]
      exact walkEquiv_refl _ _
  rw [cycLen_walkEquiv hw_eq]
  -- Rewrite genLoop 1, revWalk (genLoop 2), genLoop 0 explicitly
  have hgl1 : ladderGenLoop k pm qm ⟨1, by omega⟩ =
      ladderTreePath k pm qm lvQC ++ revWalk G (cPrefix k pm qm (k + 1) (le_refl _)) ++
        revWalk G (if pm = 2 then [] else e1Walk k pm qm) := by
    have hsrc1 : G.src (LE.c ⟨k, by omega⟩, false) = lvQC := by simp [G, ladderGraph, ladderSrc]
    have htgt1 : G.tgt (LE.c ⟨k, by omega⟩, false) =
        if h : k = 0 then lvPC else LV.u ⟨k - 1, by omega⟩ := by
      simp [G, ladderGraph, SerreGraph.tgt, ladderSrc]
    unfold ladderGenLoop ladderGenEdge
    simp only [Nat.one_ne_zero, dite_false, dite_true]
    change ladderTreePath k pm qm (G.src (LE.c ⟨k, by omega⟩, false)) ++
        [(LE.c ⟨k, by omega⟩, false)] ++
        revWalk G (ladderTreePath k pm qm (G.tgt (LE.c ⟨k, by omega⟩, false))) = _
    rw [hsrc1, htgt1]
    have hc1 : revWalk G (cPrefix k pm qm (k + 1) (le_refl _)) =
        [(LE.c ⟨k, by omega⟩, false)] ++ revWalk G (cPrefix k pm qm k (by omega)) := by
      rw [show cPrefix k pm qm (k + 1) (le_refl _) =
            cPrefix k pm qm k (by omega) ++ [(LE.c ⟨k, by omega⟩, true)] from rfl,
        revWalk_append, revWalk_singleton]
      rfl
    rw [hc1]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [dite_true, cPrefix, revWalk, List.map_nil, List.reverse_nil, List.append_nil]
      rw [ladderTreePath_pC]
    · simp only [hk0, dite_false, ladderTreePath]
      have hcp : cPrefix k pm qm (k - 1 + 1) (by omega) = cPrefix k pm qm k (by omega) := by
        congr 1; omega
      rw [hcp, revWalk_append]
      simp only [List.append_assoc]
  have hgl2 : revWalk G (ladderGenLoop k pm qm ⟨2, by omega⟩) =
      e1Walk k pm qm ++ dPrefix k pm qm (k + 1) (le_refl _) ++
        revWalk G (ladderTreePath k pm qm lvQ4) := by
    have hsrc2 : G.src (LE.d ⟨k, by omega⟩, false) = lvQ4 := by simp [G, ladderGraph, ladderSrc]
    have htgt2 : G.tgt (LE.d ⟨k, by omega⟩, false) =
        if h : k = 0 then lvP2 else LV.w ⟨k - 1, by omega⟩ := by
      simp [G, ladderGraph, SerreGraph.tgt, ladderSrc]
    unfold ladderGenLoop ladderGenEdge
    simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, dite_false, dite_true]
    change revWalk G (ladderTreePath k pm qm (G.src (LE.d ⟨k, by omega⟩, false)) ++
        [(LE.d ⟨k, by omega⟩, false)] ++
        revWalk G (ladderTreePath k pm qm (G.tgt (LE.d ⟨k, by omega⟩, false)))) = _
    rw [hsrc2, htgt2, revWalk_append, revWalk_append, revWalk_revWalk, revWalk_singleton]
    have hrev_dk : G.rev (LE.d ⟨k, by omega⟩, false) = (LE.d ⟨k, by omega⟩, true) := rfl
    rw [hrev_dk]
    have hd1 : dPrefix k pm qm (k + 1) (le_refl _) =
        dPrefix k pm qm k (by omega) ++ [(LE.d ⟨k, by omega⟩, true)] := rfl
    rw [hd1]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [dite_true, dPrefix, List.nil_append]
      rw [ladderTreePath_p2]
      simp [List.append_assoc]
    · simp only [hk0, dite_false, ladderTreePath, List.append_assoc]
      have hdp : dPrefix k pm qm (k - 1 + 1) (by omega) = dPrefix k pm qm k (by omega) := by
        congr 1; omega
      rw [hdp]
  have hgl0 : ladderGenLoop k pm qm ⟨0, by omega⟩ =
      ladderTreePath k pm qm lvQB ++ [(LE.b, false)] ++
        revWalk G (ladderTreePath k pm qm lvPB) := by
    have hsrc0 : G.src (LE.b, false) = lvQB := rfl
    have htgt0 : G.tgt (LE.b, false) = lvPB := rfl
    unfold ladderGenLoop ladderGenEdge
    simp only [dite_true]
    change ladderTreePath k pm qm (G.src (LE.b, false)) ++ [(LE.b, false)] ++
        revWalk G (ladderTreePath k pm qm (G.tgt (LE.b, false))) = _
    rw [hsrc0, htgt0]
  rw [hgl1, hgl2, hgl0]
  -- Cancel the two junctions explicitly by fin_cases pm, qm
  let cRev : List (LH k pm qm) := revWalk G (cPrefix k pm qm (k + 1) (le_refl _))
  let dFwd : List (LH k pm qm) := dPrefix k pm qm (k + 1) (le_refl _)
  have hcRev_red : IsReduced G cRev :=
    isReduced_revWalk (isReduced_cPrefix k pm qm (k + 1) (le_refl _))
  have hdFwd_red : IsReduced G dFwd := isReduced_dPrefix k pm qm (k + 1) (le_refl _)
  have hcRev_mem : ∀ x ∈ cRev, ∃ j, x = (LE.c j, false) := fun x hx => by
    simp only [cRev, revWalk, List.mem_reverse, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩
    rcases mem_cPrefix hy with ⟨j, _, rfl⟩
    exact ⟨j, rfl⟩
  have hdFwd_mem : ∀ x ∈ dFwd, ∃ j, x = (LE.d j, true) := fun x hx => by
    rcases mem_dPrefix hx with ⟨j, _, rfl⟩
    exact ⟨j, rfl⟩
  have hcRev_len : cRev.length = k + 1 := by
    simp only [cRev, revWalk, List.length_reverse, List.length_map]
    exact length_cPrefix k pm qm (k + 1) (le_refl _)
  have hdFwd_len : dFwd.length = k + 1 := by
    exact length_dPrefix k pm qm (k + 1) (le_refl _)
  -- Junction 1: revWalk (if pm = 2 then [] else e1Walk) ++ e1Walk ~ (if pm = 2 then e1Walk else [])
  have hj1 : WalkEquiv G
      (revWalk G (if pm = 2 then [] else e1Walk k pm qm) ++ e1Walk k pm qm)
      (if pm = 2 then e1Walk k pm qm else []) := by
    fin_cases pm
    · simp [e1Walk, revWalk]; exact walkEquiv_refl _ _
    · simp only [Fin.reduceEq, ite_false]
      exact walkEquiv_revWalk_append G _
    · simp [revWalk]; exact walkEquiv_refl _ _
  -- Junction 2: revWalk (treePath lvQ4) ++ treePath lvQB ~ (if qm = 2 then [(e2, false)] else [])
  have hj2 : WalkEquiv G
      (revWalk G (ladderTreePath k pm qm lvQ4) ++ ladderTreePath k pm qm lvQB)
      (if h : qm = 2 then [(LE.e2 (by intro h0; rw [h0] at h; cases h), false)] else []) := by
    fin_cases qm
    · simp only [lvQ4, lvQB, ladderTreePath, revWalk, dite_true, Fin.reduceEq, ite_false,
        List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, G, ladderGraph]
      exact Relation.EqvGen.rel _ _ ⟨[], [], (LE.a, false), rfl, rfl⟩
    · simp only [lvQ4, lvQB, Fin.reduceEq, ite_false, dite_false]
      exact walkEquiv_revWalk_append G _
    · simp only [lvQ4, lvQB, Fin.reduceEq, ite_true, dite_false, dite_true, ladderTreePath,
        revWalk, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, G, ladderGraph]
      exact Relation.EqvGen.rel _ _ ⟨[(LE.e2 (by decide), false)], [], (LE.a, false), rfl, rfl⟩
  -- Combine junctions into canonical cyclically reduced walk
  set mid1 : List (LH k pm qm) := if pm = 2 then e1Walk k pm qm else []
  set mid2 : List (LH k pm qm) :=
    if h : qm = 2 then [(LE.e2 (by intro h0; rw [h0] at h; cases h), false)] else []
  have hcomb : WalkEquiv G
      ((ladderTreePath k pm qm lvQC ++ cRev ++ revWalk G (if pm = 2 then [] else e1Walk k pm qm)) ++
        (e1Walk k pm qm ++ dFwd ++ revWalk G (ladderTreePath k pm qm lvQ4)) ++
        (ladderTreePath k pm qm lvQB ++ [(LE.b, false)] ++ revWalk G (ladderTreePath k pm qm lvPB)))
      (ladderTreePath k pm qm lvQC ++ cRev ++ mid1 ++ dFwd ++ mid2 ++
        [(LE.b, false)] ++ revWalk G (ladderTreePath k pm qm lvPB)) := by
    have hass1 : (ladderTreePath k pm qm lvQC ++ cRev ++
          revWalk G (if pm = 2 then [] else e1Walk k pm qm)) ++
        (e1Walk k pm qm ++ dFwd ++ revWalk G (ladderTreePath k pm qm lvQ4)) ++
        (ladderTreePath k pm qm lvQB ++ [(LE.b, false)] ++
          revWalk G (ladderTreePath k pm qm lvPB)) =
        (ladderTreePath k pm qm lvQC ++ cRev) ++
        (revWalk G (if pm = 2 then [] else e1Walk k pm qm) ++ e1Walk k pm qm) ++
        dFwd ++
        (revWalk G (ladderTreePath k pm qm lvQ4) ++ ladderTreePath k pm qm lvQB) ++
        ([(LE.b, false)] ++ revWalk G (ladderTreePath k pm qm lvPB)) := by
      simp [List.append_assoc]
    have hass2 : ladderTreePath k pm qm lvQC ++ cRev ++ mid1 ++ dFwd ++ mid2 ++
        [(LE.b, false)] ++ revWalk G (ladderTreePath k pm qm lvPB) =
        (ladderTreePath k pm qm lvQC ++ cRev) ++ mid1 ++ dFwd ++ mid2 ++
        ([(LE.b, false)] ++ revWalk G (ladderTreePath k pm qm lvPB)) := by
      simp [List.append_assoc]
    rw [hass1, hass2]
    exact walkEquiv_append_right _ (walkEquiv_append
      (walkEquiv_append_right dFwd (walkEquiv_append_left _ hj1)) hj2)
  rw [cycLen_walkEquiv hcomb]
  -- Prove the canonical walk is reduced and cyclically reduced, and compute its length!
  have hmid_red : IsReduced G (cRev ++ mid1 ++ dFwd) := by
    have h1 : IsReduced G (cRev ++ mid1) := by
      apply isReduced_append_join hcRev_red
      · simp only [mid1]; split_ifs
        · unfold e1Walk; split_ifs <;> trivial
        · trivial
      · intro a b ha hb
        rcases hcRev_mem a (List.mem_of_getLast? ha) with ⟨j, rfl⟩
        simp only [mid1] at hb
        split_ifs at hb
        · unfold e1Walk at hb; split_ifs at hb <;> simp at hb
          subst hb; simp [G, ladderGraph]
        · simp at hb
    apply isReduced_append_join h1 hdFwd_red
    intro a b ha hb
    rcases hdFwd_mem b (List.mem_of_head? hb) with ⟨j, rfl⟩
    have hma := List.mem_of_getLast? ha
    simp only [List.mem_append] at hma
    rcases hma with hma1 | hma2
    · rcases hcRev_mem a hma1 with ⟨_, rfl⟩; simp [G, ladderGraph]
    · simp only [mid1] at hma2; split_ifs at hma2
      · unfold e1Walk at hma2; split_ifs at hma2 <;> simp at hma2; subst hma2; simp [G, ladderGraph]
      · simp at hma2
  have hrest_red : IsReduced G ((cRev ++ mid1 ++ dFwd) ++ mid2) := by
    apply isReduced_append_join hmid_red
    · simp only [mid2]; split_ifs <;> trivial
    · intro a b ha hb
      simp only [mid2] at hb; split_ifs at hb
      · simp at hb; subst hb
        have hma := List.mem_of_getLast? ha
        simp only [List.mem_append] at hma
        rcases hma with (h1 | h2) | h3
        · rcases hcRev_mem a h1 with ⟨_, rfl⟩; simp [G, ladderGraph]
        · simp only [mid1] at h2; split_ifs at h2
          · unfold e1Walk at h2; split_ifs at h2 <;> simp at h2; subst h2; simp [G, ladderGraph]
          · simp at h2
        · rcases hdFwd_mem a h3 with ⟨_, rfl⟩; simp [G, ladderGraph]
      · simp at hb
  have hrest_mem : ∀ x ∈ (cRev ++ mid1 ++ dFwd) ++ mid2, x.1 ≠ LE.a ∧ x.1 ≠ LE.b ∧
      (∀ hqm, x ≠ (LE.e2 hqm, true)) := by
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with ((h1 | h2) | h3) | h4
    · rcases hcRev_mem x h1 with ⟨_, rfl⟩; simp
    · simp only [mid1] at h2; split_ifs at h2
      · unfold e1Walk at h2; split_ifs at h2 <;> simp at h2; subst h2; simp
      · simp at h2
    · rcases hdFwd_mem x h3 with ⟨_, rfl⟩; simp
    · simp only [mid2] at h4; split_ifs at h4 <;> simp at h4; subst h4; simp
  set body := (cRev ++ mid1 ++ dFwd) ++ mid2
  have hbody_len : body.length =
      2 * k + 2 + (if pm = 2 then 1 else 0) + (if qm = 2 then 1 else 0) := by
    simp only [body, List.length_append, hcRev_len, hdFwd_len, mid1, mid2]
    fin_cases pm <;> fin_cases qm <;> simp [e1Walk] <;> omega
  have hfinal_red : ∀ (pref : List (LH k pm qm)) (tail : LH k pm qm),
      (pref = [] ∨ ∃ hqm, pref = [(LE.e2 hqm, true)]) →
      (tail = (LE.b, false) ∨ ∃ hpm, tail = (LE.e1 hpm, false)) →
      IsReduced G ((LE.a, true) :: ((pref ++ body ++
        (if tail = (LE.b, false) then [] else [(LE.b, false)])) ++ [tail])) := by
    intro pref tail hpref htail
    have hpb_red : IsReduced G ((LE.a, true) :: (pref ++ body)) := by
      have hp_red : IsReduced G ((LE.a, true) :: pref) := by
        rcases hpref with rfl | ⟨_, rfl⟩ <;> simp [IsReduced, G, ladderGraph]
      have h1 : (LE.a, true) :: (pref ++ body) = ((LE.a, true) :: pref) ++ body := rfl
      rw [h1]
      apply isReduced_append_join hp_red hrest_red
      intro x y hx hy
      have hy_m := hrest_mem y (List.mem_of_head? hy)
      have hx_m := List.mem_of_getLast? hx
      rcases hpref with rfl | ⟨hqm, rfl⟩
      · simp at hx_m; subst hx_m
        intro heq; exact hy_m.1 (by simpa [G, ladderGraph] using congrArg Prod.fst heq)
      · simp at hx_m; rcases hx_m with rfl | rfl
        · intro heq; exact hy_m.1 (by simpa [G, ladderGraph] using congrArg Prod.fst heq)
        · intro heq; simp [G, ladderGraph] at heq
          -- y = (e2, false) contradicts... wait: body ends with mid2 = (e2, false),
          -- so y is the HEAD of body = head of cRev!
          have hhead_c : y ∈ cRev := by
            have hne : cRev ≠ [] := by intro hc; rw [hc] at hcRev_len; simp at hcRev_len
            have : body.head? = cRev.head? := by
              cases hcr : cRev with
              | nil => exact absurd hcr hne
              | cons a t => simp [body, hcr]
            rw [this] at hy
            exact List.mem_of_head? hy
          rcases hcRev_mem y hhead_c with ⟨_, rfl⟩
          cases heq
    have hmid_tail : IsReduced G
        ((if tail = (LE.b, false) then [] else [(LE.b, false)]) ++ [tail]) := by
      rcases htail with rfl | ⟨hpm, rfl⟩ <;> simp [IsReduced, G, ladderGraph]
    have h2 : (LE.a, true) :: ((pref ++ body ++
        (if tail = (LE.b, false) then [] else [(LE.b, false)])) ++ [tail]) =
        ((LE.a, true) :: (pref ++ body)) ++
        ((if tail = (LE.b, false) then [] else [(LE.b, false)]) ++ [tail]) := by
      simp [List.append_assoc]
    rw [h2]
    apply isReduced_append_join hpb_red hmid_tail
    intro x y hx hy
    have hxb : x ∈ body := by
      have hne : body ≠ [] := by intro hb; rw [hb] at hbody_len; simp at hbody_len; omega
      have : ((LE.a, true) :: (pref ++ body)).getLast? = body.getLast? := by
        have h3 : (LE.a, true) :: (pref ++ body) = ((LE.a, true) :: pref) ++ body := rfl
        rw [h3, List.getLast?_append_of_ne_nil _ hne]
      rw [this] at hx
      exact List.mem_of_getLast? hx
    have hxm := hrest_mem x hxb
    rcases htail with rfl | ⟨hpm, rfl⟩
    · simp at hy; subst hy
      intro heq; exact hxm.2.1 (by simpa [G, ladderGraph] using congrArg Prod.fst heq.symm)
    · simp at hy; subst hy
      intro heq; exact hxm.2.1 (by simpa [G, ladderGraph] using congrArg Prod.fst heq.symm)
  -- Close all 9 cases of (pm, qm) uniformly!
  fin_cases pm <;> fin_cases qm <;> dsimp only at *
  · -- (0, 0)
    have heq : ladderTreePath k _ _ lvQC ++ cRev ++ mid1 ++ dFwd ++ mid2 ++
        [(LE.b, false)] ++ revWalk G (ladderTreePath k _ _ lvPB) =
        (LE.a, true) :: (([] ++ body ++ []) ++ [(LE.b, false)]) := by
      simp [lvQC, lvPB, lvP2, lvQ4, ladderTreePath, revWalk, body, List.append_assoc]
    rw [heq, cycLen_of_isReduced_head_last
      (by simpa using hfinal_red [] (LE.b, false) (Or.inl rfl) (Or.inl rfl))
      (by simp [G, ladderGraph])]
    simp [hbody_len]; omega
  · -- (0, 1)
    have heq : ladderTreePath k _ _ lvQC ++ cRev ++ mid1 ++ dFwd ++ mid2 ++
        [(LE.b, false)] ++ revWalk G (ladderTreePath k _ _ lvPB) =
        (LE.a, true) :: (([] ++ body ++ []) ++ [(LE.b, false)]) := by
      simp [lvQC, lvPB, lvP2, lvQ4, ladderTreePath, revWalk, body, List.append_assoc]
    rw [heq, cycLen_of_isReduced_head_last
      (by simpa using hfinal_red [] (LE.b, false) (Or.inl rfl) (Or.inl rfl))
      (by simp [G, ladderGraph])]
    simp [hbody_len]; omega
  · -- (0, 2)
    have heq : ladderTreePath k _ _ lvQC ++ cRev ++ mid1 ++ dFwd ++ mid2 ++
        [(LE.b, false)] ++ revWalk G (ladderTreePath k _ _ lvPB) =
        (LE.a, true) :: (([(LE.e2 (by decide), true)] ++ body ++ []) ++ [(LE.b, false)]) := by
      simp [lvQC, lvPB, lvP2, lvQ4, ladderTreePath, revWalk, body, List.append_assoc]
    rw [heq, cycLen_of_isReduced_head_last
      (by
        simpa using hfinal_red [(LE.e2 (by decide), true)] (LE.b, false)
          (Or.inr ⟨_, rfl⟩) (Or.inl rfl))
      (by simp [G, ladderGraph])]
    simp [hbody_len]; omega
  · -- (1, 0)
    have heq : ladderTreePath k _ _ lvQC ++ cRev ++ mid1 ++ dFwd ++ mid2 ++
        [(LE.b, false)] ++ revWalk G (ladderTreePath k _ _ lvPB) =
        (LE.a, true) :: (([] ++ body ++ []) ++ [(LE.b, false)]) := by
      simp [lvQC, lvPB, lvP2, lvQ4, ladderTreePath, revWalk, body, List.append_assoc]
    rw [heq, cycLen_of_isReduced_head_last
      (by simpa using hfinal_red [] (LE.b, false) (Or.inl rfl) (Or.inl rfl))
      (by simp [G, ladderGraph])]
    simp [hbody_len]; omega
  · -- (1, 1)
    have heq : ladderTreePath k _ _ lvQC ++ cRev ++ mid1 ++ dFwd ++ mid2 ++
        [(LE.b, false)] ++ revWalk G (ladderTreePath k _ _ lvPB) =
        (LE.a, true) :: (([] ++ body ++ []) ++ [(LE.b, false)]) := by
      simp [lvQC, lvPB, lvP2, lvQ4, ladderTreePath, revWalk, body, List.append_assoc]
    rw [heq, cycLen_of_isReduced_head_last
      (by simpa using hfinal_red [] (LE.b, false) (Or.inl rfl) (Or.inl rfl))
      (by simp [G, ladderGraph])]
    simp [hbody_len]; omega
  · -- (1, 2)
    have heq : ladderTreePath k _ _ lvQC ++ cRev ++ mid1 ++ dFwd ++ mid2 ++
        [(LE.b, false)] ++ revWalk G (ladderTreePath k _ _ lvPB) =
        (LE.a, true) :: (([(LE.e2 (by decide), true)] ++ body ++ []) ++ [(LE.b, false)]) := by
      simp [lvQC, lvPB, lvP2, lvQ4, ladderTreePath, revWalk, body, List.append_assoc]
    rw [heq, cycLen_of_isReduced_head_last
      (by
        simpa using hfinal_red [(LE.e2 (by decide), true)] (LE.b, false)
          (Or.inr ⟨_, rfl⟩) (Or.inl rfl))
      (by simp [G, ladderGraph])]
    simp [hbody_len]; omega
  · -- (2, 0)
    have heq : ladderTreePath k _ _ lvQC ++ cRev ++ mid1 ++ dFwd ++ mid2 ++
        [(LE.b, false)] ++ revWalk G (ladderTreePath k _ _ lvPB) =
        (LE.a, true) :: (([] ++ body ++ [(LE.b, false)]) ++ [(LE.e1 (by decide), false)]) := by
      simp [lvQC, lvPB, lvP2, lvQ4, ladderTreePath, revWalk, body, List.append_assoc, G,
        ladderGraph]
    rw [heq, cycLen_of_isReduced_head_last
      (by simpa using hfinal_red [] (LE.e1 (by decide), false) (Or.inl rfl) (Or.inr ⟨_, rfl⟩))
      (by simp [G, ladderGraph])]
    simp [hbody_len]; omega
  · -- (2, 1)
    have heq : ladderTreePath k _ _ lvQC ++ cRev ++ mid1 ++ dFwd ++ mid2 ++
        [(LE.b, false)] ++ revWalk G (ladderTreePath k _ _ lvPB) =
        (LE.a, true) :: (([] ++ body ++ [(LE.b, false)]) ++ [(LE.e1 (by decide), false)]) := by
      simp [lvQC, lvPB, lvP2, lvQ4, ladderTreePath, revWalk, body, List.append_assoc, G,
        ladderGraph]
    rw [heq, cycLen_of_isReduced_head_last
      (by simpa using hfinal_red [] (LE.e1 (by decide), false) (Or.inl rfl) (Or.inr ⟨_, rfl⟩))
      (by simp [G, ladderGraph])]
    simp [hbody_len]; omega
  · -- (2, 2)
    have heq : ladderTreePath k _ _ lvQC ++ cRev ++ mid1 ++ dFwd ++ mid2 ++
        [(LE.b, false)] ++ revWalk G (ladderTreePath k _ _ lvPB) =
        (LE.a, true) :: (([(LE.e2 (by decide), true)] ++ body ++ [(LE.b, false)]) ++
          [(LE.e1 (by decide), false)]) := by
      simp [lvQC, lvPB, lvP2, lvQ4, ladderTreePath, revWalk, body, List.append_assoc, G,
        ladderGraph]
    rw [heq, cycLen_of_isReduced_head_last
      (by
        simpa using hfinal_red [(LE.e2 (by decide), true)] (LE.e1 (by decide), false)
          (Or.inr ⟨_, rfl⟩) (Or.inr ⟨_, rfl⟩))
      (by simp [G, ladderGraph])]
    simp [hbody_len]; omega

-- Helper to refute ExistsCoveringSequence from a maximal simplex S whose two distinct
-- codim-1 faces already appeared earlier.
private lemma no_single_shared_face {n : ℕ} (hn : 3 ≤ n) (Δ : ℕ → Simplex n)
    (m : ℕ) (S Fa Fb : Simplex n)
    (hS : IsMaximalSimplex n S)
    (hFa : IsCodimOneSimplex n Fa) (hFb : IsCodimOneSimplex n Fb)
    (hFab : Fa ≠ Fb) (hFaS : IsFace Fa S) (hFbS : IsFace Fb S)
    (hΔm : Δ m = S) (hfirst : ∀ j < m, Δ j ≠ S)
    (ka kb : ℕ) (hka : ka < m) (hkb : kb < m)
    (hFaka : IsFace Fa (Δ ka)) (hFbkb : IsFace Fb (Δ kb))
    (τ : Simplex n)
    (hτ : ∀ σ : Simplex n, (IsFace σ (Δ m) ∧ ∃ j < m, IsFace σ (Δ j)) ↔ IsFace σ τ) :
    False := by
  have hFaτ : IsFace Fa τ := (hτ Fa).mp ⟨hΔm ▸ hFaS, ka, hka, hFaka⟩
  have hFbτ : IsFace Fb τ := (hτ Fb).mp ⟨hΔm ▸ hFbS, kb, hkb, hFbkb⟩
  have hτ_in := (hτ τ).mpr (isFace_refl τ)
  have hτS : IsFace τ S := hΔm ▸ hτ_in.1
  rcases hτ_in.2 with ⟨j, hj, hτj⟩
  -- Unpack representatives of Fa, Fb, τ, S
  rcases hFaτ with ⟨MFa, Mτ1, hMFa, hMτ1, hc1⟩
  rcases hFbτ with ⟨MFb, Mτ2, hMFb, hMτ2, hc2⟩
  rcases hτS with ⟨Mτ3, MS, hMτ3, hMS, hc3⟩
  letI := MFa.G.fintypeH
  letI := MFb.G.fintypeH
  letI := Mτ1.G.fintypeH
  letI := Mτ2.G.fintypeH
  letI := Mτ3.G.fintypeH
  letI := MS.G.fintypeH
  have hcFa : Fintype.card MFa.G.H = 2 * (3 * n - 4) := by
    have := (hasDim_mk_iff MFa (3 * n - 5)).mp (hMFa ▸ hFa)
    omega
  have hcFb : Fintype.card MFb.G.H = 2 * (3 * n - 4) := by
    have := (hasDim_mk_iff MFb (3 * n - 5)).mp (hMFb ▸ hFb)
    omega
  have hcS : Fintype.card MS.G.H = 2 * (3 * n - 3) := by
    have := (hasDim_mk_iff MS (3 * n - 4)).mp (hMS ▸ hS)
    omega
  have hτ12 : Fintype.card Mτ1.G.H = Fintype.card Mτ2.G.H :=
    card_H_markedEquiv (simplex_mk_eq_iff.mp (hMτ1.trans hMτ2.symm))
  have hτ13 : Fintype.card Mτ1.G.H = Fintype.card Mτ3.G.H :=
    card_H_markedEquiv (simplex_mk_eq_iff.mp (hMτ1.trans hMτ3.symm))
  have hle1 := (card_H_forestCollapse hc1).1
  have hle3 := (card_H_forestCollapse hc3).1
  have heven : Even (Fintype.card Mτ1.G.H) := by
    letI := Mτ1.G.decEqH
    letI : DecidableRel (EdgeRel Mτ1.G) := fun a b => by unfold EdgeRel; infer_instance
    letI : Fintype (Edge Mτ1.G) := Quotient.fintype ⟨EdgeRel Mτ1.G, edgeRel_equiv Mτ1.G⟩
    exact ⟨Fintype.card (Edge Mτ1.G), by have := two_mul_card_edge Mτ1.G; omega⟩
  rcases heven with ⟨e, he⟩
  have hcases : Fintype.card Mτ1.G.H = 2 * (3 * n - 4) ∨
      Fintype.card Mτ1.G.H = 2 * (3 * n - 3) := by omega
  rcases hcases with hlow | hhigh
  · have hEq1 : MarkedEquiv MFa Mτ1 := (card_H_forestCollapse hc1).2 (by omega)
    have hEq2 : MarkedEquiv MFb Mτ2 := (card_H_forestCollapse hc2).2 (by omega)
    have hFa_eq : Fa = τ := hMFa.symm.trans ((simplex_mk_eq_iff.mpr hEq1).trans hMτ1)
    have hFb_eq : Fb = τ := hMFb.symm.trans ((simplex_mk_eq_iff.mpr hEq2).trans hMτ2)
    exact hFab (hFa_eq.trans hFb_eq.symm)
  · have hEq3 : MarkedEquiv Mτ3 MS := (card_H_forestCollapse hc3).2 (by omega)
    have hτ_eq : τ = S := hMτ3.symm.trans ((simplex_mk_eq_iff.mpr hEq3).trans hMS)
    rw [hτ_eq] at hτj
    rcases hτj with ⟨MS', Mj, hMS', hMj, hcj⟩
    letI := MS'.G.fintypeH
    letI := Mj.G.fintypeH
    have hcS' : Fintype.card MS'.G.H = 2 * (3 * n - 3) := by
      have := (hasDim_mk_iff MS' (3 * n - 4)).mp (hMS' ▸ hS)
      omega
    have hle_j := (card_H_forestCollapse hcj).1
    have hmax_j := card_H_le_six_mul_sub_six Mj
    have hEq_j : MarkedEquiv MS' Mj := (card_H_forestCollapse hcj).2 (by omega)
    have hΔj_eq : Δ j = S :=
      hMj.symm.trans ((simplex_mk_eq_iff.mpr (markedEquiv_symm hEq_j)).trans hMS')
    exact hfirst j hj hΔj_eq

private lemma disproof_for_rank (k : ℕ) :
    ¬ SeparatesAdjacentMaximal (k + 3) ∧
    ¬ PathUniqueness (k + 3) ∧
    ¬ ExistsCoveringSequence (k + 3) := by
  let M0 := ladderMarked k 1 1
  let M1 := ladderMarked k 2 1
  let M2 := ladderMarked k 1 2
  let M12 := ladderMarked k 2 2
  let MF1 := ladderMarked k 0 1
  let MF2 := ladderMarked k 2 0
  let MF2p := ladderMarked k 1 0
  let MF1p := ladderMarked k 0 2
  let S0 : Simplex (k + 3) := Quot.mk _ M0
  let S1 : Simplex (k + 3) := Quot.mk _ M1
  let S2 : Simplex (k + 3) := Quot.mk _ M2
  let S12 : Simplex (k + 3) := Quot.mk _ M12
  let SF1 : Simplex (k + 3) := Quot.mk _ MF1
  let SF2 : Simplex (k + 3) := Quot.mk _ MF2
  let SF2p : Simplex (k + 3) := Quot.mk _ MF2p
  let SF1p : Simplex (k + 3) := Quot.mk _ MF1p
  -- Dimensions
  have hS0_max : IsMaximalSimplex (k + 3) S0 :=
    (hasDim_mk_iff M0 _).mpr (by change Fintype.card (LH k 1 1) = _; rw [card_LH]; simp; omega)
  have hS1_max : IsMaximalSimplex (k + 3) S1 :=
    (hasDim_mk_iff M1 _).mpr (by change Fintype.card (LH k 2 1) = _; rw [card_LH]; simp; omega)
  have hS2_max : IsMaximalSimplex (k + 3) S2 :=
    (hasDim_mk_iff M2 _).mpr (by change Fintype.card (LH k 1 2) = _; rw [card_LH]; simp; omega)
  have hS12_max : IsMaximalSimplex (k + 3) S12 :=
    (hasDim_mk_iff M12 _).mpr (by change Fintype.card (LH k 2 2) = _; rw [card_LH]; simp; omega)
  have hSF1_codim : IsCodimOneSimplex (k + 3) SF1 :=
    (hasDim_mk_iff MF1 _).mpr (by change Fintype.card (LH k 0 1) = _; rw [card_LH]; simp; omega)
  have hSF2_codim : IsCodimOneSimplex (k + 3) SF2 :=
    (hasDim_mk_iff MF2 _).mpr (by change Fintype.card (LH k 2 0) = _; rw [card_LH]; simp; omega)
  have hSF2p_codim : IsCodimOneSimplex (k + 3) SF2p :=
    (hasDim_mk_iff MF2p _).mpr (by change Fintype.card (LH k 1 0) = _; rw [card_LH]; simp; omega)
  have hSF1p_codim : IsCodimOneSimplex (k + 3) SF1p :=
    (hasDim_mk_iff MF1p _).mpr (by change Fintype.card (LH k 0 2) = _; rw [card_LH]; simp; omega)
  -- Face relations of the 4-cycle
  have hF1_S0 : IsFace SF1 S0 := ⟨MF1, M0, rfl, rfl, ladderCollapseP k 1 1 (by decide)⟩
  have hF1_S1 : IsFace SF1 S1 := ⟨MF1, M1, rfl, rfl, ladderCollapseP k 2 1 (by decide)⟩
  have hF2_S1 : IsFace SF2 S1 := ⟨MF2, M1, rfl, rfl, ladderCollapseQ k 2 1 (by decide)⟩
  have hF2_S12 : IsFace SF2 S12 := ⟨MF2, M12, rfl, rfl, ladderCollapseQ k 2 2 (by decide)⟩
  have hF1p_S12 : IsFace SF1p S12 := ⟨MF1p, M12, rfl, rfl, ladderCollapseP k 2 2 (by decide)⟩
  have hF1p_S2 : IsFace SF1p S2 := ⟨MF1p, M2, rfl, rfl, ladderCollapseP k 1 2 (by decide)⟩
  have hF2p_S2 : IsFace SF2p S2 := ⟨MF2p, M2, rfl, rfl, ladderCollapseQ k 1 2 (by decide)⟩
  have hF2p_S0 : IsFace SF2p S0 := ⟨MF2p, M0, rfl, rfl, ladderCollapseQ k 1 1 (by decide)⟩
  -- Distinctness via cycLen(x) and cycLen(w2)
  have hne_x : ∀ {pm₁ qm₁ pm₂ qm₂ : Fin 3},
      2 + (if pm₁ = 2 then 1 else 0) + (if qm₁ = 1 then 1 else 0) ≠
      2 + (if pm₂ = 2 then 1 else 0) + (if qm₂ = 1 then 1 else 0) →
      (Quot.mk _ (ladderMarked k pm₁ qm₁) : Simplex (k + 3)) ≠
        Quot.mk _ (ladderMarked k pm₂ qm₂) := by
    intro pm₁ qm₁ pm₂ qm₂ hne heq
    have hcl := cycLen_markedEquiv (simplex_mk_eq_iff.mp heq) (fgX k)
    simp only [ladderMarked, ladder_cycLen_x] at hcl
    exact hne hcl
  have hne_w2 : ∀ {pm₁ qm₁ pm₂ qm₂ : Fin 3},
      4 + 2 * k + 2 * (if pm₁ = 2 then 1 else 0) + 2 * (if qm₁ = 2 then 1 else 0) ≠
      4 + 2 * k + 2 * (if pm₂ = 2 then 1 else 0) + 2 * (if qm₂ = 2 then 1 else 0) →
      (Quot.mk _ (ladderMarked k pm₁ qm₁) : Simplex (k + 3)) ≠
        Quot.mk _ (ladderMarked k pm₂ qm₂) := by
    intro pm₁ qm₁ pm₂ qm₂ hne heq
    have hcl := cycLen_markedEquiv (simplex_mk_eq_iff.mp heq) (fgW2 k)
    simp only [ladderMarked, ladder_cycLen_w2] at hcl
    exact hne hcl
  have hne_dim : ∀ {σ τ : Simplex (k + 3)},
      IsMaximalSimplex (k + 3) σ → IsCodimOneSimplex (k + 3) τ → σ ≠ τ := by
    intro σ τ h1 h2 heq
    subst heq
    rcases h1 with ⟨A, hA, hcA⟩
    rcases h2 with ⟨B, hB, hcB⟩
    have := card_H_markedEquiv (simplex_mk_eq_iff.mp (hA.trans hB.symm))
    omega
  have hS0_S1 : S0 ≠ S1 := hne_x (by decide)
  have hS0_S2 : S0 ≠ S2 := hne_x (by decide)
  have hS0_S12 : S0 ≠ S12 := hne_w2 (by simp; omega)
  have hS1_S2 : S1 ≠ S2 := hne_x (by decide)
  have hS1_S12 : S1 ≠ S12 := hne_x (by decide)
  have hS2_S12 : S2 ≠ S12 := hne_x (by decide)
  have hF1_F2 : SF1 ≠ SF2 := hne_w2 (by simp)
  have hF1_F2p : SF1 ≠ SF2p := hne_x (by decide)
  have hF2_F1p : SF2 ≠ SF1p := hne_x (by decide)
  have hF2p_F1p : SF2p ≠ SF1p := hne_w2 (by simp)
  -- Non-faces of S0 (for SeparatesAdjacentMaximal)
  have hnot_face_max : ∀ {M : MarkedGraph (k + 3)},
      IsMaximalSimplex (k + 3) (Quot.mk _ M) →
      (Quot.mk _ M : Simplex (k + 3)) ≠ S0 → ¬ IsFace (Quot.mk _ M) S0 := by
    intro M hM hne hf
    rcases hf with ⟨A, B, hA, hB, hcol⟩
    letI := A.G.fintypeH; letI := B.G.fintypeH
    have hcA := (hasDim_mk_iff A _).mp (hA ▸ hM)
    have hcB := (hasDim_mk_iff B _).mp (hB ▸ hS0_max)
    have heq := (card_H_forestCollapse hcol).2 (by omega)
    exact hne (hA.symm.trans ((simplex_mk_eq_iff.mpr heq).trans hB))
  have hnot_F2_S0 : ¬ IsFace SF2 S0 := fun hf => by
    have hle := cycLen_isFace_le hf (fgW2 k)
    simp [MF2, M0, ladderMarked, ladder_cycLen_w2] at hle
  have hnot_F1p_S0 : ¬ IsFace SF1p S0 := fun hf => by
    have hle := cycLen_isFace_le hf (fgW2 k)
    simp [MF1p, M0, ladderMarked, ladder_cycLen_w2] at hle
  -- 1. Refute SeparatesAdjacentMaximal (k + 3)
  refine ⟨?_, ?_, ?_⟩
  · intro hsep
    have hadj1 : IsAdjacentMaximal (k + 3) S0 S1 :=
      ⟨hS0_max, hS1_max, hS0_S1, SF1, hSF1_codim, hF1_S0, hF1_S1⟩
    have hadj2 : IsAdjacentMaximal (k + 3) S0 S2 :=
      ⟨hS0_max, hS2_max, hS0_S2, SF2p, hSF2p_codim, hF2p_S0, hF2p_S2⟩
    have hpath : IsSimpleTopPath (k + 3) S1 S2 [S1, SF2, S12, SF1p, S2] := by
      refine ⟨?_, rfl, rfl, ?_⟩
      · simp [List.nodup_cons, hS1_S12, hS1_S2, hS2_S12.symm, hF2_F1p,
          hne_dim hS1_max hSF2_codim, hne_dim hS1_max hSF1p_codim,
          (hne_dim hS12_max hSF2_codim).symm, (hne_dim hS2_max hSF2_codim).symm,
          hne_dim hS12_max hSF1p_codim, (hne_dim hS2_max hSF1p_codim).symm]
      · exact ⟨Or.inl ⟨hS1_max, hSF2_codim, hF2_S1⟩,
          Or.inr ⟨hSF2_codim, hS12_max, hF2_S12⟩,
          Or.inl ⟨hS12_max, hSF1p_codim, hF1p_S12⟩,
          Or.inr ⟨hSF1p_codim, hS2_max, hF1p_S2⟩, trivial⟩
    rcases hsep S0 S1 S2 hadj1 hadj2 hS1_S2 [S1, SF2, S12, SF1p, S2] hpath with ⟨s, hs, hfs⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact hnot_face_max hS1_max hS0_S1.symm hfs
    · exact hnot_F2_S0 hfs
    · exact hnot_face_max hS12_max hS0_S12.symm hfs
    · exact hnot_F1p_S0 hfs
    · exact hnot_face_max hS2_max hS0_S2.symm hfs
  -- 2. Refute PathUniqueness (k + 3)
  · intro huniq
    have hp1 : IsSimpleTopPath (k + 3) S0 S12 [S0, SF1, S1, SF2, S12] := by
      refine ⟨?_, rfl, rfl, ?_⟩
      · simp [List.nodup_cons, hS0_S1, hS0_S12, hS1_S12, hF1_F2,
          hne_dim hS0_max hSF1_codim, hne_dim hS0_max hSF2_codim,
          (hne_dim hS1_max hSF1_codim).symm, (hne_dim hS12_max hSF1_codim).symm,
          hne_dim hS1_max hSF2_codim, (hne_dim hS12_max hSF2_codim).symm]
      · exact ⟨Or.inl ⟨hS0_max, hSF1_codim, hF1_S0⟩,
          Or.inr ⟨hSF1_codim, hS1_max, hF1_S1⟩,
          Or.inl ⟨hS1_max, hSF2_codim, hF2_S1⟩,
          Or.inr ⟨hSF2_codim, hS12_max, hF2_S12⟩, trivial⟩
    have hp2 : IsSimpleTopPath (k + 3) S0 S12 [S0, SF2p, S2, SF1p, S12] := by
      refine ⟨?_, rfl, rfl, ?_⟩
      · simp [List.nodup_cons, hS0_S2, hS0_S12, hS2_S12, hF2p_F1p,
          hne_dim hS0_max hSF2p_codim, hne_dim hS0_max hSF1p_codim,
          (hne_dim hS2_max hSF2p_codim).symm, (hne_dim hS12_max hSF2p_codim).symm,
          hne_dim hS2_max hSF1p_codim, (hne_dim hS12_max hSF1p_codim).symm]
      · exact ⟨Or.inl ⟨hS0_max, hSF2p_codim, hF2p_S0⟩,
          Or.inr ⟨hSF2p_codim, hS2_max, hF2p_S2⟩,
          Or.inl ⟨hS2_max, hSF1p_codim, hF1p_S2⟩,
          Or.inr ⟨hSF1p_codim, hS12_max, hF1p_S12⟩, trivial⟩
    have heq := huniq S0 S12 hS0_max hS12_max _ _ hp1 hp2
    have h2 : SF1 = SF2p := by
      have := congrArg (fun L => L.tail.head?) heq
      simpa using this
    exact hF1_F2p h2
  -- 3. Refute ExistsCoveringSequence (k + 3)
  · rintro ⟨Δ, hcov, hshare⟩
    have happear : ∀ S : Simplex (k + 3), IsMaximalSimplex (k + 3) S → ∃ i, Δ i = S := by
      intro S hS
      rcases hcov S with ⟨i, hi⟩
      rcases hi with ⟨A, B, hA, hB, hcol⟩
      letI := A.G.fintypeH; letI := B.G.fintypeH
      have hcA := (hasDim_mk_iff A _).mp (hA ▸ hS)
      have hle := (card_H_forestCollapse hcol).1
      have hmax := card_H_le_six_mul_sub_six B
      have heq := (card_H_forestCollapse hcol).2 (by omega)
      exact ⟨i, hB.symm.trans ((simplex_mk_eq_iff.mpr (markedEquiv_symm heq)).trans hA)⟩
    classical
    let i0 := Nat.find (happear S0 hS0_max)
    let i1 := Nat.find (happear S1 hS1_max)
    let i2 := Nat.find (happear S2 hS2_max)
    let i12 := Nat.find (happear S12 hS12_max)
    have hΔ0 : Δ i0 = S0 := Nat.find_spec (happear S0 hS0_max)
    have hΔ1 : Δ i1 = S1 := Nat.find_spec (happear S1 hS1_max)
    have hΔ2 : Δ i2 = S2 := Nat.find_spec (happear S2 hS2_max)
    have hΔ12 : Δ i12 = S12 := Nat.find_spec (happear S12 hS12_max)
    have hf0 : ∀ j < i0, Δ j ≠ S0 := fun j hj => Nat.find_min (happear S0 hS0_max) hj
    have hf1 : ∀ j < i1, Δ j ≠ S1 := fun j hj => Nat.find_min (happear S1 hS1_max) hj
    have hf2 : ∀ j < i2, Δ j ≠ S2 := fun j hj => Nat.find_min (happear S2 hS2_max) hj
    have hf12 : ∀ j < i12, Δ j ≠ S12 := fun j hj => Nat.find_min (happear S12 hS12_max) hj
    have hi01 : i0 ≠ i1 := fun h => hS0_S1 (hΔ0.symm.trans (h ▸ hΔ1))
    have hi02 : i0 ≠ i2 := fun h => hS0_S2 (hΔ0.symm.trans (h ▸ hΔ2))
    have hi012 : i0 ≠ i12 := fun h => hS0_S12 (hΔ0.symm.trans (h ▸ hΔ12))
    have hi12 : i1 ≠ i2 := fun h => hS1_S2 (hΔ1.symm.trans (h ▸ hΔ2))
    have hi112 : i1 ≠ i12 := fun h => hS1_S12 (hΔ1.symm.trans (h ▸ hΔ12))
    have hi212 : i2 ≠ i12 := fun h => hS2_S12 (hΔ2.symm.trans (h ▸ hΔ12))
    let m := max (max i0 i1) (max i2 i12)
    have hm1 : 1 ≤ m := by omega
    rcases hshare m hm1 with ⟨τ, hτ⟩
    have hm_cases : m = i0 ∨ m = i1 ∨ m = i2 ∨ m = i12 := by omega
    rcases hm_cases with h | h | h | h
    · exact no_single_shared_face (by omega) Δ m S0 SF1 SF2p hS0_max hSF1_codim hSF2p_codim
        hF1_F2p hF1_S0 hF2p_S0 (h ▸ hΔ0) (h ▸ hf0) i1 i2 (by omega) (by omega)
        (hΔ1 ▸ hF1_S1) (hΔ2 ▸ hF2p_S2) τ hτ
    · exact no_single_shared_face (by omega) Δ m S1 SF1 SF2 hS1_max hSF1_codim hSF2_codim
        hF1_F2 hF1_S1 hF2_S1 (h ▸ hΔ1) (h ▸ hf1) i0 i12 (by omega) (by omega)
        (hΔ0 ▸ hF1_S0) (hΔ12 ▸ hF2_S12) τ hτ
    · exact no_single_shared_face (by omega) Δ m S2 SF2p SF1p hS2_max hSF2p_codim hSF1p_codim
        hF2p_F1p hF2p_S2 hF1p_S2 (h ▸ hΔ2) (h ▸ hf2) i0 i12 (by omega) (by omega)
        (hΔ0 ▸ hF2p_S0) (hΔ12 ▸ hF1p_S12) τ hτ
    · exact no_single_shared_face (by omega) Δ m S12 SF2 SF1p hS12_max hSF2_codim hSF1p_codim
        hF2_F1p hF2_S12 hF1p_S12 (h ▸ hΔ12) (h ▸ hf12) i1 i2 (by omega) (by omega)
        (hΔ1 ▸ hF2_S1) (hΔ2 ▸ hF1p_S2) τ hτ

theorem not_main_stmt :
    ¬ (∃ n : ℕ, 3 ≤ n ∧
        (SeparatesAdjacentMaximal n ∨ PathUniqueness n ∨ ExistsCoveringSequence n)) := by
  rintro ⟨n, hn, h⟩
  have h3 : n = (n - 3) + 3 := by omega
  rw [h3] at h
  rcases disproof_for_rank (n - 3) with ⟨h1, h2, h3'⟩
  rcases h with h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3' h

end FinalDisproof

end MO343981Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343981.main) :=
  MO343981Proof.not_main_stmt
