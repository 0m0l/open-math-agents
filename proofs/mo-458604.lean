import OMAStatements.S_mo_458604
import Mathlib

-- Problem: mo-458604
-- Upstream: https://mathoverflow.net/questions/458604
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

universe u


namespace OMA.Aux_mo_458604
open OMA.S_mo_458604

lemma comp (f : Formula) (r s : Nat → Nat) :
    (f.rename r).rename s = f.rename (fun i => s (r i)) := by
  have lift (r s : Nat → Nat) :
      (fun i => liftRen s (liftRen r i)) = liftRen (fun i => s (r i)) := by
    funext i
    cases i <;> rfl
  induction f generalizing r s <;> simp only [Formula.rename, *]

lemma bound {f : Formula} {n : Nat} (h : FreeBound n f) (r s : Nat → Nat)
    (e : ∀ i, i < n → r i = s i) : f.rename r = f.rename s := by
  induction f generalizing n r s <;> simp only [FreeBound] at h <;> simp only [Formula.rename]
  · rw [e _ h.1, e _ h.2]
  · rw [e _ h.1, e _ h.2]
  all_goals first
    | rename_i _ _ ih jh
      rw [ih h.1 r s e, jh h.2 r s e]
    | rename_i _ ih
      rw [ih h (liftRen r) (liftRen s) (by
        intro i hi
        cases i with
        | zero => rfl
        | succ i => exact congrArg Nat.succ (e i (Nat.lt_of_succ_lt_succ hi)))]

lemma one {f : Formula} (h : FreeBound 1 f) (x : Nat) (r : Nat → Nat) :
    (app1 f x).rename r = app1 f (r x) := by
  unfold app1
  rw [comp]
  apply bound h
  intro i hi
  interval_cases i
  rfl

lemma three {f : Formula} (h : FreeBound 3 f) (x y z : Nat) (r : Nat → Nat) :
    (app3 f x y z).rename r = app3 f (r x) (r y) (r z) := by
  unfold app3
  rw [comp]
  apply bound h
  intro i hi
  interval_cases i <;> rfl

lemma transport {T U : Formula → Prop} (ht : ∀ f, T f → U f)
    {Γ Δ : List Formula} {f : Formula} (p : IPrf T Γ f) (sub : Γ ⊆ Δ) :
    IPrf U Δ f := by
  induction p generalizing Δ with
  | ax h => exact .ax (ht _ h)
  | hyp h => exact .hyp (sub h)
  | impI _ ih => exact .impI (ih (List.cons_subset_cons _ sub))
  | impE _ _ i j => exact .impE (i sub) (j sub)
  | conjI _ _ i j => exact .conjI (i sub) (j sub)
  | conjEL _ i => exact .conjEL (i sub)
  | conjER _ i => exact .conjER (i sub)
  | disjIL _ i => exact .disjIL (i sub)
  | disjIR _ i => exact .disjIR (i sub)
  | disjE _ _ _ i j k => exact .disjE (i sub) (j (List.cons_subset_cons _ sub)) (k (List.cons_subset_cons _ sub))
  | botE _ i => exact .botE (i sub)
  | allI _ i => exact .allI (i (List.map_subset _ sub))
  | allE s _ i => exact .allE s (i sub)
  | exI s _ i => exact .exI s (i sub)
  | exE _ _ i j => exact .exE (i sub) (j (List.cons_subset_cons _ (List.map_subset _ sub)))
  | eqRefl x => exact .eqRefl x
  | eqSubst x y f _ _ i j => exact .eqSubst x y f (i sub) (j sub)

lemma equivPrf {T : Formula → Prop} (em : ∀ f : Formula, IPrf T [] f.lem)
    {Γ : List Formula} {f : Formula} : CPrf T Γ f ↔ IPrf T Γ f := by
  constructor
  · intro p
    induction p with
    | lemAx f => exact transport (fun _ h => h) (em f) (List.nil_subset _)
    | ax h => exact .ax h
    | hyp h => exact .hyp h
    | impI _ ih => exact .impI ih
    | impE _ _ i j => exact .impE i j
    | conjI _ _ i j => exact .conjI i j
    | conjEL _ i => exact .conjEL i
    | conjER _ i => exact .conjER i
    | disjIL _ i => exact .disjIL i
    | disjIR _ i => exact .disjIR i
    | disjE _ _ _ i j k => exact .disjE i j k
    | botE _ i => exact .botE i
    | allI _ i => exact .allI i
    | allE s _ i => exact .allE s i
    | exI s _ i => exact .exI s i
    | exE _ _ i j => exact .exE i j
    | eqRefl x => exact .eqRefl x
    | eqSubst x y f _ _ i j => exact .eqSubst x y f i j
  · intro p
    induction p with
    | ax h => exact .ax h
    | hyp h => exact .hyp h
    | impI _ ih => exact .impI ih
    | impE _ _ i j => exact .impE i j
    | conjI _ _ i j => exact .conjI i j
    | conjEL _ i => exact .conjEL i
    | conjER _ i => exact .conjER i
    | disjIL _ i => exact .disjIL i
    | disjIR _ i => exact .disjIR i
    | disjE _ _ _ i j k => exact .disjE i j k
    | botE _ i => exact .botE i
    | allI _ i => exact .allI i
    | allE s _ i => exact .allE s i
    | exI s _ i => exact .exI s i
    | exE _ _ i j => exact .exE i j
    | eqRefl x => exact .eqRefl x
    | eqSubst x y f _ _ i j => exact .eqSubst x y f i j

lemma fetch {T : Formula → Prop} {Γ : List Formula} {f : Formula}
    (i : Nat) (hi : i < Γ.length)
    (k : IPrf T Γ Γ[i] → IPrf T Γ f) : IPrf T Γ f :=
  k (.hyp (List.getElem_mem hi))

lemma useProof {T : Formula → Prop} {Γ : List Formula} {f g : Formula}
    (p : IPrf T Γ f) (k : IPrf T Γ f → IPrf T Γ g) : IPrf T Γ g := k p

lemma games (G : GameSpec) (sets : IPrf IZF [] (playSetExists G))
    (play : IPrf IZF [] (playable G)) (q : Formula) :
    IPrf (IZF_plus_AD G) [] q.lem := by
  have inc : ∀ f, IZF f → IZF_plus_AD G f := fun _ h => .inl h
  have live (Γ) := transport inc play (List.nil_subset Γ)
  -- The two shifts reserve variables for the play set and the element tested by separation.
  have sep (Γ) : IPrf (IZF_plus_AD G) Γ (axSep (shift1 (shift1 q))) :=
    .ax (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl⟩))))))))
  have ad (Γ) : IPrf (IZF_plus_AD G) Γ (AD_axiom G) := .ax (.inr rfl)
  refine IPrf.exE (transport inc sets (List.nil_subset [])) ?_
  refine IPrf.exE (IPrf.allE 0 (sep _)) ?_
  refine useProof (IPrf.allE 0 (ad _)) ?_
  intro d
  simp only [Formula.iff, Formula.neg, List.map_cons, List.map_nil, shift1, subst0, Formula.rename,
      one G.playMem_bound, one G.aliceStratMem_bound, one G.bobStratMem_bound,
      three G.outcomeRel_bound, comp, liftRen, Nat.reduceAdd] at d
  simp only [Formula.iff, Formula.lem, Formula.neg, List.map_cons, List.map_nil, shift1,
      Formula.rename, one G.playMem_bound, comp, liftRen, Nat.reduceAdd]
  refine IPrf.disjE (IPrf.impE d ?_) ?_ ?_
  · apply IPrf.allI
    apply IPrf.impI
    simp only [List.map_cons, List.map_nil, shift1, Formula.rename, one G.playMem_bound, comp,
      liftRen, Nat.reduceAdd]
    refine fetch 1 (by simp) ?_
    intro s
    dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at s
    refine fetch 2 (by simp) ?_
    intro p
    dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at p
    have a := s.allE 0
    have b := p.allE 0
    simp only [subst0, Formula.rename, one G.playMem_bound, comp] at a b
    exact b.conjEL.impE (a.conjEL.impE (.hyp (by simp))).conjEL
  -- Against a winning Alice, any Bob strategy gives an outcome in the separated set.
  · refine fetch 0 (by simp) ?_
    intro w
    dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at w
    refine IPrf.exE w ?_
    simp only [List.map_cons, List.map_nil, shift1, Formula.rename, one G.playMem_bound,
      one G.aliceStratMem_bound, one G.bobStratMem_bound, three G.outcomeRel_bound, comp, liftRen,
      Nat.reduceAdd]
    refine IPrf.exE (live _).conjEL.conjER ?_
    simp only [List.map_cons, List.map_nil, shift1, Formula.rename, one G.playMem_bound,
      one G.aliceStratMem_bound, one G.bobStratMem_bound, three G.outcomeRel_bound, comp, liftRen,
      Nat.reduceAdd]
    refine fetch 0 (by simp) ?_
    intro b
    dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at b
    refine fetch 1 (by simp) ?_
    intro a
    dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at a
    refine useProof (live _).conjER ?_
    intro l
    have h := l.allE 1
    simp only [subst0, Formula.rename, one G.playMem_bound, one G.aliceStratMem_bound,
      one G.bobStratMem_bound, three G.outcomeRel_bound, liftRen, Nat.reduceAdd] at h
    have t := (h.impE a.conjEL).allE 0
    simp only [subst0, Formula.rename, one G.playMem_bound, one G.bobStratMem_bound,
      three G.outcomeRel_bound, liftRen, Nat.reduceAdd] at t
    refine IPrf.exE (t.impE b) ?_
    simp only [List.map_cons, List.map_nil, shift1, Formula.rename, one G.playMem_bound,
      one G.aliceStratMem_bound, one G.bobStratMem_bound, three G.outcomeRel_bound, comp, liftRen,
      Nat.reduceAdd]
    refine fetch 0 (by simp) ?_
    intro o
    dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at o
    refine fetch 1 (by simp) ?_
    intro y
    dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at y
    refine fetch 2 (by simp) ?_
    intro x
    dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at x
    refine fetch 4 (by simp) ?_
    intro s
    dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at s
    have win := x.conjER.allE 1
    simp only [subst0, Formula.rename, one G.playMem_bound, one G.bobStratMem_bound,
      three G.outcomeRel_bound, liftRen, Nat.reduceAdd] at win
    have res := (win.impE y).allE 0
    have cut := s.allE 0
    simp only [subst0, Formula.rename, one G.playMem_bound, three G.outcomeRel_bound, comp] at res cut
    exact .disjIL (cut.conjEL.impE ((res.impE o.conjEL).impE o.conjER)).conjER
  -- Against a winning Bob, assuming q puts the outcome in the set and yields a contradiction.
  · refine fetch 0 (by simp) ?_
    intro w
    dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at w
    refine IPrf.exE w ?_
    simp only [List.map_cons, List.map_nil, shift1, Formula.rename, one G.playMem_bound,
      one G.aliceStratMem_bound, one G.bobStratMem_bound, three G.outcomeRel_bound, comp, liftRen,
      Nat.reduceAdd]
    refine IPrf.exE (live _).conjEL.conjEL ?_
    simp only [List.map_cons, List.map_nil, shift1, Formula.rename, one G.playMem_bound,
      one G.aliceStratMem_bound, one G.bobStratMem_bound, three G.outcomeRel_bound, comp, liftRen,
      Nat.reduceAdd]
    refine fetch 0 (by simp) ?_
    intro b
    dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at b
    refine fetch 1 (by simp) ?_
    intro a
    dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at a
    refine useProof (live _).conjER ?_
    intro l
    have h := l.allE 0
    simp only [subst0, Formula.rename, one G.playMem_bound, one G.aliceStratMem_bound,
      one G.bobStratMem_bound, three G.outcomeRel_bound, liftRen, Nat.reduceAdd] at h
    have t := (h.impE b).allE 1
    simp only [subst0, Formula.rename, one G.playMem_bound, one G.bobStratMem_bound,
      three G.outcomeRel_bound, liftRen, Nat.reduceAdd] at t
    refine IPrf.exE (t.impE a.conjEL) ?_
    simp only [List.map_cons, List.map_nil, shift1, Formula.rename, one G.playMem_bound,
      one G.aliceStratMem_bound, one G.bobStratMem_bound, three G.outcomeRel_bound, comp, liftRen,
      Nat.reduceAdd]
    apply IPrf.disjIR
    apply IPrf.impI
    refine fetch 1 (by simp) ?_
    intro o
    dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at o
    refine fetch 2 (by simp) ?_
    intro y
    dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at y
    refine fetch 3 (by simp) ?_
    intro x
    dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at x
    refine fetch 5 (by simp) ?_
    intro s
    dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at s
    refine fetch 6 (by simp) ?_
    intro p
    dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at p
    have win := x.conjER.allE 1
    simp only [subst0, Formula.rename, one G.playMem_bound, one G.aliceStratMem_bound,
      three G.outcomeRel_bound, liftRen, Nat.reduceAdd] at win
    have res := (win.impE y).allE 0
    have cut := s.allE 0
    have space := p.allE 0
    simp only [subst0, Formula.rename, one G.playMem_bound, three G.outcomeRel_bound,
      comp] at res cut space
    exact ((res.impE o.conjEL).impE o.conjER).impE
      (cut.conjER.impE (.conjI (space.conjER.impE o.conjEL) (.hyp (by simp))))

lemma collapse {X : Type*} {C : GameClock} (h : AD X C) (P : Prop) : P ∨ ¬ P := by
  rcases h (fun _ => P) with ⟨s, w⟩ | ⟨t, w⟩
  · exact .inl (w s)
  · exact .inr (w t)

end OMA.Aux_mo_458604

open OMA.S_mo_458604 OMA.Aux_mo_458604

theorem OMA.solution : type_of% @OMA.S_mo_458604.main := by
  refine ⟨?_, fun _ _ _ h => collapse h, fun _ _ h => collapse h, ?_⟩
  · intro X C s t i
    unfold outcome
    rw [WellFounded.fix_eq]
  · intro G sets play
    have h := games G sets play
    exact ⟨h, fun _ => equivPrf h, equivPrf h⟩
