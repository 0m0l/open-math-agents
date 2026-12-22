import OMAStatements.S_mo_152034

/-!
# Proof of MathOverflow 152034: Minimal Set of 2-2 Pachner Move Null Sequences

We prove all four conjuncts of `OMA.S_mo_152034.main` constructively (zero `Classical.choice`):
- **Section 1**: General move-sequence algebra, inverses, and lifted congruence/naturality lemmas.
- **Section 2**: Planar completeness (Mac Lane Pentagon coherence via right-comb normalization).
- **Section 3**: Planar and nonplanar minimality/independence (via Pachner-step parity and swap parity).
- **Section 4**: Nonplanar completeness (Mac Lane symmetric monoidal coherence via reduction to
  adjacent transpositions on right-combs and Coxeter completeness of $S_n$).
-/

namespace OMA.S_mo_152034

/-! ## Section 1: Move-Sequence Algebra, Inverses, and Naturality -/

private def castEnd {T : Type} {Step : T → T → Type} {a b c : T}
    (h : b = c) (p : MoveSeq Step a b) : MoveSeq Step a c :=
  h ▸ p

private theorem castEnd_trans {T : Type} {Step : T → T → Type} {a b c d : T}
    (h1 : b = c) (h2 : c = d) (p : MoveSeq Step a b) :
    castEnd h2 (castEnd h1 p) = castEnd (h1.trans h2) p := by
  cases h1; cases h2; rfl

private theorem seqAppend_castEnd {T : Type} {Step : T → T → Type} {a b c c' : T}
    (h : c = c') (p : MoveSeq Step a b) (q : MoveSeq Step b c) :
    seqAppend p (castEnd h q) = castEnd h (seqAppend p q) := by
  cases h; rfl

private theorem mapRightS_castEnd {α : Type} (x : BTree α) {a b b' : BTree α}
    (h : b = b') (p : MoveSeq SymPachnerStep a b) :
    mapRightS x (castEnd h p) = castEnd (congrArg (BTree.node x) h) (mapRightS x p) := by
  cases h; rfl

private theorem planar_castEnd {α : Type} {u : Bool} {a b c : BTree α}
    (h : b = c) {p q : MoveSeq PachnerStep a b} (heq : PlanarEquiv u p q) :
    PlanarEquiv u (castEnd h p) (castEnd h q) := by
  cases h; exact heq

private theorem sym_castEnd {α : Type} {u : Bool} {a b c : BTree α}
    (h : b = c) {p q : MoveSeq SymPachnerStep a b} (heq : SymEquiv u p q) :
    SymEquiv u (castEnd h p) (castEnd h q) := by
  cases h; exact heq

private theorem castEnd_irrel {T : Type} {Step : T → T → Type} {a b c : T}
    (h1 h2 : b = c) (p : MoveSeq Step a b) :
    castEnd h1 p = castEnd h2 p := rfl

private theorem seqAppend_nil {T : Type} {Step : T → T → Type} {t1 t2 : T}
    (p : MoveSeq Step t1 t2) : seqAppend p (.nil t2) = p := by
  induction p with
  | nil _ => rfl
  | cons s p ih => simp only [seqAppend, ih]

private theorem seqAppend_assoc {T : Type} {Step : T → T → Type} {t1 t2 t3 t4 : T}
    (p : MoveSeq Step t1 t2) (q : MoveSeq Step t2 t3) (r : MoveSeq Step t3 t4) :
    seqAppend (seqAppend p q) r = seqAppend p (seqAppend q r) := by
  induction p with
  | nil _ => rfl
  | cons s p ih => simp only [seqAppend, ih]

private theorem mapRightP_append {α : Type} (a : BTree α) {b1 b2 b3 : BTree α}
    (p : MoveSeq PachnerStep b1 b2) (q : MoveSeq PachnerStep b2 b3) :
    mapRightP a (seqAppend p q) = seqAppend (mapRightP a p) (mapRightP a q) := by
  induction p with
  | nil _ => rfl
  | cons s p ih => simp only [seqAppend, mapRightP, ih]

private theorem mapLeftS_append {α : Type} {a1 a2 a3 : BTree α} (b : BTree α)
    (p : MoveSeq SymPachnerStep a1 a2) (q : MoveSeq SymPachnerStep a2 a3) :
    mapLeftS b (seqAppend p q) = seqAppend (mapLeftS b p) (mapLeftS b q) := by
  induction p with
  | nil _ => rfl
  | cons s p ih => simp only [seqAppend, mapLeftS, ih]

private theorem mapRightS_append {α : Type} (a : BTree α) {b1 b2 b3 : BTree α}
    (p : MoveSeq SymPachnerStep b1 b2) (q : MoveSeq SymPachnerStep b2 b3) :
    mapRightS a (seqAppend p q) = seqAppend (mapRightS a p) (mapRightS a q) := by
  induction p with
  | nil _ => rfl
  | cons s p ih => simp only [seqAppend, mapRightS, ih]

private def invStepP {α : Type} : {a b : BTree α} → PachnerStep a b → PachnerStep b a
  | _, _, .assocR a b c => .assocL a b c
  | _, _, .assocL a b c => .assocR a b c
  | _, _, .left b s => .left b (invStepP s)
  | _, _, .right a s => .right a (invStepP s)

private def invSeqP {α : Type} : {a b : BTree α} → MoveSeq PachnerStep a b → MoveSeq PachnerStep b a
  | _, _, .nil t => .nil t
  | _, _, .cons s p => seqAppend (invSeqP p) (singleMove (invStepP s))

private theorem planar_step_inv {α : Type} (u : Bool) {a b : BTree α} (s : PachnerStep a b) :
    PlanarEquiv u (seqAppend (singleMove s) (singleMove (invStepP s))) (.nil a) := by
  induction s with
  | assocR x y z => exact .invRL x y z
  | assocL x y z => exact .invLR x y z
  | left y s ih => exact .congLeft y ih
  | right x s ih => exact .congRight x ih

private theorem planar_cancel_right {α : Type} (u : Bool) {a b : BTree α}
    (p : MoveSeq PachnerStep a b) :
    PlanarEquiv u (seqAppend p (invSeqP p)) (.nil a) := by
  induction p with
  | nil t => exact .refl (.nil t)
  | cons s p ih =>
      simp only [invSeqP]
      have h1 : seqAppend (.cons s p) (seqAppend (invSeqP p) (singleMove (invStepP s))) =
          seqAppend (singleMove s) (seqAppend (seqAppend p (invSeqP p)) (singleMove (invStepP s))) := by
        simp only [singleMove, seqAppend, seqAppend_assoc]
      rw [h1]
      refine .trans (.congAppend (.refl _) (.congAppend ih (.refl _))) ?_
      exact planar_step_inv u s

private theorem planar_inv_step_invol {α : Type} {a b : BTree α} (s : PachnerStep a b) :
    invStepP (invStepP s) = s := by
  induction s with
  | assocR _ _ _ => rfl
  | assocL _ _ _ => rfl
  | left _ _ ih => simp only [invStepP, ih]
  | right _ _ ih => simp only [invStepP, ih]

private theorem planar_inv_step_cancel {α : Type} (u : Bool) {a b : BTree α} (s : PachnerStep a b) :
    PlanarEquiv u (seqAppend (singleMove (invStepP s)) (singleMove s)) (.nil b) := by
  have h := planar_step_inv u (invStepP s)
  rwa [planar_inv_step_invol] at h

private theorem planar_cancel_left {α : Type} (u : Bool) {a b : BTree α}
    (p : MoveSeq PachnerStep a b) :
    PlanarEquiv u (seqAppend (invSeqP p) p) (.nil b) := by
  induction p with
  | nil t => exact .refl (.nil t)
  | cons s p ih =>
      simp only [invSeqP]
      rw [seqAppend_assoc]
      have h1 : seqAppend (singleMove (invStepP s)) (.cons s p) =
          seqAppend (seqAppend (singleMove (invStepP s)) (singleMove s)) p := by
        simp only [singleMove, seqAppend]
      rw [h1]
      refine .trans (.congAppend (.refl _) (.congAppend (planar_inv_step_cancel u s) (.refl _))) ?_
      exact ih

private theorem planar_cancel_r_of_eq {α : Type} (u : Bool) {a b c : BTree α}
    {p1 p2 : MoveSeq PachnerStep a b} (q : MoveSeq PachnerStep b c)
    (h : PlanarEquiv u (seqAppend p1 q) (seqAppend p2 q)) :
    PlanarEquiv u p1 p2 := by
  have h1 : PlanarEquiv u (seqAppend (seqAppend p1 q) (invSeqP q))
      (seqAppend (seqAppend p2 q) (invSeqP q)) :=
    .congAppend h (.refl _)
  rw [seqAppend_assoc, seqAppend_assoc] at h1
  have hl : PlanarEquiv u (seqAppend p1 (seqAppend q (invSeqP q))) p1 := by
    have := PlanarEquiv.congAppend (.refl p1) (planar_cancel_right u q)
    rwa [seqAppend_nil] at this
  have hr : PlanarEquiv u (seqAppend p2 (seqAppend q (invSeqP q))) p2 := by
    have := PlanarEquiv.congAppend (.refl p2) (planar_cancel_right u q)
    rwa [seqAppend_nil] at this
  exact .trans (.symm hl) (.trans h1 hr)

private theorem planar_comm_step_seq {α : Type} (u : Bool) {a a' b b' : BTree α}
    (s : PachnerStep a a') (q : MoveSeq PachnerStep b b') :
    PlanarEquiv u (seqAppend (singleMove (PachnerStep.left b s)) (mapRightP a' q))
      (seqAppend (mapRightP a q) (singleMove (PachnerStep.left b' s))) := by
  induction q with
  | nil _ =>
      simp only [mapRightP, seqAppend, seqAppend_nil]
      exact .refl _
  | @cons b1 b2 b3 s2 q ih =>
      have h1 : seqAppend (singleMove (PachnerStep.left b1 s)) (mapRightP a' (.cons s2 q)) =
          seqAppend (seqAppend (singleMove (PachnerStep.left b1 s)) (singleMove (PachnerStep.right a' s2)))
            (mapRightP a' q) := rfl
      rw [h1]
      refine .trans (.congAppend (.comm s s2) (.refl _)) ?_
      exact .congAppend (.refl (singleMove (PachnerStep.right a s2))) ih

private theorem planar_nat3_seq {α : Type} (u : Bool) (a b : BTree α) {c c' : BTree α}
    (p : MoveSeq PachnerStep c c') :
    PlanarEquiv u
      (seqAppend (mapRightP (BTree.node a b) p) (singleMove (PachnerStep.assocR a b c')))
      (seqAppend (singleMove (PachnerStep.assocR a b c)) (mapRightP a (mapRightP b p))) := by
  induction p with
  | nil _ =>
      simp only [mapRightP, seqAppend, seqAppend_nil]
      exact .refl _
  | @cons c1 c2 c3 s p ih =>
      have h1 : seqAppend (mapRightP (BTree.node a b) (.cons s p)) (singleMove (PachnerStep.assocR a b c3)) =
          seqAppend (singleMove (PachnerStep.right (BTree.node a b) s))
            (seqAppend (mapRightP (BTree.node a b) p) (singleMove (PachnerStep.assocR a b c3))) := rfl
      rw [h1]
      refine .trans (.congAppend (.refl _) ih) ?_
      rw [← seqAppend_assoc]
      refine .trans (.congAppend (.nat3 a b s) (.refl _)) ?_
      simp only [singleMove, seqAppend, mapRightP]
      exact .refl _

/-! ## Section 2: Planar Completeness (Conjunct 1 — Mac Lane Pentagon Coherence) -/

private def combApp {α : Type} : BTree α → BTree α → BTree α
  | .leaf a, r => BTree.node (.leaf a) r
  | .node x y, r => combApp x (combApp y r)

private def rightComb {α : Type} : BTree α → BTree α
  | .leaf a => .leaf a
  | .node l r => combApp l (rightComb r)

private def appendPath {α : Type} : (a b : BTree α) → MoveSeq PachnerStep (BTree.node a b) (combApp a b)
  | .leaf _, _ => .nil _
  | .node x y, b =>
      .cons (.assocR x y b)
        (seqAppend (mapRightP x (appendPath y b)) (appendPath x (combApp y b)))

private def normPath {α : Type} : (t : BTree α) → MoveSeq PachnerStep t (rightComb t)
  | .leaf a => MoveSeq.nil (BTree.leaf a)
  | .node l r => seqAppend (mapRightP l (normPath r)) (appendPath l (rightComb r))

private theorem combApp_pachnerStep {α : Type} {a a' : BTree α}
    (s : PachnerStep a a') (b : BTree α) :
    combApp a b = combApp a' b := by
  induction s generalizing b with
  | assocR _ _ _ => rfl
  | assocL _ _ _ => rfl
  | left y _ ih =>
      simp only [combApp]
      exact ih (combApp y b)
  | right x _ ih =>
      simp only [combApp]
      rw [ih b]

private theorem rightComb_pachnerStep {α : Type} {t1 t2 : BTree α}
    (s : PachnerStep t1 t2) : rightComb t1 = rightComb t2 := by
  induction s with
  | assocR _ _ _ => rfl
  | assocL _ _ _ => rfl
  | left y s _ =>
      simp only [rightComb]
      exact combApp_pachnerStep s (rightComb y)
  | right x _ ih =>
      simp only [rightComb, ih]

private theorem appendPath_assocR {α : Type} (x y z b : BTree α) :
    PlanarEquiv true
      (seqAppend (singleMove (PachnerStep.left b (PachnerStep.assocR x y z)))
        (appendPath (BTree.node x (BTree.node y z)) b))
      (appendPath (BTree.node (BTree.node x y) z) b) := by
  simp only [appendPath]
  have hl : seqAppend (singleMove (PachnerStep.left b (PachnerStep.assocR x y z)))
      (MoveSeq.cons (PachnerStep.assocR x (BTree.node y z) b)
        (seqAppend (mapRightP x (MoveSeq.cons (PachnerStep.assocR y z b)
            (seqAppend (mapRightP y (appendPath z b)) (appendPath y (combApp z b)))))
          (appendPath x (combApp y (combApp z b))))) =
      seqAppend
        (MoveSeq.cons (PachnerStep.left b (PachnerStep.assocR x y z))
          (MoveSeq.cons (PachnerStep.assocR x (BTree.node y z) b) (singleMove (PachnerStep.right x (PachnerStep.assocR y z b)))))
        (seqAppend (mapRightP x (mapRightP y (appendPath z b)))
          (seqAppend (mapRightP x (appendPath y (combApp z b)))
            (appendPath x (combApp y (combApp z b))))) := by
    simp only [singleMove, mapRightP, mapRightP_append, seqAppend, seqAppend_assoc]
  change PlanarEquiv true
    (seqAppend (singleMove (PachnerStep.left b (PachnerStep.assocR x y z)))
      (MoveSeq.cons (PachnerStep.assocR x (BTree.node y z) b)
        (seqAppend (mapRightP x (MoveSeq.cons (PachnerStep.assocR y z b)
            (seqAppend (mapRightP y (appendPath z b)) (appendPath y (combApp z b)))))
          (appendPath x (combApp y (combApp z b)))))) _
  rw [hl]
  refine .trans (.congAppend (.symm (.pent rfl x y z b)) (.refl _)) ?_
  have hmid : seqAppend
      (.cons (.assocR (BTree.node x y) z b) (singleMove (.assocR x y (BTree.node z b))))
      (seqAppend (mapRightP x (mapRightP y (appendPath z b)))
        (seqAppend (mapRightP x (appendPath y (combApp z b)))
          (appendPath x (combApp y (combApp z b))))) =
      seqAppend (singleMove (.assocR (BTree.node x y) z b))
        (seqAppend
          (seqAppend (singleMove (.assocR x y (BTree.node z b)))
            (mapRightP x (mapRightP y (appendPath z b))))
          (seqAppend (mapRightP x (appendPath y (combApp z b)))
            (appendPath x (combApp y (combApp z b))))) := by
    simp only [singleMove, seqAppend]
  rw [hmid]
  refine .trans (.congAppend (.refl _)
      (.congAppend (.symm (planar_nat3_seq true x y (appendPath z b))) (.refl _))) ?_
  simp only [singleMove, seqAppend, seqAppend_assoc]
  exact .refl _

private theorem appendPath_stepL {α : Type} {a a' : BTree α} (s : PachnerStep a a') (b : BTree α) :
    PlanarEquiv true
      (seqAppend (singleMove (PachnerStep.left b s)) (appendPath a' b))
      (castEnd (combApp_pachnerStep s b) (appendPath a b)) := by
  induction s generalizing b with
  | assocR x y z => exact appendPath_assocR x y z b
  | assocL x y z =>
      have h := appendPath_assocR x y z b
      have h1 : PlanarEquiv true
          (seqAppend (singleMove (PachnerStep.left b (PachnerStep.assocL x y z)))
            (seqAppend (singleMove (PachnerStep.left b (PachnerStep.assocR x y z)))
              (appendPath (BTree.node x (BTree.node y z)) b)))
          (seqAppend (singleMove (PachnerStep.left b (PachnerStep.assocL x y z)))
            (appendPath (BTree.node (BTree.node x y) z) b)) :=
        .congAppend (.refl _) h
      have hcancel : PlanarEquiv true
          (seqAppend (seqAppend (singleMove (PachnerStep.left b (PachnerStep.assocL x y z)))
            (singleMove (PachnerStep.left b (PachnerStep.assocR x y z))))
            (appendPath (BTree.node x (BTree.node y z)) b))
          (appendPath (BTree.node x (BTree.node y z)) b) :=
        .congAppend (.congLeft b (.invLR x y z)) (.refl _)
      rw [← seqAppend_assoc] at h1
      exact .trans (.symm h1) hcancel
  | @left u u' y s ih =>
      simp only [appendPath]
      have hl : seqAppend (singleMove (PachnerStep.left b (PachnerStep.left y s)))
          (MoveSeq.cons (PachnerStep.assocR u' y b)
            (seqAppend (mapRightP u' (appendPath y b)) (appendPath u' (combApp y b)))) =
          seqAppend (seqAppend (singleMove (PachnerStep.left b (PachnerStep.left y s)))
              (singleMove (PachnerStep.assocR u' y b)))
            (seqAppend (mapRightP u' (appendPath y b)) (appendPath u' (combApp y b))) := rfl
      change PlanarEquiv true
        (seqAppend (singleMove (PachnerStep.left b (PachnerStep.left y s)))
          (MoveSeq.cons (PachnerStep.assocR u' y b)
            (seqAppend (mapRightP u' (appendPath y b)) (appendPath u' (combApp y b))))) _
      rw [hl]
      refine .trans (.congAppend (.nat1 s y b) (.refl _)) ?_
      have hass1 : seqAppend (seqAppend (singleMove (PachnerStep.assocR u y b)) (singleMove (PachnerStep.left (BTree.node y b) s)))
          (seqAppend (mapRightP u' (appendPath y b)) (appendPath u' (combApp y b))) =
          seqAppend (singleMove (PachnerStep.assocR u y b))
            (seqAppend (seqAppend (singleMove (PachnerStep.left (BTree.node y b) s)) (mapRightP u' (appendPath y b)))
              (appendPath u' (combApp y b))) := by
        simp only [singleMove, seqAppend]
      change PlanarEquiv true
        (seqAppend (seqAppend (singleMove (PachnerStep.assocR u y b)) (singleMove (PachnerStep.left (BTree.node y b) s)))
          (seqAppend (mapRightP u' (appendPath y b)) (appendPath u' (combApp y b)))) _
      rw [hass1]
      have hcomm := planar_comm_step_seq true s (appendPath y b)
      refine .trans (.congAppend (.refl _) (.congAppend hcomm (.refl _))) ?_
      rw [seqAppend_assoc]
      have hfin : PlanarEquiv true
          (seqAppend (singleMove (PachnerStep.assocR u y b))
            (seqAppend (mapRightP u (appendPath y b))
              (seqAppend (singleMove (PachnerStep.left (combApp y b) s)) (appendPath u' (combApp y b)))))
          (seqAppend (singleMove (PachnerStep.assocR u y b))
            (seqAppend (mapRightP u (appendPath y b))
              (castEnd (combApp_pachnerStep s (combApp y b)) (appendPath u (combApp y b))))) :=
        .congAppend (.refl _) (.congAppend (.refl _) (ih (combApp y b)))
      refine .trans hfin ?_
      rw [seqAppend_castEnd, seqAppend_castEnd]
      exact .refl _
  | @right x v v' s ih =>
      simp only [appendPath]
      have hl : seqAppend (singleMove (PachnerStep.left b (PachnerStep.right x s)))
          (MoveSeq.cons (PachnerStep.assocR x v' b)
            (seqAppend (mapRightP x (appendPath v' b)) (appendPath x (combApp v' b)))) =
          seqAppend (seqAppend (singleMove (PachnerStep.left b (PachnerStep.right x s)))
              (singleMove (PachnerStep.assocR x v' b)))
            (seqAppend (mapRightP x (appendPath v' b)) (appendPath x (combApp v' b))) := rfl
      change PlanarEquiv true
        (seqAppend (singleMove (PachnerStep.left b (PachnerStep.right x s)))
          (MoveSeq.cons (PachnerStep.assocR x v' b)
            (seqAppend (mapRightP x (appendPath v' b)) (appendPath x (combApp v' b))))) _
      rw [hl]
      refine .trans (.congAppend (.nat2 x s b) (.refl _)) ?_
      have hass : seqAppend (seqAppend (singleMove (PachnerStep.assocR x v b)) (singleMove (PachnerStep.right x (PachnerStep.left b s))))
          (seqAppend (mapRightP x (appendPath v' b)) (appendPath x (combApp v' b))) =
          seqAppend (singleMove (PachnerStep.assocR x v b))
            (seqAppend (seqAppend (singleMove (PachnerStep.right x (PachnerStep.left b s))) (mapRightP x (appendPath v' b)))
              (appendPath x (combApp v' b))) := by
        simp only [singleMove, seqAppend]
      change PlanarEquiv true
        (seqAppend (seqAppend (singleMove (PachnerStep.assocR x v b)) (singleMove (PachnerStep.right x (PachnerStep.left b s))))
          (seqAppend (mapRightP x (appendPath v' b)) (appendPath x (combApp v' b)))) _
      rw [hass]
      have hlift : PlanarEquiv true
          (seqAppend (singleMove (PachnerStep.right x (PachnerStep.left b s))) (mapRightP x (appendPath v' b)))
          (mapRightP x (castEnd (combApp_pachnerStep s b) (appendPath v b))) := by
        have h' : seqAppend (singleMove (PachnerStep.right x (PachnerStep.left b s))) (mapRightP x (appendPath v' b)) =
            mapRightP x (seqAppend (singleMove (PachnerStep.left b s)) (appendPath v' b)) := rfl
        rw [h']
        exact .congRight x (ih b)
      refine .trans (.congAppend (.refl _) (.congAppend hlift (.refl _))) ?_
      have hgen : ∀ (w1 w2 : BTree α) (h : w1 = w2) (p : MoveSeq PachnerStep (BTree.node v b) w1),
          seqAppend (singleMove (PachnerStep.assocR x v b))
            (seqAppend (mapRightP x (castEnd h p)) (appendPath x w2)) =
          castEnd (congrArg (combApp x) h)
            (seqAppend (singleMove (PachnerStep.assocR x v b))
              (seqAppend (mapRightP x p) (appendPath x w1))) := by
        intro w1 w2 h p; cases h; rfl
      rw [hgen (combApp v b) (combApp v' b) (combApp_pachnerStep s b) (appendPath v b)]
      exact .refl _

private theorem normPath_step {α : Type} {t1 t2 : BTree α} (s : PachnerStep t1 t2) :
    PlanarEquiv true
      (seqAppend (singleMove s) (normPath t2))
      (castEnd (rightComb_pachnerStep s) (normPath t1)) := by
  induction s with
  | assocR x y z =>
      simp only [normPath, rightComb]
      have hl : seqAppend (singleMove (PachnerStep.assocR x y z))
          (seqAppend (mapRightP x (seqAppend (mapRightP y (normPath z)) (appendPath y (rightComb z))))
            (appendPath x (combApp y (rightComb z)))) =
          seqAppend
            (seqAppend (singleMove (PachnerStep.assocR x y z)) (mapRightP x (mapRightP y (normPath z))))
            (seqAppend (mapRightP x (appendPath y (rightComb z)))
              (appendPath x (combApp y (rightComb z)))) := by
        rw [mapRightP_append, seqAppend_assoc, ← seqAppend_assoc (singleMove (PachnerStep.assocR x y z))]
      rw [hl]
      refine .trans (.congAppend (.symm (planar_nat3_seq true x y (normPath z))) (.refl _)) ?_
      simp only [appendPath, singleMove, seqAppend, seqAppend_assoc]
      exact .refl _
  | assocL x y z =>
      have hr : PlanarEquiv true
          (seqAppend (singleMove (PachnerStep.assocR x y z)) (normPath (BTree.node x (BTree.node y z))))
          (normPath (BTree.node (BTree.node x y) z)) := by
        simp only [normPath, rightComb]
        have hl : seqAppend (singleMove (PachnerStep.assocR x y z))
            (seqAppend (mapRightP x (seqAppend (mapRightP y (normPath z)) (appendPath y (rightComb z))))
              (appendPath x (combApp y (rightComb z)))) =
            seqAppend
              (seqAppend (singleMove (PachnerStep.assocR x y z)) (mapRightP x (mapRightP y (normPath z))))
              (seqAppend (mapRightP x (appendPath y (rightComb z)))
                (appendPath x (combApp y (rightComb z)))) := by
          rw [mapRightP_append, seqAppend_assoc, ← seqAppend_assoc (singleMove (PachnerStep.assocR x y z))]
        rw [hl]
        refine .trans (.congAppend (.symm (planar_nat3_seq true x y (normPath z))) (.refl _)) ?_
        simp only [appendPath, singleMove, seqAppend, seqAppend_assoc]
        exact .refl _
      have h1 : PlanarEquiv true
          (seqAppend (singleMove (PachnerStep.assocL x y z))
            (seqAppend (singleMove (PachnerStep.assocR x y z)) (normPath (BTree.node x (BTree.node y z)))))
          (seqAppend (singleMove (PachnerStep.assocL x y z)) (normPath (BTree.node (BTree.node x y) z))) :=
        .congAppend (.refl _) hr
      rw [← seqAppend_assoc] at h1
      have hc : PlanarEquiv true
          (seqAppend (seqAppend (singleMove (PachnerStep.assocL x y z)) (singleMove (PachnerStep.assocR x y z)))
            (normPath (BTree.node x (BTree.node y z))))
          (normPath (BTree.node x (BTree.node y z))) :=
        .congAppend (.invLR x y z) (.refl _)
      exact .trans (.symm h1) hc
  | @left a a' y s _ =>
      simp only [normPath, rightComb]
      have hass : seqAppend (singleMove (PachnerStep.left y s))
          (seqAppend (mapRightP a' (normPath y)) (appendPath a' (rightComb y))) =
          seqAppend (seqAppend (singleMove (PachnerStep.left y s)) (mapRightP a' (normPath y)))
            (appendPath a' (rightComb y)) := (seqAppend_assoc _ _ _).symm
      rw [hass]
      have hcomm := planar_comm_step_seq true s (normPath y)
      refine .trans (.congAppend hcomm (.refl _)) ?_
      rw [seqAppend_assoc]
      have hstep := appendPath_stepL s (rightComb y)
      refine .trans (.congAppend (.refl _) hstep) ?_
      rw [seqAppend_castEnd]
      exact .refl _
  | @right x b b' s ih =>
      simp only [normPath, rightComb]
      have hass : seqAppend (singleMove (PachnerStep.right x s))
          (seqAppend (mapRightP x (normPath b')) (appendPath x (rightComb b'))) =
          seqAppend (seqAppend (singleMove (PachnerStep.right x s)) (mapRightP x (normPath b')))
            (appendPath x (rightComb b')) := (seqAppend_assoc _ _ _).symm
      rw [hass]
      have h1 : seqAppend (singleMove (PachnerStep.right x s)) (mapRightP x (normPath b')) =
          mapRightP x (seqAppend (singleMove s) (normPath b')) := rfl
      rw [h1]
      refine .trans (.congAppend (.congRight x ih) (.refl _)) ?_
      have hgen : ∀ (w1 w2 : BTree α) (h : w1 = w2) (p : MoveSeq PachnerStep b w1),
          seqAppend (mapRightP x (castEnd h p)) (appendPath x w2) =
          castEnd (congrArg (combApp x) h) (seqAppend (mapRightP x p) (appendPath x w1)) := by
        intro w1 w2 h p; cases h; rfl
      rw [hgen (rightComb b) (rightComb b') (rightComb_pachnerStep s) (normPath b)]
      exact .refl _

private theorem normPath_seq {α : Type} {t1 t2 : BTree α} (p : MoveSeq PachnerStep t1 t2) :
    ∃ h : rightComb t1 = rightComb t2,
      PlanarEquiv true (seqAppend p (normPath t2)) (castEnd h (normPath t1)) := by
  induction p with
  | nil t => exact ⟨rfl, .refl _⟩
  | @cons t1 t2 t3 s p ih =>
      obtain ⟨h2, hp⟩ := ih
      have h1 : rightComb t1 = rightComb t2 := rightComb_pachnerStep s
      refine ⟨h1.trans h2, ?_⟩
      have hstep : seqAppend (.cons s p) (normPath t3) =
          seqAppend (singleMove s) (seqAppend p (normPath t3)) := rfl
      rw [hstep]
      refine .trans (.congAppend (.refl _) hp) ?_
      rw [seqAppend_castEnd]
      have hs := planar_castEnd h2 (normPath_step s)
      rw [castEnd_trans] at hs
      exact hs

private theorem planar_completeness {α : Type} (t : BTree α) (p : MoveSeq PachnerStep t t) :
    PlanarEquiv true p (.nil t) := by
  obtain ⟨h, hp⟩ := normPath_seq p
  rw [castEnd_irrel h rfl] at hp
  have hnil : PlanarEquiv true (seqAppend (.nil t) (normPath t)) (normPath t) := .refl _
  exact planar_cancel_r_of_eq true (normPath t) (.trans hp (.symm hnil))

/-! ## Section 3: Planar and Nonplanar Minimality (Conjuncts 2 & 4) -/

private def pachParity {α : Type} : {t1 t2 : BTree α} → MoveSeq PachnerStep t1 t2 → Bool
  | _, _, .nil _ => false
  | _, _, .cons _ p => !(pachParity p)

private theorem pachParity_append {α : Type} {t1 t2 t3 : BTree α}
    (p : MoveSeq PachnerStep t1 t2) (q : MoveSeq PachnerStep t2 t3) :
    pachParity (seqAppend p q) = xor (pachParity p) (pachParity q) := by
  induction p with
  | nil _ => simp only [seqAppend, pachParity, Bool.false_xor]
  | cons _ p ih =>
      simp only [seqAppend, pachParity, ih]
      cases pachParity p <;> cases pachParity q <;> rfl

private theorem pachParity_mapLeft {α : Type} {a a' : BTree α} (b : BTree α)
    (p : MoveSeq PachnerStep a a') : pachParity (mapLeftP b p) = pachParity p := by
  induction p with
  | nil _ => rfl
  | cons _ p ih => simp only [mapLeftP, pachParity, ih]

private theorem pachParity_mapRight {α : Type} (a : BTree α) {b b' : BTree α}
    (p : MoveSeq PachnerStep b b') : pachParity (mapRightP a p) = pachParity p := by
  induction p with
  | nil _ => rfl
  | cons _ p ih => simp only [mapRightP, pachParity, ih]

private theorem planarNoPent_preserves_parity {α : Type} {t1 t2 : BTree α}
    {p q : MoveSeq PachnerStep t1 t2} (h : PlanarEquiv false p q) :
    pachParity p = pachParity q := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congAppend _ _ ih1 ih2 => rw [pachParity_append, pachParity_append, ih1, ih2]
  | congLeft b _ ih => rw [pachParity_mapLeft, pachParity_mapLeft, ih]
  | congRight a _ ih => rw [pachParity_mapRight, pachParity_mapRight, ih]
  | invRL _ _ _ => rfl
  | invLR _ _ _ => rfl
  | comm _ _ => rfl
  | nat1 _ _ _ => rfl
  | nat2 _ _ _ => rfl
  | nat3 _ _ _ => rfl
  | pent h => cases h

private theorem planar_minimality :
    ∃ (t : BTree Nat) (p : MoveSeq PachnerStep t t),
      AllDistinct (leaves t) ∧ ¬ PlanarEquiv false p (.nil t) := by
  let a := BTree.leaf 0
  let b := BTree.leaf 1
  let c := BTree.leaf 2
  let d := BTree.leaf 3
  let t := BTree.node (BTree.node (BTree.node a b) c) d
  let p : MoveSeq PachnerStep t t :=
    .cons (.assocR (BTree.node a b) c d)
      (.cons (.assocR a b (BTree.node c d))
        (.cons (.right a (.assocL b c d))
          (.cons (.assocL a (BTree.node b c) d)
            (singleMove (.left d (.assocL a b c))))))
  refine ⟨t, p, ?_, ?_⟩
  · simp only [t, a, b, c, d, leaves, AllDistinct, List.cons_append, List.nil_append]
    refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, (fun _ hy => nomatch hy), trivial⟩
    · cases hy with | head => decide | tail _ h => cases h with | head => decide | tail _ h => cases h with | head => decide | tail _ h => nomatch h
    · cases hy with | head => decide | tail _ h => cases h with | head => decide | tail _ h => nomatch h
    · cases hy with | head => decide | tail _ h => nomatch h
  · intro heq
    have hp := planarNoPent_preserves_parity heq
    cases hp

private def stepSwapParity {α : Type} : {t1 t2 : BTree α} → SymPachnerStep t1 t2 → Bool
  | _, _, .assocR _ _ _ => false
  | _, _, .assocL _ _ _ => false
  | _, _, .swap _ _ => true
  | _, _, .left _ s => stepSwapParity s
  | _, _, .right _ s => stepSwapParity s

private def seqSwapParity {α : Type} : {t1 t2 : BTree α} → MoveSeq SymPachnerStep t1 t2 → Bool
  | _, _, .nil _ => false
  | _, _, .cons s p => xor (stepSwapParity s) (seqSwapParity p)

private theorem seqSwapParity_append {α : Type} {t1 t2 t3 : BTree α}
    (p : MoveSeq SymPachnerStep t1 t2) (q : MoveSeq SymPachnerStep t2 t3) :
    seqSwapParity (seqAppend p q) = xor (seqSwapParity p) (seqSwapParity q) := by
  induction p with
  | nil _ => simp only [seqAppend, seqSwapParity, Bool.false_xor]
  | cons s p ih =>
      simp only [seqAppend, seqSwapParity, ih]
      cases stepSwapParity s <;> cases seqSwapParity p <;> cases seqSwapParity q <;> rfl

private theorem seqSwapParity_mapLeft {α : Type} {a a' : BTree α} (b : BTree α)
    (p : MoveSeq SymPachnerStep a a') : seqSwapParity (mapLeftS b p) = seqSwapParity p := by
  induction p with
  | nil _ => rfl
  | cons s p ih => simp only [mapLeftS, seqSwapParity, stepSwapParity, ih]

private theorem seqSwapParity_mapRight {α : Type} (a : BTree α) {b b' : BTree α}
    (p : MoveSeq SymPachnerStep b b') : seqSwapParity (mapRightS a p) = seqSwapParity p := by
  induction p with
  | nil _ => rfl
  | cons s p ih => simp only [mapRightS, seqSwapParity, stepSwapParity, ih]

private theorem symNoHex_preserves_swapParity {α : Type} {t1 t2 : BTree α}
    {p q : MoveSeq SymPachnerStep t1 t2} (h : SymEquiv false p q) :
    seqSwapParity p = seqSwapParity q := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congAppend _ _ ih1 ih2 => rw [seqSwapParity_append, seqSwapParity_append, ih1, ih2]
  | congLeft b _ ih => rw [seqSwapParity_mapLeft, seqSwapParity_mapLeft, ih]
  | congRight a _ ih => rw [seqSwapParity_mapRight, seqSwapParity_mapRight, ih]
  | invRL _ _ _ => rfl
  | invLR _ _ _ => rfl
  | swapInv _ _ => rfl
  | comm s1 s2 =>
      simp only [singleMove, seqSwapParity, stepSwapParity]
      cases stepSwapParity s1 <;> cases stepSwapParity s2 <;> rfl
  | nat1 s _ _ =>
      simp only [singleMove, seqSwapParity, stepSwapParity]
      cases stepSwapParity s <;> rfl
  | nat2 _ s _ =>
      simp only [singleMove, seqSwapParity, stepSwapParity]
      cases stepSwapParity s <;> rfl
  | nat3 _ _ s =>
      simp only [singleMove, seqSwapParity, stepSwapParity]
      cases stepSwapParity s <;> rfl
  | swapNatL s _ =>
      simp only [singleMove, seqSwapParity, stepSwapParity]
      cases stepSwapParity s <;> rfl
  | swapNatR _ s =>
      simp only [singleMove, seqSwapParity, stepSwapParity]
      cases stepSwapParity s <;> rfl
  | pent _ _ _ _ => rfl
  | hex h => cases h

private theorem nonplanar_minimality :
    ∃ (t : BTree Nat) (p : MoveSeq SymPachnerStep t t),
      AllDistinct (leaves t) ∧ ¬ SymEquiv false p (.nil t) := by
  let a := BTree.leaf 0
  let b := BTree.leaf 1
  let c := BTree.leaf 2
  let t := BTree.node (BTree.node a b) c
  let p : MoveSeq SymPachnerStep t t :=
    .cons (.assocR a b c)
      (.cons (.swap a (BTree.node b c))
        (.cons (.assocR b c a)
          (.cons (.right b (.swap c a))
            (.cons (.assocL b a c)
              (singleMove (.left c (.swap b a)))))))
  refine ⟨t, p, ?_, ?_⟩
  · simp only [t, a, b, c, leaves, AllDistinct, List.cons_append, List.nil_append]
    refine ⟨fun y hy => ?_, fun y hy => ?_, (fun _ hy => nomatch hy), trivial⟩
    · cases hy with | head => decide | tail _ h => cases h with | head => decide | tail _ h => nomatch h
    · cases hy with | head => decide | tail _ h => nomatch h
  · intro heq
    have hp := symNoHex_preserves_swapParity heq
    cases hp

/-! ## Section 4: Nonplanar Completeness (Conjunct 3 — Symmetric Monoidal Coherence) -/

private def embedStep {α : Type} : {a b : BTree α} → PachnerStep a b → SymPachnerStep a b
  | _, _, .assocR a b c => .assocR a b c
  | _, _, .assocL a b c => .assocL a b c
  | _, _, .left b s => .left b (embedStep s)
  | _, _, .right a s => .right a (embedStep s)

private def embedSeq {α : Type} : {a b : BTree α} → MoveSeq PachnerStep a b → MoveSeq SymPachnerStep a b
  | _, _, .nil t => .nil t
  | _, _, .cons s p => .cons (embedStep s) (embedSeq p)

private theorem embedSeq_append {α : Type} {a b c : BTree α}
    (p : MoveSeq PachnerStep a b) (q : MoveSeq PachnerStep b c) :
    embedSeq (seqAppend p q) = seqAppend (embedSeq p) (embedSeq q) := by
  induction p with
  | nil _ => rfl
  | cons _ p ih => simp only [seqAppend, embedSeq, ih]

private theorem embedSeq_mapLeft {α : Type} {a a' : BTree α} (b : BTree α)
    (p : MoveSeq PachnerStep a a') :
    embedSeq (mapLeftP b p) = mapLeftS b (embedSeq p) := by
  induction p with
  | nil _ => rfl
  | cons _ p ih => simp only [mapLeftP, mapLeftS, embedSeq, embedStep, ih]

private theorem embedSeq_mapRight {α : Type} (a : BTree α) {b b' : BTree α}
    (p : MoveSeq PachnerStep b b') :
    embedSeq (mapRightP a p) = mapRightS a (embedSeq p) := by
  induction p with
  | nil _ => rfl
  | cons _ p ih => simp only [mapRightP, mapRightS, embedSeq, embedStep, ih]

private theorem embedSeq_singleMove {α : Type} {a b : BTree α} (s : PachnerStep a b) :
    embedSeq (singleMove s) = singleMove (embedStep s) := rfl

private theorem embedSeq_castEnd {α : Type} {a b c : BTree α} (h : b = c)
    (p : MoveSeq PachnerStep a b) :
    embedSeq (castEnd h p) = castEnd h (embedSeq p) := by
  cases h; rfl

private theorem embed_planarEquiv {α : Type} (u : Bool) {a b : BTree α}
    {p q : MoveSeq PachnerStep a b} (h : PlanarEquiv true p q) :
    SymEquiv u (embedSeq p) (embedSeq q) := by
  induction h with
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | congAppend _ _ ih1 ih2 =>
      rw [embedSeq_append, embedSeq_append]
      exact .congAppend ih1 ih2
  | congLeft b _ ih =>
      rw [embedSeq_mapLeft, embedSeq_mapLeft]
      exact .congLeft b ih
  | congRight a _ ih =>
      rw [embedSeq_mapRight, embedSeq_mapRight]
      exact .congRight a ih
  | invRL a b c => exact .invRL a b c
  | invLR a b c => exact .invLR a b c
  | comm s1 s2 => exact .comm (embedStep s1) (embedStep s2)
  | nat1 s b c => exact .nat1 (embedStep s) b c
  | nat2 a s c => exact .nat2 a (embedStep s) c
  | nat3 a b s => exact .nat3 a b (embedStep s)
  | pent _ a b c d => exact .pent a b c d

private def invStepS {α : Type} : {a b : BTree α} → SymPachnerStep a b → SymPachnerStep b a
  | _, _, .assocR a b c => .assocL a b c
  | _, _, .assocL a b c => .assocR a b c
  | _, _, .swap a b => .swap b a
  | _, _, .left b s => .left b (invStepS s)
  | _, _, .right a s => .right a (invStepS s)

private def invSeqS {α : Type} : {a b : BTree α} →
    MoveSeq SymPachnerStep a b → MoveSeq SymPachnerStep b a
  | _, _, .nil t => .nil t
  | _, _, .cons s p => seqAppend (invSeqS p) (singleMove (invStepS s))

private theorem sym_step_inv {α : Type} (u : Bool) {a b : BTree α} (s : SymPachnerStep a b) :
    SymEquiv u (seqAppend (singleMove s) (singleMove (invStepS s))) (.nil a) := by
  induction s with
  | assocR x y z => exact .invRL x y z
  | assocL x y z => exact .invLR x y z
  | swap x y => exact .swapInv x y
  | left y _ ih => exact .congLeft y ih
  | right x _ ih => exact .congRight x ih

private theorem sym_inv_step_invol {α : Type} {a b : BTree α} (s : SymPachnerStep a b) :
    invStepS (invStepS s) = s := by
  induction s with
  | assocR _ _ _ => rfl
  | assocL _ _ _ => rfl
  | swap _ _ => rfl
  | left _ _ ih => simp only [invStepS, ih]
  | right _ _ ih => simp only [invStepS, ih]

private theorem sym_inv_step_cancel {α : Type} (u : Bool) {a b : BTree α} (s : SymPachnerStep a b) :
    SymEquiv u (seqAppend (singleMove (invStepS s)) (singleMove s)) (.nil b) := by
  have h := sym_step_inv u (invStepS s)
  rwa [sym_inv_step_invol] at h

private theorem sym_cancel_right {α : Type} (u : Bool) {a b : BTree α}
    (p : MoveSeq SymPachnerStep a b) :
    SymEquiv u (seqAppend p (invSeqS p)) (.nil a) := by
  induction p with
  | nil t => exact .refl (.nil t)
  | cons s p ih =>
      simp only [invSeqS]
      have h1 : seqAppend (.cons s p) (seqAppend (invSeqS p) (singleMove (invStepS s))) =
          seqAppend (singleMove s) (seqAppend (seqAppend p (invSeqS p)) (singleMove (invStepS s))) := by
        simp only [singleMove, seqAppend, seqAppend_assoc]
      rw [h1]
      refine .trans (.congAppend (.refl _) (.congAppend ih (.refl _))) ?_
      exact sym_step_inv u s

private theorem sym_cancel_left {α : Type} (u : Bool) {a b : BTree α}
    (p : MoveSeq SymPachnerStep a b) :
    SymEquiv u (seqAppend (invSeqS p) p) (.nil b) := by
  induction p with
  | nil t => exact .refl (.nil t)
  | cons s p ih =>
      simp only [invSeqS]
      rw [seqAppend_assoc]
      have h1 : seqAppend (singleMove (invStepS s)) (.cons s p) =
          seqAppend (seqAppend (singleMove (invStepS s)) (singleMove s)) p := by
        simp only [singleMove, seqAppend]
      rw [h1]
      refine .trans (.congAppend (.refl _) (.congAppend (sym_inv_step_cancel u s) (.refl _))) ?_
      exact ih

private theorem sym_cancel_r_of_eq {α : Type} (u : Bool) {a b c : BTree α}
    {p1 p2 : MoveSeq SymPachnerStep a b} (q : MoveSeq SymPachnerStep b c)
    (h : SymEquiv u (seqAppend p1 q) (seqAppend p2 q)) :
    SymEquiv u p1 p2 := by
  have h1 := SymEquiv.congAppend h (.refl (invSeqS q))
  rw [seqAppend_assoc, seqAppend_assoc] at h1
  have hl : SymEquiv u (seqAppend p1 (seqAppend q (invSeqS q))) p1 := by
    have := SymEquiv.congAppend (.refl p1) (sym_cancel_right u q)
    rwa [seqAppend_nil] at this
  have hr : SymEquiv u (seqAppend p2 (seqAppend q (invSeqS q))) p2 := by
    have := SymEquiv.congAppend (.refl p2) (sym_cancel_right u q)
    rwa [seqAppend_nil] at this
  exact .trans (.symm hl) (.trans h1 hr)

private theorem sym_cancel_l_of_eq {α : Type} (u : Bool) {a b c : BTree α}
    (p : MoveSeq SymPachnerStep a b) {q1 q2 : MoveSeq SymPachnerStep b c}
    (h : SymEquiv u (seqAppend p q1) (seqAppend p q2)) :
    SymEquiv u q1 q2 := by
  have h1 := SymEquiv.congAppend (.refl (invSeqS p)) h
  rw [← seqAppend_assoc, ← seqAppend_assoc] at h1
  have hl : SymEquiv u (seqAppend (seqAppend (invSeqS p) p) q1) q1 :=
    .congAppend (sym_cancel_left u p) (.refl q1)
  have hr : SymEquiv u (seqAppend (seqAppend (invSeqS p) p) q2) q2 :=
    .congAppend (sym_cancel_left u p) (.refl q2)
  exact .trans (.symm hl) (.trans h1 hr)

private theorem sym_planar_unique {α : Type} (u : Bool) {a b : BTree α}
    (p q : MoveSeq PachnerStep a b) :
    SymEquiv u (embedSeq p) (embedSeq q) := by
  have hloop : PlanarEquiv true (seqAppend p (invSeqP q)) (.nil a) :=
    planar_completeness a (seqAppend p (invSeqP q))
  have h1 : PlanarEquiv true (seqAppend (seqAppend p (invSeqP q)) q) (seqAppend (.nil a) q) :=
    .congAppend hloop (.refl q)
  rw [seqAppend_assoc] at h1
  have h2 : PlanarEquiv true (seqAppend p (seqAppend (invSeqP q) q)) p := by
    have := PlanarEquiv.congAppend (.refl p) (planar_cancel_left true q)
    rwa [seqAppend_nil] at this
  exact embed_planarEquiv u (.trans (.symm h2) h1)

private theorem sym_planar_unique_append3 {α : Type} {t1 t2 t3 t4 : BTree α}
    (p : MoveSeq PachnerStep t1 t4)
    (q1 : MoveSeq PachnerStep t1 t2) (q2 : MoveSeq PachnerStep t2 t3) (q3 : MoveSeq PachnerStep t3 t4) :
    SymEquiv true (embedSeq p) (seqAppend (embedSeq q1) (seqAppend (embedSeq q2) (embedSeq q3))) := by
  rw [← embedSeq_append, ← embedSeq_append]
  exact sym_planar_unique true p (seqAppend q1 (seqAppend q2 q3))

private theorem sym_seqAppend_nil_r {α : Type} {a b : BTree α} (p : MoveSeq SymPachnerStep a b) :
    SymEquiv true (seqAppend p (.nil b)) p := by
  rw [seqAppend_nil]; exact .refl _

private theorem sym_assoc_l {α : Type} {a b c d : BTree α}
    (p : MoveSeq SymPachnerStep a b) (q : MoveSeq SymPachnerStep b c) (r : MoveSeq SymPachnerStep c d) :
    SymEquiv true (seqAppend p (seqAppend q r)) (seqAppend (seqAppend p q) r) := by
  rw [seqAppend_assoc]; exact .refl _

private theorem sym_assoc_r {α : Type} {a b c d : BTree α}
    (p : MoveSeq SymPachnerStep a b) (q : MoveSeq SymPachnerStep b c) (r : MoveSeq SymPachnerStep c d) :
    SymEquiv true (seqAppend (seqAppend p q) r) (seqAppend p (seqAppend q r)) := by
  rw [seqAppend_assoc]; exact .refl _

private theorem sym_castEnd_nested {α : Type} {a b1 b2 c d : BTree α}
    {p : MoveSeq SymPachnerStep a b1} {q : MoveSeq SymPachnerStep a b2}
    (h1 : b2 = b1) (h2 : b1 = d) (h3 : b2 = c) (h4 : c = d)
    (he : SymEquiv true p (castEnd h1 q)) :
    SymEquiv true (castEnd h2 p) (castEnd h4 (castEnd h3 q)) := by
  cases h1; cases h3; cases h4; exact he

private theorem castEnd_eq_nested {α : Type} {a b c d : BTree α}
    (p : MoveSeq SymPachnerStep a b) (h1 : b = d) (h2 : b = c) (h3 : c = d) :
    castEnd h1 p = castEnd h3 (castEnd h2 p) := by
  cases h2; cases h3; rfl

private theorem sym_seqAppend_castEnd_nil {α : Type} {a b c : BTree α}
    (p : MoveSeq SymPachnerStep a b) (h : b = c) :
    SymEquiv true (seqAppend p (castEnd h (.nil b))) (castEnd h p) := by
  cases h; dsimp only [castEnd]; rw [seqAppend_nil]; exact .refl _

private theorem sym_refl_castEnd2 {α : Type} {a b c : BTree α}
    (p : MoveSeq SymPachnerStep a b) (h1 : b = c) (h2 : c = b) :
    SymEquiv true p (castEnd h2 (castEnd h1 p)) := by
  cases h1; exact .refl _

private theorem sym_mapRightS_append_l {α : Type} (a : BTree α) {b1 b2 b3 : BTree α}
    (p : MoveSeq SymPachnerStep b1 b2) (q : MoveSeq SymPachnerStep b2 b3) :
    SymEquiv true (seqAppend (mapRightS a p) (mapRightS a q)) (mapRightS a (seqAppend p q)) := by
  rw [← mapRightS_append]; exact .refl _

private theorem sym_mapRightS_append_r {α : Type} (a : BTree α) {b1 b2 b3 : BTree α}
    (p : MoveSeq SymPachnerStep b1 b2) (q : MoveSeq SymPachnerStep b2 b3) :
    SymEquiv true (mapRightS a (seqAppend p q)) (seqAppend (mapRightS a p) (mapRightS a q)) := by
  rw [mapRightS_append]; exact .refl _

private theorem sym_seqAppend_mapRightS_castEnd {α : Type} {t0 a b c c' : BTree α}
    (p : MoveSeq SymPachnerStep t0 (BTree.node a b)) (q : MoveSeq SymPachnerStep b c) (h : c = c') :
    SymEquiv true (seqAppend p (mapRightS a (castEnd h q)))
      (castEnd (congrArg (BTree.node a) h) (seqAppend p (mapRightS a q))) := by
  cases h; exact .refl _

private theorem sym_castEnd_eq {α : Type} {a b c d : BTree α}
    {p : MoveSeq SymPachnerStep a b} {q : MoveSeq SymPachnerStep a c}
    (h1 : b = d) (h2 : c = d) (hp : q = castEnd (h1.trans h2.symm) p) :
    SymEquiv true (castEnd h1 p) (castEnd h2 q) := by
  cases h1; cases h2; subst hp; exact .refl _

private theorem sym_planar_unique_s_mr {α : Type} {t1 x b1 b2 : BTree α}
    (p : MoveSeq PachnerStep t1 (BTree.node x b2))
    (s : PachnerStep t1 (BTree.node x b1)) (q : MoveSeq PachnerStep b1 b2) :
    SymEquiv true (embedSeq p) (seqAppend (singleMove (embedStep s)) (mapRightS x (embedSeq q))) := by
  rw [← embedSeq_singleMove, ← embedSeq_mapRight, ← embedSeq_append]
  exact sym_planar_unique true p (seqAppend (singleMove s) (mapRightP x q))

private theorem sym_planar_unique_s_p_to_mr {α : Type} {x b1 b2 t2 : BTree α}
    (s : PachnerStep (BTree.node x b1) t2) (p : MoveSeq PachnerStep t2 (BTree.node x b2))
    (q : MoveSeq PachnerStep b1 b2) :
    SymEquiv true (seqAppend (singleMove (embedStep s)) (embedSeq p)) (mapRightS x (embedSeq q)) := by
  rw [← embedSeq_singleMove, ← embedSeq_mapRight, ← embedSeq_append]
  exact sym_planar_unique true (seqAppend (singleMove s) p) (mapRightP x q)

private theorem sym_planar_unique_s_p_to_ml_cast {α : Type} {t2 a1 a2 b c c' : BTree α}
    (s : PachnerStep (BTree.node a1 b) t2) (p : MoveSeq PachnerStep t2 c')
    (q1 : MoveSeq PachnerStep a1 a2) (q2 : MoveSeq PachnerStep (BTree.node a2 b) c) (h : c = c') :
    SymEquiv true (seqAppend (singleMove (embedStep s)) (embedSeq p))
      (seqAppend (mapLeftS b (embedSeq q1)) (castEnd h (embedSeq q2))) := by
  rw [← embedSeq_singleMove, ← embedSeq_mapLeft, ← embedSeq_castEnd, ← embedSeq_append, ← embedSeq_append]
  exact sym_planar_unique true (seqAppend (singleMove s) p) (seqAppend (mapLeftP b q1) (castEnd h q2))

private theorem sym_comm_step_seq {α : Type} (u : Bool) {a a' b b' : BTree α}
    (s : SymPachnerStep a a') (q : MoveSeq SymPachnerStep b b') :
    SymEquiv u (seqAppend (singleMove (SymPachnerStep.left b s)) (mapRightS a' q))
      (seqAppend (mapRightS a q) (singleMove (SymPachnerStep.left b' s))) := by
  induction q with
  | nil _ =>
      simp only [mapRightS, seqAppend, seqAppend_nil]
      exact .refl _
  | @cons b1 b2 b3 s2 q ih =>
      have h1 : seqAppend (singleMove (SymPachnerStep.left b1 s)) (mapRightS a' (.cons s2 q)) =
          seqAppend (seqAppend (singleMove (SymPachnerStep.left b1 s)) (singleMove (SymPachnerStep.right a' s2)))
            (mapRightS a' q) := rfl
      rw [h1]
      refine .trans (.congAppend (.comm s s2) (.refl _)) ?_
      exact .congAppend (.refl (singleMove (SymPachnerStep.right a s2))) ih

private theorem sym_comm_seq {α : Type} (u : Bool) {a a' b b' : BTree α}
    (p : MoveSeq SymPachnerStep a a') (q : MoveSeq SymPachnerStep b b') :
    SymEquiv u (seqAppend (mapLeftS b p) (mapRightS a' q))
      (seqAppend (mapRightS a q) (mapLeftS b' p)) := by
  induction p with
  | nil _ =>
      simp only [mapLeftS, seqAppend, seqAppend_nil]
      exact .refl _
  | @cons a1 a2 a3 s1 p ihp =>
      have h1 : seqAppend (mapLeftS b (.cons s1 p)) (mapRightS a3 q) =
          seqAppend (singleMove (SymPachnerStep.left b s1))
            (seqAppend (mapLeftS b p) (mapRightS a3 q)) := rfl
      rw [h1]
      refine .trans (.congAppend (.refl _) ihp) ?_
      rw [← seqAppend_assoc]
      refine .trans (.congAppend (sym_comm_step_seq u s1 q) (.refl _)) ?_
      simp only [singleMove, seqAppend, mapLeftS, seqAppend_assoc]
      exact .refl _

private theorem sym_nat2_seq {α : Type} (u : Bool) (a : BTree α) {b b' : BTree α}
    (p : MoveSeq SymPachnerStep b b') (c : BTree α) :
    SymEquiv u
      (seqAppend (mapLeftS c (mapRightS a p)) (singleMove (SymPachnerStep.assocR a b' c)))
      (seqAppend (singleMove (SymPachnerStep.assocR a b c)) (mapRightS a (mapLeftS c p))) := by
  induction p with
  | nil _ =>
      simp only [mapLeftS, mapRightS, seqAppend, seqAppend_nil]
      exact .refl _
  | @cons b1 b2 b3 s p ih =>
      have h1 : seqAppend (mapLeftS c (mapRightS a (.cons s p))) (singleMove (SymPachnerStep.assocR a b3 c)) =
          seqAppend (singleMove (SymPachnerStep.left c (SymPachnerStep.right a s)))
            (seqAppend (mapLeftS c (mapRightS a p)) (singleMove (SymPachnerStep.assocR a b3 c))) := rfl
      rw [h1]
      refine .trans (.congAppend (.refl _) ih) ?_
      rw [← seqAppend_assoc]
      refine .trans (.congAppend (.nat2 a s c) (.refl _)) ?_
      simp only [singleMove, seqAppend, mapLeftS, mapRightS]
      exact .refl _

private theorem sym_nat3_seq {α : Type} (u : Bool) (a b : BTree α) {c c' : BTree α}
    (p : MoveSeq SymPachnerStep c c') :
    SymEquiv u
      (seqAppend (mapRightS (BTree.node a b) p) (singleMove (SymPachnerStep.assocR a b c')))
      (seqAppend (singleMove (SymPachnerStep.assocR a b c)) (mapRightS a (mapRightS b p))) := by
  induction p with
  | nil _ =>
      simp only [mapRightS, seqAppend, seqAppend_nil]
      exact .refl _
  | @cons c1 c2 c3 s p ih =>
      have h1 : seqAppend (mapRightS (BTree.node a b) (.cons s p)) (singleMove (SymPachnerStep.assocR a b c3)) =
          seqAppend (singleMove (SymPachnerStep.right (BTree.node a b) s))
            (seqAppend (mapRightS (BTree.node a b) p) (singleMove (SymPachnerStep.assocR a b c3))) := rfl
      rw [h1]
      refine .trans (.congAppend (.refl _) ih) ?_
      rw [← seqAppend_assoc]
      refine .trans (.congAppend (.nat3 a b s) (.refl _)) ?_
      simp only [singleMove, seqAppend, mapRightS]
      exact .refl _

private theorem sym_nat3L_seq {α : Type} (u : Bool) (a b : BTree α) {c c' : BTree α}
    (p : MoveSeq SymPachnerStep c c') :
    SymEquiv u
      (seqAppend (mapRightS a (mapRightS b p)) (singleMove (SymPachnerStep.assocL a b c')))
      (seqAppend (singleMove (SymPachnerStep.assocL a b c)) (mapRightS (BTree.node a b) p)) := by
  refine sym_cancel_l_of_eq u (singleMove (SymPachnerStep.assocR a b c)) ?_
  refine sym_cancel_r_of_eq u (singleMove (SymPachnerStep.assocR a b c')) ?_
  have hl : SymEquiv u
      (seqAppend (seqAppend (singleMove (SymPachnerStep.assocR a b c))
        (seqAppend (mapRightS a (mapRightS b p)) (singleMove (SymPachnerStep.assocL a b c'))))
        (singleMove (SymPachnerStep.assocR a b c')))
      (seqAppend (singleMove (SymPachnerStep.assocR a b c)) (mapRightS a (mapRightS b p))) := by
    rw [seqAppend_assoc, seqAppend_assoc]
    have hc : SymEquiv u (seqAppend (singleMove (SymPachnerStep.assocL a b c')) (singleMove (SymPachnerStep.assocR a b c'))) (.nil _) :=
      .invLR a b c'
    have hstep : SymEquiv u
        (seqAppend (singleMove (SymPachnerStep.assocR a b c))
          (seqAppend (mapRightS a (mapRightS b p))
            (seqAppend (singleMove (SymPachnerStep.assocL a b c')) (singleMove (SymPachnerStep.assocR a b c')))))
        (seqAppend (singleMove (SymPachnerStep.assocR a b c))
          (seqAppend (mapRightS a (mapRightS b p)) (.nil _))) :=
      .congAppend (.refl _) (.congAppend (.refl _) hc)
    rwa [seqAppend_nil] at hstep
  have hr : SymEquiv u
      (seqAppend (seqAppend (singleMove (SymPachnerStep.assocR a b c))
        (seqAppend (singleMove (SymPachnerStep.assocL a b c)) (mapRightS (BTree.node a b) p)))
        (singleMove (SymPachnerStep.assocR a b c')))
      (seqAppend (mapRightS (BTree.node a b) p) (singleMove (SymPachnerStep.assocR a b c'))) := by
    have hass : seqAppend (singleMove (SymPachnerStep.assocR a b c))
        (seqAppend (singleMove (SymPachnerStep.assocL a b c)) (mapRightS (BTree.node a b) p)) =
        seqAppend (seqAppend (singleMove (SymPachnerStep.assocR a b c)) (singleMove (SymPachnerStep.assocL a b c)))
          (mapRightS (BTree.node a b) p) := (seqAppend_assoc _ _ _).symm
    rw [hass]
    exact .congAppend (.congAppend (.invRL a b c) (.refl _)) (.refl _)
  exact .trans hl (.trans (.symm (sym_nat3_seq u a b p)) (.symm hr))

private theorem sym_swapNatL_seq {α : Type} (u : Bool) {a a' : BTree α}
    (p : MoveSeq SymPachnerStep a a') (b : BTree α) :
    SymEquiv u
      (seqAppend (mapLeftS b p) (singleMove (SymPachnerStep.swap a' b)))
      (seqAppend (singleMove (SymPachnerStep.swap a b)) (mapRightS b p)) := by
  induction p with
  | nil _ =>
      simp only [mapLeftS, mapRightS, seqAppend, seqAppend_nil]
      exact .refl _
  | @cons a1 a2 a3 s p ih =>
      have h1 : seqAppend (mapLeftS b (.cons s p)) (singleMove (SymPachnerStep.swap a3 b)) =
          seqAppend (singleMove (SymPachnerStep.left b s))
            (seqAppend (mapLeftS b p) (singleMove (SymPachnerStep.swap a3 b))) := rfl
      rw [h1]
      refine .trans (.congAppend (.refl _) ih) ?_
      rw [← seqAppend_assoc]
      refine .trans (.congAppend (.swapNatL s b) (.refl _)) ?_
      simp only [singleMove, seqAppend, mapRightS]
      exact .refl _

private theorem sym_swapNatR_seq {α : Type} (u : Bool) (a : BTree α) {b b' : BTree α}
    (p : MoveSeq SymPachnerStep b b') :
    SymEquiv u
      (seqAppend (mapRightS a p) (singleMove (SymPachnerStep.swap a b')))
      (seqAppend (singleMove (SymPachnerStep.swap a b)) (mapLeftS a p)) := by
  induction p with
  | nil _ =>
      simp only [mapLeftS, mapRightS, seqAppend, seqAppend_nil]
      exact .refl _
  | @cons b1 b2 b3 s p ih =>
      have h1 : seqAppend (mapRightS a (.cons s p)) (singleMove (SymPachnerStep.swap a b3)) =
          seqAppend (singleMove (SymPachnerStep.right a s))
            (seqAppend (mapRightS a p) (singleMove (SymPachnerStep.swap a b3))) := rfl
      rw [h1]
      refine .trans (.congAppend (.refl _) ih) ?_
      rw [← seqAppend_assoc]
      refine .trans (.congAppend (.swapNatR a s) (.refl _)) ?_
      simp only [singleMove, seqAppend, mapLeftS]
      exact .refl _

/-- Right-comb tree built from a nonempty list `(x, xs)`. -/
private def listComb {α : Type} : α → List α → BTree α
  | x, [] => BTree.leaf x
  | x, y :: ys => BTree.node (BTree.leaf x) (listComb y ys)

private theorem listComb_pair_eq {α : Type} {p q : α × List α} (h : p = q) :
    listComb p.1 p.2 = listComb q.1 q.2 :=
  congrArg (fun z => listComb z.1 z.2) h

/-- Nonempty list of leaves of a binary tree. -/
private def leavesNE {α : Type} : BTree α → α × List α
  | .leaf x => (x, [])
  | .node l r =>
      let pl := leavesNE l
      let pr := leavesNE r
      (pl.1, pl.2 ++ pr.1 :: pr.2)

private theorem leavesNE_to_leaves {α : Type} (t : BTree α) :
    (leavesNE t).1 :: (leavesNE t).2 = leaves t := by
  induction t with
  | leaf x => rfl
  | node l r ihl ihr =>
      simp only [leavesNE, leaves, ← ihl, ← ihr]
      rfl

private theorem combApp_listComb {α : Type} (t : BTree α) (y : α) (ys : List α) :
    combApp t (listComb y ys) = listComb (leavesNE t).1 ((leavesNE t).2 ++ y :: ys) := by
  induction t generalizing y ys with
  | leaf x => rfl
  | node l r ihl ihr =>
      simp only [combApp, leavesNE]
      rw [ihr y ys, ihl (leavesNE r).1 ((leavesNE r).2 ++ y :: ys), List.append_assoc]
      rfl

private theorem rightComb_eq_listComb {α : Type} (t : BTree α) :
    rightComb t = listComb (leavesNE t).1 (leavesNE t).2 := by
  induction t with
  | leaf x => rfl
  | node l r _ ihr =>
      simp only [rightComb, leavesNE]
      rw [ihr, combApp_listComb]

/-- Canonical normalization path from any tree `t` to `listComb (leavesNE t).1 (leavesNE t).2`. -/
private def normToList {α : Type} (t : BTree α) :
    MoveSeq PachnerStep t (listComb (leavesNE t).1 (leavesNE t).2) :=
  castEnd (rightComb_eq_listComb t) (normPath t)

/-- Swap adjacent entries at positions `k` and `k + 1` in a nonempty list `(x, xs)`. -/
private def swapAt {α : Type} : Nat → α → List α → α × List α
  | 0, x, [] => (x, [])
  | 0, x, y :: ys => (y, x :: ys)
  | _ + 1, x, [] => (x, [])
  | k + 1, x, y :: ys =>
      let p := swapAt k y ys
      (x, p.1 :: p.2)

private theorem swapAt_length {α : Type} (k : Nat) (x : α) (xs : List α) :
    (swapAt k x xs).2.length = xs.length := by
  induction k generalizing x xs with
  | zero =>
      cases xs with
      | nil => rfl
      | cons _ _ => rfl
  | succ k ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
          simp only [swapAt, List.length_cons, ih]

/-- Adjacent transposition move sequence on `listComb x xs`. -/
private def adjSwap {α : Type} : (k : Nat) → (x : α) → (xs : List α) →
    MoveSeq SymPachnerStep (listComb x xs) (listComb (swapAt k x xs).1 (swapAt k x xs).2)
  | 0, x, [] => MoveSeq.nil (BTree.leaf x)
  | 0, x, [y] => singleMove (SymPachnerStep.swap (BTree.leaf x) (BTree.leaf y))
  | 0, x, y :: z :: zs =>
      MoveSeq.cons (SymPachnerStep.assocL (BTree.leaf x) (BTree.leaf y) (listComb z zs))
        (MoveSeq.cons (SymPachnerStep.left (listComb z zs) (SymPachnerStep.swap (BTree.leaf x) (BTree.leaf y)))
          (singleMove (SymPachnerStep.assocR (BTree.leaf y) (BTree.leaf x) (listComb z zs))))
  | _ + 1, x, [] => MoveSeq.nil (BTree.leaf x)
  | k + 1, x, y :: ys => mapRightS (BTree.leaf x) (adjSwap k y ys)

private def applyWord {α : Type} : List Nat → α × List α → α × List α
  | [], p => p
  | k :: w, p => applyWord w (swapAt k p.1 p.2)

private theorem applyWord_append {α : Type} (w1 w2 : List Nat) (p : α × List α) :
    applyWord (w1 ++ w2) p = applyWord w2 (applyWord w1 p) := by
  induction w1 generalizing p with
  | nil => rfl
  | cons k w1 ih => exact ih (swapAt k p.1 p.2)

private theorem applyWord_length {α : Type} (w : List Nat) (p : α × List α) :
    (applyWord w p).2.length = p.2.length := by
  induction w generalizing p with
  | nil => rfl
  | cons k w ih =>
      simp only [applyWord]
      rw [ih, swapAt_length]

private def evalWord {α : Type} : (w : List Nat) → (p : α × List α) →
    MoveSeq SymPachnerStep (listComb p.1 p.2) (listComb (applyWord w p).1 (applyWord w p).2)
  | [], _ => MoveSeq.nil _
  | k :: w, p => seqAppend (adjSwap k p.1 p.2) (evalWord w (swapAt k p.1 p.2))

private theorem evalWord_append {α : Type} (w1 w2 : List Nat) (p : α × List α) :
    evalWord (w1 ++ w2) p =
      castEnd (listComb_pair_eq (applyWord_append w1 w2 p).symm)
        (seqAppend (evalWord w1 p) (evalWord w2 (applyWord w1 p))) := by
  induction w1 generalizing p with
  | nil => rfl
  | cons k w1 ih =>
      simp only [List.cons_append, evalWord, applyWord]
      rw [ih (swapAt k p.1 p.2), seqAppend_castEnd, seqAppend_assoc]

/-! ### Stage 4A: Reduction of Every `SymPachnerStep` to a Word of Adjacent Transpositions -/

/-- Lift a word on `(y, ys)` into the right child of `node (leaf x) (listComb y ys)`. -/
private theorem applyWord_shift {α : Type} (w : List Nat) (x y : α) (ys : List α) :
    applyWord (w.map (· + 1)) (x, y :: ys) =
      (x, (applyWord w (y, ys)).1 :: (applyWord w (y, ys)).2) := by
  induction w generalizing y ys with
  | nil => rfl
  | cons k w ih =>
      simp only [List.map_cons, applyWord, swapAt]
      exact ih (swapAt k y ys).1 (swapAt k y ys).2

private theorem evalWord_shift {α : Type} (w : List Nat) (x y : α) (ys : List α) :
    evalWord (w.map (· + 1)) (x, y :: ys) =
      castEnd (listComb_pair_eq (applyWord_shift w x y ys).symm)
        (mapRightS (BTree.leaf x) (evalWord w (y, ys))) := by
  induction w generalizing y ys with
  | nil => rfl
  | cons k w ih =>
      show seqAppend (mapRightS (BTree.leaf x) (adjSwap k y ys))
          (evalWord (w.map (· + 1)) (x, (swapAt k y ys).1 :: (swapAt k y ys).2)) =
        castEnd (listComb_pair_eq (applyWord_shift (k :: w) x y ys).symm)
          (mapRightS (BTree.leaf x) (seqAppend (adjSwap k y ys) (evalWord w (swapAt k y ys))))
      have hih := ih (swapAt k y ys).1 (swapAt k y ys).2
      have h1 : seqAppend (mapRightS (BTree.leaf x) (adjSwap k y ys))
          (evalWord (w.map (· + 1)) (x, (swapAt k y ys).1 :: (swapAt k y ys).2)) =
          seqAppend (mapRightS (BTree.leaf x) (adjSwap k y ys))
            (castEnd (listComb_pair_eq (applyWord_shift w x (swapAt k y ys).1 (swapAt k y ys).2).symm)
              (mapRightS (BTree.leaf x) (evalWord w (swapAt k y ys)))) :=
        congrArg (seqAppend (mapRightS (BTree.leaf x) (adjSwap k y ys))) hih
      have h2 := seqAppend_castEnd (p := mapRightS (BTree.leaf x) (adjSwap k y ys))
        (q := mapRightS (BTree.leaf x) (evalWord w (swapAt k y ys)))
        (listComb_pair_eq (applyWord_shift w x (swapAt k y ys).1 (swapAt k y ys).2).symm)
      have h3 : castEnd (listComb_pair_eq (applyWord_shift w x (swapAt k y ys).1 (swapAt k y ys).2).symm)
          (seqAppend (mapRightS (BTree.leaf x) (adjSwap k y ys))
            (mapRightS (BTree.leaf x) (evalWord w (swapAt k y ys)))) =
          castEnd (listComb_pair_eq (applyWord_shift (k :: w) x y ys).symm)
            (mapRightS (BTree.leaf x) (seqAppend (adjSwap k y ys) (evalWord w (swapAt k y ys)))) :=
        congrArg (castEnd (listComb_pair_eq (applyWord_shift (k :: w) x y ys).symm))
          (mapRightS_append (BTree.leaf x) (adjSwap k y ys) (evalWord w (swapAt k y ys))).symm
      exact h1.trans (h2.trans h3)

/-- Lift a word on `(x, xs)` acting on the prefix before `zs` (when all indices are `< xs.length`). -/
private def AllLt (n : Nat) : List Nat → Prop
  | [] => True
  | k :: w => k < n ∧ AllLt n w

private theorem allLt_mono {n m : Nat} (h : n ≤ m) {w : List Nat} (hw : AllLt n w) : AllLt m w := by
  induction w with
  | nil => trivial
  | cons k w ih => exact ⟨Nat.lt_of_lt_of_le hw.1 h, ih hw.2⟩

private theorem allLt_append {n : Nat} {w1 w2 : List Nat} (h1 : AllLt n w1) (h2 : AllLt n w2) :
    AllLt n (w1 ++ w2) := by
  induction w1 with
  | nil => exact h2
  | cons k w1 ih => exact ⟨h1.1, ih h1.2⟩

private theorem allLt_map_succ {n : Nat} {w : List Nat} (hw : AllLt n w) :
    AllLt (n + 1) (w.map (· + 1)) := by
  induction w with
  | nil => trivial
  | cons k w ih => exact ⟨Nat.succ_lt_succ hw.1, ih hw.2⟩

private theorem allLt_map_add {n m : Nat} {w : List Nat} (hw : AllLt n w) :
    AllLt (m + n) (w.map (· + m)) := by
  induction w with
  | nil => trivial
  | cons k w ih =>
      simp only [List.map_cons, AllLt]
      exact ⟨by have := hw.1; omega, ih hw.2⟩

private theorem swapAt_append {α : Type} {k : Nat} {x : α} {xs : List α} (hk : k < xs.length)
    (zs : List α) :
    swapAt k x (xs ++ zs) = ((swapAt k x xs).1, (swapAt k x xs).2 ++ zs) := by
  induction k generalizing x xs with
  | zero =>
      cases xs with
      | nil => simp at hk
      | cons y ys => rfl
  | succ k ih =>
      cases xs with
      | nil => simp at hk
      | cons y ys =>
          simp only [List.cons_append, swapAt]
          have hk' : k < ys.length := Nat.lt_of_succ_lt_succ hk
          rw [ih hk']

private theorem applyWord_append_right {α : Type} {w : List Nat} {x : α} {xs : List α}
    (hw : AllLt xs.length w) (zs : List α) :
    applyWord w (x, xs ++ zs) =
      ((applyWord w (x, xs)).1, (applyWord w (x, xs)).2 ++ zs) := by
  induction w generalizing x xs with
  | nil => rfl
  | cons k w ih =>
      simp only [applyWord]
      rw [swapAt_append hw.1 zs]
      have hlen : (swapAt k x xs).2.length = xs.length := swapAt_length k x xs
      exact ih (hlen ▸ hw.2)

private theorem leavesNE_listComb {α : Type} (x : α) (xs : List α) :
    leavesNE (listComb x xs) = (x, xs) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
      simp only [listComb, leavesNE, ih]
      rfl

private def mergeComb' {α : Type} (x : α) (xs : List α) (y : α) (ys : List α) :
    MoveSeq PachnerStep (BTree.node (listComb x xs) (listComb y ys)) (listComb x (xs ++ y :: ys)) := by
  have h : combApp (listComb x xs) (listComb y ys) = listComb x (xs ++ y :: ys) := by
    rw [combApp_listComb, leavesNE_listComb]
  exact castEnd h (appendPath (listComb x xs) (listComb y ys))

/-- Pushing `adjSwap k` on `listComb x xs` across `mergeComb'` when `k < xs.length`. -/
private theorem adjSwap_mergeLeft {α : Type} {k : Nat} {x : α} {xs : List α}
    (hk : k < xs.length) (y : α) (ys : List α) :
    SymEquiv true
      (seqAppend (mapLeftS (listComb y ys) (adjSwap k x xs))
        (embedSeq (mergeComb' (swapAt k x xs).1 (swapAt k x xs).2 y ys)))
      (seqAppend (embedSeq (mergeComb' x xs y ys))
        (castEnd (listComb_pair_eq (swapAt_append hk (y :: ys))) (adjSwap k x (xs ++ y :: ys)))) := by
  induction k generalizing x xs with
  | zero =>
      cases xs with
      | nil => simp at hk
      | cons a as =>
          cases as with
          | nil =>
              simp only [swapAt, adjSwap]
              have hm1 : SymEquiv true (embedSeq (mergeComb' x [a] y ys))
                  (singleMove (SymPachnerStep.assocR (BTree.leaf x) (BTree.leaf a) (listComb y ys))) :=
                sym_planar_unique true (mergeComb' x [a] y ys)
                  (singleMove (PachnerStep.assocR (BTree.leaf x) (BTree.leaf a) (listComb y ys)))
              have hm2 : SymEquiv true (embedSeq (mergeComb' a [x] y ys))
                  (singleMove (SymPachnerStep.assocR (BTree.leaf a) (BTree.leaf x) (listComb y ys))) :=
                sym_planar_unique true (mergeComb' a [x] y ys)
                  (singleMove (PachnerStep.assocR (BTree.leaf a) (BTree.leaf x) (listComb y ys)))
              refine .trans (.congAppend (.refl _) hm2) ?_
              refine .trans ?_ (.congAppend (.symm hm1) (.refl _))
              have hc : SymEquiv true
                  (seqAppend (singleMove (SymPachnerStep.assocR (BTree.leaf x) (BTree.leaf a) (listComb y ys)))
                    (MoveSeq.cons (SymPachnerStep.assocL (BTree.leaf x) (BTree.leaf a) (listComb y ys))
                      (MoveSeq.cons (SymPachnerStep.left (listComb y ys) (SymPachnerStep.swap (BTree.leaf x) (BTree.leaf a)))
                        (singleMove (SymPachnerStep.assocR (BTree.leaf a) (BTree.leaf x) (listComb y ys))))))
                  (MoveSeq.cons (SymPachnerStep.left (listComb y ys) (SymPachnerStep.swap (BTree.leaf x) (BTree.leaf a)))
                    (singleMove (SymPachnerStep.assocR (BTree.leaf a) (BTree.leaf x) (listComb y ys)))) := by
                have hsplit : seqAppend (singleMove (SymPachnerStep.assocR (BTree.leaf x) (BTree.leaf a) (listComb y ys)))
                    (MoveSeq.cons (SymPachnerStep.assocL (BTree.leaf x) (BTree.leaf a) (listComb y ys))
                      (MoveSeq.cons (SymPachnerStep.left (listComb y ys) (SymPachnerStep.swap (BTree.leaf x) (BTree.leaf a)))
                        (singleMove (SymPachnerStep.assocR (BTree.leaf a) (BTree.leaf x) (listComb y ys))))) =
                    seqAppend (seqAppend (singleMove (SymPachnerStep.assocR (BTree.leaf x) (BTree.leaf a) (listComb y ys)))
                        (singleMove (SymPachnerStep.assocL (BTree.leaf x) (BTree.leaf a) (listComb y ys))))
                      (MoveSeq.cons (SymPachnerStep.left (listComb y ys) (SymPachnerStep.swap (BTree.leaf x) (BTree.leaf a)))
                        (singleMove (SymPachnerStep.assocR (BTree.leaf a) (BTree.leaf x) (listComb y ys)))) := rfl
                rw [hsplit]
                exact .congAppend (.invRL _ _ _) (.refl _)
              exact .symm hc
          | cons b bs =>
              simp only [List.cons_append, swapAt, adjSwap]
              let r1 := listComb b bs
              let r2 := listComb y ys
              let r12 := listComb b (bs ++ y :: ys)
              let pA : MoveSeq PachnerStep
                  (BTree.node (listComb x (a :: b :: bs)) r2)
                  (BTree.node (BTree.node (BTree.leaf x) (BTree.leaf a)) r12) :=
                MoveSeq.cons (PachnerStep.left r2 (PachnerStep.assocL (BTree.leaf x) (BTree.leaf a) r1))
                  (MoveSeq.cons (PachnerStep.assocR (BTree.node (BTree.leaf x) (BTree.leaf a)) r1 r2)
                    (mapRightP (BTree.node (BTree.leaf x) (BTree.leaf a)) (mergeComb' b bs y ys)))
              let pB : MoveSeq PachnerStep
                  (BTree.node (listComb a (x :: b :: bs)) r2)
                  (BTree.node (BTree.node (BTree.leaf a) (BTree.leaf x)) r12) :=
                MoveSeq.cons (PachnerStep.left r2 (PachnerStep.assocL (BTree.leaf a) (BTree.leaf x) r1))
                  (MoveSeq.cons (PachnerStep.assocR (BTree.node (BTree.leaf a) (BTree.leaf x)) r1 r2)
                    (mapRightP (BTree.node (BTree.leaf a) (BTree.leaf x)) (mergeComb' b bs y ys)))
              have hM1 : SymEquiv true (embedSeq (mergeComb' x (a :: b :: bs) y ys))
                  (seqAppend (embedSeq pA) (singleMove (SymPachnerStep.assocR (BTree.leaf x) (BTree.leaf a) r12))) := by
                have h := sym_planar_unique true (mergeComb' x (a :: b :: bs) y ys)
                  (seqAppend pA (singleMove (PachnerStep.assocR (BTree.leaf x) (BTree.leaf a) r12)))
                simp only [embedSeq_append, embedSeq, singleMove] at h
                exact h
              have hM2 : SymEquiv true (embedSeq (mergeComb' a (x :: b :: bs) y ys))
                  (seqAppend (embedSeq pB) (singleMove (SymPachnerStep.assocR (BTree.leaf a) (BTree.leaf x) r12))) := by
                have h := sym_planar_unique true (mergeComb' a (x :: b :: bs) y ys)
                  (seqAppend pB (singleMove (PachnerStep.assocR (BTree.leaf a) (BTree.leaf x) r12)))
                simp only [embedSeq_append, embedSeq, singleMove] at h
                exact h
              refine .trans (.congAppend (.refl _) hM2) ?_
              refine .trans ?_ (.congAppend (.symm hM1) (.refl _))
              have hrhs : SymEquiv true
                  (seqAppend (seqAppend (embedSeq pA) (singleMove (SymPachnerStep.assocR (BTree.leaf x) (BTree.leaf a) r12)))
                    (MoveSeq.cons (SymPachnerStep.assocL (BTree.leaf x) (BTree.leaf a) r12)
                      (MoveSeq.cons (SymPachnerStep.left r12 (SymPachnerStep.swap (BTree.leaf x) (BTree.leaf a)))
                        (singleMove (SymPachnerStep.assocR (BTree.leaf a) (BTree.leaf x) r12)))))
                  (seqAppend (embedSeq pA)
                    (MoveSeq.cons (SymPachnerStep.left r12 (SymPachnerStep.swap (BTree.leaf x) (BTree.leaf a)))
                      (singleMove (SymPachnerStep.assocR (BTree.leaf a) (BTree.leaf x) r12)))) := by
                rw [seqAppend_assoc]
                have hsplit : seqAppend (singleMove (SymPachnerStep.assocR (BTree.leaf x) (BTree.leaf a) r12))
                    (MoveSeq.cons (SymPachnerStep.assocL (BTree.leaf x) (BTree.leaf a) r12)
                      (MoveSeq.cons (SymPachnerStep.left r12 (SymPachnerStep.swap (BTree.leaf x) (BTree.leaf a)))
                        (singleMove (SymPachnerStep.assocR (BTree.leaf a) (BTree.leaf x) r12)))) =
                    seqAppend (seqAppend (singleMove (SymPachnerStep.assocR (BTree.leaf x) (BTree.leaf a) r12))
                        (singleMove (SymPachnerStep.assocL (BTree.leaf x) (BTree.leaf a) r12)))
                      (MoveSeq.cons (SymPachnerStep.left r12 (SymPachnerStep.swap (BTree.leaf x) (BTree.leaf a)))
                        (singleMove (SymPachnerStep.assocR (BTree.leaf a) (BTree.leaf x) r12))) := rfl
                rw [hsplit]
                exact .congAppend (.refl _) (.congAppend (.invRL _ _ _) (.refl _))
              refine .trans ?_ (.symm hrhs)
              have hlhs1 : SymEquiv true
                  (seqAppend (mapLeftS r2 (MoveSeq.cons (SymPachnerStep.assocL (BTree.leaf x) (BTree.leaf a) r1)
                      (MoveSeq.cons (SymPachnerStep.left r1 (SymPachnerStep.swap (BTree.leaf x) (BTree.leaf a)))
                        (singleMove (SymPachnerStep.assocR (BTree.leaf a) (BTree.leaf x) r1)))))
                    (seqAppend (embedSeq pB) (singleMove (SymPachnerStep.assocR (BTree.leaf a) (BTree.leaf x) r12))))
                  (seqAppend (singleMove (SymPachnerStep.left r2 (SymPachnerStep.assocL (BTree.leaf x) (BTree.leaf a) r1)))
                    (seqAppend (singleMove (SymPachnerStep.left r2 (SymPachnerStep.left r1 (SymPachnerStep.swap (BTree.leaf x) (BTree.leaf a)))))
                      (seqAppend (singleMove (SymPachnerStep.assocR (BTree.node (BTree.leaf a) (BTree.leaf x)) r1 r2))
                        (seqAppend (mapRightS (BTree.node (BTree.leaf a) (BTree.leaf x)) (embedSeq (mergeComb' b bs y ys)))
                          (singleMove (SymPachnerStep.assocR (BTree.leaf a) (BTree.leaf x) r12)))))) := by
                have hexp : seqAppend (mapLeftS r2 (MoveSeq.cons (SymPachnerStep.assocL (BTree.leaf x) (BTree.leaf a) r1)
                      (MoveSeq.cons (SymPachnerStep.left r1 (SymPachnerStep.swap (BTree.leaf x) (BTree.leaf a)))
                        (singleMove (SymPachnerStep.assocR (BTree.leaf a) (BTree.leaf x) r1)))))
                    (seqAppend (embedSeq pB) (singleMove (SymPachnerStep.assocR (BTree.leaf a) (BTree.leaf x) r12))) =
                    seqAppend (singleMove (SymPachnerStep.left r2 (SymPachnerStep.assocL (BTree.leaf x) (BTree.leaf a) r1)))
                      (seqAppend (singleMove (SymPachnerStep.left r2 (SymPachnerStep.left r1 (SymPachnerStep.swap (BTree.leaf x) (BTree.leaf a)))))
                        (seqAppend
                          (seqAppend (singleMove (SymPachnerStep.left r2 (SymPachnerStep.assocR (BTree.leaf a) (BTree.leaf x) r1)))
                            (singleMove (SymPachnerStep.left r2 (SymPachnerStep.assocL (BTree.leaf a) (BTree.leaf x) r1))))
                          (seqAppend (singleMove (SymPachnerStep.assocR (BTree.node (BTree.leaf a) (BTree.leaf x)) r1 r2))
                            (seqAppend (mapRightS (BTree.node (BTree.leaf a) (BTree.leaf x)) (embedSeq (mergeComb' b bs y ys)))
                              (singleMove (SymPachnerStep.assocR (BTree.leaf a) (BTree.leaf x) r12)))))) := by
                  dsimp only [pB, mapLeftS, embedSeq, embedStep, singleMove, seqAppend]
                  rw [embedSeq_mapRight]
                  rfl
                rw [hexp]
                exact .congAppend (.refl _) (.congAppend (.refl _)
                  (.congAppend (.congLeft r2 (.invRL (BTree.leaf a) (BTree.leaf x) r1)) (.refl _)))
              refine .trans hlhs1 ?_
              have hstep1 : SymEquiv true
                  (seqAppend (singleMove (SymPachnerStep.left r2 (SymPachnerStep.left r1 (SymPachnerStep.swap (BTree.leaf x) (BTree.leaf a)))))
                    (singleMove (SymPachnerStep.assocR (BTree.node (BTree.leaf a) (BTree.leaf x)) r1 r2)))
                  (seqAppend (singleMove (SymPachnerStep.assocR (BTree.node (BTree.leaf x) (BTree.leaf a)) r1 r2))
                    (singleMove (SymPachnerStep.left (BTree.node r1 r2) (SymPachnerStep.swap (BTree.leaf x) (BTree.leaf a))))) :=
                .nat1 (SymPachnerStep.swap (BTree.leaf x) (BTree.leaf a)) r1 r2
              have hstep2 : SymEquiv true
                  (seqAppend (singleMove (SymPachnerStep.left (BTree.node r1 r2) (SymPachnerStep.swap (BTree.leaf x) (BTree.leaf a))))
                    (mapRightS (BTree.node (BTree.leaf a) (BTree.leaf x)) (embedSeq (mergeComb' b bs y ys))))
                  (seqAppend (mapRightS (BTree.node (BTree.leaf x) (BTree.leaf a)) (embedSeq (mergeComb' b bs y ys)))
                    (singleMove (SymPachnerStep.left r12 (SymPachnerStep.swap (BTree.leaf x) (BTree.leaf a))))) :=
                sym_comm_step_seq true (SymPachnerStep.swap (BTree.leaf x) (BTree.leaf a)) (embedSeq (mergeComb' b bs y ys))
              rw [← seqAppend_assoc (singleMove (SymPachnerStep.left r2 (SymPachnerStep.left r1 (SymPachnerStep.swap (BTree.leaf x) (BTree.leaf a)))))]
              refine .trans (.congAppend (.refl _) (.congAppend hstep1 (.refl _))) ?_
              have hass2 : seqAppend (singleMove (SymPachnerStep.left r2 (SymPachnerStep.assocL (BTree.leaf x) (BTree.leaf a) r1)))
                  (seqAppend (seqAppend (singleMove (SymPachnerStep.assocR (BTree.node (BTree.leaf x) (BTree.leaf a)) r1 r2))
                      (singleMove (SymPachnerStep.left (BTree.node r1 r2) (SymPachnerStep.swap (BTree.leaf x) (BTree.leaf a)))))
                    (seqAppend (mapRightS (BTree.node (BTree.leaf a) (BTree.leaf x)) (embedSeq (mergeComb' b bs y ys)))
                      (singleMove (SymPachnerStep.assocR (BTree.leaf a) (BTree.leaf x) r12)))) =
                  seqAppend (singleMove (SymPachnerStep.left r2 (SymPachnerStep.assocL (BTree.leaf x) (BTree.leaf a) r1)))
                    (seqAppend (singleMove (SymPachnerStep.assocR (BTree.node (BTree.leaf x) (BTree.leaf a)) r1 r2))
                      (seqAppend (seqAppend (singleMove (SymPachnerStep.left (BTree.node r1 r2) (SymPachnerStep.swap (BTree.leaf x) (BTree.leaf a))))
                          (mapRightS (BTree.node (BTree.leaf a) (BTree.leaf x)) (embedSeq (mergeComb' b bs y ys))))
                        (singleMove (SymPachnerStep.assocR (BTree.leaf a) (BTree.leaf x) r12)))) := by
                simp only [singleMove, seqAppend]
              change SymEquiv true
                (seqAppend (singleMove (SymPachnerStep.left r2 (SymPachnerStep.assocL (BTree.leaf x) (BTree.leaf a) r1)))
                  (seqAppend (seqAppend (singleMove (SymPachnerStep.assocR (BTree.node (BTree.leaf x) (BTree.leaf a)) r1 r2))
                      (singleMove (SymPachnerStep.left (BTree.node r1 r2) (SymPachnerStep.swap (BTree.leaf x) (BTree.leaf a)))))
                    (seqAppend (mapRightS (BTree.node (BTree.leaf a) (BTree.leaf x)) (embedSeq (mergeComb' b bs y ys)))
                      (singleMove (SymPachnerStep.assocR (BTree.leaf a) (BTree.leaf x) r12))))) _
              rw [hass2]
              refine .trans (.congAppend (.refl _) (.congAppend (.refl _) (.congAppend hstep2 (.refl _)))) ?_
              simp only [pA, embedSeq, embedStep, embedSeq_mapRight, singleMove, seqAppend, seqAppend_assoc]
              exact .refl _
  | succ k ih =>
      cases xs with
      | nil => simp at hk
      | cons a as =>
          have hk' : k < as.length := Nat.lt_of_succ_lt_succ hk
          simp only [List.cons_append, swapAt, adjSwap, listComb]
          let r := listComb y ys
          have hm1 : SymEquiv true (embedSeq (mergeComb' x (a :: as) y ys))
              (seqAppend (singleMove (SymPachnerStep.assocR (BTree.leaf x) (listComb a as) r))
                (mapRightS (BTree.leaf x) (embedSeq (mergeComb' a as y ys)))) :=
            sym_planar_unique_s_mr (mergeComb' x (a :: as) y ys)
              (PachnerStep.assocR (BTree.leaf x) (listComb a as) r) (mergeComb' a as y ys)
          have hm2 : SymEquiv true (embedSeq (mergeComb' x ((swapAt k a as).1 :: (swapAt k a as).2) y ys))
              (seqAppend (singleMove (SymPachnerStep.assocR (BTree.leaf x) (listComb (swapAt k a as).1 (swapAt k a as).2) r))
                (mapRightS (BTree.leaf x) (embedSeq (mergeComb' (swapAt k a as).1 (swapAt k a as).2 y ys)))) :=
            sym_planar_unique_s_mr (mergeComb' x ((swapAt k a as).1 :: (swapAt k a as).2) y ys)
              (PachnerStep.assocR (BTree.leaf x) (listComb (swapAt k a as).1 (swapAt k a as).2) r)
              (mergeComb' (swapAt k a as).1 (swapAt k a as).2 y ys)
          refine .trans (.congAppend (.refl _) hm2) ?_
          refine .trans (sym_assoc_l _ _ _) ?_
          refine .trans (.congAppend (sym_nat2_seq true (BTree.leaf x) (adjSwap k a as) r) (.refl _)) ?_
          rw [seqAppend_assoc, ← mapRightS_append]
          refine .trans (.congAppend (.refl _) (.congRight (BTree.leaf x) (ih (x := a) hk'))) ?_
          rw [mapRightS_append, ← seqAppend_assoc]
          refine .trans (.congAppend (.symm hm1) (.refl _)) ?_
          rw [mapRightS_castEnd]
          exact .refl _

private theorem evalWord_mergeLeft {α : Type} {w : List Nat} {x : α} {xs : List α}
    (hw : AllLt xs.length w) (y : α) (ys : List α) :
    SymEquiv true
      (seqAppend (mapLeftS (listComb y ys) (evalWord w (x, xs)))
        (embedSeq (mergeComb' (applyWord w (x, xs)).1 (applyWord w (x, xs)).2 y ys)))
      (seqAppend (embedSeq (mergeComb' x xs y ys))
        (castEnd (listComb_pair_eq (applyWord_append_right hw (y :: ys)))
          (evalWord w (x, xs ++ y :: ys)))) := by
  induction w generalizing x xs with
  | nil =>
      simp only [evalWord, applyWord, mapLeftS, seqAppend, castEnd]
      rw [seqAppend_nil]
      exact .refl _
  | cons k w ih =>
      simp only [evalWord, mapLeftS_append, applyWord]
      rw [seqAppend_assoc]
      have hlen : (swapAt k x xs).2.length = xs.length := swapAt_length k x xs
      have hih := ih (x := (swapAt k x xs).1) (xs := (swapAt k x xs).2) (hlen ▸ hw.2)
      refine .trans (.congAppend (.refl _) hih) ?_
      rw [← seqAppend_assoc]
      refine .trans (.congAppend (adjSwap_mergeLeft hw.1 y ys) (.refl _)) ?_
      rw [seqAppend_assoc]
      refine .congAppend (.refl _) ?_
      have hgen : ∀ (p q : α × List α) (h1 : p = q) (h2 : applyWord w p = applyWord w q)
          (s1 : MoveSeq SymPachnerStep (listComb x (xs ++ y :: ys)) (listComb p.1 p.2))
          (s2 : MoveSeq SymPachnerStep (listComb p.1 p.2) (listComb (applyWord w p).1 (applyWord w p).2))
          (h3 : applyWord w q = ((applyWord w (swapAt k x xs)).1, (applyWord w (swapAt k x xs)).2 ++ y :: ys)),
          seqAppend (castEnd (listComb_pair_eq h1) s1)
            (castEnd (listComb_pair_eq h3) (evalWord w q)) =
          castEnd (listComb_pair_eq (h2.trans h3)) (seqAppend s1 (evalWord w p)) := by
        intro p q h1 h2 s1 s2 h3
        cases h1
        rw [seqAppend_castEnd]
        rfl
      have h1 := swapAt_append (x := x) hw.1 (y :: ys)
      have h2 := congrArg (applyWord w) h1
      have h3 := applyWord_append_right (x := (swapAt k x xs).1) (hlen ▸ hw.2) (y :: ys)
      have heq := hgen (swapAt k x (xs ++ y :: ys)) ((swapAt k x xs).1, (swapAt k x xs).2 ++ y :: ys)
        h1 h2 (adjSwap k x (xs ++ y :: ys)) (evalWord w (swapAt k x (xs ++ y :: ys))) h3
      rw [heq]
      exact .refl _

/-- Pushing a right-subtree word across `mergeComb'`, shifting indices by `xs.length + 1`. -/
private theorem shift_n_applyWord {α : Type} (w : List Nat) (x : α) (xs : List α) (y : α) (ys : List α) :
    applyWord (w.map (· + (xs.length + 1))) (x, xs ++ y :: ys) =
      (x, xs ++ (applyWord w (y, ys)).1 :: (applyWord w (y, ys)).2) := by
  induction xs generalizing x with
  | nil =>
      simp only [List.length_nil, Nat.zero_add, List.nil_append]
      exact applyWord_shift w x y ys
  | cons a as ih =>
      simp only [List.length_cons, List.cons_append]
      have hmap : ∀ u : List Nat, u.map (· + (as.length + 1 + 1)) = (u.map (· + (as.length + 1))).map (· + 1) := by
        intro u
        induction u with
        | nil => rfl
        | cons k u ihu =>
            simp only [List.map_cons, Nat.add_assoc]
            rw [ihu]
      rw [hmap w, applyWord_shift, ih a]

private theorem evalWord_mergeRight {α : Type} (w : List Nat) (x : α) (xs : List α) (y : α) (ys : List α) :
    SymEquiv true
      (seqAppend (mapRightS (listComb x xs) (evalWord w (y, ys)))
        (embedSeq (mergeComb' x xs (applyWord w (y, ys)).1 (applyWord w (y, ys)).2)))
      (seqAppend (embedSeq (mergeComb' x xs y ys))
        (castEnd (listComb_pair_eq (shift_n_applyWord w x xs y ys))
          (evalWord (w.map (· + (xs.length + 1))) (x, xs ++ y :: ys)))) := by
  induction xs generalizing x with
  | nil =>
      simp only [listComb, List.nil_append]
      have hm1 : SymEquiv true (embedSeq (mergeComb' x [] y ys)) (.nil _) :=
        sym_planar_unique true (mergeComb' x [] y ys) (.nil _)
      have hm2 : SymEquiv true (embedSeq (mergeComb' x [] (applyWord w (y, ys)).1 (applyWord w (y, ys)).2)) (.nil _) :=
        sym_planar_unique true (mergeComb' x [] (applyWord w (y, ys)).1 (applyWord w (y, ys)).2) (.nil _)
      refine .trans (.congAppend (.refl _) hm2) ?_
      refine .trans (sym_seqAppend_nil_r _) ?_
      refine .trans ?_ (.congAppend (.symm hm1) (.refl _))
      simp only [seqAppend, List.length_nil]
      rw [evalWord_shift]
      exact sym_refl_castEnd2 _ _ _
  | cons a as ih =>
      simp only [List.cons_append, listComb]
      let r1 := listComb y ys
      let r2 := listComb (applyWord w (y, ys)).1 (applyWord w (y, ys)).2
      have hm1 : SymEquiv true (embedSeq (mergeComb' x (a :: as) y ys))
          (seqAppend (singleMove (SymPachnerStep.assocR (BTree.leaf x) (listComb a as) r1))
            (mapRightS (BTree.leaf x) (embedSeq (mergeComb' a as y ys)))) :=
        sym_planar_unique_s_mr (mergeComb' x (a :: as) y ys)
          (PachnerStep.assocR (BTree.leaf x) (listComb a as) r1) (mergeComb' a as y ys)
      have hm2 : SymEquiv true (embedSeq (mergeComb' x (a :: as) (applyWord w (y, ys)).1 (applyWord w (y, ys)).2))
          (seqAppend (singleMove (SymPachnerStep.assocR (BTree.leaf x) (listComb a as) r2))
            (mapRightS (BTree.leaf x) (embedSeq (mergeComb' a as (applyWord w (y, ys)).1 (applyWord w (y, ys)).2)))) :=
        sym_planar_unique_s_mr (mergeComb' x (a :: as) (applyWord w (y, ys)).1 (applyWord w (y, ys)).2)
          (PachnerStep.assocR (BTree.leaf x) (listComb a as) r2)
          (mergeComb' a as (applyWord w (y, ys)).1 (applyWord w (y, ys)).2)
      refine .trans (.congAppend (.refl _) hm2) ?_
      refine .trans (sym_assoc_l _ _ _) ?_
      refine .trans (.congAppend (sym_nat3_seq true (BTree.leaf x) (listComb a as) (evalWord w (y, ys))) (.refl _)) ?_
      rw [seqAppend_assoc, ← mapRightS_append]
      refine .trans (.congAppend (.refl _) (.congRight (BTree.leaf x) (ih a))) ?_
      rw [mapRightS_append, ← seqAppend_assoc]
      refine .trans (.congAppend (.symm hm1) (.refl _)) ?_
      have hmap_gen : ∀ u : List Nat, u.map (· + ((a :: as).length + 1)) = (u.map (· + (as.length + 1))).map (· + 1) := by
        intro u
        induction u with
        | nil => rfl
        | cons k u ihu =>
            rw [List.map_cons, List.map_cons, List.map_cons, ihu]
            exact congrArg (· :: _) (by simp only [List.length_cons]; omega)
      have hmap : w.map (· + ((a :: as).length + 1)) = (w.map (· + (as.length + 1))).map (· + 1) := hmap_gen w
      have hfin :
          mapRightS (BTree.leaf x)
            (castEnd (listComb_pair_eq (shift_n_applyWord w a as y ys))
              (evalWord (w.map (· + (as.length + 1))) (a, as ++ y :: ys))) =
          castEnd (listComb_pair_eq (shift_n_applyWord w x (a :: as) y ys))
            (evalWord (w.map (· + ((a :: as).length + 1))) (x, a :: (as ++ y :: ys))) := by
        rw [mapRightS_castEnd]
        have hgen : ∀ (w1 w2 : List Nat) (hw : w1 = w2)
            (h : listComb (applyWord w1 (x, a :: (as ++ y :: ys))).1 (applyWord w1 (x, a :: (as ++ y :: ys))).2 =
                 listComb x (a :: (as ++ (applyWord w (y, ys)).1 :: (applyWord w (y, ys)).2))),
            castEnd h (evalWord w1 (x, a :: (as ++ y :: ys))) =
            castEnd (hw ▸ h) (evalWord w2 (x, a :: (as ++ y :: ys))) := by
          intro w1 w2 hw h; cases hw; rfl
        rw [hgen (w.map (· + ((a :: as).length + 1))) ((w.map (· + (as.length + 1))).map (· + 1)) hmap]
        rw [evalWord_shift]
        exact castEnd_eq_nested _ _ _ _
      rw [hfin]
      exact .refl _

/-- Bubble a single leaf `x` past a right-comb `listComb y ys` using adjacent swaps `[0, 1, ..., ys.length]`. -/
private def bubbleRight : Nat → List Nat
  | 0 => [0]
  | n + 1 => 0 :: (bubbleRight n).map (· + 1)

private theorem bubbleRight_allLt (n : Nat) : AllLt (n + 1) (bubbleRight n) := by
  induction n with
  | zero => exact ⟨Nat.zero_lt_succ 0, trivial⟩
  | succ n ih => exact ⟨Nat.zero_lt_succ _, allLt_map_succ ih⟩

private theorem applyWord_bubbleRight {α : Type} (x y : α) (ys : List α) :
    applyWord (bubbleRight ys.length) (x, y :: ys) = (y, ys ++ [x]) := by
  induction ys generalizing y with
  | nil => rfl
  | cons z zs ih =>
      simp only [List.length_cons, bubbleRight, applyWord, swapAt, List.cons_append]
      rw [applyWord_shift, ih z]

/-- Hexagon decomposes `swap (leaf x) (listComb y ys)` into `bubbleRight ys.length`! -/
private theorem swap_leaf_comb {α : Type} (x y : α) (ys : List α) :
    SymEquiv true
      (seqAppend (singleMove (SymPachnerStep.swap (BTree.leaf x) (listComb y ys)))
        (embedSeq (mergeComb' y ys x [])))
      (castEnd (listComb_pair_eq (applyWord_bubbleRight x y ys))
        (evalWord (bubbleRight ys.length) (x, y :: ys))) := by
  induction ys generalizing y with
  | nil =>
      have hm : SymEquiv true (embedSeq (mergeComb' y [] x [])) (.nil _) :=
        sym_planar_unique true (mergeComb' y [] x []) (.nil _)
      exact .trans (.congAppend (.refl _) hm) (sym_seqAppend_nil_r _)
  | cons z zs ih =>
      simp only [List.cons_append, listComb]
      let a := BTree.leaf x
      let b := BTree.leaf y
      let c := listComb z zs
      have hhex : SymEquiv true
          (seqAppend (singleMove (SymPachnerStep.swap a (BTree.node b c))) (singleMove (SymPachnerStep.assocR b c a)))
          (seqAppend (adjSwap 0 x (y :: z :: zs)) (mapRightS b (singleMove (SymPachnerStep.swap a c)))) := by
        refine sym_cancel_l_of_eq true (singleMove (SymPachnerStep.assocR a b c)) ?_
        have hl : seqAppend (singleMove (SymPachnerStep.assocR a b c))
            (seqAppend (singleMove (SymPachnerStep.swap a (BTree.node b c))) (singleMove (SymPachnerStep.assocR b c a))) =
            MoveSeq.cons (SymPachnerStep.assocR a b c)
              (MoveSeq.cons (SymPachnerStep.swap a (BTree.node b c)) (singleMove (SymPachnerStep.assocR b c a))) := rfl
        rw [hl]
        refine .trans (.hex rfl a b c) ?_
        have hr : SymEquiv true
            (seqAppend (singleMove (SymPachnerStep.assocR a b c))
              (seqAppend (adjSwap 0 x (y :: z :: zs)) (mapRightS b (singleMove (SymPachnerStep.swap a c)))))
            (MoveSeq.cons (SymPachnerStep.left c (SymPachnerStep.swap a b))
              (MoveSeq.cons (SymPachnerStep.assocR b a c) (singleMove (SymPachnerStep.right b (SymPachnerStep.swap a c))))) := by
          have hsplit : seqAppend (singleMove (SymPachnerStep.assocR a b c))
              (seqAppend (adjSwap 0 x (y :: z :: zs)) (mapRightS b (singleMove (SymPachnerStep.swap a c)))) =
              seqAppend (seqAppend (singleMove (SymPachnerStep.assocR a b c)) (singleMove (SymPachnerStep.assocL a b c)))
                (MoveSeq.cons (SymPachnerStep.left c (SymPachnerStep.swap a b))
                  (MoveSeq.cons (SymPachnerStep.assocR b a c) (singleMove (SymPachnerStep.right b (SymPachnerStep.swap a c))))) := rfl
          rw [hsplit]
          exact .congAppend (.invRL a b c) (.refl _)
        exact .symm hr
      have hm : SymEquiv true (embedSeq (mergeComb' y (z :: zs) x []))
          (seqAppend (singleMove (SymPachnerStep.assocR b c a))
            (mapRightS b (embedSeq (mergeComb' z zs x [])))) :=
        sym_planar_unique_s_mr (mergeComb' y (z :: zs) x [])
          (PachnerStep.assocR b c a) (mergeComb' z zs x [])
      refine .trans (.congAppend (.refl _) hm) ?_
      refine .trans (sym_assoc_l _ _ _) ?_
      refine .trans (.congAppend hhex (.refl _)) ?_
      refine .trans (sym_assoc_r _ _ _) ?_
      refine .trans (.congAppend (.refl _) (sym_mapRightS_append_l _ _ _)) ?_
      refine .trans (.congAppend (.refl _) (.congRight b (ih z))) ?_
      refine .trans (sym_seqAppend_mapRightS_castEnd _ _ _) ?_
      have hsh : evalWord (bubbleRight (z :: zs).length) (x, y :: z :: zs) =
          castEnd (listComb_pair_eq (applyWord_shift (bubbleRight zs.length) y x (z :: zs)).symm)
            (seqAppend (adjSwap 0 x (y :: z :: zs))
              (mapRightS b (evalWord (bubbleRight zs.length) (x, z :: zs)))) := by
        show seqAppend (adjSwap 0 x (y :: z :: zs))
            (evalWord ((bubbleRight zs.length).map (· + 1)) (y, x :: z :: zs)) = _
        exact (congrArg (seqAppend (adjSwap 0 x (y :: z :: zs)))
          (evalWord_shift (bubbleRight zs.length) y x (z :: zs))).trans
          (seqAppend_castEnd (p := adjSwap 0 x (y :: z :: zs))
            (q := mapRightS (BTree.leaf y) (evalWord (bubbleRight zs.length) (x, z :: zs))) _)
      exact sym_castEnd_eq _ _ hsh

/-- Dual hexagon: swap of two right-combs `listComb x xs` and `listComb y ys` decomposes into a word. -/
private theorem swap_comb_comb {α : Type} (x : α) (xs : List α) (y : α) (ys : List α) :
    ∃ w : List Nat, AllLt (xs.length + ys.length + 1) w ∧
      ∃ h : applyWord w (x, xs ++ y :: ys) = (y, ys ++ x :: xs),
        SymEquiv true
          (seqAppend (singleMove (SymPachnerStep.swap (listComb x xs) (listComb y ys)))
            (embedSeq (mergeComb' y ys x xs)))
          (seqAppend (embedSeq (mergeComb' x xs y ys))
            (castEnd (listComb_pair_eq h) (evalWord w (x, xs ++ y :: ys)))) := by
  induction xs generalizing x with
  | nil =>
      refine ⟨bubbleRight ys.length, ?_, applyWord_bubbleRight x y ys, ?_⟩
      · simpa only [List.length_nil, Nat.zero_add] using bubbleRight_allLt ys.length
      · have hm : SymEquiv true (embedSeq (mergeComb' x [] y ys)) (.nil _) :=
          sym_planar_unique true (mergeComb' x [] y ys) (.nil _)
        refine .trans (swap_leaf_comb x y ys) ?_
        refine .trans ?_ (.congAppend (.symm hm) (.refl _))
        exact .refl _
  | cons a as ih =>
      obtain ⟨w1, hw1, h1, heq1⟩ := ih a
      let w2 := bubbleRight ys.length
      let w := w1.map (· + 1) ++ w2
      have hallLt : AllLt ((a :: as).length + ys.length + 1) w := by
        have h1' : AllLt ((a :: as).length + ys.length + 1) (w1.map (· + 1)) := by
          have h := allLt_map_succ hw1
          exact allLt_mono (by simp only [List.length_cons]; omega) h
        have h2' : AllLt ((a :: as).length + ys.length + 1) w2 :=
          allLt_mono (by simp only [List.length_cons]; omega) (bubbleRight_allLt ys.length)
        exact allLt_append h1' h2'
      have happ : applyWord w (x, a :: as ++ y :: ys) = (y, ys ++ x :: a :: as) := by
        rw [applyWord_append, List.cons_append, applyWord_shift, h1]
        have hlt : AllLt (y :: ys).length w2 := bubbleRight_allLt ys.length
        have hsplit : (x, y :: (ys ++ a :: as)) = (x, (y :: ys) ++ a :: as) := rfl
        rw [hsplit, applyWord_append_right hlt (a :: as), applyWord_bubbleRight]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      refine ⟨w, hallLt, happ, ?_⟩
      let lx := BTree.leaf x
      let la := listComb a as
      let ly := listComb y ys
      have hdualHex : SymEquiv true
          (singleMove (SymPachnerStep.swap (BTree.node lx la) ly))
          (seqAppend (singleMove (SymPachnerStep.assocR lx la ly))
            (seqAppend (mapRightS lx (singleMove (SymPachnerStep.swap la ly)))
              (seqAppend (singleMove (SymPachnerStep.assocL lx ly la))
                (seqAppend (mapLeftS la (singleMove (SymPachnerStep.swap lx ly)))
                  (singleMove (SymPachnerStep.assocR ly lx la)))))) := by
        refine sym_cancel_l_of_eq true (singleMove (SymPachnerStep.swap ly (BTree.node lx la))) ?_
        have hl : SymEquiv true
            (seqAppend (singleMove (SymPachnerStep.swap ly (BTree.node lx la))) (singleMove (SymPachnerStep.swap (BTree.node lx la) ly)))
            (.nil _) := .swapInv ly (BTree.node lx la)
        refine .trans hl ?_
        refine sym_cancel_l_of_eq true (singleMove (SymPachnerStep.assocR ly lx la)) ?_
        rw [seqAppend_nil]
        have hstep1 : SymEquiv true
            (seqAppend (singleMove (SymPachnerStep.assocR ly lx la))
              (seqAppend (singleMove (SymPachnerStep.swap ly (BTree.node lx la)))
                (seqAppend (singleMove (SymPachnerStep.assocR lx la ly))
                  (seqAppend (mapRightS lx (singleMove (SymPachnerStep.swap la ly)))
                    (seqAppend (singleMove (SymPachnerStep.assocL lx ly la))
                      (seqAppend (mapLeftS la (singleMove (SymPachnerStep.swap lx ly)))
                        (singleMove (SymPachnerStep.assocR ly lx la))))))))
            (seqAppend (MoveSeq.cons (SymPachnerStep.left la (SymPachnerStep.swap ly lx))
                (MoveSeq.cons (SymPachnerStep.assocR lx ly la) (singleMove (SymPachnerStep.right lx (SymPachnerStep.swap ly la)))))
              (seqAppend (mapRightS lx (singleMove (SymPachnerStep.swap la ly)))
                (seqAppend (singleMove (SymPachnerStep.assocL lx ly la))
                  (seqAppend (mapLeftS la (singleMove (SymPachnerStep.swap lx ly)))
                    (singleMove (SymPachnerStep.assocR ly lx la)))))) := by
          have hre : seqAppend (singleMove (SymPachnerStep.assocR ly lx la))
              (seqAppend (singleMove (SymPachnerStep.swap ly (BTree.node lx la)))
                (seqAppend (singleMove (SymPachnerStep.assocR lx la ly))
                  (seqAppend (mapRightS lx (singleMove (SymPachnerStep.swap la ly)))
                    (seqAppend (singleMove (SymPachnerStep.assocL lx ly la))
                      (seqAppend (mapLeftS la (singleMove (SymPachnerStep.swap lx ly)))
                        (singleMove (SymPachnerStep.assocR ly lx la))))))) =
              seqAppend (MoveSeq.cons (SymPachnerStep.assocR ly lx la)
                  (MoveSeq.cons (SymPachnerStep.swap ly (BTree.node lx la)) (singleMove (SymPachnerStep.assocR lx la ly))))
                (seqAppend (mapRightS lx (singleMove (SymPachnerStep.swap la ly)))
                  (seqAppend (singleMove (SymPachnerStep.assocL lx ly la))
                    (seqAppend (mapLeftS la (singleMove (SymPachnerStep.swap lx ly)))
                      (singleMove (SymPachnerStep.assocR ly lx la))))) := rfl
          rw [hre]
          exact .congAppend (.hex rfl ly lx la) (.refl _)
        refine .symm (.trans hstep1 ?_)
        have hc1 : SymEquiv true
            (seqAppend (MoveSeq.cons (SymPachnerStep.left la (SymPachnerStep.swap ly lx))
                (MoveSeq.cons (SymPachnerStep.assocR lx ly la) (singleMove (SymPachnerStep.right lx (SymPachnerStep.swap ly la)))))
              (seqAppend (mapRightS lx (singleMove (SymPachnerStep.swap la ly)))
                (seqAppend (singleMove (SymPachnerStep.assocL lx ly la))
                  (seqAppend (mapLeftS la (singleMove (SymPachnerStep.swap lx ly)))
                    (singleMove (SymPachnerStep.assocR ly lx la))))))
            (seqAppend (singleMove (SymPachnerStep.left la (SymPachnerStep.swap ly lx)))
              (seqAppend (singleMove (SymPachnerStep.assocR lx ly la))
                (seqAppend (singleMove (SymPachnerStep.assocL lx ly la))
                  (seqAppend (mapLeftS la (singleMove (SymPachnerStep.swap lx ly)))
                    (singleMove (SymPachnerStep.assocR ly lx la)))))) := by
          have hre : seqAppend (MoveSeq.cons (SymPachnerStep.left la (SymPachnerStep.swap ly lx))
                (MoveSeq.cons (SymPachnerStep.assocR lx ly la) (singleMove (SymPachnerStep.right lx (SymPachnerStep.swap ly la)))))
              (seqAppend (mapRightS lx (singleMove (SymPachnerStep.swap la ly)))
                (seqAppend (singleMove (SymPachnerStep.assocL lx ly la))
                  (seqAppend (mapLeftS la (singleMove (SymPachnerStep.swap lx ly)))
                    (singleMove (SymPachnerStep.assocR ly lx la))))) =
              seqAppend (singleMove (SymPachnerStep.left la (SymPachnerStep.swap ly lx)))
                (seqAppend (singleMove (SymPachnerStep.assocR lx ly la))
                  (seqAppend (mapRightS lx (seqAppend (singleMove (SymPachnerStep.swap ly la)) (singleMove (SymPachnerStep.swap la ly))))
                    (seqAppend (singleMove (SymPachnerStep.assocL lx ly la))
                      (seqAppend (mapLeftS la (singleMove (SymPachnerStep.swap lx ly)))
                        (singleMove (SymPachnerStep.assocR ly lx la)))))) := rfl
          rw [hre]
          exact .congAppend (.refl _) (.congAppend (.refl _)
            (.congAppend (.congRight lx (.swapInv ly la)) (.refl _)))
        refine .trans hc1 ?_
        have hc2 : SymEquiv true
            (seqAppend (singleMove (SymPachnerStep.left la (SymPachnerStep.swap ly lx)))
              (seqAppend (singleMove (SymPachnerStep.assocR lx ly la))
                (seqAppend (singleMove (SymPachnerStep.assocL lx ly la))
                  (seqAppend (mapLeftS la (singleMove (SymPachnerStep.swap lx ly)))
                    (singleMove (SymPachnerStep.assocR ly lx la))))))
            (seqAppend (singleMove (SymPachnerStep.left la (SymPachnerStep.swap ly lx)))
              (seqAppend (mapLeftS la (singleMove (SymPachnerStep.swap lx ly)))
                (singleMove (SymPachnerStep.assocR ly lx la)))) := by
          have hass : seqAppend (singleMove (SymPachnerStep.assocR lx ly la))
              (seqAppend (singleMove (SymPachnerStep.assocL lx ly la))
                (seqAppend (mapLeftS la (singleMove (SymPachnerStep.swap lx ly)))
                  (singleMove (SymPachnerStep.assocR ly lx la)))) =
              seqAppend (seqAppend (singleMove (SymPachnerStep.assocR lx ly la))
                  (singleMove (SymPachnerStep.assocL lx ly la)))
                (seqAppend (mapLeftS la (singleMove (SymPachnerStep.swap lx ly)))
                  (singleMove (SymPachnerStep.assocR ly lx la))) := (seqAppend_assoc _ _ _).symm
          rw [hass]
          exact .congAppend (.refl _) (.congAppend (.invRL lx ly la) (.refl _))
        refine .trans hc2 ?_
        rw [← seqAppend_assoc]
        exact .congAppend (.congLeft la (.swapInv ly lx)) (.refl _)
      let m_ax := mergeComb' a as y ys
      let m_ya := mergeComb' y ys a as
      let m_yx := mergeComb' y ys x []
      let m_full_1 := mergeComb' x (a :: as) y ys
      let m_full_2 := mergeComb' y ys x (a :: as)
      refine .trans (.congAppend hdualHex (.refl _)) ?_
      have hm1_fact : SymEquiv true (embedSeq m_full_1)
          (seqAppend (singleMove (SymPachnerStep.assocR lx la ly)) (mapRightS lx (embedSeq m_ax))) :=
        sym_planar_unique_s_mr m_full_1 (PachnerStep.assocR lx la ly) m_ax
      have hlist : (ys ++ [x]) ++ a :: as = ys ++ x :: a :: as := by
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hlist_tree : listComb y ((ys ++ [x]) ++ a :: as) = listComb y (ys ++ x :: a :: as) :=
        congrArg (listComb y) hlist
      have hm2_fact : SymEquiv true
          (seqAppend (singleMove (SymPachnerStep.assocR ly lx la)) (embedSeq m_full_2))
          (seqAppend (mapLeftS la (embedSeq m_yx))
            (castEnd hlist_tree (embedSeq (mergeComb' y (ys ++ [x]) a as)))) :=
        sym_planar_unique_s_p_to_ml_cast (PachnerStep.assocR ly lx la) m_full_2
          m_yx (mergeComb' y (ys ++ [x]) a as) hlist_tree
      dsimp only [m_full_1, m_full_2, listComb]
      rw [seqAppend_assoc, seqAppend_assoc, seqAppend_assoc, seqAppend_assoc]
      refine .trans (.congAppend (.refl _) (.congAppend (.refl _) (.congAppend (.refl _)
        (.congAppend (.refl _) hm2_fact)))) ?_
      rw [← seqAppend_assoc (mapLeftS la (singleMove (SymPachnerStep.swap lx ly))), ← mapLeftS_append]
      refine .trans (.congAppend (.refl _) (.congAppend (.refl _) (.congAppend (.refl _)
        (.congAppend (.congLeft la (swap_leaf_comb x y ys)) (.refl _))))) ?_
      have hlt2 : AllLt (y :: ys).length w2 := bubbleRight_allLt ys.length
      have hml := evalWord_mergeLeft (w := w2) (x := x) (xs := y :: ys) hlt2 a as
      have hml' : SymEquiv true
          (seqAppend (mapLeftS la (castEnd (listComb_pair_eq (applyWord_bubbleRight x y ys)) (evalWord w2 (x, y :: ys))))
            (castEnd hlist_tree (embedSeq (mergeComb' y (ys ++ [x]) a as))))
          (seqAppend (embedSeq (mergeComb' x (y :: ys) a as))
            (castEnd (listComb_pair_eq (applyWord_append_right hlt2 (a :: as)) |>.trans
              ((congrArg (fun p : α × List α => listComb p.1 (p.2 ++ a :: as)) (applyWord_bubbleRight x y ys)).trans hlist_tree))
              (evalWord w2 (x, (y :: ys) ++ a :: as)))) := by
        have hgen : ∀ (q : α × List α) (h : applyWord w2 (x, y :: ys) = q)
            (ht : listComb q.1 (q.2 ++ a :: as) = listComb y (ys ++ x :: a :: as)),
            SymEquiv true
              (seqAppend (mapLeftS la (castEnd (listComb_pair_eq h) (evalWord w2 (x, y :: ys))))
                (castEnd ht (embedSeq (mergeComb' q.1 q.2 a as))))
              (seqAppend (embedSeq (mergeComb' x (y :: ys) a as))
                (castEnd ((listComb_pair_eq (applyWord_append_right (x := x) hlt2 (a :: as))).trans
                  ((congrArg (fun z : α × List α => listComb z.1 (z.2 ++ a :: as)) h).trans ht))
                  (evalWord w2 (x, (y :: ys) ++ a :: as)))) := by
          intro q h ht
          cases h
          have h1 := sym_castEnd ht hml
          rw [← seqAppend_castEnd, ← seqAppend_castEnd, castEnd_trans] at h1
          exact h1
        exact hgen (y, ys ++ [x]) (applyWord_bubbleRight x y ys) hlist_tree
      refine .trans (.congAppend (.refl _) (.congAppend (.refl _) (.congAppend (.refl _) hml'))) ?_
      have hmid_planar : SymEquiv true
          (seqAppend (singleMove (SymPachnerStep.assocL lx ly la)) (embedSeq (mergeComb' x (y :: ys) a as)))
          (mapRightS lx (embedSeq m_ya)) :=
        sym_planar_unique_s_p_to_mr (PachnerStep.assocL lx ly la) (mergeComb' x (y :: ys) a as) m_ya
      refine .trans (.congAppend (.refl _) (.congAppend (.refl _) (sym_assoc_l _ _ _))) ?_
      refine .trans (.congAppend (.refl _) (.congAppend (.refl _) (.congAppend hmid_planar (.refl _)))) ?_
      refine .trans (.congAppend (.refl _) (sym_assoc_l _ _ _)) ?_
      refine .trans (.congAppend (.refl _) (.congAppend (sym_mapRightS_append_l _ _ _) (.refl _))) ?_
      refine .trans (.congAppend (.refl _) (.congAppend (.congRight lx heq1) (.refl _))) ?_
      refine .trans (.congAppend (.refl _) (.congAppend (sym_mapRightS_append_r _ _ _) (.refl _))) ?_
      refine .trans (.congAppend (.refl _) (sym_assoc_r _ _ _)) ?_
      refine .trans (sym_assoc_l _ _ _) ?_
      refine .trans (.congAppend (.symm hm1_fact) (.refl _)) ?_
      refine .congAppend (.refl _) ?_
      rw [mapRightS_castEnd]
      have hjoin :
          seqAppend
            (castEnd (congrArg (BTree.node lx) (listComb_pair_eq h1))
              (mapRightS lx (evalWord w1 (a, as ++ y :: ys))))
            (castEnd ((listComb_pair_eq (applyWord_append_right hlt2 (a :: as))).trans
              ((congrArg (fun z : α × List α => listComb z.1 (z.2 ++ a :: as)) (applyWord_bubbleRight x y ys)).trans hlist_tree))
              (evalWord w2 (x, (y :: ys) ++ a :: as))) =
          castEnd (listComb_pair_eq happ)
            (evalWord (w1.map (· + 1) ++ w2) (x, a :: as ++ y :: ys)) := by
        rw [evalWord_append, castEnd_trans]
        have hgen : ∀ (p q : α × List α) (h : p = q)
            (e1 : MoveSeq SymPachnerStep (listComb x (a :: as ++ y :: ys)) (listComb p.1 p.2))
            (hL : listComb (applyWord w2 q).1 (applyWord w2 q).2 = listComb y (ys ++ x :: a :: as))
            (hR : listComb (applyWord w2 p).1 (applyWord w2 p).2 = listComb y (ys ++ x :: a :: as)),
            seqAppend (castEnd (listComb_pair_eq h) e1) (castEnd hL (evalWord w2 q)) =
            castEnd hR (seqAppend e1 (evalWord w2 p)) := by
          intro p q h e1 hL hR
          cases h
          rw [seqAppend_castEnd]
          rfl
        have hsh_eq : applyWord (w1.map (· + 1)) (x, a :: as ++ y :: ys) = (x, y :: (ys ++ a :: as)) := by
          rw [List.cons_append, applyWord_shift, h1]
        have he1 : castEnd (congrArg (BTree.node lx) (listComb_pair_eq h1))
              (mapRightS lx (evalWord w1 (a, as ++ y :: ys))) =
            castEnd (listComb_pair_eq hsh_eq) (evalWord (w1.map (· + 1)) (x, a :: as ++ y :: ys)) := by
          have hsh : evalWord (w1.map (· + 1)) (x, a :: as ++ y :: ys) =
              castEnd (listComb_pair_eq (applyWord_shift w1 x a (as ++ y :: ys)).symm)
                (mapRightS lx (evalWord w1 (a, as ++ y :: ys))) :=
            evalWord_shift w1 x a (as ++ y :: ys)
          exact (castEnd_eq_nested (mapRightS lx (evalWord w1 (a, as ++ y :: ys)))
            (congrArg (BTree.node lx) (listComb_pair_eq h1))
            (listComb_pair_eq (applyWord_shift w1 x a (as ++ y :: ys)).symm)
            (listComb_pair_eq hsh_eq)).trans
            (congrArg (castEnd (listComb_pair_eq hsh_eq)) hsh.symm)
        rw [he1]
        exact hgen (applyWord (w1.map (· + 1)) (x, a :: as ++ y :: ys)) (x, y :: (ys ++ a :: as)) hsh_eq
          (evalWord (w1.map (· + 1)) (x, a :: as ++ y :: ys)) _ _
      exact hjoin ▸ .refl _

/-- Every single `SymPachnerStep` reduces (after normalizing endpoints) to a valid Coxeter word. -/
private theorem step_to_word {α : Type} {t1 t2 : BTree α} (s : SymPachnerStep t1 t2) :
    ∃ w : List Nat, AllLt (leavesNE t1).2.length w ∧
      ∃ h : applyWord w (leavesNE t1) = leavesNE t2,
        SymEquiv true
          (seqAppend (singleMove s) (embedSeq (normToList t2)))
          (seqAppend (embedSeq (normToList t1))
            (castEnd (listComb_pair_eq h) (evalWord w (leavesNE t1)))) := by
  induction s with
  | assocR a b c =>
      have hleaves : leavesNE (BTree.node (BTree.node a b) c) = leavesNE (BTree.node a (BTree.node b c)) := by
        simp only [leavesNE, List.append_assoc, List.cons_append]
      refine ⟨[], trivial, hleaves, ?_⟩
      have hp : SymEquiv true
          (embedSeq (seqAppend (singleMove (PachnerStep.assocR a b c)) (normToList (BTree.node a (BTree.node b c)))))
          (embedSeq (castEnd (listComb_pair_eq hleaves) (normToList (BTree.node (BTree.node a b) c)))) :=
        sym_planar_unique true _ _
      simp only [embedSeq_append, embedSeq_singleMove, embedSeq_castEnd, embedStep] at hp
      exact .trans hp (.symm (sym_seqAppend_castEnd_nil _ _))
  | assocL a b c =>
      have hleaves : leavesNE (BTree.node a (BTree.node b c)) = leavesNE (BTree.node (BTree.node a b) c) := by
        simp only [leavesNE, List.append_assoc, List.cons_append]
      refine ⟨[], trivial, hleaves, ?_⟩
      have hp : SymEquiv true
          (embedSeq (seqAppend (singleMove (PachnerStep.assocL a b c)) (normToList (BTree.node (BTree.node a b) c))))
          (embedSeq (castEnd (listComb_pair_eq hleaves) (normToList (BTree.node a (BTree.node b c))))) :=
        sym_planar_unique true _ _
      simp only [embedSeq_append, embedSeq_singleMove, embedSeq_castEnd, embedStep] at hp
      exact .trans hp (.symm (sym_seqAppend_castEnd_nil _ _))
  | swap a b =>
      let pa := leavesNE a
      let pb := leavesNE b
      obtain ⟨w, hw, happ, heq⟩ := swap_comb_comb pa.1 pa.2 pb.1 pb.2
      have hlen : (pa.2 ++ pb.1 :: pb.2).length = pa.2.length + pb.2.length + 1 := by
        simp only [List.length_append, List.length_cons]; omega
      refine ⟨w, hlen ▸ hw, happ, ?_⟩
      have hn1 : SymEquiv true (embedSeq (normToList (BTree.node a b)))
          (seqAppend (mapLeftS b (embedSeq (normToList a)))
            (seqAppend (mapRightS (listComb pa.1 pa.2) (embedSeq (normToList b)))
              (embedSeq (mergeComb' pa.1 pa.2 pb.1 pb.2)))) := by
        simpa only [embedSeq_mapLeft, embedSeq_mapRight] using
          sym_planar_unique_append3 (normToList (BTree.node a b))
            (mapLeftP b (normToList a)) (mapRightP (listComb pa.1 pa.2) (normToList b))
            (mergeComb' pa.1 pa.2 pb.1 pb.2)
      have hn2 : SymEquiv true (embedSeq (normToList (BTree.node b a)))
          (seqAppend (mapLeftS a (embedSeq (normToList b)))
            (seqAppend (mapRightS (listComb pb.1 pb.2) (embedSeq (normToList a)))
              (embedSeq (mergeComb' pb.1 pb.2 pa.1 pa.2)))) := by
        simpa only [embedSeq_mapLeft, embedSeq_mapRight] using
          sym_planar_unique_append3 (normToList (BTree.node b a))
            (mapLeftP a (normToList b)) (mapRightP (listComb pb.1 pb.2) (normToList a))
            (mergeComb' pb.1 pb.2 pa.1 pa.2)
      refine .trans (.congAppend (.refl _) hn2) ?_
      rw [← seqAppend_assoc]
      refine .trans (.congAppend (.symm (sym_swapNatR_seq true a (embedSeq (normToList b)))) (.refl _)) ?_
      rw [seqAppend_assoc, ← seqAppend_assoc (singleMove (SymPachnerStep.swap a (listComb pb.1 pb.2)))]
      refine .trans (.congAppend (.refl _)
        (.congAppend (.symm (sym_swapNatL_seq true (embedSeq (normToList a)) (listComb pb.1 pb.2))) (.refl _))) ?_
      refine .trans (.congAppend (.refl _) (sym_assoc_r _ _ _)) ?_
      refine .trans (sym_assoc_l _ _ _) ?_
      have hcomm := sym_comm_seq true (embedSeq (normToList a)) (embedSeq (normToList b))
      refine .trans (.congAppend (.symm hcomm) (.refl _)) ?_
      refine .trans (sym_assoc_r _ _ _) ?_
      refine .trans (.congAppend (.refl _) (.congAppend (.refl _) heq)) ?_
      refine .trans (.congAppend (.refl _) (sym_assoc_l _ _ _)) ?_
      refine .trans (sym_assoc_l _ _ _) ?_
      exact .congAppend (.symm hn1) (.refl _)
  | @left a a' b s ih =>
      obtain ⟨w, hw, happ, heq⟩ := ih
      let pa := leavesNE a
      let pa' := leavesNE a'
      let pb := leavesNE b
      have hw' : AllLt (pa.2 ++ pb.1 :: pb.2).length w :=
        allLt_mono (by simp only [pa, pb, List.length_append, List.length_cons]; omega) hw
      have happ' : applyWord w (pa.1, pa.2 ++ pb.1 :: pb.2) =
          (pa'.1, pa'.2 ++ pb.1 :: pb.2) := by
        rw [applyWord_append_right hw (pb.1 :: pb.2), happ]
      refine ⟨w, hw', happ', ?_⟩
      have hn1 : SymEquiv true (embedSeq (normToList (BTree.node a b)))
          (seqAppend (mapRightS a (embedSeq (normToList b)))
            (seqAppend (mapLeftS (listComb pb.1 pb.2) (embedSeq (normToList a)))
              (embedSeq (mergeComb' pa.1 pa.2 pb.1 pb.2)))) := by
        simpa only [embedSeq_mapLeft, embedSeq_mapRight] using
          sym_planar_unique_append3 (normToList (BTree.node a b))
            (mapRightP a (normToList b)) (mapLeftP (listComb pb.1 pb.2) (normToList a))
            (mergeComb' pa.1 pa.2 pb.1 pb.2)
      have hn2 : SymEquiv true (embedSeq (normToList (BTree.node a' b)))
          (seqAppend (mapRightS a' (embedSeq (normToList b)))
            (seqAppend (mapLeftS (listComb pb.1 pb.2) (embedSeq (normToList a')))
              (embedSeq (mergeComb' pa'.1 pa'.2 pb.1 pb.2)))) := by
        simpa only [embedSeq_mapLeft, embedSeq_mapRight] using
          sym_planar_unique_append3 (normToList (BTree.node a' b))
            (mapRightP a' (normToList b)) (mapLeftP (listComb pb.1 pb.2) (normToList a'))
            (mergeComb' pa'.1 pa'.2 pb.1 pb.2)
      refine .trans (.congAppend (.refl _) hn2) ?_
      rw [← seqAppend_assoc]
      have hcomm := sym_comm_step_seq true s (embedSeq (normToList b))
      refine .trans (.congAppend hcomm (.refl _)) ?_
      rw [seqAppend_assoc, ← seqAppend_assoc (singleMove (SymPachnerStep.left (listComb pb.1 pb.2) s))]
      have hlift : seqAppend (singleMove (SymPachnerStep.left (listComb pb.1 pb.2) s))
          (mapLeftS (listComb pb.1 pb.2) (embedSeq (normToList a'))) =
          mapLeftS (listComb pb.1 pb.2) (seqAppend (singleMove s) (embedSeq (normToList a'))) := rfl
      rw [hlift]
      refine .trans (.congAppend (.refl _) (.congAppend (.congLeft (listComb pb.1 pb.2) heq) (.refl _))) ?_
      rw [mapLeftS_append, seqAppend_assoc]
      have hml := evalWord_mergeLeft (x := pa.1) hw pb.1 pb.2
      have hml' : SymEquiv true
          (seqAppend (mapLeftS (listComb pb.1 pb.2) (castEnd (listComb_pair_eq happ) (evalWord w pa)))
            (embedSeq (mergeComb' pa'.1 pa'.2 pb.1 pb.2)))
          (seqAppend (embedSeq (mergeComb' pa.1 pa.2 pb.1 pb.2))
            (castEnd (listComb_pair_eq happ') (evalWord w (pa.1, pa.2 ++ pb.1 :: pb.2)))) := by
        have hgen : ∀ (q : α × List α) (h : applyWord w (pa.1, pa.2) = q)
            (h' : applyWord w (pa.1, pa.2 ++ pb.1 :: pb.2) = (q.1, q.2 ++ pb.1 :: pb.2)),
            SymEquiv true
              (seqAppend (mapLeftS (listComb pb.1 pb.2) (castEnd (listComb_pair_eq h) (evalWord w (pa.1, pa.2))))
                (embedSeq (mergeComb' q.1 q.2 pb.1 pb.2)))
              (seqAppend (embedSeq (mergeComb' pa.1 pa.2 pb.1 pb.2))
                (castEnd (listComb_pair_eq h') (evalWord w (pa.1, pa.2 ++ pb.1 :: pb.2)))) := by
          intro q h h'
          cases h
          exact hml
        exact hgen pa' happ happ'
      refine .trans (.congAppend (.refl _) (.congAppend (.refl _) hml')) ?_
      refine .trans (.congAppend (.refl _) (sym_assoc_l _ _ _)) ?_
      refine .trans (sym_assoc_l _ _ _) ?_
      exact .congAppend (.symm hn1) (.refl _)
  | @right a b b' s ih =>
      obtain ⟨w, hw, happ, heq⟩ := ih
      let pa := leavesNE a
      let pb := leavesNE b
      let pb' := leavesNE b'
      let w' := w.map (· + (pa.2.length + 1))
      have hw' : AllLt (pa.2 ++ pb.1 :: pb.2).length w' := by
        have hlen : (pa.2 ++ pb.1 :: pb.2).length = (pa.2.length + 1) + pb.2.length := by
          simp only [pa, pb, List.length_append, List.length_cons]; omega
        rw [hlen]
        exact allLt_map_add hw
      have happ' : applyWord w' (pa.1, pa.2 ++ pb.1 :: pb.2) =
          (pa.1, pa.2 ++ pb'.1 :: pb'.2) := by
        rw [shift_n_applyWord, happ]
      refine ⟨w', hw', happ', ?_⟩
      have hn1 : SymEquiv true (embedSeq (normToList (BTree.node a b)))
          (seqAppend (mapLeftS b (embedSeq (normToList a)))
            (seqAppend (mapRightS (listComb pa.1 pa.2) (embedSeq (normToList b)))
              (embedSeq (mergeComb' pa.1 pa.2 pb.1 pb.2)))) := by
        simpa only [embedSeq_mapLeft, embedSeq_mapRight] using
          sym_planar_unique_append3 (normToList (BTree.node a b))
            (mapLeftP b (normToList a)) (mapRightP (listComb pa.1 pa.2) (normToList b))
            (mergeComb' pa.1 pa.2 pb.1 pb.2)
      have hn2 : SymEquiv true (embedSeq (normToList (BTree.node a b')))
          (seqAppend (mapLeftS b' (embedSeq (normToList a)))
            (seqAppend (mapRightS (listComb pa.1 pa.2) (embedSeq (normToList b')))
              (embedSeq (mergeComb' pa.1 pa.2 pb'.1 pb'.2)))) := by
        simpa only [embedSeq_mapLeft, embedSeq_mapRight] using
          sym_planar_unique_append3 (normToList (BTree.node a b'))
            (mapLeftP b' (normToList a)) (mapRightP (listComb pa.1 pa.2) (normToList b'))
            (mergeComb' pa.1 pa.2 pb'.1 pb'.2)
      refine .trans (.congAppend (.refl _) hn2) ?_
      rw [← seqAppend_assoc]
      have hcomm := sym_comm_seq true (embedSeq (normToList a)) (singleMove s)
      have hcomm' : SymEquiv true
          (seqAppend (singleMove (SymPachnerStep.right a s)) (mapLeftS b' (embedSeq (normToList a))))
          (seqAppend (mapLeftS b (embedSeq (normToList a))) (singleMove (SymPachnerStep.right (listComb pa.1 pa.2) s))) :=
        .symm hcomm
      refine .trans (.congAppend hcomm' (.refl _)) ?_
      rw [seqAppend_assoc, ← seqAppend_assoc (singleMove (SymPachnerStep.right (listComb pa.1 pa.2) s))]
      have hlift : seqAppend (singleMove (SymPachnerStep.right (listComb pa.1 pa.2) s))
          (mapRightS (listComb pa.1 pa.2) (embedSeq (normToList b'))) =
          mapRightS (listComb pa.1 pa.2) (seqAppend (singleMove s) (embedSeq (normToList b'))) := rfl
      rw [hlift]
      refine .trans (.congAppend (.refl _) (.congAppend (.congRight (listComb pa.1 pa.2) heq) (.refl _))) ?_
      rw [mapRightS_append, seqAppend_assoc]
      have hmr := evalWord_mergeRight w pa.1 pa.2 pb.1 pb.2
      have hmr' : SymEquiv true
          (seqAppend (mapRightS (listComb pa.1 pa.2) (castEnd (listComb_pair_eq happ) (evalWord w pb)))
            (embedSeq (mergeComb' pa.1 pa.2 pb'.1 pb'.2)))
          (seqAppend (embedSeq (mergeComb' pa.1 pa.2 pb.1 pb.2))
            (castEnd (listComb_pair_eq happ') (evalWord w' (pa.1, pa.2 ++ pb.1 :: pb.2)))) := by
        have hgen : ∀ (q : α × List α) (h : applyWord w (pb.1, pb.2) = q)
            (h' : applyWord w' (pa.1, pa.2 ++ pb.1 :: pb.2) = (pa.1, pa.2 ++ q.1 :: q.2)),
            SymEquiv true
              (seqAppend (mapRightS (listComb pa.1 pa.2) (castEnd (listComb_pair_eq h) (evalWord w (pb.1, pb.2))))
                (embedSeq (mergeComb' pa.1 pa.2 q.1 q.2)))
              (seqAppend (embedSeq (mergeComb' pa.1 pa.2 pb.1 pb.2))
                (castEnd (listComb_pair_eq h') (evalWord w' (pa.1, pa.2 ++ pb.1 :: pb.2)))) := by
          intro q h h'
          cases h
          exact hmr
        exact hgen pb' happ happ'
      refine .trans (.congAppend (.refl _) (.congAppend (.refl _) hmr')) ?_
      refine .trans (.congAppend (.refl _) (sym_assoc_l _ _ _)) ?_
      refine .trans (sym_assoc_l _ _ _) ?_
      exact .congAppend (.symm hn1) (.refl _)

private theorem seq_to_word {α : Type} {t1 t2 : BTree α} (p : MoveSeq SymPachnerStep t1 t2) :
    ∃ w : List Nat, AllLt (leavesNE t1).2.length w ∧
      ∃ h : applyWord w (leavesNE t1) = leavesNE t2,
        SymEquiv true
          (seqAppend p (embedSeq (normToList t2)))
          (seqAppend (embedSeq (normToList t1))
            (castEnd (listComb_pair_eq h) (evalWord w (leavesNE t1)))) := by
  induction p with
  | nil t =>
      refine ⟨[], trivial, rfl, ?_⟩
      simp only [seqAppend, evalWord, castEnd]
      rw [seqAppend_nil]
      exact .refl _
  | @cons t1 t2 t3 s p ih =>
      obtain ⟨w2, hw2, h2, heq2⟩ := ih
      obtain ⟨w1, hw1, h1, heq1⟩ := step_to_word s
      have hlen : (leavesNE t2).2.length = (leavesNE t1).2.length := by
        rw [← h1, applyWord_length]
      have hw : AllLt (leavesNE t1).2.length (w1 ++ w2) :=
        allLt_append hw1 (hlen ▸ hw2)
      have happ : applyWord (w1 ++ w2) (leavesNE t1) = leavesNE t3 := by
        rw [applyWord_append, h1, h2]
      refine ⟨w1 ++ w2, hw, happ, ?_⟩
      have hstep : seqAppend (.cons s p) (embedSeq (normToList t3)) =
          seqAppend (singleMove s) (seqAppend p (embedSeq (normToList t3))) := rfl
      rw [hstep]
      refine .trans (.congAppend (.refl _) heq2) ?_
      rw [← seqAppend_assoc]
      refine .trans (.congAppend heq1 (.refl _)) ?_
      rw [seqAppend_assoc]
      refine .congAppend (.refl _) ?_
      have hjoin :
          seqAppend (castEnd (listComb_pair_eq h1) (evalWord w1 (leavesNE t1)))
            (castEnd (listComb_pair_eq h2) (evalWord w2 (leavesNE t2))) =
          castEnd (listComb_pair_eq happ) (evalWord (w1 ++ w2) (leavesNE t1)) := by
        rw [evalWord_append, castEnd_trans]
        have hgen : ∀ (p q : α × List α) (h : p = q)
            (e1 : MoveSeq SymPachnerStep (listComb (leavesNE t1).1 (leavesNE t1).2) (listComb p.1 p.2))
            (hL : listComb (applyWord w2 q).1 (applyWord w2 q).2 = listComb (leavesNE t3).1 (leavesNE t3).2)
            (hR : listComb (applyWord w2 p).1 (applyWord w2 p).2 = listComb (leavesNE t3).1 (leavesNE t3).2),
            seqAppend (castEnd (listComb_pair_eq h) e1) (castEnd hL (evalWord w2 q)) =
            castEnd hR (seqAppend e1 (evalWord w2 p)) := by
          intro p q h e1 hL hR
          cases h
          rw [seqAppend_castEnd]
          rfl
        exact hgen (applyWord w1 (leavesNE t1)) (leavesNE t2) h1 (evalWord w1 (leavesNE t1)) _ _
      rw [hjoin]
      exact .refl _

/-! ### Stage 4B: Verification of the Three Coxeter Relations for `adjSwap` -/

private theorem swapAt_invol {α : Type} (k : Nat) (x : α) (xs : List α) :
    swapAt k (swapAt k x xs).1 (swapAt k x xs).2 = (x, xs) := by
  induction k generalizing x xs with
  | zero =>
      cases xs with
      | nil => rfl
      | cons _ _ => rfl
  | succ k ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
          simp only [swapAt, ih]

private theorem adjSwap_invol {α : Type} (k : Nat) (x : α) (xs : List α) :
    SymEquiv true
      (seqAppend (adjSwap k x xs) (adjSwap k (swapAt k x xs).1 (swapAt k x xs).2))
      (castEnd (listComb_pair_eq (swapAt_invol k x xs).symm) (MoveSeq.nil (listComb x xs))) := by
  induction k generalizing x xs with
  | zero =>
      cases xs with
      | nil => exact .refl _
      | cons y ys =>
          cases ys with
          | nil => exact .swapInv (BTree.leaf x) (BTree.leaf y)
          | cons z zs =>
              simp only [swapAt, adjSwap, listComb]
              let lx := BTree.leaf x
              let ly := BTree.leaf y
              let r := listComb z zs
              have h1 : seqAppend
                  (MoveSeq.cons (SymPachnerStep.assocL lx ly r)
                    (MoveSeq.cons (SymPachnerStep.left r (SymPachnerStep.swap lx ly)) (singleMove (SymPachnerStep.assocR ly lx r))))
                  (MoveSeq.cons (SymPachnerStep.assocL ly lx r)
                    (MoveSeq.cons (SymPachnerStep.left r (SymPachnerStep.swap ly lx)) (singleMove (SymPachnerStep.assocR lx ly r)))) =
                  seqAppend (singleMove (SymPachnerStep.assocL lx ly r))
                    (seqAppend (singleMove (SymPachnerStep.left r (SymPachnerStep.swap lx ly)))
                      (seqAppend (seqAppend (singleMove (SymPachnerStep.assocR ly lx r)) (singleMove (SymPachnerStep.assocL ly lx r)))
                        (seqAppend (singleMove (SymPachnerStep.left r (SymPachnerStep.swap ly lx))) (singleMove (SymPachnerStep.assocR lx ly r))))) := rfl
              rw [h1]
              refine .trans (.congAppend (.refl _) (.congAppend (.refl _) (.congAppend (.invRL ly lx r) (.refl _)))) ?_
              simp only [seqAppend]
              have h2 : seqAppend (singleMove (SymPachnerStep.assocL lx ly r))
                  (seqAppend (singleMove (SymPachnerStep.left r (SymPachnerStep.swap lx ly)))
                    (seqAppend (singleMove (SymPachnerStep.left r (SymPachnerStep.swap ly lx))) (singleMove (SymPachnerStep.assocR lx ly r)))) =
                  seqAppend (singleMove (SymPachnerStep.assocL lx ly r))
                    (seqAppend (mapLeftS r (seqAppend (singleMove (SymPachnerStep.swap lx ly)) (singleMove (SymPachnerStep.swap ly lx))))
                      (singleMove (SymPachnerStep.assocR lx ly r))) := rfl
              rw [h2]
              refine .trans (.congAppend (.refl _) (.congAppend (.congLeft r (.swapInv lx ly)) (.refl _))) ?_
              exact .invLR lx ly r
  | succ k ih =>
      cases xs with
      | nil => exact .refl _
      | cons y ys =>
          simp only [swapAt, adjSwap, listComb]
          rw [← mapRightS_append]
          have h := SymEquiv.congRight (BTree.leaf x) (ih y ys)
          rw [mapRightS_castEnd] at h
          exact h

private theorem swapAt_comm {α : Type} {i j : Nat} (hij : i + 2 ≤ j) (x : α) (xs : List α) :
    swapAt j (swapAt i x xs).1 (swapAt i x xs).2 =
      swapAt i (swapAt j x xs).1 (swapAt j x xs).2 := by
  induction i generalizing j x xs with
  | zero =>
      cases j with
      | zero => omega
      | succ j' =>
          cases j' with
          | zero => omega
          | succ m =>
              cases xs with
              | nil => rfl
              | cons y ys =>
                  cases ys with
                  | nil => rfl
                  | cons z zs => rfl
  | succ i ih =>
      cases j with
      | zero => omega
      | succ j' =>
          cases xs with
          | nil => rfl
          | cons y ys =>
              simp only [swapAt]
              have hij' : i + 2 ≤ j' := by omega
              rw [ih hij' y ys]

private theorem adjSwap_comm {α : Type} {i j : Nat} (hij : i + 2 ≤ j) (x : α) (xs : List α) :
    SymEquiv true
      (seqAppend (adjSwap i x xs) (adjSwap j (swapAt i x xs).1 (swapAt i x xs).2))
      (castEnd (listComb_pair_eq (swapAt_comm hij x xs).symm)
        (seqAppend (adjSwap j x xs) (adjSwap i (swapAt j x xs).1 (swapAt j x xs).2))) := by
  induction i generalizing j x xs with
  | zero =>
      cases j with
      | zero => omega
      | succ j' =>
          cases j' with
          | zero => omega
          | succ m =>
              cases xs with
              | nil => exact .refl _
              | cons y ys =>
                  cases ys with
                  | nil => exact .refl _
                  | cons z zs =>
                      simp only [swapAt, adjSwap]
                      let lx := BTree.leaf x
                      let ly := BTree.leaf y
                      let r1 := listComb z zs
                      let p := adjSwap m z zs
                      have hl : seqAppend
                          (MoveSeq.cons (SymPachnerStep.assocL lx ly r1)
                            (MoveSeq.cons (SymPachnerStep.left r1 (SymPachnerStep.swap lx ly)) (singleMove (SymPachnerStep.assocR ly lx r1))))
                          (mapRightS ly (mapRightS lx p)) =
                          seqAppend (singleMove (SymPachnerStep.assocL lx ly r1))
                            (seqAppend (singleMove (SymPachnerStep.left r1 (SymPachnerStep.swap lx ly)))
                              (seqAppend (singleMove (SymPachnerStep.assocR ly lx r1)) (mapRightS ly (mapRightS lx p)))) := rfl
                      change SymEquiv true
                        (seqAppend
                          (MoveSeq.cons (SymPachnerStep.assocL lx ly r1)
                            (MoveSeq.cons (SymPachnerStep.left r1 (SymPachnerStep.swap lx ly)) (singleMove (SymPachnerStep.assocR ly lx r1))))
                          (mapRightS ly (mapRightS lx p))) _
                      rw [hl]
                      refine .trans (.congAppend (.refl _) (.congAppend (.refl _) (.symm (sym_nat3_seq true ly lx p)))) ?_
                      rw [← seqAppend_assoc (singleMove (SymPachnerStep.left r1 (SymPachnerStep.swap lx ly)))]
                      have hcomm := sym_comm_step_seq true (SymPachnerStep.swap lx ly) p
                      refine .trans (.congAppend (.refl _) (.congAppend hcomm (.refl _))) ?_
                      rw [seqAppend_assoc, ← seqAppend_assoc (singleMove (SymPachnerStep.assocL lx ly r1))]
                      refine .trans (.congAppend (.symm (sym_nat3L_seq true lx ly p)) (.refl _)) ?_
                      simp only [singleMove, seqAppend, seqAppend_assoc]
                      exact .refl _
  | succ i ih =>
      cases j with
      | zero => omega
      | succ j' =>
          cases xs with
          | nil => exact .refl _
          | cons y ys =>
              simp only [swapAt, adjSwap, listComb]
              rw [← mapRightS_append, ← mapRightS_append]
              have hij' : i + 2 ≤ j' := by omega
              have h := SymEquiv.congRight (BTree.leaf x) (ih hij' y ys)
              rw [mapRightS_castEnd] at h
              exact h

private theorem swapAt_braid {α : Type} {k : Nat} {x : α} {xs : List α} (hk : k + 2 ≤ xs.length) :
    applyWord [k, k + 1, k] (x, xs) = applyWord [k + 1, k, k + 1] (x, xs) := by
  induction k generalizing x xs with
  | zero =>
      cases xs with
      | nil => simp at hk
      | cons y ys =>
          cases ys with
          | nil => simp at hk
          | cons z zs => rfl
  | succ k ih =>
      cases xs with
      | nil => simp at hk
      | cons y ys =>
          have hk' : k + 2 ≤ ys.length := by simp at hk; omega
          have h := ih hk' (x := y) (xs := ys)
          simp only [applyWord, swapAt] at h ⊢
          rw [h]

/-- 3-leaf Yang–Baxter / braid identity: `evalWord [0, 1, 0] (a, [b, c]) ~ evalWord [1, 0, 1] (a, [b, c])`. -/
private theorem braid_3leaf {α : Type} (a b c : α) :
    SymEquiv true
      (evalWord [0, 1, 0] (a, [b, c]))
      (evalWord [1, 0, 1] (a, [b, c])) := by
  let la := BTree.leaf a
  let lb := BTree.leaf b
  let lc := BTree.leaf c
  let M : MoveSeq SymPachnerStep (BTree.node la (BTree.node lb lc)) (BTree.node lc (BTree.node lb la)) :=
    MoveSeq.cons (SymPachnerStep.swap la (BTree.node lb lc))
      (MoveSeq.cons (SymPachnerStep.left la (SymPachnerStep.swap lb lc)) (singleMove (SymPachnerStep.assocR lc lb la)))
  have hlhs : SymEquiv true
      (seqAppend (singleMove (SymPachnerStep.assocL la lb lc))
        (seqAppend
          (MoveSeq.cons (SymPachnerStep.left lc (SymPachnerStep.swap la lb))
            (MoveSeq.cons (SymPachnerStep.assocR lb la lc) (singleMove (SymPachnerStep.right lb (SymPachnerStep.swap la lc)))))
          (MoveSeq.cons (SymPachnerStep.assocL lb lc la)
            (MoveSeq.cons (SymPachnerStep.left la (SymPachnerStep.swap lb lc)) (singleMove (SymPachnerStep.assocR lc lb la)))))) M := by
    refine .trans (.congAppend (.refl _) (.congAppend (.symm (.hex rfl la lb lc)) (.refl _))) ?_
    have hre2 : seqAppend (singleMove (SymPachnerStep.assocL la lb lc))
        (seqAppend (MoveSeq.cons (SymPachnerStep.assocR la lb lc)
            (MoveSeq.cons (SymPachnerStep.swap la (BTree.node lb lc)) (singleMove (SymPachnerStep.assocR lb lc la))))
          (MoveSeq.cons (SymPachnerStep.assocL lb lc la)
            (MoveSeq.cons (SymPachnerStep.left la (SymPachnerStep.swap lb lc)) (singleMove (SymPachnerStep.assocR lc lb la))))) =
        seqAppend (seqAppend (singleMove (SymPachnerStep.assocL la lb lc)) (singleMove (SymPachnerStep.assocR la lb lc)))
          (seqAppend (singleMove (SymPachnerStep.swap la (BTree.node lb lc)))
            (seqAppend (seqAppend (singleMove (SymPachnerStep.assocR lb lc la)) (singleMove (SymPachnerStep.assocL lb lc la)))
              (MoveSeq.cons (SymPachnerStep.left la (SymPachnerStep.swap lb lc)) (singleMove (SymPachnerStep.assocR lc lb la))))) := rfl
    rw [hre2]
    exact .trans (.congAppend (.invLR la lb lc) (.congAppend (.refl _) (.congAppend (.invRL lb lc la) (.refl _))))
      (.refl M)
  have hrhs : SymEquiv true
      (seqAppend (singleMove (SymPachnerStep.right la (SymPachnerStep.swap lb lc)))
        (seqAppend (singleMove (SymPachnerStep.assocL la lc lb))
          (MoveSeq.cons (SymPachnerStep.left lb (SymPachnerStep.swap la lc))
            (MoveSeq.cons (SymPachnerStep.assocR lc la lb) (singleMove (SymPachnerStep.right lc (SymPachnerStep.swap la lb))))))) M := by
    refine .trans (.congAppend (.refl _) (.congAppend (.refl _) (.symm (.hex rfl la lc lb)))) ?_
    have hre2 : seqAppend (singleMove (SymPachnerStep.right la (SymPachnerStep.swap lb lc)))
        (seqAppend (singleMove (SymPachnerStep.assocL la lc lb))
          (MoveSeq.cons (SymPachnerStep.assocR la lc lb)
            (MoveSeq.cons (SymPachnerStep.swap la (BTree.node lc lb)) (singleMove (SymPachnerStep.assocR lc lb la))))) =
        seqAppend (singleMove (SymPachnerStep.right la (SymPachnerStep.swap lb lc)))
          (seqAppend (seqAppend (singleMove (SymPachnerStep.assocL la lc lb)) (singleMove (SymPachnerStep.assocR la lc lb)))
            (MoveSeq.cons (SymPachnerStep.swap la (BTree.node lc lb)) (singleMove (SymPachnerStep.assocR lc lb la)))) := rfl
    rw [hre2]
    refine .trans (.congAppend (.refl _) (.congAppend (.invLR la lc lb) (.refl _))) ?_
    simp only [seqAppend]
    have hre3 : seqAppend (singleMove (SymPachnerStep.right la (SymPachnerStep.swap lb lc)))
        (MoveSeq.cons (SymPachnerStep.swap la (BTree.node lc lb)) (singleMove (SymPachnerStep.assocR lc lb la))) =
        seqAppend (seqAppend (singleMove (SymPachnerStep.right la (SymPachnerStep.swap lb lc)))
            (singleMove (SymPachnerStep.swap la (BTree.node lc lb))))
          (singleMove (SymPachnerStep.assocR lc lb la)) := rfl
    rw [hre3]
    exact .congAppend (.swapNatR la (SymPachnerStep.swap lb lc)) (.refl _)
  exact .trans hlhs (.symm hrhs)

/-- General braid relation `evalWord [k, k+1, k] ~ evalWord [k+1, k, k+1]` for `k + 2 ≤ xs.length`. -/
private theorem evalWord_braid {α : Type} {k : Nat} {x : α} {xs : List α} (hk : k + 2 ≤ xs.length) :
    SymEquiv true
      (evalWord [k, k + 1, k] (x, xs))
      (castEnd (listComb_pair_eq (swapAt_braid hk).symm) (evalWord [k + 1, k, k + 1] (x, xs))) := by
  induction k generalizing x xs with
  | zero =>
      cases xs with
      | nil => simp at hk
      | cons y ys =>
          cases ys with
          | nil => simp at hk
          | cons z zs =>
              cases zs with
              | nil => exact braid_3leaf x y z
              | cons u us =>
                  have hlt1 : AllLt ([y, z] : List α).length [0, 1, 0] :=
                    ⟨Nat.zero_lt_succ _, Nat.succ_lt_succ (Nat.zero_lt_succ _), Nat.zero_lt_succ _, trivial⟩
                  have hlt2 : AllLt ([y, z] : List α).length [1, 0, 1] :=
                    ⟨Nat.succ_lt_succ (Nat.zero_lt_succ _), Nat.zero_lt_succ _, Nat.succ_lt_succ (Nat.zero_lt_succ _), trivial⟩
                  have h1 := evalWord_mergeLeft (w := [0, 1, 0]) (x := x) (xs := [y, z]) hlt1 u us
                  have h2 := evalWord_mergeLeft (w := [1, 0, 1]) (x := x) (xs := [y, z]) hlt2 u us
                  have h3 := SymEquiv.congAppend (.congLeft (listComb u us) (braid_3leaf x y z))
                    (.refl (embedSeq (mergeComb' z [y, x] u us)))
                  have hcomb : SymEquiv true
                      (seqAppend (embedSeq (mergeComb' x [y, z] u us)) (evalWord [0, 1, 0] (x, y :: z :: u :: us)))
                      (seqAppend (embedSeq (mergeComb' x [y, z] u us)) (evalWord [1, 0, 1] (x, y :: z :: u :: us))) :=
                    .trans (.symm h1) (.trans h3 h2)
                  exact sym_cancel_l_of_eq true (embedSeq (mergeComb' x [y, z] u us)) hcomb
  | succ k ih =>
      cases xs with
      | nil => simp at hk
      | cons y ys =>
          have hk' : k + 2 ≤ ys.length := by simp at hk; omega
          have h := SymEquiv.congRight (BTree.leaf x) (ih hk' (x := y) (xs := ys))
          rw [mapRightS_castEnd] at h
          have hsh1 : evalWord [k + 1, k + 2, k + 1] (x, y :: ys) =
              castEnd (listComb_pair_eq (applyWord_shift [k, k + 1, k] x y ys).symm)
                (mapRightS (BTree.leaf x) (evalWord [k, k + 1, k] (y, ys))) :=
            evalWord_shift [k, k + 1, k] x y ys
          have hsh2 : evalWord [k + 2, k + 1, k + 2] (x, y :: ys) =
              castEnd (listComb_pair_eq (applyWord_shift [k + 1, k, k + 1] x y ys).symm)
                (mapRightS (BTree.leaf x) (evalWord [k + 1, k, k + 1] (y, ys))) :=
            evalWord_shift [k + 1, k, k + 1] x y ys
          rw [hsh1, hsh2]
          exact sym_castEnd_nested _ _ _ _ h

/-! ### Stage 4C: Coxeter Completeness of the Symmetric Group $S_n$ -/

private inductive CoxEquiv (n : Nat) : List Nat → List Nat → Prop where
  | refl (w : List Nat) : CoxEquiv n w w
  | symm {w1 w2 : List Nat} : CoxEquiv n w1 w2 → CoxEquiv n w2 w1
  | trans {w1 w2 w3 : List Nat} : CoxEquiv n w1 w2 → CoxEquiv n w2 w3 → CoxEquiv n w1 w3
  | congAppend {u1 u2 v1 v2 : List Nat} :
      CoxEquiv n u1 u2 → CoxEquiv n v1 v2 → CoxEquiv n (u1 ++ v1) (u2 ++ v2)
  | inv (k : Nat) (hk : k < n) : CoxEquiv n [k, k] []
  | comm (i j : Nat) (hi : i < n) (hj : j < n) (hij : i + 2 ≤ j) :
      CoxEquiv n [i, j] [j, i]
  | braid (k : Nat) (hk : k + 1 < n) :
      CoxEquiv n [k, k + 1, k] [k + 1, k, k + 1]

private theorem cox_applyWord_eq {α : Type} {n : Nat} {w1 w2 : List Nat}
    (h : CoxEquiv n w1 w2) {x : α} {xs : List α} (hlen : xs.length = n) :
    applyWord w1 (x, xs) = applyWord w2 (x, xs) := by
  induction h generalizing x xs with
  | refl _ => rfl
  | symm _ ih => exact (ih hlen).symm
  | trans _ _ ih1 ih2 => exact (ih1 hlen).trans (ih2 hlen)
  | @congAppend u1 u2 v1 v2 _ _ ih1 ih2 =>
      rw [applyWord_append, applyWord_append, ih1 hlen]
      have hlen' : (applyWord u2 (x, xs)).2.length = n := by rw [applyWord_length, hlen]
      exact ih2 hlen'
  | inv k _ =>
      simp only [applyWord, swapAt_invol]
  | comm i j _ _ hij =>
      simp only [applyWord]
      exact swapAt_comm hij x xs
  | braid k hk =>
      exact swapAt_braid (by omega)

private theorem cox_to_symEquiv {α : Type} {n : Nat} {w1 w2 : List Nat}
    (h : CoxEquiv n w1 w2) {x : α} {xs : List α} (hlen : xs.length = n) :
    SymEquiv true (evalWord w1 (x, xs))
      (castEnd (listComb_pair_eq (cox_applyWord_eq h hlen).symm) (evalWord w2 (x, xs))) := by
  induction h generalizing x xs with
  | refl _ => exact .refl _
  | @symm w1 w2 h ih =>
      have hs := SymEquiv.symm (ih (x := x) (xs := xs) hlen)
      have hc := sym_castEnd (listComb_pair_eq (cox_applyWord_eq h hlen)) hs
      rw [castEnd_trans] at hc
      exact hc
  | @trans w1 w2 w3 h1 h2 ih1 ih2 =>
      have e1 := ih1 (x := x) (xs := xs) hlen
      have e2 := sym_castEnd (listComb_pair_eq (cox_applyWord_eq h1 (x := x) hlen).symm) (ih2 (x := x) (xs := xs) hlen)
      rw [castEnd_trans] at e2
      exact .trans e1 e2
  | @congAppend u1 u2 v1 v2 h1 h2 ih1 ih2 =>
      have e1 := ih1 (x := x) (xs := xs) hlen
      have hlen2 : (applyWord u2 (x, xs)).2.length = n := by rw [applyWord_length, hlen]
      have e2 := ih2 (x := (applyWord u2 (x, xs)).1) (xs := (applyWord u2 (x, xs)).2) hlen2
      rw [evalWord_append, evalWord_append, castEnd_trans]
      have hjoin : SymEquiv true
          (seqAppend (evalWord u1 (x, xs)) (evalWord v1 (applyWord u1 (x, xs))))
          (castEnd (listComb_pair_eq
              ((congrArg (applyWord v1) (cox_applyWord_eq h1 (x := x) hlen)).trans
                (cox_applyWord_eq h2 (x := (applyWord u2 (x, xs)).1) hlen2)).symm)
            (seqAppend (evalWord u2 (x, xs)) (evalWord v2 (applyWord u2 (x, xs))))) := by
        have hgen : ∀ (p : α × List α) (hpq : p = applyWord u2 (x, xs))
            (s1 : MoveSeq SymPachnerStep (listComb x xs) (listComb p.1 p.2)),
            SymEquiv true s1 (castEnd (listComb_pair_eq hpq.symm) (evalWord u2 (x, xs))) →
            SymEquiv true
              (seqAppend s1 (evalWord v1 p))
              (castEnd (listComb_pair_eq
                  ((congrArg (applyWord v1) hpq).trans
                    (cox_applyWord_eq h2 (x := (applyWord u2 (x, xs)).1) hlen2)).symm)
                (seqAppend (evalWord u2 (x, xs)) (evalWord v2 (applyWord u2 (x, xs))))) := by
          intro p hpq s1 hs1
          cases hpq
          rw [← seqAppend_castEnd]
          exact .congAppend hs1 e2
        exact hgen (applyWord u1 (x, xs)) (cox_applyWord_eq h1 (x := x) hlen) (evalWord u1 (x, xs)) e1
      have hfin := sym_castEnd (listComb_pair_eq (applyWord_append u1 v1 (x, xs)).symm) hjoin
      rw [castEnd_trans] at hfin
      exact hfin
  | inv k _ =>
      have hev : evalWord [k, k] (x, xs) =
          seqAppend (adjSwap k x xs) (adjSwap k (swapAt k x xs).1 (swapAt k x xs).2) := by
        simp only [evalWord, applyWord, seqAppend_nil]
      rw [hev]
      exact adjSwap_invol k x xs
  | comm i j _ _ hij =>
      have hev1 : evalWord [i, j] (x, xs) =
          seqAppend (adjSwap i x xs) (adjSwap j (swapAt i x xs).1 (swapAt i x xs).2) := by
        simp only [evalWord, applyWord, seqAppend_nil]
      have hev2 : evalWord [j, i] (x, xs) =
          seqAppend (adjSwap j x xs) (adjSwap i (swapAt j x xs).1 (swapAt j x xs).2) := by
        simp only [evalWord, applyWord, seqAppend_nil]
      rw [hev1, hev2]
      exact adjSwap_comm hij x xs
  | braid k hk =>
      exact evalWord_braid (by omega)

/-- `pullRight k = [0, 1, ..., k - 1]` moves the element at position `0` to position `k`. -/
private def pullRight : Nat → List Nat
  | 0 => []
  | k + 1 => pullRight k ++ [k]

private theorem cox_shift {n : Nat} {w1 w2 : List Nat} (h : CoxEquiv n w1 w2) :
    CoxEquiv (n + 1) (w1.map (· + 1)) (w2.map (· + 1)) := by
  induction h with
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | congAppend _ _ ih1 ih2 =>
      rw [List.map_append, List.map_append]
      exact .congAppend ih1 ih2
  | inv k hk => exact .inv (k + 1) (Nat.succ_lt_succ hk)
  | comm i j hi hj hij =>
      exact .comm (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (by omega)
  | braid k hk =>
      exact .braid (k + 1) (by omega)

private theorem cox_comm_pullRight_gt {n k j : Nat} (hj : j < n) (hjk : k < j) :
    CoxEquiv n (pullRight k ++ [j]) ([j] ++ pullRight k) := by
  induction k with
  | zero => exact .refl [j]
  | succ m ih =>
      simp only [pullRight, List.append_assoc]
      have hcomm : CoxEquiv n [m, j] [j, m] := .comm m j (by omega) hj (by omega)
      refine .trans (.congAppend (.refl (pullRight m)) hcomm) ?_
      have hre : pullRight m ++ [j, m] = (pullRight m ++ [j]) ++ [m] := by
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [hre]
      refine .trans (.congAppend (ih (by omega)) (.refl [m])) ?_
      simp only [List.append_assoc]
      exact .refl _

private theorem cox_pullRight_step {n k j : Nat} (hk : k ≤ n) (hj : j < n) :
    ∃ (u : List Nat) (k' : Nat), k' ≤ n ∧ AllLt (n - 1) u ∧
      CoxEquiv n (pullRight k ++ [j]) (u.map (· + 1) ++ pullRight k') := by
  by_cases hjk : j = k
  · subst hjk
    exact ⟨[], j + 1, by omega, trivial, .refl (pullRight (j + 1))⟩
  · by_cases hgt : k < j
    · refine ⟨[j - 1], k, hk, ⟨by omega, trivial⟩, ?_⟩
      have hj1 : [j - 1].map (· + 1) = [j] := by
        simp only [List.map_cons, List.map_nil]
        congr 1; omega
      rw [hj1]
      exact cox_comm_pullRight_gt hj hgt
    · cases k with
      | zero => omega
      | succ m =>
          by_cases hjm : j = m
          · subst hjm
            refine ⟨[], j, by omega, trivial, ?_⟩
            simp only [List.map_nil, List.nil_append, pullRight, List.append_assoc]
            have h := CoxEquiv.congAppend (.refl (pullRight j)) (.inv j hj)
            simpa only [List.append_nil, List.cons_append, List.nil_append] using h
          · refine ⟨[j], m + 1, hk, ⟨by omega, trivial⟩, ?_⟩
            have hmain : ∀ t : Nat, j + 1 ≤ t → t < n →
                CoxEquiv n (pullRight (t + 1) ++ [j]) ([j + 1] ++ pullRight (t + 1)) := by
              intro t ht htn
              induction t with
              | zero => omega
              | succ r ihr =>
                  by_cases hjr : j + 1 = r + 1
                  · have hr : r = j := by omega
                    subst r
                    simp only [pullRight, List.append_assoc]
                    have hbr : CoxEquiv n [j, j + 1, j] [j + 1, j, j + 1] :=
                      .braid j (by omega)
                    refine .trans (.congAppend (.refl (pullRight j)) hbr) ?_
                    have hre : pullRight j ++ [j + 1, j, j + 1] =
                        (pullRight j ++ [j + 1]) ++ [j, j + 1] := by
                      simp only [List.append_assoc, List.cons_append, List.nil_append]
                    rw [hre]
                    have hcm := cox_comm_pullRight_gt (n := n) (k := j) (j := j + 1) (by omega) (by omega)
                    refine .trans (.congAppend hcm (.refl [j, j + 1])) ?_
                    simp only [List.cons_append, List.nil_append]
                    exact .refl _
                  · have hsplit : pullRight (r + 1 + 1) ++ [j] = pullRight (r + 1) ++ [r + 1, j] := by
                      rw [pullRight, List.append_assoc]; rfl
                    rw [hsplit]
                    have hcm : CoxEquiv n [r + 1, j] [j, r + 1] :=
                      .symm (.comm j (r + 1) hj (by omega) (by omega))
                    refine .trans (.congAppend (.refl (pullRight (r + 1))) hcm) ?_
                    have hre : pullRight (r + 1) ++ [j, r + 1] =
                        (pullRight (r + 1) ++ [j]) ++ [r + 1] := by
                      simp only [List.append_assoc, List.cons_append, List.nil_append]
                    rw [hre]
                    refine .trans (.congAppend (ihr (by omega) (by omega)) (.refl [r + 1])) ?_
                    rw [List.append_assoc]
                    exact .refl _
            simpa only [List.map_cons, List.map_nil] using hmain m (by omega) (by omega)

private theorem cox_normal_form {n : Nat} (w : List Nat) (hw : AllLt n w) :
    ∃ (u : List Nat) (k : Nat), k ≤ n ∧ AllLt (n - 1) u ∧
      CoxEquiv n w (u.map (· + 1) ++ pullRight k) := by
  suffices ∀ (acc w' : List Nat), AllLt n w' →
      (∃ (u : List Nat) (k : Nat), k ≤ n ∧ AllLt (n - 1) u ∧
        CoxEquiv n acc (u.map (· + 1) ++ pullRight k)) →
      ∃ (u : List Nat) (k : Nat), k ≤ n ∧ AllLt (n - 1) u ∧
        CoxEquiv n (acc ++ w') (u.map (· + 1) ++ pullRight k) by
    exact this [] w hw ⟨[], 0, Nat.zero_le n, trivial, .refl []⟩
  intro acc w'
  induction w' generalizing acc with
  | nil =>
      intro _ hacc
      simpa only [List.append_nil] using hacc
  | cons j ws ih =>
      intro hw' hacc
      obtain ⟨u, k, hk, hu, heq⟩ := hacc
      obtain ⟨u2, k', hk', hu2, hstep⟩ := cox_pullRight_step hk hw'.1
      have hcomb : CoxEquiv n (acc ++ [j]) ((u ++ u2).map (· + 1) ++ pullRight k') := by
        refine .trans (.congAppend heq (.refl [j])) ?_
        rw [List.append_assoc]
        refine .trans (.congAppend (.refl (u.map (· + 1))) hstep) ?_
        rw [← List.append_assoc, List.map_append]
        exact .refl _
      have hu12 : AllLt (n - 1) (u ++ u2) := allLt_append hu hu2
      have hres := ih (acc ++ [j]) hw'.2 ⟨u ++ u2, k', hk', hu12, hcomb⟩
      simpa only [List.append_assoc, List.singleton_append] using hres

private theorem pullRight_head_mem_tail {α : Type} (k : Nat) (x : α) (xs : List α) (hk : 0 < k) (hkl : k ≤ xs.length) :
    x ∈ (applyWord (pullRight k) (x, xs)).2 := by
  cases k with
  | zero => omega
  | succ m =>
      induction m generalizing xs with
      | zero =>
          cases xs with
          | nil => simp at hkl
          | cons y ys =>
              simp only [pullRight, List.nil_append, applyWord, swapAt]
              exact List.Mem.head _
      | succ r ih =>
          cases xs with
          | nil => simp at hkl
          | cons y ys =>
              have hstep_gen : ∀ q : Nat, pullRight (q + 1) = 0 :: (pullRight q).map (· + 1) := by
                intro q
                induction q with
                | zero => rfl
                | succ m ihm =>
                    rw [pullRight, pullRight, List.map_append, List.map_cons, List.map_nil, ← List.cons_append]
                    exact congrArg (· ++ [m + 1]) ihm
              have hstep : pullRight (r + 2) = 0 :: (pullRight (r + 1)).map (· + 1) := hstep_gen (r + 1)
              rw [hstep]
              simp only [applyWord, swapAt]
              rw [applyWord_shift]
              exact List.Mem.tail _ (ih ys (Nat.zero_lt_succ r) (by simp at hkl; omega))

private theorem cox_completeness {α : Type} :
    ∀ (n : Nat) (x : α) (xs : List α), xs.length = n → AllDistinct (x :: xs) →
      ∀ (w : List Nat), AllLt n w → applyWord w (x, xs) = (x, xs) → CoxEquiv n w []
  | 0, x, xs, hlen, _, w, hw, _ => by
      cases w with
      | nil => exact .refl []
      | cons k _ => exact False.elim (Nat.not_lt_zero k hw.1)
  | n + 1, x, xs, hlen, hdist, w, hw, happ => by
      obtain ⟨u, k, hk, hu, hnf⟩ := cox_normal_form w hw
      have happ' : applyWord (u.map (· + 1) ++ pullRight k) (x, xs) = (x, xs) := by
        have hc := cox_applyWord_eq hnf (x := x) hlen
        rw [← hc, happ]
      cases xs with
      | nil => simp at hlen
      | cons y ys =>
          have hys_len : ys.length = n := by simp at hlen; omega
          rw [applyWord_append, applyWord_shift] at happ'
          have hk0 : k = 0 := by
            cases k with
            | zero => rfl
            | succ m =>
                exfalso
                have hmem : x ∈ (applyWord (pullRight (m + 1)) (x, (applyWord u (y, ys)).1 :: (applyWord u (y, ys)).2)).2 :=
                  pullRight_head_mem_tail (m + 1) x _ (Nat.zero_lt_succ m) (by
                    simp only [List.length_cons, applyWord_length, hys_len]; exact hk)
                rw [happ'] at hmem
                exact hdist.1 x hmem rfl
          subst hk0
          simp only [pullRight, List.append_nil, applyWord] at hnf happ'
          have hu_app : applyWord u (y, ys) = (y, ys) := by
            have h2 : (applyWord u (y, ys)).1 :: (applyWord u (y, ys)).2 = y :: ys :=
              congrArg Prod.snd happ'
            cases hpair : applyWord u (y, ys) with
            | mk a as =>
                rw [hpair] at h2
                injection h2 with ha has
                subst ha; subst has; rfl
          have hsub : CoxEquiv n u [] :=
            cox_completeness n y ys hys_len hdist.2 u (by simpa only [Nat.add_sub_cancel] using hu) hu_app
          exact .trans hnf (cox_shift hsub)

private theorem nonplanar_completeness {α : Type} (t : BTree α) (p : MoveSeq SymPachnerStep t t)
    (hdist : AllDistinct (leaves t)) :
    SymEquiv true p (.nil t) := by
  obtain ⟨w, hw, happ, heq⟩ := seq_to_word p
  have hdist' : AllDistinct ((leavesNE t).1 :: (leavesNE t).2) := by
    rw [leavesNE_to_leaves]
    exact hdist
  have hcox : CoxEquiv (leavesNE t).2.length w [] :=
    cox_completeness (leavesNE t).2.length (leavesNE t).1 (leavesNE t).2 rfl hdist' w hw happ
  have heval : SymEquiv true (castEnd (listComb_pair_eq happ) (evalWord w (leavesNE t))) (MoveSeq.nil _) := by
    have hs := sym_castEnd (listComb_pair_eq happ) (cox_to_symEquiv hcox rfl)
    rw [castEnd_trans] at hs
    exact hs
  have hnorm : SymEquiv true (seqAppend p (embedSeq (normToList t)))
      (seqAppend (.nil t) (embedSeq (normToList t))) := by
    refine .trans heq ?_
    have h1 := SymEquiv.congAppend (.refl (embedSeq (normToList t))) heval
    rwa [seqAppend_nil] at h1
  exact sym_cancel_r_of_eq true (embedSeq (normToList t)) hnorm

end OMA.S_mo_152034

theorem OMA.solution : type_of% @OMA.S_mo_152034.main :=
  ⟨OMA.S_mo_152034.planar_completeness,
   OMA.S_mo_152034.planar_minimality,
   OMA.S_mo_152034.nonplanar_completeness,
   OMA.S_mo_152034.nonplanar_minimality⟩
