import OMAStatements.S_single_axiom_implication_verum_19

namespace ProofVerum19

open OMA.S_single_axiom_implication_verum_19
open OMA.S_single_axiom_implication_verum_19.F

-- Pad p u means that u is p with zero or more leading implications from k.
private inductive Pad : F → F → Prop
  | padRefl {p : F} : Pad p p
  | padSucc {p u : F} : Pad p u → Pad p (C k u)

-- The two kinds of pairs are included in both orders.
private inductive Link : F → F → Prop
  | lLeft {p u q : F} : Pad p u → Link (C u q) p
  | lRight {p u q : F} : Pad p u → Link p (C u q)
  | lFork {p q r t : F} : Link (C (C r p) (C t p)) (C p q)
  | lBack {p q r t : F} : Link (C p q) (C (C r p) (C t p))

-- Mark is a grammar for a class of formulas containing the whole calculus.
-- Its constructors do not include modus ponens. We prove closure below.
private inductive Mark : F → Prop
  | mTrue : Mark k
  | mWeak {p q : F} : Mark q → Mark (C p q)
  | mId {p : F} : Mark (C p p)
  | mKeep {p q : F} : Mark (C p (C q p))
  | mPass {p q t : F} : Mark (C p (C (C p q) (C t q)))
  | mCopy {p r t : F} : Mark (C p (C (C r p) (C t p)))
  | mFull {p q r s t : F} :
      Mark (C (C (C p q) (C k r)) (C s (C (C r p) (C t p))))
  | mShort {p q r t : F} :
      Mark (C (C (C p q) (C k r)) (C (C r p) (C t p)))
  | mLift {p q : F} : Mark (C p q) → Mark (C (C k p) q)
  | mDrop {p q : F} : Mark p → Mark (C (C p q) q)
  | mDropW {p q t : F} : Mark p → Mark (C (C p q) (C t q))
  | mJoin {p q : F} : Link p q → Mark (C (C p q) q)
  | mJoinW {p q t : F} : Link p q → Mark (C (C p q) (C t q))

private def weight : F → Nat
  | v _ => 1
  | k => 1
  | C x y => weight x + weight y + 1

private theorem padBound {p u : F} (e : Pad p u) : weight p ≤ weight u := by
  induction e with
  | padRefl => exact Nat.le_refl _
  | padSucc _ ih =>
    simp only [weight]
    omega

private theorem padChain {b c : F} (g : Pad b c) : ∀ {a : F}, Pad a b → Pad a c := by
  induction g with
  | padRefl =>
    intro a h
    exact h
  | padSucc _ ih =>
    intro a h
    exact Pad.padSucc (ih h)

private theorem swapLink {p q : F} (h : Link p q) : Link q p := by
  cases h with
  | lLeft e => exact Link.lRight e
  | lRight e => exact Link.lLeft e
  | lFork => exact Link.lBack
  | lBack => exact Link.lFork

private theorem unbox {p : F} (h : Mark (C k p)) : Mark p := by
  cases h with
  | mWeak g => exact g
  | mId => exact Mark.mTrue
  | mKeep => exact Mark.mWeak Mark.mTrue
  | mPass => exact Mark.mDropW Mark.mTrue
  | mCopy => exact Mark.mWeak (Mark.mWeak Mark.mTrue)

private theorem unpad {p u : F} (e : Pad p u) : Mark u → Mark p := by
  induction e with
  | padRefl =>
    intro h
    exact h
  | padSucc _ ih =>
    intro h
    exact ih (unbox h)

private theorem inflate {p u : F} (e : Pad p u) : ∀ {q : F}, Mark (C p q) → Mark (C u q) := by
  induction e with
  | padRefl =>
    intro q h
    exact h
  | padSucc _ ih =>
    intro q h
    exact Mark.mLift (ih h)

-- Intersections of the pair patterns with a padded formula.
private theorem selfLink {p u : F} (e : Pad p u) (l : Link u p) : Mark p := by
  have bound := padBound e
  cases l with
  | lLeft f =>
    have other := padBound f
    cases e with
    | padRefl =>
      simp only [weight] at other
      omega
    | padSucc _ => exact unpad f Mark.mTrue
  | lRight f =>
    have other := padBound f
    simp only [weight] at bound
    omega
  | lFork => cases e
  | lBack =>
    cases e with
    | padSucc _ => exact Mark.mWeak (Mark.mWeak Mark.mTrue)

private theorem tailLink {p u t : F} (e : Pad (C t p) u) (l : Link u p) :
    Mark (C t p) := by
  have bound := padBound e
  cases l with
  | lLeft f =>
    cases e with
    | padRefl => exact inflate f Mark.mId
    | padSucc _ => exact Mark.mWeak (unpad f Mark.mTrue)
  | lRight f =>
    have other := padBound f
    simp only [weight] at bound
    omega
  | lFork =>
    cases e with
    | padRefl => exact Mark.mWeak Mark.mId
  | lBack =>
    cases e with
    | padRefl => exact Mark.mCopy
    | padSucc _ => exact Mark.mWeak (Mark.mWeak (Mark.mWeak Mark.mTrue))

private theorem forkLink {p r t : F} (l : Link p (C (C r p) (C t p))) :
    Mark (C (C r p) (C t p)) := by
  cases l with
  | lLeft f =>
    have bound := padBound f
    simp only [weight] at bound
    omega
  | lRight f =>
    cases f with
    | padSucc _ => exact Mark.mDropW Mark.mTrue

-- In each of the four orientations a marked implication between linked
-- endpoints has a marked consequent, even without a marked antecedent.
private theorem leftCut {p u q : F} (e : Pad p u) (h : Mark (C (C u q) p)) :
    Mark p := by
  have bound := padBound e
  cases h with
  | mWeak g => exact g
  | mId =>
    simp only [weight] at bound
    omega
  | mKeep =>
    simp only [weight] at bound
    omega
  | mPass =>
    simp only [weight] at bound
    omega
  | mCopy =>
    simp only [weight] at bound
    omega
  | mFull =>
    cases e with
    | padRefl => exact Mark.mCopy
    | padSucc _ => exact Mark.mWeak (Mark.mWeak (Mark.mWeak Mark.mTrue))
  | mShort =>
    cases e with
    | padSucc _ => exact Mark.mWeak (Mark.mWeak Mark.mTrue)
  | mLift _ => exact unpad e Mark.mTrue
  | mDrop d => exact unpad e d
  | mDropW d => exact unpad e d
  | mJoin l => exact selfLink e l
  | mJoinW l => exact tailLink e l

private theorem rightStep {p u q : F} (e : Pad p u)
    (smaller : ∀ {x : F}, p = C k x → Mark (C x (C u q)) → Mark (C u q))
    (h : Mark (C p (C u q))) : Mark (C u q) := by
  have bound := padBound e
  cases h with
  | mWeak g => exact g
  | mId =>
    simp only [weight] at bound
    omega
  | mKeep => exact inflate e Mark.mId
  | mPass =>
    cases e with
    | padSucc _ => exact Mark.mDropW Mark.mTrue
  | mCopy =>
    cases e with
    | padSucc _ => exact Mark.mDropW Mark.mTrue
  | mFull => exact inflate e Mark.mShort
  | mShort =>
    cases e with
    | padSucc _ => exact Mark.mDropW Mark.mTrue
  | mLift g => exact smaller rfl g
  | mDrop _ =>
    simp only [weight] at bound
    omega
  | mDropW d => exact inflate e (Mark.mDrop d)
  | mJoin _ =>
    simp only [weight] at bound
    omega
  | mJoinW l => exact inflate e (Mark.mJoin l)

private theorem rightCut (p : F) :
    ∀ {u q : F}, Pad p u → Mark (C p (C u q)) → Mark (C u q) := by
  induction p with
  | v n =>
    intro u q e h
    refine rightStep e ?_ h
    intro x eq
    cases eq
  | k =>
    intro u q e h
    refine rightStep e ?_ h
    intro x eq
    cases eq
  | C a b _ ih =>
    intro u q e h
    refine rightStep e ?_ h
    intro x eq g
    cases eq
    exact ih (padChain e (Pad.padSucc Pad.padRefl)) g

private theorem forkCut {p q r t : F}
    (h : Mark (C (C (C r p) (C t p)) (C p q))) : Mark (C p q) := by
  cases h with
  | mWeak g => exact g
  | mKeep => exact Mark.mCopy
  | mFull => exact Mark.mPass
  | mDrop _ => exact Mark.mId
  | mDropW _ => exact Mark.mKeep
  | mJoin _ => exact Mark.mId
  | mJoinW _ => exact Mark.mKeep

private theorem backCut {p q r t : F}
    (h : Mark (C (C p q) (C (C r p) (C t p)))) : Mark (C (C r p) (C t p)) := by
  cases h with
  | mWeak g => exact g
  | mKeep => exact Mark.mWeak Mark.mId
  | mPass => exact Mark.mJoinW (Link.lLeft Pad.padRefl)
  | mFull => exact Mark.mWeak (Mark.mWeak Mark.mId)
  | mLift _ => exact Mark.mWeak (Mark.mWeak Mark.mTrue)
  | mDrop g => exact Mark.mWeak (Mark.mWeak g)
  | mDropW g => exact Mark.mWeak (Mark.mWeak g)
  | mJoin l => exact forkLink l
  | mJoinW l => exact Mark.mWeak (tailLink Pad.padRefl (swapLink l))

private theorem linkCut {p q : F} (l : Link p q) (h : Mark (C p q)) : Mark q := by
  cases l with
  | lLeft e => exact leftCut e h
  | lRight e => exact rightCut _ e h
  | lFork => exact forkCut h
  | lBack => exact backCut h

-- The special premise of O4 turns into a pair, possibly after removing k.
private theorem rotate {p r t : F} (l : Link p (C k r)) :
    Mark (C (C r p) (C t p)) := by
  cases l with
  | lLeft e => exact Mark.mJoinW (Link.lRight (padChain e (Pad.padSucc Pad.padRefl)))
  | lRight e => exact Mark.mWeak (Mark.mWeak (unpad e Mark.mTrue))
  | lFork => exact Mark.mWeak (Mark.mWeak (Mark.mWeak (Mark.mWeak Mark.mTrue)))

private theorem fullPremise {p q r t : F} (h : Mark (C (C p q) (C k r))) :
    Mark (C (C r p) (C t p)) := by
  cases h with
  | mWeak g => exact Mark.mDropW (unbox g)
  | mId => exact Mark.mWeak (Mark.mWeak Mark.mTrue)
  | mKeep => exact Mark.mJoinW (Link.lLeft Pad.padRefl)
  | mFull => exact Mark.mJoinW Link.lFork
  | mLift _ => exact Mark.mWeak (Mark.mWeak Mark.mTrue)
  | mDrop g => exact Mark.mWeak (Mark.mWeak g)
  | mDropW g => exact Mark.mWeak (Mark.mWeak g)
  | mJoin l => exact rotate l
  | mJoinW l => exact Mark.mJoinW (swapLink l)

private theorem detach (a : F) : ∀ {b : F}, Mark (C a b) → Mark a → Mark b := by
  induction a with
  | v n =>
    intro b h d
    cases d
  | k =>
    intro b h _
    exact unbox h
  | C x y ix iy =>
    intro b h d
    cases h with
    | mWeak g => exact g
    | mId => exact d
    | mKeep => exact Mark.mWeak d
    | mPass => exact Mark.mDropW d
    | mCopy => exact Mark.mWeak (Mark.mWeak d)
    | mFull => exact Mark.mWeak (fullPremise d)
    | mShort => exact fullPremise d
    | mLift g => exact iy g (unbox d)
    | mDrop g => exact ix d g
    | mDropW g => exact Mark.mWeak (ix d g)
    | mJoin l => exact linkCut l d
    | mJoinW l => exact Mark.mWeak (linkCut l d)

private theorem allMarked {a : F} (h : Thm O4 a) : Mark a := by
  induction h with
  | ax s =>
    exact Mark.mFull (p := s 0) (q := s 1) (r := s 2) (s := s 3) (t := s 4)
  | mp _ _ ih₁ ih₂ => exact detach _ ih₁ ih₂

private theorem noTail (h : Mark (C (C (v 0) (v 1)) (v 1))) : False := by
  cases h with
  | mWeak g => cases g
  | mDrop g => cases g
  | mJoin l => cases l

private theorem refutation : ¬ (∀ a : F, (∀ e, a.val e = true) → Thm O4 a) := by
  intro complete
  have valid : ∀ e, (C (v 0) (C (C (v 0) (v 1)) (v 1))).val e = true := by
    intro e
    simp only [F.val]
    cases e 0 <;> cases e 1 <;> rfl
  have h := allMarked (complete _ valid)
  cases h with
  | mWeak g => exact noTail g

end ProofVerum19

theorem OMA.disproof : ¬ (type_of% @OMA.S_single_axiom_implication_verum_19.main) := by
  exact ProofVerum19.refutation
