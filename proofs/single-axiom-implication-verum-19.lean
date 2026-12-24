import OMAStatements.S_single_axiom_implication_verum_19

namespace ProofVerum19

open OMA.S_single_axiom_implication_verum_19 F

-- Pad p u means that u is p with zero or more leading implications from k.
private inductive Pad : F → F → Prop
  | padRefl {p : F} : Pad p p
  | padSucc {p u : F} : Pad p u → Pad p (C k u)

-- The two kinds of pairs are included in both orders. The order of the
-- constructors lets `constructor` pick the swapped pair in swapLink.
private inductive Link : F → F → Prop
  | lFork {p q r t : F} : Link (C (C r p) (C t p)) (C p q)
  | lBack {p q r t : F} : Link (C p q) (C (C r p) (C t p))
  | lLeft {p u q : F} : Pad p u → Link (C u q) p
  | lRight {p u q : F} : Pad p u → Link p (C u q)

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

private theorem padBound {p u : F} (e : Pad p u) : sizeOf p ≤ sizeOf u := by
  induction e <;> simp; omega

private theorem padTail {x u : F} (e : Pad (C k x) u) : Pad x u := by
  induction e <;> constructor <;> first | constructor | assumption

private theorem swapLink {p q : F} (h : Link p q) : Link q p := by
  cases h <;> constructor <;> assumption

private theorem unbox {p : F} : Mark (C k p) → Mark p
  | .mWeak g => g
  | .mId => .mTrue
  | .mKeep => .mWeak .mTrue
  | .mPass => .mDropW .mTrue
  | .mCopy => .mWeak (.mWeak .mTrue)

private theorem unpad {p u : F} (e : Pad p u) (h : Mark u) : Mark p := by
  induction e with
  | padRefl => exact h
  | padSucc _ ih => exact ih (unbox h)

private theorem inflate {p u q : F} (e : Pad p u) (h : Mark (C p q)) : Mark (C u q) := by
  induction e with
  | padRefl => exact h
  | padSucc _ ih => exact .mLift ih

private theorem tailLink {p u t : F} (e : Pad (C t p) u) (l : Link u p) : Mark (C t p) := by
  have := padBound e
  cases l with
  | lLeft f => cases e with
    | padRefl => exact inflate f .mId
    | padSucc => exact .mWeak (unpad f .mTrue)
  | lRight f => simp at this; have := padBound f; omega
  | lFork => cases e; exact .mWeak .mId
  | lBack => cases e with
    | padRefl => exact .mCopy
    | padSucc => exact .mWeak (.mWeak (.mWeak .mTrue))

-- In each of the four orientations a marked implication between linked
-- endpoints has a marked consequent, even without a marked antecedent.
private theorem leftCut {p u q : F} (e : Pad p u) (h : Mark (C (C u q) p)) : Mark p := by
  have := padBound e
  cases h with
  | mWeak g => exact g
  | mFull => cases e with
    | padRefl => exact .mCopy
    | padSucc => exact .mWeak (.mWeak (.mWeak .mTrue))
  | mShort => cases e; exact .mWeak (.mWeak .mTrue)
  | mLift => exact unpad e .mTrue
  | mDrop d | mDropW d => exact unpad e d
  | mJoin l => cases l with
    | lLeft f => cases e with
      | padRefl => have := padBound f; simp at this; omega
      | padSucc => exact unpad f .mTrue
    | lRight f => simp at this; have := padBound f; omega
    | _ => cases e <;> exact .mWeak (.mWeak .mTrue)
  | mJoinW l => exact tailLink e l
  | _ => simp at this; omega

private theorem rightStep {p u q : F} (e : Pad p u)
    (smaller : ∀ {x : F}, p = C k x → Mark (C x (C u q)) → Mark (C u q))
    (h : Mark (C p (C u q))) : Mark (C u q) := by
  have := padBound e
  cases h with
  | mWeak g => exact g
  | mKeep => exact inflate e .mId
  | mPass | mCopy | mShort => cases e; exact .mDropW .mTrue
  | mFull => exact inflate e .mShort
  | mLift g => exact smaller rfl g
  | mDropW d => exact inflate e (.mDrop d)
  | mJoinW l => exact inflate e (.mJoin l)
  | _ => simp at this; omega

private theorem rightCut (p : F) :
    ∀ {u q : F}, Pad p u → Mark (C p (C u q)) → Mark (C u q) := by
  induction p with
  | C _ _ _ ih => exact fun e => rightStep e (fun eq => by cases eq; exact ih (padTail e))
  | _ => exact fun e => rightStep e nofun

private theorem linkCut {p q : F} (l : Link p q) (h : Mark (C p q)) : Mark q := by
  cases l with
  | lLeft e => exact leftCut e h
  | lRight e => exact rightCut _ e h
  | lFork => cases h <;> first | assumption | exact .mCopy | exact .mPass | exact .mId | exact .mKeep
  | lBack => cases h with
    | mWeak g => exact g
    | mKeep => exact .mWeak .mId
    | mPass => exact .mJoinW (.lLeft .padRefl)
    | mFull => exact .mWeak (.mWeak .mId)
    | mLift => exact .mWeak (.mWeak .mTrue)
    | mDrop g | mDropW g => exact .mWeak (.mWeak g)
    | mJoin l => cases l with
      | lLeft f => have := padBound f; simp at this; omega
      | lRight f => cases f; exact .mDropW .mTrue
    | mJoinW l => exact .mWeak (tailLink .padRefl (swapLink l))

-- The special premise of O4 turns into a pair, possibly after removing k.
private theorem fullPremise {p q r t : F} (h : Mark (C (C p q) (C k r))) :
    Mark (C (C r p) (C t p)) := by
  cases h with
  | mWeak g => exact .mDropW (unbox g)
  | mId | mLift => exact .mWeak (.mWeak .mTrue)
  | mKeep => exact .mJoinW (.lLeft .padRefl)
  | mFull => exact .mJoinW .lFork
  | mDrop g | mDropW g => exact .mWeak (.mWeak g)
  | mJoin l => cases l with
    | lLeft e => exact .mJoinW (.lRight (padTail e))
    | lRight e => exact .mWeak (.mWeak (unpad e .mTrue))
    | lFork => exact .mWeak (.mWeak (.mWeak (.mWeak .mTrue)))
  | mJoinW l => exact .mJoinW (swapLink l)

private theorem detach (a : F) : ∀ {b : F}, Mark (C a b) → Mark a → Mark b := by
  induction a with
  | C x y ix iy => intro b h d; cases h with
    | mWeak g => exact g
    | mId => exact d
    | mKeep => exact .mWeak d
    | mPass => exact .mDropW d
    | mCopy => exact .mWeak (.mWeak d)
    | mFull => exact .mWeak (fullPremise d)
    | mShort => exact fullPremise d
    | mLift g => exact iy g (unbox d)
    | mDrop g => exact ix d g
    | mDropW g => exact .mWeak (ix d g)
    | mJoin l => exact linkCut l d
    | mJoinW l => exact .mWeak (linkCut l d)
  | k => exact fun h _ => unbox h
  | v => exact fun _ => nofun

private theorem allMarked {a : F} (h : Thm O4 a) : Mark a := by
  induction h with
  | ax => exact .mFull
  | mp _ _ ih₁ ih₂ => exact detach _ ih₁ ih₂

private theorem refutation : ¬ (∀ a : F, (∀ e, a.val e = true) → Thm O4 a) := fun h => by
  cases allMarked (h (C (v 0) (C (C (v 0) (v 1)) (v 1))) fun e => by
    simp only [F.val]; cases e 0 <;> cases e 1 <;> rfl) with
  | mWeak g => cases g <;> rename_i g <;> cases g

end ProofVerum19

theorem OMA.disproof : ¬ (type_of% @OMA.S_single_axiom_implication_verum_19.main) := by
  exact ProofVerum19.refutation
