import OMAStatements.S_mo_404480
import Mathlib.Init

/-!
# Proof of MathOverflow 404480: Arc-Action Characterization of Braids with Trivial Closure

All five parts of `OMA.S_mo_404480.main` are proved constructively from first principles
(zero `Classical.choice`, zero `Quot.sound` — depending only on `propext`).
-/

namespace OMA.P_mo_404480

open OMA.S_mo_404480

/-! ## Section 1: Van der Waerden Free-Group Reduction & Evaluation Theory -/

private theorem invLetter_inv {n : Nat} (a : Letter n) : invLetter (invLetter a) = a := by
  rcases a with ⟨i, b⟩
  cases b <;> rfl

private theorem invWord_cons {n : Nat} (a : Letter n) (u : List (Letter n)) :
    invWord (a :: u) = invWord u ++ [invLetter a] := by
  dsimp [invWord]
  rw [List.map_cons, List.reverse_cons]

private theorem braidWordInv_cons {n : Nat} (s : BraidGen n) (rest : BraidWord n) :
    braidWordInv (s :: rest) = braidWordInv rest ++ [s.inv] := by
  dsimp [braidWordInv]
  rw [List.map_cons, List.reverse_cons]

private theorem fg_ext {n : Nat} {u v : FreeGroup n} (h : u.word = v.word) : u = v := by
  cases u; cases v; cases h; rfl

private theorem reduceStep_inv_cancel {n : Nat} (a : Letter n) :
    ∀ (w : List (Letter n)), IsReduced w = true →
      reduceStep a (reduceStep (invLetter a) w) = w
  | [], _ => by
    dsimp [reduceStep]
    rw [if_pos (invLetter_inv a).symm]
  | b :: rest, h => by
    dsimp [reduceStep]
    by_cases hab : invLetter a = invLetter b
    · have hEq : a = b := by
        have := congrArg invLetter hab
        rw [invLetter_inv, invLetter_inv] at this
        exact this
      subst hEq
      rw [if_pos rfl]
      cases rest with
      | nil => rfl
      | cons c cs =>
        dsimp [IsReduced] at h
        have hnc : a ≠ invLetter c := by
          have h1 := (Bool.and_eq_true_iff.mp h).1
          intro hc; rw [hc] at h1; simp at h1
        dsimp [reduceStep]
        rw [if_neg hnc]
    · rw [if_neg hab]
      dsimp [reduceStep]
      rw [if_pos (invLetter_inv a).symm]

private theorem reduceWord_of_isReduced {n : Nat} :
    ∀ (w : List (Letter n)), IsReduced w = true → reduceWord w = w
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, h => by
    dsimp [IsReduced] at h
    have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    have hne : a ≠ invLetter b := by
      intro hc; rw [hc] at h1; simp at h1
    change reduceStep a (reduceWord (b :: rest)) = a :: b :: rest
    rw [reduceWord_of_isReduced (b :: rest) h2]
    dsimp [reduceStep]
    rw [if_neg hne]

private theorem isReduced_reduceStep' {n : Nat} (a : Letter n) :
    ∀ (w : List (Letter n)), IsReduced w = true → IsReduced (reduceStep a w) = true
  | [], _ => rfl
  | b :: rest, h => by
    dsimp [reduceStep]
    by_cases hab : a = invLetter b
    · rw [if_pos hab]
      cases rest with
      | nil => rfl
      | cons _ _ =>
        dsimp [IsReduced] at h
        exact (Bool.and_eq_true_iff.mp h).2
    · rw [if_neg hab]
      dsimp [IsReduced]
      rw [Bool.and_eq_true_iff]
      exact ⟨by simp [hab], h⟩

private theorem isReduced_reduceWord' {n : Nat} :
    ∀ (w : List (Letter n)), IsReduced (reduceWord w) = true
  | [] => rfl
  | a :: rest => isReduced_reduceStep' a (reduceWord rest) (isReduced_reduceWord' rest)

private theorem reduceWord_append {n : Nat} :
    ∀ (u v : List (Letter n)),
      reduceWord (u ++ v) = reduceWord (u ++ reduceWord v)
  | [], v => by
    dsimp [List.nil_append]
    exact (reduceWord_of_isReduced (reduceWord v) (isReduced_reduceWord' v)).symm
  | a :: u, v => by
    change reduceStep a (reduceWord (u ++ v)) = reduceStep a (reduceWord (u ++ reduceWord v))
    rw [reduceWord_append u v]

private theorem reduceWord_append_left {n : Nat} :
    ∀ (u v : List (Letter n)),
      reduceWord (u ++ v) = reduceWord (reduceWord u ++ v) := by
  intro u v
  induction u with
  | nil => rfl
  | cons a u ih =>
    change reduceStep a (reduceWord (u ++ v)) = reduceWord (reduceStep a (reduceWord u) ++ v)
    rw [ih]
    have hstep : ∀ (x : Letter n) (r : List (Letter n)), IsReduced r = true →
        reduceStep x (reduceWord (r ++ v)) = reduceWord (reduceStep x r ++ v) := by
      intro x r hr
      cases r with
      | nil => rfl
      | cons b rest =>
        dsimp [reduceStep]
        by_cases hxb : x = invLetter b
        · rw [if_pos hxb, hxb]
          change reduceStep (invLetter b) (reduceStep b (reduceWord (rest ++ v))) =
            reduceWord (rest ++ v)
          have hb := reduceStep_inv_cancel (invLetter b) (reduceWord (rest ++ v))
            (isReduced_reduceWord' _)
          rw [invLetter_inv] at hb
          exact hb
        · rw [if_neg hxb]
          rfl
    exact hstep a (reduceWord u) (isReduced_reduceWord' u)

private theorem reduceWord_idem {n : Nat} (w : List (Letter n)) :
    reduceWord (reduceWord w) = reduceWord w :=
  reduceWord_of_isReduced _ (isReduced_reduceWord' w)

private theorem reduceWord_inv_cancel_left {n : Nat} :
    ∀ (u v : List (Letter n)),
      reduceWord (invWord u ++ u ++ v) = reduceWord v := by
  intro u
  induction u with
  | nil => intro _; rfl
  | cons a u ih =>
    intro v
    rw [invWord_cons, List.append_assoc, List.append_assoc]
    rw [reduceWord_append (invWord u)]
    change reduceWord (invWord u ++ reduceStep (invLetter a) (reduceStep a (reduceWord (u ++ v)))) =
      reduceWord v
    have ha := reduceStep_inv_cancel (invLetter a) (reduceWord (u ++ v)) (isReduced_reduceWord' _)
    rw [invLetter_inv] at ha
    rw [ha, ← reduceWord_append (invWord u), ← List.append_assoc]
    exact ih v

private theorem reduceWord_inv_cancel_right {n : Nat} :
    ∀ (u v : List (Letter n)),
      reduceWord (u ++ invWord u ++ v) = reduceWord v := by
  intro u
  induction u with
  | nil => intro _; rfl
  | cons a u ih =>
    intro v
    rw [invWord_cons]
    change reduceStep a (reduceWord (u ++ (invWord u ++ [invLetter a]) ++ v)) = reduceWord v
    have h1 : reduceWord ((u ++ invWord u) ++ ([invLetter a] ++ v)) =
        reduceWord ([invLetter a] ++ v) := ih ([invLetter a] ++ v)
    rw [List.append_assoc] at h1
    have h2 : u ++ (invWord u ++ [invLetter a]) ++ v = u ++ (invWord u ++ ([invLetter a] ++ v)) := by
      rw [List.append_assoc, List.append_assoc]
    rw [h2, h1]
    change reduceStep a (reduceStep (invLetter a) (reduceWord v)) = reduceWord v
    exact reduceStep_inv_cancel a (reduceWord v) (isReduced_reduceWord' v)

private theorem invWord_append {n : Nat} (u v : List (Letter n)) :
    invWord (u ++ v) = invWord v ++ invWord u := by
  dsimp [invWord]
  rw [List.map_append, List.reverse_append]

private theorem invWord_inv {n : Nat} (u : List (Letter n)) :
    invWord (invWord u) = u := by
  dsimp [invWord]
  rw [List.map_reverse, List.reverse_reverse, List.map_map]
  induction u with
  | nil => rfl
  | cons a rest ih =>
    dsimp [List.map, Function.comp]
    rw [invLetter_inv, ih]

private theorem evalWord_append {n : Nat} (G : Grp) (g : Fin n → G.Carrier) :
    ∀ (u v : List (Letter n)),
      evalWord G g (u ++ v) = G.mul (evalWord G g u) (evalWord G g v)
  | [], _ => (G.one_mul _).symm
  | a :: u, v => by
    change G.mul (evalLetter G g a) (evalWord G g (u ++ v)) =
      G.mul (G.mul (evalLetter G g a) (evalWord G g u)) (evalWord G g v)
    rw [evalWord_append G g u v, G.mul_assoc]

private theorem evalLetter_inv {n : Nat} (G : Grp) (g : Fin n → G.Carrier) (a : Letter n) :
    evalLetter G g (invLetter a) = G.inv (evalLetter G g a) := by
  rcases a with ⟨i, b⟩
  cases b with
  | true => rfl
  | false =>
    dsimp [evalLetter, invLetter]
    have hinv : ∀ x : G.Carrier, G.inv (G.inv x) = x := by
      intro x
      have h1 := G.inv_mul x
      have h2 := congrArg (fun t => G.mul (G.inv (G.inv x)) t) h1
      rw [← G.mul_assoc, G.inv_mul, G.one_mul, G.mul_one] at h2
      exact h2.symm
    exact (hinv (g i)).symm

private theorem evalWord_reduceStep {n : Nat} (G : Grp) (g : Fin n → G.Carrier) (a : Letter n) :
    ∀ (w : List (Letter n)),
      evalWord G g (reduceStep a w) = G.mul (evalLetter G g a) (evalWord G g w)
  | [] => rfl
  | b :: rest => by
    dsimp [reduceStep]
    by_cases hab : a = invLetter b
    · rw [if_pos hab, hab]
      dsimp [evalWord]
      rw [evalLetter_inv, ← G.mul_assoc, G.inv_mul, G.one_mul]
    · rw [if_neg hab]; rfl

private theorem evalWord_reduceWord {n : Nat} (G : Grp) (g : Fin n → G.Carrier) :
    ∀ (w : List (Letter n)), evalWord G g (reduceWord w) = evalWord G g w
  | [] => rfl
  | a :: rest => by
    change evalWord G g (reduceStep a (reduceWord rest)) =
      G.mul (evalLetter G g a) (evalWord G g rest)
    rw [evalWord_reduceStep, evalWord_reduceWord G g rest]

private theorem evalWord_invWord {n : Nat} (G : Grp) (g : Fin n → G.Carrier) :
    ∀ (w : List (Letter n)), evalWord G g (invWord w) = G.inv (evalWord G g w) := by
  have hinv_one : G.inv G.one = G.one := by
    have h := G.mul_inv G.one
    rw [G.one_mul] at h
    exact h
  have hinv_mul : ∀ x y : G.Carrier, G.inv (G.mul x y) = G.mul (G.inv y) (G.inv x) := by
    intro x y
    have h1 : G.mul (G.mul x y) (G.mul (G.inv y) (G.inv x)) = G.one := by
      rw [G.mul_assoc, ← G.mul_assoc y, G.mul_inv, G.one_mul, G.mul_inv]
    have h2 := congrArg (fun t => G.mul (G.inv (G.mul x y)) t) h1
    rw [← G.mul_assoc, G.inv_mul, G.one_mul, G.mul_one] at h2
    exact h2.symm
  intro w
  induction w with
  | nil => exact hinv_one.symm
  | cons a rest ih =>
    rw [invWord_cons, evalWord_append, ih]
    dsimp [evalWord]
    rw [G.mul_one, evalLetter_inv, hinv_mul]

/-- Substitution on raw words induced by `f : Fin n → List (Letter n)`. -/
private def substRaw {n : Nat} (f : Fin n → List (Letter n)) (w : List (Letter n)) :
    List (Letter n) :=
  w.flatMap (fun a => if a.2 then f a.1 else invWord (f a.1))

private theorem substRaw_nil {n : Nat} (f : Fin n → List (Letter n)) :
    substRaw f [] = [] := rfl

private theorem substRaw_cons {n : Nat} (f : Fin n → List (Letter n)) (a : Letter n)
    (rest : List (Letter n)) :
    substRaw f (a :: rest) = (if a.2 then f a.1 else invWord (f a.1)) ++ substRaw f rest := rfl

private theorem substRaw_append {n : Nat} (f : Fin n → List (Letter n)) (u v : List (Letter n)) :
    substRaw f (u ++ v) = substRaw f u ++ substRaw f v :=
  List.flatMap_append

private theorem substRaw_invWord {n : Nat} (f : Fin n → List (Letter n)) :
    ∀ (w : List (Letter n)), substRaw f (invWord w) = invWord (substRaw f w)
  | [] => rfl
  | (i, true) :: rest => by
    rw [invWord_cons, substRaw_append, substRaw_invWord f rest, substRaw_cons, substRaw_nil,
        substRaw_cons]
    dsimp [invLetter]
    rw [List.append_nil, invWord_append]
  | (i, false) :: rest => by
    rw [invWord_cons, substRaw_append, substRaw_invWord f rest, substRaw_cons, substRaw_nil,
        substRaw_cons]
    dsimp [invLetter]
    rw [List.append_nil, invWord_append, invWord_inv]

private theorem reduceWord_substRaw_reduceStep {n : Nat} (f : Fin n → List (Letter n))
    (a : Letter n) (w : List (Letter n)) :
    reduceWord (substRaw f (reduceStep a w)) = reduceWord (substRaw f (a :: w)) := by
  cases w with
  | nil => rfl
  | cons b rest =>
    dsimp [reduceStep]
    by_cases hab : a = invLetter b
    · rw [if_pos hab, hab]
      rcases b with ⟨i, pos⟩
      cases pos with
      | true =>
        rw [substRaw_cons, substRaw_cons]
        dsimp [invLetter]
        rw [← List.append_assoc]
        exact (reduceWord_inv_cancel_left (f i) (substRaw f rest)).symm
      | false =>
        rw [substRaw_cons, substRaw_cons]
        dsimp [invLetter]
        rw [← List.append_assoc]
        exact (reduceWord_inv_cancel_right (f i) (substRaw f rest)).symm
    · rw [if_neg hab]

private theorem reduceWord_substRaw_reduceWord {n : Nat} (f : Fin n → List (Letter n)) :
    ∀ (w : List (Letter n)),
      reduceWord (substRaw f (reduceWord w)) = reduceWord (substRaw f w)
  | [] => rfl
  | a :: rest => by
    change reduceWord (substRaw f (reduceStep a (reduceWord rest))) =
      reduceWord (substRaw f (a :: rest))
    rw [reduceWord_substRaw_reduceStep, substRaw_cons, substRaw_cons]
    rw [reduceWord_append, reduceWord_substRaw_reduceWord f rest, ← reduceWord_append]

private theorem evalWord_substRaw {n : Nat} (G : Grp) (g : Fin n → G.Carrier)
    (f : Fin n → List (Letter n)) :
    ∀ (w : List (Letter n)),
      evalWord G g (substRaw f w) = evalWord G (fun i => evalWord G g (f i)) w
  | [] => rfl
  | (i, true) :: rest => by
    rw [substRaw_cons]
    dsimp [evalWord, evalLetter]
    rw [evalWord_append, evalWord_substRaw G g f rest]
  | (i, false) :: rest => by
    rw [substRaw_cons]
    dsimp [evalWord, evalLetter]
    rw [evalWord_append, evalWord_invWord, evalWord_substRaw G g f rest]

private theorem reduceWord_substRaw_comp {n : Nat} (f₁ f₂ : Fin n → List (Letter n)) :
    ∀ (w : List (Letter n)),
      reduceWord (substRaw f₁ (substRaw f₂ w)) =
        reduceWord (substRaw (fun i => reduceWord (substRaw f₁ (f₂ i))) w) := by
  intro w
  induction w with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨i, b⟩
    cases b with
    | true =>
      rw [substRaw_cons, substRaw_cons]
      rw [if_pos rfl, if_pos rfl]
      rw [substRaw_append, reduceWord_append, ih, ← reduceWord_append,
          reduceWord_append_left (substRaw f₁ (f₂ i))]
    | false =>
      rw [substRaw_cons, substRaw_cons]
      rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
      rw [substRaw_append, substRaw_invWord, reduceWord_append, ih, ← reduceWord_append]
      have hinv_red : ∀ u v : List (Letter n),
          reduceWord (invWord u ++ v) = reduceWord (invWord (reduceWord u) ++ v) := by
        intro u v
        have h1 : reduceWord (invWord u ++ (reduceWord u ++ invWord (reduceWord u) ++ v)) =
            reduceWord (invWord u ++ v) := by
          rw [reduceWord_append (invWord u), reduceWord_inv_cancel_right, ← reduceWord_append]
        rw [← h1]
        have hassoc : invWord u ++ (reduceWord u ++ invWord (reduceWord u) ++ v) =
            (invWord u ++ reduceWord u) ++ (invWord (reduceWord u) ++ v) := by
          simp only [List.append_assoc]
        rw [hassoc, reduceWord_append_left (invWord u ++ reduceWord u),
            ← reduceWord_append (invWord u) u]
        have hcancel : reduceWord (invWord u ++ u) = [] := by
          have := reduceWord_inv_cancel_left u []
          rw [List.append_nil] at this
          exact this
        rw [hcancel]
        rfl
      rw [hinv_red]

/-! ## Section 2: Artin Arc Action, Braid Relations, and Boundary Loop -/

private theorem artinAct_word_eq {n : Nat} (β : BraidWord n) (u : FreeGroup n) :
    (artinAct β u).word = artinActWord β u.word := by
  cases β with
  | nil => rfl
  | cons _ _ => rfl

private theorem fgGen_word {n : Nat} (i : Fin n) :
    (fgGen i).word = [(i, true)] := rfl

private theorem artinGenActWord_eq {n : Nat} (s : BraidGen n) (w : List (Letter n)) :
    artinGenActWord s w = reduceWord (substRaw (artinGenWord s) w) := rfl

private theorem artinActWord_reduceWord {n : Nat} :
    ∀ (β : BraidWord n) (w : List (Letter n)),
      artinActWord β (reduceWord w) = artinActWord β w
  | [], w => reduceWord_idem w
  | s :: rest, w => by
    change artinGenActWord s (artinActWord rest (reduceWord w)) =
      artinGenActWord s (artinActWord rest w)
    rw [artinActWord_reduceWord rest w]

private theorem artinActWord_append {n : Nat} :
    ∀ (β₁ β₂ : BraidWord n) (w : List (Letter n)),
      artinActWord (β₁ ++ β₂) w = artinActWord β₁ (artinActWord β₂ w)
  | [], β₂, w => by
    dsimp [List.nil_append, artinActWord]
    cases β₂ with
    | nil => exact (reduceWord_idem w).symm
    | cons _ _ => exact (reduceWord_idem _).symm
  | s :: β₁, β₂, w => by
    change artinGenActWord s (artinActWord (β₁ ++ β₂) w) =
      artinGenActWord s (artinActWord β₁ (artinActWord β₂ w))
    rw [artinActWord_append β₁ β₂ w]

private theorem artinActWord_subst {n : Nat} (β : BraidWord n) :
    ∀ (w : List (Letter n)),
      artinActWord β w = reduceWord (substRaw (fun i => artinActWord β [(i, true)]) w) := by
  induction β with
  | nil =>
    intro w
    have hgen : (fun i : Fin n => artinActWord [] [(i, true)]) = (fun i => [(i, true)]) := rfl
    rw [hgen]
    have hsid : ∀ u : List (Letter n), substRaw (fun i => [(i, true)]) u = u := by
      intro u; induction u with
      | nil => rfl
      | cons a rest ih =>
        rcases a with ⟨i, b⟩
        rw [substRaw_cons]
        cases b with
        | true => rw [if_pos rfl, ih]; rfl
        | false => rw [if_neg Bool.false_ne_true, ih]; rfl
    rw [hsid]
    rfl
  | cons s rest ih =>
    intro w
    dsimp [artinActWord]
    rw [ih w, artinGenActWord_eq, reduceWord_substRaw_reduceWord, reduceWord_substRaw_comp]
    rfl

private theorem evalWord_artinActWord {n : Nat} (G : Grp) (g : Fin n → G.Carrier)
    (β : BraidWord n) (w : List (Letter n)) :
    evalWord G g (artinActWord β w) =
      evalWord G (fun i => evalWord G g (artinActWord β [(i, true)])) w := by
  rw [artinActWord_subst β w, evalWord_reduceWord, evalWord_substRaw]

private theorem artinAct_mul {n : Nat} (β : BraidWord n) (u v : FreeGroup n) :
    artinAct β (fgMul u v) = fgMul (artinAct β u) (artinAct β v) := by
  apply fg_ext
  dsimp [fgMul, mkFreeGroup]
  rw [artinAct_word_eq, artinAct_word_eq, artinAct_word_eq]
  rw [artinActWord_reduceWord, artinActWord_subst β (u.word ++ v.word),
      artinActWord_subst β u.word, artinActWord_subst β v.word,
      substRaw_append, reduceWord_append_left, reduceWord_append]

private theorem artinAct_one {n : Nat} (β : BraidWord n) :
    artinAct β (fgOne n) = fgOne n := by
  apply fg_ext
  rw [artinAct_word_eq, artinActWord_subst]
  rfl

private theorem artinAct_inv {n : Nat} (β : BraidWord n) (u : FreeGroup n) :
    artinAct β (fgInv u) = fgInv (artinAct β u) := by
  apply fg_ext
  dsimp [fgInv, mkFreeGroup]
  rw [artinAct_word_eq, artinAct_word_eq]
  rw [artinActWord_reduceWord, artinActWord_subst β (invWord u.word),
      artinActWord_subst β u.word, substRaw_invWord]
  have hinv_red : ∀ w : List (Letter n),
      reduceWord (invWord w) = reduceWord (invWord (reduceWord w)) := by
    intro w
    have h1 : reduceWord (invWord w ++ (reduceWord w ++ invWord (reduceWord w))) =
        reduceWord (invWord w) := by
      rw [reduceWord_append (invWord w)]
      have h2 := reduceWord_inv_cancel_right (reduceWord w) []
      rw [List.append_nil] at h2
      rw [h2]
      change reduceWord (invWord w ++ []) = reduceWord (invWord w)
      rw [List.append_nil]
    rw [← h1, ← List.append_assoc, reduceWord_append_left (invWord w ++ reduceWord w),
        ← reduceWord_append (invWord w) w]
    have hcancel := reduceWord_inv_cancel_left w []
    rw [List.append_nil] at hcancel
    rw [hcancel]
    rfl
  exact hinv_red _

private theorem artinActWord_eq_of_gens {n : Nat} {β₁ β₂ : BraidWord n}
    (h : ∀ i : Fin n, artinActWord β₁ [(i, true)] = artinActWord β₂ [(i, true)])
    (w : List (Letter n)) : artinActWord β₁ w = artinActWord β₂ w := by
  rw [artinActWord_subst β₁ w, artinActWord_subst β₂ w]
  have hf : (fun i : Fin n => artinActWord β₁ [(i, true)]) =
      (fun i : Fin n => artinActWord β₂ [(i, true)]) := funext h
  rw [hf]

/-- Algebraic helper: cancel `(x, true) :: (x, false)` inside a reduced word. -/
private theorem reduceWord_cancel_tf {n : Nat} (u : List (Letter n)) (x : Fin n)
    (v : List (Letter n)) :
    reduceWord (u ++ (x, true) :: (x, false) :: v) = reduceWord (u ++ v) := by
  rw [reduceWord_append u ((x, true) :: (x, false) :: v)]
  have h := reduceWord_inv_cancel_right [(x, true)] v
  rw [invWord_cons] at h
  change reduceWord ((x, true) :: (x, false) :: v) = reduceWord v at h
  rw [h, ← reduceWord_append u v]

private theorem reduceWord_cancel_ft {n : Nat} (u : List (Letter n)) (x : Fin n)
    (v : List (Letter n)) :
    reduceWord (u ++ (x, false) :: (x, true) :: v) = reduceWord (u ++ v) := by
  rw [reduceWord_append u ((x, false) :: (x, true) :: v)]
  have h := reduceWord_inv_cancel_left [(x, true)] v
  rw [invWord_cons] at h
  change reduceWord ((x, false) :: (x, true) :: v) = reduceWord v at h
  rw [h, ← reduceWord_append u v]

private theorem artinGenActWord_two {n : Nat} (s₁ s₂ : BraidGen n) (k : Fin n) :
    artinActWord [s₁, s₂] [(k, true)] =
      reduceWord (substRaw (artinGenWord s₁) (artinGenWord s₂ k)) := by
  dsimp [artinActWord]
  rw [artinGenActWord_eq, artinGenActWord_eq, reduceWord_substRaw_reduceWord]
  change reduceWord (substRaw (artinGenWord s₁) (substRaw (artinGenWord s₂) [(k, true)])) = _
  rw [substRaw_cons, substRaw_nil, List.append_nil]
  rfl

private theorem artinGenWord_pos_eq {n : Nat} (i : Nat) (hi : i + 1 < n) (k : Fin n) :
    artinGenWord ⟨i, hi, true⟩ k =
      if k.val = i then [(⟨i, Nat.lt_of_succ_lt hi⟩, true), (⟨i + 1, hi⟩, true), (⟨i, Nat.lt_of_succ_lt hi⟩, false)]
      else if k.val = i + 1 then [(⟨i, Nat.lt_of_succ_lt hi⟩, true)]
      else [(k, true)] := rfl

private theorem artinGenWord_neg_eq {n : Nat} (i : Nat) (hi : i + 1 < n) (k : Fin n) :
    artinGenWord ⟨i, hi, false⟩ k =
      if k.val = i then [(⟨i + 1, hi⟩, true)]
      else if k.val = i + 1 then [(⟨i + 1, hi⟩, false), (⟨i, Nat.lt_of_succ_lt hi⟩, true), (⟨i + 1, hi⟩, true)]
      else [(k, true)] := rfl

private theorem artinGen_cancel_pos_neg {n : Nat} (i : Nat) (hi : i + 1 < n) (k : Fin n) :
    artinActWord [⟨i, hi, true⟩, ⟨i, hi, false⟩] [(k, true)] = [(k, true)] := by
  rw [artinGenActWord_two, artinGenWord_neg_eq]
  have hne : ¬ (i + 1 = i) := by omega
  by_cases h0 : k.val = i
  · rw [if_pos h0, substRaw_cons, substRaw_nil, List.append_nil,
        if_pos rfl, artinGenWord_pos_eq, if_neg hne, if_pos rfl]
    have hk : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin n) = k := Fin.ext h0.symm
    rw [hk]; rfl
  · by_cases h1 : k.val = i + 1
    · rw [if_neg h0, if_pos h1, substRaw_cons, substRaw_cons, substRaw_cons, substRaw_nil,
          List.append_nil, if_neg Bool.false_ne_true, if_pos rfl, if_pos rfl,
          artinGenWord_pos_eq, artinGenWord_pos_eq, if_neg hne, if_pos rfl, if_pos rfl]
      change reduceWord ([] ++ (⟨i, Nat.lt_of_succ_lt hi⟩, false) ::
        (⟨i, Nat.lt_of_succ_lt hi⟩, true) :: [(⟨i + 1, hi⟩, true), (⟨i, Nat.lt_of_succ_lt hi⟩, false),
        (⟨i, Nat.lt_of_succ_lt hi⟩, true)]) = [(k, true)]
      rw [reduceWord_cancel_ft [] ⟨i, Nat.lt_of_succ_lt hi⟩]
      change reduceWord ([(⟨i + 1, hi⟩, true)] ++ (⟨i, Nat.lt_of_succ_lt hi⟩, false) ::
        (⟨i, Nat.lt_of_succ_lt hi⟩, true) :: []) = [(k, true)]
      rw [reduceWord_cancel_ft [(⟨i + 1, hi⟩, true)] ⟨i, Nat.lt_of_succ_lt hi⟩]
      have hk : (⟨i + 1, hi⟩ : Fin n) = k := Fin.ext h1.symm
      rw [hk]; rfl
    · rw [if_neg h0, if_neg h1, substRaw_cons, substRaw_nil, List.append_nil,
          if_pos rfl, artinGenWord_pos_eq, if_neg h0, if_neg h1]
      rfl

private theorem artinGen_cancel_neg_pos {n : Nat} (i : Nat) (hi : i + 1 < n) (k : Fin n) :
    artinActWord [⟨i, hi, false⟩, ⟨i, hi, true⟩] [(k, true)] = [(k, true)] := by
  rw [artinGenActWord_two, artinGenWord_pos_eq]
  have hne : ¬ (i + 1 = i) := by omega
  by_cases h0 : k.val = i
  · rw [if_pos h0, substRaw_cons, substRaw_cons, substRaw_cons, substRaw_nil,
        List.append_nil, if_pos rfl, if_pos rfl, if_neg Bool.false_ne_true,
        artinGenWord_neg_eq, artinGenWord_neg_eq, if_pos rfl, if_neg hne, if_pos rfl]
    change reduceWord ([] ++ (⟨i + 1, hi⟩, true) :: (⟨i + 1, hi⟩, false) ::
      [(⟨i, Nat.lt_of_succ_lt hi⟩, true), (⟨i + 1, hi⟩, true), (⟨i + 1, hi⟩, false)]) = [(k, true)]
    rw [reduceWord_cancel_tf [] ⟨i + 1, hi⟩]
    change reduceWord ([(⟨i, Nat.lt_of_succ_lt hi⟩, true)] ++ (⟨i + 1, hi⟩, true) ::
      (⟨i + 1, hi⟩, false) :: []) = [(k, true)]
    rw [reduceWord_cancel_tf [(⟨i, Nat.lt_of_succ_lt hi⟩, true)] ⟨i + 1, hi⟩]
    have hk : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin n) = k := Fin.ext h0.symm
    rw [hk]; rfl
  · by_cases h1 : k.val = i + 1
    · rw [if_neg h0, if_pos h1, substRaw_cons, substRaw_nil, List.append_nil,
          if_pos rfl, artinGenWord_neg_eq, if_pos rfl]
      have hk : (⟨i + 1, hi⟩ : Fin n) = k := Fin.ext h1.symm
      rw [hk]; rfl
    · rw [if_neg h0, if_neg h1, substRaw_cons, substRaw_nil, List.append_nil,
          if_pos rfl, artinGenWord_neg_eq, if_neg h0, if_neg h1]
      rfl

private theorem artinGenWord_fix {n : Nat} (s : BraidGen n) (k : Fin n)
    (h0 : k.val ≠ s.idx) (h1 : k.val ≠ s.idx + 1) :
    artinGenWord s k = [(k, true)] := by
  rcases s with ⟨si, hsi, sb⟩
  cases sb with
  | true => rw [artinGenWord_pos_eq, if_neg h0, if_neg h1]
  | false => rw [artinGenWord_neg_eq, if_neg h0, if_neg h1]

private theorem substRaw_fix_word {n : Nat} (s : BraidGen n) :
    ∀ (w : List (Letter n)),
      (∀ a ∈ w, a.1.val ≠ s.idx ∧ a.1.val ≠ s.idx + 1) →
      substRaw (artinGenWord s) w = w
  | [], _ => rfl
  | (k, b) :: rest, h => by
    rw [substRaw_cons]
    have hk := h (k, b) (List.Mem.head rest)
    have hrest := substRaw_fix_word s rest (fun a ha => h a (List.Mem.tail _ ha))
    rw [hrest, artinGenWord_fix s k hk.1 hk.2]
    cases b <;> rfl

private theorem artinGen_far_comm {n : Nat} (i j : Nat) (hi : i + 1 < n) (hj : j + 1 < n)
    (hfar : i + 2 ≤ j) (b₁ b₂ : Bool) (k : Fin n) :
    artinActWord [⟨i, hi, b₁⟩, ⟨j, hj, b₂⟩] [(k, true)] =
      artinActWord [⟨j, hj, b₂⟩, ⟨i, hi, b₁⟩] [(k, true)] := by
  rw [artinGenActWord_two, artinGenActWord_two]
  let si : BraidGen n := ⟨i, hi, b₁⟩
  let sj : BraidGen n := ⟨j, hj, b₂⟩
  change reduceWord (substRaw (artinGenWord si) (artinGenWord sj k)) =
    reduceWord (substRaw (artinGenWord sj) (artinGenWord si k))
  by_cases hki : k.val = i ∨ k.val = i + 1
  · have hkj0 : k.val ≠ j := by omega
    have hkj1 : k.val ≠ j + 1 := by omega
    rw [artinGenWord_fix sj k hkj0 hkj1, substRaw_cons, substRaw_nil, List.append_nil, if_pos rfl]
    have hfix : substRaw (artinGenWord sj) (artinGenWord si k) = artinGenWord si k := by
      apply substRaw_fix_word sj
      intro a ha
      cases b₁ with
      | true =>
        rw [artinGenWord_pos_eq] at ha
        by_cases h0 : k.val = i
        · rw [if_pos h0] at ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl <;> exact ⟨by dsimp [sj]; omega, by dsimp [sj]; omega⟩
        · rw [if_neg h0, if_pos (by omega)] at ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          subst ha; exact ⟨by dsimp [sj]; omega, by dsimp [sj]; omega⟩
      | false =>
        rw [artinGenWord_neg_eq] at ha
        by_cases h0 : k.val = i
        · rw [if_pos h0] at ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          subst ha; exact ⟨by dsimp [sj]; omega, by dsimp [sj]; omega⟩
        · rw [if_neg h0, if_pos (by omega)] at ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl <;> exact ⟨by dsimp [sj]; omega, by dsimp [sj]; omega⟩
    rw [hfix]
  · have hki0 : k.val ≠ i := fun h => hki (Or.inl h)
    have hki1 : k.val ≠ i + 1 := fun h => hki (Or.inr h)
    rw [artinGenWord_fix si k hki0 hki1, substRaw_cons, substRaw_nil, List.append_nil, if_pos rfl]
    have hfix : substRaw (artinGenWord si) (artinGenWord sj k) = artinGenWord sj k := by
      apply substRaw_fix_word si
      intro a ha
      cases b₂ with
      | true =>
        rw [artinGenWord_pos_eq] at ha
        by_cases h0 : k.val = j
        · rw [if_pos h0] at ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl <;> exact ⟨by dsimp [si]; omega, by dsimp [si]; omega⟩
        · by_cases h1 : k.val = j + 1
          · rw [if_neg h0, if_pos h1] at ha
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            subst ha; exact ⟨by dsimp [si]; omega, by dsimp [si]; omega⟩
          · rw [if_neg h0, if_neg h1] at ha
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            subst ha; exact ⟨hki0, hki1⟩
      | false =>
        rw [artinGenWord_neg_eq] at ha
        by_cases h0 : k.val = j
        · rw [if_pos h0] at ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          subst ha; exact ⟨by dsimp [si]; omega, by dsimp [si]; omega⟩
        · by_cases h1 : k.val = j + 1
          · rw [if_neg h0, if_pos h1] at ha
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl | rfl <;> exact ⟨by dsimp [si]; omega, by dsimp [si]; omega⟩
          · rw [if_neg h0, if_neg h1] at ha
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            subst ha; exact ⟨hki0, hki1⟩
    rw [hfix]

private theorem artinGenActWord_three {n : Nat} (s₁ s₂ s₃ : BraidGen n) (k : Fin n) :
    artinActWord [s₁, s₂, s₃] [(k, true)] =
      reduceWord (substRaw (artinGenWord s₁) (substRaw (artinGenWord s₂) (artinGenWord s₃ k))) := by
  dsimp [artinActWord]
  rw [artinGenActWord_eq, artinGenActWord_eq, artinGenActWord_eq,
      reduceWord_substRaw_reduceWord, reduceWord_substRaw_reduceWord]
  rw [reduceWord_substRaw_comp, reduceWord_substRaw_reduceWord, ← reduceWord_substRaw_comp]
  rw [substRaw_cons, substRaw_nil, List.append_nil, if_pos rfl]

private theorem artinGen_braid_rel {n : Nat} (i : Nat) (hi : i + 2 < n) (k : Fin n) :
    artinActWord
      [⟨i, Nat.lt_of_succ_lt hi, true⟩, ⟨i + 1, hi, true⟩, ⟨i, Nat.lt_of_succ_lt hi, true⟩]
      [(k, true)] =
    artinActWord
      [⟨i + 1, hi, true⟩, ⟨i, Nat.lt_of_succ_lt hi, true⟩, ⟨i + 1, hi, true⟩]
      [(k, true)] := by
  let hi0 : i < n := Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi)
  let hi1 : i + 1 < n := Nat.lt_of_succ_lt hi
  let x0 : Fin n := ⟨i, hi0⟩
  let x1 : Fin n := ⟨i + 1, hi1⟩
  let x2 : Fin n := ⟨i + 2, hi⟩
  let si : BraidGen n := ⟨i, hi1, true⟩
  let sj : BraidGen n := ⟨i + 1, hi, true⟩
  have hsi0 : artinGenWord si x0 = [(x0, true), (x1, true), (x0, false)] := by
    rw [artinGenWord_pos_eq]; dsimp [x0, x1]; rw [if_pos rfl]
  have hsi1 : artinGenWord si x1 = [(x0, true)] := by
    rw [artinGenWord_pos_eq]; dsimp [x0, x1]
    have h : ¬ (i + 1 = i) := by omega
    rw [if_neg h, if_pos rfl]
  have hsi2 : artinGenWord si x2 = [(x2, true)] :=
    artinGenWord_fix si x2 (by dsimp [x2, si]; omega) (by dsimp [x2, si]; omega)
  have hsj0 : artinGenWord sj x0 = [(x0, true)] :=
    artinGenWord_fix sj x0 (by dsimp [x0, sj]; omega) (by dsimp [x0, sj]; omega)
  have hsj1 : artinGenWord sj x1 = [(x1, true), (x2, true), (x1, false)] := by
    rw [artinGenWord_pos_eq]; dsimp [x1, x2]; rw [if_pos rfl]
  have hsj2 : artinGenWord sj x2 = [(x1, true)] := by
    rw [artinGenWord_pos_eq]; dsimp [x1, x2]
    have h : ¬ (i + 2 = i + 1) := by omega
    rw [if_neg h, if_pos rfl]
  change artinActWord [si, sj, si] [(k, true)] = artinActWord [sj, si, sj] [(k, true)]
  rw [artinGenActWord_three, artinGenActWord_three]
  by_cases hk0 : k.val = i
  · have hkx : k = x0 := Fin.ext hk0
    rw [hkx, hsi0, hsj0]
    rw [substRaw_cons, substRaw_cons, substRaw_cons, substRaw_nil, List.append_nil,
        if_pos rfl, if_pos rfl, if_neg Bool.false_ne_true, hsj0, hsj1]
    rw [substRaw_cons, substRaw_nil, List.append_nil, if_pos rfl, hsi0]
    have hinv0 : invWord [(x0, true)] = [(x0, false)] := rfl
    rw [hinv0]
    dsimp only [List.cons_append, List.nil_append]
    rw [substRaw_cons, substRaw_cons, substRaw_cons, substRaw_cons, substRaw_cons, substRaw_nil,
        List.append_nil, if_pos rfl, if_pos rfl, if_pos rfl, if_neg Bool.false_ne_true,
        if_neg Bool.false_ne_true, hsi0, hsi1, hsi2]
    rw [substRaw_cons, substRaw_cons, substRaw_cons, substRaw_nil, List.append_nil,
        if_pos rfl, if_pos rfl, if_neg Bool.false_ne_true, hsj0, hsj1]
    have hinv0' : invWord [(x0, true), (x1, true), (x0, false)] =
        [(x0, true), (x1, false), (x0, false)] := rfl
    rw [hinv0, hinv0']
    change reduceWord ([(x0, true), (x1, true)] ++ (x0, false) :: (x0, true) ::
      [(x2, true), (x0, false), (x0, true), (x1, false), (x0, false)]) =
      reduceWord [(x0, true), (x1, true), (x2, true), (x1, false), (x0, false)]
    rw [reduceWord_cancel_ft [(x0, true), (x1, true)] x0]
    change reduceWord ([(x0, true), (x1, true), (x2, true)] ++ (x0, false) :: (x0, true) ::
      [(x1, false), (x0, false)]) =
      reduceWord [(x0, true), (x1, true), (x2, true), (x1, false), (x0, false)]
    rw [reduceWord_cancel_ft [(x0, true), (x1, true), (x2, true)] x0]
    rfl
  · by_cases hk1 : k.val = i + 1
    · have hkx : k = x1 := Fin.ext hk1
      rw [hkx, hsi1, hsj1]
      rw [substRaw_cons, substRaw_nil, List.append_nil, if_pos rfl, hsj0]
      rw [substRaw_cons, substRaw_nil, List.append_nil, if_pos rfl, hsi0]
      rw [substRaw_cons, substRaw_cons, substRaw_cons, substRaw_nil, List.append_nil,
          if_pos rfl, if_pos rfl, if_neg Bool.false_ne_true, hsi1, hsi2]
      have hinv0 : invWord [(x0, true)] = [(x0, false)] := rfl
      rw [hinv0]
      dsimp only [List.cons_append, List.nil_append]
      rw [substRaw_cons, substRaw_cons, substRaw_cons, substRaw_nil, List.append_nil,
          if_pos rfl, if_pos rfl, if_neg Bool.false_ne_true, hsj0, hsj2, hinv0]
      rfl
    · by_cases hk2 : k.val = i + 2
      · have hkx : k = x2 := Fin.ext hk2
        rw [hkx, hsi2, hsj2]
        rw [substRaw_cons, substRaw_nil, List.append_nil, if_pos rfl, hsj2]
        rw [substRaw_cons, substRaw_nil, List.append_nil, if_pos rfl, hsi1]
        rw [substRaw_cons, substRaw_nil, List.append_nil, if_pos rfl, hsj0]
      · have hfix_i : artinGenWord si k = [(k, true)] :=
          artinGenWord_fix si k hk0 hk1
        have hfix_j : artinGenWord sj k = [(k, true)] :=
          artinGenWord_fix sj k hk1 hk2
        rw [hfix_i, hfix_j]
        rw [substRaw_cons, substRaw_nil, List.append_nil, if_pos rfl, hfix_j]
        rw [substRaw_cons, substRaw_nil, List.append_nil, if_pos rfl, hfix_i]
        rw [substRaw_cons, substRaw_nil, List.append_nil, if_pos rfl, hfix_j]

private theorem artinAct_braidEq {n : Nat} {β₁ β₂ : BraidWord n} (h : BraidEq β₁ β₂) :
    ∀ u : FreeGroup n, artinAct β₁ u = artinAct β₂ u := by
  have hw : ∀ w : List (Letter n), artinActWord β₁ w = artinActWord β₂ w := by
    induction h with
    | refl _ => intro _; rfl
    | symm _ ih => intro w; exact (ih w).symm
    | trans _ _ ih1 ih2 => intro w; exact (ih1 w).trans (ih2 w)
    | congr_append _ _ ih1 ih2 =>
      intro w
      rw [artinActWord_append, artinActWord_append, ih2 w, ih1]
    | cancel_pos_neg i hi =>
      exact artinActWord_eq_of_gens (fun k => artinGen_cancel_pos_neg i hi k)
    | cancel_neg_pos i hi =>
      exact artinActWord_eq_of_gens (fun k => artinGen_cancel_neg_pos i hi k)
    | far_comm i j hi hj hfar b₁ b₂ =>
      exact artinActWord_eq_of_gens (fun k => artinGen_far_comm i j hi hj hfar b₁ b₂ k)
    | braid_rel i hi =>
      exact artinActWord_eq_of_gens (fun k => artinGen_braid_rel i hi k)
  intro u
  apply fg_ext
  rw [artinAct_word_eq, artinAct_word_eq]
  exact hw u.word

private theorem artinAct_inv_right {n : Nat} (β : BraidWord n) (u : FreeGroup n) :
    artinAct β (artinAct (braidWordInv β) u) = u := by
  have hw : ∀ w : List (Letter n), artinActWord (β ++ braidWordInv β) w = reduceWord w := by
    induction β with
    | nil => intro _; rfl
    | cons s rest ih =>
      intro w
      rw [braidWordInv_cons, List.cons_append, ← List.append_assoc]
      change artinActWord ([s] ++ ((rest ++ braidWordInv rest) ++ [s.inv])) w = reduceWord w
      rw [artinActWord_append [s], artinActWord_append (rest ++ braidWordInv rest), ih]
      rw [artinActWord_reduceWord]
      have hcancel : ∀ k : Fin n, artinActWord [s, s.inv] [(k, true)] = artinActWord [] [(k, true)] := by
        rcases s with ⟨i, hi, b⟩
        cases b with
        | true => exact artinGen_cancel_pos_neg i hi
        | false => exact artinGen_cancel_neg_pos i hi
      have hact : artinActWord [s] (artinActWord [s.inv] w) = artinActWord [s, s.inv] w :=
        (artinActWord_append [s] [s.inv] w).symm
      rw [hact]
      exact artinActWord_eq_of_gens hcancel w
  apply fg_ext
  rw [artinAct_word_eq, artinAct_word_eq, ← artinActWord_append, hw]
  exact reduceWord_of_isReduced u.word u.reduced

private theorem braidWordInv_inv {n : Nat} (β : BraidWord n) :
    braidWordInv (braidWordInv β) = β := by
  dsimp [braidWordInv]
  rw [List.map_reverse, List.reverse_reverse, List.map_map]
  induction β with
  | nil => rfl
  | cons s rest ih =>
    rcases s with ⟨i, hi, b⟩
    cases b <;> dsimp [List.map, Function.comp, BraidGen.inv] <;> rw [ih] <;> rfl

private theorem artinAct_inv_left {n : Nat} (β : BraidWord n) (u : FreeGroup n) :
    artinAct (braidWordInv β) (artinAct β u) = u := by
  have h := artinAct_inv_right (braidWordInv β) u
  rw [braidWordInv_inv] at h
  exact h

private theorem artinGen_boundaryLoop {n : Nat} (s : BraidGen n) :
    artinActWord [s] ((List.finRange n).map (fun i => (i, true))) =
      reduceWord ((List.finRange n).map (fun i => (i, true))) := by
  have hpref_fix : ∀ (k : Nat) (hk : k ≤ s.idx) (hkn : k ≤ n),
      substRaw (artinGenWord s)
        ((List.finRange k).map (fun j => ((⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩ : Fin n), true))) =
      (List.finRange k).map (fun j => ((⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩ : Fin n), true)) := by
    intro k; induction k with
    | zero => intro _ _; rfl
    | succ k ihk =>
      intro hk hkn
      have hf : (List.finRange (k + 1)).map
          (fun j => ((⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩ : Fin n), true)) =
          (List.finRange k).map
            (fun j => ((⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hkn)⟩ : Fin n), true)) ++
          [((⟨k, hkn⟩ : Fin n), true)] := by
        rw [List.finRange_succ_last, List.map_append, List.map_map]; rfl
      rw [hf, substRaw_append, ihk (Nat.le_of_succ_le hk) (Nat.le_of_succ_le hkn)]
      have hk1 : k ≠ s.idx := by omega
      have hk2 : k ≠ s.idx + 1 := by omega
      rw [substRaw_cons, substRaw_nil, List.append_nil, if_pos rfl,
          artinGenWord_fix s ⟨k, hkn⟩ hk1 hk2]
  have hpair : reduceWord (substRaw (artinGenWord s)
      [(⟨s.idx, Nat.lt_of_succ_lt s.lt⟩, true), (⟨s.idx + 1, s.lt⟩, true)]) =
      reduceWord [(⟨s.idx, Nat.lt_of_succ_lt s.lt⟩, true), (⟨s.idx + 1, s.lt⟩, true)] := by
    rcases s with ⟨si, hsi, sb⟩
    have hne : ¬ (si + 1 = si) := by omega
    cases sb with
    | true =>
      rw [substRaw_cons, substRaw_cons, substRaw_nil, List.append_nil,
          if_pos rfl, if_pos rfl, artinGenWord_pos_eq, artinGenWord_pos_eq,
          if_pos rfl, if_neg hne, if_pos rfl]
      change reduceWord ([(⟨si, Nat.lt_of_succ_lt hsi⟩, true), (⟨si + 1, hsi⟩, true)] ++
        (⟨si, Nat.lt_of_succ_lt hsi⟩, false) :: (⟨si, Nat.lt_of_succ_lt hsi⟩, true) :: []) = _
      rw [reduceWord_cancel_ft [(⟨si, Nat.lt_of_succ_lt hsi⟩, true), (⟨si + 1, hsi⟩, true)]
        ⟨si, Nat.lt_of_succ_lt hsi⟩]
      rfl
    | false =>
      rw [substRaw_cons, substRaw_cons, substRaw_nil, List.append_nil,
          if_pos rfl, if_pos rfl, artinGenWord_neg_eq, artinGenWord_neg_eq,
          if_pos rfl, if_neg hne, if_pos rfl]
      change reduceWord ([] ++ (⟨si + 1, hsi⟩, true) :: (⟨si + 1, hsi⟩, false) ::
        [(⟨si, Nat.lt_of_succ_lt hsi⟩, true), (⟨si + 1, hsi⟩, true)]) = _
      rw [reduceWord_cancel_tf [] ⟨si + 1, hsi⟩]
      rfl
  have hge : ∀ (d : Nat) (hd : s.idx + 2 + d ≤ n),
      let pref : List (Letter n) :=
        (List.finRange (s.idx + 2 + d)).map
          (fun j => ((⟨j.val, Nat.lt_of_lt_of_le j.isLt hd⟩ : Fin n), true))
      reduceWord (substRaw (artinGenWord s) pref) = reduceWord pref := by
    intro d
    induction d with
    | zero =>
      intro hd
      have hf1 : (List.finRange (s.idx + 2 + 0)).map
          (fun j => ((⟨j.val, Nat.lt_of_lt_of_le j.isLt hd⟩ : Fin n), true)) =
          (List.finRange s.idx).map
            (fun j => ((⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le (Nat.le_of_succ_le hd))⟩ : Fin n), true)) ++
          [(⟨s.idx, Nat.lt_of_succ_lt s.lt⟩, true), (⟨s.idx + 1, s.lt⟩, true)] := by
        change (List.finRange ((s.idx + 1) + 1)).map _ = _
        rw [List.finRange_succ_last, List.map_append, List.map_map,
            List.finRange_succ_last, List.map_append, List.map_map, List.append_assoc]
        rfl
      dsimp only
      rw [hf1, substRaw_append, hpref_fix s.idx (Nat.le_refl _) (by omega),
          reduceWord_append, hpair, ← reduceWord_append]
    | succ d ih =>
      intro hd
      have hf : (List.finRange (s.idx + 2 + (d + 1))).map
          (fun j => ((⟨j.val, Nat.lt_of_lt_of_le j.isLt hd⟩ : Fin n), true)) =
          (List.finRange (s.idx + 2 + d)).map
            (fun j => ((⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hd)⟩ : Fin n), true)) ++
          [((⟨s.idx + 2 + d, hd⟩ : Fin n), true)] := by
        change (List.finRange ((s.idx + 2 + d) + 1)).map _ = _
        rw [List.finRange_succ_last, List.map_append, List.map_map]
        rfl
      dsimp only
      rw [hf, substRaw_append, reduceWord_append_left, ih (Nat.le_of_succ_le hd),
          ← reduceWord_append_left]
      have h1 : s.idx + 2 + d ≠ s.idx := by omega
      have h2 : s.idx + 2 + d ≠ s.idx + 1 := by omega
      rw [substRaw_cons, substRaw_nil, List.append_nil, if_pos rfl,
          artinGenWord_fix s ⟨s.idx + 2 + d, hd⟩ h1 h2]
  have hslt : s.idx + 2 ≤ n := s.lt
  have hd : s.idx + 2 + (n - (s.idx + 2)) = n := by omega
  have hres := hge (n - (s.idx + 2)) (by omega)
  dsimp only at hres
  have hfin_aux : ∀ (m : Nat) (hm : m = n) (hle : m ≤ n),
      (List.finRange m).map (fun j => ((⟨j.val, Nat.lt_of_lt_of_le j.isLt hle⟩ : Fin n), true)) =
        (List.finRange n).map (fun i => (i, true)) := by
    intro m hm hle
    subst hm; rfl
  rw [hfin_aux (s.idx + 2 + (n - (s.idx + 2))) hd (by omega)] at hres
  dsimp [artinActWord]
  rw [artinGenActWord_eq, reduceWord_substRaw_reduceWord]
  exact hres

private theorem artinAct_boundaryLoop {n : Nat} (β : BraidWord n) :
    artinAct β (boundaryLoop n) = boundaryLoop n := by
  apply fg_ext
  rw [artinAct_word_eq]
  dsimp [boundaryLoop, mkFreeGroup]
  rw [artinActWord_reduceWord]
  induction β with
  | nil => rfl
  | cons s rest ih =>
    change artinGenActWord s (artinActWord rest ((List.finRange n).map (fun i => (i, true)))) =
      reduceWord ((List.finRange n).map (fun i => (i, true)))
    rw [ih]
    have h := artinGen_boundaryLoop s
    dsimp [artinActWord] at h
    rw [artinGenActWord_eq, reduceWord_substRaw_reduceWord] at h ⊢
    exact h

/-! ## Section 3: Conjugacy & Markov Stabilization Invariance of Closure Invariants -/

private theorem swapFin_inv {n : Nat} (i : Nat) (hi : i + 1 < n) (k : Fin n) :
    swapFin i hi (swapFin i hi k) = k := by
  dsimp [swapFin]
  by_cases h0 : k.val = i
  · have hne : ¬ (i + 1 = i) := by omega
    rw [if_pos h0, if_neg hne, if_pos rfl]
    exact Fin.ext h0.symm
  · by_cases h1 : k.val = i + 1
    · rw [if_neg h0, if_pos h1, if_pos rfl]
      exact Fin.ext h1.symm
    · rw [if_neg h0, if_neg h1, if_neg h0, if_neg h1]

private theorem braidPerm_append {n : Nat} :
    ∀ (β₁ β₂ : BraidWord n) (k : Fin n),
      braidPerm (β₁ ++ β₂) k = braidPerm β₁ (braidPerm β₂ k)
  | [], _, _ => rfl
  | s :: β₁, β₂, k => by
    change swapFin s.idx s.lt (braidPerm (β₁ ++ β₂) k) =
      swapFin s.idx s.lt (braidPerm β₁ (braidPerm β₂ k))
    rw [braidPerm_append β₁ β₂ k]

private theorem braidPerm_inv_right {n : Nat} :
    ∀ (β : BraidWord n) (k : Fin n),
      braidPerm β (braidPerm (braidWordInv β) k) = k
  | [], _ => rfl
  | s :: rest, k => by
    rw [braidWordInv_cons, braidPerm_append]
    dsimp [braidPerm, BraidGen.inv]
    rw [braidPerm_inv_right rest (swapFin s.idx s.lt k), swapFin_inv]

private theorem braidPerm_inv_left {n : Nat} (β : BraidWord n) (k : Fin n) :
    braidPerm (braidWordInv β) (braidPerm β k) = k := by
  have h := braidPerm_inv_right (braidWordInv β) k
  rw [braidWordInv_inv] at h
  exact h

private theorem iterFun_conj {α : Type} (f g h : α → α)
    (hgh : ∀ x, g (h x) = x) (hhg : ∀ x, h (g x) = x) :
    ∀ (k : Nat) (x : α), iterFun (fun y => g (f (h y))) k x = g (iterFun f k (h x))
  | 0, x => (hgh x).symm
  | k + 1, x => by
    change g (f (h (iterFun (fun y => g (f (h y))) k x))) = g (f (iterFun f k (h x)))
    rw [iterFun_conj f g h hgh hhg k x, hhg]

private theorem isSingleComponent_conj {n : Nat} (β γ : BraidWord n) :
    IsSingleComponent (γ ++ β ++ braidWordInv γ) ↔ IsSingleComponent β := by
  have hperm : braidPerm (γ ++ β ++ braidWordInv γ) =
      fun x => braidPerm γ (braidPerm β (braidPerm (braidWordInv γ) x)) := by
    funext x
    rw [braidPerm_append, braidPerm_append]
  constructor
  · intro h i j
    obtain ⟨k, hk⟩ := h (braidPerm γ i) (braidPerm γ j)
    rw [hperm, iterFun_conj (braidPerm β) (braidPerm γ) (braidPerm (braidWordInv γ))
        (braidPerm_inv_right γ) (braidPerm_inv_left γ), braidPerm_inv_left] at hk
    refine ⟨k, ?_⟩
    have := congrArg (braidPerm (braidWordInv γ)) hk
    rw [braidPerm_inv_left, braidPerm_inv_left] at this
    exact this
  · intro h i j
    obtain ⟨k, hk⟩ := h (braidPerm (braidWordInv γ) i) (braidPerm (braidWordInv γ) j)
    refine ⟨k, ?_⟩
    rw [hperm, iterFun_conj (braidPerm β) (braidPerm γ) (braidPerm (braidWordInv γ))
        (braidPerm_inv_right γ) (braidPerm_inv_left γ), hk, braidPerm_inv_right]

private theorem evalWord_const_artinAct {n : Nat} (G : Grp) (c : G.Carrier) :
    ∀ (β : BraidWord n) (i : Fin n),
      evalWord G (fun _ => c) (artinAct β (fgGen i)).word = c := by
  have hgen : ∀ (s : BraidGen n) (k : Fin n),
      evalWord G (fun _ => c) (artinGenWord s k) = c := by
    intro s k
    rcases s with ⟨si, hsi, sb⟩
    cases sb with
    | true =>
      rw [artinGenWord_pos_eq]
      by_cases h0 : k.val = si
      · rw [if_pos h0]
        dsimp [evalWord, evalLetter]
        rw [G.mul_one, G.mul_inv, G.mul_one]
      · by_cases h1 : k.val = si + 1
        · rw [if_neg h0, if_pos h1]
          dsimp [evalWord, evalLetter]
          exact G.mul_one c
        · rw [if_neg h0, if_neg h1]
          dsimp [evalWord, evalLetter]
          exact G.mul_one c
    | false =>
      rw [artinGenWord_neg_eq]
      by_cases h0 : k.val = si
      · rw [if_pos h0]
        dsimp [evalWord, evalLetter]
        exact G.mul_one c
      · by_cases h1 : k.val = si + 1
        · rw [if_neg h0, if_pos h1]
          dsimp [evalWord, evalLetter]
          rw [G.mul_one, ← G.mul_assoc, G.inv_mul, G.one_mul]
        · rw [if_neg h0, if_neg h1]
          dsimp [evalWord, evalLetter]
          exact G.mul_one c
  intro β
  induction β with
  | nil =>
    intro i
    rw [artinAct_word_eq]
    dsimp [fgGen, artinActWord, reduceWord, reduceStep, evalWord, evalLetter]
    exact G.mul_one c
  | cons s rest ih =>
    intro i
    rw [artinAct_word_eq]
    dsimp [fgGen, artinActWord]
    rw [artinGenActWord_eq, evalWord_reduceWord, evalWord_substRaw]
    have hf : (fun k : Fin n => evalWord G (fun _ => c) (artinGenWord s k)) = (fun _ => c) :=
      funext (hgen s)
    rw [hf]
    have hprev := ih i
    rw [artinAct_word_eq] at hprev
    exact hprev

private def closureHom_conj_transport {n : Nat} (β γ : BraidWord n) (G : Grp)
    (h : ClosureHom β G) : ClosureHom (γ ++ β ++ braidWordInv γ) G where
  val := fun i => evalWord G h.val (artinAct (braidWordInv γ) (fgGen i)).word
  rel := fun i => by
    rw [artinAct_word_eq]
    have hfun : (fun k => evalWord G h.val (artinAct (braidWordInv γ) (fgGen k)).word) =
        (fun k => evalWord G h.val (artinActWord (braidWordInv γ) [(k, true)])) := by
      funext k; rw [artinAct_word_eq]; rfl
    rw [hfun, ← evalWord_artinActWord, ← artinActWord_append]
    have hcancel : artinActWord (braidWordInv γ ++ (γ ++ β ++ braidWordInv γ)) [(i, true)] =
        artinActWord (β ++ braidWordInv γ) [(i, true)] := by
      rw [artinActWord_append (braidWordInv γ) (γ ++ β ++ braidWordInv γ),
          List.append_assoc γ β (braidWordInv γ),
          artinActWord_append γ (β ++ braidWordInv γ)]
      have hinv := congrArg FreeGroup.word (artinAct_inv_left γ (artinAct (β ++ braidWordInv γ) (fgGen i)))
      rw [artinAct_word_eq, artinAct_word_eq, artinAct_word_eq] at hinv
      exact hinv
    dsimp [fgGen]
    rw [hcancel, artinActWord_append, evalWord_artinActWord]
    have hrel : (fun k => evalWord G h.val (artinActWord β [(k, true)])) = h.val := by
      funext k
      have hk := h.rel k
      rw [artinAct_word_eq] at hk
      exact hk
    rw [hrel, artinAct_word_eq]

private theorem isCyclicClosureGroup_conj {n : Nat} (β γ : BraidWord n) :
    IsCyclicClosureGroup (γ ++ β ++ braidWordInv γ) ↔ IsCyclicClosureGroup β := by
  constructor
  · intro ⟨_, hc⟩
    refine ⟨fun G c i => evalWord_const_artinAct G c β i, ?_⟩
    intro G h i j
    let h' := closureHom_conj_transport β γ G h
    have hconst : ∀ k : Fin n, h'.val k = h'.val i := fun k => hc G h' k i
    have hrec : ∀ k : Fin n, evalWord G h'.val (artinAct γ (fgGen k)).word = h.val k := by
      intro k
      rw [artinAct_word_eq]
      have hfun : h'.val = (fun r => evalWord G h.val (artinActWord (braidWordInv γ) [(r, true)])) := by
        funext r; dsimp [h', closureHom_conj_transport]; rw [artinAct_word_eq]; rfl
      rw [hfun, ← evalWord_artinActWord, ← artinActWord_append]
      have hinv := congrArg FreeGroup.word (artinAct_inv_left γ (fgGen k))
      rw [artinAct_word_eq, artinAct_word_eq, ← artinActWord_append] at hinv
      rw [hinv]
      dsimp [fgGen, evalWord, evalLetter]
      exact G.mul_one _
    have hi : h.val i = h'.val i := by
      rw [← hrec i]
      have hf : h'.val = (fun _ => h'.val i) := funext hconst
      rw [hf]
      exact evalWord_const_artinAct G (h'.val i) γ i
    have hj : h.val j = h'.val i := by
      rw [← hrec j]
      have hf : h'.val = (fun _ => h'.val i) := funext hconst
      rw [hf]
      exact evalWord_const_artinAct G (h'.val i) γ j
    exact hi.trans hj.symm
  · intro ⟨_, hc⟩
    refine ⟨fun G c i => evalWord_const_artinAct G c _ i, ?_⟩
    intro G h i j
    let hback : ClosureHom (braidWordInv γ ++ (γ ++ β ++ braidWordInv γ) ++ braidWordInv (braidWordInv γ)) G :=
      closureHom_conj_transport (γ ++ β ++ braidWordInv γ) (braidWordInv γ) G h
    let hbeta : ClosureHom β G :=
      { val := hback.val
        rel := fun k => by
          have hk := hback.rel k
          rw [artinAct_word_eq] at hk ⊢
          have hsimp : artinActWord
              (braidWordInv γ ++ (γ ++ β ++ braidWordInv γ) ++ braidWordInv (braidWordInv γ))
              [(k, true)] = artinActWord β [(k, true)] := by
            rw [braidWordInv_inv]
            rw [artinActWord_append (braidWordInv γ ++ (γ ++ β ++ braidWordInv γ)) γ,
                artinActWord_append (braidWordInv γ) (γ ++ β ++ braidWordInv γ),
                artinActWord_append (γ ++ β) (braidWordInv γ),
                artinActWord_append γ β]
            have h1 := congrArg FreeGroup.word (artinAct_inv_left γ (fgGen k))
            rw [artinAct_word_eq, artinAct_word_eq] at h1
            dsimp [fgGen] at h1
            rw [h1]
            have h2 := congrArg FreeGroup.word (artinAct_inv_left γ (artinAct β (fgGen k)))
            rw [artinAct_word_eq, artinAct_word_eq, artinAct_word_eq] at h2
            exact h2
          dsimp [fgGen] at hk ⊢
          rw [hsimp] at hk
          exact hk }
    have hconst : ∀ k : Fin n, hback.val k = hback.val i := fun k => hc G hbeta k i
    have hrec : ∀ k : Fin n, evalWord G hback.val (artinAct (braidWordInv γ) (fgGen k)).word = h.val k := by
      intro k
      rw [artinAct_word_eq]
      have hfun : hback.val = (fun r => evalWord G h.val (artinActWord γ [(r, true)])) := by
        funext r; dsimp [hback, closureHom_conj_transport]
        rw [braidWordInv_inv, artinAct_word_eq]; rfl
      rw [hfun, ← evalWord_artinActWord, ← artinActWord_append]
      have hinv := congrArg FreeGroup.word (artinAct_inv_right γ (fgGen k))
      rw [artinAct_word_eq, artinAct_word_eq, ← artinActWord_append] at hinv
      rw [hinv]
      dsimp [fgGen, evalWord, evalLetter]
      exact G.mul_one _
    have hi : h.val i = hback.val i := by
      rw [← hrec i]
      have hf : hback.val = (fun _ => hback.val i) := funext hconst
      rw [hf]
      exact evalWord_const_artinAct G (hback.val i) (braidWordInv γ) i
    have hj : h.val j = hback.val i := by
      rw [← hrec j]
      have hf : hback.val = (fun _ => hback.val i) := funext hconst
      rw [hf]
      exact evalWord_const_artinAct G (hback.val i) (braidWordInv γ) j
    exact hi.trans hj.symm

private theorem braidPerm_embed_castSucc {n : Nat} :
    ∀ (β : BraidWord n) (i : Fin n),
      braidPerm (embedBraid β) i.castSucc = (braidPerm β i).castSucc
  | [], _ => rfl
  | s :: rest, i => by
    change swapFin s.idx (Nat.lt_succ_of_lt s.lt) (braidPerm (embedBraid rest) i.castSucc) =
      (swapFin s.idx s.lt (braidPerm rest i)).castSucc
    rw [braidPerm_embed_castSucc rest i]
    dsimp [swapFin, Fin.castSucc]
    by_cases h0 : (braidPerm rest i).val = s.idx
    · rw [if_pos h0, if_pos h0]; exact Fin.ext rfl
    · by_cases h1 : (braidPerm rest i).val = s.idx + 1
      · rw [if_neg h0, if_pos h1, if_neg h0, if_pos h1]; exact Fin.ext rfl
      · rw [if_neg h0, if_neg h1, if_neg h0, if_neg h1]

private theorem braidPerm_embed_last {n : Nat} :
    ∀ (β : BraidWord n),
      braidPerm (embedBraid β) (Fin.last n) = Fin.last n
  | [] => rfl
  | s :: rest => by
    change swapFin s.idx (Nat.lt_succ_of_lt s.lt) (braidPerm (embedBraid rest) (Fin.last n)) =
      Fin.last n
    rw [braidPerm_embed_last rest]
    dsimp [swapFin, Fin.last]
    have h0 : ¬ (n = s.idx) := by have := s.lt; omega
    have h1 : ¬ (n = s.idx + 1) := by have := s.lt; omega
    rw [if_neg h0, if_neg h1]

private theorem isSingleComponent_markovStab {n : Nat} (pos : Bool) (β : BraidWord (n + 1)) :
    IsSingleComponent (markovStab pos β) ↔ IsSingleComponent β := by
  let penult : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  let last : Fin (n + 2) := Fin.last (n + 1)
  have hF_last : braidPerm (markovStab pos β) last = (braidPerm β penult).castSucc := by
    dsimp [markovStab]
    rw [braidPerm_append]
    have hsw : braidPerm [⟨n, Nat.lt_succ_self (n + 1), pos⟩] last = penult.castSucc := by
      change swapFin n (Nat.lt_succ_self (n + 1)) last = penult.castSucc
      dsimp [swapFin, last, Fin.last, penult, Fin.castSucc]
      have h0 : ¬ (n + 1 = n) := by omega
      rw [if_neg h0, if_pos rfl]
    rw [hsw, braidPerm_embed_castSucc]
  have hF_penult : braidPerm (markovStab pos β) penult.castSucc = last := by
    dsimp [markovStab]
    rw [braidPerm_append]
    have hsw : braidPerm [⟨n, Nat.lt_succ_self (n + 1), pos⟩] penult.castSucc = last := by
      change swapFin n (Nat.lt_succ_self (n + 1)) penult.castSucc = last
      dsimp [swapFin, last, Fin.last, penult, Fin.castSucc]
      rw [if_pos rfl]
    rw [hsw, braidPerm_embed_last]
  have hF_other : ∀ (x : Fin (n + 1)), x ≠ penult →
      braidPerm (markovStab pos β) x.castSucc = (braidPerm β x).castSucc := by
    intro x hx
    dsimp [markovStab]
    rw [braidPerm_append]
    have hsw : braidPerm [⟨n, Nat.lt_succ_self (n + 1), pos⟩] x.castSucc = x.castSucc := by
      change swapFin n (Nat.lt_succ_self (n + 1)) x.castSucc = x.castSucc
      dsimp [swapFin, Fin.castSucc]
      have h0 : ¬ (x.val = n) := fun h => hx (Fin.ext h)
      have h1 : ¬ (x.val = n + 1) := by have := x.isLt; omega
      rw [if_neg h0, if_neg h1]
    rw [hsw, braidPerm_embed_castSucc]
  constructor
  · intro h i j
    have hsim : ∀ (k : Nat) (x : Fin (n + 1)),
        (∀ y : Fin (n + 1), iterFun (braidPerm (markovStab pos β)) k x.castSucc = y.castSucc →
          ∃ m : Nat, iterFun (braidPerm β) m x = y) ∧
        (iterFun (braidPerm (markovStab pos β)) k x.castSucc = last →
          ∃ m : Nat, iterFun (braidPerm β) m x = penult) := by
      intro k
      induction k with
      | zero =>
        intro x
        constructor
        · intro y hy
          have hv := congrArg Fin.val hy
          dsimp [iterFun, Fin.castSucc] at hv
          exact ⟨0, Fin.ext hv⟩
        · intro hl
          have hv := congrArg Fin.val hl
          dsimp [iterFun, Fin.castSucc, last, Fin.last] at hv
          omega
      | succ k ih =>
        intro x
        cases hprev : iterFun (braidPerm (markovStab pos β)) k x.castSucc with
        | mk v hv =>
          by_cases hvl : v = n + 1
          · have hlast : (⟨v, hv⟩ : Fin (n + 2)) = last := Fin.ext hvl
            rw [hlast] at hprev
            obtain ⟨m, hm⟩ := (ih x).2 hprev
            have hnext : iterFun (braidPerm (markovStab pos β)) (k + 1) x.castSucc =
                (braidPerm β penult).castSucc := by
              dsimp [iterFun]; rw [hprev, hF_last]
            constructor
            · intro y hy
              rw [hnext] at hy
              have hv2 := congrArg Fin.val hy
              dsimp [Fin.castSucc] at hv2
              exact ⟨m + 1, by dsimp [iterFun]; rw [hm]; exact Fin.ext hv2⟩
            · intro hl
              rw [hnext] at hl
              have hv2 := congrArg Fin.val hl
              dsimp [Fin.castSucc, last, Fin.last] at hv2
              omega
          · let y0 : Fin (n + 1) := ⟨v, by omega⟩
            have hy0 : (⟨v, hv⟩ : Fin (n + 2)) = y0.castSucc := rfl
            rw [hy0] at hprev
            obtain ⟨m, hm⟩ := (ih x).1 y0 hprev
            by_cases hyp : y0 = penult
            · rw [hyp] at hprev hm
              have hnext : iterFun (braidPerm (markovStab pos β)) (k + 1) x.castSucc = last := by
                dsimp [iterFun]; rw [hprev, hF_penult]
              constructor
              · intro y hy
                rw [hnext] at hy
                have hv2 := congrArg Fin.val hy
                dsimp [Fin.castSucc, last, Fin.last] at hv2
                omega
              · intro _
                exact ⟨m, hm⟩
            · have hnext : iterFun (braidPerm (markovStab pos β)) (k + 1) x.castSucc =
                  (braidPerm β y0).castSucc := by
                dsimp [iterFun]; rw [hprev, hF_other y0 hyp]
              constructor
              · intro y hy
                rw [hnext] at hy
                have hv2 := congrArg Fin.val hy
                dsimp [Fin.castSucc] at hv2
                exact ⟨m + 1, by dsimp [iterFun]; rw [hm]; exact Fin.ext hv2⟩
              · intro hl
                rw [hnext] at hl
                have hv2 := congrArg Fin.val hl
                dsimp [Fin.castSucc, last, Fin.last] at hv2
                omega
    obtain ⟨k, hk⟩ := h i.castSucc j.castSucc
    exact (hsim k i).1 j hk
  · intro h
    have hlift : ∀ (m : Nat) (x : Fin (n + 1)),
        ∃ k : Nat, iterFun (braidPerm (markovStab pos β)) k x.castSucc =
          (iterFun (braidPerm β) m x).castSucc := by
      intro m
      induction m with
      | zero => intro x; exact ⟨0, rfl⟩
      | succ m ih =>
        intro x
        obtain ⟨k, hk⟩ := ih x
        by_cases hyp : iterFun (braidPerm β) m x = penult
        · refine ⟨k + 2, ?_⟩
          dsimp [iterFun]
          rw [hk, hyp, hF_penult, hF_last]
        · refine ⟨k + 1, ?_⟩
          dsimp [iterFun]
          rw [hk, hF_other _ hyp]
    have hreach_from_cast : ∀ (x : Fin (n + 1)) (j : Fin (n + 2)),
        ∃ k : Nat, iterFun (braidPerm (markovStab pos β)) k x.castSucc = j := by
      intro x j
      by_cases hjl : j = last
      · rw [hjl]
        obtain ⟨m, hm⟩ := h x penult
        obtain ⟨k, hk⟩ := hlift m x
        refine ⟨k + 1, ?_⟩
        dsimp [iterFun]; rw [hk, hm, hF_penult]
      · have hjlt : j.val < n + 1 := by
          have := j.isLt
          have hne : j.val ≠ n + 1 := fun hv => hjl (Fin.ext hv)
          omega
        let j' : Fin (n + 1) := ⟨j.val, hjlt⟩
        have hjEq : j'.castSucc = j := Fin.ext rfl
        obtain ⟨m, hm⟩ := h x j'
        obtain ⟨k, hk⟩ := hlift m x
        exact ⟨k, by rw [hk, hm, hjEq]⟩
    intro i j
    by_cases hil : i = last
    · rw [hil]
      obtain ⟨k, hk⟩ := hreach_from_cast (braidPerm β penult) j
      refine ⟨k + 1, ?_⟩
      have hshift : ∀ (r : Nat) (f : Fin (n + 2) → Fin (n + 2)) (a : Fin (n + 2)),
          iterFun f (r + 1) a = iterFun f r (f a) := by
        intro r f a; induction r with
        | zero => rfl
        | succ r ihr =>
          change f (iterFun f (r + 1) a) = f (iterFun f r (f a))
          rw [ihr]
      rw [hshift, hF_last, hk]
    · have hilt : i.val < n + 1 := by
        have := i.isLt
        have hne : i.val ≠ n + 1 := fun hv => hil (Fin.ext hv)
        omega
      let i' : Fin (n + 1) := ⟨i.val, hilt⟩
      have hiEq : i'.castSucc = i := Fin.ext rfl
      rw [← hiEq]
      exact hreach_from_cast i' j

private theorem evalWord_embedBraid_castSucc {n : Nat} (G : Grp) :
    ∀ (β : BraidWord n) (g : Fin (n + 1) → G.Carrier) (i : Fin n),
      evalWord G g (artinActWord (embedBraid β) [(i.castSucc, true)]) =
        evalWord G (fun k => g k.castSucc) (artinActWord β [(i, true)])
  | [], _, _ => rfl
  | s :: rest, g, i => by
    change evalWord G g (artinGenActWord ⟨s.idx, Nat.lt_succ_of_lt s.lt, s.pos⟩
        (artinActWord (embedBraid rest) [(i.castSucc, true)])) =
      evalWord G (fun k => g k.castSucc) (artinGenActWord s (artinActWord rest [(i, true)]))
    rw [artinGenActWord_eq, artinGenActWord_eq, evalWord_reduceWord, evalWord_reduceWord,
        evalWord_substRaw, evalWord_substRaw]
    have hgen : ∀ (k : Fin n),
        evalWord G g (artinGenWord ⟨s.idx, Nat.lt_succ_of_lt s.lt, s.pos⟩ k.castSucc) =
          evalWord G (fun r => g r.castSucc) (artinGenWord s k) := by
      intro k
      rcases s with ⟨si, hsi, sb⟩
      cases sb with
      | true =>
        rw [artinGenWord_pos_eq, artinGenWord_pos_eq]
        dsimp [Fin.castSucc]
        by_cases h0 : k.val = si
        · rw [if_pos h0, if_pos h0]; rfl
        · by_cases h1 : k.val = si + 1
          · rw [if_neg h0, if_pos h1, if_neg h0, if_pos h1]; rfl
          · rw [if_neg h0, if_neg h1, if_neg h0, if_neg h1]; rfl
      | false =>
        rw [artinGenWord_neg_eq, artinGenWord_neg_eq]
        dsimp [Fin.castSucc]
        by_cases h0 : k.val = si
        · rw [if_pos h0, if_pos h0]; rfl
        · by_cases h1 : k.val = si + 1
          · rw [if_neg h0, if_pos h1, if_neg h0, if_pos h1]; rfl
          · rw [if_neg h0, if_neg h1, if_neg h0, if_neg h1]; rfl
    have hf : (fun r : Fin n =>
          evalWord G g (artinGenWord ⟨s.idx, Nat.lt_succ_of_lt s.lt, s.pos⟩ r.castSucc)) =
        (fun r => evalWord G (fun k => g k.castSucc) (artinGenWord s r)) := funext hgen
    rw [← hf]
    exact evalWord_embedBraid_castSucc G rest
      (fun k => evalWord G g (artinGenWord ⟨s.idx, Nat.lt_succ_of_lt s.lt, s.pos⟩ k)) i

private theorem evalWord_embedBraid_last {n : Nat} (G : Grp) :
    ∀ (β : BraidWord n) (g : Fin (n + 1) → G.Carrier),
      evalWord G g (artinActWord (embedBraid β) [(Fin.last n, true)]) = g (Fin.last n)
  | [], g => by
    dsimp [embedBraid, artinActWord, reduceWord, reduceStep, evalWord, evalLetter]
    exact G.mul_one _
  | s :: rest, g => by
    change evalWord G g (artinGenActWord ⟨s.idx, Nat.lt_succ_of_lt s.lt, s.pos⟩
        (artinActWord (embedBraid rest) [(Fin.last n, true)])) = g (Fin.last n)
    rw [artinGenActWord_eq, evalWord_reduceWord, evalWord_substRaw]
    have hih := evalWord_embedBraid_last G rest
      (fun k => evalWord G g (artinGenWord ⟨s.idx, Nat.lt_succ_of_lt s.lt, s.pos⟩ k))
    rw [hih]
    have h0 : (Fin.last n).val ≠ s.idx := by dsimp [Fin.last]; have := s.lt; omega
    have h1 : (Fin.last n).val ≠ s.idx + 1 := by dsimp [Fin.last]; have := s.lt; omega
    rw [artinGenWord_fix ⟨s.idx, Nat.lt_succ_of_lt s.lt, s.pos⟩ (Fin.last n) h0 h1]
    dsimp [evalWord, evalLetter]
    exact G.mul_one _

private theorem isCyclicClosureGroup_markovStab {n : Nat} (pos : Bool) (β : BraidWord (n + 1)) :
    IsCyclicClosureGroup (markovStab pos β) ↔ IsCyclicClosureGroup β := by
  let penult : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  let last : Fin (n + 2) := Fin.last (n + 1)
  have hrel_eval : ∀ (G : Grp) (v : Fin (n + 2) → G.Carrier),
      (∀ i : Fin (n + 2), evalWord G v (artinAct (markovStab pos β) (fgGen i)).word = v i) ↔
      (v last = v penult.castSucc ∧
        ∀ i : Fin (n + 1), evalWord G (fun k => v k.castSucc) (artinAct β (fgGen i)).word = v i.castSucc) := by
    intro G v
    have hact : ∀ i : Fin (n + 2),
        evalWord G v (artinAct (markovStab pos β) (fgGen i)).word =
          evalWord G (fun k => evalWord G v (artinActWord (embedBraid β) [(k, true)]))
            (artinGenWord ⟨n, Nat.lt_succ_self (n + 1), pos⟩ i) := by
      intro i
      rw [artinAct_word_eq]
      dsimp [markovStab, fgGen]
      rw [artinActWord_append, evalWord_artinActWord]
      change evalWord G _ (artinGenActWord ⟨n, Nat.lt_succ_self (n + 1), pos⟩ [(i, true)]) = _
      rw [artinGenActWord_eq, evalWord_reduceWord, substRaw_cons, substRaw_nil,
          List.append_nil, if_pos rfl]
    have hE_last : evalWord G v (artinActWord (embedBraid β) [(last, true)]) = v last :=
      evalWord_embedBraid_last G β v
    have hE_cast : ∀ i : Fin (n + 1),
        evalWord G v (artinActWord (embedBraid β) [(i.castSucc, true)]) =
          evalWord G (fun k => v k.castSucc) (artinAct β (fgGen i)).word := by
      intro i
      rw [artinAct_word_eq]
      exact evalWord_embedBraid_castSucc G β v i
    have hne : ¬ (n + 1 = n) := by omega
    have hEqP : (⟨n, Nat.lt_of_succ_lt (Nat.lt_succ_self (n + 1))⟩ : Fin (n + 2)) =
        penult.castSucc := rfl
    have hEqL : (⟨n + 1, Nat.lt_succ_self (n + 1)⟩ : Fin (n + 2)) = last := rfl
    have hvalL : last.val = n + 1 := rfl
    have hvalP : penult.castSucc.val = n := rfl
    constructor
    · intro h
      have hlast_eq : v last = v penult.castSucc := by
        cases pos with
        | true =>
          have hL := h last
          have hP := h penult.castSucc
          rw [hact, artinGenWord_pos_eq, hvalL, if_neg hne, if_pos rfl] at hL
          rw [hact, artinGenWord_pos_eq, hvalP, if_pos rfl] at hP
          dsimp [evalWord, evalLetter] at hL hP
          rw [G.mul_one] at hL hP
          rw [hEqP] at hL hP
          rw [hEqL, hE_last] at hP
          rw [hL, G.mul_inv, G.mul_one] at hP
          exact hP
        | false =>
          have hP := h penult.castSucc
          rw [hact, artinGenWord_neg_eq, hvalP, if_pos rfl] at hP
          dsimp [evalWord, evalLetter] at hP
          rw [G.mul_one, hEqL, hE_last] at hP
          exact hP
      refine ⟨hlast_eq, ?_⟩
      intro i
      by_cases hip : i = penult
      · rw [hip]
        cases pos with
        | true =>
          have hL := h last
          rw [hact, artinGenWord_pos_eq, hvalL, if_neg hne, if_pos rfl] at hL
          dsimp [evalWord, evalLetter] at hL
          rw [G.mul_one, hEqP, hE_cast penult, hlast_eq] at hL
          exact hL
        | false =>
          have hL := h last
          rw [hact, artinGenWord_neg_eq, hvalL, if_neg hne, if_pos rfl] at hL
          dsimp [evalWord, evalLetter] at hL
          rw [G.mul_one, hEqP, hEqL, hE_last, hE_cast penult] at hL
          have hmul := congrArg (fun t => G.mul (v last) (G.mul t (G.inv (v last)))) hL
          rw [G.mul_inv, G.mul_one] at hmul
          rw [← G.mul_assoc (v last), ← G.mul_assoc (v last), G.mul_inv, G.one_mul,
              G.mul_assoc, G.mul_inv, G.mul_one] at hmul
          rw [hlast_eq] at hmul
          exact hmul
      · have hi := h i.castSucc
        rw [hact] at hi
        have h0 : i.castSucc.val ≠ n := fun he => hip (Fin.ext he)
        have h1 : i.castSucc.val ≠ n + 1 := by dsimp [Fin.castSucc]; have := i.isLt; omega
        rw [artinGenWord_fix ⟨n, Nat.lt_succ_self (n + 1), pos⟩ i.castSucc h0 h1] at hi
        dsimp [evalWord, evalLetter] at hi
        rw [G.mul_one, hE_cast i] at hi
        exact hi
    · intro ⟨hlast_eq, hbeta⟩ i
      rw [hact]
      by_cases hil : i = last
      · rw [hil]
        cases pos with
        | true =>
          rw [artinGenWord_pos_eq, hvalL, if_neg hne, if_pos rfl]
          dsimp [evalWord, evalLetter]
          rw [G.mul_one, hEqP, hE_cast penult, hbeta penult, hlast_eq]
        | false =>
          rw [artinGenWord_neg_eq, hvalL, if_neg hne, if_pos rfl]
          dsimp [evalWord, evalLetter]
          rw [G.mul_one, hEqP, hEqL, hE_last, hE_cast penult, hbeta penult, ← hlast_eq,
              ← G.mul_assoc, G.inv_mul, G.one_mul]
      · have hilt : i.val < n + 1 := by
          have := i.isLt; have hne' : i.val ≠ n + 1 := fun hv => hil (Fin.ext hv); omega
        let i' : Fin (n + 1) := ⟨i.val, hilt⟩
        have hiEq : i'.castSucc = i := Fin.ext rfl
        rw [← hiEq]
        by_cases hip : i' = penult
        · rw [hip]
          cases pos with
          | true =>
            rw [artinGenWord_pos_eq, hvalP, if_pos rfl]
            dsimp [evalWord, evalLetter]
            rw [G.mul_one, hEqP, hEqL, hE_last, hE_cast penult, hbeta penult, hlast_eq,
                G.mul_inv, G.mul_one]
          | false =>
            rw [artinGenWord_neg_eq, hvalP, if_pos rfl]
            dsimp [evalWord, evalLetter]
            rw [G.mul_one, hEqL, hE_last, hlast_eq]
        · have h0 : i'.castSucc.val ≠ n := fun he => hip (Fin.ext he)
          have h1 : i'.castSucc.val ≠ n + 1 := by dsimp [Fin.castSucc]; have := i'.isLt; omega
          rw [artinGenWord_fix ⟨n, Nat.lt_succ_self (n + 1), pos⟩ i'.castSucc h0 h1]
          dsimp [evalWord, evalLetter]
          rw [G.mul_one, hE_cast i', hbeta i']
  constructor
  · intro ⟨_, hc⟩
    refine ⟨fun G c i => evalWord_const_artinAct G c β i, ?_⟩
    intro G h i j
    let v : Fin (n + 2) → G.Carrier := fun k =>
      if hk : k.val < n + 1 then h.val ⟨k.val, hk⟩ else h.val penult
    have hv_cast : ∀ k : Fin (n + 1), v k.castSucc = h.val k := by
      intro k
      change (if hk : k.val < n + 1 then h.val ⟨k.val, hk⟩ else h.val penult) = h.val k
      rw [dif_pos k.isLt]
    have hv_last : v last = v penult.castSucc := by
      rw [hv_cast penult]
      change (if hk : n + 1 < n + 1 then h.val ⟨n + 1, hk⟩ else h.val penult) = h.val penult
      rw [dif_neg (Nat.lt_irrefl _)]
    have hrel : ∀ k : Fin (n + 2), evalWord G v (artinAct (markovStab pos β) (fgGen k)).word = v k :=
      (hrel_eval G v).mpr ⟨hv_last, fun k => by
        have hf : (fun r : Fin (n + 1) => v r.castSucc) = h.val := funext hv_cast
        rw [hf, hv_cast]; exact h.rel k⟩
    have hconst := hc G ⟨v, hrel⟩ i.castSucc j.castSucc
    dsimp only at hconst
    rw [hv_cast, hv_cast] at hconst
    exact hconst
  · intro ⟨_, hc⟩
    refine ⟨fun G c i => evalWord_const_artinAct G c _ i, ?_⟩
    intro G h i j
    obtain ⟨hlast_eq, hbeta⟩ := (hrel_eval G h.val).mp h.rel
    have hsub : ∀ a b : Fin (n + 1), h.val a.castSucc = h.val b.castSucc :=
      fun a b => hc G ⟨fun k => h.val k.castSucc, hbeta⟩ a b
    have hto0 : ∀ k : Fin (n + 2), h.val k = h.val penult.castSucc := by
      intro k
      by_cases hkl : k = last
      · rw [hkl, hlast_eq]
      · have hklt : k.val < n + 1 := by
          have := k.isLt; have hne' : k.val ≠ n + 1 := fun hv => hkl (Fin.ext hv); omega
        let k' : Fin (n + 1) := ⟨k.val, hklt⟩
        have hkEq : k'.castSucc = k := Fin.ext rfl
        rw [← hkEq]
        exact hsub k' penult
    exact (hto0 i).trans (hto0 j).symm

/-! ## Section 4: Dihedral Groups `D_m` and Complete `B₂` Characterization -/

private theorem mod_sub_add_mod {m a b c : Nat} (_ha : a < m) (_hb : b < m) (_hc : c < m) :
    ((a + m - b) % m + c) % m = (a + m - b + c) % m := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem mod_add_sub_mod {m a b c : Nat} (_ha : a < m) (_hb : b < m) (hc : c < m) :
    ((a + b) % m + m - c) % m = (a + b + m - c) % m := by
  have h1 : (a + b) % m + m - c = (a + b) % m + (m - c) := by omega
  have h2 : a + b + m - c = (a + b) + (m - c) := by omega
  rw [h1, h2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem mod_sub_sub_mod {m a b c : Nat} (_ha : a < m) (_hb : b < m) (hc : c < m) :
    ((a + m - b) % m + m - c) % m = (a + m - b + (m - c)) % m := by
  have h1 : (a + m - b) % m + m - c = (a + m - b) % m + (m - c) := by omega
  rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem mod_add_sub_rhs {m a b c : Nat} (_ha : a < m) (_hb : b < m) (_hc : c < m) :
    (a + (b + m - c) % m) % m = (a + (b + m - c)) % m := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem mod_sub_rhs {m a b c : Nat} (_ha : a < m) (hb : b < m) (hc : c < m) :
    (a + m - (b + c) % m) % m = (a + m + m - b - c) % m := by
  by_cases hlt : b + c < m
  · rw [Nat.mod_eq_of_lt hlt]
    have heq : a + m + m - b - c = (a + m - (b + c)) + m := by omega
    rw [heq, Nat.add_mod_right]
  · have hq : (b + c) % m = b + c - m := by
      have hsub : b + c = (b + c - m) + m := by omega
      have hmod : (b + c) % m = ((b + c - m) + m) % m := congrArg (· % m) hsub
      rw [hmod, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hq]
    congr 1; omega

private theorem mod_sub_rhs_sub {m a b c : Nat} (ha : a < m) (hb : b < m) (hc : c < m) :
    (a + m - (b + m - c) % m) % m = (a + c + m - b) % m := by
  by_cases hlt : b + m - c < m
  · rw [Nat.mod_eq_of_lt hlt]
    have heq : a + c + m - b = (a + m - (b + m - c)) + m := by omega
    rw [heq, Nat.add_mod_right]
  · have hq : (b + m - c) % m = b - c := by
      have hsub : b + m - c = (b - c) + m := by omega
      have hmod : (b + m - c) % m = ((b - c) + m) % m := congrArg (· % m) hsub
      rw [hmod, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hq]
    congr 1; omega

/-- Concrete dihedral group `D_m` (`m ≥ 1`) as affine bijections `x ↦ ±x + k (mod m)`:
    `(false, k)` is rotation `r^k`, `(true, k)` is reflection `x ↦ -x + k (mod m)`. -/
private def dihedralGrp (m : Nat) (hm : 0 < m) : Grp where
  Carrier := Bool × Fin m
  one := (false, ⟨0, hm⟩)
  mul := fun a b =>
    (xor a.1 b.1,
     if a.1 then ⟨(a.2.val + m - b.2.val) % m, Nat.mod_lt _ hm⟩
     else ⟨(a.2.val + b.2.val) % m, Nat.mod_lt _ hm⟩)
  inv := fun a =>
    if a.1 then a else (false, ⟨(m - a.2.val) % m, Nat.mod_lt _ hm⟩)
  mul_assoc := fun a b c => by
    rcases a with ⟨ba, ⟨ka, hka⟩⟩
    rcases b with ⟨bb, ⟨kb, hkb⟩⟩
    rcases c with ⟨bc, ⟨kc, hkc⟩⟩
    cases ba <;> cases bb <;> cases bc <;> apply Prod.ext
    · rfl
    · apply Fin.ext; dsimp
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod ka, Nat.mod_mod, ← Nat.add_mod,
          Nat.add_assoc]
    · rfl
    · apply Fin.ext; dsimp
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod ka, Nat.mod_mod, ← Nat.add_mod,
          Nat.add_assoc]
    · rfl
    · apply Fin.ext; dsimp
      rw [mod_add_sub_mod hka hkb hkc, mod_add_sub_rhs hka hkb hkc]
      congr 1; omega
    · rfl
    · apply Fin.ext; dsimp
      rw [mod_add_sub_mod hka hkb hkc, mod_add_sub_rhs hka hkb hkc]
      congr 1; omega
    · rfl
    · apply Fin.ext; dsimp
      rw [mod_sub_sub_mod hka hkb hkc, mod_sub_rhs hka hkb hkc]
      congr 1; omega
    · rfl
    · apply Fin.ext; dsimp
      rw [mod_sub_sub_mod hka hkb hkc, mod_sub_rhs hka hkb hkc]
      congr 1; omega
    · rfl
    · apply Fin.ext; dsimp
      rw [mod_sub_add_mod hka hkb hkc, mod_sub_rhs_sub hka hkb hkc]
      congr 1; omega
    · rfl
    · apply Fin.ext; dsimp
      rw [mod_sub_add_mod hka hkb hkc, mod_sub_rhs_sub hka hkb hkc]
      congr 1; omega
  one_mul := fun a => by
    rcases a with ⟨ba, ⟨ka, hka⟩⟩
    cases ba <;> apply Prod.ext
    · rfl
    · apply Fin.ext; dsimp; rw [Nat.zero_add, Nat.mod_eq_of_lt hka]
    · rfl
    · apply Fin.ext; dsimp; rw [Nat.zero_add, Nat.mod_eq_of_lt hka]
  mul_one := fun a => by
    rcases a with ⟨ba, ⟨ka, hka⟩⟩
    cases ba <;> apply Prod.ext
    · rfl
    · apply Fin.ext; dsimp; exact Nat.mod_eq_of_lt hka
    · rfl
    · apply Fin.ext; dsimp; rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt hka
  inv_mul := fun a => by
    rcases a with ⟨ba, ⟨ka, hka⟩⟩
    cases ba <;> apply Prod.ext
    · rfl
    · apply Fin.ext; dsimp
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h : m - ka + ka = m := by omega
      rw [h, Nat.mod_self]
    · rfl
    · apply Fin.ext; dsimp
      have h : ka + m - ka = m := by omega
      rw [h, Nat.mod_self]
  mul_inv := fun a => by
    rcases a with ⟨ba, ⟨ka, hka⟩⟩
    cases ba <;> apply Prod.ext
    · rfl
    · apply Fin.ext; dsimp
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h : ka + (m - ka) = m := by omega
      rw [h, Nat.mod_self]
    · rfl
    · apply Fin.ext; dsimp
      have h : ka + m - ka = m := by omega
      rw [h, Nat.mod_self]

private def b2Gen (pos : Bool) : BraidGen 2 := ⟨0, by decide, pos⟩

private def b2Pow : Int → BraidWord 2
  | Int.ofNat k => List.replicate k (b2Gen true)
  | Int.negSucc k => List.replicate (k + 1) (b2Gen false)

private theorem b2Pow_ofNat (k : Nat) :
    b2Pow (Int.ofNat k) = List.replicate k (b2Gen true) := rfl

private theorem b2Pow_negSucc (k : Nat) :
    b2Pow (Int.negSucc k) = List.replicate (k + 1) (b2Gen false) := rfl

private theorem braidEq_cons_b2Pow (pos : Bool) (e : Int) :
    BraidEq (b2Gen pos :: b2Pow e) (b2Pow ((if pos then 1 else -1) + e)) := by
  cases pos with
  | true =>
    rw [if_pos rfl]
    cases e with
    | ofNat k =>
      have h1 : (1 : Int) + Int.ofNat k = Int.ofNat (k + 1) :=
        show (1 : Int) + (k : Int) = ((k + 1 : Nat) : Int) from by omega
      rw [h1]
      exact BraidEq.refl _
    | negSucc k =>
      cases k with
      | zero =>
        have h1 : (1 : Int) + Int.negSucc 0 = Int.ofNat 0 := rfl
        rw [h1]
        exact BraidEq.cancel_pos_neg 0 (by decide)
      | succ k =>
        have h1 : (1 : Int) + Int.negSucc (k + 1) = Int.negSucc k := by omega
        rw [h1, b2Pow_negSucc, b2Pow_negSucc]
        have hrep : b2Gen true :: List.replicate (k + 2) (b2Gen false) =
            [b2Gen true, b2Gen false] ++ List.replicate (k + 1) (b2Gen false) := rfl
        rw [hrep]
        exact BraidEq.congr_append (BraidEq.cancel_pos_neg 0 (by decide)) (BraidEq.refl _)
  | false =>
    rw [if_neg Bool.false_ne_true]
    cases e with
    | ofNat k =>
      cases k with
      | zero =>
        have h1 : (-1 : Int) + Int.ofNat 0 = Int.negSucc 0 := rfl
        rw [h1]
        exact BraidEq.refl _
      | succ k =>
        have h1 : (-1 : Int) + Int.ofNat (k + 1) = Int.ofNat k :=
          show (-1 : Int) + ((k + 1 : Nat) : Int) = (k : Int) from by omega
        rw [h1, b2Pow_ofNat, b2Pow_ofNat]
        have hrep : b2Gen false :: List.replicate (k + 1) (b2Gen true) =
            [b2Gen false, b2Gen true] ++ List.replicate k (b2Gen true) := rfl
        rw [hrep]
        exact BraidEq.congr_append (BraidEq.cancel_neg_pos 0 (by decide)) (BraidEq.refl _)
    | negSucc k =>
      have h1 : (-1 : Int) + Int.negSucc k = Int.negSucc (k + 1) := by omega
      rw [h1]
      exact BraidEq.refl _

private theorem b2_braidEq_pow : ∀ β : BraidWord 2, BraidEq β (b2Pow (braidWrithe β))
  | [] => BraidEq.refl []
  | s :: rest => by
    have hs : s = b2Gen s.pos := by
      rcases s with ⟨idx, lt, pos⟩
      have hi : idx = 0 := by omega
      subst hi; rfl
    rw [hs]
    dsimp [braidWrithe, b2Gen]
    have h1 : BraidEq ([b2Gen s.pos] ++ rest) ([b2Gen s.pos] ++ b2Pow (braidWrithe rest)) :=
      BraidEq.congr_append (BraidEq.refl _) (b2_braidEq_pow rest)
    exact BraidEq.trans h1 (braidEq_cons_b2Pow s.pos (braidWrithe rest))

private theorem dihedral_b2Pow_eval (m : Nat) (hm : 0 < m) :
    ∀ (k : Nat) (a b : Nat) (ha : a < m) (hb : b < m),
      let g : Fin 2 → (dihedralGrp m hm).Carrier :=
        fun i => if i.val = 0 then (true, ⟨a, ha⟩) else (true, ⟨b, hb⟩)
      evalWord (dihedralGrp m hm) g (artinActWord (List.replicate k (b2Gen true)) [(⟨0, by decide⟩, true)]) =
        (true, ⟨(a + k * (a + m - b)) % m, Nat.mod_lt _ hm⟩) ∧
      evalWord (dihedralGrp m hm) g (artinActWord (List.replicate k (b2Gen true)) [(⟨1, by decide⟩, true)]) =
        (true, ⟨(b + k * (a + m - b)) % m, Nat.mod_lt _ hm⟩) := by
  intro k
  induction k with
  | zero =>
    intro a b ha hb
    dsimp [List.replicate, artinActWord, reduceWord, reduceStep, evalWord, evalLetter, dihedralGrp]
    constructor <;> apply Prod.ext
    · rfl
    · apply Fin.ext; dsimp; rw [Nat.add_mod_right, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt ha]
    · rfl
    · apply Fin.ext; dsimp; rw [Nat.add_mod_right, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hb]
  | succ k ih =>
    intro a b ha hb
    have hstep : ∀ (x y : Nat) (hx : x < m) (hy : y < m),
        let g : Fin 2 → (dihedralGrp m hm).Carrier :=
          fun i => if i.val = 0 then (true, ⟨x, hx⟩) else (true, ⟨y, hy⟩)
        evalWord (dihedralGrp m hm) g (artinGenWord (b2Gen true) ⟨0, by decide⟩) =
          (true, ⟨(x + (x + m - y)) % m, Nat.mod_lt _ hm⟩) ∧
        evalWord (dihedralGrp m hm) g (artinGenWord (b2Gen true) ⟨1, by decide⟩) =
          (true, ⟨x, hx⟩) := by
      intro x y hx hy
      dsimp [artinGenWord, b2Gen, evalWord, evalLetter, dihedralGrp]
      constructor
      · apply Prod.ext; · rfl
        apply Fin.ext; dsimp
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hx, mod_sub_rhs_sub hx hy hx]
        congr 1; omega
      · apply Prod.ext; · rfl
        apply Fin.ext; dsimp
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    let a' : Nat := (a + (a + m - b)) % m
    have ha' : a' < m := Nat.mod_lt _ hm
    have hih := ih a' a ha' ha
    have hact_eq : ∀ j : Fin 2,
        evalWord (dihedralGrp m hm)
          (fun i => if i.val = 0 then (true, ⟨a, ha⟩) else (true, ⟨b, hb⟩))
          (artinActWord (List.replicate (k + 1) (b2Gen true)) [(j, true)]) =
        evalWord (dihedralGrp m hm)
          (fun i => if i.val = 0 then (true, ⟨a', ha'⟩) else (true, ⟨a, ha⟩))
          (artinActWord (List.replicate k (b2Gen true)) [(j, true)]) := by
      intro j
      dsimp [List.replicate, artinActWord]
      rw [artinGenActWord_eq, evalWord_reduceWord, evalWord_substRaw]
      have hf : (fun i : Fin 2 =>
            evalWord (dihedralGrp m hm)
              (fun r => if r.val = 0 then (true, ⟨a, ha⟩) else (true, ⟨b, hb⟩))
              (artinGenWord (b2Gen true) i)) =
          (fun i : Fin 2 => if i.val = 0 then (true, ⟨a', ha'⟩) else (true, ⟨a, ha⟩)) := by
        funext i
        rcases i with ⟨iv, hiv⟩
        match iv with
        | 0 => exact (hstep a b ha hb).1
        | 1 => exact (hstep a b ha hb).2
      rw [hf]; rfl
    have hmod_step : (a' + m - a) % m = (a + m - b) % m := by
      dsimp [a']
      have h1 : (a + (a + m - b)) % m + m - a =
          (a + (a + m - b)) % m + (m - a) := by omega
      rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h2 : a + (a + m - b) + (m - a) = (a + m - b) + m := by omega
      rw [h2, Nat.add_mod_right]
    constructor
    · rw [hact_eq ⟨0, by decide⟩, hih.1]
      apply Prod.ext; · rfl
      apply Fin.ext; dsimp only
      rw [Nat.add_mod, Nat.mul_mod, hmod_step, ← Nat.mul_mod]
      dsimp [a']
      rw [Nat.mod_mod, ← Nat.add_mod]
      have hlin : a + (a + m - b) + k * (a + m - b) = a + (k + 1) * (a + m - b) := by
        rw [Nat.succ_mul]; omega
      rw [hlin]
    · rw [hact_eq ⟨1, by decide⟩, hih.2]
      apply Prod.ext; · rfl
      apply Fin.ext; dsimp only
      rw [Nat.add_mod, Nat.mul_mod, hmod_step, ← Nat.mul_mod, ← Nat.add_mod]
      have hlin : a + k * (a + m - b) + m = b + (k + 1) * (a + m - b) := by
        rw [Nat.succ_mul]; omega
      rw [← Nat.add_mod_right (a + k * (a + m - b)) m, hlin]

private theorem dihedral_b2Pow_neg_eval (m : Nat) (hm : 0 < m) :
    ∀ (k : Nat) (a b : Nat) (ha : a < m) (hb : b < m),
      let g : Fin 2 → (dihedralGrp m hm).Carrier :=
        fun i => if i.val = 0 then (true, ⟨a, ha⟩) else (true, ⟨b, hb⟩)
      evalWord (dihedralGrp m hm) g (artinActWord (List.replicate k (b2Gen false)) [(⟨0, by decide⟩, true)]) =
        (true, ⟨(a + k * (b + m - a)) % m, Nat.mod_lt _ hm⟩) ∧
      evalWord (dihedralGrp m hm) g (artinActWord (List.replicate k (b2Gen false)) [(⟨1, by decide⟩, true)]) =
        (true, ⟨(b + k * (b + m - a)) % m, Nat.mod_lt _ hm⟩) := by
  intro k
  induction k with
  | zero =>
    intro a b ha hb
    dsimp [List.replicate, artinActWord, reduceWord, reduceStep, evalWord, evalLetter, dihedralGrp]
    constructor <;> apply Prod.ext
    · rfl
    · apply Fin.ext; dsimp; rw [Nat.add_mod_right, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt ha]
    · rfl
    · apply Fin.ext; dsimp; rw [Nat.add_mod_right, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hb]
  | succ k ih =>
    intro a b ha hb
    have hstep : ∀ (x y : Nat) (hx : x < m) (hy : y < m),
        let g : Fin 2 → (dihedralGrp m hm).Carrier :=
          fun i => if i.val = 0 then (true, ⟨x, hx⟩) else (true, ⟨y, hy⟩)
        evalWord (dihedralGrp m hm) g (artinGenWord (b2Gen false) ⟨0, by decide⟩) =
          (true, ⟨y, hy⟩) ∧
        evalWord (dihedralGrp m hm) g (artinGenWord (b2Gen false) ⟨1, by decide⟩) =
          (true, ⟨(y + (y + m - x)) % m, Nat.mod_lt _ hm⟩) := by
      intro x y hx hy
      dsimp [artinGenWord, b2Gen, evalWord, evalLetter, dihedralGrp]
      constructor
      · apply Prod.ext; · rfl
        apply Fin.ext; dsimp
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hy]
      · apply Prod.ext; · rfl
        apply Fin.ext; dsimp
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hy, mod_sub_rhs_sub hy hx hy]
        congr 1; omega
    let b' : Nat := (b + (b + m - a)) % m
    have hb' : b' < m := Nat.mod_lt _ hm
    have hih := ih b b' hb hb'
    have hact_eq : ∀ j : Fin 2,
        evalWord (dihedralGrp m hm)
          (fun i => if i.val = 0 then (true, ⟨a, ha⟩) else (true, ⟨b, hb⟩))
          (artinActWord (List.replicate (k + 1) (b2Gen false)) [(j, true)]) =
        evalWord (dihedralGrp m hm)
          (fun i => if i.val = 0 then (true, ⟨b, hb⟩) else (true, ⟨b', hb'⟩))
          (artinActWord (List.replicate k (b2Gen false)) [(j, true)]) := by
      intro j
      dsimp [List.replicate, artinActWord]
      rw [artinGenActWord_eq, evalWord_reduceWord, evalWord_substRaw]
      have hf : (fun i : Fin 2 =>
            evalWord (dihedralGrp m hm)
              (fun r => if r.val = 0 then (true, ⟨a, ha⟩) else (true, ⟨b, hb⟩))
              (artinGenWord (b2Gen false) i)) =
          (fun i : Fin 2 => if i.val = 0 then (true, ⟨b, hb⟩) else (true, ⟨b', hb'⟩)) := by
        funext i
        rcases i with ⟨iv, hiv⟩
        match iv with
        | 0 => exact (hstep a b ha hb).1
        | 1 => exact (hstep a b ha hb).2
      rw [hf]; rfl
    have hmod_step : (b' + m - b) % m = (b + m - a) % m := by
      dsimp [b']
      have h1 : (b + (b + m - a)) % m + m - b =
          (b + (b + m - a)) % m + (m - b) := by omega
      rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h2 : b + (b + m - a) + (m - b) = (b + m - a) + m := by omega
      rw [h2, Nat.add_mod_right]
    constructor
    · rw [hact_eq ⟨0, by decide⟩, hih.1]
      apply Prod.ext; · rfl
      apply Fin.ext; dsimp only
      rw [Nat.add_mod, Nat.mul_mod, hmod_step, ← Nat.mul_mod, ← Nat.add_mod]
      have hlin : b + k * (b + m - a) + m = a + (k + 1) * (b + m - a) := by
        rw [Nat.succ_mul]; omega
      rw [← Nat.add_mod_right (b + k * (b + m - a)) m, hlin]
    · rw [hact_eq ⟨1, by decide⟩, hih.2]
      apply Prod.ext; · rfl
      apply Fin.ext; dsimp only
      rw [Nat.add_mod, Nat.mul_mod, hmod_step, ← Nat.mul_mod]
      dsimp [b']
      rw [Nat.mod_mod, ← Nat.add_mod]
      have hlin : b + (b + m - a) + k * (b + m - a) = b + (k + 1) * (b + m - a) := by
        rw [Nat.succ_mul]; omega
      rw [hlin]

private theorem b2_braidEq_nil_iff_artinAct (β : BraidWord 2) :
    BraidEq β [] ↔ ∀ i : Fin 2, artinAct β (fgGen i) = fgGen i := by
  constructor
  · intro h i
    have hact := artinAct_braidEq h (fgGen i)
    rw [hact]; rfl
  · intro h
    have hpow := b2_braidEq_pow β
    have hfix : artinAct (b2Pow (braidWrithe β)) (fgGen ⟨0, by decide⟩) = fgGen ⟨0, by decide⟩ := by
      rw [← artinAct_braidEq hpow (fgGen ⟨0, by decide⟩)]
      exact h ⟨0, by decide⟩
    have hw : braidWrithe β = 0 := by
      cases he : braidWrithe β with
      | ofNat k =>
        cases k with
        | zero => rfl
        | succ k =>
          rw [he] at hfix
          let m := k + 2
          have hm : 0 < m := by omega
          have h0 : 0 < m := hm
          have h1 : 1 < m := by omega
          have heval := (dihedral_b2Pow_eval m hm (k + 1) 0 1 h0 h1).1
          have hfixw := congrArg (fun u => evalWord (dihedralGrp m hm)
            (fun i => if i.val = 0 then (true, ⟨0, h0⟩) else (true, ⟨1, h1⟩)) u.word) hfix
          rw [artinAct_word_eq, b2Pow_ofNat, fgGen_word] at hfixw
          rw [heval] at hfixw
          dsimp [evalWord, evalLetter, dihedralGrp] at hfixw
          have hv := congrArg (fun p => p.2.val) hfixw
          dsimp at hv
          rw [Nat.zero_add, Nat.zero_add, Nat.mod_self] at hv
          have hcalc : (k + 1) * (m - 1) % m = 1 := by
            have hlin : (k + 1) * (m - 1) = k * m + 1 := by
              have h1' : (k + 1) * (k + 1) = k * (k + 2) + 1 := by
                rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_add]
                omega
              dsimp [m]; exact h1'
            rw [hlin, Nat.mul_comm, Nat.mul_add_mod]
            exact Nat.mod_eq_of_lt h1
          rw [hcalc] at hv
          omega
      | negSucc k =>
        rw [he] at hfix
        let m := k + 2
        have hm : 0 < m := by omega
        have h0 : 0 < m := hm
        have h1 : 1 < m := by omega
        have heval := (dihedral_b2Pow_neg_eval m hm (k + 1) 0 1 h0 h1).1
        have hfixw := congrArg (fun u => evalWord (dihedralGrp m hm)
          (fun i => if i.val = 0 then (true, ⟨0, h0⟩) else (true, ⟨1, h1⟩)) u.word) hfix
        rw [artinAct_word_eq, b2Pow_negSucc, fgGen_word] at hfixw
        rw [heval] at hfixw
        dsimp [evalWord, evalLetter, dihedralGrp] at hfixw
        have hv := congrArg (fun p => p.2.val) hfixw
        dsimp at hv
        rw [Nat.zero_add, Nat.zero_add, Nat.mod_self] at hv
        have hcalc : (k + 1) * (1 + m) % m = k + 1 := by
          have hlin : (k + 1) * (1 + m) = (k + 1) * m + (k + 1) := by
            rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
          rw [hlin, Nat.mul_comm, Nat.mul_add_mod]
          exact Nat.mod_eq_of_lt (by dsimp [m]; omega)
        rw [hcalc] at hv
        omega
    rw [hw] at hpow
    exact hpow

private theorem b2_characterization (β : BraidWord 2) :
    (IsSingleComponent β ∧ IsCyclicClosureGroup β) ↔
      (braidWrithe β = 1 ∨ braidWrithe β = -1) := by
  have hpow := b2_braidEq_pow β
  have hcyc_iff : IsCyclicClosureGroup β ↔ IsCyclicClosureGroup (b2Pow (braidWrithe β)) := by
    have heq : ∀ i : Fin 2, artinAct β (fgGen i) = artinAct (b2Pow (braidWrithe β)) (fgGen i) :=
      fun i => artinAct_braidEq hpow (fgGen i)
    constructor <;> intro ⟨_, h2⟩ <;> refine ⟨fun G c i => evalWord_const_artinAct G c _ i, ?_⟩
    · intro G h i j
      exact h2 G ⟨h.val, fun k => by rw [heq k]; exact h.rel k⟩ i j
    · intro G h i j
      exact h2 G ⟨h.val, fun k => by rw [← heq k]; exact h.rel k⟩ i j
  constructor
  · intro ⟨_, hcyc⟩
    have hcyc' := hcyc_iff.mp hcyc
    cases he : braidWrithe β with
    | ofNat k =>
      cases k with
      | zero =>
        rw [he] at hcyc'
        let D2 := dihedralGrp 2 (by decide)
        let h : ClosureHom (b2Pow 0) D2 :=
          { val := fun i => if i.val = 0 then (true, ⟨0, by decide⟩) else (true, ⟨1, by decide⟩)
            rel := fun i => by
              rw [artinAct_word_eq, fgGen_word]
              change evalWord D2 _ [(i, true)] = _
              dsimp [evalWord, evalLetter]
              exact D2.mul_one _ }
        have h01 := hcyc'.2 D2 h ⟨0, by decide⟩ ⟨1, by decide⟩
        dsimp [h] at h01
        have hv := congrArg (fun p => p.2.val) h01
        dsimp at hv; omega
      | succ k =>
        cases k with
        | zero => left; rfl
        | succ k =>
          rw [he] at hcyc'
          let m := k + 2
          have hm : 0 < m := by omega
          have h0 : 0 < m := hm
          have h1 : 1 < m := by omega
          let Dm := dihedralGrp m hm
          let g : Fin 2 → Dm.Carrier :=
            fun i => if i.val = 0 then (true, ⟨0, h0⟩) else (true, ⟨1, h1⟩)
          have hrel : ∀ i : Fin 2, evalWord Dm g (artinAct (b2Pow (Int.ofNat (k + 2))) (fgGen i)).word = g i := by
            intro i
            have hfin : i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ := by
              rcases i with ⟨iv, hiv⟩
              match iv with
              | 0 => exact Or.inl rfl
              | 1 => exact Or.inr rfl
            have hmod : ∀ c : Nat, (c + (k + 2) * (0 + m - 1)) % m = c % m := by
              intro c
              change (c + m * (0 + m - 1)) % m = c % m
              rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
            rcases hfin with rfl | rfl
            · rw [artinAct_word_eq, b2Pow_ofNat, fgGen_word]
              change evalWord (dihedralGrp m hm)
                (fun i => if i.val = 0 then (true, ⟨0, h0⟩) else (true, ⟨1, h1⟩))
                (artinActWord (List.replicate (k + 2) (b2Gen true)) [(⟨0, by decide⟩, true)]) =
                (true, ⟨0, h0⟩)
              rw [(dihedral_b2Pow_eval m hm (k + 2) 0 1 h0 h1).1]
              apply Prod.ext; · rfl
              apply Fin.ext; dsimp; rw [hmod 0]; exact Nat.mod_eq_of_lt h0
            · rw [artinAct_word_eq, b2Pow_ofNat, fgGen_word]
              change evalWord (dihedralGrp m hm)
                (fun i => if i.val = 0 then (true, ⟨0, h0⟩) else (true, ⟨1, h1⟩))
                (artinActWord (List.replicate (k + 2) (b2Gen true)) [(⟨1, by decide⟩, true)]) =
                (true, ⟨1, h1⟩)
              rw [(dihedral_b2Pow_eval m hm (k + 2) 0 1 h0 h1).2]
              apply Prod.ext; · rfl
              apply Fin.ext; dsimp; rw [hmod 1]; exact Nat.mod_eq_of_lt h1
          have h01 := hcyc'.2 Dm ⟨g, hrel⟩ ⟨0, by decide⟩ ⟨1, by decide⟩
          dsimp [g] at h01
          have hv := congrArg (fun p => p.2.val) h01
          dsimp at hv; omega
    | negSucc k =>
      cases k with
      | zero => right; rfl
      | succ k =>
        rw [he] at hcyc'
        let m := k + 2
        have hm : 0 < m := by omega
        have h0 : 0 < m := hm
        have h1 : 1 < m := by omega
        let Dm := dihedralGrp m hm
        let g : Fin 2 → Dm.Carrier :=
          fun i => if i.val = 0 then (true, ⟨0, h0⟩) else (true, ⟨1, h1⟩)
        have hrel : ∀ i : Fin 2, evalWord Dm g (artinAct (b2Pow (Int.negSucc (k + 1))) (fgGen i)).word = g i := by
          intro i
          have hfin : i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ := by
            rcases i with ⟨iv, hiv⟩
            match iv with
            | 0 => exact Or.inl rfl
            | 1 => exact Or.inr rfl
          have hmod : ∀ c : Nat, (c + (k + 2) * (1 + m)) % m = c % m := by
            intro c
            change (c + m * (1 + m)) % m = c % m
            rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
          rcases hfin with rfl | rfl
          · rw [artinAct_word_eq, b2Pow_negSucc, fgGen_word]
            change evalWord (dihedralGrp m hm)
              (fun i => if i.val = 0 then (true, ⟨0, h0⟩) else (true, ⟨1, h1⟩))
              (artinActWord (List.replicate (k + 2) (b2Gen false)) [(⟨0, by decide⟩, true)]) =
              (true, ⟨0, h0⟩)
            rw [(dihedral_b2Pow_neg_eval m hm (k + 2) 0 1 h0 h1).1]
            apply Prod.ext; · rfl
            apply Fin.ext; dsimp; rw [hmod 0]; exact Nat.mod_eq_of_lt h0
          · rw [artinAct_word_eq, b2Pow_negSucc, fgGen_word]
            change evalWord (dihedralGrp m hm)
              (fun i => if i.val = 0 then (true, ⟨0, h0⟩) else (true, ⟨1, h1⟩))
              (artinActWord (List.replicate (k + 2) (b2Gen false)) [(⟨1, by decide⟩, true)]) =
              (true, ⟨1, h1⟩)
            rw [(dihedral_b2Pow_neg_eval m hm (k + 2) 0 1 h0 h1).2]
            apply Prod.ext; · rfl
            apply Fin.ext; dsimp; rw [hmod 1]; exact Nat.mod_eq_of_lt h1
        have h01 := hcyc'.2 Dm ⟨g, hrel⟩ ⟨0, by decide⟩ ⟨1, by decide⟩
        dsimp [g] at h01
        have hv := congrArg (fun p => p.2.val) h01
        dsimp at hv; omega
  · intro hw
    have hperm_parity : ∀ w : BraidWord 2,
        braidPerm w ⟨0, by decide⟩ =
          if braidWrithe w % 2 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩ := by
      intro w; induction w with
      | nil => rfl
      | cons s rest ih =>
        have hs : s = b2Gen s.pos := by
          rcases s with ⟨idx, lt, pos⟩
          have hi : idx = 0 := by omega
          subst hi
          rfl
        rw [hs]
        change swapFin 0 (by decide) (braidPerm rest ⟨0, by decide⟩) =
          if ((if s.pos then 1 else -1) + braidWrithe rest) % 2 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
        rw [ih]
        cases s.pos with
        | true =>
          rw [if_pos rfl]
          by_cases hp : braidWrithe rest % 2 = 0
          · have h1 : (1 + braidWrithe rest) % 2 ≠ 0 := by omega
            rw [if_pos hp, if_neg h1]; rfl
          · have h1 : (1 + braidWrithe rest) % 2 = 0 := by omega
            rw [if_neg hp, if_pos h1]; rfl
        | false =>
          rw [if_neg Bool.false_ne_true]
          by_cases hp : braidWrithe rest % 2 = 0
          · have h1 : (-1 + braidWrithe rest) % 2 ≠ 0 := by omega
            rw [if_pos hp, if_neg h1]; rfl
          · have h1 : (-1 + braidWrithe rest) % 2 = 0 := by omega
            rw [if_neg hp, if_pos h1]; rfl
    have hperm_swap : braidPerm β ⟨0, by decide⟩ = ⟨1, by decide⟩ ∧
        braidPerm β ⟨1, by decide⟩ = ⟨0, by decide⟩ := by
      have h0 := hperm_parity β
      have hne : braidWrithe β % 2 ≠ 0 := by
        cases hw with | inl h1 => rw [h1]; decide | inr h2 => rw [h2]; decide
      rw [if_neg hne] at h0
      refine ⟨h0, ?_⟩
      have h1_ne : braidPerm β ⟨1, by decide⟩ ≠ ⟨1, by decide⟩ := by
        intro hc
        have hinj : ∀ a b : Fin 2, braidPerm β a = braidPerm β b → a = b := by
          intro a b hab
          have := congrArg (braidPerm (braidWordInv β)) hab
          rw [braidPerm_inv_left, braidPerm_inv_left] at this
          exact this
        have h01 := hinj ⟨0, by decide⟩ ⟨1, by decide⟩ (h0.trans hc.symm)
        cases h01
      rcases hval : braidPerm β ⟨1, by decide⟩ with ⟨v, hv⟩
      match v with
      | 0 => rfl
      | 1 => exact False.elim (h1_ne hval)
    have hsingle : IsSingleComponent β := by
      intro i j
      rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
      match iv, jv with
      | 0, 0 => exact ⟨0, rfl⟩
      | 0, 1 => exact ⟨1, hperm_swap.1⟩
      | 1, 0 => exact ⟨1, hperm_swap.2⟩
      | 1, 1 => exact ⟨0, rfl⟩
    refine ⟨hsingle, hcyc_iff.mpr ?_⟩
    cases hw with
    | inl h1 =>
      rw [h1]
      refine ⟨fun G c i => evalWord_const_artinAct G c _ i, ?_⟩
      intro G h i j
      have hr1 := h.rel ⟨1, by decide⟩
      have hw1 : (artinAct (b2Pow 1) (fgGen ⟨1, by decide⟩)).word = [(⟨0, by decide⟩, true)] := rfl
      rw [hw1] at hr1
      dsimp [evalWord, evalLetter] at hr1
      rw [G.mul_one] at hr1
      rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
      match iv, jv with
      | 0, 0 => rfl
      | 0, 1 => exact hr1
      | 1, 0 => exact hr1.symm
      | 1, 1 => rfl
    | inr h2 =>
      rw [h2]
      refine ⟨fun G c i => evalWord_const_artinAct G c _ i, ?_⟩
      intro G h i j
      have hr0 := h.rel ⟨0, by decide⟩
      have hw0 : (artinAct (b2Pow (-1)) (fgGen ⟨0, by decide⟩)).word = [(⟨1, by decide⟩, true)] := rfl
      rw [hw0] at hr0
      dsimp [evalWord, evalLetter] at hr0
      rw [G.mul_one] at hr0
      rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
      match iv, jv with
      | 0, 0 => rfl
      | 0, 1 => exact hr0.symm
      | 1, 0 => exact hr0
      | 1, 1 => rfl

/-! ## Section 5: Separation of Trivial Braid vs. Trivial Closure & 3-Braid Witnesses -/

/-- Exponent sum of generator `j` in a raw word `w` (homomorphism to `ℤ`). -/
private def expSum {n : Nat} (j : Fin n) : List (Letter n) → Int
  | [] => 0
  | (i, b) :: rest => (if i = j then (if b then 1 else -1) else 0) + expSum j rest

private theorem expSum_append {n : Nat} (j : Fin n) (u v : List (Letter n)) :
    expSum j (u ++ v) = expSum j u + expSum j v := by
  induction u with
  | nil => dsimp [expSum]; omega
  | cons a rest ih =>
    rcases a with ⟨i, b⟩
    dsimp [expSum]; rw [ih]; omega

private theorem expSum_invWord {n : Nat} (j : Fin n) :
    ∀ w : List (Letter n), expSum j (invWord w) = -expSum j w
  | [] => rfl
  | (i, b) :: rest => by
    rw [invWord_cons, expSum_append, expSum_invWord j rest]
    dsimp [invLetter, expSum]
    by_cases hij : i = j
    · rw [if_pos hij, if_pos hij]
      cases b with
      | true => rw [Bool.not_true, if_neg Bool.false_ne_true, if_pos rfl]; omega
      | false => rw [Bool.not_false, if_pos rfl, if_neg Bool.false_ne_true]; omega
    · rw [if_neg hij, if_neg hij]; omega

private theorem expSum_reduceStep {n : Nat} (j : Fin n) (a : Letter n) :
    ∀ w : List (Letter n), expSum j (reduceStep a w) = expSum j [a] + expSum j w
  | [] => by dsimp [reduceStep, expSum]; omega
  | b :: rest => by
    dsimp [reduceStep]
    by_cases hab : a = invLetter b
    · rw [if_pos hab, hab]
      rcases b with ⟨i, pos⟩
      dsimp [invLetter, expSum]
      by_cases hij : i = j
      · rw [if_pos hij, if_pos hij]
        cases pos with
        | true => rw [Bool.not_true, if_neg Bool.false_ne_true, if_pos rfl]; omega
        | false => rw [Bool.not_false, if_pos rfl, if_neg Bool.false_ne_true]; omega
      · rw [if_neg hij, if_neg hij]; omega
    · rw [if_neg hab]
      rcases a with ⟨ia, ba⟩
      dsimp [expSum]; omega

private theorem expSum_reduceWord {n : Nat} (j : Fin n) :
    ∀ w : List (Letter n), expSum j (reduceWord w) = expSum j w
  | [] => rfl
  | a :: rest => by
    change expSum j (reduceStep a (reduceWord rest)) = expSum j (a :: rest)
    rw [expSum_reduceStep, expSum_reduceWord j rest]
    rcases a with ⟨i, b⟩
    dsimp [expSum]; omega

private theorem expSum_artinGenActWord {n : Nat} (j : Fin n) (s : BraidGen n) :
    ∀ w : List (Letter n),
      expSum j (artinGenActWord s w) = expSum (swapFin s.idx s.lt j) w := by
  have hsingle : ∀ k : Fin n,
      expSum j (artinGenWord s k) = if k = swapFin s.idx s.lt j then 1 else 0 := by
    intro k
    rcases s with ⟨si, hsi, sb⟩
    have hsw0 : j.val = si → swapFin si hsi j = ⟨si + 1, hsi⟩ := by
      intro hj; dsimp [swapFin]; rw [if_pos hj]
    have hsw1 : j.val = si + 1 → swapFin si hsi j = ⟨si, Nat.lt_of_succ_lt hsi⟩ := by
      intro hj; dsimp [swapFin]; rw [if_neg (by omega), if_pos hj]
    have hsw2 : j.val ≠ si → j.val ≠ si + 1 → swapFin si hsi j = j := by
      intro hj0 hj1; dsimp [swapFin]; rw [if_neg hj0, if_neg hj1]
    cases sb with
    | true =>
      rw [artinGenWord_pos_eq]
      by_cases h0 : k.val = si
      · rw [if_pos h0]; dsimp [expSum]
        by_cases hj : j.val = si + 1
        · have hj0 : ¬ (j.val = si) := by omega
          have hkj : k = ⟨si, Nat.lt_of_succ_lt hsi⟩ := Fin.ext h0
          have hj1 : (⟨si + 1, hsi⟩ : Fin n) = j := Fin.ext hj.symm
          have hj2 : ¬ ((⟨si, Nat.lt_of_succ_lt hsi⟩ : Fin n) = j) := fun hc => hj0 (congrArg Fin.val hc).symm
          rw [hsw1 hj, if_neg hj2, if_neg hj2, if_pos hj1, if_pos hkj]; rfl
        · have hj1 : ¬ ((⟨si + 1, hsi⟩ : Fin n) = j) := fun hc => hj (congrArg Fin.val hc).symm
          by_cases hj0 : j.val = si
          · have hj2 : (⟨si, Nat.lt_of_succ_lt hsi⟩ : Fin n) = j := Fin.ext hj0.symm
            have hkj : ¬ (k = ⟨si + 1, hsi⟩) := fun hc => by have := congrArg Fin.val hc; dsimp at this; omega
            rw [hsw0 hj0, if_pos hj2, if_pos hj2, if_neg hj1, if_neg hkj]; rfl
          · have hj2 : ¬ ((⟨si, Nat.lt_of_succ_lt hsi⟩ : Fin n) = j) := fun hc => hj0 (congrArg Fin.val hc).symm
            have hkj : ¬ (k = j) := fun hc => hj0 (h0.symm.trans (congrArg Fin.val hc)).symm
            rw [hsw2 hj0 hj, if_neg hj2, if_neg hj2, if_neg hj1, if_neg hkj]; rfl
      · by_cases h1 : k.val = si + 1
        · rw [if_neg h0, if_pos h1]; dsimp [expSum]
          by_cases hj0 : j.val = si
          · have hkj : k = ⟨si + 1, hsi⟩ := Fin.ext h1
            have hj2 : (⟨si, Nat.lt_of_succ_lt hsi⟩ : Fin n) = j := Fin.ext hj0.symm
            rw [hsw0 hj0, if_pos hj2, if_pos hkj]; rfl
          · have hj2 : ¬ ((⟨si, Nat.lt_of_succ_lt hsi⟩ : Fin n) = j) := fun hc => hj0 (congrArg Fin.val hc).symm
            by_cases hj1 : j.val = si + 1
            · have hkj : ¬ (k = ⟨si, Nat.lt_of_succ_lt hsi⟩) := fun hc => h0 (congrArg Fin.val hc)
              rw [hsw1 hj1, if_neg hj2, if_neg hkj]; rfl
            · have hkj : ¬ (k = j) := fun hc => hj1 (h1.symm.trans (congrArg Fin.val hc)).symm
              rw [hsw2 hj0 hj1, if_neg hj2, if_neg hkj]; rfl
        · rw [if_neg h0, if_neg h1]; dsimp [expSum]
          by_cases hj0 : j.val = si
          · have hkj : ¬ (k = j) := fun hc => h0 ((congrArg Fin.val hc).trans hj0)
            have hkj1 : ¬ (k = ⟨si + 1, hsi⟩) := fun hc => h1 (congrArg Fin.val hc)
            rw [hsw0 hj0, if_neg hkj, if_neg hkj1]; rfl
          · by_cases hj1 : j.val = si + 1
            · have hkj : ¬ (k = j) := fun hc => h1 ((congrArg Fin.val hc).trans hj1)
              have hkj0 : ¬ (k = ⟨si, Nat.lt_of_succ_lt hsi⟩) := fun hc => h0 (congrArg Fin.val hc)
              rw [hsw1 hj1, if_neg hkj, if_neg hkj0]; rfl
            · rw [hsw2 hj0 hj1]
              by_cases hkj : k = j <;> simp only [hkj, ite_true, ite_false] <;> rfl
    | false =>
      rw [artinGenWord_neg_eq]
      by_cases h0 : k.val = si
      · rw [if_pos h0]; dsimp [expSum]
        by_cases hj1 : j.val = si + 1
        · have hkj : k = ⟨si, Nat.lt_of_succ_lt hsi⟩ := Fin.ext h0
          have hj2 : (⟨si + 1, hsi⟩ : Fin n) = j := Fin.ext hj1.symm
          rw [hsw1 hj1, if_pos hj2, if_pos hkj]; rfl
        · have hj2 : ¬ ((⟨si + 1, hsi⟩ : Fin n) = j) := fun hc => hj1 (congrArg Fin.val hc).symm
          by_cases hj0 : j.val = si
          · have hkj : ¬ (k = ⟨si + 1, hsi⟩) := fun hc => by have := congrArg Fin.val hc; dsimp at this; omega
            rw [hsw0 hj0, if_neg hj2, if_neg hkj]; rfl
          · have hkj : ¬ (k = j) := fun hc => hj0 (h0.symm.trans (congrArg Fin.val hc)).symm
            rw [hsw2 hj0 hj1, if_neg hj2, if_neg hkj]; rfl
      · by_cases h1 : k.val = si + 1
        · rw [if_neg h0, if_pos h1]; dsimp [expSum]
          by_cases hj0 : j.val = si
          · have hkj : k = ⟨si + 1, hsi⟩ := Fin.ext h1
            have hj2 : (⟨si, Nat.lt_of_succ_lt hsi⟩ : Fin n) = j := Fin.ext hj0.symm
            have hj1 : ¬ ((⟨si + 1, hsi⟩ : Fin n) = j) := fun hc => by have := congrArg Fin.val hc; dsimp at this; omega
            rw [hsw0 hj0, if_neg hj1, if_neg hj1, if_pos hj2, if_pos hkj]; rfl
          · have hj2 : ¬ ((⟨si, Nat.lt_of_succ_lt hsi⟩ : Fin n) = j) := fun hc => hj0 (congrArg Fin.val hc).symm
            by_cases hj1 : j.val = si + 1
            · have hj3 : (⟨si + 1, hsi⟩ : Fin n) = j := Fin.ext hj1.symm
              have hkj : ¬ (k = ⟨si, Nat.lt_of_succ_lt hsi⟩) := fun hc => h0 (congrArg Fin.val hc)
              rw [hsw1 hj1, if_pos hj3, if_pos hj3, if_neg hj2, if_neg hkj]; rfl
            · have hj3 : ¬ ((⟨si + 1, hsi⟩ : Fin n) = j) := fun hc => hj1 (congrArg Fin.val hc).symm
              have hkj : ¬ (k = j) := fun hc => hj1 (h1.symm.trans (congrArg Fin.val hc)).symm
              rw [hsw2 hj0 hj1, if_neg hj3, if_neg hj3, if_neg hj2, if_neg hkj]; rfl
        · rw [if_neg h0, if_neg h1]; dsimp [expSum]
          by_cases hj0 : j.val = si
          · have hkj : ¬ (k = j) := fun hc => h0 ((congrArg Fin.val hc).trans hj0)
            have hkj1 : ¬ (k = ⟨si + 1, hsi⟩) := fun hc => h1 (congrArg Fin.val hc)
            rw [hsw0 hj0, if_neg hkj, if_neg hkj1]; rfl
          · by_cases hj1 : j.val = si + 1
            · have hkj : ¬ (k = j) := fun hc => h1 ((congrArg Fin.val hc).trans hj1)
              have hkj0 : ¬ (k = ⟨si, Nat.lt_of_succ_lt hsi⟩) := fun hc => h0 (congrArg Fin.val hc)
              rw [hsw1 hj1, if_neg hkj, if_neg hkj0]; rfl
            · rw [hsw2 hj0 hj1]
              by_cases hkj : k = j <;> simp only [hkj, ite_true, ite_false] <;> rfl
  intro w
  rw [artinGenActWord_eq, expSum_reduceWord]
  induction w with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨k, b⟩
    rw [substRaw_cons, expSum_append, ih]
    cases b with
    | true =>
      dsimp [expSum]
      rw [hsingle k]
    | false =>
      dsimp [expSum]
      rw [expSum_invWord, hsingle k]
      by_cases h : k = swapFin s.idx s.lt j <;> simp only [h, ite_true, ite_false] <;> omega

private theorem expSum_artinActWord {n : Nat} :
    ∀ (β : BraidWord n) (j : Fin n) (w : List (Letter n)),
      expSum j (artinActWord β w) = expSum (braidPerm (braidWordInv β) j) w
  | [], j, w => expSum_reduceWord j w
  | s :: rest, j, w => by
    change expSum j (artinGenActWord s (artinActWord rest w)) = _
    rw [expSum_artinGenActWord, expSum_artinActWord rest, braidWordInv_cons, braidPerm_append]
    rfl

private theorem trivial_arc_act_not_unknot {n : Nat} (hn : 2 ≤ n) (β : BraidWord n)
    (hfix : ∀ i : Fin n, artinAct β (fgGen i) = fgGen i) :
    ¬ IsSingleComponent β ∧ ¬ IsCyclicClosureGroup β := by
  have hperm_id : ∀ i : Fin n, braidPerm β i = i := by
    intro i
    have h1 := congrArg (fun u => expSum (braidPerm β i) u.word) (hfix i)
    rw [artinAct_word_eq, expSum_artinActWord, braidPerm_inv_left] at h1
    dsimp [fgGen, expSum] at h1
    by_cases heq : i = braidPerm β i
    · exact heq.symm
    · rw [if_pos rfl, if_neg heq] at h1
      omega
  constructor
  · intro hsc
    obtain ⟨k, hk⟩ := hsc ⟨0, by omega⟩ ⟨1, by omega⟩
    have hiter : ∀ r : Nat, iterFun (braidPerm β) r ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      intro r; induction r with
      | zero => rfl
      | succ r ihr => dsimp [iterFun]; rw [ihr, hperm_id]
    rw [hiter k] at hk
    have hv := congrArg Fin.val hk
    dsimp at hv; omega
  · intro ⟨_, hc⟩
    let D2 := dihedralGrp 2 (by decide)
    let g : Fin n → D2.Carrier :=
      fun i => if i.val = 0 then (true, ⟨0, by decide⟩) else (true, ⟨1, by decide⟩)
    have hrel : ∀ i : Fin n, evalWord D2 g (artinAct β (fgGen i)).word = g i := by
      intro i
      rw [hfix i]
      dsimp [fgGen, evalWord, evalLetter]
      exact D2.mul_one _
    have h01 := hc D2 ⟨g, hrel⟩ ⟨0, by omega⟩ ⟨1, by omega⟩
    dsimp [g] at h01
    have hv := congrArg (fun p => p.2.val) h01
    dsimp at hv; omega

private theorem evalWord_artinActWord_cons {n : Nat} (G : Grp) (g : Fin n → G.Carrier)
    (s : BraidGen n) (rest : BraidWord n) (w : List (Letter n)) :
    evalWord G g (artinActWord (s :: rest) w) =
      evalWord G (fun k => evalWord G g (artinGenWord s k)) (artinActWord rest w) := by
  dsimp [artinActWord]
  rw [artinGenActWord_eq, evalWord_reduceWord, evalWord_substRaw]

private theorem unknot3_props :
    (∃ i : Fin 3, artinAct unknot3Braid (fgGen i) ≠ fgGen i) ∧
    IsSingleComponent unknot3Braid ∧
    IsCyclicClosureGroup unknot3Braid := by
  have hne : artinAct unknot3Braid (fgGen ⟨1, by decide⟩) ≠ fgGen ⟨1, by decide⟩ := by
    intro h
    have hw := congrArg FreeGroup.word h
    have h1 : (artinAct unknot3Braid (fgGen ⟨1, by decide⟩)).word = [(⟨2, by decide⟩, true)] := rfl
    rw [h1] at hw
    dsimp [fgGen] at hw
    cases hw
  refine ⟨⟨⟨1, by decide⟩, hne⟩, ?_, ?_⟩
  · intro i j
    rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
    match iv, jv with
    | 0, 0 => exact ⟨0, rfl⟩
    | 0, 1 => exact ⟨1, rfl⟩
    | 0, 2 => exact ⟨2, rfl⟩
    | 1, 1 => exact ⟨0, rfl⟩
    | 1, 2 => exact ⟨1, rfl⟩
    | 1, 0 => exact ⟨2, rfl⟩
    | 2, 2 => exact ⟨0, rfl⟩
    | 2, 0 => exact ⟨1, rfl⟩
    | 2, 1 => exact ⟨2, rfl⟩
  · refine ⟨fun G c i => evalWord_const_artinAct G c unknot3Braid i, ?_⟩
    intro G h i j
    have h0 := h.rel ⟨0, by decide⟩
    have h1 := h.rel ⟨1, by decide⟩
    have hw0 : (artinAct unknot3Braid (fgGen ⟨0, by decide⟩)).word =
        [(⟨0, by decide⟩, true), (⟨1, by decide⟩, true), (⟨0, by decide⟩, false)] := rfl
    have hw1 : (artinAct unknot3Braid (fgGen ⟨1, by decide⟩)).word =
        [(⟨2, by decide⟩, true)] := rfl
    rw [hw0] at h0
    rw [hw1] at h1
    dsimp [evalWord, evalLetter] at h0 h1
    rw [G.mul_one] at h0 h1
    have h01 : h.val ⟨0, by decide⟩ = h.val ⟨1, by decide⟩ := by
      change G.mul (h.val ⟨0, by decide⟩)
        (G.mul (h.val ⟨1, by decide⟩) (G.inv (h.val ⟨0, by decide⟩))) =
        h.val ⟨0, by decide⟩ at h0
      have hm := congrArg (fun t => G.mul (G.inv (h.val ⟨0, by decide⟩)) (G.mul t (h.val ⟨0, by decide⟩))) h0
      rw [← G.mul_assoc (G.inv _), ← G.mul_assoc (G.inv _), G.inv_mul, G.one_mul,
          G.mul_assoc, G.inv_mul, G.mul_one, ← G.mul_assoc, G.inv_mul, G.one_mul] at hm
      exact hm.symm
    have h12 : h.val ⟨1, by decide⟩ = h.val ⟨2, by decide⟩ := h1.symm
    rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
    match iv, jv with
    | 0, 0 => rfl
    | 0, 1 => exact h01
    | 0, 2 => exact h01.trans h12
    | 1, 0 => exact h01.symm
    | 1, 1 => rfl
    | 1, 2 => exact h12
    | 2, 0 => exact (h01.trans h12).symm
    | 2, 1 => exact h12.symm
    | 2, 2 => rfl

private theorem trefoil3_props :
    IsSingleComponent trefoil3Braid ∧ ¬ IsCyclicClosureGroup trefoil3Braid := by
  constructor
  · intro i j
    rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
    match iv, jv with
    | 0, 0 => exact ⟨0, rfl⟩
    | 0, 1 => exact ⟨1, rfl⟩
    | 0, 2 => exact ⟨2, rfl⟩
    | 1, 1 => exact ⟨0, rfl⟩
    | 1, 2 => exact ⟨1, rfl⟩
    | 1, 0 => exact ⟨2, rfl⟩
    | 2, 2 => exact ⟨0, rfl⟩
    | 2, 0 => exact ⟨1, rfl⟩
    | 2, 1 => exact ⟨2, rfl⟩
  · intro ⟨_, hc⟩
    let D3 := dihedralGrp 3 (by decide)
    let g : Fin 3 → D3.Carrier := fun i =>
      if i.val = 0 then (true, ⟨0, by decide⟩) else (true, ⟨1, by decide⟩)
    have hrel : ∀ i : Fin 3, evalWord D3 g (artinAct trefoil3Braid (fgGen i)).word = g i := by
      intro i
      have hfin : i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩ := by
        rcases i with ⟨iv, hiv⟩
        match iv with
        | 0 => exact Or.inl rfl
        | 1 => exact Or.inr (Or.inl rfl)
        | 2 => exact Or.inr (Or.inr rfl)
      rcases hfin with rfl | rfl | rfl <;>
        (rw [artinAct_word_eq, fgGen_word]; dsimp [trefoil3Braid];
         rw [evalWord_artinActWord_cons, evalWord_artinActWord_cons,
             evalWord_artinActWord_cons, evalWord_artinActWord_cons];
         apply Prod.ext; · decide
         apply Fin.ext; decide)
    have h01 := hc D3 ⟨g, hrel⟩ ⟨0, by decide⟩ ⟨1, by decide⟩
    dsimp [g] at h01
    have hv := congrArg (fun p => p.2.val) h01
    dsimp at hv; omega

private theorem figEight3_props :
    braidWrithe figEight3Braid = braidWrithe unknot3Braid ∧
    IsSingleComponent figEight3Braid ∧
    ¬ IsCyclicClosureGroup figEight3Braid := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i j
    rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
    match iv, jv with
    | 0, 0 => exact ⟨0, rfl⟩
    | 0, 2 => exact ⟨1, rfl⟩
    | 0, 1 => exact ⟨2, rfl⟩
    | 2, 2 => exact ⟨0, rfl⟩
    | 2, 1 => exact ⟨1, rfl⟩
    | 2, 0 => exact ⟨2, rfl⟩
    | 1, 1 => exact ⟨0, rfl⟩
    | 1, 0 => exact ⟨1, rfl⟩
    | 1, 2 => exact ⟨2, rfl⟩
  · intro ⟨_, hc⟩
    let D5 := dihedralGrp 5 (by decide)
    let g : Fin 3 → D5.Carrier := fun i =>
      if i.val = 0 then (true, ⟨0, by decide⟩)
      else if i.val = 1 then (true, ⟨1, by decide⟩)
      else (true, ⟨3, by decide⟩)
    have hrel : ∀ i : Fin 3, evalWord D5 g (artinAct figEight3Braid (fgGen i)).word = g i := by
      intro i
      have hfin : i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩ := by
        rcases i with ⟨iv, hiv⟩
        match iv with
        | 0 => exact Or.inl rfl
        | 1 => exact Or.inr (Or.inl rfl)
        | 2 => exact Or.inr (Or.inr rfl)
      rcases hfin with rfl | rfl | rfl <;>
        (rw [artinAct_word_eq, fgGen_word]; dsimp [figEight3Braid];
         rw [evalWord_artinActWord_cons, evalWord_artinActWord_cons,
             evalWord_artinActWord_cons, evalWord_artinActWord_cons];
         apply Prod.ext; · decide
         apply Fin.ext; decide)
    have h01 := hc D5 ⟨g, hrel⟩ ⟨0, by decide⟩ ⟨1, by decide⟩
    dsimp [g] at h01
    have hv := congrArg (fun p => p.2.val) h01
    dsimp at hv; omega

end OMA.P_mo_404480

/-! ## Assembly of `OMA.solution` -/

theorem OMA.solution : type_of% @OMA.S_mo_404480.main :=
  ⟨⟨fun h u => OMA.P_mo_404480.artinAct_braidEq h u,
    fun β u v =>
      ⟨OMA.P_mo_404480.artinAct_mul β u v,
       OMA.P_mo_404480.artinAct_one β,
       OMA.P_mo_404480.artinAct_inv β u,
       OMA.P_mo_404480.artinAct_inv_right β u,
       OMA.P_mo_404480.artinAct_inv_left β u,
       OMA.P_mo_404480.artinAct_boundaryLoop β⟩,
    OMA.P_mo_404480.b2_braidEq_nil_iff_artinAct⟩,
   ⟨fun β γ =>
      ⟨OMA.P_mo_404480.isSingleComponent_conj β γ,
       OMA.P_mo_404480.isCyclicClosureGroup_conj β γ⟩,
    fun pos β =>
      ⟨OMA.P_mo_404480.isSingleComponent_markovStab pos β,
       OMA.P_mo_404480.isCyclicClosureGroup_markovStab pos β⟩⟩,
   OMA.P_mo_404480.b2_characterization,
   fun hn β hfix => OMA.P_mo_404480.trivial_arc_act_not_unknot hn β hfix,
   ⟨OMA.P_mo_404480.unknot3_props.1,
    OMA.P_mo_404480.unknot3_props.2.1,
    OMA.P_mo_404480.unknot3_props.2.2,
    OMA.P_mo_404480.trefoil3_props.1,
    OMA.P_mo_404480.trefoil3_props.2,
    OMA.P_mo_404480.figEight3_props.1,
    OMA.P_mo_404480.figEight3_props.2.1,
    OMA.P_mo_404480.figEight3_props.2.2⟩⟩
