import OMAStatements.S_mo_510179
import Mathlib.Tactic
import Mathlib.Data.List.Perm.Basic

namespace OMA.Mo510179
open OMA.S_mo_510179

private theorem dual_dual (A : LLForm) : A.dual.dual = A := by
  induction A <;> simp_all [LLForm.dual]

private theorem lift_dual (c d : Nat) (A : LLForm) :
    llLift c d A.dual = (llLift c d A).dual := by
  induction A generalizing c <;> simp_all [llLift, LLForm.dual]
  all_goals split <;> rfl

private theorem subst_dual (k : Nat) (P : Bool → LLForm) (A : LLForm) :
    llSubst k P A.dual = (llSubst k P A).dual := by
  induction A generalizing k P <;> simp_all [llSubst, LLForm.dual]
  all_goals
    split
    · rfl
    · split <;> simp [LLForm.dual, dual_dual]

private theorem transLift (c d : Nat) (A : LKForm) :
    lkToLL (lkLift c d A) = llLift c d (lkToLL A) := by
  induction A generalizing c <;> simp_all [lkLift, lkToLL, llLift, lift_dual]
  split <;> rfl

private theorem openLift (k : Nat) (A : LLForm) :
    llSubst k (LLForm.var k) (llLift (k + 1) 1 A) = A := by
  induction A generalizing k <;> simp_all [llLift, llSubst]
  all_goals
    rename_i n b
    split <;> rename_i h
    · by_cases hn : n < k
      · simp [llSubst, hn]
      · have he : n = k := by omega
        simp [llSubst, he, LLForm.dual]
    · have hlt : ¬ n + 1 < k := by omega
      have he : ¬ n + 1 = k := by omega
      simp [llSubst, hlt, he]

private theorem permProof {Γ Δ : List LLForm} (h : Γ.Perm Δ) (Ξ : List LLForm)
    (p : LLProof (Ξ ++ Γ)) : LLProof (Ξ ++ Δ) := by
  induction h generalizing Ξ with
  | nil => exact p
  | cons a h ih =>
      simpa [List.append_assoc] using ih (Ξ ++ [a]) (by simpa [List.append_assoc] using p)
  | swap a b l => exact .exch p
  | trans h₁ h₂ ih₁ ih₂ => exact ih₂ Ξ (ih₁ Ξ p)

private theorem perm {Γ Δ : List LLForm} (h : Γ.Perm Δ) : LLProof Γ → LLProof Δ :=
  permProof h []

private theorem swap {A B : LLForm} {Γ : List LLForm}
    (p : LLProof (A :: B :: Γ)) : LLProof (B :: A :: Γ) :=
  LLProof.exch (Γ₁ := []) p

private theorem flipCtx {Γ Δ : List LLForm} (p : LLProof (Γ ++ Δ)) : LLProof (Δ ++ Γ) :=
  perm List.perm_append_comm p

private theorem cutRight {A : LLForm} {Γ Δ : List LLForm}
    (p : LLProof (A.dual :: Γ)) (q : LLProof (A :: Δ)) : LLProof (Γ ++ Δ) :=
  LLProof.cut A.dual p (by simpa only [dual_dual] using q)

private def Hom (A B : LLForm) : Prop := LLProof [A.dual, B]

private theorem homId (A : LLForm) : Hom A A := swap (.ax A)

private theorem homComp {A B C : LLForm} (p : Hom A B) (q : Hom B C) : Hom A C :=
  .cut B (swap p) q

private theorem homDual {A B : LLForm} (p : Hom A B) : Hom B.dual A.dual := by
  simpa only [Hom, dual_dual] using swap p

private theorem homWhy {A B : LLForm} (p : Hom A B) :
    Hom (.whynot A) (.whynot B) :=
  .bang (by trivial) (swap (.derel (swap p)))

private theorem homPar {A B C D : LLForm} (p : Hom A C) (q : Hom B D) :
    Hom (.par A B) (.par C D) :=
  have h : LLProof [.tens A.dual B.dual, C, D] := LLProof.tens (Γ := [C]) (Δ := [D]) p q
  swap (.par (LLProof.exch (Γ₁ := [C]) (swap h)))

private theorem homAll {A B : LLForm} (p : Hom A B) :
    Hom (.all A) (.all B) := by
  unfold Hom at *
  apply swap
  apply LLProof.all
  apply swap
  change LLProof (LLForm.ex (llLift 1 1 A.dual) :: [B])
  apply LLProof.ex (LLForm.var 0)
  rw [openLift]
  exact p

private theorem homInst (A : LLForm) (P : Bool → LLForm) :
    Hom (.all A) (llSubst 0 P A) := by
  apply LLProof.ex P
  rw [subst_dual]
  exact homId _

private theorem coal (A : LKForm) : LLProof [.bang (lkToLL A).dual, lkToLL A] := by
  induction A with
  | var n b =>
    exact .bang (by trivial) (.bang (by trivial) (swap (.derel (.ax (.var n b)))))
  | bot =>
    exact swap (.bot (.bang (by trivial) .one))
  | imp A B _ ih =>
    let X := (lkToLL A).dual
    let Y := lkToLL B
    change LLProof [.bang (.tens (.bang X.dual) Y.dual), .par (.whynot X) Y]
    have px : LLProof [.bang X.dual, .whynot X] := .bang (by trivial) (swap (.derel (.ax X)))
    have py : LLProof [Y.dual, .whynot Y] := swap (.derel (.ax Y))
    have h : LLProof [.bang (.tens (.bang X.dual) Y.dual), .whynot X, .whynot Y] :=
      .bang (by trivial) (LLProof.tens (Γ := [_]) (Δ := [_]) px py)
    have h' : LLProof [.bang (.tens (.bang X.dual) Y.dual), .whynot X, Y] := by
      have h' := cutRight (A := .whynot Y) ih (swap (LLProof.exch (Γ₁ := [_]) h))
      exact LLProof.exch (Γ₁ := [_]) (swap h')
    exact swap (.par (LLProof.exch (Γ₁ := [_]) (swap h')))
  | all A ih =>
    let T := lkToLL A
    let E := LLForm.ex (llLift 1 1 T.dual)
    have p : LLProof [E, .whynot T] := by
      apply LLProof.ex (LLForm.var 0)
      rw [openLift]
      exact swap (.derel (.ax T))
    have q : LLProof [T, .bang E] := cutRight (A := .whynot T) ih (swap (.bang (by trivial) p))
    apply swap
    apply LLProof.all
    exact q

private theorem eqWhy (A : LKForm) : Hom (.whynot (lkToLL A)) (lkToLL A) := coal A

private theorem toWhy (A : LLForm) : Hom A (.whynot A) := swap (.derel (.ax A))

private theorem substEquiv (k : Nat) (P : Bool → LKForm) (A : LKForm) :
    Hom (llSubst k (fun b => lkToLL (P b)) (lkToLL A)) (lkToLL (lkSubst k P A)) ∧
    Hom (lkToLL (lkSubst k P A)) (llSubst k (fun b => lkToLL (P b)) (lkToLL A)) := by
  induction A generalizing k P with
  | var n b =>
    simp only [lkToLL, llSubst, lkSubst]
    by_cases h : n < k
    · simp [h, homId, lkToLL]
    · by_cases he : n = k
      · simp [he, eqWhy, toWhy]
      · simp [h, he, homId, lkToLL]
  | bot => exact ⟨homId _, homId _⟩
  | imp A B ia ib =>
    simp only [lkToLL, llSubst, subst_dual, lkSubst]
    exact ⟨homPar (homWhy (homDual (ia k P).2)) (ib k P).1,
      homPar (homWhy (homDual (ia k P).1)) (ib k P).2⟩
  | all A ih =>
    simp only [lkToLL, llSubst, lkSubst]
    have h := ih (k + 1) (fun b => lkLift 0 1 (P b))
    simp only [transLift] at h
    exact ⟨homAll h.1, homAll h.2⟩

private def ctx (Γ : List LKForm) : List LLForm :=
  Γ.map (fun A => .whynot (lkToLL A).dual)

private theorem ctxWhy (Γ : List LKForm) : AllWhynot (ctx Γ) := by
  induction Γ with
  | nil => trivial
  | cons _ _ ih => exact ih

private theorem ctxContract (Γ : List LKForm) (Ξ : List LLForm)
    (p : LLProof (Ξ ++ ctx Γ ++ ctx Γ)) : LLProof (Ξ ++ ctx Γ) := by
  induction Γ generalizing Ξ with
  | nil => simpa [ctx] using p
  | cons A Γ ih =>
    let X := LLForm.whynot (lkToLL A).dual
    change LLProof (Ξ ++ X :: ctx Γ)
    change LLProof ((Ξ ++ X :: ctx Γ) ++ X :: ctx Γ) at p
    have h₁ : LLProof ((Ξ ++ [X, X]) ++ (ctx Γ ++ ctx Γ)) := by
      have h := permProof (List.Perm.cons X
        ((List.perm_append_comm (l₁ := ctx Γ) (l₂ := [X])).append_right (ctx Γ))) Ξ
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        h (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using p)
    have h₂ : LLProof (Ξ ++ X :: X :: ctx Γ) := by
      simpa [List.append_assoc] using ih (Ξ ++ [X,X]) (by simpa [List.append_assoc] using h₁)
    exact perm (List.perm_append_comm (l₁ := X :: ctx Γ) (l₂ := Ξ)) <|
      .contr (perm (List.perm_append_comm (l₁ := Ξ) (l₂ := X :: X :: ctx Γ)) h₂)

private theorem classicalAx {Γ : List LKForm} {A : LKForm} (h : A ∈ Γ) :
    LLProof (lkToLL A :: ctx Γ) := by
  induction Γ with
  | nil => simp at h
  | cons B Γ ih =>
    rcases List.mem_cons.mp h with rfl | h
    · clear ih
      induction Γ with
      | nil => exact swap (.derel (homId (lkToLL A)))
      | cons C Γ ih' =>
        exact LLProof.exch (Γ₁ := [lkToLL A]) (swap (.wk _ (ih' List.mem_cons_self)))
    · exact swap (.wk _ (ih h))

private theorem dneAux (A : LKForm) : LLProof [.bang (lkToLL (lkNot A)), lkToLL A] := by
  let T := lkToLL A
  have p : LLProof [.whynot T.dual, .whynot T] := .derel (swap (.derel (.ax T)))
  have q : LLProof [.par (.whynot T.dual) .bot, .whynot T] := .par (swap (.bot p))
  exact flipCtx (Γ := [T]) (Δ := [_]) (cutRight (A := .whynot T) (coal A) (swap (.bang (by trivial) q)))

private theorem classicalSound {Γ : List LKForm} {A : LKForm} (p : LKProof Γ A) :
    LLProof (lkToLL A :: ctx Γ) := by
  induction p with
  | ax h => exact classicalAx h
  | impI p ih => exact .par (swap ih)
  | @impE Γ A B p q ihp ihq =>
    let T := lkToLL A
    let U := lkToLL B
    let F := lkToLL (.imp A B)
    have h : LLProof (F.dual :: (ctx Γ ++ [U])) := by
      change LLProof (.tens (.bang T.dual.dual) U.dual :: _)
      rw [dual_dual]
      exact .tens (.bang (ctxWhy Γ) ihq) (homId U)
    have h' := LLProof.cut F ihp h
    exact ctxContract Γ [U] (by
      rw [← List.append_assoc] at h'
      exact flipCtx (Γ := ctx Γ ++ ctx Γ) (Δ := [U]) h')
  | @dne Γ A p ih =>
    have h : LLProof (.whynot (lkToLL (lkNot A)).dual :: ctx Γ) := LLProof.cut .one .one ih
    exact cutRight (A := .whynot (lkToLL (lkNot A)).dual)
      (by simpa only [LLForm.dual, dual_dual] using dneAux A) h
  | @allI Γ A p ih =>
    apply LLProof.all
    simpa only [ctx, List.map_map, Function.comp_def, transLift, llLift, lift_dual] using ih
  | @allE Γ A P p ih =>
    exact cutRight
      (homComp (homInst (lkToLL A) (fun b => lkToLL (P b))) (substEquiv 0 P A).1) ih

private theorem classicalDNE (A : LKForm) : LKProof [] (lkDNE A) :=
  .impI (.dne A (LKProof.impE (A := lkNot A) (.ax (by simp [lkNot])) (.ax (by simp [lkNot]))))

private theorem witnessProof (Γ : List LKForm) :
    LKProof Γ (lkOr (witnessP false) (witnessP true)) :=
  .impI (.ax (by simp [witnessP]))

private theorem exampleProof : LKProof [] exExample := by
  apply LKProof.impI
  let B := lkOr (.var 0 false) (.var 0 true)
  have h : LKProof [.all (lkNot B)] (.all (lkNot B)) := .ax (by simp)
  have hi := LKProof.allE witnessP h
  exact LKProof.impE hi (witnessProof _)

private theorem witnessLL :
    LLProof [.bang (.par (.whynot (.var 0 false)) (.whynot (.bang (.nvar 0 false))))] :=
  .bang (by trivial) (.par (swap (.derel (.bang (by trivial) (swap (.derel (.ax (.var 0 false))))))))

private theorem exampleLL :
    LLProof [.whynot (.ex (.bang (.par (.whynot (.var 0 false)) (.whynot (.var 0 true)))))] := by
  apply LLProof.derel
  apply LLProof.ex (fun b => if b then .bang (.nvar 0 false) else .var 0 false)
  exact witnessLL

private theorem liftEval (A : LLForm) (c : Nat) (ρ σ : Nat → Bool → Q4)
    (h : ∀ n b, σ n b = ρ (if n < c then n else n + 1) b) :
    evalLL ρ (llLift c 1 A) = evalLL σ A := by
  induction A generalizing c ρ σ with
  | var n b | nvar n b =>
    by_cases hn : n < c <;> simp [llLift, evalLL, h, hn]
  | all A ih | ex A ih =>
    have he (x : Bool → Q4) : evalLL (envCons x ρ) (llLift (c + 1) 1 A) =
        evalLL (envCons x σ) A := by
      apply ih
      intro n b
      cases n with
      | zero => simp [envCons]
      | succ n =>
        by_cases hn : n < c
        · have hn' : n + 1 < c + 1 := by omega
          simp [hn', envCons, h, hn]
        · have hn' : ¬ n + 1 < c + 1 := by omega
          simp [hn', envCons, h, hn]
    simp only [llLift, evalLL, he]
  | _ => simp only [llLift, evalLL] <;> congr 1 <;> solve_by_elim

private theorem meetJoinDual (l : List α) (f : α → Q4) :
    q4Dual (l.foldr (fun x z => q4And (f x) z) (true, true)) =
      l.foldr (fun x z => q4Or (q4Dual (f x)) z) (false, false) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.foldr_cons, ← ih]
    generalize f x = a
    generalize l.foldr (fun x z => q4And (f x) z) (true, true) = b
    obtain ⟨a₁, a₂⟩ := a
    obtain ⟨b₁, b₂⟩ := b
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> rfl

private theorem joinMeetDual (l : List α) (f : α → Q4) :
    q4Dual (l.foldr (fun x z => q4Or (f x) z) (false, false)) =
      l.foldr (fun x z => q4And (q4Dual (f x)) z) (true, true) := by
  have h := congrArg q4Dual (meetJoinDual l (fun x => q4Dual (f x)))
  have inv (x : Q4) : q4Dual (q4Dual x) = x := by simp [q4Dual]
  simpa only [inv] using h.symm

private theorem evalDual (A : LLForm) (ρ : Nat → Bool → Q4) :
    evalLL ρ A.dual = q4Dual (evalLL ρ A) := by
  induction A generalizing ρ with
  | all A ih => simp only [LLForm.dual, evalLL, meetJoinDual, ih]
  | ex A ih => simp only [LLForm.dual, evalLL, joinMeetDual, ih]
  | _ => simp [LLForm.dual, evalLL, *, q4Dual, q4And, q4Or, q4Bang, q4Whynot,
      Bool.not_and, Bool.not_or]

private theorem substEval (A : LLForm) (k : Nat) (P : Bool → LLForm)
    (ρ σ : Nat → Bool → Q4)
    (h : ∀ n b, σ n b = if n < k then ρ n b else if n = k then evalLL ρ (P b) else ρ (n - 1) b) :
    evalLL ρ (llSubst k P A) = evalLL σ A := by
  induction A generalizing k P ρ σ with
  | var n b | nvar n b =>
    by_cases hn : n < k <;> by_cases he : n = k <;>
      simp [llSubst, evalLL, evalDual, h, hn, he]
  | all A ih | ex A ih =>
    have he (x : Bool → Q4) :
        evalLL (envCons x ρ) (llSubst (k + 1) (fun b => llLift 0 1 (P b)) A) =
        evalLL (envCons x σ) A := by
      apply ih
      intro n b
      cases n with
      | zero => simp [envCons]
      | succ n =>
        have hl : evalLL (envCons x ρ) (llLift 0 1 (P b)) = evalLL ρ (P b) :=
          liftEval _ _ _ _ (by simp [envCons])
        by_cases hn : n < k
        · have hn' : n + 1 < k + 1 := by omega
          simp [hn', envCons, h, hn]
        · by_cases he : n = k
          · simp [he, envCons, h, hl]
          · have hn' : ¬ n + 1 < k + 1 := by omega
            have he' : ¬ n + 1 = k + 1 := by omega
            have hz : n - 1 + 1 = n := by omega
            simp only [hn', he', if_false, Nat.add_sub_cancel]
            rw [← hz]
            simp [envCons, h, hn, he, hz]
    simp only [llSubst, evalLL, he]
  | _ => simp only [llSubst, evalLL] <;> congr 1 <;> solve_by_elim

private theorem orAssoc : ∀ a b c : Q4, q4Or (q4Or a b) c = q4Or a (q4Or b c) := by decide
private theorem orComm : ∀ a b : Q4, q4Or a b = q4Or b a := by decide
private theorem orTrue : ∀ a : Q4, q4Or a (true, true) = (true, true) := by decide
private theorem orFalse : ∀ a : Q4, q4Or a (false, false) = a := by decide
private theorem orLeftTrue : ∀ a : Q4, q4Or (true, true) a = (true, true) := by decide
private theorem orLeftFalse : ∀ a : Q4, q4Or (false, false) a = a := by decide

private theorem seqAppend (ρ : Nat → Bool → Q4) (Γ Δ : List LLForm) :
    evalSeq ρ (Γ ++ Δ) = q4Or (evalSeq ρ Γ) (evalSeq ρ Δ) := by
  induction Γ with
  | nil => exact (orLeftFalse _).symm
  | cons A Γ ih => simp only [List.cons_append, evalSeq, ih, orAssoc]

private theorem seqDiagonal {Γ : List LLForm} (h : AllWhynot Γ) (ρ : Nat → Bool → Q4) :
    (evalSeq ρ Γ).1 = (evalSeq ρ Γ).2 := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih =>
    cases A <;> try contradiction
    simp only [evalSeq, evalLL, q4Or, q4Whynot, ih h]

private theorem seqLift (Γ : List LLForm) (ρ : Nat → Bool → Q4) (x : Bool → Q4) :
    evalSeq (envCons x ρ) (Γ.map (llLift 0 1)) = evalSeq ρ Γ := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih =>
    simp only [List.map_cons, evalSeq, ih, liftEval A 0 (envCons x ρ) ρ (by simp [envCons])]

private theorem predMem (x : Bool → Q4) : x ∈ allPred4 := by
  have memQ (q : Q4) : q ∈ allQ4 := by
    obtain ⟨a, b⟩ := q
    cases a <;> cases b <;> simp [allQ4]
  apply List.mem_flatMap.mpr
  refine ⟨x false, memQ _, List.mem_map.mpr ⟨x true, memQ _, ?_⟩⟩
  funext b
  cases b <;> rfl

private theorem tensValid : ∀ a b g d : Q4,
    q4Or a g = (true, true) → q4Or b d = (true, true) →
    q4Or (q4And a b) (q4Or g d) = (true, true) := by decide

private theorem withValid : ∀ a b g : Q4,
    q4Or a g = (true, true) → q4Or b g = (true, true) →
    q4Or (q4And a b) g = (true, true) := by decide

private theorem plusValid : ∀ a b g : Q4,
    (q4Or a g = (true, true) ∨ q4Or b g = (true, true)) →
    q4Or (q4Or a b) g = (true, true) := by decide

private theorem bangValid : ∀ a g : Q4, g.1 = g.2 →
    q4Or a g = (true, true) → q4Or (q4Bang a) g = (true, true) := by decide

private theorem contrValid : ∀ a g : Q4, q4Or a (q4Or a g) = q4Or a g := by decide

private theorem derelValid : ∀ a g : Q4,
    q4Or a g = (true, true) → q4Or (q4Whynot a) g = (true, true) := by decide

private theorem cutValid : ∀ a g d : Q4,
    q4Or a g = (true, true) → q4Or (q4Dual a) d = (true, true) →
    q4Or g d = (true, true) := by decide

private theorem axValid : ∀ a : Q4, q4Or a (q4Dual a) = (true, true) := by decide

private theorem foldMeet {l : List α} {f : α → Q4} {g : Q4}
    (h : ∀ x ∈ l, q4Or (f x) g = (true, true)) :
    q4Or (l.foldr (fun x z => q4And (f x) z) (true, true)) g = (true, true) := by
  induction l with
  | nil => exact orLeftTrue _
  | cons a l ih =>
    exact withValid _ _ _ (h a (by simp)) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

private theorem foldJoin {l : List α} {f : α → Q4} {g : Q4} {x : α}
    (hx : x ∈ l) (h : q4Or (f x) g = (true, true)) :
    q4Or (l.foldr (fun x z => q4Or (f x) z) (false, false)) g = (true, true) := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl | hm
    · exact plusValid _ _ _ (.inl h)
    · exact plusValid _ _ _ (.inr (ih hm))

private theorem llSound {Γ : List LLForm} (p : LLProof Γ) (ρ : Nat → Bool → Q4) :
    evalSeq ρ Γ = (true, true) := by
  induction p generalizing ρ with
  | ax A => simpa only [evalSeq, evalDual, orFalse] using axValid (evalLL ρ A)
  | exch p ih =>
    simpa only [seqAppend, evalSeq, ← orAssoc, orComm (evalLL ρ _) (evalLL ρ _)] using ih ρ
  | one => rfl
  | bot p ih => simpa only [evalSeq, evalLL, orLeftFalse] using ih ρ
  | top Γ => exact orLeftTrue _
  | tens p q ihp ihq =>
    simp only [evalSeq, evalLL, seqAppend]
    exact tensValid _ _ _ _ (ihp ρ) (ihq ρ)
  | par p ih => simpa only [evalSeq, evalLL, orAssoc] using ih ρ
  | withR p q ihp ihq => exact withValid _ _ _ (ihp ρ) (ihq ρ)
  | plusL p ih => exact plusValid _ _ _ (.inl (ih ρ))
  | plusR p ih => exact plusValid _ _ _ (.inr (ih ρ))
  | bang h p ih => exact bangValid _ _ (seqDiagonal h ρ) (ih ρ)
  | wk A p ih => simp only [evalSeq, ih, orTrue]
  | contr p ih => simpa only [evalSeq, contrValid] using ih ρ
  | derel p ih => exact derelValid _ _ (ih ρ)
  | all p ih =>
    apply foldMeet
    intro x _
    simpa only [evalSeq, seqLift] using ih (envCons x ρ)
  | @ex Γ A P p ih =>
    let x := fun b => evalLL ρ (P b)
    have h := substEval A 0 P ρ (envCons x ρ) (by intro n b; cases n <;> rfl)
    exact foldJoin (predMem x) (by simpa only [evalSeq, h] using ih ρ)
  | cut A p q ihp ihq =>
    rw [seqAppend]
    exact cutValid _ _ _ (ihp ρ) (by simpa only [evalSeq, evalDual] using ihq ρ)

private theorem naiveFailures :
    (¬ LLProof [.plus (.bang (.var 0 false)) (.bang (.nvar 0 false))]) ∧
    (¬ LLProof [.whynot (.plus (.bang (.var 0 false)) (.bang (.nvar 0 false)))]) ∧
    (¬ LLProof [.whynot (.plus (.bang (.var 0 false)) (.bang (.bang (.nvar 0 false))))]) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro p <;>
    have h := llSound p (fun _ _ => (true, false)) <;>
    change (false, false) = (true, true) at h <;> contradiction

end OMA.Mo510179

open OMA.S_mo_510179 OMA.Mo510179

theorem OMA.solution : type_of% @OMA.S_mo_510179.main := by
  refine ⟨⟨fun _ p ρ => llSound p ρ, naiveFailures⟩,
    ⟨coal, substEquiv, fun A => classicalSound (classicalDNE A)⟩,
    fun _ _ p => classicalSound p, ?_⟩
  exact ⟨witnessProof [], exampleProof, classicalSound exampleProof, witnessLL, exampleLL⟩
