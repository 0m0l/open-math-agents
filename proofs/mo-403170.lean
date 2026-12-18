import OMAStatements.S_mo_403170

namespace OMA.P_mo_403170

open OMA.S_mo_403170

private lemma reachable_trans {k : Nat} {A B C : Ty}
    (h1 : Reachable k A B) (h2 : Reachable k B C) : Reachable k A C := by
  induction h1 with
  | refl => exact h2
  | step hs _ ih => exact .step hs (ih h2)

private lemma reachable_single {k : Nat} {A B : Ty} (h : SmallStep k A B) : Reachable k A B :=
  .step h .refl

private lemma reachable_mono {k1 k2 : Nat} (hk : k1 ≤ k2) {A B : Ty}
    (h : Reachable k1 A B) : Reachable k2 A B := by
  induction h with
  | refl => exact .refl
  | step hs _ ih =>
    rcases hs with ⟨f, hf⟩
    exact .step ⟨f, Nat.le_trans hf hk⟩ ih

private def ctxTy : List Ty → Ty
  | [] => .unit
  | A :: Γ => .prod A (ctxTy Γ)

private lemma step_assoc_l (S X Y : Ty) :
    SmallStep 18 (.prod (.prod S X) Y) (.prod S (.prod X Y)) := by
  refine ⟨.lam (.pair (.fst (.fst (.var .here)))
                      (.pair (.snd (.fst (.var .here))) (.snd (.var .here)))), ?_⟩
  simp [Term.size, Member.depth]

private lemma step_unit (S G : Ty) :
    SmallStep 18 S (.prod S (.arr G .unit)) := by
  refine ⟨.lam (.pair (.var .here) (.lam .tt)), ?_⟩
  simp [Term.size, Member.depth]

private lemma step_var_here (S A G : Ty) :
    SmallStep 18 S (.prod S (.arr (.prod A G) A)) := by
  refine ⟨.lam (.pair (.var .here) (.lam (.fst (.var .here)))), ?_⟩
  simp [Term.size, Member.depth]

private lemma step_var_there (S A B G : Ty) :
    SmallStep 18 (.prod S (.arr G A)) (.prod S (.arr (.prod B G) A)) := by
  refine ⟨.lam (.pair (.fst (.var .here))
                      (.lam (.app (.snd (.var (.there .here))) (.snd (.var .here))))), ?_⟩
  simp [Term.size, Member.depth]

private lemma step_curry (S G A B : Ty) :
    SmallStep 18 (.prod S (.arr (.prod A G) B)) (.prod S (.arr G (.arr A B))) := by
  refine ⟨.lam (.pair (.fst (.var .here))
                      (.lam (.lam (.app (.snd (.var (.there (.there .here))))
                                        (.pair (.var .here) (.var (.there .here))))))), ?_⟩
  simp [Term.size, Member.depth]

private lemma step_s_comb (S G A B : Ty) :
    SmallStep 18 (.prod S (.prod (.arr G (.arr A B)) (.arr G A))) (.prod S (.arr G B)) := by
  refine ⟨.lam (.pair (.fst (.var .here))
                      (.lam (.app (.app (.fst (.snd (.var (.there .here)))) (.var .here))
                                  (.app (.snd (.snd (.var (.there .here)))) (.var .here))))), ?_⟩
  simp [Term.size, Member.depth]

private lemma step_pair_comb (S G A B : Ty) :
    SmallStep 18 (.prod S (.prod (.arr G A) (.arr G B))) (.prod S (.arr G (.prod A B))) := by
  refine ⟨.lam (.pair (.fst (.var .here))
                      (.lam (.pair (.app (.fst (.snd (.var (.there .here)))) (.var .here))
                                   (.app (.snd (.snd (.var (.there .here)))) (.var .here))))), ?_⟩
  simp [Term.size, Member.depth]

private lemma step_fst_comb (S G A B : Ty) :
    SmallStep 18 (.prod S (.arr G (.prod A B))) (.prod S (.arr G A)) := by
  refine ⟨.lam (.pair (.fst (.var .here))
                      (.lam (.fst (.app (.snd (.var (.there .here))) (.var .here))))), ?_⟩
  simp [Term.size, Member.depth]

private lemma step_snd_comb (S G A B : Ty) :
    SmallStep 18 (.prod S (.arr G (.prod A B))) (.prod S (.arr G B)) := by
  refine ⟨.lam (.pair (.fst (.var .here))
                      (.lam (.snd (.app (.snd (.var (.there .here))) (.var .here))))), ?_⟩
  simp [Term.size, Member.depth]

private lemma step_eval_unit (A : Ty) :
    SmallStep 18 (.prod .unit (.arr .unit A)) A := by
  refine ⟨.lam (.app (.snd (.var .here)) .tt), ?_⟩
  simp [Term.size, Member.depth]

private lemma reach_var : ∀ {Γ A}, Member A Γ → (S : Ty) →
    Reachable 18 S (.prod S (.arr (ctxTy Γ) A))
  | _ :: _, _, .here, S => reachable_single (step_var_here S _ _)
  | _ :: _, _, .there m, S =>
    reachable_trans (reach_var m S) (reachable_single (step_var_there S _ _ _))

private lemma reach_term : ∀ {Γ A}, Term Γ A → (S : Ty) →
    Reachable 18 S (.prod S (.arr (ctxTy Γ) A))
  | _, _, .var m, S => reach_var m S
  | _, _, .tt, S => reachable_single (step_unit S _)
  | _, _, .lam e, S =>
    reachable_trans (reach_term e S) (reachable_single (step_curry S _ _ _))
  | _, _, .app f a, S =>
    reachable_trans (reachable_trans (reach_term f S) (reach_term a _))
      (reachable_trans (reachable_single (step_assoc_l S _ _)) (reachable_single (step_s_comb S _ _ _)))
  | _, _, .pair a b, S =>
    reachable_trans (reachable_trans (reach_term a S) (reach_term b _))
      (reachable_trans (reachable_single (step_assoc_l S _ _)) (reachable_single (step_pair_comb S _ _ _)))
  | _, _, .fst p, S =>
    reachable_trans (reach_term p S) (reachable_single (step_fst_comb S _ _ _))
  | _, _, .snd p, S =>
    reachable_trans (reach_term p S) (reachable_single (step_snd_comb S _ _ _))

private lemma le_one_add (n : Nat) : 1 ≤ 1 + n := Nat.le_add_right 1 n

private lemma term_size_pos : ∀ {Γ A} (t : Term Γ A), 1 ≤ t.size
  | _, _, .var m => le_one_add m.depth
  | _, _, .tt => Nat.le_refl 1
  | _, _, .lam t => le_one_add t.size
  | _, _, .app f a => Nat.le_trans (le_one_add f.size) (Nat.le_add_right _ a.size)
  | _, _, .pair a b => Nat.le_trans (le_one_add a.size) (Nat.le_add_right _ b.size)
  | _, _, .fst p => le_one_add p.size
  | _, _, .snd p => le_one_add p.size

private lemma two_le_one_add {n : Nat} (h : 1 ≤ n) : 2 ≤ 1 + n :=
  Nat.add_le_add_left h 1

private lemma three_le_one_add_add {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) : 3 ≤ 1 + m + n := by
  have h1 : 2 ≤ 1 + m := Nat.add_le_add_left hm 1
  exact Nat.add_le_add h1 hn

private lemma not_three_le_two (h : 3 ≤ 2) : False := nomatch h
private lemma not_two_le_one (h : 2 ≤ 1) : False := nomatch h

private lemma closed_prod_size_ge_two : ∀ {A B} (p : Term [] (.prod A B)), 2 ≤ p.size
  | _, _, .var m => nomatch m
  | _, _, .app f a => Nat.le_trans (by decide : 2 ≤ 3) (three_le_one_add_add (term_size_pos f) (term_size_pos a))
  | _, _, .pair a b => Nat.le_trans (by decide : 2 ≤ 3) (three_le_one_add_add (term_size_pos a) (term_size_pos b))
  | _, _, .fst q => two_le_one_add (term_size_pos q)
  | _, _, .snd q => two_le_one_add (term_size_pos q)

private lemma small_step_two_from_unit {B : Ty} (h : SmallStep 2 .unit B) : B = .unit := by
  rcases h with ⟨f, hf⟩
  cases f with
  | var m => cases m
  | lam body =>
    have hb : body.size ≤ 1 := Nat.le_of_add_le_add_left (a := 1) hf
    cases body with
    | var m =>
      cases m with
      | here => rfl
      | there m' => cases m'
    | tt => rfl
    | lam e => exact False.elim (not_two_le_one (Nat.le_trans (two_le_one_add (term_size_pos e)) hb))
    | app f1 a1 =>
      exact False.elim (not_two_le_one (Nat.le_trans (Nat.le_trans (by decide : 2 ≤ 3)
        (three_le_one_add_add (term_size_pos f1) (term_size_pos a1))) hb))
    | pair a1 b1 =>
      exact False.elim (not_two_le_one (Nat.le_trans (Nat.le_trans (by decide : 2 ≤ 3)
        (three_le_one_add_add (term_size_pos a1) (term_size_pos b1))) hb))
    | fst p1 => exact False.elim (not_two_le_one (Nat.le_trans (two_le_one_add (term_size_pos p1)) hb))
    | snd p1 => exact False.elim (not_two_le_one (Nat.le_trans (two_le_one_add (term_size_pos p1)) hb))
  | app f1 a1 =>
    exact False.elim (not_three_le_two (Nat.le_trans (three_le_one_add_add (term_size_pos f1) (term_size_pos a1)) hf))
  | fst p =>
    exact False.elim (not_three_le_two (Nat.le_trans (Nat.add_le_add_left (closed_prod_size_ge_two p) 1) hf))
  | snd p =>
    exact False.elim (not_three_le_two (Nat.le_trans (Nat.add_le_add_left (closed_prod_size_ge_two p) 1) hf))

private lemma reachable_two_from_unit {A B : Ty} (h : Reachable 2 A B) (hA : A = .unit) :
    B = .unit := by
  induction h with
  | refl => exact hA
  | step hs _ ih =>
    subst hA
    exact ih (small_step_two_from_unit hs)

private def evalTy : Ty → Prop
  | .atom _ => False
  | .unit => True
  | .prod A B => evalTy A ∧ evalTy B
  | .arr A B => evalTy A → evalTy B

private def evalCtx : List Ty → Prop
  | [] => True
  | A :: Γ => evalTy A ∧ evalCtx Γ

private lemma evalMember : ∀ {Γ A}, Member A Γ → evalCtx Γ → evalTy A
  | _ :: _, _, .here, h => h.1
  | _ :: _, _, .there m, h => evalMember m h.2

private lemma evalTerm : ∀ {Γ A}, Term Γ A → evalCtx Γ → evalTy A
  | _, _, .var m, h => evalMember m h
  | _, _, .tt, _ => trivial
  | _, _, .lam e, h => fun ha => evalTerm e ⟨ha, h⟩
  | _, _, .app f a, h => evalTerm f h (evalTerm a h)
  | _, _, .pair a b, h => ⟨evalTerm a h, evalTerm b h⟩
  | _, _, .fst p, h => (evalTerm p h).1
  | _, _, .snd p, h => (evalTerm p h).2

end OMA.P_mo_403170

theorem OMA.solution : type_of% @OMA.S_mo_403170.main := by
  have h18 : ∀ A : OMA.S_mo_403170.Ty,
      Nonempty (OMA.S_mo_403170.Term [] A) → OMA.S_mo_403170.Reachable 18 .unit A := by
    intro A ⟨t⟩
    exact OMA.P_mo_403170.reachable_trans
      (OMA.P_mo_403170.reach_term t .unit)
      (OMA.P_mo_403170.reachable_single (OMA.P_mo_403170.step_eval_unit A))
  refine ⟨h18, ?_, ?_, ?_, ?_⟩
  · intro A hA
    exact OMA.P_mo_403170.reachable_mono (by decide) (h18 A hA)
  · intro h
    have hEq := OMA.P_mo_403170.reachable_two_from_unit h rfl
    cases hEq
  · exact ⟨.lam (.lam (.lam (.app (.app (.var (.there (.there .here))) (.var .here))
                                  (.app (.var (.there .here)) (.var .here)))))⟩
  · intro ⟨t⟩
    exact OMA.P_mo_403170.evalTerm t trivial
