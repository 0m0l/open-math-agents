import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H1_R1

/-!
The input encoding supplies exactly three symbols per vertex. Counting these
symbols gives the last variable index. For each index in descending order,
the machine prepends the terminator, sign and first unary mark, then copies
the remaining marks while moving the counter to the empty input stack.
Restoring the counter leaves it one shorter for the next literal.
-/

namespace OMA.VertexClauses

open Turing ComplexityTheory BitstringEncoding

private def pushBit (b : Bool) (next : TM2.Stmt (fun _ : Fin 3 => Bool) (Fin 4) (Option Bool)) :
    TM2.Stmt (fun _ : Fin 3 => Bool) (Fin 4) (Option Bool) :=
  .push 2 (fun _ => false) (.push 2 (fun _ => b) (.push 2 (fun _ => true) next))

private def prog (q : Fin 4) : TM2.Stmt (fun _ : Fin 3 => Bool) (Fin 4) (Option Bool) :=
  if q = 0 then
    .pop 0 (fun _ o => o) <| .branch Option.isSome
      (.push 1 (fun _ => true) <| .load (fun _ => none) <| .goto fun _ => 0)
      (.goto fun _ => 1)
  else if q = 1 then
    .pop 1 (fun _ o => o) <| .branch Option.isSome
      (pushBit false <| pushBit true <| pushBit true <| .load (fun _ => none) <| .goto fun _ => 2)
      .halt
  else if q = 2 then
    .pop 1 (fun _ o => o) <| .branch Option.isSome
      (.push 0 (fun _ => true) <| pushBit true <| .load (fun _ => none) <| .goto fun _ => 2)
      (.goto fun _ => 3)
  else
    .pop 0 (fun _ o => o) <| .branch Option.isSome
      (.push 1 (fun _ => true) <| .load (fun _ => none) <| .goto fun _ => 3)
      (.goto fun _ => 1)

private abbrev M : FinTM2 :=
  { K := Fin 3
    k₀ := 0
    k₁ := 2
    Γ := fun _ => Bool
    Λ := Fin 4
    main := 0
    σ := Option Bool
    initialState := none
    m := prog }

private def tapes (a b c : List Bool) (i : Fin 3) :=
  if i = 0 then a else if i = 1 then b else c

private def cfg (q : Option (Fin 4)) (a b c : List Bool) : M.Cfg :=
  ⟨q, none, tapes a b c⟩

private def enc (x : List Bool) := bitEncode x

private lemma enc_cons (x : List Bool) (b : Bool) :
    enc (b :: x) = true :: b :: false :: enc x := rfl

private lemma scan_step (a b : List Bool) (v : Bool) :
    M.step (cfg (some 0) (v :: a) b []) = some (cfg (some 0) a (true :: b) []) := by
  show some (TM2.stepAux (prog 0) none (tapes (v :: a) b [])) = _
  simp [prog, TM2.stepAux, tapes, cfg]
  congr 2
  funext i
  fin_cases i <;> rfl

private lemma start_step (b x : List Bool) :
    M.step (cfg (some 1) [] (true :: b) (enc x)) =
      some (cfg (some 2) [] b (enc (true :: true :: false :: x))) := by
  show some (TM2.stepAux (prog 1) none (tapes [] (true :: b) (enc x))) = _
  simp [prog, pushBit, TM2.stepAux, tapes, cfg, enc_cons]
  congr 2
  funext i
  fin_cases i <;> rfl

private lemma scan_end (b : List Bool) :
    M.step (cfg (some 0) [] b []) = some (cfg (some 1) [] b []) := by
  show some (TM2.stepAux (prog 0) none (tapes [] b [])) = _
  simp [prog, TM2.stepAux, tapes, cfg]
  congr 2
  funext i
  fin_cases i <;> rfl

private lemma start_end (x : List Bool) :
    M.step (cfg (some 1) [] [] x) = some (cfg none [] [] x) := by
  show some (TM2.stepAux (prog 1) none (tapes [] [] x)) = _
  simp [prog, TM2.stepAux, tapes, cfg]
  congr 2
  funext i
  fin_cases i <;> rfl

private lemma copy_step (a b x : List Bool) :
    M.step (cfg (some 2) a (true :: b) (enc x)) = some (cfg (some 2) (true :: a) b (enc (true :: x))) := by
  show some (TM2.stepAux (prog 2) none (tapes a (true :: b) (enc x))) = _
  simp [prog, TM2.stepAux, tapes, cfg, pushBit, enc_cons]
  congr 2
  funext i
  fin_cases i <;> rfl

private lemma copy_end (a x : List Bool) :
    M.step (cfg (some 2) a [] x) = some (cfg (some 3) a [] x) := by
  show some (TM2.stepAux (prog 2) none (tapes a [] x)) = _
  simp [prog, TM2.stepAux, tapes, cfg]
  congr 2
  funext i
  fin_cases i <;> rfl

private lemma restore_step (a b x : List Bool) :
    M.step (cfg (some 3) (true :: a) b x) = some (cfg (some 3) a (true :: b) x) := by
  show some (TM2.stepAux (prog 3) none (tapes (true :: a) b x)) = _
  simp [prog, TM2.stepAux, tapes, cfg]
  congr 2
  funext i
  fin_cases i <;> rfl

private lemma restore_end (b x : List Bool) :
    M.step (cfg (some 3) [] b x) = some (cfg (some 1) [] b x) := by
  show some (TM2.stepAux (prog 3) none (tapes [] b x)) = _
  simp [prog, TM2.stepAux, tapes, cfg]
  congr 2
  funext i
  fin_cases i <;> rfl

/-- Exact elapsed time, with no padding after the halt instruction. -/
private def ticks (k : ℕ) (s t : M.Cfg) : Prop :=
  (flip bind M.step)^[k] (some s) = some t

private lemma join {i j : ℕ} {s t u : M.Cfg} (h : ticks i s t) (g : ticks j t u) :
    ticks (i+j) s u := by
  unfold ticks at *
  rw [add_comm, Function.iterate_add_apply, h, g]

private lemma single {s t : M.Cfg} (h : M.step s = some t) : ticks 1 s t := h

private def marks (k : ℕ) := List.replicate k true

private lemma scan (a : List Bool) (j : ℕ) :
    ticks (a.length+1) (cfg (some 0) a (marks j) [])
      (cfg (some 1) [] (marks (a.length+j)) []) := by
  induction a generalizing j with
  | nil =>
    rw [List.length_nil, zero_add j]
    exact single (scan_end _)
  | cons v a ih =>
    have h := join (single (scan_step a (marks j) v)) (ih (j+1))
    rw [List.length_cons, show a.length+1+j = a.length+(j+1) by omega,
      show a.length+1+1 = 1+(a.length+1) by omega]
    exact h

private lemma restore (k j : ℕ) (x : List Bool) :
    ticks (k+1) (cfg (some 3) (marks k) (marks j) x)
      (cfg (some 1) [] (marks (k+j)) x) := by
  induction k generalizing j with
  | zero =>
    rw [zero_add j]
    exact single (restore_end _ _)
  | succ k ih =>
    have h := join (single (restore_step (marks k) (marks j) x)) (ih (j+1))
    rw [show k.succ+j = k+(j+1) by omega, show k.succ+1 = 1+(k+1) by omega]
    exact h

private lemma copyMarks (k j : ℕ) (x : List Bool) :
    ticks (k+1) (cfg (some 2) (marks j) (marks k) (enc x))
      (cfg (some 3) (marks (k+j)) [] (enc (marks k ++ x))) := by
  induction k generalizing j x with
  | zero =>
    rw [zero_add j]
    exact single (copy_end _ _)
  | succ k ih =>
    have h := join (single (copy_step (marks j) (marks k) x)) (ih (j+1) (true :: x))
    have e : marks k ++ true :: x = marks (k+1) ++ x := by
      rw [← List.singleton_append, ← List.append_assoc]
      unfold marks
      rw [List.replicate_add]
      rfl
    rw [e] at h
    rw [show k.succ+j = k+(j+1) by omega, show k.succ+1 = 1+(k+1) by omega]
    exact h

private def lit (i : ℕ) := (true :: marks i) ++ [false]

private def block (u : ℕ) := lit (1+3*u) ++ lit (2+3*u) ++ lit (3+3*u)

private def stream (n : ℕ) := (List.range n).flatMap fun i => lit (i+1)

private lemma group_three (n : ℕ) :
    stream (3*n) = (List.range n).flatMap block := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, List.range_succ, List.flatMap_append, ← ih]
    simp only [stream, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc, block]
    rw [show 1+3*n = 3*n+1 by omega, show 2+3*n = 3*n+1+1 by omega,
      show 3+3*n = 3*n+1+1+1 by omega]

/-- With k marks left, prepend literals 1 through k to an arbitrary suffix. -/
private lemma emit (k : ℕ) (x : List Bool) :
    ticks ((k+1)^2) (cfg (some 1) [] (marks k) (enc x))
      (cfg none [] [] (enc (stream k ++ x))) := by
  induction k generalizing x with
  | zero => exact single (start_end _)
  | succ k ih =>
    have a := single (start_step (marks k) x)
    have b := copyMarks k 0 (true :: true :: false :: x)
    have e : marks k ++ true :: true :: false :: x = lit (k+1) ++ x := by
      have hm : marks (k+1+1) = marks k ++ [true,true] := by
        change List.replicate (k+2) true = _
        rw [List.replicate_add]
        rfl
      change _ = (marks (k+1+1) ++ [false]) ++ x
      rw [hm]
      simp
    rw [e] at b
    have c := restore k 0 (enc (lit (k+1) ++ x))
    have d := ih (lit (k+1) ++ x)
    have h := join (join (join a b) c) d
    rw [show (k.succ+1)^2 = 1+(k+1)+(k+1)+(k+1)^2 by rw [Nat.succ_eq_add_one]; ring]
    have hs : stream k.succ ++ x = stream k ++ (lit (k+1) ++ x) := by
      simp [stream, List.range_succ]
    rw [hs]
    exact h

private lemma input_size (x : List Bool) : (enc x).length = 3*x.length := by
  induction x with
  | nil => rfl
  | cons b t ih => rw [enc_cons]; simp only [List.length_cons, ih]; omega

private lemma init_eq (x : List Bool) : initList M x = cfg (some 0) x [] [] := by
  unfold initList cfg
  congr 1
  funext i
  change Fin 3 at i
  fin_cases i <;> rfl

private lemma halt_eq (x : List Bool) : haltList M x = cfg none [] [] x := by
  unfold haltList cfg
  congr 1
  funext i
  change Fin 3 at i
  fin_cases i <;> rfl

theorem timed : IsPolyTime (fun x : List Bool => (List.range x.length).flatMap block) := by
  refine ⟨{ tm := M
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + 1 + (Polynomial.X + 1)^2
            outputsFun := fun x => ?_ }⟩
  have run := join (scan (enc x) 0) (emit (enc x).length [])
  rw [List.append_nil, input_size, group_three] at run
  have io (z : List Bool) : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := List Bool)).encode z) = enc z := by
    change List.map id (enc z) = _
    exact List.map_id _
  rw [io, io]
  apply Classical.choice
  refine ⟨⟨⟨3*x.length+1+(3*x.length+1)^2, ?_⟩, ?_⟩⟩
  · rw [init_eq, Option.map_some, halt_eq]
    exact run
  · change _ ≤ (Polynomial.X + 1 + (Polynomial.X + 1)^2 : Polynomial ℕ).eval (enc x).length
    simp [input_size]

end OMA.VertexClauses

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H1_R1.H2
  dsimp only
  simp only [List.flatMap_map]
  exact OMA.VertexClauses.timed
