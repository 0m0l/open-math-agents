import OMAReductions.R_ComplexityTheory_P_ne_NP_R16_H3_R1

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R16.H3.R1.H2`

We construct a 6-stack `FinTM2` computing the guarded tally-unpacking map
```
fun z : List Bool =>
  match undelimit z with
  | none => [false]
  | some (x, pad) =>
      let n := x.foldr (fun b acc => 2 * acc + cond b 2 1) 0
      if n ≤ pad.length then List.replicate n true else [false]
```
in `O(|z|^2)` steps.
-/

namespace OMA.PneNPR16H3R1H2

open Computability Turing ComplexityTheory BitstringEncoding StateTransition

private inductive Lab
  | parseX
  | parseXBit
  | readPad
  | mainLoop
  | dblMove
  | dblPush
  | addBit
  | drainPadSuccess
  | emitTrue
  | drainX
  | drainPad
  | drainU
  | drainTmp
  deriving DecidableEq

private instance : Fintype Lab where
  elems := {.parseX, .parseXBit, .readPad, .mainLoop, .dblMove, .dblPush, .addBit,
    .drainPadSuccess, .emitTrue, .drainX, .drainPad, .drainU, .drainTmp}
  complete := by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> simp

private abbrev Stk := Fin 6 → List Bool

private def mkStk (s0 s1 s2 s3 s4 s5 : List Bool) : Stk
  | ⟨0, _⟩ => s0
  | ⟨1, _⟩ => s1
  | ⟨2, _⟩ => s2
  | ⟨3, _⟩ => s3
  | ⟨4, _⟩ => s4
  | ⟨5, _⟩ => s5

@[simp] private lemma mkStk_0 (s0 s1 s2 s3 s4 s5 : List Bool) :
    mkStk s0 s1 s2 s3 s4 s5 0 = s0 := rfl
@[simp] private lemma mkStk_1 (s0 s1 s2 s3 s4 s5 : List Bool) :
    mkStk s0 s1 s2 s3 s4 s5 1 = s1 := rfl
@[simp] private lemma mkStk_2 (s0 s1 s2 s3 s4 s5 : List Bool) :
    mkStk s0 s1 s2 s3 s4 s5 2 = s2 := rfl
@[simp] private lemma mkStk_3 (s0 s1 s2 s3 s4 s5 : List Bool) :
    mkStk s0 s1 s2 s3 s4 s5 3 = s3 := rfl
@[simp] private lemma mkStk_4 (s0 s1 s2 s3 s4 s5 : List Bool) :
    mkStk s0 s1 s2 s3 s4 s5 4 = s4 := rfl
@[simp] private lemma mkStk_5 (s0 s1 s2 s3 s4 s5 : List Bool) :
    mkStk s0 s1 s2 s3 s4 s5 5 = s5 := rfl

open Turing.TM2.Stmt in
private def tallyProg : Lab → TM2.Stmt (fun _ : Fin 6 => Bool) Lab (Bool × Option Bool)
  | .parseX =>
    peek 0 (fun _ o => (false, o)) <|
    branch (fun v => v.2.isSome)
      (pop 0 (fun _ _ => (false, none)) <|
       pop 0 (fun _ o => (false, o)) <|
       pop 0 (fun v _ => v) <|
       branch (fun v => v.2.getD false)
         (load (fun _ => (false, none)) (goto fun _ => .parseXBit))
         (load (fun _ => (false, none)) (goto fun _ => .readPad)))
      (load (fun _ => (false, none)) (goto fun _ => .drainX))
  | .parseXBit =>
    peek 0 (fun _ o => (false, o)) <|
    branch (fun v => v.2.isSome)
      (pop 0 (fun _ _ => (false, none)) <|
       pop 0 (fun _ o => (false, o)) <|
       pop 0 (fun v _ => v) <|
       push 1 (fun v => v.2.getD false) <|
       load (fun _ => (false, none)) (goto fun _ => .parseX))
      (load (fun _ => (false, none)) (goto fun _ => .drainX))
  | .readPad =>
    peek 0 (fun _ o => (false, o)) <|
    branch (fun v => v.2.isSome)
      (pop 0 (fun _ _ => (false, none)) <|
       pop 0 (fun _ _ => (false, none)) <|
       pop 0 (fun _ _ => (false, none)) <|
       push 2 (fun _ => true) <|
       goto fun _ => .readPad)
      (load (fun _ => (false, none)) (goto fun _ => .mainLoop))
  | .mainLoop =>
    pop 1 (fun _ o => (false, o)) <|
    branch (fun v => v.2.isSome)
      (load (fun v => (v.2.getD false, none)) (goto fun _ => .dblMove))
      (load (fun _ => (false, none)) (goto fun _ => .drainPadSuccess))
  | .dblMove =>
    peek 3 (fun v o => (v.1, o)) <|
    branch (fun v => v.2.isSome)
      (pop 3 (fun v _ => (v.1, none)) <|
       push 4 (fun _ => true) <|
       goto fun _ => .dblMove)
      (load (fun v => (v.1, none)) (goto fun _ => .dblPush))
  | .dblPush =>
    peek 4 (fun v o => (v.1, o)) <|
    branch (fun v => v.2.isSome)
      (peek 2 (fun v o => (v.1, o)) <|
       branch (fun v => v.2.isSome)
         (pop 4 (fun v _ => v) <|
          pop 2 (fun v _ => (v.1, none)) <|
          push 3 (fun _ => true) <|
          push 3 (fun _ => true) <|
          goto fun _ => .dblPush)
         (load (fun _ => (false, none)) (goto fun _ => .drainX)))
      (load (fun v => (v.1, none)) (goto fun _ => .addBit))
  | .addBit =>
    peek 2 (fun v o => (v.1, o)) <|
    branch (fun v => v.2.isSome)
      (pop 2 (fun v _ => (v.1, none)) <|
       push 3 (fun _ => true) <|
       branch (fun v => v.1)
         (load (fun _ => (false, none)) (goto fun _ => .addBit))
         (load (fun _ => (false, none)) (goto fun _ => .mainLoop)))
      (load (fun _ => (false, none)) (goto fun _ => .drainX))
  | .drainPadSuccess =>
    peek 2 (fun _ o => (false, o)) <|
    branch (fun v => v.2.isSome)
      (pop 2 (fun _ _ => (false, none)) (goto fun _ => .drainPadSuccess))
      (load (fun _ => (false, none)) (goto fun _ => .emitTrue))
  | .emitTrue =>
    peek 3 (fun _ o => (false, o)) <|
    branch (fun v => v.2.isSome)
      (pop 3 (fun _ _ => (false, none)) <|
       push 5 (fun _ => false) <|
       push 5 (fun _ => true) <|
       push 5 (fun _ => true) <|
       goto fun _ => .emitTrue)
      (load (fun _ => (false, none)) halt)
  | .drainX =>
    peek 1 (fun _ o => (false, o)) <|
    branch (fun v => v.2.isSome)
      (pop 1 (fun _ _ => (false, none)) (goto fun _ => .drainX))
      (load (fun _ => (false, none)) (goto fun _ => .drainPad))
  | .drainPad =>
    peek 2 (fun _ o => (false, o)) <|
    branch (fun v => v.2.isSome)
      (pop 2 (fun _ _ => (false, none)) (goto fun _ => .drainPad))
      (load (fun _ => (false, none)) (goto fun _ => .drainU))
  | .drainU =>
    peek 3 (fun _ o => (false, o)) <|
    branch (fun v => v.2.isSome)
      (pop 3 (fun _ _ => (false, none)) (goto fun _ => .drainU))
      (load (fun _ => (false, none)) (goto fun _ => .drainTmp))
  | .drainTmp =>
    peek 4 (fun _ o => (false, o)) <|
    branch (fun v => v.2.isSome)
      (pop 4 (fun _ _ => (false, none)) (goto fun _ => .drainTmp))
      (push 5 (fun _ => false) <|
       push 5 (fun _ => false) <|
       push 5 (fun _ => true) <|
       load (fun _ => (false, none)) halt)

private def tallyTM : FinTM2 where
  K := Fin 6
  k₀ := 0
  k₁ := 5
  Γ _ := Bool
  Λ := Lab
  main := .parseX
  σ := Bool × Option Bool
  initialState := (false, none)
  m := tallyProg

private abbrev TCfg := TM2.Cfg (fun _ : Fin 6 => Bool) Lab (Bool × Option Bool)

private abbrev mkCfg (l : Option Lab) (v : Bool × Option Bool)
    (s0 s1 s2 s3 s4 s5 : List Bool) : TCfg :=
  ⟨l, v, mkStk s0 s1 s2 s3 s4 s5⟩

@[simp] private lemma update_mkStk_0 {inst : DecidableEq (Fin 6)} (s0 s1 s2 s3 s4 s5 s0' : List Bool) :
    @Function.update (Fin 6) (fun _ => List Bool) inst (mkStk s0 s1 s2 s3 s4 s5) 0 s0' =
    mkStk s0' s1 s2 s3 s4 s5 := by
  funext k; fin_cases k <;> dsimp only [Function.update, mkStk] <;> split_ifs with h <;>
    first | rfl | exact absurd rfl h | cases h

@[simp] private lemma update_mkStk_1 {inst : DecidableEq (Fin 6)} (s0 s1 s2 s3 s4 s5 s1' : List Bool) :
    @Function.update (Fin 6) (fun _ => List Bool) inst (mkStk s0 s1 s2 s3 s4 s5) 1 s1' =
    mkStk s0 s1' s2 s3 s4 s5 := by
  funext k; fin_cases k <;> dsimp only [Function.update, mkStk] <;> split_ifs with h <;>
    first | rfl | exact absurd rfl h | cases h

@[simp] private lemma update_mkStk_2 {inst : DecidableEq (Fin 6)} (s0 s1 s2 s3 s4 s5 s2' : List Bool) :
    @Function.update (Fin 6) (fun _ => List Bool) inst (mkStk s0 s1 s2 s3 s4 s5) 2 s2' =
    mkStk s0 s1 s2' s3 s4 s5 := by
  funext k; fin_cases k <;> dsimp only [Function.update, mkStk] <;> split_ifs with h <;>
    first | rfl | exact absurd rfl h | cases h

@[simp] private lemma update_mkStk_3 {inst : DecidableEq (Fin 6)} (s0 s1 s2 s3 s4 s5 s3' : List Bool) :
    @Function.update (Fin 6) (fun _ => List Bool) inst (mkStk s0 s1 s2 s3 s4 s5) 3 s3' =
    mkStk s0 s1 s2 s3' s4 s5 := by
  funext k; fin_cases k <;> dsimp only [Function.update, mkStk] <;> split_ifs with h <;>
    first | rfl | exact absurd rfl h | cases h

@[simp] private lemma update_mkStk_4 {inst : DecidableEq (Fin 6)} (s0 s1 s2 s3 s4 s5 s4' : List Bool) :
    @Function.update (Fin 6) (fun _ => List Bool) inst (mkStk s0 s1 s2 s3 s4 s5) 4 s4' =
    mkStk s0 s1 s2 s3 s4' s5 := by
  funext k; fin_cases k <;> dsimp only [Function.update, mkStk] <;> split_ifs with h <;>
    first | rfl | exact absurd rfl h | cases h

@[simp] private lemma update_mkStk_5 {inst : DecidableEq (Fin 6)} (s0 s1 s2 s3 s4 s5 s5' : List Bool) :
    @Function.update (Fin 6) (fun _ => List Bool) inst (mkStk s0 s1 s2 s3 s4 s5) 5 s5' =
    mkStk s0 s1 s2 s3 s4 s5' := by
  funext k; fin_cases k <;> dsimp only [Function.update, mkStk] <;> split_ifs with h <;>
    first | rfl | exact absurd rfl h | cases h

private def stepIter (t : ℕ) (c : TCfg) : Option TCfg :=
  (fun o => Option.bind o (TM2.step tallyProg))^[t] (some c)

private lemma stepIter_zero (c : TCfg) : stepIter 0 c = some c := rfl

private lemma stepIter_succ (t : ℕ) (c c' : TCfg) (h : TM2.step tallyProg c = some c') :
    stepIter (t + 1) c = stepIter t c' := by
  simp only [stepIter, Function.iterate_succ_apply, Option.bind_some, h]

private lemma stepIter_add (t1 t2 : ℕ) (c c1 : TCfg) (h : stepIter t1 c = some c1) :
    stepIter (t1 + t2) c = stepIter t2 c1 := by
  unfold stepIter at h ⊢
  rw [add_comm, Function.iterate_add_apply, h]

private lemma bitEncode_list_cons (b : Bool) (t : List Bool) :
    bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl

private lemma bitEncode_list_nil : bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_list_len (z : List Bool) : (bitEncode z).length = 3 * z.length := by
  induction z with
  | nil => rfl
  | cons b t ih =>
    rw [bitEncode_list_cons]
    simp only [List.length_cons, ih]
    omega

private lemma bitEncode_replicate_true_succ (n : ℕ) :
    bitEncode (List.replicate (n + 1) true) = true :: true :: false :: bitEncode (List.replicate n true) := rfl

private lemma foldr_eq_reverse_foldl (x : List Bool) :
    x.foldr (fun b acc => 2 * acc + cond b 2 1) 0 =
    x.reverse.foldl (fun acc b => 2 * acc + cond b 2 1) 0 := by
  rw [List.foldl_reverse]

private lemma foldl_mono (rem : List Bool) (a : ℕ) :
    a ≤ rem.foldl (fun acc b => 2 * acc + cond b 2 1) a := by
  induction rem generalizing a with
  | nil => exact le_refl a
  | cons b bs ih =>
    simp only [List.foldl_cons]
    have h1 : a ≤ 2 * a + cond b 2 1 := by omega
    exact h1.trans (ih _)

private lemma initList_eq (z : List Bool) :
    initList tallyTM (List.map (Equiv.refl Bool).invFun (bitEncode z)) =
    mkCfg (some .parseX) (false, none) (bitEncode z) [] [] [] [] [] := by
  dsimp only [initList, mkCfg, tallyTM]
  congr 1
  funext k; fin_cases k <;> simp [mkStk]

private lemma haltList_eq (out : List Bool) :
    haltList tallyTM (List.map (Equiv.refl Bool).invFun out) =
    mkCfg none (false, none) [] [] [] [] [] out := by
  dsimp only [haltList, mkCfg, tallyTM]
  congr 1
  funext k; fin_cases k <;> simp [mkStk]

/- ### Drain / Failure path -/

private lemma run_drainTmp (s4 : List Bool) :
    stepIter (s4.length + 1) (mkCfg (some .drainTmp) (false, none) [] [] [] [] s4 []) =
    some (mkCfg none (false, none) [] [] [] [] [] [true, false, false]) := by
  induction s4 with
  | nil =>
    simp only [List.length_nil, zero_add]
    refine stepIter_succ 0 _ _ ?_
    simp [TM2.step, tallyProg, TM2.stepAux, mkCfg]
  | cons b t ih =>
    rw [List.length_cons, show t.length + 1 + 1 = (t.length + 1) + 1 from rfl]
    rw [stepIter_succ (t.length + 1) _ (mkCfg (some .drainTmp) (false, none) [] [] [] [] t [])]
    · exact ih
    · simp [TM2.step, tallyProg, TM2.stepAux, mkCfg]

private lemma run_drainU (s3 s4 : List Bool) :
    stepIter (s3.length + 1) (mkCfg (some .drainU) (false, none) [] [] [] s3 s4 []) =
    some (mkCfg (some .drainTmp) (false, none) [] [] [] [] s4 []) := by
  induction s3 with
  | nil =>
    simp only [List.length_nil, zero_add]
    refine stepIter_succ 0 _ _ ?_
    simp [TM2.step, tallyProg, TM2.stepAux, mkCfg]
  | cons b t ih =>
    rw [List.length_cons, show t.length + 1 + 1 = (t.length + 1) + 1 from rfl]
    rw [stepIter_succ (t.length + 1) _ (mkCfg (some .drainU) (false, none) [] [] [] t s4 [])]
    · exact ih
    · simp [TM2.step, tallyProg, TM2.stepAux, mkCfg]

private lemma run_drainPad (s2 s3 s4 : List Bool) :
    stepIter (s2.length + 1) (mkCfg (some .drainPad) (false, none) [] [] s2 s3 s4 []) =
    some (mkCfg (some .drainU) (false, none) [] [] [] s3 s4 []) := by
  induction s2 with
  | nil =>
    simp only [List.length_nil, zero_add]
    refine stepIter_succ 0 _ _ ?_
    simp [TM2.step, tallyProg, TM2.stepAux, mkCfg]
  | cons b t ih =>
    rw [List.length_cons, show t.length + 1 + 1 = (t.length + 1) + 1 from rfl]
    rw [stepIter_succ (t.length + 1) _ (mkCfg (some .drainPad) (false, none) [] [] t s3 s4 [])]
    · exact ih
    · simp [TM2.step, tallyProg, TM2.stepAux, mkCfg]

private lemma run_drainX (s1 s2 s3 s4 : List Bool) :
    stepIter (s1.length + s2.length + s3.length + s4.length + 4)
      (mkCfg (some .drainX) (false, none) [] s1 s2 s3 s4 []) =
    some (mkCfg none (false, none) [] [] [] [] [] [true, false, false]) := by
  have hX : ∀ r : List Bool,
      stepIter (r.length + 1) (mkCfg (some .drainX) (false, none) [] r s2 s3 s4 []) =
      some (mkCfg (some .drainPad) (false, none) [] [] s2 s3 s4 []) := by
    intro r
    induction r with
    | nil =>
      simp only [List.length_nil, zero_add]
      refine stepIter_succ 0 _ _ ?_
      simp [TM2.step, tallyProg, TM2.stepAux, mkCfg]
    | cons b t ih =>
      rw [List.length_cons, show t.length + 1 + 1 = (t.length + 1) + 1 from rfl]
      rw [stepIter_succ (t.length + 1) _ (mkCfg (some .drainX) (false, none) [] t s2 s3 s4 [])]
      · exact ih
      · simp [TM2.step, tallyProg, TM2.stepAux, mkCfg]
  have h1 := hX s1
  have h2 := run_drainPad s2 s3 s4
  have h3 := run_drainU s3 s4
  have h4 := run_drainTmp s4
  have h12 := stepIter_add (s1.length + 1) (s2.length + 1) _ _ h1
  rw [h2] at h12
  have h123 := stepIter_add _ (s3.length + 1) _ _ h12
  rw [h3] at h123
  have h1234 := stepIter_add _ (s4.length + 1) _ _ h123
  rw [h4] at h1234
  rw [show s1.length + s2.length + s3.length + s4.length + 4 =
      s1.length + 1 + (s2.length + 1) + (s3.length + 1) + (s4.length + 1) by omega]
  exact h1234

/- ### Success path -/

private lemma run_emitTrue (n : ℕ) (acc : List Bool) :
    stepIter (n + 1) (mkCfg (some .emitTrue) (false, none) [] [] [] (List.replicate n true) [] acc) =
    some (mkCfg none (false, none) [] [] [] [] [] (bitEncode (List.replicate n true) ++ acc)) := by
  induction n generalizing acc with
  | zero =>
    rw [show (0 : ℕ) + 1 = 1 from rfl]
    refine stepIter_succ 0 _ _ ?_
    simp [TM2.step, tallyProg, TM2.stepAux, mkCfg, bitEncode_list_nil]
  | succ n ih =>
    rw [stepIter_succ (n + 1) _ (mkCfg (some .emitTrue) (false, none) [] [] []
        (List.replicate n true) [] (true :: true :: false :: acc))]
    · rw [ih (true :: true :: false :: acc)]
      congr 2
      have hrep : ∀ k : ℕ, bitEncode (List.replicate k true) ++ (true :: true :: false :: acc) =
          bitEncode (List.replicate (k + 1) true) ++ acc := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk =>
          rw [bitEncode_replicate_true_succ, bitEncode_replicate_true_succ (k + 1)]
          simp only [List.cons_append]
          rw [ihk]
      exact hrep n
    · simp [TM2.step, tallyProg, TM2.stepAux, mkCfg, List.replicate_succ,
        update_mkStk_3, update_mkStk_5]

private lemma run_drainPadSuccess (b n : ℕ) :
    stepIter (b + n + 2)
      (mkCfg (some .drainPadSuccess) (false, none) [] []
        (List.replicate b true) (List.replicate n true) [] []) =
    some (mkCfg none (false, none) [] [] [] [] [] (bitEncode (List.replicate n true))) := by
  have hP : ∀ k : ℕ,
      stepIter (k + 1) (mkCfg (some .drainPadSuccess) (false, none) [] []
        (List.replicate k true) (List.replicate n true) [] []) =
      some (mkCfg (some .emitTrue) (false, none) [] [] [] (List.replicate n true) [] []) := by
    intro k
    induction k with
    | zero =>
      rw [show (0 : ℕ) + 1 = 1 from rfl]
      refine stepIter_succ 0 _ _ ?_
      simp [TM2.step, tallyProg, TM2.stepAux, mkCfg]
    | succ k ih =>
      rw [stepIter_succ (k + 1) _ (mkCfg (some .drainPadSuccess) (false, none) [] []
          (List.replicate k true) (List.replicate n true) [] [])]
      · exact ih
      · simp [TM2.step, tallyProg, TM2.stepAux, mkCfg, List.replicate_succ, update_mkStk_2]
  have h1 := stepIter_add (b + 1) (n + 1) _ _ (hP b)
  rw [run_emitTrue n [], List.append_nil] at h1
  convert h1 using 2
  omega

/- ### Phase 2: Bounded bijective base-2 accumulation -/

private lemma run_dblMove (b : Bool) (rem : List Bool) (budget a t : ℕ) :
    stepIter (a + 1)
      (mkCfg (some .dblMove) (b, none) [] rem (List.replicate budget true)
        (List.replicate a true) (List.replicate t true) []) =
    some (mkCfg (some .dblPush) (b, none) [] rem (List.replicate budget true)
      [] (List.replicate (a + t) true) []) := by
  induction a generalizing t with
  | zero =>
    rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
    refine stepIter_succ 0 _ _ ?_
    simp [TM2.step, tallyProg, TM2.stepAux, mkCfg]
  | succ a ih =>
    rw [stepIter_succ (a + 1) _ (mkCfg (some .dblMove) (b, none) [] rem
        (List.replicate budget true) (List.replicate a true) (List.replicate (t + 1) true) [])]
    · rw [ih (t + 1)]
      congr 2
      have hadd : a + (t + 1) = a + 1 + t := by omega
      rw [hadd]
    · simp [TM2.step, tallyProg, TM2.stepAux, mkCfg, List.replicate_succ,
        update_mkStk_3, update_mkStk_4]

private lemma run_dblPush_ok (b : Bool) (rem : List Bool) (k extra u : ℕ) :
    stepIter (k + 1)
      (mkCfg (some .dblPush) (b, none) [] rem (List.replicate (k + extra) true)
        (List.replicate u true) (List.replicate k true) []) =
    some (mkCfg (some .addBit) (b, none) [] rem (List.replicate extra true)
      (List.replicate (u + 2 * k) true) [] []) := by
  induction k generalizing u with
  | zero =>
    rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add, Nat.mul_zero, add_zero]
    refine stepIter_succ 0 _ _ ?_
    simp [TM2.step, tallyProg, TM2.stepAux, mkCfg]
  | succ k ih =>
    have hke : k + 1 + extra = (k + extra) + 1 := by omega
    rw [hke]
    rw [stepIter_succ (k + 1) _ (mkCfg (some .dblPush) (b, none) [] rem
        (List.replicate (k + extra) true) (List.replicate (u + 2) true) (List.replicate k true) [])]
    · rw [ih (u + 2)]
      congr 2
      have hadd : u + 2 + 2 * k = u + 2 * (k + 1) := by omega
      rw [hadd]
    · simp [TM2.step, tallyProg, TM2.stepAux, mkCfg, List.replicate_succ,
        update_mkStk_2, update_mkStk_3, update_mkStk_4]

private lemma run_dblPush_fail (b : Bool) (rem : List Bool) (budget k u : ℕ) (h : budget < k) :
    ∃ (t : ℕ) (s3 s4 : List Bool),
      t ≤ budget + 1 ∧ s3.length + s4.length = u + k + budget ∧
      stepIter t
        (mkCfg (some .dblPush) (b, none) [] rem (List.replicate budget true)
          (List.replicate u true) (List.replicate k true) []) =
      some (mkCfg (some .drainX) (false, none) [] rem [] s3 s4 []) := by
  induction budget generalizing k u with
  | zero =>
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    refine ⟨1, List.replicate u true, List.replicate (k' + 1) true, le_refl 1, by simp, ?_⟩
    refine stepIter_succ 0 _ _ ?_
    simp [TM2.step, tallyProg, TM2.stepAux, mkCfg, List.replicate_succ]
  | succ budget ih =>
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    obtain ⟨t, s3, s4, ht, hlen, hrun⟩ := ih k' (u + 2) (by omega)
    refine ⟨t + 1, s3, s4, by omega, by omega, ?_⟩
    rw [stepIter_succ t _ (mkCfg (some .dblPush) (b, none) [] rem
        (List.replicate budget true) (List.replicate (u + 2) true) (List.replicate k' true) [])]
    · exact hrun
    · simp [TM2.step, tallyProg, TM2.stepAux, mkCfg, List.replicate_succ,
        update_mkStk_2, update_mkStk_3, update_mkStk_4]

private lemma run_mainLoop (rem : List Bool) (acc budget : ℕ) :
    let final := rem.foldl (fun a b => 2 * a + cond b 2 1) acc
    ∃ t : ℕ,
      t ≤ rem.length * (2 * (acc + budget) + 6) + 5 * (acc + budget) + rem.length + 6 ∧
      stepIter t (mkCfg (some .mainLoop) (false, none) [] rem
        (List.replicate budget true) (List.replicate acc true) [] []) =
      some (mkCfg none (false, none) [] [] [] [] []
        (if final ≤ acc + budget then bitEncode (List.replicate final true) else [true, false, false])) := by
  induction rem generalizing acc budget with
  | nil =>
    dsimp only [List.foldl_nil, List.length_nil]
    have hle : acc ≤ acc + budget := Nat.le_add_right acc budget
    simp only [hle, ↓reduceIte]
    refine ⟨budget + acc + 3, by omega, ?_⟩
    rw [show budget + acc + 3 = (budget + acc + 2) + 1 from by omega]
    rw [stepIter_succ (budget + acc + 2) _ (mkCfg (some .drainPadSuccess) (false, none) [] []
        (List.replicate budget true) (List.replicate acc true) [] [])]
    · exact run_drainPadSuccess budget acc
    · simp [TM2.step, tallyProg, TM2.stepAux, mkCfg]
  | cons b rem' ih =>
    dsimp only [List.foldl_cons, List.length_cons]
    set nextAcc := 2 * acc + cond b 2 1
    set total := acc + budget
    -- Step 1: pop b from xStk -> dblMove
    have hstep0 : TM2.step tallyProg (mkCfg (some .mainLoop) (false, none) [] (b :: rem')
        (List.replicate budget true) (List.replicate acc true) [] []) =
      some (mkCfg (some .dblMove) (b, none) [] rem'
        (List.replicate budget true) (List.replicate acc true) [] []) := by
      simp [TM2.step, tallyProg, TM2.stepAux, mkCfg, update_mkStk_1]
    -- Step 2: dblMove -> dblPush
    have hmove := run_dblMove b rem' budget acc 0
    simp only [add_zero] at hmove
    have h01 : stepIter (acc + 2) (mkCfg (some .mainLoop) (false, none) [] (b :: rem')
        (List.replicate budget true) (List.replicate acc true) [] []) =
      some (mkCfg (some .dblPush) (b, none) [] rem'
        (List.replicate budget true) [] (List.replicate acc true) []) := by
      rw [show acc + 2 = (acc + 1) + 1 from rfl]
      rw [stepIter_succ (acc + 1) _ _ hstep0]
      exact hmove
    by_cases hdbl : acc ≤ budget
    · -- Doubling succeeds
      set extra := budget - acc
      have hbud : budget = acc + extra := by omega
      have hpush := run_dblPush_ok b rem' acc extra 0
      simp only [zero_add, List.replicate_zero] at hpush
      rw [← hbud] at hpush
      have h02 := stepIter_add (acc + 2) (acc + 1) _ _ h01
      rw [hpush] at h02
      -- Now at addBit with padStk = extra, uStk = 2 * acc, var = (b, none)
      by_cases hbit : cond b 2 1 ≤ extra
      · -- Adding bit succeeds!
        set budget' := extra - cond b 2 1
        have htotal' : nextAcc + budget' = total := by
          dsimp only [nextAcc, total, budget', extra]
          cases b <;> dsimp only [cond] at hbit ⊢ <;> omega
        have haddBit : ∃ tadd ≤ 2,
            stepIter tadd (mkCfg (some .addBit) (b, none) [] rem'
              (List.replicate extra true) (List.replicate (2 * acc) true) [] []) =
            some (mkCfg (some .mainLoop) (false, none) [] rem'
              (List.replicate budget' true) (List.replicate nextAcc true) [] []) := by
          cases b with
          | false =>
            have hex : extra = budget' + 1 := by dsimp only [budget', cond] at *; omega
            have hna : nextAcc = 2 * acc + 1 := rfl
            refine ⟨1, by omega, ?_⟩
            rw [hex, hna]
            refine stepIter_succ 0 _ _ ?_
            simp [TM2.step, tallyProg, TM2.stepAux, mkCfg, List.replicate_succ,
              update_mkStk_2, update_mkStk_3]
          | true =>
            have hex : extra = budget' + 2 := by dsimp only [budget', cond] at *; omega
            have hna : nextAcc = 2 * acc + 2 := rfl
            refine ⟨2, by omega, ?_⟩
            rw [hex, hna]
            rw [stepIter_succ 1 _ (mkCfg (some .addBit) (false, none) [] rem'
                (List.replicate (budget' + 1) true) (List.replicate (2 * acc + 1) true) [] [])]
            · refine stepIter_succ 0 _ _ ?_
              simp [TM2.step, tallyProg, TM2.stepAux, mkCfg, List.replicate_succ,
                update_mkStk_2, update_mkStk_3]
            · simp [TM2.step, tallyProg, TM2.stepAux, mkCfg, List.replicate_succ,
                update_mkStk_2, update_mkStk_3]
        obtain ⟨tadd, htadd, haddRun⟩ := haddBit
        obtain ⟨trest, htrest, hrestRun⟩ := ih nextAcc budget'
        have h03 := stepIter_add _ tadd _ _ h02
        rw [haddRun] at h03
        have h04 := stepIter_add _ trest _ _ h03
        rw [hrestRun] at h04
        refine ⟨(acc + 2) + (acc + 1) + tadd + trest, ?_, ?_⟩
        · rw [htotal'] at htrest
          have : (rem'.length + 1) * (2 * total + 6) =
              rem'.length * (2 * total + 6) + (2 * total + 6) := by ring
          omega
        · rw [htotal'] at h04
          exact h04
      · -- Adding bit fails! So nextAcc > total, hence final > total.
        have hgt : total < rem'.foldl (fun a b => 2 * a + cond b 2 1) nextAcc := by
          have hm := foldl_mono rem' nextAcc
          have : total < nextAcc := by
            dsimp only [nextAcc, total, extra] at *; cases b <;> dsimp only [cond] at * <;> omega
          omega
        have hnotle : ¬ (rem'.foldl (fun a b => 2 * a + cond b 2 1) nextAcc ≤ total) := by omega
        simp only [hnotle, ↓reduceIte]
        have hfail : ∃ (tf : ℕ) (u' : ℕ), tf ≤ 2 ∧ u' ≤ total + 1 ∧
            stepIter tf (mkCfg (some .addBit) (b, none) [] rem'
              (List.replicate extra true) (List.replicate (2 * acc) true) [] []) =
            some (mkCfg (some .drainX) (false, none) [] rem' [] (List.replicate u' true) [] []) := by
          cases b with
          | false =>
            have hex : extra = 0 := by dsimp only [cond] at hbit; omega
            refine ⟨1, 2 * acc, by omega, by omega, ?_⟩
            rw [hex]
            refine stepIter_succ 0 _ _ ?_
            simp [TM2.step, tallyProg, TM2.stepAux, mkCfg]
          | true =>
            have hex : extra = 0 ∨ extra = 1 := by dsimp only [cond] at hbit; omega
            rcases hex with hex | hex
            · refine ⟨1, 2 * acc, by omega, by omega, ?_⟩
              rw [hex]
              refine stepIter_succ 0 _ _ ?_
              simp [TM2.step, tallyProg, TM2.stepAux, mkCfg]
            · refine ⟨2, 2 * acc + 1, by omega, by omega, ?_⟩
              rw [hex]
              rw [stepIter_succ 1 _ (mkCfg (some .addBit) (false, none) [] rem'
                  [] (List.replicate (2 * acc + 1) true) [] [])]
              · refine stepIter_succ 0 _ _ ?_
                simp [TM2.step, tallyProg, TM2.stepAux, mkCfg]
              · simp [TM2.step, tallyProg, TM2.stepAux, mkCfg, List.replicate_succ,
                  update_mkStk_2, update_mkStk_3]
        obtain ⟨tf, u', htf, hu', hfailRun⟩ := hfail
        have h03 := stepIter_add _ tf _ _ h02
        rw [hfailRun] at h03
        have hdrain := run_drainX rem' [] (List.replicate u' true) []
        simp only [List.length_nil, List.length_replicate] at hdrain
        have h04 := stepIter_add _ (rem'.length + 0 + u' + 0 + 4) _ _ h03
        rw [hdrain] at h04
        refine ⟨_, ?_, h04⟩
        have : (rem'.length + 1) * (2 * total + 6) =
            rem'.length * (2 * total + 6) + (2 * total + 6) := by ring
        omega
    · -- Doubling fails (`budget < acc`), so `nextAcc > total`, hence `final > total`
      have hgt : total < rem'.foldl (fun a b => 2 * a + cond b 2 1) nextAcc := by
        have hm := foldl_mono rem' nextAcc
        have : total < nextAcc := by
          dsimp only [nextAcc, total]; cases b <;> dsimp only [cond] <;> omega
        omega
      have hnotle : ¬ (rem'.foldl (fun a b => 2 * a + cond b 2 1) nextAcc ≤ total) := by omega
      simp only [hnotle, ↓reduceIte]
      obtain ⟨tf, s3, s4, htf, hlen, hfailRun⟩ := run_dblPush_fail b rem' budget acc 0 (by omega)
      simp only [List.replicate_zero] at hfailRun
      have h02 := stepIter_add (acc + 2) tf _ _ h01
      rw [hfailRun] at h02
      have hdrain := run_drainX rem' [] s3 s4
      simp only [List.length_nil] at hdrain
      have h03 := stepIter_add _ (rem'.length + 0 + s3.length + s4.length + 4) _ _ h02
      rw [hdrain] at h03
      refine ⟨_, ?_, h03⟩
      have : (rem'.length + 1) * (2 * total + 6) =
          rem'.length * (2 * total + 6) + (2 * total + 6) := by ring
      omega

/- ### Phase 1: Parsing `undelimit z` -/

private lemma run_readPad (pad xrev : List Bool) (k : ℕ) :
    stepIter (pad.length + 1)
      (mkCfg (some .readPad) (false, none) (bitEncode pad) xrev (List.replicate k true) [] [] []) =
    some (mkCfg (some .mainLoop) (false, none) [] xrev (List.replicate (pad.length + k) true) [] [] []) := by
  induction pad generalizing k with
  | nil =>
    simp only [List.length_nil, zero_add]
    refine stepIter_succ 0 _ _ ?_
    simp [TM2.step, tallyProg, TM2.stepAux, mkCfg, bitEncode_list_nil]
  | cons b t ih =>
    rw [List.length_cons, show t.length + 1 + 1 = (t.length + 1) + 1 from rfl]
    rw [stepIter_succ (t.length + 1) _ (mkCfg (some .readPad) (false, none)
        (bitEncode t) xrev (List.replicate (k + 1) true) [] [] [])]
    · rw [ih (k + 1)]
      congr 2
      have hadd : t.length + (k + 1) = t.length + 1 + k := by omega
      rw [hadd]
    · simp [TM2.step, tallyProg, TM2.stepAux, mkCfg, bitEncode_list_cons,
        List.replicate_succ]

private lemma run_parseX (z acc : List Bool) :
    match undelimit z with
    | none =>
      ∃ (t : ℕ) (s1 : List Bool), t ≤ z.length + 1 ∧ s1.length ≤ z.length + acc.length ∧
        stepIter t (mkCfg (some .parseX) (false, none) (bitEncode z) acc [] [] [] []) =
        some (mkCfg (some .drainX) (false, none) [] s1 [] [] [] [])
    | some (x, pad) =>
      stepIter (z.length + 1) (mkCfg (some .parseX) (false, none) (bitEncode z) acc [] [] [] []) =
      some (mkCfg (some .mainLoop) (false, none) [] (x.reverse ++ acc)
        (List.replicate pad.length true) [] [] []) := by
  match z with
  | [] =>
    dsimp only [undelimit]
    refine ⟨1, acc, by omega, by omega, ?_⟩
    refine stepIter_succ 0 _ _ ?_
    simp [TM2.step, tallyProg, TM2.stepAux, mkCfg, bitEncode_list_nil]
  | false :: rest =>
    dsimp only [undelimit]
    rw [List.length_cons, List.reverse_nil, List.nil_append]
    rw [stepIter_succ (rest.length + 1) _ (mkCfg (some .readPad) (false, none)
        (bitEncode rest) acc [] [] [] [])]
    · have hr := run_readPad rest acc 0
      simpa only [add_zero, List.replicate_zero] using hr
    · simp [TM2.step, tallyProg, TM2.stepAux, mkCfg, bitEncode_list_cons]
  | [true] =>
    dsimp only [undelimit]
    refine ⟨2, acc, by simp, by simp, ?_⟩
    rw [stepIter_succ 1 _ (mkCfg (some .parseXBit) (false, none) [] acc [] [] [] [])]
    · refine stepIter_succ 0 _ _ ?_
      simp [TM2.step, tallyProg, TM2.stepAux, mkCfg]
    · simp [TM2.step, tallyProg, TM2.stepAux, mkCfg, bitEncode_list_cons, bitEncode_list_nil]
  | true :: b :: rest =>
    have hstep1 : TM2.step tallyProg (mkCfg (some .parseX) (false, none)
        (bitEncode (true :: b :: rest)) acc [] [] [] []) =
      some (mkCfg (some .parseXBit) (false, none) (bitEncode (b :: rest)) acc [] [] [] []) := by
      simp [TM2.step, tallyProg, TM2.stepAux, mkCfg, bitEncode_list_cons]
    have hstep2 : TM2.step tallyProg (mkCfg (some .parseXBit) (false, none)
        (bitEncode (b :: rest)) acc [] [] [] []) =
      some (mkCfg (some .parseX) (false, none) (bitEncode rest) (b :: acc) [] [] [] []) := by
      simp [TM2.step, tallyProg, TM2.stepAux, mkCfg, bitEncode_list_cons]
    have ih := run_parseX rest (b :: acc)
    simp only [undelimit]
    cases hu : undelimit rest with
    | none =>
      rw [hu] at ih
      dsimp only [Option.map]
      obtain ⟨t, s1, ht, hs1, hrun⟩ := ih
      refine ⟨t + 2, s1, by simp; omega, by simp at hs1 ⊢; omega, ?_⟩
      rw [show t + 2 = (t + 1) + 1 from rfl]
      rw [stepIter_succ (t + 1) _ _ hstep1]
      rw [stepIter_succ t _ _ hstep2]
      exact hrun
    | some p =>
      rw [hu] at ih
      dsimp only [Option.map]
      rw [List.length_cons, List.length_cons,
        show rest.length + 1 + 1 + 1 = (rest.length + 1 + 1) + 1 from rfl]
      rw [stepIter_succ (rest.length + 1 + 1) _ _ hstep1]
      rw [stepIter_succ (rest.length + 1) _ _ hstep2]
      rw [ih]
      simp [List.reverse_cons, List.append_assoc]

private lemma undelimit_length_le {z x pad : List Bool} (h : undelimit z = some (x, pad)) :
    x.length + pad.length ≤ z.length := by
  match z with
  | [] => simp [undelimit] at h
  | false :: rest =>
    simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | [true] => simp [undelimit] at h
  | true :: b :: rest =>
    simp only [undelimit, Option.map_eq_some_iff] at h
    obtain ⟨⟨x', pad'⟩, hu, hp⟩ := h
    injection hp with hx hpad
    subst hx; subst hpad
    have ih := undelimit_length_le hu
    simp; omega

private lemma tally_exists_steps (z : List Bool) :
    let f : List Bool → List Bool := fun z =>
      match undelimit z with
      | none => [false]
      | some (x, pad) =>
          let n := x.foldr (fun b acc => 2 * acc + cond b 2 1) 0
          if n ≤ pad.length then List.replicate n true else [false]
    ∃ t : ℕ,
      (fun o => Option.bind o tallyTM.step)^[t]
        (some (initList tallyTM (List.map (Equiv.refl Bool).invFun
          ((BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode z)))) =
      (Option.map (haltList tallyTM))
        (some (List.map (Equiv.refl Bool).invFun
          ((BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode (f z)))) ∧
      t ≤ (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 14 * Polynomial.X + Polynomial.C 15).eval
        ((BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode z).length := by
  intro f
  have hparse := run_parseX z []
  have hlenz : ((BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode z).length =
      3 * z.length := bitEncode_list_len z
  have hpoly : (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 14 * Polynomial.X + Polynomial.C 15).eval
      (3 * z.length) = 18 * z.length ^ 2 + 42 * z.length + 15 := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    ring
  cases hu : undelimit z with
  | none =>
    rw [hu] at hparse
    obtain ⟨t, s1, ht, hs1, hrun⟩ := hparse
    have hdrain := run_drainX s1 [] [] []
    simp only [List.length_nil] at hdrain
    have htot := stepIter_add t (s1.length + 0 + 0 + 0 + 4) _ _ hrun
    rw [hdrain] at htot
    refine ⟨t + (s1.length + 0 + 0 + 0 + 4), ?_, ?_⟩
    · simp only [Option.map_some]
      change stepIter _
          (initList tallyTM (List.map (Equiv.refl Bool).invFun (bitEncode z))) =
        some (haltList tallyTM (List.map (Equiv.refl Bool).invFun (bitEncode (f z))))
      rw [initList_eq, haltList_eq]
      simp only [f, hu]
      exact htot
    · rw [hlenz, hpoly]
      simp only [List.length_nil, add_zero] at hs1
      have : 0 ≤ z.length ^ 2 := Nat.zero_le _
      omega
  | some p =>
    rcases p with ⟨x, pad⟩
    rw [hu] at hparse
    simp only [List.append_nil] at hparse
    have hmain := run_mainLoop x.reverse 0 pad.length
    obtain ⟨tm, htm, hmainRun⟩ := hmain
    simp only [List.replicate_zero] at hmainRun
    have htot := stepIter_add (z.length + 1) tm _ _ hparse
    rw [hmainRun] at htot
    have hfold : x.reverse.foldl (fun a b => 2 * a + cond b 2 1) 0 =
        x.foldr (fun b acc => 2 * acc + cond b 2 1) 0 := (foldr_eq_reverse_foldl x).symm
    have hlen_xp := undelimit_length_le hu
    refine ⟨z.length + 1 + tm, ?_, ?_⟩
    · simp only [Option.map_some]
      change stepIter _
          (initList tallyTM (List.map (Equiv.refl Bool).invFun (bitEncode z))) =
        some (haltList tallyTM (List.map (Equiv.refl Bool).invFun (bitEncode (f z))))
      rw [initList_eq, haltList_eq]
      simp only [f, hu, zero_add, hfold] at htot ⊢
      split_ifs with hle
      · simp only [hle, ↓reduceIte] at htot
        exact htot
      · simp only [hle, ↓reduceIte] at htot
        exact htot
    · rw [hlenz, hpoly]
      simp only [List.length_reverse, zero_add] at htm
      have hxle : x.length ≤ z.length := by omega
      have hple : pad.length ≤ z.length := by omega
      have hmul : x.length * (2 * pad.length + 6) ≤ z.length * (2 * z.length + 6) :=
        Nat.mul_le_mul hxle (by omega)
      have hsq : z.length * (2 * z.length + 6) = 2 * z.length ^ 2 + 6 * z.length := by ring
      omega

private noncomputable def tallyComputableInPolyTime :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (fun z : List Bool =>
        match undelimit z with
        | none => [false]
        | some (x, pad) =>
            let n := x.foldr (fun b acc => 2 * acc + cond b 2 1) 0
            if n ≤ pad.length then List.replicate n true else [false]) where
  tm := tallyTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 14 * Polynomial.X + Polynomial.C 15
  outputsFun z :=
    { steps := (tally_exists_steps z).choose
      evals_in_steps := (tally_exists_steps z).choose_spec.1
      steps_le_m := (tally_exists_steps z).choose_spec.2 }

end OMA.PneNPR16H3R1H2

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R16_H3_R1.H2 :=
  ⟨OMA.PneNPR16H3R1H2.tallyComputableInPolyTime⟩
