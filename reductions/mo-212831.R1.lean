import OMAStatements.S_mo_212831
import Mathlib.Computability.DFA

/-!
Credit: @bigdegenenergy

For regular languages, a deterministic two-stack machine reads the input once,
keeping only the DFA state and a flag in finite control. At end of input it emits
one of two fixed triples: (2,2,2) accepts and (2,2,3) rejects. The interval is a
singleton, so divisor correctness is just the distinction between even and odd.
The remaining obligation concerns only nonregular languages in NP.
-/

namespace OMA.R_mo_212831_R1

open OMA.S_mo_212831
open Turing

/-- A deterministic reduction with fixed outputs for any finite automaton. -/
def H1 : Prop :=
  ∀ (σ : Type) [Fintype σ] (A : DFA Bool σ),
    ∃ f : Bits → ℕ × ℕ × ℕ, PolyTime id tripleCode f ∧
      ∀ x, (x ∈ A.accepts → f x = (2, 2, 2)) ∧
        (x ∉ A.accepts → f x = (2, 2, 3))

/-- The open remainder: a reduction for every nonregular NP language. -/
def H2 : Prop :=
  ∀ L : Bits → Prop, InNP L → ¬ Language.IsRegular (fun x => L x) →
    ∃ f : Bits → ℕ × ℕ × ℕ, PolyTime id tripleCode f ∧
      ∀ x, 0 < (f x).1 ∧ (f x).1 ≤ (f x).2.1 ∧ 0 < (f x).2.2 ∧
        (L x ↔ boundedFactoring (f x))

/-- A more general machine construction: the two fixed outputs may be chosen freely. -/
theorem dfa_output {σ : Type} [Fintype σ] (A : DFA Bool σ)
    (accept : σ → Bool) (yes no : ℕ × ℕ × ℕ) :
    PolyTime id tripleCode (fun x => if accept (A.eval x) then yes else no) := by
  let Γ : Bool → Type := fun k =>
    match k with
    | false => Bool
    | true => Option Bool
  let contents : Bits → List (Option Bool) → (∀ k, List (Γ k)) := fun x out k =>
    match k with
    | false => x
    | true => out
  let St := TM2.Stmt Γ Unit (σ × Bool)
  let reset : St := .load (fun _ => (A.start, false)) .halt
  let push : Option Bool → St → St := fun b => .push true (fun _ => b)
  let emit : List (Option Bool) → St := fun out => out.reverse.foldr push reset
  let prog : St :=
    .pop false (fun p b => match b with
      | some a => (A.step p.1 a, true)
      | none => (p.1, false))
      (.branch Prod.snd (.goto (fun _ => ()))
        (.branch (accept ∘ Prod.fst) (emit (tripleCode yes)) (emit (tripleCode no))))
  let tm : FinTM2 := {
    K := Bool
    k₀ := false
    k₁ := true
    Γ := Γ
    Λ := Unit
    main := ()
    σ := σ × Bool
    initialState := (A.start, false)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := fun _ => prog }
  let scan : σ → Bool → Bits → tm.Cfg := fun q flag x =>
    ⟨some (), (q, flag), contents x []⟩
  have updateInput (x x' : Bits) (out : List (Option Bool)) :
      Function.update (contents x out) false x' = contents x' out := by
    funext k
    cases k <;> simp [contents, Function.update]
  have updateOutput (x : Bits) (out out' : List (Option Bool)) :
      Function.update (contents x out) true out' = contents x out' := by
    funext k
    cases k <;> simp [contents, Function.update]
  -- Push symbols in reverse order to leave the output in its original order.
  have push_correct (rev acc : List (Option Bool)) (p : σ × Bool) :
      TM2.stepAux (rev.foldr push reset) p (contents [] acc) =
        (⟨none, (A.start, false), contents [] (rev.reverse ++ acc)⟩ : tm.Cfg) := by
    induction rev generalizing acc with
    | nil => rfl
    | cons b bs ih =>
      change TM2.stepAux (bs.foldr push reset) p
        (Function.update (contents [] acc) true (b :: acc)) = _
      rw [updateOutput, ih, List.reverse_cons, List.append_assoc]
      rfl
  have emit_correct (out acc : List (Option Bool)) (p : σ × Bool) :
      TM2.stepAux (emit out) p (contents [] acc) =
        (⟨none, (A.start, false), contents [] (out ++ acc)⟩ : tm.Cfg) := by
    simpa only [emit, List.reverse_reverse] using push_correct out.reverse acc p
  have halt_eq (out : List (Option Bool)) :
      haltList tm out = ⟨none, (A.start, false), contents [] out⟩ := by
    change (⟨none, (A.start, false), (haltList tm out).stk⟩ : tm.Cfg) = _
    congr 1
    funext k
    cases k <;> simp [haltList, tm, contents]
  have step_cons (q : σ) (flag b : Bool) (x : Bits) :
      tm.step (scan q flag (b :: x)) = some (scan (A.step q b) true x) := by
    change some (⟨some (), (A.step q b, true),
      Function.update (contents (b :: x) []) false x⟩ : tm.Cfg) = _
    rw [updateInput]
    rfl
  have step_nil (q : σ) (flag : Bool) :
      tm.step (scan q flag []) =
        some (haltList tm (tripleCode (if accept q then yes else no))) := by
    change some (cond (accept q)
      (TM2.stepAux (emit (tripleCode yes)) (q, false) (Function.update (contents [] []) false []))
      (TM2.stepAux (emit (tripleCode no)) (q, false) (Function.update (contents [] []) false []))) = _
    rw [updateInput, emit_correct, emit_correct]
    cases accept q <;> simp [halt_eq] <;> rfl
  let advance : Option tm.Cfg → Option tm.Cfg := fun o => o.bind tm.step
  have run (x : Bits) (q : σ) (flag : Bool) :
      advance^[x.length + 1] (some (scan q flag x)) =
        some (haltList tm (tripleCode (if accept (A.evalFrom q x) then yes else no))) := by
    induction x generalizing q flag with
    | nil => exact step_nil q flag
    | cons b x ih =>
      rw [List.length_cons, Nat.succ_add, Function.iterate_succ_apply]
      change advance^[x.length + 1] (tm.step (scan q flag (b :: x))) = _
      rw [step_cons, DFA.evalFrom_cons]
      exact ih (A.step q b) true
  have init_eq (x : Bits) : initList tm x = scan A.start false x := by
    change (⟨some (), (A.start, false), _⟩ : tm.Cfg) = ⟨some (), (A.start, false), contents x []⟩
    congr 1
    funext k
    cases k <;> simp [tm, contents]
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl (Option Bool)
    time := Polynomial.X + Polynomial.C 1
    outputsFun := ?_ }, ?_⟩
  · intro x
    change TM2OutputsInTime tm (List.map id x)
      (some (List.map id (tripleCode (if accept (A.eval x) then yes else no))))
      ((Polynomial.X + Polynomial.C 1 : Polynomial ℕ).eval x.length)
    simp only [List.map_id, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    refine ⟨⟨x.length + 1, ?_⟩, le_rfl⟩
    change advance^[x.length + 1] (some (initList tm x)) = _
    rw [init_eq]
    exact run x A.start false
  · intro k
    cases k
    · exact inferInstanceAs (Finite Bool)
    · exact inferInstanceAs (Finite (Option Bool))

/-- The regular special case is unconditional. -/
theorem regular_case : H1 := by
  classical
  intro σ _ A
  let accept : σ → Bool := fun q => decide (q ∈ A.accept)
  refine ⟨_, dfa_output A accept (2, 2, 2) (2, 2, 3), ?_⟩
  intro x
  constructor
  · intro h
    simp [accept, (A.mem_accepts).mp h]
  · intro h
    have hn : A.eval x ∉ A.accept := fun ha => h ((A.mem_accepts).mpr ha)
    simp [accept, hn]

theorem main : H1 → H2 → type_of% @OMA.S_mo_212831.main := by
  classical
  intro hregular hnonregular L hNP
  by_cases hr : Language.IsRegular (fun x => L x)
  · obtain ⟨σ, hσ, A, hA⟩ := hr
    obtain ⟨f, hf, hout⟩ := @hregular σ hσ A
    refine ⟨f, hf, ?_⟩
    intro x
    have hl : x ∈ A.accepts ↔ L x := by rw [hA]; rfl
    by_cases hx : L x
    · rw [(hout x).1 (hl.mpr hx)]
      refine ⟨by decide, by decide, by decide, ⟨fun _ => ?_, fun _ => hx⟩⟩
      exact ⟨2, le_rfl, le_rfl, dvd_rfl⟩
    · rw [(hout x).2 (fun hm => hx (hl.mp hm))]
      refine ⟨by decide, by decide, by decide, ⟨fun hm => (hx hm).elim, ?_⟩⟩
      rintro ⟨d, hlo, hhi, hdvd⟩
      have hd : d = 2 := le_antisymm hhi hlo
      subst d
      exact ((by decide : ¬ (2 : ℕ) ∣ 3) hdvd).elim
  · exact hnonregular L hNP hr

end OMA.R_mo_212831_R1
