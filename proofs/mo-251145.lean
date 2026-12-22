import OMAStatements.S_mo_251145

namespace OMA.S_mo_251145.Helpers

open Turing Turing.TM2

private def alphabet (α : Type) : Bool → Type
  | false => α
  | true => Bool

variable {α : Type} [Fintype α] (f : Option α → Bool) (g : Bool → Option α → Bool)

private def machine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := alphabet α
  Λ := Bool
  main := false
  σ := Bool
  initialState := false
  Γk₀Fin := (inferInstance : Fintype α)
  m
    | false =>
      .pop false (fun _ x => f x) <|
      .pop false g <|
      .push true (fun b => b) <|
      .load (fun _ => false) (.goto (fun _ => true))
    | true =>
      .pop false (fun _ x => x.isSome) <|
      .branch id (.load (fun _ => false) (.goto (fun _ => true))) .halt

private def running (xs : List α) (b : Bool) : (machine f g).Cfg :=
  { l := some true
    var := false
    stk := show ∀ k, List (alphabet α k) from fun
      | false => xs
      | true => [b] }

private def result (xs : List α) := g (f xs.head?) xs.tail.head?

private lemma cfgEq {t : FinTM2} {c d : t.Cfg}
    (hl : c.l = d.l) (hv : c.var = d.var) (hs : c.stk = d.stk) : c = d := by
  cases c
  cases d
  congr

private lemma start (xs : List α) :
    (machine f g).step (initList (machine f g) xs) =
      some (running f g xs.tail.tail (result f g xs)) := by
  apply congrArg some
  apply cfgEq (t := machine f g)
  · rfl
  · rfl
  · funext k
    change Bool at k
    cases k <;> rfl

private lemma drain (xs : List α) (b : Bool) :
    (flip bind (machine f g).step)^[xs.length + 1] (some (running f g xs b)) =
      some (haltList (machine f g) [b]) := by
  induction xs with
  | nil =>
    apply congrArg some
    apply cfgEq (t := machine f g) <;> try rfl
    funext k
    change Bool at k
    cases k <;> rfl
  | cons x xs ih =>
    have h : (machine f g).step (running f g (x :: xs) b) = some (running f g xs b) := by
      apply congrArg some
      apply cfgEq (t := machine f g) <;> try rfl
      funext k
      change Bool at k
      cases k <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind (machine f g).step)^[xs.length + 1]
      ((machine f g).step (running f g (x :: xs) b)) = _
    rw [h, ih]

private lemma computes {X : Type} (enc : X → List α) (d : X → Bool)
    (h : ∀ x, result f g (enc x) = d x) :
    Nonempty (TM2ComputableInPolyTime enc Computability.encodeBool d) := by
  refine ⟨{ tm := machine f g
            inputAlphabet := Equiv.refl α
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + 2
            outputsFun := ?_ }⟩
  intro x
  refine { steps := (enc x).tail.tail.length + 1 + 1
           evals_in_steps := ?_
           steps_le_m := ?_ }
  · change (flip bind (machine f g).step)^[(enc x).tail.tail.length + 1 + 1]
      (some (initList (machine f g) (@List.map α α id (enc x)))) =
        some (haltList (machine f g) [d x])
    rw [List.map_id, Function.iterate_succ_apply]
    change (flip bind (machine f g).step)^[(enc x).tail.tail.length + 1]
      ((machine f g).step (initList (machine f g) (enc x))) = _
    rw [start, h, drain]
  · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat,
      List.length_tail]
    omega

private lemma reduction {A : Language} (ha : InP A) (B : Language) (e : Equiv.Perm Bool)
    (he : ∀ b, [e b] ∈ B ↔ b = true) : Karp A B := by
  obtain ⟨d, ⟨m⟩, hd⟩ := ha
  refine ⟨fun x => [e (d x)], ⟨{ tm := m.tm
                                 inputAlphabet := m.inputAlphabet
                                 outputAlphabet := m.outputAlphabet.trans e
                                 time := m.time
                                 outputsFun := ?_ }⟩, fun x => (hd x).trans (he (d x)).symm⟩
  intro x
  change TM2OutputsInTime m.tm (List.map m.inputAlphabet.invFun (id x))
    (some [m.outputAlphabet.invFun (e.symm (e (d x)))]) (m.time.eval (id x).length)
  rw [Equiv.symm_apply_apply]
  exact m.outputsFun x

private def test (b : Bool) (x : Word) : Bool :=
  if x = [true] then b else !b

private lemma inBoth (A : Language) (b : Bool) (h : ∀ x, x ∈ A ↔ test b x = true) :
    InP A ∧ InNP A := by
  constructor
  · refine ⟨test b, ?_, h⟩
    apply computes (α := Bool) (fun x => x.getD false)
      (fun a y => if a && y.isNone then b else !b)
    intro x
    match x with
    | [] => rfl
    | [false] => rfl
    | [true] => rfl
    | _ :: _ :: _ => simp [result, test]
  · refine ⟨fun p => test b p.1, 0, ?_, ?_⟩
    · apply computes (α := Option Bool) (fun x => x.join.getD false)
        (fun a y => if a && decide (y = some none) then b else !b)
      rintro ⟨x, w⟩
      match x with
      | [] => rfl
      | [false] => rfl
      | [true] => rfl
      | _ :: _ :: _ => simp [result, encodePair, test]
    · intro x
      exact ⟨fun hx => ⟨[], Nat.zero_le _, (h x).mp hx⟩,
        fun ⟨_, _, ht⟩ => (h x).mpr ht⟩

private lemma toOne {A : Language} (h : InP A) : Karp A oneWord :=
  reduction h _ (Equiv.refl Bool) (by intro b; simp [oneWord])

private lemma toCompl {A : Language} (h : InP A) : Karp A oneWordᶜ :=
  reduction h _ Equiv.boolNot (by intro b; change [!b] ∈ oneWordᶜ ↔ b = true; simp [oneWord])

private lemma obstruction :
    ¬ ∃ f : Word → Word, Reduces oneWordᶜ oneWord f ∧ Function.Injective f := by
  rintro ⟨f, hf, hi⟩
  have h₀ : f [] = [true] := (hf []).mp (by simp [oneWord])
  have h₁ : f [false] = [true] := (hf [false]).mp (by simp [oneWord])
  cases hi (h₀.trans h₁.symm)

end OMA.S_mo_251145.Helpers

open OMA.S_mo_251145 OMA.S_mo_251145.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_251145.main := by
  obtain ⟨hp, hn⟩ := inBoth oneWord true (by intro x; simp [oneWord, test])
  obtain ⟨hcp, hcn⟩ := inBoth oneWordᶜ false (by intro x; simp [oneWord, test])
  have complete : Collapse → NPComplete oneWord ∧ NPComplete oneWordᶜ := by
    intro collapse
    exact ⟨⟨hn, fun A h => toOne (collapse A h)⟩,
      ⟨hcn, fun A h => toCompl (collapse A h)⟩⟩
  refine ⟨hp, hcp, toOne hcp, obstruction, complete, ?_⟩
  intro replace collapse
  obtain ⟨h₁, h₂⟩ := complete collapse
  obtain ⟨f, _, hr, hi⟩ := replace _ _ h₂ h₁ (toOne hcp)
  exact obstruction ⟨f, hr, hi⟩
