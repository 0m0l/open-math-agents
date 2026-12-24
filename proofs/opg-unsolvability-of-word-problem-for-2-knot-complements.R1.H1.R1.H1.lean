import OMAReductions.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H1_R1

-- Credit: @dywsy21
/- A fixed-target form of Post's finite Thue system construction.

Mathlib compiles one universal evaluator to a finitely supported tape
machine. We record the scanned cell in the same letter as the state, so
each instruction replaces at most two letters.

For the converse, interpret a word as a transformation. The transformation
of an initial word tests termination, while that of the goal always accepts.
Use all pairs of short words with equal transformations as rules. This is
a finite set, and the statement only requires computability of the input.
Equality survives arbitrary contexts and reversals, even if a derivation
passes through words that do not represent machine configurations.
-/

namespace ThueMachine

open Turing Relation

section Compilation

open Turing.PartrecToTM2 Encodable Denumerable

/- The stack machine reads binary digits, least significant first.
Increment the initial run of ones, carrying through to the next digit. -/
def carry : List Γ' → List Γ'
  | [] => [Γ'.bit1]
  | x :: xs => cond (x == Γ'.bit1) (Γ'.bit0 :: carry xs) (Γ'.bit1 :: xs)

lemma carry_pos (a : PosNum) : carry (trPosNum a) = trPosNum a.succ := by
  induction a with
  | one => rfl
  | bit0 => rfl
  | bit1 a ih => exact congrArg (List.cons Γ'.bit0) ih

lemma carry_nat (n : ℕ) : carry (trNat n) = trNat n.succ := by
  rw [trNat, trNat, Nat.cast_succ, Num.add_one]
  cases (n : Num) with
  | zero => rfl
  | pos a => exact carry_pos a

lemma digits_prim [Primcodable Γ'] : Primrec trNat := by
  have h : Primrec carry := by
    let f (t : Γ' × List Γ' × List Γ') :=
      cond (t.1 == Γ'.bit1) (Γ'.bit0 :: t.2.2) (Γ'.bit1 :: t.2.1)
    have hf : Primrec f :=
      Primrec.cond (Primrec.beq.comp Primrec.fst (Primrec.const Γ'.bit1))
        (Primrec.list_cons.comp (Primrec.const Γ'.bit0) (Primrec.snd.comp Primrec.snd))
        (Primrec.list_cons.comp (Primrec.const Γ'.bit1) (Primrec.fst.comp Primrec.snd))
    refine (Primrec.list_rec Primrec.id (Primrec.const [Γ'.bit1])
      (hf.comp₂ Primrec₂.right)).of_eq ?_
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih => exact congrArg (fun t => f (x, xs, t)) ih
  refine (Primrec.nat_rec₁ [] (h.comp₂ Primrec₂.right)).of_eq ?_
  intro n
  induction n with
  | zero => exact trNat_zero.symm
  | succ n ih => exact (congrArg carry ih).trans (carry_nat n)

abbrev Cell := TM2to1.Γ' K' (fun _ => Γ')

def inputTape (c : Nat.Partrec.Code) : List Cell :=
  TM2to1.trInit (Γ := fun _ => Γ') K'.main (trList [encode c])

lemma input_prim [Primcodable Cell] [Finite Cell] : Primrec inputTape := by
  let _ : Primcodable Γ' := Primcodable.ofEquiv _ (Fintype.equivFin Γ')
  let cell (a : Γ') : Cell := (false, Function.update (fun _ => none) K'.main (some a))
  let bottom (a : Cell) : Cell := (true, a.2)
  have h : Primrec fun c : Nat.Partrec.Code =>
      (trList [encode c]).reverse.map cell :=
    Primrec.list_map (Primrec.list_reverse.comp
      (Primrec.list_append.comp (digits_prim.comp Primrec.encode) (Primrec.const [Γ'.cons])))
        ((Primrec.dom_finite cell).comp₂ Primrec₂.right)
  exact Primrec.list_cons.comp ((Primrec.dom_finite bottom).comp (Primrec.list_headI.comp h))
    (Primrec.list_tail.comp h)

/- Compile one universal evaluator. The program is fixed while the input varies. -/
lemma evaluator : ∃ p : ToPartrec.Code, ∀ c : Nat.Partrec.Code,
    (p.eval [encode c]).Dom ↔ (c.eval 0).Dom := by
  let f : ℕ →. ℕ := fun n => (ofNat Nat.Partrec.Code n).eval 0
  have hf : Partrec f :=
    Nat.Partrec.Code.eval_part.comp (Computable.ofNat _) (Computable.const 0)
  obtain ⟨p, hp⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.mpr hf)
  refine ⟨p, fun c => ?_⟩
  have h := hp ⟨[encode c], rfl⟩
  change p.eval [encode c] = pure <$> (ofNat Nat.Partrec.Code (encode c)).eval 0 at h
  rw [h, ofNat_encode]
  rfl

abbrev program : Λ' → TM2.Stmt (fun _ : K' => Γ') Λ' (Option Γ') :=
  PartrecToTM2.tr

lemma translated (p : ToPartrec.Code) (c : Nat.Partrec.Code) :
    letI : Inhabited Λ' := ⟨trNormal p Cont'.halt⟩
    (TM0.eval (TM1to0.tr (TM2to1.tr program)) (inputTape c)).Dom ↔
      (p.eval [encode c]).Dom := by
  let _ : Inhabited Λ' := ⟨trNormal p Cont'.halt⟩
  have hi : TM2.init (Γ := fun _ : K' => Γ') (Λ := Λ') (σ := Option Γ')
      K'.main (trList [encode c]) = PartrecToTM2.init p [encode c] := by
    unfold TM2.init PartrecToTM2.init
    congr 1
    funext k
    cases k <;> rfl
  rw [TM1to0.tr_eval, inputTape, TM2to1.tr_eval_dom, TM2.eval, hi, program,
    PartrecToTM2.tr_eval]
  rfl

end Compilation

/- The translations provide finite support, though their labels range over
an infinite type. Restrict the machine to that support. -/
lemma restrict_machine {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) {S : Finset Λ} (hs : TM0.Supports M ↑S) :
    letI : Inhabited S := ⟨⟨default, hs.1⟩⟩
    ∃ N : TM0.Machine Γ S, ∀ w, (TM0.eval N w).Dom ↔ (TM0.eval M w).Dom := by
  classical
  let _ : Inhabited S := ⟨⟨default, hs.1⟩⟩
  let i : PointedMap Γ Γ := ⟨id, rfl⟩
  let g : PointedMap Λ S :=
    ⟨fun q => if h : q ∈ S then ⟨q, h⟩ else default, by
      rw [dif_pos (show default ∈ S from hs.1)]
      rfl⟩
  have h := TM0.Machine.map_respects M i i g Subtype.val hs (fun _ => rfl)
    (fun q hq => by change (if h : q ∈ S then (⟨q, h⟩ : S) else default).val = q
                    rw [dif_pos (show q ∈ S from hq)])
  refine ⟨M.map i i g Subtype.val, fun w => ?_⟩
  have hi : (TM0.init (Λ := Λ) w).map i g = TM0.init w := by
    rw [TM0.map_init]
    change TM0.init (w.map id) = _
    rw [List.map_id]
  exact StateTransition.tr_eval_dom h ⟨hs.1, hi⟩

section Words

variable {A B X : Type}

/- Thue equivalence, allowing a rule in any context. -/
def Derives (r : List A → List A → Prop) : List A → List A → Prop :=
  EqvGen (fun x y => ∃ l t a b, r a b ∧ x = l ++ a ++ t ∧ y = l ++ b ++ t)

lemma Derives.trans {r : List A → List A → Prop} {x y z : List A}
    (h : Derives r x y) (k : Derives r y z) : Derives r x z :=
  EqvGen.trans _ _ _ h k

lemma Derives.map {r : List A → List A → Prop} {s : List B → List B → Prop}
    (e : A → B) (he : ∀ a b, r a b → s (a.map e) (b.map e)) {x y : List A}
    (h : Derives r x y) : Derives s (x.map e) (y.map e) := by
  induction h with
  | rel x y h =>
    obtain ⟨l, t, a, b, hab, rfl, rfl⟩ := h
    exact EqvGen.rel _ _ ⟨l.map e, t.map e, _, _, he a b hab,
      by simp only [List.map_append], by simp only [List.map_append]⟩
  | refl => exact EqvGen.refl _
  | symm _ _ _ ih => exact EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih ik => exact ih.trans ik

/- Use all sound rules with both sides of length at most two.
Equality of the actions is automatically stable under arbitrary contexts. -/
def Short (f : A → X → X) (a b : List A) : Prop :=
  a.length ≤ 2 ∧ b.length ≤ 2 ∧ ∀ z, a.foldr f z = b.foldr f z

lemma short_rule (f : A → X → X) (l t a b : List A)
    (h : ∀ z, a.foldr f z = b.foldr f z)
    (ha : a.length ≤ 2 := by simp) (hb : b.length ≤ 2 := by simp) :
    Derives (Short f) (l ++ (a ++ t)) (l ++ (b ++ t)) :=
  EqvGen.rel _ _ ⟨l, t, a, b, ⟨ha, hb, h⟩, (List.append_assoc _ _ _).symm,
    (List.append_assoc _ _ _).symm⟩

lemma sound {f : A → X → X} {x y : List A} (h : Derives (Short f) x y) :
    ∀ z, x.foldr f z = y.foldr f z := by
  induction h with
  | rel x y h =>
    obtain ⟨l, t, a, b, ⟨_, _, e⟩, rfl, rfl⟩ := h
    intro z
    rw [List.foldr_append, List.foldr_append, List.foldr_append, List.foldr_append, e]
  | refl => exact fun _ => rfl
  | symm _ _ _ ih => exact fun z => (ih z).symm
  | trans _ _ _ _ _ ih ik => exact fun z => (ih z).trans (ik z)

lemma number_rules [Finite B] (f : A → X → X) (e : A ≃ B) :
    ∃ rules : Finset (List B × List B), ∀ x y,
      Derives (Short f) x y ↔
        Derives (fun a b => (a, b) ∈ rules) (x.map e) (y.map e) := by
  classical
  let s : Set (List B × List B) :=
    {p | Short f (p.1.map e.symm) (p.2.map e.symm)}
  have h : s.Finite := by
    apply ((List.finite_length_le B 2).prod (List.finite_length_le B 2)).subset
    rintro ⟨a, b⟩ ⟨ha, hb, _⟩
    exact ⟨by simpa using ha, by simpa using hb⟩
  have mem (a b : List B) : (a, b) ∈ h.toFinset ↔ Short f (a.map e.symm) (b.map e.symm) :=
    h.mem_toFinset
  refine ⟨h.toFinset, fun x y => ⟨fun d => d.map e ?_, fun d => ?_⟩⟩
  · intro a b hab
    exact (mem _ _).mpr (by simpa using hab)
  · have hd := d.map e.symm (fun a b => (mem a b).mp)
    simpa using hd

end Words

section Simulation

/- A letter denotes a transformation of a right half-tape and a predicate
on left half-tapes. Read the word from right to left. The head turns the
assembled right side into a test for termination, awaiting the left side.
The two end markers reset the corresponding tape to blanks. -/
abbrev Letter (Γ Λ : Type) := Option Γ ⊕ Option Γ ⊕ Option (Λ × Γ)

variable {Γ Λ : Type}

def west (x : Option Γ) : Letter Γ Λ := .inl x
def east (x : Option Γ) : Letter Γ Λ := .inr (.inl x)
def head (q : Λ) (a : Γ) : Letter Γ Λ := .inr (.inr (some (q, a)))
def stop : Letter Γ Λ := .inr (.inr none)

def leftWord (l : List Γ) : List (Letter Γ Λ) :=
  west none :: l.reverse.map (fun a => west (some a))

def rightWord (r : List Γ) : List (Letter Γ Λ) :=
  r.map (fun a => east (some a)) ++ [east none]

def word (q : Λ) (a : Γ) (l r : List Γ) : List (Letter Γ Λ) :=
  leftWord l ++ head q a :: rightWord r

lemma leftWord_cons (a : Γ) (l : List Γ) :
    leftWord (Λ := Λ) (a :: l) = leftWord l ++ [west (some a)] := by
  simp [leftWord]

lemma rightWord_cons (a : Γ) (r : List Γ) :
    rightWord (Λ := Λ) (a :: r) = east (some a) :: rightWord r := rfl

variable [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ)

abbrev Space (Γ : Type) [Inhabited Γ] := ListBlank Γ × (ListBlank Γ → Prop)

def act : Letter Γ Λ → Space Γ → Space Γ
  | .inl none, z => (z.1, fun _ => z.2 (ListBlank.mk []))
  | .inl (some a), z => (z.1, fun L => z.2 (L.cons a))
  | .inr (.inl none), z => (ListBlank.mk [], z.2)
  | .inr (.inl (some a)), z => (z.1.cons a, z.2)
  | .inr (.inr none), _ => (ListBlank.mk [], fun _ => True)
  | .inr (.inr (some (q, a))), z =>
      (ListBlank.mk [], fun L => (StateTransition.eval (TM0.step M) ⟨q, ⟨a, L, z.1⟩⟩).Dom)

lemma read_right (r : List Γ) (z : Space Γ) :
    ((rightWord r).foldr (act M) z).1 = ListBlank.mk r := by
  induction r with
  | nil => rfl
  | cons a r ih => exact congrArg (ListBlank.cons a) ih

lemma reflect_halt (q : Λ) (a : Γ) (r : List Γ)
    (h : Derives (Short (act M)) (word q a [] r) [stop]) :
    (StateTransition.eval (TM0.step M) ⟨q, ⟨a, ListBlank.mk [], ListBlank.mk r⟩⟩).Dom := by
  let z : Space Γ := (ListBlank.mk [], fun _ => False)
  have e := congrArg (fun t : Space Γ => t.2 (ListBlank.mk [])) (sound h z)
  change (StateTransition.eval (TM0.step M)
    ⟨q, ⟨a, ListBlank.mk [], ((rightWord r).foldr (act M) z).1⟩⟩).Dom = True at e
  rw [read_right] at e
  exact e.mpr trivial

lemma same_dom {c d : TM0.Cfg Γ Λ} (h : TM0.step M c = some d) :
    (StateTransition.eval (TM0.step M) c).Dom = (StateTransition.eval (TM0.step M) d).Dom :=
  congrArg Part.Dom (StateTransition.reaches_eval (f := TM0.step M)
    (a := c) (b := d) (ReflTransGen.single h))

/- Each instruction gives a local equality of actions. -/
lemma write_cell {q q' : Λ} {a b : Γ} (h : M q a = some (q', .write b)) (l r : List Γ) :
    Derives (Short (act M)) (word q a l r) (word q' b l r) := by
  refine short_rule (act M) (leftWord l) (rightWord r) [head q a] [head q' b] ?_
  rintro ⟨R, P⟩
  refine Prod.ext (by rfl) ?_
  funext L
  exact same_dom M (c := ⟨q, ⟨a, L, R⟩⟩) (d := ⟨q', ⟨b, L, R⟩⟩)
    (by rw [TM0.step, h]; rfl)

lemma move_left {q q' : Λ} {a : Γ} (h : M q a = some (q', .move .left))
    (b : Γ) (l r : List Γ) :
    Derives (Short (act M)) (word q a (b :: l) r) (word q' b l (a :: r)) := by
  have t := short_rule (act M) (leftWord l) (rightWord r) [west (some b), head q a] [head q' b, east (some a)]
    (by
      rintro ⟨R, P⟩
      refine Prod.ext (by rfl) ?_
      funext L
      exact same_dom M (c := ⟨q, ⟨a, L.cons b, R⟩⟩) (d := ⟨q', ⟨b, L, R.cons a⟩⟩)
        (by simp [TM0.step, h, Tape.move]))
  simpa only [word, leftWord_cons, rightWord_cons, List.append_assoc, List.cons_append, List.nil_append]
    using t

lemma move_right {q q' : Λ} {a : Γ} (h : M q a = some (q', .move .right))
    (b : Γ) (l r : List Γ) :
    Derives (Short (act M)) (word q a l (b :: r)) (word q' b (a :: l) r) := by
  have t := short_rule (act M) (leftWord l) (rightWord r) [head q a, east (some b)] [west (some a), head q' b]
    (by
      rintro ⟨R, P⟩
      refine Prod.ext (by rfl) ?_
      funext L
      exact same_dom M (c := ⟨q, ⟨a, L, R.cons b⟩⟩) (d := ⟨q', ⟨b, L.cons a, R⟩⟩)
        (by simp [TM0.step, h, Tape.move]))
  simpa only [word, leftWord_cons, rightWord_cons, List.append_assoc, List.cons_append, List.nil_append]
    using t

/- Expose a blank when crossing a boundary. Since a half-tape is taken
modulo trailing blanks, these are also equalities of actions. -/
lemma pad_left (q : Λ) (a : Γ) (l r : List Γ) :
    Derives (Short (act M)) (word q a l r) (word q a (l.headI :: l.tail) r) := by
  cases l with
  | cons => exact EqvGen.refl _
  | nil =>
    refine short_rule (act M) [] (head q a :: rightWord r) [west none] [west none, west (some default)] ?_
    rintro ⟨R, P⟩
    refine Prod.ext (by rfl) ?_
    funext L
    exact congrArg P (ListBlank.cons_head_tail (ListBlank.mk [])).symm

lemma pad_right (q : Λ) (a : Γ) (l r : List Γ) :
    Derives (Short (act M)) (word q a l r) (word q a l (r.headI :: r.tail)) := by
  cases r with
  | cons => exact EqvGen.refl _
  | nil =>
    have t := short_rule (act M) (leftWord l ++ [head q a]) [] [east none] [east (some default), east none]
      (fun z => by
        refine Prod.ext ?_ (by rfl)
        exact (ListBlank.cons_head_tail (ListBlank.mk [])).symm)
    simpa [word, rightWord] using t

/- The stop letter ignores both arguments. It can erase the whole tape. -/
lemma erase (l r : List Γ) :
    Derives (Short (act M)) (leftWord l ++ stop :: rightWord r) [stop] := by
  induction l with
  | cons b l ih =>
    rw [leftWord_cons, List.append_assoc]
    exact (short_rule (act M) (leftWord l) (rightWord r) [west (some b), stop] [stop] (fun _ => rfl)).trans ih
  | nil =>
    refine (short_rule (act M) [] (rightWord r) [west none, stop] [stop] (fun _ => rfl)).trans ?_
    induction r with
    | nil => exact short_rule (act M) [] [] [stop, east none] [stop] (fun _ => rfl)
    | cons b r ih =>
      exact (short_rule (act M) [] (rightWord r) [stop, east (some b)] [stop] (fun _ => rfl)).trans ih

lemma halt_rule {q : Λ} {a : Γ} (h : M q a = none) (l r : List Γ) :
    Derives (Short (act M)) (word q a l r) [stop] := by
  refine (short_rule (act M) (leftWord l) (rightWord r) [head q a] [stop] ?_).trans (erase M l r)
  rintro ⟨R, P⟩
  refine Prod.ext (by rfl) ?_
  funext L
  refine propext ⟨fun _ => trivial, fun _ => ?_⟩
  exact Part.dom_iff_mem.mpr ⟨⟨q, ⟨a, L, R⟩⟩,
    StateTransition.mem_eval.mpr ⟨.refl, by rw [TM0.step, h]; rfl⟩⟩

/- Induct over a terminating computation. The finite lists representing
the two half-tapes may change length during the computation. -/
lemma complete (q : Λ) (a : Γ) (l r : List Γ)
    (h : (StateTransition.eval (TM0.step M)
      ⟨q, ⟨a, ListBlank.mk l, ListBlank.mk r⟩⟩).Dom) :
    Derives (Short (act M)) (word q a l r) [stop] := by
  let C (c : TM0.Cfg Γ Λ) := ∀ q a l r,
    c = ⟨q, ⟨a, ListBlank.mk l, ListBlank.mk r⟩⟩ →
    Derives (Short (act M)) (word q a l r) [stop]
  refine StateTransition.evalInduction (C := C) (Part.get_mem h) ?_ q a l r rfl
  rintro _ _ ih q a l r rfl
  rcases e : M q a with _ | ⟨q', (d | b)⟩
  · exact halt_rule M e l r
  · cases d with
    | left =>
      refine (pad_left M q a l r).trans
        ((move_left M e l.headI l.tail r).trans (ih _ ?_ q' l.headI l.tail (a :: r) rfl))
      rw [TM0.step, e]
      rfl
    | right =>
      refine (pad_right M q a l r).trans
        ((move_right M e r.headI l r.tail).trans (ih _ ?_ q' r.headI (a :: l) r.tail rfl))
      rw [TM0.step, e]
      rfl
  · refine (write_cell M e l r).trans (ih _ ?_ q' b l r rfl)
    rw [TM0.step, e]
    rfl

lemma simulation (w : List Γ) : (TM0.eval M w).Dom ↔
    Derives (Short (act M)) (word default w.headI [] w.tail) [stop] :=
  ⟨complete M _ _ _ _, reflect_halt M _ _ _⟩

end Simulation

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [Fintype Γ] [Primcodable Γ]

lemma start_prim {k : ℕ} (e : Letter Γ Λ → Fin k) :
    Primrec fun w : List Γ => (word (default : Λ) w.headI [] w.tail).map e := by
  have ht : Primrec fun w : List Γ => w.tail.map (fun a => e (east (some a))) :=
    Primrec.list_map Primrec.list_tail
      ((Primrec.dom_finite (fun a => e (east (some a)))).comp₂ Primrec₂.right)
  have hh : Primrec fun w : List Γ => e (head default w.headI) :=
    (Primrec.dom_finite (fun a => e (head default a))).comp Primrec.list_headI
  refine (Primrec.list_cons.comp (Primrec.const (e (west none))) (Primrec.list_cons.comp hh
    (Primrec.list_append.comp ht (Primrec.const [e (east none)])))).of_eq ?_
  intro w
  simp [word, leftWord, rightWord, Function.comp_def]

lemma thue (M : TM0.Machine Γ Λ) {S : Finset Λ} (hs : TM0.Supports M ↑S) :
    ∃ (k : ℕ) (rules : Finset (List (Fin k) × List (Fin k))) (goal : List (Fin k))
      (start : List Γ → List (Fin k)), Primrec start ∧
      ∀ w, (TM0.eval M w).Dom ↔ Derives (fun a b => (a, b) ∈ rules) (start w) goal := by
  let _ : Inhabited S := ⟨⟨default, hs.1⟩⟩
  obtain ⟨N, hN⟩ := restrict_machine M hs
  let e := Fintype.equivFin (Letter Γ S)
  obtain ⟨rules, hr⟩ := number_rules (act N) e
  exact ⟨_, rules, [stop].map e, _, start_prim e, fun w =>
    (hN w).symm.trans ((simulation N w).trans (hr _ _))⟩

end ThueMachine

open ThueMachine Turing Turing.PartrecToTM2 in
theorem OMA.solution : OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H1_R1.H1 := by
  obtain ⟨p, hp⟩ := evaluator
  let _ : Fintype K' := Fintype.ofList [.main, .rev, .aux, .stack] (by
    intro k
    cases k <;> simp)
  let _ : Primcodable Cell := Primcodable.ofEquiv _ (Fintype.equivFin Cell)
  let _ : Inhabited Λ' := ⟨trNormal p Cont'.halt⟩
  have hs := TM1to0.tr_supports _ (TM2to1.tr_supports program
    (PartrecToTM2.tr_supports p Cont'.halt))
  obtain ⟨k, rules, goal, start, hstart, hw⟩ := thue _ hs
  refine ⟨k, rules, goal, start ∘ inputTape, (hstart.comp input_prim).to_comp, fun c => ?_⟩
  exact (hp c).symm.trans ((translated p c).symm.trans (hw _))
