import Mathlib.Init

/-!
# Kleene Function Realizability, Oracle Reductions, and Second-Order Arithmetic (mo-435746)

First-principles formalization of Kleene's second algebra (`K2App`), Kleene partial recursive
computability (`evalCode`, `Computable`), Kleene function realizability for first-order
arithmetic (`Realizes`, `ConstructivelyTrue`), and the syntactic reduction of constructive
arithmetical truth to true second-order arithmetic (`SOFormula`, `ctToSO`).

The main theorem establishes four core results:
1. Determinism and finite-prefix continuity of Kleene's second algebra application `K2App`.
2. Classical soundness and completeness of Kleene function realizability: a first-order
   arithmetic formula has a function realizer if and only if it is classically true; in
   particular, every constructively true statement is classically true.
3. Strict separation between constructive and classical truth via the self-halting problem
   `SelfHalts` (together with non-realizability of the number-realizability pathology
   `LEM(0') -> bot`), and the exact characterization of computable realizability of
   oracle-excluded-middle implications `LEM(P) -> LEM(Q)` as computable `K2`-Turing
   reducibility `K2TuringRed Q P`.
4. Exact correctness of the explicit syntactic translation `ctToSO` from pure first-order
   arithmetic to second-order arithmetic, proving `CT <=_m Th(N_2)`.
-/

namespace OMA.S_mo_435746

/-- Cantor pairing function on natural numbers. -/
def pair (a b : Nat) : Nat :=
  (a + b) * (a + b + 1) / 2 + b

/-- Fuel-bounded auxiliary decoder for the Cantor pairing function. -/
def unpairFuel : Nat → Nat → Nat → Nat × Nat
  | 0, r, k => (k - r, r)
  | fuel + 1, r, k =>
    if r ≤ k then (k - r, r)
    else unpairFuel fuel (r - (k + 1)) (k + 1)

/-- First projection of the Cantor pairing function. -/
def unpair1 (z : Nat) : Nat :=
  (unpairFuel z z 0).1

/-- Second projection of the Cantor pairing function. -/
def unpair2 (z : Nat) : Nat :=
  (unpairFuel z z 0).2

/-- Prefix encoding of the first `k` values of an oracle `β : Nat → Nat`. -/
def rawPrefix (β : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => pair (rawPrefix β j) (β j + 1)

/-- Kleene's second algebra partial continuous application `α | β ≃ γ`. -/
def K2App (α β γ : Nat → Nat) : Prop :=
  ∀ n, ∃ k,
    (∀ j, j < k → α (pair n (pair j (rawPrefix β j))) = 0) ∧
    α (pair n (pair k (rawPrefix β k))) = γ n + 1

/-- Left projection of a Baire-space pair. -/
def k2Fst (α : Nat → Nat) : Nat → Nat :=
  fun n => α (2 * n)

/-- Right projection of a Baire-space pair. -/
def k2Snd (α : Nat → Nat) : Nat → Nat :=
  fun n => α (2 * n + 1)

/-- Tail of a Baire-space function after dropping coordinate `0`. -/
def k2Tail (α : Nat → Nat) : Nat → Nat :=
  fun n => α (n + 1)

/-- `n`-th slice of a Baire-space function via Cantor pairing. -/
def k2Slice (α : Nat → Nat) (n : Nat) : Nat → Nat :=
  fun m => α (pair n m)

/-- Fuel-bounded search for minimalization (`rfind`) in `evalCode`. -/
def rfindAux (f : Nat → Option Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | rem + 1, k =>
    match f k with
    | none => none
    | some 0 => some k
    | some (_ + 1) => rfindAux f rem (k + 1)

/-- Fuel-bounded evaluator for Kleene partial recursive codes encoded as natural numbers.
    Tag `unpair1 e`: 0=zero, 1=succ, 2=left, 3=right, 4=pair, 5=comp, 6=prec, >=7=rfind. -/
def evalCode : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | s + 1, e, n =>
    let tag := unpair1 e
    let p := unpair2 e
    match tag with
    | 0 => some 0
    | 1 => some (n + 1)
    | 2 => some (unpair1 n)
    | 3 => some (unpair2 n)
    | 4 =>
      match evalCode s (unpair1 p) n, evalCode s (unpair2 p) n with
      | some v1, some v2 => some (pair v1 v2)
      | _, _ => none
    | 5 =>
      match evalCode s (unpair2 p) n with
      | some v2 => evalCode s (unpair1 p) v2
      | none => none
    | 6 =>
      let x := unpair1 n
      let y := unpair2 n
      match y with
      | 0 => evalCode s (unpair1 p) x
      | y' + 1 =>
        match evalCode s e (pair x y') with
        | some r => evalCode s (unpair2 p) (pair x (pair y' r))
        | none => none
    | _ =>
      rfindAux (fun k => evalCode s p (pair n k)) (s + 1) 0

/-- A total function `f : Nat → Nat` is computable if it is computed by some Kleene code. -/
def Computable (f : Nat → Nat) : Prop :=
  ∃ e, ∀ n, ∃ s, evalCode s e n = some (f n)

/-- The diagonal self-halting predicate on Kleene codes. -/
def SelfHalts (e : Nat) : Prop :=
  ∃ s v, evalCode s e e = some v

/-- Computable `K2`-Turing reducibility: a computable `K2`-functional maps every
    characteristic function of `P` to a characteristic function of `Q`. -/
def K2TuringRed (Q P : Nat → Prop) : Prop :=
  ∃ α, Computable α ∧
    ∀ χ, (∀ n, χ n = 0 ↔ P n) →
      ∃ γ, K2App α χ γ ∧ (∀ m, γ m = 0 ↔ Q m)

/-- Prepend a natural number to a de Bruijn variable environment. -/
def consEnv (a : Nat) (ρ : Nat → Nat) : Nat → Nat
  | 0 => a
  | n + 1 => ρ n

/-- First-order arithmetic terms with de Bruijn variables. -/
inductive ArithTerm : Type
  | var : Nat → ArithTerm
  | zero : ArithTerm
  | succ : ArithTerm → ArithTerm
  | add : ArithTerm → ArithTerm → ArithTerm
  | mul : ArithTerm → ArithTerm → ArithTerm

/-- Standard evaluation of first-order arithmetic terms. -/
def evalTerm (ρ : Nat → Nat) : ArithTerm → Nat
  | ArithTerm.var i => ρ i
  | ArithTerm.zero => 0
  | ArithTerm.succ t => evalTerm ρ t + 1
  | ArithTerm.add s t => evalTerm ρ s + evalTerm ρ t
  | ArithTerm.mul s t => evalTerm ρ s * evalTerm ρ t

/-- First-order arithmetic formulas (optionally referencing indexed unary predicates). -/
inductive ArithFormula : Type
  | eq : ArithTerm → ArithTerm → ArithFormula
  | bot : ArithFormula
  | pred : Nat → ArithTerm → ArithFormula
  | conj : ArithFormula → ArithFormula → ArithFormula
  | disj : ArithFormula → ArithFormula → ArithFormula
  | imp : ArithFormula → ArithFormula → ArithFormula
  | all : ArithFormula → ArithFormula
  | ex : ArithFormula → ArithFormula

/-- Pure first-order arithmetic formulas contain no external predicate symbols. -/
def PureArith : ArithFormula → Prop
  | ArithFormula.eq _ _ => True
  | ArithFormula.bot => True
  | ArithFormula.pred _ _ => False
  | ArithFormula.conj φ ψ => PureArith φ ∧ PureArith ψ
  | ArithFormula.disj φ ψ => PureArith φ ∧ PureArith ψ
  | ArithFormula.imp φ ψ => PureArith φ ∧ PureArith ψ
  | ArithFormula.all φ => PureArith φ
  | ArithFormula.ex φ => PureArith φ

/-- Classical truth of a first-order arithmetic formula under oracle family `O`. -/
def Holds (O : Nat → Nat → Prop) (ρ : Nat → Nat) : ArithFormula → Prop
  | ArithFormula.eq s t => evalTerm ρ s = evalTerm ρ t
  | ArithFormula.bot => False
  | ArithFormula.pred idx t => O idx (evalTerm ρ t)
  | ArithFormula.conj φ ψ => Holds O ρ φ ∧ Holds O ρ ψ
  | ArithFormula.disj φ ψ => Holds O ρ φ ∨ Holds O ρ ψ
  | ArithFormula.imp φ ψ => Holds O ρ φ → Holds O ρ ψ
  | ArithFormula.all φ => ∀ n, Holds O (consEnv n ρ) φ
  | ArithFormula.ex φ => ∃ n, Holds O (consEnv n ρ) φ

/-- Kleene function realizability (`α ⊩ φ`) in Kleene's second algebra. -/
def Realizes (O : Nat → Nat → Prop) (α ρ : Nat → Nat) : ArithFormula → Prop
  | ArithFormula.eq s t => evalTerm ρ s = evalTerm ρ t
  | ArithFormula.bot => False
  | ArithFormula.pred idx t => O idx (evalTerm ρ t)
  | ArithFormula.conj φ ψ => Realizes O (k2Fst α) ρ φ ∧ Realizes O (k2Snd α) ρ ψ
  | ArithFormula.disj φ ψ =>
      (α 0 = 0 ∧ Realizes O (k2Tail α) ρ φ) ∨
      (α 0 ≠ 0 ∧ Realizes O (k2Tail α) ρ ψ)
  | ArithFormula.imp φ ψ =>
      ∀ β, Realizes O β ρ φ → ∃ γ, K2App α β γ ∧ Realizes O γ ρ ψ
  | ArithFormula.all φ => ∀ n, Realizes O (k2Slice α n) (consEnv n ρ) φ
  | ArithFormula.ex φ => Realizes O (k2Tail α) (consEnv (α 0) ρ) φ

/-- Constructive truth: realizability by a computable function under Kleene function realizability. -/
def ConstructivelyTrue (O : Nat → Nat → Prop) (ρ : Nat → Nat) (φ : ArithFormula) : Prop :=
  ∃ α, Computable α ∧ Realizes O α ρ φ

/-- The excluded-middle schema `∀ x, O_i(x) ∨ ¬ O_i(x)` as a first-order formula. -/
def lemFormula (i : Nat) : ArithFormula :=
  ArithFormula.all
    (ArithFormula.disj
      (ArithFormula.pred i (ArithTerm.var 0))
      (ArithFormula.imp (ArithFormula.pred i (ArithTerm.var 0)) ArithFormula.bot))

/-- Prepend a function to a second-order de Bruijn function environment. -/
def consFEnv (f : Nat → Nat) (F : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0 => f
  | i + 1 => F i

/-- Terms of second-order arithmetic (with separate number and function de Bruijn indices). -/
inductive SOTerm : Type
  | nvar : Nat → SOTerm
  | zero : SOTerm
  | succ : SOTerm → SOTerm
  | add : SOTerm → SOTerm → SOTerm
  | mul : SOTerm → SOTerm → SOTerm
  | fapp : Nat → SOTerm → SOTerm

/-- Standard evaluation of second-order arithmetic terms. -/
def evalSOTerm (F : Nat → Nat → Nat) (ρ : Nat → Nat) : SOTerm → Nat
  | SOTerm.nvar i => ρ i
  | SOTerm.zero => 0
  | SOTerm.succ t => evalSOTerm F ρ t + 1
  | SOTerm.add s t => evalSOTerm F ρ s + evalSOTerm F ρ t
  | SOTerm.mul s t => evalSOTerm F ρ s * evalSOTerm F ρ t
  | SOTerm.fapp fv t => F fv (evalSOTerm F ρ t)

/-- Formulas of second-order arithmetic (`L_2`). -/
inductive SOFormula : Type
  | eq : SOTerm → SOTerm → SOFormula
  | bot : SOFormula
  | conj : SOFormula → SOFormula → SOFormula
  | disj : SOFormula → SOFormula → SOFormula
  | imp : SOFormula → SOFormula → SOFormula
  | allN : SOFormula → SOFormula
  | exN : SOFormula → SOFormula
  | allF : SOFormula → SOFormula
  | exF : SOFormula → SOFormula

/-- Standard truth in the full model of second-order arithmetic `N_2`. -/
def SOHolds (F : Nat → Nat → Nat) (ρ : Nat → Nat) : SOFormula → Prop
  | SOFormula.eq s t => evalSOTerm F ρ s = evalSOTerm F ρ t
  | SOFormula.bot => False
  | SOFormula.conj φ ψ => SOHolds F ρ φ ∧ SOHolds F ρ ψ
  | SOFormula.disj φ ψ => SOHolds F ρ φ ∨ SOHolds F ρ ψ
  | SOFormula.imp φ ψ => SOHolds F ρ φ → SOHolds F ρ ψ
  | SOFormula.allN φ => ∀ n, SOHolds F (consEnv n ρ) φ
  | SOFormula.exN φ => ∃ n, SOHolds F (consEnv n ρ) φ
  | SOFormula.allF φ => ∀ f, SOHolds (consFEnv f F) ρ φ
  | SOFormula.exF φ => ∃ f, SOHolds (consFEnv f F) ρ φ

/-- Lift number variable indices in an `SOTerm` by `d`. -/
def liftSOTermN (d : Nat) : SOTerm → SOTerm
  | SOTerm.nvar i => SOTerm.nvar (i + d)
  | SOTerm.zero => SOTerm.zero
  | SOTerm.succ t => SOTerm.succ (liftSOTermN d t)
  | SOTerm.add s t => SOTerm.add (liftSOTermN d s) (liftSOTermN d t)
  | SOTerm.mul s t => SOTerm.mul (liftSOTermN d s) (liftSOTermN d t)
  | SOTerm.fapp fv t => SOTerm.fapp fv (liftSOTermN d t)

/-- Numerals in `SOTerm`. -/
def soNat : Nat → SOTerm
  | 0 => SOTerm.zero
  | n + 1 => SOTerm.succ (soNat n)

/-- Negation abbreviation in `SOFormula`. -/
def soNeg (φ : SOFormula) : SOFormula :=
  SOFormula.imp φ SOFormula.bot

/-- Strict inequality `a < b` in `SOFormula`, shifting `a, b` under the existential binder. -/
def soLt (a b : SOTerm) : SOFormula :=
  SOFormula.exN
    (SOFormula.eq (SOTerm.add (liftSOTermN 1 a) (SOTerm.succ (SOTerm.nvar 0))) (liftSOTermN 1 b))

/-- Polynomial equation `pair a b = p` in `SOFormula`: `2 * p = (a + b) * (a + b + 1) + 2 * b`. -/
def soPairEq (a b p : SOTerm) : SOFormula :=
  SOFormula.eq
    (SOTerm.mul (soNat 2) p)
    (SOTerm.add
      (SOTerm.mul (SOTerm.add a b) (SOTerm.succ (SOTerm.add a b)))
      (SOTerm.mul (soNat 2) b))

/-- Syntactic embedding of a first-order arithmetic term into `SOTerm`. -/
def soArithTerm : ArithTerm → SOTerm
  | ArithTerm.var i => SOTerm.nvar i
  | ArithTerm.zero => SOTerm.zero
  | ArithTerm.succ t => SOTerm.succ (soArithTerm t)
  | ArithTerm.add s t => SOTerm.add (soArithTerm s) (soArithTerm t)
  | ArithTerm.mul s t => SOTerm.mul (soArithTerm s) (soArithTerm t)

/-- `SOFormula` expressing `K2App (F fa) (F fb) (F fg)`. -/
def soK2App (fa fb fg : Nat) : SOFormula :=
  SOFormula.allN
    (SOFormula.exF
      (SOFormula.conj
        (SOFormula.eq (SOTerm.fapp 0 SOTerm.zero) SOTerm.zero)
        (SOFormula.conj
          (SOFormula.allN
            (soPairEq
              (SOTerm.fapp 0 (SOTerm.nvar 0))
              (SOTerm.succ (SOTerm.fapp (fb + 1) (SOTerm.nvar 0)))
              (SOTerm.fapp 0 (SOTerm.succ (SOTerm.nvar 0)))))
          (SOFormula.exN
            (SOFormula.conj
              (SOFormula.allN
                (SOFormula.imp
                  (soLt (SOTerm.nvar 0) (SOTerm.nvar 1))
                  (SOFormula.exN
                    (SOFormula.exN
                      (SOFormula.conj
                        (soPairEq (SOTerm.nvar 2) (SOTerm.fapp 0 (SOTerm.nvar 2)) (SOTerm.nvar 1))
                        (SOFormula.conj
                          (soPairEq (SOTerm.nvar 4) (SOTerm.nvar 1) (SOTerm.nvar 0))
                          (SOFormula.eq (SOTerm.fapp (fa + 1) (SOTerm.nvar 0)) SOTerm.zero)))))))
              (SOFormula.exN
                (SOFormula.exN
                  (SOFormula.conj
                    (soPairEq (SOTerm.nvar 2) (SOTerm.fapp 0 (SOTerm.nvar 2)) (SOTerm.nvar 1))
                    (SOFormula.conj
                      (soPairEq (SOTerm.nvar 3) (SOTerm.nvar 1) (SOTerm.nvar 0))
                      (SOFormula.eq
                        (SOTerm.fapp (fa + 1) (SOTerm.nvar 0))
                        (SOTerm.succ (SOTerm.fapp (fg + 1) (SOTerm.nvar 3)))))))))))))

/-- Syntactic second-order formula expressing `Realizes (fun _ _ => False) (F fa) ρ φ`. -/
def soRealizes (fa : Nat) : ArithFormula → SOFormula
  | ArithFormula.eq s t => SOFormula.eq (soArithTerm s) (soArithTerm t)
  | ArithFormula.bot => SOFormula.bot
  | ArithFormula.pred _ _ => SOFormula.bot
  | ArithFormula.conj φ ψ =>
    SOFormula.exF
      (SOFormula.exF
        (SOFormula.conj
          (SOFormula.allN
            (SOFormula.eq
              (SOTerm.fapp 1 (SOTerm.nvar 0))
              (SOTerm.fapp (fa + 2) (SOTerm.mul (soNat 2) (SOTerm.nvar 0)))))
          (SOFormula.conj
            (SOFormula.allN
              (SOFormula.eq
                (SOTerm.fapp 0 (SOTerm.nvar 0))
                (SOTerm.fapp (fa + 2) (SOTerm.succ (SOTerm.mul (soNat 2) (SOTerm.nvar 0))))))
            (SOFormula.conj (soRealizes 1 φ) (soRealizes 0 ψ)))))
  | ArithFormula.disj φ ψ =>
    SOFormula.exF
      (SOFormula.conj
        (SOFormula.allN
          (SOFormula.eq
            (SOTerm.fapp 0 (SOTerm.nvar 0))
            (SOTerm.fapp (fa + 1) (SOTerm.succ (SOTerm.nvar 0)))))
        (SOFormula.disj
          (SOFormula.conj
            (SOFormula.eq (SOTerm.fapp (fa + 1) SOTerm.zero) SOTerm.zero)
            (soRealizes 0 φ))
          (SOFormula.conj
            (soNeg (SOFormula.eq (SOTerm.fapp (fa + 1) SOTerm.zero) SOTerm.zero))
            (soRealizes 0 ψ))))
  | ArithFormula.imp φ ψ =>
    SOFormula.allF
      (SOFormula.imp
        (soRealizes 0 φ)
        (SOFormula.exF
          (SOFormula.conj (soK2App (fa + 2) 1 0) (soRealizes 0 ψ))))
  | ArithFormula.all φ =>
    SOFormula.allN
      (SOFormula.exF
        (SOFormula.conj
          (SOFormula.allN
            (SOFormula.exN
              (SOFormula.conj
                (soPairEq (SOTerm.nvar 2) (SOTerm.nvar 1) (SOTerm.nvar 0))
                (SOFormula.eq (SOTerm.fapp 0 (SOTerm.nvar 1)) (SOTerm.fapp (fa + 1) (SOTerm.nvar 0))))))
          (soRealizes 0 φ)))
  | ArithFormula.ex φ =>
    SOFormula.exN
      (SOFormula.conj
        (SOFormula.eq (SOTerm.nvar 0) (SOTerm.fapp fa SOTerm.zero))
        (SOFormula.exF
          (SOFormula.conj
            (SOFormula.allN
              (SOFormula.eq
                (SOTerm.fapp 0 (SOTerm.nvar 0))
                (SOTerm.fapp (fa + 1) (SOTerm.succ (SOTerm.nvar 0)))))
            (soRealizes 0 φ))))

/-- Lookup `T (pair s (pair e n)) = val` in `SOFormula` for table function `fvar ft`. -/
def soTabEq (ft : Nat) (s e n val : SOTerm) : SOFormula :=
  SOFormula.exN
    (SOFormula.exN
      (SOFormula.conj
        (soPairEq (liftSOTermN 2 e) (liftSOTermN 2 n) (SOTerm.nvar 1))
        (SOFormula.conj
          (soPairEq (liftSOTermN 2 s) (SOTerm.nvar 1) (SOTerm.nvar 0))
          (SOFormula.eq (SOTerm.fapp ft (SOTerm.nvar 0)) (liftSOTermN 2 val)))))

/-- `SOFormula` characterizing the unique evaluation table `T (pair s (pair e n)) = encodeOpt (evalCode s e n)`
    at function variable `ft`. -/
def soEvalTable (ft : Nat) : SOFormula :=
  let base :=
    SOFormula.allN (SOFormula.allN
      (soTabEq ft SOTerm.zero (SOTerm.nvar 1) (SOTerm.nvar 0) SOTerm.zero))
  let tag0 :=
    SOFormula.imp (SOFormula.eq (SOTerm.nvar 2) (soNat 0))
      (SOFormula.eq (SOTerm.nvar 0) (soNat 1))
  let tag1 :=
    SOFormula.imp (SOFormula.eq (SOTerm.nvar 2) (soNat 1))
      (SOFormula.eq (SOTerm.nvar 0) (SOTerm.succ (SOTerm.succ (SOTerm.nvar 3))))
  let tag2 :=
    SOFormula.imp (SOFormula.eq (SOTerm.nvar 2) (soNat 2))
      (SOFormula.exN (SOFormula.exN
        (SOFormula.conj
          (soPairEq (SOTerm.nvar 1) (SOTerm.nvar 0) (SOTerm.nvar 5))
          (SOFormula.eq (SOTerm.nvar 2) (SOTerm.succ (SOTerm.nvar 1))))))
  let tag3 :=
    SOFormula.imp (SOFormula.eq (SOTerm.nvar 2) (soNat 3))
      (SOFormula.exN (SOFormula.exN
        (SOFormula.conj
          (soPairEq (SOTerm.nvar 1) (SOTerm.nvar 0) (SOTerm.nvar 5))
          (SOFormula.eq (SOTerm.nvar 2) (SOTerm.succ (SOTerm.nvar 0))))))
  let tag4 :=
    SOFormula.imp (SOFormula.eq (SOTerm.nvar 2) (soNat 4))
      (SOFormula.exN (SOFormula.exN (SOFormula.exN (SOFormula.exN
        (SOFormula.conj (soPairEq (SOTerm.nvar 3) (SOTerm.nvar 2) (SOTerm.nvar 5))
        (SOFormula.conj (soTabEq ft (SOTerm.nvar 9) (SOTerm.nvar 3) (SOTerm.nvar 7) (SOTerm.nvar 1))
        (SOFormula.conj (soTabEq ft (SOTerm.nvar 9) (SOTerm.nvar 2) (SOTerm.nvar 7) (SOTerm.nvar 0))
          (SOFormula.disj
            (SOFormula.conj
              (SOFormula.disj (SOFormula.eq (SOTerm.nvar 1) SOTerm.zero)
                              (SOFormula.eq (SOTerm.nvar 0) SOTerm.zero))
              (SOFormula.eq (SOTerm.nvar 4) SOTerm.zero))
            (SOFormula.exN (SOFormula.exN (SOFormula.exN
              (SOFormula.conj (SOFormula.eq (SOTerm.nvar 4) (SOTerm.succ (SOTerm.nvar 2)))
              (SOFormula.conj (SOFormula.eq (SOTerm.nvar 3) (SOTerm.succ (SOTerm.nvar 1)))
              (SOFormula.conj (soPairEq (SOTerm.nvar 2) (SOTerm.nvar 1) (SOTerm.nvar 0))
                (SOFormula.eq (SOTerm.nvar 7) (SOTerm.succ (SOTerm.nvar 0)))))))))))))))))
  let tag5 :=
    SOFormula.imp (SOFormula.eq (SOTerm.nvar 2) (soNat 5))
      (SOFormula.exN (SOFormula.exN (SOFormula.exN
        (SOFormula.conj (soPairEq (SOTerm.nvar 2) (SOTerm.nvar 1) (SOTerm.nvar 4))
        (SOFormula.conj (soTabEq ft (SOTerm.nvar 8) (SOTerm.nvar 1) (SOTerm.nvar 6) (SOTerm.nvar 0))
          (SOFormula.disj
            (SOFormula.conj (SOFormula.eq (SOTerm.nvar 0) SOTerm.zero)
                            (SOFormula.eq (SOTerm.nvar 3) SOTerm.zero))
            (SOFormula.exN
              (SOFormula.conj (SOFormula.eq (SOTerm.nvar 1) (SOTerm.succ (SOTerm.nvar 0)))
                (soTabEq ft (SOTerm.nvar 9) (SOTerm.nvar 3) (SOTerm.nvar 0) (SOTerm.nvar 4))))))))))
  let tag6 :=
    SOFormula.imp (SOFormula.eq (SOTerm.nvar 2) (soNat 6))
      (SOFormula.exN (SOFormula.exN (SOFormula.exN (SOFormula.exN
        (SOFormula.conj (soPairEq (SOTerm.nvar 3) (SOTerm.nvar 2) (SOTerm.nvar 5))
        (SOFormula.conj (soPairEq (SOTerm.nvar 1) (SOTerm.nvar 0) (SOTerm.nvar 7))
          (SOFormula.disj
            (SOFormula.conj (SOFormula.eq (SOTerm.nvar 0) SOTerm.zero)
              (soTabEq ft (SOTerm.nvar 9) (SOTerm.nvar 3) (SOTerm.nvar 1) (SOTerm.nvar 4)))
            (SOFormula.exN (SOFormula.exN (SOFormula.exN
              (SOFormula.conj (SOFormula.eq (SOTerm.nvar 3) (SOTerm.succ (SOTerm.nvar 2)))
              (SOFormula.conj (soPairEq (SOTerm.nvar 4) (SOTerm.nvar 2) (SOTerm.nvar 1))
              (SOFormula.conj (soTabEq ft (SOTerm.nvar 12) (SOTerm.nvar 11) (SOTerm.nvar 1) (SOTerm.nvar 0))
                (SOFormula.disj
                  (SOFormula.conj (SOFormula.eq (SOTerm.nvar 0) SOTerm.zero)
                                  (SOFormula.eq (SOTerm.nvar 7) SOTerm.zero))
                  (SOFormula.exN (SOFormula.exN (SOFormula.exN
                    (SOFormula.conj (SOFormula.eq (SOTerm.nvar 3) (SOTerm.succ (SOTerm.nvar 2)))
                    (SOFormula.conj (soPairEq (SOTerm.nvar 5) (SOTerm.nvar 2) (SOTerm.nvar 1))
                    (SOFormula.conj (soPairEq (SOTerm.nvar 7) (SOTerm.nvar 1) (SOTerm.nvar 0))
                      (soTabEq ft (SOTerm.nvar 15) (SOTerm.nvar 8) (SOTerm.nvar 0) (SOTerm.nvar 10))))))))))))))))))))))
  let tag7 :=
    SOFormula.imp (soLt (soNat 6) (SOTerm.nvar 2))
      (SOFormula.disj
        (SOFormula.exN
          (SOFormula.conj (SOFormula.eq (SOTerm.nvar 1) (SOTerm.succ (SOTerm.nvar 0)))
          (SOFormula.conj (soLt (SOTerm.nvar 0) (SOTerm.succ (SOTerm.nvar 6)))
          (SOFormula.conj
            (SOFormula.exN
              (SOFormula.conj (soPairEq (SOTerm.nvar 5) (SOTerm.nvar 1) (SOTerm.nvar 0))
                (soTabEq ft (SOTerm.nvar 7) (SOTerm.nvar 3) (SOTerm.nvar 0) (soNat 1))))
            (SOFormula.allN
              (SOFormula.imp (soLt (SOTerm.nvar 0) (SOTerm.nvar 1))
                (SOFormula.exN (SOFormula.exN
                  (SOFormula.conj (soPairEq (SOTerm.nvar 7) (SOTerm.nvar 2) (SOTerm.nvar 1))
                    (soTabEq ft (SOTerm.nvar 9) (SOTerm.nvar 5) (SOTerm.nvar 1)
                      (SOTerm.succ (SOTerm.succ (SOTerm.nvar 0)))))))))))))
        (SOFormula.conj (SOFormula.eq (SOTerm.nvar 0) SOTerm.zero)
          (SOFormula.allN
            (SOFormula.imp (soLt (SOTerm.nvar 0) (SOTerm.succ (SOTerm.nvar 6)))
              (SOFormula.disj
                (SOFormula.exN (SOFormula.exN
                  (SOFormula.conj (soLt (SOTerm.nvar 1) (SOTerm.succ (SOTerm.nvar 2)))
                  (SOFormula.conj (soPairEq (SOTerm.nvar 6) (SOTerm.nvar 1) (SOTerm.nvar 0))
                    (soTabEq ft (SOTerm.nvar 8) (SOTerm.nvar 4) (SOTerm.nvar 0) SOTerm.zero)))))
                (SOFormula.exN (SOFormula.exN
                  (SOFormula.conj (soPairEq (SOTerm.nvar 6) (SOTerm.nvar 2) (SOTerm.nvar 1))
                    (soTabEq ft (SOTerm.nvar 8) (SOTerm.nvar 4) (SOTerm.nvar 1)
                      (SOTerm.succ (SOTerm.succ (SOTerm.nvar 0))))))))))))
  let step :=
    SOFormula.allN (SOFormula.allN (SOFormula.allN (SOFormula.allN (SOFormula.allN (SOFormula.allN
      (SOFormula.imp
        (SOFormula.conj
          (soPairEq (SOTerm.nvar 2) (SOTerm.nvar 1) (SOTerm.nvar 4))
          (soTabEq ft (SOTerm.succ (SOTerm.nvar 5)) (SOTerm.nvar 4) (SOTerm.nvar 3) (SOTerm.nvar 0)))
        (SOFormula.conj tag0
          (SOFormula.conj tag1
            (SOFormula.conj tag2
              (SOFormula.conj tag3
                (SOFormula.conj tag4
                  (SOFormula.conj tag5
                    (SOFormula.conj tag6 tag7)))))))))))))
  SOFormula.conj base step

/-- `SOFormula` expressing `Computable (F ` via the evaluation table `soEvalTable`. -/
def soComputable (fa : Nat) : SOFormula :=
  SOFormula.exF
    (SOFormula.conj
      (soEvalTable 0)
      (SOFormula.exN -- e = nvar 0
        (SOFormula.allN -- n = nvar 0, e = nvar 1
          (SOFormula.exN -- s = nvar 0, n = nvar 1, e = nvar 2
            (soTabEq 0 (SOTerm.nvar 0) (SOTerm.nvar 2) (SOTerm.nvar 1)
              (SOTerm.succ (SOTerm.fapp (fa + 1) (SOTerm.nvar 1))))))))

/-- Explicit syntactic many-one reduction from constructive first-order arithmetical truth
    to true second-order arithmetic `Th(N_2)`. -/
def ctToSO (φ : ArithFormula) : SOFormula :=
  SOFormula.exF (SOFormula.conj (soComputable 0) (soRealizes 0 φ))

/-- Main theorem for `mo-435746`:
    1. Determinism and finite-prefix continuity of Kleene's second algebra `K2App`.
    2. Classical soundness and completeness of Kleene function realizability.
    3. Strict separation of constructive truth from classical truth via `SelfHalts`,
       non-realizability of `LEM(0') -> bot`, and exact equivalence between computable
       realizability of `LEM(P) -> LEM(Q)` and computable `K2`-Turing reducibility `K2TuringRed Q P`.
    4. Exact correctness of the explicit syntactic reduction `ctToSO : CT <=_m Th(N_2)`. -/
theorem main :
    -- (1) Determinism and continuity of Kleene's second algebra
    (∀ α β γ₁ γ₂, K2App α β γ₁ → K2App α β γ₂ → γ₁ = γ₂) ∧
    (∀ α β γ, K2App α β γ → ∀ n, ∃ k,
      ∀ β' γ', (∀ j, j < k → β' j = β j) → K2App α β' γ' → γ' n = γ n) ∧
    -- (2) Classical equivalence and constructive soundness
    (∀ O φ ρ, (∃ α, Realizes O α ρ φ) ↔ Holds O ρ φ) ∧
    (∀ O φ ρ, ConstructivelyTrue O ρ φ → Holds O ρ φ) ∧
    -- (3) Separation via SelfHalts, refutation of LEM(0') -> bot, and oracle-implication = K2TuringRed
    ((∃ α, Realizes (fun _ e => SelfHalts e) α (fun _ => 0) (lemFormula 0)) ∧
     ¬ ConstructivelyTrue (fun _ e => SelfHalts e) (fun _ => 0) (lemFormula 0)) ∧
    (¬ ∃ α, Realizes (fun _ e => SelfHalts e) α (fun _ => 0)
      (ArithFormula.imp (lemFormula 0) ArithFormula.bot)) ∧
    (∀ P Q : Nat → Prop,
      ConstructivelyTrue (fun i n => if i = 0 then P n else Q n) (fun _ => 0)
        (ArithFormula.imp (lemFormula 0) (lemFormula 1)) ↔ K2TuringRed Q P) ∧
    -- (4) Exact syntactic many-one reduction CT <=_m Th(N_2)
    (∀ φ, PureArith φ →
      (ConstructivelyTrue (fun _ _ => False) (fun _ => 0) φ ↔
       SOHolds (fun _ _ => 0) (fun _ => 0) (ctToSO φ))) := by
  sorry

end OMA.S_mo_435746
