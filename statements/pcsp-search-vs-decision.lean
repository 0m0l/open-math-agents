import Mathlib

/-!
# Search vs decision for finite promise CSPs

Source: https://arxiv.org/abs/2504.04639
Credit: @nlhoahiep

Question, as the problem states it: "For every finite pair A→B, if the decision version of
PCSP(A,B) is in P, is the search version (find a homomorphism to B for inputs that map to A) also
in P?"

Conventions:
* Polynomial time is Mathlib's `Turing.TM2ComputableInPolyTime` on bit strings (`List Bool`), with
  every stack alphabet of the machine finite; `L ∈ P` means some such function outputs `[true]`
  exactly on the words of `L`, and `L ∈ NP` means a polynomial-time verifier accepts
  `⟨x, w⟩` for some witness `w` of polynomially bounded length (`pair` is self-delimiting).
* A signature `σ : List ℕ` lists the arities; a structure over `U` is
  `(i : Fin σ.length) → (Fin (σ.get i) → U) → Prop`, and `h` is a homomorphism when it preserves
  every relation. An instance has universe `Fin n` and a list of tuples per relation, encoded in
  bits by `Instance.encode` (`n` in unary, then each relation's tuples, every entry in `n` bits).
* `PCSP(A, B)` is the promise problem whose "yes" instances are those with a homomorphism into `A`
  (the language `csp A`) and whose "no" instances are those with none into `B` (`cspNo B`). It is
  polynomial-time solvable (`PromiseInP`) when some language of `P` separates the two sides, and
  NP-hard (`PromiseNPHard`) when every NP language reduces to it by a polynomial-time many-one
  reduction mapping `L` into the yes-side and its complement into the no-side.
* `A → B` is the assumption that a homomorphism `A → B` exists. Relations are over finite universes
  `Fin a`, `Fin b` with `a, b ≥ 1`, and all arities are positive.
* The search version is solved in polynomial time by a function `g` that, on the encoding of an
  instance `X` that maps homomorphically into `A`, outputs the encoding (each value in `X.n` bits)
  of a homomorphism `X → B`.

`main` states the positive answer. Its negation is the negative answer.
-/

namespace OMA.S_pcsp_search_vs_decision

open Turing

/-- `f` is computed by a Turing machine in polynomial time (Mathlib's `FinTM2`, with every stack
alphabet finite); inputs and outputs are bit strings. -/
def PolyTime (f : List Bool → List Bool) : Prop :=
  ∃ c : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f,
    ∀ k, Finite (c.tm.Γ k)

/-- Languages are sets of bit strings. -/
abbrev Lang := List Bool → Prop

/-- `L ∈ P`. -/
def InP (L : Lang) : Prop :=
  ∃ f, PolyTime f ∧ ∀ x, L x ↔ f x = [true]

/-- The self-delimiting pairing `⟨x, w⟩`: `x` doubled, then `01`, then `w`. -/
def pair (x w : List Bool) : List Bool :=
  (x.flatMap fun b => [b, b]) ++ [false, true] ++ w

/-- `L ∈ NP`: a polynomial-time verifier with polynomially long witnesses. -/
def InNP (L : Lang) : Prop :=
  ∃ (f : List Bool → List Bool) (p : Polynomial ℕ), PolyTime f ∧
    ∀ x, L x ↔ ∃ w, w.length ≤ p.eval x.length ∧ f (pair x w) = [true]

/-- The promise problem `(yes, no)` is solvable in polynomial time: some language of `P` contains
`yes` and avoids `no`. -/
def PromiseInP (yes no : Lang) : Prop :=
  ∃ L, InP L ∧ (∀ x, yes x → L x) ∧ ∀ x, no x → ¬ L x

/-- The promise problem `(yes, no)` is NP-hard: every NP language reduces to it by a
polynomial-time many-one reduction. -/
def PromiseNPHard (yes no : Lang) : Prop :=
  ∀ L, InNP L → ∃ g, PolyTime g ∧ ∀ x, (L x → yes (g x)) ∧ (¬ L x → no (g x))

/-- A signature: the list of arities of the relations. -/
abbrev Sig := List ℕ

/-- A tuple of the `i`-th relation over the universe `U`. -/
abbrev Tuple (σ : Sig) (i : Fin σ.length) (U : Type) := Fin (σ.get i) → U

/-- A relational structure over the universe `U`. -/
abbrev Rel (σ : Sig) (U : Type) := (i : Fin σ.length) → Tuple σ i U → Prop

/-- `h` is a homomorphism from `A` to `B`. -/
def Preserves {σ : Sig} {U V : Type} (A : Rel σ U) (B : Rel σ V) (h : U → V) : Prop :=
  ∀ i t, A i t → B i (h ∘ t)

/-- A finite instance: a universe `Fin n` and, for each relation, a list of tuples. -/
structure Instance (σ : Sig) where
  /-- the size of the universe -/
  n : ℕ
  /-- the tuples of each relation -/
  rows : (i : Fin σ.length) → List (Tuple σ i (Fin n))

/-- The relational structure of an instance. -/
def Instance.interp {σ : Sig} (X : Instance σ) : Rel σ (Fin X.n) :=
  fun i t => t ∈ X.rows i

/-- `n` in `w` bits, least significant first. -/
def bitsOfNat (w n : ℕ) : List Bool := (List.range w).map fun i => n.testBit i

/-- The bit encoding of an instance: `n` in unary, then, for each relation in turn, the number of
its tuples in unary and the tuples themselves, each entry in `n` bits. -/
def Instance.encode {σ : Sig} (X : Instance σ) : List Bool :=
  List.replicate X.n true ++ [false] ++
    (List.ofFn fun i : Fin σ.length =>
      List.replicate (X.rows i).length true ++ [false] ++
        ((X.rows i).map fun t => (List.ofFn fun j => bitsOfNat X.n (t j)).flatten).flatten).flatten

/-- `CSP(T)`: the encodings of instances that map homomorphically into `T`. -/
def csp {σ : Sig} {U : Type} (T : Rel σ U) : Lang :=
  fun x => ∃ X : Instance σ, X.encode = x ∧ ∃ h, Preserves X.interp T h

/-- The "no" side of `PCSP(A, B)`: encodings of instances with no homomorphism into `B`. -/
def cspNo {σ : Sig} {U : Type} (B : Rel σ U) : Lang :=
  fun x => ∃ X : Instance σ, X.encode = x ∧ ¬ ∃ h, Preserves X.interp B h

/-- The encoding of a map `h : Fin n → Fin b` on the universe of `X`: each value in `X.n` bits. -/
def encodeMap {σ : Sig} (X : Instance σ) {b : ℕ} (h : Fin X.n → Fin b) : List Bool :=
  (List.ofFn fun v : Fin X.n => bitsOfNat X.n (h v)).flatten

/-- `g` solves the search version: on every encoded instance with a homomorphism into `A` it
outputs the encoding of a homomorphism into `B`. -/
def SolvesSearch {σ : Sig} {a b : ℕ} (A : Rel σ (Fin a)) (B : Rel σ (Fin b))
    (g : List Bool → List Bool) : Prop :=
  ∀ X : Instance σ, (∃ h, Preserves X.interp A h) →
    ∃ h : Fin X.n → Fin b, Preserves X.interp B h ∧ g X.encode = encodeMap X h

/-- If the decision version of `PCSP(A, B)` is in `P`, so is the search version. -/
theorem main : ∀ (σ : Sig), (∀ r ∈ σ, 0 < r) → ∀ (a b : ℕ), 0 < a → 0 < b →
    ∀ (A : Rel σ (Fin a)) (B : Rel σ (Fin b)), (∃ h, Preserves A B h) →
      PromiseInP (csp A) (cspNo B) → ∃ g, PolyTime g ∧ SolvesSearch A B g := by
  sorry

end OMA.S_pcsp_search_vs_decision
