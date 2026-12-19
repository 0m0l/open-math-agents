import Mathlib.Init

/-!
# Formalization of `mo-394205` (Weak Trace Interpretability, Trace Definability, and Superstability)

MathOverflow 394205 asks:
- Question 1: If `T` is a superstable theory that weakly trace interprets `S`,
  does it follow that `S` is superstable?
- Question 2: Can superstability be characterized by not weakly trace interpreting
  a single structure?

We formalize relational first-order logic, weak trace interpretability (both
parameter-free and with parameters), trace definability, stability (absence of the
order property), and strong minimality from first principles, and state:
1. Structural properties: `TraceDefines` implies `WeaklyTraceInterpretsParam`,
   reflexivity, transitivity of `TraceDefines`, and isomorphism invariance.
2. Stability transfer under `TraceDefines` and the exact characterization
   `HasOrderProperty M ↔ WeaklyTraceInterpretsParam M NatOrderStruct`.
3. Full quantifier elimination, strong minimality, and stability of the pure
   infinite set `PureInfSet = (ℕ, ∅)`.
4. Negative resolution of Question 1 and failure of transitivity for weak trace
   interpretability: `PureInfSet` is strongly minimal and stable, yet weakly trace
   interprets the unstable relational structure `PairOrderGraph = ({(i,j) | i < j}, E)`
   (where `E((a,b),(c,d)) ↔ b = c`), which in turn weakly trace interprets `(ℕ, <)`,
   while `PureInfSet` neither trace defines `PairOrderGraph` nor weakly trace
   interprets `(ℕ, <)`.
-/

namespace OMA.S_mo_394205

/-- A relational signature consists of a type of relation symbols with finite arities. -/
structure RelSig where
  Sym : Type
  arity : Sym → Nat

/-- A structure in a relational signature `Sg`. -/
structure RelStruct (Sg : RelSig) where
  Carrier : Type
  interp : ∀ (r : Sg.Sym), (Fin (Sg.arity r) → Carrier) → Prop

/-- An isomorphism between two relational structures in the same signature. -/
structure StructIso {Sg : RelSig} (M N : RelStruct Sg) where
  toFun : M.Carrier → N.Carrier
  invFun : N.Carrier → M.Carrier
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_rel : ∀ (r : Sg.Sym) (v : Fin (Sg.arity r) → M.Carrier),
    M.interp r v ↔ N.interp r (fun k => toFun (v k))

/-- First-order formulas in a relational signature `Sg` with `n` free variables. -/
inductive Form (Sg : RelSig) : Nat → Type where
  | eq {n : Nat} : Fin n → Fin n → Form Sg n
  | rel {n : Nat} (r : Sg.Sym) : (Fin (Sg.arity r) → Fin n) → Form Sg n
  | bot {n : Nat} : Form Sg n
  | imp {n : Nat} : Form Sg n → Form Sg n → Form Sg n
  | ex {n : Nat} : Form Sg (n + 1) → Form Sg n

/-- Appending a single element at the end of a `Fin n`-indexed tuple. -/
def snocVal {α : Type} {n : Nat} (v : Fin n → α) (a : α) : Fin (n + 1) → α :=
  fun i => if h : i.val < n then v ⟨i.val, h⟩ else a

/-- Concatenating a `Fin n`-tuple and a `Fin p`-tuple into a `Fin (n + p)`-tuple. -/
def appendVal {α : Type} {n p : Nat} (v : Fin n → α) (c : Fin p → α) : Fin (n + p) → α :=
  fun i =>
    if h : i.val < n then v ⟨i.val, h⟩
    else c ⟨i.val - n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) i.isLt⟩

/-- Flattening a `k`-tuple of `n`-tuples into a `(k * n)`-tuple (for `0 < n`). -/
def flattenTuple {α : Type} {k n : Nat} (hn : 0 < n) (t : Fin k → Fin n → α) :
    Fin (k * n) → α :=
  fun i =>
    have hdiv : i.val / n < k := by
      rw [Nat.div_lt_iff_lt_mul hn]
      exact i.isLt
    t ⟨i.val / n, hdiv⟩ ⟨i.val % n, Nat.mod_lt i.val hn⟩

/-- Standard Tarski satisfaction for first-order formulas. -/
def evalForm {Sg : RelSig} (M : RelStruct Sg) :
    {n : Nat} → Form Sg n → (Fin n → M.Carrier) → Prop
  | _, Form.eq i j, v => v i = v j
  | _, Form.rel r args, v => M.interp r (fun k => v (args k))
  | _, Form.bot, _ => False
  | _, Form.imp φ ψ, v => evalForm M φ v → evalForm M ψ v
  | _, Form.ex φ, v => ∃ a : M.Carrier, evalForm M φ (snocVal v a)

/-- Quantifier-free predicate on first-order formulas. -/
def IsQF {Sg : RelSig} : {n : Nat} → Form Sg n → Prop
  | _, Form.eq _ _ => True
  | _, Form.rel _ _ => True
  | _, Form.bot => True
  | _, Form.imp φ ψ => IsQF φ ∧ IsQF ψ
  | _, Form.ex _ => False

/-- Parameter-free weak trace interpretability: `M` weakly trace interprets `N`
    via an injection `f : N → M^n` and parameter-free formulas representing each
    primitive relation of `N`. -/
def WeaklyTraceInterprets {SgM SgN : RelSig} (M : RelStruct SgM) (N : RelStruct SgN) : Prop :=
  ∃ (n : Nat) (hn : 0 < n) (f : N.Carrier → Fin n → M.Carrier),
    (∀ a b, f a = f b → a = b) ∧
    ∀ r : SgN.Sym, ∃ φ : Form SgM (SgN.arity r * n),
      ∀ t : Fin (SgN.arity r) → N.Carrier,
        N.interp r t ↔ evalForm M φ (flattenTuple hn (fun i => f (t i)))

/-- Weak trace interpretability allowing finitely many parameters in `M`. -/
def WeaklyTraceInterpretsParam {SgM SgN : RelSig} (M : RelStruct SgM) (N : RelStruct SgN) : Prop :=
  ∃ (n : Nat) (hn : 0 < n) (f : N.Carrier → Fin n → M.Carrier),
    (∀ a b, f a = f b → a = b) ∧
    ∀ r : SgN.Sym, ∃ (p : Nat) (c : Fin p → M.Carrier) (φ : Form SgM (SgN.arity r * n + p)),
      ∀ t : Fin (SgN.arity r) → N.Carrier,
        N.interp r t ↔ evalForm M φ (appendVal (flattenTuple hn (fun i => f (t i))) c)

/-- Trace definability (Walsberg / Guingona): `M` trace defines `N` via an injection
    `f : N → M^n` such that every definable relation of `N` (with parameters in `N`)
    is represented by a definable relation of `M` (with parameters in `M`). -/
def TraceDefines {SgM SgN : RelSig} (M : RelStruct SgM) (N : RelStruct SgN) : Prop :=
  ∃ (n : Nat) (hn : 0 < n) (f : N.Carrier → Fin n → M.Carrier),
    (∀ a b, f a = f b → a = b) ∧
    ∀ (k pN : Nat) (cN : Fin pN → N.Carrier) (ψ : Form SgN (k + pN)),
      ∃ (pM : Nat) (cM : Fin pM → M.Carrier) (φ : Form SgM (k * n + pM)),
        ∀ t : Fin k → N.Carrier,
          evalForm N ψ (appendVal t cN) ↔
            evalForm M φ (appendVal (flattenTuple hn (fun i => f (t i))) cM)

/-- A structure `M` has the order property if some formula `φ(x̄, ȳ; c̄)` linearly
    orders an infinite sequence of `n`-tuples in `M^n`. -/
def HasOrderProperty {Sg : RelSig} (M : RelStruct Sg) : Prop :=
  ∃ (n : Nat) (hn : 0 < n) (p : Nat) (c : Fin p → M.Carrier)
    (φ : Form Sg (2 * n + p)) (a : Nat → Fin n → M.Carrier),
    ∀ i j : Nat,
      i < j ↔
        evalForm M φ
          (appendVal (flattenTuple hn (fun k : Fin 2 => if k.val = 0 then a i else a j)) c)

/-- Stability of a structure: absence of the order property. -/
def IsStable {Sg : RelSig} (M : RelStruct Sg) : Prop :=
  ¬ HasOrderProperty M

/-- Strong minimality of an infinite structure: every definable subset of `M`
    (with finitely many parameters) is finite or cofinite. -/
def IsStronglyMinimal {Sg : RelSig} (M : RelStruct Sg) : Prop :=
  Nonempty M.Carrier ∧
  (∀ L : List M.Carrier, ∃ x : M.Carrier, x ∉ L) ∧
  ∀ (p : Nat) (c : Fin p → M.Carrier) (φ : Form Sg (1 + p)),
    ∃ L : List M.Carrier,
      (∀ x : M.Carrier, evalForm M φ (appendVal (fun _ => x) c) → x ∈ L) ∨
      (∀ x : M.Carrier, x ∉ L → evalForm M φ (appendVal (fun _ => x) c))

/-- The empty relational signature (pure equality). -/
def EmptySig : RelSig where
  Sym := Empty
  arity := fun e => Empty.elim e

/-- The pure infinite set `(ℕ, ∅)` in the empty relational signature. -/
def PureInfSet : RelStruct EmptySig where
  Carrier := Nat
  interp := fun e => Empty.elim e

/-- The signature of a single binary relation. -/
def BinRelSig : RelSig where
  Sym := Unit
  arity := fun _ => 2

/-- The standard strict linear order `(ℕ, <)`. -/
def NatOrderStruct : RelStruct BinRelSig where
  Carrier := Nat
  interp := fun _ v => v ⟨0, Nat.zero_lt_succ 1⟩ < v ⟨1, Nat.lt_succ_self 1⟩

/-- The directed line-graph structure `PairOrderGraph` on `{(i, j) ∈ ℕ² | i < j}`
    with binary edge relation `E((a, b), (c, d)) ↔ b = c`. -/
def PairOrderGraph : RelStruct BinRelSig where
  Carrier := { p : Nat × Nat // p.1 < p.2 }
  interp := fun _ v => (v ⟨0, Nat.zero_lt_succ 1⟩).val.2 = (v ⟨1, Nat.lt_succ_self 1⟩).val.1

/-- Main theorem for `mo-394205`:
    1. Structural properties of `TraceDefines` and `WeaklyTraceInterprets`
       (implication, reflexivity, transitivity of `TraceDefines`, isomorphism invariance).
    2. Stability transfer under `TraceDefines` and equivalence between
       `HasOrderProperty M` and `WeaklyTraceInterpretsParam M NatOrderStruct`.
    3. Quantifier elimination, strong minimality, and stability of `PureInfSet`.
    4. Negative resolution of Question 1 and failure of transitivity for weak trace
       interpretability via `PureInfSet`, `PairOrderGraph`, and `NatOrderStruct`. -/
theorem main :
    -- Part 1: Structural properties
    ((∀ {SgM SgN : RelSig} (M : RelStruct SgM) (N : RelStruct SgN),
        TraceDefines M N → WeaklyTraceInterpretsParam M N) ∧
     (∀ {SgM SgN : RelSig} (M : RelStruct SgM) (N : RelStruct SgN),
        WeaklyTraceInterprets M N → WeaklyTraceInterpretsParam M N) ∧
     (∀ {Sg : RelSig} (M : RelStruct Sg),
        TraceDefines M M ∧ WeaklyTraceInterprets M M) ∧
     (∀ {Sg1 Sg2 Sg3 : RelSig}
        (M1 : RelStruct Sg1) (M2 : RelStruct Sg2) (M3 : RelStruct Sg3),
        TraceDefines M1 M2 → TraceDefines M2 M3 → TraceDefines M1 M3) ∧
     (∀ {Sg : RelSig} {M N : RelStruct Sg},
        Nonempty (StructIso M N) → TraceDefines M N ∧ WeaklyTraceInterprets M N)) ∧
    -- Part 2: Stability transfer & order-property characterization
    ((∀ {SgM SgN : RelSig} (M : RelStruct SgM) (N : RelStruct SgN),
        TraceDefines M N → IsStable M → IsStable N) ∧
     (∀ {Sg : RelSig} (M : RelStruct Sg),
        HasOrderProperty M ↔ WeaklyTraceInterpretsParam M NatOrderStruct)) ∧
    -- Part 3: Quantifier elimination, strong minimality, and stability of `PureInfSet`
    ((∀ (n : Nat) (φ : Form EmptySig n),
        ∃ ψ : Form EmptySig n, IsQF ψ ∧
          ∀ v, evalForm PureInfSet φ v ↔ evalForm PureInfSet ψ v) ∧
     IsStronglyMinimal PureInfSet ∧
     IsStable PureInfSet) ∧
    -- Part 4: Negative resolution of Question 1 & non-transitivity of weak trace interpretability
    (WeaklyTraceInterprets PureInfSet PairOrderGraph ∧
     HasOrderProperty PairOrderGraph ∧
     ¬ TraceDefines PureInfSet PairOrderGraph ∧
     WeaklyTraceInterprets PairOrderGraph NatOrderStruct ∧
     ¬ WeaklyTraceInterpretsParam PureInfSet NatOrderStruct ∧
     ∃ (SgM SgN : RelSig) (M : RelStruct SgM) (N : RelStruct SgN),
       IsStronglyMinimal M ∧ IsStable M ∧
       WeaklyTraceInterprets M N ∧ ¬ IsStable N ∧ ¬ TraceDefines M N) := by
  sorry

end OMA.S_mo_394205
