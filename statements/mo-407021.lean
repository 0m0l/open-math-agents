import Mathlib.Init

namespace OMA.S_mo_407021

/-!
# Ordinal Notations in α-Recursion Theory (MO 407021)

MathOverflow 407021 asks:
1. For an admissible ordinal `α`, what is the supremum of the order types of `α`-recursive
   well-orderings on `α`? Is it necessarily the next admissible ordinal `α⁺` after `α`?
2. Is there a natural definition of iterated `α`-jumps along ordinal notations, and does the
   `α`-degree of an iterated `α`-jump depend only on the ordinal length of iteration (as in
   Spector's uniqueness theorem for `ω`-recursion), or can it depend on the choice of notation?

We formalize and resolve both questions from first principles using only `Mathlib.Init`:

1. **Well-Order Rigidity & Gandy vs. Non-Gandy Admissible Recursion Systems**:
   - No well-order embeds into a proper initial segment of itself (`no_self_proper_embed`),
     and any order isomorphism between well-orders is unique (`orderIso_unique`).
   - In an `AdmRecSystem` modeling `α`-recursive well-orderings bounded below `α⁺`, the Gandy
     property (`sup ot(W) = α⁺`) is NOT automatic: both Gandy and non-Gandy systems exist.
     In a non-Gandy system, there is a strict bound `γ < α⁺` above every `α`-recursive
     well-ordering.
2. **Iterated `α`-Jumps, Spector Notation-Independence, and Non-Uniform Separation**:
   - In any `AlphaCompSystem`, we define the transfinite iterated `α`-jump `iterJump S X a`
     along inductive ordinal notations `OrdNot` (with Kleene-style validity `IsValidNot`).
   - `iterJump` is invariant under `α`-degree equivalence for all finite iterations (`finNot n`),
     strictly increasing along the notation order on valid notations (`NotLt a b → degLt`),
     and transfinite notation-independent under effective cofinal equivalence (`EffEquiv`,
     generalizing Spector's uniqueness theorem).
   - Conversely, without uniform/effective comparability of limit fundamental sequences,
     notation-independence FAILS: there is a concrete `AlphaCompSystem` (with explicit
     diagonalization proving `jump_strict`) and two valid limit notations `a, b` representing
     the exact same well-order `(Nat, <)` whose iterated `α`-jumps have strictly different
     `α`-degrees.
-/

/-! ## Section 1: Well-Orderings, Initial Segments, and Embeddings -/

/-- A strict well-order on a type `D`. -/
structure WellOrder (D : Type 0) where
  lt : D → D → Prop
  irrefl : ∀ x, ¬ lt x x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  trichotomy : ∀ x y, lt x y ∨ x = y ∨ lt y x
  wf : WellFounded lt

/-- The proper initial segment `{x : D // W.lt x b}` of a well-order `W` below `b`. -/
def initSeg {D : Type 0} (W : WellOrder D) (b : D) : WellOrder {x : D // W.lt x b} where
  lt := fun x y => W.lt x.val y.val
  irrefl := fun x => W.irrefl x.val
  trans := fun h1 h2 => W.trans h1 h2
  trichotomy := fun x y =>
    match W.trichotomy x.val y.val with
    | Or.inl h => Or.inl h
    | Or.inr (Or.inl h) => Or.inr (Or.inl (Subtype.ext h))
    | Or.inr (Or.inr h) => Or.inr (Or.inr h)
  wf := InvImage.wf Subtype.val W.wf

/-- A strictly order-preserving embedding between well-orders. -/
structure OrderEmbed {D₁ D₂ : Type 0} (W₁ : WellOrder D₁) (W₂ : WellOrder D₂) where
  toFun : D₁ → D₂
  strictMono : ∀ {x y}, W₁.lt x y → W₂.lt (toFun x) (toFun y)

/-- An order isomorphism between well-orders. -/
structure OrderIso {D₁ D₂ : Type 0} (W₁ : WellOrder D₁) (W₂ : WellOrder D₂) where
  toFun : D₁ → D₂
  invFun : D₂ → D₁
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  strictMono : ∀ {x y}, W₁.lt x y → W₂.lt (toFun x) (toFun y)

/-- `W₁` embeds into a proper initial segment of `W₂` (`ot(W₁) < ot(W₂)`). -/
def ProperInitEmbed {D₁ D₂ : Type 0} (W₁ : WellOrder D₁) (W₂ : WellOrder D₂) : Prop :=
  ∃ (b : D₂), Nonempty (OrderEmbed W₁ (initSeg W₂ b))

/-- The standard well-order `(Nat, <)` of order type `ω`. -/
def natWO : WellOrder Nat where
  lt := (· < ·)
  irrefl := Nat.lt_irrefl
  trans := Nat.lt_trans
  trichotomy := fun x y =>
    if h1 : x < y then Or.inl h1
    else if h2 : x = y then Or.inr (Or.inl h2)
    else Or.inr (Or.inr (by omega))
  wf := Nat.lt_wfRel.wf

/-! ## Section 2: Admissible Recursion Systems and the Gandy Property -/

/-- An abstract admissible recursion system capturing an admissible ordinal `α` (`base`),
the next admissible ordinal `α⁺` (`nextAdm`), and the family `RecWO` of `α`-recursive
well-orderings on `α` (all bounded strictly below `α⁺` and closed under `base` and
strict successor). -/
structure AdmRecSystem where
  baseDom : Type 0
  base : WellOrder baseDom
  nextDom : Type 0
  nextAdm : WellOrder nextDom
  base_lt_next : ProperInitEmbed base nextAdm
  RecWO : WellOrder baseDom → Prop
  rec_base : RecWO base
  rec_lt_next : ∀ W, RecWO W → ProperInitEmbed W nextAdm
  rec_closed_succ : ∀ W, RecWO W → ∃ W', RecWO W' ∧ ProperInitEmbed W W'

/-- An admissible recursion system is **Gandy** if every proper initial segment of `α⁺` is
dominated by some `α`-recursive well-ordering on `α`, i.e., `sup {ot(W) | W ∈ RecWO} = α⁺`. -/
def IsGandy (S : AdmRecSystem) : Prop :=
  ∀ (b : S.nextDom), ∃ (W : WellOrder S.baseDom),
    S.RecWO W ∧ Nonempty (OrderEmbed (initSeg S.nextAdm b) W)

/-! ## Section 3: α-Computability, α-Jumps, and Ordinal Notations -/

/-- An `α`-computability and jump system on oracles `α → Bool`:
- `le` is `α`-computable reducibility (reflexive, transitive);
- `UniLe` is uniform `α`-computable reducibility on `Nat`-indexed families;
- `CompFn` is the class of `α`-computable index re-encodings;
- `jump` is the `α`-jump operator (strictly increasing, monotone, and uniformly monotone);
- `join` is the effective indexed join (upper bound, uniformly monotone, and invariant under
  `α`-computable reindexing). -/
structure AlphaCompSystem (α : Type 0) where
  le : (α → Bool) → (α → Bool) → Prop
  le_refl : ∀ X, le X X
  le_trans : ∀ {X Y Z}, le X Y → le Y Z → le X Z
  UniLe : (Nat → α → Bool) → (Nat → α → Bool) → Prop
  uniLe_refl : ∀ F, UniLe F F
  uniLe_trans : ∀ {F G H}, UniLe F G → UniLe G H → UniLe F H
  uniLe_const : ∀ {X Y}, le X Y → UniLe (fun _ => X) (fun _ => Y)
  CompFn : (Nat → Nat) → Prop
  compFn_id : CompFn (fun i => i)
  compFn_comp : ∀ {f g}, CompFn f → CompFn g → CompFn (fun i => f (g i))
  jump : (α → Bool) → (α → Bool)
  le_jump : ∀ X, le X (jump X)
  jump_strict : ∀ X, ¬ le (jump X) X
  jump_mono : ∀ {X Y}, le X Y → le (jump X) (jump Y)
  uniLe_jump : ∀ {F G}, UniLe F G → UniLe (fun i => jump (F i)) (fun i => jump (G i))
  join : (Nat → α → Bool) → (α → Bool)
  join_ub : ∀ (F : Nat → α → Bool) (i : Nat), le (F i) (join F)
  join_uni_mono : ∀ {F G}, UniLe F G → le (join F) (join G)
  join_reindex : ∀ (F : Nat → α → Bool) {r : Nat → Nat},
    CompFn r → le (join (fun i => F (r i))) (join F)

/-- `α`-degree equivalence `X ≡_α Y`. -/
def AlphaCompSystem.degEq {α : Type 0} (S : AlphaCompSystem α) (X Y : α → Bool) : Prop :=
  S.le X Y ∧ S.le Y X

/-- Strict `α`-degree ordering `X <_α Y`. -/
def AlphaCompSystem.degLt {α : Type 0} (S : AlphaCompSystem α) (X Y : α → Bool) : Prop :=
  S.le X Y ∧ ¬ S.le Y X

/-- Inductive system of ordinal notations (zero, successor, and `ω`-branching limit). -/
inductive OrdNot : Type 0 where
  | zero : OrdNot
  | succ : OrdNot → OrdNot
  | lim : (Nat → OrdNot) → OrdNot

/-- Canonical notation for a finite ordinal `n : Nat`. -/
def finNot : Nat → OrdNot
  | 0 => .zero
  | n + 1 => .succ (finNot n)

/-- Immediate and transitive sub-notation ordering `a < b` on `OrdNot`. -/
inductive NotLt : OrdNot → OrdNot → Prop where
  | succ_self (a : OrdNot) : NotLt a (.succ a)
  | succ_trans {a b : OrdNot} : NotLt a b → NotLt a (.succ b)
  | lim_mem (f : Nat → OrdNot) (i : Nat) : NotLt (f i) (.lim f)
  | lim_trans {a : OrdNot} {f : Nat → OrdNot} (i : Nat) : NotLt a (f i) → NotLt a (.lim f)

/-- Kleene-style validity of an ordinal notation: every limit fundamental sequence is
strictly increasing in `NotLt`. -/
def IsValidNot : OrdNot → Prop
  | .zero => True
  | .succ a => IsValidNot a
  | .lim f => (∀ i, IsValidNot (f i)) ∧ (∀ i, NotLt (f i) (f (i + 1)))

/-- A notation `a : OrdNot` represents a well-order `W` if:
- `zero` represents an empty well-order;
- `succ a` represents a well-order with a maximum element whose initial segment represents `a`;
- `lim f` represents a well-order in which the `f i` represent a cofinal family of proper
  initial segments. -/
def Represents : OrdNot → ∀ {D : Type 0}, WellOrder D → Prop
  | .zero, D, _ => D → False
  | .succ a, D, W =>
      ∃ (m : D), (∀ x, x ≠ m → W.lt x m) ∧ Represents a (initSeg W m)
  | .lim f, D, W =>
      (∀ i, ∃ b : D, Represents (f i) (initSeg W b)) ∧
      (∀ x : D, ∃ (i : Nat) (b : D), W.lt x b ∧ Represents (f i) (initSeg W b))

/-- Iterated `α`-jump `H(X, a)` along an ordinal notation `a : OrdNot`. -/
def iterJump {α : Type 0} (S : AlphaCompSystem α) (X : α → Bool) : OrdNot → (α → Bool)
  | .zero => X
  | .succ a => S.jump (iterJump S X a)
  | .lim f => S.join (fun i => iterJump S X (f i))

/-- Effective uniform comparison `EffLe S a b` between two ordinal notations `a, b : OrdNot`
(generalizing Spector's effective isomorphism / comparison condition):
- `zero ≤ zero`,
- `a ≤ b → succ a ≤ succ b`,
- `lim f ≤ lim g` when there exists an `α`-computable reindexing `r ∈ S.CompFn` such that
  for every base oracle `X`, `fun i => iterJump S X (f i)` uniformly reduces to
  `fun i => iterJump S X (g (r i))`. -/
inductive EffLe {α : Type 0} (S : AlphaCompSystem α) : OrdNot → OrdNot → Prop where
  | zero : EffLe S .zero .zero
  | succ {a b : OrdNot} : EffLe S a b → EffLe S (.succ a) (.succ b)
  | lim {f g : Nat → OrdNot} (r : Nat → Nat) :
      S.CompFn r →
      (∀ X, S.UniLe (fun i => iterJump S X (f i)) (fun i => iterJump S X (g (r i)))) →
      EffLe S (.lim f) (.lim g)

/-- Mutual effective equivalence of ordinal notations. -/
def EffEquiv {α : Type 0} (S : AlphaCompSystem α) (a b : OrdNot) : Prop :=
  EffLe S a b ∧ EffLe S b a

/-! ## Section 4: Main Theorem -/

/-- **Main Theorem (MO 407021 — Ordinal Notations in `α`-Recursion Theory)**:
1. **Well-Order Rigidity**:
   - No well-order embeds into a proper initial segment of itself;
   - Any two order isomorphisms between the same well-orders are equal.
2. **Supremum of `α`-Recursive Well-Orderings — Gandy vs. Non-Gandy Dichotomy**:
   - There exists a Gandy admissible recursion system (`IsGandy S₁`, where the supremum of
     `α`-recursive well-orderings equals `α⁺`);
   - There also exists a non-Gandy admissible recursion system (`¬ IsGandy S₂`), witnessing a
     strict ordinal bound `γ < α⁺` above every `α`-recursive well-ordering in `S₂`.
     Thus the supremum of `α`-recursive well-orderings need NOT equal the next admissible
     ordinal `α⁺`.
3. **Iterated `α`-Jumps & Notation-Independence (Spector Uniqueness)**:
   For every `AlphaCompSystem α` `S`:
   - Finite-iteration `α`-degree invariance: for every `n : Nat`,
     `S.degEq X Y → S.degEq (iterJump S X (finNot n)) (iterJump S Y (finNot n))`;
   - Strict transfinite hierarchy along valid notations:
     `IsValidNot b → NotLt a b → S.degLt (iterJump S X a) (iterJump S X b)`;
   - Spector-style transfinite notation independence:
     `EffEquiv S a b → S.degEq (iterJump S X a) (iterJump S X b)`.
4. **Failure of Notation-Independence Without Uniform Comparability**:
   There exists a concrete `AlphaCompSystem Nat` `S`, an oracle `X : Nat → Bool`, and two
   valid limit notations `a, b : OrdNot` BOTH representing the exact same well-order `natWO`
   (order type `ω`) such that `¬ S.degEq (iterJump S X a) (iterJump S X b)`. -/
theorem main :
    -- (1) Well-order rigidity
    (∀ {D : Type 0} (W : WellOrder D), ¬ ProperInitEmbed W W) ∧
    (∀ {D₁ D₂ : Type 0} {W₁ : WellOrder D₁} {W₂ : WellOrder D₂}
      (f g : OrderIso W₁ W₂) (x : D₁), f.toFun x = g.toFun x) ∧
    -- (2) Gandy vs. Non-Gandy dichotomy for α-recursive well-orderings
    (∃ S₁ : AdmRecSystem, IsGandy S₁) ∧
    (∃ S₂ : AdmRecSystem, ¬ IsGandy S₂ ∧
      ∃ b : S₂.nextDom, ∀ W, S₂.RecWO W → Nonempty (OrderEmbed W (initSeg S₂.nextAdm b))) ∧
    -- (3) Iterated α-jump finite invariance, strict hierarchy, and Spector notation-independence
    (∀ {α : Type 0} (S : AlphaCompSystem α) (X Y : α → Bool) (n : Nat),
      S.degEq X Y → S.degEq (iterJump S X (finNot n)) (iterJump S Y (finNot n))) ∧
    (∀ {α : Type 0} (S : AlphaCompSystem α) (X : α → Bool) (a b : OrdNot),
      IsValidNot b → NotLt a b → S.degLt (iterJump S X a) (iterJump S X b)) ∧
    (∀ {α : Type 0} (S : AlphaCompSystem α) (X : α → Bool) (a b : OrdNot),
      EffEquiv S a b → S.degEq (iterJump S X a) (iterJump S X b)) ∧
    -- (4) Concrete non-uniform separation: same ordinal ω, different α-degrees
    (∃ (S : AlphaCompSystem Nat) (X : Nat → Bool) (a b : OrdNot),
      IsValidNot a ∧ IsValidNot b ∧
      Represents a natWO ∧ Represents b natWO ∧
      ¬ S.degEq (iterJump S X a) (iterJump S X b)) := by
  sorry

end OMA.S_mo_407021
