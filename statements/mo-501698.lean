import Mathlib.Init

/-!
# Martin's Conjecture and Arithmetically Pointed Trees (mo-501698)

We formalize the computability-theoretic and descriptive-set-theoretic framework of
MathOverflow 501698 concerning arithmetic degree invariance, arithmetically pointed
perfect trees in Cantor space $2^\omega$, and the arithmetic analog of the
constant-or-injective dichotomy from Martin's conjecture:

1. **First-Order Arithmetic Reducibility ($\le_A$) and Equivalence ($\equiv_A$)**:
   - First-order arithmetic formulas over $(\mathbb{N}, 0, S, +, \times, 2^x)$ with an
     oracle predicate $O_x(n) \iff x(n) = \mathrm{true}$ define $y \le_A x$ (`ArithLe y x`)
     and arithmetic equivalence $x \equiv_A y$ (`ArithEquiv x y`).
   - `ArithLe` is a preorder, `ArithEquiv` is an equivalence relation, `arithJoin x y`
     is the exact $\le_A$-least upper bound, and every real $c \in 2^\omega$ admits a
     strictly higher arithmetic degree $y >_A c$.
2. **Perfect Trees, Uncountability, and Arithmetically Pointed Coding Trees**:
   - A `PerfectTree` is a nonempty prefix-closed decidable binary tree in $2^{<\omega}$
     with splitting above every node; `codeTree T : Cantor` encodes `T` via the canonical
     dyadic bijection `decodeBin`.
   - Every perfect tree has uncountably many branches and escapes every arithmetic lower
     cone $\{x \mid x \le_A c\}$.
   - For every real $c \in 2^\omega$, the explicit coding tree `codingTree c` is
     arithmetically pointed (`IsArithPointed (codingTree c)`), its branches all lie in
     the upper cone $\{x \mid c \le_A x\}$, and any function that is constant or injective
     on an arithmetic upper cone satisfies `HasArithPointedDichotomy`.
3. **Obstructions and Structural Dichotomy for Arithmetically Invariant Functions**:
   - Any function satisfying $x \le_A f(x)$ for all $x$ is never constant on any perfect
     tree, so `HasArithPointedDichotomy f` forces injectivity on an arithmetically pointed
     perfect tree.
   - Any function constant on $\equiv_A$-classes that is injective on a perfect tree $T$
     forces all distinct branches of $T$ to be arithmetically inequivalent.
4. **Explicit Separating Witnesses**:
   - The 2-to-1 shift `cantorShift` is arithmetically invariant, neither constant nor
     injective on $2^\omega$, never constant on any perfect tree, yet satisfies
     `HasArithPointedDichotomy` via injectivity on an arithmetically pointed perfect tree.
   - Any indicator `f` separating arithmetic reals ($x \le_A 0^\omega \mapsto 0^\omega$)
     from non-arithmetic reals ($x \not\le_A 0^\omega \mapsto 1^\omega$) is arithmetically
     invariant, neither constant nor injective on $2^\omega$ nor on `codingTree arithZero`,
     never injective on any perfect tree, yet satisfies `HasArithPointedDichotomy` via
     constancy on `codingTree c` for any non-arithmetic real $c$.
-/

namespace OMA.S_mo_501698

/-! ### 1. Cantor Space and First-Order Arithmetic Reducibility -/

/-- An element of Cantor space $2^\omega$. -/
abbrev Cantor : Type := Nat → Bool

/-- Constant `false` sequence $0^\omega \in 2^\omega$. -/
def arithZero : Cantor := fun _ => false

/-- Constant `true` sequence $1^\omega \in 2^\omega$. -/
def arithOne : Cantor := fun _ => true

/-- Terms of first-order arithmetic with exponentiation base 2 (de Bruijn variables). -/
inductive ArithTerm : Type where
  | var : Nat → ArithTerm
  | zero : ArithTerm
  | succ : ArithTerm → ArithTerm
  | add : ArithTerm → ArithTerm → ArithTerm
  | mul : ArithTerm → ArithTerm → ArithTerm
  | pow2 : ArithTerm → ArithTerm

/-- Formulas of first-order arithmetic with an oracle predicate for a real $x \in 2^\omega$. -/
inductive ArithForm : Type where
  | eq : ArithTerm → ArithTerm → ArithForm
  | oracle : ArithTerm → ArithForm
  | neg : ArithForm → ArithForm
  | and : ArithForm → ArithForm → ArithForm
  | or : ArithForm → ArithForm → ArithForm
  | ex : ArithForm → ArithForm

/-- Extend a variable environment by binding de Bruijn index 0 to `v`. -/
def extendEnv (env : Nat → Nat) (v : Nat) : Nat → Nat
  | 0 => v
  | k + 1 => env k

/-- Standard evaluation of an `ArithTerm` in $\mathbb{N}$. -/
def evalTerm (env : Nat → Nat) : ArithTerm → Nat
  | .var k => env k
  | .zero => 0
  | .succ t => evalTerm env t + 1
  | .add t₁ t₂ => evalTerm env t₁ + evalTerm env t₂
  | .mul t₁ t₂ => evalTerm env t₁ * evalTerm env t₂
  | .pow2 t => 2 ^ (evalTerm env t)

/-- Standard satisfaction of an `ArithForm` with oracle $x \in 2^\omega$. -/
def evalForm (x : Cantor) (env : Nat → Nat) : ArithForm → Prop
  | .eq t₁ t₂ => evalTerm env t₁ = evalTerm env t₂
  | .oracle t => x (evalTerm env t) = true
  | .neg φ => ¬ evalForm x env φ
  | .and φ₁ φ₂ => evalForm x env φ₁ ∧ evalForm x env φ₂
  | .or φ₁ φ₂ => evalForm x env φ₁ ∨ evalForm x env φ₂
  | .ex φ => ∃ v : Nat, evalForm x (extendEnv env v) φ

/-- Arithmetic reducibility $y \le_A x$: `y` is definable by a unary first-order
    arithmetic formula with oracle `x`. -/
def ArithLe (y x : Cantor) : Prop :=
  ∃ φ : ArithForm, ∀ (n : Nat) (env : Nat → Nat),
    y n = true ↔ evalForm x (extendEnv env n) φ

/-- Arithmetic equivalence $x \equiv_A y$. -/
def ArithEquiv (x y : Cantor) : Prop :=
  ArithLe x y ∧ ArithLe y x

/-- Arithmetic join $x \oplus y \in 2^\omega$ interleaving even and odd coordinates. -/
def arithJoin (x y : Cantor) : Cantor :=
  fun n => if n % 2 = 0 then x (n / 2) else y (n / 2)

/-- Arithmetic degree invariance of a function $f : 2^\omega \to 2^\omega$. -/
def IsArithInvariant (f : Cantor → Cantor) : Prop :=
  ∀ x y : Cantor, ArithEquiv x y → ArithEquiv (f x) (f y)

/-! ### 2. Dyadic Coding, Perfect Trees, and Arithmetically Pointed Trees -/

/-- Auxiliary dyadic decoding of positive natural numbers into binary strings. -/
def decodeBinAux (m : Nat) : List Bool :=
  if h : m ≤ 1 then
    []
  else
    have : m / 2 < m := Nat.div_lt_self (by omega) (by decide)
    (m % 2 == 1) :: decodeBinAux (m / 2)
termination_by m

/-- Canonical dyadic bijection `Nat → List Bool`. -/
def decodeBin (n : Nat) : List Bool :=
  decodeBinAux (n + 1)

/-- Prefix of length `n` of a real $x \in 2^\omega$. -/
def prefixOf (x : Cantor) : Nat → List Bool
  | 0 => []
  | n + 1 => prefixOf x n ++ [x n]

/-- A perfect binary tree $T \subseteq 2^{<\omega}$: nonempty, prefix-closed,
    and splitting above every node. -/
structure PerfectTree where
  mem : List Bool → Bool
  nonempty : mem [] = true
  prefix_closed : ∀ s b, mem (s ++ [b]) = true → mem s = true
  perfect : ∀ s, mem s = true →
    ∃ t : List Bool, mem (s ++ t ++ [false]) = true ∧ mem (s ++ t ++ [true]) = true

/-- Membership $x \in [T]$ of an infinite branch in a perfect tree `T`. -/
def IsBranch (T : PerfectTree) (x : Cantor) : Prop :=
  ∀ n : Nat, T.mem (prefixOf x n) = true

/-- Real code of a perfect tree `T` in Cantor space via `decodeBin`. -/
def codeTree (T : PerfectTree) : Cantor :=
  fun n => T.mem (decodeBin n)

/-- Arithmetically pointed perfect tree: every branch computes `T` arithmetically
    ($x \in [T] \implies x \ge_A T$). -/
def IsArithPointed (T : PerfectTree) : Prop :=
  ∀ x : Cantor, IsBranch T x → ArithLe (codeTree T) x

/-- Explicit coding tree for a real `c : Cantor`: even positions are fixed to `c`,
    odd positions branch freely. -/
def codingTreeMem (c : Cantor) (s : List Bool) : Bool :=
  (List.finRange s.length).all (fun i =>
    if i.val % 2 = 0 then s.get i == c (i.val / 2) else true)

/-- The canonical arithmetically pointed coding tree `codingTree c : PerfectTree`. -/
def codingTree (c : Cantor) : PerfectTree where
  mem := codingTreeMem c
  nonempty := rfl
  prefix_closed s b hs := by
    unfold codingTreeMem at hs ⊢
    rw [List.all_eq_true] at hs ⊢
    intro i _
    rcases i with ⟨k, hk⟩
    have hk' : k < (s ++ [b]).length := by
      rw [List.length_append, List.length_singleton]; omega
    have hstep := hs ⟨k, hk'⟩ (List.mem_finRange ⟨k, hk'⟩)
    have hget : (s ++ [b]).get ⟨k, hk'⟩ = s.get ⟨k, hk⟩ := by
      rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_append_left hk]
    simpa only [hget] using hstep
  perfect s hs := by
    have hstep_append : ∀ (u : List Bool) (b : Bool),
        codingTreeMem c u = true →
        (u.length % 2 = 0 → b = c (u.length / 2)) →
        codingTreeMem c (u ++ [b]) = true := by
      intro u b hu hb
      unfold codingTreeMem at hu ⊢
      rw [List.all_eq_true] at hu ⊢
      intro i _
      rcases i with ⟨k, hk⟩
      have hlen : (u ++ [b]).length = u.length + 1 := by simp [List.length_append]
      by_cases hlt : k < u.length
      · have hget : (u ++ [b]).get ⟨k, hk⟩ = u.get ⟨k, hlt⟩ := by
          rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_append_left hlt]
        have h0 := hu ⟨k, hlt⟩ (List.mem_finRange ⟨k, hlt⟩)
        simpa only [hget] using h0
      · have heq : k = u.length := by omega
        by_cases hpar : k % 2 = 0
        · have hget : (u ++ [b]).get ⟨k, hk⟩ = b := by
            rw [List.get_eq_getElem, List.getElem_append_right (Nat.le_of_not_lt hlt)]
            have h0 : k - u.length = 0 := by omega
            simp [h0]
          dsimp only
          rw [if_pos hpar, hget, heq, hb (heq ▸ hpar)]
          exact beq_self_eq_true _
        · dsimp only
          rw [if_neg hpar]
    by_cases hpar : s.length % 2 = 0
    · refine ⟨[c (s.length / 2)], ?_, ?_⟩
      · have hs1 : codingTreeMem c (s ++ [c (s.length / 2)]) = true :=
          hstep_append s (c (s.length / 2)) hs (fun _ => rfl)
        exact hstep_append (s ++ [c (s.length / 2)]) false hs1 (fun h => by
          rw [List.length_append, List.length_singleton] at h; omega)
      · have hs1 : codingTreeMem c (s ++ [c (s.length / 2)]) = true :=
          hstep_append s (c (s.length / 2)) hs (fun _ => rfl)
        exact hstep_append (s ++ [c (s.length / 2)]) true hs1 (fun h => by
          rw [List.length_append, List.length_singleton] at h; omega)
    · refine ⟨[], ?_, ?_⟩
      · rw [List.append_nil]
        exact hstep_append s false hs (fun h => False.elim (hpar h))
      · rw [List.append_nil]
        exact hstep_append s true hs (fun h => False.elim (hpar h))

/-- The arithmetic Martin-conjecture dichotomy property for $f : 2^\omega \to 2^\omega$:
    there exists an arithmetically pointed perfect tree $T$ on which $f$ is either
    constant or injective. -/
def HasArithPointedDichotomy (f : Cantor → Cantor) : Prop :=
  ∃ T : PerfectTree, IsArithPointed T ∧
    ((∀ x y : Cantor, IsBranch T x → IsBranch T y → f x = f y) ∨
     (∀ x y : Cantor, IsBranch T x → IsBranch T y → f x = f y → x = y))

/-- The 2-to-1 left shift on Cantor space $2^\omega$. -/
def cantorShift (x : Cantor) : Cantor :=
  fun n => x (n + 1)

/-! ### 3. Main Theorem -/

/-- **Main Theorem (`mo-501698`)**:
    1. **Arithmetic Reducibility & Degrees**: `ArithLe` is reflexive and transitive,
       `ArithEquiv` is an equivalence relation, `arithJoin` is the exact $\le_A$-least
       upper bound, and every real admits a strictly higher arithmetic degree.
    2. **Perfect Trees & Arithmetically Pointed Coding Trees**: Every perfect tree has
       uncountably many branches and escapes every arithmetic lower cone; `codingTree c`
       is arithmetically pointed with all branches $\ge_A c$; any function constant or
       injective on an arithmetic upper cone satisfies `HasArithPointedDichotomy`.
    3. **Structural Obstructions**: Any function satisfying $\forall x, x \le_A f(x)$ is
       never constant on any perfect tree (forcing injectivity whenever
       `HasArithPointedDichotomy` holds); any $\equiv_A$-class-constant function injective
       on a perfect tree forces all distinct branches to be arithmetically inequivalent.
    4. **Explicit Separating Witnesses**: Both the 2-to-1 shift `cantorShift` and the
       arithmetic-real indicator separating $\{x \mid x \le_A 0^\omega\}$ from its
       complement are arithmetically invariant, globally neither constant nor injective,
       and satisfy `HasArithPointedDichotomy` via opposite branches of the dichotomy
       (injective on an arithmetically pointed tree for `cantorShift`, constant on
       `codingTree c` for any non-arithmetic $c$ for the indicator). -/
theorem main :
    -- Part 1: First-order arithmetic reducibility, join, and strict upper degrees
    ((∀ x : Cantor, ArithLe x x) ∧
     (∀ x y z : Cantor, ArithLe x y → ArithLe y z → ArithLe x z) ∧
     (∀ x y : Cantor, ArithEquiv x y → ArithEquiv y x) ∧
     (∀ x y : Cantor, ArithLe x (arithJoin x y) ∧ ArithLe y (arithJoin x y) ∧
       ∀ z : Cantor, ArithLe x z → ArithLe y z → ArithLe (arithJoin x y) z) ∧
     (∀ c : Cantor, ∃ y : Cantor, ArithLe c y ∧ ¬ ArithLe y c)) ∧
    -- Part 2: Perfect tree uncountability, lower-cone escape, codingTree pointedness, upper-cone dichotomy
    ((∀ (T : PerfectTree) (g : Nat → Cantor), ∃ x : Cantor, IsBranch T x ∧ ∀ n : Nat, x ≠ g n) ∧
     (∀ (T : PerfectTree) (c : Cantor), ∃ x : Cantor, IsBranch T x ∧ ¬ ArithLe x c) ∧
     (∀ c : Cantor, IsArithPointed (codingTree c) ∧ ∀ x : Cantor, IsBranch (codingTree c) x → ArithLe c x) ∧
     (∀ (f : Cantor → Cantor) (c : Cantor),
       ((∀ x y : Cantor, ArithLe c x → ArithLe c y → f x = f y) ∨
        (∀ x y : Cantor, ArithLe c x → ArithLe c y → f x = f y → x = y)) →
       HasArithPointedDichotomy f)) ∧
    -- Part 3: Structural obstructions on perfect trees
    ((∀ f : Cantor → Cantor, (∀ x : Cantor, ArithLe x (f x)) →
       (∀ T : PerfectTree, ¬ ∀ x y : Cantor, IsBranch T x → IsBranch T y → f x = f y) ∧
       (HasArithPointedDichotomy f →
         ∃ T : PerfectTree, IsArithPointed T ∧
           ∀ x y : Cantor, IsBranch T x → IsBranch T y → f x = f y → x = y)) ∧
     (∀ (f : Cantor → Cantor) (T : PerfectTree),
       (∀ x y : Cantor, ArithEquiv x y → f x = f y) →
       (∀ x y : Cantor, IsBranch T x → IsBranch T y → f x = f y → x = y) →
       ∀ x y : Cantor, IsBranch T x → IsBranch T y → x ≠ y → ¬ ArithEquiv x y)) ∧
    -- Part 4: Explicit separating witnesses (2-to-1 shift & arithmetic-real indicator)
    ((IsArithInvariant cantorShift ∧
      (∀ x : Cantor, ArithEquiv (cantorShift x) x) ∧
      (¬ ∀ x y : Cantor, cantorShift x = cantorShift y) ∧
      (¬ ∀ x y : Cantor, cantorShift x = cantorShift y → x = y) ∧
      HasArithPointedDichotomy cantorShift) ∧
     (∃ f : Cantor → Cantor,
       (∀ x : Cantor, (ArithLe x arithZero → f x = arithZero) ∧
                      (¬ ArithLe x arithZero → f x = arithOne)) ∧
       IsArithInvariant f ∧
       (¬ ∀ x y : Cantor, IsBranch (codingTree arithZero) x → IsBranch (codingTree arithZero) y → f x = f y) ∧
       (∀ T : PerfectTree, ¬ ∀ x y : Cantor, IsBranch T x → IsBranch T y → f x = f y → x = y) ∧
       HasArithPointedDichotomy f)) := by
  sorry

end OMA.S_mo_501698
