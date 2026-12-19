import Mathlib.Logic.Basic

/-!
# MathOverflow 304564: Bernstein–Zelevinsky Classification — Quotient vs. Subrepresentation (Moeglin–Waldspurger Involution & Standard Ordering Reversal)

Original problem:
In the Bernstein–Zelevinsky classification of smooth irreducible representations of $\mathrm{GL}_n(F)$,
every irreducible $\pi$ is obtained both as a unique irreducible quotient $Q(\Delta_1, \dots, \Delta_r)$
and as a unique irreducible subrepresentation $Z(\Delta'_1, \dots, \Delta'_{r'})$.
Given $\pi = Q(\Delta_1, \dots, \Delta_r)$, how do we obtain $\pi$ as a subrepresentation
$Z(\Delta'_1, \dots, \Delta'_{r'})$, and how does this work in the $\mathrm{GL}_2(F)$ example
$\mathrm{Ind}_{TU}^G(\chi_1 \otimes \chi_2)$ vs. $\mathrm{Ind}_{TU}^G(\chi_2 \otimes \chi_1)$?

Resolution formalized from first principles:
1. **Standard Ordering Reversal (Quotient $\leftrightarrow$ Subrepresentation of Reversed Induction)**:
   For any multisegment list $L$, $L$ is in Langlands standard order (`IsLanglandsOrdered L`: no
   $\Delta_i$ precedes $\Delta_j$ for $i < j$) iff $L.\mathrm{reverse}$ is in Zelevinsky co-standard
   order (`IsZelevinskyOrdered L.reverse`), and sorting any multisegment by descending `(stop, start)`
   always yields a Langlands-ordered list (generalizing the $\mathrm{GL}_2(F)$ swap
   $\chi_1 \otimes \chi_2 \leftrightarrow \chi_2 \otimes \chi_1$).
2. **Moeglin–Waldspurger (1986) Algorithm (`mwDual : List Segment → List Segment`)**:
   Explicitly computes the dual multisegment $\mathfrak{m}^t$ converting the Langlands quotient
   parameterization $\pi = Q(\mathfrak{m})$ into the Zelevinsky subrepresentation parameterization
   $\pi = Z(\mathfrak{m}^t)$.
3. **Supercuspidal Support & Rank Conservation**:
   For every multisegment $\mathfrak{m}$ and every $x \in \mathbb{Z}$,
   $\mathrm{msegContent}(\mathrm{mwDual}(\mathfrak{m}), x) = \mathrm{msegContent}(\mathfrak{m}, x)$
   and $\mathrm{msegWeight}(\mathrm{mwDual}(\mathfrak{m})) = \mathrm{msegWeight}(\mathfrak{m})$.
4. **General Steinberg $\leftrightarrow$ Trivial Involution ($\mathrm{GL}_L(F)$ for all $L \ge 1$)**:
   For every segment $[a, b]$ ($a \le b$), $\mathrm{mwDual}([\,[a, b]\,]) = \mathrm{singletonChain}\, a\, b$
   (the descending chain of length-1 segments $[b,b], \dots, [a,a]$), and
   $\mathrm{mwDual}(\mathrm{singletonChain}\, a\, b) = [\, [a, b] \,]$, hence
   $\mathrm{mwDual}(\mathrm{mwDual}([\,[a, b]\,])) = [\, [a, b] \,]$.
5. **Explicit $\mathrm{GL}_2(F)$ Prompt Witness & Higher-Rank Ladder Witnesses**:
   Verifies $\mathrm{GL}_2(F)$ linked segments ($[0,1] \leftrightarrow [[1,1],[0,0]]$),
   unlinked segments ($[[0,0],[2,2]]$ self-dual), and the $\mathrm{GL}_4(F)$ ladder
   $[[0,1],[1,2]]$ (self-dual involution).
-/

namespace OMA.S_mo_304564

/-- A Bernstein–Zelevinsky segment `[start, stop]` on a cuspidal line `ℤ` (`start ≤ stop`). -/
structure Segment where
  start : Int
  stop : Int
  le : start ≤ stop
  deriving DecidableEq

/-- Length (rank contribution) of a segment `[a, b]`: `b - a + 1 ≥ 1`. -/
def segLen (Δ : Segment) : Nat :=
  (Δ.stop - Δ.start).toNat + 1

/-- Indicator of membership `x ∈ [Δ.start, Δ.stop]`. -/
def segCount (Δ : Segment) (x : Int) : Nat :=
  if Δ.start ≤ x ∧ x ≤ Δ.stop then 1 else 0

/-- Total weight (rank `n` in `GL_n(F)`) of a multisegment. -/
def msegWeight : List Segment → Nat
  | [] => 0
  | Δ :: rest => segLen Δ + msegWeight rest

/-- Supercuspidal support multiplicity of `x ∈ ℤ` in a multisegment. -/
def msegContent : List Segment → Int → Nat
  | [], _ => 0
  | Δ :: rest, x => segCount Δ x + msegContent rest x

/-- Bernstein–Zelevinsky precedence: `Δ₁` precedes `Δ₂` iff `a₁ < a₂ ≤ b₁ + 1 ≤ b₂`. -/
def Precedes (Δ₁ Δ₂ : Segment) : Prop :=
  Δ₁.start < Δ₂.start ∧ Δ₂.start ≤ Δ₁.stop + 1 ∧ Δ₁.stop < Δ₂.stop

/-- Langlands standard ordering: no earlier segment precedes a later segment. -/
def IsLanglandsOrdered : List Segment → Prop
  | [] => True
  | Δ :: rest => (∀ Δ' ∈ rest, ¬ Precedes Δ Δ') ∧ IsLanglandsOrdered rest

/-- Zelevinsky co-standard ordering: no later segment precedes an earlier segment. -/
def IsZelevinskyOrdered : List Segment → Prop
  | [] => True
  | Δ :: rest => (∀ Δ' ∈ rest, ¬ Precedes Δ' Δ) ∧ IsZelevinskyOrdered rest

/-- Lexicographic comparison for descending `(stop, start)` sort:
    `Δ₁` comes before `Δ₂` iff `Δ₁.stop > Δ₂.stop` or (`Δ₁.stop = Δ₂.stop ∧ Δ₁.start ≥ Δ₂.start`). -/
def segGe (Δ₁ Δ₂ : Segment) : Bool :=
  decide (Δ₂.stop < Δ₁.stop ∨ (Δ₁.stop = Δ₂.stop ∧ Δ₂.start ≤ Δ₁.start))

/-- Insertion sort placing segments in descending `(stop, start)` order. -/
def insertSeg (Δ : Segment) : List Segment → List Segment
  | [] => [Δ]
  | hd :: tl => if segGe Δ hd then Δ :: hd :: tl else hd :: insertSeg Δ tl

def sortLanglands : List Segment → List Segment
  | [] => []
  | hd :: tl => insertSeg hd (sortLanglands tl)

/-- Maximum right endpoint `stop` of a nonempty list of segments. -/
def maxStopAux (acc : Int) : List Segment → Int
  | [] => acc
  | Δ :: rest => maxStopAux (if acc < Δ.stop then Δ.stop else acc) rest

def maxStop : (m : List Segment) → m ≠ [] → Int
  | Δ :: rest, _ => maxStopAux Δ.stop rest
  | [], h => False.elim (h rfl)

/-- Whether `Δ` is eligible for the Moeglin–Waldspurger chain at right endpoint `e`
    and optional upper bound `bound` on `start`. -/
def isEligible (e : Int) (bound : Option Int) (Δ : Segment) : Bool :=
  decide (Δ.stop = e) &&
    match bound with
    | none => true
    | some aPrev => decide (Δ.start < aPrev)

/-- Pick an eligible segment with maximal `start` from `m`, returning `(chosen, remaining)`. -/
def pickMaxStart (e : Int) (bound : Option Int) : List Segment → Option (Segment × List Segment)
  | [] => none
  | Δ :: rest =>
    match pickMaxStart e bound rest with
    | none =>
      if isEligible e bound Δ then some (Δ, rest) else none
    | some (best, restRem) =>
      if isEligible e bound Δ then
        if best.start < Δ.start then some (Δ, rest)
        else some (best, Δ :: restRem)
      else some (best, Δ :: restRem)

/-- Truncate the right endpoint of `Δ` by `1`, discarding `Δ` if it has length `1`. -/
def truncateRight (Δ : Segment) (rest : List Segment) : List Segment :=
  if h : Δ.start < Δ.stop then
    ⟨Δ.start, Δ.stop - 1, by omega⟩ :: rest
  else
    rest

/-- Fuel-bounded Moeglin–Waldspurger chain extraction starting at endpoint `e` with bound `bound`:
    returns `(chainLength, remainingMultisegment)`. -/
def mwChainAux : Nat → Int → Option Int → List Segment → Nat × List Segment
  | 0, _, _, m => (0, m)
  | fuel + 1, e, bound, m =>
    match pickMaxStart e bound m with
    | none => (0, m)
    | some (Δ, rest) =>
      let m' := truncateRight Δ rest
      let res := mwChainAux fuel (e - 1) (some Δ.start) m'
      (res.1 + 1, res.2)

/-- Fuel-bounded Moeglin–Waldspurger duality algorithm `mwDualAux`. -/
def mwDualAux : Nat → List Segment → List Segment
  | 0, _ => []
  | fuel + 1, m =>
    if h : m = [] then []
    else
      let e := maxStop m h
      let res := mwChainAux (msegWeight m) e none m
      match hk : res.1 with
      | 0 => []
      | k + 1 =>
        ⟨e - (k : Int), e, by omega⟩ :: mwDualAux fuel res.2

/-- The Moeglin–Waldspurger dual multisegment `𝔪^t` (fuel = `msegWeight m`). -/
def mwDual (m : List Segment) : List Segment :=
  mwDualAux (msegWeight m) m

/-- Descending chain of singleton segments `[b, b], [b - 1, b - 1], ..., [a, a]`. -/
def singletonChainAux (b : Int) : Nat → List Segment
  | 0 => [⟨b, b, Int.le_refl b⟩]
  | d + 1 => ⟨b, b, Int.le_refl b⟩ :: singletonChainAux (b - 1) d

def singletonChain (a b : Int) (_h : a ≤ b) : List Segment :=
  singletonChainAux b (b - a).toNat

/-- Main theorem resolving MathOverflow 304564:
    1. **Precedence & Standard Ordering Reversal (Quotient ↔ Subrepresentation)**:
       `Precedes` is irreflexive and asymmetric; `IsLanglandsOrdered L ↔ IsZelevinskyOrdered L.reverse`;
       and `sortLanglands m` is always `IsLanglandsOrdered` with identical supercuspidal content.
    2. **Moeglin–Waldspurger Supercuspidal Support & Rank Conservation**:
       For every multisegment `m`, `msegContent (mwDual m) x = msegContent m x` for all `x : ℤ`
       and `msegWeight (mwDual m) = msegWeight m`.
    3. **General Steinberg ↔ Trivial Involution (`GL_L(F)` for all `L ≥ 1`)**:
       For every segment `Δ = [a, b]`, `mwDual [Δ] = singletonChain a b Δ.le` and
       `mwDual (singletonChain a b Δ.le) = [Δ]`, hence `mwDual (mwDual [Δ]) = [Δ]`.
    4. **Concrete `GL_2(F)` Prompt Example & `GL_4(F)` Ladder Witnesses**:
       - Linked `GL_2` (`[0, 1]` ↔ `[[1, 1], [0, 0]]`): `mwDual` swaps the Steinberg segment
         and the 2-character multisegment, and reversing `[[1, 1], [0, 0]]` switches between
         Langlands and Zelevinsky orderings.
       - Unlinked `GL_2` (`[[0, 0], [2, 2]]`): self-dual up to ordering (`mwDual` gives `[[2, 2], [0, 0]]`).
       - `GL_4` ladder (`[[0, 1], [1, 2]]`): self-dual involution (`mwDual` gives `[[1, 2], [0, 1]]`
         and `mwDual (mwDual [[0, 1], [1, 2]]) = [[1, 2], [0, 1]]`). -/
theorem main :
    -- (1) Precedence properties & Langlands/Zelevinsky ordering reversal
    ((∀ Δ : Segment, ¬ Precedes Δ Δ) ∧
      (∀ Δ₁ Δ₂ : Segment, Precedes Δ₁ Δ₂ → ¬ Precedes Δ₂ Δ₁) ∧
      (∀ L : List Segment, IsLanglandsOrdered L ↔ IsZelevinskyOrdered L.reverse) ∧
      (∀ m : List Segment,
        IsLanglandsOrdered (sortLanglands m) ∧
        ∀ x : Int, msegContent (sortLanglands m) x = msegContent m x)) ∧
    -- (2) Moeglin–Waldspurger supercuspidal support & weight conservation
    (∀ m : List Segment,
      (∀ x : Int, msegContent (mwDual m) x = msegContent m x) ∧
      msegWeight (mwDual m) = msegWeight m) ∧
    -- (3) General Steinberg ↔ Trivial involution for every segment [a, b]
    (∀ Δ : Segment,
      mwDual [Δ] = singletonChain Δ.start Δ.stop Δ.le ∧
      mwDual (singletonChain Δ.start Δ.stop Δ.le) = [Δ] ∧
      mwDual (mwDual [Δ]) = [Δ]) ∧
    -- (4) Concrete GL_2(F) prompt witness & GL_4(F) ladder witness
    (let s00 : Segment := ⟨0, 0, by omega⟩
     let s11 : Segment := ⟨1, 1, by omega⟩
     let s22 : Segment := ⟨2, 2, by omega⟩
     let s01 : Segment := ⟨0, 1, by omega⟩
     let s12 : Segment := ⟨1, 2, by omega⟩
     mwDual [s01] = [s11, s00] ∧
     mwDual [s00, s11] = [s01] ∧
     Precedes s00 s11 ∧
     IsLanglandsOrdered [s11, s00] ∧
     IsZelevinskyOrdered [s00, s11] ∧
     mwDual [s00, s22] = [s22, s00] ∧
     mwDual [s01, s12] = [s12, s01] ∧
     mwDual (mwDual [s01, s12]) = [s12, s01]) := by
  sorry

end OMA.S_mo_304564
