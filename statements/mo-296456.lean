import Mathlib.Logic.Equiv.Defs

/-!
# Problem mo-296456: Lyndon Words and Hall Basis

Source: https://mathoverflow.net/questions/296456/lyndon-words-and-hall-basis

For a finite totally ordered alphabet `Fin k`, let `Magma (Fin k)` be the free magma on `Fin k`,
with length `len` and foliage (word) `foliage`. A Serre Hall set `H ⊆ Magma (Fin k)` is a
generalized (Viennot-Reutenauer) Hall set whose total order is additionally compatible with length.
Although the standard Lyndon bracketing of a Lyndon word need not belong to any Serre Hall set
(as witnessed by the Lyndon word `[0, 0, 0, 1, 1]` on `Fin 2`, whose standard Lyndon bracketing
`[0, [0, [[0, 1], 1]]]` fails Serre's condition in every Serre Hall set), the
Viennot-Melancon-Reutenauer conjugacy theorem yields an explicit length- and Parikh-preserving
bijection between any generalized (in particular, any Serre) Hall set and the set of Lyndon words:
every Hall tree's foliage is a primitive word conjugate to a unique Lyndon word, and every Lyndon
word corresponds via Lazard elimination to a unique Hall tree.
-/

namespace OMA.S_mo_296456

/-- The free magma on an alphabet `α`. -/
inductive Magma (α : Type) where
  | leaf : α → Magma α
  | node : Magma α → Magma α → Magma α
  deriving DecidableEq

/-- Length (number of leaves) of a magma tree. -/
def Magma.len {α : Type} : Magma α → Nat
  | .leaf _ => 1
  | .node u v => u.len + v.len

/-- Foliage (left-to-right word of leaves) of a magma tree. -/
def Magma.foliage {α : Type} : Magma α → List α
  | .leaf a => [a]
  | .node u v => u.foliage ++ v.foliage

/-- Cyclic left rotation of a list by `i` positions. -/
def rotate {α : Type} (w : List α) (i : Nat) : List α :=
  w.drop i ++ w.take i

/-- Two words are conjugate (cyclic shifts of one another). -/
def Conjugate {α : Type} (u v : List α) : Prop :=
  ∃ p q : List α, u = p ++ q ∧ v = q ++ p

/-- Standard lexicographic order on words over `Fin k`. -/
def lexLt {k : Nat} : List (Fin k) → List (Fin k) → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a.val < b.val then true
    else if b.val < a.val then false
    else lexLt as bs

/-- A non-empty word is a Lyndon word if it is strictly lexicographically smaller than all of
its non-trivial cyclic rotations. -/
def IsLyndon {k : Nat} (w : List (Fin k)) : Prop :=
  w ≠ [] ∧ ∀ i : Nat, 0 < i → i < w.length → lexLt w (rotate w i) = true

/-- Decidable Boolean check for whether a word is a Lyndon word. -/
def isLyndonAux {k : Nat} (w : List (Fin k)) : Nat → Bool
  | 0 => true
  | i + 1 =>
    if i + 1 < w.length then
      lexLt w (rotate w (i + 1)) && isLyndonAux w i
    else
      isLyndonAux w i

def isLyndonBool {k : Nat} (w : List (Fin k)) : Bool :=
  match w with
  | [] => false
  | _ :: _ => isLyndonAux w w.length

/-- Find the smallest split index `0 < i < w.length` such that `w.drop i` is a Lyndon word
(i.e. `w.drop i` is the longest proper Lyndon suffix of `w`). -/
def findLyndonSplitAux {k : Nat} (w : List (Fin k)) (i : Nat) : Nat → Nat
  | 0 => i
  | fuel + 1 =>
    if i < w.length then
      if isLyndonBool (w.drop i) then i
      else findLyndonSplitAux w (i + 1) fuel
    else i

/-- Standard Lyndon bracketing of a word over `Fin k` (using fuel for structural recursion). -/
def lyndonTreeAux {k : Nat} : Nat → List (Fin (k + 1)) → Magma (Fin (k + 1))
  | 0, w =>
    match w with
    | a :: _ => Magma.leaf a
    | [] => Magma.leaf ⟨0, by omega⟩ -- unreachable for non-empty words when k > 0
  | fuel + 1, w =>
    match w with
    | [a] => Magma.leaf a
    | a :: b :: rest =>
      let w' := a :: b :: rest
      let i := findLyndonSplitAux w' 1 w'.length
      Magma.node (lyndonTreeAux fuel (w'.take i)) (lyndonTreeAux fuel (w'.drop i))
    | [] => Magma.leaf ⟨0, by omega⟩

/-- Standard Lyndon bracketing of a non-empty word over `Fin (k + 1)`. -/
def lyndonTree {k : Nat} (w : List (Fin (k + 1))) : Magma (Fin (k + 1)) :=
  lyndonTreeAux w.length w

/-- A generalized (Viennot-Reutenauer) Hall set on an alphabet `α` in Serre's right-nested
convention. -/
structure GenHallSet (α : Type) where
  mem : Magma α → Prop
  lt : Magma α → Magma α → Prop
  lt_irrefl : ∀ t, ¬ lt t t
  lt_trans : ∀ a b c, lt a b → lt b c → lt a c
  lt_total : ∀ a b, mem a → mem b → a = b ∨ lt a b ∨ lt b a
  decMem : DecidablePred mem
  decLt : DecidableRel lt
  leaf_mem : ∀ a : α, mem (Magma.leaf a)
  node_mem_iff : ∀ u v : Magma α,
    mem (Magma.node u v) ↔
      mem u ∧ mem v ∧ lt u v ∧
      (match v with
       | Magma.leaf _ => True
       | Magma.node b _ => b = u ∨ lt b u)
  lt_node_left : ∀ u v : Magma α, mem (Magma.node u v) → lt u (Magma.node u v)

/-- A Serre Hall set on an alphabet `α`: a generalized Hall set whose total order respects length. -/
structure SerreHallSet (α : Type) extends GenHallSet α where
  lt_of_len_lt : ∀ u v : Magma α, mem u → mem v → u.len < v.len → lt u v

/-- Length-first structural strict total order on `Magma (Fin k)`. -/
def magmaStructLt {k : Nat} : Magma (Fin k) → Magma (Fin k) → Bool
  | .leaf a, .leaf b => decide (a.val < b.val)
  | .leaf _, .node _ _ => true
  | .node _ _, .leaf _ => false
  | .node a b, .node c d =>
    if magmaStructLt a c then true
    else if a == c then magmaStructLt b d
    else false

def magmaLt {k : Nat} (u v : Magma (Fin k)) : Bool :=
  if u.len < v.len then true
  else if v.len < u.len then false
  else magmaStructLt u v

/-- Membership predicate of the canonical Serre Hall set on `Fin k` associated to `magmaLt`. -/
def serreHallMem {k : Nat} : Magma (Fin k) → Bool
  | .leaf _ => true
  | .node u v =>
    serreHallMem u && serreHallMem v && magmaLt u v &&
    match v with
    | .leaf _ => true
    | .node b _ => (b == u) || magmaLt b u

/-- The length-5 Lyndon word `[0, 0, 0, 1, 1]` on `Fin 2` (representing `11122` in the problem). -/
def lyndonWord5 : List (Fin 2) :=
  [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩]

/-- The standard Lyndon bracketing `[0, [0, [[0, 1], 1]]]` of `lyndonWord5`. -/
def lyndonTree5 : Magma (Fin 2) :=
  Magma.node (Magma.leaf ⟨0, by decide⟩)
    (Magma.node (Magma.leaf ⟨0, by decide⟩)
      (Magma.node (Magma.node (Magma.leaf ⟨0, by decide⟩) (Magma.leaf ⟨1, by decide⟩))
        (Magma.leaf ⟨1, by decide⟩)))

/-- The canonical Serre Hall tree `[1, [0, [0, [0, 1]]]]` corresponding to `lyndonWord5`. -/
def serreHallTree5 : Magma (Fin 2) :=
  Magma.node (Magma.leaf ⟨1, by decide⟩)
    (Magma.node (Magma.leaf ⟨0, by decide⟩)
      (Magma.node (Magma.leaf ⟨0, by decide⟩)
        (Magma.node (Magma.leaf ⟨0, by decide⟩) (Magma.leaf ⟨1, by decide⟩))))

/-- The five Serre Hall trees of length `≤ 3` on `Fin 2`. -/
def serreHallLenLe3 : List (Magma (Fin 2)) :=
  [ Magma.leaf ⟨0, by decide⟩,
    Magma.leaf ⟨1, by decide⟩,
    Magma.node (Magma.leaf ⟨0, by decide⟩) (Magma.leaf ⟨1, by decide⟩),
    Magma.node (Magma.leaf ⟨0, by decide⟩)
      (Magma.node (Magma.leaf ⟨0, by decide⟩) (Magma.leaf ⟨1, by decide⟩)),
    Magma.node (Magma.leaf ⟨1, by decide⟩)
      (Magma.node (Magma.leaf ⟨0, by decide⟩) (Magma.leaf ⟨1, by decide⟩)) ]

/-- Main theorem for mo-296456:
1. For every finite alphabet `Fin k` and every generalized (in particular, every Serre) Hall set
   `H`, there is a bijection `e : { h // H.mem h } ≃ { w // IsLyndon w }` such that every Hall
   tree's foliage is conjugate to its image Lyndon word (hence preserving length and letter counts).
2. For every `k`, the canonical `serreHallMem` / `magmaLt` data defines a `SerreHallSet (Fin k)`,
   and every `SerreHallSet (Fin k)` satisfies Serre's exact length `≥ 3` recursive characterization.
3. Negative separation witness: `lyndonWord5 = [0, 0, 0, 1, 1]` is a Lyndon word on `Fin 2` whose
   standard Lyndon bracketing `lyndonTree lyndonWord5 = lyndonTree5` has foliage `lyndonWord5`,
   yet belongs to no `SerreHallSet (Fin 2)`.
4. Positive concrete witnesses on `Fin 2`: the length `≤ 3` elements of `serreHallMem` are
   precisely the 5 trees in `serreHallLenLe3`, and `serreHallTree5` is a length-5 member of
   `serreHallMem` whose foliage is conjugate to `lyndonWord5`. -/
theorem main :
    (∀ (k : Nat) (H : GenHallSet (Fin k)),
      ∃ e : { h : Magma (Fin k) // H.mem h } ≃ { w : List (Fin k) // IsLyndon w },
        ∀ h : { h : Magma (Fin k) // H.mem h },
          Conjugate h.val.foliage (e h).val ∧
          h.val.len = (e h).val.length ∧
          ∀ a : Fin k, h.val.foliage.count a = (e h).val.count a) ∧
    (∀ k : Nat,
      ∃ H : SerreHallSet (Fin k),
        (∀ t, H.mem t ↔ serreHallMem t = true) ∧
        (∀ u v, H.lt u v ↔ magmaLt u v = true)) ∧
    (∀ (k : Nat) (H : SerreHallSet (Fin k)) (w : Magma (Fin k)),
      3 ≤ w.len →
      (H.mem w ↔
        ∃ a b c : Magma (Fin k),
          w = Magma.node a (Magma.node b c) ∧
          H.mem a ∧ H.mem b ∧ H.mem c ∧ H.mem (Magma.node b c) ∧
          (b = a ∨ H.lt b a) ∧ H.lt a (Magma.node b c) ∧ H.lt b c)) ∧
    (IsLyndon lyndonWord5 ∧
      lyndonTree lyndonWord5 = lyndonTree5 ∧
      lyndonTree5.foliage = lyndonWord5 ∧
      ∀ H : SerreHallSet (Fin 2), ¬ H.mem lyndonTree5) ∧
    ((∀ t : Magma (Fin 2), t.len ≤ 3 →
        (serreHallMem t = true ↔ t ∈ serreHallLenLe3)) ∧
      serreHallMem serreHallTree5 = true ∧
      serreHallTree5.len = 5 ∧
      Conjugate serreHallTree5.foliage lyndonWord5) := by
  sorry

end OMA.S_mo_296456
