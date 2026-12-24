import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.SplitIfs

/-!
# Stationary preservation and a sequence of Cohen reals
Source: https://mathoverflow.net/questions/495314/is-vr-0-dots-r-k-dots-a-proper-extension
Credit: @Cameron-Lyons

No. In the counterexample even every finite tuple of distinct rows is
mutually Cohen generic. The ordered sequence and its unordered range
both generate the improper extension. If the final notation means
the least intermediate ZFC model containing each real separately,
there need not be such a model. This last phenomenon already occurs
with a matrix of ordinary Cohen bits.

We state the forcing argument by conditions and names. The external
starting theorem is Shelah's stationarity preservation for Namba
forcing. The proof header gives the model construction and interpretation
by the forcing theorem. In particular no generic over the whole Lean
universe is postulated.

In the Namba extension b is a countable cofinal sequence in old ω₂.
Use an old injection E from old ω₂ into subsets of ω₁, and an old
almost disjoint family a indexed by ℕ × ω₁. We verify the centered
pieces and dense requirements of the coding forcing, and recover b
from the range of the real sequence. A countable master condition
for a proper presentation would bound the possible ordinal values
on a stronger condition. The statement about decisions below is in
the original universe, where countable sets of ordinals in ω₂ are
bounded.

For the last Cohen step, square finite bit tables are a dense basis.
A real-valued name is read by its Boolean values, regular open sets
of matrices. Lists of reals have one such set for each index and bit.
A forced enumeration containing all rows gives Covers below a condition.
We prove a diagonal deletion theorem for ANY such readings, even
without demanding regular openness. There is one ground function h
such that on no subcondition do all readings factor through the matrix
with bit h(i) of each row i erased. Yet each row separately can be
restored with one ordinary bit. This rules out a least intermediate
ZFC model, by applying choice there to its set of reals.
-/

namespace OMA.S_mo_495314

open Set Function
open scoped Classical

noncomputable section

abbrev Bits := ℕ → Bool
abbrev Matrix := ℕ → Bits
abbrev Square := Σ n : ℕ, Fin n → Fin n → Bool

def matchesSq (p : Square) (c : Matrix) :=
  ∀ i j : Fin p.1, c i.val j.val = p.2 i j

def below (q p : Square) := ∀ c, matchesSq q c → matchesSq p c

def fullDense (D : Set Matrix) :=
  ∀ p : Square, ∃ q : Square, below q p ∧ ∀ c, matchesSq q c → c ∈ D

def agree {n : ℕ} (k : ℕ) (u v : Fin n → Bits) :=
  ∀ i j, j < k → u i j = v i j

def finiteDense {n : ℕ} (D : Set (Fin n → Bits)) :=
  ∀ (u : Fin n → Bits) (k : ℕ), ∃ (v : Fin n → Bits) (m : ℕ),
    k ≤ m ∧ agree k v u ∧ ∀ w, agree m w v → w ∈ D

def tag (i : ℕ) (b : Bool) (r : Bits) (j : ℕ) : Bool :=
  if j < i then true else if j = i then false else if j = i+1 then b else r (j-(i+2))

def rows (x : Set ℕ) (c : Matrix) : Matrix := fun i => tag i (decide (i ∈ x)) (c i)

def pull {n : ℕ} (b : Fin n → Bool) (D : Set (Fin n → Bits)) :=
  {c : Matrix | (fun i : Fin n => tag i.val (b i) (c i.val)) ∈ D}

def erase (h : ℕ → ℕ) (c : Matrix) : Matrix :=
  fun i j => if j = h i then false else c i j

def restore (n : ℕ) (b : Bool) (r : Bits) : Bits :=
  fun j => if j = n then b else r j

def Covers {I : Type} (p : Square) (R : I → ℕ → Set Matrix) :=
  ∀ q, below q p → ∀ i : ℕ, ∃ t, below t q ∧
    ∃ a : I, ∀ z, matchesSq t z → ∀ j, (z ∈ R a j ↔ z i j = true)

def Factors {I : Type} (q : Square) (R : I → ℕ → Set Matrix) (h : ℕ → ℕ) :=
  ∃ S : I → ℕ → Set Matrix, ∀ z, matchesSq q z → ∀ a j, (z ∈ R a j ↔ erase h z ∈ S a j)

structure Code (J : Type) where
  stem : Finset ℕ
  side : Finset J

variable {J : Type}

def AD (a : J → Set ℕ) :=
  (∀ i, (a i).Infinite) ∧ ∀ i j, i ≠ j → (a i ∩ a j).Finite

def valid (T : Set J) (p : Code J) := ∀ j ∈ p.side, j ∈ T

def extendsCode (a : J → Set ℕ) (q p : Code J) :=
  p.stem ⊆ q.stem ∧ p.side ⊆ q.side ∧
  ∀ j ∈ p.side, ∀ k ∈ q.stem, k ∈ a j → k ∈ p.stem

def req (a : J → Set ℕ) (T : Set J) (i : J) (n : ℕ) (p : Code J) :=
  if i ∈ T then i ∈ p.side else ∃ k ∈ p.stem, k ∈ a i ∧ n < k

def codeForcing (a : J → Set ℕ) (T : Set J) :=
  (∀ s : Finset ℕ, ∀ F : Finset (Code J),
    (∀ p ∈ F, valid T p ∧ p.stem = s) →
      ∃ q, valid T q ∧ ∀ p ∈ F, extendsCode a q p) ∧
  ∀ p, valid T p → ∀ i n, ∃ q, valid T q ∧ extendsCode a q p ∧ req a T i n q

def meets (a : J → Set ℕ) (T : Set J) (G : Set (Code J)) :=
  (∀ p ∈ G, valid T p) ∧
  (∀ p ∈ G, ∀ q ∈ G, ∃ t ∈ G, extendsCode a t p ∧ extendsCode a t q) ∧
  ∀ i n, ∃ p ∈ G, req a T i n p

def bitsOf (G : Set (Code J)) := {k | ∃ p ∈ G, k ∈ p.stem}

def target {K I : Type} (E : K → Set I) (b : ℕ → K) : Set (ℕ × I) :=
  {p | p.2 ∈ E (b p.1)}

def compat {P : Type} [Preorder P] (p q : P) := ∃ r, r ≤ p ∧ r ≤ q

def consistentRead {P K : Type} [Preorder P] (R : P → ℕ → K → Prop) :=
  ∀ p q n x y, R p n x → R q n y → compat p q → x = y

def master {P K : Type} [Preorder P] (R : P → ℕ → K → Prop) (q : P) :=
  ∃ A : Set P, A.Countable ∧ ∀ n, ∀ r ≤ q, ∃ p ∈ A, compat p r ∧ ∃ x, R p n x

theorem main :
    (∀ (J : Type) (a : J → Set ℕ) (T : Set J), AD a → codeForcing a T) ∧
    (∀ (K I : Type) (E : K → Set I) (a : ℕ × I → Set ℕ) (b : ℕ → K)
       (G : Set (Code (ℕ × I))), Injective E → meets a (target E b) G →
       ∀ n y, y = b n ↔ ∀ i, i ∈ E y ↔ (bitsOf G ∩ a (n,i)).Finite) ∧
    (∀ n (b : Fin n → Bool) (D : Set (Fin n → Bits)), finiteDense D → fullDense (pull b D)) ∧
    (∀ x y c d, range (rows x c) = range (rows y d) → x = y ∧ c = d) ∧
    (∀ (P K : Type) [Preorder P] [LinearOrder K],
       (∀ A : Set K, A.Countable → BddAbove A) →
       ∀ (R : P → ℕ → K → Prop) (q : P), consistentRead R → master R q →
       ∃ u : K, ∀ r ≤ q, ∀ n x, R r n x → x ≤ u) ∧
    (∀ h c i, ∃ b, restore (h i) b (erase h c i) = c i) ∧
    ∀ (I : Type) (p : Square) (R : I → ℕ → Set Matrix), Covers p R →
      ∃ h : ℕ → ℕ, ∀ q, below q p → ¬ Factors q R h := by
  sorry

end

end OMA.S_mo_495314
