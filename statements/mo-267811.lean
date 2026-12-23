import Mathlib.Algebra.Lie.Free
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Lex
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Structure constants of Lyndon-Shirshov basis of the free Lie ring

Source: https://mathoverflow.net/questions/267811

The alphabet is an arbitrary linearly ordered type. A Lyndon word is a nonempty word
strictly smaller than each nonempty proper suffix in lexicographic order. Its standard
bracketing splits off the longest proper Lyndon suffix, equivalently the least
nonempty proper suffix.

The question about computing the structure constants is expressed by a specific
Jacobi recurrence. The recurrence works with sparse integer coefficient vectors
and uses only word comparisons, standard splits and integer operations. It rewrites
directly in Lyndon words. The natural number argument limits recursion depth.
The theorem identifies every successful output with the unique integer expansion
in the standard brackets and proves that sufficiently large depth always succeeds.
The support preserves input letter multiplicities. For increasing inputs the
concatenation is the first word, with coefficient one.
-/

namespace OMA.S_mo_267811

variable {X : Type*} [LinearOrder X]

/-- Nonempty proper suffixes, in order of decreasing length. -/
def properSuffixes : List X → List (List X)
  | [] => []
  | _ :: t => t.tails.filter fun s => !s.isEmpty

/-- The suffix criterion for Lyndon words. -/
def IsLyndon (w : List X) : Prop :=
  w ≠ [] ∧ ∀ s ∈ properSuffixes w, w < s

/-- The standard split, using the lexicographically least proper suffix. -/
def standardSplit (w : List X) : Option (List X × List X) :=
  (properSuffixes w).min?.map fun s => (w.take (w.length - s.length), s)

/-- The Lyndon-Shirshov bracketing in the free Lie ring over the alphabet. -/
noncomputable def standardBracket (w : List X) : FreeLieAlgebra ℤ X :=
  match _h : standardSplit w with
  | some (a, b) => ⁅standardBracket a, standardBracket b⁆
  | none => w.head?.elim 0 (FreeLieAlgebra.of ℤ)
termination_by w.length
decreasing_by
  all_goals
    have lengths : a.length < w.length ∧ b.length < w.length := by
      unfold standardSplit at _h
      cases hs : (properSuffixes w).min? with
      | none => simp [hs] at _h
      | some s =>
        have hm := (List.min?_eq_some_iff.mp hs).1
        cases w with
        | nil => simp [properSuffixes] at hm
        | cons x t =>
          simp only [properSuffixes, List.mem_filter, List.mem_tails, Bool.not_eq_true',
            List.isEmpty_eq_false_iff] at hm
          have hle := hm.1.length_le
          have hpos : 0 < s.length := List.length_pos_iff.mpr hm.2
          simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at _h
          rcases _h with ⟨rfl, rfl⟩
          simp only [List.length_take, List.length_cons]
          omega
    first | exact lengths.1 | exact lengths.2

/-- A sparse vector indexed by words. Lyndon support is asserted separately. -/
abbrev Coefficients (X : Type*) := List X →₀ ℤ

/-- Construct a coefficient vector using a decidable support filter. -/
def sparse (s : Finset (List X)) (f : List X → ℤ)
    (h : ∀ w, f w ≠ 0 → w ∈ s) : Coefficients X where
  support := s.filter fun w => f w ≠ 0
  toFun := f
  mem_support_toFun := fun w => by
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hn => ⟨h w hn, hn⟩⟩

/-- Combine two finite supports using addition or subtraction. -/
def sparseZip (f : ℤ → ℤ → ℤ) (h : f 0 0 = 0)
    (a b : Coefficients X) : Coefficients X :=
  sparse (a.support ∪ b.support) (fun w => f (a w) (b w)) (by
    intro w hw
    contrapose! hw
    rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff, Finsupp.notMem_support_iff] at hw
    rw [hw.1, hw.2, h])

/-- Multiply the coefficients in a sparse vector by an integer. -/
def sparseScale (n : ℤ) (a : Coefficients X) : Coefficients X :=
  sparse a.support (fun w => n * a w) (by
    intro w hw
    exact Finsupp.mem_support_iff.mpr fun ha => hw (by simp [ha]))

/-- The coefficient vector of a single Lyndon word. -/
def sparseWord (w : List X) : Coefficients X :=
  sparse {w} (fun t => if t = w then 1 else 0) (by
    intro t ht
    by_cases h : t = w
    · simp [h]
    · simp [h] at ht)

/-- Accumulate the weighted outputs of recursive calls on the current support. -/
def collect (f : List X → Option (Coefficients X)) (c : Coefficients X) :
    Option (Coefficients X) :=
  c.support.sort.foldr (fun w acc => do
    let d ← f w
    let e ← acc
    pure (sparseZip (· + ·) rfl (sparseScale (c w) d) e)) (some 0)

/-- Extend an ordered-pair calculation by antisymmetry. -/
def orient (f : List X → List X → Option (Coefficients X)) (u v : List X) :
    Option (Coefficients X) :=
  if u < v then f u v else if v < u then (f v u).map (sparseScale (-1)) else some 0

/-- Reduce an ordered bracket. If (u=ab) is standard and (b<v), use
([[a,b],v]=[a,[b,v]]-[b,[a,v]]) and combine the resulting sparse vectors. -/
def normalizeOrdered : ℕ → List X → List X → Option (Coefficients X)
  | 0, _, _ => none
  | n + 1, u, v =>
    match standardSplit u with
    | some (a, b) =>
      if b < v then do
        let c ← normalizeOrdered n b v
        let d ← normalizeOrdered n a v
        let e ← collect (normalizeOrdered n a) c
        let f ← collect (orient (normalizeOrdered n) b) d
        pure (sparseZip (· - ·) rfl e f)
      else some (sparseWord (u ++ v))
    | none => some (sparseWord (u ++ v))

/-- Compute a bracket for any order of the two input words. -/
def normalize (n : ℕ) (u v : List X) : Option (Coefficients X) :=
  orient (normalizeOrdered n) u v

/-- Evaluation of a sparse vector as an integral combination of standard brackets. -/
noncomputable def evaluate : Coefficients X →ₗ[ℤ] FreeLieAlgebra ℤ X :=
  Finsupp.linearCombination ℤ standardBracket

theorem main :
    ∀ (X : Type*) [LinearOrder X] (u v : List X), IsLyndon u → IsLyndon v →
      ∃ c : Coefficients X,
        (∀ w ∈ c.support, IsLyndon w ∧ w.Perm (u ++ v) ∧ (u < v → u ++ v ≤ w)) ∧
        evaluate c = ⁅standardBracket u, standardBracket v⁆ ∧
        (∀ d : Coefficients X, (∀ w ∈ d.support, IsLyndon w) →
          evaluate d = ⁅standardBracket u, standardBracket v⁆ → d = c) ∧
        (u < v → c (u ++ v) = 1) ∧
        (∀ (n : ℕ) (d : Coefficients X), normalize n u v = some d → d = c) ∧
        (∃ depth : ℕ, ∀ n ≥ depth, normalize n u v = some c) := by
  sorry

end OMA.S_mo_267811
