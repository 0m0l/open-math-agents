import OMAReductions.R_ZagierMZV_zagier_conjecture_R1_H3_R1_H2_R1_H2_R1
import Mathlib.Data.Set.Finite.List
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Data.List.Induction
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Data.Fin.Rev
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

-- Credit: @BAIPIAOKER, PR #191351. Original mathematical sources below.
-- Adapted from the upper-bound reduction to the spanning step in the full
-- conjecture. The import and target change. The argument is preserved.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bc6918559adca2400bb94beb6d0c2e0ce6bd43b0/proofs/ZagierMZV.zagier_upper_bound.R1.H1.lean

-- Step ZagierMZV.zagier_upper_bound.R1.H1
-- Credit: @BAIPIAOKER
-- Proof via Minoru Hirose, arXiv:2610.23719, and the confluence relations
-- of Minoru Hirose and Nobuo Sato, arXiv:1801.03807.

-- ZagierStandardIntegral.lean
section

/-
The integer word operations in Hirose, arXiv:2610.23719v1, §§2, 5–6.
Indices passed to `hiroseRow` are in the paper's increasing-summation
convention. Terms keep repetitions to make the shuffle multiplicities explicit.
-/

namespace ZagierConfluence

abbrev Word := List ℕ
abbrev Terms := List (ℤ × Word)

private def edge (a b p q : ℕ) : ℤ :=
  if (p = a ∧ q = b) ∨ (p = b ∧ q = a) then 1 else 0

/-- The recursive core of `∂_{a,b}`. The fixed right endpoint is labeled 1. -/
def deleteLetter (a b left : ℕ) : Word → Terms
  | [] => []
  | x :: xs =>
    let c := edge a b x (xs.headD 1) - edge a b left x
    (if c = 0 then [] else [(c, xs)]) ++
      (deleteLetter a b x xs).map (fun (d, ys) => (d, x :: ys))

theorem deleteLetter_length (a b left : ℕ) (w : Word)
    {c : ℤ} {v : Word} (hm : (c, v) ∈ deleteLetter a b left w) :
    v.length + 1 = w.length := by
  induction w generalizing left c v with
  | nil => simp [deleteLetter] at hm
  | cons x xs ih =>
    simp only [deleteLetter, List.mem_append] at hm
    rcases hm with hm | hm
    · split at hm
      · simp at hm
      · simp only [List.mem_singleton, Prod.mk.injEq] at hm
        rw [← hm.2]
        rfl
    · rcases List.mem_map.mp hm with ⟨⟨d, ys⟩, hys, heq⟩
      have hlen := ih x hys
      simp only [Prod.mk.injEq] at heq
      rw [← heq.2]
      simp only [List.length_cons]
      omega

private def linearMapTerms (f : Word → Terms) (terms : Terms) : Terms :=
  terms.flatMap fun (c, u) => (f u).map fun (d, v) => (c * d, v)

def coefficient (terms : Terms) (w : Word) : ℤ :=
  (terms.map fun (c, u) => if u = w then c else 0).sum

/-- The binary word associated to an index in the paper's convention. -/
def indexWord : List ℕ → Word
  | [] => []
  | k :: ks => 1 :: (List.replicate (k - 1) 0 ++ indexWord ks)

theorem indexWord_length (k : List ℕ) (h : ∀ a ∈ k, 0 < a) :
    (indexWord k).length = k.sum := by
  induction k with
  | nil => rfl
  | cons a t ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [indexWord, List.length_cons, List.length_append, List.length_replicate, List.sum_cons]
    omega

private def t01 (labels : List ℕ) : ℕ → Word → Terms
  | _, [] => [(1, [])]
  | 0, _ => []
  | fuel + 1, w => labels.flatMap fun a =>
    linearMapTerms (fun u => (t01 labels fuel u).map fun (d, v) => (-d, a :: v))
      (deleteLetter a 0 0 w)

private def V : ℕ → List ℕ → Word
  | _, [] => []
  | j, k :: ks =>
    (j + 2) :: (List.replicate ((k + k % 2) / 2 - 1) 0 ++ V (j + k % 2) ks)

/-- Equation for `R(k)` in §6. Auxiliary labels 2 through r+2
stand for `z₀` through `zᵣ`, and are then all sent to the letter 2. -/
def R (k : List ℕ) : Terms :=
  let r := (k.map fun a => a % 2).sum
  let v := V 0 k
  let s := t01 (1 :: (List.range (r + 1)).map (· + 2)) v.length v
  let doubled := s.map fun (c, u) => (c, u.flatMap fun a => [a, 0])
  let derived := (List.range r).foldl
    (fun terms j => linearMapTerms (deleteLetter (j + 2) 0 0) terms) doubled
  derived.map fun (c, u) => (c, u.map fun a => min a 2)

private def shuffleAux : ℕ → Word → Word → List Word
  | _, [], v => [v]
  | _, u, [] => [u]
  | 0, _, _ => []
  | fuel + 1, a :: u, b :: v =>
    (shuffleAux fuel u (b :: v)).map (a :: ·) ++ (shuffleAux fuel (a :: u) v).map (b :: ·)

def shuffle (u v : Word) : List Word := shuffleAux (u.length + v.length) u v

private def constantTerm (w : Word) : List (ℤ × Word × Word) :=
  if w.all (· < 2) then [(1, w, [])] else []

private def phiTensorFor (labels : List ℕ) : ℕ → Word → List (ℤ × Word × Word)
  | 0, w => constantTerm w
  | fuel + 1, w => constantTerm w ++
    (0 :: labels).flatMap fun letter =>
      (deleteLetter 1 letter 0 w).flatMap fun (c, u) =>
        (phiTensorFor labels fuel u).map fun (d, v, t) => (c * d, v, t ++ [letter])

private abbrev phiTensor := phiTensorFor [2]

def phiShuffle (w : Word) : Terms :=
  (phiTensor w.length w).flatMap fun (c, v, t) => (shuffle v t).map (c, ·)

def specialize (w : Word) : Word := w.map (fun a => if a = 2 then 1 else a)

/-- Constant part of the trailing-z shuffle regularization, on words
that are admissible after the trailing z's are removed. -/
def regularize (w : Word) : Terms :=
  let k := (w.reverse.takeWhile (· == 2)).length
  (List.range (k + 1)).flatMap fun i =>
    (shuffle (w.take (w.length - i)) (List.replicate i 2)).map fun u => ((-1) ^ i, u)

private def lambdaRestricted (w : Word) : Terms :=
  (regularize w).map fun (c, u) => (c, specialize u)

private def dual (w : Word) : Terms :=
  [((-1) ^ w.length, w.reverse.map (fun a => 1 - a))]

def hiroseRow (k : List ℕ) : Terms :=
  linearMapTerms dual (linearMapTerms lambdaRestricted (R k)) ++
    (linearMapTerms lambdaRestricted (linearMapTerms phiShuffle (R k))).map
      (fun (c, w) => (-c, w))

set_option maxRecDepth 8192 in
/-- The non-Hoffman word of index (1,3) requires regularization. -/
theorem endpoint_specialization_leaves_terminal_one :
    coefficient (linearMapTerms (fun u => [(1, specialize u)])
      (linearMapTerms phiShuffle (R [1, 3]))) [1, 1, 0, 1] = -6 := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- Hirose's diagonal parity for one non-Hoffman index. -/
theorem hiroseRow_one_three_diagonal :
    coefficient (hiroseRow [1, 3]) (indexWord [1, 3]) % 2 = 1 := by
  decide +kernel

end ZagierConfluence

namespace ZagierConfluence

/-- On words without 1, a derivative involving boundary label 1 can only
delete the matching terminal letter. This is the terminal action in §5. -/
theorem deleteLetter_one_snoc (b left x : ℕ) (u : Word)
    (hl : left ≠ 1) (hx : x ≠ 1) (hu : ∀ a ∈ u, a ≠ 1) :
    deleteLetter 1 b left (u ++ [x]) = if x = b then [(1, u)] else [] := by
  induction u generalizing left with
  | nil =>
    by_cases h : x = b
    · subst b
      simp [deleteLetter, edge, hl, hx]
    · simp [deleteLetter, edge, hl, hx, h]
  | cons a u ih =>
    have ha := hu a List.mem_cons_self
    have ht : ∀ y ∈ u, y ≠ 1 := fun y hy => hu y (List.mem_cons_of_mem _ hy)
    have hnext : (u ++ [x]).headD 1 ≠ 1 := by
      cases u with
      | nil => simpa using hx
      | cons y u => simpa using ht y List.mem_cons_self
    have hright : edge 1 b a ((u ++ [x]).headD 1) = 0 := by
      simp only [edge, ha, hnext, false_and, and_false, or_self, if_false]
    have hleft : edge 1 b left a = 0 := by simp [edge, hl, ha]
    simp only [List.cons_append, deleteLetter, hright, hleft, Int.sub_self, ih a ha ht]
    by_cases h : x = b <;> simp [h]

private theorem deleteLetter_zero_interior (a left : ℕ) (u : Word) (hl : left ≠ 0)
    (hu : ∀ b ∈ u, b ≠ 0) : deleteLetter a 0 left u = [] := by
  induction u generalizing left with
  | nil => rfl
  | cons x xs ih =>
    have hx := hu x List.mem_cons_self
    have ht : ∀ y ∈ xs, y ≠ 0 := fun y hy => hu y (List.mem_cons_of_mem _ hy)
    have hnext : xs.headD 1 ≠ 0 := by
      cases xs with
      | nil => decide
      | cons y u => simpa using ht y List.mem_cons_self
    have hright : edge a 0 x (xs.headD 1) = 0 := by
      simp only [edge, hx, hnext, and_false, false_and, or_self, if_false]
    have hleft : edge a 0 left x = 0 := by simp [edge, hl, hx]
    simp only [deleteLetter, hright, hleft, Int.sub_self, ih x hx ht]
    rfl

/-- The other boundary action in §5, on words without zero. -/
theorem deleteLetter_zero_cons (a x : ℕ) (u : Word) (hx : x ≠ 0)
    (hu : ∀ b ∈ u, b ≠ 0) :
    deleteLetter a 0 0 (x :: u) = if x = a then [(-1, u)] else [] := by
  have hnext : u.headD 1 ≠ 0 := by
    cases u with
    | nil => decide
    | cons y t => simpa using hu y List.mem_cons_self
  have hright : edge a 0 x (u.headD 1) = 0 := by
    simp only [edge, hx, hnext, and_false, false_and, or_self, if_false]
  have hleft : edge a 0 0 x = if x = a then 1 else 0 := by
    simp [edge, hx]
  simp only [deleteLetter, hright, hleft, deleteLetter_zero_interior a x u hx hu]
  by_cases h : x = a <;> simp [h]

/-- The exact first equality of (4.1) in Hirose's doubling lemma. -/
theorem deleteLetter_one_aux_doubled (a : ℕ) (ha : a ≠ 0) (w : Word) :
    deleteLetter 1 a 0 (w.flatMap (fun x => [x, 0])) = [] := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp [deleteLetter, edge, Ne.symm ha, ih]

theorem phiTensor_on_zero_aux (w : Word)
    (hh : w.headD 2 = 2) (hw : ∀ a ∈ w, a = 0 ∨ a = 2) :
    phiTensor w.length w = [(1, [], w)] := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton u a ih =>
    have ha := hw a (by simp)
    have hletters : ∀ b ∈ u, b = 0 ∨ b = 2 := fun b hb => hw b (List.mem_append_left _ hb)
    have hno1 (b : ℕ) (hb : b ∈ u) : b ≠ 1 := by rcases hletters b hb with rfl | rfl <;> decide
    have ha1 : a ≠ 1 := by rcases ha with rfl | rfl <;> decide
    have hhead : u.headD 2 = 2 := by
      cases u with
      | nil => rfl
      | cons b u => exact hh
    have hmem : 2 ∈ u ++ [a] := by
      rw [← hh]
      cases u <;> simp
    have hct : constantTerm (u ++ [a]) = [] := by
      unfold constantTerm
      have hnot : ¬(u ++ [a]).all (· < 2) := by
        intro hall
        have hbad := List.all_eq_true.mp hall 2 hmem
        simp at hbad
      rw [if_neg hnot]
    simp only [List.length_append, List.length_singleton, phiTensor, phiTensorFor, hct, List.nil_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [deleteLetter_one_snoc 0 0 a u (by decide) ha1 hno1,
      deleteLetter_one_snoc 2 0 a u (by decide) ha1 hno1]
    rcases ha with rfl | rfl <;> simp [ih hhead hletters]

theorem phiShuffle_on_zero_aux (w : Word)
    (hh : w.headD 2 = 2) (hw : ∀ a ∈ w, a = 0 ∨ a = 2) :
    phiShuffle w = [(1, w)] := by
  rw [phiShuffle, phiTensor_on_zero_aux w hh hw]
  simp [shuffle, shuffleAux]

end ZagierConfluence

namespace ZagierConfluence

/-- Delete an inserted zero from a doubled word. The coefficient is the
indicator of a 1 on its right minus that on its left. -/
def deleteInsertedZero : Word → Terms
  | [] => []
  | a :: w =>
    let c : ℤ := (if w.headD 1 = 1 then 1 else 0) - (if a = 1 then 1 else 0)
    (if c = 0 then [] else [(c, a :: w.flatMap fun b => [b, 0])]) ++
      (deleteInsertedZero w).map (fun (d, v) => (d, a :: 0 :: v))

/-- The first of the two deletions in (4.2) removes inserted zeros only,
with the exact signed coefficients needed for cancellation in the next step. -/
theorem deleteLetter_one_zero_doubled (w : Word) :
    deleteLetter 1 0 0 (w.flatMap (fun a => [a, 0])) = deleteInsertedZero w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have hhead : (w.flatMap (fun b => [b, 0])).headD 1 = w.headD 1 := by
      cases w <;> rfl
    have hleft (b : ℕ) : edge 1 0 0 b = if b = 1 then 1 else 0 := by simp [edge]
    have hright (b : ℕ) : edge 1 0 b 0 = if b = 1 then 1 else 0 := by simp [edge]
    rw [List.flatMap_cons]
    change deleteLetter 1 0 0 (a :: 0 :: w.flatMap (fun b => [b, 0])) = _
    simp only [deleteLetter, List.headD_cons, hleft, hright, hhead, Int.sub_self,
      List.map_append, List.map_map, Function.comp_def, ih, deleteInsertedZero]
    generalize ((if w.headD 1 = 1 then 1 else 0) - (if a = 1 then 1 else 0) : ℤ) = c
    by_cases hc : c = 0 <;> simp [hc]

end ZagierConfluence

namespace ZagierConfluence

/-- Evaluate a finite word expression modulo two against any word function. -/
def parityEval {α : Type*} (f : α → ZMod 2) : List (ℤ × α) → ZMod 2
  | [] => 0
  | (c, w) :: terms => (c : ZMod 2) * f w + parityEval f terms

private theorem parityEval_append {α : Type*} (f : α → ZMod 2) (left right : List (ℤ × α)) :
    parityEval f (left ++ right) = parityEval f left + parityEval f right := by
  induction left with
  | nil => simp [parityEval]
  | cons term terms ih =>
    rcases term with ⟨c, w⟩
    simp [parityEval, ih, add_assoc]

private theorem parityEval_prefix (f : Word → ZMod 2) (a : ℕ) (terms : Terms) :
    parityEval f (terms.map (fun (c, w) => (c, a :: w))) =
      parityEval (fun w => f (a :: w)) terms := by
  induction terms with
  | nil => rfl
  | cons term terms ih =>
    rcases term with ⟨c, w⟩
    simp [parityEval, ih]

private theorem parityEval_weighted_map {α β : Type*} (f : β → ZMod 2) (g : α → β)
    (c : ℤ) (terms : List (ℤ × α)) :
    parityEval f (terms.map (fun (d, w) => (c * d, g w))) =
      (c : ZMod 2) * parityEval (fun w => f (g w)) terms := by
  induction terms with
  | nil => simp [parityEval]
  | cons term terms ih =>
    rcases term with ⟨d, w⟩
    simp only [List.map_cons, parityEval, Int.cast_mul, ih, mul_add, mul_assoc]

theorem parityEval_linearMapTerms (f : Word → ZMod 2) (op : Word → Terms)
    (terms : Terms) :
    parityEval f (linearMapTerms op terms) = parityEval (fun w => parityEval f (op w)) terms := by
  induction terms with
  | nil => rfl
  | cons term terms ih =>
    rcases term with ⟨c, w⟩
    simp only [linearMapTerms, List.flatMap_cons, parityEval_append, parityEval] at ih ⊢
    rw [show parityEval f ((op w).map (fun (d, u) => (c * d, u))) =
      (c : ZMod 2) * parityEval f (op w) from parityEval_weighted_map f id c (op w)]
    rw [ih]

theorem parityEval_coefficient (terms : Terms) (w : Word) :
    parityEval (fun v => if v = w then 1 else 0) terms =
      (coefficient terms w : ZMod 2) := by
  induction terms with
  | nil => simp [coefficient, parityEval]
  | cons term terms ih =>
    rcases term with ⟨c, v⟩
    change (c : ZMod 2) * (if v = w then 1 else 0) + _ =
      (((if v = w then c else 0) + coefficient terms w : ℤ) : ZMod 2)
    rw [Int.cast_add, ih]
    by_cases h : v = w <;> simp [h]

private def modEdge (b x y : ℕ) : ZMod 2 := (edge 1 b x y : ZMod 2)

private theorem modEdge_sym (b x y : ℕ) : modEdge b x y = modEdge b y x := by
  simp [modEdge, edge, and_comm, or_comm]

private theorem modEdge_zero_left (a : ℕ) :
    modEdge 0 0 a = if a = 1 then 1 else 0 := by
  by_cases h : a = 1 <;> simp [modEdge, edge, h]

private theorem modEdge_zero_right (a : ℕ) :
    modEdge 0 a 0 = if a = 1 then 1 else 0 := by
  rw [modEdge_sym, modEdge_zero_left]

private theorem modEdge_zero_aux (b x : ℕ) (hb : b ≠ 0) : modEdge b 0 x = 0 := by
  simp [modEdge, edge, Ne.symm hb]

/-- Evaluation after the deletion operator with labels `1, b`. -/
private def derivativeEval (b left : ℕ) : Word → (Word → ZMod 2) → ZMod 2
  | [], _ => 0
  | a :: w, f =>
    (modEdge b a (w.headD 1) - modEdge b left a) * f w +
      derivativeEval b a w (fun v => f (a :: v))

private theorem derivativeEval_eq (b left : ℕ) (w : Word) (f : Word → ZMod 2) :
    parityEval f (deleteLetter 1 b left w) = derivativeEval b left w f := by
  induction w generalizing left f with
  | nil => rfl
  | cons a w ih =>
    simp only [deleteLetter, parityEval_append, parityEval_prefix, ih, derivativeEval]
    by_cases h : edge 1 b a (w.headD 1) - edge 1 b left a = 0
    · rw [if_pos h]
      simp only [parityEval, modEdge, ← Int.cast_sub, h, Int.cast_zero, zero_mul, zero_add]
    · rw [if_neg h]
      simp [parityEval, modEdge, Int.cast_sub]

private theorem derivativeEval_linear (b left : ℕ) (w : Word) (c : ZMod 2)
    (f g : Word → ZMod 2) :
    derivativeEval b left w (fun v => c * f v + g v) =
      c * derivativeEval b left w f + derivativeEval b left w g := by
  induction w generalizing left f g with
  | nil => simp [derivativeEval]
  | cons a w ih =>
    simp only [derivativeEval, ih]
    ring

private theorem derivativeEval_split (b a x : ℕ) (w : Word) (f : Word → ZMod 2) :
    derivativeEval b 0 (a :: x :: w) f =
      (modEdge b a x - modEdge b 0 a) * f (x :: w) +
      (modEdge b 0 x - modEdge b a x) * f (a :: w) +
      derivativeEval b 0 (x :: w) (fun v => f (a :: v)) := by
  simp only [derivativeEval, List.headD_cons]
  ring

/-- Doubling inserts one zero after every letter. -/
def doubleWord (w : Word) : Word := w.flatMap fun a => [a, 0]

@[simp] theorem doubleWord_nil : doubleWord [] = [] := rfl

@[simp] theorem doubleWord_cons (a : ℕ) (w : Word) :
    doubleWord (a :: w) = a :: 0 :: doubleWord w := rfl

private theorem doubleWord_head (w : Word) : (doubleWord w).headD 1 = w.headD 1 := by
  cases w <;> rfl

private theorem derivativeEval_prefix_pair (b a : ℕ) (v : Word) (f : Word → ZMod 2) :
    derivativeEval b 0 (a :: 0 :: v) f =
      (modEdge b 0 (v.headD 1) - modEdge b a 0) * f (a :: v) +
      derivativeEval b 0 v (fun t => f (a :: 0 :: t)) := by
  simp only [derivativeEval, List.headD_cons, modEdge_sym b a 0, sub_self, zero_mul, zero_add]

private theorem derivativeEval_double_step (b a : ℕ) (w : Word) (f : Word → ZMod 2) :
    derivativeEval b 0 (doubleWord (a :: w)) f =
      (modEdge b 0 (w.headD 1) - modEdge b a 0) * f (a :: doubleWord w) +
      derivativeEval b 0 (doubleWord w) (fun v => f (a :: 0 :: v)) := by
  rw [doubleWord_cons, derivativeEval_prefix_pair, doubleWord_head]

private theorem derivativeEval_double_congr (b : ℕ) (w : Word) (f g : Word → ZMod 2)
    (h : ∀ v, v.headD 1 = w.headD 1 → f v = g v) :
    derivativeEval b 0 (doubleWord w) f = derivativeEval b 0 (doubleWord w) g := by
  induction w generalizing f g with
  | nil => rfl
  | cons a w ih =>
    rw [derivativeEval_double_step, derivativeEval_double_step, h (a :: doubleWord w) rfl]
    rw [ih _ _ (fun v _ => h (a :: 0 :: v) rfl)]

private theorem derivativeEval_double_aux (b : ℕ) (hb : b ≠ 0) (w : Word)
    (f : Word → ZMod 2) : derivativeEval b 0 (doubleWord w) f = 0 := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih =>
    rw [derivativeEval_double_step, modEdge_sym b a 0]
    simp [modEdge_zero_aux _ _ hb, ih]

private theorem derivativeEval_double_twice_step (b a : ℕ) (w : Word)
    (f : Word → ZMod 2) :
    derivativeEval 0 0 (doubleWord (a :: w)) (fun v => derivativeEval b 0 v f) =
      (modEdge 0 0 (w.headD 1) - modEdge 0 a 0) * derivativeEval b 0 (a :: doubleWord w) f +
      (modEdge b 0 (w.headD 1) - modEdge b a 0) *
        derivativeEval 0 0 (doubleWord w) (fun v => f (a :: v)) +
      derivativeEval 0 0 (doubleWord w) (fun v => derivativeEval b 0 v (fun t => f (a :: 0 :: t))) := by
  have hp := derivativeEval_double_congr 0 w
    (fun v => derivativeEval b 0 (a :: 0 :: v) f)
    (fun v => (modEdge b 0 (w.headD 1) - modEdge b a 0) * f (a :: v) +
      derivativeEval b 0 v (fun t => f (a :: 0 :: t)))
    (fun v hv => by rw [derivativeEval_prefix_pair, hv])
  rw [derivativeEval_double_step, hp, derivativeEval_linear, add_assoc]

private theorem derivativeEval_cross_terms (b a x : ℕ) (w : Word) (f : Word → ZMod 2) :
    (modEdge 0 0 x - modEdge 0 a 0) * derivativeEval b 0 (doubleWord w) f +
    (modEdge b 0 x - modEdge b a 0) * derivativeEval 0 0 (doubleWord w) f = 0 := by
  by_cases hb : b = 0
  · subst b
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  · rw [derivativeEval_double_aux b hb, modEdge_sym b a 0,
      modEdge_zero_aux b a hb, modEdge_zero_aux b x hb]
    simp

private theorem derivativeEval_local_pair (b a x : ℕ) (w : Word) (f : Word → ZMod 2) :
    (modEdge 0 0 x - modEdge 0 a 0) *
      ((modEdge b a x - modEdge b 0 a) * f (x :: 0 :: w) +
        (modEdge b 0 x - modEdge b a x) * f (a :: 0 :: w)) =
    (modEdge b a x - modEdge b 0 a) * f (x :: 0 :: w) +
      (modEdge b 0 x - modEdge b a x) * f (a :: 0 :: w) := by
  by_cases ha : a = 1
  · by_cases hx : x = 1
    · subst a
      subst x
      simp only [modEdge_zero_left, modEdge_zero_right, sub_self, zero_mul]
      ring
    · simp [modEdge_zero_left, modEdge_zero_right, ha, hx, show -(1 : ZMod 2) = 1 by decide]
  · by_cases hx : x = 1
    · simp [modEdge_zero_left, modEdge_zero_right, ha, hx]
    · simp [modEdge, edge, ha, hx]

private theorem derivativeEval_double_twice (b : ℕ) (w : Word)
    (hw : w.getLastD 0 ≠ 1) (f : Word → ZMod 2) :
    derivativeEval 0 0 (doubleWord w) (fun v => derivativeEval b 0 v f) =
      derivativeEval b 0 w (fun v => f (doubleWord v)) := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih =>
    have htail : w.getLastD 0 ≠ 1 := by
      cases w with
      | nil => decide
      | cons x xs => simpa using hw
    rw [derivativeEval_double_twice_step, ih htail]
    cases w with
    | nil =>
      have ha : a ≠ 1 := hw
      simp [derivativeEval, modEdge_zero_left, modEdge_zero_right, ha]
    | cons x xs =>
      rw [doubleWord_cons, derivativeEval_split b a x (0 :: doubleWord xs) f,
        derivativeEval_split b a x xs (fun v => f (doubleWord v))]
      simp only [List.headD_cons, doubleWord_cons]
      have hc := derivativeEval_cross_terms b a x (x :: xs) (fun v => f (a :: v))
      simp only [doubleWord_cons] at hc
      linear_combination derivativeEval_local_pair b a x (doubleWord xs) f + hc

/-- Both identities of (4.2) hold on words whose last letter is not 1.
The second deletion uses labels `1, b`, so `b = 0` gives the first identity. -/
theorem parityEval_deleteLetter_double_twice (b : ℕ) (w : Word)
    (hw : w.getLastD 0 ≠ 1) (f : Word → ZMod 2) :
    parityEval f (linearMapTerms (deleteLetter 1 b 0) (deleteLetter 1 0 0 (doubleWord w))) =
      parityEval (fun v => f (doubleWord v)) (deleteLetter 1 b 0 w) := by
  simpa only [parityEval_linearMapTerms, derivativeEval_eq] using
    derivativeEval_double_twice b w hw f

theorem coefficient_deleteLetter_double_twice (b : ℕ) (w u : Word)
    (hw : w.getLastD 0 ≠ 1) :
    (coefficient (linearMapTerms (deleteLetter 1 b 0)
      (deleteLetter 1 0 0 (doubleWord w))) u : ZMod 2) =
    (coefficient (linearMapTerms (fun v => [(1, doubleWord v)])
      (deleteLetter 1 b 0 w)) u : ZMod 2) := by
  rw [← parityEval_coefficient, ← parityEval_coefficient, parityEval_deleteLetter_double_twice b w hw]
  simp only [parityEval_linearMapTerms, parityEval,
    Int.cast_one, one_mul, add_zero]

end ZagierConfluence

namespace ZagierConfluence

private theorem derivativeEval_zero (b left : ℕ) (w : Word) :
    derivativeEval b left w (fun _ => 0) = 0 := by
  induction w generalizing left with
  | nil => rfl
  | cons a w ih => simp [derivativeEval, ih]

private theorem modEdge_binary (a b : ℕ) (ha : a < 2) (hb : b < 2) :
    modEdge 0 a b = if a = b then 0 else 1 := by
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  all_goals
    obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
    all_goals decide

/-- Equal-letter edge contributions cancel in pairs on binary words.
The boundary at the right contributes only when the last letter is 1. -/
private theorem derivativeEval_binary (left : ℕ) (w : Word) (f : Word → ZMod 2)
    (hl : left < 2) (hw : ∀ a ∈ w, a < 2) (hlast : w.getLastD 0 ≠ 1) :
    derivativeEval 0 left w f =
      match w with
      | [] => 0
      | a :: v => if a = left then f v else 0 := by
  induction w generalizing left f with
  | nil => rfl
  | cons a w ih =>
    have ha := hw a List.mem_cons_self
    have ht (x : ℕ) (hx : x ∈ w) : x < 2 := hw x (List.mem_cons_of_mem _ hx)
    cases w with
    | nil =>
      have ha1 : a ≠ 1 := hlast
      simp only [derivativeEval, List.headD_nil, modEdge_binary a 1 ha (by decide),
        modEdge_binary _ _ hl ha, ha1, if_false, add_zero]
      by_cases h : a = left
      · subst left
        simp
      · simp [h, Ne.symm h]
    | cons b t =>
      have hb := ht b List.mem_cons_self
      have hlast' : (b :: t).getLastD 0 ≠ 1 := by simpa using hlast
      rw [derivativeEval, ih _ _ ha ht hlast']
      simp only [List.headD_cons, modEdge_binary _ _ ha hb, modEdge_binary _ _ hl ha]
      by_cases hab : a = b
      · subst b
        by_cases h : a = left
        · subst left
          simp
        · simp [h, Ne.symm h, show -(1 : ZMod 2) = 1 by decide, ← two_mul,
            show (2 : ZMod 2) = 0 by decide]
      · by_cases h : a = left
        · subst left
          simp [hab, Ne.symm hab]
        · simp [hab, Ne.symm hab, h, Ne.symm h]

private theorem modEdge_delete_aux (a x : ℕ) (ha : ¬a < 2) :
    modEdge 0 a x = 0 := by
  have ha0 : a ≠ 0 := by omega
  have ha1 : a ≠ 1 := by omega
  simp [modEdge, edge, ha0, ha1]

private theorem derivativeEval_constant_of_aux (left : ℕ) (w : Word)
    (f : Word → ZMod 2) (hw : w.all (· < 2) = false) :
    derivativeEval 0 left w (fun v => if v.all (· < 2) then f v else 0) = 0 := by
  induction w generalizing left f with
  | nil => contradiction
  | cons a w ih =>
    by_cases ha : a < 2
    · have ha' : decide (a < 2) = true := decide_eq_true ha
      have ht : w.all (· < 2) = false := by
        simpa only [List.all_cons, ha', Bool.true_and] using hw
      simp only [derivativeEval, ht, Bool.false_eq_true, if_false, mul_zero, zero_add,
        List.all_cons, ha', Bool.true_and]
      exact ih a (fun v => f (a :: v)) ht
    · have ha' : decide (a < 2) = false := decide_eq_false ha
      simp only [derivativeEval, modEdge_delete_aux _ _ ha,
        modEdge_sym 0 left a, sub_self, zero_mul, zero_add, List.all_cons, ha',
        Bool.false_and, Bool.false_eq_true, if_false, derivativeEval_zero]

private theorem doubleWord_lastD (w : Word) : (doubleWord w).getLastD 0 = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b t => simpa using ih

@[simp] theorem doubleWord_all_binary (w : Word) :
    (doubleWord w).all (· < 2) = w.all (· < 2) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [doubleWord_cons, List.all_cons, show decide (0 < 2) = true by decide,
      Bool.true_and, ih]

/-- The constant-term equality of (4.1), evaluated modulo two. -/
theorem parityEval_constant_double (w : Word) (hfirst : w.headD 1 ≠ 0)
    (f : Word → ZMod 2) :
    parityEval (fun v => if v.all (· < 2) then f v else 0)
      (deleteLetter 1 0 0 (doubleWord w)) = 0 := by
  rw [derivativeEval_eq]
  cases hb : (doubleWord w).all (· < 2)
  · exact derivativeEval_constant_of_aux 0 _ f hb
  · have hbin (a : ℕ) (ha : a ∈ doubleWord w) : a < 2 :=
      of_decide_eq_true (List.all_eq_true.mp hb a ha)
    have hlast : (doubleWord w).getLastD 0 ≠ 1 := by rw [doubleWord_lastD]; decide
    rw [derivativeEval_binary 0 _ _ (by decide) hbin hlast]
    cases w with
    | nil => rfl
    | cons a w =>
      have ha : a ≠ 0 := hfirst
      simp [ha]

private theorem edge_swap (a b x y : ℕ) : edge a b x y = edge a b y x := by
  simp [edge, and_comm, or_comm]

private theorem deleteLetter_preserves_first (b : ℕ) (w : Word)
    (hw : w.headD 1 ≠ 0) {c : ℤ} {v : Word}
    (hv : (c, v) ∈ deleteLetter 1 b 0 w) : v.headD 1 ≠ 0 := by
  cases w with
  | nil => simp [deleteLetter] at hv
  | cons a w =>
    have ha : a ≠ 0 := hw
    simp only [deleteLetter, List.mem_append] at hv
    rcases hv with h | h
    · split at h
      · simp at h
      · rename_i hne
        simp only [List.mem_singleton, Prod.mk.injEq] at h
        rw [h.2]
        intro h0
        exact hne (by rw [h0, edge_swap 1 b a 0, sub_self])
    · rcases List.mem_map.mp h with ⟨⟨d, u⟩, _, hu⟩
      cases hu
      exact ha

private theorem deleteLetter_preserves_last (b left : ℕ) (w : Word)
    (hw : w.getLastD 0 ≠ 1) {c : ℤ} {v : Word}
    (hv : (c, v) ∈ deleteLetter 1 b left w) : v.getLastD 0 ≠ 1 := by
  induction w generalizing left c v with
  | nil => simp [deleteLetter] at hv
  | cons a w ih =>
    have ht : w.getLastD 0 ≠ 1 := by
      cases w with
      | nil => decide
      | cons x xs => simpa using hw
    simp only [deleteLetter, List.mem_append] at hv
    rcases hv with h | h
    · split at h
      · simp at h
      · simp only [List.mem_singleton, Prod.mk.injEq] at h
        rw [h.2]
        exact ht
    · rcases List.mem_map.mp h with ⟨⟨d, u⟩, hm, hu⟩
      cases hu
      cases u with
      | cons x xs => simpa using ih a ht hm
      | nil =>
        change a ≠ 1
        intro ha
        subst a
        have hlen := deleteLetter_length 1 b 1 w hm
        obtain ⟨x, rfl⟩ : ∃ x, w = [x] := by
          cases w with
          | nil => simp at hlen
          | cons x t =>
            have ht : t.length = 0 := by simpa using hlen.symm
            exact ⟨x, by simp [List.length_eq_zero_iff.mp ht]⟩
        simp [deleteLetter, edge_swap 1 b x 1] at hm

private theorem parityEval_zero {α : Type*} (terms : List (ℤ × α)) :
    parityEval (fun _ => 0) terms = 0 := by
  induction terms with
  | nil => rfl
  | cons term terms ih =>
    rcases term with ⟨c, v⟩
    simp [parityEval, ih]

private theorem parityEval_add {α : Type*} (f g : α → ZMod 2) (terms : List (ℤ × α)) :
    parityEval (fun v => f v + g v) terms = parityEval f terms + parityEval g terms := by
  induction terms with
  | nil => simp [parityEval]
  | cons term terms ih =>
    rcases term with ⟨c, v⟩
    simp only [parityEval, ih]
    ring

private theorem parityEval_sum {α β : Type*} (fs : β → α → ZMod 2)
    (labels : List β) (terms : List (ℤ × α)) :
    parityEval (fun v => (labels.map (fun b => fs b v)).sum) terms =
      (labels.map (fun b => parityEval (fs b) terms)).sum := by
  induction labels with
  | nil => simp [parityEval_zero]
  | cons b labels ih => simp only [List.map_cons, List.sum_cons, parityEval_add, ih]

private theorem parityEval_flatMap {α β : Type*} (f : α → ZMod 2) (op : β → List (ℤ × α))
    (labels : List β) :
    parityEval f (labels.flatMap op) = (labels.map (fun b => parityEval f (op b))).sum := by
  induction labels with
  | nil => rfl
  | cons b labels ih => simp only [List.flatMap_cons, parityEval_append, ih, List.map_cons, List.sum_cons]

private theorem parityEval_congr_mem {α : Type*} {f g : α → ZMod 2} (terms : List (ℤ × α))
    (h : ∀ c v, (c, v) ∈ terms → f v = g v) : parityEval f terms = parityEval g terms := by
  induction terms with
  | nil => rfl
  | cons term terms ih =>
    rcases term with ⟨c, v⟩
    rw [parityEval, parityEval, h c v (by simp)]
    rw [ih (fun d u hu => h d u (List.mem_cons_of_mem _ hu))]

private def tensorParityEval (labels : List ℕ) (fuel : ℕ) (w : Word)
    (f : Word × Word → ZMod 2) : ZMod 2 :=
  parityEval f (phiTensorFor labels fuel w)

private theorem parityEval_tensor_step (labels : List ℕ) (fuel b : ℕ) (terms : Terms)
    (f : Word × Word → ZMod 2) :
    parityEval f (terms.flatMap fun (c, u) =>
      (phiTensorFor labels fuel u).map fun (d, v, t) => (c * d, v, t ++ [b])) =
    parityEval (fun u => tensorParityEval labels fuel u (fun (v, t) => f (v, t ++ [b]))) terms := by
  induction terms with
  | nil => rfl
  | cons term terms ih =>
    rcases term with ⟨c, u⟩
    simp only [List.flatMap_cons, parityEval_append, parityEval, ih, tensorParityEval]
    rw [show parityEval f ((phiTensorFor labels fuel u).map (fun (d, v, t) => (c * d, v, t ++ [b]))) =
      (c : ZMod 2) * parityEval (fun (v, t) => f (v, t ++ [b])) (phiTensorFor labels fuel u) from
        parityEval_weighted_map f (fun (v, t) => (v, t ++ [b])) c (phiTensorFor labels fuel u)]

private theorem tensorParityEval_succ (labels : List ℕ) (fuel : ℕ) (w : Word)
    (f : Word × Word → ZMod 2) :
    tensorParityEval labels (fuel + 1) w f =
      (if w.all (· < 2) then f (w, []) else 0) +
      (parityEval (fun u => tensorParityEval labels fuel u (fun (v, t) => f (v, t ++ [0])))
          (deleteLetter 1 0 0 w) +
        (labels.map (fun b => parityEval
          (fun u => tensorParityEval labels fuel u (fun (v, t) => f (v, t ++ [b])))
          (deleteLetter 1 b 0 w))).sum) := by
  unfold tensorParityEval
  rw [phiTensorFor, parityEval_append, parityEval_flatMap]
  simp only [List.map_cons, List.sum_cons, parityEval_tensor_step, tensorParityEval]
  congr 1
  unfold constantTerm
  split <;> simp [parityEval]

private theorem doubleWord_append (u v : Word) : doubleWord (u ++ v) = doubleWord u ++ doubleWord v := by
  simp [doubleWord, List.flatMap_append]

private theorem tensorParityEval_double (labels : List ℕ) (hlabels : 0 ∉ labels) (fuel : ℕ) (w : Word)
    (hlen : w.length ≤ fuel) (hfirst : w.headD 1 ≠ 0) (hlast : w.getLastD 0 ≠ 1)
    (f : Word × Word → ZMod 2) :
    tensorParityEval labels (2 * fuel) (doubleWord w) f =
      tensorParityEval labels fuel w (fun (u, v) => f (doubleWord u, doubleWord v)) := by
  induction fuel generalizing w f with
  | zero =>
    have hw : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    subst w
    rfl
  | succ fuel ih =>
    have hproject (b : ℕ) :
        parityEval (fun u => tensorParityEval labels (2 * fuel) (doubleWord u)
          (fun (v, t) => f (v, t ++ [b, 0]))) (deleteLetter 1 b 0 w) =
        parityEval (fun u => tensorParityEval labels fuel u
          (fun (v, t) => f (doubleWord v, doubleWord (t ++ [b])))) (deleteLetter 1 b 0 w) := by
      apply parityEval_congr_mem
      intro c u hu
      have hlen' := deleteLetter_length 1 b 0 w hu
      rw [ih u (by omega) (deleteLetter_preserves_first b w hfirst hu)
        (deleteLetter_preserves_last b 0 w hlast hu)]
      simp only [doubleWord_append, doubleWord_cons, doubleWord_nil]
    have haux (n : ℕ) :
        (labels.map (fun b => parityEval
          (fun u => tensorParityEval labels n u (fun (v, t) => f (v, t ++ [b])))
          (deleteLetter 1 b 0 (doubleWord w)))).sum = 0 := by
      rw [show List.map _ labels = labels.map (fun _ => (0 : ZMod 2)) from
        List.map_congr_left (fun b hb => by
          have hb0 : b ≠ 0 := fun he => hlabels (he ▸ hb)
          rw [show deleteLetter 1 b 0 (doubleWord w) = [] from
            deleteLetter_one_aux_doubled b hb0 w]
          rfl)]
      simp
    rw [show 2 * (fuel + 1) = 2 * fuel + 1 + 1 by omega]
    rw [tensorParityEval_succ labels (2 * fuel + 1), haux (2 * fuel + 1), add_zero]
    simp only [tensorParityEval_succ, doubleWord_all_binary, doubleWord_nil]
    simp only [parityEval_add, parityEval_constant_double _ hfirst, zero_add, parityEval_sum]
    simp only [← parityEval_linearMapTerms, parityEval_deleteLetter_double_twice _ _ hlast]
    simp only [List.append_assoc, List.singleton_append, hproject]

/-- The tensor doubling identity (4.3) for any list of auxiliary labels. -/
theorem phiTensor_double_parity (labels : List ℕ) (hlabels : 0 ∉ labels)
    (w : Word) (hfirst : w.headD 1 ≠ 0)
    (hlast : w.getLastD 0 ≠ 1) (f : Word × Word → ZMod 2) :
    parityEval f (phiTensorFor labels (doubleWord w).length (doubleWord w)) =
      parityEval (fun (u, v) => f (doubleWord u, doubleWord v)) (phiTensorFor labels w.length w) := by
  have hl : (doubleWord w).length = 2 * w.length := by
    clear hfirst hlast f
    induction w with
    | nil => rfl
    | cons a w ih =>
      simp only [doubleWord_cons, List.length_cons, ih]
      omega
  rw [hl]
  exact tensorParityEval_double labels hlabels w.length w le_rfl hfirst hlast f

end ZagierConfluence

namespace ZagierConfluence

private def collapseLabel (a : ℕ) : ℕ := min a 2

private theorem collapseLabel_zero (a : ℕ) : collapseLabel a = 0 ↔ a = 0 := by
  unfold collapseLabel
  omega

private theorem collapseLabel_one (a : ℕ) : collapseLabel a = 1 ↔ a = 1 := by
  unfold collapseLabel
  omega

private theorem collapseLabel_two (a : ℕ) : collapseLabel a = 2 ↔ 2 ≤ a := by
  unfold collapseLabel
  omega

private def collapseWord (w : Word) : Word := w.map collapseLabel

private theorem collapseWord_cons (a : ℕ) (w : Word) :
    collapseWord (a :: w) = collapseLabel a :: collapseWord w := rfl

private theorem collapseWord_head (w : Word) :
    (collapseWord w).headD 1 = collapseLabel (w.headD 1) := by
  cases w <;> rfl

private theorem modEdge_collapse_zero (x y : ℕ) :
    modEdge 0 (collapseLabel x) (collapseLabel y) = modEdge 0 x y := by
  simp only [modEdge, edge, collapseLabel_zero, collapseLabel_one]

private theorem sum_label_indicator (labels : List ℕ) (hn : labels.Nodup) (x : ℕ) :
    (labels.map (fun a => if x = a then (1 : ZMod 2) else 0)).sum =
      if x ∈ labels then 1 else 0 := by
  induction labels with
  | nil => simp
  | cons a labels ih =>
    obtain ⟨ha, hn'⟩ := List.nodup_cons.mp hn
    by_cases h : x = a
    · subst x
      simp [ih hn', ha]
    · simp [ih hn', h]

private theorem modEdge_collapse_aux_one (labels : List ℕ) (hn : labels.Nodup)
    (hlabels : ∀ a ∈ labels, 2 ≤ a) (x : ℕ) (hx : x < 2 ∨ x ∈ labels) :
    modEdge 2 (collapseLabel 1) (collapseLabel x) =
      (labels.map (fun b => modEdge b 1 x)).sum := by
  have hm : (labels.map (fun b => modEdge b 1 x)) =
      labels.map (fun b => if x = b then 1 else 0) := by
    apply List.map_congr_left
    intro b hb
    have hb' := hlabels b hb
    have hne : 1 ≠ b := by omega
    by_cases h : x = b <;> simp [modEdge, edge, hne, h]
  have he : x ∈ labels ↔ 2 ≤ x := by
    refine ⟨hlabels x, ?_⟩
    intro h
    exact hx.resolve_left (by omega)
  rw [hm, sum_label_indicator labels hn]
  simp only [he]
  by_cases h : 2 ≤ x
  · have h₂ := (collapseLabel_two x).2 h
    simp [show collapseLabel 1 = 1 by decide, h₂, h, modEdge, edge]
  · simp [show collapseLabel 1 = 1 by decide, collapseLabel_two, h, modEdge, edge]

private theorem modEdge_collapse_aux (labels : List ℕ) (hn : labels.Nodup)
    (hlabels : ∀ a ∈ labels, 2 ≤ a) (x y : ℕ)
    (hx : x < 2 ∨ x ∈ labels) (hy : y < 2 ∨ y ∈ labels) :
    modEdge 2 (collapseLabel x) (collapseLabel y) =
      (labels.map (fun b => modEdge b x y)).sum := by
  by_cases hx' : x = 1
  · subst x
    exact modEdge_collapse_aux_one labels hn hlabels y hy
  · by_cases hy' : y = 1
    · subst y
      simp only [modEdge_sym _ (collapseLabel x) (collapseLabel 1), modEdge_sym _ x 1]
      exact modEdge_collapse_aux_one labels hn hlabels x hx
    · simp [modEdge, edge, collapseLabel_one, hx', hy']

private theorem derivativeEval_collapse_zero (left : ℕ) (w : Word) (f : Word → ZMod 2) :
    derivativeEval 0 (collapseLabel left) (collapseWord w) f =
      derivativeEval 0 left w (fun v => f (collapseWord v)) := by
  induction w generalizing left f with
  | nil => rfl
  | cons a w ih =>
    simp only [collapseWord_cons, derivativeEval, collapseWord_head, modEdge_collapse_zero, ih]

private theorem sum_sub_mul (labels : List ℕ) (g h : ℕ → ZMod 2) (c : ZMod 2) :
    ((labels.map g).sum - (labels.map h).sum) * c =
      (labels.map (fun b => (g b - h b) * c)).sum := by
  induction labels with
  | nil => simp
  | cons b t ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    ring

private theorem derivativeEval_collapse_aux (labels : List ℕ) (hn : labels.Nodup)
    (hlabels : ∀ a ∈ labels, 2 ≤ a) (left : ℕ) (hl : left < 2 ∨ left ∈ labels)
    (w : Word) (hw : ∀ a ∈ w, a < 2 ∨ a ∈ labels) (f : Word → ZMod 2) :
    derivativeEval 2 (collapseLabel left) (collapseWord w) f =
      (labels.map (fun b => derivativeEval b left w (fun v => f (collapseWord v)))).sum := by
  induction w generalizing left f with
  | nil =>
    simp only [collapseWord, List.map_nil, derivativeEval]
    simp
  | cons a w ih =>
    have ha := hw a List.mem_cons_self
    have ht (x : ℕ) (hx : x ∈ w) := hw x (List.mem_cons_of_mem _ hx)
    have hh : w.headD 1 < 2 ∨ w.headD 1 ∈ labels := by
      cases w with
      | nil => exact Or.inl (by decide)
      | cons x xs => exact ht x List.mem_cons_self
    simp only [collapseWord_cons, derivativeEval, collapseWord_head]
    rw [modEdge_collapse_aux labels hn hlabels _ _ ha hh,
      modEdge_collapse_aux labels hn hlabels _ _ hl ha,
      ih a ha ht, sum_sub_mul, List.sum_map_add]

private theorem deleteLetter_sublist (a b left : ℕ) (w : Word) {c : ℤ} {v : Word}
    (hv : (c, v) ∈ deleteLetter a b left w) : v.Sublist w := by
  induction w generalizing left c v with
  | nil => simp [deleteLetter] at hv
  | cons x w ih =>
    simp only [deleteLetter, List.mem_append] at hv
    rcases hv with h | h
    · split at h
      · simp at h
      · simp only [List.mem_singleton, Prod.mk.injEq] at h
        rw [h.2]
        exact (List.Sublist.refl w).cons x
    · obtain ⟨⟨d, u⟩, hu, hv⟩ := List.mem_map.mp h
      cases hv
      exact (ih x hu).cons_cons x

private theorem collapseWord_binary (w : Word) :
    (collapseWord w).all (· < 2) = w.all (· < 2) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have h : collapseLabel a < 2 ↔ a < 2 := by unfold collapseLabel; omega
    simp only [collapseWord_cons, List.all_cons, h, ih]

private theorem collapseWord_of_binary (w : Word) (h : w.all (· < 2) = true) :
    collapseWord w = w := by
  unfold collapseWord
  rw [show w.map collapseLabel = w.map id from List.map_congr_left (fun a ha => by
    have hlt : a < 2 := of_decide_eq_true (List.all_eq_true.mp h a ha)
    exact Nat.min_eq_left (by omega)), List.map_id]

private theorem tensorParityEval_zero_fuel (labels : List ℕ) (w : Word)
    (f : Word × Word → ZMod 2) :
    tensorParityEval labels 0 w f = if w.all (· < 2) then f (w, []) else 0 := by
  simp only [tensorParityEval, phiTensorFor, constantTerm]
  split <;> simp [parityEval]

private theorem collapseWord_const_value (w : Word) (f : Word × Word → ZMod 2) :
    (if (collapseWord w).all (· < 2) then f (collapseWord w, []) else 0) =
    (if w.all (· < 2) then f (w, []) else 0) := by
  rw [collapseWord_binary]
  split
  · rename_i h
    rw [collapseWord_of_binary w h]
  · rfl

private theorem tensorParityEval_collapse (labels : List ℕ) (hn : labels.Nodup)
    (hlabels : ∀ a ∈ labels, 2 ≤ a) (fuel : ℕ) (w : Word)
    (hw : ∀ a ∈ w, a < 2 ∨ a ∈ labels) (f : Word × Word → ZMod 2) :
    tensorParityEval [2] fuel (collapseWord w) f =
      tensorParityEval labels fuel w (fun (u, v) => f (u, collapseWord v)) := by
  induction fuel generalizing w f with
  | zero =>
    rw [tensorParityEval_zero_fuel, tensorParityEval_zero_fuel]
    exact collapseWord_const_value w f
  | succ fuel ih =>
    have hrec (b : ℕ) :
        parityEval (fun v => tensorParityEval [2] fuel (collapseWord v)
          (fun (p, t) => f (p, t ++ [collapseLabel b]))) (deleteLetter 1 b 0 w) =
        parityEval (fun v => tensorParityEval labels fuel v
          (fun (p, t) => f (p, collapseWord (t ++ [b])))) (deleteLetter 1 b 0 w) := by
      apply parityEval_congr_mem
      intro c v hv
      rw [ih v (fun a ha => hw a ((deleteLetter_sublist _ _ _ _ hv).subset ha))]
      simp [collapseWord, List.map_append]
    rw [tensorParityEval_succ, tensorParityEval_succ]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [collapseWord_const_value]
    congr 1
    apply congrArg₂ (· + ·)
    · simp only [derivativeEval_eq]
      have hzero := derivativeEval_collapse_zero 0 w
        (fun u => tensorParityEval [2] fuel u (fun (p, t) => f (p, t ++ [0])))
      simp only [show collapseLabel 0 = 0 by rfl] at hzero
      rw [hzero]
      simpa only [derivativeEval_eq, show collapseLabel 0 = 0 by rfl] using hrec 0
    · simp only [derivativeEval_eq]
      have haux := derivativeEval_collapse_aux labels hn hlabels 0 (Or.inl (by decide)) w hw
        (fun u => tensorParityEval [2] fuel u (fun (p, t) => f (p, t ++ [2])))
      simp only [show collapseLabel 0 = 0 by rfl] at haux
      rw [haux]
      congr 1
      apply List.map_congr_left
      intro b hb
      have hb₂ := (collapseLabel_two b).2 (hlabels b hb)
      simpa only [derivativeEval_eq, hb₂] using hrec b

/-- Collapsing all auxiliary labels to 2 commutes with the tensor projection
modulo two, with collapse on the second factor as in (8.1). -/
theorem phiTensor_collapse_parity (labels : List ℕ) (hn : labels.Nodup)
    (hlabels : ∀ a ∈ labels, 2 ≤ a) (w : Word) (hw : ∀ a ∈ w, a < 2 ∨ a ∈ labels)
    (f : Word × Word → ZMod 2) :
    parityEval f (phiTensor (collapseWord w).length (collapseWord w)) =
      parityEval (fun (u, v) => f (u, collapseWord v)) (phiTensorFor labels w.length w) := by
  have hlen : (collapseWord w).length = w.length := by simp [collapseWord]
  rw [hlen]
  exact tensorParityEval_collapse labels hn hlabels w.length w hw f

end ZagierConfluence

namespace ZagierConfluence

private theorem sum_select_label (labels : List ℕ) (hn : labels.Nodup) (b : ℕ)
    (g : ℕ → ZMod 2) :
    (labels.map (fun a => if a = b then g a else 0)).sum =
      if b ∈ labels then g b else 0 := by
  induction labels with
  | nil => simp
  | cons a labels ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hn
    by_cases h : a = b
    · subst a
      simp [ih ht, ha]
    · simp [ih ht, h, Ne.symm h]

private def terminalTest (b : ℕ) (f : Word × Word → ZMod 2) (p : Word × Word) : ZMod 2 :=
  if p.2.getLast? = some b then f (p.1, p.2.dropLast) else 0

/-- Removing the indicated last letter of the second tensor factor
selects exactly the terms from the corresponding first deletion. -/
theorem phiTensor_terminal_parity (labels : List ℕ) (hn : (0 :: labels).Nodup)
    (fuel b : ℕ) (hb : b ∈ (0 :: labels)) (w : Word) (f : Word × Word → ZMod 2) :
    parityEval (terminalTest b f) (phiTensorFor labels (fuel + 1) w) =
      parityEval (fun v => parityEval f (phiTensorFor labels fuel v)) (deleteLetter 1 b 0 w) := by
  change tensorParityEval labels (fuel + 1) w (terminalTest b f) = _
  let contribution := fun a => parityEval (fun v => tensorParityEval labels fuel v f)
    (deleteLetter 1 a 0 w)
  have hbranch (a : ℕ) :
      parityEval
          (fun v => tensorParityEval labels fuel v (fun (u, t) => terminalTest b f (u, t ++ [a])))
          (deleteLetter 1 a 0 w) = if a = b then contribution a else 0 := by
    by_cases h : a = b
    · subst a
      simp [terminalTest, contribution]
    · have hz : (fun (u, t) => terminalTest b f (u, t ++ [a])) = fun _ => 0 := by
        funext p
        rcases p with ⟨u, t⟩
        simp [terminalTest, h]
      simp [hz, h, tensorParityEval, parityEval_zero]
  have hnil : terminalTest b f (w, []) = 0 := by simp [terminalTest]
  rw [tensorParityEval_succ]
  calc
    _ = ((0 :: labels).map (fun a => if a = b then contribution a else 0)).sum := by
      simp only [hbranch, hnil, ite_self, zero_add, List.map_cons, List.sum_cons]
    _ = _ := by rw [sum_select_label _ hn b contribution, if_pos hb]; rfl

end ZagierConfluence

namespace ZagierConfluence

/-- Evaluate deletion using the difference of adjacent edge weights. -/
private def deletionEval {K : Type*} [CommRing K] (p : ℕ → ℕ → K) (left : ℕ) :
    Word → (Word → K) → K
  | [], _ => 0
  | x :: w, f =>
    (p x (w.headD 1) - p left x) * f w + deletionEval p x w (fun v => f (x :: v))

private theorem deletionEval_add {K : Type*} [CommRing K] (p : ℕ → ℕ → K)
    (left : ℕ) (w : Word) (f g : Word → K) :
    deletionEval p left w (fun v => f v + g v) =
      deletionEval p left w f + deletionEval p left w g := by
  induction w generalizing left f g with
  | nil => simp [deletionEval]
  | cons x w ih =>
    simp only [deletionEval, ih]
    ring

private theorem deletionEval_mul {K : Type*} [CommRing K] (p : ℕ → ℕ → K)
    (left : ℕ) (w : Word) (c : K) (f : Word → K) :
    deletionEval p left w (fun v => c * f v) = c * deletionEval p left w f := by
  induction w generalizing left f with
  | nil => simp [deletionEval]
  | cons x w ih =>
    simp only [deletionEval, ih]
    ring

private def adjacentDeletionCoeff {K : Type*} [CommRing K] (p q : ℕ → ℕ → K)
    (l x y r : ℕ) : K :=
  (p x y - p l x) * (q y r - q l y) + (p y r - p x y) * (q x r - q l x)

private def adjacentCommutator {K : Type*} [CommRing K] (p q : ℕ → ℕ → K)
    (l x y r : ℕ) : K :=
  adjacentDeletionCoeff p q l x y r - adjacentDeletionCoeff q p l x y r

private theorem deletionEval_comp_cons {K : Type*} [CommRing K] (p q : ℕ → ℕ → K)
    (l x y : ℕ) (w : Word) (f : Word → K) :
    deletionEval p l (x :: y :: w) (fun v => deletionEval q l v f) =
      adjacentDeletionCoeff p q l x y (w.headD 1) * f w +
      (p x y - p l x) * deletionEval q y w (fun v => f (y :: v)) +
      (q x y - q l x) * deletionEval p y w (fun v => f (y :: v)) +
      deletionEval p x (y :: w) (fun v => deletionEval q x v (fun u => f (x :: u))) := by
  let test : Word → K := fun v => (q x (v.headD 1) - q l x) * f v
  change (p x y - p l x) * deletionEval q l (y :: w) f +
    deletionEval p x (y :: w) (fun v => test v + deletionEval q x v (fun u => f (x :: u))) = _
  rw [deletionEval_add]
  simp only [deletionEval, test, List.headD_cons, deletionEval_mul, adjacentDeletionCoeff]
  ring

private def deletionCommutator {K : Type*} [CommRing K] (p q : ℕ → ℕ → K)
    (left : ℕ) (w : Word) (f : Word → K) : K :=
  deletionEval p left w (fun v => deletionEval q left v f) -
    deletionEval q left w (fun v => deletionEval p left v f)

/-- In a commutator, the contributions for two nonadjacent removals cancel. -/
private theorem deletionCommutator_cons {K : Type*} [CommRing K] (p q : ℕ → ℕ → K)
    (l x y : ℕ) (w : Word) (f : Word → K) :
    deletionCommutator p q l (x :: y :: w) f =
      adjacentCommutator p q l x y (w.headD 1) * f w +
        deletionCommutator p q x (y :: w) (fun v => f (x :: v)) := by
  simp only [deletionCommutator, deletionEval_comp_cons, adjacentCommutator]
  ring

private theorem deletionCommutator_of_adjacent {K : Type*} [CommRing K]
    (p q a b : ℕ → ℕ → K) (c : K)
    (h : ∀ l x y r, adjacentCommutator p q l x y r = c * adjacentCommutator a b l x y r)
    (left : ℕ) (w : Word) (f : Word → K) :
    deletionCommutator p q left w f = c * deletionCommutator a b left w f := by
  induction w generalizing left f with
  | nil => simp [deletionCommutator, deletionEval]
  | cons x w ih =>
    cases w with
    | nil => simp [deletionCommutator, deletionEval]
    | cons y w =>
      rw [deletionCommutator_cons, deletionCommutator_cons, h, ih]
      ring

private def smallLabel (a b c x : ℕ) : ℕ :=
  if x = 1 then 0 else if x = a then 1 else if x = b then 2 else if x = c then 3 else 4

private theorem smallLabel_lt (a b c x : ℕ) : smallLabel a b c x < 5 := by
  unfold smallLabel
  split_ifs <;> decide

private theorem smallLabel_eq (a b c x y : ℕ) (hy : y = 1 ∨ y = a ∨ y = b ∨ y = c) :
    smallLabel a b c x = smallLabel a b c y ↔ x = y := by
  rcases hy with rfl | rfl | rfl | rfl <;>
    unfold smallLabel <;> split_ifs <;> simp_all <;> omega

private theorem edge_smallLabel (a b c u v x y : ℕ)
    (hu : u = 1 ∨ u = a ∨ u = b ∨ u = c) (hv : v = 1 ∨ v = a ∨ v = b ∨ v = c) :
    edge (smallLabel a b c u) (smallLabel a b c v) (smallLabel a b c x) (smallLabel a b c y) =
      edge u v x y := by
  simp only [edge, smallLabel_eq a b c x u hu, smallLabel_eq a b c y u hu,
    smallLabel_eq a b c x v hv, smallLabel_eq a b c y v hv]

private def commutatorSign (a b c : ℕ) : ℤ := (if c = b then 1 else 0) - (if c = a then 1 else 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem adjacentCommutator_fin : ∀ (c : Fin 3) (l x y r : Fin 5),
    adjacentCommutator (edge 0 (c.val + 1)) (edge 1 2) l x y r =
      commutatorSign 1 2 (c.val + 1) * adjacentCommutator (edge 0 1) (edge 0 2) l x y r := by
  decide +kernel

private theorem adjacentCommutator_edges (a b c : ℕ) (ha : a ≠ 1) (hb : b ≠ 1)
    (hc : c ≠ 1) (hab : a ≠ b) (l x y r : ℕ) :
    adjacentCommutator (edge 1 c) (edge a b) l x y r =
      commutatorSign a b c * adjacentCommutator (edge 1 a) (edge 1 b) l x y r := by
  let g := smallLabel a b c
  let code (z : ℕ) : Fin 5 := ⟨g z, smallLabel_lt a b c z⟩
  have g_one : g 1 = 0 := by simp [g, smallLabel]
  have g_a : g a = 1 := by simp [g, smallLabel, ha]
  have g_b : g b = 2 := by simp [g, smallLabel, hb, Ne.symm hab]
  have gc : 1 ≤ g c ∧ g c ≤ 3 := by
    simp only [g, smallLabel, if_neg hc]
    split_ifs <;> decide
  let cCode : Fin 3 := ⟨g c - 1, by omega⟩
  have hCode : cCode.val + 1 = g c := by dsimp [cCode]; omega
  have h := adjacentCommutator_fin cCode (code l) (code x) (code y) (code r)
  have hsign : commutatorSign (g a) (g b) (g c) = commutatorSign a b c := by
    simp only [g, commutatorSign, smallLabel_eq a b c c a (Or.inr (Or.inl rfl)),
      smallLabel_eq a b c c b (Or.inr (Or.inr (Or.inl rfl)))]
  have hedge (u v : ℕ) (hu : u = 1 ∨ u = a ∨ u = b ∨ u = c)
      (hv : v = 1 ∨ v = a ∨ v = b ∨ v = c) :
      (fun s t => edge (g u) (g v) (g s) (g t)) = edge u v := by
    funext s t
    exact edge_smallLabel a b c u v s t hu hv
  have hcoded : adjacentCommutator (edge (g 1) (g c)) (edge (g a) (g b)) (g l) (g x) (g y) (g r) =
      commutatorSign (g a) (g b) (g c) *
        adjacentCommutator (edge (g 1) (g a)) (edge (g 1) (g b)) (g l) (g x) (g y) (g r) := by
    rw [g_one, g_a, g_b]
    simpa only [hCode] using h
  -- Apply the encoded identity to the four local edge functions, then undo the encoding.
  let transfer (p : ℕ → ℕ → ℤ) := fun s t => p (g s) (g t)
  change adjacentCommutator (transfer (edge (g 1) (g c))) (transfer (edge (g a) (g b))) l x y r =
      commutatorSign (g a) (g b) (g c) *
        adjacentCommutator (transfer (edge (g 1) (g a))) (transfer (edge (g 1) (g b))) l x y r at hcoded
  simpa only [transfer, hsign, hedge 1 c (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))),
    hedge a b (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))),
    hedge 1 a (Or.inl rfl) (Or.inr (Or.inl rfl)),
    hedge 1 b (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl)))] using hcoded

private theorem parityEval_deleteLetter (a b left : ℕ) (w : Word) (f : Word → ZMod 2) :
    parityEval f (deleteLetter a b left w) = deletionEval (fun x y => (edge a b x y : ZMod 2)) left w f := by
  induction w generalizing left f with
  | nil => rfl
  | cons x w ih =>
    simp only [deleteLetter, parityEval_append, parityEval_prefix, ih, deletionEval]
    by_cases h : edge a b x (w.headD 1) - edge a b left x = 0
    · rw [if_pos h]
      simp only [parityEval, ← Int.cast_sub, h, Int.cast_zero, zero_mul, zero_add]
    · rw [if_neg h]
      simp [parityEval, Int.cast_sub]

private theorem adjacentCommutator_edges_mod (a b c : ℕ) (ha : a ≠ 1) (hb : b ≠ 1)
    (hc : c ≠ 1) (hab : a ≠ b) (l x y r : ℕ) :
    adjacentCommutator (fun u v => (edge 1 c u v : ZMod 2)) (fun u v => (edge a b u v : ZMod 2))
        l x y r = (commutatorSign a b c : ZMod 2) *
      adjacentCommutator (fun u v => (edge 1 a u v : ZMod 2)) (fun u v => (edge 1 b u v : ZMod 2))
        l x y r := by
  have h := congrArg (fun z : ℤ => (z : ZMod 2)) (adjacentCommutator_edges a b c ha hb hc hab l x y r)
  simpa only [adjacentCommutator, adjacentDeletionCoeff, Int.cast_sub, Int.cast_mul, Int.cast_add] using h

/-- Hirose (5.2) modulo two, evaluated on an arbitrary word function.
The test is evaluated after the deletions indicated by the outer and inner evaluations. -/
theorem parityEval_deleteLetter_commutator (a b c left : ℕ) (ha : a ≠ 1) (hb : b ≠ 1)
    (hc : c ≠ 1) (hab : a ≠ b) (w : Word) (f : Word → ZMod 2) :
    parityEval (fun v => parityEval f (deleteLetter a b left v)) (deleteLetter 1 c left w) -
        parityEval (fun v => parityEval f (deleteLetter 1 c left v)) (deleteLetter a b left w) =
      (commutatorSign a b c : ZMod 2) *
        (parityEval (fun v => parityEval f (deleteLetter 1 b left v)) (deleteLetter 1 a left w) -
          parityEval (fun v => parityEval f (deleteLetter 1 a left v)) (deleteLetter 1 b left w)) := by
  simp only [parityEval_deleteLetter]
  exact deletionCommutator_of_adjacent _ _ _ _ _
    (adjacentCommutator_edges_mod a b c ha hb hc hab) left w f

end ZagierConfluence

namespace ZagierConfluence

private def emptySecondTest (f : Word × Word → ZMod 2) (p : Word × Word) : ZMod 2 :=
  if p.2 = [] then f p else 0

private def snocSecondTest (b : ℕ) (f : Word × Word → ZMod 2) (p : Word × Word) : ZMod 2 :=
  f (p.1, p.2 ++ [b])

private def secondDeleteTest (a b : ℕ) (f : Word × Word → ZMod 2) (p : Word × Word) : ZMod 2 :=
  parityEval (fun v => f (p.1, v)) (deleteLetter a b 0 p.2)

private theorem const_second_nil (w u t : Word) (d : ℤ) (h : (d, u, t) ∈ constantTerm w) :
    t = [] := by
  unfold constantTerm at h
  split at h <;> simp_all

private theorem phiTensor_second_support (labels : List ℕ) (fuel : ℕ) (w : Word)
    {d : ℤ} {u t : Word} (h : (d, u, t) ∈ phiTensorFor labels fuel w) :
    t.length ≤ fuel ∧ ∀ x ∈ t, x ∈ (0 :: labels) := by
  induction fuel generalizing w d u t with
  | zero =>
    have ht := const_second_nil w u t d h
    subst t
    simp
  | succ n ih =>
    simp only [phiTensorFor, List.mem_append] at h
    rcases h with h | h
    · have ht := const_second_nil w u t d h
      subst t
      simp
    · obtain ⟨b, hb, h⟩ := List.mem_flatMap.mp h
      obtain ⟨⟨c, v⟩, _, h⟩ := List.mem_flatMap.mp h
      obtain ⟨⟨e, s, q⟩, hq, heq⟩ := List.mem_map.mp h
      have ht : q ++ [b] = t := congrArg (fun p : ℤ × Word × Word => p.2.2) heq
      subst t
      obtain ⟨hlen, hmem⟩ := ih v hq
      refine ⟨by simpa, ?_⟩
      intro x hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hmem x hx
      · exact hb

private theorem secondDeleteTest_one (b : ℕ) (f : Word × Word → ZMod 2) (u t : Word)
    (ht : 1 ∉ t) : secondDeleteTest 1 b f (u, t) = terminalTest b f (u, t) := by
  induction t using List.reverseRecOn with
  | nil => simp [secondDeleteTest, terminalTest, deleteLetter, parityEval]
  | append_singleton t x ih =>
    have hx : x ≠ 1 := fun e => ht (by simp [e])
    have hu : ∀ a ∈ t, a ≠ 1 := fun a hm e => ht (List.mem_append_left _ (e ▸ hm))
    unfold secondDeleteTest
    rw [deleteLetter_one_snoc b 0 x t (by decide) hx hu]
    by_cases h : x = b <;> simp [terminalTest, parityEval, h]

private theorem tensorParityEval_delete_one (labels : List ℕ) (hn : (0 :: labels).Nodup)
    (h1 : 1 ∉ (0 :: labels)) (fuel b : ℕ) (hb : b ∈ (0 :: labels)) (w : Word)
    (f : Word × Word → ZMod 2) :
    tensorParityEval labels (fuel + 1) w (secondDeleteTest 1 b f) =
      parityEval (fun v => tensorParityEval labels fuel v f) (deleteLetter 1 b 0 w) := by
  change parityEval (secondDeleteTest 1 b f) (phiTensorFor labels (fuel + 1) w) =
    parityEval (fun v => parityEval f (phiTensorFor labels fuel v)) (deleteLetter 1 b 0 w)
  rw [← phiTensor_terminal_parity labels hn fuel b hb w f]
  apply parityEval_congr_mem
  intro d p hp
  obtain ⟨u, t⟩ := p
  exact secondDeleteTest_one b f u t (fun ht => h1 ((phiTensor_second_support labels _ w hp).2 1 ht))

private theorem secondTest_decompose (labels : List ℕ) (hn : (0 :: labels).Nodup)
    (u t : Word) (ht : ∀ x ∈ t, x ∈ (0 :: labels)) (f : Word × Word → ZMod 2) :
    f (u, t) = emptySecondTest f (u, t) +
      ((0 :: labels).map (fun b => terminalTest b (snocSecondTest b f) (u, t))).sum := by
  induction t using List.reverseRecOn with
  | nil => simp [emptySecondTest, terminalTest]
  | append_singleton t x ih =>
    have hx := ht x (by simp)
    have hterm (b : ℕ) : terminalTest b (snocSecondTest b f) (u, t ++ [x]) =
        if b = x then f (u, t ++ [x]) else 0 := by
      by_cases h : b = x
      · simp [terminalTest, snocSecondTest, h]
      · simp [terminalTest, h, Ne.symm h]
    have hlist : ((0 :: labels).map (fun b => terminalTest b (snocSecondTest b f) (u, t ++ [x]))) =
        (0 :: labels).map (fun b => if b = x then f (u, t ++ [x]) else 0) :=
      List.map_congr_left fun b _ => hterm b
    rw [hlist, sum_select_label _ hn x (fun _ => f (u, t ++ [x])), if_pos hx]
    simp [emptySecondTest]

private theorem tensorParityEval_split (labels : List ℕ) (hn : (0 :: labels).Nodup)
    (fuel : ℕ) (w : Word) (f : Word × Word → ZMod 2) :
    tensorParityEval labels fuel w f = tensorParityEval labels fuel w (emptySecondTest f) +
      ((0 :: labels).map (fun b => tensorParityEval labels fuel w
        (terminalTest b (snocSecondTest b f)))).sum := by
  unfold tensorParityEval
  rw [← parityEval_sum, ← parityEval_add]
  apply parityEval_congr_mem
  intro d p hp
  exact secondTest_decompose labels hn p.1 p.2 (phiTensor_second_support labels fuel w hp).2 f

private theorem tensorParityEval_deleteTest_split (labels : List ℕ) (hn : (0 :: labels).Nodup)
    (fuel a b : ℕ) (w : Word) (f : Word × Word → ZMod 2) :
    tensorParityEval labels fuel w (secondDeleteTest a b f) =
      tensorParityEval labels fuel w (secondDeleteTest a b (emptySecondTest f)) +
      ((0 :: labels).map (fun c =>
        tensorParityEval labels fuel w (secondDeleteTest a b
          (terminalTest c (snocSecondTest c f))))).sum := by
  unfold tensorParityEval
  rw [← parityEval_sum, ← parityEval_add]
  apply parityEval_congr_mem
  intro d p hp
  have h := (phiTensor_second_support labels fuel w hp).2
  obtain ⟨u, t⟩ := p
  simp only [secondDeleteTest]
  rw [← parityEval_sum, ← parityEval_add]
  apply parityEval_congr_mem
  intro e v hv
  exact secondTest_decompose labels hn u v
    (fun x hx => h x ((deleteLetter_sublist a b 0 t hv).subset hx)) f

private theorem tensorParityEval_terminal_deleteTest (labels : List ℕ) (h1 : 1 ∉ (0 :: labels))
    (fuel a b c : ℕ) (w : Word) (f : Word × Word → ZMod 2) :
    tensorParityEval labels fuel w (secondDeleteTest a b (terminalTest c f)) =
      tensorParityEval labels fuel w (secondDeleteTest a b (secondDeleteTest 1 c f)) := by
  apply parityEval_congr_mem
  intro d p hp
  have h := (phiTensor_second_support labels fuel w hp).2
  obtain ⟨u, t⟩ := p
  apply parityEval_congr_mem
  intro e v hv
  exact (secondDeleteTest_one c f u v
    (fun hv1 => h1 (h 1 ((deleteLetter_sublist a b 0 t hv).subset hv1)))).symm

private theorem phiTensor_eval_zero_terminal (labels : List ℕ) (b : ℕ) (w : Word)
    (f : Word × Word → ZMod 2) :
    tensorParityEval labels 0 w (terminalTest b f) = 0 := by
  have h : tensorParityEval labels 0 w (terminalTest b f) =
      tensorParityEval labels 0 w (fun _ => 0) := by
    apply parityEval_congr_mem
    intro d p hp
    have hlen := (phiTensor_second_support labels 0 w hp).1
    have ht : p.2 = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    simp [terminalTest, ht]
  rw [h]
  exact parityEval_zero _

private theorem phiTensor_eval_one_delete_terminal (labels : List ℕ) (a b c : ℕ) (w : Word)
    (f : Word × Word → ZMod 2) :
    tensorParityEval labels 1 w (secondDeleteTest a b (terminalTest c f)) = 0 := by
  have h : tensorParityEval labels 1 w (secondDeleteTest a b (terminalTest c f)) =
      tensorParityEval labels 1 w (fun _ => 0) := by
    apply parityEval_congr_mem
    intro d p hp
    have ht := (phiTensor_second_support labels 1 w hp).1
    change parityEval (fun v => terminalTest c f (p.1, v)) (deleteLetter a b 0 p.2) = 0
    rw [← parityEval_zero (deleteLetter a b 0 p.2)]
    apply parityEval_congr_mem
    intro e v hv
    have hvlen := deleteLetter_length a b 0 p.2 hv
    have hvnil : v = [] := List.length_eq_zero_iff.mp (by omega)
    simp [terminalTest, hvnil]
  rw [h]
  exact parityEval_zero _

end ZagierConfluence

namespace ZagierConfluence

/- The empty second tensor factor of Hirose (5.1). -/

/-- A binary endpoint is adjacent to an auxiliary letter through exactly one of
the two edge types with a binary label. -/
private theorem edge_binary_partner (b x y : ℕ) (hb0 : b ≠ 0) (hb1 : b ≠ 1)
    (hy : y < 2) :
    edge 0 b x y + edge 1 b x y = if x = b then 1 else 0 := by
  obtain rfl | rfl : y = 0 ∨ y = 1 := by omega
  · simp [edge, Ne.symm hb0]
  · simp [edge, Ne.symm hb1]

private theorem edge_binary_balance (a b x y : ℕ) (ha : a ≠ 1) (hb : b ≠ 1)
    (hab : a ≠ b) (hy : y < 2) :
    (edge a b x y : ZMod 2) +
        (if a = 0 then 1 else 0) * (edge 1 b x y : ZMod 2) +
        (if b = 0 then 1 else 0) * (edge 1 a x y : ZMod 2) =
      (if a = 0 then 1 else 0) * (if x = b then 1 else 0) +
        (if b = 0 then 1 else 0) * (if x = a then 1 else 0) := by
  by_cases ha0 : a = 0
  · subst a
    have hb0 : b ≠ 0 := Ne.symm hab
    have h := congrArg (fun z : ℤ => (z : ZMod 2)) (edge_binary_partner b x y hb0 hb hy)
    by_cases hx : x = b <;> simpa [hb0, hx] using h
  · by_cases hb0 : b = 0
    · subst b
      have h := congrArg (fun z : ℤ => (z : ZMod 2)) (edge_binary_partner a x y ha0 ha hy)
      have hs : edge a 0 x y = edge 0 a x y := by simp [edge, or_comm]
      rw [hs]
      by_cases hx : x = a <;> simpa [ha0, hx] using h
    · have hya : y ≠ a := by omega
      have hyb : y ≠ b := by omega
      simp [edge, ha0, hb0, hya, hyb]

/-- The coefficient of the empty second factor in the deletion formula (5.1). -/
theorem parityEval_deleteLetter_constant (a b left : ℕ) (ha : a ≠ 1) (hb : b ≠ 1)
    (hab : a ≠ b) (hl : left < 2) (w : Word) (f : Word → ZMod 2) :
    parityEval (fun v => if v.all (· < 2) then f v else 0) (deleteLetter a b left w) =
      -(if a = 0 then 1 else 0) *
        parityEval (fun v => if v.all (· < 2) then f v else 0) (deleteLetter 1 b left w) -
      (if b = 0 then 1 else 0) *
        parityEval (fun v => if v.all (· < 2) then f v else 0) (deleteLetter 1 a left w) := by
  simp only [parityEval_deleteLetter]
  induction w generalizing left f with
  | nil => simp [deletionEval]
  | cons x w ih =>
    simp only [deletionEval]
    have hhead :
        ((edge a b x (w.headD 1) : ZMod 2) - (edge a b left x : ZMod 2)) *
            (if w.all (· < 2) then f w else 0) =
          -(if a = 0 then 1 else 0) *
            (((edge 1 b x (w.headD 1) : ZMod 2) - (edge 1 b left x : ZMod 2)) *
              (if w.all (· < 2) then f w else 0)) -
          (if b = 0 then 1 else 0) *
            (((edge 1 a x (w.headD 1) : ZMod 2) - (edge 1 a left x : ZMod 2)) *
              (if w.all (· < 2) then f w else 0)) := by
      cases hw : w.all (· < 2)
      · simp
      · have hr : w.headD 1 < 2 := by
          cases w with
          | nil => decide
          | cons r tail =>
            exact of_decide_eq_true (List.all_eq_true.mp hw r List.mem_cons_self)
        have hedge :
            (edge a b x (w.headD 1) : ZMod 2) - (edge a b left x : ZMod 2) =
              -(if a = 0 then 1 else 0) *
                ((edge 1 b x (w.headD 1) : ZMod 2) - (edge 1 b left x : ZMod 2)) -
              (if b = 0 then 1 else 0) *
                ((edge 1 a x (w.headD 1) : ZMod 2) - (edge 1 a left x : ZMod 2)) := by
          rw [edge_swap a b left x, edge_swap 1 b left x, edge_swap 1 a left x]
          linear_combination edge_binary_balance a b x (w.headD 1) ha hb hab hr -
            edge_binary_balance a b x left ha hb hab hl
        rw [hedge]
        ring
    by_cases hx : x < 2
    · have hx' : decide (x < 2) = true := decide_eq_true hx
      simp only [List.all_cons, hx', Bool.true_and]
      rw [hhead, ih x hx (fun v => f (x :: v))]
      ring
    · have hx' : decide (x < 2) = false := decide_eq_false hx
      simp only [List.all_cons, hx', Bool.false_and, Bool.false_eq_true, if_false,
        ← parityEval_deleteLetter, parityEval_zero, add_zero]
      exact hhead

end ZagierConfluence

namespace ZagierConfluence

private theorem parityEval_sub {α : Type*} (f g : α → ZMod 2) (terms : List (ℤ × α)) :
    parityEval (fun v => f v - g v) terms = parityEval f terms - parityEval g terms := by
  induction terms with
  | nil => simp [parityEval]
  | cons term terms ih =>
    obtain ⟨c, v⟩ := term
    simp only [parityEval, ih]
    ring

private theorem parityEval_smul {α : Type*} (s : ZMod 2) (f : α → ZMod 2) (terms : List (ℤ × α)) :
    parityEval (fun v => s * f v) terms = s * parityEval f terms := by
  induction terms with
  | nil => simp [parityEval]
  | cons term terms ih =>
    obtain ⟨c, v⟩ := term
    simp only [parityEval, ih]
    ring

private theorem tensorParityEval_emptySecond (labels : List ℕ) (fuel : ℕ) (w : Word)
    (f : Word × Word → ZMod 2) :
    tensorParityEval labels fuel w (emptySecondTest f) = if w.all (· < 2) then f (w, []) else 0 := by
  cases fuel with
  | zero =>
    change parityEval (emptySecondTest f) (constantTerm w) = _
    unfold constantTerm
    split <;> simp [parityEval, emptySecondTest]
  | succ n =>
    rw [tensorParityEval_succ]
    simp [emptySecondTest, tensorParityEval, parityEval_zero]

private theorem secondDeleteTest_empty (a b : ℕ) (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≠ b)
    (f : Word × Word → ZMod 2) (u t : Word) :
    secondDeleteTest a b (emptySecondTest f) (u, t) =
      -(if a = 0 then 1 else 0) * terminalTest b (emptySecondTest f) (u, t) -
      (if b = 0 then 1 else 0) * terminalTest a (emptySecondTest f) (u, t) := by
  cases t with
  | nil => simp [secondDeleteTest, deleteLetter, parityEval, terminalTest]
  | cons x t =>
    cases t with
    | nil =>
      have hr : edge a b x 1 = 0 := by simp [edge, Ne.symm ha, Ne.symm hb]
      simp only [secondDeleteTest, deleteLetter, List.headD_nil, hr, List.map_nil, List.append_nil]
      by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0 <;>
        by_cases hxa : x = a <;> by_cases hxb : x = b <;>
        simp_all [edge, terminalTest, emptySecondTest, parityEval, eq_comm]
    | cons y t =>
      have hzero : parityEval (fun v => emptySecondTest f (u, v))
          (deleteLetter a b 0 (x :: y :: t)) = 0 := by
        rw [← parityEval_zero (deleteLetter a b 0 (x :: y :: t))]
        apply parityEval_congr_mem
        intro d v hv
        have hlen := deleteLetter_length a b 0 (x :: y :: t) hv
        have hvn : v ≠ [] := by
          intro e
          simp [e] at hlen
        simp [emptySecondTest, hvn]
      change parityEval (fun v => emptySecondTest f (u, v)) (deleteLetter a b 0 (x :: y :: t)) = _
      rw [hzero]
      simp [terminalTest, emptySecondTest]

private theorem tensorParityEval_empty_commutes (labels : List ℕ) (hn : (0 :: labels).Nodup)
    (fuel a b : ℕ) (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≠ b)
    (haL : a ∈ (0 :: labels)) (hbL : b ∈ (0 :: labels)) (w : Word)
    (f : Word × Word → ZMod 2) :
    parityEval (fun v => tensorParityEval labels fuel v (emptySecondTest f)) (deleteLetter a b 0 w) =
      tensorParityEval labels (fuel + 1) w (secondDeleteTest a b (emptySecondTest f)) := by
  have ht : secondDeleteTest a b (emptySecondTest f) = fun p =>
      -(if a = 0 then 1 else 0) * terminalTest b (emptySecondTest f) p -
      (if b = 0 then 1 else 0) * terminalTest a (emptySecondTest f) p := by
    funext p
    exact secondDeleteTest_empty a b ha hb hab f p.1 p.2
  rw [ht]
  change _ = parityEval _ (phiTensorFor labels (fuel + 1) w)
  rw [parityEval_sub, parityEval_smul, parityEval_smul,
    phiTensor_terminal_parity labels hn fuel b hbL, phiTensor_terminal_parity labels hn fuel a haL]
  change _ = -(if a = 0 then 1 else 0) *
      parityEval (fun v => tensorParityEval labels fuel v (emptySecondTest f)) (deleteLetter 1 b 0 w) -
    (if b = 0 then 1 else 0) *
      parityEval (fun v => tensorParityEval labels fuel v (emptySecondTest f)) (deleteLetter 1 a 0 w)
  simp_rw [tensorParityEval_emptySecond]
  exact parityEval_deleteLetter_constant a b 0 ha hb hab (by decide) w (fun v => f (v, []))

private theorem tensorParityEval_match (labels : List ℕ) (hn : (0 :: labels).Nodup)
    (fuel a b : ℕ) (w : Word) (f : Word × Word → ZMod 2)
    (he : parityEval (fun v => tensorParityEval labels fuel v (emptySecondTest f)) (deleteLetter a b 0 w) =
      tensorParityEval labels (fuel + 1) w (secondDeleteTest a b (emptySecondTest f)))
    (ht : ∀ c ∈ (0 :: labels), ∀ g : Word × Word → ZMod 2,
      parityEval (fun v => tensorParityEval labels fuel v (terminalTest c g)) (deleteLetter a b 0 w) =
        tensorParityEval labels (fuel + 1) w (secondDeleteTest a b (terminalTest c g))) :
    parityEval (fun v => tensorParityEval labels fuel v f) (deleteLetter a b 0 w) =
      tensorParityEval labels (fuel + 1) w (secondDeleteTest a b f) := by
  have hsplit : (fun v => tensorParityEval labels fuel v f) = fun v =>
      tensorParityEval labels fuel v (emptySecondTest f) +
        ((0 :: labels).map (fun c =>
          tensorParityEval labels fuel v (terminalTest c (snocSecondTest c f)))).sum :=
    funext fun v => tensorParityEval_split labels hn fuel v f
  rw [hsplit, parityEval_add, parityEval_sum, he,
    tensorParityEval_deleteTest_split labels hn (fuel + 1) a b w f]
  exact congrArg (_ + ·) (congrArg List.sum
    (List.map_congr_left fun c hc => ht c hc (snocSecondTest c f)))

private theorem tensorParityEval_second_commutator (labels : List ℕ) (fuel a b c : ℕ)
    (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1) (hab : a ≠ b) (w : Word)
    (f : Word × Word → ZMod 2) :
    tensorParityEval labels fuel w (secondDeleteTest 1 c (secondDeleteTest a b f)) -
      tensorParityEval labels fuel w (secondDeleteTest a b (secondDeleteTest 1 c f)) =
    (commutatorSign a b c : ZMod 2) *
      (tensorParityEval labels fuel w (secondDeleteTest 1 a (secondDeleteTest 1 b f)) -
        tensorParityEval labels fuel w (secondDeleteTest 1 b (secondDeleteTest 1 a f))) := by
  unfold tensorParityEval
  rw [← parityEval_sub, ← parityEval_sub, ← parityEval_smul]
  apply parityEval_congr_mem
  intro d p hp
  exact parityEval_deleteLetter_commutator a b c 0 ha hb hc hab p.2 (fun t => f (p.1, t))

/-- The mod-two projection commutes with each algebraic derivative on the
second factor. This is the non-boundary-label case of Hirose (5.1). -/
theorem phiTensor_delete_commutes_parity (labels : List ℕ) (hn : (0 :: labels).Nodup)
    (h1 : 1 ∉ (0 :: labels)) (a b : ℕ) (hab : a ≠ b)
    (haL : a ∈ (0 :: labels)) (hbL : b ∈ (0 :: labels)) (fuel : ℕ) (w : Word)
    (f : Word × Word → ZMod 2) :
    parityEval (fun v => tensorParityEval labels fuel v f) (deleteLetter a b 0 w) =
      tensorParityEval labels (fuel + 1) w (secondDeleteTest a b f) := by
  have ha : a ≠ 1 := fun h => h1 (h ▸ haL)
  have hb : b ≠ 1 := fun h => h1 (h ▸ hbL)
  induction fuel generalizing w f with
  | zero =>
    refine tensorParityEval_match labels hn 0 a b w f
      (tensorParityEval_empty_commutes labels hn 0 a b ha hb hab haL hbL w f) ?_
    intro c hc g
    simp only [Nat.zero_add, phiTensor_eval_zero_terminal, parityEval_zero, phiTensor_eval_one_delete_terminal]
  | succ fuel ih =>
    refine tensorParityEval_match labels hn (fuel + 1) a b w f
      (tensorParityEval_empty_commutes labels hn (fuel + 1) a b ha hb hab haL hbL w f) ?_
    intro c hcL g
    have hc : c ≠ 1 := fun h => h1 (h ▸ hcL)
    let test := fun u => tensorParityEval labels fuel u g
    have hterminal (v : Word) :
        tensorParityEval labels (fuel + 1) v (terminalTest c g) =
          parityEval test (deleteLetter 1 c 0 v) :=
      phiTensor_terminal_parity labels hn fuel c hcL v g
    rw [tensorParityEval_terminal_deleteTest labels h1]
    simp_rw [hterminal]
    have hword := parityEval_deleteLetter_commutator a b c 0 ha hb hc hab w test
    have htensor := tensorParityEval_second_commutator labels (fuel + 1 + 1) a b c ha hb hc hab w g
    have hpull :
        tensorParityEval labels (fuel + 1 + 1) w (secondDeleteTest 1 c (secondDeleteTest a b g)) =
          parityEval (fun v => parityEval test (deleteLetter a b 0 v)) (deleteLetter 1 c 0 w) := by
      rw [tensorParityEval_delete_one labels hn h1 (fuel + 1) c hcL]
      apply parityEval_congr_mem
      intro d v hv
      exact (ih v g).symm
    have hpullTwo (p q : ℕ) (hp : p ∈ (0 :: labels)) (hq : q ∈ (0 :: labels)) :
        tensorParityEval labels (fuel + 1 + 1) w (secondDeleteTest 1 p (secondDeleteTest 1 q g)) =
          parityEval (fun v => parityEval test (deleteLetter 1 q 0 v)) (deleteLetter 1 p 0 w) := by
      rw [tensorParityEval_delete_one labels hn h1 (fuel + 1) p hp]
      apply parityEval_congr_mem
      intro d v hv
      exact tensorParityEval_delete_one labels hn h1 fuel q hq v g
    linear_combination htensor - hword - hpull +
      (commutatorSign a b c : ZMod 2) * (hpullTwo a b haL hbL - hpullTwo b a hbL haL)

end ZagierConfluence

namespace ZagierConfluence

private theorem noZero_of_mem_oneLabels (labels : List ℕ) (h0 : 0 ∉ labels) (w : Word)
    (hw : ∀ x ∈ w, x ∈ (1 :: labels)) : ∀ x ∈ w, x ≠ 0 := by
  intro x hx h
  subst x
  exact h0 (by simpa using hw 0 hx)

private theorem binary_nil_of_noZero (w : Word) (h0 : ∀ x ∈ w, x ≠ 0)
    (h1 : w.getLastD 0 ≠ 1) (hbin : w.all (· < 2) = true) : w = [] := by
  cases w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w x =>
    have hx : x ∈ w ++ [x] := by simp
    have hx0 := h0 x hx
    have hx1 : x ≠ 1 := by simpa using h1
    have hx2 : x < 2 := of_decide_eq_true (List.all_eq_true.mp hbin x hx)
    omega

private theorem const_pure_one (w u t : Word) (c : ℤ) (h0 : ∀ x ∈ w, x ≠ 0)
    (h1 : w.getLastD 0 ≠ 1) (hm : (c, u, t) ∈ constantTerm w) :
    w = [] ∧ u = [] ∧ t = [] := by
  unfold constantTerm at hm
  split at hm
  · rename_i hbin
    have hw := binary_nil_of_noZero w h0 h1 hbin
    subst w
    simp_all
  · simp at hm

private theorem phiTensor_pure_one_support (labels : List ℕ) (fuel : ℕ) (w : Word)
    (h0 : ∀ x ∈ w, x ≠ 0) (h1 : w.getLastD 0 ≠ 1) {d : ℤ} {u t : Word}
    (hm : (d, u, t) ∈ phiTensorFor labels fuel w) :
    u = [] ∧ t.length = w.length ∧ t.headD 1 ≠ 0 := by
  induction fuel generalizing w d u t with
  | zero =>
    obtain ⟨rfl, rfl, rfl⟩ := const_pure_one w u t d h0 h1 hm
    simp
  | succ n ih =>
    simp only [phiTensorFor, List.mem_append] at hm
    rcases hm with hm | hm
    · obtain ⟨rfl, rfl, rfl⟩ := const_pure_one w u t d h0 h1 hm
      simp
    · obtain ⟨b, hb, hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨⟨c, v⟩, hv, hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨⟨e, s, q⟩, hq, he⟩ := List.mem_map.mp hm
      have hs : s = u := congrArg (fun p : ℤ × Word × Word => p.2.1) he
      have ht : q ++ [b] = t := congrArg (fun p : ℤ × Word × Word => p.2.2) he
      subst u
      subst t
      have hv0 : ∀ x ∈ v, x ≠ 0 := fun x hx => h0 x ((deleteLetter_sublist 1 b 0 w hv).subset hx)
      have hv1 := deleteLetter_preserves_last b 0 w h1 hv
      have hvlen := deleteLetter_length 1 b 0 w hv
      obtain ⟨hs, hlen, hhead⟩ := ih v hv0 hv1 hq
      refine ⟨hs, by simp [hlen, hvlen], ?_⟩
      cases q with
      | cons x q => exact hhead
      | nil =>
        intro hz
        change b = 0 at hz
        subst b
        have hwl : w.length = 1 := by simp at hlen; omega
        cases w with
        | nil => simp at hwl
        | cons x tail =>
          have ht : tail = [] := List.length_eq_zero_iff.mp (by simpa using hwl)
          subst tail
          have hx0 := h0 x List.mem_cons_self
          have hx1 : x ≠ 1 := h1
          rw [deleteLetter_zero_cons 1 x [] hx0 (by simp), if_neg hx1] at hv
          simp at hv

private def t01Test (labels : List ℕ) (fuel : ℕ) (f : Word → ZMod 2) (p : Word × Word) : ZMod 2 :=
  parityEval f (t01 (1 :: labels) fuel p.2)

private theorem t01Test_succ (labels : List ℕ) (fuel : ℕ) (f : Word → ZMod 2) (u t : Word)
    (ht : t ≠ []) :
    t01Test labels (fuel + 1) f (u, t) =
      ((1 :: labels).map (fun a => -secondDeleteTest a 0
        (t01Test labels fuel (fun w => f (a :: w))) (u, t))).sum := by
  cases t with
  | nil => exact (ht rfl).elim
  | cons x t =>
    change parityEval f (t01 (1 :: labels) (fuel + 1) (x :: t)) = _
    simp only [t01, parityEval_flatMap]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a ha
    rw [parityEval_linearMapTerms]
    unfold secondDeleteTest
    have hm (v : Word) :
        parityEval f ((t01 (1 :: labels) fuel v).map (fun (d, w) => (-d, a :: w))) =
          (-1 : ZMod 2) * parityEval (fun w => f (a :: w)) (t01 (1 :: labels) fuel v) := by
      simpa only [neg_one_mul, Int.cast_neg, Int.cast_one] using
        parityEval_weighted_map f (a :: ·) (-1) (t01 (1 :: labels) fuel v)
    simp only [t01Test, hm]
    rw [parityEval_smul, neg_one_mul]

private theorem tensorParityEval_delete_zero (labels : List ℕ) (hn : (0 :: labels).Nodup)
    (h1 : 1 ∉ (0 :: labels)) (a : ℕ) (ha : a ∈ (1 :: labels)) (fuel : ℕ) (w : Word)
    (f : Word × Word → ZMod 2) :
    tensorParityEval labels (fuel + 1) w (secondDeleteTest a 0 f) =
      parityEval (fun v => tensorParityEval labels fuel v f) (deleteLetter a 0 0 w) := by
  rcases List.mem_cons.mp ha with rfl | ha
  · exact tensorParityEval_delete_one labels hn h1 fuel 0 List.mem_cons_self w f
  · have ha0 : a ≠ 0 := fun e => (List.nodup_cons.mp hn).1 (e ▸ ha)
    exact (phiTensor_delete_commutes_parity labels hn h1 a 0 ha0
      (List.mem_cons_of_mem _ ha) List.mem_cons_self fuel w f).symm

/-- The left inverse in Hirose's Lemma 13, evaluated modulo two. -/
theorem t01_phiTensor_left_inverse_parity (labels : List ℕ) (hn : (0 :: labels).Nodup)
    (h1 : 1 ∉ (0 :: labels)) (n : ℕ) (w : Word) (hlen : w.length = n)
    (hlast : w.getLastD 0 ≠ 1) (hletters : ∀ x ∈ w, x ∈ (1 :: labels))
    (f : Word → ZMod 2) :
    tensorParityEval labels n w (t01Test labels n f) = f w := by
  have h0 := (List.nodup_cons.mp hn).1
  have hn1 : (1 :: labels).Nodup :=
    List.nodup_cons.mpr ⟨fun h => h1 (List.mem_cons_of_mem _ h), (List.nodup_cons.mp hn).2⟩
  induction n generalizing w f with
  | zero =>
    have hw := List.length_eq_zero_iff.mp hlen
    subst w
    simp [tensorParityEval, phiTensorFor, constantTerm, t01Test, t01, parityEval]
  | succ n ih =>
    cases w with
    | nil => simp at hlen
    | cons x w =>
      have hx := hletters x List.mem_cons_self
      have hletters' : ∀ b ∈ w, b ∈ (1 :: labels) :=
        fun b hb => hletters b (List.mem_cons_of_mem _ hb)
      have hn0 := noZero_of_mem_oneLabels labels h0 (x :: w) hletters
      have hx0 := hn0 x List.mem_cons_self
      have htail0 : ∀ b ∈ w, b ≠ 0 := noZero_of_mem_oneLabels labels h0 w hletters'
      have htail1 : w.getLastD 0 ≠ 1 := by cases w <;> simp_all
      have htailLen : w.length = n := Nat.succ.inj hlen
      let op (a : ℕ) := secondDeleteTest a 0 (t01Test labels n (fun v => f (a :: v)))
      have hexpand :
          tensorParityEval labels (n + 1) (x :: w) (t01Test labels (n + 1) f) =
          parityEval (fun p => ((1 :: labels).map (fun a => -op a p)).sum)
            (phiTensorFor labels (n + 1) (x :: w)) := by
        apply parityEval_congr_mem
        intro d p hp
        have h := (phiTensor_pure_one_support labels (n + 1) (x :: w) hn0 hlast hp).2.1
        have hne : p.2 ≠ [] := by
          intro e
          simp [e] at h
        exact t01Test_succ labels n f p.1 p.2 hne
      have hbranch (a : ℕ) (ha : a ∈ (1 :: labels)) :
          parityEval (fun p => -op a p) (phiTensorFor labels (n + 1) (x :: w)) =
            if a = x then f (x :: w) else 0 := by
        simp_rw [← neg_one_mul (op a _)]
        rw [parityEval_smul]
        change (-1 : ZMod 2) * tensorParityEval labels (n + 1) (x :: w)
          (secondDeleteTest a 0 (t01Test labels n (fun v => f (a :: v)))) = _
        rw [tensorParityEval_delete_zero labels hn h1 a ha, deleteLetter_zero_cons a x w hx0 htail0]
        by_cases h : a = x
        · subst a
          simp [parityEval, ih w htailLen htail1 hletters' (fun v => f (x :: v))]
        · simp [h, Ne.symm h, parityEval]
      rw [hexpand, parityEval_sum, List.map_congr_left hbranch,
        sum_select_label _ hn1 x (fun _ => f (x :: w)), if_pos hx]

private theorem deleteLetter_preserves_head (a b : ℕ) (w : Word) (hw : w.headD 1 ≠ 0)
    {c : ℤ} {v : Word} (hv : (c, v) ∈ deleteLetter a b 0 w) : v.headD 1 ≠ 0 := by
  cases w with
  | nil => simp [deleteLetter] at hv
  | cons x w =>
    have hx : x ≠ 0 := hw
    simp only [deleteLetter, List.mem_append] at hv
    rcases hv with hv | hv
    · split at hv
      · simp at hv
      · rename_i hne
        simp only [List.mem_singleton, Prod.mk.injEq] at hv
        rw [hv.2]
        intro h
        exact hne (by rw [h, edge_swap a b x 0, sub_self])
    · obtain ⟨⟨d, v'⟩, _, he⟩ := List.mem_map.mp hv
      cases he
      exact hx

private theorem t01_one_support (labels : List ℕ) (fuel : ℕ) (w : Word)
    (h1 : 1 ∉ (0 :: labels)) (hw : w.headD 1 ≠ 0) (hletters : ∀ x ∈ w, x ∈ (0 :: labels))
    {d : ℤ} {v : Word} (hm : (d, v) ∈ t01 (1 :: labels) fuel w) :
    v.length = w.length ∧ v.getLastD 0 ≠ 1 ∧ ∀ x ∈ v, x ∈ (1 :: labels) := by
  induction fuel generalizing w d v with
  | zero =>
    cases w <;> simp [t01] at hm
    simp [hm.2]
  | succ n ih =>
    cases w with
    | nil =>
      simp [t01] at hm
      simp [hm.2]
    | cons x w =>
      simp only [t01, List.mem_flatMap, linearMapTerms] at hm
      obtain ⟨a, ha, ⟨c, u⟩, hu, hm⟩ := hm
      obtain ⟨⟨e, t⟩, ht, he⟩ := List.mem_map.mp hm
      obtain ⟨⟨g, s⟩, hs, hEq⟩ := List.mem_map.mp ht
      have he1 : a :: s = t := congrArg Prod.snd hEq
      have he2 : t = v := congrArg Prod.snd he
      subst t
      subst v
      have hu0 := deleteLetter_preserves_head a 0 (x :: w) hw hu
      have hul : ∀ y ∈ u, y ∈ (0 :: labels) := fun y hy =>
        hletters y ((deleteLetter_sublist a 0 0 (x :: w) hu).subset hy)
      obtain ⟨hslen, hslast, hsletters⟩ := ih u hu0 hul hs
      have hdel := deleteLetter_length a 0 0 (x :: w) hu
      refine ⟨by simpa [hslen] using hdel, ?_, ?_⟩
      · cases s with
        | cons j s => exact hslast
        | nil =>
          intro heq
          change a = 1 at heq
          subst a
          have hwlen : w.length = 0 := by simp at hslen; simp_all
          have wnil := List.length_eq_zero_iff.mp hwlen
          subst w
          have hx0 : x ≠ 0 := hw
          have hx1 : x ≠ 1 := fun h => h1 (h ▸ hletters x List.mem_cons_self)
          rw [deleteLetter_zero_cons 1 x [] hx0 (by simp), if_neg hx1] at hu
          simp at hu
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ha
        · exact hsletters b hb

end ZagierConfluence

namespace ZagierConfluence

/-- Words on 0 and the auxiliary labels with the first letter different from 0. -/
abbrev W0 (labels : List ℕ) (n : ℕ) :=
  {w : List ℕ // w.length = n ∧ w.headD 1 ≠ 0 ∧ ∀ x ∈ w, x ∈ (0 :: labels)}

/-- Words on 1 and the auxiliary labels with the last letter different from 1. -/
abbrev W1 (labels : List ℕ) (n : ℕ) :=
  {w : List ℕ // w.length = n ∧ w.getLastD 0 ≠ 1 ∧ ∀ x ∈ w, x ∈ (1 :: labels)}

private theorem finiteWords (letters : List ℕ) (n : ℕ) (P : List ℕ → Prop) :
    Finite {w : List ℕ // w.length = n ∧ P w ∧ ∀ x ∈ w, x ∈ letters} := by
  have : Finite {x : ℕ // x ∈ letters} := letters.finite_toSet.to_subtype
  let encode (w : {w : List ℕ // w.length = n ∧ P w ∧ ∀ x ∈ w, x ∈ letters})
      (i : Fin n) : {x : ℕ // x ∈ letters} := by
    have hi : i.val < w.val.length := by
      rw [w.property.1]
      exact i.isLt
    exact ⟨w.val[i.val], w.property.2.2 _ (List.getElem_mem hi)⟩
  apply Finite.of_injective encode
  intro u v h
  apply Subtype.ext
  apply List.ext_getElem (u.property.1.trans v.property.1.symm)
  intro i hu hv
  exact congrArg Subtype.val (congrFun h ⟨i, u.property.1 ▸ hu⟩)

instance (labels : List ℕ) (n : ℕ) : Finite (W0 labels n) :=
  finiteWords (0 :: labels) n (fun w => w.headD 1 ≠ 0)

instance (labels : List ℕ) (n : ℕ) : Finite (W1 labels n) :=
  finiteWords (1 :: labels) n (fun w => w.getLastD 0 ≠ 1)

private def boundaryFlip (w : List ℕ) : List ℕ :=
  w.reverse.map (Equiv.swap 0 1)

private theorem boundaryFlip_involutive (w : List ℕ) :
    boundaryFlip (boundaryFlip w) = w := by
  simp [boundaryFlip, ← List.map_reverse, Function.comp_def]

private theorem boundaryFlip_getLastD (w : List ℕ) :
    (boundaryFlip w).getLastD 0 = Equiv.swap (0 : ℕ) 1 (w.headD 1) := by
  have hmap : (boundaryFlip w).getLastD 0 = Equiv.swap (0 : ℕ) 1 (w.reverse.getLastD 1) := by
    simpa only [boundaryFlip, Equiv.swap_apply_right] using
      (List.getLastD_map (l := w.reverse) (f := ⇑(Equiv.swap (0 : ℕ) 1)) (a := 1))
  simpa only [List.getLastD_eq_getLast?, List.getLast?_reverse, List.headD_eq_head?_getD]
    using hmap

private theorem boundaryFlip_headD (w : List ℕ) :
    (boundaryFlip w).headD 1 = Equiv.swap (0 : ℕ) 1 (w.getLastD 0) := by
  have h := boundaryFlip_getLastD (boundaryFlip w)
  rw [boundaryFlip_involutive w] at h
  rw [h, Equiv.swap_apply_self]

private theorem boundaryFlip_letters (labels w : List ℕ) (b : ℕ)
    (h0 : 0 ∉ labels) (h1 : 1 ∉ labels) (hw : ∀ x ∈ w, x ∈ b :: labels) :
    ∀ x ∈ boundaryFlip w, x ∈ Equiv.swap (0 : ℕ) 1 b :: labels := by
  intro x hx
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
  rcases List.mem_cons.mp (hw u (List.mem_reverse.mp hu)) with rfl | hu
  · exact List.mem_cons_self
  · have hne0 : u ≠ 0 := fun h => h0 (h ▸ hu)
    have hne1 : u ≠ 1 := fun h => h1 (h ▸ hu)
    rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
    exact List.mem_cons_of_mem _ hu

/-- Reverse the word and interchange its two binary labels. -/
def wordBoundaryEquiv (labels : List ℕ) (n : ℕ) (h0 : 0 ∉ labels) (h1 : 1 ∉ labels) :
    W0 labels n ≃ W1 labels n where
  toFun w := ⟨boundaryFlip w.val, by
    refine ⟨by simpa only [boundaryFlip, List.length_map, List.length_reverse] using w.property.1,
      ?_, ?_⟩
    · intro h
      apply w.property.2.1
      apply (Equiv.swap (0 : ℕ) 1).injective
      simpa only [boundaryFlip_getLastD, Equiv.swap_apply_left] using h
    · simpa only [Equiv.swap_apply_left] using boundaryFlip_letters labels w.val 0 h0 h1 w.property.2.2⟩
  invFun w := ⟨boundaryFlip w.val, by
    refine ⟨by simpa only [boundaryFlip, List.length_map, List.length_reverse] using w.property.1,
      ?_, ?_⟩
    · intro h
      apply w.property.2.1
      apply (Equiv.swap (0 : ℕ) 1).injective
      simpa only [boundaryFlip_headD, Equiv.swap_apply_right] using h
    · simpa only [Equiv.swap_apply_right] using boundaryFlip_letters labels w.val 1 h0 h1 w.property.2.2⟩
  left_inv w := Subtype.ext (boundaryFlip_involutive w.val)
  right_inv w := Subtype.ext (boundaryFlip_involutive w.val)

/-- Pointwise functions on the two fixed-length word types have the same finite
cardinality, so a one-sided inverse of maps between them is two-sided. -/
theorem leftInverse_wordFunctions {labels : List ℕ} {n : ℕ} (h0 : 0 ∉ labels) (h1 : 1 ∉ labels)
    (A : (W0 labels n → ZMod 2) → (W1 labels n → ZMod 2))
    (B : (W1 labels n → ZMod 2) → (W0 labels n → ZMod 2))
    (h : Function.LeftInverse A B) : Function.LeftInverse B A := by
  let e := (wordBoundaryEquiv labels n h0 h1).arrowCongr (Equiv.refl (ZMod 2))
  have hsurj : Function.Surjective B := h.injective.surjective_of_finite e.symm
  intro x
  obtain ⟨y, rfl⟩ := hsurj x
  exact congrArg B (h y)

end ZagierConfluence

namespace ZagierConfluence

private noncomputable def extendWordTest {P : Word → Prop} (f : Subtype P → ZMod 2)
    (w : Word) : ZMod 2 := by
  classical
  exact if h : P w then f ⟨w, h⟩ else 0

private theorem extendWordTest_apply {P : Word → Prop} (f : Subtype P → ZMod 2)
    (w : Word) (h : P w) : extendWordTest f w = f ⟨w, h⟩ := by
  classical
  simp [extendWordTest, h]

private theorem phiTensor_pure_W0 (labels : List ℕ) (n : ℕ) (h0 : 0 ∉ labels)
    (w : W1 labels n) {d : ℤ} {u t : Word}
    (ht : (d, u, t) ∈ phiTensorFor labels n w.val) :
    u = [] ∧ (t.length = n ∧ t.headD 1 ≠ 0 ∧ ∀ x ∈ t, x ∈ (0 :: labels)) := by
  have hn0 := noZero_of_mem_oneLabels labels h0 w.val w.property.2.2
  obtain ⟨hu, hl, hh⟩ := phiTensor_pure_one_support labels n w.val hn0 w.property.2.1 ht
  exact ⟨hu, hl.trans w.property.1, hh, (phiTensor_second_support labels n w.val ht).2⟩

/-- Hirose (5.4) on an arbitrary word of the fixed length, modulo two. -/
theorem phiTensor_t01_parity (labels : List ℕ) (hn : (0 :: labels).Nodup)
    (h1 : 1 ∉ (0 :: labels)) (n : ℕ) (v : W0 labels n) (f : Word × Word → ZMod 2) :
    parityEval (fun w => tensorParityEval labels n w f) (t01 (1 :: labels) n v.val) =
      f ([], v.val) := by
  let A (g : W0 labels n → ZMod 2) (w : W1 labels n) :=
    tensorParityEval labels n w.val (fun p => extendWordTest g p.2)
  let B (g : W1 labels n → ZMod 2) (w : W0 labels n) :=
    parityEval (extendWordTest g) (t01 (1 :: labels) n w.val)
  have h0 := (List.nodup_cons.mp hn).1
  have hAB : Function.LeftInverse A B := by
    intro g
    funext w
    change tensorParityEval labels n w.val (fun p => extendWordTest (B g) p.2) = g w
    have ht : tensorParityEval labels n w.val (fun p => extendWordTest (B g) p.2) =
        tensorParityEval labels n w.val (t01Test labels n (extendWordTest g)) := by
      apply parityEval_congr_mem
      intro d p hp
      have hv := (phiTensor_pure_W0 labels n h0 w hp).2
      rw [extendWordTest_apply _ _ hv]
      rfl
    rw [ht, t01_phiTensor_left_inverse_parity labels hn h1 n w.val w.property.1
      w.property.2.1 w.property.2.2, extendWordTest_apply _ _ w.property]
  have hBA := leftInverse_wordFunctions h0 (fun h => h1 (List.mem_cons_of_mem _ h)) A B hAB
  let g (w : W0 labels n) := f ([], w.val)
  have hf : B (A g) v = f ([], v.val) := congrFun (hBA g) v
  rw [← hf]
  apply parityEval_congr_mem
  intro d w hw
  obtain ⟨hlen, hwlast, hwlabels⟩ :=
    t01_one_support labels n v.val h1 v.property.2.1 v.property.2.2 hw
  have hword : w.length = n ∧ w.getLastD 0 ≠ 1 ∧ ∀ x ∈ w, x ∈ (1 :: labels) :=
    ⟨hlen.trans v.property.1, hwlast, hwlabels⟩
  change _ = extendWordTest (A g) w
  rw [extendWordTest_apply _ _ hword]
  apply parityEval_congr_mem
  intro e p hp
  obtain ⟨hu, ht⟩ := phiTensor_pure_W0 labels n h0 ⟨w, hword⟩ hp
  rw [extendWordTest_apply _ _ ht]
  exact congrArg f (Prod.ext hu rfl)

end ZagierConfluence

namespace ZagierConfluence

private def mapTerms (g : Word → Word) (terms : Terms) : Terms :=
  terms.map fun (c, w) => (c, g w)

private theorem parityEval_mapTerms (g : Word → Word) (terms : Terms) (f : Word → ZMod 2) :
    parityEval f (mapTerms g terms) = parityEval (fun w => f (g w)) terms := by
  simpa only [mapTerms, one_mul, Int.cast_one] using parityEval_weighted_map f g 1 terms

private def deleteChain (steps : List ℕ) (terms : Terms) : Terms :=
  steps.foldl (fun ts a => linearMapTerms (deleteLetter a 0 0) ts) terms

private def secondDeleteChain : List ℕ → (Word × Word → ZMod 2) → Word × Word → ZMod 2
  | [], f => f
  | a :: steps, f => secondDeleteTest a 0 (secondDeleteChain steps f)

private theorem secondDeleteChain_eval (steps : List ℕ) (terms : Terms) (u : Word)
    (f : Word × Word → ZMod 2) :
    parityEval (fun t => secondDeleteChain steps f (u, t)) terms =
      parityEval (fun t => f (u, t)) (deleteChain steps terms) := by
  induction steps generalizing terms with
  | nil => rfl
  | cons a steps ih =>
    change parityEval (fun t => parityEval (fun v => secondDeleteChain steps f (u, v))
      (deleteLetter a 0 0 t)) terms =
        parityEval (fun t => f (u, t)) (deleteChain steps (linearMapTerms (deleteLetter a 0 0) terms))
    rw [← parityEval_linearMapTerms]
    exact ih _

private theorem phiTensor_deleteChain_eval (labels : List ℕ) (hn : (0 :: labels).Nodup)
    (h1 : 1 ∉ (0 :: labels)) (steps : List ℕ) (hsteps : ∀ a ∈ steps, a ∈ (1 :: labels))
    (terms : Terms) (fuel : ℕ) (f : Word × Word → ZMod 2) :
    parityEval (fun w => tensorParityEval labels fuel w f) (deleteChain steps terms) =
      parityEval (fun w => tensorParityEval labels (fuel + steps.length) w (secondDeleteChain steps f))
        terms := by
  induction steps generalizing terms with
  | nil => rfl
  | cons a steps ih =>
    have ht : ∀ b ∈ steps, b ∈ (1 :: labels) := fun b hb => hsteps b (List.mem_cons_of_mem _ hb)
    have ha := hsteps a List.mem_cons_self
    change parityEval (fun w => tensorParityEval labels fuel w f)
        (deleteChain steps (linearMapTerms (deleteLetter a 0 0) terms)) =
      parityEval (fun w => tensorParityEval labels (fuel + steps.length + 1) w
        (secondDeleteTest a 0 (secondDeleteChain steps f))) terms
    rw [ih ht, parityEval_linearMapTerms]
    apply parityEval_congr_mem
    intro d w hw
    exact (tensorParityEval_delete_zero labels hn h1 a ha (fuel + steps.length) w
      (secondDeleteChain steps f)).symm

private theorem deleteChain_origin (steps : List ℕ) (terms : Terms) {d : ℤ} {w : Word}
    (hw : (d, w) ∈ deleteChain steps terms) :
    ∃ c u, (c, u) ∈ terms ∧ w.Sublist u ∧ w.length + steps.length = u.length := by
  induction steps generalizing terms with
  | nil => exact ⟨d, w, hw, List.Sublist.refl _, rfl⟩
  | cons a steps ih =>
    change (d, w) ∈ deleteChain steps (linearMapTerms (deleteLetter a 0 0) terms) at hw
    obtain ⟨c, u, hu, hwu, hlen⟩ := ih _ hw
    obtain ⟨⟨e, v⟩, hv, hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨⟨k, t⟩, ht, he⟩ := List.mem_map.mp hu
    have heq : t = u := congrArg Prod.snd he
    subst t
    have hlen' := deleteLetter_length a 0 0 v ht
    exact ⟨e, v, hv, hwu.trans (deleteLetter_sublist a 0 0 v ht), by simp only [List.length_cons]; omega⟩

private theorem doubleWord_length_eq (w : Word) : (doubleWord w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [doubleWord_cons, List.length_cons, ih]
    omega

private theorem doubleWord_letters (labels : List ℕ) (w : Word)
    (hw : ∀ x ∈ w, x ∈ (1 :: labels)) (x : ℕ) (hx : x ∈ doubleWord w) :
    x < 2 ∨ x ∈ labels := by
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  rcases List.mem_cons.mp hx with rfl | h
  · rcases List.mem_cons.mp (hw _ ha) with rfl | h
    · exact Or.inl (by decide)
    · exact Or.inr h
  · have hx0 := List.mem_singleton.mp h
    subst x
    exact Or.inl (by decide)

private def shuffleTest (f : Word → ZMod 2) (p : Word × Word) : ZMod 2 :=
  ((shuffle p.1 p.2).map f).sum

private theorem parityEval_shuffleTerms (f : Word → ZMod 2) (terms : List (ℤ × Word × Word)) :
    parityEval f (terms.flatMap fun (c, u, t) => (shuffle u t).map (c, ·)) =
      parityEval (shuffleTest f) terms := by
  have hmap (c : ℤ) (s : List Word) :
      parityEval f (s.map (c, ·)) = (c : ZMod 2) * (s.map f).sum := by
    induction s with
    | nil => simp [parityEval]
    | cons w s ih => simp only [List.map_cons, List.sum_cons, parityEval, ih, mul_add]
  induction terms with
  | nil => rfl
  | cons term terms ih =>
    obtain ⟨c, u, t⟩ := term
    simp only [List.flatMap_cons, parityEval_append, ih, parityEval, hmap, shuffleTest]

private theorem parityEval_phiShuffle (w : Word) (f : Word → ZMod 2) :
    parityEval f (phiShuffle w) = tensorParityEval [2] w.length w (shuffleTest f) :=
  parityEval_shuffleTerms f _

/-- Hirose's Lemma 15 for a word of the prescribed length and any permitted
sequence of auxiliary deletions, evaluated modulo two. -/
theorem phiShuffle_confluence_parity (labels : List ℕ) (hn : (0 :: labels).Nodup)
    (h1 : 1 ∉ (0 :: labels)) (n : ℕ) (v : W0 labels n) (steps : List ℕ)
    (hsteps : ∀ a ∈ steps, a ∈ labels) (hsize : steps.length ≤ 2 * n) (f : Word → ZMod 2) :
    parityEval f (linearMapTerms phiShuffle (mapTerms collapseWord
        (deleteChain steps (mapTerms doubleWord (t01 (1 :: labels) n v.val))))) =
      parityEval f (mapTerms collapseWord (deleteChain steps [(1, doubleWord v.val)])) := by
  have h0 := (List.nodup_cons.mp hn).1
  have haux : ∀ a ∈ labels, 2 ≤ a := by
    intro a ha
    have hne0 : a ≠ 0 := fun h => h0 (h ▸ ha)
    have hne1 : a ≠ 1 := fun h => h1 (List.mem_cons_of_mem _ (h ▸ ha))
    omega
  let fuel := 2 * n - steps.length
  have hfuel : fuel + steps.length = 2 * n := Nat.sub_add_cancel hsize
  let doubled := mapTerms doubleWord (t01 (1 :: labels) n v.val)
  let test (p : Word × Word) : ZMod 2 := shuffleTest f (p.1, collapseWord p.2)
  let derivTest (p : Word × Word) : ZMod 2 :=
    secondDeleteChain steps test (doubleWord p.1, doubleWord p.2)
  rw [parityEval_linearMapTerms, parityEval_mapTerms]
  change parityEval (fun w => parityEval f (phiShuffle (collapseWord w))) (deleteChain steps doubled) = _
  calc
    _ = parityEval (fun w => tensorParityEval labels fuel w test) (deleteChain steps doubled) := by
      apply parityEval_congr_mem
      intro d w hw
      obtain ⟨c, u, hu, hsub, hlen⟩ := deleteChain_origin steps doubled hw
      obtain ⟨⟨e, s⟩, hs, he⟩ := List.mem_map.mp hu
      have heq : doubleWord s = u := congrArg Prod.snd he
      subst u
      obtain ⟨hsl, _, hsm⟩ := t01_one_support labels n v.val h1 v.property.2.1 v.property.2.2 hs
      rw [doubleWord_length_eq, hsl, v.property.1] at hlen
      have hwl : w.length = fuel := by omega
      have hwm (x : ℕ) (hx : x ∈ w) : x < 2 ∨ x ∈ labels :=
        doubleWord_letters labels s hsm x (hsub.subset hx)
      rw [parityEval_phiShuffle]
      change parityEval (shuffleTest f) (phiTensor (collapseWord w).length (collapseWord w)) =
        parityEval test (phiTensorFor labels fuel w)
      rw [phiTensor_collapse_parity labels (List.nodup_cons.mp hn).2 haux w hwm, hwl]
    _ = parityEval (fun w => tensorParityEval labels (2 * n) w (secondDeleteChain steps test)) doubled := by
      rw [phiTensor_deleteChain_eval labels hn h1 steps
        (fun a ha => List.mem_cons_of_mem _ (hsteps a ha)), hfuel]
    _ = parityEval (fun w => tensorParityEval labels n w derivTest) (t01 (1 :: labels) n v.val) := by
      rw [show doubled = mapTerms doubleWord (t01 (1 :: labels) n v.val) from rfl, parityEval_mapTerms]
      apply parityEval_congr_mem
      intro d w hw
      obtain ⟨hwlen, hwlast, hwm⟩ := t01_one_support labels n v.val h1 v.property.2.1 v.property.2.2 hw
      have hwl : w.length = n := hwlen.trans v.property.1
      have hhead : w.headD 1 ≠ 0 := by
        cases w with
        | nil => decide
        | cons a w => exact noZero_of_mem_oneLabels labels h0 (a :: w) hwm a List.mem_cons_self
      change parityEval (secondDeleteChain steps test) (phiTensorFor labels (2 * n) (doubleWord w)) =
        parityEval derivTest (phiTensorFor labels n w)
      rw [← hwl, ← doubleWord_length_eq, phiTensor_double_parity labels h0 w hhead hwlast]
    _ = derivTest ([], v.val) := phiTensor_t01_parity labels hn h1 n v derivTest
    _ = parityEval f (mapTerms collapseWord (deleteChain steps [(1, doubleWord v.val)])) := by
      rw [parityEval_mapTerms]
      change secondDeleteChain steps test ([], doubleWord v.val) = _
      have h := secondDeleteChain_eval steps [(1, doubleWord v.val)] [] test
      simpa [parityEval, test, shuffleTest, shuffle, shuffleAux] using h

private theorem V_letter_bounds (j : ℕ) (k : List ℕ) {x : ℕ} (hx : x ∈ V j k) :
    x = 0 ∨ (j + 2 ≤ x ∧ x ≤ j + (k.map (· % 2)).sum + 2) := by
  induction k generalizing j with
  | nil => simp [V] at hx
  | cons a k ih =>
    simp only [V, List.mem_cons, List.mem_append] at hx
    simp only [List.map_cons, List.sum_cons]
    rcases hx with rfl | h | h
    · exact Or.inr ⟨le_rfl, by omega⟩
    · exact Or.inl (List.eq_of_mem_replicate h)
    · obtain h | ⟨hlo, hhi⟩ := ih (j + a % 2) h
      · exact Or.inl h
      · exact Or.inr ⟨by omega, by omega⟩

private theorem V_length_lower (j : ℕ) (k : List ℕ) : k.length ≤ (V j k).length := by
  induction k generalizing j with
  | nil => simp [V]
  | cons a k ih =>
    have h := ih (j + a % 2)
    simp only [V, List.length_cons, List.length_append, List.length_replicate]
    omega

private theorem oddCount_le_length (k : List ℕ) : (k.map (· % 2)).sum ≤ k.length := by
  induction k with
  | nil => simp
  | cons a k ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- The word expression on the right of Hirose's Lemma 15 for the actual
relation (R(k)), just before the parity filtration estimate of Lemma 16. -/
private def doubledVDeletions (k : List ℕ) : Terms :=
  let r := (k.map (· % 2)).sum
  mapTerms collapseWord (deleteChain ((List.range r).map (· + 2)) [(1, doubleWord (V 0 k))])

/-- The left side of Proposition 6(ii) before specialization equals the
collapsed deletion expression modulo two on every test function. -/
theorem phiShuffle_R_parity (k : List ℕ) (f : Word → ZMod 2) :
    parityEval f (linearMapTerms phiShuffle (R k)) = parityEval f (doubledVDeletions k) := by
  let r := (k.map (· % 2)).sum
  let labels := (List.range (r + 1)).map (· + 2)
  let steps := (List.range r).map (· + 2)
  have hlabel_nodup : labels.Nodup := by
    apply List.Nodup.map (f := fun a : ℕ => a + 2) _ List.nodup_range
    intro a b h
    change a + 2 = b + 2 at h
    omega
  have hlabel_aux : ∀ a ∈ labels, 2 ≤ a := by
    intro a ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
    omega
  have h0 : 0 ∉ labels := fun h => by have := hlabel_aux 0 h; omega
  have h1 : 1 ∉ (0 :: labels) := by
    intro h
    rcases List.mem_cons.mp h with h | h
    · omega
    · have := hlabel_aux 1 h
      omega
  have hhead : (V 0 k).headD 1 ≠ 0 := by
    cases k with
    | nil => decide
    | cons a k => change 2 ≠ 0; decide
  have hV : ∀ x ∈ V 0 k, x ∈ (0 :: labels) := by
    intro x hx
    obtain h | ⟨hlo, hhi⟩ := V_letter_bounds 0 k hx
    · subst x
      exact List.mem_cons_self
    · apply List.mem_cons_of_mem 0
      apply List.mem_map.mpr
      change ∃ j, j ∈ List.range (r + 1) ∧ j + 2 = x
      have hhi' : x ≤ r + 2 := by simpa only [r, zero_add] using hhi
      exact ⟨x - 2, List.mem_range.mpr (by omega), by omega⟩
  have hsteps : ∀ x ∈ steps, x ∈ labels := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr (Nat.lt_succ_of_lt (List.mem_range.mp hj)), rfl⟩
  have hsize : steps.length ≤ 2 * (V 0 k).length := by
    have h := (oddCount_le_length k).trans (V_length_lower 0 k)
    have hl : steps.length = r := by simp [steps]
    change r ≤ (V 0 k).length at h
    omega
  let v : W0 labels (V 0 k).length := ⟨V 0 k, rfl, hhead, hV⟩
  have h := phiShuffle_confluence_parity labels (List.nodup_cons.mpr ⟨h0, hlabel_nodup⟩)
      h1 (V 0 k).length v steps hsteps hsize f
  simpa only [R, doubledVDeletions, mapTerms, deleteChain, List.foldl_map,
    collapseWord, show collapseLabel = (fun a : ℕ => min a 2) from rfl,
    doubleWord, v, steps, labels, r] using h

private theorem deletionEval_zero_run {K : Type*} [CommRing K] (p : ℕ → ℕ → K)
    (left n : ℕ) (t : Word) (f : Word → K) :
    deletionEval p left (List.replicate (n + 1) 0 ++ t) f =
      (p 0 (t.headD 1) - p left 0) * f (List.replicate n 0 ++ t) +
      deletionEval p 0 t (fun v => f (List.replicate (n + 1) 0 ++ v)) := by
  induction n generalizing left f with
  | zero => rfl
  | succ n ih =>
    change (p 0 0 - p left 0) * f (List.replicate (n + 1) 0 ++ t) +
      deletionEval p 0 (List.replicate (n + 1) 0 ++ t) (fun v => f (0 :: v)) = _
    rw [ih]
    simp only [List.replicate_succ, List.cons_append]
    ring

/-- On a nonempty zero run after letter c, the total zero-deletion
coefficient only depends on c and the next label. The other two summands
respectively delete c and operate in the remaining word. -/
theorem parityEval_deleteLetter_zero_block (a c left n : ℕ) (ha : a ≠ 0) (hc : c ≠ 0)
    (t : Word) (f : Word → ZMod 2) :
    parityEval f (deleteLetter a 0 left (c :: (List.replicate (n + 1) 0 ++ t))) =
      ((if c = a then 1 else 0) - (edge a 0 left c : ZMod 2)) *
        f (List.replicate (n + 1) 0 ++ t) +
      ((if t.headD 1 = a then 1 else 0) - (if c = a then 1 else 0)) *
        f (c :: (List.replicate n 0 ++ t)) +
      parityEval (fun v => f (c :: (List.replicate (n + 1) 0 ++ v))) (deleteLetter a 0 0 t) := by
  have hleft : (edge a 0 c 0 : ZMod 2) = if c = a then 1 else 0 := by
    by_cases h : c = a <;> simp [edge, hc, h]
  have hright : (edge a 0 0 (t.headD 1) : ZMod 2) = if t.headD 1 = a then 1 else 0 := by
    simp [edge, Ne.symm ha, apply_ite]
  simp only [parityEval_deleteLetter]
  change ((edge a 0 c 0 : ZMod 2) - (edge a 0 left c : ZMod 2)) *
      f (List.replicate (n + 1) 0 ++ t) +
    deletionEval (fun x y => (edge a 0 x y : ZMod 2)) c
      (List.replicate (n + 1) 0 ++ t) (fun v => f (c :: v)) = _
  rw [deletionEval_zero_run, hleft, hright]
  ring

end ZagierConfluence

namespace ZagierConfluence

/-- Count the odd blocks, including a block of length p already begun to
the left of the current suffix. A nonzero letter begins a new block. -/
private def oddScore (p : ℕ) : Word → ℕ
  | [] => p % 2
  | x :: w => if x = 0 then oddScore (p + 1) w else p % 2 + oddScore 1 w

private theorem oddScore_zeros (n p : ℕ) (w : Word) :
    oddScore p (List.replicate n 0 ++ w) = oddScore (p + n) w := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, oddScore, if_true, ih]
    congr 1
    omega

private theorem oddScore_merge_gap (p q : ℕ) (w : Word) :
    oddScore p w ≤ oddScore q w + 1 := by
  induction w generalizing p q with
  | nil => simp only [oddScore]; omega
  | cons x w ih =>
    by_cases hx : x = 0
    · simpa only [oddScore, if_pos hx] using ih (p + 1) (q + 1)
    · simp only [oddScore, if_neg hx]; omega

/-- Any single deletion raises the odd-block count by at most one,
even if the result begins with a zero or two blocks are joined. -/
private theorem oddScore_deleteLetter (a b left p : ℕ) (w : Word)
    {d : ℤ} {v : Word} (h : (d, v) ∈ deleteLetter a b left w) :
    oddScore p v ≤ oddScore p w + 1 := by
  induction w generalizing left p v d with
  | nil => simp [deleteLetter] at h
  | cons x w ih =>
    simp only [deleteLetter, List.mem_append] at h
    rcases h with h | h
    · split at h
      · simp at h
      · simp only [List.mem_singleton, Prod.mk.injEq] at h
        rw [h.2]
        by_cases hx : x = 0
        · simpa only [oddScore, if_pos hx] using oddScore_merge_gap p (p + 1) w
        · have := oddScore_merge_gap p 1 w
          simp only [oddScore, if_neg hx]
          omega
    · obtain ⟨⟨c, u⟩, hu, heq⟩ := List.mem_map.mp h
      have hv : x :: u = v := congrArg Prod.snd heq
      rw [← hv]
      by_cases hx : x = 0
      · simpa only [oddScore, if_pos hx] using ih x (p + 1) hu
      · have := ih x 1 hu
        simp only [oddScore, if_neg hx]
        omega

private theorem oddScore_prefix_lt (u v w : Word)
    (h : ∀ p, oddScore p v < oddScore p w) (p : ℕ) :
    oddScore p (u ++ v) < oddScore p (u ++ w) := by
  induction u generalizing p with
  | nil => exact h p
  | cons a u ih =>
    by_cases ha : a = 0
    · simpa only [List.cons_append, oddScore, if_pos ha] using ih (p + 1)
    · simp only [List.cons_append, oddScore, if_neg ha, Nat.add_lt_add_iff_left]
      exact ih 1

private def block (a n : ℕ) : Word := a :: List.replicate n 0

private def activeWord (a : ℕ) (runs : List ℕ) (last : ℕ) (tail : Word) : Word :=
  (runs.flatMap fun n => block a (n + 1)) ++ (block a last ++ tail)

private theorem activeWord_cons (a k last : ℕ) (runs : List ℕ) (tail : Word) :
    activeWord a (k :: runs) last tail =
      a :: (List.replicate (k + 1) 0 ++ activeWord a runs last tail) := by
  simp [activeWord, block, List.append_assoc]

private theorem activeWord_head (a last : ℕ) (runs : List ℕ) (tail : Word) :
    (activeWord a runs last tail).headD 1 = a := by
  cases runs <;> simp [activeWord, block]

private theorem edge_zero_left (a x : ℕ) (ha : a ≠ 0) :
    (edge a 0 x a : ZMod 2) = if x = 0 then 1 else 0 := by
  by_cases h : x = 0 <;> simp [edge, ha, h]

private theorem edge_absent (a x y : ℕ) (hx : x ≠ a) (hy : y ≠ a) :
    edge a 0 x y = 0 := by
  unfold edge
  rw [if_neg]
  rintro (h | h)
  · exact hx h.1
  · exact hy h.2

private theorem deleteLetter_absent (a left : ℕ) (w : Word) (h1 : a ≠ 1)
    (hl : left ≠ a) (hw : a ∉ w) : deleteLetter a 0 left w = [] := by
  induction w generalizing left with
  | nil => rfl
  | cons x w ih =>
    have hx : x ≠ a := fun e => hw (by simp [e])
    have ht : a ∉ w := fun h => hw (List.mem_cons_of_mem _ h)
    have hh : w.headD 1 ≠ a := by
      cases w with
      | nil => exact Ne.symm h1
      | cons y ys => exact fun e => ht (by simp [← e])
    rw [deleteLetter, edge_absent a x _ hx hh, edge_absent a left x hl hx]
    simp [ih x hx ht]

private theorem derivative_prefix_absent (a left : ℕ) (u t : Word)
    (hl : left ≠ a) (hu : a ∉ u) (ht : t.headD 1 ≠ a) (f : Word → ZMod 2) :
    parityEval f (deleteLetter a 0 left (u ++ t)) =
      parityEval (fun v => f (u ++ v)) (deleteLetter a 0 (u.getLastD left) t) := by
  induction u generalizing left f with
  | nil => rfl
  | cons x u ih =>
    have hx : x ≠ a := fun e => hu (by simp [e])
    have htu : a ∉ u := fun h => hu (List.mem_cons_of_mem _ h)
    have hh : (u ++ t).headD 1 ≠ a := by
      cases u with
      | nil => exact ht
      | cons y ys => exact fun e => htu (by simp [← e])
    simp only [List.cons_append, deleteLetter, edge_absent a x _ hx hh,
      edge_absent a left x hl hx, sub_self, if_true, List.nil_append, parityEval_prefix]
    simpa only [List.getLastD_cons, List.cons_append] using ih x hx htu (fun v => f (x :: v))

/-- Consecutive blocks with the active label cancel all their internal
zero-string contractions. The sole surviving zero contraction is at
the end of the group. The head term is a possible nonzero-letter deletion. -/
private theorem derivative_activeWord (a left : ℕ) (runs : List ℕ) (n : ℕ)
    (tail : Word) (ha : a ≠ 0) (h1 : a ≠ 1) (ht : a ∉ tail)
    (f : Word → ZMod 2) :
    parityEval f (deleteLetter a 0 left (activeWord a runs (n + 1) tail)) =
      (if left = 0 then 0 else f (activeWord a runs (n + 1) tail).tail) -
      f (activeWord a runs n tail) := by
  induction runs generalizing left f with
  | nil =>
    have hh : tail.headD 1 ≠ a := by
      cases tail with
      | nil => exact Ne.symm h1
      | cons x xs => exact fun e => ht (by simp [← e])
    simp only [activeWord, List.flatMap_nil, List.nil_append, block, List.cons_append]
    rw [parityEval_deleteLetter_zero_block a a left n ha ha tail f]
    rw [edge_zero_left _ _ ha, deleteLetter_absent a 0 tail h1 (Ne.symm ha) ht]
    simp only [if_neg hh]
    by_cases hl : left = 0 <;> simp [hl, parityEval, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
  | cons k runs ih =>
    simp only [activeWord_cons]
    rw [parityEval_deleteLetter_zero_block a a left k ha ha _ f,
      edge_zero_left _ _ ha, activeWord_head, ih 0 (fun v => f (a :: (List.replicate (k + 1) 0 ++ v)))]
    by_cases hl : left = 0 <;> simp [hl, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]

private theorem oddScore_start (p : ℕ) (w : Word) (hw : w.headD 1 ≠ 0) :
    oddScore p w = p % 2 + oddScore 0 w := by
  cases w with
  | nil => simp [oddScore]
  | cons a w =>
    change a ≠ 0 at hw
    simp only [oddScore, if_neg hw, Nat.zero_mod, zero_add]

private theorem oddScore_append (p : ℕ) (u w : Word) (hw : w.headD 1 ≠ 0) :
    oddScore p (u ++ w) = oddScore p u + oddScore 0 w := by
  induction u generalizing p with
  | nil => exact oddScore_start p w hw
  | cons a u ih =>
    by_cases ha : a = 0
    · simpa only [List.cons_append, oddScore, if_pos ha] using ih (p + 1)
    · simp only [List.cons_append, oddScore, if_neg ha, ih, Nat.add_assoc]

private theorem oddScore_block (a n p : ℕ) (w : Word) (ha : a ≠ 0) :
    oddScore p (block a n ++ w) = p % 2 + oddScore (n + 1) w := by
  simp only [block, List.cons_append, oddScore, if_neg ha, oddScore_zeros]
  rw [Nat.add_comm 1 n]

private theorem getLastD_absent (a x : ℕ) (u : Word) (hx : x ≠ a) (hu : a ∉ u) :
    u.getLastD x ≠ a := by
  induction u generalizing x with
  | nil => exact hx
  | cons y u ih =>
    have hy : y ≠ a := fun h => hu (by simp [h])
    simpa only [List.getLastD_cons] using ih y hy (fun h => hu (List.mem_cons_of_mem _ h))

private theorem parityEval_deleteLetter_cons (a b left x : ℕ) (w : Word)
    (f : Word → ZMod 2) :
    parityEval f (deleteLetter a b left (x :: w)) =
      ((edge a b x (w.headD 1) : ZMod 2) - (edge a b left x : ZMod 2)) * f w +
      parityEval (fun v => f (x :: v)) (deleteLetter a b x w) := by
  simp only [parityEval_deleteLetter]
  rfl

private theorem edge_zero_right (a x : ℕ) (ha : a ≠ 0) :
    (edge a 0 x 0 : ZMod 2) = if x = a then 1 else 0 := by
  by_cases h : x = a <;> simp [edge, ha, Ne.symm ha, h]

/-- Once an odd block has been processed, the only exceptional boundary
term shortens that block or joins it to the first active block. Both
operations decrease the odd count by one. -/
private theorem derivative_active_after_odd (a c q : ℕ) (u : Word)
    (runs : List ℕ) (n : ℕ) (t : Word)
    (ha : a ≠ 0) (h1 : a ≠ 1) (hc : c ≠ 0) (hca : c ≠ a)
    (hq : q % 2 = 0) (hu : a ∉ u) (ht : a ∉ t) (f : Word → ZMod 2)
    (hf : ∀ w, oddScore 0 w <
      oddScore 0 (u ++ (block c q ++ activeWord a runs (n + 1) t)) → f w = 0) :
    parityEval f (deleteLetter a 0 0 (u ++ (block c q ++ activeWord a runs (n + 1) t))) =
      -f (u ++ (block c q ++ activeWord a runs n t)) := by
  let w := activeWord a runs (n + 1) t
  let v := activeWord a runs n t
  have hw : w.headD 1 = a := activeWord_head _ _ _ _
  have hw0 : w.headD 1 ≠ 0 := hw ▸ ha
  have hbefore : (block c q ++ w).headD 1 ≠ a := hca
  have hl : u.getLastD 0 ≠ a := getLastD_absent a 0 u (Ne.symm ha) hu
  change parityEval f (deleteLetter a 0 0 (u ++ (block c q ++ w))) =
    -f (u ++ (block c q ++ v))
  rw [derivative_prefix_absent a 0 u _ (Ne.symm ha) hu hbefore]
  have hswap (g : Word → ZMod 2) (l : ℕ) :
      parityEval g (deleteLetter a 0 l w) = (if l = 0 then 0 else g w.tail) - g v :=
    derivative_activeWord a l runs n t ha h1 ht g
  cases q with
  | zero =>
    change parityEval (fun x => f (u ++ x)) (deleteLetter a 0 (u.getLastD 0) (c :: w)) =
      -f (u ++ c :: v)
    rw [parityEval_deleteLetter_cons, hw, edge_absent a _ _ hl hca,
      show (edge a 0 c a : ZMod 2) = 0 by rw [edge_zero_left _ _ ha, if_neg hc],
      hswap (fun x => f (u ++ c :: x)) c, if_neg hc]
    have hdrop : f (u ++ c :: w.tail) = 0 := by
      apply hf
      apply oddScore_prefix_lt
      intro p
      have hwt : oddScore 1 w = 1 + oddScore 1 w.tail := by
        cases he : w with
        | nil =>
          have h : 1 = a := by simpa only [he, List.headD_nil] using hw
          exact (h1 h.symm).elim
        | cons x xs =>
          have hx : x ≠ 0 := by simpa only [he, List.headD_cons] using hw0
          simp [oddScore, hx]
      change oddScore p (block c 0 ++ w.tail) < oddScore p (block c 0 ++ w)
      rw [oddScore_block c 0 p _ hc, oddScore_block c 0 p _ hc]
      change p % 2 + oddScore 1 w.tail < p % 2 + oddScore 1 w
      omega
    simp [hdrop]
  | succ q =>
    change parityEval (fun x => f (u ++ x))
      (deleteLetter a 0 (u.getLastD 0) (c :: (List.replicate (q + 1) 0 ++ w))) =
      -f (u ++ c :: (List.replicate (q + 1) 0 ++ v))
    rw [parityEval_deleteLetter_zero_block a c _ q ha hc w (fun x => f (u ++ x)),
      hw, edge_absent a _ _ hl hca,
      hswap (fun x => f (u ++ c :: (List.replicate (q + 1) 0 ++ x))) 0]
    have hdrop : f (u ++ c :: (List.replicate q 0 ++ w)) = 0 := by
      apply hf
      apply oddScore_prefix_lt
      intro p
      change oddScore p (block c q ++ w) < oddScore p (block c (q + 1) ++ w)
      rw [oddScore_block c q p w hc, oddScore_block c (q + 1) p w hc,
        oddScore_start (q + 1) w hw0, oddScore_start (q + 1 + 1) w hw0]
      omega
    simp [hca, hdrop]

private def evenPrefix (a : ℕ) (runs : List ℕ) : Word :=
  runs.flatMap fun n => block a (n + 1)

private def indexBlocks (zeros : ℕ → ℕ) (j : ℕ) : List ℕ → Word
  | [] => []
  | x :: xs => block (j + 2) (zeros x) ++ indexBlocks zeros (j + x % 2) xs

private def roundedZeros (x : ℕ) : ℕ := x + x % 2 - 1

private theorem indexBlocks_start (zeros : ℕ → ℕ) (j : ℕ) (k : List ℕ) :
    (indexBlocks zeros j k).headD 1 ≠ 0 := by
  cases k <;> simp [indexBlocks, block]

private theorem indexBlocks_bound (zeros : ℕ → ℕ) (j : ℕ) (k : List ℕ)
    {x : ℕ} (hx : x ∈ indexBlocks zeros j k) : x = 0 ∨ j + 2 ≤ x := by
  induction k generalizing j with
  | nil => simp [indexBlocks] at hx
  | cons y k ih =>
    simp only [indexBlocks, block, List.cons_append, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · exact Or.inr le_rfl
    · exact Or.inl (List.eq_of_mem_replicate hx)
    · obtain h | h := ih (j + y % 2) hx
      · exact Or.inl h
      · exact Or.inr (by omega)

private theorem oddScore_round (j : ℕ) (k : List ℕ) (hk : ∀ x ∈ k, 0 < x) :
    oddScore 0 (indexBlocks roundedZeros j k) = 0 := by
  induction k generalizing j with
  | nil => rfl
  | cons x k ih =>
    have hx := hk x List.mem_cons_self
    simp only [indexBlocks]
    rw [oddScore_block _ _ _ _ (by omega), Nat.zero_mod, zero_add,
      oddScore_start _ _ (indexBlocks_start _ _ _),
      ih (j + x % 2) (fun y hy => hk y (List.mem_cons_of_mem _ hy))]
    unfold roundedZeros
    omega

private theorem evenPrefix_bound (a : ℕ) (runs : List ℕ) {x : ℕ}
    (hx : x ∈ evenPrefix a runs) : x = 0 ∨ x = a := by
  obtain ⟨n, _, hx⟩ := List.mem_flatMap.mp hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact Or.inr rfl
  · exact Or.inl (List.eq_of_mem_replicate hx)

private theorem evenPrefix_append (a : ℕ) (u v : List ℕ) :
    evenPrefix a (u ++ v) = evenPrefix a u ++ evenPrefix a v :=
  List.flatMap_append

private theorem evenPrefix_start (a : ℕ) (runs : List ℕ) (t : Word)
    (ha : a ≠ 0) (ht : t.headD 1 ≠ 0) :
    (evenPrefix a runs ++ t).headD 1 ≠ 0 := by
  cases runs with
  | nil => exact ht
  | cons n runs => exact ha

private theorem oddScore_evenPrefix (a : ℕ) (runs : List ℕ) (ha : a ≠ 0)
    (hr : ∀ n ∈ runs, n % 2 = 0) : oddScore 0 (evenPrefix a runs) = 0 := by
  induction runs with
  | nil => rfl
  | cons n runs ih =>
    have hn := hr n List.mem_cons_self
    change oddScore 0 (block a (n + 1) ++ evenPrefix a runs) = 0
    have hh : (evenPrefix a runs).headD 1 ≠ 0 := by
      cases runs with
      | nil => exact (by decide : (1 : ℕ) ≠ 0)
      | cons _ _ => exact ha
    rw [oddScore_block _ _ _ _ ha, Nat.zero_mod, zero_add, oddScore_start _ _ hh,
      ih (fun k hk => hr k (List.mem_cons_of_mem _ hk))]
    omega

private def applyDeletions (steps : List ℕ) (f : Word → ZMod 2) (w : Word) : ZMod 2 :=
  secondDeleteChain steps (fun p => f p.2) ([], w)

private theorem applyDeletions_cons (a : ℕ) (steps : List ℕ) (f : Word → ZMod 2) (w : Word) :
    applyDeletions (a :: steps) f w =
      parityEval (applyDeletions steps f) (deleteLetter a 0 0 w) := rfl

private theorem applyDeletions_eval (steps : List ℕ) (f : Word → ZMod 2) (w : Word) :
    applyDeletions steps f w = parityEval f (deleteChain steps [(1, w)]) := by
  simpa only [applyDeletions, parityEval, Int.cast_one, one_mul, add_zero] using
    secondDeleteChain_eval steps [(1, w)] [] (fun p => f p.2)

private theorem applyDeletions_vanish (steps : List ℕ) (f : Word → ZMod 2) (w : Word)
    (hf : ∀ v, oddScore 0 v ≤ oddScore 0 w + steps.length → f v = 0) :
    applyDeletions steps f w = 0 := by
  induction steps generalizing w with
  | nil => exact hf w (by simp)
  | cons a steps ih =>
    rw [applyDeletions_cons, ← parityEval_zero (deleteLetter a 0 0 w)]
    apply parityEval_congr_mem
    intro d v hv
    apply ih
    intro u hu
    have h := oddScore_deleteLetter a 0 0 0 w hv
    apply hf
    simp only [List.length_cons]
    omega

private def oddNumber (k : List ℕ) : ℕ := (k.map (· % 2)).sum

private theorem oddNumber_cons (x : ℕ) (k : List ℕ) :
    oddNumber (x :: k) = x % 2 + oddNumber k := rfl

private def derivativeLabels (j : ℕ) (k : List ℕ) : List ℕ :=
  (List.range' j (oddNumber k)).map (· + 2)

/-- Induct through unprocessed indices. The even prefix of the current
label is collected until its first odd index. At that index one deletion
acts, and only the contracted final block contributes above the cutoff. -/
private theorem applyDeletions_indexBlocks (k : List ℕ) (j : ℕ) (done : Word)
    (runs : List ℕ) (f : Word → ZMod 2)
    (hk : ∀ x ∈ k, 0 < x) (hr : ∀ q ∈ runs, q % 2 = 0)
    (hd : ∀ x ∈ done, x < j + 2)
    (hshape : done = [] ∨ ∃ u c q, done = u ++ block c q ∧ c ≠ 0 ∧ q % 2 = 0)
    (hf : ∀ w, oddScore 0 w + 2 ≤ oddScore 0 done + oddNumber k → f w = 0) :
    applyDeletions (derivativeLabels j k) f
      (done ++ (evenPrefix (j + 2) runs ++ indexBlocks roundedZeros j k)) =
      f (done ++ (evenPrefix (j + 2) runs ++ indexBlocks (· - 1) j k)) := by
  induction k generalizing j done runs f with
  | nil => rfl
  | cons x k ih =>
    have hx := hk x List.mem_cons_self
    have hkt : ∀ y ∈ k, 0 < y := fun y hy => hk y (List.mem_cons_of_mem _ hy)
    by_cases he : x % 2 = 0
    · have hzer : roundedZeros x = x - 1 := by simp [roundedZeros, he]
      have hblock : x - 2 + 1 = x - 1 := by omega
      have hr' : ∀ q ∈ runs ++ [x - 2], q % 2 = 0 := by
        intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact hr q hq
        · have hqx := List.mem_singleton.mp hq
          omega
      have hf' : ∀ w, oddScore 0 w + 2 ≤ oddScore 0 done + oddNumber k → f w = 0 := by
        simpa only [oddNumber_cons, he, zero_add] using hf
      have h := ih j done (runs ++ [x - 2]) f hkt hr' hd hshape hf'
      have hadd : evenPrefix (j + 2) [x - 2] = block (j + 2) (x - 1) := by
        simp [evenPrefix, hblock]
      simpa only [derivativeLabels, oddNumber_cons, he, zero_add, Nat.add_zero, indexBlocks,
        hzer, evenPrefix_append, hadd, List.append_assoc] using h
    · have ho : x % 2 = 1 := by omega
      let a := j + 2
      let q := x - 1
      let t := indexBlocks roundedZeros (j + 1) k
      let steps := derivativeLabels (j + 1) k
      let g := applyDeletions steps f
      have ha : a ≠ 0 := by dsimp [a]; omega
      have ha1 : a ≠ 1 := by dsimp [a]; omega
      have hq : q % 2 = 0 := by dsimp [q]; omega
      have hzer : roundedZeros x = q + 1 := by unfold roundedZeros q; omega
      have ht : a ∉ t := by
        intro hm
        obtain h | h := indexBlocks_bound roundedZeros (j + 1) k hm
        · exact ha h
        · dsimp [a] at h; omega
      have ht0 : t.headD 1 ≠ 0 := indexBlocks_start _ _ _
      have hsteps : derivativeLabels j (x :: k) = a :: steps := by
        simp only [derivativeLabels, oddNumber_cons, ho, Nat.add_comm 1 (oddNumber k),
          List.range'_succ, List.map_cons]
        rfl
      have hlen : steps.length = oddNumber k := by simp [steps, derivativeLabels]
      have hin : oddScore 0 (done ++ activeWord a runs (q + 1) t) = oddScore 0 done := by
        change oddScore 0 (done ++ (evenPrefix a runs ++ (block a (q + 1) ++ t))) = _
        rw [oddScore_append _ done _ (evenPrefix_start a runs _ ha (by exact ha)),
          oddScore_append _ (evenPrefix a runs) _ (by exact ha), oddScore_evenPrefix a runs ha hr,
          oddScore_block _ _ _ _ ha, oddScore_start _ t ht0]

        rw [show oddScore 0 t = 0 from oddScore_round (j + 1) k hkt]
        omega
      have hg : ∀ w, oddScore 0 w <
          oddScore 0 (done ++ activeWord a runs (q + 1) t) → g w = 0 := by
        intro w hw
        apply applyDeletions_vanish
        intro v hv
        apply hf
        rw [hin] at hw
        rw [hlen] at hv
        rw [oddNumber_cons, ho]
        omega
      have hactive :
          parityEval g (deleteLetter a 0 0 (done ++ activeWord a runs (q + 1) t)) =
            g (done ++ activeWord a runs q t) := by
        rcases hshape with hdnil | ⟨u, c, p, hdone, hc, hp⟩
        · simpa only [hdnil, List.nil_append, if_true, zero_sub,
            ZMod.neg_eq_self_mod_two] using derivative_activeWord a 0 runs q t ha ha1 ht g
        · have hc_lt := hd c (by rw [hdone]; simp [block])
          have hu : a ∉ u := fun ham => by
            have hlt := hd a (by rw [hdone]; exact List.mem_append_left _ ham)
            exact Nat.lt_irrefl a hlt
          have hca : c ≠ a := Nat.ne_of_lt hc_lt
          simp only [hdone, List.append_assoc] at hg ⊢
          rw [derivative_active_after_odd a c p u runs q t ha ha1 hc hca hp hu ht g hg,
            ZMod.neg_eq_self_mod_two]
      let grown := done ++ (evenPrefix a runs ++ block a q)
      have hnew : ∀ v ∈ grown, v < j + 1 + 2 := by
        intro v hv
        rcases List.mem_append.mp hv with hv | hv
        · have := hd v hv
          omega
        · rcases List.mem_append.mp hv with hv | hv
          · obtain h | h := evenPrefix_bound a runs hv <;> dsimp [a] at * <;> omega
          · rcases List.mem_cons.mp hv with rfl | hv
            · dsimp [a]; omega
            · have := List.eq_of_mem_replicate hv
              omega
      have hsc : oddScore 0 grown = oddScore 0 done + 1 := by
        change oddScore 0 (done ++ (evenPrefix a runs ++ block a q)) = _
        rw [oddScore_append _ done _ (evenPrefix_start a runs _ ha (by exact ha)),
          oddScore_append _ (evenPrefix a runs) _ (by exact ha),
          oddScore_evenPrefix a runs ha hr]
        have hblock := oddScore_block a q 0 [] ha
        rw [List.append_nil] at hblock
        rw [hblock]
        simp only [oddScore]
        omega
      have hshape' : grown = [] ∨ ∃ u c p, grown = u ++ block c p ∧ c ≠ 0 ∧ p % 2 = 0 :=
        Or.inr ⟨done ++ evenPrefix a runs, a, q, (List.append_assoc _ _ _).symm, ha, hq⟩
      have hf' : ∀ w, oddScore 0 w + 2 ≤ oddScore 0 grown + oddNumber k → f w = 0 := by
        intro w hw
        apply hf
        rw [hsc] at hw
        rw [oddNumber_cons, ho]
        omega
      have hi := ih (j + 1) grown [] f hkt (by simp) hnew hshape' hf'
      rw [hsteps, applyDeletions_cons]
      simp only [indexBlocks, ho, hzer]
      change parityEval g (deleteLetter a 0 0 (done ++ activeWord a runs (q + 1) t)) = _
      rw [hactive]
      simpa only [g, activeWord, grown, evenPrefix, List.flatMap_nil,
        List.nil_append, List.append_assoc] using hi

private theorem doubleWord_zeros (n : ℕ) :
    doubleWord (List.replicate n 0) = List.replicate (2 * n) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, doubleWord_cons, ih, show 2 * (n + 1) = (2 * n) + 1 + 1 by omega]
    rfl

private theorem doubleWord_V_eq_blocks (k : List ℕ) (j : ℕ) (hk : ∀ x ∈ k, 0 < x) :
    doubleWord (V j k) = indexBlocks roundedZeros j k := by
  induction k generalizing j with
  | nil => rfl
  | cons x k ih =>
    have hx := hk x List.mem_cons_self
    have hlen : 2 * ((x + x % 2) / 2 - 1) + 1 = roundedZeros x := by
      unfold roundedZeros
      omega
    simp only [V, doubleWord_cons, doubleWord_append, doubleWord_zeros,
      ih (j + x % 2) (fun y hy => hk y (List.mem_cons_of_mem _ hy)),
      indexBlocks, block, List.cons_append, ← hlen, List.replicate_succ]

private theorem oddScore_map (g : ℕ → ℕ) (hg : ∀ a, g a = 0 ↔ a = 0)
    (p : ℕ) (w : Word) : oddScore p (w.map g) = oddScore p w := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih => simp only [List.map_cons, oddScore, hg, ih]

private theorem oddScore_collapse (w : Word) :
    oddScore 0 (collapseWord w) = oddScore 0 w := by
  apply oddScore_map
  intro a
  change min a 2 = 0 ↔ a = 0
  omega

private def auxIndexWord : List ℕ → Word
  | [] => []
  | x :: xs => block 2 (x - 1) ++ auxIndexWord xs

private theorem collapse_indexBlocks (k : List ℕ) (j : ℕ) :
    collapseWord (indexBlocks (· - 1) j k) = auxIndexWord k := by
  induction k generalizing j with
  | nil => rfl
  | cons x k ih =>
    have h := ih (j + x % 2)
    unfold collapseWord at h
    simp only [indexBlocks, collapseWord, List.map_append, h, auxIndexWord,
      block, List.map_cons, List.map_replicate,
      show collapseLabel (j + 2) = 2 from (collapseLabel_two (j + 2)).2 (by omega),
      show collapseLabel 0 = 0 from rfl]

/-- The odd-block filtration of Hirose's Lemma 16 modulo two, after
collapsing the auxiliary labels. The equality is tested against every
function vanishing two or more levels below the input index. -/
theorem doubledVDeletions_oddFiltration (k : List ℕ) (hk : ∀ x ∈ k, 0 < x)
    (f : Word → ZMod 2) (hf : ∀ w, oddScore 0 w + 2 ≤ oddNumber k → f w = 0) :
    parityEval f (doubledVDeletions k) = f (auxIndexWord k) := by
  let g := fun w => f (collapseWord w)
  have hg : ∀ w, oddScore 0 w + 2 ≤ oddNumber k → g w = 0 := by
    intro w hw
    apply hf
    simpa only [oddScore_collapse] using hw
  have h := applyDeletions_indexBlocks k 0 [] [] g hk (by simp) (by simp) (Or.inl rfl)
    (by simpa only [oddScore, Nat.zero_mod, zero_add] using hg)
  simp only [applyDeletions_eval, List.nil_append, evenPrefix, List.flatMap_nil, g,
    collapse_indexBlocks] at h
  simpa only [doubledVDeletions, parityEval_mapTerms, List.range_eq_range', derivativeLabels,
    oddNumber, doubleWord_V_eq_blocks k 0 hk] using h

theorem phiShuffle_R_oddFiltration (k : List ℕ) (hk : ∀ x ∈ k, 0 < x)
    (f : Word → ZMod 2) (hf : ∀ w, oddScore 0 w + 2 ≤ oddNumber k → f w = 0) :
    parityEval f (linearMapTerms phiShuffle (R k)) = f (auxIndexWord k) := by
  rw [phiShuffle_R_parity, doubledVDeletions_oddFiltration k hk f hf]

end ZagierConfluence

namespace ZagierConfluence

private theorem deleteLetter_absent_suffix (a c left : ℕ) (w : Word)
    (h1 : a ≠ 1) (hc : c ≠ 0) (hca : c ≠ a) (hw : a ∉ w) :
    deleteLetter a 0 left (c :: w) = [] := by
  have hh : w.headD 1 ≠ a := by
    cases w with
    | nil => exact Ne.symm h1
    | cons x xs => exact fun h => hw (by simp [← h])
  rw [deleteLetter, edge_absent a c _ hca hh,
    show edge a 0 left c = 0 by simp [edge, hc, hca],
    deleteLetter_absent a c w h1 hca hw]
  rfl

private theorem deleteLetter_preserve_suffix (a c left : ℕ) (u w : Word)
    (h1 : a ≠ 1) (hc : c ≠ 0) (hca : c ≠ a) (hw : a ∉ w)
    {d : ℤ} {v : Word} (hm : (d, v) ∈ deleteLetter a 0 left (u ++ c :: w)) :
    ∃ t, v = t ++ c :: w := by
  induction u generalizing left d v with
  | nil => simp only [List.nil_append, deleteLetter_absent_suffix a c left w h1 hc hca hw,
      List.not_mem_nil] at hm
  | cons x u ih =>
    simp only [List.cons_append, deleteLetter, List.mem_append] at hm
    rcases hm with hm | hm
    · split at hm
      · simp at hm
      · exact ⟨u, congrArg Prod.snd (List.mem_singleton.mp hm)⟩
    · obtain ⟨⟨e, v'⟩, he, hmap⟩ := List.mem_map.mp hm
      obtain ⟨t, ht⟩ := ih x he
      refine ⟨x :: t, ?_⟩
      simpa only [List.cons_append, ht] using (congrArg Prod.snd hmap).symm

private theorem deleteChain_preserve_suffix (steps : List ℕ) (c : ℕ) (w : Word)
    (hc : c ≠ 0) (hsteps : ∀ a ∈ steps, a ≠ 1 ∧ c ≠ a ∧ a ∉ w)
    (terms : Terms) (ht : ∀ d v, (d, v) ∈ terms → ∃ u, v = u ++ c :: w)
    {d : ℤ} {v : Word} (hv : (d, v) ∈ deleteChain steps terms) :
    ∃ u, v = u ++ c :: w := by
  induction steps generalizing terms with
  | nil => exact ht d v hv
  | cons a steps ih =>
    have ha := hsteps a List.mem_cons_self
    apply ih (fun b hb => hsteps b (List.mem_cons_of_mem _ hb)) _ _ hv
    intro e p hp
    obtain ⟨⟨e', p'⟩, hp', hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨⟨z, v'⟩, hz, heq⟩ := List.mem_map.mp hp
    obtain ⟨u, rfl⟩ := ht e' p' hp'
    obtain ⟨u', hu'⟩ := deleteLetter_preserve_suffix a c 0 u w ha.1 hc ha.2.1 ha.2.2 hz
    exact ⟨u', (congrArg Prod.snd heq).symm.trans hu'⟩

private theorem deleteLetter_two_terminal_zeros (a b left : ℕ) (u : Word)
    {d : ℤ} {v : Word} (hm : (d, v) ∈ deleteLetter a b left (u ++ [0, 0])) :
    ∃ t, v = t ++ [0] := by
  induction u generalizing left d v with
  | nil =>
    have hlen := deleteLetter_length a b left ([] ++ [0, 0]) hm
    have hsub := deleteLetter_sublist a b left ([] ++ [0, 0]) hm
    cases v with
    | nil => simp at hlen
    | cons x v =>
      have hx : x = 0 := by simpa using hsub.subset (List.mem_cons_self (a := x) (l := v))
      change v.length + 1 + 1 = 2 at hlen
      have hv : v = [] := List.length_eq_zero_iff.mp (by omega)
      exact ⟨[], by simp [hx, hv]⟩
  | cons x u ih =>
    simp only [List.cons_append, deleteLetter, List.mem_append] at hm
    rcases hm with hm | hm
    · split at hm
      · simp at hm
      · refine ⟨u ++ [0], ?_⟩
        have he : v = u ++ [0, 0] := congrArg Prod.snd (List.mem_singleton.mp hm)
        rw [List.append_assoc]
        exact he
    · obtain ⟨⟨e, v'⟩, he, hmap⟩ := List.mem_map.mp hm
      obtain ⟨t, ht⟩ := ih x he
      refine ⟨x :: t, ?_⟩
      simpa only [List.cons_append, ht] using (congrArg Prod.snd hmap).symm

private theorem oddNumber_append (u v : List ℕ) :
    oddNumber (u ++ v) = oddNumber u + oddNumber v := by
  simp only [oddNumber, List.map_append, List.sum_append]

private theorem indexBlocks_append (zeros : ℕ → ℕ) (j : ℕ) (u v : List ℕ) :
    indexBlocks zeros j (u ++ v) =
      indexBlocks zeros j u ++ indexBlocks zeros (j + oddNumber u) v := by
  induction u generalizing j with
  | nil => rfl
  | cons x u ih =>
    simp only [List.cons_append, indexBlocks, oddNumber_cons, ih, Nat.add_assoc, List.append_assoc]

private theorem derivativeLabels_append (j : ℕ) (u v : List ℕ) :
    derivativeLabels j (u ++ v) = derivativeLabels j u ++ derivativeLabels (j + oddNumber u) v := by
  unfold derivativeLabels
  rw [← List.map_append, List.range'_append_1, oddNumber_append]

private theorem getLastD_snoc (u : Word) (x d : ℕ) : (u ++ [x]).getLastD d = x := by
  induction u generalizing d with
  | nil => rfl
  | cons y u ih => simpa only [List.cons_append, List.getLastD_cons] using ih y

private theorem replicate_trailing_zero (q : ℕ) :
    List.replicate (q + 1) 0 = List.replicate q 0 ++ [0] := by
  rw [List.replicate_add]
  rfl

/-- No earlier label can act on the last block. The final label is used
only when the last index is odd, when its doubled block contains at
least two zeros. This makes λ plain specialization on every summand. -/
private theorem doubledVDeletions_terminal (k : List ℕ) (hk : ∀ x ∈ k, 0 < x)
    (hlast : 2 ≤ k.getLastD 2) {d : ℤ} {v : Word}
    (hv : (d, v) ∈ doubledVDeletions k) : v = [] ∨ ∃ u, v = u ++ [0] := by
  change (d, v) ∈ mapTerms collapseWord
    (deleteChain ((List.range (oddNumber k)).map (· + 2)) [(1, doubleWord (V 0 k))]) at hv
  rw [List.range_eq_range'] at hv
  change (d, v) ∈ mapTerms collapseWord
    (deleteChain (derivativeLabels 0 k) [(1, doubleWord (V 0 k))]) at hv
  obtain ⟨⟨e, w⟩, hw, hm⟩ := List.mem_map.mp hv
  have heq : v = collapseWord w := (congrArg Prod.snd hm).symm
  rw [doubleWord_V_eq_blocks k 0 hk] at hw
  by_cases hnil : k = []
  · subst k
    have h : w = [] := congrArg Prod.snd (List.mem_singleton.mp hw)
    exact Or.inl (by rw [heq, h]; rfl)
  · let pre := k.dropLast
    let x := k.getLast hnil
    have hkx : pre ++ [x] = k := List.dropLast_concat_getLast hnil
    let c := oddNumber pre + 2
    let zeros := List.replicate (roundedZeros x) 0
    let init := indexBlocks roundedZeros 0 pre
    have hx : 2 ≤ x := by rw [← hkx, getLastD_snoc] at hlast; exact hlast
    have hc : c ≠ 0 := by dsimp [c]; omega
    have hsupport : ∀ a ∈ derivativeLabels 0 pre, a ≠ 1 ∧ c ≠ a ∧ a ∉ zeros := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      have hir : i < oddNumber pre := by
        simpa only [zero_add] using (List.mem_range'_1.mp hi).2
      refine ⟨by omega, ?_, ?_⟩
      · dsimp [c]; omega
      · intro h
        have := List.eq_of_mem_replicate h
        omega
    have hterminal :
        indexBlocks roundedZeros 0 k = init ++ c :: zeros := by
      rw [← hkx, indexBlocks_append]
      simp only [init, indexBlocks, zero_add, block, List.append_nil, c, zeros]
    rw [hterminal, ← hkx, derivativeLabels_append] at hw
    have hprefix : ∀ b y, (b, y) ∈ deleteChain (derivativeLabels 0 pre) [(1, init ++ c :: zeros)] →
        ∃ u, y = u ++ c :: zeros := by
      intro b y hy
      apply deleteChain_preserve_suffix _ _ _ hc hsupport _ _ hy
      intro b' y' hy'
      exact ⟨init, congrArg Prod.snd (List.mem_singleton.mp hy')⟩
    have hs : ∃ u, w = u ++ [0] := by
      by_cases he : x % 2 = 0
      · have hstep : derivativeLabels (0 + oddNumber pre) [x] = [] := by
          simp [derivativeLabels, oddNumber, he]
        rw [hstep, List.append_nil] at hw
        obtain ⟨u, rfl⟩ := hprefix e w hw
        have hn : 0 < roundedZeros x := by unfold roundedZeros; omega
        obtain ⟨n, hn'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
        refine ⟨u ++ c :: List.replicate n 0, ?_⟩
        simp only [zeros, hn', replicate_trailing_zero, List.cons_append, List.append_assoc]
      · have ho : x % 2 = 1 := by omega
        have hstep : derivativeLabels (0 + oddNumber pre) [x] = [c] := by
          simp [derivativeLabels, oddNumber, ho, c]
        rw [hstep, deleteChain, List.foldl_append] at hw
        change (e, w) ∈ linearMapTerms (deleteLetter c 0 0)
          (deleteChain (derivativeLabels 0 pre) [(1, init ++ c :: zeros)]) at hw
        obtain ⟨⟨b, y⟩, hy, hmap⟩ := List.mem_flatMap.mp hw
        obtain ⟨⟨z, v'⟩, hv', heq'⟩ := List.mem_map.mp hmap
        obtain ⟨u, rfl⟩ := hprefix b y hy
        have hn : roundedZeros x = (roundedZeros x - 2) + 1 + 1 := by unfold roundedZeros; omega
        have hz : zeros = List.replicate (roundedZeros x - 2) 0 ++ [0, 0] := by
          unfold zeros
          conv_lhs => rw [hn]
          rw [replicate_trailing_zero, replicate_trailing_zero, List.append_assoc]
          rfl
        rw [hz, ← List.cons_append, ← List.append_assoc] at hv'
        obtain ⟨u', hu'⟩ := deleteLetter_two_terminal_zeros c 0 0 _ hv'
        exact ⟨u', (congrArg Prod.snd heq').symm.trans hu'⟩
    obtain ⟨u, hu⟩ := hs
    exact Or.inr ⟨collapseWord u, by simp only [heq, hu, collapseWord, List.map_append,
      List.map_cons, List.map_nil, show collapseLabel 0 = 0 from rfl]⟩

private theorem lambdaRestricted_terminal (w : Word)
    (hw : w = [] ∨ ∃ u, w = u ++ [0]) :
    lambdaRestricted w = [(1, specialize w)] := by
  rcases hw with rfl | ⟨u, rfl⟩
  · rfl
  · have hr : ((u ++ [0]).reverse.takeWhile (· == 2)).length = 0 := by
      simp [List.reverse_append]
    have hs : shuffle (u ++ [0]) [] = [u ++ [0]] := by
      cases u <;> rfl
    simp only [lambdaRestricted, regularize, hr, zero_add, List.range_one, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, Nat.sub_zero, List.take_length, List.replicate_zero,
      pow_zero, hs, List.map_cons, List.map_nil]

private theorem specialize_auxIndexWord (k : List ℕ) :
    specialize (auxIndexWord k) = indexWord k := by
  induction k with
  | nil => rfl
  | cons x k ih =>
    have h := ih
    unfold specialize at h
    simp [auxIndexWord, indexWord, specialize, block, h]

private theorem oddScore_specialize (w : Word) : oddScore 0 (specialize w) = oddScore 0 w := by
  apply oddScore_map
  intro a
  split <;> omega

private theorem oddScore_indexWord (p : ℕ) (k : List ℕ) (hk : ∀ x ∈ k, 0 < x) :
    oddScore p (indexWord k) = p % 2 + oddNumber k := by
  induction k generalizing p with
  | nil => simp [oddScore, indexWord, oddNumber]
  | cons x k ih =>
    have hx := hk x List.mem_cons_self
    change oddScore p (block 1 (x - 1) ++ indexWord k) = _
    rw [oddScore_block _ _ _ _ (by decide), ih _ (fun y hy => hk y (List.mem_cons_of_mem _ hy)),
      oddNumber_cons]
    rw [show x - 1 + 1 = x by omega]

/-- The actual shuffle component after regularization. Its mod-two
coefficient at a word of no lower odd grade is the Kronecker coefficient
of the input binary index word. -/
theorem regularizedShuffle_coefficient (k b : List ℕ)
    (hk : ∀ x ∈ k, 0 < x) (hb : ∀ x ∈ b, 0 < x)
    (hlast : 2 ≤ k.getLastD 2) (hgrade : oddNumber k ≤ oddNumber b) :
    (coefficient (linearMapTerms lambdaRestricted (linearMapTerms phiShuffle (R k)))
      (indexWord b) : ZMod 2) = if indexWord k = indexWord b then 1 else 0 := by
  let f : Word → ZMod 2 := fun w => if w = indexWord b then 1 else 0
  let g : Word → ZMod 2 := fun w => f (specialize w)
  have hg : ∀ w, oddScore 0 w + 2 ≤ oddNumber k → g w = 0 := by
    intro w hw
    change (if specialize w = indexWord b then 1 else 0) = 0
    rw [if_neg]
    intro he
    have h := oddScore_specialize w
    rw [he, oddScore_indexWord 0 b hb, Nat.zero_mod, zero_add] at h
    omega
  rw [← parityEval_coefficient]
  change parityEval f (linearMapTerms lambdaRestricted (linearMapTerms phiShuffle (R k))) = _
  rw [parityEval_linearMapTerms, phiShuffle_R_parity]
  calc
    _ = parityEval g (doubledVDeletions k) := by
      apply parityEval_congr_mem
      intro d w hw
      rw [lambdaRestricted_terminal w (doubledVDeletions_terminal k hk hlast hw)]
      change (1 : ZMod 2) * g w + 0 = g w
      simp
    _ = g (auxIndexWord k) := doubledVDeletions_oddFiltration k hk g hg
    _ = _ := by simp only [g, f, specialize_auxIndexWord]

end ZagierConfluence

namespace ZagierConfluence

/-- No two adjacent letters are zero. -/
abbrev NoAdjacentZeros (w : Word) : Prop :=
  w.IsChain (fun a b => a ≠ 0 ∨ b ≠ 0)

private theorem linearMapTerms_mem {f : Word → Terms} {ts : Terms} {c : ℤ} {v : Word}
    (h : (c, v) ∈ linearMapTerms f ts) :
    ∃ d u e, (d, u) ∈ ts ∧ (e, v) ∈ f u := by
  obtain ⟨⟨d, u⟩, hu, h⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨e, t⟩, ht, he⟩ := List.mem_map.mp h
  have htv : t = v := congrArg Prod.snd he
  exact ⟨d, u, e, hu, htv ▸ ht⟩

private theorem deleteLetter_count_zero (a b left : ℕ) (w : Word)
    {c : ℤ} {v : Word} (hm : (c, v) ∈ deleteLetter a b left w) :
    w.count 0 ≤ v.count 0 + 1 := by
  induction w generalizing left c v with
  | nil => simp [deleteLetter] at hm
  | cons x xs ih =>
    simp only [deleteLetter, List.mem_append] at hm
    rcases hm with hm | hm
    · split at hm
      · simp at hm
      · simp only [List.mem_singleton, Prod.mk.injEq] at hm
        rw [← hm.2]
        by_cases hx : x = 0 <;> simp [hx]
    · obtain ⟨⟨d, ys⟩, hys, heq⟩ := List.mem_map.mp hm
      have hcount := ih x hys
      have hv : x :: ys = v := congrArg Prod.snd heq
      rw [← hv]
      by_cases hx : x = 0 <;> simp [hx] at * <;> omega

/-- Keep the left endpoint in the invariant, so a deletion cannot introduce
an initial zero. The only potential new pair of zeros occurs when the two
neighbors of the deleted letter coincide, giving coefficient zero. -/
private theorem deleteLetter_no_adjacent_zero (a b left : ℕ) (w : Word)
    {c : ℤ} {v : Word} (hm : (c, v) ∈ deleteLetter a b left w)
    (hw : NoAdjacentZeros (left :: w)) : NoAdjacentZeros (left :: v) := by
  induction w generalizing left c v with
  | nil => simp [deleteLetter] at hm
  | cons x xs ih =>
    simp only [deleteLetter, List.mem_append] at hm
    rcases hm with hm | hm
    · split at hm
      · simp at hm
      · rename_i hc
        simp only [List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨_, heq⟩ := hm
        rw [heq]
        cases xs with
        | nil => simp [NoAdjacentZeros]
        | cons y ys =>
          apply List.isChain_cons_cons.mpr
          refine ⟨?_, hw.tail.tail⟩
          by_cases hl : left = 0
          · right
            intro hy
            subst left
            subst y
            exact hc (by simp [edge, and_comm, or_comm])
          · exact Or.inl hl
    · obtain ⟨⟨d, ys⟩, hys, heq⟩ := List.mem_map.mp hm
      have hv : x :: ys = v := congrArg Prod.snd heq
      rw [← hv]
      apply List.isChain_cons_cons.mpr
      exact ⟨(List.isChain_cons_cons.mp hw).1, ih x hys hw.tail⟩

private theorem t01_support {labels : List ℕ} (hl : ∀ a ∈ labels, a ≠ 0)
    (fuel : ℕ) (w : Word) {c : ℤ} {v : Word}
    (hm : (c, v) ∈ t01 labels fuel w) :
    v.length = w.length ∧ ∀ a ∈ v, a ≠ 0 := by
  induction fuel generalizing w c v with
  | zero =>
    cases w <;> simp [t01] at hm
    simp [hm.2]
  | succ fuel ih =>
    cases w with
    | nil =>
      simp [t01] at hm
      simp [hm.2]
    | cons x xs =>
      simp only [t01, List.mem_flatMap] at hm
      obtain ⟨a, ha, hlin⟩ := hm
      obtain ⟨d, u, e, hu, hev⟩ := linearMapTerms_mem hlin
      obtain ⟨⟨b, t⟩, ht, ht'⟩ := List.mem_map.mp hev
      have hv : a :: t = v := congrArg Prod.snd ht'
      obtain ⟨hLen, hNonzero⟩ := ih u ht
      have hdel := deleteLetter_length a 0 0 (x :: xs) hu
      rw [← hv]
      constructor
      · simp only [List.length_cons] at *
        omega
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact hl _ ha
        · exact hNonzero j hj

private theorem V_length (j : ℕ) (k : List ℕ) (hk : ∀ a ∈ k, 0 < a) :
    2 * (V j k).length = k.sum + (k.map (· % 2)).sum := by
  induction k generalizing j with
  | nil => rfl
  | cons a k ih =>
    have ha := hk a (List.mem_cons_self ..)
    have hi := ih (j + a % 2) (fun b hb => hk b (List.mem_cons_of_mem _ hb))
    simp only [V, List.length_cons, List.length_append, List.length_replicate,
      List.sum_cons, List.map_cons]
    omega

private theorem doubled_support (w : Word) (h : ∀ a ∈ w, a ≠ 0) :
    NoAdjacentZeros (0 :: w.flatMap (fun a => [a, 0])) ∧
      (w.flatMap (fun a => [a, 0])).count 0 = w.length ∧
      (w.flatMap (fun a => [a, 0])).length = 2 * w.length := by
  induction w with
  | nil => simp [NoAdjacentZeros]
  | cons a w ih =>
    have ha := h a (List.mem_cons_self ..)
    have hw := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp [List.isChain_cons_cons, ha, hw.1, hw.2.1, hw.2.2, Nat.mul_succ]

private def applyDeletionsWordSupport (indices : List ℕ) (ts : Terms) : Terms :=
  indices.foldl (fun terms j => linearMapTerms (deleteLetter (j + 2) 0 0) terms) ts

private theorem applyDeletions_support (indices : List ℕ) (ts : Terms)
    {c : ℤ} {v : Word} (hv : (c, v) ∈ applyDeletionsWordSupport indices ts) :
    ∃ d u, (d, u) ∈ ts ∧ (NoAdjacentZeros (0 :: u) → NoAdjacentZeros (0 :: v)) ∧
      v.length + indices.length = u.length ∧ u.count 0 ≤ v.count 0 + indices.length := by
  induction indices generalizing ts with
  | nil => exact ⟨c, v, hv, id, by simp, by simp⟩
  | cons j js ih =>
    let ts' := linearMapTerms (deleteLetter (j + 2) 0 0) ts
    obtain ⟨d, u, hu, hsep, hlen, hcount⟩ :=
      ih ts' (show (c, v) ∈ applyDeletionsWordSupport js ts' from hv)
    obtain ⟨a, t, b, ht, hb⟩ := linearMapTerms_mem hu
    have hdel := deleteLetter_length (j + 2) 0 0 t hb
    have hc := deleteLetter_count_zero (j + 2) 0 0 t hb
    refine ⟨a, t, ht, fun hs => hsep (deleteLetter_no_adjacent_zero (j + 2) 0 0 t hb hs), ?_, ?_⟩
    · simp only [List.length_cons]
      omega
    · simp only [List.length_cons]
      omega

private theorem count_zero_map_eq (f : ℕ → ℕ) (h : ∀ a, f a = 0 ↔ a = 0) (w : Word) :
    (w.map f).count 0 = w.count 0 := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [List.count_cons, h, ih]

/-- Each monomial of `R(k)` has weight `k.sum`, begins with a nonzero letter
when nonempty, has no adjacent zeros, and retains at least half the weight
minus the odd-entry count as zeros. -/
theorem R_support (k : List ℕ) (hk : ∀ a ∈ k, 0 < a)
    {c : ℤ} {w : Word} (hw : (c, w) ∈ R k) :
    NoAdjacentZeros (0 :: w) ∧ w.length = k.sum ∧
    k.sum ≤ 2 * w.count 0 + (k.map (· % 2)).sum ∧ (∀ a ∈ w, a ≤ 2) := by
  simp only [R] at hw
  obtain ⟨⟨d, u⟩, hu, hu'⟩ := List.mem_map.mp hw
  have heq : u.map (fun a => min a 2) = w := congrArg Prod.snd hu'
  obtain ⟨e, t, ht, hsep, hlen, hc⟩ := applyDeletions_support _ _ hu
  obtain ⟨⟨f, v⟩, hv, hv'⟩ := List.mem_map.mp ht
  have heq' : v.flatMap (fun a => [a, 0]) = t := congrArg Prod.snd hv'
  subst t
  have hlabels : ∀ a ∈ 1 :: (List.range ((k.map (· % 2)).sum + 1)).map (· + 2), a ≠ 0 := by
    intro a ha
    simp only [List.mem_cons, List.mem_map] at ha
    rcases ha with rfl | ⟨b, _, rfl⟩ <;> omega
  obtain ⟨hvl, hnonzero⟩ := t01_support hlabels _ _ hv
  obtain ⟨hdsep, hdc, hdl⟩ := doubled_support v hnonzero
  have hV := V_length 0 k hk
  have hmin (a : ℕ) : min a 2 = 0 ↔ a = 0 := by omega
  have humap : (u.map (fun a => min a 2)).count 0 = u.count 0 :=
    count_zero_map_eq _ hmin _
  rw [← heq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hmap := List.isChain_map_of_isChain (S := fun a b : ℕ => a ≠ 0 ∨ b ≠ 0)
      (fun a => min a 2) (fun a b h => h.imp (mt (hmin a).mp) (mt (hmin b).mp)) (hsep hdsep)
    exact hmap
  · simp only [List.length_map, List.length_range] at hlen ⊢
    omega
  · rw [humap]
    simp only [List.length_range] at hc
    omega
  · intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact Nat.min_le_right _ _

end ZagierConfluence

namespace ZagierConfluence

private theorem shuffleAux_perm_append (fuel : ℕ) (u v : Word) {s : Word}
    (hs : s ∈ shuffleAux fuel u v) : s.Perm (u ++ v) := by
  induction fuel generalizing u v s with
  | zero =>
    cases u <;> cases v <;> simp [shuffleAux] at hs ⊢ <;> simp [hs]
  | succ fuel ih =>
    cases u with
    | nil =>
      simp only [shuffleAux, List.mem_singleton] at hs
      simp [hs]
    | cons a u =>
      cases v with
      | nil =>
        simp only [shuffleAux, List.mem_singleton] at hs
        simp [hs]
      | cons b v =>
        simp only [shuffleAux, List.mem_append, List.mem_map] at hs
        rcases hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
        · exact (ih u (b :: v) ht).cons a
        · exact List.perm_cons_append_cons b (ih (a :: u) v ht)

theorem shuffle_perm_append {u v s : Word} (hs : s ∈ shuffle u v) :
    s.Perm (u ++ v) :=
  shuffleAux_perm_append _ u v hs

private abbrev NoDoubleZero (w : Word) :=
  List.IsChain (fun a b : ℕ => a ≠ 0 ∨ b ≠ 0) w

private theorem noDoubleZero_cons_of_nonzero {a : ℕ} {v : Word}
    (ha : a ≠ 0) (hv : NoDoubleZero v) : NoDoubleZero (a :: v) :=
  hv.cons (fun _ _ => Or.inl ha)

private theorem noDoubleZero_prefix_nonzeros (a : ℕ) (v : Word)
    (hv : ∀ b ∈ v, b ≠ 0) : NoDoubleZero (a :: v) := by
  induction v generalizing a with
  | nil => exact .singleton _
  | cons b v ih =>
    have hs := ih b (fun d hd => hv d (List.mem_cons_of_mem _ hd))
    exact hs.cons_cons (Or.inr (hv b (List.mem_cons_self)))

private theorem shuffleAux_noDoubleZero_cons (fuel : ℕ) (a : ℕ) (u v : Word)
    {s : Word} (hs : s ∈ shuffleAux fuel u v) (hu : NoDoubleZero (a :: u))
    (hv : ∀ b ∈ v, b ≠ 0) : NoDoubleZero (a :: s) := by
  induction fuel generalizing a u v s with
  | zero =>
    cases u with
    | nil =>
      simp only [shuffleAux, List.mem_singleton] at hs
      rw [hs]
      exact noDoubleZero_prefix_nonzeros a v hv
    | cons x u =>
      cases v with
      | nil =>
        simp only [shuffleAux, List.mem_singleton] at hs
        rwa [hs]
      | cons b v => simp [shuffleAux] at hs
  | succ fuel ih =>
    cases u with
    | nil =>
      simp only [shuffleAux, List.mem_singleton] at hs
      rw [hs]
      exact noDoubleZero_prefix_nonzeros a v hv
    | cons x u =>
      cases v with
      | nil =>
        simp only [shuffleAux, List.mem_singleton] at hs
        rw [hs]
        exact hu
      | cons b v =>
        simp only [shuffleAux, List.mem_append, List.mem_map] at hs
        rcases hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
        · have htail : NoDoubleZero (x :: u) := hu.tail
          exact (ih x u (b :: v) ht htail hv).cons_cons hu.rel
        · have hb := hv b List.mem_cons_self
          have htail : NoDoubleZero (x :: u) := hu.tail
          have hbu := noDoubleZero_cons_of_nonzero hb htail
          have hv' (d : ℕ) (hd : d ∈ v) := hv d (List.mem_cons_of_mem _ hd)
          exact (ih b (x :: u) v ht hbu hv').cons_cons (Or.inr hb)

theorem shuffle_noAdjacentZeros {u v s : Word} (hs : s ∈ shuffle u v)
    (hu : List.IsChain (fun a b : ℕ => a ≠ 0 ∨ b ≠ 0) u)
    (hv : ∀ b ∈ v, b ≠ 0) :
    List.IsChain (fun a b : ℕ => a ≠ 0 ∨ b ≠ 0) s := by
  have h := shuffleAux_noDoubleZero_cons _ 2 u v hs
    (noDoubleZero_cons_of_nonzero (by decide) hu) hv
  exact h.tail

private theorem append_replicate_of_trailing_twos (w : Word) (i : ℕ)
    (hi : i ≤ (w.reverse.takeWhile (· == 2)).length) :
    w.take (w.length - i) ++ List.replicate i 2 = w := by
  let tailTwos := w.reverse.takeWhile (· == 2)
  have hPrefix : tailTwos <+: w.reverse := List.takeWhile_prefix _
  have hReplicate : tailTwos = List.replicate tailTwos.length 2 := by
    apply List.eq_replicate_of_mem
    intro a ha
    exact beq_iff_eq.mp (List.all_eq_true.mp List.all_takeWhile a ha)
  have hTake : w.reverse.take i = List.replicate i 2 := by
    calc
      w.reverse.take i = tailTwos.take i := by
        obtain ⟨rest, hRest⟩ := hPrefix
        rw [← hRest, List.take_append_of_le_length hi]
      _ = List.replicate i 2 := by
        conv_lhs => rw [hReplicate]
        rw [List.take_replicate, min_eq_left hi]
  have hReverse := congrArg List.reverse (List.take_append_drop i w.reverse)
  simpa only [List.reverse_append, hTake, List.reverse_replicate, List.drop_reverse,
    List.reverse_reverse] using hReverse

private theorem regularize_mem_shuffle {w s : Word} {c : ℤ}
    (hs : (c, s) ∈ regularize w) :
    ∃ i ≤ (w.reverse.takeWhile (· == 2)).length,
      s ∈ shuffle (w.take (w.length - i)) (List.replicate i 2) := by
  simp only [regularize, List.mem_flatMap, List.mem_range, List.mem_map] at hs
  obtain ⟨i, hi, t, ht, heq⟩ := hs
  exact ⟨i, Nat.lt_succ_iff.mp hi, (Prod.mk.inj heq).2 ▸ ht⟩

/-- Regularization terms only move copies of `2` from the trailing block. -/
theorem regularize_perm {w s : Word} {c : ℤ} (hs : (c, s) ∈ regularize w) :
    s.Perm w := by
  obtain ⟨i, hi, ht⟩ := regularize_mem_shuffle hs
  simpa only [append_replicate_of_trailing_twos w i hi] using shuffle_perm_append ht

theorem regularize_length {w s : Word} {c : ℤ} (hs : (c, s) ∈ regularize w) :
    s.length = w.length :=
  (regularize_perm hs).length_eq

theorem regularize_count_zero {w s : Word} {c : ℤ} (hs : (c, s) ∈ regularize w) :
    s.count 0 = w.count 0 :=
  (regularize_perm hs).count_eq 0

theorem regularize_alphabet {w s : Word} {c : ℤ} (hs : (c, s) ∈ regularize w)
    {bound : ℕ} (hw : ∀ a ∈ w, a ≤ bound) : ∀ a ∈ s, a ≤ bound :=
  fun a ha => hw a ((regularize_perm hs).subset ha)

theorem regularize_noAdjacentZeros {w s : Word} {c : ℤ} (hs : (c, s) ∈ regularize w)
    (hw : List.IsChain (fun a b : ℕ => a ≠ 0 ∨ b ≠ 0) w) :
    List.IsChain (fun a b : ℕ => a ≠ 0 ∨ b ≠ 0) s := by
  obtain ⟨i, _, ht⟩ := regularize_mem_shuffle hs
  apply shuffle_noAdjacentZeros ht (hw.take _)
  intro a ha
  rw [List.eq_of_mem_replicate ha]
  decide

end ZagierConfluence

namespace ZagierConfluence

/-- The duality term of Hirose's relation, as an integer word sum. -/
def dualPart (k : List ℕ) : Terms :=
  linearMapTerms dual (linearMapTerms lambdaRestricted (R k))

/-- The shuffle-projection term of Hirose's relation, before subtraction. -/
def shufflePart (k : List ℕ) : Terms :=
  linearMapTerms lambdaRestricted (linearMapTerms phiShuffle (R k))

theorem coefficient_hiroseRow (k : List ℕ) (w : Word) :
    coefficient (hiroseRow k) w = coefficient (dualPart k) w - coefficient (shufflePart k) w := by
  have hneg (s : Terms) :
      coefficient (s.map (fun (c, v) => (-c, v))) w = -coefficient s w := by
    induction s with
    | nil => simp [coefficient]
    | cons a s ih =>
      obtain ⟨c, v⟩ := a
      by_cases hv : v = w <;> simp [coefficient, hv] at ih ⊢ <;> omega
  unfold hiroseRow
  change coefficient (dualPart k ++ (shufflePart k).map (fun (c, v) => (-c, v))) w = _
  have hadd (s t : Terms) : coefficient (s ++ t) w = coefficient s w + coefficient t w := by
    simp [coefficient, List.sum_append]
  rw [hadd, hneg]
  omega

private theorem count_one_after_dual (f : ℕ → ℕ)
    (hf : ∀ a, f a = 1 ↔ a = 0) (w : Word) :
    (w.map f).count 1 = w.count 0 := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [List.count_cons, hf, ih]

/-- The termwise length, depth bound, and separation of ones after
specialization and duality in Proposition 6(i). -/
theorem dualPart_support (k : List ℕ) (hk : ∀ a ∈ k, 0 < a)
    {c : ℤ} {w : Word} (hw : (c, w) ∈ dualPart k) :
    w.IsChain (fun a b => a ≠ 1 ∨ b ≠ 1) ∧ w.length = k.sum ∧
      k.sum ≤ 2 * w.count 1 + (k.map (· % 2)).sum := by
  obtain ⟨d, u, e, hu, he⟩ := linearMapTerms_mem hw
  obtain ⟨a, v, b, hv, hb⟩ := linearMapTerms_mem hu
  have heq := (congrArg Prod.snd (List.mem_singleton.mp he)).symm
  change (u.reverse.map fun a => 1 - a) = w at heq
  obtain ⟨⟨q, t⟩, ht, hspec⟩ := List.mem_map.mp hb
  have hspec' : specialize t = u := congrArg Prod.snd hspec
  obtain ⟨hsep, hlen, hbound, _⟩ := R_support k hk hv
  let f : ℕ → ℕ := fun a => 1 - (if a = 2 then 1 else a)
  have hw' : w = t.reverse.map f := by
    rw [← heq, ← hspec']
    simp [specialize, List.map_reverse, List.map_map, Function.comp_def, f]
  have hf (a : ℕ) : f a = 1 ↔ a = 0 := by
    dsimp [f]
    split <;> omega
  have htsep := regularize_noAdjacentZeros ht hsep.tail
  have hrev : NoAdjacentZeros t.reverse :=
    List.isChain_reverse.mpr (htsep.imp fun _ _ h => h.symm)
  refine ⟨?_, ?_, ?_⟩
  · rw [hw']
    exact List.isChain_map_of_isChain f
      (fun a b h => h.imp (mt (hf a).mp) (mt (hf b).mp)) hrev
  · simpa [hw', regularize_length ht] using hlen
  · rw [hw', count_one_after_dual f hf, List.count_reverse, regularize_count_zero ht]
    exact hbound

private theorem indexWord_count_one (k : List ℕ) : (indexWord k).count 1 = k.length := by
  induction k with
  | nil => rfl
  | cons a k ih =>
    simp [indexWord, List.count_append, List.count_replicate, ih]

private theorem entries_ge_two_of_separated_word (k : List ℕ)
    (hk : ∀ a ∈ k, 0 < a) (hlast : 2 ≤ k.getLastD 2)
    (hs : (indexWord k).IsChain (fun a b => a ≠ 1 ∨ b ≠ 1)) :
    ∀ a ∈ k, 2 ≤ a := by
  induction k with
  | nil => simp
  | cons a t ih =>
    have htchain : (indexWord t).IsChain (fun a b => a ≠ 1 ∨ b ≠ 1) :=
      (List.isChain_append.mp (show ((1 :: List.replicate (a - 1) 0) ++ indexWord t).IsChain
        (fun a b => a ≠ 1 ∨ b ≠ 1) from hs)).2.1
    have ha : 2 ≤ a := by
      cases t with
      | nil => simpa using hlast
      | cons b t =>
        have hp := hk a List.mem_cons_self
        by_contra! hsmall
        have heq : a = 1 := by omega
        rw [heq] at hs
        have hpair : (1 : ℕ) ≠ 1 ∨ (1 : ℕ) ≠ 1 := (List.isChain_cons_cons.mp hs).1
        simp at hpair
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · apply ih (fun c hc => hk c (List.mem_cons_of_mem _ hc)) _ htchain b hb
      cases t with
      | nil => simp
      | cons c t => simpa using hlast

theorem dualPart_index_support (k b : List ℕ)
    (hk : ∀ a ∈ k, 0 < a) (hb : ∀ a ∈ b, 0 < a) (hlast : 2 ≤ b.getLastD 2)
    {c : ℤ} (hc : (c, indexWord b) ∈ dualPart k) :
    (∀ a ∈ b, 2 ≤ a) ∧ b.sum = k.sum ∧
      k.sum ≤ 2 * b.length + (k.map (· % 2)).sum := by
  obtain ⟨hsep, hlen, hdepth⟩ := dualPart_support k hk hc
  exact ⟨entries_ge_two_of_separated_word b hb hlast hsep,
    indexWord_length b hb ▸ hlen, indexWord_count_one b ▸ hdepth⟩

theorem coefficient_eq_zero_of_absent (ts : Terms) (w : Word)
    (h : ∀ c, (c, w) ∉ ts) : coefficient ts w = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨d, v⟩ := t
    have hv : v ≠ w := by
      rintro rfl
      exact h d (by simp)
    have ht : ∀ c, (c, w) ∉ ts :=
      fun c hc => h c (List.mem_cons_of_mem _ hc)
    simp [coefficient, hv] at ih ⊢
    exact ih ht

end ZagierConfluence

namespace ZagierConfluence

/-- Read a reversed word by counting zeros up to its next 1. The output
order agrees with the descending-series index convention. -/
private def readReversed (zeros : ℕ) : Word → List ℕ
  | [] => []
  | a :: v => if a = 0 then readReversed (zeros + 1) v
    else (zeros + 1) :: readReversed 0 v

def reversedWordIndex (w : Word) : List ℕ := readReversed 0 w.reverse

private theorem readReversed_replicate_zero (n z : ℕ) (v : Word) :
    readReversed z (List.replicate n 0 ++ v) = readReversed (z + n) v := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    change readReversed (z + 1) (List.replicate n 0 ++ v) = readReversed (z + (n + 1)) v
    rw [ih, show z + 1 + n = z + (n + 1) by omega]

private theorem readReversed_indexWord_append (k : List ℕ) (hk : ∀ a ∈ k, 0 < a)
    (v : Word) :
    readReversed 0 ((indexWord k).reverse ++ v) = k.reverse ++ readReversed 0 v := by
  induction k generalizing v with
  | nil => rfl
  | cons a k ih =>
    have ha := hk a List.mem_cons_self
    have hk' : ∀ b ∈ k, 0 < b := fun b hb => hk b (List.mem_cons_of_mem _ hb)
    simp only [indexWord, List.reverse_cons, List.reverse_append, List.reverse_replicate,
      List.append_assoc]
    rw [ih hk', readReversed_replicate_zero]
    simp only [Nat.zero_add, List.singleton_append, readReversed, Nat.one_ne_zero, if_false]
    rw [show a - 1 + 1 = a by omega]

theorem reversedWordIndex_indexWord (k : List ℕ) (hk : ∀ a ∈ k, 0 < a) :
    reversedWordIndex (indexWord k) = k.reverse := by
  simpa [reversedWordIndex, readReversed] using readReversed_indexWord_append k hk []

theorem indexWord_injective_on_positive {k b : List ℕ}
    (hk : ∀ a ∈ k, 0 < a) (hb : ∀ a ∈ b, 0 < a)
    (h : indexWord k = indexWord b) : k = b := by
  have heq := congrArg reversedWordIndex h
  rw [reversedWordIndex_indexWord k hk, reversedWordIndex_indexWord b hb] at heq
  simpa using congrArg List.reverse heq

private theorem indexWord_append (s t : List ℕ) :
    indexWord (s ++ t) = indexWord s ++ indexWord t := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [indexWord, ih, List.append_assoc]

private theorem encode_readReversed (v : Word) (z : ℕ)
    (hbin : ∀ a ∈ v, a = 0 ∨ a = 1) (hLast : v.getLastD 1 = 1) (hz : v = [] → z = 0) :
    (indexWord (readReversed z v).reverse).reverse = List.replicate z 0 ++ v := by
  induction v generalizing z with
  | nil => simp [hz rfl, readReversed, indexWord]
  | cons a v ih =>
    have hv : ∀ b ∈ v, b = 0 ∨ b = 1 := fun b hb => hbin b (List.mem_cons_of_mem _ hb)
    have hl : v.getLastD 1 = 1 := by
      cases v with
      | nil => rfl
      | cons b v => exact hLast
    rcases hbin a List.mem_cons_self with h0 | h1
    · subst a
      have hn : v ≠ [] := by
        intro hnil
        subst v
        simp at hLast
      change (indexWord (readReversed (z + 1) v).reverse).reverse = _
      rw [ih (z + 1) hv hl (fun hnil => (hn hnil).elim)]
      simp [List.replicate_succ', List.append_assoc]
    · subst a
      simp only [readReversed, Nat.one_ne_zero, if_false, List.reverse_cons, indexWord_append,
        List.reverse_append, ih 0 hv hl (fun _ => rfl), indexWord, List.append_nil, List.reverse_cons, List.reverse_replicate, Nat.add_sub_cancel]
      simp [List.append_assoc]

/-- Every binary word with admissible first letter has the canonical
block representation. The terminal-zero condition is separate. -/
theorem indexWord_reversedWordIndex (w : Word)
    (hbin : ∀ a ∈ w, a = 0 ∨ a = 1) (hfirst : w.headD 1 = 1) :
    indexWord (reversedWordIndex w).reverse = w := by
  have h := encode_readReversed w.reverse 0
    (fun a ha => hbin a (List.mem_reverse.mp ha)) (by simpa using hfirst) (fun _ => rfl)
  simpa [reversedWordIndex] using congrArg List.reverse h

end ZagierConfluence

/- The matrix argument for Hirose's Hoffman spanning theorem. -/

open scoped BigOperators
open ZagierMZV

namespace ZagierConfluence

/-- Hirose (arXiv:2610.23719v1, §1.3): an integer matrix which is lower
triangular with unit diagonal modulo two, when ordered by a grade, has
nonzero determinant. The grade need not distinguish the indices. -/
theorem det_ne_zero_of_mod_two
    {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → ℕ)
    (M : Matrix ι ι ℤ)
    (hM : ∀ i j, r i ≤ r j → (M i j : ZMod 2) = if i = j then 1 else 0) :
    M.det ≠ 0 := by
  let f : ℤ →+* ZMod 2 := Int.castRingHom _
  let A : Matrix ι ι (ZMod 2) := M.map f
  have hdiag (i : ι) : A i i = 1 := by
    simpa [A, f] using hM i i le_rfl
  have hmove (σ : Equiv.Perm ι) (hσ : σ ≠ 1) :
      ∃ i, σ i ≠ i ∧ r (σ i) ≤ r i := by
    by_contra! h
    have hle (i : ι) : r i ≤ r (σ i) := by
      by_cases hi : σ i = i
      · rw [hi]
      · exact (h i hi).le
    have hex : ∃ i, σ i ≠ i := by
      by_contra! he
      exact hσ (Equiv.ext he)
    obtain ⟨i, hi⟩ := hex
    have hlt := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => hle j)
      ⟨i, Finset.mem_univ i, h i hi⟩
    rw [Equiv.sum_comp] at hlt
    exact (lt_irrefl _) hlt
  have hdet : A.det = 1 := by
    classical
    rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm ι)]
    · simp [hdiag]
    · intro σ _ hσ
      obtain ⟨i, hi, hle⟩ := hmove σ hσ
      have hz : A (σ i) i = 0 := by
        simpa [A, f, hi] using hM (σ i) i hle
      have hprod : (∏ j, A (σ j) j) = 0 :=
        Finset.prod_eq_zero (f := fun j => A (σ j) j) (Finset.mem_univ i) hz
      rw [hprod, smul_zero]
    · simp
  intro hm
  have h := (f.map_det M).trans hdet
  exact zero_ne_one (by simpa only [hm, map_zero] using h)

/-- Invertible rational combinations of values in a submodule imply that
each value is in the same submodule. -/
theorem mem_of_matrix_relations
    {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℚ V]
    (P : Submodule ℚ V) (x : ι → V) (M : Matrix ι ι ℤ) (hdet : M.det ≠ 0)
    (hrows : ∀ i, (∑ j, (M i j : ℚ) • x j) ∈ P) (i : ι) : x i ∈ P := by
  let f : ℤ →+* ℚ := Int.castRingHom _
  let B : Matrix ι ι ℚ := f.mapMatrix M
  have hunit : IsUnit B.det :=
    (isUnit_iff_ne_zero).mpr (by
      change (f.mapMatrix M).det ≠ 0
      rw [← f.map_det M]
      change (M.det : ℚ) ≠ 0
      exact Int.cast_ne_zero.mpr hdet)
  have hrow (j : ι) : (∑ k, B j k • x k) ∈ P := hrows j
  have hcomb : (∑ j, B⁻¹ i j • (∑ k, B j k • x k)) ∈ P :=
    P.sum_mem fun j _ => P.smul_mem _ (hrow j)
  have heq : (∑ j, B⁻¹ i j • (∑ k, B j k • x k)) = x i := by
    calc
      (∑ j, B⁻¹ i j • (∑ k, B j k • x k)) =
          ∑ k, (B⁻¹ * B) i k • x k := by
        simp only [Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, mul_smul]
        exact Finset.sum_comm
      _ = x i := by
        rw [Matrix.nonsing_inv_mul B hunit]
        simp [Matrix.one_apply]
  rwa [heq] at hcomb

abbrev AdmissibleAt (n : ℕ) := {s : List ℕ // AdmissibleIndex s ∧ weight s = n}

def IsHoffman (s : List ℕ) : Prop := ∀ a ∈ s, a = 2 ∨ a = 3

abbrev HoffmanAt (n : ℕ) := {s : AdmissibleAt n // IsHoffman s.val}

abbrev OtherAt (n : ℕ) := {s : AdmissibleAt n // ¬ IsHoffman s.val}

def oddEntries (s : List ℕ) : ℕ := (s.map (fun a => a % 2)).sum

theorem oddEntries_reverse (s : List ℕ) : oddEntries s.reverse = oddEntries s := by
  simp [oddEntries, List.map_reverse, List.sum_reverse]

/-- The integer bound used in Hirose's Lemma 14 after applying duality. -/
theorem oddEntries_bound {s : List ℕ} (h : ∀ a ∈ s, 2 ≤ a) :
    oddEntries s + 2 * s.length ≤ weight s ∧
      (¬ IsHoffman s → oddEntries s + 2 * s.length + 2 ≤ weight s) := by
  induction s with
  | nil => simp [oddEntries, weight, IsHoffman]
  | cons a t ih =>
    have ha : 2 ≤ a := h a (by simp)
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have hodd : oddEntries (a :: t) = a % 2 + oddEntries t := rfl
    have hweight : weight (a :: t) = a + weight t := rfl
    rw [hodd, hweight, List.length_cons]
    constructor
    · have := ht.1
      omega
    · intro hg
      by_cases hag : a = 2 ∨ a = 3
      · have htg : ¬ IsHoffman t := by
          intro hgood
          apply hg
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact hag
          · exact hgood b hb
        have := ht.2 htg
        omega
      · have := ht.1
        omega

private theorem positive_of_admissible {s : List ℕ} (ha : AdmissibleIndex s)
    {a : ℕ} (hm : a ∈ s) : 1 ≤ a := by
  cases s with
  | nil => simp at hm
  | cons h t =>
    change 1 < h ∧ ∀ b ∈ t, 0 < b at ha
    rcases List.mem_cons.mp hm with e | hm
    · subst a
      omega
    · exact ha.2 a hm

instance (n : ℕ) : Finite (AdmissibleAt n) := by
  classical
  change ({s : List ℕ | AdmissibleIndex s ∧ weight s = n}).Finite
  have hfinite : {l : List (Fin (n + 1)) | l.length ≤ n}.Finite :=
    List.finite_length_le _ _
  apply (hfinite.image (List.map Fin.val)).subset
  rintro s ⟨ha, hw⟩
  have hlen : s.length ≤ n := by
    rw [← hw]
    exact List.length_le_sum_of_one_le s (fun _ hm => positive_of_admissible ha hm)
  let t : List (Fin (n + 1)) := s.attach.map fun a =>
    ⟨a.val, Nat.lt_succ_of_le (by
      rw [← hw]
      exact List.le_sum_of_mem a.property)⟩
  exact ⟨t, by simpa [t] using hlen, by simp [t, List.map_map, Function.comp_def]⟩

noncomputable instance (n : ℕ) : Fintype (HoffmanAt n) := Fintype.ofFinite _
noncomputable instance (n : ℕ) : Fintype (OtherAt n) := Fintype.ofFinite _

/-- Integer coefficients of the confluence relations after expressing
each row in the descending index convention of `multiZeta`. -/
structure ConfluenceRows (n : ℕ) where
  nonHoffman : Matrix (OtherAt n) (OtherAt n) ℤ
  hoffman : Matrix (OtherAt n) (HoffmanAt n) ℤ
  mod_two : ∀ i j, oddEntries i.val.val ≤ oddEntries j.val.val →
    (nonHoffman i j : ZMod 2) = (if i = j then 1 else 0)
  sound : ∀ i,
    (∑ j, (nonHoffman i j : ℚ) • multiZeta j.val.val) +
    (∑ j, (hoffman i j : ℚ) • multiZeta j.val.val) = 0

/-- Convert Hirose's word coefficients to MZV coefficients. Each index
is already reversed to match the pinned series, so the remaining
factor is the sign `(-1)^depth` of its iterated integral. -/
def wordSign (s : List ℕ) : ℤ := (-1) ^ s.length

theorem wordSign_mod_two (s : List ℕ) : (wordSign s : ZMod 2) = 1 := by
  have h : ((-1 : ℤ) : ZMod 2) = 1 := by decide
  rw [wordSign, Int.cast_pow, h, one_pow]

noncomputable def confluenceRowsOfWords
    {n : ℕ} (A : Matrix (OtherAt n) (OtherAt n) ℤ)
    (B : Matrix (OtherAt n) (HoffmanAt n) ℤ)
    (hMod : ∀ i j, oddEntries i.val.val ≤ oddEntries j.val.val →
      (A i j : ZMod 2) = (if i = j then 1 else 0))
    (hEval : ∀ i,
      (∑ j, ((A i j * wordSign j.val.val : ℤ) : ℚ) • multiZeta j.val.val) +
      (∑ j, ((B i j * wordSign j.val.val : ℤ) : ℚ) • multiZeta j.val.val) = 0) :
    ConfluenceRows n where
  nonHoffman i j := A i j * wordSign j.val.val
  hoffman i j := B i j * wordSign j.val.val
  mod_two i j h := by
    rw [Int.cast_mul, wordSign_mod_two, mul_one]
    exact hMod i j h
  sound := hEval

theorem hoffmanSpanning_of_confluenceRows (rows : ∀ n, ConfluenceRows n) :
    OMA.R_ZagierMZV_zagier_conjecture_R1_H3_R1_H2_R1_H2_R1.H1 := by
  classical
  intro n
  let P : Submodule ℚ ℝ := Submodule.span ℚ (multiZeta ''
    {s | AdmissibleIndex s ∧ weight s = n ∧ IsHoffman s})
  let R := rows n
  change mzvSpanOfWeight n ≤ P
  have hgood (j : HoffmanAt n) : multiZeta j.val.val ∈ P :=
    Submodule.subset_span ⟨j.val.val, ⟨j.val.property.1, j.val.property.2, j.property⟩, rfl⟩
  have hrow (i : OtherAt n) :
      (∑ j, (R.nonHoffman i j : ℚ) • multiZeta j.val.val) ∈ P := by
    rw [eq_neg_of_add_eq_zero_left (R.sound i)]
    exact P.neg_mem (P.sum_mem fun j _ => P.smul_mem _ (hgood j))
  have hother (i : OtherAt n) : multiZeta i.val.val ∈ P :=
    mem_of_matrix_relations P (fun j => multiZeta j.val.val) R.nonHoffman
      (det_ne_zero_of_mod_two (fun j => oddEntries j.val.val) _ R.mod_two) hrow i
  apply Submodule.span_le.mpr
  rintro _ ⟨s, ⟨ha, hw⟩, rfl⟩
  by_cases hs : IsHoffman s
  · exact hgood ⟨⟨s, ha, hw⟩, hs⟩
  · exact hother ⟨⟨s, ha, hw⟩, hs⟩

end ZagierConfluence

/-
The coefficient interface between Hirose's confluence words and the
exact Hoffman-spanning hypothesis of the merged Zagier reduction.
-/

open scoped BigOperators
open ZagierMZV

namespace ZagierConfluence

private theorem positive_reverse_of_admissible {s : List ℕ}
    (hs : AdmissibleIndex s) : ∀ a ∈ s.reverse, 0 < a := by
  intro a ha
  have hm := List.mem_reverse.mp ha
  cases s with
  | nil => simp at hm
  | cons b t =>
    change 1 < b ∧ ∀ c ∈ t, 0 < c at hs
    rcases List.mem_cons.mp hm with rfl | hm
    · omega
    · exact hs.2 a hm

private theorem last_reverse_of_admissible {s : List ℕ}
    (hs : AdmissibleIndex s) : 2 ≤ s.reverse.getLastD 2 := by
  cases s with
  | nil => decide
  | cons a t =>
    change 1 < a ∧ _ at hs
    simpa using (show 2 ≤ a from hs.1)

/-- Coefficient form of Proposition 6(i), in the admissible column
convention used by the pinned `multiZeta` definition. -/
theorem dualPart_coefficient_support {n : ℕ} (i j : AdmissibleAt n)
    (hc : coefficient (dualPart i.val.reverse) (indexWord j.val.reverse) ≠ 0) :
    (IsHoffman j.val ∧ oddEntries j.val ≤ oddEntries i.val) ∨
      oddEntries j.val + 2 ≤ oddEntries i.val := by
  classical
  have hm : ∃ c, (c, indexWord j.val.reverse) ∈ dualPart i.val.reverse := by
    by_contra! h
    exact hc (coefficient_eq_zero_of_absent _ _ h)
  obtain ⟨c, hm⟩ := hm
  obtain ⟨htwo, _, hd⟩ := dualPart_index_support i.val.reverse j.val.reverse
    (positive_reverse_of_admissible i.property.1) (positive_reverse_of_admissible j.property.1)
    (last_reverse_of_admissible j.property.1) hm
  have hj (a : ℕ) (ha : a ∈ j.val) : 2 ≤ a := htwo a (List.mem_reverse.mpr ha)
  change weight i.val.reverse ≤ 2 * j.val.reverse.length + oddEntries i.val.reverse at hd
  have hi : weight i.val.reverse = n := by simpa [weight] using i.property.2
  have hn : n ≤ 2 * j.val.length + oddEntries i.val := by
    simpa only [List.length_reverse, oddEntries_reverse, hi] using hd
  have hbound := oddEntries_bound hj
  rw [j.property.2] at hbound
  by_cases hH : IsHoffman j.val
  · exact Or.inl ⟨hH, by omega⟩
  · have hstrict := hbound.2 hH
    exact Or.inr (by omega)

theorem dualPart_coeff_nonHoffman_zero {n : ℕ} (i j : OtherAt n)
    (h : oddEntries i.val.val ≤ oddEntries j.val.val) :
    coefficient (dualPart i.val.val.reverse) (indexWord j.val.val.reverse) = 0 := by
  by_contra hc
  rcases dualPart_coefficient_support i.val j.val hc with hH | hl
  · exact j.property hH.1
  · omega

/-- Row and column indices use the series order, opposite to the paper's
iterated-integral word order. -/
def hiroseCoefficient (k b : List ℕ) : ℤ :=
  coefficient (hiroseRow k.reverse) (indexWord b.reverse)

def hiroseNonHoffman (n : ℕ) : Matrix (OtherAt n) (OtherAt n) ℤ :=
  fun i j => hiroseCoefficient i.val.val j.val.val

def hiroseHoffman (n : ℕ) : Matrix (OtherAt n) (HoffmanAt n) ℤ :=
  fun i j => hiroseCoefficient i.val.val j.val.val

/-- The portion of Proposition 6(ii) used in triangularity. -/
def HiroseShuffleParity : Prop :=
  ∀ n (i j : OtherAt n), oddEntries i.val.val ≤ oddEntries j.val.val →
    (coefficient (shufflePart i.val.val.reverse) (indexWord j.val.val.reverse) : ZMod 2) =
      if i = j then 1 else 0

theorem hiroseNonHoffman_mod_two (hshuffle : HiroseShuffleParity)
    {n : ℕ} (i j : OtherAt n) (h : oddEntries i.val.val ≤ oddEntries j.val.val) :
    (hiroseNonHoffman n i j : ZMod 2) = if i = j then 1 else 0 := by
  rw [hiroseNonHoffman, hiroseCoefficient, coefficient_hiroseRow,
    dualPart_coeff_nonHoffman_zero i j h, zero_sub, Int.cast_neg, hshuffle n i j h]
  by_cases hij : i = j
  · simpa only [if_pos hij] using (show -(1 : ZMod 2) = 1 by decide)
  · simp [hij]

/-- The real vanishing of Hirose's rows, using the signs and reversed
indices of the iterated-integral to series conversion. -/
def HiroseRowVanishing : Prop :=
  ∀ n (i : OtherAt n),
    (∑ j : OtherAt n, ((hiroseNonHoffman n i j * wordSign j.val.val : ℤ) : ℚ) •
      multiZeta j.val.val) +
    (∑ j : HoffmanAt n, ((hiroseHoffman n i j * wordSign j.val.val : ℤ) : ℚ) •
      multiZeta j.val.val) = 0

theorem hoffmanSpanning_of_hiroseRows (hshuffle : HiroseShuffleParity)
    (heval : HiroseRowVanishing) : OMA.R_ZagierMZV_zagier_conjecture_R1_H3_R1_H2_R1_H2_R1.H1 := by
  apply hoffmanSpanning_of_confluenceRows
  intro n
  exact confluenceRowsOfWords (hiroseNonHoffman n) (hiroseHoffman n)
    (hiroseNonHoffman_mod_two hshuffle) (heval n)

end ZagierConfluence

namespace ZagierConfluence

/-- Proposition 6(ii) for the exact matrix rows and columns used for H1. -/
theorem hiroseShuffleParity_proved : HiroseShuffleParity := by
  intro n i j hgrade
  have hi := positive_reverse_of_admissible i.val.property.1
  have hj := positive_reverse_of_admissible j.val.property.1
  have hlast := last_reverse_of_admissible i.val.property.1
  have hgrade' : oddNumber i.val.val.reverse ≤ oddNumber j.val.val.reverse := by
    change oddEntries i.val.val.reverse ≤ oddEntries j.val.val.reverse
    simpa only [oddEntries_reverse] using hgrade
  rw [shufflePart, regularizedShuffle_coefficient _ _ hi hj hlast hgrade']
  have heq : indexWord i.val.val.reverse = indexWord j.val.val.reverse ↔ i = j := by
    constructor
    · intro h
      have hrev := indexWord_injective_on_positive hi hj h
      apply Subtype.ext
      apply Subtype.ext
      simpa only [List.reverse_reverse] using congrArg List.reverse hrev
    · rintro rfl
      rfl
  simp only [heq]

/-- With both integer coefficient estimates discharged, the exact
Hoffman spanning step follows from the real vanishing of these rows. -/
theorem hoffmanSpanning_of_hiroseVanishing (h : HiroseRowVanishing) :
    OMA.R_ZagierMZV_zagier_conjecture_R1_H3_R1_H2_R1_H2_R1.H1 :=
  hoffmanSpanning_of_hiroseRows hiroseShuffleParity_proved h

end ZagierConfluence

namespace ZagierConfluence

private theorem shuffle_nil_left (v : Word) : shuffle [] v = [v] := by
  simp [shuffle, shuffleAux]

private theorem shuffle_nil_right (u : Word) : shuffle u [] = [u] := by
  cases u <;> simp [shuffle, shuffleAux]

private theorem shuffle_cons_cons (x y : ℕ) (u v : Word) :
    shuffle (x :: u) (y :: v) =
      (shuffle u (y :: v)).map (x :: ·) ++ (shuffle (x :: u) v).map (y :: ·) := by
  simp only [shuffle, List.length_cons, Nat.succ_add, shuffleAux, Nat.add_succ]

/-- Evaluate a shuffle, counting each interleaving with its multiplicity. -/
def wordShuffleEval {K : Type*} [CommRing K] (u v : Word) (f : Word → K) : K :=
  ((shuffle u v).map f).sum

@[simp] private theorem wordShuffleEval_nil_left {K : Type*} [CommRing K] (v : Word)
    (f : Word → K) : wordShuffleEval [] v f = f v := by
  simp [wordShuffleEval, shuffle_nil_left]

@[simp] private theorem wordShuffleEval_nil_right {K : Type*} [CommRing K] (u : Word)
    (f : Word → K) : wordShuffleEval u [] f = f u := by
  simp [wordShuffleEval, shuffle_nil_right]

private theorem wordShuffleEval_cons_cons {K : Type*} [CommRing K] (x y : ℕ) (u v : Word)
    (f : Word → K) : wordShuffleEval (x :: u) (y :: v) f =
      wordShuffleEval u (y :: v) (fun w => f (x :: w)) +
        wordShuffleEval (x :: u) v (fun w => f (y :: w)) := by
  simp only [wordShuffleEval, shuffle_cons_cons, List.map_append, List.sum_append,
    List.map_map, Function.comp_def]

private theorem wordShuffleEval_add {K : Type*} [CommRing K] (u v : Word)
    (f g : Word → K) : wordShuffleEval u v (fun w => f w + g w) =
      wordShuffleEval u v f + wordShuffleEval u v g := by
  unfold wordShuffleEval
  induction shuffle u v with
  | nil => simp
  | cons w ws ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem wordShuffleEval_mul {K : Type*} [CommRing K] (u v : Word)
    (c : K) (f : Word → K) : wordShuffleEval u v (fun w => c * f w) =
      c * wordShuffleEval u v f := by
  unfold wordShuffleEval
  induction shuffle u v with
  | nil => simp
  | cons w ws ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

private theorem wordShuffleEval_head_right {K : Type*} [CommRing K] (u : Word)
    (y : ℕ) (v : Word) (g : ℕ → K) (c : K) (f : Word → K) :
    wordShuffleEval u (y :: v) (fun w => (g (w.headD 1) - c) * f w) =
      (g (u.headD 1) - c) * wordShuffleEval u (y :: v) f +
        (g y - g (u.headD 1)) * wordShuffleEval u v (fun w => f (y :: w)) := by
  cases u with
  | nil => simp only [wordShuffleEval_nil_left, List.headD_nil, List.headD_cons]; ring
  | cons x u =>
    simp only [wordShuffleEval_cons_cons x y u v, List.headD_cons, wordShuffleEval_mul]
    ring

private theorem wordShuffleEval_head_left {K : Type*} [CommRing K] (x : ℕ) (u v : Word)
    (g : ℕ → K) (c : K) (f : Word → K) :
    wordShuffleEval (x :: u) v (fun w => (g (w.headD 1) - c) * f w) =
      (g (v.headD 1) - c) * wordShuffleEval (x :: u) v f +
        (g x - g (v.headD 1)) * wordShuffleEval u v (fun w => f (x :: w)) := by
  cases v with
  | nil => simp only [wordShuffleEval_nil_right, List.headD_nil, List.headD_cons]; ring
  | cons y v =>
    simp only [wordShuffleEval_cons_cons x y u v, List.headD_cons, wordShuffleEval_mul]
    ring

private theorem deletionEval_shuffle {K : Type*} [CommRing K] (e : ℕ → ℕ → K)
    (hsym : ∀ x y, e x y = e y x) (left : ℕ) (u v : Word) (f : Word → K) :
    wordShuffleEval u v (fun w => deletionEval e left w f) =
      deletionEval e left u (fun w => wordShuffleEval w v f) +
        deletionEval e left v (fun w => wordShuffleEval u w f) := by
  cases u with
  | nil => simp [deletionEval]
  | cons x u =>
    cases v with
    | nil => simp [deletionEval]
    | cons y v =>
      rw [wordShuffleEval_cons_cons]
      simp only [deletionEval,
        wordShuffleEval_add, wordShuffleEval_head_right, wordShuffleEval_head_left]
      rw [deletionEval_shuffle e hsym x u (y :: v) (fun w => f (x :: w)),
        deletionEval_shuffle e hsym y (x :: u) v (fun w => f (y :: w))]
      simp only [deletionEval,
        wordShuffleEval_cons_cons, deletionEval_add]
      rw [hsym y x]
      ring
termination_by u.length + v.length
decreasing_by all_goals simp only [List.length_cons]; omega

/-- Evaluate a finite integer linear combination over any commutative ring. -/
def weightedWordEval {α K : Type*} [CommRing K] (f : α → K)
    (terms : List (ℤ × α)) : K :=
  (terms.map fun (c, w) => (c : K) * f w).sum

private theorem weightedWordEval_deleteLetter {K : Type*} [CommRing K] (a b left : ℕ)
    (w : Word) (f : Word → K) : weightedWordEval f (deleteLetter a b left w) =
      deletionEval (fun x y => (edge a b x y : K)) left w f := by
  induction w generalizing left f with
  | nil => rfl
  | cons x w ih =>
    simp only [deleteLetter, weightedWordEval, List.map_append, List.sum_append,
      List.map_map, Function.comp_def, deletionEval, ← Int.cast_sub]
    rw [← ih x (fun v => f (x :: v))]
    unfold weightedWordEval
    generalize edge a b x (w.headD 1) - edge a b left x = c
    by_cases h : c = 0 <;> simp [h]

/-- The deletion operator is a derivation of shuffle, with arbitrary common
left endpoint and the fixed right endpoint 1. -/
theorem wordShuffleEval_deleteLetter {K : Type*} [CommRing K] (a b left : ℕ)
    (u v : Word) (f : Word → K) :
    wordShuffleEval u v (fun w => weightedWordEval f (deleteLetter a b left w)) =
      weightedWordEval (fun w => wordShuffleEval w v f) (deleteLetter a b left u) +
        weightedWordEval (fun w => wordShuffleEval u w f) (deleteLetter a b left v) := by
  simp only [weightedWordEval_deleteLetter]
  exact deletionEval_shuffle _ (fun x y => congrArg (fun c : ℤ => (c : K)) (edge_swap a b x y))
    left u v f

end ZagierConfluence

namespace ZagierConfluence

private theorem weightedEval_append {α K : Type*} [CommRing K] (f : α → K)
    (s t : List (ℤ × α)) : weightedWordEval f (s ++ t) =
      weightedWordEval f s + weightedWordEval f t := by
  simp only [weightedWordEval, List.map_append, List.sum_append]

private theorem weightedEval_congr {α K : Type*} [CommRing K] (s : List (ℤ × α))
    {f g : α → K} (h : ∀ c w, (c, w) ∈ s → f w = g w) :
    weightedWordEval f s = weightedWordEval g s := by
  unfold weightedWordEval
  congr 1
  apply List.map_congr_left
  rintro ⟨c, w⟩ hp
  change (c : K) * f w = (c : K) * g w
  rw [h c w hp]

private theorem weightedEval_weightedMap {α β K : Type*} [CommRing K] (f : β → K)
    (g : α → β) (d : ℤ) (t : List (ℤ × α)) :
    weightedWordEval f (t.map fun p => (d * p.1, g p.2)) =
      (d : K) * weightedWordEval (f ∘ g) t := by
  induction t with
  | nil => simp [weightedWordEval]
  | cons p t ih =>
    change (↑(d * p.1) : K) * f (g p.2) +
      weightedWordEval f (t.map fun p => (d * p.1, g p.2)) =
        (d : K) * ((p.1 : K) * f (g p.2) + weightedWordEval (f ∘ g) t)
    rw [ih, Int.cast_mul, mul_add, mul_assoc]

private theorem weightedEval_linearMapTerms {K : Type*} [CommRing K] (f : Word → K)
    (op : Word → Terms) (s : Terms) :
    weightedWordEval f (linearMapTerms op s) =
      weightedWordEval (fun w => weightedWordEval f (op w)) s := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    rcases p with ⟨c, w⟩
    change weightedWordEval f ((op w).map (fun p => (c * p.1, id p.2)) ++ linearMapTerms op s) = _
    rw [weightedEval_append]
    rw [weightedEval_weightedMap f id c (op w), ih]
    rfl

private def equalWeight {K : Type*} [CommRing K] (x y : ℕ) : K :=
  if x = y then 1 else 0

private theorem deletionEval_equalWeight {K : Type*} [CommRing K] (left x : ℕ)
    (w : Word) (f : Word → K) :
    deletionEval equalWeight left (x :: w) f =
      (if (x :: w).getLastD 0 = 1 then f (x :: w).dropLast else 0) -
      (if left = x then f w else 0) := by
  induction w generalizing left x f with
  | nil =>
    simp only [deletionEval, List.headD_nil, List.getLastD_cons, List.getLastD_nil,
      List.dropLast_singleton, equalWeight, add_zero]
    by_cases h₁ : x = 1
    · subst x
      by_cases h₂ : left = 1 <;> simp [h₂]
    · by_cases h₂ : left = x <;> simp [h₁, h₂]
  | cons y w ih =>
    rw [deletionEval, ih x y (fun v => f (x :: v))]
    have hlast : (x :: y :: w).getLastD 0 = (y :: w).getLastD 0 := by
      rw [List.getLastD_cons, List.getLastD_cons (a := x), List.getLastD_cons (a := 0)]
    rw [hlast, List.dropLast_cons_cons]
    simp only [List.headD_cons, equalWeight]
    by_cases h : x = y
    · subst y
      by_cases h' : left = x <;> simp [h']
    · by_cases h' : left = x
      · simp [h, h']; ring
      · simp [h, h']

private theorem sum_three_edge_weights {K : Type*} [CommRing K]
    (x y : ℕ) (hx : x ≤ 2) (hy : y ≤ 2) :
    (edge 1 0 x y : K) + (edge 2 0 x y : K) + (edge 2 1 x y : K) =
      1 - equalWeight x y := by
  obtain rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  all_goals obtain rfl | rfl | rfl : y = 0 ∨ y = 1 ∨ y = 2 := by omega
  all_goals simp [edge, equalWeight]

private theorem deletionEval_three_weighted {K : Type*} [CommRing K]
    (left : ℕ) (w : Word) (hl : left ≤ 2) (hw : ∀ x ∈ w, x ≤ 2) (f : Word → K) :
    deletionEval (fun x y => (edge 1 0 x y : K)) left w f +
      deletionEval (fun x y => (edge 2 0 x y : K)) left w f +
      deletionEval (fun x y => (edge 2 1 x y : K)) left w f =
      -deletionEval equalWeight left w f := by
  induction w generalizing left f with
  | nil => simp [deletionEval]
  | cons x w ih =>
    have hx := hw x List.mem_cons_self
    have ht : ∀ y ∈ w, y ≤ 2 := fun y hy => hw y (List.mem_cons_of_mem _ hy)
    have hr : w.headD 1 ≤ 2 := by
      cases w with
      | nil => decide
      | cons y w => exact ht y List.mem_cons_self
    simp only [deletionEval]
    linear_combination
      (sum_three_edge_weights (K := K) x (w.headD 1) hx hr -
        sum_three_edge_weights (K := K) left x hl hx) * f w +
      ih x hx ht (fun v => f (x :: v))

/-- The three possible pair deletions sum to zero on admissible ternary words. -/
theorem weightedEval_three_derivatives {K : Type*} [CommRing K] (w : Word)
    (hw : ∀ x ∈ w, x ≤ 2) (hfirst : w.headD 1 ≠ 0) (hlast : w.getLastD 0 ≠ 1)
    (f : Word → K) :
    weightedWordEval f (deleteLetter 1 0 0 w) + weightedWordEval f (deleteLetter 2 0 0 w) +
      weightedWordEval f (deleteLetter 2 1 0 w) = 0 := by
  simp only [weightedWordEval_deleteLetter]
  rw [deletionEval_three_weighted 0 w (by decide) hw]
  cases w with
  | nil => simp [deletionEval]
  | cons x w =>
    change x ≠ 0 at hfirst
    rw [deletionEval_equalWeight]
    simp only [if_neg hlast, if_neg (Ne.symm hfirst), sub_self, neg_zero]

private theorem deleteLetter_symm (a b left : ℕ) (w : Word) :
    deleteLetter a b left w = deleteLetter b a left w := by
  have he (x y : ℕ) : edge a b x y = edge b a x y := by simp [edge, or_comm]
  induction w generalizing left with
  | nil => rfl
  | cons x w ih => simp only [deleteLetter, he, ih]

private theorem deleteLetter_missing (a b left : ℕ) (w : Word)
    (ha : a ≠ 1) (hl : left ≠ a) (hw : a ∉ w) : deleteLetter a b left w = [] := by
  induction w generalizing left with
  | nil => rfl
  | cons x w ih =>
    have hx : x ≠ a := fun h => hw (by simp [h])
    have ht : a ∉ w := fun h => hw (List.mem_cons_of_mem _ h)
    have hh : w.headD 1 ≠ a := by
      cases w with
      | nil => exact Ne.symm ha
      | cons y w => exact fun h => ht (by simp [← h])
    have he₁ : edge a b x (w.headD 1) = 0 := by
      simp only [edge, hx, hh, false_and, and_false, or_self, if_false]
    have he₂ : edge a b left x = 0 := by simp [edge, hl, hx]
    rw [deleteLetter, he₁, he₂, ih x hx ht]
    rfl

private theorem weightedEval_binary_derivative {K : Type*} [CommRing K] (b : ℕ)
    (hb : b = 0 ∨ b = 2) (w : Word) (hw : ∀ x ∈ w, x < 2)
    (hfirst : w.headD 1 ≠ 0) (hlast : w.getLastD 0 ≠ 1) (f : Word → K) :
    weightedWordEval f (deleteLetter 1 b 0 w) = 0 := by
  have hno : 2 ∉ w := fun hm => (Nat.lt_irrefl 2) (hw 2 hm)
  have h20 := deleteLetter_missing 2 0 0 w (by decide) (by decide) hno
  have h21 := deleteLetter_missing 2 1 0 w (by decide) (by decide) hno
  rcases hb with rfl | rfl
  · simpa only [h20, h21, show weightedWordEval f [] = 0 from rfl, add_zero] using
      weightedEval_three_derivatives w (fun x hx => (hw x hx).le) hfirst hlast f
  · rw [deleteLetter_symm, h21]
    rfl

private def tensorWordEval {K : Type*} [CommRing K] (fuel : ℕ) (w : Word)
    (f : Word × Word → K) : K := weightedWordEval f (phiTensor fuel w)

private theorem tensorWordEval_zero {K : Type*} [CommRing K] (w : Word)
    (f : Word × Word → K) : tensorWordEval 0 w f =
      if w.all (· < 2) then f (w, []) else 0 := by
  simp only [tensorWordEval, phiTensorFor, constantTerm]
  split <;> simp [weightedWordEval]

private theorem eval_tensor_branch {K : Type*} [CommRing K] (a fuel : ℕ) (t : Terms)
    (f : Word × Word → K) :
    weightedWordEval f (t.flatMap fun (c, u) =>
      (phiTensor fuel u).map fun (d, v, tail) => (c * d, v, tail ++ [a])) =
      weightedWordEval (fun u => tensorWordEval fuel u (fun (v, tail) => f (v, tail ++ [a]))) t := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨c, w⟩
    simp only [List.flatMap_cons, weightedEval_append, tensorWordEval] at ih ⊢
    rw [weightedEval_weightedMap f (fun (v, tail) => (v, tail ++ [a])) c (phiTensor fuel w), ih]
    rfl

private theorem tensorWordEval_succ {K : Type*} [CommRing K] (fuel : ℕ) (w : Word)
    (f : Word × Word → K) : tensorWordEval (fuel + 1) w f = tensorWordEval 0 w f +
      (weightedWordEval (fun u => tensorWordEval fuel u (fun (v, t) => f (v, t ++ [0])))
        (deleteLetter 1 0 0 w) +
      weightedWordEval (fun u => tensorWordEval fuel u (fun (v, t) => f (v, t ++ [2])))
        (deleteLetter 1 2 0 w)) := by
  change weightedWordEval f (constantTerm w ++ _) = _
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, weightedEval_append,
    eval_tensor_branch]
  rfl

private theorem phiTensor_boundary_support (fuel : ℕ) (w : Word)
    (hfirst : w.headD 1 ≠ 0) (hlast : w.getLastD 0 ≠ 1) {c : ℤ} {u v : Word}
    (hm : (c, u, v) ∈ phiTensor fuel w) :
    (∀ x ∈ u, x < 2) ∧ u.headD 1 ≠ 0 ∧ u.getLastD 0 ≠ 1 ∧
      (∀ x ∈ v, x = 0 ∨ x = 2) := by
  have hbase {w u v : Word} {c : ℤ} (hfirst : w.headD 1 ≠ 0) (hlast : w.getLastD 0 ≠ 1)
      (hm : (c, u, v) ∈ constantTerm w) :
      (∀ x ∈ u, x < 2) ∧ u.headD 1 ≠ 0 ∧ u.getLastD 0 ≠ 1 ∧ (∀ x ∈ v, x = 0 ∨ x = 2) := by
    unfold constantTerm at hm
    split at hm
    · rename_i h
      simp only [List.mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl, rfl⟩
      exact ⟨fun x hx => of_decide_eq_true (List.all_eq_true.mp h x hx), hfirst, hlast,
        by simp⟩
    · simp at hm
  induction fuel generalizing w c u v with
  | zero => exact hbase hfirst hlast hm
  | succ fuel ih =>
    simp only [phiTensorFor, List.mem_append] at hm
    rcases hm with hm | hm
    · exact hbase hfirst hlast hm
    · obtain ⟨a, ha, hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨⟨d, w'⟩, hd, hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨⟨e, u', v'⟩, he, hEq⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at hEq
      obtain ⟨_, rfl, rfl⟩ := hEq
      obtain ⟨hu, hu0, hu1, hv⟩ := ih w' (deleteLetter_preserves_first a w hfirst hd)
        (deleteLetter_preserves_last a 0 w hlast hd) he
      have ha' : a = 0 ∨ a = 2 := by simpa using ha
      refine ⟨hu, hu0, hu1, ?_⟩
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hv x hx
      · simpa [List.mem_singleton.mp hx] using ha'

private def tensorLastTest {K : Type*} [CommRing K] (b : ℕ)
    (f : Word × Word → K) (p : Word × Word) : K :=
  if p.2.getLast? = some b then f (p.1, p.2.dropLast) else 0

private theorem weightedEval_zero {α K : Type*} [CommRing K] (t : List (ℤ × α)) :
    weightedWordEval (fun _ => (0 : K)) t = 0 := by
  induction t with
  | nil => rfl
  | cons p t ih => simpa [weightedWordEval] using ih

private theorem tensorWordEval_terminal {K : Type*} [CommRing K] (fuel b : ℕ)
    (hb : b = 0 ∨ b = 2) (w : Word) (f : Word × Word → K) :
    tensorWordEval (fuel + 1) w (tensorLastTest b f) =
      weightedWordEval (fun v => tensorWordEval fuel v f) (deleteLetter 1 b 0 w) := by
  have htest (a : ℕ) : (fun (u, t) => tensorLastTest b f (u, t ++ [a])) =
      if a = b then f else fun _ => 0 := by
    by_cases h : a = b
    · subst a
      funext p
      rcases p with ⟨u, t⟩
      simp [tensorLastTest]
    · funext p
      rcases p with ⟨u, t⟩
      simp [tensorLastTest, h]
  rw [tensorWordEval_succ, tensorWordEval_zero]
  rw [show tensorLastTest b f (w, []) = 0 by simp [tensorLastTest], ite_self, zero_add]
  rcases hb with rfl | rfl
  · simp only [htest, if_true, show (2 : ℕ) ≠ 0 by decide, if_false, tensorWordEval,
      weightedEval_zero, add_zero]
  · simp only [htest, if_true, show (0 : ℕ) ≠ 2 by decide, if_false, tensorWordEval,
      weightedEval_zero, zero_add]

private theorem eval_shuffleTensorTerms {K : Type*} [CommRing K]
    (t : List (ℤ × Word × Word)) (f : Word → K) :
    weightedWordEval f (t.flatMap fun (c, u, v) => (shuffle u v).map (c, ·)) =
      weightedWordEval (fun (u, v) => wordShuffleEval u v f) t := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨c, u, v⟩
    rw [List.flatMap_cons, weightedEval_append, ih]
    have h (l : List Word) : weightedWordEval f (l.map (c, ·)) =
        (c : K) * (l.map f).sum := by
      induction l with
      | nil => simp [weightedWordEval]
      | cons y l ih =>
        change (c : K) * f y + weightedWordEval f (l.map (c, ·)) =
          (c : K) * (f y + (l.map f).sum)
        rw [ih, mul_add]
    rw [h]
    rfl

private theorem eval_phiShuffle {K : Type*} [CommRing K] (w : Word) (f : Word → K) :
    weightedWordEval f (phiShuffle w) =
      tensorWordEval w.length w (fun (u, v) => wordShuffleEval u v f) :=
  eval_shuffleTensorTerms _ _

/-- For admissible words, differentiation of the shuffle projection is the
shuffle projection of the derivative for either standard relation operator. -/
theorem eval_delete_phiShuffle {K : Type*} [CommRing K] (b : ℕ) (hb : b = 0 ∨ b = 2)
    (w : Word) (hfirst : w.headD 1 ≠ 0) (hlast : w.getLastD 0 ≠ 1) (f : Word → K) :
    weightedWordEval (fun s => weightedWordEval f (deleteLetter 1 b 0 s)) (phiShuffle w) =
      weightedWordEval (fun s => weightedWordEval f (phiShuffle s)) (deleteLetter 1 b 0 w) := by
  cases w with
  | nil => simp [phiShuffle, phiTensorFor, constantTerm, shuffle_nil_left, deleteLetter,
      weightedWordEval]
  | cons x w =>
    rw [eval_phiShuffle]
    let F : Word × Word → K := fun (u, v) => wordShuffleEval u v f
    have htest :
        tensorWordEval (x :: w).length (x :: w)
          (fun (u, v) => wordShuffleEval u v (fun s => weightedWordEval f (deleteLetter 1 b 0 s))) =
        tensorWordEval (x :: w).length (x :: w) (tensorLastTest b F) := by
      unfold tensorWordEval
      apply weightedEval_congr
      rintro c ⟨u, v⟩ hm
      obtain ⟨hu, hu0, hu1, hv⟩ := phiTensor_boundary_support _ _ hfirst hlast hm
      change wordShuffleEval u v (fun s => weightedWordEval f (deleteLetter 1 b 0 s)) = _
      rw [wordShuffleEval_deleteLetter, weightedEval_binary_derivative b hb u hu hu0 hu1, zero_add]
      cases v using List.reverseRecOn with
      | nil => simp [deleteLetter, weightedWordEval, tensorLastTest]
      | append_singleton t y =>
        have hy : y ≠ 1 := by
          rcases hv y (by simp) with rfl | rfl <;> decide
        have ht (a : ℕ) (ha : a ∈ t) : a ≠ 1 := by
          rcases hv a (List.mem_append_left _ ha) with rfl | rfl <;> decide
        rw [deleteLetter_one_snoc b 0 y t (by decide) hy ht]
        by_cases h : y = b <;> simp [h, tensorLastTest, F, weightedWordEval]
    rw [htest, List.length_cons, tensorWordEval_terminal w.length b hb (x :: w) F]
    apply weightedEval_congr
    intro c v hv
    rw [eval_phiShuffle]
    have hlen := deleteLetter_length 1 b 0 (x :: w) hv
    have h : v.length = w.length := by simpa using hlen
    rw [h]

private theorem deleteLetter_keeps_other_letter (a b left q : ℕ) (w : Word)
    (hqa : q ≠ a) (hqb : q ≠ b) (hq : q ∈ w) {c : ℤ} {v : Word}
    (hm : (c, v) ∈ deleteLetter a b left w) : q ∈ v := by
  induction w generalizing left c v with
  | nil => simp at hq
  | cons x w ih =>
    simp only [deleteLetter, List.mem_append] at hm
    rcases hm with hm | hm
    · have hqx : q ≠ x := by
        rintro rfl
        simp [edge, hqa, hqb] at hm
      have hqw := (List.mem_cons.mp hq).resolve_left hqx
      split at hm
      · simp at hm
      · simp only [List.mem_singleton, Prod.mk.injEq] at hm
        simpa only [← hm.2] using hqw
    · obtain ⟨⟨d, s⟩, hd, he⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at he
      rw [← he.2]
      rcases List.mem_cons.mp hq with rfl | hq
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih x hq hd)

private theorem not_binary_of_contains (w : Word) (x : ℕ) (hw : x ∈ w) (hx : 2 ≤ x) :
    ¬w.all (· < 2) := fun h => Nat.not_lt_of_ge hx
      (of_decide_eq_true (List.all_eq_true.mp h x hw))

private theorem tensorWordEval_const {K : Type*} [CommRing K] (fuel : ℕ) (w : Word)
    (hfirst : w.headD 1 ≠ 0) (hlast : w.getLastD 0 ≠ 1) (g : Word × Word → K)
    (hg : ∀ u v, 2 ∈ v → g (u, v) = 0) :
    tensorWordEval fuel w g = if w.all (· < 2) then g (w, []) else 0 := by
  induction fuel generalizing w g with
  | zero => exact tensorWordEval_zero w g
  | succ fuel ih =>
    rw [tensorWordEval_succ, tensorWordEval_zero]
    by_cases hw : w.all (· < 2)
    · have hbin (x : ℕ) (hx : x ∈ w) : x < 2 :=
        of_decide_eq_true (List.all_eq_true.mp hw x hx)
      rw [weightedEval_binary_derivative 0 (Or.inl rfl) w hbin hfirst hlast,
        weightedEval_binary_derivative 2 (Or.inr rfl) w hbin hfirst hlast, add_zero, add_zero]
    · have hz : (fun u => tensorWordEval fuel u (fun (v, t) => g (v, t ++ [2]))) =
          fun _ => 0 := by
        have hg' : (fun (v, t) => g (v, t ++ [2])) = fun _ => 0 := by
          funext p
          rcases p with ⟨v, t⟩
          exact hg v _ (by simp)
        simp [hg', tensorWordEval, weightedEval_zero]
      rw [if_neg hw, hz, weightedEval_zero, add_zero, zero_add]
      have ⟨q, hqw, hq⟩ : ∃ q ∈ w, 2 ≤ q := by
        by_contra! h
        exact hw (List.all_eq_true.mpr (fun q hq => decide_eq_true (h q hq)))
      rw [← weightedEval_zero (deleteLetter 1 0 0 w)]
      apply weightedEval_congr
      intro c v hv
      have hqv := deleteLetter_keeps_other_letter 1 0 0 q w (by omega) (by omega) hqw hv
      rw [ih v (deleteLetter_preserves_first 0 w hfirst hv)
        (deleteLetter_preserves_last 0 0 w hlast hv)]
      · exact if_neg (not_binary_of_contains v q hqv hq)
      · intro u t ht
        exact hg u _ (List.mem_append_left _ ht)

private def constWordEval {K : Type*} [CommRing K] (f : Word → K) (w : Word) : K :=
  if w.all (· < 2) then f w else 0

private theorem eval_const_phiShuffle {K : Type*} [CommRing K] (w : Word)
    (hfirst : w.headD 1 ≠ 0) (hlast : w.getLastD 0 ≠ 1) (f : Word → K) :
    weightedWordEval (constWordEval f) (phiShuffle w) = constWordEval f w := by
  rw [eval_phiShuffle, tensorWordEval_const _ _ hfirst hlast]
  · simp only [wordShuffleEval_nil_right, constWordEval]
    split <;> simp_all
  · intro u v hv
    change ((shuffle u v).map (constWordEval f)).sum = 0
    have h (s : Word) (hs : s ∈ shuffle u v) : constWordEval f s = 0 := by
      have hm : 2 ∈ s := (shuffle_perm_append hs).mem_iff.mpr (List.mem_append_right _ hv)
      exact if_neg (not_binary_of_contains s 2 hm (by decide))
    have he : (shuffle u v).map (constWordEval f) = (shuffle u v).map (fun _ => 0) :=
      List.map_congr_left h
    rw [he]
    induction shuffle u v with
    | nil => rfl
    | cons s rest ih => simp only [List.map_cons, List.sum_cons, zero_add, ih]

/-- Take the constant coefficient after a given sequence of standard deletions. -/
def standardConstEval {K : Type*} [CommRing K] (f : Word → K) : Word → Word → K
  | [], w => constWordEval f w
  | b :: bs, w => weightedWordEval (standardConstEval f bs) (deleteLetter 1 b 0 w)

/-- The standard relation `w - φ_shuffle(w)` has zero constant coefficient
after every chain of the two standard deletions. -/
theorem eval_standardRelation {K : Type*} [CommRing K] (w : Word)
    (hfirst : w.headD 1 ≠ 0) (hlast : w.getLastD 0 ≠ 1) (bs : Word)
    (hbs : ∀ b ∈ bs, b = 0 ∨ b = 2) (f : Word → K) :
    weightedWordEval (standardConstEval f bs) (phiShuffle w) = standardConstEval f bs w := by
  induction bs generalizing w with
  | nil => exact eval_const_phiShuffle w hfirst hlast f
  | cons b bs ih =>
    simp only [standardConstEval]
    rw [eval_delete_phiShuffle b (hbs b List.mem_cons_self) w hfirst hlast]
    apply weightedEval_congr
    intro c v hv
    exact ih v (deleteLetter_preserves_first b w hfirst hv) (deleteLetter_preserves_last b 0 w hlast hv)
      (fun x hx => hbs x (List.mem_cons_of_mem _ hx))

end ZagierConfluence

namespace ZagierConfluence

private theorem weightedEval_add {α K : Type*} [CommRing K] (s : List (ℤ × α))
    (f g : α → K) : weightedWordEval (fun x => f x + g x) s =
      weightedWordEval f s + weightedWordEval g s := by
  induction s with
  | nil => simp [weightedWordEval]
  | cons p s ih =>
    rcases p with ⟨c, x⟩
    change (c : K) * (f x + g x) + weightedWordEval (fun x => f x + g x) s =
      (c : K) * f x + weightedWordEval f s + ((c : K) * g x + weightedWordEval g s)
    rw [ih]
    ring

private theorem weightedEval_const_delete_zero {K : Type*} [CommRing K] (w : Word)
    (hfirst : w.headD 1 ≠ 0) (hlast : w.getLastD 0 ≠ 1) (f : Word → K) :
    weightedWordEval (constWordEval f) (deleteLetter 1 0 0 w) = 0 := by
  by_cases hw : w.all (· < 2)
  · have hb (x : ℕ) (hx : x ∈ w) : x < 2 := of_decide_eq_true (List.all_eq_true.mp hw x hx)
    rw [← weightedEval_binary_derivative 0 (Or.inl rfl) w hb hfirst hlast f]
    apply weightedEval_congr
    intro c v hv
    exact if_pos (List.all_eq_true.mpr fun x hx =>
      decide_eq_true (hb x ((deleteLetter_sublist 1 0 0 w hv).subset hx)))
  · have ⟨q, hqw, hq⟩ : ∃ q ∈ w, 2 ≤ q := by
      by_contra! h
      exact hw (List.all_eq_true.mpr (fun q hq => decide_eq_true (h q hq)))
    rw [← weightedEval_zero (deleteLetter 1 0 0 w)]
    apply weightedEval_congr
    intro c v hv
    have hqv := deleteLetter_keeps_other_letter 1 0 0 q w (by omega) (by omega) hqw hv
    exact if_neg (not_binary_of_contains v q hqv hq)

private theorem tensorWordEval_on_empty {K : Type*} [CommRing K] (fuel : ℕ) (w : Word)
    (f : Word → K) : tensorWordEval fuel w (fun (u, v) => if v = [] then f u else 0) =
      constWordEval f w := by
  cases fuel with
  | zero => simp [tensorWordEval_zero, constWordEval]
  | succ fuel =>
    have ht (a : ℕ) : (fun p : Word × Word => if p.2 ++ [a] = [] then f p.1 else 0) =
        fun _ => 0 := by
      funext p
      simp
    rw [tensorWordEval_succ, tensorWordEval_zero]
    change constWordEval f w + (weightedWordEval
      (fun u => tensorWordEval fuel u (fun p => if p.2 ++ [0] = [] then f p.1 else 0)) _ +
      weightedWordEval
      (fun u => tensorWordEval fuel u (fun p => if p.2 ++ [2] = [] then f p.1 else 0)) _) = _
    simp only [ht, tensorWordEval, weightedEval_zero, add_zero]

private theorem tensorWordEval_head_zero_vanish {K : Type*} [CommRing K] (fuel : ℕ) (w : Word)
    (hfirst : w.headD 1 ≠ 0) (hlast : w.getLastD 0 ≠ 1) (g : Word × Word → K)
    (hg : ∀ u v, v.headD 1 ≠ 0 → g (u, v) = 0) : tensorWordEval fuel w g = 0 := by
  induction fuel generalizing w g with
  | zero => simp [tensorWordEval_zero, hg]
  | succ fuel ih =>
    rw [tensorWordEval_succ, tensorWordEval_zero, hg w [] (by decide), ite_self, zero_add]
    have hz : weightedWordEval
        (fun u => tensorWordEval fuel u (fun (v, t) => g (v, t ++ [2])))
        (deleteLetter 1 2 0 w) = 0 := by
      rw [← weightedEval_zero (deleteLetter 1 2 0 w)]
      apply weightedEval_congr
      intro c v hv
      apply ih v (deleteLetter_preserves_first 2 w hfirst hv)
        (deleteLetter_preserves_last 2 0 w hlast hv)
      intro u t ht
      change g (u, t ++ [2]) = 0
      apply hg
      cases t with
      | nil => decide
      | cons a t => exact ht
    rw [hz, add_zero]
    rw [← weightedEval_const_delete_zero w hfirst hlast (fun u => g (u, [0]))]
    apply weightedEval_congr
    intro c v hv
    let keep : Word × Word → K := fun (u, t) => if t = [] then 0 else g (u, t ++ [0])
    let extract : Word × Word → K := fun (u, t) => if t = [] then g (u, [0]) else 0
    have hsplit : (fun (u, t) => g (u, t ++ [0])) = fun p => keep p + extract p := by
      funext p
      rcases p with ⟨u, t⟩
      cases t <;> simp [keep, extract]
    have hkeep : tensorWordEval fuel v keep = 0 := by
      apply ih v (deleteLetter_preserves_first 0 w hfirst hv)
        (deleteLetter_preserves_last 0 0 w hlast hv)
      intro u t ht
      cases t with
      | nil => simp [keep]
      | cons a t =>
        change (if a :: t = [] then 0 else g (u, (a :: t) ++ [0])) = 0
        rw [if_neg (List.cons_ne_nil _ _)]
        exact hg u _ ht
    rw [hsplit]
    change weightedWordEval (fun p => keep p + extract p) _ = _
    rw [weightedEval_add]
    change tensorWordEval fuel v keep + tensorWordEval fuel v extract = _
    rw [hkeep, zero_add]
    exact tensorWordEval_on_empty fuel v (fun u => g (u, [0]))

/-- Evaluating the tensor expansion gives zero on tests supported on a
second factor beginning in zero. This is a coefficient-level statement. -/
theorem tensorWordEval_filter_admissible {K : Type*} [CommRing K] (fuel : ℕ) (w : Word)
    (hfirst : w.headD 1 ≠ 0) (hlast : w.getLastD 0 ≠ 1) (f : Word × Word → K) :
    tensorWordEval fuel w (fun p => if p.2.headD 1 ≠ 0 then f p else 0) =
      tensorWordEval fuel w f := by
  let g : Word × Word → K := fun p => if p.2.headD 1 ≠ 0 then f p else 0
  let r : Word × Word → K := fun p => if p.2.headD 1 = 0 then f p else 0
  have hsplit : (fun p => g p + r p) = f := by
    funext p
    by_cases h : p.2.headD 1 = 0
    · simp only [g, r, if_neg (fun hn => hn h : ¬p.2.headD 1 ≠ 0), if_pos h, zero_add]
    · simp only [g, r, if_pos h, if_neg h, add_zero]
  have hr : tensorWordEval fuel w r = 0 :=
    tensorWordEval_head_zero_vanish fuel w hfirst hlast r (fun u v hv => if_neg hv)
  change tensorWordEval fuel w g = tensorWordEval fuel w f
  conv_rhs => rw [← hsplit]
  change tensorWordEval fuel w g = weightedWordEval (fun p => g p + r p) _
  rw [weightedEval_add]
  change tensorWordEval fuel w g = tensorWordEval fuel w g + tensorWordEval fuel w r
  rw [hr, add_zero]

private theorem weightedEval_filter {α K : Type*} [CommRing K] (t : List (ℤ × α))
    (choose : α → Prop) [DecidablePred choose] (f : α → K) :
    weightedWordEval f (t.filter fun p => decide (choose p.2)) =
      weightedWordEval (fun x => if choose x then f x else 0) t := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨c, x⟩
    by_cases hx : choose x
    · simp only [List.filter_cons, hx, decide_true, if_true]
      change (c : K) * f x + weightedWordEval f (t.filter fun p => decide (choose p.2)) =
        (c : K) * (if choose x then f x else 0) + weightedWordEval (fun y => if choose y then f y else 0) t
      rw [ih, if_pos hx]
    · simp only [List.filter_cons, hx, decide_false, Bool.false_eq_true, if_false]
      change weightedWordEval f (t.filter fun p => decide (choose p.2)) =
        (c : K) * (if choose x then f x else 0) + weightedWordEval (fun y => if choose y then f y else 0) t
      rw [ih, if_neg hx, mul_zero, zero_add]

/-- The version whose individual shuffle terms satisfy the endpoint conditions. -/
def admissiblePhiShuffle (w : Word) : Terms :=
  ((phiTensor w.length w).filter fun p => decide (p.2.2.headD 1 ≠ 0)).flatMap
    fun (c, u, v) => (shuffle u v).map (c, ·)

theorem eval_admissiblePhiShuffle {K : Type*} [CommRing K] (w : Word)
    (hfirst : w.headD 1 ≠ 0) (hlast : w.getLastD 0 ≠ 1) (f : Word → K) :
    weightedWordEval f (admissiblePhiShuffle w) = weightedWordEval f (phiShuffle w) := by
  rw [admissiblePhiShuffle, eval_shuffleTensorTerms,
    weightedEval_filter _ (fun p : Word × Word => p.2.headD 1 ≠ 0), eval_phiShuffle]
  exact tensorWordEval_filter_admissible w.length w hfirst hlast
    (fun (u, v) => wordShuffleEval u v f)

private theorem shuffle_first {u v s : Word} (hu : u.headD 1 ≠ 0) (hv : v.headD 1 ≠ 0)
    (hs : s ∈ shuffle u v) : s.headD 1 ≠ 0 := by
  cases u with
  | nil => simp only [shuffle_nil_left, List.mem_singleton] at hs; simpa only [hs] using hv
  | cons x u =>
    cases v with
    | nil => simp only [shuffle_nil_right, List.mem_singleton] at hs; simpa only [hs] using hu
    | cons y v =>
      simp only [shuffle_cons_cons, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩
      · exact hu
      · exact hv

private theorem shuffleAux_last (fuel : ℕ) {u v s : Word}
    (hu : u.getLastD 0 ≠ 1) (hv : v.getLastD 0 ≠ 1) (hs : s ∈ shuffleAux fuel u v) :
    s.getLastD 0 ≠ 1 := by
  induction fuel generalizing u v s with
  | zero => cases u <;> cases v <;> simp [shuffleAux] at hs <;> simp_all
  | succ fuel ih =>
    cases u with
    | nil => simp only [shuffleAux, List.mem_singleton] at hs; simpa only [hs] using hv
    | cons x u =>
      cases v with
      | nil => simp only [shuffleAux, List.mem_singleton] at hs; simpa only [hs] using hu
      | cons y v =>
        simp only [shuffleAux, List.mem_append, List.mem_map] at hs
        rcases hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
        · have hu' : u.getLastD 0 ≠ 1 := by cases u <;> simp_all
          have hlen := (shuffleAux_perm_append fuel u (y :: v) ht).length_eq
          cases t with
          | nil => simp at hlen
          | cons a t => simpa using ih hu' hv ht
        · have hv' : v.getLastD 0 ≠ 1 := by cases v <;> simp_all
          have hlen := (shuffleAux_perm_append fuel (x :: u) v ht).length_eq
          cases t with
          | nil => simp at hlen
          | cons a t => simpa using ih hu hv' ht

/-- Each word of the coefficient-equivalent shuffle expansion is admissible. -/
theorem admissiblePhiShuffle_support (w : Word)
    (hfirst : w.headD 1 ≠ 0) (hlast : w.getLastD 0 ≠ 1) {c : ℤ} {s : Word}
    (hm : (c, s) ∈ admissiblePhiShuffle w) :
    (∀ a ∈ s, a ≤ 2) ∧ s.headD 1 ≠ 0 ∧ s.getLastD 0 ≠ 1 := by
  obtain ⟨⟨d, u, v⟩, hd, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨hd, hav⟩ := List.mem_filter.mp hd
  obtain ⟨t, ht, he⟩ := List.mem_map.mp hm
  have h : t = s := congrArg Prod.snd he
  subst t
  obtain ⟨hu, hu0, hu1, hv⟩ := phiTensor_boundary_support _ _ hfirst hlast hd
  have hv0 : v.headD 1 ≠ 0 := of_decide_eq_true hav
  have hv1 : v.getLastD 0 ≠ 1 := by
    cases v using List.reverseRecOn with
    | nil => decide
    | append_singleton r a =>
      rcases hv a (by simp) with rfl | rfl <;> simp
  refine ⟨?_, shuffle_first hu0 hv0 ht, shuffleAux_last _ hu1 hv1 ht⟩
  intro a ha
  rcases List.mem_append.mp ((shuffle_perm_append ht).mem_iff.mp ha) with ha | ha
  · exact (hu a ha).le
  · rcases hv a ha with rfl | rfl <;> decide

end ZagierConfluence

open Filter Set Topology

namespace ZagierConfluence

private theorem weightedEval_mul {α K : Type*} [CommRing K] (t : List (ℤ × α))
    (c : K) (f : α → K) : weightedWordEval (fun x => c * f x) t = c * weightedWordEval f t := by
  induction t with
  | nil => simp [weightedWordEval]
  | cons p t ih =>
    rcases p with ⟨d, x⟩
    change (d : K) * (c * f x) + weightedWordEval (fun x => c * f x) t =
      c * ((d : K) * f x + weightedWordEval f t)
    rw [ih]
    ring

private theorem weightedEval_hasDerivAt (t : Terms) (F : Word → ℝ → ℝ)
    (d : Word → ℝ) (z : ℝ) (h : ∀ c v, (c, v) ∈ t → HasDerivAt (F v) (d v) z) :
    HasDerivAt (fun x => weightedWordEval (fun v => F v x) t) (weightedWordEval d t) z := by
  induction t with
  | nil => exact hasDerivAt_const z 0
  | cons p t ih =>
    rcases p with ⟨c, v⟩
    exact ((h c v List.mem_cons_self).const_mul (c : ℝ)).add
      (ih (fun d u hu => h d u (List.mem_cons_of_mem _ hu)))

private theorem weightedEval_tendsto (t : Terms) (F : Word → ℝ → ℝ)
    (g : Word → ℝ) (h : ∀ c v, (c, v) ∈ t → Tendsto (F v) atTop (𝓝 (g v))) :
    Tendsto (fun x => weightedWordEval (fun v => F v x) t) atTop (𝓝 (weightedWordEval g t)) := by
  induction t with
  | nil => exact tendsto_const_nhds
  | cons p t ih =>
    rcases p with ⟨c, v⟩
    exact (tendsto_const_nhds.mul (h c v List.mem_cons_self)).add
      (ih (fun d u hu => h d u (List.mem_cons_of_mem _ hu)))

/-- Vanishing of the shuffle standard relations from the differential law
and the limit at infinity. Both analytic hypotheses are only required on
admissible words. -/
theorem eval_standardRelation_of_deriv_and_atTop (F : Word → ℝ → ℝ) (C : Word → ℝ)
    (A B : ℝ → ℝ)
    (hd : ∀ w, w.headD 1 ≠ 0 → w.getLastD 0 ≠ 1 → (∀ a ∈ w, a ≤ 2) → ∀ z > 1,
      HasDerivAt (F w) (A z * weightedWordEval (fun v => F v z) (deleteLetter 1 0 0 w) +
        B z * weightedWordEval (fun v => F v z) (deleteLetter 1 2 0 w)) z)
    (hl : ∀ w, w.headD 1 ≠ 0 → w.getLastD 0 ≠ 1 → (∀ a ∈ w, a ≤ 2) →
      Tendsto (F w) atTop (𝓝 (constWordEval C w)))
    (w : Word) (hfirst : w.headD 1 ≠ 0) (hlast : w.getLastD 0 ≠ 1)
    (hletters : ∀ a ∈ w, a ≤ 2) (z : ℝ) (hz : 1 < z) :
    F w z = weightedWordEval (fun v => F v z) (phiShuffle w) := by
  let t := admissiblePhiShuffle w
  let G (x : ℝ) := F w x - weightedWordEval (fun v => F v x) t
  have hzero (x : ℝ) (hx : 1 < x) : HasDerivAt G 0 x := by
    let d (v : Word) (b : ℕ) := weightedWordEval (fun s => F s x) (deleteLetter 1 b 0 v)
    have hd₂ : HasDerivAt (fun x => weightedWordEval (fun v => F v x) t)
        (weightedWordEval (fun v => A x * d v 0 + B x * d v 2) t) x := by
      apply weightedEval_hasDerivAt
      intro c v hv
      obtain ⟨hv₂, hvh, hvl⟩ := admissiblePhiShuffle_support w hfirst hlast hv
      exact hd v hvh hvl hv₂ x hx
    have hcomm (b : ℕ) (hb : b = 0 ∨ b = 2) :
        weightedWordEval (fun v => d v b) t = d w b := by
      change weightedWordEval (fun v => weightedWordEval (fun s => F s x) (deleteLetter 1 b 0 v))
        (admissiblePhiShuffle w) = _
      rw [eval_admissiblePhiShuffle w hfirst hlast, eval_delete_phiShuffle b hb w hfirst hlast]
      apply weightedEval_congr
      intro c v hv
      have hs := (deleteLetter_sublist 1 b 0 w hv).subset
      exact (eval_standardRelation_of_deriv_and_atTop F C A B hd hl v
        (deleteLetter_preserves_first b w hfirst hv) (deleteLetter_preserves_last b 0 w hlast hv)
        (fun a ha => hletters a (hs ha)) x hx).symm
    have he : weightedWordEval (fun v => A x * d v 0 + B x * d v 2) t =
        A x * d w 0 + B x * d w 2 := by
      rw [weightedEval_add, weightedEval_mul, weightedEval_mul, hcomm 0 (Or.inl rfl),
        hcomm 2 (Or.inr rfl)]
    rw [he] at hd₂
    have hd₁ : HasDerivAt (F w) (A x * d w 0 + B x * d w 2) x :=
      hd w hfirst hlast hletters x hx
    convert hd₁.sub hd₂ using 1 <;> first | rfl | exact (sub_self _).symm
  have hlim₂ : Tendsto (fun x => weightedWordEval (fun v => F v x) t) atTop
      (𝓝 (weightedWordEval (constWordEval C) t)) := by
    apply weightedEval_tendsto
    intro c v hv
    obtain ⟨hv₂, hvh, hvl⟩ := admissiblePhiShuffle_support w hfirst hlast hv
    exact hl v hvh hvl hv₂
  have hC : weightedWordEval (constWordEval C) t = constWordEval C w := by
    exact (eval_admissiblePhiShuffle w hfirst hlast (constWordEval C)).trans
      (eval_const_phiShuffle w hfirst hlast C)
  have hG : Tendsto G atTop (𝓝 0) := by
    rw [hC] at hlim₂
    simpa only [sub_self] using (hl w hfirst hlast hletters).sub hlim₂
  have hconst : G =ᶠ[atTop] (fun _ => G z) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (1 : ℝ)).isPreconnected
      (fun y hy => (hzero y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hzero y hy).deriv) hx hz
  have hG' : Tendsto G atTop (𝓝 (G z)) := tendsto_const_nhds.congr' hconst.symm
  have hfinal : G z = 0 := tendsto_nhds_unique hG' hG
  exact (sub_eq_zero.mp hfinal).trans (eval_admissiblePhiShuffle w hfirst hlast _)
termination_by w.length
decreasing_by
  have hlen := deleteLetter_length 1 b 0 w hv
  omega

/-- The differential law stated in terms of the two pairs containing the
moving letter gives the standard relation on the whole positive parameter ray. -/
theorem eval_standardRelation_of_movingDeriv_and_atTop (F : Word → ℝ → ℝ) (C : Word → ℝ)
    (hd : ∀ w, w.headD 1 ≠ 0 → w.getLastD 0 ≠ 1 → (∀ a ∈ w, a ≤ 2) → ∀ z > 1,
      HasDerivAt (F w) (weightedWordEval (fun v => F v z) (deleteLetter 2 0 0 w) / z +
        weightedWordEval (fun v => F v z) (deleteLetter 2 1 0 w) / (z - 1)) z)
    (hl : ∀ w, w.headD 1 ≠ 0 → w.getLastD 0 ≠ 1 → (∀ a ∈ w, a ≤ 2) →
      Tendsto (F w) atTop (𝓝 (constWordEval C w)))
    (w : Word) (hfirst : w.headD 1 ≠ 0) (hlast : w.getLastD 0 ≠ 1)
    (hletters : ∀ a ∈ w, a ≤ 2) (z : ℝ) (hz : 1 < z) :
    F w z = weightedWordEval (fun v => F v z) (phiShuffle w) := by
  refine eval_standardRelation_of_deriv_and_atTop F C (fun x => -x⁻¹)
    (fun x => (x - 1)⁻¹ - x⁻¹) ?_ hl w hfirst hlast hletters z hz
  intro v hvh hvl hva x hx
  have hv := hd v hvh hvl hva x hx
  have hthree := weightedEval_three_derivatives v hva hvh hvl (fun s => F s x)
  rw [deleteLetter_symm 1 2 0 v]
  convert hv using 1
  rw [div_eq_mul_inv, div_eq_mul_inv]
  linear_combination -x⁻¹ * hthree

end ZagierConfluence

end

-- MZVEndpoint.lean
section

/- Power-series convergence at the admissible multiple-zeta endpoint. -/

open Filter Finset Topology

namespace ZagierMZV

/-- The coefficient of degree `n + 1` in the truncated multiple zeta series. -/
noncomputable def zetaSeriesCoeff (a : ℕ) (rest : List ℕ) (n : ℕ) : ℝ :=
  (1 / (n + 1 : ℝ) ^ a) * multiZeta.aux rest n

/-- The multiple zeta power series with argument in the closed unit interval. -/
noncomputable def zetaSeries (a : ℕ) (rest : List ℕ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, x ^ (n + 1) * zetaSeriesCoeff a rest n

theorem multiZeta_aux_nonneg (rest : List ℕ) (n : ℕ) : 0 ≤ multiZeta.aux rest n := by
  induction rest generalizing n with
  | nil => simp [multiZeta.aux]
  | cons a rest ih =>
      rw [multiZeta.aux]
      exact sum_nonneg fun m _ => mul_nonneg (by positivity) (ih m)

theorem zetaSeriesCoeff_nonneg (a : ℕ) (rest : List ℕ) (n : ℕ) :
    0 ≤ zetaSeriesCoeff a rest n :=
  mul_nonneg (by positivity) (multiZeta_aux_nonneg rest n)

private theorem one_le_succ_real (n : ℕ) : (1 : ℝ) ≤ n + 1 := by
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem reciprocal_nat_pow_le_one (n a : ℕ) : (1 : ℝ) / (n + 1) ^ a ≤ 1 := by
  apply (div_le_one (by positivity)).mpr
  exact one_le_pow₀ (one_le_succ_real n)

private theorem multiZeta_aux_le_succ_pow (rest : List ℕ) (n : ℕ) :
    multiZeta.aux rest n ≤ (n + 1 : ℝ) ^ rest.length := by
  induction rest generalizing n with
  | nil => simp [multiZeta.aux]
  | cons a rest ih =>
      calc
        multiZeta.aux (a :: rest) n =
            ∑ m ∈ range n, (1 / (m + 1 : ℝ) ^ a) * multiZeta.aux rest m := by
          rw [multiZeta.aux]
        _ ≤ ∑ _m ∈ range n, (n + 1 : ℝ) ^ rest.length := by
          apply sum_le_sum
          intro m hm
          have hmn : (m + 1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ (mem_range.mp hm).le
          exact (mul_le_of_le_one_left (multiZeta_aux_nonneg rest m) (reciprocal_nat_pow_le_one m a)).trans
            ((ih m).trans (pow_le_pow_left₀ (by positivity) hmn _))
        _ = (n : ℝ) * (n + 1 : ℝ) ^ rest.length := by simp
        _ ≤ (n + 1 : ℝ) * (n + 1 : ℝ) ^ rest.length :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) (by positivity)
        _ = (n + 1 : ℝ) ^ (a :: rest).length := by rw [List.length_cons, pow_succ']

/-- On the open unit interval the power series is summable for every index. -/
theorem summable_zetaSeries_of_norm_lt_one (a : ℕ) (rest : List ℕ) {x : ℝ} (hx : ‖x‖ < 1) :
    Summable fun n : ℕ => x ^ (n + 1) * zetaSeriesCoeff a rest n := by
  have hgeom := summable_pow_mul_geometric_of_norm_lt_one rest.length
    (r := ‖x‖) (by simpa only [norm_norm] using hx)
  have hmajor : Summable fun n : ℕ => (n + 1 : ℝ) ^ rest.length * ‖x‖ ^ (n + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ rest.length * ‖x‖ ^ n) 1).2 hgeom
  refine hmajor.of_norm_bounded fun n => ?_
  have hc : zetaSeriesCoeff a rest n ≤ (n + 1 : ℝ) ^ rest.length :=
    (mul_le_of_le_one_left (multiZeta_aux_nonneg rest n) (reciprocal_nat_pow_le_one n a)).trans
      (multiZeta_aux_le_succ_pow rest n)
  rw [norm_mul, norm_pow, Real.norm_of_nonneg (zetaSeriesCoeff_nonneg a rest n), mul_comm]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

private noncomputable def harmonicPartial (n : ℕ) : ℝ :=
  ∑ m ∈ range n, 1 / (m + 1 : ℝ)

private theorem harmonicPartial_nonneg (n : ℕ) : 0 ≤ harmonicPartial n :=
  sum_nonneg fun m _ => by positivity

private theorem harmonicPartial_mono : Monotone harmonicPartial := by
  intro m n hmn
  exact sum_le_sum_of_subset_of_nonneg (range_mono hmn) fun j _ _ => by positivity

private theorem multiZeta_aux_le_harmonicPartial_pow {rest : List ℕ}
    (hrest : ∀ s ∈ rest, 0 < s) (n : ℕ) :
    multiZeta.aux rest n ≤ harmonicPartial n ^ rest.length := by
  induction rest generalizing n with
  | nil => simp [multiZeta.aux]
  | cons a rest ih =>
      have ha : 1 ≤ a := hrest a (List.mem_cons_self ..)
      have htail : ∀ s ∈ rest, 0 < s := fun s hs => hrest s (List.mem_cons_of_mem _ hs)
      calc
        multiZeta.aux (a :: rest) n =
            ∑ m ∈ range n, (1 / (m + 1 : ℝ) ^ a) * multiZeta.aux rest m := by
          rw [multiZeta.aux]
        _ ≤ ∑ m ∈ range n, (1 / (m + 1 : ℝ)) * harmonicPartial n ^ rest.length := by
          apply sum_le_sum
          intro m hm
          have hm' : m ≤ n := (mem_range.mp hm).le
          apply mul_le_mul _ _ (multiZeta_aux_nonneg rest m) (by positivity)
          · refine one_div_le_one_div_of_le (by positivity) ?_
            simpa using pow_le_pow_right₀
              (show (1 : ℝ) ≤ m + 1 by linarith [Nat.cast_nonneg (α := ℝ) m]) ha
          · exact (ih htail m).trans (pow_le_pow_left₀ (harmonicPartial_nonneg m)
                (harmonicPartial_mono hm') rest.length)
        _ = harmonicPartial n ^ (a :: rest).length := by
          rw [← sum_mul]
          change harmonicPartial n * harmonicPartial n ^ rest.length = _
          rw [List.length_cons, pow_succ']

private theorem summable_one_div_succ_rpow {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℕ => 1 / (n + 1 : ℝ) ^ p) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ p) 1).2
      (Real.summable_one_div_nat_rpow.mpr hp)

private theorem harmonicPartial_le_rpow_mul_tsum {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    harmonicPartial n ≤ (n + 1 : ℝ) ^ ε * ∑' m : ℕ, 1 / (m + 1 : ℝ) ^ (1 + ε) := by
  calc
    harmonicPartial n = ∑ m ∈ range n, 1 / (m + 1 : ℝ) := rfl
    _ ≤ ∑ m ∈ range n, (n + 1 : ℝ) ^ ε * (1 / (m + 1 : ℝ) ^ (1 + ε)) := by
      apply sum_le_sum
      intro m hm
      have hm' : m ≤ n := (mem_range.mp hm).le
      calc
        1 / (m + 1 : ℝ) = (m + 1 : ℝ) ^ ε * (1 / (m + 1 : ℝ) ^ (1 + ε)) := by
          rw [Real.rpow_add (by positivity), Real.rpow_one]
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.succ_le_succ hm') hε.le)
          (by positivity)
    _ = (n + 1 : ℝ) ^ ε * (∑ m ∈ range n, 1 / (m + 1 : ℝ) ^ (1 + ε)) := by
      rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Summable.sum_le_tsum (range n) (fun m _ => by positivity)
        (summable_one_div_succ_rpow (p := 1 + ε) (by linarith))) (by positivity)

/-- Every admissible multiple-zeta series has summable coefficients after multiplication by any
power of the index of exponent less than one. -/
theorem summable_rpow_mul_zetaSeriesCoeff {a : ℕ} {rest : List ℕ} (ha : 2 ≤ a)
    (hrest : ∀ s ∈ rest, 0 < s) {δ : ℝ} (hδ : δ < 1) :
    Summable fun n : ℕ => (n + 1 : ℝ) ^ δ * zetaSeriesCoeff a rest n := by
  let ε : ℝ := (1 - δ) / (2 * ((rest.length : ℝ) + 1))
  let p : ℝ := (3 - δ) / 2
  let C : ℝ := ∑' m : ℕ, 1 / (m + 1 : ℝ) ^ (1 + ε)
  have hε : 0 < ε := div_pos (sub_pos.mpr hδ) (by positivity)
  have hp : 1 < p := by dsimp [p]; linarith
  have hC : 0 ≤ C := tsum_nonneg fun m => by positivity
  have hεlen : ε * ((rest.length : ℝ) + 1) = (1 - δ) / 2 := by
    dsimp [ε]
    field_simp
  have haq : δ + ε * (rest.length : ℝ) - (a : ℝ) ≤ -p := by
    have ha' : 2 ≤ (a : ℝ) := by exact_mod_cast ha
    dsimp [p]
    linarith only [hεlen, hε, ha']
  refine ((summable_one_div_succ_rpow hp).mul_left (C ^ rest.length)).of_nonneg_of_le
    (fun n => mul_nonneg (by positivity) (zetaSeriesCoeff_nonneg a rest n)) ?_
  intro n
  let y : ℝ := n + 1
  have hy : 0 < y := by dsimp [y]; positivity
  have hy' : 1 ≤ y := by dsimp [y]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hau : multiZeta.aux rest n ≤ (y ^ ε * C) ^ rest.length :=
    (multiZeta_aux_le_harmonicPartial_pow hrest n).trans
      (pow_le_pow_left₀ (harmonicPartial_nonneg n) (harmonicPartial_le_rpow_mul_tsum hε n) _)
  calc
    y ^ δ * zetaSeriesCoeff a rest n ≤ y ^ δ * ((1 / y ^ a) * (y ^ ε * C) ^ rest.length) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hau (by positivity)) (by positivity)
    _ = C ^ rest.length * y ^ (δ + ε * (rest.length : ℝ) - (a : ℝ)) := by
      rw [mul_pow, Real.rpow_sub_natCast hy.ne', Real.rpow_add hy, Real.rpow_mul_natCast hy.le]
      ring
    _ ≤ C ^ rest.length * y ^ (-p) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy' haq) (by positivity)
    _ = C ^ rest.length * (1 / y ^ p) := by rw [Real.rpow_neg hy.le, one_div]

/-- The series defining an admissible multiple zeta value is summable. -/
theorem summable_zetaSeriesCoeff {a : ℕ} {rest : List ℕ} (ha : 2 ≤ a)
    (hrest : ∀ s ∈ rest, 0 < s) : Summable (zetaSeriesCoeff a rest) := by
  simpa using summable_rpow_mul_zetaSeriesCoeff ha hrest (δ := 0) (by norm_num)

/-- Summability on the closed unit interval for any admissible index. -/
theorem summable_zetaSeries_of_mem_Icc {a : ℕ} {rest : List ℕ} (ha : 2 ≤ a)
    (hrest : ∀ s ∈ rest, 0 < s) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Summable fun n : ℕ => x ^ (n + 1) * zetaSeriesCoeff a rest n :=
  (summable_zetaSeriesCoeff ha hrest).of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg hx.1 _) (zetaSeriesCoeff_nonneg a rest n))
    (fun n => mul_le_of_le_one_left (zetaSeriesCoeff_nonneg a rest n) (pow_le_one₀ hx.1 hx.2))

/-- The truncated series converges from below to the pinned multiple zeta value. -/
theorem tendsto_zetaSeries_nhdsLT_one {a : ℕ} {rest : List ℕ} (ha : 2 ≤ a)
    (hrest : ∀ s ∈ rest, 0 < s) :
    Tendsto (zetaSeries a rest) (𝓝[<] (1 : ℝ)) (𝓝 (multiZeta (a :: rest))) := by
  change Tendsto (fun x : ℝ => ∑' n : ℕ, x ^ (n + 1) * zetaSeriesCoeff a rest n)
    (𝓝[<] (1 : ℝ)) (𝓝 (∑' n : ℕ, zetaSeriesCoeff a rest n))
  refine tendsto_tsum_of_dominated_convergence (summable_zetaSeriesCoeff ha hrest) ?_ ?_
  · intro n
    have hid : Tendsto (fun x : ℝ => x) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [one_pow, one_mul] using (hid.pow (n + 1)).mul_const (zetaSeriesCoeff a rest n)
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
    intro n
    have hc := zetaSeriesCoeff_nonneg a rest n
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx.1.le _) hc)]
    exact mul_le_of_le_one_left hc (pow_le_one₀ hx.1.le hx.2.le)

private theorem one_sub_pow_le_nat_mul_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (k : ℕ) : 1 - x ^ k ≤ (k : ℝ) * (1 - x) := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        1 - x ^ (k + 1) = (1 - x ^ k) + x ^ k * (1 - x) := by rw [pow_succ]; ring
        _ ≤ (k : ℝ) * (1 - x) + 1 * (1 - x) :=
          add_le_add ih (mul_le_mul_of_nonneg_right (pow_le_one₀ hx0 hx1) (sub_nonneg.mpr hx1))
        _ = (↑(k + 1) : ℝ) * (1 - x) := by push_cast; ring

private theorem one_sub_pow_le_sqrt {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    1 - x ^ k ≤ Real.sqrt (1 - x) * (k : ℝ) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (sub_nonneg.mpr hx1), mul_comm (1 - x)]
  apply Real.le_sqrt_of_sq_le
  calc
    (1 - x ^ k) ^ 2 = (1 - x ^ k) * (1 - x ^ k) := sq _
    _ ≤ 1 * (1 - x ^ k) :=
      mul_le_mul_of_nonneg_right (sub_le_self _ (pow_nonneg hx0 _))
        (sub_nonneg.mpr (pow_le_one₀ hx0 hx1))
    _ ≤ (k : ℝ) * (1 - x) := by simpa using one_sub_pow_le_nat_mul_one_sub hx0 hx1 k

/-- An admissible multiple-zeta power series approaches its endpoint with square-root error. -/
theorem abs_multiZeta_sub_zetaSeries_le {a : ℕ} {rest : List ℕ} (ha : 2 ≤ a)
    (hrest : ∀ s ∈ rest, 0 < s) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |multiZeta (a :: rest) - zetaSeries a rest x| ≤ Real.sqrt (1 - x) *
      ∑' n : ℕ, (n + 1 : ℝ) ^ (1 / 2 : ℝ) * zetaSeriesCoeff a rest n := by
  have hc := summable_zetaSeriesCoeff ha hrest
  have hp := summable_zetaSeries_of_mem_Icc ha hrest hx
  have hw := summable_rpow_mul_zetaSeriesCoeff ha hrest (δ := 1 / 2) (by norm_num)
  have hsum : Summable fun n : ℕ => (1 - x ^ (n + 1)) * zetaSeriesCoeff a rest n :=
    (hc.sub hp).congr fun n => by ring
  have heq : multiZeta (a :: rest) - zetaSeries a rest x =
      ∑' n : ℕ, (1 - x ^ (n + 1)) * zetaSeriesCoeff a rest n := by
    change (∑' n : ℕ, zetaSeriesCoeff a rest n) - (∑' n : ℕ, x ^ (n + 1) * zetaSeriesCoeff a rest n) = _
    rw [← hc.tsum_sub hp]
    congr 1
    funext n
    ring
  rw [heq, abs_of_nonneg (tsum_nonneg fun n =>
    mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2)) (zetaSeriesCoeff_nonneg a rest n)), ← tsum_mul_left]
  refine hsum.tsum_le_tsum (fun n => ?_) (hw.mul_left _)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (zetaSeriesCoeff_nonneg a rest n)
  simpa only [Nat.cast_add, Nat.cast_one] using one_sub_pow_le_sqrt hx.1 hx.2 (n + 1)

end ZagierMZV

end

-- MZVInterior.lean
section

/- The positive iterated integral recurrences for the multiple zeta power series. -/

open Finset MeasureTheory Set

namespace ZagierMZV

private theorem integral_monomial_mul (n : ℕ) (c : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (∫ t in Ioc 0 x, t ^ n * c) = (x ^ (n + 1) / (n + 1 : ℝ)) * c := by
  rw [← intervalIntegral.integral_of_le hx, intervalIntegral.integral_mul_const, integral_pow]
  simp

private theorem integral_tsum_nonneg_monomial {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n)
    {x : ℝ} (hx : 0 ≤ x)
    (hs : Summable fun n : ℕ => (x ^ (n + 1) / (n + 1 : ℝ)) * c n) :
    (∫ t in 0..x, ∑' n : ℕ, t ^ n * c n) = ∑' n : ℕ, (x ^ (n + 1) / (n + 1 : ℝ)) * c n := by
  rw [intervalIntegral.integral_of_le hx]
  have hInt (n : ℕ) := integral_monomial_mul n (c n) hx
  have hNorm (n : ℕ) :
      (∫ t in Ioc 0 x, ‖t ^ n * c n‖) = (x ^ (n + 1) / (n + 1 : ℝ)) * c n := by
    rw [← hInt]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht =>
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht.1.le _) (hc n))
  have hIntegrable (n : ℕ) : IntegrableOn (fun t : ℝ => t ^ n * c n) (Ioc 0 x) := by
    have hcont : Continuous (fun t : ℝ => t ^ n * c n) := (continuous_id.pow n).mul continuous_const
    exact (hcont.intervalIntegrable 0 x).1
  calc
    _ = ∑' n : ℕ, ∫ t in Ioc 0 x, t ^ n * c n :=
      (integral_tsum_of_summable_integral_norm hIntegrable (by simpa only [hNorm] using hs)).symm
    _ = _ := tsum_congr hInt

private theorem intervalIntegrable_tsum_nonneg_monomial {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n)
    {x : ℝ} (hx : 0 ≤ x)
    (hs : Summable fun n : ℕ => (x ^ (n + 1) / (n + 1 : ℝ)) * c n) :
    IntervalIntegrable (fun t : ℝ => ∑' n : ℕ, t ^ n * c n) volume 0 x := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
  have hCont (n : ℕ) : Continuous (fun t : ℝ => t ^ n * c n) :=
    (continuous_id.pow n).mul continuous_const
  refine ⟨(Measurable.tsum (fun n => (hCont n).measurable)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have hNorm (n : ℕ) : (∫⁻ t in Ioc 0 x, ‖t ^ n * c n‖ₑ) =
      ENNReal.ofReal ((x ^ (n + 1) / (n + 1 : ℝ)) * c n) := by
    rw [← integral_monomial_mul n (c n) hx,
      ofReal_integral_eq_lintegral_ofReal ((hCont n).intervalIntegrable 0 x).1]
    · apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact Real.enorm_of_nonneg (mul_nonneg (pow_nonneg ht.1.le _) (hc n))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact mul_nonneg (pow_nonneg ht.1.le _) (hc n)
  calc
    _ ≤ ∫⁻ t in Ioc 0 x, ∑' n : ℕ, ‖t ^ n * c n‖ₑ :=
      lintegral_mono fun t => enorm_tsum_le_tsum_enorm
    _ = ∑' n : ℕ, ∫⁻ t in Ioc 0 x, ‖t ^ n * c n‖ₑ :=
      lintegral_tsum (fun n => (hCont n).measurable.enorm.aemeasurable)
    _ = ∑' n : ℕ, ENNReal.ofReal ((x ^ (n + 1) / (n + 1 : ℝ)) * c n) := tsum_congr hNorm
    _ = ENNReal.ofReal (∑' n : ℕ, (x ^ (n + 1) / (n + 1 : ℝ)) * c n) :=
      (ENNReal.ofReal_tsum_of_nonneg
        (fun n => mul_nonneg (div_nonneg (pow_nonneg hx _) (by positivity)) (hc n)) hs).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

private theorem integral_inv_mul_zetaSeries_of_summable (a : ℕ) (rest : List ℕ)
    {x : ℝ} (hx : 0 ≤ x)
    (hSum : Summable fun n : ℕ => x ^ (n + 1) * zetaSeriesCoeff (a + 1) rest n) :
    (∫ t in 0..x, t⁻¹ * zetaSeries a rest t) = zetaSeries (a + 1) rest x := by
  have hTerm (n : ℕ) : (x ^ (n + 1) / (n + 1 : ℝ)) * zetaSeriesCoeff a rest n =
      x ^ (n + 1) * zetaSeriesCoeff (a + 1) rest n := by
    unfold zetaSeriesCoeff
    rw [pow_succ (n + 1 : ℝ) a]
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp
  calc
    _ = ∫ t in 0..x, ∑' n : ℕ, t ^ n * zetaSeriesCoeff a rest n := by
      apply intervalIntegral.integral_congr_Ioo_of_le hx
      intro t ht
      change t⁻¹ * (∑' n : ℕ, t ^ (n + 1) * zetaSeriesCoeff a rest n) =
        ∑' n : ℕ, t ^ n * zetaSeriesCoeff a rest n
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      rw [pow_succ]
      field_simp [ht.1.ne']
    _ = _ := by
      rw [integral_tsum_nonneg_monomial (zetaSeriesCoeff_nonneg a rest) hx
        (by simpa only [hTerm] using hSum), zetaSeries]
      exact tsum_congr hTerm

/-- Adding an outer `dt / t` increases the first index by one. -/
theorem integral_inv_mul_zetaSeries (a : ℕ) (rest : List ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    (∫ t in 0..x, t⁻¹ * zetaSeries a rest t) = zetaSeries (a + 1) rest x :=
  integral_inv_mul_zetaSeries_of_summable a rest hx.1
    (summable_zetaSeries_of_norm_lt_one (a + 1) rest
      (by simpa only [Real.norm_of_nonneg hx.1] using hx.2))

private theorem integral_inv_mul_zetaSeries_one {a : ℕ} (ha : 1 ≤ a) {rest : List ℕ}
    (hrest : ∀ s ∈ rest, 0 < s) :
    (∫ t in 0..1, t⁻¹ * zetaSeries a rest t) = multiZeta ((a + 1) :: rest) := by
  have hSum := summable_zetaSeriesCoeff (show 2 ≤ a + 1 by omega) hrest
  simpa only [zetaSeries, one_pow, one_mul, multiZeta, zetaSeriesCoeff] using
    integral_inv_mul_zetaSeries_of_summable a rest (show (0 : ℝ) ≤ 1 by norm_num)
      (by simpa only [one_pow, one_mul] using hSum)

private theorem inv_one_sub_mul_zetaSeries_eq_tsum_aux (b : ℕ) (rest : List ℕ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 - t)⁻¹ * zetaSeries b rest t = ∑' n : ℕ, t ^ n * multiZeta.aux (b :: rest) n := by
  let g : ℕ → ℝ := fun n => match n with
    | 0 => 0
    | k + 1 => t ^ (k + 1) * zetaSeriesCoeff b rest k
  have hg : Summable g := (summable_nat_add_iff (f := g) 1).1
    (summable_zetaSeries_of_norm_lt_one b rest (by simpa only [Real.norm_of_nonneg ht0] using ht1))
  have hg_eq : ∑' n, g n = zetaSeries b rest t := by
    simpa only [zetaSeries, sum_range_one, show g 0 = 0 by rfl, zero_add] using
      (hg.sum_add_tsum_nat_add 1).symm
  rw [mul_comm, ← hg_eq, ← tsum_geometric_of_lt_one ht0 ht1,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hg.norm (summable_geometric_of_lt_one ht0 ht1).norm]
  apply tsum_congr
  intro n
  rw [sum_range_succ', show g 0 = 0 by rfl, zero_mul, add_zero, multiZeta.aux, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hkn : k + 1 + (n - (k + 1)) = n := by have := mem_range.mp hk; omega
  change (t ^ (k + 1) * zetaSeriesCoeff b rest k) * t ^ (n - (k + 1)) =
    t ^ n * zetaSeriesCoeff b rest k
  rw [mul_right_comm, ← pow_add, hkn]

private theorem integral_inv_one_sub_tsum_aux (rest : List ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    (∫ t in 0..x, ∑' n : ℕ, t ^ n * multiZeta.aux rest n) = zetaSeries 1 rest x := by
  have hTerm (n : ℕ) : (x ^ (n + 1) / (n + 1 : ℝ)) * multiZeta.aux rest n =
      x ^ (n + 1) * zetaSeriesCoeff 1 rest n := by
    simp only [zetaSeriesCoeff, pow_one, div_eq_mul_inv, one_mul, mul_assoc]
  have hSum := summable_zetaSeries_of_norm_lt_one 1 rest
    (show ‖x‖ < 1 by simpa only [Real.norm_of_nonneg hx.1] using hx.2)
  rw [integral_tsum_nonneg_monomial (multiZeta_aux_nonneg rest) hx.1
      (by simpa only [hTerm] using hSum), zetaSeries]
  exact tsum_congr hTerm

/-- Adding an outer `dt / (1 - t)` prepends an index of one. -/
theorem integral_inv_one_sub_mul_zetaSeries (b : ℕ) (rest : List ℕ) {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) :
    (∫ t in 0..x, (1 - t)⁻¹ * zetaSeries b rest t) = zetaSeries 1 (b :: rest) x := by
  calc
    _ = ∫ t in 0..x, ∑' n : ℕ, t ^ n * multiZeta.aux (b :: rest) n := by
      apply intervalIntegral.integral_congr_Ioo_of_le hx.1
      intro t ht
      exact inv_one_sub_mul_zetaSeries_eq_tsum_aux b rest ht.1.le (ht.2.trans hx.2)
    _ = _ := integral_inv_one_sub_tsum_aux (b :: rest) hx

/-- The depth-one case comes from integrating the geometric series. -/
theorem integral_inv_one_sub_eq_zetaSeries {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    (∫ t in 0..x, (1 - t)⁻¹) = zetaSeries 1 [] x := by
  calc
    _ = ∫ t in 0..x, ∑' n : ℕ, t ^ n * multiZeta.aux [] n := by
      apply intervalIntegral.integral_congr_Ioo_of_le hx.1
      intro t ht
      simpa only [multiZeta.aux, mul_one] using (tsum_geometric_of_lt_one ht.1.le (ht.2.trans hx.2)).symm
    _ = _ := integral_inv_one_sub_tsum_aux [] hx

/-- The recursive positive iterated integral. The outermost letter is first. -/
noncomputable def positiveWordIntegral : List ℕ → ℝ → ℝ
  | [], _ => 1
  | 0 :: w, x => ∫ t in 0..x, t⁻¹ * positiveWordIntegral w t
  | (_ + 1) :: w, x => ∫ t in 0..x, (1 - t)⁻¹ * positiveWordIntegral w t

/-- The binary integration word for a descending multiple-zeta index, outermost letter first. -/
def mzvIntegralWord : List ℕ → List ℕ
  | [] => []
  | a :: rest => List.replicate (a - 1) 0 ++ 1 :: mzvIntegralWord rest

private theorem positiveWordIntegral_replicate_zero {w : List ℕ} {a : ℕ} {rest : List ℕ}
    (hw : ∀ {x : ℝ}, x ∈ Set.Ico 0 1 → positiveWordIntegral w x = zetaSeries a rest x)
    (k : ℕ) {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    positiveWordIntegral (List.replicate k 0 ++ w) x = zetaSeries (a + k) rest x := by
  induction k generalizing x with
  | zero => exact hw hx
  | succ k ih =>
      calc
        _ = ∫ t in 0..x, t⁻¹ * positiveWordIntegral (List.replicate k 0 ++ w) t := rfl
        _ = ∫ t in 0..x, t⁻¹ * zetaSeries (a + k) rest t := by
          apply intervalIntegral.integral_congr_Ioo_of_le hx.1
          intro t ht
          exact congrArg (t⁻¹ * ·) (ih ⟨ht.1.le, ht.2.trans hx.2⟩)
        _ = _ := integral_inv_mul_zetaSeries (a + k) rest hx

/-- The binary iterated integral on `[0, x]` equals the multiple zeta power series for `x < 1`. -/
theorem positiveWordIntegral_mzvIntegralWord (a : ℕ) (rest : List ℕ) (ha : 0 < a)
    (hrest : ∀ s ∈ rest, 0 < s) {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    positiveWordIntegral (mzvIntegralWord (a :: rest)) x = zetaSeries a rest x := by
  induction rest generalizing a x with
  | nil =>
      have hbase {t : ℝ} (ht : t ∈ Set.Ico 0 1) : positiveWordIntegral [1] t = zetaSeries 1 [] t := by
        simpa only [positiveWordIntegral, mul_one] using integral_inv_one_sub_eq_zetaSeries ht
      simpa only [mzvIntegralWord, show 1 + (a - 1) = a by omega] using
        positiveWordIntegral_replicate_zero hbase (a - 1) hx
  | cons b rest ih =>
      have hb := hrest b List.mem_cons_self
      have htail : ∀ s ∈ rest, 0 < s := fun s hs => hrest s (List.mem_cons_of_mem _ hs)
      have hbase {t : ℝ} (ht : t ∈ Set.Ico 0 1) :
          positiveWordIntegral (1 :: mzvIntegralWord (b :: rest)) t = zetaSeries 1 (b :: rest) t := by
        calc
          _ = ∫ u in 0..t, (1 - u)⁻¹ * positiveWordIntegral (mzvIntegralWord (b :: rest)) u := rfl
          _ = ∫ u in 0..t, (1 - u)⁻¹ * zetaSeries b rest u := by
            apply intervalIntegral.integral_congr_Ioo_of_le ht.1
            intro u hu
            exact congrArg ((1 - u)⁻¹ * ·) (ih b hb htail ⟨hu.1.le, hu.2.trans ht.2⟩)
          _ = _ := integral_inv_one_sub_mul_zetaSeries b rest ht
      simpa only [mzvIntegralWord, show 1 + (a - 1) = a by omega] using
        positiveWordIntegral_replicate_zero hbase (a - 1) hx

/-- At an admissible endpoint the actual binary iterated integral equals the pinned MZV. -/
theorem positiveWordIntegral_mzvIntegralWord_one (a : ℕ) (rest : List ℕ) (ha : 2 ≤ a)
    (hrest : ∀ s ∈ rest, 0 < s) :
    positiveWordIntegral (mzvIntegralWord (a :: rest)) 1 = multiZeta (a :: rest) := by
  have hpos : 0 < a - 1 := by omega
  have hrep : List.replicate (a - 1) (0 : ℕ) = 0 :: List.replicate (a - 1 - 1) 0 := by
    calc
      _ = List.replicate ((a - 1 - 1) + 1) 0 := congrArg (fun k => List.replicate k 0) (by omega)
      _ = _ := rfl
  have hword : mzvIntegralWord (a :: rest) = 0 :: mzvIntegralWord ((a - 1) :: rest) := by
    simp only [mzvIntegralWord, hrep, List.cons_append]
  rw [hword]
  calc
    _ = ∫ t in 0..1, t⁻¹ * positiveWordIntegral (mzvIntegralWord ((a - 1) :: rest)) t := rfl
    _ = ∫ t in 0..1, t⁻¹ * zetaSeries (a - 1) rest t := by
      apply intervalIntegral.integral_congr_Ioo_of_le (show (0 : ℝ) ≤ 1 by norm_num)
      intro t ht
      exact congrArg (t⁻¹ * ·) (positiveWordIntegral_mzvIntegralWord (a - 1) rest hpos hrest
        ⟨ht.1.le, ht.2⟩)
    _ = multiZeta (((a - 1) + 1) :: rest) := integral_inv_mul_zetaSeries_one hpos hrest
    _ = _ := by rw [show a - 1 + 1 = a by omega]

/-- The last integration against `dt / t` is integrable up to and including one. -/
theorem intervalIntegrable_inv_mul_positiveWordIntegral (a : ℕ) (rest : List ℕ)
    (ha : 0 < a) (hrest : ∀ s ∈ rest, 0 < s) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    IntervalIntegrable (fun t => t⁻¹ * positiveWordIntegral (mzvIntegralWord (a :: rest)) t) volume 0 x := by
  have hTerm (n : ℕ) : (x ^ (n + 1) / (n + 1 : ℝ)) * zetaSeriesCoeff a rest n =
      x ^ (n + 1) * zetaSeriesCoeff (a + 1) rest n := by
    unfold zetaSeriesCoeff
    rw [pow_succ (n + 1 : ℝ) a]
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp
  have hSum := summable_zetaSeries_of_mem_Icc (show 2 ≤ a + 1 by omega) hrest hx
  refine (intervalIntegrable_tsum_nonneg_monomial (zetaSeriesCoeff_nonneg a rest) hx.1
    (by simpa only [hTerm] using hSum)).congr_uIoo ?_
  rw [uIoo_of_le hx.1]
  intro t ht
  change (∑' n : ℕ, t ^ n * zetaSeriesCoeff a rest n) =
    t⁻¹ * positiveWordIntegral (mzvIntegralWord (a :: rest)) t
  rw [positiveWordIntegral_mzvIntegralWord a rest ha hrest ⟨ht.1.le, ht.2.trans_le hx.2⟩,
    zetaSeries, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [pow_succ]
  field_simp [ht.1.ne']

/-- The last integration against `dt / (1 - t)` is integrable at every interior endpoint. -/
theorem intervalIntegrable_inv_one_sub_mul_positiveWordIntegral (rest : List ℕ)
    (hrest : ∀ s ∈ rest, 0 < s) {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    IntervalIntegrable (fun t => (1 - t)⁻¹ * positiveWordIntegral (mzvIntegralWord rest) t) volume 0 x := by
  have hTerm (n : ℕ) : (x ^ (n + 1) / (n + 1 : ℝ)) * multiZeta.aux rest n =
      x ^ (n + 1) * zetaSeriesCoeff 1 rest n := by
    simp only [zetaSeriesCoeff, pow_one, div_eq_mul_inv, one_mul, mul_assoc]
  have hSum := summable_zetaSeries_of_norm_lt_one 1 rest
    (show ‖x‖ < 1 by simpa only [Real.norm_of_nonneg hx.1] using hx.2)
  refine (intervalIntegrable_tsum_nonneg_monomial (multiZeta_aux_nonneg rest) hx.1
    (by simpa only [hTerm] using hSum)).congr_uIoo ?_
  rw [uIoo_of_le hx.1]
  intro t ht
  change (∑' n : ℕ, t ^ n * multiZeta.aux rest n) =
    (1 - t)⁻¹ * positiveWordIntegral (mzvIntegralWord rest) t
  cases rest with
  | nil => simpa only [multiZeta.aux, positiveWordIntegral, mzvIntegralWord, mul_one] using
      tsum_geometric_of_lt_one ht.1.le (ht.2.trans hx.2)
  | cons b rest =>
      have hb := hrest b List.mem_cons_self
      have htail : ∀ s ∈ rest, 0 < s := fun s hs => hrest s (List.mem_cons_of_mem _ hs)
      rw [positiveWordIntegral_mzvIntegralWord b rest hb htail ⟨ht.1.le, ht.2.trans hx.2⟩]
      exact (inv_one_sub_mul_zetaSeries_eq_tsum_aux b rest ht.1.le (ht.2.trans hx.2)).symm

end ZagierMZV

end

-- MZVWordBridge.lean
section

/- The orientation and sign for Hirose's binary words at the MZV endpoint. -/

open Set

namespace ZagierMZV

/-- Recursive iterated integral of `dt / (t - positions a)`. The outermost letter is first. -/
noncomputable def signedIteratedIntegral (positions : ℕ → ℝ) : List ℕ → ℝ → ℝ
  | [], _ => 1
  | a :: w, x => ∫ t in 0..x, (t - positions a)⁻¹ * signedIteratedIntegral positions w t

/-- Letter positions after specializing every nonzero letter to one. -/
noncomputable def binaryPositions (a : ℕ) : ℝ := if a = 0 then 0 else 1

/-- Scaling all letter positions by `z` replaces the endpoint by `x / z`. -/
theorem signedIteratedIntegral_scale_positions (positions : ℕ → ℝ) (w : List ℕ)
    {z : ℝ} (hz : z ≠ 0) (x : ℝ) :
    signedIteratedIntegral (fun a => z * positions a) w x = signedIteratedIntegral positions w (x / z) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
      calc
        _ = ∫ t in 0..x, (t - z * positions a)⁻¹ * signedIteratedIntegral positions w (t / z) := by
          simp only [signedIteratedIntegral, ih]
        _ = ∫ t in 0..x, z⁻¹ * ((t / z - positions a)⁻¹ * signedIteratedIntegral positions w (t / z)) := by
          apply intervalIntegral.integral_congr
          intro t _
          change (t - z * positions a)⁻¹ * signedIteratedIntegral positions w (t / z) = _
          rw [show t - z * positions a = z * (t / z - positions a) by field_simp [hz],
            mul_inv, mul_assoc]
        _ = z⁻¹ * ∫ t in 0..x, (t / z - positions a)⁻¹ * signedIteratedIntegral positions w (t / z) :=
          intervalIntegral.integral_const_mul _ _
        _ = _ := by
          simpa only [smul_eq_mul, zero_div, signedIteratedIntegral] using
            intervalIntegral.inv_smul_integral_comp_div (a := 0) (b := x)
              (fun t => (t - positions a)⁻¹ * signedIteratedIntegral positions w t) z

/-- Moving all nonzero binary letters from one to `z` is a common dilation. -/
theorem signedIteratedIntegral_all_nonzero_at (w : List ℕ) {z : ℝ} (hz : z ≠ 0) (x : ℝ) :
    signedIteratedIntegral (fun a : ℕ => if a = 0 then 0 else z) w x =
      signedIteratedIntegral binaryPositions w (x / z) := by
  have hp : (fun a : ℕ => if a = 0 then 0 else z) = (fun a => z * binaryPositions a) := by
    funext a
    by_cases ha : a = 0 <;> simp [binaryPositions, ha]
  rw [hp, signedIteratedIntegral_scale_positions binaryPositions w hz x]

/-- The number of nonzero letters, which determines the sign of the integral. -/
def nonzeroLetters : List ℕ → ℕ
  | [] => 0
  | 0 :: w => nonzeroLetters w
  | (_ + 1) :: w => nonzeroLetters w + 1

private theorem signedIteratedIntegral_binary_eq_sign (w : List ℕ) (x : ℝ) :
    signedIteratedIntegral binaryPositions w x = (-1 : ℝ) ^ nonzeroLetters w * positiveWordIntegral w x := by
  induction w generalizing x with
  | nil => simp [signedIteratedIntegral, nonzeroLetters, positiveWordIntegral]
  | cons a w ih =>
      cases a with
      | zero =>
          simp only [signedIteratedIntegral, binaryPositions, eq_self, if_true, sub_zero, nonzeroLetters,
            positiveWordIntegral]
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro t _
          change t⁻¹ * signedIteratedIntegral binaryPositions w t =
            (-1 : ℝ) ^ nonzeroLetters w * (t⁻¹ * positiveWordIntegral w t)
          rw [ih]
          ring
      | succ a =>
          simp only [signedIteratedIntegral, binaryPositions, Nat.succ_ne_zero, if_false,
            nonzeroLetters, positiveWordIntegral]
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro t _
          change (t - 1)⁻¹ * signedIteratedIntegral binaryPositions w t =
            (-1 : ℝ) ^ (nonzeroLetters w + 1) * ((1 - t)⁻¹ * positiveWordIntegral w t)
          rw [ih, show t - 1 = -(1 - t) by ring, inv_neg, pow_succ]
          ring

private theorem nonzeroLetters_replicate_zero_append (n : ℕ) (w : List ℕ) :
    nonzeroLetters (List.replicate n 0 ++ w) = nonzeroLetters w := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem nonzeroLetters_mzvIntegralWord (k : List ℕ) :
    nonzeroLetters (mzvIntegralWord k) = k.length := by
  induction k with
  | nil => rfl
  | cons a k ih =>
      simp only [mzvIntegralWord, nonzeroLetters_replicate_zero_append, nonzeroLetters, ih, List.length_cons]

private theorem indexWord_append_for_integral (s t : List ℕ) :
    ZagierConfluence.indexWord (s ++ t) = ZagierConfluence.indexWord s ++ ZagierConfluence.indexWord t := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [ZagierConfluence.indexWord, ih, List.append_assoc]

/-- Hirose's increasing-variable word is reversed before recursive integration. -/
theorem mzvIntegralWord_eq_reverse_indexWord_reverse (k : List ℕ) :
    mzvIntegralWord k = (ZagierConfluence.indexWord k.reverse).reverse := by
  induction k with
  | nil => rfl
  | cons a k ih =>
      simp only [List.reverse_cons, indexWord_append_for_integral, List.reverse_append,
        ← ih, mzvIntegralWord, ZagierConfluence.indexWord, List.reverse_replicate, List.append_nil,
        List.reverse_cons, List.append_assoc, List.singleton_append]

/-- The signed binary word evaluates to the positive truncated series times the depth sign. -/
theorem signedIteratedIntegral_indexWord_reverse (a : ℕ) (rest : List ℕ) (ha : 0 < a)
    (hrest : ∀ s ∈ rest, 0 < s) {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    signedIteratedIntegral binaryPositions (ZagierConfluence.indexWord (a :: rest).reverse).reverse x =
      (-1 : ℝ) ^ (a :: rest).length * zetaSeries a rest x := by
  rw [← mzvIntegralWord_eq_reverse_indexWord_reverse, signedIteratedIntegral_binary_eq_sign,
    nonzeroLetters_mzvIntegralWord, positiveWordIntegral_mzvIntegralWord a rest ha hrest hx]

/-- Hirose's binary word for an admissible index has the expected signed MZV at one. -/
theorem signedIteratedIntegral_indexWord_reverse_one (a : ℕ) (rest : List ℕ) (ha : 2 ≤ a)
    (hrest : ∀ s ∈ rest, 0 < s) :
    signedIteratedIntegral binaryPositions (ZagierConfluence.indexWord (a :: rest).reverse).reverse 1 =
      (-1 : ℝ) ^ (a :: rest).length * multiZeta (a :: rest) := by
  rw [← mzvIntegralWord_eq_reverse_indexWord_reverse, signedIteratedIntegral_binary_eq_sign,
    nonzeroLetters_mzvIntegralWord, positiveWordIntegral_mzvIntegralWord_one a rest ha hrest]

/-- The same square-root estimate in the signed binary integral convention. -/
theorem abs_signedIteratedIntegral_indexWord_reverse_sub_one_le (a : ℕ) (rest : List ℕ)
    (ha : 2 ≤ a) (hrest : ∀ s ∈ rest, 0 < s) {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    |signedIteratedIntegral binaryPositions (ZagierConfluence.indexWord (a :: rest).reverse).reverse 1 -
      signedIteratedIntegral binaryPositions (ZagierConfluence.indexWord (a :: rest).reverse).reverse x| ≤
      Real.sqrt (1 - x) * ∑' n : ℕ, (n + 1 : ℝ) ^ (1 / 2 : ℝ) * zetaSeriesCoeff a rest n := by
  rw [signedIteratedIntegral_indexWord_reverse_one a rest ha hrest,
    signedIteratedIntegral_indexWord_reverse a rest (by omega) hrest hx, ← mul_sub, abs_mul]
  simpa only [abs_pow, abs_neg, abs_one, one_pow, one_mul] using
    abs_multiZeta_sub_zetaSeries_le ha hrest ⟨hx.1, hx.2.le⟩

end ZagierMZV

end

-- MZVMixed.lean
section

/- Monotone comparison of mixed positive kernels with the binary endpoint. -/

open MeasureTheory Set

namespace ZagierMZV

noncomputable def positivePositionKernel (p : ℕ → ℝ) (a : ℕ) (t : ℝ) : ℝ :=
  if a = 0 then t⁻¹ else (p a - t)⁻¹

/-- Positive iterated integrals, with nonzero letters to the right of the endpoints. -/
noncomputable def positivePositionIntegral (p : ℕ → ℝ) : List ℕ → ℝ → ℝ
  | [], _ => 1
  | a :: w, x => ∫ t in 0..x, positivePositionKernel p a t * positivePositionIntegral p w t

private theorem measurable_integral_variable_Ioc {f l u : ℝ → ℝ}
    (hf : Measurable f) (hl : Measurable l) (hu : Measurable u) :
    Measurable (fun x => ∫ t in Ioc (l x) (u x), f t) := by
  let S : Set (ℝ × ℝ) := {r | l r.1 < r.2 ∧ r.2 ≤ u r.1}
  have hS : MeasurableSet S := (measurableSet_lt (hl.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd (hu.comp measurable_fst))
  have hF := (((hf.comp measurable_snd).indicator hS).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable
  convert hF using 1
  ext x
  rw [← integral_indicator measurableSet_Ioc]
  rfl

private theorem measurable_intervalIntegral_upper {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun x => ∫ t in 0..x, f t) :=
  (measurable_integral_variable_Ioc hf measurable_const measurable_id).sub
    (measurable_integral_variable_Ioc hf measurable_id measurable_const)

private theorem measurable_positivePositionKernel (p : ℕ → ℝ) (a : ℕ) :
    Measurable (positivePositionKernel p a) := by
  change Measurable (fun t : ℝ => if a = 0 then t⁻¹ else (p a - t)⁻¹)
  by_cases ha : a = 0 <;> simp only [ha, if_true, if_false] <;> fun_prop

theorem measurable_positivePositionIntegral (p : ℕ → ℝ) (w : List ℕ) :
    Measurable (positivePositionIntegral p w) := by
  induction w with
  | nil => exact measurable_const
  | cons a w ih =>
      exact measurable_intervalIntegral_upper ((measurable_positivePositionKernel p a).mul ih)

private theorem positivePositionKernel_nonneg {p : ℕ → ℝ} {a : ℕ} {t : ℝ}
    (hp : a ≠ 0 → 1 ≤ p a) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ positivePositionKernel p a t := by
  by_cases ha : a = 0
  · simpa only [positivePositionKernel, ha, if_true] using inv_nonneg.mpr ht0
  · simpa only [positivePositionKernel, ha, if_false] using
      inv_nonneg.mpr (sub_nonneg.mpr (ht1.trans (hp ha)))

private theorem positivePositionKernel_antitone {p q : ℕ → ℝ} {a : ℕ} {t : ℝ}
    (hp : a ≠ 0 → 1 ≤ p a) (hpq : a ≠ 0 → p a ≤ q a) (ht1 : t < 1) :
    positivePositionKernel q a t ≤ positivePositionKernel p a t := by
  by_cases ha : a = 0
  · simp [positivePositionKernel, ha]
  · simpa only [positivePositionKernel, ha, if_false] using
      inv_anti₀ (sub_pos.mpr (ht1.trans_le (hp ha))) (sub_le_sub_right (hpq ha) t)

private theorem positiveWordIntegral_cons_eq (a : ℕ) (w : List ℕ) (x : ℝ) :
    positiveWordIntegral (a :: w) x =
      ∫ t in 0..x, positivePositionKernel binaryPositions a t * positiveWordIntegral w t := by
  cases a <;> simp [positiveWordIntegral, positivePositionKernel, binaryPositions]

private theorem positivePositionIntegral_cons_compare {p q : ℕ → ℝ}
    (hp : ∀ a ≠ 0, 1 ≤ p a) (hpq : ∀ a ≠ 0, p a ≤ q a) {a : ℕ} {w : List ℕ}
    {x : ℝ} (hx : x ∈ Icc 0 1)
    (hBin : IntervalIntegrable (fun t => positivePositionKernel binaryPositions a t * positiveWordIntegral w t)
      volume 0 x)
    (hw : ∀ t ∈ Ioo 0 x, 0 ≤ positivePositionIntegral q w t ∧
      positivePositionIntegral q w t ≤ positivePositionIntegral p w t ∧
      positivePositionIntegral p w t ≤ positiveWordIntegral w t) :
    0 ≤ positivePositionIntegral q (a :: w) x ∧
      positivePositionIntegral q (a :: w) x ≤ positivePositionIntegral p (a :: w) x ∧
      positivePositionIntegral p (a :: w) x ≤ positiveWordIntegral (a :: w) x := by
  let fq := fun t => positivePositionKernel q a t * positivePositionIntegral q w t
  let fp := fun t => positivePositionKernel p a t * positivePositionIntegral p w t
  let fb := fun t => positivePositionKernel binaryPositions a t * positiveWordIntegral w t
  have horder (t : ℝ) (ht : t ∈ Ioo 0 x) : 0 ≤ fq t ∧ 0 ≤ fp t ∧ fq t ≤ fp t ∧ fp t ≤ fb t := by
    obtain ⟨hwq, hwqp, hwpb⟩ := hw t ht
    have hwp := hwq.trans hwqp
    have hlt := ht.2.trans_le hx.2
    have hq0 := positivePositionKernel_nonneg (fun h => (hp a h).trans (hpq a h)) ht.1.le hlt.le
    have hp0 := positivePositionKernel_nonneg (hp a) ht.1.le hlt.le
    have hBinOne : a ≠ 0 → 1 ≤ binaryPositions a := by intro h; simp [binaryPositions, h]
    have hb0 := positivePositionKernel_nonneg hBinOne ht.1.le hlt.le
    have hqp := positivePositionKernel_antitone (hp a) (hpq a) hlt
    have hpb := positivePositionKernel_antitone hBinOne (fun h => by simpa [binaryPositions, h] using hp a h) hlt
    exact ⟨mul_nonneg hq0 hwq, mul_nonneg hp0 hwp, mul_le_mul hqp hwqp hwq hp0,
      mul_le_mul hpb hwpb hwp hb0⟩
  have hIntP : IntervalIntegrable fp volume 0 x := by
    refine hBin.mono_fun' ((measurable_positivePositionKernel p a).mul
      (measurable_positivePositionIntegral p w)).aestronglyMeasurable ?_
    rw [uIoc_of_le hx.1, ← restrict_Ioo_eq_restrict_Ioc]
    apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro t ht
    exact (Real.norm_of_nonneg (horder t ht).2.1).trans_le (horder t ht).2.2.2
  have hIntQ : IntervalIntegrable fq volume 0 x := by
    refine hIntP.mono_fun' ((measurable_positivePositionKernel q a).mul
      (measurable_positivePositionIntegral q w)).aestronglyMeasurable ?_
    rw [uIoc_of_le hx.1, ← restrict_Ioo_eq_restrict_Ioc]
    apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro t ht
    exact (Real.norm_of_nonneg (horder t ht).1).trans_le (horder t ht).2.2.1
  simp only [positivePositionIntegral, positiveWordIntegral_cons_eq]
  refine ⟨?_,
    intervalIntegral.integral_mono_on_of_le_Ioo hx.1 hIntQ hIntP fun t ht => (horder t ht).2.2.1,
    intervalIntegral.integral_mono_on_of_le_Ioo hx.1 hIntP hBin fun t ht => (horder t ht).2.2.2⟩
  rw [intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_nonneg measurableSet_Ioo fun t ht => (horder t ht).1

/-- The integral decreases when nonzero positions move right, with the binary endpoint as upper bound. -/
theorem positivePositionIntegral_mzvIntegralWord_compare {p q : ℕ → ℝ}
    (hp : ∀ a ≠ 0, 1 ≤ p a) (hpq : ∀ a ≠ 0, p a ≤ q a)
    (a : ℕ) (rest : List ℕ) (ha : 0 < a) (hrest : ∀ s ∈ rest, 0 < s)
    {x : ℝ} (hx : x ∈ Icc 0 1) (hInterior : a = 1 → x < 1) :
    0 ≤ positivePositionIntegral q (mzvIntegralWord (a :: rest)) x ∧
      positivePositionIntegral q (mzvIntegralWord (a :: rest)) x ≤
        positivePositionIntegral p (mzvIntegralWord (a :: rest)) x ∧
      positivePositionIntegral p (mzvIntegralWord (a :: rest)) x ≤
        positiveWordIntegral (mzvIntegralWord (a :: rest)) x := by
  by_cases h : a = 1
  · subst a
    change 0 ≤ positivePositionIntegral q (1 :: mzvIntegralWord rest) x ∧
      positivePositionIntegral q (1 :: mzvIntegralWord rest) x ≤
        positivePositionIntegral p (1 :: mzvIntegralWord rest) x ∧
      positivePositionIntegral p (1 :: mzvIntegralWord rest) x ≤
        positiveWordIntegral (1 :: mzvIntegralWord rest) x
    apply positivePositionIntegral_cons_compare hp hpq hx
    · simpa only [positivePositionKernel, Nat.one_ne_zero, if_false, binaryPositions] using
        intervalIntegrable_inv_one_sub_mul_positiveWordIntegral rest hrest ⟨hx.1, hInterior rfl⟩
    · intro t ht
      cases rest with
      | nil => simp [mzvIntegralWord, positivePositionIntegral, positiveWordIntegral]
      | cons b rest =>
          have hb := hrest b List.mem_cons_self
          have htail : ∀ s ∈ rest, 0 < s := fun s hs => hrest s (List.mem_cons_of_mem _ hs)
          exact positivePositionIntegral_mzvIntegralWord_compare hp hpq b rest hb htail
            ⟨ht.1.le, ht.2.le.trans hx.2⟩ (fun _ => ht.2.trans_le hx.2)
  · have hb : 0 < a - 1 := by omega
    have hrep : List.replicate (a - 1) (0 : ℕ) = 0 :: List.replicate (a - 1 - 1) 0 := by
      calc
        _ = List.replicate ((a - 1 - 1) + 1) 0 := congrArg (fun k => List.replicate k 0) (by omega)
        _ = _ := rfl
    have hword : mzvIntegralWord (a :: rest) = 0 :: mzvIntegralWord ((a - 1) :: rest) := by
      simp only [mzvIntegralWord, hrep, List.cons_append]
    rw [hword]
    apply positivePositionIntegral_cons_compare hp hpq hx
    · simpa only [positivePositionKernel, eq_self, if_true] using
        intervalIntegrable_inv_mul_positiveWordIntegral (a - 1) rest hb hrest hx
    · intro t ht
      exact positivePositionIntegral_mzvIntegralWord_compare hp hpq (a - 1) rest hb hrest
        ⟨ht.1.le, ht.2.le.trans hx.2⟩ (fun _ => ht.2.trans_le hx.2)
termination_by a + rest.sum
decreasing_by
  all_goals
    simp_wf
    first | assumption | (subst_vars; simp [List.sum_cons])

private theorem positivePositionIntegral_binary (w : List ℕ) (x : ℝ) :
    positivePositionIntegral binaryPositions w x = positiveWordIntegral w x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => rw [positivePositionIntegral, positiveWordIntegral_cons_eq]; simp only [ih]

/-- Changing the signs of all nonzero kernels contributes one sign per nonzero letter. -/
theorem signedIteratedIntegral_eq_sign_mul_positivePositionIntegral {p : ℕ → ℝ} (hp : p 0 = 0)
    (w : List ℕ) (x : ℝ) :
    signedIteratedIntegral p w x = (-1 : ℝ) ^ nonzeroLetters w * positivePositionIntegral p w x := by
  induction w generalizing x with
  | nil => simp [signedIteratedIntegral, nonzeroLetters, positivePositionIntegral]
  | cons a w ih =>
      cases a with
      | zero =>
          simp only [signedIteratedIntegral, hp, sub_zero, nonzeroLetters, positivePositionIntegral,
            positivePositionKernel, eq_self, if_true]
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro t _
          change t⁻¹ * signedIteratedIntegral p w t =
            (-1 : ℝ) ^ nonzeroLetters w * (t⁻¹ * positivePositionIntegral p w t)
          rw [ih]
          ring
      | succ a =>
          simp only [signedIteratedIntegral, nonzeroLetters, positivePositionIntegral,
            positivePositionKernel, Nat.succ_ne_zero, if_false]
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro t _
          change (t - p (a + 1))⁻¹ * signedIteratedIntegral p w t =
            (-1 : ℝ) ^ (nonzeroLetters w + 1) * ((p (a + 1) - t)⁻¹ * positivePositionIntegral p w t)
          rw [ih, show t - p (a + 1) = -(p (a + 1) - t) by ring, inv_neg, pow_succ]
          ring

/-- Keeping some nonzero letters at one and moving others by at most `z - 1` incurs a
square-root error at the admissible endpoint. -/
theorem abs_signedIteratedIntegral_mixed_sub_binary_le {p : ℕ → ℝ} (hp0 : p 0 = 0)
    {z : ℝ} (hz : 1 < z) (hp : ∀ a ≠ 0, p a ∈ Icc 1 z)
    (a : ℕ) (rest : List ℕ) (ha : 2 ≤ a) (hrest : ∀ s ∈ rest, 0 < s) :
    |signedIteratedIntegral binaryPositions (ZagierConfluence.indexWord (a :: rest).reverse).reverse 1 -
      signedIteratedIntegral p (ZagierConfluence.indexWord (a :: rest).reverse).reverse 1| ≤
      Real.sqrt (z - 1) * ∑' n : ℕ, (n + 1 : ℝ) ^ (1 / 2 : ℝ) * zetaSeriesCoeff a rest n := by
  rw [← mzvIntegralWord_eq_reverse_indexWord_reverse]
  let w := mzvIntegralWord (a :: rest)
  let q := fun a : ℕ => if a = 0 then 0 else z
  have hq0 : q 0 = 0 := by simp [q]
  have hbin0 : binaryPositions 0 = 0 := by simp [binaryPositions]
  have hz0 : 0 < z := zero_lt_one.trans hz
  have hx : 1 / z ∈ Ico (0 : ℝ) 1 :=
    ⟨(one_div_pos.mpr hz0).le, by simpa only [one_div] using inv_lt_one_of_one_lt₀ hz⟩
  have hcomp := positivePositionIntegral_mzvIntegralWord_compare (p := p) (q := q)
    (fun a ha => (hp a ha).1) (fun a ha => by simpa only [q, ha, if_false] using (hp a ha).2)
    a rest (by omega) hrest (x := 1) (by norm_num) (fun h => by omega)
  have hLower : positivePositionIntegral q w 1 = zetaSeries a rest (1 / z) := by
    have h := signedIteratedIntegral_all_nonzero_at w hz0.ne' 1
    change signedIteratedIntegral q w 1 = _ at h
    rw [signedIteratedIntegral_eq_sign_mul_positivePositionIntegral hq0,
      signedIteratedIntegral_eq_sign_mul_positivePositionIntegral hbin0, positivePositionIntegral_binary,
      positiveWordIntegral_mzvIntegralWord a rest (by omega) hrest hx] at h
    exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) h
  have hUpper := positiveWordIntegral_mzvIntegralWord_one a rest ha hrest
  have hbound : Real.sqrt (1 - 1 / z) ≤ Real.sqrt (z - 1) := by
    apply Real.sqrt_le_sqrt
    rw [show 1 - 1 / z = (z - 1) / z by field_simp [hz0.ne']]
    exact div_le_self (sub_nonneg.mpr hz.le) hz.le
  rw [signedIteratedIntegral_eq_sign_mul_positivePositionIntegral hbin0,
    signedIteratedIntegral_eq_sign_mul_positivePositionIntegral hp0,
    positivePositionIntegral_binary, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (sub_nonneg.mpr hcomp.2.2)]
  calc
    _ ≤ positiveWordIntegral w 1 - positivePositionIntegral q w 1 := sub_le_sub_left hcomp.2.1 _
    _ = multiZeta (a :: rest) - zetaSeries a rest (1 / z) := by rw [hLower]; exact congrArg (· - _) hUpper
    _ ≤ |multiZeta (a :: rest) - zetaSeries a rest (1 / z)| := le_abs_self _
    _ ≤ Real.sqrt (1 - 1 / z) * ∑' n : ℕ, (n + 1 : ℝ) ^ (1 / 2 : ℝ) * zetaSeriesCoeff a rest n :=
      abs_multiZeta_sub_zetaSeries_le ha hrest ⟨hx.1, hx.2.le⟩
    _ ≤ _ := mul_le_mul_of_nonneg_right hbound
      (tsum_nonneg fun n => mul_nonneg (by positivity) (zetaSeriesCoeff_nonneg a rest n))

end ZagierMZV

end

-- CompactShuffle.lean
section

open MeasureTheory Set
open scoped Interval

namespace ZagierConfluence

theorem integral_shuffle_nil_left (v : Word) : shuffle [] v = [v] := by
  cases v <;> rfl

theorem integral_shuffle_nil_right (u : Word) : shuffle u [] = [u] := by
  cases u <;> rfl

theorem integral_shuffle_cons_cons (a b : ℕ) (u v : Word) :
    shuffle (a :: u) (b :: v) =
      (shuffle u (b :: v)).map (a :: ·) ++ (shuffle (a :: u) v).map (b :: ·) := by
  unfold shuffle
  rw [show u.length + (b :: v).length = (a :: u).length + v.length by simp; omega]
  rfl

end ZagierConfluence

namespace ZagierMZV

open ZagierConfluence (Word shuffle integral_shuffle_nil_left integral_shuffle_nil_right
  integral_shuffle_cons_cons)

/-- The outermost kernel comes first. Both endpoints can be in the interior of the domain. -/
noncomputable def compactIteratedIntegral (kernel : ℕ → ℝ → ℝ) (l : ℝ) : Word → ℝ → ℝ
  | [], _ => 1
  | a :: u, x => ∫ t in l..x, kernel a t * compactIteratedIntegral kernel l u t

theorem continuousOn_compactIteratedIntegral {kernel : ℕ → ℝ → ℝ} {l r : ℝ}
    (hlr : l ≤ r) (hk : ∀ a, ContinuousOn (kernel a) (Icc l r)) (u : Word) :
    ContinuousOn (compactIteratedIntegral kernel l u) (Icc l r) := by
  induction u with
  | nil => exact continuousOn_const
  | cons a u ih =>
    have hi : IntervalIntegrable (fun t => kernel a t * compactIteratedIntegral kernel l u t)
        volume l r := ((hk a).mul ih).intervalIntegrable_of_Icc hlr
    simpa only [uIcc_of_le hlr, compactIteratedIntegral] using
      (intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc)

private theorem hasDerivAt_compactIteratedIntegral_cons {kernel : ℕ → ℝ → ℝ} {l r : ℝ}
    (hlr : l ≤ r) (hk : ∀ a, ContinuousOn (kernel a) (Icc l r))
    (a : ℕ) (u : Word) {x : ℝ} (hx : x ∈ Ioo l r) :
    HasDerivAt (compactIteratedIntegral kernel l (a :: u))
      (kernel a x * compactIteratedIntegral kernel l u x) x := by
  have hc : ContinuousOn (fun t => kernel a t * compactIteratedIntegral kernel l u t) (Icc l r) :=
    (hk a).mul (continuousOn_compactIteratedIntegral hlr hk u)
  have hc' := (hc x (Ioo_subset_Icc_self hx)).continuousAt (Icc_mem_nhds hx.1 hx.2)
  exact intervalIntegral.integral_hasDerivAt_right
    ((hc.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hc.mono Ioo_subset_Icc_self) x hx) hc'

private theorem integral_compactIteratedIntegral_map_cons (kernel : ℕ → ℝ → ℝ)
    (l x : ℝ) (a : ℕ) (words : List Word)
    (hi : ∀ w ∈ words, IntervalIntegrable
      (fun t => kernel a t * compactIteratedIntegral kernel l w t) volume l x) :
    IntervalIntegrable
        (fun t => kernel a t * (words.map (compactIteratedIntegral kernel l · t)).sum)
        volume l x ∧
      (∫ t in l..x, kernel a t * (words.map (compactIteratedIntegral kernel l · t)).sum) =
        (words.map (fun w => compactIteratedIntegral kernel l (a :: w) x)).sum := by
  induction words with
  | nil => simp
  | cons w words ih =>
    have h := hi w List.mem_cons_self
    have htail := ih (fun v hv => hi v (List.mem_cons_of_mem _ hv))
    simp only [List.map_cons, List.sum_cons, mul_add]
    exact ⟨h.add htail.1, (intervalIntegral.integral_add h htail.1).trans
      (congrArg (compactIteratedIntegral kernel l (a :: w) x + ·) htail.2)⟩

/-- The shuffle product on a closed interval with continuous kernels, with multiplicities. -/
theorem compactIteratedIntegral_shuffle {kernel : ℕ → ℝ → ℝ} {l r : ℝ}
    (hlr : l ≤ r) (hk : ∀ a, ContinuousOn (kernel a) (Icc l r))
    (u v : Word) {x : ℝ} (hx : x ∈ Icc l r) :
    compactIteratedIntegral kernel l u x * compactIteratedIntegral kernel l v x =
      ((shuffle u v).map (compactIteratedIntegral kernel l · x)).sum := by
  let J := compactIteratedIntegral kernel l
  change J u x * J v x = _
  have hcont (w : Word) : ContinuousOn (J w) (Icc l r) :=
    continuousOn_compactIteratedIntegral hlr hk w
  have hi (a : ℕ) (w : Word) {y : ℝ} (hy : y ∈ Icc l r) :
      IntervalIntegrable (fun t => kernel a t * J w t) volume l y :=
    (((hk a).mul (hcont w)).mono (Icc_subset_Icc_right hy.2)).intervalIntegrable_of_Icc hy.1
  induction u generalizing v x with
  | nil => simp [integral_shuffle_nil_left, J, compactIteratedIntegral]
  | cons a u ihu =>
    induction v generalizing x with
    | nil => simp [integral_shuffle_nil_right, J, compactIteratedIntegral]
    | cons b v ihv =>
      have hAu : IntervalIntegrable (fun t => kernel a t * J u t) volume l x := hi _ _ hx
      have hBv : IntervalIntegrable (fun t => kernel b t * J v t) volume l x := hi _ _ hx
      have hUa : ContinuousOn (J (a :: u)) (uIcc l x) := by
        rw [uIcc_of_le hx.1]
        exact (hcont _).mono (Icc_subset_Icc_right hx.2)
      have hVb : ContinuousOn (J (b :: v)) (uIcc l x) := by
        rw [uIcc_of_le hx.1]
        exact (hcont _).mono (Icc_subset_Icc_right hx.2)
      have hprod := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt hUa hVb
        (fun t ht => hasDerivAt_compactIteratedIntegral_cons hlr hk a u
          ⟨(min_eq_left hx.1 ▸ ht.1), (max_eq_right hx.1 ▸ ht.2).trans_le hx.2⟩)
        (fun t ht => hasDerivAt_compactIteratedIntegral_cons hlr hk b v
          ⟨(min_eq_left hx.1 ▸ ht.1), (max_eq_right hx.1 ▸ ht.2).trans_le hx.2⟩)
        hAu hBv
      have hzero (c : ℕ) (w : Word) : J (c :: w) l = 0 :=
        intervalIntegral.integral_same
      rw [hzero, zero_mul, sub_zero, intervalIntegral.integral_add
        (hAu.mul_continuousOn hVb) (hBv.continuousOn_mul hUa)] at hprod
      rw [integral_shuffle_cons_cons, List.map_append, List.sum_append, List.map_map,
        List.map_map, ← hprod]
      change _ = ((shuffle u (b :: v)).map (fun w => J (a :: w) x)).sum +
        ((shuffle (a :: u) v).map (fun w => J (b :: w) x)).sum
      congr 1
      · rw [← (integral_compactIteratedIntegral_map_cons kernel l x a
          (shuffle u (b :: v)) (fun w _ => hi a w hx)).2]
        apply intervalIntegral.integral_congr_Ioo_of_le hx.1
        intro t ht
        have ht' : t ∈ Icc l r := ⟨ht.1.le, ht.2.le.trans hx.2⟩
        change kernel a t * J u t * J (b :: v) t = _
        rw [mul_assoc, ihu (b :: v) ht']
      · rw [← (integral_compactIteratedIntegral_map_cons kernel l x b
          (shuffle (a :: u) v) (fun w _ => hi b w hx)).2]
        apply intervalIntegral.integral_congr_Ioo_of_le hx.1
        intro t ht
        have ht' : t ∈ Icc l r := ⟨ht.1.le, ht.2.le.trans hx.2⟩
        change J (a :: u) t * (kernel b t * J v t) = _
        rw [mul_left_comm, ihv ht']

end ZagierMZV

end

-- ShuffleReverse.lean
section

open Set

namespace ZagierConfluence

private def shuffleSum {A : Type*} [AddCommMonoid A] (f : Word → A) (u v : Word) : A :=
  ((shuffle u v).map f).sum

@[simp] private theorem shuffleSum_nil_left {A : Type*} [AddCommMonoid A]
    (f : Word → A) (v : Word) : shuffleSum f [] v = f v := by
  simp [shuffleSum, integral_shuffle_nil_left]

@[simp] private theorem shuffleSum_nil_right {A : Type*} [AddCommMonoid A]
    (f : Word → A) (u : Word) : shuffleSum f u [] = f u := by
  simp [shuffleSum, integral_shuffle_nil_right]

private theorem shuffleSum_cons_cons {A : Type*} [AddCommMonoid A]
    (f : Word → A) (a b : ℕ) (u v : Word) :
    shuffleSum f (a :: u) (b :: v) =
      shuffleSum (fun w => f (a :: w)) u (b :: v) +
        shuffleSum (fun w => f (b :: w)) (a :: u) v := by
  simp only [shuffleSum, integral_shuffle_cons_cons, List.map_append, List.sum_append, List.map_map]
  rfl

private theorem shuffleSum_snoc_snoc {A : Type*} [AddCommMonoid A]
    (f : Word → A) (a b : ℕ) (u v : Word) :
    shuffleSum f (u ++ [a]) (v ++ [b]) =
      shuffleSum (fun w => f (w ++ [a])) u (v ++ [b]) +
        shuffleSum (fun w => f (w ++ [b])) (u ++ [a]) v := by
  induction u generalizing v f with
  | nil =>
    induction v generalizing f with
    | nil => simp [shuffleSum_cons_cons, add_comm]
    | cons y v ih =>
      simp only [List.nil_append, List.cons_append]
      rw [shuffleSum_cons_cons f a y [] (v ++ [b])]
      rw [show shuffleSum (fun w => f (y :: w)) [a] (v ++ [b]) =
          shuffleSum (fun w => f (y :: (w ++ [a]))) [] (v ++ [b]) +
            shuffleSum (fun w => f (y :: (w ++ [b]))) [a] v by
        simpa only [List.nil_append] using ih (fun w => f (y :: w))]
      simp only [shuffleSum_nil_left, shuffleSum_cons_cons, List.cons_append]
      abel
  | cons x u ihu =>
    induction v generalizing f with
    | nil =>
      simp only [List.nil_append, List.cons_append]
      rw [shuffleSum_cons_cons f x b (u ++ [a]) []]
      rw [show shuffleSum (fun w => f (x :: w)) (u ++ [a]) [b] =
          shuffleSum (fun w => f (x :: (w ++ [a]))) u [b] +
            shuffleSum (fun w => f (x :: (w ++ [b]))) (u ++ [a]) [] by
        simpa only [List.nil_append] using ihu (fun w => f (x :: w)) []]
      simp only [shuffleSum_nil_right, shuffleSum_cons_cons, List.cons_append]
      abel
    | cons y v ihv =>
      simp only [List.cons_append]
      rw [shuffleSum_cons_cons f x y (u ++ [a]) (v ++ [b])]
      rw [show shuffleSum (fun w => f (x :: w)) (u ++ [a]) (y :: (v ++ [b])) =
          shuffleSum (fun w => f (x :: (w ++ [a]))) u (y :: (v ++ [b])) +
            shuffleSum (fun w => f (x :: (w ++ [b]))) (u ++ [a]) (y :: v) by
        simpa only [List.cons_append] using ihu (fun w => f (x :: w)) (y :: v)]
      rw [show shuffleSum (fun w => f (y :: w)) (x :: (u ++ [a])) (v ++ [b]) =
          shuffleSum (fun w => f (y :: (w ++ [a]))) (x :: u) (v ++ [b]) +
            shuffleSum (fun w => f (y :: (w ++ [b]))) (x :: (u ++ [a])) v by
        simpa only [List.cons_append] using ihv (fun w => f (y :: w))]
      simp only [shuffleSum_cons_cons, List.cons_append]
      abel

/-- Reversing all words preserves the shuffle multiplicities. -/
theorem sum_map_shuffle_reverse {A : Type*} [AddCommMonoid A]
    (f : Word → A) (u v : Word) :
    ((shuffle u v).map (fun w => f w.reverse)).sum = ((shuffle u.reverse v.reverse).map f).sum := by
  change shuffleSum (fun w => f w.reverse) u v = shuffleSum f u.reverse v.reverse
  induction u generalizing v f with
  | nil => simp
  | cons a u ihu =>
    induction v generalizing f with
    | nil => simp
    | cons b v ihv =>
      rw [shuffleSum_cons_cons]
      simp only [List.reverse_cons]
      rw [ihu (fun w => f (w ++ [a])) (b :: v), ihv (fun w => f (w ++ [b]))]
      simpa only [List.reverse_cons] using (shuffleSum_snoc_snoc f a b u.reverse v.reverse).symm

end ZagierConfluence

namespace ZagierMZV

open ZagierConfluence

/-- The compact shuffle identity for words listed from innermost to outermost. -/
theorem compactIteratedIntegral_shuffle_reverse {kernel : ℕ → ℝ → ℝ} {l r : ℝ}
    (hlr : l ≤ r) (hk : ∀ a, ContinuousOn (kernel a) (Icc l r))
    (u v : Word) {x : ℝ} (hx : x ∈ Icc l r) :
    compactIteratedIntegral kernel l u.reverse x * compactIteratedIntegral kernel l v.reverse x =
      ((shuffle u v).map (fun w => compactIteratedIntegral kernel l w.reverse x)).sum := by
  rw [compactIteratedIntegral_shuffle hlr hk _ _ hx]
  exact (sum_map_shuffle_reverse (compactIteratedIntegral kernel l · x) u v).symm

end ZagierMZV

end

-- IntegrableShuffle.lean
section

open MeasureTheory Set
open scoped Interval

namespace ZagierMZV

open ZagierConfluence (Word shuffle integral_shuffle_nil_left integral_shuffle_nil_right
  integral_shuffle_cons_cons sum_map_shuffle_reverse)

private theorem intervalIntegrable_prefix {f : ℝ → ℝ} {l r x : ℝ}
    (hf : IntervalIntegrable f volume l r) (hx : x ∈ Icc l r) :
    IntervalIntegrable f volume l x := by
  apply hf.mono_set
  simp only [uIcc_of_le hx.1, uIcc_of_le (hx.1.trans hx.2)]
  exact Icc_subset_Icc_right hx.2

private theorem continuousOn_of_iterated_integrable {kernel : ℕ → ℝ → ℝ} {l r : ℝ}
    {valid : Word → Prop} (hlr : l ≤ r)
    (hi : ∀ a w, valid (a :: w) → IntervalIntegrable
      (fun t => kernel a t * compactIteratedIntegral kernel l w t) volume l r)
    (w : Word) (hw : valid w) :
    ContinuousOn (compactIteratedIntegral kernel l w) (Icc l r) := by
  cases w with
  | nil => exact continuousOn_const
  | cons a w =>
    simpa only [uIcc_of_le hlr, compactIteratedIntegral] using
      (intervalIntegral.continuousOn_primitive_interval' (hi a w hw) left_mem_uIcc)

private theorem integral_compactIteratedIntegral_map_cons_of_integrable (kernel : ℕ → ℝ → ℝ)
    (l x : ℝ) (a : ℕ) (words : List Word)
    (hi : ∀ w ∈ words, IntervalIntegrable
      (fun t => kernel a t * compactIteratedIntegral kernel l w t) volume l x) :
    IntervalIntegrable
        (fun t => kernel a t * (words.map (compactIteratedIntegral kernel l · t)).sum)
        volume l x ∧
      (∫ t in l..x, kernel a t * (words.map (compactIteratedIntegral kernel l · t)).sum) =
        (words.map (fun w => compactIteratedIntegral kernel l (a :: w) x)).sum := by
  induction words with
  | nil => simp
  | cons w words ih =>
    have h := hi w List.mem_cons_self
    have htail := ih (fun v hv => hi v (List.mem_cons_of_mem _ hv))
    simp only [List.map_cons, List.sum_cons, mul_add]
    exact ⟨h.add htail.1, (intervalIntegral.integral_add h htail.1).trans
      (congrArg (compactIteratedIntegral kernel l (a :: w) x + ·) htail.2)⟩

/-- Shuffle for kernels continuous in the interior whose relevant recursive integrals exist
on the closed interval. The word condition is closed under taking tails and shuffling. -/
theorem iteratedIntegral_shuffle_of_integrable {kernel : ℕ → ℝ → ℝ} {l r : ℝ}
    {valid : Word → Prop} (hlr : l ≤ r)
    (hk : ∀ a, ContinuousOn (kernel a) (Ioo l r))
    (htail : ∀ a w, valid (a :: w) → valid w)
    (hshuffle : ∀ u v, valid u → valid v → ∀ w ∈ shuffle u v, valid w)
    (hInt : ∀ a w, valid (a :: w) → IntervalIntegrable
      (fun t => kernel a t * compactIteratedIntegral kernel l w t) volume l r)
    (u v : Word) (hu : valid u) (hv : valid v) {x : ℝ} (hx : x ∈ Icc l r) :
    compactIteratedIntegral kernel l u x * compactIteratedIntegral kernel l v x =
      ((shuffle u v).map (compactIteratedIntegral kernel l · x)).sum := by
  let J := compactIteratedIntegral kernel l
  change J u x * J v x = _
  have hcont (w : Word) (hw : valid w) : ContinuousOn (J w) (Icc l r) :=
    continuousOn_of_iterated_integrable hlr hInt w hw
  have hi (a : ℕ) (w : Word) (hw : valid (a :: w)) {y : ℝ} (hy : y ∈ Icc l r) :
      IntervalIntegrable (fun t => kernel a t * J w t) volume l y :=
    intervalIntegrable_prefix (hInt a w hw) hy
  have hderiv (a : ℕ) (w : Word) (hw : valid (a :: w)) {t : ℝ} (ht : t ∈ Ioo l r) :
      HasDerivAt (J (a :: w)) (kernel a t * J w t) t := by
    have hc : ContinuousOn (fun y => kernel a y * J w y) (Ioo l r) :=
      (hk a).mul ((hcont w (htail a w hw)).mono Ioo_subset_Icc_self)
    exact intervalIntegral.integral_hasDerivAt_right (hi a w hw (Ioo_subset_Icc_self ht))
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hc t ht)
      ((hc t ht).continuousAt (isOpen_Ioo.mem_nhds ht))
  induction u generalizing v x with
  | nil => simp [integral_shuffle_nil_left, J, compactIteratedIntegral]
  | cons a u ihu =>
    induction v generalizing x with
    | nil => simp [integral_shuffle_nil_right, J, compactIteratedIntegral]
    | cons b v ihv =>
      have hAu : IntervalIntegrable (fun t => kernel a t * J u t) volume l x := hi _ _ hu hx
      have hBv : IntervalIntegrable (fun t => kernel b t * J v t) volume l x := hi _ _ hv hx
      have hUa : ContinuousOn (J (a :: u)) (uIcc l x) := by
        rw [uIcc_of_le hx.1]
        exact (hcont _ hu).mono (Icc_subset_Icc_right hx.2)
      have hVb : ContinuousOn (J (b :: v)) (uIcc l x) := by
        rw [uIcc_of_le hx.1]
        exact (hcont _ hv).mono (Icc_subset_Icc_right hx.2)
      have hprod := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt hUa hVb
        (fun t ht => hderiv a u hu
          ⟨(min_eq_left hx.1 ▸ ht.1), (max_eq_right hx.1 ▸ ht.2).trans_le hx.2⟩)
        (fun t ht => hderiv b v hv
          ⟨(min_eq_left hx.1 ▸ ht.1), (max_eq_right hx.1 ▸ ht.2).trans_le hx.2⟩)
        hAu hBv
      have hzero (c : ℕ) (w : Word) : J (c :: w) l = 0 :=
        intervalIntegral.integral_same
      rw [hzero, zero_mul, sub_zero, intervalIntegral.integral_add
        (hAu.mul_continuousOn hVb) (hBv.continuousOn_mul hUa)] at hprod
      rw [integral_shuffle_cons_cons, List.map_append, List.sum_append, List.map_map,
        List.map_map, ← hprod]
      change _ = ((shuffle u (b :: v)).map (fun w => J (a :: w) x)).sum +
        ((shuffle (a :: u) v).map (fun w => J (b :: w) x)).sum
      congr 1
      · rw [← (integral_compactIteratedIntegral_map_cons_of_integrable kernel l x a
          (shuffle u (b :: v)) (fun w hw => hi a w (hshuffle _ _ hu hv _ (by
            rw [integral_shuffle_cons_cons]
            exact List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩))) hx)).2]
        apply intervalIntegral.integral_congr_Ioo_of_le hx.1
        intro t ht
        have ht' : t ∈ Icc l r := ⟨ht.1.le, ht.2.le.trans hx.2⟩
        change kernel a t * J u t * J (b :: v) t = _
        rw [mul_assoc, ihu (b :: v) (htail _ _ hu) hv ht']
      · rw [← (integral_compactIteratedIntegral_map_cons_of_integrable kernel l x b
          (shuffle (a :: u) v) (fun w hw => hi b w (hshuffle _ _ hu hv _ (by
            rw [integral_shuffle_cons_cons]
            exact List.mem_append_right _ (List.mem_map.mpr ⟨w, hw, rfl⟩))) hx)).2]
        apply intervalIntegral.integral_congr_Ioo_of_le hx.1
        intro t ht
        have ht' : t ∈ Icc l r := ⟨ht.1.le, ht.2.le.trans hx.2⟩
        change J (a :: u) t * (kernel b t * J v t) = _
        rw [mul_left_comm, ihv (htail _ _ hv) ht']

end ZagierMZV

end

-- SingularIntegrability.lean
section

/- Endpoint integrability for the signed iterated integrals of mixed words. -/

open MeasureTheory Set

namespace ZagierMZV

open ZagierConfluence (Word)

/-- The empty word and words whose innermost letter is away from zero. -/
def IntegrableAtZeroWord (w : Word) : Prop := w.getLastD 1 ≠ 0

theorem IntegrableAtZeroWord.tail {a : ℕ} {w : Word} (h : IntegrableAtZeroWord (a :: w)) :
    IntegrableAtZeroWord w := by
  cases w with
  | nil => simp [IntegrableAtZeroWord]
  | cons b w => exact h

private def toBinaryLetter (a : ℕ) : ℕ := if a = 0 then 0 else 1

theorem mzvIntegralWord_toBinary (w : Word) (hw : IntegrableAtZeroWord w) :
    ∃ k : List ℕ, (∀ a ∈ k, 0 < a) ∧ mzvIntegralWord k = w.map toBinaryLetter := by
  induction w with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons a w ih =>
    obtain ⟨k, hpos, hk⟩ := ih hw.tail
    by_cases ha : a = 0
    · subst a
      have hwne : w ≠ [] := by
        intro hw0
        subst w
        simp [IntegrableAtZeroWord] at hw
      cases k with
      | nil =>
        cases w with
        | nil => exact (hwne rfl).elim
        | cons b w => simp [mzvIntegralWord] at hk
      | cons b k =>
        have hb := hpos b List.mem_cons_self
        refine ⟨(b + 1) :: k, ?_, ?_⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · omega
          · exact hpos c (List.mem_cons_of_mem _ hc)
        · rw [List.map_cons, ← hk]
          change mzvIntegralWord ((b + 1) :: k) = 0 :: mzvIntegralWord (b :: k)
          simp only [mzvIntegralWord, Nat.add_sub_cancel]
          rw [show b = (b - 1) + 1 by omega, List.replicate_succ, Nat.add_sub_cancel,
            List.cons_append]
    · refine ⟨1 :: k, ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · omega
        · exact hpos b hb
      · simp [mzvIntegralWord, toBinaryLetter, ha, hk]

private theorem intervalIntegrable_binary_outer {a : ℕ} {w : Word}
    (hw : IntegrableAtZeroWord (a :: w)) {x : ℝ} (hx : x ∈ Icc 0 1)
    (hInterior : a ≠ 0 → x < 1) :
    IntervalIntegrable
      (fun t => positivePositionKernel binaryPositions (toBinaryLetter a) t *
        positiveWordIntegral (w.map toBinaryLetter) t) volume 0 x := by
  obtain ⟨k, hpos, hk⟩ := mzvIntegralWord_toBinary w hw.tail
  rw [← hk]
  by_cases ha : a = 0
  · subst a
    cases k with
    | nil =>
      cases w with
      | nil => simp [IntegrableAtZeroWord] at hw
      | cons b w => simp [mzvIntegralWord] at hk
    | cons b k =>
      simpa [positivePositionKernel, toBinaryLetter] using
        intervalIntegrable_inv_mul_positiveWordIntegral b k (hpos b List.mem_cons_self)
          (fun c hc => hpos c (List.mem_cons_of_mem _ hc)) hx
  · simpa [positivePositionKernel, toBinaryLetter, ha, binaryPositions] using
      intervalIntegrable_inv_one_sub_mul_positiveWordIntegral k hpos ⟨hx.1, hInterior ha⟩

private theorem measurable_kernel (p : ℕ → ℝ) (a : ℕ) :
    Measurable (positivePositionKernel p a) := by
  change Measurable (fun t => if a = 0 then t⁻¹ else (p a - t)⁻¹)
  split <;> fun_prop

private theorem nonneg_le_binaryKernel {p : ℕ → ℝ} {a : ℕ}
    (hp : a ≠ 0 → 1 ≤ p a) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    0 ≤ positivePositionKernel p a t ∧
      positivePositionKernel p a t ≤ positivePositionKernel binaryPositions (toBinaryLetter a) t := by
  by_cases ha : a = 0
  · simpa [positivePositionKernel, ha, toBinaryLetter] using inv_nonneg.mpr ht.1.le
  · have hb := sub_pos.mpr ht.2
    have hle := sub_le_sub_right (hp ha) t
    exact ⟨by simpa [positivePositionKernel, ha] using inv_nonneg.mpr (hb.le.trans hle),
      by simpa [positivePositionKernel, ha, toBinaryLetter, binaryPositions] using inv_anti₀ hb hle⟩

private theorem positive_outer_compare {p : ℕ → ℝ}
    (hp : ∀ a ≠ 0, 1 ≤ p a) {a : ℕ} {w : Word}
    (hw : IntegrableAtZeroWord (a :: w)) {x : ℝ} (hx : x ∈ Icc 0 1)
    (hInterior : a ≠ 0 → x < 1)
    (hword : ∀ t ∈ Ioo 0 x, 0 ≤ positivePositionIntegral p w t ∧
      positivePositionIntegral p w t ≤ positiveWordIntegral (w.map toBinaryLetter) t) :
    IntervalIntegrable (fun t => positivePositionKernel p a t * positivePositionIntegral p w t)
        volume 0 x ∧
      0 ≤ positivePositionIntegral p (a :: w) x ∧
      positivePositionIntegral p (a :: w) x ≤
        positiveWordIntegral ((a :: w).map toBinaryLetter) x := by
  let f := fun t => positivePositionKernel p a t * positivePositionIntegral p w t
  let g := fun t => positivePositionKernel binaryPositions (toBinaryLetter a) t *
    positiveWordIntegral (w.map toBinaryLetter) t
  have hg : IntervalIntegrable g volume 0 x := intervalIntegrable_binary_outer hw hx hInterior
  have hfnonneg_le (t : ℝ) (ht : t ∈ Ioo 0 x) : 0 ≤ f t ∧ f t ≤ g t := by
    obtain ⟨hkn, hkle⟩ := nonneg_le_binaryKernel (hp a) ⟨ht.1, ht.2.trans_le hx.2⟩
    obtain ⟨hwn, hwle⟩ := hword t ht
    exact ⟨mul_nonneg hkn hwn, mul_le_mul hkle hwle hwn (hkn.trans hkle)⟩
  have hf : IntervalIntegrable f volume 0 x := by
    refine hg.mono_fun' ((measurable_kernel p a).mul
      (measurable_positivePositionIntegral p w)).aestronglyMeasurable ?_
    rw [uIoc_of_le hx.1, ← restrict_Ioo_eq_restrict_Ioc]
    apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro t ht
    exact (Real.norm_of_nonneg (hfnonneg_le t ht).1).trans_le (hfnonneg_le t ht).2
  have hg_eq : positiveWordIntegral ((a :: w).map toBinaryLetter) x = ∫ t in 0..x, g t := by
    by_cases ha : a = 0 <;> simp [toBinaryLetter, ha, g, positivePositionKernel,
      positiveWordIntegral, binaryPositions]
  refine ⟨hf, ?_, ?_⟩
  · change 0 ≤ ∫ t in 0..x, f t
    rw [intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo (fun t ht => (hfnonneg_le t ht).1)
  · rw [hg_eq]
    exact intervalIntegral.integral_mono_on_of_le_Ioo hx.1 hf hg (fun t ht => (hfnonneg_le t ht).2)

private theorem positiveWord_compare {p : ℕ → ℝ} (hp : ∀ a ≠ 0, 1 ≤ p a)
    (w : Word) (hw : IntegrableAtZeroWord w) {x : ℝ} (hx : x ∈ Ico 0 1) :
    0 ≤ positivePositionIntegral p w x ∧
      positivePositionIntegral p w x ≤ positiveWordIntegral (w.map toBinaryLetter) x := by
  induction w generalizing x with
  | nil => simp [positivePositionIntegral, positiveWordIntegral]
  | cons a w ih =>
    exact (positive_outer_compare hp hw ⟨hx.1, hx.2.le⟩ (fun _ => hx.2)
      (fun t ht => ih hw.tail ⟨ht.1.le, ht.2.trans hx.2⟩)).2

theorem intervalIntegrable_positive_outer {p : ℕ → ℝ} (hp : ∀ a ≠ 0, 1 ≤ p a)
    {a : ℕ} {w : Word} (hw : IntegrableAtZeroWord (a :: w)) {x : ℝ} (hx : x ∈ Icc 0 1)
    (hend : a ≠ 0 → x < 1 ∨ 1 < p a) :
    IntervalIntegrable (fun t => positivePositionKernel p a t * positivePositionIntegral p w t)
      volume 0 x := by
  by_cases hInterior : a ≠ 0 → x < 1
  · exact (positive_outer_compare hp hw hx hInterior
      (fun t ht => positiveWord_compare hp w hw.tail ⟨ht.1.le, ht.2.trans_le hx.2⟩)).1
  push Not at hInterior
  obtain ⟨ha, hx1⟩ := hInterior
  have hpa := (hend ha).resolve_left (not_lt.mpr hx1)
  let c := (p a - 1)⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (sub_nonneg.mpr hpa.le)
  have hk (t : ℝ) (ht : t ∈ Ioo 0 x) :
      0 ≤ positivePositionKernel p a t ∧ positivePositionKernel p a t ≤ c := by
    have hle := sub_le_sub_left (ht.2.le.trans hx.2) (p a)
    have hpos := sub_pos.mpr hpa
    simpa [positivePositionKernel, ha, c] using
      And.intro (inv_nonneg.mpr (hpos.le.trans hle)) (inv_anti₀ hpos hle)
  let f := fun t => positivePositionKernel p a t * positivePositionIntegral p w t
  have hmeas : Measurable f := (measurable_kernel p a).mul (measurable_positivePositionIntegral p w)
  cases w with
  | nil =>
    refine (intervalIntegrable_const (c := c)).mono_fun' hmeas.aestronglyMeasurable ?_
    rw [uIoc_of_le hx.1, ← restrict_Ioo_eq_restrict_Ioc]
    apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro t ht
    simpa [f, positivePositionIntegral, Real.norm_of_nonneg (hk t ht).1] using (hk t ht).2
  | cons b w =>
    let g := fun t => t⁻¹ * positiveWordIntegral ((b :: w).map toBinaryLetter) t
    have hgood : IntegrableAtZeroWord (0 :: b :: w) := hw
    have hg : IntervalIntegrable g volume 0 x := by
      simpa [g, toBinaryLetter, positivePositionKernel] using
        intervalIntegrable_binary_outer hgood hx (fun h => (h rfl).elim)
    refine (hg.const_mul c).mono_fun' hmeas.aestronglyMeasurable ?_
    rw [uIoc_of_le hx.1, ← restrict_Ioo_eq_restrict_Ioc]
    apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro t ht
    obtain ⟨hkn, hkle⟩ := hk t ht
    obtain ⟨hwn, hwle⟩ := positiveWord_compare hp (b :: w) hw.tail ⟨ht.1.le, ht.2.trans_le hx.2⟩
    change ‖f t‖ ≤ c * g t
    rw [Real.norm_of_nonneg (show 0 ≤ f t from mul_nonneg hkn hwn)]
    have htinv : 1 ≤ t⁻¹ := (one_le_inv₀ ht.1).mpr (ht.2.le.trans hx.2)
    have hbin : 0 ≤ positiveWordIntegral ((b :: w).map toBinaryLetter) t := hwn.trans hwle
    exact (mul_le_mul hkle hwle hwn hc).trans (mul_le_mul_of_nonneg_left
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right htinv hbin) hc)

/-- The signed recursive integrand is integrable up to the endpoint whenever its
innermost letter is nonzero and its outermost kernel has no pole at that endpoint. -/
theorem intervalIntegrable_signedIteratedIntegral_outer {p : ℕ → ℝ} (hp0 : p 0 = 0)
    (hp : ∀ a ≠ 0, 1 ≤ p a) {a : ℕ} {w : Word} (hw : IntegrableAtZeroWord (a :: w))
    {x : ℝ} (hx : x ∈ Icc 0 1) (hend : a ≠ 0 → x < 1 ∨ 1 < p a) :
    IntervalIntegrable (fun t => (t - p a)⁻¹ * signedIteratedIntegral p w t) volume 0 x := by
  have hint := intervalIntegrable_positive_outer hp hw hx hend
  convert hint.const_mul ((-1 : ℝ) ^ nonzeroLetters (a :: w)) using 1
  funext t
  rw [signedIteratedIntegral_eq_sign_mul_positivePositionIntegral hp0]
  cases a with
  | zero =>
    simp only [hp0, sub_zero, nonzeroLetters, positivePositionKernel, if_true]
    ring
  | succ a =>
    simp only [nonzeroLetters, Nat.succ_ne_zero, if_false, positivePositionKernel, pow_succ]
    rw [show t - p (a + 1) = -(p (a + 1) - t) from by ring, inv_neg]
    ring

end ZagierMZV

end

-- SignedIntegralShuffle.lean
section

/- The shuffle product for the signed mixed iterated integrals, including the endpoint. -/

open MeasureTheory Set
open scoped Interval

namespace ZagierMZV

open ZagierConfluence

/-- The outermost letter has no pole at one. A zero letter is allowed. -/
def IntegrableAtOneWord (p : ℕ → ℝ) (w : Word) : Prop :=
  w.headD 0 = 0 ∨ 1 < p (w.headD 0)

theorem IntegrableAtZeroWord.shuffle {u v : Word} (hu : IntegrableAtZeroWord u)
    (hv : IntegrableAtZeroWord v) {w : Word} (hw : w ∈ shuffle u v) :
    IntegrableAtZeroWord w := by
  induction u generalizing v w with
  | nil =>
    simp only [integral_shuffle_nil_left, List.mem_singleton] at hw
    rwa [hw]
  | cons a u ihu =>
    induction v generalizing w with
    | nil =>
      simp only [integral_shuffle_nil_right, List.mem_singleton] at hw
      rwa [hw]
    | cons b v ihv =>
      rw [integral_shuffle_cons_cons, List.mem_append] at hw
      rcases hw with hw | hw
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
        have hg := ihu hu.tail hv hs
        cases s with
        | nil =>
          have hlen := (shuffle_perm_append hs).length_eq
          simp at hlen
        | cons c s => exact hg
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
        have hg := ihv hv.tail hs
        cases s with
        | nil =>
          have hlen := (shuffle_perm_append hs).length_eq
          simp at hlen
        | cons c s => exact hg

theorem IntegrableAtOneWord.shuffle {p : ℕ → ℝ} {u v : Word}
    (hu : IntegrableAtOneWord p u) (hv : IntegrableAtOneWord p v)
    {w : Word} (hw : w ∈ shuffle u v) : IntegrableAtOneWord p w := by
  cases u with
  | nil =>
    simp only [integral_shuffle_nil_left, List.mem_singleton] at hw
    rwa [hw]
  | cons a u =>
    cases v with
    | nil =>
      simp only [integral_shuffle_nil_right, List.mem_singleton] at hw
      rwa [hw]
    | cons b v =>
      rw [integral_shuffle_cons_cons, List.mem_append] at hw
      rcases hw with hw | hw
      · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hw
        exact hu
      · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hw
        exact hv

private theorem compactIteratedIntegral_eq_signed (p : ℕ → ℝ) (w : Word) :
    compactIteratedIntegral (fun a t => (t - p a)⁻¹) 0 w = signedIteratedIntegral p w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    funext x
    simp only [compactIteratedIntegral, signedIteratedIntegral, ih]

private theorem signedIteratedIntegral_shuffle_interior {p : ℕ → ℝ} (hp0 : p 0 = 0)
    (hp : ∀ a ≠ 0, 1 ≤ p a) (u v : Word) (hu : IntegrableAtZeroWord u)
    (hv : IntegrableAtZeroWord v) {x : ℝ} (hx : x ∈ Ico 0 1) :
    signedIteratedIntegral p u x * signedIteratedIntegral p v x =
      ((shuffle u v).map (signedIteratedIntegral p · x)).sum := by
  have hc (a : ℕ) : ContinuousOn (fun t => (t - p a)⁻¹) (Ioo 0 x) := by
    apply (continuous_id.sub continuous_const).continuousOn.inv₀
    intro t ht
    change t - p a ≠ 0
    by_cases ha : a = 0
    · simpa [ha, hp0] using ht.1.ne'
    · exact (sub_neg.mpr (ht.2.trans (hx.2.trans_le (hp a ha)))).ne
  have hi (a : ℕ) (w : Word) (hw : IntegrableAtZeroWord (a :: w)) :
      IntervalIntegrable (fun t => (t - p a)⁻¹ *
        compactIteratedIntegral (fun a t => (t - p a)⁻¹) 0 w t) volume 0 x := by
    rw [compactIteratedIntegral_eq_signed]
    exact intervalIntegrable_signedIteratedIntegral_outer hp0 hp hw ⟨hx.1, hx.2.le⟩
      (fun _ => Or.inl hx.2)
  simpa only [compactIteratedIntegral_eq_signed] using
    (iteratedIntegral_shuffle_of_integrable (valid := IntegrableAtZeroWord) hx.1 hc
      (fun _ _ hw => hw.tail) (fun _ _ h1 h2 _ h => h1.shuffle h2 h) hi u v hu hv ⟨hx.1, le_rfl⟩)

private theorem continuousOn_signedIteratedIntegral {p : ℕ → ℝ} (hp0 : p 0 = 0)
    (hp : ∀ a ≠ 0, 1 ≤ p a) (w : Word)
    (h0 : IntegrableAtZeroWord w) (h1 : IntegrableAtOneWord p w) :
    ContinuousOn (signedIteratedIntegral p w) (Icc 0 1) := by
  cases w with
  | nil => exact continuousOn_const
  | cons a w =>
    have hi := intervalIntegrable_signedIteratedIntegral_outer hp0 hp h0
      (x := 1) (by norm_num) (fun ha => Or.inr (h1.resolve_left ha))
    simpa only [uIcc_of_le zero_le_one, signedIteratedIntegral] using
      (intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc)

/-- The shuffle product at one for mixed signed iterated integrals.
The nonempty words must start away from the pole at one and end away from zero. -/
theorem signedIteratedIntegral_shuffle_one {p : ℕ → ℝ} (hp0 : p 0 = 0)
    (hp : ∀ a ≠ 0, 1 ≤ p a) (u v : Word)
    (hu0 : IntegrableAtZeroWord u) (hv0 : IntegrableAtZeroWord v)
    (hu1 : IntegrableAtOneWord p u) (hv1 : IntegrableAtOneWord p v) :
    signedIteratedIntegral p u 1 * signedIteratedIntegral p v 1 =
      ((shuffle u v).map (signedIteratedIntegral p · 1)).sum := by
  let J := signedIteratedIntegral p
  have hcont (w : Word) (h0 : IntegrableAtZeroWord w) (h1 : IntegrableAtOneWord p w) :
      ContinuousOn (J w) (Icc 0 1) := continuousOn_signedIteratedIntegral hp0 hp w h0 h1
  have hList (ws : List Word)
      (hs : ∀ w ∈ ws, IntegrableAtZeroWord w ∧ IntegrableAtOneWord p w) :
      ContinuousOn (fun t => (ws.map (J · t)).sum) (Icc 0 1) := by
    induction ws with
    | nil => exact continuousOn_const
    | cons w ws ih =>
      obtain ⟨h0, h1⟩ := hs w List.mem_cons_self
      exact (hcont w h0 h1).add (ih (fun v hv => hs v (List.mem_cons_of_mem _ hv)))
  have hInterior : EqOn (fun t => J u t * J v t)
      (fun t => ((shuffle u v).map (J · t)).sum) (Ico 0 1) :=
    fun _ ht => signedIteratedIntegral_shuffle_interior hp0 hp u v hu0 hv0 ht
  exact hInterior.of_subset_closure ((hcont u hu0 hu1).mul (hcont v hv0 hv1))
    (hList (shuffle u v) (fun _ hw => ⟨hu0.shuffle hv0 hw, hu1.shuffle hv1 hw⟩))
    Ico_subset_Icc_self (by rw [closure_Ico zero_ne_one]) (show (1 : ℝ) ∈ Icc 0 1 by norm_num)

/-- The signed endpoint product in the innermost-first order used by the word algebra. -/
theorem signedIteratedIntegral_shuffle_reverse_one {p : ℕ → ℝ} (hp0 : p 0 = 0)
    (hp : ∀ a ≠ 0, 1 ≤ p a) (u v : Word)
    (hu0 : IntegrableAtZeroWord u.reverse) (hv0 : IntegrableAtZeroWord v.reverse)
    (hu1 : IntegrableAtOneWord p u.reverse) (hv1 : IntegrableAtOneWord p v.reverse) :
    signedIteratedIntegral p u.reverse 1 * signedIteratedIntegral p v.reverse 1 =
      ((shuffle u v).map (fun w => signedIteratedIntegral p w.reverse 1)).sum := by
  rw [signedIteratedIntegral_shuffle_one hp0 hp _ _ hu0 hv0 hu1 hv1]
  exact (sum_map_shuffle_reverse (signedIteratedIntegral p · 1) u v).symm

end ZagierMZV

end

-- MZVTruncatedDerivative.lean
section

/- Differentiation with respect to a moving letter away from the singular endpoints. -/

open Filter MeasureTheory Set
open scoped Interval Topology

namespace ZagierMZV

/-- Iterated interval integral with the outermost letter first. -/
noncomputable def truncatedWordIntegral {α : Type*} (lower : ℝ) (kernel : α → ℝ → ℝ) :
    List α → ℝ → ℝ
  | [], _ => 1
  | a :: w, x => ∫ t in lower..x, kernel a t * truncatedWordIntegral lower kernel w t

/-- Integrate the product rule recursively, marking one factor at a time. -/
noncomputable def truncatedWordIntegralDeriv {α : Type*} (lower : ℝ)
    (kernel markedKernel : α → ℝ → ℝ) : List α → ℝ → ℝ
  | [], _ => 0
  | a :: w, x =>
      ∫ t in lower..x,
        markedKernel a t * truncatedWordIntegral lower kernel w t +
          kernel a t * truncatedWordIntegralDeriv lower kernel markedKernel w t

theorem continuousOn_truncatedWordIntegral {α : Type*} {lower upper : ℝ}
    (hlu : lower ≤ upper) {kernel : α → ℝ → ℝ}
    (hk : ∀ a, ContinuousOn (kernel a) (Icc lower upper)) (w : List α) :
    ContinuousOn (truncatedWordIntegral lower kernel w) (Icc lower upper) := by
  induction w with
  | nil => exact continuousOn_const
  | cons a w ih =>
      have hint : IntegrableOn (fun t => kernel a t * truncatedWordIntegral lower kernel w t)
          (uIcc lower upper) volume := by
        rw [uIcc_of_le hlu]
        exact ((hk a).mul ih).integrableOn_Icc
      simpa only [truncatedWordIntegral, uIcc_of_le hlu] using
        intervalIntegral.continuousOn_primitive_interval hint

theorem continuousOn_truncatedWordIntegralDeriv {α : Type*} {lower upper : ℝ}
    (hlu : lower ≤ upper) {kernel markedKernel : α → ℝ → ℝ}
    (hk : ∀ a, ContinuousOn (kernel a) (Icc lower upper))
    (hd : ∀ a, ContinuousOn (markedKernel a) (Icc lower upper)) (w : List α) :
    ContinuousOn (truncatedWordIntegralDeriv lower kernel markedKernel w) (Icc lower upper) := by
  induction w with
  | nil => exact continuousOn_const
  | cons a w ih =>
      have hw := continuousOn_truncatedWordIntegral hlu hk w
      have hint : IntegrableOn (fun t =>
          markedKernel a t * truncatedWordIntegral lower kernel w t +
            kernel a t * truncatedWordIntegralDeriv lower kernel markedKernel w t)
          (uIcc lower upper) volume := by
        rw [uIcc_of_le hlu]
        exact (((hd a).mul hw).add ((hk a).mul ih)).integrableOn_Icc
      simpa only [truncatedWordIntegralDeriv, uIcc_of_le hlu] using
        intervalIntegral.continuousOn_primitive_interval hint

private theorem norm_mul_le_of_bounds {x y M C : ℝ} (hM : 0 ≤ M)
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ C) : ‖x * y‖ ≤ M * C := by
  rw [norm_mul]
  exact mul_le_mul hx hy (norm_nonneg _) hM

private theorem truncatedWordIntegral_bounds {α : Type*} {lower upper M : ℝ}
    (hlu : lower ≤ upper) (hM : 0 ≤ M) {s : Set ℝ} {K D : ℝ → α → ℝ → ℝ}
    (hbound : ∀ a z, z ∈ s → ∀ t ∈ Icc lower upper, ‖K z a t‖ ≤ M ∧ ‖D z a t‖ ≤ M)
    (w : List α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ s, ∀ x ∈ Icc lower upper,
      ‖truncatedWordIntegral lower (K z) w x‖ ≤ C ∧
        ‖truncatedWordIntegralDeriv lower (K z) (D z) w x‖ ≤ C := by
  induction w with
  | nil => exact ⟨1, zero_le_one, fun z hz x hx => by simp [truncatedWordIntegral,
      truncatedWordIntegralDeriv]⟩
  | cons a w ih =>
      obtain ⟨C, hC, hCbound⟩ := ih
      have hMC := mul_nonneg hM hC
      have hMCsum := add_nonneg hMC hMC
      refine ⟨(M * C + M * C) * (upper - lower),
        mul_nonneg hMCsum (sub_nonneg.mpr hlu), ?_⟩
      intro z hz x hx
      have hdom (t : ℝ) (ht : t ∈ uIoc lower x) : t ∈ Icc lower upper := by
        rw [uIoc_of_le hx.1] at ht
        exact ⟨ht.1.le, ht.2.trans hx.2⟩
      have hlength : |x - lower| ≤ upper - lower := by
        rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
        exact sub_le_sub_right hx.2 lower
      have hlength' := mul_le_mul_of_nonneg_left hlength hMCsum
      simp only [truncatedWordIntegral, truncatedWordIntegralDeriv]
      constructor
      · refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (C := M * C + M * C) fun t ht => ?_).trans hlength'
        exact (norm_mul_le_of_bounds hM (hbound a z hz t (hdom t ht)).1
          (hCbound z hz t (hdom t ht)).1).trans (le_add_of_nonneg_right hMC)
      · refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (C := M * C + M * C) fun t ht => ?_).trans hlength'
        have hk := hbound a z hz t (hdom t ht)
        have hw := hCbound z hz t (hdom t ht)
        exact (norm_add_le _ _).trans (add_le_add
          (norm_mul_le_of_bounds hM hk.2 hw.1) (norm_mul_le_of_bounds hM hk.1 hw.2))

/-- Differentiate the nested integral on a compact interval with uniformly bounded kernels. -/
theorem hasDerivAt_truncatedWordIntegral {α : Type*} {lower upper M : ℝ}
    (hlu : lower ≤ upper) (hM : 0 ≤ M) {s : Set ℝ} (hs : IsOpen s)
    {K D : ℝ → α → ℝ → ℝ}
    (hK : ∀ z ∈ s, ∀ a, ContinuousOn (K z a) (Icc lower upper))
    (hD : ∀ z ∈ s, ∀ a, ContinuousOn (D z a) (Icc lower upper))
    (hbound : ∀ a z, z ∈ s → ∀ t ∈ Icc lower upper, ‖K z a t‖ ≤ M ∧ ‖D z a t‖ ≤ M)
    (hderiv : ∀ a z, z ∈ s → ∀ t ∈ Icc lower upper,
      HasDerivAt (fun u => K u a t) (D z a t) z)
    (w : List α) {z x : ℝ} (hz : z ∈ s) (hx : x ∈ Icc lower upper) :
    HasDerivAt (fun u => truncatedWordIntegral lower (K u) w x)
      (truncatedWordIntegralDeriv lower (K z) (D z) w x) z := by
  induction w generalizing z x with
  | nil => simpa only [truncatedWordIntegral, truncatedWordIntegralDeriv] using
      (hasDerivAt_const z (1 : ℝ))
  | cons a w ih =>
      let F (u t : ℝ) := K u a t * truncatedWordIntegral lower (K u) w t
      let F' (u t : ℝ) := D u a t * truncatedWordIntegral lower (K u) w t +
        K u a t * truncatedWordIntegralDeriv lower (K u) (D u) w t
      let μ : Measure ℝ := volume.restrict (Ioc lower x)
      have hdom : Ioc lower x ⊆ Icc lower upper :=
        fun t ht => ⟨ht.1.le, ht.2.trans hx.2⟩
      have hsub : Icc lower x ⊆ Icc lower upper := Icc_subset_Icc le_rfl hx.2
      have hFint (u : ℝ) (hu : u ∈ s) : Integrable (F u) μ := by
        have hc := (hK u hu a).mul (continuousOn_truncatedWordIntegral hlu (hK u hu) w)
        exact ((hc.mono hsub).intervalIntegrable_of_Icc (μ := volume) hx.1).1
      have hF'int : Integrable (F' z) μ := by
        have hW := continuousOn_truncatedWordIntegral hlu (hK z hz) w
        have hW' := continuousOn_truncatedWordIntegralDeriv hlu (hK z hz) (hD z hz) w
        have hc := ((hD z hz a).mul hW).add ((hK z hz a).mul hW')
        exact ((hc.mono hsub).intervalIntegrable_of_Icc (μ := volume) hx.1).1
      obtain ⟨C, hC, hCbound⟩ := truncatedWordIntegral_bounds hlu hM hbound w
      have hF'le : ∀ᵐ t ∂μ, ∀ u ∈ s, ‖F' u t‖ ≤ M * C + M * C := by
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
        intro u hu
        have hk := hbound a u hu t (hdom ht)
        have hw := hCbound u hu t (hdom ht)
        exact (norm_add_le _ _).trans (add_le_add
          (norm_mul_le_of_bounds hM hk.2 hw.1) (norm_mul_le_of_bounds hM hk.1 hw.2))
      have hFdiff : ∀ᵐ t ∂μ, ∀ u ∈ s, HasDerivAt (fun v => F v t) (F' u t) u := by
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
        intro u hu
        exact (hderiv a u hu t (hdom ht)).mul (ih hu (hdom ht))
      have hconst : Integrable (fun _ : ℝ => M * C + M * C) μ := integrable_const _
      have hns : ∀ᶠ u in 𝓝 z, u ∈ s := hs.mem_nhds hz
      change HasDerivAt (fun u => ∫ t in lower..x, F u t) (∫ t in lower..x, F' z t) z
      simp only [intervalIntegral.integral_of_le hx.1]
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hns
        (hns.mono fun u hu => (hFint u hu).aestronglyMeasurable) (hFint z hz)
        hF'int.aestronglyMeasurable hF'le hconst hFdiff).2

/-- The two fixed letters have positions zero and one, and all other labels move with `z`. -/
def movingPositions (z : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | _ + 2 => z

noncomputable def movingKernel (z : ℝ) (a : ℕ) (t : ℝ) : ℝ :=
  (t - movingPositions z a)⁻¹

noncomputable def movingKernelDeriv (z : ℝ) (a : ℕ) (t : ℝ) : ℝ :=
  if a < 2 then 0 else movingKernel z a t ^ 2

/-- The signed word integral on a truncated interval with the specified label positions. -/
noncomputable def truncatedSignedIteratedIntegral (positions : ℕ → ℝ) (lower : ℝ) :
    List ℕ → ℝ → ℝ :=
  truncatedWordIntegral lower fun a t => (t - positions a)⁻¹

private theorem min_le_norm_sub_movingPositions {lower upper z t : ℝ}
    (hz : 1 < z) (ht : t ∈ Icc lower upper) (a : ℕ) :
    min lower (1 - upper) ≤ ‖t - movingPositions z a‖ := by
  cases a with
  | zero =>
      rw [movingPositions, sub_zero, Real.norm_eq_abs]
      exact (min_le_left _ _).trans (ht.1.trans (le_abs_self _))
  | succ a =>
      cases a with
      | zero =>
          rw [movingPositions, Real.norm_eq_abs]
          exact (min_le_right _ _).trans ((sub_le_sub_left ht.2 _).trans
            (by simpa only [neg_sub] using neg_le_abs (t - 1)))
      | succ a =>
          rw [movingPositions, Real.norm_eq_abs]
          exact (min_le_right _ _).trans ((sub_le_sub hz.le ht.2).trans
            (by simpa only [neg_sub] using neg_le_abs (t - z)))

private theorem continuousOn_movingKernel {lower upper z : ℝ} (hl : 0 < lower)
    (hu : upper < 1) (hz : 1 < z) (a : ℕ) :
    ContinuousOn (movingKernel z a) (Icc lower upper) := by
  apply (continuous_id.sub continuous_const).continuousOn.inv₀
  intro t ht
  have hpos := (lt_min hl (sub_pos.mpr hu)).trans_le (min_le_norm_sub_movingPositions hz ht a)
  exact norm_pos_iff.mp hpos

private theorem continuousOn_movingKernelDeriv {lower upper z : ℝ} (hl : 0 < lower)
    (hu : upper < 1) (hz : 1 < z) (a : ℕ) :
    ContinuousOn (movingKernelDeriv z a) (Icc lower upper) := by
  change ContinuousOn (fun t => if a < 2 then 0 else movingKernel z a t ^ 2) (Icc lower upper)
  by_cases ha : a < 2
  · simpa only [if_pos ha] using
      (continuousOn_const (c := (0 : ℝ)) (s := Icc lower upper))
  · simp only [if_neg ha]
    exact (continuous_pow 2).comp_continuousOn (continuousOn_movingKernel hl hu hz a)

private theorem norm_movingKernel_pair_le {lower upper z t : ℝ} (hl : 0 < lower)
    (hu : upper < 1) (hz : 1 < z) (ht : t ∈ Icc lower upper) (a : ℕ) :
    let R := (min lower (1 - upper))⁻¹
    ‖movingKernel z a t‖ ≤ R + R ^ 2 ∧ ‖movingKernelDeriv z a t‖ ≤ R + R ^ 2 := by
  let δ := min lower (1 - upper)
  have hδ : 0 < δ := lt_min hl (sub_pos.mpr hu)
  have hinv : ‖movingKernel z a t‖ ≤ δ⁻¹ := by
    rw [movingKernel, norm_inv]
    exact inv_anti₀ hδ (min_le_norm_sub_movingPositions hz ht a)
  have hR := inv_nonneg.mpr hδ.le
  refine ⟨hinv.trans (le_add_of_nonneg_right (sq_nonneg _)), ?_⟩
  unfold movingKernelDeriv
  split
  · simpa only [norm_zero] using add_nonneg hR (sq_nonneg _)
  · rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hinv 2).trans (le_add_of_nonneg_left hR)

theorem hasDerivAt_movingKernel {t z : ℝ} (htz : t < z) (a : ℕ) :
    HasDerivAt (fun u => movingKernel u a t) (movingKernelDeriv z a t) z := by
  cases a with
  | zero =>
      simpa [movingKernel, movingPositions, movingKernelDeriv] using (hasDerivAt_const z t⁻¹)
  | succ a =>
      cases a with
      | zero =>
          simpa [movingKernel, movingPositions, movingKernelDeriv] using
            (hasDerivAt_const z (t - 1)⁻¹)
      | succ a =>
          have hsub := (hasDerivAt_id' z).const_sub t
          have h := (hasDerivAt_inv (sub_ne_zero.mpr htz.ne)).comp z hsub
          simpa [Function.comp_def, movingKernel, movingPositions, movingKernelDeriv, inv_pow] using h

/-- Each moving letter contributes an integral with that kernel squared. -/
theorem hasDerivAt_truncatedSignedIteratedIntegral {lower x z : ℝ}
    (hl : 0 < lower) (hlx : lower ≤ x) (hx : x < 1) (hz : 1 < z) (w : List ℕ) :
    HasDerivAt (fun u => truncatedSignedIteratedIntegral (movingPositions u) lower w x)
      (truncatedWordIntegralDeriv lower (movingKernel z) (movingKernelDeriv z) w x) z := by
  let R := (min lower (1 - x))⁻¹
  have hR : 0 ≤ R := inv_nonneg.mpr (lt_min hl (sub_pos.mpr hx)).le
  exact hasDerivAt_truncatedWordIntegral hlx (add_nonneg hR (sq_nonneg _))
    isOpen_Ioi (fun u hu a => continuousOn_movingKernel hl hx hu a)
    (fun u hu a => continuousOn_movingKernelDeriv hl hx hu a)
    (fun a u hu t ht => norm_movingKernel_pair_le hl hx hu ht a)
    (fun a u hu t ht => hasDerivAt_movingKernel (ht.2.trans_lt (hx.trans hu)) a)
    w hz ⟨hlx, le_rfl⟩

end ZagierMZV

end

-- MZVTruncatedIntegrationByParts.lean
section

/- The outermost contribution to the moving-letter derivative on a truncated interval. -/

open MeasureTheory Set
open scoped Topology Interval

namespace ZagierMZV

/-- Upper-endpoint derivative of an iterated integral, exposing its outermost kernel. -/
noncomputable def truncatedWordIntegralUpperDeriv {α : Type*} (lower : ℝ)
    (kernel : α → ℝ → ℝ) : List α → ℝ → ℝ
  | [], _ => 0
  | a :: w, t => kernel a t * truncatedWordIntegral lower kernel w t

theorem continuousOn_truncatedWordIntegralUpperDeriv {α : Type*} {lower upper : ℝ}
    (hlu : lower ≤ upper) {kernel : α → ℝ → ℝ}
    (hk : ∀ a, ContinuousOn (kernel a) (Icc lower upper)) (w : List α) :
    ContinuousOn (truncatedWordIntegralUpperDeriv lower kernel w) (Icc lower upper) := by
  cases w with
  | nil => exact continuousOn_const
  | cons a w =>
      exact (hk a).mul (continuousOn_truncatedWordIntegral hlu hk w)

theorem hasDerivAt_truncatedWordIntegral_upper {α : Type*} {lower upper t : ℝ}
    {kernel : α → ℝ → ℝ} (hk : ∀ a, ContinuousOn (kernel a) (Icc lower upper))
    (w : List α) (ht : t ∈ Ioo lower upper) :
    HasDerivAt (truncatedWordIntegral lower kernel w)
      (truncatedWordIntegralUpperDeriv lower kernel w t) t := by
  cases w with
  | nil => exact hasDerivAt_const t (1 : ℝ)
  | cons a w =>
      have hc := (hk a).mul (continuousOn_truncatedWordIntegral (ht.1.trans ht.2).le hk w)
      have hi := (hc.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc
        (μ := volume) ht.1.le
      have hm := ContinuousOn.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo
        (hc.mono Ioo_subset_Icc_self) t ht
      exact intervalIntegral.integral_hasDerivAt_right hi hm
        ((hc t (Ioo_subset_Icc_self ht)).continuousAt (Icc_mem_nhds ht.1 ht.2))

private theorem continuousOn_inv_sub_of_notMem {lower x p : ℝ} (hp : p ∉ Icc lower x) :
    ContinuousOn (fun t => (t - p)⁻¹) (Icc lower x) := by
  have hc : Continuous (fun t : ℝ => t - p) := continuous_id.sub continuous_const
  exact hc.continuousOn.inv₀ (fun t ht => sub_ne_zero.mpr (fun h => hp (h ▸ ht)))

private theorem hasDerivAt_neg_inv_sub {t p : ℝ} (ht : t ≠ p) :
    HasDerivAt (fun u => -((u - p)⁻¹)) ((t - p)⁻¹ ^ 2) t := by
  have hsub := (hasDerivAt_id' t).sub_const p
  have h := (hasDerivAt_inv (sub_ne_zero.mpr ht)).comp t hsub
  simpa only [Function.comp_def, mul_one, zero_sub, neg_neg, inv_pow] using h.const_sub (0 : ℝ)

/-- A square of an outer kernel gives a signed boundary term and one endpoint derivative. -/
theorem integral_square_kernel_mul_truncatedWordIntegral {α : Type*} {lower x p : ℝ}
    (hlx : lower ≤ x) (hp : p ∉ Icc lower x)
    {kernel : α → ℝ → ℝ} (hk : ∀ a, ContinuousOn (kernel a) (Icc lower x)) (w : List α) :
    (∫ t in lower..x, (t - p)⁻¹ ^ 2 * truncatedWordIntegral lower kernel w t) =
      (lower - p)⁻¹ * truncatedWordIntegral lower kernel w lower -
        (x - p)⁻¹ * truncatedWordIntegral lower kernel w x +
          ∫ t in lower..x, (t - p)⁻¹ * truncatedWordIntegralUpperDeriv lower kernel w t := by
  let K (t : ℝ) := (t - p)⁻¹
  let W := truncatedWordIntegral lower kernel w
  let G := truncatedWordIntegralUpperDeriv lower kernel w
  have hK : ContinuousOn K (Icc lower x) := continuousOn_inv_sub_of_notMem hp
  have hW : ContinuousOn W (uIcc lower x) := by
    rw [uIcc_of_le hlx]
    exact continuousOn_truncatedWordIntegral hlx hk w
  have hnegK : ContinuousOn (fun t => -(K t)) (uIcc lower x) := by
    rw [uIcc_of_le hlx]
    exact hK.neg
  have hG := (continuousOn_truncatedWordIntegralUpperDeriv hlx hk w).intervalIntegrable_of_Icc
    (μ := volume) hlx
  have hKSq := ((continuous_pow 2).comp_continuousOn hK).intervalIntegrable_of_Icc
    (μ := volume) hlx
  have hWd (t : ℝ) (ht : t ∈ Ioo (min lower x) (max lower x)) : HasDerivAt W (G t) t := by
    rw [min_eq_left hlx, max_eq_right hlx] at ht
    exact hasDerivAt_truncatedWordIntegral_upper hk w ht
  have hKd (t : ℝ) (ht : t ∈ Ioo (min lower x) (max lower x)) :
      HasDerivAt (fun u => -(K u)) (K t ^ 2) t := by
    rw [min_eq_left hlx, max_eq_right hlx] at ht
    exact hasDerivAt_neg_inv_sub (fun heq => hp (heq ▸ Ioo_subset_Icc_self ht))
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hW hnegK hWd hKd hG hKSq
  simp only [mul_neg, intervalIntegral.integral_neg, sub_neg_eq_add] at hparts
  change (∫ t in lower..x, K t ^ 2 * W t) =
    K lower * W lower - K x * W x + ∫ t in lower..x, K t * G t
  simp only [mul_comm] at hparts ⊢
  linarith only [hparts]

/-- Fixed letters have velocity zero and the moving labels have velocity one. -/
noncomputable def movingSlope (a : ℕ) : ℝ := if a < 2 then 0 else 1

theorem movingKernelDeriv_eq_mul_square (z : ℝ) (a : ℕ) (t : ℝ) :
    movingKernelDeriv z a t = movingSlope a * movingKernel z a t ^ 2 := by
  by_cases ha : a < 2 <;> simp [movingKernelDeriv, movingSlope, ha]

private theorem movingPositions_notMem {lower x z : ℝ} (hl : 0 < lower)
    (hx : x < 1) (hz : 1 < z) (a : ℕ) : movingPositions z a ∉ Icc lower x := by
  intro h
  cases a with
  | zero => exact (not_le_of_gt hl) h.1
  | succ a =>
      cases a with
      | zero => exact (not_le_of_gt hx) h.2
      | succ a => exact (not_le_of_gt (hx.trans hz)) h.2

private theorem continuousOn_movingKernel_from_positions {lower x z : ℝ} (hl : 0 < lower)
    (hx : x < 1) (hz : 1 < z) (a : ℕ) : ContinuousOn (movingKernel z a) (Icc lower x) :=
  continuousOn_inv_sub_of_notMem (movingPositions_notMem hl hx hz a)

/-- Integrate the marked outermost factor by parts and keep the inner derivative recursive. -/
theorem truncatedWordIntegralDeriv_cons_ibp {lower x z : ℝ}
    (hl : 0 < lower) (hlx : lower ≤ x) (hx : x < 1) (hz : 1 < z) (a : ℕ) (w : List ℕ) :
    truncatedWordIntegralDeriv lower (movingKernel z) (movingKernelDeriv z) (a :: w) x =
      movingSlope a *
          (movingKernel z a lower * truncatedWordIntegral lower (movingKernel z) w lower -
            movingKernel z a x * truncatedWordIntegral lower (movingKernel z) w x) +
        ∫ t in lower..x,
          movingSlope a * movingKernel z a t *
              truncatedWordIntegralUpperDeriv lower (movingKernel z) w t +
            movingKernel z a t *
              truncatedWordIntegralDeriv lower (movingKernel z) (movingKernelDeriv z) w t := by
  let K := movingKernel z
  let D := movingKernelDeriv z
  let W := truncatedWordIntegral lower K w
  let P := truncatedWordIntegralDeriv lower K D w
  let G := truncatedWordIntegralUpperDeriv lower K w
  let c := movingSlope a
  have hK : ∀ a, ContinuousOn (K a) (Icc lower x) :=
    continuousOn_movingKernel_from_positions hl hx hz
  have hD (a : ℕ) : ContinuousOn (D a) (Icc lower x) := by
    change ContinuousOn (movingKernelDeriv z a) (Icc lower x)
    simp only [funext (movingKernelDeriv_eq_mul_square z a)]
    exact ((continuous_pow 2).comp_continuousOn (hK a)).const_mul (movingSlope a)
  have hW : ContinuousOn W (Icc lower x) := continuousOn_truncatedWordIntegral hlx hK w
  have hP : ContinuousOn P (Icc lower x) :=
    continuousOn_truncatedWordIntegralDeriv hlx hK hD w
  have hG : ContinuousOn G (Icc lower x) := continuousOn_truncatedWordIntegralUpperDeriv hlx hK w
  have hMark : IntervalIntegrable (fun t => D a t * W t) volume lower x :=
    ((hD a).mul hW).intervalIntegrable_of_Icc hlx
  have hInner : IntervalIntegrable (fun t => K a t * P t) volume lower x :=
    ((hK a).mul hP).intervalIntegrable_of_Icc hlx
  have hPair : IntervalIntegrable (fun t => c * K a t * G t) volume lower x :=
    (((hK a).const_mul c).mul hG).intervalIntegrable_of_Icc hlx
  have hparts : (∫ t in lower..x, K a t ^ 2 * W t) =
      K a lower * W lower - K a x * W x + ∫ t in lower..x, K a t * G t :=
    integral_square_kernel_mul_truncatedWordIntegral hlx (movingPositions_notMem hl hx hz a) hK w
  have hMarkEq (t : ℝ) : D a t * W t = c * (K a t ^ 2 * W t) := by
    change movingKernelDeriv z a t * W t = _
    rw [movingKernelDeriv_eq_mul_square, mul_assoc]
  change (∫ t in lower..x, D a t * W t + K a t * P t) =
      c * (K a lower * W lower - K a x * W x) +
        ∫ t in lower..x, c * K a t * G t + K a t * P t
  rw [intervalIntegral.integral_add hMark hInner, intervalIntegral.integral_add hPair hInner]
  simp only [hMarkEq, mul_assoc, intervalIntegral.integral_const_mul, hparts]
  ring

/-- The first integration by parts exposes the product of the two neighboring kernels. -/
theorem truncatedWordIntegralDeriv_cons_cons_ibp {lower x z : ℝ}
    (hl : 0 < lower) (hlx : lower ≤ x) (hx : x < 1) (hz : 1 < z) (a b : ℕ) (w : List ℕ) :
    truncatedWordIntegralDeriv lower (movingKernel z) (movingKernelDeriv z) (a :: b :: w) x =
      movingSlope a *
          (movingKernel z a lower * truncatedWordIntegral lower (movingKernel z) (b :: w) lower -
            movingKernel z a x * truncatedWordIntegral lower (movingKernel z) (b :: w) x) +
        ∫ t in lower..x,
          movingSlope a * (movingKernel z a t * movingKernel z b t) *
              truncatedWordIntegral lower (movingKernel z) w t +
            movingKernel z a t *
              truncatedWordIntegralDeriv lower (movingKernel z) (movingKernelDeriv z) (b :: w) t := by
  simpa only [truncatedWordIntegralUpperDeriv, mul_assoc] using
    truncatedWordIntegralDeriv_cons_ibp hl hlx hx hz a (b :: w)

/-- After adding the upper boundary, a one-letter derivative is its lower boundary. -/
theorem truncatedWordIntegralDeriv_singleton_add_upper {lower x z : ℝ}
    (hl : 0 < lower) (hlx : lower ≤ x) (hx : x < 1) (hz : 1 < z) (a : ℕ) :
    truncatedWordIntegralDeriv lower (movingKernel z) (movingKernelDeriv z) [a] x +
        movingSlope a * movingKernel z a x =
      movingSlope a * movingKernel z a lower := by
  rw [truncatedWordIntegralDeriv_cons_ibp hl hlx hx hz a ([] : List ℕ)]
  simp only [truncatedWordIntegral, truncatedWordIntegralUpperDeriv, truncatedWordIntegralDeriv,
    mul_one, mul_zero, add_zero, intervalIntegral.integral_zero]
  ring

/-- Adding the upper boundary at each step combines the two adjacent contributions. -/
theorem truncatedWordIntegralDeriv_cons_cons_add_upper {lower x z : ℝ}
    (hl : 0 < lower) (hlx : lower ≤ x) (hx : x < 1) (hz : 1 < z) (a b : ℕ) (w : List ℕ) :
    truncatedWordIntegralDeriv lower (movingKernel z) (movingKernelDeriv z) (a :: b :: w) x +
        movingSlope a * movingKernel z a x *
          truncatedWordIntegral lower (movingKernel z) (b :: w) x =
      ∫ t in lower..x,
        (movingSlope a - movingSlope b) * (movingKernel z a t * movingKernel z b t) *
            truncatedWordIntegral lower (movingKernel z) w t +
          movingKernel z a t *
            (truncatedWordIntegralDeriv lower (movingKernel z) (movingKernelDeriv z) (b :: w) t +
              movingSlope b * movingKernel z b t * truncatedWordIntegral lower (movingKernel z) w t) := by
  calc
    _ = ∫ t in lower..x,
        movingSlope a * (movingKernel z a t * movingKernel z b t) *
            truncatedWordIntegral lower (movingKernel z) w t +
          movingKernel z a t *
            truncatedWordIntegralDeriv lower (movingKernel z) (movingKernelDeriv z) (b :: w) t := by
      rw [truncatedWordIntegralDeriv_cons_cons_ibp hl hlx hx hz a b w]
      have hLower : truncatedWordIntegral lower (movingKernel z) (b :: w) lower = 0 := by
        simp only [truncatedWordIntegral, intervalIntegral.integral_same]
      rw [hLower]
      ring
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t _
      ring

/-- Partial fractions for two adjacent letters with distinct positions. -/
theorem reciprocalKernel_mul_eq_sub_div {t p q : ℝ} (hp : t ≠ p) (hq : t ≠ q) (hpq : p ≠ q) :
    (t - p)⁻¹ * (t - q)⁻¹ = ((t - p)⁻¹ - (t - q)⁻¹) / (p - q) := by
  field_simp [sub_ne_zero.mpr hp, sub_ne_zero.mpr hq, sub_ne_zero.mpr hpq]
  ring

theorem movingSlope_eq_of_positions_eq {z : ℝ} (hz : 1 < z) {a b : ℕ}
    (hab : movingPositions z a = movingPositions z b) : movingSlope a = movingSlope b := by
  have hPos (a : ℕ) : movingPositions z a ≤ 1 ↔ a < 2 := by
    cases a with
    | zero => norm_num [movingPositions]
    | succ a =>
        cases a with
        | zero => norm_num [movingPositions]
        | succ a => simp [movingPositions, not_le.mpr hz]
  simp only [movingSlope, ← hPos a, ← hPos b, hab]

/-- At a shared position the difference of velocities makes the adjacent terms cancel. -/
theorem movingKernel_pair_cancels_of_positions_eq {z t : ℝ} (hz : 1 < z) {a b : ℕ}
    (hab : movingPositions z a = movingPositions z b) :
    (movingSlope a - movingSlope b) * (movingKernel z a t * movingKernel z b t) = 0 := by
  rw [movingSlope_eq_of_positions_eq hz hab, sub_self, zero_mul]

/-- The combined neighboring term reduces to a difference of single kernels. -/
theorem movingKernel_pair_eq_partial_fraction {z t : ℝ} (hz : 1 < z) (a b : ℕ)
    (ha : t ≠ movingPositions z a) (hb : t ≠ movingPositions z b) :
    (movingSlope a - movingSlope b) * (movingKernel z a t * movingKernel z b t) =
      ((movingSlope a - movingSlope b) / (movingPositions z a - movingPositions z b)) *
        (movingKernel z a t - movingKernel z b t) := by
  by_cases hab : movingPositions z a = movingPositions z b
  · rw [movingKernel_pair_cancels_of_positions_eq hz hab, movingSlope_eq_of_positions_eq hz hab]
    simp
  · unfold movingKernel
    rw [reciprocalKernel_mul_eq_sub_div ha hb hab]
    simp only [div_eq_mul_inv]
    ring

end ZagierMZV

end

-- MZVTruncatedDeletion.lean
section

/- Finite deletion expansion for the parameter derivative on a truncated interval. -/

open MeasureTheory Set
open scoped Interval

namespace ZagierMZV

/-- Evaluate a finite real linear combination of integral words. -/
noncomputable def evalTruncatedWordCombination {α : Type*} (lower : ℝ) (kernel : α → ℝ → ℝ) :
    List (ℝ × List α) → ℝ → ℝ
  | [], _ => 0
  | (c, w) :: terms, x =>
      c * truncatedWordIntegral lower kernel w x + evalTruncatedWordCombination lower kernel terms x

private theorem continuousOn_evalTruncatedWordCombination {α : Type*} {lower x : ℝ}
    (hlx : lower ≤ x) {kernel : α → ℝ → ℝ}
    (hk : ∀ a, ContinuousOn (kernel a) (Icc lower x)) (terms : List (ℝ × List α)) :
    ContinuousOn (evalTruncatedWordCombination lower kernel terms) (Icc lower x) := by
  induction terms with
  | nil => exact continuousOn_const
  | cons term terms ih =>
      rcases term with ⟨c, w⟩
      exact ((continuousOn_truncatedWordIntegral hlx hk w).const_mul c).add ih

private theorem integral_kernel_mul_evalTruncatedWordCombination {α : Type*} {lower x : ℝ}
    (hlx : lower ≤ x) {kernel : α → ℝ → ℝ}
    (hk : ∀ a, ContinuousOn (kernel a) (Icc lower x)) (a : α) (terms : List (ℝ × List α)) :
    (∫ t in lower..x, kernel a t * evalTruncatedWordCombination lower kernel terms t) =
      evalTruncatedWordCombination lower kernel (terms.map fun term => (term.1, a :: term.2)) x := by
  induction terms with
  | nil => simp only [evalTruncatedWordCombination, List.map_nil, mul_zero, intervalIntegral.integral_zero]
  | cons term terms ih =>
      rcases term with ⟨c, w⟩
      have hWord : IntervalIntegrable (fun t => c * (kernel a t * truncatedWordIntegral lower kernel w t))
          volume lower x := by
        have hc := ((hk a).mul (continuousOn_truncatedWordIntegral hlx hk w)).const_mul c
        exact hc.intervalIntegrable_of_Icc hlx
      have hRest : IntervalIntegrable (fun t => kernel a t * evalTruncatedWordCombination lower kernel terms t)
          volume lower x :=
        ((hk a).mul (continuousOn_evalTruncatedWordCombination hlx hk terms)).intervalIntegrable_of_Icc hlx
      calc
        _ = ∫ t in lower..x,
            c * (kernel a t * truncatedWordIntegral lower kernel w t) +
              kernel a t * evalTruncatedWordCombination lower kernel terms t := by
          apply intervalIntegral.integral_congr
          intro t _
          simp only [evalTruncatedWordCombination]
          ring
        _ = _ := by
          rw [intervalIntegral.integral_add hWord hRest, intervalIntegral.integral_const_mul, ih]
          rfl

/-- The coefficient shared by the two deletions at an edge. -/
noncomputable def movingEdgeCoefficient (z : ℝ) (a b : ℕ) : ℝ :=
  (movingSlope a - movingSlope b) / (movingPositions z a - movingPositions z b)

/-- The lower boundary and the adjacent deletions for a word with the outermost letter first. -/
noncomputable def truncatedDeletionCombination (lower z : ℝ) : List ℕ → List (ℝ × List ℕ)
  | [] => []
  | [a] => [(movingSlope a * movingKernel z a lower, [])]
  | a :: b :: w =>
      let c := movingEdgeCoefficient z a b
      (c, a :: w) :: (-c, b :: w) ::
        (truncatedDeletionCombination lower z (b :: w)).map (fun term => (term.1, a :: term.2))

/-- The upper-boundary term with positive sign, to be subtracted in the derivative. -/
noncomputable def truncatedWordUpperBoundary (lower z : ℝ) : List ℕ → ℝ → ℝ
  | [], _ => 0
  | a :: w, x => movingSlope a * movingKernel z a x * truncatedWordIntegral lower (movingKernel z) w x

private theorem movingPosition_ne_on_truncation {t z : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1) (hz : 1 < z) (a : ℕ) : t ≠ movingPositions z a := by
  cases a with
  | zero => exact ht0.ne'
  | succ a =>
      cases a with
      | zero => exact ht1.ne
      | succ a => exact (ht1.trans hz).ne

/-- The derivative plus its upper boundary equals the finite lower-boundary and edge sum. -/
theorem truncatedWordIntegralDeriv_add_upper_eq_deletionCombination {lower x z : ℝ}
    (hl : 0 < lower) (hlx : lower ≤ x) (hx : x < 1) (hz : 1 < z) (w : List ℕ) :
    truncatedWordIntegralDeriv lower (movingKernel z) (movingKernelDeriv z) w x +
        truncatedWordUpperBoundary lower z w x =
      evalTruncatedWordCombination lower (movingKernel z) (truncatedDeletionCombination lower z w) x := by
  induction w generalizing x with
  | nil => simp only [truncatedWordIntegralDeriv, truncatedWordUpperBoundary,
      truncatedDeletionCombination, evalTruncatedWordCombination, add_zero]
  | cons a tail ih =>
      cases tail with
      | nil =>
          simpa only [truncatedWordUpperBoundary, truncatedDeletionCombination, evalTruncatedWordCombination,
            truncatedWordIntegral, mul_one, add_zero] using
            truncatedWordIntegralDeriv_singleton_add_upper hl hlx hx hz a
      | cons b w =>
          let K := movingKernel z
          let D := movingKernelDeriv z
          let W := truncatedWordIntegral lower K w
          let c := movingEdgeCoefficient z a b
          let terms := truncatedDeletionCombination lower z (b :: w)
          let P := evalTruncatedWordCombination lower K terms
          have hne (j : ℕ) (t : ℝ) (ht : t ∈ Icc lower x) : t ≠ movingPositions z j :=
            movingPosition_ne_on_truncation (hl.trans_le ht.1) (ht.2.trans_lt hx) hz j
          have hK (j : ℕ) : ContinuousOn (K j) (Icc lower x) := by
            have hc : Continuous (fun t : ℝ => t - movingPositions z j) := continuous_id.sub continuous_const
            exact hc.continuousOn.inv₀ (fun t ht => sub_ne_zero.mpr (hne j t ht))
          have hW := continuousOn_truncatedWordIntegral hlx hK w
          have hA : IntervalIntegrable (fun t => c * (K a t * W t)) volume lower x :=
            (((hK a).mul hW).const_mul c).intervalIntegrable_of_Icc hlx
          have hB : IntervalIntegrable (fun t => -c * (K b t * W t)) volume lower x :=
            (((hK b).mul hW).const_mul (-c)).intervalIntegrable_of_Icc hlx
          have hP : IntervalIntegrable (fun t => K a t * P t) volume lower x :=
            ((hK a).mul (continuousOn_evalTruncatedWordCombination hlx hK terms)).intervalIntegrable_of_Icc hlx
          calc
            _ = ∫ t in lower..x,
                (movingSlope a - movingSlope b) * (K a t * K b t) * W t +
                  K a t * (truncatedWordIntegralDeriv lower K D (b :: w) t +
                    truncatedWordUpperBoundary lower z (b :: w) t) :=
              truncatedWordIntegralDeriv_cons_cons_add_upper hl hlx hx hz a b w
            _ = ∫ t in lower..x, c * (K a t * W t) + -c * (K b t * W t) + K a t * P t := by
              apply intervalIntegral.integral_congr
              intro t ht
              rw [uIcc_of_le hlx] at ht
              change (movingSlope a - movingSlope b) * (movingKernel z a t * movingKernel z b t) * W t +
                  K a t * (truncatedWordIntegralDeriv lower (movingKernel z) (movingKernelDeriv z)
                    (b :: w) t + truncatedWordUpperBoundary lower z (b :: w) t) = _
              rw [ih ht.1 (ht.2.trans_lt hx),
                movingKernel_pair_eq_partial_fraction hz a b (hne a t ht) (hne b t ht)]
              change c * (K a t - K b t) * W t + K a t * P t = _
              ring
            _ = _ := by
              rw [intervalIntegral.integral_add (hA.add hB) hP, intervalIntegral.integral_add hA hB,
                intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
              change (c * truncatedWordIntegral lower K (a :: w) x +
                  -c * truncatedWordIntegral lower K (b :: w) x) +
                  (∫ t in lower..x, K a t * evalTruncatedWordCombination lower K terms t) = _
              rw [integral_kernel_mul_evalTruncatedWordCombination hlx hK a terms]
              exact add_assoc _ _ _

/-- Closed deletion formula for the parameter derivative of the signed truncated word integral. -/
theorem hasDerivAt_truncatedSignedIteratedIntegral_eq_deletionCombination {lower x z : ℝ}
    (hl : 0 < lower) (hlx : lower ≤ x) (hx : x < 1) (hz : 1 < z) (w : List ℕ) :
    HasDerivAt (fun u => truncatedSignedIteratedIntegral (movingPositions u) lower w x)
      (evalTruncatedWordCombination lower (movingKernel z) (truncatedDeletionCombination lower z w) x -
        truncatedWordUpperBoundary lower z w x) z := by
  rw [← truncatedWordIntegralDeriv_add_upper_eq_deletionCombination hl hlx hx hz w,
    add_sub_cancel_right]
  exact hasDerivAt_truncatedSignedIteratedIntegral hl hlx hx hz w

end ZagierMZV

end

-- TruncatedStandardDeletionPart.lean
section

namespace ZagierConfluence

open ZagierMZV

private def deletionWithEndpoints (p : ℕ → ℕ → ℝ) (right left : ℕ) :
    Word → (Word → ℝ) → ℝ
  | [], _ => 0
  | a :: w, f => (p a (w.headD right) - p left a) * f w +
      deletionWithEndpoints p right a w (fun v => f (a :: v))

private theorem deletionWithEndpoints_snoc (p : ℕ → ℕ → ℝ) (right left a : ℕ)
    (w : Word) (f : Word → ℝ) :
    deletionWithEndpoints p right left (w ++ [a]) f =
      deletionWithEndpoints p a left w (fun v => f (v ++ [a])) +
        (p a right - p (w.getLastD left) a) * f w := by
  induction w generalizing left f with
  | nil => simp [deletionWithEndpoints]
  | cons b w ih =>
    simp only [List.cons_append, deletionWithEndpoints, ih]
    cases w <;> simp [List.getLastD] <;> ring

private theorem getLastD_reverse_eq_headD (w : Word) (d : ℕ) :
    w.reverse.getLastD d = w.headD d := by
  rw [List.getLastD_eq_getLast?, List.getLast?_reverse]
  cases w <;> rfl

private theorem deletionWithEndpoints_reverse (p : ℕ → ℕ → ℝ)
    (hp : ∀ a b, p a b = p b a) (right left : ℕ) (w : Word) (f : Word → ℝ) :
    deletionWithEndpoints p right left w.reverse (fun v => f v.reverse) =
      -deletionWithEndpoints p left right w f := by
  induction w generalizing right left f with
  | nil => simp [deletionWithEndpoints]
  | cons a w ih =>
    rw [List.reverse_cons, deletionWithEndpoints_snoc]
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.reverse_reverse, getLastD_reverse_eq_headD]
    rw [ih a left (fun u => f (a :: u)), deletionWithEndpoints, hp a right,
      hp (w.headD left) a]
    ring

private theorem deletionWithEndpoints_eq (p : ℕ → ℕ → ℝ) (left : ℕ) (w : Word)
    (f : Word → ℝ) : deletionWithEndpoints p 1 left w f = deletionEval p left w f := by
  induction w generalizing left f with
  | nil => rfl
  | cons a w ih => simp [deletionWithEndpoints, deletionEval, ih]

private theorem deletionWithEndpoints_add_mul (p q : ℕ → ℕ → ℝ) (s t : ℝ)
    (right left : ℕ) (w : Word) (f : Word → ℝ) :
    deletionWithEndpoints (fun a b => s * p a b + t * q a b) right left w f =
      s * deletionWithEndpoints p right left w f + t * deletionWithEndpoints q right left w f := by
  induction w generalizing left f with
  | nil => simp [deletionWithEndpoints]
  | cons a w ih => simp only [deletionWithEndpoints, ih]; ring

private theorem movingEdgeCoefficient_symm (z : ℝ) (a b : ℕ) :
    movingEdgeCoefficient z a b = movingEdgeCoefficient z b a := by
  unfold movingEdgeCoefficient
  rw [← neg_sub (movingSlope b) (movingSlope a),
      ← neg_sub (movingPositions z b) (movingPositions z a), neg_div_neg_eq]

private noncomputable def standardEdgeWeight (z : ℝ) (a b : ℕ) : ℝ :=
  z⁻¹ * (edge 2 0 a b : ℝ) + (z - 1)⁻¹ * (edge 2 1 a b : ℝ)

private theorem movingEdgeCoefficient_eq_standard (z : ℝ) (a b : ℕ)
    (ha : a ≤ 2) (hb : b ≤ 2) :
    movingEdgeCoefficient z a b = standardEdgeWeight z a b := by
  have h : (1 : ℝ) - z = -(z - 1) := by ring
  interval_cases a <;> interval_cases b <;>
    norm_num [movingEdgeCoefficient, standardEdgeWeight, movingPositions, movingSlope, edge]
  rw [h, div_eq_mul_inv, inv_neg]
  ring

private theorem deletionWithEndpoints_congr (p q : ℕ → ℕ → ℝ) (right left : ℕ)
    (w : Word) (f : Word → ℝ) (hp : ∀ a ∈ left :: right :: w, ∀ b ∈ left :: right :: w,
      p a b = q a b) :
    deletionWithEndpoints p right left w f = deletionWithEndpoints q right left w f := by
  induction w generalizing left f with
  | nil => rfl
  | cons a w ih =>
    have ha : a ∈ left :: right :: a :: w := by simp
    have hh : w.headD right ∈ left :: right :: a :: w := by cases w <;> simp
    simp only [deletionWithEndpoints, hp a ha _ hh, hp left List.mem_cons_self a ha]
    congr 1
    exact ih a _ fun x hx y hy => hp x (by simpa [or_comm, or_left_comm, or_assoc] using
      (show x ∈ a :: right :: w ∨ x = left from Or.inl hx)) y (by
        simpa [or_comm, or_left_comm, or_assoc] using
          (show y ∈ a :: right :: w ∨ y = left from Or.inl hy))

private theorem deletionWithEndpoints_moving_reverse (z : ℝ) (w : Word)
    (hw : ∀ a ∈ w, a ≤ 2) (f : Word → ℝ) :
    -deletionWithEndpoints (movingEdgeCoefficient z) 0 1 w.reverse (fun v => f v.reverse) =
      z⁻¹ * weightedWordEval f (deleteLetter 2 0 0 w) +
        (z - 1)⁻¹ * weightedWordEval f (deleteLetter 2 1 0 w) := by
  rw [deletionWithEndpoints_reverse _ (movingEdgeCoefficient_symm z), neg_neg,
    deletionWithEndpoints_congr _ (standardEdgeWeight z)]
  · unfold standardEdgeWeight
    rw [deletionWithEndpoints_add_mul, deletionWithEndpoints_eq, deletionWithEndpoints_eq,
      weightedWordEval_deleteLetter, weightedWordEval_deleteLetter]
  · intro a ha b hb
    apply movingEdgeCoefficient_eq_standard
    · simp only [List.mem_cons] at ha
      rcases ha with rfl | rfl | ha <;> first | decide | exact hw _ ha
    · simp only [List.mem_cons] at hb
      rcases hb with rfl | rfl | hb <;> first | decide | exact hw _ hb

private def realCombinationEval (f : Word → ℝ) : List (ℝ × Word) → ℝ
  | [] => 0
  | (c, w) :: terms => c * f w + realCombinationEval f terms

private theorem realCombinationEval_prefix (f : Word → ℝ) (a : ℕ)
    (terms : List (ℝ × Word)) :
    realCombinationEval f (terms.map (fun t => (t.1, a :: t.2))) =
      realCombinationEval (fun w => f (a :: w)) terms := by
  induction terms with
  | nil => rfl
  | cons t terms ih => rcases t with ⟨c, w⟩; simp [realCombinationEval, ih]

private theorem realCombinationEval_eq_truncated (lower z x : ℝ) (terms : List (ℝ × Word)) :
    realCombinationEval (fun w => truncatedSignedIteratedIntegral (movingPositions z) lower w x)
        terms = evalTruncatedWordCombination lower (movingKernel z) terms x := by
  induction terms with
  | nil => rfl
  | cons t terms ih =>
    rcases t with ⟨c, w⟩
    simp only [realCombinationEval, evalTruncatedWordCombination, ← ih]
    rfl

/-- Difference between compact and untruncated boundary weights at zero. -/
noncomputable def lowerBoundaryDifference (lower z : ℝ) (a : ℕ) : ℝ :=
  movingSlope a * movingKernel z a lower + movingEdgeCoefficient z a 0

/-- Difference between compact and untruncated boundary weights at one. -/
noncomputable def upperBoundaryDifference (x z : ℝ) (a : ℕ) : ℝ :=
  movingSlope a * movingKernel z a x + movingEdgeCoefficient z 1 a

private theorem abs_inv_sub_inv_le {d u v : ℝ} (hd : 0 < d) (hu : d ≤ u) (hv : d ≤ v) :
    |u⁻¹ - v⁻¹| ≤ |u - v| / d ^ 2 := by
  have hu' := hd.trans_le hu
  have hv' := hd.trans_le hv
  have hsub : u⁻¹ - v⁻¹ = (v - u) / (u * v) := by
    field_simp [hu'.ne', hv'.ne']
  rw [hsub, abs_div, abs_of_pos (mul_pos hu' hv'), abs_sub_comm v u]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hd _)
  rw [pow_two]
  exact mul_le_mul hu hv hd.le hu'.le

/-- The lower correction is linear in the cutoff, uniformly for `z ≥ α > 1`. -/
theorem abs_lowerBoundaryDifference_le {ε α z : ℝ} (hα : 1 < α) (hz : α ≤ z)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (a : ℕ) (ha : a ≤ 2) :
    |lowerBoundaryDifference ε z a| ≤ ε / (α - 1) ^ 2 := by
  have hε : 0 ≤ ε / (α - 1) ^ 2 := by positivity
  interval_cases a
  · simpa [lowerBoundaryDifference, movingSlope, movingEdgeCoefficient] using hε
  · simpa [lowerBoundaryDifference, movingSlope, movingEdgeCoefficient] using hε
  · have hsz : ε - z = -(z - ε) := by ring
    have hd : 0 < α - 1 := sub_pos.mpr hα
    have h := abs_inv_sub_inv_le hd (show α - 1 ≤ z by linarith) (show α - 1 ≤ z - ε by linarith)
    rw [show z - (z - ε) = ε by ring, abs_of_nonneg he] at h
    change |1 * (ε - z)⁻¹ + (1 - 0) / (z - 0)| ≤ _
    rw [hsz, inv_neg]
    simpa [sub_eq_add_neg, add_comm, div_eq_mul_inv] using h

/-- The upper correction has the same linear bound at `x = 1 - ε`. -/
theorem abs_upperBoundaryDifference_le {ε α z : ℝ} (hα : 1 < α) (hz : α ≤ z)
    (he : 0 ≤ ε) (a : ℕ) (ha : a ≤ 2) :
    |upperBoundaryDifference (1 - ε) z a| ≤ ε / (α - 1) ^ 2 := by
  have hε : 0 ≤ ε / (α - 1) ^ 2 := by positivity
  interval_cases a
  · simpa [upperBoundaryDifference, movingSlope, movingEdgeCoefficient] using hε
  · simpa [upperBoundaryDifference, movingSlope, movingEdgeCoefficient] using hε
  · have hsz : 1 - ε - z = -((z - 1) + ε) := by ring
    have hd : 0 < α - 1 := sub_pos.mpr hα
    have h := abs_inv_sub_inv_le hd (show α - 1 ≤ z - 1 by linarith)
      (show α - 1 ≤ (z - 1) + ε by linarith)
    rw [show (z - 1) - ((z - 1) + ε) = -ε by ring, abs_neg, abs_of_nonneg he] at h
    have hE : movingEdgeCoefficient z 1 2 = (z - 1)⁻¹ := by
      rw [movingEdgeCoefficient_eq_standard z 1 2 (by decide) (by decide)]
      norm_num [standardEdgeWeight, edge]
    rw [upperBoundaryDifference, hE]
    change |1 * (1 - ε - z)⁻¹ + (z - 1)⁻¹| ≤ _
    rw [hsz, inv_neg]
    simpa [sub_eq_add_neg, add_comm] using h

private theorem realCombinationEval_truncatedDeletionCombination (lower z : ℝ) (left a : ℕ)
    (w : Word) (f : Word → ℝ) :
    realCombinationEval f (truncatedDeletionCombination lower z (a :: w)) =
      -deletionWithEndpoints (movingEdgeCoefficient z) 0 left (a :: w) f -
        movingEdgeCoefficient z left a * f w +
        lowerBoundaryDifference lower z ((a :: w).getLastD 0) * f (a :: w).dropLast := by
  induction w generalizing a left f with
  | nil =>
    simp [realCombinationEval, truncatedDeletionCombination, deletionWithEndpoints,
      lowerBoundaryDifference]
    ring
  | cons b w ih =>
    simp only [truncatedDeletionCombination, realCombinationEval, realCombinationEval_prefix]
    rw [ih a b (fun v => f (a :: v))]
    simp only [deletionWithEndpoints, List.headD_cons, List.dropLast_cons_cons]
    have hlast : (a :: b :: w).getLastD 0 = (b :: w).getLastD 0 := by cases w <;> rfl
    rw [hlast]
    ring

/-- The exact cutoff derivative is the weighted standard deletion sum plus two scalar
boundary differences. The input word follows the inner-to-outer convention of `deleteLetter`. -/
theorem hasDerivAt_truncated_standard_deletion {lower x z : ℝ}
    (hl : 0 < lower) (hlx : lower ≤ x) (hx : x < 1) (hz : 1 < z)
    (w : Word) (hw : ∀ a ∈ w, a ≤ 2) :
    let I (u : Word) := truncatedSignedIteratedIntegral (movingPositions z) lower u.reverse x
    HasDerivAt (fun t => truncatedSignedIteratedIntegral (movingPositions t) lower w.reverse x)
      (z⁻¹ * weightedWordEval I (deleteLetter 2 0 0 w) +
        (z - 1)⁻¹ * weightedWordEval I (deleteLetter 2 1 0 w) +
        (if w = [] then 0 else
          lowerBoundaryDifference lower z (w.headD 0) * I w.tail -
          upperBoundaryDifference x z (w.getLastD 0) * I w.dropLast)) z := by
  let I (u : Word) := truncatedSignedIteratedIntegral (movingPositions z) lower u.reverse x
  let F (u : Word) := truncatedSignedIteratedIntegral (movingPositions z) lower u x
  have hcor := hasDerivAt_truncatedSignedIteratedIntegral_eq_deletionCombination hl hlx hx hz w.reverse
  rw [← realCombinationEval_eq_truncated] at hcor
  have hm := deletionWithEndpoints_moving_reverse z w hw I
  simp only [I, List.reverse_reverse] at hm
  change HasDerivAt _ (_ + _ + _) _
  rw [← hm]
  cases hrev : w.reverse with
  | nil =>
    have he : w = [] := List.reverse_eq_nil_iff.mp hrev
    subst w
    simpa [realCombinationEval, truncatedDeletionCombination, truncatedWordUpperBoundary,
      deletionWithEndpoints] using hcor
  | cons a u =>
    have he : w = u.reverse ++ [a] := by
      simpa only [List.reverse_reverse, List.reverse_cons] using congrArg List.reverse hrev
    have hn : w ≠ [] := by rw [he]; simp
    have hh : (a :: u).headD 0 = w.getLastD 0 := by
      rw [← getLastD_reverse_eq_headD (a :: u) 0, ← hrev, List.reverse_reverse]
    have ht : (a :: u).getLastD 0 = w.headD 0 := by
      rw [← hrev, getLastD_reverse_eq_headD]
    have hdrop : (a :: u).dropLast = w.tail.reverse := by
      rw [← hrev, List.dropLast_reverse]
    have htail : u = w.dropLast.reverse := by
      calc
        u = (a :: u).tail := rfl
        _ = w.dropLast.reverse := by rw [← hrev, List.tail_reverse]
    rw [if_neg hn]
    simp only [hrev] at hcor
    rw [realCombinationEval_truncatedDeletionCombination lower z 1 a u F] at hcor
    have hupper : truncatedWordUpperBoundary lower z (a :: u) x =
        movingSlope a * movingKernel z a x * F u := rfl
    rw [hupper] at hcor
    convert hcor using 1
    change _ + (lowerBoundaryDifference lower z (w.headD 0) * F w.tail.reverse -
      upperBoundaryDifference x z (w.getLastD 0) * F w.dropLast.reverse) = _
    rw [← htail, ← hdrop, ← hh, ← ht]
    simp only [List.headD_cons, upperBoundaryDifference]
    ring

end ZagierConfluence

end

-- PolynomialLimit.lean
section

open Filter Asymptotics Polynomial Set
open scoped Topology BigOperators

namespace ZagierRegularization

/-- At an end where the polynomial variable diverges to minus infinity, vanishing weighted
coefficient errors and an eventual identity determine every limiting coefficient. -/
theorem coeff_eq_zero_of_eventually_sum_eq_zero {α : Type*} {l : Filter α} [l.NeBot]
    {t : α → ℝ} (ht : Tendsto t l atBot) {s : Finset ℕ} {f : ℕ → α → ℝ}
    {a : ℕ → ℝ} (herr : ∀ j ∈ s, Tendsto (fun x ↦ (f j x - a j) * t x ^ j) l (𝓝 0))
    (heq : ∀ᶠ x in l, ∑ j ∈ s, f j x * t x ^ j = 0) :
    ∀ j ∈ s, a j = 0 := by
  classical
  let p : ℝ[X] := ∑ j ∈ s, monomial j (a j)
  have heval (x : α) : p.eval (t x) = ∑ j ∈ s, a j * t x ^ j := by
    simp [p, eval_finsetSum]
  have hsum : Tendsto (fun x ↦ ∑ j ∈ s, (f j x - a j) * t x ^ j) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum s herr
  have hneg : Tendsto (fun x ↦ -(∑ j ∈ s, (f j x - a j) * t x ^ j)) l (𝓝 0) := by
    simpa only [neg_zero] using hsum.neg
  have hp : Tendsto (fun x ↦ p.eval (t x)) l (𝓝 0) := by
    refine hneg.congr' ?_
    filter_upwards [heq] with x hx
    simpa only [sub_mul, Finset.sum_sub_distrib, hx, zero_sub, neg_neg] using (heval x).symm
  have hpAbs := (tendsto_zero_iff_abs_tendsto_zero _).mp hp
  have hdegree : p.degree ≤ 0 := by
    by_contra! hpositive
    exact not_isBoundedUnder_of_tendsto_atTop ((p.abs_tendsto_atBot hpositive).comp ht)
      hpAbs.isBoundedUnder_le
  obtain ⟨c, hc⟩ : ∃ c : ℝ, p = C c := ⟨_, eq_C_of_degree_le_zero hdegree⟩
  rw [hc] at hp
  simp only [eval_C] at hp
  have hc0 : c = 0 := tendsto_nhds_unique tendsto_const_nhds hp
  have hp0 : p = 0 := by simp [hc, hc0]
  intro j hj
  have hcoeff : p.coeff j = a j := by
    simp [p, coeff_monomial, hj]
  simpa [hp0] using hcoeff.symm

/-- The argument of the logarithm in the trailing-letter shuffle factor tends to zero
from the right. -/
theorem tendsto_one_sub_inv_nhdsGT_one :
    Tendsto (fun z : ℝ ↦ 1 - 1 / z) (𝓝[>] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : ContinuousAt (fun z : ℝ ↦ 1 - 1 / z) 1 :=
      continuousAt_const.sub (continuousAt_const.div continuousAt_id one_ne_zero)
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioi 1)] with z hz
    have hzPos : 0 < z := zero_lt_one.trans hz
    exact sub_pos.mpr ((div_lt_iff₀ hzPos).2 (by simpa using hz))

theorem tendsto_log_one_sub_inv_nhdsGT_one :
    Tendsto (fun z : ℝ ↦ Real.log (1 - 1 / z)) (𝓝[>] (1 : ℝ)) atBot :=
  Real.tendsto_log_nhdsGT_zero.comp tendsto_one_sub_inv_nhdsGT_one

/-- At zero, a positive square-root power dominates every fixed power of the logarithm. -/
theorem tendsto_sqrt_mul_abs_log_pow_nhdsGT_zero (j : ℕ) :
    Tendsto (fun x : ℝ ↦ Real.sqrt x * |Real.log x| ^ j) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (j : ℝ)
    (show -(1 / 2 : ℝ) < 0 by norm_num)).tendsto_div_nhds_zero
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with x hx
  have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
  simp [Real.rpow_natCast, Real.rpow_neg hx0, Real.sqrt_eq_rpow, mul_comm]

/-- An eventual square-root error at the endpoint remains negligible after multiplying by
any fixed power of the logarithmic shuffle factor. -/
theorem tendsto_weighted_error_nhdsGT_one {g : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (herr : ∀ᶠ z in 𝓝[>] (1 : ℝ), |g z| ≤ C * Real.sqrt (z - 1)) (j : ℕ) :
    Tendsto (fun z : ℝ ↦ g z * Real.log (1 - 1 / z) ^ j) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
  have hsmall := (tendsto_sqrt_mul_abs_log_pow_nhdsGT_zero j).comp tendsto_one_sub_inv_nhdsGT_one
  have hmajor : Tendsto (fun z : ℝ ↦ (C * Real.sqrt 2) *
      (Real.sqrt (1 - 1 / z) * |Real.log (1 - 1 / z)| ^ j)) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using hsmall.const_mul (C * Real.sqrt 2)
  refine squeeze_zero_norm' ?_ hmajor
  filter_upwards [herr, Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with z hz hzInterval
  have hz0 : 0 < z := zero_lt_one.trans hzInterval.1
  have hfactor : z * (1 - 1 / z) = z - 1 := by field_simp
  have hsqrt : Real.sqrt (z - 1) ≤ Real.sqrt 2 * Real.sqrt (1 - 1 / z) := by
    rw [← hfactor, Real.sqrt_mul hz0.le]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hzInterval.2.le) (Real.sqrt_nonneg _)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc
    |g z| * |Real.log (1 - 1 / z)| ^ j
        ≤ (C * Real.sqrt (z - 1)) * |Real.log (1 - 1 / z)| ^ j :=
      mul_le_mul_of_nonneg_right hz (pow_nonneg (abs_nonneg _) _)
    _ ≤ (C * (Real.sqrt 2 * Real.sqrt (1 - 1 / z))) * |Real.log (1 - 1 / z)| ^ j :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt hC) (pow_nonneg (abs_nonneg _) _)
    _ = _ := by ring

/-- If an eventually vanishing polynomial in the trailing-letter shuffle logarithm has
coefficient errors of order at most `sqrt (z - 1)`, then all its limiting coefficients vanish. -/
theorem coeff_eq_zero_of_log_sum {s : Finset ℕ} {f : ℕ → ℝ → ℝ} {a : ℕ → ℝ}
    (herr : ∀ j ∈ s, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ z in 𝓝[>] (1 : ℝ), |f j z - a j| ≤ C * Real.sqrt (z - 1))
    (heq : ∀ᶠ z in 𝓝[>] (1 : ℝ), ∑ j ∈ s, f j z * Real.log (1 - 1 / z) ^ j = 0) :
    ∀ j ∈ s, a j = 0 := by
  refine coeff_eq_zero_of_eventually_sum_eq_zero tendsto_log_one_sub_inv_nhdsGT_one ?_ heq
  intro j hj
  obtain ⟨C, hC, h⟩ := herr j hj
  exact tendsto_weighted_error_nhdsGT_one hC h j

/-- Big-O form of the trailing-letter shuffle polynomial limit. -/
theorem coeff_eq_zero_of_log_sum_isBigO {s : Finset ℕ} {f : ℕ → ℝ → ℝ} {a : ℕ → ℝ}
    (herr : ∀ j ∈ s, (fun z ↦ f j z - a j) =O[𝓝[>] (1 : ℝ)] fun z ↦ Real.sqrt (z - 1))
    (heq : ∀ᶠ z in 𝓝[>] (1 : ℝ), ∑ j ∈ s, f j z * Real.log (1 - 1 / z) ^ j = 0) :
    ∀ j ∈ s, a j = 0 := by
  refine coeff_eq_zero_of_log_sum ?_ heq
  intro j hj
  obtain ⟨C, hC, h⟩ := isBigO_iff'.mp (herr j hj)
  exact ⟨C, hC.le, by simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using h⟩

end ZagierRegularization

end

-- TruncatedLogBound.lean
section

open MeasureTheory Set Filter
open scoped Interval Topology

namespace ZagierMZV

private theorem abs_truncatedWordIntegral_le_pow_mass {α : Type*} {l r : ℝ}
    (hlr : l ≤ r) {K : α → ℝ → ℝ} {g : ℝ → ℝ}
    (hK : ∀ a, ContinuousOn (K a) (Icc l r)) (hg : ContinuousOn g (Icc l r))
    (hn : ∀ t ∈ Icc l r, 0 ≤ g t) (hb : ∀ a t, t ∈ Icc l r → |K a t| ≤ g t)
    (w : List α) {x : ℝ} (hx : x ∈ Icc l r) :
    |truncatedWordIntegral l K w x| ≤ (∫ t in l..r, g t) ^ w.length := by
  let M := ∫ t in l..r, g t
  have hM : 0 ≤ M := intervalIntegral.integral_nonneg hlr hn
  induction w generalizing x with
  | nil => simp [truncatedWordIntegral]
  | cons a w ih =>
    have htail := continuousOn_truncatedWordIntegral hlr hK w
    have hsub : Icc l x ⊆ Icc l r := Icc_subset_Icc_right hx.2
    have hint : IntervalIntegrable (fun t => |K a t * truncatedWordIntegral l K w t|) volume l x :=
      (((hK a).mul htail).abs.mono hsub).intervalIntegrable_of_Icc hx.1
    have hgi : IntervalIntegrable g volume l r := hg.intervalIntegrable_of_Icc hlr
    have hint' : IntervalIntegrable (fun t => M ^ w.length * g t) volume l x :=
      ((hg.const_mul _).mono hsub).intervalIntegrable_of_Icc hx.1
    calc
      |truncatedWordIntegral l K (a :: w) x| ≤
          ∫ t in l..x, |K a t * truncatedWordIntegral l K w t| :=
        intervalIntegral.abs_integral_le_integral_abs hx.1
      _ ≤ ∫ t in l..x, M ^ w.length * g t := by
        apply intervalIntegral.integral_mono_on hx.1 hint hint'
        intro t ht
        rw [abs_mul, mul_comm (M ^ w.length)]
        exact mul_le_mul (hb a t (hsub ht)) (ih (hsub ht)) (abs_nonneg _) (hn _ (hsub ht))
      _ ≤ (∫ t in l..r, g t) ^ (a :: w).length := by
        rw [intervalIntegral.integral_const_mul, List.length_cons, pow_succ]
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hM _)
        refine intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2 ?_ hgi
        exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht =>
          hn t ⟨ht.1.le, ht.2⟩)

private noncomputable def endpointEnvelope (t : ℝ) : ℝ := t⁻¹ + (1 - t)⁻¹

private theorem endpointEnvelope_nonneg {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 ≤ endpointEnvelope t :=
  add_nonneg (inv_nonneg.mpr ht0.le) (inv_nonneg.mpr (sub_nonneg.mpr ht1.le))

private theorem continuousOn_endpointEnvelope {l r : ℝ} (hl : 0 < l) (hr : r < 1) :
    ContinuousOn endpointEnvelope (Icc l r) := by
  exact (continuousOn_id.inv₀ (fun t ht => (hl.trans_le ht.1).ne')).add
    ((continuousOn_const.sub continuousOn_id).inv₀
      (fun t ht => sub_ne_zero.mpr (ht.2.trans_lt hr).ne'))

private theorem abs_movingKernel_le_endpointEnvelope {t z : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hz : 1 < z) (a : ℕ) : |movingKernel z a t| ≤ endpointEnvelope t := by
  unfold endpointEnvelope
  rcases a with _ | _ | a
  · simp only [movingKernel, movingPositions, sub_zero, abs_inv, abs_of_pos ht0]
    exact le_add_of_nonneg_right (inv_nonneg.mpr (sub_nonneg.mpr ht1.le))
  · simp only [movingKernel, movingPositions, abs_inv, abs_of_neg (sub_neg.mpr ht1), neg_sub]
    exact le_add_of_nonneg_left (inv_nonneg.mpr ht0.le)
  · simp only [movingKernel, movingPositions, abs_inv, abs_of_neg (sub_neg.mpr (ht1.trans hz)), neg_sub]
    exact (inv_anti₀ (sub_pos.mpr ht1) (sub_le_sub_right hz.le t)).trans
      (le_add_of_nonneg_left (inv_nonneg.mpr ht0.le))

private theorem endpointEnvelope_mass_bound {ε : ℝ} (he : 0 < ε) (hee : ε ≤ 1 - ε) :
    (∫ t in ε..1 - ε, endpointEnvelope t) ≤ 2 * |Real.log ε| := by
  have hc : ContinuousOn endpointEnvelope (Icc ε (1 - ε)) :=
    continuousOn_endpointEnvelope he (by linarith)
  have hd (t : ℝ) (ht : t ∈ uIcc ε (1 - ε)) :
      HasDerivAt (fun u : ℝ => Real.log u - Real.log (1 - u)) (endpointEnvelope t) t := by
    rw [uIcc_of_le hee] at ht
    have ht0 : 0 < t := he.trans_le ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 (by linarith)
    have hneg : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have hlog := (Real.hasDerivAt_log (sub_ne_zero.mpr ht1.ne')).comp t hneg
    simpa [endpointEnvelope, Function.comp_def, Pi.sub_def, sub_neg_eq_add] using
      (Real.hasDerivAt_log ht0.ne').sub hlog
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc hee)]
  have hlog : Real.log (1 - ε) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have helog : Real.log ε ≤ 0 := Real.log_nonpos he.le (by linarith)
  rw [abs_of_nonpos helog]
  ring_nf
  linarith

/-- A uniform logarithmic bound on a truncated word, even when its first or last
letter prevents the untruncated integral from being admissible. -/
theorem abs_truncatedSignedIteratedIntegral_le_log_pow {ε z : ℝ}
    (he : 0 < ε) (hee : ε ≤ 1 - ε) (hz : 1 < z) (w : List ℕ) :
    |truncatedSignedIteratedIntegral (movingPositions z) ε w (1 - ε)| ≤
      (2 * |Real.log ε|) ^ w.length := by
  have hr : 1 - ε < 1 := by linarith
  have hk (a : ℕ) : ContinuousOn (movingKernel z a) (Icc ε (1 - ε)) := by
    refine (continuousOn_id.sub continuousOn_const).inv₀ (fun t ht => sub_ne_zero.mpr ?_)
    rcases a with _ | _ | a
    · exact (he.trans_le ht.1).ne'
    · exact (ht.2.trans_lt hr).ne
    · exact ((ht.2.trans_lt hr).trans hz).ne
  have hg := continuousOn_endpointEnvelope he hr
  have hn (t : ℝ) (ht : t ∈ Icc ε (1 - ε)) : 0 ≤ endpointEnvelope t :=
    endpointEnvelope_nonneg (he.trans_le ht.1) (ht.2.trans_lt hr)
  have hb (a : ℕ) (t : ℝ) (ht : t ∈ Icc ε (1 - ε)) : |movingKernel z a t| ≤ endpointEnvelope t :=
    abs_movingKernel_le_endpointEnvelope (he.trans_le ht.1) (ht.2.trans_lt hr) hz a
  have h := abs_truncatedWordIntegral_le_pow_mass hee hk hg hn hb w ⟨hee, le_rfl⟩
  have hM := intervalIntegral.integral_nonneg (μ := volume) hee hn
  exact h.trans (pow_le_pow_left₀ hM (endpointEnvelope_mass_bound he hee) _)

theorem tendsto_cutoff_mul_log_pow (n : ℕ) :
    Tendsto (fun ε : ℝ => ε * (2 * |Real.log ε|) ^ n) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h₁ := ZagierRegularization.tendsto_sqrt_mul_abs_log_pow_nhdsGT_zero n
  have h₂ : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have h := (h₂.mul h₁).const_mul ((2 : ℝ) ^ n)
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε hε
  calc
    _ = (Real.sqrt ε) ^ 2 * (2 * |Real.log ε|) ^ n := by rw [mul_pow]; ring
    _ = _ := by rw [Real.sq_sqrt (mem_Ioi.mp hε).le]

end ZagierMZV

end

-- CutoffDerivativeTransfer.lean
section

open Filter Set
open scoped Topology

namespace ZagierConfluence

open ZagierMZV

private theorem cutoff_eventually_small :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) (1 / 2) :=
  Ioo_mem_nhdsGT (by norm_num)

private theorem uniform_mul_of_abs_le {F : ℝ → ℝ → ℝ} {G c : ℝ → ℝ} {s : Set ℝ}
    (h : TendstoUniformlyOn F G (𝓝[>] (0 : ℝ)) s) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ z ∈ s, |c z| ≤ C) :
    TendstoUniformlyOn (fun ε z => c z * F ε z) (fun z => c z * G z) (𝓝[>] (0 : ℝ)) s := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro δ hδ
  have hp : 0 < C + 1 := by positivity
  filter_upwards [h (δ / (C + 1)) (div_pos hδ hp)] with ε hε z hz
  rw [Real.dist_eq, ← mul_sub, abs_mul]
  have hlt := hε z hz
  rw [Real.dist_eq] at hlt
  calc
    |c z| * |G z - F ε z| ≤ (C + 1) * |G z - F ε z| :=
      mul_le_mul_of_nonneg_right ((hc z hz).trans (by linarith)) (abs_nonneg _)
    _ < (C + 1) * (δ / (C + 1)) := mul_lt_mul_of_pos_left hlt hp
    _ = δ := by field_simp

/-- Evaluate the truncated integral with the inner-to-outer ordering of the word operators. -/
noncomputable def cutoffWordIntegral (w : Word) (ε z : ℝ) : ℝ :=
  truncatedSignedIteratedIntegral (movingPositions z) ε w.reverse (1 - ε)

private theorem uniform_weighted_cutoffs {s : Set ℝ} (F : Word → ℝ → ℝ) (t : Terms)
    (h : ∀ c v, (c, v) ∈ t → TendstoUniformlyOn (cutoffWordIntegral v) (F v) (𝓝[>] (0 : ℝ)) s) :
    TendstoUniformlyOn (fun ε z => weightedWordEval (fun v => cutoffWordIntegral v ε z) t)
      (fun z => weightedWordEval (fun v => F v z) t) (𝓝[>] (0 : ℝ)) s := by
  induction t with
  | nil =>
    simpa [weightedWordEval] using
      (tendsto_const_nhds (x := (0 : ℝ)) (f := 𝓝[>] (0 : ℝ))).tendstoUniformlyOn_const s
  | cons p t ih =>
    rcases p with ⟨c, v⟩
    have hv := uniform_mul_of_abs_le (h c v List.mem_cons_self) (abs_nonneg (c : ℝ))
      (c := fun _ => (c : ℝ)) (fun _ _ => le_rfl)
    have ht := ih (fun d u hu => h d u (List.mem_cons_of_mem _ hu))
    exact hv.add ht

private theorem uniform_cutoff_boundary_zero {α : ℝ} (hα : 1 < α) (v : Word)
    (B : ℝ → ℝ → ℝ)
    (hb : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2), ∀ z ∈ Ioi α, |B ε z| ≤ ε / (α - 1) ^ 2) :
    TendstoUniformlyOn (fun ε z => B ε z * cutoffWordIntegral v ε z) (fun _ => 0)
      (𝓝[>] (0 : ℝ)) (Ioi α) := by
  have h := (tendsto_cutoff_mul_log_pow v.length).const_mul (((α - 1) ^ 2)⁻¹)
  simp only [mul_zero] at h
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  have hd := (tendsto_order.1 h).2 δ hδ
  filter_upwards [cutoff_eventually_small, hd] with ε hε hδ' z hz
  have hee : ε ≤ 1 - ε := by linarith [hε.2]
  have hI := abs_truncatedSignedIteratedIntegral_le_log_pow hε.1 hee (hα.trans hz) v.reverse
  rw [List.length_reverse] at hI
  rw [Real.dist_eq, zero_sub, abs_neg, abs_mul]
  have hp : 0 ≤ ε / (α - 1) ^ 2 := div_nonneg hε.1.le (sq_nonneg _)
  have hle := mul_le_mul (hb ε hε z hz) hI (abs_nonneg _) hp
  refine hle.trans_lt ?_
  convert hδ' using 1
  ring

/-- The derivative of a word after cutoff removal. Uniform convergence of the word
and its standard deletions is only needed on a ray strictly inside `z > 1`. -/
theorem hasDerivAt_standard_deletion_of_uniform_cutoff
    (F : Word → ℝ → ℝ) {α z : ℝ} (hα : 1 < α) (hz : α < z)
    (w : Word) (hw : ∀ a ∈ w, a ≤ 2)
    (hword : TendstoUniformlyOn (cutoffWordIntegral w) (F w) (𝓝[>] (0 : ℝ)) (Ioi α))
    (hzero : ∀ c v, (c, v) ∈ deleteLetter 2 0 0 w →
      TendstoUniformlyOn (cutoffWordIntegral v) (F v) (𝓝[>] (0 : ℝ)) (Ioi α))
    (hone : ∀ c v, (c, v) ∈ deleteLetter 2 1 0 w →
      TendstoUniformlyOn (cutoffWordIntegral v) (F v) (𝓝[>] (0 : ℝ)) (Ioi α)) :
    HasDerivAt (F w)
      (z⁻¹ * weightedWordEval (fun v => F v z) (deleteLetter 2 0 0 w) +
        (z - 1)⁻¹ * weightedWordEval (fun v => F v z) (deleteLetter 2 1 0 w)) z := by
  let D (I : Word → ℝ → ℝ) (t : ℝ) : ℝ :=
    t⁻¹ * weightedWordEval (fun v => I v t) (deleteLetter 2 0 0 w) +
      (t - 1)⁻¹ * weightedWordEval (fun v => I v t) (deleteLetter 2 1 0 w)
  let blow ε t := lowerBoundaryDifference ε t (w.headD 0) * cutoffWordIntegral w.tail ε t
  let bup ε t := upperBoundaryDifference (1 - ε) t (w.getLastD 0) * cutoffWordIntegral w.dropLast ε t
  let B ε t := if w = [] then 0 else blow ε t - bup ε t
  have hzero' := uniform_weighted_cutoffs F _ hzero
  have hone' := uniform_weighted_cutoffs F _ hone
  have ha0 : 0 < α := zero_lt_one.trans hα
  have hb0 (t : ℝ) (ht : t ∈ Ioi α) : |t⁻¹| ≤ α⁻¹ := by
    rw [abs_of_nonneg (inv_nonneg.mpr (ha0.trans ht).le)]
    exact inv_anti₀ ha0 ht.le
  have hb1 (t : ℝ) (ht : t ∈ Ioi α) : |(t - 1)⁻¹| ≤ (α - 1)⁻¹ := by
    rw [abs_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr (hα.trans ht).le))]
    exact inv_anti₀ (sub_pos.mpr hα) (sub_le_sub_right ht.le 1)
  have hD : TendstoUniformlyOn (fun ε => D (fun v => cutoffWordIntegral v ε)) (D F)
      (𝓝[>] (0 : ℝ)) (Ioi α) :=
    (uniform_mul_of_abs_le hzero' (inv_nonneg.mpr ha0.le) hb0).add
      (uniform_mul_of_abs_le hone' (inv_nonneg.mpr (sub_pos.mpr hα).le) hb1)
  have hlab0 : w.headD 0 ≤ 2 := by
    cases w with
    | nil => decide
    | cons a w => exact hw a List.mem_cons_self
  have hlab1 : w.getLastD 0 ≤ 2 := by
    cases w with
    | nil => decide
    | cons a w =>
      have hn := List.cons_ne_nil a w
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hn, Option.getD_some]
      exact hw _ (List.getLast_mem hn)
  have hBlow : TendstoUniformlyOn blow (fun _ => 0) (𝓝[>] (0 : ℝ)) (Ioi α) :=
    uniform_cutoff_boundary_zero hα w.tail _ (fun ε hε t ht =>
      abs_lowerBoundaryDifference_le hα ht.le hε.1.le (by linarith [hε.2]) _ hlab0)
  have hBup : TendstoUniformlyOn bup (fun _ => 0) (𝓝[>] (0 : ℝ)) (Ioi α) :=
    uniform_cutoff_boundary_zero hα w.dropLast _ (fun ε hε t ht =>
      abs_upperBoundaryDifference_le hα ht.le hε.1.le _ hlab1)
  have hB : TendstoUniformlyOn B (fun _ => 0) (𝓝[>] (0 : ℝ)) (Ioi α) := by
    by_cases h : w = []
    · simpa [B, h] using
        (tendsto_const_nhds (x := (0 : ℝ)) (f := 𝓝[>] (0 : ℝ))).tendstoUniformlyOn_const (Ioi α)
    · simpa [B, h, Pi.sub_def, Pi.zero_def] using hBlow.sub hBup
  have hC : TendstoUniformlyOn (fun ε t => D (fun v => cutoffWordIntegral v ε) t + B ε t) (D F)
      (𝓝[>] (0 : ℝ)) (Ioi α) := by
    simpa [Pi.add_def] using hD.add hB
  refine hasDerivAt_of_tendstoUniformlyOn isOpen_Ioi hC ?_ (fun t ht => hword.tendsto_at ht) hz
  filter_upwards [cutoff_eventually_small] with ε hε t ht
  exact hasDerivAt_truncated_standard_deletion hε.1 (by linarith [hε.2]) (by linarith [hε.1])
    (hα.trans ht) w hw

end ZagierConfluence

end

-- Stage7TruncLimit.lean
section

/- Removal of the cutoff for endpoint-integrable signed iterated integrals. -/

open Filter MeasureTheory Set
open scoped Interval Topology

namespace ZagierMZV

open ZagierConfluence (Word)

private theorem norm_signedKernel_eq_positive {p : ℕ → ℝ} (hp0 : p 0 = 0)
    (hp : ∀ a ≠ 0, 1 ≤ p a) (a : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ‖(t - p a)⁻¹‖ = positivePositionKernel p a t := by
  by_cases ha : a = 0
  · simpa only [ha, hp0, sub_zero, positivePositionKernel, eq_self, if_true] using
      (Real.norm_of_nonneg (inv_nonneg.mpr ht.1))
  · have h : 0 ≤ (p a - t)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr (ht.2.trans (hp a ha)))
    rw [positivePositionKernel, if_neg ha, show t - p a = -(p a - t) by ring, inv_neg,
      norm_neg, Real.norm_of_nonneg h]

private theorem positivePositionKernel_nonneg_of_positions {p : ℕ → ℝ} (hp0 : p 0 = 0)
    (hp : ∀ a ≠ 0, 1 ≤ p a) (a : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    0 ≤ positivePositionKernel p a t := by
  rw [← norm_signedKernel_eq_positive hp0 hp a ht]
  exact norm_nonneg _

private theorem positivePositionIntegral_nonneg_of_positions {p : ℕ → ℝ} (hp0 : p 0 = 0)
    (hp : ∀ a ≠ 0, 1 ≤ p a) (w : Word) {x : ℝ} (hx : x ∈ Icc 0 1) :
    0 ≤ positivePositionIntegral p w x := by
  induction w generalizing x with
  | nil => exact zero_le_one
  | cons a w ih =>
    apply intervalIntegral.integral_nonneg hx.1
    intro t ht
    have ht' : t ∈ Icc 0 1 := ⟨ht.1, ht.2.trans hx.2⟩
    exact mul_nonneg (positivePositionKernel_nonneg_of_positions hp0 hp a ht') (ih ht')

private theorem continuousOn_signedKernel_of_positions {p : ℕ → ℝ} (hp0 : p 0 = 0)
    (hp : ∀ a ≠ 0, 1 ≤ p a) {l x : ℝ} (hl : 0 < l) (hx : x < 1) (a : ℕ) :
    ContinuousOn (fun t => (t - p a)⁻¹) (Icc l x) := by
  apply (continuous_id.sub continuous_const).continuousOn.inv₀
  intro t ht
  change t - p a ≠ 0
  by_cases ha : a = 0
  · simpa [ha, hp0] using (hl.trans_le ht.1).ne'
  · exact (sub_neg.mpr (ht.2.trans_lt (hx.trans_le (hp a ha)))).ne

/-- The positive integral starting at zero dominates the truncated signed integral. -/
theorem norm_truncatedSignedIteratedIntegral_le_positive {p : ℕ → ℝ} (hp0 : p 0 = 0)
    (hp : ∀ a ≠ 0, 1 ≤ p a) (w : Word) (hw0 : IntegrableAtZeroWord w) {l x : ℝ}
    (hl : 0 < l) (hlx : l ≤ x) (hx : x < 1) :
    ‖truncatedSignedIteratedIntegral p l w x‖ ≤ positivePositionIntegral p w x := by
  induction w generalizing x with
  | nil => simp [truncatedSignedIteratedIntegral, truncatedWordIntegral, positivePositionIntegral]
  | cons a w ih =>
    let f t := (t - p a)⁻¹ * truncatedSignedIteratedIntegral p l w t
    let g t := positivePositionKernel p a t * positivePositionIntegral p w t
    have hx0 := hl.le.trans hlx
    have hg : IntervalIntegrable g volume 0 x :=
      intervalIntegrable_positive_outer hp hw0 ⟨hx0, hx.le⟩ (fun _ => Or.inl hx)
    have hgl : IntervalIntegrable g volume l x :=
      hg.mono_set' (by simpa only [uIoc_of_le hlx, uIoc_of_le hx0] using
        (Ioc_subset_Ioc hl.le (le_refl x)))
    have hf : ContinuousOn f (Icc l x) :=
      (continuousOn_signedKernel_of_positions hp0 hp hl hx a).mul
        (continuousOn_truncatedWordIntegral hlx (continuousOn_signedKernel_of_positions hp0 hp hl hx) w)
    have hgn : 0 ≤ᵐ[volume.restrict (Ioc 0 x)] g := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      have ht' : t ∈ Icc 0 1 := ⟨ht.1.le, ht.2.trans hx.le⟩
      exact mul_nonneg (positivePositionKernel_nonneg_of_positions hp0 hp a ht')
        (positivePositionIntegral_nonneg_of_positions hp0 hp w ht')
    change ‖∫ t in l..x, f t‖ ≤ ∫ t in 0..x, g t
    calc
      _ ≤ ∫ t in l..x, ‖f t‖ := intervalIntegral.norm_integral_le_integral_norm hlx
      _ ≤ ∫ t in l..x, g t := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo hlx
          (hf.norm.intervalIntegrable_of_Icc hlx) hgl
        intro t ht
        have ht' : t ∈ Icc 0 1 := ⟨hl.le.trans ht.1.le, ht.2.le.trans hx.le⟩
        change ‖(t - p a)⁻¹ * truncatedSignedIteratedIntegral p l w t‖ ≤ g t
        rw [norm_mul, norm_signedKernel_eq_positive hp0 hp a ht']
        exact mul_le_mul_of_nonneg_left (ih hw0.tail ht.1.le (ht.2.trans hx))
          (positivePositionKernel_nonneg_of_positions hp0 hp a ht')
      _ ≤ _ := intervalIntegral.integral_mono_interval hl.le hlx le_rfl hgn hg

/-- Truncations converge when the upper endpoint approaches the target from below. -/
theorem tendsto_truncatedSignedIteratedIntegral_of_cutoff {p : ℕ → ℝ} (hp0 : p 0 = 0)
    (hp : ∀ a ≠ 0, 1 ≤ p a) (w : Word) (hw0 : IntegrableAtZeroWord w) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) (hw1 : x < 1 ∨ IntegrableAtOneWord p w)
    (u : ℝ → ℝ) (hu : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 x))
    (hcut : ∀ᶠ l in 𝓝[>] (0 : ℝ), 0 < l ∧ l ≤ u l ∧ u l < 1 ∧ u l ≤ x) :
    Tendsto (fun l => truncatedSignedIteratedIntegral p l w (u l)) (𝓝[>] (0 : ℝ))
      (𝓝 (signedIteratedIntegral p w x)) := by
  induction w generalizing x u with
  | nil => exact tendsto_const_nhds
  | cons a w ih =>
    let f (l t : ℝ) := (t - p a)⁻¹ * truncatedSignedIteratedIntegral p l w t
    let g (t : ℝ) := (t - p a)⁻¹ * signedIteratedIntegral p w t
    let B (t : ℝ) := positivePositionKernel p a t * positivePositionIntegral p w t
    let F (l : ℝ) := (Ioo l (u l)).indicator (f l)
    let μ := (volume : Measure ℝ).restrict (Ioo 0 x)
    have hε : Tendsto (fun l : ℝ => l) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hsub {l : ℝ} (hl : 0 < l) (hux : u l ≤ x) : Ioo l (u l) ⊆ Ioo 0 x :=
      Ioo_subset_Ioo hl.le hux
    have hB : Integrable B μ := by
      apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hx0.le).mp
      apply intervalIntegrable_positive_outer hp hw0 ⟨hx0.le, hx1⟩
      intro ha
      rcases hw1 with hlt | hw1
      · exact Or.inl hlt
      · exact Or.inr (hw1.resolve_left ha)
    have hF_meas : ∀ᶠ l in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F l) μ := by
      filter_upwards [hcut] with l hl
      rcases hl with ⟨hl0, hlu, hu1, hux⟩
      have hc : ContinuousOn (f l) (Icc l (u l)) :=
        (continuousOn_signedKernel_of_positions hp0 hp hl0 hu1 a).mul
          (continuousOn_truncatedWordIntegral hlu
            (continuousOn_signedKernel_of_positions hp0 hp hl0 hu1) w)
      change AEStronglyMeasurable ((Ioo l (u l)).indicator (f l))
        (volume.restrict (Ioo 0 x))
      rw [aestronglyMeasurable_indicator_iff measurableSet_Ioo,
        Measure.restrict_restrict_of_subset (hsub hl0 hux)]
      exact (hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
    have hF_bound : ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ᵐ t ∂μ, ‖F l t‖ ≤ B t := by
      filter_upwards [hcut] with l hl
      rcases hl with ⟨hl0, _, _, _⟩
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
      have ht' : t ∈ Icc 0 1 := ⟨ht.1.le, ht.2.le.trans hx1⟩
      have hn := positivePositionKernel_nonneg_of_positions hp0 hp a ht'
      change ‖(Ioo l (u l)).indicator (f l) t‖ ≤ B t
      by_cases hlt : t ∈ Ioo l (u l)
      · rw [indicator_of_mem hlt]
        change ‖(t - p a)⁻¹ * truncatedSignedIteratedIntegral p l w t‖ ≤ B t
        rw [norm_mul, norm_signedKernel_eq_positive hp0 hp a ht']
        exact mul_le_mul_of_nonneg_left
          (norm_truncatedSignedIteratedIntegral_le_positive hp0 hp w hw0.tail hl0 hlt.1.le
            (ht.2.trans_le hx1)) hn
      · rw [indicator_of_notMem hlt, norm_zero]
        exact mul_nonneg hn (positivePositionIntegral_nonneg_of_positions hp0 hp w ht')
    have hF_lim : ∀ᵐ t ∂μ, Tendsto (fun l => F l t) (𝓝[>] (0 : ℝ)) (𝓝 (g t)) := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
      have ht1 := ht.2.trans_le hx1
      have hleft : ∀ᶠ l in 𝓝[>] (0 : ℝ), l < t := hε.eventually (Iio_mem_nhds ht.1)
      have hright : ∀ᶠ l in 𝓝[>] (0 : ℝ), t < u l := hu.eventually (Ioi_mem_nhds ht.2)
      have htcut : ∀ᶠ l in 𝓝[>] (0 : ℝ), 0 < l ∧ l ≤ t ∧ t < 1 ∧ t ≤ t := by
        filter_upwards [self_mem_nhdsWithin, hleft] with l hl hlt
        exact ⟨hl, hlt.le, ht1, le_rfl⟩
      have h : Tendsto (fun l => f l t) (𝓝[>] (0 : ℝ)) (𝓝 (g t)) :=
        tendsto_const_nhds.mul
          (ih hw0.tail ht.1 ht1.le (Or.inl ht1) (fun _ => t) tendsto_const_nhds htcut)
      apply h.congr'
      filter_upwards [hleft, hright] with l hl hr
      exact (indicator_of_mem (show t ∈ Ioo l (u l) from ⟨hl, hr⟩) _).symm
    have h := MeasureTheory.tendsto_integral_filter_of_dominated_convergence B hF_meas
      hF_bound hB hF_lim
    have hg : (∫ t, g t ∂μ) = signedIteratedIntegral p (a :: w) x := by
      change (∫ t in Ioo 0 x, g t) = ∫ t in 0..x, g t
      rw [intervalIntegral.integral_of_le hx0.le, integral_Ioc_eq_integral_Ioo]
    rw [hg] at h
    apply h.congr'
    filter_upwards [hcut] with l hl
    rcases hl with ⟨hl0, hlu, _, hux⟩
    change (∫ t, (Ioo l (u l)).indicator (f l) t ∂μ) = ∫ t in l..u l, f l t
    rw [integral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le hlu,
      Measure.restrict_restrict_of_subset (hsub hl0 hux), integral_Ioc_eq_integral_Ioo]

/-- Remove both cutoffs for any endpoint-integrable confluence word. -/
theorem tendsto_truncatedSignedIteratedIntegral_moving {z : ℝ} (hz : 1 < z)
    (w : Word) (hw0 : IntegrableAtZeroWord w)
    (hw1 : IntegrableAtOneWord (movingPositions z) w) :
    Tendsto (fun l => truncatedSignedIteratedIntegral (movingPositions z) l w (1 - l))
      (𝓝[>] (0 : ℝ)) (𝓝 (signedIteratedIntegral (movingPositions z) w 1)) := by
  refine tendsto_truncatedSignedIteratedIntegral_of_cutoff
    rfl (fun a ha => ?_) w hw0 zero_lt_one le_rfl (Or.inr hw1)
    (fun l => 1 - l) ?_ ?_
  · cases a with
    | zero => exact (ha rfl).elim
    | succ a => cases a <;> simp [movingPositions, hz.le]
  · have hε : Tendsto (fun l : ℝ => l) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hε
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with l hl h
    change 0 < l at hl
    change l < 1 / 2 at h
    exact ⟨hl, by linarith, by linarith, by linarith⟩

end ZagierMZV

end

-- Stage7TruncInfinity.lean
section

/- Decay at infinity when a word contains a moving letter. -/

open Filter MeasureTheory Set
open scoped Topology

namespace ZagierMZV

open ZagierConfluence (Word)

/-- Zero and one stay fixed, and all other letters are placed at the moving parameter. -/
noncomputable def confluenceWordPositions (z : ℝ) (a : ℕ) : ℝ :=
  if a = 0 then 0 else if a = 1 then 1 else z

private theorem confluence_positions_ge_one {z : ℝ} (hz : 1 ≤ z) (a : ℕ) (ha : a ≠ 0) :
    1 ≤ confluenceWordPositions z a := by
  by_cases h : a = 1 <;> simp [confluenceWordPositions, ha, h, hz]

private theorem positive_kernel_nonneg {z : ℝ} (hz : 1 ≤ z) (a : ℕ) {t : ℝ}
    (ht : t ∈ Icc 0 1) : 0 ≤ positivePositionKernel (confluenceWordPositions z) a t := by
  by_cases ha : a = 0
  · simpa [positivePositionKernel, ha] using inv_nonneg.mpr ht.1
  · simpa [positivePositionKernel, ha] using
      inv_nonneg.mpr (sub_nonneg.mpr (ht.2.trans (confluence_positions_ge_one hz a ha)))

private theorem positive_kernel_antitone {z : ℝ} (hz : 2 ≤ z) (a : ℕ) {t : ℝ} (ht : t < 1) :
    positivePositionKernel (confluenceWordPositions z) a t ≤
      positivePositionKernel (confluenceWordPositions 2) a t := by
  by_cases ha : a = 0
  · simp [positivePositionKernel, ha]
  · by_cases h1 : a = 1
    · simp [positivePositionKernel, confluenceWordPositions, h1]
    · simpa [positivePositionKernel, confluenceWordPositions, ha, h1] using
        inv_anti₀ (show 0 < 2 - t by linarith) (sub_le_sub_right hz t)

private theorem positive_kernel_mul_of_moving {z : ℝ} (hz : 3 ≤ z) {a : ℕ}
    (ha : 2 ≤ a) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    positivePositionKernel (confluenceWordPositions z) a t ≤
      (2 / (z - 1)) * positivePositionKernel (confluenceWordPositions 2) a t := by
  have ha0 : a ≠ 0 := by omega
  have ha1 : a ≠ 1 := by omega
  simp only [positivePositionKernel, confluenceWordPositions, ha0, ha1, if_false]
  have hz1 : 0 < z - 1 := by linarith
  calc
    (z - t)⁻¹ ≤ (z - 1)⁻¹ := inv_anti₀ hz1 (sub_le_sub_left ht.2.le z)
    _ = (2 / (z - 1)) * (2 : ℝ)⁻¹ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (inv_anti₀ (show 0 < 2 - t by linarith [ht.2]) (sub_le_self _ ht.1.le))
      (div_nonneg (by norm_num) hz1.le)

private theorem positive_integral_nonneg {z : ℝ} (hz : 1 ≤ z) (w : Word) {x : ℝ}
    (hx : x ∈ Icc 0 1) : 0 ≤ positivePositionIntegral (confluenceWordPositions z) w x := by
  induction w generalizing x with
  | nil => simp [positivePositionIntegral]
  | cons a w ih =>
    apply intervalIntegral.integral_nonneg hx.1
    intro t ht
    have ht' : t ∈ Icc 0 1 := ⟨ht.1, ht.2.trans hx.2⟩
    exact mul_nonneg (positive_kernel_nonneg hz a ht') (ih ht')

private theorem positive_integral_compare_moving {z : ℝ} (hz : 3 ≤ z)
    (w : Word) (hw0 : IntegrableAtZeroWord w) {x : ℝ} (hx : x ∈ Icc 0 1)
    (hw1 : x < 1 ∨ IntegrableAtOneWord (confluenceWordPositions 2) w) :
    positivePositionIntegral (confluenceWordPositions z) w x ≤
        positivePositionIntegral (confluenceWordPositions 2) w x ∧
      ((∃ a ∈ w, 2 ≤ a) →
        positivePositionIntegral (confluenceWordPositions z) w x ≤
          (2 / (z - 1)) * positivePositionIntegral (confluenceWordPositions 2) w x) := by
  have hz1 : 1 ≤ z := by linarith
  have h2 : (1 : ℝ) ≤ 2 := by norm_num
  let P := positivePositionIntegral (confluenceWordPositions z)
  let Q := positivePositionIntegral (confluenceWordPositions 2)
  let K := positivePositionKernel (confluenceWordPositions z)
  let H := positivePositionKernel (confluenceWordPositions 2)
  let c := 2 / (z - 1)
  have hc : 0 ≤ c := div_nonneg (by norm_num) (sub_nonneg.mpr hz1)
  induction w generalizing x with
  | nil => simp [positivePositionIntegral]
  | cons a w ih =>
    have hend2 (ha : a ≠ 0) : x < 1 ∨ 1 < confluenceWordPositions 2 a := by
      rcases hw1 with hlt | hend
      · exact Or.inl hlt
      · exact Or.inr (hend.resolve_left ha)
    have hendz (ha : a ≠ 0) : x < 1 ∨ 1 < confluenceWordPositions z a := by
      rcases hend2 ha with hlt | hend
      · exact Or.inl hlt
      · have h1 : a ≠ 1 := by
          intro h
          subst a
          simp [confluenceWordPositions] at hend
        exact Or.inr (by simpa [confluenceWordPositions, ha, h1] using (show 1 < z by linarith))
    have hiP : IntervalIntegrable (fun t => K a t * P w t) volume 0 x :=
      intervalIntegrable_positive_outer (confluence_positions_ge_one hz1) hw0 hx hendz
    have hiQ : IntervalIntegrable (fun t => H a t * Q w t) volume 0 x :=
      intervalIntegrable_positive_outer (confluence_positions_ge_one h2) hw0 hx hend2
    have hIntegrate (d : ℝ)
        (h : ∀ t ∈ Ioo 0 x, K a t * P w t ≤ d * (H a t * Q w t)) :
        P (a :: w) x ≤ d * Q (a :: w) x := by
      change (∫ t in 0..x, K a t * P w t) ≤ d * (∫ t in 0..x, H a t * Q w t)
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on_of_le_Ioo hx.1 hiP (hiQ.const_mul d) h
    have hT (t : ℝ) (ht : t ∈ Ioo 0 x) : t ∈ Icc 0 1 := ⟨ht.1.le, ht.2.le.trans hx.2⟩
    have hTlt (t : ℝ) (ht : t ∈ Ioo 0 x) : t ∈ Ioo 0 1 := ⟨ht.1, ht.2.trans_le hx.2⟩
    have hIH (t : ℝ) (ht : t ∈ Ioo 0 x) :=
      ih hw0.tail (hT t ht) (Or.inl (hTlt t ht).2)
    constructor
    · simpa only [one_mul] using hIntegrate 1 (fun t ht => by
        rw [one_mul]
        exact mul_le_mul (positive_kernel_antitone (by linarith) a (hTlt t ht).2)
          (hIH t ht).1 (positive_integral_nonneg hz1 w (hT t ht))
          (positive_kernel_nonneg h2 a (hT t ht)))
    · rintro ⟨b, hb, hb2⟩
      apply hIntegrate c
      intro t ht
      have hH := positive_kernel_nonneg h2 a (hT t ht)
      have hP := positive_integral_nonneg hz1 w (hT t ht)
      rcases List.mem_cons.mp hb with rfl | hb
      · rw [← mul_assoc]
        exact mul_le_mul (positive_kernel_mul_of_moving hz hb2 (hTlt t ht)) (hIH t ht).1
          hP (mul_nonneg hc hH)
      · rw [mul_left_comm c]
        exact mul_le_mul (positive_kernel_antitone (by linarith) a (hTlt t ht).2)
          ((hIH t ht).2 ⟨b, hb, hb2⟩) hP hH

/-- A word with a moving letter is bounded in absolute value by a fixed integral
times the ratio 2 / (z - 1). -/
theorem abs_signedIteratedIntegral_moving_le {z : ℝ} (hz : 3 ≤ z) (w : Word)
    (hw0 : IntegrableAtZeroWord w)
    (hw1 : IntegrableAtOneWord (confluenceWordPositions 2) w) (hmov : ∃ a ∈ w, 2 ≤ a) :
    |signedIteratedIntegral (confluenceWordPositions z) w 1| ≤
      2 / (z - 1) * positivePositionIntegral (confluenceWordPositions 2) w 1 := by
  rw [signedIteratedIntegral_eq_sign_mul_positivePositionIntegral
      (show confluenceWordPositions z 0 = 0 by simp [confluenceWordPositions]),
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (positive_integral_nonneg (z := z) (by linarith) w (by norm_num))]
  exact (positive_integral_compare_moving hz w hw0 (by norm_num) (Or.inr hw1)).2 hmov

private theorem signedIteratedIntegral_congr_positions {p q : ℕ → ℝ} (w : Word)
    (h : ∀ a ∈ w, p a = q a) : signedIteratedIntegral p w = signedIteratedIntegral q w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    funext x
    simp only [signedIteratedIntegral, h a List.mem_cons_self,
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- In the parameter limit, words containing a moving letter vanish. The other words
are constant and may be evaluated at the reference parameter two. -/
theorem tendsto_signedIteratedIntegral_confluence_atTop (w : Word)
    (hw0 : IntegrableAtZeroWord w) (hw1 : IntegrableAtOneWord (confluenceWordPositions 2) w) :
    Tendsto (fun z => signedIteratedIntegral (confluenceWordPositions z) w 1) atTop
      (𝓝 (if w.all (· < 2) then signedIteratedIntegral (confluenceWordPositions 2) w 1 else 0)) := by
  by_cases h : w.all (· < 2)
  · rw [if_pos h]
    have heq (z : ℝ) :
        signedIteratedIntegral (confluenceWordPositions z) w =
          signedIteratedIntegral (confluenceWordPositions 2) w := by
      apply signedIteratedIntegral_congr_positions
      intro a ha
      have ha2 : a < 2 := of_decide_eq_true (List.all_eq_true.mp h a ha)
      have h01 : a = 0 ∨ a = 1 := by omega
      rcases h01 with rfl | rfl <;> simp [confluenceWordPositions]
    simpa only [heq] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => signedIteratedIntegral
        (confluenceWordPositions 2) w 1) atTop (𝓝 (signedIteratedIntegral
          (confluenceWordPositions 2) w 1)))
  · rw [if_neg h]
    have hmov : ∃ a ∈ w, 2 ≤ a := by
      by_contra hn
      exact h (List.all_eq_true.mpr (fun a ha => decide_eq_true (lt_of_not_ge
        (fun h2 => hn ⟨a, ha, h2⟩))))
    have hD : Tendsto (fun z : ℝ => z - 1) atTop atTop := by
      simpa only [sub_eq_add_neg, id_eq] using
        tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id
    have hF := ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hD).mul
      (tendsto_const_nhds (x := positivePositionIntegral (confluenceWordPositions 2) w 1))
    rw [zero_mul] at hF
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hF
      (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with z hz
    simpa only [Real.norm_eq_abs] using abs_signedIteratedIntegral_moving_le hz w hw0 hw1 hmov

theorem movingPositions_eq_confluenceWordPositions (z : ℝ) :
    movingPositions z = confluenceWordPositions z := by
  funext a
  cases a with
  | zero => simp [movingPositions, confluenceWordPositions]
  | succ a => cases a <;> simp [movingPositions, confluenceWordPositions]

/-- The cutoff limit agrees with the endpoint value in the confluence positions. -/
theorem tendsto_truncatedSignedIteratedIntegral_confluence {z : ℝ} (hz : 1 < z)
    (w : Word) (hw0 : IntegrableAtZeroWord w)
    (hw1 : IntegrableAtOneWord (confluenceWordPositions z) w) :
    Tendsto (fun l => truncatedSignedIteratedIntegral (movingPositions z) l w (1 - l))
      (𝓝[>] (0 : ℝ)) (𝓝 (signedIteratedIntegral (confluenceWordPositions z) w 1)) := by
  rw [← movingPositions_eq_confluenceWordPositions] at hw1 ⊢
  exact tendsto_truncatedSignedIteratedIntegral_moving hz w hw0 hw1

end ZagierMZV

end

-- Stage7TruncUniform.lean
section

/- A uniform cutoff estimate from monotonicity of the positive kernels. -/

open Filter MeasureTheory Set
open scoped Interval Topology

namespace ZagierMZV

open ZagierConfluence (Word)

private noncomputable def cutoffPositive (p : ℕ → ℝ) (l : ℝ) : Word → ℝ → ℝ :=
  truncatedWordIntegral l (positivePositionKernel p)

private theorem cutoff_positiveKernel_nonneg {p : ℕ → ℝ} (hp : ∀ a ≠ 0, 1 ≤ p a)
    (a : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1) : 0 ≤ positivePositionKernel p a t := by
  by_cases ha : a = 0
  · simpa only [positivePositionKernel, if_pos ha] using inv_nonneg.mpr ht.1
  · simpa only [positivePositionKernel, if_neg ha] using
      inv_nonneg.mpr (sub_nonneg.mpr (ht.2.trans (hp a ha)))

private theorem cutoff_positiveKernel_le {p q : ℕ → ℝ} (hp : ∀ a ≠ 0, 1 ≤ p a)
    (hpq : ∀ a ≠ 0, p a ≤ q a) (a : ℕ) {t : ℝ} (ht : t < 1) :
    positivePositionKernel q a t ≤ positivePositionKernel p a t := by
  by_cases ha : a = 0
  · simp only [positivePositionKernel, if_pos ha, le_refl]
  · simpa only [positivePositionKernel, if_neg ha] using
      inv_anti₀ (sub_pos.mpr (ht.trans_le (hp a ha))) (sub_le_sub_right (hpq a ha) t)

private theorem cutoff_positiveIntegral_nonneg {p : ℕ → ℝ} (hp : ∀ a ≠ 0, 1 ≤ p a)
    (w : Word) {x : ℝ} (hx : x ∈ Icc 0 1) : 0 ≤ positivePositionIntegral p w x := by
  induction w generalizing x with
  | nil => exact zero_le_one
  | cons a w ih =>
    apply intervalIntegral.integral_nonneg hx.1
    intro t ht
    have ht' : t ∈ Icc 0 1 := ⟨ht.1, ht.2.trans hx.2⟩
    exact mul_nonneg (cutoff_positiveKernel_nonneg hp a ht') (ih ht')

private theorem cutoff_continuousOn_positiveKernel {p : ℕ → ℝ} (hp : ∀ a ≠ 0, 1 ≤ p a)
    {l u : ℝ} (hl : 0 < l) (hu : u < 1) (a : ℕ) :
    ContinuousOn (positivePositionKernel p a) (Icc l u) := by
  change ContinuousOn (fun t : ℝ => if a = 0 then t⁻¹ else (p a - t)⁻¹) (Icc l u)
  by_cases ha : a = 0
  · simp only [if_pos ha]
    exact continuous_id.continuousOn.inv₀ (fun t ht => (hl.trans_le ht.1).ne')
  · simp only [if_neg ha]
    exact (continuous_const.sub continuous_id).continuousOn.inv₀
      (fun t ht => (sub_pos.mpr (ht.2.trans_lt (hu.trans_le (hp a ha)))).ne')

private theorem truncatedSigned_eq_sign_mul_cutoffPositive {p : ℕ → ℝ} (hp0 : p 0 = 0)
    (l : ℝ) (w : Word) (x : ℝ) :
    truncatedSignedIteratedIntegral p l w x = (-1 : ℝ) ^ nonzeroLetters w * cutoffPositive p l w x := by
  induction w generalizing x with
  | nil => simp [truncatedSignedIteratedIntegral, truncatedWordIntegral, cutoffPositive, nonzeroLetters]
  | cons a w ih =>
    change (∫ t in l..x, (t - p a)⁻¹ * truncatedSignedIteratedIntegral p l w t) =
      (-1 : ℝ) ^ nonzeroLetters (a :: w) *
        (∫ t in l..x, positivePositionKernel p a t * cutoffPositive p l w t)
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    change (t - p a)⁻¹ * truncatedSignedIteratedIntegral p l w t =
      (-1 : ℝ) ^ nonzeroLetters (a :: w) * (positivePositionKernel p a t * cutoffPositive p l w t)
    rw [ih]
    cases a with
    | zero =>
      simp only [hp0, sub_zero, nonzeroLetters, positivePositionKernel, eq_self, if_true]
      ring
    | succ a =>
      simp only [nonzeroLetters, Nat.succ_ne_zero, positivePositionKernel, if_false, pow_succ]
      rw [show t - p (a + 1) = -(p (a + 1) - t) from by ring, inv_neg]
      ring

private theorem positivePositionIntegral_le_and_cutoff_error {p q : ℕ → ℝ}
    (hp : ∀ a ≠ 0, 1 ≤ p a) (hpq : ∀ a ≠ 0, p a ≤ q a)
    (w : Word) (hw0 : IntegrableAtZeroWord w) {x : ℝ} (hx : x ∈ Icc 0 1)
    (hw1 : x < 1 ∨ IntegrableAtOneWord p w) :
    positivePositionIntegral q w x ≤ positivePositionIntegral p w x ∧
      ∀ {l u : ℝ}, 0 < l → l ≤ u → u < 1 → u ≤ x →
        0 ≤ positivePositionIntegral q w x - cutoffPositive q l w u ∧
        positivePositionIntegral q w x - cutoffPositive q l w u ≤
          positivePositionIntegral p w x - cutoffPositive p l w u := by
  have hq : ∀ a ≠ 0, 1 ≤ q a := fun a ha => (hp a ha).trans (hpq a ha)
  induction w generalizing x with
  | nil => simp [positivePositionIntegral, cutoffPositive, truncatedWordIntegral]
  | cons a w ih =>
    let G (r : ℕ → ℝ) (t : ℝ) := positivePositionKernel r a t * positivePositionIntegral r w t
    let μ := (volume : Measure ℝ).restrict (Ioo 0 x)
    have hEp (ha : a ≠ 0) : x < 1 ∨ 1 < p a := by
      rcases hw1 with h | h
      · exact Or.inl h
      · exact Or.inr (h.resolve_left ha)
    have hEq (ha : a ≠ 0) : x < 1 ∨ 1 < q a :=
      (hEp ha).imp_right (fun h => h.trans_le (hpq a ha))
    have hiP : IntervalIntegrable (G p) volume 0 x :=
      intervalIntegrable_positive_outer hp hw0 hx hEp
    have hiQ : IntervalIntegrable (G q) volume 0 x :=
      intervalIntegrable_positive_outer hq hw0 hx hEq
    have htI (t : ℝ) (ht : t ∈ Ioo 0 x) : t ∈ Icc 0 1 := ⟨ht.1.le, ht.2.le.trans hx.2⟩
    have hGle (t : ℝ) (ht : t ∈ Ioo 0 x) : G q t ≤ G p t := by
      have ht1 := ht.2.trans_le hx.2
      exact mul_le_mul (cutoff_positiveKernel_le hp hpq a ht1)
        (ih hw0.tail (htI t ht) (Or.inl ht1)).1
        (cutoff_positiveIntegral_nonneg hq w (htI t ht))
        (cutoff_positiveKernel_nonneg hp a (htI t ht))
    refine ⟨intervalIntegral.integral_mono_on_of_le_Ioo hx.1 hiQ hiP hGle, ?_⟩
    intro l u hl hlu hu hux
    let F (r : ℕ → ℝ) (t : ℝ) := positivePositionKernel r a t * cutoffPositive r l w t
    let D (r : ℕ → ℝ) (t : ℝ) := G r t - (Ioo l u).indicator (F r) t
    have hsub : Ioo l u ⊆ Ioo 0 x := Ioo_subset_Ioo hl.le hux
    have hI (r : ℕ → ℝ) (hr : ∀ b ≠ 0, 1 ≤ r b) :
        Integrable ((Ioo l u).indicator (F r)) μ := by
      have hc : ContinuousOn (F r) (Icc l u) :=
        (cutoff_continuousOn_positiveKernel hr hl hu a).mul
          (continuousOn_truncatedWordIntegral hlu (cutoff_continuousOn_positiveKernel hr hl hu) w)
      change Integrable ((Ioo l u).indicator (F r)) (volume.restrict (Ioo 0 x))
      rw [integrable_indicator_iff measurableSet_Ioo]
      change Integrable (F r) ((volume.restrict (Ioo 0 x)).restrict (Ioo l u))
      rw [Measure.restrict_restrict_of_subset hsub]
      exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hDint (r : ℕ → ℝ) (hr : ∀ b ≠ 0, 1 ≤ r b)
        (hGi : IntervalIntegrable (G r) volume 0 x) : Integrable (D r) μ :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1).mp hGi).sub (hI r hr)
    have hDrep (r : ℕ → ℝ) (hr : ∀ b ≠ 0, 1 ≤ r b)
        (hGi : IntervalIntegrable (G r) volume 0 x) :
        (∫ t, D r t ∂μ) = positivePositionIntegral r (a :: w) x - cutoffPositive r l (a :: w) u := by
      change (∫ t, (G r t - (Ioo l u).indicator (F r) t) ∂μ) =
        (∫ t in 0..x, G r t) - (∫ t in l..u, F r t)
      rw [integral_sub ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1).mp hGi) (hI r hr),
        integral_indicator measurableSet_Ioo]
      change (∫ t in Ioo 0 x, G r t) - (∫ t, F r t ∂((volume.restrict (Ioo 0 x)).restrict (Ioo l u))) = _
      simp only [Measure.restrict_restrict_of_subset hsub, intervalIntegral.integral_of_le hx.1,
        intervalIntegral.integral_of_le hlu, integral_Ioc_eq_integral_Ioo]
    have hDorder (t : ℝ) (ht : t ∈ Ioo 0 x) : 0 ≤ D q t ∧ D q t ≤ D p t := by
      have ht' := htI t ht
      by_cases htlu : t ∈ Ioo l u
      · have hRep (r : ℕ → ℝ) : D r t =
            positivePositionKernel r a t * (positivePositionIntegral r w t - cutoffPositive r l w t) := by
          simp only [D, G, F, indicator_of_mem htlu, mul_sub]
        have ht1 := ht.2.trans_le hx.2
        obtain ⟨hQ0, hQP⟩ := (ih hw0.tail ht' (Or.inl ht1)).2 hl htlu.1.le ht1 le_rfl
        rw [hRep q, hRep p]
        exact ⟨mul_nonneg (cutoff_positiveKernel_nonneg hq a ht') hQ0,
          mul_le_mul (cutoff_positiveKernel_le hp hpq a ht1) hQP hQ0
            (cutoff_positiveKernel_nonneg hp a ht')⟩
      · have hRep (r : ℕ → ℝ) : D r t = G r t := by
          simp only [D, indicator_of_notMem htlu, sub_zero]
        rw [hRep q, hRep p]
        exact ⟨mul_nonneg (cutoff_positiveKernel_nonneg hq a ht')
          (cutoff_positiveIntegral_nonneg hq w ht'), hGle t ht⟩
    rw [← hDrep p hp hiP, ← hDrep q hq hiQ]
    exact ⟨setIntegral_nonneg measurableSet_Ioo (fun t ht => (hDorder t ht).1),
      setIntegral_mono_on (hDint q hq hiQ) (hDint p hp hiP) measurableSet_Ioo
        (fun t ht => (hDorder t ht).2)⟩

/-- Moving the nonzero poles farther away can only decrease the absolute cutoff error. -/
theorem norm_signedIteratedIntegral_sub_truncated_le_of_positions {p q : ℕ → ℝ}
    (hp0 : p 0 = 0) (hq0 : q 0 = 0) (hp : ∀ a ≠ 0, 1 ≤ p a)
    (hpq : ∀ a ≠ 0, p a ≤ q a)
    (w : Word) (hw0 : IntegrableAtZeroWord w) {x : ℝ} (hx : x ∈ Icc 0 1)
    (hw1 : x < 1 ∨ IntegrableAtOneWord p w) {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    (hu : u < 1) (hux : u ≤ x) :
    ‖signedIteratedIntegral q w x - truncatedSignedIteratedIntegral q l w u‖ ≤
      ‖signedIteratedIntegral p w x - truncatedSignedIteratedIntegral p l w u‖ := by
  obtain ⟨hQ0, hQP⟩ := (positivePositionIntegral_le_and_cutoff_error hp hpq w hw0 hx hw1).2
    hl hlu hu hux
  rw [signedIteratedIntegral_eq_sign_mul_positivePositionIntegral hp0,
    signedIteratedIntegral_eq_sign_mul_positivePositionIntegral hq0,
    truncatedSigned_eq_sign_mul_cutoffPositive hp0, truncatedSigned_eq_sign_mul_cutoffPositive hq0,
    ← mul_sub, ← mul_sub, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, one_mul, Real.norm_of_nonneg hQ0, Real.norm_of_nonneg (hQ0.trans hQP)]
  exact hQP

/-- On the entire ray of parameters at or above `α > 1`, a single cutoff controls the error. -/
theorem eventually_norm_truncatedSignedIteratedIntegral_moving_sub_lt {α : ℝ} (hα : 1 < α)
    (w : Word) (hw0 : IntegrableAtZeroWord w) (hw1 : IntegrableAtOneWord (movingPositions α) w)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ z ≥ α,
      ‖signedIteratedIntegral (movingPositions z) w 1 -
        truncatedSignedIteratedIntegral (movingPositions z) l w (1 - l)‖ < δ := by
  have h :=
    (tendsto_const_nhds (x := signedIteratedIntegral (movingPositions α) w 1)).sub
      (tendsto_truncatedSignedIteratedIntegral_moving hα w hw0 hw1)
  have hnorm : Tendsto (fun l => ‖signedIteratedIntegral (movingPositions α) w 1 -
      truncatedSignedIteratedIntegral (movingPositions α) l w (1 - l)‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using h.norm
  filter_upwards [hnorm.eventually (Iio_mem_nhds hδ), self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))]
    with l hlδ hl0 hlhalf
  change 0 < l at hl0
  change l < 1 / 2 at hlhalf
  intro z hz
  have hp (a : ℕ) (ha : a ≠ 0) : 1 ≤ movingPositions α a := by
    cases a with
    | zero => exact (ha rfl).elim
    | succ a => cases a <;> simp [movingPositions, hα.le]
  have hpq (a : ℕ) (_ : a ≠ 0) : movingPositions α a ≤ movingPositions z a := by
    cases a with
    | zero => exact le_rfl
    | succ a => cases a <;> simp [movingPositions, hz]
  have hle := norm_signedIteratedIntegral_sub_truncated_le_of_positions rfl rfl hp hpq w hw0
    (x := 1) (by norm_num) (Or.inr hw1) hl0 (show l ≤ 1 - l by linarith)
    (show 1 - l < 1 by linarith) (show 1 - l ≤ 1 by linarith)
  exact hle.trans_lt hlδ

/-- Cutoff removal is uniform on the parameter ray used in the derivative limit. -/
theorem tendstoUniformlyOn_truncatedSignedIteratedIntegral_moving {α : ℝ} (hα : 1 < α)
    (w : Word) (hw0 : IntegrableAtZeroWord w) (hw1 : IntegrableAtOneWord (movingPositions α) w) :
    TendstoUniformlyOn
      (fun l z => truncatedSignedIteratedIntegral (movingPositions z) l w (1 - l))
      (fun z => signedIteratedIntegral (movingPositions z) w 1) (𝓝[>] (0 : ℝ)) (Ioi α) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  filter_upwards [eventually_norm_truncatedSignedIteratedIntegral_moving_sub_lt hα w hw0 hw1 hδ]
    with l hl z hz
  simpa only [dist_eq_norm] using hl z (mem_Ioi.mp hz).le

end ZagierMZV

end

-- AnalyticStandardRelationsPart.lean
section

open Filter Set
open scoped Topology

namespace ZagierConfluence

open ZagierMZV

private theorem deleteLetter_preserves_last_at_one (a b left : ℕ) (w : Word)
    (hw : w.getLastD 0 ≠ 1) {c : ℤ} {v : Word}
    (hv : (c, v) ∈ deleteLetter a b left w) : v.getLastD 0 ≠ 1 := by
  induction w generalizing left c v with
  | nil => simp [deleteLetter] at hv
  | cons x w ih =>
    have ht : w.getLastD 0 ≠ 1 := by
      cases w with
      | nil => decide
      | cons y ys => simpa using hw
    simp only [deleteLetter, List.mem_append] at hv
    rcases hv with hp | hp
    · split at hp
      · simp at hp
      · simp only [List.mem_singleton, Prod.mk.injEq] at hp
        rw [hp.2]
        exact ht
    · obtain ⟨⟨d, u⟩, hm, hu⟩ := List.mem_map.mp hp
      cases hu
      cases u with
      | cons y ys => simpa using ih x ht hm
      | nil =>
        change x ≠ 1
        intro hx
        subst x
        have hlen := deleteLetter_length a b 1 w hm
        obtain ⟨y, rfl⟩ : ∃ y, w = [y] := by
          cases w with
          | nil => simp at hlen
          | cons y ys =>
            have hys : ys.length = 0 := by simpa using hlen.symm
            exact ⟨y, by simp [List.length_eq_zero_iff.mp hys]⟩
        simp [deleteLetter, edge_swap a b y 1] at hm

/-- The real iterated integral in the inner-to-outer word convention. -/
noncomputable def confluenceIntegral (w : Word) (z : ℝ) : ℝ :=
  signedIteratedIntegral (movingPositions z) w.reverse 1

theorem confluenceIntegral_reverse_integrableAtZero (w : Word) (hw : w.headD 1 ≠ 0) :
    IntegrableAtZeroWord w.reverse := by
  simpa only [IntegrableAtZeroWord, getLastD_reverse_eq_headD] using hw

theorem confluenceIntegral_reverse_integrableAtOne {z : ℝ} (hz : 1 < z)
    (w : Word) (hw : w.getLastD 0 ≠ 1) : IntegrableAtOneWord (movingPositions z) w.reverse := by
  rw [IntegrableAtOneWord, ← getLastD_reverse_eq_headD w.reverse, List.reverse_reverse]
  have ha : w.getLastD 0 = 0 ∨ 2 ≤ w.getLastD 0 := by omega
  rcases ha with h | h
  · exact Or.inl h
  · right
    obtain ⟨n, hn⟩ : ∃ n : ℕ, w.getLastD 0 = n + 2 := ⟨w.getLastD 0 - 2, by omega⟩
    rw [hn]
    exact hz

private theorem confluenceIntegral_atTop (w : Word) (hfirst : w.headD 1 ≠ 0)
    (hlast : w.getLastD 0 ≠ 1) :
    Tendsto (confluenceIntegral w) atTop (𝓝 (constWordEval (fun v => confluenceIntegral v 2) w)) := by
  have h₀ := confluenceIntegral_reverse_integrableAtZero w hfirst
  have h₁ := confluenceIntegral_reverse_integrableAtOne (by norm_num : 1 < (2 : ℝ)) w hlast
  rw [movingPositions_eq_confluenceWordPositions] at h₁
  change Tendsto (fun z => confluenceIntegral w z) _ _
  simpa only [confluenceIntegral, movingPositions_eq_confluenceWordPositions, constWordEval,
    List.all_reverse] using tendsto_signedIteratedIntegral_confluence_atTop w.reverse h₀ h₁

/-- The standard shuffle relation for the real iterated integral, conditional only on
the uniform cutoff approximation for the endpoint-integrable words. -/
theorem confluenceIntegral_standard_of_uniform_cutoff
    (hcut : ∀ (α : ℝ), 1 < α → ∀ u : Word, u.headD 1 ≠ 0 → u.getLastD 0 ≠ 1 →
      TendstoUniformlyOn (cutoffWordIntegral u) (confluenceIntegral u) (𝓝[>] (0 : ℝ)) (Ioi α))
    (w : Word) (hfirst : w.headD 1 ≠ 0) (hlast : w.getLastD 0 ≠ 1)
    (hletters : ∀ a ∈ w, a ≤ 2) {z : ℝ} (hz : 1 < z) :
    confluenceIntegral w z = weightedWordEval (fun v => confluenceIntegral v z) (phiShuffle w) := by
  refine eval_standardRelation_of_movingDeriv_and_atTop confluenceIntegral
    (fun v => confluenceIntegral v 2) ?_ (fun u hu0 hu1 _ => confluenceIntegral_atTop u hu0 hu1)
    w hfirst hlast hletters z hz
  intro u hu0 hu1 hu z hz
  let α := (1 + z) / 2
  have hα : 1 < α := by dsimp [α]; linarith
  have hαz : α < z := by dsimp [α]; linarith
  have hdeleted (b : ℕ) (c : ℤ) (v : Word) (hv : (c, v) ∈ deleteLetter 2 b 0 u) :=
    hcut α hα v (deleteLetter_preserves_head 2 b u hu0 hv)
      (deleteLetter_preserves_last_at_one 2 b 0 u hu1 hv)
  have hd := hasDerivAt_standard_deletion_of_uniform_cutoff confluenceIntegral hα hαz u hu
    (hcut α hα u hu0 hu1) (hdeleted 0) (hdeleted 1)
  simpa only [div_eq_mul_inv, mul_comm] using hd

/-- Standard shuffle relations for the real iterated-integral evaluation. -/
theorem confluenceIntegral_standard (w : Word) (hfirst : w.headD 1 ≠ 0)
    (hlast : w.getLastD 0 ≠ 1) (hletters : ∀ a ∈ w, a ≤ 2) {z : ℝ} (hz : 1 < z) :
    confluenceIntegral w z = weightedWordEval (fun v => confluenceIntegral v z) (phiShuffle w) := by
  refine confluenceIntegral_standard_of_uniform_cutoff ?_ w hfirst hlast hletters hz
  intro α hα u hu0 hu1
  exact tendstoUniformlyOn_truncatedSignedIteratedIntegral_moving hα u.reverse
    (confluenceIntegral_reverse_integrableAtZero u hu0)
    (confluenceIntegral_reverse_integrableAtOne hα u hu1)

end ZagierConfluence

end

-- TerminalSupportPart.lean
section

namespace ZagierConfluence
private theorem deleteLetter_eq_nil_of_absent {a left : ℕ} (ha : a ≠ 1)
    (w : Word) (hl : left ≠ a) (hw : a ∉ w) : deleteLetter a 0 left w = [] := by
  induction w generalizing left with
  | nil => rfl
  | cons x xs ih =>
    have hx : x ≠ a := fun h => hw (h ▸ List.mem_cons_self)
    have hxs : a ∉ xs := fun h => hw (List.mem_cons_of_mem x h)
    have hr : xs.head?.getD 1 ≠ a := by
      cases xs with
      | nil => exact ha.symm
      | cons y ys => exact fun h => hxs (h ▸ List.mem_cons_self)
    simp [deleteLetter, edge, hx, hr, hl, ih hx hxs]

/-- The deletion either occurs before the displayed 1 or acts on its
right-hand suffix with left endpoint 1. -/
private theorem deleteLetter_lift_terminal {a left : ℕ} {w p s : Word} {c : ℤ}
    (hm : (c, p ++ 1 :: s) ∈ deleteLetter a 0 left w) :
    ∃ p' s', w = p' ++ 1 :: s' ∧
      (s = s' ∨ ∃ d, (d, s) ∈ deleteLetter a 0 1 s') := by
  induction w generalizing left p s c with
  | nil => simp [deleteLetter] at hm
  | cons x xs ih =>
    simp only [deleteLetter, List.mem_append] at hm
    rcases hm with hm | hm
    · split at hm
      · simp at hm
      · simp only [List.mem_singleton, Prod.mk.injEq] at hm
        exact ⟨x :: p, s, congrArg (x :: ·) hm.2.symm, Or.inl rfl⟩
    · obtain ⟨⟨d, ys⟩, hys, heq⟩ := List.mem_map.mp hm
      have hy : x :: ys = p ++ 1 :: s := congrArg Prod.snd heq
      cases p with
      | nil =>
        have h := List.cons.inj hy
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[], xs, rfl, Or.inr ⟨d, hys⟩⟩
      | cons z p =>
        obtain ⟨_, hp⟩ := List.cons.inj hy
        obtain ⟨p', s', h, hs⟩ := ih (left := x) (p := p) (s := s) (hp ▸ hys)
        exact ⟨x :: p', s', congrArg (x :: ·) h, hs⟩

/-- After each occurrence of 1, the zero count exceeds the number of distinct
pending deletion labels that occur there. -/
private def SuffixReserve (labels : Finset ℕ) (w : Word) : Prop :=
  ∀ p s, w = p ++ 1 :: s → (s.toFinset ∩ labels).card < s.count 0

private theorem SuffixReserve.delete {a : ℕ} {labels : Finset ℕ} {w v : Word} {c : ℤ}
    (ha : a ≠ 1) (hn : a ∉ labels)
    (hw : SuffixReserve (insert a labels) w)
    (hm : (c, v) ∈ deleteLetter a 0 0 w) : SuffixReserve labels v := by
  intro p s hv
  subst v
  obtain ⟨p', s', hw', hdel⟩ := deleteLetter_lift_terminal hm
  have hreserve := hw p' s' hw'
  rcases hdel with rfl | ⟨d, hd⟩
  · have hsub : s.toFinset ∩ labels ⊆ s.toFinset ∩ insert a labels := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hs, hx⟩
      exact Finset.mem_inter.mpr ⟨hs, Finset.mem_insert_of_mem hx⟩
    exact (Finset.card_le_card hsub).trans_lt hreserve
  · have hsublist := deleteLetter_sublist a 0 1 s' hd
    have hcount := deleteLetter_count_zero a 0 1 s' hd
    have hpresent : a ∈ s' := by
      by_contra h
      rw [deleteLetter_eq_nil_of_absent ha s' ha.symm h] at hd
      simp at hd
    have hsub : s.toFinset ∩ labels ⊆ s'.toFinset ∩ insert a labels := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hs, hx⟩
      exact Finset.mem_inter.mpr
        ⟨List.mem_toFinset.mpr (hsublist.subset (List.mem_toFinset.mp hs)),
          Finset.mem_insert_of_mem hx⟩
    have hstrict : s.toFinset ∩ labels ⊂ s'.toFinset ∩ insert a labels := by
      refine (Finset.ssubset_iff_of_subset hsub).mpr ⟨a, ?_, ?_⟩
      · exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hpresent, Finset.mem_insert_self ..⟩
      · exact fun h => hn (Finset.mem_inter.mp h).2
    have hcard := Finset.card_lt_card hstrict
    omega

private theorem doubled_suffixReserve (w : Word) (h : ∀ a ∈ w, a ≠ 0)
    (labels : Finset ℕ) (hz : 0 ∉ labels) :
    SuffixReserve labels (w.flatMap (fun a => [a, 0])) := by
  intro p s hp
  induction w generalizing p s with
  | nil => simp at hp
  | cons x xs ih =>
    have hxs : ∀ a ∈ xs, a ≠ 0 := fun a ha => h a (List.mem_cons_of_mem x ha)
    change x :: 0 :: xs.flatMap (fun a => [a, 0]) = p ++ 1 :: s at hp
    cases p with
    | nil =>
      have hs : 0 :: xs.flatMap (fun a => [a, 0]) = s := (List.cons.inj hp).2
      subst s
      have hcount := (doubled_support xs hxs).2.1
      have hsub : (0 :: xs.flatMap (fun a => [a, 0])).toFinset ∩ labels ⊆ xs.toFinset := by
        intro a ha
        have haz : a ≠ 0 := fun he => hz (he ▸ (Finset.mem_inter.mp ha).2)
        have hm := List.mem_toFinset.mp (Finset.mem_inter.mp ha).1
        simp only [List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false, haz, false_or] at hm
        obtain ⟨b, hb, rfl⟩ := hm
        exact List.mem_toFinset.mpr hb
      have hcard := (Finset.card_le_card hsub).trans (List.toFinset_card_le xs)
      simpa [hcount] using Nat.lt_succ_of_le hcard
    | cons y p =>
      have hp' : 0 :: xs.flatMap (fun a => [a, 0]) = p ++ 1 :: s := (List.cons.inj hp).2
      cases p with
      | nil => simp at hp'
      | cons z p => exact ih hxs p s (List.cons.inj hp').2

private theorem applyDeletions_suffixReserve (indices : List ℕ) (hn : indices.Nodup)
    (ts : Terms) (hts : ∀ d u, (d, u) ∈ ts →
      SuffixReserve ((indices.map (· + 2)).toFinset) u)
    {c : ℤ} {w : Word} (hw : (c, w) ∈ applyDeletionsWordSupport indices ts) :
    SuffixReserve ∅ w := by
  induction indices generalizing ts with
  | nil => simpa using hts c w hw
  | cons j js ih =>
    let ts' := linearMapTerms (deleteLetter (j + 2) 0 0) ts
    apply ih (List.nodup_cons.mp hn).2 ts' _ (show _ ∈ applyDeletionsWordSupport js ts' from hw)
    intro d u hu
    obtain ⟨d', u', e, ht, he⟩ := linearMapTerms_mem hu
    apply SuffixReserve.delete (a := j + 2) (by omega) _ _ he
    · intro hj
      obtain ⟨i, hi, hij⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
      exact (List.nodup_cons.mp hn).1 (show j ∈ js from (show i = j by omega) ▸ hi)
    · simpa using hts d' u' ht

private theorem map_min_two_lift_terminal {w p s : Word}
    (h : w.map (fun a => min a 2) = p ++ 1 :: s) :
    ∃ p' s', w = p' ++ 1 :: s' ∧ s = s'.map (fun a => min a 2) := by
  induction w generalizing p s with
  | nil => simp at h
  | cons x xs ih =>
    cases p with
    | nil =>
      have h' : min x 2 :: xs.map (fun a => min a 2) = 1 :: s := h
      obtain ⟨h₁, h₂⟩ := List.cons.inj h'
      have hx : x = 1 := by omega
      exact ⟨[], xs, by simp [hx], h₂.symm⟩
    | cons y p =>
      have h' : min x 2 :: xs.map (fun a => min a 2) = y :: (p ++ 1 :: s) := h
      obtain ⟨p', s', he, hs⟩ := ih (List.cons.inj h').2
      exact ⟨x :: p', s', congrArg (x :: ·) he, hs⟩

/-- Any occurrence of 1 in a term of R(k) is followed by a zero. -/
theorem R_suffix_zero (k : List ℕ) {c : ℤ} {w p s : Word}
    (hw : (c, w) ∈ R k) (hs : w = p ++ 1 :: s) : 0 ∈ s := by
  simp only [R] at hw
  obtain ⟨⟨d, u⟩, hu, hu'⟩ := List.mem_map.mp hw
  have hu'' : u.map (fun a => min a 2) = w := congrArg Prod.snd hu'
  obtain ⟨p', s', he, hs'⟩ := map_min_two_lift_terminal (hu''.trans hs)
  have hreserve : SuffixReserve ∅ u := by
    apply applyDeletions_suffixReserve _ List.nodup_range _ _ hu
    intro b t ht
    obtain ⟨⟨e, v⟩, hv, hv'⟩ := List.mem_map.mp ht
    have hv'' : v.flatMap (fun a => [a, 0]) = t := congrArg Prod.snd hv'
    subst t
    have hlabels : ∀ a ∈ 1 :: (List.range ((k.map (· % 2)).sum + 1)).map (· + 2), a ≠ 0 := by
      intro a ha
      simp only [List.mem_cons, List.mem_map] at ha
      rcases ha with rfl | ⟨b, _, rfl⟩ <;> omega
    have hnz := (t01_support hlabels _ _ hv).2
    apply doubled_suffixReserve v hnz
    intro hz
    obtain ⟨a, _, ha⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    omega
  have hcount := hreserve p' s' he
  have hmem : 0 ∈ s' := List.count_pos_iff.mp (by simpa using hcount)
  rw [hs']
  exact List.mem_map.mpr ⟨0, hmem, rfl⟩

theorem R_terminal_zero (k : List ℕ) {c : ℤ} {w : Word}
    (hw : (c, w) ∈ R k) (h1 : 1 ∈ w) : 0 ∈ w.reverse.takeWhile (· != 1) := by
  have hr : 1 ∈ w.reverse := List.mem_reverse.mpr h1
  obtain ⟨s, p, hsplit, hn⟩ := List.eq_append_cons_of_mem hr
  have hrev : w = p.reverse ++ 1 :: s.reverse := by
    simpa [List.reverse_append, List.reverse_cons, List.append_assoc] using
      congrArg List.reverse hsplit
  have hz := R_suffix_zero k hw hrev
  rw [hsplit, List.takeWhile_append_of_pos (fun a ha => by
    have hw : a ≠ 1 := fun h => hn (h ▸ ha)
    simpa using hw)]
  simpa using hz

private theorem exists_trailing_twos_of_suffix_zero (w : Word)
    (hw : ∀ a ∈ w, a ≤ 2)
    (hzero : ∀ p s, w = p ++ 1 :: s → 0 ∈ s) :
    ∃ u n, w = u ++ List.replicate n 2 ∧ (u = [] ∨ u.getLastD 2 = 0) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[], 0, rfl, Or.inl rfl⟩
  | append_singleton xs a ih =>
    by_cases h₂ : a = 2
    · subst a
      have hxs : ∀ b ∈ xs, b ≤ 2 := fun b hb => hw b (List.mem_append_left _ hb)
      have hzs : ∀ p s, xs = p ++ 1 :: s → 0 ∈ s := by
        intro p s h
        have hs := hzero p (s ++ [2]) (by simp [h, List.append_assoc])
        simpa using hs
      obtain ⟨u, n, hu, hend⟩ := ih hxs hzs
      refine ⟨u, n + 1, ?_, hend⟩
      rw [hu, List.replicate_succ', List.append_assoc]
    · have h₁ : a ≠ 1 := by
        rintro rfl
        exact List.not_mem_nil (hzero xs [] rfl)
      have ha := hw a (by simp)
      have h₀ : a = 0 := by omega
      subst a
      exact ⟨xs ++ [0], 0, by simp, Or.inr (by simp)⟩

/-- The factor before the trailing auxiliary letters is empty or has first
letter different from 0 and last letter 0. -/
theorem R_trailing_twos_admissible (k : List ℕ) (hk : ∀ a ∈ k, 0 < a)
    {c : ℤ} {w : Word} (hw : (c, w) ∈ R k) :
    ∃ u n, w = u ++ List.replicate n 2 ∧ (∀ a ∈ u, a ≤ 2) ∧
      (u = [] ∨ u.headD 0 ≠ 0 ∧ u.getLastD 2 = 0) := by
  obtain ⟨hchain, _, _, halphabet⟩ := R_support k hk hw
  obtain ⟨u, n, heq, hlast⟩ :=
    exists_trailing_twos_of_suffix_zero w halphabet (fun _ _ hs => R_suffix_zero k hw hs)
  refine ⟨u, n, heq, fun a ha => halphabet a (heq ▸ List.mem_append_left _ ha), ?_⟩
  rcases hlast with rfl | hlast
  · exact Or.inl rfl
  · have happ : NoAdjacentZeros ((0 :: u) ++ List.replicate n 2) := by
      simpa only [List.cons_append, ← heq] using hchain
    have h := (List.isChain_append.mp happ).1
    right
    refine ⟨?_, hlast⟩
    cases u with
    | nil => simp at hlast
    | cons a u => exact h.rel.resolve_left (by simp)

end ZagierConfluence

end

-- MZVMixedProjection.lean
section

/- Mixed endpoint estimates retaining the original labels of the word. -/

open MeasureTheory Set

namespace ZagierMZV

private theorem projection_measurable_positivePositionKernel (p : ℕ → ℝ) (a : ℕ) :
    Measurable (positivePositionKernel p a) := by
  change Measurable (fun t : ℝ => if a = 0 then t⁻¹ else (p a - t)⁻¹)
  by_cases ha : a = 0 <;> simp only [ha, if_true, if_false] <;> fun_prop

private theorem projection_positivePositionKernel_nonneg {p : ℕ → ℝ} {a : ℕ} {t : ℝ}
    (hp : a ≠ 0 → 1 ≤ p a) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ positivePositionKernel p a t := by
  by_cases ha : a = 0
  · simpa only [positivePositionKernel, ha, if_true] using inv_nonneg.mpr ht0
  · simpa only [positivePositionKernel, ha, if_false] using
      inv_nonneg.mpr (sub_nonneg.mpr (ht1.trans (hp ha)))

private theorem projection_positivePositionKernel_antitone {p q : ℕ → ℝ} {a : ℕ} {t : ℝ}
    (hp : a ≠ 0 → 1 ≤ p a) (hpq : a ≠ 0 → p a ≤ q a) (ht1 : t < 1) :
    positivePositionKernel q a t ≤ positivePositionKernel p a t := by
  by_cases ha : a = 0
  · simp [positivePositionKernel, ha]
  · simpa only [positivePositionKernel, ha, if_false] using
      inv_anti₀ (sub_pos.mpr (ht1.trans_le (hp ha))) (sub_le_sub_right (hpq ha) t)

private theorem projection_positiveWordIntegral_cons_eq (a : ℕ) (w : List ℕ) (x : ℝ) :
    positiveWordIntegral (a :: w) x =
      ∫ t in 0..x, positivePositionKernel binaryPositions a t * positiveWordIntegral w t := by
  cases a <;> simp [positiveWordIntegral, positivePositionKernel, binaryPositions]

private theorem projection_positivePositionIntegral_cons_compare {p q : ℕ → ℝ}
    (hp : ∀ a ≠ 0, 1 ≤ p a) (hpq : ∀ a ≠ 0, p a ≤ q a) {a : ℕ} {w : List ℕ}
    {x : ℝ} (hx : x ∈ Icc 0 1)
    (hBin : IntervalIntegrable (fun t => positivePositionKernel binaryPositions a t * positiveWordIntegral w t)
      volume 0 x)
    (hw : ∀ t ∈ Ioo 0 x, 0 ≤ positivePositionIntegral q w t ∧
      positivePositionIntegral q w t ≤ positivePositionIntegral p w t ∧
      positivePositionIntegral p w t ≤ positiveWordIntegral w t) :
    0 ≤ positivePositionIntegral q (a :: w) x ∧
      positivePositionIntegral q (a :: w) x ≤ positivePositionIntegral p (a :: w) x ∧
      positivePositionIntegral p (a :: w) x ≤ positiveWordIntegral (a :: w) x := by
  let fq := fun t => positivePositionKernel q a t * positivePositionIntegral q w t
  let fp := fun t => positivePositionKernel p a t * positivePositionIntegral p w t
  let fb := fun t => positivePositionKernel binaryPositions a t * positiveWordIntegral w t
  have horder (t : ℝ) (ht : t ∈ Ioo 0 x) : 0 ≤ fq t ∧ 0 ≤ fp t ∧ fq t ≤ fp t ∧ fp t ≤ fb t := by
    obtain ⟨hwq, hwqp, hwpb⟩ := hw t ht
    have hwp := hwq.trans hwqp
    have hlt := ht.2.trans_le hx.2
    have hq0 := projection_positivePositionKernel_nonneg (fun h => (hp a h).trans (hpq a h)) ht.1.le hlt.le
    have hp0 := projection_positivePositionKernel_nonneg (hp a) ht.1.le hlt.le
    have hBinOne : a ≠ 0 → 1 ≤ binaryPositions a := by intro h; simp [binaryPositions, h]
    have hb0 := projection_positivePositionKernel_nonneg hBinOne ht.1.le hlt.le
    have hqp := projection_positivePositionKernel_antitone (hp a) (hpq a) hlt
    have hpb := projection_positivePositionKernel_antitone hBinOne (fun h => by simpa [binaryPositions, h] using hp a h) hlt
    exact ⟨mul_nonneg hq0 hwq, mul_nonneg hp0 hwp, mul_le_mul hqp hwqp hwq hp0,
      mul_le_mul hpb hwpb hwp hb0⟩
  have hIntP : IntervalIntegrable fp volume 0 x := by
    refine hBin.mono_fun' ((projection_measurable_positivePositionKernel p a).mul
      (measurable_positivePositionIntegral p w)).aestronglyMeasurable ?_
    rw [uIoc_of_le hx.1, ← restrict_Ioo_eq_restrict_Ioc]
    apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro t ht
    exact (Real.norm_of_nonneg (horder t ht).2.1).trans_le (horder t ht).2.2.2
  have hIntQ : IntervalIntegrable fq volume 0 x := by
    refine hIntP.mono_fun' ((projection_measurable_positivePositionKernel q a).mul
      (measurable_positivePositionIntegral q w)).aestronglyMeasurable ?_
    rw [uIoc_of_le hx.1, ← restrict_Ioo_eq_restrict_Ioc]
    apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro t ht
    exact (Real.norm_of_nonneg (horder t ht).1).trans_le (horder t ht).2.2.1
  simp only [positivePositionIntegral, projection_positiveWordIntegral_cons_eq]
  refine ⟨?_,
    intervalIntegral.integral_mono_on_of_le_Ioo hx.1 hIntQ hIntP fun t ht => (horder t ht).2.2.1,
    intervalIntegral.integral_mono_on_of_le_Ioo hx.1 hIntP hBin fun t ht => (horder t ht).2.2.2⟩
  rw [intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_nonneg measurableSet_Ioo fun t ht => (horder t ht).1

private theorem projection_positivePositionIntegral_binary (w : List ℕ) (x : ℝ) :
    positivePositionIntegral binaryPositions w x = positiveWordIntegral w x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => rw [positivePositionIntegral, projection_positiveWordIntegral_cons_eq]; simp only [ih]

def binaryWordProjection (w : List ℕ) : List ℕ := w.map fun a => if a = 0 then 0 else 1

private theorem positiveWordIntegral_project (w : List ℕ) (x : ℝ) :
    positiveWordIntegral w x = positiveWordIntegral (binaryWordProjection w) x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => cases a <;> simp [binaryWordProjection, positiveWordIntegral, ih]

theorem positivePositionIntegral_compare_of_projection {p q : ℕ → ℝ}
    (hp : ∀ a ≠ 0, 1 ≤ p a) (hpq : ∀ a ≠ 0, p a ≤ q a) (w : List ℕ)
    (a : ℕ) (rest : List ℕ) (ha : 0 < a) (hrest : ∀ s ∈ rest, 0 < s)
    (hw : binaryWordProjection w = mzvIntegralWord (a :: rest))
    {x : ℝ} (hx : x ∈ Icc 0 1) (hInterior : a = 1 → x < 1) :
    0 ≤ positivePositionIntegral q w x ∧
      positivePositionIntegral q w x ≤ positivePositionIntegral p w x ∧
      positivePositionIntegral p w x ≤ positiveWordIntegral w x := by
  induction w generalizing a rest x with
  | nil => simp [positivePositionIntegral, positiveWordIntegral]
  | cons b w ih =>
      by_cases h : a = 1
      · subst a
        change (if b = 0 then 0 else 1) :: binaryWordProjection w = 1 :: mzvIntegralWord rest at hw
        obtain ⟨hb, htail⟩ := List.cons.inj hw
        have hb0 : b ≠ 0 := by intro hb0; simp [hb0] at hb
        apply projection_positivePositionIntegral_cons_compare hp hpq hx
        · simpa only [positivePositionKernel, hb0, if_false, binaryPositions,
            positiveWordIntegral_project w, htail] using
            intervalIntegrable_inv_one_sub_mul_positiveWordIntegral rest hrest ⟨hx.1, hInterior rfl⟩
        · intro t ht
          cases rest with
          | nil =>
              have hn : w = [] := List.map_eq_nil_iff.mp htail
              subst w
              simp [positivePositionIntegral, positiveWordIntegral]
          | cons c rest =>
              exact ih c rest (hrest c List.mem_cons_self)
                (fun s hs => hrest s (List.mem_cons_of_mem _ hs)) htail
                ⟨ht.1.le, ht.2.le.trans hx.2⟩ (fun _ => ht.2.trans_le hx.2)
      · have hb : 0 < a - 1 := by omega
        have hrep : List.replicate (a - 1) (0 : ℕ) = 0 :: List.replicate (a - 1 - 1) 0 := by
          calc
            _ = List.replicate ((a - 1 - 1) + 1) 0 := congrArg (fun k => List.replicate k 0) (by omega)
            _ = _ := rfl
        have hword : mzvIntegralWord (a :: rest) = 0 :: mzvIntegralWord ((a - 1) :: rest) := by
          simp only [mzvIntegralWord, hrep, List.cons_append]
        rw [hword] at hw
        change (if b = 0 then 0 else 1) :: binaryWordProjection w =
          0 :: mzvIntegralWord ((a - 1) :: rest) at hw
        obtain ⟨hbz, htail⟩ := List.cons.inj hw
        have hb0 : b = 0 := by by_contra hb0; simp [hb0] at hbz
        apply projection_positivePositionIntegral_cons_compare hp hpq hx
        · simpa only [positivePositionKernel, hb0, eq_self, if_true,
            positiveWordIntegral_project w, htail] using
            intervalIntegrable_inv_mul_positiveWordIntegral (a - 1) rest hb hrest hx
        · intro t ht
          exact ih (a - 1) rest hb hrest htail ⟨ht.1.le, ht.2.le.trans hx.2⟩ (fun _ => ht.2.trans_le hx.2)

theorem abs_signedIteratedIntegral_mixed_of_projection_le {p : ℕ → ℝ} (hp0 : p 0 = 0)
    {z : ℝ} (hz : 1 < z) (hp : ∀ a ≠ 0, p a ∈ Icc 1 z) (w : List ℕ)
    (a : ℕ) (rest : List ℕ) (ha : 2 ≤ a) (hrest : ∀ s ∈ rest, 0 < s)
    (hw : binaryWordProjection w = mzvIntegralWord (a :: rest)) :
    |signedIteratedIntegral binaryPositions w 1 - signedIteratedIntegral p w 1| ≤
      Real.sqrt (z - 1) * ∑' n : ℕ, (n + 1 : ℝ) ^ (1 / 2 : ℝ) * zetaSeriesCoeff a rest n := by
  let q := fun a : ℕ => if a = 0 then 0 else z
  have hq0 : q 0 = 0 := by simp [q]
  have hbin0 : binaryPositions 0 = 0 := by simp [binaryPositions]
  have hz0 : 0 < z := zero_lt_one.trans hz
  have hx : 1 / z ∈ Ico (0 : ℝ) 1 :=
    ⟨(one_div_pos.mpr hz0).le, by simpa only [one_div] using inv_lt_one_of_one_lt₀ hz⟩
  have hcomp := positivePositionIntegral_compare_of_projection (p := p) (q := q)
    (fun a ha => (hp a ha).1) (fun a ha => by simpa only [q, ha, if_false] using (hp a ha).2)
    w a rest (by omega) hrest hw (x := 1) (by norm_num) (fun h => by omega)
  have hLower : positivePositionIntegral q w 1 = zetaSeries a rest (1 / z) := by
    have h := signedIteratedIntegral_all_nonzero_at w hz0.ne' 1
    change signedIteratedIntegral q w 1 = _ at h
    rw [signedIteratedIntegral_eq_sign_mul_positivePositionIntegral hq0,
      signedIteratedIntegral_eq_sign_mul_positivePositionIntegral hbin0,
      projection_positivePositionIntegral_binary,
      positiveWordIntegral_project w, hw,
      positiveWordIntegral_mzvIntegralWord a rest (by omega) hrest hx] at h
    exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) h
  have hUpper : positiveWordIntegral w 1 = multiZeta (a :: rest) := by
    rw [positiveWordIntegral_project w, hw, positiveWordIntegral_mzvIntegralWord_one a rest ha hrest]
  have hbound : Real.sqrt (1 - 1 / z) ≤ Real.sqrt (z - 1) := by
    apply Real.sqrt_le_sqrt
    rw [show 1 - 1 / z = (z - 1) / z by field_simp [hz0.ne']]
    exact div_le_self (sub_nonneg.mpr hz.le) hz.le
  rw [signedIteratedIntegral_eq_sign_mul_positivePositionIntegral hbin0,
    signedIteratedIntegral_eq_sign_mul_positivePositionIntegral hp0,
    projection_positivePositionIntegral_binary,
    ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (sub_nonneg.mpr hcomp.2.2)]
  calc
    _ ≤ positiveWordIntegral w 1 - positivePositionIntegral q w 1 := sub_le_sub_left hcomp.2.1 _
    _ = multiZeta (a :: rest) - zetaSeries a rest (1 / z) := by rw [hUpper, hLower]
    _ ≤ |multiZeta (a :: rest) - zetaSeries a rest (1 / z)| := le_abs_self _
    _ ≤ Real.sqrt (1 - 1 / z) * ∑' n : ℕ, (n + 1 : ℝ) ^ (1 / 2 : ℝ) * zetaSeriesCoeff a rest n :=
      abs_multiZeta_sub_zetaSeries_le ha hrest ⟨hx.1, hx.2.le⟩
    _ ≤ _ := mul_le_mul_of_nonneg_right hbound
      (tsum_nonneg fun n => mul_nonneg (by positivity) (zetaSeriesCoeff_nonneg a rest n))

theorem abs_signedIteratedIntegral_one_z_of_projection_le {z : ℝ} (hz : 1 < z) (w : List ℕ)
    (a : ℕ) (rest : List ℕ) (ha : 2 ≤ a) (hrest : ∀ s ∈ rest, 0 < s)
    (hw : binaryWordProjection w = mzvIntegralWord (a :: rest)) :
    |signedIteratedIntegral binaryPositions w 1 -
      signedIteratedIntegral (fun b : ℕ => if b = 0 then 0 else if b = 1 then 1 else z) w 1| ≤
      Real.sqrt (z - 1) * ∑' n : ℕ, (n + 1 : ℝ) ^ (1 / 2 : ℝ) * zetaSeriesCoeff a rest n := by
  apply abs_signedIteratedIntegral_mixed_of_projection_le (by simp) hz _ w a rest ha hrest hw
  intro b hb
  by_cases h : b = 1 <;> simp [hb, h, hz.le]

end ZagierMZV

end

-- RepeatedKernelIntegral.lean
section

/- Repeated copies of a letter to the right of the interval. -/

open MeasureTheory

namespace ZagierMZV

open ZagierConfluence

private theorem shuffle_singleton_replicate (a n : ℕ) :
    shuffle [a] (List.replicate n a) = List.replicate (n + 1) (List.replicate (n + 1) a) := by
  induction n with
  | zero => simp [integral_shuffle_nil_right]
  | succ n ih =>
    change shuffle (a :: []) (a :: List.replicate n a) =
      List.replicate (n + 2) (a :: a :: List.replicate n a)
    rw [integral_shuffle_cons_cons, integral_shuffle_nil_left, ih, List.map_replicate]
    rfl

private theorem integrableAtZeroWord_replicate {a : ℕ} (ha : a ≠ 0) (n : ℕ) :
    IntegrableAtZeroWord (List.replicate n a) := by
  induction n with
  | zero => simp [IntegrableAtZeroWord]
  | succ n ih =>
    cases n with
    | zero => simp [IntegrableAtZeroWord, ha]
    | succ n => exact ih

private theorem integrableAtOneWord_replicate {p : ℕ → ℝ} {a : ℕ} (ha : 1 < p a) (n : ℕ) :
    IntegrableAtOneWord p (List.replicate n a) := by
  cases n with
  | zero => exact Or.inl rfl
  | succ n => exact Or.inr ha

theorem signedIteratedIntegral_one_letter {p : ℕ → ℝ} {a : ℕ} (ha : 1 < p a) :
    signedIteratedIntegral p [a] 1 = Real.log (1 - (p a)⁻¹) := by
  have h := intervalIntegral.integral_comp_sub_right (a := 0) (b := 1)
    (f := fun t : ℝ => t⁻¹) (p a)
  simp only [signedIteratedIntegral, mul_one]
  rw [h, integral_inv_of_neg (by linarith) (by linarith)]
  congr 1
  field_simp [show p a ≠ 0 by linarith]
  ring

/-- The normalized power of the one-letter integral comes from shuffle multiplicities. -/
theorem signedIteratedIntegral_replicate_one {p : ℕ → ℝ} (hp0 : p 0 = 0)
    (hp : ∀ a ≠ 0, 1 ≤ p a) {a : ℕ} (hpa : 1 < p a) (n : ℕ) :
    signedIteratedIntegral p (List.replicate n a) 1 =
      Real.log (1 - (p a)⁻¹) ^ n / (n.factorial : ℝ) := by
  have ha : a ≠ 0 := by
    intro e
    subst a
    linarith
  let J := fun w => signedIteratedIntegral p w 1
  let c := Real.log (1 - (p a)⁻¹)
  change J (List.replicate n a) = c ^ n / (n.factorial : ℝ)
  induction n with
  | zero => simp [J, signedIteratedIntegral]
  | succ n ih =>
    have hprod := signedIteratedIntegral_shuffle_one hp0 hp [a] (List.replicate n a)
      (integrableAtZeroWord_replicate ha 1) (integrableAtZeroWord_replicate ha n)
      (integrableAtOneWord_replicate hpa 1) (integrableAtOneWord_replicate hpa n)
    change J [a] * J (List.replicate n a) =
      ((shuffle [a] (List.replicate n a)).map J).sum at hprod
    rw [shuffle_singleton_replicate, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, ih, show J [a] = c from signedIteratedIntegral_one_letter hpa] at hprod
    have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    refine (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1)))).2 ?_
    calc
      _ = ((↑(n + 1) : ℝ) * J (List.replicate (n + 1) a)) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        ring
      _ = (c * (c ^ n / (n.factorial : ℝ))) * (n.factorial : ℝ) := by
        rw [← hprod]
      _ = _ := by
        rw [pow_succ]
        field_simp

end ZagierMZV

end

-- EndpointRate.lean
section

/- The mixed square-root bound for all admissible words. -/

open Set

namespace ZagierMZV

open ZagierConfluence (Word)

/-- For an admissible word, the specialization error has a square-root bound whose
constant depends only on the word. Each nonzero position can move independently. -/
theorem signedIteratedIntegral_mixed_endpoint_rate (w : Word)
    (hw0 : IntegrableAtZeroWord w) (hw1 : w.headD 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, 1 < z → ∀ p : ℕ → ℝ, p 0 = 0 →
      (∀ a ≠ 0, p a ∈ Icc 1 z) →
      |signedIteratedIntegral binaryPositions w 1 - signedIteratedIntegral p w 1| ≤
        Real.sqrt (z - 1) * C := by
  cases w with
  | nil =>
    exact ⟨0, le_rfl, by simp [signedIteratedIntegral]⟩
  | cons b w =>
    have hb : b = 0 := hw1
    subst b
    obtain ⟨k, hkpos, hkword⟩ := mzvIntegralWord_toBinary (0 :: w) hw0
    have hkproj : mzvIntegralWord k = binaryWordProjection (0 :: w) := hkword
    cases k with
    | nil => simp [mzvIntegralWord, binaryWordProjection] at hkproj
    | cons a rest =>
      have ha := hkpos a List.mem_cons_self
      have hrest : ∀ b ∈ rest, 0 < b := fun b hb => hkpos b (List.mem_cons_of_mem _ hb)
      have ha2 : 2 ≤ a := by
        by_contra h
        have ha1 : a = 1 := by omega
        subst a
        simp [mzvIntegralWord, binaryWordProjection] at hkproj
      refine ⟨∑' n : ℕ, (n + 1 : ℝ) ^ (1 / 2 : ℝ) * zetaSeriesCoeff a rest n,
        tsum_nonneg (fun n => mul_nonneg (by positivity)
        (zetaSeriesCoeff_nonneg a rest n)), ?_⟩
      intro z hz p hp0 hp
      exact abs_signedIteratedIntegral_mixed_of_projection_le hp0 hz hp (0 :: w)
        a rest ha2 hrest hkproj.symm

end ZagierMZV

end

-- RegularizationPolynomial.lean
section

/- The finite polynomial expansion for right shuffle regularization. -/

open scoped BigOperators

namespace ZagierConfluence

/-- Evaluate a signed list of words, counting every interleaving. -/
def regularizationEval (L : Word → ℝ) (terms : Terms) : ℝ :=
  (terms.map fun (c, w) => (c : ℝ) * L w).sum

private theorem regularizationEval_append (L : Word → ℝ) (s t : Terms) :
    regularizationEval L (s ++ t) = regularizationEval L s + regularizationEval L t := by
  simp [regularizationEval]

private theorem regularizationEval_flatMap {α : Type*} (L : Word → ℝ) (s : List α)
    (t : α → Terms) : regularizationEval L (s.flatMap t) =
      (s.map fun a => regularizationEval L (t a)).sum := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [regularizationEval_append, ih]

private theorem regularizationEval_map_smul (L : Word → ℝ) (s : List Word) (c : ℤ) :
    regularizationEval L (s.map (c, ·)) = (c : ℝ) * (s.map L).sum := by
  induction s with
  | nil => simp [regularizationEval]
  | cons w s ih =>
    simp only [regularizationEval, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, mul_add]

private theorem regularization_sum_range (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem regularization_tail_count (u : Word) (hu : u.getLast? ≠ some 2) (n : ℕ) :
    (((u ++ List.replicate n 2).reverse).takeWhile (· == 2)).length = n := by
  have hp : u.reverse.takeWhile (· == 2) = [] := by
    rw [List.getLast?_eq_head?_reverse] at hu
    cases hrev : u.reverse with
    | nil => rfl
    | cons a us =>
      rw [hrev] at hu
      have ha : a ≠ 2 := fun h => hu (congrArg some h)
      have hb : (a == 2) = false := Bool.eq_false_of_not_eq_true fun h => ha (beq_iff_eq.mp h)
      simp [List.takeWhile, hb]
  rw [List.reverse_append, List.reverse_replicate,
    List.takeWhile_append_of_pos (fun a ha => by rw [List.eq_of_mem_replicate ha]; rfl)]
  simp [hp]

theorem regularization_take (u : Word) {n i : ℕ} (hi : i ≤ n) :
    (u ++ List.replicate n 2).take ((u ++ List.replicate n 2).length - i) =
      u ++ List.replicate (n - i) 2 := by
  have hsplit : u ++ List.replicate n 2 =
      (u ++ List.replicate (n - i) 2) ++ List.replicate i 2 := by
    simp only [List.append_assoc, ← List.replicate_add, Nat.sub_add_cancel hi]
  rw [hsplit]
  apply List.take_left'
  simp
  omega

/-- The actual regularization formula is convolution with the negative divided powers. -/
theorem regularizationEval_append_twos (L : Word → ℝ) (t : ℝ) (u : Word)
    (hu : u.getLast? ≠ some 2)
    (hshuffle : ∀ m i : ℕ,
      ((shuffle (u ++ List.replicate m 2) (List.replicate i 2)).map L).sum =
        L (u ++ List.replicate m 2) * (t ^ i / (i.factorial : ℝ))) (n : ℕ) :
    regularizationEval L (regularize (u ++ List.replicate n 2)) =
      ∑ i ∈ Finset.range (n + 1),
        L (u ++ List.replicate (n - i) 2) * ((-t) ^ i / (i.factorial : ℝ)) := by
  simp only [regularize, regularization_tail_count u hu, regularizationEval_flatMap,
    regularizationEval_map_smul, regularization_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  rw [regularization_take u (Finset.mem_range_succ_iff.mp hi), hshuffle]
  push_cast
  rw [← neg_one_mul t, mul_pow]
  ring

private theorem regularization_coeff_mul_exp (f : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk f * PowerSeries.rescale t (PowerSeries.exp ℝ)) =
      ∑ i ∈ Finset.range (n + 1), f (n - i) * (t ^ i / (i.factorial : ℝ)) := by
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  simp [PowerSeries.coeff_rescale, div_eq_mul_inv, mul_comm, mul_left_comm]

/-- Shuffle evaluation of a word is a finite polynomial in the evaluation of the last letter.
Its constant coefficient is the evaluation of the actual `regularize` list. -/
theorem eval_append_twos_polynomial (L : Word → ℝ) (t : ℝ) (u : Word)
    (hu : u.getLast? ≠ some 2)
    (hshuffle : ∀ m i : ℕ,
      ((shuffle (u ++ List.replicate m 2) (List.replicate i 2)).map L).sum =
        L (u ++ List.replicate m 2) * (t ^ i / (i.factorial : ℝ))) (n : ℕ) :
    L (u ++ List.replicate n 2) = ∑ i ∈ Finset.range (n + 1),
      (regularizationEval L (regularize (u ++ List.replicate (n - i) 2)) /
        (i.factorial : ℝ)) * t ^ i := by
  let f (m : ℕ) := L (u ++ List.replicate m 2)
  let g (m : ℕ) := regularizationEval L (regularize (u ++ List.replicate m 2))
  have hg : PowerSeries.mk g = PowerSeries.mk f * PowerSeries.rescale (-t) (PowerSeries.exp ℝ) := by
    ext m
    rw [PowerSeries.coeff_mk, regularization_coeff_mul_exp]
    exact regularizationEval_append_twos L t u hu hshuffle m
  have hc : PowerSeries.rescale (-t) (PowerSeries.exp ℝ) *
      PowerSeries.rescale t (PowerSeries.exp ℝ) = 1 := by
    simpa using PowerSeries.exp_mul_exp_eq_exp_add (-t) t
  have hfg : PowerSeries.mk g * PowerSeries.rescale t (PowerSeries.exp ℝ) = PowerSeries.mk f := by
    rw [hg, mul_assoc, hc, mul_one]
  have h := congrArg (PowerSeries.coeff n) hfg
  rw [regularization_coeff_mul_exp, PowerSeries.coeff_mk] at h
  change f n = ∑ i ∈ Finset.range (n + 1), (g (n - i) / (i.factorial : ℝ)) * t ^ i
  rw [← h]
  apply Finset.sum_congr rfl
  intro i hi
  ring

private theorem sum_map_regularization_snoc_snoc (f : Word → ℝ) (u v : Word) (a b : ℕ) :
    ((shuffle (u ++ [a]) (v ++ [b])).map f).sum =
      ((shuffle u (v ++ [b])).map (fun w => f (w ++ [a]))).sum +
        ((shuffle (u ++ [a]) v).map (fun w => f (w ++ [b]))).sum := by
  have hrev (l r : Word) (g : Word → ℝ) :
      ((shuffle l r).map g).sum = ((shuffle l.reverse r.reverse).map (g ·.reverse)).sum := by
    simpa only [List.reverse_reverse] using
      (sum_map_shuffle_reverse g l.reverse r.reverse).symm
  rw [hrev (u ++ [a]) (v ++ [b]) f, show (u ++ [a]).reverse = a :: u.reverse by simp,
    show (v ++ [b]).reverse = b :: v.reverse by simp]
  simp only [integral_shuffle_cons_cons, List.map_append, List.sum_append, List.map_map,
    Function.comp_def, List.reverse_cons]
  rw [sum_map_shuffle_reverse (fun w => f (w ++ [a])),
    sum_map_shuffle_reverse (fun w => f (w ++ [b]))]
  simp

private def tailTwoTest (f : Word → ℝ) (w : Word) : ℝ :=
  if w.getLast? = some 2 then f w else 0

private theorem tailTwoTest_shuffle_replicate (f : Word → ℝ) (u : Word) (i : ℕ) :
    ((shuffle u (List.replicate i 2)).map (tailTwoTest f)).sum =
      (if u.getLast? = some 2 then
        ((shuffle u.dropLast (List.replicate i 2)).map (fun w => f (w ++ [2]))).sum else 0) +
      (if 0 < i then
        ((shuffle u (List.replicate (i - 1) 2)).map (fun w => f (w ++ [2]))).sum else 0) := by
  cases i with
  | zero =>
    cases u using List.reverseRecOn with
    | nil => simp [tailTwoTest, integral_shuffle_nil_left]
    | append_singleton u a =>
      by_cases ha : a = 2 <;> simp [ha, tailTwoTest, integral_shuffle_nil_right]
  | succ i =>
    have hrep : List.replicate (i + 1) (2 : ℕ) = List.replicate i 2 ++ [2] := by
      rw [← List.replicate_one, ← List.replicate_add]
    cases u using List.reverseRecOn with
    | nil => simp [hrep, tailTwoTest, integral_shuffle_nil_left]
    | append_singleton u a =>
      rw [hrep, sum_map_regularization_snoc_snoc]
      by_cases ha : a = 2 <;> simp [ha, tailTwoTest]

/-- In `regularize`, all signed terms ending in a trailing auxiliary letter cancel in
evaluation. The test function is arbitrary. -/
theorem regularizationEval_tailTwoTest (f : Word → ℝ) (u : Word)
    (hu : u.getLast? ≠ some 2) (n : ℕ) :
    regularizationEval (tailTwoTest f) (regularize (u ++ List.replicate n 2)) = 0 := by
  let p (i : ℕ) := u ++ List.replicate (n - i) 2
  let F (v r : Word) : ℝ := ((shuffle v r).map (fun w => f (w ++ [2]))).sum
  let G (i : ℕ) : ℝ := if 0 < i ∧ i ≤ n then
    (-1) ^ (i - 1) * F (p i) (List.replicate (i - 1) 2) else 0
  have hp (i : ℕ) (hi : i < n) : p i = p (i + 1) ++ [2] := by
    simp only [p, List.append_assoc, ← List.replicate_one, ← List.replicate_add]
    congr 2
    omega
  have hLeft (i : ℕ) (hi : i ≤ n) :
      (-1 : ℝ) ^ i * (if (p i).getLast? = some 2 then
        F (p i).dropLast (List.replicate i 2) else 0) = G (i + 1) := by
    by_cases h : i < n
    · have hl : (p i).getLast? = some 2 := by rw [hp i h]; simp
      have hd : (p i).dropLast = p (i + 1) := by rw [hp i h]; simp
      simp [hl, hd, G, show i + 1 ≤ n from h]
    · have hEq : i = n := by omega
      subst i
      simp [p, hu, G]
  have hRight (i : ℕ) (hi : i ≤ n) :
      (-1 : ℝ) ^ i * (if 0 < i then F (p i) (List.replicate (i - 1) 2) else 0) = -G i := by
    cases i with
    | zero => simp [G]
    | succ i => simp [G, hi, pow_succ, neg_mul]
  have hSum (m : ℕ) : (∑ i ∈ Finset.range m, (G (i + 1) - G i)) = G m - G 0 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  simp only [regularize, regularization_tail_count u hu, regularizationEval_flatMap,
    regularizationEval_map_smul, regularization_sum_range]
  trans ∑ i ∈ Finset.range (n + 1), (G (i + 1) - G i)
  · apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range_succ_iff.mp hi
    rw [regularization_take u hi', tailTwoTest_shuffle_replicate]
    push_cast
    change (-1 : ℝ) ^ i * ((if (p i).getLast? = some 2 then
      F (p i).dropLast (List.replicate i 2) else 0) +
      (if 0 < i then F (p i) (List.replicate (i - 1) 2) else 0)) = _
    rw [mul_add, hLeft i hi', hRight i hi', sub_eq_add_neg]
  · rw [hSum]
    simp [G]

theorem regularizationEval_remove_tailTwo (f : Word → ℝ) (u : Word)
    (hu : u.getLast? ≠ some 2) (n : ℕ) :
    regularizationEval f (regularize (u ++ List.replicate n 2)) =
      regularizationEval (fun w => if w.getLast? = some 2 then 0 else f w)
        (regularize (u ++ List.replicate n 2)) := by
  have hs (terms : Terms) : regularizationEval f terms =
      regularizationEval (fun w => if w.getLast? = some 2 then 0 else f w) terms +
        regularizationEval (tailTwoTest f) terms := by
    induction terms with
    | nil => simp [regularizationEval]
    | cons p terms ih =>
      rcases p with ⟨c, w⟩
      simp only [regularizationEval, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      by_cases hw : w.getLast? = some 2 <;> simp [tailTwoTest, hw] <;> ring
  rw [hs, regularizationEval_tailTwoTest f u hu n, add_zero]

end ZagierConfluence

end

-- PrefixTwosShuffle.lean
section

/- Shuffle support for taking the right regularized limit. -/

namespace ZagierConfluence

private theorem mem_shuffle_reverse {u v w : Word} (hw : w ∈ shuffle u v) :
    w.reverse ∈ shuffle u.reverse v.reverse := by
  let f (s : Word) : ℕ := if s = w.reverse then 1 else 0
  have hm : 1 ∈ (shuffle u v).map (fun s => f s.reverse) :=
    List.mem_map.mpr ⟨w, hw, by simp [f]⟩
  have hpos := List.sum_pos_iff_exists_pos_nat.mpr ⟨1, hm, by decide⟩
  rw [sum_map_shuffle_reverse f] at hpos
  obtain ⟨a, ha, hapos⟩ := List.sum_pos_iff_exists_pos_nat.mp hpos
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
  by_cases h : s = w.reverse
  · rwa [h] at hs
  · simp [f, h] at hapos

private def startsWithTwosThenZero : Word → Prop
  | [] => True
  | a :: w => a = 0 ∨ a = 2 ∧ startsWithTwosThenZero w

private theorem startsWithTwosThenZero_shuffle {u v w : Word}
    (hu : startsWithTwosThenZero u) (hv : startsWithTwosThenZero v)
    (hw : w ∈ shuffle u v) : startsWithTwosThenZero w := by
  induction u generalizing v w with
  | nil =>
    simp only [integral_shuffle_nil_left, List.mem_singleton] at hw
    rwa [hw]
  | cons a u ihu =>
    induction v generalizing w with
    | nil =>
      simp only [integral_shuffle_nil_right, List.mem_singleton] at hw
      rwa [hw]
    | cons b v ihv =>
      rw [integral_shuffle_cons_cons, List.mem_append] at hw
      rcases hw with hw | hw
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
        change a = 0 ∨ a = 2 ∧ startsWithTwosThenZero s
        rcases (show a = 0 ∨ a = 2 ∧ startsWithTwosThenZero u from hu) with h | ⟨h, ht⟩
        · exact Or.inl h
        · exact Or.inr ⟨h, ihu ht hv hs⟩
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
        change b = 0 ∨ b = 2 ∧ startsWithTwosThenZero s
        rcases (show b = 0 ∨ b = 2 ∧ startsWithTwosThenZero v from hv) with h | ⟨h, ht⟩
        · exact Or.inl h
        · exact Or.inr ⟨h, ihv ht hs⟩

private theorem startsWithTwosThenZero_of_alphabet (w : Word) (hw : ∀ a ∈ w, a = 0 ∨ a = 2) :
    startsWithTwosThenZero w := by
  induction w with
  | nil => trivial
  | cons a w ih =>
    change a = 0 ∨ a = 2 ∧ startsWithTwosThenZero w
    rcases hw a List.mem_cons_self with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, ih fun b hb => hw b (List.mem_cons_of_mem _ hb)⟩

private theorem startsWithTwosThenZero_exists (w : Word) (hw : startsWithTwosThenZero w) :
    ∃ n p, w = List.replicate n 2 ++ p ∧ p.headD 0 = 0 := by
  induction w with
  | nil => exact ⟨0, [], rfl, rfl⟩
  | cons a w ih =>
    rcases (show a = 0 ∨ a = 2 ∧ startsWithTwosThenZero w from hw) with rfl | ⟨rfl, ht⟩
    · exact ⟨0, 0 :: w, rfl, rfl⟩
    · obtain ⟨n, p, hp, hp0⟩ := ih ht
      exact ⟨n + 1, p, by simpa only [List.replicate_succ, List.cons_append] using congrArg (2 :: ·) hp, hp0⟩

/-- If the left factor ends in 0 and the right factor uses only 0 and 2, removing
the terminal auxiliary letters of every shuffle word leaves a word ending in 0.
The empty left factor and an empty remaining prefix are allowed. -/
theorem shuffle_exists_trailing_twos {u v w : Word}
    (hu : u.getLastD 0 = 0) (hv : ∀ a ∈ v, a = 0 ∨ a = 2)
    (hw : w ∈ shuffle u v) : ∃ p n, w = p ++ List.replicate n 2 ∧ p.getLastD 0 = 0 := by
  have hlo : u.reverse.headD 0 = 0 := by
    simpa only [List.getLastD_eq_getLast?, List.getLast?_eq_head?_reverse,
      ← List.headD_eq_head?_getD] using hu
  have hLeft : startsWithTwosThenZero u.reverse := by
    cases hrev : u.reverse with
    | nil => trivial
    | cons a u => exact Or.inl (by simpa only [hrev, List.headD_cons] using hlo)
  have hRight : startsWithTwosThenZero v.reverse :=
    startsWithTwosThenZero_of_alphabet v.reverse fun a ha => hv a (List.mem_reverse.mp ha)
  obtain ⟨n, p, hp, hp0⟩ := startsWithTwosThenZero_exists w.reverse
    (startsWithTwosThenZero_shuffle hLeft hRight (mem_shuffle_reverse hw))
  refine ⟨p.reverse, n, ?_, ?_⟩
  · simpa only [List.reverse_reverse, List.reverse_append, List.reverse_replicate] using
      congrArg List.reverse hp
  · simpa only [List.getLastD_eq_getLast?, List.getLast?_eq_head?_reverse,
      List.reverse_reverse, ← List.headD_eq_head?_getD] using hp0

end ZagierConfluence

end

-- TailRegularizationEndpoint.lean
section

/- Apply the finite trailing shuffle expansion to signed iterated integrals. -/

open Filter Set Asymptotics
open scoped BigOperators Topology

namespace ZagierConfluence

theorem shuffle_headD_preserves (P : ℕ → Prop) (d : ℕ) {u v w : Word}
    (hu : P (u.headD d)) (hv : P (v.headD d)) (hw : w ∈ shuffle u v) :
    P (w.headD d) := by
  cases u with
  | nil =>
    simp only [integral_shuffle_nil_left, List.mem_singleton] at hw
    rwa [hw]
  | cons a u =>
    cases v with
    | nil =>
      simp only [integral_shuffle_nil_right, List.mem_singleton] at hw
      rwa [hw]
    | cons b v =>
      rw [integral_shuffle_cons_cons, List.mem_append] at hw
      rcases hw with hw | hw
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
        exact hu
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
        exact hv

theorem shuffle_getLastD_preserves (P : ℕ → Prop) (d : ℕ) (hd : P d) {u v w : Word}
    (hu : P (u.getLastD d)) (hv : P (v.getLastD d)) (hw : w ∈ shuffle u v) :
    P (w.getLastD d) := by
  have htail : ∀ (a : ℕ) (l : Word), P ((a :: l).getLastD d) → P (l.getLastD d) := by
    intro a l h
    cases l with
    | nil => exact hd
    | cons b l => exact h
  induction u generalizing v w with
  | nil =>
    simp only [integral_shuffle_nil_left, List.mem_singleton] at hw
    rwa [hw]
  | cons a u ihu =>
    induction v generalizing w with
    | nil =>
      simp only [integral_shuffle_nil_right, List.mem_singleton] at hw
      rwa [hw]
    | cons b v ihv =>
      rw [integral_shuffle_cons_cons, List.mem_append] at hw
      rcases hw with hw | hw
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
        have h := ihu (htail a u hu) hv hs
        cases s with
        | nil =>
          exfalso
          simpa using (shuffle_perm_append hs).length_eq
        | cons c s => exact h
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
        have h := ihv (htail b v hv) hs
        cases s with
        | nil =>
          exfalso
          have hlen := (shuffle_perm_append hs).length_eq
          simp at hlen
        | cons c s => exact h

theorem append_twos_boundary (u : Word) (n : ℕ)
    (hfirst : u.headD 1 ≠ 0) (hlast : u.getLastD 0 = 0) :
    (u ++ List.replicate n 2).headD 1 ≠ 0 ∧
      (u ++ List.replicate n 2).getLastD 0 ≠ 1 := by
  constructor
  · cases u with
    | nil => cases n <;> simp only [List.nil_append, List.replicate_zero, List.replicate_succ,
        List.headD_nil, List.headD_cons] <;> decide
    | cons a u => exact hfirst
  · cases n with
    | zero => simpa only [List.replicate_zero, List.append_nil, hlast] using (by decide : (0 : ℕ) ≠ 1)
    | succ n =>
      rw [show List.replicate (n + 1) (2 : ℕ) = List.replicate n 2 ++ [2] by
        rw [← List.replicate_one, ← List.replicate_add]]
      simp

theorem append_twos_alphabet (u : Word) (n : ℕ) (hu : ∀ a ∈ u, a ≤ 2) :
    ∀ a ∈ u ++ List.replicate n 2, a ≤ 2 := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact hu a ha
  · exact (List.eq_of_mem_replicate ha).le

theorem regularize_append_twos_boundary {u w : Word} {n : ℕ} {c : ℤ}
    (hfirst : u.headD 1 ≠ 0) (hlast : u.getLastD 0 = 0) (hne : u.getLast? ≠ some 2)
    (h : (c, w) ∈ regularize (u ++ List.replicate n 2)) :
    w.headD 1 ≠ 0 ∧ w.getLastD 0 ≠ 1 := by
  simp only [regularize, regularization_tail_count u hne, List.mem_flatMap,
    List.mem_range, List.mem_map] at h
  obtain ⟨i, hi, s, hs, hsw⟩ := h
  obtain ⟨_, rfl⟩ := Prod.mk.inj hsw
  rw [regularization_take u (Nat.lt_succ_iff.mp hi)] at hs
  have hp := append_twos_boundary u (n - i) hfirst hlast
  have hq := append_twos_boundary [] i (by decide) rfl
  exact ⟨shuffle_headD_preserves (· ≠ 0) 1 hp.1 hq.1 hs,
    shuffle_getLastD_preserves (· ≠ 1) 0 (by decide) hp.2 hq.2 hs⟩

end ZagierConfluence

namespace ZagierMZV

open ZagierConfluence

/-- Positions of the two stationary letters and the trailing auxiliary letter. -/
def confluencePositions (z : ℝ) (a : ℕ) : ℝ :=
  if a = 0 then 0 else if a = 1 then 1 else z

noncomputable def confluenceWordIntegral (z : ℝ) (w : Word) : ℝ :=
  signedIteratedIntegral (confluencePositions z) w.reverse 1

private theorem confluencePositions_zero (z : ℝ) : confluencePositions z 0 = 0 := by
  simp [confluencePositions]

private theorem confluencePositions_nonzero {z : ℝ} (hz : 1 < z) :
    ∀ a ≠ 0, 1 ≤ confluencePositions z a := by
  intro a ha
  by_cases h : a = 1 <;> simp [confluencePositions, ha, h, hz.le]

private theorem confluenceWordIntegral_atZero {w : Word} (hw : w.headD 1 ≠ 0) :
    IntegrableAtZeroWord w.reverse := by
  simpa only [IntegrableAtZeroWord, List.getLastD_eq_getLast?, List.getLast?_eq_head?_reverse,
    List.reverse_reverse, ← List.headD_eq_head?_getD] using hw

private theorem confluenceWordIntegral_atOne {z : ℝ} (hz : 1 < z) {w : Word}
    (hw : w.getLastD 0 ≠ 1) : IntegrableAtOneWord (confluencePositions z) w.reverse := by
  change w.reverse.headD 0 = 0 ∨ 1 < confluencePositions z (w.reverse.headD 0)
  simp only [List.headD_eq_head?_getD, ← List.getLast?_eq_head?_reverse, ← List.getLastD_eq_getLast?]
  by_cases h : w.getLastD 0 = 0
  · exact Or.inl h
  · exact Or.inr (by simpa only [confluencePositions, h, hw, if_false] using hz)

theorem confluenceWordIntegral_shuffle {z : ℝ} (hz : 1 < z) (u v : Word)
    (hu0 : u.headD 1 ≠ 0) (hv0 : v.headD 1 ≠ 0)
    (hu1 : u.getLastD 0 ≠ 1) (hv1 : v.getLastD 0 ≠ 1) :
    ((shuffle u v).map (confluenceWordIntegral z)).sum =
      confluenceWordIntegral z u * confluenceWordIntegral z v := by
  exact (signedIteratedIntegral_shuffle_reverse_one (confluencePositions_zero z)
    (confluencePositions_nonzero hz) u v (confluenceWordIntegral_atZero hu0)
    (confluenceWordIntegral_atZero hv0) (confluenceWordIntegral_atOne hz hu1)
    (confluenceWordIntegral_atOne hz hv1)).symm

theorem confluenceWordIntegral_twos {z : ℝ} (hz : 1 < z) (n : ℕ) :
    confluenceWordIntegral z (List.replicate n 2) =
      Real.log (1 - 1 / z) ^ n / (n.factorial : ℝ) := by
  have hp : 1 < confluencePositions z 2 := by simpa [confluencePositions] using hz
  simpa [confluenceWordIntegral, confluencePositions, one_div] using
    signedIteratedIntegral_replicate_one (confluencePositions_zero z)
      (confluencePositions_nonzero hz) hp n

theorem confluenceWordIntegral_append_twos {z : ℝ} (hz : 1 < z) (u : Word)
    (hu0 : u.headD 1 ≠ 0) (hu1 : u.getLastD 0 = 0) (hne : u.getLast? ≠ some 2) (n : ℕ) :
    confluenceWordIntegral z (u ++ List.replicate n 2) = ∑ i ∈ Finset.range (n + 1),
      (regularizationEval (confluenceWordIntegral z) (regularize (u ++ List.replicate (n - i) 2)) /
        (i.factorial : ℝ)) * Real.log (1 - 1 / z) ^ i := by
  apply eval_append_twos_polynomial _ _ u hne _ n
  intro m i
  obtain ⟨hu0', hu1'⟩ := append_twos_boundary u m hu0 hu1
  obtain ⟨hv0, hv1⟩ := append_twos_boundary [] i (by decide) rfl
  simpa only [List.nil_append, confluenceWordIntegral_twos hz] using
    confluenceWordIntegral_shuffle hz (u ++ List.replicate m 2) (List.replicate i 2) hu0' hv0 hu1' hv1

/-- Admissible (unregularized) word evaluations approach the confluent evaluation with a
square-root error. -/
theorem confluenceWordIntegral_sub_isBigO (w : Word) (hw0 : w.headD 1 ≠ 0)
    (hw1 : w.getLastD 0 = 0) :
    (fun z => confluenceWordIntegral z w - confluenceWordIntegral 1 w)
      =O[𝓝[>] (1 : ℝ)] fun z => Real.sqrt (z - 1) := by
  have hwHead : w.reverse.headD 0 = 0 := by
    simpa only [List.headD_eq_head?_getD, ← List.getLast?_eq_head?_reverse,
      ← List.getLastD_eq_getLast?] using hw1
  obtain ⟨C, _, hC⟩ := signedIteratedIntegral_mixed_endpoint_rate w.reverse
    (confluenceWordIntegral_atZero hw0) hwHead
  have hb : confluencePositions 1 = binaryPositions := by
    funext b
    by_cases h : b = 0 <;> simp [confluencePositions, binaryPositions, h]
  apply IsBigO.of_bound C
  filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Set.Ioi 1)] with z hz
  have h := hC z (mem_Ioi.mp hz) (confluencePositions z) (confluencePositions_zero z) (by
    intro a ha
    by_cases h : a = 1 <;> simp [confluencePositions, ha, h, (mem_Ioi.mp hz).le])
  simpa only [confluenceWordIntegral, hb, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_sub_comm, mul_comm] using h

end ZagierMZV

end

-- ConfluenceConstant.lean
section

/- Constant-term extraction for a vanishing signed combination of mixed word integrals. -/

open Asymptotics Filter Set
open scoped BigOperators Topology

namespace ZagierConfluence

theorem regularizationEval_sub_isBigO {α : Type*} {l : Filter α} {g : α → ℝ}
    {L : α → Word → ℝ} {M : Word → ℝ} (terms : Terms)
    (h : ∀ c w, (c, w) ∈ terms → (fun x => L x w - M w) =O[l] g) :
    (fun x => regularizationEval (L x) terms - regularizationEval M terms) =O[l] g := by
  induction terms with
  | nil =>
    simp only [regularizationEval, List.map_nil, List.sum_nil, sub_self]
    exact isBigO_zero _ _
  | cons p terms ih =>
    rcases p with ⟨c, w⟩
    have hhead := (h c w List.mem_cons_self).const_mul_left (c : ℝ)
    have htail := ih fun d v hv => h d v (List.mem_cons_of_mem _ hv)
    simpa only [regularizationEval, List.map_cons, List.sum_cons, add_sub_add_comm, ← mul_sub]
      using hhead.add htail

theorem getLastD_zero_of_not_one_not_two (w : Word) (h : ∀ a ∈ w, a ≤ 2)
    (h1 : w.getLastD 0 ≠ 1) (h2 : w.getLast? ≠ some 2) : w.getLastD 0 = 0 := by
  cases e : w.getLast? with
  | none => simp [e]
  | some a =>
    have ha := h a (List.mem_of_getLast? e)
    have ha1 : a ≠ 1 := by simpa [e] using h1
    have ha2 : a ≠ 2 := fun ht => h2 (ht ▸ e)
    simp [e, show a = 0 by omega]

theorem getLast_ne_two_of_getLastD_zero {w : Word} (h : w.getLastD 0 = 0) :
    w.getLast? ≠ some 2 := by
  intro e
  simp [e] at h

private theorem eval_sum_polynomial {L : Word → ℝ} {A : ℕ → Word → ℝ} (t : ℝ)
    (terms : Terms) (s : Finset ℕ)
    (hL : ∀ c w, (c, w) ∈ terms → L w = ∑ i ∈ s, A i w * t ^ i) :
    regularizationEval L terms = ∑ i ∈ s, regularizationEval (A i) terms * t ^ i := by
  induction terms with
  | nil => simp [regularizationEval]
  | cons p terms ih =>
    rcases p with ⟨c, w⟩
    simp only [regularizationEval, List.map_cons, List.sum_cons]
    change (c : ℝ) * L w + regularizationEval L terms =
      ∑ i ∈ s, ((c : ℝ) * A i w + regularizationEval (A i) terms) * t ^ i
    rw [hL c w List.mem_cons_self, ih (fun d v hv => hL d v (List.mem_cons_of_mem _ hv)),
      Finset.mul_sum]
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc]

private noncomputable def regularizationPolyCoeff (L : Word → ℝ) (w : Word) (i : ℕ) : ℝ :=
  if i ≤ (w.reverse.takeWhile (· == 2)).length then
    regularizationEval L (regularize (w.take (w.length - i))) / (i.factorial : ℝ) else 0

theorem confluenceWordPolynomialCoeff_append_twos (L : Word → ℝ) (u : Word)
    (hne : u.getLast? ≠ some 2) (n i : ℕ) :
    regularizationPolyCoeff L (u ++ List.replicate n 2) i =
      if i ≤ n then regularizationEval L (regularize (u ++ List.replicate (n - i) 2)) /
        (i.factorial : ℝ) else 0 := by
  simp only [regularizationPolyCoeff, regularization_tail_count u hne]
  split
  · rw [regularization_take u ‹i ≤ n›]
  · rfl

end ZagierConfluence

namespace ZagierMZV

open ZagierConfluence

/-- In the actual regularized evaluation, coefficients of trailing `2` cancel before
the endpoint estimate is applied. -/
theorem confluenceWordIntegral_regularize_append_twos_isBigO (u : Word) (n : ℕ)
    (hu : ∀ a ∈ u, a ≤ 2) (hu0 : u.headD 1 ≠ 0) (hu1 : u.getLastD 0 = 0) :
    (fun z => regularizationEval (confluenceWordIntegral z) (regularize (u ++ List.replicate n 2)) -
      regularizationEval (confluenceWordIntegral 1) (regularize (u ++ List.replicate n 2)))
      =O[𝓝[>] (1 : ℝ)] fun z => Real.sqrt (z - 1) := by
  have hne := getLast_ne_two_of_getLastD_zero hu1
  have hmask (z : ℝ) := regularizationEval_remove_tailTwo (confluenceWordIntegral z) u hne n
  simp only [hmask]
  apply regularizationEval_sub_isBigO
  intro c w hw
  by_cases h2 : w.getLast? = some 2
  · simp only [h2, if_true, sub_self]
    exact isBigO_zero _ _
  have hbound := regularize_alphabet hw (append_twos_alphabet u n hu)
  obtain ⟨hw0, hw1⟩ := regularize_append_twos_boundary hu0 hu1 hne hw
  have hwEnd := getLastD_zero_of_not_one_not_two w hbound hw1 h2
  simpa only [h2, if_false] using confluenceWordIntegral_sub_isBigO w hw0 hwEnd

private theorem confluenceWordIntegral_polyCoeff_isBigO (u : Word) (n i : ℕ)
    (hu : ∀ a ∈ u, a ≤ 2) (hu0 : u.headD 1 ≠ 0) (hu1 : u.getLastD 0 = 0) :
    (fun z => regularizationPolyCoeff (confluenceWordIntegral z) (u ++ List.replicate n 2) i -
      regularizationPolyCoeff (confluenceWordIntegral 1) (u ++ List.replicate n 2) i)
      =O[𝓝[>] (1 : ℝ)] fun z => Real.sqrt (z - 1) := by
  have hne := getLast_ne_two_of_getLastD_zero hu1
  simp only [confluenceWordPolynomialCoeff_append_twos _ u hne]
  by_cases hi : i ≤ n
  · simp only [hi, if_true, div_eq_mul_inv, mul_comm _ (↑i.factorial : ℝ)⁻¹, ← mul_sub]
    exact (confluenceWordIntegral_regularize_append_twos_isBigO u (n - i) hu hu0 hu1).const_mul_left _
  · simp only [hi, if_false, sub_self]
    exact isBigO_zero _ _

private theorem confluenceWordIntegral_polynomial_sum {z : ℝ} (hz : 1 < z) (u : Word)
    (hu0 : u.headD 1 ≠ 0) (hu1 : u.getLastD 0 = 0) {n N : ℕ} (hN : n ≤ N) :
    confluenceWordIntegral z (u ++ List.replicate n 2) = ∑ i ∈ Finset.range (N + 1),
      regularizationPolyCoeff (confluenceWordIntegral z) (u ++ List.replicate n 2) i *
        Real.log (1 - 1 / z) ^ i := by
  have hne := getLast_ne_two_of_getLastD_zero hu1
  rw [confluenceWordIntegral_append_twos hz u hu0 hu1 hne n]
  simp only [confluenceWordPolynomialCoeff_append_twos _ u hne]
  refine (Finset.sum_congr rfl ?_).trans (Finset.sum_subset (Finset.range_mono (by omega)) ?_)
  · intro i hi
    rw [if_pos (Finset.mem_range_succ_iff.mp hi)]
  · intro i hi hin
    rw [if_neg (fun h => hin (Finset.mem_range_succ_iff.mpr h)), zero_mul]

/-- If the real integral of a finite mixed word relation eventually vanishes, its
regularized confluent evaluation is zero. Each input has an admissible prefix followed
by a possibly empty block of copies of the auxiliary letter. -/
theorem confluence_regularized_relation_zero (terms : Terms)
    (hwords : ∀ c w, (c, w) ∈ terms → ∃ u n, w = u ++ List.replicate n 2 ∧
      (∀ a ∈ u, a ≤ 2) ∧ u.headD 1 ≠ 0 ∧ u.getLastD 0 = 0)
    (hzero : ∀ᶠ z in 𝓝[>] (1 : ℝ), regularizationEval (confluenceWordIntegral z) terms = 0) :
    regularizationEval (fun w => regularizationEval (confluenceWordIntegral 1) (regularize w))
      terms = 0 := by
  let N := (terms.map fun (_, w) => w.length).sum
  have hN (c : ℤ) (w : Word) (hw : (c, w) ∈ terms) : w.length ≤ N := by
    have hm : w.length ∈ terms.map (fun (_, v) => v.length) := List.mem_map.mpr ⟨(c, w), hw, rfl⟩
    exact List.le_sum_of_mem hm
  let A (i : ℕ) (z : ℝ) :=
    regularizationEval (fun w => regularizationPolyCoeff (confluenceWordIntegral z) w i) terms
  have hError (i : ℕ) : (fun z => A i z - A i 1) =O[𝓝[>] (1 : ℝ)] fun z => Real.sqrt (z - 1) := by
    apply regularizationEval_sub_isBigO
    intro c w hw
    obtain ⟨u, n, rfl, hu, hu0, hu1⟩ := hwords c w hw
    exact confluenceWordIntegral_polyCoeff_isBigO u n i hu hu0 hu1
  have hEventually : ∀ᶠ z in 𝓝[>] (1 : ℝ),
      ∑ i ∈ Finset.range (N + 1), A i z * Real.log (1 - 1 / z) ^ i = 0 := by
    filter_upwards [hzero, self_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioi 1)] with z hz0 hz
    have he := ZagierConfluence.eval_sum_polynomial (L := confluenceWordIntegral z)
      (A := fun i w => regularizationPolyCoeff (confluenceWordIntegral z) w i)
      (Real.log (1 - 1 / z)) terms (Finset.range (N + 1)) ?_
    · rwa [← he]
    · intro c w hw
      obtain ⟨u, n, rfl, _, hu0, hu1⟩ := hwords c w hw
      apply confluenceWordIntegral_polynomial_sum (mem_Ioi.mp hz) u hu0 hu1
      have h := hN c _ hw
      simp only [List.length_append, List.length_replicate] at h
      omega
  have hConstant := ZagierRegularization.coeff_eq_zero_of_log_sum_isBigO
    (fun i _ => hError i) hEventually 0 (by simp)
  simpa [A, ZagierConfluence.regularizationPolyCoeff] using hConstant

end ZagierMZV

end

-- ConfluenceApplicationPart.lean
section
/- Append this part after the admissible shuffle filter, trailing support for `R`,
and the regularized integral constant-term theorem. -/

open Filter Set
open scoped Topology

namespace ZagierConfluence

open ZagierMZV

theorem admissiblePhiShuffle_trailing_twos_support (w : Word)
    (hfirst : w.headD 1 ≠ 0) (hlast : w.getLastD 0 ≠ 1) {c : ℤ} {s : Word}
    (hm : (c, s) ∈ admissiblePhiShuffle w) :
    ∃ p n, s = p ++ List.replicate n 2 ∧ (∀ a ∈ p, a ≤ 2) ∧
      p.headD 1 ≠ 0 ∧ p.getLastD 0 = 0 := by
  obtain ⟨hs, hs0, _⟩ := admissiblePhiShuffle_support w hfirst hlast hm
  obtain ⟨⟨d, u, v⟩, hd, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨hd, _⟩ := List.mem_filter.mp hd
  obtain ⟨t, ht, he⟩ := List.mem_map.mp hm
  have ht' : t = s := congrArg Prod.snd he
  subst t
  obtain ⟨hu, _, hu1, hv⟩ := phiTensor_boundary_support _ _ hfirst hlast hd
  have hu0 : u.getLastD 0 = 0 := by
    cases e : u.getLast? with
    | none => simp [e]
    | some a =>
      have ha := hu a (List.mem_of_getLast? e)
      have ha1 : a ≠ 1 := by simpa [e] using hu1
      simp [e, show a = 0 by omega]
  obtain ⟨p, n, he, hpend⟩ := shuffle_exists_trailing_twos hu0 hv ht
  refine ⟨p, n, he, ?_, ?_, hpend⟩
  · intro a ha
    apply hs a
    rw [he]
    exact List.mem_append_left _ ha
  · cases p with
    | nil => decide
    | cons a p =>
      rw [he] at hs0
      exact hs0

theorem eval_regularized_phiShuffle (w : Word)
    (hw : ∃ u n, w = u ++ List.replicate n 2 ∧ (∀ a ∈ u, a ≤ 2) ∧
      u.headD 1 ≠ 0 ∧ u.getLastD 0 = 0)
    (hstandard : ∀ z > 1, confluenceWordIntegral z w =
      weightedWordEval (confluenceWordIntegral z) (phiShuffle w)) :
    regularizationEval (confluenceWordIntegral 1) (regularize w) =
      weightedWordEval (fun v => regularizationEval (confluenceWordIntegral 1) (regularize v))
        (phiShuffle w) := by
  obtain ⟨u, n, hword, hu, hu0, hu1⟩ := hw
  have hb : w.headD 1 ≠ 0 ∧ w.getLastD 0 ≠ 1 := by
    rw [hword]
    exact append_twos_boundary u n hu0 hu1
  obtain ⟨hfirst, hlast⟩ := hb
  let t : Terms := [(1, w)] ++ (admissiblePhiShuffle w).map (fun p => ((-1) * p.1, id p.2))
  have heval (L : Word → ℝ) : regularizationEval L t =
      L w - weightedWordEval L (admissiblePhiShuffle w) := by
    change weightedWordEval L t = _
    dsimp only [t]
    rw [weightedEval_append, weightedEval_weightedMap L id (-1)]
    simp [weightedWordEval, sub_eq_add_neg]
  have hwords : ∀ c s, (c, s) ∈ t → ∃ p j, s = p ++ List.replicate j 2 ∧
      (∀ a ∈ p, a ≤ 2) ∧ p.headD 1 ≠ 0 ∧ p.getLastD 0 = 0 := by
    intro c s hm
    simp only [t, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm
    · have e : s = w := congrArg Prod.snd hm
      rw [e]
      exact ⟨u, n, hword, hu, hu0, hu1⟩
    · obtain ⟨⟨d, v⟩, hv, e⟩ := List.mem_map.mp hm
      have e' : v = s := congrArg Prod.snd e
      rw [← e']
      exact admissiblePhiShuffle_trailing_twos_support w hfirst hlast hv
  have hz : ∀ᶠ z in 𝓝[>] (1 : ℝ), regularizationEval (confluenceWordIntegral z) t = 0 := by
    filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioi 1)] with z hz
    rw [heval, eval_admissiblePhiShuffle w hfirst hlast]
    exact sub_eq_zero.mpr (hstandard z (mem_Ioi.mp hz))
  have h := confluence_regularized_relation_zero t hwords hz
  rw [heval, eval_admissiblePhiShuffle w hfirst hlast] at h
  exact sub_eq_zero.mp h

theorem eval_regularized_R_phiShuffle (k : List ℕ) (hk : ∀ a ∈ k, 0 < a)
    (hstandard : ∀ w, w.headD 1 ≠ 0 → w.getLastD 0 ≠ 1 → (∀ a ∈ w, a ≤ 2) →
      ∀ z > 1, confluenceWordIntegral z w =
        weightedWordEval (confluenceWordIntegral z) (phiShuffle w)) :
    weightedWordEval (fun w => regularizationEval (confluenceWordIntegral 1) (regularize w)) (R k) =
      weightedWordEval (fun w => regularizationEval (confluenceWordIntegral 1) (regularize w))
        (linearMapTerms phiShuffle (R k)) := by
  rw [weightedEval_linearMapTerms]
  apply weightedEval_congr
  intro c w hw
  obtain ⟨u, n, rfl, halphabet, hu⟩ := R_trailing_twos_admissible k hk hw
  have hfirst : u.headD 1 ≠ 0 := by
    rcases hu with rfl | ⟨h, _⟩
    · decide
    · cases u with
      | nil => decide
      | cons a u => exact h
  have hlast : u.getLastD 0 = 0 := by
    rcases hu with rfl | ⟨_, h⟩
    · rfl
    · cases e : u.getLast? <;> simp_all
  have hbound := append_twos_boundary u n hfirst hlast
  exact eval_regularized_phiShuffle _ ⟨u, n, rfl, halphabet, hfirst, hlast⟩
    (hstandard _ hbound.1 hbound.2 (append_twos_alphabet u n halphabet))

theorem confluenceWordIntegral_specialize (w : Word) :
    confluenceWordIntegral 1 (specialize w) = confluenceWordIntegral 1 w := by
  have hPos (a : ℕ) : confluencePositions 1 (if a = 2 then 1 else a) = confluencePositions 1 a := by
    by_cases h : a = 2 <;> simp [h, confluencePositions]
  have h (v : Word) (x : ℝ) : signedIteratedIntegral (confluencePositions 1) (specialize v) x =
      signedIteratedIntegral (confluencePositions 1) v x := by
    induction v generalizing x with
    | nil => rfl
    | cons a v ih =>
      simp only [specialize, List.map_cons, signedIteratedIntegral, hPos]
      simp only [specialize] at ih
      simp only [ih]
  simpa only [confluenceWordIntegral, specialize, ← List.map_reverse] using h w.reverse 1

theorem eval_lambdaRestricted_eq_regularize (w : Word) :
    weightedWordEval (confluenceWordIntegral 1) (lambdaRestricted w) =
      regularizationEval (confluenceWordIntegral 1) (regularize w) := by
  have h := weightedEval_weightedMap (confluenceWordIntegral 1) specialize 1 (regularize w)
  simp only [one_mul, Int.cast_one, Function.comp_def] at h
  rw [lambdaRestricted, h]
  change weightedWordEval _ _ = weightedWordEval _ _
  exact weightedEval_congr _ fun _ v _ => confluenceWordIntegral_specialize v

theorem eval_lambdaRestricted_R_phiShuffle (k : List ℕ) (hk : ∀ a ∈ k, 0 < a)
    (hstandard : ∀ w, w.headD 1 ≠ 0 → w.getLastD 0 ≠ 1 → (∀ a ∈ w, a ≤ 2) →
      ∀ z > 1, confluenceWordIntegral z w =
        weightedWordEval (confluenceWordIntegral z) (phiShuffle w)) :
    weightedWordEval (confluenceWordIntegral 1) (linearMapTerms lambdaRestricted (R k)) =
      weightedWordEval (confluenceWordIntegral 1)
        (linearMapTerms lambdaRestricted (linearMapTerms phiShuffle (R k))) := by
  simpa only [weightedEval_linearMapTerms, eval_lambdaRestricted_eq_regularize] using
    eval_regularized_R_phiShuffle k hk hstandard

end ZagierConfluence

end

-- RegularizedRelationPart.lean
section

namespace ZagierConfluence

open ZagierMZV

private theorem confluenceWordIntegral_eq (z : ℝ) (w : Word) :
    confluenceWordIntegral z w = confluenceIntegral w z := by
  rw [confluenceIntegral, movingPositions_eq_confluenceWordPositions]
  rfl

private theorem confluenceWordIntegral_standard (w : Word) (hfirst : w.headD 1 ≠ 0)
    (hlast : w.getLastD 0 ≠ 1) (hletters : ∀ a ∈ w, a ≤ 2) (z : ℝ) (hz : 1 < z) :
    confluenceWordIntegral z w = weightedWordEval (confluenceWordIntegral z) (phiShuffle w) := by
  have he : confluenceWordIntegral z = fun v => confluenceIntegral v z :=
    funext (confluenceWordIntegral_eq z)
  rw [he]
  exact confluenceIntegral_standard w hfirst hlast hletters hz

/-- The real constant term after specializing the moving letter to one. -/
theorem eval_regularized_R_phiShuffle_analytic (k : List ℕ) (hk : ∀ a ∈ k, 0 < a) :
    weightedWordEval (fun w => regularizationEval (confluenceWordIntegral 1) (regularize w)) (R k) =
      weightedWordEval (fun w => regularizationEval (confluenceWordIntegral 1) (regularize w))
        (linearMapTerms phiShuffle (R k)) := by
  exact eval_regularized_R_phiShuffle k hk confluenceWordIntegral_standard

/-- Equality of the two specialized, regularized real word evaluations for `R(k)`. -/
theorem eval_specialized_R_phiShuffle (k : List ℕ) (hk : ∀ a ∈ k, 0 < a) :
    weightedWordEval (confluenceWordIntegral 1) (linearMapTerms lambdaRestricted (R k)) =
      weightedWordEval (confluenceWordIntegral 1) (shufflePart k) := by
  exact eval_lambdaRestricted_R_phiShuffle k hk confluenceWordIntegral_standard

end ZagierConfluence

end

-- CoefficientEvaluationPart.lean
section

open scoped BigOperators

namespace ZagierConfluence

/-- Collect the coefficients of a linear word evaluation on any finite set containing
the words on which the evaluation is nonzero. -/
theorem weightedWordEval_eq_sum_coefficient (f : Word → ℝ) (terms : Terms) (s : Finset Word)
    (hs : ∀ c w, (c, w) ∈ terms → w ∉ s → f w = 0) :
    weightedWordEval f terms = ∑ w ∈ s, (coefficient terms w : ℝ) * f w := by
  induction terms with
  | nil => simp [weightedWordEval, coefficient]
  | cons P terms ih =>
    rcases P with ⟨c, u⟩
    have hsingle : (∑ w ∈ s, ((if u = w then c else 0 : ℤ) : ℝ) * f w) = (c : ℝ) * f u := by
      rw [Finset.sum_eq_single u]
      · simp
      · intro w _ hwu
        simp [Ne.symm hwu]
      · intro hu
        simp [hs c u List.mem_cons_self hu]
    change (c : ℝ) * f u + weightedWordEval f terms = _
    rw [ih (fun d w hw => hs d w (List.mem_cons_of_mem _ hw)), ← hsingle, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    simp only [coefficient, List.map_cons, List.sum_cons, Int.cast_add, add_mul]

end ZagierConfluence

end

section

/- Reflection of the outer-first ordered integration simplex. -/

open MeasureTheory Set
open scoped BigOperators

namespace ZagierMZV

/-- The ordered simplex in the convention where the outermost variable comes first. -/
def decreasingSimplex (n : ℕ) (l u : ℝ) : Set (Fin n → ℝ) :=
  {t | (∀ i, t i ∈ Ioo l u) ∧ StrictAnti t}

theorem measurableSet_decreasingSimplex (n : ℕ) (l u : ℝ) :
    MeasurableSet (decreasingSimplex n l u) := by
  let B := ⋂ i : Fin n, (fun t : Fin n → ℝ => t i) ⁻¹' Ioo l u
  let O := ⋂ i : Fin n, ⋂ j : {j : Fin n // i < j}, {t : Fin n → ℝ | t j < t i}
  have heq : decreasingSimplex n l u = B ∩ O := by
    ext t
    simp only [decreasingSimplex, mem_ofPred_eq, B, O, mem_inter_iff, mem_iInter, mem_preimage]
    exact and_congr_right (fun _ => ⟨fun h i j => h j.2, fun h i j hij => h i ⟨j, hij⟩⟩)
  rw [heq]
  exact (MeasurableSet.iInter (fun i => measurableSet_Ioo.preimage (measurable_pi_apply i))).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_lt (measurable_pi_apply j.1) (measurable_pi_apply i))

/-- A section at fixed outermost variable is the lower-dimensional ordered simplex. -/
theorem decreasingSimplex_cons_iff {n : ℕ} {l u t : ℝ} {v : Fin n → ℝ} :
    Fin.cons t v ∈ decreasingSimplex (n + 1) l u ↔
      t ∈ Ioo l u ∧ v ∈ decreasingSimplex n l t := by
  constructor
  · rintro ⟨hbox, horder⟩
    refine ⟨by simpa using hbox 0, ?_, ?_⟩
    · intro i
      exact ⟨by simpa using (hbox i.succ).1, by simpa using horder (Fin.succ_pos i)⟩
    · intro i j hij
      simpa using horder (Fin.succ_lt_succ_iff.mpr hij)
  · rintro ⟨ht, hbox, horder⟩
    constructor
    · intro i
      refine Fin.cases (by simpa using ht) ?_ i
      intro i
      simpa using And.intro (hbox i).1 ((hbox i).2.trans ht.2)
    · intro i j
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases (fun h => (lt_irrefl _ h).elim) ?_ j
        intro j _
        simpa using (hbox j).2
      · intro i
        refine Fin.cases (fun h => (not_lt_of_ge (Fin.zero_le _) h).elim) ?_ j
        intro j h
        simpa using horder (Fin.succ_lt_succ_iff.mp h)

/-- Reverse coordinates and reflect each about one half. -/
def reflectSimplex (n : ℕ) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
  MeasurableEquiv.arrowCongr' Fin.revPerm (MeasurableEquiv.subLeft (1 : ℝ))

@[simp] theorem reflectSimplex_apply {n : ℕ} (t : Fin n → ℝ) (i : Fin n) :
    reflectSimplex n t i = 1 - t i.rev := rfl

theorem measurePreserving_reflectSimplex (n : ℕ) : MeasurePreserving (reflectSimplex n) :=
  volume_preserving_arrowCongr' Fin.revPerm (MeasurableEquiv.subLeft (1 : ℝ))
    (Measure.measurePreserving_sub_left volume (1 : ℝ))

private theorem reflectSimplex_reflect {n : ℕ} (t : Fin n → ℝ) :
    reflectSimplex n (reflectSimplex n t) = t := by
  funext i
  simp

private theorem reflectSimplex_mem {n : ℕ} {a b : ℝ} {t : Fin n → ℝ}
    (ht : t ∈ decreasingSimplex n a b) :
    reflectSimplex n t ∈ decreasingSimplex n (1 - b) (1 - a) := by
  rcases ht with ⟨hbox, horder⟩
  constructor
  · intro i
    rw [reflectSimplex_apply]
    exact ⟨sub_lt_sub_left (hbox i.rev).2 1, sub_lt_sub_left (hbox i.rev).1 1⟩
  · intro i j hij
    rw [reflectSimplex_apply, reflectSimplex_apply]
    exact sub_lt_sub_left (horder (Fin.rev_lt_rev.mpr hij)) 1

theorem reflectSimplex_preimage {n : ℕ} (a b : ℝ) :
    reflectSimplex n ⁻¹' decreasingSimplex n (1 - b) (1 - a) = decreasingSimplex n a b := by
  ext t
  change reflectSimplex n t ∈ decreasingSimplex n (1 - b) (1 - a) ↔ t ∈ decreasingSimplex n a b
  constructor
  · intro ht
    simpa [reflectSimplex_reflect] using reflectSimplex_mem ht
  · exact reflectSimplex_mem

/-- Exact change of variables for the decreasing simplex with Lebesgue measure. -/
theorem integral_decreasingSimplex_reflection {n : ℕ} (a b : ℝ) (f : (Fin n → ℝ) → ℝ) :
    (∫ t in decreasingSimplex n a b, f (reflectSimplex n t)) =
      ∫ t in decreasingSimplex n (1 - b) (1 - a), f t := by
  rw [← reflectSimplex_preimage a b]
  exact (measurePreserving_reflectSimplex n).setIntegral_preimage_emb
    (reflectSimplex n).measurableEmbedding f _

private theorem signed_binary_product_reflection {n : ℕ} (letters : Fin n → ℕ)
    (hletters : ∀ i, letters i ≤ 1) (t : Fin n → ℝ) :
    (∏ i, (reflectSimplex n t i - (letters i : ℝ))⁻¹) =
      (-1 : ℝ) ^ n * ∏ i, (t i - ((1 - letters i.rev : ℕ) : ℝ))⁻¹ := by
  calc
    _ = ∏ i, (-1 : ℝ) * (t i.rev - ((1 - letters i : ℕ) : ℝ))⁻¹ := by
      apply Finset.prod_congr rfl
      intro i _
      rw [reflectSimplex_apply]
      have h : 1 - t i.rev - (letters i : ℝ) = -(t i.rev - ((1 - letters i : ℕ) : ℝ)) := by
        have h01 : letters i = 0 ∨ letters i = 1 := by have := hletters i; omega
        rcases h01 with hletter | hletter <;> simp [hletter]
      rw [h, inv_neg, neg_one_mul]
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      simpa only [Fin.revPerm_apply, Fin.rev_rev] using
        (Equiv.prod_comp Fin.revPerm (fun i => (t i - ((1 - letters i.rev : ℕ) : ℝ))⁻¹))

/-- Reflecting the signed binary product gives the reversed complemented word and
one negative sign per differential. -/
theorem signed_binary_decreasingSimplex_duality {n : ℕ} (a b : ℝ) (letters : Fin n → ℕ)
    (hletters : ∀ i, letters i ≤ 1) :
    (∫ t in decreasingSimplex n a b, ∏ i, (t i - ((1 - letters i.rev : ℕ) : ℝ))⁻¹) =
      (-1 : ℝ) ^ n * (∫ t in decreasingSimplex n (1 - b) (1 - a),
        ∏ i, (t i - (letters i : ℝ))⁻¹) := by
  have h := integral_decreasingSimplex_reflection a b
    (fun t => ∏ i, (t i - (letters i : ℝ))⁻¹)
  simp only [signed_binary_product_reflection letters hletters, integral_const_mul] at h
  rw [← h, ← mul_assoc, ← mul_pow]
  norm_num

end ZagierMZV

end

section

/- The compact nested integral and its outer-first decreasing-simplex integral. -/

open MeasureTheory Set
open scoped BigOperators Interval

namespace ZagierMZV

/-- Integration over the outermost coordinate gives the lower-dimensional simplex section. -/
theorem integral_decreasingSimplex_succ {n : ℕ} {l u : ℝ} (f : Fin (n + 1) → ℝ → ℝ)
    (hf : ∀ i, ContinuousOn (f i) (Icc l u)) :
    (∫ t in decreasingSimplex (n + 1) l u, ∏ i, f i (t i)) =
      ∫ t in Ioo l u, f 0 t * (∫ y in decreasingSimplex n l t, ∏ i, f i.succ (y i)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have he : MeasurePreserving e := volume_preserving_piFinSuccAbove _ 0
  have hes : MeasurePreserving e.symm := MeasurePreserving.symm e he
  have hesval (t : ℝ) (y : Fin n → ℝ) : e.symm (t,y) = Fin.cons t y := by
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.insertNth_zero']
  let P (t : Fin (n + 1) → ℝ) := ∏ i, f i (t i)
  let S := decreasingSimplex (n + 1) l u
  let J := S.indicator P
  have hS : MeasurableSet S := measurableSet_decreasingSimplex _ _ _
  let B := pi univ (fun _ : Fin (n + 1) => Icc l u)
  have hJ : Integrable J := by
    have hc : ContinuousOn P B := by
      apply continuousOn_finsetProd
      intro i _
      exact (hf i).comp (continuous_apply i).continuousOn
        (fun t ht => mem_univ_pi.mp ht i)
    have hsub : S ⊆ B := fun t ht => mem_univ_pi.mpr (fun i => Ioo_subset_Icc_self (ht.1 i))
    have hi := hc.integrableOn_compact (μ := (volume : Measure (Fin (n + 1) → ℝ)))
      (isCompact_univ_pi fun _ => isCompact_Icc)
    exact (integrable_indicator_iff hS).mpr (hi.mono_set hsub)
  have hjmeas : Integrable (J ∘ e.symm)
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
    hes.integrable_comp_of_integrable hJ
  change (∫ t in S, P t) = _
  rw [← integral_indicator hS, ← hes.integral_comp e.symm.measurableEmbedding J]
  change (∫ z, (J ∘ e.symm) z ∂((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))) = _
  rw [MeasureTheory.integral_prod _ hjmeas, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  refine ae_of_all _ (fun t => ?_)
  by_cases ht : t ∈ Ioo l u
  · rw [indicator_of_mem ht, ← integral_const_mul, ← integral_indicator (measurableSet_decreasingSimplex n l t)]
    apply integral_congr_ae
    refine ae_of_all _ (fun y => ?_)
    change J (e.symm (t,y)) =
      (decreasingSimplex n l t).indicator (fun y => f 0 t * ∏ i, f i.succ (y i)) y
    rw [hesval]
    have hsec : Fin.cons t y ∈ S ↔ y ∈ decreasingSimplex n l t :=
      decreasingSimplex_cons_iff.trans (and_iff_right ht)
    by_cases hy : y ∈ decreasingSimplex n l t
    · change S.indicator P (Fin.cons t y) = _
      rw [indicator_of_mem (hsec.mpr hy), indicator_of_mem hy]
      simp [P, Fin.prod_univ_succ]
    · change S.indicator P (Fin.cons t y) = _
      rw [indicator_of_notMem (fun h => hy (hsec.mp h)), indicator_of_notMem hy]
  · rw [indicator_of_notMem ht]
    calc
      _ = ∫ _ : Fin n → ℝ, (0 : ℝ) := by
        apply integral_congr_ae
        refine ae_of_all _ (fun y => ?_)
        change J (e.symm (t,y)) = 0
        rw [hesval]
        exact indicator_of_notMem (fun h => ht (decreasingSimplex_cons_iff.mp h).1) P
      _ = 0 := by simp

/-- A compact recursive word integral is the product integral over its ordered simplex. -/
theorem truncatedWordIntegral_ofFn_eq_decreasingSimplex {A : Type*} {n : ℕ} {l u : ℝ} (hlu : l ≤ u)
    (K : A → ℝ → ℝ) (hK : ∀ a, ContinuousOn (K a) (Icc l u)) (a : Fin n → A) :
    truncatedWordIntegral l K (List.ofFn a) u =
      ∫ t in decreasingSimplex n l u, ∏ i : Fin n, K (a i) (t i) := by
  induction n generalizing u with
  | zero =>
    have hS : decreasingSimplex 0 l u = univ := by
      ext t
      simp only [mem_univ, iff_true]
      exact ⟨fun i => i.elim0, fun {i _} _ => i.elim0⟩
    simp only [List.ofFn_zero, truncatedWordIntegral, hS, Measure.restrict_univ]
    rw [Measure.volume_pi_eq_dirac (fun i : Fin 0 => i.elim0)]
    simp
  | succ n ih =>
    rw [List.ofFn_succ, integral_decreasingSimplex_succ (fun i => K (a i)) (fun i => hK _)]
    change (∫ t in l..u, K (a 0) t * truncatedWordIntegral l K (List.ofFn fun i => a i.succ) t) = _
    rw [intervalIntegral.integral_of_le hlu, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    change K (a 0) t * truncatedWordIntegral l K (List.ofFn fun i => a i.succ) t =
      K (a 0) t * (∫ y in decreasingSimplex n l t, ∏ i, K (a i.succ) (y i))
    rw [ih ht.1.le (fun b => (hK b).mono (Icc_subset_Icc le_rfl ht.2.le))]

theorem truncatedWordIntegral_eq_decreasingSimplex {A : Type*} {l u : ℝ} (hlu : l ≤ u)
    (K : A → ℝ → ℝ) (hK : ∀ a, ContinuousOn (K a) (Icc l u)) (w : List A) :
    truncatedWordIntegral l K w u =
      ∫ t in decreasingSimplex w.length l u, ∏ i : Fin w.length, K (w.get i) (t i) := by
  simpa only [List.ofFn_get] using truncatedWordIntegral_ofFn_eq_decreasingSimplex hlu K hK w.get

end ZagierMZV

end

section

open Filter Set
open scoped BigOperators Topology

namespace ZagierMZV

private theorem binaryPositions_eq_cast {a : ℕ} (ha : a ≤ 1) :
    binaryPositions a = (a : ℝ) := by
  interval_cases a <;> norm_num [binaryPositions]

private theorem binaryReverseComplement_ofFn (w : List ℕ) :
    List.ofFn (fun i : Fin w.length => 1 - w.get i.rev) =
      w.reverse.map (fun a => 1 - a) := by
  apply List.ext_getElem
  · simp
  · intro n h₁ h₂
    have he : w.length - (n + 1) = w.length - 1 - n := by omega
    simp [List.getElem_reverse, Fin.rev, he]

private theorem binaryCutoff_duality (w : List ℕ) (hw : ∀ a ∈ w, a ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (hhalf : ε ≤ 1 / 2) :
    truncatedSignedIteratedIntegral binaryPositions ε (w.reverse.map (fun a => 1 - a)) (1 - ε) =
      (-1 : ℝ) ^ w.length * truncatedSignedIteratedIntegral binaryPositions ε w (1 - ε) := by
  have hle : ε ≤ 1 - ε := by linarith
  have hcont : ∀ a, ContinuousOn (fun t : ℝ => (t - binaryPositions a)⁻¹) (Icc ε (1 - ε)) := by
    intro a
    apply (continuous_id.sub continuous_const).continuousOn.inv₀
    intro t ht
    by_cases ha : a = 0
    · simpa [binaryPositions, ha] using (hε.trans_le ht.1).ne'
    · change (t - binaryPositions a) ≠ 0
      rw [binaryPositions, if_neg ha]
      exact (sub_neg.mpr (by linarith [ht.2])).ne
  have hletter (i : Fin w.length) : w.get i ≤ 1 := hw _ (List.get_mem _ _)
  have hcomp (i : Fin w.length) : binaryPositions (1 - w.get i.rev) =
      ((1 - w.get i.rev : ℕ) : ℝ) := binaryPositions_eq_cast (Nat.sub_le _ _)
  simp only [truncatedSignedIteratedIntegral]
  rw [← binaryReverseComplement_ofFn, truncatedWordIntegral_ofFn_eq_decreasingSimplex hle _ hcont,
    truncatedWordIntegral_eq_decreasingSimplex hle _ hcont]
  simp only [hcomp, fun i => binaryPositions_eq_cast (hletter i)]
  convert signed_binary_decreasingSimplex_duality ε (1 - ε) w.get hletter using 2 <;> ring_nf

private theorem tendsto_binaryCutoff (w : List ℕ) (hzero : w.getLastD 1 ≠ 0)
    (hone : w.headD 0 = 0) :
    Tendsto (fun ε => truncatedSignedIteratedIntegral binaryPositions ε w (1 - ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (signedIteratedIntegral binaryPositions w 1)) := by
  apply tendsto_truncatedSignedIteratedIntegral_of_cutoff (by simp [binaryPositions])
    (fun a ha => by simp [binaryPositions, ha]) w hzero zero_lt_one le_rfl
    (Or.inr (Or.inl hone))
  · have h : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with ε hε hhalf
    change 0 < ε at hε
    change ε < 1 / 2 at hhalf
    exact ⟨hε, by linarith, by linarith, by linarith⟩

/-- Reflection duality for the full signed binary iterated integral. -/
theorem signedIteratedIntegral_binary_duality (w : List ℕ) (hw : ∀ a ∈ w, a ≤ 1)
    (hzero : w.getLastD 1 ≠ 0) (hone : w.headD 0 = 0) :
    signedIteratedIntegral binaryPositions (w.reverse.map (fun a => 1 - a)) 1 =
      (-1 : ℝ) ^ w.length * signedIteratedIntegral binaryPositions w 1 := by
  have hdlast : (w.reverse.map (fun a => 1 - a)).getLastD 1 ≠ 0 := by
    have h : (w.reverse.map (fun a => 1 - a)).getLastD 1 = 1 - w.reverse.getLastD 0 :=
      List.getLastD_map (f := fun a : ℕ => 1 - a) (a := 0)
    rw [h, List.getLastD_eq_getLast?, List.getLast?_reverse, ← List.headD_eq_head?_getD, hone]
    decide
  have hdhead : (w.reverse.map (fun a => 1 - a)).headD 0 = 0 := by
    have hlast : w.getLastD 1 = 1 := by
      have hle : w.getLastD 1 ≤ 1 := by
        cases e : w.getLast? with
        | none => simp [List.getLastD_eq_getLast?, e]
        | some a =>
          rw [List.getLastD_eq_getLast?, e]
          exact hw _ (List.mem_of_getLast? e)
      omega
    have h : (w.reverse.map (fun a => 1 - a)).headD 0 = 1 - w.reverse.headD 1 :=
      List.headD_map (f := fun a : ℕ => 1 - a) (a := 1)
    rw [h, List.headD_eq_head?_getD, List.head?_reverse, ← List.getLastD_eq_getLast?, hlast]
  have h₁ := tendsto_binaryCutoff _ hdlast hdhead
  have h₂ := (tendsto_binaryCutoff w hzero hone).const_mul ((-1 : ℝ) ^ w.length)
  apply tendsto_nhds_unique h₁
  apply h₂.congr'
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with ε hε hh
  exact (binaryCutoff_duality w hw hε (le_of_lt hh)).symm

theorem confluenceWordIntegral_one_duality (w : List ℕ) (hw : ∀ a ∈ w, a < 2)
    (hhead : w.headD 1 = 1) (hlast : w.getLastD 0 = 0) :
    (-1 : ℝ) ^ w.length * confluenceWordIntegral 1 (w.reverse.map (fun a => 1 - a)) =
      confluenceWordIntegral 1 w := by
  have e : confluencePositions 1 = binaryPositions := by
    funext a
    simp [confluencePositions, binaryPositions]
  have hz : w.reverse.getLastD 1 ≠ 0 := by
    rw [List.getLastD_eq_getLast?, List.getLast?_reverse, ← List.headD_eq_head?_getD, hhead]
    decide
  have ho : w.reverse.headD 0 = 0 := by
    rw [List.headD_eq_head?_getD, List.head?_reverse, ← List.getLastD_eq_getLast?, hlast]
  have h := signedIteratedIntegral_binary_duality w.reverse
    (fun a ha => Nat.le_of_lt_succ (hw a (List.mem_reverse.mp ha))) hz ho
  simp only [List.reverse_reverse, List.length_reverse] at h
  rw [confluenceWordIntegral, confluenceWordIntegral, e, ← List.map_reverse, List.reverse_reverse,
    h, ← mul_assoc, ← mul_pow]
  norm_num

end ZagierMZV

end

section

/- Admissible support for the regularized Hirose relations. -/

namespace ZagierConfluence

private theorem headD_reverse_word (w : Word) (d : ℕ) :
    w.reverse.headD d = w.getLastD d := by
  simp only [List.getLastD_eq_getLast?, List.getLast?_eq_head?_reverse,
    ← List.headD_eq_head?_getD]

private theorem specialize_support {w : Word}
    (halphabet : ∀ a ∈ w, a ≤ 2) (hfirst : w.headD 1 ≠ 0) (hlast : w.getLastD 0 = 0) :
    (∀ a ∈ specialize w, a < 2) ∧ (specialize w).headD 1 = 1 ∧
      (specialize w).getLastD 0 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    have hb' := halphabet b hb
    split <;> omega
  · cases w with
    | nil => rfl
    | cons a w =>
      have ha := halphabet a List.mem_cons_self
      change a ≠ 0 at hfirst
      change (if a = 2 then 1 else a) = 1
      split <;> omega
  · unfold specialize
    change ((w.map (fun a => if a = 2 then 1 else a)).getLastD
      (if (0 : ℕ) = 2 then 1 else 0)) = 0
    rw [List.getLastD_map, hlast]
    decide

private theorem eval_lambdaRestricted_congr {u : Word} {n m : ℕ}
    (halphabet : ∀ a ∈ u, a ≤ 2) (hfirst : u.headD 1 ≠ 0) (hlast : u.getLastD 0 = 0)
    (hlen : (u ++ List.replicate n 2).length = m) (f g : Word → ℝ)
    (h : ∀ w, w.length = m → (∀ a ∈ w, a < 2) → w.headD 1 = 1 →
      w.getLastD 0 = 0 → f w = g w) :
    weightedWordEval f (lambdaRestricted (u ++ List.replicate n 2)) =
      weightedWordEval g (lambdaRestricted (u ++ List.replicate n 2)) := by
  let v := u ++ List.replicate n 2
  have he (F : Word → ℝ) : weightedWordEval F (lambdaRestricted v) =
      regularizationEval (fun w => F (specialize w)) (regularize v) := by
    simp [lambdaRestricted, weightedWordEval, regularizationEval, List.map_map,
      Function.comp_def]
  have hne := getLast_ne_two_of_getLastD_zero hlast
  rw [he f, he g,
    regularizationEval_remove_tailTwo (fun w => f (specialize w)) u hne n,
    regularizationEval_remove_tailTwo (fun w => g (specialize w)) u hne n]
  have hreg (F : Word → ℝ) (T : Terms) : regularizationEval F T = weightedWordEval F T := rfl
  rw [hreg, hreg]
  apply weightedEval_congr
  intro c w hw
  by_cases hend : w.getLast? = some 2
  · simp only [hend, if_true]
  · have hal := regularize_alphabet hw (append_twos_alphabet u n halphabet)
    obtain ⟨hf, hl⟩ := regularize_append_twos_boundary hfirst hlast hne hw
    obtain ⟨ha, hf', hl'⟩ := specialize_support hal hf
      (getLastD_zero_of_not_one_not_two w hal hl hend)
    simpa only [hend, if_false] using
      h (specialize w) (by simpa only [specialize, List.length_map, regularize_length hw] using hlen)
        ha hf' hl'

private theorem R_split_admissible (k : List ℕ) (hk : ∀ a ∈ k, 0 < a)
    {c : ℤ} {w : Word} (hw : (c, w) ∈ R k) :
    ∃ u n, w = u ++ List.replicate n 2 ∧ (∀ a ∈ u, a ≤ 2) ∧
      u.headD 1 ≠ 0 ∧ u.getLastD 0 = 0 := by
  obtain ⟨u, n, he, ha, hu⟩ := R_trailing_twos_admissible k hk hw
  refine ⟨u, n, he, ha, ?_⟩
  rcases hu with rfl | ⟨hf, hl⟩
  · decide
  · constructor
    · cases u with
      | nil => decide
      | cons a u => exact hf
    · cases e : u.getLast? <;> simp_all

/-- The specialized regularization can be evaluated on admissible binary words of the given
weight. Words with a trailing auxiliary letter cancel before specialization. -/
theorem eval_specialized_R_congr (k : List ℕ) (hk : ∀ a ∈ k, 0 < a) (f g : Word → ℝ)
    (h : ∀ w, w.length = k.sum → (∀ a ∈ w, a < 2) → w.headD 1 = 1 →
      w.getLastD 0 = 0 → f w = g w) :
    weightedWordEval f (linearMapTerms lambdaRestricted (R k)) =
      weightedWordEval g (linearMapTerms lambdaRestricted (R k)) := by
  simp only [weightedEval_linearMapTerms]
  apply weightedEval_congr
  intro c w hw
  have hlen := (R_support k hk hw).2.1
  obtain ⟨u, n, rfl, ha, hf, hl⟩ := R_split_admissible k hk hw
  exact eval_lambdaRestricted_congr ha hf hl hlen f g h

private theorem phiTensorFor_length (labels : List ℕ) (fuel : ℕ) (w : Word)
    {c : ℤ} {u v : Word} (hw : (c, u, v) ∈ phiTensorFor labels fuel w) :
    u.length + v.length = w.length := by
  have hbase {w u v : Word} {c : ℤ} (hw : (c, u, v) ∈ constantTerm w) :
      u.length + v.length = w.length := by
    unfold constantTerm at hw
    split at hw
    · simp only [List.mem_singleton, Prod.mk.injEq] at hw
      obtain ⟨_, rfl, rfl⟩ := hw
      rfl
    · simp at hw
  induction fuel generalizing w c u v with
  | zero => exact hbase hw
  | succ fuel ih =>
    simp only [phiTensorFor, List.mem_append] at hw
    rcases hw with hw | hw
    · exact hbase hw
    · obtain ⟨a, _, hw⟩ := List.mem_flatMap.mp hw
      obtain ⟨⟨d, t⟩, ht, hw⟩ := List.mem_flatMap.mp hw
      obtain ⟨⟨e, u', v'⟩, hv, hw⟩ := List.mem_map.mp hw
      simp only [Prod.mk.injEq] at hw
      obtain ⟨_, rfl, rfl⟩ := hw
      have hd := deleteLetter_length 1 a 0 w ht
      have h := ih t hv
      simp only [List.length_append, List.length_singleton]
      omega

private theorem admissiblePhiShuffle_length (w : Word)
    {c : ℤ} {s : Word} (hs : (c, s) ∈ admissiblePhiShuffle w) :
    s.length = w.length := by
  obtain ⟨⟨d, u, v⟩, hd, hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨t, ht, he⟩ := List.mem_map.mp hs
  have h := (shuffle_perm_append ht).length_eq
  have he' : t = s := congrArg Prod.snd he
  rw [← he', h, List.length_append]
  exact phiTensorFor_length [2] w.length w (List.mem_filter.mp hd).1

private theorem eval_shufflePart_congr (k : List ℕ) (hk : ∀ a ∈ k, 0 < a) (f g : Word → ℝ)
    (h : ∀ w, w.length = k.sum → (∀ a ∈ w, a < 2) → w.headD 1 = 1 →
      w.getLastD 0 = 0 → f w = g w) :
    weightedWordEval f (shufflePart k) = weightedWordEval g (shufflePart k) := by
  simp only [shufflePart, weightedEval_linearMapTerms]
  apply weightedEval_congr
  intro c w hw
  have hlen := (R_support k hk hw).2.1
  obtain ⟨u, n, he, _, hf, hl⟩ := R_split_admissible k hk hw
  have hb : w.headD 1 ≠ 0 ∧ w.getLastD 0 ≠ 1 :=
    he.symm ▸ append_twos_boundary u n hf hl
  simp only [← eval_admissiblePhiShuffle (K := ℝ) w hb.1 hb.2]
  apply weightedEval_congr
  intro d s hs
  have hlen' := (admissiblePhiShuffle_length w hs).trans hlen
  obtain ⟨p, j, rfl, ha, hf', hl'⟩ := admissiblePhiShuffle_trailing_twos_support w hb.1 hb.2 hs
  exact eval_lambdaRestricted_congr ha hf' hl' hlen' f g h

private theorem eval_dualPart_congr (k : List ℕ) (hk : ∀ a ∈ k, 0 < a) (f g : Word → ℝ)
    (h : ∀ w, w.length = k.sum → (∀ a ∈ w, a < 2) → w.headD 1 = 1 →
      w.getLastD 0 = 0 → f w = g w) :
    weightedWordEval f (dualPart k) = weightedWordEval g (dualPart k) := by
  rw [dualPart, weightedEval_linearMapTerms f dual, weightedEval_linearMapTerms g dual]
  apply eval_specialized_R_congr k hk
  intro w hw _ hf hl
  let s := w.reverse.map fun a => 1 - a
  have hs : f s = g s := by
    apply h
    · simpa only [s, List.length_map, List.length_reverse] using hw
    · intro a ha
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      omega
    · change s.headD (1 - 0) = 1
      rw [show s = w.reverse.map (fun a => 1 - a) from rfl, List.headD_map,
        headD_reverse_word, hl]
    · change s.getLastD (1 - 1) = 0
      rw [show s = w.reverse.map (fun a => 1 - a) from rfl, List.getLastD_map,
        ← headD_reverse_word, List.reverse_reverse, hf]
  change (↑((-1 : ℤ) ^ w.length) : ℝ) * f s + 0 =
    (↑((-1 : ℤ) ^ w.length) : ℝ) * g s + 0
  rw [hs]

private theorem coefficient_eq_zero_of_eval (terms : Terms) (w : Word)
    (h : weightedWordEval (fun u => if u = w then 1 else (0 : ℝ)) terms =
      weightedWordEval (fun _ => (0 : ℝ)) terms) :
    coefficient terms w = 0 := by
  rw [weightedEval_zero, weightedWordEval_eq_sum_coefficient _ _ {w} (by
    intro c u _ hu
    exact if_neg (by simpa using hu))] at h
  have h' : (coefficient terms w : ℝ) = 0 := by simpa using h
  exact_mod_cast h'

/-- A nonzero coefficient of the Hirose relation is an admissible binary word of its weight. -/
theorem hiroseRow_coefficient_support (k : List ℕ) (hk : ∀ a ∈ k, 0 < a)
    {w : Word} (hc : coefficient (hiroseRow k) w ≠ 0) :
    w.length = k.sum ∧ (∀ a ∈ w, a < 2) ∧ w.headD 1 = 1 ∧ w.getLastD 0 = 0 := by
  by_contra hbad
  let f : Word → ℝ := fun u => if u = w then 1 else 0
  have h (u : Word) (hl : u.length = k.sum) (ha : ∀ a ∈ u, a < 2)
      (hf : u.headD 1 = 1) (he : u.getLastD 0 = 0) : f u = 0 := by
    apply if_neg
    rintro rfl
    exact hbad ⟨hl, ha, hf, he⟩
  have hd := coefficient_eq_zero_of_eval (dualPart k) w (eval_dualPart_congr k hk f (fun _ => 0) h)
  have hs := coefficient_eq_zero_of_eval (shufflePart k) w
    (eval_shufflePart_congr k hk f (fun _ => 0) h)
  exact hc (by rw [coefficient_hiroseRow, hd, hs, sub_self])

end ZagierConfluence

end

section

/- # From Hirose's confluence word coefficients to the MZV series rows -/

open scoped BigOperators
open ZagierMZV

namespace ZagierConfluence

private theorem rowIndex_positive {s : List ℕ} (hs : AdmissibleIndex s) : ∀ a ∈ s, 0 < a := by
  cases s with
  | nil => simp
  | cons b t =>
    change 1 < b ∧ ∀ c ∈ t, 0 < c at hs
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · omega
    · exact hs.2 a ha

private theorem indexWord_map_max_one (s : List ℕ) :
    indexWord (s.map (max 1)) = indexWord s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    have ha : max 1 a - 1 = a - 1 := by omega
    simp only [List.map_cons, indexWord, ha, ih]

/-- A binary word beginning in one and ending in zero encodes an admissible
index whose weight is its length. The empty word encodes the empty index. -/
theorem exists_admissibleAt_indexWord {n : ℕ} {w : Word} (hweight : w.length = n)
    (hbin : ∀ a ∈ w, a < 2) (hfirst : w.headD 1 = 1) (hlast : w.getLastD 0 = 0) :
    ∃ j : AdmissibleAt n, indexWord j.val.reverse = w := by
  let s := (reversedWordIndex w).map (max 1)
  have hs : ∀ a ∈ s, 0 < a := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    omega
  have hword : indexWord s.reverse = w := by
    dsimp only [s]
    rw [← List.map_reverse, indexWord_map_max_one]
    exact indexWord_reversedWordIndex w (fun a ha => by have := hbin a ha; omega) hfirst
  have hadm : AdmissibleIndex s := by
    match s, hs, hword with
    | [], _, _ => trivial
    | a :: t, hs, hword =>
      have ha := hs a List.mem_cons_self
      have ht (b : ℕ) (hb : b ∈ t) : 0 < b := hs b (List.mem_cons_of_mem _ hb)
      refine ⟨?_, ht⟩
      by_contra! h
      have he : a = 1 := by omega
      have hrev : mzvIntegralWord (a :: t) = w.reverse := by
        rw [mzvIntegralWord_eq_reverse_indexWord_reverse, hword]
      have hhead := congrArg (fun v : Word => v.headD 0) hrev
      have hh : w.reverse.headD 0 = 0 := by
        simpa only [List.headD_eq_head?_getD, List.head?_reverse, ← List.getLastD_eq_getLast?]
          using hlast
      change (mzvIntegralWord (a :: t)).headD 0 = w.reverse.headD 0 at hhead
      rw [hh] at hhead
      simp [he, mzvIntegralWord] at hhead
  have hlen := indexWord_length s.reverse (fun a ha => hs a (List.mem_reverse.mp ha))
  have hsum : weight s = n := by
    rw [hword, List.sum_reverse, hweight] at hlen
    exact hlen.symm
  exact ⟨⟨s, hadm, hsum⟩, hword⟩

/-- Collect coefficients on a finite set containing every nonzero coefficient. -/
private theorem weightedWordEval_eq_sum_of_coefficient_support (f : Word → ℝ)
    (terms : Terms) (s : Finset Word) (hs : ∀ w ∉ s, coefficient terms w = 0) :
    weightedWordEval f terms = ∑ w ∈ s, (coefficient terms w : ℝ) * f w := by
  let t := s ∪ (terms.map Prod.snd).toFinset
  have hterms : ∀ c w, (c, w) ∈ terms → w ∉ t → f w = 0 := by
    intro c w hc hw
    exact (hw (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨(c, w), hc, rfl⟩)))).elim
  rw [weightedWordEval_eq_sum_coefficient f terms t hterms]
  symm
  apply Finset.sum_subset Finset.subset_union_left
  intro w _ hw
  simp [hs w hw]

private theorem confluenceWordIntegral_indexWord (s : List ℕ) (hs : AdmissibleIndex s) :
    confluenceWordIntegral 1 (indexWord s.reverse) = (wordSign s : ℝ) * multiZeta s := by
  have hpos : confluencePositions 1 = binaryPositions := by
    funext a
    by_cases ha : a = 0 <;> simp [confluencePositions, binaryPositions, ha]
  rw [confluenceWordIntegral, hpos]
  cases s with
  | nil => simp [indexWord, signedIteratedIntegral, wordSign, multiZeta]
  | cons a rest =>
    change 1 < a ∧ ∀ b ∈ rest, 0 < b at hs
    simpa only [wordSign, Int.cast_pow, Int.cast_neg, Int.cast_one] using
      signedIteratedIntegral_indexWord_reverse_one a rest hs.1 hs.2

private theorem eval_hiroseCoefficient (k s : List ℕ) (hs : AdmissibleIndex s) :
    (coefficient (hiroseRow k.reverse) (indexWord s.reverse) : ℝ) *
      confluenceWordIntegral 1 (indexWord s.reverse) =
      ((hiroseCoefficient k s * wordSign s : ℤ) : ℚ) • multiZeta s := by
  rw [confluenceWordIntegral_indexWord s hs, Rat.smul_def, Rat.cast_intCast,
    Int.cast_mul, hiroseCoefficient, mul_assoc]

/-- Reindex the vanishing word evaluation by the Hoffman and non-Hoffman
series columns of the same weight. -/
theorem hiroseRowVanishing_of_wordEval
    (heval : ∀ n (i : OtherAt n),
      weightedWordEval (confluenceWordIntegral 1) (hiroseRow i.val.val.reverse) = 0)
    (hsupport : ∀ n (i : OtherAt n) w, coefficient (hiroseRow i.val.val.reverse) w ≠ 0 →
      ∃ j : AdmissibleAt n, indexWord j.val.reverse = w) : HiroseRowVanishing := by
  classical
  intro n i
  let e : HoffmanAt n ⊕ OtherAt n ≃ AdmissibleAt n :=
    Equiv.sumCompl (fun j : AdmissibleAt n => IsHoffman j.val)
  let encode : AdmissibleAt n ↪ Word :=
    ⟨fun j => indexWord j.val.reverse, by
      intro j j' h
      have hr := indexWord_injective_on_positive
        (fun a ha => rowIndex_positive j.property.1 a (List.mem_reverse.mp ha))
        (fun a ha => rowIndex_positive j'.property.1 a (List.mem_reverse.mp ha)) h
      exact Subtype.ext (by simpa using congrArg List.reverse hr)⟩
  let enc := e.toEmbedding.trans encode
  have hcoeff (w : Word) (hw : w ∉ Finset.univ.map enc) :
      coefficient (hiroseRow i.val.val.reverse) w = 0 := by
    by_contra hc
    obtain ⟨j, hj⟩ := hsupport n i w hc
    refine hw (Finset.mem_map.mpr ⟨e.symm j, Finset.mem_univ _, ?_⟩)
    change indexWord (e (e.symm j)).val.reverse = w
    simpa only [e.apply_symm_apply] using hj
  have hsum := weightedWordEval_eq_sum_of_coefficient_support (confluenceWordIntegral 1)
    (hiroseRow i.val.val.reverse) (Finset.univ.map enc) hcoeff
  rw [Finset.sum_map, Fintype.sum_sum_type, heval n i] at hsum
  rw [add_comm]
  refine (congrArg₂ (fun a b : ℝ => a + b) ?_ ?_).trans hsum.symm
  all_goals
    apply Finset.sum_congr rfl
    intro j _
    exact (eval_hiroseCoefficient i.val.val j.val.val j.val.property.1).symm

/-- Structural word support suffices for the exact series relation. -/
theorem hiroseRowVanishing_of_integral
    (heval : ∀ n (i : OtherAt n),
      weightedWordEval (confluenceWordIntegral 1) (hiroseRow i.val.val.reverse) = 0)
    (hsupport : ∀ (k : List ℕ), (∀ a ∈ k, 0 < a) → ∀ {w : Word},
      coefficient (hiroseRow k) w ≠ 0 →
        w.length = k.sum ∧ (∀ a ∈ w, a < 2) ∧ w.headD 1 = 1 ∧ w.getLastD 0 = 0) :
    HiroseRowVanishing := by
  refine hiroseRowVanishing_of_wordEval heval (fun n i w hc => ?_)
  obtain ⟨hlen, hbin, hfirst, hlast⟩ := hsupport i.val.val.reverse
    (fun a ha => rowIndex_positive i.val.property.1 a (List.mem_reverse.mp ha)) hc
  rw [List.sum_reverse, ← weight, i.val.property.2] at hlen
  exact exists_admissibleAt_indexWord hlen hbin hfirst hlast

end ZagierConfluence

end

section

namespace ZagierConfluence

open ZagierMZV

theorem hiroseRow_integral_zero (k : List ℕ) (hk : ∀ a ∈ k, 0 < a) :
    weightedWordEval (confluenceWordIntegral 1) (hiroseRow k) = 0 := by
  let I := confluenceWordIntegral 1
  let S := linearMapTerms lambdaRestricted (R k)
  let D : Word → ℝ := fun w => (-1 : ℝ) ^ w.length * I (w.reverse.map (fun a => 1 - a))
  have hD : weightedWordEval I (dualPart k) = weightedWordEval I S := by
    calc
      _ = weightedWordEval D S := by
        rw [dualPart, weightedEval_linearMapTerms]
        simp [D, S, dual, weightedWordEval]
      _ = _ := eval_specialized_R_congr k hk D I
        (fun w _ hw hh hl => confluenceWordIntegral_one_duality w hw hh hl)
  have hneg (s : Terms) :
      weightedWordEval I (s.map (fun (c,w) => (-c,w))) = -weightedWordEval I s := by
    induction s with
    | nil => simp [weightedWordEval]
    | cons p s ih =>
      obtain ⟨c,w⟩ := p
      change ((-c : ℤ) : ℝ) * I w + weightedWordEval I (s.map _) =
        -((c : ℝ) * I w + weightedWordEval I s)
      rw [ih, Int.cast_neg, neg_mul, neg_add]
  change weightedWordEval I (dualPart k ++ (shufflePart k).map _) = 0
  rw [weightedEval_append, hneg, hD, eval_specialized_R_phiShuffle k hk, add_neg_cancel]

theorem hiroseRowVanishing_proved : HiroseRowVanishing := by
  exact hiroseRowVanishing_of_integral
    (fun _ i => hiroseRow_integral_zero _ (positive_reverse_of_admissible i.val.property.1))
    hiroseRow_coefficient_support

end ZagierConfluence

theorem OMA.solution : OMA.R_ZagierMZV_zagier_conjecture_R1_H3_R1_H2_R1_H2_R1.H1 :=
  ZagierConfluence.hoffmanSpanning_of_hiroseVanishing ZagierConfluence.hiroseRowVanishing_proved

end
