import Mathlib.Logic.Basic

namespace OMA.S_mo_320751

universe u v

/-!
# Problem mo-320751: Arriving at Critical Points in an Algebra of Elementary Embeddings

We formalize the left-self-distributive (LD) algebra of elementary embeddings with
critical points on a well-ordered set, left-associated products, and the
unique-arrival property from MathOverflow 320751:

1. Fundamental critical-point laws in any well-ordered critical-point LD-algebra
   (non-decreasing action via well-founded induction, critical-point jump and drop,
   lower bound, left-reassociation for critical points, and shift-conjugation).
2. Unconditional unique arrival for a single generator (r = 1), together with the
   exact 2-adic ruler pattern on the first eight left-associated powers p_0..p_7.
3. Structural obstructions to unique arrival for r >= 2 generators: injectivity of
   generator critical points, generator isolation, single-generator orbit avoidance,
   and final-step strict monotonicity of every arriving sequence.
4. Explicit verification of the 4-element Laver table A_2 as a left-self-distributive
   algebra and concrete failure of unique arrival for r = 2 generators with distinct
   critical points.
-/

/-- A critical-point left-self-distributive algebra `(A, *, act, crit)` over a
    well-ordered set `(O, lt)`, abstracting the algebra `(E_lambda \ {1}, *, crit)`
    of nontrivial elementary embeddings on ordinals. -/
structure CritLDAlgebra (A : Type u) (O : Type v) where
  lt : O → O → Prop
  lt_irrefl : ∀ α : O, ¬ lt α α
  lt_trans : ∀ α β γ : O, lt α β → lt β γ → lt α γ
  lt_trichotomy : ∀ α β : O, lt α β ∨ α = β ∨ lt β α
  wf : WellFounded lt
  op : A → A → A
  ld : ∀ x y z : A, op x (op y z) = op (op x y) (op x z)
  act : A → O → O
  crit : A → O
  act_strictMono : ∀ (j : A) (α β : O), lt α β → lt (act j α) (act j β)
  act_fix_lt : ∀ (j : A) (α : O), lt α (crit j) → act j α = α
  act_crit_gt : ∀ j : A, lt (crit j) (act j (crit j))
  crit_op : ∀ j k : A, crit (op j k) = act j (crit k)
  act_op : ∀ (j k : A) (α : O), act (op j k) (act j α) = act j (act k α)

/-- Non-strict order associated to a critical-point LD-algebra. -/
def CritLDAlgebra.le {A : Type u} {O : Type v} (L : CritLDAlgebra A O) (α β : O) : Prop :=
  L.lt α β ∨ α = β

/-- A nonempty finite sequence of generator indices in `Fin r`, represented by its
    head `a_0` and tail `[a_1, ..., a_s]`. -/
abbrev NonemptySeq (r : Nat) : Type := Fin r × List (Fin r)

/-- Left-associated product `j_{a_0} * j_{a_1} * ... * j_{a_s}`. -/
def evalSeq {A : Type u} {r : Nat} (op : A → A → A) (j : Fin r → A) (w : NonemptySeq r) : A :=
  w.2.foldl (fun acc i => op acc (j i)) (j w.1)

/-- The proper prefix `(a_0, [a_1, ..., a_u])` of length `u + 1`. -/
def prefixSeq {r : Nat} (w : NonemptySeq r) (u : Nat) : NonemptySeq r :=
  (w.1, w.2.take u)

/-- A nonempty sequence `w` arrives at `α` if its left-associated product has critical
    point `α` while every proper nonempty prefix has critical point strictly below `α`. -/
def ArrivesAt {A : Type u} {O : Type v} {r : Nat}
    (op : A → A → A) (crit : A → O) (lt : O → O → Prop)
    (j : Fin r → A) (w : NonemptySeq r) (α : O) : Prop :=
  crit (evalSeq op j w) = α ∧
  ∀ u : Nat, u < w.2.length → lt (crit (evalSeq op j (prefixSeq w u))) α

/-- Unique arrival property: every value `α` has at most one arriving sequence. -/
def UniqueArrival {A : Type u} {O : Type v} {r : Nat}
    (op : A → A → A) (crit : A → O) (lt : O → O → Prop)
    (j : Fin r → A) : Prop :=
  ∀ (α : O) (w₁ w₂ : NonemptySeq r),
    ArrivesAt op crit lt j w₁ α → ArrivesAt op crit lt j w₂ α → w₁ = w₂

/-- Left-associated self-powers: `leftPow op x 0 = x`, `leftPow op x (n + 1) = (leftPow op x n) * x`. -/
def leftPow {A : Type u} (op : A → A → A) (x : A) : Nat → A
  | 0 => x
  | n + 1 => op (leftPow op x n) x

/-- The constant sequence of length `k + 1` repeating generator index `i`. -/
def constSeq {r : Nat} (i : Fin r) (k : Nat) : NonemptySeq r :=
  (i, List.replicate k i)

/-- The 4-element Laver table `A_2` on `Fin 4` (with `3` as the top / left-identity element). -/
def laver2Op (x y : Fin 4) : Fin 4 :=
  match x.val, y.val with
  | 0, 0 => ⟨1, by decide⟩
  | 0, 1 => ⟨3, by decide⟩
  | 0, 2 => ⟨1, by decide⟩
  | 0, 3 => ⟨3, by decide⟩
  | 1, 0 => ⟨2, by decide⟩
  | 1, 1 => ⟨3, by decide⟩
  | 1, 2 => ⟨2, by decide⟩
  | 1, 3 => ⟨3, by decide⟩
  | 2, _ => ⟨3, by decide⟩
  | _, _ => y

/-- Critical-point level in the 4-element Laver table `A_2`. -/
def laver2Crit (x : Fin 4) : Nat :=
  match x.val with
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | _ => 2

theorem main :
    -- Part 1: Fundamental critical-point laws and left-reassociation
    (∀ (A : Type u) (O : Type v) (L : CritLDAlgebra A O) (x y z : A),
      (∀ α : O, L.le α (L.act x α)) ∧
      (L.crit x = L.crit y → L.lt (L.crit y) (L.crit (L.op x y))) ∧
      (L.lt (L.crit y) (L.crit x) → L.crit (L.op x y) = L.crit y) ∧
      L.le (L.crit y) (L.crit (L.op x y)) ∧
      (L.lt (L.crit z) (L.crit x) → L.crit (L.op x (L.op y z)) = L.crit (L.op (L.op x y) z)) ∧
      (L.lt (L.crit x) (L.crit y) → L.crit (L.op (L.op y x) x) = L.act y (L.crit (L.op x x)))) ∧
    -- Part 2: Single-generator (r = 1) unique arrival and 2-adic ruler pattern on p_0..p_7
    (∀ (A : Type u) (O : Type v) (L : CritLDAlgebra A O) (j : Fin 1 → A),
      UniqueArrival L.op L.crit L.lt j ∧
      let p := leftPow L.op (j ⟨0, by decide⟩)
      L.lt (L.crit (p 0)) (L.crit (p 1)) ∧
      L.lt (L.crit (p 1)) (L.crit (p 3)) ∧
      L.lt (L.crit (p 3)) (L.crit (p 7)) ∧
      L.crit (p 2) = L.crit (p 0) ∧
      L.crit (p 4) = L.crit (p 0) ∧
      L.crit (p 5) = L.crit (p 1) ∧
      L.crit (p 6) = L.crit (p 0) ∧
      ArrivesAt L.op L.crit L.lt j (constSeq ⟨0, by decide⟩ 0) (L.crit (p 0)) ∧
      ArrivesAt L.op L.crit L.lt j (constSeq ⟨0, by decide⟩ 1) (L.crit (p 1)) ∧
      ArrivesAt L.op L.crit L.lt j (constSeq ⟨0, by decide⟩ 3) (L.crit (p 3)) ∧
      ArrivesAt L.op L.crit L.lt j (constSeq ⟨0, by decide⟩ 7) (L.crit (p 7)) ∧
      ¬ ArrivesAt L.op L.crit L.lt j (constSeq ⟨0, by decide⟩ 2) (L.crit (p 2)) ∧
      ¬ ArrivesAt L.op L.crit L.lt j (constSeq ⟨0, by decide⟩ 4) (L.crit (p 4)) ∧
      ¬ ArrivesAt L.op L.crit L.lt j (constSeq ⟨0, by decide⟩ 5) (L.crit (p 5)) ∧
      ¬ ArrivesAt L.op L.crit L.lt j (constSeq ⟨0, by decide⟩ 6) (L.crit (p 6))) ∧
    -- Part 3: Structural obstructions to unique arrival for r >= 2 generators
    (∀ (A : Type u) (O : Type v) (L : CritLDAlgebra A O) (r : Nat) (j : Fin r → A),
      UniqueArrival L.op L.crit L.lt j →
      (∀ p q : Fin r, L.crit (j p) = L.crit (j q) → p = q) ∧
      (∀ (q : Fin r) (w : NonemptySeq r),
        ArrivesAt L.op L.crit L.lt j w (L.crit (j q)) → w = (q, [])) ∧
      (∀ p q : Fin r, L.lt (L.crit (j p)) (L.crit (j q)) →
        L.crit (leftPow L.op (j p) 1) ≠ L.crit (j q) ∧
        L.crit (leftPow L.op (j p) 3) ≠ L.crit (j q) ∧
        L.crit (leftPow L.op (j p) 7) ≠ L.crit (j q)) ∧
      (∀ (a : Fin r) (mid : List (Fin r)) (last : Fin r) (α : O),
        ArrivesAt L.op L.crit L.lt j (a, mid ++ [last]) α →
        L.le (L.crit (evalSeq L.op j (a, mid))) (L.crit (j last)) ∧
        L.lt (L.crit (j last)) α)) ∧
    -- Part 4: Explicit Laver table A_2 model and r = 2 failure of unique arrival
    ((∀ x y z : Fin 4, laver2Op x (laver2Op y z) = laver2Op (laver2Op x y) (laver2Op x z)) ∧
     (∀ x : Fin 4, laver2Op ⟨3, by decide⟩ x = x ∧ laver2Op x ⟨3, by decide⟩ = ⟨3, by decide⟩) ∧
     (leftPow laver2Op ⟨0, by decide⟩ 0 = ⟨0, by decide⟩ ∧
      leftPow laver2Op ⟨0, by decide⟩ 1 = ⟨1, by decide⟩ ∧
      leftPow laver2Op ⟨0, by decide⟩ 2 = ⟨2, by decide⟩ ∧
      leftPow laver2Op ⟨0, by decide⟩ 3 = ⟨3, by decide⟩) ∧
     (∃ j : Fin 2 → Fin 4,
       laver2Crit (j ⟨0, by decide⟩) < laver2Crit (j ⟨1, by decide⟩) ∧
       ¬ UniqueArrival laver2Op laver2Crit (· < ·) j)) := by
  sorry

end OMA.S_mo_320751
