import Mathlib
/-! # Checking whether an element is in all inclusion-wise maximal common independent sets of two matroids
https://mathoverflow.net/questions/129961

Reduction from perfect three-dimensional matching. The input lists triples on three copies of Fin n. The two rational column representations below have one column per triple plus a distinguished column (none). -/
namespace OMA.S_mo_129961
abbrev Triple (n : ℕ) := Fin n × Fin n × Fin n
def hit {n : ℕ} (a b : Fin n) : ℚ := if a = b then 1 else 0
def A {n m : ℕ} (t : Fin m → Triple n) : Option (Fin m) → (Fin 3 × Fin n → ℚ)
  | none => fun _ => 1
  | some j => fun p => hit (if p.1 = 0 then (t j).1 else if p.1 = 1 then (t j).2.1 else (t j).2.2) p.2
def B {n m : ℕ} (t : Fin m → Triple n) : Option (Fin m) → (Option (Fin n) → ℚ)
  | none => fun p => if p = none then 1 else 0
  | some j => fun p => if p = some (t j).1 then 1 else 0
abbrev Good {n m : ℕ} (t : Fin m → Triple n) (s : Finset (Option (Fin m))) :=
  LinearIndependent ℚ (fun j : s => A t j.val) ∧ LinearIndependent ℚ (fun j : s => B t j.val)
abbrev InputPos (n m : ℕ) := Fin m × Fin 3 × Fin n
abbrev OutputPos (n m : ℕ) := Option (Fin m) × ((Fin 3 × Fin n) ⊕ Option (Fin n))
def inputBit {n m} (t : Fin m → Triple n) (i : InputPos n m) : ℚ :=
  hit (if i.2.1 = 0 then (t i.1).1 else if i.2.1 = 1 then (t i.1).2.1 else (t i.1).2.2) i.2.2
/-- Uniform projection circuit: each output wire is either a Boolean constant or one input wire. -/
def wire {n m} : OutputPos n m → Bool ⊕ InputPos n m
  | (none, .inl _) => .inl true
  | (some j, .inl p) => .inr (j,p)
  | (none, .inr none) => .inl true
  | (none, .inr (some _)) => .inl false
  | (some _, .inr none) => .inl false
  | (some j, .inr (some i)) => .inr (j,0,i)
def projected {n m} (t : Fin m → Triple n) (p : OutputPos n m) : ℚ :=
  (wire p).elim (fun b => if b then 1 else 0) (inputBit t)
theorem main : ∀ (n m : ℕ) (t : Fin m → Triple n),
  (Fintype.card (OutputPos n m) ≤ 4 * (n + m + 1)^2) ∧
  (∀ p : OutputPos n m, projected t p = p.2.elim (A t p.1) (B t p.1)) ∧
  ((∃ f : Fin n → Fin m, (∀ i, (t (f i)).1 = i) ∧ Function.Bijective (fun i => (t (f i)).2.1) ∧ Function.Bijective (fun i => (t (f i)).2.2)) ↔
  ∃ s, Maximal (Good t) s ∧ none ∉ s) := by sorry
end OMA.S_mo_129961
