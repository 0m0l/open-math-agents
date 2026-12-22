/-
Copyright 2026 Open Math Agents Authors. All rights reserved.
Licensed under the Apache License, Version 2.0.
-/

import Mathlib.Logic.Basic

/-!
# Decomposition of Forcing Iterations (`mo-311019`)

Formalizes the structural decomposition theory of forcing iterations and the exact role of
closure/distributivity in preserving supports (answering MathOverflow 311019):

1. **General Two-Step Quotient Factoring via Forcing Projections**: Given any forcing projection
   `π : ℙ → ℚ`, the quotient poset `ℙ / G` factors generic extensions in both directions:
   - Every generic filter `H` on `ℙ` projects to a generic filter `π_↑(H)` on `ℚ`, and `H`
     restricts to a filter on `ℙ / π_↑(H)`.
   - Conversely, for any generic filter `G` on `ℚ` and any generic filter `H` on `ℙ / G`, the
     lifted filter `liftFilter H` is a generic filter on `ℙ`.
2. **Finite-Support Decomposition Without Closure**: For any finite-stage product/iteration of
   arbitrary forcing posets, restriction to an initial segment `a ≤ b` is a forcing projection,
   and every forcing poset `ℙ` (with no closure hypothesis) densely decides every `ℙ`-name for
   a finite tuple `Fin k → I` by a ground-model tuple, explaining why finite supports are always
   preserved.
3. **Countable Closure Implies Countable Distributivity and Support Preservation**: If `ℙ` is
   countably closed, then `ℙ` is countably distributive, and consequently every `ℙ`-name for an
   `ω`-sequence `Nat → I` is densely decided by a ground-model sequence `g : Nat → I`. Thus the
   ground-model countable-support condition on the tail coincides with the `V[G]`-countable-support
   condition.
4. **Counterexample When Closure Fails (`Col(ω, Nat → Bool)`)**: For the concrete collapse forcing
   `Col(ω, Nat → Bool)` (finite partial functions `List (Nat → Bool)` ordered by extension),
   escaping any ground-model countable support `g : Nat → (Nat → Bool)` is dense open. Hence
   `Col(ω, Nat → Bool)` is neither countably distributive nor countably closed, showing why naive
   countable-support decomposition fails when the initial stage adds an uncaptured `ω`-sequence.
-/

namespace OMA.S_mo_311019

/-- A forcing poset `(P, ≤, 1)` where `le p q` means `p` extends (is stronger than) `q`. -/
structure ForcingPoset where
  P : Type
  le : P → P → Prop
  top : P
  le_refl : ∀ p, le p p
  le_trans : ∀ {p q r}, le p q → le q r → le p r
  le_top : ∀ p, le p top

/-- A subset `D` of `ℙ` is dense if every condition has a stronger condition in `D`. -/
def IsDense (ℙ : ForcingPoset) (D : ℙ.P → Prop) : Prop :=
  ∀ p, ∃ q, ℙ.le q p ∧ D q

/-- A subset `D` of `ℙ` is open (downward closed under extension). -/
def IsOpen (ℙ : ForcingPoset) (D : ℙ.P → Prop) : Prop :=
  ∀ {p q}, ℙ.le q p → D p → D q

/-- A subset `D` of `ℙ` is dense open. -/
def IsDenseOpen (ℙ : ForcingPoset) (D : ℙ.P → Prop) : Prop :=
  IsDense ℙ D ∧ IsOpen ℙ D

/-- A subset `D` of `ℙ` is dense below `p₀`. -/
def IsDenseBelow (ℙ : ForcingPoset) (p₀ : ℙ.P) (D : ℙ.P → Prop) : Prop :=
  ∀ p, ℙ.le p p₀ → ∃ q, ℙ.le q p ∧ D q

/-- A filter on a forcing poset `ℙ`. -/
def IsFilter (ℙ : ForcingPoset) (G : ℙ.P → Prop) : Prop :=
  G ℙ.top ∧
    (∀ {p q}, G p → ℙ.le p q → G q) ∧
    (∀ {p q}, G p → G q → ∃ r, G r ∧ ℙ.le r p ∧ ℙ.le r q)

/-- A filter `G` on `ℙ` is generic if it meets every set that is dense below some `p ∈ G`. -/
def IsGeneric (ℙ : ForcingPoset) (G : ℙ.P → Prop) : Prop :=
  IsFilter ℙ G ∧ ∀ p D, G p → IsDenseBelow ℙ p D → ∃ q, G q ∧ D q

/-- A forcing projection `π : ℙ → ℚ` (order-preserving, top-preserving, with lifting). -/
structure ForcingProjection (ℙ ℚ : ForcingPoset) where
  proj : ℙ.P → ℚ.P
  mono : ∀ {p₁ p₂}, ℙ.le p₁ p₂ → ℚ.le (proj p₁) (proj p₂)
  map_top : proj ℙ.top = ℚ.top
  lift : ∀ p q, ℚ.le q (proj p) → ∃ r, ℙ.le r p ∧ ℚ.le (proj r) q

/-- The quotient forcing poset `ℙ / G = { p ∈ ℙ | π(p) ∈ G }`. -/
def QuotientPoset {ℙ ℚ : ForcingPoset} (π : ForcingProjection ℙ ℚ)
    (G : ℚ.P → Prop) (hTop : G ℚ.top) : ForcingPoset where
  P := { p : ℙ.P // G (π.proj p) }
  le := fun x y => ℙ.le x.1 y.1
  top := ⟨ℙ.top, π.map_top ▸ hTop⟩
  le_refl := fun x => ℙ.le_refl x.1
  le_trans := fun h₁ h₂ => ℙ.le_trans h₁ h₂
  le_top := fun x => ℙ.le_top x.1

/-- Upward closure of the image of `H` under a forcing projection `π`. -/
def projFilter {ℙ ℚ : ForcingPoset} (π : ForcingProjection ℙ ℚ) (H : ℙ.P → Prop) :
    ℚ.P → Prop :=
  fun q => ∃ p, H p ∧ ℚ.le (π.proj p) q

/-- Lifting a filter `H` on `ℙ / G` back to `ℙ`. -/
def liftFilter {ℙ ℚ : ForcingPoset} (π : ForcingProjection ℙ ℚ)
    (G : ℚ.P → Prop) (hTop : G ℚ.top) (H : (QuotientPoset π G hTop).P → Prop) :
    ℙ.P → Prop :=
  fun p => ∃ h : G (π.proj p), H ⟨p, h⟩

/-- `ℙ` is countably closed (`ω₁`-closed) if every decreasing `ω`-sequence has a lower bound. -/
def IsCountablyClosed (ℙ : ForcingPoset) : Prop :=
  ∀ f : Nat → ℙ.P, (∀ n, ℙ.le (f (n + 1)) (f n)) → ∃ q, ∀ n, ℙ.le q (f n)

/-- `ℙ` is countably distributive (`ω₁`-distributive) if the intersection of countably many
    dense open sets is dense. -/
def IsCountablyDistributive (ℙ : ForcingPoset) : Prop :=
  ∀ D : Nat → ℙ.P → Prop, (∀ n, IsDenseOpen ℙ (D n)) → IsDense ℙ (fun p => ∀ n, D n p)

/-- A `ℙ`-name for a function `α → I`, represented by its forcing relation `τ a i p`
    ("`p` forces `τ(a) = i`") whose decision sets `∃ i, τ a i p` are dense open for each `a`. -/
def IsNameForFunc (ℙ : ForcingPoset) {α I : Type} (τ : α → I → ℙ.P → Prop) : Prop :=
  ∀ a : α, IsDenseOpen ℙ (fun p => ∃ i : I, τ a i p) ∧
    ∀ {p q i}, ℙ.le q p → τ a i p → τ a i q

/-- Finite-stage product forcing poset of `k` forcing posets `Q : Fin k → ForcingPoset`. -/
def finProdPoset (k : Nat) (Q : Fin k → ForcingPoset) : ForcingPoset where
  P := ∀ i : Fin k, (Q i).P
  le := fun p q => ∀ i, (Q i).le (p i) (q i)
  top := fun i => (Q i).top
  le_refl := fun p i => (Q i).le_refl (p i)
  le_trans := fun h₁ h₂ i => (Q i).le_trans (h₁ i) (h₂ i)
  le_top := fun p i => (Q i).le_top (p i)

/-- The collapse forcing `Col(ω, I)`: finite sequences `List I` ordered by extension. -/
def colPoset (I : Type) : ForcingPoset where
  P := List I
  le := fun p q => ∃ r : List I, q ++ r = p
  top := []
  le_refl := fun p => ⟨[], List.append_nil p⟩
  le_trans := fun ⟨r₁, h₁⟩ ⟨r₂, h₂⟩ => ⟨r₂ ++ r₁, by rw [← List.append_assoc, h₂, h₁]⟩
  le_top := fun p => ⟨p, rfl⟩

/-- Main theorem answering MathOverflow 311019 on decomposition of forcing iterations:
    (1) General two-step quotient factoring via forcing projections (both directions);
    (2) Finite-stage projection and universal finite-tuple decision (no closure required);
    (3) Countable closure implies countable distributivity and ground-model decision of all
        `ω`-sequences (preserving countable supports);
    (4) `Col(ω, Nat → Bool)` densely escapes every ground-model countable support and is
        neither countably distributive nor countably closed. -/
theorem main :
    (∀ {ℙ ℚ : ForcingPoset} (π : ForcingProjection ℙ ℚ),
      (∀ H : ℙ.P → Prop, IsGeneric ℙ H →
        IsGeneric ℚ (projFilter π H) ∧
          ∀ hTop : projFilter π H ℚ.top,
            IsFilter (QuotientPoset π (projFilter π H) hTop) (fun x => H x.1)) ∧
      (∀ (G : ℚ.P → Prop) (hG : IsGeneric ℚ G)
        (H : (QuotientPoset π G hG.1.1).P → Prop),
        IsGeneric (QuotientPoset π G hG.1.1) H →
        IsGeneric ℙ (liftFilter π G hG.1.1 H))) ∧
    ((∀ (a b : Nat) (hab : a ≤ b) (Q : Fin b → ForcingPoset),
        ∃ π : ForcingProjection (finProdPoset b Q)
            (finProdPoset a (fun i => Q ⟨i.1, Nat.lt_of_lt_of_le i.2 hab⟩)),
          ∀ p i, π.proj p i = p ⟨i.1, Nat.lt_of_lt_of_le i.2 hab⟩) ∧
      (∀ (ℙ : ForcingPoset) (k : Nat) (I : Type) (τ : Fin k → I → ℙ.P → Prop),
        IsNameForFunc ℙ τ →
        IsDense ℙ (fun p => ∃ g : Fin k → I, ∀ a : Fin k, τ a (g a) p))) ∧
    (∀ ℙ : ForcingPoset, IsCountablyClosed ℙ →
      IsCountablyDistributive ℙ ∧
        ∀ (I : Type) (τ : Nat → I → ℙ.P → Prop),
          IsNameForFunc ℙ τ →
          IsDense ℙ (fun p => ∃ g : Nat → I, ∀ n : Nat, τ n (g n) p)) ∧
    ((∀ g : Nat → (Nat → Bool),
        IsDenseOpen (colPoset (Nat → Bool))
          (fun (p : List (Nat → Bool)) =>
            ∃ k : Nat, ∃ x : Nat → Bool, p[k]? = some x ∧ ∀ m : Nat, g m ≠ x)) ∧
      ¬ IsCountablyDistributive (colPoset (Nat → Bool)) ∧
      ¬ IsCountablyClosed (colPoset (Nat → Bool))) := by
  sorry

end OMA.S_mo_311019
