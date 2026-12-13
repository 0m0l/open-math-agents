import Mathlib

/-!
# Twisted Ihara zeta functions are invariant under graph automorphisms
Source: https://mathoverflow.net/questions/495572

The asker twists the Ihara zeta function of a finite (multi)graph by a U(1)-holonomy
`rho : pi_1 -> U(1)` and lets a graph automorphism `f` act by `rho |-> rho o f_*`; the claim is
that this "can shift holonomy angles" and so "induces a new zeta function, potentially
introducing new poles or zeros", and one is asked about periodic and fixed orbits of the
resulting dynamics `rho_n = rho o f_{n*} o ... o f_{1*}`.

We answer this: for every automorphism the twisted zeta function does not change at all, so
the whole dynamics is constant (every orbit is a fixed point of `rho |-> zeta(u, rho)`).

Model. A finite graph (loops and multiple edges allowed) is a finite set `D` of darts with a
fixed-point-free involution `iota` (reversal) and `head : D -> V` (the end vertex of a dart).
A U(1)-connection `theta : D -> Circle` with `theta (iota d) = (theta d)^{-1}` has holonomy
`prod theta` along a closed walk; every character of `pi_1` is the holonomy of such a
connection, and `rho o f_*` is the holonomy of `theta o phi` where `phi` is the automorphism
(on darts) induced by `f`. A prime cycle is a primitive (not a proper power) cyclic closed
walk without backtracking and without tail, taken up to cyclic rotation. The twisted zeta is
`prod over prime cycles [P] of (1 - hol(P) u^{len P})^{-1}` (a formal power series); the
statement is that for every `N` the product over prime cycles of length `<= N` (which fixes all
coefficients up to `u^N`) agrees for `theta o phi` and `theta`.
-/

namespace OMA.S_mo_495572

/-- `l` (a list of darts, read cyclically) is a closed non-backtracking tail-less walk:
each dart ends where the next one starts (the start of `d` is `head (iota d)`) and the next
dart is not the reverse of the previous one, also when wrapping around. -/
def IsCycle {D V : Type} (head : D → V) (iota : D → D) (l : List D) : Prop :=
  l ≠ [] ∧ ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), j = (i + 1) % l.length →
    head l[i] = head (iota l[j]) ∧ l[j] ≠ iota l[i]

/-- A prime cycle: a cycle which is not a proper power (no nontrivial cyclic rotation fixes it). -/
def IsPrimeCycle {D V : Type} (head : D → V) (iota : D → D) (l : List D) : Prop :=
  IsCycle head iota l ∧ ∀ k : ℕ, 0 < k → k < l.length → l.rotate k ≠ l

/-- Prime cycles up to cyclic rotation. -/
def PrimeCycles {D V : Type} (head : D → V) (iota : D → D) : Type :=
  Quotient (⟨fun a b : {l : List D // IsPrimeCycle head iota l} => List.IsRotated a.1 b.1,
    ⟨fun a => List.IsRotated.refl a.1, fun h => h.symm, fun h h' => h.trans h'⟩⟩ :
    Setoid {l : List D // IsPrimeCycle head iota l})

/-- Length of a prime cycle class. -/
def cycLen {D V : Type} {head : D → V} {iota : D → D} (c : PrimeCycles head iota) : ℕ :=
  Quotient.lift (fun a : {l : List D // IsPrimeCycle head iota l} => a.1.length)
    (fun a b h => by
      have h : List.IsRotated a.1 b.1 := h
      exact h.perm.length_eq) c

/-- Holonomy of a prime cycle class for a connection `theta`. -/
noncomputable def holonomy {D V : Type} {head : D → V} {iota : D → D} (theta : D → Circle)
    (c : PrimeCycles head iota) : ℂ :=
  Quotient.lift (fun a : {l : List D // IsPrimeCycle head iota l} =>
    (((a.1.map theta).prod : Circle) : ℂ))
    (fun a b h => by
      have h : List.IsRotated a.1 b.1 := h
      have h' := (h.map theta).perm.prod_eq
      simp only [h']) c

/-- The twisted Ihara zeta function truncated to prime cycles of length at most `N`. -/
noncomputable def zetaTrunc {D V : Type} (head : D → V) (iota : D → D) (theta : D → Circle)
    (N : ℕ) : PowerSeries ℂ :=
  ∏ᶠ c ∈ {c : PrimeCycles head iota | cycLen c ≤ N},
    (1 - PowerSeries.C (holonomy theta c) * PowerSeries.X ^ cycLen c)⁻¹

theorem main : ∀ (D V : Type) [Finite D] (head : D → V) (iota : D → D),
    (∀ d, iota (iota d) = d) → (∀ d, iota d ≠ d) →
    ∀ (phi : D ≃ D) (psi : V ≃ V), (∀ d, head (phi d) = psi (head d)) →
    (∀ d, phi (iota d) = iota (phi d)) →
    ∀ (theta : D → Circle), (∀ d, theta (iota d) = (theta d)⁻¹) →
    ∀ N : ℕ, zetaTrunc head iota (theta ∘ phi) N = zetaTrunc head iota theta N := by
  sorry

end OMA.S_mo_495572
