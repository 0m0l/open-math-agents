import OMAStatements.S_mo_330708

-- Reduction mo-330708.R1 of Galois group for triply tangent planes of generic algebraic surface in $\mathbb{P}^3$
-- Credit: @SirMacke
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Harris's method, split into its independent geometric inputs.

* `H1` (dimension count): the generic surface has only finitely many tritangent planes.
* `H2` (existence): it has at least `d` of them.
* `H3` (irreducibility of the two-plane incidence variety): the Galois action is doubly transitive.
* `H4` (a simple branch point, a plane section with one cusp and two nodes): some automorphism
  exchanges two tritangent planes and fixes every other one.

Double transitivity conjugates the transposition of `H4` to every transposition, and the
transpositions generate the symmetric group of a finite set.
-/

namespace OMA.R_mo_330708_R1

open OMA.S_mo_330708

/-- The generic surface of degree `d ≥ 4` has finitely many tritangent planes. -/
def H1 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (d : ℕ), 4 ≤ d → Finite (TritangentPlanes k d)

/-- The generic surface of degree `d ≥ 4` has `d` distinct tritangent planes. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (d : ℕ), 4 ≤ d →
    ∃ P : Fin d → TritangentPlanes k d, Function.Injective P

/-- The Galois action on the tritangent planes is doubly transitive. -/
def H3 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (d : ℕ), 4 ≤ d →
    ∀ P Q P' Q' : TritangentPlanes k d, P ≠ Q → P' ≠ Q' →
      ∃ σ, tritangentAction k d σ P = P' ∧ tritangentAction k d σ Q = Q'

/-- Some automorphism exchanges two tritangent planes and fixes all the others. -/
def H4 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (d : ℕ), 4 ≤ d →
    ∃ (τ : _) (P Q : TritangentPlanes k d), P ≠ Q ∧
      tritangentAction k d τ P = Q ∧ tritangentAction k d τ Q = P ∧
      ∀ R, R ≠ P → R ≠ Q → tritangentAction k d τ R = R

/-- A group of permutations of a finite set that is doubly transitive and contains one
transposition is the full symmetric group. -/
lemma range_eq_top {G α : Type*} [Group G] [Finite α] (f : G →* Equiv.Perm α)
    (h2 : ∀ P Q P' Q' : α, P ≠ Q → P' ≠ Q' → ∃ σ, f σ P = P' ∧ f σ Q = Q')
    (hs : ∃ (τ : G) (P Q : α), P ≠ Q ∧ f τ P = Q ∧ f τ Q = P ∧
      ∀ R, R ≠ P → R ≠ Q → f τ R = R) : f.range = ⊤ := by
  classical
  obtain ⟨τ, P, Q, hne, hP, hQ, hR⟩ := hs
  have hτ : f τ = Equiv.swap P Q := by
    ext R
    by_cases h : R = P
    · subst h; rw [hP, Equiv.swap_apply_left]
    by_cases h' : R = Q
    · subst h'; rw [hQ, Equiv.swap_apply_right]
    rw [hR R h h', Equiv.swap_apply_of_ne_of_ne h h']
  rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
  rintro _ ⟨a, b, hab, rfl⟩
  obtain ⟨σ, ha, hb⟩ := h2 P Q a b hne hab
  refine ⟨σ * τ * σ⁻¹, ?_⟩
  rw [map_mul, map_mul, map_inv, hτ, ← ha, ← hb]
  exact (Equiv.swap_apply_apply (f σ) P Q).symm

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_330708.main := by
  intro h1 h2 h3 h4 k _ _ d hd
  haveI : Finite (TritangentPlanes k d) := h1 k d hd
  refine ⟨h1 k d hd, ?_, range_eq_top (tritangentAction k d) (h3 k d hd) (h4 k d hd)⟩
  obtain ⟨P, hP⟩ := h2 k d hd
  simpa using Nat.card_le_card_of_injective P hP

end OMA.R_mo_330708_R1
