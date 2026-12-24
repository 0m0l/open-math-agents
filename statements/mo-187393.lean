import Mathlib

/-!
# Line bundles with prescribed base points on a smooth projective curve

Source: https://mathoverflow.net/questions/187393 (rfauffar)
Credit: @Cameron-Lyons (Codex)

Here is a uniform bound, with exact dimensions through degree g.
Write D for the reduction of the given effective divisor and m for
the number of distinct points. Use X for the condition on all members
of the complete system (vacuous for the empty system), Y for its
intersection with the effective locus. All dimensions use closure.

* For d < g the closure of X is the whole Picard variety. For d ≥ g
  the two conventions agree.
* For m > 0 the dimension of Y is at most min(d, 2g-d) - m.
  A negative bound means empty. If D moves then Y is always empty.
* For rigid D and d ≤ g, the closure of Y is D + W_(d-m) and has
  dimension d-m. We include also the empty support.

We work with the function field and the Zariski space of geometric
points of the Jacobian. F is finite over k(t) over algebraically closed k.
The points of the complete smooth model are its normalized discrete orders
trivial on k, with residue field k (the cancellation clause). The dummy
value at zero is never used for an order comparison. RR is the usual
function space of a divisor, so rigidity means it contains only constants.
The product formula and finite support are recorded in completeModel.

For clarity these are the presentation conventions in Jacobian.
Identify Pic^d with J by subtracting d times an origin P0. Thus
j(E) = [E - deg(E) P0], giving origin, onto and divisor. Translation
and inversion are morphisms. Effective classes are closed by properness
of the symmetric product. The inverse image of a closed set under the
Abel map is closed in the curve, hence finite or the whole curve.
Closed irreducible chains on the closed points compute Zariski dimension
over k. We use the ambient dimension bound dim J ≤ g. Genus is also
the maximum of deg(E)+1-ell(E), by Riemann-Roch. It is attained already
at some B of degree g-1, since the symmetric product of that degree has
dimension g-1 and dim J = g (for g=0 take any B of degree -1).
These background properties specify the model. In particular no
dimension or nonemptiness assertion for the base-point locus is assumed.
-/

namespace OMA.S_mo_187393
noncomputable section
open Module Set
open scoped Classical

/-- Normalized orders at the geometric points of the smooth complete curve.
We store a dummy value zero at zero, and test it separately. -/
structure Place (k F : Type) [Field k] [Field F] [Algebra k F] where
  ord : F → ℤ
  atZero : ord 0 = 0
  trivial : ∀ a : k, a ≠ 0 → ord (algebraMap k F a) = 0
  mul : ∀ x y, x ≠ 0 → y ≠ 0 → ord (x*y) = ord x + ord y
  lower : ∀ x y, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (ord x) (ord y) ≤ ord (x+y)
  normalized : ∃ f, f ≠ 0 ∧ ord f = 1
  residue : ∀ x y, x ≠ 0 → y ≠ 0 → ord x = ord y →
    ∃ c : k, x - c • y = 0 ∨ ord x < ord (x - c • y)

abbrev Div (k F : Type) [Field k] [Field F] [Algebra k F] := Place k F →₀ ℤ

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def deg : Div k F →+ ℤ where
  toFun D := D.sum fun _ n => n
  map_zero' := by simp
  map_add' _ _ := Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

/-- Finiteness and the product formula for the principal divisors. -/
def completeModel (k F : Type) [Field k] [Field F] [Algebra k F] : Prop :=
  Nonempty (Place k F) ∧
  ∀ f : F, f ≠ 0 → ∃ D : Div k F, deg D = 0 ∧ ∀ P, D P = P.ord f

def RR (D : Div k F) : Submodule k F where
  carrier := {x | x = 0 ∨ ∀ P, 0 ≤ P.ord x + D P}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro x y hx hy
    rcases hx with rfl | hx'
    · simpa using hy
    rcases hy with rfl | hy'
    · rw [add_zero]; exact Or.inr hx'
    by_cases ha : x+y = 0
    · exact Or.inl ha
    right
    intro P
    by_cases he : x = 0
    · simpa [he] using hy' P
    by_cases hf : y = 0
    · simpa [hf] using hx' P
    have := P.lower x y he hf ha
    have := hx' P
    have := hy' P
    omega
  smul_mem' := by
    intro c x hx
    by_cases hc : c = 0
    · exact Or.inl (by simp [hc])
    by_cases he : x = 0
    · exact Or.inl (by simp [he])
    right
    intro P
    rw [Algebra.smul_def,P.mul _ _ ((map_ne_zero_iff (algebraMap k F) (algebraMap k F).injective).mpr hc) he,
      P.trivial c hc, zero_add]
    exact hx.resolve_left he P

def ell (D : Div k F) : ℤ := finrank k (RR D)
def gap (D : Div k F) : ℤ := deg D + 1 - ell D

/-- The genus is the largest gap. B records any divisor attaining it. -/
def presentsGenus (B : Div k F) (g : ℕ) : Prop :=
  gap B = g ∧ ∀ D : Div k F, gap D ≤ g

variable {J : Type} [AddCommGroup J] [TopologicalSpace J]

/-- Length of a chain of nonempty irreducible closed subsets ending at Z. -/
inductive Chain {T : Type} [TopologicalSpace T] : Set T → ℕ → Prop where
  | point {Z : Set T} : IsClosed Z → IsIrreducible Z → Chain Z 0
  | next {Z Y : Set T} {n : ℕ} :
    Chain Z n → Z ⊂ Y → IsClosed Y → IsIrreducible Y → Chain Y (n+1)

def reaches (Y : Set J) (n : ℕ) : Prop := ∃ Z ⊆ closure Y, Chain Z n

/-- Negative upper bounds mean the set is empty. -/
def bound (Y : Set J) (b : ℤ) : Prop := ∀ n, reaches Y n → (n : ℤ) ≤ b
def dimension (Y : Set J) (b : ℤ) : Prop :=
  bound Y b ∧ ∃ n : ℕ, (n : ℤ) = b ∧ reaches Y n

def W (j : Div k F →+ J) (d : ℤ) : Set J :=
  {x | ∃ E : Div k F, 0 ≤ E ∧ deg E = d ∧ j E = x}

def pt (P : Place k F) : Div k F := Finsupp.single P 1

/-- Point-group presentation of the Jacobian. A base point identifies
every Picard torsor with J. Equal-degree classes agree exactly modulo
principal divisors. Only separate continuity of translation is used. -/
structure Jacobian (j : Div k F →+ J) (g : ℕ) : Prop where
  model : completeModel k F
  infinite : Infinite (Place k F)
  genus : ∃ B : Div k F, deg B = (g:ℤ)-1 ∧ presentsGenus B g
  origin : ∃ P, j (pt P) = 0
  onto : ∀ x, ∃ D, deg D = 0 ∧ j D = x
  divisor : ∀ D E, deg D = deg E → (j D = j E ↔
    ∃ f : F, f ≠ 0 ∧ ∀ P, E P = D P + P.ord f)
  shift : ∀ a : J, Continuous (fun x => x + a)
  inv : Continuous (fun x : J => -x)
  proper_abel : ∀ d, IsClosed (W j d)
  curve_test : ∀ T : Set J, IsClosed T → (∀ P, j (pt P) ∈ T) ∨ {P | j (pt P) ∈ T}.Finite
  ambient : ∀ (Z : Set J) n, Chain Z n → n ≤ g

/-- The base divisor condition on a reduced D. If there is no effective
representative it holds vacuously. Intersect with W for the other convention. -/
def X (j : Div k F →+ J) (D : Div k F) (d : ℤ) : Set J :=
  {x | ∀ E : Div k F, 0 ≤ E → deg E = d → j E = x → D ≤ E}

def effectiveLocus (j : Div k F →+ J) (D : Div k F) (d : ℤ) : Set J :=
  X j D d ∩ W j d

def rigid (D : Div k F) : Prop := RR D = RR (0 : Div k F)

/-- The reduced divisor supported on a finite set. -/
def pts (T : Finset (Place k F)) : Div k F := ∑ P ∈ T, pt P

/-- The translate of the effective locus by u. -/
def slice (j : Div k F →+ J) (u : J) (a : ℤ) : Set J := {x | x-u ∈ W j a}

theorem main :
    ∀ (k F J : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
      [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [AddCommGroup J] [TopologicalSpace J] (j : Div k F →+ J) (g : ℕ),
    FunctionField k F → Jacobian j g →
    ∀ (E : Div k F) (d : ℤ), 0 ≤ E → deg E < d →
    let D := pts E.support
    let m := deg D
    let Y := effectiveLocus j D d
    (m = 0 → X j D d = Set.univ ∧ dimension Y (min d g)) ∧
    (d < g → closure (X j D d) = Set.univ ∧ dimension (X j D d) g) ∧
    ((g:ℤ) ≤ d → X j D d = Y) ∧
    (¬rigid D → Y = ∅) ∧
    (0 < m → bound Y (min d (2*g-d)-m) ∧ (2*g-d < m → Y = ∅)) ∧
    (d ≤ g → rigid D →
      closure Y = slice j (j D) (d-m) ∧ dimension Y (d-m)) := by
  sorry

end
end OMA.S_mo_187393
