import Mathlib

/-!
# Can a pro-p group be recovered from its group cohomology?

Source: https://mathoverflow.net/questions/504072
Asker: Snacc
Credit: @evnsnclr

If two pro-p groups for the same prime have isomorphic graded cohomology
algebras over ℤ/pⁿℤ for every positive n, must they be isomorphic as
topological groups?

The restriction to the category of pro-p groups specifies topological
isomorphism and continuous group cohomology. A profinite group is pro-p
when every open normal quotient has p-power order. The displayed coefficient
rings ℤ/pⁿℤ carry the discrete topology and the usual trivial action, as in
the question's identification of degree one with the mod-p generator space.
The sentence requiring all n rather than just n = 1 gives the positive
exponent range. The graded algebra is represented by its homogeneous
pieces and the cup product on them.

Not stated here: compatibility with coefficient maps, which the question
offers as additional information. The motivating examples and partial
recovery results are background to the main question.

Controls: for cyclic groups of orders 3 and 9 with coefficients mod 3
and mod 9, enumerated degree-one characters and checked their homogeneous
cup squares against explicit coboundaries. The degree-one cardinalities
are respectively 3 and 3 mod 3, and 3 and 9 mod 9. For the quotient from
order 9 to order 3, checked in both coefficient rings that the inflated
degree-two carry cocycle differs from three times the order-9 carry
cocycle by a coboundary.
-/

namespace OMA.S_mo_504072

open scoped BigOperators

universe u v

def IsProP (p : ℕ) (G : ProfiniteGrp) : Prop :=
  ∀ (N : OpenSubgroup G) [N.toSubgroup.Normal],
    ∃ k : ℕ, Nat.card (G ⧸ N.toSubgroup) = p ^ k

section Cohomology

variable (R : Type*) [CommRing R] (G : ProfiniteGrp)

/-- Homogeneous cochains before imposing invariance under left translation. -/
abbrev Cochains (d : ℕ) := LocallyConstant (Fin (d + 1) → G) R

def invariantCochains (d : ℕ) : Submodule R (Cochains R G d) where
  carrier := {f | ∀ (g : G) (x : Fin (d + 1) → G), f (fun i => g * x i) = f x}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro f h hf hh g x
    change f _ + h _ = f x + h x
    rw [hf g x, hh g x]
  smul_mem' := by
    intro r f hf g x
    change r • f _ = r • f x
    rw [hf g x]

/-- The homogeneous differential is the alternating sum of the coordinate deletions. -/
def differential (d : ℕ) : Cochains R G d →ₗ[R] Cochains R G (d + 1) :=
  ∑ i : Fin (d + 2), (-1 : R) ^ (i : ℕ) •
    LocallyConstant.comapₗ R
      ⟨fun x j => x (i.succAbove j), continuous_pi fun j => continuous_apply (i.succAbove j)⟩

def cocycles (d : ℕ) : Submodule R (Cochains R G d) :=
  invariantCochains R G d ⊓ (differential R G d).ker

/-- Coboundaries as a submodule of the cocycles. The pullback along the
inclusion uses the common ambient type of locally constant functions. -/
def coboundaries : (d : ℕ) → Submodule R (cocycles R G d)
  | 0 => ⊥
  | d + 1 => ((invariantCochains R G d).map (differential R G d)).comap
      (cocycles R G (d + 1)).subtype

abbrev Cohomology (d : ℕ) := (cocycles R G d) ⧸ coboundaries R G d

/-- The two restrictions in the cup formula share coordinate r. -/
def cup {r s : ℕ} (f : Cochains R G r) (h : Cochains R G s) :
    Cochains R G (r + s) :=
  f.comap ⟨fun x i => x ⟨i, by omega⟩, continuous_pi fun i => continuous_apply _⟩ *
  h.comap ⟨fun x i => x ⟨r + i, by omega⟩, continuous_pi fun i => continuous_apply _⟩

/-- The graph of cup multiplication on cohomology, expressed using cocycle representatives. -/
def CupProduct {r s : ℕ} (a : Cohomology R G r) (b : Cohomology R G s)
    (c : Cohomology R G (r + s)) : Prop :=
  ∃ (f : cocycles R G r) (h : cocycles R G s) (k : cocycles R G (r + s)),
    (coboundaries R G r).mkQ f = a ∧
    (coboundaries R G s).mkQ h = b ∧
    (coboundaries R G (r + s)).mkQ k = c ∧
    k.val = cup R G f.val h.val

/-- Degreewise linear bijections preserving cup multiplication give a unital graded
algebra isomorphism. Preservation of the unit follows from surjectivity. -/
def IsomorphicCohomology (H : ProfiniteGrp) : Prop :=
  ∃ e : ∀ d : ℕ, Cohomology R G d ≃ₗ[R] Cohomology R H d,
    ∀ (r s : ℕ) (a : Cohomology R G r) (b : Cohomology R G s)
      (c : Cohomology R G (r + s)),
      CupProduct R G a b c ↔ CupProduct R H (e r a) (e s b) (e (r + s) c)

end Cohomology

theorem main :
    ∀ (p : ℕ), p.Prime → ∀ (G : ProfiniteGrp.{u}) (H : ProfiniteGrp.{v}),
      IsProP p G → IsProP p H →
      (∀ n : ℕ, 0 < n → IsomorphicCohomology (ZMod (p ^ n)) G H) →
      Nonempty (G ≃ₜ* H) := by
  sorry

end OMA.S_mo_504072
