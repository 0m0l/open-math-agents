import Mathlib

/-!
# Minimal prime ideals of a group ring / crossed product

Source: https://mathoverflow.net/questions/125213

Let R be a skew field (division ring), G be a finitely generated abelian-by-finite (hence
polycyclic-by-finite) group, and S = R * G be a crossed product of R by G. A subgroup H of G
controls a left ideal I of S if S (I ∩ R * H) = I.

MathOverflow question 125213 asks:
(1) Are the minimal prime ideals of R * G controlled by the finite subgroups of G?
(2) If (1) holds, then for every minimal prime ideal p of R * G, do there exist a finite
subgroup H of G and a minimal prime ideal q of R * H such that (R * G) q = p?

We formalize the implication from (1) to (2) in the division-ring, finitely generated
abelian-by-finite setting. Even for the ordinary group ring Q[(Z/2)^3 ⋊ Z] (where every
minimal prime ideal is controlled by the finite normal subgroup (Z/2)^3), (2) fails.
-/

namespace OMA.S_mo_125213

/-- A crossed product S = R * G of a ring R by a group G, equipped with the coefficient
embedding, trivial units indexed by G, twisting automorphisms, 2-cocycle, and the free
left R-basis property. -/
structure CrossedProduct (R G S : Type) [Ring R] [Group G] [Ring S] where
  coeff : R →+* S
  unit : G → Sˣ
  aut : G → (R ≃+* R)
  cocycle : G → G → Rˣ
  unit_one : unit 1 = 1
  unit_mul_coeff : ∀ g r, (unit g : S) * coeff r = coeff (aut g r) * (unit g : S)
  unit_mul : ∀ g h, (unit g : S) * (unit h : S) = coeff (cocycle g h : R) * (unit (g * h) : S)
  basis : ∀ s : S, ∃! f : G →₀ R, s = f.sum (fun g r => coeff r * (unit g : S))

/-- The subring R * H inside a crossed product S = R * G for a subgroup H ≤ G. -/
def CrossedProduct.subring {R G S : Type} [Ring R] [Group G] [Ring S]
    (cp : CrossedProduct R G S) (H : Subgroup G) : Subring S :=
  Subring.closure (Set.range cp.coeff ∪ Set.range (fun h : H => (cp.unit h : S)))

/-- A two-sided ideal of a (possibly noncommutative) ring A. -/
def IsTwoSidedIdeal {A : Type} [Ring A] (I : Set A) : Prop :=
  (0 : A) ∈ I ∧
  (∀ a ∈ I, ∀ b ∈ I, a + b ∈ I) ∧
  (∀ a ∈ I, -a ∈ I) ∧
  (∀ r : A, ∀ a ∈ I, r * a ∈ I) ∧
  (∀ a ∈ I, ∀ r : A, a * r ∈ I)

/-- A prime ideal of a (possibly noncommutative) ring A: a proper two-sided ideal P such that
a A b ⊆ P implies a ∈ P or b ∈ P. -/
def IsPrimeIdeal {A : Type} [Ring A] (P : Set A) : Prop :=
  IsTwoSidedIdeal P ∧
  (1 : A) ∉ P ∧
  ∀ a b : A, (∀ r : A, a * r * b ∈ P) → a ∈ P ∨ b ∈ P

/-- A minimal prime ideal of a ring A. -/
def IsMinimalPrimeIdeal {A : Type} [Ring A] (P : Set A) : Prop :=
  IsPrimeIdeal P ∧ ∀ Q : Set A, IsPrimeIdeal Q → Q ⊆ P → Q = P

/-- A group G is finitely generated abelian-by-finite (hence both abelian-by-finite and
polycyclic-by-finite) if it has a finitely generated abelian normal subgroup of finite index. -/
def IsFGAbelianByFinite (G : Type) [Group G] : Prop :=
  ∃ A : Subgroup G, A.Normal ∧ (∀ a b : A, a * b = b * a) ∧ Group.FG A ∧ Finite (G ⧸ A)

theorem main :
    ∀ (R G S : Type) [DivisionRing R] [Group G] [Ring S] (cp : CrossedProduct R G S),
      IsFGAbelianByFinite G →
      (∀ P : Set S, IsMinimalPrimeIdeal P →
        ∃ H : Subgroup G, Finite H ∧ (Ideal.span (P ∩ (cp.subring H : Set S)) : Set S) = P) →
      (∀ P : Set S, IsMinimalPrimeIdeal P →
        ∃ H : Subgroup G, Finite H ∧
          ∃ Q : Set (cp.subring H), IsMinimalPrimeIdeal Q ∧
            (Ideal.span (Subtype.val '' Q) : Set S) = P) := by
  sorry

end OMA.S_mo_125213
