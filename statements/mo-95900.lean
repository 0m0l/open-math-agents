import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Which rounding computes cohomology on a toric stack?

Source: https://mathoverflow.net/questions/95900
Credit: @Cameron-Lyons

We give a negative answer, a correction for every degree and integer twist,
and a test for uniqueness of the corrected rounding. We use the toric
character and Čech presentations. The proof file explains the passage from
the geometry to these presentations, including why the counterexamples
satisfy the pushforward hypothesis as an equality of cycles.

M is the group of characters of the coarse torus. R indexes rays,
v r evaluates a character at the primitive generator and e r is the
positive ramification index. An invariant Cartier divisor is given by
its integer coefficients d r. A chart is specified by the rays of its
cone. Sections have finite character support. Restriction to a face
includes them in the same Laurent ring. The cover consists of invariant
charts, for example those of the maximal cones. The comparison works
even without completeness or smoothness assumptions on these arrays.

The proposed ceiling already fails on the projective line with an
a-th root along one point. Here we also use its two-chart presentation
as the weighted projective stack of weights (1,a). Laurent monomials
X^i Y^j have weight i + a j. The degree-zero cohomology is the
intersection of the two chart spaces. The degree-one cohomology is
their Laurent quotient, with its unique negative-negative normal form.
The classical identifications are explained separately from the Lean
calculation, which includes the grading, both signs of m and all degrees.

The last assertion treats the pushforward condition also at the level of
rational divisor classes. If g is the order of the generic stabilizer,
clearing a common denominator b gives the displayed equality with a
principal divisor v(t). Completeness implies that a character having
no poles on the fan has valuation zero on every ray.
-/

noncomputable section
namespace OMA.S_mo_95900

variable {R M J : Type} [AddCommGroup M]

def allowed (v : R → M →+ ℤ) (e d : R → ℤ) (r : R) : Set M :=
  {u | 0 ≤ e r * v r u + d r}

abbrev Ambient (K M J : Type) [Field K] (i : ℕ) :=
  (Fin (i + 1) → J) → (M →₀ K)

def chains (K : Type) [Field K] (cover : J → Set R) (A : R → Set M) (i : ℕ) :
    Submodule K (Ambient K M J i) where
  carrier := {f | ∀ σ u r, (∀ j, r ∈ cover (σ j)) → u ∉ A r → f σ u = 0}
  zero_mem' := by intros σ u r _ _; rfl
  add_mem' := by
    intro f g hf hg σ u r hr hu
    simp [hf σ u r hr hu, hg σ u r hr hu]
  smul_mem' := by
    intro c f hf σ u r hr hu
    simp [hf σ u r hr hu]

def delta (K M J : Type) [Field K] (i : ℕ) :
    Ambient K M J i →ₗ[K] Ambient K M J (i+1) where
  toFun f σ := ∑ j : Fin (i+2), (-1 : K)^j.val • f (σ ∘ j.succAbove)
  map_add' := by intro f g; funext σ; simp [smul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c f
    funext σ
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun j _ => smul_comm _ _ _)

def cycles (K : Type) [Field K] (cover : J → Set R) (A : R → Set M) (i : ℕ) :
    Submodule K (Ambient K M J i) :=
  chains K cover A i ⊓ LinearMap.ker (delta K M J i)

def boundaries (K : Type) [Field K] (cover : J → Set R) (A : R → Set M) :
    (i : ℕ) → Submodule K (Ambient K M J i)
  | 0 => ⊥
  | i+1 => (chains K cover A i).map (delta K M J i)

abbrev subquotient {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (Z B : Submodule K V) := ↥Z ⧸ B.comap Z.subtype

abbrev Coh (K : Type) [Field K] (cover : J → Set R) (A : R → Set M) (i : ℕ) :=
  subquotient (cycles K cover A i) (boundaries K cover A i)

def whole (A : R → Set M) : Set M := {u | ∀ r, u ∈ A r}

def monomials (a m : ℤ) (i : ℕ) : Set (ℤ × ℤ) :=
  {p | p.1 + a * p.2 = m ∧
    ((i = 0 ∧ 0 ≤ p.1 ∧ 0 ≤ p.2) ∨ (i = 1 ∧ p.1 < 0 ∧ p.2 < 0))}

abbrev Line (K : Type) [Field K] (a m : ℤ) (i : ℕ) :=
  ↥(monomials a m i) →₀ K

def ceilRatio (m a : ℤ) : ℤ := -((-m) / a)

theorem main :
    (∀ (K : Type) [Field K] (R M J : Type) [AddCommGroup M] (cover : J → Set R)
        (v : R → M →+ ℤ) (e d : R → ℤ), (∀ r, 0 < e r) →
      ∀ (m : ℤ) (i : ℕ),
      Nonempty (Coh K cover (allowed v e (fun r => m * d r)) i ≃ₗ[K]
        Coh K cover (allowed v (fun _ => 1) (fun r => (m * d r) / e r)) i)) ∧
    (∀ (K : Type) [Field K] (a m q : ℤ), 0 < a →
      ((∀ i, Nonempty (Line K a m i ≃ₗ[K] Line K 1 q i)) ↔ q = m / a)) ∧
    (∀ (K : Type) [Field K] (a m : ℤ), 0 < a →
      ((∀ i, Nonempty (Line K a m i ≃ₗ[K] Line K 1 (ceilRatio m a) i)) ↔ a ∣ m)) ∧
    (∀ (K : Type) [Field K],
      (¬ Nonempty (Line K 2 1 0 ≃ₗ[K] Line K 1 (ceilRatio 1 2) 0)) ∧
      (¬ Nonempty (Line K 2 (-3) 1 ≃ₗ[K] Line K 1 (ceilRatio (-3) 2) 1))) ∧
    (∀ (K : Type) [Field K] (R M : Type) [AddCommGroup M] [DecidableEq R]
        (v : R → M →+ ℤ) (e d : R → ℤ) (ρ : R) (a b g : ℤ) (t : M),
      (∀ u, (∀ r, 0 ≤ v r u) → ∀ r, v r u = 0) → (∀ r, 0 < e r) →
      1 < a → 0 < b → 0 < g →
      (∀ r, b * a * d r = e r * ((if r = ρ then b * g else 0) + v r t)) →
      ¬ Nonempty ((↥(whole (allowed v e (fun r => -d r))) →₀ K) ≃ₗ[K]
        (↥(whole (allowed v (fun _ => 1) (fun r => if r = ρ then ceilRatio (-1) a else 0))) →₀ K))) := by
  sorry

end OMA.S_mo_95900
