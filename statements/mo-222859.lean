import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Star.Module
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Pulling a quantum group representation back to an odd quantum sphere

Source: https://mathoverflow.net/questions/222859
Credit: @yuanli19960805
M. S. Dijkhuizen and M. Noumi, https://arxiv.org/abs/q-alg/9605017,
§1 (1.1), §4 (4.1), (4.6). The last row is suggested by the specialization
α = δ = θ = 1, β = γ = 0 in (4.6). We verify it from RTT and unitarity.
See Nicola Ciccoli, https://mathoverflow.net/a/222870, concerning d.

For 0 < q < 1 take K = ℝ and A the star algebra of bounded operators on
the given complex Hilbert space. A representation of the coordinate
algebra of SU_q supplies such a matrix T. The determinant-one relation
is not needed. The resulting representation acts on the very same space.
It factors through the usual sphere at c = 1, d = 0. For the specified
last row we prove uniqueness of both parameter operators, and for any
choice of coordinates we rule out a nonzero scalar operator d.
-/

namespace OMA.S_mo_222859

abbrev Idx (n : ℕ) := Fin (n + 2)

variable {K A : Type} [Field K] [Ring A] [Algebra K A] [StarRing A] {n : ℕ}

/-- Matrix coefficients of R T₁ T₂ = T₂ T₁ R with the R of (1.1). -/
def RTT (q : K) (T : Idx n → Idx n → A) : Prop :=
  ∀ r s i j,
    (if r = s then q else 1) • (T r i * T s j) +
      (if s < r then (q - q⁻¹) • (T s i * T r j) else 0) =
    (if i = j then q else 1) • (T s j * T r i) +
      (if i < j then (q - q⁻¹) • (T s i * T r j) else 0)

/-- The two unitary matrix identities. -/
def QuantumUnitary (q : K) (T : Idx n → Idx n → A) : Prop :=
  RTT q T ∧
  (∀ r s, ∑ i, T r i * star (T s i) = if r = s then 1 else 0) ∧
  (∀ i j, ∑ r, star (T r i) * T r j = if i = j then 1 else 0)

def row (T : Idx n → Idx n → A) : Idx n → A := T (Fin.last (n + 1))

/-- A star representation by generators and relations (4.1).
The w generators are exactly the adjoints of the z generators. -/
def Sphere (q : K) (z : Idx n → A) (c d : A) : Prop :=
  star c = c ∧ star d = d ∧
  (∀ i j, i < j → z i * z j = q • (z j * z i)) ∧
  (∀ i j, i < j → q • (star (z i) * star (z j)) = star (z j) * star (z i)) ∧
  (∀ i j, i ≠ j → star (z i) * z j = q • (z j * star (z i))) ∧
  (∀ j, star (z j) * z j = z j * star (z j) +
    (1 - q ^ 2) • ((∑ i, if i < j then z i * star (z i) else 0) - q⁻¹ ^ 2 • d)) ∧
  ∑ i, z i * star (z i) = c + q⁻¹ ^ 2 • d

/-- The last row gives a representation and forces the parameters.
For arbitrary sphere representations even centrality at the first
coordinate forces d² = 0. In particular a scalar d has to be zero. -/
theorem main :
    ∀ (F B : Type) [Field F] [Star F] [TrivialStar F]
      [Ring B] [Algebra F B] [StarRing B] [StarModule F B]
      (q : F), q ≠ 0 → q ^ 2 ≠ 1 → ∀ n : ℕ,
      (∀ T : Idx n → Idx n → B, QuantumUnitary q T →
        ∀ c d : B, Sphere q (row T) c d ↔ c = 1 ∧ d = 0) ∧
      (∀ (z : Idx n → B) (c d : B), Sphere q z c d →
        d * z 0 = z 0 * d → d ^ 2 = 0) ∧
      (∀ (z : Idx n → B) (c : B) (t : F), Sphere q z c (t • (1 : B)) →
        t • (1 : B) = 0) := by
  sorry

end OMA.S_mo_222859
