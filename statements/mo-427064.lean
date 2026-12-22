import Mathlib

/-!
Source: https://mathoverflow.net/questions/427064/naturality-of-geodesic-flow

The question asks whether the geodesic spray is unique up to a constant among
smooth natural constructions from first jets of nondegenerate symmetric bilinear
forms to vector fields on the tangent bundle, with degree-two homogeneity under
positive velocity rescaling. The same construction must handle all signatures.

We use local coordinates. Local diffeomorphisms act covariantly on metric jets
by pushforward, or equivalently by pullback in the reverse direction, since
their germs are invertible. Translation equivariance removes the base point
from the data. The output at velocity v consists of the base and velocity
components of a tangent vector to TM based at (p, v). If δ_t(p, v) = (p, tv),
the spray homogeneity convention is S(p, tv) = t dδ_t S(p, v), including v = 0.

A metric first jet is encoded by its metric matrix g and the coefficients Γ of
its Levi-Civita connection at the point. For invertible symmetric g these are
equivalent to the usual coordinates (g, Dg) by the Koszul formula. The inverse
in directions u, v, w is Dg(u)(v,w) = g(Γ(u,v),w) + g(v,Γ(u,w)).
Thus Γ can be any symmetric bilinear map to the coordinate vector space.

For a change from primed coordinates to unprimed coordinates, A is its
invertible derivative and B its symmetric second derivative. Every such
(A,B) is realized by a quadratic map around the origin, restricted to a local
diffeomorphism by the inverse function theorem. In these coordinates the chain
rule gives the pullback g' = Aᵀ g A and
A Γ'(v,w) = Γ(Av,Aw) + B(v,w). The action on the output (a,b) at v is
(Aa, Ab + B(a,v)). These equations express naturality for all local
diffeomorphisms. Smoothness is in the finite-dimensional jet and velocity
coordinates. No completeness or restriction to a single signature is assumed.
-/

namespace OMA.S_mo_427064

open scoped ContDiff Matrix.Norms.Elementwise

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Tensor (n : ℕ) := Fin n → Fin n → Fin n → ℝ
abbrev Jet (n : ℕ) := Mat n × Tensor n
abbrev Rule (n : ℕ) := Jet n × Vec n → Vec n × Vec n

noncomputable def eval {n : ℕ} (T : Tensor n) (u v : Vec n) : Vec n :=
  fun k => ∑ i : Fin n, ∑ j : Fin n, T k i j * u i * v j

def Symmetric {n : ℕ} (T : Tensor n) : Prop :=
  ∀ k i j, T k i j = T k j i

def Valid {n : ℕ} (J : Jet n) : Prop :=
  J.1.transpose = J.1 ∧ J.1.det ≠ 0 ∧ Symmetric J.2

def PullsBack {n : ℕ} (A : Mat n) (B : Tensor n) (J K : Jet n) : Prop :=
  K.1 = A.transpose * J.1 * A ∧
  ∀ u v, A.mulVec (eval K.2 u v) = eval J.2 (A.mulVec u) (A.mulVec v) + eval B u v

noncomputable def push {n : ℕ} (A : Mat n) (B : Tensor n) (v : Vec n)
    (s : Vec n × Vec n) : Vec n × Vec n :=
  (A.mulVec s.1, A.mulVec s.2 + eval B s.1 v)

def Admissible {n : ℕ} (S : Rule n) : Prop :=
  ContDiffOn ℝ ∞ S {z | Valid z.1} ∧
  (∀ J K : Jet n, ∀ A : Mat n, ∀ B : Tensor n,
    Valid J → Valid K → A.det ≠ 0 → Symmetric B → PullsBack A B J K →
    ∀ v : Vec n, S (J, A.mulVec v) = push A B v (S (K, v))) ∧
  (∀ J : Jet n, Valid J → ∀ (t : ℝ), 0 < t → ∀ v : Vec n,
    S (J, t • v) = (t • (S (J, v)).1, t ^ 2 • (S (J, v)).2))

noncomputable def geodesic {n : ℕ} : Rule n :=
  fun (J, v) => (v, -eval J.2 v v)

theorem main :
    (∀ n : ℕ, Admissible (@geodesic n)) ∧
    ∀ S : (n : ℕ) → Rule n, (∀ n, Admissible (S n)) →
      ∃ c : ℝ, ∀ (n : ℕ) (J : Jet n), Valid J → ∀ v : Vec n,
        S n (J, v) = c • geodesic (J, v) := by
  sorry

end OMA.S_mo_427064
