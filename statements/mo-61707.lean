import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Algebra.BigOperators.Fin

/-!
# On homology of toric varieties (MathOverflow 61707)

Formalization of MathOverflow 61707:
https://mathoverflow.net/questions/61707/on-homology-of-toric-varieties

Let $X = X_\Sigma$ be a complete (in particular, projective) toric variety of dimension $n$
associated to a complete fan $\Sigma$ in $N_\mathbb{R} \cong \mathbb{R}^n$, with $(n-1)$-dimensional
cones (walls) $\tau_1, \dots, \tau_k$ corresponding to the torus-invariant curves $V(\tau_i)$.

Following Cox–Little–Schenck (*Toric Varieties*, Section 6.3, Propositions 6.3.8 & 6.3.15):
1. A torus-invariant Cartier divisor is represented by its Cartier data
   $\{m_\sigma \in M_\mathbb{Q} \mid \sigma \in \Sigma(n)\}$ agreeing on shared rays, modulo
   principal (constant) Cartier data $M_\mathbb{Q}$, giving $\operatorname{Pic}(X_\Sigma)_\mathbb{Q}$.
2. The intersection pairing $D \cdot V(\tau) = \langle m_\sigma - m_{\sigma'}, u_{\sigma',\tau} \rangle$
   descends to a $\mathbb{Q}$-bilinear pairing
   $\operatorname{Pic}(X_\Sigma)_\mathbb{Q} \times (\bigoplus_{i=1}^k \mathbb{Q} \cdot \tau_i) \to \mathbb{Q}$,
   whose left and right quotients by numerical equivalence are $N^1(X_\Sigma)_\mathbb{Q}$ and
   $N_1(X_\Sigma)_\mathbb{Q}$.
3. Main theorem:
   - **Part 1 (Cox–Little–Schenck Prop. 6.3.15)**: For every complete toric fan $\Sigma$, a
     torus-invariant Cartier divisor is numerically trivial if and only if it is principal, so
     the canonical surjection $\operatorname{Pic}(X_\Sigma)_\mathbb{Q} \twoheadrightarrow N^1(X_\Sigma)_\mathbb{Q}$
     is a $\mathbb{Q}$-linear isomorphism.
   - **Part 2 (Perfect Duality)**: The intersection pairing induces a $\mathbb{Q}$-linear
     isomorphism $N_1(X_\Sigma)_\mathbb{Q} \xrightarrow{\sim} \operatorname{Pic}(X_\Sigma)_\mathbb{Q}^\vee
     \cong N^1(X_\Sigma)_\mathbb{Q}^\vee$.
   - **Part 3 (Quotient Comparison for $H_2 \to N_1$)**: For any curve-relation subspace
     $R \le \operatorname{NumEquivCurve}(\Sigma)$ in $\bigoplus_{i=1}^k \mathbb{Q} \cdot \tau_i$,
     the canonical surjection $(\bigoplus \mathbb{Q} \cdot \tau_i)/R \twoheadrightarrow N_1(X_\Sigma)_\mathbb{Q}$
     is an isomorphism if and only if $R$ equals the numerical-equivalence kernel; in particular,
     any quotient $H_2$ of $\bigoplus \mathbb{Q} \cdot \tau_i$ through which the intersection pairing
     factors as a left-nondegenerate pairing with $\operatorname{Pic}(X_\Sigma)_\mathbb{Q}$ is
     canonically isomorphic to $N_1(X_\Sigma)_\mathbb{Q}$.
   - **Part 4 (Concrete Non-Vacuity)**: Explicit construction of the complete fan of
     $\mathbb{P}^1 \times \mathbb{P}^1$ in dimension $2$, showing $\operatorname{Pic}_\mathbb{Q}$,
     $N^1_\mathbb{Q}$, and $N_1_\mathbb{Q}$ are all isomorphic to $\mathbb{Q}^2$.
-/

namespace OMA.S_mo_61707

/-- Standard rational pairing $\langle m, v \rangle = \sum_i m_i v_i$ between $M_\mathbb{Q}$ and $N_\mathbb{Q}$. -/
def dotQ {n : Nat} (m v : Fin n → ℚ) : ℚ :=
  ∑ i : Fin n, m i * v i

/-- Reflexive-transitive closure of wall adjacency between maximal cones. -/
inductive WallReach {k w : Nat} (wallLeft wallRight : Fin w → Fin k) : Fin k → Fin k → Prop
  | refl (a : Fin k) : WallReach wallLeft wallRight a a
  | step {a b c : Fin k} (τ : Fin w)
      (h : (wallLeft τ = a ∧ wallRight τ = b) ∨ (wallLeft τ = b ∧ wallRight τ = a))
      (hbc : WallReach wallLeft wallRight b c) :
      WallReach wallLeft wallRight a c

/-- Combinatorial and linear-algebraic data of a complete $n$-dimensional toric fan $\Sigma$:
rays $\Sigma(1)$, maximal cones $\Sigma(n)$, codimension-1 walls $\Sigma(n-1)$ separating pairs of
maximal cones, transverse wall-crossing vectors $u_{\sigma',\tau}$, and completeness (connectivity of
the dual wall-adjacency graph on $\Sigma(n)$). -/
structure CompleteToricFan (n : Nat) where
  numRays : Nat
  rayGen : Fin numRays → (Fin n → ℚ)
  numMaxCones : Nat
  maxCones_nonempty : 0 < numMaxCones
  coneHasRay : Fin numMaxCones → Fin numRays → Bool
  numWalls : Nat
  wallLeft : Fin numWalls → Fin numMaxCones
  wallRight : Fin numWalls → Fin numMaxCones
  wallHasRay : Fin numWalls → Fin numRays → Bool
  wallStep : Fin numWalls → (Fin n → ℚ)
  wall_subset : ∀ τ ρ, wallHasRay τ ρ = true →
    coneHasRay (wallLeft τ) ρ = true ∧ coneHasRay (wallRight τ) ρ = true
  wall_span : ∀ τ (m : Fin n → ℚ),
    (∀ ρ, wallHasRay τ ρ = true → dotQ m (rayGen ρ) = 0) →
    dotQ m (wallStep τ) = 0 → m = 0
  wall_connected : ∀ σ₁ σ₂ : Fin numMaxCones, WallReach wallLeft wallRight σ₁ σ₂

/-- The $\mathbb{Q}$-vector space of torus-invariant Cartier data on a complete toric fan $F$:
tuples $\{m_\sigma \in M_\mathbb{Q}\}_{\sigma \in \Sigma(n)}$ whose evaluations agree on every ray
shared by two maximal cones. -/
def CartierData {n : Nat} (F : CompleteToricFan n) :
    Submodule ℚ (Fin F.numMaxCones → Fin n → ℚ) where
  carrier := { m | ∀ σ₁ σ₂ ρ,
    F.coneHasRay σ₁ ρ = true → F.coneHasRay σ₂ ρ = true →
    dotQ (m σ₁) (F.rayGen ρ) = dotQ (m σ₂) (F.rayGen ρ) }
  zero_mem' := by
    intro σ₁ σ₂ ρ _ _
    rfl
  add_mem' := by
    intro a b ha hb σ₁ σ₂ ρ h1 h2
    have hadd : ∀ u v w : Fin n → ℚ, dotQ (u + v) w = dotQ u w + dotQ v w := by
      intro u v w
      unfold dotQ
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      exact add_mul (u i) (v i) (w i)
    change dotQ (a σ₁ + b σ₁) (F.rayGen ρ) = dotQ (a σ₂ + b σ₂) (F.rayGen ρ)
    rw [hadd, hadd, ha σ₁ σ₂ ρ h1 h2, hb σ₁ σ₂ ρ h1 h2]
  smul_mem' := by
    intro c a ha σ₁ σ₂ ρ h1 h2
    have hsmul : ∀ (u w : Fin n → ℚ), dotQ (c • u) w = c * dotQ u w := by
      intro u w
      unfold dotQ
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      exact mul_assoc c (u i) (w i)
    change dotQ (c • a σ₁) (F.rayGen ρ) = dotQ (c • a σ₂) (F.rayGen ρ)
    rw [hsmul, hsmul, ha σ₁ σ₂ ρ h1 h2]

/-- The $\mathbb{Q}$-subspace of principal (globally constant) Cartier data. -/
def PrincipalData {n : Nat} (F : CompleteToricFan n) : Submodule ℚ (CartierData F) where
  carrier := { m | ∃ m₀ : Fin n → ℚ, ∀ σ : Fin F.numMaxCones, m.1 σ = m₀ }
  zero_mem' := ⟨0, fun _ => rfl⟩
  add_mem' := by
    rintro a b ⟨ma, ha⟩ ⟨mb, hb⟩
    refine ⟨ma + mb, fun σ => ?_⟩
    change a.1 σ + b.1 σ = ma + mb
    rw [ha σ, hb σ]
  smul_mem' := by
    rintro c a ⟨ma, ha⟩
    refine ⟨c • ma, fun σ => ?_⟩
    change c • a.1 σ = c • ma
    rw [ha σ]

/-- The rational Picard group $\operatorname{Pic}(X_\Sigma)_\mathbb{Q} = \operatorname{CDiv}_T(X_\Sigma)_\mathbb{Q} / M_\mathbb{Q}$. -/
abbrev PicQ {n : Nat} (F : CompleteToricFan n) : Type :=
  (CartierData F) ⧸ (PrincipalData F)

/-- The formal $\mathbb{Q}$-vector space $\bigoplus_{\tau \in \Sigma(n-1)} \mathbb{Q} \cdot \tau$
generated by the torus-invariant curves $V(\tau)$. -/
abbrev CurveSpace {n : Nat} (F : CompleteToricFan n) : Type :=
  Fin F.numWalls → ℚ

/-- The torus-invariant intersection pairing (Cox–Little–Schenck Prop. 6.3.8) between Cartier data
and formal linear combinations of torus-invariant curves:
$D \cdot (\sum_\tau c_\tau V(\tau)) = \sum_\tau c_\tau \langle m_{\sigma(\tau)} - m_{\sigma'(\tau)}, u_{\sigma',\tau} \rangle$. -/
def interPair {n : Nat} (F : CompleteToricFan n) :
    CartierData F →ₗ[ℚ] CurveSpace F →ₗ[ℚ] ℚ where
  toFun m :=
    { toFun := fun C =>
        ∑ τ : Fin F.numWalls, C τ * dotQ (m.1 (F.wallLeft τ) - m.1 (F.wallRight τ)) (F.wallStep τ)
      map_add' := fun C₁ C₂ => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun τ _ => ?_)
        exact add_mul (C₁ τ) (C₂ τ) _
      map_smul' := fun r C => by
        change ∑ τ : Fin F.numWalls, (r * C τ) * _ = r * ∑ τ : Fin F.numWalls, C τ * _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun τ _ => ?_)
        exact mul_assoc r (C τ) _ }
  map_add' m₁ m₂ := by
    apply LinearMap.ext; intro C
    change ∑ τ : Fin F.numWalls, C τ * dotQ ((m₁.1 (F.wallLeft τ) + m₂.1 (F.wallLeft τ)) -
      (m₁.1 (F.wallRight τ) + m₂.1 (F.wallRight τ))) (F.wallStep τ) =
      (∑ τ : Fin F.numWalls, C τ * dotQ (m₁.1 (F.wallLeft τ) - m₁.1 (F.wallRight τ)) (F.wallStep τ)) +
      (∑ τ : Fin F.numWalls, C τ * dotQ (m₂.1 (F.wallLeft τ) - m₂.1 (F.wallRight τ)) (F.wallStep τ))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [← mul_add]
    congr 1
    unfold dotQ
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← add_mul]
    congr 1
    change (m₁.1 (F.wallLeft τ) i + m₂.1 (F.wallLeft τ) i) -
      (m₁.1 (F.wallRight τ) i + m₂.1 (F.wallRight τ) i) =
      (m₁.1 (F.wallLeft τ) i - m₁.1 (F.wallRight τ) i) +
      (m₂.1 (F.wallLeft τ) i - m₂.1 (F.wallRight τ) i)
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, add_assoc,
        ← add_assoc (m₂.1 (F.wallLeft τ) i), add_comm (m₂.1 (F.wallLeft τ) i),
        add_assoc, ← add_assoc]
  map_smul' r m := by
    apply LinearMap.ext; intro C
    change ∑ τ : Fin F.numWalls, C τ * dotQ (r • m.1 (F.wallLeft τ) - r • m.1 (F.wallRight τ)) (F.wallStep τ) =
      r * ∑ τ : Fin F.numWalls, C τ * dotQ (m.1 (F.wallLeft τ) - m.1 (F.wallRight τ)) (F.wallStep τ)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    have hdot : dotQ (r • m.1 (F.wallLeft τ) - r • m.1 (F.wallRight τ)) (F.wallStep τ) =
        r * dotQ (m.1 (F.wallLeft τ) - m.1 (F.wallRight τ)) (F.wallStep τ) := by
      unfold dotQ
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      change (r * m.1 (F.wallLeft τ) i - r * m.1 (F.wallRight τ) i) * F.wallStep τ i =
        r * ((m.1 (F.wallLeft τ) i - m.1 (F.wallRight τ) i) * F.wallStep τ i)
      rw [← mul_sub, mul_assoc]
    rw [hdot, ← mul_assoc, mul_comm (C τ) r, mul_assoc]

/-- The induced $\mathbb{Q}$-bilinear intersection pairing on $\operatorname{Pic}(X_\Sigma)_\mathbb{Q} \times \operatorname{CurveSpace}(F)$. -/
def picCurvePair {n : Nat} (F : CompleteToricFan n) :
    PicQ F →ₗ[ℚ] CurveSpace F →ₗ[ℚ] ℚ :=
  Submodule.liftQ (PrincipalData F) (interPair F) (by
    intro m hm
    rcases hm with ⟨m₀, hm₀⟩
    rw [LinearMap.mem_ker]
    apply LinearMap.ext; intro C
    change ∑ τ : Fin F.numWalls, C τ * dotQ (m.1 (F.wallLeft τ) - m.1 (F.wallRight τ)) (F.wallStep τ) = 0
    refine Finset.sum_eq_zero (fun τ _ => ?_)
    rw [hm₀ (F.wallLeft τ), hm₀ (F.wallRight τ), sub_self]
    have h0 : dotQ (0 : Fin n → ℚ) (F.wallStep τ) = 0 := by
      unfold dotQ
      refine Finset.sum_eq_zero (fun i _ => ?_)
      exact zero_mul _
    rw [h0, mul_zero])

/-- Cartier divisor classes numerically equivalent to zero:
$D \equiv_{\mathrm{num}} 0 \iff \forall C \in \operatorname{CurveSpace}(F),\; D \cdot C = 0$. -/
def NumEquivDiv {n : Nat} (F : CompleteToricFan n) : Submodule ℚ (PicQ F) :=
  LinearMap.ker (picCurvePair F)

/-- The Néron–Severi space $N^1(X_\Sigma)_\mathbb{Q} = \operatorname{Pic}(X_\Sigma)_\mathbb{Q} / \equiv_{\mathrm{num}}$. -/
abbrev N1Upper {n : Nat} (F : CompleteToricFan n) : Type :=
  (PicQ F) ⧸ (NumEquivDiv F)

/-- Canonical surjection $\operatorname{Pic}(X_\Sigma)_\mathbb{Q} \twoheadrightarrow N^1(X_\Sigma)_\mathbb{Q}$. -/
def picToN1Upper {n : Nat} (F : CompleteToricFan n) : PicQ F →ₗ[ℚ] N1Upper F :=
  (NumEquivDiv F).mkQ

/-- Formal 1-cycles numerically equivalent to zero:
$C \equiv_{\mathrm{num}} 0 \iff \forall D \in \operatorname{Pic}(X_\Sigma)_\mathbb{Q},\; D \cdot C = 0$. -/
def NumEquivCurve {n : Nat} (F : CompleteToricFan n) : Submodule ℚ (CurveSpace F) :=
  LinearMap.ker (picCurvePair F).flip

/-- The space of 1-cycles modulo numerical equivalence
$N_1(X_\Sigma)_\mathbb{Q} = (\bigoplus_{\tau} \mathbb{Q} \cdot \tau) / \equiv_{\mathrm{num}}$. -/
abbrev N1Lower {n : Nat} (F : CompleteToricFan n) : Type :=
  (CurveSpace F) ⧸ (NumEquivCurve F)

/-- Canonical linear map $N_1(X_\Sigma)_\mathbb{Q} \to \operatorname{Pic}(X_\Sigma)_\mathbb{Q}^\vee$
induced by the intersection pairing. -/
def n1LowerToPicDual {n : Nat} (F : CompleteToricFan n) :
    N1Lower F →ₗ[ℚ] Module.Dual ℚ (PicQ F) :=
  Submodule.liftQ (NumEquivCurve F) (picCurvePair F).flip (le_refl _)

/-- For any curve-relation subspace $R \le \operatorname{NumEquivCurve}(F)$ (such as rational or
homological equivalence of 1-cycles in $\bigoplus_\tau \mathbb{Q} \cdot \tau$), the canonical
surjection $(\operatorname{CurveSpace}(F) / R) \twoheadrightarrow N_1(X_\Sigma)_\mathbb{Q}$. -/
def curveQuotToN1Lower {n : Nat} (F : CompleteToricFan n)
    (R : Submodule ℚ (CurveSpace F)) (hR : R ≤ NumEquivCurve F) :
    (CurveSpace F ⧸ R) →ₗ[ℚ] N1Lower F :=
  Submodule.mapQ R (NumEquivCurve F) LinearMap.id hR

/-- Main theorem for MathOverflow 61707:
1. For every complete toric fan $F$, numerical equivalence of torus-invariant Cartier divisors
   coincides with linear equivalence ($\operatorname{NumEquivDiv}(F) = \bot$), so
   $\operatorname{Pic}(X_\Sigma)_\mathbb{Q} \twoheadrightarrow N^1(X_\Sigma)_\mathbb{Q}$ is an
   isomorphism (Cox–Little–Schenck Proposition 6.3.15).
2. For every complete toric fan $F$, the intersection pairing induces a $\mathbb{Q}$-linear
   isomorphism $N_1(X_\Sigma)_\mathbb{Q} \xrightarrow{\sim} \operatorname{Pic}(X_\Sigma)_\mathbb{Q}^\vee$.
3. For any curve-relation subspace $R \le \operatorname{NumEquivCurve}(F)$ on $\bigoplus_\tau \mathbb{Q}\cdot\tau$,
   the canonical surjection $(\operatorname{CurveSpace}(F)/R) \twoheadrightarrow N_1(X_\Sigma)_\mathbb{Q}$
   is bijective if and only if $R = \operatorname{NumEquivCurve}(F)$ (equivalently, if and only if
   the induced pairing with $\operatorname{Pic}(X_\Sigma)_\mathbb{Q}$ is left-nondegenerate on
   $\operatorname{CurveSpace}(F)/R$).
4. Non-vacuity: there exists a $2$-dimensional complete toric fan $F$ (the fan of
   $\mathbb{P}^1 \times \mathbb{P}^1$) with $\operatorname{Pic}(X_\Sigma)_\mathbb{Q} \simeq_\mathbb{Q} \mathbb{Q}^2$,
   $N^1(X_\Sigma)_\mathbb{Q} \simeq_\mathbb{Q} \mathbb{Q}^2$, and
   $N_1(X_\Sigma)_\mathbb{Q} \simeq_\mathbb{Q} \mathbb{Q}^2$. -/
theorem main :
    (∀ {n : Nat} (F : CompleteToricFan n),
      NumEquivDiv F = ⊥ ∧ Function.Bijective (picToN1Upper F)) ∧
    (∀ {n : Nat} (F : CompleteToricFan n),
      Function.Bijective (n1LowerToPicDual F)) ∧
    (∀ {n : Nat} (F : CompleteToricFan n) (R : Submodule ℚ (CurveSpace F))
        (hR : R ≤ NumEquivCurve F),
      Function.Bijective (curveQuotToN1Lower F R hR) ↔ R = NumEquivCurve F) ∧
    (∃ F : CompleteToricFan 2,
      Nonempty (PicQ F ≃ₗ[ℚ] (Fin 2 → ℚ)) ∧
      Nonempty (N1Upper F ≃ₗ[ℚ] (Fin 2 → ℚ)) ∧
      Nonempty (N1Lower F ≃ₗ[ℚ] (Fin 2 → ℚ))) := by
  sorry

end OMA.S_mo_61707
