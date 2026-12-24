import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic

/-!
# Non-uniform lattices and parabolic subgroups in Lie groups (`mo-442621`)

Formalization of the negative answer (counterexample) and corrected $\mathbb{Q}$-parabolic
statement for MathOverflow question 442621:

For a connected semisimple Lie group $G$ and a non-uniform irreducible lattice $\Lambda < G$,
there need NOT exist a minimal parabolic subgroup $P$ of the ambient real Lie group $G$
whose unipotent radical $R_u(P)$ intersects $\Lambda$ in a lattice. Rather, one obtains a
minimal $\Lambda$-rational ($\mathbb{Q}$-)parabolic subgroup $P_{\mathbb{Q}}$, which fails
to be minimal in $G$ whenever $\mathbb{Q}\text{-rank}(\Lambda) < \mathbb{R}\text{-rank}(G)$.

Explicit counterexample: $Q(x) = x_0 x_4 + x_1^2 + x_2^2 - 3 x_3^2$ on $\mathbb{R}^5$,
with $G = \operatorname{SO}_0(Q, \mathbb{R}) \cong \operatorname{SO}_0(3, 2)$ ($\mathbb{R}$-rank $2$)
and $\Lambda = \operatorname{SO}(Q, \mathbb{Z})$ ($\mathbb{Q}$-rank $1$).
- Over $\mathbb{R}$, $Q$ is isometric to the split form of signature $(3,2)$.
- Over $\mathbb{Q}$, $Q$ is isotropic ($Q(e_0) = 0$) yet admits no $2$-dimensional totally
  isotropic subspace ($\mathbb{Q}$-Witt index $1$).
- The minimal $\mathbb{Q}$-parabolic $P_{\mathbb{Q}} = \operatorname{Stab}(\mathbb{R} e_0)$
  has unipotent radical $U_{\mathbb{Q}} \cong \mathbb{R}^3$ intersecting $\Lambda$ in the
  cocompact lattice $u_Q(\mathbb{Z}^3) \cong \mathbb{Z}^3$, witnessing non-uniformity.
- For every minimal parabolic subgroup $P = \operatorname{Stab}_G(0 \subset L \subset W)$ of
  $G$, the full unipotent radical $U = R_u(P)$ uniquely recovers the maximal isotropic flag
  $(L, W)$ via its ascending fixed-point subspaces, whereas $U \cap \Lambda$ cannot recover
  $(L, W)$ (otherwise $W$ would be defined over $\mathbb{Q}$, contradicting $\mathbb{Q}$-Witt
  index $1$), so $U \cap \Lambda$ cannot be Zariski-dense or a lattice in $U$.
-/

namespace OMA.S_mo_442621

open Matrix

/-- Integer Gram matrix of $2 Q(x) = 2(x_0 x_4 + x_1^2 + x_2^2 - 3 x_3^2)$. -/
def qMat : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![0, 0, 0, 0, 1],
    ![0, 2, 0, 0, 0],
    ![0, 0, 2, 0, 0],
    ![0, 0, 0, -6, 0],
    ![1, 0, 0, 0, 0]]

/-- Real Gram matrix of $2 Q$. -/
def qMatR : Matrix (Fin 5) (Fin 5) ℝ :=
  qMat.map (Int.castRingHom ℝ)

/-- Rational Gram matrix of $2 Q$. -/
def qMatQ : Matrix (Fin 5) (Fin 5) ℚ :=
  qMat.map (Int.castRingHom ℚ)

/-- Standard split Gram matrix of signature $(3, 2)$, representing $2(y_0 y_4 + y_1 y_3 + y_2^2)$. -/
def stdMat : Matrix (Fin 5) (Fin 5) ℝ :=
  ![![0, 0, 0, 0, 1],
    ![0, 0, 0, 1, 0],
    ![0, 0, 2, 0, 0],
    ![0, 1, 0, 0, 0],
    ![1, 0, 0, 0, 0]]

/-- Explicit $\mathbb{R}^3$-parametrization of the unipotent radical $U_{\mathbb{Q}}$ of the
minimal $\mathbb{Q}$-parabolic subgroup $P_{\mathbb{Q}} = \operatorname{Stab}(\mathbb{R} e_0)$
in $\operatorname{SO}(Q, \mathbb{R})$. -/
def uQ (a b c : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  ![![1, -2 * a, -2 * b, 6 * c, -a ^ 2 - b ^ 2 + 3 * c ^ 2],
    ![0, 1, 0, 0, a],
    ![0, 0, 1, 0, b],
    ![0, 0, 0, 1, c],
    ![0, 0, 0, 0, 1]]

/-- The unipotent radical $R_u(P)$ of the minimal parabolic subgroup
$P = \operatorname{Stab}_{\operatorname{SO}(Q, \mathbb{R})}(0 \subset L \subset W)$,
where $L = \mathbb{R} v_1$ and $W = \operatorname{span}_{\mathbb{R}}\{v_1, v_2\}$ form a
maximal isotropic flag for $Q$. -/
def minParabolicUnip (v₁ v₂ : Fin 5 → ℝ) : Set (Matrix (Fin 5) (Fin 5) ℝ) :=
  {g | gᵀ * qMatR * g = qMatR ∧ g.det = 1 ∧
    g.mulVec v₁ = v₁ ∧
    (∃ c : ℝ, g.mulVec v₂ - v₂ = c • v₁) ∧
    (∀ w : Fin 5 → ℝ, dotProduct v₁ (qMatR.mulVec w) = 0 →
      dotProduct v₂ (qMatR.mulVec w) = 0 →
      ∃ c₁ c₂ : ℝ, g.mulVec w - w = c₁ • v₁ + c₂ • v₂) ∧
    (∀ x : Fin 5 → ℝ, dotProduct v₁ (qMatR.mulVec x) = 0 →
      dotProduct v₁ (qMatR.mulVec (g.mulVec x - x)) = 0 ∧
      dotProduct v₂ (qMatR.mulVec (g.mulVec x - x)) = 0) ∧
    (∀ x : Fin 5 → ℝ, dotProduct v₁ (qMatR.mulVec (g.mulVec x - x)) = 0)}

/-- Main theorem resolving `mo-442621`: $\Lambda = \operatorname{SO}(Q, \mathbb{Z})$ in
$G = \operatorname{SO}(Q, \mathbb{R}) \cong \operatorname{SO}(3,2)$ is a non-uniform
arithmetic lattice of $\mathbb{Q}$-rank $1 < 2 = \mathbb{R}\text{-rank}(G)$ whose minimal
$\mathbb{Q}$-parabolic unipotent radical $U_{\mathbb{Q}}$ intersects $\Lambda$ in a lattice
$\mathbb{Z}^3$, whereas for every minimal parabolic subgroup $P$ of $G$, $R_u(P) \cap \Lambda$
fails to recover the isotropic flag of $P$ and hence cannot be Zariski-dense or a lattice
in $R_u(P)$. -/
theorem main :
    -- 1. Real rank 2: Q is isometric over ℝ to the split signature-(3,2) form
    (∃ P : Matrix (Fin 5) (Fin 5) ℝ, P.det ≠ 0 ∧ Pᵀ * qMatR * P = stdMat) ∧
    -- 2. Q-rank is exactly 1: isotropic over ℚ, with no 2D totally isotropic ℚ-subspace
    (∃ v : Fin 5 → ℚ, v ≠ 0 ∧ dotProduct v (qMatQ.mulVec v) = 0) ∧
    (¬ ∃ u v : Fin 5 → ℚ, LinearIndependent ℚ ![u, v] ∧
      ∀ a b : ℚ, dotProduct (a • u + b • v) (qMatQ.mulVec (a • u + b • v)) = 0) ∧
    -- 3. Minimal Q-parabolic unipotent radical U_Q ≅ ℝ³ meets SO(Q, ℤ) in uQ(ℤ³) ≅ ℤ³
    (∀ a b c : ℝ, (uQ a b c)ᵀ * qMatR * uQ a b c = qMatR ∧ (uQ a b c).det = 1 ∧
      (uQ a b c - 1) ^ 3 = 0) ∧
    (∀ a₁ b₁ c₁ a₂ b₂ c₂ : ℝ,
      uQ a₁ b₁ c₁ * uQ a₂ b₂ c₂ = uQ (a₁ + a₂) (b₁ + b₂) (c₁ + c₂)) ∧
    (∀ a b c : ℝ,
      (∃ M : Matrix (Fin 5) (Fin 5) ℤ, Mᵀ * qMat * M = qMat ∧ M.det = 1 ∧
        M.map (Int.castRingHom ℝ) = uQ a b c) ↔
      (∃ m n k : ℤ, a = m ∧ b = n ∧ c = k)) ∧
    (uQ 1 0 0 ≠ 1) ∧
    -- 4. Full real unipotent radical R_u(P) of any minimal parabolic P recovers (L, W)
    (∀ v₁ v₂ : Fin 5 → ℝ, LinearIndependent ℝ ![v₁, v₂] →
      (∀ a b : ℝ, dotProduct (a • v₁ + b • v₂) (qMatR.mulVec (a • v₁ + b • v₂)) = 0) →
      (∀ x : Fin 5 → ℝ, (∀ g ∈ minParabolicUnip v₁ v₂, g.mulVec x = x) ↔
        ∃ c : ℝ, x = c • v₁) ∧
      (∀ x : Fin 5 → ℝ,
        (∀ g ∈ minParabolicUnip v₁ v₂, ∃ c : ℝ, g.mulVec x - x = c • v₁) ↔
        ∃ c₁ c₂ : ℝ, x = c₁ • v₁ + c₂ • v₂)) ∧
    -- 5. Obstruction: for every minimal parabolic P of G, R_u(P) ∩ SO(Q, ℤ) cannot recover (L, W)
    (∀ v₁ v₂ : Fin 5 → ℝ, LinearIndependent ℝ ![v₁, v₂] →
      (∀ a b : ℝ, dotProduct (a • v₁ + b • v₂) (qMatR.mulVec (a • v₁ + b • v₂)) = 0) →
      ¬ ((∀ x : Fin 5 → ℝ,
            (∀ g ∈ minParabolicUnip v₁ v₂,
              (∃ M : Matrix (Fin 5) (Fin 5) ℤ, Mᵀ * qMat * M = qMat ∧ M.det = 1 ∧
                M.map (Int.castRingHom ℝ) = g) → g.mulVec x = x) ↔
            ∃ c : ℝ, x = c • v₁) ∧
         (∀ x : Fin 5 → ℝ,
            (∀ g ∈ minParabolicUnip v₁ v₂,
              (∃ M : Matrix (Fin 5) (Fin 5) ℤ, Mᵀ * qMat * M = qMat ∧ M.det = 1 ∧
                M.map (Int.castRingHom ℝ) = g) → ∃ c : ℝ, g.mulVec x - x = c • v₁) ↔
            ∃ c₁ c₂ : ℝ, x = c₁ • v₁ + c₂ • v₂))) := by
  sorry

end OMA.S_mo_442621
