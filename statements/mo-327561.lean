import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Continuous and Bornological Hochschild Homology (MO 327561)

MathOverflow question 327561 asks:
1. For a complex locally convex algebra `A` (with its induced convex bornology), what is the
   relation between continuous Hochschild homology (using the completed topological projective
   tensor product `⊗̂_π`) and bornological Hochschild homology (using the completed bornological
   tensor product `⊗̂_born`)? Are they equivalent, and when do they agree?
2. In the special cases `A = ℂ[V]` and `A = ℂ[[V]]` for a finite-dimensional complex vector
   space `V`, do these Hochschild homologies reduce to the standard algebraic Hochschild homology?

We formalize from first principles:
1. Locally convex seminorm families `LCSeminormFamily`, convex bornologies `ConvexBornology`,
   the von Neumann bornology `vonNeumannBornology` induced by a locally convex topology, and
   the fine convex bornology `fineBornology`.
2. Comparison of jointly continuous vs. bornologically bounded bilinear maps (which govern the
   universal properties of `⊗̂_π` and `⊗̂_born`):
   (a) Every jointly continuous bilinear map between locally convex spaces is bounded for their
       von Neumann bornologies.
   (b) On normed `ℂ`-spaces (hence on Banach algebras), a bilinear map is jointly continuous if
       and only if it is bounded for the von Neumann bornologies, so the topological and
       bornological projective tensor products (and Hochschild chains) coincide.
   (c) For the fine convex bornology on any `ℂ`-vector space, every `ℂ`-bilinear map is
       automatically bounded, so the bornological tensor product reduces to the algebraic tensor
       product `⊗_ℂ`.
3. The algebraic Hochschild chain complex `(C₀(A), C₁(A), C₂(A), b₁, b₂)` with `b₁ ∘ b₂ = 0`
   for every associative `ℂ`-algebra `A`, and the complete Q2 dichotomy for `V = ℂ`:
   (a) For `A = ℂ[x]` (`Polynomial ℂ`) with the fine bornology, every bilinear map is bounded
       and the algebraic HKR map `f ⊗ g ↦ f · g'` induces a `ℂ`-linear isomorphism
       `HH₁^alg(ℂ[x]) = (ℂ[x] ⊗_ℂ ℂ[x]) / im(b₂) ≃ ℂ[x]`.
   (b) For `A = ℂ[[x]]` (`PowerSeries ℂ`), reduction to algebraic Hochschild homology strictly
       fails both at the chain level (the diagonal series `∑ x^k y^k` in the completed tensor
       square `ℂ[[x, y]]` is not in the image of `ℂ[[x]] ⊗_ℂ ℂ[[x]]`) and at the homology level
       (the Hochschild 1-cycle `1 ⊗ exp(X) - exp(X) ⊗ X` lies in the kernel of the formal HKR
       map `f ⊗ g ↦ f · g'` into `HH₁^top(ℂ[[x]]) ≅ ℂ[[x]] dx`, yet is strictly nonzero in
       `HH₁^alg(ℂ[[x]]) = (ℂ[[x]] ⊗_ℂ ℂ[[x]]) / im(b₂)`).
-/

namespace OMA.S_mo_327561

open scoped TensorProduct

/-- A family of `ℂ`-vector-space seminorms defining a locally convex topology on `E`. -/
structure LCSeminormFamily (E : Type) [AddCommGroup E] [Module ℂ E] where
  Index : Type
  seminorm : Index → E → ℝ
  nonneg : ∀ i x, 0 ≤ seminorm i x
  map_zero : ∀ i, seminorm i 0 = 0
  add_le : ∀ i x y, seminorm i (x + y) ≤ seminorm i x + seminorm i y
  smul : ∀ i (c : ℂ) x, seminorm i (c • x) = ‖c‖ * seminorm i x

/-- A convex bornology on a `ℂ`-vector space `E`, specified by its family of bounded subsets. -/
structure ConvexBornology (E : Type) [AddCommGroup E] [Module ℂ E] where
  IsBounded : Set E → Prop
  singleton_bounded : ∀ x : E, IsBounded {x}
  subset_bounded : ∀ {S T : Set E}, S ⊆ T → IsBounded T → IsBounded S
  union_bounded : ∀ {S T : Set E}, IsBounded S → IsBounded T → IsBounded (S ∪ T)
  smul_bounded : ∀ (c : ℂ) {S : Set E}, IsBounded S → IsBounded ((fun x => c • x) '' S)
  add_bounded : ∀ {S T : Set E}, IsBounded S → IsBounded T →
    IsBounded {z : E | ∃ x ∈ S, ∃ y ∈ T, z = x + y}
  balanced_hull_bounded : ∀ {S : Set E}, IsBounded S →
    IsBounded {z : E | ∃ c : ℂ, ‖c‖ ≤ 1 ∧ ∃ x ∈ S, z = c • x}

/-- The von Neumann bornology induced by a locally convex seminorm family: a subset `S` is
bounded iff every seminorm in the family is bounded above on `S`. -/
def vonNeumannBornology {E : Type} [AddCommGroup E] [Module ℂ E]
    (L : LCSeminormFamily E) : ConvexBornology E where
  IsBounded S := ∀ i : L.Index, ∃ M : ℝ, ∀ x ∈ S, L.seminorm i x ≤ M
  singleton_bounded x i := ⟨L.seminorm i x, fun y hy => by rw [hy]⟩
  subset_bounded hST hT i := by
    rcases hT i with ⟨M, hM⟩
    exact ⟨M, fun x hx => hM x (hST hx)⟩
  union_bounded hS hT i := by
    rcases hS i with ⟨Ms, hMs⟩
    rcases hT i with ⟨Mt, hMt⟩
    refine ⟨max Ms Mt, fun x hx => ?_⟩
    rcases hx with h1 | h2
    · exact le_trans (hMs x h1) (le_max_left _ _)
    · exact le_trans (hMt x h2) (le_max_right _ _)
  smul_bounded c {_} hS i := by
    rcases hS i with ⟨M, hM⟩
    refine ⟨‖c‖ * max M 0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [L.smul]
    exact mul_le_mul_of_nonneg_left (le_trans (hM x hx) (le_max_left _ _)) (norm_nonneg c)
  add_bounded hS hT i := by
    rcases hS i with ⟨Ms, hMs⟩
    rcases hT i with ⟨Mt, hMt⟩
    refine ⟨Ms + Mt, ?_⟩
    rintro z ⟨x, hx, y, hy, rfl⟩
    exact le_trans (L.add_le i x y) (add_le_add (hMs x hx) (hMt y hy))
  balanced_hull_bounded hS i := by
    rcases hS i with ⟨M, hM⟩
    refine ⟨max M 0, ?_⟩
    rintro z ⟨c, hc, x, hx, rfl⟩
    rw [L.smul]
    have h1 : L.seminorm i x ≤ max M 0 := le_trans (hM x hx) (le_max_left _ _)
    have h2 : 0 ≤ max M 0 := le_max_right _ _
    calc ‖c‖ * L.seminorm i x ≤ 1 * max M 0 :=
          mul_le_mul hc h1 (L.nonneg i x) zero_le_one
      _ = max M 0 := one_mul _

/-- The locally convex seminorm family on a normed `ℂ`-vector space consisting of its single norm. -/
def normedLC (E : Type) [SeminormedAddCommGroup E] [NormedSpace ℂ E] : LCSeminormFamily E where
  Index := Unit
  seminorm _ x := ‖x‖
  nonneg _ x := norm_nonneg x
  map_zero _ := norm_zero
  add_le _ x y := norm_add_le x y
  smul _ c x := norm_smul c x

/-- The fine convex bornology on a `ℂ`-vector space `E`: a subset is bounded iff it is contained
in the balanced box `∑ c_i • v_i` (`‖c_i‖ ≤ R`) of some finite family of vectors. -/
def fineBornology (E : Type) [AddCommGroup E] [Module ℂ E] : ConvexBornology E where
  IsBounded S := ∃ (k : ℕ) (v : Fin k → E) (R : ℝ), 0 ≤ R ∧
    ∀ x ∈ S, ∃ c : Fin k → ℂ, (∀ j, ‖c j‖ ≤ R) ∧ x = ∑ j : Fin k, c j • v j
  singleton_bounded x := by
    refine ⟨1, fun _ => x, 1, zero_le_one, fun y hy => ?_⟩
    rw [Set.mem_singleton_iff.mp hy]
    refine ⟨fun _ => 1, fun _ => by simp, ?_⟩
    simp
  subset_bounded hST hT := by
    rcases hT with ⟨k, v, R, hR, hcov⟩
    exact ⟨k, v, R, hR, fun x hx => hcov x (hST hx)⟩
  union_bounded hS hT := by
    rcases hS with ⟨k1, v1, R1, hR1, hcov1⟩
    rcases hT with ⟨k2, v2, R2, hR2, hcov2⟩
    refine ⟨k1 + k2, Fin.append v1 v2, max R1 R2, le_trans hR1 (le_max_left _ _), fun x hx => ?_⟩
    rcases hx with h1 | h2
    · rcases hcov1 x h1 with ⟨c, hc, rfl⟩
      refine ⟨Fin.append c (fun _ => 0), fun j => ?_, ?_⟩
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · simpa [Fin.append_left] using le_trans (hc i) (le_max_left _ _)
        · simpa [Fin.append_right] using le_trans hR1 (le_max_left _ _)
      · rw [Fin.sum_univ_add]
        simp [Fin.append_left, Fin.append_right]
    · rcases hcov2 x h2 with ⟨c, hc, rfl⟩
      refine ⟨Fin.append (fun _ => 0) c, fun j => ?_, ?_⟩
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · simpa [Fin.append_left] using le_trans hR1 (le_max_left _ _)
        · simpa [Fin.append_right] using le_trans (hc i) (le_max_right _ _)
      · rw [Fin.sum_univ_add]
        simp [Fin.append_left, Fin.append_right]
  smul_bounded a {_} hS := by
    rcases hS with ⟨k, v, R, hR, hcov⟩
    refine ⟨k, v, ‖a‖ * R, mul_nonneg (norm_nonneg a) hR, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rcases hcov x hx with ⟨c, hc, rfl⟩
    refine ⟨fun j => a * c j, fun j => ?_, ?_⟩
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hc j) (norm_nonneg a)
    · dsimp only
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul]
  add_bounded hS hT := by
    rcases hS with ⟨k1, v1, R1, hR1, hcov1⟩
    rcases hT with ⟨k2, v2, R2, hR2, hcov2⟩
    refine ⟨k1 + k2, Fin.append v1 v2, max R1 R2, le_trans hR1 (le_max_left _ _), ?_⟩
    rintro z ⟨x, hx, y, hy, rfl⟩
    rcases hcov1 x hx with ⟨c1, hc1, rfl⟩
    rcases hcov2 y hy with ⟨c2, hc2, rfl⟩
    refine ⟨Fin.append c1 c2, fun j => ?_, ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simpa [Fin.append_left] using le_trans (hc1 i) (le_max_left _ _)
      · simpa [Fin.append_right] using le_trans (hc2 i) (le_max_right _ _)
    · rw [Fin.sum_univ_add]
      simp [Fin.append_left, Fin.append_right]
  balanced_hull_bounded hS := by
    rcases hS with ⟨k, v, R, hR, hcov⟩
    refine ⟨k, v, R, hR, ?_⟩
    rintro z ⟨a, ha, x, hx, rfl⟩
    rcases hcov x hx with ⟨c, hc, rfl⟩
    refine ⟨fun j => a * c j, fun j => ?_, ?_⟩
    · rw [norm_mul]
      calc ‖a‖ * ‖c j‖ ≤ 1 * R := mul_le_mul ha (hc j) (norm_nonneg _) zero_le_one
        _ = R := one_mul R
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul]

/-- Joint continuity of a `ℂ`-bilinear map between locally convex spaces (governing `⊗̂_π`). -/
def IsJointlyContinuousBilinear {E F G : Type}
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] [AddCommGroup G] [Module ℂ G]
    (LE : LCSeminormFamily E) (LF : LCSeminormFamily F) (LG : LCSeminormFamily G)
    (B : E →ₗ[ℂ] F →ₗ[ℂ] G) : Prop :=
  ∀ k : LG.Index, ∃ (n m : ℕ) (i : Fin n → LE.Index) (j : Fin m → LF.Index) (C : ℝ), 0 ≤ C ∧
    ∀ (x : E) (y : F),
      LG.seminorm k (B x y) ≤
        C * (∑ a : Fin n, LE.seminorm (i a) x) * (∑ b : Fin m, LF.seminorm (j b) y)

/-- Bornological boundedness of a `ℂ`-bilinear map (governing `⊗̂_born`): images of products of
bounded subsets are bounded. -/
def IsBoundedBilinear {E F G : Type}
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] [AddCommGroup G] [Module ℂ G]
    (BE : ConvexBornology E) (BF : ConvexBornology F) (BG : ConvexBornology G)
    (B : E →ₗ[ℂ] F →ₗ[ℂ] G) : Prop :=
  ∀ S : Set E, BE.IsBounded S → ∀ T : Set F, BF.IsBounded T →
    BG.IsBounded {z : G | ∃ x ∈ S, ∃ y ∈ T, z = B x y}

/-- Hochschild boundary `b₁ : A ⊗_ℂ A → A`, `b₁(a ⊗ b) = a * b - b * a`. -/
noncomputable def hochschildB1 (A : Type) [Ring A] [Algebra ℂ A] :
    (A ⊗[ℂ] A) →ₗ[ℂ] A :=
  LinearMap.mul' ℂ A - (LinearMap.mul' ℂ A).comp (TensorProduct.comm ℂ A A).toLinearMap

/-- Hochschild boundary `b₂ : (A ⊗_ℂ A) ⊗_ℂ A → A ⊗_ℂ A`,
`b₂((a ⊗ b) ⊗ c) = (a * b) ⊗ c - a ⊗ (b * c) + (c * a) ⊗ b`. -/
noncomputable def hochschildB2 (A : Type) [Ring A] [Algebra ℂ A] :
    ((A ⊗[ℂ] A) ⊗[ℂ] A) →ₗ[ℂ] (A ⊗[ℂ] A) :=
  TensorProduct.map (LinearMap.mul' ℂ A) LinearMap.id -
  (TensorProduct.map LinearMap.id (LinearMap.mul' ℂ A)).comp
    (TensorProduct.assoc ℂ A A A).toLinearMap +
  (TensorProduct.map (LinearMap.mul' ℂ A) LinearMap.id).comp
    ((TensorProduct.assoc ℂ A A A).symm.toLinearMap.comp
      (TensorProduct.comm ℂ (A ⊗[ℂ] A) A).toLinearMap)

/-- The algebraic HKR map `Polynomial ℂ ⊗_ℂ Polynomial ℂ → Polynomial ℂ`, `f ⊗ g ↦ f * g'`. -/
noncomputable def polyHKR : (Polynomial ℂ ⊗[ℂ] Polynomial ℂ) →ₗ[ℂ] Polynomial ℂ :=
  TensorProduct.lift
    { toFun := fun f =>
        { toFun := fun g => f * Polynomial.derivative g
          map_add' := fun g₁ g₂ => by rw [map_add, mul_add]
          map_smul' := fun c g => by
            simp only [RingHom.id_apply, map_smul, mul_smul_comm] }
      map_add' := fun f₁ f₂ => by
        apply LinearMap.ext; intro g
        change (f₁ + f₂) * Polynomial.derivative g =
          f₁ * Polynomial.derivative g + f₂ * Polynomial.derivative g
        rw [add_mul]
      map_smul' := fun c f => by
        apply LinearMap.ext; intro g
        change (c • f) * Polynomial.derivative g = c • (f * Polynomial.derivative g)
        rw [smul_mul_assoc] }

/-- The formal/continuous HKR map `PowerSeries ℂ ⊗_ℂ PowerSeries ℂ → PowerSeries ℂ`,
`f ⊗ g ↦ f * g'`, representing the canonical map `HH₁^alg(ℂ[[x]]) → HH₁^top(ℂ[[x]]) ≅ ℂ[[x]] dx`. -/
noncomputable def powerSeriesHKR : (PowerSeries ℂ ⊗[ℂ] PowerSeries ℂ) →ₗ[ℂ] PowerSeries ℂ :=
  TensorProduct.lift
    { toFun := fun f =>
        { toFun := fun g => f * PowerSeries.derivative ℂ g
          map_add' := fun g₁ g₂ => by rw [map_add, mul_add]
          map_smul' := fun c g => by
            simp only [RingHom.id_apply]
            rw [(PowerSeries.derivative ℂ).map_smul c g, mul_smul_comm] }
      map_add' := fun f₁ f₂ => by
        apply LinearMap.ext; intro g
        change (f₁ + f₂) * PowerSeries.derivative ℂ g =
          f₁ * PowerSeries.derivative ℂ g + f₂ * PowerSeries.derivative ℂ g
        rw [add_mul]
      map_smul' := fun c f => by
        apply LinearMap.ext; intro g
        change (c • f) * PowerSeries.derivative ℂ g = c • (f * PowerSeries.derivative ℂ g)
        rw [smul_mul_assoc] }

/-- Canonical bilinear embedding of the algebraic tensor square `ℂ[[x]] ⊗_ℂ ℂ[[x]]` into the
completed tensor square `ℂ[[x, y]]` (represented by bivariate coefficient arrays `ℕ → ℕ → ℂ`). -/
noncomputable def powerSeriesTensorToBivariate :
    (PowerSeries ℂ ⊗[ℂ] PowerSeries ℂ) →ₗ[ℂ] (ℕ → ℕ → ℂ) :=
  TensorProduct.lift
    { toFun := fun f =>
        { toFun := fun g m n => PowerSeries.coeff m f * PowerSeries.coeff n g
          map_add' := fun g₁ g₂ => by
            funext m n
            change PowerSeries.coeff m f * PowerSeries.coeff n (g₁ + g₂) =
              PowerSeries.coeff m f * PowerSeries.coeff n g₁ +
              PowerSeries.coeff m f * PowerSeries.coeff n g₂
            rw [map_add, mul_add]
          map_smul' := fun c g => by
            funext m n
            change PowerSeries.coeff m f * PowerSeries.coeff n (c • g) =
              c * (PowerSeries.coeff m f * PowerSeries.coeff n g)
            rw [map_smul, smul_eq_mul]
            ring }
      map_add' := fun f₁ f₂ => by
        ext g m n
        change PowerSeries.coeff m (f₁ + f₂) * PowerSeries.coeff n g =
          PowerSeries.coeff m f₁ * PowerSeries.coeff n g +
          PowerSeries.coeff m f₂ * PowerSeries.coeff n g
        rw [map_add, add_mul]
      map_smul' := fun c f => by
        ext g m n
        change PowerSeries.coeff m (c • f) * PowerSeries.coeff n g =
          c * (PowerSeries.coeff m f * PowerSeries.coeff n g)
        rw [map_smul, smul_eq_mul]
        ring }

theorem main :
    -- (1) Q1: Relation between continuous (⊗̂_π) and bornological (⊗̂_born) bilinear maps
    --     (a) Every jointly continuous bilinear map is von Neumann bornologically bounded.
    (∀ (E F G : Type) [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
      [AddCommGroup G] [Module ℂ G]
      (LE : LCSeminormFamily E) (LF : LCSeminormFamily F) (LG : LCSeminormFamily G)
      (B : E →ₗ[ℂ] F →ₗ[ℂ] G),
      IsJointlyContinuousBilinear LE LF LG B →
        IsBoundedBilinear (vonNeumannBornology LE) (vonNeumannBornology LF)
          (vonNeumannBornology LG) B) ∧
    --     (b) On normed ℂ-spaces (hence Banach algebras), joint continuity and von Neumann
    --         bornological boundedness are strictly equivalent.
    (∀ (E F G : Type) [SeminormedAddCommGroup E] [NormedSpace ℂ E]
      [SeminormedAddCommGroup F] [NormedSpace ℂ F]
      [SeminormedAddCommGroup G] [NormedSpace ℂ G]
      (B : E →ₗ[ℂ] F →ₗ[ℂ] G),
      IsJointlyContinuousBilinear (normedLC E) (normedLC F) (normedLC G) B ↔
        IsBoundedBilinear (vonNeumannBornology (normedLC E))
          (vonNeumannBornology (normedLC F)) (vonNeumannBornology (normedLC G)) B) ∧
    --     (c) Under the fine convex bornology, every ℂ-bilinear map is automatically bounded,
    --         so bornological tensor products reduce to algebraic tensor products.
    (∀ (E F G : Type) [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
      [AddCommGroup G] [Module ℂ G] (B : E →ₗ[ℂ] F →ₗ[ℂ] G),
      IsBoundedBilinear (fineBornology E) (fineBornology F) (fineBornology G) B) ∧
    -- (2) Chain complex identity b₁ ∘ b₂ = 0 for every associative ℂ-algebra, and Q2 for ℂ[x]:
    --     exact HKR isomorphism HH₁^alg(ℂ[x]) = (ℂ[x] ⊗_ℂ ℂ[x]) / im(b₂) ≃ ℂ[x].
    (∀ (A : Type) [Ring A] [Algebra ℂ A],
      (hochschildB1 A).comp (hochschildB2 A) = 0) ∧
    (LinearMap.ker polyHKR = LinearMap.range (hochschildB2 (Polynomial ℂ)) ∧
      Function.Surjective polyHKR) ∧
    -- (3) Q2 for ℂ[[x]]: strict failure of reduction to algebraic Hochschild homology at both
    --     the chain level (completed vs. algebraic tensor square) and the HH₁ homology level.
    ((∃ D : ℕ → ℕ → ℂ, (∀ m n : ℕ, D m n = if m = n then 1 else 0) ∧
        D ∉ LinearMap.range powerSeriesTensorToBivariate) ∧
      (LinearMap.range (hochschildB2 (PowerSeries ℂ)) ≤ LinearMap.ker powerSeriesHKR) ∧
      (let z : PowerSeries ℂ ⊗[ℂ] PowerSeries ℂ :=
        (1 : PowerSeries ℂ) ⊗ₜ[ℂ] PowerSeries.exp ℂ -
        PowerSeries.exp ℂ ⊗ₜ[ℂ] PowerSeries.X
       powerSeriesHKR z = 0 ∧ z ∉ LinearMap.range (hochschildB2 (PowerSeries ℂ)))) := by
  sorry

end OMA.S_mo_327561
