import Mathlib

/-!
# The left regular representation of the Jacobi groups over local fields of characteristic >2 is type I?

Source: https://mathoverflow.net/questions/227551
Credit: @chenyangsu

Let K be a non-archimedean local field of characteristic > 2. Consider the Jacobi group
G = H_{2n+1}(K) ⋊ Sp_{2n}(K), the semidirect product of the Heisenberg group H_{2n+1}(K)
with the symplectic group Sp_{2n}(K). The question asks whether the left regular
representation of G is of type I.

Formalization notes:
* A non-archimedean local field K of characteristic > 2 is formalized using Mathlib's
  `IsNonarchimedeanLocalField K` together with `2 < ringChar K`.
* The symplectic vector space V = K^{2n} is `Fin n ⊕ Fin n → K` with the canonical
  alternating form `ω(v, w) = v ⬝ᵥ (J *ᵥ w)` associated to Mathlib's `Matrix.J (Fin n) K`,
  preserved by `Matrix.symplecticGroup (Fin n) K`.
* The Heisenberg group `HeisenbergGroup n K` has underlying space `V × K` with
  multiplication `(v, z) * (v', z') = (v + v', z + z' + 2⁻¹ * ω(v, v'))` and inverse
  `(-v, -z)`. Since `2 < ringChar K`, `2 ≠ 0` in `K` and this gives the standard
  Heisenberg group law with commutator `[(v, 0), (w, 0)] = (0, ω(v, w))`.
* The symplectic group acts on `HeisenbergGroup n K` by `g • (v, z) = (g *ᵥ v, z)`,
  and the Jacobi group `JacobiGroup n K` is the semidirect product
  `HeisenbergGroup n K ⋊[symplecticAction n K] Matrix.symplecticGroup (Fin n) K`,
  equipped with the product topology and its Borel σ-algebra.
* The left regular representation acts on `L²(G, μ)` (for a left Haar measure `μ`,
  specifically `MeasureTheory.Measure.haar`) by `(λ(g) f)(x) = f(g⁻¹ * x)`.
  The left regular representation is of type I iff the von Neumann algebra `λ(G)''` it
  generates is of type I, meaning every nonzero central projection dominates a nonzero
  abelian projection.
-/

namespace OMA.S_mo_227551

open Matrix MeasureTheory

/-- The canonical skew-symmetric bilinear form on `K^{2n}` defined by `Matrix.J (Fin n) K`. -/
def symplecticForm (n : ℕ) (K : Type*) [CommRing K] (v w : Fin n ⊕ Fin n → K) : K :=
  dotProduct v (Matrix.J (Fin n) K *ᵥ w)

/-- The `(2n + 1)`-dimensional Heisenberg group `H_{2n+1}(K)` over a field `K`. -/
structure HeisenbergGroup (n : ℕ) (K : Type*) where
  vec : Fin n ⊕ Fin n → K
  center : K

instance {n : ℕ} {K : Type*} [Field K] : Group (HeisenbergGroup n K) where
  mul a b :=
    ⟨a.vec + b.vec, a.center + b.center + (2 : K)⁻¹ * symplecticForm n K a.vec b.vec⟩
  one := ⟨0, 0⟩
  inv a := ⟨-a.vec, -a.center⟩
  mul_assoc a b c := by
    cases a with | mk va za =>
    cases b with | mk vb zb =>
    cases c with | mk vc zc =>
    change HeisenbergGroup.mk ((va + vb) + vc)
        ((za + zb + (2 : K)⁻¹ * symplecticForm n K va vb) + zc +
          (2 : K)⁻¹ * symplecticForm n K (va + vb) vc) =
      HeisenbergGroup.mk (va + (vb + vc))
        (za + (zb + zc + (2 : K)⁻¹ * symplecticForm n K vb vc) +
          (2 : K)⁻¹ * symplecticForm n K va (vb + vc))
    simp only [HeisenbergGroup.mk.injEq, symplecticForm]
    refine ⟨add_assoc va vb vc, ?_⟩
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
    ring
  one_mul a := by
    cases a with | mk va za =>
    change HeisenbergGroup.mk (0 + va)
        (0 + za + (2 : K)⁻¹ * symplecticForm n K 0 va) =
      HeisenbergGroup.mk va za
    simp [symplecticForm]
  mul_one a := by
    cases a with | mk va za =>
    change HeisenbergGroup.mk (va + 0)
        (za + 0 + (2 : K)⁻¹ * symplecticForm n K va 0) =
      HeisenbergGroup.mk va za
    simp [symplecticForm]
  inv_mul_cancel a := by
    cases a with | mk va za =>
    change HeisenbergGroup.mk (-va + va)
        (-za + za + (2 : K)⁻¹ * symplecticForm n K (-va) va) =
      HeisenbergGroup.mk 0 0
    simp only [HeisenbergGroup.mk.injEq, neg_add_cancel, true_and, symplecticForm]
    have hdiag : dotProduct va (Matrix.J (Fin n) K *ᵥ va) = 0 := by
      have hsum :
          dotProduct va (Matrix.J (Fin n) K *ᵥ va) =
            ∑ i : Fin n, va (Sum.inr i) * va (Sum.inl i) -
              ∑ i : Fin n, va (Sum.inl i) * va (Sum.inr i) := by
        simp [dotProduct, Matrix.mulVec, Matrix.J, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.one_apply, sub_eq_add_neg, add_comm]
      rw [hsum, sub_eq_zero]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [neg_dotProduct, hdiag, neg_zero, mul_zero, add_zero]

instance {n : ℕ} {K : Type*} [TopologicalSpace K] : TopologicalSpace (HeisenbergGroup n K) :=
  TopologicalSpace.induced (fun x : HeisenbergGroup n K => (x.vec, x.center)) inferInstance

/-- The canonical action of `Sp_{2n}(K)` on `H_{2n+1}(K)` by `g • (v, z) = (g *ᵥ v, z)`. -/
def symplecticAction (n : ℕ) (K : Type*) [Field K] :
    Matrix.symplecticGroup (Fin n) K →* MulAut (HeisenbergGroup n K) where
  toFun g :=
    { toFun := fun a => ⟨g.1 *ᵥ a.vec, a.center⟩
      invFun := fun a => ⟨(g⁻¹ : Matrix.symplecticGroup (Fin n) K).1 *ᵥ a.vec, a.center⟩
      left_inv := fun a => by
        cases a with | mk va za =>
        simp only [HeisenbergGroup.mk.injEq, and_true]
        rw [Matrix.mulVec_mulVec]
        change (g⁻¹ * g : Matrix.symplecticGroup (Fin n) K).1 *ᵥ va = va
        rw [inv_mul_cancel]
        exact Matrix.one_mulVec va
      right_inv := fun a => by
        cases a with | mk va za =>
        simp only [HeisenbergGroup.mk.injEq, and_true]
        rw [Matrix.mulVec_mulVec]
        change (g * g⁻¹ : Matrix.symplecticGroup (Fin n) K).1 *ᵥ va = va
        rw [mul_inv_cancel]
        exact Matrix.one_mulVec va
      map_mul' := fun a b => by
        cases a with | mk va za =>
        cases b with | mk vb zb =>
        change HeisenbergGroup.mk (g.1 *ᵥ (va + vb))
            (za + zb + (2 : K)⁻¹ * symplecticForm n K va vb) =
          HeisenbergGroup.mk (g.1 *ᵥ va + g.1 *ᵥ vb)
            (za + zb + (2 : K)⁻¹ * symplecticForm n K (g.1 *ᵥ va) (g.1 *ᵥ vb))
        simp only [HeisenbergGroup.mk.injEq, Matrix.mulVec_add, true_and]
        congr 2
        have hpres :
            symplecticForm n K (g.1 *ᵥ va) (g.1 *ᵥ vb) = symplecticForm n K va vb := by
          unfold symplecticForm
          have hg : g.1ᵀ * Matrix.J (Fin n) K * g.1 = Matrix.J (Fin n) K :=
            (SymplecticGroup.mem_iff').mp g.property
          calc
            (g.1 *ᵥ va) ⬝ᵥ (Matrix.J (Fin n) K *ᵥ (g.1 *ᵥ vb))
                = (va ᵥ* g.1ᵀ) ⬝ᵥ (Matrix.J (Fin n) K *ᵥ (g.1 *ᵥ vb)) := by
                    rw [Matrix.vecMul_transpose]
            _ = va ⬝ᵥ (g.1ᵀ *ᵥ (Matrix.J (Fin n) K *ᵥ (g.1 *ᵥ vb))) := by
                    rw [← Matrix.dotProduct_mulVec]
            _ = va ⬝ᵥ ((g.1ᵀ * Matrix.J (Fin n) K * g.1) *ᵥ vb) := by
                    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
            _ = va ⬝ᵥ (Matrix.J (Fin n) K *ᵥ vb) := by rw [hg]
        exact hpres.symm }
  map_one' := by
    ext a
    cases a with | mk va za =>
    change HeisenbergGroup.mk ((1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *ᵥ va) za =
      HeisenbergGroup.mk va za
    simp [Matrix.one_mulVec]
  map_mul' g₁ g₂ := by
    ext a
    cases a with | mk va za =>
    change HeisenbergGroup.mk ((g₁.1 * g₂.1) *ᵥ va) za =
      HeisenbergGroup.mk (g₁.1 *ᵥ (g₂.1 *ᵥ va)) za
    rw [Matrix.mulVec_mulVec]

/-- The Jacobi group `H_{2n+1}(K) ⋊ Sp_{2n}(K)` over a field `K`. -/
abbrev JacobiGroup (n : ℕ) (K : Type*) [Field K] :=
  HeisenbergGroup n K ⋊[symplecticAction n K] Matrix.symplecticGroup (Fin n) K

instance {n : ℕ} {K : Type*} [Field K] [TopologicalSpace K] :
    TopologicalSpace (JacobiGroup n K) :=
  TopologicalSpace.induced (fun x : JacobiGroup n K => (x.left, x.right)) inferInstance

instance {n : ℕ} {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K] :
    IsTopologicalGroup (JacobiGroup n K) := by
  have hSpMul : Continuous (fun p : Matrix.symplecticGroup (Fin n) K × Matrix.symplecticGroup (Fin n) K =>
      p.1 * p.2) := by
    rw [continuous_induced_rng]
    exact (continuous_subtype_val.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd)
  have hSpInv : Continuous (fun g : Matrix.symplecticGroup (Fin n) K => g⁻¹) := by
    rw [continuous_induced_rng]
    change Continuous (fun g : Matrix.symplecticGroup (Fin n) K =>
      (g⁻¹ : Matrix.symplecticGroup (Fin n) K).1)
    have hEq : (fun g : Matrix.symplecticGroup (Fin n) K =>
        (g⁻¹ : Matrix.symplecticGroup (Fin n) K).1) =
        fun g : Matrix.symplecticGroup (Fin n) K =>
          (-Matrix.J (Fin n) K) * g.1ᵀ * Matrix.J (Fin n) K := by
      funext g
      exact SymplecticGroup.coe_inv g
    rw [hEq]
    exact (continuous_const.matrix_mul (continuous_subtype_val.matrix_transpose)).matrix_mul
      continuous_const
  have hAct : Continuous (fun p : Matrix.symplecticGroup (Fin n) K × HeisenbergGroup n K =>
      symplecticAction n K p.1 p.2) := by
    rw [continuous_induced_rng, continuous_prodMk]
    refine ⟨?_, ?_⟩
    · change Continuous (fun p : Matrix.symplecticGroup (Fin n) K × HeisenbergGroup n K =>
        p.1.1 *ᵥ p.2.vec)
      exact (continuous_subtype_val.comp continuous_fst).matrix_mulVec
        ((continuous_fst.comp (continuous_induced_dom (f := fun x : HeisenbergGroup n K => (x.vec, x.center)))).comp
          continuous_snd)
    · change Continuous (fun p : Matrix.symplecticGroup (Fin n) K × HeisenbergGroup n K =>
        p.2.center)
      exact (continuous_snd.comp (continuous_induced_dom (f := fun x : HeisenbergGroup n K => (x.vec, x.center)))).comp
        continuous_snd
  have hHeisMul : Continuous (fun p : HeisenbergGroup n K × HeisenbergGroup n K => p.1 * p.2) := by
    rw [continuous_induced_rng, continuous_prodMk]
    have hv1 : Continuous (fun p : HeisenbergGroup n K × HeisenbergGroup n K => p.1.vec) :=
      (continuous_fst.comp (continuous_induced_dom (f := fun x : HeisenbergGroup n K => (x.vec, x.center)))).comp
        continuous_fst
    have hv2 : Continuous (fun p : HeisenbergGroup n K × HeisenbergGroup n K => p.2.vec) :=
      (continuous_fst.comp (continuous_induced_dom (f := fun x : HeisenbergGroup n K => (x.vec, x.center)))).comp
        continuous_snd
    have hz1 : Continuous (fun p : HeisenbergGroup n K × HeisenbergGroup n K => p.1.center) :=
      (continuous_snd.comp (continuous_induced_dom (f := fun x : HeisenbergGroup n K => (x.vec, x.center)))).comp
        continuous_fst
    have hz2 : Continuous (fun p : HeisenbergGroup n K × HeisenbergGroup n K => p.2.center) :=
      (continuous_snd.comp (continuous_induced_dom (f := fun x : HeisenbergGroup n K => (x.vec, x.center)))).comp
        continuous_snd
    refine ⟨hv1.add hv2, ?_⟩
    exact (hz1.add hz2).add (continuous_const.mul (hv1.dotProduct (continuous_const.matrix_mulVec hv2)))
  have hHeisInv : Continuous (fun a : HeisenbergGroup n K => a⁻¹) := by
    rw [continuous_induced_rng, continuous_prodMk]
    have hv : Continuous (fun a : HeisenbergGroup n K => a.vec) :=
      continuous_fst.comp (continuous_induced_dom (f := fun x : HeisenbergGroup n K => (x.vec, x.center)))
    have hz : Continuous (fun a : HeisenbergGroup n K => a.center) :=
      continuous_snd.comp (continuous_induced_dom (f := fun x : HeisenbergGroup n K => (x.vec, x.center)))
    exact ⟨hv.neg, hz.neg⟩
  have hLeft : Continuous (fun x : JacobiGroup n K => x.left) :=
    continuous_fst.comp (continuous_induced_dom (f := fun x : JacobiGroup n K => (x.left, x.right)))
  have hRight : Continuous (fun x : JacobiGroup n K => x.right) :=
    continuous_snd.comp (continuous_induced_dom (f := fun x : JacobiGroup n K => (x.left, x.right)))
  exact
    { continuous_mul := by
        rw [continuous_induced_rng, continuous_prodMk]
        refine ⟨?_, ?_⟩
        · exact hHeisMul.comp ((hLeft.comp continuous_fst).prodMk
            (hAct.comp ((hRight.comp continuous_fst).prodMk (hLeft.comp continuous_snd))))
        · exact hSpMul.comp ((hRight.comp continuous_fst).prodMk (hRight.comp continuous_snd))
      continuous_inv := by
        rw [continuous_induced_rng, continuous_prodMk]
        refine ⟨?_, ?_⟩
        · exact hAct.comp ((hSpInv.comp hRight).prodMk (hHeisInv.comp hLeft))
        · exact hSpInv.comp hRight }

instance {n : ℕ} {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : LocallyCompactSpace (JacobiGroup n K) := by
  have : T2Space K := by
    let := IsTopologicalAddGroup.rightUniformSpace K
    have := isUniformAddGroup_of_addCommGroup (G := K)
    infer_instance
  have : LocallyCompactSpace (HeisenbergGroup n K) := by
    let e : HeisenbergGroup n K ≃ₜ (Fin n ⊕ Fin n → K) × K :=
      { toFun := fun x => (x.vec, x.center)
        invFun := fun p => ⟨p.1, p.2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl
        continuous_toFun := continuous_induced_dom
        continuous_invFun := by
          rw [continuous_induced_rng]
          exact continuous_id }
    exact e.isClosedEmbedding.locallyCompactSpace
  have hSpClosed : IsClosed (Matrix.symplecticGroup (Fin n) K :
      Set (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)) := by
    have hEq : (Matrix.symplecticGroup (Fin n) K :
        Set (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)) =
        (fun A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K =>
          A * Matrix.J (Fin n) K * Aᵀ) ⁻¹' {Matrix.J (Fin n) K} := by
      ext A
      exact SymplecticGroup.mem_iff
    rw [hEq]
    exact isClosed_singleton.preimage
      ((continuous_id.matrix_mul continuous_const).matrix_mul continuous_id.matrix_transpose)
  have : LocallyCompactSpace (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) :=
    inferInstanceAs (LocallyCompactSpace ((Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → K))
  have : LocallyCompactSpace (Matrix.symplecticGroup (Fin n) K) :=
    hSpClosed.locallyCompactSpace
  let eJ : JacobiGroup n K ≃ₜ HeisenbergGroup n K × Matrix.symplecticGroup (Fin n) K :=
    { toFun := fun x => (x.left, x.right)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl
      continuous_toFun := continuous_induced_dom
      continuous_invFun := by
        rw [continuous_induced_rng]
        exact continuous_id }
  exact eJ.isClosedEmbedding.locallyCompactSpace

instance {n : ℕ} {K : Type*} [Field K] [TopologicalSpace K] :
    MeasurableSpace (JacobiGroup n K) :=
  borel (JacobiGroup n K)

instance {n : ℕ} {K : Type*} [Field K] [TopologicalSpace K] :
    BorelSpace (JacobiGroup n K) :=
  ⟨rfl⟩

/-- The left regular representation operator `λ(g)` on `L²(G, μ)` defined by
`(λ(g) f)(x) = f(g⁻¹ * x)`. -/
noncomputable def leftRegularOp {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : MeasureTheory.Measure G) [μ.IsMulLeftInvariant] (g : G) :
    MeasureTheory.Lp ℂ 2 μ →L[ℂ] MeasureTheory.Lp ℂ 2 μ :=
  ({ toFun := MeasureTheory.Lp.compMeasurePreserving (g⁻¹ * ·)
       (MeasureTheory.measurePreserving_mul_left μ g⁻¹)
     map_add' := fun f₁ f₂ => map_add _ f₁ f₂
     map_smul' := fun c f => by
       apply MeasureTheory.Lp.ext
       filter_upwards
         [MeasureTheory.Lp.coeFn_compMeasurePreserving (c • f)
            (MeasureTheory.measurePreserving_mul_left μ g⁻¹),
          MeasureTheory.Lp.coeFn_compMeasurePreserving f
            (MeasureTheory.measurePreserving_mul_left μ g⁻¹),
          MeasureTheory.Lp.coeFn_smul c
            (MeasureTheory.Lp.compMeasurePreserving (g⁻¹ * ·)
              (MeasureTheory.measurePreserving_mul_left μ g⁻¹) f),
          (MeasureTheory.measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp
            (MeasureTheory.Lp.coeFn_smul c f)] with x h1 h2 h3 h4
       simp only [Function.comp_apply, Pi.smul_apply, RingHom.id_apply] at h1 h2 h3 h4 ⊢
       rw [h1, h4, h3, h2]
     norm_map' := fun f => MeasureTheory.Lp.norm_compMeasurePreserving f _
   } : MeasureTheory.Lp ℂ 2 μ →ₗᵢ[ℂ] MeasureTheory.Lp ℂ 2 μ).toContinuousLinearMap

/-- The group von Neumann algebra `L(G) = λ(G)''` generated by the left regular
representation of `G` on `L²(G, μ)`. -/
noncomputable def leftRegularVonNeumannAlgebra {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] (μ : MeasureTheory.Measure G) [μ.IsMulLeftInvariant] :
    VonNeumannAlgebra (MeasureTheory.Lp ℂ 2 μ) where
  toStarSubalgebra :=
    StarSubalgebra.centralizer ℂ
      (StarSubalgebra.centralizer ℂ (Set.range (leftRegularOp μ)) :
        Set (MeasureTheory.Lp ℂ 2 μ →L[ℂ] MeasureTheory.Lp ℂ 2 μ))
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer
      ((StarSubalgebra.centralizer ℂ
        (StarSubalgebra.centralizer ℂ (Set.range (leftRegularOp μ)) :
          Set (MeasureTheory.Lp ℂ 2 μ →L[ℂ] MeasureTheory.Lp ℂ 2 μ)) :
        Set (MeasureTheory.Lp ℂ 2 μ →L[ℂ] MeasureTheory.Lp ℂ 2 μ)))) = _
    rw [StarSubalgebra.coe_centralizer_centralizer, Set.centralizer_centralizer_centralizer]
    exact (StarSubalgebra.coe_centralizer_centralizer (R := ℂ) (Set.range (leftRegularOp μ))).symm

/-- A projection `p` in a von Neumann algebra `M` is abelian if `p M p` is commutative. -/
def IsAbelianProjection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (p : H →L[ℂ] H) : Prop :=
  p ∈ M ∧ IsStarProjection p ∧ ∀ a ∈ M, ∀ b ∈ M, Commute (p * a * p) (p * b * p)

/-- A von Neumann algebra `M` is of type I if every nonzero central projection in `M`
dominates a nonzero abelian projection in `M`. -/
def IsTypeI {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) : Prop :=
  ∀ z ∈ M, z ∈ M.commutant → IsStarProjection z → z ≠ 0 →
    ∃ p, IsAbelianProjection M p ∧ p ≠ 0 ∧ p * z = p

theorem main :
    ∀ (n : ℕ), 0 < n →
    ∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
      [IsNonarchimedeanLocalField K],
      2 < ringChar K →
      IsTypeI (leftRegularVonNeumannAlgebra
        (MeasureTheory.Measure.haar : MeasureTheory.Measure (JacobiGroup n K))) := by
  sorry

end OMA.S_mo_227551
