import OMAStatements.S_mo_378310
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push

/-!
# From a highest weight or a character to an orthonormal basis
Source: https://mathoverflow.net/questions/378310/what-are-the-matrix-coefficients-associated-with-the-irreducible-representations
Credit: @Cameron-Lyons

The question asks how to compute a basis of A_π without having
matrices for π. Two choices of scalar input suffice.

* If a diagonal coefficient p(g) is known, take d points whose Gram
  matrix H(1) is invertible, where H(g)ₖₗ = p(xₖ⁻¹ g xₗ). Compute
  C with C* H(1) C = 1, for instance by Cholesky. Then C* H(g) C
  is the actual matrix in a single orthonormal basis for every g.
  Multiply each entry by √d for the orthonormal basis in L²(G).
* For any compact group, use the character χ of π with d = χ(1).
  Select d² translates with nonsingular χ(xₖ⁻¹ xₗ), whiten that
  matrix as above, and take √d C* (χ(xₖ⁻¹ g))ₖ. No individual
  representation matrices, integrals or Clebsch–Gordan data are
  required. For connected groups one can use Weyl's character formula.

For either method one may enumerate a dense set and retain a new
point whenever it increases the Gram rank. The proof of existence
below and continuity imply termination with exact scalar operations.
For O(n) even rational reflections suffice: their products are dense.

Explicit O(n) recipe. Use m = floor(n/2), λ₁ ≥ ... ≥ λₘ ≥ 0
integers and λₘ₊₁ = 0. Set zⱼ = (e₂ⱼ₋₁ + i e₂ⱼ)/√2. Then use
  p(g) = ∏ₖ det(⟨zᵢ,g zⱼ⟩)_{1 ≤ i,j ≤ k} ^ (λₖ - λₖ₊₁).
Indeed each minor is the diagonal coefficient of z₁ ∧ ... ∧ zₖ.
Their product corresponds to the tensor of these unit highest
vectors, generating the irreducible Cartan component of weight λ.
Choose the torus convention giving zⱼ weight εⱼ.

If n is odd or λₘ = 0, also run the same algorithm with det(g)p(g)
for the other extension. In odd dimension −I preserves the highest
line. In even dimension with λₘ = 0 a reflection in the last real
coordinate fixes the tensor. If n = 2m and λₘ > 0, this reflection
interchanges the two distinct SO(n) constituents with last weights
±λₘ. Together they form one O(n) irrep, and d is twice the connected
dimension. These cases include the two-dimensional rotation/reflection
model in O(2). For O(1) use the trivial and sign characters.

This application uses ordinary highest-weight theory, e.g. R. Goodman,
Classical Groups, Representations, and Invariants, Lecture 16,
https://sites.math.rutgers.edu/~goodman/pub/hklect.pdf .
Take the union over inequivalent irreps by Peter–Weyl as in the question.
The Lean theorem proves the two finite sampling algorithms for each
block including Schur orthogonality, without using the classification,
a Peter–Weyl assumption or any formula for the given scalar data.
-/

namespace OMA.S_mo_378310

open Function Set MeasureTheory Module
open scoped Classical ComplexConjugate InnerProductSpace

noncomputable section

/-! ## From translates to Gram matrices -/

section

variable {G : Type*} [Group G] {I : Type*} [Fintype I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

def mix (u : G → E) (x : I → G) (c : I → I → ℂ) (i : I) : E :=
  ∑ k, c i k • u (x k)

def standard (hd : Fintype.card I = finrank ℂ E) : OrthonormalBasis I ℂ E :=
  (stdOrthonormalBasis ℂ E).reindex
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hd]))

omit [Group G] in
lemma selectSamples (u : G → E) (hu : Submodule.span ℂ (range u) = ⊤)
    (hd : Fintype.card I = finrank ℂ E) :
    ∃ x : I → G, ∃ c, mix u x c = ⇑(standard hd) := by
  obtain ⟨J, a, _, hsp, hli⟩ := exists_linearIndependent' ℂ u
  let b := Basis.mk hli (hsp.trans hu).ge
  let e := b.indexEquiv (standard hd).toBasis
  let b' := b.reindex e
  refine ⟨fun i => a (e.symm i), fun i k => b'.repr (standard hd i) k, ?_⟩
  funext i
  simpa only [b', Basis.reindex_apply, b, Basis.mk_apply, comp_apply, mix] using
    b'.sum_repr (standard hd i)

omit [FiniteDimensional ℂ E] in
lemma gram (p : G → ℂ) (u : G → E)
    (hp : ∀ g h, ⟪u g, u h⟫_ℂ = p (g⁻¹ * h))
    (x : I → G) (c : I → I → ℂ) (i j : I) :
    ⟪mix u x c i, mix u x c j⟫_ℂ = entry p x c i j 1 := by
  unfold mix
  rw [sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, hp, entry,
    mul_one, mul_left_comm, mul_comm]

end

section

variable {G : Type*} [Group G] {I : Type*} [Fintype I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

lemma findTest (p : G → ℂ) (u : G → E)
    (hp : ∀ g h, ⟪u g, u h⟫_ℂ = p (g⁻¹ * h))
    (hu : Submodule.span ℂ (range u) = ⊤) (hd : Fintype.card I = finrank ℂ E) :
    ∃ x : I → G, ∃ c, test p x c := by
  obtain ⟨x, c, h⟩ := selectSamples u hu hd
  refine ⟨x, c, fun i j => ?_⟩
  rw [← gram p u hp, h, OrthonormalBasis.inner_eq_ite]

lemma passTest (p : G → ℂ) (u : G → E)
    (hp : ∀ g h, ⟪u g, u h⟫_ℂ = p (g⁻¹ * h))
    (hd : Fintype.card I = finrank ℂ E)
    (x : I → G) (c : I → I → ℂ) (h : test p x c) :
    ∃ b : OrthonormalBasis I ℂ E, ⇑b = mix u x c := by
  have hon : Orthonormal ℂ (mix u x c) :=
    orthonormal_iff_ite.mpr fun i j => (gram p u hp x c i j).trans (h i j)
  have hsp := hon.linearIndependent.span_eq_top_of_card_eq_finrank' hd
  exact ⟨OrthonormalBasis.mk hon hsp.ge, OrthonormalBasis.coe_mk _ _⟩

end

/-! ## Recovering the entries from one diagonal coefficient -/

section

variable {G : Type*} [Group G] {I : Type*} [Fintype I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (π : G →* (E →ₗᵢ[ℂ] E))

lemma translated (v w : E) (g h : G) :
    ⟪π g v, π h w⟫_ℂ = coeff π v w (g⁻¹ * h) := by
  unfold coeff
  rw [← (π g).inner_map_map v]
  change _ = ⟪π g v, (π g * π (g⁻¹ * h)) w⟫_ℂ
  rw [← map_mul, mul_inv_cancel_left]

lemma sampleEntry (v : E) (x : I → G) (c : I → I → ℂ) (i j : I) :
    entry (coeff π v v) x c i j = coeff π (mix (fun g => π g v) x c i)
      (mix (fun g => π g v) x c j) := by
  funext g
  unfold coeff mix
  rw [sum_inner]
  simp only [map_sum, map_smul, inner_sum, inner_smul_left, inner_smul_right]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  change _ = _ * (_ * ⟪π (x k) v, (π g * π (x l)) v⟫_ℂ)
  rw [← map_mul, translated, ← mul_assoc (x k)⁻¹, coeff]
  ring

end

/-! ## Averaging and Schur orthogonality -/

section

variable {G : Type*} [Group G] {I : Type*} [Fintype I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable [Nontrivial E]

lemma schur (π : G →* (E →ₗᵢ[ℂ] E)) (hir : irreducible π)
    (T : Module.End ℂ E) (ht : ∀ g v, T (π g v) = π g (T v)) :
    ∃ z : ℂ, ∀ x, T x = z • x := by
  obtain ⟨z, hz⟩ := T.exists_eigenvalue
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  refine ⟨z, fun x => ?_⟩
  have hx : x ∈ Submodule.span ℂ (range (fun g => π g v)) := by
    rw [hir v hv.2]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨g, rfl⟩ := hw
    rw [ht, hv.apply_eq_smul, map_smul]
  | zero => rw [map_zero, smul_zero]
  | add a b _ _ ha hb => rw [map_add, ha, hb, smul_add]
  | smul a w _ hw => rw [map_smul, hw, smul_comm a z]

end

section

variable {G : Type*} [Group G] {I : Type*} [Fintype I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
variable (π : G →* (E →ₗᵢ[ℂ] E)) (hc : ∀ v, Continuous (fun g => π g v))

include hc in
lemma op_integrable (v w x : E) :
    Integrable (fun g => ⟪π g v, x⟫_ℂ • π g w) μ := by
  have h : Continuous (fun g => ⟪π g v, x⟫_ℂ • π g w) :=
    ((hc v).inner continuous_const).smul (hc w)
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def average (v w : E) (hc : ∀ v, Continuous (fun g => π g v)) : Module.End ℂ E where
  toFun x := ∫ g, ⟪π g v, x⟫_ℂ • π g w ∂μ
  map_add' x y := by
    simp only [inner_add_right, add_smul]
    exact integral_add (op_integrable μ π hc v w x) (op_integrable μ π hc v w y)
  map_smul' c x := by
    simp only [inner_smul_right, mul_smul, RingHom.id_apply]
    exact integral_smul c _

end

section

variable {G : Type*} [Group G] {I : Type*} [Fintype I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  [Measure.IsMulLeftInvariant μ]
variable (π : G →* (E →ₗᵢ[ℂ] E)) (hc : ∀ v, Continuous (fun g => π g v))

lemma average_commute (v w : E) (a : G) (x : E) :
    average μ π v w hc (π a x) = π a (average μ π v w hc x) := by
  let _ := InnerProductSpace.rclikeToReal ℂ E
  let _ : CompleteSpace E := FiniteDimensional.complete ℂ E
  change (∫ g, ⟪π g v, π a x⟫_ℂ • π g w ∂μ) =
    (π a).toContinuousLinearMap (∫ g, ⟪π g v, x⟫_ℂ • π g w ∂μ)
  rw [← integral_mul_left_eq_self (fun g => ⟪π g v, π a x⟫_ℂ • π g w) a,
    ← (π a).toContinuousLinearMap.integral_comp_comm (op_integrable μ π hc v w x)]
  apply integral_congr_ae
  filter_upwards with g
  simp only [map_mul, LinearIsometry.coe_mul, comp_apply, LinearIsometry.inner_map_map,
    map_smul]
  rfl

end

section

variable {G : Type*} [Group G] {I : Type*} [Fintype I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
variable (π : G →* (E →ₗᵢ[ℂ] E)) (hc : ∀ v, Continuous (fun g => π g v))

include hc in
lemma pair_integrable (x v y w : E) :
    Integrable (fun g => conj (coeff π x v g) * coeff π y w g) μ := by
  have h : Continuous (fun g => conj (coeff π x v g) * coeff π y w g) :=
    ((continuous_const.inner (hc v)).star).mul (continuous_const.inner (hc w))
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma pair_average [FiniteDimensional ℂ E] (x v y w : E) :
    (∫ g, conj (coeff π x v g) * coeff π y w g ∂μ) =
      ⟪y, average μ π v w hc x⟫_ℂ := by
  let _ := InnerProductSpace.rclikeToReal ℂ E
  let _ : CompleteSpace E := FiniteDimensional.complete ℂ E
  change _ = ⟪y, ∫ g, ⟪π g v, x⟫_ℂ • π g w ∂μ⟫_ℂ
  rw [← integral_inner (op_integrable μ π hc v w x)]
  simp only [inner_smul_right, coeff, inner_conj_symm]

end

section

variable {G : Type*} [Group G] {I : Type*} [Fintype I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  [Measure.IsMulLeftInvariant μ]
variable (π : G →* (E →ₗᵢ[ℂ] E)) (hc : ∀ v, Continuous (fun g => π g v))

omit [FiniteDimensional ℂ E] [IsTopologicalGroup G] [Measure.IsMulLeftInvariant μ] in
include hc in
lemma sum_pairs (b : OrthonormalBasis I ℂ E) (v w : E) :
    (∑ i, ∫ g, conj (coeff π (b i) v g) * coeff π (b i) w g ∂μ) = ⟪v, w⟫_ℂ := by
  rw [← integral_finsetSum _ (fun i _ => pair_integrable μ π hc (b i) v (b i) w)]
  simp only [coeff, inner_conj_symm, b.sum_inner_mul_inner, LinearIsometry.inner_map_map]
  simp

include hc in
lemma orthogonality [Nontrivial E] (hir : irreducible π)
    (b : OrthonormalBasis I ℂ E) (x v y w : E) :
    (Fintype.card I : ℂ) * (∫ g, conj (coeff π x v g) * coeff π y w g ∂μ) =
      ⟪v, w⟫_ℂ * ⟪y, x⟫_ℂ := by
  obtain ⟨z, hz⟩ := schur π hir (average μ π v w hc) (average_commute μ π hc v w)
  have hs := sum_pairs μ π hc b v w
  simp only [pair_average μ π hc, hz, inner_smul_right, b.inner_eq_ite,
    if_true, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  rw [pair_average μ π hc, hz, inner_smul_right, ← hs, mul_assoc]

end

/-! ## A realization of the character kernel -/

section

variable {G : Type*} [Group G] {I : Type*} [Fintype I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

abbrev Rows (I E : Type*) := PiLp 2 (fun _ : I => E)

def bundle (π : G →* (E →ₗᵢ[ℂ] E)) (b : OrthonormalBasis I ℂ E) (g : G) :
    Rows I E := WithLp.toLp 2 (fun i => π g (b i))

lemma rowdim (hd : Fintype.card I = finrank ℂ E) :
    Fintype.card (I × I) = finrank ℂ (Rows I E) := by
  have hh : finrank ℂ (Rows I E) = finrank ℂ (I → E) :=
    (WithLp.linearEquiv 2 ℂ (I → E)).finrank_eq
  rw [hh, finrank_pi_fintype, Fintype.card_prod]
  simp [hd]

omit [FiniteDimensional ℂ E] in
lemma char_gram (π : G →* (E →ₗᵢ[ℂ] E)) (b : OrthonormalBasis I ℂ E) (g h : G) :
    ⟪bundle π b g, bundle π b h⟫_ℂ = character π (g⁻¹ * h) := by
  rw [character, LinearMap.trace_eq_matrix_trace ℂ b.toBasis]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    LinearIsometry.coe_toLinearMap, PiLp.inner_apply, bundle,
    translated, coeff]
  rfl

end

section

variable {G : Type*} [MeasurableSpace G] {I : Type*} [Fintype I] (μ : Measure G)

lemma sum_pairing (f k : I → G → ℂ)
    (h : ∀ i j, Integrable (fun g => conj (f i g) * k j g) μ) :
    (∫ g, conj (∑ i, f i g) * (∑ j, k j g) ∂μ) =
      ∑ i, ∑ j, ∫ g, conj (f i g) * k j g ∂μ := by
  simp only [map_sum, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl (fun i _ => integral_finsetSum _ (fun j _ => h i j))
  · intro i _
    exact integrable_finsetSum _ (fun j _ => h i j)

lemma root_square (d : ℕ) : conj (root d) * root d = (d : ℂ) := by
  simp [root, ← Complex.ofReal_mul, Real.mul_self_sqrt]

lemma scaled_pairing (d : ℕ) (f k : G → ℂ) :
    (∫ g, conj (root d * f g) * (root d * k g) ∂μ) =
      (d : ℂ) * (∫ g, conj (f g) * k g ∂μ) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with g
  rw [map_mul, ← root_square d]
  ring

end

/-! ## The transform on rows has full rank -/

section

variable {G : Type*} [Group G] {I : Type*} [Fintype I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  [Measure.IsMulLeftInvariant μ]
variable (π : G →* (E →ₗᵢ[ℂ] E)) (hc : ∀ v, Continuous (fun g => π g v))
variable [Nontrivial E]

include hc in
lemma bundle_pairing (hir : irreducible π) (b : OrthonormalBasis I ℂ E) (z t : Rows I E) :
    (Fintype.card I : ℂ) *
      (∫ g, conj ⟪z, bundle π b g⟫_ℂ * ⟪t, bundle π b g⟫_ℂ ∂μ) = ⟪t, z⟫_ℂ := by
  simp only [PiLp.inner_apply]
  change (Fintype.card I : ℂ) *
    (∫ g, conj (∑ i, coeff π (z i) (b i) g) * (∑ i, coeff π (t i) (b i) g) ∂μ) = _
  rw [sum_pairing μ (fun i => coeff π (z i) (b i)) (fun i => coeff π (t i) (b i))
    (fun i j => pair_integrable μ π hc _ _ _ _)]
  simp only [Finset.mul_sum, orthogonality μ π hc hir b, b.inner_eq_ite]
  simp

include μ hc in
lemma bundle_spans (hir : irreducible π) (b : OrthonormalBasis I ℂ E) :
    Submodule.span ℂ (range (bundle π b)) = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff]
  refine eq_bot_iff.mpr ?_
  intro z hz
  rw [Submodule.mem_bot, ← inner_self_eq_zero (𝕜 := ℂ), ← bundle_pairing μ π hc hir b]
  have hv (g : G) : ⟪z, bundle π b g⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal' _ z).mp hz _ (Submodule.subset_span (mem_range_self g))
  simp [hv]

end

/-! ## Pointwise spanning of the coefficient space -/

section

variable {G : Type*} {I : Type*} [Fintype I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma expand_left (b : OrthonormalBasis I ℂ E) (u : G → E) (W : Submodule ℂ (G → ℂ))
    (h : ∀ i, (fun g => ⟪b i, u g⟫_ℂ) ∈ W) (v : E) :
    (fun g => ⟪v, u g⟫_ℂ) ∈ W := by
  have he : (fun g => ⟪v, u g⟫_ℂ) = ∑ i, ⟪v, b i⟫_ℂ • (fun g => ⟪b i, u g⟫_ℂ) := by
    funext g
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      (b.sum_inner_mul_inner v (u g)).symm
  rw [he]
  exact W.sum_mem (fun i _ => W.smul_mem _ (h i))

lemma unscale {W : Submodule ℂ (G → ℂ)} {z : ℂ} (hz : z ≠ 0) (f : G → ℂ)
    (h : (fun g => z * f g) ∈ W) : f ∈ W := by
  have hm := W.smul_mem z⁻¹ (show z • f ∈ W from h)
  rwa [inv_smul_smul₀ hz] at hm

lemma root_ne_zero [FiniteDimensional ℂ E] [Nontrivial E] (b : OrthonormalBasis I ℂ E) :
    root (Fintype.card I) ≠ 0 := by
  have h : 0 < Fintype.card I := by
    rw [← finrank_eq_card_basis b.toBasis]
    exact finrank_pos
  have hn : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [← root_square] at hn
  exact right_ne_zero_of_mul hn

end

section

variable {G : Type*} [Group G] {I : Type*} [Fintype I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (π : G →* (E →ₗᵢ[ℂ] E))

lemma space_le (b : OrthonormalBasis I ℂ E) (W : Submodule ℂ (G → ℂ))
    (h : ∀ i j, coeff π (b i) (b j) ∈ W) : blockSpace π ≤ W := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨v, w, rfl⟩
  have hmem (j : I) : coeff π v (b j) ∈ W :=
    expand_left b (fun g => π g (b j)) W (fun i => h i j) v
  have he : coeff π v w = ∑ j, (b.repr w j) • coeff π v (b j) := by
    funext g
    simp only [coeff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    conv => lhs; rw [← b.sum_repr w]
    rw [map_sum, inner_sum]
    simp only [map_smul, inner_smul_right]
  change coeff π v w ∈ W
  rw [he]
  exact W.sum_mem (fun j _ => W.smul_mem _ (hmem j))

lemma mem_block (v w : E) : coeff π v w ∈ blockSpace π :=
  Submodule.subset_span (show coeff π v w ∈ {f | ∃ v w, f = coeff π v w} from ⟨v, w, rfl⟩)

end

/-! ## The two orthonormal bases -/

section

variable {G : Type*} [Group G] {I : Type*} [Fintype I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  [Measure.IsMulLeftInvariant μ]
variable (π : G →* (E →ₗᵢ[ℂ] E)) (hc : ∀ v, Continuous (fun g => π g v))
variable [Nontrivial E]

include hc in
lemma coeff_basis (hir : irreducible π) (b : OrthonormalBasis I ℂ E) :
    basisFor μ π (fun z : I × I => fun g =>
      root (Fintype.card I) * coeff π (b z.1) (b z.2) g) := by
  constructor
  · rintro ⟨i, j⟩ ⟨k, l⟩
    rw [scaled_pairing μ _ (coeff π (b i) (b j)) (coeff π (b k) (b l)),
      orthogonality μ π hc hir b, b.inner_eq_ite, b.inner_eq_ite]
    by_cases h : i = k <;> by_cases h' : j = l <;> simp [h, h', Ne.symm]
  · apply le_antisymm
    · refine Submodule.span_le.mpr (range_subset_iff.mpr (fun z => ?_))
      exact (blockSpace π).smul_mem (root (Fintype.card I)) (mem_block π (b z.1) (b z.2))
    · refine space_le π b _ (fun i j => unscale (root_ne_zero b) _ ?_)
      exact Submodule.subset_span ⟨(i, j), rfl⟩

end

section

variable {G : Type*} [Group G] {I : Type*} [Fintype I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (π : G →* (E →ₗᵢ[ℂ] E))

lemma bundle_mem (b : OrthonormalBasis I ℂ E) (z : Rows I E) :
    (fun g => ⟪z, bundle π b g⟫_ℂ) ∈ blockSpace π := by
  have he : (fun g => ⟪z, bundle π b g⟫_ℂ) = ∑ i, coeff π (z i) (b i) := by
    funext g
    rw [PiLp.inner_apply, Finset.sum_apply]
    rfl
  rw [he]
  exact (blockSpace π).sum_mem (fun i _ => mem_block π _ _)

lemma bundle_space (b : OrthonormalBasis I ℂ E) (W : Submodule ℂ (G → ℂ))
    (h : ∀ z : Rows I E, (fun g => ⟪z, bundle π b g⟫_ℂ) ∈ W) : blockSpace π ≤ W := by
  refine space_le π b W ?_
  intro i j
  let z : Rows I E := PiLp.single 2 j (b i)
  have he : (fun g => ⟪z, bundle π b g⟫_ℂ) = coeff π (b i) (b j) := by
    funext g
    rw [PiLp.inner_apply]
    rw [Finset.sum_eq_single j]
    · simp [z, coeff, bundle]
    · intro k _ hk
      simp [z, hk]
    · simp
  rw [← he]
  exact h z

end

section

variable {G : Type*} [Group G] {I : Type*} [Fintype I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  [Measure.IsMulLeftInvariant μ]
variable (π : G →* (E →ₗᵢ[ℂ] E)) (hc : ∀ v, Continuous (fun g => π g v))
variable [Nontrivial E]

include hc in
lemma bundle_basis (hir : irreducible π) (b : OrthonormalBasis I ℂ E)
    (a : OrthonormalBasis (I × I) ℂ (Rows I E)) :
    basisFor μ π (fun z => fun g => root (Fintype.card I) * ⟪a z, bundle π b g⟫_ℂ) := by
  constructor
  · intro i j
    rw [scaled_pairing μ _ (fun g => ⟪a i, bundle π b g⟫_ℂ) (fun g => ⟪a j, bundle π b g⟫_ℂ),
      bundle_pairing μ π hc hir b, a.inner_eq_ite]
    by_cases hij : i = j <;> simp [hij, Ne.symm]
  · apply le_antisymm
    · refine Submodule.span_le.mpr (range_subset_iff.mpr (fun z => ?_))
      exact (blockSpace π).smul_mem (root (Fintype.card I)) (bundle_mem π b (a z))
    · apply bundle_space π b
      apply expand_left a
      intro i
      exact unscale (root_ne_zero b) _ (Submodule.subset_span ⟨i, rfl⟩)

omit [Nontrivial E] [FiniteDimensional ℂ E] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
lemma bundle_columns (b : OrthonormalBasis I ℂ E) (x : I × I → G)
    (c : I × I → I × I → ℂ) :
    columns (Fintype.card I) (character π) x c =
      fun z g => root (Fintype.card I) * ⟪mix (bundle π b) x c z, bundle π b g⟫_ℂ := by
  funext z g
  simp only [columns, mix, sum_inner, inner_smul_left, char_gram]

end

end

end OMA.S_mo_378310

open OMA.S_mo_378310

theorem OMA.solution : type_of% @OMA.S_mo_378310.main := by
  intro G _ I _ E _ _ _ _ _ _ _ _ _ μ _ _ _ π hc hir hd
  constructor
  · intro v hv
    have h := translated π v v
    have hg : ∀ g k, inner ℂ (π g v) (π k v) = coeff π v v (g⁻¹ * k) :=
      fun g k => h g k
    refine ⟨findTest _ (fun g => π g v) hg (hir v hv) hd, ?_⟩
    intro x c ht
    obtain ⟨b, hb⟩ := passTest _ (fun g => π g v) hg hd x c ht
    have he (i j : I) : entry (coeff π v v) x c i j = coeff π (b i) (b j) := by
      rw [hb]
      exact sampleEntry π v x c i j
    refine ⟨⟨b, he⟩, ?_⟩
    simp only [he]
    exact coeff_basis μ π hc hir b
  · let b := standard hd
    have hg := char_gram π b
    refine ⟨findTest _ _ hg (bundle_spans μ π hc hir b) (rowdim hd), ?_⟩
    intro x c ht
    obtain ⟨a, ha⟩ := passTest _ _ hg (rowdim hd) x c ht
    rw [bundle_columns π b, ← ha]
    exact bundle_basis μ π hc hir b a
