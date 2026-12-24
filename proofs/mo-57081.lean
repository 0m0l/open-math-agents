import OMAStatements.S_mo_57081

/-!
# Self map of the unitary group: the answer is no

On `H = ℂ ⊕ L²(Ω)`, `Ω` a small disc in the plane, there are unitaries `u`, `x` with
`v² u v⁻¹ ≠ x` for every unitary `v`.

Let `ξ, d : Ω → S¹` be smooth with `d z - ξ z + 1 = z + O(z²)`, `u = 1 ⊕ (ξ/d)`, and let `x` be
`1 ⊕ ξ` times a small rotation which couples the first summand to `β z = R - |z|`.
If `v² u = x v` and `b` is the `L²` part of `v (1, 0)`, then `b` is small, and solving the
`L²`-block by resolvents gives `(z + g z) b z = τ ξ z (nonzero factor) β z` with `g`
`1/2`-Lipschitz. If `z + g z` has a zero in `Ω`, then `|b|²` is not integrable (two real
dimensions). If not, then `|z + g z| ≥ β z / 2`, so `b = O(τ)`, hence `g 0 = O(τ)`, and
`z + g z` has a zero after all.
-/

section PartA1
open Complex MeasureTheory Metric Set
open scoped InnerProductSpace ComplexConjugate
namespace UM

section blocks
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

abbrev HH (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] := WithLp 2 (ℂ × K)

noncomputable def i2 (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] : K →L[ℂ] HH K :=
  ((WithLp.prodContinuousLinearEquiv 2 ℂ ℂ K).symm : (ℂ × K) →L[ℂ] HH K).comp
    (ContinuousLinearMap.inr ℂ ℂ K)

lemma i2_apply (k : K) : i2 K k = WithLp.toLp 2 ((0 : ℂ), k) := rfl

/-- Block form of a unitary. -/
lemma blocks (v : unitary (HH K →L[ℂ] HH K)) :
    ∃ (p : ℂ) (b : K) (φ : K →L[ℂ] ℂ) (D : K →L[ℂ] K),
      (∀ (c : ℂ) (k : K), (v : HH K →L[ℂ] HH K) (WithLp.toLp 2 (c, k)) =
        WithLp.toLp 2 (c * p + φ k, c • b + D k)) ∧
      ‖p‖ ^ 2 + ‖b‖ ^ 2 = 1 ∧ (∀ k, ‖φ k‖ ^ 2 + ‖D k‖ ^ 2 = ‖k‖ ^ 2) ∧
      (∀ k, conj p * φ k + ⟪b, D k⟫_ℂ = 0) ∧ (∀ k, ‖φ k‖ ≤ ‖b‖ * ‖k‖) := by
  set V : HH K →L[ℂ] HH K := (v : HH K →L[ℂ] HH K) with hV
  have hinner : ∀ a c : HH K, ⟪V a, V c⟫_ℂ = ⟪a, c⟫_ℂ := by
    intro a c
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply]
    have : (ContinuousLinearMap.adjoint V).comp V = 1 := (Unitary.mem_iff.1 v.2).1
    rw [this]; rfl
  have hnorm : ∀ a : HH K, ‖V a‖ ^ 2 = ‖a‖ ^ 2 := by
    intro a
    have := hinner a a
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
    exact_mod_cast this
  let e : HH K := WithLp.toLp 2 ((1 : ℂ), (0 : K))
  let φ : K →L[ℂ] ℂ := (WithLp.fstL 2 ℂ ℂ K).comp (V.comp (i2 K))
  let D : K →L[ℂ] K := (WithLp.sndL 2 ℂ ℂ K).comp (V.comp (i2 K))
  have hφ : ∀ k, φ k = (V (WithLp.toLp 2 ((0 : ℂ), k))).fst := fun k => rfl
  have hD : ∀ k, D k = (V (WithLp.toLp 2 ((0 : ℂ), k))).snd := fun k => rfl
  have ne : ‖e‖ ^ 2 = 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp [e]
  have nk : ∀ k : K, ‖(WithLp.toLp 2 ((0 : ℂ), k) : HH K)‖ ^ 2 = ‖k‖ ^ 2 := by
    intro k
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp
  have h1 : ‖(V e).fst‖ ^ 2 + ‖(V e).snd‖ ^ 2 = 1 := by
    rw [← WithLp.prod_norm_sq_eq_of_L2, hnorm, ne]
  refine ⟨(V e).fst, (V e).snd, φ, D, ?_, h1, ?_, ?_, ?_⟩
  · intro c k
    have : (WithLp.toLp 2 (c, k) : HH K) = c • e + WithLp.toLp 2 ((0 : ℂ), k) := by
      apply (WithLp.equiv 2 _).injective
      ext <;> simp [e]
    rw [this, map_add, map_smul]
    apply (WithLp.equiv 2 _).injective
    ext
    · simp [hφ]
    · simp [hD]
  · intro k
    rw [hφ, hD, ← WithLp.prod_norm_sq_eq_of_L2, hnorm, nk]
  · intro k
    have := hinner e (WithLp.toLp 2 ((0 : ℂ), k))
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply] at this
    simp [e] at this
    rw [hφ, hD]
    rw [mul_comm]
    exact this
  · intro k
    set q := ContinuousLinearMap.adjoint V e with hq
    have hqn : ‖q‖ ^ 2 = 1 := by
      have h2 : V.comp (ContinuousLinearMap.adjoint V) = 1 := (Unitary.mem_iff.1 v.2).2
      rw [← hnorm q, hq, ← ContinuousLinearMap.comp_apply, h2]
      exact ne
    have hq1 : ‖q.fst‖ = ‖(V e).fst‖ := by
      have a1 : ⟪q, e⟫_ℂ = ⟪e, V e⟫_ℂ := by rw [hq, ContinuousLinearMap.adjoint_inner_left]
      rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply] at a1
      simp [e] at a1
      rw [← a1]; simp
    have hq2 : ‖q.snd‖ = ‖(V e).snd‖ := by
      rw [WithLp.prod_norm_sq_eq_of_L2, hq1] at hqn
      have : ‖q.snd‖ ^ 2 = ‖(V e).snd‖ ^ 2 := by linarith
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
    have h3 : φ k = ⟪q.snd, k⟫_ℂ := by
      have a1 : ⟪q, WithLp.toLp 2 ((0 : ℂ), k)⟫_ℂ = ⟪e, V (WithLp.toLp 2 ((0 : ℂ), k))⟫_ℂ := by
        rw [hq, ContinuousLinearMap.adjoint_inner_left]
      rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply] at a1
      simp [e] at a1
      rw [hφ, ← a1]
    rw [h3, ← hq2]
    exact norm_inner_le_norm _ _

end blocks
end UM

end PartA1

section PartA2
open Complex Metric Set
open scoped InnerProductSpace ComplexConjugate
namespace UM

lemma scal (p x E : ℂ) (t : ℝ) (ht : ‖p‖ ^ 2 = t) (h1 : t ≤ 1) (hx : ‖x‖ = 1) (hx2 : x.re = 1 / 2)
    (h : p = t + x * (1 - t) + E) : (1 - t) ^ 2 ≤ 2 * ‖E‖ := by
  set q : ℂ := t + x * (1 - t) with hq
  have hq2 : ‖q‖ ^ 2 = 1 - t + t ^ 2 := by
    have h3 : x.re ^ 2 + x.im ^ 2 = 1 := by
      have := Complex.sq_norm x
      rw [hx, Complex.normSq_apply] at this; nlinarith
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [hq]
    have h4 : x.im ^ 2 = 3 / 4 := by rw [hx2] at h3; linarith
    rw [hx2]
    ring_nf
    rw [h4]; ring
  have h0 : 0 ≤ t := ht ▸ sq_nonneg _
  have hp1 : ‖p‖ ≤ 1 := by nlinarith [norm_nonneg p]
  have hq1 : ‖q‖ ≤ 1 := by nlinarith [norm_nonneg q]
  have h5 : ‖q‖ ≤ ‖p‖ + ‖E‖ := by
    have : q = p - E := by rw [h]; ring
    rw [this]; exact norm_sub_le _ _
  have : (1 - t) ^ 2 = (‖q‖ - ‖p‖) * (‖q‖ + ‖p‖) := by
    have : (‖q‖ - ‖p‖) * (‖q‖ + ‖p‖) = ‖q‖ ^ 2 - ‖p‖ ^ 2 := by ring
    rw [this, hq2, ht]; ring
  rw [this]
  have h6 : ‖q‖ - ‖p‖ ≤ ‖E‖ := by linarith
  nlinarith [norm_nonneg p, norm_nonneg q, norm_nonneg E]

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

lemma apriori1 (p x s : ℂ) (b β : K) (φ : K →L[ℂ] ℂ) (D X : K →L[ℂ] K) (ρ e : ℝ)
    (hx : ‖x‖ = 1) (hx2 : x.re = 1 / 2)
    (hp : ‖p‖ ^ 2 + ‖b‖ ^ 2 = 1) (ee : p * p + φ b = p + s)
    (ke : p • b + D b = X b + s • β) (orth : conj p * φ b + ⟪b, D b⟫_ℂ = 0)
    (hρ0 : 0 ≤ ρ) (hX : ‖X b - x • b‖ ≤ ρ * ‖b‖) (hs : ‖s‖ ≤ e) (hβ : ‖β‖ ≤ 1) :
    (‖b‖ ^ 2) ^ 2 ≤ 2 * (ρ + 2 * e) := by
  have hp1 : ‖p‖ ≤ 1 := by nlinarith [norm_nonneg p, sq_nonneg ‖b‖]
  have hb1 : ‖b‖ ≤ 1 := by nlinarith [norm_nonneg b, sq_nonneg ‖p‖]
  have hρ : ρ * ‖b‖ * ‖b‖ ≤ ρ := by
    have : ‖b‖ * ‖b‖ ≤ 1 := by nlinarith [norm_nonneg b]
    nlinarith
  let E : ℂ := conj p * s + ⟪b, X b - x • b⟫_ℂ + s * ⟪b, β⟫_ℂ
  have hE : ‖E‖ ≤ ρ + 2 * e := by
    have a1 : ‖conj p * s‖ ≤ e := by
      rw [norm_mul, RCLike.norm_conj]
      nlinarith [norm_nonneg s, norm_nonneg p]
    have a2 : ‖⟪b, X b - x • b⟫_ℂ‖ ≤ ρ := by
      refine (norm_inner_le_norm _ _).trans (le_trans ?_ hρ)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hX (norm_nonneg _)
    have a3 : ‖s * ⟪b, β⟫_ℂ‖ ≤ e := by
      rw [norm_mul]
      have : ‖⟪b, β⟫_ℂ‖ ≤ 1 := (norm_inner_le_norm _ _).trans (by nlinarith [norm_nonneg b, norm_nonneg β])
      nlinarith [norm_nonneg s, norm_nonneg ⟪b, β⟫_ℂ]
    calc ‖E‖ ≤ ‖conj p * s‖ + ‖⟪b, X b - x • b⟫_ℂ‖ + ‖s * ⟪b, β⟫_ℂ‖ := norm_add₃_le
      _ ≤ _ := by linarith
  have hbb : ⟪b, b⟫_ℂ = ((1 - ‖p‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    have : ‖b‖ ^ 2 = 1 - ‖p‖ ^ 2 := by linarith
    rw [← this]; push_cast; rfl
  have hpp : conj p * p = ((‖p‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hDb : D b = X b + s • β - p • b := by rw [← ke]; abel
  have hφ : φ b = p + s - p * p := by rw [← ee]; ring
  have key : p = ((‖p‖ ^ 2 : ℝ) : ℂ) + x * (1 - ((‖p‖ ^ 2 : ℝ) : ℂ)) + E := by
    rw [hDb, hφ, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right, hbb] at orth
    have h7 : ⟪b, X b - x • b⟫_ℂ = ⟪b, X b⟫_ℂ - x * ((1 - ‖p‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_sub_right, inner_smul_right, hbb]
    simp only [E, h7]
    push_cast at orth hpp ⊢
    linear_combination -orth + (1 - p) * hpp
  have := scal p x E (‖p‖ ^ 2) rfl (by nlinarith [sq_nonneg ‖b‖]) hx hx2 key
  have h8 : ‖b‖ ^ 2 = 1 - ‖p‖ ^ 2 := by linarith
  rw [h8]; linarith

lemma apriori2 (x τ : ℂ) (b β β' : K) (φ : K →L[ℂ] ℂ) (D X U : K →L[ℂ] K) (ρ : ℝ)
    (hb : ‖b‖ ^ 2 ≤ 3 / 4)
    (hn : ∀ k, ‖φ k‖ ^ 2 + ‖D k‖ ^ 2 = ‖k‖ ^ 2) (hφ : ∀ k, ‖φ k‖ ≤ ‖b‖ * ‖k‖)
    (kk : ∀ k, φ (U k) • b + D (D (U k)) = X (D k) + (τ * (φ k + ⟪β, D k⟫_ℂ)) • β')
    (hX : ∀ k, ‖X k - x • k‖ ≤ ρ * ‖k‖) (hU : ∀ k, ‖U k‖ = ‖k‖) (hρ : 0 ≤ ρ)
    (hβ : ‖β‖ ≤ 1) (hβ' : ‖β'‖ ≤ 1) (k : K) :
    ‖D (U k) - x • k‖ ≤ 2 * (ρ + 2 * ‖τ‖ + ‖b‖ ^ 2) * ‖k‖ := by
  have hDle : ∀ k, ‖D k‖ ≤ ‖k‖ := fun k => by
    have := hn k
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith [sq_nonneg ‖φ k‖])
  have hlow : ∀ z, ‖z‖ ≤ 2 * ‖D z‖ := fun z => by
    have h1 := hn z
    have h2 := hφ z
    have h3 : ‖φ z‖ ^ 2 ≤ 3 / 4 * ‖z‖ ^ 2 := by
      calc ‖φ z‖ ^ 2 ≤ (‖b‖ * ‖z‖) ^ 2 := by gcongr
        _ = ‖b‖ ^ 2 * ‖z‖ ^ 2 := by ring
        _ ≤ _ := by gcongr
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (by nlinarith)
  have hφ1 : ‖φ k‖ ≤ ‖k‖ := by
    have := hn k
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith [sq_nonneg ‖D k‖])
  have e1 : D (D (U k) - x • k) = (X (D k) - x • D k) + (τ * (φ k + ⟪β, D k⟫_ℂ)) • β' -
      φ (U k) • b := by
    rw [map_sub, map_smul]
    have := kk k
    rw [← sub_eq_iff_eq_add'.2 this.symm.symm]
    abel
  have b1 : ‖X (D k) - x • D k‖ ≤ ρ * ‖k‖ := (hX _).trans (by gcongr; exact hDle k)
  have b2 : ‖(τ * (φ k + ⟪β, D k⟫_ℂ)) • β'‖ ≤ 2 * ‖τ‖ * ‖k‖ := by
    rw [norm_smul, norm_mul]
    have : ‖φ k + ⟪β, D k⟫_ℂ‖ ≤ 2 * ‖k‖ := by
      refine (norm_add_le _ _).trans ?_
      have : ‖⟪β, D k⟫_ℂ‖ ≤ ‖k‖ := (norm_inner_le_norm _ _).trans (by
        calc ‖β‖ * ‖D k‖ ≤ 1 * ‖k‖ := by gcongr; exact hDle k
          _ = _ := one_mul _)
      linarith
    calc ‖τ‖ * ‖φ k + ⟪β, D k⟫_ℂ‖ * ‖β'‖ ≤ ‖τ‖ * (2 * ‖k‖) * 1 := by gcongr
      _ = _ := by ring
  have b3 : ‖φ (U k) • b‖ ≤ ‖b‖ ^ 2 * ‖k‖ := by
    rw [norm_smul]
    calc ‖φ (U k)‖ * ‖b‖ ≤ (‖b‖ * ‖U k‖) * ‖b‖ := by gcongr; exact hφ _
      _ = _ := by rw [hU]; ring
  refine (hlow _).trans ?_
  rw [e1]
  have := (norm_sub_le ((X (D k) - x • D k) + (τ * (φ k + ⟪β, D k⟫_ℂ)) • β') (φ (U k) • b))
  have h2 := norm_add_le (X (D k) - x • D k) ((τ * (φ k + ⟪β, D k⟫_ℂ)) • β')
  nlinarith

end UM

end PartA2

section PartA3
open Complex Metric Set
open scoped InnerProductSpace ComplexConjugate
namespace UM

lemma mem_unitary_of {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : H →L[ℂ] H) (h1 : ∀ h, ‖V h‖ = ‖h‖) (h2 : Function.Surjective V) :
    V ∈ unitary (H →L[ℂ] H) := by
  let L : H →ₗᵢ[ℂ] H := ⟨(V : H →ₗ[ℂ] H), h1⟩
  let E : H ≃ₗᵢ[ℂ] H := LinearIsometryEquiv.ofSurjective L h2
  have := (Unitary.linearIsometryEquiv.symm E).2
  have e : ((Unitary.linearIsometryEquiv.symm E : unitary (H →L[ℂ] H)) : H →L[ℂ] H) = V := by
    ext h; rfl
  rwa [e] at this

lemma rot_unitary {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (n : H) (τ : ℂ) (hτ : ‖1 + τ * ((‖n‖ ^ 2 : ℝ) : ℂ)‖ = 1) (hn : n ≠ 0) :
    ∃ r : unitary (H →L[ℂ] H), ∀ h, (r : H →L[ℂ] H) h = h + (τ * ⟪n, h⟫_ℂ) • n := by
  let V : H →L[ℂ] H := 1 + τ • (innerSL ℂ n).smulRight n
  have hV : ∀ h, V h = h + (τ * ⟪n, h⟫_ℂ) • n := by
    intro h; simp [V, smul_smul]
  have hN : (‖n‖ ^ 2 : ℝ) ≠ 0 := by positivity
  have key : τ + conj τ + τ * conj τ * ((‖n‖ ^ 2 : ℝ) : ℂ) = 0 := by
    have h1 : (1 + τ * ((‖n‖ ^ 2 : ℝ) : ℂ)) * conj (1 + τ * ((‖n‖ ^ 2 : ℝ) : ℂ)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hτ]; simp
    rw [map_add, map_mul, map_one, Complex.conj_ofReal] at h1
    have h2 : ((‖n‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hN
    apply mul_left_cancel₀ h2
    linear_combination h1
  have hnn : ⟪n, n⟫_ℂ = ((‖n‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  refine ⟨⟨V, mem_unitary_of V ?_ ?_⟩, hV⟩
  · intro h
    have h1 : ⟪V h, V h⟫_ℂ = ⟪h, h⟫_ℂ := by
      rw [hV]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hnn]
      rw [← inner_conj_symm h n, map_mul]
      linear_combination (⟪n, h⟫_ℂ * conj ⟪n, h⟫_ℂ) * key
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    have h2 : ‖V h‖ ^ 2 = ‖h‖ ^ 2 := by exact_mod_cast h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
  · intro h
    refine ⟨h + (conj τ * ⟪n, h⟫_ℂ) • n, ?_⟩
    rw [hV, inner_add_right, inner_smul_right, hnn, add_assoc, ← add_smul]
    have : conj τ * ⟪n, h⟫_ℂ + τ * (⟪n, h⟫_ℂ + conj τ * ⟪n, h⟫_ℂ * ((‖n‖ ^ 2 : ℝ) : ℂ)) = 0 := by
      linear_combination ⟪n, h⟫_ℂ * key
    rw [this, zero_smul, add_zero]

lemma diag_unitary {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U U' : K →L[ℂ] K) (h1 : ∀ k, ‖U k‖ = ‖k‖) (h2 : ∀ k, U (U' k) = k) :
    ∃ u : unitary (HH K →L[ℂ] HH K), ∀ (c : ℂ) (k : K),
      (u : HH K →L[ℂ] HH K) (WithLp.toLp 2 (c, k)) = WithLp.toLp 2 (c, U k) := by
  let e : HH K ≃L[ℂ] ℂ × K := WithLp.prodContinuousLinearEquiv 2 ℂ ℂ K
  let V : HH K →L[ℂ] HH K := (e.symm : (ℂ × K) →L[ℂ] HH K).comp
    (((ContinuousLinearMap.id ℂ ℂ).prodMap U).comp (e : HH K →L[ℂ] ℂ × K))
  have hV : ∀ (c : ℂ) (k : K), V (WithLp.toLp 2 (c, k)) = WithLp.toLp 2 (c, U k) := fun c k => rfl
  refine ⟨⟨V, mem_unitary_of V ?_ ?_⟩, hV⟩
  · intro h
    obtain ⟨⟨c, k⟩, rfl⟩ : ∃ y : ℂ × K, WithLp.toLp 2 y = h := ⟨e h, rfl⟩
    rw [hV]
    have : ‖(WithLp.toLp 2 (c, U k) : HH K)‖ ^ 2 = ‖(WithLp.toLp 2 (c, k) : HH K)‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      simp [h1]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  · intro h
    obtain ⟨⟨c, k⟩, rfl⟩ : ∃ y : ℂ × K, WithLp.toLp 2 y = h := ⟨e h, rfl⟩
    exact ⟨WithLp.toLp 2 (c, U' k), by rw [hV, h2]⟩

lemma resolvent {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K] [CompleteSpace K]
    (B : K →L[ℂ] K) (x : ℂ) (hx : ‖x‖ = 1) (h : ‖B - x • (1 : K →L[ℂ] K)‖ ≤ 1 / 2) :
    ∃ C : K →L[ℂ] K, (∀ k, B (C k) = k) ∧ (∀ k, C (B k) = k) ∧ ‖C‖ ≤ 2 := by
  have hx0 : x ≠ 0 := by intro h0; rw [h0] at hx; simp at hx
  have h1 : ‖x⁻¹ • (x • (1 : K →L[ℂ] K) - B)‖ < 1 := by
    rw [norm_smul, norm_inv, hx, inv_one, one_mul, norm_sub_rev]; linarith
  let w := Units.oneSub _ h1
  have hw : (w : K →L[ℂ] K) = x⁻¹ • B := by
    simp only [w, Units.val_oneSub, smul_sub, smul_smul, inv_mul_cancel₀ hx0, one_smul]; abel
  refine ⟨x⁻¹ • ((w⁻¹ : (K →L[ℂ] K)ˣ) : K →L[ℂ] K), ?_, ?_, ?_⟩
  · intro k
    have := congrArg (fun T : K →L[ℂ] K => T k) w.mul_inv
    simp only [hw] at this
    simpa using this
  · intro k
    have := congrArg (fun T : K →L[ℂ] K => T k) w.inv_mul
    simp only [hw] at this
    simpa using this
  · set C := x⁻¹ • ((w⁻¹ : (K →L[ℂ] K)ˣ) : K →L[ℂ] K) with hC
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun k => ?_
    have hBC : B (C k) = k := by
      have := congrArg (fun T : K →L[ℂ] K => T k) w.mul_inv
      simp only [hw] at this
      simpa [hC] using this
    have h2 : x • C k = k - (B - x • (1 : K →L[ℂ] K)) (C k) := by simp [hBC]
    have h3 : ‖C k‖ ≤ ‖k‖ + 1 / 2 * ‖C k‖ := by
      calc ‖C k‖ = ‖x • C k‖ := by rw [norm_smul, hx, one_mul]
        _ ≤ ‖k‖ + ‖(B - x • (1 : K →L[ℂ] K)) (C k)‖ := by rw [h2]; exact norm_sub_le _ _
        _ ≤ _ := by gcongr; exact ContinuousLinearMap.le_of_opNorm_le _ h _
    linarith

lemma choose_tau (N ε : ℝ) (hN : 1 ≤ N) (hε : 0 < ε) :
    ∃ τ : ℂ, τ ≠ 0 ∧ ‖τ‖ ≤ ε ∧ ‖1 + τ * (N : ℂ)‖ = 1 := by
  set t := min ε 1
  have t0 : 0 < t := lt_min hε one_pos
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by linarith : N ≠ 0)
  refine ⟨(exp (I * t) - 1) / N, ?_, ?_, ?_⟩
  · intro h
    rw [div_eq_zero_iff, or_iff_left hN0, sub_eq_zero] at h
    have := congrArg Complex.im h
    rw [mul_comm, Complex.exp_ofReal_mul_I_im] at this
    exact (Real.sin_pos_of_pos_of_lt_pi t0
      (by linarith [min_le_right ε 1, Real.pi_gt_three])).ne' this
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < N)]
    have h1 : ‖exp (I * t) - 1‖ ≤ t := by
      have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t)
      rwa [Real.norm_eq_abs, abs_of_pos t0] at this
    exact (div_le_self (norm_nonneg _) hN).trans (h1.trans (min_le_left _ _))
  · rw [div_mul_cancel₀ _ hN0, add_sub_cancel, mul_comm, Complex.norm_exp_ofReal_mul_I]

end UM

end PartA3

section PartB1
open Complex MeasureTheory Metric Set
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal
namespace UM

noncomputable abbrev mu (R : ℝ) : Measure ℂ := volume.restrict (ball (0 : ℂ) R)
noncomputable abbrev KK (R : ℝ) := Lp ℂ 2 (mu R)

/-- multiplication of an L² function by a function continuous and bounded on the disc -/
lemma memLp_mul {R : ℝ} {s : ℂ → ℂ} (hs : ContinuousOn s (ball 0 R)) {C : ℝ}
    (hC : ∀ z ∈ ball (0 : ℂ) R, ‖s z‖ ≤ C) (g : KK R) :
    MemLp (fun z => s z * g z) 2 (mu R) := by
  have h1 : MemLp (fun z => C * ‖g z‖) 2 (mu R) := (Lp.memLp g).norm.const_mul C
  refine h1.mono ((hs.aestronglyMeasurable measurableSet_ball).mul (Lp.aestronglyMeasurable g)) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  rw [norm_mul]
  have := mul_le_mul_of_nonneg_right (hC z hz) (norm_nonneg (g z))
  exact this.trans (le_abs_self _)

lemma norm_mul_le {R : ℝ} {s : ℂ → ℂ} {C : ℝ} 
    (hC : ∀ z ∈ ball (0 : ℂ) R, ‖s z‖ ≤ C) (g f : KK R)
    (hf : f =ᵐ[mu R] fun z => s z * g z) : ‖f‖ ≤ C * ‖g‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hf, ae_restrict_mem measurableSet_ball] with z hz h2
  rw [hz, norm_mul]
  exact mul_le_mul_of_nonneg_right (hC z h2) (norm_nonneg (g z))

/-- operators `h ↦ (z ↦ A z h * g z)`. -/
lemma exists_kernelOp {R : ℝ} (A : ℂ → (KK R →L[ℂ] ℂ)) (hA : ContinuousOn A (ball 0 R)) {C : ℝ}
    (hC : ∀ z ∈ ball (0 : ℂ) R, ‖A z‖ ≤ C) (g : KK R) :
    ∃ S : KK R →L[ℂ] KK R, ∀ h, S h =ᵐ[mu R] fun z => A z h * g z := by
  have hs : ∀ h : KK R, ContinuousOn (fun z => A z h) (ball 0 R) := fun h =>
    hA.clm_apply continuousOn_const
  have hb : ∀ h : KK R, ∀ z ∈ ball (0 : ℂ) R, ‖A z h‖ ≤ C * ‖h‖ := fun h z hz =>
    (A z).le_of_opNorm_le (hC z hz) h
  let F : KK R →ₗ[ℂ] KK R :=
    { toFun := fun h => (memLp_mul (hs h) (hb h) g).toLp _
      map_add' := by
        intro a c
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        filter_upwards with z
        simp [add_mul]
      map_smul' := by
        intro a c
        simp only [RingHom.id_apply]
        rw [← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        filter_upwards with z
        simp [mul_assoc] }
  have hF : ∀ h, F h =ᵐ[mu R] fun z => A z h * g z := fun h => MemLp.coeFn_toLp (memLp_mul (hs h) (hb h) g)
  refine ⟨F.mkContinuous (C * ‖g‖) ?_, hF⟩
  intro h
  have := norm_mul_le (hb h) g (F h) (hF h)
  linarith [this, mul_right_comm C ‖h‖ ‖g‖]

lemma exists_mulOp (R : ℝ) (s : ℂ → ℂ) (hs : ContinuousOn s (ball 0 R)) (C : ℝ)
    (hC : ∀ z ∈ ball (0 : ℂ) R, ‖s z‖ ≤ C) :
    ∃ T : KK R →L[ℂ] KK R, ∀ h, T h =ᵐ[mu R] fun z => s z * h z := by
  let F : KK R →ₗ[ℂ] KK R :=
    { toFun := fun h => (memLp_mul hs hC h).toLp _
      map_add' := by
        intro a c
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        filter_upwards [Lp.coeFn_add a c] with z hz
        rw [hz]; simp [mul_add]
      map_smul' := by
        intro a c
        simp only [RingHom.id_apply]
        rw [← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        filter_upwards [Lp.coeFn_smul a c] with z hz
        rw [hz]; simp; ring }
  have hF : ∀ h, F h =ᵐ[mu R] fun z => s z * h z := fun h =>
    MemLp.coeFn_toLp (memLp_mul hs hC h)
  exact ⟨F.mkContinuous C fun h => norm_mul_le hC h (F h) (hF h), hF⟩

/-- L² functions have small mass on small balls. -/
lemma small_mass {R : ℝ} (b : KK R) (w : ℂ) (hw : w ∈ ball (0 : ℂ) R) (c ε₀ : ℝ) (hc : 0 < c)
    (hε₀ : 0 < ε₀)
    (hb : ∀ᵐ z ∂(mu R), ‖z - w‖ < ε₀ → c ≤ ‖b z‖ * ‖z - w‖) : False := by
  have hfin : ∫⁻ z, ‖b z‖ₑ ^ 2 ∂(mu R) ≠ ∞ := by
    have := (Lp.memLp b).2
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)] at this
    simpa using this.ne
  let r : ℝ := min ε₀ (R - ‖w‖)
  have hr : 0 < r := lt_min hε₀ (by simpa using hw)
  have hsub : ∀ ε, ε ≤ r → ball w ε ⊆ ball 0 R := by
    intro ε hε z hz
    have h1 : ‖z - w‖ < ε := by simpa [dist_eq_norm] using hz
    have h2 : r ≤ R - ‖w‖ := min_le_right _ _
    have h3 : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by simpa using norm_add_le (z - w) w
    simp; linarith
  have hvol : ∀ ε, 0 < ε → ε ≤ r → mu R (ball w ε) = ENNReal.ofReal ε ^ 2 * NNReal.pi := by
    intro ε _ hε2
    rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.2 (hsub ε hε2),
      Complex.volume_ball]
  have hlim : Filter.Tendsto (fun n : ℕ => r / (n + 1)) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat r |>.comp (Filter.tendsto_add_atTop_nat 1) |>.congr
      (by intro n; simp)
  have hpos : ∀ n : ℕ, 0 < r / (n + 1) := fun n => by positivity
  have hle : ∀ n : ℕ, r / (n + 1) ≤ r := fun n => div_le_self hr.le (by linarith [n.cast_nonneg (α := ℝ)])
  have hm : Filter.Tendsto ((mu R) ∘ fun n : ℕ => ball w (r / (n + 1))) Filter.atTop (nhds 0) := by
    have : ((mu R) ∘ fun n : ℕ => ball w (r / (n + 1))) =
        fun n : ℕ => ENNReal.ofReal (r / (n + 1)) ^ 2 * NNReal.pi := by
      ext n; exact hvol _ (hpos n) (hle n)
    rw [this]
    have h1 := ENNReal.tendsto_ofReal hlim
    have h2 := (ENNReal.continuous_pow 2).tendsto (ENNReal.ofReal 0)
    have h3 := ENNReal.Tendsto.mul_const (h2.comp h1) (b := (NNReal.pi : ℝ≥0∞))
      (Or.inr ENNReal.coe_ne_top)
    simpa using h3
  have h0 := tendsto_setLIntegral_zero hfin hm
  have hlow : ∀ n : ℕ, ENNReal.ofReal c ^ 2 * NNReal.pi ≤
      ∫⁻ z in ball w (r / (n + 1)), ‖b z‖ₑ ^ 2 ∂(mu R) := by
    intro n
    set ε := r / ((n : ℝ) + 1) with hε
    have e0 : 0 < ε := hpos n
    have : ∫⁻ z in ball w ε, ENNReal.ofReal (c / ε) ^ 2 ∂(mu R) ≤
        ∫⁻ z in ball w ε, ‖b z‖ₑ ^ 2 ∂(mu R) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae hb, ae_restrict_mem measurableSet_ball] with z hz hz2
      have h1 : ‖z - w‖ < ε := by simpa [dist_eq_norm] using hz2
      have h2 := hz (h1.trans_le ((hle n).trans (min_le_left _ _)))
      have h3 : c / ε ≤ ‖b z‖ := by
        rw [div_le_iff₀ e0]
        exact h2.trans (mul_le_mul_of_nonneg_left h1.le (norm_nonneg _))
      rw [← ofReal_norm]
      gcongr
    refine le_trans (le_of_eq ?_) this
    rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      hvol ε e0 (hle n), ← mul_assoc, ← mul_pow, ← ENNReal.ofReal_mul (by positivity),
      div_mul_cancel₀ _ e0.ne']
  have h4 := ge_of_tendsto' h0 hlow
  have h5 : 0 < ENNReal.ofReal c ^ 2 * (NNReal.pi : ℝ≥0∞) := by
    apply ENNReal.mul_pos
    · simp [hc]
    · simpa using NNReal.pi_ne_zero
  exact absurd h4 (not_le.2 h5)

instance finmu (R : ℝ) : IsFiniteMeasure (mu R) :=
  ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact measure_ball_lt_top⟩

lemma norm_le_of_bound {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 1 / 2) (f : KK R) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ z ∂(mu R), ‖f z‖ ≤ C) : ‖f‖ ≤ C := by
  refine (Lp.norm_le_of_ae_bound hC h).trans ?_
  have h1 : mu R univ ≤ 1 := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Complex.volume_ball,
      ← ENNReal.ofReal_pow hR0, show ((NNReal.pi : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal Real.pi from
        (ENNReal.ofReal_coe_nnreal (p := NNReal.pi)).symm, ← ENNReal.ofReal_mul (by positivity)]
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [Real.pi_le_four, Real.pi_pos]
  have h2 : measureUnivNNReal (mu R) ≤ 1 := by
    rw [← ENNReal.coe_le_coe, coe_measureUnivNNReal]; exact_mod_cast h1
  have h3 : ((measureUnivNNReal (mu R) : ℝ≥0) : ℝ) ^ (ENNReal.toReal 2)⁻¹ ≤ 1 :=
    Real.rpow_le_one (NNReal.coe_nonneg _) (by exact_mod_cast h2) (by positivity)
  calc _ ≤ 1 * C := by gcongr
    _ = C := one_mul _

/-- the L² space is infinite dimensional -/
lemma infdim (R : ℝ) (hR : 0 < R) : ¬ FiniteDimensional ℂ (KK R) := by
  intro hfd
  have hne : mu R ≠ 0 := by
    intro h
    have : mu R (ball 0 R) = 0 := by rw [h]; rfl
    rw [Measure.restrict_apply measurableSet_ball, inter_self] at this
    exact (measure_ball_pos volume (0 : ℂ) hR).ne' this
  have : Nontrivial (KK R) := by
    refine ⟨⟨(memLp_const (1 : ℂ)).toLp _, 0, ?_⟩⟩
    intro h
    have h1 : (fun _ : ℂ => (1 : ℂ)) =ᵐ[mu R] fun _ => 0 := by
      have a := MemLp.coeFn_toLp (memLp_const (1 : ℂ) (p := 2) (μ := mu R))
      rw [h] at a
      exact a.symm.trans (Lp.coeFn_zero _ _ _)
    have h2 : ∀ᵐ z ∂(mu R), False := by
      filter_upwards [h1] with z hz
      exact one_ne_zero hz
    exact hne (by simpa [Filter.eventually_false_iff_eq_bot, ae_eq_bot] using h2)
  obtain ⟨T, hT⟩ := exists_mulOp R (fun z => z) continuousOn_id R
    (fun z hz => by simpa using (mem_ball_zero_iff.1 hz).le)
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (T : KK R →ₗ[ℂ] KK R)
  obtain ⟨f, hf⟩ := hc.exists_hasEigenvector
  have hf1 : T f = c • f := hf.apply_eq_smul
  apply hf.2
  apply Lp.ext
  have hnull : ∀ᵐ z ∂(mu R), z ≠ c := by
    refine ae_restrict_of_ae ?_
    simp [ae_iff]
  have h3 := hT f
  rw [hf1] at h3
  filter_upwards [h3, Lp.coeFn_smul c f, hnull, Lp.coeFn_zero ℂ 2 (mu R)] with z h4 h5 h6 h7
  rw [h5] at h4
  rw [h7]
  simp at h4 ⊢
  rcases h4 with h | h
  · exact absurd h.symm h6
  · exact h

end UM

end PartB1

section PartC1
open Complex Metric Set
open scoped ComplexConjugate NNReal
namespace UM

lemma expI_sub (a b : ℝ) : ‖exp (I * a) - exp (I * b)‖ ≤ |a - b| := by
  have : exp (I * a) - exp (I * b) = exp (I * b) * (exp (I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add]; push_cast; ring_nf
  rw [this, norm_mul, mul_comm I (b : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma expI_quad (a b A : ℝ) (ha : |a| ≤ A) (hb : |b| ≤ A) (hA : A ≤ 1 / 2) :
    ‖(exp (I * a) - I * a) - (exp (I * b) - I * b)‖ ≤ 3 * A * |a - b| := by
  have e : (exp (I * a) - I * a) - (exp (I * b) - I * b) =
      (exp (I * b) - exp (I * (0 : ℝ))) * (exp (I * ((a - b : ℝ) : ℂ)) - exp (I * (0 : ℝ))) +
      (exp (I * ((a - b : ℝ) : ℂ)) - 1 - I * ((a - b : ℝ) : ℂ)) := by
    have : exp (I * a) = exp (I * b) * exp (I * ((a - b : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; push_cast; ring_nf
    rw [this]; push_cast; simp; ring
  have h0 : |a - b| ≤ 2 * A := (abs_sub _ _).trans (by linarith)
  have hn : ‖I * ((a - b : ℝ) : ℂ)‖ = |a - b| := by
    rw [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := expI_sub b 0
  have h2 := expI_sub (a - b) 0
  have h3 := Complex.norm_exp_sub_one_sub_id_le (x := I * ((a - b : ℝ) : ℂ)) (by rw [hn]; linarith)
  rw [hn] at h3
  rw [sub_zero] at h1 h2
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have h4 := mul_le_mul (h1.trans hb) h2 (norm_nonneg _) ((abs_nonneg _).trans hb)
  nlinarith [abs_nonneg (a - b)]

noncomputable def x0 : ℂ := ⟨1 / 2, √3 / 2⟩
noncomputable def d0 : ℂ := ⟨-1 / 2, √3 / 2⟩
noncomputable def al (z : ℂ) : ℝ := z.re / √3 - z.im
noncomputable def th (z : ℂ) : ℝ := -(z.re / √3) - z.im
noncomputable def xi (z : ℂ) : ℂ := x0 * exp (I * al z)
noncomputable def dd (z : ℂ) : ℂ := d0 * exp (I * th z)

lemma s3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)

lemma norm_x0 : ‖x0‖ = 1 := by
  have : ‖x0‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [x0]; nlinarith [s3]
  nlinarith [norm_nonneg x0]

lemma norm_d0 : ‖d0‖ = 1 := by
  have : ‖d0‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [d0]; nlinarith [s3]
  nlinarith [norm_nonneg d0]

lemma norm_xi (z : ℂ) : ‖xi z‖ = 1 := by
  rw [xi, norm_mul, norm_x0, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul]
lemma norm_dd (z : ℂ) : ‖dd z‖ = 1 := by
  rw [dd, norm_mul, norm_d0, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul]

lemma div_s3 (x : ℝ) : |x / √3| ≤ |x| := by
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < √3)]
  apply div_le_self (abs_nonneg _)
  rw [Real.one_le_sqrt]; norm_num

lemma al_sub (z w : ℂ) : |al z - al w| ≤ 2 * ‖z - w‖ := by
  have e : al z - al w = (z - w).re / √3 - (z - w).im := by simp [al]; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  linarith [div_s3 (z - w).re, Complex.abs_re_le_norm (z - w), Complex.abs_im_le_norm (z - w)]
lemma th_sub (z w : ℂ) : |th z - th w| ≤ 2 * ‖z - w‖ := by
  have e : th z - th w = -((z - w).re / √3) - (z - w).im := by simp [th]; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  linarith [div_s3 (z - w).re, Complex.abs_re_le_norm (z - w), Complex.abs_im_le_norm (z - w)]

lemma xi_lip (z w : ℂ) : ‖xi z - xi w‖ ≤ 2 * ‖z - w‖ := by
  rw [xi, xi, ← mul_sub, norm_mul, norm_x0, one_mul]
  exact (expI_sub _ _).trans (al_sub _ _)
lemma dd_lip (z w : ℂ) : ‖dd z - dd w‖ ≤ 2 * ‖z - w‖ := by
  rw [dd, dd, ← mul_sub, norm_mul, norm_d0, one_mul]
  exact (expI_sub _ _).trans (th_sub _ _)
lemma xi_zero : xi 0 = x0 := by simp [xi, al]
lemma dd_zero : dd 0 = d0 := by simp [dd, th]
lemma d0_eq : d0 = x0 - 1 := by
  apply Complex.ext <;> simp [d0, x0]; norm_num

lemma cont_xi : Continuous xi := by unfold xi al; fun_prop
lemma cont_dd : Continuous dd := by unfold dd th; fun_prop

lemma rr_lip (R : ℝ) (hR : R ≤ 1 / 4) (z w : ℂ) (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    ‖(dd z - xi z - z) - (dd w - xi w - w)‖ ≤ 24 * R * ‖z - w‖ := by
  have lin : ∀ z : ℂ, z = d0 * (I * th z) - x0 * (I * al z) := by
    intro z
    have h3 : √3 ≠ 0 := by positivity
    apply Complex.ext
    · simp [d0, x0, al, th]
      field_simp
      nlinarith [s3]
    · simp [d0, x0, al, th]
      field_simp
      ring
  have e : (dd z - xi z - z) - (dd w - xi w - w) =
      d0 * ((exp (I * th z) - I * th z) - (exp (I * th w) - I * th w)) -
      x0 * ((exp (I * al z) - I * al z) - (exp (I * al w) - I * al w)) := by
    conv_lhs => rw [show dd z - xi z - z = dd z - xi z - (d0 * (I * th z) - x0 * (I * al z)) by
      rw [← lin z], show dd w - xi w - w = dd w - xi w - (d0 * (I * th w) - x0 * (I * al w)) by
      rw [← lin w]]
    simp only [dd, xi]; ring
  have bt : ∀ z : ℂ, ‖z‖ ≤ R → |th z| ≤ 2 * R := fun z hz => by
    have := th_sub z 0
    simp only [sub_zero, show th 0 = 0 by simp [th]] at this; linarith
  have ba : ∀ z : ℂ, ‖z‖ ≤ R → |al z| ≤ 2 * R := fun z hz => by
    have := al_sub z 0
    simp only [sub_zero, show al 0 = 0 by simp [al]] at this; linarith
  have h1 := expI_quad (th z) (th w) (2 * R) (bt z hz) (bt w hw) (by linarith)
  have h2 := expI_quad (al z) (al w) (2 * R) (ba z hz) (ba w hw) (by linarith)
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hz
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_d0, norm_x0, one_mul, one_mul]
  have h3 := mul_le_mul_of_nonneg_left (th_sub z w) (by positivity : 0 ≤ 3 * (2 * R))
  have h4 := mul_le_mul_of_nonneg_left (al_sub z w) (by positivity : 0 ≤ 3 * (2 * R))
  linarith

/-- Either `z + g z` vanishes somewhere in the disc or it is at least half the distance to the
boundary. -/
lemma zero_or (R : ℝ) (g : ℂ → ℂ)
    (hg : ∀ z ∈ ball (0 : ℂ) R, ∀ w ∈ ball (0 : ℂ) R, ‖g z - g w‖ ≤ 1 / 2 * ‖z - w‖) :
    (∃ w ∈ ball (0 : ℂ) R, w + g w = 0) ∨ ∀ z ∈ ball (0 : ℂ) R, R - ‖z‖ ≤ 2 * ‖z + g z‖ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, z, hz, h2⟩ := hcon
  set r := 2 * ‖z + g z‖
  have hsub : closedBall z r ⊆ ball 0 R := by
    intro w hw
    have a : ‖w - z‖ ≤ r := by simpa [dist_eq_norm] using hw
    have b : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by simpa using norm_add_le (w - z) z
    simp; linarith
  have hr : 0 ≤ r := by positivity
  have maps : MapsTo (fun w => -g w) (closedBall z r) (closedBall z r) := by
    intro w hw
    have a : ‖w - z‖ ≤ r := by simpa [dist_eq_norm] using hw
    have b := hg w (hsub hw) z hz
    have c : -g w - z = -(g w - g z) - (z + g z) := by ring
    simp only [mem_closedBall, dist_eq_norm, c]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    have : ‖z + g z‖ = r / 2 := by simp [r]
    linarith
  have hc : ContractingWith (1 / 2 : ℝ≥0) (maps.restrict (fun w => -g w) _ _) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    rintro ⟨a, ha⟩ ⟨c, hc⟩
    have := hg a (hsub ha) c (hsub hc)
    simp only [Subtype.dist_eq, MapsTo.val_restrict_apply, dist_eq_norm]
    rw [show -g a - -g c = -(g a - g c) by ring, norm_neg]
    simpa using this
  obtain ⟨w, hw, hf, -⟩ := hc.exists_fixedPoint' isClosed_closedBall.isComplete maps
    (mem_closedBall_self hr) (edist_ne_top _ _)
  apply h1 w (hsub hw)
  have : -g w = w := hf
  linear_combination -this

end UM

end PartC1

section PartC2
open Complex MeasureTheory Metric Set
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal
namespace UM

lemma uniq {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K] (E M X U D : K →L[ℂ] K) (R : ℝ)
    (hR0 : 0 < R) (hR : R ≤ 1 / 1000000)
    (nX : ∀ k, ‖X k - x0 • k‖ ≤ 2 * R * ‖k‖) (nM : ∀ k, ‖M k - d0 • k‖ ≤ 2 * R * ‖k‖)
    (nU : ∀ k, ‖d0 • U k - x0 • k‖ ≤ 8 * R * ‖k‖) (nDU : ∀ k, ‖D (U k) - x0 • k‖ ≤ 1 / 40 * ‖k‖)
    (hUn : ∀ k, ‖U k‖ = ‖k‖) (h1 : ∀ h, M (E (U h)) + E (D (U h)) - X (E h) = 0) : E = 0 := by
  have h2 : ‖E‖ ≤ 1 / 2 * ‖E‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    have e1 : x0 • E h = -(M (E (U h)) - d0 • E (U h)) - E (d0 • U h - x0 • h)
        - E (D (U h) - x0 • h) + (X (E h) - x0 • E h) := by
      have := h1 h
      rw [sub_eq_zero] at this
      rw [← this]
      simp only [map_sub, map_smul]
      abel
    have b1 := nM (E (U h))
    have b2 := E.le_opNorm (d0 • U h - x0 • h)
    have b3 := E.le_opNorm (D (U h) - x0 • h)
    have b4 := nX (E h)
    have b5 := E.le_opNorm (U h)
    have b6 := E.le_opNorm h
    have b7 := nU h
    have b8 := nDU h
    rw [hUn] at b5
    have b9 : ‖E h‖ = ‖x0 • E h‖ := by rw [norm_smul, norm_x0, one_mul]
    rw [b9, e1]
    have c1 := norm_add_le (-(M (E (U h)) - d0 • E (U h)) - E (d0 • U h - x0 • h)
        - E (D (U h) - x0 • h)) (X (E h) - x0 • E h)
    have c2 := norm_sub_le (-(M (E (U h)) - d0 • E (U h)) - E (d0 • U h - x0 • h))
        (E (D (U h) - x0 • h))
    have c3 := norm_sub_le (-(M (E (U h)) - d0 • E (U h))) (E (d0 • U h - x0 • h))
    rw [norm_neg] at c3
    set Q := ‖E‖ * ‖h‖ with hQ
    have hQ0 : 0 ≤ Q := by positivity
    have f2 : ‖E (d0 • U h - x0 • h)‖ ≤ 8 * R * Q :=
      b2.trans (by rw [hQ]; nlinarith [mul_le_mul_of_nonneg_left b7 (norm_nonneg E)])
    have f3 : ‖E (D (U h) - x0 • h)‖ ≤ 1 / 40 * Q :=
      b3.trans (by rw [hQ]; nlinarith [mul_le_mul_of_nonneg_left b8 (norm_nonneg E)])
    have f1 : ‖M (E (U h)) - d0 • E (U h)‖ ≤ 2 * R * Q :=
      b1.trans (mul_le_mul_of_nonneg_left b5 (by positivity))
    have f4 : ‖X (E h) - x0 • E h‖ ≤ 2 * R * Q :=
      b4.trans (mul_le_mul_of_nonneg_left b6 (by positivity))
    have f5 : R * Q ≤ 1 / 1000000 * Q := mul_le_mul_of_nonneg_right hR hQ0
    rw [mul_assoc, ← hQ]
    linarith
  have h3 : ‖E‖ = 0 := by linarith [norm_nonneg E]
  exact norm_eq_zero.1 h3

lemma finish (R : ℝ) (hR0 : 0 < R) (hR : R ≤ 1 / 1000000) (b : KK R) (p τ σ : ℂ) (G S : ℂ → ℂ)
    (hτ0 : τ ≠ 0) (hτ : ‖τ‖ ≤ R / 1000) (hp1 : ‖p‖ ≤ 1) (hbs : ‖b‖ ^ 2 ≤ 1 / 100)
    (hbs' : ‖b‖ ≤ 1 / 10) (hpl : 9 / 10 ≤ ‖p‖) (hσ2 : ‖σ‖ ≤ 2) (hσp : ‖p‖ ≤ ‖σ‖ + ‖b‖)
    (hG : ∀ z ∈ ball (0 : ℂ) R, ∀ w ∈ ball (0 : ℂ) R,
      ‖G z - G w‖ ≤ ‖b‖ * (16 * ‖z - w‖ * ‖b‖))
    (hG0 : ‖G 0‖ ≤ 2 * ‖b‖ ^ 2) (hσC : ∀ z ∈ ball (0 : ℂ) R, ‖S z‖ ≤ 4 * ‖b‖)
    (hp1' : ‖p - 1‖ ≤ 2 * ‖b‖ ^ 2 + 4 * ‖τ‖)
    (main : ∀ᵐ z ∂(mu R), (z + ((dd z - xi z - z) + p - G z)) * b z =
      τ * xi z * (σ - S z) * ((R - ‖z‖ : ℝ) : ℂ)) : False := by
  have hball : ∀ z ∈ ball (0 : ℂ) R, ‖z‖ < R := fun z hz => mem_ball_zero_iff.1 hz
  have hτp : 0 < ‖τ‖ := norm_pos_iff.2 hτ0
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) R := by simpa using hR0
  let g : ℂ → ℂ := fun z => (dd z - xi z - z) + p - G z
  have hg : ∀ z ∈ ball (0 : ℂ) R, ∀ w ∈ ball (0 : ℂ) R, ‖g z - g w‖ ≤ 1 / 2 * ‖z - w‖ := by
    intro z hz w hw
    have e : g z - g w = ((dd z - xi z - z) - (dd w - xi w - w)) -
        (G z - G w) := by simp only [g]; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have h1 := rr_lip R (by linarith) z w (hball z hz).le (hball w hw).le
    have h2 := hG z hz w hw
    have h3 : ‖b‖ * (16 * ‖z - w‖ * ‖b‖) ≤ 16 / 100 * ‖z - w‖ := by
      calc _ = 16 * ‖b‖ ^ 2 * ‖z - w‖ := by ring
        _ ≤ 16 * (1 / 100) * ‖z - w‖ := by gcongr
        _ = _ := by ring
    have h4 : 24 * R * ‖z - w‖ ≤ 24 * (1 / 1000000) * ‖z - w‖ := by gcongr
    nlinarith [norm_nonneg (z - w)]
  have hup : ∀ z ∈ ball (0 : ℂ) R, ‖σ - S z‖ ≤ 3 := fun z hz =>
    (norm_sub_le _ _).trans (by linarith [hσC z hz])
  have hlo : ∀ z ∈ ball (0 : ℂ) R, 1 / 4 ≤ ‖σ - S z‖ := by
    intro z hz
    have h1 := norm_sub_norm_le σ (S z)
    linarith [hσC z hz]
  have mainn : ∀ᵐ z ∂(mu R), ‖z + g z‖ * ‖b z‖ =
      ‖τ‖ * ‖σ - S z‖ * (R - ‖z‖) := by
    filter_upwards [main, ae_restrict_mem measurableSet_ball] with z hz hz2
    rw [← norm_mul, hz, norm_mul, norm_mul, norm_mul, norm_xi, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by linarith [hball z hz2])]
  rcases zero_or R g hg with ⟨w, hw, hw0⟩ | hall
  · -- a zero inside: b is not square integrable
    have hd : 0 < R - ‖w‖ := by linarith [hball w hw]
    refine small_mass b w hw (‖τ‖ * (R - ‖w‖) / 12) ((R - ‖w‖) / 2) (by positivity) (by positivity) ?_
    filter_upwards [mainn, ae_restrict_mem measurableSet_ball] with z hz hz2 hzw
    have h1 : ‖z + g z‖ ≤ 3 / 2 * ‖z - w‖ := by
      have : z + g z = (z - w) + (g z - g w) := by linear_combination hw0
      rw [this]
      refine (norm_add_le _ _).trans ?_
      linarith [hg z hz2 w hw]
    have h2 : (R - ‖w‖) / 2 ≤ R - ‖z‖ := by
      have := norm_sub_norm_le z w
      linarith
    have h3 : ‖τ‖ * (1 / 4) * ((R - ‖w‖) / 2) ≤ ‖τ‖ * ‖σ - S z‖ * (R - ‖z‖) := by
      gcongr
      exact hlo z hz2
    rw [← hz] at h3
    have h4 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (b z))
    linarith
  · -- no zero: b is tiny, and then there is a zero
    have hbt : ‖b‖ ≤ 6 * ‖τ‖ := by
      apply norm_le_of_bound hR0.le (by linarith) b (by positivity)
      filter_upwards [mainn, ae_restrict_mem measurableSet_ball] with z hz hz2
      have h1 := hall z hz2
      have h2 : 0 < R - ‖z‖ := by linarith [hball z hz2]
      have h3 : 0 < ‖z + g z‖ := by linarith
      have h4 : ‖τ‖ * ‖σ - S z‖ * (R - ‖z‖) ≤ ‖τ‖ * 3 * (2 * ‖z + g z‖) := by
        gcongr
        exact hup z hz2
      rw [← hz] at h4
      have : ‖z + g z‖ * ‖b z‖ ≤ ‖z + g z‖ * (6 * ‖τ‖) := by linarith
      exact le_of_mul_le_mul_left this h3
    have h0 := hall 0 h0b
    rw [norm_zero, sub_zero, zero_add] at h0
    have g0 : g 0 = (p - 1) - G 0 := by
      simp only [g, dd_zero, xi_zero, d0_eq]; ring
    have h4 : ‖g 0‖ ≤ 4 * ‖b‖ ^ 2 + 4 * ‖τ‖ := by
      rw [g0]
      exact (norm_sub_le _ _).trans (by linarith [hG0, hp1'])
    have h5 : ‖b‖ ^ 2 ≤ 36 * ‖τ‖ ^ 2 := by
      calc ‖b‖ ^ 2 ≤ (6 * ‖τ‖) ^ 2 := by gcongr
        _ = _ := by ring
    have h6 : ‖τ‖ ^ 2 ≤ ‖τ‖ * (1 / 1000) := by
      rw [sq]; gcongr; linarith
    linarith

end UM

end PartC2

section PartC3
open Complex MeasureTheory Metric Set
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal
namespace UM

lemma structured (R : ℝ) (hR0 : 0 < R) (hR : R ≤ 1 / 1000000)
    (U X M D : KK R →L[ℂ] KK R) (φ σ' : KK R →L[ℂ] ℂ) (b β : KK R) (τ : ℂ)
    (C : ℂ → (KK R →L[ℂ] KK R))
    (hU : ∀ h, U h =ᵐ[mu R] fun z => xi z * conj (dd z) * h z)
    (hX : ∀ h, X h =ᵐ[mu R] fun z => xi z * h z)
    (hM : ∀ h, M h =ᵐ[mu R] fun z => dd z * h z)
    (hUn : ∀ k, ‖U k‖ = ‖k‖) (hCc : ContinuousOn C (ball 0 R))
    (hC : ∀ z ∈ ball (0 : ℂ) R, ∀ k, C z (dd z • U k + D (U k) - xi z • k) = k)
    (hC2 : ∀ z ∈ ball (0 : ℂ) R, ∀ k, ‖C z k‖ ≤ 2 * ‖k‖)
    (hφ1 : ∀ k, ‖φ k‖ ≤ ‖k‖) (hσ'n : ∀ k, ‖σ' k‖ ≤ 2 * ‖k‖)
    (nX : ∀ k, ‖X k - x0 • k‖ ≤ 2 * R * ‖k‖) (nM : ∀ k, ‖M k - d0 • k‖ ≤ 2 * R * ‖k‖)
    (nU : ∀ k, ‖d0 • U k - x0 • k‖ ≤ 8 * R * ‖k‖) (nDU : ∀ k, ‖D (U k) - x0 • k‖ ≤ 1 / 40 * ‖k‖)
    (kk : ∀ h, D (D (U h)) = X (D h) + (τ * σ' h) • X β - φ (U h) • b) :
    ∀ h, D h =ᵐ[mu R] fun z =>
      dd z * h z + ((τ * xi z) * σ' (C z h) * β z - φ (U (C z h)) * b z) := by
  obtain ⟨S1, hS1⟩ := exists_kernelOp (R := R) (fun z => (τ * xi z) • σ'.comp (C z))
    (((continuous_const.mul cont_xi).continuousOn).smul (continuousOn_const.clm_comp hCc))
    (C := ‖τ‖ * 4) (by
      intro z hz
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun k => ?_
      have := (hσ'n (C z k)).trans (mul_le_mul_of_nonneg_left (hC2 z hz k) zero_le_two)
      simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
        norm_mul, norm_xi, mul_one]
      nlinarith [mul_le_mul_of_nonneg_left this (norm_nonneg τ)]) β
  obtain ⟨S2, hS2⟩ := exists_kernelOp (R := R) (fun z => -(φ.comp (U.comp (C z))))
    ((continuousOn_const.clm_comp (continuousOn_const.clm_comp hCc)).neg)
    (C := 2) (by
      intro z hz
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun k => ?_
      have := (hφ1 (U (C z k)))
      rw [hUn] at this
      simp only [neg_apply, ContinuousLinearMap.comp_apply, norm_neg]
      exact this.trans (hC2 z hz k)) b
  -- algebra of multiplication operators
  have hMU : ∀ h, M (U h) = X h := by
    intro h
    apply Lp.ext
    filter_upwards [hM (U h), hU h, hX h] with z h1 h2 h3
    have h4 : dd z * conj (dd z) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_dd]; simp
    rw [h1, h2, h3]; linear_combination xi z * h z * h4
  have hMX : ∀ h, M (X h) = X (M h) := by
    intro h
    apply Lp.ext
    filter_upwards [hM (X h), hX h, hX (M h), hM h] with z h1 h2 h3 h4
    rw [h1, h2, h3, h4]; ring
  -- D = M + S1 + S2
  have hS : ∀ h, M ((S1 + S2) (U h)) + (S1 + S2) (D (U h)) - X ((S1 + S2) h) =
      (τ * σ' h) • X β - φ (U h) • b := by
    intro h
    apply Lp.ext
    have hadd : ∀ k, (S1 + S2) k =ᵐ[mu R] fun z =>
        (τ * xi z) * σ' (C z k) * β z - φ (U (C z k)) * b z := by
      intro k
      filter_upwards [hS1 k, hS2 k, Lp.coeFn_add (S1 k) (S2 k)] with z h1 h2 h3
      rw [add_apply, h3, Pi.add_apply, h1, h2]
      simp; ring
    filter_upwards [ae_restrict_mem measurableSet_ball, hM ((S1 + S2) (U h)), hX ((S1 + S2) h),
      hadd (U h), hadd (D (U h)), hadd h, hX β,
      Lp.coeFn_sub (M ((S1 + S2) (U h)) + (S1 + S2) (D (U h))) (X ((S1 + S2) h)),
      Lp.coeFn_add (M ((S1 + S2) (U h))) ((S1 + S2) (D (U h))),
      Lp.coeFn_sub ((τ * σ' h) • X β) (φ (U h) • b), Lp.coeFn_smul (τ * σ' h) (X β),
      Lp.coeFn_smul (φ (U h)) b] with z hz a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    rw [a7, a9, Pi.sub_apply, Pi.sub_apply, a8, Pi.add_apply, a10, a11, a1, a2, a3, a4, a5,
      Pi.smul_apply, Pi.smul_apply, a6, smul_eq_mul, smul_eq_mul]
    have key : h = dd z • C z (U h) + C z (D (U h)) - xi z • C z h := by
      conv_lhs => rw [← hC z hz h]
      simp only [map_sub, map_add, map_smul]
    have k1 := congrArg σ' key
    have k2 := congrArg (fun k => φ (U k)) key
    simp only [map_sub, map_add, map_smul, smul_eq_mul] at k1 k2
    linear_combination (-(τ * xi z * β z)) * k1 + b z * k2
  have hD : ∀ h, M ((D - M) (U h)) + (D - M) (D (U h)) - X ((D - M) h) =
      (τ * σ' h) • X β - φ (U h) • b := by
    intro h
    have h2 := kk h
    simp only [sub_apply, map_sub, h2, hMU, hMX]
    abel
  have hE : D - M - (S1 + S2) = 0 := by
    set E := D - M - (S1 + S2) with hEdef
    have h1 : ∀ h, M (E (U h)) + E (D (U h)) - X (E h) = 0 := by
      intro h
      have := (hD h).trans (hS h).symm
      rw [← sub_eq_zero] at this
      rw [← this, hEdef]
      simp only [sub_apply (D - M), map_sub]
      abel
    exact uniq E M X U D R hR0 hR nX nM nU nDU hUn h1
  intro h
  have h1 : D h = M h + (S1 h + S2 h) := by
    have := congrArg (fun T : KK R →L[ℂ] KK R => T h) hE
    simp only [sub_apply, add_apply, zero_apply, sub_sub, sub_eq_zero] at this
    exact this
  rw [h1]
  filter_upwards [hM h, hS1 h, hS2 h, Lp.coeFn_add (M h) (S1 h + S2 h),
    Lp.coeFn_add (S1 h) (S2 h)] with z a1 a2 a3 a4 a5
  rw [a4, Pi.add_apply, a5, Pi.add_apply, a1, a2, a3]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, neg_apply]
  ring

end UM

end PartC3

section PartD1
open Complex MeasureTheory Metric Set
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal
namespace UM

theorem no_solution (R : ℝ) (hR0 : 0 < R) (hR : R ≤ 1 / 1000000)
    (U X M D : KK R →L[ℂ] KK R) (φ : KK R →L[ℂ] ℂ) (b β : KK R) (p τ : ℂ)
    (hU : ∀ h, U h =ᵐ[mu R] fun z => xi z * conj (dd z) * h z)
    (hX : ∀ h, X h =ᵐ[mu R] fun z => xi z * h z)
    (hM : ∀ h, M h =ᵐ[mu R] fun z => dd z * h z)
    (hβ : β =ᵐ[mu R] fun z => ((R - ‖z‖ : ℝ) : ℂ))
    (hUn : ∀ k, ‖U k‖ = ‖k‖) (hXn : ∀ k, ‖X k‖ = ‖k‖) (hβn : ‖β‖ ≤ 1)
    (hτ0 : τ ≠ 0) (hτ : ‖τ‖ ≤ R / 1000)
    (hp : ‖p‖ ^ 2 + ‖b‖ ^ 2 = 1) (hn : ∀ k, ‖φ k‖ ^ 2 + ‖D k‖ ^ 2 = ‖k‖ ^ 2)
    (orth : ∀ k, conj p * φ k + ⟪b, D k⟫_ℂ = 0) (hφ : ∀ k, ‖φ k‖ ≤ ‖b‖ * ‖k‖)
    (ee : p * p + φ b = p + τ * (p + ⟪β, b⟫_ℂ))
    (ke : p • b + D b = X b + (τ * (p + ⟪β, b⟫_ℂ)) • X β)
    (kk : ∀ k, φ (U k) • b + D (D (U k)) = X (D k) + (τ * (φ k + ⟪β, D k⟫_ℂ)) • X β) :
    False := by
  have hball : ∀ z ∈ ball (0 : ℂ) R, ‖z‖ < R := fun z hz => mem_ball_zero_iff.1 hz
  have hτp : 0 < ‖τ‖ := norm_pos_iff.2 hτ0
  have hp1 : ‖p‖ ≤ 1 := by nlinarith [norm_nonneg p, sq_nonneg ‖b‖]
  have hb1 : ‖b‖ ≤ 1 := by nlinarith [norm_nonneg b, sq_nonneg ‖p‖]
  have hDle : ∀ k, ‖D k‖ ≤ ‖k‖ := fun k => by
    have := hn k
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith [sq_nonneg ‖φ k‖])
  -- nearness of multiplication operators to scalars
  have near : ∀ (T : KK R →L[ℂ] KK R) (s : ℂ → ℂ) (x : ℂ) (c : ℝ),
      (∀ h, T h =ᵐ[mu R] fun z => s z * h z) → (∀ z ∈ ball (0 : ℂ) R, ‖s z - x‖ ≤ c) →
      ∀ k, ‖T k - x • k‖ ≤ c * ‖k‖ := by
    intro T s x c hT hc k
    apply norm_mul_le (s := fun z => s z - x) hc k
    filter_upwards [hT k, Lp.coeFn_sub (T k) (x • k), Lp.coeFn_smul x k] with z h1 h2 h3
    rw [h2, Pi.sub_apply, h1, h3, Pi.smul_apply, smul_eq_mul]; ring
  have nX : ∀ k, ‖X k - x0 • k‖ ≤ 2 * R * ‖k‖ := by
    apply near X xi x0 _ hX
    intro z hz
    have := xi_lip z 0
    rw [xi_zero, sub_zero] at this
    linarith [hball z hz]
  have nM : ∀ k, ‖M k - d0 • k‖ ≤ 2 * R * ‖k‖ := by
    apply near M dd d0 _ hM
    intro z hz
    have := dd_lip z 0
    rw [dd_zero, sub_zero] at this
    linarith [hball z hz]
  have cd : ∀ z w, ‖dd z * (xi w * conj (dd w)) - xi z‖ ≤ 4 * ‖z - w‖ := by
    intro z w
    have h1 : dd w * conj (dd w) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_dd]; simp
    have : dd z * (xi w * conj (dd w)) - xi z =
        (dd z - dd w) * (xi w * conj (dd w)) + -(xi z - xi w) := by linear_combination xi w * h1
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_neg, RCLike.norm_conj, norm_xi, norm_dd, one_mul, mul_one]
    linarith [xi_lip z w, dd_lip z w]
  have nU : ∀ z ∈ ball (0 : ℂ) R, ∀ k, ‖dd z • U k - xi z • k‖ ≤ 8 * R * ‖k‖ := by
    intro z hz k
    apply norm_mul_le (s := fun w => dd z * (xi w * conj (dd w)) - xi z) ?_ k
    · filter_upwards [hU k, Lp.coeFn_sub (dd z • U k) (xi z • k), Lp.coeFn_smul (xi z) k,
        Lp.coeFn_smul (dd z) (U k)] with w h1 h2 h3 h4
      rw [h2, Pi.sub_apply, h3, h4, Pi.smul_apply, Pi.smul_apply, h1, smul_eq_mul, smul_eq_mul]
      ring
    · intro w hw
      have := norm_sub_le z w
      linarith [cd z w, hball z hz, hball w hw]
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) R := by simpa using hR0
  -- a priori bounds
  set σ : ℂ := p + ⟪β, b⟫_ℂ with hσ
  have hin : ‖⟪β, b⟫_ℂ‖ ≤ ‖b‖ := (norm_inner_le_norm _ _).trans (by nlinarith [norm_nonneg b])
  have hσ2 : ‖σ‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
  have hXβ : ‖X β‖ ≤ 1 := by rw [hXn]; exact hβn
  have hx2 : x0.re = 1 / 2 := rfl
  have hbs : ‖b‖ ^ 2 ≤ 1 / 100 := by
    have h1 := apriori1 p x0 (τ * σ) b (X β) φ D X (2 * R) (2 * ‖τ‖) norm_x0 hx2 hp ee ke (orth b)
      (by positivity) (nX b) (by rw [norm_mul]; nlinarith) hXβ
    by_contra hcon
    push Not at hcon
    nlinarith
  have hbs' : ‖b‖ ≤ 1 / 10 := by nlinarith [norm_nonneg b]
  have nDU : ∀ k, ‖D (U k) - x0 • k‖ ≤ 1 / 40 * ‖k‖ := by
    intro k
    refine (apriori2 x0 τ b β (X β) φ D X U (2 * R) (by linarith) hn hφ kk nX hUn (by positivity)
      hβn hXβ k).trans ?_
    gcongr
    linarith
  -- the resolvent family
  let B : ℂ → (KK R →L[ℂ] KK R) := fun z => dd z • U + D.comp U - xi z • 1
  have hB : ∀ z k, B z k = dd z • U k + D (U k) - xi z • k := fun z k => rfl
  have hBn : ∀ z ∈ ball (0 : ℂ) R, ‖B z - x0 • (1 : KK R →L[ℂ] KK R)‖ ≤ 1 / 2 := by
    intro z hz
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun k => ?_
    have : (B z - x0 • (1 : KK R →L[ℂ] KK R)) k =
        (dd z • U k - xi z • k) + (D (U k) - x0 • k) := by
      rw [sub_apply, hB]; simp; abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    nlinarith [nU z hz k, nDU k, norm_nonneg k]
  have hCex : ∀ z, ∃ C : KK R →L[ℂ] KK R, z ∈ ball (0 : ℂ) R →
      (∀ k, B z (C k) = k) ∧ (∀ k, C (B z k) = k) ∧ ‖C‖ ≤ 2 := by
    intro z
    by_cases hz : z ∈ ball (0 : ℂ) R
    · obtain ⟨C, hC⟩ := resolvent (B z) x0 norm_x0 (hBn z hz)
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose C hC using hCex
  have hC2 : ∀ z ∈ ball (0 : ℂ) R, ∀ k, ‖C z k‖ ≤ 2 * ‖k‖ := fun z hz k =>
    ContinuousLinearMap.le_of_opNorm_le _ (hC z hz).2.2 k
  have hClip : ∀ z ∈ ball (0 : ℂ) R, ∀ w ∈ ball (0 : ℂ) R, ∀ k,
      ‖C z k - C w k‖ ≤ 16 * ‖z - w‖ * ‖k‖ := by
    intro z hz w hw k
    have h1 : C z k - C w k = C z (B w (C w k) - B z (C w k)) := by
      rw [map_sub, (hC w hw).1, (hC z hz).2.1]
    rw [h1]
    refine (hC2 z hz _).trans ?_
    have h2 : B w (C w k) - B z (C w k) =
        -((dd z - dd w) • U (C w k)) + (xi z - xi w) • C w k := by
      rw [hB, hB, sub_smul, sub_smul]; abel
    have h3 : ‖B w (C w k) - B z (C w k)‖ ≤ 4 * ‖z - w‖ * ‖C w k‖ := by
      rw [h2]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_smul, norm_smul, hUn]
      nlinarith [mul_le_mul_of_nonneg_right (dd_lip z w) (norm_nonneg (C w k)),
        mul_le_mul_of_nonneg_right (xi_lip z w) (norm_nonneg (C w k))]
    have h4 := mul_le_mul_of_nonneg_left (hC2 w hw k) (by positivity : 0 ≤ 4 * ‖z - w‖)
    linarith
  have hCc : ContinuousOn C (ball 0 R) := by
    have : LipschitzOnWith 16 C (ball 0 R) := by
      refine LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_
      rw [dist_eq_norm, dist_eq_norm]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun k => ?_
      simpa using hClip z hz w hw k
    exact this.continuousOn
  let σ' : KK R →L[ℂ] ℂ := φ + (innerSL ℂ β).comp D
  have hσ' : ∀ k, σ' k = φ k + ⟪β, D k⟫_ℂ := fun k => rfl
  have hφ1 : ∀ k, ‖φ k‖ ≤ ‖k‖ := fun k => (hφ k).trans (by nlinarith [norm_nonneg k])
  have hσ'n : ∀ k, ‖σ' k‖ ≤ 2 * ‖k‖ := by
    intro k
    rw [hσ']
    refine (norm_add_le _ _).trans ?_
    have : ‖⟪β, D k⟫_ℂ‖ ≤ ‖k‖ := (norm_inner_le_norm _ _).trans (by
      calc ‖β‖ * ‖D k‖ ≤ 1 * ‖k‖ := by gcongr; exact hDle k
        _ = _ := one_mul _)
    linarith [hφ1 k]
  have hstr := structured R hR0 hR U X M D φ σ' b β τ C hU hX hM hUn hCc
    (fun z hz k => (hC z hz).2.1 k) hC2 hφ1 hσ'n nX nM
    (by have h2 := nU 0 h0b
        rw [dd_zero, xi_zero] at h2
        exact h2) nDU
    (fun h => by rw [hσ', ← kk h]; abel) b
  have hpl0 : 9 / 10 ≤ ‖p‖ := by nlinarith [norm_nonneg p]
  have hσp : ‖p‖ ≤ ‖σ‖ + ‖b‖ := by
    have : p = σ - ⟪β, b⟫_ℂ := by rw [hσ]; ring
    calc ‖p‖ = ‖σ - ⟪β, b⟫_ℂ‖ := by rw [← this]
      _ ≤ ‖σ‖ + ‖⟪β, b⟫_ℂ‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  -- pointwise equation
  have main : ∀ᵐ z ∂(mu R), (z + ((dd z - xi z - z) + p - φ (U (C z b)))) * b z =
      τ * xi z * (σ - σ' (C z b)) * ((R - ‖z‖ : ℝ) : ℂ) := by
    have h3 : (p • b + D b : KK R) =ᵐ[mu R] (X b + (τ * σ) • X β : KK R) := by rw [ke]
    filter_upwards [h3, Lp.coeFn_add (p • b) (D b), Lp.coeFn_smul p b, hstr,
      Lp.coeFn_add (X b) ((τ * σ) • X β), hX b, Lp.coeFn_smul (τ * σ) (X β), hX β, hβ] with
      z a0 a1 a2 a3 a8 a9 a10 a11 a12
    rw [a1, Pi.add_apply, a2, a3, a8, Pi.add_apply,
      a9, a10, Pi.smul_apply, Pi.smul_apply, a11, a12, smul_eq_mul, smul_eq_mul] at a0
    linear_combination a0
  have hφC : ∀ k k' : KK R, ‖φ (U k) - φ (U k')‖ ≤ ‖b‖ * ‖k - k'‖ := by
    intro k k'
    rw [← map_sub, ← map_sub]
    exact (hφ _).trans (by rw [hUn])
  have hσC : ∀ z ∈ ball (0 : ℂ) R, ‖σ' (C z b)‖ ≤ 4 * ‖b‖ := fun z hz =>
    (hσ'n _).trans (by linarith [hC2 z hz b])
  refine finish R hR0 hR b p τ σ (fun z => φ (U (C z b))) (fun z => σ' (C z b)) hτ0 hτ hp1 hbs hbs'
    hpl0 hσ2 hσp ?_ ?_ hσC ?_ main
  · intro z hz w hw
    exact (hφC (C z b) (C w b)).trans
      (mul_le_mul_of_nonneg_left (hClip z hz w hw b) (norm_nonneg b))
  · refine (hφ _).trans ?_
    rw [hUn]
    nlinarith [mul_le_mul_of_nonneg_left (hC2 0 h0b b) (norm_nonneg b)]
  · have h2 : ‖p‖ * ‖p - 1‖ ≤ ‖b‖ ^ 2 + 2 * ‖τ‖ := by
      have : p * (p - 1) = τ * σ - φ b := by linear_combination ee
      rw [← norm_mul, this]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      nlinarith [hφ b, norm_nonneg τ]
    nlinarith [norm_nonneg (p - 1)]

end UM

end PartD1

section PartE1
open Complex MeasureTheory Metric Set
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal
namespace UM

lemma mulOps (R : ℝ) (s : ℂ → ℂ) (hs : Continuous s) (h1 : ∀ z, ‖s z‖ = 1) :
    ∃ T T' : KK R →L[ℂ] KK R, (∀ h, T h =ᵐ[mu R] fun z => s z * h z) ∧ (∀ k, ‖T k‖ = ‖k‖) ∧
      ∀ k, T (T' k) = k := by
  obtain ⟨T, hT⟩ := exists_mulOp R s hs.continuousOn 1 fun z _ => (h1 z).le
  obtain ⟨T', hT'⟩ := exists_mulOp R (fun z => conj (s z))
    (Complex.continuous_conj.comp hs).continuousOn 1 fun z _ => by simp [h1]
  have e : ∀ z, s z * conj (s z) = 1 := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; simp
  refine ⟨T, T', hT, fun k => le_antisymm ?_ ?_, fun k => ?_⟩
  · simpa using norm_mul_le (C := 1) (fun z _ => (h1 z).le) k (T k) (hT k)
  · have : k =ᵐ[mu R] fun z => conj (s z) * T k z := by
      filter_upwards [hT k] with z hz
      rw [hz]; linear_combination (-(k z)) * e z
    simpa using norm_mul_le (C := 1) (fun z _ => by simp [h1]) (T k) k this
  · apply Lp.ext
    filter_upwards [hT (T' k), hT' k] with z a1 a2
    rw [a1, a2]; linear_combination (k z) * e z

theorem no_v (R : ℝ) (hR0 : 0 < R) (hR : R ≤ 1 / 1000000)
    (U X M : KK R →L[ℂ] KK R) (β : KK R) (τ : ℂ)
    (hU : ∀ h, U h =ᵐ[mu R] fun z => xi z * conj (dd z) * h z)
    (hX : ∀ h, X h =ᵐ[mu R] fun z => xi z * h z)
    (hM : ∀ h, M h =ᵐ[mu R] fun z => dd z * h z)
    (hβ : β =ᵐ[mu R] fun z => ((R - ‖z‖ : ℝ) : ℂ))
    (hUn : ∀ k, ‖U k‖ = ‖k‖) (hXn : ∀ k, ‖X k‖ = ‖k‖) (hβn : ‖β‖ ≤ 1)
    (hτ0 : τ ≠ 0) (hτ : ‖τ‖ ≤ R / 1000)
    (u x v : unitary (HH (KK R) →L[ℂ] HH (KK R)))
    (hu : ∀ (c : ℂ) (k : KK R), (u : HH (KK R) →L[ℂ] HH (KK R)) (WithLp.toLp 2 (c, k)) =
      WithLp.toLp 2 (c, U k))
    (hx : ∀ (c : ℂ) (k : KK R), (x : HH (KK R) →L[ℂ] HH (KK R)) (WithLp.toLp 2 (c, k)) =
      WithLp.toLp 2 (c + τ * (c + ⟪β, k⟫_ℂ), X k + (τ * (c + ⟪β, k⟫_ℂ)) • X β))
    (hv : v ^ 2 * u * v⁻¹ = x) : False := by
  obtain ⟨p, b, φ, D, hv1, hp, hn, orth, hφ⟩ := blocks v
  have heq : ∀ h : HH (KK R), (v : HH (KK R) →L[ℂ] HH (KK R)) ((v : HH (KK R) →L[ℂ] HH (KK R))
      ((u : HH (KK R) →L[ℂ] HH (KK R)) h)) =
      (x : HH (KK R) →L[ℂ] HH (KK R))
        ((v : HH (KK R) →L[ℂ] HH (KK R)) h) := by
    intro h
    have h1 : v * v * u = x * v := by
      rw [← hv, inv_mul_cancel_right, sq]
    have := congrArg (fun T : unitary (HH (KK R) →L[ℂ] HH (KK R)) =>
      (T : HH (KK R) →L[ℂ] HH (KK R)) h) h1
    exact this
  have e1 := heq (WithLp.toLp 2 ((1 : ℂ), (0 : KK R)))
  rw [hu, map_zero, hv1, hv1, hx] at e1
  simp only [map_zero, one_mul, add_zero, one_smul] at e1
  have e1' := Prod.ext_iff.1 (congrArg (WithLp.equiv 2 _) e1)
  have e2 : ∀ k : KK R, _ := fun k => heq (WithLp.toLp 2 ((0 : ℂ), k))
  have kk : ∀ k, φ (U k) • b + D (D (U k)) = X (D k) + (τ * (φ k + ⟪β, D k⟫_ℂ)) • X β := by
    intro k
    have := e2 k
    rw [hu, hv1, hv1, hv1, hx] at this
    simp only [zero_mul, zero_add, zero_smul] at this
    exact (Prod.ext_iff.1 (congrArg (WithLp.equiv 2 _) this)).2
  exact no_solution R hR0 hR U X M D φ b β p τ hU hX hM hβ hUn hXn hβn hτ0 hτ hp hn orth hφ
    e1'.1 e1'.2 kk

theorem counterexample (R : ℝ) (hR0 : 0 < R) (hR : R ≤ 1 / 1000000) :
    ∃ u x : unitary (HH (KK R) →L[ℂ] HH (KK R)),
      ∀ v : unitary (HH (KK R) →L[ℂ] HH (KK R)), v ^ 2 * u * v⁻¹ ≠ x := by
  obtain ⟨U, U', hU, hUn, hUU⟩ := mulOps R (fun z => xi z * conj (dd z))
    (cont_xi.mul (Complex.continuous_conj.comp cont_dd)) (fun z => by simp [norm_xi, norm_dd])
  obtain ⟨X, X', hX, hXn, hXX⟩ := mulOps R xi cont_xi norm_xi
  obtain ⟨M, -, hM, -, -⟩ := mulOps R dd cont_dd norm_dd
  have hmem : MemLp (fun z : ℂ => ((R - ‖z‖ : ℝ) : ℂ)) 2 (mu R) := by
    refine MemLp.of_bound (by fun_prop) R ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have := mem_ball_zero_iff.1 hz
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith [norm_nonneg z]
  set β : KK R := hmem.toLp _ with hβdef
  have hβ : β =ᵐ[mu R] fun z => ((R - ‖z‖ : ℝ) : ℂ) := MemLp.coeFn_toLp _
  have hβn : ‖β‖ ≤ 1 := by
    apply norm_le_of_bound hR0.le (by linarith) β zero_le_one
    filter_upwards [hβ, ae_restrict_mem measurableSet_ball] with z h1 hz
    have := mem_ball_zero_iff.1 hz
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith [norm_nonneg z]
  let n : HH (KK R) := WithLp.toLp 2 ((1 : ℂ), β)
  have hnn : ‖n‖ ^ 2 = 1 + ‖β‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp [n]
  obtain ⟨τ, hτ0, hτ, hτ1⟩ := choose_tau (‖n‖ ^ 2) (R / 1000) (by rw [hnn]; nlinarith [sq_nonneg ‖β‖])
    (by positivity)
  obtain ⟨r, hr⟩ := rot_unitary n τ hτ1 (by
    intro h
    rw [h] at hnn
    simp at hnn
    nlinarith [sq_nonneg ‖β‖])
  obtain ⟨u, hu⟩ := diag_unitary U U' hUn hUU
  obtain ⟨y, hy⟩ := diag_unitary X X' hXn hXX
  have hx : ∀ (c : ℂ) (k : KK R), ((y * r : unitary (HH (KK R) →L[ℂ] HH (KK R))) :
      HH (KK R) →L[ℂ] HH (KK R)) (WithLp.toLp 2 (c, k)) =
      WithLp.toLp 2 (c + τ * (c + ⟪β, k⟫_ℂ), X k + (τ * (c + ⟪β, k⟫_ℂ)) • X β) := by
    intro c k
    have h1 : (r : HH (KK R) →L[ℂ] HH (KK R)) (WithLp.toLp 2 (c, k)) =
        WithLp.toLp 2 (c + τ * (c + ⟪β, k⟫_ℂ), k + (τ * (c + ⟪β, k⟫_ℂ)) • β) := by
      rw [hr]
      have : ⟪n, (WithLp.toLp 2 (c, k) : HH (KK R))⟫_ℂ = c + ⟪β, k⟫_ℂ := by
        rw [WithLp.prod_inner_apply]; simp [n]
      rw [this]
      apply (WithLp.equiv 2 _).injective
      apply Prod.ext
      · simp [n]
      · simp [n]
    change (y : HH (KK R) →L[ℂ] HH (KK R)) ((r : HH (KK R) →L[ℂ] HH (KK R)) _) = _
    rw [h1, hy, map_add, map_smul]
  exact ⟨u, y * r, fun v hv => no_v R hR0 hR U X M β τ hU hX hM hβ hUn hXn hβn hτ0 hτ u (y * r) v
    hu hx hv⟩

lemma HH_infdim (R : ℝ) (hR0 : 0 < R) : ¬ FiniteDimensional ℂ (HH (KK R)) := by
  intro h
  apply infdim R hR0
  refine FiniteDimensional.of_injective ((i2 (KK R)) : KK R →ₗ[ℂ] HH (KK R)) ?_
  intro a c hac
  exact (Prod.ext_iff.1 (congrArg (WithLp.equiv 2 _) hac)).2

theorem answer : ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
      ¬ FiniteDimensional ℂ H →
      ∀ u₁ x : unitary (H →L[ℂ] H), ∃ v : unitary (H →L[ℂ] H), v ^ 2 * u₁ * v⁻¹ = x) := by
  intro h
  obtain ⟨u, x, hux⟩ := counterexample (1 / 1000000) (by norm_num) le_rfl
  obtain ⟨v, hv⟩ := h (HH (KK (1 / 1000000))) (HH_infdim _ (by norm_num)) u x
  exact hux v hv

end UM

end PartE1

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_57081.main) := UM.answer
