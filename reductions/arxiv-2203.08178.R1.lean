import OMAStatements.S_arxiv_2203_08178

-- Credit: @dynamicwebpaige

/-!
# Reduction of rectifiability of closed embeddings of the affine line in affine 3-space

Reduction of `OMA.S_arxiv_2203_08178.main` (Drew Lewis, arXiv:2203.08178).

Unconditional algebraic results established here over any field `k`:
* `rectifiable_of_comp_algEquiv`: rectifiability is invariant under precomposition by any
  `k`-algebra automorphism of `k[X₀, X₁, X₂]`.
* `rectifiable_of_linear_coord`: any morphism `φ : k[X₀, X₁, X₂] →ₐ[k] k[t]` having a coordinate
  of degree `1` is rectifiable via a coordinate swap, an affine rescaling, and a triangular shear.

The remaining hypotheses split surjective embeddings over an algebraically closed field of
characteristic zero into:
* `H1`: embeddings having at least one coordinate of degree `2`.
* `H2`: embeddings having no coordinate of degree `1` or `2`.
-/

namespace OMA.R_arxiv_2203_08178_R1

/-- Every closed embedding of the affine line into affine 3-space with a coordinate of degree `2`
is rectifiable. -/
def H1 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (φ : MvPolynomial (Fin 3) k →ₐ[k] Polynomial k),
    Function.Surjective φ →
    (∃ i : Fin 3, (φ (MvPolynomial.X i)).natDegree = 2) →
    OMA.S_arxiv_2203_08178.Rectifiable φ

/-- Every closed embedding of the affine line into affine 3-space with no coordinate of degree `1`
or `2` is rectifiable. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (φ : MvPolynomial (Fin 3) k →ₐ[k] Polynomial k),
    Function.Surjective φ →
    (∀ i : Fin 3, (φ (MvPolynomial.X i)).natDegree ≠ 1 ∧ (φ (MvPolynomial.X i)).natDegree ≠ 2) →
    OMA.S_arxiv_2203_08178.Rectifiable φ

/-- Rectifiability is preserved under precomposition by a polynomial automorphism of `𝔸³`. -/
theorem rectifiable_of_comp_algEquiv {k : Type} [Field k]
    {φ : MvPolynomial (Fin 3) k →ₐ[k] Polynomial k}
    (τ : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k)
    (h : OMA.S_arxiv_2203_08178.Rectifiable (φ.comp τ.toAlgHom)) :
    OMA.S_arxiv_2203_08178.Rectifiable φ := by
  obtain ⟨θ, h0, h1, h2⟩ := h
  refine ⟨θ.trans τ, ?_, ?_, ?_⟩
  · simpa [AlgEquiv.trans_apply, AlgHom.comp_apply] using h0
  · simpa [AlgEquiv.trans_apply, AlgHom.comp_apply] using h1
  · simpa [AlgEquiv.trans_apply, AlgHom.comp_apply] using h2

private lemma poly_eq_linear_of_natDegree_eq_one {k : Type} [Field k]
    {p : Polynomial k} (hp : p.natDegree = 1) :
    p = Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) := by
  ext n
  rcases n with _ | _ | n
  · simp
  · simp
  · have hlt : p.natDegree < n + 2 := by omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]

private lemma coeff_one_ne_zero_of_natDegree_eq_one {k : Type} [Field k]
    {p : Polynomial k} (hp : p.natDegree = 1) : p.coeff 1 ≠ 0 := by
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hp
    exact Nat.zero_ne_one hp
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
  rwa [Polynomial.leadingCoeff, hp] at hlc

private lemma rectifiable_of_X0_eq_X {k : Type} [Field k]
    (φ : MvPolynomial (Fin 3) k →ₐ[k] Polynomial k)
    (h0 : φ (MvPolynomial.X 0) = Polynomial.X) :
    OMA.S_arxiv_2203_08178.Rectifiable φ := by
  let q₁ : MvPolynomial (Fin 3) k :=
    Polynomial.aeval (MvPolynomial.X (0 : Fin 3)) (φ (MvPolynomial.X 1))
  let q₂ : MvPolynomial (Fin 3) k :=
    Polynomial.aeval (MvPolynomial.X (0 : Fin 3)) (φ (MvPolynomial.X 2))
  let fwd : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 - q₁, MvPolynomial.X 2 - q₂]
  let inv : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 + q₁, MvPolynomial.X 2 + q₂]
  have hfwd_0 : fwd (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [fwd]
  have hfwd_1 : fwd (MvPolynomial.X 1) = MvPolynomial.X 1 - q₁ := by simp [fwd]
  have hfwd_2 : fwd (MvPolynomial.X 2) = MvPolynomial.X 2 - q₂ := by simp [fwd]
  have hinv_0 : inv (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [inv]
  have hinv_1 : inv (MvPolynomial.X 1) = MvPolynomial.X 1 + q₁ := by simp [inv]
  have hinv_2 : inv (MvPolynomial.X 2) = MvPolynomial.X 2 + q₂ := by simp [inv]
  have hfwd_q₁ : fwd q₁ = q₁ := by
    dsimp [q₁]
    rw [← Polynomial.aeval_algHom_apply, hfwd_0]
  have hfwd_q₂ : fwd q₂ = q₂ := by
    dsimp [q₂]
    rw [← Polynomial.aeval_algHom_apply, hfwd_0]
  have hinv_q₁ : inv q₁ = q₁ := by
    dsimp [q₁]
    rw [← Polynomial.aeval_algHom_apply, hinv_0]
  have hinv_q₂ : inv q₂ = q₂ := by
    dsimp [q₂]
    rw [← Polynomial.aeval_algHom_apply, hinv_0]
  have hfi : fwd.comp inv = AlgHom.id k (MvPolynomial (Fin 3) k) := by
    apply MvPolynomial.algHom_ext
    intro j
    fin_cases j
    · change fwd (inv (MvPolynomial.X 0)) = MvPolynomial.X 0
      rw [hinv_0, hfwd_0]
    · change fwd (inv (MvPolynomial.X 1)) = MvPolynomial.X 1
      rw [hinv_1, map_add, hfwd_1, hfwd_q₁, sub_add_cancel]
    · change fwd (inv (MvPolynomial.X 2)) = MvPolynomial.X 2
      rw [hinv_2, map_add, hfwd_2, hfwd_q₂, sub_add_cancel]
  have hif : inv.comp fwd = AlgHom.id k (MvPolynomial (Fin 3) k) := by
    apply MvPolynomial.algHom_ext
    intro j
    fin_cases j
    · change inv (fwd (MvPolynomial.X 0)) = MvPolynomial.X 0
      rw [hfwd_0, hinv_0]
    · change inv (fwd (MvPolynomial.X 1)) = MvPolynomial.X 1
      rw [hfwd_1, map_sub, hinv_1, hinv_q₁, add_sub_cancel_right]
    · change inv (fwd (MvPolynomial.X 2)) = MvPolynomial.X 2
      rw [hfwd_2, map_sub, hinv_2, hinv_q₂, add_sub_cancel_right]
  let τ : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k :=
    AlgEquiv.ofAlgHom fwd inv hfi hif
  have hφ_q₁ : φ q₁ = φ (MvPolynomial.X 1) := by
    dsimp [q₁]
    rw [← Polynomial.aeval_algHom_apply, h0, Polynomial.aeval_X_left, AlgHom.id_apply]
  have hφ_q₂ : φ q₂ = φ (MvPolynomial.X 2) := by
    dsimp [q₂]
    rw [← Polynomial.aeval_algHom_apply, h0, Polynomial.aeval_X_left, AlgHom.id_apply]
  refine ⟨τ, ?_, ?_, ?_⟩
  · change φ (fwd (MvPolynomial.X 0)) = Polynomial.X
    rw [hfwd_0, h0]
  · change φ (fwd (MvPolynomial.X 1)) = 0
    rw [hfwd_1, map_sub, hφ_q₁, sub_self]
  · change φ (fwd (MvPolynomial.X 2)) = 0
    rw [hfwd_2, map_sub, hφ_q₂, sub_self]

/-- Any morphism `φ : k[X₀, X₁, X₂] →ₐ[k] k[t]` over a field `k` with a coordinate of degree `1`
is rectifiable. -/
theorem rectifiable_of_linear_coord {k : Type} [Field k]
    (φ : MvPolynomial (Fin 3) k →ₐ[k] Polynomial k)
    (hlin : ∃ i : Fin 3, (φ (MvPolynomial.X i)).natDegree = 1) :
    OMA.S_arxiv_2203_08178.Rectifiable φ := by
  obtain ⟨i, hi⟩ := hlin
  let τ₀ : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k :=
    MvPolynomial.renameEquiv k (Equiv.swap i (0 : Fin 3))
  apply rectifiable_of_comp_algEquiv τ₀
  let φ₀ : MvPolynomial (Fin 3) k →ₐ[k] Polynomial k := φ.comp τ₀.toAlgHom
  have hdeg0 : (φ₀ (MvPolynomial.X 0)).natDegree = 1 := by
    simpa [φ₀, τ₀] using hi
  set a : k := (φ₀ (MvPolynomial.X 0)).coeff 1
  set b : k := (φ₀ (MvPolynomial.X 0)).coeff 0
  have ha : a ≠ 0 := coeff_one_ne_zero_of_natDegree_eq_one hdeg0
  have hp0 : φ₀ (MvPolynomial.X 0) = Polynomial.C a * Polynomial.X + Polynomial.C b :=
    poly_eq_linear_of_natDegree_eq_one hdeg0
  let fwd : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k :=
    MvPolynomial.aeval ![MvPolynomial.C a⁻¹ * (MvPolynomial.X 0 - MvPolynomial.C b),
      MvPolynomial.X 1, MvPolynomial.X 2]
  let inv : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k :=
    MvPolynomial.aeval ![MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b,
      MvPolynomial.X 1, MvPolynomial.X 2]
  have hfwd_0 : fwd (MvPolynomial.X 0) = MvPolynomial.C a⁻¹ * (MvPolynomial.X 0 - MvPolynomial.C b) := by
    simp [fwd]
  have hfwd_1 : fwd (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [fwd]
  have hfwd_2 : fwd (MvPolynomial.X 2) = MvPolynomial.X 2 := by simp [fwd]
  have hinv_0 : inv (MvPolynomial.X 0) = MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b := by
    simp [inv]
  have hinv_1 : inv (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [inv]
  have hinv_2 : inv (MvPolynomial.X 2) = MvPolynomial.X 2 := by simp [inv]
  have hfwd_C : ∀ r : k, fwd (MvPolynomial.C r) = MvPolynomial.C r := fun r => by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  have hinv_C : ∀ r : k, inv (MvPolynomial.C r) = MvPolynomial.C r := fun r => by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  have hfi : fwd.comp inv = AlgHom.id k (MvPolynomial (Fin 3) k) := by
    apply MvPolynomial.algHom_ext
    intro j
    fin_cases j
    · change fwd (inv (MvPolynomial.X 0)) = MvPolynomial.X 0
      rw [hinv_0, map_add, map_mul, hfwd_C, hfwd_C, hfwd_0,
        ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul, sub_add_cancel]
    · change fwd (inv (MvPolynomial.X 1)) = MvPolynomial.X 1
      rw [hinv_1, hfwd_1]
    · change fwd (inv (MvPolynomial.X 2)) = MvPolynomial.X 2
      rw [hinv_2, hfwd_2]
  have hif : inv.comp fwd = AlgHom.id k (MvPolynomial (Fin 3) k) := by
    apply MvPolynomial.algHom_ext
    intro j
    fin_cases j
    · change inv (fwd (MvPolynomial.X 0)) = MvPolynomial.X 0
      rw [hfwd_0, map_mul, map_sub, hinv_C, hinv_C, hinv_0,
        add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
    · change inv (fwd (MvPolynomial.X 1)) = MvPolynomial.X 1
      rw [hfwd_1, hinv_1]
    · change inv (fwd (MvPolynomial.X 2)) = MvPolynomial.X 2
      rw [hfwd_2, hinv_2]
  let τ₁ : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k :=
    AlgEquiv.ofAlgHom fwd inv hfi hif
  apply rectifiable_of_comp_algEquiv τ₁
  apply rectifiable_of_X0_eq_X
  have hφ₀_C : ∀ r : k, φ₀ (MvPolynomial.C r) = Polynomial.C r := fun r => by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Polynomial.algebraMap_eq]
  change φ₀ (fwd (MvPolynomial.X 0)) = Polynomial.X
  rw [hfwd_0, map_mul, map_sub, hφ₀_C, hφ₀_C, hp0,
    add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2203_08178.main := by
  intro h1 h2 k _ _ _ φ hφ
  by_cases hdeg1 : ∃ i : Fin 3, (φ (MvPolynomial.X i)).natDegree = 1
  · exact rectifiable_of_linear_coord φ hdeg1
  · by_cases hdeg2 : ∃ i : Fin 3, (φ (MvPolynomial.X i)).natDegree = 2
    · exact h1 k φ hφ hdeg2
    · refine h2 k φ hφ (fun i => ⟨?_, ?_⟩)
      · intro hi
        exact hdeg1 ⟨i, hi⟩
      · intro hi
        exact hdeg2 ⟨i, hi⟩

end OMA.R_arxiv_2203_08178_R1
