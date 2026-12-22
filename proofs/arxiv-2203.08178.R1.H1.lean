import OMAReductions.R_arxiv_2203_08178_R1

-- Credit: @dynamicwebpaige

/-!
# Rectifiability of quadratic-coordinate closed embeddings of the affine line in affine 3-space

Proof of `OMA.R_arxiv_2203_08178_R1.H1`.

Given a surjective `k`-algebra homomorphism `φ : k[X₀, X₁, X₂] →ₐ[k] k[t]` over an algebraically
closed field `k` of characteristic zero with a coordinate of degree `2`:
1. Swap that coordinate to `X₀`, so `φ₀ (X₀) = a * t² + b * t + c` with `a ≠ 0`.
2. Complete the square via the translation automorphism `ψ : t ↦ t - d` of `k[t]` where
   `d = b / (2 * a)`, and normalize `X₀` by an affine automorphism `τ₁` of `k[X₀, X₁, X₂]` so that
   `φ₁ (X₀) = t²`.
3. Decompose every polynomial `p ∈ k[t]` uniquely as `p = (evenPart p)(t²) + t * (oddPart p)(t²)`.
   Shear `X₁` and `X₂` by `evenPart (φ₁ (X₁))` and `evenPart (φ₁ (X₂))` evaluated at `X₀` via `τ₂`,
   obtaining `φ₂` with `φ₂ (X₀) = t²`, `φ₂ (X₁) = t * g₁(t²)`, and `φ₂ (X₂) = t * g₂(t²)`.
4. Let `g = gcd g₁ g₂`. By induction on `k[X₀, X₁, X₂]`, `g ∣ oddPart (φ₂ P)` for every `P`.
   Surjectivity of `φ₂` yields `P` with `φ₂ P = t`, so `g ∣ oddPart t = 1`; hence `g` is a unit
   and Bézout produces `u, v ∈ k[t]` with `u * g₁ + v * g₂ = 1`.
5. Apply the `SL₂(k[X₀])` automorphism `τ₃` sending `(X₁, X₂) ↦ (u(X₀) X₁ + v(X₀) X₂,
   -g₂(X₀) X₁ + g₁(X₀) X₂)`, yielding `φ₂ (τ₃ (X₁)) = t`.
6. Pulling back through `ψ.symm`, the composed embedding sends `X₁` to `t + d`, which has degree
   `1`; `rectifiable_of_linear_coord` and `rectifiable_of_comp_algEquiv` finish the proof.
-/

open OMA.R_arxiv_2203_08178_R1

private lemma poly_eq_quadratic_of_natDegree_eq_two {k : Type} [Field k]
    {p : Polynomial k} (hp : p.natDegree = 2) :
    p = Polynomial.C (p.coeff 2) * Polynomial.X ^ 2 +
        Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) := by
  ext n
  rcases n with _ | _ | _ | n
  · simp
  · simp
  · simp
  · have hlt : p.natDegree < n + 3 := by omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]

private lemma coeff_two_ne_zero_of_natDegree_eq_two {k : Type} [Field k]
    {p : Polynomial k} (hp : p.natDegree = 2) : p.coeff 2 ≠ 0 := by
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hp
    omega
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
  rwa [Polynomial.leadingCoeff, hp] at hlc

private noncomputable def polyTranslateEquiv {k : Type} [Field k] (d : k) :
    Polynomial k ≃ₐ[k] Polynomial k :=
  AlgEquiv.ofAlgHom
    (Polynomial.aeval (Polynomial.X - Polynomial.C d))
    (Polynomial.aeval (Polynomial.X + Polynomial.C d))
    (by
      apply Polynomial.algHom_ext
      simp)
    (by
      apply Polynomial.algHom_ext
      simp)

private noncomputable def affineX0Equiv {k : Type} [Field k] (a : k) (ha : a ≠ 0) (e : k) :
    MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k := by
  let fwd : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k :=
    MvPolynomial.aeval ![MvPolynomial.C a⁻¹ * (MvPolynomial.X 0 - MvPolynomial.C e),
      MvPolynomial.X 1, MvPolynomial.X 2]
  let inv : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k :=
    MvPolynomial.aeval ![MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C e,
      MvPolynomial.X 1, MvPolynomial.X 2]
  have hfwd_0 : fwd (MvPolynomial.X 0) = MvPolynomial.C a⁻¹ * (MvPolynomial.X 0 - MvPolynomial.C e) := by
    simp [fwd]
  have hfwd_1 : fwd (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [fwd]
  have hfwd_2 : fwd (MvPolynomial.X 2) = MvPolynomial.X 2 := by simp [fwd]
  have hinv_0 : inv (MvPolynomial.X 0) = MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C e := by
    simp [inv]
  have hinv_1 : inv (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [inv]
  have hinv_2 : inv (MvPolynomial.X 2) = MvPolynomial.X 2 := by simp [inv]
  have hfwd_C : ∀ r : k, fwd (MvPolynomial.C r) = MvPolynomial.C r := fun r => by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  have hinv_C : ∀ r : k, inv (MvPolynomial.C r) = MvPolynomial.C r := fun r => by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  refine AlgEquiv.ofAlgHom fwd inv ?_ ?_
  · apply MvPolynomial.algHom_ext
    intro j
    fin_cases j
    · change fwd (inv (MvPolynomial.X 0)) = MvPolynomial.X 0
      rw [hinv_0, map_add, map_mul, hfwd_C, hfwd_C, hfwd_0,
        ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul, sub_add_cancel]
    · change fwd (inv (MvPolynomial.X 1)) = MvPolynomial.X 1
      rw [hinv_1, hfwd_1]
    · change fwd (inv (MvPolynomial.X 2)) = MvPolynomial.X 2
      rw [hinv_2, hfwd_2]
  · apply MvPolynomial.algHom_ext
    intro j
    fin_cases j
    · change inv (fwd (MvPolynomial.X 0)) = MvPolynomial.X 0
      rw [hfwd_0, map_mul, map_sub, hinv_C, hinv_C, hinv_0,
        add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
    · change inv (fwd (MvPolynomial.X 1)) = MvPolynomial.X 1
      rw [hfwd_1, hinv_1]
    · change inv (fwd (MvPolynomial.X 2)) = MvPolynomial.X 2
      rw [hfwd_2, hinv_2]

private lemma affineX0Equiv_X0 {k : Type} [Field k] (a : k) (ha : a ≠ 0) (e : k) :
    affineX0Equiv a ha e (MvPolynomial.X 0) =
      MvPolynomial.C a⁻¹ * (MvPolynomial.X 0 - MvPolynomial.C e) := by
  simp [affineX0Equiv]

private noncomputable def shearX0Equiv {k : Type} [Field k] (e₁ e₂ : Polynomial k) :
    MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k := by
  let E₁ : MvPolynomial (Fin 3) k := Polynomial.aeval (MvPolynomial.X (0 : Fin 3)) e₁
  let E₂ : MvPolynomial (Fin 3) k := Polynomial.aeval (MvPolynomial.X (0 : Fin 3)) e₂
  let fwd : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 - E₁, MvPolynomial.X 2 - E₂]
  let inv : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 + E₁, MvPolynomial.X 2 + E₂]
  have hfwd_0 : fwd (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [fwd]
  have hfwd_1 : fwd (MvPolynomial.X 1) = MvPolynomial.X 1 - E₁ := by simp [fwd]
  have hfwd_2 : fwd (MvPolynomial.X 2) = MvPolynomial.X 2 - E₂ := by simp [fwd]
  have hinv_0 : inv (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [inv]
  have hinv_1 : inv (MvPolynomial.X 1) = MvPolynomial.X 1 + E₁ := by simp [inv]
  have hinv_2 : inv (MvPolynomial.X 2) = MvPolynomial.X 2 + E₂ := by simp [inv]
  have hfwd_E₁ : fwd E₁ = E₁ := by dsimp [E₁]; rw [← Polynomial.aeval_algHom_apply, hfwd_0]
  have hfwd_E₂ : fwd E₂ = E₂ := by dsimp [E₂]; rw [← Polynomial.aeval_algHom_apply, hfwd_0]
  have hinv_E₁ : inv E₁ = E₁ := by dsimp [E₁]; rw [← Polynomial.aeval_algHom_apply, hinv_0]
  have hinv_E₂ : inv E₂ = E₂ := by dsimp [E₂]; rw [← Polynomial.aeval_algHom_apply, hinv_0]
  refine AlgEquiv.ofAlgHom fwd inv ?_ ?_
  · apply MvPolynomial.algHom_ext
    intro j
    fin_cases j
    · change fwd (inv (MvPolynomial.X 0)) = MvPolynomial.X 0
      rw [hinv_0, hfwd_0]
    · change fwd (inv (MvPolynomial.X 1)) = MvPolynomial.X 1
      rw [hinv_1, map_add, hfwd_1, hfwd_E₁, sub_add_cancel]
    · change fwd (inv (MvPolynomial.X 2)) = MvPolynomial.X 2
      rw [hinv_2, map_add, hfwd_2, hfwd_E₂, sub_add_cancel]
  · apply MvPolynomial.algHom_ext
    intro j
    fin_cases j
    · change inv (fwd (MvPolynomial.X 0)) = MvPolynomial.X 0
      rw [hfwd_0, hinv_0]
    · change inv (fwd (MvPolynomial.X 1)) = MvPolynomial.X 1
      rw [hfwd_1, map_sub, hinv_1, hinv_E₁, add_sub_cancel_right]
    · change inv (fwd (MvPolynomial.X 2)) = MvPolynomial.X 2
      rw [hfwd_2, map_sub, hinv_2, hinv_E₂, add_sub_cancel_right]

private lemma shearX0Equiv_X0 {k : Type} [Field k] (e₁ e₂ : Polynomial k) :
    shearX0Equiv e₁ e₂ (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  simp [shearX0Equiv]

private lemma shearX0Equiv_X1 {k : Type} [Field k] (e₁ e₂ : Polynomial k) :
    shearX0Equiv e₁ e₂ (MvPolynomial.X 1) =
      MvPolynomial.X 1 - Polynomial.aeval (MvPolynomial.X (0 : Fin 3)) e₁ := by
  simp [shearX0Equiv]

private lemma shearX0Equiv_X2 {k : Type} [Field k] (e₁ e₂ : Polynomial k) :
    shearX0Equiv e₁ e₂ (MvPolynomial.X 2) =
      MvPolynomial.X 2 - Polynomial.aeval (MvPolynomial.X (0 : Fin 3)) e₂ := by
  simp [shearX0Equiv]

private noncomputable def sl2X0Equiv {k : Type} [Field k]
    (u v g₁ g₂ : Polynomial k) (huv : u * g₁ + v * g₂ = 1) :
    MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k := by
  let U : MvPolynomial (Fin 3) k := Polynomial.aeval (MvPolynomial.X (0 : Fin 3)) u
  let V : MvPolynomial (Fin 3) k := Polynomial.aeval (MvPolynomial.X (0 : Fin 3)) v
  let G₁ : MvPolynomial (Fin 3) k := Polynomial.aeval (MvPolynomial.X (0 : Fin 3)) g₁
  let G₂ : MvPolynomial (Fin 3) k := Polynomial.aeval (MvPolynomial.X (0 : Fin 3)) g₂
  have hUV : U * G₁ + V * G₂ = 1 := by
    dsimp [U, V, G₁, G₂]
    rw [← map_mul, ← map_mul, ← map_add, huv, map_one]
  let fwd : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k :=
    MvPolynomial.aeval ![MvPolynomial.X 0,
      U * MvPolynomial.X 1 + V * MvPolynomial.X 2,
      -G₂ * MvPolynomial.X 1 + G₁ * MvPolynomial.X 2]
  let inv : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k :=
    MvPolynomial.aeval ![MvPolynomial.X 0,
      G₁ * MvPolynomial.X 1 - V * MvPolynomial.X 2,
      G₂ * MvPolynomial.X 1 + U * MvPolynomial.X 2]
  have hfwd_0 : fwd (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [fwd]
  have hfwd_1 : fwd (MvPolynomial.X 1) = U * MvPolynomial.X 1 + V * MvPolynomial.X 2 := by
    simp [fwd]
  have hfwd_2 : fwd (MvPolynomial.X 2) = -G₂ * MvPolynomial.X 1 + G₁ * MvPolynomial.X 2 := by
    simp [fwd]
  have hinv_0 : inv (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [inv]
  have hinv_1 : inv (MvPolynomial.X 1) = G₁ * MvPolynomial.X 1 - V * MvPolynomial.X 2 := by
    simp [inv]
  have hinv_2 : inv (MvPolynomial.X 2) = G₂ * MvPolynomial.X 1 + U * MvPolynomial.X 2 := by
    simp [inv]
  have hfwd_U : fwd U = U := by dsimp [U]; rw [← Polynomial.aeval_algHom_apply, hfwd_0]
  have hfwd_V : fwd V = V := by dsimp [V]; rw [← Polynomial.aeval_algHom_apply, hfwd_0]
  have hfwd_G₁ : fwd G₁ = G₁ := by dsimp [G₁]; rw [← Polynomial.aeval_algHom_apply, hfwd_0]
  have hfwd_G₂ : fwd G₂ = G₂ := by dsimp [G₂]; rw [← Polynomial.aeval_algHom_apply, hfwd_0]
  have hinv_U : inv U = U := by dsimp [U]; rw [← Polynomial.aeval_algHom_apply, hinv_0]
  have hinv_V : inv V = V := by dsimp [V]; rw [← Polynomial.aeval_algHom_apply, hinv_0]
  have hinv_G₁ : inv G₁ = G₁ := by dsimp [G₁]; rw [← Polynomial.aeval_algHom_apply, hinv_0]
  have hinv_G₂ : inv G₂ = G₂ := by dsimp [G₂]; rw [← Polynomial.aeval_algHom_apply, hinv_0]
  refine AlgEquiv.ofAlgHom fwd inv ?_ ?_
  · apply MvPolynomial.algHom_ext
    intro j
    fin_cases j
    · change fwd (inv (MvPolynomial.X 0)) = MvPolynomial.X 0
      rw [hinv_0, hfwd_0]
    · change fwd (inv (MvPolynomial.X 1)) = MvPolynomial.X 1
      rw [hinv_1, map_sub, map_mul, map_mul, hfwd_G₁, hfwd_V, hfwd_1, hfwd_2]
      calc
        G₁ * (U * MvPolynomial.X 1 + V * MvPolynomial.X 2) -
            V * (-G₂ * MvPolynomial.X 1 + G₁ * MvPolynomial.X 2)
            = (U * G₁ + V * G₂) * MvPolynomial.X 1 := by ring
        _ = MvPolynomial.X 1 := by rw [hUV, one_mul]
    · change fwd (inv (MvPolynomial.X 2)) = MvPolynomial.X 2
      rw [hinv_2, map_add, map_mul, map_mul, hfwd_G₂, hfwd_U, hfwd_1, hfwd_2]
      calc
        G₂ * (U * MvPolynomial.X 1 + V * MvPolynomial.X 2) +
            U * (-G₂ * MvPolynomial.X 1 + G₁ * MvPolynomial.X 2)
            = (U * G₁ + V * G₂) * MvPolynomial.X 2 := by ring
        _ = MvPolynomial.X 2 := by rw [hUV, one_mul]
  · apply MvPolynomial.algHom_ext
    intro j
    fin_cases j
    · change inv (fwd (MvPolynomial.X 0)) = MvPolynomial.X 0
      rw [hfwd_0, hinv_0]
    · change inv (fwd (MvPolynomial.X 1)) = MvPolynomial.X 1
      rw [hfwd_1, map_add, map_mul, map_mul, hinv_U, hinv_V, hinv_1, hinv_2]
      calc
        U * (G₁ * MvPolynomial.X 1 - V * MvPolynomial.X 2) +
            V * (G₂ * MvPolynomial.X 1 + U * MvPolynomial.X 2)
            = (U * G₁ + V * G₂) * MvPolynomial.X 1 := by ring
        _ = MvPolynomial.X 1 := by rw [hUV, one_mul]
    · change inv (fwd (MvPolynomial.X 2)) = MvPolynomial.X 2
      rw [hfwd_2, map_add, map_mul, map_mul, map_neg, hinv_G₂, hinv_G₁, hinv_1, hinv_2]
      calc
        -G₂ * (G₁ * MvPolynomial.X 1 - V * MvPolynomial.X 2) +
            G₁ * (G₂ * MvPolynomial.X 1 + U * MvPolynomial.X 2)
            = (U * G₁ + V * G₂) * MvPolynomial.X 2 := by ring
        _ = MvPolynomial.X 2 := by rw [hUV, one_mul]

private lemma sl2X0Equiv_X1 {k : Type} [Field k]
    (u v g₁ g₂ : Polynomial k) (huv : u * g₁ + v * g₂ = 1) :
    sl2X0Equiv u v g₁ g₂ huv (MvPolynomial.X 1) =
      Polynomial.aeval (MvPolynomial.X (0 : Fin 3)) u * MvPolynomial.X 1 +
      Polynomial.aeval (MvPolynomial.X (0 : Fin 3)) v * MvPolynomial.X 2 := by
  simp [sl2X0Equiv]

private noncomputable def evenPart {k : Type} [Field k] (p : Polynomial k) : Polynomial k :=
  ∑ j ∈ Finset.range (p.natDegree / 2 + 1), Polynomial.C (p.coeff (2 * j)) * Polynomial.X ^ j

private noncomputable def oddPart {k : Type} [Field k] (p : Polynomial k) : Polynomial k :=
  ∑ j ∈ Finset.range ((p.natDegree + 1) / 2),
    Polynomial.C (p.coeff (2 * j + 1)) * Polynomial.X ^ j

private lemma coeff_evenPart {k : Type} [Field k] (p : Polynomial k) (n : ℕ) :
    (evenPart p).coeff n = p.coeff (2 * n) := by
  unfold evenPart
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hn
  · rfl
  · rw [Finset.mem_range] at hn
    have hlt : p.natDegree < 2 * n := by omega
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt hlt).symm

private lemma coeff_oddPart {k : Type} [Field k] (p : Polynomial k) (n : ℕ) :
    (oddPart p).coeff n = p.coeff (2 * n + 1) := by
  unfold oddPart
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hn
  · rfl
  · rw [Finset.mem_range] at hn
    have hlt : p.natDegree < 2 * n + 1 := by omega
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt hlt).symm

private lemma coeff_comp_X_sq_even {k : Type} [Field k] (p : Polynomial k) (m : ℕ) :
    (p.comp (Polynomial.X ^ 2)).coeff (2 * m) = p.coeff m := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X_pow]
    by_cases h : m = n
    · subst h; simp
    · have h2 : 2 * m ≠ 2 * n := by omega
      simp [h, h2]

private lemma coeff_comp_X_sq_odd {k : Type} [Field k] (p : Polynomial k) (m : ℕ) :
    (p.comp (Polynomial.X ^ 2)).coeff (2 * m + 1) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, hp, hq, add_zero]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, Polynomial.coeff_C_mul_X_pow]
    have hne : 2 * m + 1 ≠ 2 * n := by omega
    simp [hne]

private lemma eq_evenPart_add_X_mul_oddPart {k : Type} [Field k] (p : Polynomial k) :
    p = (evenPart p).comp (Polynomial.X ^ 2) +
        Polynomial.X * (oddPart p).comp (Polynomial.X ^ 2) := by
  ext n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [Polynomial.coeff_add, coeff_comp_X_sq_even, coeff_evenPart]
    rcases m with _ | m
    · simp
    · have hidx : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [hidx, Polynomial.coeff_X_mul, coeff_comp_X_sq_odd, add_zero]
  · rw [Polynomial.coeff_add, coeff_comp_X_sq_odd, zero_add, Polynomial.coeff_X_mul,
      coeff_comp_X_sq_even, coeff_oddPart]

private lemma oddPart_C {k : Type} [Field k] (c : k) :
    oddPart (Polynomial.C c) = 0 := by
  ext n
  rw [coeff_oddPart, Polynomial.coeff_zero, Polynomial.coeff_C, if_neg (by omega)]

private lemma oddPart_X {k : Type} [Field k] :
    oddPart (Polynomial.X : Polynomial k) = 1 := by
  ext n
  rw [coeff_oddPart, Polynomial.coeff_X, Polynomial.coeff_one]
  rcases n with _ | n
  · simp
  · rw [if_neg (by omega), if_neg (by omega)]

private lemma oddPart_add {k : Type} [Field k] (p q : Polynomial k) :
    oddPart (p + q) = oddPart p + oddPart q := by
  ext n
  simp [coeff_oddPart]

private lemma oddPart_comp_X_sq {k : Type} [Field k] (p : Polynomial k) :
    oddPart (p.comp (Polynomial.X ^ 2)) = 0 := by
  ext n
  rw [coeff_oddPart, coeff_comp_X_sq_odd, Polynomial.coeff_zero]

private lemma oddPart_X_mul_comp_X_sq {k : Type} [Field k] (p : Polynomial k) :
    oddPart (Polynomial.X * p.comp (Polynomial.X ^ 2)) = p := by
  ext n
  rw [coeff_oddPart, Polynomial.coeff_X_mul, coeff_comp_X_sq_even]

private lemma oddPart_mul {k : Type} [Field k] (p q : Polynomial k) :
    oddPart (p * q) = evenPart p * oddPart q + evenPart q * oddPart p := by
  have hp := eq_evenPart_add_X_mul_oddPart p
  have hq := eq_evenPart_add_X_mul_oddPart q
  have hmul :
      p * q = (evenPart p * evenPart q + Polynomial.X * (oddPart p * oddPart q)).comp
                (Polynomial.X ^ 2) +
              Polynomial.X * (evenPart p * oddPart q + evenPart q * oddPart p).comp
                (Polynomial.X ^ 2) := by
    conv_lhs => rw [hp, hq]
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.X_comp]
    ring
  rw [hmul, oddPart_add, oddPart_comp_X_sq, oddPart_X_mul_comp_X_sq, zero_add]

private lemma aeval_eq_comp {k : Type} [Field k] (p q : Polynomial k) :
    Polynomial.aeval q p = p.comp q := by
  rw [Polynomial.aeval_def, Polynomial.comp]
  rfl

private lemma exists_algEquiv_image_X_of_X0_eq_X_sq {k : Type} [Field k] [DecidableEq k]
    (φ₁ : MvPolynomial (Fin 3) k →ₐ[k] Polynomial k)
    (hφ₁ : Function.Surjective φ₁)
    (hφ₁_0 : φ₁ (MvPolynomial.X 0) = Polynomial.X ^ 2) :
    ∃ τ : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k,
      φ₁ (τ (MvPolynomial.X 1)) = Polynomial.X := by
  let e₁ : Polynomial k := evenPart (φ₁ (MvPolynomial.X 1))
  let g₁ : Polynomial k := oddPart (φ₁ (MvPolynomial.X 1))
  let e₂ : Polynomial k := evenPart (φ₁ (MvPolynomial.X 2))
  let g₂ : Polynomial k := oddPart (φ₁ (MvPolynomial.X 2))
  let τ₂ : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k := shearX0Equiv e₁ e₂
  let φ₂ : MvPolynomial (Fin 3) k →ₐ[k] Polynomial k := φ₁.comp τ₂.toAlgHom
  have hφ₂ : Function.Surjective φ₂ := hφ₁.comp τ₂.surjective
  have hφ₂_0 : φ₂ (MvPolynomial.X 0) = Polynomial.X ^ 2 := by
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, shearX0Equiv_X0, hφ₁_0]
  have hφ₁_aeval : ∀ p : Polynomial k,
      φ₁ (Polynomial.aeval (MvPolynomial.X (0 : Fin 3)) p) = p.comp (Polynomial.X ^ 2) := by
    intro p
    rw [← Polynomial.aeval_algHom_apply, hφ₁_0, aeval_eq_comp]
  have hφ₂_aeval : ∀ p : Polynomial k,
      φ₂ (Polynomial.aeval (MvPolynomial.X (0 : Fin 3)) p) = p.comp (Polynomial.X ^ 2) := by
    intro p
    rw [← Polynomial.aeval_algHom_apply, hφ₂_0, aeval_eq_comp]
  have hφ₂_1 : φ₂ (MvPolynomial.X 1) = Polynomial.X * g₁.comp (Polynomial.X ^ 2) := by
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, shearX0Equiv_X1, map_sub, hφ₁_aeval]
    exact (congrArg (fun p => p - e₁.comp (Polynomial.X ^ 2))
      (eq_evenPart_add_X_mul_oddPart (φ₁ (MvPolynomial.X 1)))).trans (add_sub_cancel_left _ _)
  have hφ₂_2 : φ₂ (MvPolynomial.X 2) = Polynomial.X * g₂.comp (Polynomial.X ^ 2) := by
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, shearX0Equiv_X2, map_sub, hφ₁_aeval]
    exact (congrArg (fun p => p - e₂.comp (Polynomial.X ^ 2))
      (eq_evenPart_add_X_mul_oddPart (φ₁ (MvPolynomial.X 2)))).trans (add_sub_cancel_left _ _)
  let g : Polynomial k := EuclideanDomain.gcd g₁ g₂
  have hg_dvd_coord : ∀ j : Fin 3, g ∣ oddPart (φ₂ (MvPolynomial.X j)) := by
    intro j
    fin_cases j
    · change g ∣ oddPart (φ₂ (MvPolynomial.X 0))
      rw [hφ₂_0]
      have hsq :
          (Polynomial.X : Polynomial k) ^ 2 =
            (Polynomial.X : Polynomial k).comp (Polynomial.X ^ 2) := by
        simp
      rw [hsq, oddPart_comp_X_sq]
      exact dvd_zero g
    · change g ∣ oddPart (φ₂ (MvPolynomial.X 1))
      rw [hφ₂_1, oddPart_X_mul_comp_X_sq]
      exact EuclideanDomain.gcd_dvd_left g₁ g₂
    · change g ∣ oddPart (φ₂ (MvPolynomial.X 2))
      rw [hφ₂_2, oddPart_X_mul_comp_X_sq]
      exact EuclideanDomain.gcd_dvd_right g₁ g₂
  have hg_dvd_all : ∀ P : MvPolynomial (Fin 3) k, g ∣ oddPart (φ₂ P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C r =>
      have hC : φ₂ (MvPolynomial.C r) = Polynomial.C r := by
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Polynomial.algebraMap_eq]
      rw [hC, oddPart_C]
      exact dvd_zero g
    | add P Q hP hQ =>
      rw [map_add, oddPart_add]
      exact dvd_add hP hQ
    | mul_X P j hP =>
      rw [map_mul, oddPart_mul]
      exact dvd_add (dvd_mul_of_dvd_right (hg_dvd_coord j) _) (dvd_mul_of_dvd_right hP _)
  obtain ⟨P, hP⟩ := hφ₂ Polynomial.X
  have hg_dvd_one : g ∣ 1 := by
    have h := hg_dvd_all P
    rwa [hP, oddPart_X] at h
  obtain ⟨gu, hgu⟩ := isUnit_of_dvd_one hg_dvd_one
  let u : Polynomial k := (↑gu⁻¹ : Polynomial k) * EuclideanDomain.gcdA g₁ g₂
  let v : Polynomial k := (↑gu⁻¹ : Polynomial k) * EuclideanDomain.gcdB g₁ g₂
  have huv : u * g₁ + v * g₂ = 1 := by
    have hbez : g = g₁ * EuclideanDomain.gcdA g₁ g₂ + g₂ * EuclideanDomain.gcdB g₁ g₂ :=
      EuclideanDomain.gcd_eq_gcd_ab g₁ g₂
    calc
      u * g₁ + v * g₂
          = (↑gu⁻¹ : Polynomial k) *
              (g₁ * EuclideanDomain.gcdA g₁ g₂ + g₂ * EuclideanDomain.gcdB g₁ g₂) := by
            dsimp [u, v]; ring
      _ = (↑gu⁻¹ : Polynomial k) * g := by rw [← hbez]
      _ = (↑gu⁻¹ : Polynomial k) * (gu : Polynomial k) := by rw [← hgu]
      _ = 1 := Units.inv_mul gu
  let τ₃ : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k := sl2X0Equiv u v g₁ g₂ huv
  refine ⟨τ₃.trans τ₂, ?_⟩
  rw [AlgEquiv.trans_apply]
  change φ₂ (τ₃ (MvPolynomial.X 1)) = Polynomial.X
  rw [sl2X0Equiv_X1, map_add, map_mul φ₂, map_mul φ₂, hφ₂_aeval, hφ₂_aeval, hφ₂_1, hφ₂_2]
  calc
    u.comp (Polynomial.X ^ 2) * (Polynomial.X * g₁.comp (Polynomial.X ^ 2)) +
        v.comp (Polynomial.X ^ 2) * (Polynomial.X * g₂.comp (Polynomial.X ^ 2))
        = Polynomial.X * (u * g₁ + v * g₂).comp (Polynomial.X ^ 2) := by
          simp only [Polynomial.add_comp, Polynomial.mul_comp]
          ring
    _ = Polynomial.X * (1 : Polynomial k).comp (Polynomial.X ^ 2) := by rw [huv]
    _ = Polynomial.X := by simp

theorem OMA.solution : OMA.R_arxiv_2203_08178_R1.H1 := by
  intro k _ _ _ φ hφ hdeg2
  classical
  obtain ⟨i, hi⟩ := hdeg2
  let τ₀ : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k :=
    MvPolynomial.renameEquiv k (Equiv.swap i (0 : Fin 3))
  apply rectifiable_of_comp_algEquiv τ₀
  let φ₀ : MvPolynomial (Fin 3) k →ₐ[k] Polynomial k := φ.comp τ₀.toAlgHom
  have hφ₀ : Function.Surjective φ₀ := hφ.comp τ₀.surjective
  have hdeg0 : (φ₀ (MvPolynomial.X 0)).natDegree = 2 := by
    simpa [φ₀, τ₀] using hi
  set a : k := (φ₀ (MvPolynomial.X 0)).coeff 2
  set b : k := (φ₀ (MvPolynomial.X 0)).coeff 1
  set c : k := (φ₀ (MvPolynomial.X 0)).coeff 0
  have ha : a ≠ 0 := coeff_two_ne_zero_of_natDegree_eq_two hdeg0
  have hp0 :
      φ₀ (MvPolynomial.X 0) =
        Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c :=
    poly_eq_quadratic_of_natDegree_eq_two hdeg0
  let d : k := b / (2 * a)
  let e : k := c - a * d ^ 2
  have h2a : (2 : k) * a ≠ 0 := mul_ne_zero two_ne_zero ha
  have hbd : b = 2 * a * d := by
    dsimp [d]
    field_simp [h2a]
  let ψ : Polynomial k ≃ₐ[k] Polynomial k := polyTranslateEquiv d
  let φ' : MvPolynomial (Fin 3) k →ₐ[k] Polynomial k := ψ.toAlgHom.comp φ₀
  have hφ' : Function.Surjective φ' := ψ.surjective.comp hφ₀
  have hφ'_0 : φ' (MvPolynomial.X 0) = Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C e := by
    change ψ (φ₀ (MvPolynomial.X 0)) = Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C e
    rw [hp0]
    simp only [ψ, polyTranslateEquiv, AlgEquiv.ofAlgHom_apply, map_add, map_mul, map_pow,
      Polynomial.aeval_C, Polynomial.algebraMap_eq, Polynomial.aeval_X]
    dsimp [e]
    rw [hbd]
    simp only [map_sub, map_mul, map_pow, map_ofNat]
    ring
  let τ₁ : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k := affineX0Equiv a ha e
  let φ₁ : MvPolynomial (Fin 3) k →ₐ[k] Polynomial k := φ'.comp τ₁.toAlgHom
  have hφ₁ : Function.Surjective φ₁ := hφ'.comp τ₁.surjective
  have hφ'_C : ∀ r : k, φ' (MvPolynomial.C r) = Polynomial.C r := fun r => by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Polynomial.algebraMap_eq]
  have hφ₁_0 : φ₁ (MvPolynomial.X 0) = Polynomial.X ^ 2 := by
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, affineX0Equiv_X0, map_mul, map_sub,
      hφ'_C, hφ'_C, hφ'_0, add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha,
      map_one, one_mul]
  obtain ⟨τ, hτ⟩ := exists_algEquiv_image_X_of_X0_eq_X_sq φ₁ hφ₁ hφ₁_0
  let τ_total : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k := τ.trans τ₁
  have hpull : (φ₀.comp τ_total.toAlgHom) (MvPolynomial.X 1) = Polynomial.X + Polynomial.C d := by
    have hψ_eq : ψ ((φ₀.comp τ_total.toAlgHom) (MvPolynomial.X 1)) = Polynomial.X := by
      rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply]
      exact hτ
    have hsymm := congrArg ψ.symm hψ_eq
    rw [AlgEquiv.symm_apply_apply] at hsymm
    have hψ_symm_X : ψ.symm Polynomial.X = Polynomial.X + Polynomial.C d := by
      change Polynomial.aeval (Polynomial.X + Polynomial.C d) Polynomial.X =
        Polynomial.X + Polynomial.C d
      exact Polynomial.aeval_X _
    rw [hsymm, hψ_symm_X]
  have hdeg1 : ((φ₀.comp τ_total.toAlgHom) (MvPolynomial.X 1)).natDegree = 1 := by
    rw [hpull]
    exact Polynomial.natDegree_X_add_C d
  exact rectifiable_of_comp_algEquiv τ_total
    (rectifiable_of_linear_coord (φ₀.comp τ_total.toAlgHom) ⟨1, hdeg1⟩)
