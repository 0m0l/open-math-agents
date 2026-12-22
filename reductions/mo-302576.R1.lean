import OMAStatements.S_mo_302576

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_302576_R1

open MvPolynomial
open OMA.S_mo_302576 (jac)

/-- A component affine in `X 0` with nonzero constant slope suffices, without degree conditions. -/
def H1 : Prop :=
  ∀ (p q : MvPolynomial (Fin 2) ℂ) (a c : ℂ) (h : Polynomial ℂ),
    a ≠ 0 → c ≠ 0 → p = C a * X 0 + Polynomial.aeval (X 1) h →
    jac p q = C c → Algebra.adjoin ℂ ({p, q} : Set (MvPolynomial (Fin 2) ℂ)) = ⊤

/-- It remains to handle pairs in which neither component is of that triangular form. -/
def H2 : Prop :=
  ∀ (p q : MvPolynomial (Fin 2) ℂ) (Q : ℕ),
    (∃ c : ℂ, c ≠ 0 ∧ jac p q = C c) →
    Q.Prime → 5 ≤ Q → Nat.gcd p.totalDegree q.totalDegree = 2 * Q →
    (∀ r ∈ ({p, q} : Set (MvPolynomial (Fin 2) ℂ)), ∀ (a : ℂ) (h : Polynomial ℂ),
      a ≠ 0 → r ≠ C a * X 0 + Polynomial.aeval (X 1) h) →
    Algebra.adjoin ℂ ({p, q} : Set (MvPolynomial (Fin 2) ℂ)) = ⊤

lemma exists_aeval_of_pderiv_one_eq_zero (f : MvPolynomial (Fin 2) ℂ) (hf : pderiv 1 f = 0) :
    ∃ r : Polynomial ℂ, f = Polynomial.aeval (X 0) r := by
  let e := Polynomial.Bivariate.equivMvPolynomial ℂ
  let g := e.symm f
  have heg : e g = f := e.apply_symm_apply f
  have hd : Polynomial.derivative g = 0 := by
    apply e.injective
    rw [map_zero, ← Polynomial.Bivariate.pderiv_one_equivMvPolynomial, heg, hf]
  have heval : e.toAlgHom.comp
      (IsScalarTower.toAlgHom ℂ (Polynomial ℂ) (Polynomial (Polynomial ℂ))) =
      Polynomial.aeval (X 0) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply, Polynomial.aeval_X]
    change e (Polynomial.C Polynomial.X) = X 0
    exact Polynomial.Bivariate.equivMvPolynomial_C_X
  refine ⟨g.coeff 0, ?_⟩
  calc
    f = e g := heg.symm
    _ = e (Polynomial.C (g.coeff 0)) := congrArg e (Polynomial.eq_C_of_derivative_eq_zero hd)
    _ = _ := DFunLike.congr_fun heval _

private lemma triangular_partner (p q : MvPolynomial (Fin 2) ℂ) (a c : ℂ) (h : Polynomial ℂ)
    (ha : a ≠ 0) (hp : p = C a * X 0 + Polynomial.aeval (X 1) h)
    (hj : jac p q = C c) :
    ∃ r : Polynomial ℂ, q = C (a⁻¹ * c) * X 1 + Polynomial.aeval p r := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  let T := Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℂ) h
  have hT0 : pderiv 0 T = 0 := by
    change pderiv 0 (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℂ) h) = 0
    rw [Derivation.comp_aeval_eq, pderiv_X_of_ne h01.symm, smul_zero]
  have hT1 : pderiv 1 T = Polynomial.aeval (X 1) h.derivative := by
    change pderiv 1 (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℂ) h) = _
    rw [Derivation.comp_aeval_eq, pderiv_X_self, smul_eq_mul, mul_one]
  have hp0 : pderiv 0 p = C a := by
    rw [hp, map_add, pderiv_C_mul, pderiv_X_self, mul_one, hT0, add_zero]
  have hp1 : pderiv 1 p = pderiv 1 T := by
    rw [hp, map_add, pderiv_C_mul, pderiv_X_of_ne h01, mul_zero, zero_add]
  have hinv : (C a⁻¹ : MvPolynomial (Fin 2) ℂ) * C a = 1 := by
    rw [← map_mul, inv_mul_cancel₀ ha, map_one]
  let ψ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ := aeval fun i : Fin 2 =>
    if i = 0 then C a⁻¹ * (X 0 - T) else X 1
  let φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    aeval fun i : Fin 2 => if i = 0 then p else X 1
  have ψx : ψ (X 0) = C a⁻¹ * (X 0 - T) := by simp [ψ]
  have ψy : ψ (X 1) = X 1 := by simp [ψ, h01.symm]
  have φx : φ (X 0) = p := by simp [φ]
  have φy : φ (X 1) = X 1 := by simp [φ, h01.symm]
  have ψC (d : ℂ) : ψ (C d) = C d := ψ.commutes d
  have φC (d : ℂ) : φ (C d) = C d := φ.commutes d
  have hψp : ψ (pderiv 1 p) = pderiv 1 T := by
    rw [hp1, hT1, ← Polynomial.aeval_algHom_apply, ψy]
  have hφT : φ T = T := by
    change φ (Polynomial.aeval (X 1) h) = Polynomial.aeval (X 1) h
    rw [← Polynomial.aeval_algHom_apply, φy]
  have hinverse : φ.comp ψ = AlgHom.id ℂ (MvPolynomial (Fin 2) ℂ) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change φ (ψ (X 0)) = X 0
      rw [ψx, map_mul, map_sub, φC, φx, hφT, hp]
      change C a⁻¹ * (C a * X 0 + T - T) = X 0
      rw [add_sub_cancel_right, ← mul_assoc, hinv, one_mul]
    · change φ (ψ (X 1)) = X 1
      rw [ψy, φy]
  -- In the new coordinates the second partial is the rescaled Jacobian with `p`.
  have hchain (f : MvPolynomial (Fin 2) ℂ) : pderiv 1 (ψ f) =
      ψ (C a⁻¹ * (C a * pderiv 1 f - pderiv 1 p * pderiv 0 f)) := by
    have hX (i : Fin 2) : pderiv 1 (ψ (X i)) =
        ψ (C a⁻¹ * (C a * pderiv 1 (X i) - pderiv 1 p * pderiv 0 (X i))) := by
      fin_cases i
      · change pderiv 1 (ψ (X 0)) =
          ψ (C a⁻¹ * (C a * pderiv 1 (X 0) - pderiv 1 p * pderiv 0 (X 0)))
        simp only [ψx, pderiv_C_mul, map_sub, pderiv_X_of_ne h01, pderiv_X_self,
          mul_zero, mul_one, map_mul, map_zero, ψC, hψp]
      · change pderiv 1 (ψ (X 1)) =
          ψ (C a⁻¹ * (C a * pderiv 1 (X 1) - pderiv 1 p * pderiv 0 (X 1)))
        simp [ψy, pderiv_X_of_ne h01.symm, hinv]
    induction f using MvPolynomial.induction_on with
    | C d => simp [ψC]
    | add f g hf hg =>
      simp only [map_add, hf, hg, map_mul, map_sub]
      ring
    | mul_X f i hf =>
      simp only [map_mul, pderiv_mul, hf, hX, map_sub, map_add]
      ring
  have hqc : pderiv 1 (ψ q) = C (a⁻¹ * c) := by
    rw [hchain, ← hp0, ← OMA.S_mo_302576.jac, hj, ← map_mul, ψC]
  obtain ⟨r, hr⟩ := exists_aeval_of_pderiv_one_eq_zero (ψ q - C (a⁻¹ * c) * X 1) (by
    rw [map_sub, hqc, pderiv_C_mul, pderiv_X_self, mul_one, sub_self])
  have hq : ψ q = C (a⁻¹ * c) * X 1 + Polynomial.aeval (X 0) r := by
    rw [add_comm, ← hr, sub_add_cancel]
  refine ⟨r, ?_⟩
  calc
    q = φ (ψ q) := (DFunLike.congr_fun hinverse q).symm
    _ = _ := by rw [hq, map_add, map_mul, φC, φy, ← Polynomial.aeval_algHom_apply, φx]

/-- The triangular side of the reduction. -/
theorem triangular_case : H1 := by
  intro p q a c h ha hc hp hj
  obtain ⟨r, hr⟩ := triangular_partner p q a c h ha hp hj
  let S := Algebra.adjoin ℂ ({p, q} : Set (MvPolynomial (Fin 2) ℂ))
  have hpS : p ∈ S := Algebra.subset_adjoin (by simp)
  have hqS : q ∈ S := Algebra.subset_adjoin (by simp)
  have hC (d : ℂ) : C d ∈ S := S.algebraMap_mem d
  have heval {v : MvPolynomial (Fin 2) ℂ} (hv : v ∈ S) (g : Polynomial ℂ) :
      Polynomial.aeval v g ∈ S :=
    Algebra.adjoin_le (by simpa using hv) (g.aeval_mem_adjoin_singleton ℂ v)
  have hRecover (k : ℂ) (hk : k ≠ 0) (v w z : MvPolynomial (Fin 2) ℂ)
      (hw : w ∈ S) (hz : z ∈ S) (heq : w = C k * v + z) : v ∈ S := by
    have h : C k⁻¹ * (w - z) ∈ S := S.mul_mem (hC _) (S.sub_mem hw hz)
    have h' : (C k⁻¹ : MvPolynomial (Fin 2) ℂ) * C k = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hk, map_one]
    rwa [heq, add_sub_cancel_right, ← mul_assoc, h', one_mul] at h
  have hy : X 1 ∈ S :=
    hRecover _ (mul_ne_zero (inv_ne_zero ha) hc) _ _ _ hqS (heval hpS r) hr
  have hx : X 0 ∈ S := hRecover a ha _ _ _ hpS (heval hy h) hp
  apply top_unique
  rw [← MvPolynomial.adjoin_range_X (R := ℂ) (σ := Fin 2)]
  apply Algebra.adjoin_le
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hx
  · exact hy

/-- Split off the triangular case in either order. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_302576.main := by
  classical
  intro h1 h2 p q Q hj hQ h5 hgcd
  by_cases ht : ∃ r ∈ ({p, q} : Set (MvPolynomial (Fin 2) ℂ)), ∃ (a : ℂ) (h : Polynomial ℂ),
      a ≠ 0 ∧ r = C a * X 0 + Polynomial.aeval (X 1) h
  · obtain ⟨r, hr, a, h, ha, he⟩ := ht
    obtain ⟨c, hc, hj⟩ := hj
    rcases (show r = p ∨ r = q by simpa using hr) with hrp | hrq
    · rw [hrp] at he
      exact h1 p q a c h ha hc he hj
    · rw [hrq] at he
      have hswap : jac q p = -jac p q := by unfold jac; ring
      rw [hj, ← map_neg] at hswap
      simpa only [Set.pair_comm q p] using h1 q p a (-c) h ha (neg_ne_zero.mpr hc) he hswap
  · apply h2 p q Q hj hQ h5 hgcd
    intro r hr a h ha he
    exact ht ⟨r, hr, a, h, ha, he⟩

end OMA.R_mo_302576_R1
