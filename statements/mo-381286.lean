import Mathlib

/-!
# Twisted de Rham cohomology of `𝔸¹` with potential `z^{n+1}/(n+1)`

Source: https://mathoverflow.net/questions/381286
Location: Question body (first paragraph, explicit remark on the classical twisted de Rham complex
and comparison with the differential `dP`).

Statement formalized:
For any natural number $n \ge 0$, consider the complex affine line $\mathbb{A}^1$ with coordinate
ring $\mathbb{C}[z]$ and potential $P(z) = \frac{z^{n+1}}{n+1}$. Identifying
$\Omega^0(\mathbb{A}^1) \cong \mathbb{C}[z]$ and $\Omega^1(\mathbb{A}^1) \cong \mathbb{C}[z]\,dz$,
the twisted de Rham differential is $d + dP : f \mapsto f' + P' f$, and the Hodge-associated
differential is $dP : f \mapsto P' f$.
Then:
1. $H^0_{dR}(\mathbb{A}^1, P) = \ker(d + dP) = 0$;
2. $\dim_{\mathbb{C}} H^1_{dR}(\mathbb{A}^1, P) = \dim_{\mathbb{C}} (\mathbb{C}[z] / \operatorname{im}(d + dP)) = n$;
3. $H^0(\Omega^*(\mathbb{A}^1), dP) = \ker(dP) = 0$;
4. $H^1_{dR}(\mathbb{A}^1, P) \cong_{\mathbb{C}} H^1(\Omega^*(\mathbb{A}^1), dP) = \mathbb{C}[z] / \operatorname{im}(dP)$.

Conventions and limitations:
- Algebraic forms $\Omega^0(\mathbb{A}^1)$ and $\Omega^1(\mathbb{A}^1)$ are identified with
  `Polynomial ℂ` via the standard basis $\{1, dz\}$; higher forms $\Omega^k(\mathbb{A}^1)$ for
  $k \ge 2$ vanish automatically on $\mathbb{A}^1$.
- The chiral cohomology $H^{ch}(\mathbb{A}^1, P)$ asked about later in the post is not stated here.

Credit: @yhay81
-/

open Polynomial

namespace OMA.S_mo_381286

/-- The potential `P(z) = z^{n+1} / (n+1)` in `ℂ[z]`. -/
noncomputable def potential (n : ℕ) : Polynomial ℂ :=
  C (((n : ℂ) + 1)⁻¹) * X ^ (n + 1)

/-- The twisted de Rham differential `d + dP : f ↦ f' + P' * f` on `ℂ[z]`. -/
noncomputable def twistedDiff (n : ℕ) : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ where
  toFun f := f.derivative + (potential n).derivative * f
  map_add' f g := by
    simp only [map_add, mul_add]
    abel
  map_smul' c f := by
    simp only [RingHom.id_apply, smul_eq_C_mul, derivative_C_mul]
    ring

/-- The multiplication differential `dP : f ↦ P' * f` on `ℂ[z]`. -/
noncomputable def mulDiff (n : ℕ) : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ where
  toFun f := (potential n).derivative * f
  map_add' f g := mul_add _ f g
  map_smul' c f := by
    simp only [RingHom.id_apply, smul_eq_C_mul]
    ring

theorem main :
    ∀ n : ℕ,
      LinearMap.ker (twistedDiff n) = ⊥ ∧
      Module.finrank ℂ (Polynomial ℂ ⧸ LinearMap.range (twistedDiff n)) = n ∧
      LinearMap.ker (mulDiff n) = ⊥ ∧
      Nonempty
        ((Polynomial ℂ ⧸ LinearMap.range (twistedDiff n)) ≃ₗ[ℂ]
          (Polynomial ℂ ⧸ LinearMap.range (mulDiff n))) := by
  sorry

end OMA.S_mo_381286
