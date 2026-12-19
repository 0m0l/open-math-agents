import OMAStatements.S_mo_435681
import Mathlib

open OMA.S_mo_435681

/-!
Explicit Shapiro cocycle. Write `k(g, x) = r(gx)⁻¹ g r(x) ∈ H` for the transversal `r`.
* `k(gh, x) = k(g, hx) · k(h, x)` (the inner `r(hx)` cancels), so `f = c ∘ k` is a cocycle.
* `h ∈ H` fixes the base coset and `r(1) = 1`, so `k(h, 1) = h` and `f` restricts to `c`.
* For any cocycle `F` restricting to `c`, set `b(x) = F(r x)(1)`. Expanding
  `F(g r(x))(1)` in two ways, using `g r(x) = r(gx) k(g, x)` with `k(g, x)` fixing `1`, gives
  `F g x + b x = b(gx) + c(k(g, x))`. So `F` differs from `f` by the coboundary of `b`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_435681.main := by
  intro G _ H r hr hr1 c f
  have hsmul : ∀ (g : G) (x : G ⧸ H), g • x = ((g * r x : G) : G ⧸ H) := by
    intro g x
    rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, hr]
  have hHfix : ∀ (h : H) (x : G ⧸ H), x = ((1 : G) : G ⧸ H) → (h : G) • x = x := by
    intro h x hx
    subst hx
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
    exact QuotientGroup.eq.mpr (by simpa using H.inv_mem h.2)
  have hfac_mul : ∀ g k x, factor r hr (g * k) x = factor r hr g (k • x) * factor r hr k x := by
    intro g k x
    apply Subtype.ext
    simp only [factor, Subgroup.coe_mul, mul_smul]
    group
  refine ⟨fun g k x => ?_, fun h => ?_, fun F hF hFc => ?_⟩
  · simp only [f, hfac_mul, map_mul, toAdd_mul]
  · have hx : (h : G) • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := hHfix h _ rfl
    have hfh : factor r hr (h : G) ((1 : G) : G ⧸ H) = h := by
      apply Subtype.ext
      simp only [factor, hx, hr1, inv_one, one_mul, mul_one]
    simp only [f, hfh]
  · refine ⟨fun x => F (r x) ((1 : G) : G ⧸ H), fun g x => ?_⟩
    have hrx : r x • ((1 : G) : G ⧸ H) = x := by
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, hr]
    have hk : (g * r x : G) = r (g • x) * (factor r hr g x : G) := by
      simp only [factor]; group
    have e1 := hF g (r x) ((1 : G) : G ⧸ H)
    rw [hrx] at e1
    have e2 := hF (r (g • x)) (factor r hr g x : G) ((1 : G) : G ⧸ H)
    rw [hHfix _ _ rfl, hFc, ← hk] at e2
    simp only [f]
    linarith
