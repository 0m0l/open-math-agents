import OMAStatements.S_mo_269823
import Mathlib

namespace OMA.P_mo_269823

open NumberField IsDedekindDomain OMA.S_mo_269823

variable {K : Type*} [Field K] [NumberField K]

private theorem infinite_annihilator (ψ : LocalCharacters K) (v : InfinitePlace K)
    (a : v.Completion) :
    (∀ x, ψ.infinite v (a * x) = 1) ↔ a = 0 := by
  constructor
  · intro h
    by_contra ha
    obtain ⟨y, hy⟩ := ψ.infinite_nontrivial v
    apply hy
    simpa [← mul_assoc, mul_inv_cancel₀ ha] using h (a⁻¹ * y)
  · intro ha x
    simp [ha]

private theorem finite_annihilator (ψ : LocalCharacters K) (v : OMA.S_mo_269823.FinitePlace K)
    (n : ℤ) (a : v.adicCompletion K) :
    (∀ x, inBall v n x → ψ.finite v (a * x) = 1) ↔
      inBall v (ψ.conductor v - n) a := by
  by_cases ha : a = 0
  · simp [ha, inBall]
  let e : ℤ := -WithZero.log (Valued.v a)
  have hv : Valued.v a = WithZero.exp (-e) := by
    simpa [e] using (WithZero.exp_log (show Valued.v a ≠ 0 from (Valuation.ne_zero_iff Valued.v).2 ha)).symm
  have scale (x : v.adicCompletion K) : inBall v (e + n) (a * x) ↔ inBall v n x := by
    unfold inBall
    rw [Valuation.map_mul, hv, show -(e + n) = -e + -n by omega, WithZero.exp_add]
    have he : 0 < WithZero.exp (-e) := WithZero.exp_pos
    exact mul_le_mul_iff_right₀ he
  have htriv : (∀ x, inBall v n x → ψ.finite v (a * x) = 1) ↔
      (∀ y, inBall v (e + n) y → ψ.finite v y = 1) := by
    constructor
    · intro h y hy
      have hmul : a * (a⁻¹ * y) = y := by rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
      rw [← hmul]
      exact h (a⁻¹ * y) ((scale _).mp (by rwa [hmul]))
    · intro h x hx
      exact h (a * x) ((scale x).mpr hx)
  rw [htriv, ψ.conductor_spec, inBall, hv, WithZero.exp_le_exp]
  omega

private theorem product_annihilator (ψ : LocalCharacters K) (n : OMA.S_mo_269823.FinitePlace K → ℤ)
    (a : AdeleRing (𝓞 K) K) :
    (∀ b : AdeleRing (𝓞 K) K,
      (∀ v, inBall v (n v) (b.2 v)) → adelicCharacter ψ (a * b) = 1) ↔
    (∀ v x, ψ.infinite v (a.1 v * x) = 1) ∧
    (∀ v x, inBall v (n v) x → ψ.finite v (a.2 v * x) = 1) := by
  classical
  constructor
  · intro h
    constructor
    · intro v x
      let b : AdeleRing (𝓞 K) K := (Pi.single v x, 0)
      have hb := h b (fun w => by change inBall w (n w) 0; simp [inBall])
      change (∏ w, ψ.infinite w (a.1 w * Pi.single v x w)) *
        (∏ᶠ w, ψ.finite w (a.2 w * 0)) = 1 at hb
      have hinf : (∏ w, ψ.infinite w (a.1 w * Pi.single v x w)) =
          ψ.infinite v (a.1 v * x) := by
        rw [Finset.prod_eq_single_of_mem v (Finset.mem_univ v)]
        · simp
        · intro w _ hw
          simp [Pi.single_eq_of_ne hw]
      simpa [hinf] using hb
    · intro v x hx
      let b : AdeleRing (𝓞 K) K :=
        (0, RestrictedProduct.single (fun w : OMA.S_mo_269823.FinitePlace K => w.adicCompletionIntegers K) v x)
      have hb := h b (by
        intro w
        change inBall w (n w) (Pi.single v x w)
        rcases eq_or_ne w v with rfl | hw
        · simpa using hx
        · simp [Pi.single_eq_of_ne hw, inBall])
      change (∏ w, ψ.infinite w (a.1 w * 0)) *
        (∏ᶠ w, ψ.finite w (a.2 w * Pi.single v x w)) = 1 at hb
      have hfin : (∏ᶠ w, ψ.finite w (a.2 w * Pi.single v x w)) =
          ψ.finite v (a.2 v * x) := by
        rw [finprod_eq_single _ v]
        · simp
        · intro w hw
          simp [Pi.single_eq_of_ne hw]
      simpa [hfin] using hb
  · rintro ⟨hinf, hfin⟩ b hb
    change (∏ v, ψ.infinite v (a.1 v * b.1 v)) *
      (∏ᶠ v, ψ.finite v (a.2 v * b.2 v)) = 1
    rw [Finset.prod_eq_one (fun v _ => hinf v (b.1 v)),
      finprod_eq_one_of_forall_eq_one (fun v => hfin v (b.2 v) (hb v)), one_mul]

end OMA.P_mo_269823

theorem OMA.solution : type_of% @OMA.S_mo_269823.main := by
  intro K _ _ ψ n _ a
  dsimp only
  refine ⟨OMA.P_mo_269823.product_annihilator ψ n a, ?_⟩
  rw [OMA.P_mo_269823.product_annihilator ψ n a]
  simp only [OMA.P_mo_269823.infinite_annihilator, OMA.P_mo_269823.finite_annihilator]
