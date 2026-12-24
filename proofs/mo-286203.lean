import OMAStatements.S_mo_286203
import Mathlib
open OMA.S_mo_286203 MvPolynomial

namespace OMA_Helpers

theorem inj_of {n : ℕ} {k : Type*} [Field k] (f : MvPolynomial (Fin n) k)
    (hp : (Ideal.span {f}).IsPrime) (i : Fin n) (hi : pderiv i f ∉ Ideal.span {f}) :
    Function.Injective (conormalMap f) := by
  have := hp
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro r hr
  have h := congrFun hr i
  simp only [conormalMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h
  have : (Ideal.Quotient.mk (Ideal.span {f}) (pderiv i f)) ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  exact (mul_eq_zero.mp h).resolve_right this

theorem iso {n : ℕ} {k : Type*} [Field k] (f : MvPolynomial (Fin n) k) (hf : f ≠ 0) :
    Nonempty ((((Ideal.span {f} : Submodule (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)) ⧸
          Submodule.comap (Ideal.span {f} : Submodule _ _).subtype (Ideal.span {f} ^ 2))) ≃ₗ[MvPolynomial (Fin n) k]
        (MvPolynomial (Fin n) k ⧸ Ideal.span {f})) := by
  let g0 : (Ideal.span {f} : Submodule (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)) :=
    ⟨f, Ideal.subset_span rfl⟩
  let φ := (Submodule.mkQ (Submodule.comap (Ideal.span {f} : Submodule _ _).subtype
    (Ideal.span {f} ^ 2))).comp (LinearMap.toSpanSingleton (MvPolynomial (Fin n) k) _ g0)
  have hs : Function.Surjective φ := by
    intro y
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    exact ⟨q, rfl⟩
  have hk : LinearMap.ker φ = Ideal.span {f} := by
    ext p
    simp only [φ, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      LinearMap.toSpanSingleton_apply, Submodule.coe_subtype, Submodule.coe_smul, g0,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton, smul_eq_mul]
    rw [pow_two]
    exact mul_dvd_mul_iff_right hf
  exact ⟨((LinearMap.quotKerEquivOfSurjective φ hs).symm.trans
    (Submodule.quotEquivOfEq _ _ hk))⟩

theorem cone_irr (k : Type*) [Field k] : Irreducible (conePoly k) := by
  have h1 : (X 1 : MvPolynomial (Fin 3) k) = X (Fin.succ 0) := rfl
  have h2 : (X 2 : MvPolynomial (Fin 3) k) = X (Fin.succ 1) := rfl
  have e : finSuccEquiv k 2 (conePoly k) =
      Polynomial.C (X 0) * Polynomial.X + Polynomial.C (-(X 1 ^ 2)) := by
    rw [conePoly, h1, h2]
    simp only [map_sub, map_mul, map_pow, finSuccEquiv_X_zero, finSuccEquiv_X_succ, map_neg]
    ring
  rw [← MulEquiv.irreducible_iff (finSuccEquiv k 2).toMulEquiv]
  change Irreducible (finSuccEquiv k 2 (conePoly k))
  rw [e]
  apply Polynomial.irreducible_C_mul_X_add_C (X_prime.ne_zero)
  rw [X_prime.irreducible.isRelPrime_iff_not_dvd]
  rintro ⟨q, hq⟩
  have := congrArg (MvPolynomial.eval ![0, 1]) hq
  simp at this

theorem cone_not (k : Type*) [Field k] :
    pderiv 0 (conePoly k) ∉ Ideal.span {conePoly k} := by
  rw [Ideal.mem_span_singleton]
  rintro ⟨q, hq⟩
  have := congrArg (MvPolynomial.eval ![1, 1, 1]) hq
  simp [conePoly] at this

theorem ev_mk (k : Type*) [Field k] (p : MvPolynomial (Fin 3) k) :
    evalOrigin k (Ideal.Quotient.mk (Ideal.span {conePoly k}) p) = eval ![0, 0, 0] p := by
  simp [evalOrigin]

theorem cone_d (k : Type*) [Field k] (i : Fin 3) :
    evalOrigin k (Ideal.Quotient.mk (Ideal.span {conePoly k})
        (MvPolynomial.pderiv i (conePoly k))) = 0 := by
  rw [ev_mk]
  fin_cases i <;> simp [conePoly]

theorem dbl_ne (k : Type*) [Field k] :
    Ideal.Quotient.mk (Ideal.span {doublePtPoly k}) (X 0) ≠ 0 := by
  rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, doublePtPoly, pow_two]
  intro h
  have h' : (X 0 : MvPolynomial (Fin 1) k) * X 0 ∣ X 0 * 1 := by simpa using h
  rw [mul_dvd_mul_iff_left X_prime.ne_zero] at h'
  exact X_prime.not_isUnit (isUnit_of_dvd_one h')

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_286203.main := by
  intro k _ _
  have hprime : (Ideal.span {conePoly k}).IsPrime :=
    (Ideal.span_singleton_prime (cone_irr k).ne_zero).mpr
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp (cone_irr k))
  refine ⟨fun n f hf hp => ⟨iso f hf, fun ⟨i, hi⟩ => inj_of f hp i hi⟩,
    ⟨cone_irr k, hprime, inj_of _ hprime 0 (cone_not k), cone_d k, ?_⟩, ?_⟩
  · intro r i
    show evalOrigin k (r * _) = 0
    rw [map_mul, cone_d, mul_zero]
  · intro hinj
    apply dbl_ne k
    apply hinj
    rw [map_zero]
    funext i
    fin_cases i
    show Ideal.Quotient.mk (Ideal.span {doublePtPoly k}) (X 0) *
      Ideal.Quotient.mk (Ideal.span {doublePtPoly k}) (pderiv 0 (doublePtPoly k)) = 0
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨2, by simp [doublePtPoly]; ring⟩
