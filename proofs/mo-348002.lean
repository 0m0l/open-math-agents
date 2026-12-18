import OMAStatements.S_mo_348002
import Mathlib

namespace OMA.P348002
open MvPowerSeries

theorem kappa_e {σ τ R : Type*} [CommRing R] (e : σ ↪ τ) (i : σ) :
    (Function.extend e (X : σ → MvPowerSeries σ R) 0) (e i) = X i :=
  e.injective.extend_apply _ _ i

theorem kappa_ne {σ τ R : Type*} [CommRing R] (e : σ ↪ τ) (t : τ) (ht : t ∉ Set.range e) :
    (Function.extend e (X : σ → MvPowerSeries σ R) 0) t = 0 := by
  rw [Function.extend_apply' _ _ _ (fun ⟨a, ha⟩ => ht ⟨a, ha⟩)]
  rfl

theorem kappa_hasSubst {σ τ R : Type*} [Finite τ] [CommRing R] (e : σ ↪ τ) :
    HasSubst (Function.extend e (X : σ → MvPowerSeries σ R) 0) := by
  apply hasSubst_of_constantCoeff_zero
  intro t
  by_cases ht : t ∈ Set.range e
  · obtain ⟨i, rfl⟩ := ht
    rw [kappa_e]
    simp
  · rw [kappa_ne e t ht]
    simp

open Classical in
theorem prod_kappa {σ τ R : Type*} [CommRing R] (e : σ ↪ τ) (d : τ →₀ ℕ) :
    (d.prod fun t k => (Function.extend e (X : σ → MvPowerSeries σ R) 0) t ^ k) =
      if h : (d.support : Set τ) ⊆ Set.range e then
        monomial (Finsupp.comapDomain e d e.injective.injOn) 1 else 0 := by
  classical
  split_ifs with h
  · conv_lhs => rw [← Finsupp.embDomain_comapDomain h]
    rw [Finsupp.prod_embDomain]
    simp only [kappa_e]
    rw [← MvPowerSeries.monomial_mapDomain_apply_one]
    exact congrArg (fun x => monomial x (1:R)) Finsupp.mapDomain_id
  · rw [Set.not_subset] at h
    obtain ⟨t, ht, htr⟩ := h
    apply Finset.prod_eq_zero ht
    dsimp only
    rw [kappa_ne e t htr]
    have : d t ≠ 0 := Finsupp.mem_support_iff.1 ht
    exact zero_pow this

theorem killCompl_eq_subst {σ τ R : Type*} [Finite τ] [CommRing R] (e : σ ↪ τ)
    (q : MvPowerSeries τ R) :
    killCompl e q = subst (Function.extend e (X : σ → MvPowerSeries σ R) 0) q := by
  classical
  ext n
  rw [coeff_killCompl, coeff_subst (kappa_hasSubst e)]
  rw [finsum_eq_single _ (Finsupp.embDomain e n)]
  · rw [prod_kappa, dif_pos]
    · rw [Finsupp.comapDomain_embDomain, coeff_monomial_same, smul_eq_mul, mul_one]
    · intro t ht
      rw [Finset.mem_coe, Finsupp.support_embDomain, Finset.mem_map] at ht
      obtain ⟨a, _, rfl⟩ := ht
      exact ⟨a, rfl⟩
  · intro d hd
    rw [prod_kappa]
    split_ifs with h
    · rw [coeff_monomial, if_neg, smul_zero]
      intro hn
      apply hd
      rw [hn, Finsupp.embDomain_comapDomain h]
    · rw [map_zero, smul_zero]

end OMA.P348002

open MvPowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_348002.main := by
  intro σ τ R _ _ e f g h n hf0 hfg
  intro reducedF reducedG
  haveI : Finite σ := Finite.of_injective e e.injective
  have hF : HasSubst f := hasSubst_of_constantCoeff_zero hf0
  have hK := OMA.P348002.kappa_hasSubst (R := R) e
  have hR0 : ∀ i, constantCoeff (reducedF i) = 0 := by
    intro i
    show constantCoeff (killCompl e (f (e i))) = 0
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_killCompl, Finsupp.embDomain_zero,
      coeff_zero_eq_constantCoeff_apply, hf0]
  have hR : HasSubst reducedF := hasSubst_of_constantCoeff_zero hR0
  have hkf : ∀ j, killCompl e (f j) =
      subst reducedF ((Function.extend e (X : σ → MvPowerSeries σ R) 0) j) := by
    intro j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      rw [OMA.P348002.kappa_e, subst_X hR]
    · rw [OMA.P348002.kappa_ne e j hj, hfg j, map_mul, killCompl_X_eq_zero hj, zero_mul,
        ← coe_substAlgHom (R := R) hR, map_zero]
  have hmain : ∀ q : MvPowerSeries τ R, killCompl e (subst f q) = subst reducedF (killCompl e q) := by
    intro q
    rw [OMA.P348002.killCompl_eq_subst e (subst f q), subst_comp_subst_apply hF hK,
      OMA.P348002.killCompl_eq_subst e q, subst_comp_subst_apply hK hR]
    congr 1
    funext j
    rw [← OMA.P348002.killCompl_eq_subst e (f j), hkf j]
  refine ⟨fun i => ?_, ?_⟩
  · show killCompl e (f (e i)) = X i * subst reducedF (killCompl e (g (e i)))
    rw [hfg (e i), map_mul, killCompl_X, hmain]
  · rw [← coeff_killCompl, hmain]
