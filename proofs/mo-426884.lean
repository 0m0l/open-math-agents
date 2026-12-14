import OMAStatements.S_mo_426884

open OMA.S_mo_426884
open PowerSeries

namespace OMA.P_mo_426884

lemma diagonal {R : Type*} [CommRing R] {f : PowerSeries R}
    (h0 : constantCoeff f = 0) (h1 : coeff 1 f = 1) (n : ℕ) :
    coeff n (f ^ n) = 1 := by
  obtain ⟨u, hu⟩ := X_dvd_iff.mpr h0
  have hu0 : constantCoeff u = 1 := by
    rw [hu, ← pow_one X, coeff_X_pow_mul'] at h1
    simpa [coeff_zero_eq_constantCoeff] using h1
  rw [hu, mul_pow, coeff_X_pow_mul']
  simp [coeff_zero_eq_constantCoeff, hu0]

lemma below {R : Type*} [CommRing R] {f : PowerSeries R}
    (h0 : constantCoeff f = 0) {k n : ℕ} (h : n < k) :
    coeff n (f ^ k) = 0 := by
  obtain ⟨u, hu⟩ := X_dvd_iff.mpr h0
  rw [hu, mul_pow, coeff_X_pow_mul', if_neg (Nat.not_le.mpr h)]

lemma chain_sum {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    (chainWeights f n).sum = coeff n (derivative R f) -
      ∑ k : Fin n, coeff n (f ^ (k : ℕ)) * (chainWeights f k).sum := by
  classical
  rw [chainWeights]
  simp only [Multiset.sum_add, Multiset.sum_singleton]
  rw [← Multiset.coe_sumAddMonoidHom, map_sum]
  simp_rw [map_sum, Multiset.coe_sumAddMonoidHom]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [PowerSeries.coeff_pow, Finset.sum_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← neg_mul]
  simpa using (Multiset.sum_map_mul_left (a := -(∏ i ∈ Finset.range (k : ℕ),
    coeff (p i) f)) (f := id) (s := chainWeights f k))

end OMA.P_mo_426884

open OMA.P_mo_426884

theorem OMA.solution : type_of% @OMA.S_mo_426884.main := by
  intro R _ f inv h0 h1 hi he n
  classical
  let g := subst inv (derivative R f)
  have hg : subst f g = derivative R f := by
    dsimp [g]
    rw [subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hi)
      (HasSubst.of_constantCoeff_zero' h0), he, X_subst]
  change coeff n g = (chainWeights f n).sum
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hc := congrArg (coeff n) hg
    rw [coeff_subst' (HasSubst.of_constantCoeff_zero' h0)] at hc
    have hsup : Function.support (fun k : ℕ => coeff k g • coeff n (f ^ k)) ⊆
        (↑(Finset.range (n + 1)) : Set ℕ) := by
      intro k hk
      by_contra hn
      have hlt : n < k := by simpa using hn
      exact hk (by simp [below h0 hlt])
    rw [finsum_eq_sum_of_support_subset _ hsup, Finset.sum_range_succ,
      diagonal h0 h1] at hc
    simp only [smul_eq_mul, mul_one] at hc
    rw [← Fin.sum_univ_eq_sum_range] at hc
    rw [chain_sum]
    have hsum : (∑ k : Fin n, coeff n (f ^ (k : ℕ)) * (chainWeights f k).sum) =
        ∑ k : Fin n, coeff k g * coeff n (f ^ (k : ℕ)) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [← ih k k.isLt, mul_comm]
    rw [hsum, ← hc]
    abel
