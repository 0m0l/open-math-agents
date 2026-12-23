import OMAStatements.S_mo_61185

/-!
Squarefree reduction followed by ordinary-point expansion. Exclude
the poles of three finite coefficient lists, those of the monic
squarefree polynomial and of both multipliers in a Bézout identity
with its derivative. Simple roots lift by completeness, and a
second-order Taylor identity gives the stated precision for Newton.
-/

namespace OrdinaryExpansion
open OMA.S_mo_61185 Polynomial Filter

noncomputable section

private abbrev rho : R →+* K := PowerSeries.constantCoeff
private abbrev inc : R →+* L := algebraMap R L
private lemma inc_inj : Function.Injective inc := IsFractionRing.injective R L

private lemma specialize (p : Polynomial R) (b : R) :
    rho (p.eval b) = (p.map rho).eval (rho b) := by
  rw [eval_map, eval₂_hom]

private lemma precision (f : Polynomial R) (a : K)
    (hu : ∀ b : R, rho b = a → IsUnit (f.derivative.eval b))
    (y : R) (hy : f.IsRoot y) (ha : rho y = a) (k : ℕ) :
    IsUnit (f.derivative.eval (newton f a k)) ∧
    (PowerSeries.X : R)^(2^k) ∣ y - newton f a k := by
  have converge : ∀ n : ℕ, (PowerSeries.X : R)^(2^n) ∣ y - newton f a n := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, pow_one, newton, PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C]
      exact sub_eq_zero.mpr ha
    | succ n ih =>
      let b := newton f a n
      have hx : (PowerSeries.X : R) ∣ y-b :=
        dvd_trans (dvd_pow_self _ (by positivity : 2^n ≠ 0)) ih
      have h₀ : rho b = a := by
        have h : rho (y-b) = 0 := PowerSeries.X_dvd_iff.mp hx
        rw [map_sub, ha] at h
        exact (sub_eq_zero.mp h).symm
      have hm := PowerSeries.mul_inv_cancel _ (PowerSeries.isUnit_iff_constantCoeff.mp
        (hu b h₀)).ne_zero
      obtain ⟨c,hc⟩ := exists_mul_sq_add_linear_part_eq_eval_add f b (y-b)
      rw [add_sub_cancel, show f.eval y = 0 from hy] at hc
      rw [pow_succ, pow_mul, newton]
      change _ ∣ y - (b - f.eval b * (f.derivative.eval b)⁻¹)
      have hd : ((PowerSeries.X : R)^(2^n))^2 ∣ (y-b)^2 := pow_dvd_pow_of_dvd ih 2
      have he : y - (b - f.eval b * (f.derivative.eval b)⁻¹) =
          (y-b)^2 * (-c * (f.derivative.eval b)⁻¹) := by
        linear_combination (f.derivative.eval b)⁻¹ * hc - (y-b) * hm
      rw [he]
      exact dvd_mul_of_dvd_left hd _
  refine ⟨hu _ ?_,converge k⟩
  have hx : (PowerSeries.X : R) ∣ y - newton f a k :=
    dvd_trans (dvd_pow_self _ (by positivity : 2^k ≠ 0)) (converge k)
  have he : rho (y - newton f a k) = 0 := PowerSeries.X_dvd_iff.mp hx
  rw [map_sub,ha] at he
  exact (sub_eq_zero.mp he).symm

private lemma branch (f : Polynomial R) (hf : f.Monic) (hs : f.Separable)
    (a : K) (ha : (f.map rho).IsRoot a) :
    ∃ y : R, f.IsRoot y ∧ rho y = a ∧
      ∀ k : ℕ, IsUnit (f.derivative.eval (newton f a k)) ∧
        (PowerSeries.X : R)^(2^k) ∣ y - newton f a k := by
  let z : R := PowerSeries.C a
  let I := Ideal.span ({PowerSeries.X} : Set R)
  have hz : rho z = a := PowerSeries.constantCoeff_C _
  have hu : ∀ b : R, rho b = a → IsUnit (f.derivative.eval b) := by
    intro b hb
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    apply isUnit_iff_ne_zero.mpr
    change rho _ ≠ 0
    rw [specialize,hb,eval_map]
    exact hs.eval₂_derivative_ne_zero rho (by rw [eval₂_eq_eval_map]; exact ha)
  have hi : f.eval z ∈ I := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    change rho (f.eval z) = 0
    rw [specialize,hz]
    exact ha
  obtain ⟨y,hy,hzy⟩ := HenselianRing.is_henselian f hf z hi
    ((hu z hz).map (Ideal.Quotient.mk I))
  have h : rho y = a := by
    have e : rho (y - z) = 0 := PowerSeries.X_dvd_iff.mp (Ideal.mem_span_singleton.mp hzy)
    rw [map_sub,hz] at e
    exact sub_eq_zero.mp e
  exact ⟨y,hy,h,precision f a hu y hy h⟩

private def phi (n : ℕ) : ℚ[X] →+* R :=
  Polynomial.coeToPowerSeries.ringHom.comp
    ((Polynomial.mapRingHom (algebraMap ℚ K)).comp (taylorAlgHom (n : ℚ)).toRingHom)

private lemma phi_inj (n : ℕ) : Function.Injective (inc.comp (phi n)) :=
  inc_inj.comp ((Polynomial.coe_injective K).comp
    ((Polynomial.map_injective _ (algebraMap ℚ K).injective).comp (taylor_injective (n : ℚ))))

private def embed (n : ℕ) : B →+* L := IsFractionRing.lift (phi_inj n)

private lemma embed_poly (n : ℕ) (u : ℚ[X]) :
    embed n (algebraMap ℚ[X] B u) = inc (expand n u) :=
  IsFractionRing.lift_algebraMap (phi_inj n) u

private lemma regular (r : B) : ∀ᶠ n : ℕ in atTop, embed n r ∈ Set.range inc := by
  obtain ⟨b,hb⟩ := r.denom.roots.toFinset.finite_toSet.bddAbove
  obtain ⟨N,hN⟩ := exists_nat_gt b
  filter_upwards [eventually_ge_atTop N] with n hn
  have he : r.denom.eval (n : ℚ) ≠ 0 := by
    intro hz
    have h : (n : ℚ) ≤ b := hb (Multiset.mem_toFinset.mpr
      ((mem_roots (RatFunc.denom_ne_zero r)).mpr hz))
    exact (lt_of_lt_of_le hN (by exact_mod_cast hn : (N : ℚ) ≤ n)).not_ge h
  have hc : PowerSeries.constantCoeff (expand n r.denom) ≠ 0 := by
    rw [OMA.S_mo_61185.expand, Polynomial.constantCoeff_coe, coeff_map, taylor_coeff_zero]
    exact (_root_.map_ne_zero (algebraMap ℚ K)).mpr he
  have hd : inc (expand n r.denom) ≠ 0 := by
    intro h
    have h₀ := inc_inj (h.trans (map_zero inc).symm)
    exact hc (by rw [h₀, map_zero])
  refine ⟨expand n r.num * (expand n r.denom)⁻¹, ?_⟩
  conv_rhs => rw [← RatFunc.num_div_denom r, map_div₀, embed_poly, embed_poly]
  apply (eq_div_iff hd).mpr
  rw [← map_mul, mul_assoc, PowerSeries.inv_mul_cancel _ hc, mul_one]

private lemma regular_poly (u : Polynomial B) :
    ∀ᶠ n : ℕ in atTop, ∃ f : Polynomial R, f.map inc = u.map (embed n) := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ i ∈ u.support, embed n (u.coeff i) ∈ Set.range inc :=
    (eventually_all_finset u.support).mpr fun i _ => regular (u.coeff i)
  filter_upwards [h] with n hn
  apply (mem_lifts (u.map (embed n))).mp
  apply (lifts_iff_coeff_lifts _).mpr
  intro i
  rw [coeff_map]
  by_cases hi : i ∈ u.support
  · exact hn i hi
  · exact ⟨0, by rw [notMem_support_iff.mp hi, map_zero, map_zero]⟩

private lemma reduce_poly {p : Polynomial B} (hp : p ≠ 0) :
    ∃ q : Polynomial B, q.Monic ∧ q.Separable ∧ q ∣ p ∧ (∃ m : ℕ, p ∣ q^m) := by
  obtain ⟨g,m,hg,hd,hpow⟩ := exists_squarefree_dvd_pow_of_ne_zero hp
  have gnz := ne_zero_of_dvd_ne_zero hp hd
  have hu : IsUnit (C g.leadingCoeff⁻¹) :=
    (isUnit_iff_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr gnz))).map C
  refine ⟨_, monic_mul_leadingCoeff_inv gnz,
    (PerfectField.separable_iff_squarefree.mpr hg).mul_unit hu, ?_,
    m, hpow.trans (pow_dvd_pow_of_dvd (dvd_mul_right _ _) _)⟩
  exact (mul_dvd_mul_left g (hu.dvd : C g.leadingCoeff⁻¹ ∣ (1 : Polynomial B))).trans
    (by rw [mul_one]; exact hd)

end
end OrdinaryExpansion

open OrdinaryExpansion OMA.S_mo_61185 Polynomial Filter

theorem OMA.solution : type_of% @OMA.S_mo_61185.main := by
  intro p hp
  obtain ⟨q,hq,hs,hd,hm⟩ := reduce_poly hp
  refine ⟨q,hq,hs,hd,hm,?_⟩
  obtain ⟨u,v,hbez⟩ := hs
  filter_upwards [regular_poly q, regular_poly u, regular_poly v] with n hf hu hv
  obtain ⟨f,hf⟩ := hf
  obtain ⟨s,hu⟩ := hu
  obtain ⟨t,hv⟩ := hv
  have hmon : f.Monic := by
    change f.leadingCoeff = 1
    apply inc_inj
    rw [← leadingCoeff_map_of_injective inc_inj, hf, (hq.map _).leadingCoeff, map_one]
  have hsep : f.Separable := by
    refine ⟨s,t,?_⟩
    apply Polynomial.map_injective _ inc_inj
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,← derivative_map,
      hu,hv,hf,Polynomial.map_one]
    simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_one,derivative_map]
      using congrArg (Polynomial.map (embed n)) hbez
  refine ⟨embed n,f,embed_poly n,hf,hmon,hsep.map,?_,branch f hmon hsep⟩
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, hmon.natDegree_map,
    ← hmon.natDegree_map inc, hf, hq.natDegree_map]
