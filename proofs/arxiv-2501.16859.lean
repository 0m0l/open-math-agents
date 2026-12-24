import OMAStatements.S_arxiv_2501_16859
import Mathlib

namespace OMA_H_O
open OMA.S_arxiv_2501_16859

def D {S : Type} [CommRing S] (k : ℕ) (F G : PowerSeries S) (δ : S) : Prop :=
  PowerSeries.constantCoeff F = 1 ∧ PowerSeries.constantCoeff G = 1 ∧
    ∃ U : PowerSeries S, F = G + PowerSeries.X ^ k * U ∧ PowerSeries.constantCoeff U = δ

theorem D.mul {S : Type} [CommRing S] {k : ℕ} (hk : 0 < k) {F G F' G' : PowerSeries S} {δ δ' : S}
    (h : D k F G δ) (h' : D k F' G' δ') : D k (F * F') (G * G') (δ + δ') := by
  obtain ⟨h1, h2, U, h3, h4⟩ := h
  obtain ⟨h1', h2', U', h3', h4'⟩ := h'
  refine ⟨by simp [h1, h1'], by simp [h2, h2'],
    G * U' + U * G' + PowerSeries.X ^ k * U * U', by rw [h3, h3']; ring, ?_⟩
  simp [h2, h2', h4, h4', hk.ne', add_comm]

theorem D.prod {S J : Type} [CommRing S] {k : ℕ} (hk : 0 < k) (s : Finset J)
    (F G : J → PowerSeries S) (δ : J → S) (h : ∀ j ∈ s, D k (F j) (G j) (δ j)) :
    D k (∏ j ∈ s, F j) (∏ j ∈ s, G j) (∑ j ∈ s, δ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp, 0, by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    exact D.mul hk (h a (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem ccr {S : Type} [CommRing S] (r : S) (F : PowerSeries S) :
    PowerSeries.constantCoeff (PowerSeries.rescale r F) = PowerSeries.constantCoeff F := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale]
  simp

theorem D.resc {S : Type} [CommRing S] {k : ℕ} {F G : PowerSeries S} {δ : S} (r : S)
    (h : D k F G δ) : D k (PowerSeries.rescale r F) (PowerSeries.rescale r G) (r ^ k * δ) := by
  obtain ⟨h1, h2, U, h3, h4⟩ := h
  refine ⟨by rw [ccr, h1], by rw [ccr, h2], PowerSeries.C (r ^ k) * PowerSeries.rescale r U, ?_, ?_⟩
  · rw [h3, map_add, map_mul, map_pow, PowerSeries.rescale_X, mul_pow, map_pow]; ring
  · rw [map_mul, ccr, h4]; simp

theorem xcancel {S : Type} [CommRing S] (k : ℕ) {F G : PowerSeries S}
    (h : PowerSeries.X ^ k * F = PowerSeries.X ^ k * G) : F = G := by
  ext n
  have := congrArg (PowerSeries.coeff (n + k)) h
  simpa [PowerSeries.coeff_X_pow_mul] using this

theorem gcc {I S : Type} [Fintype I] [DecidableEq I] [CommRing S]
    (c : I → I → ℤ) (q : I → Sˣ) (B : I → PowerSeries S)
    (h : ∀ i, PowerSeries.constantCoeff (B i) = 1) (i : I) :
    PowerSeries.constantCoeff (gkloRhs c q B i) = 1 := by
  unfold gkloRhs
  rw [map_prod]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [map_prod]
  refine Finset.prod_eq_one fun t _ => ?_
  rw [ccr, h]

theorem uniq {I S : Type} [Fintype I] [DecidableEq I] [CommRing S]
    (c : I → I → ℤ) (hcd : ∀ i, c i i = 2) (q : I → Sˣ)
    (hdet : ∀ k : ℕ, 0 < k → IsUnit (deformedCartan c q k).det)
    (φ K a b : I → PowerSeries S)
    (hφ : ∀ i, IsUnit (PowerSeries.constantCoeff (φ i)))
    (ha : ∀ i, PowerSeries.constantCoeff (a i) = 1)
    (hb : ∀ i, PowerSeries.constantCoeff (b i) = 1)
    (h1 : ∀ i, φ i * (a i * PowerSeries.rescale (((q i) ^ 2 : Sˣ) : S) (a i)) =
      K i * gkloRhs c q a i)
    (h2 : ∀ i, φ i * (b i * PowerSeries.rescale (((q i) ^ 2 : Sˣ) : S) (b i)) =
      K i * gkloRhs c q b i) : ∀ i, a i = b i := by
  have hK : ∀ i, PowerSeries.constantCoeff (φ i) = PowerSeries.constantCoeff (K i) := by
    intro i
    have := congrArg PowerSeries.constantCoeff (h1 i)
    simpa only [map_mul, ccr, ha, gcc c q a ha, mul_one] using this
  have main : ∀ k : ℕ, ∀ i, PowerSeries.coeff k (a i) = PowerSeries.coeff k (b i) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · intro i; simp [ha, hb]
    have hU : ∀ i, ∃ U : PowerSeries S, a i = b i + PowerSeries.X ^ k * U := by
      intro i
      have : (PowerSeries.X : PowerSeries S) ^ k ∣ a i - b i := by
        rw [PowerSeries.X_pow_dvd_iff]
        intro l hl
        rw [map_sub, ih l hl i, sub_self]
      obtain ⟨U, hU⟩ := this
      exact ⟨U, by rw [← hU]; ring⟩
    choose U hU using hU
    let δ : I → S := fun i => PowerSeries.constantCoeff (U i)
    have hD : ∀ i, D k (a i) (b i) (δ i) := fun i => ⟨ha i, hb i, U i, hU i, rfl⟩
    have hz : (deformedCartan c q k).mulVec δ = 0 := by
      funext i
      obtain ⟨-, -, V, hV, hV0⟩ := D.mul hk (hD i) (D.resc (((q i) ^ 2 : Sˣ) : S) (hD i))
      have hg : D k (gkloRhs c q a i) (gkloRhs c q b i)
          (∑ j ∈ Finset.univ.filter (fun j => c j i < 0), ∑ t ∈ Finset.Icc 1 (c j i).natAbs,
            (((q j ^ (c j i + 2 * (t : ℤ)) : Sˣ) : S) ^ k * δ j)) :=
        D.prod hk _ _ _ _ fun j _ => D.prod hk _ _ _ _ fun t _ => D.resc _ (hD j)
      obtain ⟨-, -, W, hW, hW0⟩ := hg
      have e1 := h1 i
      rw [hV, hW, mul_add, mul_add, h2 i] at e1
      have e2 := add_left_cancel e1
      have e3 : φ i * V = K i * W := by
        apply xcancel k
        linear_combination e2
      have e4 := congrArg PowerSeries.constantCoeff e3
      rw [map_mul, map_mul, ← hK i] at e4
      have e5 := (hφ i).mul_left_cancel e4
      rw [hV0, hW0] at e5
      have hent : ∀ j, deformedCartan c q k i j * δ j =
          (if j = i then δ i + (((q i) ^ 2 : Sˣ) : S) ^ k * δ i else 0) -
          (if c j i < 0 then ∑ t ∈ Finset.Icc 1 (c j i).natAbs,
            (((q j ^ (c j i + 2 * (t : ℤ)) : Sˣ) : S) ^ k * δ j) else 0) := by
        intro j
        unfold deformedCartan
        rw [Matrix.of_apply]
        by_cases hj : j = i
        · subst hj
          have : ¬ (c j j < 0) := by rw [hcd]; norm_num
          simp only [if_true, if_neg this, pow_mul, Units.val_pow_eq_pow_val]
          ring
        · by_cases hc : c j i < 0
          · simp only [if_neg hj, if_pos hc, zero_sub, neg_mul, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]
          · simp [hj, hc]
      change ∑ j, deformedCartan c q k i j * δ j = 0
      simp_rw [hent]
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter (fun j => c j i < 0)]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [e5, sub_self]
    have hδ : δ = 0 := by
      have h3 := congrArg ((deformedCartan c q k)⁻¹.mulVec) hz
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hdet k hk), Matrix.one_mulVec,
        Matrix.mulVec_zero] at h3
    intro i
    have h4 : PowerSeries.constantCoeff (U i) = 0 := congrFun hδ i
    rw [hU i, map_add, PowerSeries.coeff_X_pow_mul']
    simp [h4]
  intro i
  ext k
  exact main k i

theorem expo {S : Type} [CommRing S] [Nontrivial S] {a b : ℕ} {F G : PowerSeries S}
    (hF : IsUnit (PowerSeries.constantCoeff F))
    (h : PowerSeries.X ^ a * F = PowerSeries.X ^ b * G) : b ≤ a := by
  by_contra hc
  have := congrArg (PowerSeries.coeff a) h
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', if_pos le_rfl, if_neg hc] at this
  simp only [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
  rw [this] at hF
  exact not_isUnit_zero hF

theorem revc {S : Type} [CommRing S] (P : Polynomial S) (d k : ℕ) :
    (revPoly P d).coeff k = if k ≤ d then P.coeff (d - k) else 0 := by
  unfold revPoly
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
end OMA_H_O

open OMA_H_O OMA.S_arxiv_2501_16859 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2501_16859.main := by
  intro I _ _ S _ _ c hcd hco hcdet q hdet hdeti m n hn P P0 Pl hP0 hPdeg hPl A AL hA0 hAL
    pp0 pm0 pp pm Ap Am hpp0 hpm0 hAp0 hAm0 hGp hGm hsp hsm
  have hApA : ∀ i, Ap i = (A i).toPowerSeries :=
    uniq c hcd q hdet pp _ Ap _ (fun i => by rw [hpp0]; exact (pp0 i).isUnit) hAp0
      (fun i => by simp [hA0]) hGp hsp
  let R : I → PowerSeries S := fun j =>
    PowerSeries.C (((AL j)⁻¹ : Sˣ) : S) * (revPoly (A j) (A j).natDegree).toPowerSeries
  have hRc : ∀ i k, PowerSeries.coeff k (R i) =
      (((AL i)⁻¹ : Sˣ) : S) * if k ≤ (A i).natDegree then (A i).coeff ((A i).natDegree - k) else 0 := by
    intro i k
    simp only [R, PowerSeries.coeff_C_mul, Polynomial.coeff_coe, revc]
  have hR0 : ∀ i, PowerSeries.constantCoeff (R i) = 1 := by
    intro i
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hRc]
    simp [hAL]
  have hrP : ∀ i, PowerSeries.constantCoeff (revPoly (P i) (n i).toNat).toPowerSeries = (Pl i : S) := by
    intro i
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, revc]
    simp [hPl]
  let L : I → Sˣ := fun i => leadFactor c q AL (fun j => (A j).natDegree) i
  have key : ∀ i, (∑ j : I, c j i * ((A j).natDegree : ℤ) = n i - m i) ∧
      pm i * (R i * PowerSeries.rescale (((q i)⁻¹ ^ 2 : Sˣ) : S) (R i)) =
        PowerSeries.C ((pp0 i * (P0 i)⁻¹ * Pl i * L i * (Pl i)⁻¹ : Sˣ) : S) *
          (revPoly (P i) (n i).toNat).toPowerSeries * gkloRhs c (fun j => (q j)⁻¹) R i := by
    intro i
    have h := hsm i
    dsimp only at h
    set r : ℤ := n i - ∑ j : I, c j i * ((A j).natDegree : ℤ) with hr
    have h' := h (max (m i) r).toNat (by omega) (by omega)
    have hF : IsUnit (PowerSeries.constantCoeff
        (pm i * (R i * PowerSeries.rescale (((q i)⁻¹ ^ 2 : Sˣ) : S) (R i)))) := by
      rw [map_mul, map_mul, ccr, hR0, hpm0, mul_one, mul_one]
      exact (pm0 i).isUnit
    have hG : IsUnit (PowerSeries.constantCoeff
        (PowerSeries.C ((pp0 i * (P0 i)⁻¹ * Pl i * L i * (Pl i)⁻¹ : Sˣ) : S) *
          (revPoly (P i) (n i).toNat).toPowerSeries * gkloRhs c (fun j => (q j)⁻¹) R i)) := by
      rw [map_mul, map_mul, gcc _ _ _ hR0, hrP, mul_one, PowerSeries.constantCoeff_C]
      exact (Units.isUnit _).mul (Units.isUnit _)
    have l1 := expo hF h'
    have l2 := expo hG h'.symm
    have hmr : m i = r := by omega
    refine ⟨by omega, ?_⟩
    rw [← hmr] at h'
    exact xcancel _ h'
  have hc3 : ∀ i, pm0 i = pp0 i * (P0 i)⁻¹ * Pl i * L i := by
    intro i
    have h := congrArg PowerSeries.constantCoeff (key i).2
    rw [map_mul, map_mul, ccr, hR0, hpm0, mul_one, mul_one, map_mul, map_mul, gcc _ _ _ hR0, hrP,
      PowerSeries.constantCoeff_C, mul_one, ← Units.val_mul] at h
    have h2 := Units.ext h
    rw [h2]; simp
  have hAmR : ∀ i, Am i = R i := by
    refine uniq c hcd (fun j => (q j)⁻¹) hdeti pm _ Am R
      (fun i => by rw [hpm0]; exact (pm0 i).isUnit) hAm0 hR0 hGm (fun i => ?_)
    rw [hc3 i]
    exact (key i).2
  have hneg : ∀ i, coeffZneg (Am i) (-((A i).natDegree : ℤ)) = (((AL i)⁻¹ : Sˣ) : S) := by
    intro i
    unfold coeffZneg
    rw [if_pos (by omega), hAmR, hRc]
    simp [hA0]
  refine ⟨fun i => (key i).1, ?_, ?_, ?_, hneg, ?_, ?_⟩
  · intro t' ht'
    have hz : (Matrix.of fun i j : I => (c j i : ℚ)).mulVec
        (fun j => t' j - ((A j).natDegree : ℚ)) = 0 := by
      funext i
      change ∑ j, (c j i : ℚ) * (t' j - ((A j).natDegree : ℚ)) = 0
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [ht' i, ← (key i).1]
      push_cast
      ring
    have h0 := Matrix.eq_zero_of_mulVec_eq_zero hcdet hz
    intro i
    have := congrFun h0 i
    simp only [Pi.zero_apply] at this
    linarith
  · intro i k
    rw [hApA, Polynomial.coeff_coe]
  · intro i k hk
    rw [hApA, Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hk]
  · intro i k
    rw [hneg]
    unfold coeffZneg coeffZpos
    rw [hAmR, hRc, hApA, Polynomial.coeff_coe]
    by_cases h1 : k ≤ 0
    · rw [if_pos h1]
      by_cases h2 : 0 ≤ k + ((A i).natDegree : ℤ)
      · rw [if_pos h2, if_pos (by omega)]
        congr 2
        omega
      · rw [if_neg h2, if_neg (by omega)]
    · rw [if_neg h1, if_pos (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  · intro i
    simp only [hApA, Polynomial.coeff_coe, hAL, hPl, hP0]
    have hu : Pl i * pp0 i * ∏ j ∈ Finset.univ.filter (fun j => c j i < 0),
        (AL j * q j ^ (A j).natDegree) ^ (c j i).natAbs =
        P0 i * pm0 i * (AL i * q i ^ (A i).natDegree) ^ 2 := by
      rw [hc3 i]
      simp only [L, leadFactor]
      generalize (∏ j ∈ Finset.univ.filter (fun j => c j i < 0),
        (AL j * q j ^ (A j).natDegree) ^ (c j i).natAbs) = Z
      generalize (AL i * q i ^ (A i).natDegree) ^ 2 = Y
      calc Pl i * pp0 i * Z = (P0 i * (P0 i)⁻¹) * (Y⁻¹ * Y) * (Pl i * pp0 i * Z) := by simp
        _ = _ := by ac_rfl
    have := congrArg (Units.val) hu
    simpa only [Units.val_mul, Units.coe_prod, Units.val_pow_eq_pow_val] using this
