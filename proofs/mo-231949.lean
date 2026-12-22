import OMAStatements.S_mo_231949
import Mathlib

namespace OMA.Proof_mo_231949

open Polynomial PowerSeries

private lemma powerSeries_decomp {R : Type*} [CommRing R] (g : PowerSeries R) (e : ℕ) :
    g = (∑ i ∈ Finset.range e, PowerSeries.C (PowerSeries.coeff i g) * PowerSeries.X ^ i) +
      PowerSeries.X ^ e * PowerSeries.mk (fun k => PowerSeries.coeff (k + e) g) := by
  ext n
  rw [map_add, map_sum, PowerSeries.coeff_X_pow_mul']
  by_cases hne : e ≤ n
  · have hsum :
        (∑ i ∈ Finset.range e,
          PowerSeries.coeff n (PowerSeries.C (PowerSeries.coeff i g) * PowerSeries.X ^ i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      rw [PowerSeries.coeff_C_mul_X_pow, if_neg (by omega)]
    rw [hsum, zero_add, if_pos hne, PowerSeries.coeff_mk, Nat.sub_add_cancel hne]
  · have hlt : n < e := Nat.lt_of_not_ge hne
    rw [if_neg hne, add_zero]
    rw [Finset.sum_eq_single n]
    · rw [PowerSeries.coeff_C_mul_X_pow, if_pos rfl]
    · intro i _ hne'
      rw [PowerSeries.coeff_C_mul_X_pow, if_neg (Ne.symm hne')]
    · intro hn
      exact absurd (Finset.mem_range.mpr hlt) hn

private lemma coeff_mem_of_mem_map_C {R : Type*} [CommRing R] (m : Ideal R)
    {w : PowerSeries R} (hw : w ∈ Ideal.map PowerSeries.C m) :
    ∀ n : ℕ, PowerSeries.coeff n w ∈ m := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨r, hr, rfl⟩ n
    rw [PowerSeries.coeff_C]
    split_ifs
    · exact hr
    · exact m.zero_mem
  · intro n
    simp [m.zero_mem]
  · intro x y _ _ hx hy n
    rw [map_add]
    exact m.add_mem (hx n) (hy n)
  · intro p x _ hx n
    rw [smul_eq_mul, PowerSeries.coeff_mul]
    exact m.sum_mem fun ij _ => m.mul_mem_left _ (hx ij.2)

private lemma mul_mem_smul_top {R : Type*} [CommRing R] {f : PowerSeries R} (m : Ideal R)
    (y : PowerSeries R ⧸ Ideal.span {f}) {z : PowerSeries R ⧸ Ideal.span {f}}
    (hz : z ∈ m • (⊤ : Submodule R (PowerSeries R ⧸ Ideal.span {f}))) :
    y * z ∈ m • (⊤ : Submodule R (PowerSeries R ⧸ Ideal.span {f})) := by
  refine Submodule.smul_induction_on hz ?_ ?_
  · intro r hr z' _
    rw [mul_smul_comm]
    exact Submodule.smul_mem_smul hr trivial
  · intro z₁ z₂ h₁ h₂
    rw [mul_add]
    exact Submodule.add_mem _ h₁ h₂

private lemma mk_mem_smul_top_of_mem_map_C {R : Type*} [CommRing R] {f : PowerSeries R}
    (m : Ideal R) {w : PowerSeries R} (hw : w ∈ Ideal.map PowerSeries.C m) :
    Ideal.Quotient.mk (Ideal.span {f}) w ∈
      m • (⊤ : Submodule R (PowerSeries R ⧸ Ideal.span {f})) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨r, hr, rfl⟩
    have h1 : Ideal.Quotient.mk (Ideal.span {f}) (PowerSeries.C r) =
        r • (1 : PowerSeries R ⧸ Ideal.span {f}) := by
      change (Ideal.Quotient.mkₐ R (Ideal.span {f})) (algebraMap R (PowerSeries R) r) = _
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    rw [h1]
    exact Submodule.smul_mem_smul hr trivial
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro p x _ hx
    rw [smul_eq_mul, map_mul]
    exact mul_mem_smul_top m _ hx

private lemma mk_mem_smul_top_of_mem_sup {R : Type*} [CommRing R] {f : PowerSeries R}
    (m : Ideal R) {u : PowerSeries R} (hu : u ∈ Ideal.span {f} ⊔ Ideal.map PowerSeries.C m) :
    Ideal.Quotient.mk (Ideal.span {f}) u ∈
      m • (⊤ : Submodule R (PowerSeries R ⧸ Ideal.span {f})) := by
  rw [Submodule.mem_sup] at hu
  rcases hu with ⟨a, ha, w, hw, rfl⟩
  rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add]
  exact mk_mem_smul_top_of_mem_map_C m hw

private lemma mk_C_mul_eq_smul {R : Type*} [CommRing R] {f : PowerSeries R}
    (r : R) (g : PowerSeries R) :
    Ideal.Quotient.mk (Ideal.span {f}) (PowerSeries.C r * g) =
      r • Ideal.Quotient.mk (Ideal.span {f}) g := by
  rw [map_mul]
  change (Ideal.Quotient.mkₐ R (Ideal.span {f})) (algebraMap R (PowerSeries R) r) * _ = _
  rw [AlgHom.commutes, ← Algebra.smul_def]

private lemma mk_coe_poly_eq_aeval {R : Type*} [CommRing R] {K : Type*} [Field K]
    (π : R →+* K) (I_m : Ideal (PowerSeries R))
    (toA : K →+* (PowerSeries R ⧸ I_m))
    (htoA : ∀ r : R, toA (π r) = Ideal.Quotient.mk I_m (PowerSeries.C r))
    (H : Polynomial R) :
    let _ : Algebra K (PowerSeries R ⧸ I_m) := toA.toAlgebra
    Ideal.Quotient.mk I_m (H : PowerSeries R) =
      Polynomial.aeval (Ideal.Quotient.mk I_m PowerSeries.X) (H.map π) := by
  let _ : Algebra K (PowerSeries R ⧸ I_m) := toA.toAlgebra
  induction H using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.coe_add, map_add, Polynomial.map_add, hp, hq]
  | monomial n r =>
    simp only [Polynomial.coe_monomial, Polynomial.map_monomial, Polynomial.aeval_monomial]
    have hmon : PowerSeries.monomial n r = PowerSeries.C r * PowerSeries.X ^ n := by
      ext k
      rw [PowerSeries.coeff_monomial, PowerSeries.coeff_C_mul_X_pow]
    rw [hmon, map_mul, map_pow]
    change _ = toA (π r) * (Ideal.Quotient.mk I_m PowerSeries.X) ^ n
    rw [htoA r]

private lemma exists_order_at_field {R : Type*} [CommRing R] (f : PowerSeries R)
    (s : ℕ) (v : Fin s → PowerSeries R ⧸ Ideal.span {f})
    (hv : Submodule.span R (Set.range v) = ⊤)
    (m : Ideal R) [m.IsMaximal]
    (K : Type*) [Field K] (π : R →+* K) (hπ_surj : Function.Surjective π)
    (hπ_ker : ∀ r : R, π r = 0 ↔ r ∈ m)
    (toA : K →+* (PowerSeries R ⧸ (Ideal.span {f} ⊔ Ideal.map PowerSeries.C m)))
    (htoA : ∀ r : R, toA (π r) =
      Ideal.Quotient.mk (Ideal.span {f} ⊔ Ideal.map PowerSeries.C m) (PowerSeries.C r)) :
    ∃ e ≤ s,
      (PowerSeries.X : PowerSeries R) ^ e ∈ Ideal.span {f} ⊔ Ideal.map PowerSeries.C m ∧
      (∀ i < e, PowerSeries.coeff i f ∈ m) ∧
      PowerSeries.coeff e f ∉ m := by
  classical
  let I_m : Ideal (PowerSeries R) := Ideal.span {f} ⊔ Ideal.map PowerSeries.C m
  let A := PowerSeries R ⧸ I_m
  let _ : Algebra K A := toA.toAlgebra
  by_cases htriv : Subsingleton A
  · refine ⟨0, Nat.zero_le s, ?_, ?_, ?_⟩
    · rw [pow_zero]
      have h10 : (Ideal.Quotient.mk I_m 1 : A) = 0 := Subsingleton.elim _ _
      exact Ideal.Quotient.eq_zero_iff_mem.mp h10
    · intro i hi
      omega
    · intro h0
      have h10 : (Ideal.Quotient.mk I_m 1 : A) = 0 := Subsingleton.elim _ _
      have hmem : (1 : PowerSeries R) ∈ I_m := Ideal.Quotient.eq_zero_iff_mem.mp h10
      rw [Submodule.mem_sup] at hmem
      rcases hmem with ⟨u, hu, w, hw, huw⟩
      rw [Ideal.mem_span_singleton] at hu
      rcases hu with ⟨g, rfl⟩
      have hcoeff : PowerSeries.constantCoeff (f * g + w) = 1 := by
        rw [huw]
        simp
      rw [map_add, map_mul] at hcoeff
      have hfg : PowerSeries.constantCoeff f * PowerSeries.constantCoeff g ∈ m := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]
        exact m.mul_mem_right _ h0
      have hw0 : PowerSeries.constantCoeff w ∈ m := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]
        exact coeff_mem_of_mem_map_C m hw 0
      have h1m : (1 : R) ∈ m := hcoeff ▸ m.add_mem hfg hw0
      exact Ideal.IsMaximal.ne_top ‹m.IsMaximal› (Ideal.eq_top_of_isUnit_mem m h1m isUnit_one)
  · rw [not_subsingleton_iff_nontrivial] at htriv
    let vLift : Fin s → PowerSeries R := fun i => (Ideal.Quotient.mk_surjective (v i)).choose
    have hvLift : ∀ i, Ideal.Quotient.mk (Ideal.span {f}) (vLift i) = v i :=
      fun i => (Ideal.Quotient.mk_surjective (v i)).choose_spec
    have hspanA : Submodule.span K (Set.range (fun i : Fin s => Ideal.Quotient.mk I_m (vLift i))) = ⊤ := by
      rw [eq_top_iff]
      intro a _
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
      have hmem : Ideal.Quotient.mk (Ideal.span {f}) g ∈ Submodule.span R (Set.range v) := by
        rw [hv]; trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      rcases hmem with ⟨c, hc⟩
      have hdiff : g - ∑ i : Fin s, PowerSeries.C (c i) * vLift i ∈ Ideal.span {f} := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum, sub_eq_zero]
        rw [← hc]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mk_C_mul_eq_smul, hvLift i]
      have hdiff' : Ideal.Quotient.mk I_m g =
          ∑ i : Fin s, (π (c i)) • Ideal.Quotient.mk I_m (vLift i) := by
        have h0 : Ideal.Quotient.mk I_m (g - ∑ i : Fin s, PowerSeries.C (c i) * vLift i) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left hdiff)
        rw [map_sub, map_sum, sub_eq_zero] at h0
        rw [h0]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul]
        change Ideal.Quotient.mk I_m (PowerSeries.C (c i)) * _ = toA (π (c i)) * _
        rw [htoA (c i)]
      rw [hdiff']
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have : Module.Finite K A :=
      Module.Finite.of_fg_top (Submodule.fg_def.mpr ⟨_, Set.finite_range _, hspanA⟩)
    have hfinrank : Module.finrank K A ≤ s := by
      have h1 : Module.finrank K (⊤ : Submodule K A) ≤ s := by
        rw [← hspanA]
        calc Module.finrank K (Submodule.span K (Set.range fun i : Fin s => Ideal.Quotient.mk I_m (vLift i)))
            ≤ (Finset.image (fun i : Fin s => Ideal.Quotient.mk I_m (vLift i)) Finset.univ).card := by
              simpa [Set.toFinset_range] using
                (finrank_span_le_card (R := K) (s := Set.range fun i : Fin s => Ideal.Quotient.mk I_m (vLift i)))
          _ ≤ Finset.univ.card := Finset.card_image_le
          _ = s := by simp
      simpa using h1
    let xbar : A := Ideal.Quotient.mk I_m PowerSeries.X
    have hx_int : IsIntegral K xbar := Algebra.IsIntegral.isIntegral xbar
    let q : Polynomial K := minpoly K xbar
    have hq_monic : q.Monic := minpoly.monic hx_int
    have hq_ne : q ≠ 0 := hq_monic.ne_zero
    let e : ℕ := q.natTrailingDegree
    have he_le_deg : e ≤ q.natDegree := Polynomial.natTrailingDegree_le_natDegree q
    let hpoly : Polynomial K :=
      ∑ i ∈ Finset.range (q.natDegree + 1 - e),
        Polynomial.C (q.coeff (i + e)) * Polynomial.X ^ i
    have hq_eq : q = Polynomial.X ^ e * hpoly := by
      ext n
      rw [Polynomial.coeff_X_pow_mul']
      by_cases hne : e ≤ n
      · rw [if_pos hne]
        simp only [hpoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow]
        by_cases hnd : n ≤ q.natDegree
        · rw [Finset.sum_eq_single (n - e)]
          · rw [if_pos rfl, mul_one, Nat.sub_add_cancel hne]
          · intro i _ hi
            rw [if_neg (Ne.symm hi), mul_zero]
          · intro hn
            exact absurd (Finset.mem_range.mpr (by omega)) hn
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          symm
          apply Finset.sum_eq_zero
          intro i hi
          rw [Finset.mem_range] at hi
          rw [if_neg (by omega), mul_zero]
      · rw [if_neg hne]
        exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (not_le.mp hne)
    have hh0_ne : hpoly.coeff 0 ≠ 0 := by
      have hcoeff0 : hpoly.coeff 0 = q.coeff e := by
        simp only [hpoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro i _ hi
          rw [if_neg (Ne.symm hi), mul_zero]
        · intro h0
          exact absurd (Finset.mem_range.mpr (by omega)) h0
      rw [hcoeff0]
      exact Polynomial.coeff_natTrailingDegree_eq_zero.not.mpr hq_ne
    let h' : Polynomial K := Polynomial.C (hpoly.coeff 0)⁻¹ * hpoly
    have hh'0 : h'.coeff 0 = 1 := by
      simp [h', inv_mul_cancel₀ hh0_ne]
    let H : Polynomial R :=
      1 + ∑ i ∈ Finset.range h'.natDegree,
        Polynomial.C (hπ_surj (h'.coeff (i + 1))).choose *
          Polynomial.X ^ (i + 1)
    have hH0 : H.coeff 0 = 1 := by
      simp only [H, Polynomial.coeff_add, Polynomial.coeff_one_zero,
        Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hzero : (∑ i ∈ Finset.range h'.natDegree,
          (hπ_surj (h'.coeff (i + 1))).choose *
            if 0 = i + 1 then (1 : R) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        simp
      rw [hzero, add_zero]
    have hH_map : H.map π = h' := by
      ext n
      rw [Polynomial.coeff_map]
      cases n with
      | zero =>
        rw [hH0, map_one, hh'0]
      | succ j =>
        simp only [H, Polynomial.coeff_add, Polynomial.coeff_one,
          Nat.succ_ne_zero, if_false, zero_add, Polynomial.finsetSum_coeff,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hj : j < h'.natDegree
        · rw [Finset.sum_eq_single j]
          · simp [(hπ_surj (h'.coeff (j + 1))).choose_spec]
          · intro i _ hij
            rw [if_neg (by omega), mul_zero]
          · intro hjm
            exact absurd (Finset.mem_range.mpr hj) hjm
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          have hzero : (∑ i ∈ Finset.range h'.natDegree,
              (hπ_surj (h'.coeff (i + 1))).choose *
                if j + 1 = i + 1 then (1 : R) else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro i hi
            rw [Finset.mem_range] at hi
            rw [if_neg (by omega), mul_zero]
          rw [hzero, map_zero]
    have hunitH : IsUnit (H : PowerSeries R) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe, hH0]
      exact isUnit_one
    have hunit_eval : IsUnit (Polynomial.aeval xbar h') := by
      have heq := mk_coe_poly_eq_aeval π I_m toA htoA H
      rw [hH_map] at heq
      rw [← heq]
      exact hunitH.map (Ideal.Quotient.mk I_m)
    have hxbar_pow : xbar ^ e = 0 := by
      have h0 : Polynomial.aeval xbar (Polynomial.X ^ e * h') = 0 := by
        have hmul : Polynomial.X ^ e * h' = Polynomial.C (hpoly.coeff 0)⁻¹ * q := by
          rw [hq_eq]
          simp only [h']
          ring
        rw [hmul, map_mul, minpoly.aeval K xbar, mul_zero]
      rw [map_mul, map_pow, Polynomial.aeval_X] at h0
      exact hunit_eval.mul_left_eq_zero.mp h0
    have hli : LinearIndependent K (fun i : Fin e => xbar ^ (i : ℕ)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      by_contra hci
      let p : Polynomial K := ∑ j : Fin e, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)
      have hp_coeff : ∀ n : ℕ, p.coeff n = if h : n < e then c ⟨n, h⟩ else 0 := by
        intro n
        simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hn : n < e
        · rw [dif_pos hn, Finset.sum_eq_single ⟨n, hn⟩]
          · simp
          · intro j _ hj
            rw [if_neg (fun h => hj (Fin.ext h.symm)), mul_zero]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        · rw [dif_neg hn]
          apply Finset.sum_eq_zero
          intro j _
          rw [if_neg (by omega), mul_zero]
      have hp_ne : p ≠ 0 := by
        intro hp0
        have := hp_coeff i.1
        rw [hp0, Polynomial.coeff_zero, dif_pos i.2] at this
        exact hci this.symm
      have hp_eval : Polynomial.aeval xbar p = 0 := by
        simp only [p, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
        simpa [Algebra.smul_def] using hc
      have hdvd : q ∣ p := minpoly.dvd K xbar hp_eval
      have hdeg_le : q.natDegree ≤ p.natDegree := Polynomial.natDegree_le_of_dvd hdvd hp_ne
      have hp_deg_lt : p.natDegree < e := by
        have hle : p.natDegree ≤ e - 1 := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro n hn
          rw [hp_coeff, dif_neg (by omega)]
        have he_pos : 0 < e := Nat.pos_of_ne_zero (by intro h0; exact absurd i.2 (by omega))
        omega
      omega
    have he_le_s : e ≤ s := by
      calc e = Fintype.card (Fin e) := (Fintype.card_fin e).symm
        _ ≤ Module.finrank K A := hli.fintype_card_le_finrank
        _ ≤ s := hfinrank
    have hXe_mem : (PowerSeries.X : PowerSeries R) ^ e ∈ I_m := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow]
      exact hxbar_pow
    have hcoeff_lt : ∀ i < e, PowerSeries.coeff i f ∈ m := by
      intro i hi
      have hf_eq := powerSeries_decomp f e
      have hf0 : Ideal.Quotient.mk I_m f = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left (Ideal.subset_span rfl))
      rw [hf_eq, map_add, map_sum, map_mul, map_pow] at hf0
      have htail : (Ideal.Quotient.mk I_m PowerSeries.X) ^ e *
          Ideal.Quotient.mk I_m (PowerSeries.mk fun k => PowerSeries.coeff (k + e) f) = 0 := by
        change xbar ^ e * _ = 0
        rw [hxbar_pow, zero_mul]
      rw [htail, add_zero] at hf0
      have hsum_fin : (∑ j : Fin e,
          (π (PowerSeries.coeff (j : ℕ) f)) • xbar ^ (j : ℕ)) = 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun j => (π (PowerSeries.coeff j f)) • xbar ^ j)]
        rw [← hf0]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, map_pow]
        change toA (π (PowerSeries.coeff j f)) * _ = _
        rw [htoA]
      have hzero := (Fintype.linearIndependent_iff.mp hli)
        (fun j : Fin e => π (PowerSeries.coeff (j : ℕ) f)) hsum_fin ⟨i, hi⟩
      exact (hπ_ker _).mp hzero
    have hcoeff_e : PowerSeries.coeff e f ∉ m := by
      intro hce
      have hmem := hXe_mem
      rw [Submodule.mem_sup] at hmem
      rcases hmem with ⟨u, hu, w, hw, huw⟩
      rw [Ideal.mem_span_singleton] at hu
      rcases hu with ⟨g, rfl⟩
      have hceq : PowerSeries.coeff e (f * g + w) = 1 := by
        rw [huw]
        simp
      rw [map_add] at hceq
      have hfg : PowerSeries.coeff e (f * g) ∈ m := by
        rw [PowerSeries.coeff_mul]
        refine m.sum_mem fun ij hij => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
        have hfi : PowerSeries.coeff ij.1 f ∈ m := by
          by_cases hlt : ij.1 < e
          · exact hcoeff_lt ij.1 hlt
          · have heq : ij.1 = e := by omega
            rw [heq]; exact hce
        exact m.mul_mem_right _ hfi
      have hwe : PowerSeries.coeff e w ∈ m := coeff_mem_of_mem_map_C m hw e
      have h1m : (1 : R) ∈ m := hceq ▸ m.add_mem hfg hwe
      exact Ideal.IsMaximal.ne_top ‹m.IsMaximal› (Ideal.eq_top_of_isUnit_mem m h1m isUnit_one)
    exact ⟨e, he_le_s, hXe_mem, hcoeff_lt, hcoeff_e⟩

private lemma exists_order_at_maximal {R : Type*} [CommRing R] (f : PowerSeries R)
    (s : ℕ) (v : Fin s → PowerSeries R ⧸ Ideal.span {f})
    (hv : Submodule.span R (Set.range v) = ⊤)
    (m : Ideal R) [m.IsMaximal] :
    ∃ e ≤ s,
      (PowerSeries.X : PowerSeries R) ^ e ∈ Ideal.span {f} ⊔ Ideal.map PowerSeries.C m ∧
      (∀ i < e, PowerSeries.coeff i f ∈ m) ∧
      PowerSeries.coeff e f ∉ m := by
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  let I_m : Ideal (PowerSeries R) := Ideal.span {f} ⊔ Ideal.map PowerSeries.C m
  let toA : (R ⧸ m) →+* (PowerSeries R ⧸ I_m) :=
    Ideal.Quotient.lift m ((Ideal.Quotient.mk I_m).comp PowerSeries.C) (by
      intro r hr
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hr))
  exact exists_order_at_field f s v hv m (R ⧸ m) (Ideal.Quotient.mk m)
    Ideal.Quotient.mk_surjective (fun r => Ideal.Quotient.eq_zero_iff_mem)
    toA (fun r => rfl)

private noncomputable def polyEval {R : Type*} [CommRing R] (f : PowerSeries R) (s : ℕ) :
    (Fin s → R) →ₗ[R] (PowerSeries R ⧸ Ideal.span {f}) where
  toFun c := ∑ i : Fin s, c i • (Ideal.Quotient.mk (Ideal.span {f}) PowerSeries.X) ^ (i : ℕ)
  map_add' c₁ c₂ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r c := by simp [Finset.smul_sum, mul_smul]

private lemma coe_poly_sum {R : Type*} [CommRing R] {ι : Type*} (t : Finset ι)
    (p : ι → Polynomial R) :
    ((∑ i ∈ t, p i : Polynomial R) : PowerSeries R) = ∑ i ∈ t, (p i : PowerSeries R) := by
  change Polynomial.coeToPowerSeries.ringHom (∑ i ∈ t, p i) =
    ∑ i ∈ t, Polynomial.coeToPowerSeries.ringHom (p i)
  exact map_sum Polynomial.coeToPowerSeries.ringHom p t

private lemma polyEval_eq_mk {R : Type*} [CommRing R] (f : PowerSeries R) (s : ℕ)
    (c : Fin s → R) :
    polyEval f s c =
      Ideal.Quotient.mk (Ideal.span {f})
        ((∑ i : Fin s, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ) : Polynomial R) : PowerSeries R) := by
  rw [coe_poly_sum, map_sum]
  simp only [polyEval, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
    mk_C_mul_eq_smul, map_pow]

private lemma polyEval_surjective {R : Type*} [CommRing R] (f : PowerSeries R)
    (s : ℕ) (v : Fin s → PowerSeries R ⧸ Ideal.span {f})
    (hv : Submodule.span R (Set.range v) = ⊤) :
    Function.Surjective (polyEval f s) := by
  rw [← LinearMap.range_eq_top]
  set N := LinearMap.range (polyEval f s)
  by_contra hN
  let Q := (PowerSeries R ⧸ Ideal.span {f}) ⧸ N
  have hQ_fg : (⊤ : Submodule R Q).FG := by
    have hM_fg : (⊤ : Submodule R (PowerSeries R ⧸ Ideal.span {f})).FG :=
      Submodule.fg_def.mpr ⟨_, Set.finite_range _, hv⟩
    have htop : (⊤ : Submodule R Q) = Submodule.map N.mkQ ⊤ := by
      rw [Submodule.map_top, Submodule.range_mkQ]
    rw [htop]
    exact hM_fg.map N.mkQ
  have hQ_nt : Nontrivial Q := by
    have hex : ∃ y : PowerSeries R ⧸ Ideal.span {f}, y ∉ N := by
      by_contra hall
      apply hN
      rw [eq_top_iff]
      intro y _
      by_contra hy
      exact hall ⟨y, hy⟩
    obtain ⟨y, hy⟩ := hex
    refine ⟨N.mkQ y, 0, ?_⟩
    intro h0
    exact hy ((Submodule.Quotient.mk_eq_zero N).mp h0)
  have hann_ne : Module.annihilator R Q ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ Module.annihilator R Q := by rw [htop]; trivial
    rw [Module.mem_annihilator] at h1
    obtain ⟨q₁, q₂, hne⟩ := exists_pair_ne Q
    have hq1 : q₁ = 0 := by simpa using h1 q₁
    have hq2 : q₂ = 0 := by simpa using h1 q₂
    exact hne (hq1.trans hq2.symm)
  obtain ⟨m, hm_max, hm_ann⟩ := Ideal.exists_le_maximal _ hann_ne
  obtain ⟨e, he_le, hXe_mem, _, _⟩ := exists_order_at_maximal f s v hv m
  have htop_le : (⊤ : Submodule R Q) ≤ m • (⊤ : Submodule R Q) := by
    intro q _
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective N q
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hg := powerSeries_decomp g e
    let c : Fin s → R := fun i => if (i : ℕ) < e then PowerSeries.coeff (i : ℕ) g else 0
    have hpart1 : Ideal.Quotient.mk (Ideal.span {f})
        (∑ i ∈ Finset.range e, PowerSeries.C (PowerSeries.coeff i g) * PowerSeries.X ^ i) =
        polyEval f s c := by
      rw [map_sum]
      change _ = ∑ i : Fin s, c i • (Ideal.Quotient.mk (Ideal.span {f}) PowerSeries.X) ^ (i : ℕ)
      rw [Fin.sum_univ_eq_sum_range
        (fun i => (if i < e then PowerSeries.coeff i g else 0) •
          (Ideal.Quotient.mk (Ideal.span {f}) PowerSeries.X) ^ i)]
      symm
      rw [← Finset.sum_subset (Finset.range_mono he_le)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [if_pos (Finset.mem_range.mp hi), mk_C_mul_eq_smul, map_pow]
      · intro i _ hi
        rw [if_neg (by simpa [Finset.mem_range] using hi), zero_smul]
    have hpart2 : Ideal.Quotient.mk (Ideal.span {f})
        (PowerSeries.X ^ e * PowerSeries.mk (fun k => PowerSeries.coeff (k + e) g)) ∈
        m • (⊤ : Submodule R (PowerSeries R ⧸ Ideal.span {f})) := by
      refine mk_mem_smul_top_of_mem_sup m ?_
      exact Ideal.mul_mem_right _ _ hXe_mem
    have hdecomp : Ideal.Quotient.mk (Ideal.span {f}) g =
        polyEval f s c +
        Ideal.Quotient.mk (Ideal.span {f})
          (PowerSeries.X ^ e * PowerSeries.mk (fun k => PowerSeries.coeff (k + e) g)) := by
      conv_lhs => rw [hg]
      rw [map_add, hpart1]
    have hq_eq : N.mkQ (Ideal.Quotient.mk (Ideal.span {f}) g) =
        N.mkQ (Ideal.Quotient.mk (Ideal.span {f})
          (PowerSeries.X ^ e * PowerSeries.mk (fun k => PowerSeries.coeff (k + e) g))) := by
      rw [hdecomp, map_add]
      have h0 : N.mkQ (polyEval f s c) = 0 :=
        (Submodule.Quotient.mk_eq_zero N).mpr ⟨c, rfl⟩
      rw [h0, zero_add]
    change N.mkQ (Ideal.Quotient.mk (Ideal.span {f}) g) ∈ m • (⊤ : Submodule R Q)
    rw [hq_eq]
    have hmap : N.mkQ '' (m • (⊤ : Submodule R (PowerSeries R ⧸ Ideal.span {f})) : Set _) ⊆
        (m • (⊤ : Submodule R Q) : Set _) := by
      rintro _ ⟨z, hz, rfl⟩
      refine Submodule.smul_induction_on hz ?_ ?_
      · intro r hr z' _
        rw [map_smul]
        exact Submodule.smul_mem_smul hr trivial
      · intro z₁ z₂ h₁ h₂
        rw [map_add]
        exact Submodule.add_mem _ h₁ h₂
    exact hmap ⟨_, hpart2, rfl⟩
  obtain ⟨r, hr_sub, hr_ann⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m ⊤ hQ_fg htop_le
  have hr_mem : r ∈ m := hm_ann (Module.mem_annihilator.mpr fun q => hr_ann q trivial)
  have h1m : (1 : R) ∈ m := by
    have hsub := m.sub_mem hr_mem hr_sub
    simpa using hsub
  exact hm_max.ne_top (Ideal.eq_top_of_isUnit_mem m h1m isUnit_one)

private lemma exists_preimage_mem_ideal_of_mem_smul_top {R : Type*} [CommRing R]
    {f : PowerSeries R} {s : ℕ} (hsurj : Function.Surjective (polyEval f s))
    (m : Ideal R) {y : PowerSeries R ⧸ Ideal.span {f}}
    (hy : y ∈ m • (⊤ : Submodule R (PowerSeries R ⧸ Ideal.span {f}))) :
    ∃ w : Fin s → R, (∀ i, w i ∈ m) ∧ polyEval f s w = y := by
  refine Submodule.smul_induction_on hy ?_ ?_
  · intro r hr z _
    obtain ⟨u, hu⟩ := hsurj z
    refine ⟨r • u, fun i => m.mul_mem_right _ hr, ?_⟩
    rw [map_smul, hu]
  · intro y₁ y₂ ⟨w₁, hw₁, heq₁⟩ ⟨w₂, hw₂, heq₂⟩
    refine ⟨w₁ + w₂, fun i => m.add_mem (hw₁ i) (hw₂ i), ?_⟩
    rw [map_add, heq₁, heq₂]

private lemma degree_sum_lt_of_forall_lt {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (t : Finset ι) (p : ι → Polynomial R) (d : ℕ)
    (h : ∀ i ∈ t, (p i).degree < (d : WithBot ℕ)) :
    (∑ i ∈ t, p i).degree < (d : WithBot ℕ) := by
  induction t using Finset.induction_on with
  | empty =>
    simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt (h a (Finset.mem_insert_self a t))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma degree_C_mul_lt_of_lt {R : Type*} [CommRing R] (r : R) (p : Polynomial R) (d : ℕ)
    (hp : p.degree < (d : WithBot ℕ)) :
    (Polynomial.C r * p).degree < (d : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero] at hp ⊢
  intro m hm
  rw [Polynomial.coeff_C_mul, hp m hm, mul_zero]

private lemma degree_fin_sum_lt {R : Type*} [CommRing R] {s : ℕ} (b : Fin s → R) :
    (∑ i : Fin s, Polynomial.C (b i) * Polynomial.X ^ (i : ℕ)).degree < (s : WithBot ℕ) := by
  classical
  refine degree_sum_lt_of_forall_lt Finset.univ _ s fun i _ => ?_
  refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le i.1 (b i)) ?_
  exact WithBot.coe_lt_coe.mpr i.2

private lemma main_proof (R : Type*) [CommRing R] (f : PowerSeries R)
    (hfin : Module.Finite R (PowerSeries R ⧸ Ideal.span {f}))
    (_hflat : Module.Flat R (PowerSeries R ⧸ Ideal.span {f})) :
    ∃ α : Polynomial R, α.Monic ∧ Ideal.span {f} = Ideal.span {(α : PowerSeries R)} := by
  classical
  by_cases hsub : Subsingleton R
  · refine ⟨1, Polynomial.monic_one, ?_⟩
    have : Subsingleton (PowerSeries R) := by
      refine ⟨fun a b => ?_⟩
      ext n
      exact Subsingleton.elim _ _
    exact Subsingleton.elim _ _
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨s, v, hv⟩ := Module.Finite.exists_fin (R := R) (M := PowerSeries R ⧸ Ideal.span {f})
    have hsurj : Function.Surjective (polyEval f s) := polyEval_surjective f s v hv
    obtain ⟨c, hc⟩ := hsurj (-Ideal.Quotient.mk (Ideal.span {f}) (PowerSeries.X ^ s))
    let α₀ : Polynomial R :=
      Polynomial.X ^ s + ∑ i : Fin s, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
    have hα₀_monic : α₀.Monic := by
      refine Polynomial.Monic.add_of_left (Polynomial.monic_X_pow s) ?_
      rw [Polynomial.degree_X_pow]
      exact degree_fin_sum_lt c
    have hα₀_deg : α₀.degree = (s : WithBot ℕ) := by
      rw [Polynomial.degree_add_eq_left_of_degree_lt]
      · exact Polynomial.degree_X_pow s
      · rw [Polynomial.degree_X_pow]
        exact degree_fin_sum_lt c
    have hα₀_mem : (α₀ : PowerSeries R) ∈ Ideal.span {f} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simp only [α₀, Polynomial.coe_add, Polynomial.coe_pow, Polynomial.coe_X, map_add]
      rw [← polyEval_eq_mk, hc, add_neg_cancel]
    rw [Ideal.mem_span_singleton] at hα₀_mem
    obtain ⟨g, hg⟩ := hα₀_mem
    let S : Set R :=
      { r : R | ∃ (b : Fin s → R) (q : PowerSeries R),
          ((∑ i : Fin s, Polynomial.C (b i) * Polynomial.X ^ (i : ℕ) : Polynomial R) : PowerSeries R) =
            f * q ∧ PowerSeries.coeff 0 q = r }
    let J : Ideal R := Ideal.span (insert (PowerSeries.coeff 0 g) S)
    have hJ_top : J = ⊤ := by
      by_contra hJne
      obtain ⟨m, hm_max, hm_J⟩ := Ideal.exists_le_maximal J hJne
      obtain ⟨e, he_le, hXe_mem, hcoeff_lt, _⟩ := exists_order_at_maximal f s v hv m
      by_cases hes : e = s
      · have hcoeff_s : PowerSeries.coeff s (α₀ : PowerSeries R) = 1 := by
          rw [Polynomial.coeff_coe]
          simp only [α₀, Polynomial.coeff_add, Polynomial.coeff_X_pow_self,
            Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          have hsum0 : (∑ i : Fin s, c i * if s = (i : ℕ) then (1 : R) else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro i _
            rw [if_neg (by omega), mul_zero]
          rw [hsum0, add_zero]
        rw [hg] at hcoeff_s
        have hmem_m : PowerSeries.coeff s (f * g) ∈ m := by
          rw [PowerSeries.coeff_mul]
          refine m.sum_mem fun ij hij => ?_
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
          by_cases hlt : ij.1 < s
          · exact m.mul_mem_right _ (hcoeff_lt ij.1 (hes.symm ▸ hlt))
          · have hij2 : ij.2 = 0 := by omega
            rw [hij2]
            exact m.mul_mem_left _ (hm_J (Ideal.subset_span (Set.mem_insert _ _)))
        have h1m : (1 : R) ∈ m := hcoeff_s ▸ hmem_m
        exact hm_max.ne_top (Ideal.eq_top_of_isUnit_mem m h1m isUnit_one)
      · have he_lt : e < s := lt_of_le_of_ne he_le hes
        have hXe_smul : Ideal.Quotient.mk (Ideal.span {f}) (PowerSeries.X ^ e) ∈
            m • (⊤ : Submodule R (PowerSeries R ⧸ Ideal.span {f})) :=
          mk_mem_smul_top_of_mem_sup m hXe_mem
        obtain ⟨w, hw_mem, hw_eq⟩ := exists_preimage_mem_ideal_of_mem_smul_top hsurj m hXe_smul
        let b : Fin s → R := Pi.single (⟨e, he_lt⟩ : Fin s) (1 : R) - w
        have hb_ker : polyEval f s b = 0 := by
          rw [map_sub, hw_eq]
          have hsingle : polyEval f s (Pi.single (⟨e, he_lt⟩ : Fin s) (1 : R)) =
              Ideal.Quotient.mk (Ideal.span {f}) (PowerSeries.X ^ e) := by
            simp only [polyEval, LinearMap.coe_mk, AddHom.coe_mk]
            rw [Finset.sum_eq_single (⟨e, he_lt⟩ : Fin s)]
            · simp [map_pow]
            · intro i _ hi
              simp [Pi.single_eq_of_ne hi]
            · intro hmem
              exact absurd (Finset.mem_univ _) hmem
          rw [hsingle, sub_self]
        have hb_mem :
            ((∑ i : Fin s, Polynomial.C (b i) * Polynomial.X ^ (i : ℕ) : Polynomial R) : PowerSeries R) ∈
              Ideal.span {f} := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, ← polyEval_eq_mk, hb_ker]
        rw [Ideal.mem_span_singleton] at hb_mem
        obtain ⟨q, hq⟩ := hb_mem
        have hq0_mem : PowerSeries.coeff 0 q ∈ m :=
          hm_J (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨b, q, hq, rfl⟩))
        have hcoeff_be :
            PowerSeries.coeff e
              ((∑ i : Fin s, Polynomial.C (b i) * Polynomial.X ^ (i : ℕ) : Polynomial R) : PowerSeries R) =
              1 - w ⟨e, he_lt⟩ := by
          rw [Polynomial.coeff_coe]
          simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          rw [Finset.sum_eq_single (⟨e, he_lt⟩ : Fin s)]
          · simp [b]
          · intro i _ hi
            rw [if_neg (fun h => hi (Fin.ext h.symm)), mul_zero]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        rw [hq] at hcoeff_be
        have hfq_m : PowerSeries.coeff e (f * q) ∈ m := by
          rw [PowerSeries.coeff_mul]
          refine m.sum_mem fun ij hij => ?_
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
          by_cases hlt : ij.1 < e
          · exact m.mul_mem_right _ (hcoeff_lt ij.1 hlt)
          · have hij2 : ij.2 = 0 := by omega
            rw [hij2]
            exact m.mul_mem_left _ hq0_mem
        have hsub_m : 1 - w ⟨e, he_lt⟩ ∈ m := hcoeff_be ▸ hfq_m
        have h1m : (1 : R) ∈ m := by
          have := m.add_mem hsub_m (hw_mem ⟨e, he_lt⟩)
          simpa using this
        exact hm_max.ne_top (Ideal.eq_top_of_isUnit_mem m h1m isUnit_one)
    have h1J : (1 : R) ∈ J := by rw [hJ_top]; trivial
    rw [Ideal.mem_span_insert] at h1J
    rcases h1J with ⟨a₀, r, hrS, ha₀⟩
    rw [Submodule.mem_span_set] at hrS
    rcases hrS with ⟨l, hl_supp, hl_sum⟩
    let bOf : R → (Fin s → R) := fun x =>
      if hx : x ∈ S then hx.choose else 0
    let qOf : R → PowerSeries R := fun x =>
      if hx : x ∈ S then hx.choose_spec.choose else 0
    have hbq : ∀ x ∈ S,
        ((∑ i : Fin s, Polynomial.C (bOf x i) * Polynomial.X ^ (i : ℕ) : Polynomial R) : PowerSeries R) =
          f * qOf x ∧ PowerSeries.coeff 0 (qOf x) = x := by
      intro x hx
      simpa only [bOf, qOf, dif_pos hx] using hx.choose_spec.choose_spec
    let α : Polynomial R :=
      (Polynomial.X + Polynomial.C a₀) * α₀ +
        ∑ x ∈ l.support, Polynomial.C (l x) *
          (∑ i : Fin s, Polynomial.C (bOf x i) * Polynomial.X ^ (i : ℕ))
    let u : PowerSeries R :=
      (PowerSeries.X + PowerSeries.C a₀) * g +
        ∑ x ∈ l.support, PowerSeries.C (l x) * qOf x
    have hα_monic : α.Monic := by
      have hlead_monic : ((Polynomial.X + Polynomial.C a₀) * α₀).Monic :=
        (Polynomial.monic_X_add_C a₀).mul hα₀_monic
      have hα₀_natDeg : α₀.natDegree = s := Polynomial.natDegree_eq_of_degree_eq_some hα₀_deg
      have hlead_natDeg : ((Polynomial.X + Polynomial.C a₀) * α₀).natDegree = s + 1 := by
        rw [(Polynomial.monic_X_add_C a₀).natDegree_mul hα₀_monic,
          Polynomial.natDegree_X_add_C, hα₀_natDeg]
        omega
      have hlead_deg : ((Polynomial.X + Polynomial.C a₀) * α₀).degree = ((s + 1 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hlead_monic.ne_zero, hlead_natDeg]
      refine hlead_monic.add_of_left ?_
      rw [hlead_deg]
      refine degree_sum_lt_of_forall_lt l.support _ (s + 1) fun x _ => ?_
      refine degree_C_mul_lt_of_lt (l x) _ (s + 1) ?_
      exact lt_trans (degree_fin_sum_lt (bOf x)) (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self s))
    have hα_eq : (α : PowerSeries R) = f * u := by
      dsimp only [α, u]
      rw [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_X,
        Polynomial.coe_C, hg, coe_poly_sum, mul_add, Finset.mul_sum]
      congr 1
      · rw [mul_left_comm]
      · refine Finset.sum_congr rfl fun x hx => ?_
        have hxS : x ∈ S := hl_supp (Finset.mem_coe.mpr hx)
        rw [Polynomial.coe_mul, Polynomial.coe_C, (hbq x hxS).1, mul_left_comm]
    have hu_unit : IsUnit u := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      have hcu : PowerSeries.constantCoeff u = 1 := by
        simp only [u, map_add, map_mul, map_sum, PowerSeries.constantCoeff_X,
          PowerSeries.constantCoeff_C, zero_add]
        have h2 : (∑ x ∈ l.support, l x * PowerSeries.constantCoeff (qOf x)) = r := by
          rw [← hl_sum, Finsupp.sum]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxS : x ∈ S := hl_supp (Finset.mem_coe.mpr hx)
          rw [← PowerSeries.coeff_zero_eq_constantCoeff, (hbq x hxS).2, smul_eq_mul]
        rw [h2, ← PowerSeries.coeff_zero_eq_constantCoeff, ← ha₀]
      rw [hcu]
      exact isUnit_one
    refine ⟨α, hα_monic, ?_⟩
    rw [hα_eq, Ideal.span_singleton_mul_right_unit hu_unit]

end OMA.Proof_mo_231949

theorem OMA.solution : type_of% @OMA.S_mo_231949.main :=
  OMA.Proof_mo_231949.main_proof
