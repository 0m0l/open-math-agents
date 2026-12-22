import OMAReductions.R_Erdos101_erdos_101_R1_H2_R4_H2_R1_H2_R1_H1_R1
import Mathlib

open MvPolynomial

namespace Erdos101NormHelper

noncomputable def toC : MvPolynomial (Fin 2) ℝ →+* MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.map (algebraMap ℝ ℂ)

noncomputable def conjP : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.map (starRingEnd ℂ)

noncomputable def reP (F : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℝ :=
  ∑ m ∈ F.support, monomial m (F.coeff m).re

noncomputable def imP (F : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℝ :=
  ∑ m ∈ F.support, monomial m (F.coeff m).im

lemma coeff_reP (F : MvPolynomial (Fin 2) ℂ) (m : Fin 2 →₀ ℕ) :
    (reP F).coeff m = (F.coeff m).re := by
  classical
  simp only [reP, coeff_sum, coeff_monomial]
  by_cases hm : m ∈ F.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hbm; simp [hbm]
    · intro h; exact (h hm).elim
  · rw [Finset.sum_eq_zero]
    · have h0 : F.coeff m = 0 := notMem_support_iff.mp hm
      simp [h0]
    · intro b hb
      have hbm : b ≠ m := fun h => hm (h ▸ hb)
      simp [hbm]

lemma coeff_imP (F : MvPolynomial (Fin 2) ℂ) (m : Fin 2 →₀ ℕ) :
    (imP F).coeff m = (F.coeff m).im := by
  classical
  simp only [imP, coeff_sum, coeff_monomial]
  by_cases hm : m ∈ F.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hbm; simp [hbm]
    · intro h; exact (h hm).elim
  · rw [Finset.sum_eq_zero]
    · have h0 : F.coeff m = 0 := notMem_support_iff.mp hm
      simp [h0]
    · intro b hb
      have hbm : b ≠ m := fun h => hm (h ▸ hb)
      simp [hbm]

lemma eq_reP_add_I_imP (F : MvPolynomial (Fin 2) ℂ) :
    F = toC (reP F) + C Complex.I * toC (imP F) := by
  ext m
  simp only [coeff_add, coeff_C_mul, toC, coeff_map, coeff_reP, coeff_imP]
  apply Complex.ext <;> simp

lemma conjP_eq_reP_sub_I_imP (F : MvPolynomial (Fin 2) ℂ) :
    conjP F = toC (reP F) - C Complex.I * toC (imP F) := by
  ext m
  simp only [conjP, toC, coeff_sub, coeff_C_mul, coeff_map, coeff_reP, coeff_imP]
  apply Complex.ext <;> simp

lemma mul_conjP (F : MvPolynomial (Fin 2) ℂ) :
    F * conjP F = toC (reP F ^ 2 + imP F ^ 2) := by
  rw [conjP_eq_reP_sub_I_imP F]
  conv_lhs => arg 1; rw [eq_reP_add_I_imP F]
  simp only [map_add, map_pow]
  have hI : (C Complex.I : MvPolynomial (Fin 2) ℂ) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  linear_combination -(toC (imP F)) ^ 2 * hI

lemma conjP_toC (P : MvPolynomial (Fin 2) ℝ) : conjP (toC P) = toC P := by
  ext m
  simp [conjP, toC, coeff_map]

lemma conjP_conjP (F : MvPolynomial (Fin 2) ℂ) : conjP (conjP F) = F := by
  ext m
  simp [conjP, coeff_map]

lemma reP_toC (P : MvPolynomial (Fin 2) ℝ) : reP (toC P) = P := by
  ext m
  simp [coeff_reP, toC, coeff_map]

lemma reP_toC_mul (A : MvPolynomial (Fin 2) ℝ) (Q : MvPolynomial (Fin 2) ℂ) :
    reP (toC A * Q) = A * reP Q := by
  ext m
  simp only [coeff_reP, coeff_mul, toC, coeff_map]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp

lemma toC_injective : Function.Injective toC := by
  intro P Q h
  have := congrArg reP h
  simpa [reP_toC] using this

lemma dvd_of_toC_dvd {A B : MvPolynomial (Fin 2) ℝ} (h : toC A ∣ toC B) : A ∣ B := by
  rcases h with ⟨Q, hQ⟩
  refine ⟨reP Q, ?_⟩
  have := congrArg reP hQ
  rwa [reP_toC, reP_toC_mul] at this

lemma eq_C_of_isUnit {K : Type*} [Field K] {u : MvPolynomial (Fin 2) K} (hu : IsUnit u) :
    ∃ c : K, c ≠ 0 ∧ u = C c := by
  obtain ⟨hc0, hnil⟩ := MvPolynomial.isUnit_iff.mp hu
  refine ⟨u.coeff 0, hc0.ne_zero, ?_⟩
  ext m
  by_cases hm : m = 0
  · subst hm; simp
  · rw [coeff_C, if_neg (Ne.symm hm)]
    exact isNilpotent_iff_eq_zero.mp (hnil m hm)

lemma isUnit_toC_iff {P : MvPolynomial (Fin 2) ℝ} : IsUnit (toC P) ↔ IsUnit P := by
  constructor
  · intro h
    obtain ⟨c, hc0, hc⟩ := eq_C_of_isUnit h
    have hP : P = C c.re := by
      have := congrArg reP hc
      rw [reP_toC] at this
      rw [this]
      ext m
      by_cases hm : m = 0
      · subst hm; simp [coeff_reP, coeff_C]
      · simp [coeff_reP, coeff_C, Ne.symm hm]
    have hre0 : c.re ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hP
      rw [hP, map_zero] at hc
      exact hc0 (by simpa using congrArg (fun P => P.coeff 0) hc.symm)
    rw [hP]
    exact (IsUnit.mk0 c.re hre0).map C
  · intro h
    exact h.map toC

lemma isUnit_of_mul_left {R : Type*} [CommMonoid R] {a b : R} (h : IsUnit (a * b)) : IsUnit a := by
  rcases isUnit_iff_exists_inv.mp h with ⟨c, hc⟩
  exact isUnit_iff_exists_inv.mpr ⟨b * c, by rw [← mul_assoc]; exact hc⟩

lemma isUnit_of_mul_right {R : Type*} [CommMonoid R] {a b : R} (h : IsUnit (a * b)) : IsUnit b := by
  rw [mul_comm] at h
  exact isUnit_of_mul_left h

lemma degree_sq_add_sq (A B : MvPolynomial (Fin 2) ℝ) :
    2 * A.totalDegree ≤ (A ^ 2 + B ^ 2).totalDegree ∧
      2 * B.totalDegree ≤ (A ^ 2 + B ^ 2).totalDegree := by
  classical
  set d := max A.totalDegree B.totalDegree with hd_def
  by_cases hd0 : d = 0
  · have hA0 : A.totalDegree = 0 := by omega
    have hB0 : B.totalDegree = 0 := by omega
    omega
  · let S := (A.support ∪ B.support).filter (fun m : Fin 2 →₀ ℕ => m 0 + m 1 = d)
    have hdeg_sum : ∀ m : Fin 2 →₀ ℕ, m.sum (fun _ e => e) = m 0 + m 1 := by
      intro m
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    have hle_tot : ∀ (P : MvPolynomial (Fin 2) ℝ) (m : Fin 2 →₀ ℕ),
        m ∈ P.support → m 0 + m 1 ≤ P.totalDegree := by
      intro P m hm
      rw [← hdeg_sum m]
      exact Finset.le_sup (s := P.support) (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hm
    have hSne : S.Nonempty := by
      have hmax : A.totalDegree = d ∨ B.totalDegree = d := (max_choice A.totalDegree B.totalDegree).imp Eq.symm Eq.symm
      rcases hmax with hA | hB
      · have hAne : A.support.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have : A.totalDegree = 0 := by simp [MvPolynomial.totalDegree, hempty]
          omega
        obtain ⟨m, hm, hmmax⟩ := Finset.exists_max_image A.support (fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hAne
        have hmd : m.sum (fun _ e => e) = d := by
          apply le_antisymm
          · rw [hdeg_sum m]; exact (hle_tot A m hm).trans (le_of_eq hA)
          · rw [← hA]; exact Finset.sup_le fun s hs => hmmax s hs
        refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hm, ?_⟩⟩
        rw [← hdeg_sum m]; exact hmd
      · have hBne : B.support.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have : B.totalDegree = 0 := by simp [MvPolynomial.totalDegree, hempty]
          omega
        obtain ⟨m, hm, hmmax⟩ := Finset.exists_max_image B.support (fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hBne
        have hmd : m.sum (fun _ e => e) = d := by
          apply le_antisymm
          · rw [hdeg_sum m]; exact (hle_tot B m hm).trans (le_of_eq hB)
          · rw [← hB]; exact Finset.sup_le fun s hs => hmmax s hs
        refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hm, ?_⟩⟩
        rw [← hdeg_sum m]; exact hmd
    obtain ⟨m0, hm0S, hm0max⟩ := Finset.exists_max_image S (fun m => m 0) hSne
    have hm0_deg : m0 0 + m0 1 = d := (Finset.mem_filter.mp hm0S).2
    have hm0_in : m0 ∈ A.support ∪ B.support := (Finset.mem_filter.mp hm0S).1
    have hcoeff_sq : ∀ P : MvPolynomial (Fin 2) ℝ, P.support ⊆ A.support ∪ B.support →
        P.totalDegree ≤ d → (P ^ 2).coeff (m0 + m0) = (P.coeff m0) ^ 2 := by
      intro P hPsub hPdeg
      rw [pow_two, coeff_mul]
      rw [Finset.sum_eq_single (m0, m0)]
      · ring
      · intro x hx hxne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        by_cases h1 : x.1 ∈ P.support
        · by_cases h2 : x.2 ∈ P.support
          · exfalso
            have hx1d : x.1 0 + x.1 1 ≤ d := (hle_tot P x.1 h1).trans hPdeg
            have hx2d : x.2 0 + x.2 1 ≤ d := (hle_tot P x.2 h2).trans hPdeg
            have hsum0 : x.1 0 + x.2 0 = m0 0 + m0 0 := by
              have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hx
              simpa using this
            have hsum1 : x.1 1 + x.2 1 = m0 1 + m0 1 := by
              have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hx
              simpa using this
            have hx1eq : x.1 0 + x.1 1 = d := by omega
            have hx2eq : x.2 0 + x.2 1 = d := by omega
            have hx1S : x.1 ∈ S := Finset.mem_filter.mpr ⟨hPsub h1, hx1eq⟩
            have hx2S : x.2 ∈ S := Finset.mem_filter.mpr ⟨hPsub h2, hx2eq⟩
            have hle1 : x.1 0 ≤ m0 0 := hm0max x.1 hx1S
            have hle2 : x.2 0 ≤ m0 0 := hm0max x.2 hx2S
            have heq10 : x.1 0 = m0 0 := by omega
            have heq20 : x.2 0 = m0 0 := by omega
            have heq11 : x.1 1 = m0 1 := by omega
            have heq21 : x.2 1 = m0 1 := by omega
            apply hxne
            apply Prod.ext
            · ext i; fin_cases i <;> assumption
            · ext i; fin_cases i <;> assumption
          · simp [notMem_support_iff.mp h2]
        · simp [notMem_support_iff.mp h1]
      · intro hnot
        exfalso
        exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)
    have hA_sq := hcoeff_sq A Finset.subset_union_left (le_max_left _ _)
    have hB_sq := hcoeff_sq B Finset.subset_union_right (le_max_right _ _)
    have hcoeff_pos : 0 < (A ^ 2 + B ^ 2).coeff (m0 + m0) := by
      rw [coeff_add, hA_sq, hB_sq]
      rcases Finset.mem_union.mp hm0_in with hA | hB
      · have hne : A.coeff m0 ≠ 0 := mem_support_iff.mp hA
        have hpos : 0 < (A.coeff m0) ^ 2 := sq_pos_of_ne_zero hne
        linarith [sq_nonneg (B.coeff m0)]
      · have hne : B.coeff m0 ≠ 0 := mem_support_iff.mp hB
        have hpos : 0 < (B.coeff m0) ^ 2 := sq_pos_of_ne_zero hne
        linarith [sq_nonneg (A.coeff m0)]
    have hm02_mem : m0 + m0 ∈ (A ^ 2 + B ^ 2).support :=
      mem_support_iff.mpr hcoeff_pos.ne'
    have h2d : 2 * d ≤ (A ^ 2 + B ^ 2).totalDegree := by
      have hle := hle_tot (A ^ 2 + B ^ 2) (m0 + m0) hm02_mem
      simp only [Finsupp.coe_add, Pi.add_apply] at hle
      omega
    have hAd : A.totalDegree ≤ d := le_max_left _ _
    have hBd : B.totalDegree ≤ d := le_max_right _ _
    omega

end Erdos101NormHelper

open Erdos101NormHelper in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R1_H2_R1_H1_R1.H1 := by
  intro G hGirr hGsplit
  have hGne0 : G ≠ 0 := hGirr.ne_zero
  have hGCne0 : toC G ≠ 0 := fun h => hGne0 (toC_injective (by simpa using h))
  have hGCnotUnit : ¬ IsUnit (toC G) := fun h => hGirr.not_isUnit (isUnit_toC_iff.mp h)
  obtain ⟨F, hFirr, hFdvd⟩ := WfDvdMonoid.exists_irreducible_factor hGCnotUnit hGCne0
  have hFnotAssocG : ¬ Associated F (toC G) := by
    intro hass
    exact hGsplit ((hass.irreducible_iff).mp hFirr)
  have hconjF_dvd : conjP F ∣ toC G := by
    rcases hFdvd with ⟨Q, hQ⟩
    refine ⟨conjP Q, ?_⟩
    have := congrArg conjP hQ
    simpa [conjP_toC] using this
  have hconjF_irr : Irreducible (conjP F) := by
    let e : MvPolynomial (Fin 2) ℂ ≃+* MvPolynomial (Fin 2) ℂ :=
      { toFun := conjP
        invFun := conjP
        left_inv := conjP_conjP
        right_inv := conjP_conjP
        map_mul' := map_mul conjP
        map_add' := map_add conjP }
    exact (MulEquiv.irreducible_iff e.toMulEquiv).mpr hFirr
  have hnotAssoc : ¬ Associated F (conjP F) := by
    rintro ⟨u, hu⟩
    obtain ⟨z, hz0, hz⟩ := eq_C_of_isUnit u.isUnit
    have hconjEq : conjP F = C z * F := by
      have : F * (u : MvPolynomial (Fin 2) ℂ) = conjP F := hu
      rw [hz, mul_comm] at this
      exact this.symm
    have hzz : starRingEnd ℂ z * z = 1 := by
      have h1 := congrArg conjP hconjEq
      rw [conjP_conjP, map_mul, hconjEq] at h1
      have hC : conjP (C z) = C (starRingEnd ℂ z) := by
        ext m; simp [conjP, coeff_C]
      rw [hC, ← mul_assoc, ← map_mul] at h1
      have h2 : (1 - C (starRingEnd ℂ z * z)) * F = 0 := by
        rw [sub_mul, one_mul]
        exact sub_eq_zero.mpr h1
      have h3 : 1 - C (starRingEnd ℂ z * z) = 0 :=
        (mul_eq_zero.mp h2).resolve_right hFirr.ne_zero
      have h4 : C (starRingEnd ℂ z * z) = (C 1 : MvPolynomial (Fin 2) ℂ) := by
        rw [map_one]
        exact (sub_eq_zero.mp h3).symm
      simpa using congrArg (fun P => P.coeff 0) h4
    let w : ℂ := if z = -1 then Complex.I else 1 + z
    have hw0 : w ≠ 0 := by
      dsimp [w]
      split_ifs with h
      · exact Complex.I_ne_zero
      · intro h0
        apply h
        linear_combination h0
    have hw_fix : starRingEnd ℂ w * z = w := by
      dsimp [w]
      split_ifs with h
      · subst h; simp
      · rw [map_add, map_one, add_mul, one_mul, hzz, add_comm]
    let H : MvPolynomial (Fin 2) ℝ := reP (C w * F)
    have htoCH : toC H = C w * F := by
      have hfix : conjP (C w * F) = C w * F := by
        rw [map_mul, hconjEq]
        have hCw : conjP (C w) = C (starRingEnd ℂ w) := by
          ext m; simp [conjP, coeff_C]
        rw [hCw, ← mul_assoc, ← map_mul, hw_fix]
      ext m
      have hm := congrArg (fun P => P.coeff m) hfix
      simp only [conjP, coeff_map] at hm
      simp only [H, toC, coeff_map, coeff_reP]
      exact Complex.conj_eq_iff_re.mp hm
    have hHdvdG : H ∣ G := by
      apply dvd_of_toC_dvd
      rw [htoCH]
      exact (isUnit_iff_exists_inv.mpr ⟨C w⁻¹, by rw [← map_mul, mul_inv_cancel₀ hw0, map_one]⟩).mul_left_dvd.mpr hFdvd
    rcases hGirr.dvd_iff.mp hHdvdG with hHunit | hHassoc
    · have : IsUnit (C w * F) := by rw [← htoCH]; exact isUnit_toC_iff.mpr hHunit
      exact hFirr.not_isUnit (isUnit_of_mul_right this)
    · have hCHassoc : Associated (toC H) (toC G) := hHassoc.symm.map toC.toMonoidHom
      rw [htoCH] at hCHassoc
      have hCwU : IsUnit (C w : MvPolynomial (Fin 2) ℂ) := (IsUnit.mk0 w hw0).map C
      have hFassoc : Associated F (toC G) :=
        (associated_unit_mul_left F (C w) hCwU).symm.trans hCHassoc
      exact hFnotAssocG hFassoc
  have hprod_dvd : F * conjP F ∣ toC G := by
    have hrel : IsRelPrime F (conjP F) := by
      intro D hDF hDcF
      rcases hFirr.dvd_iff.mp hDF with hDu | hDassoc
      · exact hDu
      · exfalso
        have hF_dvd_cF : F ∣ conjP F := hDassoc.dvd_iff_dvd_left.mpr hDcF
        rcases hconjF_irr.dvd_iff.mp hF_dvd_cF with hFu | hFassoc
        · exact hFirr.not_isUnit hFu
        · exact hnotAssoc hFassoc.symm
    exact hrel.mul_dvd hFdvd hconjF_dvd
  set A := reP F
  set B := imP F
  have hAB_dvd : A ^ 2 + B ^ 2 ∣ G := by
    apply dvd_of_toC_dvd
    rw [← mul_conjP F]
    exact hprod_dvd
  have hAB_notUnit : ¬ IsUnit (A ^ 2 + B ^ 2) := by
    intro hu
    have h1 : IsUnit (toC (A ^ 2 + B ^ 2)) := isUnit_toC_iff.mpr hu
    rw [← mul_conjP F] at h1
    exact hFirr.not_isUnit (isUnit_of_mul_left h1)
  rcases hGirr.dvd_iff.mp hAB_dvd with hABu | hABassoc
  · exact (hAB_notUnit hABu).elim
  · obtain ⟨u, hu⟩ := hABassoc.symm
    obtain ⟨c, hc0, hc⟩ := eq_C_of_isUnit u.isUnit
    have hGeq : G = C c * (A ^ 2 + B ^ 2) := by
      have : (A ^ 2 + B ^ 2) * (u : MvPolynomial (Fin 2) ℝ) = G := hu
      rw [hc] at this
      rw [← this, mul_comm]
    have hrelAB : IsRelPrime A B := by
      intro D hDA hDB
      have hDC_dvd : toC D ∣ F := by
        rw [eq_reP_add_I_imP F]
        exact dvd_add (map_dvd toC hDA) (dvd_mul_of_dvd_right (map_dvd toC hDB) _)
      rcases hFirr.dvd_iff.mp hDC_dvd with hDu | hDassoc
      · exact isUnit_toC_iff.mp hDu
      · exfalso
        have hconjD : Associated (conjP F) (toC D) := by
          have h := hDassoc.map conjP.toMonoidHom
          change Associated (conjP F) (conjP (toC D)) at h
          rwa [conjP_toC] at h
        exact hnotAssoc (hDassoc.trans hconjD.symm)
    have hGdeg : G.totalDegree = (A ^ 2 + B ^ 2).totalDegree := by
      rw [hGeq]
      have hsupp : (C c * (A ^ 2 + B ^ 2)).support = (A ^ 2 + B ^ 2).support := by
        ext m
        simp [mem_support_iff, coeff_C_mul, hc0]
      simp [MvPolynomial.totalDegree, hsupp]
    obtain ⟨hdegA, hdegB⟩ := degree_sq_add_sq A B
    exact ⟨c, A, B, hc0, hGeq, hrelAB, hGdeg ▸ hdegA, hGdeg ▸ hdegB⟩
