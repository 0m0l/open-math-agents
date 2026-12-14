import OMAReductions.R_Green69_green_69_variants_elekes_szabo_R1_H1_R1_H1_R2_H2_R1

-- Step Green69.green_69.variants.elekes_szabo.R1.H1.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Green69.green_69.variants.elekes_szabo.R1.H1.R1.H1.R2.H2.R1
-- Credit: @elisemory

/-!
# Real locus bound for an irreducible real bivariate polynomial reducible over `ℂ`

Let `G ∈ ℝ[X, Y]` be irreducible over `ℝ` with `G.totalDegree ≤ d` such that its
complexification `G_ℂ ∈ ℂ[X, Y]` is reducible. We show that any finite set `B ⊆ ℝ²` of
real zeros of `G` has cardinality at most `d ^ 2`.

Proof outline:
1. Pick an irreducible factor `F ∣ G_ℂ` in the UFD `MvPolynomial (Fin 2) ℂ`. Its complex
   conjugate `F̄` is also an irreducible factor of `G_ℂ` and cannot be associated to `F`
   (otherwise rescaling `F` by an inverse coefficient yields a real factor of `G`).
2. Hence `F * F̄ ∣ G_ℂ`. Writing `F = P + i Q` with `P, Q ∈ ℝ[X, Y]`, we obtain
   `G = c • (P ^ 2 + Q ^ 2)` for some nonzero `c : ℝ`, so every real zero of `G` is a
   common zero of `P` and `Q`, `P` and `Q` are relatively prime and nonzero, and
   `2 * max P.totalDegree Q.totalDegree ≤ G.totalDegree ≤ d`.
3. Applying a shear `(x, y) ↦ (x + t * y, y)` for a `t : ℝ` avoiding finitely many slopes
   makes the first coordinates of `B` distinct while preserving coprimality and the
   total-degree bound `m := d / 2`.
4. A finite-dimensional `ℝ`-linear kernel argument on pairs `(A, B)` of `Y`-degrees
   `< deg_Y Q'` and `< deg_Y P'` and `X`-degree `≤ (deg_Y P' + deg_Y Q' - 1) * m` produces
   a nonzero univariate polynomial `R ∈ ℝ[X]` of degree `≤ 2 * m ^ 2 ≤ d ^ 2` vanishing on
   all distinct first coordinates, giving `#B ≤ R.natDegree ≤ d ^ 2`.
-/

namespace Green69RealLocus

open MvPolynomial
open scoped BigOperators Finset

/-- Helper monomial `X₀^a * X₁^b` as a `Fin 2 →₀ ℕ`. -/
private noncomputable def mon (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

@[simp] private lemma mon_apply_zero (a b : ℕ) : mon a b 0 = a := by
  simp [mon]

@[simp] private lemma mon_apply_one (a b : ℕ) : mon a b 1 = b := by
  simp [mon]

private lemma mon_eq_self (α : Fin 2 →₀ ℕ) : mon (α 0) (α 1) = α := by
  ext i
  fin_cases i <;> simp [mon]

private lemma mon_inj {a₁ b₁ a₂ b₂ : ℕ} (h : mon a₁ b₁ = mon a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
  have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
  simp at h0 h1
  exact ⟨h0, h1⟩

/-- Real part of a complex multivariate polynomial, applied coefficientwise. -/
private noncomputable def rePoly (F : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℝ :=
  ∑ α ∈ F.support, monomial α (F.coeff α).re

/-- Imaginary part of a complex multivariate polynomial, applied coefficientwise. -/
private noncomputable def imPoly (F : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℝ :=
  ∑ α ∈ F.support, monomial α (F.coeff α).im

private lemma coeff_rePoly (F : MvPolynomial (Fin 2) ℂ) (α : Fin 2 →₀ ℕ) :
    (rePoly F).coeff α = (F.coeff α).re := by
  classical
  simp only [rePoly, coeff_sum, coeff_monomial]
  by_cases hα : α ∈ F.support
  · rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hβα; simp [hβα]
    · intro h; exact (h hα).elim
  · rw [Finset.sum_eq_zero]
    · have h0 : F.coeff α = 0 := notMem_support_iff.mp hα
      simp [h0]
    · intro β hβ
      have hβα : β ≠ α := fun h => hα (h ▸ hβ)
      simp [hβα]

private lemma coeff_imPoly (F : MvPolynomial (Fin 2) ℂ) (α : Fin 2 →₀ ℕ) :
    (imPoly F).coeff α = (F.coeff α).im := by
  classical
  simp only [imPoly, coeff_sum, coeff_monomial]
  by_cases hα : α ∈ F.support
  · rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hβα; simp [hβα]
    · intro h; exact (h hα).elim
  · rw [Finset.sum_eq_zero]
    · have h0 : F.coeff α = 0 := notMem_support_iff.mp hα
      simp [h0]
    · intro β hβ
      have hβα : β ≠ α := fun h => hα (h ▸ hβ)
      simp [hβα]

private lemma rePoly_map_ofReal (A : MvPolynomial (Fin 2) ℝ) :
    rePoly (map Complex.ofRealHom A) = A := by
  ext α
  rw [coeff_rePoly, coeff_map]
  simp

private lemma rePoly_map_ofReal_mul (A : MvPolynomial (Fin 2) ℝ) (K : MvPolynomial (Fin 2) ℂ) :
    rePoly (map Complex.ofRealHom A * K) = A * rePoly K := by
  ext α
  rw [coeff_rePoly, coeff_mul, coeff_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_map, coeff_rePoly]
  simp

private lemma eq_map_rePoly_add_I_imPoly (F : MvPolynomial (Fin 2) ℂ) :
    F = map Complex.ofRealHom (rePoly F) + C Complex.I * map Complex.ofRealHom (imPoly F) := by
  ext α
  rw [coeff_add, coeff_C_mul, coeff_map, coeff_map, coeff_rePoly, coeff_imPoly]
  change F.coeff α = (F.coeff α).re + Complex.I * (F.coeff α).im
  rw [mul_comm Complex.I]
  exact (Complex.re_add_im (F.coeff α)).symm

private lemma conj_eq_map_rePoly_sub_I_imPoly (F : MvPolynomial (Fin 2) ℂ) :
    map (starRingEnd ℂ) F =
      map Complex.ofRealHom (rePoly F) - C Complex.I * map Complex.ofRealHom (imPoly F) := by
  ext α
  rw [coeff_sub, coeff_C_mul, coeff_map, coeff_map, coeff_map, coeff_rePoly, coeff_imPoly]
  change (starRingEnd ℂ) (F.coeff α) = (F.coeff α).re - Complex.I * (F.coeff α).im
  apply Complex.ext <;> simp

private lemma mul_conj_eq_sq_add_sq (F : MvPolynomial (Fin 2) ℂ) :
    F * map (starRingEnd ℂ) F = map Complex.ofRealHom (rePoly F ^ 2 + imPoly F ^ 2) := by
  rw [conj_eq_map_rePoly_sub_I_imPoly F]
  nth_rw 1 [eq_map_rePoly_add_I_imPoly F]
  have hI : (C Complex.I : MvPolynomial (Fin 2) ℂ) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  rw [map_add, map_pow, map_pow]
  linear_combination -(map Complex.ofRealHom (imPoly F)) ^ 2 * hI

private lemma isUnit_iff_exists_ne_zero {R : Type*} [Field R] (H : MvPolynomial (Fin 2) R) :
    IsUnit H ↔ ∃ c : R, c ≠ 0 ∧ H = C c := by
  constructor
  · intro hU
    obtain ⟨u, hu⟩ := hU
    have hdeg : H.totalDegree = 0 := by
      have h1 : (H * (u⁻¹ : (MvPolynomial (Fin 2) R)ˣ)).totalDegree = 0 := by
        rw [← hu, Units.mul_inv, totalDegree_one]
      have hne1 : H ≠ 0 := by
        intro h0; rw [h0, zero_mul] at h1
        have : (1 : MvPolynomial (Fin 2) R) = 0 := by rw [← Units.mul_inv u, hu, h0, zero_mul]
        exact one_ne_zero this
      have hne2 : ((u⁻¹ : (MvPolynomial (Fin 2) R)ˣ) : MvPolynomial (Fin 2) R) ≠ 0 :=
        Units.ne_zero _
      have hsum : H.totalDegree +
          ((u⁻¹ : (MvPolynomial (Fin 2) R)ˣ) : MvPolynomial (Fin 2) R).totalDegree = 0 := by
        rw [← totalDegree_mul_of_isDomain hne1 hne2]
        exact h1
      omega
    have hC : H = C (H.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hdeg
    have hne : H.coeff 0 ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hC
      have h1 : (1 : MvPolynomial (Fin 2) R) = 0 := by rw [← Units.mul_inv u, hu, hC, zero_mul]
      exact one_ne_zero h1
    exact ⟨H.coeff 0, hne, hC⟩
  · rintro ⟨c, hc, rfl⟩
    exact (isUnit_iff_ne_zero.mpr hc).map C

private lemma dvd_of_map_ofReal_dvd {A B : MvPolynomial (Fin 2) ℝ}
    (h : map Complex.ofRealHom A ∣ map Complex.ofRealHom B) : A ∣ B := by
  obtain ⟨K, hK⟩ := h
  refine ⟨rePoly K, ?_⟩
  have h1 := congrArg rePoly hK
  rw [rePoly_map_ofReal, rePoly_map_ofReal_mul] at h1
  exact h1

private lemma conj_map_ofReal (A : MvPolynomial (Fin 2) ℝ) :
    map (starRingEnd ℂ) (map Complex.ofRealHom A) = map Complex.ofRealHom A := by
  rw [map_map]
  have hcomp : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom := by
    ext r
    simp
  rw [hcomp]

private lemma conj_invol (F : MvPolynomial (Fin 2) ℂ) :
    map (starRingEnd ℂ) (map (starRingEnd ℂ) F) = F := by
  rw [map_map]
  have h : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := by
    ext z
    simp
  rw [h, map_id]

private lemma exists_sq_add_sq_decomposition (G : MvPolynomial (Fin 2) ℝ)
    (hGirr : Irreducible G) (hGred : ¬ Irreducible (map Complex.ofRealHom G)) :
    ∃ (c : ℝ) (P Q : MvPolynomial (Fin 2) ℝ),
      c ≠ 0 ∧ G = (P ^ 2 + Q ^ 2) * C c ∧ P ≠ 0 ∧ Q ≠ 0 ∧ IsRelPrime P Q := by
  let Gc : MvPolynomial (Fin 2) ℂ := map Complex.ofRealHom G
  have hGc_ne : Gc ≠ 0 := by
    intro h0
    apply hGirr.ne_zero
    have h1 := congrArg rePoly h0
    dsimp only [Gc] at h1
    rw [rePoly_map_ofReal] at h1
    rw [h1]
    simp [rePoly]
  have hGc_not_unit : ¬ IsUnit Gc := by
    intro hU
    obtain ⟨z, hz, hGz⟩ := (isUnit_iff_exists_ne_zero Gc).mp hU
    have hGeq : G = C z.re := by
      have h1 := congrArg rePoly hGz
      rw [rePoly_map_ofReal] at h1
      rw [h1]
      ext α
      rw [coeff_rePoly, coeff_C, coeff_C]
      split_ifs <;> simp
    have hzr : z.re ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hGeq
      exact hGirr.ne_zero hGeq
    exact hGirr.not_isUnit ((isUnit_iff_exists_ne_zero G).mpr ⟨z.re, hzr, hGeq⟩)
  obtain ⟨F, hFirr, hFdvd⟩ := WfDvdMonoid.exists_irreducible_factor hGc_not_unit hGc_ne
  let Fbar : MvPolynomial (Fin 2) ℂ := map (starRingEnd ℂ) F
  have hFbar_dvd : Fbar ∣ Gc := by
    obtain ⟨K, hK⟩ := hFdvd
    refine ⟨map (starRingEnd ℂ) K, ?_⟩
    have h1 := congrArg (map (starRingEnd ℂ)) hK
    rw [conj_map_ofReal, map_mul] at h1
    exact h1
  have hFbar_irr : Irreducible Fbar := by
    let e : MvPolynomial (Fin 2) ℂ ≃+* MvPolynomial (Fin 2) ℂ :=
      { toFun := map (starRingEnd ℂ)
        invFun := map (starRingEnd ℂ)
        left_inv := conj_invol
        right_inv := conj_invol
        map_mul' := map_mul _
        map_add' := map_add _ }
    exact (MulEquiv.irreducible_iff e.toMulEquiv).mpr hFirr
  have hnot_assoc : ¬ Associated F Fbar := by
    rintro ⟨u, hu⟩
    obtain ⟨α, hαne, huC⟩ := (isUnit_iff_exists_ne_zero (u : MvPolynomial (Fin 2) ℂ)).mp u.isUnit
    have hFne : F ≠ 0 := hFirr.ne_zero
    have hsupp : F.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      apply hFne
      ext m
      exact notMem_support_iff.mp (hempty ▸ Finset.notMem_empty m)
    obtain ⟨m₀, hm₀⟩ := hsupp
    have hc₀ : F.coeff m₀ ≠ 0 := mem_support_iff.mp hm₀
    have hcoeff_eq : (starRingEnd ℂ) (F.coeff m₀) = F.coeff m₀ * α := by
      have h1 := congrArg (fun p => p.coeff m₀) hu
      simp only [Fbar, coeff_map, huC] at h1
      rw [mul_comm, coeff_C_mul, mul_comm] at h1
      exact h1.symm
    let H : MvPolynomial (Fin 2) ℂ := C (F.coeff m₀)⁻¹ * F
    have hH_conj : map (starRingEnd ℂ) H = H := by
      dsimp only [H]
      rw [map_mul, map_C]
      change C ((starRingEnd ℂ) (F.coeff m₀)⁻¹) * Fbar = C (F.coeff m₀)⁻¹ * F
      rw [← hu, huC, ← mul_assoc, mul_comm (C _) F, mul_assoc, ← map_mul, mul_comm F]
      congr 1
      rw [map_inv₀, hcoeff_eq]
      field_simp [hc₀]
    have hH_real : H = map Complex.ofRealHom (rePoly H) := by
      ext m
      rw [coeff_map, coeff_rePoly]
      have hm := congrArg (fun p => p.coeff m) hH_conj
      rw [coeff_map] at hm
      apply Complex.ext
      · change (H.coeff m).re = ((H.coeff m).re : ℂ).re
        simp
      · change (H.coeff m).im = ((H.coeff m).re : ℂ).im
        have him := congrArg Complex.im hm
        simp only [Complex.conj_im] at him
        simp only [Complex.ofReal_im]
        linarith
    have hHdvd : map Complex.ofRealHom (rePoly H) ∣ map Complex.ofRealHom G := by
      rw [← hH_real]
      obtain ⟨K, hK⟩ := hFdvd
      refine ⟨C (F.coeff m₀) * K, ?_⟩
      dsimp only [H]
      have hcancel : C (F.coeff m₀)⁻¹ * C (F.coeff m₀) = (1 : MvPolynomial (Fin 2) ℂ) := by
        rw [← map_mul, inv_mul_cancel₀ hc₀, map_one]
      calc
        map Complex.ofRealHom G = F * K := hK
        _ = (C (F.coeff m₀)⁻¹ * C (F.coeff m₀)) * (F * K) := by rw [hcancel, one_mul]
        _ = C (F.coeff m₀)⁻¹ * F * (C (F.coeff m₀) * K) := by ring
    have hr_dvd : rePoly H ∣ G := dvd_of_map_ofReal_dvd hHdvd
    obtain ⟨K_r, hKr⟩ := hr_dvd
    rcases hGirr.isUnit_or_isUnit hKr with hUr | hUk
    · have hUH : IsUnit H := by
        rw [hH_real]; exact hUr.map (map Complex.ofRealHom)
      have hUF : IsUnit F := by
        have hF_eq : F = C (F.coeff m₀) * H := by
          dsimp only [H]
          rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc₀, map_one, one_mul]
        rw [hF_eq]
        exact ((isUnit_iff_ne_zero.mpr hc₀).map C).mul hUH
      exact hFirr.not_isUnit hUF
    · have hGc_assoc : Associated F Gc := by
        have h1 : Gc = F * (C (F.coeff m₀)⁻¹ * map Complex.ofRealHom K_r) := by
          dsimp only [Gc]
          rw [hKr, map_mul, ← hH_real]
          dsimp only [H]
          ring
        have hUprod : IsUnit (C (F.coeff m₀)⁻¹ * map Complex.ofRealHom K_r) :=
          ((isUnit_iff_ne_zero.mpr (inv_ne_zero hc₀)).map C).mul
            (hUk.map (map Complex.ofRealHom))
        obtain ⟨v, hv⟩ := hUprod
        exact ⟨v, by rw [hv, ← h1]⟩
      exact hGred (hGc_assoc.irreducible hFirr)
  have hFbar_prime : Prime Fbar := UniqueFactorizationMonoid.irreducible_iff_prime.mp hFbar_irr
  have hFbar_not_dvd_F : ¬ Fbar ∣ F := by
    intro hd
    obtain ⟨q, hq⟩ := hd
    rcases hFirr.isUnit_or_isUnit hq with hU | hUq
    · exact hFbar_irr.not_isUnit hU
    · obtain ⟨v, hv⟩ := hUq
      exact hnot_assoc (Associated.symm ⟨v, by rw [hv, ← hq]⟩)
  have hprod_dvd : F * Fbar ∣ Gc := by
    obtain ⟨W, hW⟩ := hFdvd
    have h1 : Fbar ∣ F * W := hW ▸ hFbar_dvd
    have h2 : Fbar ∣ W := (hFbar_prime.dvd_or_dvd h1).resolve_left hFbar_not_dvd_F
    obtain ⟨W', rfl⟩ := h2
    exact ⟨W', by rw [hW]; ring⟩
  let P := rePoly F
  let Q := imPoly F
  have hsum_dvd : P ^ 2 + Q ^ 2 ∣ G := by
    apply dvd_of_map_ofReal_dvd
    rw [← mul_conj_eq_sq_add_sq F]
    exact hprod_dvd
  have hsum_not_unit : ¬ IsUnit (P ^ 2 + Q ^ 2) := by
    intro hU
    have hUc : IsUnit (F * Fbar) := by
      rw [mul_conj_eq_sq_add_sq F]
      exact hU.map (map Complex.ofRealHom)
    exact hFirr.not_isUnit (isUnit_of_mul_isUnit_left hUc)
  obtain ⟨K_r, hKr⟩ := hsum_dvd
  have hUk : IsUnit K_r := (hGirr.isUnit_or_isUnit hKr).resolve_left hsum_not_unit
  obtain ⟨c, hc, hKc⟩ := (isUnit_iff_exists_ne_zero K_r).mp hUk
  have hGeq : G = (P ^ 2 + Q ^ 2) * C c := by rw [hKr, hKc]
  have hrel : IsRelPrime P Q := by
    intro H hHP hHQ
    obtain ⟨P₁, hP₁⟩ := hHP
    obtain ⟨Q₁, hQ₁⟩ := hHQ
    have hH2 : G = H * (H * ((P₁ ^ 2 + Q₁ ^ 2) * C c)) := by
      rw [hGeq, hP₁, hQ₁]; ring
    rcases hGirr.isUnit_or_isUnit hH2 with hUH | hUrest
    · exact hUH
    · exact isUnit_of_mul_isUnit_left hUrest
  have hPne : P ≠ 0 := by
    intro hP0
    have hQ2 : G = Q * (Q * C c) := by rw [hGeq, hP0]; ring
    rcases hGirr.isUnit_or_isUnit hQ2 with hUQ | hUrest
    · exact hsum_not_unit (by rw [hP0, zero_pow two_ne_zero, zero_add]; exact hUQ.pow 2)
    · have hUQ := isUnit_of_mul_isUnit_left hUrest
      exact hsum_not_unit (by rw [hP0, zero_pow two_ne_zero, zero_add]; exact hUQ.pow 2)
  have hQne : Q ≠ 0 := by
    intro hQ0
    have hP2 : G = P * (P * C c) := by rw [hGeq, hQ0]; ring
    rcases hGirr.isUnit_or_isUnit hP2 with hUP | hUrest
    · exact hsum_not_unit (by rw [hQ0, zero_pow two_ne_zero, add_zero]; exact hUP.pow 2)
    · have hUP := isUnit_of_mul_isUnit_left hUrest
      exact hsum_not_unit (by rw [hQ0, zero_pow two_ne_zero, add_zero]; exact hUP.pow 2)
  exact ⟨c, P, Q, hc, hGeq, hPne, hQne, hrel⟩

private lemma two_mul_max_totalDegree_le (P Q : MvPolynomial (Fin 2) ℝ)
    (hPne : P ≠ 0) :
    2 * max P.totalDegree Q.totalDegree ≤ (P ^ 2 + Q ^ 2).totalDegree := by
  classical
  let m : ℕ := max P.totalDegree Q.totalDegree
  let U : Finset (Fin 2 →₀ ℕ) := P.support ∪ Q.support
  let Sm : Finset (Fin 2 →₀ ℕ) := U.filter (fun α => α 0 + α 1 = m)
  have hsum_eq : ∀ α : Fin 2 →₀ ℕ, α.sum (fun _ n => n) = α 0 + α 1 := by
    intro α
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  have hSm_ne : Sm.Nonempty := by
    rcases le_total P.totalDegree Q.totalDegree with hle | hle
    · have hm : m = Q.totalDegree := max_eq_right hle
      by_cases hQ0 : Q = 0
      · have hQdeg : Q.totalDegree = 0 := by simp [hQ0]
        have hPdeg : P.totalDegree = 0 := Nat.eq_zero_of_le_zero (hQdeg ▸ hle)
        have hsuppP : P.support.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro he; apply hPne; ext α; exact notMem_support_iff.mp (he ▸ Finset.notMem_empty α)
        obtain ⟨α, hα⟩ := hsuppP
        have hαdeg : α 0 + α 1 = 0 := by
          have := le_totalDegree hα
          rw [hsum_eq, hPdeg] at this
          omega
        exact ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hα, by omega⟩⟩
      · have hsuppQ : Q.support.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro he; apply hQ0; ext α; exact notMem_support_iff.mp (he ▸ Finset.notMem_empty α)
        obtain ⟨α, hα, hmax⟩ := Finset.exists_max_image Q.support (fun α => α.sum fun _ n => n) hsuppQ
        have hQdeg : Q.totalDegree = α.sum (fun _ n => n) := by
          apply le_antisymm
          · exact Finset.sup_le fun β hβ => hmax β hβ
          · exact le_totalDegree hα
        refine ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hα, ?_⟩⟩
        rw [← hsum_eq, ← hQdeg, hm]
    · have hm : m = P.totalDegree := max_eq_left hle
      have hsuppP : P.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro he; apply hPne; ext α; exact notMem_support_iff.mp (he ▸ Finset.notMem_empty α)
      obtain ⟨α, hα, hmax⟩ := Finset.exists_max_image P.support (fun α => α.sum fun _ n => n) hsuppP
      have hPdeg : P.totalDegree = α.sum (fun _ n => n) := by
        apply le_antisymm
        · exact Finset.sup_le fun β hβ => hmax β hβ
        · exact le_totalDegree hα
      refine ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hα, ?_⟩⟩
      rw [← hsum_eq, ← hPdeg, hm]
  obtain ⟨α, hαSm, hαmax⟩ := Finset.exists_max_image Sm (fun β => β 0) hSm_ne
  obtain ⟨hαU, hαdeg⟩ := Finset.mem_filter.mp hαSm
  have hsq_coeff : ∀ R : MvPolynomial (Fin 2) ℝ, R.support ⊆ U → R.totalDegree ≤ m →
      (R ^ 2).coeff (α + α) = (R.coeff α) ^ 2 := by
    intro R hRU hRdeg
    rw [pow_two, coeff_mul, Finset.sum_eq_single (α, α)]
    · ring
    · rintro ⟨β, γ⟩ hbg hne
      simp at hbg
      by_cases hβ : β ∈ R.support
      · by_cases hγ : γ ∈ R.support
        · have hβdeg : β 0 + β 1 ≤ m := by
            have := (le_totalDegree hβ).trans hRdeg
            rwa [hsum_eq] at this
          have hγdeg : γ 0 + γ 1 ≤ m := by
            have := (le_totalDegree hγ).trans hRdeg
            rwa [hsum_eq] at this
          have h0 : β 0 + γ 0 = α 0 + α 0 := by
            have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hbg
            simpa using this
          have h1 : β 1 + γ 1 = α 1 + α 1 := by
            have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hbg
            simpa using this
          have hβSm : β ∈ Sm := Finset.mem_filter.mpr ⟨hRU hβ, by omega⟩
          have hγSm : γ ∈ Sm := Finset.mem_filter.mpr ⟨hRU hγ, by omega⟩
          have hβ0 : β 0 ≤ α 0 := hαmax β hβSm
          have hγ0 : γ 0 ≤ α 0 := hαmax γ hγSm
          have hβ_eq : β = α := by
            ext i; fin_cases i <;> simp <;> omega
          have hγ_eq : γ = α := by
            ext i; fin_cases i <;> simp <;> omega
          exact (hne (Prod.ext hβ_eq hγ_eq)).elim
        · rw [notMem_support_iff.mp hγ, mul_zero]
      · rw [notMem_support_iff.mp hβ, zero_mul]
    · intro hnot
      simp at hnot
  have hcoeff_pos : 0 < (P ^ 2 + Q ^ 2).coeff (α + α) := by
    rw [coeff_add, hsq_coeff P Finset.subset_union_left (le_max_left _ _),
      hsq_coeff Q Finset.subset_union_right (le_max_right _ _)]
    rcases Finset.mem_union.mp hαU with hαP | hαQ
    · have hne : P.coeff α ≠ 0 := mem_support_iff.mp hαP
      nlinarith [sq_pos_of_ne_zero hne, sq_nonneg (Q.coeff α)]
    · have hne : Q.coeff α ≠ 0 := mem_support_iff.mp hαQ
      nlinarith [sq_pos_of_ne_zero hne, sq_nonneg (P.coeff α)]
  have hmem : α + α ∈ (P ^ 2 + Q ^ 2).support := mem_support_iff.mpr hcoeff_pos.ne'
  have hle := le_totalDegree hmem
  rw [hsum_eq] at hle
  simp only [Finsupp.coe_add, Pi.add_apply] at hle
  omega

/-- Shear algebra automorphism `X₀ ↦ X₀ - t * X₁, X₁ ↦ X₁`. -/
private noncomputable def shearHom (t : ℝ) : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  aeval ![X 0 - C t * X 1, X 1]

private lemma shearHom_comp (t s : ℝ) :
    (shearHom t).comp (shearHom s) = shearHom (t + s) := by
  apply algHom_ext
  intro i
  fin_cases i
  · simp [shearHom, map_add, map_sub, map_mul]
    ring
  · simp [shearHom]

private lemma shearHom_zero : shearHom 0 = AlgHom.id ℝ (MvPolynomial (Fin 2) ℝ) := by
  apply algHom_ext
  intro i
  fin_cases i <;> simp [shearHom]

private noncomputable def shearEquiv (t : ℝ) : MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  AlgEquiv.ofAlgHom (shearHom t) (shearHom (-t))
    (by rw [shearHom_comp, add_neg_cancel, shearHom_zero])
    (by rw [shearHom_comp, neg_add_cancel, shearHom_zero])

private lemma eval_shearHom (t x y : ℝ) (F : MvPolynomial (Fin 2) ℝ) :
    eval ![x + t * y, y] (shearHom t F) = eval ![x, y] F := by
  have h : (eval ![x + t * y, y]).comp (shearHom t).toRingHom = eval ![x, y] := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [shearHom]
    · intro i; fin_cases i <;> simp [shearHom]
  exact congrArg (fun φ => φ F) h

private lemma totalDegree_shearHom_le (t : ℝ) (F : MvPolynomial (Fin 2) ℝ) :
    (shearHom t F).totalDegree ≤ F.totalDegree := by
  have h1 : ∀ i : Fin 2, ((![X 0 - C t * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) ℝ) i).totalDegree ≤ 1 := by
    intro i
    fin_cases i
    · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · simp
      · exact (totalDegree_mul _ _).trans (by simp)
    · simp
  rw [shearHom, aeval_def, eval₂_eq']
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  have hsum_eq : α.sum (fun _ n => n) = α 0 + α 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  calc
    ∑ i : Fin 2, (((![X 0 - C t * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) ℝ) i) ^ α i).totalDegree
        ≤ ∑ i : Fin 2, α i * 1 := by
      refine Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_
      exact Nat.mul_le_mul_left _ (h1 i)
    _ = α.sum (fun _ n => n) := by rw [Fin.sum_univ_two, hsum_eq]; simp
    _ ≤ F.totalDegree := le_totalDegree hα

private lemma exists_good_shear (B : Finset (ℝ × ℝ)) :
    ∃ t : ℝ, Set.InjOn (fun a : ℝ × ℝ => a.1 + t * a.2) (B : Set (ℝ × ℝ)) := by
  classical
  let bad : Finset ℝ :=
    (B ×ˢ B).image (fun p => -(p.1.1 - p.2.1) / (p.1.2 - p.2.2))
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨t, fun a ha b hb heq => ?_⟩
  dsimp only at heq
  by_contra hne
  by_cases hy : a.2 = b.2
  · rw [hy] at heq
    have hx : a.1 = b.1 := by linarith
    exact hne (Prod.ext hx hy)
  · have ht_eq : t = -(a.1 - b.1) / (a.2 - b.2) := by
      have hsub : a.2 - b.2 ≠ 0 := sub_ne_zero.mpr hy
      field_simp [hsub]
      linarith
    apply ht
    rw [ht_eq]
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩

/-- Convert a polynomial in `MvPolynomial (Fin 2) ℝ` with `degreeOf 1 = 0` to `Polynomial ℝ`. -/
private noncomputable def toUnivariate (S : MvPolynomial (Fin 2) ℝ) : Polynomial ℝ :=
  MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 0] S

private lemma eval_toUnivariate_of_deg1_zero {S : MvPolynomial (Fin 2) ℝ}
    (hS : ∀ α ∈ S.support, α 1 = 0) (x y : ℝ) :
    (toUnivariate S).eval x = MvPolynomial.eval ![x, y] S := by
  rw [toUnivariate, MvPolynomial.eval₂_eq', Polynomial.eval_finsetSum, MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun α hα => ?_
  have h1 : α 1 = 0 := hS α hα
  rw [Fin.prod_univ_two, Fin.prod_univ_two]
  simp [h1]

private lemma toUnivariate_ne_zero_of_deg1_zero {S : MvPolynomial (Fin 2) ℝ}
    (hS : ∀ α ∈ S.support, α 1 = 0) (hne : S ≠ 0) : toUnivariate S ≠ 0 := by
  intro h0
  apply hne
  ext α
  by_cases h1 : α 1 = 0
  · have hcoeff : (toUnivariate S).coeff (α 0) = S.coeff α := by
      rw [toUnivariate, MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single α]
      · rw [Fin.prod_univ_two]
        simp [h1]
      · intro β hβ hβα
        have hβ1 : β 1 = 0 := hS β hβ
        have hne0 : β 0 ≠ α 0 := by
          intro heq
          apply hβα
          ext i; fin_cases i <;> simp [heq, h1, hβ1]
        rw [Fin.prod_univ_two]
        simp [hβ1, Polynomial.coeff_X_pow, hne0.symm]
      · intro hnot
        have hzero : S.coeff α = 0 := notMem_support_iff.mp hnot
        simp [hzero]
    rw [h0, Polynomial.coeff_zero] at hcoeff
    exact hcoeff.symm
  · by_contra hnz
    exact h1 (hS α (mem_support_iff.mpr hnz))

private lemma natDegree_toUnivariate_le {S : MvPolynomial (Fin 2) ℝ} {N : ℕ}
    (hS : ∀ α ∈ S.support, α 0 ≤ N ∧ α 1 = 0) :
    (toUnivariate S).natDegree ≤ N := by
  rw [toUnivariate, MvPolynomial.eval₂_eq']
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le N, fun α hα => ?_⟩
  obtain ⟨h0, h1⟩ := hS α hα
  change (Polynomial.C (S.coeff α) * ∏ i : Fin 2, (![Polynomial.X, 0] : Fin 2 → Polynomial ℝ) i ^ α i).natDegree ≤ N
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h1, pow_zero, mul_one]
  exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]; exact h0)

private lemma exists_eliminant_polynomial (P Q : MvPolynomial (Fin 2) ℝ) (m : ℕ)
    (hm : 1 ≤ m) (hPne : P ≠ 0) (hQne : Q ≠ 0) (hrel : IsRelPrime P Q)
    (hPdeg : P.totalDegree ≤ m) (hQdeg : Q.totalDegree ≤ m) :
    ∃ R : Polynomial ℝ, R ≠ 0 ∧ R.natDegree ≤ 2 * m ^ 2 ∧
      ∀ x y : ℝ, eval ![x, y] P = 0 → eval ![x, y] Q = 0 → R.eval x = 0 := by
  classical
  have hsum_eq : ∀ α : Fin 2 →₀ ℕ, α.sum (fun _ n => n) = α 0 + α 1 := by
    intro α
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  have hPbound : ∀ α ∈ P.support, α 0 ≤ m ∧ α 1 ≤ P.degreeOf 1 := by
    intro α hα
    have h1 := (le_totalDegree hα).trans hPdeg
    rw [hsum_eq] at h1
    refine ⟨by omega, ?_⟩
    rw [degreeOf_eq_sup]
    exact Finset.le_sup (f := fun γ : Fin 2 →₀ ℕ => γ 1) hα
  have hQbound : ∀ α ∈ Q.support, α 0 ≤ m ∧ α 1 ≤ Q.degreeOf 1 := by
    intro α hα
    have h1 := (le_totalDegree hα).trans hQdeg
    rw [hsum_eq] at h1
    refine ⟨by omega, ?_⟩
    rw [degreeOf_eq_sup]
    exact Finset.le_sup (f := fun γ : Fin 2 →₀ ℕ => γ 1) hα
  have hp_le : P.degreeOf 1 ≤ m := (degreeOf_le_totalDegree P 1).trans hPdeg
  have hq_le : Q.degreeOf 1 ≤ m := (degreeOf_le_totalDegree Q 1).trans hQdeg
  by_cases hp0 : P.degreeOf 1 = 0
  · have hP1 : ∀ α ∈ P.support, α 0 ≤ m ∧ α 1 = 0 := fun α hα =>
      ⟨(hPbound α hα).1, Nat.eq_zero_of_le_zero (hp0 ▸ (hPbound α hα).2)⟩
    refine ⟨toUnivariate P, toUnivariate_ne_zero_of_deg1_zero (fun α hα => (hP1 α hα).2) hPne,
      (natDegree_toUnivariate_le hP1).trans (by nlinarith), fun x y hPx _ => ?_⟩
    rw [eval_toUnivariate_of_deg1_zero (fun α hα => (hP1 α hα).2) x y, hPx]
  · by_cases hq0 : Q.degreeOf 1 = 0
    · have hQ1 : ∀ α ∈ Q.support, α 0 ≤ m ∧ α 1 = 0 := fun α hα =>
        ⟨(hQbound α hα).1, Nat.eq_zero_of_le_zero (hq0 ▸ (hQbound α hα).2)⟩
      refine ⟨toUnivariate Q, toUnivariate_ne_zero_of_deg1_zero (fun α hα => (hQ1 α hα).2) hQne,
        (natDegree_toUnivariate_le hQ1).trans (by nlinarith), fun x y _ hQx => ?_⟩
      rw [eval_toUnivariate_of_deg1_zero (fun α hα => (hQ1 α hα).2) x y, hQx]
    · let py : ℕ := P.degreeOf 1
      let qy : ℕ := Q.degreeOf 1
      have hpy_pos : 1 ≤ py := Nat.pos_of_ne_zero hp0
      have hqy_pos : 1 ≤ qy := Nat.pos_of_ne_zero hq0
      let L : ℕ := (py + qy - 1) * m
      let mkA : (Fin (L + 1) × Fin qy → ℝ) →ₗ[ℝ] MvPolynomial (Fin 2) ℝ :=
        { toFun := fun u => ∑ p : Fin (L + 1) × Fin qy, monomial (mon p.1.val p.2.val) (u p)
          map_add' := fun u v => by
            simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
          map_smul' := fun r u => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_monomial] }
      let mkB : (Fin (L + 1) × Fin py → ℝ) →ₗ[ℝ] MvPolynomial (Fin 2) ℝ :=
        { toFun := fun v => ∑ p : Fin (L + 1) × Fin py, monomial (mon p.1.val p.2.val) (v p)
          map_add' := fun u v => by
            simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
          map_smul' := fun r u => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_monomial] }
      let Dom := (Fin (L + 1) × Fin qy → ℝ) × (Fin (L + 1) × Fin py → ℝ)
      let Cod := Fin (L + m + 1) × Fin (py + qy - 1) → ℝ
      let comb : Dom →ₗ[ℝ] MvPolynomial (Fin 2) ℝ :=
        (LinearMap.mulRight ℝ P).comp (mkA.comp (LinearMap.fst ℝ _ _)) +
        (LinearMap.mulRight ℝ Q).comp (mkB.comp (LinearMap.snd ℝ _ _))
      let Φ : Dom →ₗ[ℝ] Cod :=
        { toFun := fun uv ij => (comb uv).coeff (mon ij.1.val (ij.2.val + 1))
          map_add' := fun x y => by ext ij; simp [map_add, coeff_add]; rfl
          map_smul' := fun r x => by ext ij; simp [map_smul, coeff_smul]; rfl }
      have hdim_lt : Module.finrank ℝ Cod < Module.finrank ℝ Dom := by
        have hD : Module.finrank ℝ Dom = (L + 1) * qy + (L + 1) * py := by
          dsimp only [Dom]
          rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
            Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
            Fintype.card_fin]
        have hC : Module.finrank ℝ Cod = (L + m + 1) * (py + qy - 1) := by
          dsimp only [Cod]
          rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        rw [hD, hC]
        let k : ℕ := py + qy - 1
        have hk : py + qy = k + 1 := by omega
        calc
          (L + m + 1) * (py + qy - 1) = (k * m + m + 1) * k := rfl
          _ < (k * m + 1) * (k + 1) := by nlinarith
          _ = (L + 1) * (py + qy) := by rw [hk]
          _ = (L + 1) * qy + (L + 1) * py := by ring
      have hker_ne : LinearMap.ker Φ ≠ ⊥ := by
        intro hbot
        have hinj : Function.Injective Φ := LinearMap.ker_eq_bot.mp hbot
        have hle := LinearMap.finrank_le_finrank_of_injective hinj
        omega
      obtain ⟨uv, huv_mem, huv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      let A := mkA uv.1
      let B := mkB uv.2
      let S := comb uv
      have hS_eq : S = A * P + B * Q := rfl
      have hA_supp : ∀ α ∈ A.support, α 0 ≤ L ∧ α 1 < qy := by
        intro α hα
        by_contra hnot
        have hzero : A.coeff α = 0 := by
          dsimp only [A, mkA]
          simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_sum, coeff_monomial]
          apply Finset.sum_eq_zero
          intro p _
          split_ifs with heq
          · exfalso
            have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
            have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
            simp at h0 h1
            exact hnot ⟨by omega, by omega⟩
          · rfl
        exact mem_support_iff.mp hα hzero
      have hB_supp : ∀ α ∈ B.support, α 0 ≤ L ∧ α 1 < py := by
        intro α hα
        by_contra hnot
        have hzero : B.coeff α = 0 := by
          dsimp only [B, mkB]
          simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_sum, coeff_monomial]
          apply Finset.sum_eq_zero
          intro p _
          split_ifs with heq
          · exfalso
            have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
            have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
            simp at h0 h1
            exact hnot ⟨by omega, by omega⟩
          · rfl
        exact mem_support_iff.mp hα hzero
      have hA_inj : A = 0 → uv.1 = 0 := by
        intro hA0
        ext p
        have hcoeff := congrArg (fun f => f.coeff (mon p.1.val p.2.val)) hA0
        dsimp only [A, mkA] at hcoeff
        simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_sum, coeff_monomial, coeff_zero] at hcoeff
        rw [Finset.sum_eq_single p] at hcoeff
        · simpa using hcoeff
        · intro q _ hqp
          split_ifs with heq
          · obtain ⟨h1, h2⟩ := mon_inj heq
            exact (hqp (Prod.ext (Fin.ext h1) (Fin.ext h2))).elim
          · rfl
        · intro hnot; exact (hnot (Finset.mem_univ p)).elim
      have hB_inj : B = 0 → uv.2 = 0 := by
        intro hB0
        ext p
        have hcoeff := congrArg (fun f => f.coeff (mon p.1.val p.2.val)) hB0
        dsimp only [B, mkB] at hcoeff
        simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_sum, coeff_monomial, coeff_zero] at hcoeff
        rw [Finset.sum_eq_single p] at hcoeff
        · simpa using hcoeff
        · intro q _ hqp
          split_ifs with heq
          · obtain ⟨h1, h2⟩ := mon_inj heq
            exact (hqp (Prod.ext (Fin.ext h1) (Fin.ext h2))).elim
          · rfl
        · intro hnot; exact (hnot (Finset.mem_univ p)).elim
      have hS_ne : S ≠ 0 := by
        intro hS0
        have hAP : Q ∣ A * P := ⟨-B, by
          have : A * P + B * Q = 0 := hS_eq ▸ hS0
          linear_combination this⟩
        have hQA : Q ∣ A := hrel.symm.dvd_of_dvd_mul_right hAP
        have hA0 : A = 0 := by
          by_contra hAne
          obtain ⟨C₀, hC₀⟩ := hQA
          have hC₀ne : C₀ ≠ 0 := by rintro rfl; exact hAne (by simpa using hC₀)
          have hdeg_le : qy ≤ A.degreeOf 1 := by
            rw [hC₀]
            have hQsupp : Q.support.Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro he; apply hQne; ext α; exact notMem_support_iff.mp (he ▸ Finset.notMem_empty α)
            have hCsupp : C₀.support.Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro he; apply hC₀ne; ext α; exact notMem_support_iff.mp (he ▸ Finset.notMem_empty α)
            let Sq := Q.support.filter (fun α => α 1 = Q.degreeOf 1)
            let Sc := C₀.support.filter (fun β => β 1 = C₀.degreeOf 1)
            have hSq_ne : Sq.Nonempty := by
              obtain ⟨α, hα, hmax⟩ := Finset.exists_max_image Q.support (fun γ => γ 1) hQsupp
              have hqeq : Q.degreeOf 1 = α 1 := by
                rw [degreeOf_eq_sup]
                exact le_antisymm (Finset.sup_le fun γ hγ => hmax γ hγ) (Finset.le_sup (f := fun γ : Fin 2 →₀ ℕ => γ 1) hα)
              exact ⟨α, Finset.mem_filter.mpr ⟨hα, hqeq.symm⟩⟩
            have hSc_ne : Sc.Nonempty := by
              obtain ⟨β, hβ, hmax⟩ := Finset.exists_max_image C₀.support (fun γ => γ 1) hCsupp
              have hceq : C₀.degreeOf 1 = β 1 := by
                rw [degreeOf_eq_sup]
                exact le_antisymm (Finset.sup_le fun γ hγ => hmax γ hγ) (Finset.le_sup (f := fun γ : Fin 2 →₀ ℕ => γ 1) hβ)
              exact ⟨β, Finset.mem_filter.mpr ⟨hβ, hceq.symm⟩⟩
            obtain ⟨α, hαSq, hαmax⟩ := Finset.exists_max_image Sq (fun γ => γ 0) hSq_ne
            obtain ⟨β, hβSc, hβmax⟩ := Finset.exists_max_image Sc (fun γ => γ 0) hSc_ne
            obtain ⟨hαQ, hα1⟩ := Finset.mem_filter.mp hαSq
            obtain ⟨hβC, hβ1⟩ := Finset.mem_filter.mp hβSc
            have hcoeff : (Q * C₀).coeff (α + β) = Q.coeff α * C₀.coeff β := by
              rw [coeff_mul]
              rw [Finset.sum_eq_single (α, β)]
              · rintro ⟨γ, δ⟩ hgd hne
                simp at hgd
                by_cases hγ : γ ∈ Q.support
                · by_cases hδ : δ ∈ C₀.support
                  · have hγ1 : γ 1 ≤ Q.degreeOf 1 := by
                      rw [degreeOf_eq_sup]
                      exact Finset.le_sup (f := fun η : Fin 2 →₀ ℕ => η 1) hγ
                    have hδ1 : δ 1 ≤ C₀.degreeOf 1 := by
                      rw [degreeOf_eq_sup]
                      exact Finset.le_sup (f := fun η : Fin 2 →₀ ℕ => η 1) hδ
                    have hsum1 : γ 1 + δ 1 = α 1 + β 1 := by
                      have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hgd
                      simpa using this
                    have hγSq : γ ∈ Sq := Finset.mem_filter.mpr ⟨hγ, by omega⟩
                    have hδSc : δ ∈ Sc := Finset.mem_filter.mpr ⟨hδ, by omega⟩
                    have hγ0 : γ 0 ≤ α 0 := hαmax γ hγSq
                    have hδ0 : δ 0 ≤ β 0 := hβmax δ hδSc
                    have hsum0 : γ 0 + δ 0 = α 0 + β 0 := by
                      have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hgd
                      simpa using this
                    have hγeq : γ = α := by ext i; fin_cases i <;> simp <;> omega
                    have hδeq : δ = β := by ext i; fin_cases i <;> simp <;> omega
                    exact (hne (Prod.ext hγeq hδeq)).elim
                  · rw [notMem_support_iff.mp hδ, mul_zero]
                · rw [notMem_support_iff.mp hγ, zero_mul]
              · intro hnot; simp at hnot
            have hmem : α + β ∈ (Q * C₀).support := by
              rw [mem_support_iff, hcoeff]
              exact mul_ne_zero (mem_support_iff.mp hαQ) (mem_support_iff.mp hβC)
            have hle : (α + β) 1 ≤ (Q * C₀).degreeOf 1 := by
              rw [degreeOf_eq_sup]
              exact Finset.le_sup (f := fun η : Fin 2 →₀ ℕ => η 1) hmem
            simp only [Finsupp.coe_add, Pi.add_apply] at hle
            dsimp only [qy]
            omega
          have hdeg_lt : A.degreeOf 1 < qy := by
            rw [degreeOf_eq_sup]
            have hAsupp : A.support.Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro he; apply hAne; ext α; exact notMem_support_iff.mp (he ▸ Finset.notMem_empty α)
            obtain ⟨α, hα, hmax⟩ := Finset.exists_max_image A.support (fun β => β 1) hAsupp
            have hsup_le : A.support.sup (fun β => β 1) ≤ α 1 := Finset.sup_le fun β hβ => hmax β hβ
            exact lt_of_le_of_lt hsup_le (hA_supp α hα).2
          omega
        have hB0 : B = 0 := by
          have hBQ : B * Q = 0 := by
            have : A * P + B * Q = 0 := hS_eq ▸ hS0
            rw [hA0, zero_mul, zero_add] at this
            exact this
          exact (mul_eq_zero.mp hBQ).resolve_right hQne
        exact huv_ne (Prod.ext (hA_inj hA0) (hB_inj hB0))
      have hS_bounds : ∀ α ∈ S.support, α 0 ≤ L + m ∧ α 1 < py + qy := by
        intro α hα
        rw [hS_eq] at hα
        rcases Finset.mem_union.mp (support_add hα) with hAP | hBQ
        · obtain ⟨β, hβ, γ, hγ, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hAP)
          have h1 := hA_supp β hβ
          have h2 := hPbound γ hγ
          exact ⟨by simp; omega, by simp; omega⟩
        · obtain ⟨β, hβ, γ, hγ, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hBQ)
          have h1 := hB_supp β hβ
          have h2 := hQbound γ hγ
          exact ⟨by simp; omega, by simp; omega⟩
      have hS_deg1 : ∀ α ∈ S.support, α 0 ≤ L + m ∧ α 1 = 0 := by
        intro α hα
        obtain ⟨h0, h1⟩ := hS_bounds α hα
        refine ⟨h0, ?_⟩
        by_contra hne0
        have hpos : 1 ≤ α 1 := Nat.pos_of_ne_zero hne0
        have hzero : Φ uv (⟨α 0, by omega⟩, ⟨α 1 - 1, by omega⟩) = 0 := by
          have h := LinearMap.mem_ker.mp huv_mem
          exact congrArg (fun f => f (⟨α 0, by omega⟩, ⟨α 1 - 1, by omega⟩)) h
        dsimp only [Φ] at hzero
        simp only [LinearMap.coe_mk, AddHom.coe_mk] at hzero
        have hmon : mon (α 0) (α 1 - 1 + 1) = α := by
          rw [Nat.sub_add_cancel hpos]
          exact mon_eq_self α
        rw [hmon] at hzero
        exact mem_support_iff.mp hα hzero
      have hLm_le : L + m ≤ 2 * m ^ 2 := by
        dsimp only [L]
        have hsub : py + qy - 1 + 1 = py + qy := by omega
        nlinarith
      refine ⟨toUnivariate S, toUnivariate_ne_zero_of_deg1_zero (fun α hα => (hS_deg1 α hα).2) hS_ne,
        (natDegree_toUnivariate_le hS_deg1).trans hLm_le, fun x y hPx hQx => ?_⟩
      rw [eval_toUnivariate_of_deg1_zero (fun α hα => (hS_deg1 α hα).2) x y, hS_eq,
        map_add, map_mul, map_mul, hPx, hQx, mul_zero, mul_zero, add_zero]

end Green69RealLocus

theorem OMA.solution :
    OMA.R_Green69_green_69_variants_elekes_szabo_R1_H1_R1_H1_R2_H2_R1.H2 := by
  classical
  open Green69RealLocus MvPolynomial in
  intro d B G hGirr hGred hGdeg hzeros
  obtain ⟨c, P, Q, hc, hGeq, hPne, hQne, hrel⟩ :=
    exists_sq_add_sq_decomposition G hGirr hGred
  have hG_deg_eq : G.totalDegree = (P ^ 2 + Q ^ 2).totalDegree := by
    rw [hGeq]
    have hne : P ^ 2 + Q ^ 2 ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hGeq; exact hGirr.ne_zero hGeq
    rw [totalDegree_mul_of_isDomain hne (by simp [hc]), totalDegree_C, add_zero]
  have h2m : 2 * max P.totalDegree Q.totalDegree ≤ d := by
    calc
      2 * max P.totalDegree Q.totalDegree ≤ (P ^ 2 + Q ^ 2).totalDegree :=
        two_mul_max_totalDegree_le P Q hPne
      _ = G.totalDegree := hG_deg_eq.symm
      _ ≤ d := hGdeg
  let m : ℕ := max P.totalDegree Q.totalDegree
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    have hP0 : P.totalDegree = 0 := Nat.eq_zero_of_le_zero (h0 ▸ le_max_left _ _)
    have hQ0 : Q.totalDegree = 0 := Nat.eq_zero_of_le_zero (h0 ▸ le_max_right _ _)
    have hG0 : G.totalDegree = 0 := by
      apply Nat.eq_zero_of_le_zero
      rw [hG_deg_eq]
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (totalDegree_pow _ _).trans (by simp [hP0])
      · exact (totalDegree_pow _ _).trans (by simp [hQ0])
    have hGC : G = C (G.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hG0
    have hG0ne : G.coeff 0 ≠ 0 := by
      intro h; rw [h, map_zero] at hGC; exact hGirr.ne_zero hGC
    exact hGirr.not_isUnit ((isUnit_iff_exists_ne_zero G).mpr ⟨G.coeff 0, hG0ne, hGC⟩)
  obtain ⟨t, ht⟩ := exists_good_shear B
  let P' := shearHom t P
  let Q' := shearHom t Q
  have hP'ne : P' ≠ 0 := fun h0 => hPne ((shearEquiv t).injective (by simpa [P', shearEquiv] using h0))
  have hQ'ne : Q' ≠ 0 := fun h0 => hQne ((shearEquiv t).injective (by simpa [Q', shearEquiv] using h0))
  have hrel' : IsRelPrime P' Q' := by
    intro H hHP hHQ
    have hinv : ∀ F, (shearEquiv t).symm (shearHom t F) = F := fun F =>
      (shearEquiv t).symm_apply_apply F
    have h1 : (shearEquiv t).symm H ∣ P := by
      obtain ⟨K, hK⟩ := hHP
      refine ⟨(shearEquiv t).symm K, ?_⟩
      have := congrArg (shearEquiv t).symm hK
      rw [map_mul] at this
      simpa [P', hinv] using this
    have h2 : (shearEquiv t).symm H ∣ Q := by
      obtain ⟨K, hK⟩ := hHQ
      refine ⟨(shearEquiv t).symm K, ?_⟩
      have := congrArg (shearEquiv t).symm hK
      rw [map_mul] at this
      simpa [Q', hinv] using this
    have hU := hrel h1 h2
    have hU' := hU.map (shearEquiv t).toRingHom
    simpa using hU'
  have hP'deg : P'.totalDegree ≤ m := (totalDegree_shearHom_le t P).trans (le_max_left _ _)
  have hQ'deg : Q'.totalDegree ≤ m := (totalDegree_shearHom_le t Q).trans (le_max_right _ _)
  obtain ⟨R, hRne, hRdeg, hRzero⟩ :=
    exists_eliminant_polynomial P' Q' m hm_pos hP'ne hQ'ne hrel' hP'deg hQ'deg
  let f : ℝ × ℝ → ℝ := fun a => a.1 + t * a.2
  have hcard_eq : (B.image f).card = B.card := Finset.card_image_of_injOn ht
  have hsub : B.image f ⊆ R.roots.toFinset := by
    intro x hx
    obtain ⟨a, haB, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hRne]
    have hGa : eval ![a.1, a.2] G = 0 := hzeros a haB
    rw [hGeq, map_mul, map_add, map_pow, map_pow, eval_C] at hGa
    have hsq0 : (eval ![a.1, a.2] P) ^ 2 + (eval ![a.1, a.2] Q) ^ 2 = 0 :=
      (mul_eq_zero.mp hGa).resolve_right hc
    have hPa : eval ![a.1, a.2] P = 0 := by nlinarith [sq_nonneg (eval ![a.1, a.2] P), sq_nonneg (eval ![a.1, a.2] Q)]
    have hQa : eval ![a.1, a.2] Q = 0 := by nlinarith [sq_nonneg (eval ![a.1, a.2] P), sq_nonneg (eval ![a.1, a.2] Q)]
    have hP'a : eval ![a.1 + t * a.2, a.2] P' = 0 := by rw [eval_shearHom]; exact hPa
    have hQ'a : eval ![a.1 + t * a.2, a.2] Q' = 0 := by rw [eval_shearHom]; exact hQa
    exact hRzero (a.1 + t * a.2) a.2 hP'a hQ'a
  calc
    B.card = (B.image f).card := hcard_eq.symm
    _ ≤ R.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ R.roots.card := Multiset.toFinset_card_le R.roots
    _ ≤ R.natDegree := Polynomial.card_roots' R
    _ ≤ 2 * m ^ 2 := hRdeg
    _ ≤ d ^ 2 := by
      have hm2 : 2 * m ≤ d := h2m
      nlinarith
