import OMAStatements.S_mo_323720
import Mathlib

open MvPolynomial
open scoped BigOperators

namespace MO323720Proof

open OMA.S_mo_323720

noncomputable section

private lemma equivFunOnFinite_symm_apply {α : Type*} [Fintype α] (f : α → ℕ) (i : α) :
    Finsupp.equivFunOnFinite.symm f i = f i := rfl

/-! ### Part 1: Real trace-form criterion for finite-dimensional commutative `ℝ`-algebras -/

private lemma trace_pi_real {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ) :
    Algebra.trace ℝ (ι → ℝ) f = ∑ i : ι, f i := by
  rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ ι)]
  simp [Matrix.trace, Matrix.diag]

private lemma algHom_finite_and_card_le_finrank (A : Type*) [CommRing A] [Algebra ℝ A]
    [FiniteDimensional ℝ A] :
    Finite (A →ₐ[ℝ] ℝ) ∧ Nat.card (A →ₐ[ℝ] ℝ) ≤ Module.finrank ℝ A := by
  have hli : LinearIndependent ℝ (fun φ : A →ₐ[ℝ] ℝ => φ.toLinearMap) :=
    linearIndependent_algHom_toLinearMap ℝ A ℝ
  have hfin : Finite (A →ₐ[ℝ] ℝ) := hli.finite
  have hle : Nat.card (A →ₐ[ℝ] ℝ) ≤ Module.finrank ℝ (A →ₗ[ℝ] ℝ) := by
    have := Fintype.ofFinite (A →ₐ[ℝ] ℝ)
    rw [Nat.card_eq_fintype_card]
    exact hli.fintype_card_le_finrank
  have hdual : Module.finrank ℝ (A →ₗ[ℝ] ℝ) = Module.finrank ℝ A := by
    rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
  exact ⟨hfin, hdual ▸ hle⟩

private lemma trace_pos_of_card_eq_finrank (A : Type*) [CommRing A] [Algebra ℝ A]
    [FiniteDimensional ℝ A] (hcard : Nat.card (A →ₐ[ℝ] ℝ) = Module.finrank ℝ A) :
    ∀ a : A, a ≠ 0 → 0 < Algebra.trace ℝ A (a * a) := by
  classical
  have hfin : Finite (A →ₐ[ℝ] ℝ) := (algHom_finite_and_card_le_finrank A).1
  let _ : Fintype (A →ₐ[ℝ] ℝ) := Fintype.ofFinite (A →ₐ[ℝ] ℝ)
  let ev : A →ₐ[ℝ] ((A →ₐ[ℝ] ℝ) → ℝ) :=
    { toFun := fun a φ => φ a
      map_one' := by ext φ; simp
      map_mul' := fun a b => by ext φ; simp
      map_zero' := by ext φ; simp
      map_add' := fun a b => by ext φ; simp
      commutes' := fun r => by ext φ; simp }
  have hsurj : Function.Surjective ev := by
    by_contra hns
    have hlt : LinearMap.range ev.toLinearMap < ⊤ :=
      lt_top_iff_ne_top.mpr fun htop => hns fun y => by
        have hy : y ∈ LinearMap.range ev.toLinearMap := by rw [htop]; trivial
        exact hy
    rcases Submodule.exists_le_ker_of_lt_top (LinearMap.range ev.toLinearMap) hlt
      with ⟨ℓ, hℓ_ne, hℓ_ker⟩
    have hc_ne : ∃ φ : A →ₐ[ℝ] ℝ, ℓ (Pi.single φ 1) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hℓ_ne
      apply LinearMap.ext
      intro v
      have hv : v = ∑ φ : A →ₐ[ℝ] ℝ, v φ • Pi.single φ (1 : ℝ) := by
        ext ψ; simp [Pi.single_apply]
      rw [hv, map_sum]
      simp [hall]
    have hsum_zero : ∑ φ : A →ₐ[ℝ] ℝ, ℓ (Pi.single φ 1) • φ.toLinearMap = 0 := by
      ext a
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
        smul_eq_mul, LinearMap.zero_apply]
      have ha : ev a ∈ LinearMap.ker ℓ := hℓ_ker (LinearMap.mem_range_self _ a)
      rw [LinearMap.mem_ker] at ha
      have hev : ev a = ∑ φ : A →ₐ[ℝ] ℝ, φ a • Pi.single φ (1 : ℝ) := by
        ext ψ; simp [ev, Pi.single_apply]
      rw [hev, map_sum] at ha
      simpa [mul_comm] using ha
    have hli : LinearIndependent ℝ (fun φ : A →ₐ[ℝ] ℝ => φ.toLinearMap) :=
      linearIndependent_algHom_toLinearMap ℝ A ℝ
    rw [Fintype.linearIndependent_iff] at hli
    rcases hc_ne with ⟨φ, hφ⟩
    exact hφ (hli (fun ψ => ℓ (Pi.single ψ 1)) hsum_zero φ)
  have hdim : Module.finrank ℝ A = Module.finrank ℝ ((A →ₐ[ℝ] ℝ) → ℝ) := by
    rw [Module.finrank_pi, ← Nat.card_eq_fintype_card, hcard]
  have hinj : Function.Injective ev :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := ev.toLinearMap)).mpr hsurj
  let e : A ≃ₐ[ℝ] ((A →ₐ[ℝ] ℝ) → ℝ) := AlgEquiv.ofBijective ev ⟨hinj, hsurj⟩
  intro a ha
  rw [← Algebra.trace_eq_of_algEquiv e, map_mul, trace_pi_real]
  have hea : e a ≠ 0 := fun h0 => ha (e.injective (by simpa using h0))
  have hex : ∃ φ : A →ₐ[ℝ] ℝ, e a φ ≠ 0 := by
    by_contra hall; push Not at hall; exact hea (funext hall)
  rcases hex with ⟨φ, hφ⟩
  refine Finset.sum_pos' (fun ψ _ => mul_self_nonneg (e a ψ))
    ⟨φ, Finset.mem_univ φ, mul_self_pos.mpr hφ⟩

private lemma minpoly_degree_le_of_aeval_zero {A : Type*} [CommRing A] [Algebra ℝ A]
    (a : A) {q : Polynomial ℝ} (hq : q ≠ 0) (hqa : Polynomial.aeval a q = 0) :
    (minpoly ℝ a).degree ≤ q.degree := by
  let c : ℝ := q.leadingCoeff⁻¹
  have hc : c ≠ 0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq)
  let qm : Polynomial ℝ := Polynomial.C c * q
  have hqm_monic : qm.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq)
  have hqm_zero : Polynomial.aeval a qm = 0 := by
    simp [qm, hqa]
  have hdeg : qm.degree = q.degree := Polynomial.degree_C_mul hc
  rw [← hdeg]
  exact minpoly.min ℝ a hqm_monic hqm_zero

private lemma exists_real_factor (f : Polynomial ℝ) (hf : 0 < f.natDegree) :
    (∃ r : ℝ, (Polynomial.X - Polynomial.C r) ∣ f) ∨
    (∃ r s : ℝ, s ≠ 0 ∧ ((Polynomial.X - Polynomial.C r) ^ 2 + Polynomial.C (s ^ 2)) ∣ f) := by
  have hdeg : 0 < (f.map (algebraMap ℝ ℂ)).degree := by
    rw [Polynomial.degree_map_eq_of_injective Complex.ofReal_injective, Polynomial.degree_eq_natDegree]
    · exact Nat.cast_pos.mpr hf
    · exact Polynomial.ne_zero_of_natDegree_gt hf
  rcases Complex.exists_root hdeg with ⟨z, hz⟩
  by_cases him : z.im = 0
  · left
    refine ⟨z.re, Polynomial.dvd_iff_isRoot.mpr ?_⟩
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [hz_eq] at hz
    have h1 : ((f.eval z.re : ℝ) : ℂ) = 0 := by
      rw [Polynomial.IsRoot] at hz
      have hmap : (f.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ z.re) = algebraMap ℝ ℂ (f.eval z.re) :=
        Polynomial.eval_map_apply (algebraMap ℝ ℂ) z.re
      simpa using hmap.symm.trans hz
    exact Complex.ofReal_eq_zero.mp h1
  · right
    refine ⟨z.re, z.im, him, ?_⟩
    let q : Polynomial ℝ := (Polynomial.X - Polynomial.C z.re) ^ 2 + Polynomial.C (z.im ^ 2)
    have hq_monic : q.Monic := by
      have h1 : ((Polynomial.X - Polynomial.C z.re) ^ 2).Monic :=
        (Polynomial.monic_X_sub_C z.re).pow 2
      have hdeg2 : (Polynomial.C (z.im ^ 2)).degree < ((Polynomial.X - Polynomial.C z.re) ^ 2).degree := by
        rw [Polynomial.degree_pow, Polynomial.degree_X_sub_C]
        calc (Polynomial.C (z.im ^ 2)).degree ≤ 0 := Polynomial.degree_C_le
          _ < 2 • (1 : WithBot ℕ) := by decide
      exact h1.add_of_left hdeg2
    have hq_map : q.map (algebraMap ℝ ℂ) =
        (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C (starRingEnd ℂ z)) := by
      have hsum : z + starRingEnd ℂ z = ((2 * z.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp; ring
      have hmul : z * starRingEnd ℂ z = ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [pow_two]
        · simp [pow_two]; ring
      simp only [q, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C]
      have hcalc : (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C (starRingEnd ℂ z)) =
          Polynomial.X ^ 2 - Polynomial.C (z + starRingEnd ℂ z) * Polynomial.X +
            Polynomial.C (z * starRingEnd ℂ z) := by
        simp only [Polynomial.C_add, Polynomial.C_mul]; ring
      rw [hcalc, hsum, hmul]
      change (Polynomial.X - Polynomial.C (z.re : ℂ)) ^ 2 + Polynomial.C ((z.im ^ 2 : ℝ) : ℂ) =
        Polynomial.X ^ 2 - Polynomial.C ((2 * z.re : ℝ) : ℂ) * Polynomial.X +
          Polynomial.C ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ)
      push_cast
      simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_ofNat]
      ring
    have hz_conj : (f.map (algebraMap ℝ ℂ)).IsRoot (starRingEnd ℂ z) := by
      rw [Polynomial.IsRoot, Polynomial.eval_map]
      have h := congr_arg (starRingEnd ℂ) (by simpa [Polynomial.IsRoot, Polynomial.eval_map] using hz :
        Polynomial.eval₂ (algebraMap ℝ ℂ) z f = 0)
      rw [map_zero] at h
      rw [← h, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    have hcop : IsCoprime (Polynomial.X - Polynomial.C z) (Polynomial.X - Polynomial.C (starRingEnd ℂ z)) := by
      have hne : z ≠ starRingEnd ℂ z := by
        intro heq
        have h1 := congr_arg Complex.im heq
        simp at h1
        exact him (by linarith)
      refine ⟨Polynomial.C ((starRingEnd ℂ z - z)⁻¹), -Polynomial.C ((starRingEnd ℂ z - z)⁻¹), ?_⟩
      have hsub : starRingEnd ℂ z - z ≠ 0 := sub_ne_zero.mpr hne.symm
      have : Polynomial.C (starRingEnd ℂ z - z)⁻¹ * (Polynomial.X - Polynomial.C z) +
          -Polynomial.C (starRingEnd ℂ z - z)⁻¹ * (Polynomial.X - Polynomial.C (starRingEnd ℂ z)) =
          Polynomial.C ((starRingEnd ℂ z - z)⁻¹ * (starRingEnd ℂ z - z)) := by
        rw [Polynomial.C_mul, Polynomial.C_sub]; ring
      rw [this, inv_mul_cancel₀ hsub, map_one]
    have hdvd_c : q.map (algebraMap ℝ ℂ) ∣ f.map (algebraMap ℝ ℂ) := by
      rw [hq_map]
      exact hcop.mul_dvd (Polynomial.dvd_iff_isRoot.mpr hz) (Polynomial.dvd_iff_isRoot.mpr hz_conj)
    have hdiv := Polynomial.modByMonic_add_div f q
    have hmod_dvd : q.map (algebraMap ℝ ℂ) ∣ (f %ₘ q).map (algebraMap ℝ ℂ) := by
      have h1 : (f %ₘ q).map (algebraMap ℝ ℂ) + q.map (algebraMap ℝ ℂ) * (f /ₘ q).map (algebraMap ℝ ℂ) =
          f.map (algebraMap ℝ ℂ) := by
        rw [← Polynomial.map_mul, ← Polynomial.map_add, hdiv]
      have h2 : (f %ₘ q).map (algebraMap ℝ ℂ) =
          f.map (algebraMap ℝ ℂ) - q.map (algebraMap ℝ ℂ) * (f /ₘ q).map (algebraMap ℝ ℂ) :=
        eq_sub_of_add_eq h1
      rw [h2]
      exact dvd_sub hdvd_c (dvd_mul_right _ _)
    have hmod_lt : ((f %ₘ q).map (algebraMap ℝ ℂ)).degree < (q.map (algebraMap ℝ ℂ)).degree := by
      rw [Polynomial.degree_map_eq_of_injective Complex.ofReal_injective,
        Polynomial.degree_map_eq_of_injective Complex.ofReal_injective]
      exact Polynomial.degree_modByMonic_lt f hq_monic
    have hmod_zero_c : (f %ₘ q).map (algebraMap ℝ ℂ) = 0 :=
      Polynomial.eq_zero_of_dvd_of_degree_lt hmod_dvd hmod_lt
    have hmod_zero : f %ₘ q = 0 := by
      apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
      simpa using hmod_zero_c
    rw [hmod_zero, zero_add] at hdiv
    exact ⟨f /ₘ q, hdiv.symm⟩

private lemma quad_irreducible_real (r s : ℝ) (hs : s ≠ 0) :
    Irreducible ((Polynomial.X - Polynomial.C r) ^ 2 + Polynomial.C (s ^ 2)) := by
  let q : Polynomial ℝ := (Polynomial.X - Polynomial.C r) ^ 2 + Polynomial.C (s ^ 2)
  change Irreducible q
  have hdeg2 : q.natDegree = 2 := by
    have h1 : ((Polynomial.X - Polynomial.C r) ^ 2).natDegree = 2 := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
    have hlt : (Polynomial.C (s ^ 2)).degree < ((Polynomial.X - Polynomial.C r) ^ 2).degree := by
      rw [Polynomial.degree_pow, Polynomial.degree_X_sub_C]
      calc (Polynomial.C (s ^ 2)).degree ≤ 0 := Polynomial.degree_C_le
        _ < 2 • (1 : WithBot ℕ) := by decide
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, h1]
  have hno_root : ∀ t : ℝ, q.eval t ≠ 0 := by
    intro t ht
    have : (t - r) ^ 2 + s ^ 2 = 0 := by simpa [q] using ht
    nlinarith [sq_nonneg (t - r), mul_self_pos.mpr hs]
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · have hq0 : q ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < q.natDegree)
    have ha0 : a ≠ 0 := fun h => hq0 (by rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h => hq0 (by rw [hab, h, mul_zero])
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg2]
    rcases Nat.eq_zero_or_pos a.natDegree with ha | ha
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h =>
        ha0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero ha, h, map_zero]))
    · rcases Nat.eq_zero_or_pos b.natDegree with hb | hb
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h =>
          hb0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hb, h, map_zero]))
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        have hlin := Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le ha1.le)
        have ha_c1 : a.coeff 1 ≠ 0 := by
          rw [← ha1]; exact Polynomial.leadingCoeff_ne_zero.mpr ha0
        let t := -(a.coeff 0) / a.coeff 1
        have hat : a.eval t = 0 := by
          conv_lhs => rw [hlin]
          simp [t]
          field_simp
          ring
        exact hno_root t (by rw [hab, Polynomial.eval_mul, hat, zero_mul])

private lemma card_eq_finrank_of_trace_pos :
    ∀ n : ℕ, ∀ (A : Type*) [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A],
      Module.finrank ℝ A = n →
      (∀ a : A, a ≠ 0 → 0 < Algebra.trace ℝ A (a * a)) →
      Nat.card (A →ₐ[ℝ] ℝ) = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A _ _ _ hdim htr
    rcases eq_or_ne n 0 with rfl | hn0
    · have hsub : Subsingleton A := Module.finrank_zero_iff.mp hdim
      have hemp : IsEmpty (A →ₐ[ℝ] ℝ) := ⟨fun φ => by
        have h10 : (1 : A) = 0 := Subsingleton.elim 1 0
        have := congr_arg φ h10
        simp at this⟩
      have := (algHom_finite_and_card_le_finrank A).1
      exact Finite.card_eq_zero_iff.mpr hemp
    · rcases eq_or_ne n 1 with rfl | hn1
      · have : Nontrivial A := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ A)
        have hinj : Function.Injective (Algebra.ofId ℝ A) := RingHom.injective _
        have hdim_eq : Module.finrank ℝ ℝ = Module.finrank ℝ A := by rw [Module.finrank_self, hdim]
        have hsurj : Function.Surjective (Algebra.ofId ℝ A) :=
          (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq
            (f := (Algebra.ofId ℝ A).toLinearMap)).mp hinj
        let e : ℝ ≃ₐ[ℝ] A := AlgEquiv.ofBijective (Algebra.ofId ℝ A) ⟨hinj, hsurj⟩
        have hunique : Unique (A →ₐ[ℝ] ℝ) :=
          { default := e.symm.toAlgHom
            uniq := fun φ => by
              ext a
              have hcomp : φ.comp e.toAlgHom = AlgHom.id ℝ ℝ :=
                AlgHom.ext fun x => by simp
              have h1 := AlgHom.congr_fun hcomp (e.symm a)
              change φ (e (e.symm a)) = e.symm a at h1
              rwa [AlgEquiv.apply_symm_apply] at h1 }
        exact Nat.card_unique
      · have hn2 : 2 ≤ n := by omega
        have hlt_range : LinearMap.range (Algebra.linearMap ℝ A) < ⊤ := by
          refine lt_top_iff_ne_top.mpr fun htop => ?_
          have h1 : Module.finrank ℝ (LinearMap.range (Algebra.linearMap ℝ A)) = n := by
            rw [htop, finrank_top, hdim]
          have h2 : Module.finrank ℝ (LinearMap.range (Algebra.linearMap ℝ A)) ≤ 1 := by
            simpa [Module.finrank_self] using LinearMap.finrank_range_le (Algebra.linearMap ℝ A)
          omega
        have hex_a : ∃ a : A, a ∉ LinearMap.range (Algebra.linearMap ℝ A) := by
          by_contra hall; push Not at hall
          exact hlt_range.ne (eq_top_iff.mpr fun x _ => hall x)
        rcases hex_a with ⟨a, ha_nmem⟩
        have hint : IsIntegral ℝ a := Algebra.IsIntegral.isIntegral a
        let μ : Polynomial ℝ := minpoly ℝ a
        have hμ_monic : μ.Monic := minpoly.monic hint
        have hμ_ne : μ ≠ 0 := hμ_monic.ne_zero
        have hμ_aeval : Polynomial.aeval a μ = 0 := minpoly.aeval ℝ a
        have hμ_deg : 2 ≤ μ.natDegree := by
          by_contra hlt
          push Not at hlt
          have hle1 : μ.degree ≤ 1 := by
            rw [Polynomial.degree_eq_natDegree hμ_ne]
            exact_mod_cast (by omega : μ.natDegree ≤ 1)
          have hlin := Polynomial.eq_X_add_C_of_degree_le_one hle1
          rcases Nat.eq_zero_or_pos μ.natDegree with h0 | h1
          · have hμ1 : μ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hμ_monic h0
            have h10 : (1 : A) = 0 := by simpa [hμ1] using hμ_aeval
            have : Nontrivial A := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ A)
            exact one_ne_zero h10
          · have hdeg1 : μ.natDegree = 1 := by omega
            have hlc : μ.coeff 1 = 1 := by rw [← hdeg1]; exact hμ_monic.leadingCoeff
            have heval : a + algebraMap ℝ A (μ.coeff 0) = 0 := by
              have h2 := hμ_aeval
              rw [hlin, hlc] at h2
              simpa using h2
            exact ha_nmem ⟨-(μ.coeff 0), by
              change algebraMap ℝ A (-(μ.coeff 0)) = a
              rw [map_neg]; exact (eq_neg_of_add_eq_zero_left heval).symm⟩
        have hno_sq : ∀ p : Polynomial ℝ, 0 < p.natDegree → ¬ (p ^ 2 ∣ μ) := by
          intro p hp hdvd
          rcases hdvd with ⟨q, hq⟩
          have hq0 : q ≠ 0 := fun h => hμ_ne (by simp [hq, h])
          have hp0 : p ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hp
          have hpq_ne : p * q ≠ 0 := mul_ne_zero hp0 hq0
          have hpq_lt : (p * q).degree < μ.degree := by
            rw [Polynomial.degree_eq_natDegree hpq_ne, Polynomial.degree_eq_natDegree hμ_ne]
            rw [Polynomial.natDegree_mul hp0 hq0, hq,
              Polynomial.natDegree_mul (pow_ne_zero 2 hp0) hq0, Polynomial.natDegree_pow]
            exact_mod_cast (by omega : p.natDegree + q.natDegree < 2 * p.natDegree + q.natDegree)
          have hb_ne : Polynomial.aeval a (p * q) ≠ 0 := fun h0 =>
            (not_le_of_gt hpq_lt) (minpoly_degree_le_of_aeval_zero a hpq_ne h0)
          have hb_sq : Polynomial.aeval a (p * q) * Polynomial.aeval a (p * q) = 0 := by
            rw [← map_mul]
            have : p * q * (p * q) = μ * q := by rw [hq]; ring
            rw [this, map_mul, hμ_aeval, zero_mul]
          have hpos := htr _ hb_ne
          rw [hb_sq, map_zero] at hpos
          exact lt_irrefl 0 hpos
        have hno_quad : ∀ r s : ℝ, s ≠ 0 → ¬ (((Polynomial.X - Polynomial.C r) ^ 2 + Polynomial.C (s ^ 2)) ∣ μ) := by
          intro r s hs hdvd
          let p : Polynomial ℝ := (Polynomial.X - Polynomial.C r) ^ 2 + Polynomial.C (s ^ 2)
          have hp_irr : Irreducible p := quad_irreducible_real r s hs
          have hp_deg : p.natDegree = 2 := by
            have h1 : ((Polynomial.X - Polynomial.C r) ^ 2).natDegree = 2 := by
              rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
            have hlt : (Polynomial.C (s ^ 2)).degree < ((Polynomial.X - Polynomial.C r) ^ 2).degree := by
              rw [Polynomial.degree_pow, Polynomial.degree_X_sub_C]
              calc (Polynomial.C (s ^ 2)).degree ≤ 0 := Polynomial.degree_C_le
                _ < 2 • (1 : WithBot ℕ) := by decide
            rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, h1]
          rcases hdvd with ⟨q, hq⟩
          have hq0 : q ≠ 0 := fun h => hμ_ne (by simp [hq, h])
          have hndvd : ¬ (p ∣ q) := fun ⟨t, ht⟩ => hno_sq p (by omega) ⟨t, by rw [hq, ht]; ring⟩
          have hcop : IsCoprime p q := hp_irr.coprime_iff_not_dvd.mpr hndvd
          rcases hcop with ⟨u, v, huv⟩
          let e : A := Polynomial.aeval a (v * q)
          have he_idem : e * e = e := by
            have h1 : Polynomial.aeval a (u * p) * e = 0 := by
              dsimp only [e]; rw [← map_mul]
              have : u * p * (v * q) = u * v * μ := by rw [hq]; ring
              rw [this, map_mul, hμ_aeval, mul_zero]
            have hsum : Polynomial.aeval a (u * p) + e = 1 := by
              dsimp only [e]; rw [← map_add, huv, map_one]
            have : (Polynomial.aeval a (u * p) + e) * e = 1 * e := congr_arg (· * e) hsum
            rw [add_mul, h1, zero_add, one_mul] at this
            exact this
          have he_ne : e ≠ 0 := by
            intro he0
            have hqa : Polynomial.aeval a q = 0 := by
              have h1 : q * (u * p + v * q) = q := by rw [huv, mul_one]
              have h2 := congr_arg (Polynomial.aeval a) h1
              rw [map_mul, map_add, mul_add] at h2
              have ht1 : Polynomial.aeval a q * Polynomial.aeval a (u * p) = 0 := by
                rw [← map_mul]
                have : q * (u * p) = u * μ := by rw [hq]; ring
                rw [this, map_mul, hμ_aeval, mul_zero]
              rw [ht1, zero_add] at h2
              have ht2 : Polynomial.aeval a (v * q) = 0 := he0
              rw [ht2, mul_zero] at h2
              exact h2.symm
            have hq_lt : q.degree < μ.degree := by
              rw [Polynomial.degree_eq_natDegree hq0, Polynomial.degree_eq_natDegree hμ_ne, hq,
                Polynomial.natDegree_mul hp_irr.ne_zero hq0]
              exact_mod_cast (by omega : q.natDegree < p.natDegree + q.natDegree)
            exact (not_le_of_gt hq_lt) (minpoly_degree_le_of_aeval_zero a hq0 hqa)
          have hpe : Polynomial.aeval a p * e = 0 := by
            dsimp only [e]; rw [← map_mul]
            have : p * (v * q) = v * μ := by rw [hq]; ring
            rw [this, map_mul, hμ_aeval, mul_zero]
          let x : A := (a - algebraMap ℝ A r) * e
          have hx_sq : x * x = (-(s ^ 2)) • e := by
            have h1 : x * x = (a - algebraMap ℝ A r) ^ 2 * e := by
              dsimp only [x]
              calc (a - algebraMap ℝ A r) * e * ((a - algebraMap ℝ A r) * e)
                  = (a - algebraMap ℝ A r) ^ 2 * (e * e) := by ring
                _ = (a - algebraMap ℝ A r) ^ 2 * e := by rw [he_idem]
            have hp_eval : Polynomial.aeval a p = (a - algebraMap ℝ A r) ^ 2 + algebraMap ℝ A (s ^ 2) := by
              simp [p]
            rw [h1]
            have h2 : ((a - algebraMap ℝ A r) ^ 2 + algebraMap ℝ A (s ^ 2)) * e = 0 := by
              rwa [← hp_eval]
            rw [add_mul] at h2
            have h3 : (a - algebraMap ℝ A r) ^ 2 * e = -(algebraMap ℝ A (s ^ 2) * e) :=
              eq_neg_of_add_eq_zero_left h2
            rw [h3, ← Algebra.smul_def, neg_smul]
          have hx_ne : x ≠ 0 := by
            intro hx0
            have h0 : (-(s ^ 2)) • e = 0 := by rw [← hx_sq, hx0, zero_mul]
            have hs2 : -(s ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hs)
            exact he_ne ((smul_eq_zero.mp h0).resolve_left hs2)
          have htr_e : 0 < Algebra.trace ℝ A e := by
            have := htr e he_ne; rwa [he_idem] at this
          have htr_x : 0 < Algebra.trace ℝ A (x * x) := htr x hx_ne
          rw [hx_sq, map_smul, smul_eq_mul] at htr_x
          nlinarith [mul_self_pos.mpr hs]
        have hlin_fac : ∃ r : ℝ, (Polynomial.X - Polynomial.C r) ∣ μ := by
          rcases exists_real_factor μ (by omega) with h | ⟨r, s, hs, hdvd⟩
          · exact h
          · exact absurd hdvd (hno_quad r s hs)
        rcases hlin_fac with ⟨r, q, hq⟩
        let p : Polynomial ℝ := Polynomial.X - Polynomial.C r
        have hp_irr : Irreducible p := Polynomial.irreducible_X_sub_C r
        have hp_deg : p.natDegree = 1 := Polynomial.natDegree_X_sub_C r
        have hq0 : q ≠ 0 := fun h => hμ_ne (by simp [hq, h])
        have hq_deg : 0 < q.natDegree := by
          have : μ.natDegree = p.natDegree + q.natDegree := by
            rw [hq, Polynomial.natDegree_mul hp_irr.ne_zero hq0]
          omega
        have hndvd : ¬ (p ∣ q) := fun ⟨t, ht⟩ => hno_sq p (by omega) ⟨t, by rw [hq, ht]; ring⟩
        have hcop : IsCoprime p q := hp_irr.coprime_iff_not_dvd.mpr hndvd
        rcases hcop with ⟨u, v, huv⟩
        let e : A := Polynomial.aeval a (v * q)
        have he_idem : e * e = e := by
          have h1 : Polynomial.aeval a (u * p) * e = 0 := by
            dsimp only [e]; rw [← map_mul]
            have : u * p * (v * q) = u * v * μ := by rw [hq]; ring
            rw [this, map_mul, hμ_aeval, mul_zero]
          have hsum : Polynomial.aeval a (u * p) + e = 1 := by
            dsimp only [e]; rw [← map_add, huv, map_one]
          have : (Polynomial.aeval a (u * p) + e) * e = 1 * e := congr_arg (· * e) hsum
          rw [add_mul, h1, zero_add, one_mul] at this
          exact this
        have he_ne : e ≠ 0 := by
          intro he0
          have hqa : Polynomial.aeval a q = 0 := by
            have h1 : q * (u * p + v * q) = q := by rw [huv, mul_one]
            have h2 := congr_arg (Polynomial.aeval a) h1
            rw [map_mul, map_add, mul_add] at h2
            have ht1 : Polynomial.aeval a q * Polynomial.aeval a (u * p) = 0 := by
              rw [← map_mul]
              have : q * (u * p) = u * μ := by rw [hq]; ring
              rw [this, map_mul, hμ_aeval, mul_zero]
            rw [ht1, zero_add] at h2
            have ht2 : Polynomial.aeval a (v * q) = 0 := he0
            rw [ht2, mul_zero] at h2
            exact h2.symm
          have hq_lt : q.degree < μ.degree := by
            rw [Polynomial.degree_eq_natDegree hq0, Polynomial.degree_eq_natDegree hμ_ne, hq,
              Polynomial.natDegree_mul hp_irr.ne_zero hq0]
            exact_mod_cast (by omega : q.natDegree < p.natDegree + q.natDegree)
          exact (not_le_of_gt hq_lt) (minpoly_degree_le_of_aeval_zero a hq0 hqa)
        have h1me_ne : (1 : A) - e ≠ 0 := by
          intro h0
          have he1 : e = 1 := (sub_eq_zero.mp h0).symm
          have hpa : Polynomial.aeval a p = 0 := by
            have h1 : p * (v * q) = v * μ := by rw [hq]; ring
            have h2 := congr_arg (Polynomial.aeval a) h1
            simp only [map_mul] at h2
            rw [hμ_aeval, mul_zero] at h2
            have h3 : Polynomial.aeval a v * Polynomial.aeval a q = 1 := by
              rw [← map_mul]; exact he1
            rw [h3, mul_one] at h2
            exact h2
          have hp_lt : p.degree < μ.degree := by
            rw [Polynomial.degree_eq_natDegree hp_irr.ne_zero, Polynomial.degree_eq_natDegree hμ_ne, hq,
              Polynomial.natDegree_mul hp_irr.ne_zero hq0]
            exact_mod_cast (by omega : p.natDegree < p.natDegree + q.natDegree)
          exact (not_le_of_gt hp_lt) (minpoly_degree_le_of_aeval_zero a hp_irr.ne_zero hpa)
        -- Peirce decomposition A ≃ₐ[ℝ] (A ⧸ (1 - e)) × (A ⧸ (e))
        let I₁ : Ideal A := Ideal.span {1 - e}
        let I₂ : Ideal A := Ideal.span {e}
        let A₁ := A ⧸ I₁
        let A₂ := A ⧸ I₂
        let π : A →ₐ[ℝ] A₁ × A₂ :=
          AlgHom.prod (Ideal.Quotient.mkₐ ℝ I₁) (Ideal.Quotient.mkₐ ℝ I₂)
        have hπ_bij : Function.Bijective π := by
          refine ⟨fun x y hxy => ?_, fun ⟨x₁, x₂⟩ => ?_⟩
          · have h1 : x - y ∈ I₁ := Ideal.Quotient.eq.mp (congr_arg Prod.fst hxy)
            have h2 : x - y ∈ I₂ := Ideal.Quotient.eq.mp (congr_arg Prod.snd hxy)
            rw [Ideal.mem_span_singleton] at h1 h2
            rcases h1 with ⟨c₁, hc₁⟩
            rcases h2 with ⟨c₂, hc₂⟩
            have he_xy : e * (x - y) = 0 := by
              rw [hc₁]; calc e * ((1 - e) * c₁) = (e - e * e) * c₁ := by ring
                _ = 0 := by rw [he_idem]; ring
            have h1me_xy : (1 - e) * (x - y) = 0 := by
              rw [hc₂]; calc (1 - e) * (e * c₂) = (e - e * e) * c₂ := by ring
                _ = 0 := by rw [he_idem]; ring
            have hdiff : x - y = 0 := by
              calc x - y = e * (x - y) + (1 - e) * (x - y) := by ring
                _ = 0 := by rw [he_xy, h1me_xy, add_zero]
            exact sub_eq_zero.mp hdiff
          · rcases Ideal.Quotient.mk_surjective x₁ with ⟨a₁, rfl⟩
            rcases Ideal.Quotient.mk_surjective x₂ with ⟨a₂, rfl⟩
            refine ⟨e * a₁ + (1 - e) * a₂, Prod.ext ?_ ?_⟩
            · change Ideal.Quotient.mk I₁ (e * a₁ + (1 - e) * a₂) = Ideal.Quotient.mk I₁ a₁
              rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
              exact ⟨a₂ - a₁, by ring⟩
            · change Ideal.Quotient.mk I₂ (e * a₁ + (1 - e) * a₂) = Ideal.Quotient.mk I₂ a₂
              rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
              exact ⟨a₁ - a₂, by ring⟩
        let eπ : A ≃ₐ[ℝ] A₁ × A₂ := AlgEquiv.ofBijective π hπ_bij
        have : FiniteDimensional ℝ A₁ := Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℝ I₁).toLinearMap Ideal.Quotient.mk_surjective
        have : FiniteDimensional ℝ A₂ := Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℝ I₂).toLinearMap Ideal.Quotient.mk_surjective
        have hnt₁ : Nontrivial A₁ := ⟨⟨Ideal.Quotient.mk I₁ 1, Ideal.Quotient.mk I₁ 0, fun h => by
          have hmem : (1 : A) - 0 ∈ I₁ := Ideal.Quotient.eq.mp h
          rw [sub_zero, Ideal.mem_span_singleton] at hmem
          rcases hmem with ⟨c, hc⟩
          have : e = 0 := by
            calc e = e * 1 := (mul_one e).symm
              _ = e * ((1 - e) * c) := congr_arg (e * ·) hc
              _ = (e - e * e) * c := by ring
              _ = 0 := by rw [he_idem]; ring
          exact he_ne this⟩⟩
        have hnt₂ : Nontrivial A₂ := ⟨⟨Ideal.Quotient.mk I₂ 1, Ideal.Quotient.mk I₂ 0, fun h => by
          have hmem : (1 : A) - 0 ∈ I₂ := Ideal.Quotient.eq.mp h
          rw [sub_zero, Ideal.mem_span_singleton] at hmem
          rcases hmem with ⟨c, hc⟩
          have : (1 : A) - e = 0 := by
            calc (1 : A) - e = (1 - e) * 1 := (mul_one _).symm
              _ = (1 - e) * (e * c) := congr_arg ((1 - e) * ·) hc
              _ = (e - e * e) * c := by ring
              _ = 0 := by rw [he_idem]; ring
          exact h1me_ne this⟩⟩
        have hdim_sum : Module.finrank ℝ A₁ + Module.finrank ℝ A₂ = n := by
          rw [← Module.finrank_prod, ← eπ.toLinearEquiv.finrank_eq, hdim]
        have hpos₁ : 0 < Module.finrank ℝ A₁ := Module.finrank_pos
        have hpos₂ : 0 < Module.finrank ℝ A₂ := Module.finrank_pos
        have htr₁ : ∀ x₁ : A₁, x₁ ≠ 0 → 0 < Algebra.trace ℝ A₁ (x₁ * x₁) := by
          intro x₁ hx₁
          have hne : eπ.symm (x₁, 0) ≠ 0 := fun h0 => hx₁ (by
            have := congr_arg eπ h0; simp at this; exact this)
          have hpos := htr _ hne
          rw [← Algebra.trace_eq_of_algEquiv eπ, map_mul, AlgEquiv.apply_symm_apply] at hpos
          rw [Algebra.trace_prod] at hpos
          simpa using hpos
        have htr₂ : ∀ x₂ : A₂, x₂ ≠ 0 → 0 < Algebra.trace ℝ A₂ (x₂ * x₂) := by
          intro x₂ hx₂
          have hne : eπ.symm (0, x₂) ≠ 0 := fun h0 => hx₂ (by
            have := congr_arg eπ h0; simp at this; exact this)
          have hpos := htr _ hne
          rw [← Algebra.trace_eq_of_algEquiv eπ, map_mul, AlgEquiv.apply_symm_apply] at hpos
          rw [Algebra.trace_prod] at hpos
          simpa using hpos
        have hc₁ := ih (Module.finrank ℝ A₁) (by omega) A₁ rfl htr₁
        have hc₂ := ih (Module.finrank ℝ A₂) (by omega) A₂ rfl htr₂
        have hidem_zero : ∀ φ : A₁ × A₂ →ₐ[ℝ] ℝ, φ (1, 0) ≠ 1 → φ (1, 0) = 0 := by
          intro φ hne
          have hidem : φ (1, 0) * φ (1, 0) = φ (1, 0) := by
            rw [← map_mul]; congr 1; ext <;> simp
          have hprod : φ (1, 0) * (φ (1, 0) - 1) = 0 := by linarith
          rcases mul_eq_zero.mp hprod with h0 | h1
          · exact h0
          · exact absurd (sub_eq_zero.mp h1) hne
        have hsum_one : ∀ φ : A₁ × A₂ →ₐ[ℝ] ℝ, φ (1, 0) + φ (0, 1) = 1 := by
          intro φ
          rw [← map_add]
          have h1 : ((1 : A₁), (0 : A₂)) + (0, 1) = 1 := by ext <;> simp
          rw [h1, map_one]
        let eHom : (A₁ × A₂ →ₐ[ℝ] ℝ) ≃ (A₁ →ₐ[ℝ] ℝ) ⊕ (A₂ →ₐ[ℝ] ℝ) :=
          { toFun := fun φ =>
              if h : φ (1, 0) = 1 then
                Sum.inl
                  { toFun := fun x => φ (x, 0)
                    map_one' := h
                    map_mul' := fun x y => by rw [← map_mul]; congr 1; ext <;> simp
                    map_zero' := by change φ (0, 0) = 0; exact map_zero φ
                    map_add' := fun x y => by rw [← map_add]; congr 1; ext <;> simp
                    commutes' := fun r => by
                      have h1 : (algebraMap ℝ A₁ r, (0 : A₂)) = r • ((1 : A₁), (0 : A₂)) := by
                        ext <;> simp [Algebra.smul_def]
                      rw [h1, map_smul, h, smul_eq_mul, mul_one]; rfl }
              else
                Sum.inr
                  { toFun := fun y => φ (0, y)
                    map_one' := by linarith [hidem_zero φ h, hsum_one φ]
                    map_mul' := fun x y => by rw [← map_mul]; congr 1; ext <;> simp
                    map_zero' := by change φ (0, 0) = 0; exact map_zero φ
                    map_add' := fun x y => by rw [← map_add]; congr 1; ext <;> simp
                    commutes' := fun r => by
                      have h01 : φ (0, 1) = 1 := by linarith [hidem_zero φ h, hsum_one φ]
                      have h1 : ((0 : A₁), algebraMap ℝ A₂ r) = r • ((0 : A₁), (1 : A₂)) := by
                        ext <;> simp [Algebra.smul_def]
                      rw [h1, map_smul, h01, smul_eq_mul, mul_one]; rfl }
            invFun := fun s => match s with
              | Sum.inl ψ => ψ.comp (AlgHom.fst ℝ A₁ A₂)
              | Sum.inr ψ => ψ.comp (AlgHom.snd ℝ A₁ A₂)
            left_inv := fun φ => by
              by_cases h : φ (1, 0) = 1
              · simp only [dif_pos h]
                ext ⟨x, y⟩
                have h01 : φ (0, 1) = 0 := by linarith [hsum_one φ]
                have hy0 : φ (0, y) = 0 := by
                  have : ((0 : A₁), y) = ((0 : A₁), 1) * (0, y) := by ext <;> simp
                  rw [this, map_mul, h01, zero_mul]
                have hsplit : (x, y) = (x, 0) + (0, y) := by ext <;> simp
                change φ (x, 0) = φ (x, y)
                rw [hsplit, map_add, hy0, add_zero]
              · simp only [dif_neg h]
                ext ⟨x, y⟩
                have h0 := hidem_zero φ h
                have hx0 : φ (x, 0) = 0 := by
                  have : (x, (0 : A₂)) = (1, 0) * (x, 0) := by ext <;> simp
                  rw [this, map_mul, h0, zero_mul]
                have hsplit : (x, y) = (x, 0) + (0, y) := by ext <;> simp
                change φ (0, y) = φ (x, y)
                rw [hsplit, map_add, hx0, zero_add]
            right_inv := fun s => by
              cases s with
              | inl ψ =>
                have h1 : (ψ.comp (AlgHom.fst ℝ A₁ A₂)) (1, 0) = 1 := by simp
                simp only [dif_pos h1]
                congr 1
              | inr ψ =>
                have h0 : (ψ.comp (AlgHom.snd ℝ A₁ A₂)) (1, 0) ≠ 1 := by simp
                simp only [dif_neg h0]
                congr 1 }
        let eA : (A →ₐ[ℝ] ℝ) ≃ (A₁ →ₐ[ℝ] ℝ) ⊕ (A₂ →ₐ[ℝ] ℝ) :=
          { toFun := fun φ => eHom (φ.comp eπ.symm.toAlgHom)
            invFun := fun s => (eHom.symm s).comp eπ.toAlgHom
            left_inv := fun φ => by
              dsimp only
              rw [Equiv.symm_apply_apply]; ext a; simp
            right_inv := fun s => by
              dsimp only
              have hcomp : ((eHom.symm s).comp eπ.toAlgHom).comp eπ.symm.toAlgHom = eHom.symm s := by
                ext p; simp
              rw [hcomp, Equiv.apply_symm_apply] }
        have := (algHom_finite_and_card_le_finrank A₁).1
        have := (algHom_finite_and_card_le_finrank A₂).1
        rw [Nat.card_congr eA, Nat.card_sum, hc₁, hc₂, hdim_sum]

/-! ### Part 2: Degree formulas and coprimality of `P` and `reversal P` over `ℂ` -/

private lemma degreeOf_zero_eq_natDegree_finSucc {R : Type*} [CommRing R]
    (f : MvPolynomial (Fin 2) R) :
    f.degreeOf 0 = (MvPolynomial.finSuccEquiv R 1 f).natDegree := by
  by_cases hf : f = 0
  · simp [hf]
  · apply le_antisymm
    · rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
      intro m hm
      have hcoeff : MvPolynomial.coeff (Finsupp.tail m)
          ((MvPolynomial.finSuccEquiv R 1 f).coeff (m 0)) ≠ 0 := by
        rw [MvPolynomial.finSuccEquiv_coeff_coeff]
        have hcons : Finsupp.cons (m 0) (Finsupp.tail m) = m := Finsupp.cons_tail m
        rw [hcons]
        exact MvPolynomial.mem_support_iff.mp hm
      have hcne : (MvPolynomial.finSuccEquiv R 1 f).coeff (m 0) ≠ 0 := fun h => by
        rw [h, MvPolynomial.coeff_zero] at hcoeff; exact hcoeff rfl
      exact Polynomial.le_natDegree_of_ne_zero hcne
    · have hne : MvPolynomial.finSuccEquiv R 1 f ≠ 0 := fun h =>
        hf ((MvPolynomial.finSuccEquiv R 1).injective (by simpa using h))
      have hlc : (MvPolynomial.finSuccEquiv R 1 f).coeff
          (MvPolynomial.finSuccEquiv R 1 f).natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr hne
      rcases (MvPolynomial.support_nonempty.mpr hlc) with ⟨m', hm'⟩
      rw [MvPolynomial.mem_support_iff, MvPolynomial.finSuccEquiv_coeff_coeff] at hm'
      have hmem : Finsupp.cons (MvPolynomial.finSuccEquiv R 1 f).natDegree m' ∈ f.support :=
        MvPolynomial.mem_support_iff.mpr hm'
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m 0) hmem

private lemma degreeOf_mul_fin2 {R : Type*} [CommRing R] [IsDomain R]
    {f g : MvPolynomial (Fin 2) R} (hf : f ≠ 0) (hg : g ≠ 0) (i : Fin 2) :
    (f * g).degreeOf i = f.degreeOf i + g.degreeOf i := by
  fin_cases i
  · change (f * g).degreeOf 0 = f.degreeOf 0 + g.degreeOf 0
    rw [degreeOf_zero_eq_natDegree_finSucc, degreeOf_zero_eq_natDegree_finSucc,
      degreeOf_zero_eq_natDegree_finSucc, map_mul]
    have hf' : MvPolynomial.finSuccEquiv R 1 f ≠ 0 := fun h =>
      hf ((MvPolynomial.finSuccEquiv R 1).injective (by simpa using h))
    have hg' : MvPolynomial.finSuccEquiv R 1 g ≠ 0 := fun h =>
      hg ((MvPolynomial.finSuccEquiv R 1).injective (by simpa using h))
    exact Polynomial.natDegree_mul hf' hg'
  · change (f * g).degreeOf 1 = f.degreeOf 1 + g.degreeOf 1
    let σ : Equiv.Perm (Fin 2) := Equiv.swap (0 : Fin 2) 1
    let sw : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R := MvPolynomial.renameEquiv R σ
    have hσ2 : ∀ m : Fin 2 →₀ ℕ, Finsupp.mapDomain σ (Finsupp.mapDomain σ m) = m := fun m => by
      rw [← Finsupp.mapDomain_comp]
      have : (σ : Fin 2 → Fin 2) ∘ σ = id := by ext j; fin_cases j <;> decide
      rw [this, Finsupp.mapDomain_id]
    have hdeg1 : ∀ h : MvPolynomial (Fin 2) R, h.degreeOf 1 = (sw h).degreeOf 0 := by
      intro h
      rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
      have hsupp : (sw h).support = h.support.image (Finsupp.mapDomain σ) := by
        ext m
        simp only [MvPolynomial.mem_support_iff, Finset.mem_image, sw, MvPolynomial.renameEquiv_apply]
        constructor
        · intro hm
          refine ⟨Finsupp.mapDomain σ m, ?_, hσ2 m⟩
          intro h0
          apply hm
          have h1 := MvPolynomial.coeff_rename_mapDomain σ σ.injective h (Finsupp.mapDomain σ m)
          rw [hσ2 m] at h1
          exact h1.trans h0
        · rintro ⟨m', hm', rfl⟩
          rw [MvPolynomial.coeff_rename_mapDomain σ σ.injective]
          exact hm'
      rw [hsupp, Finset.sup_image]
      refine Finset.sup_congr rfl fun m _ => ?_
      change m 1 = (Finsupp.mapDomain σ m) 0
      have h0 : (0 : Fin 2) = σ 1 := by decide
      rw [h0, Finsupp.mapDomain_apply σ.injective]
    rw [hdeg1, hdeg1, hdeg1, map_mul]
    rw [degreeOf_zero_eq_natDegree_finSucc, degreeOf_zero_eq_natDegree_finSucc,
      degreeOf_zero_eq_natDegree_finSucc, map_mul]
    have hf' : MvPolynomial.finSuccEquiv R 1 (sw f) ≠ 0 := fun h =>
      hf (sw.injective ((MvPolynomial.finSuccEquiv R 1).injective (by simpa using h)))
    have hg' : MvPolynomial.finSuccEquiv R 1 (sw g) ≠ 0 := fun h =>
      hg (sw.injective ((MvPolynomial.finSuccEquiv R 1).injective (by simpa using h)))
    exact Polynomial.natDegree_mul hf' hg'

private lemma degreeOf_map_eq {R S : Type*} [CommRing R] [CommRing S]
    {φ : R →+* S} (hφ : Function.Injective φ) (f : MvPolynomial (Fin 2) R) (i : Fin 2) :
    (MvPolynomial.map φ f).degreeOf i = f.degreeOf i := by
  rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
  have hsupp : (MvPolynomial.map φ f).support = f.support := by
    ext m
    rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, MvPolynomial.coeff_map,
      ← map_zero φ, hφ.ne_iff]
  rw [hsupp]

private lemma eq_C_of_degreeOf_zero {R : Type*} [CommRing R] (f : MvPolynomial (Fin 2) R)
    (h0 : f.degreeOf 0 = 0) (h1 : f.degreeOf 1 = 0) :
    f = MvPolynomial.C (f.coeff 0) := by
  ext m
  by_cases hm : m = 0
  · subst hm; simp
  · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm)]
    by_contra hne
    have hmem : m ∈ f.support := MvPolynomial.mem_support_iff.mpr hne
    have hm0 : m 0 = 0 := by
      have := Finset.le_sup (f := fun d : Fin 2 →₀ ℕ => d 0) hmem
      rw [← MvPolynomial.degreeOf_eq_sup, h0] at this; omega
    have hm1 : m 1 = 0 := by
      have := Finset.le_sup (f := fun d : Fin 2 →₀ ℕ => d 1) hmem
      rw [← MvPolynomial.degreeOf_eq_sup, h1] at this; omega
    apply hm; ext i; fin_cases i <;> assumption

private lemma reversal_coeff (P : Bivariate) (m : Fin 2 →₀ ℕ) (hm : m ∈ P.support) :
    (reversal P).coeff (Finsupp.equivFunOnFinite.symm (fun i => P.degreeOf i - m i)) = P.coeff m := by
  unfold reversal
  rw [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single m]
  · simp [MvPolynomial.coeff_monomial]
  · intro m' hm' hne
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro heq
    apply hne
    ext i
    have hi : P.degreeOf i - m' i = P.degreeOf i - m i :=
      congr_arg (fun d : Fin 2 →₀ ℕ => d i) heq
    have hle1 : m i ≤ P.degreeOf i := by
      rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun d : Fin 2 →₀ ℕ => d i) hm
    have hle2 : m' i ≤ P.degreeOf i := by
      rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun d : Fin 2 →₀ ℕ => d i) hm'
    omega
  · intro h; exact absurd hm h

private lemma reversal_ne_zero {P : Bivariate} (hP : P ≠ 0) : reversal P ≠ 0 := by
  rcases MvPolynomial.support_nonempty.mpr hP with ⟨m, hm⟩
  intro h0
  have hc := reversal_coeff P m hm
  rw [h0, MvPolynomial.coeff_zero] at hc
  exact (MvPolynomial.mem_support_iff.mp hm) hc.symm

private lemma degreeOf_reversal_le (P : Bivariate) (i : Fin 2) :
    (reversal P).degreeOf i ≤ P.degreeOf i := by
  rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
  intro d hd
  rw [MvPolynomial.mem_support_iff, reversal, MvPolynomial.coeff_sum] at hd
  obtain ⟨m, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [MvPolynomial.coeff_monomial] at hterm
  split_ifs at hterm with heq
  · subst heq
    exact Nat.sub_le _ _
  · exact absurd rfl hterm

private def IsPrim (f : Bivariate) : Prop :=
  f ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ ∀ m, (p : ℤ) ∣ f.coeff m

private lemma exists_prim_factor {f : Bivariate} (hf : f ≠ 0) :
    ∃ (c : ℕ) (f₀ : Bivariate), 0 < c ∧ IsPrim f₀ ∧ f = MvPolynomial.C (c : ℤ) * f₀ := by
  let c : ℕ := f.support.gcd fun m => (f.coeff m).natAbs
  have hc_pos : 0 < c := by
    rcases MvPolynomial.support_nonempty.mpr hf with ⟨m, hm⟩
    have hm0 : (f.coeff m).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hm)
    exact Nat.pos_of_ne_zero fun h0 => hm0 (Nat.eq_zero_of_zero_dvd (h0 ▸ Finset.gcd_dvd hm))
  have hdvd : ∀ m, (c : ℤ) ∣ f.coeff m := by
    intro m
    by_cases hm : m ∈ f.support
    · exact Int.natCast_dvd.mpr (Finset.gcd_dvd hm)
    · rw [MvPolynomial.notMem_support_iff.mp hm]; exact dvd_zero _
  let f₀ : Bivariate := ∑ m ∈ f.support, MvPolynomial.monomial m (f.coeff m / (c : ℤ))
  have hmul : f = MvPolynomial.C (c : ℤ) * f₀ := by
    ext m
    rw [MvPolynomial.coeff_C_mul]
    simp only [f₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ f.support
    · rw [Finset.sum_eq_single m]
      · simp [Int.mul_ediv_cancel' (hdvd m)]
      · intro m' _ hne; rw [if_neg hne]
      · intro h; exact absurd hm h
    · rw [Finset.sum_eq_zero]
      · rw [mul_zero]; exact MvPolynomial.notMem_support_iff.mp hm
      · intro m' hm'; rw [if_neg (fun h => hm (by subst h; exact hm'))]
  have hf₀_ne : f₀ ≠ 0 := fun h => hf (by rw [hmul, h, mul_zero])
  have hf₀_prim : IsPrim f₀ := by
    refine ⟨hf₀_ne, fun p hp hpdvd => ?_⟩
    have hpc : p * c ∣ c := by
      refine Finset.dvd_gcd fun m _ => ?_
      have h1 : (p : ℤ) ∣ f₀.coeff m := hpdvd m
      have h2 : f.coeff m = (c : ℤ) * f₀.coeff m := by
        conv_lhs => rw [hmul]; exact MvPolynomial.coeff_C_mul m (c : ℤ) f₀
      rcases h1 with ⟨k, hk⟩
      have h3 : ((p * c : ℕ) : ℤ) ∣ f.coeff m := ⟨k, by rw [h2, hk]; push_cast; ring⟩
      exact Int.natCast_dvd.mp h3
    have hle : p * c ≤ c := Nat.le_of_dvd hc_pos hpc
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  exact ⟨c, f₀, hc_pos, hf₀_prim, hmul⟩

private lemma isPrim_mul {f g : Bivariate} (hf : IsPrim f) (hg : IsPrim g) :
    IsPrim (f * g) := by
  refine ⟨mul_ne_zero hf.1 hg.1, fun p hp hpdvd => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hzero : MvPolynomial.map φ (f * g) = 0 := by
    ext m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hpdvd m)
  rw [map_mul] at hzero
  rcases mul_eq_zero.mp hzero with hf0 | hg0
  · exact hf.2 p hp fun m => (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      (by simpa [MvPolynomial.coeff_map] using congr_arg (MvPolynomial.coeff m) hf0)
  · exact hg.2 p hp fun m => (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      (by simpa [MvPolynomial.coeff_map] using congr_arg (MvPolynomial.coeff m) hg0)

private lemma isPrim_of_irreducible {P : Bivariate} (hP : Irreducible P) (hd : 0 < P.totalDegree) :
    IsPrim P := by
  refine ⟨hP.ne_zero, fun p hp hpdvd => ?_⟩
  let Q : Bivariate := ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m / (p : ℤ))
  have hPQ : P = MvPolynomial.C (p : ℤ) * Q := by
    ext m
    rw [MvPolynomial.coeff_C_mul]
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ P.support
    · rw [Finset.sum_eq_single m]
      · simp [Int.mul_ediv_cancel' (hpdvd m)]
      · intro m' _ hne; rw [if_neg hne]
      · intro h; exact absurd hm h
    · rw [Finset.sum_eq_zero]
      · rw [mul_zero]; exact MvPolynomial.notMem_support_iff.mp hm
      · intro m' hm'; rw [if_neg (fun h => hm (by subst h; exact hm'))]
  rcases hP.isUnit_or_isUnit hPQ with hu | hu
  · have hp_unit : IsUnit (p : ℤ) := by
      rcases hu with ⟨u, hu⟩
      refine isUnit_iff_exists_inv.mpr ⟨((u⁻¹ : Bivariateˣ) : Bivariate).coeff 0, ?_⟩
      have h1 : (MvPolynomial.C (p : ℤ) * ((u⁻¹ : Bivariateˣ) : Bivariate)).coeff 0 = (1 : Bivariate).coeff 0 := by
        rw [← hu, Units.mul_inv]
      rw [MvPolynomial.coeff_C_mul] at h1
      simpa using h1
    have hp1 : p = 1 := by
      rcases Int.isUnit_iff.mp hp_unit with h1 | hm1 <;> omega
    exact hp.ne_one hp1
  · have hQdeg : Q.totalDegree = 0 := by
      rcases hu with ⟨u, hu⟩
      have h1 : (Q * ((u⁻¹ : Bivariateˣ) : Bivariate)).degreeOf 0 = 0 := by rw [← hu, Units.mul_inv]; simp
      have h2 : (Q * ((u⁻¹ : Bivariateˣ) : Bivariate)).degreeOf 1 = 0 := by rw [← hu, Units.mul_inv]; simp
      have hQ0 : Q ≠ 0 := fun h => hP.ne_zero (by simp [hPQ, h])
      have hu0 : ((u⁻¹ : Bivariateˣ) : Bivariate) ≠ 0 := u⁻¹.ne_zero
      rw [degreeOf_mul_fin2 hQ0 hu0 0] at h1
      rw [degreeOf_mul_fin2 hQ0 hu0 1] at h2
      have hQC := eq_C_of_degreeOf_zero Q (by omega) (by omega)
      rw [hQC, MvPolynomial.totalDegree_C]
    have : P.totalDegree = 0 := by
      rw [hPQ]
      have hQC : Q = MvPolynomial.C (Q.coeff 0) := by
        have h0 : Q.degreeOf 0 = 0 := le_antisymm ((MvPolynomial.degreeOf_le_totalDegree Q 0).trans (by omega)) (Nat.zero_le _)
        have h1 : Q.degreeOf 1 = 0 := le_antisymm ((MvPolynomial.degreeOf_le_totalDegree Q 1).trans (by omega)) (Nat.zero_le _)
        exact eq_C_of_degreeOf_zero Q h0 h1
      rw [hQC, ← map_mul, MvPolynomial.totalDegree_C]
    omega

private lemma isPrim_reversal {P : Bivariate} (hP : IsPrim P) : IsPrim (reversal P) := by
  refine ⟨reversal_ne_zero hP.1, fun p hp hpdvd => hP.2 p hp fun m => ?_⟩
  by_cases hm : m ∈ P.support
  · rw [← reversal_coeff P m hm]; exact hpdvd _
  · rw [MvPolynomial.notMem_support_iff.mp hm]; exact dvd_zero _

private lemma clear_denom_fin2 (f : MvPolynomial (Fin 2) ℚ) :
    ∃ (d : ℕ) (fZ : Bivariate), 0 < d ∧
      MvPolynomial.C (d : ℚ) * f = MvPolynomial.map (algebraMap ℤ ℚ) fZ := by
  let d : ℕ := ∏ m ∈ f.support, (f.coeff m).den
  have hd_pos : 0 < d := Finset.prod_pos fun m _ => (f.coeff m).pos
  have hdvd : ∀ m ∈ f.support, (f.coeff m).den ∣ d := fun m hm => Finset.dvd_prod_of_mem _ hm
  let fZ : Bivariate := ∑ m ∈ f.support,
    MvPolynomial.monomial m ((f.coeff m).num * ((d / (f.coeff m).den : ℕ) : ℤ))
  refine ⟨d, fZ, hd_pos, ?_⟩
  ext m
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
  simp only [fZ, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ f.support
  · rw [Finset.sum_eq_single m]
    · simp only [↓reduceIte, map_mul, eq_intCast, Int.cast_natCast]
      have hq : (f.coeff m).num / ((f.coeff m).den : ℚ) = f.coeff m := Rat.num_div_den (f.coeff m)
      have hden0 : ((f.coeff m).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (f.coeff m).den_nz
      have hdiv : ((d / (f.coeff m).den : ℕ) : ℚ) * ((f.coeff m).den : ℚ) = (d : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel (hdvd m hm)
      calc (d : ℚ) * f.coeff m
          = ((d / (f.coeff m).den : ℕ) : ℚ) * ((f.coeff m).den : ℚ) * ((f.coeff m).num / ((f.coeff m).den : ℚ)) := by
              rw [hdiv, hq]
        _ = ((f.coeff m).num : ℚ) * ((d / (f.coeff m).den : ℕ) : ℚ) := by field_simp
    · intro m' _ hne; rw [if_neg hne]
    · intro h; exact absurd hm h
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero, map_zero]
    · intro m' hm'; rw [if_neg (fun h => hm (by subst h; exact hm'))]

private lemma irreducible_map_rat {P : Bivariate} (hP : Irreducible P) (hd : 0 < P.totalDegree) :
    Irreducible (MvPolynomial.map (algebraMap ℤ ℚ) P) := by
  have hprim : IsPrim P := isPrim_of_irreducible hP hd
  have hPℚ_ne : MvPolynomial.map (algebraMap ℤ ℚ) P ≠ 0 := fun h =>
    hP.ne_zero (MvPolynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective (by simpa using h))
  refine ⟨fun hu => ?_, fun A B hAB => ?_⟩
  · have hdeg0 : (MvPolynomial.map (algebraMap ℤ ℚ) P).degreeOf 0 = 0 := by
      rcases hu with ⟨u, hu⟩
      have h1 : (MvPolynomial.map (algebraMap ℤ ℚ) P * ((u⁻¹ : (MvPolynomial (Fin 2) ℚ)ˣ) : MvPolynomial (Fin 2) ℚ)).degreeOf 0 = 0 := by
        rw [← hu, Units.mul_inv]; simp
      rw [degreeOf_mul_fin2 hPℚ_ne u⁻¹.ne_zero 0] at h1; omega
    have hdeg1 : (MvPolynomial.map (algebraMap ℤ ℚ) P).degreeOf 1 = 0 := by
      rcases hu with ⟨u, hu⟩
      have h1 : (MvPolynomial.map (algebraMap ℤ ℚ) P * ((u⁻¹ : (MvPolynomial (Fin 2) ℚ)ˣ) : MvPolynomial (Fin 2) ℚ)).degreeOf 1 = 0 := by
        rw [← hu, Units.mul_inv]; simp
      rw [degreeOf_mul_fin2 hPℚ_ne u⁻¹.ne_zero 1] at h1; omega
    rw [degreeOf_map_eq Int.cast_injective] at hdeg0 hdeg1
    have hPC := eq_C_of_degreeOf_zero P hdeg0 hdeg1
    rw [hPC, MvPolynomial.totalDegree_C] at hd; omega
  · have hA0 : A ≠ 0 := fun h => hPℚ_ne (by rw [hAB, h, zero_mul])
    have hB0 : B ≠ 0 := fun h => hPℚ_ne (by rw [hAB, h, mul_zero])
    rcases clear_denom_fin2 A with ⟨dA, AZ, hdA, hAZ⟩
    rcases clear_denom_fin2 B with ⟨dB, BZ, hdB, hBZ⟩
    have hAZ0 : AZ ≠ 0 := fun h => hA0 (by
      have h1 := hAZ; rw [h, map_zero] at h1
      have hd0 : (MvPolynomial.C (dA : ℚ) : MvPolynomial (Fin 2) ℚ) ≠ 0 := fun hC =>
        hdA.ne' (Nat.cast_eq_zero.mp (MvPolynomial.C_eq_zero.mp hC))
      exact (mul_eq_zero.mp h1).resolve_left hd0)
    have hBZ0 : BZ ≠ 0 := fun h => hB0 (by
      have h1 := hBZ; rw [h, map_zero] at h1
      have hd0 : (MvPolynomial.C (dB : ℚ) : MvPolynomial (Fin 2) ℚ) ≠ 0 := fun hC =>
        hdB.ne' (Nat.cast_eq_zero.mp (MvPolynomial.C_eq_zero.mp hC))
      exact (mul_eq_zero.mp h1).resolve_left hd0)
    rcases exists_prim_factor hAZ0 with ⟨cA, A₀, hcA, hA₀_prim, hA₀⟩
    rcases exists_prim_factor hBZ0 with ⟨cB, B₀, hcB, hB₀_prim, hB₀⟩
    have hprod_eq : MvPolynomial.C ((dA * dB : ℕ) : ℤ) * P =
        MvPolynomial.C ((cA * cB : ℕ) : ℤ) * (A₀ * B₀) := by
      apply MvPolynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
      rw [map_mul, map_mul, map_mul, MvPolynomial.map_C, MvPolynomial.map_C]
      have hd_cast : algebraMap ℤ ℚ ((dA * dB : ℕ) : ℤ) = (dA : ℚ) * (dB : ℚ) := by push_cast; rfl
      have hc_cast : algebraMap ℤ ℚ ((cA * cB : ℕ) : ℤ) = (cA : ℚ) * (cB : ℚ) := by push_cast; rfl
      rw [hd_cast, hc_cast, map_mul, map_mul]
      calc MvPolynomial.C (dA : ℚ) * MvPolynomial.C (dB : ℚ) * MvPolynomial.map (algebraMap ℤ ℚ) P
          = (MvPolynomial.C (dA : ℚ) * A) * (MvPolynomial.C (dB : ℚ) * B) := by rw [hAB]; ring
        _ = MvPolynomial.map (algebraMap ℤ ℚ) AZ * MvPolynomial.map (algebraMap ℤ ℚ) BZ := by rw [hAZ, hBZ]
        _ = MvPolynomial.C (cA : ℚ) * MvPolynomial.C (cB : ℚ) *
              (MvPolynomial.map (algebraMap ℤ ℚ) A₀ * MvPolynomial.map (algebraMap ℤ ℚ) B₀) := by
              rw [hA₀, hB₀, map_mul, map_mul, MvPolynomial.map_C, MvPolynomial.map_C]
              have h1 : algebraMap ℤ ℚ (cA : ℤ) = (cA : ℚ) := by push_cast; rfl
              have h2 : algebraMap ℤ ℚ (cB : ℤ) = (cB : ℚ) := by push_cast; rfl
              rw [h1, h2]; ring
    have hAB_prim : IsPrim (A₀ * B₀) := isPrim_mul hA₀_prim hB₀_prim
    have hdiv_same : ∀ (x y : ℕ) (F G : Bivariate), 0 < x → 0 < y → IsPrim G →
        MvPolynomial.C (x : ℤ) * F = MvPolynomial.C (y : ℤ) * G → x ∣ y := by
      intro x y F G hx hy hG heq
      by_contra hnd
      let g := Nat.gcd x y
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left y hx
      have hne1 : x / g ≠ 1 := fun h => hnd (by
        have hxg : x = g := by rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left x y), h, mul_one]
        rw [hxg]; exact Nat.gcd_dvd_right x y)
      rcases Nat.exists_prime_and_dvd hne1 with ⟨p, hp, hpd⟩
      have hcop : Nat.Coprime (x / g) (y / g) := Nat.coprime_div_gcd_div_gcd hg_pos
      have hp_ndvd : ¬ (p ∣ y / g) := fun h => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpd h)
      apply hG.2 p hp
      intro m
      have hcm := congr_arg (MvPolynomial.coeff m) heq
      simp only [MvPolynomial.coeff_C_mul] at hcm
      have hx_eq : (x : ℤ) = (g : ℤ) * ((x / g : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)).symm
      have hy_eq : (y : ℤ) = (g : ℤ) * ((y / g : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)).symm
      rw [hx_eq, hy_eq, mul_assoc, mul_assoc] at hcm
      have hcm' : ((x / g : ℕ) : ℤ) * F.coeff m = ((y / g : ℕ) : ℤ) * G.coeff m :=
        mul_left_cancel₀ (Nat.cast_ne_zero.mpr hg_pos.ne') hcm
      have hpd' : (p : ℤ) ∣ ((y / g : ℕ) : ℤ) * G.coeff m :=
        hcm' ▸ dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpd) _
      exact (Int.prime_iff_natAbs_prime.mpr (by simpa using hp) |>.dvd_or_dvd hpd').resolve_left
        (fun h => hp_ndvd (Int.natCast_dvd_natCast.mp h))
    have hc_eq : dA * dB = cA * cB :=
      Nat.dvd_antisymm
        (hdiv_same (dA * dB) (cA * cB) P (A₀ * B₀) (Nat.mul_pos hdA hdB) (Nat.mul_pos hcA hcB) hAB_prim hprod_eq)
        (hdiv_same (cA * cB) (dA * dB) (A₀ * B₀) P (Nat.mul_pos hcA hcB) (Nat.mul_pos hdA hdB) hprim hprod_eq.symm)
    rw [hc_eq] at hprod_eq
    have hP_eq : P = A₀ * B₀ := by
      have hc0 : (MvPolynomial.C ((cA * cB : ℕ) : ℤ) : Bivariate) ≠ 0 := by
        intro hC
        have : ((cA * cB : ℕ) : ℤ) = 0 := MvPolynomial.C_injective (Fin 2) ℤ (by simpa using hC)
        exact (Nat.mul_pos hcA hcB).ne' (Nat.cast_eq_zero.mp this)
      exact mul_left_cancel₀ hc0 hprod_eq
    rcases hP.isUnit_or_isUnit hP_eq with hu | hu
    · left
      have hA_eq : A = MvPolynomial.C ((cA : ℚ) / dA) * MvPolynomial.map (algebraMap ℤ ℚ) A₀ := by
        have hd0 : (MvPolynomial.C (dA : ℚ) : MvPolynomial (Fin 2) ℚ) ≠ 0 := by
          intro hC; exact hdA.ne' (Nat.cast_eq_zero.mp (MvPolynomial.C_injective (Fin 2) ℚ (by simpa using hC)))
        apply mul_left_cancel₀ hd0
        rw [hAZ, hA₀, map_mul, MvPolynomial.map_C]
        have h1 : algebraMap ℤ ℚ (cA : ℤ) = (cA : ℚ) := by push_cast; rfl
        rw [h1, ← mul_assoc, ← map_mul]
        congr 2; field_simp [Nat.cast_ne_zero.mpr hdA.ne']
      rw [hA_eq]
      exact (IsUnit.map MvPolynomial.C (isUnit_iff_ne_zero.mpr
        (div_ne_zero (Nat.cast_ne_zero.mpr hcA.ne') (Nat.cast_ne_zero.mpr hdA.ne')))).mul
        (hu.map (MvPolynomial.map (algebraMap ℤ ℚ)))
    · right
      have hB_eq : B = MvPolynomial.C ((cB : ℚ) / dB) * MvPolynomial.map (algebraMap ℤ ℚ) B₀ := by
        have hd0 : (MvPolynomial.C (dB : ℚ) : MvPolynomial (Fin 2) ℚ) ≠ 0 := by
          intro hC; exact hdB.ne' (Nat.cast_eq_zero.mp (MvPolynomial.C_injective (Fin 2) ℚ (by simpa using hC)))
        apply mul_left_cancel₀ hd0
        rw [hBZ, hB₀, map_mul, MvPolynomial.map_C]
        have h1 : algebraMap ℤ ℚ (cB : ℤ) = (cB : ℚ) := by push_cast; rfl
        rw [h1, ← mul_assoc, ← map_mul]
        congr 2; field_simp [Nat.cast_ne_zero.mpr hdB.ne']
      rw [hB_eq]
      exact (IsUnit.map MvPolynomial.C (isUnit_iff_ne_zero.mpr
        (div_ne_zero (Nat.cast_ne_zero.mpr hcB.ne') (Nat.cast_ne_zero.mpr hdB.ne')))).mul
        (hu.map (MvPolynomial.map (algebraMap ℤ ℚ)))

private lemma not_dvd_reversal_rat {P : Bivariate} (hP : Irreducible P) (hd : 0 < P.totalDegree)
    (hrev : reversal P ≠ P ∧ reversal P ≠ -P) :
    ¬ (MvPolynomial.map (algebraMap ℤ ℚ) P ∣ MvPolynomial.map (algebraMap ℤ ℚ) (reversal P)) := by
  rintro ⟨Q, hQ⟩
  have hPℚ_ne : MvPolynomial.map (algebraMap ℤ ℚ) P ≠ 0 := fun h =>
    hP.ne_zero (MvPolynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective (by simpa using h))
  have hRℚ_ne : MvPolynomial.map (algebraMap ℤ ℚ) (reversal P) ≠ 0 := fun h =>
    reversal_ne_zero hP.ne_zero (MvPolynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective (by simpa using h))
  have hQ0 : Q ≠ 0 := fun h => hRℚ_ne (by rw [hQ, h, mul_zero])
  have hdeg0 : Q.degreeOf 0 = 0 := by
    have h1 := degreeOf_mul_fin2 hPℚ_ne hQ0 0
    rw [← hQ, degreeOf_map_eq Int.cast_injective, degreeOf_map_eq Int.cast_injective] at h1
    have hle := degreeOf_reversal_le P 0
    omega
  have hdeg1 : Q.degreeOf 1 = 0 := by
    have h1 := degreeOf_mul_fin2 hPℚ_ne hQ0 1
    rw [← hQ, degreeOf_map_eq Int.cast_injective, degreeOf_map_eq Int.cast_injective] at h1
    have hle := degreeOf_reversal_le P 1
    omega
  let q : ℚ := Q.coeff 0
  have hQC : Q = MvPolynomial.C q := eq_C_of_degreeOf_zero Q hdeg0 hdeg1
  have hZ : MvPolynomial.C (q.den : ℤ) * reversal P = MvPolynomial.C q.num * P := by
    apply MvPolynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
    rw [map_mul, map_mul, MvPolynomial.map_C, MvPolynomial.map_C, hQ, hQC]
    have hden_cast : algebraMap ℤ ℚ (q.den : ℤ) = (q.den : ℚ) := by push_cast; rfl
    have hnum_cast : algebraMap ℤ ℚ q.num = (q.num : ℚ) := rfl
    rw [hden_cast, hnum_cast]
    have hqd : (q.den : ℚ) * q = q.num := by
      have := Rat.num_div_den q
      have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      field_simp at this ⊢; linarith
    calc MvPolynomial.C (q.den : ℚ) * (MvPolynomial.map (algebraMap ℤ ℚ) P * MvPolynomial.C q)
        = MvPolynomial.C ((q.den : ℚ) * q) * MvPolynomial.map (algebraMap ℤ ℚ) P := by
            rw [map_mul]; ring
      _ = MvPolynomial.C (q.num : ℚ) * MvPolynomial.map (algebraMap ℤ ℚ) P := by rw [hqd]
  have hP_prim : IsPrim P := isPrim_of_irreducible hP hd
  have hR_prim : IsPrim (reversal P) := isPrim_reversal hP_prim
  have hden1 : q.den = 1 := by
    by_contra hne
    rcases Nat.exists_prime_and_dvd hne with ⟨p, hp, hpd⟩
    apply hP_prim.2 p hp
    intro m
    have hcm := congr_arg (MvPolynomial.coeff m) hZ
    simp only [MvPolynomial.coeff_C_mul] at hcm
    have hpd' : (p : ℤ) ∣ q.num * P.coeff m := hcm ▸ dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpd) _
    have hnd : ¬ ((p : ℤ) ∣ q.num) := fun h => by
      have h1 : p ∣ q.num.natAbs := Int.natCast_dvd.mp h
      exact hp.not_dvd_one (q.reduced ▸ Nat.dvd_gcd h1 hpd)
    exact (Int.prime_iff_natAbs_prime.mpr (by simpa using hp) |>.dvd_or_dvd hpd').resolve_left hnd
  have hnum1 : q.num.natAbs = 1 := by
    by_contra hne
    rcases Nat.exists_prime_and_dvd hne with ⟨p, hp, hpd⟩
    apply hR_prim.2 p hp
    intro m
    have hcm := congr_arg (MvPolynomial.coeff m) hZ
    simp only [MvPolynomial.coeff_C_mul, hden1, Nat.cast_one, one_mul] at hcm
    exact hcm.symm ▸ dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hpd) _
  rw [hden1, Nat.cast_one, map_one, one_mul] at hZ
  rcases Int.natAbs_eq_iff.mp hnum1 with h1 | hm1
  · exact hrev.1 (by simpa [h1] using hZ)
  · exact hrev.2 (by simpa [hm1] using hZ)

private lemma exists_elim_poly_rat {P R : MvPolynomial (Fin 2) ℚ}
    (hP_irr : Irreducible P) (hndvd : ¬ (P ∣ R)) :
    ∃ (U V Δ : MvPolynomial (Fin 2) ℚ), Δ ≠ 0 ∧ Δ.degreeOf 0 = 0 ∧ U * P + V * R = Δ := by
  let e := MvPolynomial.finSuccEquiv ℚ 1
  let P1 : Polynomial (MvPolynomial (Fin 1) ℚ) := e P
  let R1 : Polynomial (MvPolynomial (Fin 1) ℚ) := e R
  by_cases hdeg : P1.natDegree = 0
  · refine ⟨1, 0, P, hP_irr.ne_zero, ?_, by ring⟩
    rw [degreeOf_zero_eq_natDegree_finSucc]; exact hdeg
  · have hP1_irr : Irreducible P1 := hP_irr.map e.toRingEquiv.toMulEquiv
    have hndvd1 : ¬ (P1 ∣ R1) := fun ⟨q, hq⟩ => hndvd ⟨e.symm q, e.injective (by simp [P1, R1, hq])⟩
    have hP1_prim : P1.IsPrimitive := by
      rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
      intro r hr
      rcases hr with ⟨q, hq⟩
      rcases hP1_irr.isUnit_or_isUnit hq with hu | hu
      · exact Polynomial.isUnit_C.mp hu
      · exfalso
        have hq0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        have hP1_C : P1 = Polynomial.C (r * q.coeff 0) := by
          conv_lhs => rw [hq, Polynomial.eq_C_of_natDegree_eq_zero hq0]
          rw [← map_mul]
        have : P1.natDegree = 0 := by rw [hP1_C, Polynomial.natDegree_C]
        exact hdeg this
    let S := MvPolynomial (Fin 1) ℚ
    let K := FractionRing S
    let incl : S →+* K := algebraMap S K
    have hinj : Function.Injective incl := IsFractionRing.injective S K
    have hP_K_irr : Irreducible (P1.map incl) :=
      (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hP1_prim).mp hP1_irr
    have hndvd_K : ¬ (P1.map incl ∣ R1.map incl) := by
      intro hdvd
      exact hndvd1 ((hP1_prim.dvd_iff_fraction_map_dvd_fraction_map K).mpr hdvd)
    have hcop : IsCoprime (P1.map incl) (R1.map incl) :=
      hP_K_irr.coprime_iff_not_dvd.mpr hndvd_K
    rcases hcop with ⟨uK, vK, huvK⟩
    have hclear : ∀ f : Polynomial K, ∃ (c : S) (fS : Polynomial S), c ≠ 0 ∧
        Polynomial.C (incl c) * f = fS.map incl := by
      intro f
      let den : ℕ → S := fun k => (IsLocalization.sec (nonZeroDivisors S) (f.coeff k)).2.val
      let num : ℕ → S := fun k => (IsLocalization.sec (nonZeroDivisors S) (f.coeff k)).1
      let c : S := ∏ k ∈ f.support, den k
      have hc_ne : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ =>
        nonZeroDivisors.ne_zero (IsLocalization.sec (nonZeroDivisors S) (f.coeff k)).2.2
      let fS : Polynomial S := ∑ k ∈ f.support,
        Polynomial.monomial k (num k * (∏ j ∈ f.support.erase k, den j))
      refine ⟨c, fS, hc_ne, ?_⟩
      ext k
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
      simp only [fS, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hk : k ∈ f.support
      · rw [Finset.sum_eq_single k]
        · simp only [↓reduceIte, map_mul]
          have hc_split : c = den k * ∏ j ∈ f.support.erase k, den j :=
            (Finset.mul_prod_erase f.support den hk).symm
          have hsec : incl (den k) * f.coeff k = incl (num k) := by
            have := IsLocalization.sec_spec' (nonZeroDivisors S) (f.coeff k)
            simpa [den, num, mul_comm] using this.symm
          rw [hc_split, map_mul]
          calc incl (den k) * incl (∏ j ∈ f.support.erase k, den j) * f.coeff k
              = (incl (den k) * f.coeff k) * incl (∏ j ∈ f.support.erase k, den j) := by ring
            _ = incl (num k) * incl (∏ j ∈ f.support.erase k, den j) := by rw [hsec]
        · intro k' _ hne; rw [if_neg hne]
        · intro h; exact absurd hk h
      · rw [Finset.sum_eq_zero]
        · rw [Polynomial.notMem_support_iff.mp hk, mul_zero, map_zero]
        · intro k' hk'; rw [if_neg (fun h => hk (by subst h; exact hk'))]
    rcases hclear uK with ⟨c₁, uS, hc₁, huS⟩
    rcases hclear vK with ⟨c₂, vS, hc₂, hvS⟩
    have hbez : (Polynomial.C c₂ * uS) * P1 + (Polynomial.C c₁ * vS) * R1 = Polynomial.C (c₁ * c₂) := by
      apply Polynomial.map_injective incl hinj
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_mul]
      calc Polynomial.C (incl c₂) * uS.map incl * P1.map incl +
            Polynomial.C (incl c₁) * vS.map incl * R1.map incl
          = Polynomial.C (incl c₂) * (Polynomial.C (incl c₁) * uK) * P1.map incl +
            Polynomial.C (incl c₁) * (Polynomial.C (incl c₂) * vK) * R1.map incl := by
              rw [← huS, ← hvS]
        _ = Polynomial.C (incl c₁) * Polynomial.C (incl c₂) * (uK * P1.map incl + vK * R1.map incl) := by ring
        _ = Polynomial.C (incl c₁) * Polynomial.C (incl c₂) := by rw [huvK, mul_one]
    refine ⟨e.symm (Polynomial.C c₂ * uS), e.symm (Polynomial.C c₁ * vS), e.symm (Polynomial.C (c₁ * c₂)), ?_, ?_, ?_⟩
    · intro h0
      have : Polynomial.C (c₁ * c₂) = 0 := by simpa using congr_arg e h0
      exact mul_ne_zero hc₁ hc₂ (Polynomial.C_eq_zero.mp this)
    · rw [degreeOf_zero_eq_natDegree_finSucc, AlgEquiv.apply_symm_apply, Polynomial.natDegree_C]
    · apply e.injective
      simp [P1, R1, hbez]

private lemma isRelPrime_complex {P : Bivariate} (hP : Irreducible P) (hd : 0 < P.totalDegree)
    (hrev : reversal P ≠ P ∧ reversal P ≠ -P) :
    IsRelPrime (MvPolynomial.map (algebraMap ℤ ℂ) P) (MvPolynomial.map (algebraMap ℤ ℂ) (reversal P)) := by
  let Pℚ := MvPolynomial.map (algebraMap ℤ ℚ) P
  let Rℚ := MvPolynomial.map (algebraMap ℤ ℚ) (reversal P)
  have hPℚ_irr : Irreducible Pℚ := irreducible_map_rat hP hd
  have hndvd : ¬ (Pℚ ∣ Rℚ) := not_dvd_reversal_rat hP hd hrev
  rcases exists_elim_poly_rat hPℚ_irr hndvd with ⟨U₀, V₀, Δ₀, hΔ₀_ne, hΔ₀_deg, hbez₀⟩
  let σ : Equiv.Perm (Fin 2) := Equiv.swap (0 : Fin 2) 1
  let sw : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ := MvPolynomial.renameEquiv ℚ σ
  have hswP_irr : Irreducible (sw Pℚ) := hPℚ_irr.map sw.toRingEquiv.toMulEquiv
  have hsw_ndvd : ¬ (sw Pℚ ∣ sw Rℚ) := fun ⟨q, hq⟩ => hndvd ⟨sw.symm q, sw.injective (by simp [hq])⟩
  rcases exists_elim_poly_rat hswP_irr hsw_ndvd with ⟨U₁', V₁', Δ₁', hΔ₁'_ne, hΔ₁'_deg, hbez₁'⟩
  let U₁ := sw.symm U₁'
  let V₁ := sw.symm V₁'
  let Δ₁ := sw.symm Δ₁'
  have hΔ₁_ne : Δ₁ ≠ 0 := fun h => hΔ₁'_ne (by simpa [Δ₁] using congr_arg sw h)
  have hΔ₁_deg : Δ₁.degreeOf 1 = 0 := by
    rw [MvPolynomial.degreeOf_eq_sup]
    apply Nat.eq_zero_of_le_zero
    rw [Finset.sup_le_iff]
    intro m hm
    have hmem : Finsupp.mapDomain σ m ∈ Δ₁'.support := by
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      have hEq : Δ₁' = sw Δ₁ := (sw.apply_symm_apply Δ₁').symm
      rw [hEq, MvPolynomial.renameEquiv_apply, MvPolynomial.coeff_rename_mapDomain σ σ.injective]
      exact hm
    have hle := Finset.le_sup (f := fun d : Fin 2 →₀ ℕ => d 0) hmem
    rw [← MvPolynomial.degreeOf_eq_sup, hΔ₁'_deg] at hle
    have h0 : (0 : Fin 2) = σ 1 := by decide
    have heval : (Finsupp.mapDomain σ m) 0 = m 1 := by
      rw [h0, Finsupp.mapDomain_apply σ.injective]
    omega
  have hbez₁ : U₁ * Pℚ + V₁ * Rℚ = Δ₁ := by
    apply sw.injective
    simp [U₁, V₁, Δ₁, hbez₁']
  let ι : ℚ →+* ℂ := algebraMap ℚ ℂ
  have hι_inj : Function.Injective ι := RingHom.injective ι
  have hcomp : ∀ f : Bivariate, MvPolynomial.map ι (MvPolynomial.map (algebraMap ℤ ℚ) f) =
      MvPolynomial.map (algebraMap ℤ ℂ) f := by
    intro f; rw [MvPolynomial.map_map]; congr 1
  intro D hDP hDR
  have hD0 : D ≠ 0 := fun h => by
    rw [h, zero_dvd_iff] at hDP
    exact hP.ne_zero (MvPolynomial.map_injective (algebraMap ℤ ℂ) Int.cast_injective (by simpa using hDP))
  have hD_dvd0 : D ∣ MvPolynomial.map ι Δ₀ := by
    have h1 := congr_arg (MvPolynomial.map ι) hbez₀
    simp only [map_add, map_mul, Pℚ, Rℚ, hcomp] at h1
    rw [← h1]
    exact dvd_add (dvd_mul_of_dvd_right hDP _) (dvd_mul_of_dvd_right hDR _)
  have hD_dvd1 : D ∣ MvPolynomial.map ι Δ₁ := by
    have h1 := congr_arg (MvPolynomial.map ι) hbez₁
    simp only [map_add, map_mul, Pℚ, Rℚ, hcomp] at h1
    rw [← h1]
    exact dvd_add (dvd_mul_of_dvd_right hDP _) (dvd_mul_of_dvd_right hDR _)
  rcases hD_dvd0 with ⟨Q₀, hQ₀⟩
  rcases hD_dvd1 with ⟨Q₁, hQ₁⟩
  have hΔ₀ℂ_ne : MvPolynomial.map ι Δ₀ ≠ 0 := fun h => hΔ₀_ne (MvPolynomial.map_injective ι hι_inj (by simpa using h))
  have hΔ₁ℂ_ne : MvPolynomial.map ι Δ₁ ≠ 0 := fun h => hΔ₁_ne (MvPolynomial.map_injective ι hι_inj (by simpa using h))
  have hQ₀_ne : Q₀ ≠ 0 := fun h => hΔ₀ℂ_ne (by rw [hQ₀, h, mul_zero])
  have hQ₁_ne : Q₁ ≠ 0 := fun h => hΔ₁ℂ_ne (by rw [hQ₁, h, mul_zero])
  have hDd0 : D.degreeOf 0 = 0 := by
    have h := degreeOf_mul_fin2 hD0 hQ₀_ne 0
    rw [← hQ₀, degreeOf_map_eq hι_inj, hΔ₀_deg] at h; omega
  have hDd1 : D.degreeOf 1 = 0 := by
    have h := degreeOf_mul_fin2 hD0 hQ₁_ne 1
    rw [← hQ₁, degreeOf_map_eq hι_inj, hΔ₁_deg] at h; omega
  rw [eq_C_of_degreeOf_zero D hDd0 hDd1]
  have hc0 : D.coeff 0 ≠ 0 := fun h => hD0 (by rw [eq_C_of_degreeOf_zero D hDd0 hDd1, h, map_zero])
  exact IsUnit.map MvPolynomial.C (isUnit_iff_ne_zero.mpr hc0)

/-! ### Part 3: Bihomogeneous rank-nullity dimension bound -/

private def box (M N : ℕ) : Submodule ℂ (MvPolynomial (Fin 2) ℂ) where
  carrier := {f | ∀ m ∈ f.support, m 0 ≤ M ∧ m 1 ≤ N}
  add_mem' := fun {f g} hf hg m hm => by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact hf m h
    · exact hg m h
  zero_mem' := fun m hm => by simp at hm
  smul_mem' := fun c f hf m hm => by
    apply hf m
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    rw [MvPolynomial.coeff_smul, smul_eq_mul] at hm
    exact right_ne_zero_of_mul hm

private lemma mem_box_iff (M N : ℕ) (f : MvPolynomial (Fin 2) ℂ) :
    f ∈ box M N ↔ f.degreeOf 0 ≤ M ∧ f.degreeOf 1 ≤ N := by
  change (∀ m ∈ f.support, m 0 ≤ M ∧ m 1 ≤ N) ↔ _
  rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff, Finset.sup_le_iff]
  exact ⟨fun h => ⟨fun m hm => (h m hm).1, fun m hm => (h m hm).2⟩,
    fun ⟨h0, h1⟩ m hm => ⟨h0 m hm, h1 m hm⟩⟩

private def boxBasis (M N : ℕ) : Module.Basis (Fin (M + 1) × Fin (N + 1)) ℂ (box M N) :=
  let v : Fin (M + 1) × Fin (N + 1) → box M N := fun p =>
    ⟨MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![p.1.val, p.2.val]) (1 : ℂ), by
      intro m hm
      have h1 : m = Finsupp.equivFunOnFinite.symm ![p.1.val, p.2.val] := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hm
        split_ifs at hm with heq
        · exact heq.symm
        · exact absurd rfl hm
      subst h1
      exact ⟨Nat.lt_succ_iff.mp p.1.isLt, Nat.lt_succ_iff.mp p.2.isLt⟩⟩
  Module.Basis.mk (v := v)
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc p
      have h0 := congr_arg (fun x : box M N => x.val.coeff (Finsupp.equivFunOnFinite.symm ![p.1.val, p.2.val])) hc
      simp only [v, ZeroMemClass.coe_zero, MvPolynomial.coeff_zero, AddSubmonoidClass.coe_finsetSum,
        SetLike.val_smul, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
        smul_eq_mul] at h0
      rw [Finset.sum_eq_single p] at h0
      · simpa using h0
      · intro q _ hqp
        rw [if_neg, mul_zero]
        intro heq
        apply hqp
        have h0' : q.1.val = p.1.val := congr_arg (fun d : Fin 2 →₀ ℕ => d 0) heq
        have h1' : q.2.val = p.2.val := congr_arg (fun d : Fin 2 →₀ ℕ => d 1) heq
        exact Prod.ext (Fin.ext h0') (Fin.ext h1')
      · intro h; exact absurd (Finset.mem_univ p) h)
    (by
      intro ⟨f, hf⟩ _
      have heq : (⟨f, hf⟩ : box M N) = ∑ m ∈ f.support.attach, f.coeff m.1 •
          (⟨MvPolynomial.monomial m.1 (1 : ℂ), by
            intro d hd
            rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hd
            split_ifs at hd with hdm
            · subst hdm; exact hf m.1 m.2
            · exact absurd rfl hd⟩ : box M N) := by
        apply Subtype.ext
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
        rw [Finset.sum_attach (s := f.support) (f := fun m => f.coeff m • MvPolynomial.monomial m (1 : ℂ))]
        conv_lhs => rw [f.as_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [heq]
      refine Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ ?_
      have hlt0 : m.1 0 < M + 1 := Nat.lt_succ_of_le (hf m.1 m.2).1
      have hlt1 : m.1 1 < N + 1 := Nat.lt_succ_of_le (hf m.1 m.2).2
      have hmem_range : (⟨MvPolynomial.monomial m.1 (1 : ℂ), fun d hd => by
            rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hd
            split_ifs at hd with hdm
            · subst hdm; exact hf m.1 m.2
            · exact absurd rfl hd⟩ : box M N) ∈ Set.range v := by
        refine ⟨(⟨m.1 0, hlt0⟩, ⟨m.1 1, hlt1⟩), Subtype.ext ?_⟩
        dsimp only [v]
        congr 1; congr 1; ext i; fin_cases i <;> rfl
      exact Submodule.subset_span hmem_range)

private lemma finrank_box (M N : ℕ) :
    FiniteDimensional ℂ (box M N) ∧ Module.finrank ℂ (box M N) = (M + 1) * (N + 1) := by
  let b := boxBasis M N
  exact ⟨Module.Finite.of_basis b, by rw [Module.finrank_eq_card_basis b]; simp⟩

private lemma finrank_quotient_le_bihom {F G : MvPolynomial (Fin 2) ℂ}
    (hF : F ≠ 0) (hG : G ≠ 0) (hcop : IsRelPrime F G) :
    let B := MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {F, G}
    FiniteDimensional ℂ B ∧
    Module.finrank ℂ B ≤ F.degreeOf 0 * G.degreeOf 1 + G.degreeOf 0 * F.degreeOf 1 := by
  intro B
  let a₁ := F.degreeOf 0; let b₁ := F.degreeOf 1
  let a₂ := G.degreeOf 0; let b₂ := G.degreeOf 1
  let π : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] B :=
    (Ideal.Quotient.mkₐ ℂ (Ideal.span {F, G})).toLinearMap
  have hbox_bound : ∀ M N : ℕ, a₁ + a₂ ≤ M → b₁ + b₂ ≤ N →
      Module.finrank ℂ (Submodule.map π (box M N)) ≤ a₁ * b₂ + a₂ * b₁ := by
    intro M N hM hN
    have : FiniteDimensional ℂ (box M N) := (finrank_box M N).1
    have : FiniteDimensional ℂ (box (M - a₁) (N - b₁)) := (finrank_box _ _).1
    have : FiniteDimensional ℂ (box (M - a₂) (N - b₂)) := (finrank_box _ _).1
    have : FiniteDimensional ℂ (box (M - (a₁ + a₂)) (N - (b₁ + b₂))) := (finrank_box _ _).1
    let Φ : (box (M - a₁) (N - b₁) × box (M - a₂) (N - b₂)) →ₗ[ℂ] box M N :=
      { toFun := fun p => ⟨p.1.val * F + p.2.val * G, by
          refine (box M N).add_mem ?_ ?_
          · rw [mem_box_iff]
            by_cases h1 : p.1.val = 0
            · simp [h1]
            · rw [degreeOf_mul_fin2 h1 hF 0, degreeOf_mul_fin2 h1 hF 1]
              have hp := (mem_box_iff _ _ _).mp p.1.2
              exact ⟨by omega, by omega⟩
          · rw [mem_box_iff]
            by_cases h2 : p.2.val = 0
            · simp [h2]
            · rw [degreeOf_mul_fin2 h2 hG 0, degreeOf_mul_fin2 h2 hG 1]
              have hp := (mem_box_iff _ _ _).mp p.2.2
              exact ⟨by omega, by omega⟩⟩
        map_add' := fun p q => Subtype.ext (by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; ring)
        map_smul' := fun c p => Subtype.ext (by simp) }
    let ι : box (M - (a₁ + a₂)) (N - (b₁ + b₂)) →ₗ[ℂ]
        (box (M - a₁) (N - b₁) × box (M - a₂) (N - b₂)) :=
      { toFun := fun q =>
          (⟨q.val * G, by
              rw [mem_box_iff]
              by_cases hq : q.val = 0
              · simp [hq]
              · rw [degreeOf_mul_fin2 hq hG 0, degreeOf_mul_fin2 hq hG 1]
                have hp := (mem_box_iff _ _ _).mp q.2
                exact ⟨by omega, by omega⟩⟩,
           ⟨-(q.val * F), by
              rw [mem_box_iff]
              by_cases hq : q.val = 0
              · simp [hq]
              · have hneg : (-(q.val * F)).degreeOf 0 = (q.val * F).degreeOf 0 := by
                  simp [MvPolynomial.degreeOf_eq_sup]
                have hneg1 : (-(q.val * F)).degreeOf 1 = (q.val * F).degreeOf 1 := by
                  simp [MvPolynomial.degreeOf_eq_sup]
                rw [hneg, hneg1, degreeOf_mul_fin2 hq hF 0, degreeOf_mul_fin2 hq hF 1]
                have hp := (mem_box_iff _ _ _).mp q.2
                exact ⟨by omega, by omega⟩⟩)
        map_add' := fun q₁ q₂ => Prod.ext
          (Subtype.ext (by change (q₁.val + q₂.val) * G = q₁.val * G + q₂.val * G; ring))
          (Subtype.ext (by change -((q₁.val + q₂.val) * F) = -(q₁.val * F) + -(q₂.val * F); ring))
        map_smul' := fun c q => Prod.ext
          (Subtype.ext (by simp))
          (Subtype.ext (by simp)) }
    have hι_inj : Function.Injective ι := fun q₁ q₂ heq => by
      have h1 : q₁.val * G = q₂.val * G := congr_arg (fun p => p.1.val) heq
      exact Subtype.ext (mul_right_cancel₀ hG h1)
    have hker_eq : LinearMap.ker Φ = LinearMap.range ι := by
      ext ⟨u, w⟩
      simp only [LinearMap.mem_ker, LinearMap.mem_range]
      constructor
      · intro h0
        have heq : u.val * F + w.val * G = 0 := congr_arg Subtype.val h0
        have hdvd : F ∣ w.val * G := ⟨-u.val, by linear_combination heq⟩
        have hFw : F ∣ w.val := hcop.dvd_of_dvd_mul_right hdvd
        rcases hFw with ⟨q', hq'⟩
        let q := -q'
        have hwq : w.val = -(q * F) := by
          dsimp only [q]; rw [hq']; ring
        have huq : u.val = q * G := by
          have : u.val * F = q * G * F := by linear_combination heq - hwq * G
          exact mul_right_cancel₀ hF this
        have hq_mem : q ∈ box (M - (a₁ + a₂)) (N - (b₁ + b₂)) := by
          rw [mem_box_iff]
          by_cases hq0 : q = 0
          · simp [hq0]
          · have hu := (mem_box_iff _ _ _).mp u.2
            rw [huq, degreeOf_mul_fin2 hq0 hG 0, degreeOf_mul_fin2 hq0 hG 1] at hu
            exact ⟨by omega, by omega⟩
        exact ⟨⟨q, hq_mem⟩, Prod.ext (Subtype.ext huq.symm) (Subtype.ext hwq.symm)⟩
      · rintro ⟨q, hq⟩
        rw [← hq]
        exact Subtype.ext (by dsimp [Φ, ι]; ring)
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    rw [hker_eq, LinearMap.finrank_range_of_inj hι_inj, Module.finrank_prod,
      (finrank_box _ _).2, (finrank_box _ _).2, (finrank_box _ _).2] at hrn
    have hbox_dim := (finrank_box M N).2
    have hquot_dim : Module.finrank ℂ (box M N ⧸ LinearMap.range Φ) = a₁ * b₂ + a₂ * b₁ := by
      have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range Φ)
      rw [hbox_dim] at hq
      have h1 : a₁ ≤ M := by omega
      have h2 : b₁ ≤ N := by omega
      have h3 : a₂ ≤ M := by omega
      have h4 : b₂ ≤ N := by omega
      zify [hM, hN, h1, h2, h3, h4] at hrn hq ⊢
      nlinarith
    let f : box M N →ₗ[ℂ] B := π.comp (box M N).subtype
    have hle_ker : LinearMap.range Φ ≤ LinearMap.ker f := by
      rintro _ ⟨⟨u, w⟩, rfl⟩
      rw [LinearMap.mem_ker]
      change Ideal.Quotient.mk (Ideal.span {F, G}) (u.val * F + w.val * G) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    let f' : (box M N ⧸ LinearMap.range Φ) →ₗ[ℂ] B := Submodule.liftQ _ f hle_ker
    have hrange_eq : LinearMap.range f' = Submodule.map π (box M N) := by
      ext y; simp only [LinearMap.mem_range, Submodule.mem_map, f', f]
      constructor
      · rintro ⟨q, rfl⟩
        rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
        exact ⟨x.val, x.2, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨Submodule.Quotient.mk ⟨x, hx⟩, rfl⟩
    rw [← hrange_eq, ← hquot_dim]
    exact LinearMap.finrank_range_le f'
  have hli_bound : ∀ (n : ℕ) (v : Fin n → B), LinearIndependent ℂ v → n ≤ a₁ * b₂ + a₂ * b₁ := by
    intro n v hli
    choose f hf using fun i : Fin n => Ideal.Quotient.mk_surjective (v i)
    let M : ℕ := max (a₁ + a₂) (Finset.univ.sup fun i : Fin n => (f i).degreeOf 0)
    let N : ℕ := max (b₁ + b₂) (Finset.univ.sup fun i : Fin n => (f i).degreeOf 1)
    have hmem : ∀ i : Fin n, v i ∈ Submodule.map π (box M N) := fun i => by
      refine ⟨f i, (mem_box_iff M N (f i)).mpr ⟨?_, ?_⟩, hf i⟩
      · exact le_trans (Finset.le_sup (f := fun j : Fin n => (f j).degreeOf 0) (Finset.mem_univ i)) (le_max_right _ _)
      · exact le_trans (Finset.le_sup (f := fun j : Fin n => (f j).degreeOf 1) (Finset.mem_univ i)) (le_max_right _ _)
    let v' : Fin n → Submodule.map π (box M N) := fun i => ⟨v i, hmem i⟩
    have hli' : LinearIndependent ℂ v' := LinearIndependent.of_comp (Submodule.map π (box M N)).subtype hli
    have : FiniteDimensional ℂ (box M N) := (finrank_box M N).1
    have : FiniteDimensional ℂ (Submodule.map π (box M N)) := Module.Finite.map _ _
    calc n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
      _ ≤ Module.finrank ℂ (Submodule.map π (box M N)) := hli'.fintype_card_le_finrank
      _ ≤ a₁ * b₂ + a₂ * b₁ := hbox_bound M N (le_max_left _ _) (le_max_left _ _)
  let K := a₁ * b₂ + a₂ * b₁
  let b := Module.Basis.ofVectorSpace ℂ B
  have hfin_idx : Finite (Module.Basis.ofVectorSpaceIndex ℂ B) := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    rcases Set.Infinite.exists_subset_card_eq (Set.infinite_univ (α := Module.Basis.ofVectorSpaceIndex ℂ B)) (K + 1)
      with ⟨s, _, hs⟩
    let e : Fin (K + 1) ≃ s := (Fintype.equivFinOfCardEq (by simp [hs])).symm
    have hli : LinearIndependent ℂ (fun i : Fin (K + 1) => b (e i).val) :=
      b.linearIndependent.comp (fun i => (e i).val) (Subtype.val_injective.comp e.injective)
    have := hli_bound (K + 1) _ hli
    omega
  have : FiniteDimensional ℂ B := Module.Finite.of_basis b
  refine ⟨inferInstance, ?_⟩
  let _ : Fintype (Module.Basis.ofVectorSpaceIndex ℂ B) := Fintype.ofFinite _
  let e : Fin (Fintype.card (Module.Basis.ofVectorSpaceIndex ℂ B)) ≃ Module.Basis.ofVectorSpaceIndex ℂ B :=
    (Fintype.equivFin _).symm
  rw [Module.finrank_eq_card_basis b]
  exact hli_bound _ (fun i => b (e i)) (b.linearIndependent.comp e e.injective)

/-! ### Part 4: Complexification, coordinate change, and `finrank ℝ (CoordinateAlgebra P) ≤ 2 * d ^ 2` -/

private lemma coeff_coefficientPart (part : ℂ → ℝ) (h0 : part 0 = 0)
    (Q : MvPolynomial (Fin 4) ℂ) (m : Fin 4 →₀ ℕ) :
    (coefficientPart part Q).coeff m = part (Q.coeff m) := by
  unfold coefficientPart
  rw [MvPolynomial.coeff_sum]
  by_cases hm : m ∈ Q.support
  · rw [Finset.sum_eq_single m]
    · simp [MvPolynomial.coeff_monomial]
    · intro d _ hd; rw [MvPolynomial.coeff_monomial, if_neg hd]
    · intro h; exact absurd hm h
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hm, h0]
    · intro d hd; rw [MvPolynomial.coeff_monomial, if_neg (fun h => hm (by subst h; exact hd))]

private lemma coefficientPart_add_I_mul (Q : MvPolynomial (Fin 4) ℂ) :
    MvPolynomial.map (algebraMap ℝ ℂ) (coefficientPart Complex.re Q) +
    MvPolynomial.C Complex.I * MvPolynomial.map (algebraMap ℝ ℂ) (coefficientPart Complex.im Q) = Q := by
  ext m
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
    MvPolynomial.coeff_map, coeff_coefficientPart Complex.re Complex.zero_re,
    coeff_coefficientPart Complex.im Complex.zero_im]
  apply Complex.ext <;> simp

private lemma coefficientPart_sub_I_mul (Q : MvPolynomial (Fin 4) ℂ) :
    MvPolynomial.map (algebraMap ℝ ℂ) (coefficientPart Complex.re Q) -
    MvPolynomial.C Complex.I * MvPolynomial.map (algebraMap ℝ ℂ) (coefficientPart Complex.im Q) =
    MvPolynomial.map (starRingEnd ℂ) Q := by
  ext m
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
    MvPolynomial.coeff_map, MvPolynomial.coeff_map,
    coeff_coefficientPart Complex.re Complex.zero_re,
    coeff_coefficientPart Complex.im Complex.zero_im]
  apply Complex.ext <;> simp

private lemma finrank_complexification_eq (I : Ideal (MvPolynomial (Fin 4) ℝ)) :
    let Iℂ : Ideal (MvPolynomial (Fin 4) ℂ) := I.map (MvPolynomial.map (algebraMap ℝ ℂ))
    FiniteDimensional ℂ (MvPolynomial (Fin 4) ℂ ⧸ Iℂ) →
    FiniteDimensional ℝ (MvPolynomial (Fin 4) ℝ ⧸ I) ∧
    Module.finrank ℝ (MvPolynomial (Fin 4) ℝ ⧸ I) = Module.finrank ℂ (MvPolynomial (Fin 4) ℂ ⧸ Iℂ) := by
  intro Iℂ hfinC
  let ι : MvPolynomial (Fin 4) ℝ →+* MvPolynomial (Fin 4) ℂ := MvPolynomial.map (algebraMap ℝ ℂ)
  let reL : MvPolynomial (Fin 4) ℂ →ₗ[ℝ] MvPolynomial (Fin 4) ℝ :=
    { toFun := coefficientPart Complex.re
      map_add' := fun f g => by
        ext m
        rw [MvPolynomial.coeff_add, coeff_coefficientPart Complex.re Complex.zero_re,
          coeff_coefficientPart Complex.re Complex.zero_re,
          coeff_coefficientPart Complex.re Complex.zero_re, MvPolynomial.coeff_add, Complex.add_re]
      map_smul' := fun r f => by
        ext m
        rw [RingHom.id_apply, MvPolynomial.coeff_smul, coeff_coefficientPart Complex.re Complex.zero_re,
          coeff_coefficientPart Complex.re Complex.zero_re, MvPolynomial.coeff_smul,
          Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          smul_eq_mul] }
  let imL : MvPolynomial (Fin 4) ℂ →ₗ[ℝ] MvPolynomial (Fin 4) ℝ :=
    { toFun := coefficientPart Complex.im
      map_add' := fun f g => by
        ext m
        rw [MvPolynomial.coeff_add, coeff_coefficientPart Complex.im Complex.zero_im,
          coeff_coefficientPart Complex.im Complex.zero_im,
          coeff_coefficientPart Complex.im Complex.zero_im, MvPolynomial.coeff_add, Complex.add_im]
      map_smul' := fun r f => by
        ext m
        rw [RingHom.id_apply, MvPolynomial.coeff_smul, coeff_coefficientPart Complex.im Complex.zero_im,
          coeff_coefficientPart Complex.im Complex.zero_im, MvPolynomial.coeff_smul,
          Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          smul_eq_mul] }
  have hre_ι : ∀ f : MvPolynomial (Fin 4) ℝ, reL (ι f) = f := fun f => by
    ext m
    change (coefficientPart Complex.re (ι f)).coeff m = f.coeff m
    rw [coeff_coefficientPart Complex.re Complex.zero_re, MvPolynomial.coeff_map]; simp
  have him_ι : ∀ f : MvPolynomial (Fin 4) ℝ, imL (ι f) = 0 := fun f => by
    ext m
    change (coefficientPart Complex.im (ι f)).coeff m = 0
    rw [coeff_coefficientPart Complex.im Complex.zero_im, MvPolynomial.coeff_map]; simp
  have hre_I_ι : ∀ f : MvPolynomial (Fin 4) ℝ, reL (MvPolynomial.C Complex.I * ι f) = 0 := fun f => by
    ext m
    change (coefficientPart Complex.re (MvPolynomial.C Complex.I * ι f)).coeff m = 0
    rw [coeff_coefficientPart Complex.re Complex.zero_re, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]; simp
  have him_I_ι : ∀ f : MvPolynomial (Fin 4) ℝ, imL (MvPolynomial.C Complex.I * ι f) = f := fun f => by
    ext m
    change (coefficientPart Complex.im (MvPolynomial.C Complex.I * ι f)).coeff m = f.coeff m
    rw [coeff_coefficientPart Complex.im Complex.zero_im, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]; simp
  have hmem_re_im : ∀ g ∈ Iℂ, reL g ∈ I ∧ imL g ∈ I := by
    intro g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨f, hf, rfl⟩
      rw [hre_ι, him_ι]
      exact ⟨hf, I.zero_mem⟩
    · simp [I.zero_mem]
    · intro x y _ _ hx hy
      rw [map_add, map_add]
      exact ⟨I.add_mem hx.1 hy.1, I.add_mem hx.2 hy.2⟩
    · intro a x _ hx
      have ha : a = ι (reL a) + MvPolynomial.C Complex.I * ι (imL a) :=
        (coefficientPart_add_I_mul a).symm
      have hx' : x = ι (reL x) + MvPolynomial.C Complex.I * ι (imL x) :=
        (coefficientPart_add_I_mul x).symm
      have hmul : a * x = ι (reL a * reL x - imL a * imL x) +
          MvPolynomial.C Complex.I * ι (reL a * imL x + imL a * reL x) := by
        conv_lhs => rw [ha, hx']
        have hI2 : MvPolynomial.C Complex.I * MvPolynomial.C Complex.I = (-1 : MvPolynomial (Fin 4) ℂ) := by
          rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
        calc (ι (reL a) + MvPolynomial.C Complex.I * ι (imL a)) * (ι (reL x) + MvPolynomial.C Complex.I * ι (imL x))
            = ι (reL a) * ι (reL x) + (MvPolynomial.C Complex.I * MvPolynomial.C Complex.I) * (ι (imL a) * ι (imL x)) +
              MvPolynomial.C Complex.I * (ι (reL a) * ι (imL x) + ι (imL a) * ι (reL x)) := by ring
          _ = ι (reL a) * ι (reL x) - ι (imL a) * ι (imL x) +
              MvPolynomial.C Complex.I * (ι (reL a) * ι (imL x) + ι (imL a) * ι (reL x)) := by rw [hI2]; ring
          _ = ι (reL a * reL x - imL a * imL x) +
              MvPolynomial.C Complex.I * ι (reL a * imL x + imL a * reL x) := by
                simp only [map_sub, map_add, map_mul]
      change reL (a * x) ∈ I ∧ imL (a * x) ∈ I
      rw [hmul, map_add, hre_ι, hre_I_ι, add_zero, map_add, him_ι, him_I_ι, zero_add]
      exact ⟨I.sub_mem (I.mul_mem_left _ hx.1) (I.mul_mem_left _ hx.2),
        I.add_mem (I.mul_mem_left _ hx.2) (I.mul_mem_left _ hx.1)⟩
  let A := MvPolynomial (Fin 4) ℝ ⧸ I
  let Aℂ := MvPolynomial (Fin 4) ℂ ⧸ Iℂ
  let toProd : Aℂ →ₗ[ℝ] A × A :=
    Submodule.liftQ (Iℂ.restrictScalars ℝ)
      ((Ideal.Quotient.mkₐ ℝ I).toLinearMap.comp reL |>.prod ((Ideal.Quotient.mkₐ ℝ I).toLinearMap.comp imL))
      (fun g hg => by
        rw [LinearMap.mem_ker]
        exact Prod.ext (Ideal.Quotient.eq_zero_iff_mem.mpr (hmem_re_im g hg).1)
          (Ideal.Quotient.eq_zero_iff_mem.mpr (hmem_re_im g hg).2))
  have htoProd_bij : Function.Bijective toProd := by
    refine ⟨(LinearMap.ker_eq_bot).mp ?_, fun ⟨a, b⟩ => ?_⟩
    · rw [eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker] at hx
      rcases Ideal.Quotient.mk_surjective x with ⟨g, rfl⟩
      have hre0 : Ideal.Quotient.mk I (reL g) = 0 := congr_arg Prod.fst hx
      have him0 : Ideal.Quotient.mk I (imL g) = 0 := congr_arg Prod.snd hx
      rw [Ideal.Quotient.eq_zero_iff_mem] at hre0 him0
      have hg_mem : g ∈ Iℂ := by
        rw [← coefficientPart_add_I_mul g]
        exact Iℂ.add_mem (Ideal.mem_map_of_mem ι hre0)
          (Iℂ.mul_mem_left _ (Ideal.mem_map_of_mem ι him0))
      rw [Submodule.mem_bot]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hg_mem
    · rcases Ideal.Quotient.mk_surjective a with ⟨f, rfl⟩
      rcases Ideal.Quotient.mk_surjective b with ⟨g, rfl⟩
      refine ⟨Ideal.Quotient.mk Iℂ (ι f + MvPolynomial.C Complex.I * ι g), Prod.ext ?_ ?_⟩
      · change Ideal.Quotient.mk I (reL (ι f + MvPolynomial.C Complex.I * ι g)) = Ideal.Quotient.mk I f
        rw [map_add, hre_ι, hre_I_ι, add_zero]
      · change Ideal.Quotient.mk I (imL (ι f + MvPolynomial.C Complex.I * ι g)) = Ideal.Quotient.mk I g
        rw [map_add, him_ι, him_I_ι, zero_add]
  let hequiv : Aℂ ≃ₗ[ℝ] A × A := LinearEquiv.ofBijective toProd htoProd_bij
  have : FiniteDimensional ℝ Aℂ := Module.Finite.trans ℂ Aℂ
  have : FiniteDimensional ℝ (A × A) := Module.Finite.equiv hequiv
  have : FiniteDimensional ℝ A := Module.Finite.of_surjective (LinearMap.fst ℝ A A) Prod.fst_surjective
  refine ⟨inferInstance, ?_⟩
  have h1 : Module.finrank ℝ Aℂ = Module.finrank ℝ (A × A) := hequiv.finrank_eq
  rw [Module.finrank_prod, ← Module.finrank_mul_finrank ℝ ℂ Aℂ, Complex.finrank_real_complex] at h1
  change Module.finrank ℝ A = Module.finrank ℂ Aℂ
  omega

private lemma finrank_coordinateAlgebra_le {P : Bivariate} (hP : Irreducible P)
    (hd : 0 < P.totalDegree) (hrev : reversal P ≠ P ∧ reversal P ≠ -P) :
    FiniteDimensional ℝ (CoordinateAlgebra P) ∧
    Module.finrank ℝ (CoordinateAlgebra P) ≤ 2 * P.totalDegree ^ 2 := by
  let Pℂ := MvPolynomial.map (algebraMap ℤ ℂ) P
  let Rℂ := MvPolynomial.map (algebraMap ℤ ℂ) (reversal P)
  have hPℂ_ne : Pℂ ≠ 0 := fun h =>
    hP.ne_zero (MvPolynomial.map_injective (algebraMap ℤ ℂ) Int.cast_injective (by simpa [Pℂ] using h))
  have hRℂ_ne : Rℂ ≠ 0 := fun h =>
    reversal_ne_zero hP.ne_zero (MvPolynomial.map_injective (algebraMap ℤ ℂ) Int.cast_injective (by simpa [Rℂ] using h))
  have hcop : IsRelPrime Pℂ Rℂ := isRelPrime_complex hP hd hrev
  have hB := finrank_quotient_le_bihom hPℂ_ne hRℂ_ne hcop
  let B := MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {Pℂ, Rℂ}
  have : FiniteDimensional ℂ B := hB.1
  have hB_le : Module.finrank ℂ B ≤ 2 * P.totalDegree ^ 2 := by
    have ha₁ : Pℂ.degreeOf 0 ≤ P.totalDegree := by
      rw [degreeOf_map_eq Int.cast_injective]; exact MvPolynomial.degreeOf_le_totalDegree P 0
    have hb₁ : Pℂ.degreeOf 1 ≤ P.totalDegree := by
      rw [degreeOf_map_eq Int.cast_injective]; exact MvPolynomial.degreeOf_le_totalDegree P 1
    have ha₂ : Rℂ.degreeOf 0 ≤ P.totalDegree := by
      rw [degreeOf_map_eq Int.cast_injective]; exact (degreeOf_reversal_le P 0).trans (MvPolynomial.degreeOf_le_totalDegree P 0)
    have hb₂ : Rℂ.degreeOf 1 ≤ P.totalDegree := by
      rw [degreeOf_map_eq Int.cast_injective]; exact (degreeOf_reversal_le P 1).trans (MvPolynomial.degreeOf_le_totalDegree P 1)
    have h1 : Pℂ.degreeOf 0 * Rℂ.degreeOf 1 ≤ P.totalDegree ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul ha₁ hb₂
    have h2 : Rℂ.degreeOf 0 * Pℂ.degreeOf 1 ≤ P.totalDegree ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul ha₂ hb₁
    exact hB.2.trans (by omega)
  let Iℂ : Ideal (MvPolynomial (Fin 4) ℂ) := (toricIdeal P).map (MvPolynomial.map (algebraMap ℝ ℂ))
  let Aℂ := MvPolynomial (Fin 4) ℂ ⧸ Iℂ
  let fwd : Fin 4 → MvPolynomial (Fin 4) ℂ :=
    ![MvPolynomial.C ((2 : ℂ)⁻¹) * (MvPolynomial.X 0 + MvPolynomial.X 1),
      MvPolynomial.C ((2 * Complex.I)⁻¹) * (MvPolynomial.X 0 - MvPolynomial.X 1),
      MvPolynomial.C ((2 : ℂ)⁻¹) * (MvPolynomial.X 2 + MvPolynomial.X 3),
      MvPolynomial.C ((2 * Complex.I)⁻¹) * (MvPolynomial.X 2 - MvPolynomial.X 3)]
  let bwd : Fin 4 → MvPolynomial (Fin 4) ℂ :=
    ![MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1,
      MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1,
      MvPolynomial.X 2 + MvPolynomial.C Complex.I * MvPolynomial.X 3,
      MvPolynomial.X 2 - MvPolynomial.C Complex.I * MvPolynomial.X 3]
  have h2C : MvPolynomial.C ((2 : ℂ)⁻¹) * (2 : MvPolynomial (Fin 4) ℂ) = 1 := by
    rw [← map_ofNat MvPolynomial.C 2, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
  have h2IC : MvPolynomial.C ((2 * Complex.I)⁻¹) * (2 * MvPolynomial.C Complex.I) =
      (1 : MvPolynomial (Fin 4) ℂ) := by
    rw [← map_ofNat MvPolynomial.C 2, ← map_mul, ← map_mul,
      inv_mul_cancel₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero), map_one]
  have hIC : MvPolynomial.C Complex.I * MvPolynomial.C ((2 * Complex.I)⁻¹) =
      (MvPolynomial.C ((2 : ℂ)⁻¹) : MvPolynomial (Fin 4) ℂ) := by
    rw [← map_mul]; congr 1; field_simp [Complex.I_ne_zero]
  let Φ : MvPolynomial (Fin 4) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
    AlgEquiv.ofAlgHom (MvPolynomial.aeval fwd) (MvPolynomial.aeval bwd)
      (by
        apply MvPolynomial.algHom_ext; intro i
        have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
        rcases hi with rfl | rfl | rfl | rfl <;>
          simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, fwd, bwd,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_add, map_sub,
            map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        · rw [← mul_assoc, hIC]; linear_combination (MvPolynomial.X (0 : Fin 4)) * h2C
        · rw [← mul_assoc, hIC]; linear_combination (MvPolynomial.X (1 : Fin 4)) * h2C
        · rw [← mul_assoc, hIC]; linear_combination (MvPolynomial.X (2 : Fin 4)) * h2C
        · rw [← mul_assoc, hIC]; linear_combination (MvPolynomial.X (3 : Fin 4)) * h2C)
      (by
        apply MvPolynomial.algHom_ext; intro i
        have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
        rcases hi with rfl | rfl | rfl | rfl <;>
          simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, fwd, bwd,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_add, map_sub,
            map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        · linear_combination (MvPolynomial.X (0 : Fin 4)) * h2C
        · linear_combination (MvPolynomial.X (1 : Fin 4)) * h2IC
        · linear_combination (MvPolynomial.X (2 : Fin 4)) * h2C
        · linear_combination (MvPolynomial.X (3 : Fin 4)) * h2IC)
  let Pz : MvPolynomial (Fin 4) ℂ :=
    P.eval₂ (algebraMap ℤ (MvPolynomial (Fin 4) ℂ)) (fun i => if i = 0 then MvPolynomial.X 0 else MvPolynomial.X 2)
  let Pw : MvPolynomial (Fin 4) ℂ :=
    P.eval₂ (algebraMap ℤ (MvPolynomial (Fin 4) ℂ)) (fun i => if i = 0 then MvPolynomial.X 1 else MvPolynomial.X 3)
  let Jℂ : Ideal (MvPolynomial (Fin 4) ℂ) :=
    Ideal.span {Pz, Pw, MvPolynomial.X 0 * MvPolynomial.X 1 - 1, MvPolynomial.X 2 * MvPolynomial.X 3 - 1}
  have hΦ_Q : Φ (complexExpansion P) = Pz := by
    change (MvPolynomial.aeval fwd).toRingHom (complexExpansion P) = Pz
    unfold complexExpansion Pz
    rw [MvPolynomial.hom_eval₂]
    congr 1
    · ext n; simp
    · funext i
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi with rfl | rfl
      · simp only [↓reduceIte, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_mul,
          MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
          fwd, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [← mul_assoc, hIC]; linear_combination (MvPolynomial.X (0 : Fin 4)) * h2C
      · simp only [Fin.reduceEq, ↓reduceIte, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_mul,
          MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
          fwd, Matrix.cons_val]
        rw [← mul_assoc, hIC]; linear_combination (MvPolynomial.X (2 : Fin 4)) * h2C
  have hΦ_conjQ : Φ (MvPolynomial.map (starRingEnd ℂ) (complexExpansion P)) = Pw := by
    have hconj : MvPolynomial.map (starRingEnd ℂ) (complexExpansion P) =
        P.eval₂ (algebraMap ℤ (MvPolynomial (Fin 4) ℂ))
          (fun i => if i = 0 then MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1
                    else MvPolynomial.X 2 - MvPolynomial.C Complex.I * MvPolynomial.X 3) := by
      unfold complexExpansion
      rw [MvPolynomial.hom_eval₂]
      congr 1
      · ext n; simp
      · funext i; fin_cases i <;> simp [sub_eq_add_neg]
    rw [hconj]
    change (MvPolynomial.aeval fwd).toRingHom _ = Pw
    unfold Pw
    rw [MvPolynomial.hom_eval₂]
    congr 1
    · ext n; simp
    · funext i
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi with rfl | rfl
      · simp only [↓reduceIte, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_mul,
          MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
          fwd, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [← mul_assoc, hIC]; linear_combination (MvPolynomial.X (1 : Fin 4)) * h2C
      · simp only [Fin.reduceEq, ↓reduceIte, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_mul,
          MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
          fwd, Matrix.cons_val]
        rw [← mul_assoc, hIC]; linear_combination (MvPolynomial.X (3 : Fin 4)) * h2C
  have hΦ_c1 : Φ (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1) =
      MvPolynomial.X 0 * MvPolynomial.X 1 - 1 := by
    change MvPolynomial.aeval fwd (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1) = _
    simp only [map_sub, map_add, map_pow, map_one, MvPolynomial.aeval_X, fwd,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : (MvPolynomial.C ((2 : ℂ)⁻¹) : MvPolynomial (Fin 4) ℂ) ^ 2 = MvPolynomial.C ((4 : ℂ)⁻¹) := by
      rw [← map_pow]; congr 1; norm_num
    have h2 : (MvPolynomial.C ((2 * Complex.I)⁻¹) : MvPolynomial (Fin 4) ℂ) ^ 2 = -MvPolynomial.C ((4 : ℂ)⁻¹) := by
      rw [← map_pow, ← map_neg]; congr 1
      rw [inv_pow, mul_pow, Complex.I_sq]; ring
    have h4 : MvPolynomial.C ((4 : ℂ)⁻¹) * 4 = (1 : MvPolynomial (Fin 4) ℂ) := by
      rw [← map_ofNat MvPolynomial.C 4, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
    rw [mul_pow, mul_pow, h1, h2]
    linear_combination (MvPolynomial.X (0 : Fin 4) * MvPolynomial.X 1) * h4
  have hΦ_c2 : Φ (MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2 - 1) =
      MvPolynomial.X 2 * MvPolynomial.X 3 - 1 := by
    change MvPolynomial.aeval fwd (MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2 - 1) = _
    simp only [map_sub, map_add, map_pow, map_one, MvPolynomial.aeval_X, fwd, Matrix.cons_val]
    have h1 : (MvPolynomial.C ((2 : ℂ)⁻¹) : MvPolynomial (Fin 4) ℂ) ^ 2 = MvPolynomial.C ((4 : ℂ)⁻¹) := by
      rw [← map_pow]; congr 1; norm_num
    have h2 : (MvPolynomial.C ((2 * Complex.I)⁻¹) : MvPolynomial (Fin 4) ℂ) ^ 2 = -MvPolynomial.C ((4 : ℂ)⁻¹) := by
      rw [← map_pow, ← map_neg]; congr 1
      rw [inv_pow, mul_pow, Complex.I_sq]; ring
    have h4 : MvPolynomial.C ((4 : ℂ)⁻¹) * 4 = (1 : MvPolynomial (Fin 4) ℂ) := by
      rw [← map_ofNat MvPolynomial.C 4, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
    rw [mul_pow, mul_pow, h1, h2]
    linear_combination (MvPolynomial.X (2 : Fin 4) * MvPolynomial.X 3) * h4
  have hI_eq : Iℂ.map Φ.toRingHom = Jℂ := by
    have hIℂ_span : Iℂ = Ideal.span {
        MvPolynomial.map (algebraMap ℝ ℂ) (coefficientPart Complex.re (complexExpansion P)),
        MvPolynomial.map (algebraMap ℝ ℂ) (coefficientPart Complex.im (complexExpansion P)),
        MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1,
        MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2 - 1} := by
      simp only [Iℂ, toricIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
        map_sub, map_add, map_pow, map_one, MvPolynomial.map_X]
    have hIℂ_span2 : Iℂ = Ideal.span {
        complexExpansion P,
        MvPolynomial.map (starRingEnd ℂ) (complexExpansion P),
        MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1,
        MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2 - 1} := by
      rw [hIℂ_span]
      let reQ := MvPolynomial.map (algebraMap ℝ ℂ) (coefficientPart Complex.re (complexExpansion P))
      let imQ := MvPolynomial.map (algebraMap ℝ ℂ) (coefficientPart Complex.im (complexExpansion P))
      have hadd : reQ + MvPolynomial.C Complex.I * imQ = complexExpansion P :=
        coefficientPart_add_I_mul (complexExpansion P)
      have hsub : reQ - MvPolynomial.C Complex.I * imQ = MvPolynomial.map (starRingEnd ℂ) (complexExpansion P) :=
        coefficientPart_sub_I_mul (complexExpansion P)
      apply le_antisymm
      · rw [Ideal.span_le]
        intro g hg
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        rcases hg with rfl | rfl | rfl | rfl
        · have hre : reQ = MvPolynomial.C ((2 : ℂ)⁻¹) *
              (complexExpansion P + MvPolynomial.map (starRingEnd ℂ) (complexExpansion P)) := by
            rw [← hsub, ← hadd]
            linear_combination -reQ * h2C
          change reQ ∈ _
          rw [hre]
          exact Ideal.mul_mem_left _ _ (Ideal.add_mem _ (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))
        · have him : imQ = MvPolynomial.C ((2 * Complex.I)⁻¹) *
              (complexExpansion P - MvPolynomial.map (starRingEnd ℂ) (complexExpansion P)) := by
            rw [← hsub, ← hadd]
            linear_combination -imQ * h2IC
          change imQ ∈ _
          rw [him]
          exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))
        · exact Ideal.subset_span (by simp)
        · exact Ideal.subset_span (by simp)
      · rw [Ideal.span_le]
        intro g hg
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        have hre_mem : reQ ∈ Ideal.span {
            MvPolynomial.map (algebraMap ℝ ℂ) (coefficientPart Complex.re (complexExpansion P)),
            MvPolynomial.map (algebraMap ℝ ℂ) (coefficientPart Complex.im (complexExpansion P)),
            MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1,
            MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2 - 1} := Ideal.subset_span (by simp [reQ])
        have him_mem : imQ ∈ Ideal.span {
            MvPolynomial.map (algebraMap ℝ ℂ) (coefficientPart Complex.re (complexExpansion P)),
            MvPolynomial.map (algebraMap ℝ ℂ) (coefficientPart Complex.im (complexExpansion P)),
            MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1,
            MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2 - 1} := Ideal.subset_span (by simp [imQ])
        rcases hg with rfl | rfl | rfl | rfl
        · exact Set.mem_of_eq_of_mem hadd.symm (Ideal.add_mem _ hre_mem (Ideal.mul_mem_left _ _ him_mem))
        · exact Set.mem_of_eq_of_mem hsub.symm (Ideal.sub_mem _ hre_mem (Ideal.mul_mem_left _ _ him_mem))
        · exact Ideal.subset_span (by simp)
        · exact Ideal.subset_span (by simp)
    rw [hIℂ_span2, Ideal.map_span]
    simp only [Set.image_insert_eq, Set.image_singleton]
    change Ideal.span {Φ (complexExpansion P), Φ (MvPolynomial.map (starRingEnd ℂ) (complexExpansion P)),
      Φ (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1), Φ (MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2 - 1)} = Jℂ
    rw [hΦ_Q, hΦ_conjQ, hΦ_c1, hΦ_c2]
  let A' := MvPolynomial (Fin 4) ℂ ⧸ Jℂ
  let eΦ : Aℂ ≃ₐ[ℂ] A' :=
    (Ideal.quotientEquivAlg Iℂ (Iℂ.map Φ.toRingHom) Φ rfl).trans
      (Ideal.quotientEquivAlgOfEq ℂ hI_eq)
  let emb : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] A' :=
    (Ideal.Quotient.mkₐ ℂ Jℂ).comp
      (MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then MvPolynomial.X 0 else MvPolynomial.X 2))
  have hmk_z1w1 : Ideal.Quotient.mk Jℂ (MvPolynomial.X 0) * Ideal.Quotient.mk Jℂ (MvPolynomial.X 1) = 1 := by
    rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk Jℂ), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  have hmk_z2w2 : Ideal.Quotient.mk Jℂ (MvPolynomial.X 2) * Ideal.Quotient.mk Jℂ (MvPolynomial.X 3) = 1 := by
    rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk Jℂ), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  have hemb_P : emb Pℂ = 0 := by
    change Ideal.Quotient.mk Jℂ (MvPolynomial.aeval _ Pℂ) = 0
    have heq : MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℂ) else MvPolynomial.X 2) Pℂ = Pz := by
      unfold Pℂ Pz
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      congr 1
    rw [heq, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  have hemb_R : emb Rℂ = 0 := by
    let z₁ : A' := Ideal.Quotient.mk Jℂ (MvPolynomial.X 0)
    let w₁ : A' := Ideal.Quotient.mk Jℂ (MvPolynomial.X 1)
    let z₂ : A' := Ideal.Quotient.mk Jℂ (MvPolynomial.X 2)
    let w₂ : A' := Ideal.Quotient.mk Jℂ (MvPolynomial.X 3)
    have hPw0 : Ideal.Quotient.mk Jℂ Pw = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    have hPw_sum : Ideal.Quotient.mk Jℂ Pw =
        ∑ m ∈ P.support, ((P.coeff m : ℤ) : A') * (w₁ ^ m 0 * w₂ ^ m 1) := by
      unfold Pw
      rw [MvPolynomial.eval₂_eq', map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, map_prod]
      have hprod : ∏ i : Fin 2, Ideal.Quotient.mk Jℂ ((if i = 0 then MvPolynomial.X 1 else MvPolynomial.X 3) ^ m i) =
          w₁ ^ m 0 * w₂ ^ m 1 := by
        rw [Fin.prod_univ_two]; simp [w₁, w₂]
      rw [hprod]
      congr 1
    have hemb_sum : emb Rℂ =
        ∑ m ∈ P.support, ((P.coeff m : ℤ) : A') * (z₁ ^ (P.degreeOf 0 - m 0) * z₂ ^ (P.degreeOf 1 - m 1)) := by
      unfold Rℂ reversal
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [MvPolynomial.map_monomial]
      change Ideal.Quotient.mk Jℂ (MvPolynomial.aeval (fun i : Fin 2 =>
        if i = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℂ) else MvPolynomial.X 2)
        (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => P.degreeOf i - m i))
          (algebraMap ℤ ℂ (P.coeff m)))) = _
      rw [MvPolynomial.aeval_monomial, map_mul, Finsupp.prod, map_prod]
      have hprod : ∏ i ∈ (Finsupp.equivFunOnFinite.symm (fun i => P.degreeOf i - m i)).support,
          Ideal.Quotient.mk Jℂ ((if i = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℂ) else MvPolynomial.X 2) ^
            (Finsupp.equivFunOnFinite.symm (fun i => P.degreeOf i - m i)) i) =
          z₁ ^ (P.degreeOf 0 - m 0) * z₂ ^ (P.degreeOf 1 - m 1) := by
        have h1 : ∏ i ∈ (Finsupp.equivFunOnFinite.symm (fun i => P.degreeOf i - m i)).support,
            Ideal.Quotient.mk Jℂ ((if i = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℂ) else MvPolynomial.X 2) ^
              (Finsupp.equivFunOnFinite.symm (fun i => P.degreeOf i - m i)) i) =
            ∏ i : Fin 2, Ideal.Quotient.mk Jℂ ((if i = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℂ) else MvPolynomial.X 2) ^
              (Finsupp.equivFunOnFinite.symm (fun i => P.degreeOf i - m i)) i) := by
          refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
          rw [Finsupp.notMem_support_iff.mp hi, pow_zero, map_one]
        rw [h1, Fin.prod_univ_two]; simp [z₁, z₂]
      rw [hprod]
      congr 1
    have hmul : z₁ ^ P.degreeOf 0 * z₂ ^ P.degreeOf 1 * Ideal.Quotient.mk Jℂ Pw = emb Rℂ := by
      rw [hPw_sum, hemb_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [mul_left_comm]
      congr 1
      have hm0 : m 0 ≤ P.degreeOf 0 := by
        rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun d : Fin 2 →₀ ℕ => d 0) hm
      have hm1 : m 1 ≤ P.degreeOf 1 := by
        rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun d : Fin 2 →₀ ℕ => d 1) hm
      have hz1 : z₁ ^ P.degreeOf 0 * w₁ ^ m 0 = z₁ ^ (P.degreeOf 0 - m 0) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm0]
        rw [pow_add, mul_assoc, ← mul_pow, hmk_z1w1, one_pow, mul_one]
      have hz2 : z₂ ^ P.degreeOf 1 * w₂ ^ m 1 = z₂ ^ (P.degreeOf 1 - m 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm1]
        rw [pow_add, mul_assoc, ← mul_pow, hmk_z2w2, one_pow, mul_one]
      calc z₁ ^ P.degreeOf 0 * z₂ ^ P.degreeOf 1 * (w₁ ^ m 0 * w₂ ^ m 1)
          = (z₁ ^ P.degreeOf 0 * w₁ ^ m 0) * (z₂ ^ P.degreeOf 1 * w₂ ^ m 1) := by ring
        _ = z₁ ^ (P.degreeOf 0 - m 0) * z₂ ^ (P.degreeOf 1 - m 1) := by rw [hz1, hz2]
    rw [← hmul, hPw0, mul_zero]
  let ψ : B →ₐ[ℂ] A' := Ideal.Quotient.liftₐ (Ideal.span {Pℂ, Rℂ}) emb fun f hf => by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro g (rfl | rfl)
      · exact hemb_P
      · exact hemb_R
    · exact map_zero emb
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro a x _ hx; rw [smul_eq_mul, map_mul, hx, mul_zero]
  have hinv_in_range : ∀ (z w : A'), z ∈ ψ.range → z * w = 1 → w ∈ ψ.range := by
    intro z w hz hzw
    have : FiniteDimensional ℂ ψ.range := Module.Finite.range ψ.toLinearMap
    let N := Module.finrank ℂ ψ.range
    have hndep : ¬ LinearIndependent ℂ (fun k : Fin (N + 1) => (⟨z ^ k.val, pow_mem hz k.val⟩ : ψ.range)) := by
      intro hli
      have := hli.fintype_card_le_finrank
      simp [N] at this
    rw [Fintype.linearIndependent_iff] at hndep
    push Not at hndep
    rcases hndep with ⟨c, hcsum, j₀, hj₀⟩
    let S := Finset.univ.filter fun k : Fin (N + 1) => c k ≠ 0
    have hSne : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
    let r : Fin (N + 1) := S.min' hSne
    have hr_ne : c r ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    have hsumA : ∑ k : Fin (N + 1), c k • z ^ k.val = 0 := by
      have := congr_arg Subtype.val hcsum
      simpa using this
    have hsumS : ∑ k ∈ S, c k • z ^ k.val = 0 := by
      rw [← hsumA]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_)
      have hc0 : c k = 0 := by
        by_contra h; exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [hc0]
    have hmul_w : w ^ (r.val + 1) * ∑ k ∈ S, c k • z ^ k.val = 0 := by rw [hsumS, mul_zero]
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.min'_mem S hSne)] at hmul_w
    have hfirst : w ^ (r.val + 1) * (c r • z ^ r.val) = c r • w := by
      rw [mul_smul_comm]
      congr 1
      rw [pow_succ, mul_assoc, mul_comm w (z ^ r.val), ← mul_assoc, ← mul_pow,
        mul_comm w z, hzw, one_pow, one_mul]
    rw [hfirst] at hmul_w
    have hrest_mem : ∑ k ∈ S.erase r, w ^ (r.val + 1) * (c k • z ^ k.val) ∈ ψ.range := by
      refine sum_mem fun k hk => ?_
      have hkS : k ∈ S := Finset.mem_of_mem_erase hk
      have hne : k ≠ r := Finset.ne_of_mem_erase hk
      have hle : r ≤ k := Finset.min'_le S k hkS
      have hlt : r.val + 1 ≤ k.val := Nat.succ_le_of_lt (lt_of_le_of_ne (Fin.le_def.mp hle) (Fin.val_ne_of_ne hne.symm))
      have hterm : w ^ (r.val + 1) * (c k • z ^ k.val) = c k • z ^ (k.val - (r.val + 1)) := by
        rw [mul_smul_comm]
        congr 1
        conv_lhs => arg 2; rw [← Nat.add_sub_cancel' hlt, pow_add]
        rw [← mul_assoc, ← mul_pow, mul_comm w z, hzw, one_pow, one_mul]
      rw [hterm]
      exact Subalgebra.smul_mem _ (pow_mem hz _) _
    have hcw_mem : c r • w ∈ ψ.range := by
      have : c r • w = -(∑ k ∈ S.erase r, w ^ (r.val + 1) * (c k • z ^ k.val)) :=
        eq_neg_of_add_eq_zero_left hmul_w
      rw [this]
      exact neg_mem hrest_mem
    have : w = (c r)⁻¹ • (c r • w) := by rw [smul_smul, inv_mul_cancel₀ hr_ne, one_smul]
    rw [this]
    exact Subalgebra.smul_mem _ hcw_mem _
  have hψ_surj : Function.Surjective ψ := by
    have hz₁ : Ideal.Quotient.mk Jℂ (MvPolynomial.X 0) ∈ ψ.range :=
      ⟨Ideal.Quotient.mk _ (MvPolynomial.X 0), by
        change emb (MvPolynomial.X 0) = _
        simp [emb]⟩
    have hz₂ : Ideal.Quotient.mk Jℂ (MvPolynomial.X 2) ∈ ψ.range :=
      ⟨Ideal.Quotient.mk _ (MvPolynomial.X 1), by
        change emb (MvPolynomial.X 1) = _
        simp [emb]⟩
    have hw₁ : Ideal.Quotient.mk Jℂ (MvPolynomial.X 1) ∈ ψ.range :=
      hinv_in_range _ _ hz₁ hmk_z1w1
    have hw₂ : Ideal.Quotient.mk Jℂ (MvPolynomial.X 3) ∈ ψ.range :=
      hinv_in_range _ _ hz₂ hmk_z2w2
    intro y
    rcases Ideal.Quotient.mk_surjective y with ⟨f, rfl⟩
    have hmem : Ideal.Quotient.mk Jℂ f ∈ ψ.range := by
      refine MvPolynomial.induction_on (motive := fun f => Ideal.Quotient.mk Jℂ f ∈ ψ.range) f
        (fun c => ?_) (fun p q hp hq => ?_) (fun p i hp => ?_)
      · change algebraMap ℂ A' c ∈ ψ.range; exact algebraMap_mem _ c
      · rw [map_add]; exact add_mem hp hq
      · rw [map_mul]
        refine mul_mem hp ?_
        fin_cases i
        · exact hz₁
        · exact hw₁
        · exact hz₂
        · exact hw₂
    exact hmem
  have : FiniteDimensional ℂ A' := Module.Finite.of_surjective ψ.toLinearMap hψ_surj
  have hA'_le : Module.finrank ℂ A' ≤ 2 * P.totalDegree ^ 2 :=
    (LinearMap.finrank_le_finrank_of_surjective (f := ψ.toLinearMap) hψ_surj).trans hB_le
  have : FiniteDimensional ℂ Aℂ := Module.Finite.equiv eΦ.symm.toLinearEquiv
  have hAℂ_le : Module.finrank ℂ Aℂ ≤ 2 * P.totalDegree ^ 2 := by
    rw [eΦ.toLinearEquiv.finrank_eq]; exact hA'_le
  have hreal := finrank_complexification_eq (toricIdeal P) inferInstance
  exact ⟨hreal.1, hreal.2.symm ▸ hAℂ_le⟩

/-! ### Part 5: Bijection `toricPoints P ≃ (CoordinateAlgebra P →ₐ[ℝ] ℝ)` and main assembly -/

private lemma eval_complexExpansion (P : Bivariate) (u v s t : ℝ) :
    (complexExpansion P).eval ![((u : ℂ)), ((v : ℂ)), ((s : ℂ)), ((t : ℂ))] =
    P.eval₂ (algebraMap ℤ ℂ) (fun i => if i = 0 then (u : ℂ) + Complex.I * v else (s : ℂ) + Complex.I * t) := by
  unfold complexExpansion
  change MvPolynomial.eval₂Hom (RingHom.id ℂ) ![((u : ℂ)), ((v : ℂ)), ((s : ℂ)), ((t : ℂ))]
    (P.eval₂ (algebraMap ℤ (MvPolynomial (Fin 4) ℂ))
      (fun i => if i = 0 then MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1
                else MvPolynomial.X 2 + MvPolynomial.C Complex.I * MvPolynomial.X 3)) = _
  rw [MvPolynomial.hom_eval₂]
  congr 1
  · ext n; simp
  · ext i; fin_cases i <;> simp

private lemma eval_coefficientPart_re (Q : MvPolynomial (Fin 4) ℂ) (a : Fin 4 → ℝ) :
    (coefficientPart Complex.re Q).eval a = (Q.eval (fun i => (a i : ℂ))).re := by
  unfold coefficientPart
  rw [MvPolynomial.eval_sum]
  conv_rhs => rw [Q.as_sum, MvPolynomial.eval_sum]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [MvPolynomial.eval_monomial, Finsupp.prod]
  have hprod : ∏ i ∈ m.support, (a i : ℂ) ^ m i = ((∏ i ∈ m.support, a i ^ m i : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private lemma eval_coefficientPart_im (Q : MvPolynomial (Fin 4) ℂ) (a : Fin 4 → ℝ) :
    (coefficientPart Complex.im Q).eval a = (Q.eval (fun i => (a i : ℂ))).im := by
  unfold coefficientPart
  rw [MvPolynomial.eval_sum]
  conv_rhs => rw [Q.as_sum, MvPolynomial.eval_sum]
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [MvPolynomial.eval_monomial, Finsupp.prod]
  have hprod : ∏ i ∈ m.support, (a i : ℂ) ^ m i = ((∏ i ∈ m.support, a i ^ m i : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hprod, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]

private def toricPointsEquivAlgHom (P : Bivariate) :
    toricPoints P ≃ (CoordinateAlgebra P →ₐ[ℝ] ℝ) where
  toFun := fun ⟨⟨z₁, z₂⟩, hz₁, hz₂, hP0⟩ =>
    let a : Fin 4 → ℝ := ![z₁.re, z₁.im, z₂.re, z₂.im]
    Ideal.Quotient.liftₐ (toricIdeal P) (MvPolynomial.aeval a) fun f hf => by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
      · rintro g (rfl | rfl | rfl | rfl)
        · change (coefficientPart Complex.re (complexExpansion P)).eval a = 0
          rw [eval_coefficientPart_re]
          have ha : (fun i : Fin 4 => (a i : ℂ)) = ![(z₁.re : ℂ), (z₁.im : ℂ), (z₂.re : ℂ), (z₂.im : ℂ)] := by
            ext i; fin_cases i <;> rfl
          rw [ha, eval_complexExpansion]
          have h1 : (z₁.re : ℂ) + Complex.I * z₁.im = z₁ := by apply Complex.ext <;> simp
          have h2 : (z₂.re : ℂ) + Complex.I * z₂.im = z₂ := by apply Complex.ext <;> simp
          simp only [h1, h2]
          rw [hP0, Complex.zero_re]
        · change (coefficientPart Complex.im (complexExpansion P)).eval a = 0
          rw [eval_coefficientPart_im]
          have ha : (fun i : Fin 4 => (a i : ℂ)) = ![(z₁.re : ℂ), (z₁.im : ℂ), (z₂.re : ℂ), (z₂.im : ℂ)] := by
            ext i; fin_cases i <;> rfl
          rw [ha, eval_complexExpansion]
          have h1 : (z₁.re : ℂ) + Complex.I * z₁.im = z₁ := by apply Complex.ext <;> simp
          have h2 : (z₂.re : ℂ) + Complex.I * z₂.im = z₂ := by apply Complex.ext <;> simp
          simp only [h1, h2]
          rw [hP0, Complex.zero_im]
        · simp only [map_sub, map_add, map_pow, map_one, MvPolynomial.aeval_X, a,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          have hsq : z₁.re ^ 2 + z₁.im ^ 2 = ‖z₁‖ ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; ring
          rw [hsq, hz₁, one_pow, sub_self]
        · simp only [map_sub, map_add, map_pow, map_one, MvPolynomial.aeval_X, a, Matrix.cons_val]
          have hsq : z₂.re ^ 2 + z₂.im ^ 2 = ‖z₂‖ ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; ring
          rw [hsq, hz₂, one_pow, sub_self]
      · exact map_zero _
      · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
      · intro r x _ hx; rw [smul_eq_mul, map_mul, hx, mul_zero]
  invFun := fun φ =>
    let a : Fin 4 → ℝ := fun i => φ (Ideal.Quotient.mk _ (MvPolynomial.X i))
    let z₁ : ℂ := ⟨a 0, a 1⟩
    let z₂ : ℂ := ⟨a 2, a 3⟩
    have hφ_eval : ∀ f : MvPolynomial (Fin 4) ℝ, φ (Ideal.Quotient.mk _ f) = f.eval a := by
      intro f
      have : φ.comp (Ideal.Quotient.mkₐ ℝ (toricIdeal P)) = MvPolynomial.aeval a := by
        apply MvPolynomial.algHom_ext; intro i; simp [a]
      exact AlgHom.congr_fun this f
    have hc1 : a 0 ^ 2 + a 1 ^ 2 - 1 = 0 := by
      have := hφ_eval (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1)
      have h0 : Ideal.Quotient.mk (toricIdeal P) (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
      rw [h0, map_zero] at this
      simpa using this.symm
    have hc2 : a 2 ^ 2 + a 3 ^ 2 - 1 = 0 := by
      have := hφ_eval (MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2 - 1)
      have h0 : Ideal.Quotient.mk (toricIdeal P) (MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2 - 1) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
      rw [h0, map_zero] at this
      simpa using this.symm
    have hre : (coefficientPart Complex.re (complexExpansion P)).eval a = 0 := by
      have := hφ_eval (coefficientPart Complex.re (complexExpansion P))
      have h0 : Ideal.Quotient.mk (toricIdeal P) (coefficientPart Complex.re (complexExpansion P)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
      rw [h0, map_zero] at this
      exact this.symm
    have him : (coefficientPart Complex.im (complexExpansion P)).eval a = 0 := by
      have := hφ_eval (coefficientPart Complex.im (complexExpansion P))
      have h0 : Ideal.Quotient.mk (toricIdeal P) (coefficientPart Complex.im (complexExpansion P)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
      rw [h0, map_zero] at this
      exact this.symm
    have ha_vec : (fun i : Fin 4 => (a i : ℂ)) = ![(a 0 : ℂ), (a 1 : ℂ), (a 2 : ℂ), (a 3 : ℂ)] := by
      ext i; fin_cases i <;> rfl
    have h1 : (a 0 : ℂ) + Complex.I * a 1 = z₁ := by apply Complex.ext <;> simp [z₁]
    have h2 : (a 2 : ℂ) + Complex.I * a 3 = z₂ := by apply Complex.ext <;> simp [z₂]
    ⟨(z₁, z₂), by
      refine ⟨?_, ?_, ?_⟩
      · have hsq : ‖z₁‖ ^ 2 = 1 := by rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [z₁]; linarith
        nlinarith [norm_nonneg z₁]
      · have hsq : ‖z₂‖ ^ 2 = 1 := by rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [z₂]; linarith
        nlinarith [norm_nonneg z₂]
      · rw [eval_coefficientPart_re, ha_vec, eval_complexExpansion] at hre
        rw [eval_coefficientPart_im, ha_vec, eval_complexExpansion] at him
        simp only [h1, h2] at hre him
        exact Complex.ext hre him⟩
  left_inv := fun ⟨⟨z₁, z₂⟩, hz₁, hz₂, hP0⟩ => by
    apply Subtype.ext
    apply Prod.ext <;> apply Complex.ext <;> simp
  right_inv := fun φ => by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i; fin_cases i <;> simp

private lemma solution_aux : type_of% @OMA.S_mo_323720.main := by
  intro P hP hd hrev
  dsimp only
  have hfin_le := finrank_coordinateAlgebra_le hP hd hrev
  have : FiniteDimensional ℝ (CoordinateAlgebra P) := hfin_le.1
  have hcard_eq : (toricPoints P).ncard = Nat.card (CoordinateAlgebra P →ₐ[ℝ] ℝ) := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr (toricPointsEquivAlgHom P)]
  rw [hcard_eq]
  constructor
  · intro hcard
    have hle := (algHom_finite_and_card_le_finrank (CoordinateAlgebra P)).2
    have hdim : Module.finrank ℝ (CoordinateAlgebra P) = 2 * P.totalDegree ^ 2 :=
      le_antisymm hfin_le.2 (hcard ▸ hle)
    refine ⟨hdim, trace_pos_of_card_eq_finrank (CoordinateAlgebra P) (hcard.trans hdim.symm)⟩
  · rintro ⟨hdim, htr⟩
    exact card_eq_finrank_of_trace_pos (2 * P.totalDegree ^ 2) (CoordinateAlgebra P) hdim htr

end

end MO323720Proof

theorem OMA.solution : type_of% @OMA.S_mo_323720.main :=
  MO323720Proof.solution_aux
