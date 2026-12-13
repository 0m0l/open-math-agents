import OMAReductions.R_mo_268719_R1
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Separable
import Mathlib.NumberTheory.Padics.Hensel

/-!
Proof of `mo-268719.R1.H1`:
Embed `K` in two distinct ways `i₁ ≠ i₂` into `AlgebraicClosure ℚ`, adjoin a square root `sqa`
of `i₁ a` and the images of a primitive element of `K`, and let `γ` be a primitive element of the
resulting finite extension `M / ℚ`. Clearing denominators of `minpoly ℚ γ`, its Bezout relation with
its derivative, and the rational polynomial expressions for `j₂ a` and `(j₂ a)⁻¹`, Schur's theorem
produces an odd prime `p` avoiding all denominators with a modular root of the cleared minimal
polynomial. Hensel's lemma lifts this to a root in `PadicInt p`, giving `Φ : M →ₐ[ℚ] Padic p`, and
`σ = Φ.comp j₁`, `τ = Φ.comp j₂` satisfy all required conditions.
-/

open Polynomial

private lemma clear_denom (f : Polynomial ℚ) :
    ∃ (D : ℕ) (F : Polynomial ℤ),
      0 < D ∧ F.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * f := by
  let D : ℕ := f.support.prod (fun i => (f.coeff i).den)
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (f.coeff i).pos
  let F : Polynomial ℤ :=
    ∑ i ∈ f.support,
      Polynomial.monomial i ((f.coeff i).num * ((D / (f.coeff i).den : ℕ) : ℤ))
  refine ⟨D, F, hD_pos, ?_⟩
  ext k
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  dsimp only [F]
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial]
  by_cases hk : k ∈ f.support
  · rw [Finset.sum_ite_eq' f.support k, if_pos hk]
    have hdvd : (f.coeff k).den ∣ D := Finset.dvd_prod_of_mem (fun i => (f.coeff i).den) hk
    have hmul_nat : (D / (f.coeff k).den) * (f.coeff k).den = D := Nat.div_mul_cancel hdvd
    have hden_ne : ((f.coeff k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (f.coeff k).den_nz
    have hq : ((f.coeff k).num : ℚ) = f.coeff k * ((f.coeff k).den : ℚ) := by
      have h := (f.coeff k).num_div_den
      field_simp [hden_ne] at h
      linarith
    have hmul_q : ((D / (f.coeff k).den : ℕ) : ℚ) * ((f.coeff k).den : ℚ) = (D : ℚ) := by
      exact_mod_cast hmul_nat
    simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]
    calc
      ((f.coeff k).num : ℚ) * ((D / (f.coeff k).den : ℕ) : ℚ)
          = (f.coeff k * ((f.coeff k).den : ℚ)) * ((D / (f.coeff k).den : ℕ) : ℚ) := by rw [hq]
      _ = f.coeff k * (((D / (f.coeff k).den : ℕ) : ℚ) * ((f.coeff k).den : ℚ)) := by ring
      _ = f.coeff k * (D : ℚ) := by rw [hmul_q]
      _ = (D : ℚ) * f.coeff k := by ring
  · rw [Finset.sum_ite_eq' f.support k, if_neg hk]
    have hfk : f.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
    simp [hfk]

private lemma schur_prime (F : Polynomial ℤ) (hdeg : 1 ≤ F.natDegree) (h0 : F.eval 0 ≠ 0)
    (N : ℕ) (hN : 0 < N) :
    ∃ (p : ℕ) (n : ℤ), p.Prime ∧ ¬ (p ∣ N) ∧ (p : ℤ) ∣ F.eval n := by
  let c0 : ℤ := F.eval 0
  have hc0 : c0 ≠ 0 := h0
  have hc0_coeff : F.coeff 0 = c0 := by
    simpa [c0] using (Polynomial.coeff_zero_eq_eval_zero F)
  let H : Polynomial ℤ :=
    1 + ∑ i ∈ Finset.Ico 1 (F.natDegree + 1),
      Polynomial.monomial i (F.coeff i * (N : ℤ) ^ i * c0 ^ (i - 1))
  have hH_coeff_top :
      H.coeff F.natDegree =
        F.coeff F.natDegree * (N : ℤ) ^ F.natDegree * c0 ^ (F.natDegree - 1) := by
    dsimp only [H]
    rw [Polynomial.coeff_add, Polynomial.coeff_one, if_neg (by omega : F.natDegree ≠ 0), zero_add,
      Polynomial.finset_sum_coeff]
    simp only [Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq' (Finset.Ico 1 (F.natDegree + 1)) F.natDegree,
      if_pos (Finset.mem_Ico.mpr ⟨hdeg, Nat.lt_succ_self _⟩)]
  have hF_top_ne : F.coeff F.natDegree ≠ 0 := by
    rw [← Polynomial.leadingCoeff]
    exact Polynomial.leadingCoeff_ne_zero.mpr (by
      intro hF0
      rw [hF0, Polynomial.natDegree_zero] at hdeg
      omega)
  have hN_ne : (N : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hN.ne'
  have hH_top_ne : H.coeff F.natDegree ≠ 0 := by
    rw [hH_coeff_top]
    exact mul_ne_zero (mul_ne_zero hF_top_ne (pow_ne_zero _ hN_ne)) (pow_ne_zero _ hc0)
  have hH_deg : 1 ≤ H.natDegree :=
    le_trans hdeg (Polynomial.le_natDegree_of_ne_zero hH_top_ne)
  have hP_ne : (H + 1) * H * (H - 1) ≠ 0 := by
    have hH0 : H ≠ 0 := by
      intro h
      rw [h, Polynomial.natDegree_zero] at hH_deg
      omega
    have hH1 : H + 1 ≠ 0 := by
      intro h
      have hcoeff : (H + 1).coeff F.natDegree = 0 := by rw [h, Polynomial.coeff_zero]
      rw [Polynomial.coeff_add, Polynomial.coeff_one, if_neg (by omega : F.natDegree ≠ 0),
        add_zero] at hcoeff
      exact hH_top_ne hcoeff
    have hHm1 : H - 1 ≠ 0 := by
      intro h
      have hcoeff : (H - 1).coeff F.natDegree = 0 := by rw [h, Polynomial.coeff_zero]
      rw [Polynomial.coeff_sub, Polynomial.coeff_one, if_neg (by omega : F.natDegree ≠ 0),
        sub_zero] at hcoeff
      exact hH_top_ne hcoeff
    exact mul_ne_zero (mul_ne_zero hH1 hH0) hHm1
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset ((H + 1) * H * (H - 1)).roots.toFinset
  have hkeval : ((H + 1) * H * (H - 1)).eval k ≠ 0 := by
    intro hev
    apply hk
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
    exact hev
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_one] at hkeval
  have hval_gt : 1 < (H.eval k).natAbs := by
    have h1 : H.eval k + 1 ≠ 0 := fun h => hkeval (by simp [h])
    have h2 : H.eval k ≠ 0 := fun h => hkeval (by simp [h])
    have h3 : H.eval k - 1 ≠ 0 := fun h => hkeval (by simp [h])
    omega
  let p : ℕ := (H.eval k).natAbs.minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd_abs : p ∣ (H.eval k).natAbs := Nat.minFac_dvd _
  have hp_dvd_H : (p : ℤ) ∣ H.eval k := Int.natCast_dvd.mpr hp_dvd_abs
  have hN_dvd_Hsub : (N : ℤ) ∣ H.eval k - 1 := by
    have hsub : H.eval k - 1 =
        ∑ i ∈ Finset.Ico 1 (F.natDegree + 1),
          (F.coeff i * (N : ℤ) ^ i * c0 ^ (i - 1)) * k ^ i := by
      dsimp only [H]
      simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_finset_sum,
        Polynomial.eval_monomial]
      ring
    rw [hsub]
    apply Finset.dvd_sum
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hNi : (N : ℤ) ∣ (N : ℤ) ^ i := dvd_pow_self (N : ℤ) (by omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hNi _) _) _
  have hp_not_dvd_N : ¬ (p ∣ N) := by
    intro hdiv
    have hdivZ : (p : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.mpr hdiv
    have h1 : (p : ℤ) ∣ H.eval k - 1 := dvd_trans hdivZ hN_dvd_Hsub
    have h2 : (p : ℤ) ∣ (1 : ℤ) := by
      have hsub : H.eval k - (H.eval k - 1) = 1 := by ring
      rw [← hsub]
      exact dvd_sub hp_dvd_H h1
    have hp1 : p ∣ 1 := Int.natCast_dvd_natCast.mp h2
    exact hp_prime.not_dvd_one hp1
  have hFeval : F.eval ((N : ℤ) * c0 * k) = c0 * H.eval k := by
    rw [Polynomial.eval_eq_sum_range]
    have hrange : Finset.range (F.natDegree + 1) =
        insert 0 (Finset.Ico 1 (F.natDegree + 1)) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hrange, Finset.sum_insert (by simp)]
    simp only [pow_zero, mul_one, hc0_coeff]
    dsimp only [H]
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_finset_sum,
      Polynomial.eval_monomial, mul_add, mul_one, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hcpow : c0 * c0 ^ (i - 1) = c0 ^ i := by
      rw [← pow_succ', Nat.sub_add_cancel hi1]
    calc
      F.coeff i * ((N : ℤ) * c0 * k) ^ i
          = F.coeff i * (N : ℤ) ^ i * c0 ^ i * k ^ i := by ring
      _ = F.coeff i * (N : ℤ) ^ i * (c0 * c0 ^ (i - 1)) * k ^ i := by rw [hcpow]
      _ = c0 * (F.coeff i * (N : ℤ) ^ i * c0 ^ (i - 1) * k ^ i) := by ring
  refine ⟨p, (N : ℤ) * c0 * k, hp_prime, hp_not_dvd_N, ?_⟩
  rw [hFeval]
  exact dvd_mul_of_dvd_right hp_dvd_H c0

private lemma padic_aeval_norm_le_one {p : ℕ} [Fact p.Prime] (z : PadicInt p)
    (q : Polynomial ℚ) (D : ℕ) (Q : Polynomial ℤ)
    (hmap : Q.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * q)
    (hndvd : ¬ (p ∣ D)) :
    ‖Polynomial.aeval (z : Padic p) q‖ ≤ 1 := by
  have hp_cop : p.Coprime D := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hndvd
  have hD_norm : ‖(D : Padic p)‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr hp_cop
  have hmul : (D : Padic p) * Polynomial.aeval (z : Padic p) q =
      ((Polynomial.aeval z Q : PadicInt p) : Padic p) := by
    have h1 : Polynomial.aeval (z : Padic p) (Q.map (Int.castRingHom ℚ)) =
        Polynomial.aeval (z : Padic p) (Polynomial.C (D : ℚ) * q) := by
      rw [hmap]
    rw [map_mul, Polynomial.aeval_C] at h1
    have hC : algebraMap ℚ (Padic p) (D : ℚ) = (D : Padic p) := by simp
    rw [hC] at h1
    rw [← h1]
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap ℚ (Padic p)).comp (Int.castRingHom ℚ) = algebraMap ℤ (Padic p) := by
      ext
      simp
    rw [hcomp]
    have hsub : (Polynomial.eval₂ (algebraMap ℤ (Padic p)) (z : Padic p) Q : Padic p) =
        ((Polynomial.aeval z Q : PadicInt p) : Padic p) := by
      rw [Polynomial.aeval_def]
      have hhom := Polynomial.hom_eval₂ Q (algebraMap ℤ (PadicInt p)) (PadicInt.Coe.ringHom (p := p)) z
      have hcomp2 : (PadicInt.Coe.ringHom (p := p)).comp (algebraMap ℤ (PadicInt p)) =
          algebraMap ℤ (Padic p) := by
        ext
        simp
      rw [hcomp2] at hhom
      exact hhom.symm
    exact hsub
  have hnorm_eq : ‖Polynomial.aeval (z : Padic p) q‖ =
      ‖((Polynomial.aeval z Q : PadicInt p) : Padic p)‖ := by
    have := congrArg norm hmul
    rw [norm_mul, hD_norm, one_mul] at this
    exact this
  rw [hnorm_eq]
  exact PadicInt.norm_le_one (Polynomial.aeval z Q)

private lemma padic_val_zero_of_norm_eq_one {p : ℕ} [Fact p.Prime] {x : Padic p}
    (hx : x ≠ 0) (hnorm : ‖x‖ = 1) : x.valuation = 0 := by
  have h1 : (p : ℝ) ^ (-x.valuation) = (p : ℝ) ^ (0 : ℤ) := by
    rw [← Padic.norm_eq_zpow_neg_valuation hx, hnorm, zpow_zero]
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hneg : -x.valuation = 0 :=
    zpow_right_injective₀ (by linarith) hp1.ne' h1
  omega

theorem OMA.solution : OMA.R_mo_268719_R1.H1 := by
  classical
  intro K _ _ _ a ha hfin
  -- Step 1: primitive element β of K / ℚ and two distinct embeddings K →ₐ[ℚ] AlgebraicClosure ℚ
  obtain ⟨β, hβ_top⟩ := Field.exists_primitive_element ℚ K
  have hβ_int : IsIntegral ℚ β := Algebra.IsIntegral.isIntegral β
  let pbK : PowerBasis ℚ K :=
    (IntermediateField.adjoin.powerBasis hβ_int).map
      ((IntermediateField.equivOfEq hβ_top).trans IntermediateField.topEquiv)
  have hpbK_gen : pbK.gen = β := by
    simp [pbK, IntermediateField.adjoin.powerBasis]
  have hpbK_dim : pbK.dim = Module.finrank ℚ K := pbK.finrank.symm
  let g : Polynomial ℚ := minpoly ℚ β
  have hg_deg : 1 < g.natDegree := by
    have hdeg_eq : g.natDegree = pbK.dim := by
      dsimp only [g]
      rw [← hpbK_gen]
      exact (PowerBasis.natDegree_minpoly pbK).symm
    omega
  let Ω := AlgebraicClosure ℚ
  let gΩ : Polynomial Ω := g.map (algebraMap ℚ Ω)
  have hg_irr : Irreducible g := minpoly.irreducible hβ_int
  have hg_sep : g.Separable := hg_irr.separable
  have hgΩ_sep : gΩ.Separable := hg_sep.map
  have hgΩ_splits : gΩ.Splits := IsAlgClosed.splits gΩ
  have hgΩ_nodup : gΩ.roots.Nodup := Polynomial.nodup_roots hgΩ_sep
  have hgΩ_card : 1 < gΩ.roots.card := by
    have h1 := hgΩ_splits.natDegree_eq_card_roots
    have h2 : gΩ.natDegree = g.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ Ω).injective g
    omega
  obtain ⟨r1, hr1_mem, r2, hr2_mem, hr_ne⟩ :
      ∃ r1 ∈ gΩ.roots, ∃ r2 ∈ gΩ.roots, r1 ≠ r2 := by
    have hroots_ne : gΩ.roots ≠ 0 := by
      intro h0
      rw [h0] at hgΩ_card
      simp at hgΩ_card
    rcases Multiset.exists_mem_of_ne_zero hroots_ne with ⟨r1, hr1⟩
    have hsub_card : 0 < (gΩ.roots.erase r1).card := by
      rw [Multiset.card_erase_of_mem hr1, Nat.pred_eq_sub_one]
      omega
    have hsub_ne : gΩ.roots.erase r1 ≠ 0 := by
      intro h0
      rw [h0] at hsub_card
      simp at hsub_card
    rcases Multiset.exists_mem_of_ne_zero hsub_ne with ⟨r2, hr2⟩
    have hr2_in : r2 ∈ gΩ.roots := Multiset.mem_of_mem_erase hr2
    have hne : r1 ≠ r2 := by
      intro heq
      subst heq
      have hle1 : Multiset.count r1 gΩ.roots ≤ 1 := Multiset.nodup_iff_count_le_one.mp hgΩ_nodup r1
      have hc := Multiset.count_erase_self r1 gΩ.roots
      have hpos : 0 < Multiset.count r1 (gΩ.roots.erase r1) := Multiset.count_pos.mpr hr2
      omega
    exact ⟨r1, hr1, r2, hr2_in, hne⟩
  have hgΩ_ne : gΩ ≠ 0 := Polynomial.map_ne_zero hg_irr.ne_zero
  have hr1_root : Polynomial.aeval r1 (minpoly ℚ pbK.gen) = 0 := by
    rw [hpbK_gen, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact (Polynomial.mem_roots hgΩ_ne).mp hr1_mem
  have hr2_root : Polynomial.aeval r2 (minpoly ℚ pbK.gen) = 0 := by
    rw [hpbK_gen, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact (Polynomial.mem_roots hgΩ_ne).mp hr2_mem
  let i1 : K →ₐ[ℚ] Ω := pbK.lift r1 hr1_root
  let i2 : K →ₐ[ℚ] Ω := pbK.lift r2 hr2_root
  have hi1_gen : i1 β = r1 := by rw [← hpbK_gen]; exact pbK.lift_gen r1 hr1_root
  have hi2_gen : i2 β = r2 := by rw [← hpbK_gen]; exact pbK.lift_gen r2 hr2_root
  -- Step 2: adjoin square root of i1 a and images of β into M ⊆ Ω
  have hsq_deg : (Polynomial.X ^ 2 - Polynomial.C (i1 a) : Polynomial Ω).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by norm_num : 0 < 2)]
    decide
  obtain ⟨sqa, hsqa_root⟩ := IsAlgClosed.exists_root _ hsq_deg
  have hsqa : sqa ^ 2 = i1 a := by
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hsqa_root
    exact hsqa_root
  let S : Set Ω := {r1, r2, sqa}
  have hS_fin : S.Finite := by
    change ({r1, r2, sqa} : Set Ω).Finite
    exact (Set.finite_singleton sqa).insert r2 |>.insert r1
  haveI : Finite S := hS_fin.to_subtype
  have hS_int : ∀ x ∈ S, IsIntegral ℚ x := fun x _ =>
    isAlgebraic_iff_isIntegral.mp ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x)
  let M : IntermediateField ℚ Ω := IntermediateField.adjoin ℚ S
  haveI : FiniteDimensional ℚ M := IntermediateField.finiteDimensional_adjoin hS_int
  have hr1_M : r1 ∈ M := IntermediateField.subset_adjoin ℚ S (by simp [S])
  have hr2_M : r2 ∈ M := IntermediateField.subset_adjoin ℚ S (by simp [S])
  have hsqa_M : sqa ∈ M := IntermediateField.subset_adjoin ℚ S (by simp [S])
  have hmem_K : ∀ x : K, ∃ q : Polynomial ℚ, Polynomial.aeval β q = x := by
    intro x
    have hx : x ∈ (IntermediateField.adjoin ℚ ({β} : Set K)).toSubalgebra := by
      change x ∈ IntermediateField.adjoin ℚ ({β} : Set K)
      rw [hβ_top]
      trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hβ_int.isAlgebraic] at hx
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
    exact hx
  have hi1_range : ∀ x : K, i1 x ∈ M := by
    intro x
    obtain ⟨q, rfl⟩ := hmem_K x
    rw [← Polynomial.aeval_algHom_apply, hi1_gen]
    exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hr1_M)
      (Polynomial.aeval_mem_adjoin_singleton ℚ r1)
  have hi2_range : ∀ x : K, i2 x ∈ M := by
    intro x
    obtain ⟨q, rfl⟩ := hmem_K x
    rw [← Polynomial.aeval_algHom_apply, hi2_gen]
    exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hr2_M)
      (Polynomial.aeval_mem_adjoin_singleton ℚ r2)
  let j1 : K →ₐ[ℚ] M := i1.codRestrict M.toSubalgebra hi1_range
  let j2 : K →ₐ[ℚ] M := i2.codRestrict M.toSubalgebra hi2_range
  have hj_ne : j1 ≠ j2 := by
    intro heq
    apply hr_ne
    have h : (j1 β : Ω) = (j2 β : Ω) := congrArg (fun f : K →ₐ[ℚ] M => (f β : Ω)) heq
    change i1 β = i2 β at h
    rw [hi1_gen, hi2_gen] at h
    exact h
  -- Step 3: primitive element γ of M / ℚ
  obtain ⟨γ, hγ_top⟩ := Field.exists_primitive_element ℚ M
  have hγ_int : IsIntegral ℚ γ := Algebra.IsIntegral.isIntegral γ
  let pbM : PowerBasis ℚ M :=
    (IntermediateField.adjoin.powerBasis hγ_int).map
      ((IntermediateField.equivOfEq hγ_top).trans IntermediateField.topEquiv)
  have hpbM_gen : pbM.gen = γ := by
    simp [pbM, IntermediateField.adjoin.powerBasis]
  have hfinM : 1 < Module.finrank ℚ M := by
    have hinj : Function.Injective j1.toLinearMap := j1.injective
    have hle : Module.finrank ℚ K ≤ Module.finrank ℚ M :=
      LinearMap.finrank_le_finrank_of_injective hinj
    omega
  let f : Polynomial ℚ := minpoly ℚ γ
  have hf_irr : Irreducible f := minpoly.irreducible hγ_int
  have hf_deg : 1 < f.natDegree := by
    have hdeg_eq : f.natDegree = pbM.dim := by
      dsimp only [f]
      rw [← hpbM_gen]
      exact (PowerBasis.natDegree_minpoly pbM).symm
    have hdim_eq : pbM.dim = Module.finrank ℚ M := pbM.finrank.symm
    omega
  have hf_eval0 : f.eval 0 ≠ 0 := by
    intro h0
    have hdvd : Polynomial.X ∣ f := by
      have h1 : Polynomial.X - Polynomial.C (0 : ℚ) ∣ f := Polynomial.dvd_iff_isRoot.mpr h0
      simpa using h1
    have hX_irr : Irreducible (Polynomial.X : Polynomial ℚ) := Polynomial.irreducible_X
    obtain ⟨u, hu⟩ := hdvd
    rcases hf_irr.isUnit_or_isUnit hu with hXu | huu
    · exact hX_irr.not_isUnit hXu
    · have hdeg_u : u.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit huu
      have hdeg_f : f.natDegree = 1 := by
        rw [hu, Polynomial.natDegree_mul Polynomial.X_ne_zero huu.ne_zero,
          Polynomial.natDegree_X, hdeg_u]
      omega
  -- Express j2 a and (j2 a)⁻¹ as ℚ-polynomials in γ
  have hmem_poly : ∀ x : M, ∃ q : Polynomial ℚ, Polynomial.aeval γ q = x := by
    intro x
    have hx : x ∈ (IntermediateField.adjoin ℚ ({γ} : Set M)).toSubalgebra := by
      change x ∈ IntermediateField.adjoin ℚ ({γ} : Set M)
      rw [hγ_top]
      trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hγ_int.isAlgebraic] at hx
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
    exact hx
  obtain ⟨q1, hq1⟩ := hmem_poly (j2 a)
  obtain ⟨q2, hq2⟩ := hmem_poly (j2 a)⁻¹
  -- Step 4: Clear denominators of f, Bezout relation u*f + v*f' = 1, q1, q2
  obtain ⟨D0, F, hD0_pos, hF_map⟩ := clear_denom f
  have hF_deg : 1 ≤ F.natDegree := by
    have h0 := congrArg Polynomial.natDegree hF_map
    have h1 : (F.map (Int.castRingHom ℚ)).natDegree = F.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective F
    have h2 : (Polynomial.C (D0 : ℚ) * f).natDegree = f.natDegree := by
      rw [Polynomial.natDegree_C_mul (Nat.cast_ne_zero.mpr hD0_pos.ne')]
    omega
  have hF_eval0 : F.eval 0 ≠ 0 := by
    intro h0
    have h1 := congrArg (Polynomial.eval (0 : ℚ)) hF_map
    rw [Polynomial.eval_map, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero, h0, map_zero] at h1
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hD0_pos.ne') hf_eval0 h1.symm
  have hf_sep : f.Separable := hf_irr.separable
  obtain ⟨u, v, huv⟩ := hf_sep
  obtain ⟨Du, U, hDu_pos, hU_map⟩ := clear_denom u
  obtain ⟨Dv, V, hDv_pos, hV_map⟩ := clear_denom v
  obtain ⟨D1, Q1, hD1_pos, hQ1_map⟩ := clear_denom q1
  obtain ⟨D2, Q2, hD2_pos, hQ2_map⟩ := clear_denom q2
  -- Bezout identity in ℤ[X]: (Dv * U) * F + (Du * V) * F.derivative = C (D0 * Du * Dv)
  have hF_deriv_map : F.derivative.map (Int.castRingHom ℚ) =
      Polynomial.C (D0 : ℚ) * f.derivative := by
    rw [← Polynomial.derivative_map, hF_map, Polynomial.derivative_C_mul]
  let Dbez : ℕ := D0 * Du * Dv
  have hDbez_pos : 0 < Dbez := Nat.mul_pos (Nat.mul_pos hD0_pos hDu_pos) hDv_pos
  have hbez : Polynomial.C (Dv : ℤ) * U * F + Polynomial.C (Du : ℤ) * V * F.derivative =
      Polynomial.C (Dbez : ℤ) := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Int.coe_castRingHom, Int.cast_natCast, hU_map, hV_map, hF_map, hF_deriv_map]
    have hC : Polynomial.C (Dbez : ℚ) =
        Polynomial.C (D0 : ℚ) * Polynomial.C (Du : ℚ) * Polynomial.C (Dv : ℚ) := by
      dsimp only [Dbez]
      simp [map_mul]
    rw [hC]
    calc
      Polynomial.C (Dv : ℚ) * (Polynomial.C (Du : ℚ) * u) * (Polynomial.C (D0 : ℚ) * f) +
          Polynomial.C (Du : ℚ) * (Polynomial.C (Dv : ℚ) * v) *
            (Polynomial.C (D0 : ℚ) * f.derivative)
          = Polynomial.C (D0 : ℚ) * Polynomial.C (Du : ℚ) * Polynomial.C (Dv : ℚ) *
              (u * f + v * f.derivative) := by ring
      _ = Polynomial.C (D0 : ℚ) * Polynomial.C (Du : ℚ) * Polynomial.C (Dv : ℚ) := by
            rw [huv, mul_one]
  -- Step 5: Schur's theorem for N = 2 * D0 * Dbez * D1 * D2
  let N : ℕ := 2 * D0 * Dbez * D1 * D2
  have hN_pos : 0 < N := by
    have := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num : 0 < 2) hD0_pos) hDbez_pos) hD1_pos) hD2_pos
    exact this
  obtain ⟨p, n, hp_prime, hp_ndvd_N, hp_dvd_Fn⟩ := schur_prime F hF_deg hF_eval0 N hN_pos
  have hp_ndvd_2 : ¬ (p ∣ 2) := fun h => hp_ndvd_N (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _) _)
  have hp_ndvd_D0 : ¬ (p ∣ D0) := fun h => hp_ndvd_N (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _)
  have hp_ndvd_Dbez : ¬ (p ∣ Dbez) := fun h => hp_ndvd_N (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _)
  have hp_ndvd_D1 : ¬ (p ∣ D1) := fun h => hp_ndvd_N (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
  have hp_ndvd_D2 : ¬ (p ∣ D2) := fun h => hp_ndvd_N (dvd_mul_of_dvd_right h _)
  have hp_gt2 : 2 < p := by
    have h2le := hp_prime.two_le
    rcases lt_or_eq_of_le h2le with h | h
    · exact h
    · exfalso; exact hp_ndvd_2 (h ▸ dvd_refl 2)
  have hp_ndvd_Fderiv : ¬ ((p : ℤ) ∣ F.derivative.eval n) := by
    intro hdiv
    have hev := congrArg (Polynomial.eval n) hbez
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hev
    have h1 : (p : ℤ) ∣ (Dbez : ℤ) := by
      rw [← hev]
      exact dvd_add (dvd_mul_of_dvd_right hp_dvd_Fn _) (dvd_mul_of_dvd_right hdiv _)
    exact hp_ndvd_Dbez (Int.natCast_dvd_natCast.mp h1)
  -- Step 6: Hensel's lemma in PadicInt p
  letI : Fact p.Prime := ⟨hp_prime⟩
  have hF_aeval_n : Polynomial.aeval (n : PadicInt p) F = ((F.eval n : ℤ) : PadicInt p) := by
    rw [Polynomial.aeval_def]
    simpa using (Polynomial.eval₂_hom (R := ℤ) (f := algebraMap ℤ (PadicInt p)) (p := F) n)
  have hFd_aeval_n :
      Polynomial.aeval (n : PadicInt p) F.derivative =
        ((F.derivative.eval n : ℤ) : PadicInt p) := by
    rw [Polynomial.aeval_def]
    simpa using (Polynomial.eval₂_hom (R := ℤ) (f := algebraMap ℤ (PadicInt p)) (p := F.derivative) n)
  have hnorm_F : ‖Polynomial.aeval (n : PadicInt p) F‖ < 1 := by
    rw [hF_aeval_n, PadicInt.norm_intCast_lt_one_iff]
    exact hp_dvd_Fn
  have hnorm_Fd : ‖Polynomial.aeval (n : PadicInt p) F.derivative‖ = 1 := by
    rw [hFd_aeval_n]
    apply le_antisymm (PadicInt.norm_le_one _)
    by_contra hlt
    push_neg at hlt
    exact hp_ndvd_Fderiv (PadicInt.norm_intCast_lt_one_iff.mp hlt)
  have hhensel_hyp :
      ‖Polynomial.aeval (n : PadicInt p) F‖ <
        ‖Polynomial.aeval (n : PadicInt p) F.derivative‖ ^ 2 := by
    rw [hnorm_Fd, one_pow]
    exact hnorm_F
  obtain ⟨z, hz_root, _, _, _⟩ := hensels_lemma hhensel_hyp
  -- Lift to Φ : M →ₐ[ℚ] Padic p
  have hz_f_root : Polynomial.aeval (z : Padic p) (minpoly ℚ pbM.gen) = 0 := by
    rw [hpbM_gen]
    have hFz : Polynomial.aeval (z : Padic p) F = 0 := by
      rw [Polynomial.aeval_def]
      have hhom := Polynomial.hom_eval₂ F (algebraMap ℤ (PadicInt p)) (PadicInt.Coe.ringHom (p := p)) z
      have hcomp : (PadicInt.Coe.ringHom (p := p)).comp (algebraMap ℤ (PadicInt p)) =
          algebraMap ℤ (Padic p) := by
        ext
        simp
      rw [hcomp] at hhom
      have hz0 : Polynomial.eval₂ (algebraMap ℤ (PadicInt p)) z F = 0 := by
        simpa [Polynomial.aeval_def] using hz_root
      calc
        Polynomial.eval₂ (algebraMap ℤ (Padic p)) (z : Padic p) F
            = PadicInt.Coe.ringHom (Polynomial.eval₂ (algebraMap ℤ (PadicInt p)) z F) :=
              hhom.symm
        _ = PadicInt.Coe.ringHom 0 := by rw [hz0]
        _ = 0 := map_zero _
    have hmapz : Polynomial.aeval (z : Padic p) (F.map (Int.castRingHom ℚ)) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap ℚ (Padic p)).comp (Int.castRingHom ℚ) = algebraMap ℤ (Padic p) := by
        ext
        simp
      rw [hcomp]
      simpa [Polynomial.aeval_def] using hFz
    rw [hF_map, map_mul, Polynomial.aeval_C] at hmapz
    have hD0_ne : algebraMap ℚ (Padic p) (D0 : ℚ) ≠ 0 := by
      simp [hD0_pos.ne']
    exact (mul_eq_zero.mp hmapz).resolve_left hD0_ne
  let Φ : M →ₐ[ℚ] Padic p := pbM.lift (z : Padic p) hz_f_root
  have hΦ_γ : Φ γ = (z : Padic p) := by
    rw [← hpbM_gen]
    exact pbM.lift_gen (z : Padic p) hz_f_root
  let σ : K →ₐ[ℚ] Padic p := Φ.comp j1
  let τ : K →ₐ[ℚ] Padic p := Φ.comp j2
  refine ⟨p, hp_prime, hp_gt2, σ, τ, ?_, ?_, ?_⟩
  · -- σ ≠ τ
    intro heq
    apply hj_ne
    apply AlgHom.ext
    intro x
    exact Φ.injective (congrArg (fun h : K →ₐ[ℚ] Padic p => h x) heq)
  · -- ∃ w : Padic p, w ^ 2 = σ a
    refine ⟨Φ ⟨sqa, hsqa_M⟩, ?_⟩
    rw [← map_pow]
    change Φ (⟨sqa, hsqa_M⟩ ^ 2) = Φ (j1 a)
    congr 1
    apply Subtype.ext
    change sqa ^ 2 = i1 a
    exact hsqa
  · -- (τ a).valuation = 0
    have hτa_ne : τ a ≠ 0 := map_ne_zero_iff τ τ.injective |>.mpr ha
    have hτa_eq : τ a = Polynomial.aeval (z : Padic p) q1 := by
      change Φ (j2 a) = _
      rw [← hq1, ← Polynomial.aeval_algHom_apply, hΦ_γ]
    have hτainv_eq : (τ a)⁻¹ = Polynomial.aeval (z : Padic p) q2 := by
      have hinv : Φ (j2 a)⁻¹ = (Φ (j2 a))⁻¹ := map_inv₀ Φ (j2 a)
      change (Φ (j2 a))⁻¹ = _
      rw [← hinv, ← hq2, ← Polynomial.aeval_algHom_apply, hΦ_γ]
    have hle1 : ‖τ a‖ ≤ 1 := by
      rw [hτa_eq]
      exact padic_aeval_norm_le_one z q1 D1 Q1 hQ1_map hp_ndvd_D1
    have hle2 : ‖(τ a)⁻¹‖ ≤ 1 := by
      rw [hτainv_eq]
      exact padic_aeval_norm_le_one z q2 D2 Q2 hQ2_map hp_ndvd_D2
    have hnorm1 : ‖τ a‖ = 1 := by
      have hprod : ‖τ a‖ * ‖(τ a)⁻¹‖ = 1 := by
        rw [← norm_mul, mul_inv_cancel₀ hτa_ne, norm_one]
      have hpos1 : 0 ≤ ‖τ a‖ := norm_nonneg _
      have hpos2 : 0 ≤ ‖(τ a)⁻¹‖ := norm_nonneg _
      nlinarith
    exact padic_val_zero_of_norm_eq_one hτa_ne hnorm1
