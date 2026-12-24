import OMAStatements.S_mo_172978
import Mathlib

open OMA.S_mo_172978

private lemma polyMu_spec {p : ℕ} (hp : Nat.Prime p) {f : Polynomial ℤ} (hf : f ≠ 0) :
    (∀ k : ℕ, (p : ℤ) ^ polyMu p f ∣ f.coeff k) ∧
    ¬ (∀ k : ℕ, (p : ℤ) ^ (polyMu p f + 1) ∣ f.coeff k) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hne : f.support.Nonempty := Polynomial.support_nonempty.mpr hf
  have hmu : polyMu p f = f.support.inf' hne (fun k ↦ padicValInt p (f.coeff k)) := by
    simp [polyMu, hne]
  rw [hmu]
  set m := f.support.inf' hne (fun k ↦ padicValInt p (f.coeff k))
  constructor
  · intro k
    by_cases hk : k ∈ f.support
    · have hle : m ≤ padicValInt p (f.coeff k) := Finset.inf'_le _ hk
      have hc0 : f.coeff k ≠ 0 := Polynomial.mem_support_iff.mp hk
      have hnat : p ^ m ∣ (f.coeff k).natAbs := (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hc0)).mpr hle
      exact_mod_cast (by rwa [← Int.natCast_dvd] at hnat : ((p ^ m : ℕ) : ℤ) ∣ f.coeff k)
    · rw [Polynomial.notMem_support_iff.mp hk]; exact dvd_zero _
  · intro hall
    obtain ⟨k0, hk0, hmin⟩ := Finset.exists_mem_eq_inf' hne (fun k ↦ padicValInt p (f.coeff k))
    have hc0 : f.coeff k0 ≠ 0 := Polynomial.mem_support_iff.mp hk0
    have hnat : p ^ (m + 1) ∣ (f.coeff k0).natAbs := by
      rw [← Int.natCast_dvd]; simpa using hall k0
    have hle := (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hc0)).mp hnat
    change m = padicValNat p (f.coeff k0).natAbs at hmin
    omega

private lemma polyMu_eq_of_dvd {p : ℕ} (hp : Nat.Prime p) {f : Polynomial ℤ} {m : ℕ} (hf : f ≠ 0)
    (hdvd : ∀ k : ℕ, (p : ℤ) ^ m ∣ f.coeff k)
    (hndvd : ¬ ∀ k : ℕ, (p : ℤ) ^ (m + 1) ∣ f.coeff k) : polyMu p f = m := by
  obtain ⟨h1, h2⟩ := polyMu_spec hp hf
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h2 fun k ↦ dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) (hdvd k)
  · exact hndvd fun k ↦ dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) (h1 k)

private lemma prim_mul_not_dvd {p : ℕ} (hp : Nat.Prime p) {f g : Polynomial ℤ}
    (hf : ∃ k, ¬ (p : ℤ) ∣ f.coeff k) (hg : ∃ k, ¬ (p : ℤ) ∣ g.coeff k) :
    ∃ k, ¬ (p : ℤ) ∣ (f * g).coeff k := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let q := Int.castRingHom (ZMod p)
  have hf_bar : f.map q ≠ 0 := by
    obtain ⟨k, hk⟩ := hf
    intro h0
    have := congrArg (Polynomial.coeff · k) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, q] at this
    exact hk ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this)
  have hg_bar : g.map q ≠ 0 := by
    obtain ⟨k, hk⟩ := hg
    intro h0
    have := congrArg (Polynomial.coeff · k) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, q] at this
    exact hk ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this)
  have hmul_ne : (f * g).map q ≠ 0 := by
    rw [Polynomial.map_mul]; exact mul_ne_zero hf_bar hg_bar
  obtain ⟨k, hk⟩ := Polynomial.support_nonempty.mpr hmul_ne
  refine ⟨k, fun hdvd ↦ ?_⟩
  have h0 : ((f * g).map q).coeff k = 0 := by
    rw [Polynomial.coeff_map]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
  exact Polynomial.mem_support_iff.mp hk h0

theorem OMA.solution : type_of% @OMA.S_mo_172978.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1. List sum additivity, zero characterization, SES inequalities
    intro l₁ l₂
    refine ⟨List.sum_append, ?_, fun μK μN ↦ by omega⟩
    induction l₁ with
    | nil => simp
    | cons a t ih =>
      simp only [List.sum_cons, List.mem_cons, forall_eq_or_imp, Nat.add_eq_zero_iff, ih]
  · -- 2. Surjection preserves p^μ-annihilation
    intro R M N _ _ _ _ _ π p μ hsurj hann y
    obtain ⟨x, rfl⟩ := hsurj y
    rw [← map_smul, hann x, map_zero]
  · -- 3. Pseudo-surjection monotonicity
    intro μK μIm μC μBig hle hC heq; omega
  · -- 4. polyMu p (p^a * f) = a + polyMu p f
    intro p hp f a hf
    have : Fact (Nat.Prime p) := ⟨hp⟩
    have hp_ne : ((p : ℤ) : Polynomial ℤ) ≠ 0 := by
      rw [← Polynomial.C_eq_intCast]
      exact Polynomial.C_ne_zero.mpr (Int.natCast_ne_zero.mpr hp.ne_zero)
    have hmul_ne : ((p : ℤ) : Polynomial ℤ) ^ a * f ≠ 0 :=
      mul_ne_zero (pow_ne_zero a hp_ne) hf
    obtain ⟨h1, h2⟩ := polyMu_spec hp hf
    have hcoeff : ∀ k : ℕ, (((p : ℤ) : Polynomial ℤ) ^ a * f).coeff k = (p : ℤ) ^ a * f.coeff k := by
      intro k
      rw [show ((p : ℤ) : Polynomial ℤ) ^ a = Polynomial.C ((p : ℤ) ^ a) by simp [Polynomial.C_eq_intCast]]
      exact Polynomial.coeff_C_mul f
    refine polyMu_eq_of_dvd hp hmul_ne ?_ ?_
    · intro k; rw [hcoeff k, pow_add]; exact mul_dvd_mul_left _ (h1 k)
    · intro hall; apply h2; intro k
      have hk := hall k; rw [hcoeff k, show a + polyMu p f + 1 = a + (polyMu p f + 1) by omega, pow_add] at hk
      have hpa : (p : ℤ) ^ a ≠ 0 := pow_ne_zero a (by exact_mod_cast hp.ne_zero)
      obtain ⟨c, hc⟩ := hk
      exact ⟨c, mul_left_cancel₀ hpa (by linarith)⟩
  · -- 5. Gauss's lemma: polyMu p (f * g) = polyMu p f + polyMu p g and divisibility monotonicity
    have hadd : ∀ (p : ℕ), Nat.Prime p → ∀ (f g : Polynomial ℤ), f ≠ 0 → g ≠ 0 →
        polyMu p (f * g) = polyMu p f + polyMu p g := by
      intro p hp f g hf hg
      have : Fact (Nat.Prime p) := ⟨hp⟩
      obtain ⟨hf1, hf2⟩ := polyMu_spec hp hf
      obtain ⟨hg1, hg2⟩ := polyMu_spec hp hg
      set mf := polyMu p f
      set mg := polyMu p g
      let f₀ : Polynomial ℤ := Polynomial.ofFn (f.natDegree + 1) (fun i ↦ f.coeff i / (p : ℤ) ^ mf)
      -- Construct exact primitive parts f₀, g₀ with f = C(p^mf) * f₀, g = C(p^mg) * g₀
      have hdiv_poly : ∀ (h : Polynomial ℤ) (m : ℕ), (∀ k, (p : ℤ) ^ m ∣ h.coeff k) →
          ∃ h₀ : Polynomial ℤ, h = Polynomial.C ((p : ℤ) ^ m) * h₀ := by
        intro h m hm
        refine ⟨∑ k ∈ h.support, Polynomial.monomial k (h.coeff k / (p : ℤ) ^ m), ?_⟩
        ext k
        rw [Polynomial.coeff_C_mul, Polynomial.finset_sum_coeff]
        by_cases hk : k ∈ h.support
        · rw [Finset.sum_eq_single k]
          · rw [Polynomial.coeff_monomial_same, Int.mul_ediv_cancel' (hm k)]
          · intro j _ hne; simp [Polynomial.coeff_monomial, hne]
          · intro h'; exact absurd hk h'
        · rw [Polynomial.notMem_support_iff.mp hk]
          have h0 : ∑ j ∈ h.support, (Polynomial.monomial j (h.coeff j / (p : ℤ) ^ m)).coeff k = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by simp [Polynomial.coeff_monomial, show j ≠ k from fun heq ↦ hk (heq ▸ hj)]
          rw [h0, mul_zero]
      obtain ⟨fp, hfp⟩ := hdiv_poly f mf hf1
      obtain ⟨gp, hgp⟩ := hdiv_poly g mg hg1
      have hpmf_ne : (p : ℤ) ^ mf ≠ 0 := pow_ne_zero mf (by exact_mod_cast hp.ne_zero)
      have hpmg_ne : (p : ℤ) ^ mg ≠ 0 := pow_ne_zero mg (by exact_mod_cast hp.ne_zero)
      have hfp_prim : ∃ k, ¬ (p : ℤ) ∣ fp.coeff k := by
        by_contra h; push Not at h; apply hf2; intro k
        rw [hfp, Polynomial.coeff_C_mul, pow_succ]
        exact mul_dvd_mul_left _ (h k)
      have hgp_prim : ∃ k, ¬ (p : ℤ) ∣ gp.coeff k := by
        by_contra h; push Not at h; apply hg2; intro k
        rw [hgp, Polynomial.coeff_C_mul, pow_succ]
        exact mul_dvd_mul_left _ (h k)
      have hfg_eq : f * g = Polynomial.C ((p : ℤ) ^ (mf + mg)) * (fp * gp) := by
        rw [hfp, hgp, pow_add, map_mul]; ring
      obtain ⟨k0, hk0⟩ := prim_mul_not_dvd hp hfp_prim hgp_prim
      refine polyMu_eq_of_dvd hp (mul_ne_zero hf hg) ?_ ?_
      · intro k; rw [hfg_eq, Polynomial.coeff_C_mul]; exact dvd_mul_right _ _
      · intro hall
        have h0 := hall k0
        rw [hfg_eq, Polynomial.coeff_C_mul, pow_succ] at h0
        have hp_mg_ne : (p : ℤ) ^ (mf + mg) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
        obtain ⟨c, hc⟩ := h0
        exact hk0 ⟨c, mul_left_cancel₀ hp_mg_ne (by linarith)⟩
    intro p hp f g hf hg
    refine ⟨hadd p hp f g hf hg, fun ⟨h, hh⟩ ↦ ?_⟩
    have hh_ne : h ≠ 0 := fun h0 ↦ hg (by rw [hh, h0, mul_zero])
    rw [hh, hadd p hp f h hf hh_ne]; omega
