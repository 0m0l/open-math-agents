import OMAStatements.S_mo_463681
import Mathlib

open UpperHalfPlane hiding I
open ModularForm EisensteinSeries ArithmeticFunction
open scoped ModularForm MatrixGroups ArithmeticFunction.sigma

private lemma modPEq_of_rat_eq_div {p : ℕ} (hp : p.Prime) {q : ℚ} {N D : ℤ} {s : ℤ}
    (hD_ne : D ≠ 0) (hD_nd : ¬ ((p : ℤ) ∣ D)) (heq : q = (N : ℚ) / (D : ℚ))
    (hcong : (N : ZMod p) = (D : ZMod p) * (s : ZMod p)) :
    OMA.S_mo_463681.modPEq p q s := by
  have : Fact p.Prime := ⟨hp⟩
  have hmul : q.num * D = N * (q.den : ℤ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (N : ℚ) / (D : ℚ) := by
      rw [Rat.num_div_den]; exact heq
    have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hDq : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD_ne
    have h2 : (q.num : ℚ) * (D : ℚ) = (N : ℚ) * (q.den : ℚ) := by
      field_simp [hqd, hDq] at h1; linarith
    exact_mod_cast h2
  have hnd : ¬ (p ∣ q.den) := by
    intro hd
    have hpd : (p : ℤ) ∣ (q.den : ℤ) := by exact_mod_cast hd
    have h1 : (p : ℤ) ∣ q.num * D := by
      rw [hmul]; exact dvd_mul_of_dvd_right hpd N
    have h2 : (p : ℤ) ∣ q.num ∨ (p : ℤ) ∣ D := (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_or_dvd h1
    rcases h2 with hnum | hD
    · have hgcd : p ∣ Nat.gcd q.num.natAbs q.den :=
        Nat.dvd_gcd (Int.natCast_dvd_natCast.mp (by simpa [Int.natCast_natAbs] using Int.dvd_natAbs.mpr hnum)) hd
      rw [q.reduced] at hgcd
      exact hp.not_dvd_one hgcd
    · exact hD_nd hD
  refine ⟨hnd, ?_⟩
  have hcast : (q.num : ZMod p) * (D : ZMod p) = (N : ZMod p) * (q.den : ZMod p) := by
    have h := congr_arg (Int.cast : ℤ → ZMod p) hmul
    push_cast at h; exact h
  have hDz : (D : ZMod p) ≠ 0 := fun h0 ↦ hD_nd ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp h0)
  rw [hcong] at hcast
  have hcast' : (q.num : ZMod p) * (D : ZMod p) = ((q.den : ZMod p) * (s : ZMod p)) * (D : ZMod p) := by
    rw [hcast]; ring
  exact mul_right_cancel₀ hDz hcast'

private lemma qExpansion_isInt_mul {k₁ k₂ : ℤ} {f₁ : ModularForm 𝒮ℒ k₁} {f₂ : ModularForm 𝒮ℒ k₂}
    (h1 : ∀ n, ∃ z : ℤ, (qExpansion 1 f₁).coeff n = (z : ℂ))
    (h2 : ∀ n, ∃ z : ℤ, (qExpansion 1 f₂).coeff n = (z : ℂ)) :
    ∀ n, ∃ z : ℤ, (qExpansion 1 (f₁.mul f₂)).coeff n = (z : ℂ) := by
  intro n
  rw [ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL f₁ f₂, PowerSeries.coeff_mul]
  have hsum : ∀ s : Finset (ℕ × ℕ),
      ∃ z : ℤ, (∑ p ∈ s, (qExpansion 1 f₁).coeff p.1 * (qExpansion 1 f₂).coeff p.2) = (z : ℂ) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert p s hp ih =>
      obtain ⟨z1, hz1⟩ := h1 p.1; obtain ⟨z2, hz2⟩ := h2 p.2; obtain ⟨zs, hzs⟩ := ih
      exact ⟨z1 * z2 + zs, by rw [Finset.sum_insert hp, hz1, hz2, hzs]; push_cast; rfl⟩
  exact hsum (Finset.HasAntidiagonal.antidiagonal n)

private lemma qExpansion_isInt_pow {k : ℤ} {f : ModularForm 𝒮ℒ k}
    (hf : ∀ n, ∃ z : ℤ, (qExpansion 1 f).coeff n = (z : ℂ)) (m : ℕ) :
    ∀ n, ∃ z : ℤ, (qExpansion 1 (f.pow m)).coeff n = (z : ℂ) := by
  induction m with
  | zero =>
    intro n
    change ∃ z : ℤ, (qExpansion 1 (1 : ℍ → ℂ)).coeff n = (z : ℂ)
    rw [UpperHalfPlane.qExpansion_one]
    by_cases h0 : n = 0
    · exact ⟨1, by simp [h0]⟩
    · exact ⟨0, by simp [PowerSeries.coeff_one, h0]⟩
  | succ m ih =>
    intro n
    change ∃ z : ℤ, (qExpansion 1 ((f.pow m).mul f)).coeff n = (z : ℂ)
    exact qExpansion_isInt_mul ih hf n

private lemma E4_qExp_int : ∀ n, ∃ z : ℤ, (qExpansion 1 ModularForm.E₄).coeff n = (z : ℂ) := fun n ↦ by
  rw [EisensteinSeries.E_qExpansion_coeff (by norm_num : 3 ≤ 4) ⟨2, rfl⟩ n]
  by_cases h0 : n = 0
  · exact ⟨1, by simp [h0]⟩
  · refine ⟨240 * (σ 3 n : ℤ), ?_⟩
    simp only [h0, ↓reduceIte, show bernoulli 4 = -1 / 30 by decide +kernel]; push_cast; ring

private lemma E6_qExp_int : ∀ n, ∃ z : ℤ, (qExpansion 1 ModularForm.E₆).coeff n = (z : ℂ) := fun n ↦ by
  rw [EisensteinSeries.E_qExpansion_coeff (by norm_num : 3 ≤ 6) ⟨3, rfl⟩ n]
  by_cases h0 : n = 0
  · exact ⟨1, by simp [h0]⟩
  · refine ⟨-504 * (σ 5 n : ℤ), ?_⟩
    simp only [h0, ↓reduceIte, show bernoulli 6 = 1 / 42 by decide +kernel]; push_cast; ring

private lemma bernoulli_even_ne_zero {k : ℕ} (hk4 : 4 ≤ k) (hkev : Even k) : bernoulli k ≠ 0 := by
  rcases hkev with ⟨m, hm⟩
  have hk2m : 2 * m = k := by omega
  have hm_pos : 0 < m := by omega
  have hvsc := Bernoulli.vonStaudt_clausen m
  rw [Set.mem_range] at hvsc
  obtain ⟨M, hM⟩ := hvsc
  rw [hk2m] at hM
  intro h0
  rw [h0, zero_add] at hM
  set S : Finset ℕ := (Finset.range (k + 2)).filter fun q ↦ q.Prime ∧ (q - 1) ∣ k
  have h2_mem : 2 ∈ S := by rw [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, Nat.prime_two, by simp⟩
  set R : Finset ℕ := S.erase 2
  set D : ℕ := ∏ q ∈ R, q
  have hD_odd : ¬ (2 ∣ D) := by
    intro hd
    obtain ⟨q, hqR, h2q⟩ := Nat.prime_two.prime.dvd_finsetProd_iff id |>.mp hd
    have hq_prime := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hqR)).2.1
    have hq_ne : q ≠ 2 := Finset.ne_of_mem_erase hqR
    exact hq_ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq_prime).mp h2q).symm
  have hD_pos : 0 < D := Finset.prod_pos fun q hq ↦
    ((Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).2.1).pos
  have hsum_R : (∑ q ∈ R, (1 : ℚ) / q) * (D : ℚ) = ((∑ q ∈ R, D / q : ℕ) : ℚ) := by
    rw [Finset.sum_mul, Nat.cast_sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqd := Finset.dvd_prod_of_mem (fun x : ℕ ↦ x) hq
    have hqp := ((Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).2.1).pos
    have hmq : ((D / q : ℕ) : ℚ) * (q : ℚ) = (D : ℚ) := by exact_mod_cast Nat.div_mul_cancel hqd
    have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hqp.ne'
    field_simp [hq0]; linarith
  have hsplit : ∑ q ∈ S, (1 : ℚ) / q = 1 / 2 + ∑ q ∈ R, (1 : ℚ) / q :=
    (Finset.add_sum_erase S (fun q ↦ (1 : ℚ) / q) h2_mem).symm
  rw [hsplit] at hM
  have hmul := congr_arg (fun x : ℚ ↦ 2 * (D : ℚ) * x) hM
  have h2R : 2 * (D : ℚ) * ∑ q ∈ R, (1 : ℚ) / q = 2 * ((∑ q ∈ R, D / q : ℕ) : ℚ) := by
    calc 2 * (D : ℚ) * ∑ q ∈ R, (1 : ℚ) / q
        = 2 * ((∑ q ∈ R, (1 : ℚ) / q) * (D : ℚ)) := by ring
      _ = 2 * ((∑ q ∈ R, D / q : ℕ) : ℚ) := by rw [hsum_R]
  have heq_q : (D : ℚ) + 2 * ((∑ q ∈ R, D / q : ℕ) : ℚ) = 2 * (D : ℚ) * (M : ℚ) := by
    have : 2 * (D : ℚ) * ((1 : ℚ) / 2 + ∑ q ∈ R, (1 : ℚ) / q) = (D : ℚ) + 2 * ((∑ q ∈ R, D / q : ℕ) : ℚ) := by
      rw [mul_add, h2R]; ring
    linarith
  have heq_z : (D : ℤ) + 2 * ((∑ q ∈ R, D / q : ℕ) : ℤ) = 2 * (D : ℤ) * M := by
    have hq' : (((D : ℤ) + 2 * ((∑ q ∈ R, D / q : ℕ) : ℤ) : ℤ) : ℚ) = ((2 * (D : ℤ) * M : ℤ) : ℚ) := by
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]; linarith
    exact_mod_cast hq'
  have h2D : (2 : ℤ) ∣ (D : ℤ) := ⟨(D : ℤ) * M - ((∑ q ∈ R, D / q : ℕ) : ℤ), by linarith⟩
  exact hD_odd (by exact_mod_cast h2D)

theorem OMA.solution : type_of% @OMA.S_mo_463681.main := by
  constructor
  · intro k p hk4 hkev hp hkp hpdvd
    have hB_ne : bernoulli k ≠ 0 := bernoulli_even_ne_zero hk4 hkev
    have hB_den_nd : ¬ (p ∣ (bernoulli k).den) := by
      intro hd
      have hgcd : p ∣ Nat.gcd (bernoulli k).num.natAbs (bernoulli k).den :=
        Nat.dvd_gcd (Int.natCast_dvd_natCast.mp (by simpa [Int.natCast_natAbs] using Int.dvd_natAbs.mpr hpdvd)) hd
      rw [(bernoulli k).reduced] at hgcd
      exact hp.not_dvd_one hgcd
    have h2k_nd : ¬ (p ∣ 2 * k) := by
      intro hd
      rcases hp.dvd_mul.mp hd with h2 | hk
      · have := Nat.le_of_dvd (by norm_num) h2; omega
      · have := Nat.le_of_dvd (by omega) hk; omega
    refine ⟨hB_ne, hB_den_nd, h2k_nd, ?_⟩
    have h3 : 3 ≤ k := by omega
    -- Build U = E₄^a * E₆^b of weight k with integer q-expansion and constant term 1
    have hrep : ∃ a b : ℕ, 4 * a + 6 * b = k := by
      rcases hkev with ⟨t, ht⟩
      by_cases hte : Even t
      · rcases hte with ⟨a, ha⟩; exact ⟨a, 0, by omega⟩
      · rcases Nat.not_even_iff_odd.mp hte with ⟨u, hu⟩
        have : 1 ≤ u := by omega
        exact ⟨u - 1, 1, by omega⟩
    obtain ⟨a, b, hab⟩ := hrep
    have hw : a • (4 : ℤ) + b • (6 : ℤ) = (k : ℤ) := by
      simp only [nsmul_eq_mul]; exact_mod_cast (by omega : a * 4 + b * 6 = k)
    let U : ModularForm 𝒮ℒ (k : ℤ) :=
      ModularForm.mcast hw ((ModularForm.E₄.pow a).mul (ModularForm.E₆.pow b)) rfl
    have hU_int : ∀ n, ∃ z : ℤ, (qExpansion 1 U).coeff n = (z : ℂ) := by
      intro n
      change ∃ z : ℤ, (qExpansion 1 ((ModularForm.E₄.pow a).mul (ModularForm.E₆.pow b))).coeff n = (z : ℂ)
      exact qExpansion_isInt_mul (qExpansion_isInt_pow E4_qExp_int a) (qExpansion_isInt_pow E6_qExp_int b) n
    have hU0 : (qExpansion 1 U).coeff 0 = 1 := by
      change (qExpansion 1 ((ModularForm.E₄.pow a).mul (ModularForm.E₆.pow b))).coeff 0 = 1
      rw [ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
        ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
        ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      have hE4_0 : PowerSeries.constantCoeff (qExpansion 1 ModularForm.E₄) = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]
        rw [EisensteinSeries.E_qExpansion_coeff (by norm_num : 3 ≤ 4) ⟨2, rfl⟩ 0]; simp
      have hE6_0 : PowerSeries.constantCoeff (qExpansion 1 ModularForm.E₆) = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]
        rw [EisensteinSeries.E_qExpansion_coeff (by norm_num : 3 ≤ 6) ⟨3, rfl⟩ 0]; simp
      simp [hE4_0, hE6_0]
    let α : ℚ := -bernoulli k / (2 * (k : ℚ))
    let G : ModularForm 𝒮ℒ (k : ℤ) := (α : ℂ) • ModularForm.E h3
    let f0 : ModularForm 𝒮ℒ (k : ℤ) := G - (α : ℂ) • U
    have hG_an := ModularFormClass.analyticAt_cuspFunction_zero G one_pos one_mem_strictPeriods_SL
    have hU_an := ModularFormClass.analyticAt_cuspFunction_zero U one_pos one_mem_strictPeriods_SL
    have hE_an := ModularFormClass.analyticAt_cuspFunction_zero (ModularForm.E h3) one_pos one_mem_strictPeriods_SL
    have haU_an := ModularFormClass.analyticAt_cuspFunction_zero ((α : ℂ) • U) one_pos one_mem_strictPeriods_SL
    have hf0_q : ∀ n : ℕ, (qExpansion 1 f0).coeff n =
        (α : ℂ) * (qExpansion 1 (ModularForm.E h3)).coeff n - (α : ℂ) * (qExpansion 1 U).coeff n := by
      intro n
      have hsub : qExpansion 1 f0 = qExpansion 1 G - qExpansion 1 ((α : ℂ) • U) := by
        change qExpansion 1 ((G : ℍ → ℂ) - (((α : ℂ) • U : ModularForm 𝒮ℒ (k : ℤ)) : ℍ → ℂ)) = _
        exact UpperHalfPlane.qExpansion_sub hG_an haU_an
      have hGs : qExpansion 1 G = (α : ℂ) • qExpansion 1 (ModularForm.E h3) :=
        UpperHalfPlane.qExpansion_smul hE_an (α : ℂ)
      have hUs : qExpansion 1 ((α : ℂ) • U) = (α : ℂ) • qExpansion 1 U :=
        UpperHalfPlane.qExpansion_smul hU_an (α : ℂ)
      rw [hsub, hGs, hUs]; simp [smul_eq_mul]
    have hG_coeff : ∀ n : ℕ, (qExpansion 1 G).coeff n =
        if n = 0 then (α : ℂ) else (σ (k - 1) n : ℂ) := by
      intro n
      have hGs : qExpansion 1 G = (α : ℂ) • qExpansion 1 (ModularForm.E h3) :=
        UpperHalfPlane.qExpansion_smul hE_an (α : ℂ)
      rw [hGs]
      simp only [map_smul, smul_eq_mul, EisensteinSeries.E_qExpansion_coeff h3 hkev n]
      by_cases h0 : n = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hB0 : (bernoulli k : ℂ) ≠ 0 := by exact_mod_cast hB_ne
        unfold α; push_cast; field_simp [hk0, hB0]
    have hf0_coeff : ∀ n : ℕ, (qExpansion 1 f0).coeff n =
        (if n = 0 then (α : ℂ) else (σ (k - 1) n : ℂ)) - (α : ℂ) * (qExpansion 1 U).coeff n := by
      intro n
      rw [hf0_q n]
      congr 1
      have hGs : qExpansion 1 G = (α : ℂ) • qExpansion 1 (ModularForm.E h3) :=
        UpperHalfPlane.qExpansion_smul hE_an (α : ℂ)
      rw [← hG_coeff n, hGs]; simp [smul_eq_mul]
    have hf0_0 : (qExpansion 1 f0).coeff 0 = 0 := by
      rw [hf0_coeff 0, hU0]; simp
    obtain ⟨U1, hU1⟩ := hU_int 1
    set N : ℤ := -(bernoulli k).num
    set D : ℤ := 2 * (k : ℤ) * ((bernoulli k).den : ℤ)
    have hD_ne : D ≠ 0 := by
      have : 0 < (bernoulli k).den := (bernoulli k).pos
      positivity
    have hD_nd : ¬ ((p : ℤ) ∣ D) := by
      intro hd
      have hnat : p ∣ 2 * k * (bernoulli k).den := by
        have : (p : ℤ) ∣ ((2 * k * (bernoulli k).den : ℕ) : ℤ) := by simpa [D] using hd
        exact_mod_cast this
      rcases hp.dvd_mul.mp hnat with h2k | hbd
      · exact h2k_nd h2k
      · exact hB_den_nd hbd
    have hN_dvd : (p : ℤ) ∣ N := dvd_neg.mpr hpdvd
    have hα_eq : α = (N : ℚ) / (D : ℚ) := by
      unfold α N D
      have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hd0 : ((bernoulli k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (bernoulli k).den_nz
      conv_lhs => rw [← Rat.num_div_den (bernoulli k)]
      push_cast; field_simp [hk0, hd0]
    set D1 : ℤ := D - N * U1
    have hD1_nd : ¬ ((p : ℤ) ∣ D1) := by
      intro hd
      have : (p : ℤ) ∣ D := by
        have h : D = D1 + N * U1 := by unfold D1; ring
        rw [h]; exact dvd_add hd (dvd_mul_of_dvd_left hN_dvd U1)
      exact hD_nd this
    have hD1_ne : D1 ≠ 0 := fun h0 ↦ hD1_nd (h0 ▸ dvd_zero _)
    have hσ1 : (σ (k - 1) 1 : ℕ) = 1 := by simp
    have hc1_eq : (qExpansion 1 f0).coeff 1 = (((D1 : ℚ) / (D : ℚ)) : ℂ) := by
      rw [hf0_coeff 1, hU1, hσ1]
      simp only [one_ne_zero, ↓reduceIte, hα_eq]
      unfold D1; push_cast
      have hDc : (D : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hD_ne
      field_simp [hDc]
    let c1 : ℚ := (D1 : ℚ) / (D : ℚ)
    have hc1_ne : c1 ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hD1_ne) (Int.cast_ne_zero.mpr hD_ne)
    let fc : CuspForm 𝒮ℒ (k : ℤ) := ModularForm.toCuspForm f0 hf0_0
    let f : CuspForm 𝒮ℒ (k : ℤ) := ((c1⁻¹ : ℚ) : ℂ) • fc
    have hfc_an := ModularFormClass.analyticAt_cuspFunction_zero fc one_pos one_mem_strictPeriods_SL
    have hf_q : qExpansion 1 f = ((c1⁻¹ : ℚ) : ℂ) • qExpansion 1 f0 := by
      change qExpansion 1 (((c1⁻¹ : ℚ) : ℂ) • (fc : ℍ → ℂ)) = _
      exact UpperHalfPlane.qExpansion_smul hfc_an ((c1⁻¹ : ℚ) : ℂ)
    refine ⟨f, ?_, ?_, ?_⟩
    · rw [hf_q]; simp [hf0_0, smul_eq_mul]
    · rw [hf_q]; simp only [map_smul, smul_eq_mul, hc1_eq]
      have : (c1 : ℂ) ≠ 0 := by exact_mod_cast hc1_ne
      have hc1' : (((D1 : ℚ) : ℂ) / ((D : ℚ) : ℂ)) = (c1 : ℂ) := by unfold c1; push_cast; rfl
      rw [hc1', Rat.cast_inv]
      exact inv_mul_cancel₀ this
    · intro n hn1
      obtain ⟨Un, hUn⟩ := hU_int n
      set num_n : ℤ := D * ((σ (k - 1) n : ℕ) : ℤ) - N * Un
      refine ⟨(num_n : ℚ) / (D1 : ℚ), ?_, ?_⟩
      · rw [hf_q]; simp only [map_smul, smul_eq_mul, hf0_coeff n, hUn, show n ≠ 0 by omega, ↓reduceIte, hα_eq]
        unfold c1 num_n
        have hDc : (D : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hD_ne
        have hD1c : (D1 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hD1_ne
        push_cast; field_simp [hDc, hD1c]
      · refine modPEq_of_rat_eq_div hp hD1_ne hD1_nd rfl ?_
        have hNz : (N : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd N p).mpr hN_dvd
        unfold num_n D1; push_cast; rw [hNz]; ring
  · have h691 : Nat.Prime 691 := by norm_num
    have hB12 : bernoulli 12 = -691 / 2730 := by decide +kernel
    have hid : ∀ z : UpperHalfPlane,
        (691 : ℂ) * ModularForm.E (by norm_num : 3 ≤ 12) z - (691 : ℂ) * ModularForm.E₄ z ^ 3 =
          (-432000 : ℂ) * CuspForm.discriminant z := by
      let E12 : ModularForm 𝒮ℒ 12 := ModularForm.E (by norm_num : 3 ≤ 12)
      let E4c : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by norm_num) (ModularForm.E₄.pow 3) rfl
      let Δm : ModularForm 𝒮ℒ 12 := ModularFormClass.modularForm CuspForm.discriminant
      let diff : ModularForm 𝒮ℒ 12 := (691 : ℂ) • E12 - (691 : ℂ) • E4c - (-432000 : ℂ) • Δm
      have hdiff_q : ∀ n : ℕ, (qExpansion 1 diff).coeff n =
          (691 : ℂ) * (qExpansion 1 E12).coeff n - (691 : ℂ) * (qExpansion 1 E4c).coeff n -
            (-432000 : ℂ) * (qExpansion 1 Δm).coeff n := by
        intro n
        have h1 := ModularFormClass.analyticAt_cuspFunction_zero E12 one_pos one_mem_strictPeriods_SL
        have h2 := ModularFormClass.analyticAt_cuspFunction_zero E4c one_pos one_mem_strictPeriods_SL
        have h3 := ModularFormClass.analyticAt_cuspFunction_zero Δm one_pos one_mem_strictPeriods_SL
        have h1s := ModularFormClass.analyticAt_cuspFunction_zero ((691 : ℂ) • E12) one_pos one_mem_strictPeriods_SL
        have h2s := ModularFormClass.analyticAt_cuspFunction_zero ((691 : ℂ) • E4c) one_pos one_mem_strictPeriods_SL
        have h3s := ModularFormClass.analyticAt_cuspFunction_zero ((-432000 : ℂ) • Δm) one_pos one_mem_strictPeriods_SL
        have h12 := ModularFormClass.analyticAt_cuspFunction_zero ((691 : ℂ) • E12 - (691 : ℂ) • E4c) one_pos one_mem_strictPeriods_SL
        have heq1 : qExpansion 1 diff =
            qExpansion 1 ((691 : ℂ) • E12 - (691 : ℂ) • E4c) - qExpansion 1 ((-432000 : ℂ) • Δm) :=
          UpperHalfPlane.qExpansion_sub h12 h3s
        have heq2 : qExpansion 1 ((691 : ℂ) • E12 - (691 : ℂ) • E4c) =
            qExpansion 1 ((691 : ℂ) • E12) - qExpansion 1 ((691 : ℂ) • E4c) :=
          UpperHalfPlane.qExpansion_sub h1s h2s
        rw [heq1, heq2, UpperHalfPlane.qExpansion_smul h1, UpperHalfPlane.qExpansion_smul h2,
          UpperHalfPlane.qExpansion_smul h3]
        simp [smul_eq_mul]
      have hE4c_q : qExpansion 1 E4c = qExpansion 1 ModularForm.E₄ ^ 3 := by
        change qExpansion 1 (ModularForm.E₄.pow 3) = _
        exact ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL ModularForm.E₄ 3
      have hE4_0 : (qExpansion 1 ModularForm.E₄).coeff 0 = 1 := by
        rw [EisensteinSeries.E_qExpansion_coeff (by norm_num : 3 ≤ 4) ⟨2, rfl⟩ 0]; simp
      have hE4_1 : (qExpansion 1 ModularForm.E₄).coeff 1 = 240 := by
        rw [EisensteinSeries.E_qExpansion_coeff (by norm_num : 3 ≤ 4) ⟨2, rfl⟩ 1]
        simp [show bernoulli 4 = -1 / 30 by decide +kernel]; norm_num
      have hE4c_0 : (qExpansion 1 E4c).coeff 0 = 1 := by
        rw [hE4c_q, PowerSeries.coeff_zero_eq_constantCoeff]
        have : PowerSeries.constantCoeff (qExpansion 1 ModularForm.E₄) = 1 := (PowerSeries.coeff_zero_eq_constantCoeff_apply (qExpansion 1 ModularForm.E₄)).symm.trans hE4_0
        simp [this]
      have hE4c_1 : (qExpansion 1 E4c).coeff 1 = 720 := by
        rw [hE4c_q, show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_succ, pow_one,
          PowerSeries.coeff_mul]
        simp [Finset.HasAntidiagonal.antidiagonal, PowerSeries.coeff_mul, hE4_0, hE4_1]
        norm_num
      have hE12_0 : (qExpansion 1 E12).coeff 0 = 1 := by
        rw [EisensteinSeries.E_qExpansion_coeff (by norm_num : 3 ≤ 12) ⟨6, rfl⟩ 0]; simp
      have hE12_1 : (qExpansion 1 E12).coeff 1 = 65520 / 691 := by
        rw [EisensteinSeries.E_qExpansion_coeff (by norm_num : 3 ≤ 12) ⟨6, rfl⟩ 1]
        simp [hB12]; norm_num
      have hΔ_0 : (qExpansion 1 Δm).coeff 0 = 0 :=
        PowerSeries.coeff_of_lt_order 0 (by rw [show (qExpansion 1 Δm).order = 1 from ModularForm.discriminant_qExpansion_order]; norm_num)
      have hΔ_1 : (qExpansion 1 Δm).coeff 1 = 1 := ModularForm.discriminant_qExpansion_coeff_one
      have hdiff0 : (qExpansion 1 diff).coeff 0 = 0 := by rw [hdiff_q 0, hE12_0, hE4c_0, hΔ_0]; norm_num
      have hdiff1 : (qExpansion 1 diff).coeff 1 = 0 := by rw [hdiff_q 1, hE12_1, hE4c_1, hΔ_1]; norm_num
      have hdiff_zero : diff = 0 := by
        refine ModularForm.sturm_bound_levelOne_nat (k := 12) ?_
        by_contra hle; push Not at hle
        have hne : (qExpansion 1 diff).order ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
        have hord_le : (qExpansion 1 diff).order.toNat ≤ 1 := by
          have : ((qExpansion 1 diff).order.toNat : ℕ∞) ≤ 1 := by
            rw [ENat.natCast_toNat hne]; simpa using hle
          exact_mod_cast this
        have hcnz : (qExpansion 1 diff).coeff (qExpansion 1 diff).order.toNat ≠ 0 :=
          PowerSeries.coeff_order (mt PowerSeries.order_eq_top.mpr hne)
        interval_cases h : (qExpansion 1 diff).order.toNat
        · exact hcnz hdiff0
        · exact hcnz hdiff1
      intro z
      have hz := congr_fun (congr_arg DFunLike.coe hdiff_zero) z
      change (691 : ℂ) * E12 z - (691 : ℂ) * E4c z - (-432000 : ℂ) * Δm z = 0 at hz
      have hE4cz : E4c z = ModularForm.E₄ z ^ 3 := by
        change (((1 * ModularForm.E₄ z) * ModularForm.E₄ z) * ModularForm.E₄ z) = _; ring
      rw [hE4cz] at hz
      exact sub_eq_zero.mp hz
    have hΔ_0 : (qExpansion 1 CuspForm.discriminant).coeff 0 = 0 :=
      PowerSeries.coeff_of_lt_order 0 (by rw [show (qExpansion 1 (CuspForm.discriminant : ℍ → ℂ)).order = 1 from ModularForm.discriminant_qExpansion_order]; norm_num)
    have hΔ_1 : (qExpansion 1 CuspForm.discriminant).coeff 1 = 1 :=
      ModularForm.discriminant_qExpansion_coeff_one
    refine ⟨h691, by norm_num, hB12, hid, hΔ_0, hΔ_1, ?_⟩
    let E12 : ModularForm 𝒮ℒ 12 := ModularForm.E (by norm_num : 3 ≤ 12)
    let E4c : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by norm_num) (ModularForm.E₄.pow 3) rfl
    have hE4c_int : ∀ n, ∃ z : ℤ, (qExpansion 1 E4c).coeff n = (z : ℂ) := by
      intro n
      change ∃ z : ℤ, (qExpansion 1 (ModularForm.E₄.pow 3)).coeff n = (z : ℂ)
      exact qExpansion_isInt_pow E4_qExp_int 3 n
    have hq_id : ∀ n : ℕ, (691 : ℂ) * (qExpansion 1 E12).coeff n - (691 : ℂ) * (qExpansion 1 E4c).coeff n =
        (-432000 : ℂ) * (qExpansion 1 CuspForm.discriminant).coeff n := by
      intro n
      have h1 := ModularFormClass.analyticAt_cuspFunction_zero E12 one_pos one_mem_strictPeriods_SL
      have h2 := ModularFormClass.analyticAt_cuspFunction_zero E4c one_pos one_mem_strictPeriods_SL
      have h3 := ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
      have h1s := ModularFormClass.analyticAt_cuspFunction_zero ((691 : ℂ) • E12) one_pos one_mem_strictPeriods_SL
      have h2s := ModularFormClass.analyticAt_cuspFunction_zero ((691 : ℂ) • E4c) one_pos one_mem_strictPeriods_SL
      have hfun : ((691 : ℂ) • E12 - (691 : ℂ) • E4c : ℍ → ℂ) = (-432000 : ℂ) • (CuspForm.discriminant : ℍ → ℂ) := by
        ext z
        have hE4cz : E4c z = ModularForm.E₄ z ^ 3 := by
          change (((1 * ModularForm.E₄ z) * ModularForm.E₄ z) * ModularForm.E₄ z) = _; ring
        simpa [hE4cz, smul_eq_mul] using hid z
      have hqeq : qExpansion 1 ((691 : ℂ) • E12 - (691 : ℂ) • E4c : ℍ → ℂ) =
          qExpansion 1 ((-432000 : ℂ) • (CuspForm.discriminant : ℍ → ℂ)) := congr_arg _ hfun
      have hqsub' : qExpansion 1 ((691 : ℂ) • (E12 : ℍ → ℂ) - (691 : ℂ) • (E4c : ℍ → ℂ)) =
          qExpansion 1 ((691 : ℂ) • (E12 : ℍ → ℂ)) - qExpansion 1 ((691 : ℂ) • (E4c : ℍ → ℂ)) :=
        UpperHalfPlane.qExpansion_sub h1s h2s
      rw [hqsub', UpperHalfPlane.qExpansion_smul h1,
        UpperHalfPlane.qExpansion_smul h2, UpperHalfPlane.qExpansion_smul h3] at hqeq
      have := congr_arg (PowerSeries.coeff n) hqeq
      simpa [smul_eq_mul] using this
    intro n hn1
    obtain ⟨Un, hUn⟩ := hE4c_int n
    set Nn : ℤ := 65520 * ((σ 11 n : ℕ) : ℤ) - 691 * Un
    refine ⟨(Nn : ℚ) / (-432000 : ℚ), ?_, ?_⟩
    · have hq := hq_id n
      have hE12n : (qExpansion 1 E12).coeff n = (65520 / 691 : ℂ) * (σ 11 n : ℂ) := by
        rw [EisensteinSeries.E_qExpansion_coeff (by norm_num : 3 ≤ 12) ⟨6, rfl⟩ n]
        simp only [show n ≠ 0 by omega, ↓reduceIte, hB12]; push_cast; ring
      rw [hE12n, hUn] at hq
      unfold Nn; push_cast
      have : (-432000 : ℂ) ≠ 0 := by norm_num
      field_simp [this]; linear_combination hq
    · refine modPEq_of_rat_eq_div h691 (by norm_num : (-432000 : ℤ) ≠ 0) (by norm_num : ¬ ((691 : ℤ) ∣ -432000)) rfl ?_
      unfold Nn; push_cast
      have h1 : (691 : ZMod 691) = 0 := by decide
      have h2 : (65520 : ZMod 691) = (-432000 : ZMod 691) := by decide
      rw [h1, h2]; ring
