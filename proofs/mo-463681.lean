import OMAStatements.S_mo_463681
import Mathlib

open scoped ModularForm MatrixGroups ArithmeticFunction.sigma
open UpperHalfPlane ModularForm EisensteinSeries

namespace OMA_H_S

lemma pint (p : ℕ) [Fact p.Prime] (A M s : ℤ) (hM : (M : ZMod p) ≠ 0)
    (h : (A : ZMod p) = M * s) : OMA.S_mo_463681.modPEq p ((A : ℚ) / M) s := by
  have hM0 : M ≠ 0 := by rintro rfl; simp at hM
  set q : ℚ := (A : ℚ) / M with hq
  have hd : (q.den : ℤ) ∣ M := by
    rw [hq, ← Rat.divInt_eq_div]; exact Rat.den_dvd A M
  have hden : ¬ p ∣ q.den := by
    intro hp
    apply hM
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (Int.natCast_dvd_natCast.2 hp).trans hd
  refine ⟨hden, ?_⟩
  have e : q.num * M = A * q.den := by
    have : (q.num : ℚ) / q.den = (A : ℚ) / M := by rw [Rat.num_div_den]
    rw [div_eq_div_iff (by exact_mod_cast q.den_nz) (by exact_mod_cast hM0)] at this
    exact_mod_cast this
  have e' := congrArg (fun x : ℤ => (x : ZMod p)) e
  push_cast at e'
  apply mul_right_cancel₀ hM
  rw [e', h]; ring

lemma bern : bernoulli' 6 = 1/42 ∧ bernoulli' 12 = -691/2730 := by
  have o : ∀ n, Odd n → 1 < n → bernoulli' n = 0 := fun n h h' => bernoulli'_eq_zero_of_odd h h'
  have h3 := o 3 (by decide) (by norm_num)
  have h5 := o 5 (by decide) (by norm_num)
  have h7 := o 7 (by decide) (by norm_num)
  have h9 := o 9 (by decide) (by norm_num)
  have h11 := o 11 (by decide) (by norm_num)
  have c : ∀ a b c : ℕ, Nat.choose a b = c → ((Nat.choose a b : ℕ) : ℚ) = c := fun a b c h => by rw [h]
  have h6 : bernoulli' 6 = 1/42 := by
    rw [bernoulli'_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli'_zero, bernoulli'_one, bernoulli'_two, h3, bernoulli'_four, h5]
    rw [c 6 0 1 (by decide), c 6 1 6 (by decide), c 6 2 15 (by decide), c 6 4 15 (by decide)]
    norm_num
  have h8 : bernoulli' 8 = -1/30 := by
    rw [bernoulli'_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli'_zero, bernoulli'_one, bernoulli'_two, h3, bernoulli'_four, h5, h6, h7]
    rw [c 8 0 1 (by decide), c 8 1 8 (by decide), c 8 2 28 (by decide), c 8 4 70 (by decide), c 8 6 28 (by decide)]
    norm_num
  have h10 : bernoulli' 10 = 5/66 := by
    rw [bernoulli'_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli'_zero, bernoulli'_one, bernoulli'_two, h3, bernoulli'_four, h5, h6, h7, h8, h9]
    rw [c 10 0 1 (by decide), c 10 1 10 (by decide), c 10 2 45 (by decide), c 10 4 210 (by decide), c 10 6 210 (by decide), c 10 8 45 (by decide)]
    norm_num
  refine ⟨h6, ?_⟩
  rw [bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli'_zero, bernoulli'_one, bernoulli'_two, h3, bernoulli'_four, h5, h6, h7, h8, h9, h10, h11]
  rw [c 12 0 1 (by decide), c 12 1 12 (by decide), c 12 2 66 (by decide), c 12 4 495 (by decide), c 12 6 924 (by decide), c 12 8 495 (by decide), c 12 10 66 (by decide)]
  norm_num

lemma base (k : ℕ) (hk : 4 ≤ k) (he : Even k) :
    ∃ g : ModularForm 𝒮ℒ (k : ℤ), ∃ P : PowerSeries ℤ,
      qExpansion 1 g = P.map (Int.castRingHom ℂ) ∧ PowerSeries.coeff 0 P = 1 := by
  have E4 : ∃ P : PowerSeries ℤ, qExpansion 1 E₄ = P.map (Int.castRingHom ℂ) ∧
      PowerSeries.coeff 0 P = 1 := by
    refine ⟨PowerSeries.mk fun m => if m = 0 then 1 else 240 * (σ 3 m : ℤ), ?_, by simp⟩
    ext m
    rw [E_qExpansion_coeff (by norm_num) (by decide)]
    have : bernoulli 4 = -1/30 := by
      rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]
    rw [this]
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    split_ifs <;> push_cast <;> norm_num
  have E6 : ∃ P : PowerSeries ℤ, qExpansion 1 E₆ = P.map (Int.castRingHom ℂ) ∧
      PowerSeries.coeff 0 P = 1 := by
    refine ⟨PowerSeries.mk fun m => if m = 0 then 1 else -504 * (σ 5 m : ℤ), ?_, by simp⟩
    ext m
    rw [E_qExpansion_coeff (by norm_num) (by decide)]
    have : bernoulli 6 = 1/42 := by
      rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num)]
      exact bern.1
    rw [this]
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    split_ifs <;> push_cast <;> norm_num
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    obtain ⟨r, hr⟩ := he
    rcases (show k = 4 ∨ k = 6 ∨ 8 ≤ k by omega) with rfl | rfl | h8
    · exact ⟨E₄, E4⟩
    · exact ⟨E₆, E6⟩
    · obtain ⟨g, P, hg, h0⟩ := ih (k - 4) (by omega) (by omega) ⟨r - 2, by omega⟩
      obtain ⟨Q, hQ, hQ0⟩ := E4
      have hw : ((k - 4 : ℕ) : ℤ) + 4 = (k : ℤ) := by omega
      refine ⟨ModularForm.mcast hw (g.mul E₄), P * Q, ?_, ?_⟩
      · rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
          hg, hQ, map_mul]
      · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0 hQ0 ⊢
        rw [map_mul, h0, hQ0, mul_one]

lemma cusp {k : ℤ} (F : ModularForm 𝒮ℒ k) (h : (qExpansion 1 F).coeff 0 = 0) :
    ∃ f : CuspForm 𝒮ℒ k, ⇑f = ⇑F := by
  have : ModularForm.IsCuspForm F := by
    rw [ModularForm.isCuspForm_iff_coeffZero_eq_zero]; exact h
  obtain ⟨y, hy⟩ := this
  exact ⟨y, by rw [← hy]; rfl⟩

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_463681.main := by
  constructor
  · intro k p hk he hp hkp hdvd
    haveI : Fact p.Prime := ⟨hp⟩
    have hB : bernoulli k ≠ 0 := by
      obtain ⟨r, hr⟩ := he
      intro h0
      have h1 := riemannZeta_two_mul_nat (k := r) (by omega)
      rw [show 2 * r = k by omega, h0] at h1
      simp at h1
      refine riemannZeta_ne_zero_of_one_lt_re ?_ h1
      simp
      have : (2:ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
      linarith
    have hD : ¬ p ∣ (bernoulli k).den := by
      intro h
      have := Nat.dvd_gcd (Int.natCast_dvd.1 hdvd) h
      rw [(bernoulli k).reduced] at this
      exact hp.one_lt.ne' (Nat.dvd_one.1 this)
    have h2k : ¬ p ∣ 2 * k := by
      intro h
      rcases hp.dvd_mul.1 h with h | h
      · have := Nat.le_of_dvd (by norm_num) h; omega
      · have := Nat.le_of_dvd (by omega) h; omega
    refine ⟨hB, hD, h2k, ?_⟩
    obtain ⟨g, P, hg, h0⟩ := OMA_H_S.base k hk he
    have h3 : 3 ≤ k := by omega
    set N := (bernoulli k).num with hN
    set D := (bernoulli k).den with hDd
    set c : ℕ → ℤ := fun n => PowerSeries.coeff n P with hc
    set M : ℤ := 2 * k * D + N * c 1 with hMd
    have hNz : (N : ZMod p) = 0 := by rwa [ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hMz : (M : ZMod p) = ((2 * k : ℕ) : ZMod p) * (D : ZMod p) := by
      rw [hMd]; push_cast; rw [hNz]; ring
    have hMne : (M : ZMod p) ≠ 0 := by
      rw [hMz]
      apply mul_ne_zero
      · rwa [Ne, ZMod.natCast_eq_zero_iff]
      · rwa [Ne, ZMod.natCast_eq_zero_iff]
    have hM0 : (M : ℂ) ≠ 0 := by
      have : M ≠ 0 := by intro h; rw [h] at hMne; simp at hMne
      exact_mod_cast this
    have hBc : (bernoulli k : ℂ) = (N:ℂ) / (D:ℂ) := by
      rw [hN, hDd]; exact_mod_cast (Rat.num_div_den (bernoulli k)).symm
    have hN0 : (N : ℂ) ≠ 0 := by
      have : N ≠ 0 := Rat.num_ne_zero.2 hB
      exact_mod_cast this
    have hD0 : (D : ℂ) ≠ 0 := by exact_mod_cast (bernoulli k).den_nz
    set a : ℂ := -(N:ℂ) / M with ha
    have key : ∀ n, (qExpansion 1 ⇑(a • (E h3 - g))).coeff n =
        a * ((if n = 0 then 1 else -(2 * k / bernoulli k : ℂ) * (σ (k - 1) n)) - (c n : ℂ)) := by
      intro n
      have e : qExpansion 1 (E h3 - g) = qExpansion 1 (E h3) - qExpansion 1 g :=
        ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL (E h3) g
      rw [ModularForm.IsGLPos.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
        show ⇑(E h3 - g) = ⇑(E h3) - ⇑g from rfl, e, map_smul, map_sub,
        E_qExpansion_coeff h3 he, hg, PowerSeries.coeff_map]
      simp [hc]
    have hc0 : c 0 = 1 := h0
    obtain ⟨f, hf⟩ := OMA_H_S.cusp (a • (E h3 - g)) (by rw [key]; simp [hc0])
    have hco : ∀ n, 1 ≤ n → (qExpansion 1 f).coeff n =
        (((2 * k * D * (σ (k - 1) n : ℤ) + N * c n : ℤ) : ℚ) / (M:ℚ) : ℚ) := by
      intro n hn
      rw [hf, key, if_neg (by omega), ha, hBc]
      push_cast
      field_simp
      ring
    refine ⟨f, by rw [hf, key]; simp [hc0], ?_, ?_⟩
    · rw [hco 1 le_rfl]
      have : (2 * k * D * (σ (k - 1) 1 : ℤ) + N * c 1 : ℤ) = M := by simp [hMd]
      rw [this]
      push_cast
      exact div_self hM0
    · intro n hn
      refine ⟨_, hco n hn, OMA_H_S.pint p _ M _ hMne ?_⟩
      rw [hMz]; push_cast; rw [hNz]; ring
  · have h691 : Nat.Prime 691 := by norm_num
    haveI : Fact (Nat.Prime 691) := ⟨h691⟩
    have hB : bernoulli 12 = -691 / 2730 := by
      rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num)]
      exact OMA_H_S.bern.2
    obtain ⟨g, P, hg, hc0, hgE⟩ : ∃ g : ModularForm 𝒮ℒ 12, ∃ P : PowerSeries ℤ,
        qExpansion 1 g = P.map (Int.castRingHom ℂ) ∧ PowerSeries.coeff 0 P = 1 ∧
        (∀ z, g z = E₄ z ^ 3 ∧ PowerSeries.coeff 1 P = 720) := by
      set Q : PowerSeries ℤ := PowerSeries.mk fun m => if m = 0 then 1 else 240 * (σ 3 m : ℤ) with hQd
      have hQ : qExpansion 1 E₄ = Q.map (Int.castRingHom ℂ) := by
        ext m
        rw [E_qExpansion_coeff (by norm_num) (by decide)]
        have : bernoulli 4 = -1/30 := by
          rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]
        rw [this]
        simp only [hQd, PowerSeries.coeff_map, PowerSeries.coeff_mk]
        split_ifs <;> push_cast <;> norm_num
      refine ⟨ModularForm.mcast (by norm_num) (E₄.pow 3), Q ^ 3, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
      · rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
          hQ, map_pow]
      · simp [hQd]
      · show (⇑(E₄.pow 3)) z = _
        rw [ModularForm.coe_pow]; rfl
      · rw [PowerSeries.coeff_one_pow]
        simp [hQd, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have h3 : 3 ≤ 12 := by norm_num
    set F : ModularForm 𝒮ℒ 12 := (691:ℂ) • (E h3 - g) with hF
    have key : ∀ n, (qExpansion 1 F).coeff n =
        691 * ((if n = 0 then 1 else (65520/691 : ℂ) * (σ 11 n)) - ((PowerSeries.coeff n P : ℤ) : ℂ)) := by
      intro n
      have e : qExpansion 1 (E h3 - g) = qExpansion 1 (E h3) - qExpansion 1 g :=
        ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL (E h3) g
      rw [hF, ModularForm.IsGLPos.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
        show ⇑(E h3 - g) = ⇑(E h3) - ⇑g from rfl, e, map_smul, map_sub,
        E_qExpansion_coeff h3 (by decide), hg, PowerSeries.coeff_map, hB]
      norm_num
    obtain ⟨f, hf⟩ := OMA_H_S.cusp F (by rw [key, hc0]; simp)
    obtain ⟨x, hx⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve f
    have hfx : qExpansion 1 f = x • qExpansion 1 CuspForm.discriminant := by
      rw [← hx, ModularForm.IsGLPos.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]
    have hΔ1 : (qExpansion 1 CuspForm.discriminant).coeff 1 = 1 := discriminant_qExpansion_coeff_one
    have hx1 : x = -432000 := by
      have := congrArg (PowerSeries.coeff 1) hfx
      rw [hf, key, map_smul, hΔ1, if_neg one_ne_zero, (hgE UpperHalfPlane.I).2] at this
      simp at this
      rw [← this]; norm_num
    have hΔ0 : (qExpansion 1 CuspForm.discriminant).coeff 0 = 0 := by
      have := discriminant_qExpansion_order
      exact PowerSeries.coeff_of_lt_order 0 (by rw [show (qExpansion 1 CuspForm.discriminant) = qExpansion 1 ModularForm.discriminant from rfl, this]; norm_num)
    refine ⟨h691, by norm_num, hB, ?_, hΔ0, hΔ1, ?_⟩
    · intro z
      have := congrArg (fun φ : CuspForm 𝒮ℒ 12 => φ z) hx
      simp only [CuspForm.IsGLPos.smul_apply, smul_eq_mul] at this
      rw [hf, hx1] at this
      rw [this, hF]
      simp [(hgE z).1, mul_sub]
    · intro n hn
      refine ⟨((691 * PowerSeries.coeff n P - 65520 * (σ 11 n : ℤ) : ℤ) : ℚ) / ((432000:ℤ):ℚ), ?_,
        OMA_H_S.pint 691 _ 432000 _ (show ((432000 : ℤ) : ZMod 691) ≠ 0 from ?_) ?_⟩
      · have := congrArg (PowerSeries.coeff n) hfx
        rw [hf, key, map_smul, if_neg (by omega), hx1, smul_eq_mul] at this
        push_cast
        linear_combination (1/432000 : ℂ) * this
      · intro h
        have h' : ((432000 : ℕ) : ZMod 691) = 0 := by exact_mod_cast h
        rw [ZMod.natCast_eq_zero_iff] at h'
        omega
      · have a : (691 : ZMod 691) = 0 := rfl
        have b : (-65520 : ZMod 691) = 432000 := by
          have h : ((497520 : ℕ) : ZMod 691) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (by norm_num)
          push_cast at h
          linear_combination (-1 : ZMod 691) * h
        push_cast
        rw [a, ← b]; ring
