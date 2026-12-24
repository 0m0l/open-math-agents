import OMAStatements.S_mo_414216
import Mathlib

namespace Mo414216Proof

private lemma norm_eq_sum_sq (z : GaussianInt) : Zsqrtd.norm z = z.re ^ 2 + z.im ^ 2 := by
  rw [Zsqrtd.norm_def]
  ring

private lemma norm_nonneg (z : GaussianInt) : 0 ≤ Zsqrtd.norm z := by
  rw [norm_eq_sum_sq]
  positivity

private lemma isUnit_of_norm_eq_one {z : GaussianInt} (h : Zsqrtd.norm z = 1) : IsUnit z := by
  have hm : z * star z = 1 := by
    rw [← Zsqrtd.norm_eq_mul_conj, h]
    rfl
  exact ⟨⟨z, star z, hm, by rw [mul_comm]; exact hm⟩, rfl⟩

private lemma norm_eq_one_of_isUnit {z : GaussianInt} (h : IsUnit z) : Zsqrtd.norm z = 1 := by
  obtain ⟨u, rfl⟩ := h
  have h1 : Zsqrtd.norm (u : GaussianInt) * Zsqrtd.norm (↑u⁻¹ : GaussianInt) = 1 := by
    rw [← Zsqrtd.norm_mul, Units.mul_inv]
    simp
  have h2 := norm_nonneg (u : GaussianInt)
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h1 with ⟨ha, _⟩ | ⟨ha, _⟩ <;> omega

private lemma int_not_dvd_of_coprime_re_im {u : GaussianInt} (hre : u.re = 1) (p : ℕ) (hp : p.Prime) :
    ¬ ((p : GaussianInt) ∣ u) := by
  rintro ⟨q, hq⟩
  have h1 := congrArg Zsqrtd.re hq
  simp only [Zsqrtd.re_mul, hre] at h1
  have hp_re : (p : GaussianInt).re = p := by simp
  have hp_im : (p : GaussianInt).im = 0 := by simp
  rw [hp_re, hp_im] at h1
  have h1' : (p : ℤ) * q.re = 1 := by linarith
  have hdvd : (p : ℤ) ∣ 1 := ⟨q.re, h1'.symm⟩
  have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd one_pos hdvd
  have : 2 ≤ p := hp.two_le
  omega

private lemma exists_factor_norm_eq (n : ℕ) :
    ∀ (u : GaussianInt), 0 < n → (n : ℤ) ∣ Zsqrtd.norm u →
      (∀ p : ℕ, p.Prime → ¬ ((p : GaussianInt) ∣ u)) →
      ∃ w : GaussianInt, w ∣ u ∧ Zsqrtd.norm w = (n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hn hdvd hno
    by_cases h1 : n = 1
    · subst h1
      exact ⟨1, one_dvd u, by simp⟩
    · have hp_ex : ∃ p : ℕ, p.Prime ∧ p ∣ n := Nat.exists_prime_and_dvd h1
      obtain ⟨p, hp, hpn⟩ := hp_ex
      obtain ⟨m, hm_eq⟩ := hpn
      have hm_pos : 0 < m := by
        rcases m.eq_zero_or_pos with rfl | hpos
        · simp at hm_eq; omega
        · exact hpos
      have hm_lt : m < n := by
        have hp2 : 2 ≤ p := hp.two_le
        rw [hm_eq]
        exact lt_mul_of_one_lt_left hm_pos (by omega)
      have hp_dvd_norm : (p : ℤ) ∣ Zsqrtd.norm u :=
        dvd_trans (by exact_mod_cast (⟨m, hm_eq⟩ : p ∣ n)) hdvd
      have hp_dvd_mul : (p : GaussianInt) ∣ u * star u := by
        rw [← Zsqrtd.norm_eq_mul_conj]
        obtain ⟨k, hk⟩ := hp_dvd_norm
        refine ⟨(k : GaussianInt), ?_⟩
        rw [hk]
        push_cast
        rfl
      have hnot_prime : ¬ Prime (p : GaussianInt) := by
        intro hpr
        rcases hpr.dvd_or_dvd hp_dvd_mul with hdu | hds
        · exact hno p hp hdu
        · apply hno p hp
          obtain ⟨q, hq⟩ := hds
          refine ⟨star q, ?_⟩
          have := congrArg star hq
          simpa using this
      have hnot_unit : ¬ IsUnit (p : GaussianInt) := by
        intro hu
        have hn1 := norm_eq_one_of_isUnit hu
        have hnp : Zsqrtd.norm (p : GaussianInt) = (p : ℤ) ^ 2 := by
          rw [norm_eq_sum_sq]; simp [pow_two]
        rw [hnp] at hn1
        have : 2 ≤ p := hp.two_le
        nlinarith
      have hnot_irr : ¬ Irreducible (p : GaussianInt) := fun hirr =>
        hnot_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr)
      rw [irreducible_iff] at hnot_irr
      push Not at hnot_irr
      obtain ⟨α, β, hαβ, hα_nu, hβ_nu⟩ := hnot_irr hnot_unit
      have hnp : Zsqrtd.norm α * Zsqrtd.norm β = (p : ℤ) ^ 2 := by
        rw [← Zsqrtd.norm_mul, ← hαβ, norm_eq_sum_sq]; simp [pow_two]
      have hp2_pos : (0 : ℤ) < (p : ℤ) ^ 2 := by exact_mod_cast pow_pos hp.pos 2
      have hα_ge : 2 ≤ Zsqrtd.norm α := by
        have hnn := norm_nonneg α
        have hne1 : Zsqrtd.norm α ≠ 1 := fun he => hα_nu (isUnit_of_norm_eq_one he)
        have hne0' : Zsqrtd.norm α ≠ 0 := fun h0 => by
          rw [h0, zero_mul] at hnp; exact hp2_pos.ne' hnp.symm
        omega
      have hβ_ge : 2 ≤ Zsqrtd.norm β := by
        have hnn := norm_nonneg β
        have hne1 : Zsqrtd.norm β ≠ 1 := fun he => hβ_nu (isUnit_of_norm_eq_one he)
        have hne0' : Zsqrtd.norm β ≠ 0 := fun h0 => by
          rw [h0, mul_zero] at hnp; exact hp2_pos.ne' hnp.symm
        omega
      have hα_norm : Zsqrtd.norm α = (p : ℤ) := by
        have hdiv : (Zsqrtd.norm α).natAbs ∣ p ^ 2 := by
          have : (Zsqrtd.norm α).natAbs * (Zsqrtd.norm β).natAbs = p ^ 2 := by
            zify
            rw [abs_of_nonneg (norm_nonneg α), abs_of_nonneg (norm_nonneg β)]
            exact hnp
          exact ⟨_, this.symm⟩
        obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hdiv
        have hk_ne0 : k ≠ 0 := by
          rintro rfl; simp at hk_eq
          have hα1 : Zsqrtd.norm α = 1 := by
            have := norm_nonneg α
            omega
          omega
        have hk_ne2 : k ≠ 2 := by
          rintro rfl
          have hαeq : Zsqrtd.norm α = (p : ℤ) ^ 2 := by
            have := norm_nonneg α
            rw [← Int.natAbs_of_nonneg this, hk_eq]
            norm_cast
          rw [hαeq] at hnp
          have hβ1 : Zsqrtd.norm β = 1 := by nlinarith
          omega
        have hk1 : k = 1 := by omega
        subst hk1; simp at hk_eq
        have := norm_nonneg α
        omega
      have hα_prime : Prime α := by
        refine UniqueFactorizationMonoid.irreducible_iff_prime.mp ?_
        rw [irreducible_iff]
        refine ⟨hα_nu, fun x y hxy => ?_⟩
        have hnm : Zsqrtd.norm x * Zsqrtd.norm y = (p : ℤ) := by
          rw [← Zsqrtd.norm_mul, ← hxy, hα_norm]
        have hdivx : (Zsqrtd.norm x).natAbs ∣ p := by
          refine ⟨(Zsqrtd.norm y).natAbs, ?_⟩
          zify
          rw [abs_of_nonneg (norm_nonneg x), abs_of_nonneg (norm_nonneg y)]
          exact hnm.symm
        rcases hp.eq_one_or_self_of_dvd _ hdivx with hx1 | hxp
        · left
          apply isUnit_of_norm_eq_one
          have := norm_nonneg x
          omega
        · right
          apply isUnit_of_norm_eq_one
          have hxeq : Zsqrtd.norm x = (p : ℤ) := by
            have := norm_nonneg x
            omega
          rw [hxeq] at hnm
          have hpos : (0 : ℤ) < p := by exact_mod_cast hp.pos
          nlinarith
      have hα_dvd_mul : α ∣ u * star u := dvd_trans ⟨β, hαβ⟩ hp_dvd_mul
      have hπ_ex : ∃ π : GaussianInt, π ∣ u ∧ Zsqrtd.norm π = (p : ℤ) := by
        rcases hα_prime.dvd_or_dvd hα_dvd_mul with hdu | hds
        · exact ⟨α, hdu, hα_norm⟩
        · refine ⟨star α, ?_, ?_⟩
          · obtain ⟨q, hq⟩ := hds
            refine ⟨star q, ?_⟩
            have := congrArg star hq
            simpa using this
          · rw [norm_eq_sum_sq] at hα_norm ⊢
            change α.re ^ 2 + (-α.im) ^ 2 = (p : ℤ)
            linarith
      obtain ⟨π, ⟨u', hu'⟩, hπ_norm⟩ := hπ_ex
      have hno' : ∀ q : ℕ, q.Prime → ¬ ((q : GaussianInt) ∣ u') := fun q hq hqu =>
        hno q hq (dvd_trans hqu ⟨π, by rw [hu', mul_comm]⟩)
      have hm_dvd : (m : ℤ) ∣ Zsqrtd.norm u' := by
        rw [hu', Zsqrtd.norm_mul, hπ_norm, hm_eq] at hdvd
        push_cast at hdvd
        have hp_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
        exact (mul_dvd_mul_iff_left hp_ne).mp hdvd
      obtain ⟨w', hw'_dvd, hw'_norm⟩ := ih m hm_lt u' hm_pos hm_dvd hno'
      refine ⟨π * w', ?_, ?_⟩
      · rw [hu']; exact mul_dvd_mul_left π hw'_dvd
      · rw [Zsqrtd.norm_mul, hπ_norm, hw'_norm, hm_eq]; push_cast; ring

end Mo414216Proof

theorem OMA.solution : type_of% @OMA.S_mo_414216.main := by
  intro x y z t hy hz ht
  constructor
  · intro heq
    lift y to ℕ using hy.le with yn hyn
    lift z to ℕ using hz.le with zn hzn
    lift t to ℕ using ht.le with tn htn
    have hyn_pos : 0 < yn := by exact_mod_cast hy
    have hzn_pos : 0 < zn := by exact_mod_cast hz
    let u : GaussianInt := ⟨1, x⟩
    have hu_norm : Zsqrtd.norm u = ((yn * zn * tn : ℕ) : ℤ) := by
      rw [Mo414216Proof.norm_eq_sum_sq]
      change 1 ^ 2 + x ^ 2 = (yn : ℤ) * zn * tn
      linarith
    have hno : ∀ p : ℕ, p.Prime → ¬ ((p : GaussianInt) ∣ u) :=
      Mo414216Proof.int_not_dvd_of_coprime_re_im rfl
    have hyn_dvd : (yn : ℤ) ∣ Zsqrtd.norm u := by
      rw [hu_norm]; push_cast; exact ⟨(zn : ℤ) * tn, by ring⟩
    obtain ⟨Y, ⟨u₁, hu₁⟩, hY_norm⟩ := Mo414216Proof.exists_factor_norm_eq yn u hyn_pos hyn_dvd hno
    have hno₁ : ∀ p : ℕ, p.Prime → ¬ ((p : GaussianInt) ∣ u₁) := fun p hp hdu =>
      hno p hp (dvd_trans hdu ⟨Y, by rw [hu₁, mul_comm]⟩)
    have hu₁_norm : Zsqrtd.norm u₁ = ((zn * tn : ℕ) : ℤ) := by
      rw [hu₁, Zsqrtd.norm_mul, hY_norm] at hu_norm
      push_cast at hu_norm ⊢
      have hyn_ne : (yn : ℤ) ≠ 0 := by exact_mod_cast hyn_pos.ne'
      exact mul_left_cancel₀ hyn_ne (by linarith)
    have hzn_dvd : (zn : ℤ) ∣ Zsqrtd.norm u₁ := by
      rw [hu₁_norm]; push_cast; exact ⟨(tn : ℤ), by ring⟩
    obtain ⟨Z, ⟨T, hZT⟩, hZ_norm⟩ := Mo414216Proof.exists_factor_norm_eq zn u₁ hzn_pos hzn_dvd hno₁
    have hT_norm : Zsqrtd.norm T = (tn : ℤ) := by
      rw [hZT, Zsqrtd.norm_mul, hZ_norm] at hu₁_norm
      push_cast at hu₁_norm ⊢
      have hzn_ne : (zn : ℤ) ≠ 0 := by exact_mod_cast hzn_pos.ne'
      exact mul_left_cancel₀ hzn_ne hu₁_norm
    have hprod : Y * Z * T = u := by rw [mul_assoc, ← hZT, ← hu₁]
    refine ⟨Y.re, Y.im, Z.re, Z.im, T.re, T.im, ?_, ?_, ?_, ?_, ?_⟩
    · have hre := congrArg Zsqrtd.re hprod
      change (Y * Z * T).re = 1 at hre
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] at hre
      linarith
    · have him := congrArg Zsqrtd.im hprod
      change (Y * Z * T).im = x at him
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] at him
      linarith
    · rw [Mo414216Proof.norm_eq_sum_sq] at hY_norm; exact hY_norm.symm
    · rw [Mo414216Proof.norm_eq_sum_sq] at hZ_norm; exact hZ_norm.symm
    · rw [Mo414216Proof.norm_eq_sum_sq] at hT_norm; exact hT_norm.symm
  · rintro ⟨a, b, c, d, e, f, hre, him, rfl, rfl, rfl⟩
    have hsq : (a * c * f + e * a * d + e * b * c - b * d * f) ^ 2 +
        (a * c * e - f * a * d - f * b * c - b * d * e) ^ 2 =
        (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) * (e ^ 2 + f ^ 2) := by ring
    rw [hre, ← him] at hsq
    simpa using hsq
