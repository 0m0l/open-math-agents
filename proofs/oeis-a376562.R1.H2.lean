import OMAReductions.R_oeis_a376562_R1

-- Step oeis-a376562.R1.H2: hypothesis H2 of reduction oeis-a376562.R1
-- Credit: @nanami233333
-- Elementary proof following Andruszkiewicz & Andruszkiewicz (2020)

private abbrev R2 := Zsqrtd (-2)

/-! ### Part 1: Euclidean domain structure on Z[sqrt(-2)] -/

private lemma r2_norm_eq (z : R2) : z.norm = z.re ^ 2 + 2 * z.im ^ 2 := by
  rw [Zsqrtd.norm_def]
  ring

private lemma r2_norm_nonneg (z : R2) : 0 ≤ z.norm :=
  Zsqrtd.norm_nonneg (by omega) z

private lemma r2_norm_eq_zero (z : R2) : z.norm = 0 ↔ z = 0 :=
  Zsqrtd.norm_eq_zero_iff (by omega) z

private lemma r2_noZeroDivisors : NoZeroDivisors R2 where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    have hnorm : a.norm * b.norm = 0 := by
      rw [← Zsqrtd.norm_mul, hab, Zsqrtd.norm_zero]
    rcases mul_eq_zero.mp hnorm with ha | hb
    · exact Or.inl ((r2_norm_eq_zero a).mp ha)
    · exact Or.inr ((r2_norm_eq_zero b).mp hb)

private def nearestDiv (t N : ℤ) : ℤ := (2 * t + N) / (2 * N)

private lemma nearestDiv_bound {t N : ℤ} (hN : 0 < N) :
    4 * (t - N * nearestDiv t N) ^ 2 ≤ N ^ 2 := by
  unfold nearestDiv
  set r := (2 * t + N) % (2 * N)
  have hdiv : 2 * N * ((2 * t + N) / (2 * N)) + r = 2 * t + N :=
    Int.mul_ediv_add_emod (2 * t + N) (2 * N)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr1 : r < 2 * N := Int.emod_lt_of_pos _ (by omega)
  have heq : 2 * (t - N * ((2 * t + N) / (2 * N))) = r - N := by linarith
  have hsq : (r - N) ^ 2 ≤ N ^ 2 := by nlinarith
  nlinarith

private def r2Div (z w : R2) : R2 :=
  if w.norm = 0 then 0
  else
    let u := z * star w
    ⟨nearestDiv u.re w.norm, nearestDiv u.im w.norm⟩

private def r2Mod (z w : R2) : R2 := z - w * r2Div z w

private lemma r2Mod_norm_lt {z w : R2} (hw : w ≠ 0) :
    (r2Mod z w).norm.natAbs < w.norm.natAbs := by
  have hw0 : w.norm ≠ 0 := fun h => hw ((r2_norm_eq_zero w).mp h)
  have hwpos : 0 < w.norm := lt_of_le_of_ne (r2_norm_nonneg w) (Ne.symm hw0)
  let u := z * star w
  let q : R2 := ⟨nearestDiv u.re w.norm, nearestDiv u.im w.norm⟩
  have hdiv : r2Div z w = q := if_neg hw0
  have hmod : r2Mod z w = z - w * q := by rw [r2Mod, hdiv]
  have hwmul : w * star w = (w.norm : R2) := (Zsqrtd.norm_eq_mul_conj w).symm
  have hmul : r2Mod z w * star w = ⟨u.re - w.norm * q.re, u.im - w.norm * q.im⟩ := by
    rw [hmod, sub_mul, mul_assoc, mul_comm q (star w), ← mul_assoc, hwmul]
    apply Zsqrtd.ext <;> simp [u]
  have hnorm_mul : (r2Mod z w).norm * w.norm =
      (u.re - w.norm * q.re) ^ 2 + 2 * (u.im - w.norm * q.im) ^ 2 := by
    calc (r2Mod z w).norm * w.norm
        = (r2Mod z w).norm * (star w).norm := by rw [Zsqrtd.norm_conj]
      _ = (r2Mod z w * star w).norm := (Zsqrtd.norm_mul _ _).symm
      _ = (⟨u.re - w.norm * q.re, u.im - w.norm * q.im⟩ : R2).norm := by rw [hmul]
      _ = (u.re - w.norm * q.re) ^ 2 + 2 * (u.im - w.norm * q.im) ^ 2 := by rw [r2_norm_eq]
  have hb1 := nearestDiv_bound (t := u.re) hwpos
  have hb2 := nearestDiv_bound (t := u.im) hwpos
  have hqre : q.re = nearestDiv u.re w.norm := rfl
  have hqim : q.im = nearestDiv u.im w.norm := rfl
  rw [hqre, hqim] at hnorm_mul
  have hlt : (r2Mod z w).norm < w.norm := by nlinarith
  have hnn : 0 ≤ (r2Mod z w).norm := r2_norm_nonneg _
  zify
  rw [abs_of_nonneg hnn, abs_of_nonneg hwpos.le]
  exact hlt

private lemma r2_isPrincipalIdealRing : IsPrincipalIdealRing R2 := by
  let r2Euc : EuclideanDomain R2 := {
    quotient := r2Div
    quotient_zero := fun a => by simp [r2Div]
    remainder := r2Mod
    quotient_mul_add_remainder_eq := fun a b => by simp [r2Mod]
    r := fun a b => a.norm.natAbs < b.norm.natAbs
    r_wellFounded := InvImage.wf (fun a : R2 => a.norm.natAbs) wellFounded_lt
    remainder_lt := fun a {b} hb => r2Mod_norm_lt hb
    mul_left_not_lt := fun a {b} hb => by
      have hb0 : b.norm ≠ 0 := fun h => hb ((r2_norm_eq_zero b).mp h)
      have hbpos : 1 ≤ b.norm :=
        Int.add_one_le_iff.mpr (lt_of_le_of_ne (r2_norm_nonneg b) (Ne.symm hb0))
      have hann : 0 ≤ a.norm := r2_norm_nonneg a
      have hle : a.norm ≤ (a * b).norm := by
        rw [Zsqrtd.norm_mul]
        nlinarith
      have hnn2 : 0 ≤ (a * b).norm := r2_norm_nonneg _
      intro hlt
      zify at hlt
      rw [abs_of_nonneg hnn2, abs_of_nonneg hann] at hlt
      omega }
  exact @EuclideanDomain.to_principal_ideal_domain R2 r2Euc

private lemma r2_units_eq_pm_one (u : R2) (hu : IsUnit u) : u = 1 ∨ u = -1 := by
  have h1 : u.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by omega) u).mpr hu
  rw [r2_norm_eq] at h1
  have him : u.im = 0 := by nlinarith [sq_nonneg u.re, sq_nonneg u.im]
  have hre : u.re = 1 ∨ u.re = -1 := by
    have : u.re ^ 2 = 1 := by rw [him] at h1; linarith
    rcases sq_eq_one_iff.mp this with h | h <;> simp [h]
  rcases hre with h | h
  · left; apply Zsqrtd.ext <;> simp [h, him]
  · right; apply Zsqrtd.ext <;> simp [h, him]

/-! ### Part 2: Factorization in Z[sqrt(-2)] and binomial identity -/

private lemma x_y_odd_of_eq {x y p : ℕ} (hp2 : 2 ≤ p) (heq : x ^ 2 + 2 = y ^ p) :
    Odd x ∧ Odd y := by
  have hx_not_even : ¬ 2 ∣ x := by
    intro h2x
    have h4x : 4 ∣ x ^ 2 := by
      rcases h2x with ⟨k, rfl⟩
      exact ⟨k ^ 2, by ring⟩
    have h2y : 2 ∣ y := by
      apply Nat.Prime.dvd_of_dvd_pow Nat.prime_two
      rw [← heq]
      rcases h2x with ⟨k, rfl⟩
      exact ⟨2 * k ^ 2 + 1, by ring⟩
    have h4yp : 4 ∣ y ^ p := by
      have : 4 ∣ y ^ 2 := by
        rcases h2y with ⟨k, rfl⟩
        exact ⟨k ^ 2, by ring⟩
      exact dvd_trans this (Nat.pow_dvd_pow y hp2)
    have h42 : 4 ∣ 2 := (Nat.dvd_add_right h4x).mp (by rw [heq]; exact h4yp)
    omega
  have hx_odd : Odd x := Nat.not_even_iff_odd.mp fun h => hx_not_even (even_iff_two_dvd.mp h)
  have hy_not_even : ¬ 2 ∣ y := by
    intro h2y
    have h2yp : 2 ∣ y ^ p := dvd_trans h2y (dvd_pow_self y (by omega))
    rw [← heq] at h2yp
    rcases hx_odd with ⟨k, rfl⟩
    rcases h2yp with ⟨m, hm⟩
    have : (2 * k + 1) ^ 2 + 2 = 2 * (2 * k ^ 2 + 2 * k + 1) + 1 := by ring
    omega
  have hy_odd : Odd y := Nat.not_even_iff_odd.mp fun h => hy_not_even (even_iff_two_dvd.mp h)
  exact ⟨hx_odd, hy_odd⟩

private lemma r2_alpha_pow {x y p : ℕ} (hp_odd : Odd p) (hp2 : 2 ≤ p)
    (heq : x ^ 2 + 2 = y ^ p) :
    ∃ a b : ℤ, Odd a ∧ (⟨a, b⟩ : R2) ^ p = ⟨(x : ℤ), 1⟩ ∧ (y : ℤ) = a ^ 2 + 2 * b ^ 2 := by
  have : NoZeroDivisors R2 := r2_noZeroDivisors
  have : IsDomain R2 := NoZeroDivisors.to_isDomain R2
  have : IsPrincipalIdealRing R2 := r2_isPrincipalIdealRing
  have ⟨_, hy_odd⟩ := x_y_odd_of_eq hp2 heq
  let α : R2 := ⟨(x : ℤ), 1⟩
  let α' : R2 := ⟨(x : ℤ), -1⟩
  have hmul : α * α' = ((y : ℤ) : R2) ^ p := by
    rw [← Int.cast_pow]
    apply Zsqrtd.ext
    · change (α * α').re = (y : ℤ) ^ p
      rw [Zsqrtd.re_mul]
      dsimp [α, α']
      zify at heq
      linarith
    · change (α * α').im = 0
      rw [Zsqrtd.im_mul]
      dsimp [α, α']
      ring
  have hcop : IsCoprime α α' := by
    apply isCoprime_of_irreducible_dvd
    · intro h
      have h1 := congrArg Zsqrtd.im h.1
      simp [α] at h1
    · intro z hz hzα hzα'
      have hzd : z ∣ α - α' := dvd_sub hzα hzα'
      have hdiff : α - α' = ⟨0, 2⟩ := by apply Zsqrtd.ext <;> simp [α, α']
      rw [hdiff] at hzd
      have hdn : z.norm ∣ (⟨0, 2⟩ : R2).norm := by
        rcases hzd with ⟨w, hw⟩
        exact ⟨w.norm, by rw [hw, Zsqrtd.norm_mul]⟩
      have hdn8 : z.norm ∣ 8 := by simpa [r2_norm_eq] using hdn
      have hda : z.norm ∣ α.norm := by
        rcases hzα with ⟨w, hw⟩
        exact ⟨w.norm, by rw [hw, Zsqrtd.norm_mul]⟩
      have hanorm : α.norm = (y : ℤ) ^ p := by
        rw [r2_norm_eq]
        zify at heq
        simpa [α] using heq
      rw [hanorm] at hda
      have hodd_yp : Odd ((y : ℤ) ^ p) := by exact_mod_cast Odd.pow hy_odd
      have hodd_zn : Odd z.norm := by
        rcases hda with ⟨w, hw⟩
        by_contra hev
        have h2z : (2 : ℤ) ∣ z.norm := even_iff_two_dvd.mp (Int.not_odd_iff_even.mp hev)
        have h2yp : (2 : ℤ) ∣ (y : ℤ) ^ p := dvd_trans h2z ⟨w, hw⟩
        rcases hodd_yp with ⟨m, hm⟩
        omega
      have hzn1 : z.norm = 1 := by
        have hnn := r2_norm_nonneg z
        have hnat : z.norm.natAbs ∣ 8 :=
          Int.natCast_dvd_natCast.mp (by simpa [Int.natAbs_of_nonneg hnn] using hdn8)
        have hodd_nat : Odd z.norm.natAbs := by
          rcases hodd_zn with ⟨k, hk⟩
          refine ⟨k.toNat, by omega⟩
        have h1nat : z.norm.natAbs = 1 := by
          rcases hodd_nat with ⟨k, hk⟩
          have hle : z.norm.natAbs ≤ 8 := Nat.le_of_dvd (by decide) hnat
          have : k ≤ 3 := by omega
          have hd : 2 * k + 1 ∣ 8 := hk ▸ hnat
          interval_cases k
          · exact hk
          · norm_num at hd
          · norm_num at hd
          · norm_num at hd
        omega
      exact hz.not_isUnit ((Zsqrtd.norm_eq_one_iff' (by omega) z).mp hzn1)
  obtain ⟨β, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' hcop hmul
  have hu_pm : (u : R2) = 1 ∨ (u : R2) = -1 := r2_units_eq_pm_one (u : R2) u.isUnit
  have hγ : ∃ γ : R2, γ ^ p = α := by
    rcases hu_pm with h1 | hm1
    · exact ⟨β, by rw [← hu, h1, mul_one]⟩
    · exact ⟨-β, by rw [hp_odd.neg_pow, ← hu, hm1]; ring⟩
  obtain ⟨γ, hγp⟩ := hγ
  have hnorm_eq : (γ.re ^ 2 + 2 * γ.im ^ 2) ^ p = (y : ℤ) ^ p := by
    calc (γ.re ^ 2 + 2 * γ.im ^ 2) ^ p
        = γ.norm ^ p := by rw [r2_norm_eq]
      _ = (γ ^ p).norm := (Zsqrtd.normMonoidHom.map_pow γ p).symm
      _ = α.norm := by rw [hγp]
      _ = (y : ℤ) ^ p := by
          rw [r2_norm_eq]
          zify at heq
          simpa [α] using heq
  have hy_eq : γ.re ^ 2 + 2 * γ.im ^ 2 = (y : ℤ) :=
    (pow_left_inj₀ (by positivity) (Int.natCast_nonneg y) (by omega)).mp hnorm_eq
  refine ⟨γ.re, γ.im, ?_, ?_, hy_eq.symm⟩
  · have hy_odd_z : Odd (y : ℤ) := by exact_mod_cast hy_odd
    rw [← hy_eq] at hy_odd_z
    by_contra hev
    obtain ⟨k, hk⟩ := Int.not_odd_iff_even.mp hev
    rcases hy_odd_z with ⟨m, hm⟩
    have hpar : (k + k) ^ 2 + 2 * γ.im ^ 2 = 2 * (2 * k ^ 2 + γ.im ^ 2) := by ring
    rw [hk, hpar] at hm
    omega
  · simpa using hγp

private lemma zsqrtd_i_pow_even (k : ℕ) : (⟨0, 1⟩ : R2) ^ (2 * k) = ⟨(-2 : ℤ) ^ k, 0⟩ := by
  induction k with
  | zero => apply Zsqrtd.ext <;> simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, ih]
    apply Zsqrtd.ext <;> simp [pow_succ]

private lemma zsqrtd_i_pow_odd (k : ℕ) : (⟨0, 1⟩ : R2) ^ (2 * k + 1) = ⟨0, (-2 : ℤ) ^ k⟩ := by
  rw [pow_succ, zsqrtd_i_pow_even]
  apply Zsqrtd.ext <;> simp

private lemma sum_range_odd_of_even_zero (m : ℕ) (f : ℕ → ℤ) (hf : ∀ j, f (2 * j) = 0) :
    ∑ k ∈ Finset.range (2 * m + 2), f k = ∑ j ∈ Finset.range (m + 1), f (2 * j + 1) := by
  induction m with
  | zero => simp [Finset.sum_range_succ, hf 0]
  | succ m ih =>
    have h1 : ∑ k ∈ Finset.range (2 * (m + 1) + 2), f k =
        (∑ k ∈ Finset.range (2 * m + 2), f k) + f (2 * m + 2) + f (2 * m + 3) := by
      rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
    have h2 : ∑ j ∈ Finset.range (m + 1 + 1), f (2 * j + 1) =
        (∑ j ∈ Finset.range (m + 1), f (2 * j + 1)) + f (2 * (m + 1) + 1) :=
      Finset.sum_range_succ _ _
    rw [h1, h2, ih, show 2 * m + 2 = 2 * (m + 1) by omega, hf (m + 1),
      show 2 * m + 3 = 2 * (m + 1) + 1 by omega]
    ring

private lemma zsqrtd_pow_im (a b : ℤ) (m : ℕ) :
    ((⟨a, b⟩ : R2) ^ (2 * m + 1)).im =
      b * ∑ j ∈ Finset.range (m + 1),
        (-2 : ℤ) ^ j * (Nat.choose (2 * m + 1) (2 * j + 1) : ℤ) *
          a ^ (2 * m - 2 * j) * b ^ (2 * j) := by
  have hsplit : (⟨a, b⟩ : R2) = (b : R2) * ⟨0, 1⟩ + (a : R2) := by
    apply Zsqrtd.ext <;> simp
  rw [hsplit, add_pow]
  have him_sum :
      (∑ k ∈ Finset.range (2 * m + 2),
        ((b : R2) * ⟨0, 1⟩) ^ k * (a : R2) ^ (2 * m + 1 - k) *
          (Nat.choose (2 * m + 1) k : R2)).im =
      ∑ k ∈ Finset.range (2 * m + 2),
        (((b : R2) * ⟨0, 1⟩) ^ k * (a : R2) ^ (2 * m + 1 - k) *
          (Nat.choose (2 * m + 1) k : R2)).im := by
    have hp : ∀ s : Finset ℕ, ∀ g : ℕ → R2, (∑ k ∈ s, g k).im = ∑ k ∈ s, (g k).im := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ih => simp [Finset.sum_insert hx, ih]
    exact hp _ _
  rw [him_sum]
  have hterm : ∀ k : ℕ,
      (((b : R2) * ⟨0, 1⟩) ^ k * (a : R2) ^ (2 * m + 1 - k) *
        (Nat.choose (2 * m + 1) k : R2)).im =
      b ^ k * a ^ (2 * m + 1 - k) * (Nat.choose (2 * m + 1) k : ℤ) *
        ((⟨0, 1⟩ : R2) ^ k).im := by
    intro k
    have hre_cast : ∀ (z : ℤ) (w : R2), ((z : R2) * w).im = z * w.im := by
      intro z w; simp
    rw [show ((b : R2) * ⟨0, 1⟩) ^ k * (a : R2) ^ (2 * m + 1 - k) *
        (Nat.choose (2 * m + 1) k : R2) =
        ((b ^ k * a ^ (2 * m + 1 - k) * (Nat.choose (2 * m + 1) k : ℤ) : ℤ) : R2) *
          (⟨0, 1⟩ : R2) ^ k by
      rw [mul_pow]; push_cast; ring]
    rw [hre_cast]
  simp_rw [hterm]
  rw [sum_range_odd_of_even_zero m _ (fun j => by simp [zsqrtd_i_pow_even])]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zsqrtd_i_pow_odd]
  dsimp only
  rw [show 2 * m + 1 - (2 * j + 1) = 2 * m - 2 * j by omega]
  rw [show b ^ (2 * j + 1) = b * b ^ (2 * j) by ring]
  ring

private lemma sum_range_two_add (k : ℕ) (f : ℕ → ℤ) :
    ∑ j ∈ Finset.range (k + 2), f j = f 0 + f 1 + ∑ j ∈ Finset.range k, f (j + 2) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  ring

private lemma sum_range_three_add (k : ℕ) (f : ℕ → ℤ) :
    ∑ j ∈ Finset.range (k + 3), f j =
      f 0 + f 1 + f 2 + ∑ j ∈ Finset.range k, f (j + 3) := by
  rw [show k + 3 = (k + 1) + 2 by omega, sum_range_two_add, Finset.sum_range_succ']
  ring

private lemma choose_three_mul_six (p : ℕ) :
    6 * Nat.choose p 3 = p * (p - 1) * (p - 2) := by
  by_cases hp : p < 3
  · interval_cases p <;> decide
  · have h1 := Nat.add_one_mul_choose_eq (p - 1) 2
    have h2 := Nat.add_one_mul_choose_eq (p - 2) 1
    have h3 := Nat.add_one_mul_choose_eq (p - 3) 0
    rw [show p - 1 + 1 = p by omega] at h1
    rw [show p - 2 + 1 = p - 1 by omega] at h2
    rw [show p - 3 + 1 = p - 2 by omega, Nat.choose_zero_right] at h3
    calc 6 * Nat.choose p 3
        = 2 * (Nat.choose p 3 * 3) := by ring
      _ = 2 * (p * Nat.choose (p - 1) 2) := by rw [← h1]
      _ = p * (Nat.choose (p - 1) 2 * 2) := by ring
      _ = p * ((p - 1) * Nat.choose (p - 2) 1) := by rw [← h2]
      _ = p * (p - 1) * (Nat.choose (p - 2) 1 * 1) := by ring
      _ = p * (p - 1) * (p - 2) := by rw [← h3, mul_one]

private lemma odd_sq_mod_four {a : ℤ} (ha : Odd a) : a ^ 2 ≡ 1 [ZMOD 4] := by
  rcases ha with ⟨k, rfl⟩
  rw [Int.ModEq]
  have : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
  omega

private lemma odd_pow_even_mod_four {a : ℤ} (ha : Odd a) (k : ℕ) :
    a ^ (2 * k) ≡ 1 [ZMOD 4] := by
  rw [pow_mul]
  simpa using (odd_sq_mod_four ha).pow k

private lemma b_eq_one_and_sum {x y p : ℕ} (hp_odd : Odd p) (hp5 : 5 ≤ p)
    (heq : x ^ 2 + 2 = y ^ p) :
    ∃ a : ℤ, Odd a ∧ (⟨a, 1⟩ : R2) ^ p = ⟨(x : ℤ), 1⟩ ∧ (y : ℤ) = a ^ 2 + 2 ∧
      (1 : ℤ) = ∑ j ∈ Finset.range ((p + 1) / 2),
        (-2 : ℤ) ^ j * (Nat.choose p (2 * j + 1) : ℤ) * a ^ (p - 2 * j - 1) := by
  obtain ⟨a, b, ha_odd, hpow, hy⟩ := r2_alpha_pow hp_odd (by omega) heq
  obtain ⟨m, rfl⟩ := hp_odd
  have him : ((⟨a, b⟩ : R2) ^ (2 * m + 1)).im = 1 := by rw [hpow]
  rw [zsqrtd_pow_im] at him
  set S := ∑ j ∈ Finset.range (m + 1),
    (-2 : ℤ) ^ j * (Nat.choose (2 * m + 1) (2 * j + 1) : ℤ) *
      a ^ (2 * m - 2 * j) * b ^ (2 * j)
  have hb_pm : b = 1 ∨ b = -1 := Int.eq_one_or_neg_one_of_mul_eq_one him
  have hb2 : b ^ 2 = 1 := by rcases hb_pm with rfl | rfl <;> norm_num
  have hS_simp : S = ∑ j ∈ Finset.range (m + 1),
      (-2 : ℤ) ^ j * (Nat.choose (2 * m + 1) (2 * j + 1) : ℤ) * a ^ (2 * m - 2 * j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_mul, hb2, one_pow, mul_one]
  have hb_eq_S : b = ∑ j ∈ Finset.range (m + 1),
      (-2 : ℤ) ^ j * (Nat.choose (2 * m + 1) (2 * j + 1) : ℤ) * a ^ (2 * m - 2 * j) := by
    have hmulb := congrArg (· * b) him
    have hbb : b * S * b = b ^ 2 * S := by ring
    rw [hbb, hb2, one_mul, one_mul] at hmulb
    rw [← hS_simp]
    exact hmulb.symm
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  have hsplit := sum_range_two_add (m' + 1) (fun j =>
    (-2 : ℤ) ^ j * (Nat.choose (2 * (m' + 2) + 1) (2 * j + 1) : ℤ) *
      a ^ (2 * (m' + 2) - 2 * j))
  rw [show m' + 1 + 2 = m' + 2 + 1 by omega] at hsplit
  have htail : (∑ j ∈ Finset.range (m' + 1),
      (-2 : ℤ) ^ (j + 2) * (Nat.choose (2 * (m' + 2) + 1) (2 * (j + 2) + 1) : ℤ) *
        a ^ (2 * (m' + 2) - 2 * (j + 2))) ≡ 0 [ZMOD 4] := by
    rw [Int.ModEq, Int.zero_emod]
    apply Int.emod_eq_zero_of_dvd
    refine Finset.dvd_sum fun j _ => ?_
    rw [pow_add]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ⟨(-2 : ℤ) ^ j, by ring⟩ _) _
  have hb_mod4 : b ≡ (2 * (m' + 2 : ℤ) + 1) * a ^ (2 * (m' + 2)) -
      2 * (Nat.choose (2 * (m' + 2) + 1) 3 : ℤ) * a ^ (2 * (m' + 2) - 2) [ZMOD 4] := by
    rw [hb_eq_S, hsplit]
    refine ((Int.ModEq.refl _).add htail).trans ?_
    rw [add_zero]
    simp [Nat.choose_one_right]
    ring_nf
    rfl
  have ha0 := odd_pow_even_mod_four ha_odd (m' + 2)
  have ha1 : a ^ (2 * (m' + 2) - 2) ≡ 1 [ZMOD 4] := by
    rw [show 2 * (m' + 2) - 2 = 2 * (m' + 1) by omega]
    exact odd_pow_even_mod_four ha_odd (m' + 1)
  have hb3_mod4 : 3 * b ≡
      3 * (2 * (m' + 2 : ℤ) + 1) - 6 * (Nat.choose (2 * (m' + 2) + 1) 3 : ℤ) [ZMOD 4] := by
    have hmul3 := hb_mod4.mul_left 3
    have hrhs : 3 * ((2 * (m' + 2 : ℤ) + 1) * a ^ (2 * (m' + 2)) -
        2 * (Nat.choose (2 * (m' + 2) + 1) 3 : ℤ) * a ^ (2 * (m' + 2) - 2)) ≡
        3 * ((2 * (m' + 2 : ℤ) + 1) * 1 -
          2 * (Nat.choose (2 * (m' + 2) + 1) 3 : ℤ) * 1) [ZMOD 4] :=
      (((Int.ModEq.refl _).mul ha0).sub ((Int.ModEq.refl _).mul ha1)).mul_left 3
    have heqr : 3 * ((2 * (m' + 2 : ℤ) + 1) * 1 -
        2 * (Nat.choose (2 * (m' + 2) + 1) 3 : ℤ) * 1) =
        3 * (2 * (m' + 2 : ℤ) + 1) - 6 * (Nat.choose (2 * (m' + 2) + 1) 3 : ℤ) := by ring
    rw [heqr] at hrhs
    exact hmul3.trans hrhs
  have h6c : (6 * Nat.choose (2 * (m' + 2) + 1) 3 : ℤ) =
      (2 * (m' + 2 : ℤ) + 1) * (2 * (m' + 2 : ℤ)) * (2 * (m' + 2 : ℤ) - 1) := by
    have hc := choose_three_mul_six (2 * (m' + 2) + 1)
    zify at hc
    rw [show ((2 * (m' + 2) + 1 - 1 : ℕ) : ℤ) = 2 * (m' + 2 : ℤ) by omega] at hc
    rw [show ((2 * (m' + 2) + 1 - 2 : ℕ) : ℤ) = 2 * (m' + 2 : ℤ) - 1 by omega] at hc
    simpa [Nat.cast_add, Nat.cast_mul] using hc
  have h3_mod4 : 3 * (2 * (m' + 2 : ℤ) + 1) - 6 * (Nat.choose (2 * (m' + 2) + 1) 3 : ℤ) ≡
      3 [ZMOD 4] := by
    rw [h6c, Int.ModEq]
    rcases Nat.even_or_odd m' with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have hpoly : 3 * (2 * ((q + q : ℕ) + 2 : ℤ) + 1) -
          (2 * ((q + q : ℕ) + 2 : ℤ) + 1) * (2 * ((q + q : ℕ) + 2 : ℤ)) *
            (2 * ((q + q : ℕ) + 2 : ℤ) - 1) =
          4 * (-16 * (q : ℤ) ^ 3 - 48 * (q : ℤ) ^ 2 - 44 * (q : ℤ) - 12) + 3 := by
        push_cast; ring
      rw [hpoly]; omega
    · have hpoly : 3 * (2 * ((2 * q + 1 : ℕ) + 2 : ℤ) + 1) -
          (2 * ((2 * q + 1 : ℕ) + 2 : ℤ) + 1) * (2 * ((2 * q + 1 : ℕ) + 2 : ℤ)) *
            (2 * ((2 * q + 1 : ℕ) + 2 : ℤ) - 1) =
          4 * (-16 * (q : ℤ) ^ 3 - 72 * (q : ℤ) ^ 2 - 104 * (q : ℤ) - 48) + 3 := by
        push_cast; ring
      rw [hpoly]; omega
  have hb3 := hb3_mod4.trans h3_mod4
  have hb1 : b = 1 := by
    rcases hb_pm with rfl | rfl
    · rfl
    · exfalso; revert hb3; decide
  subst hb1
  refine ⟨a, ha_odd, hpow, by simpa using hy, ?_⟩
  rw [show (2 * (m' + 2) + 1 + 1) / 2 = m' + 2 + 1 by omega, hb_eq_S]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ m' + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show 2 * (m' + 2) + 1 - 2 * j - 1 = 2 * (m' + 2) - 2 * j by omega]

/-! ### Part 3: Proof that p = 3 (mod 4) -/

private lemma two_pow_mul_odd (m : ℕ) (hm : 0 < m) :
    ∃ t u : ℕ, Odd u ∧ m = 2 ^ t * u := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h2 : 2 ∣ m
    · have hm2 : m / 2 < m := Nat.div_lt_self hm (by omega)
      have hm2p : 0 < m / 2 := Nat.div_pos (Nat.le_of_dvd hm h2) (by omega)
      obtain ⟨t, u, hu, hmu⟩ := ih (m / 2) hm2 hm2p
      refine ⟨t + 1, u, hu, ?_⟩
      calc m = 2 * (m / 2) := (Nat.mul_div_cancel' h2).symm
        _ = 2 * (2 ^ t * u) := by rw [hmu]
        _ = 2 ^ (t + 1) * u := by rw [pow_succ']; ring
    · refine ⟨0, m, Nat.not_even_iff_odd.mp fun he => h2 (even_iff_two_dvd.mp he), by simp⟩

private lemma two_mul_le_two_pow_sub_one (j : ℕ) (hj : 4 ≤ j) : 2 * j ≤ 2 ^ (j - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 4 := ⟨j - 4, by omega⟩
  induction k with
  | zero => decide
  | succ k ih =>
    have hk : 4 ≤ k + 4 := by omega
    have hih := ih hk
    rw [show k + 1 + 4 - 1 = (k + 4 - 1) + 1 by omega, pow_succ]
    have h8 : 8 ≤ 2 ^ (k + 4 - 1) := by nlinarith
    omega

private lemma two_pow_choose_dvd {p j t u : ℕ} (_hu_odd : Odd u)
    (hpm1 : p - 1 = 2 ^ t * u) (hj3 : 3 ≤ j) (hjp : 2 * j + 1 ≤ p) :
    2 ^ (t + 1) ∣ 2 ^ j * Nat.choose p (2 * j + 1) := by
  obtain ⟨s, w, hw_odd, hjs⟩ := two_pow_mul_odd j (by omega)
  have hs_le : s + 2 ≤ j := by
    by_cases hj3eq : j = 3
    · subst hj3eq
      have hs0 : s = 0 := by
        by_contra hne
        have h2d : 2 ∣ 2 ^ s * w := dvd_mul_of_dvd_left (dvd_pow_self 2 hne) w
        rw [← hjs] at h2d
        omega
      omega
    · have hj4 : 4 ≤ j := by omega
      have hpow_le_j : 2 ^ s ≤ j := Nat.le_of_dvd (by omega) ⟨w, hjs⟩
      have h2le : 2 ^ (s + 1) ≤ 2 ^ (j - 1) := by
        calc 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ']
          _ ≤ 2 * j := by omega
          _ ≤ 2 ^ (j - 1) := two_mul_le_two_pow_sub_one j hj4
      have hs1 : s + 1 ≤ j - 1 := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h2le
      omega
  have h1 := Nat.add_one_mul_choose_eq (p - 1) (2 * j)
  have h2 := Nat.add_one_mul_choose_eq (p - 2) (2 * j - 1)
  rw [show p - 1 + 1 = p by omega] at h1
  rw [show p - 2 + 1 = p - 1 by omega, show 2 * j - 1 + 1 = 2 * j by omega] at h2
  have hbin : (2 * j + 1) * (2 * j) * Nat.choose p (2 * j + 1) =
      p * (p - 1) * Nat.choose (p - 2) (2 * j - 1) := by
    calc (2 * j + 1) * (2 * j) * Nat.choose p (2 * j + 1)
        = (2 * j) * (Nat.choose p (2 * j + 1) * (2 * j + 1)) := by ring
      _ = (2 * j) * (p * Nat.choose (p - 1) (2 * j)) := by rw [← h1]
      _ = p * (Nat.choose (p - 1) (2 * j) * (2 * j)) := by ring
      _ = p * ((p - 1) * Nat.choose (p - 2) (2 * j - 1)) := by rw [← h2]
      _ = p * (p - 1) * Nat.choose (p - 2) (2 * j - 1) := by ring
  have hmul_pow := congrArg (· * 2 ^ (j - s - 1)) hbin
  have hlhs : (2 * j + 1) * (2 * j) * Nat.choose p (2 * j + 1) * 2 ^ (j - s - 1) =
      ((2 * j + 1) * w) * (2 ^ j * Nat.choose p (2 * j + 1)) := by
    have hj_exp : 2 * 2 ^ s * 2 ^ (j - s - 1) = 2 ^ j := by
      rw [← pow_succ', ← pow_add, show s + 1 + (j - s - 1) = j by omega]
    calc (2 * j + 1) * (2 * j) * Nat.choose p (2 * j + 1) * 2 ^ (j - s - 1)
        = (2 * j + 1) * w * (2 * 2 ^ s * 2 ^ (j - s - 1)) * Nat.choose p (2 * j + 1) := by
          rw [hjs]; ring
      _ = ((2 * j + 1) * w) * (2 ^ j * Nat.choose p (2 * j + 1)) := by
          rw [hj_exp]; ring
  have hrhs : p * (p - 1) * Nat.choose (p - 2) (2 * j - 1) * 2 ^ (j - s - 1) =
      2 ^ (t + 1) * (2 ^ (j - s - 2) * p * u * Nat.choose (p - 2) (2 * j - 1)) := by
    have hj_exp2 : 2 ^ (j - s - 1) = 2 * 2 ^ (j - s - 2) := by
      rw [← pow_succ', show j - s - 2 + 1 = j - s - 1 by omega]
    rw [hpm1, hj_exp2, pow_succ']
    ring
  rw [hlhs, hrhs] at hmul_pow
  have hdvd : 2 ^ (t + 1) ∣ ((2 * j + 1) * w) * (2 ^ j * Nat.choose p (2 * j + 1)) :=
    ⟨2 ^ (j - s - 2) * p * u * Nat.choose (p - 2) (2 * j - 1), hmul_pow⟩
  have hcop : Nat.Coprime (2 ^ (t + 1)) ((2 * j + 1) * w) := by
    apply Nat.Coprime.pow_left
    rw [Nat.prime_two.coprime_iff_not_dvd]
    have hodd_prod : Odd ((2 * j + 1) * w) := Odd.mul ⟨j, rfl⟩ hw_odd
    intro h2
    rcases hodd_prod with ⟨k, hk⟩
    omega
  exact hcop.dvd_of_dvd_mul_left hdvd

private lemma odd_pow_two_pow_mod {a : ℤ} (ha : Odd a) (m : ℕ) (hm : 1 ≤ m) :
    a ^ (2 ^ m) ≡ 1 [ZMOD (2 ^ (m + 1) : ℤ)] := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  clear hm
  induction k with
  | zero =>
    rw [Int.ModEq]
    rcases ha with ⟨r, rfl⟩
    have : (2 * r + 1) ^ 2 = 4 * (r * (r + 1)) + 1 := by ring
    norm_num
    omega
  | succ k ih =>
    have hd1 : (2 ^ (k + 2) : ℤ) ∣ a ^ (2 ^ (k + 1)) - 1 := Int.modEq_iff_dvd.mp ih.symm
    have ha_pow_odd : Odd (a ^ (2 ^ (k + 1))) := ha.pow
    have hd2 : (2 : ℤ) ∣ a ^ (2 ^ (k + 1)) + 1 := by
      rcases ha_pow_odd with ⟨r, hr⟩
      exact ⟨r + 1, by linarith⟩
    have hpow2 : a ^ (2 ^ (k + 2)) - 1 =
        (a ^ (2 ^ (k + 1)) - 1) * (a ^ (2 ^ (k + 1)) + 1) := by
      rw [show 2 ^ (k + 2) = 2 ^ (k + 1) * 2 by ring, pow_mul]
      ring
    have hd : (2 ^ (k + 3) : ℤ) ∣ a ^ (2 ^ (k + 2)) - 1 := by
      rw [hpow2]
      rcases hd1 with ⟨q1, hq1⟩
      rcases hd2 with ⟨q2, hq2⟩
      refine ⟨q1 * q2, ?_⟩
      rw [hq1, hq2, show (2 ^ (k + 3) : ℤ) = 2 ^ (k + 2) * 2 by ring]
      ring
    exact (Int.modEq_iff_dvd.mpr hd).symm

private lemma choose_five_mul_120 (p : ℕ) (hp : 5 ≤ p) :
    120 * Nat.choose p 5 = p * (p - 1) * (p - 2) * (p - 3) * (p - 4) := by
  have h1 := Nat.add_one_mul_choose_eq (p - 1) 4
  have h2 := Nat.add_one_mul_choose_eq (p - 2) 3
  have h3 := Nat.add_one_mul_choose_eq (p - 3) 2
  have h4 := Nat.add_one_mul_choose_eq (p - 4) 1
  have h5 := Nat.add_one_mul_choose_eq (p - 5) 0
  rw [show p - 1 + 1 = p by omega] at h1
  rw [show p - 2 + 1 = p - 1 by omega] at h2
  rw [show p - 3 + 1 = p - 2 by omega] at h3
  rw [show p - 4 + 1 = p - 3 by omega] at h4
  rw [show p - 5 + 1 = p - 4 by omega, Nat.choose_zero_right] at h5
  calc 120 * Nat.choose p 5
      = 24 * (Nat.choose p 5 * 5) := by ring
    _ = 24 * (p * Nat.choose (p - 1) 4) := by rw [← h1]
    _ = 6 * p * (Nat.choose (p - 1) 4 * 4) := by ring
    _ = 6 * p * ((p - 1) * Nat.choose (p - 2) 3) := by rw [← h2]
    _ = 2 * p * (p - 1) * (Nat.choose (p - 2) 3 * 3) := by ring
    _ = 2 * p * (p - 1) * ((p - 2) * Nat.choose (p - 3) 2) := by rw [← h3]
    _ = p * (p - 1) * (p - 2) * (Nat.choose (p - 3) 2 * 2) := by ring
    _ = p * (p - 1) * (p - 2) * ((p - 3) * Nat.choose (p - 4) 1) := by rw [← h4]
    _ = p * (p - 1) * (p - 2) * (p - 3) * (Nat.choose (p - 4) 1 * 1) := by ring
    _ = p * (p - 1) * (p - 2) * (p - 3) * (p - 4) := by rw [← h5, mul_one]

private lemma int_modEq_of_coprime_mul {c M A B : ℤ} (_hM : 0 < M) (_hc : 0 < c)
    (hcop : Nat.Coprime M.natAbs c.natAbs) (h : c * A ≡ c * B [ZMOD M]) :
    A ≡ B [ZMOD M] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  rcases h with ⟨k, hk⟩
  have hd : M ∣ c * (B - A) := ⟨k, by linarith⟩
  have hnat : M.natAbs ∣ c.natAbs * (B - A).natAbs := by
    have : M.natAbs ∣ (c * (B - A)).natAbs := Int.natCast_dvd.mp (by simpa using hd)
    simpa [Int.natAbs_mul] using this
  have hd_nat : M.natAbs ∣ (B - A).natAbs := hcop.dvd_of_dvd_mul_left hnat
  exact Int.natAbs_dvd_natAbs.mp hd_nat

private lemma p_mod_four_eq_three {p : ℕ} {a : ℤ} (hp5 : 5 ≤ p) (hp_odd : Odd p)
    (ha_odd : Odd a)
    (hsum : (1 : ℤ) = ∑ j ∈ Finset.range ((p + 1) / 2),
      (-2 : ℤ) ^ j * (Nat.choose p (2 * j + 1) : ℤ) * a ^ (p - 2 * j - 1)) :
    p % 4 = 3 := by
  by_contra hp3
  have hp1 : p % 4 = 1 := by
    rcases hp_odd with ⟨m, rfl⟩
    omega
  obtain ⟨t, u, hu_odd, hpm1⟩ := two_pow_mul_odd (p - 1) (by omega)
  have ht2 : 2 ≤ t := by
    have h4 : 4 ∣ p - 1 := by omega
    rw [hpm1] at h4
    rcases hu_odd with ⟨r, hr⟩
    by_contra ht1
    interval_cases t <;> omega
  set M : ℤ := ((2 ^ (t + 1) : ℕ) : ℤ)
  have hM_pos : 0 < M := by positivity
  obtain ⟨m, rfl⟩ := hp_odd
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  have hhalf : (2 * (m' + 2) + 1 + 1) / 2 = m' + 3 := by omega
  rw [hhalf, sum_range_three_add] at hsum
  have htail : (∑ j ∈ Finset.range m',
      (-2 : ℤ) ^ (j + 3) * (Nat.choose (2 * (m' + 2) + 1) (2 * (j + 3) + 1) : ℤ) *
        a ^ (2 * (m' + 2) + 1 - 2 * (j + 3) - 1)) ≡ 0 [ZMOD M] := by
    rw [Int.ModEq, Int.zero_emod]
    apply Int.emod_eq_zero_of_dvd
    refine Finset.dvd_sum fun j hj => ?_
    have hjlt : j < m' := Finset.mem_range.mp hj
    have hd_nat : 2 ^ (t + 1) ∣ 2 ^ (j + 3) * Nat.choose (2 * (m' + 2) + 1) (2 * (j + 3) + 1) :=
      two_pow_choose_dvd hu_odd hpm1 (by omega) (by omega)
    have hd_int : M ∣ (2 ^ (j + 3) : ℤ) * (Nat.choose (2 * (m' + 2) + 1) (2 * (j + 3) + 1) : ℤ) := by
      dsimp [M]
      exact_mod_cast hd_nat
    have hsign : (-2 : ℤ) ^ (j + 3) * (Nat.choose (2 * (m' + 2) + 1) (2 * (j + 3) + 1) : ℤ) =
        (-1 : ℤ) ^ (j + 3) * ((2 ^ (j + 3) : ℤ) *
          (Nat.choose (2 * (m' + 2) + 1) (2 * (j + 3) + 1) : ℤ)) := by
      rw [show (-2 : ℤ) = (-1) * 2 by ring, mul_pow]
      ring
    rw [hsign]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd_int _) _
  have hapow : a ^ (2 * (m' + 2) + 1 - 1) ≡ 1 [ZMOD M] := by
    rw [show 2 * (m' + 2) + 1 - 1 = 2 ^ t * u by rw [← hpm1], pow_mul]
    simpa [M] using (odd_pow_two_pow_mod ha_odd t (by omega)).pow u
  have ht0 : (-2 : ℤ) ^ 0 * (Nat.choose (2 * (m' + 2) + 1) (2 * 0 + 1) : ℤ) *
      a ^ (2 * (m' + 2) + 1 - 2 * 0 - 1) ≡ 1 + (2 ^ t : ℕ) [ZMOD M] := by
    have hsimpl : (-2 : ℤ) ^ 0 * (Nat.choose (2 * (m' + 2) + 1) (2 * 0 + 1) : ℤ) *
        a ^ (2 * (m' + 2) + 1 - 2 * 0 - 1) =
        ((2 * (m' + 2) + 1 : ℕ) : ℤ) * a ^ (2 * (m' + 2) + 1 - 1) := by
      simp [Nat.choose_one_right]
    rw [hsimpl]
    have hmul := ((Int.ModEq.refl ((2 * (m' + 2) + 1 : ℕ) : ℤ)).mul hapow)
    rw [mul_one] at hmul
    refine hmul.trans ?_
    rcases hu_odd with ⟨r, rfl⟩
    have hp_eq : ((2 * (m' + 2) + 1 : ℕ) : ℤ) = 1 + (2 ^ t : ℕ) + M * (r : ℤ) := by
      have hp_nat : 2 * (m' + 2) + 1 = 1 + 2 ^ t * (2 * r + 1) := by omega
      push_cast [hp_nat, M, pow_succ']
      ring
    rw [Int.ModEq, hp_eq]
    simp [Int.add_emod]
  have ht1 : (-2 : ℤ) ^ 1 * (Nat.choose (2 * (m' + 2) + 1) (2 * 1 + 1) : ℤ) *
      a ^ (2 * (m' + 2) + 1 - 2 * 1 - 1) ≡ -(2 ^ t : ℕ) [ZMOD M] := by
    have ht1_mul : (3 : ℤ) * ((-2 : ℤ) ^ 1 * (Nat.choose (2 * (m' + 2) + 1) (2 * 1 + 1) : ℤ) *
        a ^ (2 * (m' + 2) + 1 - 2 * 1 - 1)) ≡ (3 : ℤ) * (-(2 ^ t : ℕ)) [ZMOD M] := by
      have hc3 := choose_three_mul_six (2 * (m' + 2) + 1)
      have hc3z : (6 : ℤ) * (Nat.choose (2 * (m' + 2) + 1) 3 : ℤ) =
          ((2 * (m' + 2) + 1 : ℕ) : ℤ) * ((2 * (m' + 2) + 1 - 1 : ℕ) : ℤ) *
            ((2 * (m' + 2) + 1 - 2 : ℕ) : ℤ) := by
        exact_mod_cast hc3
      have hprod : (3 : ℤ) * ((-2 : ℤ) ^ 1 * (Nat.choose (2 * (m' + 2) + 1) (2 * 1 + 1) : ℤ) *
          a ^ (2 * (m' + 2) + 1 - 2 * 1 - 1)) =
          -(2 ^ t : ℕ) * (((2 * (m' + 2) + 1 : ℕ) : ℤ) * (u : ℤ) *
            ((2 * (m' + 2) + 1 - 2 : ℕ) : ℤ) * a ^ (2 * (m' + 2) + 1 - 2 * 1 - 1)) := by
        have hpm : ((2 * (m' + 2) + 1 - 1 : ℕ) : ℤ) = (2 ^ t : ℕ) * (u : ℤ) := by
          exact_mod_cast hpm1
        calc (3 : ℤ) * ((-2 : ℤ) ^ 1 * (Nat.choose (2 * (m' + 2) + 1) (2 * 1 + 1) : ℤ) *
              a ^ (2 * (m' + 2) + 1 - 2 * 1 - 1))
            = -((6 : ℤ) * (Nat.choose (2 * (m' + 2) + 1) 3 : ℤ)) *
                a ^ (2 * (m' + 2) + 1 - 2 * 1 - 1) := by ring
          _ = -(((2 * (m' + 2) + 1 : ℕ) : ℤ) * ((2 * (m' + 2) + 1 - 1 : ℕ) : ℤ) *
                ((2 * (m' + 2) + 1 - 2 : ℕ) : ℤ)) * a ^ (2 * (m' + 2) + 1 - 2 * 1 - 1) := by
              rw [hc3z]
          _ = -(2 ^ t : ℕ) * (((2 * (m' + 2) + 1 : ℕ) : ℤ) * (u : ℤ) *
                ((2 * (m' + 2) + 1 - 2 : ℕ) : ℤ) * a ^ (2 * (m' + 2) + 1 - 2 * 1 - 1)) := by
              rw [hpm]; ring
      have hodd_fac : Odd (((2 * (m' + 2) + 1 : ℕ) : ℤ) * (u : ℤ) *
          ((2 * (m' + 2) + 1 - 2 : ℕ) : ℤ) * a ^ (2 * (m' + 2) + 1 - 2 * 1 - 1)) := by
        apply Odd.mul
        · apply Odd.mul
          · apply Odd.mul
            · exact ⟨(m' + 2 : ℤ), by push_cast; ring⟩
            · exact_mod_cast hu_odd
          · exact ⟨(m' + 1 : ℤ), by omega⟩
        · exact ha_odd.pow
      rcases hodd_fac with ⟨v, hv⟩
      rw [hprod, hv]
      rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
      have hdiff : -(2 ^ t : ℕ) * (2 * v + 1) - (3 : ℤ) * -(2 ^ t : ℕ) =
          M * (1 - v) := by
        simp [M, pow_succ']; ring
      rw [hdiff]
      exact Int.mul_emod_right M (1 - v)
    refine int_modEq_of_coprime_mul hM_pos (by omega) ?_ ht1_mul
    have hm_nat : M.natAbs = 2 ^ (t + 1) := by simp [M]
    rw [hm_nat]
    exact Nat.Coprime.pow_left _ (by decide)
  have ht2_mod : (-2 : ℤ) ^ 2 * (Nat.choose (2 * (m' + 2) + 1) (2 * 2 + 1) : ℤ) *
      a ^ (2 * (m' + 2) + 1 - 2 * 2 - 1) ≡ (2 ^ t : ℕ) [ZMOD M] := by
    have ht2_mul : (15 : ℤ) * ((-2 : ℤ) ^ 2 * (Nat.choose (2 * (m' + 2) + 1) (2 * 2 + 1) : ℤ) *
        a ^ (2 * (m' + 2) + 1 - 2 * 2 - 1)) ≡ (15 : ℤ) * (2 ^ t : ℕ) [ZMOD M] := by
      have hc5 := choose_five_mul_120 (2 * (m' + 2) + 1) (by omega)
      have hc5z : (120 : ℤ) * (Nat.choose (2 * (m' + 2) + 1) 5 : ℤ) =
          ((2 * (m' + 2) + 1 : ℕ) : ℤ) * ((2 * (m' + 2) + 1 - 1 : ℕ) : ℤ) *
            ((2 * (m' + 2) + 1 - 2 : ℕ) : ℤ) * ((2 * (m' + 2) + 1 - 3 : ℕ) : ℤ) *
              ((2 * (m' + 2) + 1 - 4 : ℕ) : ℤ) := by
        exact_mod_cast hc5
      have h2m3 : 2 * (m' + 2) + 1 - 3 = 2 * ((2 * (m' + 2) + 1 - 3) / 2) := by omega
      have hhalf_odd : Odd ((2 * (m' + 2) + 1 - 3) / 2) := by
        rw [Nat.odd_iff]
        omega
      have hprod : (15 : ℤ) * ((-2 : ℤ) ^ 2 * (Nat.choose (2 * (m' + 2) + 1) (2 * 2 + 1) : ℤ) *
          a ^ (2 * (m' + 2) + 1 - 2 * 2 - 1)) =
          (2 ^ t : ℕ) * (((2 * (m' + 2) + 1 : ℕ) : ℤ) * (u : ℤ) *
            ((2 * (m' + 2) + 1 - 2 : ℕ) : ℤ) * (((2 * (m' + 2) + 1 - 3) / 2 : ℕ) : ℤ) *
              ((2 * (m' + 2) + 1 - 4 : ℕ) : ℤ) * a ^ (2 * (m' + 2) + 1 - 2 * 2 - 1)) := by
        have hpm : ((2 * (m' + 2) + 1 - 1 : ℕ) : ℤ) = (2 ^ t : ℕ) * (u : ℤ) := by
          exact_mod_cast hpm1
        have h3z : ((2 * (m' + 2) + 1 - 3 : ℕ) : ℤ) =
            2 * (((2 * (m' + 2) + 1 - 3) / 2 : ℕ) : ℤ) := by
          exact_mod_cast h2m3
        have h60 : (15 : ℤ) * ((-2 : ℤ) ^ 2 * (Nat.choose (2 * (m' + 2) + 1) (2 * 2 + 1) : ℤ)) =
            (60 : ℤ) * (Nat.choose (2 * (m' + 2) + 1) 5 : ℤ) := by ring
        calc (15 : ℤ) * ((-2 : ℤ) ^ 2 * (Nat.choose (2 * (m' + 2) + 1) (2 * 2 + 1) : ℤ) *
              a ^ (2 * (m' + 2) + 1 - 2 * 2 - 1))
            = (60 : ℤ) * (Nat.choose (2 * (m' + 2) + 1) 5 : ℤ) *
                a ^ (2 * (m' + 2) + 1 - 2 * 2 - 1) := by ring
          _ = (120 : ℤ) * (Nat.choose (2 * (m' + 2) + 1) 5 : ℤ) / 2 *
                a ^ (2 * (m' + 2) + 1 - 2 * 2 - 1) := by
              have hdiv2 : ((120 : ℤ) * (Nat.choose (2 * (m' + 2) + 1) 5 : ℤ)) / 2 =
                  (60 : ℤ) * (Nat.choose (2 * (m' + 2) + 1) 5 : ℤ) := by omega
              rw [hdiv2]
          _ = (((2 * (m' + 2) + 1 : ℕ) : ℤ) * ((2 * (m' + 2) + 1 - 1 : ℕ) : ℤ) *
                ((2 * (m' + 2) + 1 - 2 : ℕ) : ℤ) * ((2 * (m' + 2) + 1 - 3 : ℕ) : ℤ) *
                  ((2 * (m' + 2) + 1 - 4 : ℕ) : ℤ)) / 2 *
                a ^ (2 * (m' + 2) + 1 - 2 * 2 - 1) := by rw [hc5z]
          _ = (2 ^ t : ℕ) * (((2 * (m' + 2) + 1 : ℕ) : ℤ) * (u : ℤ) *
                ((2 * (m' + 2) + 1 - 2 : ℕ) : ℤ) * (((2 * (m' + 2) + 1 - 3) / 2 : ℕ) : ℤ) *
                  ((2 * (m' + 2) + 1 - 4 : ℕ) : ℤ) *
                a ^ (2 * (m' + 2) + 1 - 2 * 2 - 1)) := by
              rw [hpm, h3z]
              have hfac : ((2 * (m' + 2) + 1 : ℕ) : ℤ) * ((2 ^ t : ℕ) * (u : ℤ)) *
                  ((2 * (m' + 2) + 1 - 2 : ℕ) : ℤ) *
                  (2 * (((2 * (m' + 2) + 1 - 3) / 2 : ℕ) : ℤ)) *
                  ((2 * (m' + 2) + 1 - 4 : ℕ) : ℤ) =
                  2 * ((2 ^ t : ℕ) * (((2 * (m' + 2) + 1 : ℕ) : ℤ) * (u : ℤ) *
                    ((2 * (m' + 2) + 1 - 2 : ℕ) : ℤ) * (((2 * (m' + 2) + 1 - 3) / 2 : ℕ) : ℤ) *
                    ((2 * (m' + 2) + 1 - 4 : ℕ) : ℤ))) := by ring
              rw [hfac, Int.mul_ediv_cancel_left _ (by omega)]
              ring
      have hodd_fac : Odd (((2 * (m' + 2) + 1 : ℕ) : ℤ) * (u : ℤ) *
          ((2 * (m' + 2) + 1 - 2 : ℕ) : ℤ) * (((2 * (m' + 2) + 1 - 3) / 2 : ℕ) : ℤ) *
          ((2 * (m' + 2) + 1 - 4 : ℕ) : ℤ) * a ^ (2 * (m' + 2) + 1 - 2 * 2 - 1)) := by
        apply Odd.mul
        · apply Odd.mul
          · apply Odd.mul
            · apply Odd.mul
              · apply Odd.mul
                · exact ⟨(m' + 2 : ℤ), by push_cast; ring⟩
                · exact_mod_cast hu_odd
              · exact ⟨(m' + 1 : ℤ), by omega⟩
            · exact_mod_cast hhalf_odd
          · exact ⟨(m' : ℤ), by omega⟩
        · exact ha_odd.pow
      rcases hodd_fac with ⟨v, hv⟩
      rw [hprod, hv]
      rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
      have hdiff : (2 ^ t : ℕ) * (2 * v + 1) - (15 : ℤ) * (2 ^ t : ℕ) =
          M * (v - 7) := by
        simp [M, pow_succ']; ring
      rw [hdiff]
      exact Int.mul_emod_right M (v - 7)
    refine int_modEq_of_coprime_mul hM_pos (by omega) ?_ ht2_mul
    have hm_nat : M.natAbs = 2 ^ (t + 1) := by simp [M]
    rw [hm_nat]
    exact Nat.Coprime.pow_left _ (by decide)
  have hcomb : (1 : ℤ) ≡ (1 + (2 ^ t : ℕ)) + -(2 ^ t : ℕ) + (2 ^ t : ℕ) + 0 [ZMOD M] := by
    conv_lhs => rw [hsum]
    exact ((ht0.add ht1).add ht2_mod).add htail
  have hrhs_simp : (1 + (2 ^ t : ℕ) : ℤ) + -(2 ^ t : ℕ) + (2 ^ t : ℕ) + 0 = 1 + (2 ^ t : ℕ) := by
    ring
  rw [hrhs_simp] at hcomb
  have hdvd : M ∣ (2 ^ t : ℕ) := by
    have h := Int.modEq_iff_dvd.mp hcomb
    simpa using h
  have hle : M ≤ (2 ^ t : ℕ) := Int.le_of_dvd (by positivity) hdvd
  have hlt : (2 ^ t : ℕ) < 2 ^ (t + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hltz : ((2 ^ t : ℕ) : ℤ) < M := by dsimp [M]; exact_mod_cast hlt
  omega

/-! ### Part 4: Elementary Pell descent for x^2 - (a^2 + 2) y^2 = -2 -/

private lemma pell_pos_mod (A : ℕ) (hA : 1 ≤ A) :
    ∀ Y X : ℕ, (X : ℤ) ^ 2 - ((A : ℤ) ^ 2 + 2) * (Y : ℤ) ^ 2 = 1 →
      (X : ℤ) ≡ 1 [ZMOD (A : ℤ)] ∧ (Y : ℤ) ≡ 0 [ZMOD (A : ℤ)] := by
  intro Y
  induction Y using Nat.strong_induction_on with
  | h Y ih =>
    intro X hXY
    by_cases hY0 : Y = 0
    · subst hY0
      have hXsq : (X : ℤ) ^ 2 = 1 := by simpa using hXY
      have hX1 : X = 1 := by
        rcases sq_eq_one_iff.mp hXsq with h | h <;> omega
      subst hX1
      exact ⟨rfl, rfl⟩
    · have hYpos : 1 ≤ Y := Nat.pos_of_ne_zero hY0
      have hAY_lt_X : (A : ℤ) * Y < X := by nlinarith
      have hAY1_le_X : (A : ℤ) * Y + 1 ≤ X := by omega
      have hsq_le : ((A : ℤ) * Y + 1) ^ 2 ≤ (X : ℤ) ^ 2 := by nlinarith
      have hA_le_Y : (A : ℤ) ≤ Y := by nlinarith
      let X' : ℤ := ((A : ℤ) ^ 2 + 1) * X - A * ((A : ℤ) ^ 2 + 2) * Y
      let Y' : ℤ := ((A : ℤ) ^ 2 + 1) * Y - A * X
      have hY'0 : 0 ≤ Y' := by
        have hsq : ((A : ℤ) ^ 2 + 1) ^ 2 * (Y : ℤ) ^ 2 - (A : ℤ) ^ 2 * (X : ℤ) ^ 2 =
            (Y : ℤ) ^ 2 - (A : ℤ) ^ 2 := by
          linear_combination -((A : ℤ) ^ 2) * hXY
        have hnn : 0 ≤ ((A : ℤ) ^ 2 + 1) ^ 2 * (Y : ℤ) ^ 2 - (A : ℤ) ^ 2 * (X : ℤ) ^ 2 := by
          nlinarith
        have hsumpos : 0 < ((A : ℤ) ^ 2 + 1) * Y + A * X := by nlinarith
        nlinarith
      have hY'_lt : Y' < Y := by
        have hmul : (A : ℤ) ^ 2 * Y < A * X := by nlinarith
        linarith
      have hX'0 : 0 ≤ X' := by
        have hsq : ((A : ℤ) ^ 2 + 1) ^ 2 * (X : ℤ) ^ 2 -
            (A * ((A : ℤ) ^ 2 + 2)) ^ 2 * (Y : ℤ) ^ 2 =
            ((A : ℤ) ^ 2 + 2) * (Y : ℤ) ^ 2 + ((A : ℤ) ^ 2 + 1) ^ 2 := by
          linear_combination ((A : ℤ) ^ 2 + 1) ^ 2 * hXY
        have hpos : 0 < ((A : ℤ) ^ 2 + 1) * X + A * ((A : ℤ) ^ 2 + 2) * Y := by nlinarith
        nlinarith
      have hXY' : X' ^ 2 - ((A : ℤ) ^ 2 + 2) * Y' ^ 2 = 1 := by
        linear_combination hXY
      have hih := ih Y'.toNat (by omega) X'.toNat (by
        rw [Int.toNat_of_nonneg hX'0, Int.toNat_of_nonneg hY'0]
        exact hXY')
      rw [Int.toNat_of_nonneg hX'0, Int.toNat_of_nonneg hY'0] at hih
      have hX_rec : (X : ℤ) = ((A : ℤ) ^ 2 + 1) * X' + A * ((A : ℤ) ^ 2 + 2) * Y' := by
        dsimp [X', Y']; ring
      have hY_rec : (Y : ℤ) = A * X' + ((A : ℤ) ^ 2 + 1) * Y' := by
        dsimp [X', Y']; ring
      constructor
      · rw [hX_rec]
        have hA1 : ((A : ℤ) ^ 2 + 1) ≡ 1 [ZMOD A] := by
          rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
          have : (A : ℤ) ^ 2 + 1 - 1 = A * A := by ring
          rw [this]
          exact Int.mul_emod_right A A
        have hA2 : (A : ℤ) * ((A : ℤ) ^ 2 + 2) ≡ 0 [ZMOD A] := by
          rw [Int.ModEq, Int.zero_emod]
          exact Int.mul_emod_right A _
        simpa using (hA1.mul hih.1).add (hA2.mul hih.2)
      · rw [hY_rec]
        have hA0 : (A : ℤ) ≡ 0 [ZMOD A] := by
          rw [Int.ModEq, Int.zero_emod]
          exact @Int.emod_self A
        have hA1 : ((A : ℤ) ^ 2 + 1) ≡ 1 [ZMOD A] := by
          rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
          have : (A : ℤ) ^ 2 + 1 - 1 = A * A := by ring
          rw [this]
          exact Int.mul_emod_right A A
        simpa using (hA0.mul hih.1).add (hA1.mul hih.2)

private lemma pell_neg2_mod {A X Y : ℕ} (hA : 1 ≤ A)
    (h : (X : ℤ) ^ 2 - ((A : ℤ) ^ 2 + 2) * (Y : ℤ) ^ 2 = -2) :
    (Y : ℤ) ≡ 1 [ZMOD (A : ℤ)] := by
  by_cases hY0 : Y = 0
  · subst hY0; simp at h; exfalso; nlinarith [sq_nonneg (X : ℤ)]
  by_cases hY1 : Y = 1
  · subst hY1; rfl
  have hY2 : 2 ≤ Y := by omega
  have hAY_lt_X : (A : ℤ) * Y < X := by nlinarith
  have hAX_lt : (A : ℤ) * X < ((A : ℤ) ^ 2 + 2) * Y := by
    have hdiff : (((A : ℤ) ^ 2 + 2) * Y) ^ 2 - ((A : ℤ) * X) ^ 2 =
        2 * ((A : ℤ) ^ 2 + 2) * Y ^ 2 + 2 * A ^ 2 := by
      linear_combination -((A : ℤ) ^ 2) * h
    have hpos : 0 < ((A : ℤ) ^ 2 + 2) * Y + A * X := by nlinarith
    nlinarith
  have hpar1 : (2 : ℤ) ∣ (X : ℤ) - A * Y := by
    have hfac : ((X : ℤ) - A * Y) * ((X : ℤ) + A * Y) = 2 * ((Y : ℤ) ^ 2 - 1) := by
      linear_combination h
    have hprod2 : (((X : ℤ) - A * Y) * ((X : ℤ) + A * Y)) % 2 = 0 := by
      rw [hfac]; omega
    rcases Int.emod_two_eq_zero_or_one ((X : ℤ) - A * Y) with h0 | h1
    · exact Int.dvd_of_emod_eq_zero h0
    · exfalso
      have h1' : ((X : ℤ) + A * Y) % 2 = 1 := by omega
      rw [Int.mul_emod, h1, h1'] at hprod2
      simp at hprod2
  have hpar2 : (2 : ℤ) ∣ ((A : ℤ) ^ 2 + 2) * Y - A * X := by
    rcases hpar1 with ⟨k, hk⟩
    refine ⟨Y - A * k, ?_⟩
    rw [show (X : ℤ) = A * Y + 2 * k by linarith]
    ring
  rcases hpar1 with ⟨v, hv⟩
  rcases hpar2 with ⟨u, hu⟩
  have hu0 : 0 ≤ u := by linarith
  have hv0 : 0 ≤ v := by linarith
  have huv : u ^ 2 - ((A : ℤ) ^ 2 + 2) * v ^ 2 = 1 := by
    have h4 : (2 * u) ^ 2 - ((A : ℤ) ^ 2 + 2) * (2 * v) ^ 2 = 4 := by
      rw [← hu, ← hv]
      linear_combination -2 * h
    linarith
  have hpu := (pell_pos_mod A hA v.toNat u.toNat (by
    rw [Int.toNat_of_nonneg hu0, Int.toNat_of_nonneg hv0]
    exact huv)).1
  rw [Int.toNat_of_nonneg hu0] at hpu
  have hY_eq : (Y : ℤ) = u + (A : ℤ) * v := by
    have h2Y : 2 * (Y : ℤ) = 2 * (u + (A : ℤ) * v) := by
      linear_combination hu + (A : ℤ) * hv
    omega
  rw [hY_eq]
  have hAv : (A : ℤ) * v ≡ 0 [ZMOD A] := by
    rw [Int.ModEq, Int.zero_emod]
    exact Int.mul_emod_right A v
  simpa using hpu.add hAv

private lemma a_sq_eq_one {x y p : ℕ} {a : ℤ} (ha_odd : Odd a) (hp5 : 5 ≤ p)
    (hp3 : p % 4 = 3) (heq : x ^ 2 + 2 = y ^ p) (hy : (y : ℤ) = a ^ 2 + 2)
    (hsum : (1 : ℤ) = ∑ j ∈ Finset.range ((p + 1) / 2),
      (-2 : ℤ) ^ j * (Nat.choose p (2 * j + 1) : ℤ) * a ^ (p - 2 * j - 1)) :
    a = 1 ∨ a = -1 := by
  let A : ℕ := a.natAbs
  have hA_odd : Odd A := Int.natAbs_odd.mpr ha_odd
  have hA_pos : 1 ≤ A := by
    rcases hA_odd with ⟨r, hr⟩
    omega
  have hA_sq : (A : ℤ) ^ 2 = a ^ 2 := Int.natAbs_sq a
  let k : ℕ := (p - 1) / 2
  have hk_odd : Odd k := by
    rw [Nat.odd_iff]
    omega
  have hp_eq : p = 2 * k + 1 := by omega
  have hpell : (x : ℤ) ^ 2 - ((A : ℤ) ^ 2 + 2) * ((y ^ k : ℕ) : ℤ) ^ 2 = -2 := by
    have hpow_y : (y : ℤ) ^ p = (y : ℤ) * ((y ^ k : ℕ) : ℤ) ^ 2 := by
      push_cast
      rw [← pow_mul, ← pow_succ', show k * 2 + 1 = p by omega]
    have hyA : (y : ℤ) = (A : ℤ) ^ 2 + 2 := by rw [hA_sq]; exact hy
    zify at heq
    have hx2 : (x : ℤ) ^ 2 = (y : ℤ) ^ p - 2 := by linarith
    rw [hx2, hpow_y, hyA]
    ring
  have hyk_mod : ((y ^ k : ℕ) : ℤ) ≡ 1 [ZMOD (A : ℤ)] := pell_neg2_mod hA_pos hpell
  have hy_mod : (y : ℤ) ≡ 2 [ZMOD (A : ℤ)] := by
    rw [hy, ← hA_sq, Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have : (A : ℤ) ^ 2 + 2 - 2 = A * A := by ring
    rw [this]
    exact Int.mul_emod_right A A
  have h2k_mod : (2 : ℤ) ^ k ≡ 1 [ZMOD (A : ℤ)] := by
    have h1 : (y : ℤ) ^ k ≡ (2 : ℤ) ^ k [ZMOD (A : ℤ)] := hy_mod.pow k
    have h2 : (y : ℤ) ^ k ≡ 1 [ZMOD (A : ℤ)] := by simpa using hyk_mod
    exact h1.symm.trans h2
  have hsum_mod : (1 : ℤ) ≡ -(2 : ℤ) ^ k [ZMOD (A : ℤ)] := by
    have hhalf : (p + 1) / 2 = k + 1 := by omega
    rw [hhalf, Finset.sum_range_succ] at hsum
    have hinit : (∑ j ∈ Finset.range k,
        (-2 : ℤ) ^ j * (Nat.choose p (2 * j + 1) : ℤ) * a ^ (p - 2 * j - 1)) ≡
        0 [ZMOD (A : ℤ)] := by
      rw [Int.ModEq, Int.zero_emod]
      apply Int.emod_eq_zero_of_dvd
      refine Finset.dvd_sum fun j hj => ?_
      have hjlt : j < k := Finset.mem_range.mp hj
      have hexp : 1 ≤ p - 2 * j - 1 := by omega
      have hAa : (A : ℤ) ∣ a := Int.natAbs_dvd.mpr dvd_rfl
      exact dvd_mul_of_dvd_right (dvd_trans hAa (dvd_pow_self a (by omega))) _
    have hlast : (-2 : ℤ) ^ k * (Nat.choose p (2 * k + 1) : ℤ) * a ^ (p - 2 * k - 1) =
        -(2 : ℤ) ^ k := by
      rw [← hp_eq, Nat.choose_self, show p - 2 * k - 1 = 0 by omega]
      rw [show (-2 : ℤ) = (-1) * 2 by ring, mul_pow, hk_odd.neg_one_pow]
      simp
    rw [hsum, hlast]
    have hadd := hinit.add (Int.ModEq.refl (-(2 : ℤ) ^ k))
    simpa using hadd
  have hdvd2 : (A : ℤ) ∣ 2 := by
    have hneg : -(1 : ℤ) ≡ (2 : ℤ) ^ k [ZMOD (A : ℤ)] := by
      simpa using hsum_mod.neg
    have hneg2 : (A : ℤ) ∣ -2 := by
      simpa using Int.modEq_iff_dvd.mp (h2k_mod.symm.trans hneg.symm)
    exact dvd_neg.mp hneg2
  have hdvd2_nat : A ∣ 2 := Int.natCast_dvd_natCast.mp hdvd2
  have hA1 : A = 1 := by
    have hle : A ≤ 2 := Nat.le_of_dvd (by omega) hdvd2_nat
    rcases hA_odd with ⟨r, hr⟩
    omega
  have : a.natAbs = 1 := hA1
  omega

/-! ### Part 5: 2-adic expansion of (1 + sqrt(-2))^p and contradiction -/

private lemma beta_pow_two_pow (m : ℕ) (hm : 2 ≤ m) :
    ∃ μ : R2, (⟨1, 1⟩ : R2) ^ (2 ^ m) =
      1 + (2 ^ m : ℤ) * (1 + (⟨1, 1⟩ : R2)) + (2 ^ (m + 1) : ℤ) * μ := by
  let β : R2 := ⟨1, 1⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  induction k with
  | zero =>
    refine ⟨⟨-2, -1⟩, ?_⟩
    apply Zsqrtd.ext <;> simp [pow_succ]
  | succ k ih =>
    obtain ⟨μ, hμ⟩ := ih (by omega)
    let μ' : R2 :=
      (2 ^ k : ℤ) * (1 + β) ^ 2 + μ + (2 ^ (k + 2) : ℤ) * μ ^ 2 +
        (2 ^ (k + 2) : ℤ) * (1 + β) * μ
    refine ⟨μ', ?_⟩
    rw [show 2 ^ (k + 1 + 2) = 2 ^ (k + 2) * 2 by ring, pow_mul, hμ]
    dsimp [μ']
    push_cast
    simp only [pow_add, pow_one]
    ring

private lemma one_add_two_pow_mul_pow (t : ℕ) (ht : 2 ≤ t) (μ : R2) (k : ℕ) :
    ∃ ν : R2, (1 + (2 ^ t : ℤ) * (1 + (⟨1, 1⟩ : R2)) + (2 ^ (t + 1) : ℤ) * μ) ^ k =
      1 + (k : ℤ) * (2 ^ t : ℤ) * (1 + (⟨1, 1⟩ : R2)) + (2 ^ (t + 1) : ℤ) * ν := by
  let β : R2 := ⟨1, 1⟩
  let base : R2 := 1 + (2 ^ t : ℤ) * (1 + β) + (2 ^ (t + 1) : ℤ) * μ
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    simp
  | succ k ih =>
    obtain ⟨ν, hν⟩ := ih
    let ν' : R2 :=
      ν + μ + (k : ℤ) * (2 ^ (t - 1) : ℤ) * (1 + β) ^ 2 +
        (k : ℤ) * (2 ^ t : ℤ) * (1 + β) * μ +
        (2 ^ t : ℤ) * (1 + β) * ν +
        (2 ^ (t + 1) : ℤ) * μ * ν
    refine ⟨ν', ?_⟩
    rw [pow_succ, hν]
    have hsplit : (2 : R2) ^ t = 2 * (2 : R2) ^ (t - 1) := by
      rw [← pow_succ', show t - 1 + 1 = t by omega]
    have hsplit1 : (2 : R2) ^ (t + 1) = 2 * (2 : R2) ^ t := by rw [pow_succ']
    dsimp [ν']
    push_cast
    rw [hsplit1, hsplit]
    ring

private lemma beta_pow_two_pow_mul_odd (t u : ℕ) (ht : 2 ≤ t) (hu : Odd u) :
    ∃ ν : R2, (⟨1, 1⟩ : R2) ^ (2 ^ t * u) =
      1 + (2 ^ t : ℤ) * (1 + (⟨1, 1⟩ : R2)) + (2 ^ (t + 1) : ℤ) * ν := by
  obtain ⟨μ, hμ⟩ := beta_pow_two_pow t ht
  obtain ⟨ν, hν⟩ := one_add_two_pow_mul_pow t ht μ u
  rcases hu with ⟨s, rfl⟩
  refine ⟨ν + (s : ℤ) * (1 + (⟨1, 1⟩ : R2)), ?_⟩
  rw [pow_mul, hμ, hν]
  push_cast
  rw [show (2 : R2) ^ (t + 1) = 2 * (2 : R2) ^ t by rw [pow_succ']]
  ring

private lemma beta_pow_im_eq_one {x p : ℕ} {a : ℤ} (hp_odd : Odd p) (ha : a = 1 ∨ a = -1)
    (hpow : (⟨a, 1⟩ : R2) ^ p = ⟨(x : ℤ), 1⟩) :
    ((⟨1, 1⟩ : R2) ^ p).im = 1 := by
  rcases ha with rfl | rfl
  · rw [hpow]
  · have hneg : (⟨-1, 1⟩ : R2) = -star (⟨1, 1⟩ : R2) := by
      apply Zsqrtd.ext <;> simp
    have hpow2 : (⟨-1, 1⟩ : R2) ^ p = -star ((⟨1, 1⟩ : R2) ^ p) := by
      rw [hneg, hp_odd.neg_pow, star_pow]
    have him : ∀ z : R2, (-star z).im = z.im := fun z => by simp
    rw [← him ((⟨1, 1⟩ : R2) ^ p), ← hpow2, hpow]

private lemma p_sub_three_contradiction {p : ℕ} (hp5 : 5 ≤ p) (hp3 : p % 4 = 3)
    (hbeta : ((⟨1, 1⟩ : R2) ^ p).im = 1) : False := by
  have hp7 : 7 ≤ p := by omega
  obtain ⟨t, u, hu_odd, hpm3⟩ := two_pow_mul_odd (p - 3) (by omega)
  have ht2 : 2 ≤ t := by
    have h4 : 4 ∣ p - 3 := by omega
    rw [hpm3] at h4
    rcases hu_odd with ⟨r, hr⟩
    by_contra ht1
    interval_cases t <;> omega
  obtain ⟨ν, hν⟩ := beta_pow_two_pow_mul_odd t u ht2 hu_odd
  let β : R2 := ⟨1, 1⟩
  have hb3 : β ^ 3 = -6 + β := by
    apply Zsqrtd.ext <;> simp [β, pow_succ]
  set K : ℤ := 2 ^ t
  set K2 : ℤ := 2 ^ (t + 1)
  have hbp : β ^ p = (-6 + β) * (1 + (K : R2) * (1 + β) + (K2 : R2) * ν) := by
    rw [show p = 3 + 2 ^ t * u by omega, pow_add, hb3, hν]
  have him_expr : (β ^ p).im = 1 - 3 * K + K2 * ((-6 + β) * ν).im := by
    rw [hbp]
    have h1 : ((-6 + β) * (1 + (K : R2) * (1 + β))).im = 1 - 3 * K := by
      simp [β]; ring
    have h2 : ((-6 + β) * ((K2 : R2) * ν)).im = K2 * ((-6 + β) * ν).im := by
      rw [mul_left_comm]
      simp
    rw [mul_add]
    simp [h1, h2]
  have heq_im : (1 : ℤ) = 1 + K + K2 * (((-6 + β) * ν).im - 2) := by
    have heq1 : (β ^ p).im = 1 := hbeta
    rw [him_expr] at heq1
    have hexp : K2 = 2 * K := by dsimp [K, K2]; rw [pow_succ']
    linarith
  have hdvd : K2 ∣ K := ⟨2 - ((-6 + β) * ν).im, by linarith⟩
  have hle : K2 ≤ K := Int.le_of_dvd (by dsimp [K]; positivity) hdvd
  have hlt : K < K2 := by
    dsimp [K, K2]
    have : (2 : ℤ) ^ t * 1 < (2 : ℤ) ^ t * 2 :=
      Int.mul_lt_mul_of_pos_left (by omega) (by positivity)
    simp [pow_succ']
  omega

theorem OMA.solution : OMA.R_oeis_a376562_R1.H2 := by
  intro x y p hp hp5 heq
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨a, ha_odd, hpow, hy, hsum⟩ := b_eq_one_and_sum hp_odd hp5 heq
  have hp3 : p % 4 = 3 := p_mod_four_eq_three hp5 hp_odd ha_odd hsum
  have ha1 : a = 1 ∨ a = -1 := a_sq_eq_one ha_odd hp5 hp3 heq hy hsum
  have hbeta : ((⟨1, 1⟩ : R2) ^ p).im = 1 := beta_pow_im_eq_one hp_odd ha1 hpow
  exact p_sub_three_contradiction hp5 hp3 hbeta
