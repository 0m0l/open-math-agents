import OMAStatements.S_arxiv_2312_13914

private lemma exists_sq_of_coprime_mul_eq_sq {a b c : ℕ} (hcop : Nat.Coprime a b)
    (hmul : a * b = c ^ 2) : ∃ u v : ℕ, a = u ^ 2 ∧ b = v ^ 2 := by
  have hunit1 : IsUnit (gcd a b) := by
    change IsUnit (Nat.gcd a b)
    rw [hcop.gcd_eq_one]
    exact isUnit_one
  have hunit2 : IsUnit (gcd b a) := by
    change IsUnit (Nat.gcd b a)
    rw [hcop.symm.gcd_eq_one]
    exact isUnit_one
  obtain ⟨u, hu⟩ := exists_associated_pow_of_mul_eq_pow hunit1 hmul
  obtain ⟨v, hv⟩ := exists_associated_pow_of_mul_eq_pow hunit2 (by rw [mul_comm]; exact hmul)
  exact ⟨u, v, (associated_iff_eq.mp hu).symm, (associated_iff_eq.mp hv).symm⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_13914.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z hxyz hprim
    have hnat : x.natAbs * y.natAbs = z.natAbs ^ 2 := by
      zify
      rw [← abs_mul, sq_abs, hxyz, abs_of_nonneg (sq_nonneg z)]
    have hcop_nat : Nat.Coprime x.natAbs y.natAbs := by
      set g := Nat.gcd x.natAbs y.natAbs
      have hgx : g ∣ x.natAbs := Nat.gcd_dvd_left _ _
      have hgy : g ∣ y.natAbs := Nat.gcd_dvd_right _ _
      have hgz2 : g ^ 2 ∣ z.natAbs ^ 2 := by
        rw [← hnat, sq]
        exact mul_dvd_mul hgx hgy
      have hgz : g ∣ z.natAbs := (Nat.pow_dvd_pow_iff (by norm_num)).mp hgz2
      have hu : IsUnit (g : ℤ) :=
        hprim g (Int.natCast_dvd.mpr hgx) (Int.natCast_dvd.mpr hgy) (Int.natCast_dvd.mpr hgz)
      simpa [Int.isUnit_iff_natAbs_eq] using hu
    obtain ⟨u0, v0, hu0, hv0⟩ := exists_sq_of_coprime_mul_eq_sq hcop_nat hnat
    have hz_abs : z.natAbs = u0 * v0 := by
      have hsq : z.natAbs ^ 2 = (u0 * v0) ^ 2 := by
        rw [← hnat, hu0, hv0, mul_pow]
      exact (Nat.pow_left_inj (by norm_num)).mp hsq
    have hcop_uv0 : Nat.Coprime u0 v0 := by
      have hcop_sq : Nat.Coprime (u0 ^ 2) (v0 ^ 2) := hu0 ▸ hv0 ▸ hcop_nat
      exact (Nat.coprime_pow_left_iff (by norm_num) _ _).mp
        ((Nat.coprime_pow_right_iff (by norm_num) _ _).mp hcop_sq)
    have hcop_int : ∀ s : ℤ, (s = 1 ∨ s = -1) → IsCoprime (u0 : ℤ) (s * v0) := by
      intro s hs
      have hbase : IsCoprime (u0 : ℤ) (v0 : ℤ) := by
        exact_mod_cast hcop_uv0
      rcases hs with rfl | rfl
      · simpa using hbase
      · simpa using hbase.neg_right
    have hε : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ x = ε * (u0 : ℤ) ^ 2 ∧ y = ε * (v0 : ℤ) ^ 2 := by
      have hx_pm : x = (u0 : ℤ) ^ 2 ∨ x = -((u0 : ℤ) ^ 2) := by
        have h : |x| = (u0 : ℤ) ^ 2 := by rw [← Int.natCast_natAbs, hu0]; push_cast; rfl
        rcases eq_or_eq_neg_of_abs_eq (by linarith [sq_nonneg (u0 : ℤ)] : |x| = (u0 : ℤ) ^ 2) with h1 | h2
        · exact Or.inl h1
        · exact Or.inr h2
      have hy_pm : y = (v0 : ℤ) ^ 2 ∨ y = -((v0 : ℤ) ^ 2) := by
        have h : |y| = (v0 : ℤ) ^ 2 := by rw [← Int.natCast_natAbs, hv0]; push_cast; rfl
        rcases eq_or_eq_neg_of_abs_eq (by linarith [sq_nonneg (v0 : ℤ)] : |y| = (v0 : ℤ) ^ 2) with h1 | h2
        · exact Or.inl h1
        · exact Or.inr h2
      rcases hx_pm with hx1 | hx2 <;> rcases hy_pm with hy1 | hy2
      · exact ⟨1, Or.inl rfl, by linarith, by linarith⟩
      · have hprod : x * y ≤ 0 := by
          rw [hx1, hy2]
          nlinarith [sq_nonneg (u0 : ℤ), sq_nonneg (v0 : ℤ)]
        have hprod0 : x * y = 0 := le_antisymm hprod (hxyz ▸ sq_nonneg z)
        rcases mul_eq_zero.mp hprod0 with hx0 | hy0
        · refine ⟨-1, Or.inr rfl, ?_, by linarith⟩
          have hu_zero : (u0 : ℤ) ^ 2 = 0 := by linarith
          linarith
        · refine ⟨1, Or.inl rfl, by linarith, ?_⟩
          have hv_zero : (v0 : ℤ) ^ 2 = 0 := by linarith
          linarith
      · have hprod : x * y ≤ 0 := by
          rw [hx2, hy1]
          nlinarith [sq_nonneg (u0 : ℤ), sq_nonneg (v0 : ℤ)]
        have hprod0 : x * y = 0 := le_antisymm hprod (hxyz ▸ sq_nonneg z)
        rcases mul_eq_zero.mp hprod0 with hx0 | hy0
        · refine ⟨1, Or.inl rfl, ?_, by linarith⟩
          have hu_zero : (u0 : ℤ) ^ 2 = 0 := by linarith
          linarith
        · refine ⟨-1, Or.inr rfl, by linarith, ?_⟩
          have hv_zero : (v0 : ℤ) ^ 2 = 0 := by linarith
          linarith
      · exact ⟨-1, Or.inr rfl, by linarith, by linarith⟩
    obtain ⟨ε, hε1, hx_eq, hy_eq⟩ := hε
    have hz_pm : z = (u0 : ℤ) * v0 ∨ z = -((u0 : ℤ) * v0) := by
      have h : |z| = (u0 : ℤ) * v0 := by rw [← Int.natCast_natAbs, hz_abs]; push_cast; rfl
      exact eq_or_eq_neg_of_abs_eq h
    rcases hz_pm with hz1 | hz2
    · exact ⟨ε, u0, v0, hε1, hcop_int 1 (Or.inl rfl) |> fun h => by simpa using h, hx_eq, hy_eq, hz1⟩
    · refine ⟨ε, u0, -(v0 : ℤ), hε1, hcop_int (-1) (Or.inr rfl) |> fun h => by simpa using h,
        hx_eq, ?_, ?_⟩
      · rw [neg_sq]; exact hy_eq
      · linarith
  · intro ε u v hε hcop
    constructor
    · rcases hε with rfl | rfl <;> ring
    · intro d hdx hdy _hdz
      have hdu2 : d ∣ u ^ 2 := by
        rcases hε with rfl | rfl
        · simpa using hdx
        · simpa using dvd_neg.mpr hdx
      have hdv2 : d ∣ v ^ 2 := by
        rcases hε with rfl | rfl
        · simpa using hdy
        · simpa using dvd_neg.mpr hdy
      have hcop2 : IsCoprime (u ^ 2) (v ^ 2) := (hcop.pow_left).pow_right
      obtain ⟨a, b, hab⟩ := hcop2
      exact isUnit_of_dvd_one (hab ▸ dvd_add (dvd_mul_of_dvd_right hdu2 a) (dvd_mul_of_dvd_right hdv2 b))
  · intro ε u v ε' u' v' hε hε' hcop hcop' hu hv huv
    have hnot0 : u ≠ 0 ∨ v ≠ 0 := by
      by_contra h
      push Not at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨a, b, hab⟩ := hcop
      norm_num at hab
    have hε_eq : ε = ε' := by
      rcases hnot0 with hu0 | hv0
      · have hpos : 0 < u ^ 2 := sq_pos_of_ne_zero hu0
        rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;>
          first | rfl | nlinarith [sq_nonneg u']
      · have hpos : 0 < v ^ 2 := sq_pos_of_ne_zero hv0
        rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;>
          first | rfl | nlinarith [sq_nonneg v']
    subst hε_eq
    have hu2 : u' ^ 2 = u ^ 2 := by
      rcases hε with rfl | rfl <;> linarith
    have hv2 : v' ^ 2 = v ^ 2 := by
      rcases hε with rfl | rfl <;> linarith
    refine ⟨rfl, ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu2 with hu_eq | hu_neg <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv2 with hv_eq | hv_neg
    · exact Or.inl ⟨hu_eq, hv_eq⟩
    · rw [hu_eq, hv_neg] at huv
      have h0 : u * v = 0 := by linarith
      rcases mul_eq_zero.mp h0 with rfl | rfl
      · exact Or.inr ⟨by linarith, hv_neg⟩
      · exact Or.inl ⟨hu_eq, by linarith⟩
    · rw [hu_neg, hv_eq] at huv
      have h0 : u * v = 0 := by linarith
      rcases mul_eq_zero.mp h0 with rfl | rfl
      · exact Or.inl ⟨by linarith, hv_eq⟩
      · exact Or.inr ⟨hu_neg, by linarith⟩
    · exact Or.inr ⟨hu_neg, hv_neg⟩
