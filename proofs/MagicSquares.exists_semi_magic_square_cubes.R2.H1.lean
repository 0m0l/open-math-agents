import OMAReductions.R_MagicSquares_exists_semi_magic_square_cubes_R2

-- Step MagicSquares.exists_semi_magic_square_cubes.R2.H1: hypothesis H1 of reduction MagicSquares.exists_semi_magic_square_cubes.R2
-- Credit: @bravehon8690
-- H1 := ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →     a ^ 3 + c ^ 3 = b ^ 3 + b ^ 3 → a = b

open NumberField IsCyclotomicExtension

private lemma cube_pos_of_pos {x : ℤ} (h : 0 < x ^ 3) : 0 < x := by
  by_contra hle
  push Not at hle
  have h1 : x ^ 3 ≤ 0 := by
    have : x ^ 3 = x ^ 2 * x := by ring
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) hle
  linarith

private lemma cube_inj_int {x y : ℤ} (h : x ^ 3 = y ^ 3) : x = y := by
  have hsub : (x - y) * (x ^ 2 + x * y + y ^ 2) = 0 := by linarith
  rcases mul_eq_zero.mp hsub with h1 | h2
  · linarith
  · have : (2 * x + y) ^ 2 + 3 * y ^ 2 = 0 := by linarith
    have hy : y = 0 := by nlinarith [sq_nonneg (2 * x + y), sq_nonneg y]
    subst hy; nlinarith [sq_nonneg x]

private lemma cube_lt_cube_int {x y : ℤ} (h : x ^ 3 < y ^ 3) : x < y := by
  by_contra hle
  push_neg at hle
  have : y ^ 3 ≤ x ^ 3 := by
    have hsub : x ^ 3 - y ^ 3 = (x - y) * (x ^ 2 + x * y + y ^ 2) := by ring
    have hnn : 0 ≤ x ^ 2 + x * y + y ^ 2 := by
      have : 4 * (x ^ 2 + x * y + y ^ 2) = (2 * x + y) ^ 2 + 3 * y ^ 2 := by ring
      nlinarith [sq_nonneg (2 * x + y), sq_nonneg y]
    linarith [mul_nonneg (sub_nonneg.mpr hle) hnn]
  linarith

private lemma isCoprime_of_dvd_l {R : Type*} [CommRing R] {a b c : R}
    (h : IsCoprime a b) (hd : c ∣ a) : IsCoprime c b := by
  obtain ⟨k, rfl⟩ := hd
  obtain ⟨r, s, hrs⟩ := h
  exact ⟨r * k, s, by linear_combination hrs⟩

private lemma exists_cube_of_mul_eq_cube_int {a b c : ℤ} (hcop : IsCoprime a b)
    (h : a * b = c ^ 3) : ∃ r : ℤ, a = r ^ 3 := by
  obtain ⟨r, hr⟩ := exists_associated_pow_of_mul_eq_pow' hcop h
  rcases Int.associated_iff.mp hr with heq | heq
  · exact ⟨r, heq.symm⟩
  · exact ⟨-r, by linarith⟩

private lemma exists_cube_of_mul3_eq_cube_int {a b c d : ℤ}
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (h : a * b * c = d ^ 3) :
    ∃ r s t : ℤ, a = r ^ 3 ∧ b = s ^ 3 ∧ c = t ^ 3 := by
  have ha := exists_cube_of_mul_eq_cube_int (hab.mul_right hac) (by linarith : a * (b * c) = d ^ 3)
  have hb := exists_cube_of_mul_eq_cube_int (hab.symm.mul_right hbc) (by linarith : b * (a * c) = d ^ 3)
  have hc := exists_cube_of_mul_eq_cube_int (hac.symm.mul_right hbc.symm) (by linarith : c * (a * b) = d ^ 3)
  obtain ⟨r, hr⟩ := ha
  obtain ⟨s, hs⟩ := hb
  obtain ⟨t, ht⟩ := hc
  exact ⟨r, s, t, hr, hs, ht⟩

private lemma eisen_param {u v z : ℤ} (heq : u ^ 2 + 3 * v ^ 2 = z ^ 3)
    (hcop : IsCoprime u v) (hodd : ¬ 2 ∣ z) (h3 : ¬ 3 ∣ u) :
    ∃ p q : ℤ, u = p * (p ^ 2 - 9 * q ^ 2) ∧ v = 3 * q * (p ^ 2 - q ^ 2) := by
  let K := CyclotomicField 3 ℚ
  have : NumberField K := inferInstance
  have : IsCyclotomicExtension {3} ℚ K := CyclotomicField.isCyclotomicExtension 3 ℚ
  have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta 3 ℚ K) 3 :=
    IsCyclotomicExtension.zeta_spec 3 ℚ K
  have : IsPrincipalIdealRing (𝓞 K) := IsCyclotomicExtension.Rat.three_pid K
  let η : 𝓞 K := hζ.toInteger
  let ηu := (IsPrimitiveRoot.isUnit hζ.toInteger_isPrimitiveRoot (by decide)).unit
  have hη_coe : (ηu : 𝓞 K) = η := rfl
  have hη3 : η ^ 3 = 1 := hζ.toInteger_cube_eq_one
  have hη2 : η ^ 2 = -η - 1 := IsCyclotomicExtension.Rat.Three.eta_sq hζ
  let s : 𝓞 K := 2 * η + 1
  have hs2 : s ^ 2 = -3 := by
    dsimp [s]
    calc (2 * η + 1) ^ 2 = 4 * η ^ 2 + 4 * η + 1 := by ring
      _ = 4 * (-η - 1) + 4 * η + 1 := by rw [hη2]
      _ = -3 := by ring
  let α : 𝓞 K := (u : 𝓞 K) + (v : 𝓞 K) * s
  let β : 𝓞 K := (u : 𝓞 K) - (v : 𝓞 K) * s
  have hαβ : α * β = (z : 𝓞 K) ^ 3 := by
    dsimp [α, β]
    calc ((u : 𝓞 K) + (v : 𝓞 K) * s) * ((u : 𝓞 K) - (v : 𝓞 K) * s)
        = (u : 𝓞 K) ^ 2 - (v : 𝓞 K) ^ 2 * s ^ 2 := by ring
      _ = (u : 𝓞 K) ^ 2 - (v : 𝓞 K) ^ 2 * (-3) := by rw [hs2]
      _ = (u : 𝓞 K) ^ 2 + 3 * (v : 𝓞 K) ^ 2 := by ring
      _ = ((u ^ 2 + 3 * v ^ 2 : ℤ) : 𝓞 K) := by push_cast; ring
      _ = ((z ^ 3 : ℤ) : 𝓞 K) := by rw [heq]
      _ = (z : 𝓞 K) ^ 3 := by push_cast; ring
  -- Lift coprimality from ℤ to 𝓞 K
  have hc2z : IsCoprime (2 : 𝓞 K) (z : 𝓞 K) := by
    have hz : IsCoprime (2 : ℤ) z := (Int.prime_two.coprime_iff_not_dvd).mpr hodd
    simpa using hz.map (Int.castRingHom (𝓞 K))
  have hcuv : IsCoprime (u : 𝓞 K) (v : 𝓞 K) := by
    simpa using hcop.map (Int.castRingHom (𝓞 K))
  have hcu3 : IsCoprime (u : 𝓞 K) (3 : 𝓞 K) := by
    have hu3 : IsCoprime (3 : ℤ) u := (Int.prime_three.coprime_iff_not_dvd).mpr h3
    simpa using hu3.symm.map (Int.castRingHom (𝓞 K))
  -- α and β are coprime (IsRelPrime, hence IsCoprime in PID)
  have hrel : IsRelPrime α β := by
    intro d hdα hdβ
    have hd2u : d ∣ (2 : 𝓞 K) * (u : 𝓞 K) := by
      have : α + β = (2 : 𝓞 K) * (u : 𝓞 K) := by dsimp [α, β]; ring
      rw [← this]; exact dvd_add hdα hdβ
    have hd2vs : d ∣ (2 : 𝓞 K) * ((v : 𝓞 K) * s) := by
      have : α - β = (2 : 𝓞 K) * ((v : 𝓞 K) * s) := by dsimp [α, β]; ring
      rw [← this]; exact dvd_sub hdα hdβ
    have hdz3 : d ∣ (z : 𝓞 K) ^ 3 := by
      rw [← hαβ]; exact dvd_mul_of_dvd_left hdα β
    have hd2 : IsCoprime d (2 : 𝓞 K) :=
      (isCoprime_of_dvd_l (hc2z.symm.pow_left (m := 3)) hdz3)
    have hdu : d ∣ (u : 𝓞 K) := hd2.dvd_of_dvd_mul_left hd2u
    have hdvs : d ∣ (v : 𝓞 K) * s := hd2.dvd_of_dvd_mul_left hd2vs
    have hdv : IsCoprime d (v : 𝓞 K) := isCoprime_of_dvd_l hcuv hdu
    have hds : d ∣ s := hdv.dvd_of_dvd_mul_left hdvs
    have hd3 : d ∣ (3 : 𝓞 K) := by
      have : d ∣ s ^ 2 := dvd_trans hds (dvd_pow_self s two_ne_zero)
      rw [hs2] at this
      exact dvd_neg.mp this
    exact (isCoprime_of_dvd_l hcu3 hdu).isUnit_of_dvd' dvd_rfl hd3
  have hcop_αβ : IsCoprime α β := by
    let I : Ideal (𝓞 K) := Ideal.span {α, β}
    let d : 𝓞 K := Submodule.IsPrincipal.generator I
    have hI : Ideal.span {d} = I := Submodule.IsPrincipal.span_singleton_generator I
    have hdα : d ∣ α := Ideal.mem_span_singleton.mp (hI ▸ Ideal.subset_span (by simp))
    have hdβ : d ∣ β := Ideal.mem_span_singleton.mp (hI ▸ Ideal.subset_span (by simp))
    have hdu : IsUnit d := hrel hdα hdβ
    have h1 : (1 : 𝓞 K) ∈ I := hI ▸ Ideal.mem_span_singleton.mpr hdu.dvd
    obtain ⟨r, t, hrt⟩ := Ideal.mem_span_pair.mp h1
    exact ⟨r, t, hrt⟩
  -- In a UFD, α * ε = γ^3
  obtain ⟨γ, hγ_assoc⟩ := exists_associated_pow_of_mul_eq_pow' hcop_αβ hαβ
  obtain ⟨ε, hε⟩ := hγ_assoc.symm
  -- Basis representation: every element of 𝓞 K is uniquely a + b * η
  let hpb := hζ.integralPowerBasis
  have hdim : hpb.dim = 2 := by
    dsimp [hpb]
    rw [IsPrimitiveRoot.integralPowerBasis_dim]
    change Nat.totient 3 = 2
    decide
  have hgen : hpb.gen = η := by
    ext
    dsimp [hpb, η]
    rw [IsPrimitiveRoot.integralPowerBasis_gen]
  have coord_exists : ∀ w : 𝓞 K, ∃ a b : ℤ, w = (a : 𝓞 K) + (b : 𝓞 K) * η := by
    intro w
    let r := hpb.basis.repr w
    refine ⟨r ⟨0, by omega⟩, r ⟨1, by omega⟩, ?_⟩
    have := hpb.basis.sum_repr w
    have hsum : ∑ i : Fin hpb.dim, r i • hpb.basis i =
        r ⟨0, by omega⟩ • hpb.basis ⟨0, by omega⟩ + r ⟨1, by omega⟩ • hpb.basis ⟨1, by omega⟩ := by
      let e : Fin 2 ≃ Fin hpb.dim := finCongr hdim.symm
      rw [← e.sum_comp, Fin.sum_univ_two]
      rfl
    rw [hsum] at this
    rw [← this]
    simp [PowerBasis.basis_eq_pow, hgen, zsmul_eq_mul]
  have coord_unique : ∀ a b : ℤ, (a : 𝓞 K) + (b : 𝓞 K) * η = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    let i0 : Fin hpb.dim := ⟨0, by omega⟩
    let i1 : Fin hpb.dim := ⟨1, by omega⟩
    have hlin : a • hpb.basis i0 + b • hpb.basis i1 = 0 := by
      simpa [i0, i1, PowerBasis.basis_eq_pow, hgen, zsmul_eq_mul] using hab
    have hrepr : hpb.basis.repr (a • hpb.basis i0 + b • hpb.basis i1) = 0 := by
      rw [hlin, map_zero]
    rw [map_add, map_zsmul, map_zsmul, Module.Basis.repr_self, Module.Basis.repr_self] at hrepr
    have h0 := congrArg (fun f => f i0) hrepr
    have h1 := congrArg (fun f => f i1) hrepr
    simp [i0, i1, Finsupp.single_apply] at h0 h1
    exact ⟨h0, h1⟩
  have coord_eq : ∀ a₁ b₁ a₂ b₂ : ℤ,
      (a₁ : 𝓞 K) + (b₁ : 𝓞 K) * η = (a₂ : 𝓞 K) + (b₂ : 𝓞 K) * η → a₁ = a₂ ∧ b₁ = b₂ := by
    intro a₁ b₁ a₂ b₂ h
    have h' : ((a₁ - a₂ : ℤ) : 𝓞 K) + ((b₁ - b₂ : ℤ) : 𝓞 K) * η = 0 := by
      push_cast; linear_combination h
    obtain ⟨h0, h1⟩ := coord_unique (a₁ - a₂) (b₁ - b₂) h'
    exact ⟨by omega, by omega⟩
  have dvd_two_iff : ∀ a b : ℤ, (2 : 𝓞 K) ∣ (a : 𝓞 K) + (b : 𝓞 K) * η ↔ 2 ∣ a ∧ 2 ∣ b := by
    intro a b
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨c, d, rfl⟩ := coord_exists w
      have : (a : 𝓞 K) + (b : 𝓞 K) * η = ((2 * c : ℤ) : 𝓞 K) + ((2 * d : ℤ) : 𝓞 K) * η := by
        push_cast; linear_combination hw
      obtain ⟨ha, hb⟩ := coord_eq a b (2 * c) (2 * d) this
      exact ⟨⟨c, ha⟩, ⟨d, hb⟩⟩
    · rintro ⟨⟨c, rfl⟩, ⟨d, rfl⟩⟩
      exact ⟨(c : 𝓞 K) + (d : 𝓞 K) * η, by push_cast; ring⟩
  -- u and v have opposite parity (since z is odd)
  have huv_par : (u + v) % 2 = 1 := by
    have hz2 : z % 2 = 1 := by omega
    have hzc : z ^ 3 % 2 = 1 := by
      rw [show z ^ 3 = z * z * z by ring]
      simp [Int.mul_emod, hz2]
    have hmod : (u ^ 2 + 3 * v ^ 2) % 2 = 1 := heq ▸ hzc
    rcases Int.emod_two_eq_zero_or_one u with hu2 | hu2 <;>
    rcases Int.emod_two_eq_zero_or_one v with hv2 | hv2
    · exfalso; simp [sq, Int.add_emod, Int.mul_emod, hu2, hv2] at hmod
    · simp [Int.add_emod, hu2, hv2]
    · simp [Int.add_emod, hu2, hv2]
    · exfalso; simp [sq, Int.add_emod, Int.mul_emod, hu2, hv2] at hmod
  -- α ≡ 1 (mod 2)
  have hα_mod2 : (2 : 𝓞 K) ∣ α - 1 := by
    have hα_eq : α - 1 = ((u + v - 1 : ℤ) : 𝓞 K) + ((2 * v : ℤ) : 𝓞 K) * η := by
      dsimp [α, s]; push_cast; ring
    rw [hα_eq, dvd_two_iff]
    exact ⟨by omega, ⟨v, rfl⟩⟩
  -- Write γ = a + b * η and check γ is not divisible by 2
  obtain ⟨a, b, hγ_eq⟩ := coord_exists γ
  have hγ_not_dvd2 : ¬ (2 : 𝓞 K) ∣ γ := by
    intro h2γ
    have h2γ3 : (2 : 𝓞 K) ∣ γ ^ 3 := dvd_trans h2γ (dvd_pow_self γ (by norm_num))
    have h2α : (2 : 𝓞 K) ∣ α := by
      have hα_eq : α = γ ^ 3 * (↑(ε⁻¹) : 𝓞 K) := by
        calc α = α * (ε : 𝓞 K) * (↑(ε⁻¹) : 𝓞 K) := by rw [mul_assoc, Units.mul_inv, mul_one]
          _ = γ ^ 3 * (↑(ε⁻¹) : 𝓞 K) := by rw [hε]
      rw [hα_eq]
      exact dvd_mul_of_dvd_left h2γ3 _
    have h2one : (2 : 𝓞 K) ∣ (1 : 𝓞 K) := by simpa using dvd_sub h2α hα_mod2
    have := (dvd_two_iff 1 0).mp (by simpa using h2one)
    omega
  -- γ^3 ≡ 1 (mod 2) for any γ not divisible by 2
  have hγ3_mod2 : (2 : 𝓞 K) ∣ γ ^ 3 - 1 := by
    have hγ3_eq : γ ^ 3 - 1 =
        ((a ^ 3 - 3 * a * b ^ 2 + b ^ 3 - 1 : ℤ) : 𝓞 K) +
        ((3 * a ^ 2 * b - 3 * a * b ^ 2 : ℤ) : 𝓞 K) * η := by
      rw [hγ_eq]
      calc ((a : 𝓞 K) + (b : 𝓞 K) * η) ^ 3 - 1
          = (a : 𝓞 K) ^ 3 + 3 * (a : 𝓞 K) ^ 2 * (b : 𝓞 K) * η +
            3 * (a : 𝓞 K) * (b : 𝓞 K) ^ 2 * η ^ 2 + (b : 𝓞 K) ^ 3 * η ^ 3 - 1 := by ring
        _ = (a : 𝓞 K) ^ 3 + 3 * (a : 𝓞 K) ^ 2 * (b : 𝓞 K) * η +
            3 * (a : 𝓞 K) * (b : 𝓞 K) ^ 2 * (-η - 1) + (b : 𝓞 K) ^ 3 * 1 - 1 := by rw [hη2, hη3]
        _ = ((a ^ 3 - 3 * a * b ^ 2 + b ^ 3 - 1 : ℤ) : 𝓞 K) +
            ((3 * a ^ 2 * b - 3 * a * b ^ 2 : ℤ) : 𝓞 K) * η := by push_cast; ring
    rw [hγ3_eq, dvd_two_iff]
    have hnot : ¬ (2 ∣ a ∧ 2 ∣ b) := fun h => hγ_not_dvd2 (hγ_eq ▸ (dvd_two_iff a b).mpr h)
    rcases Int.emod_two_eq_zero_or_one a with ha2 | ha2 <;>
    rcases Int.emod_two_eq_zero_or_one b with hb2 | hb2
    · exfalso; exact hnot ⟨by omega, by omega⟩
    · constructor <;> (rw [Int.dvd_iff_emod_eq_zero]; simp [pow_succ, Int.sub_emod, Int.add_emod, Int.mul_emod, ha2, hb2])
    · constructor <;> (rw [Int.dvd_iff_emod_eq_zero]; simp [pow_succ, Int.sub_emod, Int.add_emod, Int.mul_emod, ha2, hb2])
    · constructor <;> (rw [Int.dvd_iff_emod_eq_zero]; simp [pow_succ, Int.sub_emod, Int.add_emod, Int.mul_emod, ha2, hb2])
  -- Therefore 2 ∣ ε - 1
  have hε_mod2 : (2 : 𝓞 K) ∣ (ε : 𝓞 K) - 1 := by
    have h1 : (2 : 𝓞 K) ∣ α * (ε : 𝓞 K) - 1 := by
      rw [hε]; exact hγ3_mod2
    have h2 : (2 : 𝓞 K) ∣ (ε : 𝓞 K) * (α - 1) := dvd_mul_of_dvd_right hα_mod2 _
    have he : (α * (ε : 𝓞 K) - 1) - (ε : 𝓞 K) * (α - 1) = (ε : 𝓞 K) - 1 := by ring
    exact he ▸ dvd_sub h1 h2
  -- Check the 6 units: only 1 and -1 satisfy 2 ∣ ε - 1
  have hε_pm : (ε : 𝓞 K) = 1 ∨ (ε : 𝓞 K) = -1 := by
    have hmem := IsCyclotomicExtension.Rat.Three.Units.mem hζ ε
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h
    · left; exact congrArg Units.val h
    · right; exact congrArg Units.val h
    · exfalso
      have hd := hε_mod2
      have hval : (ε : 𝓞 K) - 1 = ((-1 : ℤ) : 𝓞 K) + ((1 : ℤ) : 𝓞 K) * η := by
        rw [h]; simp [η]; push_cast; ring
      rw [hval, dvd_two_iff] at hd; omega
    · exfalso
      have hd := hε_mod2
      have hval : (ε : 𝓞 K) - 1 = ((-1 : ℤ) : 𝓞 K) + ((-1 : ℤ) : 𝓞 K) * η := by
        rw [h]; simp [η]; push_cast; ring
      rw [hval, dvd_two_iff] at hd; omega
    · exfalso
      have hd := hε_mod2
      have hval : (ε : 𝓞 K) - 1 = ((-2 : ℤ) : 𝓞 K) + ((-1 : ℤ) : 𝓞 K) * η := by
        rw [h]; simp only [Units.val_pow_eq_pow_val]
        change η ^ 2 - 1 = _
        rw [hη2]; push_cast; ring
      rw [hval, dvd_two_iff] at hd; omega
    · exfalso
      have hd := hε_mod2
      have hval : (ε : 𝓞 K) - 1 = ((0 : ℤ) : 𝓞 K) + ((1 : ℤ) : 𝓞 K) * η := by
        rw [h]; simp only [Units.val_neg, Units.val_pow_eq_pow_val]
        change -(η ^ 2) - 1 = _
        rw [hη2]; push_cast; ring
      rw [hval, dvd_two_iff] at hd; omega
  -- So α = γ'^3 for some γ' : 𝓞 K
  obtain ⟨γ', hγ'⟩ : ∃ γ' : 𝓞 K, γ' ^ 3 = α := by
    rcases hε_pm with h1 | hm1
    · exact ⟨γ, by rw [← hε, h1, mul_one]⟩
    · exact ⟨-γ, by
        have : γ ^ 3 = -α := by rw [← hε, hm1]; ring
        calc (-γ) ^ 3 = -(γ ^ 3) := by ring
          _ = -(-α) := by rw [this]
          _ = α := by ring⟩
  -- Adjust γ' by a power of η so that γ'' = a' + b' * η with 2 ∣ b'
  obtain ⟨γ'', hγ''3, a', b', hγ''_eq, hb'_even⟩ :
      ∃ γ'' : 𝓞 K, γ'' ^ 3 = α ∧ ∃ a' b' : ℤ, γ'' = (a' : 𝓞 K) + (b' : 𝓞 K) * η ∧ 2 ∣ b' := by
    obtain ⟨c, d, hcd⟩ := coord_exists γ'
    have hc_not : ¬ (2 ∣ c ∧ 2 ∣ d) := by
      intro h2
      have h2γ' : (2 : 𝓞 K) ∣ γ' := hcd ▸ (dvd_two_iff c d).mpr h2
      have h2α : (2 : 𝓞 K) ∣ α := hγ' ▸ dvd_trans h2γ' (dvd_pow_self γ' (by norm_num))
      have h2one : (2 : 𝓞 K) ∣ (1 : 𝓞 K) := by simpa using dvd_sub h2α hα_mod2
      have := (dvd_two_iff 1 0).mp (by simpa using h2one)
      omega
    rcases Int.emod_two_eq_zero_or_one c with hc2 | hc2 <;>
    rcases Int.emod_two_eq_zero_or_one d with hd2 | hd2
    · exfalso; exact hc_not ⟨by omega, by omega⟩
    · refine ⟨η ^ 2 * γ', ?_, d - c, -c, ?_, by omega⟩
      · rw [mul_pow, ← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hη3, one_pow, one_mul, hγ']
      · rw [hcd]
        calc η ^ 2 * ((c : 𝓞 K) + (d : 𝓞 K) * η)
            = (c : 𝓞 K) * η ^ 2 + (d : 𝓞 K) * η ^ 3 := by ring
          _ = (c : 𝓞 K) * (-η - 1) + (d : 𝓞 K) * 1 := by rw [hη2, hη3]
          _ = ((d - c : ℤ) : 𝓞 K) + ((-c : ℤ) : 𝓞 K) * η := by push_cast; ring
    · exact ⟨γ', hγ', c, d, hcd, by omega⟩
    · refine ⟨η * γ', ?_, -d, c - d, ?_, by omega⟩
      · rw [mul_pow, hη3, one_mul, hγ']
      · rw [hcd]
        calc η * ((c : 𝓞 K) + (d : 𝓞 K) * η)
            = (c : 𝓞 K) * η + (d : 𝓞 K) * η ^ 2 := by ring
          _ = (c : 𝓞 K) * η + (d : 𝓞 K) * (-η - 1) := by rw [hη2]
          _ = ((-d : ℤ) : 𝓞 K) + ((c - d : ℤ) : 𝓞 K) * η := by push_cast; ring
  obtain ⟨q, rfl⟩ := hb'_even
  let p : ℤ := a' - q
  have hγ''_s : γ'' = (p : 𝓞 K) + (q : 𝓞 K) * s := by
    rw [hγ''_eq]; dsimp [p, s]; push_cast; ring
  have hexp : γ'' ^ 3 =
      ((p * (p ^ 2 - 9 * q ^ 2) + 3 * q * (p ^ 2 - q ^ 2) : ℤ) : 𝓞 K) +
      ((2 * (3 * q * (p ^ 2 - q ^ 2)) : ℤ) : 𝓞 K) * η := by
    rw [hγ''_s]
    calc ((p : 𝓞 K) + (q : 𝓞 K) * s) ^ 3
        = (p : 𝓞 K) ^ 3 + 3 * (p : 𝓞 K) ^ 2 * (q : 𝓞 K) * s +
          3 * (p : 𝓞 K) * (q : 𝓞 K) ^ 2 * s ^ 2 + (q : 𝓞 K) ^ 3 * s ^ 2 * s := by ring
      _ = (p : 𝓞 K) ^ 3 + 3 * (p : 𝓞 K) ^ 2 * (q : 𝓞 K) * s +
          3 * (p : 𝓞 K) * (q : 𝓞 K) ^ 2 * (-3) + (q : 𝓞 K) ^ 3 * (-3) * s := by rw [hs2]
      _ = ((p * (p ^ 2 - 9 * q ^ 2) + 3 * q * (p ^ 2 - q ^ 2) : ℤ) : 𝓞 K) +
          ((2 * (3 * q * (p ^ 2 - q ^ 2)) : ℤ) : 𝓞 K) * η := by dsimp [s]; push_cast; ring
  have hα_coord : α = ((u + v : ℤ) : 𝓞 K) + ((2 * v : ℤ) : 𝓞 K) * η := by
    dsimp [α, s]; push_cast; ring
  rw [hγ''3, hα_coord] at hexp
  obtain ⟨h1, h2⟩ := coord_eq _ _ _ _ hexp
  exact ⟨p, q, by omega, by omega⟩

set_option maxHeartbeats 800000 in
private lemma no_ap_cubes_int :
    ∀ n : ℕ, ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ c →
      b.natAbs = n → a ^ 3 + c ^ 3 = 2 * b ^ 3 → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b c ha hb hc hac hbn heq
    suffices hpos : ∀ a b c : ℤ, a ≠ 0 → 0 < b → c ≠ 0 → a ≠ c →
        b.natAbs = n → a ^ 3 + c ^ 3 = 2 * b ^ 3 → False by
      by_cases hbpos : 0 < b
      · exact hpos a b c ha hbpos hc hac hbn heq
      · exact hpos (-a) (-b) (-c) (by omega) (by omega) (by omega) (by omega)
          (by simpa using hbn) (by linarith)
    clear a b c ha hb hc hac hbn heq
    intro a b c ha hb hc hac hbn heq
    by_cases hgcd : Int.gcd a c = 1
    · have hcop_ac : IsCoprime a c := Int.isCoprime_iff_nat_coprime.mpr hgcd
      -- Both a and c must be odd
      have hodd_a : a % 2 = 1 := by
        rcases Int.emod_two_eq_zero_or_one a with ha2 | ha2 <;>
        rcases Int.emod_two_eq_zero_or_one c with hc2 | hc2
        · exfalso
          obtain ⟨r, s, hrs⟩ := hcop_ac
          have : (2 : ℤ) ∣ 1 := by
            have := dvd_add (dvd_mul_of_dvd_right (by omega : (2 : ℤ) ∣ a) r)
              (dvd_mul_of_dvd_right (by omega : (2 : ℤ) ∣ c) s)
            rwa [hrs] at this
          omega
        · exfalso
          have : (a ^ 3 + c ^ 3) % 2 = 1 := by
            rw [show a ^ 3 = a * a * a by ring, show c ^ 3 = c * c * c by ring]
            simp [Int.add_emod, Int.mul_emod, ha2, hc2]
          omega
        · exfalso
          have : (a ^ 3 + c ^ 3) % 2 = 1 := by
            rw [show a ^ 3 = a * a * a by ring, show c ^ 3 = c * c * c by ring]
            simp [Int.add_emod, Int.mul_emod, ha2, hc2]
          omega
        · exact ha2
      have hodd_c : c % 2 = 1 := by
        rcases Int.emod_two_eq_zero_or_one c with hc2 | hc2
        · exfalso
          have : (a ^ 3 + c ^ 3) % 2 = 1 := by
            rw [show a ^ 3 = a * a * a by ring, show c ^ 3 = c * c * c by ring]
            simp [Int.add_emod, Int.mul_emod, hodd_a, hc2]
          omega
        · exact hc2
      -- Substitute a = x - y, c = x + y
      let x : ℤ := (a + c) / 2
      let y : ℤ := (c - a) / 2
      have ha_eq : a = x - y := by omega
      have hc_eq : c = x + y := by omega
      have hxy_eq : x * (x ^ 2 + 3 * y ^ 2) = b ^ 3 := by
        have h1 : (x - y) ^ 3 + (x + y) ^ 3 = 2 * (x * (x ^ 2 + 3 * y ^ 2)) := by ring
        rw [← ha_eq, ← hc_eq, heq] at h1
        linarith
      have hy_ne : y ≠ 0 := by omega
      have hx_pos : 0 < x := by
        have hpos_f : 0 < x ^ 2 + 3 * y ^ 2 := by nlinarith [sq_nonneg x, sq_pos_of_ne_zero hy_ne]
        have hb3 : 0 < b ^ 3 := by positivity
        nlinarith
      have hcop_xy : IsCoprime x y := by
        obtain ⟨r, s, hrs⟩ := hcop_ac
        refine ⟨r + s, s - r, ?_⟩
        rw [ha_eq, hc_eq] at hrs
        linarith
      have hxy_par : ¬ 2 ∣ x ^ 2 + 3 * y ^ 2 := by
        have hsum_odd : (x + y) % 2 = 1 := by rw [← hc_eq]; exact hodd_c
        intro h2
        have hmod : (x ^ 2 + 3 * y ^ 2) % 2 = 0 := Int.emod_eq_zero_of_dvd h2
        rcases Int.emod_two_eq_zero_or_one x with h1 | h1 <;>
        rcases Int.emod_two_eq_zero_or_one y with h2' | h2'
        · omega
        · simp [sq, Int.add_emod, Int.mul_emod, h1, h2'] at hmod
        · simp [sq, Int.add_emod, Int.mul_emod, h1, h2'] at hmod
        · omega
      by_cases h3x : (3 : ℤ) ∣ x
      · -- Case 2: 3 ∣ x
        obtain ⟨x₁, hx₁_eq⟩ := h3x
        have hx₁_pos : 0 < x₁ := by omega
        have hnot3y : ¬ (3 : ℤ) ∣ y := by
          intro h3y
          obtain ⟨r, s, hrs⟩ := hcop_xy
          have : (3 : ℤ) ∣ 1 := by
            have := dvd_add (dvd_mul_of_dvd_right (⟨x₁, hx₁_eq⟩ : (3 : ℤ) ∣ x) r)
              (dvd_mul_of_dvd_right h3y s)
            rwa [hrs] at this
          omega
        have h9 : 9 * x₁ * (y ^ 2 + 3 * x₁ ^ 2) = b ^ 3 := by
          rw [hx₁_eq] at hxy_eq; linarith
        have h3b : (3 : ℤ) ∣ b := by
          have : (3 : ℤ) ∣ b ^ 3 := ⟨3 * x₁ * (y ^ 2 + 3 * x₁ ^ 2), by linarith⟩
          exact Int.prime_three.dvd_of_dvd_pow this
        obtain ⟨b₁, hb₁_eq⟩ := h3b
        have hb₁_pos : 0 < b₁ := by omega
        have h3_eq : x₁ * (y ^ 2 + 3 * x₁ ^ 2) = 3 * b₁ ^ 3 := by
          rw [hb₁_eq] at h9; linarith
        have hnot3f : ¬ (3 : ℤ) ∣ y ^ 2 + 3 * x₁ ^ 2 := by
          intro hd
          have hd' : (3 : ℤ) ∣ y ^ 2 := by
            have := dvd_sub hd (⟨x₁ ^ 2, by ring⟩ : (3 : ℤ) ∣ 3 * x₁ ^ 2)
            simpa using this
          exact hnot3y (Int.prime_three.dvd_of_dvd_pow hd')
        have h3x₁ : (3 : ℤ) ∣ x₁ := by
          have : (3 : ℤ) ∣ x₁ * (y ^ 2 + 3 * x₁ ^ 2) := ⟨b₁ ^ 3, by linarith⟩
          exact (Int.prime_three.dvd_mul.mp this).resolve_right hnot3f
        obtain ⟨x₂, hx₂_eq⟩ := h3x₁
        have hx₂_pos : 0 < x₂ := by omega
        have hred : x₂ * (y ^ 2 + 3 * x₁ ^ 2) = b₁ ^ 3 := by
          have h3_eq' : 3 * (x₂ * (y ^ 2 + 3 * x₁ ^ 2)) = 3 * b₁ ^ 3 := by
            calc 3 * (x₂ * (y ^ 2 + 3 * x₁ ^ 2)) = (3 * x₂) * (y ^ 2 + 3 * x₁ ^ 2) := by ring
              _ = x₁ * (y ^ 2 + 3 * x₁ ^ 2) := by rw [← hx₂_eq]
              _ = 3 * b₁ ^ 3 := h3_eq
          linarith
        have hcop_x₁y : IsCoprime x₁ y := isCoprime_of_dvd_l hcop_xy ⟨3, by linarith⟩
        have hcop_x₂y : IsCoprime x₂ y := isCoprime_of_dvd_l hcop_x₁y ⟨3, by linarith⟩
        have hcop_x₂f : IsCoprime x₂ (y ^ 2 + 3 * x₁ ^ 2) := by
          obtain ⟨r, s, hrs⟩ := hcop_x₂y.pow_right (n := 2)
          exact ⟨r - s * 27 * x₂, s, by rw [hx₂_eq]; linear_combination hrs⟩
        obtain ⟨w, hw⟩ := exists_cube_of_mul_eq_cube_int hcop_x₂f hred
        obtain ⟨z, hz⟩ := exists_cube_of_mul_eq_cube_int hcop_x₂f.symm
          (by linarith : (y ^ 2 + 3 * x₁ ^ 2) * x₂ = b₁ ^ 3)
        have hw_pos : 0 < w := cube_pos_of_pos (hw ▸ hx₂_pos)
        have hnot2z : ¬ (2 : ℤ) ∣ z := by
          intro h2z
          have h2z3 : (2 : ℤ) ∣ y ^ 2 + 3 * x₁ ^ 2 := hz ▸ dvd_trans h2z (dvd_pow_self z (by norm_num))
          apply hxy_par
          rw [hx₁_eq]
          have : (3 * x₁) ^ 2 + 3 * y ^ 2 = 3 * (y ^ 2 + 3 * x₁ ^ 2) := by ring
          rw [this]; exact dvd_mul_of_dvd_right h2z3 3
        have hcop_yx₁ : IsCoprime y x₁ := hcop_x₁y.symm
        obtain ⟨p, q, hp_eq, hq_eq⟩ := eisen_param hz hcop_yx₁ hnot2z hnot3y
        have hqprod : q * (p - q) * (p + q) = w ^ 3 := by
          have : x₁ = 3 * w ^ 3 := by rw [hx₂_eq, hw]
          linarith
        have hcop_pq : IsCoprime p q := by
          obtain ⟨r, s, hrs⟩ := hcop_yx₁
          exact ⟨r * (p ^ 2 - 9 * q ^ 2), s * 3 * (p ^ 2 - q ^ 2), by
            rw [hp_eq, hq_eq] at hrs; linarith⟩
        have hq_ne : q ≠ 0 := by intro h; simp [h] at hqprod; nlinarith [pow_pos hw_pos 3]
        have hp_ne : p ≠ 0 := by
          intro h; simp [h] at hp_eq
          exact hnot3y (hp_eq ▸ dvd_zero 3)
        have hpmq_ne : p - q ≠ 0 := by intro h; simp [h] at hqprod; nlinarith [pow_pos hw_pos 3]
        have hppq_ne : p + q ≠ 0 := by intro h; simp [h] at hqprod; nlinarith [pow_pos hw_pos 3]
        have hodd_pq : ¬ 2 ∣ p - q := by
          intro h2
          have h2y : (2 : ℤ) ∣ y := by
            have : y = p * (p - 3 * q) * (p + 3 * q) := by linarith
            rw [this]
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by omega : (2 : ℤ) ∣ p - 3 * q) p) _
          have h2x₁ : (2 : ℤ) ∣ x₁ := by
            rw [hq_eq]
            have : 3 * q * (p ^ 2 - q ^ 2) = 3 * q * (p - q) * (p + q) := by ring
            rw [this]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2 _) _
          obtain ⟨r, s, hrs⟩ := hcop_yx₁
          have : (2 : ℤ) ∣ 1 := by
            have := dvd_add (dvd_mul_of_dvd_right h2y r) (dvd_mul_of_dvd_right h2x₁ s)
            rwa [hrs] at this
          omega
        have hcop_q_pm : IsCoprime q (p - q) := by
          obtain ⟨r, s, hrs⟩ := hcop_pq
          exact ⟨r + s, r, by linarith⟩
        have hcop_q_pp : IsCoprime q (p + q) := by
          obtain ⟨r, s, hrs⟩ := hcop_pq
          exact ⟨s - r, r, by linarith⟩
        have hcop_pm_pp : IsCoprime (p - q) (p + q) := by
          have h2 : IsCoprime (2 : ℤ) (p - q) := Int.prime_two.coprime_iff_not_dvd.mpr hodd_pq
          obtain ⟨r, s, hrs⟩ := h2.mul_left hcop_q_pm
          exact ⟨s - r, r, by linarith⟩
        obtain ⟨r, s, t, hr, hs, ht⟩ := exists_cube_of_mul3_eq_cube_int hcop_q_pm hcop_q_pp hcop_pm_pp hqprod
        have hr_ne : r ≠ 0 := by intro h; simp [h] at hr; exact hq_ne hr
        have hs_ne : s ≠ 0 := by intro h; simp [h] at hs; exact hpmq_ne hs
        have ht_ne : t ≠ 0 := by intro h; simp [h] at ht; exact hppq_ne ht
        have hw_le_b₁ : w ≤ b₁ := by
          have hle3 : w ^ 3 ≤ b₁ ^ 3 := by
            have : x₂ ≤ b₁ ^ 3 := by
              rw [← hred]
              exact le_mul_of_one_le_right hx₂_pos.le (by nlinarith [sq_nonneg y, sq_pos_of_pos hx₁_pos])
            linarith
          by_contra hgt
          push_neg at hgt
          have : b₁ ^ 3 < w ^ 3 := pow_lt_pow_left₀ hgt hb₁_pos.le (by norm_num)
          linarith
        have hr_lt : r.natAbs < n := by
          rw [← hbn]
          have hprod : (r * s * t) ^ 3 = w ^ 3 := by
            calc (r * s * t) ^ 3 = r ^ 3 * s ^ 3 * t ^ 3 := by ring
              _ = q * (p - q) * (p + q) := by rw [← hr, ← hs, ← ht]
              _ = w ^ 3 := hqprod
          have hrst_eq : r * s * t = w := cube_inj_int hprod
          have hle1 : r.natAbs ≤ (r * s * t).natAbs := by
            rw [Int.natAbs_mul, Int.natAbs_mul, mul_assoc]
            exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Int.natAbs_pos.mpr hs_ne) (Int.natAbs_pos.mpr ht_ne))
          rw [hrst_eq] at hle1
          have hw_lt : w.natAbs < b.natAbs :=
            Int.natAbs_lt_natAbs_of_nonneg_of_lt hw_pos.le (by linarith)
          exact Nat.lt_of_le_of_lt hle1 hw_lt
        exact ih r.natAbs hr_lt t r (-s) ht_ne hr_ne (by omega)
          (by
            intro h
            have h3 : t ^ 3 = (-s) ^ 3 := by rw [h]
            rw [← ht, show (-s) ^ 3 = -(s ^ 3) by ring, ← hs] at h3
            omega)
          rfl (by linarith)
      · -- Case 1: ¬ 3 ∣ x
        have hcop_xf : IsCoprime x (x ^ 2 + 3 * y ^ 2) := by
          have h3 : IsCoprime x (3 : ℤ) := (Int.prime_three.coprime_iff_not_dvd.mpr h3x).symm
          obtain ⟨r, s, hrs⟩ := h3.mul_right (hcop_xy.pow_right (n := 2))
          exact ⟨r - s * x, s, by linarith⟩
        obtain ⟨w, hw⟩ := exists_cube_of_mul_eq_cube_int hcop_xf hxy_eq
        obtain ⟨z, hz⟩ := exists_cube_of_mul_eq_cube_int hcop_xf.symm
          (by linarith : (x ^ 2 + 3 * y ^ 2) * x = b ^ 3)
        have hw_pos : 0 < w := cube_pos_of_pos (hw ▸ hx_pos)
        have hnot2z : ¬ (2 : ℤ) ∣ z := by
          intro h2z
          exact hxy_par (hz ▸ dvd_trans h2z (dvd_pow_self z (by norm_num)))
        obtain ⟨p, q, hp_eq, hq_eq⟩ := eisen_param hz hcop_xy hnot2z h3x
        have hpprod : p * (p - 3 * q) * (p + 3 * q) = w ^ 3 := by linarith
        have hcop_pq : IsCoprime p q := by
          obtain ⟨r, s, hrs⟩ := hcop_xy
          exact ⟨r * (p ^ 2 - 9 * q ^ 2), s * 3 * (p ^ 2 - q ^ 2), by
            rw [hp_eq, hq_eq] at hrs; linarith⟩
        have hnot3p : ¬ (3 : ℤ) ∣ p := by
          intro h3p; apply h3x; rw [hp_eq]; exact dvd_mul_of_dvd_left h3p _
        have hq_ne : q ≠ 0 := by intro h; simp [h] at hq_eq; exact hy_ne hq_eq
        have hp_ne : p ≠ 0 := by intro h; simp [h] at hpprod; exact (pow_pos hw_pos 3).ne hpprod
        have hpm_ne : p - 3 * q ≠ 0 := by intro h; simp [h] at hpprod; exact (pow_pos hw_pos 3).ne hpprod
        have hpp_ne : p + 3 * q ≠ 0 := by intro h; simp [h] at hpprod; exact (pow_pos hw_pos 3).ne hpprod
        have hodd_pm : ¬ (2 : ℤ) ∣ p - 3 * q := by
          intro h2
          have h2x : (2 : ℤ) ∣ x := by
            rw [hp_eq]
            have : p * (p ^ 2 - 9 * q ^ 2) = p * (p - 3 * q) * (p + 3 * q) := by ring
            rw [this]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2 p) _
          have h2y : (2 : ℤ) ∣ y := by
            rw [hq_eq]
            have h2pq : (2 : ℤ) ∣ p - q := by
              have : p - q = (p - 3 * q) + 2 * q := by ring
              rw [this]; exact dvd_add h2 ⟨q, rfl⟩
            have : 3 * q * (p ^ 2 - q ^ 2) = 3 * q * (p - q) * (p + q) := by ring
            rw [this]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2pq _) _
          obtain ⟨r, s, hrs⟩ := hcop_xy
          have : (2 : ℤ) ∣ 1 := by
            have := dvd_add (dvd_mul_of_dvd_right h2x r) (dvd_mul_of_dvd_right h2y s)
            rwa [hrs] at this
          omega
        have hcop_p_3q : IsCoprime p (3 * q) :=
          ((Int.prime_three.coprime_iff_not_dvd.mpr hnot3p).symm).mul_right hcop_pq
        have hcop_p_pm : IsCoprime p (p - 3 * q) := by
          obtain ⟨r, s, hrs⟩ := hcop_p_3q
          exact ⟨r + s, -s, by linarith⟩
        have hcop_p_pp : IsCoprime p (p + 3 * q) := by
          obtain ⟨r, s, hrs⟩ := hcop_p_3q
          exact ⟨r - s, s, by linarith⟩
        have hcop_pm_pp : IsCoprime (p - 3 * q) (p + 3 * q) := by
          have h2 : IsCoprime (2 : ℤ) (p - 3 * q) := Int.prime_two.coprime_iff_not_dvd.mpr hodd_pm
          have h3q : IsCoprime (3 * q) (p - 3 * q) := by
            obtain ⟨r, s, hrs⟩ := hcop_p_3q
            exact ⟨s + r, r, by linarith⟩
          obtain ⟨r, s, hrs⟩ := h2.mul_left h3q
          exact ⟨s - r, r, by linarith⟩
        obtain ⟨r, s, t, hr, hs, ht⟩ := exists_cube_of_mul3_eq_cube_int hcop_p_pm hcop_p_pp hcop_pm_pp hpprod
        have hr_ne : r ≠ 0 := by intro h; simp [h] at hr; exact hp_ne hr
        have hs_ne : s ≠ 0 := by intro h; simp [h] at hs; exact hpm_ne hs
        have ht_ne : t ≠ 0 := by intro h; simp [h] at ht; exact hpp_ne ht
        have hw_lt_b : w < b := by
          have hlt3 : w ^ 3 < b ^ 3 := by
            rw [← hw, ← hxy_eq]
            exact lt_mul_of_one_lt_right hx_pos (by nlinarith [sq_nonneg x, sq_pos_of_ne_zero hy_ne])
          exact cube_lt_cube_int hlt3
        have hr_lt : r.natAbs < n := by
          rw [← hbn]
          have hprod : (r * s * t) ^ 3 = w ^ 3 := by
            calc (r * s * t) ^ 3 = r ^ 3 * s ^ 3 * t ^ 3 := by ring
              _ = p * (p - 3 * q) * (p + 3 * q) := by rw [← hr, ← hs, ← ht]
              _ = w ^ 3 := hpprod
          have hrst_eq : r * s * t = w := cube_inj_int hprod
          have hle1 : r.natAbs ≤ (r * s * t).natAbs := by
            rw [Int.natAbs_mul, Int.natAbs_mul, mul_assoc]
            exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Int.natAbs_pos.mpr hs_ne) (Int.natAbs_pos.mpr ht_ne))
          rw [hrst_eq] at hle1
          have hw_lt : w.natAbs < b.natAbs :=
            Int.natAbs_lt_natAbs_of_nonneg_of_lt hw_pos.le hw_lt_b
          exact Nat.lt_of_le_of_lt hle1 hw_lt
        exact ih r.natAbs hr_lt s r t hs_ne hr_ne ht_ne
          (by
            intro h
            have h3 : s ^ 3 = t ^ 3 := by rw [h]
            rw [← hs, ← ht] at h3
            omega)
          rfl (by linarith)
    · -- Reduce by a prime divisor of Int.gcd a c
      have hgt : 1 < Int.gcd a c := by
        have hpos_g : 0 < Int.gcd a c := Int.gcd_pos_of_ne_zero_left c ha
        omega
      obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Int.gcd a c ≠ 1)
      have hpa : (p : ℤ) ∣ a := dvd_trans (Int.ofNat_dvd.mpr hp_dvd) (Int.gcd_dvd_left a c)
      have hpc : (p : ℤ) ∣ c := dvd_trans (Int.ofNat_dvd.mpr hp_dvd) (Int.gcd_dvd_right a c)
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
      have hpb : (p : ℤ) ∣ b := by
        have hp3 : (p : ℤ) ^ 3 ∣ 2 * b ^ 3 := by
          rw [← heq]
          exact dvd_add (pow_dvd_pow_of_dvd hpa 3) (pow_dvd_pow_of_dvd hpc 3)
        by_cases hp2 : p = 2
        · subst hp2
          have : (4 : ℤ) ∣ b ^ 3 := by
            obtain ⟨k, hk⟩ := hp3
            exact ⟨k, by norm_num at hk; linarith⟩
          exact hp_int.dvd_of_dvd_pow (dvd_trans (by decide : (2 : ℤ) ∣ 4) this)
        · have hcop2p : IsCoprime (p : ℤ) 2 := by
            have := hp_prime.coprime_iff_not_dvd.mpr (by
              intro (h : p ∣ 2)
              have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h
              have hge : 2 ≤ p := hp_prime.two_le
              omega)
            exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using this)
          have hpb3 : (p : ℤ) ∣ b ^ 3 := hcop2p.dvd_of_dvd_mul_left (dvd_trans (dvd_pow_self _ (by norm_num)) hp3)
          exact hp_int.dvd_of_dvd_pow hpb3
      obtain ⟨a', ha'⟩ := hpa
      obtain ⟨b', hb'⟩ := hpb
      obtain ⟨c', hc'⟩ := hpc
      have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp_prime.pos
      have hb'_pos : 0 < b' := by nlinarith
      have hb'_lt : b'.natAbs < n := by
        rw [← hbn, hb', Int.natAbs_mul]
        have hp2 : 2 ≤ (p : ℤ).natAbs := by exact_mod_cast hp_prime.two_le
        have hb'1 : 1 ≤ b'.natAbs := Int.natAbs_pos.mpr (by omega)
        nlinarith
      have ha'_ne : a' ≠ 0 := by intro h; simp [h] at ha'; exact ha ha'
      have hc'_ne : c' ≠ 0 := by intro h; simp [h] at hc'; exact hc hc'
      exact ih b'.natAbs hb'_lt a' b' c' ha'_ne (by omega) hc'_ne
        (by intro h; apply hac; rw [ha', hc', h]) rfl
        (by
          have hp3_ne : (p : ℤ) ^ 3 ≠ 0 := by positivity
          have : (p : ℤ) ^ 3 * (a' ^ 3 + c' ^ 3) = (p : ℤ) ^ 3 * (2 * b' ^ 3) := by
            calc (p : ℤ) ^ 3 * (a' ^ 3 + c' ^ 3) = ((p : ℤ) * a') ^ 3 + ((p : ℤ) * c') ^ 3 := by ring
              _ = a ^ 3 + c ^ 3 := by rw [← ha', ← hc']
              _ = 2 * b ^ 3 := heq
              _ = 2 * ((p : ℤ) * b') ^ 3 := by rw [hb']
              _ = (p : ℤ) ^ 3 * (2 * b' ^ 3) := by ring
          exact mul_left_cancel₀ hp3_ne this)

theorem OMA.solution : OMA.R_MagicSquares_exists_semi_magic_square_cubes_R2.H1 := by
  intro a b c ha hb hc heq
  by_contra hne
  have heq_int : (a : ℤ) ^ 3 + (c : ℤ) ^ 3 = 2 * (b : ℤ) ^ 3 := by
    have h : (a : ℤ) ^ 3 + (c : ℤ) ^ 3 = (b : ℤ) ^ 3 + (b : ℤ) ^ 3 := by exact_mod_cast heq
    linarith
  exact no_ap_cubes_int b (a : ℤ) (b : ℤ) (c : ℤ) (by omega) (by omega) (by omega)
    (by
      intro hac
      have h3 : (a : ℤ) ^ 3 = (b : ℤ) ^ 3 := by rw [← hac] at heq_int; linarith
      exact hne (by exact_mod_cast cube_inj_int h3))
    rfl heq_int
