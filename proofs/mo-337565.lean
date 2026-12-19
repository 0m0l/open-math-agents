import OMAStatements.S_mo_337565
open ArithmeticFunction renaming mul_apply → 𝒷,natCoe_apply → 𝒽,map_zero → 𝓋,moebius_apply_prime_pow → 𝔾,moebius_apply_prime → 𝕀,coe_mk → 𝕁
open Finset renaming sum_congr → 𝒞,sum_le_sum → 𝒦,mem_filter → 𝒩,mul_sum → 𝒯,sum_le_sum_of_subset_of_nonneg → 𝒰,sum_filter → 𝒲,mem_Ioc → 𝒳,abs_sum_le_sum_abs → 𝒵,mem_sigma → 𝒾,sum_nonneg → 𝒿,disjoint_left → 𝓉,sum_mul → 𝓌,sum_add_distrib → 𝓎,sum_union → 𝓒,card_le_card → 𝓓,sum_const → 𝓠,sum_comm → 𝓨,Ioc_subset_Ioc_left → 𝓫,sum_sigma → 𝓳,mem_range → 𝓴,sum_div → 𝓷,mem_coe → 𝓸,filter_subset → 𝓺,sum_filter_add_sum_filter_not → 𝓻,sum_eq_zero → 𝓽,sum_nbij' → 𝔉,sum_image → 𝔊,Ioc_subset_Ioc_right → 𝔓,Ioc_eq_empty_of_le → 𝔖,range → 𝔘,sum_range_succ' → 𝔙,sum_range_succ → 𝔛,prod_one_add → 𝔢,prod_le_prod → 𝔣,prod_nonneg → 𝔦,sum_insert → 𝔪,range_zero → 𝔫,prod_const → 𝔬,prod_congr → 𝔭,sum_empty → 𝔯,mem_image → 𝔰,sum_sub_distrib → 𝕙,sum_singleton → 𝕚,sum_neg_distrib → 𝕛,sum_fiberwise_of_maps_to → 𝕜,sum_Ioc_by_parts → 𝕝,prod_pow → 𝕞,prod_pos → 𝕟,prod_mul_distrib → 𝕠,prod_div_distrib → 𝕡,mem_powerset → 𝕢,le_sup → 𝕣,ext → 𝕤,card_union_of_disjoint → 𝕥,card_image_le → 𝕦,Ioc_union_Ioc_eq_Ioc → 𝕧,Ioc_insert_left → 𝕨
open Function renaming comp_apply → 𝓹
open Int renaming natAbs_natCast → 𝓯,cast_one → 𝔟,cast_mul → 𝔡,gcd_eq_natAbs → 𝔹
open Nat renaming cast_nonneg → 𝒢,pos_of_ne_zero → 𝒪,le_div_iff_mul_le → 𝒱,one_le_iff_ne_zero → 𝒶,zero_lt_of_lt → 𝒸,mem_divisorsAntidiagonal → 𝒹,succ_le_of_lt → 𝒻,mul_le_mul_left → 𝓀,prime_of_mem_primeFactors → 𝓂,div_mul_le_self → 𝓃,le_mul_of_pos_left → 𝓆,div_le_self → 𝓊,coprime_of_squarefree_mul → 𝓏,dvd_of_mem_primeFactors → 𝓑,div_mul_cancel → 𝓔,zero_le → 𝓖,le_mul_of_pos_right → 𝓗,floor_le → 𝓛,smoothNumbers → 𝓜,floor_div_natCast → 𝓢,Primes → 𝓥,primeFactors → 𝓧,not_odd_iff_even → 𝓩,mul_le_mul_right → 𝓪,cast_one → 𝓬,cast_mul → 𝓭,squarefree_mul → 𝓮,le_of_dvd → 𝓵,lt_floor_add_one → 𝓼,pow_log_le_self → 𝔀,cast_prod → 𝔁,prod_primeFactors_of_squarefree → 𝔂,card_Ioc → 𝔎,floor_natCast → 𝔏,sqrt_le_sqrt → 𝔑,cast_ne_zero → 𝔒,sum_divisorsAntidiagonal → 𝔔,sub_zero → 𝔞,mem_smoothNumbers → 𝔥,mem_primeFactors → 𝔩,pos_iff_ne_zero → 𝔮,sub_le → 𝔱,mul_div_cancel → 𝔳,lt_succ_of_le → 𝔷,lt_of_succ_le → 𝔸,cast_ofNat → 𝕍,prime_two → 𝕏,sqrt_le' → 𝕐,le_floor → 𝕒,cast_pow → 𝕓,mul_pos → 𝕔,le_succ → 𝕕,div_pos → 𝕖
open Real renaming log → 𝒜,sqrt → 𝒥,log_le_log → 𝒬,log_nonneg → 𝒴,rpow_nonneg → 𝓁,summable_nat_rpow → 𝓅,norm_eq_abs → 𝓇,log_le_sub_one_of_pos → 𝓈,exp → 𝓍,sqrt_le_sqrt → 𝓐,log_pos → 𝓘,exp_pos → 𝓙,tendsto_log_atTop → 𝓚,sqrt_pos → 𝓦,rpow_neg → 𝓰,rpow_add → 𝓱,log_sqrt → 𝓲,log_mul → 𝓶,rpow_one → 𝓾,rpow_mul → 𝓿,sq_sqrt → 𝔃,log_pow → 𝔄,le_sqrt → 𝔅,rpow_natCast → 𝔇,rpow_le_rpow → 𝔈,rpow_le_rpow_of_exponent_le → 𝔍,sqrt_nonneg → 𝔐,sqrt_mul → 𝔗,log_div → 𝔜,rpow_pos_of_pos → 𝔤,log_le_log_iff → 𝔧,add_one_le_exp → 𝔨,rpow_neg_one → 𝔲,sqrt_le_iff → 𝔵,one_le_rpow → 𝔶,exp_le_exp → 𝕃,sin → 𝕄,one_rpow → 𝕆,log_prod → 𝕊,div_rpow → 𝕌,sqrt_sq → 𝕎,cos → 𝕗,zero_rpow → 𝕭,summable_log_one_add_of_summable → 𝕮,sqrt_mul_self → 𝕯,sqrt_eq_rpow → 𝕰,sin_two_mul → 𝕱,rpow_two → 𝕲,rpow_natCast_mul → 𝕳,rpow_le_rpow_of_nonpos → 𝕴,rpow_def_of_pos → 𝕵,rpow_add' → 𝕶,rexp_tsum_eq_tprod → 𝕷,prod_one_add_le_exp_sum → 𝕸,mul_rpow → 𝕹,log_rpow → 𝕺,log_exp → 𝕻,finsetProd_rpow → 𝕼,exp_sum → 𝕽,exp_le_one_iff → 𝕾
open Set renaming indicator → 𝔚,InjOn → 𝕂


/-!
The denominator-one term gives the leading Euler product by divisor convolution.
For the remaining denominators, use a divisor hyperbola for short character
sums, the mean size of the denominator weights on comparable scales, and
Pólya–Vinogradov with interval windows on unequal scales.
-/

section

/- Adapted from github.com/lsernau/grh-lean, grh/src/Lib/Analytic/PolyaVinogradov.lean. Apache-2.0. -/

/-!
# Gauss sums of primitive characters and the Pólya–Vinogradov bound

The Gauss sum of a primitive Dirichlet character mod `q` has absolute value `√q`. For a
non-principal character mod `q`, every partial sum of its values is at most `2 √q (1 + log q)` in
absolute value.

* `New.norm_gaussSum_of_isPrimitive`: the modulus of the Gauss sum.
* `New.polya_vinogradov`: the Pólya–Vinogradov inequality.

## Relation to the literature

Known result: the Pólya–Vinogradov inequality for sums of a non-principal Dirichlet character. It is
proved here for initial intervals only, with the explicit bound `2 √q (1 + log q)`. The case of a
general character is reduced to the primitive character that induces it by a Möbius sieve. Source:
Pólya 1918, Vinogradov 1918; Davenport, Multiplicative Number Theory; Montgomery–Vaughan Thm 9.18.
-/

open Complex Finset DirichletCharacter Real ZMod ArithmeticFunction Moebius NeZero Nat

namespace New

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- The Gauss sum of a primitive Dirichlet character mod `q`, taken with the standard additive
character `x ↦ exp (2 π i x / q)` of `ZMod q`, has absolute value `√q`. -/
lemma norm_gaussSum_of_isPrimitive (hχ : χ.IsPrimitive) : ‖gaussSum χ stdAddChar‖ = √q := by
  -- Fourier inversion at `-1`: the Gauss sum times its complex conjugate is `q`.
  have h_dft : dft (χ : ZMod q → ℂ) = fun k : ZMod q ↦ χ⁻¹ (-k) * gaussSum χ stdAddChar :=
    funext hχ.fourierTransform_eq_inv_mul_gaussSum
  have h_inversion : dft (dft (χ : ZMod q → ℂ)) (-1) = q := by simp [dft_dft]
  have h_conj : star (gaussSum χ stdAddChar) * gaussSum χ stdAddChar = q := by
    rw [← h_inversion, h_dft, dft_mul_const, dft_comp_neg, star_gaussSum_eq]
    simp [fourierTransform_eq_gaussSum_mulShift, ← AddChar.inv_mulShift]
  have h_sq : ‖gaussSum χ stdAddChar‖ * ‖gaussSum χ stdAddChar‖ = q := by
    simpa using congrArg norm h_conj
  rw [← h_sq, 𝕯                  (norm_nonneg _)]

/-- The chord from `1` to the root of unity `stdAddChar k = exp (2 π i x)`, where `x = k / q` lies
in `[0, 1]`, has length at least `4 x (1 - x)`. -/
lemma four_mul_le_norm_stdAddChar_sub_one {k : ZMod q} {x : ℝ} (hx : (k.val : ℝ) = q * x)
    (hx_nonneg : 0 ≤ x) (hx_le : x ≤ 1) : 4 * (x * (1 - x)) ≤ ‖stdAddChar k - 1‖ := by
  -- With `y = π x / 2` the chord has length `2 sin (2 y) = 4 sin y cos y`, where `sin y ≥ x` and
  -- `cos y ≥ 1 - x` by concavity.
  have h_sin : x ≤ 𝕄        (π / 2 * x) := le_sin_mul hx_nonneg hx_le
  have h_cos : 1 - x ≤ 𝕗        (π / 2 * x) := by
    simpa [field] using
      one_sub_mul_le_cos (by positivity) (mul_le_of_le_one_right pi_div_two_pos.le hx_le)
  have h_angle : 2 * π * (q * x / q) / 2 = 2 * (π / 2 * x) := by field [NeZero.ne]
  calc 4 * (x * (1 - x))
      ≤ 4 * (𝕄        (π / 2 * x) * 𝕗        (π / 2 * x)) := by nlinarith
    _ = 2 * 𝕄        (2 * (π / 2 * x)) := by linear_combination -2 * 𝕱                (π / 2 * x)
    _ ≤ ‖stdAddChar k - 1‖ := by
        rw [stdAddChar_apply, toCircle_eq_circleExp, Circle.coe_exp, mul_comm _ I, hx,
          norm_exp_I_mul_ofReal_sub_one, h_angle]
        exact le_norm_self _

/-- For `k ≠ 0` in `ZMod q`, the sum of the powers `1, …, X` of the root of unity
`stdAddChar k = exp (2 π i k / q)` has absolute value at most `q / 2 · (1 / k + 1 / (q - k))`,
where `k` is read as its representative `k.val` in `[1, q - 1]`. -/
lemma norm_sum_stdAddChar_pow_le {k : ZMod q} (hk : k ≠ 0) (X : ℕ) :
    ‖∑ v ∈ Ioc 0 X, stdAddChar k ^ v‖ ≤
      q / 2 * ((k.val : ℝ)⁻¹ + ((q - k.val : ℕ) : ℝ)⁻¹) := by
  have hq_pos : (0 : ℝ) < q := mod_cast NeZero.pos q
  let x : ℝ := k.val / q
  have hx : (k.val : ℝ) = q * x := (mul_div_cancel₀ _ hq_pos.ne').symm
  have hx_pos : 0 < x := div_pos (mod_cast val_pos.mpr hk) hq_pos
  have hx_lt : x < 1 := (div_lt_one hq_pos).mpr (mod_cast k.val_lt)
  have h_sub_pos : 0 < 1 - x := sub_pos.mpr hx_lt
  have h_ne : stdAddChar k ≠ 1 := by simpa using injective_stdAddChar.ne hk
  calc ‖∑ v ∈ Ioc 0 X, stdAddChar k ^ v‖
      = ‖stdAddChar k ^ (X + 1) - stdAddChar k ^ 1‖ / ‖stdAddChar k - 1‖ := by
        rw [← Ico_add_one_add_one_eq_Ioc, zero_add, geom_sum_Ico h_ne (Nat.le_add_left 1 X),
          norm_div]
    _ ≤ (1 + 1) / (4 * (x * (1 - x))) := by
        grw [norm_sub_le, ← four_mul_le_norm_stdAddChar_sub_one hx hx_pos.le hx_lt.le]
        simp [norm_pow, AddChar.norm_apply]
    _ = q / 2 * ((k.val : ℝ)⁻¹ + ((q - k.val : ℕ) : ℝ)⁻¹) := by
        rw [Nat.cast_sub (val_le k), hx]
        field_simp
        ring

/-- The Pólya–Vinogradov inequality for a primitive Dirichlet character `χ` of modulus `q ≠ 1`:
`|∑_{1 ≤ v ≤ X} χ v| ≤ √q (1 + log q)` for all `X`. -/
lemma norm_sum_le_of_isPrimitive (hχ : χ.IsPrimitive) (hq : q ≠ 1) (X : ℕ) :
    ‖∑ v ∈ Ioc 0 X, χ v‖ ≤ √q * (1 + 𝒜        q) := by
  -- Fourier inversion; the Fourier coefficients of `χ` are `χ⁻¹ (-k)` times the Gauss sum.
  have h_expand : ∑ v ∈ Ioc 0 X, χ v = (q : ℂ)⁻¹ * ∑ k : ZMod q,
      (∑ v ∈ Ioc 0 X, stdAddChar k ^ v) * (χ⁻¹ (-k) * gaussSum χ stdAddChar) := by
    conv_lhs => rw [← dft.symm_apply_apply χ]
    simp_rw [invDFT_apply, ← nsmul_eq_mul', AddChar.map_nsmul_eq_pow, ← smul_sum,
      sum_comm (s := Ioc 0 X), ← sum_smul, hχ.fourierTransform_eq_inv_mul_gaussSum, smul_eq_mul]
  -- The term `k = 0` vanishes, and the bounds `f k` of the others add up to twice a harmonic sum
  -- (the terms `0⁻¹ = 0` do no harm).
  let f (n : ℕ) : ℝ := √q * q / 2 * ((n : ℝ)⁻¹ + ((q - n : ℕ) : ℝ)⁻¹)
  have h_term (k : ZMod q) (hk : k ∈ univ.erase 0) :
      ‖(∑ v ∈ Ioc 0 X, stdAddChar k ^ v) * (χ⁻¹ (-k) * gaussSum χ stdAddChar)‖ ≤ f k.val := by
    grw [norm_mul, norm_mul, norm_le_one, norm_gaussSum_of_isPrimitive hχ,
      norm_sum_stdAddChar_pow_le (ne_of_mem_erase hk)]
    exact le_of_eq (by ring)
  have h_subset : ((univ : Finset (ZMod q)).erase 0).image ZMod.val ⊆ range (q + 1) :=
    image_subset_iff.mpr fun k _ ↦ mem_range.mpr (Nat.lt_succ_of_lt k.val_lt)
  have h_harmonic : ∑ n ∈ range (q + 1), (n : ℝ)⁻¹ = harmonic q := by
    simp [harmonic, sum_range_succ']
  calc ‖∑ v ∈ Ioc 0 X, χ v‖
      ≤ (q : ℝ)⁻¹ * ∑ k ∈ (univ : Finset (ZMod q)).erase 0, f k.val := by
        grw [h_expand, ← sum_erase _ (a := 0) (by simp [map_zero' χ⁻¹ hq]), norm_mul,
          norm_sum_le_of_le _ h_term]
        simp
    _ ≤ (q : ℝ)⁻¹ * ∑ n ∈ range (q + 1), f n := by
        rw [← sum_image (val_injective q).injOn]
        gcongr
    _ = √q * harmonic q := by
        rw [← mul_sum, sum_add_distrib, sum_flip fun n : ℕ ↦ (n : ℝ)⁻¹, h_harmonic]
        field [NeZero.ne]
    _ ≤ √q * (1 + 𝒜        q) := by grw [harmonic_le_one_add_log]

/-- A natural number `r` has at most `2 √r` divisors. -/
lemma card_divisors_le_two_mul_sqrt (r : ℕ) : (#r.divisors : ℝ) ≤ 2 * √r := by
  -- Of two complementary divisors one is at most `√r`.
  have h_sub : r.divisors ⊆ Ioc 0 r.sqrt ∪ (Ioc 0 r.sqrt).image fun d : ℕ ↦ r / d := by
    intro d hd
    obtain ⟨⟨e, rfl⟩, hr⟩ : d ∣ r ∧ r ≠ 0 := mem_divisors.mp hd
    obtain ⟨hd_pos, he_pos⟩ : 0 < d ∧ 0 < e := by simpa [𝔮                  ] using hr
    rcases le_sqrt_of_eq_mul (rfl : d * e = d * e) with hd_le | he_le
    · simp [hd_pos, hd_le]
    · exact mem_union_right _
        (mem_image.mpr ⟨e, mem_Ioc.mpr ⟨he_pos, he_le⟩, 𝔳                  d he_pos⟩)
  grw [card_le_card h_sub, card_union_le, 𝕦                   , ← nat_sqrt_le_real_sqrt]
  simp [two_mul]

omit [NeZero q] in
/-- Möbius sieve: if `χ` mod `q = M * r` is induced by `ψ` mod `M`, then `χ v` is the sum of
`μ d • ψ v` over the common divisors `d` of `v` and `r`. -/
lemma apply_eq_sum_moebius_smul_of_changeLevel_eq {M r : ℕ} {ψ : DirichletCharacter ℂ M}
    (hr : q = M * r) (h_ind : changeLevel ⟨r, hr⟩ ψ = χ) (v : ℕ) :
    χ v = ∑ d ∈ (v.gcd r).divisors, μ d • ψ v := by
  -- The sum of `μ` over the divisors of `n` is `1` for `n = 1` and `0` otherwise.
  rw [← sum_smul, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
  show χ v = (if v.gcd r = 1 then 1 else 0 : ℤ) • ψ v
  have h_coprime : IsCoprime (v : ℤ) q ↔ IsCoprime (v : ℤ) M ∧ v.gcd r = 1 := by
    simp only [isCoprime_iff_coprime, hr, coprime_mul_iff_right, ← coprime_iff_gcd_eq_one]
  by_cases hv : IsCoprime (v : ℤ) q
  · have h_eq : χ v = ψ v := by simpa [h_ind] using ψ.changeLevel_eq_cast_of_dvd' ⟨r, hr⟩ hv
    simp [h_eq, (h_coprime.mp hv).2]
  · have hχ_zero : χ v = 0 := by simpa using (χ.apply_eq_zero_iff v).mpr hv
    split_ifs with h_gcd
    · simpa [hχ_zero] using
        ((ψ.apply_eq_zero_iff v).mpr fun h ↦ hv (h_coprime.mpr ⟨h, h_gcd⟩)).symm
    · rw [hχ_zero, zero_smul]

/-- The multiples of `d > 0` in `[1, X]` are the numbers `d * e` with `1 ≤ e ≤ X / d`. -/
lemma filter_dvd_Ioc_eq_image_mul {d : ℕ} (hd : 0 < d) (X : ℕ) :
    {v ∈ Ioc 0 X | d ∣ v} = (Ioc 0 (X / d)).image fun e : ℕ ↦ d * e := by
  ext v
  simp only [mem_filter, mem_image, mem_Ioc, le_div_iff_mul_le hd, mul_comm _ d, dvd_def]
  aesop

/-- If `χ` mod `q = M * r` is induced by `ψ` mod `M`, then a partial sum of `χ` is a combination of
partial sums of `ψ`, indexed by the divisors `d` of `r`, with coefficients `μ d * ψ d`. -/
lemma sum_eq_sum_divisors_of_changeLevel_eq {M r : ℕ} {ψ : DirichletCharacter ℂ M}
    (hr : q = M * r) (h_ind : changeLevel ⟨r, hr⟩ ψ = χ) (X : ℕ) :
    ∑ v ∈ Ioc 0 X, χ v = ∑ d ∈ r.divisors, μ d * ψ d * ∑ v ∈ Ioc 0 (X / d), ψ v := by
  have hr0 : r ≠ 0 := right_ne_zero_of_mul (hr.symm.trans_ne (NeZero.ne q))
  -- Swap the sums and write `v = d * e` with `1 ≤ e ≤ X / d`.
  have h_gcd (v : ℕ) : (v.gcd r).divisors = {d ∈ r.divisors | d ∣ v} := by
    grind [Nat.dvd_gcd_iff]
  calc ∑ v ∈ Ioc 0 X, χ v
      = ∑ v ∈ Ioc 0 X, ∑ d ∈ r.divisors with d ∣ v, μ d • ψ v := by
        simp only [apply_eq_sum_moebius_smul_of_changeLevel_eq hr h_ind, h_gcd]
    _ = ∑ d ∈ r.divisors, ∑ v ∈ Ioc 0 X with d ∣ v, μ d • ψ v := by
        simp only [sum_filter, sum_comm (s := Ioc 0 X)]
    _ = ∑ d ∈ r.divisors, μ d * ψ d * ∑ v ∈ Ioc 0 (X / d), ψ v := by
        refine sum_congr rfl fun d hd ↦ ?_
        rw [filter_dvd_Ioc_eq_image_mul (pos_of_mem_divisors hd)]
        simp [mul_sum, mul_assoc, (pos_of_mem_divisors hd).ne']

/-- The **Pólya–Vinogradov inequality** for initial intervals: for a non-principal Dirichlet
character `χ` mod `q` one has `|∑_{1 ≤ v ≤ X} χ v| ≤ 2 √q (1 + log q)` for all `X`. -/
theorem polya_vinogradov (hχ : χ ≠ 1) (X : ℕ) :
    ‖∑ v ∈ Ioc 0 X, χ v‖ ≤ 2 * √q * (1 + 𝒜        q) := by
  -- Apply the bound for the primitive `ψ` mod `M` that induces `χ`, once for each divisor of
  -- `r = q / M`.
  let M := χ.conductor
  have hMq : M ∣ q := χ.conductor_dvd_level
  let : NeZero M := ⟨fun hm => (NeZero.ne q) (by simpa [hm] using hMq)⟩
  let ψ := χ.primitiveCharacter
  have hψ : ψ.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have h_ind : changeLevel hMq ψ = χ := χ.changeLevel_primitiveCharacter
  obtain ⟨r, hr⟩ := exists_eq_mul_right_of_dvd hMq
  have hM : M ≠ 1 := fun h ↦ hχ (by rw [← h_ind, ψ.level_one' h, map_one])
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hM_le : (M : ℝ) ≤ q := mod_cast le_of_dvd (NeZero.pos q) hMq
  have h_term (d : ℕ) : ‖μ d * ψ d * ∑ v ∈ Ioc 0 (X / d), ψ v‖ ≤ √M * (1 + 𝒜        q) := by
    have hμ : ‖(μ d : ℂ)‖ ≤ 1 := by simpa using mod_cast abs_moebius_le_one (n := d)
    grw [norm_mul, norm_mul, hμ, ψ.norm_le_one, norm_sum_le_of_isPrimitive hψ hM, one_mul,
      one_mul, 𝒬               hM_pos hM_le]
  calc ‖∑ v ∈ Ioc 0 X, χ v‖
      ≤ #r.divisors • (√M * (1 + 𝒜        q)) := by
        grw [sum_eq_sum_divisors_of_changeLevel_eq hr h_ind, norm_sum_le]
        exact sum_le_card_nsmul _ _ _ fun (d : ℕ) _ ↦ h_term d
    _ ≤ 2 * √r * (√M * (1 + 𝒜        q)) := by
        grw [nsmul_eq_mul, card_divisors_le_two_mul_sqrt]
    _ = 2 * √q * (1 + 𝒜        q) := by
        rw [hr, 𝓭           , 𝔗             hM_pos.le]
        ring

end New

end

section

open Complex Finset NeZero Nat ZMod
open scoped NumberTheorySymbols

namespace JacobiAsymptotic

private theorem jacobi_nat_mod (a q : ℕ) : J(((a % q : ℕ) : ℤ) | q) = J((a : ℤ) | q) := by
  rw [Int.natCast_mod, ← jacobiSym.mod_left]

/-- The Jacobi symbol, as a complex Dirichlet character. -/
noncomputable def jacobiCharacter (q : ℕ) [NeZero q] : DirichletCharacter ℂ q where
  toFun a := (J((a.val : ℤ) | q) : ℂ)
  map_one' := by
    rw [← 𝓬            (R := ZMod q), ZMod.val_natCast, jacobi_nat_mod, 𝓬           ,
      jacobiSym.one_left, 𝔟           ]
  map_mul' a b := by
    rw [ZMod.val_mul, jacobi_nat_mod, 𝓭           , jacobiSym.mul_left, 𝔡           ]
  map_nonunit' a ha := by
    have h : ¬a.val.Coprime q := by
      intro h
      exact ha (by simpa using (ZMod.isUnit_iff_coprime a.val q).mpr h)
    have hz : J((a.val : ℤ) | q) = 0 := jacobiSym.eq_zero_iff_not_coprime.mpr (by
      rw [𝔹                , 𝓯                 , 𝓯                 ]
      exact h)
    exact_mod_cast hz

@[simp] theorem jacobiCharacter_apply_nat (q a : ℕ) [NeZero q] :
    jacobiCharacter q (a : ZMod q) = (J((a : ℤ) | q) : ℂ) := by
  change (J((↑((a : ZMod q).val) : ℤ) | q) : ℂ) = _
  rw [ZMod.val_natCast, jacobi_nat_mod]

private theorem jacobiCharacter_ne_one_of_value {q a : ℕ} [NeZero q]
    (ha : J((a : ℤ) | q) = -1) : jacobiCharacter q ≠ 1 := by
  intro he
  have hv : jacobiCharacter q (a : ZMod q) = -1 := by simp [ha]
  rw [he] at hv
  by_cases hunit : IsUnit (a : ZMod q)
  · rw [MulChar.one_apply hunit] at hv
    norm_num at hv
  · rw [MulChar.map_nonunit _ hunit] at hv
    norm_num at hv

private theorem exists_jacobi_neg_one_of_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    ∃ a : ℕ, J((a : ℤ) | p) = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hodd.ne_two_of_dvd_nat dvd_rfl
  obtain ⟨b, hb⟩ := quadraticChar_exists_neg_one hchar
  refine ⟨b.val, ?_⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  simpa [legendreSym] using hb

/-- If an odd prime occurs exactly once in a modulus, some Jacobi value is negative. -/
theorem exists_jacobi_neg_one_of_prime_mul {p m : ℕ} (hm : m ≠ 0)
    (hp : p.Prime) (hodd : Odd p) (hcop : p.Coprime m) : ∃ a : ℕ, J((a : ℤ) | p * m) = -1 := by
  obtain ⟨a, ha⟩ := exists_jacobi_neg_one_of_prime hp hodd
  let z := Nat.chineseRemainder hcop a 1
  have hz₁ : J((z : ℕ) | p) = J((a : ℤ) | p) := by
    exact jacobiSym.mod_left' (by exact_mod_cast z.property.1)
  have hz₂ : J((z : ℕ) | m) = J(1 | m) := by
    exact jacobiSym.mod_left' (by exact_mod_cast z.property.2)
  refine ⟨z, ?_⟩
  rw [jacobiSym.mul_right' _ hp.ne_zero hm, hz₁, hz₂, ha, jacobiSym.one_left, mul_one]

theorem jacobiCharacter_nonprincipal {q : ℕ} [NeZero q] (hq : Squarefree q) (ho : Odd q)
    (h1 : q ≠ 1) : jacobiCharacter q ≠ 1 := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h1
  have hpo := ho.of_dvd_nat hd
  obtain ⟨m, rfl⟩ := hd
  have hm : m ≠ 0 := right_ne_zero_of_mul hq.ne_zero
  obtain ⟨a, ha⟩ :=
    exists_jacobi_neg_one_of_prime_mul hm hp hpo (𝓏                             hq)
  exact jacobiCharacter_ne_one_of_value ha

/-- Two distinct odd squarefree moduli give a nonprincipal product character. -/
theorem jacobiCharacter_mul_ne_one {m n : ℕ} [NeZero (m * n)] (hm : Squarefree m)
    (hn : Squarefree n) (hmo : Odd m) (hno : Odd n) (hne : m ≠ n) : jacobiCharacter (m * n) ≠ 1 := by
  have hd : m.primeFactors ≠ n.primeFactors := by
    intro he
    exact hne ((prod_primeFactors_of_squarefree hm).symm.trans
      ((congrArg (fun s : Finset ℕ => s.prod id) he).trans (prod_primeFactors_of_squarefree hn)))
  have step {u v : ℕ} (hu : Squarefree u) (huo : Odd u) {p : ℕ}
      (hp : p ∈ u.primeFactors) (hvp : p ∉ v.primeFactors) (hv : v ≠ 0) :
      ∃ a : ℕ, J((a : ℤ) | u * v) = -1 := by
    obtain ⟨hp', hpu, _⟩ := mem_primeFactors.mp hp
    have hpv : ¬p ∣ v := fun h => hvp (mem_primeFactors.mpr ⟨hp', h, hv⟩)
    have hpo : Odd p := huo.of_dvd_nat hpu
    obtain ⟨w, rfl⟩ := hpu
    have hpw : p.Coprime w := 𝓏                             hu
    rw [mul_assoc]
    have hw : w ≠ 0 := fun hw => hu.ne_zero (by simp [hw])
    exact exists_jacobi_neg_one_of_prime_mul (mul_ne_zero hw hv) hp' hpo
      (hpw.mul_right (hp'.coprime_iff_not_dvd.mpr hpv))
  classical
  have hp : ∃ p, (p ∈ m.primeFactors ∧ p ∉ n.primeFactors) ∨
      (p ∈ n.primeFactors ∧ p ∉ m.primeFactors) := by
    by_contra! h
    exact hd (𝕤          (fun p => ⟨(h p).1, (h p).2⟩))
  obtain ⟨p, hp | hp⟩ := hp
  · obtain ⟨a, ha⟩ := step hm hmo hp.1 hp.2 hn.ne_zero
    exact jacobiCharacter_ne_one_of_value ha
  · obtain ⟨a, ha⟩ := step hn hno hp.1 hp.2 hm.ne_zero
    rw [mul_comm n m] at ha
    exact jacobiCharacter_ne_one_of_value ha

end JacobiAsymptotic

end

section

open Finset Function Nat
open scoped NumberTheorySymbols

namespace JacobiAsymptotic

noncomputable def symbol (m n : ℕ) : ℝ := (J((m : ℤ) | n) : ℝ)

theorem symbol_abs_le_one (m n : ℕ) : |symbol m n| ≤ 1 := by
  rcases jacobiSym.trichotomy (m : ℤ) n with h | h | h <;> norm_num [symbol, h]

/-- Bounds partial Jacobi sums over an arbitrary interval by subtracting two initial sums. -/
theorem symbol_interval_bound {q : ℕ} [NeZero q] (hχ : jacobiCharacter q ≠ 1) (a b : ℕ) :
    |∑ m ∈ Ioc a b, symbol m q| ≤ 4 * 𝒥         q * (1 + 𝒜        q) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast 𝒻                 (NeZero.pos q)
  have hconst : 0 ≤ 4 * 𝒥         q * (1 + 𝒜        q) := by
    have := 𝒴               hq
    positivity
  by_cases hab : a ≤ b
  · let χ := jacobiCharacter q
    have hd : Disjoint (Ioc 0 a) (Ioc a b) := by
      rw [𝓉                   ]
      intro m hm hn
      exact (mem_Ioc.mp hn).1.not_ge (mem_Ioc.mp hm).2
    have hs : ∑ m ∈ Ioc a b, χ (m : ZMod q) =
        (∑ m ∈ Ioc 0 b, χ (m : ZMod q)) - ∑ m ∈ Ioc 0 a, χ (m : ZMod q) := by
      rw [← Ioc_union_Ioc_eq_Ioc (𝓖           a) hab, 𝓒                hd, add_sub_cancel_left]
    have hc : (∑ m ∈ Ioc a b, χ (m : ZMod q)) = ((∑ m ∈ Ioc a b, symbol m q : ℝ) : ℂ) := by
      simp [χ, symbol]
    have hnorm := (norm_sub_le (∑ m ∈ Ioc 0 b, χ (m : ZMod q))
      (∑ m ∈ Ioc 0 a, χ (m : ZMod q))).trans
      (add_le_add (New.polya_vinogradov hχ b) (New.polya_vinogradov hχ a))
    rw [← hs, hc, Complex.norm_real, 𝓇               ] at hnorm
    linarith
  · simpa [𝔖                         (le_of_not_ge hab)] using hconst

private theorem finite_bilinear_l2_bound {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (t : Finset κ)
    (α : ι → ℝ) (β : κ → ℝ) (w : ι → κ → ℝ) {D C : ℝ} (hC : 0 ≤ C)
    (hdiag : ∀ j ∈ t, |∑ i ∈ s, w i j * w i j| ≤ D)
    (hoff : ∀ j ∈ t, ∀ k ∈ t, j ≠ k → |∑ i ∈ s, w i j * w i k| ≤ C) :
    (∑ i ∈ s, α i * ∑ j ∈ t, β j * w i j) ^ 2 ≤
      (∑ i ∈ s, α i ^ 2) * ((∑ j ∈ t, β j ^ 2) * (D + #t * C)) := by
  let G (j k : κ) := ∑ i ∈ s, w i j * w i k
  have hP (i : ι) : (∑ j ∈ t, β j * w i j) ^ 2 =
      ∑ j ∈ t, ∑ k ∈ t, β j * β k * (w i j * w i k) := by
    rw [pow_two, 𝓌             ]
    simp_rw [𝒯             ]
    refine 𝒞                rfl (fun _ _ => 𝒞                rfl fun _ _ => ?_)
    ring
  have hExpansion : (∑ i ∈ s, (∑ j ∈ t, β j * w i j) ^ 2) =
      ∑ j ∈ t, ∑ k ∈ t, β j * β k * G j k := by
    simp_rw [hP]
    rw [𝓨              ]
    refine 𝒞                rfl (fun _ _ => ?_)
    rw [𝓨              ]
    simp [G, 𝒯             ]
  let B₁ := ∑ j ∈ t, |β j|
  let B₂ := ∑ j ∈ t, β j ^ 2
  have hrow (j : κ) (hj : j ∈ t) :
      ∑ k ∈ t, β j * β k * G j k ≤ β j ^ 2 * D + (|β j| * B₁) * C := by
    calc
      _ ≤ ∑ k ∈ t, ((if k = j then β j ^ 2 * D else 0) + (|β j| * |β k|) * C) := by
        apply 𝒦                
        intro k hk
        have hg : β j * β k * G j k ≤ (|β j| * |β k|) * |G j k| := by
          simpa only [abs_mul] using le_abs_self (β j * β k * G j k)
        by_cases he : k = j
        · subst k
          have hsq : |β j| * |β j| = β j ^ 2 := by rw [← pow_two, sq_abs]
          rw [hsq] at hg ⊢
          simpa only [if_true, if_pos rfl] using
            (hg.trans (mul_le_mul_of_nonneg_left (hdiag j hj) (sq_nonneg _))).trans
              (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hC))
        · simpa only [he, if_false, zero_add] using hg.trans
            (mul_le_mul_of_nonneg_left (hoff j hj k hk (Ne.symm he)) (by positivity))
      _ = _ := by
        rw [𝓎                     , ← 𝓌             , ← 𝒯             ]
        simp [hj, B₁]
  have hB₁ : B₁ ^ 2 ≤ (#t : ℝ) * B₂ := by
    simpa [B₁, B₂] using sum_mul_sq_le_sq_mul_sq t (fun _ => (1 : ℝ)) (fun j => |β j|)
  have hB : (∑ i ∈ s, (∑ j ∈ t, β j * w i j) ^ 2) ≤ B₂ * (D + #t * C) := by
    rw [hExpansion]
    calc
      _ ≤ ∑ j ∈ t, (β j ^ 2 * D + (|β j| * B₁) * C) := 𝒦                 hrow
      _ = B₂ * D + (B₁ ^ 2) * C := by
        rw [𝓎                     , ← 𝓌             , ← 𝓌             , ← 𝓌             , ← pow_two]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hB₁ hC
        linarith only [h]
  exact (sum_mul_sq_le_sq_mul_sq s α (fun i => ∑ j ∈ t, β j * w i j)).trans
    (mul_le_mul_of_nonneg_left hB (𝒿                 fun _ _ => sq_nonneg _))

noncomputable def window (lo hi : ℕ → ℕ) (m n : ℕ) : ℝ :=
  if m ∈ Ioc (lo n) (hi n) then symbol m n else 0

private theorem sum_pair_window (M i j : ℕ) (lo hi : ℕ → ℕ) (hi' : i ≠ 0) (hj' : j ≠ 0) :
    ∑ m ∈ Ioc 0 M, window lo hi m i * window lo hi m j =
      ∑ m ∈ Ioc (max (lo i) (lo j)) (min M (min (hi i) (hi j))), symbol m (i * j) := by
  have hS : (Ioc 0 M).filter (fun m => m ∈ Ioc (lo i) (hi i) ∧ m ∈ Ioc (lo j) (hi j)) =
      Ioc (max (lo i) (lo j)) (min M (min (hi i) (hi j))) := by
    ext m
    simp only [mem_filter, mem_Ioc, max_lt_iff, le_min_iff]
    omega
  rw [← hS, 𝒲                ]
  refine 𝒞                rfl (fun m hm => ?_)
  by_cases hmi : m ∈ Ioc (lo i) (hi i) <;> by_cases hmj : m ∈ Ioc (lo j) (hi j) <;>
    simp [window, symbol, jacobiSym.mul_right' _ hi' hj', hmi, hmj]

/-- The Jacobi bilinear estimate with independent column windows and squared coefficient sums. -/
theorem window_l2_bound (M N : ℕ) (t : Finset ℕ) (α β : ℕ → ℝ) (lo hi : ℕ → ℕ)
    (ht : t ⊆ Ioc N (2 * N)) (hn : ∀ n ∈ t, Odd n ∧ Squarefree n) :
    (∑ m ∈ Ioc 0 M, α m * ∑ n ∈ t, β n * window lo hi m n) ^ 2 ≤
      (∑ m ∈ Ioc 0 M, α m ^ 2) * ((∑ n ∈ t, β n ^ 2) *
        ((M : ℝ) + (N : ℝ) * (8 * N * (1 + 𝒜        ((2 * N : ℝ) ^ 2))))) := by
  let C := 8 * (N : ℝ) * (1 + 𝒜        ((2 * N : ℝ) ^ 2))
  have hC : 0 ≤ C := by
    rcases eq_or_ne N 0 with rfl | hN
    · simp [C]
    · have h1 : (1 : ℝ) ≤ N := by exact_mod_cast 𝒻                 (𝒪                  hN)
      have hlog : 0 ≤ 𝒜        ((2 * N : ℝ) ^ 2) := 𝒴               (by nlinarith)
      dsimp [C]
      positivity
  have hcard : (#t : ℝ) ≤ N := by
    exact_mod_cast (𝓓                   ht).trans (by simp [two_mul])
  have hdiag (j : ℕ) (hj : j ∈ t) : |∑ m ∈ Ioc 0 M, window lo hi m j * window lo hi m j| ≤ M := by
    calc
      _ ≤ ∑ m ∈ Ioc 0 M, |window lo hi m j * window lo hi m j| := 𝒵                         _ _
      _ ≤ ∑ _ ∈ Ioc 0 M, (1 : ℝ) := by
        apply 𝒦                
        intro m hm
        by_cases h : m ∈ Ioc (lo j) (hi j)
        · simpa [window, h, abs_mul] using
            mul_le_mul (symbol_abs_le_one m j) (symbol_abs_le_one m j) (abs_nonneg _) zero_le_one
        · simp [window, h]
      _ = _ := by simp
  have hoff (i : ℕ) (hi' : i ∈ t) (j : ℕ) (hj' : j ∈ t) (hij : i ≠ j) :
      |∑ m ∈ Ioc 0 M, window lo hi m i * window lo hi m j| ≤ C := by
    have hi0 := (hn i hi').2.ne_zero
    have hj0 := (hn j hj').2.ne_zero
    have : NeZero (i * j) := ⟨mul_ne_zero hi0 hj0⟩
    rw [sum_pair_window M i j lo hi hi0 hj0]
    refine (symbol_interval_bound (jacobiCharacter_mul_ne_one (hn i hi').2 (hn j hj').2
      (hn i hi').1 (hn j hj').1 hij) _ _).trans ?_
    have hij0 : (0 : ℝ) < (i * j : ℕ) := by
      exact_mod_cast 𝒪                  (mul_ne_zero hi0 hj0)
    have hij1 : (1 : ℝ) ≤ (i * j : ℕ) := by
      exact_mod_cast 𝒻                 (𝒪                  (mul_ne_zero hi0 hj0))
    have hlim : ((i * j : ℕ) : ℝ) ≤ (2 * (N : ℝ)) ^ 2 := by
      exact_mod_cast (show i * j ≤ (2 * N) ^ 2 by
        simpa [pow_two] using Nat.mul_le_mul (mem_Ioc.mp (ht hi')).2 (mem_Ioc.mp (ht hj')).2)
    have hs := 𝓐                 hlim
    rw [𝕎            (by positivity : 0 ≤ 2 * (N : ℝ))] at hs
    have hl := 𝒬               hij0 hlim
    have hlog := 𝒴               hij1
    dsimp [C]
    calc
      _ ≤ (4 * (2 * (N : ℝ))) * (1 + 𝒜        ((2 * N : ℝ) ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity)) (add_le_add_right hl 1)
          (by positivity) (by positivity)
      _ = _ := by ring
  have hB := finite_bilinear_l2_bound (Ioc 0 M) t α β (window lo hi)
    (D := (M : ℝ)) (C := C) hC hdiag hoff
  change _ ≤ (∑ m ∈ Ioc 0 M, α m ^ 2) *
    ((∑ n ∈ t, β n ^ 2) * ((M : ℝ) + (N : ℝ) * C))
  exact hB.trans (by gcongr)

/-- A bilinear bound when each inner column is restricted to an arbitrary interval. This covers
both the product cutoff and a cutoff on the ratio of the two indices. -/
theorem window_bound (M N : ℕ) (t : Finset ℕ) (α β : ℕ → ℝ) (lo hi : ℕ → ℕ)
    (ht : t ⊆ Ioc N (2 * N)) (hα : ∀ m ∈ Ioc 0 M, |α m| ≤ 1)
    (hβ : ∀ n ∈ t, |β n| ≤ 1) (hn : ∀ n ∈ t, Odd n ∧ Squarefree n) :
    (∑ m ∈ Ioc 0 M, α m * ∑ n ∈ t, β n * window lo hi m n) ^ 2 ≤
      (M : ℝ) * ((N : ℝ) * ((M : ℝ) + (N : ℝ) * (8 * N * (1 + 𝒜        ((2 * N : ℝ) ^ 2))))) := by
  have hA : (∑ i ∈ Ioc 0 M, α i ^ 2) ≤ (M : ℝ) := by
    simpa using 𝒦                 (f := fun i => α i ^ 2) (g := fun _ => (1 : ℝ))
      (fun i hi => (sq_le_one_iff_abs_le_one _).mpr (hα i hi))
  have hB : (∑ j ∈ t, β j ^ 2) ≤ (N : ℝ) := by
    have hcard : (#t : ℝ) ≤ N := by
      exact_mod_cast (𝓓                   ht).trans (by simp [two_mul])
    refine le_trans ?_ hcard
    simpa using 𝒦                 (f := fun j => β j ^ 2) (g := fun _ => (1 : ℝ))
      (fun j hj => (sq_le_one_iff_abs_le_one _).mpr (hβ j hj))
  have hC : 0 ≤ 8 * (N : ℝ) * (1 + 𝒜        ((2 * N : ℝ) ^ 2)) := by
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · have h1 : (1 : ℝ) ≤ N := by exact_mod_cast 𝒻                 (𝒪                  hN)
      have hlog : 0 ≤ 𝒜        ((2 * N : ℝ) ^ 2) := 𝒴               (by nlinarith)
      positivity
  exact (window_l2_bound M N t α β lo hi ht hn).trans (by gcongr)

end JacobiAsymptotic

end

section

open Finset Function Nat

namespace JacobiAsymptotic

noncomputable def sfWeight (c : ℝ) (n : ℕ) : ℝ :=
  if Squarefree n then c ^ n.primeFactors.card else 0

theorem sfWeight_nonneg {c : ℝ} (hc : 0 ≤ c) (n : ℕ) : 0 ≤ sfWeight c n := by
  unfold sfWeight
  split <;> positivity

theorem sfWeight_le_one {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (n : ℕ) : sfWeight c n ≤ 1 := by
  unfold sfWeight
  split
  · exact pow_le_one₀ hc hc'
  · exact zero_le_one

@[simp] theorem sfWeight_zero (c : ℝ) : sfWeight c 0 = 0 := by simp [sfWeight]

@[simp] theorem sfWeight_one (c : ℝ) : sfWeight c 1 = 1 := by simp [sfWeight]

theorem sfWeight_mul (c : ℝ) {m n : ℕ} (h : m.Coprime n) :
    sfWeight c (m * n) = sfWeight c m * sfWeight c n := by
  by_cases hm : Squarefree m <;> by_cases hn : Squarefree n
  · simp [sfWeight, 𝓮                  h, hm, hn, h.primeFactors_mul,
      𝕥                             h.disjoint_primeFactors, pow_add]
  all_goals simp [sfWeight, 𝓮                  h, hm, hn]

theorem sfWeight_prime (c : ℝ) {p : ℕ} (hp : p.Prime) : sfWeight c p = c := by
  simp [sfWeight, hp.squarefree, hp.primeFactors]

theorem sfWeight_log_eq {c : ℝ} {n : ℕ} (hn : Squarefree n) :
    sfWeight c n * 𝒜        n = ∑ p ∈ n.primeFactors, sfWeight c (n / p) * c * 𝒜        p := by
  have hlog : 𝒜        (n : ℝ) = ∑ p ∈ n.primeFactors, 𝒜        p := by
    have hprod : (∏ p ∈ n.primeFactors, (p : ℝ)) = n := by
      rw [← 𝔁            , 𝔂                                   hn]
    rw [← 𝕊             (f := fun p : ℕ => (p : ℝ)) (fun p hp =>
      𝔒.mpr                (prime_of_mem_primeFactors hp).ne_zero), hprod]
  rw [hlog, 𝒯             ]
  refine 𝒞                rfl fun p hp => ?_
  have hpp := 𝓂                             hp
  have hd := 𝓑                           hp
  have hc : (n / p).Coprime p := 𝓏                             (by rwa [𝓔                  hd])
  conv_lhs => rw [← 𝓔                  hd, sfWeight_mul c hc, sfWeight_prime c hpp]

noncomputable def primeBelow (N : ℕ) : Finset ℕ := (Ioc 0 N).filter Nat.Prime

theorem mem_primeBelow {p N : ℕ} : p ∈ primeBelow N ↔ p.Prime ∧ p ≤ N := by
  unfold primeBelow
  simp only [mem_filter, mem_Ioc]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.pos, h.2⟩, h.1⟩⟩

theorem weighted_harmonic_le_euler {c : ℝ} (hc : 0 ≤ c) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, sfWeight c n / n ≤ ∏ p ∈ primeBelow N, (1 + c / p) := by
  classical
  let S := (Ioc 0 N).filter Squarefree
  have hre : ∑ n ∈ Ioc 0 N, sfWeight c n / n =
      ∑ n ∈ S, ∏ p ∈ n.primeFactors, c / (p : ℝ) := by
    trans ∑ n ∈ S, sfWeight c n / n
    · rw [𝒲                ]
      apply 𝒞                rfl
      intro n _
      by_cases h : Squarefree n <;> simp [sfWeight, h]
    · apply 𝒞                rfl
      intro n hn
      have he : (∏ p ∈ n.primeFactors, (p : ℝ)) = n := by
        rw [← 𝔁            , 𝔂                                   (𝒩.mp                 hn).2]
      rw [𝕡                      , 𝔬                , he, sfWeight,
        if_pos (𝒩.mp                 hn).2]
  have hinj : 𝕂         𝓧                (S : Set ℕ) := by
    intro n hn m hm he
    have h₁ := prod_primeFactors_of_squarefree (𝒩.mp                 (𝓸.mp              hn)).2
    have h₂ := prod_primeFactors_of_squarefree (𝒩.mp                 (𝓸.mp              hm)).2
    rw [he] at h₁
    exact h₁.symm.trans h₂
  have hsub : S.image 𝓧                ⊆ (primeBelow N).powerset := by
    intro t ht
    obtain ⟨n, hn, rfl⟩ := 𝔰.mp                ht
    apply 𝕢.mpr                  
    intro p hp
    have h := 𝔩.mp                    hp
    exact mem_primeBelow.mpr ⟨h.1, (𝓵             (𝒪                  h.2.2) h.2.1).trans
      (𝒳.mp              (𝒩.mp                 hn).1).2⟩
  have himage := 𝔊                (s := S) (g := 𝓧               )
    (f := fun t : Finset ℕ => ∏ p ∈ t, c / (p : ℝ)) hinj
  rw [hre, ← himage, 𝔢                  ]
  exact 𝒰                                     hsub (fun _ _ _ =>
    𝔦                  fun _ _ => div_nonneg hc (𝒢               _))

theorem weighted_log_bound {c : ℝ} (hc : 0 ≤ c) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, sfWeight c n * 𝒜        n ≤
      c * 𝒜        4 * N * ∑ n ∈ Ioc 0 N, sfWeight c n / n := by
  classical
  let S := ((Ioc 0 N).filter Squarefree).sigma 𝓧               
  let T := (Ioc 0 N).sigma (fun d => primeBelow (N / d))
  let F : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun z => ⟨z.1 / z.2, z.2⟩
  let h : (Σ _ : ℕ, ℕ) → ℝ := fun z => sfWeight c z.1 * c * 𝒜        z.2
  have hRewrite : ∑ n ∈ Ioc 0 N, sfWeight c n * 𝒜        n = ∑ z ∈ S, h (F z) := by
    unfold S F h
    rw [𝓳               ]
    trans ∑ n ∈ (Ioc 0 N).filter Squarefree, sfWeight c n * 𝒜        n
    · rw [𝒲                ]
      exact 𝒞                rfl (fun n _ => by by_cases hn : Squarefree n <;> simp [sfWeight, hn])
    · exact 𝒞                rfl (fun n hn => sfWeight_log_eq (𝒩.mp                 hn).2)
  have hinj : 𝕂         F (S : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨n, p⟩ hn ⟨m, q⟩ hm he
    have hnp := (𝒾.mp                (𝓸.mp              hn)).2
    have hmq := (𝒾.mp                (𝓸.mp              hm)).2
    have hpq : p = q := congrArg (fun z : (Σ _ : ℕ, ℕ) => z.2) he
    subst q
    have hdiv : n / p = m / p := congrArg Sigma.fst he
    have hnm : n = m := by
      simpa [𝓔                  (𝓑                           hnp),
        𝓔                  (𝓑                           hmq)] using congrArg (· * p) hdiv
    subst m
    rfl
  have hsub : S.image F ⊆ T := by
    intro z hz
    obtain ⟨⟨n, p⟩, hn, rfl⟩ := 𝔰.mp                hz
    obtain ⟨hn, hp⟩ := 𝒾.mp                hn
    have hdvd := 𝓑                           hp
    obtain ⟨hn0, hnN⟩ := 𝒳.mp              (𝒩.mp                 hn).1
    have hd0 : 0 < n / p := 𝕖           (𝓵             hn0 hdvd) (𝓂                             hp).pos
    have hdN : n / p ≤ N := (𝓊               _ _).trans hnN
    refine 𝒾.mpr                ⟨𝒳.mpr              ⟨hd0, hdN⟩, mem_primeBelow.mpr ⟨?_, ?_⟩⟩
    · exact 𝓂                             hp
    · exact (𝒱                     hd0).mpr (by rwa [mul_comm, 𝓔                  hdvd])
  have hprod : ∑ z ∈ T, h z = ∑ d ∈ Ioc 0 N, sfWeight c d * c * Chebyshev.theta (↑(N / d : ℕ)) := by
    simp only [T, h, 𝓳               , Chebyshev.theta, 𝔏                , primeBelow, 𝒯             ]
  rw [hRewrite, ← 𝔊                hinj, 𝒯             ]
  calc
    _ ≤ ∑ z ∈ T, h z := by
      refine 𝒰                                     hsub (fun z hz _ => ?_)
      have hp := (mem_primeBelow.mp (𝒾.mp                hz).2).1
      exact mul_nonneg (mul_nonneg (sfWeight_nonneg hc _) hc) (𝒴               (by exact_mod_cast hp.one_lt.le))
    _ = _ := hprod
    _ ≤ _ := by
      apply 𝒦                
      intro d hd
      have hd0 : (0 : ℝ) < d := by exact_mod_cast (mem_Ioc.mp hd).1
      have hdiv : (↑(N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := by
        exact (le_div_iff₀ hd0).mpr (by exact_mod_cast 𝓃                   N d)
      have htheta : Chebyshev.theta (↑(N / d : ℕ)) ≤ 𝒜        4 * (N / (d : ℝ)) :=
        (Chebyshev.theta_le_log4_mul_x (by positivity)).trans
          (mul_le_mul_of_nonneg_left hdiv (𝒴               (by norm_num)))
      calc
        _ ≤ sfWeight c d * c * (𝒜        4 * (N / (d : ℝ))) :=
          mul_le_mul_of_nonneg_left htheta (mul_nonneg (sfWeight_nonneg hc _) hc)
        _ = _ := by ring

private theorem prime_log_sum_le_log {m : ℕ} (hm : 0 < m) :
    ∑ p ∈ m.primeFactors, 𝒜        p ≤ 𝒜        m := by
  rw [← 𝕊             (f := fun p : ℕ => (p : ℝ)) (fun p hp =>
    𝔒.mpr                (prime_of_mem_primeFactors hp).ne_zero)]
  apply 𝒬              
  · exact 𝕟               fun p hp => by exact_mod_cast (prime_of_mem_primeFactors hp).pos
  · rw [← 𝔁            ]
    exact_mod_cast 𝓵             hm (Nat.prod_primeFactors_dvd m)

private theorem prime_log_reciprocal (N : ℕ) :
    ∑ p ∈ primeBelow N, 𝒜        p / (p : ℝ) ≤ 2 * 𝒜        N := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [primeBelow]
  have hN0 : (0 : ℝ) < N := by exact_mod_cast 𝒪                  hN
  have hcard (p : ℕ) : #((Ioc 0 N).filter (p ∣ ·)) = N / p := by
    rw [← Nat.card_multiples' N p]
    congr 1
    ext m
    simp only [mem_filter, mem_Ioc, 𝓴               , 𝔮                  ]
    omega
  have hsum : ∑ p ∈ primeBelow N, (↑(N / p : ℕ) : ℝ) * 𝒜        p =
      ∑ m ∈ Ioc 0 N, ∑ p ∈ m.primeFactors, 𝒜        p := by
    have hf (m : ℕ) (hm : m ∈ Ioc 0 N) :
        (primeBelow N).filter (· ∣ m) = m.primeFactors := by
      ext p
      rw [𝒩                , mem_primeBelow, 𝔩                   ]
      have hm0 := (𝒳.mp              hm).1
      have hmN := (𝒳.mp              hm).2
      constructor
      · rintro ⟨⟨hp, _⟩, hd⟩
        exact ⟨hp, hd, hm0.ne'⟩
      · rintro ⟨hp, hd, _⟩
        exact ⟨⟨hp, (𝓵             hm0 hd).trans hmN⟩, hd⟩
    calc
      _ = ∑ p ∈ primeBelow N, ∑ m ∈ (Ioc 0 N).filter (p ∣ ·), 𝒜        p := by
        simp only [𝓠               , hcard, nsmul_eq_mul]
      _ = ∑ m ∈ Ioc 0 N, ∑ p ∈ (primeBelow N).filter (· ∣ m), 𝒜        p := by
        simp only [𝒲                ]
        rw [𝓨              ]
      _ = _ := 𝒞                rfl (fun m hm => by rw [hf m hm])
  have hbound : ∑ p ∈ primeBelow N, (↑(N / p : ℕ) : ℝ) * 𝒜        p ≤ N * 𝒜        N := by
    rw [hsum]
    calc
      _ ≤ ∑ m ∈ Ioc 0 N, 𝒜        N := by
        refine 𝒦                 (fun m hm => ?_)
        obtain ⟨hm0, hmN⟩ := 𝒳.mp              hm
        exact (prime_log_sum_le_log hm0).trans
          (𝒬               (by exact_mod_cast hm0) (by exact_mod_cast hmN))
      _ = _ := by simp [nsmul_eq_mul]
  have hmul : (N : ℝ) * ∑ p ∈ primeBelow N, 𝒜        p / (p : ℝ) ≤
      2 * ∑ p ∈ primeBelow N, (↑(N / p : ℕ) : ℝ) * 𝒜        p := by
    simp only [𝒯             ]
    refine 𝒦                 (fun p hp => ?_)
    obtain ⟨hp, hpN⟩ := mem_primeBelow.mp hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hfloor : (N : ℝ) ≤ 2 * p * (↑(N / p : ℕ) : ℝ) := by
      have hpos := 𝕖           hpN hp.pos
      have hrem : N % p ≤ p * (N / p) := (Nat.mod_lt _ hp.pos).le.trans
        (by simpa using 𝓀                   p hpos)
      exact_mod_cast
        (calc
          N = p * (N / p) + N % p := (Nat.div_add_mod N p).symm
          _ ≤ p * (N / p) + p * (N / p) := Nat.add_le_add_left hrem _
          _ = 2 * p * (N / p) := by ring)
    have hdiv : (N : ℝ) / p ≤ 2 * (↑(N / p : ℕ) : ℝ) := by
      apply (div_le_iff₀ hp0).mpr
      simpa only [mul_right_comm (2 : ℝ)] using hfloor
    have hlog : 0 ≤ 𝒜        p := 𝒴               (by exact_mod_cast hp.one_lt.le)
    convert mul_le_mul_of_nonneg_right hdiv hlog using 1 <;> ring
  have h : (N : ℝ) * (∑ p ∈ primeBelow N, 𝒜        p / (p : ℝ)) ≤
      (N : ℝ) * (2 * 𝒜        N) := by
    linarith only [hmul, hbound]
  exact (mul_le_mul_iff_right₀ hN0).mp (by simpa only [mul_comm (N : ℝ)] using h)

private theorem rpow_series_bound {r : ℝ} (hr : r < -1) :
    (∑' n : ℕ, (n : ℝ) ^ r) ≤ 1 - 1 / (r + 1) := by
  have hs := 𝓅.mpr                      hr
  have hs' := (summable_nat_add_iff 1).mpr hs
  have h1 : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ r) =
      1 + ∑' n : ℕ, ((n + 1 + 1 : ℕ) : ℝ) ^ r := by
    simpa only [Nat.zero_add, 𝓬           , 𝕆            ] using hs'.tsum_eq_zero_add
  have ha : AntitoneOn (fun t : ℝ => t ^ r) (Set.Ici (↑(1 : ℕ) : ℝ)) := by
    intro x hx y hy hxy
    exact 𝕴                           (zero_lt_one.trans_le (by simpa using hx)) hxy (by linarith)
  have hb := ha.tsum_comp_add_le_integral 1
    (integrableOn_Ioi_rpow_of_lt hr (by norm_num))
    (fun t ht => 𝓁                (zero_lt_one.trans (by exact_mod_cast ht : (1 : ℝ) < t)).le _)
  rw [integral_Ioi_rpow_of_lt hr (by norm_num), 𝓬           , 𝕆            ] at hb
  rw [hs.tsum_eq_zero_add, Nat.cast_zero, 𝕭              (by linarith : r ≠ 0), zero_add, h1]
  rw [neg_div] at hb
  simpa only [sub_eq_add_neg, add_comm] using add_le_add_left hb 1

private theorem prime_product_rpow_bound {r : ℝ} (hr : r < -1) (N : ℕ) :
    ∏ p ∈ primeBelow N, (1 + (p : ℝ) ^ r) ≤ 1 - 1 / (r + 1) := by
  classical
  let S := (primeBelow N).powerset
  let F := fun t : Finset ℕ => ∏ p ∈ t, p
  have hF : 𝕂         F (S : Set (Finset ℕ)) := by
    intro t ht u hu he
    have hpf (v : Finset ℕ) (hv : v ∈ S) : (F v).primeFactors = v :=
      Nat.primeFactors_prod (fun p hp => (mem_primeBelow.mp (mem_powerset.mp hv hp)).1)
    exact (hpf t ht).symm.trans ((congrArg 𝓧                he).trans (hpf u hu))
  have hsum : ∑ t ∈ S.image F, (t : ℝ) ^ r = ∑ t ∈ S, ∏ p ∈ t, (p : ℝ) ^ r := by
    rw [𝔊                hF]
    refine 𝒞                rfl (fun t _ => ?_)
    rw [𝕼                    _ _ (fun p _ => 𝒢               p), ← 𝔁            ]
  rw [𝔢                  , ← show _ = _ from hsum]
  exact ((𝓅.mpr                      hr).sum_le_tsum _ (fun n _ =>
    𝓁                (𝒢               n) _)).trans (rpow_series_bound hr)

private theorem half_weight_product_bound (N : ℕ) (hN : 2 ≤ N) :
    ∏ p ∈ primeBelow N, (1 + (1 / 2 : ℝ) / p) ≤
      𝒥         (𝓍        3) * 𝒥         (1 + 𝒜        N) := by
  set L := 𝒜        (N : ℝ)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast 𝔸                 hN
  have hL : 0 < L := 𝓘            hN1
  let r := -1 - L⁻¹
  have hr : r < -1 := sub_lt_self _ (inv_pos.mpr hL)
  let x (p : ℕ) := (p : ℝ)⁻¹
  let y (p : ℕ) := (p : ℝ) ^ r
  let E (p : ℕ) := x p - y p + (p : ℝ) ^ (-2 : ℝ) / 4
  have hE (p : ℕ) (hp : p ∈ primeBelow N) :
      x p - y p ≤ 𝒜        p / (p : ℝ) / L ∧ 0 ≤ x p - y p := by
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (mem_primeBelow.mp hp).1.one_lt
    have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
    have heq : y p = x p * 𝓍        (-(𝒜        p / L)) := by
      dsimp [y, x, r]
      rw [sub_eq_add_neg, 𝓱             hp0, 𝔲                , 𝕵                    hp0]
      congr 2
      ring
    have ht : 0 ≤ 𝒜        p / L := div_nonneg (𝒴               hp1.le) hL.le
    have hq := 𝔨                   (-(𝒜        p / L))
    have hq' : 𝓍        (-(𝒜        p / L)) ≤ 1 := 𝕾.mpr                   (neg_nonpos.mpr ht)
    have hx : 0 ≤ x p := inv_nonneg.mpr hp0.le
    rw [heq]
    constructor
    · calc
        _ = x p * (1 - 𝓍        (-(𝒜        p / L))) := by ring
        _ ≤ x p * (𝒜        p / L) := mul_le_mul_of_nonneg_left (by linarith) hx
        _ = _ := by dsimp [x]; ring
    · exact sub_nonneg.mpr (by simpa using mul_le_mul_of_nonneg_left hq' hx)
  have hE_total : ∑ p ∈ primeBelow N, E p ≤ 3 := by
    have h1 : (∑ p ∈ primeBelow N, (x p - y p)) ≤ 2 := by
      calc
        _ ≤ ∑ p ∈ primeBelow N, 𝒜        p / (p : ℝ) / L :=
          𝒦                 fun p hp => (hE p hp).1
        _ = (∑ p ∈ primeBelow N, 𝒜        p / (p : ℝ)) / L := by rw [𝓷             ]
        _ ≤ 2 := (div_le_iff₀ hL).mpr (prime_log_reciprocal N)
    have h2 : (∑ p ∈ primeBelow N, (p : ℝ) ^ (-2 : ℝ)) ≤ 2 := by
      have hr2 : (-2 : ℝ) < -1 := by norm_num
      have hs := (𝓅.mpr                      hr2).sum_le_tsum (primeBelow N)
        (fun p _ => 𝓁                (𝒢               p) _)
      have hh := rpow_series_bound hr2
      rw [show (1 : ℝ) - 1 / (-2 + 1) = 2 by norm_num] at hh
      exact hs.trans hh
    dsimp [E]
    rw [𝓎                     , ← 𝓷             ]
    linarith
  have hlocal (p : ℕ) (hp : p ∈ primeBelow N) :
      (1 + (1 / 2 : ℝ) / p) ^ 2 ≤ (1 + y p) * 𝓍        (E p) := by
    have hy : 0 ≤ y p := 𝓁                (𝒢               p) _
    have hE0 : 0 ≤ E p := add_nonneg (hE p hp).2
      (div_nonneg (𝓁                (𝒢               p) _) (by norm_num))
    have heq : (p : ℝ) ^ (-2 : ℝ) = (x p) ^ 2 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, 𝓰             (𝒢               _),
        𝔇                ]
      exact (inv_pow _ _).symm
    calc
      _ = 1 + y p + E p := by dsimp [E]; rw [heq]; simp only [x, div_eq_mul_inv]; ring
      _ ≤ (1 + y p) * (E p + 1) := by nlinarith only [mul_nonneg hy hE0]
      _ ≤ _ := mul_le_mul_of_nonneg_left (𝔨                   _) (by linarith)
  have h := 𝔣                   (s := primeBelow N)
    (f := fun p : ℕ => (1 + (1 / 2 : ℝ) / p) ^ 2)
    (g := fun p : ℕ => (1 + y p) * 𝓍        (E p)) (fun _ _ => sq_nonneg _) hlocal
  rw [𝕞              , 𝕠                      , ← 𝕽           ] at h
  have hrhs : ∏ p ∈ primeBelow N, (1 + y p) ≤ 1 + L := by
    have hh := prime_product_rpow_bound hr N
    change ∏ p ∈ primeBelow N, (1 + y p) ≤ 1 - 1 / (r + 1) at hh
    convert hh using 1
    dsimp [r]
    rw [show -1 - L⁻¹ + 1 = -L⁻¹ by ring]
    field_simp [hL.ne']
    ring
  have hsq := h.trans (mul_le_mul hrhs (𝕃.mpr               hE_total)
    (𝓙            _).le (by positivity))
  have hs := 𝓐                 hsq
  rw [𝕎            (𝔦                  (fun p hp => by positivity)),
    mul_comm (1 + L), 𝔗             (𝓙            3).le] at hs
  exact hs

/-- The mean size of the squarefree weight `2 ^ (-ω(n))`. -/
theorem half_weight_mean :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 2 ≤ N →
      (∑ n ∈ Ioc 0 N, sfWeight (1 / 2) n) ≤ K * N / 𝒥         (𝒜        N) := by
  let A := 𝒜        4 * 𝒥         (𝓍        3) * 𝒥         (1 + (𝒜        2)⁻¹)
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  refine ⟨1 + A, by linarith, fun N hN => ?_⟩
  set L := 𝒜        (N : ℝ)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) < N := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hL : 0 < L := 𝓘            hN1
  have hlog2 : 0 < 𝒜        2 := 𝓘            (by norm_num)
  have hb (n : ℕ) : 0 ≤ sfWeight (1 / 2) n := sfWeight_nonneg (by norm_num) _
  let R := ⌊𝒥         N⌋₊
  have hR : R ≤ N := by
    have h := 𝓛            (𝔐                (N : ℝ))
    have hs : 𝒥         N ≤ N := 𝔵.mpr                ⟨hN0.le, by nlinarith⟩
    exact_mod_cast h.trans hs
  have hsmall : ∑ n ∈ Ioc 0 R, sfWeight (1 / 2) n ≤ 𝒥         N := by
    calc
      _ ≤ ∑ n ∈ Ioc 0 R, (1 : ℝ) :=
        𝒦                 fun n _ => sfWeight_le_one (by norm_num) (by norm_num) n
      _ = (R : ℝ) := by simp
      _ ≤ _ := 𝓛            (𝔐                (N : ℝ))
  have hlarge : (L / 2) * (∑ n ∈ Ioc R N, sfWeight (1 / 2) n) ≤
      ∑ n ∈ Ioc 0 N, sfWeight (1 / 2) n * 𝒜        n := by
    rw [𝒯             ]
    calc
      _ ≤ ∑ n ∈ Ioc R N, sfWeight (1 / 2) n * 𝒜        n := by
        refine 𝒦                 (fun n hn => ?_)
        have hlt : 𝒥         N < n := lt_of_not_ge (fun h =>
          (mem_Ioc.mp hn).1.not_ge (𝕒            h))
        have hlog := 𝒬               (𝓦.mpr             hN0) hlt.le
        rw [𝓲             hN0.le] at hlog
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hlog (hb n)
      _ ≤ _ := 𝒰                                     (𝓫                          (𝓖           R))
        (fun n hn _ => mul_nonneg (hb n) (𝒴               (by
          exact_mod_cast 𝒻                 (mem_Ioc.mp hn).1)))
  have hharm := (weighted_harmonic_le_euler (c := (1 / 2 : ℝ)) (by norm_num) N).trans
    (half_weight_product_bound N hN)
  have hlbound := (hlarge.trans (weighted_log_bound (c := (1 / 2 : ℝ)) (by norm_num) N)).trans
    (mul_le_mul_of_nonneg_left hharm (by positivity))
  have hL' : 𝒜        2 ≤ L := 𝒬               (by norm_num) hN2
  have hconst : 𝒥         (1 + L) ≤ 𝒥         (1 + (𝒜        2)⁻¹) * 𝒥         L := by
    rw [← 𝔗             (by positivity)]
    apply 𝓐                
    have ht := mul_le_mul_of_nonneg_left hL' (inv_nonneg.mpr hlog2.le)
    rw [inv_mul_cancel₀ hlog2.ne'] at ht
    linarith
  have hlarge' : ∑ n ∈ Ioc R N, sfWeight (1 / 2) n ≤ A * N / 𝒥         L := by
    have hs := 𝓦.mpr             hL
    have hh := mul_le_mul_of_nonneg_left hconst
      (show 0 ≤ (1 / 2 : ℝ) * 𝒜        4 * N * 𝒥         (𝓍        3) by positivity)
    have hin : (L / 2) * (∑ n ∈ Ioc R N, sfWeight (1 / 2) n) ≤
        (L / 2) * (A * N / 𝒥         L) := by
      calc
        _ ≤ (1 / 2 : ℝ) * 𝒜        4 * N * (𝒥         (𝓍        3) * 𝒥         (1 + L)) := hlbound
        _ ≤ (1 / 2 : ℝ) * 𝒜        4 * N *
            (𝒥         (𝓍        3) * (𝒥         (1 + (𝒜        2)⁻¹) * 𝒥         L)) := by
          rw [← mul_assoc, ← mul_assoc]
          exact hh
        _ = (A * N / 2) * 𝒥         L := by dsimp [A]; ring
        _ = (A * N / 2) * (L / 𝒥         L) := by
          rw [show L / 𝒥         L = 𝒥         L from
            (div_eq_iff hs.ne').mpr (by rw [← pow_two, 𝔃            hL.le])]
        _ = _ := by ring
    exact (mul_le_mul_iff_right₀ (by positivity : 0 < L / 2)).mp hin
  have hsmall' : 𝒥         N ≤ (N : ℝ) / 𝒥         L := by
    apply (le_div_iff₀ (𝓦.mpr             hL)).mpr
    have hLle : L ≤ N := (𝓈                          hN0).trans (sub_le_self _ zero_le_one)
    calc
      _ ≤ 𝒥         N * 𝒥         N :=
        mul_le_mul_of_nonneg_left (𝓐                 hLle) (𝔐                _)
      _ = _ := by rw [← pow_two, 𝔃            hN0.le]
  have hd : Disjoint (Ioc 0 R) (Ioc R N) := by
    rw [𝓉                   ]
    exact fun n ha hb => (mem_Ioc.mp hb).1.not_ge (mem_Ioc.mp ha).2
  rw [← 𝕧                           (𝓖           R) hR, 𝓒                hd]
  calc
    _ ≤ N / 𝒥         L + A * N / 𝒥         L := add_le_add (hsmall.trans hsmall') hlarge'
    _ = _ := by ring

end JacobiAsymptotic

end

section

open ArithmeticFunction Finset Nat
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace JacobiAsymptotic

noncomputable def twoWeight : ArithmeticFunction ℝ where
  toFun := sfWeight 2
  map_zero' := sfWeight_zero 2

theorem twoWeight_multiplicative : twoWeight.IsMultiplicative :=
  ⟨sfWeight_one 2, fun h => sfWeight_mul 2 h⟩

noncomputable def divisorCount : ArithmeticFunction ℝ :=
  (ζ : ArithmeticFunction ℝ) * ζ

theorem divisorCount_multiplicative : divisorCount.IsMultiplicative :=
  isMultiplicative_zeta.natCast.mul isMultiplicative_zeta.natCast

theorem divisorCount_eq_card (n : ℕ) : divisorCount n = (#n.divisors : ℝ) := by
  rw [divisorCount, coe_zeta_mul_apply]
  trans ∑ _ ∈ n.divisors, (1 : ℝ)
  · exact 𝒞                rfl (fun d hd => by
      rw [natCoe_apply, zeta_apply_ne (Nat.pos_of_mem_divisors hd).ne', 𝓬           ])
  · simp

theorem divisorCount_prime (p : ℕ) (hp : p.Prime) : divisorCount p = 2 := by
  simp [divisorCount_eq_card, hp.divisors, Ne.symm hp.ne_one]

theorem twoWeight_le_divisorCount (n : ℕ) : twoWeight n ≤ divisorCount n := by
  change sfWeight 2 n ≤ _
  by_cases hn : Squarefree n
  · apply le_of_eq
    rw [← divisorCount_multiplicative.prod_primeFactors hn, sfWeight, if_pos hn]
    calc
      _ = ∏ p ∈ n.primeFactors, (2 : ℝ) := by simp
      _ = _ := 𝔭                 rfl (fun p hp => (divisorCount_prime p
        (𝓂                             hp)).symm)
  · simp [sfWeight, hn, divisorCount_eq_card]

theorem twoWeight_prime_pow_ge_two {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    twoWeight (p ^ k) = 0 := by
  have hn : ¬Squarefree (p ^ k) := by
    rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
    exact fun h => (by omega : k ≠ 1) h.2
  change sfWeight 2 (p ^ k) = 0
  simp [sfWeight, hn]

noncomputable def divisorKernel : ArithmeticFunction ℝ :=
  (μ : ArithmeticFunction ℝ) * ((μ : ArithmeticFunction ℝ) * twoWeight)

theorem divisorKernel_multiplicative : divisorKernel.IsMultiplicative :=
  isMultiplicative_moebius.intCast.mul (isMultiplicative_moebius.intCast.mul twoWeight_multiplicative)

theorem divisorKernel_convolution : divisorKernel * divisorCount = twoWeight := by
  unfold divisorKernel divisorCount
  calc
    _ = (μ * ζ : ArithmeticFunction ℝ) * (μ * ζ : ArithmeticFunction ℝ) * twoWeight := by ring
    _ = _ := by simp

private theorem moebius_convolve_prime_power (f : ArithmeticFunction ℝ) {p : ℕ}
    (hp : p.Prime) (k : ℕ) :
    ((μ : ArithmeticFunction ℝ) * f) (p ^ (k + 1)) = f (p ^ (k + 1)) - f (p ^ k) := by
  rw [𝒷                           ]
  simp only [intCoe_apply]
  rw [𝔔                           
    (fun a b => (μ a : ℝ) * f b), Nat.sum_divisors_prime_pow hp]
  rw [𝔙                     , 𝔙                     ]
  have hm (j : ℕ) : μ (p ^ (j + 1 + 1)) = 0 := by
    rw [𝔾                                          hp (by omega : j + 1 + 1 ≠ 0),
      if_neg (by omega)]
  have hd : p ^ (k + 1) / p = p ^ k := by
    rw [pow_succ, 𝔳                  _ hp.pos]
  simp [hm, 𝕀                                      hp, hd, sub_eq_add_neg]
  exact add_comm _ _

theorem divisorKernel_one : divisorKernel 1 = 1 := divisorKernel_multiplicative.1

theorem divisorKernel_prime (p : ℕ) (hp : p.Prime) : divisorKernel p = 0 := by
  have ha : twoWeight p = 2 := sfWeight_prime 2 hp
  have hinner : ((μ : ArithmeticFunction ℝ) * twoWeight) p = twoWeight p - twoWeight 1 := by
    simpa only [zero_add, pow_one, pow_zero] using moebius_convolve_prime_power twoWeight hp 0
  have h :
      divisorKernel p = ((μ : ArithmeticFunction ℝ) * twoWeight) p -
        ((μ : ArithmeticFunction ℝ) * twoWeight) 1 := by
    simpa only [divisorKernel, zero_add, pow_one, pow_zero] using
      moebius_convolve_prime_power ((μ : ArithmeticFunction ℝ) * twoWeight) hp 0
  rw [h, hinner]
  have hmul : ((μ : ArithmeticFunction ℝ) * twoWeight).IsMultiplicative :=
    isMultiplicative_moebius.intCast.mul twoWeight_multiplicative
  norm_num [ha, twoWeight_multiplicative.1, hmul.1]

theorem divisorKernel_prime_sq (p : ℕ) (hp : p.Prime) : divisorKernel (p ^ 2) = -3 := by
  have ha : twoWeight p = 2 := sfWeight_prime 2 hp
  calc
    _ = (twoWeight (p ^ 2) - twoWeight p) - (twoWeight p - twoWeight 1) := by
      rw [divisorKernel, moebius_convolve_prime_power _ hp 1,
        moebius_convolve_prime_power _ hp 1]
      simpa only [zero_add, pow_zero, pow_one] using congrArg
        (fun x => twoWeight (p ^ 2) - twoWeight p - x)
        (moebius_convolve_prime_power twoWeight hp 0)
    _ = _ := by norm_num [ha, twoWeight_multiplicative.1, twoWeight_prime_pow_ge_two hp le_rfl]

theorem divisorKernel_prime_cube (p : ℕ) (hp : p.Prime) : divisorKernel (p ^ 3) = 2 := by
  have ha : twoWeight p = 2 := sfWeight_prime 2 hp
  rw [divisorKernel, moebius_convolve_prime_power _ hp 2,
    moebius_convolve_prime_power _ hp 2, moebius_convolve_prime_power _ hp 1]
  norm_num [ha, twoWeight_prime_pow_ge_two hp (show 2 ≤ 3 by omega),
    twoWeight_prime_pow_ge_two hp le_rfl]

theorem divisorKernel_prime_pow_ge_four {p k : ℕ} (hp : p.Prime) (hk : 4 ≤ k) :
    divisorKernel (p ^ k) = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 + 1 + 1 := ⟨k - 4, by omega⟩
  rw [divisorKernel, moebius_convolve_prime_power _ hp (j + 2 + 1),
    moebius_convolve_prime_power _ hp (j + 2 + 1), moebius_convolve_prime_power _ hp (j + 2)]
  simp only [twoWeight_prime_pow_ge_two hp (show 2 ≤ j + 2 + 1 + 1 by omega),
    twoWeight_prime_pow_ge_two hp (show 2 ≤ j + 2 + 1 by omega),
    twoWeight_prime_pow_ge_two hp (show 2 ≤ j + 2 by omega), sub_zero]

end JacobiAsymptotic

end

section

open ArithmeticFunction Finset Nat
open scoped ArithmeticFunction.zeta

namespace JacobiAsymptotic

/-- Reindex by the two positive factors under the product cutoff. -/
theorem sum_factor_pairs {R : Type*} [AddCommMonoid R] (N : ℕ) (f : ℕ → ℕ → R) :
    ∑ n ∈ Ioc 0 N, ∑ z ∈ n.divisorsAntidiagonal, f z.1 z.2 =
      ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 (N / a), f a b := by
  rw [← 𝓳                (Ioc 0 N) Nat.divisorsAntidiagonal
      (fun z => f z.2.1 z.2.2),
    ← 𝓳                (Ioc 0 N) (fun a => Ioc 0 (N / a)) (fun z => f z.1 z.2)]
  refine 𝔉                (fun z => ⟨z.2.1, z.2.2⟩) (fun z => ⟨z.1 * z.2, (z.1, z.2)⟩)
    ?_ ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · rintro ⟨n, a, b⟩ hz
    obtain ⟨hn, hab⟩ := 𝒾.mp                hz
    have hpair : a * b = n ∧ n ≠ 0 := 𝒹.mp                            hab
    obtain ⟨rfl, hn0⟩ := hpair
    have ha : 0 < a := 𝒪                  (left_ne_zero_of_mul hn0)
    have hb : 0 < b := 𝒪                  (right_ne_zero_of_mul hn0)
    have hm := (𝒳.mp              hn).2
    exact 𝒾.mpr                ⟨mem_Ioc.mpr ⟨ha, (𝓗                       a hb).trans hm⟩,
      mem_Ioc.mpr ⟨hb, (𝒱                     ha).mpr (by rwa [mul_comm])⟩⟩
  · rintro ⟨a, b⟩ hz
    obtain ⟨ha, hb⟩ := 𝒾.mp                hz
    obtain ⟨ha0, _⟩ := 𝒳.mp              ha
    obtain ⟨hb0, hbN⟩ := 𝒳.mp              hb
    have hab : a * b ≤ N := by rw [mul_comm]; exact (𝒱                     ha0).mp hbN
    exact 𝒾.mpr                ⟨𝒳.mpr              ⟨𝕔           ha0 hb0, hab⟩,
      𝒹.mpr                            ⟨rfl, (𝕔           ha0 hb0).ne'⟩⟩
  · rintro ⟨n, a, b⟩ hz
    have hpair : a * b = n := (𝒹.mp                            (𝒾.mp                hz).2).1
    subst n
    rfl

noncomputable def divisorSummatory (X : ℝ) : ℝ :=
  ∑ n ∈ Ioc 0 ⌊X⌋₊, divisorCount n

theorem divisorSummatory_eq_floor (X : ℝ) :
    divisorSummatory X = ∑ a ∈ Ioc 0 ⌊X⌋₊, (⌊X / (a : ℝ)⌋₊ : ℝ) := by
  unfold divisorSummatory
  simp only [divisorCount, 𝒷                           ]
  rw [sum_factor_pairs _ (fun a b => ((ζ : ArithmeticFunction ℝ) a) * ((ζ : ArithmeticFunction ℝ) b))]
  refine 𝒞                rfl (fun a ha => ?_)
  have ha0 := (𝒳.mp              ha).1.ne'
  trans ∑ _ ∈ Ioc 0 (⌊X⌋₊ / a), (1 : ℝ)
  · refine 𝒞                rfl (fun b hb => ?_)
    have hb0 := (𝒳.mp              hb).1.ne'
    simp [𝒽                              , zeta_apply_ne ha0, zeta_apply_ne hb0]
  · simp [𝓢                    ]

theorem harmonic_Ioc (N : ℕ) : ∑ a ∈ Ioc 0 N, (a : ℝ)⁻¹ = (harmonic N : ℝ) := by
  have h : Ioc 0 N = Icc 1 N := by
    ext n
    simp only [mem_Ioc, mem_Icc]
    omega
  simp only [h, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

theorem divisorSummatory_error {X : ℝ} (hX : 1 ≤ X) :
    |divisorSummatory X - X * 𝒜        X| ≤ X := by
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hUpper : divisorSummatory X ≤ X * (harmonic ⌊X⌋₊ : ℝ) := by
    rw [divisorSummatory_eq_floor, ← harmonic_Ioc, 𝒯             ]
    refine 𝒦                 (fun n _ => ?_)
    simpa only [div_eq_mul_inv] using 𝓛            (div_nonneg hX0 (𝒢               n))
  have hLower : X * (harmonic ⌊X⌋₊ : ℝ) - X ≤ divisorSummatory X := by
    have hlocal : ∑ n ∈ Ioc 0 ⌊X⌋₊, (X * (n : ℝ)⁻¹ - 1) ≤ divisorSummatory X := by
      rw [divisorSummatory_eq_floor]
      refine 𝒦                 (fun n _ => ?_)
      have h := sub_le_iff_le_add.mpr (𝓼                    (X / (n : ℝ))).le
      simpa only [← div_eq_mul_inv] using h
    rw [𝕙                     , ← 𝒯             , harmonic_Ioc, 𝓠               , 𝔎           ,
      𝔞           , nsmul_eq_mul, mul_one] at hlocal
    have hf := 𝓛            hX0
    linarith only [hlocal, hf]
  apply abs_le.mpr
  constructor
  · have hh := mul_le_mul_of_nonneg_left (log_le_harmonic_floor X hX0) hX0
    linarith only [hh, hLower]
  · have hh := mul_le_mul_of_nonneg_left (harmonic_floor_le_one_add_log X hX) hX0
    linarith only [hh, hUpper]

theorem convolution_harmonic_le (N : ℕ) (f g : ArithmeticFunction ℝ)
    (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) :
    (∑ n ∈ Ioc 0 N, (f * g) n / n) ≤
      (∑ a ∈ Ioc 0 N, f a / a) * ∑ b ∈ Ioc 0 N, g b / b := by
  have hre : ∑ n ∈ Ioc 0 N, (f * g) n / n =
      ∑ n ∈ Ioc 0 N, ∑ z ∈ n.divisorsAntidiagonal, (f z.1 / z.1) * (g z.2 / z.2) := by
    refine 𝒞                rfl (fun n hn => ?_)
    rw [𝒷                           , 𝓷             ]
    refine 𝒞                rfl (fun z hz => ?_)
    rw [← (𝒹.mp                            hz).1, 𝓭           ]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hre, sum_factor_pairs _ (fun a b => (f a / (a : ℝ)) * (g b / (b : ℝ))), 𝓌             ]
  refine 𝒦                 (fun a _ => ?_)
  rw [← 𝒯             ]
  exact mul_le_mul_of_nonneg_left (𝒰                                    
    (𝔓                           (𝓊               N a))
    (fun n _ _ => div_nonneg (hg n) (𝒢               n))) (div_nonneg (hf a) (𝒢               a))

theorem zeta_harmonic (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ((ζ : ArithmeticFunction ℝ) n) / n = (harmonic N : ℝ) := by
  rw [← harmonic_Ioc]
  refine 𝒞                rfl (fun n hn => ?_)
  rw [𝒽                              , zeta_apply_ne (𝒳.mp              hn).1.ne', 𝓬           , one_div]

theorem divisorCount_harmonic (N : ℕ) :
    ∑ n ∈ Ioc 0 N, divisorCount n / n ≤ (harmonic N : ℝ) ^ 2 := by
  have hz : ∀ n : ℕ, 0 ≤ (ζ : ArithmeticFunction ℝ) n := fun n => by
    rw [𝒽                              ]
    positivity
  simpa only [divisorCount, zeta_harmonic, pow_two] using convolution_harmonic_le N _ _ hz hz

theorem twoWeight_square_le (n : ℕ) : twoWeight n ^ 2 ≤ (divisorCount * divisorCount) n := by
  by_cases hn : Squarefree n
  · have hp (p : ℕ) (hp : p.Prime) : (divisorCount * divisorCount) p = 4 := by
      rw [𝒷                           , 𝔔                            (fun a b =>
        divisorCount a * divisorCount b), hp.divisors]
      simp [𝔪                , Ne.symm hp.ne_one, divisorCount_multiplicative.1,
        divisorCount_prime p hp, Nat.div_self hp.pos]
      norm_num
    have H := (divisorCount_multiplicative.mul divisorCount_multiplicative).prod_primeFactors hn
    rw [← H]
    have he : twoWeight n = (2 : ℝ) ^ n.primeFactors.card := by
      change sfWeight 2 n = _
      simp [sfWeight, hn]
    apply le_of_eq
    rw [he, ← pow_mul, mul_comm, pow_mul]
    calc
      _ = ∏ _ ∈ n.primeFactors, (4 : ℝ) := by norm_num [𝔬                ]
      _ = _ := 𝔭                 rfl (fun p h => (hp p (𝓂                             h)).symm)
  · have h : twoWeight n = 0 := by change sfWeight 2 n = 0; simp [sfWeight, hn]
    rw [h, zero_pow (by decide : 2 ≠ 0), 𝒷                           ]
    exact 𝒿                 fun z _ => mul_nonneg (by simp [divisorCount_eq_card])
      (by simp [divisorCount_eq_card])

theorem twoWeight_square_harmonic (N : ℕ) :
    ∑ n ∈ Ioc 0 N, twoWeight n ^ 2 / n ≤ (harmonic N : ℝ) ^ 4 := by
  have hD : ∀ n : ℕ, 0 ≤ divisorCount n := fun n => by simp [divisorCount_eq_card]
  have hnonneg : 0 ≤ ∑ n ∈ Ioc 0 N, divisorCount n / n :=
    𝒿                 fun n _ => div_nonneg (hD n) (𝒢               n)
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, (divisorCount * divisorCount) n / n :=
      𝒦                 fun n _ => div_le_div_of_nonneg_right (twoWeight_square_le n) (𝒢               n)
    _ ≤ (∑ n ∈ Ioc 0 N, divisorCount n / n) * ∑ n ∈ Ioc 0 N, divisorCount n / n :=
      convolution_harmonic_le N _ _ hD hD
    _ ≤ (harmonic N : ℝ) ^ 2 * (harmonic N : ℝ) ^ 2 :=
      mul_le_mul (divisorCount_harmonic N) (divisorCount_harmonic N) hnonneg (sq_nonneg _)
    _ = _ := by ring

end JacobiAsymptotic

end

section

open ArithmeticFunction Finset Nat

namespace JacobiAsymptotic

noncomputable def kernelTerm (r : ℝ) (n : ℕ) : ℝ := divisorKernel n * (n : ℝ) ^ r

@[simp] theorem kernelTerm_zero (r : ℝ) : kernelTerm r 0 = 0 := by
  simp [kernelTerm, 𝓋                          ]

@[simp] theorem kernelTerm_one (r : ℝ) : kernelTerm r 1 = 1 := by
  simp [kernelTerm, divisorKernel_one]

theorem kernelTerm_mul (r : ℝ) {m n : ℕ} (h : m.Coprime n) :
    kernelTerm r (m * n) = kernelTerm r m * kernelTerm r n := by
  rw [kernelTerm, divisorKernel_multiplicative.2 h, 𝓭           ,
    𝕹             (𝒢               m) (𝒢               n)]
  unfold kernelTerm
  ring

private theorem kernelTerm_prime_pow (r : ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    kernelTerm r (p ^ k) = if k = 0 then 1
      else if k = 2 then -3 * (p : ℝ) ^ (2 * r)
      else if k = 3 then 2 * (p : ℝ) ^ (3 * r) else 0 := by
  have hp0 : (0 : ℝ) ≤ p := 𝒢               p
  rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k by omega with
    rfl | rfl | rfl | rfl | hk
  · simp
  · simp [kernelTerm, divisorKernel_prime p hp]
  · norm_num [kernelTerm, divisorKernel_prime_sq p hp, 𝕓           , 𝓿             hp0,
      𝕲            ]
  · norm_num [kernelTerm, divisorKernel_prime_cube p hp, 𝕓           , 𝓿             hp0,
      𝕳                    ]
  · simp [kernelTerm, divisorKernel_prime_pow_ge_four hp hk, show k ≠ 0 by omega,
      show k ≠ 2 by omega, show k ≠ 3 by omega]

private theorem kernelTerm_prime_hasSum (r : ℝ) {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => kernelTerm r (p ^ k))
      (1 - 3 * (p : ℝ) ^ (2 * r) + 2 * (p : ℝ) ^ (3 * r)) := by
  have h (k : ℕ) (hk : k ∉ 𝔘            4) : kernelTerm r (p ^ k) = 0 := by
    have hge : 4 ≤ k := le_of_not_gt fun hlt => hk (𝓴.mpr                hlt)
    rw [kernelTerm, divisorKernel_prime_pow_ge_four hp hge, zero_mul]
  have hsum : Summable (fun k : ℕ => kernelTerm r (p ^ k)) := summable_of_ne_finset_zero h
  have hs := hsum.hasSum
  rw [tsum_eq_sum h] at hs
  convert hs using 1
  simp only [𝔛                    , 𝔫                , 𝔯               , kernelTerm_prime_pow r hp]
  norm_num
  ring

private theorem abs_kernelTerm_prime_hasSum (r : ℝ) {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => |kernelTerm r (p ^ k)|)
      (1 + 3 * (p : ℝ) ^ (2 * r) + 2 * (p : ℝ) ^ (3 * r)) := by
  have h (k : ℕ) (hk : k ∉ 𝔘            4) : |kernelTerm r (p ^ k)| = 0 := by
    have hge : 4 ≤ k := le_of_not_gt fun hlt => hk (𝓴.mpr                hlt)
    rw [kernelTerm, divisorKernel_prime_pow_ge_four hp hge, zero_mul, abs_zero]
  have hsum : Summable (fun k : ℕ => |kernelTerm r (p ^ k)|) := summable_of_ne_finset_zero h
  have hs := hsum.hasSum
  rw [tsum_eq_sum h] at hs
  convert hs using 1
  simp only [𝔛                    , 𝔫                , 𝔯               , kernelTerm_prime_pow r hp]
  have h2 : 0 ≤ (p : ℝ) ^ (2 * r) := 𝓁                (𝒢               _) _
  have h3 : 0 ≤ (p : ℝ) ^ (3 * r) := 𝓁                (𝒢               _) _
  norm_num [abs_mul, abs_of_nonneg h2, abs_of_nonneg h3]

/-- The convolution correction is absolutely summable at every real exponent below −1/2. -/
theorem kernelTerm_abs_summable {r : ℝ} (hr : r < -(1 / 2 : ℝ)) :
    Summable (fun n => |kernelTerm r n|) := by
  let f (n : ℕ) := |kernelTerm r n|
  let g (n : ℕ) := 5 * (n : ℝ) ^ (2 * r)
  have hg0 (n : ℕ) : 0 ≤ g n := by dsimp [g]; positivity
  have hg : Summable g := (𝓅.mpr                      (by linarith : 2 * r < -1)).mul_left 5
  have hf₁ : f 1 = 1 := by simp [f]
  have hf_mul {m n : ℕ} (hmn : m.Coprime n) : f (m * n) = f m * f n := by
    simp only [f, kernelTerm_mul r hmn, abs_mul]
  have hlocal {p : ℕ} (hp : p.Prime) :
      (∑' k : ℕ, f (p ^ k)) ≤ 1 + g p := by
    rw [(abs_kernelTerm_prime_hasSum r hp).tsum_eq]
    have hpow := 𝔍                                (by exact_mod_cast hp.one_lt.le : (1 : ℝ) ≤ p)
      (show 3 * r ≤ 2 * r by linarith)
    dsimp [g]
    linarith
  refine summable_of_sum_le (c := 𝓍        (∑' n, g n)) (fun n => abs_nonneg _) (fun s => ?_)
  let N := s.sup id + 1
  have hs (n : ℕ) (hn : n ∈ s) (hn0 : n ≠ 0) : n ∈ 𝓜                 N := by
    refine 𝔥.mpr                     ⟨hn0, fun p hp => ?_⟩
    have hpn := 𝓵             (𝒪                  hn0) (Nat.dvd_of_mem_primeFactorsList hp)
    have hnN : n ≤ s.sup id := 𝕣             (f := id) hn
    exact 𝔷                 (hpn.trans hnN)
  have hEuler := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum hf₁
    (@hf_mul) (fun hp => (abs_kernelTerm_prime_hasSum r hp).summable.congr
      (fun k => by simp only [𝓇               , f, abs_abs])) N
  have hsum : Summable (fun n : 𝓜                 N => f n) := hEuler.1.of_norm
  have hInd : Summable (𝔚             (𝓜                 N) f) :=
    summable_subtype_iff_indicator.mp hsum
  calc
    _ = ∑ n ∈ s, 𝔚             (𝓜                 N) f n := by
      refine 𝒞                rfl (fun n hn => ?_)
      by_cases hn0 : n = 0
      · subst n
        simp [f, 𝔥                    ]
      · rw [Set.indicator_of_mem (hs n hn hn0)]
    _ ≤ ∑' n, 𝔚             (𝓜                 N) f n :=
      hInd.sum_le_tsum _ (fun n _ => Set.indicator_nonneg (fun _ _ => abs_nonneg _) _)
    _ = ∏ p ∈ N.primesBelow, ∑' k : ℕ, f (p ^ k) := by
      rw [← _root_.tsum_subtype, hEuler.2.tsum_eq]
    _ ≤ ∏ p ∈ N.primesBelow, (1 + g p) := 𝔣                  
      (fun _ _ => tsum_nonneg fun _ => abs_nonneg _)
      (fun p hp => hlocal (prime_of_mem_primesBelow hp))
    _ ≤ 𝓍        (∑ p ∈ N.primesBelow, g p) := 𝕸                            _ hg0
    _ ≤ _ := 𝕃.mpr               (hg.sum_le_tsum _ (fun n _ => hg0 n))

noncomputable def kernelEulerFactor (p : 𝓥         ) : ℝ :=
  (1 + 2 / (p.val : ℝ)) * (1 - 1 / (p.val : ℝ)) ^ 2

private theorem kernelEulerFactor_poly (p : 𝓥         ) :
    kernelEulerFactor p = 1 - 3 * (p.val : ℝ) ^ (-2 : ℝ) + 2 * (p.val : ℝ) ^ (-3 : ℝ) := by
  have hp : (p.val : ℝ) ≠ 0 := 𝔒.mpr                p.prop.ne_zero
  simp only [kernelEulerFactor, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
    show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, 𝓰             (𝒢               _), 𝔇                ]
  field_simp [hp]
  ring

theorem kernelTerm_euler_hasProd :
    HasProd kernelEulerFactor (∑' n : ℕ, kernelTerm (-1) n) := by
  have hs := kernelTerm_abs_summable (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
  have hh := EulerProduct.eulerProduct_hasProd (kernelTerm_one (-1)) (@kernelTerm_mul (-1))
    (by simpa only [𝓇               ] using hs) (kernelTerm_zero (-1))
  have he : (fun p : 𝓥          => ∑' k : ℕ, kernelTerm (-1) (p.val ^ k)) = kernelEulerFactor := by
    funext p
    rw [(kernelTerm_prime_hasSum (-1) p.prop).tsum_eq, kernelEulerFactor_poly]
    norm_num
  rwa [he] at hh

theorem kernelEuler_pos : 0 < ∏' p : 𝓥         , kernelEulerFactor p := by
  have hpos (p : 𝓥         ) : 0 < kernelEulerFactor p := by
    have hp : (1 : ℝ) < p.val := by exact_mod_cast p.prop.one_lt
    have h : 0 < 1 - 1 / (p.val : ℝ) :=
      sub_pos.mpr ((div_lt_one (by positivity)).mpr hp)
    have ha : 0 < 1 + 2 / (p.val : ℝ) := by positivity
    exact mul_pos ha (pow_pos h _)
  have h2 : Summable (fun p : 𝓥          => (p.val : ℝ) ^ (-2 : ℝ)) :=
    (𝓅.mpr                      (by norm_num)).comp_injective Subtype.val_injective
  have h3 : Summable (fun p : 𝓥          => (p.val : ℝ) ^ (-3 : ℝ)) :=
    (𝓅.mpr                      (by norm_num)).comp_injective Subtype.val_injective
  have hlog := 𝕮                                    
    ((h2.mul_left (-3 : ℝ)).add (h3.mul_left (2 : ℝ)))
  have hlog' : Summable fun p => 𝒜        (kernelEulerFactor p) :=
    hlog.congr fun p => by rw [kernelEulerFactor_poly]; congr 1; ring
  rw [← 𝕷                       hpos hlog']
  exact 𝓙            _

end JacobiAsymptotic

end

section

open ArithmeticFunction Filter Finset Nat
open scoped Topology

namespace JacobiAsymptotic

noncomputable def twoSummatory (X : ℝ) : ℝ :=
  ∑ n ∈ Ioc 0 ⌊X⌋₊, twoWeight n

theorem twoSummatory_convolution (X : ℝ) :
    twoSummatory X = ∑ d ∈ Ioc 0 ⌊X⌋₊, divisorKernel d * divisorSummatory (X / d) := by
  rw [twoSummatory, ← divisorKernel_convolution]
  simp only [𝒷                           ]
  rw [sum_factor_pairs _ (fun a b => divisorKernel a * divisorCount b)]
  simp only [divisorSummatory, 𝓢                    , 𝒯             ]

theorem divisorSummatory_nonneg (X : ℝ) : 0 ≤ divisorSummatory X :=
  𝒿                 (fun n _ => by simp [divisorCount_eq_card])

theorem divisorSummatory_of_lt_one {X : ℝ} (h0 : 0 ≤ X) (hX : X < 1) :
    divisorSummatory X = 0 := by
  have hf : ⌊X⌋₊ = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro h
    exact hX.not_ge ((show (1 : ℝ) ≤ ⌊X⌋₊ by exact_mod_cast 𝒻                 h).trans
      (𝓛            h0))
  simp [divisorSummatory, hf]

theorem kernelTerm_inv (n : ℕ) : kernelTerm (-1) n = divisorKernel n / n := by
  rw [kernelTerm, 𝔲                , div_eq_mul_inv]

private theorem tendsto_axis_column (d : ℕ) :
    Tendsto (fun X : ℝ => divisorKernel d * (divisorSummatory (X / d) / (X * 𝒜        X)))
      atTop (𝓝 (kernelTerm (-1) d)) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simpa only [𝓋                          , zero_mul, kernelTerm_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0))
  have hd0 : (0 : ℝ) < d := by exact_mod_cast 𝒪                  hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast 𝒶.mpr                      hd
  have hlogd := 𝒴               hd1
  have ht : Tendsto (fun X : ℝ => (1 + 𝒜        d) / ((d : ℝ) * 𝒜        X)) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp 𝓚                     ).const_mul ((1 + 𝒜        d) / d)
    convert h using 1
    · funext X
      simp only [𝓹                  , div_eq_mul_inv, mul_inv_rev]
      ring
    · simp
  have hlim : Tendsto (fun X : ℝ => divisorSummatory (X / d) / (X * 𝒜        X))
      atTop (𝓝 (1 / (d : ℝ))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [eventually_ge_atTop (max (2 : ℝ) d)] with X hX
    have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
    have hX0 : 0 < X := by linarith
    have hlogX : 0 < 𝒜        X := 𝓘            (by linarith)
    have hy : 1 ≤ X / (d : ℝ) := (le_div_iff₀ hd0).mpr (by simpa using (le_max_right _ _).trans hX)
    have hy0 : 0 ≤ X / (d : ℝ) := zero_le_one.trans hy
    have he : divisorSummatory (X / d) / (X * 𝒜        X) - 1 / (d : ℝ) =
        (divisorSummatory (X / d) - (X / d) * 𝒜        (X / d) -
          (X / d) * 𝒜        d) / (X * 𝒜        X) := by
      rw [𝔜            hX0.ne' hd0.ne']
      field_simp [hX0.ne', hlogX.ne', hd0.ne']
      ring
    rw [norm_norm, 𝓇               , he, abs_div, abs_of_pos (mul_pos hX0 hlogX)]
    calc
      _ ≤ ((X / (d : ℝ)) + (X / (d : ℝ)) * 𝒜        d) / (X * 𝒜        X) := by
        apply div_le_div_of_nonneg_right _ (mul_pos hX0 hlogX).le
        refine (abs_sub _ _).trans (add_le_add (divisorSummatory_error hy) ?_)
        rw [abs_of_nonneg (mul_nonneg hy0 hlogd)]
      _ = _ := by field_simp [hd0.ne', hX0.ne', hlogX.ne']
  simpa only [kernelTerm_inv, one_div, div_eq_mul_inv, one_mul] using hlim.const_mul (divisorKernel d)

private theorem axis_column_bound {X : ℝ} (hX : 𝓍        1 ≤ X) (d : ℕ) :
    ‖divisorKernel d * (divisorSummatory (X / d) / (X * 𝒜        X))‖ ≤
      2 * |kernelTerm (-1) d| := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [𝓋                          ]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast 𝒪                  hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast 𝒶.mpr                      hd
  have hX0 : 0 < X := (𝓙            _).trans_le hX
  have hlog : 1 ≤ 𝒜        X := by
    simpa only [𝕻           ] using 𝒬               (𝓙            (1 : ℝ)) hX
  have hlog0 : 0 < 𝒜        X := zero_lt_one.trans_le hlog
  have hy0 : 0 ≤ X / (d : ℝ) := div_nonneg hX0.le hd0.le
  have hmain : divisorSummatory (X / d) ≤ (X / (d : ℝ)) * (2 * 𝒜        X) := by
    by_cases hy : 1 ≤ X / (d : ℝ)
    · have hs := (abs_le.mp (divisorSummatory_error hy)).2
      have hY : X / (d : ℝ) ≤ X := div_le_self hX0.le hd1
      have hlogY := 𝒬               (zero_lt_one.trans_le hy) hY
      calc
        _ ≤ (X / (d : ℝ)) * (𝒜        (X / d) + 1) := by linarith only [hs]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hy0
    · rw [divisorSummatory_of_lt_one hy0 (lt_of_not_ge hy)]
      positivity
  have hratio : divisorSummatory (X / d) / (X * 𝒜        X) ≤ 2 / (d : ℝ) := by
    apply (div_le_iff₀ (mul_pos hX0 hlog0)).mpr
    rw [show (2 / (d : ℝ)) * (X * 𝒜        X) = (X / (d : ℝ)) * (2 * 𝒜        X) by ring]
    exact hmain
  rw [𝓇               , abs_mul, abs_of_nonneg (div_nonneg (divisorSummatory_nonneg _)
    (mul_pos hX0 hlog0).le), kernelTerm_inv, abs_div, abs_of_pos hd0]
  exact (mul_le_mul_of_nonneg_left hratio (abs_nonneg (divisorKernel d))).trans_eq (by ring)

/-- The denominator-one contribution has the predicted Euler-product leading coefficient. -/
theorem tendsto_twoSummatory :
    Tendsto (fun X : ℝ => twoSummatory X / (X * 𝒜        X)) atTop
      (𝓝 (∏' p : 𝓥         , kernelEulerFactor p)) := by
  have hsum := (kernelTerm_abs_summable (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).mul_left 2
  have hlim := tendsto_tsum_of_dominated_convergence hsum tendsto_axis_column
    (eventually_ge_atTop (𝓍        1) |>.mono fun _ h d => axis_column_bound h d)
  rw [← kernelTerm_euler_hasProd.tprod_eq] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
  rw [twoSummatory_convolution, 𝓷             , tsum_eq_sum (s := Ioc 0 ⌊X⌋₊)]
  · exact 𝒞                rfl (fun d _ => by ring)
  · intro d hd
    rcases eq_or_ne d 0 with rfl | hd0
    · simp [𝓋                          ]
    have hdpos : (0 : ℝ) < d := by exact_mod_cast 𝒪                  hd0
    have hdgt : ⌊X⌋₊ < d := lt_of_not_ge (fun h => hd (mem_Ioc.mpr ⟨𝒪                  hd0, h⟩))
    have hy : X / (d : ℝ) < 1 := by
      apply (div_lt_one hdpos).mpr
      have hh : (⌊X⌋₊ : ℝ) + 1 ≤ d := by exact_mod_cast 𝒻                 hdgt
      exact (𝓼                    X).trans_le hh
    simp [divisorSummatory_of_lt_one (div_nonneg hX hdpos.le) hy]

end JacobiAsymptotic

end

section

open ArithmeticFunction Finset Nat
open scoped ArithmeticFunction.zeta NumberTheorySymbols

namespace JacobiAsymptotic

private theorem prefix_interval_bound (χ : ℕ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hp : ∀ N, |∑ j ∈ Ioc 0 N, χ j| ≤ K) (a b : ℕ) :
    |∑ j ∈ Ioc a b, χ j| ≤ 2 * K := by
  by_cases hab : a ≤ b
  · have hd : Disjoint (Ioc 0 a) (Ioc a b) :=
      𝓉.mpr                    fun n hn hm => (mem_Ioc.mp hm).1.not_ge (mem_Ioc.mp hn).2
    have he : ∑ j ∈ Ioc a b, χ j = (∑ j ∈ Ioc 0 b, χ j) - ∑ j ∈ Ioc 0 a, χ j := by
      rw [← Ioc_union_Ioc_eq_Ioc (𝓖           a) hab, 𝓒                hd, add_sub_cancel_left]
    rw [he]
    exact (abs_sub _ _).trans (by linarith only [hp b, hp a])
  · simpa [𝔖                         (le_of_not_ge hab)] using (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hK)

private theorem hyperbola_cancellation (χ : ℕ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hχ : ∀ n, |χ n| ≤ 1) (hp : ∀ N, |∑ j ∈ Ioc 0 N, χ j| ≤ K) (N : ℕ) :
    |∑ a ∈ Ioc 0 N, χ a * ∑ b ∈ Ioc 0 (N / a), χ b| ≤ 3 * K * 𝒥         N := by
  let M := N.sqrt
  have hMN : M ≤ N := Nat.sqrt_le_self N
  have hd : Disjoint (Ioc 0 M) (Ioc M N) :=
    𝓉.mpr                    fun n hn hm => (mem_Ioc.mp hm).1.not_ge (mem_Ioc.mp hn).2
  have hswap : ∑ a ∈ Ioc M N, χ a * ∑ b ∈ Ioc 0 (N / a), χ b =
      ∑ b ∈ Ioc 0 M, χ b * ∑ a ∈ Ioc M (N / b), χ a := by
    have hf (a : ℕ) (ha : a ∈ Ioc M N) :
        (Ioc 0 M).filter (fun b => b ≤ N / a) = Ioc 0 (N / a) := by
      have ha0 := (mem_Ioc.mp ha).1
      have hN : N / a ≤ M := by
        have hM : N < (M + 1) * (M + 1) := Nat.lt_succ_sqrt N
        have h := 𝓀                   (M + 1) (𝒻                 ha0)
        have hlt : N / a < M + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (hM.trans_le h)
        omega
      ext b
      simp only [𝒩                , 𝒳             ]
      omega
    have hg (b : ℕ) (hb : b ∈ Ioc 0 M) :
        (Ioc M N).filter (fun a => b ≤ N / a) = Ioc M (N / b) := by
      have hb0 := (mem_Ioc.mp hb).1
      ext a
      simp only [𝒩                , 𝒳             ]
      constructor
      · rintro ⟨⟨ha, _⟩, hab⟩
        have ha0 : 0 < a := 𝒸                 ha
        have h := (𝒱                     ha0).mp hab
        exact ⟨ha, (𝒱                     hb0).mpr (by simpa only [mul_comm] using h)⟩
      · rintro ⟨ha, hab⟩
        have ha0 : 0 < a := 𝒸                 ha
        have h := (𝒱                     hb0).mp hab
        exact ⟨⟨ha, hab.trans (𝓊               _ _)⟩,
          (𝒱                     ha0).mpr (by simpa only [mul_comm] using h)⟩
    calc
      _ = ∑ a ∈ Ioc M N, ∑ b ∈ Ioc 0 M, if b ≤ N / a then χ a * χ b else 0 := by
        refine 𝒞                rfl (fun a ha => ?_)
        rw [← hf a ha, 𝒯             , 𝒲                ]
      _ = ∑ b ∈ Ioc 0 M, ∑ a ∈ Ioc M N, if b ≤ N / a then χ a * χ b else 0 := 𝓨              
      _ = _ := by
        refine 𝒞                rfl (fun b hb => ?_)
        rw [← hg b hb, 𝒯             , 𝒲                ]
        refine 𝒞                rfl fun a _ => ?_
        by_cases h : b ≤ N / a <;> simp [h, mul_comm]
  rw [← Ioc_union_Ioc_eq_Ioc (𝓖           M) hMN, 𝓒                hd, hswap]
  have hfirst : |∑ a ∈ Ioc 0 M, χ a * ∑ b ∈ Ioc 0 (N / a), χ b| ≤ (M : ℝ) * K := by
    calc
      _ ≤ ∑ a ∈ Ioc 0 M, |χ a * ∑ b ∈ Ioc 0 (N / a), χ b| := 𝒵                         _ _
      _ ≤ ∑ _ ∈ Ioc 0 M, K := 𝒦                 (fun a _ => by
        rw [abs_mul]
        simpa only [one_mul] using mul_le_mul (hχ a) (hp (N / a)) (abs_nonneg _) zero_le_one)
      _ = _ := by simp [nsmul_eq_mul]
  have hsecond : |∑ b ∈ Ioc 0 M, χ b * ∑ a ∈ Ioc M (N / b), χ a| ≤ (M : ℝ) * (2 * K) := by
    calc
      _ ≤ ∑ b ∈ Ioc 0 M, |χ b * ∑ a ∈ Ioc M (N / b), χ a| := 𝒵                         _ _
      _ ≤ ∑ _ ∈ Ioc 0 M, (2 * K) := 𝒦                 (fun b _ => by
        rw [abs_mul]
        simpa only [one_mul] using mul_le_mul (hχ b) (prefix_interval_bound χ hK hp M (N / b))
          (abs_nonneg _) zero_le_one)
      _ = _ := by simp [nsmul_eq_mul]
  have hsqrt : (M : ℝ) ≤ 𝒥         N :=
    (𝔅            (𝒢               _) (𝒢               _)).mpr (by exact_mod_cast 𝕐            N)
  refine (abs_add_le ..).trans (by calc
    _ ≤ (M : ℝ) * K + (M : ℝ) * (2 * K) := add_le_add hfirst hsecond
    _ = 3 * K * M := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsqrt (by positivity))

private theorem divisorCount_twist_eq (χ : ℕ → ℝ)
    (hm : ∀ a b, χ (a * b) = χ a * χ b) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, divisorCount n * χ n = ∑ a ∈ Ioc 0 N, χ a *
      ∑ b ∈ Ioc 0 (N / a), χ b := by
  have he : ∑ n ∈ Ioc 0 N, divisorCount n * χ n =
      ∑ n ∈ Ioc 0 N, ∑ z ∈ n.divisorsAntidiagonal, χ z.1 * χ z.2 := by
    refine 𝒞                rfl (fun n _ => ?_)
    rw [divisorCount, 𝒷                           , 𝓌             ]
    refine 𝒞                rfl (fun z hz => ?_)
    obtain ⟨hab, hn0⟩ := 𝒹.mp                            hz
    have hprod : z.1 * z.2 ≠ 0 := hab.symm ▸ hn0
    rw [𝒽                              , 𝒽                              ,
      zeta_apply_ne (left_ne_zero_of_mul hprod),
      zeta_apply_ne (right_ne_zero_of_mul hprod), ← hab, hm]
    simp
  rw [he, sum_factor_pairs N (fun a b => χ a * χ b)]
  simp only [𝒯             ]

theorem divisorCount_twist_bound (χ : ℕ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hχ : ∀ n, |χ n| ≤ 1) (hp : ∀ N, |∑ j ∈ Ioc 0 N, χ j| ≤ K)
    (hm : ∀ a b, χ (a * b) = χ a * χ b) (N : ℕ) :
    |∑ n ∈ Ioc 0 N, divisorCount n * χ n| ≤ 3 * K * 𝒥         N := by
  rw [divisorCount_twist_eq χ hm]
  exact hyperbola_cancellation χ hK hχ hp N

theorem symbol_mul_left (n a b : ℕ) : symbol (a * b) n = symbol a n * symbol b n := by
  simp only [symbol, 𝓭           , jacobiSym.mul_left, 𝔡           ]

theorem symbol_prefix_le (q : ℕ) [NeZero q] (hχ : jacobiCharacter q ≠ 1) (N : ℕ) :
    |∑ m ∈ Ioc 0 N, symbol m q| ≤ 8 * (q : ℝ) := by
  refine (symbol_interval_bound hχ 0 N).trans ?_
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast 𝒻                 (NeZero.pos q)
  have hs : 0 < 𝒥         q := 𝓦.mpr             (zero_lt_one.trans_le hq)
  have hlog := 𝓈                          hs
  rw [𝓲             (𝒢               _)] at hlog
  have hb : 1 + 𝒜        q ≤ 2 * 𝒥         q := by linarith
  calc
    _ ≤ (4 * 𝒥         q) * (2 * 𝒥         q) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by nlinarith only [𝔃            (𝒢               q)]

private theorem twoWeight_twist_eq (q N : ℕ) :
    ∑ n ∈ Ioc 0 N, twoWeight n * symbol n q =
      ∑ d ∈ Ioc 0 N, (divisorKernel d * symbol d q) *
        ∑ m ∈ Ioc 0 (N / d), divisorCount m * symbol m q := by
  have hre : ∑ n ∈ Ioc 0 N, twoWeight n * symbol n q =
      ∑ n ∈ Ioc 0 N, ∑ z ∈ n.divisorsAntidiagonal,
        (divisorKernel z.1 * symbol z.1 q) * (divisorCount z.2 * symbol z.2 q) := by
    refine 𝒞                rfl (fun n _ => ?_)
    rw [← divisorKernel_convolution, 𝒷                           , 𝓌             ]
    refine 𝒞                rfl (fun z hz => ?_)
    rw [← (𝒹.mp                            hz).1, symbol_mul_left]
    ring
  rw [hre, sum_factor_pairs N (fun d m =>
    (divisorKernel d * symbol d q) * (divisorCount m * symbol m q))]
  simp only [𝒯             ]

/-- Twisted summatory bound sufficient when the denominator grows only logarithmically. -/
theorem twoWeight_twist_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q N : ℕ) [NeZero q], jacobiCharacter q ≠ 1 →
      |∑ m ∈ Ioc 0 N, twoWeight m * symbol m q| ≤ C * q * (N : ℝ) ^ (3 / 4 : ℝ) := by
  let H := ∑' d, |kernelTerm (-(3 / 4 : ℝ)) d|
  have hs : Summable (fun d => |kernelTerm (-(3 / 4 : ℝ)) d|) :=
    kernelTerm_abs_summable (by norm_num)
  have hH : 0 ≤ H := tsum_nonneg fun _ => abs_nonneg _
  refine ⟨24 * H, by positivity, fun q N _ hχ => ?_⟩
  rw [twoWeight_twist_eq]
  calc
    _ ≤ ∑ d ∈ Ioc 0 N, |(divisorKernel d * symbol d q) *
        ∑ m ∈ Ioc 0 (N / d), divisorCount m * symbol m q| := 𝒵                         _ _
    _ ≤ ∑ d ∈ Ioc 0 N, (24 * q * (N : ℝ) ^ (3 / 4 : ℝ)) *
        |kernelTerm (-(3 / 4 : ℝ)) d| := by
      refine 𝒦                 (fun d hd => ?_)
      have hd0 : (0 : ℝ) < d := by exact_mod_cast (mem_Ioc.mp hd).1
      have hdN : (d : ℝ) ≤ N := by exact_mod_cast (mem_Ioc.mp hd).2
      have hy : (1 : ℝ) ≤ (N : ℝ) / d := (le_div_iff₀ hd0).mpr (by simpa using hdN)
      have hf : (↑(N / d : ℕ) : ℝ) ≤ (N : ℝ) / d :=
        (le_div_iff₀ hd0).mpr (by exact_mod_cast 𝓃                   N d)
      have hpow : 𝒥         (↑(N / d : ℕ) : ℝ) ≤
          (N : ℝ) ^ (3 / 4 : ℝ) * (d : ℝ) ^ (-(3 / 4 : ℝ)) := by
        calc
          _ ≤ 𝒥         ((N : ℝ) / d) := 𝓐                 hf
          _ = ((N : ℝ) / d) ^ (1 / 2 : ℝ) := 𝕰                 _
          _ ≤ ((N : ℝ) / d) ^ (3 / 4 : ℝ) := 𝔍                                hy (by norm_num)
          _ = _ := by
            rw [𝕌             (𝒢               _) hd0.le, 𝓰             hd0.le, div_eq_mul_inv]
      have hdivisor := divisorCount_twist_bound (fun m => symbol m q)
        (show 0 ≤ 8 * (q : ℝ) by positivity) (fun m => symbol_abs_le_one m q)
        (symbol_prefix_le q hχ) (symbol_mul_left q) (N / d)
      have hdivisor' := hdivisor.trans (mul_le_mul_of_nonneg_left hpow
        (show 0 ≤ 3 * (8 * (q : ℝ)) by positivity))
      have hcoeff : |divisorKernel d * symbol d q| ≤ |divisorKernel d| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (symbol_abs_le_one d q)
      rw [abs_mul]
      calc
        _ ≤ |divisorKernel d| * (3 * (8 * (q : ℝ)) *
            ((N : ℝ) ^ (3 / 4 : ℝ) * (d : ℝ) ^ (-(3 / 4 : ℝ)))) :=
          mul_le_mul hcoeff hdivisor' (abs_nonneg _) (abs_nonneg _)
        _ = _ := by
          rw [kernelTerm, abs_mul, abs_of_nonneg (𝓁                hd0.le _)]
          ring
    _ ≤ _ := by
      rw [← 𝒯             ]
      have h := mul_le_mul_of_nonneg_left (hs.sum_le_tsum (Ioc 0 N) (fun n _ => abs_nonneg _))
        (show 0 ≤ 24 * (q : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) by positivity)
      exact h.trans_eq (by dsimp [H]; ring)

theorem small_denominator_sum_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N Y : ℕ) (s : Finset ℕ) (β : ℕ → ℝ),
      s ⊆ Ioc 1 Y → (∀ n ∈ s, Squarefree n ∧ Odd n ∧ |β n| ≤ 1) →
      |∑ n ∈ s, β n * ∑ m ∈ Ioc 0 (N / n), twoWeight m * symbol m n|
        ≤ C * (N : ℝ) ^ (3 / 4 : ℝ) * (Y : ℝ) ^ (5 / 4 : ℝ) := by
  obtain ⟨C, hC, h⟩ := twoWeight_twist_bound
  refine ⟨C, hC, fun N Y s β hs hn => ?_⟩
  have hterm (n : ℕ) (hm : n ∈ s) :
      |β n * ∑ m ∈ Ioc 0 (N / n), twoWeight m * symbol m n| ≤
        C * (N : ℝ) ^ (3 / 4 : ℝ) * (Y : ℝ) ^ (1 / 4 : ℝ) := by
    obtain ⟨hf, ho, hb⟩ := hn n hm
    have hn0 : (0 : ℝ) < n := by exact_mod_cast 𝒪                  hf.ne_zero
    have hnet := (mem_Ioc.mp (hs hm)).1.ne'
    have : NeZero n := ⟨hf.ne_zero⟩
    have hbound := h n (N / n) (jacobiCharacter_nonprincipal hf ho hnet)
    have hflo : (↑(N / n : ℕ) : ℝ) ≤ (N : ℝ) / n :=
      (le_div_iff₀ hn0).mpr (by exact_mod_cast 𝓃                   N n)
    have hY : (n : ℝ) ≤ Y := by exact_mod_cast (mem_Ioc.mp (hs hm)).2
    rw [abs_mul]
    calc
      _ ≤ C * n * (↑(N / n : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
        simpa only [one_mul] using mul_le_mul hb hbound (abs_nonneg _) zero_le_one
      _ ≤ C * n * ((N : ℝ) / n) ^ (3 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left (𝔈                 (𝒢               _) hflo (by norm_num))
          (by positivity)
      _ = C * (N : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
        rw [𝕌             (𝒢               _) hn0.le, div_eq_mul_inv,
          ← 𝓰             hn0.le, show (1 / 4 : ℝ) = 1 + -(3 / 4 : ℝ) by norm_num,
          𝓱             hn0, 𝓾            ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (𝔈                 hn0.le hY (by norm_num)) (by positivity)
  have hcard : (#s : ℝ) ≤ Y := by
    exact_mod_cast (𝓓                   hs).trans (by rw [𝔎           ]; exact 𝔱          _ _)
  calc
    _ ≤ ∑ n ∈ s, |β n * ∑ m ∈ Ioc 0 (N / n), twoWeight m * symbol m n| :=
      𝒵                         _ _
    _ ≤ ∑ _ ∈ s, C * (N : ℝ) ^ (3 / 4 : ℝ) * (Y : ℝ) ^ (1 / 4 : ℝ) :=
      𝒦                 hterm
    _ = (#s : ℝ) * (C * (N : ℝ) ^ (3 / 4 : ℝ) * (Y : ℝ) ^ (1 / 4 : ℝ)) := by
      simp [𝓠               , nsmul_eq_mul]
    _ ≤ Y * (C * (N : ℝ) ^ (3 / 4 : ℝ) * (Y : ℝ) ^ (1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by
      rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, 𝕶              (𝒢               Y) (by norm_num),
        𝓾            ]
      ring

end JacobiAsymptotic

end

section

open ArithmeticFunction Filter Finset Nat
open scoped NumberTheorySymbols Topology

namespace JacobiAsymptotic

noncomputable def denominatorWeight (n : ℕ) : ℝ :=
  if Odd n then sfWeight (1 / 2) n else 0

theorem denominatorWeight_nonneg (n : ℕ) : 0 ≤ denominatorWeight n := by
  unfold denominatorWeight
  split
  · exact sfWeight_nonneg (by norm_num) _
  · rfl

theorem denominatorWeight_le_one (n : ℕ) : denominatorWeight n ≤ 1 := by
  unfold denominatorWeight
  split
  · exact sfWeight_le_one (by norm_num) (by norm_num) _
  · exact zero_le_one

theorem denominatorWeight_eq_zero {n : ℕ} (h : ¬(Odd n ∧ Squarefree n)) :
    denominatorWeight n = 0 := by
  by_cases ho : Odd n
  · have hs : ¬Squarefree n := fun hs => h ⟨ho, hs⟩
    simp [denominatorWeight, ho, sfWeight, hs]
  · simp [denominatorWeight, ho]

private theorem symbol_of_not_coprime {m n : ℕ} [NeZero n] (hc : ¬m.Coprime n) :
    symbol m n = 0 := by
  have he : J((m : ℤ) | n) = 0 := jacobiSym.eq_zero_iff_not_coprime.mpr (by
    rw [𝔹                , 𝓯                 , 𝓯                 ]
    exact hc)
  simp [symbol, he]

theorem term_eq_weights (m n : ℕ) :
    OMA.S_mo_337565.term m n = twoWeight m * denominatorWeight n * symbol m n := by
  by_cases ho : Odd n
  · rw [denominatorWeight, if_pos ho]
    by_cases hs : Squarefree (m * n)
    · have hm : Squarefree m := hs.squarefree_of_dvd (dvd_mul_right m n)
      have hn : Squarefree n := hs.squarefree_of_dvd (dvd_mul_left n m)
      simp only [OMA.S_mo_337565.term, hs, ho, and_self, if_true, twoWeight,
        𝕁                        , sfWeight, hm, hn, symbol, one_mul, inv_pow, div_eq_mul_inv]
    · rw [OMA.S_mo_337565.term, if_neg (fun h => hs h.1)]
      by_cases hm : Squarefree m
      · by_cases hn : Squarefree n
        · have : NeZero n := ⟨hn.ne_zero⟩
          have hcop : ¬m.Coprime n := fun h => hs ((𝓮                  h).mpr ⟨hm, hn⟩)
          rw [symbol_of_not_coprime hcop, mul_zero]
        · simp [sfWeight, hn]
      · have hm' : twoWeight m = 0 := by change sfWeight 2 m = 0; simp [sfWeight, hm]
        simp [hm']
  · rw [denominatorWeight, if_neg ho, OMA.S_mo_337565.term, if_neg (fun h => ho h.2),
      mul_zero, zero_mul]

theorem sum_hyperbola_comm {R : Type*} [AddCommMonoid R] (N : ℕ) (f : ℕ → ℕ → R) :
    ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 (N / a), f a b =
      ∑ b ∈ Ioc 0 N, ∑ a ∈ Ioc 0 (N / b), f a b := by
  rw [← sum_factor_pairs N f, ← sum_factor_pairs N (fun b a => f a b)]
  refine 𝒞                rfl (fun n _ => ?_)
  have hswap (q : ℕ × ℕ) (hq : q ∈ n.divisorsAntidiagonal) : q.swap ∈ n.divisorsAntidiagonal := by
    simpa only [𝒹                           , Prod.fst_swap, Prod.snd_swap, mul_comm q.2 q.1] using hq
  exact 𝔉                Prod.swap Prod.swap hswap hswap (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl)

noncomputable def nonaxisSum (N : ℕ) : ℝ :=
  ∑ n ∈ Ioc 1 N, denominatorWeight n *
    ∑ m ∈ Ioc 0 (N / n), twoWeight m * symbol m n

theorem weightedSum_decomposition {X : ℝ} (hX : 1 ≤ X) :
    OMA.S_mo_337565.weightedSum X = twoSummatory X + nonaxisSum ⌊X⌋₊ := by
  have hI (N : ℕ) : Icc 1 N = Ioc 0 N := by
    ext n
    simp only [mem_Ioc, mem_Icc]
    omega
  have hfloor : 1 ≤ ⌊X⌋₊ := 𝕒            (by exact_mod_cast hX)
  have hd : Disjoint (Ioc (0 : ℕ) 1) (Ioc 1 ⌊X⌋₊) :=
    𝓉.mpr                    fun _ ha hb => (mem_Ioc.mp hb).1.not_ge (mem_Ioc.mp ha).2
  have he : Ioc (0 : ℕ) 1 = {1} := by ext n; simp
  have h1 : denominatorWeight 1 = 1 := by simp [denominatorWeight, odd_one]
  simp only [OMA.S_mo_337565.weightedSum, hI, term_eq_weights]
  rw [sum_hyperbola_comm _ (fun m n => twoWeight m * denominatorWeight n * symbol m n),
    ← Ioc_union_Ioc_eq_Ioc (by omega : (0 : ℕ) ≤ 1) hfloor, 𝓒                hd, he, 𝕚                   ]
  simp only [h1, Nat.div_one, mul_one, symbol, jacobiSym.one_right, 𝔟           ]
  unfold nonaxisSum twoSummatory
  congr 1
  refine 𝒞                rfl (fun n _ => ?_)
  rw [𝒯             ]
  exact 𝒞                rfl (fun m _ => by unfold symbol; ring)

theorem asymptotic_of_nonaxis
    (hn : Tendsto (fun X : ℝ => nonaxisSum ⌊X⌋₊ / (X * 𝒜        X)) atTop (𝓝 0)) :
    type_of% @OMA.S_mo_337565.main := by
  constructor
  · exact kernelEuler_pos
  · have h := tendsto_twoSummatory.add hn
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    rw [weightedSum_decomposition hX, add_div]

end JacobiAsymptotic

end

section

open ArithmeticFunction Finset Nat

namespace JacobiAsymptotic

theorem twoWeight_nonneg (n : ℕ) : 0 ≤ twoWeight n := sfWeight_nonneg (by norm_num) n

theorem denominatorWeight_le_half (n : ℕ) : denominatorWeight n ≤ sfWeight (1 / 2) n := by
  unfold denominatorWeight
  split
  · rfl
  · exact sfWeight_nonneg (by norm_num) _

theorem abs_weighted_term_le (m n : ℕ) :
    |twoWeight m * denominatorWeight n * symbol m n| ≤ twoWeight m * denominatorWeight n := by
  rw [abs_mul, abs_of_nonneg (mul_nonneg (twoWeight_nonneg _) (denominatorWeight_nonneg _))]
  exact mul_le_of_le_one_right (mul_nonneg (twoWeight_nonneg _) (denominatorWeight_nonneg _))
    (symbol_abs_le_one _ _)

theorem twoWeight_harmonic_of_subset {N : ℕ} {s : Finset ℕ} (hs : s ⊆ Ioc 0 N) :
    (∑ n ∈ s, twoWeight n / n) ≤ (harmonic N : ℝ) ^ 2 := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, twoWeight n / n := 𝒰                                     hs
      (fun n _ _ => div_nonneg (twoWeight_nonneg n) (𝒢               _))
    _ ≤ ∑ n ∈ Ioc 0 N, divisorCount n / n := 𝒦                 (fun n _ =>
      div_le_div_of_nonneg_right (twoWeight_le_divisorCount n) (𝒢               _))
    _ ≤ _ := divisorCount_harmonic N

theorem numerator_mass_bound (N : ℕ) (s : Finset ℕ) (t : ℕ → Finset ℕ)
    (hs : 0 ∉ s) (ht : ∀ m ∈ s, t m ⊆ Ioc 0 (N / m)) :
    |∑ m ∈ s, ∑ n ∈ t m, twoWeight m * denominatorWeight n * symbol m n| ≤
      (N : ℝ) * ∑ m ∈ s, twoWeight m / m := by
  refine (𝒵                         _ _).trans ?_
  rw [𝒯             ]
  refine 𝒦                 (fun m hm => ?_)
  have hm0 : (0 : ℝ) < m := by
    exact_mod_cast 𝒪                  (fun he => hs (he ▸ hm))
  have hcount : (#(t m) : ℝ) ≤ (N : ℝ) / (m : ℝ) := by
    have hc := 𝓓                   (ht m hm)
    rw [𝔎           , 𝔞           ] at hc
    exact (show (#(t m) : ℝ) ≤ (↑(N / m : ℕ) : ℝ) by exact_mod_cast hc).trans
      ((le_div_iff₀ hm0).mpr (by exact_mod_cast 𝓃                   N m))
  calc
    _ ≤ ∑ n ∈ t m, |twoWeight m * denominatorWeight n * symbol m n| :=
      𝒵                         _ _
    _ ≤ ∑ _ ∈ t m, twoWeight m := 𝒦                 (fun n _ =>
      (abs_weighted_term_le m n).trans (mul_le_of_le_one_right (twoWeight_nonneg m)
        (denominatorWeight_le_one n)))
    _ = (#(t m) : ℝ) * twoWeight m := by simp [𝓠               , nsmul_eq_mul]
    _ ≤ ((N : ℝ) / m) * twoWeight m := mul_le_mul_of_nonneg_right hcount (twoWeight_nonneg m)
    _ = _ := by ring

private theorem harmonic_band {L H : ℕ} (hL : 1 ≤ L) (hLH : L ≤ H) :
    ∑ n ∈ Ioc L H, (n : ℝ)⁻¹ ≤ 1 + 𝒜        H - 𝒜        L := by
  have hd : Disjoint (Ioc 0 L) (Ioc L H) :=
    𝓉.mpr                    fun _ ha hb => (mem_Ioc.mp hb).1.not_ge (mem_Ioc.mp ha).2
  have hs := harmonic_Ioc H
  rw [← Ioc_union_Ioc_eq_Ioc (𝓖           L) hLH, 𝓒                hd, harmonic_Ioc L] at hs
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (𝒪                  (𝒶.mp                      hL))
  have hnext : (L : ℝ) ≤ (↑(L + 1 : ℕ) : ℝ) := by exact_mod_cast 𝕕           L
  have hl := (𝒬               hL0 hnext).trans (log_add_one_le_harmonic L)
  linarith only [hs, hl, harmonic_le_one_add_log H]

/-- A harmonic sum over a short logarithmic interval inherits the square-root logarithmic saving
of the mean of the denominator weights. -/
theorem half_weight_harmonic_band :
    ∃ K : ℝ, 0 < K ∧ ∀ (L H : ℕ), 2 ≤ L → L ≤ H →
      (∑ n ∈ Ioc L H, sfWeight (1 / 2) n / n) ≤
        K / 𝒥         (𝒜        L) * (2 + 𝒜        H - 𝒜        L) := by
  obtain ⟨K, hK, hmean⟩ := half_weight_mean
  refine ⟨K, hK, fun L H hL hLH => ?_⟩
  let b := sfWeight (1 / 2 : ℝ)
  let C := K / 𝒥         (𝒜        L)
  have hL1 : (1 : ℝ) < L := by exact_mod_cast 𝔸                 hL
  have hL0 : (0 : ℝ) < L := zero_lt_one.trans hL1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hLLH : 𝒜        L ≤ 𝒜        H := 𝒬               hL0 (by exact_mod_cast hLH)
  rcases eq_or_lt_of_le hLH with rfl | hlt
  · simp [C, hC]
  have hb (n : ℕ) : 0 ≤ b n := sfWeight_nonneg (by norm_num) _
  have hprefix (n : ℕ) (hn : L ≤ n) : (∑ j ∈ range (n + 1), b j) ≤ C * n := by
    have he : ∑ j ∈ range (n + 1), b j = ∑ j ∈ Ioc 0 n, b j := by
      rw [Nat.range_succ_eq_Icc_zero, ← 𝕨                      (𝓖           n),
        𝔪                 (by simp), show b 0 = 0 from sfWeight_zero _, zero_add]
    have hlog : 𝒜        (L : ℝ) ≤ 𝒜        (n : ℝ) := 𝒬               hL0 (by exact_mod_cast hn)
    have hs := 𝓐                 hlog
    rw [he]
    calc
      _ ≤ K * n / 𝒥         (𝒜        n) := hmean n (hL.trans hn)
      _ ≤ K * n / 𝒥         (𝒜        L) :=
        div_le_div_of_nonneg_left (by positivity) (𝓦.mpr             (𝓘            hL1)) hs
      _ = _ := by dsimp [C]; ring
  have htop : (H : ℝ)⁻¹ * (∑ i ∈ range (H + 1), b i) ≤ C := by
    have hH0 : (0 : ℝ) < H := hL0.trans_le (by exact_mod_cast hLH)
    have hf := mul_le_mul_of_nonneg_left (hprefix H hLH) (inv_nonneg.mpr hH0.le)
    exact hf.trans_eq (by field_simp [hH0.ne'])
  have hbottom : 0 ≤ (↑(L + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (L + 1), b i := by
    exact mul_nonneg (by positivity) (𝒿                 fun _ _ => hb _)
  have htail : ∑ i ∈ Ioc L (H - 1), ((i : ℝ)⁻¹ - (↑(i + 1 : ℕ) : ℝ)⁻¹) *
      (∑ j ∈ range (i + 1), b j) ≤ C * (1 + 𝒜        H - 𝒜        L) := by
    have hlocal (i : ℕ) (hi : i ∈ Ioc L (H - 1)) :
        ((i : ℝ)⁻¹ - (↑(i + 1 : ℕ) : ℝ)⁻¹) * (∑ j ∈ range (i + 1), b j) ≤ C * (i : ℝ)⁻¹ := by
      have hi0 : (0 : ℝ) < i := by exact_mod_cast 𝒸                 (mem_Ioc.mp hi).1
      have hh : (i : ℝ) ≤ ↑(i + 1 : ℕ) := by exact_mod_cast 𝕕           i
      have hinv := inv_anti₀ hi0 hh
      have h := mul_le_mul_of_nonneg_left (hprefix i (mem_Ioc.mp hi).1.le) (sub_nonneg.mpr hinv)
      have hEq : ((i : ℝ)⁻¹ - (↑(i + 1 : ℕ) : ℝ)⁻¹) * (C * (i : ℝ)) =
          C * (↑(i + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast
        field_simp [hi0.ne', show (i : ℝ) + 1 ≠ 0 by positivity]
        ring
      exact (h.trans_eq hEq).trans (mul_le_mul_of_nonneg_left hinv hC)
    calc
      _ ≤ ∑ i ∈ Ioc L (H - 1), C * (i : ℝ)⁻¹ := 𝒦                 hlocal
      _ = C * ∑ i ∈ Ioc L (H - 1), (i : ℝ)⁻¹ := (𝒯              _ _ _).symm
      _ ≤ C * ∑ i ∈ Ioc L H, (i : ℝ)⁻¹ := mul_le_mul_of_nonneg_left
        (𝒰                                     (𝔓                           (𝔱          _ _))
          (fun i _ _ => inv_nonneg.mpr (𝒢               i))) hC
      _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_band (by omega) hLH) hC
  have hparts := 𝕝                       (fun n => (n : ℝ)⁻¹) b hlt
  simp only [smul_eq_mul] at hparts
  change (∑ n ∈ Ioc L H, b n / n) ≤ C * (2 + 𝒜        H - 𝒜        L)
  simp_rw [div_eq_mul_inv, mul_comm (b _)]
  rw [hparts]
  have hdiff :
      (∑ i ∈ Ioc L (H - 1), ((↑(i + 1 : ℕ) : ℝ)⁻¹ - (i : ℝ)⁻¹) * ∑ j ∈ range (i + 1), b j) =
        -(∑ i ∈ Ioc L (H - 1), ((i : ℝ)⁻¹ - (↑(i + 1 : ℕ) : ℝ)⁻¹) *
          ∑ j ∈ range (i + 1), b j) := by
    rw [← 𝕛                     ]
    exact 𝒞                rfl (fun i _ => by ring)
  rw [hdiff]
  linarith only [htop, hbottom, htail]

theorem twoWeight_energy (N : ℕ) :
    (∑ m ∈ Ioc 0 N, twoWeight m ^ 2) ≤ (N : ℝ) * (harmonic N : ℝ) ^ 4 := by
  calc
    _ ≤ ∑ m ∈ Ioc 0 N, (N : ℝ) * (twoWeight m ^ 2 / m) := by
      refine 𝒦                 (fun m hm => ?_)
      have hm0 : (0 : ℝ) < m := by exact_mod_cast (mem_Ioc.mp hm).1
      have hmN : (m : ℝ) ≤ N := by exact_mod_cast (mem_Ioc.mp hm).2
      calc
        _ = (m : ℝ) * (twoWeight m ^ 2 / m) := by field_simp [hm0.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right hmN (by positivity)
    _ = (N : ℝ) * ∑ m ∈ Ioc 0 N, twoWeight m ^ 2 / m := (𝒯              _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (twoWeight_square_harmonic N) (𝒢               _)

theorem denominator_mass_bound (N : ℕ) (hN : 1 ≤ N) (s : Finset ℕ) (t : ℕ → Finset ℕ)
    (hs : 0 ∉ s) (ht : ∀ n ∈ s, t n ⊆ Ioc 0 (N / n)) :
    |∑ n ∈ s, denominatorWeight n * ∑ m ∈ t n, twoWeight m * symbol m n| ≤
      (N : ℝ) * (1 + 𝒜        N) * ∑ n ∈ s, denominatorWeight n / n := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ N := 𝒢               _
  refine (𝒵                         _ _).trans ?_
  rw [𝒯             ]
  refine 𝒦                 (fun n hn => ?_)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast 𝒪                  (fun he => hs (he ▸ hn))
  have hn1 : (1 : ℝ) ≤ n := by
    exact_mod_cast (𝒻                 (𝒪                  (fun he => hs (he ▸ hn))))
  have he : |∑ m ∈ t n, twoWeight m * symbol m n| ≤ divisorSummatory ((N : ℝ) / n) := by
    calc
      _ ≤ ∑ m ∈ t n, |twoWeight m * symbol m n| := 𝒵                         _ _
      _ ≤ ∑ m ∈ t n, divisorCount m := by
        refine 𝒦                 (fun m _ => ?_)
        rw [abs_mul, abs_of_nonneg (twoWeight_nonneg m)]
        exact (mul_le_of_le_one_right (twoWeight_nonneg m) (symbol_abs_le_one m n)).trans
          (twoWeight_le_divisorCount m)
      _ ≤ _ := by
        unfold divisorSummatory
        rw [𝓢                    , 𝔏                ]
        exact 𝒰                                     (ht n hn) (fun m _ _ => by simp [divisorCount_eq_card])
  have hmain : divisorSummatory ((N : ℝ) / n) ≤ ((N : ℝ) / n) * (1 + 𝒜        N) := by
    by_cases h : (1 : ℝ) ≤ (N : ℝ) / n
    · have ht := (abs_le.mp (divisorSummatory_error h)).2
      have hlog := 𝒬               (zero_lt_one.trans_le h) (div_le_self hN0 hn1)
      calc
        _ ≤ ((N : ℝ) / n) * (1 + 𝒜        ((N : ℝ) / n)) := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right hlog 1) (by positivity)
    · rw [divisorSummatory_of_lt_one (by positivity) (lt_of_not_ge h)]
      have := 𝒴               hN1
      positivity
  rw [abs_mul, abs_of_nonneg (denominatorWeight_nonneg n)]
  exact (mul_le_mul_of_nonneg_left (he.trans hmain) (denominatorWeight_nonneg n)).trans_eq (by ring)

theorem balanced_strip_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (L H N : ℕ), 2 ≤ L → L ≤ H → 1 ≤ N →
      ∀ (s : Finset ℕ) (t : ℕ → Finset ℕ), s ⊆ Ioc L H →
      (∀ n ∈ s, t n ⊆ Ioc 0 (N / n)) →
      |∑ n ∈ s, denominatorWeight n * ∑ m ∈ t n, twoWeight m * symbol m n| ≤
        (N : ℝ) * (1 + 𝒜        N) *
          (C / 𝒥         (𝒜        L) * (2 + 𝒜        H - 𝒜        L)) := by
  obtain ⟨C, hC, h⟩ := half_weight_harmonic_band
  refine ⟨C, hC, fun L H N hL hLH hN s t hs ht => ?_⟩
  refine (denominator_mass_bound N hN s t (fun hn => by have := (mem_Ioc.mp (hs hn)).1; omega) ht).trans ?_
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog := 𝒴               hN1
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ n ∈ s, sfWeight (1 / 2) n / n := 𝒦                 (fun n _ =>
      div_le_div_of_nonneg_right (denominatorWeight_le_half n) (𝒢               _))
    _ ≤ ∑ n ∈ Ioc L H, sfWeight (1 / 2) n / n := 𝒰                                     hs
      (fun n _ _ => div_nonneg (sfWeight_nonneg (by norm_num) n) (𝒢               _))
    _ ≤ _ := h L H hL hLH

end JacobiAsymptotic

end

section

open Finset Nat

namespace JacobiAsymptotic

def dyadicIndex (n : ℕ) : ℕ := Nat.log 2 (n - 1)

theorem mem_dyadic_range {n : ℕ} (hn : 1 < n) :
    n ∈ Ioc (2 ^ dyadicIndex n) (2 * 2 ^ dyadicIndex n) := by
  have h0 : n - 1 ≠ 0 := by omega
  have hlo := 𝔀                   2 h0
  have hhi := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n - 1)
  rw [Nat.succ_eq_add_one, pow_succ, mul_comm] at hhi
  exact 𝒳.mpr              ⟨by dsimp [dyadicIndex]; omega, by dsimp [dyadicIndex]; omega⟩

theorem sum_dyadic {R : Type*} [AddCommMonoid R] {N : ℕ} {s : Finset ℕ}
    (hs : s ⊆ Ioc 1 N) (f : ℕ → R) :
    ∑ n ∈ s, f n =
      ∑ k ∈ 𝔘            (Nat.log 2 N + 1), ∑ n ∈ s.filter (fun n => dyadicIndex n = k), f n :=
  (𝕜                               (g := dyadicIndex) (fun n hn =>
    𝓴.mpr                (𝔷                
      (Nat.log_mono_right ((𝔱          n 1).trans (𝒳.mp              (hs hn)).2)))) f).symm

theorem dyadic_count_le {N : ℕ} (hN : 1 ≤ N) :
    (Nat.log 2 N : ℝ) + 1 ≤ (1 + (𝒜        2)⁻¹) * (1 + 𝒜        (2 * (N : ℝ))) := by
  have h2 : 0 < 𝒜        2 := 𝓘            (by norm_num)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 ≤ 𝒜        N := 𝒴               hN1
  have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ N := by
    exact_mod_cast 𝔀                   2 (𝒶.mp                      hN)
  have h := 𝒬               (by positivity) hpow
  rw [𝔄           ] at h
  have hk : (Nat.log 2 N : ℝ) ≤ 𝒜        N / 𝒜        2 := (le_div_iff₀ h2).mpr h
  have hP : 𝒜        N ≤ 𝒜        (2 * (N : ℝ)) := 𝒬               (by positivity) (by linarith)
  have hmul := mul_le_mul_of_nonneg_right hP (inv_nonneg.mpr h2.le)
  have hP0 : 0 ≤ 𝒜        (2 * (N : ℝ)) := hlog.trans hP
  rw [div_eq_mul_inv] at hk
  nlinarith only [hk, hmul, hP0, inv_nonneg.mpr h2.le]

/-- Uniform bound for one dyadic interval of short indices, with the restriction to long
indices imposed through the lower endpoint of each column. -/
theorem unequal_window_bound (T B M S : ℕ) (hB : 0 < B) (hS : 0 < S) (hST : S ≤ T)
    (hMT : M * S ≤ T) (t : Finset ℕ) (α β : ℕ → ℝ) (lo hi : ℕ → ℕ)
    (ht : t ⊆ Ioc S (2 * S)) (hn : ∀ n ∈ t, Odd n ∧ Squarefree n)
    (hlo : ∀ n ∈ t, B * n ≤ lo n) (hshort : ∀ n ∈ t, B < 2 * n)
    (henergy : (∑ m ∈ Ioc 0 M, α m ^ 2) * (∑ n ∈ t, β n ^ 2) ≤
      2 * (M : ℝ) * S * (1 + 𝒜        (2 * (T : ℝ))) ^ 4) :
    |∑ m ∈ Ioc 0 M, α m * ∑ n ∈ t, β n * window lo hi m n| ≤
      7 * (T : ℝ) * (1 + 𝒜        (2 * (T : ℝ))) ^ 3 / 𝒥         B := by
  let P := 1 + 𝒜        (2 * (T : ℝ))
  let Z := ∑ m ∈ Ioc 0 M, α m * ∑ n ∈ t, β n * window lo hi m n
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (𝒻                 (hS.trans_le hST))
  have hP : 1 ≤ P := by dsimp [P]; linarith [𝒴               (by linarith : (1 : ℝ) ≤ 2 * T)]
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  have hBreal : (0 : ℝ) < B := by exact_mod_cast hB
  have hz0 : 0 ≤ 7 * (T : ℝ) * P ^ 3 / 𝒥         B := by positivity
  rcases t.eq_empty_or_nonempty with rfl | htn
  · simpa [window] using hz0
  by_cases hMB : B * S ≤ M
  · obtain ⟨j, hj⟩ := htn
    have hBS : B ≤ 4 * S := by have := (mem_Ioc.mp (ht hj)).2; have := hshort j hj; omega
    have hB' : (B : ℝ) ≤ 4 * S := by exact_mod_cast hBS
    have hMB' : (B : ℝ) * S ≤ M := by exact_mod_cast hMB
    have hW := window_l2_bound M S t α β lo hi ht hn
    let D := (∑ m ∈ Ioc 0 M, α m ^ 2) * (∑ n ∈ t, β n ^ 2)
    have hD0 : 0 ≤ D := mul_nonneg (𝒿                 fun _ _ => sq_nonneg _)
      (𝒿                 fun _ _ => sq_nonneg _)
    have hW' : Z ^ 2 ≤ D * ((M : ℝ) + S * (8 * (S : ℝ) * (1 + 𝒜        ((2 * S : ℝ) ^ 2)))) := by
      simpa only [Z, D, mul_assoc] using hW
    have hlog : 1 + 𝒜        ((2 * S : ℝ) ^ 2) ≤ 2 * P := by
      have hSreal : (0 : ℝ) < S := by exact_mod_cast hS
      have hle : (2 * S : ℝ) ≤ 2 * (T : ℝ) := by gcongr
      have hlog := 𝒬               (by positivity : (0 : ℝ) < 2 * S) hle
      rw [𝔄           , 𝕍             ]
      dsimp [P]
      linarith
    have hUp : Z ^ 2 ≤ (2 * (M : ℝ) * S * P ^ 4) * (M + 16 * (S : ℝ) ^ 2 * P) := by
      calc
        _ ≤ D * ((M : ℝ) + S * (8 * (S : ℝ) * (1 + 𝒜        ((2 * S : ℝ) ^ 2)))) := hW'
        _ ≤ D * ((M : ℝ) + 16 * (S : ℝ) ^ 2 * P) := by
          have h := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 8 * (S : ℝ) ^ 2 by positivity)
          exact mul_le_mul_of_nonneg_left (by linarith only [h]) hD0
        _ ≤ _ := mul_le_mul_of_nonneg_right henergy (by positivity)
    have hMT' : (M : ℝ) * S ≤ T := by exact_mod_cast hMT
    have hsq : Z ^ 2 * (B : ℝ) ≤ (7 * (T : ℝ) * P ^ 3) ^ 2 := by
      have hfirst := mul_le_mul_of_nonneg_left hB' (show (0 : ℝ) ≤ M from 𝒢               M)
      have hsecond := mul_le_mul_of_nonneg_left hMB' (show 0 ≤ 16 * (S : ℝ) * P by positivity)
      have hpoly : 8 + 32 * P ≤ 40 * P ^ 2 := by
        nlinarith only [hP, mul_nonneg (sub_nonneg.mpr hP) (show 0 ≤ 40 * P + 8 by positivity)]
      calc
        _ ≤ ((2 * (M : ℝ) * S * P ^ 4) * (M + 16 * (S : ℝ) ^ 2 * P)) * (B : ℝ) :=
          mul_le_mul_of_nonneg_right hUp hBreal.le
        _ = (2 * (M : ℝ) * S * P ^ 4) *
            ((M : ℝ) * B + (16 * (S : ℝ) * P) * ((B : ℝ) * S)) := by ring
        _ ≤ (2 * (M : ℝ) * S * P ^ 4) *
            ((M : ℝ) * (4 * S) + (16 * (S : ℝ) * P) * M) :=
          mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) (by positivity)
        _ = ((M : ℝ) * S) ^ 2 * P ^ 4 * (8 + 32 * P) := by ring
        _ ≤ ((M : ℝ) * S) ^ 2 * P ^ 4 * (40 * P ^ 2) :=
          mul_le_mul_of_nonneg_left hpoly (by positivity)
        _ ≤ (T : ℝ) ^ 2 * P ^ 4 * (40 * P ^ 2) := by gcongr
        _ ≤ _ := by nlinarith only [show 0 ≤ (T : ℝ) ^ 2 * P ^ 6 by positivity]
    have hfin : |Z| ^ 2 ≤ (7 * (T : ℝ) * P ^ 3 / 𝒥         B) ^ 2 := by
      rw [sq_abs, div_pow, 𝔃            hBreal.le, le_div_iff₀ hBreal]
      exact hsq
    exact (sq_le_sq₀ (abs_nonneg Z) hz0).mp hfin
  · have hzero : Z = 0 := by
      refine 𝓽                  (fun m hm => mul_eq_zero_of_right _ ?_)
      refine 𝓽                  (fun n hn => mul_eq_zero_of_right _ ?_)
      have hmn : m ≤ lo n := (𝒳.mp              hm).2.trans
        ((Nat.le_of_lt (lt_of_not_ge hMB)).trans
          ((𝓀                   B (𝒳.mp              (ht hn)).1.le).trans (hlo n hn)))
      simp only [window, if_neg (fun h => (𝒳.mp              h).1.not_ge hmn)]
    change |Z| ≤ _
    rw [hzero, abs_zero]
    exact hz0

private theorem bounded_coefficient_energy (s : Finset ℕ) (α : ℕ → ℝ)
    (hα : ∀ x, |α x| ≤ 1) :
    ∑ n ∈ s, α n ^ 2 ≤ (#s : ℝ) := by
  simpa using 𝒦                 (f := fun n => α n ^ 2) (g := fun _ => (1 : ℝ))
    (fun n _ => (sq_le_one_iff_abs_le_one _).mpr (hα n))

private theorem divisor_coefficient_energy (N : ℕ) (s : Finset ℕ) (hs : s ⊆ Ioc 0 N)
    (α : ℕ → ℝ) (hα : ∀ n, |α n| ≤ twoWeight n) :
    ∑ n ∈ s, α n ^ 2 ≤ (N : ℝ) * (harmonic N : ℝ) ^ 4 := by
  calc
    _ ≤ ∑ n ∈ s, twoWeight n ^ 2 := 𝒦                 (fun n _ => by
      rw [← sq_abs (α n)]
      exact (sq_le_sq₀ (abs_nonneg _) (twoWeight_nonneg n)).mpr (hα n))
    _ ≤ _ := (𝒰                                     hs (fun _ _ _ => sq_nonneg _)).trans
      (twoWeight_energy N)

private theorem weighted_energies {T M S : ℕ} (hMT : M ≤ T) (hST : S ≤ T)
    (t : Finset ℕ) (ht : t ⊆ Ioc S (2 * S)) (α β : ℕ → ℝ)
    (hαβ : ((∀ n, |α n| ≤ twoWeight n) ∧ (∀ n, |β n| ≤ 1)) ∨
      ((∀ n, |α n| ≤ 1) ∧ (∀ n, |β n| ≤ twoWeight n))) :
    (∑ m ∈ Ioc 0 M, α m ^ 2) * (∑ n ∈ t, β n ^ 2) ≤
      2 * (M : ℝ) * S * (1 + 𝒜        (2 * (T : ℝ))) ^ 4 := by
  let P := 1 + 𝒜        (2 * (T : ℝ))
  have hlog (J : ℕ) (hJ : J ≤ 2 * T) : (harmonic J : ℝ) ≤ P := by
    rcases eq_or_ne J 0 with rfl | h0
    · dsimp [P]
      by_cases hT : T = 0
      · simp [hT]
      · have hT : (1 : ℝ) ≤ T := by exact_mod_cast 𝒶.mpr                      hT
        have h := 𝒴               (show (1 : ℝ) ≤ 2 * T by linarith)
        simp only [Rat.cast_zero]
        linarith
    · exact (harmonic_le_one_add_log J).trans
        (add_le_add_right (𝒬               (by exact_mod_cast 𝒪                  h0)
          (by exact_mod_cast hJ)) 1)
  have hm := hlog M (hMT.trans (by omega))
  have hs := hlog (2 * S) (𝓀                   2 hST)
  have hMH : (0 : ℝ) ≤ harmonic M := by rw [← harmonic_Ioc]; positivity
  have hSH : (0 : ℝ) ≤ harmonic (2 * S) := by rw [← harmonic_Ioc]; positivity
  have hcard : (#t : ℝ) ≤ S := by
    exact_mod_cast (𝓓                   ht).trans (by simp [two_mul])
  rcases hαβ with ⟨hα, hβ⟩ | ⟨hα, hβ⟩
  · have ha := (divisor_coefficient_energy M (Ioc 0 M) Subset.rfl α hα).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hMH hm _) (𝒢               _))
    have hb := (bounded_coefficient_energy t β hβ).trans hcard
    have h := mul_le_mul ha hb (𝒿                 fun _ _ => sq_nonneg _) (by positivity)
    refine h.trans ?_
    change ((M : ℝ) * P ^ 4) * S ≤ 2 * (M : ℝ) * S * P ^ 4
    nlinarith only [show 0 ≤ (M : ℝ) * S * P ^ 4 by positivity]
  · have ha := bounded_coefficient_energy (Ioc 0 M) α hα
    rw [𝔎           , 𝔞           ] at ha
    have hb := (divisor_coefficient_energy (2 * S) t
      (ht.trans (𝓫                          (𝓖           S))) β hβ).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hSH hs _) (𝒢               _))
    have h := mul_le_mul ha hb (𝒿                 fun _ _ => sq_nonneg _) (𝒢               _)
    apply h.trans_eq
    push_cast
    ring

/-- Sum over the dyadic intervals of the short variable. Both choices of the numerator
weight are allowed, so reciprocity can be used before applying this bound. -/
theorem unequal_sum_bound (T B : ℕ) (hT : 1 ≤ T) (hB : 0 < B)
    (s : Finset ℕ) (hs : s ⊆ Ioc 1 T) (α β : ℕ → ℝ) (lo hi : ℕ → ℕ)
    (hn : ∀ n ∈ s, Odd n ∧ Squarefree n)
    (hlo : ∀ n ∈ s, B * n ≤ lo n) (hhi : ∀ n ∈ s, hi n ≤ T / n)
    (hshort : ∀ n ∈ s, B < 2 * n)
    (hαβ : ((∀ n, |α n| ≤ twoWeight n) ∧ (∀ n, |β n| ≤ 1)) ∨
      ((∀ n, |α n| ≤ 1) ∧ (∀ n, |β n| ≤ twoWeight n))) :
    |∑ n ∈ s, β n * ∑ m ∈ Ioc (lo n) (hi n), α m * symbol m n| ≤
      7 * (1 + (𝒜        2)⁻¹) * (T : ℝ) * (1 + 𝒜        (2 * (T : ℝ))) ^ 4 / 𝒥         B := by
  let P := 1 + 𝒜        (2 * (T : ℝ))
  let W := 7 * (T : ℝ) * P ^ 3 / 𝒥         B
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hP : 1 ≤ P := by dsimp [P]; linarith [𝒴               (by linarith : (1 : ℝ) ≤ 2 * T)]
  have hW0 : 0 ≤ W := by dsimp [W]; positivity
  have hblock (k : ℕ) (hk : k ∈ range (Nat.log 2 T + 1)) :
      |∑ n ∈ s.filter (fun n => dyadicIndex n = k),
        β n * ∑ m ∈ Ioc (lo n) (hi n), α m * symbol m n| ≤ W := by
    let t := s.filter (fun n => dyadicIndex n = k)
    let S := 2 ^ k
    let M := T / S
    have hS0 : 0 < S := Nat.pow_pos (by decide)
    have htS : t ⊆ Ioc S (2 * S) := by
      intro n hnt
      obtain ⟨hn, he⟩ := 𝒩.mp                 hnt
      simpa only [S, he] using mem_dyadic_range ((mem_Ioc.mp (hs hn)).1)
    have hts : t ⊆ s := 𝓺                    _ _
    have hST : S ≤ T := by
      have hh : k ≤ Nat.log 2 T := Nat.le_of_lt_succ (mem_range.mp hk)
      exact (Nat.pow_le_pow_right (by decide) hh).trans
        (𝔀                   2 (𝒶.mp                      hT))
    have he : ∑ n ∈ t, β n * ∑ m ∈ Ioc (lo n) (hi n), α m * symbol m n =
        ∑ m ∈ Ioc 0 M, α m * ∑ n ∈ t, β n * window lo hi m n := by
      have hf (n : ℕ) (hnt : n ∈ t) :
          (Ioc 0 M).filter (fun m => m ∈ Ioc (lo n) (hi n)) = Ioc (lo n) (hi n) := by
        have hn0 : 0 < n := 𝒸                 (mem_Ioc.mp (htS hnt)).1
        ext m
        constructor
        · exact fun hm => (mem_filter.mp hm).2
        · intro hm
          obtain ⟨hmlo, hmhi⟩ := mem_Ioc.mp hm
          have hmn := (𝒱                     hn0).mp (hmhi.trans (hhi n (hts hnt)))
          have hM : m ≤ M := (𝒱                     hS0).mpr
            ((𝓀                   m (mem_Ioc.mp (htS hnt)).1.le).trans hmn)
          exact 𝒩.mpr                 ⟨mem_Ioc.mpr ⟨𝒸                 hmlo, hM⟩, hm⟩
      calc
        _ = ∑ n ∈ t, ∑ m ∈ Ioc 0 M, α m * (β n * window lo hi m n) := by
          refine 𝒞                rfl (fun n hnt => ?_)
          rw [← hf n hnt, 𝒯             , 𝒲                ]
          refine 𝒞                rfl (fun m _ => ?_)
          by_cases h : m ∈ Ioc (lo n) (hi n)
          · rw [if_pos h, window, if_pos h]
            ring
          · simp [h, window]
        _ = _ := by rw [𝓨              ]; simp only [𝒯             ]
    rw [show s.filter (fun n => dyadicIndex n = k) = t from rfl, he]
    exact unequal_window_bound T B M S hB hS0 hST (𝓃                   T S) t α β lo hi htS
      (fun n hnt => hn n (hts hnt)) (fun n hnt => hlo n (hts hnt)) (fun n hnt => hshort n (hts hnt))
      (weighted_energies (𝓊               T S) hST t htS α β hαβ)
  rw [sum_dyadic hs (fun n => β n * ∑ m ∈ Ioc (lo n) (hi n), α m * symbol m n)]
  calc
    _ ≤ ∑ k ∈ range (Nat.log 2 T + 1),
          |∑ n ∈ s.filter (fun n => dyadicIndex n = k),
            β n * ∑ m ∈ Ioc (lo n) (hi n), α m * symbol m n| := 𝒵                         _ _
    _ ≤ ∑ _ ∈ range (Nat.log 2 T + 1), W := 𝒦                 hblock
    _ = (↑(Nat.log 2 T) + 1) * W := by simp [𝓠               , nsmul_eq_mul]
    _ ≤ ((1 + (𝒜        2)⁻¹) * P) * W := mul_le_mul_of_nonneg_right (dyadic_count_le hT) hW0
    _ = _ := by dsimp [W, P]; ring

end JacobiAsymptotic

end

section

open ArithmeticFunction Finset Nat
open scoped NumberTheorySymbols

namespace JacobiAsymptotic

noncomputable def unequalBound (N B : ℕ) : ℝ :=
  7 * (1 + (𝒜        2)⁻¹) * (N : ℝ) * (1 + 𝒜        (2 * (N : ℝ))) ^ 4 / 𝒥         B

theorem small_odd_denominator_unequal_bound (N B : ℕ) (hN : 1 ≤ N) (hB : 0 < B) :
    |∑ n ∈ Ioc B N, denominatorWeight n * ∑ m ∈ Ioc (B * n) (N / n),
        twoWeight m * symbol m n| ≤ unequalBound N B := by
  classical
  let s := (Ioc B N).filter (fun n => Odd n ∧ Squarefree n)
  have hs : s ⊆ Ioc 1 N := (𝓺                    _ _).trans (𝓫                          hB)
  have hn (n : ℕ) (hn : n ∈ s) : Odd n ∧ Squarefree n := (mem_filter.mp hn).2
  have hshort (n : ℕ) (hn : n ∈ s) : B < 2 * n := by
    have := (mem_Ioc.mp (mem_filter.mp hn).1).1
    omega
  have hre : ∑ n ∈ s, denominatorWeight n * ∑ m ∈ Ioc (B * n) (N / n),
      twoWeight m * symbol m n =
      ∑ n ∈ Ioc B N, denominatorWeight n * ∑ m ∈ Ioc (B * n) (N / n),
        twoWeight m * symbol m n := by
    dsimp only [s]
    rw [𝒲                ]
    refine 𝒞                rfl (fun n _ => ?_)
    by_cases h : Odd n ∧ Squarefree n
    · simp [h]
    · simp [h, denominatorWeight_eq_zero h]
  rw [← hre]
  exact unequal_sum_bound N B hN hB s hs twoWeight denominatorWeight (fun n => B * n)
    (fun n => N / n) hn (fun _ _ => le_rfl) (fun _ _ => le_rfl) hshort
    (Or.inl ⟨fun n => (abs_of_nonneg (twoWeight_nonneg n)).le,
      fun n => (abs_of_nonneg (denominatorWeight_nonneg n)).trans_le (denominatorWeight_le_one n)⟩)

private theorem symbol_reciprocity {a n : ℕ} (ha : Odd a) (hn : Odd n) :
    symbol a n = ((-1 : ℝ) ^ (a / 2)) ^ (n / 2) * symbol n a := by
  simp only [symbol, jacobiSym.quadratic_reciprocity ha hn, 𝔡           , Int.cast_pow,
    Int.cast_neg, 𝔟           , pow_mul]

private theorem short_odd_numerator_unequal_bound (N B δ : ℕ) (hN : 1 ≤ N) (hB : 0 < B)
    (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) (s : Finset ℕ) (hs : s ⊆ Ioc 1 N)
    (ha : ∀ a ∈ s, Odd a ∧ Squarefree a ∧ B < δ * a)
    (g : ℕ → ℝ) (hg : ∀ n, |g n| ≤ 1) :
    |∑ a ∈ s, twoWeight a * ∑ n ∈ Ioc (B * (δ * a)) (N / (δ * a)),
        (denominatorWeight n * g n) * symbol a n| ≤ 2 * unequalBound N B := by
  classical
  let f (a : ℕ) := twoWeight a * ∑ n ∈ Ioc (B * (δ * a)) (N / (δ * a)),
    (denominatorWeight n * g n) * symbol a n
  have hclass (t : Finset ℕ) (ht : t ⊆ s) (e : ℝ) (he : |e| ≤ 1)
      (hSign : ∀ a ∈ t, (-1 : ℝ) ^ (a / 2) = e) :
      |∑ a ∈ t, f a| ≤ unequalBound N B := by
    let α (n : ℕ) := (denominatorWeight n * g n) * e ^ (n / 2)
    have hweights (n : ℕ) : |α n| ≤ 1 := by
      simp only [α, abs_mul, abs_pow, abs_of_nonneg (denominatorWeight_nonneg n)]
      have ha : denominatorWeight n * |g n| ≤ 1 := by
        simpa only [one_mul] using mul_le_mul (denominatorWeight_le_one n) (hg n) (abs_nonneg _) zero_le_one
      simpa only [one_mul] using mul_le_mul ha (pow_le_one₀ (abs_nonneg e) he)
        (by positivity) zero_le_one
    have hre : ∑ a ∈ t, f a = ∑ a ∈ t, twoWeight a *
        ∑ n ∈ Ioc (B * (δ * a)) (N / (δ * a)), α n * symbol n a := by
      refine 𝒞                rfl (fun a hat => ?_)
      unfold f
      congr 1
      refine 𝒞                rfl (fun n _ => ?_)
      by_cases hno : Odd n
      · rw [symbol_reciprocity (ha a (ht hat)).1 hno, hSign a hat]
        dsimp [α]
        ring
      · simp [α, denominatorWeight, hno]
    rw [hre]
    have hmono (a : ℕ) : a ≤ δ * a := 𝓆                      a hδ0
    have hhi (a : ℕ) (hat : a ∈ t) : N / (δ * a) ≤ N / a := by
      have ha0 := 𝒸                 (mem_Ioc.mp (hs (ht hat))).1
      apply (𝒱                     ha0).mpr
      exact (𝓀                   _ (hmono a)).trans (𝓃                   ..)
    exact unequal_sum_bound N B hN hB t (ht.trans hs) α twoWeight
      (fun a => B * (δ * a)) (fun a => N / (δ * a))
      (fun a hat => ⟨(ha a (ht hat)).1, (ha a (ht hat)).2.1⟩)
      (fun a _ => 𝓀                   B (hmono a)) hhi
      (fun a hat => (ha a (ht hat)).2.2.trans_le (𝓪                    a hδ2))
      (Or.inr ⟨hweights, fun n => (abs_of_nonneg (twoWeight_nonneg n)).le⟩)
  have hE := hclass (s.filter (fun a => Even (a / 2))) (filter_subset _ _) 1 (by norm_num)
    (fun a ha => ((mem_filter.mp ha).2).neg_one_pow)
  have hO := hclass (s.filter (fun a => ¬Even (a / 2))) (filter_subset _ _) (-1) (by norm_num)
    (fun a ha => (Nat.not_even_iff_odd.mp (mem_filter.mp ha).2).neg_one_pow)
  change |∑ a ∈ s, f a| ≤ _
  rw [← 𝓻                                    s (fun a => Even (a / 2)) f]
  exact (abs_add_le ..).trans (by linarith only [hE, hO])

private theorem twoWeight_of_not_squarefree {n : ℕ} (hn : ¬Squarefree n) : twoWeight n = 0 := by
  change sfWeight 2 n = 0
  simp [sfWeight, hn]

theorem small_numerator_unequal_bound (N B : ℕ) (hN : 1 ≤ N) (hB : 2 ≤ B) :
    |∑ m ∈ Ioc B N, twoWeight m *
      ∑ n ∈ Ioc (B * m) (N / m), denominatorWeight n * symbol m n| ≤
      6 * unequalBound N B := by
  classical
  let f (m : ℕ) := twoWeight m *
    ∑ n ∈ Ioc (B * m) (N / m), denominatorWeight n * symbol m n
  let s := (Ioc B N).filter Squarefree
  let sOdd := s.filter Odd
  let sEven := s.filter (fun m => ¬Odd m)
  let sHalf := (Ioc 1 N).filter (fun a => Odd a ∧ Squarefree a ∧ 2 * a ∈ Ioc B N)
  have hB0 : 0 < B := by omega
  have hre : ∑ m ∈ s, f m = ∑ m ∈ Ioc B N, f m := by
    dsimp only [s]
    rw [𝒲                ]
    refine 𝒞                rfl (fun m _ => ?_)
    by_cases h : Squarefree m
    · simp [h]
    · simp [f, h, twoWeight_of_not_squarefree h]
  have hodd : |∑ m ∈ sOdd, f m| ≤ 2 * unequalBound N B := by
    have hss : sOdd ⊆ Ioc 1 N := (filter_subset _ _).trans
      ((filter_subset _ _).trans (Ioc_subset_Ioc_left (by omega)))
    have hh (a : ℕ) (ha : a ∈ sOdd) : Odd a ∧ Squarefree a ∧ B < 1 * a := by
      obtain ⟨hs, ho⟩ := 𝒩.mp                 ha
      obtain ⟨hi, hf⟩ := 𝒩.mp                 hs
      exact ⟨ho, hf, by simpa using (mem_Ioc.mp hi).1⟩
    simpa only [one_mul, mul_one, f] using
      short_odd_numerator_unequal_bound N B 1 hN hB0 (by decide) (by decide) sOdd hss hh
        (fun _ => 1) (by simp)
  have hvalid (a : ℕ) (ha : a ∈ sHalf) :
      Odd a ∧ Squarefree a ∧ 2 * a ∈ Ioc B N := (𝒩.mp                 ha).2
  have hmap (m : ℕ) (hm : m ∈ sEven) : m / 2 ∈ sHalf := by
    obtain ⟨hs, hno⟩ := 𝒩.mp                 hm
    obtain ⟨hI, hf⟩ := 𝒩.mp                 hs
    have he : Even m := 𝓩.mp                    hno
    have hex : 2 * (m / 2) = m := by obtain ⟨k, rfl⟩ := he; omega
    have hc : (2 : ℕ).Coprime (m / 2) := 𝓏                             (by rw [hex]; exact hf)
    have hhalf : Squarefree (m / 2) :=
      hf.squarefree_of_dvd ⟨2, by simpa [mul_comm] using hex.symm⟩
    obtain ⟨hmB, hmN⟩ := mem_Ioc.mp hI
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, (𝓊               ..).trans hmN⟩,
      hc.odd_of_left, hhalf, by rwa [hex]⟩
  have hback (a : ℕ) (ha : a ∈ sHalf) : 2 * a ∈ sEven := by
    obtain ⟨ho, hf, hi⟩ := hvalid a ha
    have he : Even (2 * a) := ⟨a, two_mul a⟩
    exact 𝒩.mpr                 ⟨𝒩.mpr                
      ⟨hi, (𝓮                  ho.coprime_two_left).mpr ⟨𝕏.squarefree            , hf⟩⟩,
      𝓩.mpr                    he⟩
  have hEven : |∑ m ∈ sEven, f m| ≤ 4 * unequalBound N B := by
    have heq : ∑ m ∈ sEven, f m = ∑ a ∈ sHalf, f (2 * a) := by
      refine 𝔉                (fun m => m / 2) (fun a => 2 * a) hmap hback ?_
        (fun a _ => by omega) ?_
      · intro m hm
        have he := 𝓩.mp                    (𝒩.mp                 hm).2
        obtain ⟨k, rfl⟩ := he
        omega
      · intro m hm
        have he := 𝓩.mp                    (𝒩.mp                 hm).2
        have h : 2 * (m / 2) = m := by obtain ⟨k, rfl⟩ := he; omega
        rw [h]
    have heq' : ∑ a ∈ sHalf, f (2 * a) = 2 * ∑ a ∈ sHalf, twoWeight a *
        ∑ n ∈ Ioc (B * (2 * a)) (N / (2 * a)), (denominatorWeight n * symbol 2 n) * symbol a n := by
      rw [𝒯             ]
      refine 𝒞                rfl (fun a ha => ?_)
      have hh : twoWeight (2 * a) = 2 * twoWeight a := by
        rw [twoWeight_multiplicative.2 (hvalid a ha).1.coprime_two_left]
        exact congrArg (fun b => b * twoWeight a) (sfWeight_prime 2 𝕏            )
      unfold f
      rw [hh, mul_assoc]
      congr 1
      congr 1
      refine 𝒞                rfl (fun n _ => ?_)
      rw [symbol_mul_left]
      ring
    rw [heq, heq', abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hb := short_odd_numerator_unequal_bound N B 2 hN hB0 (by decide) le_rfl sHalf
      (filter_subset _ _) (fun a ha =>
        ⟨(hvalid a ha).1, (hvalid a ha).2.1, (mem_Ioc.mp (hvalid a ha).2.2).1⟩)
      (fun n => symbol 2 n) (symbol_abs_le_one 2)
    linarith only [hb]
  change |∑ m ∈ Ioc B N, f m| ≤ _
  rw [← hre, ← 𝓻                                    s Odd f]
  exact (abs_add_le ..).trans (by linarith only [hodd, hEven])

end JacobiAsymptotic

end

section

open Finset Nat

namespace JacobiAsymptotic

noncomputable def region (N : ℕ) (P : ℕ → ℕ → Prop) : ℝ := by
  classical
  exact ∑ n ∈ Ioc 1 N, denominatorWeight n *
    ∑ m ∈ (Ioc 0 (N / n)).filter (fun m => P m n), twoWeight m * symbol m n

theorem region_unfiltered (N : ℕ) (P : ℕ → ℕ → Prop) [∀ m n, Decidable (P m n)] :
    region N P = ∑ n ∈ Ioc 0 N, ∑ m ∈ Ioc 0 (N / n),
      if 1 < n ∧ P m n then twoWeight m * denominatorWeight n * symbol m n else 0 := by
  classical
  have hF : (Ioc 0 N).filter (1 < ·) = Ioc 1 N := by
    ext n
    simp only [mem_filter, mem_Ioc]
    omega
  unfold region
  rw [← hF, 𝒲                ]
  refine 𝒞                rfl (fun n _ => ?_)
  by_cases hn : 1 < n
  · simp only [hn, true_and]
    rw [𝒯             , 𝒲                ]
    refine 𝒞                rfl (fun m _ => ?_)
    by_cases h : P m n <;> simp [h, mul_left_comm, mul_comm]
  · simp [hn]

theorem region_rows (N : ℕ) (P : ℕ → ℕ → Prop) [∀ m n, Decidable (P m n)] :
    region N P =
      ∑ m ∈ Ioc 0 N, ∑ n ∈ (Ioc 0 (N / m)).filter (fun n => 1 < n ∧ P m n),
        twoWeight m * denominatorWeight n * symbol m n := by
  rw [region_unfiltered N P, ← sum_hyperbola_comm N
    (fun m n => if 1 < n ∧ P m n then twoWeight m * denominatorWeight n * symbol m n else 0)]
  simp [𝒲                ]

theorem region_congr (N : ℕ) (P Q : ℕ → ℕ → Prop)
    (h : ∀ m n, 0 < m → 1 < n → m * n ≤ N → (P m n ↔ Q m n)) :
    region N P = region N Q := by
  classical
  unfold region
  refine 𝒞                rfl (fun n hn => ?_)
  congr 1
  refine 𝒞                ?_ (fun _ _ => rfl)
  ext m
  simp only [mem_filter]
  constructor <;> rintro ⟨hm, hmP⟩
  all_goals
    obtain ⟨hn1, hnN⟩ := mem_Ioc.mp hn
    have hn0 := 𝒸                 hn1
    obtain ⟨hm0, hmn⟩ := mem_Ioc.mp hm
    have hprod := (𝒱                     hn0).mp hmn
  · exact ⟨hm, (h m n hm0 hn1 hprod).mp hmP⟩
  · exact ⟨hm, (h m n hm0 hn1 hprod).mpr hmP⟩

theorem region_partition (N : ℕ) (P Q : ℕ → ℕ → Prop) :
    region N P = region N (fun m n => P m n ∧ Q m n) +
      region N (fun m n => P m n ∧ ¬Q m n) := by
  classical
  unfold region
  rw [← 𝓎                     ]
  refine 𝒞                rfl (fun n _ => ?_)
  rw [← mul_add]
  congr 1
  simp only [𝒲                , ← 𝓎                     ]
  exact 𝒞                rfl (fun m _ => by
    by_cases h : P m n <;> by_cases hq : Q m n <;> simp [h, hq])

theorem region_all (N : ℕ) : region N (fun _ _ => True) = nonaxisSum N := by
  classical
  simp [region, nonaxisSum]

theorem region_small_denominator_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N B : ℕ),
      |region N (fun _ n => n ≤ B)| ≤
        C * (N : ℝ) ^ (3 / 4 : ℝ) * (B : ℝ) ^ (5 / 4 : ℝ) := by
  obtain ⟨C, hC, h⟩ := small_denominator_sum_bound
  refine ⟨C, hC, fun N B => ?_⟩
  classical
  let s := (Ioc 1 N).filter (fun n => n ≤ B ∧ Odd n ∧ Squarefree n)
  have hs : s ⊆ Ioc 1 B := by
    intro n hn
    obtain ⟨hI, hB, hodd, hsf⟩ := 𝒩.mp                 hn
    exact 𝒳.mpr              ⟨(mem_Ioc.mp hI).1, hB⟩
  have hre : region N (fun _ n => n ≤ B) =
      ∑ n ∈ s, denominatorWeight n * ∑ m ∈ Ioc 0 (N / n), twoWeight m * symbol m n := by
    rw [region]
    dsimp only [s]
    rw [𝒲                ]
    refine 𝒞                rfl (fun n _ => ?_)
    by_cases hb : n ≤ B
    · by_cases h : Odd n ∧ Squarefree n
      · simp [hb, h]
      · simp [hb, h, denominatorWeight_eq_zero h]
    · simp [hb]
  rw [hre]
  refine h N B s denominatorWeight hs (fun n hn => ?_)
  have hh := (mem_filter.mp hn).2
  exact ⟨hh.2.2, hh.2.1, (abs_of_nonneg (denominatorWeight_nonneg n)).trans_le (denominatorWeight_le_one n)⟩

theorem region_small_numerator_bound (N B : ℕ) :
    |region N (fun m n => B < n ∧ m ≤ B)| ≤ (N : ℝ) * (harmonic B : ℝ) ^ 2 := by
  classical
  let s := (Ioc 0 N).filter (· ≤ B)
  let t (m : ℕ) := (Ioc 0 (N / m)).filter (fun n => 1 < n ∧ B < n)
  have hs : s ⊆ Ioc 0 B := fun m hm => mem_Ioc.mpr
    ⟨(mem_Ioc.mp (mem_filter.mp hm).1).1, (mem_filter.mp hm).2⟩
  have h0 : 0 ∉ s := fun h => (Nat.lt_irrefl 0) (mem_Ioc.mp (hs h)).1
  have hre : region N (fun m n => B < n ∧ m ≤ B) =
      ∑ m ∈ s, ∑ n ∈ t m, twoWeight m * denominatorWeight n * symbol m n := by
    rw [region_rows]
    dsimp only [s]
    rw [𝒲                ]
    refine 𝒞                rfl (fun m _ => ?_)
    by_cases hm : m ≤ B
    · simp [hm, t]
    · simp [hm]
  rw [hre]
  exact (numerator_mass_bound N s t h0 (fun m _ => filter_subset _ _)).trans
    (mul_le_mul_of_nonneg_left (twoWeight_harmonic_of_subset hs) (𝒢               _))

theorem region_low_product_bound (N R : ℕ) (P : ℕ → ℕ → Prop) :
    |region N (fun m n => P m n ∧ m * n ≤ R)| ≤ (R : ℝ) * (harmonic N : ℝ) ^ 2 := by
  classical
  rw [region_rows]
  refine (numerator_mass_bound R (Ioc 0 N) _ (by simp) ?_).trans
    (mul_le_mul_of_nonneg_left (twoWeight_harmonic_of_subset Subset.rfl) (𝒢               _))
  intro m hm n hn
  have hh := (mem_filter.mp hn).2
  exact mem_Ioc.mpr ⟨𝒸                 hh.1,
    (𝒱                     (mem_Ioc.mp hm).1).mpr (by simpa only [mul_comm n m] using hh.2.2)⟩

theorem region_long_numerator_bound (N B : ℕ) (hN : 1 ≤ N) (hB : 2 ≤ B) :
    |region N (fun m n => B < n ∧ B * n < m)| ≤ unequalBound N B := by
  classical
  have hF : (Ioc 1 N).filter (fun n => B < n) = Ioc B N := by
    ext n
    simp only [mem_filter, mem_Ioc]
    omega
  have hre : region N (fun m n => B < n ∧ B * n < m) =
      ∑ n ∈ Ioc B N, denominatorWeight n * ∑ m ∈ Ioc (B * n) (N / n),
        twoWeight m * symbol m n := by
    rw [region, ← hF, 𝒲                ]
    refine 𝒞                rfl (fun n _ => ?_)
    by_cases hn : B < n
    · simp only [hn, true_and, if_true]
      congr 1
      apply 𝒞                _ (fun _ _ => rfl)
      ext m
      simp only [mem_filter, mem_Ioc]
      omega
    · simp [hn]
  rw [hre]
  exact small_odd_denominator_unequal_bound N B hN (by omega)

theorem region_long_denominator_bound (N B : ℕ) (hN : 1 ≤ N) (hB : 2 ≤ B) :
    |region N (fun m n => B < m ∧ B * m < n)| ≤ 6 * unequalBound N B := by
  classical
  have hF : (Ioc 0 N).filter (fun m => B < m) = Ioc B N := by
    ext m
    simp only [mem_filter, mem_Ioc]
    omega
  have hre : region N (fun m n => B < m ∧ B * m < n) =
      ∑ m ∈ Ioc B N, twoWeight m *
        ∑ n ∈ Ioc (B * m) (N / m), denominatorWeight n * symbol m n := by
    rw [region_rows, ← hF, 𝒲                ]
    refine 𝒞                rfl (fun m _ => ?_)
    by_cases hm : B < m
    · simp only [hm, true_and, if_true]
      rw [𝒯             ]
      have hf : (Ioc 0 (N / m)).filter (fun n => 1 < n ∧ B * m < n) =
          Ioc (B * m) (N / m) := by
        have hb : 1 ≤ B * m := (by omega : 1 ≤ B).trans
          (𝓗                       B (𝒸                 hm))
        ext n
        simp only [mem_filter, mem_Ioc]
        omega
      rw [hf]
      exact 𝒞                rfl (fun _ _ => by ring)
    · simp [hm]
  rw [hre]
  exact small_numerator_unequal_bound N B hN hB

def comparable (B m n : ℕ) : Prop :=
  ((B < n ∧ B < m) ∧ m ≤ B * n) ∧ n ≤ B * m

theorem region_balanced_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ (N B : ℕ), 1 ≤ N → 2 ≤ B → 2 ≤ N.sqrt / B →
      |region N (fun m n => comparable B m n ∧ N / B < m * n)| ≤
        (N : ℝ) * (1 + 𝒜        N) * (K / 𝒥         (𝒜        (N.sqrt / B : ℕ)) *
          (2 + 𝒜        (B * N).sqrt - 𝒜        (N.sqrt / B : ℕ))) := by
  obtain ⟨K, hK, h⟩ := balanced_strip_bound
  refine ⟨K, hK, fun N B hN hB hL => ?_⟩
  classical
  let L := N.sqrt / B
  let H := (B * N).sqrt
  let s := (Ioc 1 N).filter (fun n => n ∈ Ioc L H)
  let t (n : ℕ) := (Ioc 0 (N / n)).filter (fun m => comparable B m n ∧ N / B < m * n)
  have hB0 : 0 < B := by omega
  have hLH : L ≤ H := (𝓊               ..).trans
    (𝔑                (𝓆                      N hB0))
  have ht (n : ℕ) (hn : 1 < n) (m : ℕ) (hm : m ∈ t n) : n ∈ Ioc L H := by
    obtain ⟨hmI, ⟨⟨_, hmun⟩, hnum⟩, hlarge⟩ := 𝒩.mp                 hm
    have hn0 : 0 < n := 𝒸                 hn
    have hprod := (𝒱                     hn0).mp (mem_Ioc.mp hmI).2
    have hNlarge : N < (m * n) * B := by
      exact lt_of_not_ge (fun he => hlarge.not_ge ((𝒱                     hB0).mpr he))
    have hbelow : N.sqrt < B * n := Nat.sqrt_lt.mpr (hNlarge.trans_le (by
      calc
        (m * n) * B ≤ ((B * n) * n) * B :=
          𝓪                    B (𝓪                    n hmun)
        _ = (B * n) * (B * n) := by ring))
    have hLlt : L < n := by
      apply lt_of_not_ge
      intro hge
      exact hbelow.not_ge (by
        have hf := (𝒱                     hB0).mp hge
        simpa only [mul_comm n B] using hf)
    have hH : n ≤ H := Nat.le_sqrt.mpr (by
      calc
        n * n ≤ (B * m) * n := 𝓪                    n hnum
        _ = B * (m * n) := by ring
        _ ≤ B * N := 𝓀                   B hprod)
    exact mem_Ioc.mpr ⟨hLlt, hH⟩
  have hre : region N (fun m n => comparable B m n ∧ N / B < m * n) =
      ∑ n ∈ s, denominatorWeight n * ∑ m ∈ t n, twoWeight m * symbol m n := by
    unfold region
    dsimp only [s]
    rw [𝒲                ]
    refine 𝒞                rfl (fun n hn => ?_)
    by_cases hh : n ∈ Ioc L H
    · rw [if_pos hh]
      congr 1
      refine 𝒞                ?_ (fun _ _ => rfl)
      ext m
      simp only [t, 𝒩                ]
    · rw [if_neg hh]
      apply mul_eq_zero_of_right
      refine 𝓽                  (fun m hm => ?_)
      have hmt : m ∈ t n := by simpa only [t, 𝒩                ] using hm
      exact (hh (ht n (mem_Ioc.mp hn).1 m hmt)).elim
  rw [hre]
  exact h L H N hL hLH hN s t (fun _ hn => (𝒩.mp                 hn).2)
    (fun _ _ => 𝓺                    _ _)

private theorem region_short_split (N B : ℕ) (hB : 2 ≤ B) :
    region N (fun m n => B < n ∧ B < m) =
      region N (fun m n => B < n ∧ B * n < m) +
      (region N (fun m n => B < m ∧ B * m < n) + region N (comparable B)) := by
  rw [region_partition N (fun m n => B < n ∧ B < m) (fun m n => B * n < m)]
  have hB0 : 0 < B := by omega
  have ha : region N (fun m n => (B < n ∧ B < m) ∧ B * n < m) =
      region N (fun m n => B < n ∧ B * n < m) := by
    apply region_congr
    intro m n _ _ _
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · intro h
      have hBn : B ≤ B * n := 𝓗                       B (by omega)
      exact ⟨⟨h.1, hBn.trans_lt h.2⟩, h.2⟩
  rw [ha, region_partition N (fun m n => (B < n ∧ B < m) ∧ ¬B * n < m) (fun m n => B * m < n)]
  congr 1
  congr 1
  · apply region_congr
    intro m n _ _ _
    constructor
    · exact fun h => ⟨h.1.1.2, h.2⟩
    · intro h
      have hBm : B ≤ B * m := 𝓗                       B (by omega)
      have hm : m ≤ B * m := 𝓆                      m hB0
      have hn : n ≤ B * n := 𝓆                      n hB0
      exact ⟨⟨⟨hBm.trans_lt h.2, h.1⟩, not_lt.mpr (hm.trans (h.2.le.trans hn))⟩, h.2⟩
  · apply region_congr
    intro _ _ _ _ _
    simp only [comparable, not_lt]

/-- The six estimates for the off-axis sum, before choosing the logarithmic cutoff. -/
theorem nonaxis_finite_bound :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 < K ∧ ∀ (N B : ℕ), 1 ≤ N → 2 ≤ B → 2 ≤ N.sqrt / B →
      |nonaxisSum N| ≤ C * (N : ℝ) ^ (3 / 4 : ℝ) * (B : ℝ) ^ (5 / 4 : ℝ) +
        (N : ℝ) * (harmonic B : ℝ) ^ 2 + (↑(N / B : ℕ) : ℝ) * (harmonic N : ℝ) ^ 2 +
        (N : ℝ) * (1 + 𝒜        N) * (K / 𝒥         (𝒜        (N.sqrt / B : ℕ)) *
          (2 + 𝒜        (B * N).sqrt - 𝒜        (N.sqrt / B : ℕ))) + 7 * unequalBound N B := by
  obtain ⟨C, hC, hsmall⟩ := region_small_denominator_bound
  obtain ⟨K, hK, hbal⟩ := region_balanced_bound
  refine ⟨C, K, hC, hK, fun N B hN hB hL => ?_⟩
  have hs := region_partition N (fun _ _ => True) (fun _ n => n ≤ B)
  simp only [region_all, true_and, not_le] at hs
  have hc := region_partition N (fun _ n => B < n) (fun m _ => m ≤ B)
  simp only [not_le] at hc
  have hb := region_partition N (comparable B) (fun m n => m * n ≤ N / B)
  simp only [not_le] at hb
  rw [hs, hc, region_short_split N B hB, hb]
  let a := region N (fun _ n => n ≤ B)
  let b := region N (fun m n => B < n ∧ m ≤ B)
  let c := region N (fun m n => B < n ∧ B * n < m)
  let d := region N (fun m n => B < m ∧ B * m < n)
  let e := region N (fun m n => comparable B m n ∧ m * n ≤ N / B)
  let f := region N (fun m n => comparable B m n ∧ N / B < m * n)
  change |a + (b + (c + (d + (e + f))))| ≤ _
  have h1 := abs_add_le a (b + (c + (d + (e + f))))
  have h2 := abs_add_le b (c + (d + (e + f)))
  have h3 := abs_add_le c (d + (e + f))
  have h4 := abs_add_le d (e + f)
  have h5 := abs_add_le e f
  have ha := hsmall N B
  have hb := region_small_numerator_bound N B
  have hc := region_long_numerator_bound N B hN hB
  have hd := region_long_denominator_bound N B hN hB
  have he := region_low_product_bound N (N / B) (comparable B)
  have hf := hbal N B hN hB hL
  linarith only [h1, h2, h3, h4, h5, ha, hb, hc, hd, he, hf]

end JacobiAsymptotic

end

section

open Filter Nat
open scoped Topology

namespace JacobiAsymptotic

noncomputable def logHeight (N : ℕ) : ℝ := 1 + 𝒜        (2 * (N : ℝ))

noncomputable def cutoff (N : ℕ) : ℕ := ⌈logHeight N ^ 16⌉₊

theorem logHeight_tendsto : Tendsto logHeight atTop atTop := by
  have hN : Tendsto (fun N : ℕ => (2 : ℝ) * N) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  exact tendsto_atTop_add_const_left atTop (1 : ℝ) (𝓚.comp                      hN)

theorem logHeight_ge_one {N : ℕ} (hN : 1 ≤ N) : 1 ≤ logHeight N := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog := 𝒴               (show (1 : ℝ) ≤ 2 * N by linarith)
  dsimp [logHeight]
  linarith

private theorem log_two_le_one : 𝒜        2 ≤ 1 := by
  have h := 𝓈                          (by norm_num : (0 : ℝ) < 2)
  norm_num at h
  exact h

theorem logHeight_le_four_log {N : ℕ} (hN : 1 ≤ N) (hlog : 1 ≤ 𝒜        (N : ℝ)) :
    logHeight N ≤ 4 * 𝒜        (N : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast 𝒪                  (𝒶.mp                      hN)
  rw [logHeight, 𝓶            (by norm_num) hN0.ne']
  linarith [log_two_le_one]

theorem cutoff_bounds {N : ℕ} (hN : 1 ≤ N) :
    logHeight N ^ 16 ≤ (cutoff N : ℝ) ∧ (cutoff N : ℝ) ≤ 2 * logHeight N ^ 16 := by
  have hP := logHeight_ge_one hN
  have hp : 1 ≤ logHeight N ^ 16 := one_le_pow₀ hP
  have hq : (cutoff N : ℝ) ≤ logHeight N ^ 16 + 1 :=
    (show (cutoff N : ℝ) ≤ (↑⌊logHeight N ^ 16⌋₊ : ℝ) + 1 by
      unfold cutoff
      exact_mod_cast Nat.ceil_le_floor_add_one (logHeight N ^ (16 : ℕ))).trans
        (add_le_add_left (𝓛            (by positivity)) 1)
  exact ⟨Nat.le_ceil _, by linarith⟩

theorem eventual_cutoff_parameters :
    ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ 1 ≤ 𝒜        (N : ℝ) ∧
      8 * 𝒜        4 ≤ 𝒜        (N : ℝ) ∧ 2 ≤ cutoff N ∧
      𝒜        (cutoff N : ℝ) ≤ 𝒜        (N : ℝ) / 10 ∧
      𝒜        (cutoff N : ℝ) ≤ logHeight N ^ (1 / 4 : ℝ) := by
  have hNlog : Tendsto (fun N : ℕ => 𝒜        (N : ℝ)) atTop atTop :=
    𝓚.comp                      tendsto_natCast_atTop_atTop
  have hPlog : Tendsto (fun N : ℕ => 𝒜        (logHeight N)) atTop atTop :=
    𝓚.comp                      logHeight_tendsto
  have hslow := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero.comp
    logHeight_tendsto).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 17))
  have hratio := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
    logHeight_tendsto).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 40))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hNlog.eventually_ge_atTop 1,
    hNlog.eventually_ge_atTop (8 * 𝒜        4), hPlog.eventually_ge_atTop 1, hslow, hratio] with
      N hN hNlog hNlog4 hPlog hslow hratio
  have hN0 : (0 : ℝ) < N := by exact_mod_cast 𝒪                  (𝒶.mp                      hN)
  have hP2 : 2 ≤ logHeight N := by
    have hlog := 𝒬               hN0 (show (N : ℝ) ≤ 2 * N by linarith)
    dsimp [logHeight]
    linarith
  have hP1 := logHeight_ge_one hN
  have hP0 : 0 < logHeight N := zero_lt_one.trans_le hP1
  have hcut : (2 : ℝ) ≤ cutoff N := calc
    _ ≤ logHeight N := hP2
    _ ≤ logHeight N ^ 16 := le_self_pow₀ hP1 (by decide)
    _ ≤ _ := (cutoff_bounds hN).1
  have hb0 : (0 : ℝ) < cutoff N := by linarith
  have hlogB := 𝒬               hb0 (cutoff_bounds hN).2
  rw [𝓶            (by norm_num) (pow_pos hP0 _).ne', 𝔄           ] at hlogB
  have hLogB : 𝒜        (cutoff N : ℝ) ≤ 17 * 𝒜        (logHeight N) := by
    norm_num at hlogB
    linarith only [hlogB, hPlog, log_two_le_one]
  change 𝒜        (logHeight N) / logHeight N ^ (1 / 4 : ℝ) < 1 / 17 at hslow
  have hslow' := (div_lt_iff₀ (𝔤                    hP0 _)).mp hslow
  have hquarter : 𝒜        (cutoff N : ℝ) ≤ logHeight N ^ (1 / 4 : ℝ) := by
    linarith only [hLogB, hslow']
  change logHeight N ^ (-(3 / 4 : ℝ)) < 1 / 40 at hratio
  have hp : logHeight N ^ (1 / 4 : ℝ) = logHeight N * logHeight N ^ (-(3 / 4 : ℝ)) := by
    rw [show (1 / 4 : ℝ) = 1 + -(3 / 4 : ℝ) by norm_num, 𝓱             hP0, 𝓾            ]
  have hbound := mul_le_mul_of_nonneg_left hratio.le hP0.le
  rw [← hp] at hbound
  refine ⟨hN, hNlog, hNlog4, by exact_mod_cast hcut, hquarter.trans ?_, hquarter⟩
  linarith only [hbound, logHeight_le_four_log hN hNlog]

private theorem sqrt_cast_bounds (N : ℕ) :
    (N.sqrt : ℝ) ≤ 𝒥         N ∧ 𝒥         N ≤ (N.sqrt : ℝ) + 1 := by
  constructor
  · apply (𝔅            (𝒢               _) (𝒢               _)).mpr
    exact_mod_cast 𝕐            N
  · apply 𝔵.mpr               
    refine ⟨by positivity, ?_⟩
    exact_mod_cast (Nat.lt_succ_sqrt' N).le

theorem band_geometry {N B : ℕ} (hN : 1 ≤ N) (hB : 2 ≤ B)
    (hNlog : 1 ≤ 𝒜        (N : ℝ)) (hNlog4 : 8 * 𝒜        4 ≤ 𝒜        (N : ℝ))
    (hsmall : 𝒜        (B : ℝ) ≤ 𝒜        (N : ℝ) / 10)
    (hquarter : 𝒜        (B : ℝ) ≤ logHeight N ^ (1 / 4 : ℝ)) :
    2 ≤ N.sqrt / B ∧
      logHeight N / 16 ≤ 𝒜        (↑(N.sqrt / B : ℕ) : ℝ) ∧
      2 + 𝒜        ((B * N).sqrt : ℝ) - 𝒜        (↑(N.sqrt / B : ℕ) : ℝ) ≤
        7 * logHeight N ^ (1 / 4 : ℝ) := by
  let L := N.sqrt / B
  let H := (B * N).sqrt
  have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hB0 : (0 : ℝ) < B := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast 𝒪                  (𝒶.mp                      hN)
  have hlog4 : 0 ≤ 𝒜        4 := 𝒴               (by norm_num)
  have hs0 : 0 < 𝒥         N := 𝓦.mpr             hN0
  have hS : (8 : ℝ) ≤ 𝒥         N / B := by
    have h8 : 𝒜        8 ≤ 2 * 𝒜        4 := by
      have hlog := 𝒬               (by norm_num : (0 : ℝ) < 8)
        (show (8 : ℝ) ≤ 4 ^ (2 : ℕ) by norm_num)
      simpa only [𝔄           , 𝕍             ] using hlog
    apply (𝔧                   (by norm_num) (by positivity)).mp
    rw [𝔜            hs0.ne' hB0.ne', 𝓲             hN0.le]
    linarith only [h8, hsmall, hNlog4, hlog4]
  have hs2 : 2 ≤ 𝒥         N := by
    have h := hS.trans (div_le_self hs0.le (by linarith : (1 : ℝ) ≤ B))
    linarith
  have hsNat : 𝒥         N / 2 ≤ (N.sqrt : ℝ) := by
    linarith only [(sqrt_cast_bounds N).2, hs2]
  have hBdivide : 𝒥         N / (2 * (B : ℝ)) ≤ (N.sqrt : ℝ) / B := by
    have hh := div_le_div_of_nonneg_right hsNat hB0.le
    convert hh using 1 <;> first | rfl | ring
  have hD : (4 : ℝ) ≤ (N.sqrt : ℝ) / B := by
    have hh := div_le_div_of_nonneg_right hS (by norm_num : (0 : ℝ) ≤ 2)
    norm_num at hh
    rw [div_div, mul_comm (B : ℝ) 2] at hh
    exact hh.trans hBdivide
  have hfloor := 𝓼                    ((N.sqrt : ℝ) / B)
  rw [𝓢                    , 𝔏                ] at hfloor
  have hLower : 𝒥         N / (4 * (B : ℝ)) ≤ (L : ℝ) := by
    have hh := div_le_div_of_nonneg_right hBdivide (by norm_num : (0 : ℝ) ≤ 2)
    rw [div_div, show (2 * (B : ℝ)) * 2 = 4 * (B : ℝ) by ring] at hh
    exact hh.trans (by dsimp [L]; linarith only [hD, hfloor])
  have hL2 : 2 ≤ L := by
    have hh := div_le_div_of_nonneg_right hS (by norm_num : (0 : ℝ) ≤ 4)
    norm_num at hh
    rw [div_div, mul_comm (B : ℝ) 4] at hh
    exact_mod_cast hh.trans hLower
  have hLlog := 𝒬               (by positivity : 0 < 𝒥         N / (4 * (B : ℝ))) hLower
  rw [𝔜            hs0.ne' (by positivity : 4 * (B : ℝ) ≠ 0), 𝓲             hN0.le,
    𝓶            (by norm_num) hB0.ne'] at hLlog
  have hLquarter : 𝒜        N / 4 ≤ 𝒜        (L : ℝ) := by
    linarith only [hsmall, hNlog4, hLlog, hNlog]
  have hLH : L ≤ H := (𝓊               ..).trans
    (𝔑                (𝓆                      N (by omega)))
  have hH0 : (0 : ℝ) < H := by exact_mod_cast (𝒸                 (by omega : 1 < H))
  have hHsqrt : (H : ℝ) ≤ 𝒥         ((B : ℝ) * N) := by
    simpa only [𝓭           ] using (sqrt_cast_bounds (B * N)).1
  have hHlog := 𝒬               hH0 hHsqrt
  rw [𝓲             (by positivity), 𝓶            hB0.ne' hN0.ne'] at hHlog
  have hPquarter : 1 ≤ logHeight N ^ (1 / 4 : ℝ) :=
    𝔶                (logHeight_ge_one hN) (by norm_num)
  have h4 := 𝓈                          (by norm_num : (0 : ℝ) < 4)
  refine ⟨hL2, by linarith only [logHeight_le_four_log hN hNlog, hLquarter], ?_⟩
  linarith only [hHlog, hLlog, hquarter, hPquarter, h4]

end JacobiAsymptotic

end

section

open Filter Finset Nat
open scoped Topology

namespace JacobiAsymptotic

theorem tendsto_nonaxis_nat :
    Tendsto (fun N : ℕ => nonaxisSum N / ((N : ℝ) * logHeight N)) atTop (𝓝 0) := by
  obtain ⟨C, K, hC, hK, hfinite⟩ := nonaxis_finite_bound
  let U := 49 * (1 + (𝒜        2)⁻¹)
  let A := 5 + 28 * K + U
  have hU : 0 ≤ U := by
    have := 𝓘            (by norm_num : (1 : ℝ) < 2)
    dsimp [U]
    positivity
  have hR := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
    tendsto_natCast_atTop_atTop).const_mul C
  have hQ := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    logHeight_tendsto).const_mul A
  have hzero :
      Tendsto (fun N : ℕ => C * (N : ℝ) ^ (-(1 / 8 : ℝ)) +
        A * logHeight N ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero, 𝓹                  ] using hR.add hQ
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [eventual_cutoff_parameters] with N hN
  obtain ⟨hN1, hNlog, hNlog4, hB2, hsmallB, hquarter⟩ := hN
  let B := cutoff N
  let P := logHeight N
  let Q := P ^ (1 / 4 : ℝ)
  let R := (N : ℝ) ^ (-(1 / 8 : ℝ))
  let L := N.sqrt / B
  let H := (B * N).sqrt
  have hB0 : (0 : ℝ) < B := by exact_mod_cast 𝒸                 (by omega : 1 < B)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast 𝒪                  (𝒶.mp                      hN1)
  have hP1 : 1 ≤ P := logHeight_ge_one hN1
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hNP : 0 < (N : ℝ) * P := mul_pos hN0 hP0
  have hQ1 : 1 ≤ Q := 𝔶                hP1 (by norm_num)
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ1
  have hR0 : 0 ≤ R := 𝓁                hN0.le _
  have hQ4 : Q ^ 4 = P := by
    dsimp [Q]
    rw [← 𝔇                , ← 𝓿             hP0.le]
    norm_num
  have hQP : Q ≤ P := by rw [← hQ4]; exact le_self_pow₀ hQ1 (by decide)
  have hQQP : Q ^ 2 ≤ P / Q := by
    apply (le_div_iff₀ hQ0).mpr
    rw [← pow_succ, ← hQ4]
    exact pow_le_pow_right₀ hQ1 (by decide)
  have hNPQ : (N : ℝ) ≤ ((N : ℝ) * P) / Q :=
    (le_div_iff₀ hQ0).mpr (mul_le_mul_of_nonneg_left hQP hN0.le)
  have hBbig : P ^ 16 ≤ (B : ℝ) := (cutoff_bounds hN1).1
  obtain ⟨hL, hLlog, hlwidth⟩ := band_geometry hN1 hB2 hNlog hNlog4 hsmallB hquarter
  change 2 ≤ L at hL
  change P / 16 ≤ 𝒜        (L : ℝ) at hLlog
  change 2 + 𝒜        (H : ℝ) - 𝒜        (L : ℝ) ≤ 7 * Q at hlwidth
  have hbase := hfinite N B hN1 hB2 hL
  have hBpow : (B : ℝ) ^ (5 / 4 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
    have hle : (B : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by
      apply (𝔧                   hB0 (𝔤                    hN0 _)).mp
      rw [𝕺             hN0]
      linarith only [hsmallB]
    have h := 𝔈                 hB0.le hle (by norm_num : (0 : ℝ) ≤ 5 / 4)
    rwa [← 𝓿             hN0.le, show (1 / 10 : ℝ) * (5 / 4 : ℝ) = 1 / 8 by norm_num] at h
  have hA₁ : C * (N : ℝ) ^ (3 / 4 : ℝ) * (B : ℝ) ^ (5 / 4 : ℝ) ≤
      (N : ℝ) * P * (C * R) := by
    have he : (N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) = (N : ℝ) * R := by
      rw [← 𝓱             hN0, show (3 / 4 : ℝ) + 1 / 8 = 1 + -(1 / 8 : ℝ) by norm_num,
        𝓱             hN0, 𝓾            ]
    calc
      _ ≤ C * (N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_left hBpow (by positivity)
      _ = (N : ℝ) * (C * R) := by rw [mul_assoc, he]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hN0.le hP1) (mul_nonneg hC hR0)
  have hHB0 : (0 : ℝ) ≤ harmonic B := by rw [← harmonic_Ioc]; positivity
  have hHN0 : (0 : ℝ) ≤ harmonic N := by rw [← harmonic_Ioc]; positivity
  have hHN : (harmonic N : ℝ) ≤ P := (harmonic_le_one_add_log N).trans
    (add_le_add_right (𝒬               hN0 (by linarith)) 1)
  have hA₂ : (N : ℝ) * (harmonic B : ℝ) ^ 2 ≤ 4 * (((N : ℝ) * P) / Q) := by
    have hBq : (harmonic B : ℝ) ≤ 2 * Q := (harmonic_le_one_add_log B).trans
      (by linarith only [hquarter, hQ1])
    calc
      _ ≤ (N : ℝ) * (2 * Q) ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hHB0 hBq _) hN0.le
      _ = (4 * (N : ℝ)) * Q ^ 2 := by ring
      _ ≤ (4 * (N : ℝ)) * (P / Q) := mul_le_mul_of_nonneg_left hQQP (by positivity)
      _ = _ := by ring
  have hA₃ : (↑(N / B : ℕ) : ℝ) * (harmonic N : ℝ) ^ 2 ≤ ((N : ℝ) * P) / Q := by
    have hBpow := (pow_le_pow_right₀ hP1 (show 2 ≤ 16 by decide)).trans hBbig
    have hdiv : (↑(N / B : ℕ) : ℝ) ≤ (N : ℝ) / B :=
      (le_div_iff₀ hB0).mpr (by exact_mod_cast 𝓃                   N B)
    have h := (div_le_one hB0).mpr hBpow
    calc
      _ ≤ ((N : ℝ) / B) * P ^ 2 :=
        mul_le_mul hdiv (pow_le_pow_left₀ hHN0 hHN _) (by positivity) (by positivity)
      _ = (N : ℝ) * (P ^ 2 / B) := by ring
      _ ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left h hN0.le
      _ ≤ _ := by simpa using hNPQ
  have hA₄ : (N : ℝ) * (1 + 𝒜        N) * (K / 𝒥         (𝒜        L) *
          (2 + 𝒜        H - 𝒜        L)) ≤ (28 * K) * (((N : ℝ) * P) / Q) := by
    have hLlog0 : 0 ≤ 𝒜        L := (by positivity : 0 ≤ P / 16).trans hLlog
    have hsqrt : Q ^ 2 / 4 ≤ 𝒥         (𝒜        L) := by
      apply (𝔅            (by positivity) hLlog0).mpr
      convert hLlog using 1
      rw [← hQ4]
      ring
    have hLH : L ≤ H := (𝓊               ..).trans
      (𝔑                (𝓆                      N (by omega)))
    have hwidth : 0 ≤ 2 + 𝒜        H - 𝒜        L := by
      have hLpos : (0 : ℝ) < L := by exact_mod_cast 𝒸                 (by omega : 1 < L)
      have hlog := 𝒬               hLpos (by exact_mod_cast hLH : (L : ℝ) ≤ H)
      linarith
    have hfactor : K / 𝒥         (𝒜        L) ≤ K / (Q ^ 2 / 4) :=
      div_le_div_of_nonneg_left hK.le (by positivity) hsqrt
    have hcoef : (N : ℝ) * (1 + 𝒜        N) ≤ (N : ℝ) * P := by
      refine mul_le_mul_of_nonneg_left ?_ hN0.le
      exact add_le_add_right (𝒬               hN0 (by linarith)) 1
    calc
      _ ≤ ((N : ℝ) * P) * (K / (Q ^ 2 / 4) * (7 * Q)) := by
        refine mul_le_mul hcoef (mul_le_mul hfactor hlwidth hwidth (by positivity))
          (by positivity) (by positivity)
      _ = _ := by field_simp [hQ0.ne']; ring
  have hA₅ : 7 * unequalBound N B ≤ U * (((N : ℝ) * P) / Q) := by
    have hsqrt : P ^ 4 ≤ 𝒥         B := by
      apply (𝔅            (by positivity) hB0.le).mpr
      rw [← pow_mul]
      exact (pow_le_pow_right₀ hP1 (show 4 * 2 ≤ 16 by decide)).trans hBbig
    have hh := div_le_div_of_nonneg_left (show 0 ≤ U * (N : ℝ) * P ^ 4 by positivity)
      (show 0 < P ^ 4 by positivity) hsqrt
    calc
      _ = U * (N : ℝ) * P ^ 4 / 𝒥         B := by dsimp only [U, P, unequalBound, logHeight]; ring
      _ ≤ U * (N : ℝ) * P ^ 4 / P ^ 4 := hh
      _ = U * (N : ℝ) := by field_simp [hP0.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hNPQ hU
  have hsum : |nonaxisSum N| ≤ ((N : ℝ) * P) * (C * R + A / Q) := by
    change |nonaxisSum N| ≤ C * (N : ℝ) ^ (3 / 4 : ℝ) * (B : ℝ) ^ (5 / 4 : ℝ) +
        (N : ℝ) * (harmonic B : ℝ) ^ 2 + (↑(N / B : ℕ) : ℝ) * (harmonic N : ℝ) ^ 2 +
        (N : ℝ) * (1 + 𝒜        N) * (K / 𝒥         (𝒜        L) *
          (2 + 𝒜        H - 𝒜        L)) + 7 * unequalBound N B at hbase
    have htotal := add_le_add (add_le_add (add_le_add (add_le_add hA₁ hA₂) hA₃) hA₄) hA₅
    exact (hbase.trans htotal).trans_eq (by dsimp only [A]; ring)
  rw [𝓇               , abs_div, abs_of_pos hNP]
  apply (div_le_iff₀ hNP).mpr
  rw [← show Q⁻¹ = logHeight N ^ (-(1 / 4 : ℝ)) by
    exact (𝓰             hP0.le _).symm, ← div_eq_mul_inv, mul_comm _ ((N : ℝ) * P)]
  exact hsum

theorem tendsto_nonaxis :
    Tendsto (fun X : ℝ => nonaxisSum ⌊X⌋₊ / (X * 𝒜        X)) atTop (𝓝 0) := by
  have h := tendsto_nonaxis_nat.comp (tendsto_nat_floor_atTop (α := ℝ))
  have hzero : Tendsto (fun X : ℝ => 4 *
      |nonaxisSum ⌊X⌋₊ / ((⌊X⌋₊ : ℝ) * logHeight ⌊X⌋₊)|) atTop (𝓝 0) := by
    simpa only [𝓹                  , 𝓇               , abs_zero, mul_zero] using
      (tendsto_norm.comp h).const_mul (4 : ℝ)
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [eventually_ge_atTop (𝓍        1),
    (tendsto_nat_floor_atTop (α := ℝ)).eventually_ge_atTop 1] with X hX hN
  let N := ⌊X⌋₊
  have hX0 : 0 < X := (𝓙            _).trans_le hX
  have hlog : 1 ≤ 𝒜        X := by simpa using 𝒬               (𝓙            (1 : ℝ)) hX
  have hlog0 : 0 < 𝒜        X := zero_lt_one.trans_le hlog
  have hn0 : (0 : ℝ) < N := by exact_mod_cast 𝒪                  (𝒶.mp                      hN)
  have hP0 : 0 < logHeight N := zero_lt_one.trans_le (logHeight_ge_one hN)
  have hnX : (N : ℝ) ≤ X := 𝓛            hX0.le
  have hl : logHeight N ≤ 4 * 𝒜        X := by
    have he := 𝒬               hn0 hnX
    have h2 := 𝓈                          (by norm_num : (0 : ℝ) < 2)
    rw [logHeight, 𝓶            (by norm_num) hn0.ne']
    norm_num at h2
    linarith only [he, h2, hlog]
  have hnp : (N : ℝ) * logHeight N / (X * 𝒜        X) ≤ 4 := by
    apply (div_le_iff₀ (mul_pos hX0 hlog0)).mpr
    have hh := mul_le_mul hnX hl hP0.le hX0.le
    linarith only [hh]
  have he : nonaxisSum N / (X * 𝒜        X) =
      (nonaxisSum N / ((N : ℝ) * logHeight N)) * ((N : ℝ) * logHeight N / (X * 𝒜        X)) := by
    field_simp [hn0.ne', hP0.ne']
  change ‖nonaxisSum N / (X * 𝒜        X)‖ ≤ _
  rw [𝓇               , he, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ (N : ℝ) * logHeight N / (X * 𝒜        X))]
  exact (mul_le_mul_of_nonneg_left hnp (abs_nonneg _)).trans_eq (by dsimp [N]; ring)

theorem full_asymptotic : type_of% @OMA.S_mo_337565.main :=
  asymptotic_of_nonaxis tendsto_nonaxis

end JacobiAsymptotic

end

theorem OMA.solution : type_of% @OMA.S_mo_337565.main := by
  exact JacobiAsymptotic.full_asymptotic
