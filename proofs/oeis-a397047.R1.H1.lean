import OMAReductions.R_oeis_a397047_R1
open ArithmeticFunction renaming vonMangoldt → 𝒞,log → 𝒵,vonMangoldt_nonneg → 𝓁,mul_apply → 𝓣,vonMangoldt_sum → 𝔀,moebius → 𝔊,zeta_mul_vonMangoldt → 𝕨,zeta_apply → 𝕩,zeta → 𝕪,vonMangoldt_le_log → 𝕫,vonMangoldt_apply_prime → 𝕬,natCoe_apply → 𝕭,ext → 𝕮,coe_zeta_mul_apply → 𝕯,coe_moebius_mul_coe_zeta → 𝕰,abs_moebius_le_one → 𝕱
open Complex renaming exp → 𝓀,norm_real → 𝓊,normSq_eq_norm_sq → 𝓠,norm_natCast → 𝓯,exp_add → 𝔃,ofReal_zero → 𝔍,re_sum → 𝔞,normSq_apply → 𝔯,exp_nat_mul → 𝔶,re_le_norm → 𝕁,ofReal_sum → 𝕂,norm_ofNat → 𝕃,real_smul → 𝕌,sq_norm → 𝕙,mul_re → 𝕢,sub_re → 𝖉,sub_im → 𝖊,re → 𝖋,one_re → 𝖌,one_im → 𝖍,ofReal_sub → 𝖎,ofReal_re → 𝖏,ofReal_mul → 𝖐,ofReal_add → 𝖑,norm_exp_ofReal_mul_I → 𝖒,norm_exp_I_mul_ofReal_sub_one → 𝖓,norm_eq_one_iff → 𝖔,norm_conj → 𝖕,natCast_re → 𝖖,natCast_im → 𝖗,mul_conj → 𝖘,ext → 𝖙,exp_re → 𝖚,exp_pi_mul_I → 𝖛,conj_re → 𝖜,conj_im → 𝖝,add_re → 𝖞,add_im → 𝖟
open Filter.Eventually renaming of_forall → 𝔉
open Finset renaming range → 𝒜,Icc → 𝒦,sum_congr → 𝒩,sum_le_sum → 𝒯,mul_sum → 𝒰,mem_range → 𝒱,mem_filter → 𝒲,mem_Icc → 𝒴,sum_nonneg → 𝒾,sum_range_succ → 𝓅,sum_mul → 𝓆,sum_comm → 𝓇,sum_le_sum_of_subset_of_nonneg → 𝓐,mem_sigma → 𝓗,sum_add_distrib → 𝓫,card_le_card_of_injOn → 𝓴,card_le_card → 𝓶,mem_product → 𝓺,univ → 𝓾,card_range → 𝓿,sum_range_add → 𝔈,mem_univ → 𝔗,sum_range_by_parts → 𝔣,product_eq_sprod → 𝔥,sum_sub_distrib → 𝔪,sum_range_sub → 𝔳,sum_erase_add → 𝔴,sum_eq_single → 𝔵,sum_eq_zero → 𝕆,subset_univ → 𝕊,sum_subset → 𝕕,sum_sigma → 𝕗,mem_union → 𝕘,card_map → 𝕡,mem_Ico → 𝕧,Ico → 𝕾,surjOn_of_injOn_of_card_le → Ā,sum_sigma' → ā,sum_range_succ' → Ă,sum_product → ă,sum_neg_distrib → Ą,sum_nbij → ą,sum_lt_sum_of_subset → Ć,sum_image_le_of_nonneg → ć,sum_filter → Ĉ,sum_div → ĉ,sum_const → Ċ,sum_boole → ċ,sum_bij' → Č,sum_Ico_eq_sum_range → č,single_le_sum → Ď,range_mono → ď,prod_mul_distrib → Đ,prod_le_prod → đ,prod_ite → Ē,mem_image → ē,filter_subset → Ĕ,filter_filter → ĕ,filter_congr → Ė,exists_superset_card_eq → ė,eq_univ_iff_forall → Ę,eq_empty_iff_forall_notMem → ę,card_univ → Ě,card_union_le → ě,card_sigma → Ĝ,card_product → ĝ,card → Ğ,abs_sum_le_sum_abs → ğ
open Fintype renaming sum_equiv → 𝓼
open Function renaming Periodic → 𝓧,comp_def → 𝖈
open Int renaming cast_natCast → 𝔜,cast_neg → 𝖁
open Nat renaming cast_nonneg → 𝒥,cast_ofNat → 𝒶,pos_of_ne_zero → 𝒻,mod_eq_of_lt → 𝒽,mul_div_cancel' → 𝓂,mem_divisorsAntidiagonal → 𝓈,pow_le_pow_right → 𝓉,gcd_dvd_right → 𝓋,mul_le_mul_left → 𝓌,mem_divisors → 𝓎,le_of_dvd → 𝓏,mul_comm → 𝓑,mod_lt → 𝓒,cast_pow → 𝓖,gcd_dvd_left → 𝓘,le_div_iff_mul_le → 𝓛,cast_sub → 𝓢,gcd_pos_of_pos_right → 𝓥,mod_add_div → 𝓦,mul_pos → 𝓩,gcd_pos_of_pos_left → 𝓪,cast_mul → 𝓬,add_comm → 𝓭,pos_of_dvd_of_pos → 𝓲,cast_zero → 𝓳,add_le_add_right → 𝓵,exists_eq_succ_of_ne_zero → 𝓷,div_le_self → 𝓸,le_succ → 𝔁,not_le_of_gt → 𝔄,gcd_mul_left → 𝔅,lt_succ_iff → 𝔇,pow_le_pow_left → 𝔐,sub_le → 𝔑,cast_add → 𝔓,not_lt_of_ge → 𝔚,div_eq_of_lt → 𝔛,mul_add → 𝔟,primesLE_eq_filter_range → 𝔢,coprime_div_gcd_div_gcd → 𝔤,add_mul_mod_self_left → 𝔩,prime_two → 𝔫,mod_modEq → 𝔬,add_assoc → 𝔭,le_mul_of_pos_right → 𝔲,one_le_iff_ne_zero → 𝔹,le_mul_of_pos_left → 𝔾,divisors_prime_pow → 𝕀,zero_le → 𝕍,mod_one → 𝕎,mul_le_mul_right → 𝕏,mul_dvd_mul_left → 𝕐,mul_div_mul_left → 𝕒,lt_floor_add_one → 𝕓,add_mul_div_left → 𝕔,sub_add_cancel → 𝕝,not_prime_zero → 𝕞,div_mul_cancel → 𝕟,add_sub_cancel → 𝕠,not_prime_one → 𝕥,add_sub_of_le → 𝕦,Prime → 𝕳,le_add_left → 𝕷,mul_le_mul → 𝕺,mul_div_le → 𝕻,mul_assoc → 𝕽,ne_of_gt → 𝕿,floor_le → 𝖀,mul_mod → 𝖃,mod_mod → 𝖄,div_pos → 𝖅,add_mod → 𝖆
open Nat.ModEq renaming add_left_cancel' → 𝔔,cancel_left_of_coprime → 𝖇
open Rat renaming cast_natCast → 𝔙,cast_sum → 𝔷,cast_inv → 𝔸
open Real renaming log → 𝒪,rpow_le_rpow_of_exponent_le → 𝒬,rpow_natCast → 𝒳,rpow_nonneg → 𝒷,rpow_add → 𝒸,norm_eq_abs → 𝒹,rpow_natCast_mul → 𝓍,log_nonneg → 𝓓,rpow_le_rpow → 𝓔,rpow_mul_natCast → 𝓚,sqrt → 𝓰,one_le_rpow → 𝓱,log_pos → 𝓹,log_le_sub_one_of_pos → 𝓽,rpow_sub → 𝔂,rpow_one → 𝔏,log_pow → 𝔒,sqrt_nonneg → 𝔖,pi_pos → 𝔘,rpow_mul → 𝔦,log_zero → 𝔧,log_natCast_nonneg → 𝔮,sq_sqrt → 𝔱,cos → 𝕄,sqrt_eq_rpow → 𝕜,one_lt_rpow → 𝕤,mul_le_sin → 𝕴,log_le_log → 𝕵,sin → 𝕶,rpow_neg → 𝕸,mul_rpow → 𝕹,lt_sqrt → 𝕼,sqrt_lt' → Ĩ,sin_pi_sub → ĩ,rpow_pos_of_pos → Ī,rpow_inv_rpow → ī,pi_lt_d2 → Ĭ,one_sub_sq_div_two_le_cos → ĭ,logb_pos → Į,logb_lt_iff_lt_rpow → į,logb_le_iff_le_rpow → İ,logb → ı,isLittleO_log_id_atTop → Ĳ,finsetProd_rpow → ĳ,div_rpow → Ĵ,continuous_const_rpow → ĵ
open Set renaming MapsTo → 𝕚,InjOn → 𝕲
open ZMod renaming stdAddChar → 𝒢,val_natCast_of_lt → 𝓃,natCast_zmod_val → 𝓙,dft → 𝓜,card → 𝓨,stdAddChar_apply → 𝓮,dft_apply → 𝓻,stdAddChar_coe → 𝔎,natCast_eq_natCast_iff' → 𝔡,natCast_eq_zero_iff → 𝔨,natCast_self → 𝕛,val_natCast → 𝕣,val_inv_mul → ġ,val_injective → Ģ,toCircle_apply → ģ,natCast_eq_natCast_iff → Ĥ,isPrimitive_stdAddChar → ĥ,invDFT_apply → Ħ,dft_dft → ħ


/-!
Decimal digit-sum parity over the primes.
The proof uses finite Fourier analysis, carry propagation, Vaughan's identity,
and the elementary Chebyshev estimates. All supporting proofs are included.
-/

/- Core -/

open Filter Finset
open scoped BigOperators Topology

namespace P259

def decimalSum (n : ℕ) : ℕ := (Nat.digits 10 n).sum

def paritySign (n : ℕ) : ℝ := (-1 : ℝ) ^ decimalSum n

def parityChar (n : ℕ) : ℂ := (-1 : ℂ) ^ decimalSum n

def truncatedChar (k n : ℕ) : ℂ := parityChar (n % 10 ^ k)

@[simp] theorem decimalSum_zero : decimalSum 0 = 0 := by
  simp [decimalSum]

theorem decimalSum_rec (n : ℕ) :
    decimalSum n = n % 10 + decimalSum (n / 10) := by
  by_cases h : n = 0
  · simp [h]
  · simp only [decimalSum, Nat.digits_eq_cons_digits_div (by decide : 1 < (10 : ℕ)) h,
      List.sum_cons]

theorem decimalSum_append_digit (n d : ℕ) (hd : d < 10) :
    decimalSum (d + 10 * n) = d + decimalSum n := by
  rw [decimalSum_rec]
  simp only [𝔩                        , 𝒽                hd,
    𝕔                    d n (by decide : 0 < (10 : ℕ)), 𝔛                hd, zero_add]

theorem decimalSum_split (k n : ℕ) :
    decimalSum n = decimalSum (n % 10 ^ k) + decimalSum (n / 10 ^ k) := by
  induction k generalizing n with
  | zero => simp only [pow_zero, 𝕎          , Nat.div_one, decimalSum_zero, zero_add]
  | succ k ih =>
    have hp : 0 < 10 ^ k := by positivity
    have hm : (n % (10 ^ (k + 1))) % 10 = n % 10 := by
      rw [pow_succ']
      exact Nat.mod_mul_right_mod n 10 (10 ^ k)
    have hd : n % (10 ^ (k + 1)) / 10 = (n / 10) % 10 ^ k := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    have hq : n / 10 ^ (k + 1) = (n / 10) / 10 ^ k := by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [decimalSum_rec n, decimalSum_rec (n % 10 ^ (k + 1)), hm, hd,
      hq, ih (n / 10)]
    omega

theorem decimalSum_append (k n m : ℕ) (hm : m < 10 ^ k) :
    decimalSum (m + 10 ^ k * n) = decimalSum m + decimalSum n := by
  rw [decimalSum_split k]
  simp only [𝔩                        , 𝒽                hm,
    𝕔                    m n (by positivity : 0 < 10 ^ k), 𝔛                hm, zero_add]

@[simp] theorem parityChar_zero : parityChar 0 = 1 := by
  simp [parityChar]

@[simp] theorem paritySign_zero : paritySign 0 = 1 := by
  simp [paritySign]

theorem parityChar_eq_coe_sign (n : ℕ) : parityChar n = (paritySign n : ℂ) := by
  simp [parityChar, paritySign]

theorem parityChar_append_digit (n d : ℕ) (hd : d < 10) :
    parityChar (d + 10 * n) = (-1 : ℂ) ^ d * parityChar n := by
  simp only [parityChar, decimalSum_append_digit n d hd, pow_add]

theorem parityChar_append (k n m : ℕ) (hm : m < 10 ^ k) :
    parityChar (m + 10 ^ k * n) = parityChar m * parityChar n := by
  simp only [parityChar, decimalSum_append k n m hm, pow_add]

theorem parityChar_split (k n : ℕ) :
    parityChar n = truncatedChar k n * parityChar (n / 10 ^ k) := by
  simp only [parityChar, truncatedChar, decimalSum_split k n, pow_add]

@[simp] theorem norm_parityChar (n : ℕ) : ‖parityChar n‖ = 1 := by
  simp [parityChar, norm_pow]

@[simp] theorem abs_paritySign (n : ℕ) : |paritySign n| = 1 := by
  simp [paritySign, abs_pow]

@[simp] theorem parityChar_mul_self (n : ℕ) : parityChar n * parityChar n = 1 := by
  rw [← pow_two, parityChar, ← pow_mul, 𝓑           , pow_mul]
  norm_num

@[simp] theorem parityChar_conj (n : ℕ) : starRingEnd ℂ (parityChar n) = parityChar n := by
  simp [parityChar]

theorem paritySign_eq_ite (n : ℕ) :
    paritySign n = if Even (decimalSum n) then 1 else -1 := by
  exact neg_one_pow_eq_ite

@[simp] theorem truncatedChar_zero (n : ℕ) : truncatedChar 0 n = 1 := by
  simp only [truncatedChar, pow_zero, 𝕎          , parityChar_zero]

@[simp] theorem norm_truncatedChar (k n : ℕ) : ‖truncatedChar k n‖ = 1 := by
  exact norm_parityChar _

/-- Higher digits cancel whenever no boundary of a decimal block is crossed. -/
theorem carry_cancellation (k a b : ℕ) (h : a / 10 ^ k = b / 10 ^ k) :
    parityChar a * parityChar b = truncatedChar k a * truncatedChar k b := by
  rw [parityChar_split k a, parityChar_split k b, h]
  calc
    truncatedChar k a * parityChar (b / 10 ^ k) *
        (truncatedChar k b * parityChar (b / 10 ^ k)) =
      (truncatedChar k a * truncatedChar k b) *
        (parityChar (b / 10 ^ k) * parityChar (b / 10 ^ k)) := by ring
    _ = _ := by rw [parityChar_mul_self, mul_one]

theorem quotient_add_of_no_carry (k a h : ℕ) (hh : a % 10 ^ k + h < 10 ^ k) :
    (a + h) / 10 ^ k = a / 10 ^ k := by
  have hlt : h < 10 ^ k := by omega
  have hm : a % 10 ^ k + h % 10 ^ k < 10 ^ k := by
    simpa only [𝒽                hlt] using hh
  rw [Nat.add_div_eq_of_add_mod_lt hm, 𝔛                hlt, add_zero]

theorem carry_cancellation_add (k a h : ℕ) (hh : a % 10 ^ k + h < 10 ^ k) :
    parityChar (a + h) * parityChar a =
      truncatedChar k (a + h) * truncatedChar k a := by
  exact carry_cancellation k (a + h) a (quotient_add_of_no_carry k a h hh)

theorem carry_cancellation_mul (k m n h : ℕ)
    (hh : (m * n) % 10 ^ k + m * h < 10 ^ k) :
    parityChar (m * (n + h)) * parityChar (m * n) =
      truncatedChar k (m * (n + h)) * truncatedChar k (m * n) := by
  simpa only [𝔟          ] using carry_cancellation_add k (m * n) (m * h) hh

def evenPrimeCount (n : ℕ) : ℕ :=
  ((range (n + 1)).filter (fun p => p.Prime ∧ Even (decimalSum p))).card

def signedPrimeSum (n : ℕ) : ℝ := ∑ p ∈ n.primesLE, paritySign p

theorem evenPrimeCount_eq (n : ℕ) :
    evenPrimeCount n = (n.primesLE.filter (fun p => Even (decimalSum p))).card := by
  simp only [evenPrimeCount, 𝔢                           , ĕ                   ]

theorem signedPrimeSum_eq (n : ℕ) :
    signedPrimeSum n = 2 * (evenPrimeCount n : ℝ) - n.primeCounting := by
  classical
  have h (p : ℕ) :
      paritySign p = 2 * (if Even (decimalSum p) then (1 : ℝ) else 0) - 1 := by
    rw [paritySign_eq_ite]
    split_ifs <;> norm_num
  simp only [signedPrimeSum, h, 𝔪                     , ← 𝒰             ]
  rw [ċ               , Ċ               , nsmul_eq_mul, mul_one,
    Nat.primesLE_card_eq_primeCounting, ← evenPrimeCount_eq]

theorem primeCounting_pos (n : ℕ) (hn : 2 ≤ n) : 0 < n.primeCounting := by
  have hz : n.primeCounting ≠ 0 := by
    intro h
    have := Nat.primeCounting_eq_zero_iff.mp h
    omega
  exact 𝒻                  hz

theorem density_identity (n : ℕ) (hn : 2 ≤ n) :
    (evenPrimeCount n : ℝ) / n.primeCounting =
      (1 + signedPrimeSum n / n.primeCounting) / 2 := by
  have hp : (n.primeCounting : ℝ) ≠ 0 := by
    exact_mod_cast (primeCounting_pos n hn).ne'
  rw [signedPrimeSum_eq]
  field_simp
  ring

/-- The exact final counting bridge.  Its hypothesis remains to be proved. -/
theorem density_of_signed_cancellation
    (h : Tendsto (fun n : ℕ => signedPrimeSum n / n.primeCounting) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (evenPrimeCount n : ℝ) / n.primeCounting)
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have h' : Tendsto (fun n : ℕ => (1 + signedPrimeSum n / n.primeCounting) / 2)
      atTop (𝓝 ((1 + 0) / 2 : ℝ)) :=
    (tendsto_const_nhds.add h).div_const (2 : ℝ)
  simp only [add_zero] at h'
  apply h'.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (density_identity n hn).symm

theorem sum_blocks {R : Type*} [AddCommMonoid R] (f : ℕ → R) (q m : ℕ) :
    (∑ n ∈ range (q * m), f n) =
      ∑ a ∈ range m, ∑ d ∈ range q, f (q * a + d) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, 𝔈                   , ih, 𝓅                    ]

def blockPolynomial (k : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ range (10 ^ k), parityChar n * z ^ n

theorem blockPolynomial_zero (z : ℂ) : blockPolynomial 0 z = 1 := by
  simp [blockPolynomial]

theorem blockPolynomial_succ (k : ℕ) (z : ℂ) :
    blockPolynomial (k + 1) z =
      (∑ d ∈ range 10, (-1 : ℂ) ^ d * z ^ d) * blockPolynomial k (z ^ 10) := by
  unfold blockPolynomial
  rw [pow_succ', sum_blocks]
  have h (a d : ℕ) (hd : d ∈ range 10) :
      parityChar (10 * a + d) * z ^ (10 * a + d) =
        ((-1 : ℂ) ^ d * z ^ d) * (parityChar a * (z ^ 10) ^ a) := by
    rw [𝓭            (10 * a) d, parityChar_append_digit a d (mem_range.mp hd),
      pow_add, pow_mul]
    ring
  simp_rw [𝒩                rfl (fun d hd => h _ d hd), ← 𝓆             ,
    ← 𝒰             ]

end P259


/- Spectral -/

open scoped BigOperators

namespace P259

/-- The signed one-digit polynomial for decimal digit-sum parity. -/
def digitMask (z : ℂ) : ℂ :=
  ∑ d ∈ 𝒜            10, (-1 : ℂ) ^ d * z ^ d

lemma continuous_digitMask : Continuous digitMask := by
  unfold digitMask
  fun_prop

lemma norm_digitMask_le_ten {z : ℂ} (hz : ‖z‖ = 1) :
    ‖digitMask z‖ ≤ 10 := by
  calc
    ‖digitMask z‖ ≤ ∑ d ∈ 𝒜            10, ‖(-1 : ℂ) ^ d * z ^ d‖ :=
      norm_sum_le _ _
    _ = 10 := by simp [norm_mul, norm_pow, hz]

lemma digitMask_first_two (z : ℂ) :
    digitMask z = (1 - z) +
      ∑ d ∈ 𝒜            8, (-1 : ℂ) ^ (2 + d) * z ^ (2 + d) := by
  unfold digitMask
  rw [show 10 = 2 + 8 by decide, 𝔈                   ]
  congr 1
  simp [𝓅                    , sub_eq_add_neg]

lemma norm_digitMask_le_first_two {z : ℂ} (hz : ‖z‖ = 1) :
    ‖digitMask z‖ ≤ ‖(1 : ℂ) - z‖ + 8 := by
  rw [digitMask_first_two]
  calc
    ‖(1 - z) + ∑ d ∈ 𝒜            8, (-1 : ℂ) ^ (2 + d) * z ^ (2 + d)‖
        ≤ ‖(1 : ℂ) - z‖ +
          ‖∑ d ∈ 𝒜            8, (-1 : ℂ) ^ (2 + d) * z ^ (2 + d)‖ :=
      norm_add_le _ _
    _ ≤ ‖(1 : ℂ) - z‖ +
          ∑ d ∈ 𝒜            8, ‖(-1 : ℂ) ^ (2 + d) * z ^ (2 + d)‖ := by
      exact add_le_add le_rfl
        (norm_sum_le (𝒜            8)
          (fun d => (-1 : ℂ) ^ (2 + d) * z ^ (2 + d)))
    _ = ‖(1 : ℂ) - z‖ + 8 := by simp [norm_mul, norm_pow, hz]

set_option maxHeartbeats 1000000 in
/-- Equality in the elementary ten-term bound forces the unique aligned phase. -/
lemma eq_neg_one_of_norm_digitMask_eq_ten {z : ℂ} (hz : ‖z‖ = 1)
    (hmask : ‖digitMask z‖ = 10) : z = -1 := by
  have hsplit := norm_digitMask_le_first_two hz
  have hpair : ‖(1 : ℂ) - z‖ ≤ 2 := by
    calc
      ‖(1 : ℂ) - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
      _ = 2 := by norm_num [hz]
  have hpair_eq : ‖(1 : ℂ) - z‖ = 2 := by
    linarith only [hsplit, hmask, hpair]
  have hn := 𝕙               z
  have hp := 𝕙               ((1 : ℂ) - z)
  rw [hz] at hn
  rw [hpair_eq] at hp
  simp only [𝔯                   , 𝖉             , 𝖌             ,
    𝖊             , 𝖍             ] at hn hp
  have hre : z.re = -1 := by nlinarith only [hn, hp]
  have him : z.im = 0 := by nlinarith only [hn, hre, sq_nonneg z.im]
  apply 𝖙          
  · simpa using hre
  · simpa using him

lemma digitMask_one : digitMask 1 = 0 := by
  norm_num [digitMask, 𝓅                    ]

set_option maxHeartbeats 1000000 in
/-- Two successive decimal positions cannot both attain their trivial maximum. -/
lemma norm_digitMask_pair_lt {z : ℂ} (hz : ‖z‖ = 1) :
    ‖digitMask z * digitMask (z ^ 10)‖ < 100 := by
  have hz10 : ‖z ^ 10‖ = 1 := by simp [norm_pow, hz]
  have ha := norm_digitMask_le_ten hz
  have hb := norm_digitMask_le_ten hz10
  by_contra h
  have hlo : 100 ≤ ‖digitMask z‖ * ‖digitMask (z ^ 10)‖ := by
    simpa only [norm_mul] using (le_of_not_gt h)
  have hupper : ‖digitMask z‖ * ‖digitMask (z ^ 10)‖ ≤ ‖digitMask z‖ * 10 :=
    mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  have heq : ‖digitMask z‖ = 10 := by nlinarith only [ha, hlo, hupper]
  have he := eq_neg_one_of_norm_digitMask_eq_ten hz heq
  subst z
  norm_num [digitMask_one] at hlo

/-- A uniform two-digit contraction. No numerical approximation is used. -/
lemma exists_digitMask_pair_bound :
    ∃ C : ℝ, 0 < C ∧ C < 100 ∧
      ∀ z : ℂ, ‖z‖ = 1 → ‖digitMask z * digitMask (z ^ 10)‖ ≤ C := by
  let f : ℂ → ℝ := fun z => ‖digitMask z * digitMask (z ^ 10)‖
  have hf : Continuous f := by
    exact (continuous_digitMask.mul
      (continuous_digitMask.comp (continuous_id.pow 10))).norm
  have hnonempty : (Metric.sphere (0 : ℂ) 1).Nonempty := by
    exact ⟨1, by simp⟩
  obtain ⟨z, hz, hmax⟩ :=
    (isCompact_sphere (0 : ℂ) (1 : ℝ)).exists_isMaxOn hnonempty hf.continuousOn
  have hz' : ‖z‖ = 1 := by simpa using hz
  have hlt : f z < 100 := norm_digitMask_pair_lt hz'
  have hnonneg : 0 ≤ f z := norm_nonneg _
  refine ⟨(f z + 100) / 2, by linarith, by linarith, ?_⟩
  intro w hw
  have hle : f w ≤ f z := (isMaxOn_iff.mp hmax) w (by simpa using hw)
  change f w ≤ (f z + 100) / 2
  linarith

set_option maxHeartbeats 1000000 in
/-- A slightly weaker contraction needs only a quadratic lower bound for cosine. -/
lemma sum_le_thirty_one_of_sum_sq (a : Fin 10 → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : ∑ i, a i ^ 2 = 100) (hi : ∃ i, (11 / 2 : ℝ) ≤ a i) :
    ∑ i, a i ≤ 31 := by
  obtain ⟨i, hi⟩ := hi
  let s : Finset (Fin 10) := 𝓾.erase           i
  have hc : s.card = 9 := by simp [s]
  have hsq : (∑ j ∈ s, a j ^ 2) + a i ^ 2 = 100 := by
    rw [← hs]
    exact 𝔴                    𝓾           (fun j => a j ^ 2) (𝔗               i)
  have hsum : (∑ j ∈ s, a j) + a i = ∑ j, a j :=
    𝔴                    𝓾           a (𝔗               i)
  have ht : 0 ≤ ∑ j ∈ s, a j := 𝒾                 (fun j _ => ha j)
  have hspos : 0 ≤ ∑ j ∈ s, a j ^ 2 :=
    𝒾                 (fun j _ => sq_nonneg (a j))
  have hai : a i ≤ 10 := by nlinarith only [hsq, hspos, ha i]
  have hcs := sq_sum_le_card_mul_sum_sq (s := s) (f := a)
  rw [hc] at hcs
  norm_num only [𝒶             ] at hcs
  have hmul : 0 ≤ (a i - 11 / 2) * (10 * a i - 7) :=
    mul_nonneg (sub_nonneg.mpr hi) (by linarith only [hi])
  have hbound : (∑ j ∈ s, a j) ^ 2 ≤ (31 - a i) ^ 2 := by
    nlinarith only [hcs, hsq, hmul]
  have hright : 0 ≤ 31 - a i := by linarith only [hai]
  have htail : ∑ j ∈ s, a j ≤ 31 - a i :=
    (sq_le_sq₀ ht hright).mp hbound
  linarith only [htail, hsum]

set_option maxHeartbeats 1000000 in
/-- A decimal Fourier sample within half a mesh width of the aligned phase is large.
This is the real part after multiplying the mask by its central unit phase. -/
lemma decimal_cosine_sum_lower {t : ℝ} (ht : |t| ≤ Real.pi / 10) :
    (11 / 2 : ℝ) ≤ ∑ d ∈ 𝒜            10, 𝕄        (((d : ℝ) - 9 / 2) * t) := by
  have hpi2 : Real.pi ^ 2 < 10 := by
    have h := (sq_lt_sq₀ 𝔘.le           (by norm_num : (0 : ℝ) ≤ 3.15)).2 Ĭ            
    norm_num at h
    linarith only [h]
  have ht2 := (sq_le_sq₀ (abs_nonneg t) (by positivity : 0 ≤ Real.pi / 10)).2 ht
  rw [sq_abs] at ht2
  have hquad :
      (∑ d ∈ 𝒜            10, (1 - ((((d : ℝ) - 9 / 2) * t) ^ 2) / 2)) =
        10 - (165 / 4 : ℝ) * t ^ 2 := by
    norm_num [𝓅                    ]
    ring
  calc
    (11 / 2 : ℝ) ≤ 10 - (165 / 4 : ℝ) * t ^ 2 := by nlinarith only [hpi2, ht2]
    _ = ∑ d ∈ 𝒜            10, (1 - ((((d : ℝ) - 9 / 2) * t) ^ 2) / 2) := hquad.symm
    _ ≤ ∑ d ∈ 𝒜            10, 𝕄        (((d : ℝ) - 9 / 2) * t) := by
      exact 𝒯                 (fun d _ => ĭ                             )

end P259


/- SpectralExtra -/

open scoped BigOperators

namespace P259


/-- Near the aligned phase, the signs in the decimal mask cancel. -/
lemma digitMask_neg_exp (t : ℝ) :
    digitMask (-𝓀           ((t : ℂ) * Complex.I)) =
      ∑ d ∈ 𝒜            10, 𝓀           ((d : ℂ) * (t : ℂ) * Complex.I) := by
  unfold digitMask
  apply 𝒩                rfl
  intro d hd
  rw [← mul_pow]
  simp only [neg_mul_neg, one_mul]
  rw [← 𝔶                  ]
  congr 1
  ring

/-- Centering the ten Fourier phases expresses the real part as ten cosines. -/
lemma centered_digitMask_re (t : ℝ) :
    (𝓀           (-(9 / 2 : ℂ) * (t : ℂ) * Complex.I) *
      digitMask (-𝓀           ((t : ℂ) * Complex.I))).re =
      ∑ d ∈ 𝒜            10, 𝕄        (((d : ℝ) - 9 / 2) * t) := by
  rw [digitMask_neg_exp, 𝒰             , 𝔞             ]
  apply 𝒩                rfl
  intro d hd
  rw [← 𝔃              ]
  have he : -(9 / 2 : ℂ) * (t : ℂ) * Complex.I +
      (d : ℂ) * (t : ℂ) * Complex.I =
      ((((d : ℝ) - 9 / 2) * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he, 𝖚             ]
  simp

/-- A Fourier sample within one half of a decimal mesh interval has norm at least 11/2.
The constants follow from the global quadratic lower bound for cosine. -/
lemma norm_digitMask_near_aligned {t : ℝ} (ht : |t| ≤ Real.pi / 10) :
    (11 / 2 : ℝ) ≤ ‖digitMask (-𝓀           ((t : ℂ) * Complex.I))‖ := by
  have hphase : ‖𝓀           (-(9 / 2 : ℂ) * (t : ℂ) * Complex.I)‖ = 1 := by
    have he : -(9 / 2 : ℂ) * (t : ℂ) * Complex.I =
        (((-9 / 2 : ℝ) * t : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [he, 𝖒                            ]
  calc
    (11 / 2 : ℝ) ≤ ∑ d ∈ 𝒜            10,
        𝕄        (((d : ℝ) - 9 / 2) * t) := decimal_cosine_sum_lower ht
    _ = (𝓀           (-(9 / 2 : ℂ) * (t : ℂ) * Complex.I) *
        digitMask (-𝓀           ((t : ℂ) * Complex.I))).re :=
      (centered_digitMask_re t).symm
    _ ≤ ‖𝓀           (-(9 / 2 : ℂ) * (t : ℂ) * Complex.I) *
        digitMask (-𝓀           ((t : ℂ) * Complex.I))‖ := 𝕁                  _
    _ = ‖digitMask (-𝓀           ((t : ℂ) * Complex.I))‖ := by
      rw [norm_mul, hphase, one_mul]

/-- The strict two-position contraction propagates through every even-length block. -/
lemma norm_blockPolynomial_even_le (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ z : ℂ, ‖z‖ = 1 → ‖digitMask z * digitMask (z ^ 10)‖ ≤ C)
    (k : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖blockPolynomial (2 * k) z‖ ≤ C ^ k := by
  induction k generalizing z with
  | zero => simp [blockPolynomial_zero]
  | succ k ih =>
    have hz' : ‖(z ^ 10) ^ 10‖ = 1 := by simp [norm_pow, hz]
    have hrec : blockPolynomial (2 * (k + 1)) z =
        (digitMask z * digitMask (z ^ 10)) *
          blockPolynomial (2 * k) ((z ^ 10) ^ 10) := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
        blockPolynomial_succ, blockPolynomial_succ]
      change digitMask z * (digitMask (z ^ 10) *
        blockPolynomial (2 * k) ((z ^ 10) ^ 10)) = _
      exact (mul_assoc _ _ _).symm
    calc
      ‖blockPolynomial (2 * (k + 1)) z‖ =
          ‖digitMask z * digitMask (z ^ 10)‖ *
            ‖blockPolynomial (2 * k) ((z ^ 10) ^ 10)‖ := by
        rw [hrec, norm_mul]
      _ ≤ C * C ^ k :=
        mul_le_mul (hC z hz) (ih _ hz') (norm_nonneg _) hC0
      _ = C ^ (k + 1) := (pow_succ' _ _).symm

/-- An odd-length block has just one unpaired decimal position. -/
lemma norm_blockPolynomial_odd_le (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ z : ℂ, ‖z‖ = 1 → ‖digitMask z * digitMask (z ^ 10)‖ ≤ C)
    (k : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖blockPolynomial (2 * k + 1) z‖ ≤ 10 * C ^ k := by
  have hz' : ‖z ^ 10‖ = 1 := by simp [norm_pow, hz]
  rw [blockPolynomial_succ]
  change ‖digitMask z * blockPolynomial (2 * k) (z ^ 10)‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul (norm_digitMask_le_ten hz)
    (norm_blockPolynomial_even_le C hC0 hC k (z ^ 10) hz')
    (norm_nonneg _) (by norm_num)

end P259


/- DFT -/

open scoped BigOperators ComplexConjugate

namespace P259

/-- The finite Fourier matrix is symmetric for the bilinear, unconjugated pairing. -/
lemma dft_bilinear_symmetry {N : ℕ} [NeZero N] (f g : ZMod N → ℂ) :
    (∑ k, 𝓜        f k * g k) = ∑ j, f j * 𝓜        g j := by
  simp only [𝓻             , smul_eq_mul, 𝓆             , 𝒰             ]
  rw [𝓇              ]
  apply 𝒩                rfl
  intro j hj
  apply 𝒩                rfl
  intro k hk
  rw [mul_comm k j]
  ring

/-- Conjugation reverses the sign of the Fourier variable. -/
lemma dft_conj {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (k : ZMod N) :
    𝓜        (fun j => conj (f j)) k = conj (𝓜        f (-k)) := by
  simp only [𝓻             , smul_eq_mul, map_sum, map_mul, mul_neg, neg_neg]
  apply 𝒩                rfl
  intro j hj
  rw [AddChar.map_neg_eq_conj]

/-- Parseval's identity in a form which avoids real-valued norms until the final step. -/
lemma dft_parseval_complex {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    (∑ k, 𝓜        f k * conj (𝓜        f k)) =
      (N : ℂ) * ∑ j, f j * conj (f j) := by
  rw [dft_bilinear_symmetry]
  simp_rw [dft_conj]
  rw [ħ           ]
  simp only [neg_neg, smul_eq_mul, map_mul, map_natCast]
  rw [𝒰             ]
  apply 𝒩                rfl
  intro j hj
  ring

/-- The unnormalized discrete Fourier transform multiplies squared L2 mass by its size. -/
lemma dft_parseval {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    (∑ k, ‖𝓜        f k‖ ^ 2) = (N : ℝ) * ∑ j, ‖f j‖ ^ 2 := by
  have h := dft_parseval_complex f
  simp only [𝖘               ] at h
  have hreal := congrArg 𝖋          h
  simpa only [𝔞             , 𝕢             , 𝖖                 ,
    𝖗                 , 𝖏                , zero_mul, sub_zero,
    𝓠                        ] using hreal

/-- In particular, a unit-modulus sequence has total unnormalized Fourier mass N squared. -/
lemma dft_parseval_of_norm_one {N : ℕ} [NeZero N] (f : ZMod N → ℂ)
    (hf : ∀ j, ‖f j‖ = 1) :
    (∑ k, ‖𝓜        f k‖ ^ 2) = (N : ℝ) ^ 2 := by
  rw [dft_parseval]
  simp [hf, 𝓨        , pow_two]

end P259


/- Fourier -/

open scoped BigOperators ComplexConjugate

namespace P259

lemma sum_zmod_val {R : Type*} [AddCommMonoid R] (N : ℕ) [NeZero N]
    (f : ℕ → R) : (∑ a : ZMod N, f a.val) = ∑ a ∈ 𝒜            N, f a := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ N => exact Fin.sum_univ_eq_sum_range f (N + 1)

lemma sum_zmod_cast {R : Type*} [AddCommMonoid R] (N : ℕ) [NeZero N]
    (f : ZMod N → R) : (∑ a : ZMod N, f a) = ∑ a ∈ 𝒜            N, f a := by
  simpa only [𝓙                    ] using sum_zmod_val N (fun a => f (a : ZMod N))

noncomputable def normalizedDFT {N : ℕ} [NeZero N]
    (f : ZMod N → ℂ) (a : ZMod N) : ℂ := (N : ℂ)⁻¹ * 𝓜        f a

lemma normalizedDFT_inversion {N : ℕ} [NeZero N]
    (f : ZMod N → ℂ) (n : ZMod N) :
    f n = ∑ a : ZMod N, normalizedDFT f a * 𝒢               (a * n) := by
  have h := congrFun (𝓜.symm_apply_apply        f) n
  rw [Ħ                ] at h
  rw [← h]
  simp only [smul_eq_mul, normalizedDFT, 𝒰             ]
  apply 𝒩                rfl
  intro a ha
  ring

lemma normalizedDFT_parseval {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    (∑ a : ZMod N, ‖normalizedDFT f a‖ ^ 2) =
      (N : ℝ)⁻¹ * ∑ n : ZMod N, ‖f n‖ ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp only [normalizedDFT, norm_mul, norm_inv, 𝓯                   , mul_pow,
    ← 𝒰             , dft_parseval]
  field_simp

lemma normalizedDFT_parseval_of_norm_one {N : ℕ} [NeZero N]
    (f : ZMod N → ℂ) (hf : ∀ n, ‖f n‖ = 1) :
    (∑ a : ZMod N, ‖normalizedDFT f a‖ ^ 2) = 1 := by
  rw [normalizedDFT_parseval]
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp [hf, 𝓨        , hN]

lemma norm_stdAddChar {N : ℕ} [NeZero N] (a : ZMod N) :
    ‖𝒢               a‖ = 1 := by
  rw [𝓮                    ]
  exact Circle.norm_coe _

lemma stdAddChar_nat_mul {N : ℕ} [NeZero N] (n : ℕ) (a : ZMod N) :
    𝒢               ((n : ZMod N) * a) = (𝒢               a) ^ n := by
  simpa only [nsmul_eq_mul] using (𝒢               (N := N)).map_nsmul_eq_pow n a

noncomputable def decimalRoot (k : ℕ) (a : ℤ) : ℂ :=
  𝒢               (-a : ZMod (10 ^ k))

noncomputable def decimalFourier (k : ℕ) (a : ℤ) : ℂ :=
  normalizedDFT (fun n : ZMod (10 ^ k) => parityChar n.val) (a : ZMod (10 ^ k))

@[simp] lemma norm_decimalRoot (k : ℕ) (a : ℤ) : ‖decimalRoot k a‖ = 1 :=
  norm_stdAddChar _

lemma decimalRoot_eq_exp (k : ℕ) (a : ℤ) :
    decimalRoot k a = 𝓀           (2 * Real.pi * Complex.I * (-a) / (10 : ℂ) ^ k) := by
  unfold decimalRoot
  rw [← 𝖁           , 𝔎                  ]
  push_cast
  rfl

lemma decimalRoot_succ_pow (k : ℕ) (a : ℤ) :
    decimalRoot (k + 1) a ^ 10 = decimalRoot k a := by
  rw [decimalRoot_eq_exp, decimalRoot_eq_exp, ← 𝔶                  ]
  congr 1
  rw [pow_succ]
  field_simp
  push_cast
  ring

lemma decimalFourier_eq_blockPolynomial (k : ℕ) (a : ℤ) :
    decimalFourier k a = ((10 : ℂ) ^ k)⁻¹ * blockPolynomial k (decimalRoot k a) := by
  unfold decimalFourier normalizedDFT
  rw [𝓻             , sum_zmod_cast (10 ^ k)]
  push_cast
  congr 1
  unfold blockPolynomial
  apply 𝒩                rfl
  intro n hn
  have hval : (n : ZMod (10 ^ k)).val = n :=
    𝓃                      (𝒱.mp                hn)
  simp only [smul_eq_mul, hval]
  rw [show -((n : ZMod (10 ^ k)) * a) = (n : ZMod (10 ^ k)) * (-a) by ring,
    stdAddChar_nat_mul]
  exact mul_comm _ _

lemma decimalFourier_succ (k : ℕ) (a : ℤ) :
    decimalFourier (k + 1) a =
      (digitMask (decimalRoot (k + 1) a) / 10) * decimalFourier k a := by
  rw [decimalFourier_eq_blockPolynomial, blockPolynomial_succ, decimalRoot_succ_pow,
    decimalFourier_eq_blockPolynomial]
  change ((10 : ℂ) ^ (k + 1))⁻¹ *
    (digitMask (decimalRoot (k + 1) a) * blockPolynomial k (decimalRoot k a)) = _
  rw [pow_succ]
  field_simp

@[simp] lemma decimalFourier_zero (a : ℤ) : decimalFourier 0 a = 1 := by
  rw [decimalFourier_eq_blockPolynomial, blockPolynomial_zero]
  norm_num

lemma decimalRoot_periodic (k : ℕ) (a t : ℤ) :
    decimalRoot k (a + t * (10 : ℤ) ^ k) = decimalRoot k a := by
  unfold decimalRoot
  congr 1
  have h : ((10 : ℤ) ^ k : ZMod (10 ^ k)) = 0 := by
    exact_mod_cast 𝕛                 (10 ^ k)
  push_cast
  push_cast at h
  rw [h]
  ring

lemma decimalFourier_periodic (k : ℕ) (a t : ℤ) :
    decimalFourier k (a + t * (10 : ℤ) ^ k) = decimalFourier k a := by
  simp only [decimalFourier_eq_blockPolynomial, decimalRoot_periodic]

lemma decimalFourier_mod (k : ℕ) (a : ℤ) :
    decimalFourier k (a % (10 : ℤ) ^ k) = decimalFourier k a := by
  have h := decimalFourier_periodic k (a % (10 : ℤ) ^ k) (a / (10 : ℤ) ^ k)
  rw [Int.emod_add_ediv_mul] at h
  exact h.symm

@[simp] lemma decimalFourier_at_zero (k : ℕ) : decimalFourier (k + 1) 0 = 0 := by
  rw [decimalFourier_succ]
  have h : decimalRoot (k + 1) 0 = 1 := by simp [decimalRoot]
  rw [h, digitMask_one]
  simp

lemma decimalFourier_parseval (k : ℕ) :
    (∑ a ∈ 𝒜            (10 ^ k), ‖decimalFourier k a‖ ^ 2) = 1 := by
  have h := normalizedDFT_parseval_of_norm_one
    (fun n : ZMod (10 ^ k) => parityChar n.val) (fun n => norm_parityChar n.val)
  rw [sum_zmod_cast] at h
  simpa only [decimalFourier, 𝔜               ] using h

lemma decimalFourier_inversion (k n : ℕ) :
    truncatedChar k n = ∑ a ∈ 𝒜            (10 ^ k),
      decimalFourier k a * 𝒢               ((a : ZMod (10 ^ k)) * (n : ZMod (10 ^ k))) := by
  have h := normalizedDFT_inversion (fun n : ZMod (10 ^ k) => parityChar n.val)
    (n : ZMod (10 ^ k))
  rw [sum_zmod_cast] at h
  simpa only [decimalFourier, 𝔜               , truncatedChar, 𝕣               ] using h

end P259


/- Sampling -/

open scoped BigOperators ComplexConjugate

namespace P259

/-- Sampling the decimal digit polynomial on a translated root grid. -/
noncomputable def digitSample (R : ℕ) [NeZero R] (z : ℂ) (k : ZMod R) : ℂ :=
  digitMask (z * 𝒢               (-k))

lemma stdAddChar_neg_nat_mul {R : ℕ} [NeZero R] (d : ℕ) (k : ZMod R) :
    𝒢               (-((d : ZMod R) * k)) = (𝒢               (-k)) ^ d := by
  rw [← AddChar.map_nsmul_eq_pow]
  congr 1
  simp [nsmul_eq_mul, mul_neg]

/-- The ten-point discrete transform is exactly the translated mask sample. -/
lemma dft_digitSample (z : ℂ) (k : ZMod 10) :
    𝓜        (fun j : ZMod 10 => (-1 : ℂ) ^ j.val * z ^ j.val) k =
      digitSample 10 z k := by
  rw [𝓻             ]
  simp only [smul_eq_mul]
  calc
    (∑ j : ZMod 10, 𝒢               (-(j * k)) *
        ((-1 : ℂ) ^ j.val * z ^ j.val)) =
      ∑ j : ZMod 10, (-1 : ℂ) ^ j.val *
        (z * 𝒢               (-k)) ^ j.val := by
      apply 𝒩                rfl
      intro j hj
      have hc := stdAddChar_neg_nat_mul j.val k
      rw [𝓙                    ] at hc
      rw [hc, mul_pow]
      ring
    _ = digitSample 10 z k := by
      exact sum_zmod_val 10
        (fun d => (-1 : ℂ) ^ d * (z * 𝒢               (-k)) ^ d)

lemma digitSample_parseval (z : ℂ) (hz : ‖z‖ = 1) :
    (∑ k : ZMod 10, ‖digitSample 10 z k‖ ^ 2) = 100 := by
  have h := dft_parseval_of_norm_one
    (fun j : ZMod 10 => (-1 : ℂ) ^ j.val * z ^ j.val)
    (by intro j; simp [norm_mul, norm_pow, hz])
  simp_rw [dft_digitSample] at h
  norm_num at h
  exact h

/-- Integer representatives let phase selection avoid a separate periodicity argument. -/
lemma digitSample_exp (θ : ℝ) (a : ℤ) :
    digitSample 10 (𝓀           ((θ : ℂ) * Complex.I)) (a : ZMod 10) =
      digitMask (𝓀           (((θ - Real.pi * a / 5 : ℝ) : ℂ) * Complex.I)) := by
  unfold digitSample
  rw [show -(a : ZMod 10) = ((-a : ℤ) : ZMod 10) by simp,
    𝔎                  , ← 𝔃              ]
  congr 2
  push_cast
  ring

lemma exists_digitSample_large (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ k : ZMod 10, (11 / 2 : ℝ) ≤ ‖digitSample 10 z k‖ := by
  obtain ⟨θ, rfl⟩ := (𝖔                       z).mp hz
  let x : ℝ := 5 * θ / Real.pi - 5
  let a : ℤ := round x
  let t : ℝ := (Real.pi / 5) * (x - a)
  have ht : |t| ≤ Real.pi / 10 := by
    calc
      |t| = (Real.pi / 5) * |x - a| := by
        dsimp [t]
        rw [abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 5)]
      _ ≤ (Real.pi / 5) * (1 / 2) :=
        mul_le_mul_of_nonneg_left (abs_sub_round x) (by positivity)
      _ = Real.pi / 10 := by ring
  have he : θ - Real.pi * (a : ℝ) / 5 = Real.pi + t := by
    dsimp [t, x]
    field_simp
    ring
  refine ⟨(a : ZMod 10), ?_⟩
  rw [digitSample_exp, he]
  have hexp : 𝓀           (((Real.pi + t : ℝ) : ℂ) * Complex.I) =
      -𝓀           ((t : ℂ) * Complex.I) := by
    push_cast
    rw [add_mul, 𝔃              , 𝖛                   ]
    ring
  rw [hexp]
  exact norm_digitMask_near_aligned ht

/-- A strict decimal L1 contraction, uniform over the continuous phase. -/
lemma sum_norm_digitSample_ten_le (z : ℂ) (hz : ‖z‖ = 1) :
    (∑ k : ZMod 10, ‖digitSample 10 z k‖) ≤ 31 := by
  obtain ⟨k, hk⟩ := exists_digitSample_large z hz
  exact sum_le_thirty_one_of_sum_sq
    (fun k : Fin 10 => ‖digitSample 10 z k‖) (fun k => norm_nonneg _)
    (digitSample_parseval z hz) ⟨k, hk⟩


/-- The ordinary finite geometric polynomial. -/
def geomMask (N : ℕ) (z : ℂ) : ℂ := ∑ d ∈ 𝒜            N, z ^ d

lemma digitMask_eq_geomMask (z : ℂ) : digitMask z = geomMask 10 (-z) := by
  unfold digitMask geomMask
  apply 𝒩                rfl
  intro d hd
  rw [← mul_pow]
  simp

lemma stdAddChar_pow_modulus {R : ℕ} [NeZero R] (k : ZMod R) :
    (𝒢               k) ^ R = 1 := by
  rw [← AddChar.map_nsmul_eq_pow]
  simp [nsmul_eq_mul]

lemma geomMask_eq_zero_or_eq_nat {R : ℕ} {w : ℂ} (hw : w ^ R = 1) :
    geomMask R w = 0 ∨ geomMask R w = R := by
  by_cases h : w = 1
  · right; simp [h, geomMask]
  · left
    have hg := geom_sum_mul w R
    rw [hw, sub_self] at hg
    exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr h)

lemma sum_norm_digitSample_ten_lt (z : ℂ) (hz : ‖z‖ = 1) :
    (∑ k : ZMod 10, ‖digitSample 10 z k‖) < 10 * 𝓰         10 := by
  have hs := sum_norm_digitSample_ten_le z hz
  have hr := 𝔱            (by norm_num : (0 : ℝ) ≤ 10)
  have hp := 𝔖                (10 : ℝ)
  nlinarith only [hs, hr, hp]


lemma neg_sample_pow_ten (z : ℂ) (k : ZMod 10) :
    (-(z * 𝒢               (-k))) ^ 10 = z ^ 10 := by
  rw [neg_pow, mul_pow, stdAddChar_pow_modulus]
  norm_num

lemma digitSample_ne_zero_of_pow_ne_one (z : ℂ) (hp : z ^ 10 ≠ 1)
    (k : ZMod 10) : digitSample 10 z k ≠ 0 := by
  intro h
  rw [digitSample, digitMask_eq_geomMask] at h
  have hg := geom_sum_mul (-(z * 𝒢               (-k))) 10
  change geomMask 10 (-(z * 𝒢               (-k))) *
    (-(z * 𝒢               (-k)) - 1) = _ at hg
  rw [h, zero_mul, neg_sample_pow_ten] at hg
  exact hp (sub_eq_zero.mp hg.symm)

lemma digitSample_sq_eq_ten_mul_of_pow_eq_one (z : ℂ) (hp : z ^ 10 = 1)
    (k : ZMod 10) : ‖digitSample 10 z k‖ ^ 2 = 10 * ‖digitSample 10 z k‖ := by
  rw [digitSample, digitMask_eq_geomMask]
  have hw : (-(z * 𝒢               (-k))) ^ 10 = 1 := by
    rw [neg_sample_pow_ten, hp]
  rcases geomMask_eq_zero_or_eq_nat hw with h | h <;> rw [h] <;> norm_num

/-- Every proper subset of at least two decimal samples has a strict L1 saving.
No description of that subset as an arithmetic progression is required. -/
lemma digitSample_subset_l1_lt {s : Finset (ZMod 10)}
    (hsmall : 2 ≤ s.card) (hproper : s.card < 10) (z : ℂ) (hz : ‖z‖ = 1) :
    (∑ k ∈ s, ‖digitSample 10 z k‖) < 10 * 𝓰         s.card := by
  have hnonneg : ∀ k : ZMod 10, (0 : ℝ) ≤ ‖digitSample 10 z k‖ ^ 2 :=
    fun k => sq_nonneg _
  have hmass : (∑ k ∈ s, ‖digitSample 10 z k‖ ^ 2) ≤ 100 := by
    rw [← digitSample_parseval z hz]
    exact 𝓐                                     (𝕊                  _)
      (by intro k hk hks; exact hnonneg k)
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast (by omega : 0 < s.card)
  have hsqrt : (1 : ℝ) < 𝓰         s.card := by
    apply (𝕼            (by norm_num)).2
    exact_mod_cast (by omega : 1 < s.card)
  by_cases hp : z ^ 10 = 1
  · simp_rw [digitSample_sq_eq_ten_mul_of_pow_eq_one z hp] at hmass
    rw [← 𝒰             ] at hmass
    linarith
  · have hout : ∃ k : ZMod 10, k ∉ s := by
      by_contra h
      push Not at h
      have hs : s = 𝓾           := Ę.mpr                         h
      simp [hs, 𝓨        ] at hproper
    obtain ⟨k, hk⟩ := hout
    have hmasslt : (∑ k ∈ s, ‖digitSample 10 z k‖ ^ 2) < 100 := by
      rw [← digitSample_parseval z hz]
      apply Ć                           (𝕊                  _) (𝔗               k) hk
      · exact sq_pos_of_pos (norm_pos_iff.mpr (digitSample_ne_zero_of_pow_ne_one z hp k))
      · intro j hj hjs; exact hnonneg j
    have hcs := sq_sum_le_card_mul_sum_sq (s := s)
      (f := fun k : ZMod 10 => ‖digitSample 10 z k‖)
    have hbound := lt_of_le_of_lt hcs (mul_lt_mul_of_pos_left hmasslt hcard)
    have hsqr : (10 * 𝓰         (s.card : ℝ)) ^ 2 = 100 * s.card := by
      rw [mul_pow, 𝔱            (𝒥               _)]
      ring
    apply (sq_lt_sq₀ (𝒾                 (by intro j hj; exact norm_nonneg _))
      (mul_nonneg (by norm_num) (𝔖                _))).mp
    rw [hsqr]
    nlinarith only [hbound]

lemma digitSample_subset_l1_lt_of_two_le {s : Finset (ZMod 10)}
    (hsmall : 2 ≤ s.card) (z : ℂ) (hz : ‖z‖ = 1) :
    (∑ k ∈ s, ‖digitSample 10 z k‖) < 10 * 𝓰         s.card := by
  by_cases hproper : s.card < 10
  · exact digitSample_subset_l1_lt hsmall hproper z hz
  · have hc : s.card = 10 := by
      have := s.card_le_univ
      rw [𝓨        ] at this
      omega
    have hs : s = 𝓾           := s.eq_univ_of_card (by simpa [𝓨        ] using hc)
    rw [hs]
    simpa only [Ě               , 𝓨        , 𝒶             ] using sum_norm_digitSample_ten_lt z hz

lemma exists_digitSample_subset_bound (s : Finset (ZMod 10)) (hs : 2 ≤ s.card) :
    ∃ C : ℝ, C < 10 * 𝓰         s.card ∧
      ∀ z : ℂ, ‖z‖ = 1 → (∑ k ∈ s, ‖digitSample 10 z k‖) ≤ C := by
  let f : ℂ → ℝ := fun z => ∑ k ∈ s, ‖digitSample 10 z k‖
  have hf : Continuous f := by
    unfold f digitSample
    exact continuous_finsetSum s (fun k hk =>
      (continuous_digitMask.comp (continuous_id.mul continuous_const)).norm)
  have hne : (Metric.sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  obtain ⟨z, hz, hmax⟩ :=
    (isCompact_sphere (0 : ℂ) (1 : ℝ)).exists_isMaxOn hne hf.continuousOn
  have hz' : ‖z‖ = 1 := by simpa using hz
  refine ⟨f z, digitSample_subset_l1_lt_of_two_le hs z hz', ?_⟩
  intro w hw
  exact (isMaxOn_iff.mp hmax) w (by simpa using hw)

/-- One exponent works for every decimal-grid subset of cardinality at least two.
This form is stronger than the three arithmetic sampling cases needed below. -/
lemma exists_digitSample_subset_exponent :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧
      ∀ s : Finset (ZMod 10), 2 ≤ s.card →
        ∀ z : ℂ, ‖z‖ = 1 →
          (∑ k ∈ s, ‖digitSample 10 z k‖) ≤ 10 * (s.card : ℝ) ^ η := by
  have hevent : ∀ᶠ η : ℝ in 𝓝 (1 / 2 : ℝ),
      ∀ s : Finset (ZMod 10), 2 ≤ s.card →
        ∀ z : ℂ, ‖z‖ = 1 →
          (∑ k ∈ s, ‖digitSample 10 z k‖) ≤ 10 * (s.card : ℝ) ^ η := by
    apply Filter.eventually_all.mpr
    intro s
    by_cases hs : 2 ≤ s.card
    · obtain ⟨C, hC, hbound⟩ := exists_digitSample_subset_bound s hs
      have hcard : (s.card : ℝ) ≠ 0 := by
        exact_mod_cast (by omega : s.card ≠ 0)
      have hcont : Continuous (fun x : ℝ => 10 * (s.card : ℝ) ^ x) :=
        continuous_const.mul (ĵ                          hcard)
      have ht : ∀ᶠ x : ℝ in 𝓝 (1 / 2 : ℝ), C < 10 * (s.card : ℝ) ^ x :=
        (hcont.tendsto (1 / 2 : ℝ)).eventually_const_lt (by
          simpa only [← 𝕜                ] using hC)
      filter_upwards [ht] with η hη
      intro hs z hz
      exact (hbound z hz).trans hη.le
    · exact 𝔉                           (fun η hs' => (hs hs').elim)
  obtain ⟨l, u, ⟨hl, hu⟩, hI⟩ := hevent.exists_Ioo_subset
  let m : ℝ := max 0 l
  have hm : m < 1 / 2 := max_lt (by norm_num) hl
  have hm0 : 0 ≤ m := le_max_left _ _
  have hml : l ≤ m := le_max_right _ _
  let η : ℝ := (m + 1 / 2) / 2
  have hη0 : 0 < η := by dsimp [η]; linarith
  have hηhalf : η < 1 / 2 := by dsimp [η]; linarith
  refine ⟨η, hη0, hηhalf, hI ?_⟩
  constructor <;> dsimp [η] <;> linarith


/-- Uniform contraction for an arbitrary collection of at most R decimal lifts. -/
lemma exists_digitSample_contraction :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧
      ∀ R : ℕ, 2 ≤ R → R ≤ 10 →
        ∀ s : Finset (ZMod 10), s.card ≤ R →
          ∀ z : ℂ, ‖z‖ = 1 →
            (∑ k ∈ s, ‖digitSample 10 z k‖) / 10 ≤ (R : ℝ) ^ η := by
  obtain ⟨η, hη0, hηhalf, hη⟩ := exists_digitSample_subset_exponent
  refine ⟨η, hη0, hηhalf, ?_⟩
  intro R hR hR10 s hs z hz
  obtain ⟨t, hst, ht⟩ := ė                              hs (by simpa [𝓨        ] using hR10)
  have htbound := hη t (by omega) z hz
  rw [ht] at htbound
  have hsum : (∑ k ∈ s, ‖digitSample 10 z k‖) ≤
      ∑ k ∈ t, ‖digitSample 10 z k‖ :=
    𝓐                                     hst (by intro k hk hks; exact norm_nonneg _)
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 10)).mpr
  nlinarith only [hsum, htbound]

end P259


/- FourierLift -/

open scoped BigOperators ComplexConjugate

namespace P259

lemma decimalRoot_lift (k : ℕ) (a j : ℤ) :
    decimalRoot (k + 1) (a + j * (10 : ℤ) ^ k) =
      decimalRoot (k + 1) a * 𝒢               (-(j : ZMod 10)) := by
  rw [decimalRoot_eq_exp, decimalRoot_eq_exp,
    show -(j : ZMod 10) = ((-j : ℤ) : ZMod 10) by simp,
    𝔎                  , ← 𝔃              ]
  congr 1
  push_cast
  rw [pow_succ]
  field_simp
  ring

lemma decimalFourier_lift (k : ℕ) (a j : ℤ) :
    decimalFourier (k + 1) (a + j * (10 : ℤ) ^ k) =
      (digitSample 10 (decimalRoot (k + 1) a) (j : ZMod 10) / 10) *
        decimalFourier k a := by
  rw [decimalFourier_succ, decimalRoot_lift, decimalFourier_periodic]
  rfl

lemma norm_decimalFourier_lift (k : ℕ) (a j : ℤ) :
    ‖decimalFourier (k + 1) (a + j * (10 : ℤ) ^ k)‖ =
      (‖digitSample 10 (decimalRoot (k + 1) a) (j : ZMod 10)‖ / 10) *
        ‖decimalFourier k a‖ := by
  rw [decimalFourier_lift, norm_mul, norm_div]
  norm_num

end P259


/- FourierSymmetry -/

open scoped BigOperators

namespace P259

lemma decimalFourier_neg (l : ℕ) (a : ℤ) :
    decimalFourier l (-a) = starRingEnd ℂ (decimalFourier l a) := by
  have hd : 𝓜        (fun j : ZMod (10 ^ l) => parityChar j.val)
        (-(a : ZMod (10 ^ l))) =
      starRingEnd ℂ (𝓜        (fun j : ZMod (10 ^ l) => parityChar j.val)
        (a : ZMod (10 ^ l))) := by
    simpa only [parityChar_conj, neg_neg] using
      dft_conj (fun j : ZMod (10 ^ l) => parityChar j.val) (-(a : ZMod (10 ^ l)))
  unfold decimalFourier normalizedDFT
  rw [𝖁           , hd, map_mul, map_inv₀, map_natCast]

lemma norm_decimalFourier_neg (l : ℕ) (a : ℤ) :
    ‖decimalFourier l (-a)‖ = ‖decimalFourier l a‖ := by
  rw [decimalFourier_neg, 𝖕                ]

end P259


/- Prefix -/

open scoped BigOperators

namespace P259

/-- A Fourier polynomial for an arbitrary initial segment of the decimal sequence. -/
def prefixPolynomial (n : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ 𝒜            n, parityChar j * z ^ j

@[simp] lemma prefixPolynomial_zero (z : ℂ) : prefixPolynomial 0 z = 0 := by
  simp [prefixPolynomial]

@[simp] lemma prefixPolynomial_one (z : ℂ) : prefixPolynomial 1 z = 1 := by
  simp [prefixPolynomial]

lemma prefixPolynomial_pow (L : ℕ) (z : ℂ) :
    prefixPolynomial (10 ^ L) z = blockPolynomial L z := rfl

lemma prefixPolynomial_translate (L a b : ℕ) (hb : b ≤ 10 ^ L) (z : ℂ) :
    (∑ j ∈ 𝒜            b, parityChar (10 ^ L * a + j) * z ^ (10 ^ L * a + j)) =
      (parityChar a * z ^ (10 ^ L * a)) * prefixPolynomial b z := by
  rw [prefixPolynomial, 𝒰             ]
  apply 𝒩                rfl
  intro j hj
  have hj' : j < 10 ^ L := (𝒱.mp                hj).trans_le hb
  rw [𝓭            (10 ^ L * a) j, parityChar_append L a j hj', pow_add]
  ring

lemma prefixPolynomial_decimal_split (L n : ℕ) (z : ℂ) :
    prefixPolynomial n z =
      (∑ a ∈ 𝒜            (n / 10 ^ L), parityChar a * z ^ (10 ^ L * a)) *
        blockPolynomial L z +
      (parityChar (n / 10 ^ L) * z ^ (10 ^ L * (n / 10 ^ L))) *
        prefixPolynomial (n % 10 ^ L) z := by
  have hp : 0 < 10 ^ L := by positivity
  have hn : n = 10 ^ L * (n / 10 ^ L) + n % 10 ^ L := (Nat.div_add_mod n (10 ^ L)).symm
  conv_lhs => rw [prefixPolynomial, hn]
  rw [𝔈                   , sum_blocks]
  have hf : (∑ a ∈ 𝒜            (n / 10 ^ L),
      ∑ j ∈ 𝒜            (10 ^ L),
        parityChar (10 ^ L * a + j) * z ^ (10 ^ L * a + j)) =
      (∑ a ∈ 𝒜            (n / 10 ^ L), parityChar a * z ^ (10 ^ L * a)) *
        blockPolynomial L z := by
    simp_rw [prefixPolynomial_translate L _ _ le_rfl z, prefixPolynomial_pow]
    rw [𝓆             ]
  rw [hf, prefixPolynomial_translate L _ _ (𝓒          n hp).le z]

/-- Digit decomposition loses only one factor proportional to the number of positions. -/
lemma norm_prefixPolynomial_le_blocks (L n : ℕ) (hn : n ≤ 10 ^ L)
    (z : ℂ) (hz : ‖z‖ = 1) (B : ℝ) (hB : 1 ≤ B)
    (hblocks : ∀ j ≤ L, ‖blockPolynomial j z‖ ≤ B) :
    ‖prefixPolynomial n z‖ ≤ 10 * (L + 1 : ℝ) * B := by
  induction L generalizing n with
  | zero =>
    have hn' : n = 0 ∨ n = 1 := by simp only [pow_zero] at hn; omega
    rcases hn' with rfl | rfl
    · simp only [prefixPolynomial_zero, norm_zero, 𝓳            , zero_add, mul_one]
      positivity
    · simp only [prefixPolynomial_one, norm_one, 𝓳            , zero_add, mul_one]
      linarith
  | succ L ih =>
    have hp : 0 < 10 ^ L := by positivity
    have ha : n / 10 ^ L ≤ 10 := by
      apply (Nat.div_le_iff_le_mul_add_pred hp).2
      rw [pow_succ] at hn
      omega
    have hh : ‖∑ a ∈ 𝒜            (n / 10 ^ L),
        parityChar a * z ^ (10 ^ L * a)‖ ≤ 10 := by
      calc
        _ ≤ ∑ a ∈ 𝒜            (n / 10 ^ L),
            ‖parityChar a * z ^ (10 ^ L * a)‖ := norm_sum_le _ _
        _ = (n / 10 ^ L : ℕ) := by simp [norm_pow, hz]
        _ ≤ (10 : ℝ) := by exact_mod_cast ha
    have ht := ih (n % 10 ^ L) (𝓒          n hp).le
      (fun j hj => hblocks j (hj.trans (𝔁           _)))
    have hphase : ‖parityChar (n / 10 ^ L) * z ^ (10 ^ L * (n / 10 ^ L))‖ = 1 := by
      simp [norm_pow, hz]
    rw [prefixPolynomial_decimal_split]
    calc
      _ ≤ ‖(∑ a ∈ 𝒜            (n / 10 ^ L),
          parityChar a * z ^ (10 ^ L * a)) * blockPolynomial L z‖ +
        ‖(parityChar (n / 10 ^ L) * z ^ (10 ^ L * (n / 10 ^ L))) *
          prefixPolynomial (n % 10 ^ L) z‖ := norm_add_le _ _
      _ ≤ 10 * B + 10 * (L + 1 : ℝ) * B := by
        rw [norm_mul, norm_mul, hphase, one_mul]
        exact add_le_add
          (mul_le_mul hh (hblocks L (𝔁           _)) (norm_nonneg _) (by norm_num)) ht
      _ = 10 * ((L + 1 : ℕ) + 1 : ℝ) * B := by push_cast; ring

/-- Replace the paired contraction by a single geometric base below ten. -/
lemma exists_blockPolynomial_base :
    ∃ r : ℝ, 1 < r ∧ r < 10 ∧
      ∀ (L : ℕ) (z : ℂ), ‖z‖ = 1 → ‖blockPolynomial L z‖ ≤ 10 * r ^ L := by
  obtain ⟨C, hC0, hC100, hC⟩ := exists_digitMask_pair_bound
  let A : ℝ := (C + 100) / 2
  have hA1 : 1 < A := by dsimp [A]; linarith
  have hA100 : A < 100 := by dsimp [A]; linarith
  have hCA : C ≤ A := by dsimp [A]; linarith
  let r : ℝ := 𝓰         A
  have hr1 : 1 < r := by
    dsimp [r]
    rw [𝕼            (by norm_num : (0 : ℝ) ≤ 1)]
    simpa using hA1
  have hr10 : r < 10 := by
    dsimp [r]
    rw [Ĩ             (by norm_num : (0 : ℝ) < 10)]
    norm_num only [show (10 : ℝ) ^ 2 = 100 by norm_num]
    exact hA100
  have hr2 : r ^ 2 = A := 𝔱            (by linarith : 0 ≤ A)
  have hpair (z : ℂ) (hz : ‖z‖ = 1) :
      ‖digitMask z * digitMask (z ^ 10)‖ ≤ A := (hC z hz).trans hCA
  refine ⟨r, hr1, hr10, ?_⟩
  intro L z hz
  have hmod : L % 2 = 0 ∨ L % 2 = 1 := by omega
  rcases hmod with he | ho
  · have hL : L = 2 * (L / 2) := by omega
    rw [hL]
    calc
      _ ≤ A ^ (L / 2) := norm_blockPolynomial_even_le A (by linarith) hpair _ z hz
      _ = r ^ (2 * (L / 2)) := by rw [pow_mul, hr2]
      _ ≤ 10 * r ^ (2 * (L / 2)) := by
        have hp : 0 ≤ r ^ (2 * (L / 2)) := pow_nonneg (by linarith) _
        linarith
  · have hL : L = 2 * (L / 2) + 1 := by omega
    rw [hL]
    calc
      _ ≤ 10 * A ^ (L / 2) := norm_blockPolynomial_odd_le A (by linarith) hpair _ z hz
      _ = 10 * r ^ (2 * (L / 2)) := by rw [pow_mul, hr2]
      _ ≤ 10 * r ^ (2 * (L / 2) + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact pow_le_pow_right₀ hr1.le (𝔁           _)

lemma prefixPolynomial_succ (n : ℕ) (z : ℂ) :
    prefixPolynomial (n + 1) z = prefixPolynomial n z + parityChar n * z ^ n := by
  exact 𝓅                     _ _

lemma norm_prefixPolynomial_le_blocks_succ (L n : ℕ) (hn : n ≤ 10 ^ L + 1)
    (z : ℂ) (hz : ‖z‖ = 1) (B : ℝ) (hB : 1 ≤ B)
    (hblocks : ∀ j ≤ L, ‖blockPolynomial j z‖ ≤ B) :
    ‖prefixPolynomial n z‖ ≤ 10 * (L + 1 : ℝ) * B := by
  by_cases h : n ≤ 10 ^ L
  · exact norm_prefixPolynomial_le_blocks L n h z hz B hB hblocks
  · have hn' : n = 10 ^ L + 1 := by omega
    rw [hn', prefixPolynomial_succ, prefixPolynomial_pow]
    calc
      _ ≤ ‖blockPolynomial L z‖ + ‖parityChar (10 ^ L) * z ^ (10 ^ L)‖ := norm_add_le _ _
      _ ≤ B + 1 := by
        simp only [norm_mul, norm_parityChar, one_mul, norm_pow, hz, one_pow]
        exact add_le_add (hblocks L le_rfl) le_rfl
      _ ≤ 10 * (L + 1 : ℝ) * B := by
        have hL : 0 ≤ (L : ℝ) := 𝒥               _
        nlinarith only [hB, hL]

/-- Uniformity in the unit complex phase is retained for every prefix in a decimal box. -/
lemma exists_prefixPolynomial_base :
    ∃ r : ℝ, 1 < r ∧ r < 10 ∧
      ∀ (L n : ℕ) (z : ℂ), n ≤ 10 ^ L + 1 → ‖z‖ = 1 →
        ‖prefixPolynomial n z‖ ≤ 100 * (L + 1 : ℝ) * r ^ L := by
  obtain ⟨r, hr1, hr10, hr⟩ := exists_blockPolynomial_base
  refine ⟨r, hr1, hr10, ?_⟩
  intro L n z hn hz
  have hpow : 1 ≤ r ^ L := one_le_pow₀ hr1.le
  have hblocks (j : ℕ) (hj : j ≤ L) : ‖blockPolynomial j z‖ ≤ 10 * r ^ L := by
    exact (hr j z hz).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1.le hj)
      (by norm_num))
  have h := norm_prefixPolynomial_le_blocks_succ L n hn z hz (10 * r ^ L) (by linarith) hblocks
  nlinarith only [h]

/-- Orthogonality of the finite character filter for an arbitrary positive modulus. -/
lemma stdAddChar_power_sum {m : ℕ} [NeZero m] (n : ℕ) :
    (∑ a : ZMod m, 𝒢               a ^ n) = if m ∣ n then (m : ℂ) else 0 := by
  simpa only [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm (n : ZMod m),
    𝔨                       , 𝓨        , Nat.cast_ite, 𝓳            ] using
    (AddChar.sum_mulShift (R' := ℂ) (n : ZMod m) (ĥ                           m))

lemma prefixPolynomial_character_filter {m : ℕ} [NeZero m] (N : ℕ) :
    (∑ a : ZMod m, prefixPolynomial N (𝒢               a)) =
      (m : ℂ) * ∑ n ∈ 𝒜            N, if m ∣ n then parityChar n else 0 := by
  simp only [prefixPolynomial]
  rw [𝓇              , 𝒰             ]
  apply 𝒩                rfl
  intro n hn
  rw [← 𝒰             , stdAddChar_power_sum]
  split_ifs <;> ring

/-- Selecting the multiples of m from a Fourier-uniform prefix loses no factor of m. -/
lemma norm_multiples_filter_le (m N : ℕ) (hm : 0 < m) (B : ℝ)
    (hB : ∀ z : ℂ, ‖z‖ = 1 → ‖prefixPolynomial N z‖ ≤ B) :
    ‖∑ n ∈ 𝒜            N, if m ∣ n then parityChar n else 0‖ ≤ B := by
  let : NeZero m := ⟨hm.ne'⟩
  have hs : ‖∑ a : ZMod m, prefixPolynomial N (𝒢               a)‖ ≤ (m : ℝ) * B := by
    calc
      _ ≤ ∑ a : ZMod m, ‖prefixPolynomial N (𝒢               a)‖ := norm_sum_le _ _
      _ ≤ ∑ _a : ZMod m, B := by
        apply 𝒯                
        intro a ha
        exact hB _ (by rw [𝓮                    ]; exact Circle.norm_coe _)
      _ = (m : ℝ) * B := by simp [𝓨        ]
  rw [prefixPolynomial_character_filter, norm_mul, 𝓯                   ] at hs
  exact (mul_le_mul_iff_right₀ (by exact_mod_cast hm : (0 : ℝ) < m)).mp hs

lemma multiples_filter_range (f : ℕ → ℂ) (m t : ℕ) (hm : 0 < m) :
    (∑ n ∈ 𝒜            (m * t), if m ∣ n then f n else 0) =
      ∑ n ∈ 𝒜            t, f (m * n) := by
  rw [sum_blocks]
  apply 𝒩                rfl
  intro a ha
  rw [𝔵                    0]
  · simp
  · intro d hd hd0
    have hnot : ¬ m ∣ m * a + d := by
      intro h
      have hmd : m ∣ d := (Nat.dvd_add_iff_left (Nat.dvd_mul_right m a)).mpr (by simpa only [𝓭           ] using h)
      have : m ≤ d := 𝓏             (𝒻                  hd0) hmd
      exact (not_le.mpr (𝒱.mp                hd)) this
    simp only [if_neg hnot]
  · intro h
    exact (h (𝒱.mpr                hm)).elim

/-- The full Type I input, uniform in the progression modulus and its endpoint. -/
lemma exists_progression_prefix_base :
    ∃ r : ℝ, 1 < r ∧ r < 10 ∧
      ∀ (L m t : ℕ), 0 < m → m * t ≤ 10 ^ L →
        ‖∑ n ∈ 𝒜            t, parityChar (m * n)‖ ≤
          100 * (L + 1 : ℝ) * r ^ L := by
  obtain ⟨r, hr1, hr10, hr⟩ := exists_prefixPolynomial_base
  refine ⟨r, hr1, hr10, ?_⟩
  intro L m t hm hmt
  rw [← multiples_filter_range parityChar m t hm]
  exact norm_multiples_filter_le m (m * t) hm _ (fun z hz => hr L _ z (hmt.trans (𝔁           _)) hz)

/-- Discrete Abel summation with an increasing nonnegative weight. -/
lemma norm_sum_monotone_smul_le (a : ℕ → ℂ) (w : ℕ → ℝ) (N : ℕ)
    (B : ℝ) (hB : 0 ≤ B) (hw : Monotone w) (hw0 : 0 ≤ w 0)
    (hprefix : ∀ t ≤ N, ‖∑ n ∈ 𝒜            t, a n‖ ≤ B) :
    ‖∑ n ∈ 𝒜            N, w n • a n‖ ≤ 2 * B * w N := by
  have hw_nonneg (t : ℕ) : 0 ≤ w t := hw0.trans (hw (𝕍           t))
  have hdelta (t : ℕ) : 0 ≤ w (t + 1) - w t := sub_nonneg.mpr (hw (𝔁           t))
  rw [𝔣                        ]
  have htail : ‖∑ i ∈ 𝒜            (N - 1),
      (w (i + 1) - w i) • ∑ n ∈ 𝒜            (i + 1), a n‖ ≤
        (w (N - 1) - w 0) * B := by
    calc
      _ ≤ ∑ i ∈ 𝒜            (N - 1),
          ‖(w (i + 1) - w i) • ∑ n ∈ 𝒜            (i + 1), a n‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ 𝒜            (N - 1), (w (i + 1) - w i) * B := by
        apply 𝒯                
        intro i hi
        rw [norm_smul, 𝒹               , abs_of_nonneg (hdelta i)]
        apply mul_le_mul_of_nonneg_left (hprefix (i + 1) (by
          have := 𝒱.mp                hi
          omega)) (hdelta i)
      _ = (w (N - 1) - w 0) * B := by
        rw [← 𝓆             , 𝔳                   ]
  calc
    _ ≤ ‖w (N - 1) • ∑ n ∈ 𝒜            N, a n‖ +
        ‖∑ i ∈ 𝒜            (N - 1),
          (w (i + 1) - w i) • ∑ n ∈ 𝒜            (i + 1), a n‖ := norm_sub_le _ _
    _ ≤ w (N - 1) * B + (w (N - 1) - w 0) * B := by
      rw [norm_smul, 𝒹               , abs_of_nonneg (hw_nonneg (N - 1))]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hprefix N le_rfl) (hw_nonneg (N - 1))) htail
    _ ≤ 2 * B * w N := by
      have hmono := hw (𝔑          N 1)
      nlinarith only [hmono, hB, hw0]

lemma monotone_log_nat : Monotone (fun n : ℕ => 𝒪        n) := by
  intro a b hab
  by_cases ha : a = 0
  · simpa only [ha, 𝓳            , 𝔧            ] using 𝔮                       b
  · exact 𝕵               (by exact_mod_cast 𝒻                  ha) (by exact_mod_cast hab)

/-- Increasing logarithmic weights cost at most twice the endpoint logarithm. -/
lemma norm_sum_log_mul_le (a : ℕ → ℂ) (N : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hprefix : ∀ t ≤ N, ‖∑ n ∈ 𝒜            t, a n‖ ≤ B) :
    ‖∑ n ∈ 𝒜            N, (𝒪        n : ℂ) * a n‖ ≤ 2 * B * 𝒪        N := by
  simpa only [𝕌                ] using
    norm_sum_monotone_smul_le a (fun n => 𝒪        n) N B hB
      monotone_log_nat (by simp) hprefix

/-- Both Type I estimates hold with one common geometric base. -/
lemma exists_typeI_base :
    ∃ r : ℝ, 1 < r ∧ r < 10 ∧
      ∀ (L m t : ℕ), 0 < m → m * t ≤ 10 ^ L →
        ‖∑ n ∈ 𝒜            t, parityChar (m * n)‖ ≤
          100 * (L + 1 : ℝ) * r ^ L ∧
        ‖∑ n ∈ 𝒜            t, (𝒪        n : ℂ) * parityChar (m * n)‖ ≤
          200 * (L + 1 : ℝ) * r ^ L * 𝒪        ((10 : ℝ) ^ L) := by
  obtain ⟨r, hr1, hr10, hr⟩ := exists_progression_prefix_base
  refine ⟨r, hr1, hr10, ?_⟩
  intro L m t hm hmt
  refine ⟨hr L m t hm hmt, ?_⟩
  have hB : 0 ≤ 100 * (L + 1 : ℝ) * r ^ L := by positivity
  have hprefix (s : ℕ) (hs : s ≤ t) :
      ‖∑ n ∈ 𝒜            s, parityChar (m * n)‖ ≤ 100 * (L + 1 : ℝ) * r ^ L :=
    hr L m s hm ((𝓌                   m hs).trans hmt)
  have ht : t ≤ 10 ^ L := (𝔾                      t hm).trans hmt
  have hlog : 𝒪        t ≤ 𝒪        ((10 : ℝ) ^ L) := by
    simpa only [𝓖           , 𝒶             ] using monotone_log_nat ht
  have h := norm_sum_log_mul_le (fun n => parityChar (m * n)) t _ hB hprefix
  calc
    _ ≤ 2 * (100 * (L + 1 : ℝ) * r ^ L) * 𝒪        t := h
    _ ≤ 2 * (100 * (L + 1 : ℝ) * r ^ L) * 𝒪        ((10 : ℝ) ^ L) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by ring

/-- A base below ten supplies a positive saving, uniformly under any later weakening. -/
lemma exists_decimal_saving {r : ℝ} (hr1 : 1 < r) (hr10 : r < 10) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ < 1 / 100 ∧
      ∀ c ≤ c₀, ∀ L : ℕ, r ^ L ≤ (10 : ℝ) ^ ((1 - c) * L) := by
  let a : ℝ := ı         10 r
  have ha0 : 0 < a := Į             (by norm_num) hr1
  have ha1 : a < 1 := by
    apply (į                        (by norm_num : (1 : ℝ) < 10)
      (by linarith : 0 < r)).2
    simpa only [𝔏            ] using hr10
  let c₀ : ℝ := min ((1 - a) / 2) (1 / 200)
  have hcpos : 0 < c₀ := lt_min (by linarith) (by norm_num)
  have hchalf : c₀ ≤ (1 - a) / 2 := min_le_left _ _
  have hcsmall : c₀ ≤ 1 / 200 := min_le_right _ _
  refine ⟨c₀, hcpos, by linarith, ?_⟩
  intro c hc L
  have hle : r ≤ (10 : ℝ) ^ (1 - c) := by
    apply (İ                        (by norm_num : (1 : ℝ) < 10)
      (by linarith : 0 < r)).1
    change a ≤ 1 - c
    linarith
  calc
    r ^ L ≤ ((10 : ℝ) ^ (1 - c)) ^ L :=
      pow_le_pow_left₀ (by linarith) hle L
    _ = (10 : ℝ) ^ ((1 - c) * L) :=
      (𝓚                     (by norm_num) (1 - c) L).symm

lemma exists_blockPolynomial_saving :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ < 1 / 100 ∧
      ∀ c ≤ c₀, ∀ (L : ℕ) (z : ℂ), ‖z‖ = 1 →
        ‖blockPolynomial L z‖ ≤ 10 * (10 : ℝ) ^ ((1 - c) * L) := by
  obtain ⟨r, hr1, hr10, hr⟩ := exists_blockPolynomial_base
  obtain ⟨c₀, hcpos, hcsmall, hc⟩ := exists_decimal_saving hr1 hr10
  refine ⟨c₀, hcpos, hcsmall, ?_⟩
  intro c hcc L z hz
  exact (hr L z hz).trans (mul_le_mul_of_nonneg_left (hc c hcc L) (by norm_num))

/-- The Type I bounds in the power-saving notation used by the Type II argument. -/
lemma exists_typeI_saving :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ < 1 / 100 ∧
      ∀ c ≤ c₀, ∀ (L m t : ℕ), 0 < m → m * t ≤ 10 ^ L →
        ‖∑ n ∈ 𝒜            t, parityChar (m * n)‖ ≤
          100 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L) ∧
        ‖∑ n ∈ 𝒜            t, (𝒪        n : ℂ) * parityChar (m * n)‖ ≤
          200 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L) *
            𝒪        ((10 : ℝ) ^ L) := by
  obtain ⟨r, hr1, hr10, hr⟩ := exists_typeI_base
  obtain ⟨c₀, hcpos, hcsmall, hc⟩ := exists_decimal_saving hr1 hr10
  refine ⟨c₀, hcpos, hcsmall, ?_⟩
  intro c hcc L m t hm hmt
  obtain ⟨hplain, hlog⟩ := hr L m t hm hmt
  constructor
  · exact hplain.trans (mul_le_mul_of_nonneg_left (hc c hcc L) (by positivity))
  · apply hlog.trans
    apply mul_le_mul_of_nonneg_right _ (𝓓               (one_le_pow₀ (by norm_num)))
    exact mul_le_mul_of_nonneg_left (hc c hcc L) (by positivity)

/-- Decreasing weights have total variation exactly equal to their initial value. -/
lemma norm_sum_antitone_smul_le (a : ℕ → ℂ) (w : ℕ → ℝ) (N : ℕ)
    (B : ℝ) (_hB : 0 ≤ B) (hw : Antitone w) (hw0 : ∀ n, 0 ≤ w n)
    (hprefix : ∀ t ≤ N, ‖∑ n ∈ 𝒜            t, a n‖ ≤ B) :
    ‖∑ n ∈ 𝒜            N, w n • a n‖ ≤ B * w 0 := by
  have hdelta (t : ℕ) : w (t + 1) - w t ≤ 0 := sub_nonpos.mpr (hw (𝔁           t))
  rw [𝔣                        ]
  have htail : ‖∑ i ∈ 𝒜            (N - 1),
      (w (i + 1) - w i) • ∑ n ∈ 𝒜            (i + 1), a n‖ ≤
        (w 0 - w (N - 1)) * B := by
    calc
      _ ≤ ∑ i ∈ 𝒜            (N - 1),
          ‖(w (i + 1) - w i) • ∑ n ∈ 𝒜            (i + 1), a n‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ 𝒜            (N - 1), -(w (i + 1) - w i) * B := by
        apply 𝒯                
        intro i hi
        rw [norm_smul, 𝒹               , abs_of_nonpos (hdelta i)]
        apply mul_le_mul_of_nonneg_left (hprefix (i + 1) (by
          have := 𝒱.mp                hi
          omega)) (neg_nonneg.mpr (hdelta i))
      _ = (w 0 - w (N - 1)) * B := by
        rw [← 𝓆             , Ą                     , 𝔳                   ]
        ring
  calc
    _ ≤ ‖w (N - 1) • ∑ n ∈ 𝒜            N, a n‖ +
        ‖∑ i ∈ 𝒜            (N - 1),
          (w (i + 1) - w i) • ∑ n ∈ 𝒜            (i + 1), a n‖ := norm_sub_le _ _
    _ ≤ w (N - 1) * B + (w 0 - w (N - 1)) * B := by
      rw [norm_smul, 𝒹               , abs_of_nonneg (hw0 (N - 1))]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hprefix N le_rfl) (hw0 (N - 1))) htail
    _ = B * w 0 := by ring

/-- Uniform bounds on all log-weighted prefixes remove the logarithm at constant cost. -/
lemma norm_sum_le_of_log_weighted (a : ℕ → ℂ) (N : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hprefix : ∀ t ≤ N,
      ‖∑ n ∈ 𝒜            t, (𝒪        (n + 2 : ℕ) : ℂ) * a (n + 2)‖ ≤ B) :
    ‖∑ n ∈ 𝒜            N, a (n + 2)‖ ≤ B / 𝒪        2 := by
  have hlog (n : ℕ) : 0 < 𝒪        (n + 2 : ℕ) := by
    apply 𝓹           
    exact_mod_cast (by omega : 1 < n + 2)
  have hmono : Antitone (fun n : ℕ => 1 / 𝒪        (n + 2 : ℕ)) := by
    intro a b hab
    exact one_div_le_one_div_of_le (hlog a) (monotone_log_nat (𝓵                    hab 2))
  have heq (n : ℕ) :
      (1 / 𝒪        (n + 2 : ℕ)) •
        ((𝒪        (n + 2 : ℕ) : ℂ) * a (n + 2)) = a (n + 2) := by
    rw [𝕌                ]
    push_cast
    rw [← mul_assoc, one_div_mul_cancel (by exact_mod_cast (hlog n).ne')]
    simp only [one_mul]
  have h := norm_sum_antitone_smul_le
    (fun n => (𝒪        (n + 2 : ℕ) : ℂ) * a (n + 2))
    (fun n : ℕ => 1 / 𝒪        (n + 2 : ℕ)) N B hB hmono
    (fun n => le_of_lt (one_div_pos.mpr (hlog n))) hprefix
  simp only [heq, Nat.zero_add, 𝒶             ] at h
  simpa only [div_eq_mul_inv, one_mul] using h

lemma multiples_filter_range_succ (f : ℕ → ℂ) (m t : ℕ) (hm : 0 < m) :
    (∑ n ∈ 𝒜            (m * t + 1), if m ∣ n then f n else 0) =
      ∑ n ∈ 𝒜            (t + 1), f (m * n) := by
  rw [𝓅                    , multiples_filter_range f m t hm, 𝓅                    ]
  simp only [dvd_mul_right, if_true]

/-- Exact inclusive progression endpoints require no extra decimal scale. -/
lemma exists_progression_inclusive_base :
    ∃ r : ℝ, 1 < r ∧ r < 10 ∧
      ∀ (L m t : ℕ), 0 < m → m * t ≤ 10 ^ L →
        ‖∑ n ∈ 𝒜            (t + 1), parityChar (m * n)‖ ≤
          100 * (L + 1 : ℝ) * r ^ L := by
  obtain ⟨r, hr1, hr10, hr⟩ := exists_prefixPolynomial_base
  refine ⟨r, hr1, hr10, ?_⟩
  intro L m t hm hmt
  rw [← multiples_filter_range_succ parityChar m t hm]
  exact norm_multiples_filter_le m (m * t + 1) hm _
    (fun z hz => hr L _ z (𝓵                    hmt 1) hz)

end P259


/- Kernel -/

open Finset
open scoped BigOperators

namespace P259

/-- Integer distance to the zero residue. -/
def cyclicDist (Q t : ℕ) : ℕ := min (t % Q) (Q - t % Q)

@[simp] lemma cyclicDist_mod (Q t : ℕ) : cyclicDist Q (t % Q) = cyclicDist Q t := by
  simp [cyclicDist]

lemma two_mul_cyclicDist_le (Q t : ℕ) : 2 * cyclicDist Q t ≤ Q := by
  unfold cyclicDist
  have ha := min_le_left (t % Q) (Q - t % Q)
  have hb := min_le_right (t % Q) (Q - t % Q)
  by_cases hQ : Q = 0
  · simp [hQ]
  · have hm := 𝓒          t (𝒻                  hQ)
    omega

lemma cyclicDist_eq_zero_iff {Q : ℕ} (hQ : 0 < Q) (t : ℕ) :
    cyclicDist Q t = 0 ↔ t % Q = 0 := by
  have hm := 𝓒          t hQ
  unfold cyclicDist
  omega

@[simp] lemma cyclicDist_zero (Q : ℕ) : cyclicDist Q 0 = 0 := by simp [cyclicDist]

lemma cyclicDist_small {Q t : ℕ} (ht : 2 * t ≤ Q) : cyclicDist Q t = t := by
  by_cases hQ : Q = 0
  · have : t = 0 := by omega
    simp [hQ, this]
  · have htQ : t < Q := by omega
    rw [cyclicDist, 𝒽                htQ, min_eq_left (by omega)]

lemma cyclicDist_mul (g Q t : ℕ) :
    cyclicDist (g * Q) (g * t) = g * cyclicDist Q t := by
  simp only [cyclicDist, Nat.mul_mod_mul_left, ← Nat.mul_sub_left_distrib, ← mul_min]

lemma cyclicDist_nested {d Q : ℕ} (hdQ : d ≤ Q) (t : ℕ) :
    cyclicDist Q (cyclicDist d t) = cyclicDist d t :=
  cyclicDist_small ((two_mul_cyclicDist_le d t).trans hdQ)

/-- Capped reciprocal-distance majorant, retaining the singular frequency. -/
noncomputable def cyclicKernel (M : ℝ) (Q t : ℕ) : ℝ :=
  if cyclicDist Q t = 0 then M else min M ((Q : ℝ) / cyclicDist Q t)

lemma cyclicKernel_nonneg {M : ℝ} (hM : 0 ≤ M) (Q t : ℕ) :
    0 ≤ cyclicKernel M Q t := by
  unfold cyclicKernel
  split_ifs
  · exact hM
  · exact le_min hM (by positivity)

lemma cyclicKernel_le_cap (M : ℝ) (Q t : ℕ) : cyclicKernel M Q t ≤ M := by
  unfold cyclicKernel
  split_ifs
  · rfl
  · exact min_le_left _ _

lemma cyclicKernel_le_div {M : ℝ} {Q t : ℕ} (ht : cyclicDist Q t ≠ 0) :
    cyclicKernel M Q t ≤ (Q : ℝ) / cyclicDist Q t := by
  rw [cyclicKernel, if_neg ht]
  exact min_le_right _ _

@[simp] lemma cyclicKernel_zero (M : ℝ) (Q : ℕ) : cyclicKernel M Q 0 = M := by
  simp [cyclicKernel]

@[simp] lemma cyclicKernel_mod (M : ℝ) (Q t : ℕ) :
    cyclicKernel M Q (t % Q) = cyclicKernel M Q t := by
  simp [cyclicKernel]

lemma cyclicKernel_antitone_dist {M : ℝ} (_hM : 0 ≤ M) {Q a b : ℕ}
    (h : cyclicDist Q a ≤ cyclicDist Q b) :
    cyclicKernel M Q b ≤ cyclicKernel M Q a := by
  by_cases ha : cyclicDist Q a = 0
  · simpa only [cyclicKernel, ha, if_pos] using cyclicKernel_le_cap M Q b
  · have hb : cyclicDist Q b ≠ 0 := by omega
    simp only [cyclicKernel, if_neg ha, if_neg hb]
    exact min_le_min_left M (div_le_div_of_nonneg_left (by positivity)
      (by exact_mod_cast 𝒻                  ha) (by exact_mod_cast h))

lemma cyclicKernel_scale {g : ℕ} (hg : 0 < g) (M : ℝ) (Q t : ℕ) :
    cyclicKernel M (g * Q) (g * t) = cyclicKernel M Q t := by
  rw [cyclicKernel, cyclicDist_mul, cyclicKernel]
  have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  by_cases ht : cyclicDist Q t = 0
  · simp [ht]
  · have hgt : g * cyclicDist Q t ≠ 0 := mul_ne_zero hg.ne' ht
    rw [if_neg hgt, if_neg ht]
    push_cast
    rw [mul_div_mul_left _ _ hg0]

lemma cyclicKernel_rescale {d Q : ℕ} (hd : 0 < d) (hdQ : d ≤ Q)
    (M : ℝ) (t : ℕ) :
    cyclicKernel M Q (cyclicDist d t) =
      (Q : ℝ) / d * cyclicKernel (M * d / Q) d t := by
  have hQ : 0 < Q := hd.trans_le hdQ
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hQ0 : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hq : 0 ≤ (Q : ℝ) / d := by positivity
  simp only [cyclicKernel, cyclicDist_nested hdQ]
  split_ifs with ht
  · field_simp
  · rw [mul_min_of_nonneg _ _ hq]
    congr 1 <;> field_simp

lemma norm_geom_sum_le_length {z : ℂ} (hz : ‖z‖ ≤ 1) (L : ℕ) :
    ‖∑ j ∈ range L, z ^ j‖ ≤ L := by
  calc
    _ ≤ ∑ j ∈ range L, ‖z ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ range L, (1 : ℝ) := by
      apply sum_le_sum
      intro j hj
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hz
    _ = _ := by simp

lemma norm_geom_sum_mul_le_two {z : ℂ} (hz : ‖z‖ ≤ 1) (L : ℕ) :
    ‖∑ j ∈ range L, z ^ j‖ * ‖z - 1‖ ≤ 2 := by
  rw [← norm_mul, geom_sum_mul]
  calc
    ‖z ^ L - 1‖ ≤ ‖z ^ L‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ 2 := by
      rw [norm_pow, norm_one]
      have := pow_le_one₀ (norm_nonneg z) hz (n := L)
      linarith

lemma sin_pi_mul_lower {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    2 * min x (1 - x) ≤ 𝕶        (Real.pi * x) := by
  by_cases hh : x ≤ 1 / 2
  · rw [min_eq_left (by linarith)]
    have h := 𝕴               (x := Real.pi * x) (by positivity)
      (by nlinarith [𝔘          ])
    have he : 2 / Real.pi * (Real.pi * x) = 2 * x := by
      field_simp
    rwa [he] at h
  · rw [min_eq_right (by linarith)]
    have h := 𝕴               (x := Real.pi * (1 - x))
      (mul_nonneg 𝔘.le           (sub_nonneg.mpr hx1))
      (by nlinarith [𝔘          ])
    have he : 2 / Real.pi * (Real.pi * (1 - x)) = 2 * (1 - x) := by
      field_simp
    rw [he, show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring,
      ĩ              ] at h
    exact h

lemma chord_lower_on_unit_interval {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    4 * min x (1 - x) ≤
      ‖𝓀           (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) - 1‖ := by
  rw [𝖓                                    ]
  have he : 2 * Real.pi * x / 2 = Real.pi * x := by ring
  rw [he, 𝒹               , abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h := sin_pi_mul_lower hx hx1
  have hs : 𝕶        (Real.pi * x) ≤ |𝕶        (Real.pi * x)| := le_abs_self _
  linarith

lemma stdAddChar_norm {Q : ℕ} [NeZero Q] (a : ZMod Q) :
    ‖𝒢               a‖ = 1 := by
  rw [𝓮                    ]
  exact Circle.norm_coe _

lemma stdAddChar_separation {Q : ℕ} [NeZero Q] (t : ℕ) :
    4 * (cyclicDist Q t : ℝ) / Q ≤
      ‖𝒢               (t : ZMod Q) - 1‖ := by
  have hQ : 0 < Q := NeZero.pos Q
  have hQr : 0 < (Q : ℝ) := by exact_mod_cast hQ
  let r := t % Q
  have hr : r < Q := 𝓒          t hQ
  have hrr : (r : ℝ) < Q := by exact_mod_cast hr
  have h := chord_lower_on_unit_interval
    (x := (r : ℝ) / Q) (by positivity) ((div_le_one hQr).2 hrr.le)
  have hcast : (1 : ℝ) - (r : ℝ) / Q = ((Q - r : ℕ) : ℝ) / Q := by
    rw [𝓢            hr.le]
    field_simp
  rw [hcast, min_div_div_right hQr.le, ← Nat.cast_min] at h
  have hc : 𝒢               (t : ZMod Q) =
      𝓀           (Complex.I * ((2 * Real.pi * ((r : ℝ) / Q) : ℝ) : ℂ)) := by
    rw [𝓮                    , ģ                  ]
    simp only [𝕣               ]
    push_cast
    congr 1
    ring
  rw [hc]
  convert h using 1; simp only [cyclicDist, r]; ring

lemma norm_stdAddChar_geom_sum_le {Q : ℕ} [NeZero Q] (t L : ℕ) :
    ‖∑ j ∈ range L, (𝒢               (t : ZMod Q)) ^ j‖ ≤
      cyclicKernel L Q t := by
  have hz := stdAddChar_norm (t : ZMod Q)
  by_cases ht : cyclicDist Q t = 0
  · rw [cyclicKernel, if_pos ht]
    exact norm_geom_sum_le_length hz.le L
  · rw [cyclicKernel, if_neg ht]
    refine le_min (norm_geom_sum_le_length hz.le L) ?_
    have hQ : 0 < (Q : ℝ) := by exact_mod_cast NeZero.pos Q
    have hd : 0 < (cyclicDist Q t : ℝ) := by exact_mod_cast 𝒻                  ht
    have hsep := stdAddChar_separation (Q := Q) t
    have hsum := norm_geom_sum_mul_le_two hz.le L
    have hmul := mul_le_mul_of_nonneg_left hsep
      (norm_nonneg (∑ j ∈ range L, (𝒢               (t : ZMod Q)) ^ j))
    apply (le_div_iff₀ hd).2
    have hprod :
        ‖∑ j ∈ range L, (𝒢               (t : ZMod Q)) ^ j‖ *
          (4 * (cyclicDist Q t : ℝ) / Q) ≤ 2 := hmul.trans hsum
    have hprod' := (div_le_iff₀ hQ).1 (show
        (‖∑ j ∈ range L, (𝒢               (t : ZMod Q)) ^ j‖ *
          (4 * (cyclicDist Q t : ℝ))) / Q ≤ 2 by
      simpa only [mul_div_assoc] using hprod)
    nlinarith

lemma norm_stdAddChar_interval_le {Q : ℕ} [NeZero Q] (t a L : ℕ) :
    ‖∑ j ∈ range L, 𝒢               (((a + j) * t : ℕ) : ZMod Q)‖ ≤
      cyclicKernel L Q t := by
  have he : (∑ j ∈ range L, 𝒢               (((a + j) * t : ℕ) : ZMod Q)) =
      𝒢               ((a * t : ℕ) : ZMod Q) *
        ∑ j ∈ range L, (𝒢               (t : ZMod Q)) ^ j := by
    rw [𝒰             ]
    apply 𝒩                rfl
    intro j hj
    rw [Nat.add_mul, 𝔓           , AddChar.map_add_eq_mul]
    congr 1
    simpa only [nsmul_eq_mul, 𝓬           ] using
      (𝒢               (N := Q)).map_nsmul_eq_pow j (t : ZMod Q)
  rw [he, norm_mul, stdAddChar_norm, one_mul]
  exact norm_stdAddChar_geom_sum_le t L

lemma grid_residue_lt {g T r j : ℕ} (hr : r < g) (hj : j < T) :
    r + g * j < g * T := by
  calc
    r + g * j < g * (j + 1) := by nlinarith
    _ ≤ g * T := 𝓌                   g (by omega)

lemma grid_distance_lower {g T r j : ℕ} (hr : r < g) (hj : j < T) :
    cyclicDist g r ≤ cyclicDist (g * T) (r + g * j) := by
  have hlt := grid_residue_lt hr hj
  rw [cyclicDist, 𝒽                hr, cyclicDist, 𝒽                hlt]
  have hmul : g * j + g ≤ g * T := by
    simpa only [𝔟          , Nat.mul_one] using 𝓌                   g (by omega : j + 1 ≤ T)
  have ha := min_le_left r (g - r)
  have hb := min_le_right r (g - r)
  apply le_min <;> omega

lemma grid_distance_interior {g T r j : ℕ} (hr : r < g) (hj : j < T) :
    g * min j (T - 1 - j) ≤ cyclicDist (g * T) (r + g * j) := by
  have hlt := grid_residue_lt hr hj
  rw [cyclicDist, 𝒽                hlt, mul_min]
  apply le_min
  · exact (min_le_left _ _).trans (𝕷               _ _)
  · have hm : g * (T - 1 - j) + g * j + g = g * T := by
      calc
        _ = g * ((T - 1 - j) + j + 1) := by ring
        _ = g * T := by congr 1; omega
    have hmin := min_le_right (g * j) (g * (T - 1 - j))
    omega

noncomputable def endpointEnvelope (S A : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then S else A / j

lemma endpointEnvelope_nonneg {S A : ℝ} (hS : 0 ≤ S) (hA : 0 ≤ A) (j : ℕ) :
    0 ≤ endpointEnvelope S A j := by
  unfold endpointEnvelope
  split_ifs
  · exact hS
  · positivity

lemma kernel_grid_point_bound {M : ℝ} (hM : 0 ≤ M) {g T r j : ℕ}
    (hr : r < g) (hj : j < T) :
    cyclicKernel M (g * T) (r + g * j) ≤
      endpointEnvelope (cyclicKernel M (g * T) (cyclicDist g r)) T j +
      endpointEnvelope (cyclicKernel M (g * T) (cyclicDist g r)) T (T - 1 - j) := by
  have hg : 0 < g := by omega
  have hT : 0 < T := by omega
  have hgT : g ≤ g * T := by nlinarith
  have hd := grid_distance_lower hr hj
  rw [← cyclicDist_nested hgT r] at hd
  have hsing := cyclicKernel_antitone_dist hM hd
  have hS := cyclicKernel_nonneg hM (g * T) (cyclicDist g r)
  by_cases hj0 : j = 0
  · simpa only [endpointEnvelope, if_pos hj0] using
      hsing.trans (le_add_of_nonneg_right (endpointEnvelope_nonneg hS (by positivity) _))
  by_cases hjend : T - 1 - j = 0
  · simpa only [endpointEnvelope, if_pos hjend] using
      hsing.trans (le_add_of_nonneg_left (endpointEnvelope_nonneg hS (by positivity) _))
  have hdpos : 0 < g * min j (T - 1 - j) := by
    exact mul_pos hg (lt_min (𝒻                  hj0) (𝒻                  hjend))
  have hdi := grid_distance_interior hr hj
  have hdne : cyclicDist (g * T) (r + g * j) ≠ 0 := by omega
  have hdreal : (0 : ℝ) < g * min j (T - 1 - j) := by exact_mod_cast hdpos
  have hbound := (cyclicKernel_le_div (M := M) hdne).trans
    (div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (g * T : ℕ))
      hdreal (by exact_mod_cast hdi))
  simp only [endpointEnvelope, if_neg hj0, if_neg hjend]
  have hge : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have hquot : ((g * T : ℕ) : ℝ) / ((g : ℝ) * (min j (T - 1 - j) : ℕ)) =
      (T : ℝ) / (min j (T - 1 - j) : ℕ) := by
    push_cast
    rw [mul_div_mul_left _ _ hge]
  rw [hquot] at hbound
  rcases le_total j (T - 1 - j) with h | h
  · rw [min_eq_left h] at hbound
    exact hbound.trans (le_add_of_nonneg_right (by positivity))
  · rw [min_eq_right h] at hbound
    exact hbound.trans (le_add_of_nonneg_left (by positivity))

lemma sum_endpointEnvelope {S A : ℝ} (hA : 0 ≤ A) {T : ℕ} (hT : 0 < T) :
    (∑ j ∈ range T, endpointEnvelope S A j) ≤ S + A * (harmonic T : ℝ) := by
  obtain ⟨u, rfl⟩ := 𝓷                             hT.ne'
  rw [sum_range_succ']
  simp only [endpointEnvelope, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
    if_false, if_true]
  have he : (∑ j ∈ range u, A / ((j + 1 : ℕ) : ℝ)) = A * (harmonic u : ℝ) := by
    simp only [harmonic, 𝔷           , 𝔸           , 𝔙               , div_eq_mul_inv,
      𝒰             ]
  rw [he]
  have hH : (harmonic u : ℝ) ≤ harmonic (u + 1) := by
    rw [harmonic_succ]
    push_cast
    exact le_add_of_nonneg_right (by positivity)
  have hu : u.succ = u + 1 := rfl
  rw [hu]
  nlinarith

lemma cyclicKernel_grid_bound {M : ℝ} (hM : 0 ≤ M) {g T r : ℕ}
    (hr : r < g) (hT : 0 < T) :
    (∑ j ∈ range T, cyclicKernel M (g * T) (r + g * j)) ≤
      2 * cyclicKernel M (g * T) (cyclicDist g r) + 2 * T * (harmonic T : ℝ) := by
  have hp := 𝒯                 (s := range T)
    (fun j hj => kernel_grid_point_bound hM hr (mem_range.mp hj))
  rw [sum_add_distrib, sum_range_reflect] at hp
  have hs := sum_endpointEnvelope
    (S := cyclicKernel M (g * T) (cyclicDist g r)) (by positivity : (0 : ℝ) ≤ T) hT
  nlinarith

lemma cyclicKernel_eq_of_modEq {M : ℝ} {Q a b : ℕ} (h : a ≡ b [MOD Q]) :
    cyclicKernel M Q a = cyclicKernel M Q b := by
  unfold cyclicKernel cyclicDist
  rw [h]

lemma sum_range_affine_mod {R : Type*} [AddCommMonoid R] {T A : ℕ}
    (hT : 0 < T) (hA : A.Coprime T) (b : ℕ) (f : ℕ → R) :
    (∑ i ∈ range T, f ((b + A * i) % T)) = ∑ i ∈ range T, f i := by
  let φ : ℕ → ℕ := fun i => (b + A * i) % T
  have hmap : 𝕚          φ (range T) (range T) := by
    intro i hi
    exact mem_range.mpr (𝓒          _ hT)
  have hinj : 𝕲         φ (range T) := by
    intro i hi j hj hij
    have hm : b + A * i ≡ b + A * j [MOD T] := hij
    have hc := 𝔔                          b hm
    have he := 𝖇                                hA.symm hc
    exact he.eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  exact ą               φ (fun i hi => hmap hi) hinj
    (Ā                                 φ hmap hinj le_rfl) (by intro i hi; rfl)

lemma cyclicKernel_grid_reindex {M : ℝ} {g T A : ℕ}
    (_hg : 0 < g) (hT : 0 < T) (hA : A.Coprime T) (b : ℕ) :
    (∑ i ∈ range T, cyclicKernel M (g * T) (b + (g * A) * i)) =
      ∑ j ∈ range T, cyclicKernel M (g * T) (b % g + g * j) := by
  calc
    _ = ∑ i ∈ range T,
        cyclicKernel M (g * T) (b % g + g * ((b / g + A * i) % T)) := by
      apply 𝒩                rfl
      intro i hi
      have he : b + (g * A) * i = b % g + g * (b / g + A * i) := by
        have hb := 𝓦               b g
        nlinarith
      rw [he]
      apply cyclicKernel_eq_of_modEq
      exact ((𝔬             (b / g + A * i) T).mul_left' g).symm.add_left (b % g)
    _ = _ := sum_range_affine_mod hT hA (b / g)
      (fun j => cyclicKernel M (g * T) (b % g + g * j))

lemma cyclicKernel_coprime_progression_bound {M : ℝ} (hM : 0 ≤ M) {g T A : ℕ}
    (hg : 0 < g) (hT : 0 < T) (hA : A.Coprime T) (b : ℕ) :
    (∑ i ∈ range T, cyclicKernel M (g * T) (b + (g * A) * i)) ≤
      2 * cyclicKernel M (g * T) (cyclicDist g b) + 2 * T * (harmonic T : ℝ) := by
  rw [cyclicKernel_grid_reindex hg hT hA b]
  simpa only [cyclicDist_mod] using
    cyclicKernel_grid_bound hM (𝓒          b hg) hT

lemma cyclicKernel_progression_bound {M : ℝ} (hM : 0 ≤ M) {Q : ℕ}
    (hQ : 0 < Q) (A b : ℕ) :
    (∑ i ∈ range (Q / A.gcd Q), cyclicKernel M Q (b + A * i)) ≤
      2 * cyclicKernel M Q (cyclicDist (A.gcd Q) b) +
        2 * ((Q / A.gcd Q : ℕ) : ℝ) * (harmonic (Q / A.gcd Q) : ℝ) := by
  have hg : 0 < A.gcd Q := 𝓥                        A hQ
  have hAQ : A.gcd Q ∣ Q := 𝓋                 A Q
  have hAA : A.gcd Q ∣ A := 𝓘                A Q
  have hT : 0 < Q / A.gcd Q := 𝖅           (𝓏             hQ hAQ) hg
  have hc : (A / A.gcd Q).Coprime (Q / A.gcd Q) := 𝔤                           hg
  have h := cyclicKernel_coprime_progression_bound hM hg hT hc b
  simpa only [𝓂                   hAQ, 𝓂                   hAA] using h

lemma sum_periodic_range_mul (f : ℕ → ℝ) {T : ℕ} (hf : 𝓧                 f T)
    (k : ℕ) : (∑ i ∈ range (k * T), f i) = (k : ℝ) * ∑ i ∈ range T, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, sum_range_add, ih]
    have he : (∑ i ∈ range T, f (k * T + i)) = ∑ i ∈ range T, f i := by
      apply sum_congr rfl
      intro i hi
      simpa [𝓭           ] using hf.nat_mul k i
    rw [he]
    push_cast
    ring

lemma periodic_nonneg_prefix_bound (f : ℕ → ℝ) {T : ℕ} (hT : 0 < T)
    (hf : 𝓧                 f T) (hpos : ∀ i, 0 ≤ f i) (N : ℕ) :
    (∑ i ∈ range N, f i) ≤ ((N / T : ℕ) + 1 : ℝ) * ∑ i ∈ range T, f i := by
  have hN : N ≤ (N / T + 1) * T := by
    have hm := 𝓒          N hT
    have he := 𝓦               N T
    nlinarith
  calc
    _ ≤ ∑ i ∈ range ((N / T + 1) * T), f i := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono hN)
      intro i hi hni
      exact hpos i
    _ = _ := by rw [sum_periodic_range_mul f hf]; push_cast; rfl

lemma cyclicKernel_periodic (M : ℝ) (Q : ℕ) : 𝓧                 (cyclicKernel M Q) Q := by
  intro t
  unfold cyclicKernel cyclicDist
  simp

lemma cyclicKernel_progression_periodic (M : ℝ) {Q : ℕ} (_hQ : 0 < Q) (A b : ℕ) :
    𝓧                 (fun i => cyclicKernel M Q (b + A * i)) (Q / A.gcd Q) := by
  intro i
  have hd : A.gcd Q ∣ A := 𝓘                A Q
  have hq : A.gcd Q ∣ Q := 𝓋                 A Q
  have hm : A * (Q / A.gcd Q) = (A / A.gcd Q) * Q := by
    calc
      _ = (A.gcd Q * (A / A.gcd Q)) * (Q / A.gcd Q) := by
        rw [𝓂                   hd]
      _ = (A / A.gcd Q) * (A.gcd Q * (Q / A.gcd Q)) := by ring
      _ = _ := by rw [𝓂                   hq]
  have he : b + A * (i + Q / A.gcd Q) =
      (b + A * i) + (A / A.gcd Q) * Q := by rw [𝔟          , hm]; omega
  change cyclicKernel M Q (b + A * (i + Q / A.gcd Q)) = _
  rw [he]
  simpa using (cyclicKernel_periodic M Q).nat_mul (A / A.gcd Q) (b + A * i)

lemma card_near_cyclicDist_le (Q B : ℕ) :
    ((range Q).filter (fun t => cyclicDist Q t < B)).card ≤ 2 * B := by
  let s := (range Q).filter (fun t => t < B)
  let u := (range Q).filter (fun t => Q - t < B)
  have hsub : (range Q).filter (fun t => cyclicDist Q t < B) ⊆ s ∪ u := by
    intro t ht
    obtain ⟨htQ, htB⟩ := mem_filter.mp ht
    rw [cyclicDist, 𝒽                (mem_range.mp htQ)] at htB
    rcases min_lt_iff.mp htB with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨htQ, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨htQ, h⟩)
  have hs : s.card ≤ B := by
    calc
      s.card ≤ (range B).card := card_le_card (by
        intro t ht
        exact mem_range.mpr (mem_filter.mp ht).2)
      _ = B := card_range B
  have hu : u.card ≤ B := by
    have hm : 𝕚          (fun t => Q - t) u (range B) := by
      intro t ht
      exact mem_range.mpr (mem_filter.mp ht).2
    have hi : 𝕲         (fun t => Q - t) u := by
      intro a ha b hb hab
      have haQ := mem_range.mp (mem_filter.mp ha).1
      have hbQ := mem_range.mp (mem_filter.mp hb).1
      dsimp only at hab
      omega
    simpa only [card_range] using card_le_card_of_injOn (fun t => Q - t) hm hi
  have hcard := (card_le_card hsub).trans (card_union_le s u)
  omega

lemma weighted_cyclicKernel_bound {M E : ℝ} (hM : 0 ≤ M) (hE : 0 ≤ E)
    {Q B : ℕ} (hQ : 0 < Q) (hB : 0 < B) (w : ℕ → ℝ)
    (hw0 : w 0 = 0) (hw : ∀ t < Q, 0 ≤ w t) (hwE : ∀ t < Q, w t ≤ E)
    (hwsum : ∑ t ∈ range Q, w t ≤ 1) :
    (∑ t ∈ range Q, w t * cyclicKernel M Q t) ≤
      2 * E * Q * B + (Q : ℝ) / B := by
  have hpoint (t : ℕ) (ht : t ∈ range Q) :
      w t * cyclicKernel M Q t ≤
        (if cyclicDist Q t < B then E * Q else 0) + w t * ((Q : ℝ) / B) := by
    have htQ := mem_range.mp ht
    have hwt := hw t htQ
    by_cases hnear : cyclicDist Q t < B
    · rw [if_pos hnear]
      have hsmall : w t * cyclicKernel M Q t ≤ E * Q := by
        by_cases hz : cyclicDist Q t = 0
        · have ht0 : t = 0 := by
            have hm := (cyclicDist_eq_zero_iff hQ t).mp hz
            rwa [𝒽                htQ] at hm
          rw [ht0, hw0, zero_mul]
          positivity
        · have hd1 : (1 : ℝ) ≤ cyclicDist Q t := by
            exact_mod_cast 𝔹.mpr                      hz
          have hk := (cyclicKernel_le_div (M := M) hz).trans
            (div_le_self (by positivity : (0 : ℝ) ≤ Q) hd1)
          exact mul_le_mul (hwE t htQ) hk (cyclicKernel_nonneg hM Q t) hE
      exact hsmall.trans (le_add_of_nonneg_right (by positivity))
    · rw [if_neg hnear, zero_add]
      have hd : B ≤ cyclicDist Q t := by omega
      have hdn : cyclicDist Q t ≠ 0 := by omega
      have hbr : (0 : ℝ) < B := by exact_mod_cast hB
      have hk := (cyclicKernel_le_div (M := M) hdn).trans
        (div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ Q)
          hbr (by exact_mod_cast hd))
      exact mul_le_mul_of_nonneg_left hk hwt
  have hs := sum_le_sum hpoint
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, ← sum_mul] at hs
  have hc : (((range Q).filter (fun t => cyclicDist Q t < B)).card : ℝ) ≤ 2 * B := by
    exact_mod_cast card_near_cyclicDist_le Q B
  have hnear := mul_le_mul_of_nonneg_right hc (mul_nonneg hE (𝒥               Q))
  have hfar := mul_le_mul_of_nonneg_right hwsum (by positivity : 0 ≤ (Q : ℝ) / B)
  nlinarith

lemma weighted_cyclicKernel_unit_bound {M E : ℝ} (hM : 0 ≤ M) (hE : 0 ≤ E)
    {Q B A : ℕ} (hQ : 0 < Q) (hB : 0 < B) (hA : A.Coprime Q) (w : ℕ → ℝ)
    (hw0 : w 0 = 0) (hw : ∀ t < Q, 0 ≤ w t) (hwE : ∀ t < Q, w t ≤ E)
    (hwsum : ∑ t ∈ range Q, w t ≤ 1) :
    (∑ t ∈ range Q, w t * cyclicKernel M Q (A * t)) ≤
      2 * E * Q * B + (Q : ℝ) / B := by
  let I : ℕ := ((A : ZMod Q)⁻¹).val
  have hIA : I * A ≡ 1 [MOD Q] := by
    apply (Ĥ                           _ _ _).mp
    simpa only [𝓬           , Nat.cast_one] using ġ                hA
  have hI : I.Coprime Q := Nat.coprime_of_mul_modEq_one A hIA
  let v : ℕ → ℝ := fun t => w ((I * t) % Q)
  have hvsum : (∑ t ∈ range Q, v t) = ∑ t ∈ range Q, w t := by
    simpa only [zero_add] using sum_range_affine_mod hQ hI 0 w
  have hbound := weighted_cyclicKernel_bound hM hE hQ hB v
    (by simpa [v] using hw0)
    (fun t ht => hw _ (𝓒          _ hQ))
    (fun t ht => hwE _ (𝓒          _ hQ))
    (by rwa [hvsum])
  have he : (∑ t ∈ range Q, w t * cyclicKernel M Q (A * t)) =
      ∑ t ∈ range Q, v t * cyclicKernel M Q t := by
    calc
      _ = ∑ t ∈ range Q, v ((A * t) % Q) * cyclicKernel M Q ((A * t) % Q) := by
        apply sum_congr rfl
        intro t ht
        have hm : I * ((A * t) % Q) ≡ t [MOD Q] := by
          exact ((𝔬             (A * t) Q).mul_left I).trans
            (by simpa only [𝕽            , one_mul] using hIA.mul_right t)
        have heq : (I * ((A * t) % Q)) % Q = t := by
          simpa only [Nat.ModEq, 𝒽                (mem_range.mp ht)] using hm
        simp only [v, heq, cyclicKernel_mod]
      _ = _ := by
        simpa only [zero_add] using sum_range_affine_mod hQ hA 0
          (fun t => v t * cyclicKernel M Q t)
  rw [he]
  exact hbound

end P259


/- FibreArithmetic -/

open scoped BigOperators

namespace P259

/-- The lifts that remain in a specified residue class. -/
def decimalLifts (Q M a u : ℕ) : Finset (ZMod 10) :=
  𝓾.filter           (fun j => (u + j.val * Q) % M = a % M)

lemma decimalLifts_congr {Q M a u : ℕ} (hM : 0 < M)
    {i j : ZMod 10} (hi : i ∈ decimalLifts Q M a u)
    (hj : j ∈ decimalLifts Q M a u) :
    i.val ≡ j.val [MOD M / M.gcd Q] := by
  have hi' : u + i.val * Q ≡ a [MOD M] := (𝒲.mp                 hi).2
  have hj' : u + j.val * Q ≡ a [MOD M] := (𝒲.mp                 hj).2
  exact (𝔔                          u (hi'.trans hj'.symm)).cancel_right_div_gcd hM

lemma decimalLifts_card_le {Q M a u r : ℕ} (hM : 0 < M)
    (hr : r = M / M.gcd Q) (hr0 : 0 < r) (hr10 : r ∣ 10) :
    (decimalLifts Q M a u).card ≤ 10 / r := by
  have hmap : 𝕚          (fun j : ZMod 10 => j.val / r)
      (decimalLifts Q M a u) (𝒜            (10 / r)) := by
    intro j hj
    apply 𝒱.mpr               
    apply (Nat.div_lt_iff_lt_mul hr0).mpr
    rw [𝕟                  hr10]
    exact j.val_lt
  have hinj : 𝕲         (fun j : ZMod 10 => j.val / r)
      (decimalLifts Q M a u) := by
    intro i hi j hj hij
    change i.val / r = j.val / r at hij
    have he : i.val % r = j.val % r := by
      rw [hr]
      exact decimalLifts_congr hM hi hj
    have hv : i.val = j.val := by
      calc
        i.val = i.val % r + r * (i.val / r) := (𝓦               _ _).symm
        _ = j.val % r + r * (j.val / r) := by rw [he, hij]
        _ = j.val := 𝓦               _ _
    exact Ģ                  10 hv
  simpa only [𝓿                ] using
    𝓴                            (fun j : ZMod 10 => j.val / r) hmap hinj

lemma decimalLifts_empty_of_not_congr {Q M d a u : ℕ} (hdQ : d ∣ Q) (hdM : d ∣ M)
    (hu : u % d ≠ a % d) : decimalLifts Q M a u = ∅ := by
  apply ę.mpr                                
  intro j hj
  have h' : u + j.val * Q ≡ a [MOD M] := (𝒲.mp                 hj).2
  have h : u + j.val * Q ≡ a [MOD d] := h'.of_dvd hdM
  apply hu
  change (u + j.val * Q) % d = a % d at h
  have hm : (j.val * Q) % d = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdQ j.val)
  rwa [𝖆          , hm, add_zero, 𝖄          ] at h

lemma gcd_decimal_growth (Q k : ℕ) :
    Q.gcd k ∣ (10 * Q).gcd k ∧ (10 * Q).gcd k ∣ 10 * Q.gcd k := by
  constructor
  · exact Nat.gcd_dvd_gcd_of_dvd_left k (dvd_mul_left Q 10)
  · have h := Nat.gcd_dvd_gcd_of_dvd_right (10 * Q) (dvd_mul_left k 10)
    simpa only [𝔅               ] using h

lemma gcd_decimal_nested (Q k : ℕ) : ((10 * Q).gcd k).gcd Q = Q.gcd k := by
  calc
    ((10 * Q).gcd k).gcd Q = ((10 * Q).gcd Q).gcd k := Nat.gcd_right_comm _ _ _
    _ = Q.gcd k := by rw [Nat.gcd_mul_left_left]

lemma decimal_gcd_ratio {Q k : ℕ} (hQ : 0 < Q) (hk : ¬10 ∣ k) :
    let r := (10 * Q).gcd k / Q.gcd k
    0 < r ∧ r ∣ 10 ∧ (r = 1 ∨ r = 2 ∨ r = 5) ∧
      (10 * Q).gcd k = r * Q.gcd k := by
  dsimp
  have hd : 0 < Q.gcd k := 𝓪                       k hQ
  have hD : 0 < (10 * Q).gcd k := 𝓪                       k (by positivity)
  obtain ⟨hg, hg10⟩ := gcd_decimal_growth Q k
  have he := 𝕟                  hg
  have hr0 : 0 < (10 * Q).gcd k / Q.gcd k :=
    𝖅           (𝓏             hD hg) hd
  have hr10 : (10 * Q).gcd k / Q.gcd k ∣ 10 := by
    rw [← he] at hg10
    exact Nat.dvd_of_mul_dvd_mul_right hd hg10
  have hrk : (10 * Q).gcd k / Q.gcd k ∣ k :=
    (Nat.div_dvd_of_dvd hg).trans (𝓋                 _ _)
  have hrne : (10 * Q).gcd k / Q.gcd k ≠ 10 := by
    intro h
    apply hk
    rwa [h] at hrk
  have hrle : (10 * Q).gcd k / Q.gcd k ≤ 10 := 𝓏             (by decide) hr10
  have hvalues : (10 * Q).gcd k / Q.gcd k = 1 ∨
      (10 * Q).gcd k / Q.gcd k = 2 ∨ (10 * Q).gcd k / Q.gcd k = 5 := by
    interval_cases h : (10 * Q).gcd k / Q.gcd k <;> norm_num [h] at *
  exact ⟨hr0, hr10, hvalues, he.symm⟩

lemma decimal_gcd_lift_modulus (δ L k : ℕ) :
    (10 ^ δ * ((10 * 10 ^ L).gcd k)).gcd (10 ^ (δ + L)) =
      10 ^ δ * ((10 ^ L).gcd k) := by
  rw [pow_add, 𝔅               , gcd_decimal_nested]

end P259


/- Fibre -/

open scoped BigOperators

namespace P259

noncomputable def fourierFibre (k M a : ℕ) : ℝ :=
  ∑ h ∈ 𝒜            (10 ^ k), if h % M = a % M then ‖decimalFourier k h‖ else 0

lemma fourierFibre_nonneg (k M a : ℕ) : 0 ≤ fourierFibre k M a := by
  apply 𝒾                
  intro h hh
  split_ifs <;> positivity

lemma decimalFourier_nat_mod (k a : ℕ) :
    decimalFourier k ((a % 10 ^ k : ℕ) : ℤ) = decimalFourier k a := by
  have h := decimalFourier_mod k (a : ℤ)
  norm_cast at h ⊢

lemma fourierFibre_base (k a : ℕ) :
    fourierFibre k (10 ^ k) a = ‖decimalFourier k a‖ := by
  unfold fourierFibre
  have hq : 0 < 10 ^ k := by positivity
  rw [𝔵                    (a % 10 ^ k)]
  · simp only [𝖄          , ite_true, decimalFourier_nat_mod]
  · intro h hh hne
    have hh' : h < 10 ^ k := 𝒱.mp                hh
    simp only [𝒽                hh', if_neg hne]
  · intro hnot
    exact (hnot (𝒱.mpr                (𝓒          a hq))).elim

lemma fourierFibre_succ (k M a : ℕ) :
    fourierFibre (k + 1) M a =
      ∑ u ∈ 𝒜            (10 ^ k), ‖decimalFourier k u‖ *
        ((∑ j ∈ decimalLifts (10 ^ k) M a u,
          ‖digitSample 10 (decimalRoot (k + 1) u) j‖) / 10) := by
  unfold fourierFibre
  rw [pow_succ, sum_blocks, 𝓇              ]
  apply 𝒩                rfl
  intro u hu
  rw [← sum_zmod_val 10]
  unfold decimalLifts
  rw [Ĉ                , ĉ             , 𝒰             ]
  apply 𝒩                rfl
  intro j hj
  have hc : (10 ^ k * j.val + u : ℕ) = u + j.val * 10 ^ k := by ring
  rw [hc]
  split_ifs with h
  · have hl := norm_decimalFourier_lift k (u : ℤ) (j.val : ℤ)
    simp only [𝔜               , 𝓙                    ] at hl
    push_cast at hl
    push_cast
    rw [hl]
    ring
  · simp

lemma fourierFibre_step {η : ℝ}
    (hη : ∀ R : ℕ, 2 ≤ R → R ≤ 10 →
      ∀ s : Finset (ZMod 10), s.card ≤ R → ∀ z : ℂ, ‖z‖ = 1 →
        (∑ j ∈ s, ‖digitSample 10 z j‖) / 10 ≤ (R : ℝ) ^ η)
    (k M d r a : ℕ) (hM : 0 < M) (hdQ : d ∣ 10 ^ k) (hdM : d ∣ M)
    (hr : r = M / M.gcd (10 ^ k)) (hr0 : 0 < r) (hr10 : r ∣ 10)
    (hR2 : 2 ≤ 10 / r) (hR10 : 10 / r ≤ 10) :
    fourierFibre (k + 1) M a ≤ ((10 / r : ℕ) : ℝ) ^ η * fourierFibre k d a := by
  rw [fourierFibre_succ]
  unfold fourierFibre
  rw [𝒰             ]
  apply 𝒯                
  intro u hu
  by_cases hcong : u % d = a % d
  · rw [if_pos hcong]
    have hcard := decimalLifts_card_le (Q := 10 ^ k) (M := M) (a := a) (u := u)
      hM hr hr0 hr10
    have hb := hη (10 / r) hR2 hR10 _ hcard (decimalRoot (k + 1) u)
      (norm_decimalRoot _ _)
    exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq (mul_comm _ _)
  · rw [if_neg hcong, mul_zero,
      decimalLifts_empty_of_not_congr hdQ hdM hcong]
    simp

/-- Composite-base fiber induction, keeping the gcd visible until the endpoint. -/
lemma fourierFibre_gcd_bound {η : ℝ}
    (hη : ∀ R : ℕ, 2 ≤ R → R ≤ 10 →
      ∀ s : Finset (ZMod 10), s.card ≤ R → ∀ z : ℂ, ‖z‖ = 1 →
        (∑ j ∈ s, ‖digitSample 10 z j‖) / 10 ≤ (R : ℝ) ^ η)
    (δ L k a : ℕ) (hk : ¬10 ∣ k) :
    fourierFibre (δ + L) (10 ^ δ * (10 ^ L).gcd k) a ≤
      ((10 : ℝ) ^ L / ((10 ^ L).gcd k : ℝ)) ^ η * ‖decimalFourier δ a‖ := by
  induction L with
  | zero => simp [fourierFibre_base]
  | succ L ih =>
    let d := (10 ^ L).gcd k
    let D := (10 * 10 ^ L).gcd k
    let r := D / d
    have hd0 : 0 < d := 𝓪                       k (by positivity)
    have hD0 : 0 < D := 𝓪                       k (by positivity)
    obtain ⟨hr0, hr10, hrvals, hDr⟩ := decimal_gcd_ratio (Q := 10 ^ L) (k := k)
      (by positivity) hk
    change 0 < r at hr0
    change r ∣ 10 at hr10
    change r = 1 ∨ r = 2 ∨ r = 5 at hrvals
    change D = r * d at hDr
    have hR2 : 2 ≤ 10 / r := by rcases hrvals with h | h | h <;> rw [h] <;> decide
    have hR10 : 10 / r ≤ 10 := 𝓸               _ _
    have hM : 0 < 10 ^ δ * D := 𝓩           (by positivity) hD0
    have hdQ : 10 ^ δ * d ∣ 10 ^ (δ + L) := by
      rw [pow_add]
      exact 𝕐                    _ (𝓘                _ _)
    have hdM : 10 ^ δ * d ∣ 10 ^ δ * D :=
      𝕐                    _ (gcd_decimal_growth (10 ^ L) k).1
    have hratio : r = (10 ^ δ * D) / (10 ^ δ * D).gcd (10 ^ (δ + L)) := by
      rw [decimal_gcd_lift_modulus]
      exact (𝕒                    _ _ (by positivity : 0 < 10 ^ δ)).symm
    have hs := fourierFibre_step hη (δ + L) (10 ^ δ * D) (10 ^ δ * d) r a
      hM hdQ hdM hratio hr0 hr10 hR2 hR10
    have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr0.ne'
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
    have hRcast : ((10 / r : ℕ) : ℝ) = 10 / (r : ℝ) := by
      exact Nat.cast_div hr10 hrR
    have hprod : ((10 / r : ℕ) : ℝ) * ((10 : ℝ) ^ L / (d : ℝ)) =
        (10 : ℝ) ^ (L + 1) / (D : ℝ) := by
      rw [hRcast, hDr, 𝓬           , pow_succ]
      field_simp
    have he : ((10 / r : ℕ) : ℝ) ^ η *
        (((10 : ℝ) ^ L / (d : ℝ)) ^ η * ‖decimalFourier δ a‖) =
        ((10 : ℝ) ^ (L + 1) / (D : ℝ)) ^ η * ‖decimalFourier δ a‖ := by
      rw [← mul_assoc, ← 𝕹             (by positivity) (by positivity), hprod]
    have hb := hs.trans (mul_le_mul_of_nonneg_left ih (𝒷                (by positivity) _))
    rw [he] at hb
    simpa only [𝔭            , pow_succ', d, D] using hb

lemma exists_fourierFibre_bound :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧
      ∀ δ L k a : ℕ, k ∣ 10 ^ L → ¬10 ∣ k →
        fourierFibre (δ + L) (k * 10 ^ δ) a ≤
          ((10 : ℝ) ^ L / (k : ℝ)) ^ η * ‖decimalFourier δ a‖ := by
  obtain ⟨η, hη0, hηhalf, hη⟩ := exists_digitSample_contraction
  refine ⟨η, hη0, hηhalf, ?_⟩
  intro δ L k a hk hk10
  have h := fourierFibre_gcd_bound hη δ L k a hk10
  rwa [Nat.gcd_eq_right hk, 𝓑            (10 ^ δ) k] at h

end P259


/- FourierEstimates -/

open scoped BigOperators

namespace P259

lemma decimal_normalization (c : ℝ) (L : ℕ) :
    ((10 : ℝ) ^ L)⁻¹ * (10 * (10 : ℝ) ^ ((1 - c) * L)) =
      10 * (10 : ℝ) ^ (-c * L) := by
  have hp : ((10 : ℝ) ^ ((1 - c) * L)) / (10 : ℝ) ^ L =
      (10 : ℝ) ^ (-c * L) := by
    rw [← 𝒳                , ← 𝔂             (by norm_num)]
    congr 1
    ring
  calc
    _ = 10 * ((10 : ℝ) ^ ((1 - c) * L) / (10 : ℝ) ^ L) := by ring
    _ = _ := by rw [hp]

lemma norm_decimalFourier_of_block_bound {c : ℝ}
    (h : ∀ (L : ℕ) (z : ℂ), ‖z‖ = 1 →
      ‖blockPolynomial L z‖ ≤ 10 * (10 : ℝ) ^ ((1 - c) * L))
    (L : ℕ) (a : ℤ) :
    ‖decimalFourier L a‖ ≤ 10 * (10 : ℝ) ^ (-c * L) := by
  rw [decimalFourier_eq_blockPolynomial, norm_mul, norm_inv, norm_pow]
  norm_num only [𝕃                 ]
  exact (mul_le_mul_of_nonneg_left (h L _ (norm_decimalRoot _ _)) (by positivity)).trans_eq
    (decimal_normalization c L)

lemma exists_decimalFourier_saving :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ < 1 / 100 ∧
      ∀ c ≤ c₀, ∀ (L : ℕ) (a : ℤ),
        ‖decimalFourier L a‖ ≤ 10 * (10 : ℝ) ^ (-c * L) := by
  obtain ⟨c₀, hc0, hcsmall, hc⟩ := exists_blockPolynomial_saving
  exact ⟨c₀, hc0, hcsmall, fun c hcc => norm_decimalFourier_of_block_bound (hc c hcc)⟩

/-- An optimized integer split of the weighted kernel uses only a ceiling. -/
lemma weighted_cyclicKernel_saving {M X : ℝ} (hM : 0 ≤ M) (hX : 1 ≤ X)
    {Q A : ℕ} (hQ : 0 < Q) (hA : A.Coprime Q) (w : ℕ → ℝ)
    (hw0 : w 0 = 0) (hw : ∀ t < Q, 0 ≤ w t)
    (hwX : ∀ t < Q, w t ≤ 100 / X ^ 2)
    (hwsum : ∑ t ∈ 𝒜            Q, w t ≤ 1) :
    (∑ t ∈ 𝒜            Q, w t * cyclicKernel M Q (A * t)) ≤
      401 * Q / X := by
  have hXpos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  let B : ℕ := ⌈X⌉₊
  have hB : 0 < B := Nat.ceil_pos.mpr hXpos
  have hXB : X ≤ (B : ℝ) := Nat.le_ceil X
  have hBX : (B : ℝ) ≤ 2 * X := by
    have h := Nat.ceil_lt_add_one hXpos.le
    change (B : ℝ) < X + 1 at h
    linarith
  have h := weighted_cyclicKernel_unit_bound hM (by positivity : 0 ≤ 100 / X ^ 2)
    hQ hB hA w hw0 hw hwX hwsum
  have hnear : 2 * (100 / X ^ 2) * (Q : ℝ) * (B : ℝ) ≤ 400 * Q / X := by
    calc
      _ ≤ 2 * (100 / X ^ 2) * (Q : ℝ) * (2 * X) :=
        mul_le_mul_of_nonneg_left hBX (by positivity)
      _ = _ := by field_simp; ring
  have hfar : (Q : ℝ) / B ≤ (Q : ℝ) / X :=
    div_le_div_of_nonneg_left (𝒥               Q) hXpos hXB
  exact (h.trans (add_le_add hnear hfar)).trans_eq (by ring)

lemma decimalFourier_weighted_kernel_bound {c M : ℝ} (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hF : ∀ (L : ℕ) (a : ℤ),
      ‖decimalFourier L a‖ ≤ 10 * (10 : ℝ) ^ (-c * L))
    {L A : ℕ} (hL : 0 < L) (hA : A.Coprime (10 ^ L)) :
    (∑ a ∈ 𝒜            (10 ^ L), ‖decimalFourier L a‖ ^ 2 *
      cyclicKernel M (10 ^ L) (A * a)) ≤
        401 * (10 : ℝ) ^ ((1 - c) * L) := by
  let X : ℝ := (10 : ℝ) ^ (c * L)
  have hX : 1 ≤ X := 𝓱                (by norm_num) (mul_nonneg hc (𝒥               L))
  have hscale : (10 : ℝ) ^ (-c * L) = 1 / X := by
    dsimp [X]
    rw [show -c * (L : ℝ) = -(c * L) by ring, 𝕸             (by norm_num), one_div]
  have hw0 : ‖decimalFourier L (0 : ℕ)‖ ^ 2 = 0 := by
    obtain ⟨l, rfl⟩ := 𝓷                             hL.ne'
    simp
  have hwX (t : ℕ) (ht : t < 10 ^ L) :
      ‖decimalFourier L t‖ ^ 2 ≤ 100 / X ^ 2 := by
    have h := hF L t
    rw [hscale] at h
    have hs := sq_le_sq₀ (norm_nonneg (decimalFourier L t))
      (by positivity : 0 ≤ 10 * (1 / X))
    have hsq := hs.mpr h
    calc
      _ ≤ (10 * (1 / X)) ^ 2 := hsq
      _ = _ := by ring
  have h := weighted_cyclicKernel_saving hM hX (by positivity) hA
    (fun t => ‖decimalFourier L t‖ ^ 2) hw0 (fun t ht => sq_nonneg _) hwX
    (decimalFourier_parseval L).le
  have he : ((10 : ℝ) ^ L) / X = (10 : ℝ) ^ ((1 - c) * L) := by
    dsimp [X]
    rw [← 𝒳                , ← 𝔂             (by norm_num)]
    congr 1
    ring
  push_cast at h
  calc
    _ ≤ 401 * (10 : ℝ) ^ L / X := h
    _ = 401 * ((10 : ℝ) ^ L / X) := by ring
    _ = _ := by rw [he]

end P259


/- Divisor -/

open scoped BigOperators

namespace P259

/-- A geometric sequence dominates the successor function with an elementary constant. -/
lemma exists_successor_le_geometric {b : ℝ} (hb : 1 < b) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ k : ℕ, (k + 1 : ℝ) ≤ A * b ^ k := by
  let A : ℝ := max 1 (1 / (b - 1))
  have hA : 1 ≤ A := le_max_left _ _
  have hAδ : 1 ≤ A * (b - 1) := by
    apply (div_le_iff₀ (by linarith : 0 < b - 1)).mp
    exact le_max_right _ _
  refine ⟨A, hA, ?_⟩
  intro k
  have hk : 0 ≤ (k : ℝ) := 𝒥               _
  have hbern := one_add_mul_sub_le_pow (by linarith : -1 ≤ b) k
  calc
    (k + 1 : ℝ) ≤ A * (1 + (k : ℝ) * (b - 1)) := by nlinarith only [hA, hAδ, hk]
    _ ≤ A * b ^ k := mul_le_mul_of_nonneg_left hbern (by linarith)

/-- A finite prime threshold absorbs every exponent factor at large primes. -/
lemma exists_rpow_prime_threshold {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ p : ℕ, M ≤ p → 2 ≤ (p : ℝ) ^ ε := by
  obtain ⟨M, hM⟩ := exists_nat_ge ((2 : ℝ) ^ ε⁻¹)
  refine ⟨M, ?_⟩
  intro p hp
  have hMp : (M : ℝ) ≤ p := by exact_mod_cast hp
  have hle := 𝓔                 (𝒷                (by norm_num : (0 : ℝ) ≤ 2) _)
    (hM.trans hMp) hε.le
  simpa only [ī                  (by norm_num : (0 : ℝ) ≤ 2) hε.ne'] using hle

lemma prime_power_exponent_bound {ε A : ℝ} (hε : 0 < ε)
    (hA : 1 ≤ A) (hsmall : ∀ k : ℕ, (k + 1 : ℝ) ≤ A * ((2 : ℝ) ^ ε) ^ k)
    (M : ℕ) (hM : ∀ p : ℕ, M ≤ p → 2 ≤ (p : ℝ) ^ ε)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (k + 1 : ℝ) ≤ (if p < M then A else 1) * ((p : ℝ) ^ ε) ^ k := by
  by_cases hpm : p < M
  · rw [if_pos hpm]
    apply (hsmall k).trans
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply pow_le_pow_left₀ (𝒷                (by norm_num) _) _ k
    exact 𝓔                 (by norm_num) (by exact_mod_cast hp.two_le) hε.le
  · rw [if_neg hpm, one_mul]
    calc
      (k + 1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).succ_le
      _ ≤ ((p : ℝ) ^ ε) ^ k := pow_le_pow_left₀ (by norm_num) (hM p (by omega)) k

lemma prod_small_prime_constants_le (n M : ℕ) (A : ℝ) (hA : 1 ≤ A) :
    (∏ p ∈ n.primeFactors, if p < M then A else 1) ≤ A ^ M := by
  have hcard : (n.primeFactors.filter (fun p => p < M)).card ≤ M := by
    calc
      _ ≤ (𝒜            M).card := 𝓶                   (by
        intro p hp
        exact 𝒱.mpr                (𝒲.mp                 hp).2)
      _ = M := 𝓿                 M
  calc
    (∏ p ∈ n.primeFactors, if p < M then A else 1) =
        A ^ (n.primeFactors.filter (fun p => p < M)).card := by
      rw [Ē              ]
      simp
    _ ≤ A ^ M := pow_le_pow_right₀ hA hcard

lemma prod_prime_factor_rpow (n : ℕ) (hn : n ≠ 0) (ε : ℝ) :
    (∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ n.factorization p) = (n : ℝ) ^ ε := by
  have hterm (p : ℕ) : ((p : ℝ) ^ ε) ^ n.factorization p =
      ((p : ℝ) ^ n.factorization p) ^ ε := by
    rw [← 𝓚                     (𝒥               p),
      mul_comm ε (n.factorization p : ℝ), 𝓍                     (𝒥               p)]
  simp_rw [hterm]
  rw [ĳ                    _ _ (by intro p hp; positivity)]
  congr 1
  exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm

/-- The elementary subpower divisor bound, valid with an arbitrary positive exponent. -/
lemma exists_card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨A, hA, hsmall⟩ := exists_successor_le_geometric
    (𝕤                (by norm_num : (1 : ℝ) < 2) hε)
  obtain ⟨M, hM⟩ := exists_rpow_prime_threshold hε
  refine ⟨A ^ M, pow_pos (by linarith) _, ?_⟩
  intro n hn
  have hpoint (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p + 1 : ℝ) ≤
        (if p < M then A else 1) * ((p : ℝ) ^ ε) ^ n.factorization p :=
    prime_power_exponent_bound hε hA hsmall M hM (Nat.prime_of_mem_primeFactors hp) _
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, (n.factorization p + 1 : ℝ) := by
      rw [Nat.card_divisors hn.ne']
      push_cast
      rfl
    _ ≤ ∏ p ∈ n.primeFactors,
        (if p < M then A else 1) * ((p : ℝ) ^ ε) ^ n.factorization p := by
      exact đ                   (fun p hp => by positivity) hpoint
    _ = (∏ p ∈ n.primeFactors, if p < M then A else 1) * (n : ℝ) ^ ε := by
      rw [Đ                      , prod_prime_factor_rpow n hn.ne']
    _ ≤ A ^ M * (n : ℝ) ^ ε :=
      mul_le_mul_of_nonneg_right (prod_small_prime_constants_le n M A hA)
        (𝒷                (𝒥               n) _)

end P259


/- DivisorExtra -/

open scoped BigOperators

namespace P259

end P259


/- DecimalDivisors -/

open scoped BigOperators

namespace P259

/-- After removing complete decimal factors, a divisor of a decimal power has one prime base. -/
lemma decimal_divisor_is_prime_power_divisor (L k : ℕ)
    (hk : k ∣ 10 ^ L) (h10 : ¬ 10 ∣ k) : k ∣ 2 ^ L ∨ k ∣ 5 ^ L := by
  have hprod : k ∣ 2 ^ L * 5 ^ L := by
    simpa only [← mul_pow, show (2 : ℕ) * 5 = 10 by decide] using hk
  by_cases h2 : 2 ∣ k
  · have h5 : ¬ 5 ∣ k := by
      intro h
      exact h10 ((by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd h2 h)
    exact Or.inl (((by decide : 𝕳         5).coprime_pow_of_not_dvd h5).dvd_of_dvd_mul_right hprod)
  · exact Or.inr ((𝔫.coprime_pow_of_not_dvd             h2).dvd_of_dvd_mul_left hprod)

lemma decimal_divisor_le_five_pow (L k : ℕ)
    (hk : k ∣ 10 ^ L) (h10 : ¬ 10 ∣ k) : k ≤ 5 ^ L := by
  rcases decimal_divisor_is_prime_power_divisor L k hk h10 with h2 | h5
  · exact (𝓏             (by positivity) h2).trans (𝔐                   (by decide) L)
  · exact 𝓏             (by positivity) h5

/-- The unbalanced divisors of 10^L: powers of two or powers of five. -/
def unbalancedDecimalDivisors (L : ℕ) : Finset ℕ :=
  (10 ^ L).divisors.filter (fun k => ¬ 10 ∣ k)

lemma mem_unbalancedDecimalDivisors {L k : ℕ} :
    k ∈ unbalancedDecimalDivisors L ↔ k ∣ 10 ^ L ∧ ¬ 10 ∣ k := by
  constructor
  · intro h
    obtain ⟨hdiv, h10⟩ := 𝒲.mp                 h
    exact ⟨(𝓎.mp                hdiv).1, h10⟩
  · rintro ⟨hdiv, h10⟩
    exact 𝒲.mpr                 ⟨𝓎.mpr                ⟨hdiv, by positivity⟩, h10⟩

lemma unbalancedDecimalDivisors_subset (L : ℕ) :
    unbalancedDecimalDivisors L ⊆ (2 ^ L).divisors ∪ (5 ^ L).divisors := by
  intro k hk
  obtain ⟨hd, h10⟩ := mem_unbalancedDecimalDivisors.mp hk
  rcases decimal_divisor_is_prime_power_divisor L k hd h10 with h2 | h5
  · exact 𝕘.mpr                (Or.inl (𝓎.mpr                ⟨h2, by positivity⟩))
  · exact 𝕘.mpr                (Or.inr (𝓎.mpr                ⟨h5, by positivity⟩))

lemma card_unbalancedDecimalDivisors_le (L : ℕ) :
    (unbalancedDecimalDivisors L).card ≤ 2 * (L + 1) := by
  have h := (𝓶                   (unbalancedDecimalDivisors_subset L)).trans
    (ě                    (2 ^ L).divisors (5 ^ L).divisors)
  rw [𝕀                      𝔫             L,
    𝕀                      (by decide : 𝕳         5) L] at h
  simp only [𝕡              , 𝓿                ] at h
  omega

lemma sum_unbalancedDecimalDivisors_rpow_le (L : ℕ) (α : ℝ) (hα : 0 ≤ α) :
    (∑ k ∈ unbalancedDecimalDivisors L, (k : ℝ) ^ α) ≤
      2 * (L + 1 : ℝ) * ((5 : ℝ) ^ L) ^ α := by
  have hpoint (k : ℕ) (hk : k ∈ unbalancedDecimalDivisors L) :
      (k : ℝ) ^ α ≤ ((5 : ℝ) ^ L) ^ α := by
    obtain ⟨hd, h10⟩ := mem_unbalancedDecimalDivisors.mp hk
    apply 𝓔                 (𝒥               k) _ hα
    exact_mod_cast decimal_divisor_le_five_pow L k hd h10
  calc
    _ ≤ ∑ _k ∈ unbalancedDecimalDivisors L, ((5 : ℝ) ^ L) ^ α :=
      𝒯                 hpoint
    _ = ((unbalancedDecimalDivisors L).card : ℝ) * ((5 : ℝ) ^ L) ^ α := by simp
    _ ≤ 2 * (L + 1 : ℝ) * ((5 : ℝ) ^ L) ^ α :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card_unbalancedDecimalDivisors_le L)
        (𝒷                (by positivity) _)

lemma sum_unbalancedDecimalDivisors_fourier_weight (L : ℕ) (η : ℝ) (hη : η ≤ 1 / 2) :
    (∑ k ∈ unbalancedDecimalDivisors L, (k : ℝ) ^ (1 - 2 * η)) ≤
      2 * (L + 1 : ℝ) * (5 : ℝ) ^ ((1 - 2 * η) * L) := by
  have h := sum_unbalancedDecimalDivisors_rpow_le L (1 - 2 * η) (by linarith)
  simpa only [← 𝓍                     (by norm_num : (0 : ℝ) ≤ 5), mul_comm (L : ℝ)] using h

end P259


/- DecimalDivisorsExtra -/

open scoped BigOperators

namespace P259

lemma five_rpow_le_ten_rpow_saving (L : ℕ) (α c : ℝ)
    (hα : 0 ≤ α) (hc : c ≤ α / 8) :
    (5 : ℝ) ^ (α * L) ≤ (10 : ℝ) ^ ((α - 2 * c) * L) := by
  have hL : 0 ≤ (L : ℝ) := 𝒥               _
  have hbase : (5 : ℝ) ^ (4 : ℕ) ≤ (10 : ℝ) ^ (3 : ℕ) := by norm_num
  have h := 𝓔                 (by positivity : (0 : ℝ) ≤ (5 : ℝ) ^ (4 : ℕ))
    hbase (by positivity : 0 ≤ α * L / 4)
  rw [← 𝓍                     (by norm_num : (0 : ℝ) ≤ 5),
    ← 𝓍                     (by norm_num : (0 : ℝ) ≤ 10)] at h
  norm_num only [𝒶             ] at h
  have he : (4 : ℝ) * (α * L / 4) = α * L := by ring
  rw [he] at h
  apply h.trans
  apply 𝒬                                (by norm_num : (1 : ℝ) ≤ 10)
  have hdiff : 0 ≤ (α - 8 * c) * L := mul_nonneg (by linarith) hL
  nlinarith only [hdiff]

/-- The one-prime divisor weights produce the exponential saving used in Type II. -/
lemma weighted_unbalancedDecimalDivisors_saving (δ L : ℕ) (η c : ℝ)
    (hη : η ≤ 1 / 2) (hc : c ≤ (1 - 2 * η) / 8) :
    (10 : ℝ) ^ ((δ : ℝ) + 2 * η * L) *
        (∑ k ∈ unbalancedDecimalDivisors L, (k : ℝ) ^ (1 - 2 * η)) ≤
      2 * (L + 1 : ℝ) * (10 : ℝ) ^ ((δ : ℝ) + L - 2 * c * L) := by
  have hsum := sum_unbalancedDecimalDivisors_fourier_weight L η hη
  have hfive := five_rpow_le_ten_rpow_saving L (1 - 2 * η) c (by linarith) hc
  calc
    _ ≤ (10 : ℝ) ^ ((δ : ℝ) + 2 * η * L) *
        (2 * (L + 1 : ℝ) * (5 : ℝ) ^ ((1 - 2 * η) * L)) :=
      mul_le_mul_of_nonneg_left hsum (𝒷                (by norm_num) _)
    _ ≤ (10 : ℝ) ^ ((δ : ℝ) + 2 * η * L) *
        (2 * (L + 1 : ℝ) * (10 : ℝ) ^ (((1 - 2 * η) - 2 * c) * L)) := by
      apply mul_le_mul_of_nonneg_left _ (𝒷                (by norm_num) _)
      exact mul_le_mul_of_nonneg_left hfive (by positivity)
    _ = 2 * (L + 1 : ℝ) * (10 : ℝ) ^ ((δ : ℝ) + L - 2 * c * L) := by
      rw [mul_left_comm, ← 𝒸             (by norm_num : (0 : ℝ) < 10)]
      congr 2
      ring

end P259


/- Carry -/

open scoped BigOperators

namespace P259

/-- Final residue positions of a block, including the harmless closed endpoint. -/
def carryTail (Q B : ℕ) : Finset ℕ :=
  (𝒜            Q).filter (fun a => Q ≤ a + B)

lemma carryTail_eq_Ico {Q B : ℕ} (hB : B ≤ Q) :
    carryTail Q B = 𝕾          (Q - B) Q := by
  ext a
  simp only [carryTail, 𝒲                , 𝒱               , 𝕧             ]
  omega

lemma card_carryTail {Q B : ℕ} (hB : B ≤ Q) :
    (carryTail Q B).card = B := by
  rw [carryTail_eq_Ico hB, Nat.card_Ico]
  omega

/-- A completely explicit count of all possible carry products in a prefix. -/
lemma card_mod_carry_prefix (X Q B : ℕ) (hQ : 0 < Q) (hB : B ≤ Q) :
    ((𝒜            (X + 1)).filter (fun a => Q ≤ a % Q + B)).card ≤
      (X / Q + 1) * B := by
  let s := (𝒜            (X + 1)).filter (fun a => Q ≤ a % Q + B)
  let t := (𝒜            (X / Q + 1)).product (carryTail Q B)
  have hc : s.card ≤ t.card := by
    apply 𝓴                            (fun a => (a / Q, a % Q))
    · intro a ha
      obtain ⟨haX, hcarry⟩ := 𝒲.mp                 ha
      have haX' : a ≤ X := 𝔇.mp               (𝒱.mp                haX)
      have hdiv : a / Q ≤ X / Q := Nat.div_le_div_right haX'
      change (a / Q, a % Q) ∈ (𝒜            (X / Q + 1)).product (carryTail Q B)
      apply 𝓺.mpr                 
      refine ⟨𝒱.mpr                (by omega), ?_⟩
      exact 𝒲.mpr                 ⟨𝒱.mpr                (𝓒          a hQ), hcarry⟩
    · intro a ha b hb hab
      have hd := congrArg Prod.fst hab
      have hm := congrArg Prod.snd hab
      have hda := 𝓦               a Q
      have hdb := 𝓦               b Q
      dsimp at hd hm
      rw [hd, hm] at hda
      omega
  change s.card ≤ ((𝒜            (X / Q + 1)).product (carryTail Q B)).card at hc
  rw [𝔥                      , ĝ                  , 𝓿                , card_carryTail hB] at hc
  exact hc

lemma card_divisorsAntidiagonal (a : ℕ) :
    a.divisorsAntidiagonal.card = a.divisors.card := by
  rw [← Nat.map_div_right_divisors, 𝕡              ]

/-- Counting product representations costs precisely the divisor function. -/
lemma card_pairs_le_sum_divisors (P : Finset (ℕ × ℕ)) (A : Finset ℕ)
    (hP : ∀ x ∈ P, x.1 * x.2 ∈ A ∧ x.1 * x.2 ≠ 0) :
    P.card ≤ ∑ a ∈ A, a.divisors.card := by
  let f : ℕ × ℕ → Σ _ : ℕ, ℕ × ℕ := fun x => ⟨x.1 * x.2, x⟩
  have hc : P.card ≤ (A.sigma Nat.divisorsAntidiagonal).card := by
    apply 𝓴                            f
    · intro x hx
      exact 𝓗.mpr                ⟨(hP x hx).1,
        𝓈.mpr                            ⟨rfl, (hP x hx).2⟩⟩
    · intro x hx y hy hxy
      exact congrArg Sigma.snd hxy
  simpa only [Ĝ                , card_divisorsAntidiagonal] using hc

lemma card_pairs_le_real_card_mul (P : Finset (ℕ × ℕ)) (A : Finset ℕ) (D : ℝ)
    (hP : ∀ x ∈ P, x.1 * x.2 ∈ A ∧ x.1 * x.2 ≠ 0)
    (hD : ∀ a ∈ A, (a.divisors.card : ℝ) ≤ D) :
    (P.card : ℝ) ≤ (A.card : ℝ) * D := by
  have hc : (P.card : ℝ) ≤ ∑ a ∈ A, (a.divisors.card : ℝ) := by
    exact_mod_cast card_pairs_le_sum_divisors P A hP
  calc
    _ ≤ ∑ a ∈ A, (a.divisors.card : ℝ) := hc
    _ ≤ ∑ a ∈ A, D := 𝒯                 hD
    _ = (A.card : ℝ) * D := by simp

def badCarryProducts (μ ν ρ : ℕ) : Finset ℕ :=
  (𝒜            (10 ^ (μ + ν) + 1)).filter
    (fun a => 0 < a ∧ 10 ^ (μ + 2 * ρ) ≤ a % 10 ^ (μ + 2 * ρ) + 10 ^ (μ + ρ))

def badCarryPairs (μ ν ρ r : ℕ) : Finset (ℕ × ℕ) :=
  ((𝒦          1 (10 ^ μ)).product (𝒦          1 (10 ^ ν))).filter
    (fun x => 10 ^ (μ + 2 * ρ) ≤ (x.1 * x.2) % 10 ^ (μ + 2 * ρ) + x.1 * r)

lemma carry_shift_lt_width {μ ρ m r : ℕ} (hm : m ≤ 10 ^ μ) (hr : r < 10 ^ ρ) :
    m * r < 10 ^ (μ + ρ) := by
  rw [pow_add]
  exact lt_of_le_of_lt (𝕏                    r hm)
    (Nat.mul_lt_mul_of_pos_left hr (by positivity))

lemma badCarryPairs_product_mem {μ ν ρ r : ℕ} (hr : r < 10 ^ ρ)
    {x : ℕ × ℕ} (hx : x ∈ badCarryPairs μ ν ρ r) :
    x.1 * x.2 ∈ badCarryProducts μ ν ρ ∧ x.1 * x.2 ≠ 0 := by
  obtain ⟨hxbox, hcarry⟩ := 𝒲.mp                 hx
  obtain ⟨hm, hn⟩ := 𝓺.mp                  hxbox
  obtain ⟨hm0, hmle⟩ := 𝒴.mp              hm
  obtain ⟨hn0, hnle⟩ := 𝒴.mp              hn
  have hpos : 0 < x.1 * x.2 := 𝓩           (by omega) (by omega)
  have hbound : x.1 * x.2 ≤ 10 ^ (μ + ν) := by
    rw [pow_add]
    exact 𝕺              hmle hnle
  have hshift := carry_shift_lt_width hmle hr
  refine ⟨?_, hpos.ne'⟩
  simp only [badCarryProducts, 𝒲                , 𝒱               ]
  omega

lemma card_badCarryProducts {μ ν ρ : ℕ} (hρ : 2 * ρ ≤ ν) :
    (badCarryProducts μ ν ρ).card ≤ 2 * 10 ^ (μ + ν - ρ) := by
  have hB : 10 ^ (μ + ρ) ≤ 10 ^ (μ + 2 * ρ) :=
    𝓉                    (by decide) (by omega)
  have hsub : badCarryProducts μ ν ρ ⊆
      (𝒜            (10 ^ (μ + ν) + 1)).filter
        (fun a => 10 ^ (μ + 2 * ρ) ≤ a % 10 ^ (μ + 2 * ρ) + 10 ^ (μ + ρ)) := by
    intro a ha
    obtain ⟨ha, _, hc⟩ := 𝒲.mp                 ha
    exact 𝒲.mpr                 ⟨ha, hc⟩
  have hc := (𝓶                   hsub).trans
    (card_mod_carry_prefix (10 ^ (μ + ν)) (10 ^ (μ + 2 * ρ))
      (10 ^ (μ + ρ)) (by positivity) hB)
  have hdiv : 10 ^ (μ + ν) / 10 ^ (μ + 2 * ρ) = 10 ^ (ν - 2 * ρ) := by
    rw [show μ + ν = (ν - 2 * ρ) + (μ + 2 * ρ) by omega, pow_add]
    exact Nat.mul_div_left _ (by positivity)
  rw [hdiv] at hc
  have hp : 1 ≤ 10 ^ (ν - 2 * ρ) := Nat.one_le_pow _ _ (by decide)
  have he : 10 ^ (ν - 2 * ρ) * 10 ^ (μ + ρ) = 10 ^ (μ + ν - ρ) := by
    rw [← pow_add]
    congr 1
    omega
  calc
    _ ≤ (10 ^ (ν - 2 * ρ) + 1) * 10 ^ (μ + ρ) := hc
    _ ≤ (2 * 10 ^ (ν - 2 * ρ)) * 10 ^ (μ + ρ) := by
      exact 𝕏                    _ (by omega)
    _ = 2 * 10 ^ (μ + ν - ρ) := by rw [𝕽            , he]

lemma card_badCarryPairs_le {μ ν ρ r : ℕ} (hρ : 2 * ρ ≤ ν) (hr : r < 10 ^ ρ)
    {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ a : ℕ, 0 < a → a ≤ 10 ^ (μ + ν) → (a.divisors.card : ℝ) ≤ D) :
    ((badCarryPairs μ ν ρ r).card : ℝ) ≤ 2 * (10 : ℝ) ^ (μ + ν - ρ) * D := by
  have hc := card_pairs_le_real_card_mul (badCarryPairs μ ν ρ r)
    (badCarryProducts μ ν ρ) D (fun x hx => badCarryPairs_product_mem hr hx)
    (by
      intro a ha
      obtain ⟨ha, ha0, _⟩ := 𝒲.mp                 ha
      apply hD a ha0
      exact 𝔇.mp               (𝒱.mp                ha))
  have hcard : ((badCarryProducts μ ν ρ).card : ℝ) ≤ 2 * (10 : ℝ) ^ (μ + ν - ρ) := by
    exact_mod_cast card_badCarryProducts hρ
  exact hc.trans (mul_le_mul_of_nonneg_right hcard hD0)


/-- The discrepancy created by truncating a positive-shift product correlation. -/
def carryError (k r : ℕ) (x : ℕ × ℕ) : ℂ :=
  parityChar (x.1 * (x.2 + r)) * parityChar (x.1 * x.2) -
    truncatedChar k (x.1 * (x.2 + r)) * truncatedChar k (x.1 * x.2)

lemma carryError_eq_zero {k r : ℕ} {x : ℕ × ℕ}
    (h : (x.1 * x.2) % 10 ^ k + x.1 * r < 10 ^ k) : carryError k r x = 0 := by
  unfold carryError
  rw [carry_cancellation_mul k x.1 x.2 r h, sub_self]

lemma norm_carryError_le_two (k r : ℕ) (x : ℕ × ℕ) : ‖carryError k r x‖ ≤ 2 := by
  unfold carryError
  calc
    _ ≤ ‖parityChar (x.1 * (x.2 + r)) * parityChar (x.1 * x.2)‖ +
        ‖truncatedChar k (x.1 * (x.2 + r)) * truncatedChar k (x.1 * x.2)‖ :=
      norm_sub_le _ _
    _ = 2 := by norm_num [norm_mul]

lemma sum_norm_carryError_le (μ ν ρ r : ℕ) (P : Finset (ℕ × ℕ))
    (hP : P ⊆ (𝒦          1 (10 ^ μ)).product (𝒦          1 (10 ^ ν))) :
    (∑ x ∈ P, ‖carryError (μ + 2 * ρ) r x‖) ≤
      2 * ((badCarryPairs μ ν ρ r).card : ℝ) := by
  let B := P.filter (fun x =>
    10 ^ (μ + 2 * ρ) ≤ (x.1 * x.2) % 10 ^ (μ + 2 * ρ) + x.1 * r)
  have heq : (∑ x ∈ B, ‖carryError (μ + 2 * ρ) r x‖) =
      ∑ x ∈ P, ‖carryError (μ + 2 * ρ) r x‖ := by
    apply 𝕕                 (Ĕ                    _ _)
    intro x hx hxb
    have hlt : (x.1 * x.2) % 10 ^ (μ + 2 * ρ) + x.1 * r < 10 ^ (μ + 2 * ρ) := by
      by_contra h
      exact hxb (𝒲.mpr                 ⟨hx, by omega⟩)
    rw [carryError_eq_zero hlt, norm_zero]
  have hsub : B ⊆ badCarryPairs μ ν ρ r := by
    intro x hx
    obtain ⟨hxP, hc⟩ := 𝒲.mp                 hx
    exact 𝒲.mpr                 ⟨hP hxP, hc⟩
  have hcard : (B.card : ℝ) ≤ (badCarryPairs μ ν ρ r).card := by
    exact_mod_cast 𝓶                   hsub
  calc
    _ = ∑ x ∈ B, ‖carryError (μ + 2 * ρ) r x‖ := heq.symm
    _ ≤ ∑ x ∈ B, (2 : ℝ) := 𝒯                 (fun x hx => norm_carryError_le_two _ _ _)
    _ = (B.card : ℝ) * 2 := by simp
    _ ≤ 2 * ((badCarryPairs μ ν ρ r).card : ℝ) := by linarith

lemma sum_correlation_carry_error_le (μ ν ρ r : ℕ) (s t : Finset ℕ)
    (hs : s ⊆ 𝒦          1 (10 ^ μ)) (ht : t ⊆ 𝒦          1 (10 ^ ν)) :
    (∑ n ∈ t, ‖∑ m ∈ s, carryError (μ + 2 * ρ) r (m, n)‖) ≤
      2 * ((badCarryPairs μ ν ρ r).card : ℝ) := by
  have hP : s.product t ⊆ (𝒦          1 (10 ^ μ)).product (𝒦          1 (10 ^ ν)) := by
    intro x hx
    obtain ⟨hxs, hxt⟩ := 𝓺.mp                  hx
    exact 𝓺.mpr                  ⟨hs hxs, ht hxt⟩
  calc
    _ ≤ ∑ n ∈ t, ∑ m ∈ s, ‖carryError (μ + 2 * ρ) r (m, n)‖ := by
      exact 𝒯                 (fun n hn => norm_sum_le _ _)
    _ = ∑ x ∈ s.product t, ‖carryError (μ + 2 * ρ) r x‖ := by
      rw [𝔥                      , ă                 , 𝓇              ]
    _ ≤ _ := sum_norm_carryError_le μ ν ρ r (s.product t) hP

lemma sum_correlation_carry_error_le_divisor_bound {μ ν ρ r : ℕ}
    (hρ : 2 * ρ ≤ ν) (hr : r < 10 ^ ρ) (s t : Finset ℕ)
    (hs : s ⊆ 𝒦          1 (10 ^ μ)) (ht : t ⊆ 𝒦          1 (10 ^ ν))
    {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ a : ℕ, 0 < a → a ≤ 10 ^ (μ + ν) → (a.divisors.card : ℝ) ≤ D) :
    (∑ n ∈ t, ‖∑ m ∈ s, carryError (μ + 2 * ρ) r (m, n)‖) ≤
      4 * (10 : ℝ) ^ (μ + ν - ρ) * D := by
  have h1 := sum_correlation_carry_error_le μ ν ρ r s t hs ht
  have h2 := card_badCarryPairs_le hρ hr hD0 hD
  linarith

end P259


/- CarryEstimates -/

open scoped BigOperators

namespace P259

/-- The elementary divisor estimate gives a uniform power-saving carry error. -/
lemma exists_carry_error_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ ν ρ r : ℕ, 2 * ρ ≤ ν → r < 10 ^ ρ →
      ∀ s t : Finset ℕ, s ⊆ 𝒦          1 (10 ^ μ) → t ⊆ 𝒦          1 (10 ^ ν) →
        (∑ n ∈ t, ‖∑ m ∈ s, carryError (μ + 2 * ρ) r (m, n)‖) ≤
          C * (10 : ℝ) ^ ((1 + ε) * (μ + ν : ℕ) - ρ) := by
  obtain ⟨C, hC, hdiv⟩ := exists_card_divisors_le_rpow hε
  refine ⟨4 * C, by positivity, ?_⟩
  intro μ ν ρ r hρ hr s t hs ht
  let D : ℝ := C * ((10 : ℝ) ^ (μ + ν)) ^ ε
  have hD : ∀ a : ℕ, 0 < a → a ≤ 10 ^ (μ + ν) → (a.divisors.card : ℝ) ≤ D := by
    intro a ha hax
    refine (hdiv a ha).trans ?_
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply 𝓔                 (𝒥               a) _ hε.le
    exact_mod_cast hax
  have h := sum_correlation_carry_error_le_divisor_bound hρ hr s t hs ht
    (by dsimp [D]; positivity) hD
  have hρS : ρ ≤ μ + ν := by omega
  have he : 4 * (10 : ℝ) ^ (μ + ν - ρ) * D =
      (4 * C) * (10 : ℝ) ^ ((1 + ε) * (μ + ν : ℕ) - ρ) := by
    dsimp [D]
    rw [← 𝓍                     (by norm_num)]
    rw [← 𝒳                 (10 : ℝ) (μ + ν - ρ)]
    rw [𝓢            hρS]
    calc
      _ = (4 * C) * ((10 : ℝ) ^ (((μ + ν : ℕ) : ℝ) - ρ) *
          (10 : ℝ) ^ (((μ + ν : ℕ) : ℝ) * ε)) := by ring
      _ = _ := by
        rw [← 𝒸             (by norm_num)]
        congr 2
        ring
  exact h.trans_eq he

end P259


/- VanDerCorput -/

open Finset
open scoped BigOperators ComplexConjugate

namespace P259

noncomputable def vdcCorrelation {Q : ℕ} [NeZero Q] (a : ZMod Q → ℂ)
    (h : ZMod Q) : ℂ := ∑ x, a (x + h) * conj (a x)

noncomputable def vdcAverage {Q : ℕ} [NeZero Q] (a : ZMod Q → ℂ)
    (R : ℕ) (x : ZMod Q) : ℂ := ∑ r ∈ range R, a (x + r)

lemma vdc_sum_translation {Q : ℕ} [NeZero Q] {V : Type*} [AddCommMonoid V]
    (f : ZMod Q → V) (h : ZMod Q) : (∑ x, f (x + h)) = ∑ x, f x := by
  exact 𝓼                 (Equiv.addRight h) _ _ (fun x => rfl)

lemma vdc_shift_pair {Q : ℕ} [NeZero Q] (a : ZMod Q → ℂ) (r s : ZMod Q) :
    (∑ x, a (x + r) * conj (a (x + s))) = vdcCorrelation a (r - s) := by
  unfold vdcCorrelation
  apply 𝓼                 (Equiv.addRight s)
  intro x
  congr 2
  simp

lemma vdcCorrelation_neg {Q : ℕ} [NeZero Q] (a : ZMod Q → ℂ) (h : ZMod Q) :
    vdcCorrelation a (-h) = conj (vdcCorrelation a h) := by
  unfold vdcCorrelation
  simp only [map_sum, map_mul, starRingEnd_self_apply]
  apply 𝓼                 (Equiv.addRight (-h))
  intro x
  simp only [Equiv.coe_addRight]
  have he : x + -h + h = x := by abel
  rw [he]
  ring

lemma vdcAverage_sum {Q : ℕ} [NeZero Q] (a : ZMod Q → ℂ) (R : ℕ) :
    (∑ x, vdcAverage a R x) = (R : ℂ) * ∑ x, a x := by
  unfold vdcAverage
  rw [sum_comm]
  simp only [vdc_sum_translation, sum_const, card_range, nsmul_eq_mul]

lemma vdcAverage_succ {Q : ℕ} [NeZero Q] (a : ZMod Q → ℂ) (R : ℕ) (x : ZMod Q) :
    vdcAverage a (R + 1) x = vdcAverage a R x + a (x + R) := by
  exact sum_range_succ _ _

lemma vdc_norm_add_sq (z w : ℂ) :
    ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * (z * conj w).re := by
  rw [← 𝓠                        , ← 𝓠                        ,
    ← 𝓠                        ]
  simp only [𝔯                   , 𝖞             , 𝖟             ,
    𝕢             , 𝖜              , 𝖝              ]
  ring

lemma vdc_norm_sum_sq_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ x ∈ s, f x‖ ^ 2 ≤ s.card * ∑ x ∈ s, ‖f x‖ ^ 2 := by
  have hn := norm_sum_le s f
  have hp : 0 ≤ ∑ x ∈ s, ‖f x‖ := sum_nonneg (fun x hx => norm_nonneg _)
  have hs := sq_sum_le_card_mul_sum_sq (s := s) (f := fun x => ‖f x‖)
  nlinarith [norm_nonneg (∑ x ∈ s, f x)]

lemma vdc_sum_cast {V : Type*} [AddCommMonoid V] (Q : ℕ) [NeZero Q]
    (f : ZMod Q → V) : (∑ x, f x) = ∑ n ∈ range Q, f n := by
  have hv (g : ℕ → V) : (∑ x : ZMod Q, g x.val) = ∑ n ∈ range Q, g n := by
    cases Q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ Q => exact Fin.sum_univ_eq_sum_range g (Q + 1)
  simpa only [𝓙                    ] using hv (fun n => f (n : ZMod Q))

lemma vdc_sum_cutoff {V : Type*} [AddCommMonoid V] (f : ℕ → V) {N Q : ℕ}
    (hN : N ≤ Q) :
    (∑ n ∈ range Q, if n < N then f n else 0) = ∑ n ∈ range N, f n := by
  calc
    _ = ∑ n ∈ range N, if n < N then f n else 0 := by
      symm
      apply sum_subset (range_mono hN)
      intro n hn hnN
      simp only [mem_range] at hnN
      simp [hnN]
    _ = _ := by
      apply sum_congr rfl
      intro n hn
      simp [mem_range.mp hn]

noncomputable def vdcPad (N Q : ℕ) (a : ℕ → ℂ) (x : ZMod Q) : ℂ :=
  if x.val < N then a x.val else 0

lemma vdcPad_sum {N Q : ℕ} [NeZero Q] (a : ℕ → ℂ) (hN : N ≤ Q) :
    (∑ x : ZMod Q, vdcPad N Q a x) = ∑ n ∈ range N, a n := by
  rw [vdc_sum_cast]
  calc
    _ = ∑ n ∈ range Q, if n < N then a n else 0 := by
      apply sum_congr rfl
      intro n hn
      simp only [vdcPad, 𝓃                      (mem_range.mp hn)]
    _ = _ := vdc_sum_cutoff a hN

lemma vdcPad_energy {N Q : ℕ} [NeZero Q] (a : ℕ → ℂ) (hN : N ≤ Q) :
    (∑ x : ZMod Q, ‖vdcPad N Q a x‖ ^ 2) = ∑ n ∈ range N, ‖a n‖ ^ 2 := by
  rw [vdc_sum_cast]
  calc
    _ = ∑ n ∈ range Q, if n < N then ‖a n‖ ^ 2 else 0 := by
      apply sum_congr rfl
      intro n hn
      simp only [vdcPad, 𝓃                      (mem_range.mp hn)]
      split_ifs <;> simp
    _ = _ := vdc_sum_cutoff (fun n => ‖a n‖ ^ 2) hN

lemma vdcPad_correlation {N Q h : ℕ} [NeZero Q] (a : ℕ → ℂ) (hQ : N + h ≤ Q) :
    vdcCorrelation (vdcPad N Q a) (h : ZMod Q) =
      ∑ n ∈ range (N - h), a (n + h) * conj (a n) := by
  unfold vdcCorrelation
  rw [vdc_sum_cast]
  calc
    _ = ∑ n ∈ range Q, if n < N - h then a (n + h) * conj (a n) else 0 := by
      apply sum_congr rfl
      intro n hn
      have hnQ := mem_range.mp hn
      by_cases hnN : n < N
      · have hnhQ : n + h < Q := by omega
        have hval : ((n : ZMod Q) + h).val = n + h := by
          rw [← 𝔓           , 𝓃                      hnhQ]
        simp only [vdcPad, hval, 𝓃                      hnQ, if_pos hnN]
        by_cases hnhN : n + h < N
        · have hnh : n < N - h := by omega
          simp [hnhN, hnh]
        · have hnh : ¬n < N - h := by omega
          simp [hnhN, hnh]
      · have hnh : ¬n < N - h := by omega
        simp [vdcPad, 𝓃                      hnQ, hnN, hnh]
    _ = _ := vdc_sum_cutoff _ (by omega)

end P259


/- VanDerCorputFamily -/

open Finset
open scoped BigOperators ComplexConjugate

namespace P259

lemma vdc_family_norm_correlation_sub {ι : Type*} {Q : ℕ} [NeZero Q]
    (s : Finset ι) (a : ι → ZMod Q → ℂ) (r t : ℕ) (hrt : r ≤ t) :
    ‖∑ m ∈ s, vdcCorrelation (a m) ((r : ZMod Q) - t)‖ =
      ‖∑ m ∈ s, vdcCorrelation (a m) (t - r : ℕ)‖ := by
  have he : (∑ m ∈ s, vdcCorrelation (a m) ((r : ZMod Q) - t)) =
      conj (∑ m ∈ s, vdcCorrelation (a m) (t - r : ℕ)) := by
    rw [map_sum]
    apply sum_congr rfl
    intro m hm
    rw [𝓢            hrt, ← vdcCorrelation_neg]
    congr 1
    abel
  rw [he, RCLike.norm_conj]

lemma vdc_family_cross_bound {ι : Type*} {Q : ℕ} [NeZero Q]
    (s : Finset ι) (a : ι → ZMod Q → ℂ) (R : ℕ) :
    (∑ m ∈ s, ∑ x, vdcAverage (a m) R x * conj (a m (x + R))).re ≤
      ∑ r ∈ range R, ‖∑ m ∈ s, vdcCorrelation (a m) (r + 1 : ℕ)‖ := by
  have he : (∑ m ∈ s, ∑ x, vdcAverage (a m) R x * conj (a m (x + R))) =
      ∑ r ∈ range R, ∑ m ∈ s, vdcCorrelation (a m) ((r : ZMod Q) - R) := by
    calc
      _ = ∑ m ∈ s, ∑ r ∈ range R, vdcCorrelation (a m) ((r : ZMod Q) - R) := by
        apply sum_congr rfl
        intro m hm
        simp only [vdcAverage, sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro r hr
        exact vdc_shift_pair (a m) r R
      _ = _ := sum_comm
  rw [he]
  calc
    _ ≤ ‖∑ r ∈ range R, ∑ m ∈ s, vdcCorrelation (a m) ((r : ZMod Q) - R)‖ :=
      𝕁                  _
    _ ≤ ∑ r ∈ range R, ‖∑ m ∈ s, vdcCorrelation (a m) ((r : ZMod Q) - R)‖ := norm_sum_le _ _
    _ = ∑ r ∈ range R, ‖∑ m ∈ s, vdcCorrelation (a m) (R - 1 - r + 1 : ℕ)‖ := by
      apply sum_congr rfl
      intro r hr
      have hrR := mem_range.mp hr
      rw [vdc_family_norm_correlation_sub s a r R hrR.le]
      rw [show R - r = R - 1 - r + 1 by omega]
    _ = _ := sum_range_reflect
      (fun r => ‖∑ m ∈ s, vdcCorrelation (a m) (r + 1 : ℕ)‖) R

lemma vdc_family_energy_step {ι : Type*} {Q : ℕ} [NeZero Q]
    (s : Finset ι) (a : ι → ZMod Q → ℂ) (R : ℕ) :
    (∑ m ∈ s, ∑ x, ‖vdcAverage (a m) (R + 1) x‖ ^ 2) ≤
      (∑ m ∈ s, ∑ x, ‖vdcAverage (a m) R x‖ ^ 2) +
        (∑ m ∈ s, ∑ x, ‖a m x‖ ^ 2) +
        2 * ∑ r ∈ range R, ‖∑ m ∈ s, vdcCorrelation (a m) (r + 1 : ℕ)‖ := by
  simp only [vdcAverage_succ, vdc_norm_add_sq, sum_add_distrib, ← mul_sum]
  have htrans (m : ι) : (∑ x : ZMod Q, ‖a m (x + R)‖ ^ 2) = ∑ x, ‖a m x‖ ^ 2 :=
    vdc_sum_translation (fun x => ‖a m x‖ ^ 2) R
  simp_rw [htrans]
  have h := vdc_family_cross_bound s a R
  simp only [𝔞             ] at h
  linarith

lemma vdc_family_average_energy_bound {ι : Type*} {Q : ℕ} [NeZero Q]
    (s : Finset ι) (a : ι → ZMod Q → ℂ) (R : ℕ) :
    (∑ m ∈ s, ∑ x, ‖vdcAverage (a m) (R + 1) x‖ ^ 2) ≤
      ((R : ℝ) + 1) * ((∑ m ∈ s, ∑ x, ‖a m x‖ ^ 2) +
        2 * ∑ r ∈ range R, ‖∑ m ∈ s, vdcCorrelation (a m) (r + 1 : ℕ)‖) := by
  induction R with
  | zero => simp [vdcAverage]
  | succ R ih =>
    have hs := vdc_family_energy_step s a (R + 1)
    have hnonneg : 0 ≤ ‖∑ m ∈ s, vdcCorrelation (a m) (R + 1 : ℕ)‖ := norm_nonneg _
    rw [sum_range_succ] at hs ⊢
    push_cast at ih hs hnonneg ⊢
    nlinarith [mul_nonneg (𝒥               R) hnonneg]

lemma cyclic_van_der_corput_family_l2 {ι : Type*} {Q : ℕ} [NeZero Q]
    (s : Finset ι) (a : ι → ZMod Q → ℂ) (R : ℕ) :
    (∑ m ∈ s, ‖∑ x, a m x‖ ^ 2) ≤ (Q : ℝ) / (R + 1) *
      ((∑ m ∈ s, ∑ x, ‖a m x‖ ^ 2) +
        2 * ∑ r ∈ range R, ‖∑ m ∈ s, vdcCorrelation (a m) (r + 1 : ℕ)‖) := by
  have hc : ((R : ℝ) + 1) ^ 2 * (∑ m ∈ s, ‖∑ x, a m x‖ ^ 2) ≤
      Q * (∑ m ∈ s, ∑ x, ‖vdcAverage (a m) (R + 1) x‖ ^ 2) := by
    have hpoint (m : ι) (hm : m ∈ s) :=
      vdc_norm_sum_sq_le (univ : Finset (ZMod Q)) (vdcAverage (a m) (R + 1))
    have hh := sum_le_sum hpoint
    simp only [vdcAverage_sum, norm_mul, 𝓯                   , mul_pow,
      card_univ, 𝓨        , ← mul_sum] at hh
    push_cast at hh
    exact hh
  have he := vdc_family_average_energy_bound s a R
  have hh := hc.trans (mul_le_mul_of_nonneg_left he (𝒥               Q))
  have hR : (0 : ℝ) < R + 1 := by positivity
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hR).2
  apply (mul_le_mul_iff_right₀ hR).mp
  nlinarith only [hh]

lemma nat_van_der_corput_family_l2 {ι : Type*} (s : Finset ι) (a : ι → ℕ → ℂ)
    {N R : ℕ} (hR : 0 < R) (hRN : R ≤ N) :
    (∑ m ∈ s, ‖∑ n ∈ range N, a m n‖ ^ 2) ≤ (2 * (N : ℝ) / R) *
      ((∑ m ∈ s, ∑ n ∈ range N, ‖a m n‖ ^ 2) +
        2 * ∑ r ∈ range (R - 1),
          ‖∑ m ∈ s, ∑ n ∈ range (N - (r + 1)), a m (n + (r + 1)) * conj (a m n)‖) := by
  let Q := N + R
  have hQ : 0 < Q := by dsimp [Q]; omega
  haveI : NeZero Q := ⟨hQ.ne'⟩
  have hNQ : N ≤ Q := by dsimp [Q]; omega
  have h := cyclic_van_der_corput_family_l2 s (fun m => vdcPad N Q (a m)) (R - 1)
  have hsum (m : ι) := vdcPad_sum (a m) hNQ
  have henergy (m : ι) := vdcPad_energy (a m) hNQ
  simp_rw [hsum, henergy] at h
  have hRone : ((R - 1 : ℕ) : ℝ) + 1 = R := by exact_mod_cast 𝕝                  hR
  rw [hRone] at h
  have hcorr : (∑ r ∈ range (R - 1),
        ‖∑ m ∈ s, vdcCorrelation (vdcPad N Q (a m)) (r + 1 : ℕ)‖) =
      ∑ r ∈ range (R - 1),
        ‖∑ m ∈ s, ∑ n ∈ range (N - (r + 1)), a m (n + (r + 1)) * conj (a m n)‖ := by
    apply sum_congr rfl
    intro r hr
    congr 1
    apply sum_congr rfl
    intro m hm
    rw [vdcPad_correlation (a m) (by dsimp [Q]; have := mem_range.mp hr; omega)]
  rw [hcorr] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · apply div_le_div_of_nonneg_right _ (𝒥               R)
    have hQle : Q ≤ 2 * N := by dsimp [Q]; omega
    exact_mod_cast hQle
  · positivity

lemma nat_van_der_corput_family_l1 {ι : Type*} (s : Finset ι) (a : ι → ℕ → ℂ)
    {N R : ℕ} (hR : 0 < R) (hRN : R ≤ N) :
    (∑ m ∈ s, ‖∑ n ∈ range N, a m n‖) ^ 2 ≤ (2 * s.card * (N : ℝ) / R) *
      ((∑ m ∈ s, ∑ n ∈ range N, ‖a m n‖ ^ 2) +
        2 * ∑ r ∈ range (R - 1),
          ‖∑ m ∈ s, ∑ n ∈ range (N - (r + 1)), a m (n + (r + 1)) * conj (a m n)‖) := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := s) (f := fun m => ‖∑ n ∈ range N, a m n‖)
  have h := nat_van_der_corput_family_l2 s a hR hRN
  have hh := hcs.trans (mul_le_mul_of_nonneg_left h (𝒥               s.card))
  rw [show (2 * s.card * (N : ℝ) / R) = (s.card : ℝ) * (2 * N / R) by ring, mul_assoc]
  exact hh

lemma vdc_bilinear_correlation_bound {ι : Type*} (s : Finset ι)
    (b : ℕ → ℂ) (f : ι → ℕ → ℂ) {N h : ℕ}
    (hb : ∀ n < N, ‖b n‖ ≤ 1) :
    ‖∑ m ∈ s, ∑ n ∈ range (N - h),
        (b (n + h) * f m (n + h)) * conj (b n * f m n)‖ ≤
      ∑ n ∈ range (N - h), ‖∑ m ∈ s, f m (n + h) * conj (f m n)‖ := by
  have he : (∑ m ∈ s, ∑ n ∈ range (N - h),
        (b (n + h) * f m (n + h)) * conj (b n * f m n)) =
      ∑ n ∈ range (N - h), (b (n + h) * conj (b n)) *
        ∑ m ∈ s, f m (n + h) * conj (f m n) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro n hn
    rw [mul_sum]
    apply sum_congr rfl
    intro m hm
    rw [map_mul]
    ring
  rw [he]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro n hn
  have hnlt := mem_range.mp hn
  have hnN : n < N := by omega
  have hnhN : n + h < N := by omega
  rw [norm_mul, norm_mul, RCLike.norm_conj]
  have hprod : ‖b (n + h)‖ * ‖b n‖ ≤ 1 :=
    mul_le_one₀ (hb _ hnhN) (norm_nonneg _) (hb _ hnN)
  exact (mul_le_mul_of_nonneg_right hprod (norm_nonneg _)).trans_eq (one_mul _)

lemma bilinear_van_der_corput {ι : Type*} (s : Finset ι)
    (b : ℕ → ℂ) (f : ι → ℕ → ℂ) {N R : ℕ} (hR : 0 < R) (hRN : R ≤ N)
    (hb : ∀ n < N, ‖b n‖ ≤ 1) (hf : ∀ m ∈ s, ∀ n < N, ‖f m n‖ ≤ 1) :
    (∑ m ∈ s, ‖∑ n ∈ range N, b n * f m n‖) ^ 2 ≤
      (2 * s.card * (N : ℝ) / R) *
        (s.card * (N : ℝ) + 2 * ∑ r ∈ range (R - 1),
          ∑ n ∈ range (N - (r + 1)),
            ‖∑ m ∈ s, f m (n + (r + 1)) * conj (f m n)‖) := by
  have h := nat_van_der_corput_family_l1 s (fun m n => b n * f m n) hR hRN
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply add_le_add
  · calc
      _ ≤ ∑ m ∈ s, ∑ n ∈ range N, (1 : ℝ) := by
        apply sum_le_sum
        intro m hm
        apply sum_le_sum
        intro n hn
        rw [norm_mul]
        have hh : ‖b n‖ * ‖f m n‖ ≤ 1 :=
          mul_le_one₀ (hb n (mem_range.mp hn)) (norm_nonneg _) (hf m hm n (mem_range.mp hn))
        have hp : 0 ≤ ‖b n‖ * ‖f m n‖ := by positivity
        nlinarith
      _ = _ := by simp
  · apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    apply sum_le_sum
    intro r hr
    exact vdc_bilinear_correlation_bound s b f hb

end P259


/- CorrelationFourier -/

open Finset
open scoped BigOperators

namespace P259

/-- Exact two-frequency expansion of a truncated real correlation. -/
lemma truncated_correlation_fourier (l m n r : ℕ) :
    truncatedChar l (m * (n + r)) * truncatedChar l (m * n) =
      ∑ h₁ ∈ range (10 ^ l), ∑ h₂ ∈ range (10 ^ l),
        (decimalFourier l h₁ * decimalFourier l h₂) *
          𝒢               ((m * ((h₁ + h₂) * n + h₁ * r) : ℕ) : ZMod (10 ^ l)) := by
  rw [decimalFourier_inversion, decimalFourier_inversion, 𝓆             ]
  simp only [𝒰             ]
  apply 𝒩                rfl
  intro h₁ hh₁
  apply 𝒩                rfl
  intro h₂ hh₂
  have hc :
      𝒢               ((h₁ : ZMod (10 ^ l)) * ((m * (n + r) : ℕ) : ZMod (10 ^ l))) *
        𝒢               ((h₂ : ZMod (10 ^ l)) * ((m * n : ℕ) : ZMod (10 ^ l))) =
      𝒢               ((m * ((h₁ + h₂) * n + h₁ * r) : ℕ) : ZMod (10 ^ l)) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    push_cast
    ring
  calc
    _ = (decimalFourier l h₁ * decimalFourier l h₂) *
        (𝒢               ((h₁ : ZMod (10 ^ l)) * ((m * (n + r) : ℕ) : ZMod (10 ^ l))) *
          𝒢               ((h₂ : ZMod (10 ^ l)) * ((m * n : ℕ) : ZMod (10 ^ l)))) := by ring
    _ = _ := by rw [hc]

lemma truncated_correlation_interval_fourier (l b M n r : ℕ) :
    (∑ j ∈ range M, truncatedChar l ((b + j) * (n + r)) *
        truncatedChar l ((b + j) * n)) =
      ∑ h₁ ∈ range (10 ^ l), ∑ h₂ ∈ range (10 ^ l),
        (decimalFourier l h₁ * decimalFourier l h₂) *
          ∑ j ∈ range M,
            𝒢               (((b + j) * ((h₁ + h₂) * n + h₁ * r) : ℕ) : ZMod (10 ^ l)) := by
  simp_rw [truncated_correlation_fourier]
  rw [𝓇              ]
  apply 𝒩                rfl
  intro h₁ hh₁
  rw [𝓇              ]
  apply 𝒩                rfl
  intro h₂ hh₂
  rw [𝒰             ]

/-- The complete finite Fourier reduction to a capped geometric kernel. -/
lemma norm_truncated_correlation_interval_le (l b M n r : ℕ) :
    ‖∑ j ∈ range M, truncatedChar l ((b + j) * (n + r)) *
        truncatedChar l ((b + j) * n)‖ ≤
      ∑ h₁ ∈ range (10 ^ l), ∑ h₂ ∈ range (10 ^ l),
        ‖decimalFourier l h₁‖ * ‖decimalFourier l h₂‖ *
          cyclicKernel M (10 ^ l) ((h₁ + h₂) * n + h₁ * r) := by
  rw [truncated_correlation_interval_fourier]
  calc
    _ ≤ ∑ h₁ ∈ range (10 ^ l),
        ‖∑ h₂ ∈ range (10 ^ l), (decimalFourier l h₁ * decimalFourier l h₂) *
          ∑ j ∈ range M,
            𝒢               (((b + j) * ((h₁ + h₂) * n + h₁ * r) : ℕ) : ZMod (10 ^ l))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ h₁ ∈ range (10 ^ l), ∑ h₂ ∈ range (10 ^ l),
        ‖(decimalFourier l h₁ * decimalFourier l h₂) *
          ∑ j ∈ range M,
            𝒢               (((b + j) * ((h₁ + h₂) * n + h₁ * r) : ℕ) : ZMod (10 ^ l))‖ :=
      𝒯                 (fun h₁ hh₁ => norm_sum_le _ _)
    _ ≤ _ := by
      apply 𝒯                
      intro h₁ hh₁
      apply 𝒯                
      intro h₂ hh₂
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left
        (norm_stdAddChar_interval_le ((h₁ + h₂) * n + h₁ * r) b M)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))

lemma sum_norm_truncated_correlation_interval_le (l b M n₀ N r : ℕ) :
    (∑ i ∈ range N, ‖∑ j ∈ range M,
      truncatedChar l ((b + j) * (n₀ + i + r)) * truncatedChar l ((b + j) * (n₀ + i))‖) ≤
      ∑ h₁ ∈ range (10 ^ l), ∑ h₂ ∈ range (10 ^ l),
        (‖decimalFourier l h₁‖ * ‖decimalFourier l h₂‖) *
          ∑ i ∈ range N, cyclicKernel M (10 ^ l) ((h₁ + h₂) * (n₀ + i) + h₁ * r) := by
  calc
    _ ≤ ∑ i ∈ range N, ∑ h₁ ∈ range (10 ^ l), ∑ h₂ ∈ range (10 ^ l),
        ‖decimalFourier l h₁‖ * ‖decimalFourier l h₂‖ *
          cyclicKernel M (10 ^ l) ((h₁ + h₂) * (n₀ + i) + h₁ * r) :=
      𝒯                 (fun i hi => norm_truncated_correlation_interval_le l b M (n₀ + i) r)
    _ = _ := by
      rw [𝓇              ]
      apply 𝒩                rfl
      intro h₁ hh₁
      rw [𝓇              ]
      apply 𝒩                rfl
      intro h₂ hh₂
      rw [𝒰             ]

/-- An arbitrary n-window costs only the number of complete residue blocks. -/
lemma cyclicKernel_affine_window_bound {M : ℝ} (hM : 0 ≤ M) {Q : ℕ}
    (hQ : 0 < Q) (A B n₀ N : ℕ) :
    (∑ i ∈ range N, cyclicKernel M Q (A * (n₀ + i) + B)) ≤
      ((N / Q : ℕ) + 1 : ℝ) * ∑ n ∈ range Q, cyclicKernel M Q (A * n + B) := by
  let f : ℕ → ℝ := fun n => cyclicKernel M Q (A * (n₀ + n) + B)
  have hf : 𝓧                 f Q := by
    intro n
    dsimp [f]
    apply cyclicKernel_eq_of_modEq
    change (A * (n₀ + (n + Q)) + B) % Q = (A * (n₀ + n) + B) % Q
    simp [𝔟          , 𝖆          , 𝖃          , 𝔭            ]
  have h := periodic_nonneg_prefix_bound f hQ hf
    (fun i => cyclicKernel_nonneg hM Q _) N
  have he : (∑ i ∈ range Q, f i) = ∑ i ∈ range Q, cyclicKernel M Q (A * i + B) := by
    let g : ℕ → ℝ := fun i => cyclicKernel M Q (A * i + B)
    have hi (i : ℕ) : f i = g ((n₀ + 1 * i) % Q) := by
      dsimp [f, g]
      apply cyclicKernel_eq_of_modEq
      simpa only [one_mul] using ((𝔬             (n₀ + i) Q).mul_left A).symm.add_right B
    simp_rw [hi]
    exact sum_range_affine_mod hQ (Nat.coprime_one_left Q) n₀ g
  simpa only [he] using h

lemma sum_norm_truncated_correlation_period_le (l b M n₀ N r : ℕ) :
    (∑ i ∈ range N, ‖∑ j ∈ range M,
      truncatedChar l ((b + j) * (n₀ + i + r)) * truncatedChar l ((b + j) * (n₀ + i))‖) ≤
      ((N / 10 ^ l : ℕ) + 1 : ℝ) *
        ∑ h₁ ∈ range (10 ^ l), ∑ h₂ ∈ range (10 ^ l),
          (‖decimalFourier l h₁‖ * ‖decimalFourier l h₂‖) *
            ∑ n ∈ range (10 ^ l), cyclicKernel M (10 ^ l) ((h₁ + h₂) * n + h₁ * r) := by
  refine (sum_norm_truncated_correlation_interval_le l b M n₀ N r).trans ?_
  rw [𝒰             ]
  apply 𝒯                
  intro h₁ hh₁
  rw [𝒰             ]
  apply 𝒯                
  intro h₂ hh₂
  have h := mul_le_mul_of_nonneg_left
    (cyclicKernel_affine_window_bound (by positivity : (0 : ℝ) ≤ M)
      (by positivity : 0 < 10 ^ l) (h₁ + h₂) (h₁ * r) n₀ N)
    (mul_nonneg (norm_nonneg (decimalFourier l h₁)) (norm_nonneg (decimalFourier l h₂)))
  convert h using 1 <;> ring


/-- Completing the n-sum to the full modulus retains a single gcd singularity. -/
lemma cyclicKernel_affine_full_period_bound {M : ℝ} (hM : 0 ≤ M) {Q : ℕ}
    (hQ : 0 < Q) (A B : ℕ) :
    (∑ n ∈ range Q, cyclicKernel M Q (B + A * n)) ≤
      2 * (A.gcd Q : ℝ) * cyclicKernel M Q (cyclicDist (A.gcd Q) B) +
        2 * Q * (harmonic (Q / A.gcd Q) : ℝ) := by
  have hs := sum_periodic_range_mul (fun n => cyclicKernel M Q (B + A * n))
    (cyclicKernel_progression_periodic M hQ A B) (A.gcd Q)
  rw [𝓂                   (𝓋                 A Q)] at hs
  rw [hs]
  have hb := mul_le_mul_of_nonneg_left (cyclicKernel_progression_bound hM hQ A B)
    (𝒥               (A.gcd Q) : (0 : ℝ) ≤ A.gcd Q)
  have he : (A.gcd Q : ℝ) * ((Q / A.gcd Q : ℕ) : ℝ) = Q := by
    exact_mod_cast 𝓂                   (𝓋                 A Q)
  calc
    _ ≤ (A.gcd Q : ℝ) *
        (2 * cyclicKernel M Q (cyclicDist (A.gcd Q) B) +
          2 * ((Q / A.gcd Q : ℕ) : ℝ) * (harmonic (Q / A.gcd Q) : ℝ)) := hb
    _ = _ := by
      rw [mul_add]
      have hsecond : (A.gcd Q : ℝ) *
          (2 * ((Q / A.gcd Q : ℕ) : ℝ) * (harmonic (Q / A.gcd Q) : ℝ)) =
            2 * Q * (harmonic (Q / A.gcd Q) : ℝ) := by
        calc
          _ = 2 * ((A.gcd Q : ℝ) * ((Q / A.gcd Q : ℕ) : ℝ)) *
              (harmonic (Q / A.gcd Q) : ℝ) := by ring
          _ = _ := by rw [he]
      rw [hsecond]
      ring

end P259


/- Vaughan -/

open scoped BigOperators
open Finset

namespace P259

noncomputable def arithCut (U : ℕ) (f : ArithmeticFunction ℝ) :
    ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then f n else 0, by simp⟩

noncomputable def arithTail (U : ℕ) (f : ArithmeticFunction ℝ) :
    ArithmeticFunction ℝ :=
  ⟨fun n => if U < n then f n else 0, by simp⟩

theorem arithCut_apply (U n : ℕ) (f : ArithmeticFunction ℝ) :
    arithCut U f n = if n ≤ U then f n else 0 := rfl

theorem arithTail_apply (U n : ℕ) (f : ArithmeticFunction ℝ) :
    arithTail U f n = if U < n then f n else 0 := rfl

theorem arithCut_add_tail (U : ℕ) (f : ArithmeticFunction ℝ) :
    arithCut U f + arithTail U f = f := by
  apply 𝕮                     
  intro n
  change (if n ≤ U then f n else 0) + (if U < n then f n else 0) = f n
  by_cases h : n ≤ U
  · simp [h, 𝔚                h]
  · simp [h, Nat.lt_of_not_ge h]

noncomputable def muR : ArithmeticFunction ℝ :=
  (𝔊                          : ArithmeticFunction ℝ)

noncomputable def zetaR : ArithmeticFunction ℝ :=
  (𝕪                       : ArithmeticFunction ℝ)

theorem muR_mul_zetaR : muR * zetaR = 1 := by
  exact 𝕰                                          

theorem zetaR_mul_mangoldt :
    zetaR * 𝒞                              = 𝒵                      := by
  exact 𝕨                                      

theorem vaughan_identity (U V : ℕ) :
    𝒞                              =
      arithCut V 𝒞                              +
        arithCut U muR * 𝒵                      -
        arithCut U muR * zetaR * arithCut V 𝒞                              +
        arithTail U muR * zetaR * arithTail V 𝒞                              := by
  let A := arithCut U muR
  let B := arithTail U muR
  let C := arithCut V 𝒞                             
  let D := arithTail V 𝒞                             
  have hμ : A + B = muR := arithCut_add_tail U muR
  have hΛ : C + D = 𝒞                              :=
    arithCut_add_tail V 𝒞                             
  change 𝒞                              =
    C + A * 𝒵                      - A * zetaR * C + B * zetaR * D
  calc
    𝒞                              = C + D := hΛ.symm
    _ = C + (A + B) * zetaR * D := by rw [hμ, muR_mul_zetaR, one_mul]
    _ = C + A * (zetaR * (C + D)) - A * zetaR * C + B * zetaR * D := by ring
    _ = C + A * 𝒵                      - A * zetaR * C + B * zetaR * D := by
      rw [hΛ, zetaR_mul_mangoldt]

noncomputable def vaughanA (U V : ℕ) : ArithmeticFunction ℝ :=
  arithCut U muR * arithCut V 𝒞                             

noncomputable def vaughanB (V : ℕ) : ArithmeticFunction ℝ :=
  zetaR * arithTail V 𝒞                             

theorem vaughan_identity_grouped (U V : ℕ) :
    𝒞                              =
      arithCut V 𝒞                              +
        arithCut U muR * 𝒵                      -
        vaughanA U V * zetaR + arithTail U muR * vaughanB V := by
  calc
    𝒞                              =
      arithCut V 𝒞                              +
        arithCut U muR * 𝒵                      -
        arithCut U muR * zetaR * arithCut V 𝒞                              +
        arithTail U muR * zetaR * arithTail V 𝒞                              :=
      vaughan_identity U V
    _ = _ := by unfold vaughanA vaughanB; ring

theorem vaughan_point (U V n : ℕ) :
    𝒞                              n =
      arithCut V 𝒞                              n +
        (arithCut U muR * 𝒵                     ) n -
        (vaughanA U V * zetaR) n + (arithTail U muR * vaughanB V) n := by
  exact congrArg (fun f : ArithmeticFunction ℝ => f n) (vaughan_identity_grouped U V)

theorem abs_muR_le_one (n : ℕ) : |muR n| ≤ 1 := by
  change |(𝔊                          n : ℝ)| ≤ 1
  exact_mod_cast 𝕱                                     (n := n)

theorem abs_arithCut_muR_le_one (U n : ℕ) : |arithCut U muR n| ≤ 1 := by
  rw [arithCut_apply]
  split_ifs
  · exact abs_muR_le_one n
  · simp

theorem abs_arithTail_muR_le_one (U n : ℕ) : |arithTail U muR n| ≤ 1 := by
  rw [arithTail_apply]
  split_ifs
  · exact abs_muR_le_one n
  · simp

theorem arithCut_mangoldt_nonneg (V n : ℕ) :
    0 ≤ arithCut V 𝒞                              n := by
  rw [arithCut_apply]
  split_ifs
  · exact 𝓁                                    
  · exact le_rfl

theorem arithTail_mangoldt_nonneg (V n : ℕ) :
    0 ≤ arithTail V 𝒞                              n := by
  rw [arithTail_apply]
  split_ifs
  · exact 𝓁                                    
  · exact le_rfl

theorem arithCut_mangoldt_le (V n : ℕ) :
    arithCut V 𝒞                              n ≤ 𝒞                              n := by
  rw [arithCut_apply]
  split_ifs
  · exact le_rfl
  · exact 𝓁                                    

theorem arithTail_mangoldt_le (V n : ℕ) :
    arithTail V 𝒞                              n ≤ 𝒞                              n := by
  rw [arithTail_apply]
  split_ifs
  · exact le_rfl
  · exact 𝓁                                    

theorem vaughanA_eq_zero (U V n : ℕ) (hn : U * V < n) : vaughanA U V n = 0 := by
  rw [vaughanA, 𝓣                           ]
  apply 𝕆                 
  intro d hd
  have he : d.1 * d.2 = n := (𝓈.mp                            hd).1
  by_cases ha : d.1 ≤ U
  · have hb : ¬d.2 ≤ V := by
      intro hb
      have h := 𝕺              ha hb
      rw [he] at h
      exact hn.not_ge h
    simp [arithCut, ha, hb]
  · simp [arithCut, ha]

theorem abs_vaughanA_le_log (U V n : ℕ) : |vaughanA U V n| ≤ 𝒪        n := by
  rw [vaughanA, mul_comm, 𝓣                           ]
  rw [Nat.sum_divisorsAntidiagonal (fun a b =>
    arithCut V 𝒞                              a * arithCut U muR b)]
  calc
    |∑ d ∈ n.divisors,
      arithCut V 𝒞                              d * arithCut U muR (n / d)| ≤
        ∑ d ∈ n.divisors,
          |arithCut V 𝒞                              d * arithCut U muR (n / d)| :=
      ğ                         _ _
    _ ≤ ∑ d ∈ n.divisors, 𝒞                              d := by
      apply 𝒯                
      intro d hd
      rw [abs_mul, abs_of_nonneg (arithCut_mangoldt_nonneg V d)]
      calc
        arithCut V 𝒞                              d * |arithCut U muR (n / d)| ≤
          arithCut V 𝒞                              d * 1 :=
          mul_le_mul_of_nonneg_left (abs_arithCut_muR_le_one U (n / d))
            (arithCut_mangoldt_nonneg V d)
        _ ≤ 𝒞                              d := by
          rw [mul_one]
          exact arithCut_mangoldt_le V d
    _ = 𝒪        n := 𝔀                                 

theorem vaughanB_apply (V n : ℕ) : vaughanB V n =
    ∑ d ∈ n.divisors, arithTail V 𝒞                              d := by
  exact 𝕯                                    

theorem vaughanB_nonneg (V n : ℕ) : 0 ≤ vaughanB V n := by
  rw [vaughanB_apply]
  exact 𝒾                 fun d _ => arithTail_mangoldt_nonneg V d

theorem vaughanB_le_log (V n : ℕ) : vaughanB V n ≤ 𝒪        n := by
  rw [vaughanB_apply, ← 𝔀                                 ]
  exact 𝒯                 fun d _ => arithTail_mangoldt_le V d

theorem vaughanB_eq_zero (V n : ℕ) (hn : n ≤ V) : vaughanB V n = 0 := by
  rw [vaughanB_apply]
  apply 𝕆                 
  intro d hd
  obtain ⟨hdvd, hn0⟩ := 𝓎.mp                hd
  have hdle : d ≤ n := 𝓏             (𝒻                  hn0) hdvd
  rw [arithTail_apply, if_neg (𝔚                (hdle.trans hn))]

theorem vaughan_weighted_sum (U V N : ℕ) (w : ℕ → ℂ) :
    (∑ n ∈ 𝒦          1 N, (𝒞                              n : ℂ) * w n) =
      (∑ n ∈ 𝒦          1 N, (arithCut V 𝒞                              n : ℂ) * w n) +
      (∑ n ∈ 𝒦          1 N, ((arithCut U muR * 𝒵                     ) n : ℂ) * w n) -
      (∑ n ∈ 𝒦          1 N, ((vaughanA U V * zetaR) n : ℂ) * w n) +
      (∑ n ∈ 𝒦          1 N, ((arithTail U muR * vaughanB V) n : ℂ) * w n) := by
  calc
    _ = ∑ n ∈ 𝒦          1 N,
      ((arithCut V 𝒞                              n +
        (arithCut U muR * 𝒵                     ) n -
        (vaughanA U V * zetaR) n + (arithTail U muR * vaughanB V) n : ℝ) : ℂ) * w n := by
      apply 𝒩                rfl
      intro n hn
      rw [← vaughan_point U V n]
    _ = _ := by
      simp only [𝖑                 , 𝖎                 , add_mul, sub_mul,
        𝓫                     , 𝔪                     ]

end P259


/- VaughanExtra -/

open scoped BigOperators
open Finset

namespace P259

/-- Reindex a finite collection of positive divisor pairs as a hyperbolic region.
The lower limits of one keep all natural-number divisions away from zero. -/
theorem sum_divisorsAntidiagonal_hyperbola {R : Type*} [AddCommMonoid R]
    (N : ℕ) (F : ℕ → ℕ → R) :
    (∑ k ∈ 𝒦          1 N, ∑ p ∈ k.divisorsAntidiagonal, F p.1 p.2) =
      ∑ d ∈ 𝒦          1 N, ∑ m ∈ 𝒦          1 (N / d), F d m := by
  classical
  calc
    _ = ∑ x ∈ (𝒦          1 N).sigma (fun k => k.divisorsAntidiagonal),
        F x.2.1 x.2.2 := ā                 (𝒦          1 N)
          (fun k => k.divisorsAntidiagonal) (fun _ p => F p.1 p.2)
    _ = ∑ y ∈ (𝒦          1 N).sigma (fun d => 𝒦          1 (N / d)),
        F y.1 y.2 := by
      refine Č              
        (fun x _ => (⟨x.2.1, x.2.2⟩ : Σ _d : ℕ, ℕ))
        (fun y _ => (⟨y.1 * y.2, (y.1, y.2)⟩ : Σ _k : ℕ, ℕ × ℕ))
        ?_ ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hk, hp⟩ := 𝓗.mp                hx
        obtain ⟨hk1, hkN⟩ := 𝒴.mp              hk
        have he : x.2.1 * x.2.2 = x.1 :=
          (𝓈.mp                            hp).1
        have hd : 0 < x.2.1 := 𝒻                 
          (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp)
        have hm : 0 < x.2.2 := 𝒻                 
          (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp)
        apply 𝓗.mpr               
        constructor
        · apply 𝒴.mpr             
          refine ⟨hd, ?_⟩
          calc
            x.2.1 ≤ x.2.1 * x.2.2 := 𝔲                       _ hm
            _ = x.1 := he
            _ ≤ N := hkN
        · apply 𝒴.mpr             
          refine ⟨hm, (𝓛                     hd).mpr ?_⟩
          calc
            x.2.2 * x.2.1 = x.2.1 * x.2.2 := 𝓑            _ _
            _ = x.1 := he
            _ ≤ N := hkN
      · intro y hy
        obtain ⟨hd, hm⟩ := 𝓗.mp                hy
        obtain ⟨hd1, hdN⟩ := 𝒴.mp              hd
        obtain ⟨hm1, hmN⟩ := 𝒴.mp              hm
        have hp : 0 < y.1 * y.2 := 𝓩           hd1 hm1
        have hle : y.1 * y.2 ≤ N := by
          rw [𝓑           ]
          exact (𝓛                     hd1).mp hmN
        apply 𝓗.mpr               
        exact ⟨𝒴.mpr              ⟨hp, hle⟩,
          𝓈.mpr                            ⟨rfl, 𝕿            hp⟩⟩
      · rintro ⟨k, a, b⟩ hx
        have he : a * b = k :=
          (𝓈.mp                            (𝓗.mp                hx).2).1
        subst k
        rfl
      · rintro ⟨d, m⟩ hy
        rfl
      · intro x hx
        rfl
    _ = _ := 𝕗                (𝒦          1 N)
      (fun d => 𝒦          1 (N / d)) (fun y => F y.1 y.2)

/-- The real-coefficient / complex-weight version used for the Möbius,
logarithm and von Mangoldt coefficients in exponential sums. -/
theorem weighted_real_convolution_hyperbola
    (N : ℕ) (f g : ArithmeticFunction ℝ) (w : ℕ → ℂ) :
    (∑ k ∈ 𝒦          1 N, ((f * g) k : ℂ) * w k) =
      ∑ d ∈ 𝒦          1 N, ∑ m ∈ 𝒦          1 (N / d),
        (f d : ℂ) * (g m : ℂ) * w (d * m) := by
  calc
    _ = ∑ k ∈ 𝒦          1 N, ∑ p ∈ k.divisorsAntidiagonal,
        (f p.1 : ℂ) * (g p.2 : ℂ) * w (p.1 * p.2) := by
      apply 𝒩                rfl
      intro k hk
      rw [𝓣                           , 𝕂                 , 𝓆             ]
      apply 𝒩                rfl
      intro p hp
      rw [𝖐                 , (𝓈.mp                            hp).1]
    _ = _ := sum_divisorsAntidiagonal_hyperbola N
      (fun d m => (f d : ℂ) * (g m : ℂ) * w (d * m))

theorem weighted_real_convolution_hyperbola_factored
    (N : ℕ) (f g : ArithmeticFunction ℝ) (w : ℕ → ℂ) :
    (∑ k ∈ 𝒦          1 N, ((f * g) k : ℂ) * w k) =
      ∑ d ∈ 𝒦          1 N, (f d : ℂ) *
        ∑ m ∈ 𝒦          1 (N / d), (g m : ℂ) * w (d * m) := by
  rw [weighted_real_convolution_hyperbola]
  simp only [𝒰             , mul_assoc]

end P259


/- Parameters -/

open scoped BigOperators

namespace P259

/-- Compatible positive savings, chosen once for all three analytic inputs. -/
structure DecimalBounds (c η : ℝ) : Prop where
  c_pos : 0 < c
  c_small : c < 1 / 100
  eta_pos : 0 < η
  eta_small : η < 1 / 2
  c_eta : c ≤ (1 - 2 * η) / 8
  fourier : ∀ (L : ℕ) (a : ℤ),
    ‖decimalFourier L a‖ ≤ 10 * (10 : ℝ) ^ (-c * L)
  fibre : ∀ δ L k a : ℕ, k ∣ 10 ^ L → ¬10 ∣ k →
    fourierFibre (δ + L) (k * 10 ^ δ) a ≤
      ((10 : ℝ) ^ L / (k : ℝ)) ^ η * ‖decimalFourier δ a‖
  progression : ∀ L m t : ℕ, 0 < m → m * t ≤ 10 ^ L →
    ‖∑ n ∈ 𝒜            (t + 1), parityChar (m * n)‖ ≤
      100 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L)
  typeI : ∀ L m t : ℕ, 0 < m → m * t ≤ 10 ^ L →
    ‖∑ n ∈ 𝒜            t, (𝒪        n : ℂ) * parityChar (m * n)‖ ≤
      200 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L) * 𝒪        ((10 : ℝ) ^ L)

lemma exists_decimalBounds : ∃ c η : ℝ, DecimalBounds c η := by
  obtain ⟨η, hη0, hηsmall, hfibre⟩ := exists_fourierFibre_bound
  obtain ⟨cF, hcF, hcFsmall, hF⟩ := exists_decimalFourier_saving
  obtain ⟨cI, hcI, hcIsmall, hI⟩ := exists_typeI_saving
  obtain ⟨r, hr1, hr10, hprog⟩ := exists_progression_inclusive_base
  obtain ⟨cP, hcP, hcPsmall, hP⟩ := exists_decimal_saving hr1 hr10
  let c := min cF (min cI (min cP ((1 - 2 * η) / 8)))
  have hcpos : 0 < c := lt_min hcF (lt_min hcI (lt_min hcP (by linarith)))
  have hcFc : c ≤ cF := min_le_left _ _
  have hcIc : c ≤ cI := (min_le_right _ _).trans (min_le_left _ _)
  have hcPc : c ≤ cP :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcη : c ≤ (1 - 2 * η) / 8 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨c, η, ⟨hcpos, hcFc.trans_lt hcFsmall, hη0, hηsmall, hcη,
    hF c hcFc, hfibre, ?_, ?_⟩⟩
  · intro L m t hm hmt
    exact (hprog L m t hm hmt).trans
      (mul_le_mul_of_nonneg_left (hP c hcPc L) (by positivity))
  · intro L m t hm hmt
    exact (hI c hcIc L m t hm hmt).2

lemma DecimalBounds.weighted_kernel {c η : ℝ} (h : DecimalBounds c η)
    {M : ℝ} (hM : 0 ≤ M) {L A : ℕ} (hL : 0 < L) (hA : A.Coprime (10 ^ L)) :
    (∑ a ∈ 𝒜            (10 ^ L), ‖decimalFourier L a‖ ^ 2 *
      cyclicKernel M (10 ^ L) (A * a)) ≤
        401 * (10 : ℝ) ^ ((1 - c) * L) :=
  decimalFourier_weighted_kernel_bound h.c_pos.le hM h.fourier hL hA

end P259

/- PositiveIntervals.lean -/

open scoped BigOperators

namespace P259

lemma sum_Icc_one_eq_range {A : Type*} [AddCommMonoid A] (N : ℕ) (f : ℕ → A) :
    (∑ n ∈ 𝒦          1 N, f n) = ∑ i ∈ 𝒜            N, f (1 + i) := by
  have hI : 𝒦          1 N = 𝕾          1 (N + 1) := by
    ext n
    simp only [𝒴             , 𝕧             ]
    omega
  rw [hI, č                          , 𝕠                 ]

lemma sum_range_succ_eq_zero_add_Icc {A : Type*} [AddCommMonoid A]
    (N : ℕ) (f : ℕ → A) :
    (∑ n ∈ 𝒜            (N + 1), f n) = f 0 + ∑ n ∈ 𝒦          1 N, f n := by
  rw [sum_Icc_one_eq_range, Ă                     ]
  simp only [𝓭           , add_comm]

lemma log_nat_le_decimal {L n : ℕ} (hn : n ≤ 10 ^ L) :
    𝒪        n ≤ 𝒪        ((10 : ℝ) ^ L) := by
  by_cases hn0 : n = 0
  · subst n
    simpa only [𝓳            , 𝔧            ] using
      𝓓               (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10))
  · apply 𝕵               (by exact_mod_cast 𝒻                  hn0)
    exact_mod_cast hn

lemma norm_sum_supported_Icc_le (N U : ℕ) (f : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ n ∈ 𝒦          1 N, ‖f n‖ ≤ B)
    (hs : ∀ n ∈ 𝒦          1 N, U < n → f n = 0) :
    ‖∑ n ∈ 𝒦          1 N, f n‖ ≤ (U : ℝ) * B := by
  have hsub : 𝒦          1 (min N U) ⊆ 𝒦          1 N := by
    intro n hn
    obtain ⟨hn1, hnm⟩ := 𝒴.mp              hn
    exact 𝒴.mpr              ⟨hn1, hnm.trans (min_le_left _ _)⟩
  have he : (∑ n ∈ 𝒦          1 (min N U), f n) =
      ∑ n ∈ 𝒦          1 N, f n := by
    apply 𝕕                 hsub
    intro n hn hnot
    apply hs n hn
    have hN := 𝒴.mp              hn
    simp only [𝒴             , le_min_iff, not_and, not_le] at hnot
    omega
  rw [← he]
  calc
    _ ≤ ∑ n ∈ 𝒦          1 (min N U), B :=
      (norm_sum_le _ _).trans (𝒯                 (fun n hn => hf n (hsub hn)))
    _ = (min N U : ℕ) * B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right N U) hB

end P259


/- TypeIIDefs.lean -/

open scoped BigOperators

namespace P259

noncomputable def fourierS3 (ell δ k r : ℕ) (M : ℝ) : ℝ :=
  ∑ a ∈ 𝒜            (k * 10 ^ δ), ‖decimalFourier δ a‖ ^ 2 *
    cyclicKernel M (10 ^ ell) (cyclicDist (k * 10 ^ δ) (a * r))

noncomputable def fourierKernelSum (ell M r : ℕ) : ℝ :=
  ∑ h₁ ∈ 𝒜            (10 ^ ell), ∑ h₂ ∈ 𝒜            (10 ^ ell),
    ‖decimalFourier ell h₁‖ * ‖decimalFourier ell h₂‖ *
      ∑ n ∈ 𝒜            (10 ^ ell),
        cyclicKernel M (10 ^ ell) ((h₁ + h₂) * n + h₁ * r)

noncomputable def truncatedCorrelationL1 (ell b M a N r : ℕ) : ℝ :=
  ∑ n ∈ 𝒜            N, ‖∑ m ∈ 𝒜            M,
    truncatedChar ell ((b + m) * (a + n + r)) *
      truncatedChar ell ((b + m) * (a + n))‖

lemma fourierKernelSum_nonneg (ell M r : ℕ) : 0 ≤ fourierKernelSum ell M r := by
  unfold fourierKernelSum
  exact 𝒾                 (fun a ha => 𝒾                 (fun b hb =>
    mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (𝒾                 (fun n hn => cyclicKernel_nonneg (𝒥               M) _ _))))

lemma truncatedCorrelationL1_period_bound (ell b M a N r : ℕ) :
    truncatedCorrelationL1 ell b M a N r ≤
      ((N / 10 ^ ell : ℕ) + 1 : ℝ) * fourierKernelSum ell M r := by
  exact sum_norm_truncated_correlation_period_le ell b M a N r

end P259


/- Grouping.lean -/

open scoped BigOperators

namespace P259

noncomputable def groupResidueMass (N d a : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ h ∈ 𝒜            N, if h % d = a % d then w h else 0

lemma group_sum_residue_classes (N d : ℕ) (hd : 0 < d) (f : ℕ → ℝ) :
    (∑ h ∈ 𝒜            N, f h) =
      ∑ a ∈ 𝒜            d, ∑ h ∈ 𝒜            N, if h % d = a then f h else 0 := by
  calc
    _ = ∑ h ∈ 𝒜            N, ∑ a ∈ 𝒜            d,
        if h % d = a then f h else 0 := by
      apply 𝒩                rfl
      intro h hh
      simp [𝓒          h hd]
    _ = _ := 𝓇              

lemma group_dvd_add_iff_mod (d a h₁ h₂ : ℕ) (ha : a < d) (hh : h₁ % d = a) :
    d ∣ h₁ + h₂ ↔ h₂ % d = (d - a) % d := by
  have hc : (h₁ : ZMod d) = (a : ZMod d) :=
    (𝔡                            _ _ _).mpr (by simpa [𝒽                ha] using hh)
  have hn : ((d - a : ℕ) : ZMod d) = -(a : ZMod d) := by
    rw [𝓢            ha.le, 𝕛                , zero_sub]
  rw [← 𝔨                       , 𝔓           , hc,
    ← 𝔡                           , hn]
  exact add_eq_zero_iff_eq_neg'

lemma group_pair_residues (N d : ℕ) (hd : 0 < d) (w W : ℕ → ℝ) :
    (∑ h₁ ∈ 𝒜            N, ∑ h₂ ∈ 𝒜            N,
      if d ∣ h₁ + h₂ then w h₁ * w h₂ * W (h₁ % d) else 0) =
      ∑ a ∈ 𝒜            d,
        groupResidueMass N d a w * groupResidueMass N d (d - a) w * W a := by
  rw [group_sum_residue_classes N d hd]
  apply 𝒩                rfl
  intro a ha
  have ha' := 𝒱.mp                ha
  calc
    _ = ∑ h₁ ∈ 𝒜            N,
        (if h₁ % d = a then w h₁ else 0) *
          groupResidueMass N d (d - a) w * W a := by
      apply 𝒩                rfl
      intro h₁ hh₁
      by_cases hh : h₁ % d = a
      · simp only [if_pos hh]
        unfold groupResidueMass
        rw [𝒰             , 𝓆             ]
        apply 𝒩                rfl
        intro h₂ hh₂
        simp only [group_dvd_add_iff_mod d a h₁ h₂ ha' hh, hh]
        split_ifs <;> ring
      · simp [hh]
    _ = _ := by
      rw [← 𝓆             , ← 𝓆             ]
      simp only [groupResidueMass, 𝒽                ha']

lemma group_cyclicDist_mod_mul (d h r : ℕ) :
    cyclicDist d ((h % d) * r) = cyclicDist d (h * r) := by
  unfold cyclicDist
  simp [𝖃          ]

lemma group_gcd_sum_le_divisors (Q : ℕ) (hQ : 0 < Q) (f : ℕ → ℕ → ℕ → ℝ)
    (hf : ∀ a b d, 0 ≤ f a b d) :
    (∑ a ∈ 𝒜            Q, ∑ b ∈ 𝒜            Q, f a b ((a + b).gcd Q)) ≤
      ∑ d ∈ Q.divisors, ∑ a ∈ 𝒜            Q, ∑ b ∈ 𝒜            Q,
        if d ∣ a + b then f a b d else 0 := by
  calc
    _ ≤ ∑ a ∈ 𝒜            Q, ∑ b ∈ 𝒜            Q,
        ∑ d ∈ Q.divisors, if d ∣ a + b then f a b d else 0 := by
      apply 𝒯                
      intro a ha
      apply 𝒯                
      intro b hb
      have hm : (a + b).gcd Q ∈ Q.divisors :=
        𝓎.mpr                ⟨𝓋                 _ _, hQ.ne'⟩
      have hs := Ď                   
        (f := fun d => if d ∣ a + b then f a b d else 0)
        (fun d hd => by split_ifs; exact hf a b d; exact le_rfl) hm
      simpa only [if_pos (𝓘                (a + b) Q)] using hs
    _ = _ := by
      calc
        _ = ∑ a ∈ 𝒜            Q, ∑ d ∈ Q.divisors,
            ∑ b ∈ 𝒜            Q, if d ∣ a + b then f a b d else 0 := by
          apply 𝒩                rfl
          intro a ha
          rw [𝓇              ]
        _ = _ := 𝓇              

lemma group_decimal_divisor_decomposition (ell d : ℕ) (hd : d ∣ 10 ^ ell) :
    ∃ δ ≤ ell, ∃ k ∈ unbalancedDecimalDivisors (ell - δ), d = k * 10 ^ δ := by
  induction ell generalizing d with
  | zero =>
      have he : d = 1 := Nat.dvd_one.mp (by simpa using hd)
      subst d
      refine ⟨0, le_rfl, 1, ?_, by simp⟩
      apply mem_unbalancedDecimalDivisors.mpr
      norm_num
  | succ ell ih =>
      by_cases hten : 10 ∣ d
      · obtain ⟨e, he⟩ := hten
        have hediv : e ∣ 10 ^ ell := by
          apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 10)
          simpa [he, pow_succ, 𝓑           ] using hd
        obtain ⟨δ, hδ, k, hk, hek⟩ := ih e hediv
        refine ⟨δ + 1, Nat.succ_le_succ hδ, k, ?_, ?_⟩
        · simpa only [Nat.add_sub_add_right] using hk
        · rw [he, hek, pow_succ]
          ring
      · refine ⟨0, 𝕍           _, d, ?_, by simp⟩
        exact mem_unbalancedDecimalDivisors.mpr ⟨by simpa using hd, hten⟩

lemma group_decimal_divisor_sum_le (ell : ℕ) (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) :
    (∑ d ∈ (10 ^ ell).divisors, f d) ≤
      ∑ δ ∈ 𝒜            (ell + 1),
        ∑ k ∈ unbalancedDecimalDivisors (ell - δ), f (k * 10 ^ δ) := by
  classical
  let s := (𝒜            (ell + 1)).sigma (fun δ => unbalancedDecimalDivisors (ell - δ))
  let p : (δ : ℕ) × ℕ → ℕ := fun t => t.2 * 10 ^ t.1
  have hs : (10 ^ ell).divisors ⊆ s.image p := by
    intro d hd
    obtain ⟨δ, hδ, k, hk, he⟩ :=
      group_decimal_divisor_decomposition ell d (𝓎.mp                hd).1
    exact ē.mpr                ⟨⟨δ, k⟩,
      𝓗.mpr                ⟨𝒱.mpr                (by change δ < ell + 1; omega), hk⟩, he.symm⟩
  calc
    _ ≤ ∑ d ∈ s.image p, f d :=
      𝓐                                     hs (fun d hd hnd => hf d)
    _ ≤ ∑ t ∈ s, f (p t) := ć                             (fun d hd => hf d)
    _ = _ := by simp only [s, p, 𝕗               ]

lemma group_norm_fourier_reflect (δ k a : ℕ) (ha : a ≤ k * 10 ^ δ) :
    ‖decimalFourier δ ((k * 10 ^ δ - a : ℕ) : ℤ)‖ = ‖decimalFourier δ a‖ := by
  have he : ((k * 10 ^ δ - a : ℕ) : ℤ) =
      -(a : ℤ) + (k : ℤ) * (10 : ℤ) ^ δ := by
    rw [𝓢            ha, 𝓬           , 𝓖           , 𝒶             ]
    ring
  rw [he, decimalFourier_periodic, norm_decimalFourier_neg]


lemma group_harmonic_nonneg (n : ℕ) : 0 ≤ (harmonic n : ℝ) := by
  simp only [harmonic, 𝔷           , 𝔸           , 𝔙               ]
  exact 𝒾                 (fun i hi => by positivity)

lemma group_harmonic_mono {m n : ℕ} (h : m ≤ n) :
    (harmonic m : ℝ) ≤ (harmonic n : ℝ) := by
  simp only [harmonic, 𝔷           , 𝔸           , 𝔙               ]
  exact 𝓐                                     (ď                 h)
    (fun i hi hni => by positivity)

noncomputable def groupFourierGcdSum (ell M r : ℕ) : ℝ :=
  ∑ a ∈ 𝒜            (10 ^ ell), ∑ b ∈ 𝒜            (10 ^ ell),
    ‖decimalFourier ell a‖ * ‖decimalFourier ell b‖ * ((a + b).gcd (10 ^ ell) : ℝ) *
      cyclicKernel M (10 ^ ell) (cyclicDist ((a + b).gcd (10 ^ ell)) (a * r))

noncomputable def groupFourierDivisorTerm (ell M r d : ℕ) : ℝ :=
  (d : ℝ) * ∑ a ∈ 𝒜            d,
    fourierFibre ell d a * fourierFibre ell d (d - a) *
      cyclicKernel M (10 ^ ell) (cyclicDist d (a * r))

lemma groupFourierDivisorTerm_nonneg (ell M r d : ℕ) :
    0 ≤ groupFourierDivisorTerm ell M r d := by
  unfold groupFourierDivisorTerm
  exact mul_nonneg (𝒥               _) (𝒾                 (fun a ha =>
    mul_nonneg (mul_nonneg (fourierFibre_nonneg _ _ _) (fourierFibre_nonneg _ _ _))
      (cyclicKernel_nonneg (𝒥               _) _ _)))

lemma fourierKernelSum_le_gcd (ell M r : ℕ) :
    fourierKernelSum ell M r ≤ 2 * groupFourierGcdSum ell M r +
      2 * (10 : ℝ) ^ ell * (harmonic (10 ^ ell) : ℝ) *
        (∑ a ∈ 𝒜            (10 ^ ell), ‖decimalFourier ell a‖) ^ 2 := by
  have hQ : 0 < (10 : ℕ) ^ ell := by positivity
  calc
    _ ≤ ∑ a ∈ 𝒜            (10 ^ ell), ∑ b ∈ 𝒜            (10 ^ ell),
        ‖decimalFourier ell a‖ * ‖decimalFourier ell b‖ *
          (2 * ((a + b).gcd (10 ^ ell) : ℝ) *
              cyclicKernel M (10 ^ ell) (cyclicDist ((a + b).gcd (10 ^ ell)) (a * r)) +
            2 * (10 : ℝ) ^ ell * (harmonic (10 ^ ell) : ℝ)) := by
      apply 𝒯                
      intro a ha
      apply 𝒯                
      intro b hb
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have hbnd := cyclicKernel_affine_full_period_bound (𝒥               M) hQ (a + b) (a * r)
      simp only [add_comm (a * r), 𝓖           , 𝒶             ] at hbnd
      apply hbnd.trans
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_left
        (group_harmonic_mono (𝓸               _ _)) (by positivity)
    _ = _ := by
      simp only [mul_add, 𝓫                     , groupFourierGcdSum, pow_two]
      simp only [𝒰             , 𝓆             ]
      congr 1
      all_goals
        apply 𝒩                rfl
        intro a ha
        apply 𝒩                rfl
        intro b hb
        ring

lemma groupFourierGcdSum_le_divisors (ell M r : ℕ) :
    groupFourierGcdSum ell M r ≤
      ∑ d ∈ (10 ^ ell).divisors, groupFourierDivisorTerm ell M r d := by
  have hg := group_gcd_sum_le_divisors (10 ^ ell) (by positivity)
    (fun a b d => ‖decimalFourier ell a‖ * ‖decimalFourier ell b‖ * (d : ℝ) *
      cyclicKernel M (10 ^ ell) (cyclicDist d (a * r)))
    (fun a b d => mul_nonneg
      (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (𝒥               _))
      (cyclicKernel_nonneg (𝒥               _) _ _))
  refine hg.trans_eq ?_
  apply 𝒩                rfl
  intro d hd
  have hdpos : 0 < d := 𝓲                     (𝓎.mp                hd).1 (by positivity)
  calc
    _ = (d : ℝ) * (∑ a ∈ 𝒜            (10 ^ ell), ∑ b ∈ 𝒜            (10 ^ ell),
        if d ∣ a + b then ‖decimalFourier ell a‖ * ‖decimalFourier ell b‖ *
          cyclicKernel M (10 ^ ell) (cyclicDist d ((a % d) * r)) else 0) := by
      simp only [𝒰             ]
      apply 𝒩                rfl
      intro a ha
      apply 𝒩                rfl
      intro b hb
      rw [group_cyclicDist_mod_mul]
      split_ifs <;> ring
    _ = _ := by
      rw [group_pair_residues (10 ^ ell) d hdpos
        (fun a => ‖decimalFourier ell a‖)
        (fun a => cyclicKernel M (10 ^ ell) (cyclicDist d (a * r)))]
      rfl

lemma group_fibre_weight_identity (δ L k : ℕ) (η : ℝ) (hk : 0 < k) :
    ((k * 10 ^ δ : ℕ) : ℝ) * (((10 : ℝ) ^ L / k) ^ η) ^ 2 =
      (10 : ℝ) ^ ((δ : ℝ) + 2 * η * L) * (k : ℝ) ^ (1 - 2 * η) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [𝓬           , 𝓖           , 𝒶             ,
    ← 𝒳                 (((10 : ℝ) ^ L / k) ^ η) 2,
    ← 𝔦             (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ L / k)]
  norm_num only [𝒶             ]
  rw [Ĵ             (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ L) hk'.le,
    ← 𝓍                     (by norm_num : (0 : ℝ) ≤ 10),
    𝔂             hk', 𝔏            , 𝒸             (by norm_num : (0 : ℝ) < 10),
    𝒳                ]
  rw [show (L : ℝ) * (η * 2) = 2 * η * L by ring,
    show η * 2 = 2 * η by ring]
  ring

lemma groupFourierDivisorTerm_le_S3 {c η : ℝ} (h : DecimalBounds c η)
    (ell δ k M r : ℕ) (hδ : δ ≤ ell)
    (hk : k ∈ unbalancedDecimalDivisors (ell - δ)) :
    groupFourierDivisorTerm ell M r (k * 10 ^ δ) ≤
      (10 : ℝ) ^ ((δ : ℝ) + 2 * η * ((ell - δ : ℕ) : ℝ)) *
        (k : ℝ) ^ (1 - 2 * η) * fourierS3 ell δ k r M := by
  obtain ⟨hkd, hk10⟩ := mem_unbalancedDecimalDivisors.mp hk
  have hkpos : 0 < k := 𝓲                     hkd (by positivity)
  have hell : δ + (ell - δ) = ell := 𝕦                 hδ
  have hf (a : ℕ) : fourierFibre ell (k * 10 ^ δ) a ≤
      ((10 : ℝ) ^ (ell - δ) / k) ^ η * ‖decimalFourier δ a‖ := by
    simpa only [hell] using h.fibre δ (ell - δ) k a hkd hk10
  have hcoef : 0 ≤ ((10 : ℝ) ^ (ell - δ) / k) ^ η :=
    𝒷                (by positivity) _
  unfold groupFourierDivisorTerm
  calc
    _ ≤ (k * 10 ^ δ : ℕ) *
        ∑ a ∈ 𝒜            (k * 10 ^ δ),
          (((10 : ℝ) ^ (ell - δ) / k) ^ η) ^ 2 *
            (‖decimalFourier δ a‖ ^ 2 *
              cyclicKernel M (10 ^ ell) (cyclicDist (k * 10 ^ δ) (a * r))) := by
      apply mul_le_mul_of_nonneg_left _ (𝒥               _)
      apply 𝒯                
      intro a ha
      have haref := group_norm_fourier_reflect δ k a (𝒱.mp                ha).le
      have hfneg := hf (k * 10 ^ δ - a)
      rw [haref] at hfneg
      have hp := mul_le_mul (hf a) hfneg (fourierFibre_nonneg _ _ _)
        (mul_nonneg hcoef (norm_nonneg _))
      have ht := mul_le_mul_of_nonneg_right hp
        (cyclicKernel_nonneg (𝒥               M) (10 ^ ell) (cyclicDist (k * 10 ^ δ) (a * r)))
      convert ht using 1 <;> ring
    _ = _ := by
      rw [← 𝒰             , ← mul_assoc, group_fibre_weight_identity δ (ell - δ) k η hkpos]
      rfl


lemma groupFourierGcdSum_le_uniformS3 {c η : ℝ} (h : DecimalBounds c η)
    (ell M r : ℕ) (B : ℕ → ℝ)
    (hB : ∀ δ ≤ ell, 0 ≤ B δ)
    (hS : ∀ δ ≤ ell, ∀ k ∈ unbalancedDecimalDivisors (ell - δ),
      fourierS3 ell δ k r M ≤ B δ) :
    groupFourierGcdSum ell M r ≤
      2 * (ell + 1 : ℝ) * (10 : ℝ) ^ ell *
        ∑ δ ∈ 𝒜            (ell + 1), (10 : ℝ) ^ (-2 * c * ((ell - δ : ℕ) : ℝ)) * B δ := by
  calc
    _ ≤ ∑ d ∈ (10 ^ ell).divisors, groupFourierDivisorTerm ell M r d :=
      groupFourierGcdSum_le_divisors ell M r
    _ ≤ ∑ δ ∈ 𝒜            (ell + 1),
        ∑ k ∈ unbalancedDecimalDivisors (ell - δ),
          groupFourierDivisorTerm ell M r (k * 10 ^ δ) :=
      group_decimal_divisor_sum_le ell _ (groupFourierDivisorTerm_nonneg ell M r)
    _ ≤ ∑ δ ∈ 𝒜            (ell + 1),
        2 * (ell + 1 : ℝ) * (10 : ℝ) ^ ell *
          ((10 : ℝ) ^ (-2 * c * ((ell - δ : ℕ) : ℝ)) * B δ) := by
      apply 𝒯                
      intro δ hδmem
      have hδ : δ ≤ ell := by simpa only [𝒱               , 𝔇              ] using hδmem
      have hBδ := hB δ hδ
      have hL : ((ell - δ : ℕ) : ℝ) ≤ ell := by exact_mod_cast 𝔑          ell δ
      have hexp : (δ : ℝ) + (ell - δ : ℕ) - 2 * c * (ell - δ : ℕ) =
          (ell : ℝ) + (-2 * c * (ell - δ : ℕ)) := by
        rw [𝓢            hδ]
        ring
      calc
        _ ≤ ∑ k ∈ unbalancedDecimalDivisors (ell - δ),
            (10 : ℝ) ^ ((δ : ℝ) + 2 * η * ((ell - δ : ℕ) : ℝ)) *
              (k : ℝ) ^ (1 - 2 * η) * fourierS3 ell δ k r M :=
          𝒯                 (fun k hk => groupFourierDivisorTerm_le_S3 h ell δ k M r hδ hk)
        _ ≤ ∑ k ∈ unbalancedDecimalDivisors (ell - δ),
            (10 : ℝ) ^ ((δ : ℝ) + 2 * η * ((ell - δ : ℕ) : ℝ)) *
              (k : ℝ) ^ (1 - 2 * η) * B δ := by
          apply 𝒯                
          intro k hk
          exact mul_le_mul_of_nonneg_left (hS δ hδ k hk)
            (mul_nonneg (𝒷                (by norm_num) _)
              (𝒷                (𝒥               _) _))
        _ = ((10 : ℝ) ^ ((δ : ℝ) + 2 * η * ((ell - δ : ℕ) : ℝ)) *
              ∑ k ∈ unbalancedDecimalDivisors (ell - δ), (k : ℝ) ^ (1 - 2 * η)) * B δ := by
          rw [𝒰             , 𝓆             ]
        _ ≤ (2 * ((ell - δ : ℕ) + 1 : ℝ) *
              (10 : ℝ) ^ ((δ : ℝ) + (ell - δ : ℕ) - 2 * c * (ell - δ : ℕ))) * B δ :=
          mul_le_mul_of_nonneg_right
            (weighted_unbalancedDecimalDivisors_saving δ (ell - δ) η c h.eta_small.le h.c_eta) hBδ
        _ ≤ (2 * (ell + 1 : ℝ) *
              (10 : ℝ) ^ ((δ : ℝ) + (ell - δ : ℕ) - 2 * c * (ell - δ : ℕ))) * B δ := by
          apply mul_le_mul_of_nonneg_right _ hBδ
          apply mul_le_mul_of_nonneg_right _ (𝒷                (by norm_num) _)
          nlinarith
        _ = _ := by
          rw [hexp, 𝒸             (by norm_num : (0 : ℝ) < 10), 𝒳                ]
          ring
    _ = _ := by rw [𝒰             ]

lemma group_fourierL1_le {c η : ℝ} (h : DecimalBounds c η) (ell : ℕ) :
    (∑ a ∈ 𝒜            (10 ^ ell), ‖decimalFourier ell a‖) ≤
      (10 : ℝ) ^ (η * ell) := by
  have hf := h.fibre 0 ell 1 0 (one_dvd _) (by norm_num)
  simpa [fourierFibre, 𝕎          , ← 𝓍                     (by norm_num : (0 : ℝ) ≤ 10),
    mul_comm (ell : ℝ) η] using hf

lemma group_fourierL1_error_le {c η : ℝ} (h : DecimalBounds c η) (ell : ℕ) :
    2 * (10 : ℝ) ^ ell * (harmonic (10 ^ ell) : ℝ) *
        (∑ a ∈ 𝒜            (10 ^ ell), ‖decimalFourier ell a‖) ^ 2 ≤
      2 * (harmonic (10 ^ ell) : ℝ) * (10 : ℝ) ^ ((2 - c) * ell) := by
  have hs := group_fourierL1_le h ell
  have hs0 : 0 ≤ ∑ a ∈ 𝒜            (10 ^ ell), ‖decimalFourier ell a‖ :=
    𝒾                 (fun a ha => norm_nonneg _)
  have hs2 : (∑ a ∈ 𝒜            (10 ^ ell), ‖decimalFourier ell a‖) ^ 2 ≤
      ((10 : ℝ) ^ (η * ell)) ^ 2 := pow_le_pow_left₀ hs0 hs 2
  calc
    _ ≤ 2 * (10 : ℝ) ^ ell * (harmonic (10 ^ ell) : ℝ) *
        ((10 : ℝ) ^ (η * ell)) ^ 2 :=
      mul_le_mul_of_nonneg_left hs2
        (mul_nonneg (by positivity) (group_harmonic_nonneg _))
    _ = 2 * (harmonic (10 ^ ell) : ℝ) * (10 : ℝ) ^ ((1 + 2 * η) * ell) := by
      rw [← 𝒳                 ((10 : ℝ) ^ (η * ell)) 2,
        ← 𝔦             (by norm_num : (0 : ℝ) ≤ 10)]
      norm_num only [𝒶             ]
      calc
        _ = 2 * (harmonic (10 ^ ell) : ℝ) *
            ((10 : ℝ) ^ ell * (10 : ℝ) ^ (η * ell * 2)) := by ring
        _ = _ := by
          rw [← 𝒳                 (10 : ℝ) ell,
            ← 𝒸             (by norm_num : (0 : ℝ) < 10)]
          congr 2
          ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (group_harmonic_nonneg _))
      apply 𝒬                                (by norm_num : (1 : ℝ) ≤ 10)
      apply mul_le_mul_of_nonneg_right _ (𝒥               ell)
      have hc := h.c_eta
      have hp := h.c_pos
      linarith

lemma fourierKernelSum_le_uniformS3 {c η : ℝ} (h : DecimalBounds c η)
    (ell M r : ℕ) (B : ℕ → ℝ)
    (hB : ∀ δ ≤ ell, 0 ≤ B δ)
    (hS : ∀ δ ≤ ell, ∀ k ∈ unbalancedDecimalDivisors (ell - δ),
      fourierS3 ell δ k r M ≤ B δ) :
    fourierKernelSum ell M r ≤
      4 * (ell + 1 : ℝ) * (10 : ℝ) ^ ell *
        (∑ δ ∈ 𝒜            (ell + 1), (10 : ℝ) ^ (-2 * c * ((ell - δ : ℕ) : ℝ)) * B δ) +
      2 * (harmonic (10 ^ ell) : ℝ) * (10 : ℝ) ^ ((2 - c) * ell) := by
  have hg := groupFourierGcdSum_le_uniformS3 h ell M r B hB hS
  have he := group_fourierL1_error_le h ell
  have hraw := fourierKernelSum_le_gcd ell M r
  nlinarith

end P259


/- S3.lean -/

open Finset
open scoped BigOperators

namespace P259

lemma norm_decimalFourier_succ_le (j : ℕ) (a : ℤ) :
    ‖decimalFourier (j + 1) a‖ ≤ ‖decimalFourier j a‖ := by
  rw [decimalFourier_succ, norm_mul, norm_div]
  norm_num only [𝕃                 ]
  have hd : ‖digitMask (decimalRoot (j + 1) a)‖ / 10 ≤ 1 := by
    have h := norm_digitMask_le_ten (norm_decimalRoot (j + 1) a)
    linarith
  exact (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans_eq (one_mul _)

lemma norm_decimalFourier_antitone (a : ℤ) :
    Antitone (fun j : ℕ => ‖decimalFourier j a‖) :=
  antitone_nat_of_succ_le (fun j => norm_decimalFourier_succ_le j a)

lemma cyclicKernel_block_progression {B H : ℕ} (hB : 0 < B) (hH : 0 < H)
    {T : ℝ} (hT : 0 ≤ T) (r b : ℕ) :
    (∑ i ∈ range H, cyclicKernel T (B * H) (b + (B * r) * i)) ≤
      2 * (r.gcd H : ℝ) * cyclicKernel T (B * H) (cyclicDist (B * r.gcd H) b) +
        2 * H * (harmonic (H / r.gcd H) : ℝ) := by
  have hg : 0 < r.gcd H := 𝓥                        r hH
  have hdiv : r.gcd H ∣ H := 𝓋                 r H
  have hq : 0 < B * H := 𝓩           hB hH
  have hperiod : (B * H) / (B * r).gcd (B * H) = H / r.gcd H := by
    rw [𝔅               , 𝕒                    _ _ hB]
  have hp := cyclicKernel_progression_periodic T hq (B * r) b
  rw [hperiod] at hp
  have he := sum_periodic_range_mul
    (fun i => cyclicKernel T (B * H) (b + (B * r) * i)) hp (r.gcd H)
  rw [𝓂                   hdiv] at he
  have hb := cyclicKernel_progression_bound hT hq (B * r) b
  rw [hperiod, 𝔅               ] at hb
  rw [he]
  refine (mul_le_mul_of_nonneg_left hb (𝒥               _)).trans_eq ?_
  have hmul : (r.gcd H : ℝ) * ((H / r.gcd H : ℕ) : ℝ) = H := by
    exact_mod_cast 𝓂                   hdiv
  calc
    _ = 2 * (r.gcd H : ℝ) * cyclicKernel T (B * H) (cyclicDist (B * r.gcd H) b) +
        2 * ((r.gcd H : ℝ) * ((H / r.gcd H : ℕ) : ℝ)) *
          (harmonic (H / r.gcd H) : ℝ) := by ring
    _ = _ := by rw [hmul]

lemma cyclicKernel_gcd_rescale {B H r : ℕ} (hB : 0 < B) (hH : 0 < H)
    (T : ℝ) (a : ℕ) :
    (r.gcd H : ℝ) * cyclicKernel T (B * H) (cyclicDist (B * r.gcd H) (a * r)) =
      (H : ℝ) * cyclicKernel (T * r.gcd H / H) B (a * (r / r.gcd H)) := by
  have hg : 0 < r.gcd H := 𝓥                        r hH
  have hgd : r.gcd H ∣ H := 𝓋                 r H
  have hgr : r.gcd H ∣ r := 𝓘                r H
  have hgle : r.gcd H ≤ H := 𝓏             hH hgd
  have hBr : 0 < B * r.gcd H := 𝓩           hB hg
  have hBrle : B * r.gcd H ≤ B * H := 𝓌                   B hgle
  rw [cyclicKernel_rescale hBr hBrle]
  have he : a * r = r.gcd H * (a * (r / r.gcd H)) := by
    calc
      a * r = a * (r.gcd H * (r / r.gcd H)) := by rw [𝓂                   hgr]
      _ = _ := by ring
  have hcap : T * (B * r.gcd H : ℕ) / (B * H : ℕ) = T * r.gcd H / H := by
    have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
    push_cast
    field_simp
  rw [hcap, he, 𝓑            B (r.gcd H), cyclicKernel_scale hg]
  have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have hg0 : (r.gcd H : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  push_cast
  field_simp

lemma fourierS3_split {ell j H r : ℕ} {M : ℝ} (hH : 0 < H)
    (hdQ : H * 10 ^ j ≤ 10 ^ ell) :
    fourierS3 ell j H r M =
      ((10 : ℝ) ^ ell / (H * 10 ^ j : ℕ)) *
        ∑ a ∈ range (10 ^ j), ‖decimalFourier j a‖ ^ 2 *
          ∑ i ∈ range H, cyclicKernel (M * (H * 10 ^ j : ℕ) / (10 : ℝ) ^ ell)
            (10 ^ j * H) (a * r + (10 ^ j * r) * i) := by
  have hd : 0 < H * 10 ^ j := 𝓩           hH (by positivity)
  unfold fourierS3
  simp_rw [cyclicKernel_rescale hd hdQ]
  rw [mul_comm H (10 ^ j), sum_blocks, sum_comm]
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro a ha
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hf : decimalFourier j ((10 : ℤ) ^ j * (i : ℤ) + (a : ℤ)) = decimalFourier j a := by
    rw [add_comm, mul_comm ((10 : ℤ) ^ j) (i : ℤ), decimalFourier_periodic]
  rw [hf]
  have he : (10 ^ j * i + a) * r = a * r + (10 ^ j * r) * i := by ring
  rw [he]
  ring

/-- The exact progression reduction common to the small- and large-delta estimates. -/
lemma fourierS3_progression {ell j H r : ℕ} {M : ℝ} (hM : 0 ≤ M) (hH : 0 < H)
    (hdQ : H * 10 ^ j ≤ 10 ^ ell) :
    fourierS3 ell j H r M ≤
      (2 * (10 : ℝ) ^ ell / (10 : ℝ) ^ j) *
        ((∑ a ∈ range (10 ^ j), ‖decimalFourier j a‖ ^ 2 *
          cyclicKernel (M * r.gcd H * (10 : ℝ) ^ j / (10 : ℝ) ^ ell)
            (10 ^ j) (a * (r / r.gcd H))) + (harmonic (H / r.gcd H) : ℝ)) := by
  have hB : 0 < (10 : ℕ) ^ j := by positivity
  have hQ : (0 : ℝ) < (10 : ℝ) ^ ell := by positivity
  let T : ℝ := M * (H * 10 ^ j : ℕ) / (10 : ℝ) ^ ell
  have hT : 0 ≤ T := by dsimp [T]; positivity
  rw [fourierS3_split hH hdQ]
  have hbound (a : ℕ) :
      (∑ i ∈ range H, cyclicKernel T (10 ^ j * H) (a * r + (10 ^ j * r) * i)) ≤
        2 * H * cyclicKernel (M * r.gcd H * (10 : ℝ) ^ j / (10 : ℝ) ^ ell)
          (10 ^ j) (a * (r / r.gcd H)) + 2 * H * (harmonic (H / r.gcd H) : ℝ) := by
    have h := cyclicKernel_block_progression hB hH hT r (a * r)
    rw [mul_assoc 2 (r.gcd H : ℝ), cyclicKernel_gcd_rescale hB hH] at h
    have he : T * r.gcd H / H = M * r.gcd H * (10 : ℝ) ^ j / (10 : ℝ) ^ ell := by
      have hH0 : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
      dsimp [T]
      push_cast
      field_simp
    simpa only [he, mul_assoc] using h
  have hs := sum_le_sum (fun a (ha : a ∈ range (10 ^ j)) =>
    mul_le_mul_of_nonneg_left (hbound a) (sq_nonneg (‖decimalFourier j a‖)))
  refine (mul_le_mul_of_nonneg_left hs (by positivity :
    0 ≤ (10 : ℝ) ^ ell / (H * 10 ^ j : ℕ))).trans_eq ?_
  simp_rw [mul_add, sum_add_distrib]
  have hfirst :
      (∑ a ∈ range (10 ^ j), ‖decimalFourier j a‖ ^ 2 *
        (2 * H * cyclicKernel (M * r.gcd H * (10 : ℝ) ^ j / (10 : ℝ) ^ ell)
          (10 ^ j) (a * (r / r.gcd H)))) =
      2 * H * ∑ a ∈ range (10 ^ j), ‖decimalFourier j a‖ ^ 2 *
        cyclicKernel (M * r.gcd H * (10 : ℝ) ^ j / (10 : ℝ) ^ ell)
          (10 ^ j) (a * (r / r.gcd H)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro a ha
    ring
  rw [hfirst, ← sum_mul, decimalFourier_parseval, one_mul]
  have hH0 : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  push_cast
  field_simp

lemma fourierS3_small_raw {ell δ k r : ℕ} {M : ℝ} (hM : 0 ≤ M) (hk : 0 < k)
    (hdQ : k * 10 ^ δ ≤ 10 ^ ell) :
    fourierS3 ell δ k r M ≤ 2 * r.gcd k * M +
      2 * ((10 : ℝ) ^ ell / (10 : ℝ) ^ δ) * (harmonic (k / r.gcd k) : ℝ) := by
  have h := fourierS3_progression (r := r) hM hk hdQ
  have hs : (∑ a ∈ range (10 ^ δ), ‖decimalFourier δ a‖ ^ 2 *
      cyclicKernel (M * r.gcd k * (10 : ℝ) ^ δ / (10 : ℝ) ^ ell)
        (10 ^ δ) (a * (r / r.gcd k))) ≤
      M * r.gcd k * (10 : ℝ) ^ δ / (10 : ℝ) ^ ell := by
    calc
      _ ≤ ∑ a ∈ range (10 ^ δ), ‖decimalFourier δ a‖ ^ 2 *
          (M * r.gcd k * (10 : ℝ) ^ δ / (10 : ℝ) ^ ell) := by
        exact sum_le_sum (fun a ha => mul_le_mul_of_nonneg_left
          (cyclicKernel_le_cap _ _ _) (sq_nonneg _))
      _ = _ := by rw [← sum_mul, decimalFourier_parseval, one_mul]
  refine (h.trans (mul_le_mul_of_nonneg_left (add_le_add hs le_rfl) (by positivity))).trans_eq ?_
  field_simp

lemma s3_harmonic_nonneg (n : ℕ) : (0 : ℝ) ≤ harmonic n := by
  unfold harmonic
  push_cast
  exact sum_nonneg (fun i hi => by positivity)

lemma s3_harmonic_mono : Monotone (fun n : ℕ => (harmonic n : ℝ)) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [harmonic_succ, Rat.cast_add]
  exact le_add_of_nonneg_right (by positivity)

lemma s3_decimal_divisor_le {ell δ k : ℕ} (hδ : δ ≤ ell) (hk : k ∣ 10 ^ (ell - δ)) :
    k * 10 ^ δ ≤ 10 ^ ell := by
  have hdiv : k * 10 ^ δ ∣ 10 ^ ell := by
    have h := Nat.mul_dvd_mul hk (dvd_refl (10 ^ δ))
    rwa [← pow_add, 𝕝                  hδ] at h
  exact 𝓏             (by positivity) hdiv

lemma fourierS3_small {ell μ ρ δ k r : ℕ} {M : ℝ}
    (hM : 0 ≤ M) (hMμ : M ≤ (10 : ℝ) ^ μ) (hell : ell = μ + 2 * ρ)
    (hr : 0 < r) (hrρ : r < 10 ^ ρ) (hδ : δ ≤ ell) (hkd : k ∣ 10 ^ (ell - δ)) :
    fourierS3 ell δ k r M ≤ 2 * (10 : ℝ) ^ ell * (1 + (harmonic (10 ^ ell) : ℝ)) := by
  have hk : 0 < k := 𝓲                     hkd (by positivity)
  have hdQ := s3_decimal_divisor_le hδ hkd
  have hg : (r.gcd k : ℝ) ≤ (10 : ℝ) ^ ρ := by
    exact_mod_cast (𝓏             hr (𝓘                r k)).trans hrρ.le
  have hpow : (10 : ℝ) ^ ρ * (10 : ℝ) ^ μ ≤ (10 : ℝ) ^ ell := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hgm : (r.gcd k : ℝ) * M ≤ (10 : ℝ) ^ ell :=
    (mul_le_mul hg hMμ hM (by positivity)).trans hpow
  have hkQ : k ≤ 10 ^ ell := by
    calc
      k = k * 1 := by simp
      _ ≤ k * 10 ^ δ := 𝓌                   _ (one_le_pow₀ (by norm_num))
      _ ≤ _ := hdQ
  have hh : (harmonic (k / r.gcd k) : ℝ) ≤ harmonic (10 ^ ell) :=
    s3_harmonic_mono ((𝓸               k _).trans hkQ)
  have hQdiv : (10 : ℝ) ^ ell / (10 : ℝ) ^ δ ≤ (10 : ℝ) ^ ell :=
    div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  have hprod : ((10 : ℝ) ^ ell / (10 : ℝ) ^ δ) * (harmonic (k / r.gcd k) : ℝ) ≤
      (10 : ℝ) ^ ell * (harmonic (10 ^ ell) : ℝ) :=
    mul_le_mul hQdiv hh (s3_harmonic_nonneg _) (by positivity)
  have h := fourierS3_small_raw (r := r) hM hk hdQ
  nlinarith only [h, hgm, hprod]

lemma quotient_gcd_not_dvd_of_pow {p r H Δ : ℕ} (hH : 0 < H) (hr : 0 < r)
    (hpH : p ^ Δ ∣ H) (hrp : r < p ^ Δ) : ¬p ∣ r / r.gcd H := by
  intro hpr
  have hg : 0 < r.gcd H := 𝓥                        r hH
  have hc : (r / r.gcd H).Coprime (H / r.gcd H) :=
    𝔤                           hg
  have hpc : p.Coprime (H / r.gcd H) := hc.of_dvd_left hpr
  have hpowc : (p ^ Δ).Coprime (H / r.gcd H) := hpc.pow_left Δ
  have hpdiv : p ^ Δ ∣ r.gcd H * (H / r.gcd H) := by
    rwa [𝓂                   (𝓋                 r H)]
  have hpg : p ^ Δ ∣ r.gcd H := hpowc.dvd_of_dvd_mul_right hpdiv
  have hpr : p ^ Δ ∣ r := hpg.trans (𝓘                r H)
  exact (not_le_of_gt hrp) (𝓏             hr hpr)

lemma decimal_quotient_gcd_coprime {k ρ r : ℕ} (hk : 0 < k) (hr : 0 < r)
    (hrρ : r < 10 ^ ρ) :
    (r / r.gcd (k * 10 ^ (4 * ρ))).Coprime 10 := by
  have hH : 0 < k * 10 ^ (4 * ρ) := 𝓩           hk (by positivity)
  have hp (p : ℕ) (hp10 : p ∣ 10) (h2p : 2 ≤ p) :
      ¬p ∣ r / r.gcd (k * 10 ^ (4 * ρ)) := by
    have hpow : p ^ (4 * ρ) ∣ k * 10 ^ (4 * ρ) :=
      dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hp10 (4 * ρ)) k
    have hten : 10 ^ ρ ≤ p ^ (4 * ρ) := by
      calc
        10 ^ ρ ≤ (2 ^ 4) ^ ρ := 𝔐                   (by norm_num) ρ
        _ = 2 ^ (4 * ρ) := (pow_mul _ _ _).symm
        _ ≤ p ^ (4 * ρ) := 𝔐                   h2p _
    exact quotient_gcd_not_dvd_of_pow hH hr hpow (hrρ.trans_le hten)
  have h2 : (r / r.gcd (k * 10 ^ (4 * ρ))).Coprime 2 :=
    (𝔫.coprime_iff_not_dvd.mpr             (hp 2 (by norm_num) (by norm_num))).symm
  have h5 : (r / r.gcd (k * 10 ^ (4 * ρ))).Coprime 5 :=
    ((by decide : 𝕳         5).coprime_iff_not_dvd.mpr
      (hp 5 (by norm_num) (by norm_num))).symm
  exact h2.mul_right h5

lemma fourierS3_reduce_length {ell δ j k H r : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hj : j ≤ δ) (hsize : k * 10 ^ δ = H * 10 ^ j) :
    fourierS3 ell δ k r M ≤ fourierS3 ell j H r M := by
  unfold fourierS3
  rw [hsize]
  apply sum_le_sum
  intro a ha
  apply mul_le_mul_of_nonneg_right _ (cyclicKernel_nonneg hM _ _)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (norm_decimalFourier_antitone a hj)

lemma fourierS3_large {c η : ℝ} (hb : DecimalBounds c η)
    {ell μ ρ δ k r : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (_hMμ : M ≤ (10 : ℝ) ^ μ) (_hell : ell = μ + 2 * ρ)
    (hr : 0 < r) (hrρ : r < 10 ^ ρ) (hδ : δ ≤ ell)
    (hkd : k ∣ 10 ^ (ell - δ)) (hlarge : 4 * ρ < δ) :
    fourierS3 ell δ k r M ≤
      (802 + 2 * (harmonic (10 ^ ell) : ℝ)) * (10 : ℝ) ^ ell *
        (10 : ℝ) ^ (-c * (δ - 4 * ρ : ℕ)) := by
  let j := δ - 4 * ρ
  let H := k * 10 ^ (4 * ρ)
  have hj : 0 < j := Nat.sub_pos_of_lt hlarge
  have hk : 0 < k := 𝓲                     hkd (by positivity)
  have hH : 0 < H := 𝓩           hk (by positivity)
  have hdQ := s3_decimal_divisor_le hδ hkd
  have hsize : k * 10 ^ δ = H * 10 ^ j := by
    dsimp [H, j]
    rw [mul_assoc, ← pow_add, 𝕦                 hlarge.le]
  have hdQ' : H * 10 ^ j ≤ 10 ^ ell := by rwa [← hsize]
  have hreduce := fourierS3_reduce_length (ell := ell) (r := r) hM (𝔑          δ (4 * ρ)) hsize
  have hprog := fourierS3_progression (ell := ell) (j := j) (r := r) hM hH hdQ'
  have hcop : (r / r.gcd H).Coprime (10 ^ j) :=
    (decimal_quotient_gcd_coprime hk hr hrρ).pow_right j
  have hw := hb.weighted_kernel
    (show 0 ≤ M * r.gcd H * (10 : ℝ) ^ j / (10 : ℝ) ^ ell by positivity) hj hcop
  have hw' : (∑ a ∈ range (10 ^ j), ‖decimalFourier j a‖ ^ 2 *
      cyclicKernel (M * r.gcd H * (10 : ℝ) ^ j / (10 : ℝ) ^ ell)
        (10 ^ j) (a * (r / r.gcd H))) ≤ 401 * (10 : ℝ) ^ ((1 - c) * j) := by
    simpa only [𝓑           ] using hw
  have hHQ : H ≤ 10 ^ ell := by
    calc
      H = H * 1 := by simp
      _ ≤ H * 10 ^ j := 𝓌                   _ (one_le_pow₀ (by norm_num))
      _ ≤ _ := hdQ'
  have hh : (harmonic (H / r.gcd H) : ℝ) ≤ harmonic (10 ^ ell) :=
    s3_harmonic_mono ((𝓸               H _).trans hHQ)
  have hbound := (hreduce.trans hprog).trans
    (mul_le_mul_of_nonneg_left (add_le_add hw' hh) (by positivity))
  have he : (10 : ℝ) ^ ((1 - c) * j) / (10 : ℝ) ^ j =
      (10 : ℝ) ^ (-c * j) := by
    rw [← 𝒳                , ← 𝔂             (by norm_num)]
    congr 1
    ring
  have hdec : 1 / (10 : ℝ) ^ j ≤ (10 : ℝ) ^ (-c * j) := by
    rw [one_div, ← 𝒳                , ← 𝕸             (by norm_num)]
    apply 𝒬                                (by norm_num)
    have hc : c ≤ 1 := by linarith [hb.c_small]
    have hj0 : (0 : ℝ) ≤ j := 𝒥               j
    nlinarith
  have herr : 2 * (10 : ℝ) ^ ell / (10 : ℝ) ^ j * (harmonic (10 ^ ell) : ℝ) ≤
      2 * (10 : ℝ) ^ ell * (10 : ℝ) ^ (-c * j) * (harmonic (10 ^ ell) : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hdec
      (mul_nonneg (by positivity : 0 ≤ 2 * (10 : ℝ) ^ ell) (s3_harmonic_nonneg (10 ^ ell)))
    calc
      _ = (2 * (10 : ℝ) ^ ell * (harmonic (10 ^ ell) : ℝ)) * (1 / (10 : ℝ) ^ j) := by ring
      _ ≤ (2 * (10 : ℝ) ^ ell * (harmonic (10 ^ ell) : ℝ)) * (10 : ℝ) ^ (-c * j) := h
      _ = _ := by ring
  calc
    _ ≤ 2 * (10 : ℝ) ^ ell / (10 : ℝ) ^ j *
        (401 * (10 : ℝ) ^ ((1 - c) * j) + (harmonic (10 ^ ell) : ℝ)) := hbound
    _ = 802 * (10 : ℝ) ^ ell * (10 : ℝ) ^ (-c * j) +
        2 * (10 : ℝ) ^ ell / (10 : ℝ) ^ j * (harmonic (10 ^ ell) : ℝ) := by
      rw [mul_add]
      congr 1
      calc
        _ = 802 * (10 : ℝ) ^ ell * ((10 : ℝ) ^ ((1 - c) * j) / (10 : ℝ) ^ j) := by ring
        _ = _ := by rw [he]
    _ ≤ 802 * (10 : ℝ) ^ ell * (10 : ℝ) ^ (-c * j) +
        2 * (10 : ℝ) ^ ell * (10 : ℝ) ^ (-c * j) * (harmonic (10 ^ ell) : ℝ) :=
      add_le_add le_rfl herr
    _ = _ := by ring

end P259


/- TypeIIParameters.lean -/

open scoped BigOperators

namespace P259

lemma exists_polynomial_decimal_bound (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ,
      (L + 1 : ℝ) ^ p ≤ C * (10 : ℝ) ^ (ε * L) := by
  by_cases hp : p = 0
  · subst p
    refine ⟨1, by norm_num, ?_⟩
    intro L
    simpa using 𝓱                (by norm_num : (1 : ℝ) ≤ 10)
      (mul_nonneg hε.le (𝒥               L))
  have hp0 : (0 : ℝ) < p := by exact_mod_cast 𝒻                  hp
  obtain ⟨A, hA, hgeom⟩ := exists_successor_le_geometric
    (𝕤                (by norm_num : (1 : ℝ) < 10) (div_pos hε hp0))
  refine ⟨A ^ p, pow_pos (by linarith) _, ?_⟩
  intro L
  have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ L + 1) (hgeom L) p
  rw [mul_pow, ← pow_mul, ← 𝓚                     (by norm_num)] at h
  have he : (ε / (p : ℝ)) * ((L * p : ℕ) : ℝ) = ε * L := by
    push_cast
    field_simp
  rwa [he] at h

lemma harmonic_decimal_le (ell : ℕ) :
    (harmonic (10 ^ ell) : ℝ) ≤ 9 * (ell + 1 : ℝ) := by
  have h := harmonic_le_one_add_log (10 ^ ell)
  have hlog : 𝒪        10 ≤ (9 : ℝ) := by
    have h := 𝓽                          (by norm_num : (0 : ℝ) < 10)
    linarith
  rw [𝓖           , 𝒶             , 𝔒           ] at h
  have hmul := mul_le_mul_of_nonneg_left hlog (𝒥               ell)
  nlinarith

lemma typeII_polynomial_coefficient (ell : ℕ) :
    4 * (ell + 1 : ℝ) ^ 2 * (802 + 2 * (harmonic (10 ^ ell) : ℝ)) +
      2 * (harmonic (10 ^ ell) : ℝ) ≤ 4000 * (ell + 1 : ℝ) ^ 3 := by
  have h := harmonic_decimal_le ell
  have hL : 1 ≤ (ell + 1 : ℝ) := by have : (0 : ℝ) ≤ ell := 𝒥               ell; linarith
  have hsq : (ell + 1 : ℝ) ≤ (ell + 1 : ℝ) ^ 3 := by nlinarith [sq_nonneg (ell : ℝ)]
  have h2 : (ell + 1 : ℝ) ^ 2 ≤ (ell + 1 : ℝ) ^ 3 := by
    nlinarith [sq_nonneg (ell : ℝ), mul_nonneg (𝒥               ell) (sq_nonneg (ell : ℝ))]
  calc
    _ ≤ 4 * (ell + 1 : ℝ) ^ 2 * (802 + 18 * (ell + 1 : ℝ)) +
        18 * (ell + 1 : ℝ) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        (by linarith)
    _ ≤ _ := by nlinarith

lemma typeII_floor_parameters {c : ℝ} (hc : 0 < c) (hcsmall : c < 1 / 100)
    (μ ν : ℕ) (hμν : μ ≤ ν) (hwindow : c * (μ + ν : ℕ) / 6 ≤ μ) :
    ∃ ρ : ℕ, 2 * ρ ≤ ν ∧
      4 * (ρ : ℝ) ≤ c * μ ∧
      (2 - c) * μ + 6 * (ρ : ℝ) ≤ (μ + ν : ℕ) ∧
      c ^ 2 / 24 * (μ + ν : ℕ) - 1 ≤ ρ := by
  let ξ := c ^ 2 / 24
  let ρ : ℕ := ⌊ξ * (μ + ν : ℕ)⌋₊
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  have hξsmall : ξ ≤ 1 / 4 := by
    dsimp [ξ]
    nlinarith
  have hfloor : (ρ : ℝ) ≤ ξ * (μ + ν : ℕ) := 𝖀            (by positivity)
  have hfloor' : ξ * (μ + ν : ℕ) < (ρ : ℝ) + 1 := 𝕓                    _
  have hsum : ((μ + ν : ℕ) : ℝ) = (μ : ℝ) + ν := by push_cast; rfl
  have hμνR : (μ : ℝ) ≤ ν := by exact_mod_cast hμν
  have hS : (0 : ℝ) ≤ (μ + ν : ℕ) := 𝒥               _
  have hρν : 2 * ρ ≤ ν := by
    have hmul := mul_le_mul_of_nonneg_right hξsmall hS
    have hh : 2 * (ρ : ℝ) ≤ ν := by nlinarith
    exact_mod_cast hh
  have hfour : 4 * (ρ : ℝ) ≤ c * μ := by
    have hmul := mul_le_mul_of_nonneg_left hwindow hc.le
    dsimp [ξ] at hfloor
    nlinarith
  have hsecond : (2 - c) * μ + 6 * (ρ : ℝ) ≤ (μ + ν : ℕ) := by
    have hgap : 0 ≤ c * (2 - c) * (μ + ν : ℕ) :=
      mul_nonneg (mul_nonneg hc.le (by linarith)) (𝒥               _)
    have hhalf := mul_le_mul_of_nonneg_left hμνR (by linarith : 0 ≤ 2 - c)
    dsimp [ξ] at hfloor
    nlinarith
  refine ⟨ρ, hρν, hfour, hsecond, ?_⟩
  dsimp [ξ] at hfloor'
  linarith

lemma typeII_profile_delta_sum {c : ℝ} (hc : 0 ≤ c) (ell Δ : ℕ) :
    (∑ δ ∈ 𝒜            (ell + 1),
      (10 : ℝ) ^ (-2 * c * (ell - δ : ℕ)) *
        (10 : ℝ) ^ (-c * ((δ : ℝ) - Δ))) ≤
      (ell + 1 : ℝ) * (10 : ℝ) ^ (-c * ell + c * Δ) := by
  calc
    _ ≤ ∑ _δ ∈ 𝒜            (ell + 1), (10 : ℝ) ^ (-c * ell + c * Δ) := by
      apply 𝒯                
      intro δ hδ
      have hδell : δ ≤ ell := by have := 𝒱.mp                hδ; omega
      rw [← 𝒸             (by norm_num), 𝓢            hδell]
      apply 𝒬                                (by norm_num)
      have hδR : (δ : ℝ) ≤ ell := by exact_mod_cast hδell
      have hmul := mul_le_mul_of_nonneg_left hδR hc
      nlinarith
    _ = _ := by simp [mul_comm]

end P259


/- TypeIIClosing.lean -/

open scoped BigOperators

namespace P259

lemma fourierS3_profile {c η : ℝ} (hb : DecimalBounds c η)
    {ell μ ρ δ k r : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hMμ : M ≤ (10 : ℝ) ^ μ) (hell : ell = μ + 2 * ρ)
    (hr : 0 < r) (hrρ : r < 10 ^ ρ) (hδ : δ ≤ ell)
    (hkd : k ∣ 10 ^ (ell - δ)) :
    fourierS3 ell δ k r M ≤
      (802 + 2 * (harmonic (10 ^ ell) : ℝ)) * (10 : ℝ) ^ ell *
        (10 : ℝ) ^ (-c * ((δ : ℝ) - 4 * ρ)) := by
  by_cases hd : 4 * ρ < δ
  · have h := fourierS3_large hb hM hMμ hell hr hrρ hδ hkd hd
    simpa only [𝓢            hd.le, 𝓬           , 𝒶             ] using h
  · have hd' : (δ : ℝ) ≤ 4 * ρ := by exact_mod_cast (by omega : δ ≤ 4 * ρ)
    have hp : 1 ≤ (10 : ℝ) ^ (-c * ((δ : ℝ) - 4 * ρ)) :=
      𝓱                (by norm_num) (by nlinarith [hb.c_pos])
    have hh : 0 ≤ (harmonic (10 ^ ell) : ℝ) := group_harmonic_nonneg _
    have hsmall := fourierS3_small hM hMμ hell hr hrρ hδ hkd
    calc
      _ ≤ 2 * (10 : ℝ) ^ ell * (1 + (harmonic (10 ^ ell) : ℝ)) := hsmall
      _ ≤ (802 + 2 * (harmonic (10 ^ ell) : ℝ)) * (10 : ℝ) ^ ell := by
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 10) ell]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hp

lemma fourierKernelSum_explicit_bound {c η : ℝ} (hb : DecimalBounds c η)
    {ell μ ρ M r : ℕ} (hMμ : M ≤ 10 ^ μ) (hell : ell = μ + 2 * ρ)
    (hr : 0 < r) (hrρ : r < 10 ^ ρ) :
    fourierKernelSum ell M r ≤ 4000 * (ell + 1 : ℝ) ^ 3 *
      (10 : ℝ) ^ ((2 - c) * ell + 4 * c * ρ) := by
  let A : ℝ := 802 + 2 * (harmonic (10 ^ ell) : ℝ)
  let B (δ : ℕ) : ℝ := A * (10 : ℝ) ^ ell *
    (10 : ℝ) ^ (-c * ((δ : ℝ) - 4 * ρ))
  have hh : 0 ≤ (harmonic (10 ^ ell) : ℝ) := group_harmonic_nonneg _
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB (δ : ℕ) (_ : δ ≤ ell) : 0 ≤ B δ := by dsimp [B]; positivity
  have hS (δ : ℕ) (hδ : δ ≤ ell) (k : ℕ)
      (hk : k ∈ unbalancedDecimalDivisors (ell - δ)) :
      fourierS3 ell δ k r M ≤ B δ := by
    obtain ⟨hkd, _⟩ := 𝒲.mp                 hk
    exact fourierS3_profile hb (𝒥               M)
      (by exact_mod_cast hMμ) hell hr hrρ hδ (𝓎.mp                hkd).1
  have hbase := fourierKernelSum_le_uniformS3 hb ell M r B hB hS
  have hsum : (∑ δ ∈ 𝒜            (ell + 1),
      (10 : ℝ) ^ (-2 * c * (ell - δ : ℕ)) * B δ) ≤
      (A * (10 : ℝ) ^ ell) *
        ((ell + 1 : ℝ) * (10 : ℝ) ^ (-c * ell + c * (4 * ρ : ℕ))) := by
    calc
      _ = (A * (10 : ℝ) ^ ell) * ∑ δ ∈ 𝒜            (ell + 1),
          (10 : ℝ) ^ (-2 * c * (ell - δ : ℕ)) *
            (10 : ℝ) ^ (-c * ((δ : ℝ) - (4 * ρ : ℕ))) := by
        rw [𝒰             ]
        apply 𝒩                rfl
        intro δ hδ
        dsimp [B]
        push_cast
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (typeII_profile_delta_sum hb.c_pos.le ell (4 * ρ)) (by positivity)
  have hmain : 4 * (ell + 1 : ℝ) * (10 : ℝ) ^ ell *
      ((A * (10 : ℝ) ^ ell) *
        ((ell + 1 : ℝ) * (10 : ℝ) ^ (-c * ell + c * (4 * ρ : ℕ)))) =
      (4 * (ell + 1 : ℝ) ^ 2 * A) *
        (10 : ℝ) ^ ((2 - c) * ell + 4 * c * ρ) := by
    rw [← 𝒳                 (10 : ℝ) ell]
    push_cast
    calc
      _ = (4 * (ell + 1 : ℝ) ^ 2 * A) *
          ((10 : ℝ) ^ (ell : ℝ) * (10 : ℝ) ^ (ell : ℝ) *
            (10 : ℝ) ^ (-c * ell + c * (4 * ρ))) := by ring
      _ = _ := by
        rw [← 𝒸             (by norm_num), ← 𝒸             (by norm_num)]
        congr 2
        ring
  have herr : 2 * (harmonic (10 ^ ell) : ℝ) * (10 : ℝ) ^ ((2 - c) * ell) ≤
      2 * (harmonic (10 ^ ell) : ℝ) *
        (10 : ℝ) ^ ((2 - c) * ell + 4 * c * ρ) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply 𝒬                                (by norm_num)
    have := mul_nonneg hb.c_pos.le (𝒥               ρ)
    linarith
  calc
    _ ≤ (4 * (ell + 1 : ℝ) ^ 2 * A) *
        (10 : ℝ) ^ ((2 - c) * ell + 4 * c * ρ) +
        2 * (harmonic (10 ^ ell) : ℝ) * (10 : ℝ) ^ ((2 - c) * ell + 4 * c * ρ) := by
      apply hbase.trans
      rw [← hmain]
      exact add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity)) herr
    _ = (4 * (ell + 1 : ℝ) ^ 2 * A + 2 * (harmonic (10 ^ ell) : ℝ)) *
        (10 : ℝ) ^ ((2 - c) * ell + 4 * c * ρ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (typeII_polynomial_coefficient ell)
      (𝒷                (by norm_num) _)

lemma truncatedCorrelationL1_decimal_bound {c η : ℝ} (hb : DecimalBounds c η)
    (μ ν ρ b M a N r : ℕ) (hMμ : M ≤ 10 ^ μ) (hNν : N ≤ 10 ^ ν)
    (hr : 0 < r) (hrρ : r < 10 ^ ρ)
    (hρν : 2 * ρ ≤ ν) (hfour : 4 * (ρ : ℝ) ≤ c * μ)
    (hsecond : (2 - c) * μ + 6 * (ρ : ℝ) ≤ (μ + ν : ℕ)) :
    truncatedCorrelationL1 (μ + 2 * ρ) b M a N r ≤
      8000 * ((μ + ν : ℕ) + 1 : ℝ) ^ 3 *
        (10 : ℝ) ^ ((μ + ν : ℕ) - (ρ : ℝ)) := by
  let ell := μ + 2 * ρ
  let E : ℝ := (2 - c) * ell + 4 * c * ρ
  have hellS : ell ≤ μ + ν := by dsimp [ell]; omega
  have hpoly : (ell + 1 : ℝ) ^ 3 ≤ ((μ + ν : ℕ) + 1 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast 𝓵                    hellS 1) 3
  have hpref : ((N / 10 ^ ell : ℕ) + 1 : ℝ) ≤
      1 + (10 : ℝ) ^ ((ν : ℝ) - ell) := by
    have hdiv : ((N / 10 ^ ell : ℕ) : ℝ) ≤ (10 : ℝ) ^ ν / (10 : ℝ) ^ ell := by
      calc
        _ ≤ (N : ℝ) / (10 ^ ell : ℕ) := Nat.cast_div_le
        _ ≤ _ := by
          norm_num only [𝓖           , 𝒶             ]
          apply div_le_div_of_nonneg_right (by exact_mod_cast hNν) (by positivity)
    rw [← 𝒳                 (10 : ℝ) ν, ← 𝒳                 (10 : ℝ) ell,
      ← 𝔂             (by norm_num)] at hdiv
    linarith
  have hE : E ≤ (μ + ν : ℕ) - (ρ : ℝ) := by
    dsimp [E, ell]
    push_cast
    have hp : 2 * c * ρ ≤ ρ := by
      have h := mul_le_mul_of_nonneg_right (show 2 * c ≤ 1 by linarith [hb.c_small])
        (𝒥               ρ)
      simpa only [one_mul] using h
    push_cast at hsecond
    nlinarith
  have hE' : ((ν : ℝ) - ell) + E ≤ (μ + ν : ℕ) - (ρ : ℝ) := by
    dsimp [E, ell]
    push_cast
    have hp : 2 * c * ρ ≤ ρ := by
      have h := mul_le_mul_of_nonneg_right (show 2 * c ≤ 1 by linarith [hb.c_small])
        (𝒥               ρ)
      simpa only [one_mul] using h
    nlinarith
  have hpow : (1 + (10 : ℝ) ^ ((ν : ℝ) - ell)) * (10 : ℝ) ^ E ≤
      2 * (10 : ℝ) ^ ((μ + ν : ℕ) - (ρ : ℝ)) := by
    rw [add_mul, one_mul, ← 𝒸             (by norm_num)]
    have h1 := 𝒬                                (by norm_num : (1 : ℝ) ≤ 10) hE
    have h2 := 𝒬                                (by norm_num : (1 : ℝ) ≤ 10) hE'
    linarith
  calc
    _ ≤ ((N / 10 ^ ell : ℕ) + 1 : ℝ) * fourierKernelSum ell M r :=
      truncatedCorrelationL1_period_bound ell b M a N r
    _ ≤ (1 + (10 : ℝ) ^ ((ν : ℝ) - ell)) *
        (4000 * (ell + 1 : ℝ) ^ 3 * (10 : ℝ) ^ E) :=
      mul_le_mul hpref (fourierKernelSum_explicit_bound hb hMμ rfl hr hrρ)
        (fourierKernelSum_nonneg _ _ _) (by positivity)
    _ = (4000 * (ell + 1 : ℝ) ^ 3) *
        ((1 + (10 : ℝ) ^ ((ν : ℝ) - ell)) * (10 : ℝ) ^ E) := by ring
    _ ≤ (4000 * ((μ + ν : ℕ) + 1 : ℝ) ^ 3) *
        (2 * (10 : ℝ) ^ ((μ + ν : ℕ) - (ρ : ℝ))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpoly (by norm_num)) hpow
        (by positivity) (by positivity)
    _ = _ := by ring

end P259


/- TypeIIBilinear.lean -/

open scoped BigOperators ComplexConjugate

namespace P259

noncomputable def positiveBilinearL1 (μ ν : ℕ) (b : ℕ → ℂ) : ℝ :=
  ∑ m ∈ 𝒦          1 (10 ^ μ),
    ‖∑ n ∈ 𝒦          1 (10 ^ ν), b n * parityChar (m * n)‖

noncomputable def parityCorrelationL1 (M N r : ℕ) : ℝ :=
  ∑ n ∈ 𝒜            N, ‖∑ m ∈ 𝒜            M,
    parityChar ((1 + m) * (1 + n + r)) * parityChar ((1 + m) * (1 + n))‖

lemma positiveBilinearL1_nonneg (μ ν : ℕ) (b : ℕ → ℂ) :
    0 ≤ positiveBilinearL1 μ ν b :=
  𝒾                 (fun m hm => norm_nonneg _)

lemma parityCorrelationL1_le_truncated (ell M N r : ℕ) :
    parityCorrelationL1 M N r ≤ truncatedCorrelationL1 ell 1 M 1 N r +
      ∑ n ∈ 𝒦          1 N, ‖∑ m ∈ 𝒦          1 M, carryError ell r (m, n)‖ := by
  rw [sum_Icc_one_eq_range]
  simp_rw [sum_Icc_one_eq_range]
  unfold parityCorrelationL1 truncatedCorrelationL1
  rw [← 𝓫                     ]
  apply 𝒯                
  intro n hn
  have he : (∑ m ∈ 𝒜            M,
      parityChar ((1 + m) * (1 + n + r)) * parityChar ((1 + m) * (1 + n))) =
      (∑ m ∈ 𝒜            M,
        truncatedChar ell ((1 + m) * (1 + n + r)) *
          truncatedChar ell ((1 + m) * (1 + n))) +
      ∑ m ∈ 𝒜            M, carryError ell r (1 + m, 1 + n) := by
    rw [← 𝓫                     ]
    apply 𝒩                rfl
    intro m hm
    simp only [carryError]
    ring
  rw [he]
  exact norm_add_le _ _

lemma positiveBilinearL1_vdc (μ ν ρ : ℕ) (hρν : ρ ≤ ν) (b : ℕ → ℂ)
    (hb : ∀ n ∈ 𝒦          1 (10 ^ ν), ‖b n‖ ≤ 1) :
    (positiveBilinearL1 μ ν b) ^ 2 ≤
      (2 * (10 : ℝ) ^ μ * (10 : ℝ) ^ ν / (10 : ℝ) ^ ρ) *
        ((10 : ℝ) ^ μ * (10 : ℝ) ^ ν +
          2 * ∑ r ∈ 𝒜            (10 ^ ρ - 1),
            parityCorrelationL1 (10 ^ μ) (10 ^ ν - (r + 1)) (r + 1)) := by
  have hR : 0 < 10 ^ ρ := by positivity
  have hRN : 10 ^ ρ ≤ 10 ^ ν := 𝓉                    (by norm_num) hρν
  have hb' : ∀ n < 10 ^ ν, ‖b (1 + n)‖ ≤ 1 := by
    intro n hn
    exact hb _ (𝒴.mpr              ⟨by omega, by omega⟩)
  have h := bilinear_van_der_corput (𝒦          1 (10 ^ μ))
    (fun n => b (1 + n)) (fun m n => parityChar (m * (1 + n)))
    hR hRN hb' (by intro m hm n hn; simp)
  have hleft : (∑ m ∈ 𝒦          1 (10 ^ μ),
      ‖∑ n ∈ 𝒜            (10 ^ ν), b (1 + n) * parityChar (m * (1 + n))‖) =
      positiveBilinearL1 μ ν b := by
    unfold positiveBilinearL1
    simp_rw [sum_Icc_one_eq_range]
  have hcorr (r : ℕ) : (∑ n ∈ 𝒜            (10 ^ ν - (r + 1)),
      ‖∑ m ∈ 𝒦          1 (10 ^ μ),
        parityChar (m * (1 + (n + (r + 1)))) *
          conj (parityChar (m * (1 + n)))‖) =
      parityCorrelationL1 (10 ^ μ) (10 ^ ν - (r + 1)) (r + 1) := by
    simp only [parityChar_conj, sum_Icc_one_eq_range, parityCorrelationL1, 𝔭            ]
  simp_rw [hleft, hcorr] at h
  simpa only [Nat.card_Icc, 𝕠                 , 𝓖           , 𝒶             ] using h

lemma exists_parityCorrelation_bound {c η : ℝ} (hb : DecimalBounds c η)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ ν ρ N r : ℕ,
      N ≤ 10 ^ ν → 0 < r → r < 10 ^ ρ →
      2 * ρ ≤ ν → 4 * (ρ : ℝ) ≤ c * μ →
      (2 - c) * μ + 6 * (ρ : ℝ) ≤ (μ + ν : ℕ) →
      parityCorrelationL1 (10 ^ μ) N r ≤
        C * ((μ + ν : ℕ) + 1 : ℝ) ^ 3 *
          (10 : ℝ) ^ ((1 + ε) * (μ + ν : ℕ) - ρ) := by
  obtain ⟨D, hD, hcarry⟩ := exists_carry_error_bound hε
  refine ⟨8000 + D, by positivity, ?_⟩
  intro μ ν ρ N r hN hr hrρ hρν hfour hsecond
  have ht := truncatedCorrelationL1_decimal_bound hb μ ν ρ 1 (10 ^ μ) 1 N r
    le_rfl hN hr hrρ hρν hfour hsecond
  have he := hcarry μ ν ρ r hρν hrρ
    (𝒦          1 (10 ^ μ)) (𝒦          1 N) (Finset.Subset.refl _)
    (by
      intro n hn
      exact 𝒴.mpr             
        ⟨(𝒴.mp              hn).1, (𝒴.mp              hn).2.trans hN⟩)
  have hp : 1 ≤ ((μ + ν : ℕ) + 1 : ℝ) ^ 3 :=
    one_le_pow₀ (by
      have hS : (0 : ℝ) ≤ ((μ + ν : ℕ) : ℝ) := 𝒥               _
      linarith)
  have hx : (10 : ℝ) ^ ((μ + ν : ℕ) - (ρ : ℝ)) ≤
      (10 : ℝ) ^ ((1 + ε) * (μ + ν : ℕ) - ρ) := by
    apply 𝒬                                (by norm_num)
    have := mul_nonneg hε.le (𝒥               (μ + ν))
    nlinarith
  have htp := mul_le_mul_of_nonneg_left hx
    (by positivity : 0 ≤ 8000 * ((μ + ν : ℕ) + 1 : ℝ) ^ 3)
  have hep := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp hD.le)
    (𝒷                (by norm_num : (0 : ℝ) ≤ 10)
      ((1 + ε) * (μ + ν : ℕ) - ρ))
  have hsum := (parityCorrelationL1_le_truncated (μ + 2 * ρ) (10 ^ μ) N r).trans
    (add_le_add (ht.trans htp) (he.trans (by simpa only [mul_one] using hep)))
  exact hsum.trans_eq (by ring)

lemma positiveBilinearL1_square_bound {ε C : ℝ}
    (hε : 0 ≤ ε) (hC : 0 ≤ C) (μ ν ρ : ℕ) (hρν : ρ ≤ ν)
    (b : ℕ → ℂ) (hb : ∀ n ∈ 𝒦          1 (10 ^ ν), ‖b n‖ ≤ 1)
    (hcorr : ∀ r : ℕ, 0 < r → r < 10 ^ ρ →
      parityCorrelationL1 (10 ^ μ) (10 ^ ν - r) r ≤
        C * ((μ + ν : ℕ) + 1 : ℝ) ^ 3 *
          (10 : ℝ) ^ ((1 + ε) * (μ + ν : ℕ) - ρ)) :
    (positiveBilinearL1 μ ν b) ^ 2 ≤
      (2 + 4 * C) * ((μ + ν : ℕ) + 1 : ℝ) ^ 3 *
        (10 : ℝ) ^ ((2 + ε) * (μ + ν : ℕ) - ρ) := by
  let P : ℝ := ((μ + ν : ℕ) + 1 : ℝ) ^ 3
  let X : ℝ := (10 : ℝ) ^ ((1 + ε) * (μ + ν : ℕ) - ρ)
  have hP : 1 ≤ P := one_le_pow₀ (by
      have hS : (0 : ℝ) ≤ ((μ + ν : ℕ) : ℝ) := 𝒥               _
      linarith)
  have hX : 0 ≤ X := 𝒷                (by norm_num) _
  have hcorrsum : (∑ r ∈ 𝒜            (10 ^ ρ - 1),
      parityCorrelationL1 (10 ^ μ) (10 ^ ν - (r + 1)) (r + 1)) ≤
      (10 : ℝ) ^ ρ * (C * P * X) := by
    calc
      _ ≤ ∑ _r ∈ 𝒜            (10 ^ ρ - 1), C * P * X := by
        apply 𝒯                
        intro r hr
        exact hcorr (r + 1) (by omega) (by have := 𝒱.mp                hr; omega)
      _ = ((10 ^ ρ - 1 : ℕ) : ℝ) * (C * P * X) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast 𝔑          (10 ^ ρ) 1) (by positivity)
  have hdiag : (10 : ℝ) ^ μ * (10 : ℝ) ^ ν ≤ (10 : ℝ) ^ ρ * X := by
    dsimp [X]
    rw [← pow_add, ← 𝒳                 (10 : ℝ) (μ + ν),
      ← 𝒳                 (10 : ℝ) ρ, ← 𝒸             (by norm_num)]
    apply 𝒬                                (by norm_num)
    have := mul_nonneg hε (𝒥               (μ + ν))
    nlinarith
  have hin : (10 : ℝ) ^ μ * (10 : ℝ) ^ ν +
      2 * (10 : ℝ) ^ ρ * (C * P * X) ≤
      (1 + 2 * C) * P * (10 : ℝ) ^ ρ * X := by
    have hp := mul_le_mul_of_nonneg_right hP
      (by positivity : 0 ≤ (10 : ℝ) ^ ρ * X)
    nlinarith only [hdiag, hp]
  have hpref : 0 ≤ 2 * (10 : ℝ) ^ μ * (10 : ℝ) ^ ν / (10 : ℝ) ^ ρ := by positivity
  calc
    _ ≤ (2 * (10 : ℝ) ^ μ * (10 : ℝ) ^ ν / (10 : ℝ) ^ ρ) *
        ((10 : ℝ) ^ μ * (10 : ℝ) ^ ν + 2 *
          ((10 : ℝ) ^ ρ * (C * P * X))) :=
      (positiveBilinearL1_vdc μ ν ρ hρν b hb).trans
        (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left hcorrsum (by norm_num : (0 : ℝ) ≤ 2))) hpref)
    _ ≤ (2 * (10 : ℝ) ^ μ * (10 : ℝ) ^ ν / (10 : ℝ) ^ ρ) *
        ((1 + 2 * C) * P * (10 : ℝ) ^ ρ * X) := by
      apply mul_le_mul_of_nonneg_left _ hpref
      simpa only [mul_assoc] using hin
    _ = (2 + 4 * C) * P * ((10 : ℝ) ^ (μ + ν) * X) := by
      rw [pow_add]
      field_simp
      ring
    _ = _ := by
      dsimp [X, P]
      rw [← 𝒳                 (10 : ℝ) (μ + ν), ← 𝒸             (by norm_num)]
      congr 2
      ring

end P259


/- TypeIIRectangle.lean -/

open scoped BigOperators

namespace P259

lemma exists_typeII_rectangle_bound {c η : ℝ} (hb : DecimalBounds c η) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ ν : ℕ,
      μ ≤ ν → c * (μ + ν : ℕ) / 6 ≤ μ →
      ∀ b : ℕ → ℂ, (∀ n ∈ 𝒦          1 (10 ^ ν), ‖b n‖ ≤ 1) →
      positiveBilinearL1 μ ν b ≤
        C * (10 : ℝ) ^ ((1 - c ^ 2 / 96) * (μ + ν : ℕ)) := by
  have hc := hb.c_pos
  let ξ : ℝ := c ^ 2 / 24
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  have hε : 0 < ξ / 4 := by positivity
  obtain ⟨K, hK, hcorr⟩ := exists_parityCorrelation_bound hb hε
  obtain ⟨A, hA, hpoly⟩ := exists_polynomial_decimal_bound 3 hε
  let D : ℝ := 10 * (2 + 4 * K) * A
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D + 1, by positivity, ?_⟩
  intro μ ν hμν hwindow b hbcoef
  obtain ⟨ρ, hρν, hfour, hsecond, hfloor⟩ :=
    typeII_floor_parameters hb.c_pos hb.c_small μ ν hμν hwindow
  have hcorr' (r : ℕ) (hr : 0 < r) (hrρ : r < 10 ^ ρ) :
      parityCorrelationL1 (10 ^ μ) (10 ^ ν - r) r ≤
        K * ((μ + ν : ℕ) + 1 : ℝ) ^ 3 *
          (10 : ℝ) ^ ((1 + ξ / 4) * (μ + ν : ℕ) - ρ) :=
    hcorr μ ν ρ (10 ^ ν - r) r (𝔑          _ _) hr hrρ hρν hfour hsecond
  have hsquare := positiveBilinearL1_square_bound hε.le hK.le μ ν ρ
    (by omega) b hbcoef hcorr'
  have hfloor' : ξ * (μ + ν : ℕ) - 1 ≤ ρ := hfloor
  have hexp : (2 + ξ / 4) * (μ + ν : ℕ) - (ρ : ℝ) ≤
      (2 - 3 * ξ / 4) * (μ + ν : ℕ) + 1 := by linarith
  have hpow := 𝒬                                (by norm_num : (1 : ℝ) ≤ 10) hexp
  have hpoly' := hpoly (μ + ν)
  have hbound : (positiveBilinearL1 μ ν b) ^ 2 ≤
      D * (10 : ℝ) ^ ((2 - ξ / 2) * (μ + ν : ℕ)) := by
    calc
      _ ≤ (2 + 4 * K) * ((μ + ν : ℕ) + 1 : ℝ) ^ 3 *
          (10 : ℝ) ^ ((2 + ξ / 4) * (μ + ν : ℕ) - ρ) := hsquare
      _ ≤ (2 + 4 * K) * ((μ + ν : ℕ) + 1 : ℝ) ^ 3 *
          (10 : ℝ) ^ ((2 - 3 * ξ / 4) * (μ + ν : ℕ) + 1) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ (2 + 4 * K) * (A * (10 : ℝ) ^ ((ξ / 4) * (μ + ν : ℕ))) *
          (10 : ℝ) ^ ((2 - 3 * ξ / 4) * (μ + ν : ℕ) + 1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpoly' (by positivity)) (by positivity)
      _ = D * (10 : ℝ) ^ ((2 - ξ / 2) * (μ + ν : ℕ)) := by
        dsimp [D]
        rw [𝒸             (by norm_num : (0 : ℝ) < 10), 𝔏            ]
        calc
          _ = (10 * (2 + 4 * K) * A) *
              ((10 : ℝ) ^ ((ξ / 4) * (μ + ν : ℕ)) *
                (10 : ℝ) ^ ((2 - 3 * ξ / 4) * (μ + ν : ℕ))) := by ring
          _ = _ := by
            rw [← 𝒸             (by norm_num)]
            congr 2
            ring
  have hsqr : ((10 : ℝ) ^ ((1 - ξ / 4) * (μ + ν : ℕ))) ^ 2 =
      (10 : ℝ) ^ ((2 - ξ / 2) * (μ + ν : ℕ)) := by
    rw [← 𝓚                     (by norm_num)]
    norm_num only [𝒶             ]
    congr 1
    ring
  have hDsq : D ≤ (D + 1) ^ 2 := by nlinarith [sq_nonneg D]
  have hout : positiveBilinearL1 μ ν b ≤
      (D + 1) * (10 : ℝ) ^ ((1 - ξ / 4) * (μ + ν : ℕ)) := by
    apply (sq_le_sq₀ (positiveBilinearL1_nonneg μ ν b) (by positivity)).mp
    rw [mul_pow, hsqr]
    exact hbound.trans (mul_le_mul_of_nonneg_right hDsq (by positivity))
  have hτ : ξ / 4 = c ^ 2 / 96 := by dsimp [ξ]; ring
  rwa [hτ] at hout

end P259


/- Cutoff.lean -/

open Finset
open scoped BigOperators

namespace P259

noncomputable def intervalIndicator {Q : ℕ} (a L : ℕ) (x : ZMod Q) : ℂ :=
  if a ≤ x.val ∧ x.val < a + L then 1 else 0

lemma intervalIndicator_fourier {Q : ℕ} [NeZero Q] (a L : ℕ) (hI : a + L ≤ Q)
    (h : ZMod Q) :
    normalizedDFT (intervalIndicator a L) h = (Q : ℂ)⁻¹ *
      ∑ j ∈ range L, 𝒢               (((a + j) * (-h).val : ℕ) : ZMod Q) := by
  unfold normalizedDFT
  rw [𝓻             , sum_zmod_cast Q]
  congr 1
  calc
    _ = ∑ n ∈ (range Q).filter (fun n => a ≤ n ∧ n < a + L),
        𝒢               (-((n : ZMod Q) * h)) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro n hn
      simp only [smul_eq_mul, intervalIndicator,
        𝓃                      (mem_range.mp hn)]
      split_ifs <;> simp
    _ = ∑ n ∈ Ico a (a + L), 𝒢               (-((n : ZMod Q) * h)) := by
      congr 1
      ext n
      simp only [mem_filter, mem_range, mem_Ico]
      omega
    _ = ∑ j ∈ range L, 𝒢               (-(((a + j : ℕ) : ZMod Q) * h)) := by
      rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    _ = _ := by
      apply sum_congr rfl
      intro j hj
      congr 1
      simp only [𝓬           , 𝓙                    ]
      ring

lemma cyclicKernel_mono_cap {M N : ℝ} (hMN : M ≤ N) (Q t : ℕ) :
    cyclicKernel M Q t ≤ cyclicKernel N Q t := by
  unfold cyclicKernel
  split_ifs
  · exact hMN
  · exact min_le_min_right _ hMN

noncomputable def intervalFourierEnvelope {Q : ℕ} [NeZero Q] (h : ZMod Q) : ℝ :=
  (Q : ℝ)⁻¹ * cyclicKernel Q Q (-h).val

lemma intervalFourierEnvelope_nonneg {Q : ℕ} [NeZero Q] (h : ZMod Q) :
    0 ≤ intervalFourierEnvelope h := by
  exact mul_nonneg (by positivity) (cyclicKernel_nonneg (𝒥               Q) Q _)

lemma intervalIndicator_fourier_bound {Q : ℕ} [NeZero Q] (a L : ℕ) (hI : a + L ≤ Q)
    (h : ZMod Q) :
    ‖normalizedDFT (intervalIndicator a L) h‖ ≤ intervalFourierEnvelope h := by
  rw [intervalIndicator_fourier a L hI h, norm_mul, norm_inv, 𝓯                   ]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_stdAddChar_interval_le (-h).val a L).trans
    (cyclicKernel_mono_cap (by exact_mod_cast (by omega : L ≤ Q)) Q (-h).val)

lemma intervalFourierEnvelope_sum {Q : ℕ} [NeZero Q] :
    (∑ h : ZMod Q, intervalFourierEnvelope h) ≤ 2 + 2 * (harmonic Q : ℝ) := by
  have hQ : 0 < Q := NeZero.pos Q
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hgrid := cyclicKernel_grid_bound (M := (Q : ℝ)) (g := 1) (T := Q) (r := 0)
    (by positivity) (by decide) hQ
  simp only [one_mul, zero_add, cyclicDist_zero, cyclicKernel_zero] at hgrid
  have hneg : (∑ h : ZMod Q, cyclicKernel Q Q (-h).val) =
      ∑ h : ZMod Q, cyclicKernel Q Q h.val := by
    exact 𝓼                 (Equiv.neg (ZMod Q)) _ _ (fun h => rfl)
  simp only [intervalFourierEnvelope, ← mul_sum, hneg, sum_zmod_val] at ⊢
  have hb := mul_le_mul_of_nonneg_left hgrid (by positivity : (0 : ℝ) ≤ (Q : ℝ)⁻¹)
  have he : (Q : ℝ)⁻¹ * (2 * Q + 2 * Q * (harmonic Q : ℝ)) =
      2 + 2 * (harmonic Q : ℝ) := by field_simp
  rwa [he] at hb

lemma intervalFourierEnvelope_sum_log {Q : ℕ} [NeZero Q] :
    (∑ h : ZMod Q, intervalFourierEnvelope h) ≤ 4 + 2 * 𝒪        Q := by
  have h := intervalFourierEnvelope_sum (Q := Q)
  have hh := harmonic_le_one_add_log Q
  linarith

lemma intervalIndicator_fourier_expansion {Q : ℕ} [NeZero Q] (a L : ℕ) (x : ZMod Q) :
    intervalIndicator a L x =
      ∑ h : ZMod Q, normalizedDFT (intervalIndicator a L) h * 𝒢               (h * x) :=
  normalizedDFT_inversion _ _

/-- A cutoff interval has a frequency envelope independent of its endpoints. -/
lemma norm_interval_cutoff_le {Q : ℕ} [NeZero Q]
    (a L : ℕ) (hI : a + L ≤ Q) (t : Finset ℕ) (F : ℕ → ℂ) :
    ‖∑ n ∈ t, intervalIndicator a L (n : ZMod Q) * F n‖ ≤
      ∑ h : ZMod Q, intervalFourierEnvelope h *
        ‖∑ n ∈ t, F n * 𝒢               (h * (n : ZMod Q))‖ := by
  have he : (∑ n ∈ t, intervalIndicator a L (n : ZMod Q) * F n) =
      ∑ h : ZMod Q, normalizedDFT (intervalIndicator a L) h *
        ∑ n ∈ t, F n * 𝒢               (h * (n : ZMod Q)) := by
    simp_rw [intervalIndicator_fourier_expansion, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro h hh
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    ring
  rw [he]
  refine (norm_sum_le _ _).trans (sum_le_sum fun h _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (intervalIndicator_fourier_bound a L hI h)
    (norm_nonneg _)

/-- Each row may have a different interval. A common Fourier envelope permits the
sum of row norms to remain inside the uniform rectangle estimate. -/
lemma interval_cutoff_rows_le {ι : Type*} {Q : ℕ} [NeZero Q]
    (s : Finset ι) (t : Finset ℕ) (a L : ι → ℕ) (F : ι → ℕ → ℂ)
    (hI : ∀ m ∈ s, a m + L m ≤ Q) (B : ℝ) (hB : 0 ≤ B)
    (hrect : ∀ h : ZMod Q,
      (∑ m ∈ s, ‖∑ n ∈ t, F m n * 𝒢               (h * (n : ZMod Q))‖) ≤ B) :
    (∑ m ∈ s, ‖∑ n ∈ t, intervalIndicator (a m) (L m) (n : ZMod Q) * F m n‖) ≤
      (4 + 2 * 𝒪        Q) * B := by
  calc
    _ ≤ ∑ m ∈ s, ∑ h : ZMod Q, intervalFourierEnvelope h *
        ‖∑ n ∈ t, F m n * 𝒢               (h * (n : ZMod Q))‖ :=
      sum_le_sum fun m hm => norm_interval_cutoff_le (a m) (L m) (hI m hm) t (F m)
    _ = ∑ h : ZMod Q, intervalFourierEnvelope h *
        ∑ m ∈ s, ‖∑ n ∈ t, F m n * 𝒢               (h * (n : ZMod Q))‖ := by
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ ∑ h : ZMod Q, intervalFourierEnvelope h * B :=
      sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hrect h)
        (intervalFourierEnvelope_nonneg h)
    _ = (∑ h : ZMod Q, intervalFourierEnvelope h) * B := (sum_mul _ _ _).symm
    _ ≤ (4 + 2 * 𝒪        Q) * B :=
      mul_le_mul_of_nonneg_right intervalFourierEnvelope_sum_log hB

end P259


/- PrimeBridge.lean -/

open Filter Finset
open scoped BigOperators Topology

namespace P259

noncomputable def mangoldtSum (N : ℕ) : ℂ :=
  ∑ n ∈ range (N + 1), (𝒞                              n : ℂ) * parityChar n

lemma mangoldtSum_eq_Icc (N : ℕ) :
    mangoldtSum N = ∑ n ∈ Icc 1 N,
      (𝒞                              n : ℂ) * parityChar n := by
  unfold mangoldtSum
  symm
  apply sum_subset
  · intro n hn
    simp only [mem_Icc, mem_range] at hn ⊢
    omega
  · intro n hn hn'
    simp only [mem_range, mem_Icc] at hn hn'
    have : n = 0 := by omega
    simp [this]

noncomputable def primeChar (n : ℕ) : ℂ := if n.Prime then parityChar n else 0

noncomputable def weightedPrimeSum (N : ℕ) : ℂ :=
  ∑ n ∈ range (N + 1), (𝒪        n : ℂ) * primeChar n

lemma sum_range_primeChar (N : ℕ) :
    (∑ n ∈ range (N + 1), primeChar n) = (signedPrimeSum N : ℂ) := by
  simp only [primeChar, ← sum_filter]
  rw [← 𝔢                           ]
  simp only [signedPrimeSum, 𝕂                 , parityChar_eq_coe_sign]

lemma sum_shift_primeChar (N : ℕ) :
    (∑ n ∈ range N, primeChar (n + 2)) = (signedPrimeSum (N + 1) : ℂ) := by
  rw [← sum_range_primeChar]
  rw [show N + 1 + 1 = 2 + N by omega, sum_range_add]
  simp only [sum_range_succ, sum_range_zero, primeChar, 𝕞                 ,
    𝕥                , if_false, add_zero, zero_add]
  apply sum_congr rfl
  intro n hn
  rw [𝓭           ]

lemma sum_shift_weightedPrime (N : ℕ) :
    (∑ n ∈ range N, (𝒪        (n + 2 : ℕ) : ℂ) * primeChar (n + 2)) =
      weightedPrimeSum (N + 1) := by
  unfold weightedPrimeSum
  rw [show N + 1 + 1 = 2 + N by omega, sum_range_add]
  simp only [sum_range_succ, sum_range_zero, primeChar, 𝕞                 ,
    𝕥                , if_false, mul_zero, add_zero, zero_add]
  apply sum_congr rfl
  intro n hn
  rw [𝓭           ]

lemma norm_mangoldtSum_sub_weightedPrimeSum_le (N : ℕ) :
    ‖mangoldtSum N - weightedPrimeSum N‖ ≤
      Chebyshev.psi N - Chebyshev.theta N := by
  have he : mangoldtSum N - weightedPrimeSum N =
      ∑ n ∈ (range (N + 1)).filter (fun n => ¬n.Prime),
        (𝒞                              n : ℂ) * parityChar n := by
    simp only [mangoldtSum, weightedPrimeSum, ← sum_sub_distrib, sum_filter]
    apply sum_congr rfl
    intro n hn
    by_cases hp : n.Prime
    · simp [primeChar, hp, 𝕬                                          hp]
    · simp [primeChar, hp]
  rw [he, Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  calc
    _ ≤ ∑ n ∈ (range (N + 1)).filter (fun n => ¬n.Prime),
        ‖(𝒞                              n : ℂ) * parityChar n‖ := norm_sum_le _ _
    _ = ∑ n ∈ (range (N + 1)).filter (fun n => ¬n.Prime),
        𝒞                              n := by
      apply sum_congr rfl
      intro n hn
      simp only [norm_mul, norm_parityChar, mul_one, 𝓊                ,
        𝒹               , abs_of_nonneg 𝓁                                    ]
    _ = ∑ n ∈ (Ioc 0 N).filter (fun n => ¬n.Prime),
        𝒞                              n := by
      symm
      apply sum_subset
      · intro n hn
        simp only [mem_filter, mem_Ioc, mem_range] at hn ⊢
        exact ⟨by omega, hn.2⟩
      · intro n hn hn'
        simp only [mem_filter, mem_Ioc, mem_range] at hn hn'
        have hn0 : ¬0 < n := by
          intro hpos
          exact hn' ⟨⟨hpos, Nat.le_of_lt_succ hn.1⟩, hn.2⟩
        have : n = 0 := by omega
        simp [this]

lemma exists_weightedPrime_power_bound {C α : ℝ} (hC : 0 ≤ C)
    (hα : 1 / 2 ≤ α)
    (hM : ∀ N : ℕ, ‖mangoldtSum N‖ ≤ C * (N : ℝ) ^ α) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ N : ℕ, ‖weightedPrimeSum N‖ ≤ D * (N : ℝ) ^ α := by
  obtain ⟨K, hK⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨C + |K|, add_nonneg hC (abs_nonneg K), ?_⟩
  intro N
  by_cases hN : N = 0
  · subst N
    simp [weightedPrimeSum, primeChar] <;> positivity
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast 𝔹.mpr                      hN
  have hs : 𝓰         (N : ℝ) ≤ (N : ℝ) ^ α := by
    rw [𝕜                ]
    exact 𝒬                                hN1 hα
  calc
    ‖weightedPrimeSum N‖ ≤ ‖mangoldtSum N‖ + ‖mangoldtSum N - weightedPrimeSum N‖ := by
      have he : weightedPrimeSum N = mangoldtSum N - (mangoldtSum N - weightedPrimeSum N) := by ring
      calc
        _ = ‖mangoldtSum N - (mangoldtSum N - weightedPrimeSum N)‖ := congrArg norm he
        _ ≤ _ := norm_sub_le _ _
    _ ≤ C * (N : ℝ) ^ α + (Chebyshev.psi N - Chebyshev.theta N) :=
      add_le_add (hM N) (norm_mangoldtSum_sub_weightedPrimeSum_le N)
    _ ≤ C * (N : ℝ) ^ α + K * 𝓰         N := add_le_add le_rfl (hK N)
    _ ≤ C * (N : ℝ) ^ α + |K| * (N : ℝ) ^ α := by
      apply add_le_add le_rfl
      exact (mul_le_mul_of_nonneg_right (le_abs_self K) (𝔖                _)).trans
        (mul_le_mul_of_nonneg_left hs (abs_nonneg K))
    _ = (C + |K|) * (N : ℝ) ^ α := by ring

lemma signedPrimeSum_power_bound {D α : ℝ} (hD : 0 ≤ D) (hα : 0 ≤ α)
    (hW : ∀ N : ℕ, ‖weightedPrimeSum N‖ ≤ D * (N : ℝ) ^ α) (N : ℕ) :
    |signedPrimeSum N| ≤ (D / 𝒪        2) * (N : ℝ) ^ α := by
  by_cases hN : N = 0
  · subst N
    simp [signedPrimeSum] <;> positivity
  obtain ⟨n, rfl⟩ := 𝓷                             hN
  have hb : 0 ≤ D * ((n + 1 : ℕ) : ℝ) ^ α := mul_nonneg hD (𝒷                (by positivity) _)
  have ht (t : ℕ) (ht : t ≤ n) :
      ‖∑ j ∈ range t, (𝒪        (j + 2 : ℕ) : ℂ) * primeChar (j + 2)‖ ≤
        D * ((n + 1 : ℕ) : ℝ) ^ α := by
    rw [sum_shift_weightedPrime]
    exact (hW (t + 1)).trans (mul_le_mul_of_nonneg_left
      (𝓔                 (by positivity) (by exact_mod_cast 𝓵                    ht 1) hα) hD)
  have h := norm_sum_le_of_log_weighted primeChar n _ hb ht
  rw [sum_shift_primeChar, 𝓊                , 𝒹               ] at h
  convert h using 1 <;> ring

lemma eventually_primeCounting_lower :
    ∀ᶠ N : ℕ in atTop,
      (𝒪        2 / 2) * (N : ℝ) / 𝒪        N ≤ (N.primeCounting : ℝ) := by
  have hlog2 : 0 < 𝒪        (2 : ℝ) := 𝓹            (by norm_num)
  have ht : Tendsto (fun N : ℕ => 𝒪        ((N : ℝ) + 1) / ((N : ℝ) + 1))
      atTop (𝓝 0) :=
    Ĳ.tendsto_div_nhds_zero.comp                          
      ((tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop).atTop_add
        (tendsto_const_nhds (x := (1 : ℝ))))
  have hb : ∀ᶠ N : ℕ in atTop,
      𝒪        ((N : ℝ) + 1) / ((N : ℝ) + 1) < 𝒪        2 / 4 :=
    ht.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hb, eventually_ge_atTop 2] with N hN hN2
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hnpos : 0 < (N : ℝ) + 1 := by positivity
  have hsmall : 𝒪        ((N : ℝ) + 1) ≤ (𝒪        2 / 2) * (N : ℝ) := by
    have h := (div_lt_iff₀ hnpos).mp hN
    calc
      _ ≤ (𝒪        2 / 4) * ((N : ℝ) + 1) := h.le
      _ ≤ (𝒪        2 / 4) * (2 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have hlogN : 0 < 𝒪        (N : ℝ) := 𝓹            (by linarith)
  exact (div_le_div_of_nonneg_right (by nlinarith only [hsmall] :
    (𝒪        2 / 2) * (N : ℝ) ≤ (N : ℝ) * 𝒪        2 - 𝒪        ((N : ℝ) + 1))
    hlogN.le).trans (Chebyshev.pi_ge N)

lemma signed_cancellation_of_power_bound {A α : ℝ} (hA : 0 ≤ A) (hα : α < 1)
    (hS : ∀ N : ℕ, |signedPrimeSum N| ≤ A * (N : ℝ) ^ α) :
    Tendsto (fun N : ℕ => signedPrimeSum N / N.primeCounting) atTop (𝓝 0) := by
  have hlog2 : 0 < 𝒪        (2 : ℝ) := 𝓹            (by norm_num)
  have ht : Tendsto (fun N : ℕ =>
      (2 * A / 𝒪        2) * (𝒪        N / (N : ℝ) ^ (1 - α))) atTop (𝓝 0) := by
    have h0 := (isLittleO_log_rpow_atTop (show 0 < 1 - α by linarith)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop)
    simpa only [mul_zero, 𝖈                ] using h0.const_mul (2 * A / 𝒪        2)
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_primeCounting_lower, eventually_ge_atTop 2] with N hπ hN
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hnpos : 0 < (N : ℝ) := by linarith
  have hlogN : 0 < 𝒪        (N : ℝ) := 𝓹            (by linarith)
  have hpipos : 0 < (N.primeCounting : ℝ) := by exact_mod_cast primeCounting_pos N hN
  have hden : 0 < (𝒪        2 / 2) * (N : ℝ) / 𝒪        N := by positivity
  have hrpow : 0 < (N : ℝ) ^ (1 - α) := Ī                    hnpos _
  have he : (N : ℝ) ^ α * (N : ℝ) ^ (1 - α) = N := by
    rw [← 𝒸             hnpos, show α + (1 - α) = 1 by ring, 𝔏            ]
  rw [𝒹               , abs_div, abs_of_pos hpipos]
  calc
    _ ≤ (A * (N : ℝ) ^ α) / (N.primeCounting : ℝ) :=
      div_le_div_of_nonneg_right (hS N) hpipos.le
    _ ≤ (A * (N : ℝ) ^ α) / ((𝒪        2 / 2) * (N : ℝ) / 𝒪        N) :=
      div_le_div_of_nonneg_left (by positivity) hden hπ
    _ = (2 * A / 𝒪        2) * (𝒪        N / (N : ℝ) ^ (1 - α)) := by
      field_simp [ne_of_gt hlogN, ne_of_gt hlog2, ne_of_gt hnpos, ne_of_gt hrpow]
      simpa only [mul_assoc] using congrArg (fun x : ℝ => A * x) he

lemma signed_cancellation_of_mangoldt_power_bound {C α : ℝ}
    (hC : 0 ≤ C) (hαlo : 1 / 2 ≤ α) (hαhi : α < 1)
    (hM : ∀ N : ℕ, ‖mangoldtSum N‖ ≤ C * (N : ℝ) ^ α) :
    Tendsto (fun N : ℕ => signedPrimeSum N / N.primeCounting) atTop (𝓝 0) := by
  obtain ⟨D, hD, hW⟩ := exists_weightedPrime_power_bound hC hαlo hM
  exact signed_cancellation_of_power_bound (by positivity) hαhi
    (signedPrimeSum_power_bound hD (by linarith) hW)

/-- Passing from decimal boxes to every integer costs a fixed factor. -/
lemma mangoldt_power_bound_of_decimal {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hM : ∀ L N : ℕ, N ≤ 10 ^ L →
      ‖mangoldtSum N‖ ≤ C * (10 : ℝ) ^ (α * L)) :
    ∀ N : ℕ, ‖mangoldtSum N‖ ≤ (C * (10 : ℝ) ^ α) * (N : ℝ) ^ α := by
  intro N
  by_cases hN : N = 0
  · subst N
    simp [mangoldtSum] <;> positivity
  let L := Nat.log 10 N + 1
  have hNL : N ≤ 10 ^ L :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < (10 : ℕ)) N).le
  have hLN : 10 ^ L ≤ 10 * N := by
    dsimp [L]
    rw [pow_succ']
    exact 𝓌                   10 (Nat.pow_log_le_self 10 hN)
  have hcast : ((10 ^ L : ℕ) : ℝ) ≤ 10 * (N : ℝ) := by exact_mod_cast hLN
  have he : (10 : ℝ) ^ (α * L) = ((10 ^ L : ℕ) : ℝ) ^ α := by
    rw [𝓖           , 𝒶             , ← 𝒳                , ← 𝔦             (by norm_num)]
    congr 1
    ring
  calc
    _ ≤ C * (10 : ℝ) ^ (α * L) := hM L N hNL
    _ = C * ((10 ^ L : ℕ) : ℝ) ^ α := by rw [he]
    _ ≤ C * (10 * (N : ℝ)) ^ α := mul_le_mul_of_nonneg_left
      (𝓔                 (by positivity) hcast hα.le) hC
    _ = (C * (10 : ℝ) ^ α) * (N : ℝ) ^ α := by
      rw [𝕹             (by norm_num) (by positivity)]
      ring

/-- A lower cutoff on the decimal scale is absorbed into a fixed constant. -/
lemma decimal_mangoldt_uniform_of_large_scales {C α : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α)
    (L₀ : ℕ) (hM : ∀ L : ℕ, L₀ ≤ L → ∀ N : ℕ, N ≤ 10 ^ L →
      ‖mangoldtSum N‖ ≤ C * (10 : ℝ) ^ (α * L)) :
    ∀ L N : ℕ, N ≤ 10 ^ L →
      ‖mangoldtSum N‖ ≤ (C * (10 : ℝ) ^ (α * L₀)) * (10 : ℝ) ^ (α * L) := by
  intro L N hN
  have hNL : N ≤ 10 ^ max L L₀ := hN.trans (𝓉                    (by decide) (le_max_left _ _))
  have hmax : ((max L L₀ : ℕ) : ℝ) ≤ (L : ℝ) + L₀ := by
    exact_mod_cast max_le (Nat.le_add_right L L₀) (𝕷               L₀ L)
  calc
    _ ≤ C * (10 : ℝ) ^ (α * ((max L L₀ : ℕ) : ℝ)) := hM (max L L₀) (le_max_right _ _) N hNL
    _ ≤ C * (10 : ℝ) ^ (α * ((L : ℝ) + L₀)) := mul_le_mul_of_nonneg_left
      (𝒬                                (by norm_num) (mul_le_mul_of_nonneg_left hmax hα)) hC
    _ = _ := by
      rw [mul_add, 𝒸             (by norm_num)]
      ring

/-- The analytic endpoint needed by the finite Type I/II argument. -/
lemma signed_cancellation_of_decimal_mangoldt {C σ : ℝ} (hC : 0 ≤ C)
    (hσ : 0 < σ) (hσhalf : σ ≤ 1 / 2)
    (hM : ∀ L N : ℕ, N ≤ 10 ^ L →
      ‖mangoldtSum N‖ ≤ C * (10 : ℝ) ^ ((1 - σ) * L)) :
    Tendsto (fun N : ℕ => signedPrimeSum N / N.primeCounting) atTop (𝓝 0) := by
  apply signed_cancellation_of_mangoldt_power_bound
    (C := C * (10 : ℝ) ^ (1 - σ)) (α := 1 - σ)
    (by positivity) (by linarith) (by linarith)
  exact mangoldt_power_bound_of_decimal hC (by linarith) hM

end P259


/- VaughanScalars.lean -/

namespace P259

lemma decimal_cutoff_le {c : ℝ} (hc : 0 ≤ c) (L : ℕ) :
    ((10 ^ ⌊c * L / 4⌋₊ : ℕ) : ℝ) ≤ (10 : ℝ) ^ (c * L / 4) := by
  rw [𝓖           , 𝒶             , ← 𝒳                ]
  exact 𝒬                                (by norm_num)
    (𝖀            (by positivity))

lemma decimal_cutoff_square_le {c : ℝ} (hc : 0 ≤ c) (L : ℕ) :
    ((10 ^ ⌊c * L / 4⌋₊ : ℕ) : ℝ) ^ 2 ≤ (10 : ℝ) ^ (c * L / 2) := by
  have h := pow_le_pow_left₀ (𝒥               _) (decimal_cutoff_le hc L) 2
  rw [← 𝓚                     (by norm_num)] at h
  norm_num only [𝒶             ] at h
  convert h using 1 <;> congr 1 <;> ring

lemma decimal_cutoff_typeI_exponents {c : ℝ} (hc : 0 ≤ c) (hsmall : c < 1 / 100)
    (L : ℕ) :
    ((10 ^ ⌊c * L / 4⌋₊ : ℕ) : ℝ) ≤
        (10 : ℝ) ^ ((1 - c / 2) * L) ∧
    ((10 ^ ⌊c * L / 4⌋₊ : ℕ) : ℝ) * (10 : ℝ) ^ ((1 - c) * L) ≤
        (10 : ℝ) ^ ((1 - c / 2) * L) ∧
    ((10 ^ ⌊c * L / 4⌋₊ : ℕ) : ℝ) ^ 2 * (10 : ℝ) ^ ((1 - c) * L) ≤
        (10 : ℝ) ^ ((1 - c / 2) * L) := by
  have hL : 0 ≤ (L : ℝ) := 𝒥               _
  have hU := decimal_cutoff_le hc L
  have hU2 := decimal_cutoff_square_le hc L
  refine ⟨hU.trans ?_, ?_, ?_⟩
  · apply 𝒬                                (by norm_num)
    have h := mul_le_mul_of_nonneg_right (show c / 4 ≤ 1 - c / 2 by linarith) hL
    nlinarith only [h]
  · calc
      _ ≤ (10 : ℝ) ^ (c * L / 4) * (10 : ℝ) ^ ((1 - c) * L) :=
        mul_le_mul_of_nonneg_right hU (by positivity)
      _ ≤ _ := by
        rw [← 𝒸             (by norm_num)]
        apply 𝒬                                (by norm_num)
        nlinarith [mul_nonneg hc hL]
  · calc
      _ ≤ (10 : ℝ) ^ (c * L / 2) * (10 : ℝ) ^ ((1 - c) * L) :=
        mul_le_mul_of_nonneg_right hU2 (by positivity)
      _ = _ := by rw [← 𝒸             (by norm_num)]; congr 1; ring

lemma log_decimal_le (L : ℕ) : 𝒪        ((10 : ℝ) ^ L) ≤ 9 * (L + 1 : ℝ) := by
  have h10 : 𝒪        (10 : ℝ) ≤ 9 := by
    have h := 𝓽                          (by norm_num : (0 : ℝ) < 10)
    linarith
  rw [𝔒           ]
  have hm := mul_le_mul_of_nonneg_left h10 (𝒥               L)
  linarith

lemma typeI_scalar_sum_le {c : ℝ} (hc : 0 ≤ c) (hsmall : c < 1 / 100) (L : ℕ) :
    let U : ℝ := (10 ^ ⌊c * L / 4⌋₊ : ℕ)
    U * 𝒪        ((10 : ℝ) ^ L) +
      U * (201 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L) *
        𝒪        ((10 : ℝ) ^ L)) +
      U ^ 2 * (𝒪        ((10 : ℝ) ^ L) *
        (101 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L))) ≤
      3000 * (L + 1 : ℝ) ^ 2 * (10 : ℝ) ^ ((1 - c / 2) * L) := by
  dsimp only
  let U : ℝ := (10 ^ ⌊c * L / 4⌋₊ : ℕ)
  let P : ℝ := (10 : ℝ) ^ ((1 - c) * L)
  let X : ℝ := (10 : ℝ) ^ ((1 - c / 2) * L)
  let T : ℝ := L + 1
  let G : ℝ := 𝒪        ((10 : ℝ) ^ L)
  have hU : 0 ≤ U := 𝒥               _
  have hP : 0 ≤ P := 𝒷                (by norm_num) _
  have hX : 0 ≤ X := 𝒷                (by norm_num) _
  have hT : 1 ≤ T := by dsimp [T]; have : (0 : ℝ) ≤ L := 𝒥               L; linarith
  have hG : 0 ≤ G := 𝓓               (one_le_pow₀ (by norm_num))
  have hGT : G ≤ 9 * T := log_decimal_le L
  obtain ⟨h0, h1, h2⟩ := decimal_cutoff_typeI_exponents hc hsmall L
  change U ≤ X at h0
  change U * P ≤ X at h1
  change U ^ 2 * P ≤ X at h2
  change U * G + U * (201 * T * P * G) + U ^ 2 * (G * (101 * T * P)) ≤ 3000 * T ^ 2 * X
  have h0' : U * G ≤ 9 * T * X := by
    have h := mul_le_mul h0 hGT hG hX
    nlinarith only [h]
  have h1' : U * (201 * T * P * G) ≤ 1809 * T ^ 2 * X := by
    have h := mul_le_mul h1 hGT hG hX
    have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 201 * T by positivity)
    nlinarith only [hh]
  have h2' : U ^ 2 * (G * (101 * T * P)) ≤ 909 * T ^ 2 * X := by
    have h := mul_le_mul h2 hGT hG hX
    have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 101 * T by positivity)
    nlinarith only [hh]
  have hTX : T * X ≤ T ^ 2 * X := by
    apply mul_le_mul_of_nonneg_right _ hX
    nlinarith
  have hTX0 : 0 ≤ T ^ 2 * X := by positivity
  nlinarith only [h0', h1', h2', hTX, hTX0]

lemma decimal_window_of_shell {c : ℝ} (hc : 0 < c) {L μ ν : ℕ}
    (hL : 4 ≤ L) (hμ : ⌊c * L / 4⌋₊ < μ) (hν : μ + ν ≤ L + 2) :
    c * (μ + ν : ℕ) / 6 ≤ μ := by
  have hfloor : c * L / 4 < (⌊c * L / 4⌋₊ : ℝ) + 1 := 𝕓                    _
  have hμR : (⌊c * L / 4⌋₊ : ℝ) + 1 ≤ μ := by exact_mod_cast hμ
  have hLR : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have hνR : ((μ + ν : ℕ) : ℝ) ≤ (L : ℝ) + 2 := by exact_mod_cast hν
  have hνc := mul_le_mul_of_nonneg_left hνR hc.le
  have hLc := mul_le_mul_of_nonneg_left hLR hc.le
  nlinarith

end P259


/- VaughanBounds.lean -/

open scoped BigOperators

namespace P259

lemma DecimalBounds.progression_Icc {c η : ℝ} (hb : DecimalBounds c η)
    (L m t : ℕ) (hm : 0 < m) (hmt : m * t ≤ 10 ^ L) :
    ‖∑ n ∈ 𝒦          1 t, parityChar (m * n)‖ ≤
      101 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L) := by
  have h := hb.progression L m t hm hmt
  have hsum := sum_range_succ_eq_zero_add_Icc t (fun n => parityChar (m * n))
  simp only [Nat.mul_zero, parityChar_zero] at hsum
  have hnorm : ‖∑ n ∈ 𝒦          1 t, parityChar (m * n)‖ ≤
      ‖∑ n ∈ 𝒜            (t + 1), parityChar (m * n)‖ + 1 := by
    have he : (∑ n ∈ 𝒦          1 t, parityChar (m * n)) =
        (∑ n ∈ 𝒜            (t + 1), parityChar (m * n)) - 1 := by rw [hsum]; ring
    rw [he]
    simpa using norm_sub_le (∑ n ∈ 𝒜            (t + 1), parityChar (m * n)) 1
  have hp : 1 ≤ (10 : ℝ) ^ ((1 - c) * L) :=
    𝓱                (by norm_num)
      (mul_nonneg (by linarith [hb.c_small]) (𝒥               L))
  have hL : 0 ≤ (L : ℝ) := 𝒥               _
  nlinarith

lemma DecimalBounds.log_progression_Icc {c η : ℝ} (hb : DecimalBounds c η)
    (L m t : ℕ) (hm : 0 < m) (hmt : m * t ≤ 10 ^ L) :
    ‖∑ n ∈ 𝒦          1 t, (𝒪        n : ℂ) * parityChar (m * n)‖ ≤
      201 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L) *
        𝒪        ((10 : ℝ) ^ L) := by
  have h := hb.typeI L m t hm hmt
  have htQ : t ≤ 10 ^ L := (𝔾                      t hm).trans hmt
  have hlog := log_nat_le_decimal htQ
  have hlog0 : 0 ≤ 𝒪        (t : ℝ) := 𝔮                       t
  have hlast : ‖(𝒪        t : ℂ) * parityChar (m * t)‖ ≤
      𝒪        ((10 : ℝ) ^ L) := by
    simpa only [norm_mul, norm_parityChar, mul_one, 𝓊                ,
      𝒹               , abs_of_nonneg hlog0] using hlog
  have he : (∑ n ∈ 𝒦          1 t, (𝒪        n : ℂ) * parityChar (m * n)) =
      (∑ n ∈ 𝒜            t, (𝒪        n : ℂ) * parityChar (m * n)) +
        (𝒪        t : ℂ) * parityChar (m * t) := by
    have hs := sum_range_succ_eq_zero_add_Icc t
      (fun n => (𝒪        n : ℂ) * parityChar (m * n))
    simpa only [𝓅                    , 𝓳            , 𝔧            ,
      𝔍                  , zero_mul, zero_add] using hs.symm
  rw [he]
  have hn := (norm_add_le _ _).trans (add_le_add h hlast)
  have hp : 1 ≤ (10 : ℝ) ^ ((1 - c) * L) :=
    𝓱                (by norm_num)
      (mul_nonneg (by linarith [hb.c_small]) (𝒥               L))
  have hL : 0 ≤ (L : ℝ) := 𝒥               _
  have hQ : 0 ≤ 𝒪        ((10 : ℝ) ^ L) :=
    𝓓               (one_le_pow₀ (by norm_num))
  have hge : 1 ≤ (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L) := by nlinarith
  have hprod := mul_le_mul_of_nonneg_right hge hQ
  nlinarith only [hn, hprod]

lemma vaughan_short_sum_le (L U N : ℕ) (hN : N ≤ 10 ^ L) :
    ‖∑ n ∈ 𝒦          1 N,
      (arithCut U 𝒞                              n : ℂ) * parityChar n‖ ≤
      (U : ℝ) * 𝒪        ((10 : ℝ) ^ L) := by
  apply norm_sum_supported_Icc_le N U _
    (𝓓               (one_le_pow₀ (by norm_num)))
  · intro n hn
    rw [norm_mul, norm_parityChar, mul_one, 𝓊                , 𝒹               ,
      abs_of_nonneg (arithCut_mangoldt_nonneg U n)]
    exact (arithCut_mangoldt_le U n).trans
      (𝕫.trans                                    
        (log_nat_le_decimal ((𝒴.mp              hn).2.trans hN)))
  · intro n hn hun
    simp [arithCut_apply, 𝔄                hun]

lemma DecimalBounds.vaughan_first_typeI_le {c η : ℝ} (hb : DecimalBounds c η)
    (L U N : ℕ) (hN : N ≤ 10 ^ L) :
    ‖∑ n ∈ 𝒦          1 N,
      ((arithCut U muR * 𝒵                     ) n : ℂ) * parityChar n‖ ≤
      (U : ℝ) * (201 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L) *
        𝒪        ((10 : ℝ) ^ L)) := by
  rw [weighted_real_convolution_hyperbola_factored]
  apply norm_sum_supported_Icc_le N U _ (by
    have hlog := 𝓓               (one_le_pow₀ (n := L) (by norm_num : (1 : ℝ) ≤ 10))
    positivity)
  · intro d hd
    have hd0 := (𝒴.mp              hd).1
    have hdt : d * (N / d) ≤ 10 ^ L := (𝕻              N d).trans hN
    rw [norm_mul, 𝓊                , 𝒹               ]
    have hi := hb.log_progression_Icc L d (N / d) hd0 hdt
    have hn : ‖∑ m ∈ 𝒦          1 (N / d),
        (𝒵                      m : ℂ) * parityChar (d * m)‖ ≤
        201 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L) *
          𝒪        ((10 : ℝ) ^ L) := hi
    exact (mul_le_mul_of_nonneg_right (abs_arithCut_muR_le_one U d)
      (norm_nonneg _)).trans (by simpa only [one_mul] using hn)
  · intro d hd hdU
    simp [arithCut_apply, 𝔄                hdU]

lemma DecimalBounds.vaughan_second_typeI_le {c η : ℝ} (hb : DecimalBounds c η)
    (L U N : ℕ) (hN : N ≤ 10 ^ L) :
    ‖∑ n ∈ 𝒦          1 N,
      ((vaughanA U U * zetaR) n : ℂ) * parityChar n‖ ≤
      ((U * U : ℕ) : ℝ) * (𝒪        ((10 : ℝ) ^ L) *
        (101 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L))) := by
  rw [weighted_real_convolution_hyperbola_factored]
  apply norm_sum_supported_Icc_le N (U * U) _ (by
    have hlog := 𝓓               (one_le_pow₀ (n := L) (by norm_num : (1 : ℝ) ≤ 10))
    positivity)
  · intro d hd
    have hd0 := (𝒴.mp              hd).1
    have hdt : d * (N / d) ≤ 10 ^ L := (𝕻              N d).trans hN
    have hz : (∑ m ∈ 𝒦          1 (N / d), (zetaR m : ℂ) * parityChar (d * m)) =
        ∑ m ∈ 𝒦          1 (N / d), parityChar (d * m) := by
      apply 𝒩                rfl
      intro m hm
      have hm0 : m ≠ 0 := 𝕿            (𝒴.mp              hm).1
      simp [zetaR, 𝕭                              , 𝕩                            , hm0]
    rw [norm_mul, hz, 𝓊                , 𝒹               ]
    apply mul_le_mul
    · exact (abs_vaughanA_le_log U U d).trans
        (log_nat_le_decimal ((𝒴.mp              hd).2.trans hN))
    · exact hb.progression_Icc L d (N / d) hd0 hdt
    · positivity
    · exact 𝓓               (one_le_pow₀ (by norm_num))
  · intro d hd hdU
    rw [vaughanA_eq_zero U U d hdU, 𝔍                  , zero_mul]

end P259


/- ShellAssembly.lean -/

open Finset
open scoped BigOperators

namespace P259

def decimalShell (j : ℕ) : Finset ℕ := Ioc (10 ^ j) (10 ^ (j + 1))

lemma decimalShell_subset (j : ℕ) : decimalShell j ⊆ Icc 1 (10 ^ (j + 1)) := by
  intro n hn
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hn
  have hp : 0 < 10 ^ j := by positivity
  exact mem_Icc.mpr ⟨by omega, hhi⟩

lemma sum_decimalShells {R : Type*} [AddCommMonoid R] (L : ℕ) (f : ℕ → R) :
    (∑ n ∈ Ioc 1 (10 ^ L), f n) =
      ∑ j ∈ range L, ∑ n ∈ decimalShell j, f n := by
  classical
  induction L with
  | zero => simp
  | succ L ih =>
    have hp : 1 ≤ 10 ^ L := one_le_pow₀ (by decide)
    have hp' : 10 ^ L ≤ 10 ^ (L + 1) := 𝓉                    (by decide) (by omega)
    have he : Ioc 1 (10 ^ (L + 1)) = Ioc 1 (10 ^ L) ∪ decimalShell L := by
      ext n
      simp only [mem_union, mem_Ioc, decimalShell]
      omega
    have hd : Disjoint (Ioc 1 (10 ^ L)) (decimalShell L) := by
      apply disjoint_left.mpr
      intro n hn hn'
      obtain ⟨_, hhi⟩ := mem_Ioc.mp hn
      obtain ⟨hlo, _⟩ := mem_Ioc.mp hn'
      omega
    rw [he, sum_union hd, ih, sum_range_succ]

noncomputable def cutoffBilinearSum (s t : Finset ℕ) (a b : ℕ → ℂ) (K : ℕ) : ℂ :=
  ∑ m ∈ s, a m * ∑ n ∈ t, if m * n ≤ K then b n * parityChar (m * n) else 0

lemma cutoffBilinearSum_swap (s t : Finset ℕ) (a b : ℕ → ℂ) (K : ℕ) :
    cutoffBilinearSum s t a b K = cutoffBilinearSum t s b a K := by
  unfold cutoffBilinearSum
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro m hm
  rw [𝓑            n m]
  by_cases h : m * n ≤ K <;> simp [h] <;> ring

/-- A row-dependent product cutoff costs only a logarithm in the inner endpoint. -/
lemma norm_cutoffBilinearSum_le (s t : Finset ℕ) (M N Q K : ℕ)
    (hs : s ⊆ Icc 1 M) (ht : t ⊆ Icc 1 N) (hNQ : N < Q)
    (a b : ℕ → ℂ) (ha : ∀ m ∈ s, ‖a m‖ ≤ 1) (hb : ∀ n ∈ t, ‖b n‖ ≤ 1)
    (B : ℝ) (hB : 0 ≤ B)
    (hrect : ∀ g : ℕ → ℂ, (∀ n ∈ Icc 1 N, ‖g n‖ ≤ 1) →
      (∑ m ∈ Icc 1 M, ‖∑ n ∈ Icc 1 N, g n * parityChar (m * n)‖) ≤ B) :
    ‖cutoffBilinearSum s t a b K‖ ≤ (4 + 2 * 𝒪        Q) * B := by
  have hQ : Q ≠ 0 := by omega
  letI : NeZero Q := ⟨hQ⟩
  let b' : ℕ → ℂ := fun n => if n ∈ t then b n else 0
  let F : ℕ → ℕ → ℂ := fun m n => b' n * parityChar (m * n)
  let len : ℕ → ℕ := fun m => min N (K / m) + 1
  have hb' (n : ℕ) (_ : n ∈ Icc 1 N) : ‖b' n‖ ≤ 1 := by
    dsimp [b']
    split_ifs with hn
    · exact hb n hn
    · simp
  have hlen (m : ℕ) (_ : m ∈ s) : 0 + len m ≤ Q := by
    dsimp [len]
    have := min_le_left N (K / m)
    omega
  have hind (m : ℕ) (hm : m ∈ s) (n : ℕ) (hn : n ∈ Icc 1 N) :
      intervalIndicator 0 (len m) (n : ZMod Q) = if m * n ≤ K then 1 else 0 := by
    have hm0 : 0 < m := (mem_Icc.mp (hs hm)).1
    have hnN : n ≤ N := (mem_Icc.mp hn).2
    have hnQ : n < Q := hnN.trans_lt hNQ
    have he : n < min N (K / m) + 1 ↔ m * n ≤ K := by
      rw [𝔇              , le_min_iff, and_iff_right hnN,
        𝓛                     hm0, 𝓑            n m]
    simp only [intervalIndicator, len, 𝓃                      hnQ,
      𝕍          , true_and, zero_add, he]
  have hrows (h : ZMod Q) :
      (∑ m ∈ s, ‖∑ n ∈ Icc 1 N, F m n * 𝒢               (h * (n : ZMod Q))‖) ≤ B := by
    let g : ℕ → ℂ := fun n => b' n * 𝒢               (h * (n : ZMod Q))
    have hg (n : ℕ) (hn : n ∈ Icc 1 N) : ‖g n‖ ≤ 1 := by
      simpa only [g, norm_mul, norm_stdAddChar, mul_one] using hb' n hn
    calc
      _ ≤ ∑ m ∈ Icc 1 M,
          ‖∑ n ∈ Icc 1 N, F m n * 𝒢               (h * (n : ZMod Q))‖ :=
        sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => norm_nonneg _)
      _ = ∑ m ∈ Icc 1 M, ‖∑ n ∈ Icc 1 N, g n * parityChar (m * n)‖ := by
        apply sum_congr rfl
        intro m hm
        congr 1
        apply sum_congr rfl
        intro n hn
        dsimp [F, g]
        ring
      _ ≤ B := hrect g hg
  have hroweq (m : ℕ) (hm : m ∈ s) :
      (∑ n ∈ t, if m * n ≤ K then b n * parityChar (m * n) else 0) =
      ∑ n ∈ Icc 1 N, intervalIndicator 0 (len m) (n : ZMod Q) * F m n := by
    have he : (∑ n ∈ Icc 1 N, intervalIndicator 0 (len m) (n : ZMod Q) * F m n) =
        ∑ n ∈ t, intervalIndicator 0 (len m) (n : ZMod Q) * F m n := by
      symm
      apply sum_subset ht
      intro n hn hnt
      simp [F, b', hnt]
    rw [he]
    apply sum_congr rfl
    intro n hn
    rw [hind m hm n (ht hn)]
    simp only [F, b', if_pos hn]
    split_ifs <;> simp
  have hcut := interval_cutoff_rows_le s (Icc 1 N) (fun _ => 0) len F hlen B hB hrows
  calc
    _ ≤ ∑ m ∈ s, ‖a m * ∑ n ∈ t,
        if m * n ≤ K then b n * parityChar (m * n) else 0‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ s, ‖∑ n ∈ Icc 1 N,
        intervalIndicator 0 (len m) (n : ZMod Q) * F m n‖ := by
      apply sum_le_sum
      intro m hm
      rw [norm_mul, hroweq m hm]
      exact (mul_le_mul_of_nonneg_right (ha m hm) (norm_nonneg _)).trans_eq (one_mul _)
    _ ≤ _ := hcut

lemma norm_cutoff_decimal_box_le (s t : Finset ℕ) (μ ν L K : ℕ)
    (hs : s ⊆ Icc 1 (10 ^ μ)) (ht : t ⊆ Icc 1 (10 ^ ν))
    (hνL : ν ≤ L) (hsize : μ + ν ≤ L + 2)
    (a b : ℕ → ℂ) (ha : ∀ m ∈ s, ‖a m‖ ≤ 1) (hb : ∀ n ∈ t, ‖b n‖ ≤ 1)
    (C α : ℝ) (hC : 0 ≤ C) (hα : 0 ≤ α)
    (hrect : ∀ g : ℕ → ℂ, (∀ n ∈ Icc 1 (10 ^ ν), ‖g n‖ ≤ 1) →
      (∑ m ∈ Icc 1 (10 ^ μ), ‖∑ n ∈ Icc 1 (10 ^ ν), g n * parityChar (m * n)‖) ≤
        C * (10 : ℝ) ^ (α * (μ + ν : ℕ))) :
    ‖cutoffBilinearSum s t a b K‖ ≤
      22 * C * (L + 1 : ℝ) * (10 : ℝ) ^ (α * (L + 2 : ℕ)) := by
  have hNQ : 10 ^ ν < 10 ^ (ν + 1) := by
    rw [pow_succ]
    have hp : 0 < 10 ^ ν := by positivity
    omega
  have hcut := norm_cutoffBilinearSum_le s t (10 ^ μ) (10 ^ ν) (10 ^ (ν + 1)) K
    hs ht hNQ a b ha hb _ (by positivity) hrect
  have hlog10 : 𝒪        10 ≤ (9 : ℝ) := by
    linarith only [𝓽                          (by norm_num : (0 : ℝ) < 10)]
  have hlog : 4 + 2 * 𝒪        ((10 ^ (ν + 1) : ℕ) : ℝ) ≤ 22 * (L + 1 : ℝ) := by
    rw [𝓖           , 𝒶             , 𝔒           ]
    have hh := mul_le_mul_of_nonneg_left hlog10 (𝒥               (ν + 1))
    have hν : (ν : ℝ) ≤ L := by exact_mod_cast hνL
    have hL0 : (0 : ℝ) ≤ L := 𝒥               L
    push_cast at hh ⊢
    nlinarith only [hh, hν, hL0]
  have hp : (10 : ℝ) ^ (α * (μ + ν : ℕ)) ≤ (10 : ℝ) ^ (α * (L + 2 : ℕ)) :=
    𝒬                                (by norm_num)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hsize) hα)
  calc
    _ ≤ (4 + 2 * 𝒪        ((10 ^ (ν + 1) : ℕ) : ℝ)) *
        (C * (10 : ℝ) ^ (α * (μ + ν : ℕ))) := hcut
    _ ≤ (22 * (L + 1 : ℝ)) * (C * (10 : ℝ) ^ (α * (L + 2 : ℕ))) :=
      mul_le_mul hlog (mul_le_mul_of_nonneg_left hp hC) (by positivity) (by positivity)
    _ = _ := by ring

lemma cutoffBilinearSum_decimalShells (L K : ℕ) (a b : ℕ → ℂ) :
    cutoffBilinearSum (Ioc 1 (10 ^ L)) (Ioc 1 (10 ^ L)) a b K =
      ∑ j ∈ range L, ∑ i ∈ range L,
        cutoffBilinearSum (decimalShell j) (decimalShell i) a b K := by
  unfold cutoffBilinearSum
  rw [sum_decimalShells]
  simp_rw [sum_decimalShells, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [sum_comm]

lemma cutoffBilinearSum_eq_zero_left (s t : Finset ℕ) (a b : ℕ → ℂ) (K : ℕ)
    (ha : ∀ m ∈ s, a m = 0) : cutoffBilinearSum s t a b K = 0 := by
  unfold cutoffBilinearSum
  apply sum_eq_zero
  intro m hm
  rw [ha m hm, zero_mul]

lemma cutoffBilinearSum_eq_zero_right (s t : Finset ℕ) (a b : ℕ → ℂ) (K : ℕ)
    (hb : ∀ n ∈ t, b n = 0) : cutoffBilinearSum s t a b K = 0 := by
  rw [cutoffBilinearSum_swap]
  exact cutoffBilinearSum_eq_zero_left t s b a K hb

lemma cutoffBilinearSum_eq_zero_product (s t : Finset ℕ) (a b : ℕ → ℂ) (K : ℕ)
    (hprod : ∀ m ∈ s, ∀ n ∈ t, K < m * n) : cutoffBilinearSum s t a b K = 0 := by
  unfold cutoffBilinearSum
  apply sum_eq_zero
  intro m hm
  have he : (∑ n ∈ t, if m * n ≤ K then b n * parityChar (m * n) else 0) = 0 := by
    apply sum_eq_zero
    intro n hn
    exact if_neg (𝔄                (hprod m hm n hn))
  rw [he, mul_zero]

/-- Decimal shells convert the smaller-variable rectangular estimate to an
arbitrary hyperbolic prefix. Both coefficients vanish below the same cutoff. -/
lemma norm_tail_square_of_rectangles (L k K : ℕ) (hK : K ≤ 10 ^ L)
    (a b : ℕ → ℂ)
    (ha : ∀ m ∈ Icc 1 (10 ^ L), ‖a m‖ ≤ 1)
    (hb : ∀ n ∈ Icc 1 (10 ^ L), ‖b n‖ ≤ 1)
    (ha0 : ∀ m ≤ 10 ^ k, a m = 0) (hb0 : ∀ n ≤ 10 ^ k, b n = 0)
    (C α : ℝ) (hC : 0 ≤ C) (hα : 0 ≤ α)
    (hrect : ∀ μ ν : ℕ, μ ≤ ν → k < μ → μ + ν ≤ L + 2 →
      ∀ g : ℕ → ℂ, (∀ n ∈ Icc 1 (10 ^ ν), ‖g n‖ ≤ 1) →
      (∑ m ∈ Icc 1 (10 ^ μ), ‖∑ n ∈ Icc 1 (10 ^ ν), g n * parityChar (m * n)‖) ≤
        C * (10 : ℝ) ^ (α * (μ + ν : ℕ))) :
    ‖cutoffBilinearSum (Ioc 1 (10 ^ L)) (Ioc 1 (10 ^ L)) a b K‖ ≤
      22 * C * (L + 1 : ℝ) ^ 3 * (10 : ℝ) ^ (α * (L + 2 : ℕ)) := by
  let T : ℝ := 22 * C * (L + 1 : ℝ) * (10 : ℝ) ^ (α * (L + 2 : ℕ))
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hsub (j : ℕ) (hj : j < L) : decimalShell j ⊆ Icc 1 (10 ^ L) := by
    intro n hn
    obtain ⟨hn1, hnhi⟩ := mem_Icc.mp (decimalShell_subset j hn)
    exact mem_Icc.mpr ⟨hn1, hnhi.trans (𝓉                    (by decide) (by omega))⟩
  have hbox (j : ℕ) (hj : j ∈ range L) (i : ℕ) (hi : i ∈ range L) :
      ‖cutoffBilinearSum (decimalShell j) (decimalShell i) a b K‖ ≤ T := by
    have hjL := mem_range.mp hj
    have hiL := mem_range.mp hi
    by_cases hjk : j < k
    · rw [cutoffBilinearSum_eq_zero_left _ _ _ _ _ (by
        intro m hm
        apply ha0
        exact (mem_Ioc.mp hm).2.trans (𝓉                    (by decide) (by omega))), norm_zero]
      exact hT
    by_cases hik : i < k
    · rw [cutoffBilinearSum_eq_zero_right _ _ _ _ _ (by
        intro n hn
        apply hb0
        exact (mem_Ioc.mp hn).2.trans (𝓉                    (by decide) (by omega))), norm_zero]
      exact hT
    by_cases hsize : (j + 1) + (i + 1) ≤ L + 2
    · rcases le_total (j + 1) (i + 1) with hji | hij
      · exact norm_cutoff_decimal_box_le _ _ (j + 1) (i + 1) L K
          (decimalShell_subset j) (decimalShell_subset i) (by omega) hsize a b
          (fun m hm => ha m (hsub j hjL hm)) (fun n hn => hb n (hsub i hiL hn))
          C α hC hα (hrect (j + 1) (i + 1) hji (by omega) hsize)
      · rw [cutoffBilinearSum_swap]
        have hsize' : (i + 1) + (j + 1) ≤ L + 2 := by omega
        exact norm_cutoff_decimal_box_le _ _ (i + 1) (j + 1) L K
          (decimalShell_subset i) (decimalShell_subset j) (by omega) hsize' b a
          (fun n hn => hb n (hsub i hiL hn)) (fun m hm => ha m (hsub j hjL hm))
          C α hC hα (hrect (i + 1) (j + 1) hij (by omega) hsize')
    · rw [cutoffBilinearSum_eq_zero_product _ _ _ _ _ (by
        intro m hm n hn
        have hmlo := (mem_Ioc.mp hm).1
        have hnlo := (mem_Ioc.mp hn).1
        have hp : 0 < 10 ^ i := by positivity
        have hpow : 10 ^ L ≤ 10 ^ (j + i) := 𝓉                    (by decide) (by omega)
        have hmn : 10 ^ (j + i) < m * n := by
          rw [pow_add]
          exact (Nat.mul_lt_mul_of_pos_right hmlo hp).trans_le (𝓌                   m hnlo.le)
        exact (hK.trans hpow).trans_lt hmn), norm_zero]
      exact hT
  rw [cutoffBilinearSum_decimalShells]
  calc
    _ ≤ ∑ j ∈ range L, ‖∑ i ∈ range L,
        cutoffBilinearSum (decimalShell j) (decimalShell i) a b K‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ range L, ∑ i ∈ range L,
        ‖cutoffBilinearSum (decimalShell j) (decimalShell i) a b K‖ :=
      sum_le_sum (fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ j ∈ range L, ∑ i ∈ range L, T :=
      sum_le_sum (fun j hj => sum_le_sum (fun i hi => hbox j hj i hi))
    _ = (L : ℝ) ^ 2 * T := by simp; ring
    _ ≤ (L + 1 : ℝ) ^ 2 * T := mul_le_mul_of_nonneg_right
      (by
        have hLr : (0 : ℝ) ≤ L := 𝒥               L
        nlinarith only [hLr]) hT
    _ = _ := by dsimp [T]; ring

lemma sum_hyperbola_eq_square {R : Type*} [AddCommMonoid R]
    (N Q : ℕ) (hNQ : N ≤ Q) (F : ℕ → ℕ → R) :
    (∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 (N / m), F m n) =
      ∑ m ∈ Icc 1 Q, ∑ n ∈ Icc 1 Q, if m * n ≤ N then F m n else 0 := by
  classical
  have hinner (m : ℕ) (hm : 0 < m) :
      (∑ n ∈ Icc 1 (N / m), F m n) =
        ∑ n ∈ Icc 1 Q, if m * n ≤ N then F m n else 0 := by
    have hdiv : N / m ≤ Q := (𝓸               N m).trans hNQ
    calc
      _ = ∑ n ∈ Icc 1 (N / m), if m * n ≤ N then F m n else 0 := by
        apply sum_congr rfl
        intro n hn
        have hp : m * n ≤ N := by
          rw [𝓑           ]
          exact (𝓛                     hm).mp (mem_Icc.mp hn).2
        rw [if_pos hp]
      _ = _ := by
        apply sum_subset
        · intro n hn
          exact mem_Icc.mpr ⟨(mem_Icc.mp hn).1, (mem_Icc.mp hn).2.trans hdiv⟩
        · intro n hn hn'
          apply if_neg
          intro hp
          apply hn'
          apply mem_Icc.mpr
          exact ⟨(mem_Icc.mp hn).1, (𝓛                     hm).mpr (by simpa [𝓑           ] using hp)⟩
  calc
    _ = ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 Q, if m * n ≤ N then F m n else 0 :=
      sum_congr rfl (fun m hm => hinner m (mem_Icc.mp hm).1)
    _ = _ := by
      apply sum_subset
      · intro m hm
        exact mem_Icc.mpr ⟨(mem_Icc.mp hm).1, (mem_Icc.mp hm).2.trans hNQ⟩
      · intro m hm hm'
        have hmN : N < m := by
          have hm1 := (mem_Icc.mp hm).1
          simp only [mem_Icc] at hm'
          omega
        apply sum_eq_zero
        intro n hn
        have hp := 𝔲                       m (mem_Icc.mp hn).1
        exact if_neg (𝔄                (hmN.trans_le hp))

lemma cutoffBilinearSum_Icc_eq_Ioc (Q K : ℕ) (a b : ℕ → ℂ)
    (ha1 : a 1 = 0) (hb1 : b 1 = 0) :
    cutoffBilinearSum (Icc 1 Q) (Icc 1 Q) a b K =
      cutoffBilinearSum (Ioc 1 Q) (Ioc 1 Q) a b K := by
  have hsub : Ioc 1 Q ⊆ Icc 1 Q := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hn
    exact mem_Icc.mpr ⟨by omega, hhi⟩
  unfold cutoffBilinearSum
  calc
    _ = ∑ m ∈ Ioc 1 Q, a m * ∑ n ∈ Icc 1 Q,
        if m * n ≤ K then b n * parityChar (m * n) else 0 := by
      symm
      apply sum_subset hsub
      intro m hm hm'
      have hm1 : m = 1 := by
        simp only [mem_Icc, mem_Ioc] at hm hm'
        omega
      simp [hm1, ha1]
    _ = _ := by
      apply sum_congr rfl
      intro m hm
      congr 1
      symm
      apply sum_subset hsub
      intro n hn hn'
      have hn1 : n = 1 := by
        simp only [mem_Icc, mem_Ioc] at hn hn'
        omega
      simp [hn1, hb1]

/-- The normalized unit-coefficient tail estimate, including the hyperbolic cutoff,
feeds Vaughan's identity with only polynomial losses in the decimal length. -/
lemma vaughan_tail_of_rectangle_bound {c C τ : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hτ : τ ≤ 1)
    (hrect : ∀ μ ν : ℕ, μ ≤ ν → c * (μ + ν : ℕ) / 6 ≤ μ →
      ∀ b : ℕ → ℂ, (∀ n ∈ Icc 1 (10 ^ ν), ‖b n‖ ≤ 1) →
        positiveBilinearL1 μ ν b ≤ C * (10 : ℝ) ^ ((1 - τ) * (μ + ν : ℕ)))
    (L N : ℕ) (hL : 4 ≤ L) (hN : N ≤ 10 ^ L) :
    let U : ℕ := 10 ^ ⌊c * L / 4⌋₊
    ‖∑ n ∈ Icc 1 N, ((arithTail U muR * vaughanB U) n : ℂ) * parityChar n‖ ≤
      200 * C * (L + 1 : ℝ) ^ 4 * (10 : ℝ) ^ ((1 - τ) * (L + 2 : ℕ)) := by
  dsimp only
  let k : ℕ := ⌊c * L / 4⌋₊
  let U : ℕ := 10 ^ k
  let G : ℝ := 𝒪        ((10 : ℝ) ^ L)
  let a : ℕ → ℂ := fun n => (arithTail U muR n : ℂ)
  let b : ℕ → ℂ := fun n => (vaughanB U n : ℂ) / (G : ℂ)
  have hG : 0 < G := by
    dsimp [G]
    rw [𝔒           ]
    exact mul_pos (by exact_mod_cast (by omega : 0 < L)) (𝓹            (by norm_num))
  have hGc : (G : ℂ) ≠ 0 := by exact_mod_cast hG.ne'
  have ha (m : ℕ) (_ : m ∈ Icc 1 (10 ^ L)) : ‖a m‖ ≤ 1 := by
    simpa only [a, 𝓊                , 𝒹               ] using abs_arithTail_muR_le_one U m
  have hb (n : ℕ) (hn : n ∈ Icc 1 (10 ^ L)) : ‖b n‖ ≤ 1 := by
    simp only [b, norm_div, 𝓊                , 𝒹               ,
      abs_of_nonneg (vaughanB_nonneg U n), abs_of_pos hG]
    apply (div_le_one hG).mpr
    exact (vaughanB_le_log U n).trans (log_nat_le_decimal (mem_Icc.mp hn).2)
  have ha0 (m : ℕ) (hm : m ≤ 10 ^ k) : a m = 0 := by
    simp [a, arithTail_apply, U, 𝔚                hm]
  have hb0 (n : ℕ) (hn : n ≤ 10 ^ k) : b n = 0 := by
    simp only [b, vaughanB_eq_zero U n hn, 𝔍                  , zero_div]
  have hunit := norm_tail_square_of_rectangles L k N hN a b ha hb ha0 hb0
    C (1 - τ) hC (sub_nonneg.mpr hτ) (by
      intro μ ν hμν hμ hsize g hg
      exact hrect μ ν hμν (decimal_window_of_shell hc hL hμ hsize) g hg)
  have hU1 : 1 ≤ 10 ^ k := one_le_pow₀ (by decide)
  have hscale (n : ℕ) : (G : ℂ) * b n = (vaughanB U n : ℂ) := by
    dsimp [b]
    field_simp
  have he : (∑ n ∈ Icc 1 N, ((arithTail U muR * vaughanB U) n : ℂ) * parityChar n) =
      (G : ℂ) * cutoffBilinearSum (Ioc 1 (10 ^ L)) (Ioc 1 (10 ^ L)) a b N := by
    rw [weighted_real_convolution_hyperbola,
      sum_hyperbola_eq_square N (10 ^ L) hN]
    rw [← cutoffBilinearSum_Icc_eq_Ioc _ _ a b (ha0 1 hU1) (hb0 1 hU1)]
    unfold cutoffBilinearSum
    rw [mul_sum]
    apply sum_congr rfl
    intro m hm
    rw [mul_sum, mul_sum]
    apply sum_congr rfl
    intro n hn
    by_cases hp : m * n ≤ N
    · simp only [if_pos hp]
      change (a m * (vaughanB U n : ℂ)) * parityChar (m * n) = _
      rw [← hscale n]
      ring
    · simp [hp]
  change ‖∑ n ∈ Icc 1 N, ((arithTail U muR * vaughanB U) n : ℂ) * parityChar n‖ ≤ _
  rw [he, norm_mul, 𝓊                , 𝒹               , abs_of_pos hG]
  calc
    _ ≤ G * (22 * C * (L + 1 : ℝ) ^ 3 * (10 : ℝ) ^ ((1 - τ) * (L + 2 : ℕ))) :=
      mul_le_mul_of_nonneg_left hunit hG.le
    _ ≤ (9 * (L + 1 : ℝ)) *
        (22 * C * (L + 1 : ℝ) ^ 3 * (10 : ℝ) ^ ((1 - τ) * (L + 2 : ℕ))) :=
      mul_le_mul_of_nonneg_right (log_decimal_le L) (by positivity)
    _ = 198 * C * (L + 1 : ℝ) ^ 4 * (10 : ℝ) ^ ((1 - τ) * (L + 2 : ℕ)) := by ring
    _ ≤ _ := by gcongr; norm_num

end P259


/- VaughanAssembly.lean -/

open scoped BigOperators

namespace P259

lemma mangoldtSum_vaughan_norm_bound (U N : ℕ) :
    ‖mangoldtSum N‖ ≤
      ‖∑ n ∈ 𝒦          1 N,
        (arithCut U 𝒞                              n : ℂ) * parityChar n‖ +
      ‖∑ n ∈ 𝒦          1 N,
        ((arithCut U muR * 𝒵                     ) n : ℂ) * parityChar n‖ +
      ‖∑ n ∈ 𝒦          1 N,
        ((vaughanA U U * zetaR) n : ℂ) * parityChar n‖ +
      ‖∑ n ∈ 𝒦          1 N,
        ((arithTail U muR * vaughanB U) n : ℂ) * parityChar n‖ := by
  rw [mangoldtSum_eq_Icc, vaughan_weighted_sum U U]
  exact (norm_add_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)

lemma DecimalBounds.mangoldtSum_typeI_tail_bound {c η : ℝ} (hb : DecimalBounds c η)
    (L N : ℕ) (hN : N ≤ 10 ^ L) :
    ‖mangoldtSum N‖ ≤
      3000 * (L + 1 : ℝ) ^ 2 * (10 : ℝ) ^ ((1 - c / 2) * L) +
      ‖∑ n ∈ 𝒦          1 N,
        ((arithTail (10 ^ ⌊c * L / 4⌋₊) muR *
          vaughanB (10 ^ ⌊c * L / 4⌋₊)) n : ℂ) * parityChar n‖ := by
  let U := 10 ^ ⌊c * L / 4⌋₊
  have h0 := vaughan_short_sum_le L U N hN
  have h1 := hb.vaughan_first_typeI_le L U N hN
  have h2 := hb.vaughan_second_typeI_le L U N hN
  have hs := add_le_add (add_le_add h0 h1) h2
  have hscalar := typeI_scalar_sum_le hb.c_pos.le hb.c_small L
  change (U : ℝ) * 𝒪        ((10 : ℝ) ^ L) +
    (U : ℝ) * (201 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L) *
      𝒪        ((10 : ℝ) ^ L)) +
    (U : ℝ) ^ 2 * (𝒪        ((10 : ℝ) ^ L) *
      (101 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L))) ≤ _ at hscalar
  have h2eq : ((U * U : ℕ) : ℝ) = (U : ℝ) ^ 2 := by push_cast; ring
  rw [h2eq] at hs
  exact (mangoldtSum_vaughan_norm_bound U N).trans
    (add_le_add (hs.trans hscalar) le_rfl)

lemma decimal_mangoldt_saving_of_tail {c η τ K : ℝ} (hb : DecimalBounds c η)
    (hτ : 0 < τ) (hτc : τ ≤ c / 2) (hK : 0 < K)
    (htail : ∀ L N : ℕ, 4 ≤ L → N ≤ 10 ^ L →
      ‖∑ n ∈ 𝒦          1 N,
        ((arithTail (10 ^ ⌊c * L / 4⌋₊) muR *
          vaughanB (10 ^ ⌊c * L / 4⌋₊)) n : ℂ) * parityChar n‖ ≤
      K * (L + 1 : ℝ) ^ 4 * (10 : ℝ) ^ ((1 - τ) * ((L : ℝ) + 2))) :
    ∃ C : ℝ, 0 < C ∧ ∀ L N : ℕ, 4 ≤ L → N ≤ 10 ^ L →
      ‖mangoldtSum N‖ ≤ C * (10 : ℝ) ^ ((1 - τ / 2) * L) := by
  obtain ⟨A, hA, hpoly⟩ := exists_polynomial_decimal_bound 4 (show 0 < τ / 2 by positivity)
  refine ⟨(3000 + 100 * K) * A, by positivity, ?_⟩
  intro L N hL hN
  have hT : 1 ≤ (L + 1 : ℝ) := by have : (0 : ℝ) ≤ L := 𝒥               L; linarith
  have h24 : (L + 1 : ℝ) ^ 2 ≤ (L + 1 : ℝ) ^ 4 :=
    pow_le_pow_right₀ hT (by decide)
  have hpow : (10 : ℝ) ^ ((1 - c / 2) * L) ≤
      (10 : ℝ) ^ ((1 - τ) * L) := by
    apply 𝒬                                (by norm_num)
    exact mul_le_mul_of_nonneg_right (by linarith) (𝒥               L)
  have hshift : (10 : ℝ) ^ ((1 - τ) * ((L : ℝ) + 2)) ≤
      100 * (10 : ℝ) ^ ((1 - τ) * L) := by
    calc
      _ ≤ (10 : ℝ) ^ ((1 - τ) * L + 2) := by
        apply 𝒬                                (by norm_num)
        nlinarith
      _ = _ := by
        rw [𝒸             (by norm_num : (0 : ℝ) < 10)]
        norm_num
        ring
  have hI : 3000 * (L + 1 : ℝ) ^ 2 * (10 : ℝ) ^ ((1 - c / 2) * L) ≤
      3000 * (L + 1 : ℝ) ^ 4 * (10 : ℝ) ^ ((1 - τ) * L) :=
    mul_le_mul (mul_le_mul_of_nonneg_left h24 (by norm_num)) hpow
      (by positivity) (by positivity)
  have hII := (htail L N hL hN).trans
    (mul_le_mul_of_nonneg_left hshift (by positivity : 0 ≤ K * (L + 1 : ℝ) ^ 4))
  have htotal := (hb.mangoldtSum_typeI_tail_bound L N hN).trans (add_le_add hI hII)
  calc
    _ ≤ (3000 + 100 * K) * (L + 1 : ℝ) ^ 4 *
        (10 : ℝ) ^ ((1 - τ) * L) := by
      exact htotal.trans_eq (by ring)
    _ ≤ (3000 + 100 * K) * (A * (10 : ℝ) ^ ((τ / 2) * L)) *
        (10 : ℝ) ^ ((1 - τ) * L) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hpoly L) (by positivity)) (by positivity)
    _ = _ := by
      calc
        _ = ((3000 + 100 * K) * A) *
            ((10 : ℝ) ^ ((τ / 2) * L) * (10 : ℝ) ^ ((1 - τ) * L)) := by ring
        _ = _ := by
          rw [← 𝒸             (by norm_num)]
          congr 2
          ring

end P259


open Filter
open scoped Topology
/-- Identify the prime-counting limit with the reduction target. -/
theorem P259.target_of_signed_cancellation
    (h : Tendsto (fun n : ℕ => P259.signedPrimeSum n / n.primeCounting)
      atTop (𝓝 0)) : OMA.R_oeis_a397047_R1.H1 := by
  unfold OMA.R_oeis_a397047_R1.H1
  apply (P259.density_of_signed_cancellation h).congr'
  apply 𝔉                          
  intro n
  apply congrArg (fun k : ℕ => (k : ℝ) / (n.primeCounting : ℝ))
  unfold P259.evenPrimeCount
  apply congrArg Ğ          
  apply Ė                  
  intro p hp
  rfl


open Filter
open scoped Topology

theorem OMA.solution : OMA.R_oeis_a397047_R1.H1 := by
  obtain ⟨c, η, hb⟩ := P259.exists_decimalBounds
  have hc : 0 < c := hb.c_pos
  have hcsmall : c < 1 / 100 := hb.c_small
  obtain ⟨C, hC, hrect⟩ := P259.exists_typeII_rectangle_bound hb
  let τ : ℝ := c ^ 2 / 96
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτc : τ ≤ c / 2 := by
    have hp := mul_nonneg hc.le (show 0 ≤ 48 - c by linarith)
    dsimp [τ]
    nlinarith only [hp]
  have hτone : τ ≤ 1 := by linarith
  obtain ⟨D, hD, hlarge⟩ := P259.decimal_mangoldt_saving_of_tail hb hτ hτc
    (show 0 < 200 * C by positivity) (by
      intro L N hL hN
      have h := P259.vaughan_tail_of_rectangle_bound hc hC.le hτone hrect L N hL hN
      simpa only [𝔓           , 𝒶             ] using h)
  have hall := P259.decimal_mangoldt_uniform_of_large_scales hD.le
    (show 0 ≤ 1 - τ / 2 by linarith) 4
    (fun L hL N hN => hlarge L N hL hN)
  have hcancel := P259.signed_cancellation_of_decimal_mangoldt
    (C := D * (10 : ℝ) ^ ((1 - τ / 2) * 4)) (σ := τ / 2)
    (by positivity) (by positivity) (by linarith) hall
  exact P259.target_of_signed_cancellation hcancel
