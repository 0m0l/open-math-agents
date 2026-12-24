import OMAReductions.R_Erdos5_erdos_5_variants_hildebrand_maier_R1_H1_R1_H1_R1_H2_R1
import Mathlib
open ArithmeticFunction renaming vonMangoldt → 𝒧,moebius → 𝒲,vonMangoldt_apply_prime → 𝓻,isMultiplicative_zeta → 𝔲,zeta → Đ,vonMangoldt_le_log → đ,one_apply → Ē,mul_zeta_apply → ē,mul_apply → Ĕ,moebius_ne_zero_iff_squarefree → ĕ,moebius_apply_prime → Ė,isMultiplicative_moebius → ė,add_apply → Ę,abs_moebius_le_one → ę
open ArithmeticFunction.IsMultiplicative renaming prod_primeFactors → 𝕮,map_prod → 𝕯
open Complex renaming exp → 𝒴,ofReal_zero → 𝒸,ofReal_mul → 𝒾,ofReal_natCast → 𝓀,norm_real → 𝓃,ofReal_sum → 𝓇,I → 𝓛,continuous_re → 𝓫,ofReal_pow → 𝓶,continuous_ofReal → 𝓺,mul_re → 𝓽,ofReal_div → 𝔁,ofRealCLM → 𝔆,norm_exp → 𝔋,ofReal_inv → 𝔖,re_sum → 𝔚,ofReal_re → 𝔛,ofReal_im → 𝔜,ofReal_sub → 𝔳,real_smul → 𝕁,exp_sum → 𝕎,neg_re → 𝕒,norm_natCast → 𝕓,natCast_log → 𝕗,ofReal_one → 𝕚,exp_add → 𝕶,neg_im → 𝕹,ofReal_intCast → 𝖃,ofReal_prod → 𝖑,re_le_norm → 𝖖,div_re → Ą,add_re → ą,re → ģ,one_re → ņ,ofReal_add → Ň,ofRealHom → ň
open Filter.Eventually renaming of_forall → 𝔝
open Finset renaming univ → 𝒝,mem_filter → 𝒞,sum_congr → 𝒡,mem_univ → 𝒥,mul_sum → 𝒦,sum_le_sum → 𝒨,Ioc → 𝒩,mem_image → 𝒯,mem_Ioc → 𝒰,Icc → 𝒶,sum_filter → 𝒹,sum_add_distrib → 𝒺,sum_le_sum_of_subset_of_nonneg → 𝒼,sum_nonneg → 𝒽,sum_coe_sort → 𝒿,card_univ → 𝓁,sum_const → 𝓂,prod_congr → 𝓄,sum_sub_distrib → 𝓆,prod_le_prod → 𝓉,sum_div → 𝓊,mem_Icc → 𝓋,sum_comm → 𝓏,mem_insert_of_mem → 𝓐,prod_mul_distrib → 𝓒,mem_range → 𝓗,mem_insert_self → 𝓘,card_image_of_injective → 𝓙,sum_mul → 𝓜,card_le_card_of_injOn → 𝓱,range → 𝓳,mem_erase → 𝓵,mem_product → 𝓷,induction_on → 𝓾,card_le_card → 𝓿,mem_Ico → 𝔀,sum_mul_sum → 𝔂,sum_subset → 𝔉,sum_equiv → 𝔌,sum_product' → 𝔏,prod_pos → 𝔔,sum_eq_zero → 𝔗,mem_image_of_mem → 𝔙,dvd_lcm → 𝔞,prod_const → 𝔟,sum_neg_distrib → 𝔢,dvd_prod_of_mem → 𝔣,sum_apply → 𝔦,le_sup → 𝔧,single_le_sum → 𝔨,prod_coe_sort → 𝔩,card_insert_of_notMem → 𝔭,powersetCard → 𝔯,mem_powerset → 𝔰,sum_Ico_eq_sum_range → 𝔱,ext_iff → 𝔵,sum_subtype → 𝔶,subset_univ → 𝔷,prod_insert → 𝔸,mem_biUnion → 𝔹,image_image → 𝔺,card_image_of_injOn → 𝔾,abs_sum_le_sum_abs → 𝕃,sum_insert → 𝕄,mem_insert → 𝕅,sum_image → 𝕉,prod_inv_distrib → 𝕊,Ico → 𝕍,filter_subset → 𝕔,card_le_univ → 𝕙,prod_filter → 𝕜,mem_subtype → 𝕝,eq_empty_iff_forall_notMem → 𝕟,sum_ite_eq → 𝕡,range_mono → 𝕢,sum_le_univ_sum_of_nonneg → 𝕥,sum_fiberwise_of_maps_to → 𝕭,mem_sigma → 𝕱,sum_mul_sq_le_sq_mul_sq → 𝕲,nonempty_iff_ne_empty → 𝕸,prod_subtype_of_mem → 𝕾,prod_ne_zero_iff → 𝖂,card_singleton → 𝖇,card_filter_le → 𝖈,sum_singleton → 𝖍,sum_erase_add → 𝖎,disjoint_left → 𝖏,card_image_le → 𝖐,sum_powerset → 𝖔,notMem_erase → 𝖕,prod_nonneg → 𝖘,prod_le_one → 𝖙,card_le_one → 𝖚,lcm_insert → 𝖞,mem_coe → č,lcm_dvd → Ď,sup_le → Ĝ,prod → Ģ,ext → Ĩ
open Fintype renaming card → 𝒣,mem_piFinset → 𝒭,card_fin → 𝓅,sum_equiv → 𝓚,piFinset → 𝓥,sum_prod_type → 𝓪,equivFin → 𝓴,card_perm → 𝕞,prod_sum → 𝕫,card_fun → 𝕬,card_congr → 𝖓,sum_mul_sum → Ŀ,prod_equiv → ŀ,ofInjective → Ł,card_subtype_compl → ł,card_piFinset → Ń,card_finset → ń,card_coe → Ņ
open Function renaming Injective → 𝒢,comp_def → 𝒷,comp_apply → 𝓈,Surjective → 𝓨,support → Ļ,id_def → ļ,Bijective → ľ
open Int renaming natAbs_natCast → 𝔄,emod_eq_emod_iff_emod_sub_eq_zero → 𝔓,dvd_of_emod_eq_zero → 𝕏,natAbs_dvd_natAbs → 𝕖,natAbs → 𝕦,natAbs_eq_zero → ă,natAbs_sub_le → Č,natCast_inj → ĝ
open List renaming map_map → 𝖋,map_cons → Ġ,finRange → ġ
open NNReal renaming coe_nonneg → 𝔈,mk → 𝕕,coe_le_coe → 𝖝,coe_mk → ě
open Nat renaming Primes → 𝒠,Prime → 𝒳,cast_nonneg → 𝒵,ModEq → 𝓍,modEq_zero_iff_dvd → 𝓎,prod_primeFactors_of_squarefree → 𝓠,primesLE → 𝓢,cast_add → 𝓣,Coprime → 𝓦,mem_primeFactors → 𝓧,mem_divisors → 𝓭,pos_of_ne_zero → 𝓮,cast_one → 𝓯,prime_of_mem_primeFactors → 𝓰,div_add_mod → 𝓲,mod_eq_of_lt → 𝓸,mem_primesLE → 𝓹,cast_mul → 𝔃,mul_comm → 𝔑,mul_le_mul_left → 𝔕,cast_prod → 𝔘,pos_of_mem_divisors → 𝔡,floor_le → 𝔥,mod_lt → 𝔪,le_floor_iff → 𝔬,div_le_div_right → 𝔮,le_of_dvd → 𝕌,totient_eq_div_primeFactors_mul → 𝕤,sub_add_cancel → 𝕨,coprime_primes → 𝕩,add_sub_cancel → 𝕪,cast_sub → 𝕳,cast_pow → 𝕴,zero_le → 𝕺,mul_one → 𝕻,mul_add → 𝕼,add_mod → 𝕽,totient_pos → 𝕿,cast_ofNat → 𝖁,eq_of_mul_eq_mul_left → 𝖄,cast_zero → 𝖅,eq_zero_of_dvd_of_lt → 𝖆,add_sub_cancel_left → 𝖌,card_Icc → 𝖒,factorial_ne_zero → 𝖗,add_right_cancel → 𝖜,div_mul_le_self → 𝖟,div_mul_cancel → Ă,floor_natCast → ĉ,dvd_prime_pow → Ċ,add_sub_of_le → ċ,mul_assoc → ħ,div_self → Ī,card_Ioc → ī,add_mul → Į
open Nat.ModEq renaming refl → 𝕵,add_left_cancel → 𝕷,add_right_cancel' → Ĺ,add_right_cancel → ĺ
open Rat renaming cast_natCast → 𝔒,cast_sum → 𝔿,cast_inv → 𝕀
open Real renaming log → 𝒜,exp → 𝒤,log_nonneg → 𝒪,norm_eq_abs → 𝒬,tendsto_log_atTop → 𝒻,exp_pos → 𝓑,sqrt → 𝓓,log_le_log → 𝓔,exp_le_exp → 𝓡,rpow_one → 𝓩,summable_one_div_nat_rpow → 𝓬,rpow_def_of_pos → 𝓼,one_le_exp → 𝔅,rpow_add → 𝔇,log_pos → 𝔍,rpow_nonneg → 𝔎,rpow_natCast → 𝔤,rpow_neg → 𝔫,exp_log → 𝔴,log_le_sub_one_of_pos → 𝕂,rpow_sub → 𝕇,exp_sum → 𝕐,exp_add → 𝕑,rpow_pos_of_pos → 𝕘,add_one_le_exp → 𝕛,sq_sqrt → 𝕰,rpow_le_rpow_of_nonpos → 𝖀,log_pow → 𝖉,log_exp → 𝖊,exp_le_one_iff → 𝖛,sqrt_eq_rpow → ā,exp_nat_mul → Ĉ,log_prod → ğ,log_mul → ĥ,log_inv → Ħ
open Set renaming range → 𝒱,indicator_of_notMem → 𝓌,indicator_of_mem → 𝓖,mem_univ → 𝔐,mem_ofPred_eq → 𝕈,mem_range → 𝕠,countable_univ → 𝕧,mem_range_self → Ā,ofPred_forall → ć,mem_preimage → Ě,not_subset → Ğ,indicator → Ĥ,mem_Icc → ĭ,mem_pi → į,InjOn → Ĳ,univ → ķ
open ZMod renaming chineseRemainder → 𝔊,val_natCast → Ć

/- Adapted from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6, Apache-2.0. -/
namespace OAI
namespace LargePrimeGaps
noncomputable def prime (n : ℕ) : ℕ := Nat.nth 𝒳 (n - 1)
noncomputable def qi4 (X h : ℕ) : Finset ℕ := by
  classical
  exact (𝒩 X (2 * X)).filter fun m =>
    (∃ p, 𝒳 p ∧ m < p ∧ p ≤ m + h) ∧
      ∀ q, m + h < q → q ≤ m + 2 * h → ¬ 𝒳 q
theorem qmG {ι : Type*} (s : Finset ι) (w u : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hu : ∀ i ∈ s, 0 ≤ u i) :
    (∑ i ∈ s, w i * u i) ^ 2 ≤
      (∑ i ∈ s with 0 < u i, w i) * (∑ i ∈ s, w i * u i ^ 2) := by
  classical
  rw [𝒹]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i hi
    split_ifs
    · exact hw i hi
    · exact le_rfl
  · intro i hi
    exact mul_nonneg (hw i hi) (sq_nonneg _)
  · intro i hi
    by_cases hui : 0 < u i
    · simp only [if_pos hui]
      nlinarith [sq_nonneg (w i * u i)]
    · have huzero : u i = 0 := le_antisymm (le_of_not_gt hui) (hu i hi)
      simp [huzero]
theorem qkA {ι : Type*} (s : Finset ι) (w u v : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hv : ∀ i ∈ s, 0 ≤ v i)
    (hvone : ∀ i ∈ s, 0 < v i → 1 ≤ v i) :
    (∑ i ∈ s with 0 < u i, w i) ≤
      (∑ i ∈ s with 0 < u i ∧ v i = 0, w i) + ∑ i ∈ s, w i * v i := by
  classical
  simp only [𝒹, ← 𝒺]
  apply 𝒨
  intro i hi
  by_cases hui : 0 < u i
  · by_cases hvi : v i = 0
    · simp [hui, hvi]
    · simp only [hui, hvi, and_false, ite_false, ite_true, zero_add]
      exact le_mul_of_one_le_right (hw i hi) (hvone i hi (lt_of_le_of_ne (hv i hi) (Ne.symm hvi)))
  · simp only [hui, false_and, ite_false, zero_add]
    exact mul_nonneg (hw i hi) (hv i hi)
theorem qm2 {ι : Type*} [DecidableEq ι] (s t : Finset ι) (w : ι → ℝ)
    (ht : t ⊆ s) :
    (∑ i ∈ t, w i) ^ 2 ≤ (t.card : ℝ) * ∑ i ∈ s, w i ^ 2 := by
  have hc := 𝕲 t (fun _ => (1 : ℝ)) w
  simp only [one_mul, one_pow, 𝓂, nsmul_eq_mul, mul_one] at hc
  refine hc.trans ?_
  apply mul_le_mul_of_nonneg_left _ (𝒵 _)
  exact 𝒼 ht (fun _ _ _ => sq_nonneg _)
theorem qlR {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w u v : ι → ℝ) (X a K b M : ℝ)
    (hX : 0 < X) (ha : 0 < a) (hK : 0 < K) (hM : 0 < M)
    (hb : b < a ^ 2 / K)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hu : ∀ i ∈ s, 0 ≤ u i)
    (hv : ∀ i ∈ s, 0 ≤ v i) (hvone : ∀ i ∈ s, 0 < v i → 1 ≤ v i)
    (hfirst : a * X ≤ ∑ i ∈ s, w i * u i)
    (hdetect : (∑ i ∈ s, w i * u i ^ 2) ≤ K * X)
    (hsuppress : (∑ i ∈ s, w i * v i) ≤ b * X)
    (hsecond : (∑ i ∈ s, w i ^ 2) ≤ M * X) :
    (a ^ 2 / K - b) ^ 2 / M * X ≤
      ((s.filter fun i => 0 < u i ∧ v i = 0).card : ℝ) := by
  classical
  let A := s.filter fun i => 0 < u i
  let T := s.filter fun i => 0 < u i ∧ v i = 0
  have hAnonneg : 0 ≤ ∑ i ∈ A, w i := 𝒽 fun i hi => hw i (𝒞.mp hi).1
  have hAsq := qmG s w u hw hu
  have hfirstsq := mul_self_le_mul_self (le_of_lt (mul_pos ha hX)) hfirst
  have hAsq' : (a ^ 2 * X) * X ≤ ((∑ i ∈ A, w i) * K) * X := by
    calc
      _ = (a * X) * (a * X) := by ring
      _ ≤ (∑ i ∈ s, w i * u i) * (∑ i ∈ s, w i * u i) := hfirstsq
      _ = (∑ i ∈ s, w i * u i) ^ 2 := by ring
      _ ≤ (∑ i ∈ A, w i) * (∑ i ∈ s, w i * u i ^ 2) := hAsq
      _ ≤ (∑ i ∈ A, w i) * (K * X) := mul_le_mul_of_nonneg_left hdetect hAnonneg
      _ = _ := by ring
  have hAlower : a ^ 2 / K * X ≤ ∑ i ∈ A, w i := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hK]
    exact (mul_le_mul_iff_left₀ hX).mp (by nlinarith only [hAsq'])
  have hremoved := qkA s w u v hw hv hvone
  have hTlower : (a ^ 2 / K - b) * X ≤ ∑ i ∈ T, w i := by
    dsimp [A] at hAlower
    dsimp [T]
    linarith
  have hTnonneg : 0 ≤ (a ^ 2 / K - b) * X := mul_nonneg (sub_nonneg.mpr hb.le) hX.le
  have hTfirstsq := mul_self_le_mul_self hTnonneg hTlower
  have hTsq := qm2 s T w (𝕔 _ s)
  have hTcardnonneg : (0 : ℝ) ≤ T.card := 𝒵 _
  have hTbound : (a ^ 2 / K - b) ^ 2 * X * X ≤ (T.card : ℝ) * M * X := by
    calc
      _ = ((a ^ 2 / K - b) * X) * ((a ^ 2 / K - b) * X) := by ring
      _ ≤ (∑ i ∈ T, w i) * (∑ i ∈ T, w i) := hTfirstsq
      _ = (∑ i ∈ T, w i) ^ 2 := by ring
      _ ≤ (T.card : ℝ) * (∑ i ∈ s, w i ^ 2) := hTsq
      _ ≤ (T.card : ℝ) * (M * X) := mul_le_mul_of_nonneg_left hsecond hTcardnonneg
      _ = _ := by ring
  rw [div_mul_eq_mul_div, div_le_iff₀ hM]
  exact (mul_le_mul_iff_left₀ hX).mp hTbound
noncomputable def theta (n : ℕ) : ℝ := if 𝒳 n then 𝒜 n else 0
noncomputable def qj (X : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ m ∈ 𝒩 X (2 * X), f m) / (X : ℝ)
noncomputable def q8 (X : ℕ) (B : Finset ℕ) (m : ℕ) : ℝ :=
  (∑ b ∈ B, theta (m + b)) / 𝒜 (X : ℝ)
noncomputable def qb (lam : ℝ) (X : ℕ) : ℕ :=
  ⌊lam * 𝒜 (X : ℝ)⌋₊
theorem qw {X : ℕ} (hX : 2 ≤ X) : 0 < 𝒜 (X : ℝ) := 𝔍 (by exact_mod_cast (show 1 < X by omega))
theorem qc8 (n : ℕ) : 0 ≤ theta n := by
  by_cases hn : 𝒳 n
  · simp only [theta, if_pos hn]
    exact (qw hn.two_le).le
  · simp [theta, hn]
theorem qmT (n : ℕ) : 0 < theta n ↔ 𝒳 n := by
  by_cases hn : 𝒳 n
  · simp only [theta, hn, iff_true]
    exact qw hn.two_le
  · simp [theta, hn]
theorem qgP {X : ℕ} (hX : 2 ≤ X) (B : Finset ℕ) (m : ℕ) :
    0 ≤ q8 X B m :=
  div_nonneg (𝒽 fun _ _ => qc8 _) (qw hX).le
theorem qgd {X : ℕ} (hX : 2 ≤ X) (B : Finset ℕ) (m : ℕ) :
    0 < q8 X B m ↔ ∃ b ∈ B, 𝒳 (m + b) := by
  rw [q8, div_pos_iff_of_pos_right (qw hX),
    Finset.sum_pos_iff_of_nonneg (fun _ _ => qc8 _)]
  simp only [qmT]
theorem qmH {X m : ℕ} (hX : 2 ≤ X) (hm : X < m)
    (B : Finset ℕ) (hv : 0 < q8 X B m) : 1 ≤ q8 X B m := by
  obtain ⟨b, hb, hp⟩ := (qgd hX B m).mp hv
  have hlog : 𝒜 (X : ℝ) ≤ theta (m + b) := by
    rw [theta, if_pos hp]
    apply 𝓔 (by exact_mod_cast (show 0 < X by omega))
    exact_mod_cast (show X ≤ m + b by omega)
  have hsum := 𝔨 (fun q (_ : q ∈ B) => qc8 (m + q)) hb
  rw [q8, le_div_iff₀ (qw hX), one_mul]
  exact hlog.trans hsum
theorem qkB {X : ℕ} (hX : 2 ≤ X) (h m : ℕ) :
    0 < q8 X (𝒩 0 h) m ↔
      ∃ p, 𝒳 p ∧ m < p ∧ p ≤ m + h := by
  rw [qgd hX]
  constructor
  · rintro ⟨b, hb, hp⟩
    obtain ⟨hb0, hbh⟩ := 𝒰.mp hb
    exact ⟨m + b, hp, by omega, by omega⟩
  · rintro ⟨p, hp, hmp, hph⟩
    refine ⟨p - m, ?_, ?_⟩
    · simp only [𝒰]
      omega
    · simpa [ċ hmp.le] using hp
theorem qjz {X : ℕ} (hX : 2 ≤ X) (h m : ℕ) :
    q8 X (𝒩 h (2 * h)) m = 0 ↔
      ∀ q, m + h < q → q ≤ m + 2 * h → ¬ 𝒳 q := by
  have hnonneg := qgP hX (𝒩 h (2 * h)) m
  have heq : q8 X (𝒩 h (2 * h)) m = 0 ↔
      ¬ 0 < q8 X (𝒩 h (2 * h)) m := by
    constructor <;> intro nh <;> linarith
  rw [heq, qgd hX]
  constructor
  · intro hnone q hqlo hqhi hp
    apply hnone
    refine ⟨q - m, ?_, ?_⟩
    · simp only [𝒰]
      omega
    · simpa [ċ (show m ≤ q by omega)] using hp
  · intro hnone
    rintro ⟨b, hb, hp⟩
    obtain ⟨hblo, hbhi⟩ := 𝒰.mp hb
    exact hnone (m + b) (by omega) (by omega) hp
theorem qhp {X : ℕ} (hX : 2 ≤ X) (h : ℕ) :
    qi4 X h = (𝒩 X (2 * X)).filter fun m =>
      0 < q8 X (𝒩 0 h) m ∧ q8 X (𝒩 h (2 * h)) m = 0 := by
  classical
  ext m
  simp only [qi4, 𝒞, qkB hX,
    qjz hX]
theorem qib {X h : ℕ} (hX : 2 ≤ X) (w : ℕ → ℝ)
    (a K b M : ℝ) (ha : 0 < a) (hK : 0 < K) (hM : 0 < M) (hb : b < a ^ 2 / K)
    (hw : ∀ m ∈ 𝒩 X (2 * X), 0 ≤ w m)
    (hfirst : a ≤ qj X (fun m => w m * q8 X (𝒩 0 h) m))
    (hdetect : qj X (fun m => w m * q8 X (𝒩 0 h) m ^ 2) ≤ K)
    (hsuppress : qj X (fun m => w m * q8 X (𝒩 h (2 * h)) m) ≤ b)
    (hsecond : qj X (fun m => w m ^ 2) ≤ M) :
    (a ^ 2 / K - b) ^ 2 / M * (X : ℝ) ≤ ((qi4 X h).card : ℝ) := by
  classical
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  rw [qhp hX]
  apply qlR _ w _ _ (X : ℝ) a K b M hXpos ha hK hM hb hw
  · intro m _
    exact qgP hX _ m
  · intro m _
    exact qgP hX _ m
  · intro m hm hv
    exact qmH hX (𝒰.mp hm).1 _ hv
  · exact (le_div_iff₀ hXpos).mp hfirst
  · exact (div_le_iff₀ hXpos).mp hdetect
  · exact (div_le_iff₀ hXpos).mp hsuppress
  · exact (div_le_iff₀ hXpos).mp hsecond
open Filter
theorem qcx {lam : ℝ} (hlam : 0 ≤ lam) {X : ℕ} (hX : 2 ≤ X) :
    (qb lam X : ℝ) ≤ lam * 𝒜 (X : ℝ) := 𝔥 (mul_nonneg hlam (qw hX).le)
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
noncomputable def q1 {ι : Type*} (X : ℕ) (d : ι → ℕ) : ι → ℝ :=
  fun i => 𝒜 (d i : ℝ) / 𝒜 (X : ℝ)
noncomputable def qg {ι : Type*} [Fintype ι]
    (X : ℕ) (F : (ι → ℝ) → ℝ) (d : ι → ℕ) : ℝ :=
  (∏ i, (𝒲 (d i) : ℝ)) * F (q1 X d)
noncomputable def qd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : ℕ) (F : (ι → ℝ) → ℝ) (m : ℕ) (b : ι → ℕ) : ℝ :=
  ∑ d ∈ 𝓥 (fun i => (m + b i).divisors), qg X F d
def qV {ι : Type*} [Fintype ι] (F : (ι → ℝ) → ℝ) (rho : ℝ) : Prop :=
  ∀ v : ι → ℝ, (∀ i, 0 ≤ v i) → rho < ∑ i, v i → F v = 0
theorem qas {ι : Type*} [Fintype ι]
    {X : ℕ} {F : (ι → ℝ) → ℝ} {d : ι → ℕ} :
    qg X F d ≠ 0 ↔
      (∀ i, Squarefree (d i)) ∧ F (q1 X d) ≠ 0 := by
  simp only [qg, mul_ne_zero_iff, 𝖂, 𝒥, forall_true_left, Int.cast_ne_zero, ĕ]
theorem qbB {ι : Type*} {X : ℕ} (hX : 2 ≤ X)
    {d : ι → ℕ} (hd : ∀ i, 0 < d i) (i : ι) : 0 ≤ q1 X d i := by
  exact div_nonneg (𝒪 (by exact_mod_cast hd i)) (qw hX).le
theorem qdP {ι : Type*} [Fintype ι]
    {X : ℕ} (hX : 2 ≤ X) {F : (ι → ℝ) → ℝ} {rho : ℝ}
    (hbudget : qV F rho) {d : ι → ℕ} (hd : ∀ i, 0 < d i)
    (hF : F (q1 X d) ≠ 0) :
    ((∏ i, d i : ℕ) : ℝ) ≤ 𝒤 (rho * 𝒜 (X : ℝ)) := by
  have hsum : ∑ i, q1 X d i ≤ rho := by
    by_contra! hgt
    exact hF (hbudget _ (qbB hX hd) hgt)
  have hlog : ∑ i, 𝒜 (d i : ℝ) ≤ rho * 𝒜 (X : ℝ) := by
    apply (div_le_iff₀ (qw hX)).mp
    simpa only [q1, 𝓊] using hsum
  calc
    ((∏ i, d i : ℕ) : ℝ) = 𝒤 (∑ i, 𝒜 (d i : ℝ)) := by
      rw [𝕐, 𝔘]
      apply 𝓄 rfl
      intro i _
      exact (𝔴 (by exact_mod_cast hd i)).symm
    _ ≤ 𝒤 (rho * 𝒜 (X : ℝ)) := 𝓡.mpr hlog
theorem qeV {ι : Type*} [Fintype ι]
    {X : ℕ} (hX : 2 ≤ X) {F : (ι → ℝ) → ℝ} {rho : ℝ}
    (hbudget : qV F rho) {d : ι → ℕ} (hd : ∀ i, 0 < d i)
    (hF : F (q1 X d) ≠ 0) (i : ι) :
    d i ≤ ⌊𝒤 (rho * 𝒜 (X : ℝ))⌋₊ := by
  have hprod : 0 < ∏ i, d i := 𝔔 fun i _ => hd i
  have hle : d i ≤ ∏ i, d i := 𝕌 hprod (𝔣 _ (𝒥 i))
  exact (𝔬 (𝓑 _).le).mpr
    ((by exact_mod_cast hle : (d i : ℝ) ≤ ((∏ i, d i : ℕ) : ℝ)).trans
      (qdP hX hbudget hd hF))
theorem qeD {ι : Type*} [Fintype ι]
    (X : ℕ) (F : (ι → ℝ) → ℝ) (d : ι → ℕ) :
    |qg X F d| ≤ |F (q1 X d)| := by
  rw [qg, abs_mul, Finset.abs_prod]
  have hp : (∏ i, |(𝒲 (d i) : ℝ)|) ≤ 1 := by
    apply 𝖙
    · intro i _
      exact abs_nonneg _
    · intro i _
      exact_mod_cast (ę (n := d i))
  simpa using mul_le_mul_of_nonneg_right hp (abs_nonneg (F (q1 X d)))
theorem qk1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ℕ} (hX : 2 ≤ X) {F : (ι → ℝ) → ℝ} {rho : ℝ}
    (hbudget : qV F rho) (m : ℕ) (hm : 0 < m) (b : ι → ℕ) :
    qd X F m b =
      ∑ d ∈ (𝓥 (fun _ : ι => 𝒶 1 ⌊𝒤 (rho * 𝒜 (X : ℝ))⌋₊)).filter
          (fun d => ∀ i, d i ∣ m + b i), qg X F d := by
  classical
  unfold qd
  symm
  apply 𝔉
  · intro d hd
    have hdbox := 𝒭.mp (𝒞.mp hd).1
    have hddiv := (𝒞.mp hd).2
    apply 𝒭.mpr
    intro i
    exact 𝓭.mpr ⟨hddiv i, by omega⟩
  · intro d hd hdnot
    by_contra hne
    have hdpos : ∀ i, 0 < d i := by
      intro i
      have hdmem := 𝒭.mp hd i
      exact 𝔡 hdmem
    have hF := (qas.mp hne).2
    apply hdnot
    apply 𝒞.mpr
    refine ⟨𝒭.mpr (fun i => ?_), fun i => ?_⟩
    · exact 𝓋.mpr ⟨hdpos i, qeV hX hbudget hdpos hF i⟩
    · exact (𝓭.mp (𝒭.mp hd i)).1
def qQ (X q c : ℕ) : Finset ℕ :=
  (𝒩 X (2 * X)).filter fun m => m % q = c
theorem qeW (X : ℕ) {q c : ℕ} (hq : 0 < q) (hc : c < q) :
    |((qQ X q c).card : ℝ) - (X : ℝ) / (q : ℝ)| ≤ 2 := by
  have hupper : (qQ X q c).card ≤
      (𝒶 (X / q) ((2 * X) / q)).card := by
    apply 𝓱 (fun m => m / q)
    · intro m hm
      obtain ⟨hmrange, hmc⟩ := 𝒞.mp hm
      obtain ⟨hmlo, hmhi⟩ := 𝒰.mp hmrange
      exact 𝓋.mpr ⟨𝔮 hmlo.le, 𝔮 hmhi⟩
    · intro m hm n hn heq
      have hmc := (𝒞.mp hm).2
      have hnc := (𝒞.mp hn).2
      have hmdiv := 𝓲 m q
      have hndiv := 𝓲 n q
      change m / q = n / q at heq
      rw [heq, hmc] at hmdiv
      rw [hnc] at hndiv
      omega
  have hlower : (Finset.Ioo (X / q) ((2 * X) / q)).card ≤
      (qQ X q c).card := by
    apply 𝓱 (fun k => q * k + c)
    · intro k hk
      obtain ⟨hklo, hkhi⟩ := Finset.mem_Ioo.mp hk
      have hrX := 𝔪 X hq
      have hr2X := 𝔪 (2 * X) hq
      have hXdiv := 𝓲 X q
      have h2Xdiv := 𝓲 (2 * X) q
      change q * k + c ∈ qQ X q c
      simp only [qQ, 𝒞, 𝒰]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have hh := 𝔕 q (show X / q + 1 ≤ k by omega)
        simp only [𝕼, 𝕻] at hh
        omega
      · have hh := 𝔕 q (show k + 1 ≤ (2 * X) / q by omega)
        simp only [𝕼, 𝕻] at hh
        omega
      · simp [𝕽, 𝓸 hc]
    · intro k _ l _ heq
      exact 𝖄 hq (𝖜 heq)
  rw [𝖒] at hupper
  rw [Nat.card_Ioo] at hlower
  have hord : X / q ≤ (2 * X) / q := 𝔮 (by omega)
  have hu : (qQ X q c).card + X / q ≤ (2 * X) / q + 1 := by omega
  have hl : (2 * X) / q ≤ (qQ X q c).card + X / q + 1 := by omega
  have hrX := 𝔪 X hq
  have hr2X := 𝔪 (2 * X) hq
  have hXdiv := 𝓲 X q
  have h2Xdiv := 𝓲 (2 * X) q
  have hupperN : (qQ X q c).card * q ≤ X + 2 * q := by
    have hh := 𝔕 q hu
    rw [𝔑]
    simp only [𝕼, 𝕻] at hh
    omega
  have hlowerN : X ≤ (qQ X q c).card * q + 2 * q := by
    have hh := 𝔕 q hl
    rw [𝔑]
    simp only [𝕼, 𝕻] at hh
    omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hupperR : ((qQ X q c).card : ℝ) * q ≤ (X : ℝ) + 2 * q := by
    exact_mod_cast hupperN
  have hlowerR : (X : ℝ) ≤ ((qQ X q c).card : ℝ) * q + 2 * q := by
    exact_mod_cast hlowerN
  have hu' : ((qQ X q c).card : ℝ) ≤ (X : ℝ) / q + 2 := by
    have hh := (le_div_iff₀ hqR).mpr hupperR
    simpa [add_div, hqR.ne'] using hh
  have hl' : (X : ℝ) / q ≤ ((qQ X q c).card : ℝ) + 2 := by
    apply (div_le_iff₀ hqR).mpr
    nlinarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩
def qm {ι : Type*} [Fintype ι] (d : ι → ℕ) : ℕ := 𝒝.lcm           d
theorem qbE {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (hd : ∀ i, 0 < d i) : 0 < qm d := by
  apply 𝓮
  exact Finset.lcm_ne_zero_iff.mpr fun i _ => (hd i).ne'
theorem qdQ {ι : Type*} [Fintype ι] (d : ι → ℕ) :
    qm d ∣ ∏ i, d i := Ď fun _ hi => 𝔣 d hi
theorem qlq {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (hd : ∀ i, 0 < d i) : qm d ≤ ∏ i, d i := 𝕌 (𝔔 fun i _ => hd i) (qdQ d)
theorem qmU {ι : Type*} (s : Finset ι) (d : ι → ℕ) (m c : ℕ) :
    𝓍 (s.lcm d) m c ↔ ∀ i ∈ s, 𝓍 (d i) m c := by
  classical
  constructor
  · intro h i hi
    exact h.of_dvd (𝔞 hi)
  · induction s using 𝓾 with
    | empty => intro _; exact Nat.modEq_one
    | @insert a s ha ih =>
      intro h
      rw [𝖞]
      exact Nat.mod_lcm (h a (𝓘 a s))
        (ih fun i hi => h i (𝓐 hi))
theorem qbN {ι : Type*} [Fintype ι]
    (d b : ι → ℕ) {c : ℕ} (hc : ∀ i, d i ∣ c + b i) (m : ℕ) :
    (∀ i, d i ∣ m + b i) ↔ 𝓍 (qm d) m c := by
  rw [qm, qmU]
  simp only [𝒥, forall_true_left]
  constructor
  · intro hm i
    apply ĺ (𝕵 (b i))
    exact (𝓎.mpr (hm i)).trans (𝓎.mpr (hc i)).symm
  · intro hm i
    exact ((hm i |>.add_right (b i)).dvd_iff (dvd_refl (d i))).mpr (hc i)
def qa4 {ι : Type*} [Fintype ι] (d b : ι → ℕ) : Prop :=
  ∃ c < qm d, ∀ i, d i ∣ c + b i
theorem qfR {ι : Type*} [Fintype ι] {d b : ι → ℕ}
    (hd : ∀ i, 0 < d i) {m : ℕ} (hm : ∀ i, d i ∣ m + b i) : qa4 d b := by
  refine ⟨m % qm d, 𝔪 _ (qbE hd), ?_⟩
  apply (qbN d b hm _).mpr
  simp [𝓍]
def qdy {ι : Type*} [Fintype ι] (d b : ι → ℕ) : Prop :=
  ∀ p, 𝒳 p → p ∣ qm d →
    ∀ i j, p ∣ d i → p ∣ d j → 𝓍 p (b i) (b j)
theorem qcQ {ι : Type*} [Fintype ι]
    {d b : ι → ℕ} (h : qa4 d b) : qdy d b := by
  obtain ⟨c, _, hc⟩ := h
  intro p _ _ i j hpi hpj
  apply 𝕷 (𝕵 c)
  exact (𝓎.mpr (hpi.trans (hc i))).trans
    (𝓎.mpr (hpj.trans (hc j))).symm
theorem qd7 {n k : ℕ} (hn : Squarefree n)
    (h : ∀ p, 𝒳 p → p ∣ n → p ∣ k) : n ∣ k := by
  by_cases hk : k = 0
  · simp [hk]
  rw [← 𝓠 hn, Nat.prod_primeFactors_dvd_iff hk]
  intro p hp
  obtain ⟨hpp, hpn, _⟩ := 𝓧.mp hp
  exact 𝓧.mpr ⟨hpp, h p hpp hpn, hk⟩
theorem qcR {ι : Type*} [Fintype ι]
    {d b : ι → ℕ} (hd : ∀ i, Squarefree (d i)) (h : qdy d b) :
    qa4 d b := by
  classical
  have hdpos : ∀ i, 0 < d i := fun i => 𝓮 (hd i).ne_zero
  let P := {p : ℕ // p ∈ (qm d).primeFactors}
  have hp : ∀ p : P, 𝒳 p.val := fun p => 𝓰 p.property
  have hit : ∀ p : P, ∃ i, p.val ∣ d i := by
    intro p
    have hpq := (𝓧.mp p.property).2.1
    obtain ⟨i, _, hi⟩ := ((hp p).prime.dvd_finsetProd_iff d).mp
      (hpq.trans (qdQ d))
    exact ⟨i, hi⟩
  choose idx hidx using hit
  let a : P → ℕ := fun p => (p.val - b (idx p) % p.val) % p.val
  obtain ⟨c, hc⟩ := Nat.chineseRemainderOfFinset a (fun p : P => p.val) 𝒝
    (fun p _ => (hp p).ne_zero) (by
      intro p _ q _ hpq
      exact (𝕩 (hp p) (hp q)).mpr fun heq => hpq (Subtype.ext heq))
  apply qfR hdpos (m := c)
  intro i
  apply qd7 (hd i)
  intro p hpp hpi
  have hpq : p ∣ qm d := hpi.trans (𝔞 (𝒥 i))
  let p' : P := ⟨p, 𝓧.mpr ⟨hpp, hpq, (qbE hdpos).ne'⟩⟩
  have hshift : 𝓍 p (b (idx p')) (b i) := h p hpp hpq (idx p') i (hidx p') hpi
  have hres : 𝓍 p c (a p') := hc p' (𝒥 _)
  have hb : b (idx p') % p < p := 𝔪 _ hpp.pos
  have hzero : 𝓍 p (a p' + b (idx p')) 0 := by
    change (((p - b (idx p') % p) % p + b (idx p')) % p) = 0 % p
    rw [Nat.zero_mod, 𝕽, Nat.mod_mod]
    calc
      ((p - b (idx p') % p) % p + b (idx p') % p) % p =
          ((p - b (idx p') % p) + b (idx p') % p) % p := by
            rw [𝕽 (p - b (idx p') % p) (b (idx p') % p) p, 𝓸 hb]
      _ = 0 := by rw [𝕨 hb.le, Nat.mod_self]
  exact 𝓎.mp ((hres.add hshift.symm).trans hzero)
theorem qcH {ι : Type*} [Fintype ι]
    {d b : ι → ℕ} (hd : ∀ i, Squarefree (d i)) :
    qa4 d b ↔ qdy d b :=
  ⟨qcQ, qcR hd⟩
noncomputable def qbl {ι : Type*} [Fintype ι] (X : ℕ) (d b : ι → ℕ) : Finset ℕ :=
  (𝒩 X (2 * X)).filter fun m => ∀ i, d i ∣ m + b i
theorem qdR {ι : Type*} [Fintype ι] (X : ℕ)
    (d b : ι → ℕ) {c : ℕ} (hc : c < qm d) (hsol : ∀ i, d i ∣ c + b i) :
    qbl X d b = qQ X (qm d) c := by
  classical
  ext m
  simp only [qbl, qQ, 𝒞]
  rw [qbN d b hsol, 𝓍, 𝓸 hc]
theorem qcB {ι : Type*} [Fintype ι] (X : ℕ)
    {d b : ι → ℕ} (hd : ∀ i, 0 < d i) (h : ¬ qa4 d b) :
    qbl X d b = ∅ := by
  classical
  apply 𝕟.mpr
  intro m hm
  exact h (qfR hd (𝒞.mp hm).2)
theorem qkC {ι : Type*} [Fintype ι] (X : ℕ)
    {d b : ι → ℕ} (hd : ∀ i, 0 < d i) (h : qa4 d b) :
    |((qbl X d b).card : ℝ) - (X : ℝ) / (qm d : ℝ)| ≤ 2 := by
  obtain ⟨c, hc, hsol⟩ := h
  rw [qdR X d b hc hsol]
  exact qeW X (qbE hd) hc
theorem qdr {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (hd : ∀ i, Squarefree (d i)) : Squarefree (qm d) := by
  have hq : 0 < qm d := qbE fun i => 𝓮 (hd i).ne_zero
  apply Squarefree.squarefree_of_dvd (y := primorial (qm d))
  · apply Ď
    intro i _
    apply qd7 (hd i)
    intro p hp hpi
    apply hp.dvd_primorial_iff.mpr
    exact 𝕌 hq (hpi.trans (𝔞 (𝒥 i)))
  · exact squarefree_primorial _
theorem qhq {m c a q : ℕ} (hq : 0 < q)
    (hmc : 𝓍 q m c) (hcop : ¬ 𝓦 (c + a) q) (hlt : q < m + a) :
    ¬ 𝒳 (m + a) := by
  intro hp
  have hnq : 𝓦 (m + a) q := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hq hlt)
  apply hcop
  rw [Nat.coprime_iff_gcd_eq_one, ← (hmc.add_right a).gcd_eq]
  exact hnq.gcd_eq_one
noncomputable def qbs {ι : Type*} [Fintype ι] (d b : ι → ℕ) : ℝ := by
  classical
  exact if qa4 d b then (qm d : ℝ)⁻¹ else 0
theorem qi5 {ι : Type*} [Fintype ι] (X : ℕ)
    {d b : ι → ℕ} (hd : ∀ i, 0 < d i) :
    |((qbl X d b).card : ℝ) - (X : ℝ) * qbs d b| ≤ 2 := by
  classical
  by_cases h : qa4 d b
  · simpa [qbs, h, div_eq_mul_inv] using qkC X hd h
  · simp [qbs, h, qcB X hd h]
theorem qiE {ι : Type*} [Fintype ι]
    (X : ℕ) (s : Finset (ι → ℕ)) (A : (ι → ℕ) → ℝ) (b : ι → ℕ) :
    (∑ m ∈ 𝒩 X (2 * X), ∑ d ∈ s, if ∀ i, d i ∣ m + b i then A d else 0) =
      ∑ d ∈ s, A d * ((qbl X d b).card : ℝ) := by
  classical
  rw [𝓏]
  apply 𝒡 rfl
  intro d _
  rw [← 𝒹]
  simp only [qbl, 𝓂, nsmul_eq_mul, mul_comm]
theorem qjA {ι : Type*} [Fintype ι]
    {X : ℕ} (hX : 0 < X) (s : Finset (ι → ℕ)) (A : (ι → ℕ) → ℝ)
    (b : ι → ℕ) (hs : ∀ d ∈ s, ∀ i, 0 < d i) :
    |qj X (fun m => ∑ d ∈ s, if ∀ i, d i ∣ m + b i then A d else 0) -
        ∑ d ∈ s, A d * qbs d b| ≤
      2 / (X : ℝ) * ∑ d ∈ s, |A d| := by
  classical
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX
  have hexp : qj X (fun m => ∑ d ∈ s, if ∀ i, d i ∣ m + b i then A d else 0) -
      ∑ d ∈ s, A d * qbs d b =
      (X : ℝ)⁻¹ * ∑ d ∈ s, A d * (((qbl X d b).card : ℝ) -
        (X : ℝ) * qbs d b) := by
    unfold qj
    rw [qiE]
    simp only [𝓊, 𝒦, ← 𝓆]
    apply 𝒡 rfl
    intro d _
    field_simp [hXR.ne']
  rw [hexp, abs_mul, abs_of_pos (inv_pos.mpr hXR)]
  have he : |∑ d ∈ s, A d * (((qbl X d b).card : ℝ) -
        (X : ℝ) * qbs d b)| ≤ 2 * ∑ d ∈ s, |A d| := by
    apply (𝕃 _ _).trans
    rw [𝒦]
    apply 𝒨
    intro d hd
    rw [abs_mul, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (qi5 X (hs d hd)) (abs_nonneg _)
  calc
    _ ≤ (X : ℝ)⁻¹ * (2 * ∑ d ∈ s, |A d|) := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hXR.le)
    _ = _ := by ring
def qau (n Y : ℕ) : Finset (Fin n → ℕ) :=
  (𝓥                (fun _ : Fin n => 𝒶          1 Y)).filter fun d => ∏ i, d i ≤ Y
theorem qge (n Y : ℕ) :
    ((qau (n + 1) Y).card : ℝ) ≤
      (Y : ℝ) * (harmonic Y : ℝ) ^ n := by
  classical
  let B := 𝓥 (fun _ : Fin n => 𝒶 1 Y)
  let A : (Fin n → ℕ) → Finset (Fin (n + 1) → ℕ) :=
    fun e => (𝒶 1 (Y / ∏ i, e i)).image fun v => Fin.cons v e
  have hsubset : qau (n + 1) Y ⊆ B.biUnion A := by
    intro d hd
    obtain ⟨hbox, hprod⟩ := 𝒞.mp hd
    have hemem : Fin.tail d ∈ B := 𝒭.mpr
      fun i => (𝒭.mp hbox) i.succ
    have hdpos : ∀ i, 0 < d i := fun i => (𝓋.mp
      (𝒭.mp hbox i)).1
    have hepos : 0 < ∏ i : Fin n, Fin.tail d i := 𝔔 fun i _ => hdpos i.succ
    refine 𝔹.mpr ⟨Fin.tail d, hemem, ?_⟩
    apply 𝒯.mpr
    refine ⟨d 0, 𝓋.mpr ⟨hdpos 0, ?_⟩, Fin.cons_self_tail d⟩
    apply (Nat.le_div_iff_mul_le hepos).mpr
    simpa only [Fin.prod_univ_succ, Fin.tail] using hprod
  have hcard : (qau (n + 1) Y).card ≤
      ∑ e ∈ B, Y / ∏ i, e i := by
    calc
      _ ≤ (B.biUnion A).card := 𝓿 hsubset
      _ ≤ ∑ e ∈ B, (A e).card := Finset.card_biUnion_le
      _ ≤ ∑ e ∈ B, (𝒶 1 (Y / ∏ i, e i)).card := 𝒨 fun _ _ => 𝖐
      _ = _ := by simp only [𝖒, 𝕪]
  calc
    ((qau (n + 1) Y).card : ℝ) ≤
        ∑ e ∈ B, ((Y / ∏ i, e i : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ e ∈ B, (Y : ℝ) / ((∏ i, e i : ℕ) : ℝ) := 𝒨                 fun _ _ => Nat.cast_div_le
    _ = (Y : ℝ) * ∑ e ∈ B, ∏ i, (e i : ℝ)⁻¹ := by
      simp only [div_eq_mul_inv, 𝔘, 𝕊, 𝒦]
    _ = (Y : ℝ) * (harmonic Y : ℝ) ^ n := by
      congr 1
      dsimp only [B]
      rw [Finset.sum_prod_piFinset _ (fun (_ : Fin n) (a : ℕ) => (a : ℝ)⁻¹)]
      simp only [𝔟, 𝓁, 𝓅]
      congr 1
      simp only [harmonic_eq_sum_Icc, 𝔿, 𝕀, 𝔒]
theorem qeX (n Y : ℕ) :
    ((qau (n + 1) Y).card : ℝ) ≤
      (Y : ℝ) * (1 + 𝒜 (Y : ℝ)) ^ n := by
  apply (qge n Y).trans
  apply mul_le_mul_of_nonneg_left _ (𝒵 Y)
  apply pow_le_pow_left₀ (by
    simp only [harmonic_eq_sum_Icc, 𝔿, 𝕀, 𝔒]
    exact 𝒽 fun _ _ => inv_nonneg.mpr (𝒵 _))
  exact harmonic_le_one_add_log Y
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
theorem qdJ {n X : ℕ} (hX : 2 ≤ X)
    {F : (Fin n → ℝ) → ℝ} {rho : ℝ} (hbudget : qV F rho)
    (m : ℕ) (hm : 0 < m) (b : Fin n → ℕ) :
    qd X F m b =
      ∑ d ∈ qau n ⌊𝒤 (rho * 𝒜 (X : ℝ))⌋₊,
        if ∀ i, d i ∣ m + b i then qg X F d else 0 := by
  classical
  rw [qk1 hX hbudget m hm b, ← 𝒹]
  symm
  apply 𝔉
  · intro d hd
    simp only [𝒞] at hd ⊢
    exact ⟨(𝒞.mp hd.1).1, hd.2⟩
  · intro d hd hdnot
    by_contra hne
    simp only [𝒞] at hd
    obtain ⟨hbox, hdiv⟩ := hd
    have hdpos : ∀ i, 0 < d i := fun i =>
      (𝓋.mp (𝒭.mp hbox i)).1
    have hF := (qas.mp hne).2
    have hp : ∏ i, d i ≤ ⌊𝒤 (rho * 𝒜 (X : ℝ))⌋₊ :=
      (𝔬 (𝓑 _).le).mpr (qdP hX hbudget hdpos hF)
    exact hdnot (𝒞.mpr ⟨𝒞.mpr ⟨hbox, hp⟩, hdiv⟩)
noncomputable def qbF {n : ℕ} (X : ℕ) (F : (Fin n → ℝ) → ℝ)
    (rho : ℝ) (b : Fin n → ℕ) : ℝ :=
  ∑ d ∈ qau n ⌊𝒤 (rho * 𝒜 (X : ℝ))⌋₊,
    qg X F d * qbs d b
theorem qi6 {n X : ℕ} (hX : 2 ≤ X)
    {F : (Fin (n + 1) → ℝ) → ℝ} {rho M : ℝ} (hbudget : qV F rho)
    (hM : 0 ≤ M) (hbound : ∀ v, (∀ i, 0 ≤ v i) → |F v| ≤ M)
    (b : Fin (n + 1) → ℕ) :
    |qj X (fun m => qd X F m b) - qbF X F rho b| ≤
      2 * M / (X : ℝ) * ⌊𝒤 (rho * 𝒜 (X : ℝ))⌋₊ *
       (1 + 𝒜 (⌊𝒤 (rho * 𝒜 (X : ℝ))⌋₊ : ℝ)) ^ n := by
  classical
  let Y : ℕ := ⌊𝒤 (rho * 𝒜 (X : ℝ))⌋₊
  let s := qau (n + 1) Y
  have hs : ∀ d ∈ s, ∀ i, 0 < d i := by
    intro d hd i
    exact (𝓋.mp (𝒭.mp (𝒞.mp hd).1 i)).1
  have heq : qj X (fun m => qd X F m b) =
      qj X (fun m => ∑ d ∈ s, if ∀ i, d i ∣ m + b i then qg X F d else 0) := by
    unfold qj
    congr 1
    apply 𝒡 rfl
    intro m hm
    exact qdJ hX hbudget m
      (lt_trans (by omega : 0 < X) (𝒰.mp hm).1) b
  rw [heq]
  have he := qjA (by omega : 0 < X) s (qg X F) b hs
  have he' : |qj X (fun m => ∑ d ∈ s, if ∀ i, d i ∣ m + b i then qg X F d else 0) -
      qbF X F rho b| ≤ 2 / (X : ℝ) * ∑ d ∈ s, |qg X F d| := by
    convert he using 1
    congr 2
    unfold qj
    congr 1
    apply 𝒡 rfl
    intro m _
    apply 𝒡 rfl
    intro d _
    split_ifs <;> rfl
  apply he'.trans
  have habs : ∑ d ∈ s, |qg X F d| ≤ (s.card : ℝ) * M := by
    calc
      _ ≤ ∑ _d ∈ s, M := 𝒨 fun d hd =>
        (qeD X F d).trans (hbound _ (qbB hX (hs d hd)))
      _ = _ := by simp
  have hcard := qeX n Y
  have hXR : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  calc
    2 / (X : ℝ) * ∑ d ∈ s, |qg X F d| ≤
        2 / (X : ℝ) * ((s.card : ℝ) * M) :=
      mul_le_mul_of_nonneg_left habs (by positivity)
    _ ≤ 2 / (X : ℝ) * (((Y : ℝ) * (1 + 𝒜 (Y : ℝ)) ^ n) * M) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hM) (by positivity)
    _ = _ := by ring
theorem qeM {n X : ℕ} (hX : 2 ≤ X)
    (hlog : 1 ≤ 𝒜        (X : ℝ)) {F : (Fin (n + 1) → ℝ) → ℝ} {rho M : ℝ}
    (hrho : 0 ≤ rho) (hbudget : qV F rho) (hM : 0 ≤ M)
    (hbound : ∀ v, (∀ i, 0 ≤ v i) → |F v| ≤ M) (b : Fin (n + 1) → ℕ) :
    |qj X (fun m => qd X F m b) - qbF X F rho b| ≤
      (2 * M * (1 + rho) ^ n) * (𝒜 (X : ℝ)) ^ n * 𝒤 (-(1 - rho) * 𝒜 (X : ℝ)) := by
  let L := 𝒜 (X : ℝ)
  let Y : ℕ := ⌊𝒤 (rho * L)⌋₊
  have hL : 0 ≤ L := le_trans (by norm_num) hlog
  have hY : 1 ≤ Y := (𝔬 (𝓑 _).le).mpr
    (by simpa using Real.one_le_exp_iff.mpr (mul_nonneg hrho hL))
  have hYR : (0 : ℝ) < Y := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hY)
  have hfloor : (Y : ℝ) ≤ 𝒤 (rho * L) := 𝔥 (𝓑 _).le
  have hlogY : 𝒜 (Y : ℝ) ≤ rho * L := by
    simpa only [𝖊] using 𝓔 hYR hfloor
  have hlogY0 : 0 ≤ 𝒜 (Y : ℝ) := 𝒪 (by exact_mod_cast hY)
  have hlogbound : 1 + 𝒜 (Y : ℝ) ≤ (1 + rho) * L := by nlinarith
  have hXR : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  apply (qi6 hX hbudget hM hbound b).trans
  calc
    2 * M / (X : ℝ) * (Y : ℝ) * (1 + 𝒜 (Y : ℝ)) ^ n ≤
        2 * M / (X : ℝ) * 𝒤 (rho * L) * ((1 + rho) * L) ^ n := by
      gcongr
    _ = (2 * M * (1 + rho) ^ n) * L ^ n * 𝒤 (-(1 - rho) * L) := by
      rw [show -(1 - rho) * L = rho * L - L by ring, Real.exp_sub, 𝔴 hXR]
      rw [mul_pow]
      ring
def qcy (n Y q : ℕ) : Finset (Fin n → ℕ) :=
  (𝓥 (fun _ : Fin n => 𝒶 1 Y)).filter
    fun d => (∀ i, Squarefree (d i)) ∧ qm d = q
theorem qic {q : ℕ} (hq : Squarefree q) :
    q.divisors.card = 2 ^ q.primeFactors.card := by
  rw [Nat.card_divisors hq.ne_zero]
  calc
    _ = ∏ _p ∈ q.primeFactors, (2 : ℕ) := by
      apply 𝓄 rfl
      intro p hp
      have h := 𝓧.mp hp
      rw [Nat.factorization_eq_one_of_squarefree hq h.1 h.2.1]
    _ = _ := by simp
theorem qgQ (n Y q : ℕ) (hq : 0 < q) :
    (qcy n Y q).card ≤ (q.divisors.card) ^ n := by
  classical
  calc
    _ ≤ (𝓥 (fun _ : Fin n => q.divisors)).card := by
      apply 𝓿
      intro d hd
      have hd' := (𝒞.mp hd).2
      apply 𝒭.mpr
      intro i
      apply 𝓭.mpr
      exact ⟨hd'.2 ▸ 𝔞 (𝒥 i), hq.ne'⟩
    _ = _ := by simp
theorem qfD (n Y q : ℕ) (hq : Squarefree q) :
    (qcy n Y q).card ≤ (2 ^ n) ^ q.primeFactors.card := by
  have h := qgQ n Y q (𝓮 hq.ne_zero)
  rw [qic hq, ← pow_mul, 𝔑, pow_mul] at h
  exact h
def qbh {ι : Type*} [Fintype ι] (d b : ι → ℕ) (a : ℕ) : Prop :=
  ∃ c < qm d, (∀ i, d i ∣ c + b i) ∧ 𝓦 (c + a) (qm d)
noncomputable def qae {ι : Type*} [Fintype ι] (d b : ι → ℕ) (a : ℕ) : ℝ := by
  classical
  exact if qbh d b a then ((qm d).totient : ℝ)⁻¹ else 0
noncomputable def qan (X H q : ℕ) : NNReal :=
  ((𝓳 (H + 1)) ×ˢ (𝓳 q)).sup fun ac =>
    if 𝓦 (ac.2 + ac.1) q then
      𝕕 (|(∑ m ∈ qQ X q ac.2, theta (m + ac.1)) - (X : ℝ) / q.totient|)
        (abs_nonneg _) else 0
theorem qlS {X H q a c : ℕ} (ha : a ≤ H) (hc : c < q)
    (hcop : 𝓦 (c + a) q) :
    |(∑ m ∈ qQ X q c, theta (m + a)) - (X : ℝ) / q.totient| ≤
      (qan X H q : ℝ) := by
  have hm : (a, c) ∈ (𝓳 (H + 1)) ×ˢ (𝓳 q) := by simp; omega
  have h := 𝔧             (f := fun ac : ℕ × ℕ =>
    if 𝓦 (ac.2 + ac.1) q then
      𝕕 (|(∑ m ∈ qQ X q ac.2, theta (m + ac.1)) -
        (X : ℝ) / q.totient|) (abs_nonneg _) else 0) hm
  have hr := 𝖝.mpr h
  simpa only [Prod.fst, Prod.snd, if_pos hcop, ě, qan] using hr
theorem qc4 {ι : Type*} [Fintype ι]
    {d b : ι → ℕ} {a c : ℕ} (hc : c < qm d)
    (hsol : ∀ i, d i ∣ c + b i) :
    qbh d b a ↔ 𝓦 (c + a) (qm d) := by
  constructor
  · rintro ⟨c', hc', hsol', hcop'⟩
    have hmod := (qbN d b hsol c').mp hsol'
    change c' % qm d = c % qm d at hmod
    rw [𝓸 hc', 𝓸 hc] at hmod
    simpa [hmod] using hcop'
  · intro hcop
    exact ⟨c, hc, hsol, hcop⟩
theorem qeE {ι : Type*} [Fintype ι]
    {d b : ι → ℕ} {a : ℕ} (h : qbh d b a) : qa4 d b := by
  obtain ⟨c, hc, hs, _⟩ := h
  exact ⟨c, hc, hs⟩
theorem qi7 {ι : Type*} [Fintype ι]
    {X H a : ℕ} {d b : ι → ℕ} (hd : ∀ i, 0 < d i)
    (hmod : qm d ≤ X) (ha : a ≤ H) :
    |(∑ m ∈ qbl X d b, theta (m + a)) - (X : ℝ) * qae d b a| ≤
      (qan X H (qm d) : ℝ) := by
  classical
  by_cases h : qa4 d b
  · obtain ⟨c, hc, hsol⟩ := h
    by_cases hcop : 𝓦 (c + a) (qm d)
    · rw [qdR X d b hc hsol, qae,
        if_pos ((qc4 hc hsol).mpr hcop)]
      simpa only [div_eq_mul_inv] using qlS (X := X) ha hc hcop
    · have hr : ¬ qbh d b a :=
        fun hr => hcop ((qc4 hc hsol).mp hr)
      have hz : ∑ m ∈ qbl X d b, theta (m + a) = 0 := by
        apply 𝔗
        intro m hm
        obtain ⟨hmX, hmdiv⟩ := 𝒞.mp hm
        have hmX' := (𝒰.mp hmX).1
        have hn := qhq (qbE hd)
          ((qbN d b hsol m).mp hmdiv) hcop (by omega)
        simp [theta, hn]
      simp only [hz, qae, if_neg hr, mul_zero, sub_zero, abs_zero]
      exact 𝔈 _
  · rw [qcB X hd h]
    have hr : ¬ qbh d b a := fun hr => h (qeE hr)
    simp only [Finset.sum_empty, qae, if_neg hr, mul_zero, sub_zero, abs_zero]
    exact 𝔈 _
def qgr {ι : Type*} [Fintype ι] (d b : ι → ℕ) (a : ℕ) : Prop :=
  qdy d b ∧ ∀ p, 𝒳 p → p ∣ qm d →
    ∀ i, p ∣ d i → ¬ 𝓍 p (b i) a
theorem qdl {ι : Type*} [Fintype ι]
    {d b : ι → ℕ} {a : ℕ} (hd : ∀ i, Squarefree (d i)) :
    qbh d b a ↔ qgr d b a := by
  constructor
  · intro h
    refine ⟨qcQ (qeE h), ?_⟩
    obtain ⟨c, _, hsol, hcop⟩ := h
    intro p hp hpq i hpi hba
    have hcb : 𝓍 p (c + b i) 0 := 𝓎.mpr (hpi.trans (hsol i))
    have hca : p ∣ c + a := 𝓎.mp ((hba.add_left c).symm.trans hcb)
    exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hca hpq) hcop
  · rintro ⟨hlocal, hexcl⟩
    obtain ⟨c, hc, hsol⟩ := qcR hd hlocal
    refine ⟨c, hc, hsol, ?_⟩
    by_contra hcop
    obtain ⟨p, hp, hpca, hpq⟩ := 𝒳.not_coprime_iff_dvd.mp hcop
    obtain ⟨i, _, hpi⟩ := (hp.prime.dvd_finsetProd_iff d).mp
      (hpq.trans (qdQ d))
    apply hexcl p hp hpq i hpi
    have hcb : 𝓍 p (c + b i) 0 := 𝓎.mpr (hpi.trans (hsol i))
    have hca : 𝓍 p (c + a) 0 := 𝓎.mpr hpca
    exact 𝕷 (𝕵 c) (hcb.trans hca.symm)
theorem qiF {ι : Type*} [Fintype ι]
    (X a : ℕ) (s : Finset (ι → ℕ)) (A : (ι → ℕ) → ℝ) (b : ι → ℕ) :
    (∑ m ∈ 𝒩 X (2 * X),
      (∑ d ∈ s, if ∀ i, d i ∣ m + b i then A d else 0) * theta (m + a)) =
      ∑ d ∈ s, A d * ∑ m ∈ qbl X d b, theta (m + a) := by
  classical
  simp only [𝓜, ite_mul, zero_mul]
  rw [𝓏]
  apply 𝒡 rfl
  intro d _
  rw [← 𝒹, ← 𝒦]
  rfl
theorem qgE {ι : Type*} [Fintype ι]
    {X H a : ℕ} (hX : 0 < X) (ha : a ≤ H)
    (s : Finset (ι → ℕ)) (A : (ι → ℕ) → ℝ) (b : ι → ℕ)
    (hs : ∀ d ∈ s, (∀ i, 0 < d i) ∧ qm d ≤ X) :
    |qj X (fun m =>
        (∑ d ∈ s, if ∀ i, d i ∣ m + b i then A d else 0) * theta (m + a)) -
      ∑ d ∈ s, A d * qae d b a| ≤
      (X : ℝ)⁻¹ * ∑ d ∈ s, |A d| * (qan X H (qm d) : ℝ) := by
  classical
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX
  have hexp : qj X (fun m =>
      (∑ d ∈ s, if ∀ i, d i ∣ m + b i then A d else 0) * theta (m + a)) -
        ∑ d ∈ s, A d * qae d b a =
      (X : ℝ)⁻¹ * ∑ d ∈ s, A d * ((∑ m ∈ qbl X d b, theta (m + a)) -
        (X : ℝ) * qae d b a) := by
    unfold qj
    rw [qiF]
    let T : (ι → ℕ) → ℝ := fun d => ∑ m ∈ qbl X d b, theta (m + a)
    change (∑ d ∈ s, A d * T d) / X - (∑ d ∈ s, A d * qae d b a) =
      (X : ℝ)⁻¹ * ∑ d ∈ s, A d * (T d - (X : ℝ) * qae d b a)
    rw [𝓊, 𝒦, ← 𝓆]
    apply 𝒡 rfl
    intro d _
    field_simp [hXR.ne']
  rw [hexp, abs_mul, abs_of_pos (inv_pos.mpr hXR)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hXR.le)
  apply (𝕃 _ _).trans
  apply 𝒨
  intro d hd
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (qi7 (hs d hd).1 (hs d hd).2 ha)
    (abs_nonneg _)
theorem qfE (n Y : ℕ) (s : Finset (Fin n → ℕ))
    (E : ℕ → ℝ) (hE : ∀ q, 0 ≤ E q)
    (hbox : ∀ d ∈ s, ∀ i, d i ∈ 𝒶 1 Y)
    (hsq : ∀ d ∈ s, ∀ i, Squarefree (d i))
    (hmod : ∀ d ∈ s, qm d ≤ Y) :
    (∑ d ∈ s, E (qm d)) ≤
      ∑ q ∈ 𝒶 1 Y, if Squarefree q then
        (((2 ^ n) ^ q.primeFactors.card : ℕ) : ℝ) * E q else 0 := by
  classical
  have hmap : ∀ d ∈ s, qm d ∈ 𝒶 1 Y := by
    intro d hd
    exact 𝓋.mpr ⟨qbE
      (fun i => (𝓋.mp (hbox d hd i)).1), hmod d hd⟩
  rw [← 𝕭 hmap]
  apply 𝒨
  intro q _hqY
  let T := s.filter fun d => qm d = q
  have hT : T ⊆ qcy n Y q := by
    intro d hd
    obtain ⟨hds, hdq⟩ := 𝒞.mp hd
    simp only [qcy, 𝒞, 𝒭]
    exact ⟨hbox d hds, hsq d hds, hdq⟩
  have heq : (∑ d ∈ T, E (qm d)) = (T.card : ℝ) * E q := by
    calc
      _ = ∑ _d ∈ T, E q := 𝒡 rfl fun d hd => by
        rw [(𝒞.mp hd).2]
      _ = _ := by simp
  change (∑ d ∈ T, E (qm d)) ≤ _
  rw [heq]
  by_cases hq : Squarefree q
  · rw [if_pos hq]
    have hcard := (𝓿 hT).trans (qfD n Y q hq)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hE q)
  · rw [if_neg hq]
    have hT0 : T = ∅ := by
      apply 𝕟.mpr
      intro d hd
      obtain ⟨hds, hdq⟩ := 𝒞.mp hd
      exact hq (hdq ▸ qdr (hsq d hds))
    simp [hT0]
def qds (n Y : ℕ) : Finset (Fin n → ℕ) :=
  (qau n Y).filter fun d => ∀ i, Squarefree (d i)
theorem qef {n X : ℕ} (hX : 2 ≤ X)
    {F : (Fin n → ℝ) → ℝ} {rho : ℝ} (hbudget : qV F rho)
    (m : ℕ) (hm : 0 < m) (b : Fin n → ℕ) :
    qd X F m b =
      ∑ d ∈ qds n ⌊𝒤 (rho * 𝒜 (X : ℝ))⌋₊,
        if ∀ i, d i ∣ m + b i then qg X F d else 0 := by
  classical
  rw [qdJ hX hbudget m hm b]
  symm
  apply 𝔉 (𝕔 _ _)
  intro d hd hnot
  have hz : qg X F d = 0 := by
    by_contra hne
    exact hnot (𝒞.mpr ⟨hd, (qas.mp hne).1⟩)
  simp only [hz, ite_self]
noncomputable def qb2 {n : ℕ} (X : ℕ)
    (F : (Fin n → ℝ) → ℝ) (rho : ℝ) (b : Fin n → ℕ) (a : ℕ) : ℝ :=
  ∑ d ∈ qds n ⌊𝒤 (rho * 𝒜 (X : ℝ))⌋₊,
    qg X F d * qae d b a
theorem ql8 {X : ℕ} (hX : 2 ≤ X) {rho : ℝ} (hrho1 : rho ≤ 1) :
    ⌊𝒤 (rho * 𝒜 (X : ℝ))⌋₊ ≤ X := by
  have hXR : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  apply Nat.floor_le_of_le
  calc
    𝒤 (rho * 𝒜 (X : ℝ)) ≤ 𝒤 (𝒜 (X : ℝ)) := by
      apply 𝓡.mpr
      nlinarith [qw hX]
    _ = _ := 𝔴 hXR
theorem qj6 {n X H a : ℕ} (hX : 2 ≤ X) (ha : a ≤ H)
    {F : (Fin n → ℝ) → ℝ} {rho M : ℝ} (hrho1 : rho ≤ 1)
    (hbudget : qV F rho) (hM : 0 ≤ M)
    (hbound : ∀ v, (∀ i, 0 ≤ v i) → |F v| ≤ M) (b : Fin n → ℕ) :
    |qj X (fun m => qd X F m b * theta (m + a)) -
      qb2 X F rho b a| ≤
      M / (X : ℝ) * ∑ q ∈ 𝒶 1 ⌊𝒤 (rho * 𝒜 (X : ℝ))⌋₊,
        if Squarefree q then (((2 ^ n) ^ q.primeFactors.card : ℕ) : ℝ) *
          (qan X H q : ℝ) else 0 := by
  classical
  let Y : ℕ := ⌊𝒤 (rho * 𝒜 (X : ℝ))⌋₊
  let s := qds n Y
  have hbox : ∀ d ∈ s, ∀ i, d i ∈ 𝒶 1 Y := by
    intro d hd i
    exact 𝒭.mp (𝒞.mp (𝒞.mp hd).1).1 i
  have hpos : ∀ d ∈ s, ∀ i, 0 < d i := fun d hd i => (𝓋.mp (hbox d hd i)).1
  have hsq : ∀ d ∈ s, ∀ i, Squarefree (d i) := fun d hd => (𝒞.mp hd).2
  have hmod : ∀ d ∈ s, qm d ≤ Y := by
    intro d hd
    exact (qlq (hpos d hd)).trans (𝒞.mp (𝒞.mp hd).1).2
  have hs : ∀ d ∈ s, (∀ i, 0 < d i) ∧ qm d ≤ X :=
    fun d hd => ⟨hpos d hd, (hmod d hd).trans (ql8 hX hrho1)⟩
  have he := qgE (by omega : 0 < X) ha s (qg X F) b hs
  have hexp : qj X (fun m => qd X F m b * theta (m + a)) =
      qj X (fun m => (∑ d ∈ s, if ∀ i, d i ∣ m + b i then
        qg X F d else 0) * theta (m + a)) := by
    unfold qj
    congr 1
    apply 𝒡 rfl
    intro m hm
    dsimp only
    rw [qef hX hbudget m (by
      have := (𝒰.mp hm).1
      omega) b]
  rw [hexp]
  have he' : |qj X (fun m => (∑ d ∈ s, if ∀ i, d i ∣ m + b i then
        qg X F d else 0) * theta (m + a)) - qb2 X F rho b a| ≤
      (X : ℝ)⁻¹ * ∑ d ∈ s, |qg X F d| *
        (qan X H (qm d) : ℝ) := by
    convert he using 1
    congr 2
    unfold qj
    congr 1
    apply 𝒡 rfl
    intro m _
    dsimp only
    congr 1
    apply 𝒡 rfl
    intro d _
    split_ifs <;> rfl
  apply he'.trans
  have hcoeff : ∑ d ∈ s, |qg X F d| *
      (qan X H (qm d) : ℝ) ≤
      M * ∑ d ∈ s, (qan X H (qm d) : ℝ) := by
    rw [𝒦]
    apply 𝒨
    intro d hd
    exact mul_le_mul_of_nonneg_right
      ((qeD X F d).trans (hbound _ (qbB hX (hpos d hd))))
      (𝔈 _)
  have hgroup := qfE n Y s
    (fun q => (qan X H q : ℝ)) (fun q => 𝔈 _) hbox hsq hmod
  calc
    (X : ℝ)⁻¹ * ∑ d ∈ s, |qg X F d| *
        (qan X H (qm d) : ℝ) ≤
      (X : ℝ)⁻¹ * (M * ∑ d ∈ s, (qan X H (qm d) : ℝ)) :=
        mul_le_mul_of_nonneg_left hcoeff (by positivity)
    _ ≤ (X : ℝ)⁻¹ * (M * ∑ q ∈ 𝒶 1 Y, if Squarefree q then
        (((2 ^ n) ^ q.primeFactors.card : ℕ) : ℝ) * (qan X H q : ℝ) else 0) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgroup hM) (by positivity)
    _ = _ := by ring
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
def qdx {j : ℕ} (t : Fin j → ℝ) : ℝ := ∑ i, t i
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable def qcI (lambda : ℝ) (j : ℕ) : ℝ := lambda^j / j.factorial
noncomputable def qad {j : ℕ} (f : (Fin (j+1) → ℝ) → ℝ)
    (t : Fin j → ℝ) : ℝ := ∫ u : ℝ, f (Fin.snoc t u)
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable def q7 {j : ℕ} (f : (Fin j → ℝ) → ℝ) : ℝ := ∫ t, f t^2
noncomputable def qcp (lambda : ℝ) (k : ℕ)
    (f : (j : ℕ) → (Fin j → ℝ) → ℝ) : ℝ :=
  ∑ j ∈ 𝓳 (k+1), qcI lambda j * q7 (f j)
noncomputable def qmm (lambda : ℝ) (k : ℕ)
    (f : (j : ℕ) → (Fin j → ℝ) → ℝ) : ℝ :=
  lambda * ∑ j ∈ 𝓳 (k+1), qcI lambda j *
    q7 (fun t => f j t + qad (f (j+1)) t)
@[simp] theorem qnf (j : ℕ) : q7 (0 : (Fin j → ℝ) → ℝ) = 0 := by
  simp [q7]
@[simp] theorem qm6 (j : ℕ) :
    qad (0 : (Fin (j+1) → ℝ) → ℝ) = 0 := by
  funext t
  simp [qad]
def qat {j : ℕ} (f : (Fin j → ℝ) → ℝ) : Prop :=
  ∀ (e : Equiv.Perm (Fin j)) (t : Fin j → ℝ), f (t ∘ e) = f t
def qe (j : ℕ) (tau : ℝ) : Set (Fin j → ℝ) :=
  {t | (∀ i, 0 < t i) ∧ qdx t < tau}
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
theorem qeY {j : ℕ} {f : (Fin (j+1) → ℝ) → ℝ}
    (hf : Ļ f ⊆ {t | ∀ i, 0 < t i}) (t : Fin j → ℝ) :
    qad f t = ∫ u in Ici (0:ℝ), f (Fin.snoc t u) := by
  unfold qad
  rw [← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards [] with u
  by_cases hu : u ∈ Ici (0:ℝ)
  · rw [𝓖 hu]
  · rw [𝓌 hu]
    by_contra hn
    apply hu
    change 0 ≤ u
    simpa only [Fin.snoc_last] using (hf hn (Fin.last j)).le
def qL (tau : ℝ) (k : ℕ) (f : (j : ℕ) → (Fin j → ℝ) → ℝ) : Prop :=
  0 < k ∧
  (∀ j, j ≤ k → ContDiff ℝ ∞ (f j) ∧ HasCompactSupport (f j) ∧
    tsupport (f j) ⊆ qe j tau ∧ qat (f j)) ∧
  (∀ j, k < j → f j = 0)
def qap (k n : ℕ) : ℕ := (Đ ^ k) n
theorem qj7 (k : ℕ) : qap k 1 = 1 := by
  exact (𝔲.pow).1
theorem qeZ (k n : ℕ) :
    qap (k+1) n = ∑ d ∈ n.divisors, qap k d := by
  simp only [qap, pow_succ, ē]
theorem qi8 (k : ℕ) {p : ℕ} (hp : 𝒳 p) :
    qap k p = k := by
  induction k with
  | zero => simp [qap, hp.ne_one]
  | succ k ih =>
    rw [qeZ, hp.divisors]
    simp [hp.ne_one.symm, qj7, ih, Nat.add_comm]
theorem qgR (k : ℕ) {q : ℕ} (hq : Squarefree q) :
    qap k q = k ^ q.primeFactors.card := by
  rw [qap, ← 𝕮
    (𝔲.pow) hq]
  calc
    _ = ∏ p ∈ q.primeFactors, k := 𝓄 rfl fun p hp =>
      qi8 k (𝓰 hp)
    _ = _ := by simp
theorem qi9 (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (Q : ℕ) :
    (∑ q ∈ 𝒶          1 Q, (∑ d ∈ q.divisors, f d) / (q : ℝ)) ≤
      (∑ d ∈ 𝒶 1 Q, f d / (d : ℝ)) * (harmonic Q : ℝ) := by
  classical
  let s := (𝒶 1 Q).sigma fun q => q.divisors
  let t := (𝒶 1 Q) ×ˢ (𝒶 1 Q)
  let e : (a : ℕ) × ℕ → ℕ × ℕ := fun x => (x.2, x.1/x.2)
  have he_mem : ∀ x ∈ s, e x ∈ t := by
    rintro ⟨q,d⟩ hx
    obtain ⟨hq, hd⟩ := 𝕱.mp hx
    obtain ⟨hq1,hqQ⟩ := 𝓋.mp hq
    obtain ⟨hdq,hq0⟩ := 𝓭.mp hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdq hq1
    have hdle : d ≤ q := 𝕌 hq1 hdq
    have hdivpos : 0 < q/d := Nat.div_pos hdle hd0
    exact 𝓷.mpr ⟨𝓋.mpr ⟨hd0, hdle.trans hqQ⟩,
      𝓋.mpr ⟨hdivpos, (Nat.div_le_self q d).trans hqQ⟩⟩
  have he_inj : Ĳ e s := by
    rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
    obtain ⟨hq,hd⟩ := 𝕱.mp hx
    obtain ⟨hq',hd'⟩ := 𝕱.mp hy
    have hed : d = d' := congrArg Prod.fst he
    have heq : q/d = q'/d' := congrArg Prod.snd he
    have hdq : d ∣ q := (𝓭.mp hd).1
    have hdq' : d' ∣ q' := (𝓭.mp hd').1
    have hqq : q = q' := by
      rw [← Ă hdq, ← Ă hdq', heq, hed]
    subst d'
    subst q'
    rfl
  have hsum : (∑ q ∈ 𝒶 1 Q, (∑ d ∈ q.divisors, f d) / (q : ℝ)) =
      ∑ x ∈ s, f (e x).1 / (e x).1 / (e x).2 := by
    dsimp only [s]
    rw [Finset.sum_sigma]
    apply 𝒡 rfl
    intro q hq
    rw [𝓊]
    apply 𝒡 rfl
    intro d hd
    have hdq := (𝓭.mp hd).1
    dsimp only [e]
    rw [div_div, ← 𝔃, Nat.mul_div_cancel' hdq]
  rw [hsum]
  calc
    _ = ∑ x ∈ s.image e, f x.1 / (x.1 : ℝ) / (x.2 : ℝ) := by
      rw [𝕉 he_inj]
    _ ≤ ∑ x ∈ t, f x.1 / (x.1 : ℝ) / (x.2 : ℝ) := 𝒼 (Finset.image_subset_iff.mpr he_mem)
        (fun x _ _ => div_nonneg (div_nonneg (hf _) (𝒵 _)) (𝒵 _))
    _ = _ := by
      simp only [t, Finset.sum_product, div_eq_mul_inv, 𝓜, 𝒦,
        harmonic_eq_sum_Icc, 𝔿, 𝕀, 𝔒]
      rw [𝓏]
theorem qeN (k Q : ℕ) :
    (∑ q ∈ 𝒶 1 Q, (qap k q : ℝ) / (q : ℝ)) ≤
      (harmonic Q : ℝ) ^ k := by
  induction k with
  | zero =>
    by_cases hQ : Q = 0
    · subst Q; simp
    · have hQ1 : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr hQ
      simp [qap, Ē, ite_div, hQ1]
  | succ k ih =>
    have h := qi9 (fun n => (qap k n : ℝ))
      (fun n => 𝒵 _) Q
    simp only [qeZ, Nat.cast_sum] at ⊢
    apply h.trans
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right ih (by
      simp only [harmonic_eq_sum_Icc, 𝔿, 𝕀, 𝔒]
      exact 𝒽 fun _ _ => inv_nonneg.mpr (𝒵 _))
theorem qcS (T Q : ℕ) :
    (∑ q ∈ 𝒶 1 Q, if Squarefree q then (T : ℝ)^q.primeFactors.card / q else 0) ≤
      (harmonic Q : ℝ)^T := by
  classical
  apply (𝒨 (g := fun q => (qap T q : ℝ)/(q:ℝ)) ?_).trans
    (qeN T Q)
  intro q _
  split_ifs with hq
  · rw [qgR T hq, 𝕴]
  · positivity
theorem qjB {q : ℕ} (hq : Squarefree q) :
    q ≤ 2 ^ q.primeFactors.card * q.totient := by
  rw [𝕤, 𝓠 hq, Ī (𝓮 hq.ne_zero), one_mul]
  calc
    q = ∏ p ∈ q.primeFactors, p := (𝓠 hq).symm
    _ ≤ ∏ p ∈ q.primeFactors, 2 * (p-1) := by
      apply 𝓉 (fun _ _ => 𝕺 _)
      intro p hp
      have := (𝓰 hp).two_le
      omega
    _ = _ := by rw [𝓒, 𝔟]
theorem qid (K Q : ℕ) (E : ℕ → ℝ) (hE : ∀ q, 0 ≤ E q)
    {X L : ℝ} (hX : 0 ≤ X) (hL : 0 ≤ L)
    (hb : ∀ q ∈ 𝒶 1 Q, Squarefree q →
      E q ≤ X/(q:ℝ) * (L + 2^q.primeFactors.card)) :
    (∑ q ∈ 𝒶 1 Q, if Squarefree q then (K:ℝ)^q.primeFactors.card * E q else 0)^2 ≤
      (∑ q ∈ 𝒶 1 Q, E q) * X *
        (L * (harmonic Q : ℝ)^(K^2) + (harmonic Q : ℝ)^(2*K^2)) := by
  classical
  let s := 𝒶 1 Q
  let w : ℕ → ℝ := fun q => if Squarefree q then (K:ℝ)^q.primeFactors.card else 0
  have hcs := 𝕲 s (fun q => 𝓓 (E q))
    (fun q => w q * 𝓓 (E q))
  have heq1 : ∀ q, 𝓓 (E q) * (w q * 𝓓 (E q)) = w q * E q := by
    intro q
    calc
      _ = w q * (𝓓 (E q))^2 := by ring
      _ = _ := by rw [𝕰 (hE q)]
  simp only [heq1, mul_pow, 𝕰 (hE _)] at hcs
  have hsecond : (∑ q ∈ s, w q ^ 2 * E q) ≤
      X * (L * (harmonic Q : ℝ)^(K^2) + (harmonic Q : ℝ)^(2*K^2)) := by
    have hterm : ∀ q ∈ s, w q^2 * E q ≤
        X * (L * (if Squarefree q then ((K^2:ℕ):ℝ)^q.primeFactors.card / q else 0) +
          (if Squarefree q then ((2*K^2:ℕ):ℝ)^q.primeFactors.card / q else 0)) := by
      intro q hq
      have hqR : (0 : ℝ) < q := by exact_mod_cast (𝓋.mp hq).1
      by_cases hsq : Squarefree q
      · simp only [w, if_pos hsq]
        calc
          _ ≤ ((K:ℝ)^q.primeFactors.card)^2 * (X/(q:ℝ) * (L+2^q.primeFactors.card)) :=
            mul_le_mul_of_nonneg_left (hb q hq hsq) (sq_nonneg _)
          _ = _ := by
            rw [𝔃, 𝖁, 𝕴, mul_pow, ← pow_mul, 𝔑,
              pow_mul]
            ring
      · simp [w, hsq]
    calc
      _ ≤ ∑ q ∈ s, X * (L *
          (if Squarefree q then ((K^2:ℕ):ℝ)^q.primeFactors.card / q else 0) +
          (if Squarefree q then ((2*K^2:ℕ):ℝ)^q.primeFactors.card / q else 0)) := 𝒨 hterm
      _ = X * (L * (∑ q ∈ s, if Squarefree q then ((K^2:ℕ):ℝ)^q.primeFactors.card/q else 0) +
          ∑ q ∈ s, if Squarefree q then ((2*K^2:ℕ):ℝ)^q.primeFactors.card/q else 0) := by
        simp only [𝒦, 𝒺, mul_add]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (qcS (K^2) Q) hL)
          (qcS (2*K^2) Q)) hX
  have hsumE : 0 ≤ ∑ q ∈ s, E q := 𝒽 fun q _ => hE q
  have h := hcs.trans (mul_le_mul_of_nonneg_left hsecond hsumE)
  simp only [w, ite_mul, zero_mul] at h
  simpa only [mul_assoc] using h
theorem qjC {X H q a c : ℕ} (hX : 1 ≤ X) (hq : 0 < q)
    (hqX : q ≤ X) (ha : a ≤ H) (hc : c < q) (hsq : Squarefree q) :
    |(∑ m ∈ qQ X q c, theta (m+a)) - (X:ℝ)/q.totient| ≤
      (X:ℝ)/(q:ℝ) * (3 * 𝒜 (2*X+H) + 2^q.primeFactors.card) := by
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hphi : (0:ℝ) < q.totient := by exact_mod_cast 𝕿.mpr               hq
  have hXq : (1:ℝ) ≤ (X:ℝ)/q := (le_div_iff₀ hqR).mpr (by simpa using (show (q:ℝ) ≤ X by exact_mod_cast hqX))
  have hboundpos : (1:ℝ) ≤ 2*X+H := by exact_mod_cast (show 1 ≤ 2*X+H by omega)
  have hlog : 0 ≤ 𝒜 (2*X+H) := 𝒪 hboundpos
  have htheta : ∀ m ∈ qQ X q c, theta (m+a) ≤ 𝒜 (2*X+H) := by
    intro m hm
    have hmhi := (𝒰.mp (𝒞.mp hm).1).2
    by_cases hp : 𝒳 (m+a)
    · rw [theta, if_pos hp]
      exact 𝓔 (by exact_mod_cast hp.pos) (by exact_mod_cast (show m+a ≤ 2*X+H by omega))
    · simpa [theta, hp]
  have hsum : (∑ m ∈ qQ X q c, theta (m+a)) ≤
      3 * ((X:ℝ)/q) * 𝒜 (2*X+H) := by
    calc
      _ ≤ ∑ m ∈ qQ X q c, 𝒜 (2*X+H) := 𝒨 htheta
      _ = ((qQ X q c).card:ℝ) * 𝒜 (2*X+H) := by simp
      _ ≤ ((X:ℝ)/q+2) * 𝒜 (2*X+H) := by
        apply mul_le_mul_of_nonneg_right _ hlog
        have hh := (abs_le.mp (qeW X hq hc)).2
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hlog
  have htot : (X:ℝ)/q.totient ≤ (X:ℝ)/q * (2:ℝ)^q.primeFactors.card := by
    have ht : (q:ℝ) ≤ (2:ℝ)^q.primeFactors.card * q.totient := by
      exact_mod_cast qjB hsq
    apply (div_le_iff₀ hphi).mpr
    have hx := mul_le_mul_of_nonneg_left ht (show 0 ≤ (X:ℝ)/q by positivity)
    field_simp at hx ⊢
    nlinarith
  calc
    _ ≤ (∑ m ∈ qQ X q c, theta (m+a)) + (X:ℝ)/q.totient := by
      have hs0 : 0 ≤ ∑ m ∈ qQ X q c, theta (m+a) := 𝒽 fun m _ => qc8 (m+a)
      have ht0 : 0 ≤ (X:ℝ)/q.totient := by positivity
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    _ ≤ 3 * ((X:ℝ)/q) * 𝒜 (2*X+H) + (X:ℝ)/q * 2^q.primeFactors.card :=
      add_le_add hsum htot
    _ = _ := by ring
theorem qlT {X H q : ℕ} (hX : 1 ≤ X) (hq : 0 < q)
    (hqX : q ≤ X) (hsq : Squarefree q) :
    (qan X H q : ℝ) ≤
      (X:ℝ)/(q:ℝ) * (3 * 𝒜 (2*X+H) + 2^q.primeFactors.card) := by
  have hnonneg : 0 ≤ (X:ℝ)/(q:ℝ) *
      (3 * 𝒜 (2*X+H) + 2^q.primeFactors.card) := by
    have : 0 ≤ 𝒜 (2*X+H) := 𝒪 (by
      exact_mod_cast (show 1 ≤ 2*X+H by omega))
    positivity
  change qan X H q ≤ 𝕕 _ hnonneg
  apply Ĝ
  rintro ⟨a,c⟩ hac
  have ha : a ≤ H := by simpa using (𝓷.mp hac).1
  have hc : c < q := 𝓗.mp (𝓷.mp hac).2
  dsimp only
  split_ifs
  · exact qjC hX hq hqX ha hc hsq
  · exact zero_le
noncomputable def qX (f : ℕ → ℝ) (L U q c : ℕ) : ℝ :=
  ∑ n ∈ (𝒩 L U).filter (fun n => n % q = c), f n
noncomputable def qbM (f : ℕ → ℝ) (Y q c : ℕ) : ℝ :=
  qX f 0 Y q c
theorem qcT (f : ℕ → ℝ) {L U : ℕ} (hLU : L ≤ U) (q c : ℕ) :
    qbM f U q c - qbM f L q c = qX f L U q c := by
  classical
  have hunion : 𝒩 0 U = 𝒩 0 L ∪ 𝒩 L U := by
    ext n
    simp only [𝒰, Finset.mem_union]
    omega
  have hd : Disjoint ((𝒩 0 L).filter fun n => n % q = c)
      ((𝒩 L U).filter fun n => n % q = c) := by
    apply 𝖏.mpr
    intro n hn hm
    have hl := (𝒰.mp (𝒞.mp hn).1).2
    have hu := (𝒰.mp (𝒞.mp hm).1).1
    omega
  simp only [qbM, qX, hunion, Finset.filter_union, Finset.sum_union hd]
  ring
theorem qie (f : ℕ → ℝ) (X q a : ℕ) {c : ℕ} (hc : c < q) :
    (∑ m ∈ qQ X q c, f (m+a)) =
      qX f (X+a) (2*X+a) q ((c+a)%q) := by
  classical
  apply Finset.sum_bij (fun m _ => m+a)
  · intro m hm
    obtain ⟨hm,hmc⟩ := 𝒞.mp hm
    obtain ⟨hmlo,hmhi⟩ := 𝒰.mp hm
    apply 𝒞.mpr
    refine ⟨𝒰.mpr ⟨by omega, by omega⟩, ?_⟩
    have hh : 𝓍         q m c := by
      change m % q = c % q
      rw [hmc, 𝓸 hc]
    exact hh.add_right a
  · intro m _ n _ heq
    omega
  · intro n hn
    obtain ⟨hn,hnc⟩ := 𝒞.mp hn
    obtain ⟨hnlo,hnhi⟩ := 𝒰.mp hn
    have ha : a ≤ n := by omega
    refine ⟨n-a, 𝒞.mpr ⟨𝒰.mpr ⟨by omega, by omega⟩, ?_⟩, 𝕨 ha⟩
    have hh : 𝓍         q ((n-a)+a) (c+a) := by
      change ((n-a)+a) % q = (c+a) % q
      simpa only [𝕨 ha] using hnc
    have hhc := Ĺ a hh
    simpa only [𝓍, 𝓸 hc] using hhc
  · intro m _
    rfl
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
theorem qgS (n : ℕ) : theta n ≤ 𝒧 n := by
  by_cases hn : 𝒳 n
  · simp [theta, hn, 𝓻 hn]
  · simp [theta, hn]
theorem qja (Y : ℕ) :
    (∑ n ∈ 𝒩 0 Y, (𝒧 n - theta n)) =
      Chebyshev.psi Y - Chebyshev.theta Y := by
  simp only [𝓆, Chebyshev.psi, Chebyshev.theta, ĉ,
    theta, 𝒹]
theorem qhH (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (L U q c : ℕ) :
    0 ≤ qX f L U q c := 𝒽 fun n _ => hf n
theorem qhr {U : ℕ} (hU : 1 ≤ U) (L q c : ℕ) :
    |qX 𝒧 L U q c - qX theta L U q c| ≤
      2 * 𝓓 U * 𝒜 U := by
  have hdiff : 0 ≤ qX 𝒧 L U q c -
      qX theta L U q c := by
    rw [qX, qX, ← 𝓆]
    exact 𝒽 fun n _ => sub_nonneg.mpr (qgS n)
  rw [abs_of_nonneg hdiff, qX, qX, ← 𝓆]
  calc
    _ ≤ ∑ n ∈ 𝒩 0 U, (𝒧 n - theta n) := by
      apply 𝒼
      · intro n hn
        obtain ⟨hn,_⟩ := 𝒞.mp hn
        obtain ⟨hnL,hnU⟩ := 𝒰.mp hn
        exact 𝒰.mpr ⟨by omega, hnU⟩
      · intro n _ _
        exact sub_nonneg.mpr (qgS n)
    _ = Chebyshev.psi U - Chebyshev.theta U := qja U
    _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast hU)
theorem qgs {L U bound : ℕ} (hU : U ≤ bound) (hb : 1 ≤ bound)
    (q c : ℕ) : qX theta L U q c ≤ (U-L:ℕ) * 𝒜 bound := by
  have hlog : 0 ≤ 𝒜 (bound:ℝ) := 𝒪 (by exact_mod_cast hb)
  calc
    _ ≤ ∑ n ∈ (𝒩 L U).filter (fun n => n % q = c), 𝒜 bound := by
      apply 𝒨
      intro n hn
      have hnU := (𝒰.mp (𝒞.mp hn).1).2
      by_cases hp : 𝒳 n
      · rw [theta, if_pos hp]
        exact 𝓔 (by exact_mod_cast hp.pos) (by exact_mod_cast hnU.trans hU)
      · simpa [theta, hp]
    _ = (((𝒩 L U).filter (fun n => n % q = c)).card:ℝ) * 𝒜 bound := by simp
    _ ≤ (U-L:ℕ) * 𝒜 bound := by
      apply mul_le_mul_of_nonneg_right _ hlog
      exact_mod_cast (𝖈 (𝒩 L U) (fun n => n % q = c)).trans_eq
        (ī L U)
theorem qgT {X H a : ℕ} (hX : 1 ≤ X) (ha : a ≤ H) (q c : ℕ) :
    |qX theta (X+a) (2*X+a) q c - qX theta X (2*X) q c| ≤
      2*(H:ℝ) * 𝒜 (2*X+H) := by
  have hid : qX theta (X+a) (2*X+a) q c - qX theta X (2*X) q c =
      qX theta (2*X) (2*X+a) q c - qX theta X (X+a) q c := by
    rw [← qcT theta (by omega), ← qcT theta (by omega),
      ← qcT theta (by omega), ← qcT theta (by omega)]
    ring
  rw [hid]
  have hA := qgs (L := 2*X) (U := 2*X+a) (bound := 2*X+H)
    (by omega) (by omega) q c
  have hB := qgs (L := X) (U := X+a) (bound := 2*X+H)
    (by omega) (by omega) q c
  simp only [𝖌, 𝓣, 𝔃, 𝖁] at hA hB
  have hA0 := qhH theta qc8 (2*X) (2*X+a) q c
  have hB0 := qhH theta qc8 X (X+a) q c
  have haR : (a:ℝ) ≤ H := by exact_mod_cast ha
  have hlog : 0 ≤ 𝒜        (2*(X:ℝ)+H) := 𝒪               (by
    exact_mod_cast (show 1 ≤ 2*X+H by omega))
  have hah := mul_le_mul_of_nonneg_right haR hlog
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
noncomputable def qaq (x : ℝ) (q : ℕ) : NNReal :=
  (𝓳 q).sup fun c => if 𝓦 c q then
    𝕕 (|qbM 𝒧 ⌊x⌋₊ q c - x/q.totient|)
      (abs_nonneg _) else 0
theorem qgt (X : ℕ) {q c : ℕ} (hc : c < q) (hcop : 𝓦 c q) :
    |qbM 𝒧 X q c - (X:ℝ)/q.totient| ≤
      (qaq X q : ℝ) := by
  have h := 𝔧 (f := fun c => if 𝓦 c q then
    𝕕 (|qbM 𝒧 ⌊(X:ℝ)⌋₊ q c -
      (X:ℝ)/q.totient|) (abs_nonneg _) else 0) (𝓗.mpr hc)
  have hr := 𝖝.mpr h
  simpa only [if_pos hcop, ě, ĉ, qaq] using hr
def qN : Prop :=
  ∀ A : ℝ, 0 < A → ∃ b : ℝ, 0 < b ∧ ∃ M : ℝ, 0 < M ∧ ∃ x₀ : ℝ, 1 < x₀ ∧
    ∀ x : ℝ, x₀ ≤ x →
      (∑ q ∈ 𝒶 1 ⌊x^(1/2:ℝ) * (𝒜 x)^(-b)⌋₊,
        (qaq x q : ℝ)) ≤ M*x*(𝒜 x)^(-A)
theorem qej (X : ℕ) {q c : ℕ}
    (hc : c < q) (hcop : 𝓦 c q) :
    |qX 𝒧 X (2*X) q c - (X:ℝ)/q.totient| ≤
      (qaq (2*X:ℕ) q : ℝ) + (qaq X q : ℝ) := by
  rw [← qcT _ (by omega)]
  have hid : qbM 𝒧 (2*X) q c -
      qbM 𝒧 X q c - (X:ℝ)/q.totient =
      (qbM 𝒧 (2*X) q c - ((2*X:ℕ):ℝ)/q.totient) -
      (qbM 𝒧 X q c - (X:ℝ)/q.totient) := by
    push_cast
    ring
  rw [hid]
  exact (abs_sub _ _).trans (add_le_add (qgt (2*X) hc hcop)
    (qgt X hc hcop))
theorem qfF {X H q a c : ℕ} (hX : 1 ≤ X)
    (ha : a ≤ H) (hc : c < q) (hcop : 𝓦 (c+a) q) :
    |(∑ m ∈ qQ X q c, theta (m+a)) - (X:ℝ)/q.totient| ≤
      (qaq (2*X:ℕ) q : ℝ) + (qaq X q : ℝ) +
        2 * 𝓓 (2*(X:ℝ)) * 𝒜 (2*(X:ℝ)) +
        2*(H:ℝ) * 𝒜 (2*X+H) := by
  let r := (c+a)%q
  have hq : 0 < q := by omega
  have hr : r < q := 𝔪          _ hq
  have hrcop : 𝓦           r q := by
    change Nat.gcd ((c+a)%q) q = 1
    rw [← Nat.gcd_rec q (c+a), Nat.gcd_comm]
    exact hcop
  rw [qie theta X q a hc]
  have hs := qgT hX ha q r
  have hp := qhr (U := 2*X) (by omega) X q r
  have he := qej X hr hrcop
  have htri := abs_sub_le (qX theta (X+a) (2*X+a) q r)
    (qX theta X (2*X) q r) ((X:ℝ)/q.totient)
  have htri' := abs_sub_le (qX theta X (2*X) q r)
    (qX 𝒧 X (2*X) q r) ((X:ℝ)/q.totient)
  rw [abs_sub_comm (qX 𝒧 _ _ _ _)] at hp
  norm_cast at hp
  simpa only [r] using (show |qX theta (X+a) (2*X+a) q r - (X:ℝ)/q.totient| ≤
      (qaq (2*X:ℕ) q : ℝ) + (qaq X q : ℝ) +
        2 * 𝓓 (2*(X:ℝ)) * 𝒜 (2*(X:ℝ)) +
        2*(H:ℝ) * 𝒜 (2*X+H) by
    push_cast at hp
    linarith)
theorem qhs {X H q : ℕ} (hX : 1 ≤ X) :
    (qan X H q : ℝ) ≤
      (qaq (2*X:ℕ) q : ℝ) + (qaq X q : ℝ) +
        2 * 𝓓 (2*(X:ℝ)) * 𝒜 (2*(X:ℝ)) +
        2*(H:ℝ) * 𝒜 (2*X+H) := by
  have hlog : 0 ≤ 𝒜 (2*(X:ℝ)) := 𝒪 (by
    exact_mod_cast (show 1 ≤ 2*X by omega))
  have hlog' : 0 ≤ 𝒜 (2*(X:ℝ)+H) := 𝒪 (by
    exact_mod_cast (show 1 ≤ 2*X+H by omega))
  have hnonneg : 0 ≤ (qaq (2*X:ℕ) q : ℝ) + (qaq X q : ℝ) +
      2 * 𝓓 (2*(X:ℝ)) * 𝒜 (2*(X:ℝ)) +
      2*(H:ℝ) * 𝒜 (2*X+H) := by positivity
  change qan X H q ≤ 𝕕 _ hnonneg
  apply Ĝ
  rintro ⟨a,c⟩ hac
  have ha : a ≤ H := by simpa using (𝓷.mp hac).1
  have hc : c < q := 𝓗.mp (𝓷.mp hac).2
  dsimp only
  split_ifs with hcop
  · exact qfF hX ha hc hcop
  · exact zero_le
theorem qfS {X : ℕ} (hX : 1 ≤ X) (H Q : ℕ) :
    (∑ q ∈ 𝒶 1 Q, (qan X H q : ℝ)) ≤
      (∑ q ∈ 𝒶 1 Q, (qaq (2*X:ℕ) q : ℝ)) +
      (∑ q ∈ 𝒶 1 Q, (qaq X q : ℝ)) +
      (Q:ℝ) * (2 * 𝓓 (2*(X:ℝ)) * 𝒜 (2*(X:ℝ)) +
        2*(H:ℝ) * 𝒜 (2*X+H)) := by
  apply (𝒨 (fun q _ => qhs (H:=H) (q:=q) hX)).trans_eq
  simp only [𝒺, 𝓂, 𝖒, 𝕪,
    nsmul_eq_mul]
  ring
noncomputable def qaM (rho : ℝ) (X : ℕ) : ℕ := ⌊(X:ℝ)^rho⌋₊
theorem qif {rho : ℝ} (hrho : rho < 1/2) (b : ℝ) :
    ∀ᶠ x : ℝ in atTop, x^rho ≤ x^(1/2:ℝ) * (𝒜 x)^(-b) := by
  have h := (isLittleO_log_rpow_rpow_atTop b (show (0:ℝ) < 1/2-rho by linarith)).bound
    (show (0:ℝ) < 1 by norm_num)
  filter_upwards [h, eventually_gt_atTop 1] with x hx hx1
  have hx0 : 0 < x := by linarith
  have hL : 0 < 𝒜        x := 𝔍            hx1
  simp only [𝒬, abs_of_nonneg (𝔎 hL.le _),
    abs_of_nonneg (𝔎 hx0.le _), one_mul] at hx
  rw [𝔫 hL.le, ← div_eq_mul_inv]
  apply (le_div_iff₀ (𝕘 hL b)).mpr
  calc
    _ ≤ x^rho * x^(1/2-rho) := mul_le_mul_of_nonneg_left hx (𝔎 hx0.le _)
    _ = _ := by rw [← 𝔇 hx0]; congr 1; ring
theorem qjb (x : ℝ) (Q : ℕ) :
    0 ≤ ∑ q ∈ 𝒶          1 Q, (qaq x q : ℝ) := by positivity
theorem qfT (hBV : qN) {rho : ℝ}
    (hrho : 0 ≤ rho) (hrhohalf : rho < 1/2) {k : ℕ} (hk : 1 ≤ k) (A : ℕ) :
    Tendsto (fun X : ℕ =>
      ((∑ q ∈ 𝒶 1 (qaM rho X), (qaq (k*X:ℕ) q : ℝ)) / X) *
        (𝒜 (X:ℝ))^A) atTop (nhds 0) := by
  obtain ⟨b,hb,M,hM,x₀,hx₀,hest⟩ := hBV (A+1) (by positivity)
  have hkR : (0:ℝ) < k := by exact_mod_cast (show 0<k by omega)
  have hXlim : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hkXlim : Tendsto (fun X : ℕ => ((k*X:ℕ):ℝ)) atTop atTop := by
    simpa only [𝔃] using hXlim.const_mul_atTop hkR
  have hLlim : Tendsto (fun X : ℕ => 𝒜 (X:ℝ)) atTop atTop :=
    𝒻.comp hXlim
  have hlim : Tendsto (fun X : ℕ => (M*(k:ℝ)) / 𝒜 (X:ℝ)) atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, mul_zero, 𝒷] using
      (tendsto_inv_atTop_zero.comp hLlim).const_mul (M*(k:ℝ))
  apply squeeze_zero' _ _ hlim
  · filter_upwards [eventually_ge_atTop 2] with X hX
    exact mul_nonneg (div_nonneg (qjb _ _) (𝒵 _))
      (pow_nonneg (qw hX).le _)
  · filter_upwards [eventually_ge_atTop 2, hkXlim.eventually (eventually_ge_atTop x₀),
        hkXlim.eventually (qif hrhohalf b)] with X hX hx hcut
    have hX0 : (0:ℝ) < X := by exact_mod_cast (show 0<X by omega)
    have hLX : 0 < 𝒜 (X:ℝ) := qw hX
    have hkX0 : (0:ℝ) < ((k*X:ℕ):ℝ) := by positivity
    have hXkX : (X:ℝ) ≤ ((k*X:ℕ):ℝ) := by exact_mod_cast (Nat.le_mul_of_pos_left X hk)
    have hLle : 𝒜        (X:ℝ) ≤ 𝒜        ((k*X:ℕ):ℝ) := 𝓔               hX0 hXkX
    have hQ : qaM rho X ≤
        ⌊(((k*X:ℕ):ℝ))^(1/2:ℝ) * (𝒜 ((k*X:ℕ):ℝ))^(-b)⌋₊ :=
      Nat.floor_le_floor ((Real.rpow_le_rpow hX0.le hXkX hrho).trans hcut)
    have hsum : (∑ q ∈ 𝒶 1 (qaM rho X),
        (qaq (k*X:ℕ) q : ℝ)) ≤
        M * ((k*X:ℕ):ℝ) * (𝒜 ((k*X:ℕ):ℝ))^(-(A+1:ℝ)) := by
      apply le_trans _ (hest _ hx)
      apply 𝒼 (Finset.Icc_subset_Icc le_rfl hQ)
      intro q _ _
      exact 𝔈 _
    have hlogpow : (𝒜 ((k*X:ℕ):ℝ))^(-(A+1:ℝ)) ≤
        (𝒜 (X:ℝ))^(-(A+1:ℝ)) := 𝖀 hLX hLle (by have := 𝒵 (α:=ℝ) A; linarith)
    calc
      _ ≤ (M * ((k*X:ℕ):ℝ) * (𝒜 ((k*X:ℕ):ℝ))^(-(A+1:ℝ)) / X) *
          (𝒜 (X:ℝ))^A :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsum hX0.le) (by positivity)
      _ ≤ (M * ((k*X:ℕ):ℝ) * (𝒜 (X:ℝ))^(-(A+1:ℝ)) / X) *
          (𝒜 (X:ℝ))^A := by gcongr
      _ = (M*(k:ℝ)) / 𝒜 (X:ℝ) := by
        rw [𝔫 hLX.le]
        have hnat : (A:ℝ)+1 = ((A+1:ℕ):ℝ) := by push_cast; rfl
        rw [hnat, 𝔤, pow_succ, 𝔃]
        field_simp
theorem qd8 (H : ℕ → ℕ) {D B : ℝ}
    (hH : ∀ᶠ X : ℕ in atTop, (H X:ℝ) ≤ D*(𝒜 (X:ℝ))^B) :
    ∀ᶠ X : ℕ in atTop, H X ≤ X := by
  have hlim : Tendsto (fun X : ℕ => D * ((𝒜 (X:ℝ))^B / (X:ℝ)))
      atTop (nhds 0) := by
    have hh := ((isLittleO_log_rpow_rpow_atTop B (show (0:ℝ)<1 by norm_num)).tendsto_div_nhds_zero
      ).comp tendsto_natCast_atTop_atTop
    simpa only [𝓩, 𝒷, mul_zero] using hh.const_mul D
  filter_upwards [hH, hlim.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),
    eventually_ge_atTop 1] with X hHX hsmall hX
  have hX0 : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have hh : D*(𝒜 (X:ℝ))^B ≤ (X:ℝ) := by
    rw [← mul_div_assoc] at hsmall
    exact (div_lt_one hX0).mp hsmall |>.le
  exact_mod_cast hHX.trans hh
theorem qgU {X H : ℕ} (hX : 3 ≤ X) (hH : H ≤ X) :
    𝒜 (2*(X:ℝ)+H) ≤ 2 * 𝒜 (X:ℝ) := by
  have hX3 : (3:ℝ) ≤ X := by exact_mod_cast hX
  have hHle : (H:ℝ) ≤ X := by exact_mod_cast hH
  have hX0 : (0:ℝ)<X := by linarith
  calc
    _ ≤ 𝒜 ((X:ℝ)^2) := 𝓔 (by positivity) (by nlinarith)
    _ = _ := by rw [𝖉]; norm_num
theorem qig {x L : ℝ} (hx : 0<x) (rho b : ℝ) :
    x^rho * x^b * L / x = L / x^(1-rho-b) := by
  rw [div_eq_mul_inv L, ← 𝔫 hx.le]
  have he : -(1-rho-b) = rho+b-1 := by ring
  rw [he, 𝕇 hx, 𝔇 hx, 𝓩]
  ring
theorem qgF (H : ℕ → ℕ) {rho D B : ℝ}
    (hrhohalf : rho < 1/2) (hD : 0 < D)
    (hH : ∀ᶠ X : ℕ in atTop, (H X:ℝ) ≤ D*(𝒜 (X:ℝ))^B) (A : ℕ) :
    Tendsto (fun X : ℕ =>
      ((qaM rho X:ℝ) *
        (2*𝓓 (2*(X:ℝ))*𝒜 (2*(X:ℝ)) +
          2*(H X:ℝ)*𝒜 (2*(X:ℝ)+H X)) / X) *
        (𝒜 (X:ℝ))^A) atTop (nhds 0) := by
  have hlim1 : Tendsto (fun X : ℕ =>
      (𝒜 (X:ℝ))^((A:ℝ)+1) / (X:ℝ)^(1/2-rho)) atTop (nhds 0) := by
    exact ((isLittleO_log_rpow_rpow_atTop ((A:ℝ)+1) (by linarith)).tendsto_div_nhds_zero
      ).comp tendsto_natCast_atTop_atTop
  have hlim2 : Tendsto (fun X : ℕ =>
      (𝒜 (X:ℝ))^(B+(A:ℝ)+1) / (X:ℝ)^(1-rho)) atTop (nhds 0) := by
    exact ((isLittleO_log_rpow_rpow_atTop (B+(A:ℝ)+1) (by linarith)).tendsto_div_nhds_zero
      ).comp tendsto_natCast_atTop_atTop
  have hlim := (hlim1.const_mul 8).add (hlim2.const_mul (4*D))
  simp only [mul_zero, add_zero] at hlim
  apply squeeze_zero' _ _ hlim
  · filter_upwards [eventually_ge_atTop 3] with X hX
    have hlog1 : 0 ≤ 𝒜 (2*(X:ℝ)) := 𝒪 (by
      exact_mod_cast (show 1 ≤ 2*X by omega))
    have hlog2 : 0 ≤ 𝒜 (2*(X:ℝ)+H X) := 𝒪 (by
      exact_mod_cast (show 1 ≤ 2*X+H X by omega))
    have hlog : 0 ≤ 𝒜 (X:ℝ) := (qw (by omega)).le
    positivity
  · filter_upwards [hH, qd8 H hH,
      eventually_ge_atTop 3] with X hHX hHX' hX
    have hX0 : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
    have hL : 0<𝒜 (X:ℝ) := qw (by omega)
    have hlog1 : 𝒜 (2*(X:ℝ)) ≤ 2*𝒜 (X:ℝ) := by
      simpa only [𝖅, add_zero] using qgU (H:=0) hX (𝕺 X)
    have hlog2 := qgU hX hHX'
    have hlog1' : 0 ≤ 𝒜 (2*(X:ℝ)) := 𝒪 (by
      exact_mod_cast (show 1 ≤ 2*X by omega))
    have hlog2' : 0 ≤ 𝒜 (2*(X:ℝ)+H X) := 𝒪 (by
      exact_mod_cast (show 1 ≤ 2*X+H X by omega))
    have hroot : 𝓓 (2*(X:ℝ)) ≤ 2*(X:ℝ)^(1/2:ℝ) := by
      rw [← ā]
      apply (Real.sqrt_le_left (by positivity)).mpr
      nlinarith [𝕰 hX0.le]
    have hQ : (qaM rho X:ℝ) ≤ (X:ℝ)^rho := 𝔥 (𝔎 hX0.le _)
    calc
      _ ≤ ((X:ℝ)^rho *
          (2*(2*(X:ℝ)^(1/2:ℝ))*(2*𝒜 (X:ℝ)) +
            2*(D*(𝒜 (X:ℝ))^B)*(2*𝒜 (X:ℝ))) / X) *
          (𝒜 (X:ℝ))^A := by gcongr
      _ = 8*((𝒜 (X:ℝ))^((A:ℝ)+1)/(X:ℝ)^(1/2-rho)) +
          (4*D)*((𝒜 (X:ℝ))^(B+(A:ℝ)+1)/(X:ℝ)^(1-rho)) := by
        have hLA : (𝒜 (X:ℝ))^((A:ℝ)+1) = (𝒜 (X:ℝ))^A * 𝒜 (X:ℝ) := by
          rw [𝔇 hL, 𝔤, 𝓩]
        have hLBA : (𝒜 (X:ℝ))^(B+(A:ℝ)+1) =
            (𝒜 (X:ℝ))^B * (𝒜 (X:ℝ))^A * 𝒜 (X:ℝ) := by
          rw [𝔇 hL, 𝔇 hL, 𝔤, 𝓩]
        rw [hLA, hLBA]
        have h1 := qig (L:=𝒜 (X:ℝ)) hX0 rho (1/2)
        have h2 := qig (L:=𝒜 (X:ℝ)) hX0 rho 0
        simp only [Real.rpow_zero, mul_one, sub_zero] at h2
        have hex : (1:ℝ)-rho-1/2 = 1/2-rho := by ring
        rw [hex] at h1
        calc
          _ = 8 * (𝒜 (X:ℝ))^A *
                ((X:ℝ)^rho*(X:ℝ)^(1/2:ℝ)*𝒜 (X:ℝ)/(X:ℝ)) +
              (4*D)*(𝒜 (X:ℝ))^B*(𝒜 (X:ℝ))^A *
                ((X:ℝ)^rho*𝒜 (X:ℝ)/(X:ℝ)) := by ring
          _ = _ := by rw [h1,h2]; ring
theorem qiG (hBV : qN) (H : ℕ → ℕ)
    {rho D B : ℝ} (hrho : 0 ≤ rho) (hrhohalf : rho < 1/2) (hD : 0 < D)
    (hH : ∀ᶠ X : ℕ in atTop, (H X:ℝ) ≤ D*(𝒜 (X:ℝ))^B) (A : ℕ) :
    Tendsto (fun X : ℕ =>
      ((∑ q ∈ 𝒶 1 (qaM rho X), (qan X (H X) q : ℝ)) / X) *
        (𝒜 (X:ℝ))^A) atTop (nhds 0) := by
  have h1 := qfT hBV hrho hrhohalf (k:=1) (by norm_num) A
  have h2 := qfT hBV hrho hrhohalf (k:=2) (by norm_num) A
  have htail := qgF H hrhohalf hD hH A
  have hlim := (h2.add h1).add htail
  simp only [add_zero, one_mul] at hlim
  apply squeeze_zero' _ _ hlim
  · filter_upwards [eventually_ge_atTop 2] with X hX
    have hL := (qw hX).le
    positivity
  · filter_upwards [eventually_ge_atTop 2] with X hX
    have hh := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (qfS (X:=X) (by omega)
        (H X) (qaM rho X)) (show (0:ℝ)≤X by positivity))
      (pow_nonneg (qw hX).le A)
    convert hh using 1 <;> try rfl
    ring
theorem qeg (Q : ℕ) : 0 ≤ (harmonic Q : ℝ) := by
  simp only [harmonic, 𝔿, 𝕀, 𝔒]
  positivity
theorem qk2 {Q X : ℕ} (hQX : Q ≤ X) (hL : 1 ≤ 𝒜 (X:ℝ)) :
    (harmonic Q : ℝ) ≤ 2 * 𝒜 (X:ℝ) := by
  have hmono : (harmonic Q : ℝ) ≤ (harmonic X : ℝ) := by
    simp only [harmonic, 𝔿, 𝕀, 𝔒]
    exact 𝒼 (𝕢 hQX) (by intros; positivity)
  have hh := harmonic_le_one_add_log X
  linarith
theorem qmI {rho : ℝ} (hrho : rho ≤ 1) {X : ℕ} (hX : 1 ≤ X) :
    qaM rho X ≤ X := by
  have hX1 : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hh := Real.rpow_le_rpow_of_exponent_le hX1 hrho
  rw [𝓩] at hh
  have hfloor := 𝔥 (𝔎 (𝒵 X) rho)
  exact_mod_cast hfloor.trans hh
theorem qiH (K : ℕ) {X H Q : ℕ}
    (hX : 3 ≤ X) (hH : H ≤ X) (hQ : Q ≤ X) (hL : 1 ≤ 𝒜 (X:ℝ)) :
    3*𝒜 (2*(X:ℝ)+H)*(harmonic Q:ℝ)^(K^2) +
      (harmonic Q:ℝ)^(2*K^2) ≤
    (6*(2:ℝ)^(K^2)+(2:ℝ)^(2*K^2)) * (𝒜 (X:ℝ))^(2*K^2+1) := by
  have hL0 : 0 ≤ 𝒜 (X:ℝ) := by linarith
  have hhar := qk2 hQ hL
  have hlog := qgU hX hH
  have hpow1 : (𝒜 (X:ℝ))^(K^2+1) ≤ (𝒜 (X:ℝ))^(2*K^2+1) :=
    pow_le_pow_right₀ hL (by omega)
  have hpow2 : (𝒜 (X:ℝ))^(2*K^2) ≤ (𝒜 (X:ℝ))^(2*K^2+1) :=
    pow_le_pow_right₀ hL (by omega)
  calc
    _ ≤ (3*(2*𝒜 (X:ℝ)))*(2*𝒜 (X:ℝ))^(K^2) +
        (2*𝒜 (X:ℝ))^(2*K^2) := by
      apply add_le_add
      · apply mul_le_mul
        · linarith
        · exact pow_le_pow_left₀ (qeg Q) hhar _
        · exact pow_nonneg (qeg Q) _
        · positivity
      · exact pow_le_pow_left₀ (qeg Q) hhar _
    _ = 6*(2:ℝ)^(K^2)*(𝒜 (X:ℝ))^(K^2+1) +
        (2:ℝ)^(2*K^2)*(𝒜 (X:ℝ))^(2*K^2) := by rw [mul_pow, mul_pow, pow_succ]; ring
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hpow1 (show (0:ℝ)≤6*2^(K^2) by positivity),
      mul_le_mul_of_nonneg_left hpow2 (show (0:ℝ)≤2^(2*K^2) by positivity)]
noncomputable def qbG (K X H Q : ℕ) : ℝ :=
  ∑ q ∈ 𝒶 1 Q, if Squarefree q then (K:ℝ)^q.primeFactors.card *
    (qan X H q : ℝ) else 0
theorem qfq (K X H Q : ℕ) : 0 ≤ qbG K X H Q := by
  classical
  apply 𝒽
  intro q _
  split_ifs <;> positivity
theorem qjc (K : ℕ) {X H Q : ℕ}
    (hX : 3 ≤ X) (hH : H ≤ X) (hQ : Q ≤ X) (hL : 1 ≤ 𝒜 (X:ℝ)) :
    (qbG K X H Q)^2 ≤
      (∑ q ∈ 𝒶 1 Q, (qan X H q : ℝ)) * X *
      ((6*(2:ℝ)^(K^2)+(2:ℝ)^(2*K^2)) * (𝒜 (X:ℝ))^(2*K^2+1)) := by
  have hlog : 0 ≤ 3 * 𝒜 (2*(X:ℝ)+H) := by
    have hh : 0 ≤ 𝒜 (2*(X:ℝ)+H) := 𝒪 (by
      exact_mod_cast (show 1 ≤ 2*X+H by omega))
    positivity
  apply (qid K Q (fun q => (qan X H q : ℝ))
    (fun q => 𝔈 _) (𝒵 X) hlog ?_).trans
  · apply mul_le_mul_of_nonneg_left (qiH K hX hH hQ hL)
    positivity
  · intro q hq hsq
    obtain ⟨hq1,hqQ⟩ := 𝓋.mp hq
    exact qlT (by omega) hq1 (hqQ.trans hQ) hsq
theorem qiI (hBV : qN) (K : ℕ) (H : ℕ → ℕ)
    {rho D B : ℝ} (hrho : 0 ≤ rho) (hrhohalf : rho < 1/2) (hD : 0 < D)
    (hH : ∀ᶠ X : ℕ in atTop, (H X:ℝ) ≤ D*(𝒜 (X:ℝ))^B) (A : ℕ) :
    Tendsto (fun X : ℕ => (qbG K X (H X) (qaM rho X) / X) *
      (𝒜 (X:ℝ))^A) atTop (nhds 0) := by
  let c : ℝ := 6*(2:ℝ)^(K^2)+(2:ℝ)^(2*K^2)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hlim := (qiG hBV H hrho hrhohalf hD hH
    (2*K^2+1+2*A)).const_mul c
  simp only [mul_zero] at hlim
  have hsqrt := hlim.sqrt
  simp only [Real.sqrt_zero] at hsqrt
  have hLlim : Tendsto (fun X : ℕ => 𝒜 (X:ℝ)) atTop atTop :=
    𝒻.comp tendsto_natCast_atTop_atTop
  apply squeeze_zero' _ _ hsqrt
  · filter_upwards [eventually_ge_atTop 2] with X hX
    exact mul_nonneg (div_nonneg (qfq _ _ _ _) (𝒵 _))
      (pow_nonneg (qw hX).le _)
  · filter_upwards [eventually_ge_atTop 3, qd8 H hH,
      hLlim.eventually (eventually_ge_atTop 1)] with X hX hHX hLX
    have hX0 : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
    have hs := qjc K hX hHX
      (qmI (by linarith : rho ≤ 1) (by omega)) hLX
    have hh : ((qbG K X (H X) (qaM rho X) / X) *
        (𝒜 (X:ℝ))^A)^2 ≤
        c * (((∑ q ∈ 𝒶 1 (qaM rho X), (qan X (H X) q : ℝ)) / X) *
          (𝒜 (X:ℝ))^(2*K^2+1+2*A)) := by
      have hm := mul_le_mul_of_nonneg_right hs
        (show 0 ≤ (𝒜 (X:ℝ))^(2*A)/(X:ℝ)^2 by positivity)
      dsimp only [c]
      convert hm using 1 <;> try rfl
      · rw [mul_pow, div_pow, ← pow_mul, 𝔑 A 2]
        ring
      · rw [pow_add]
        field_simp
    have hnonneg : 0 ≤ (qbG K X (H X) (qaM rho X) / X) *
        (𝒜 (X:ℝ))^A := by
      apply mul_nonneg (div_nonneg (qfq _ _ _ _) hX0.le)
      exact pow_nonneg (by linarith) _
    have hh' := Real.sqrt_le_sqrt hh
    simpa only [Real.sqrt_sq hnonneg] using hh'
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
def qax (H : Finset ℤ) (p : ℕ) : ℕ :=
  (H.image fun a => a % (p:ℤ)).card
noncomputable def qR (H : Finset ℤ) (p : ℕ) : ℝ :=
  (1 - (qax H p : ℝ)/(p:ℝ)) / (1 - 1/(p:ℝ))^H.card
noncomputable def qay (H : Finset ℤ) : ℝ :=
  ∏' p : 𝒠, qR H p
noncomputable def qdz (H : Finset ℤ) (y : ℕ) : ℝ :=
  ∏ p ∈ 𝓢 y, qR H p
theorem qgV (H : Finset ℤ) (p : ℕ) : qax H p ≤ H.card := 𝖐
theorem qkD (s : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ (1-u)^s - (1-(s:ℝ)*u) ∧
    (1-u)^s - (1-(s:ℝ)*u) ≤ (s:ℝ)^2*u^2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hid : (1-u)^(s+1) - (1-((s+1:ℕ):ℝ)*u) =
        (1-u)*((1-u)^s-(1-(s:ℝ)*u))+(s:ℝ)*u^2 := by
      rw [pow_succ, 𝓣, 𝓯]
      ring
    rw [hid]
    constructor
    · exact add_nonneg (mul_nonneg (by linarith) ih.1) (by positivity)
    · have hh := mul_le_mul_of_nonneg_left ih.2 (by linarith : 0≤1-u)
      have hpos : 0 ≤ (s:ℝ)^2*u^2 := by positivity
      have hsm : (1-u)*((s:ℝ)^2*u^2) ≤ (s:ℝ)^2*u^2 := by nlinarith
      push_cast
      nlinarith [sq_nonneg u, 𝒵 (α:=ℝ) s]
theorem qhI (s : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    |(1-(s:ℝ)/(p:ℝ))/(1-1/(p:ℝ))^s - 1| ≤
      ((s:ℝ)^2 * (2:ℝ)^s) / (p:ℝ)^2 := by
  have hpR : (2:ℝ)≤p := by exact_mod_cast hp
  have hp0 : (0:ℝ)<p := by linarith
  have hu0 : 0 ≤ (1:ℝ)/p := by positivity
  have hu1 : (1:ℝ)/p ≤ 1/2 := (one_div_le_one_div_of_le (by norm_num) hpR)
  have hs := qkD s hu0 (by linarith)
  have hm : (s:ℝ)*(1/(p:ℝ))=(s:ℝ)/(p:ℝ) := by ring
  rw [hm] at hs
  have hd0 : 0 < (1-(1:ℝ)/p)^s := pow_pos (by linarith) _
  have hdp : (1/2:ℝ)^s ≤ (1-1/(p:ℝ))^s :=
    pow_le_pow_left₀ (by norm_num) (by linarith) s
  have hnum : (1-(s:ℝ)/(p:ℝ))/(1-1/(p:ℝ))^s ≤ 1 := by
    apply (div_le_one hd0).mpr
    nlinarith [hs.1]
  rw [abs_of_nonpos (by linarith : (1-(s:ℝ)/(p:ℝ))/(1-1/(p:ℝ))^s-1≤0)]
  calc
    _ = ((1-1/(p:ℝ))^s - (1-(s:ℝ)/(p:ℝ))) / (1-1/(p:ℝ))^s := by simp only [sub_div, div_self hd0.ne']; ring
    _ ≤ ((s:ℝ)^2 * (1/(p:ℝ))^2) / (1-1/(p:ℝ))^s := by
      apply div_le_div_of_nonneg_right _ hd0.le
      exact hs.2
    _ ≤ ((s:ℝ)^2 * (1/(p:ℝ))^2) / (1/2:ℝ)^s :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hdp
    _ = _ := by simp only [div_pow, one_pow]; field_simp
theorem qht (H : Finset ℤ) {p : ℕ}
    (hp : 2 * H.sup 𝕦          < p) : qax H p = H.card := by
  apply 𝔾
  intro a ha b hb hab
  have hd : (p:ℤ) ∣ a-b := 𝕏
    (𝔓.mp hab)
  have hdN : p ∣ (a-b).natAbs := by
    simpa only [𝔄] using 𝕖.mpr hd
  have hlt : (a-b).natAbs < p := by
    have h1 := 𝔧 (f:=𝕦) ha
    have h2 := 𝔧 (f:=𝕦) hb
    have h3 := Č a b
    omega
  exact sub_eq_zero.mp (ă.mp (𝖆 hdN hlt))
theorem qih (H : Finset ℤ) {p : ℕ} (hp : 2 ≤ p)
    (hlarge : 2 * H.sup 𝕦 < p) :
    |qR H p - 1| ≤ ((H.card:ℝ)^2 * (2:ℝ)^H.card) / (p:ℝ)^2 := by
  simpa only [qR, qht H hlarge] using
    qhI H.card hp
theorem qhQ (H : Finset ℤ) :
    Summable (fun p : ℕ => if p.Prime then qR H p - 1 else 0) := by
  have hh : Summable (fun p : ℕ => ((H.card:ℝ)^2 * (2:ℝ)^H.card) / (p:ℝ)^2) := by
    simpa only [mul_one_div] using
      ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1<2)).mul_left
        ((H.card:ℝ)^2 * (2:ℝ)^H.card))
  apply hh.of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop (max 2 (2*H.sup 𝕦+1))] with p hp
  split_ifs with hprime
  · rw [𝒬]
    exact qih H (by omega) (by omega)
  · simp only [norm_zero]
    positivity
theorem qii (H : Finset ℤ) :
    Multipliable (fun p : 𝒠 => qR H p) := by
  apply (𝒠.multipliable_iff_multipliable_ite (qR H)).mpr
  have hh := Real.multipliable_one_add_of_summable (qhQ H)
  apply hh.congr
  intro p
  split_ifs <;> ring
def qaz (H : Finset ℤ) : ℕ :=
  ∏ a ∈ H, ∏ b ∈ H.erase a, (a-b).natAbs
theorem qgu (H : Finset ℤ) : 0 < qaz H := by
  classical
  apply 𝔔
  intro a _
  apply 𝔔
  intro b hb
  have hba : b ≠ a := (𝓵.mp hb).1
  exact Int.natAbs_pos.mpr (sub_ne_zero.mpr hba.symm)
theorem qeh {H : Finset ℤ} {p : ℕ}
    {a b : ℤ} (ha : a ∈ H) (hb : b ∈ H) (hab : a ≠ b)
    (hmod : a % (p:ℤ) = b % (p:ℤ)) : p ∣ qaz H := by
  have hd : (p:ℤ) ∣ a-b := 𝕏
    (𝔓.mp hmod)
  have hdN : p ∣ (a-b).natAbs := by
    simpa only [𝔄] using 𝕖.mpr hd
  exact hdN.trans ((𝔣 (fun b => (a-b).natAbs)
    (𝓵.mpr ⟨hab.symm, hb⟩)).trans
    (𝔣 (fun a => ∏ b ∈ H.erase a, (a-b).natAbs) ha))
theorem qgG (H : Finset ℤ) {p : ℕ}
    (hp : ¬p ∣ qaz H) : qax H p = H.card := by
  apply 𝔾
  intro a ha b hb hab
  by_contra hne
  exact hp (qeh ha hb hne hab)
theorem qlr (H : Finset ℤ) {M : ℕ}
    (hM : ∀ a ∈ H, ∀ b ∈ H, (a-b).natAbs ≤ M) :
    qaz H ≤ M^(H.card*(H.card-1)) := by
  classical
  calc
    _ ≤ ∏ a ∈ H, M^(H.card-1) := by
      apply 𝓉 (fun _ _ => 𝕺 _)
      intro a ha
      calc
        _ ≤ ∏ _b ∈ H.erase a, M := 𝓉 (fun _ _ => 𝕺 _) fun b hb =>
          hM a ha b (𝓵.mp hb).2
        _ = _ := by simp [Finset.card_erase_of_mem ha]
    _ = _ := by simp [← pow_mul, 𝔑]
theorem qek {x : ℝ} (hx : 1/2 ≤ x) :
    |𝒜 x| ≤ 2*|x-1| := by
  have hx0 : 0<x := by linarith
  by_cases hx1 : 1 ≤ x
  · rw [abs_of_nonneg (𝒪 hx1), abs_of_nonneg (by linarith)]
    linarith [𝕂 hx0]
  · have hx1' : x ≤ 1 := le_of_not_ge hx1
    rw [abs_of_nonpos (Real.log_nonpos hx0.le hx1'), abs_of_nonpos (by linarith)]
    have hh := 𝕂 (inv_pos.mpr hx0)
    rw [Ħ] at hh
    have hi : x⁻¹-1 ≤ 2*(1-x) := by
      have hh : (1:ℝ) / x ≤ 2*(1-x)+1 := (div_le_iff₀ hx0).mpr (by nlinarith)
      simpa only [one_div] using (sub_le_iff_le_add).mpr hh
    linarith
theorem qij {u : ℝ} (hu0 : 0≤u) (hu1 : u≤1/2) :
    |𝒜 (1-u)| ≤ 2*u := by
  have hh := qek (x:=1-u) (by linarith)
  simpa only [sub_sub_cancel_left, abs_neg, abs_of_nonneg hu0] using hh
theorem qgv (H : Finset ℤ) {p : ℕ} (hp : 2 ≤ p)
    (hps : 2 * H.card ≤ p) : 1/2 ≤ qR H p := by
  have hp0 : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have hs : (2:ℝ)*H.card ≤ p := by exact_mod_cast hps
  have hn : (qax H p:ℝ) ≤ H.card := by exact_mod_cast qgV H p
  have hpR : (2:ℝ)≤p := by exact_mod_cast hp
  have hd0 : 0 ≤ 1-(1:ℝ)/p := by
    have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hpR
    linarith
  have hd1 : 1-(1:ℝ)/p ≤ 1 := sub_le_self _ (by positivity)
  have hpow : (1-(1:ℝ)/p)^H.card ≤ 1 := pow_le_one₀ hd0 hd1
  have hn0 : 1/2 ≤ 1-(qax H p:ℝ)/p := by
    have hh : (qax H p:ℝ)/p ≤ 1/2 := (div_le_iff₀ hp0).mpr (by linarith)
    linarith
  unfold qR
  have hdpos : 0 < 1-(1:ℝ)/p := by
    have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hpR
    linarith
  exact hn0.trans (le_div_self (by linarith) (pow_pos hdpos _) hpow)
theorem qjd (H : Finset ℤ) {p : ℕ} (hp : 2 ≤ p)
    (hps : 2*H.card ≤ p) (hdiv : ¬p ∣ qaz H) :
    |𝒜 (qR H p)| ≤
      2*((H.card:ℝ)^2*(2:ℝ)^H.card)/(p:ℝ)^2 := by
  have h1 := qek (qgv H hp hps)
  have h2 : |qR H p-1| ≤ ((H.card:ℝ)^2*(2:ℝ)^H.card)/(p:ℝ)^2 := by
    simpa only [qR, qgG H hdiv] using
      qhI H.card hp
  calc
    _ ≤ 2*|qR H p-1| := h1
    _ ≤ 2*(((H.card:ℝ)^2*(2:ℝ)^H.card)/(p:ℝ)^2) := by gcongr
    _ = _ := by ring
theorem qj8 (H : Finset ℤ) {p : ℕ} (hp : 2 ≤ p)
    (hps : 2*H.card ≤ p) :
    |𝒜 (qR H p)| ≤ 4*(H.card:ℝ)/(p:ℝ) := by
  have hp0 : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have hpR : (2:ℝ)≤p := by exact_mod_cast hp
  have hs : (2:ℝ)*H.card ≤ p := by exact_mod_cast hps
  have hn : (qax H p:ℝ) ≤ H.card := by exact_mod_cast qgV H p
  have hn0 : 0 ≤ (qax H p:ℝ)/p := by positivity
  have hn1 : (qax H p:ℝ)/p ≤ 1/2 := (div_le_iff₀ hp0).mpr (by linarith)
  have hq1 : (1:ℝ)/p ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hpR
  have hlog1 := qij hn0 hn1
  have hlog2 := qij (by positivity : 0≤(1:ℝ)/p) hq1
  rw [qR, Real.log_div (by linarith : (1-(qax H p:ℝ)/p) ≠ 0)
    (pow_ne_zero _ (by linarith : (1-(1:ℝ)/p) ≠ 0)), 𝖉]
  calc
    _ ≤ |𝒜 (1-(qax H p:ℝ)/p)| +
          |(H.card:ℝ)*𝒜 (1-(1:ℝ)/p)| := abs_sub _ _
    _ = |𝒜 (1-(qax H p:ℝ)/p)| +
          (H.card:ℝ)*|𝒜 (1-(1:ℝ)/p)| := by rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ H.card from 𝒵 _)]
    _ ≤ 2*((qax H p:ℝ)/p) + (H.card:ℝ)*(2*((1:ℝ)/p)) := by gcongr
    _ ≤ _ := by
      have hh := div_le_div_of_nonneg_right hn hp0.le
      calc
        _ ≤ 2*((H.card:ℝ)/p) + (H.card:ℝ)*(2*((1:ℝ)/p)) := by gcongr
        _ = _ := by ring
theorem qgW {S : Finset ℕ} {y : ℕ} (hy : 0 < y)
    (hS : ∀ n ∈ S, y < n) : (∑ n ∈ S, (1:ℝ)/(n:ℝ)^2) ≤ 1/(y:ℝ) := by
  classical
  by_cases hempty : S = ∅
  · subst S
    simp
  let N := S.sup id
  have hsub : S ⊆ 𝕍 y (N+1) := by
    intro n hn
    exact 𝔀.mpr ⟨(hS n hn).le, Nat.lt_succ_iff.mpr (𝔧 (f:=id) hn)⟩
  have hN : y ≤ N+1 := by
    obtain ⟨n, hn⟩ := 𝕸.mpr hempty
    exact (𝔀.mp (hsub hn)).1.trans (𝔀.mp (hsub hn)).2.le
  have htel : (∑ n ∈ 𝕍 y (N+1), ((1:ℝ)/(n:ℝ)-1/((n:ℝ)+1))) =
      1/(y:ℝ)-1/(N+1:ℕ) := by
    rw [Finset.sum_Ico_eq_sub _ hN]
    have hh (k : ℕ) : (∑ n ∈ 𝓳 k, ((1:ℝ)/(n:ℝ)-1/((n:ℝ)+1))) =
        (1:ℝ)/(0:ℕ)-1/(k:ℝ) := by
      simpa only [𝓣, 𝓯] using
        Finset.sum_range_sub' (fun n : ℕ => (1:ℝ)/(n:ℝ)) k
    rw [hh, hh]
    ring
  have hstep (n : ℕ) (hn : y < n) :
      (1:ℝ)/(n:ℝ)^2 ≤ (1:ℝ)/((n:ℝ)-1)-1/(n:ℝ) := by
    have hn1 : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
    have hid : (1:ℝ)/((n:ℝ)-1)-1/(n:ℝ) = 1/((n:ℝ)*((n:ℝ)-1)) := by
      field_simp [show (n:ℝ) ≠ 0 by linarith, show (n:ℝ)-1 ≠ 0 by linarith]
      ring
    rw [hid]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith

  let T := S.image (fun n => n-1)
  have hi : Ĳ (fun n : ℕ => n-1) ↑S := by
    intro n hn m hm he
    have := hS n hn
    have := hS m hm
    change n-1=m-1 at he
    omega
  have he : (∑ n ∈ S, ((1:ℝ)/((n:ℝ)-1)-1/(n:ℝ))) =
      ∑ n ∈ T, ((1:ℝ)/(n:ℝ)-1/((n:ℝ)+1)) := by
    rw [𝕉 hi]
    apply 𝒡 rfl
    intro n hn
    rw [𝕳 (by have := hS n hn; omega), 𝓯]
    congr 2
    ring
  calc
    _ ≤ ∑ n ∈ S, ((1:ℝ)/((n:ℝ)-1)-1/(n:ℝ)) := 𝒨 fun n hn => hstep n (hS n hn)
    _ = _ := he
    _ ≤ ∑ n ∈ 𝕍 y (N+1), ((1:ℝ)/(n:ℝ)-1/((n:ℝ)+1)) := by
      apply 𝒼
      · intro m hm
        obtain ⟨n, hn, rfl⟩ := 𝒯.mp hm
        have := hS n hn
        have hsup : n ≤ N := 𝔧 (f:=id) hn
        simp only [𝔀]
        change y ≤ n-1 ∧ n-1<N+1
        omega
      · intro n hn _
        have hn0 : (0:ℝ)<n := by exact_mod_cast (hy.trans_le (𝔀.mp hn).1)
        exact sub_nonneg.mpr (one_div_le_one_div_of_le hn0 (by linarith))
    _ = 1/(y:ℝ)-1/(N+1:ℕ) := htel
    _ ≤ _ := sub_le_self _ (by positivity)
theorem qgH {D y : ℕ} (hD : 0 < D) (hy : 1 < y)
    (S : Finset ℕ) (hS : ∀ p ∈ S, 𝒳 p ∧ y < p ∧ p ∣ D) :
    (∑ p ∈ S, (1:ℝ)/(p:ℝ)) ≤ 𝒜 D / ((y:ℝ)*𝒜 y) := by
  have hy0 : (0:ℝ)<y := by exact_mod_cast (show 0<y by omega)
  have hy1 : (1:ℝ)<y := by exact_mod_cast hy
  have hlogy : 0 < 𝒜        (y:ℝ) := 𝔍            hy1
  have hsub : S ⊆ D.primeFactors := fun p hp =>
    𝓧.mpr ⟨(hS p hp).1, (hS p hp).2.2, hD.ne'⟩
  have hprod : (∏ p ∈ S, p) ≤ D := 𝕌 hD
    ((Finset.prod_dvd_prod_of_subset S D.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd D))
  have hprodpos : (0:ℝ) < ∏ p ∈ S, (p:ℝ) := 𝔔 fun p hp => by
    exact_mod_cast (hS p hp).1.pos
  have hlogs : (∑ p ∈ S, 𝒜 (p:ℝ)) ≤ 𝒜 D := by
    rw [← ğ (s:=S) (f:=fun p : ℕ => (p:ℝ))
      (fun p hp => (ne_of_gt (by exact_mod_cast (hS p hp).1.pos : (0:ℝ)<p)))]
    exact 𝓔 hprodpos (by
      simpa only [𝔘] using (show ((∏ p ∈ S, p : ℕ):ℝ) ≤ (D:ℝ) by exact_mod_cast hprod))
  calc
    _ ≤ ∑ p ∈ S, 𝒜 (p:ℝ) / ((y:ℝ)*𝒜 y) := by
      apply 𝒨
      intro p hp
      have hpy : (y:ℝ)≤p := by exact_mod_cast (hS p hp).2.1.le
      have hlogp := 𝓔 hy0 hpy
      calc
        _ ≤ 1/(y:ℝ) := one_div_le_one_div_of_le hy0 hpy
        _ = 𝒜 (y:ℝ)/((y:ℝ)*𝒜 y) := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_right hlogp (by positivity)
    _ = (∑ p ∈ S, 𝒜 (p:ℝ))/((y:ℝ)*𝒜 y) := (𝓊 _ _ _).symm
    _ ≤ _ := div_le_div_of_nonneg_right hlogs (by positivity)
noncomputable def qbe (H : Finset ℤ) (y : ℕ) : ℝ :=
  2*((H.card:ℝ)^2*(2:ℝ)^H.card)/(y:ℝ) +
    4*(H.card:ℝ)*𝒜 (qaz H)/((y:ℝ)*𝒜 y)
theorem qik (H : Finset ℤ) {y : ℕ} (hy : 1<y)
    (hys : 2*H.card ≤ y) (S : Finset ℕ)
    (hS : ∀ p ∈ S, 𝒳 p ∧ y < p) :
    (∑ p ∈ S, |𝒜 (qR H p)|) ≤ qbe H y := by
  classical
  let K : ℝ := 2*((H.card:ℝ)^2*(2:ℝ)^H.card)
  have hK : 0≤K := by dsimp [K]; positivity
  have hsum : (∑ p ∈ S, |𝒜        (qR H p)|) ≤
      (∑ p ∈ S, K*(1/(p:ℝ)^2)) +
      ∑ p ∈ S.filter (fun p => p ∣ qaz H), 4*(H.card:ℝ)*(1/(p:ℝ)) := by
    rw [𝒹, ← 𝒺]
    apply 𝒨
    intro p hp
    by_cases hd : p ∣ qaz H
    · simp only [hd, ite_true]
      have hh := qj8 H (hS p hp).1.two_le (hys.trans (hS p hp).2.le)
      calc
        _ ≤ 4*(H.card:ℝ)/(p:ℝ) := hh
        _ ≤ K*(1/(p:ℝ)^2) + 4*(H.card:ℝ)*(1/(p:ℝ)) := by
          have h0 : 0≤K*(1/(p:ℝ)^2) := by positivity
          simpa only [mul_one_div] using
            (le_add_of_nonneg_left h0 : 4*(H.card:ℝ)*(1/(p:ℝ)) ≤
              K*(1/(p:ℝ)^2) + 4*(H.card:ℝ)*(1/(p:ℝ)))
    · simp only [hd, ite_false, add_zero]
      simpa only [K, mul_one_div] using
        qjd H (hS p hp).1.two_le (hys.trans (hS p hp).2.le) hd
  have hinv := qgW (show 0<y by omega) (fun p hp => (hS p hp).2)
  have hdiv := qgH (qgu H) hy
    (S.filter (fun p => p ∣ qaz H)) (by
      intro p hp
      obtain ⟨hpS, hd⟩ := 𝒞.mp hp
      exact ⟨(hS p hpS).1, (hS p hpS).2, hd⟩)
  calc
    _ ≤ _ := hsum
    _ = K*(∑ p ∈ S, 1/(p:ℝ)^2) +
        4*(H.card:ℝ)*(∑ p ∈ S.filter (fun p => p ∣ qaz H), 1/(p:ℝ)) := by
      rw [𝒦, 𝒦]
    _ ≤ K*(1/(y:ℝ)) + 4*(H.card:ℝ)*(𝒜 (qaz H)/((y:ℝ)*𝒜 y)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hinv hK)
        (mul_le_mul_of_nonneg_left hdiv (by positivity))
    _ = _ := by unfold qbe K; ring
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable def qaf (H : Finset ℤ) (y p : ℕ) : ℝ :=
  if p.Prime ∧ y<p then qR H p else 1
noncomputable def qcC (H : Finset ℤ) (y : ℕ) : ℝ :=
  ∏' p : ℕ, qaf H y p
theorem qfU (H : Finset ℤ) {y : ℕ} (hys : 2*H.card ≤ y) (p : ℕ) :
    0 < qaf H y p := by
  unfold qaf
  split_ifs with h
  · have hh := qgv H h.1.two_le (hys.trans h.2.le)
    linarith
  · norm_num
theorem qdm (H : Finset ℤ) {y : ℕ} (hy : 1<y)
    (hys : 2*H.card ≤ y) :
    Summable (fun p : ℕ => 𝒜 (qaf H y p)) ∧
    |∑' p : ℕ, 𝒜 (qaf H y p)| ≤ qbe H y := by
  have hfin (S : Finset ℕ) :
      (∑ p ∈ S, |𝒜 (qaf H y p)|) ≤ qbe H y := by
    have hh := qik H hy hys (S.filter (fun p => p.Prime ∧ y<p))
      (fun p hp => (𝒞.mp hp).2)
    simpa only [𝒹, qaf, apply_ite 𝒜,
      Real.log_one, apply_ite abs, abs_zero] using hh
  have hs := summable_of_sum_le (fun p => abs_nonneg (𝒜 (qaf H y p))) hfin
  refine ⟨summable_abs_iff.mp hs, ?_⟩
  calc
    _ ≤ ∑' p : ℕ, |𝒜 (qaf H y p)| := by
      simpa only [𝒬] using norm_tsum_le_tsum_norm (f:=fun p : ℕ => 𝒜 (qaf H y p)) (by
        simpa only [𝒬] using hs)
    _ ≤ _ := hs.tsum_le_of_sum_le hfin
theorem qgX (H : Finset ℤ) {y : ℕ} (hy : 1<y)
    (hys : 2*H.card ≤ y) :
    0 < qcC H y ∧ |𝒜 (qcC H y)| ≤ qbe H y := by
  have hs := qdm H hy hys
  have he : qcC H y = 𝒤 (∑' p : ℕ, 𝒜 (qaf H y p)) :=
    (Real.rexp_tsum_eq_tprod (qfU H hys) hs.1).symm
  rw [he, 𝖊]
  exact ⟨𝓑 _, hs.2⟩
theorem ql9 (H : Finset ℤ) {y : ℕ} (hy : 1<y)
    (hys : 2*H.card ≤ y) (hsmall : qbe H y ≤ 1) :
    |qcC H y - 1| ≤ 2*qbe H y := by
  obtain ⟨hpos, hlog⟩ := qgX H hy hys
  have he := Real.abs_exp_sub_one_le (hlog.trans hsmall)
  rw [𝔴 hpos] at he
  exact he.trans (mul_le_mul_of_nonneg_left hlog (by norm_num))
theorem qeO (H : Finset ℤ) {y : ℕ} (hy : 1<y)
    (hys : 2*H.card ≤ y) :
    qay H = qdz H y * qcC H y := by
  classical
  let head : ℕ → ℝ := fun p => if p ∈ 𝓢 y then qR H p else 1
  have hh : HasProd head (qdz H y) := by
    have hh : HasProd head (∏ p ∈ 𝓢 y, head p) :=
      hasProd_prod_of_ne_finset_one (s:=𝓢 y) (f:=head)
      (fun p hp => if_neg hp)
    simpa only [head, qdz, Finset.prod_ite_mem, Finset.inter_self] using hh
  have ht := Real.hasProd_of_hasSum_log (qfU H hys)
    (qdm H hy hys).1.hasSum
  have hp : (fun p => head p * qaf H y p) =
      (fun p : ℕ => if p.Prime then qR H p else 1) := by
    funext p
    simp only [head, qaf, 𝓹]
    split_ifs <;> first | omega | simp_all
  have htt : HasProd (qaf H y) (qcC H y) := by
    simpa only [qcC, ← ht.tprod_eq] using ht
  have hfull := hh.mul htt
  rw [hp] at hfull
  simpa only [qay, 𝒠.tprod_eq_tprod_ite] using hfull.tprod_eq
noncomputable def qbm {s q : ℕ} [NeZero q] (a : Fin s → ZMod q) : ℝ :=
  ∑ x : ZMod q, ∏ i : Fin s, if IsUnit (x-a i) then (1:ℝ) else 0
noncomputable def qO {s q : ℕ} [NeZero q] (a : Fin s → ZMod q) : ℝ :=
  ((q:ℝ)/q.totient)^s * qbm a / q
theorem qma (q : ℕ) [NeZero q] :
    (∑ x : ZMod q, if IsUnit x then (1:ℝ) else 0) = (q.totient:ℝ) := by
  classical
  have he : (𝒝.filter fun x : ZMod q => IsUnit x) =
      𝒝.image (fun x : (ZMod q)ˣ => (x:ZMod q)) := by
    ext x
    simp only [𝒞, 𝒥, true_and, 𝒯]
    change IsUnit x ↔ ∃ u : (ZMod q)ˣ, (u:ZMod q) = x
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u, hu⟩
    · rintro ⟨u, rfl⟩
      exact u.isUnit
  simp only [← 𝒹, 𝓂, nsmul_eq_mul, mul_one, he]
  rw [𝓙 _ Units.val_injective, 𝓁,
    ZMod.card_units_eq_totient]
theorem qiJ {q : ℕ} [NeZero q] (x : ZMod q) :
    (∑ a : ZMod q, if IsUnit (x-a) then (1:ℝ) else 0) = (q.totient:ℝ) := by
  classical
  have hh := (Equiv.subLeft x).sum_comp (fun a : ZMod q => if IsUnit a then (1:ℝ) else 0)
  exact hh.trans (qma q)
theorem qmJ (s q : ℕ) [NeZero q] :
    (∑ a : Fin s → ZMod q, qbm a) = (q:ℝ)*(q.totient:ℝ)^s := by
  classical
  unfold qbm
  rw [𝓏]
  have hf (x : ZMod q) :
      (∑ a : Fin s → ZMod q, ∏ i : Fin s, if IsUnit (x-a i) then (1:ℝ) else 0) =
      (q.totient:ℝ)^s := by
    calc
      _ = ∏ _i : Fin s, ∑ b : ZMod q, if IsUnit (x-b) then (1:ℝ) else 0 :=
        (𝕫 (fun (_i : Fin s) (b : ZMod q) =>
          if IsUnit (x-b) then (1:ℝ) else 0)).symm
      _ = _ := by simp only [qiJ, 𝔟, 𝓁, 𝓅]
  simp_rw [hf]
  simp
theorem qje (s q : ℕ) [NeZero q] :
    (∑ a : Fin s → ZMod q, qO a) = (q:ℝ)^s := by
  classical
  have hq : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have ht : (q.totient:ℝ) ≠ 0 := by
    exact_mod_cast (𝕿.mpr (NeZero.pos q)).ne'
  unfold qO
  rw [← 𝓊, ← 𝒦, qmJ]
  rw [div_pow]
  field_simp
theorem qmK {s m n : ℕ} [NeZero m] [NeZero n]
    (hcop : m.Coprime n) (a : Fin s → ZMod (m*n)) :
    qbm a =
      qbm (fun i => (𝔊 hcop (a i)).1) *
      qbm (fun i => (𝔊 hcop (a i)).2) := by
  classical
  let e := 𝔊 hcop
  have hu (y : ZMod (m*n)) : IsUnit y ↔ IsUnit (e y) := by
    constructor
    · intro hy
      exact hy.map e.toMonoidHom
    · intro hy
      have hh := hy.map e.symm.toMonoidHom
      change IsUnit (e.symm (e y)) at hh
      simpa only [e.symm_apply_apply] using hh
  have hi (x : ZMod (m*n)) (i : Fin s) :
      (if IsUnit (x-a i) then (1:ℝ) else 0) =
      (if IsUnit ((e x).1-(e (a i)).1) then (1:ℝ) else 0) *
      (if IsUnit ((e x).2-(e (a i)).2) then (1:ℝ) else 0) := by
    simp only [hu, e.map_sub, Prod.isUnit_iff, Prod.fst_sub, Prod.snd_sub]
    split_ifs <;> first | omega | simp_all
  unfold qbm
  simp_rw [hi, 𝓒]
  have he := e.toEquiv.sum_comp (fun x : ZMod m × ZMod n =>
      (∏ i : Fin s, if IsUnit (x.1-(e (a i)).1) then (1:ℝ) else 0) *
      (∏ i : Fin s, if IsUnit (x.2-(e (a i)).2) then (1:ℝ) else 0))
  change _ = _ at he
  calc
    _ = ∑ x : ZMod m × ZMod n,
      (∏ i : Fin s, if IsUnit (x.1-(e (a i)).1) then (1:ℝ) else 0) *
      (∏ i : Fin s, if IsUnit (x.2-(e (a i)).2) then (1:ℝ) else 0) := he
    _ = _ := by
      rw [𝓪]
      exact (Ŀ
        (fun x : ZMod m => ∏ i : Fin s, if IsUnit (x-(e (a i)).1) then (1:ℝ) else 0)
        (fun x : ZMod n => ∏ i : Fin s, if IsUnit (x-(e (a i)).2) then (1:ℝ) else 0)).symm
theorem qjf {s m n : ℕ} [NeZero m] [NeZero n]
    (hcop : m.Coprime n) (a : Fin s → ZMod (m*n)) :
    qO a =
      qO (fun i => (𝔊 hcop (a i)).1) *
      qO (fun i => (𝔊 hcop (a i)).2) := by
  rw [qO, qmK hcop, Nat.totient_mul hcop]
  simp only [qO, 𝔃, mul_div_mul_comm, mul_pow]
  ring
theorem qmo (s : ℕ) (P : Fin s → Prop) [DecidablePred P] :
    (∏ i : Fin s, if P i then (1:ℝ) else 0) = if ∀ i, P i then 1 else 0 := by
  classical
  by_cases h : ∀ i, P i
  · simp [h]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (𝒥 i) (if_neg hi)
theorem qmp {s p : ℕ} [NeZero p] (hp : 𝒳 p) (a : Fin s → ZMod p) :
    qbm a = (p:ℝ) - (𝒝.image a).card := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have he : (𝒝.filter fun x : ZMod p => ∀ i, x ≠ a i) = 𝒝 \ 𝒝.image a := by
    ext x
    simp [eq_comm]
  unfold qbm
  simp_rw [isUnit_iff_ne_zero, sub_ne_zero, qmo]
  simp only [← 𝒹, 𝓂, nsmul_eq_mul, mul_one, he]
  rw [Finset.card_sdiff_of_subset (𝔷 _), 𝕳]
  · simp [ZMod.card]
  · exact 𝓿 (𝔷 _)
theorem qil {s p : ℕ} [NeZero p] (hp : 𝒳 p) (a : Fin s → ZMod p) :
    qO a =
      (1 - ((𝒝.image a).card:ℝ)/(p:ℝ)) / (1-1/(p:ℝ))^s := by
  classical
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p:ℝ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  rw [qO, qmp hp, Nat.totient_prime hp]
  rw [𝕳 hp.one_le, 𝓯]
  have hd : (1:ℝ)-1/p = ((p:ℝ)-1)/p := by field_simp
  rw [hd]
  simp only [div_pow]
  field_simp
noncomputable def qao {s : ℕ} (a : Fin s → ℤ) (q : ℕ) : ℝ :=
  if h : q=0 then 0 else
    let _ : NeZero q := ⟨h⟩
    qO (fun i => (a i : ZMod q))
theorem qcq {s q : ℕ} [NeZero q] (a : Fin s → ℤ) :
    qao a q = qO (fun i => (a i : ZMod q)) := by
  simp only [qao, dif_neg (NeZero.ne q)]
theorem qmL {s m n : ℕ} [NeZero m] [NeZero n]
    (hcop : m.Coprime n) (a : Fin s → ℤ) :
    qao a (m*n) = qao a m * qao a n := by
  simp only [qcq]
  rw [qjf hcop]
  simp only [map_intCast, Prod.fst_intCast, Prod.snd_intCast]
theorem qmM {s : ℕ} (a : Fin s → ℤ) : qao a 1 = 1 := by
  classical
  have hu (x : ZMod 1) : IsUnit x := by
    convert isUnit_one (M:=ZMod 1) using 1
    exact Subsingleton.elim _ _
  simp only [qcq, qO, qbm, hu, ite_true]
  simp
theorem qlU {s : ℕ} (a : Fin s → ℤ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, 𝒳 p) :
    qao a (∏ p ∈ P, p) = ∏ p ∈ P, qao a p := by
  classical
  induction P using 𝓾 with
  | empty => simp [qmM]
  | @insert p P hp ih =>
    have hpP := hP p (𝓘 p P)
    have hP' (q) (hq : q ∈ P) := hP q (𝓐 hq)
    let hp0 : NeZero p := ⟨hpP.ne_zero⟩
    let hprod0 : NeZero (∏ q ∈ P, q) := ⟨𝖂.mpr
      (fun q hq => (hP' q hq).ne_zero)⟩
    have hc : p.Coprime (∏ q ∈ P, q) := 𝓦.prod_right fun q hq => by
      apply hpP.coprime_iff_not_dvd.mpr
      intro hd
      have he := ((hP' q hq).dvd_iff_eq hpP.ne_one).mp hd
      exact hp (he.symm ▸ hq)
    simp only [𝔸 hp]
    rw [qmL hc, ih hP']
theorem qim {s q : ℕ} [NeZero q] (a : Fin s → ZMod q) :
    0 ≤ qbm a := by
  unfold qbm
  positivity
theorem qmQ {s q : ℕ} [NeZero q] (a : Fin s → ZMod q) :
    qbm a ≤ (q:ℝ) := by
  classical
  calc
    _ ≤ ∑ _x : ZMod q, (1:ℝ) := by
      unfold qbm
      apply 𝒨
      intro x _
      exact 𝖙 (fun _ _ => by positivity) (fun _ _ => by split_ifs <;> norm_num)
    _ = _ := by simp
theorem qcr {s q : ℕ} [NeZero q] (a : Fin s → ZMod q) :
    0 ≤ qO a :=
  div_nonneg (mul_nonneg (by positivity) (qim a)) (𝒵 _)
theorem qjD {s q : ℕ} [NeZero q] (a : Fin s → ZMod q) :
    qO a ≤ (q:ℝ)^s := by
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have ht : (1:ℝ) ≤ q.totient := by exact_mod_cast 𝕿.mpr               (NeZero.pos q)
  have hdiv : (q:ℝ)/q.totient ≤ q := (div_le_self hq.le ht)
  unfold qO
  calc
    _ ≤ (q:ℝ)^s * q / q := div_le_div_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (by positivity) hdiv s) (qmQ a)
        (qim a) (by positivity)) hq.le
    _ = _ := mul_div_cancel_right₀ _ hq.ne'
theorem qjg (H : Finset ℤ) {q : ℕ} [NeZero q] :
    qax H q = (H.image fun a : ℤ => (a : ZMod q)).card := by
  classical
  have he : (H.image fun a => a % (q:ℤ)).image (fun a : ℤ => (a : ZMod q)) =
      H.image (fun a : ℤ => (a : ZMod q)) := by
    rw [𝔺]
    congr 1
    funext a
    exact ZMod.intCast_mod a q
  rw [← he]
  symm
  apply 𝔾
  intro a ha b hb heq
  obtain ⟨a', _, rfl⟩ := 𝒯.mp ha
  obtain ⟨b', _, rfl⟩ := 𝒯.mp hb
  have hh := (ZMod.intCast_eq_intCast_iff _ _ q).mp heq
  change (a' % (q:ℤ)) % (q:ℤ) = (b' % (q:ℤ)) % (q:ℤ) at hh
  simpa only [Int.emod_emod] using hh
theorem qls {s p : ℕ} (hp : 𝒳 p) (a : Fin s → ℤ)
    (ha : 𝒢 a) :
    qao a p = qR (𝒝.image a) p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  rw [qcq, qil hp, qR,
    qjg, 𝔺, 𝓙 _ ha, 𝓁, 𝓅]
  rfl
theorem qjE {s y : ℕ} (a : Fin s → ℤ) (ha : 𝒢 a) :
    qao a (∏ p ∈ 𝓢 y, p) = qdz (𝒝.image a) y := by
  rw [qlU a _ (fun p hp => (𝓹.mp hp).2)]
  exact 𝓄 rfl fun p hp => qls (𝓹.mp hp).2 a ha
def qe0 (h q c : ℕ) : Finset ℕ := (𝓳 h).filter fun n => n%q=c
theorem qjF (h : ℕ) {q c : ℕ} (hq : 0<q) (hc : c<q) :
    h/q ≤ (qe0 h q c).card ∧ (qe0 h q c).card ≤ h/q+1 := by
  have hlo : (𝓳 (h/q)).card ≤ (qe0 h q c).card := by
    apply 𝓱 (fun k => q*k+c)
    · intro k hk
      have hh := 𝔕 q (Nat.succ_le_of_lt (𝓗.mp hk))
      have hh' : q*k+q ≤ q*(h/q) := by simpa only [Nat.mul_succ] using hh
      refine 𝒞.mpr ⟨𝓗.mpr (by
        change q*k+c<h
        have hd : q*(h/q) ≤ h := by simpa only [𝔑] using 𝖟 h q
        omega), ?_⟩
      simp only [𝕽, Nat.mul_mod_right, zero_add, 𝓸 hc]
    · intro k _ l _ heq
      exact 𝖄 hq (𝖜 heq)
  have hup : (qe0 h q c).card ≤ (𝓳 (h/q+1)).card := by
    apply 𝓱 (fun n => n/q)
    · intro n hn
      have hh : n/q ≤ h/q := 𝔮 (𝓗.mp (𝒞.mp hn).1).le
      exact 𝓗.mpr (by dsimp only; omega)
    · intro n hn m hm heq
      have hnmod := (𝒞.mp hn).2
      have hmmod := (𝒞.mp hm).2
      have hnform := 𝓲 n q
      have hmform := 𝓲 m q
      change n/q=m/q at heq
      rw [heq, hnmod] at hnform
      rw [hmmod] at hmform
      omega
  simpa only [Finset.card_range] using And.intro hlo hup
noncomputable def qew (a : ℤ) (h q : ℕ) [NeZero q] (r : ZMod q) : Finset (Fin h) :=
  𝒝.filter fun n => (a:ZMod q)+(n:ℕ)=r
theorem qfr (a : ℤ) (h q : ℕ) [NeZero q] (r : ZMod q) :
    h/q ≤ (qew a h q r).card ∧ (qew a h q r).card ≤ h/q+1 := by
  classical
  have hpred (n : ℕ) : (a:ZMod q)+(n:ZMod q)=r ↔ n%q=(r-(a:ZMod q)).val := by
    rw [← eq_sub_iff_add_eq']
    constructor
    · intro he
      simpa only [Ć] using congrArg ZMod.val he
    · intro he
      apply ZMod.val_injective q
      simpa only [Ć] using he
  have hc : (qew a h q r).card = (qe0 h q (r-(a:ZMod q)).val).card := by
    apply Finset.card_bij (fun (n : Fin h) _ => (n:ℕ))
    · intro n hn
      refine 𝒞.mpr ⟨𝓗.mpr n.isLt, ?_⟩
      exact (hpred n).mp (𝒞.mp hn).2
    · intro n _ m _ he
      exact Fin.ext he
    · intro n hn
      obtain ⟨hn, hmod⟩ := 𝒞.mp hn
      refine ⟨⟨n, 𝓗.mp hn⟩, ?_, rfl⟩
      exact 𝒞.mpr ⟨𝒥 _, (hpred n).mpr hmod⟩
  rw [hc]
  exact qjF h (NeZero.pos q) (ZMod.val_lt _)
noncomputable def qa5 {s h q : ℕ} (a : Fin s → ℤ) (n : Fin s → Fin h) : Fin s → ZMod q :=
  fun i => (a i:ZMod q)+(n i:ℕ)
theorem qj9 {s h q : ℕ} [NeZero q] (a : Fin s → ℤ) (r : Fin s → ZMod q) :
    (𝒝.filter fun n : Fin s → Fin h => qa5 a n = r).card =
      ∏ i : Fin s, (qew (a i) h q (r i)).card := by
  classical
  have he : (𝒝.filter fun n : Fin s → Fin h => qa5 a n = r) = 𝓥 (fun i => qew (a i) h q (r i)) := by
    ext n
    simp only [𝒞, 𝒥, true_and, 𝒭,
      qew, funext_iff, qa5]
  rw [he, Ń]
theorem qka {s h q : ℕ} [NeZero q] (a : Fin s → ℤ)
    (f : (Fin s → ZMod q) → ℝ) (hf : ∀ r, 0≤f r) :
    ((h/q:ℕ):ℝ)^s * (∑ r, f r) ≤ (∑ n : Fin s → Fin h, f (qa5 a n)) ∧
    (∑ n : Fin s → Fin h, f (qa5 a n)) ≤ ((h/q+1:ℕ):ℝ)^s * (∑ r, f r) := by
  classical
  have he : (∑ n : Fin s → Fin h, f (qa5 a n)) =
      ∑ r : Fin s → ZMod q,
        ((𝒝.filter fun n : Fin s → Fin h => qa5 a n = r).card:ℝ) * f r := by
    rw [← Finset.sum_fiberwise 𝒝 (qa5 (q:=q) a) (fun n => f (qa5 a n))]
    apply 𝒡 rfl
    intro r _
    calc
      _ = ∑ _n ∈ 𝒝.filter (fun n : Fin s → Fin h => qa5 a n = r), f r := by
        apply 𝒡 rfl
        intro n hn
        rw [(𝒞.mp hn).2]
      _ = _ := by simp
  rw [he]
  have hcard (r : Fin s → ZMod q) : ((h/q:ℕ):ℝ)^s ≤
      ((𝒝.filter fun n : Fin s → Fin h => qa5 a n = r).card:ℝ) ∧
      ((𝒝.filter fun n : Fin s → Fin h => qa5 a n = r).card:ℝ) ≤
        ((h/q+1:ℕ):ℝ)^s := by
    rw [qj9, 𝔘]
    constructor
    · calc
        _ = ∏ _i : Fin s, ((h/q:ℕ):ℝ) := by simp
        _ ≤ _ := 𝓉 (fun _ _ => by positivity) fun i _ => by
          exact_mod_cast (qfr (a i) h q (r i)).1
    · calc
        _ ≤ ∏ _i : Fin s, ((h/q+1:ℕ):ℝ) := 𝓉 (fun _ _ => by positivity) fun i _ => by
            exact_mod_cast (qfr (a i) h q (r i)).2
        _ = _ := by simp
  simp only [𝒦]
  exact ⟨𝒨 fun r _ => mul_le_mul_of_nonneg_right (hcard r).1 (hf r), 𝒨 fun r _ => mul_le_mul_of_nonneg_right (hcard r).2 (hf r)⟩
def qt {s h : ℕ} (a : Fin s → ℤ) (n : Fin s → Fin h) : Fin s → ℤ :=
  fun i => a i + (n i:ℕ)
theorem qjG {s h : ℕ} (a : Fin s → ℤ) {i j : Fin s} (hij : i≠j) :
    (𝒝.filter fun n : Fin s → Fin h => qt a n i = qt a n j).card ≤
      h^(s-1) := by
  classical
  have hc : 𝒣 {k : Fin s // k ≠ j} = s-1 := by
    rw [ł]
    simp
  calc
    _ ≤ (𝒝 : Finset ({k : Fin s // k ≠ j} → Fin h)).card := by
      apply 𝓱 (fun n k => n k.val)
      · intro n _
        exact 𝒥 _
      · intro n hn m hm he
        have hi := congrFun he ⟨i, hij⟩
        have hn' := (𝒞.mp hn).2
        have hm' := (𝒞.mp hm).2
        funext k
        by_cases hk : k=j
        · subst k
          unfold qt at hn' hm'
          have hci : (n i:ℕ)=(m i:ℕ) := congrArg Fin.val hi
          apply Fin.ext
          omega
        · exact congrFun he ⟨k, hk⟩
    _ = _ := by simp only [𝓁, 𝕬, 𝓅, hc]
theorem qiK {s h : ℕ} (a : Fin s → ℤ) :
    (𝒝.filter           fun n : Fin s → Fin h => ¬ 𝒢                  (qt a n)).card ≤
      s^2 * h^(s-1) := by
  classical
  let pairs : Finset (Fin s × Fin s) := 𝒝.filter fun ij => ij.1 ≠ ij.2
  let bad (ij : Fin s × Fin s) := 𝒝.filter fun n : Fin s → Fin h =>
    qt a n ij.1 = qt a n ij.2
  have hsub : (𝒝.filter fun n : Fin s → Fin h => ¬ 𝒢 (qt a n)) ⊆
      pairs.biUnion bad := by
    intro n hn
    have hni := (𝒞.mp hn).2
    simp only [𝒢, not_forall] at hni
    obtain ⟨i, j, he, hne⟩ := hni
    exact 𝔹.mpr ⟨(i,j), 𝒞.mpr ⟨𝒥 _, hne⟩,
      𝒞.mpr ⟨𝒥 _, he⟩⟩
  calc
    _ ≤ (pairs.biUnion bad).card := 𝓿 hsub
    _ ≤ pairs.card * h^(s-1) := Finset.card_biUnion_le_card_mul pairs bad _ fun ij hij =>
      qjG a (𝒞.mp hij).2
    _ ≤ s^2 * h^(s-1) := Nat.mul_le_mul_right _ (by
      calc
        pairs.card ≤ (𝒝 : Finset (Fin s × Fin s)).card := 𝖈 _ _
        _ = _ := by simp [pow_two])
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable def qh {s h : ℕ} (a : Fin s → ℤ) : Finset (Fin s → Fin h) :=
  𝒝.filter fun n => 𝒢 (qt a n)
noncomputable def qb3 {s h : ℕ} (a : Fin s → ℤ) (q : ℕ) : ℝ :=
  (∑ n : Fin s → Fin h, qao (qt a n) q)/(h:ℝ)^s
noncomputable def q9 {s h : ℕ} (a : Fin s → ℤ) (q : ℕ) : ℝ :=
  (∑ n ∈ qh (h:=h) a, qao (qt a n) q)/(h:ℝ)^s
noncomputable def qaH {s h : ℕ} (a : Fin s → ℤ) : ℝ :=
  (∑ n ∈ qh (h:=h) a, qay (𝒝.image (qt a n)))/(h:ℝ)^s
theorem qlt {s h q : ℕ} [NeZero q] (a : Fin s → ℤ) (n : Fin s → Fin h) :
    qao (qt a n) q = qO (qa5 (q:=q) a n) := by
  rw [qcq]
  congr 1
  funext i
  simp only [qt, qa5, Int.cast_add, Int.cast_natCast]
theorem qfs {s h q : ℕ} [NeZero q] (hh : 0<h) (hq : q≤h)
    (a : Fin s → ℤ) :
    (1-(q:ℝ)/h)^s ≤ qb3 (h:=h) a q ∧
    qb3 (h:=h) a q ≤ (1+(q:ℝ)/h)^s := by
  have hhR : (0:ℝ)<h := by exact_mod_cast hh
  have hqR : (q:ℝ)≤h := by exact_mod_cast hq
  have hdiv : ((h/q:ℕ):ℝ)*(q:ℝ) ≤ h := by exact_mod_cast 𝖟                   h q
  have hfloor : (h:ℝ)-(q:ℝ) ≤ ((h/q:ℕ):ℝ)*(q:ℝ) := by
    have he := 𝓲 h q
    have hm := 𝔪 h (NeZero.pos q)
    have heR : ((h/q:ℕ):ℝ)*(q:ℝ)+(h%q:ℕ)=h := by
      exact_mod_cast (by simpa only [𝔑] using he : h/q*q+h%q=h)
    have hmR : ((h%q:ℕ):ℝ)<q := by exact_mod_cast hm
    linarith
  have hb := qka (h:=h) a (@qO s q _) qcr
  rw [qje] at hb
  simp_rw [← qlt] at hb
  unfold qb3
  constructor
  · calc
      _ = ((h:ℝ)-(q:ℝ))^s/(h:ℝ)^s := by rw [← div_pow]; congr 1; field_simp
      _ ≤ (((h/q:ℕ):ℝ)*(q:ℝ))^s/(h:ℝ)^s := div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (sub_nonneg.mpr hqR) hfloor s) (by positivity)
      _ ≤ _ := by rw [mul_pow]; exact div_le_div_of_nonneg_right hb.1 (by positivity)
  · calc
      _ ≤ (((h/q+1:ℕ):ℝ)*(q:ℝ))^s/(h:ℝ)^s := by
        rw [mul_pow]; exact div_le_div_of_nonneg_right hb.2 (by positivity)
      _ ≤ ((h:ℝ)+(q:ℝ))^s/(h:ℝ)^s := div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by push_cast; nlinarith) s) (by positivity)
      _ = _ := by rw [← div_pow]; congr 1; field_simp
theorem qd9 {s h q : ℕ} [NeZero q] (a : Fin s → ℤ) :
    q9 (h:=h) a q ≤ qb3 (h:=h) a q := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply 𝒼 (𝕔 _ _)
  intro n _ _
  rw [qcq]
  exact qcr _
theorem qgf {s h q : ℕ} [NeZero q] (hh : 0<h)
    (a : Fin s → ℤ) :
    qb3 (h:=h) a q - q9 (h:=h) a q ≤
      (s:ℝ)^2*(q:ℝ)^s/(h:ℝ) := by
  classical
  by_cases hs : s=0
  · subst s
    have hall : qh (h:=h) a = 𝒝 := by
      ext n
      simp [qh, 𝒢]
    simp [qb3, q9, hall]
  have hhR : (0:ℝ)<h := by exact_mod_cast hh
  have hsum := Finset.sum_filter_add_sum_filter_not (𝒝           : Finset (Fin s → Fin h))
    (fun n => 𝒢 (qt a n)) (fun n => qao (qt a n) q)
  have hb : (∑ n ∈ 𝒝.filter (fun n : Fin s → Fin h => ¬𝒢 (qt a n)),
      qao (qt a n) q) ≤ (s:ℝ)^2*(h:ℝ)^(s-1)*(q:ℝ)^s := by
    calc
      _ ≤ ((𝒝.filter fun n : Fin s → Fin h => ¬𝒢 (qt a n)).card:ℝ) *
          (q:ℝ)^s := by
        simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ ((q:ℝ)^s) (fun n _ => by
          rw [qcq]
          exact qjD _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast qiK (h:=h) a)
        (by positivity)
  unfold qb3 q9 qh
  rw [← sub_div]
  calc
    _ ≤ ((s:ℝ)^2*(h:ℝ)^(s-1)*(q:ℝ)^s)/(h:ℝ)^s := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [hsum]
    _ = _ := by
      have hp : (h:ℝ)^s=(h:ℝ)^(s-1)*(h:ℝ) := by
        rw [← pow_succ]; congr 1; omega
      rw [hp]
      field_simp
noncomputable def qbo (s h q : ℕ) : ℝ :=
  |(1-(q:ℝ)/h)^s-1| + |(1+(q:ℝ)/h)^s-1| + (s:ℝ)^2*(q:ℝ)^s/h
theorem qgY {s h q : ℕ} [NeZero q] (hh : 0<h) (hq : q≤h)
    (a : Fin s → ℤ) :
    |q9 (h:=h) a q-1| ≤ qbo s h q := by
  have hb := qfs hh hq a
  have hd := qgf (q:=q) hh a
  have hle := qd9 (q:=q) (h:=h) a
  unfold qbo
  apply abs_le.mpr
  constructor
  · have hl := neg_abs_le ((1-(q:ℝ)/h)^s-1)
    have hpos := abs_nonneg ((1+(q:ℝ)/h)^s-1)
    linarith
  · have hu := le_abs_self ((1+(q:ℝ)/h)^s-1)
    have hpos := abs_nonneg ((1-(q:ℝ)/h)^s-1)
    have hnn : 0≤(s:ℝ)^2*(q:ℝ)^s/h := by positivity
    linarith
noncomputable def qG (s M y : ℕ) : ℝ :=
  2*((s:ℝ)^2*(2:ℝ)^s)/(y:ℝ) +
    4*(s:ℝ)*((s*(s-1):ℕ):ℝ)*𝒜 M/((y:ℝ)*𝒜 y)
theorem qhR {s M y : ℕ} (a : Fin s → ℤ)
    (ha : 𝒢 a) (hy : 1<y)
    (hd : ∀ i j, (a i-a j).natAbs ≤ M) :
    qbe (𝒝.image a) y ≤ qG s M y := by
  have hc : (𝒝.image a).card=s := by
    rw [𝓙 _ ha, 𝓁, 𝓅]
  have hb := qlr (𝒝.image a) (M:=M) (by
    intro x hx z hz
    obtain ⟨i, _, rfl⟩ := 𝒯.mp hx
    obtain ⟨j, _, rfl⟩ := 𝒯.mp hz
    exact hd i j)
  rw [hc] at hb
  have hl : 𝒜 (qaz (𝒝.image a)) ≤
      ((s*(s-1):ℕ):ℝ)*𝒜 M := by
    rw [← 𝖉]
    apply 𝓔
    · exact_mod_cast qgu (𝒝.image a)
    · exact_mod_cast hb
  unfold qbe qG
  rw [hc]
  apply add_le_add le_rfl
  calc
    _ ≤ 4*(s:ℝ)*(((s*(s-1):ℕ):ℝ)*𝒜 M)/((y:ℝ)*𝒜 y) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by positivity))
        (mul_nonneg (by positivity) (𝒪 (by exact_mod_cast (show 1≤y by omega))))
    _ = _ := by ring
def qcs {s h : ℕ} (a : Fin s → ℤ) (M : ℕ) : Prop :=
  ∀ (n : Fin s → Fin h) i j, (qt a n i-qt a n j).natAbs ≤ M
theorem qgI (s : ℕ) {M y : ℕ} (hM : 0<M) (hy : 1<y) :
    0 ≤ qG s M y := by
  have hlogM : 0≤𝒜 (M:ℝ) := 𝒪 (by exact_mod_cast hM)
  have hlogy : 0≤𝒜 (y:ℝ) := 𝒪 (by exact_mod_cast (show 1≤y by omega))
  unfold qG
  positivity
theorem qgZ {s h M y : ℕ} (a : Fin s → ℤ)
    (hy : 1<y) (hys : 2*s≤y) (hd : qcs (h:=h) a M)
    (hB : qG s M y≤1) :
    |qaH (h:=h) a-q9 (h:=h) a (primorial y)| ≤
      2*qG s M y*q9 (h:=h) a (primorial y) := by
  classical
  let : NeZero (primorial y) := ⟨(primorial_pos y).ne'⟩
  have hpoint (n : Fin s → Fin h) (hn : n∈qh a) :
      |qay (𝒝.image (qt a n))-qao (qt a n) (primorial y)| ≤
      2*qG s M y*qao (qt a n) (primorial y) := by
    have hi := (𝒞.mp hn).2
    have hc : (𝒝.image (qt a n)).card=s := by
      rw [𝓙 _ hi, 𝓁, 𝓅]
    have hut := qhR (qt a n) hi hy (hd n)
    have ht := ql9 (𝒝.image (qt a n)) hy (by simpa only [hc] using hys)
      (hut.trans hB)
    have hp : 0 ≤ qao (qt a n) (primorial y) := by
      rw [qcq]
      exact qcr _
    rw [qeO _ hy (by simpa only [hc] using hys),
      ← qjE _ hi, ← primorial_eq_prod_primesLE]
    calc
      _ = qao (qt a n) (primorial y)*|qcC (𝒝.image (qt a n)) y-1| := by
        rw [← mul_sub_one, abs_mul, abs_of_nonneg hp]
      _ ≤ qao (qt a n) (primorial y)*(2*qG s M y) :=
        mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_left hut (by norm_num))) hp
      _ = _ := by ring
  unfold qaH q9
  rw [← sub_div, abs_div, abs_of_nonneg (by positivity : 0≤(h:ℝ)^s), ← 𝓆                     ]
  calc
    _ ≤ (∑ n ∈ qh a, |qay (𝒝.image (qt a n))-
        qao (qt a n) (primorial y)|)/(h:ℝ)^s :=
      div_le_div_of_nonneg_right (𝕃 _ _) (by positivity)
    _ ≤ (∑ n ∈ qh a, 2*qG s M y*
        qao (qt a n) (primorial y))/(h:ℝ)^s :=
      div_le_div_of_nonneg_right (𝒨 hpoint) (by positivity)
    _ = _ := by rw [← 𝒦]; ring
theorem qk3 {s h M y : ℕ} (a : Fin s → ℤ) (hh : 0<h)
    (hM : 0<M) (hy : 1<y) (hys : 2*s≤y) (hd : qcs (h:=h) a M)
    (hB : qG s M y≤1) (hq : primorial y≤h) :
    |qaH (h:=h) a-1| ≤ qbo s h (primorial y) +
      2*qG s M y*(1+(primorial y:ℝ)/h)^s := by
  let : NeZero (primorial y) := ⟨(primorial_pos y).ne'⟩
  have hb := qgI s hM hy
  calc
    _ ≤ |qaH (h:=h) a-q9 (h:=h) a (primorial y)| +
        |q9 (h:=h) a (primorial y)-1| := abs_sub_le _ _ _
    _ ≤ 2*qG s M y*q9 (h:=h) a (primorial y) +
        qbo s h (primorial y) := add_le_add
      (qgZ a hy hys hd hB) (qgY hh hq a)
    _ ≤ 2*qG s M y*(1+(primorial y:ℝ)/h)^s +
        qbo s h (primorial y) := add_le_add_left
      (mul_le_mul_of_nonneg_left ((qd9 (q:=primorial y) a).trans (qfs hh hq a).2)
        (show 0 ≤ 2*qG s M y from mul_nonneg (by norm_num) hb)) _
    _ = _ := by ring
noncomputable def qaX (s : ℕ) : ℝ := 2*((s:ℝ)+1)*𝒜        4
noncomputable def q2 (s h : ℕ) : ℕ := ⌊𝒜        h/qaX s⌋₊
theorem qbQ (s : ℕ) : 0<qaX s := by
  unfold qaX
  positivity
theorem qcz (s : ℕ) : Tendsto (q2 s) atTop atTop :=
  tendsto_nat_floor_atTop.comp (Tendsto.atTop_div_const (qbQ s)
    (𝒻.comp tendsto_natCast_atTop_atTop))
theorem qhS (s : ℕ) :
    Tendsto (fun h : ℕ => (q2 s h:ℝ)/𝒜 h) atTop (𝓝 (1/qaX s)) := by
  have hh := (tendsto_nat_floor_mul_div_atTop (a:=1/qaX s)
    (one_div_nonneg.mpr (qbQ s).le)).comp
    (𝒻.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  simpa only [q2, one_div_mul_eq_div, 𝒷] using hh
theorem qg0 (s : ℕ) :
    Tendsto (fun h : ℕ => 𝒜 h/(q2 s h:ℝ)) atTop (𝓝 (qaX s)) := by
  simpa only [inv_div, one_div, inv_inv] using (qhS s).inv₀
    (one_div_ne_zero (qbQ s).ne')
theorem qe1 (s : ℕ) {h : ℕ} (hh : 0<h) :
    (primorial (q2 s h):ℝ)^(s+1) ≤ (h:ℝ)^(1/2:ℝ) := by
  have hhR : (0:ℝ)<h := by exact_mod_cast hh
  have hlog : 0≤𝒜        (h:ℝ) := 𝒪               (by exact_mod_cast hh)
  have hfloor := 𝔥 (div_nonneg hlog (qbQ s).le)
  change (q2 s h:ℝ) ≤ 𝒜 h/qaX s at hfloor
  have hb := (le_div_iff₀ (qbQ s)).mp hfloor
  have hexp : ((q2 s h:ℝ)*((s:ℝ)+1))*𝒜 4 ≤ 𝒜 h*(1/2) := by
    unfold qaX at hb
    nlinarith
  calc
    _ ≤ ((4:ℝ)^(q2 s h))^(s+1) := pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast primorial_le_four_pow (q2 s h)) _
    _ = 𝒤 (((q2 s h:ℝ)*((s:ℝ)+1))*𝒜 4) := by
      rw [← pow_mul, ← 𝔴 (by norm_num : (0:ℝ)<4), ← Ĉ]
      rw [𝖊]
      push_cast
      congr 1
    _ ≤ _ := by rw [𝓼 hhR]; exact 𝓡.mpr hexp
theorem qco (s r : ℕ) (hr : r ≤ s+1) :
    Tendsto (fun h : ℕ => (primorial (q2 s h):ℝ)^r/(h:ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun h : ℕ => (h:ℝ)^(-(1/2:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).comp tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact 𝔝 fun h => by positivity
  · filter_upwards [eventually_ge_atTop 1] with h hh
    have hhR : (0:ℝ)<h := by exact_mod_cast hh
    calc
      _ ≤ (primorial (q2 s h):ℝ)^(s+1)/(h:ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast (Nat.pow_le_pow_right
          (primorial_pos (q2 s h)) hr)) hhR.le
      _ ≤ (h:ℝ)^(1/2:ℝ)/(h:ℝ) := div_le_div_of_nonneg_right
        (qe1 s (by omega)) hhR.le
      _ = _ := by
        have he := 𝕇 hhR (1/2:ℝ) 1
        norm_num only [𝓩, show (1/2:ℝ)-1=-(1/2) by norm_num] at he
        exact he.symm
theorem qbH (s : ℕ) :
    Tendsto (fun h : ℕ => (primorial (q2 s h):ℝ)/(h:ℝ)) atTop (𝓝 0) := by
  simpa only [pow_one] using qco s 1 (by omega)
theorem qfG (s : ℕ) {K : ℕ} (hK : 0<K) :
    Tendsto (fun h : ℕ => 𝒜 (K*h:ℕ)/(q2 s h:ℝ)) atTop (𝓝 (qaX s)) := by
  have hy := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp (qcz s)
  have hz : Tendsto (fun h : ℕ => 𝒜 (K:ℝ)/(q2 s h:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, div_eq_mul_inv, Pi.inv_apply, 𝓈] using hy.inv_tendsto_atTop.const_mul (𝒜 (K:ℝ))
  have ht := hz.add (qg0 s)
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with h hh
  rw [𝔃, ĥ (by exact_mod_cast hK.ne') (by exact_mod_cast (show h≠0 by omega)), add_div]
theorem qc9 (s : ℕ) {K : ℕ} (hK : 0<K) :
    Tendsto (fun h : ℕ => qG s (K*h) (q2 s h)) atTop (𝓝 0) := by
  have hy := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp (qcz s)
  have hl := 𝒻.comp hy
  have ht := (hy.inv_tendsto_atTop.const_mul (2*((s:ℝ)^2*(2:ℝ)^s))).add
    (((qfG s hK).mul hl.inv_tendsto_atTop).const_mul
      (4*(s:ℝ)*((s*(s-1):ℕ):ℝ)))
  simp only [mul_zero, add_zero] at ht
  convert ht using 1
  ext h
  unfold qG
  simp only [div_eq_mul_inv, mul_inv_rev, Pi.inv_apply, 𝓈]
  ring
theorem qiL (s : ℕ) :
    Tendsto (fun h : ℕ => qbo s h (primorial (q2 s h))) atTop (𝓝 0) := by
  have hq := qbH s
  have hl := ((tendsto_const_nhds (x:=(1:ℝ)).sub hq).pow s).sub (tendsto_const_nhds (x:=(1:ℝ)))
  have hu := ((tendsto_const_nhds (x:=(1:ℝ)).add hq).pow s).sub (tendsto_const_nhds (x:=(1:ℝ)))
  have hd := (qco s s (by omega)).const_mul ((s:ℝ)^2)
  have ht := (hl.abs.add hu.abs).add hd
  simp only [sub_zero, one_pow, sub_self, add_zero, abs_zero, mul_zero] at ht
  convert ht using 1
  ext h
  unfold qbo
  ring
noncomputable def qjH (s K h : ℕ) : ℝ :=
  qbo s h (primorial (q2 s h)) +
    2*qG s (K*h) (q2 s h)*
      (1+(primorial (q2 s h):ℝ)/h)^s
theorem qjI (s : ℕ) {K : ℕ} (hK : 0<K) :
    Tendsto (qjH s K) atTop (𝓝 0) := by
  have ht := (qiL s).add
    (((qc9 s hK).const_mul 2).mul
      ((tendsto_const_nhds (x:=(1:ℝ))).add (qbH s) |>.pow s))
  simp only [mul_zero, zero_mul, add_zero] at ht
  exact ht
theorem qgg (s : ℕ) {K : ℕ} (hK : 0<K) :
    ∀ᶠ h : ℕ in atTop, ∀ a : Fin s → ℤ, qcs (h:=h) a (K*h) →
      |qaH (h:=h) a-1| ≤ qjH s K h := by
  have hB := (qc9 s hK).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  have hq := (qbH s).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [eventually_ge_atTop 1, (qcz s).eventually_ge_atTop 2,
      (qcz s).eventually_ge_atTop (2*s), hB, hq] with h hh hy hys hB hq
  intro a hd
  have hqh : primorial (q2 s h) ≤ h := by
    have hhR : (0:ℝ)<h := by exact_mod_cast hh
    have ht := (div_lt_one hhR).mp hq
    exact_mod_cast ht.le
  exact qk3 a (by omega) (Nat.mul_pos hK (by omega)) (by omega) hys hd hB.le hqh
theorem qkb (s : ℕ) {K : ℕ} (hK : 0<K) {ε : ℝ} (hε : 0<ε) :
    ∃ h₀ : ℕ, ∀ h≥h₀, ∀ a : Fin s → ℤ, qcs (h:=h) a (K*h) →
      |qaH (h:=h) a-1| < ε := by
  have he := (qjI s hK).eventually (gt_mem_nhds hε)
  have hb := (qgg s hK).and he
  obtain ⟨h₀, hh₀⟩ := Filter.eventually_atTop.mp hb
  exact ⟨h₀, fun h hh a hd => ((hh₀ h hh).1 a hd).trans_lt (hh₀ h hh).2⟩
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
theorem qca (s : ℝ) (n : ℕ) :
    0 ≤ 𝒧 n / ((n:ℝ)^s*𝒜 n) := by
  positivity
theorem qg1 (s : ℝ) (n : ℕ) :
    𝒧 n / ((n:ℝ)^s*𝒜 n) ≤ 1/(n:ℝ)^s := by
  by_cases hn : n≤1
  · interval_cases n <;> simp
    positivity
  have hnR : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hlog : 0<𝒜 (n:ℝ) := 𝔍 hnR
  have hpow : 0<(n:ℝ)^s := 𝕘 (by linarith) _
  calc
    _ ≤ 𝒜 (n:ℝ)/((n:ℝ)^s*𝒜 n) :=
      div_le_div_of_nonneg_right đ (mul_pos hpow hlog).le
    _ = _ := by field_simp
theorem qin (X : ℕ) {s : ℝ} (hs : 1<s) :
    (∑ p ∈ 𝓢 X, 1/(p:ℝ)^s) ≤ 𝒜 (riemannZeta (s:ℂ)).re := by
  have hsum : Summable (fun n : ℕ => 𝒧 n / ((n:ℝ)^s*𝒜 n)) :=
    (𝓬.mpr hs).of_nonneg_of_le
      (qca s) (qg1 s)
  rw [log_riemannZeta_eq hs]
  calc
    _ = ∑ p ∈ 𝓢 X, 𝒧 p / ((p:ℝ)^s*𝒜 p) := by
      apply 𝒡 rfl
      intro p hp
      have hpP := (𝓹.mp hp).2
      have hl : 𝒜 (p:ℝ)≠0 := (𝔍 (by exact_mod_cast hpP.one_lt)).ne'
      rw [𝓻 hpP]
      field_simp
    _ ≤ _ := Summable.sum_le_tsum _ (fun n _ => qca s n) hsum
theorem qkc (X : ℕ) (hX : 2≤X) :
    (∑ p ∈ 𝓢 X, (1:ℝ)/p) ≤ 𝒤 1*𝒜 (riemannZeta ((1+1/𝒜 X:ℝ):ℂ)).re := by
  have hlog : 0<𝒜 (X:ℝ) := 𝔍 (by exact_mod_cast hX)
  have hs : 1<(1:ℝ)+1/𝒜 X := lt_add_of_pos_right 1 (one_div_pos.mpr hlog)
  calc
    _ ≤ ∑ p ∈ 𝓢 X, 𝒤 1*(1/(p:ℝ)^(1+1/𝒜 X)) := by
      apply 𝒨
      intro p hp
      have hpP := (𝓹.mp hp).2
      have hpX := (𝓹.mp hp).1
      have hp0 : (0:ℝ)<p := by exact_mod_cast hpP.pos
      have hpY : 𝒜        (p:ℝ)≤𝒜        (X:ℝ) := 𝓔               hp0 (by exact_mod_cast hpX)
      have he : (p:ℝ)^(1/𝒜        X:ℝ) ≤ 𝒤        1 := by
        rw [𝓼 hp0]
        apply 𝓡.mpr
        simpa only [mul_one_div] using (div_le_one hlog).mpr hpY
      calc
        _ = (p:ℝ)^(1/𝒜 X:ℝ)/(p:ℝ)^(1+1/𝒜 X:ℝ) := by
          rw [𝔇 hp0, 𝓩]
          field_simp
        _ ≤ 𝒤 1/(p:ℝ)^(1+1/𝒜 X:ℝ) := div_le_div_of_nonneg_right he (by positivity)
        _ = _ := by ring
    _ = 𝒤 1*(∑ p ∈ 𝓢 X, 1/(p:ℝ)^(1+1/𝒜 X:ℝ)) := by rw [𝒦]
    _ ≤ _ := mul_le_mul_of_nonneg_left (qin X hs) (𝓑 _).le
theorem qc5 :
    ∀ᶠ X : ℕ in atTop, (∑ p ∈ 𝓢 X, (1:ℝ)/p) ≤ 𝒤 1*(1+𝒜 (𝒜 X)) := by
  have hlog := 𝒻.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hx : Tendsto (fun X : ℕ => (1:ℝ)+1/𝒜 X) atTop (𝓝[>] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [one_div, add_zero, Pi.inv_apply, 𝒷] using tendsto_const_nhds.add hlog.inv_tendsto_atTop
    · filter_upwards [eventually_ge_atTop 2] with X hX
      exact lt_add_of_pos_right 1 (one_div_pos.mpr (𝔍 (by exact_mod_cast hX)))
  have hζ : Tendsto (fun s : ℝ => 𝒜 (riemannZeta (s:ℂ)).re + 𝒜 (s-1))
      (𝓝[>] 1) (𝓝 0) :=
    log_riemannZeta_add_log_sub_isLittleO_ofReal.tendsto_zero_of_tendsto tendsto_const_nhds
  have hb := (hζ.comp hx).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [hb, eventually_ge_atTop 2] with X hζX hX
  have he : 𝒜 (riemannZeta ((1+1/𝒜 X:ℝ):ℂ)).re ≤ 1+𝒜 (𝒜 X) := by
    dsimp only [𝓈] at hζX
    rw [add_sub_cancel_left, one_div, Ħ] at hζX
    simp only [one_div] at *
    linarith
  exact (qkc X hX).trans (mul_le_mul_of_nonneg_left he (𝓑 _).le)
open Asymptotics
theorem qkE :
    ∃ c>0, ∃ ε>0, ∀ z : ℂ, z≠0 → ‖z‖<ε →
      ‖z*riemannZeta (1+z)-1‖ ≤ c*‖z‖ := by
  obtain ⟨c,hc,hbound⟩ := (differentiable_riemannZeta₁ 1).isBigO_sub.exists_pos
  have hb := hbound.bound
  rw [Metric.eventually_nhds_iff] at hb
  obtain ⟨ε,hε,hεb⟩ := hb
  refine ⟨c,hc,ε,hε,fun z hz hze => ?_⟩
  have hs : (1:ℂ)+z≠1 := by simpa using hz
  have ht := @hεb (1+z) (by simpa only [dist_eq_norm, add_sub_cancel_left] using hze)
  have he : z*riemannZeta (1+z) = riemannZeta₁ (1+z) := by
    rw [riemannZeta_eq_inv_sub_mul hs, add_sub_cancel_left, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
  simpa only [riemannZeta₁_one, add_sub_cancel_left, he] using ht
theorem qhJ :
    ∃ c>0, ∃ ε>0, ∀ z : ℂ, z≠0 → ‖z‖<ε →
      ‖z*riemannZeta (1+z)-1‖ ≤ c*‖z‖ ∧
      1/2 ≤ ‖z*riemannZeta (1+z)‖ ∧ ‖z*riemannZeta (1+z)‖ ≤ 3/2 := by
  obtain ⟨c,hc,ε,hε,hb⟩ := qkE
  refine ⟨c,hc,min ε (1/(2*c)), lt_min hε (by positivity), fun z hz hze => ?_⟩
  have he := hb z hz (hze.trans_le (min_le_left _ _))
  have hzbound : c*‖z‖<1/2 := by
    have hh := hze.trans_le (min_le_right _ _)
    have hm := (lt_div_iff₀ (show 0<2*c by positivity)).mp hh
    nlinarith
  refine ⟨he,?_,?_⟩
  · have ht := norm_sub_norm_le (1:ℂ) (z*riemannZeta (1+z))
    rw [norm_one, norm_sub_rev] at ht
    linarith
  · have ht := norm_sub_norm_le (z*riemannZeta (1+z)) (1:ℂ)
    rw [norm_one] at ht
    linarith
theorem qdS {ι : Type*} (s : Finset ι) (f g : ι → ℂ)
    (B e : ι → ℝ) (hB : ∀ i∈s, 1≤B i)
    (hf : ∀ i∈s, ‖f i‖≤B i) (hg : ∀ i∈s, ‖g i‖≤B i)
    (he : ∀ i∈s, ‖f i-g i‖≤e i) :
    ‖(∏ i∈s, f i)-(∏ i∈s, g i)‖ ≤ (∏ i∈s, B i)*(∑ i∈s, e i) := by
  classical
  induction s using 𝓾 with
  | empty => simp
  | @insert a s ha ih =>
    have hBas : ∀ i∈s, 1≤B i := fun i hi => hB i (𝓐 hi)
    have hfs : ∀ i∈s, ‖f i‖≤B i := fun i hi => hf i (𝓐 hi)
    have hgs : ∀ i∈s, ‖g i‖≤B i := fun i hi => hg i (𝓐 hi)
    have hes : ∀ i∈s, ‖f i-g i‖≤e i := fun i hi => he i (𝓐 hi)
    have hBa := hB a (𝓘 _ _)
    have hga := hg a (𝓘 _ _)
    have hea := he a (𝓘 _ _)
    have hea0 : 0≤e a := (norm_nonneg _).trans hea
    have hprod0 : 0≤∏ i∈s, B i := 𝖘 (fun i hi => (hBas i hi).trans' zero_le_one)
    have hsum0 : 0≤∑ i∈s, e i := 𝒽 fun i hi => (norm_nonneg _).trans (hes i hi)
    have hprod : ‖∏ i∈s, f i‖≤∏ i∈s, B i := by
      rw [norm_prod]
      exact 𝓉 (fun i _ => norm_nonneg _) hfs
    have hi := ih hBas hfs hgs hes
    simp only [𝔸 ha, 𝕄 ha]
    calc
      _ = ‖(f a-g a)*(∏ i∈s, f i)+g a*((∏ i∈s, f i)-(∏ i∈s, g i))‖ := by congr 1; ring
      _ ≤ ‖f a-g a‖*‖∏ i∈s, f i‖+‖g a‖*‖(∏ i∈s, f i)-(∏ i∈s, g i)‖ := by
        simpa only [norm_mul] using norm_add_le ((f a-g a)*(∏ i∈s, f i)) (g a*((∏ i∈s, f i)-(∏ i∈s, g i)))
      _ ≤ e a*(∏ i∈s, B i)+B a*((∏ i∈s, B i)*(∑ i∈s, e i)) := by
        gcongr
      _ ≤ (B a*(∏ i∈s, B i))*(e a+∑ i∈s, e i) := by
        nlinarith [mul_nonneg hea0 hprod0, mul_nonneg (sub_nonneg.mpr hBa) (mul_nonneg hea0 hprod0)]
theorem qlu {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    {B e : ℝ} (hB : 1≤B) (hf : ∀ i∈s, ‖f i‖≤B) (he : ∀ i∈s, ‖f i-1‖≤e) :
    ‖(∏ i∈s, f i)-1‖ ≤ B^s.card*(s.card*e) := by
  simpa only [𝔟, 𝓂, nsmul_eq_mul, Finset.prod_const_one, one_pow]
    using qdS s f (fun _ => 1) (fun _ => B) (fun _ => e)
      (fun _ _ => hB) hf (by simpa using fun _ _ => hB) he
noncomputable def qaI {ι : Type*} (s : Finset ι) : Finset (Finset ι) := by
  classical
  exact s.powerset.erase ∅
theorem qey {ι : Type*} {s S : Finset ι} :
    S∈qaI s ↔ S.Nonempty ∧ S⊆s := by
  classical
  simp [qaI, 𝕸]
theorem qjJ {ι : Type*} {s : Finset ι} (hs : s.Nonempty) :
    (∑ S∈qaI s, (-1:ℤ)^S.card) = -1 := by
  classical
  have h := 𝖎 s.powerset (fun S => (-1:ℤ)^S.card) (Finset.empty_mem_powerset s)
  rw [Finset.sum_powerset_neg_one_pow_card_of_nonempty hs] at h
  simpa only [Finset.card_empty, pow_zero, add_eq_zero_iff_eq_neg, qaI] using h
theorem qkw {ι : Type*} (s : Finset ι) (f : ι → ℤ) {c : ℂ} (hc : c≠0) :
    (∏ i∈s, c^(f i)) = c^(∑ i∈s, f i) := by
  classical
  induction s using 𝓾 with
  | empty => simp
  | @insert a s ha ih => simp only [𝔸 ha, 𝕄 ha, zpow_add₀ hc, ih]
noncomputable def qc6 {ι : Type*} (s : Finset ι) (w : ι → ℂ) : ℂ :=
  ∏ S∈qaI s, (∑ i∈S, w i)^(-((-1:ℤ)^S.card))
theorem qlV {a : ℂ} (ha : 1/2≤‖a‖) : ‖a⁻¹-1‖≤2*‖a-1‖ := by
  have ha0 : a≠0 := norm_pos_iff.mp (by linarith)
  have he : a⁻¹-1 = -(a-1)/a := by field_simp; ring
  rw [he, norm_div, norm_neg]
  apply (div_le_iff₀ (by linarith : 0<‖a‖)).mpr
  nlinarith [norm_nonneg (a-1)]
noncomputable def qz (u : ℝ) : ℂ := 1+𝓛*(u:ℂ)
@[simp] theorem qlO (u : ℝ) : (qz u).re=1 := by simp [qz]
theorem qkx (u : ℝ) : ‖qz u‖≤1+|u| := by
  simpa [qz] using norm_add_le (1:ℂ) (𝓛*(u:ℂ))
theorem qmN {ι : Type*} (S : Finset ι) (u : ι → ℝ) :
    (∑ i∈S, qz (u i)).re=(S.card:ℝ) := by simp
theorem qft {ι : Type*} {S : Finset ι} (hS : S.Nonempty) (u : ι → ℝ) :
    1≤‖∑ i∈S, qz (u i)‖ := by
  have hc : (1:ℝ)≤S.card := by exact_mod_cast hS.card_pos
  have hr := 𝖖 (∑ i∈S, qz (u i))
  rw [qmN] at hr
  exact hc.trans hr
theorem qei {ι : Type*} {S : Finset ι} (hS : S.Nonempty) (u : ι → ℝ) :
    ∑ i∈S, qz (u i)≠0 :=
  norm_pos_iff.mp ((by norm_num : (0:ℝ)<1).trans_le (qft hS u))
theorem qfu {ι : Type*} (S : Finset ι) (u : ι → ℝ)
    {U : ℝ} (hu : ∀ i∈S, |u i|≤U) :
    ‖∑ i∈S, qz (u i)‖ ≤ S.card*(1+U) := by
  calc
    _ ≤ ∑ i∈S, ‖qz (u i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i∈S, (1+U) := 𝒨 fun i hi => (qkx _).trans (by linarith [hu i hi])
    _ = _ := by simp; ring
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
theorem qiM {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    {e : ℝ} (he : 0≤e) (hf : ∀ i∈s, ‖f i‖≤2) (hd : ∀ i∈s, ‖f i-1‖≤e) :
    ‖(∏ i∈s, f i)-1-(∑ i∈s, (f i-1))‖ ≤ (s.card:ℝ)^2*2^s.card*e^2 := by
  classical
  induction s using 𝓾 with
  | empty => simp
  | @insert a s ha ih =>
    have hfs : ∀ i∈s, ‖f i‖≤2 := fun i hi => hf i (𝓐 hi)
    have hds : ∀ i∈s, ‖f i-1‖≤e := fun i hi => hd i (𝓐 hi)
    have hfa := hf a (𝓘 _ _)
    have hda := hd a (𝓘 _ _)
    have hi := ih hfs hds
    have hsum : ‖∑ i∈s, (f i-1)‖≤ s.card*e := by
      exact (norm_sum_le _ _).trans (by simpa using 𝒨 hds)
    have hcard : 0≤(s.card:ℝ) := 𝒵 _
    have hpow : (1:ℝ)≤2^s.card := one_le_pow₀ (by norm_num)
    simp only [𝔸 ha, 𝕄 ha, 𝔭 ha, 𝓣, 𝓯, pow_succ]
    calc
      _ = ‖f a*((∏ i∈s, f i)-1-(∑ i∈s, (f i-1)))+(f a-1)*(∑ i∈s, (f i-1))‖ := by congr 1; ring
      _ ≤ ‖f a‖*‖(∏ i∈s, f i)-1-(∑ i∈s, (f i-1))‖+‖f a-1‖*‖∑ i∈s, (f i-1)‖ := by
        simpa only [norm_mul] using norm_add_le (f a*((∏ i∈s, f i)-1-(∑ i∈s, (f i-1)))) ((f a-1)*(∑ i∈s, (f i-1)))
      _ ≤ 2*((s.card:ℝ)^2*2^s.card*e^2)+e*(s.card*e) := by gcongr
      _ ≤ ((s.card:ℝ)+1)^2*(2^s.card*2)*e^2 := by
        have hcoeff : (s.card:ℝ)≤(4*(s.card:ℝ)+2)*2^s.card := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hcoeff (sq_nonneg e)]
theorem qdA {a : ℂ} {r : ℝ} (ha : ‖a‖≤r) :
    1-r≤‖1-a‖ := by
  have hh := norm_sub_norm_le (1:ℂ) a
  rw [norm_one] at hh
  linarith
theorem qb8 {a : ℂ} {r : ℝ} (hr : r≤1/2) (ha : ‖a‖≤r)
    {σ : ℤ} (hσ : σ=1 ∨ σ= -1) :
    ‖(1-a)^σ-1‖≤2*r := by
  have hr0 : 0≤r := (norm_nonneg _).trans ha
  have hl := qdA ha
  have hn : 1-a≠0 := norm_pos_iff.mp (by linarith)
  obtain rfl | rfl := hσ
  · simpa only [zpow_one, sub_sub_cancel_left, norm_neg] using ha.trans (by linarith : r≤2*r)
  · rw [zpow_neg_one]
    have hid : (1-a)⁻¹-1=a/(1-a) := by field_simp; ring
    rw [hid, norm_div]
    apply (div_le_iff₀ (by linarith : 0<‖1-a‖)).mpr
    nlinarith
theorem qjK {a : ℂ} {r : ℝ} (hr : r≤1/2) (ha : ‖a‖≤r)
    {σ : ℤ} (hσ : σ=1 ∨ σ= -1) :
    ‖(1-a)^σ-1+(σ:ℂ)*a‖≤2*r^2 := by
  have hr0 : 0≤r := (norm_nonneg _).trans ha
  have hl := qdA ha
  have hn : 1-a≠0 := norm_pos_iff.mp (by linarith)
  obtain rfl | rfl := hσ
  · simp; positivity
  · simp only [zpow_neg_one, Int.cast_neg, Int.cast_one, neg_one_mul]
    have hid : (1-a)⁻¹-1+-a=a^2/(1-a) := by field_simp; ring
    rw [hid, norm_div, norm_pow]
    apply (div_le_iff₀ (by linarith : 0<‖1-a‖)).mpr
    nlinarith [sq_nonneg r, norm_nonneg a, sq_nonneg (r-‖a‖)]
noncomputable def qcb {ι : Type*} (s : Finset ι) (σ : ι → ℤ)
    (a : ι → ℂ) (ρ : ℝ) : ℂ :=
  (1+(ρ:ℂ)*(∑ i∈s, (σ i:ℂ)*a i))*(∏ i∈s, (1-a i)^(σ i))
theorem qiN {ι : Type*} (s : Finset ι) (σ : ι → ℤ)
    (a : ι → ℂ) {ρ r : ℝ} (hr0 : 0≤r) (hr : r≤1/2)
    (hρ0 : 0≤ρ) (hρ : ρ≤2) (hρ1 : |ρ-1|≤2*r)
    (hσ : ∀ i∈s, σ i=1 ∨ σ i= -1) (ha : ∀ i∈s, ‖a i‖≤r) :
    ‖qcb s σ a ρ-1‖ ≤
      ((1+s.card)*(4*(s.card:ℝ)^2*2^s.card+2*s.card)+2*s.card+2*(s.card:ℝ)^2)*r^2 := by
  classical
  let A : ℂ := ∑ i∈s, (σ i:ℂ)*a i
  let T : ℂ := ∏ i∈s, (1-a i)^(σ i)
  have hsig (i : ι) (hi : i∈s) : ‖(σ i:ℂ)‖=1 := by
    rcases hσ i hi with hh | hh <;> simp [hh]
  have hA : ‖A‖≤ s.card*r := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i∈s, r := 𝒨 fun i hi => by rw [norm_mul, hsig i hi, one_mul]; exact ha i hi
      _ = _ := by simp
  have he : ‖T-1+A‖≤(4*(s.card:ℝ)^2*2^s.card+2*s.card)*r^2 := by
    have hf : ∀ i∈s, ‖(1-a i)^(σ i)‖≤2 := by
      intro i hi
      have hh := qb8 hr (ha i hi) (hσ i hi)
      have hn := norm_sub_norm_le ((1-a i)^(σ i)) (1:ℂ)
      rw [norm_one] at hn
      linarith
    have hprod := qiM s (fun i => (1-a i)^(σ i)) (by positivity : 0≤2*r)
      hf (fun i hi => qb8 hr (ha i hi) (hσ i hi))
    have herr : ‖∑ i∈s, ((1-a i)^(σ i)-1+(σ i:ℂ)*a i)‖≤ s.card*(2*r^2) := by
      exact (norm_sum_le _ _).trans (by simpa using 𝒨 (fun i hi => qjK hr (ha i hi) (hσ i hi)))
    have hid : T-1+A = (T-1-(∑ i∈s, ((1-a i)^(σ i)-1)))+
        (∑ i∈s, ((1-a i)^(σ i)-1+(σ i:ℂ)*a i)) := by
      rw [𝒺]; dsimp [A]; ring
    rw [hid]
    exact (norm_add_le _ _).trans ((add_le_add hprod herr).trans (by ring_nf; rfl))
  have hP : ‖1+(ρ:ℂ)*A‖≤1+s.card := by
    calc
      _ ≤ 1+ρ*‖A‖ := by simpa only [norm_one, norm_mul, 𝓃, 𝒬, abs_of_nonneg hρ0] using norm_add_le (1:ℂ) ((ρ:ℂ)*A)
      _ ≤ 1+2*(s.card*r) := by gcongr
      _ ≤ 1+s.card := by nlinarith [𝒵 (α:=ℝ) s.card]
  have hid : qcb s σ a ρ-1 =
      (1+(ρ:ℂ)*A)*(T-1+A)+((ρ:ℂ)-1)*A-(ρ:ℂ)*A^2 := by dsimp [qcb, A, T]; ring
  rw [hid]
  calc
    _ ≤ ‖1+(ρ:ℂ)*A‖*‖T-1+A‖+‖(ρ:ℂ)-1‖*‖A‖+‖(ρ:ℂ)‖*‖A‖^2 := by
      have h1 := norm_sub_le ((1+(ρ:ℂ)*A)*(T-1+A)+((ρ:ℂ)-1)*A) ((ρ:ℂ)*A^2)
      have h2 := norm_add_le ((1+(ρ:ℂ)*A)*(T-1+A)) (((ρ:ℂ)-1)*A)
      simp only [norm_mul, norm_pow] at h1 h2
      linarith

    _ ≤ (1+s.card)*((4*(s.card:ℝ)^2*2^s.card+2*s.card)*r^2)+(2*r)*(s.card*r)+2*(s.card*r)^2 := by
      have hρn : ‖(ρ:ℂ)‖≤2 := by simpa only [𝓃, 𝒬, abs_of_nonneg hρ0] using hρ
      have hρd : ‖(ρ:ℂ)-1‖≤2*r := by exact_mod_cast hρ1
      gcongr
    _ = _ := by ring
theorem qgh {z : ℂ} (hz : z.re≤0) :
    ‖𝒴 z-1‖ ≤ ‖z‖ := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => 𝒴 ((t:ℂ)*z))
      (𝒴 ((t:ℂ)*z)*z) t := by
    simpa using ((𝔆.hasDerivAt (x := t)).mul_const z).cexp
  have hb (t : ℝ) (ht : t∈Set.Ico (0:ℝ) 1) :
      ‖𝒴 ((t:ℂ)*z)*z‖ ≤ ‖z‖ := by
    rw [norm_mul, 𝔋]
    have he : 𝒤 ((t:ℂ)*z).re ≤ 1 := by
      rw [𝖛]
      simpa only [𝓽, 𝔛, 𝔜, zero_mul, sub_zero]
        using mul_nonpos_of_nonneg_of_nonpos ht.1 hz
    exact mul_le_of_le_one_left (norm_nonneg z) he
  simpa only [𝕚, one_mul, 𝒸, zero_mul,
    Complex.exp_zero] using norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t _ => (hd t).hasDerivWithinAt) hb
noncomputable def qr {ι : Type*} (p : ℕ) (z : ι → ℂ) (S : Finset ι) : ℂ := 𝒴 (-(𝒜 p : ℂ)*(∑ i∈S, z i))
theorem qgw {ι : Type*} {p : ℕ} (hp : 1≤p)
    (z : ι → ℂ) (S : Finset ι) (hz : ∀ i∈S, 0≤(z i).re) :
    ‖qr p z S‖ ≤ 1 := by
  rw [qr, 𝔋, 𝖛]
  have hlog : 0≤𝒜 (p:ℝ) := 𝒪 (by exact_mod_cast hp)
  have hs : 0≤∑ i∈S, (z i).re := 𝒽 hz
  simpa only [𝓽, 𝕒, 𝔛, 𝕹, 𝔜, neg_zero, zero_mul, sub_zero, 𝔚]
    using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlog) hs
theorem qgx {ι : Type*} {p : ℕ} (hp : 1≤p)
    (z : ι → ℂ) (S : Finset ι) (hz : ∀ i∈S, 0≤(z i).re) :
    ‖qr p z S-1‖ ≤ 𝒜 p*(∑ i∈S, ‖z i‖) := by
  have hlog : 0≤𝒜 (p:ℝ) := 𝒪 (by exact_mod_cast hp)
  have hexp : (-(𝒜 p : ℂ)*(∑ i∈S, z i)).re≤0 := by
    have hs : 0≤∑ i∈S, (z i).re := 𝒽 hz
    simpa only [𝓽, 𝕒, 𝔛, 𝕹, 𝔜, neg_zero, zero_mul, sub_zero, 𝔚]
      using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlog) hs
  calc
    _ ≤ ‖-(𝒜 p : ℂ)*(∑ i∈S, z i)‖ := qgh hexp
    _ = 𝒜 p*‖∑ i∈S, z i‖ := by rw [norm_mul, norm_neg, 𝓃, 𝒬, abs_of_nonneg hlog]
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) hlog
@[simp] theorem qcD {ι : Type*} (p : ℕ) (S : Finset ι) :
    qr p (fun _ => (0:ℂ)) S = 1 := by simp [qr]
noncomputable def qbt {ι : Type*} (p δ : ℕ) (A : Finset (Finset ι)) (z : ι → ℂ) : ℂ :=
  1+((p:ℂ)-δ)⁻¹*(∑ S∈A, (-1:ℂ)^S.card*qr p z S)
noncomputable def qa1 {ι : Type*} (p δ : ℕ) (A B : Finset (Finset ι)) (z : ι → ℂ) : ℂ :=
  qbt p δ A z * ∏ S∈B, (1-(p:ℂ)⁻¹*qr p z S)^((-1:ℤ)^S.card)
theorem qdB (n : ℕ) : (-1:ℤ)^n=1 ∨ (-1:ℤ)^n= -1 := by
  rcases Nat.even_or_odd n with h | h
  · exact Or.inl h.neg_one_pow
  · exact Or.inr h.neg_one_pow
theorem qby {ι : Type*} {p : ℕ} (hp : 1≤p)
    (z : ι → ℂ) (S : Finset ι) (hz : ∀ i∈S, 0≤(z i).re) :
    ‖(p:ℂ)⁻¹*qr p z S‖ ≤ (p:ℝ)⁻¹ := by
  rw [norm_mul, norm_inv, 𝕓]
  exact mul_le_of_le_one_right (by positivity) (qgw hp z S hz)
theorem qe2 {p δ : ℕ} (hp : 2≤p) (hδ : δ≤1) :
    0<(p:ℝ)-δ ∧ ((p:ℝ)-δ)⁻¹≤2*(p:ℝ)⁻¹ ∧
      0≤(p:ℝ)/((p:ℝ)-δ) ∧ (p:ℝ)/((p:ℝ)-δ)≤2 ∧
        |(p:ℝ)/((p:ℝ)-δ)-1|≤2*(p:ℝ)⁻¹ := by
  have hpR : (2:ℝ)≤p := by exact_mod_cast hp
  have hdR : (δ:ℝ)≤1 := by exact_mod_cast hδ
  have hd0 : (0:ℝ)≤δ := by positivity
  have hp0 : (0:ℝ)<p := by linarith
  have hpd : (0:ℝ)<p-δ := by linarith
  refine ⟨hpd,?_,by positivity,?_,?_⟩
  · rw [inv_eq_one_div, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ hpd hp0).mpr
    linarith
  · exact (div_le_iff₀ hpd).mpr (by linarith)
  · have hid : (p:ℝ)/(p-δ)-1 = δ/(p-δ) := by field_simp; ring
    rw [hid, abs_of_nonneg (by positivity)]
    change (δ:ℝ)/((p:ℝ)-δ)≤2/(p:ℝ)
    apply (div_le_div_iff₀ hpd hp0).mpr
    nlinarith
theorem qmq {ι : Type*} {p δ : ℕ} (hp : 2≤p) (hδ : δ≤1)
    (A : Finset (Finset ι)) (z : ι → ℂ) :
    qa1 p δ A A z = qcb A
      (fun S => (-1:ℤ)^S.card) (fun S => (p:ℂ)⁻¹*qr p z S)
      ((p:ℝ)/((p:ℝ)-δ)) := by
  have hp0 : (p:ℂ)≠0 := by exact_mod_cast (by omega : p≠0)
  have hpd : (p:ℂ)-(δ:ℂ)≠0 := by exact_mod_cast (qe2 hp hδ).1.ne'
  unfold qa1 qbt qcb
  congr 1
  push_cast
  rw [𝒦, 𝒦]
  congr 1
  apply 𝒡 rfl
  intro S _
  field_simp
theorem qg2 {ι : Type*} {p δ : ℕ} (hp : 2≤p) (hδ : δ≤1)
    (A : Finset (Finset ι)) (z : ι → ℂ) (hz : ∀ S∈A, ∀ i∈S, 0≤(z i).re) :
    ‖qa1 p δ A A z-1‖ ≤
      ((1+A.card)*(4*(A.card:ℝ)^2*2^A.card+2*A.card)+2*A.card+2*(A.card:ℝ)^2)/(p:ℝ)^2 := by
  rw [qmq hp hδ]
  have hd := qe2 hp hδ
  have hr : (p:ℝ)⁻¹≤1/2 := by
    rw [inv_eq_one_div]
    apply (div_le_div_iff₀ (by exact_mod_cast (by omega : 0<p)) (by norm_num)).mpr
    have hh : (2:ℝ)≤p := by exact_mod_cast hp
    linarith
  simpa only [inv_pow, div_eq_mul_inv] using
    qiN A (fun S => (-1:ℤ)^S.card)
      (fun S => (p:ℂ)⁻¹*qr p z S) (by positivity) hr hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2
      (fun S _ => qdB S.card)
      (fun S hS => qby (by omega) z S (hz S hS))
theorem qk4 {a b : ℂ} (ha : ‖a‖≤1/2) (hb : ‖b‖≤1/2)
    {σ : ℤ} (hσ : σ=1 ∨ σ= -1) :
    ‖(1-a)^σ-(1-b)^σ‖≤4*‖a-b‖ := by
  have hla := qdA ha
  have hlb := qdA hb
  have hna : 1-a≠0 := norm_pos_iff.mp (by linarith)
  have hnb : 1-b≠0 := norm_pos_iff.mp (by linarith)
  obtain rfl | rfl := hσ
  · simp only [zpow_one]
    have hid : (1-a)-(1-b)= -(a-b) := by ring
    rw [hid, norm_neg]
    nlinarith [norm_nonneg (a-b)]
  · simp only [zpow_neg_one]
    have hid : (1-a)⁻¹-(1-b)⁻¹=(a-b)/((1-a)*(1-b)) := by field_simp; ring
    rw [hid, norm_div, norm_mul]
    have hp : 1/4≤‖1-a‖*‖1-b‖ := by nlinarith
    apply (div_le_iff₀ (by positivity : 0<‖1-a‖*‖1-b‖)).mpr
    nlinarith [norm_nonneg (a-b)]
theorem qcU {p : ℕ} (hp : 2≤p) : (p:ℝ)⁻¹≤1/2 := by
  rw [inv_eq_one_div]
  apply (div_le_div_iff₀ (by exact_mod_cast (by omega : 0<p)) (by norm_num)).mpr
  have hh : (2:ℝ)≤p := by exact_mod_cast hp
  linarith
theorem qk5 {ι : Type*} {p δ : ℕ} (hp : 2≤p) (hδ : δ≤1)
    (A : Finset (Finset ι)) (z : ι → ℂ) (hz : ∀ S∈A, ∀ i∈S, 0≤(z i).re) :
    ‖qbt p δ A z‖ ≤ 𝒤 (2*A.card*(p:ℝ)⁻¹) := by
  have hsum : ‖∑ S∈A, (-1:ℂ)^S.card*qr p z S‖≤A.card := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _S∈A, (1:ℝ) := 𝒨 fun S hS => by
        simpa only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          using qgw (by omega) z S (hz S hS)
      _ = _ := by simp
  have hd := qe2 hp hδ
  have hn : ‖((p:ℂ)-δ)⁻¹‖≤2*(p:ℝ)⁻¹ := by
    rw [norm_inv, ← 𝓀 p, ← 𝓀 δ,
      ← 𝔳, 𝓃, 𝒬, abs_of_pos hd.1]
    exact hd.2.1
  calc
    _ ≤ 1+‖((p:ℂ)-δ)⁻¹‖*‖∑ S∈A, (-1:ℂ)^S.card*qr p z S‖ := by
      simpa only [qbt, norm_one, norm_mul] using norm_add_le (1:ℂ)
        (((p:ℂ)-δ)⁻¹*(∑ S∈A, (-1:ℂ)^S.card*qr p z S))
    _ ≤ 1+(2*(p:ℝ)⁻¹)*A.card := by gcongr
    _ = 2*A.card*(p:ℝ)⁻¹+1 := by ring
    _ ≤ _ := 𝕛 _
theorem qk6 {ι : Type*} {p : ℕ} (hp : 2≤p)
    (B : Finset (Finset ι)) (z : ι → ℂ) (hz : ∀ S∈B, ∀ i∈S, 0≤(z i).re) :
    ‖∏ S∈B, (1-(p:ℂ)⁻¹*qr p z S)^((-1:ℤ)^S.card)‖ ≤ 𝒤 (2*B.card*(p:ℝ)⁻¹) := by
  have hb (S : Finset ι) (hS : S∈B) :
      ‖(1-(p:ℂ)⁻¹*qr p z S)^((-1:ℤ)^S.card)‖≤𝒤 (2*(p:ℝ)⁻¹) := by
    have hh := qb8 (qcU hp)
      (qby (by omega) z S (hz S hS)) (qdB S.card)
    have hn := norm_sub_norm_le ((1-(p:ℂ)⁻¹*qr p z S)^((-1:ℤ)^S.card)) (1:ℂ)
    rw [norm_one] at hn
    exact (show _ ≤ 2*(p:ℝ)⁻¹+1 by linarith).trans (𝕛 _)
  calc
    _ ≤ ∏ _S∈B, 𝒤 (2*(p:ℝ)⁻¹) := by
      rw [norm_prod]
      exact 𝓉 (fun _ _ => norm_nonneg _) hb
    _ = 𝒤 (2*B.card*(p:ℝ)⁻¹) := by
      rw [← 𝕐]
      congr 1
      simp only [𝓂, nsmul_eq_mul]
      ring
theorem qk7 {ι : Type*} {p δ : ℕ} (hp : 2≤p) (hδ : δ≤1)
    (A B : Finset (Finset ι)) (z : ι → ℂ) (hz : ∀ i, 0≤(z i).re) :
    ‖qa1 p δ A B z‖ ≤ 𝒤 (2*(A.card+B.card)*(p:ℝ)⁻¹) := by
  rw [qa1, norm_mul]
  calc
    _ ≤ 𝒤 (2*A.card*(p:ℝ)⁻¹)*𝒤 (2*B.card*(p:ℝ)⁻¹) :=
      mul_le_mul (qk5 hp hδ A z (fun _ _ i _ => hz i))
        (qk6 hp B z (fun _ _ i _ => hz i)) (norm_nonneg _) (𝓑 _).le
    _ = _ := by rw [← 𝕑]; congr 1; ring
theorem qkd {ι : Type*} [Fintype ι] {p δ : ℕ}
    (hp : 2≤p) (hδ : δ≤1) (A : Finset (Finset ι))
    (z : ι → ℂ) (hz : ∀ i, 0≤(z i).re) :
    ‖qbt p δ A z-qbt p δ A (fun _ => 0)‖ ≤
      2*A.card*(p:ℝ)⁻¹*𝒜 p*(∑ i, ‖z i‖) := by
  classical
  have hlog : 0≤𝒜 (p:ℝ) := 𝒪 (by exact_mod_cast (by omega : 1≤p))
  have hs (S : Finset ι) : ∑ i∈S, ‖z i‖≤∑ i, ‖z i‖ := 𝕥 (fun _ => norm_nonneg _)
  have he (S : Finset ι) : ‖qr p z S-1‖≤𝒜 p*(∑ i, ‖z i‖) :=
    (qgx (by omega) z S (fun i _ => hz i)).trans (mul_le_mul_of_nonneg_left (hs S) hlog)
  have hd := qe2 hp hδ
  have hn : ‖((p:ℂ)-δ)⁻¹‖≤2*(p:ℝ)⁻¹ := by
    rw [norm_inv, ← 𝓀 p, ← 𝓀 δ,
      ← 𝔳, 𝓃, 𝒬, abs_of_pos hd.1]
    exact hd.2.1
  have hid : qbt p δ A z-qbt p δ A (fun _ => 0) =
      ((p:ℂ)-δ)⁻¹*∑ S∈A, (-1:ℂ)^S.card*(qr p z S-1) := by
    simp only [qbt, qcD, mul_one, 𝓆, mul_sub]
    ring
  rw [hid, norm_mul]
  have hsum : ‖∑ S∈A, (-1:ℂ)^S.card*(qr p z S-1)‖≤
      A.card*(𝒜 p*(∑ i, ‖z i‖)) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _S∈A, 𝒜 p*(∑ i, ‖z i‖) := 𝒨 fun S _ => by
        simpa only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] using he S
      _ = _ := by simp
  calc
    _ ≤ (2*(p:ℝ)⁻¹)*(A.card*(𝒜 p*(∑ i, ‖z i‖))) := by gcongr
    _ = _ := by ring
theorem qke {ι : Type*} [Fintype ι] {p : ℕ}
    (hp : 2≤p) (B : Finset (Finset ι)) (z : ι → ℂ) (hz : ∀ i, 0≤(z i).re) :
    ‖(∏ S∈B, (1-(p:ℂ)⁻¹*qr p z S)^((-1:ℤ)^S.card)) -
      (∏ S∈B, (1-(p:ℂ)⁻¹)^((-1:ℤ)^S.card))‖ ≤ 𝒤 (2*B.card*(p:ℝ)⁻¹)*(4*B.card*(p:ℝ)⁻¹*𝒜 p*(∑ i, ‖z i‖)) := by
  classical
  have hlog : 0≤𝒜 (p:ℝ) := 𝒪 (by exact_mod_cast (by omega : 1≤p))
  have hs (S : Finset ι) : ∑ i∈S, ‖z i‖≤∑ i, ‖z i‖ := 𝕥 (fun _ => norm_nonneg _)
  have he (S : Finset ι) : ‖qr p z S-1‖≤𝒜 p*(∑ i, ‖z i‖) :=
    (qgx (by omega) z S (fun i _ => hz i)).trans (mul_le_mul_of_nonneg_left (hs S) hlog)
  have hbn (w : ι → ℂ) (hw : ∀ i, 0≤(w i).re) (S : Finset ι) :
      ‖(1-(p:ℂ)⁻¹*qr p w S)^((-1:ℤ)^S.card)‖≤𝒤 (2*(p:ℝ)⁻¹) := by
    have hh := qb8 (qcU hp)
      (qby (by omega) w S (fun i _ => hw i)) (qdB S.card)
    have hn := norm_sub_norm_le ((1-(p:ℂ)⁻¹*qr p w S)^((-1:ℤ)^S.card)) (1:ℂ)
    rw [norm_one] at hn
    exact (show _ ≤ 2*(p:ℝ)⁻¹+1 by linarith).trans (𝕛 _)
  have hg (S : Finset ι) : ‖(1-(p:ℂ)⁻¹)^((-1:ℤ)^S.card)‖≤𝒤 (2*(p:ℝ)⁻¹) := by
    simpa only [qcD, mul_one] using hbn (fun _ => 0) (by simp) S
  have hd (S : Finset ι) :
      ‖(1-(p:ℂ)⁻¹*qr p z S)^((-1:ℤ)^S.card)-(1-(p:ℂ)⁻¹)^((-1:ℤ)^S.card)‖≤
        4*(p:ℝ)⁻¹*𝒜 p*(∑ i, ‖z i‖) := by
    have ha := (qby (by omega : 1≤p) z S (fun i _ => hz i)).trans (qcU hp)
    have hb : ‖(p:ℂ)⁻¹‖≤1/2 := by simpa only [norm_inv, 𝕓] using qcU hp
    calc
      _ ≤ 4*‖(p:ℂ)⁻¹*qr p z S-(p:ℂ)⁻¹‖ := qk4 ha hb (qdB S.card)
      _ = 4*(p:ℝ)⁻¹*‖qr p z S-1‖ := by
        rw [← mul_sub_one, norm_mul, norm_inv, 𝕓, mul_assoc]
      _ ≤ 4*(p:ℝ)⁻¹*(𝒜 p*(∑ i, ‖z i‖)) := mul_le_mul_of_nonneg_left (he S) (by positivity)
      _ = _ := by ring
  have hh := qdS B
    (fun S => (1-(p:ℂ)⁻¹*qr p z S)^((-1:ℤ)^S.card))
    (fun S => (1-(p:ℂ)⁻¹)^((-1:ℤ)^S.card))
    (fun _ => 𝒤 (2*(p:ℝ)⁻¹)) (fun _ => 4*(p:ℝ)⁻¹*𝒜 p*(∑ i, ‖z i‖))
    (fun _ _ => 𝔅 (by positivity)) (fun S _ => hbn z hz S)
    (fun S _ => hg S) (fun S _ => hd S)
  have ht : ∏ _S∈B, 𝒤 (2*(p:ℝ)⁻¹)=𝒤 (2*B.card*(p:ℝ)⁻¹) := by
    rw [← 𝕐]
    congr 1
    simp only [𝓂, nsmul_eq_mul]
    ring
  rw [ht] at hh
  convert hh using 1
  simp only [𝓂, nsmul_eq_mul]
  ring
theorem qkf {ι : Type*} [Fintype ι] {p δ : ℕ}
    (hp : 2≤p) (hδ : δ≤1) (A B : Finset (Finset ι))
    (z : ι → ℂ) (hz : ∀ i, 0≤(z i).re) :
    ‖qa1 p δ A B z-qa1 p δ A B (fun _ => 0)‖ ≤ 𝒤 (2*(A.card+B.card)*(p:ℝ)⁻¹)*
        ((2*A.card+4*B.card)*(p:ℝ)⁻¹*𝒜 p*(∑ i, ‖z i‖)) := by
  let T := fun w : ι → ℂ => ∏ S∈B, (1-(p:ℂ)⁻¹*qr p w S)^((-1:ℤ)^S.card)
  have hT := qk6 hp B z (fun _ _ i _ => hz i)
  have hdT : ‖T z-T (fun _ => 0)‖≤ 𝒤 (2*B.card*(p:ℝ)⁻¹)*(4*B.card*(p:ℝ)⁻¹*𝒜 p*(∑ i, ‖z i‖)) := by
    simpa only [T, qcD, mul_one] using qke hp B z hz
  have hp0 := qk5 hp hδ A (fun _ => 0) (by simp)
  have hPd := qkd hp hδ A z hz
  have hlog : 0≤𝒜 (p:ℝ) := 𝒪 (by exact_mod_cast (by omega : 1≤p))
  have hAe : 1≤𝒤 (2*A.card*(p:ℝ)⁻¹) := 𝔅 (by positivity)
  have hid : qa1 p δ A B z-qa1 p δ A B (fun _ => 0) =
      (qbt p δ A z-qbt p δ A (fun _ => 0))*T z +
        qbt p δ A (fun _ => 0)*(T z-T (fun _ => 0)) := by dsimp [qa1, T]; ring
  rw [hid]
  calc
    _ ≤ ‖qbt p δ A z-qbt p δ A (fun _ => 0)‖*‖T z‖ +
        ‖qbt p δ A (fun _ => 0)‖*‖T z-T (fun _ => 0)‖ := by
      simpa only [norm_mul] using norm_add_le
        ((qbt p δ A z-qbt p δ A (fun _ => 0))*T z)
        (qbt p δ A (fun _ => 0)*(T z-T (fun _ => 0)))
    _ ≤ (2*A.card*(p:ℝ)⁻¹*𝒜 p*(∑ i, ‖z i‖))*𝒤 (2*B.card*(p:ℝ)⁻¹)+ 𝒤 (2*A.card*(p:ℝ)⁻¹)*(𝒤 (2*B.card*(p:ℝ)⁻¹)*
          (4*B.card*(p:ℝ)⁻¹*𝒜 p*(∑ i, ‖z i‖))) := by gcongr
    _ ≤ 𝒤 (2*A.card*(p:ℝ)⁻¹)*
        ((2*A.card*(p:ℝ)⁻¹*𝒜 p*(∑ i, ‖z i‖))*𝒤 (2*B.card*(p:ℝ)⁻¹))+ 𝒤 (2*A.card*(p:ℝ)⁻¹)*(𝒤 (2*B.card*(p:ℝ)⁻¹)*
          (4*B.card*(p:ℝ)⁻¹*𝒜 p*(∑ i, ‖z i‖))) := by
      have hnn : 0 ≤ (2*(A.card:ℝ)*(p:ℝ)⁻¹*𝒜 p*(∑ i, ‖z i‖))*𝒤 (2*B.card*(p:ℝ)⁻¹) := by positivity
      exact add_le_add (le_mul_of_one_le_left hnn hAe) le_rfl
    _ = _ := by
      rw [show 2*((A.card:ℝ)+B.card)*(p:ℝ)⁻¹=2*A.card*(p:ℝ)⁻¹+2*B.card*(p:ℝ)⁻¹ by ring, 𝕑]
      ring
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
noncomputable def qx {ι α : Type*} [Fintype ι] (b : ι → α)
    (R : Finset α) : Finset (Finset ι) := by
  classical
  exact R.biUnion fun r => qaI (𝒝.filter fun i => b i=r)
theorem qcJ {ι α : Type*} [Fintype ι] (b : ι → α)
    (R : Finset α) (S : Finset ι) :
    S∈qx b R ↔ S.Nonempty ∧ ∃ r∈R, ∀ i∈S, b i=r := by
  classical
  simp only [qx, 𝔹, qey]
  constructor
  · rintro ⟨r,hr,hS,hsub⟩
    exact ⟨hS,r,hr,fun i hi => (𝒞.mp (hsub hi)).2⟩
  · rintro ⟨hS,r,hr,hsub⟩
    exact ⟨r,hr,hS,fun i hi => 𝒞.mpr ⟨𝒥 _,hsub i hi⟩⟩
theorem qdn {ι α : Type*} [Fintype ι] (b : ι → α)
    {r s : α} (hrs : r≠s) :
    Disjoint (qaI (𝒝.filter fun i => b i=r))
      (qaI (𝒝.filter fun i => b i=s)) := by
  classical
  apply 𝖏.mpr
  intro S hSr hSs
  rcases qey.mp hSr with ⟨hS,hR⟩
  have hT := (qey.mp hSs).2
  rcases hS with ⟨i,hi⟩
  exact hrs ((𝒞.mp (hR hi)).2.symm.trans (𝒞.mp (hT hi)).2)
theorem qcL {ι α : Type*} [Fintype ι] (b : ι → α)
    (R : Finset α) (hR : ∀ r∈R, ∃ i, b i=r) :
    (∑ S∈qx b R, (-1:ℤ)^S.card) = -(R.card:ℤ) := by
  classical
  rw [qx, Finset.sum_biUnion]
  · have hs (r : α) (hr : r∈R) : (𝒝.filter fun i => b i=r).Nonempty := by
      rcases hR r hr with ⟨i,hi⟩
      exact ⟨i,𝒞.mpr ⟨𝒥 _,hi⟩⟩
    calc
      _ = ∑ _r∈R, (-1:ℤ) := 𝒡 rfl (fun r hr => qjJ (hs r hr))
      _ = _ := by simp
  · intro r _ s _ hrs
    exact qdn b hrs
theorem qH {ι α : Type*} [Fintype ι] [DecidableEq α] (b : ι → α)
    (S : Finset ι) :
    S∈qx b (𝒝.image b) ↔
      S.Nonempty ∧ ∀ i∈S, ∀ j∈S, b i=b j := by
  classical
  rw [qcJ]
  constructor
  · rintro ⟨hS,r,_,hb⟩
    exact ⟨hS,fun i hi j hj => (hb i hi).trans (hb j hj).symm⟩
  · rintro ⟨hS,hb⟩
    rcases hS with ⟨i,hi⟩
    exact ⟨⟨i,hi⟩,b i,𝔙 _ (𝒥 _),fun j hj => hb j hj i hi⟩
theorem qjL {ι α : Type*} [Fintype ι]
    (p δ : ℕ) (b : ι → α) (R : Finset α) (hR : ∀ r∈R, ∃ i, b i=r) :
    qbt p δ (qx b R) (fun _ => 0) =
      1-((p:ℂ)-δ)⁻¹*(R.card:ℂ) := by
  have hs : (∑ S∈qx b R, (-1:ℂ)^S.card) = -(R.card:ℂ) := by
    exact_mod_cast qcL b R hR
  simp only [qbt, qcD, mul_one, hs]
  ring
theorem qel {ι α β : Type*} [Fintype ι]
    (p δ : ℕ) (b : ι → α) (R : Finset α) (c : ι → β) (T : Finset β)
    (hR : ∀ r∈R, ∃ i, b i=r) (hT : ∀ t∈T, ∃ i, c i=t)
    (hp : 1-(p:ℂ)⁻¹≠0) :
    qa1 p δ (qx b R) (qx c T) (fun _ => 0) =
      (1-((p:ℂ)-δ)⁻¹*(R.card:ℂ))*(1-(p:ℂ)⁻¹)^(-(T.card:ℤ)) := by
  rw [qa1, qjL p δ b R hR]
  simp only [qcD, mul_one]
  rw [qkw _ _ hp, qcL c T hT]
noncomputable def qJ {ι : Type*} [Fintype ι] (b : ι → ℤ) : Finset (Finset ι) :=
  qx b (𝒝.image b)
noncomputable def qam {ι : Type*} [Fintype ι] (b : ι → ℤ) (p : ℕ) : Finset (Finset ι) :=
  qx (fun i => b i%(p:ℤ)) (𝒝.image fun i => b i%(p:ℤ))
noncomputable def qS {ι : Type*} [Fintype ι] (b : ι → ℤ) (p : ℕ) (a : ℤ) : Finset (Finset ι) :=
  qx (fun i => b i%(p:ℤ)) ((𝒝.image fun i => b i%(p:ℤ)).erase (a%(p:ℤ)))
theorem qcm {ι : Type*} [Fintype ι] (b : ι → ℤ) (p : ℕ) (a : ℤ) (S : Finset ι) :
    S∈qS b p a ↔ S.Nonempty ∧
      (∀ i∈S, ∀ j∈S, b i%(p:ℤ)=b j%(p:ℤ)) ∧ ∀ i∈S, b i%(p:ℤ)≠a%(p:ℤ) := by
  rw [qS, qcJ]
  constructor
  · rintro ⟨hS,r,hr,hb⟩
    exact ⟨hS,(fun i hi j hj => (hb i hi).trans (hb j hj).symm),fun i hi =>
      (hb i hi) ▸ (𝓵.mp hr).1⟩
  · rintro ⟨hS,hb,ha⟩
    rcases hS with ⟨i,hi⟩
    exact ⟨⟨i,hi⟩, b i%(p:ℤ),𝓵.mpr ⟨ha i hi, 𝔙 _ (𝒥 _)⟩,fun j hj => hb j hj i hi⟩
theorem qdT {ι : Type*} [Fintype ι] (b : ι → ℤ) (p : ℕ)
    (h : ∀ i j, b i%(p:ℤ)=b j%(p:ℤ) → b i=b j) : qam b p=qJ b := by
  apply Ĩ
  intro S
  constructor
  · intro hs
    rcases (qH (fun i => b i%(p:ℤ)) S).mp hs with ⟨hn,he⟩
    exact (qH b S).mpr ⟨hn,fun i hi j hj => h i j (he i hi j hj)⟩
  · intro hs
    rcases (qH b S).mp hs with ⟨hn,he⟩
    exact (qH (fun i => b i%(p:ℤ)) S).mpr
      ⟨hn,fun i hi j hj => congrArg (fun a => a%(p:ℤ)) (he i hi j hj)⟩
theorem qfH {ι : Type*} [Fintype ι] (b : ι → ℤ) (p : ℕ) (a : ℤ)
    (h : ∀ i j, b i%(p:ℤ)=b j%(p:ℤ) → b i=b j) (ha : ∀ i, b i%(p:ℤ)≠a%(p:ℤ)) :
    qS b p a=qJ b := by
  rw [qS]
  have hn : a%(p:ℤ)∉(𝒝.image fun i => b i%(p:ℤ)) := by
    intro hm
    rcases 𝒯.mp hm with ⟨i,_,hi⟩
    exact ha i hi
  rw [Finset.erase_eq_of_notMem hn]
  exact qdT b p h
theorem qcX {p : ℕ} (hp : 2≤p) : 1-(p:ℂ)⁻¹≠0 := by
  have hpR : (2:ℝ)≤p := by exact_mod_cast hp
  have hr : 1-(p:ℝ)⁻¹≠0 := by
    have := (inv_lt_one₀ (by linarith : 0<(p:ℝ))).mpr (by linarith : 1<(p:ℝ))
    linarith
  have hc : ((1-(p:ℝ)⁻¹:ℝ):ℂ)≠0 := by exact_mod_cast hr
  simpa using hc
theorem qlv {ι : Type*} [Fintype ι] (b : ι → ℤ) {p : ℕ} (hp : 2≤p) :
    qa1 p 0 (qam b p) (qJ b) (fun _ => 0) =
      (qR (𝒝.image b) p : ℂ) := by
  rw [qam, qJ, qel p 0 _ _ _ _
    (fun r hr => by rcases 𝒯.mp hr with ⟨i,_,hi⟩; exact ⟨i,hi⟩)
    (fun r hr => by rcases 𝒯.mp hr with ⟨i,_,hi⟩; exact ⟨i,hi⟩)
    (qcX hp)]
  simp only [𝖅, sub_zero, zpow_neg, zpow_natCast, qR, qax, 𝔺, 𝒷]
  push_cast
  simp only [div_eq_mul_inv]
  ring
theorem qkF (H : Finset ℤ) (p : ℕ) (a : ℤ) :
    qax (insert a H) p = ((H.image fun b => b%(p:ℤ)).erase (a%(p:ℤ))).card+1 := by
  unfold qax
  rw [Finset.image_insert]
  have h := Finset.card_erase_add_one (𝓘 (a%(p:ℤ))
    (H.image fun b => b%(p:ℤ)))
  simpa only [Finset.erase_insert_eq_erase] using h.symm
theorem qmb {ι : Type*} [Fintype ι] (b : ι → ℤ) (a : ℤ)
    (ha : ∀ i, b i≠a) {p : ℕ} (hp : 2≤p) :
    qa1 p 1 (qS b p a) (qJ b) (fun _ => 0) =
      (qR (insert a (𝒝.image b)) p : ℂ) := by
  have ha' : a∉𝒝.image b := by
    simpa only [𝒯, 𝒥, true_and, not_exists] using ha
  rw [qS, qJ, qel p 1 _ _ _ _
    (fun r hr => by
      rcases 𝒯.mp (𝓵.mp hr).2 with ⟨i,_,hi⟩
      exact ⟨i,hi⟩)
    (fun r hr => by rcases 𝒯.mp hr with ⟨i,_,hi⟩; exact ⟨i,hi⟩)
    (qcX hp)]
  have hp0 : (p:ℂ)≠0 := by exact_mod_cast (by omega : p≠0)
  have hp1 : (p:ℂ)-1≠0 := by
    intro he
    have hh : (p:ℂ)=1 := sub_eq_zero.mp he
    have : p=1 := by exact_mod_cast hh
    omega
  have hpinv := qcX hp
  simp only [𝓯, zpow_neg, zpow_natCast, qR,
    qkF, 𝔭 ha', 𝔺, 𝒷]
  push_cast
  rw [pow_succ]
  field_simp
  ring
theorem qa2 {ι : Type*} {f : ι → ℂ}
    (hf : Summable (fun i => ‖f i-1‖)) : Multipliable f := by
  simpa only [add_sub_cancel] using multipliable_one_add_of_summable hf
theorem qeF {ι : Type*} {f : ι → ℂ}
    (hf : Summable (fun i => ‖f i-1‖)) :
    ‖(∏' i, f i)-1‖≤𝒤 (∑' i, ‖f i-1‖)-1 := by
  have hm := qa2 hf
  apply le_of_tendsto ((hm.hasProd.sub_const 1).norm)
  filter_upwards [] with S
  calc
    _ ≤ 𝒤 (∑ i∈S, ‖f i-1‖)-1 := by
      simpa only [add_sub_cancel] using Finset.norm_prod_one_add_sub_one_le S (fun i => f i-1)
    _ ≤ _ := sub_le_sub_right (𝓡.mpr (hf.sum_le_tsum S (fun _ _ => norm_nonneg _))) 1
theorem qfV {ι : Type*} (S : Finset ι) {f : ι → ℂ}
    (hf : Summable (fun i => ‖f i-1‖)) :
    (∏' i, f i) = (∏ i∈S, f i)*(∏' i : {i // i∉S}, f i) := by
  classical
  have hs := qa2 (hf.subtype (fun i => i∈S))
  have ht := qa2 (hf.subtype (fun i => i∉S))
  have hh := hs.tprod_mul_tprod_compl ht
  rw [Finset.tprod_subtype'] at hh
  exact hh.symm
theorem qfW {ι : Type*} (S : Finset ι) {f : ι → ℂ}
    (hf : Summable (fun i => ‖f i-1‖)) :
    ‖(∏' i, f i)-(∏ i∈S, f i)‖ ≤
      ‖∏ i∈S, f i‖*(𝒤 (∑' i : {i // i∉S}, ‖f i-1‖)-1) := by
  rw [qfV S hf, ← mul_sub_one, norm_mul]
  exact mul_le_mul_of_nonneg_left
    (qeF (hf.subtype (fun i => i∉S))) (norm_nonneg _)
theorem qkg {ι : Type*} (S : Finset ι) {f g : ι → ℂ}
    (hf : Summable (fun i => ‖f i-1‖)) (hg : Summable (fun i => ‖g i-1‖))
    (B e : ι → ℝ) (hB : ∀ i∈S, 1≤B i)
    (hfn : ∀ i∈S, ‖f i‖≤B i) (hgn : ∀ i∈S, ‖g i‖≤B i)
    (he : ∀ i∈S, ‖f i-g i‖≤e i) :
    ‖(∏' i, f i)-(∏' i, g i)‖ ≤ (∏ i∈S, B i)*
      ((∑ i∈S, e i)+(𝒤 (∑' i : {i // i∉S}, ‖f i-1‖)-1)+
        (𝒤 (∑' i : {i // i∉S}, ‖g i-1‖)-1)) := by
  have hpf : ‖∏ i∈S, f i‖≤∏ i∈S, B i := by
    rw [norm_prod]
    exact 𝓉 (fun _ _ => norm_nonneg _) hfn
  have hpg : ‖∏ i∈S, g i‖≤∏ i∈S, B i := by
    rw [norm_prod]
    exact 𝓉 (fun _ _ => norm_nonneg _) hgn
  have hdf := qfW S hf
  have hdg := qfW S hg
  have hp := qdS S f g B e hB hfn hgn he
  have hfp : 0≤𝒤 (∑' i : {i // i∉S}, ‖f i-1‖)-1 :=
    sub_nonneg.mpr (𝔅 (tsum_nonneg fun _ => norm_nonneg _))
  have hgp : 0≤𝒤 (∑' i : {i // i∉S}, ‖g i-1‖)-1 :=
    sub_nonneg.mpr (𝔅 (tsum_nonneg fun _ => norm_nonneg _))
  have htri := norm_sub_le_norm_sub_add_norm_sub (∏' i, f i) (∏ i∈S, f i) (∏' i, g i)
  have htri' := norm_sub_le_norm_sub_add_norm_sub (∏ i∈S, f i) (∏ i∈S, g i) (∏' i, g i)
  rw [norm_sub_rev (∏ i∈S, g i)] at htri'
  calc
    _ ≤ ‖(∏' i, f i)-(∏ i∈S, f i)‖+‖(∏ i∈S, f i)-(∏ i∈S, g i)‖+
        ‖(∏' i, g i)-(∏ i∈S, g i)‖ := by linarith
    _ ≤ (∏ i∈S, B i)*(𝒤        (∑' i : {i // i∉S}, ‖f i-1‖)-1)+
        (∏ i∈S, B i)*(∑ i∈S, e i)+
        (∏ i∈S, B i)*(𝒤 (∑' i : {i // i∉S}, ‖g i-1‖)-1) := by
      exact add_le_add (add_le_add (hdf.trans (mul_le_mul_of_nonneg_right hpf hfp)) hp)
        (hdg.trans (mul_le_mul_of_nonneg_right hpg hgp))
    _ = _ := by ring
theorem qg3 {ι : Type*} (S : Finset ι) (n : ι → ℕ)
    (hn : 𝒢                  n) {y : ℕ} (hy : 0<y) (hl : ∀ i∈S, y<n i) :
    (∑ i∈S, (1:ℝ)/(n i:ℝ)^2) ≤ 1/(y:ℝ) := by
  classical
  rw [← 𝕉 (f := fun k : ℕ => (1:ℝ)/(k:ℝ)^2) (fun _ _ _ _ h => hn h)]
  apply qgW hy
  intro k hk
  rcases 𝒯.mp hk with ⟨i,hi,rfl⟩
  exact hl i hi
theorem qc7 {ι : Type*} (n : ι → ℕ)
    (hn : 𝒢 n) {y : ℕ} (hy : 0<y) (hl : ∀ i, y<n i)
    (f : ι → ℝ) {K : ℝ} (hK : 0≤K) (hf : ∀ i, 0≤f i)
    (hbound : ∀ i, f i≤K/(n i:ℝ)^2) :
    Summable f ∧ (∑' i, f i)≤K/(y:ℝ) := by
  have hh (S : Finset ι) : (∑ i∈S, f i)≤K/(y:ℝ) := by
    calc
      _ ≤ ∑ i∈S, K/(n i:ℝ)^2 := 𝒨 fun i _ => hbound i
      _ = K*(∑ i∈S, (1:ℝ)/(n i:ℝ)^2) := by rw [𝒦]; simp [div_eq_mul_inv]
      _ ≤ K*(1/(y:ℝ)) := mul_le_mul_of_nonneg_left
        (qg3 S n hn hy (fun i _ => hl i)) hK
      _ = _ := by ring
  exact ⟨summable_of_sum_le hf hh, Real.tsum_le_of_sum_le hf hh⟩
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
section FourierNormalization
open scoped FourierTransform SchwartzMap
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
noncomputable def qi2 : V ≃L[ℝ] V :=
  Units.mk0 ((2*Real.pi)⁻¹) (inv_ne_zero (by positivity)) • ContinuousLinearEquiv.refl ℝ V
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
@[simp] theorem qfv (u : V) :
    qi2 u = (2*Real.pi)⁻¹ • u := rfl
noncomputable def qaL (G : SchwartzMap V ℂ) : SchwartzMap V ℂ :=
  (((2*Real.pi)^Module.finrank ℝ V)⁻¹ : ℝ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ qi2 (𝓕⁻ G)
theorem qkh (G : SchwartzMap V ℂ) (v : V) :
    (∫ u : V, qaL G u * 𝒴 (-𝓛*(inner ℝ u v : ℂ))) = G v := by
  let A : ℝ := 2*Real.pi
  have hA : 0<A := by dsimp [A]; positivity
  let f := fun u : V => (𝓕⁻ G) u * 𝒴           (-𝓛        *((A*inner ℝ u v : ℝ):ℂ))
  have hscale : (∫ u : V, f (A⁻¹ • u)) = A^Module.finrank ℝ V • ∫ u : V, f u := by
    simpa only [inv_pow, inv_inv] using Measure.integral_comp_smul_of_nonneg volume f A⁻¹ (hR:= (inv_pos.mpr hA).le)
  have hinv : (∫ u : V, f u) = G v := by
    have hh := congrArg (fun H : SchwartzMap V ℂ => H v) (FourierTransform.fourier_fourierInv_eq (F := SchwartzMap V ℂ) G)
    rw [SchwartzMap.fourier_coe, Real.fourier_eq'] at hh
    convert hh using 1
    apply integral_congr_ae
    filter_upwards [] with u
    dsimp only [f, A]
    rw [smul_eq_mul, mul_comm]
    congr 2
    push_cast
    ring_nf
  calc
    _ = ∫ u : V, (A^Module.finrank ℝ V)⁻¹ • f (A⁻¹ • u) := by
      apply integral_congr_ae
      filter_upwards [] with u
      simp only [qaL, smul_apply,
        SchwartzMap.compCLMOfContinuousLinearEquiv_apply, 𝓈,
        qfv]
      dsimp only [f, A]
      rw [real_inner_smul_left]
      have ht : 2*Real.pi*((2*Real.pi)⁻¹*inner ℝ u v) = inner ℝ u v := by field_simp
      rw [ht]
      simp only [𝕁, mul_assoc]
    _ = (A^Module.finrank ℝ V)⁻¹ • ∫ u : V, f (A⁻¹ • u) := integral_smul _ _
    _ = (A^Module.finrank ℝ V)⁻¹ • (A^Module.finrank ℝ V • G v) := by rw [hscale, hinv]
    _ = G v := by rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hA.ne'), one_smul]
noncomputable def qdC (ℓ : V →L[ℝ] ℝ) (F : V → ℂ)
    (hF : HasCompactSupport F) (hFs : ContDiff ℝ ∞ F) : SchwartzMap V ℂ :=
  (show HasCompactSupport (fun v => 𝒴 (ℓ v : ℂ)*F v) from hF.mul_left).toSchwartzMap
    (((𝔆.contDiff.comp ℓ.contDiff).cexp).mul hFs)
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
@[simp] theorem qgy (ℓ : V →L[ℝ] ℝ) (F : V → ℂ)
    (hF : HasCompactSupport F) (hFs : ContDiff ℝ ∞ F) (v : V) :
    qdC ℓ F hF hFs v = 𝒴 (ℓ v : ℂ)*F v := rfl
noncomputable def qq (ℓ : V →L[ℝ] ℝ) (F : V → ℂ)
    (hF : HasCompactSupport F) (hFs : ContDiff ℝ ∞ F) : SchwartzMap V ℂ :=
  qaL (qdC ℓ F hF hFs)
theorem qdt (ℓ : V →L[ℝ] ℝ) (F : V → ℂ)
    (hF : HasCompactSupport F) (hFs : ContDiff ℝ ∞ F) (v : V) :
    (∫ u : V, qq ℓ F hF hFs u * 𝒴 (-(ℓ v : ℂ)-𝓛*(inner ℝ u v : ℂ))) = F v := by
  calc
    _ = 𝒴 (-(ℓ v : ℂ)) *
        ∫ u : V, qq ℓ F hF hFs u * 𝒴 (-𝓛*(inner ℝ u v : ℂ)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with u
      rw [sub_eq_add_neg, 𝕶]
      ring_nf
    _ = 𝒴 (-(ℓ v : ℂ)) * (𝒴 (ℓ v : ℂ)*F v) := by
      rw [qq, qkh, qgy]
    _ = F v := by rw [← mul_assoc, ← 𝕶]; simp
end FourierNormalization
def qaK (y : ℕ) : Finset 𝒠          := (𝓢            y).subtype 𝒳        
@[simp] theorem qdD (y : ℕ) (p : 𝒠) :
    p∈qaK y ↔ (p:ℕ)≤y := by
  exact (𝕝 (p := 𝒳) (s := 𝓢 y) (a := p)).trans
    (by rw [𝓹]; exact and_iff_left p.property)
noncomputable def qav {ι : Type*} (δ : ℕ) (A : ℕ → Finset (Finset ι))
    (B : Finset (Finset ι)) (z : ι → ℂ) : ℂ :=
  ∏' p : 𝒠, qa1 p δ (A p) B z
noncomputable def qM (m : ℕ) : ℝ :=
  (1+m)*(4*(m:ℝ)^2*2^m+2*m)+2*m+2*(m:ℝ)^2
theorem qbp (m : ℕ) : 0≤qM m := by
  unfold qM
  positivity
theorem qcK {ι : Type*} {δ : ℕ} (hδ : δ≤1)
    (A : ℕ → Finset (Finset ι)) (B : Finset (Finset ι))
    (z : ι → ℂ) (hz : ∀ i, 0≤(z i).re) {y : ℕ} (hy : 0<y)
    (hgen : ∀ p : 𝒠, y<(p:ℕ) → A p=B) :
    Summable (fun p : 𝒠 => ‖qa1 p δ (A p) B z-1‖) := by
  apply (qaK y).summable_compl_iff.mp
  apply (qc7
    (fun p : {p : 𝒠 // p∉qaK y} => (p.val:ℕ))
    (fun _ _ he => Subtype.ext (Subtype.ext he)) hy
    (fun p => by have := p.property; simp only [qdD, not_le] at this; exact this)
    (fun p => ‖qa1 p.val δ (A p.val) B z-1‖)
    (qbp B.card) (fun _ => norm_nonneg _) ?_).1
  intro p
  have hp : y<(p.val:ℕ) := by
    have := p.property
    simpa only [qdD, not_le] using this
  rw [hgen p.val hp]
  exact qg2 p.val.property.two_le hδ B z (fun _ _ i _ => hz i)
theorem qg4 {ι : Type*} {δ : ℕ} (hδ : δ≤1)
    (A : ℕ → Finset (Finset ι)) (B : Finset (Finset ι))
    (z : ι → ℂ) (hz : ∀ i, 0≤(z i).re) {y : ℕ} (hy : 0<y)
    (hgen : ∀ p : 𝒠, y<(p:ℕ) → A p=B) :
    (∑' p : {p : 𝒠 // p∉qaK y}, ‖qa1 p.val δ (A p.val) B z-1‖) ≤
      qM B.card/(y:ℝ) := by
  apply (qc7
    (fun p : {p : 𝒠 // p∉qaK y} => (p.val:ℕ))
    (fun _ _ he => Subtype.ext (Subtype.ext he)) hy
    (fun p => by have := p.property; simp only [qdD, not_le] at this; exact this)
    (fun p => ‖qa1 p.val δ (A p.val) B z-1‖)
    (qbp B.card) (fun _ => norm_nonneg _) ?_).2
  intro p
  have hp : y<(p.val:ℕ) := by
    have := p.property
    simpa only [qdD, not_le] using this
  rw [hgen p.val hp]
  exact qg2 p.val.property.two_le hδ B z (fun _ _ i _ => hz i)
noncomputable def qC (y : ℕ) : ℝ :=
  ∑ p∈qaK y, (p:ℝ)⁻¹
theorem qkG {ι : Type*} [Fintype ι] {δ : ℕ} (hδ : δ≤1)
    (A : ℕ → Finset (Finset ι)) (B : Finset (Finset ι))
    (z : ι → ℂ) (hz : ∀ i, 0≤(z i).re) {y R : ℕ} (hy : 2≤y)
    (hA : ∀ p : 𝒠, (A p).card≤R) (hB : B.card≤R)
    (hgen : ∀ p : 𝒠, y<(p:ℕ) → A p=B) :
    ‖qav δ A B z-qav δ A B (fun _ => 0)‖ ≤ 𝒤 (4*R*qC y)*
        (𝒤 (2*R)*6*R*𝒜 y*(∑ i, ‖z i‖)*qC y+
          2*(𝒤 (qM B.card/(y:ℝ))-1)) := by
  let Z : ℝ := ∑ i, ‖z i‖
  have hZ : 0≤Z := 𝒽 fun _ _ => norm_nonneg _
  have hy0 : 0<y := by omega
  have hyR : (0:ℝ)<y := by exact_mod_cast hy0
  have hly : 0≤𝒜        (y:ℝ) := 𝒪               (by exact_mod_cast (by omega : 1≤y))
  have hf := qcK hδ A B z hz hy0 hgen
  have hg := qcK hδ A B (fun _ => 0) (by simp) hy0 hgen
  let b : 𝒠 → ℝ := fun p => 𝒤 (4*R*(p:ℝ)⁻¹)
  let e : 𝒠 → ℝ := fun p => 𝒤 (2*R)*6*R*𝒜 y*Z*(p:ℝ)⁻¹
  have hbn (p : 𝒠) : 1≤b p := 𝔅 (by positivity)
  have hnorm (w : ι → ℂ) (hw : ∀ i, 0≤(w i).re) (p : 𝒠) :
      ‖qa1 p δ (A p) B w‖≤b p := by
    apply (qk7 p.property.two_le hδ (A p) B w hw).trans
    apply 𝓡.mpr
    have haR : ((A p).card:ℝ)≤R := by exact_mod_cast hA p
    have hbR : (B.card:ℝ)≤R := by exact_mod_cast hB
    have hp0 : 0≤(p:ℝ)⁻¹ := by positivity
    nlinarith
  have hd (p : 𝒠         ) (hp : p∈qaK y) :
      ‖qa1 p δ (A p) B z-qa1 p δ (A p) B (fun _ => 0)‖≤e p := by
    have haR : ((A p).card:ℝ)≤R := by exact_mod_cast hA p
    have hbR : (B.card:ℝ)≤R := by exact_mod_cast hB
    have hp0 : (0:ℝ)<p := by exact_mod_cast p.property.pos
    have hpl : 0≤𝒜        (p:ℝ) := 𝒪               (by exact_mod_cast p.property.one_le)
    have hpu : 𝒜        (p:ℝ)≤𝒜        (y:ℝ) := 𝓔               hp0 (by exact_mod_cast (qdD y p).mp hp)
    have hp2 : (p:ℝ)⁻¹≤1/2 := qcU p.property.two_le
    have hpe : 2*((A p).card+B.card)*(p:ℝ)⁻¹≤2*R := by
      nlinarith [mul_nonneg (by positivity : (0:ℝ)≤R) (sub_nonneg.mpr hp2),
        mul_nonneg (show 0≤(p:ℝ)⁻¹ by positivity) (show (0:ℝ)≤2*R-((A p).card+B.card) by linarith)]
    have hpc : (2*(A p).card+4*B.card:ℝ)≤6*R := by linarith
    calc
      _ ≤ 𝒤 (2*((A p).card+B.card)*(p:ℝ)⁻¹)*
          ((2*(A p).card+4*B.card)*(p:ℝ)⁻¹*𝒜 p*Z) :=
        qkf p.property.two_le hδ (A p) B z hz
      _ ≤ 𝒤 (2*R)*((6*R)*(p:ℝ)⁻¹*𝒜 y*Z) := by gcongr
      _ = e p := by dsimp only [e]; ring
  have hh := qkg (qaK y) hf hg b e
    (fun p _ => hbn p) (fun p _ => hnorm z hz p)
    (fun p _ => hnorm (fun _ => 0) (by simp) p) hd
  have hbprod : (∏ p∈qaK y, b p) = 𝒤 (4*R*qC y) := by
    dsimp only [b, qC]
    rw [← 𝕐, 𝒦]
  have hesum : (∑ p∈qaK y, e p) = 𝒤 (2*R)*6*R*𝒜 y*Z*qC y := by
    simp only [e, qC, 𝒦]
  have htf := qg4 hδ A B z hz hy0 hgen
  have htg := qg4 hδ A B (fun _ => 0) (by simp) hy0 hgen
  rw [hbprod, hesum] at hh
  calc
    _ ≤ 𝒤 (4*R*qC y)*
        (𝒤 (2*R)*6*R*𝒜 y*Z*qC y+
          (𝒤 (qM B.card/(y:ℝ))-1)+
          (𝒤 (qM B.card/(y:ℝ))-1)) := by
      apply hh.trans
      gcongr
    _ = _ := by dsimp only [Z]; ring
theorem qdH {a b : ℤ} {D p : ℕ}
    (ha : a.natAbs≤D) (hb : b.natAbs≤D) (hp : 2*D<p)
    (hab : a%(p:ℤ)=b%(p:ℤ)) : a=b := by
  have hd : (p:ℤ)∣a-b := 𝕏
    (𝔓.mp hab)
  have hdN : p∣(a-b).natAbs := by
    simpa only [𝔄] using 𝕖.mpr hd
  have hlt : (a-b).natAbs<p := by have := Č a b; omega
  exact sub_eq_zero.mp (ă.mp (𝖆 hdN hlt))
theorem qg5 {ι : Type*} [Fintype ι] (b : ι → ℤ)
    {D p : ℕ} (hb : ∀ i, (b i).natAbs≤D) (hp : 2*D<p) :
    qam b p=qJ b :=
  qdT b p (fun i j he => qdH (hb i) (hb j) hp he)
theorem qe3 {ι : Type*} [Fintype ι] (b : ι → ℤ)
    (a : ℤ) (ha : ∀ i, b i≠a) {D p : ℕ} (hb : ∀ i, (b i).natAbs≤D)
    (haD : a.natAbs≤D) (hp : 2*D<p) :
    qS b p a=qJ b :=
  qfH b p a
    (fun i j he => qdH (hb i) (hb j) hp he)
    (fun i he => ha i (qdH (hb i) haD hp he))
theorem qcY {ι : Type*} [Fintype ι] (S : Finset (Finset ι)) :
    S.card≤2^𝒣 ι := by
  classical
  simpa only [ń] using 𝕙 S
theorem qea (H : Finset ℤ) :
    HasProd (fun p : 𝒠 => (qR H p : ℂ)) (qay H : ℂ) := by
  exact (qii H).hasProd.map ň.toMonoidHom
    𝓺
theorem qjh {ι : Type*} [Fintype ι] (b : ι → ℤ) :
    qav 0 (qam b) (qJ b) (fun _ => 0) =
      (qay (𝒝.image b) : ℂ) := by
  rw [qav]
  exact ((qea _).congr_fun fun p =>
    qlv b p.property.two_le).tprod_eq
theorem qki {ι : Type*} [Fintype ι] (b : ι → ℤ) (a : ℤ)
    (ha : ∀ i, b i≠a) :
    qav 1 (fun p => qS b p a) (qJ b) (fun _ => 0) =
      (qay (insert a (𝒝.image b)) : ℂ) := by
  rw [qav]
  exact ((qea _).congr_fun fun p =>
    qmb b a ha p.property.two_le).tprod_eq
theorem qmc {ι : Type*} {p : ℕ} (hp : 0<p)
    (z : ι → ℂ) (S : Finset ι) :
    (p:ℂ)^(-(1+∑ i∈S, z i)) = (p:ℂ)⁻¹*qr p z S := by
  have hp0 : (p:ℂ)≠0 := by exact_mod_cast hp.ne'
  rw [Complex.cpow_def_of_ne_zero hp0, ← 𝕗]
  rw [show (𝒜        p : ℂ)*(-(1+∑ i∈S, z i)) =
    -(𝒜 p : ℂ)+(-(𝒜 p : ℂ)*(∑ i∈S, z i)) by ring, 𝕶, Complex.exp_neg, 𝕗, Complex.exp_log hp0]
  simp only [qr, 𝕗]
noncomputable def qb4 {ι : Type*} (B : Finset (Finset ι)) (z : ι → ℂ) : ℂ :=
  ∏ S∈B, riemannZeta (1+∑ i∈S, z i)^((-1:ℤ)^S.card)
theorem qjM {ι : Type*} (B : Finset (Finset ι)) (z : ι → ℂ)
    (hB : ∀ S∈B, S.Nonempty) (hz : ∀ i, 0<(z i).re) :
    HasProd (fun p : 𝒠 =>
      ∏ S∈B, (1-(p:ℂ)⁻¹*qr p z S)^(-((-1:ℤ)^S.card)))
      (qb4 B z) := by
  apply hasProd_prod
  intro S hS
  have hs : 1<(1+∑ i∈S, z i).re := by
    simp only [ą, ņ, 𝔚]
    exact lt_add_of_pos_right _ (Finset.sum_pos (fun i _ => hz i) (hB S hS))
  have he := riemannZeta_eulerProduct_hasProd hs
  have hc (p : 𝒠) : (p:ℂ)^(-(1+∑ i∈S, z i)) =
      (p:ℂ)⁻¹*qr p z S := qmc p.property.pos z S
  rcases qdB S.card with hp | hn
  · simpa only [hp, zpow_neg_one, zpow_one, hc] using he
  · have he' := he.inv₀ (riemannZeta_ne_zero_of_one_lt_re hs)
    simpa only [hn, neg_neg, zpow_one, zpow_neg_one, inv_inv, hc] using he'
theorem qji {ι : Type*} {p : ℕ} (hp : 2≤p)
    (z : ι → ℂ) (S : Finset ι) (hz : ∀ i∈S, 0≤(z i).re) :
    1-(p:ℂ)⁻¹*qr p z S ≠ 0 := by
  have hpR : (1:ℝ)<p := by exact_mod_cast (by omega : 1<p)
  have hb := (qby (by omega) z S hz).trans_lt
    ((inv_lt_one₀ (by positivity : (0:ℝ)<p)).mpr hpR)
  intro he
  rw [← sub_eq_zero.mp he, norm_one] at hb
  exact hb.false
theorem qlw {ι : Type*} {p : ℕ} (hp : 2≤p) (δ : ℕ)
    (A B : Finset (Finset ι)) (z : ι → ℂ) (hz : ∀ i, 0≤(z i).re) :
    qbt p δ A z = qa1 p δ A B z *
      ∏ S∈B, (1-(p:ℂ)⁻¹*qr p z S)^(-((-1:ℤ)^S.card)) := by
  rw [qa1, mul_assoc, ← 𝓒]
  have he : (∏ S∈B, (1-(p:ℂ)⁻¹*qr p z S)^((-1:ℤ)^S.card) *
      (1-(p:ℂ)⁻¹*qr p z S)^(-((-1:ℤ)^S.card))) = 1 := by
    apply Finset.prod_eq_one
    intro S _
    rw [← zpow_add₀ (qji hp z S (fun i _ => hz i)), add_neg_cancel,
      zpow_zero]
  rw [he, mul_one]
theorem qmR {ι : Type*} (δ : ℕ)
    (A : ℕ → Finset (Finset ι)) (B : Finset (Finset ι)) (z : ι → ℂ)
    (hB : ∀ S∈B, S.Nonempty) (hz : ∀ i, 0<(z i).re) {H : ℂ}
    (hH : HasProd (fun p : 𝒠 => qa1 p δ (A p) B z) H) :
    HasProd (fun p : 𝒠 => qbt p δ (A p) z) (H*qb4 B z) := by
  exact (hH.mul (qjM B z hB hz)).congr_fun fun p =>
    qlw p.property.two_le δ (A p) B z (fun i => (hz i).le)
abbrev q4 {κ : Type*} (A : κ → Type*) :=
  Σ P : Finset κ, (p : P) → A p
noncomputable def qaS {κ : Type*} {A : κ → Type*}
    (w : (p : κ) → A p → ℂ) (c : q4 A) : ℂ :=
  ∏ p : c.1, w p (c.2 p)
noncomputable def qaT {κ : Type*} [DecidableEq κ] {A : κ → Type*} [∀ p, Fintype (A p)]
    (w : (p : κ) → A p → ℂ) (p : κ) : ℝ := ∑ a, ‖w p a‖
theorem qbw {κ : Type*} [DecidableEq κ] {A : κ → Type*} [∀ p, Fintype (A p)]
    (w : (p : κ) → A p → ℂ) (p : κ) : 0≤qaT w p := 𝒽 fun _ _ => norm_nonneg _
theorem qg6 {κ : Type*} [DecidableEq κ] {A : κ → Type*} [∀ p, Fintype (A p)]
    (w : (p : κ) → A p → ℂ) (P : Finset κ) :
    (∑ c : (p : P) → A p, ‖qaS w ⟨P,c⟩‖) = ∏ p∈P, qaT w p := by
  classical
  simp only [qaS, norm_prod, qaT]
  rw [← 𝕫 (fun (p : P) (a : A p) => ‖w p a‖)]
  exact 𝔩 P (fun p => ∑ a, ‖w p a‖)
theorem qmO {κ : Type*} [DecidableEq κ] {A : κ → Type*} [∀ p, Fintype (A p)]
    (w : (p : κ) → A p → ℂ) (P : Finset κ) :
    (∑ c : (p : P) → A p, qaS w ⟨P,c⟩) = ∏ p∈P, ∑ a, w p a := by
  classical
  simp only [qaS]
  rw [← 𝕫 (fun (p : P) (a : A p) => w p a)]
  exact 𝔩 P (fun p => ∑ a, w p a)
theorem qcZ {κ : Type*} [DecidableEq κ] {A : κ → Type*} [∀ p, Fintype (A p)]
    (w : (p : κ) → A p → ℂ) (hw : Summable (qaT w)) :
    Summable (fun c : q4 A => ‖qaS w c‖) := by
  classical
  apply (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
  refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  simp_rw [tsum_fintype, qg6]
  exact summable_finsetProd_of_summable_nonneg (qbw w) hw
theorem qlx {κ : Type*} [DecidableEq κ] {A : κ → Type*} [∀ p, Fintype (A p)]
    (w : (p : κ) → A p → ℂ) (hw : Summable (qaT w)) :
    HasProd (fun p => 1+∑ a, w p a) (∑' c : q4 A, qaS w c) := by
  classical
  have hs := (qcZ w hw).of_norm
  apply hasProd_one_add_of_hasSum_prod
  exact hs.hasSum.sigma fun P => by
    simpa only [qmO] using
      hasSum_fintype (fun c : (p : P) → A p => qaS w ⟨P,c⟩)
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
theorem qjj {κ : Type*} [DecidableEq κ] {A : κ → Type*} [∀ p, Fintype (A p)]
    (w : (p : κ) → A p → ℂ) (hw : Summable (qaT w)) :
    (∑' c : q4 A, ‖qaS w c‖) ≤ 𝒤 (∑' p, qaT w p) := by
  classical
  have hc := qcZ w hw
  rw [hc.tsum_sigma]
  simp_rw [tsum_fintype, qg6]
  have hs := summable_finsetProd_of_summable_nonneg (qbw w) hw
  apply hs.tsum_le_of_sum_le
  intro T
  calc
    _ ≤ ∑ s∈(T.biUnion id).powerset, ∏ p∈s, qaT w p := 𝒼 (fun s hs => 𝔰.mpr
        (Finset.subset_biUnion_of_mem id hs))
        (fun s _ _ => 𝖘 fun _ _ => qbw w _)
    _ = ∏ p∈T.biUnion id, (1+qaT w p) := (Finset.prod_one_add _).symm
    _ ≤ 𝒤 (∑ p∈T.biUnion id, qaT w p) :=
      Real.prod_one_add_le_exp_sum _ (qbw w)
    _ ≤ _ := 𝓡.mpr (hw.sum_le_tsum _ fun p _ => qbw w p)
theorem qiO {ι : Type*} {p : ℕ} (hp : 1≤p)
    (z : ι → ℂ) (S : Finset ι) (hS : S.Nonempty) {ε : ℝ} (hε : 0≤ε)
    (hz : ∀ i∈S, ε≤(z i).re) :
    ‖qr p z S‖ ≤ (p:ℝ)^(-ε) := by
  have hpR : (0:ℝ)<p := by exact_mod_cast (by omega : 0<p)
  have hl : 0≤𝒜 (p:ℝ) := 𝒪 (by exact_mod_cast hp)
  obtain ⟨i,hi⟩ := hS
  have hs : ε≤∑ j∈S, (z j).re := (hz i hi).trans
    (𝔨 (fun j hj => hε.trans (hz j hj)) hi)
  rw [qr, 𝔋, 𝓼 hpR]
  apply 𝓡.mpr
  simp only [𝓽, 𝕒, 𝔛, 𝕹, 𝔜, neg_zero, zero_mul, sub_zero, 𝔚]
  nlinarith
noncomputable def qcV {ι : Type*} (δ : ℕ) (z : ι → ℂ)
    (p : 𝒠) (S : Finset ι) : ℂ :=
  ((p:ℂ)-δ)⁻¹*((-1:ℂ)^S.card*qr p z S)
theorem qhT {ι : Type*} {δ : ℕ} (hδ : δ≤1)
    (z : ι → ℂ) (p : 𝒠) (S : Finset ι) (hS : S.Nonempty)
    {ε : ℝ} (hε : 0≤ε) (hz : ∀ i∈S, ε≤(z i).re) :
    ‖qcV δ z p S‖ ≤ 2/(p:ℝ)^(1+ε) := by
  have hd := qe2 p.property.two_le hδ
  have he' : ‖(p:ℂ)-δ‖ = (p:ℝ)-δ := by
    have h := Complex.norm_of_nonneg hd.1.le
    simpa using h
  have hp0 : (0:ℝ)<p := by exact_mod_cast p.property.pos
  calc
    _ = ((p:ℝ)-δ)⁻¹*‖qr p z S‖ := by
      simp only [qcV, norm_mul, norm_inv, he', norm_pow, norm_neg,
        norm_one, one_pow, one_mul]
    _ ≤ (2*(p:ℝ)⁻¹)*(p:ℝ)^(-ε) :=
      mul_le_mul hd.2.1 (qiO p.property.one_le z S hS hε hz)
        (norm_nonneg _) (by positivity)
    _ = _ := by rw [𝔫 hp0.le, 𝔇 hp0, 𝓩]; field_simp
theorem qhU {s : ℝ} (hs : 1<s) :
    (∑' p : 𝒠         , 1/(p:ℝ)^s) ≤ 𝒜        (riemannZeta (s:ℂ)).re := by
  have hsum : Summable (fun n : ℕ => 𝒧 n / ((n:ℝ)^s*𝒜 n)) :=
    (𝓬.mpr hs).of_nonneg_of_le
      (qca s) (qg1 s)
  have hprime := (𝓬.mpr hs).comp_injective
    (fun p q : 𝒠 => Subtype.ext)
  have he (p : 𝒠) :
      𝒧 (p:ℕ)/((p:ℝ)^s*𝒜 (p:ℝ)) = 1/(p:ℝ)^s := by
    have hl : 𝒜 (p:ℝ)≠0 := (𝔍 (by exact_mod_cast p.property.one_lt)).ne'
    rw [𝓻 p.property]
    field_simp
  rw [log_riemannZeta_eq hs]
  apply hprime.tsum_le_tsum_of_inj (fun p : 𝒠 => (p:ℕ)) (fun _ _ => Subtype.ext)
    (fun n _ => qca s n) (fun p => (he p).symm.le) hsum
noncomputable def qbq {ι : Type*} (δ : ℕ) (A : ℕ → Finset (Finset ι))
    (z : ι → ℂ) (p : 𝒠) (S : {S // S∈A p}) : ℂ := qcV δ z p S
theorem qem {ι : Type*} {δ R : ℕ} (hδ : δ≤1)
    (A : ℕ → Finset (Finset ι)) (z : ι → ℂ) {ε : ℝ} (hε : 0≤ε)
    (hA : ∀ p : 𝒠, ∀ S∈A p, S.Nonempty)
    (hR : ∀ p : 𝒠, (A p).card≤R) (hz : ∀ i, ε≤(z i).re) (p : 𝒠) :
    qaT (qbq δ A z) p ≤ (2*R)/(p:ℝ)^(1+ε) := by
  classical
  have hb : ∀ S : {S // S∈A p}, ‖qbq δ A z p S‖ ≤ 2/(p:ℝ)^(1+ε) :=
    fun S => qhT hδ z p S (hA p S S.property) hε (fun _ _ => hz _)
  have hh := 𝒨 (s := 𝒝) (fun S _ => hb S)
  have hs : ((A p).card:ℝ) ≤ R := by exact_mod_cast hR p
  simp only [𝓂, nsmul_eq_mul, 𝓁, Ņ] at hh
  exact hh.trans (by calc
    _ ≤ (R:ℝ)*(2/(p:ℝ)^(1+ε)) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by ring)
theorem qb5 {ι : Type*} {δ R : ℕ} (hδ : δ≤1)
    (A : ℕ → Finset (Finset ι)) (z : ι → ℂ) {ε : ℝ} (hε : 0<ε)
    (hA : ∀ p : 𝒠, ∀ S∈A p, S.Nonempty)
    (hR : ∀ p : 𝒠, (A p).card≤R) (hz : ∀ i, ε≤(z i).re) :
    Summable (qaT (qbq δ A z)) := by
  have hs := (𝓬.mpr (by linarith : 1<1+ε)).comp_injective
    (fun p q : 𝒠 => Subtype.ext)
  have hs' : Summable (fun p : 𝒠 => (2*R)/(p:ℝ)^(1+ε)) := by
    simpa only [𝒷, mul_one_div] using hs.mul_left (2*R:ℝ)
  exact hs'.of_nonneg_of_le (qbw _) (qem hδ A z
    hε.le hA hR hz)
theorem qjk {ι : Type*} {δ R : ℕ} (hδ : δ≤1)
    (A : ℕ → Finset (Finset ι)) (z : ι → ℂ) {ε : ℝ} (hε : 0<ε)
    (hA : ∀ p : 𝒠, ∀ S∈A p, S.Nonempty)
    (hR : ∀ p : 𝒠, (A p).card≤R) (hz : ∀ i, ε≤(z i).re) :
    HasProd (fun p : 𝒠 => qbt p δ (A p) z)
      (∑' c : q4 (fun p : 𝒠 => {S // S∈A p}),
        qaS (qbq δ A z) c) := by
  apply (qlx _ (qb5 hδ A z hε hA hR hz)).congr_fun
  intro p
  simp only [qbt, qbq, qcV, ← 𝒦,
    ]
  congr 2
  exact (𝒿 (A p) (fun S => (-1:ℂ)^S.card*qr p z S)).symm
theorem qg7 {ι : Type*} {δ R : ℕ} (hδ : δ≤1)
    (A : ℕ → Finset (Finset ι)) (z : ι → ℂ) {ε : ℝ} (hε : 0<ε)
    (hA : ∀ p : 𝒠, ∀ S∈A p, S.Nonempty)
    (hR : ∀ p : 𝒠, (A p).card≤R) (hz : ∀ i, ε≤(z i).re) :
    (∑' c : q4 (fun p : 𝒠 => {S // S∈A p}),
        ‖qaS (qbq δ A z) c‖) ≤ 𝒤 ((2*R)*𝒜 (riemannZeta ((1+ε:ℝ):ℂ)).re) := by
  have hsum := qb5 hδ A z hε hA hR hz
  refine (qjj _ hsum).trans (𝓡.mpr ?_)
  have hs := (𝓬.mpr (by linarith : 1<1+ε)).comp_injective
    (fun p q : 𝒠 => Subtype.ext)
  have hs' : Summable (fun p : 𝒠 => (2*R)/(p:ℝ)^(1+ε)) := by
    simpa only [𝒷, mul_one_div] using hs.mul_left (2*R:ℝ)
  calc
    _ ≤ ∑' p : 𝒠, (2*R)/(p:ℝ)^(1+ε) :=
      hsum.tsum_le_tsum (qem hδ A z hε.le hA hR hz) hs'
    _ = (2*R:ℝ)*(∑' p : 𝒠, 1/(p:ℝ)^(1+ε)) := by
      simp only [← tsum_mul_left, mul_one_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left (qhU (by linarith)) (by positivity)
noncomputable def qai {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : 𝒠 => {S // S∈A p})) (p : 𝒠) : Finset ι := by
  classical
  exact if hp : p∈c.1 then (c.2 ⟨p,hp⟩).val else ∅
@[simp] theorem qbc {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : 𝒠 => {S // S∈A p})) {p : 𝒠} (hp : p∈c.1) :
    qai c p = (c.2 ⟨p,hp⟩).val := by simp [qai, hp]
@[simp] theorem qdu {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : 𝒠          => {S // S∈A p})) {p : 𝒠         } (hp : p∉c.1) :
    qai c p = ∅ := by simp [qai, hp]
noncomputable def qag {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : 𝒠          => {S // S∈A p})) (i : ι) : ℕ := by
  classical
  exact ∏ p∈c.1.filter (fun p => i∈qai c p), (p:ℕ)
theorem qc0 {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : 𝒠 => {S // S∈A p})) (i : ι) :
    Squarefree (qag c i) := by
  classical
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p _ q _ hpq
    exact Nat.coprime_iff_isRelPrime.mp ((𝕩 p.property q.property).mpr
      (fun he => hpq (Subtype.ext he)))
  · intro p _
    exact p.property.prime.squarefree
theorem qe4 {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : 𝒠 => {S // S∈A p})) (p : 𝒠) (i : ι) :
    (p:ℕ) ∣ qag c i ↔ i∈qai c p := by
  classical
  rw [qag, p.property.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q,hq,hpq⟩
    have he : p=q := Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property q.property).mp hpq)
    simpa [he] using (𝒞.mp hq).2
  · intro hi
    have hp : p∈c.1 := by
      by_contra hn
      simp [qdu c hn] at hi
    exact ⟨p,𝒞.mpr ⟨hp,hi⟩,dvd_refl _⟩
noncomputable def qaZ {ι : Type*} [Fintype ι] (d : ι → ℕ) : Finset 𝒠 := by
  classical
  exact (𝒝.biUnion fun i => (d i).primeFactors).subtype 𝒳
theorem qgz {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (hd : ∀ i, d i≠0) (p : 𝒠) : p∈qaZ d ↔ ∃ i, (p:ℕ)∣d i := by
  classical
  refine (𝕝 (a := (⟨p.val,p.property⟩ : {n : ℕ // 𝒳 n}))).trans ?_
  simp only [𝔹, 𝒥, true_and, 𝓧,
    p.property, true_and]
  constructor
  · rintro ⟨i,hi,_⟩
    exact ⟨i,hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,hi,hd i⟩
noncomputable def qK {ι : Type*} [Fintype ι]
    (d : ι → ℕ) (p : 𝒠) : Finset ι := by
  classical
  exact 𝒝.filter fun i => (p:ℕ)∣d i
@[simp] theorem qly {ι : Type*} [Fintype ι]
    (d : ι → ℕ) (p : 𝒠) (i : ι) : i∈qK d p ↔ (p:ℕ)∣d i := by
  classical
  simp [qK]
theorem qcj {ι : Type*} [Fintype ι] (d : ι → ℕ)
    (hd : ∀ i, d i≠0) (p : 𝒠) :
    (qK d p).Nonempty ↔ p∈qaZ d := by
  rw [qgz hd]
  simp [Finset.Nonempty]
theorem qhV {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : 𝒠 => {S // S∈A p})) (p : 𝒠)
    (h : (qai c p).Nonempty) : qai c p∈A p := by
  classical
  by_cases hp : p∈c.1
  · rw [qbc c hp]
    exact (c.2 ⟨p,hp⟩).property
  · simp [qdu c hp] at h
theorem qe5 {ι : Type*} [Fintype ι] {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : 𝒠 => {S // S∈A p})) (p : 𝒠) :
    qK (qag c) p = qai c p := by
  ext i
  simp [qe4]
theorem qlW {ι : Type*} [Fintype ι] {A : ℕ → Finset (Finset ι)}
    (hA : ∀ p : 𝒠, ∀ S∈A p, S.Nonempty)
    (c : q4 (fun p : 𝒠 => {S // S∈A p})) :
    qaZ (qag c) = c.1 := by
  classical
  ext p
  rw [← qcj _ (fun i => (qc0 c i).ne_zero),
    qe5]
  by_cases hp : p∈c.1
  · simp only [hp, iff_true, qbc c hp]
    exact hA p _ (c.2 ⟨p,hp⟩).property
  · simp [hp]
theorem qmz {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (hA : ∀ p : 𝒠, ∀ S∈A p, S.Nonempty)
    {c e : q4 (fun p : 𝒠 => {S // S∈A p})}
    (h : ∀ p, qai c p = qai e p) : c=e := by
  classical
  have hc (p : 𝒠) : p∈c.1 ↔ (qai c p).Nonempty := by
    by_cases hp : p∈c.1
    · simp only [hp, true_iff, qbc c hp]
      exact hA p _ (c.2 ⟨p,hp⟩).property
    · simp [hp]
  have he (p : 𝒠) : p∈e.1 ↔ (qai e p).Nonempty := by
    by_cases hp : p∈e.1
    · simp only [hp, true_iff, qbc e hp]
      exact hA p _ (e.2 ⟨p,hp⟩).property
    · simp [hp]
  have hce : c.1=e.1 := Ĩ fun p => by rw [hc,he,h]
  rcases c with ⟨P,c⟩
  rcases e with ⟨Q,e⟩
  dsimp only at hce
  subst Q
  congr 1
  funext p
  apply Subtype.ext
  simpa only [qbc ⟨P,c⟩ p.property,
    qbc ⟨P,e⟩ p.property] using h p
def qB {ι : Type*} [Fintype ι] (A : ℕ → Finset (Finset ι)) :=
  {d : ι → ℕ // (∀ i, Squarefree (d i)) ∧
    ∀ p : 𝒠, (qK d p).Nonempty → qK d p∈A p}
noncomputable def qdU {ι : Type*} [Fintype ι] {A : ℕ → Finset (Finset ι)}
    (d : qB A) : q4 (fun p : 𝒠 => {S // S∈A p}) :=
  ⟨qaZ d.val, fun p => ⟨qK d.val p,
    d.property.2 p ((qcj d.val
      (fun i => (d.property.1 i).ne_zero) p).mpr p.property)⟩⟩
theorem qhK {ι : Type*} [Fintype ι] {A : ℕ → Finset (Finset ι)}
    (d : qB A) (p : 𝒠) :
    qai (qdU d) p = qK d.val p := by
  classical
  by_cases hp : p∈qaZ d.val
  · exact qbc (qdU d) hp
  · rw [qdu (qdU d) hp]
    apply Eq.symm
    exact Finset.not_nonempty_iff_eq_empty.mp (fun h => hp
      ((qcj d.val (fun i => (d.property.1 i).ne_zero) p).mp h))
theorem qio {ι : Type*} [Fintype ι] {A : ℕ → Finset (Finset ι)}
    (d : qB A) : qag (qdU d) = d.val := by
  funext i
  apply (Nat.Squarefree.ext_iff (qc0 _ i) (d.property.1 i)).mpr
  intro p hp
  let p' : 𝒠 := ⟨p,hp⟩
  exact (qe4 (qdU d) p' i).trans
    ((Iff.of_eq (congrArg (fun S : Finset ι => i∈S) (qhK d p'))).trans
      (qly d.val p' i))
noncomputable def qm3 {ι : Type*} [Fintype ι] {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : 𝒠 => {S // S∈A p})) : qB A :=
  ⟨qag c, qc0 c, fun p h => by
    rw [qe5] at h ⊢
    exact qhV c p h⟩
noncomputable def qdI {ι : Type*} [Fintype ι]
    (A : ℕ → Finset (Finset ι)) (hA : ∀ p : 𝒠, ∀ S∈A p, S.Nonempty) :
    q4 (fun p : 𝒠 => {S // S∈A p}) ≃ qB A where
  toFun := qm3
  invFun := qdU
  left_inv c := by
    apply qmz hA
    intro p
    rw [qhK]
    exact qe5 c p
  right_inv d := Subtype.ext (qio d)
theorem qip {ι : Type*} [Fintype ι] {A : ℕ → Finset (Finset ι)}
    {M : Type*} [CommMonoid M]
    (c : q4 (fun p : 𝒠 => {S // S∈A p})) (f : 𝒠 → ι → M) :
    (∏ i, ∏ p∈c.1.filter (fun p => i∈qai c p), f p i) =
      ∏ p∈c.1, ∏ i∈qai c p, f p i := by
  classical
  simp_rw [𝕜]
  rw [Finset.prod_comm]
  apply 𝓄 rfl
  intro p _
  rw [← 𝕜]
  congr 1
  ext i
  simp
theorem qkH {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : 𝒠 => {S // S∈A p})) (i : ι) :
    𝒲 (qag c i) =
      ∏ _p∈c.1.filter (fun p => i∈qai c p), (-1:ℤ) := by
  classical
  unfold qag
  rw [𝕯 (fun p : 𝒠 => (p:ℕ))
    ė _ (fun p _ q _ hpq =>
      (𝕩 p.property q.property).mpr (fun h => hpq (Subtype.ext h)))]
  apply 𝓄 rfl
  intro p _
  exact Ė p.property
theorem qiq {ι : Type*} [Fintype ι] {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : 𝒠 => {S // S∈A p})) :
    (∏ i, 𝒲 (qag c i)) =
      ∏ p∈c.1, (-1:ℤ)^(qai c p).card := by
  classical
  simp_rw [qkH]
  rw [qip c (fun _ _ => (-1:ℤ))]
  simp only [𝔟]
theorem qmd {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : 𝒠 => {S // S∈A p})) (i : ι) :
    𝒜 (qag c i) =
      ∑ p∈c.1.filter (fun p => i∈qai c p), 𝒜 (p:ℕ) := by
  classical
  rw [qag, 𝔘]
  exact ğ (fun p _ => by exact_mod_cast p.property.ne_zero)
theorem qjN {ι : Type*} (p : ℕ) (z : ι → ℂ) (S : Finset ι) :
    qr p z S = ∏ i∈S, 𝒴 (-(𝒜 p : ℂ)*z i) := by
  rw [qr, 𝒦, 𝕎]
theorem qlX {ι : Type*} [Fintype ι] {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : 𝒠 => {S // S∈A p})) (z : ι → ℂ) :
    (∏ p∈c.1, qr p z (qai c p)) = 𝒴 (-∑ i, (𝒜 (qag c i) : ℂ)*z i) := by
  classical
  simp_rw [qjN]
  rw [← qip c (fun p i => 𝒴 (-(𝒜 (p:ℕ) : ℂ)*z i)),
    ← 𝔢, 𝕎]
  apply 𝓄 rfl
  intro i _
  rw [← 𝕎, qmd, 𝓇]
  congr 1
  simp only [𝓜, ← 𝔢, neg_mul]
noncomputable def qaA {ι : Type*} [Fintype ι] (δ : ℕ) (d : ι → ℕ) : ℂ :=
  ∏ p∈qaZ d, ((p:ℂ)-δ)⁻¹
noncomputable def qk {ι : Type*} [Fintype ι] (δ : ℕ)
    (d : ι → ℕ) (z : ι → ℂ) : ℂ :=
  qaA δ d * (∏ i, (𝒲 (d i):ℂ)) * 𝒴 (-∑ i, (𝒜 (d i):ℂ)*z i)
theorem qbA {ι : Type*} [Fintype ι]
    {A : ℕ → Finset (Finset ι)} (hA : ∀ p : 𝒠, ∀ S∈A p, S.Nonempty)
    (δ : ℕ) (c : q4 (fun p : 𝒠 => {S // S∈A p})) (z : ι → ℂ) :
    qaS (qbq δ A z) c =
      qk δ (qag c) z := by
  classical
  have hcast : (∏ i, (𝒲 (qag c i):ℂ)) =
      ∏ p∈c.1, (-1:ℂ)^(qai c p).card := by
    exact_mod_cast qiq c
  rw [qk, qaA, qlW hA c, hcast,
    ← qlX c z, ← 𝓒, ← 𝓒]
  unfold qaS qbq qcV
  rw [← 𝔩 c.1]
  apply 𝓄 rfl
  intro p _
  rw [← qbc c p.property]
  ring
theorem qcM {ι : Type*} [Fintype ι] {δ R : ℕ} (hδ : δ≤1)
    (A : ℕ → Finset (Finset ι)) (z : ι → ℂ) {ε : ℝ} (hε : 0<ε)
    (hA : ∀ p : 𝒠, ∀ S∈A p, S.Nonempty)
    (hR : ∀ p : 𝒠, (A p).card≤R) (hz : ∀ i, ε≤(z i).re) :
    Summable (fun d : qB A => ‖qk δ d.val z‖) := by
  apply (qdI A hA).summable_iff.mp
  change Summable (fun c => ‖qk δ (qag c) z‖)
  simp_rw [← qbA hA δ]
  exact qcZ _ (qb5 hδ A z hε hA hR hz)
theorem qlz {ι : Type*} [Fintype ι] {δ R : ℕ} (hδ : δ≤1)
    (A : ℕ → Finset (Finset ι)) (z : ι → ℂ) {ε : ℝ} (hε : 0<ε)
    (hA : ∀ p : 𝒠, ∀ S∈A p, S.Nonempty)
    (hR : ∀ p : 𝒠, (A p).card≤R) (hz : ∀ i, ε≤(z i).re) :
    HasProd (fun p : 𝒠 => qbt p δ (A p) z)
      (∑' d : qB A, qk δ d.val z) := by
  rw [← (qdI A hA).tsum_eq
    (fun d => qk δ d.val z)]
  change HasProd _ (∑' c, qk δ (qag c) z)
  simp_rw [← qbA hA δ]
  exact qjk hδ A z hε hA hR hz
theorem qjl {ι : Type*} [Fintype ι] {δ R : ℕ} (hδ : δ≤1)
    (A : ℕ → Finset (Finset ι)) (z : ι → ℂ) {ε : ℝ} (hε : 0<ε)
    (hA : ∀ p : 𝒠, ∀ S∈A p, S.Nonempty)
    (hR : ∀ p : 𝒠, (A p).card≤R) (hz : ∀ i, ε≤(z i).re) :
    (∑' d : qB A, ‖qk δ d.val z‖) ≤ 𝒤 ((2*R)*𝒜 (riemannZeta ((1+ε:ℝ):ℂ)).re) := by
  rw [← (qdI A hA).tsum_eq
    (fun d => ‖qk δ d.val z‖)]
  change (∑' c, ‖qk δ (qag c) z‖) ≤ _
  simp_rw [← qbA hA δ]
  exact qg7 hδ A z hε hA hR hz
theorem qkI {ι : Type*} [Fintype ι] {δ R : ℕ} (hδ : δ≤1)
    (A : ℕ → Finset (Finset ι)) (B : Finset (Finset ι)) (z : ι → ℂ) {ε : ℝ} (hε : 0<ε)
    (hA : ∀ p : 𝒠, ∀ S∈A p, S.Nonempty)
    (hR : ∀ p : 𝒠, (A p).card≤R) (hz : ∀ i, ε≤(z i).re)
    (hB : ∀ S∈B, S.Nonempty) {H : ℂ}
    (hH : HasProd (fun p : 𝒠 => qa1 p δ (A p) B z) H) :
    (∑' d : qB A, qk δ d.val z) =
      H*qb4 B z := by
  exact (qlz hδ A z hε hA hR hz).unique
    (qmR δ A B z hB (fun i => hε.trans_le (hz i)) hH)
theorem qlA {ι : Type*} (s : Finset ι) (d : ι → ℕ)
    {p : ℕ} (hp : 𝒳 p) : p∣s.lcm d ↔ ∃ i∈s, p∣d i := by
  classical
  induction s using 𝓾 with
  | empty => simp [hp.not_dvd_one]
  | @insert i s hi ih =>
    rw [𝖞]
    change p∣Nat.lcm (d i) (s.lcm d) ↔ _
    simp only [hp.dvd_lcm, ih, 𝕅, exists_eq_or_imp]
theorem qdV {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (hd : ∀ i, d i≠0) :
    qaZ d = (qm d).primeFactors.subtype 𝒳 := by
  ext p
  change p∈qaZ d ↔
    (⟨p.val,p.property⟩ : {n : ℕ // 𝒳 n})∈(qm d).primeFactors.subtype 𝒳
  rw [qgz hd p, 𝕝, 𝓧]
  have hq0 : 𝒝.lcm d ≠ 0 :=
    (qbE (fun i => 𝓮 (hd i))).ne'
  simp only [p.property, true_and, qm, qlA _ _ p.property, 𝒥, true_and]
  exact ⟨fun h => ⟨h,hq0⟩, fun h => h.1⟩
theorem qfX {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (hd : ∀ i, Squarefree (d i)) : qm d = ∏ p∈qaZ d, (p:ℕ) := by
  rw [qdV (fun i => (hd i).ne_zero)]
  change qm d = Ģ ((qm d).primeFactors.subtype 𝒳)
    (fun p : {n : ℕ // 𝒳 n} => p.val)
  rw [𝕾 (fun p : ℕ => p)
    (fun p hp => 𝓰 hp)]
  exact (𝓠 (qdr hd)).symm
theorem qfY {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (hd : ∀ i, Squarefree (d i)) :
    (qm d).totient = ∏ p∈qaZ d, ((p:ℕ)-1) := by
  rw [qdV (fun i => (hd i).ne_zero)]
  change (qm d).totient = Ģ ((qm d).primeFactors.subtype 𝒳)
    (fun p : {n : ℕ // 𝒳 n} => p.val-1)
  rw [𝕾 (fun p : ℕ => p-1)
    (fun p hp => 𝓰 hp)]
  rw [𝕤, 𝓠 (qdr hd), Ī (qbE (fun i => 𝓮 (hd i).ne_zero)), one_mul]
theorem qkJ {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (hd : ∀ i, Squarefree (d i)) : qaA 0 d = (qm d : ℂ)⁻¹ := by
  simp only [qaA, 𝖅, sub_zero, 𝕊]
  rw [qfX hd, 𝔘]
theorem qk8 {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (hd : ∀ i, Squarefree (d i)) : qaA 1 d = ((qm d).totient : ℂ)⁻¹ := by
  simp only [qaA, 𝓯, 𝕊]
  rw [qfY hd, 𝔘]
  congr 1
  apply 𝓄 rfl
  intro p _
  simp only [𝕳 p.property.one_le, 𝓯]
open scoped ContDiff
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
noncomputable def qf (ι : Type*) [Fintype ι] : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  ∑ i, EuclideanSpace.proj i
@[simp] theorem qcN {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) :
    qf ι v = ∑ i, v i := by simp [qf]
noncomputable def qba {ι : Type*} (L : ℝ) (d : ι → ℕ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => 𝒜 (d i)/L)
@[simp] theorem qkK {ι : Type*} (L : ℝ) (d : ι → ℕ) (i : ι) :
    qba L d i = 𝒜 (d i)/L := rfl
noncomputable def qab {ι : Type*} (L : ℝ) (u : EuclideanSpace ℝ ι) (i : ι) : ℂ :=
  (1+𝓛*(u i : ℂ))/(L:ℂ)
@[simp] theorem qna {ι : Type*} (L : ℝ) (u : EuclideanSpace ℝ ι) (i : ι) :
    (qab L u i).re = L⁻¹ := by
  simp [qab, Complex.div_ofReal_re]
theorem qeP {ι : Type*} [Fintype ι] (δ : ℕ) (d : ι → ℕ)
    (z w : ι → ℂ) (h : ∀ i, (z i).re=(w i).re) :
    ‖qk δ d z‖ = ‖qk δ d w‖ := by
  simp only [qk, norm_mul, 𝔋, 𝕒, 𝔚, 𝓽, 𝔛, 𝔜, zero_mul,
    sub_zero, h]
theorem qbI {ι : Type*} [Fintype ι] (δ : ℕ) (d : ι → ℕ)
    (L : ℝ) (u : EuclideanSpace ℝ ι) :
    ‖qk δ d (qab L u)‖ =
      ‖qk δ d (fun _ => (L⁻¹:ℝ))‖ := by
  apply qeP
  intro i
  simp
theorem qb7 {ι : Type*} [Fintype ι]
    (δ : ℕ) (d : ι → ℕ) (L : ℝ) :
    Continuous (fun u : EuclideanSpace ℝ ι => qk δ d (qab L u)) := by
  unfold qk qab
  fun_prop
theorem qme {ι : Type*} [Fintype ι] (L : ℝ) (d : ι → ℕ)
    (u : EuclideanSpace ℝ ι) :
    (∑ i, (𝒜 (d i):ℂ)*qab L u i) =
      (qf ι (qba L d) : ℂ) + 𝓛*(inner ℝ u (qba L d) : ℂ) := by
  simp only [qcN, 𝓇, PiLp.inner_apply,
    Real.inner_apply, qkK, 𝒦,
    ← 𝒺]
  apply 𝒡 rfl
  intro i _
  simp only [qab, 𝒾, 𝔖, div_eq_mul_inv]
  ring
theorem qen {ι : Type*} [Fintype ι]
    (δ : ℕ) (d : ι → ℕ) (L : ℝ) (F : EuclideanSpace ℝ ι → ℂ)
    (hF : HasCompactSupport F) (hFs : ContDiff ℝ ∞ F) :
    (∫ u : EuclideanSpace ℝ ι, qq (qf ι) F hF hFs u *
      qk δ d (qab L u)) =
    qaA δ d * (∏ i, (𝒲 (d i):ℂ)) *
      F (qba L d) := by
  simp only [qk, qme, neg_add_rev]
  rw [← qdt (qf ι) F hF hFs (qba L d),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with u
  rw [sub_eq_add_neg]
  ring_nf
theorem qd4 {ι : Type*} [Fintype ι]
    (δ : ℕ) (d : ι → ℕ) (L : ℝ) (Φ : SchwartzMap (EuclideanSpace ℝ ι) ℂ) :
    Integrable (fun u => Φ u * qk δ d (qab L u)) := by
  apply Φ.integrable.mul_bdd (qb7 δ d L).aestronglyMeasurable
  filter_upwards [] with u
  exact (qbI δ d L u).le
noncomputable def qbU {ι : Type*} [Fintype ι] (δ : ℕ)
    (A : ℕ → Finset (Finset ι)) (L : ℝ) (F : EuclideanSpace ℝ ι → ℂ) : ℂ :=
  ∑' d : qB A,
    qaA δ d.val * (∏ i, (𝒲 (d.val i):ℂ)) *
      F (qba L d.val)
theorem qeb {ι : Type*} [Fintype ι] {δ R : ℕ} (hδ : δ≤1)
    (A : ℕ → Finset (Finset ι)) {L : ℝ} (hL : 0<L)
    (hA : ∀ p : 𝒠, ∀ S∈A p, S.Nonempty)
    (hR : ∀ p : 𝒠, (A p).card≤R)
    (F : EuclideanSpace ℝ ι → ℂ) (hF : HasCompactSupport F) (hFs : ContDiff ℝ ∞ F) :
    qbU δ A L F =
      ∫ u : EuclideanSpace ℝ ι, qq (qf ι) F hF hFs u *
        ∑' d : qB A, qk δ d.val (qab L u) := by
  let : Countable (qB A) := by unfold qB; infer_instance
  let Φ := qq (qf ι) F hF hFs
  have hs := qcM hδ A (fun _ => (L⁻¹:ℝ)) (inv_pos.mpr hL)
    hA hR (fun _ => le_rfl)
  have hint (d : qB A) :
      Integrable (fun u => Φ u * qk δ d.val (qab L u)) :=
    qd4 δ d.val L Φ
  have hsum : Summable (fun d : qB A =>
      ∫ u : EuclideanSpace ℝ ι, ‖Φ u*qk δ d.val (qab L u)‖) := by
    simp_rw [norm_mul, qbI, integral_mul_const]
    exact hs.mul_left _
  have he := (hasSum_integral_of_summable_integral_norm hint hsum).tsum_eq
  simp only [qen, Φ] at he
  rw [qbU, he]
  apply integral_congr_ae
  filter_upwards [] with u
  exact tsum_mul_left
theorem qdj {ι : Type*} [Fintype ι] (d b : ι → ℕ) :
    (∀ p : 𝒠, (qK d p).Nonempty →
      qK d p∈qam (fun i => (b i:ℤ)) p) ↔ qdy d b := by
  constructor
  · intro h p hp _ i j hi hj
    have hm := h ⟨p,hp⟩ ⟨i,by simp [qK,hi]⟩
    rw [qam, qH] at hm
    have he := hm.2 i (by simp [qK,hi]) j (by simp [qK,hj])
    change b i % p = b j % p
    exact_mod_cast he
  · intro h p hp
    rw [qam, qH]
    refine ⟨hp,?_⟩
    intro i hi j hj
    have hi' : p.val∣d i := by simpa [qK] using hi
    have hj' : p.val∣d j := by simpa [qK] using hj
    have hq : p.val∣qm d := hi'.trans (𝔞              (𝒥               i))
    have he : b i % p.val=b j % p.val := h p.val p.property hq i j hi' hj'
    exact_mod_cast he
theorem qeo {ι : Type*} [Fintype ι] (d b : ι → ℕ) (a : ℕ) :
    (∀ p : 𝒠, (qK d p).Nonempty →
      qK d p∈qS (fun i => (b i:ℤ)) p a) ↔
      qgr d b a := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · apply (qdj d b).mp
      intro p hp
      have hm := (qcm _ _ _ _).mp (h p hp)
      rw [qam,qH]
      exact ⟨hm.1,hm.2.1⟩
    · intro p hp _ i hi he
      have hm := (qcm _ _ _ _).mp
        (h ⟨p,hp⟩ ⟨i,by simp [qK,hi]⟩)
      apply hm.2.2 i (by simp [qK,hi])
      change b i % p=a % p at he
      exact_mod_cast he
  · rintro ⟨h,hmark⟩ p hp
    rw [qcm]
    have hu := (qdj d b).mpr h p hp
    rw [qam,qH] at hu
    refine ⟨hu.1,hu.2,?_⟩
    intro i hi he
    have hi' : p.val∣d i := by simpa [qK] using hi
    apply hmark p.val p.property (hi'.trans (𝔞 (𝒥 i))) i hi'
    change b i % p.val=a % p.val
    exact_mod_cast he
theorem qgi {n : ℕ} (X : ℕ)
    (F : (Fin n → ℝ) → ℝ) (b : Fin n → ℕ) :
    qbU 0 (qam (fun i => (b i:ℤ))) (𝒜 X)
      (fun v => (F v.ofLp:ℂ)) =
      ∑' d : Fin n → ℕ, ((qg X F d * qbs d b : ℝ):ℂ) := by
  let P := fun d : Fin n → ℕ => (∀ i, Squarefree (d i)) ∧
    ∀ p : 𝒠, (qK d p).Nonempty →
      qK d p∈qam (fun i => (b i:ℤ)) p
  change (∑' d : {d // P d}, qaA 0 d.val *
    (∏ i, (𝒲 (d.val i):ℂ)) *
      (F (qba (𝒜 X) d.val).ofLp:ℂ)) = _
  refine (tsum_subtype {d | P d} (fun d => qaA 0 d *
    (∏ i, (𝒲 (d i):ℂ)) *
      (F (qba (𝒜 X) d).ofLp:ℂ))).trans ?_
  apply tsum_congr
  intro d
  by_cases hd : P d
  · rw [𝓖 (show d ∈ {d | P d} from hd), qkJ hd.1]
    have hc := (qcH hd.1).mpr ((qdj d b).mp hd.2)
    simp only [qg,qbs,if_pos hc,𝒾, 𝖑,𝖃,𝔖,𝓀]
    change (qm d : ℂ)⁻¹ * (∏ i, (𝒲 (d i):ℂ)) *
      (F (q1 X d):ℂ) = _
    ring
  · rw [𝓌 (show d ∉ {d | P d} from hd)]
    have hv : qg X F d * qbs d b = 0 := by
      by_contra hv
      have hf := (qas.mp (mul_ne_zero_iff.mp hv).1).1
      have hc : qa4 d b := by
        by_contra hc
        exact (mul_ne_zero_iff.mp hv).2 (by simp [qbs,hc])
      exact hd ⟨hf,(qdj d b).mpr
        ((qcH hf).mp hc)⟩
    rw [hv,𝒸]
theorem qg8 {n : ℕ} (X : ℕ)
    (F : (Fin n → ℝ) → ℝ) (b : Fin n → ℕ) (a : ℕ) :
    qbU 1 (fun p => qS (fun i => (b i:ℤ)) p a) (𝒜 X)
      (fun v => (F v.ofLp:ℂ)) =
      ∑' d : Fin n → ℕ, ((qg X F d * qae d b a : ℝ):ℂ) := by
  let P := fun d : Fin n → ℕ => (∀ i, Squarefree (d i)) ∧
    ∀ p : 𝒠, (qK d p).Nonempty →
      qK d p∈qS (fun i => (b i:ℤ)) p a
  change (∑' d : {d // P d}, qaA 1 d.val *
    (∏ i, (𝒲 (d.val i):ℂ)) *
      (F (qba (𝒜 X) d.val).ofLp:ℂ)) = _
  refine (tsum_subtype {d | P d} (fun d => qaA 1 d *
    (∏ i, (𝒲 (d i):ℂ)) *
      (F (qba (𝒜 X) d).ofLp:ℂ))).trans ?_
  apply tsum_congr
  intro d
  by_cases hd : P d
  · rw [𝓖 (show d ∈ {d | P d} from hd), qk8 hd.1]
    have hc := (qdl hd.1).mpr ((qeo d b a).mp hd.2)
    simp only [qg,qae,if_pos hc,𝒾, 𝖑,𝖃,𝔖,𝓀]
    change ((qm d).totient : ℂ)⁻¹ * (∏ i, (𝒲 (d i):ℂ)) *
      (F (q1 X d):ℂ) = _
    ring
  · rw [𝓌 (show d ∉ {d | P d} from hd)]
    have hv : qg X F d * qae d b a = 0 := by
      by_contra hv
      have hf := (qas.mp (mul_ne_zero_iff.mp hv).1).1
      have hc : qbh d b a := by
        by_contra hc
        exact (mul_ne_zero_iff.mp hv).2 (by simp [qae,hc])
      exact hd ⟨hf,(qeo d b a).mpr
        ((qdl hf).mp hc)⟩
    rw [hv,𝒸]
theorem qep {n X : ℕ} (hX : 2≤X)
    {F : (Fin n → ℝ) → ℝ} {rho : ℝ} (hbudget : qV F rho)
    {d : Fin n → ℕ} (hd : qg X F d≠0) :
    d ∈ qau n ⌊𝒤 (rho * 𝒜 (X : ℝ))⌋₊ := by
  obtain ⟨hsq,hF⟩ := qas.mp hd
  have hp : ∀ i, 0<d i := fun i => 𝓮 (hsq i).ne_zero
  refine 𝒞.mpr ⟨𝒭.mpr ?_,?_⟩
  · intro i
    exact 𝓋.mpr ⟨hp i,qeV hX hbudget hp hF i⟩
  · exact (𝔬 (𝓑 _).le).mpr (qdP hX hbudget hp hF)
theorem qeQ {n X : ℕ} (hX : 2≤X)
    {F : (Fin n → ℝ) → ℝ} {rho : ℝ} (hbudget : qV F rho) (b : Fin n → ℕ) :
    qbU 0 (qam (fun i => (b i:ℤ))) (𝒜 X)
      (fun v => (F v.ofLp:ℂ)) = (qbF X F rho b : ℂ) := by
  rw [qgi,qbF,𝓇]
  apply tsum_eq_sum
  intro d hd
  have hc : qg X F d=0 := by
    by_contra hc
    exact hd (qep hX hbudget hc)
  simp only [hc,zero_mul,𝒸]
theorem qfk {n X : ℕ} (hX : 2≤X)
    {F : (Fin n → ℝ) → ℝ} {rho : ℝ} (hbudget : qV F rho) (b : Fin n → ℕ) (a : ℕ) :
    qbU 1 (fun p => qS (fun i => (b i:ℤ)) p a) (𝒜 X)
      (fun v => (F v.ofLp:ℂ)) = (qb2 X F rho b a : ℂ) := by
  rw [qg8,qb2,𝓇]
  apply tsum_eq_sum
  intro d hd
  have hc : qg X F d=0 := by
    by_contra hc
    exact hd (𝒞.mpr ⟨qep hX hbudget hc,
      (qas.mp hc).1⟩)
  simp only [hc,zero_mul,𝒸]
theorem qhW {ι : Type*} [Fintype ι]
    (Φ : SchwartzMap (EuclideanSpace ℝ ι) ℂ) (K : EuclideanSpace ℝ ι → ℂ)
    {R B : ℝ} (hR : 0<R) (hB : 0≤B) (hKm : AEStronglyMeasurable K volume)
    (hK : ∀ u, ‖K u‖≤B) (k : ℕ) :
    ‖∫ u in {u | R<‖u‖}, Φ u*K u‖ ≤
      (B/R^k) * ∫ u, ‖u‖^k*‖Φ u‖ := by
  let S : Set (EuclideanSpace ℝ ι) := {u | R<‖u‖}
  have hS : MeasurableSet S := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hp : Integrable (fun u => Φ u*K u) :=
    Φ.integrable.mul_bdd hKm (𝔝 hK)
  have ht : Integrable (fun u : EuclideanSpace ℝ ι => ‖u‖^k*‖Φ u‖) :=
    SchwartzMap.integrable_pow_mul volume Φ k
  have hm : ∀ᵐ u ∂volume.restrict S,
      ‖Φ u*K u‖ ≤ (B/R^k)*(‖u‖^k*‖Φ u‖) := by
    filter_upwards [ae_restrict_mem hS] with u hu
    have hpow : R^k≤‖u‖^k := pow_le_pow_left₀ hR.le hu.le k
    rw [norm_mul]
    have hpower : 1≤‖u‖^k/R^k := (one_le_div (pow_pos hR k)).mpr hpow
    calc
      ‖Φ u‖*‖K u‖ ≤ ‖Φ u‖*B := mul_le_mul_of_nonneg_left (hK u) (norm_nonneg _)
      _ ≤ (‖Φ u‖*B)*(‖u‖^k/R^k) := le_mul_of_one_le_right (by positivity) hpower
      _ = (B/R^k)*(‖u‖^k*‖Φ u‖) := by ring
  calc
    _ ≤ ∫ u in S, ‖Φ u*K u‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u in S, (B/R^k)*(‖u‖^k*‖Φ u‖) :=
      integral_mono_ae hp.integrableOn.norm ((ht.const_mul _).integrableOn) hm
    _ ≤ ∫ u, (B/R^k)*(‖u‖^k*‖Φ u‖) :=
      setIntegral_le_integral (ht.const_mul _) (by filter_upwards [] with u; positivity)
    _ = _ := integral_const_mul _ _
theorem qdW {ι : Type*} [Fintype ι] {δ R : ℕ} (hδ : δ≤1)
    (A : ℕ → Finset (Finset ι)) {L : ℝ} (hL : 0<L)
    (hA : ∀ p : 𝒠, ∀ S∈A p, S.Nonempty)
    (hR : ∀ p : 𝒠, (A p).card≤R) :
    Continuous (fun u : EuclideanSpace ℝ ι =>
      ∑' d : qB A, qk δ d.val (qab L u)) := by
  refine continuous_tsum (fun d => qb7 δ d.val L)
    (qcM hδ A (fun _ => (L⁻¹:ℝ)) (inv_pos.mpr hL) hA hR
      (fun _ => by simp)) ?_
  intro d u
  exact (qbI δ d.val L u).le
theorem qdX {ι : Type*} [Fintype ι] {δ R : ℕ} (hδ : δ≤1)
    (A : ℕ → Finset (Finset ι)) {L : ℝ} (hL : 0<L)
    (hA : ∀ p : 𝒠, ∀ S∈A p, S.Nonempty)
    (hR : ∀ p : 𝒠, (A p).card≤R) (u : EuclideanSpace ℝ ι) :
    ‖∑' d : qB A, qk δ d.val (qab L u)‖ ≤ 𝒤 ((2*R)*𝒜 (riemannZeta ((1+L⁻¹:ℝ):ℂ)).re) := by
  exact (norm_tsum_le_tsum_norm (qcM hδ A _ (inv_pos.mpr hL)
    hA hR (by intro i; simp))).trans
    (qjl hδ A _ (inv_pos.mpr hL) hA hR (by intro i; simp))
theorem qiP {ι : Type*} [Fintype ι] {δ R : ℕ} (hδ : δ≤1)
    (A : ℕ → Finset (Finset ι)) {L U : ℝ} (hL : 0<L) (hU : 0<U)
    (hA : ∀ p : 𝒠, ∀ S∈A p, S.Nonempty)
    (hR : ∀ p : 𝒠, (A p).card≤R)
    (Φ : SchwartzMap (EuclideanSpace ℝ ι) ℂ) (k : ℕ) :
    ‖∫ u in {u | U<‖u‖}, Φ u *
      (∑' d : qB A, qk δ d.val (qab L u))‖ ≤
      (𝒤 ((2*R)*𝒜 (riemannZeta ((1+L⁻¹:ℝ):ℂ)).re)/U^k) *
        ∫ u, ‖u‖^k*‖Φ u‖ := by
  apply qhW Φ _ hU (𝓑 _).le
    (qdW hδ A hL hA hR).aestronglyMeasurable
    (qdX hδ A hL hA hR)
theorem qgj :
    ∃ L₀>0, ∀ L : ℝ, L₀≤L → ∀ R : ℕ, 𝒤 ((2*R)*𝒜 (riemannZeta ((1+L⁻¹:ℝ):ℂ)).re) ≤ ((3/2)*L)^(2*R) := by
  obtain ⟨c,hc,ε,hε,hpole⟩ := qhJ
  refine ⟨1+ε⁻¹,by positivity,fun L hL R => ?_⟩
  have hL0 : 0<L := lt_of_lt_of_le (by positivity) hL
  have heL : L⁻¹<ε := (inv_lt_comm₀ hL0 hε).mpr (by linarith)
  have hnorm : ‖(L⁻¹:ℂ)‖=L⁻¹ := by
    rw [show (L⁻¹:ℂ)=((L⁻¹:ℝ):ℂ) by simp,𝓃,𝒬,
      abs_of_pos (inv_pos.mpr hL0)]
  have hb := (hpole (L⁻¹:ℂ) (inv_ne_zero (by exact_mod_cast hL0.ne')) (by rw [hnorm]; exact heL)).2.2
  rw [norm_mul,hnorm] at hb
  have hz : (riemannZeta ((1+L⁻¹:ℝ):ℂ)).re ≤ (3/2)*L := by
    have hcast : ((1+L⁻¹:ℝ):ℂ)=1+(L⁻¹:ℂ) := by simp
    rw [hcast]
    apply (𝖖 _).trans
    calc
      _ = L * (L⁻¹ * ‖riemannZeta (1+(L⁻¹:ℂ))‖) := by field_simp
      _ ≤ L*(3/2) := mul_le_mul_of_nonneg_left hb hL0.le
      _ = _ := by ring
  have hzpos : 0<(riemannZeta ((1+L⁻¹:ℝ):ℂ)).re :=
    riemannZeta_re_pos_of_one_lt (by linarith [inv_pos.mpr hL0])
  calc
    _ = (riemannZeta ((1+L⁻¹:ℝ):ℂ)).re^(2*R) := by
      rw [show (2:ℝ)*R=((2*R:ℕ):ℝ) by norm_cast,Ĉ,𝔴 hzpos]
    _ ≤ _ := pow_le_pow_left₀ hzpos.le hz _
theorem qjm {ι : Type*} (i : ι) :
    qaI {i} = {{i}} := by
  classical
  ext S
  simp [qaI,Finset.subset_singleton_iff]
  aesop
theorem qlB {ι : Type*} [DecidableEq ι] {i j : ι} (hij : i≠j) :
    qaI {i,j} = {{i},{j},{i,j}} := by
  classical
  ext S
  simp only [qaI, 𝓵, 𝔰, 𝕅,Finset.mem_singleton]
  constructor
  · rintro ⟨hne,he⟩
    have h : S=∅ ∨ S={i} ∨ S={j} ∨ S={i,j} := by
      have hp := 𝔰.mpr he
      simp [Finset.powerset_insert] at hp
      aesop
    exact h.resolve_left (hne)
  · rintro (rfl|rfl|rfl) <;> simp
theorem qk9 {ι : Type*} (i : ι) (w : ι → ℂ) :
    qc6 {i} w = w i := by
  simp [qc6,qjm]
theorem qmA {ι : Type*} [DecidableEq ι] {i j : ι} (hij : i≠j) (w : ι → ℂ) :
    qc6 {i,j} w = w i*w j/(w i+w j) := by
  rw [qc6,qlB hij]
  have h1 : ({j} : Finset ι)≠{i,j} := by simp [𝔵,hij]
  have h2 : ({i} : Finset ι)≠{j} := by simp [hij]
  have h3 : ({i} : Finset ι)≠{i,j} := by simp [𝔵             ,hij.symm]
  simp [h1,h2,h3,hij,div_eq_mul_inv]
  ring
@[simp] theorem qe6 (y : ℕ) :
    qC y = ∑ p∈𝓢 y, (1:ℝ)/p := by
  simp only [qC,qaK,one_div]
  exact Finset.sum_subtype_of_mem (fun p : ℕ => (p:ℝ)⁻¹) (fun p hp => (𝓹.mp hp).2)
theorem qeG : Monotone qM := by
  intro m n hmn
  unfold qM
  gcongr
  norm_num
theorem qct (y : ℕ) : 0≤qC y := by
  unfold qC
  exact 𝒽 (fun _ _ => by positivity)
theorem qkL {x : ℝ} (hx : 0≤x) (hx1 : x≤1) :
    𝒤 x-1≤2*x := by
  have h := Real.norm_exp_sub_one_sub_id_le (x:=x) (by simpa only [𝒬,abs_of_nonneg hx] using hx1)
  rw [𝒬,𝒬,abs_of_nonneg hx] at h
  have hh := (abs_le.mp h).2
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hx1)]
noncomputable def qaN (R : ℕ) (s : ℝ) (y : ℕ) : ℝ := 𝒤 (4*R*qC y)*
    (𝒤 (2*R)*6*R*𝒜 y*(y:ℝ)^(-s)*qC y+
      2*(𝒤 (qM R/(y:ℝ))-1))
theorem qjn {ι : Type*} [Fintype ι] {δ : ℕ} (hδ : δ≤1)
    (A : ℕ → Finset (Finset ι)) (B : Finset (Finset ι))
    (z : ι → ℂ) (hz : ∀ i, 0≤(z i).re) {y R : ℕ} (hy : 2≤y)
    (hA : ∀ p : 𝒠, (A p).card≤R) (hB : B.card≤R)
    (hgen : ∀ p : 𝒠, y<(p:ℕ) → A p=B) {s : ℝ}
    (hzsmall : ∑ i, ‖z i‖ ≤ (y:ℝ)^(-s)) :
    ‖qav δ A B z-qav δ A B (fun _ => 0)‖ ≤ qaN R s y := by
  apply (qkG hδ A B z hz hy hA hB hgen).trans
  unfold qaN
  have hlog : 0≤𝒜 (y:ℝ) := 𝒪 (by exact_mod_cast (by omega : 1≤y))
  have hr := qct y
  have hK := qeG hB
  gcongr
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
theorem qck (a : ℝ) {s : ℝ} (hs : 0<s) :
    Tendsto (fun y : ℕ => (𝒜 (y:ℝ))^a/(y:ℝ)^s) atTop (𝓝 0) :=
  (isLittleO_log_rpow_rpow_atTop a hs).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
theorem qjo (R : ℕ) {s : ℝ} (hs : 0<s) :
    Tendsto (qaN R s) atTop (𝓝 0) := by
  let c : ℝ := 𝒤 1
  let a : ℝ := 4*R*c
  let M : ℝ := 𝒤 a
  let K : ℝ := qM R
  let E₁ : ℕ → ℝ := fun y => (M*𝒤 (2*R)*6*R*c)*
    ((𝒜 (y:ℝ))^(a+2)/(y:ℝ)^s)
  let E₂ : ℕ → ℝ := fun y => (4*M*K)*((𝒜 (y:ℝ))^a/(y:ℝ))
  have h₁ : Tendsto E₁ atTop (𝓝 0) := by
    simpa only [mul_zero,E₁] using (qck (a+2) hs).const_mul _
  have h₂ : Tendsto E₂ atTop (𝓝 0) := by
    simpa only [mul_zero,𝓩,E₂] using
      (qck a (s:=1) zero_lt_one).const_mul (4*M*K)
  have he : ∀ᶠ y : ℕ in atTop, 0≤qaN R s y ∧
      qaN R s y ≤ E₁ y+E₂ y := by
    have ht := 𝒻.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    filter_upwards [qc5, ht.eventually_ge_atTop 1,
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (max K 1)] with y hr hl hy
    change 1 ≤ 𝒜 (y:ℝ) at hl
    have hy0 : (0:ℝ)<y := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hy)
    have hK0 : 0≤K := qbp R
    have hKy : K/(y:ℝ)≤1 := (div_le_one hy0).mpr ((le_max_left _ _).trans hy)
    have hp0 := qct y
    have hr' : qC y ≤ c*(1+𝒜 (𝒜 y)) := by
      simpa only [qe6,c] using hr
    have hr'' : qC y ≤ c*𝒜 y := by
      apply hr'.trans
      apply mul_le_mul_of_nonneg_left _ (𝓑 _).le
      linarith [𝕂 (show 0<𝒜 (y:ℝ) by linarith)]
    have hp : 𝒤 (4*R*qC y) ≤ M*(𝒜 (y:ℝ))^a := by
      calc
        _ ≤ 𝒤 (4*R*(c*(1+𝒜 (𝒜 y)))) := by gcongr
        _ = _ := by
          rw [𝓼 (show 0<𝒜 (y:ℝ) by linarith)]
          dsimp only [M,a]
          rw [← 𝕑]
          congr 1
          ring
    have hex : 𝒤 (K/(y:ℝ))-1 ≤ 2*(K/(y:ℝ)) :=
      qkL (by positivity) hKy
    have hnonneg : 0≤𝒤 (K/(y:ℝ))-1 := sub_nonneg.mpr (𝔅 (by positivity))
    constructor
    · unfold qaN
      exact mul_nonneg (𝓑 _).le (add_nonneg (by positivity) (mul_nonneg (by norm_num) hnonneg))
    · calc
        _ ≤ (M*(𝒜 (y:ℝ))^a)*
              (𝒤 (2*R)*6*R*𝒜 y*(y:ℝ)^(-s)*(c*𝒜 y)+4*K/(y:ℝ)) := by
            unfold qaN
            apply mul_le_mul hp ?_ (add_nonneg (by positivity) (mul_nonneg (by norm_num) hnonneg))
              (by positivity)
            gcongr
            calc
              _ ≤ 2*(2*(K/(y:ℝ))) := mul_le_mul_of_nonneg_left hex (by norm_num)
              _ = _ := by ring
        _ = E₁ y+E₂ y := by
          dsimp only [E₁,E₂]
          rw [𝔫 hy0.le,𝔇 (show 0<𝒜 (y:ℝ) by linarith),Real.rpow_two]
          ring
  apply squeeze_zero'
  · exact he.mono (fun _ => And.left)
  · exact he.mono (fun _ => And.right)
  · simpa only [add_zero] using h₁.add h₂
section FourierDerivative
open scoped FourierTransform SchwartzMap ContDiff
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
open LineDeriv
theorem qkj (G : SchwartzMap V ℂ) (m u : V) :
    qaL (∂_{m} G) u = -𝓛*(inner ℝ u m:ℂ)*qaL G u := by
  have hg : (inner ℝ · m).HasTemperateGrowth := by fun_prop
  simp only [qaL,SchwartzMap.fourierInv_lineDerivOp_eq,
    smul_apply,SchwartzMap.compCLMOfContinuousLinearEquiv_apply,𝓈,
    qfv,SchwartzMap.smulLeftCLM_apply hg,real_inner_smul_left,
    smul_eq_mul,𝕁]
  push_cast
  field_simp
theorem qmr (G H : SchwartzMap V ℂ) (u : V) :
    qaL (G+H) u = qaL G u+qaL H u := by
  simp only [qaL, FourierTransform.fourierInv_add, map_add, smul_add, add_apply]
theorem qfw (c : ℂ) (G : SchwartzMap V ℂ) (u : V) :
    qaL (c • G) u = c*qaL G u := by
  simp only [qaL, FourierTransform.fourierInv_smul, map_smul, smul_apply,𝕁,smul_eq_mul]
  ring
noncomputable def qda (ℓ : V →L[ℝ] ℝ) (m : V) (G : SchwartzMap V ℂ) :
    SchwartzMap V ℂ := (ℓ m : ℂ) • G + (-1:ℂ) • (∂_{m} G)
theorem qg9 (ℓ : V →L[ℝ] ℝ) (m : V)
    (G : SchwartzMap V ℂ) (u : V) :
    qaL (qda ℓ m G) u =
      ((ℓ m : ℂ)+𝓛*(inner ℝ u m:ℂ))*qaL G u := by
  rw [qda, qmr, qfw,
    qfw, qkj]
  ring
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem qkM (ℓ : V →L[ℝ] ℝ) (F : V → ℂ)
    (hF : HasCompactSupport F) (hFs : ContDiff ℝ ∞ F) (m v : V) :
    qda ℓ m (qdC ℓ F hF hFs) v = 𝒴 (ℓ v : ℂ)*(-fderiv ℝ F v m) := by
  have hlin := 𝔆.hasFDerivAt.comp v ℓ.hasFDerivAt
  have he := hlin.cexp
  have hf := he.mul ((hFs.differentiable (by simp)).differentiableAt.hasFDerivAt (x := v))
  simp only [qda, add_apply, smul_apply, smul_eq_mul,
    SchwartzMap.lineDerivOp_apply_eq_fderiv, qgy]
  change (ℓ m:ℂ)*(𝒴 (ℓ v:ℂ)*F v) +
    -1*(fderiv ℝ (fun v => 𝒴 (ℓ v:ℂ)*F v) v m) = _
  have hd := congrArg (fun A : V →L[ℝ] ℂ => A m) hf.fderiv
  simp only [𝓈, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, smul_eq_mul] at hd
  change (fderiv ℝ (fun x => 𝒴 (ℓ x:ℂ)*F x) v) m = 𝒴 (ℓ v:ℂ)*fderiv ℝ F v m + F v*(𝒴 (ℓ v:ℂ)*(ℓ m:ℂ)) at hd
  rw [hd]
  ring
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem qdb (F : V → ℂ) (hFs : ContDiff ℝ ∞ F) (m : V) :
    ContDiff ℝ ∞ (fun v => -fderiv ℝ F v m) := by
  exact (hFs.fderiv_right (by simp)).clm_apply contDiff_const |>.neg
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem qgk (ℓ : V →L[ℝ] ℝ) (F : V → ℂ)
    (hF : HasCompactSupport F) (hFs : ContDiff ℝ ∞ F) (m : V) :
    qda ℓ m (qdC ℓ F hF hFs) =
      qdC ℓ (fun v => -fderiv ℝ F v m) (hF.fderiv_apply ℝ m |>.neg)
        (qdb F hFs m) := by
  ext v
  exact qkM ℓ F hF hFs m v
theorem qhu (ℓ : V →L[ℝ] ℝ) (F : V → ℂ)
    (hF : HasCompactSupport F) (hFs : ContDiff ℝ ∞ F) (m u : V) :
    qq ℓ (fun v => -fderiv ℝ F v m) (hF.fderiv_apply ℝ m |>.neg)
        (qdb F hFs m) u =
      ((ℓ m:ℂ)+𝓛*(inner ℝ u m:ℂ))*qq ℓ F hF hFs u := by
  unfold qq
  rw [← qgk, qg9]
noncomputable def qI (ms : List V) (F : V → ℂ) : V → ℂ :=
  ms.foldr (fun m H v => -fderiv ℝ H v m) F
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem qbJ (ms : List V) (F : V → ℂ) (hF : HasCompactSupport F) :
    HasCompactSupport (qI ms F) := by
  induction ms with
  | nil => exact hF
  | cons m ms ih => exact (ih.fderiv_apply ℝ m).neg
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem qbR (ms : List V) (F : V → ℂ) (hFs : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (qI ms F) := by
  induction ms with
  | nil => exact hFs
  | cons m ms ih => exact qdb _ ih m
theorem qdE (ℓ : V →L[ℝ] ℝ) (ms : List V) (F : V → ℂ)
    (hF : HasCompactSupport F) (hFs : ContDiff ℝ ∞ F) (u : V) :
    qq ℓ (qI ms F) (qbJ ms F hF)
        (qbR ms F hFs) u =
      (ms.map (fun m => ((ℓ m:ℂ)+𝓛*(inner ℝ u m:ℂ)))).prod *
        qq ℓ F hF hFs u := by
  induction ms with
  | nil => simp [qI]
  | cons m ms ih =>
    change qq ℓ (fun v => -fderiv ℝ (qI ms F) v m) _ _ u = _
    rw [qhu ℓ (qI ms F)
      (qbJ ms F hF) (qbR ms F hFs),ih]
    simp only [Ġ,List.prod_cons,mul_assoc]
theorem qcW (ℓ : V →L[ℝ] ℝ) (ms : List V) (F : V → ℂ)
    (hF : HasCompactSupport F) (hFs : ContDiff ℝ ∞ F) (v : V) :
    (∫ u : V, qq ℓ F hF hFs u *
      (ms.map (fun m => ((ℓ m:ℂ)+𝓛*(inner ℝ u m:ℂ)))).prod * 𝒴 (-(ℓ v:ℂ)-𝓛*(inner ℝ u v:ℂ))) = qI ms F v := by
  rw [← qdt ℓ (qI ms F)
    (qbJ ms F hF) (qbR ms F hFs) v]
  apply integral_congr_ae
  filter_upwards [] with u
  rw [qdE,mul_comm (qq ℓ F hF hFs u)]
end FourierDerivative
noncomputable def qaj {ι : Type*} (B : Finset (Finset ι)) (w : ι → ℂ) : ℂ :=
  ∏ S∈B, (∑ i∈S, w i)^(-((-1:ℤ)^S.card))
noncomputable def qbC {ι : Type*} (B : Finset (Finset ι)) (z : ι → ℂ) : ℂ :=
  ∏ S∈B, ((∑ i∈S, z i)*riemannZeta (1+∑ i∈S, z i))^((-1:ℤ)^S.card)
theorem qlY {ι α : Type*} [Fintype ι] (b : ι → α)
    (R : Finset α) (w : ι → ℂ) :
    qaj (qx b R) w =
      ∏ r∈R, qc6 (𝒝.filter fun i => b i=r) w := by
  classical
  unfold qaj qx qc6
  rw [Finset.prod_biUnion]
  intro r _ s _ hrs
  exact qdn b hrs
theorem qjO {ι : Type*} (B : Finset (Finset ι))
    (w : ι → ℂ) {c : ℂ} (hc : c≠0) {t : ℕ}
    (ht : (∑ S∈B, (-1:ℤ)^S.card) = -(t:ℤ)) :
    qaj B (fun i => c*w i) = c^t*qaj B w := by
  classical
  unfold qaj
  simp_rw [← 𝒦,mul_zpow]
  rw [𝓒,qkw _ _ hc,𝔢,ht,
    neg_neg,zpow_natCast]
theorem qha {ι : Type*} (B : Finset (Finset ι)) (z : ι → ℂ)
    (hz : ∀ S∈B, ∑ i∈S, z i≠0) :
    qb4 B z=qaj B z*qbC B z := by
  classical
  unfold qb4 qaj qbC
  rw [← 𝓒]
  apply 𝓄 rfl
  intro S hS
  rw [mul_zpow,← mul_assoc,← zpow_add₀ (hz S hS),neg_add_cancel,zpow_zero,one_mul]
theorem qhX {ι : Type*} [Fintype ι]
    (B : Finset (Finset ι)) (hB : ∀ S∈B, S.Nonempty) (u : ι → ℝ)
    {U : ℝ} (hU : 0≤U) (hu : ∀ i, |u i|≤U) :
    ‖qaj B (fun i => qz (u i))‖ ≤
      ((max (𝒣 ι) 1:ℕ)*(1+U):ℝ)^B.card := by
  have hbase : (1:ℝ)≤(max (𝒣 ι) 1:ℕ)*(1+U) := by
    have h : (1:ℝ)≤(max (𝒣 ι) 1:ℕ) := by exact_mod_cast le_max_right _ _
    nlinarith
  rw [qaj,norm_prod]
  calc
    _ ≤ ∏ _S∈B, ((max (𝒣 ι) 1:ℕ)*(1+U):ℝ) := by
      apply 𝓉 (fun _ _ => norm_nonneg _)
      intro S hS
      rcases neg_one_pow_eq_or ℤ S.card with h | h
      · rw [h,zpow_neg_one,norm_inv]
        exact (inv_le_one_of_one_le₀ (qft (hB S hS) u)).trans hbase
      · rw [h,neg_neg,zpow_one]
        apply (qfu S u (fun i _ => hu i)).trans
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (𝕙 S).trans (le_max_left _ _)
    _ = _ := by simp
theorem qir {ι : Type*} (B : Finset (Finset ι)) (z : ι → ℂ)
    {c ε : ℝ} (hc : 0<c) (hε : 0≤ε)
    (hz : ∀ S∈B,
      ‖(∑ i∈S, z i)*riemannZeta (1+∑ i∈S, z i)-1‖≤c*ε ∧
      1/2≤‖(∑ i∈S, z i)*riemannZeta (1+∑ i∈S, z i)‖ ∧
      ‖(∑ i∈S, z i)*riemannZeta (1+∑ i∈S, z i)‖≤3/2) :
    ‖qbC B z-1‖ ≤ 2^B.card*(B.card*(2*c*ε)) := by
  apply qlu _ _ (by norm_num : (1:ℝ)≤2)
  · intro S hS
    rcases neg_one_pow_eq_or ℤ S.card with h | h
    · rw [h,zpow_one]
      linarith [(hz S hS).2.2]
    · rw [h,zpow_neg_one,norm_inv]
      exact (inv_le_comm₀ (by linarith [(hz S hS).2.1] :
        0<‖(∑ i∈S, z i)*riemannZeta (1+∑ i∈S, z i)‖) (by norm_num)).mpr
        (by simpa only [one_div] using (hz S hS).2.1)
  · intro S hS
    rcases neg_one_pow_eq_or ℤ S.card with h | h
    · rw [h,zpow_one]
      nlinarith [(hz S hS).1]
    · rw [h,zpow_neg_one]
      exact (qlV (hz S hS).2.1).trans (by nlinarith [(hz S hS).1])
theorem qhY :
    ∃ c>0, ∃ ε>0, ∀ {ι : Type*} [Fintype ι] (B : Finset (Finset ι)),
      (∀ S∈B, S.Nonempty) → ∀ u : ι → ℝ, ∀ {L U : ℝ}, 0<L → 0≤U →
      (∀ i, |u i|≤U) → (𝒣 ι:ℝ)*(1+U)/L<ε →
      ‖qbC B (fun i => qz (u i)/(L:ℂ))-1‖ ≤
        2^B.card*(B.card*(2*c*((𝒣 ι:ℝ)*(1+U)/L))) := by
  obtain ⟨c,hc,ε,hε,hpole⟩ := qhJ
  refine ⟨c,hc,ε,hε,?_⟩
  intro ι _ B hB u L U hL hU hu hsmall
  apply qir B _ hc (by positivity)
  intro S hS
  have hsum : (∑ i∈S, qz (u i)/(L:ℂ)) =
      (∑ i∈S, qz (u i))/(L:ℂ) := (𝓊 _ _ _).symm
  have hnz : (∑ i∈S, qz (u i)/(L:ℂ))≠0 := by
    rw [hsum]
    exact div_ne_zero (qei (hB S hS) u) (by exact_mod_cast hL.ne')
  have hn : ‖∑ i∈S, qz (u i)/(L:ℂ)‖ ≤ (𝒣 ι:ℝ)*(1+U)/L := by
    rw [hsum,norm_div,𝓃,𝒬,abs_of_pos hL]
    apply div_le_div_of_nonneg_right _ hL.le
    apply (qfu S u (fun i _ => hu i)).trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast 𝕙 S) (by positivity)
  have hp := hpole _ hnz (hn.trans_lt hsmall)
  exact ⟨hp.1.trans (mul_le_mul_of_nonneg_left hn hc.le), hp.2⟩
theorem qeR {ι : Type*}
    (B : Finset (Finset ι)) (hB : ∀ S∈B, S.Nonempty) (u : ι → ℝ)
    {t : ℕ} (ht : (∑ S∈B, (-1:ℤ)^S.card) = -(t:ℤ)) {L : ℝ} (hL : 0<L) :
    (L:ℂ)^t*qb4 B (fun i => qz (u i)/(L:ℂ)) =
      qaj B (fun i => qz (u i))*
        qbC B (fun i => qz (u i)/(L:ℂ)) := by
  have hLc : (L:ℂ)≠0 := by exact_mod_cast hL.ne'
  have hnz : ∀ S∈B, ∑ i∈S, qz (u i)/(L:ℂ)≠0 := by
    intro S hS
    rw [← 𝓊]
    exact div_ne_zero (qei (hB S hS) u) hLc
  have hk : qaj B (fun i => qz (u i)/(L:ℂ)) =
      (L:ℂ)⁻¹^t*qaj B (fun i => qz (u i)) := by
    simpa only [div_eq_mul_inv,mul_comm] using
      qjO B (fun i => qz (u i)) (inv_ne_zero hLc) ht
  rw [qha _ _ hnz,hk,inv_pow,← mul_assoc,← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero t hLc),one_mul]
noncomputable def q0 (R y : ℕ) : ℝ := 𝒤 (4*R*qC y+qM R/(y:ℝ))
theorem qhL {ι : Type*} {δ : ℕ} (hδ : δ≤1)
    (A : ℕ → Finset (Finset ι)) (B : Finset (Finset ι))
    (z : ι → ℂ) (hz : ∀ i, 0≤(z i).re) {y R : ℕ} (hy : 0<y)
    (hA : ∀ p : 𝒠, (A p).card≤R) (hB : B.card≤R)
    (hgen : ∀ p : 𝒠, y<(p:ℕ) → A p=B) :
    ‖qav δ A B z‖ ≤ q0 R y := by
  have hf := qcK hδ A B z hz hy hgen
  have ht := qeF (hf.subtype (fun p => p∉qaK y))
  have htail := qg4 hδ A B z hz hy hgen
  have hpref : ‖∏ p∈qaK y, qa1 p δ (A p) B z‖ ≤ 𝒤 (4*R*qC y) := by
    rw [norm_prod]
    calc
      _ ≤ ∏ p∈qaK y, 𝒤 (4*R*(p:ℝ)⁻¹) := by
        apply 𝓉 (fun _ _ => norm_nonneg _)
        intro p _
        apply (qk7 p.property.two_le hδ (A p) B z hz).trans
        apply 𝓡.mpr
        have haR : ((A p).card:ℝ)≤R := by exact_mod_cast hA p
        have hbR : (B.card:ℝ)≤R := by exact_mod_cast hB
        have hp0 : 0≤(p:ℝ)⁻¹ := by positivity
        nlinarith
      _ = _ := by rw [← 𝕐]; congr 1; simp [qC,𝒦]
  have hn : ‖∏' p : {p : 𝒠          // p∉qaK y}, qa1 p.val δ (A p.val) B z‖ ≤ 𝒤        (qM R/(y:ℝ)) := by
    have hh := norm_le_norm_sub_add (∏' p : {p : 𝒠          // p∉qaK y},
      qa1 p.val δ (A p.val) B z) 1
    rw [norm_one] at hh
    have he : 𝒤 (∑' p : {p : 𝒠 // p∉qaK y},
      ‖qa1 p.val δ (A p.val) B z-1‖) ≤ 𝒤 (qM R/(y:ℝ)) := by
      apply 𝓡.mpr
      apply htail.trans
      exact div_le_div_of_nonneg_right (qeG hB) (by positivity)
    linarith
  unfold qav
  rw [qfV (qaK y) hf,norm_mul]
  apply (mul_le_mul hpref hn (norm_nonneg _) (𝓑 _).le).trans_eq
  exact (𝕑 _ _).symm
theorem qfZ {ι : Type*} [Fintype ι] {δ R : ℕ} (hδ : δ≤1)
    (A : ℕ → Finset (Finset ι)) (B : Finset (Finset ι))
    (hA : ∀ p : 𝒠, ∀ S∈A p, S.Nonempty)
    (hR : ∀ p : 𝒠, (A p).card≤R)
    (hB : ∀ S∈B, S.Nonempty) {y : ℕ} (hy : 0<y)
    (hgen : ∀ p : 𝒠, y<(p:ℕ) → A p=B)
    (u : ι → ℝ) {t : ℕ} (ht : (∑ S∈B, (-1:ℤ)^S.card) = -(t:ℤ))
    {L : ℝ} (hL : 0<L) :
    (L:ℂ)^t*(∑' d : qB A,
      qk δ d.val (fun i => qz (u i)/(L:ℂ))) =
      qav δ A B (fun i => qz (u i)/(L:ℂ))*
      qaj B (fun i => qz (u i))*
      qbC B (fun i => qz (u i)/(L:ℂ)) := by
  have hz (i : ι) : (qz (u i)/(L:ℂ)).re = 1/L := by
    simp [qz,Ą]
  have hn (i : ι) : 0≤(qz (u i)/(L:ℂ)).re := by rw [hz]; positivity
  have hH := qa2
    (qcK hδ A B _ hn hy hgen)
  rw [qkI hδ A B _ (by positivity : 0<1/L) hA hR
    (fun i => (hz i).ge) hB hH.hasProd]
  have he := qeR B hB u ht hL
  change (L:ℂ)^t*(qav δ A B _*_) = _
  calc
    _ = qav δ A B _*((L:ℂ)^t*qb4 B _) := by ring
    _ = _ := by rw [he]; ring
theorem qlZ {H H₀ K N : ℂ} {E M Z : ℝ}
    (hE : ‖H-H₀‖≤E) (hM : ‖H₀‖≤M) (hZ : ‖N-1‖≤Z) :
    ‖H*K*N-H₀*K‖ ≤ ‖K‖*(E*(1+Z)+M*Z) := by
  have he0 : 0≤E := (norm_nonneg _).trans hE
  have hM0 : 0≤M := (norm_nonneg _).trans hM
  have hN : ‖N‖≤1+Z := by
    have := norm_le_norm_sub_add N 1
    rw [norm_one] at this
    linarith
  calc
    _ = ‖K*((H-H₀)*N+H₀*(N-1))‖ := by congr 1; ring
    _ ≤ ‖K‖*(‖H-H₀‖*‖N‖+‖H₀‖*‖N-1‖) := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (by
        simpa only [norm_mul] using (norm_add_le ((H-H₀)*N) (H₀*(N-1)))) (norm_nonneg _)
    _ ≤ _ := by gcongr
theorem qhb :
    ∃ c>0, ∃ ε>0, ∀ {ι : Type*} [Fintype ι] {δ R : ℕ}, δ≤1 →
      ∀ (A : ℕ → Finset (Finset ι)) (B : Finset (Finset ι)),
      (∀ p : 𝒠, ∀ S∈A p, S.Nonempty) →
      (∀ p : 𝒠, (A p).card≤R) →
      (∀ S∈B, S.Nonempty) → B.card≤R → ∀ {y : ℕ}, 2≤y →
      (∀ p : 𝒠, y<(p:ℕ) → A p=B) →
      ∀ (u : ι → ℝ) {t : ℕ}, (∑ S∈B, (-1:ℤ)^S.card) = -(t:ℤ) →
      ∀ {L U s : ℝ}, 0<L → 0≤U → (∀ i, |u i|≤U) →
      (𝒣 ι:ℝ)*(1+U)/L<ε →
      (∑ i, ‖qz (u i)/(L:ℂ)‖)≤(y:ℝ)^(-s) →
      ‖(L:ℂ)^t*(∑' d : qB A,
        qk δ d.val (fun i => qz (u i)/(L:ℂ))) -
        qav δ A B (fun _ => 0)*qaj B (fun i => qz (u i))‖ ≤
      ‖qaj B (fun i => qz (u i))‖*
        (qaN R s y*(1+2^B.card*(B.card*(2*c*((𝒣 ι:ℝ)*(1+U)/L))))+
         q0 R y*(2^B.card*(B.card*(2*c*((𝒣 ι:ℝ)*(1+U)/L))))) := by
  obtain ⟨c,hc,ε,hε,hpole⟩ := qhY
  refine ⟨c,hc,ε,hε,?_⟩
  intro ι _ δ R hδ A B hA hR hB hBR y hy hgen u t ht L U s hL hU hu hsmall hzsmall
  rw [qfZ hδ A B hA hR hB (by omega) hgen u ht hL]
  apply qlZ
  · exact qjn hδ A B _
      (fun i => by simp [qz,Ą]; positivity) hy hR hBR hgen hzsmall
  · exact qhL hδ A B _ (by simp) (by omega) hR hBR hgen
  · exact hpole B hB u hL hU hu hsmall
noncomputable def qW {ι : Type*} (B : Finset (Finset ι))
    (u : EuclideanSpace ℝ ι) : ℂ := qaj B (fun i => qz (u i))
theorem qe7 {ι : Type*} [Fintype ι]
    (B : Finset (Finset ι)) (hB : ∀ S∈B, S.Nonempty) : Continuous (qW B) := by
  unfold qW qaj
  apply continuous_finsetProd
  intro S hS
  apply Continuous.zpow₀
  · apply continuous_finsetSum
    intro i _
    unfold qz
    fun_prop
  · intro u
    exact Or.inl (qei (hB S hS) (fun i => u i))
theorem qdK {ι : Type*} [Fintype ι]
    (B : Finset (Finset ι)) (hB : ∀ S∈B, S.Nonempty) (u : EuclideanSpace ℝ ι) :
    ‖qW B u‖ ≤ ((max (𝒣 ι) 1:ℕ):ℝ)^B.card*
      2^(B.card-1)*(1+‖u‖^B.card) := by
  apply (qhX B hB (fun i => u i) (norm_nonneg _)
    (fun i => by simpa only [𝒬] using PiLp.norm_apply_le u i)).trans
  rw [mul_pow,mul_assoc]
  gcongr
  simpa only [one_pow] using add_pow_le (by norm_num : (0:ℝ)≤1) (norm_nonneg u) B.card
theorem qeq {ι : Type*} [Fintype ι]
    (Φ : SchwartzMap (EuclideanSpace ℝ ι) ℂ) (k : ℕ) :
    Integrable (fun u => ‖Φ u‖*(1+‖u‖^k)) := by
  have hi := Φ.integrable.norm.add (SchwartzMap.integrable_pow_mul volume Φ k)
  apply hi.congr
  filter_upwards [] with u
  dsimp; ring
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
theorem qbW {ι : Type*} [Fintype ι]
    (Φ : SchwartzMap (EuclideanSpace ℝ ι) ℂ)
    (B : Finset (Finset ι)) (hB : ∀ S∈B, S.Nonempty) :
    Integrable (fun u => Φ u*qW B u) := by
  have hm := (qeq Φ B.card).const_mul
    (((max (𝒣 ι) 1:ℕ):ℝ)^B.card*2^(B.card-1))
  apply hm.mono' ((Φ.continuous.mul (qe7 B hB)).aestronglyMeasurable)
  filter_upwards [] with u
  simp only [Pi.mul_apply]
  rw [norm_mul]
  calc
    _ ≤ ‖Φ u‖*(((max (𝒣 ι) 1:ℕ):ℝ)^B.card*2^(B.card-1)*(1+‖u‖^B.card)) :=
      mul_le_mul_of_nonneg_left (qdK B hB u) (norm_nonneg _)
    _ = _ := by ring
noncomputable def qE {ι : Type*} [Fintype ι]
    (Φ : SchwartzMap (EuclideanSpace ℝ ι) ℂ) (B : Finset (Finset ι)) : ℂ :=
  ∫ u, Φ u*qW B u
noncomputable def qbX {ι : Type*} [Fintype ι]
    (Φ : SchwartzMap (EuclideanSpace ℝ ι) ℂ) (B : Finset (Finset ι)) : ℝ :=
  ∫ u, ‖Φ u*qW B u‖
theorem qjP {ι : Type*} [Fintype ι]
    (Φ : SchwartzMap (EuclideanSpace ℝ ι) ℂ)
    (B : Finset (Finset ι)) (hB : ∀ S∈B, S.Nonempty)
    (S : Set (EuclideanSpace ℝ ι)) (hS : MeasurableSet S)
    (f : EuclideanSpace ℝ ι → ℂ) (hf : IntegrableOn (fun u => Φ u*f u) S)
    (H : ℂ) {E : ℝ} (hE : 0≤E)
    (he : ∀ u∈S, ‖f u-H*qW B u‖≤‖qW B u‖*E) :
    ‖(∫ u in S, Φ u*f u)-H*(∫ u in S, Φ u*qW B u)‖ ≤
      qbX Φ B*E := by
  have hi := qbW Φ B hB
  have hH : IntegrableOn (fun u => Φ u*(H*qW B u)) S := by
    simpa only [mul_left_comm] using (hi.const_mul H).integrableOn (s:=S)
  have hiH : H*(∫ u in S, Φ u*qW B u) =
      ∫ u in S, Φ u*(H*qW B u) := by
    rw [← integral_const_mul]
    congr 1; ext u; ring
  rw [hiH,← integral_sub hf hH]
  calc
    _ ≤ ∫ u in S, ‖Φ u*f u-Φ u*(H*qW B u)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u in S, ‖Φ u*qW B u‖*E := by
      apply integral_mono_ae (hf.sub hH).norm (hi.norm.mul_const E).integrableOn
      filter_upwards [ae_restrict_mem hS] with u hu
      simp only [Pi.sub_apply]
      rw [← mul_sub,norm_mul,norm_mul]
      nlinarith [mul_le_mul_of_nonneg_left (he u hu) (norm_nonneg (Φ u))]
    _ ≤ ∫ u, ‖Φ u*qW B u‖*E :=
      setIntegral_le_integral (hi.norm.mul_const E) (by filter_upwards [] with u; positivity)
    _ = qbX Φ B*E := by rw [integral_mul_const]; rfl
theorem qcE (R : ℕ) {s : ℝ} (hs : 0<s) :
    Tendsto (fun y : ℕ => q0 R y/(y:ℝ)^s) atTop (𝓝 0) := by
  let c : ℝ := 𝒤 1
  let a : ℝ := 4*R*c
  let M : ℝ := 𝒤 (a+qM R)
  have hlim := (qck a hs).const_mul M
  apply squeeze_zero' _ _ (by simpa only [mul_zero] using hlim)
  · filter_upwards [] with y
    unfold q0
    positivity
  · have ht := 𝒻.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    filter_upwards [qc5,
      ht.eventually_ge_atTop 1,
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop 1] with y hr hl hy
    change 1≤𝒜 (y:ℝ) at hl
    have hly : 0<𝒜 (y:ℝ) := by linarith
    have hr' : qC y ≤ c*(1+𝒜        (𝒜        y)) := by
      simpa only [qe6,c] using hr
    have hK : qM R/(y:ℝ)≤qM R :=
      div_le_self (qbp R) hy
    have hb : q0 R y ≤ M*(𝒜 (y:ℝ))^a := by
      calc
        _ ≤ 𝒤 (4*R*(c*(1+𝒜 (𝒜 y)))+qM R) := by
          unfold q0
          gcongr
        _ = _ := by
          rw [𝓼 hly]
          dsimp only [M,a]
          rw [← 𝕑]
          congr 1
          ring
    calc
      _ ≤ (M*(𝒜 (y:ℝ))^a)/(y:ℝ)^s :=
        div_le_div_of_nonneg_right hb (𝔎 (by positivity) _)
      _ = M*((𝒜 (y:ℝ))^a/(y:ℝ)^s) := by ring
noncomputable def qbr (R : ℕ) (c s : ℝ) (y : ℕ) : ℝ :=
  qaN R s y*(1+(2^R*(R*(2*c)))*(y:ℝ)^(-s))+
    q0 R y*(2^R*(R*(2*c)))*(y:ℝ)^(-s)
theorem qjQ (R : ℕ) (c : ℝ) {s : ℝ} (hs : 0<s) :
    Tendsto (qbr R c s) atTop (𝓝 0) := by
  have hy : Tendsto (fun y : ℕ => (y:ℝ)^(-s)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hs).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h₁ := (qjo R hs).mul
    ((tendsto_const_nhds (x:=(1:ℝ))).add (hy.const_mul (2^R*(R*(2*c)))))
  have h₂ := (qcE R hs).mul_const (2^R*(R*(2*c)))
  have he : (fun y : ℕ => q0 R y/(y:ℝ)^s*(2^R*(R*(2*c)))) =
      (fun y : ℕ => q0 R y*(2^R*(R*(2*c)))*(y:ℝ)^(-s)) := by
    ext y
    rw [𝔫 (by positivity : (0:ℝ)≤y)]
    ring
  rw [he] at h₂
  unfold qbr
  simpa only [zero_mul,mul_zero,add_zero,zero_add] using h₁.add h₂
theorem qd5 {ι : Type*} [Fintype ι]
    (Φ : SchwartzMap (EuclideanSpace ℝ ι) ℂ)
    (B : Finset (Finset ι)) (hB : ∀ S∈B, S.Nonempty) (k : ℕ) :
    Integrable (fun u => ‖u‖^k*‖Φ u*qW B u‖) := by
  have hi := ((SchwartzMap.integrable_pow_mul volume Φ k).add
    (SchwartzMap.integrable_pow_mul volume Φ (k+B.card))).const_mul
    (((max (𝒣 ι) 1:ℕ):ℝ)^B.card*2^(B.card-1))
  apply hi.mono' ((continuous_norm.pow k).mul
    ((Φ.continuous.mul (qe7 B hB)).norm)).aestronglyMeasurable
  filter_upwards [] with u
  simp only [Pi.mul_apply,Pi.pow_apply,Pi.add_apply]
  rw [Real.norm_of_nonneg (by positivity),norm_mul]
  calc
    _ ≤ ‖u‖^k*(‖Φ u‖*((((max (𝒣 ι) 1:ℕ):ℝ)^B.card*
      2^(B.card-1))*(1+‖u‖^B.card))) := by
      gcongr; exact qdK B hB u
    _ = _ := by rw [pow_add]; ring
theorem qiQ {V : Type*} [NormedAddCommGroup V]
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) (f : V → ℂ)
    (hf : Integrable f μ) (k : ℕ) (hk : Integrable (fun u => ‖u‖^k*‖f u‖) μ)
    {U : ℝ} (hU : 0<U) :
    ‖∫ u in {u | U<‖u‖}, f u ∂μ‖ ≤ (∫ u, ‖u‖^k*‖f u‖ ∂μ)/U^k := by
  let S : Set V := {u | U<‖u‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_norm.measurable
  have hbound : ∀ᵐ u ∂μ.restrict S, ‖f u‖≤(U^k)⁻¹*(‖u‖^k*‖f u‖) := by
    filter_upwards [ae_restrict_mem hS] with u hu
    have hp : U^k≤‖u‖^k := pow_le_pow_left₀ hU.le hu.le k
    have hdiv : 1≤(U^k)⁻¹*‖u‖^k := by
      rw [← div_eq_inv_mul]
      exact (one_le_div (pow_pos hU k)).mpr hp
    calc
      _ ≤ ((U^k)⁻¹*‖u‖^k)*‖f u‖ := by nlinarith [norm_nonneg (f u)]
      _ = _ := by ring
  calc
    _ ≤ ∫ u in S, ‖f u‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ u in S, (U^k)⁻¹*(‖u‖^k*‖f u‖) ∂μ :=
      integral_mono_ae hf.integrableOn.norm ((hk.const_mul _).integrableOn) hbound
    _ ≤ ∫ u, (U^k)⁻¹*(‖u‖^k*‖f u‖) ∂μ :=
      setIntegral_le_integral (hk.const_mul _) (by filter_upwards [] with u; positivity)
    _ = _ := by rw [integral_const_mul]; ring
theorem qiR {ι : Type*} [Fintype ι]
    (Φ : SchwartzMap (EuclideanSpace ℝ ι) ℂ)
    (B : Finset (Finset ι)) (hB : ∀ S∈B, S.Nonempty) (k : ℕ)
    {U : ℝ} (hU : 0<U) :
    ‖∫ u in {u | U<‖u‖}, Φ u*qW B u‖ ≤
      (∫ u, ‖u‖^k*‖Φ u*qW B u‖)/U^k :=
  qiQ volume _ (qbW Φ B hB) k
    (qd5 Φ B hB k) hU
theorem qe8 (R : ℕ) (s : ℝ) {y : ℕ} (hy : 1≤y) :
    0≤qaN R s y := by
  have hl : 0≤𝒜 (y:ℝ) := 𝒪 (by exact_mod_cast hy)
  have hp := qct y
  have he : 0≤𝒤 (qM R/(y:ℝ))-1 :=
    sub_nonneg.mpr (𝔅 (by
      exact div_nonneg (qbp R) (by positivity)))
  unfold qaN
  positivity
theorem qkk (R : ℕ) {c : ℝ} (hc : 0≤c) (s : ℝ)
    {y : ℕ} (hy : 1≤y) : 0≤qbr R c s y := by
  have he := qe8 R s hy
  have hm : 0≤q0 R y := (𝓑 _).le
  unfold qbr
  positivity
theorem qiS {ι : Type*} [Fintype ι] (u : ι → ℝ)
    {L U : ℝ} (hL : 0<L) (hu : ∀ i, |u i|≤U) :
    (∑ i, ‖qz (u i)/(L:ℂ)‖) ≤ (𝒣 ι:ℝ)*(1+U)/L := by
  calc
    _ ≤ ∑ _i : ι, (1+U)/L := by
      apply 𝒨
      intro i _
      rw [norm_div,𝓃,𝒬,abs_of_pos hL]
      apply div_le_div_of_nonneg_right _ hL.le
      exact (qkx (u i)).trans (by linarith [hu i])
    _ = _ := by simp; ring
theorem qez :
    ∃ c>0, ∃ ε>0, ∀ {ι : Type*} [Fintype ι] {δ R : ℕ}, δ≤1 →
      ∀ (A : ℕ → Finset (Finset ι)) (B : Finset (Finset ι)),
      (∀ p : 𝒠, ∀ S∈A p, S.Nonempty) →
      (∀ p : 𝒠, (A p).card≤R) →
      (∀ S∈B, S.Nonempty) → B.card≤R → ∀ {y : ℕ}, 2≤y →
      (∀ p : 𝒠, y<(p:ℕ) → A p=B) →
      ∀ (u : ι → ℝ) {t : ℕ}, (∑ S∈B, (-1:ℤ)^S.card) = -(t:ℤ) →
      ∀ {L U s : ℝ}, 0<L → 0≤U → (∀ i, |u i|≤U) →
      (𝒣 ι:ℝ)*(1+U)/L<ε →
      (𝒣 ι:ℝ)*(1+U)/L≤(y:ℝ)^(-s) →
      ‖(L:ℂ)^t*(∑' d : qB A,
        qk δ d.val (fun i => qz (u i)/(L:ℂ))) -
        qav δ A B (fun _ => 0)*qaj B (fun i => qz (u i))‖ ≤
      ‖qaj B (fun i => qz (u i))‖*qbr R c s y := by
  obtain ⟨c,hc,ε,hε,hcore⟩ := qhb
  refine ⟨c,hc,ε,hε,?_⟩
  intro ι _ δ R hδ A B hA hR hB hBR y hy hgen u t ht L U s hL hU hu hsmall hzsmall
  apply (hcore hδ A B hA hR hB hBR hy hgen u ht hL hU hu hsmall
    ((qiS u hL hu).trans hzsmall)).trans
  have hE := qe8 R s (show 1≤y by omega)
  have hCB : (B.card:ℝ)≤R := by exact_mod_cast hBR
  have h2 : (2:ℝ)^B.card≤2^R := pow_le_pow_right₀ (by norm_num) hBR
  have hζ : 2^B.card*(B.card*(2*c*((𝒣            ι:ℝ)*(1+U)/L))) ≤
      (2^R*(R*(2*c)))*(y:ℝ)^(-s) := by
    calc
      _ ≤ 2^R*(R*(2*c*(y:ℝ)^(-s))) := by gcongr
      _ = _ := by ring
  unfold qbr
  have hM : 0≤q0 R y := (𝓑            _).le
  have hmul := mul_le_mul_of_nonneg_left hζ hM
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (add_le_add_right hζ 1) hE
  · calc
      _ ≤ q0 R y*((2^R*(R*(2*c)))*(y:ℝ)^(-s)) := hmul
      _ = _ := by ring
theorem qgl {ι : Type*} [Fintype ι] {δ R : ℕ}
    (hδ : δ≤1) (A : ℕ → Finset (Finset ι)) {L : ℝ} (hL : 0<L)
    (hA : ∀ p : 𝒠, ∀ S∈A p, S.Nonempty)
    (hR : ∀ p : 𝒠, (A p).card≤R)
    (Φ : SchwartzMap (EuclideanSpace ℝ ι) ℂ) :
    Integrable (fun u => Φ u * (∑' d : qB A,
      qk δ d.val (qab L u))) := by
  exact Φ.integrable.mul_bdd
    (qdW hδ A hL hA hR).aestronglyMeasurable
    (𝔝 (qdX hδ A hL hA hR))
theorem qjR {V : Type*} [MeasurableSpace V]
    (μ : Measure V) (f g : V → ℂ) (hf : Integrable f μ) (hg : Integrable g μ)
    (S : Set V) (hS : MeasurableSet S) (H : ℂ) {E : ℝ}
    (he : ‖(∫ u in S, f u ∂μ)-H*(∫ u in S, g u ∂μ)‖≤E) :
    ‖(∫ u, f u ∂μ)-H*(∫ u, g u ∂μ)‖ ≤
      E + ‖∫ u in Sᶜ, f u ∂μ‖ + ‖H‖*‖∫ u in Sᶜ, g u ∂μ‖ := by
  rw [← integral_add_compl hS hf,← integral_add_compl hS hg]
  calc
    _ = ‖((∫ u in S, f u ∂μ)-H*(∫ u in S, g u ∂μ)) +
      ((∫ u in Sᶜ, f u ∂μ)-H*(∫ u in Sᶜ, g u ∂μ))‖ := by congr 1; ring
    _ ≤ ‖(∫ u in S, f u ∂μ)-H*(∫ u in S, g u ∂μ)‖ +
      ‖(∫ u in Sᶜ, f u ∂μ)-H*(∫ u in Sᶜ, g u ∂μ)‖ := norm_add_le _ _
    _ ≤ E + (‖∫ u in Sᶜ, f u ∂μ‖ + ‖H‖*‖∫ u in Sᶜ, g u ∂μ‖) := by
      apply add_le_add he
      simpa only [norm_mul] using norm_sub_le (∫ u in Sᶜ, f u ∂μ)
        (H*(∫ u in Sᶜ, g u ∂μ))
    _ = _ := by ring
theorem qfl :
    ∃ c>0, ∃ ε>0, ∀ {ι : Type*} [Fintype ι] {δ R : ℕ}, δ≤1 →
      ∀ (A : ℕ → Finset (Finset ι)) (B : Finset (Finset ι)),
      (∀ p : 𝒠, ∀ S∈A p, S.Nonempty) →
      (∀ p : 𝒠, (A p).card≤R) →
      (∀ S∈B, S.Nonempty) → B.card≤R → ∀ {y : ℕ}, 2≤y →
      (∀ p : 𝒠, y<(p:ℕ) → A p=B) →
      ∀ (Φ : SchwartzMap (EuclideanSpace ℝ ι) ℂ) {t : ℕ},
      (∑ S∈B, (-1:ℤ)^S.card) = -(t:ℤ) →
      ∀ {L U s : ℝ}, 0<L → 0<U →
      (𝒣 ι:ℝ)*(1+U)/L<ε →
      (𝒣 ι:ℝ)*(1+U)/L≤(y:ℝ)^(-s) → ∀ k₁ k₂ : ℕ,
      ‖(L:ℂ)^t*(∫ u, Φ u*(∑' d : qB A,
        qk δ d.val (qab L u))) -
        qav δ A B (fun _ => 0)*qE Φ B‖ ≤
      qbX Φ B*qbr R c s y +
      L^t*(𝒤 ((2*R)*𝒜 (riemannZeta ((1+L⁻¹:ℝ):ℂ)).re)/U^k₁)*
        (∫ u, ‖u‖^k₁*‖Φ u‖) +
      q0 R y*(∫ u, ‖u‖^k₂*‖Φ u*qW B u‖)/U^k₂ := by
  obtain ⟨c,hc,ε,hε,hcore⟩ := qez
  refine ⟨c,hc,ε,hε,?_⟩
  intro ι _ δ R hδ A B hA hR hB hBR y hy hgen Φ t ht L U s hL hU hsmall hysmall k₁ k₂
  let T := fun u : EuclideanSpace ℝ ι => ∑' d : qB A,
    qk δ d.val (qab L u)
  let S : Set (EuclideanSpace ℝ ι) := {u | ‖u‖≤U}
  have hS : MeasurableSet S := measurableSet_le continuous_norm.measurable measurable_const
  have hSc : Sᶜ={u | U<‖u‖} := by ext u; simp [S]
  have hT : Integrable (fun u => Φ u*T u) := qgl hδ A hL hA hR Φ
  have hcT : Integrable (fun u => Φ u*((L:ℂ)^t*T u)) := by
    simpa only [mul_left_comm] using hT.const_mul ((L:ℂ)^t)
  have hK := qbW Φ B hB
  have hpoint : ∀ u∈S, ‖(L:ℂ)^t*T u-qav δ A B (fun _ => 0)*
      qW B u‖≤‖qW B u‖*qbr R c s y := by
    intro u hu
    have hui : ∀ i, |u i|≤U := by
      intro i
      have hh : |u i|≤‖u‖ := by simpa only [𝒬] using PiLp.norm_apply_le u i
      exact hh.trans hu
    exact hcore hδ A B hA hR hB hBR hy hgen (fun i => u i) ht hL hU.le hui hsmall hysmall
  have he := qjP Φ B hB S hS (fun u => (L:ℂ)^t*T u)
    hcT.integrableOn (qav δ A B (fun _ => 0))
    (qkk R hc.le s (y:=y) (by omega)) hpoint
  have hall := qjR volume (fun u => Φ u*((L:ℂ)^t*T u))
    (fun u => Φ u*qW B u) hcT hK S hS
    (qav δ A B (fun _ => 0)) he
  have hid : ∀ D : Set (EuclideanSpace ℝ ι),
      (∫ u in D, Φ u*((L:ℂ)^t*T u)) = (L:ℂ)^t*∫ u in D, Φ u*T u := by
    intro D
    rw [← integral_const_mul]
    congr 1; ext u; ring
  have hidall : (∫ u, Φ u*((L:ℂ)^t*T u))=(L:ℂ)^t*∫ u, Φ u*T u := by
    rw [← integral_const_mul]
    congr 1; ext u; ring
  rw [hidall,hid,hSc] at hall
  apply hall.trans
  rw [norm_mul,norm_pow,𝓃,𝒬,abs_of_pos hL]
  apply add_le_add
  · apply add_le_add_right
    have hb := qiP hδ A hL hU hA hR Φ k₁
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb (pow_nonneg hL.le t)
  · have hH := qhL hδ A B (fun _ => (0:ℂ)) (by intro i; simp)
      (y:=y) (by omega) hR hBR hgen
    have hb := qiR Φ B hB k₂ hU
    calc
      _ ≤ q0 R y*((∫ u, ‖u‖^k₂*‖Φ u*qW B u‖)/U^k₂) :=
        mul_le_mul hH hb (norm_nonneg _) (𝓑 _).le
      _ = _ := by ring
noncomputable def qar (b : ℕ) (L : ℝ) : ℕ := ⌊L^b⌋₊
noncomputable def qaY (b : ℕ) : ℝ := (4*(b:ℝ))⁻¹
theorem qfx {b : ℕ} (hb : 0<b) : 0<qaY b := by
  unfold qaY
  positivity
theorem qdY {b : ℕ} (hb : 0<b) :
    Tendsto (qar b) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_pow_atTop (by omega : b≠0))
theorem qla (C : ℝ) {L : ℝ} (hL : 0<L) :
    C*(1+𝓓 L)/L = C*(L^(-1:ℝ)+L^(-(1/2):ℝ)) := by
  have hp : L^(1/2:ℝ)/L = L^(-(1/2):ℝ) := by
    calc
      _ = L^(1/2:ℝ)/L^(1:ℝ) := by rw [𝓩]
      _ = L^((1/2:ℝ)-1) := (𝕇 hL _ _).symm
      _ = _ := by norm_num
  rw [ā,Real.rpow_neg_one,← hp]
  ring
theorem qkN (C : ℝ) :
    Tendsto (fun L : ℝ => C*(1+𝓓 L)/L) atTop (𝓝 0) := by
  have h₁ := tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1)
  have h₂ := tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)
  have hh := (h₁.add h₂).const_mul C
  simp only [add_zero,mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  exact (qla C hL).symm
theorem qkO (C : ℝ) {L : ℝ} (hL : 0<L) :
    (C*(1+𝓓 L)/L)/(L^(-(1/4):ℝ)) =
      C*(L^(-(3/4):ℝ)+L^(-(1/4):ℝ)) := by
  rw [qla C hL,mul_div_assoc,add_div,← 𝕇 hL,← 𝕇 hL]
  norm_num
theorem qgJ (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, C*(1+𝓓 L)/L≤L^(-(1/4):ℝ) := by
  have h₁ := tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/4)
  have h₂ := tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)
  have hh := (h₁.add h₂).const_mul C
  simp only [add_zero,mul_zero] at hh
  filter_upwards [hh.eventually_lt_const zero_lt_one,eventually_gt_atTop (0:ℝ)] with L h hL
  apply (div_le_one (𝕘 hL _)).mp
  rw [qkO C hL]
  exact h.le
theorem qkP {b : ℕ} (hb : 0<b) {L : ℝ} (hL : 1≤L) :
    L^(-(1/4):ℝ) ≤ (qar b L:ℝ)^(-qaY b) := by
  have hLb : 1≤L^b := one_le_pow₀ hL
  have hy : 0<(qar b L:ℝ) := by
    have : 1≤qar b L := (Nat.one_le_floor_iff _).mpr hLb
    exact_mod_cast (show 0<qar b L by omega)
  have hyle : (qar b L:ℝ)≤L^b := 𝔥 (by positivity)
  have hb0 : (b:ℝ)≠0 := by exact_mod_cast hb.ne'
  have hexp : (b:ℝ)*(-qaY b)=-(1/4:ℝ) := by
    unfold qaY
    field_simp
  calc
    _ = L^((b:ℝ)*(-qaY b)) := by rw [hexp]
    _ = (L^b)^(-qaY b) := by
      rw [Real.rpow_mul (by linarith),𝔤]
    _ ≤ _ := 𝖀 hy hyle (by
      have := qfx hb; linarith)
theorem qhv {b : ℕ} (hb : 0<b) (C : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ L : ℝ in atTop, 0<L ∧ 2≤qar b L ∧
      C*(1+𝓓 L)/L<ε ∧
      C*(1+𝓓 L)/L≤(qar b L:ℝ)^(-qaY b) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (qdY hb).eventually (eventually_ge_atTop 2),
    (qkN C).eventually_lt_const hε,
    qgJ C] with L hL hy hεL hbound
  exact ⟨by linarith,hy,hεL,hbound.trans (qkP hb hL)⟩
theorem qhZ (a : ℕ → ℝ)
    (ha : Tendsto (fun y : ℕ => a y/(y:ℝ)) atTop (𝓝 0)) :
    ∀ᶠ y : ℕ in atTop, a y≤y := by
  filter_upwards [ha.eventually_lt_const zero_lt_one,eventually_ge_atTop 1] with y h hy
  exact ((div_le_one (by exact_mod_cast hy : 0<(y:ℝ))).mp h.le)
theorem qe9 (a : ℕ → ℝ)
    (ha : Tendsto (fun y : ℕ => a y/(y:ℝ)) atTop (𝓝 0))
    {b : ℕ} (hb : 0<b) :
    ∀ᶠ L : ℝ in atTop, a (qar b L)≤L^b := by
  filter_upwards [(qdY hb).eventually (qhZ a ha),
    eventually_ge_atTop (0:ℝ)] with L h hL
  exact h.trans (𝔥 (pow_nonneg hL b))
theorem qlP {L : ℝ} (hL : 0≤L) (n : ℕ) :
    (𝓓 L)^(2*n) = L^n := by rw [pow_mul,𝕰 hL]
theorem qkQ {L Z I : ℝ} (hL : 0<L) (hI : 0≤I) (R t : ℕ)
    (hZ : Z≤((3/2:ℝ)*L)^(2*R)) :
    L^t*(Z/(𝓓 L)^(2*(2*R+t+1)))*I≤((3/2:ℝ)^(2*R)*I)/L := by
  rw [qlP hL.le]
  calc
    _ ≤ L^t*((((3/2:ℝ)*L)^(2*R))/L^(2*R+t+1))*I := by gcongr
    _ = _ := by rw [mul_pow,pow_add,pow_add,pow_one]; field_simp
theorem qkR {L Z I : ℝ} (hL : 0<L) (hI : 0≤I) (b : ℕ)
    (hZ : Z≤L^b) :
    Z*I/(𝓓 L)^(2*(b+1))≤I/L := by
  rw [qlP hL.le]
  calc
    _ ≤ L^b*I/L^(b+1) := by gcongr
    _ = _ := by rw [pow_succ]; field_simp
theorem qcc {ι : Type*} [Fintype ι]
    (Φ : SchwartzMap (EuclideanSpace ℝ ι) ℂ) (B : Finset (Finset ι))
    (hB : ∀ S∈B, S.Nonempty) (R t b : ℕ) (hBR : B.card≤R) (hb : 0<b)
    (ht : (∑ S∈B, (-1:ℤ)^S.card) = -(t:ℤ)) :
    ∃ E : ℝ → ℝ, Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ L : ℝ in atTop, ∀ δ : ℕ, δ≤1 → ∀ A : ℕ → Finset (Finset ι),
      (∀ p : 𝒠, ∀ S∈A p, S.Nonempty) →
      (∀ p : 𝒠, (A p).card≤R) →
      (∀ p : 𝒠, qar b L<(p:ℕ) → A p=B) →
      ‖(L:ℂ)^t*(∫ u, Φ u*(∑' d : qB A,
        qk δ d.val (qab L u))) -
        qav δ A B (fun _ => 0)*qE Φ B‖ ≤ E L := by
  obtain ⟨c,hc,ε,hε,hformula⟩ := qfl
  obtain ⟨L₀,hL₀,hz⟩ := qgj
  let I₁ : ℝ := (3/2:ℝ)^(2*R)*(∫ u, ‖u‖^(2*(2*R+t+1))*‖Φ u‖)
  let I₂ : ℝ := ∫ u, ‖u‖^(2*(b+1))*‖Φ u*qW B u‖
  let E : ℝ → ℝ := fun L => qbX Φ B*
    qbr R c (qaY b) (qar b L) + I₁/L + I₂/L
  refine ⟨E,?_,?_⟩
  · have hcore := ((qjQ R c (qfx hb)).comp
      (qdY hb)).const_mul (qbX Φ B)
    have h₁ : Tendsto (fun L : ℝ => I₁/L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h₂ : Tendsto (fun L : ℝ => I₂/L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa only [mul_zero,add_zero,𝒷,E] using (hcore.add h₁).add h₂
  · have hM : Tendsto (fun y : ℕ => q0 R y/(y:ℝ)) atTop (𝓝 0) := by
      simpa only [𝓩] using qcE R zero_lt_one
    filter_upwards [qhv hb (𝒣 ι:ℝ) hε,
      qe9 (q0 R) hM hb,
      eventually_ge_atTop L₀] with L hscale hmajor hLL₀
    intro δ hδ A hA hR hgen
    obtain ⟨hL,hy,hsmall,hysmall⟩ := hscale
    have hbound := hformula hδ A B hA hR hB hBR hy hgen Φ ht hL
      (Real.sqrt_pos.mpr hL) hsmall hysmall (2*(2*R+t+1)) (2*(b+1))
    apply hbound.trans
    apply add_le_add
    · apply add_le_add_right
      exact qkQ hL (integral_nonneg (fun _ => by positivity)) R t (hz L hLL₀ R)
    · exact qkR hL (integral_nonneg (fun _ => by positivity)) b hmajor
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
section FourierLaplace
open scoped FourierTransform SchwartzMap ContDiff
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
noncomputable def qv (ℓ : V →L[ℝ] ℝ) (m u : V) : ℂ :=
  (ℓ m:ℂ)+𝓛*(inner ℝ u m:ℂ)
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
@[simp] theorem qhM (ℓ : V →L[ℝ] ℝ) (m u : V) :
    (qv ℓ m u).re = ℓ m := by simp [qv]
noncomputable def qaQ {α : Type*} [Fintype α] (m : α → V) (y : α → ℝ) : V :=
  ∑ i, y i • m i
noncomputable def qD (α : Type*) [Fintype α] : Measure (α → ℝ) :=
  Measure.pi (fun _ : α => volume.restrict (Ioi 0))
instance {α : Type*} [Fintype α] : SigmaFinite (qD α) := by
  unfold qD
  infer_instance
theorem qaO (α : Type*) [Fintype α] :
    qD α = volume.restrict (Set.pi univ (fun _ : α => Ioi (0:ℝ))) := by
  rw [volume_pi,Measure.restrict_pi_pi]
  rfl
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem qkS {α : Type*} [Fintype α] (ℓ : V →L[ℝ] ℝ)
    (m : α → V) (u : V) (y : α → ℝ) :
    (∏ i, 𝒴 (-qv ℓ (m i) u * (y i:ℂ))) = 𝒴 (-(ℓ (qaQ m y):ℂ)-𝓛*(inner ℝ u (qaQ m y):ℂ)) := by
  rw [← 𝕎]
  congr 1
  simp only [qaQ,map_sum,map_smul,smul_eq_mul,inner_sum,inner_smul_right, 𝓇,𝒾]
  rw [← 𝔢,𝒦,← 𝓆]
  apply 𝒡 rfl
  intro i _
  unfold qv
  ring
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem qjS {α : Type*} [Fintype α] (ℓ : V →L[ℝ] ℝ)
    (m : α → V) (u : V) (y : α → ℝ) :
    ‖∏ i, 𝒴 (-qv ℓ (m i) u * (y i:ℂ))‖ =
      ∏ i, 𝒤 (-ℓ (m i) * y i) := by
  rw [norm_prod]
  apply 𝓄 rfl
  intro i _
  simp [𝔋,qv]
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem qh0 {α : Type*} [Fintype α]
    (ℓ : V →L[ℝ] ℝ) (m : α → V) (hm : ∀ i, 0<ℓ (m i)) (u : V) :
    (∫ y, ∏ i, 𝒴 (-qv ℓ (m i) u * (y i:ℂ))
      ∂qD α) = ∏ i, (qv ℓ (m i) u)⁻¹ := by
  rw [qD,integral_fintype_prod_eq_prod
    (fun i (y : ℝ) => 𝒴 (-qv ℓ (m i) u * (y:ℂ)))]
  apply 𝓄 rfl
  intro i _
  simpa using integral_exp_mul_complex_Ioi (a:=-qv ℓ (m i) u)
    (by simp [hm i]) 0
theorem qfm {α : Type*} [Fintype α]
    (Ψ : SchwartzMap V ℂ) (ℓ : V →L[ℝ] ℝ) (m : α → V) (hm : ∀ i, 0<ℓ (m i)) :
    Integrable (fun z : V × (α → ℝ) => Ψ z.1 *
      ∏ i, 𝒴 (-qv ℓ (m i) z.1 * (z.2 i:ℂ)))
      (volume.prod (qD α)) := by
  have he : Integrable (fun y : α → ℝ => ∏ i, 𝒤 (-ℓ (m i)*y i))
      (qD α) := by
    exact Integrable.fintype_prod (f := fun i y => 𝒤 (-ℓ (m i)*y))
      (μ := fun _ => volume.restrict (Ioi 0))
      (fun i => integrableOn_exp_mul_Ioi (by linarith [hm i]) 0)
  have hb := (Ψ.integrable (μ := volume)).norm.mul_prod he
  apply hb.mono'
  · apply Continuous.aestronglyMeasurable
    apply Continuous.mul (Ψ.continuous.comp continuous_fst)
    apply continuous_finsetProd
    intro i _
    unfold qv
    fun_prop
  · filter_upwards [] with z
    rw [norm_mul,qjS]
theorem qfa {α : Type*} [Fintype α]
    (Ψ : SchwartzMap V ℂ) (ℓ : V →L[ℝ] ℝ) (m : α → V) (hm : ∀ i, 0<ℓ (m i)) :
    (∫ u : V, Ψ u*(∏ i, (qv ℓ (m i) u)⁻¹)) =
      ∫ y, (∫ u : V, Ψ u * 𝒴 (-(ℓ (qaQ m y):ℂ)-𝓛*(inner ℝ u (qaQ m y):ℂ)))
        ∂qD α := by
  calc
    _ = ∫ u : V, ∫ y, Ψ u*(∏ i, 𝒴 (-qv ℓ (m i) u * (y i:ℂ)))
        ∂qD α := by
      apply integral_congr_ae
      filter_upwards [] with u
      rw [integral_const_mul,qh0 ℓ m hm]
    _ = ∫ y, (∫ u : V, Ψ u*(∏ i, 𝒴 (-qv ℓ (m i) u * (y i:ℂ))))
        ∂qD α :=
      integral_integral_swap (qfm Ψ ℓ m hm)
    _ = _ := by simp only [qkS]
theorem qhw {α : Type*} [Fintype α]
    (ℓ : V →L[ℝ] ℝ) (F : V → ℂ) (hF : HasCompactSupport F) (hFs : ContDiff ℝ ∞ F)
    (m : α → V) (hm : ∀ i, 0<ℓ (m i)) :
    (∫ u : V, qq ℓ F hF hFs u*(∏ i, (qv ℓ (m i) u)⁻¹)) =
      ∫ y, F (qaQ m y) ∂qD α := by
  rw [qfa _ ℓ m hm]
  simp only [qdt]
theorem qdc {α : Type*} [Fintype α]
    (ℓ : V →L[ℝ] ℝ) (ms : List V) (F : V → ℂ)
    (hF : HasCompactSupport F) (hFs : ContDiff ℝ ∞ F)
    (m : α → V) (hm : ∀ i, 0<ℓ (m i)) :
    (∫ u : V, qq ℓ F hF hFs u *
      (ms.map (fun m => qv ℓ m u)).prod *
      (∏ i, (qv ℓ (m i) u)⁻¹)) =
      ∫ y, qI ms F (qaQ m y) ∂qD α := by
  rw [← qhw ℓ (qI ms F)
    (qbJ ms F hF) (qbR ms F hFs) m hm]
  apply integral_congr_ae
  filter_upwards [] with u
  rw [qdE ℓ ms F hF hFs u]
  simp only [qv,mul_comm (qq ℓ F hF hFs u)]
end FourierLaplace
theorem qkl {ι : Type*} (S : Finset ι) (hS : S.card≤2) (w : ι → ℂ) :
    qc6 S w = (∏ i∈S, w i)*if S.card=2 then (∑ i∈S, w i)⁻¹ else 1 := by
  classical
  have hc : S.card=0 ∨ S.card=1 ∨ S.card=2 := by omega
  rcases hc with hc|hc|hc
  · have hs : S=∅ := Finset.card_eq_zero.mp hc
    subst S
    simp [qc6,qaI]
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hc
    simp [qk9]
  · obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hc
    simp [qmA hij,hij,div_eq_mul_inv]
theorem qeH {ι α : Type*} [Fintype ι]
    (b : ι → α) (R : Finset α) (hR : ∀ i, b i∈R)
    (hcard : ∀ r∈R, (𝒝.filter fun i => b i=r).card≤2) (w : ι → ℂ) :
    qaj (qx b R) w =
      (∏ i, w i)*(∏ r∈R.filter (fun r => (𝒝.filter fun i => b i=r).card=2),
        (∑ i∈𝒝.filter (fun i => b i=r), w i)⁻¹) := by
  classical
  rw [qlY]
  calc
    _ = ∏ r∈R, (∏ i∈𝒝.filter (fun i => b i=r), w i)*
        (if (𝒝.filter (fun i => b i=r)).card=2 then
          (∑ i∈𝒝.filter (fun i => b i=r), w i)⁻¹ else 1) := by
      apply 𝓄 rfl
      intro r hr
      exact qkl _ (hcard r hr) w
    _ = _ := by
      rw [𝓒,Finset.prod_fiberwise_of_maps_to (fun i _ => hR i)]
      congr 1
      exact (𝕜 ..).symm
section SmallFiberCoefficient
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
noncomputable def q3 (ι : Type*) [Fintype ι] :
    List (EuclideanSpace ℝ ι) := by
  classical
  exact 𝒝.toList.map (fun i => EuclideanSpace.single i (1:ℝ))
noncomputable def qbi {ι α : Type*} [Fintype ι]
    (b : ι → α) (R : Finset α) : Finset α := by
  classical
  exact R.filter (fun r => (𝒝.filter (fun i => b i=r)).card=2)
noncomputable def qcO {ι α : Type*} [Fintype ι]
    (b : ι → α) (r : α) : EuclideanSpace ℝ ι := by
  classical
  exact ∑ i∈𝒝.filter (fun i => b i=r), EuclideanSpace.single i (1:ℝ)
@[simp] theorem qis {ι : Type*} [Fintype ι]
    (i : ι) (u : EuclideanSpace ℝ ι) :
    qv (qf ι) (EuclideanSpace.single i (1:ℝ)) u =
      qz (u i) := by
  classical
  simp [qv,qz,qcN,EuclideanSpace.inner_single_right]
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem qlC {α : Type*} (ℓ : V →L[ℝ] ℝ) (S : Finset α)
    (m : α → V) (u : V) :
    qv ℓ (∑ i∈S, m i) u = ∑ i∈S, qv ℓ (m i) u := by
  simp [qv,map_sum,inner_sum,𝓇,𝒦,𝒺]
@[simp] theorem qeI {ι α : Type*} [Fintype ι]
    (b : ι → α) (r : α) (u : EuclideanSpace ℝ ι) :
    qv (qf ι) (qcO b r) u =
      ∑ i∈𝒝.filter (fun i => b i=r), qz (u i) := by
  classical
  simp [qcO,qlC]
@[simp] theorem qbT {ι : Type*} [Fintype ι]
    (u : EuclideanSpace ℝ ι) :
    ((q3 ι).map (fun m => qv (qf ι) m u)).prod =
      ∏ i, qz (u i) := by
  classical
  simp [q3,𝖋,𝒷]
theorem qms {ι α : Type*} [Fintype ι]
    (b : ι → α) (R : Finset α) (r : qbi b R) :
    0 < qf ι (qcO b r.val) := by
  classical
  have hr : (𝒝.filter (fun i => b i=r.val)).card=2 :=
    (𝒞.mp r.property).2
  have h := congrArg ģ (qeI b r.val (0 : EuclideanSpace ℝ ι))
  simp only [qhM,𝔚,qlO,𝓂] at h
  rw [h,hr]
  norm_num
theorem qiT {ι α : Type*} [Fintype ι]
    (b : ι → α) (R : Finset α) (hR : ∀ i, b i∈R)
    (hcard : ∀ r∈R, (𝒝.filter fun i => b i=r).card≤2)
    (F : EuclideanSpace ℝ ι → ℂ) (hF : HasCompactSupport F) (hFs : ContDiff ℝ ∞ F) :
    qE (qq (qf ι) F hF hFs) (qx b R) =
      ∫ y, qI (q3 ι) F
        (qaQ (fun r : qbi b R => qcO b r.val) y)
          ∂qD (qbi b R) := by
  classical
  rw [← qdc (qf ι) (q3 ι)
    F hF hFs (fun r : qbi b R => qcO b r.val) (qms b R)]
  unfold qE
  apply integral_congr_ae
  filter_upwards [] with u
  rw [qW,qeH b R hR hcard,qbT]
  simp only [qeI]
  have hp := 𝔩 (s := qbi b R)
    (f := fun r : α => (∑ i∈𝒝.filter (fun i => b i=r), qz (u i))⁻¹)
  rw [hp,mul_assoc]
  rfl
end SmallFiberCoefficient
theorem qhc {ι : Type*} [Fintype ι] (b : ι → ℤ) :
    ∀ S∈qJ b, S.Nonempty := by
  intro S hS
  exact ((qcJ b (𝒝.image b) S).mp hS).1
theorem qkT {ι : Type*} [Fintype ι] (b : ι → ℤ) (p : ℕ) :
    ∀ S∈qam b p, S.Nonempty := by
  intro S hS
  exact ((qcJ _ _ S).mp hS).1
theorem qh1 {ι : Type*} [Fintype ι] (b : ι → ℤ) (p : ℕ) (a : ℤ) :
    ∀ S∈qS b p a, S.Nonempty := by
  intro S hS
  exact ((qcm b p a S).mp hS).1
theorem qlD {ι : Type*} [Fintype ι] (b : ι → ℤ) :
    (∑ S∈qJ b, (-1:ℤ)^S.card) = -((𝒝.image b).card:ℤ) := by
  apply qcL
  intro r hr
  obtain ⟨i,_,hi⟩ := 𝒯.mp hr
  exact ⟨i,hi⟩
theorem qdN {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ ι → ℂ) (hF : HasCompactSupport F) (hFs : ContDiff ℝ ∞ F)
    (B : Finset (Finset ι)) (hB : ∀ S∈B, S.Nonempty) (t β : ℕ) (hβ : 0<β)
    (ht : (∑ S∈B, (-1:ℤ)^S.card) = -(t:ℤ)) :
    ∃ E : ℝ → ℝ, Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ L : ℝ in atTop, ∀ b : ι → ℤ, qJ b=B → ∀ D : ℕ,
      (∀ i, (b i).natAbs≤D) → 2*D≤qar β L →
      ‖(L:ℂ)^t*qbU 0 (qam b) L F -
        (qay (𝒝.image b):ℂ)*
          qE (qq (qf ι) F hF hFs) B‖ ≤ E L := by
  obtain ⟨E,hE,hbound⟩ := qcc
    (qq (qf ι) F hF hFs) B hB
    (2^𝒣 ι) t β (qcY B) hβ ht
  refine ⟨E,hE,?_⟩
  filter_upwards [hbound,eventually_gt_atTop (0:ℝ)] with L hbound hL
  intro b hb D hD hDL
  have hA := fun p : 𝒠 => qkT b p
  have hR := fun p : 𝒠 => qcY (qam b p)
  have hgen : ∀ p : 𝒠, qar β L<(p:ℕ) → qam b p=B := by
    intro p hp
    exact (qg5 b hD (hDL.trans_lt hp)).trans hb
  have h := hbound 0 (by omega) (qam b) hA hR hgen
  rw [← qeb (by omega) (qam b) hL hA hR F hF hFs] at h
  rw [← hb,qjh] at h
  simpa only [hb] using h
theorem qd6 {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ ι → ℂ) (hF : HasCompactSupport F) (hFs : ContDiff ℝ ∞ F)
    (B : Finset (Finset ι)) (hB : ∀ S∈B, S.Nonempty) (t β : ℕ) (hβ : 0<β)
    (ht : (∑ S∈B, (-1:ℤ)^S.card) = -(t:ℤ)) :
    ∃ E : ℝ → ℝ, Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ L : ℝ in atTop, ∀ b : ι → ℤ, qJ b=B → ∀ a : ℤ,
      (∀ i, b i≠a) → ∀ D : ℕ, (∀ i, (b i).natAbs≤D) → a.natAbs≤D →
      2*D≤qar β L →
      ‖(L:ℂ)^t*qbU 1 (fun p => qS b p a) L F -
        (qay (insert a (𝒝.image b)):ℂ)*
          qE (qq (qf ι) F hF hFs) B‖ ≤ E L := by
  obtain ⟨E,hE,hbound⟩ := qcc
    (qq (qf ι) F hF hFs) B hB
    (2^𝒣 ι) t β (qcY B) hβ ht
  refine ⟨E,hE,?_⟩
  filter_upwards [hbound,eventually_gt_atTop (0:ℝ)] with L hbound hL
  intro b hb a ha D hD haD hDL
  have hA := fun p : 𝒠 => qh1 b p a
  have hR := fun p : 𝒠 => qcY (qS b p a)
  have hgen : ∀ p : 𝒠, qar β L<(p:ℕ) → qS b p a=B := by
    intro p hp
    exact (qe3 b a ha hD haD (hDL.trans_lt hp)).trans hb
  have h := hbound 1 (by omega) (fun p => qS b p a) hA hR hgen
  rw [← qeb (by omega) (fun p => qS b p a)
    hL hA hR F hF hFs] at h
  rw [← hb,qki b a ha] at h
  simpa only [hb] using h
theorem qfn {n : ℕ}
    (F : (Fin (n+1) → ℝ) → ℝ) (rho : ℝ)
    (hrho : 0≤rho) (hrho1 : rho<1) (hbudget : qV F rho)
    (hF : HasCompactSupport (fun v : EuclideanSpace ℝ (Fin (n+1)) => (F v.ofLp:ℂ)))
    (hFs : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin (n+1)) => (F v.ofLp:ℂ)))
    (M : ℝ) (hM : 0≤M) (hbound : ∀ v, (∀ i, 0≤v i) → |F v|≤M)
    (B : Finset (Finset (Fin (n+1)))) (hB : ∀ S∈B, S.Nonempty)
    (t β : ℕ) (hβ : 0<β) (ht : (∑ S∈B, (-1:ℤ)^S.card) = -(t:ℤ)) :
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ X : ℕ in atTop, ∀ b : Fin (n+1) → ℕ,
      qJ (fun i => (b i:ℤ))=B → ∀ D : ℕ,
      (∀ i, b i≤D) → 2*D≤qar β (𝒜 X) →
      ‖(𝒜 X:ℂ)^t*(qj X (fun m => qd X F m b):ℂ) -
        (qay (𝒝.image fun i => (b i:ℤ)):ℂ)*
          qE (qq (qf (Fin (n+1)))
            (fun v => (F v.ofLp:ℂ)) hF hFs) B‖ ≤ E X := by
  obtain ⟨E,hE,hEbound⟩ := qdN
    (fun v : EuclideanSpace ℝ (Fin (n+1)) => (F v.ofLp:ℂ)) hF hFs B hB t β hβ ht
  let err : ℝ → ℝ := fun L => (2*M*(1+rho)^n)*L^(n+t)*𝒤 (-(1-rho)*L)
  have herr : Tendsto err atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      (n+t:ℕ) (1-rho) (by linarith)).const_mul (2*M*(1+rho)^n)
    simpa only [𝔤,mul_zero,mul_assoc,err] using h
  have hlog : Tendsto (fun X : ℕ => 𝒜 (X:ℝ)) atTop atTop :=
    𝒻.comp tendsto_natCast_atTop_atTop
  refine ⟨fun X => err (𝒜 X)+E (𝒜 X),?_,?_⟩
  · simpa only [𝒷,add_zero] using (herr.comp hlog).add (hE.comp hlog)
  filter_upwards [hlog.eventually hEbound,eventually_ge_atTop 2,
    hlog.eventually (eventually_ge_atTop (1:ℝ))] with X hEX hX hL
  intro b hb D hD hDL
  have hb' : ∀ i, ((b i:ℤ)).natAbs≤D := by simpa only [𝔄] using hD
  have hden := hEX (fun i => (b i:ℤ)) hb D hb' hDL
  rw [qeQ hX hbudget b] at hden
  have hcomp : ‖(𝒜 X:ℂ)^t*(qj X (fun m => qd X F m b):ℂ)-
      (𝒜 X:ℂ)^t*(qbF X F rho b:ℂ)‖ ≤ err (𝒜 X) := by
    rw [← mul_sub,← 𝔳,norm_mul,norm_pow,𝓃, 𝓃,𝒬,𝒬,abs_of_nonneg (by linarith : 0≤𝒜 X)]
    have hh := mul_le_mul_of_nonneg_left
      (qeM hX hL hrho hbudget hM hbound b)
      (pow_nonneg (by linarith : 0≤𝒜 X) t)
    convert hh using 1
    all_goals first | rfl | (simp only [err,pow_add]; ring)
  apply le_trans ?_ (add_le_add hcomp hden)
  simpa only [dist_eq_norm] using (dist_triangle
    ((𝒜 X:ℂ)^t*(qj X (fun m => qd X F m b):ℂ))
    ((𝒜 X:ℂ)^t*(qbF X F rho b:ℂ)) _)
theorem qf0 (hBV : qN) {n : ℕ}
    (F : (Fin n → ℝ) → ℝ) (rho : ℝ)
    (hrho : 0≤rho) (hrhohalf : rho<1/2) (hbudget : qV F rho)
    (hF : HasCompactSupport (fun v : EuclideanSpace ℝ (Fin n) => (F v.ofLp:ℂ)))
    (hFs : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin n) => (F v.ofLp:ℂ)))
    (M : ℝ) (hM : 0≤M) (hbound : ∀ v, (∀ i, 0≤v i) → |F v|≤M)
    (B : Finset (Finset (Fin n))) (hB : ∀ S∈B, S.Nonempty)
    (t β : ℕ) (hβ : 0<β) (ht : (∑ S∈B, (-1:ℤ)^S.card) = -(t:ℤ))
    (H : ℕ → ℕ) {D₀ B₀ : ℝ} (hD₀ : 0<D₀)
    (hH : ∀ᶠ X : ℕ in atTop, (H X:ℝ)≤D₀*(𝒜 (X:ℝ))^B₀) :
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ X : ℕ in atTop, ∀ b : Fin n → ℕ,
      qJ (fun i => (b i:ℤ))=B → ∀ a : ℕ, a≤H X →
      (∀ i, b i≠a) → ∀ D : ℕ, (∀ i, b i≤D) → a≤D →
      2*D≤qar β (𝒜 X) →
      ‖(𝒜 X:ℂ)^t*(qj X (fun m => qd X F m b*theta (m+a)):ℂ) -
        (qay (insert (a:ℤ) (𝒝.image fun i => (b i:ℤ))):ℂ)*
          qE (qq (qf (Fin n))
            (fun v => (F v.ofLp:ℂ)) hF hFs) B‖ ≤ E X := by
  obtain ⟨E,hE,hEbound⟩ := qd6
    (fun v : EuclideanSpace ℝ (Fin n) => (F v.ofLp:ℂ)) hF hFs B hB t β hβ ht
  let err : ℕ → ℝ := fun X => M*(qbG (2^n) X (H X) (qaM rho X)/X)*
    (𝒜 (X:ℝ))^t
  have herr : Tendsto err atTop (𝓝 0) := by
    have h := (qiI hBV (2^n) H hrho hrhohalf hD₀ hH t).const_mul M
    simpa only [mul_zero,mul_assoc,err] using h
  have hlog : Tendsto (fun X : ℕ => 𝒜 (X:ℝ)) atTop atTop :=
    𝒻.comp tendsto_natCast_atTop_atTop
  refine ⟨fun X => err X+E (𝒜 X),?_,?_⟩
  · simpa only [𝒷,add_zero] using herr.add (hE.comp hlog)
  filter_upwards [hlog.eventually hEbound,eventually_ge_atTop 2] with X hEX hX
  intro b hb a haH ha D hD haD hDL
  have hb' : ∀ i, ((b i:ℤ)).natAbs≤D := by simpa only [𝔄] using hD
  have ha' : ∀ i, (b i:ℤ)≠(a:ℤ) := fun i he => ha i (by exact_mod_cast he)
  have hden := hEX (fun i => (b i:ℤ)) hb a ha' D hb'
    (by simpa only [𝔄] using haD) hDL
  rw [qfk hX hbudget b a] at hden
  have hXR : (0:ℝ)<X := by exact_mod_cast (by omega : 0<X)
  have hY : ⌊𝒤 (rho*𝒜 (X:ℝ))⌋₊ = qaM rho X := by
    unfold qaM
    rw [𝓼 hXR,mul_comm rho]
  have he := qj6 hX haH (by linarith : rho≤1) hbudget hM hbound b
  rw [hY] at he
  have he' : |qj X (fun m => qd X F m b*theta (m+a))-
      qb2 X F rho b a| ≤
      M/X*qbG (2^n) X (H X) (qaM rho X) := by
    simpa only [qbG,𝕴] using he
  have hcomp : ‖(𝒜 X:ℂ)^t*(qj X (fun m => qd X F m b*theta (m+a)):ℂ)-
      (𝒜 X:ℂ)^t*(qb2 X F rho b a:ℂ)‖ ≤ err X := by
    rw [← mul_sub,← 𝔳,norm_mul,norm_pow,𝓃, 𝓃,𝒬,𝒬,
      abs_of_nonneg (qw hX).le]
    have hh := mul_le_mul_of_nonneg_left he' (pow_nonneg (qw hX).le t)
    convert hh using 1
    all_goals first | rfl | (simp only [err]; ring)
  apply le_trans ?_ (add_le_add hcomp hden)
  simpa only [dist_eq_norm] using (dist_triangle
    ((𝒜 X:ℂ)^t*(qj X (fun m => qd X F m b*theta (m+a)):ℂ))
    ((𝒜 X:ℂ)^t*(qb2 X F rho b a:ℂ)) _)
open Topology
open scoped Convolution ContDiff Pointwise
noncomputable def qdd {ι : Type*} [Fintype ι] (T : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i, -T≤x i ∧ x i≤0}
theorem qc1 {ι : Type*} [Fintype ι] (T : ℝ) :
    IsCompact (qdd (ι:=ι) T) := by
  have h := (isCompact_univ_pi (fun _ : ι => isCompact_Icc (a := -T) (b := (0:ℝ)))).image
    (PiLp.homeomorph 2 (fun _ : ι => ℝ)).symm.continuous
  convert h using 1
  ext x
  constructor
  · intro hx
    refine ⟨x.ofLp, ?_, ?_⟩
    · simpa only [qdd, 𝕈, į, 𝔐, true_imp_iff, ĭ] using hx
    · rfl
  · rintro ⟨y, hy, rfl⟩
    change ∀ i, -T≤y i ∧ y i≤0
    simpa only [į, 𝔐, true_imp_iff, ĭ] using hy
noncomputable def qbf {ι : Type*} [Fintype ι] (T : ℝ) : EuclideanSpace ℝ ι → ℝ :=
  (qdd T).indicator (fun _ => 1)
theorem qgA {ι : Type*} [Fintype ι] (T : ℝ) :
    HasCompactSupport (qbf (ι:=ι) T) := by
  apply (qc1 T).of_isClosed_subset isClosed_closure
  apply closure_minimal _ (qc1 T).isClosed
  exact Set.support_indicator_subset
theorem qcd {ι : Type*} [Fintype ι] (T : ℝ) :
    Integrable (qbf (ι:=ι) T) := by
  apply (integrable_indicator_iff (qc1 T).measurableSet).mpr
  exact continuous_const.continuousOn.integrableOn_compact (qc1 T)
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
noncomputable def qbd {ι : Type*} [Fintype ι]
    (T : ℝ) (f : EuclideanSpace ℝ ι → ℝ) : EuclideanSpace ℝ ι → ℝ :=
  qbf T ⋆[ContinuousLinearMap.mul ℝ ℝ,volume] f
theorem qit {ι : Type*} [Fintype ι]
    (T : ℝ) (f : EuclideanSpace ℝ ι → ℝ) (hf : HasCompactSupport f) :
    HasCompactSupport (qbd T f) :=
  HasCompactSupport.convolution (ContinuousLinearMap.mul ℝ ℝ) (qgA T) hf
theorem qiU {ι : Type*} [Fintype ι]
    (T : ℝ) (f : EuclideanSpace ℝ ι → ℝ) (hf : HasCompactSupport f)
    (hfs : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (qbd T f) :=
  hf.contDiff_convolution_right _ (qcd T).locallyIntegrable hfs
noncomputable def qh2 {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) (v : EuclideanSpace ℝ ι) : ℝ :=
  ∫ y in {y | ∀ i, v i≤y i}, f y
theorem qjT {ι : Type*} [Fintype ι]
    (T : ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (hf : ∀ y, f y≠0 → ∀ i, y i≤T)
    (v : EuclideanSpace ℝ ι) (hv : ∀ i, 0≤v i) :
    qbd T f v = qh2 f v := by
  have hs : MeasurableSet {y : EuclideanSpace ℝ ι | ∀ i, v i≤y i} := by
    rw [ć]
    exact (isClosed_iInter fun i => isClosed_le (continuous_const (y := v i)) (PiLp.continuous_apply 2 (fun _ : ι => ℝ) i)).measurableSet
  unfold qbd qh2
  rw [convolution_def]
  change (∫ t, qbf T t * f (v-t)) = _
  rw [← integral_sub_left_eq_self (fun t => qbf T t * f (v-t)) volume v]
  rw [← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [sub_sub_cancel]
  by_cases hfy : f y=0
  · simp [Ĥ,hfy]
  · by_cases hy : ∀ i, v i≤y i
    · rw [𝓖 (s := {y : EuclideanSpace ℝ ι | ∀ i, v i≤y i}) hy]
      have hcube : v-y∈qdd T := by
        intro i
        change -T≤v i-y i ∧ v i-y i≤0
        constructor <;> linarith [hf y hfy i,hv i,hy i]
      simp [qbf,𝓖 hcube]
    · rw [𝓌 (s := {y : EuclideanSpace ℝ ι | ∀ i, v i≤y i}) hy]
      have hcube : v-y∉qdd T := by
        intro h
        apply hy
        intro i
        have := (h i).2
        change v i-y i≤0 at this
        linarith
      simp [qbf,𝓌 hcube]
section GeneralDirections
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
noncomputable def qT (ms : List V) (F : V → ℂ) : V → ℂ :=
  ms.foldr (fun m H v => -fderiv ℝ H v m) F
theorem qcu (ms : List V) (F : V → ℂ)
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (qT ms F) := by
  induction ms with
  | nil => exact hF
  | cons m ms ih =>
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const |>.neg
theorem qdL (ms : List V) (F : V → ℂ)
    (hF : HasCompactSupport F) : HasCompactSupport (qT ms F) := by
  induction ms with
  | nil => exact hF
  | cons m ms ih => exact (ih.fderiv_apply ℝ m).neg
theorem qdZ (ms : List V) (F : W → ℂ)
    (hF : ContDiff ℝ ∞ F) (A : V →L[ℝ] W) (c : W) :
    qT ms (fun v => F (c+A v)) =
      fun v => qT (ms.map A) F (c+A v) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    have hd := qcu (ms.map A) F hF
    have hA (v : V) : HasFDerivAt (fun v => c+A v) A v := by
      simpa using (A.hasFDerivAt (x := v)).const_add c
    ext v
    change -fderiv ℝ (qT ms (fun v => F (c+A v))) v m = _
    rw [ih]
    have he := ((hd.differentiable (by simp) (c+A v)).hasFDerivAt.comp v (hA v)).fderiv
    simp only [𝒷] at he
    rw [he]
    rfl
theorem qhd (ms : List V) (F : V → ℂ) :
    tsupport (qT ms F) ⊆ tsupport F := by
  induction ms with
  | nil => exact Set.Subset.rfl
  | cons m ms ih =>
    change tsupport (fun v => - fderiv ℝ (qT ms F) v m) ⊆ _
    change tsupport (-(fun v => fderiv ℝ (qT ms F) v m)) ⊆ _
    rw [tsupport_neg]
    exact (tsupport_fderiv_apply_subset ℝ m).trans ih
end GeneralDirections
noncomputable def qde (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin (n+1) → ℝ) :=
  let A : (Fin n → ℝ) →ₗ[ℝ] (Fin (n+1) → ℝ) :=
    { toFun := fun x => Fin.cons 0 x
      map_add' := by intros; ext i; cases i using Fin.cases <;> simp
      map_smul' := by intros; ext i; cases i using Fin.cases <;> simp }
  A.toContinuousLinearMap
@[simp] theorem qm8 (n : ℕ) (x : Fin n → ℝ) :
    qde n x = Fin.cons 0 x := rfl
noncomputable def qbg (n : ℕ) : List (Fin n → ℝ) :=
  (ġ n).map (fun i => Pi.single i 1)
theorem ql0 (n : ℕ) (i : Fin n) :
    qde n (Pi.single i 1) = Pi.single i.succ 1 := by
  ext j
  cases j using Fin.cases with
  | zero => simp
  | succ j => simp [Pi.single_apply,Fin.succ_inj]
theorem qmf (n : ℕ) :
    qbg (n+1) = Pi.single 0 1 :: (qbg n).map (qde n) := by
  simp only [qbg,List.finRange_succ,Ġ,𝖋]
  congr 1
  apply List.map_congr_left
  intro i _
  exact (ql0 n i).symm
theorem qhe {n : ℕ} (a : ℝ) (x : Fin n → ℝ) :
    Fin.cons a x = Pi.single 0 a + qde n x := by
  ext i
  cases i using Fin.cases <;> simp
theorem qjU (n : ℕ) (a : ℝ) :
    IsClosedEmbedding (fun x : Fin n → ℝ => (Fin.cons a x : Fin (n+1) → ℝ)) := by
  have h : 𝒢 (qde n) := by
    intro x y hxy
    ext i
    have := congrFun hxy i.succ
    simpa using this
  have he := LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr h)
  have hc := (Homeomorph.addLeft (Pi.single 0 a : Fin (n+1) → ℝ)).isClosedEmbedding.comp he
  convert hc using 1
  funext x
  exact qhe a x
theorem qhx (n : ℕ) (y : Fin n → ℝ) :
    IsClosedEmbedding (fun a : ℝ => (Fin.cons a y : Fin (n+1) → ℝ)) := by
  have he : IsClosedEmbedding (fun a : ℝ => a • (Pi.single 0 1 : Fin (n+1) → ℝ)) :=
    isClosedEmbedding_smul_left (by intro h; have := congrFun h 0; simp at this)
  have hc := (Homeomorph.addRight (Fin.cons 0 y : Fin (n+1) → ℝ)).isClosedEmbedding.comp he
  convert hc using 1
  ext a i
  cases i using Fin.cases <;> simp
noncomputable def qaB {n : ℕ} (v : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun i => volume.restrict (Ioi (v i)))
instance {n : ℕ} (v : Fin n → ℝ) : SigmaFinite (qaB v) := by
  unfold qaB
  infer_instance
instance {n : ℕ} (v : Fin n → ℝ) : IsFiniteMeasureOnCompacts (qaB v) := by
  unfold qaB
  infer_instance
theorem qlE {n : ℕ} (v : Fin (n+1) → ℝ)
    (f : (Fin (n+1) → ℝ) → ℂ) (hf : Integrable f (qaB v)) :
    (∫ x, f x ∂qaB v) =
      ∫ y, (∫ a in Ioi (v 0), f (Fin.cons a y)) ∂qaB (fun i => v i.succ) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have hm := measurePreserving_piFinSuccAbove
    (fun i : Fin (n+1) => volume.restrict (Ioi (v i))) 0
  have he : ∀ p : ℝ × (Fin n → ℝ), e.symm p = Fin.cons p.1 p.2 := by
    intro p
    simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
  dsimp only [e] at he
  have hprod : Integrable (fun p : ℝ × (Fin n → ℝ) => f (Fin.cons p.1 p.2))
      ((volume.restrict (Ioi (v 0))).prod (qaB (fun i => v i.succ))) := by
    have hh := (hm.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hf
    simpa only [Fin.zero_succAbove,he,𝒷,qaB] using hh
  calc
    _ = ∫ p : ℝ × (Fin n → ℝ), f (Fin.cons p.1 p.2)
        ∂((volume.restrict (Ioi (v 0))).prod (qaB (fun i => v i.succ))) := by
      have hh := hm.symm.integral_comp' f
      simpa only [Fin.zero_succAbove,he,qaB] using hh.symm
    _ = _ := integral_prod_symm _ hprod
theorem qhf {n : ℕ} (a : ℝ) (y : Fin n → ℝ) :
    Fin.cons a y = a • (Pi.single 0 1 : Fin (n+1) → ℝ) + Fin.cons 0 y := by
  ext i
  cases i using Fin.cases <;> simp
theorem ql1 {n : ℕ} (y : Fin n → ℝ) (a : ℝ) :
    HasDerivAt (fun a => (Fin.cons a y : Fin (n+1) → ℝ)) (Pi.single 0 1) a := by
  have he : (fun a : ℝ => (Fin.cons a y : Fin (n+1) → ℝ)) =
      fun a => a • (Pi.single 0 1 : Fin (n+1) → ℝ) + Fin.cons 0 y :=
    funext (fun a => qhf a y)
  rw [he]
  simpa using ((hasDerivAt_id a).smul_const (Pi.single 0 1 : Fin (n+1) → ℝ)).add_const
    (Fin.cons 0 y)
theorem qlF {n : ℕ} (y : Fin n → ℝ) :
    ContDiff ℝ ∞ (fun a => (Fin.cons a y : Fin (n+1) → ℝ)) := by
  have he : (fun a : ℝ => (Fin.cons a y : Fin (n+1) → ℝ)) =
      fun a => a • (Pi.single 0 1 : Fin (n+1) → ℝ) + Fin.cons 0 y :=
    funext (fun a => qhf a y)
  rw [he]
  fun_prop
theorem qlG {n : ℕ} (a : ℝ) :
    ContDiff ℝ ∞ (fun y : Fin n → ℝ => (Fin.cons a y : Fin (n+1) → ℝ)) := by
  simp_rw [qhe]
  fun_prop
theorem qiu (n : ℕ) (F : (Fin n → ℝ) → ℂ)
    (hF : HasCompactSupport F) (hFs : ContDiff ℝ ∞ F) (v : Fin n → ℝ) :
    (∫ x, qT (qbg n) F x ∂qaB v) = F v := by
  induction n with
  | zero =>
    simp only [qbg,List.finRange_zero,List.map_nil,qT,List.foldr_nil]
    unfold qaB
    rw [Measure.pi_of_empty (x := v)]
    exact integral_dirac F v
  | succ n ih =>
    rw [qmf]
    let ms := (qbg n).map (qde n)
    let H := qT ms F
    have hHc : HasCompactSupport H := qdL ms F hF
    have hHs : ContDiff ℝ ∞ H := qcu ms F hFs
    have hfull : Integrable (qT (Pi.single 0 1 :: ms) F) (qaB v) :=
      (qcu _ F hFs).continuous.integrable_of_hasCompactSupport
        (qdL _ F hF)
    rw [qlE v _ hfull]
    have hinner (y : Fin n → ℝ) :
        (∫ a in Ioi (v 0), qT (Pi.single 0 1 :: ms) F (Fin.cons a y)) =
          H (Fin.cons (v 0) y) := by
      have hc : HasCompactSupport (fun a : ℝ => H (Fin.cons a y)) :=
        hHc.comp_isClosedEmbedding (qhx n y)
      have hs : ContDiff ℝ ∞ (fun a : ℝ => H (Fin.cons a y)) :=
        hHs.comp (qlF y)
      have hd (a : ℝ) : deriv (fun a : ℝ => H (Fin.cons a y)) a =
          fderiv ℝ H (Fin.cons a y) (Pi.single 0 1) := by
        exact ((hHs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt a
          (ql1 y a)).deriv
      have he : (fun a : ℝ => qT (Pi.single 0 1 :: ms) F (Fin.cons a y)) =
          fun a => -deriv (fun a : ℝ => H (Fin.cons a y)) a := by
        funext a
        rw [hd]
        rfl
      rw [he,integral_neg,HasCompactSupport.integral_Ioi_deriv_eq (hs.of_le (by simp)) hc,neg_neg]
    simp_rw [hinner]
    let G : (Fin n → ℝ) → ℂ := fun y => F (Fin.cons (v 0) y)
    have hGc : HasCompactSupport G := hF.comp_isClosedEmbedding (qjU n (v 0))
    have hGs : ContDiff ℝ ∞ G := hFs.comp (qlG (v 0))
    have hg : (fun y : Fin n → ℝ => H (Fin.cons (v 0) y)) = qT (qbg n) G := by
      have he := qdZ (qbg n) F hFs (qde n)
        (Pi.single 0 (v 0))
      simpa only [← qhe] using he.symm
    rw [hg,ih G hGc hGs (fun i => v i.succ)]
    dsimp only [G]
    congr 1
    ext i
    cases i using Fin.cases <;> rfl
noncomputable def q5 {ι : Type*} [Fintype ι]
    (T : ℝ) (F : EuclideanSpace ℝ ι → ℂ) : EuclideanSpace ℝ ι → ℂ :=
  qbf T ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] F
theorem qfI {ι : Type*} [Fintype ι]
    (T : ℝ) (F : EuclideanSpace ℝ ι → ℂ) (hF : HasCompactSupport F) :
    HasCompactSupport (q5 T F) :=
  HasCompactSupport.convolution (ContinuousLinearMap.lsmul ℝ ℝ) (qgA T) hF
theorem qf1 {ι : Type*} [Fintype ι]
    (T : ℝ) (F : EuclideanSpace ℝ ι → ℂ) (hF : HasCompactSupport F)
    (hFs : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (q5 T F) :=
  hF.contDiff_convolution_right _ (qcd T).locallyIntegrable hFs
theorem qgK {ι : Type*} [Fintype ι]
    (T : ℝ) (F : EuclideanSpace ℝ ι → ℂ)
    (hF : ∀ y, F y≠0 → ∀ i, y i≤T)
    (v : EuclideanSpace ℝ ι) (hv : ∀ i, 0≤v i) :
    q5 T F v = ∫ y in {y | ∀ i, v i≤y i}, F y := by
  have hs : MeasurableSet {y : EuclideanSpace ℝ ι | ∀ i, v i≤y i} := by
    rw [ć]
    exact (isClosed_iInter fun i => isClosed_le (continuous_const (y := v i))
      (PiLp.continuous_apply 2 (fun _ : ι => ℝ) i)).measurableSet
  unfold q5
  rw [convolution_def]
  change (∫ t, qbf T t • F (v-t)) = _
  rw [← integral_sub_left_eq_self (fun t => qbf T t • F (v-t)) volume v]
  rw [← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [sub_sub_cancel]
  by_cases hFy : F y=0
  · simp [Ĥ,hFy]
  · by_cases hy : ∀ i, v i≤y i
    · rw [𝓖 (s := {y : EuclideanSpace ℝ ι | ∀ i, v i≤y i}) hy]
      have hcube : v-y∈qdd T := by
        intro i
        change -T≤v i-y i ∧ v i-y i≤0
        constructor <;> linarith [hF y hFy i,hv i,hy i]
      simp [qbf,𝓖 hcube]
    · rw [𝓌 (s := {y : EuclideanSpace ℝ ι | ∀ i, v i≤y i}) hy]
      have hcube : v-y∉qdd T := by
        intro h
        apply hy
        intro i
        have := (h i).2
        change v i-y i≤0 at this
        linarith
      simp [qbf,𝓌 hcube]
theorem qiv {ι : Type*} [Fintype ι]
    (T : ℝ) (ms : List (EuclideanSpace ℝ ι)) (F : EuclideanSpace ℝ ι → ℂ)
    (hF : HasCompactSupport F) (hFs : ContDiff ℝ ∞ F) :
    qI ms (q5 T F) =
      q5 T (qI ms F) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    ext v
    change -fderiv ℝ (qI ms (q5 T F)) v m = _
    rw [ih]
    have hc := qbJ ms F hF
    have hs := qbR ms F hFs
    unfold q5
    rw [(hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (qcd T).locallyIntegrable (hs.of_le (by simp)) v).fderiv]
    rw [convolution_precompR_apply _ (qcd T).locallyIntegrable
      (hc.fderiv ℝ) (hs.continuous_fderiv (by simp))]
    simp only [convolution_def,ContinuousLinearMap.lsmul_apply,
      qI,List.foldr_cons,smul_neg,integral_neg]
noncomputable def qaD (n : ℕ) : List (EuclideanSpace ℝ (Fin n)) :=
  (qbg n).map (EuclideanSpace.equiv (Fin n) ℝ).symm
theorem qfJ (n : ℕ) (F : EuclideanSpace ℝ (Fin n) → ℂ)
    (hF : HasCompactSupport F) (hFs : ContDiff ℝ ∞ F) (v : EuclideanSpace ℝ (Fin n)) :
    (∫ x in {x | ∀ i, v i≤x i}, qI (qaD n) F x) = F v := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
  have hc : HasCompactSupport (fun x => F (e x)) :=
    hF.comp_isClosedEmbedding e.toHomeomorph.isClosedEmbedding
  have hs : ContDiff ℝ ∞ (fun x => F (e x)) := hFs.comp e.contDiff
  have hFTC := qiu n (fun x => F (e x)) hc hs v.ofLp
  have ha := qdZ (qbg n) F hFs e.toContinuousLinearMap 0
  simp only [zero_add] at ha
  have htail : qaB v.ofLp = volume.restrict (Ici v.ofLp) := by
    unfold qaB
    rw [← Measure.restrict_pi_pi]
    exact Measure.restrict_congr_set (Measure.univ_pi_Ioi_ae_eq_Ici (μ := fun _ => volume))
  change qT (qbg n) (fun x => F (e x)) =
    fun x => qI (qaD n) F (e x) at ha
  rw [htail,ha] at hFTC
  have he := (PiLp.volume_preserving_toLp (Fin n)).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
    (qI (qaD n) F) {x | ∀ i, v i≤x i}
  convert he.symm.trans hFTC using 1
  exact congrArg F (by simp [e])
@[simp] theorem qf2 (n : ℕ) (u : EuclideanSpace ℝ (Fin n)) :
    ((qaD n).map
      (fun m => qv (qf (Fin n)) m u)).prod =
      ∏ i, qz (u i) := by
  simp only [qaD,qbg,𝖋]
  change ((ġ n).map (fun i =>
    qv (qf (Fin n)) (EuclideanSpace.single i (1:ℝ)) u)).prod = _
  rw [← Fin.prod_univ_def]
  apply 𝓄 rfl
  intro i _
  convert qis i u using 1
  congr 2
  exact Subsingleton.elim _ _
theorem qfK (n : ℕ) (F : EuclideanSpace ℝ (Fin n) → ℂ)
    (hF : HasCompactSupport F) (hFs : ContDiff ℝ ∞ F) :
    qI (q3 (Fin n)) F =
      qI (qaD n) F := by
  ext v
  rw [← qcW (qf (Fin n))
    (q3 (Fin n)) F hF hFs v,
    ← qcW (qf (Fin n))
    (qaD n) F hF hFs v]
  apply integral_congr_ae
  filter_upwards [] with u
  change qq _ F hF hFs u *
    ((q3 (Fin n)).map (fun m => qv _ m u)).prod * _ =
    qq _ F hF hFs u *
    ((qaD n).map (fun m => qv _ m u)).prod * _
  rw [qbT,qf2]
theorem qeA (n : ℕ) (T : ℝ)
    (F : EuclideanSpace ℝ (Fin n) → ℂ) (hF : HasCompactSupport F)
    (hFs : ContDiff ℝ ∞ F) (hT : ∀ y∈tsupport F, ∀ i, y i≤T)
    (v : EuclideanSpace ℝ (Fin n)) (hv : ∀ i, 0≤v i) :
    qI (q3 (Fin n)) (q5 T F) v =
      F v := by
  rw [qfK n _ (qfI T F hF)
    (qf1 T F hF hFs),qiv T _ F hF hFs]
  rw [qgK T _ _ v hv]
  · exact qfJ n F hF hFs v
  · intro y hy i
    exact hT y (qhd (qaD n) F
      (subset_tsupport _ hy)) i
theorem qf3 {ι : Type*} [Fintype ι]
    (T : ℝ) (f : EuclideanSpace ℝ ι → ℝ) :
    q5 T (fun y => (f y:ℂ)) =
      fun v => (qbd T f v:ℂ) := by
  ext v
  simp only [q5,qbd,convolution_def,
    ContinuousLinearMap.lsmul_apply,ContinuousLinearMap.mul_apply', 𝕁,← 𝒾,integral_complex_ofReal]
noncomputable def qa {n : ℕ} (tau : ℝ) (f : (Fin n → ℝ) → ℝ) :
    (Fin n → ℝ) → ℝ :=
  fun v => qbd tau (fun y => f y.ofLp) (WithLp.toLp 2 v)
theorem qac {n : ℕ} (tau : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf : HasCompactSupport f) : HasCompactSupport (qa tau f) := by
  have hfc : HasCompactSupport (fun y : EuclideanSpace ℝ (Fin n) => f y.ofLp) :=
    hf.comp_isClosedEmbedding (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isClosedEmbedding
  exact (qit tau _ hfc).comp_isClosedEmbedding
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph.isClosedEmbedding
theorem qak {n : ℕ} (tau : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf : HasCompactSupport f) (hfs : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (qa tau f) := by
  have hfc : HasCompactSupport (fun y : EuclideanSpace ℝ (Fin n) => f y.ofLp) :=
    hf.comp_isClosedEmbedding (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isClosedEmbedding
  have hF : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) => f y.ofLp) :=
    hfs.comp (EuclideanSpace.equiv (Fin n) ℝ).contDiff
  exact (qiU tau _ hfc hF).comp
    (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff
theorem qfb {n : ℕ} {tau : ℝ} {f : (Fin n → ℝ) → ℝ}
    (hf : tsupport f ⊆ qe n tau) (y : Fin n → ℝ) (hy : y∈tsupport f)
    (i : Fin n) : y i≤tau := by
  have hh := hf hy
  exact (𝔨 (fun j _ => (hh.1 j).le) (𝒥 i)).trans hh.2.le
theorem q6 {n : ℕ} (tau : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf : tsupport f ⊆ qe n tau) (v : Fin n → ℝ) (hv : ∀ i, 0≤v i) :
    qa tau f v = ∫ y in Ici v, f y := by
  unfold qa
  rw [qjT tau _ _ _ hv]
  · unfold qh2
    have hm := (PiLp.volume_preserving_ofLp (Fin n)).setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding f (Ici v)
    exact hm
  · intro y hy i
    exact qfb hf y.ofLp (subset_tsupport f hy) i
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
theorem qaV {n : ℕ} (tau : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf : tsupport f ⊆ qe n tau) : qV (qa tau f) tau := by
  intro v hv hsum
  rw [q6 tau f hf v hv]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  by_contra hne
  have hh := hf (subset_tsupport f hne)
  have he : tau≤qdx y :=
    hsum.le.trans (𝒨 (fun i _ => hy i))
  exact (not_lt_of_ge he) hh.2
theorem qcl {n : ℕ} (tau : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf : HasCompactSupport f) (hfs : ContDiff ℝ ∞ f)
    (hsupp : tsupport f ⊆ qe n tau)
    (v : EuclideanSpace ℝ (Fin n)) (hv : ∀ i, 0≤v i) :
    qI (q3 (Fin n))
      (fun y : EuclideanSpace ℝ (Fin n) => (qa tau f y.ofLp:ℂ)) v =
      (f v.ofLp:ℂ) := by
  have hfc : HasCompactSupport (fun y : EuclideanSpace ℝ (Fin n) => (f y.ofLp:ℂ)) :=
    (hf.comp_isClosedEmbedding (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isClosedEmbedding).comp_left
      𝒸
  have hF : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) => (f y.ofLp:ℂ)) :=
    𝔆.contDiff.comp (hfs.comp (EuclideanSpace.equiv (Fin n) ℝ).contDiff)
  have hT : ∀ y∈tsupport (fun y : EuclideanSpace ℝ (Fin n) => (f y.ofLp:ℂ)),
      ∀ i, y i≤tau := by
    intro y hy i
    have hsub := tsupport_comp_subset (g := (Complex.ofReal : ℝ → ℂ)) 𝒸
      (fun y : EuclideanSpace ℝ (Fin n) => f y.ofLp)
    have hp := tsupport_comp_subset_preimage f (EuclideanSpace.equiv (Fin n) ℝ).continuous
    exact qfb hsupp y.ofLp (hp (hsub hy)) i
  have hh := qeA n tau _ hfc hF hT v hv
  rw [qf3] at hh
  convert hh using 1
  congr 2
noncomputable def qbD (n m : ℕ) :
    ((Fin n → ℝ) × (Fin m → ℝ)) ≃ᵐ (Fin (n+m) → ℝ) :=
  (Fin.appendHomeomorph n m).toMeasurableEquiv
@[simp] theorem qec (n m : ℕ) (p : (Fin n → ℝ) × (Fin m → ℝ)) :
    qbD n m p = Fin.append p.1 p.2 := rfl
theorem qcg (n m : ℕ) :
    MeasurePreserving (qbD n m) := by
  let e := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (n+m) => ℝ) finSumFinEquiv)
  have he : qbD n m=e := by
    ext p i
    change Fin.append p.1 p.2 i = e p i
    cases i using Fin.addCases with
    | left i => simp [e,MeasurableEquiv.coe_piCongrLeft,
        MeasurableEquiv.coe_sumPiEquivProdPi_symm,Equiv.piCongrLeft]
    | right i => simp [e,MeasurableEquiv.coe_piCongrLeft,
        MeasurableEquiv.coe_sumPiEquivProdPi_symm,Equiv.piCongrLeft]
  rw [he]
  exact (volume_measurePreserving_piCongrLeft (fun _ : Fin (n+m) => ℝ) finSumFinEquiv).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin n ⊕ Fin m => ℝ))
noncomputable def qi {n m : ℕ} (f : (Fin n → ℝ) → ℝ)
    (g : (Fin m → ℝ) → ℝ) (v : Fin (n+m) → ℝ) : ℝ :=
  f (fun i => v (i.castAdd m)) * g (fun i => v (i.natAdd n))
@[simp] theorem qa6 {n m : ℕ} (f : (Fin n → ℝ) → ℝ)
    (g : (Fin m → ℝ) → ℝ) (v : Fin n → ℝ) (w : Fin m → ℝ) :
    qi f g (Fin.append v w)=f v*g w := by
  simp [qi]
theorem qn {n m : ℕ} (f : (Fin n → ℝ) → ℝ)
    (g : (Fin m → ℝ) → ℝ) (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport (qi f g) := by
  have hk : IsCompact ((tsupport f) ×ˢ (tsupport g)) := hf.isCompact.prod hg.isCompact
  have hh : HasCompactSupport (fun p : (Fin n → ℝ) × (Fin m → ℝ) => f p.1*g p.2) := by
    apply hk.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hk.isClosed
    intro p hp
    have hm := mul_ne_zero_iff.mp hp
    exact ⟨subset_tsupport f hm.1,subset_tsupport g hm.2⟩
  exact hh.comp_isClosedEmbedding (Fin.appendHomeomorph n m).symm.isClosedEmbedding
theorem qs {n m : ℕ} (f : (Fin n → ℝ) → ℝ)
    (g : (Fin m → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (qi f g) := by
  unfold qi
  exact (hf.comp (contDiff_pi.mpr (fun i => contDiff_apply ℝ ℝ (i.castAdd m)))).mul
    (hg.comp (contDiff_pi.mpr (fun i => contDiff_apply ℝ ℝ (i.natAdd n))))
theorem qU {n m : ℕ} {a b : ℝ}
    (f : (Fin n → ℝ) → ℝ) (g : (Fin m → ℝ) → ℝ)
    (hf : tsupport f ⊆ qe n a) (hg : tsupport g ⊆ qe m b) :
    tsupport (qi f g) ⊆ qe (n+m) (a+b) := by
  intro v hv
  have hleft : (fun i : Fin n => v (i.castAdd m)) ∈ tsupport f := by
    exact tsupport_comp_subset_preimage (f := fun x : Fin (n+m) → ℝ =>
      fun i : Fin n => x (i.castAdd m)) f
      (continuous_pi (fun i => continuous_apply _)) (tsupport_mul_subset_left hv)
  have hright : (fun i : Fin m => v (i.natAdd n)) ∈ tsupport g := by
    exact tsupport_comp_subset_preimage (f := fun x : Fin (n+m) → ℝ =>
      fun i : Fin m => x (i.natAdd n)) g
      (continuous_pi (fun i => continuous_apply _)) (tsupport_mul_subset_right hv)
  refine ⟨?_,?_⟩
  · intro i
    cases i using Fin.addCases with
    | left i => exact (hf hleft).1 i
    | right i => exact (hg hright).1 i
  · change (∑ i, v i)<a+b
    rw [Fin.sum_univ_add]
    exact add_lt_add (hf hleft).2 (hg hright).2
theorem qmg {n m : ℕ} (f : (Fin n → ℝ) → ℝ)
    (g : (Fin m → ℝ) → ℝ) (v : Fin n → ℝ) (w : Fin m → ℝ) :
    (∫ y in Ici (Fin.append v w), qi f g y) =
      (∫ y in Ici v, f y)*(∫ y in Ici w, g y) := by
  have hd : (qbD n m) ⁻¹' Ici (Fin.append v w) = (Ici v) ×ˢ (Ici w) := by
    ext p
    change (∀ i, Fin.append v w i≤Fin.append p.1 p.2 i) ↔ _
    constructor
    · intro h
      exact ⟨fun i => by simpa using h (i.castAdd m),fun i => by simpa using h (i.natAdd n)⟩
    · rintro ⟨h1,h2⟩ i
      cases i using Fin.addCases with
      | left i => simpa using h1 i
      | right i => simpa using h2 i
  have hm := (qcg n m).setIntegral_preimage_emb
    (qbD n m).measurableEmbedding (qi f g) (Ici (Fin.append v w))
  rw [hd] at hm
  rw [← hm]
  simp only [qec,qa6]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact integral_prod_mul f g
theorem qdf {n m : ℕ} {a b : ℝ}
    (f : (Fin n → ℝ) → ℝ) (g : (Fin m → ℝ) → ℝ)
    (hf : tsupport f ⊆ qe n a) (hg : tsupport g ⊆ qe m b)
    (v : Fin n → ℝ) (w : Fin m → ℝ) (hv : ∀ i, 0≤v i) (hw : ∀ i, 0≤w i) :
    qa (a+b) (qi f g) (Fin.append v w) =
      qa a f v*qa b g w := by
  rw [q6 (a+b) _ (qU f g hf hg),
    q6 a f hf _ hv,q6 b g hg _ hw,qmg]
  intro i
  cases i using Fin.addCases with
  | left i => simpa using hv i
  | right i => simpa using hw i
@[simp] theorem qlb (X : ℕ) {n m : ℕ}
    (d : Fin n → ℕ) (e : Fin m → ℕ) :
    q1 X (Fin.append d e)=Fin.append (q1 X d) (q1 X e) := by
  ext i
  cases i using Fin.addCases <;> simp [q1]
@[simp] theorem qjp (X : ℕ) {n m : ℕ}
    (F : (Fin n → ℝ) → ℝ) (G : (Fin m → ℝ) → ℝ) (d : Fin n → ℕ) (e : Fin m → ℕ) :
    qg X (qi F G) (Fin.append d e)=
      qg X F d*qg X G e := by
  simp only [qg,qlb,qa6,Fin.prod_univ_add,
    Fin.append_left,Fin.append_right]
  ring
theorem qfL (X M : ℕ) {n m : ℕ}
    (F : (Fin n → ℝ) → ℝ) (G : (Fin m → ℝ) → ℝ) (b : Fin n → ℕ) (c : Fin m → ℕ) :
    qd X (qi F G) M (Fin.append b c)=
      qd X F M b*qd X G M c := by
  classical
  unfold qd
  rw [𝔂, ←𝔏]
  symm
  apply 𝔌 (Fin.appendEquiv n m)
  · intro p
    simp only [𝓷,𝒭,Fin.appendEquiv_apply]
    constructor
    · rintro ⟨h1,h2⟩ i
      cases i using Fin.addCases with
      | left i => simpa using h1 i
      | right i => simpa using h2 i
    · intro h
      exact ⟨fun i => by simpa using h (i.castAdd m),fun i => by simpa using h (i.natAdd n)⟩
  · intro p _
    exact (qjp X F G p.1 p.2).symm
theorem qce {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ℕ} (hX : 2≤X) (M : ℕ) (b : ι → ℕ) (F G : (ι → ℝ) → ℝ)
    (hFG : ∀ v, (∀ i, 0≤v i) → F v=G v) : qd X F M b=qd X G M b := by
  apply 𝒡 rfl
  intro d hd
  unfold qg
  congr 1
  apply hFG
  apply qbB hX
  intro i
  exact 𝔡 ((𝒭.mp hd) i)
theorem qbO {n m : ℕ} {a b : ℝ}
    (f : (Fin n → ℝ) → ℝ) (g : (Fin m → ℝ) → ℝ)
    (hf : tsupport f ⊆ qe n a) (hg : tsupport g ⊆ qe m b)
    {X : ℕ} (hX : 2≤X) (M : ℕ) (s : Fin n → ℕ) (t : Fin m → ℕ) :
    qd X (qa (a+b) (qi f g)) M (Fin.append s t)=
      qd X (qa a f) M s*qd X (qa b g) M t := by
  rw [←qfL]
  apply qce hX
  intro v hv
  let v1 : Fin n → ℝ := fun i => v (i.castAdd m)
  let v2 : Fin m → ℝ := fun i => v (i.natAdd n)
  have he : v=Fin.append v1 v2 := by ext i; cases i using Fin.addCases <;> simp [v1,v2]
  rw [he,qa6]
  exact qdf f g hf hg v1 v2 (fun i => hv _) (fun i => hv _)
@[simp] theorem ql2 (X : ℕ) {n : ℕ} (d : Fin n → ℕ) (e : ℕ) :
    q1 X (Fin.snoc d e) = Fin.snoc (q1 X d) (𝒜 e/𝒜 X) := by
  ext i
  cases i using Fin.lastCases <;> simp [q1]
theorem qiw (X : ℕ) {n : ℕ}
    (F : (Fin (n+1) → ℝ) → ℝ) (d : Fin n → ℕ) :
    qg X F (Fin.snoc d 1)=
      qg X (fun v => F (Fin.snoc v 0)) d := by
  simp [qg,ql2,Fin.prod_univ_castSucc]
theorem qfM {X M a n : ℕ} (hX : 2≤X) (hM : X<M+a)
    (F : (Fin (n+1) → ℝ) → ℝ) {rho : ℝ} (hrho : rho<1) (hb : qV F rho)
    (d : Fin n → ℕ) (hd : ∀ i, 0<d i) : qg X F (Fin.snoc d (M+a))=0 := by
  have hp : 0<M+a := by omega
  have hcoord := qbB hX (d := Fin.snoc d (M+a)) (by
    intro i; cases i using Fin.lastCases <;> simp [hp,hd])
  have hs : rho<∑ i,q1 X (Fin.snoc d (M+a)) i := by
    apply hrho.trans
    apply lt_of_lt_of_le _ (𝔨 (fun i _ => hcoord i) (𝒥 (Fin.last n)))
    simp only [q1,Fin.snoc_last]
    apply (lt_div_iff₀ (qw hX)).mpr
    simpa only [one_mul] using Real.log_lt_log (by exact_mod_cast (by omega : 0<X))
      (by exact_mod_cast hM)
  rw [qg,hb _ hcoord hs,mul_zero]
theorem qmP (X M : ℕ) {n : ℕ} (F : (Fin (n+1) → ℝ) → ℝ)
    (b : Fin n → ℕ) (a : ℕ) :
    qd X F M (Fin.snoc b a)=
      ∑ r∈(M+a).divisors, ∑ d∈𝓥 (fun i => (M+b i).divisors),
        qg X F (Fin.snoc d r) := by
  classical
  unfold qd
  rw [←𝔏]
  symm
  apply 𝔌 (Fin.snocEquiv (fun _ : Fin (n+1) => ℕ))
  · intro p
    simp only [𝓷,𝒭,Fin.snocEquiv]
    constructor
    · rintro ⟨h1,h2⟩ i
      cases i using Fin.lastCases with
      | last => simpa using h1
      | cast i => simpa using h2 i
    · intro h
      exact ⟨by simpa using h (Fin.last n),fun i => by simpa using h i.castSucc⟩
  · intro p _
    rfl
theorem qfy {X M a n : ℕ} (hX : 2≤X) (hM : X<M+a)
    (hp : 𝒳 (M+a)) (F : (Fin (n+1) → ℝ) → ℝ)
    {rho : ℝ} (hrho : rho<1) (hb : qV F rho) (b : Fin n → ℕ) :
    qd X F M (Fin.snoc b a)=qd X (fun v => F (Fin.snoc v 0)) M b := by
  rw [qmP,hp.divisors]
  rw [𝕄 (by simpa using hp.ne_one.symm),𝖍]
  have hz : (∑ d∈𝓥 (fun i => (M+b i).divisors),
      qg X F (Fin.snoc d (M+a)))=0 := by
    apply 𝔗
    intro d hd
    exact qfM hX hM F hrho hb d
      (fun i => 𝔡 ((𝒭.mp hd) i))
  rw [hz,add_zero]
  apply 𝒡 rfl
  intro d _
  exact qiw X F d
@[simp] theorem qlc {ι α : Type*} [Fintype ι]
    (b : ι → α) (r : α) (i : ι) : qcO b r i=if b i=r then 1 else 0 := by
  classical
  simp [qcO,WithLp.ofLp_sum,𝔦]
theorem qkU {ι α : Type*} [Fintype ι]
    (b : ι → α) (R : Finset α) (y : qbi b R → ℝ) (hy : ∀ r, 0≤y r) (i : ι) :
    0≤qaQ (fun r : qbi b R => qcO b r.val) y i := by
  classical
  simp only [qaQ,WithLp.ofLp_sum,𝔦,PiLp.smul_apply,smul_eq_mul,qlc]
  exact 𝒽 (fun r _ => mul_nonneg (hy r) (by split_ifs <;> norm_num))
theorem qjV {ι α : Type*} [Fintype ι]
    (b : ι → α) (R : Finset α) (i : ι)
    (hi : (𝒝.filter fun j => b j=b i).card=1)
    (y : qbi b R → ℝ) :
    qaQ (fun r : qbi b R => qcO b r.val) y i=0 := by
  classical
  simp only [qaQ,WithLp.ofLp_sum,𝔦,PiLp.smul_apply,smul_eq_mul,qlc]
  apply 𝔗
  intro r _
  have hr : b i≠r.val := by
    intro he
    have hh := (𝒞.mp r.property).2
    rw [←he,hi] at hh
    norm_num at hh
  simp [hr]
theorem qeS {n : ℕ} {tau : ℝ}
    (f : (Fin n → ℝ) → ℝ) (hf : HasCompactSupport f) (hfs : ContDiff ℝ ∞ f)
    (hsupp : tsupport f ⊆ qe n tau)
    {α : Type*} (b : Fin n → α) (R : Finset α) (hR : ∀ i,b i∈R)
    (hcard : ∀ r∈R, (𝒝.filter fun i => b i=r).card≤2)
    (hF : HasCompactSupport (fun v : EuclideanSpace ℝ (Fin n) => (qa tau f v.ofLp:ℂ)))
    (hFs : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin n) => (qa tau f v.ofLp:ℂ))) :
    qE (qq (qf (Fin n))
      (fun v => (qa tau f v.ofLp:ℂ)) hF hFs) (qx b R) =
      ∫ y, (f (qaQ (fun r : qbi b R => qcO b r.val) y).ofLp:ℂ)
        ∂qD (qbi b R) := by
  rw [qiT b R hR hcard]
  apply integral_congr_ae
  rw [qaO]
  filter_upwards [ae_restrict_mem (MeasurableSet.pi 𝕧 (fun _ _ => measurableSet_Ioi))] with y hy
  exact qcl tau f hf hfs hsupp _
    (qkU b R y (fun r => (hy r (𝔐 r)).le))
theorem qer {n : ℕ} {tau : ℝ}
    (f : (Fin n → ℝ) → ℝ) (hf : HasCompactSupport f) (hfs : ContDiff ℝ ∞ f)
    (hsupp : tsupport f ⊆ qe n tau)
    {α : Type*} (b : Fin n → α) (R : Finset α) (hR : ∀ i,b i∈R)
    (hcard : ∀ r∈R, (𝒝.filter fun i => b i=r).card≤2)
    (i : Fin n) (hi : (𝒝.filter fun j => b j=b i).card=1)
    (hF : HasCompactSupport (fun v : EuclideanSpace ℝ (Fin n) => (qa tau f v.ofLp:ℂ)))
    (hFs : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin n) => (qa tau f v.ofLp:ℂ))) :
    qE (qq (qf (Fin n))
      (fun v => (qa tau f v.ofLp:ℂ)) hF hFs) (qx b R)=0 := by
  rw [qeS f hf hfs hsupp b R hR hcard]
  apply integral_eq_zero_of_ae
  filter_upwards [] with y
  have hz : f (qaQ (fun r : qbi b R => qcO b r.val) y).ofLp=0 := by
    by_contra hne
    have hh := (hsupp (subset_tsupport f hne)).1 i
    have he := qjV b R i hi y
    change 0<qaQ (fun r : qbi b R => qcO b r.val) y i at hh
    rw [he] at hh
    exact lt_irrefl _ hh
  simp [hz]
@[simp] theorem qm9 {n : ℕ} {α : Type*} (y z : Fin n → α) (i : Fin n) :
    Fin.append y z (i.addNat n)=z i := by
  rw [←Fin.natAdd_eq_addNat,Fin.append_right]
def qhg (n : ℕ) : Fin (n+n) → Fin n := Fin.append id id
theorem qjq {n : ℕ} (r : Fin n) {K : Type*} [AddCommMonoid K]
    (w : Fin (n+n) → K) :
    (∑ i∈𝒝.filter (fun i => qhg n i=r), w i)=w (r.castAdd n)+w (r.natAdd n) := by
  classical
  rw [𝒹,Fin.sum_univ_add]
  simp [qhg]
@[simp] theorem qmV {n : ℕ} (r : Fin n) :
    (𝒝.filter fun i => qhg n i=r).card=2 := by
  simpa using qjq r (fun _ => (1:ℕ))
theorem qf4 {n : ℕ} (i j : Fin n) : i.castAdd n ≠ j.addNat n := by
  intro h
  have hval := congrArg Fin.val h
  simp only [Fin.val_castAdd,Fin.val_addNat] at hval
  omega
theorem qkV {n : ℕ} (i j : Fin n) : i.addNat n ≠ j.castAdd n :=
  (qf4 j i).symm
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
def qex {ι : Type*} (r : Setoid ι) (α : Type*) :=
  {b : ι → α // Setoid.ker b = r}
noncomputable def qia {ι α : Type*} {r : Setoid ι} (b : qex r α) :
    Quotient r → α :=
  Quotient.lift b.val (by
    intro i j hij
    rw [←b.property] at hij
    exact hij)
@[simp] theorem qne {ι α : Type*} {r : Setoid ι} (b : qex r α) (i : ι) :
    qia b (Quotient.mk r i)=b.val i := rfl
theorem qld {ι α : Type*} {r : Setoid ι} (b : qex r α) :
    𝒢 (qia b) := by
  intro x y
  induction x using Quotient.inductionOn with | h i =>
    induction y using Quotient.inductionOn with | h j =>
      intro h
      apply Quotient.sound
      rw [←b.property]
      exact h
noncomputable def qY {ι α : Type*} [Fintype ι] [Fintype α]
    (r : Setoid ι) : Finset (ι → α) := 𝒝.filter (fun b => Setoid.ker b=r)
@[simp] theorem qcv {ι α : Type*} [Fintype ι] [Fintype α]
    (r : Setoid ι) (b : ι → α) : b∈qY r ↔ Setoid.ker b=r := by
  simp [qY]
noncomputable instance finiteSetoidFintype (ι : Type*) [Fintype ι] : Fintype (Setoid ι) := Ł (fun r : Setoid ι => r.r) (fun _ _ h => Setoid.ext (by intro i j; exact Iff.of_eq (congrFun (congrFun h i) j)))
theorem qhh {ι α K : Type*} [Fintype ι] [Fintype α] [AddCommMonoid K]
    (f : (ι → α) → K) :
    (∑ r : Setoid ι, ∑ b∈qY (α:=α) r, f b)=∑ b : ι → α, f b := by
  classical
  simp only [qY]
  exact 𝕭 (fun _ _ => 𝒥 _) _
theorem qfc {ι α β : Type*} [Fintype ι]
    (a : ι → α) (b : ι → β) (hab : ∀ i j, a i=a j ↔ b i=b j) :
    qx a (𝒝.image a)=qx b (𝒝.image b) := by
  classical
  ext S
  simp only [qH]
  constructor <;> rintro ⟨hS,h⟩
  · exact ⟨hS,fun i hi j hj => (hab i j).mp (h i hi j hj)⟩
  · exact ⟨hS,fun i hi j hj => (hab i j).mpr (h i hi j hj)⟩
theorem qmt {m n : ℕ} {α : Type*} (a : Fin m → α) (b : Fin n → α) (r : α) :
    (𝒝.filter fun i => Fin.append a b i=r).card=
      (𝒝.filter fun i => a i=r).card+(𝒝.filter fun i => b i=r).card := by
  classical
  simp only [Finset.card_eq_sum_ones,𝒹,Fin.sum_univ_add,Fin.append_left,Fin.append_right]
theorem qjW {m n : ℕ} {α : Type*}
    (a : Fin m → α) (b : Fin n → α) (ha : 𝒢 a) (hb : 𝒢 b) (r : α) :
    (𝒝.filter fun i => Fin.append a b i=r).card≤2 := by
  classical
  rw [qmt]
  have h1 : (𝒝.filter fun i => a i=r).card≤1 := by
    apply 𝖚.mpr
    intro i hi j hj
    exact ha ((𝒞.mp hi).2.trans (𝒞.mp hj).2.symm)
  have h2 : (𝒝.filter fun i => b i=r).card≤1 := by
    apply 𝖚.mpr
    intro i hi j hj
    exact hb ((𝒞.mp hi).2.trans (𝒞.mp hj).2.symm)
  omega
theorem qle {m n : ℕ} {α : Type*}
    (a : Fin m → α) (b : Fin n → α) (ha : 𝒢 a)
    (i : Fin m) (hi : a i∉𝒱 b) :
    (𝒝.filter fun j => Fin.append a b j=Fin.append a b (i.castAdd n)).card=1 := by
  classical
  have he : (𝒝.filter fun j => Fin.append a b j=Fin.append a b (i.castAdd n))=
      {i.castAdd n} := by
    ext j
    cases j using Fin.addCases with
    | left j => simp [ha.eq_iff]
    | right j =>
      have hn : b j≠a i := fun h => hi ⟨j,h⟩
      have hne : Fin.natAdd m j≠i.castAdd n := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_natAdd,Fin.val_castAdd] at hv
        omega
      simp [hn,hne]
  rw [he,𝖇]
theorem qkW {m n : ℕ} {α : Type*}
    (a : Fin m → α) (b : Fin n → α) (hb : 𝒢 b)
    (i : Fin n) (hi : b i∉𝒱 a) :
    (𝒝.filter fun j => Fin.append a b j=Fin.append a b (i.natAdd m)).card=1 := by
  classical
  have he : (𝒝.filter fun j => Fin.append a b j=Fin.append a b (i.natAdd m))=
      {i.natAdd m} := by
    ext j
    cases j using Fin.addCases with
    | left j =>
      have hn : a j≠b i := fun h => hi ⟨j,h⟩
      have hne : j.castAdd n≠Fin.natAdd m i := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_natAdd,Fin.val_castAdd] at hv
        omega
      simp [hn,hne]
    | right j => simp [hb.eq_iff]
  rw [he,𝖇]
theorem qch {m n : ℕ} {tau : ℝ}
    (f : (Fin m → ℝ) → ℝ) (g : (Fin n → ℝ) → ℝ)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hfs : ContDiff ℝ ∞ f) (hgs : ContDiff ℝ ∞ g)
    (hsf : tsupport f ⊆ qe m tau) (hsg : tsupport g ⊆ qe n tau)
    {α : Type*} (a : Fin m → α) (b : Fin n → α)
    (ha : 𝒢 a) (hb : 𝒢 b) (hab : 𝒱 a≠𝒱 b)
    (hF : HasCompactSupport (fun v : EuclideanSpace ℝ (Fin (m+n)) =>
      (qa (tau+tau) (qi f g) v.ofLp:ℂ)))
    (hFs : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin (m+n)) =>
      (qa (tau+tau) (qi f g) v.ofLp:ℂ))) :
    qE (qq (qf (Fin (m+n)))
      (fun v => (qa (tau+tau) (qi f g) v.ofLp:ℂ)) hF hFs)
      (qx (Fin.append a b) (𝒝.image (Fin.append a b)))=0 := by
  classical
  have hh : ∃ i : Fin (m+n),
      (𝒝.filter fun j => Fin.append a b j=Fin.append a b i).card=1 := by
    by_cases hsub : 𝒱 a⊆𝒱 b
    · have hnot : ¬𝒱 b⊆𝒱 a := fun h => hab (Set.Subset.antisymm hsub h)
      obtain ⟨v,⟨i,rfl⟩,hi⟩ := Ğ.mp hnot
      exact ⟨i.natAdd m,qkW a b hb i hi⟩
    · obtain ⟨v,⟨i,rfl⟩,hi⟩ := Ğ.mp hsub
      exact ⟨i.castAdd n,qle a b ha i hi⟩
  obtain ⟨i,hi⟩ := hh
  exact qer (qi f g)
    (qn f g hf hg) (qs f g hfs hgs)
    (qU f g hsf hsg) (Fin.append a b) _
    (fun i => 𝔙 _ (𝒥 _))
    (fun r _ => qjW a b ha hb r) i hi hF hFs
noncomputable def qmB {ι α : Type*} {r : Setoid ι} (b : qex r α) :
    Quotient r ↪ α := ⟨qia b,qld b⟩
noncomputable def qmC {ι α : Type*} (r : Setoid ι) (e : Quotient r ↪ α) :
    qex r α := ⟨fun i => e (Quotient.mk r i),by
  apply Setoid.ext
  intro i j
  change e (Quotient.mk r i)=e (Quotient.mk r j) ↔ r i j
  rw [e.injective.eq_iff,Quotient.eq]⟩
noncomputable def qlf {ι α : Type*} (r : Setoid ι) :
    qex r α ≃ (Quotient r ↪ α) where
  toFun := qmB
  invFun := qmC r
  left_inv b := by apply Subtype.ext; rfl
  right_inv e := by
    apply Function.Embedding.ext
    intro x
    induction x using Quotient.inductionOn with | h i => rfl
noncomputable def qmu {ι α : Type*} [Fintype ι] [Fintype α] (r : Setoid ι) :
    {b // b∈qY (α:=α) r} ≃ (Quotient r ↪ α) :=
  (Equiv.subtypeEquivRight (fun b => qcv r b)).trans (qlf r)
theorem qc2 {lam : ℝ} (hlam : 0≤lam) :
    Tendsto (fun X : ℕ => (qb lam X:ℝ)/𝒜 X) atTop (𝓝 lam) := by
  have hlog : Tendsto (fun X : ℕ => 𝒜 (X:ℝ)) atTop atTop :=
    𝒻.comp tendsto_natCast_atTop_atTop
  have hinv := tendsto_inv_atTop_zero.comp hlog
  have hlo : Tendsto (fun X : ℕ => lam-(𝒜 (X:ℝ))⁻¹) atTop (𝓝 lam) := by
    simpa using tendsto_const_nhds.sub hinv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 2] with X hX
    have hL := qw hX
    apply (le_div_iff₀ hL).mpr
    have hh := (Nat.lt_floor_add_one (lam*𝒜 (X:ℝ))).le
    dsimp [qb]
    have he : (lam-(𝒜 (X:ℝ))⁻¹)*𝒜 X=lam*𝒜 X-1 := by
      field_simp
    rw [he]
    linarith
  · filter_upwards [eventually_ge_atTop 2] with X hX
    exact (div_le_iff₀ (qw hX)).mpr (qcx hlam hX)
theorem qbV {lam : ℝ} (hlam : 0<lam) :
    Tendsto (qb lam) atTop atTop := by
  exact tendsto_nat_floor_atTop.comp ((𝒻.comp tendsto_natCast_atTop_atTop).const_mul_atTop hlam)
theorem qcF {lam : ℝ} (hlam : 0≤lam) (K : ℕ) :
    ∀ᶠ X : ℕ in atTop, K*qb lam X≤qar 2 (𝒜 X) := by
  have hlog : Tendsto (fun X : ℕ => 𝒜 (X:ℝ)) atTop atTop :=
    𝒻.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,hlog.eventually_ge_atTop ((K:ℝ)*lam)] with X hX hL
  apply (𝔬 (by positivity : 0≤(𝒜 (X:ℝ))^2)).mpr
  push_cast
  have hh := qcx hlam hX
  nlinarith [mul_le_mul_of_nonneg_left hh (𝒵 K),
    mul_le_mul_of_nonneg_right hL (qw hX).le]
theorem qdo (s : ℕ) {K : ℕ} (hK : 0<K)
    (H : ℕ → ℕ) (a : ℕ → Fin s → ℤ) (hH : Tendsto H atTop atTop)
    (hdiam : ∀ᶠ X : ℕ in atTop, qcs (h:=H X) (a X) (K*H X)) :
    Tendsto (fun X => qaH (h:=H X) (a X)) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨h₀,hh₀⟩ := qkb s hK hε
  filter_upwards [hH.eventually_ge_atTop h₀,hdiam] with X hX hd
  exact (by simpa only [Real.dist_eq] using hh₀ (H X) hX (a X) hd)
noncomputable def qp {ι : Type*} [Fintype ι] (r : Setoid ι) : ι → ℕ :=
  fun i => (𝓴 (Quotient r) (Quotient.mk r i)).val
theorem qcG {ι : Type*} [Fintype ι] (r : Setoid ι) :
    Setoid.ker (qp r)=r := by
  apply Setoid.ext
  intro i j
  change (𝓴 (Quotient r) (Quotient.mk r i)).val=
    (𝓴 (Quotient r) (Quotient.mk r j)).val ↔ r i j
  rw [Fin.val_inj,(𝓴 (Quotient r)).injective.eq_iff,Quotient.eq]
theorem qdp {s h : ℕ} (a : ℤ) (n : Fin s → Fin h) :
    𝒢 (qt (fun _ => a) n) ↔ 𝒢 n := by
  constructor
  · intro hn i j he
    apply hn
    simp [qt,he]
  · intro hn i j he
    apply hn
    have hv : (n i:ℕ)=(n j:ℕ) := by
      exact_mod_cast (add_left_cancel he : (n i:ℤ)=(n j:ℤ))
    exact Fin.ext hv
noncomputable def qa0 {ι : Type*} [Fintype ι] (r : Setoid ι) (h : ℕ) (a : ℤ) :
    {b // b∈qY (α:=Fin h) r} ≃
    {n // n∈qh (s:=𝒣 (Quotient r)) (h:=h) (fun _ => a)} :=
  (qmu r).trans
    ((Equiv.embeddingCongr (𝓴 (Quotient r)) (Equiv.refl (Fin h))).trans
      ((Equiv.subtypeInjectiveEquivEmbedding _ _).symm.trans
        (Equiv.subtypeEquivRight (fun n => by
          simp only [qh,𝒞,𝒥,true_and,
            qdp]))))
@[simp] theorem qkm {ι : Type*} [Fintype ι] (r : Setoid ι) (h : ℕ) (a : ℤ)
    (b : {b // b∈qY (α:=Fin h) r}) (j : Fin (𝒣 (Quotient r))) :
    (qa0 r h a b).val j=
      qia ⟨b.val,(qcv r b.val).mp b.property⟩
        ((𝓴 (Quotient r)).symm j) := rfl
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
theorem qix {ι α β : Type*} (b : ι → α) (f : α → β) (hf : 𝒢 f) :
    Setoid.ker (f∘b)=Setoid.ker b := by
  apply Setoid.ext
  intro i j
  exact hf.eq_iff
theorem qkX {ι : Type*} [Fintype ι] (r : Setoid ι) :
    Setoid.ker (fun i => (qp r i:ℤ))=r := by
  have h := qix (qp r) (fun n : ℕ => (n:ℤ)) (by intro m n hm; exact_mod_cast (show (m:ℤ)=(n:ℤ) from hm))
  exact h.trans (qcG r)
theorem qlg {ι : Type*} [Fintype ι] (b c : ι → ℤ)
    (h : Setoid.ker b=Setoid.ker c) : qJ b=qJ c := by
  classical
  ext S
  simp only [qJ,qH]
  have hc (i j : ι) : b i=b j ↔ c i=c j := by
    change (Setoid.ker b) i j ↔ (Setoid.ker c) i j
    rw [h]
  constructor <;> rintro ⟨hS,he⟩
  · exact ⟨hS,fun i hi j hj => (hc i j).mp (he i hi j hj)⟩
  · exact ⟨hS,fun i hi j hj => (hc i j).mpr (he i hi j hj)⟩
noncomputable def qbj {ι : Type*} [Fintype ι] (r : Setoid ι) :
    Finset (Finset ι) := qJ (fun i => (qp r i:ℤ))
theorem qhN (X M : ℕ) (F : (Fin 0 → ℝ) → ℝ) (b : Fin 0 → ℕ) :
    qd X F M b=F 0 := by
  classical
  have h : 𝓥 (fun i => (M+b i).divisors)={(0 : Fin 0 → ℕ)} := by
    ext d
    simp [funext_iff]
  rw [qd,h,𝖍]
  simp only [qg,Fin.prod_univ_zero,one_mul]
  congr 1
  ext i
  exact Fin.elim0 i
theorem qhy {X M b : ℕ} (hX : 2≤X) (hM : X<M+b)
    (hp : 𝒳 (M+b)) (G : (Fin 1 → ℝ) → ℝ) {rho : ℝ}
    (hrho : rho<1) (hbudget : qV G rho) :
    qd X G M (fun _ => b)=G 0 := by
  have ht : (fun _ : Fin 1 => b)=Fin.snoc (0 : Fin 0 → ℕ) b := by ext i; fin_cases i; rfl
  rw [ht,qfy hX hM hp G hrho hbudget,qhN]
  congr 1
theorem qf5 {X M b Y : ℕ} (hX : 2≤X) (hY : M+b≤Y) (hYP : 1≤Y) :
    theta (M+b)/𝒜 X≤𝒜 Y/𝒜 X := by
  apply div_le_div_of_nonneg_right _ (qw hX).le
  by_cases hp : 𝒳 (M+b)
  · rw [theta,if_pos hp]
    exact 𝓔 (by exact_mod_cast hp.pos) (by exact_mod_cast hY)
  · rw [theta,if_neg hp]
    exact 𝒪 (by exact_mod_cast hYP)
theorem qiV {X M b Y : ℕ} (hX : 2≤X) (hM : X<M+b)
    (hY : M+b≤Y) (hYP : 1≤Y) (G : (Fin 1 → ℝ) → ℝ) {rho : ℝ}
    (hrho : rho<1) (hbudget : qV G rho) (hG : G 0=1) :
    theta (M+b)/𝒜 X≤(𝒜 Y/𝒜 X)*qd X G M (fun _ => b)^2 := by
  by_cases hp : 𝒳 (M+b)
  · rw [qhy hX hM hp G hrho hbudget,hG,one_pow,mul_one]
    exact qf5 hX hY hYP
  · rw [theta,if_neg hp,zero_div]
    exact mul_nonneg (div_nonneg (𝒪 (by exact_mod_cast hYP))
      (qw hX).le) (sq_nonneg _)
theorem qiy {α : Type*} [DecidableEq α]
    (B : Finset α) (f : α → ℝ) :
    (∑ b∈B,f b)^2=(∑ b∈B,f b^2)+∑ b∈B,∑ c∈B.erase b,f b*f c := by
  rw [pow_two,𝔂,←𝒺]
  apply 𝒡 rfl
  intro b hb
  rw [←𝖎 B (fun c => f b*f c) hb]
  ring
theorem qjX {X M Y : ℕ} (hX : 2≤X) (hYP : 1≤Y)
    (B : Finset ℕ) (hM : ∀ b∈B, X<M+b) (hY : ∀ b∈B, M+b≤Y)
    (G : (Fin 1 → ℝ) → ℝ) {rho : ℝ}
    (hrho : rho<1) (hbudget : qV G rho) (hG : G 0=1) :
    q8 X B M^2≤(𝒜 Y/𝒜 X)*q8 X B M+
      (𝒜 Y/𝒜 X)^2*∑ b∈B,∑ c∈B.erase b,
        qd X G M (fun _ => b)^2*qd X G M (fun _ => c)^2 := by
  classical
  let t := fun b => theta (M+b)/𝒜 X
  let q := 𝒜 Y/𝒜 X
  let D := fun b => qd X G M (fun _ => b)
  have ht (b : ℕ) : 0≤t b := div_nonneg (qc8 _) (qw hX).le
  have hq : 0≤q := div_nonneg (𝒪 (by exact_mod_cast hYP)) (qw hX).le
  have he : q8 X B M=∑ b∈B,t b := by rw [q8,𝓊]
  have hupper (b : ℕ) (hb : b∈B) : t b≤q := qf5 hX (hY b hb) hYP
  have hmajor (b : ℕ) (hb : b∈B) : t b≤q*(D b)^2 :=
    qiV hX (hM b hb) (hY b hb) hYP G hrho hbudget hG
  rw [he,qiy,𝒦,𝒦]
  apply add_le_add
  · apply 𝒨
    intro b hb
    simpa only [pow_two] using mul_le_mul_of_nonneg_right (hupper b hb) (ht b)
  · apply 𝒨
    intro b hb
    rw [𝒦]
    apply 𝒨
    intro c hc
    have hcB := Finset.mem_of_mem_erase hc
    have hh := mul_le_mul (hmajor b hb) (hmajor c hcB) (ht c)
      (mul_nonneg hq (sq_nonneg (D b)))
    dsimp [q,D] at hh
    nlinarith
noncomputable def qA {n s h : ℕ} (p : Fin n → Fin s)
    (a : Fin s → ℕ) (u : Fin s → Fin h) : Fin n → ℕ :=
  fun i => a (p i)+(u (p i):ℕ)
theorem qfz {n s h : ℕ} (p : Fin n → Fin s)
    (a : Fin s → ℕ) (u : Fin s → Fin h)
    (hu : u∈qh (fun j => (a j:ℤ))) :
    qJ (fun i => (qA p a u i:ℤ))=
      qJ (fun i => ((p i).val:ℤ)) := by
  apply qlg
  apply Setoid.ext
  intro i j
  have hi := (𝒞.mp hu).2
  change ((qA p a u i:ℤ)=(qA p a u j:ℤ)) ↔
    ((p i).val:ℤ)=((p j).val:ℤ)
  have he (i : Fin n) : (qA p a u i:ℤ)=qt (fun j => (a j:ℤ)) u (p i) := by
    simp only [qA,qt,𝓣]
  rw [he,he,hi.eq_iff]
  constructor
  · intro h; rw [h]
  · intro h; apply Fin.ext; exact_mod_cast h
theorem qf6 {n s h : ℕ} (p : Fin n → Fin s)
    (hp : 𝓨 p) (a : Fin s → ℕ) (u : Fin s → Fin h) :
    (𝒝.image fun i => (qA p a u i:ℤ))=
      𝒝.image (qt (fun j => (a j:ℤ)) u) := by
  classical
  ext x
  simp only [𝒯,𝒥,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨p i,by simp only [qt,qA,𝓣]⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨i,rfl⟩ := hp j
    exact ⟨i,by simp only [qt,qA,𝓣]⟩
theorem qdq {n s : ℕ} (p : Fin n → Fin s)
    (hp : 𝓨                   p) :
    (∑ S∈qJ (fun i => ((p i).val:ℤ)),(-1:ℤ)^S.card)=-(s:ℤ) := by
  classical
  rw [qlD]
  have he : (𝒝.image fun i => ((p i).val:ℤ))=
      𝒝.image (fun j : Fin s => (j.val:ℤ)) := by
    ext x
    simp only [𝒯,𝒥,true_and]
    constructor
    · rintro ⟨i,rfl⟩; exact ⟨p i,rfl⟩
    · rintro ⟨j,rfl⟩; obtain ⟨i,rfl⟩ := hp j; exact ⟨i,rfl⟩
  rw [he,𝓙]
  · simp only [𝓁,𝓅]
  · intro i j hij; apply Fin.ext; exact_mod_cast (show (i.val:ℤ)=(j.val:ℤ) from hij)
theorem qkY {s h : ℕ} (a : Fin s → ℤ)
    (f g : (Fin s → Fin h) → ℂ) {L E : ℝ} (hL : 0<L) (hE : 0≤E)
    (herr : ∀ u∈qh a, ‖(L:ℂ)^s*f u-g u‖≤E) :
    ‖(∑ u∈qh a,f u)-(∑ u∈qh a,g u)/(L:ℂ)^s‖≤((h:ℝ)/L)^s*E := by
  classical
  have hb : ‖∑ u∈qh a,((L:ℂ)^s*f u-g u)‖≤(h:ℝ)^s*E := by
    calc
      _ ≤ ∑ _u∈qh (h:=h) a,E := norm_sum_le_of_le _ herr
      _ = ((qh (h:=h) a).card:ℝ)*E := by simp
      _ ≤ (h:ℝ)^s*E := by
        apply mul_le_mul_of_nonneg_right _ hE
        have hc := 𝓿 (show qh (h:=h) a⊆𝒝 from 𝔷 _)
        simpa only [𝓁,𝕬,𝓅,𝕴] using
          (show ((qh (h:=h) a).card:ℝ)≤(𝒣 (Fin s → Fin h):ℝ) from by exact_mod_cast hc)
  rw [𝓆,←𝒦] at hb
  have hLc : (L:ℂ)≠0 := by exact_mod_cast ne_of_gt hL
  have he : (∑ u∈qh a,f u)-(∑ u∈qh a,g u)/(L:ℂ)^s=
      ((L:ℂ)^s*(∑ u∈qh a,f u)-∑ u∈qh a,g u)/(L:ℂ)^s := by
    field_simp [hLc]
  rw [he,norm_div,norm_pow,𝓃,𝒬,abs_of_pos hL]
  apply (div_le_iff₀ (pow_pos hL _)).mpr
  apply le_trans hb
  apply le_of_eq
  rw [div_pow]
  field_simp
theorem qed (s : ℕ) (H : ℕ → ℕ) (a : ℕ → Fin s → ℤ)
    (L E : ℕ → ℝ) (lam : ℝ)
    (f g : (X : ℕ) → (Fin s → Fin (H X)) → ℂ)
    (hL : ∀ᶠ X in atTop,0<L X)
    (hHL : Tendsto (fun X => (H X:ℝ)/L X) atTop (𝓝 lam))
    (hE : Tendsto E atTop (𝓝 0))
    (herr : ∀ᶠ X in atTop, ∀ u∈qh (a X),‖(L X:ℂ)^s*f X u-g X u‖≤E X) :
    Tendsto (fun X => (∑ u∈qh (a X),f X u)-
      (∑ u∈qh (a X),g X u)/(L X:ℂ)^s) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a:=fun X => ((H X:ℝ)/L X)^s*|E X|)
  · filter_upwards [hL,herr] with X hLX hX
    exact qkY (a X) (f X) (g X) hLX (abs_nonneg _) (fun u hu =>
      (hX u hu).trans (le_abs_self _))
  · simpa only [abs_zero,mul_zero] using (hHL.pow s).mul hE.abs
theorem qfd {s h K : ℕ} (a : Fin s → ℕ) (ha : ∀ j,a j≤K*h) :
    qcs (h:=h) (fun j => (a j:ℤ)) ((K+1)*h) := by
  intro u i j
  dsimp [qt]
  have hi := (u i).isLt
  have hj := (u j).isLt
  have hai := ha i
  have haj := ha j
  have hk : K*h+h=(K+1)*h := by ring
  omega
theorem qes {n s K : ℕ} {lam : ℝ} (hlam : 0<lam)
    (p : Fin (n+1) → Fin s) (hp : 𝓨 p)
    (a : ℕ → Fin s → ℕ)
    (ha : ∀ᶠ X : ℕ in atTop, ∀ j,a X j≤K*qb lam X)
    (F : (Fin (n+1) → ℝ) → ℝ) (rho : ℝ)
    (hrho : 0≤rho) (hrho1 : rho<1) (hbudget : qV F rho)
    (hF : HasCompactSupport (fun v : EuclideanSpace ℝ (Fin (n+1)) => (F v.ofLp:ℂ)))
    (hFs : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin (n+1)) => (F v.ofLp:ℂ)))
    (M : ℝ) (hM : 0≤M) (hbound : ∀ v, (∀ i,0≤v i) → |F v|≤M) :
    Tendsto (fun X : ℕ => ∑ u∈qh (h:=qb lam X) (fun j => (a X j:ℤ)),
      (qj X (fun m => qd X F m (qA p (a X) u)):ℂ)) atTop
      (𝓝 ((lam:ℂ)^s*qE
        (qq (qf (Fin (n+1)))
          (fun v => (F v.ofLp:ℂ)) hF hFs) (qJ (fun i => ((p i).val:ℤ))))) := by
  classical
  let B := qJ (fun i => ((p i).val:ℤ))
  let c := qE (qq (qf (Fin (n+1)))
    (fun v => (F v.ofLp:ℂ)) hF hFs) B
  let H := qb lam
  let az := fun X j => (a X j:ℤ)
  let f := fun X (u : Fin s → Fin (H X)) =>
    (qj X (fun m => qd X F m (qA p (a X) u)):ℂ)
  let g := fun X (u : Fin s → Fin (H X)) =>
    (qay (𝒝.image (qt (az X) u)):ℂ)*c
  obtain ⟨E,hE,herr⟩ := qfn F rho hrho hrho1 hbudget
    hF hFs M hM hbound B (qhc _) s 2 (by omega)
    (qdq p hp)
  have herror : ∀ᶠ X in atTop, ∀ u∈qh (az X),
      ‖(𝒜 X:ℂ)^s*f X u-g X u‖≤E X := by
    filter_upwards [herr,ha,qcF hlam.le (2*(K+1))]
      with X hX haX hcut
    intro u hu
    have hb (i : Fin (n+1)) : qA p (a X) u i≤(K+1)*H X := by
      have hi := (u (p i)).isLt
      have hh := haX (p i)
      dsimp [H] at hi
      dsimp [qA,H]
      rw [Į,one_mul]
      omega
    have hz := hX (qA p (a X) u) (qfz p (a X) u hu)
       ((K+1)*H X) hb (by simpa only [ħ] using hcut)
    rw [qf6 p hp] at hz
    exact hz
  have hL : ∀ᶠ X : ℕ in atTop,0<𝒜 X := by
    filter_upwards [eventually_ge_atTop 2] with X hX
    exact qw hX
  have hHL := qc2 hlam.le
  have he := qed s H az (fun X => 𝒜 X) E lam f g hL hHL hE herror
  have hmean : Tendsto (fun X => qaH (h:=H X) (az X)) atTop (𝓝 1) := by
    apply qdo s (K:=K+1) (by omega) H az (qbV hlam)
    filter_upwards [ha] with X hX
    exact qfd (a X) hX
  have hmain : Tendsto (fun X => (∑ u∈qh (az X),g X u)/(𝒜 X:ℂ)^s)
      atTop (𝓝 ((lam:ℂ)^s*c)) := by
    have hh := ((𝓺.continuousAt.tendsto.comp hHL).pow s).mul
      (𝓺.continuousAt.tendsto.comp hmean)
    have hh' := hh.mul_const c
    simp only [𝕚,mul_one] at hh'
    apply hh'.congr'
    filter_upwards [hL,(qbV hlam).eventually_ge_atTop 1] with X hLX hHX
    have hHC : ((H X:ℕ):ℂ)≠0 := by exact_mod_cast (show H X≠0 by dsimp [H]; omega)
    have hLC : (𝒜 X:ℂ)≠0 := by exact_mod_cast ne_of_gt hLX
    change (((H X:ℝ)/(𝒜 X):ℝ):ℂ)^s * (qaH (h:=H X) (az X):ℂ)*c =
      (∑ u∈qh (az X),g X u)/(𝒜 X:ℂ)^s
    simp only [g,←𝓜,←𝓇,qaH, 𝔁,𝓶,𝓀]
    rw [div_pow]
    field_simp
  have h := he.add hmain
  simp only [sub_add_cancel,zero_add] at h
  exact h
theorem qmh {X : ℕ} (f g : ℕ → ℝ)
    (h : ∀ m∈𝒩 X (2*X),f m≤g m) : qj X f≤qj X g := by
  exact div_le_div_of_nonneg_right (𝒨 h) (𝒵 X)
theorem qm4 (X : ℕ) (f g : ℕ → ℝ) :
    qj X (fun m => f m+g m)=qj X f+qj X g := by
  rw [qj,𝒺,add_div]
  rfl
theorem qbx (X : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    qj X (fun m => c*f m)=c*qj X f := by
  simp only [qj,←𝒦,mul_div_assoc]
theorem qaF {α : Type*} (X : ℕ) (S : Finset α) (f : α → ℕ → ℝ) :
    qj X (fun m => ∑ i∈S,f i m)=∑ i∈S,qj X (f i) := by
  unfold qj
  rw [𝓏,𝓊]
theorem qf7 {X Y : ℕ} (hX : 2≤X) (hYP : 1≤Y)
    (B : Finset ℕ) (hM : ∀ m ∈ 𝒩 X (2*X), ∀ b ∈ B, X < m+b)
    (hY : ∀ m ∈ 𝒩 X (2*X), ∀ b ∈ B, m+b ≤ Y)
    (W : ℕ → ℝ) (hW : ∀ m∈𝒩 X (2*X),0≤W m)
    (G : (Fin 1 → ℝ) → ℝ) {rho : ℝ}
    (hrho : rho<1) (hbudget : qV G rho) (hG : G 0=1) :
    qj X (fun m => W m*q8 X B m^2)≤
      (𝒜 Y/𝒜 X)*qj X (fun m => W m*q8 X B m)+
      (𝒜 Y/𝒜 X)^2*∑ b∈B,∑ c∈B.erase b,
        qj X (fun m => W m*qd X G m (fun _ => b)^2*
          qd X G m (fun _ => c)^2) := by
  classical
  have hh := qmh (X:=X) (fun m => W m*q8 X B m^2)
    (fun m => W m*((𝒜 Y/𝒜 X)*q8 X B m+
      (𝒜 Y/𝒜 X)^2*∑ b∈B,∑ c∈B.erase b,
        qd X G m (fun _ => b)^2*qd X G m (fun _ => c)^2)) (by
      intro m hm
      exact mul_le_mul_of_nonneg_left (qjX hX hYP B
        (hM m hm) (hY m hm) G hrho hbudget hG) (hW m hm))
  have he : (fun m => W m*((𝒜 Y/𝒜 X)*q8 X B m+
      (𝒜 Y/𝒜 X)^2*∑ b∈B,∑ c∈B.erase b,
        qd X G m (fun _ => b)^2*qd X G m (fun _ => c)^2))=
      (fun m => (𝒜 Y/𝒜 X)*(W m*q8 X B m)+
        (𝒜 Y/𝒜 X)^2*(∑ b∈B,∑ c∈B.erase b,
          W m*qd X G m (fun _ => b)^2*qd X G m (fun _ => c)^2)) := by
    funext m
    have hs : (∑ b∈B,∑ c∈B.erase b,
        W m*qd X G m (fun _ => b)^2*qd X G m (fun _ => c)^2)=
        W m*(∑ b∈B,∑ c∈B.erase b,
          qd X G m (fun _ => b)^2*qd X G m (fun _ => c)^2) := by
      simp only [𝒦,mul_assoc]
    rw [hs]
    ring
  rw [he,qm4,qbx,qbx,
    qaF] at hh
  simpa only [qaF] using hh
theorem qet {lam : ℝ} (hlam : 0≤lam) :
    Tendsto (fun X : ℕ => 𝒜 (2*X+2*qb lam X)/𝒜 X) atTop (𝓝 1) := by
  have hlog : Tendsto (fun X : ℕ => 𝒜 (X:ℝ)) atTop atTop :=
    𝒻.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun X : ℕ => (𝒜 (X:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog
  have hH : Tendsto (fun X : ℕ => (qb lam X:ℝ)/(X:ℝ)) atTop (𝓝 0) := by
    have hlogratio : Tendsto (fun X : ℕ => 𝒜 (X:ℝ)/(X:ℝ)) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    apply squeeze_zero' (Eventually.of_forall (fun X => div_nonneg (𝒵 _) (𝒵 _)))
    · filter_upwards [eventually_ge_atTop 2] with X hX
      exact div_le_div_of_nonneg_right (qcx hlam hX) (𝒵 X)
    · simpa only [mul_div_assoc,mul_zero] using hlogratio.const_mul lam
  have harg : Tendsto (fun X : ℕ => 2+2*(qb lam X:ℝ)/(X:ℝ)) atTop (𝓝 2) := by
    simpa only [mul_zero,add_zero,mul_div_assoc] using tendsto_const_nhds.add (hH.const_mul 2)
  have hh := ((Real.continuousAt_log (by norm_num : (2:ℝ)≠0)).tendsto.comp harg).mul hinv
  have hh' := (tendsto_const_nhds (x := (1:ℝ))).add hh
  simp only [mul_zero,add_zero] at hh'
  apply hh'.congr'
  filter_upwards [eventually_ge_atTop 2] with X hX
  have hXP : 0<(X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have hL := qw hX
  have hA : 0<2+2*(qb lam X:ℝ)/(X:ℝ) := by positivity
  have he : (2*(X:ℝ)+2*qb lam X)=(X:ℝ)*(2+2*(qb lam X:ℝ)/(X:ℝ)) := by
    field_simp
  simp only [𝓈]
  rw [he,ĥ hXP.ne' hA.ne',add_div,div_self hL.ne']
  rfl
theorem qfo {tau : ℝ} (htau : 0<tau) :
    ∃ f : (Fin 1 → ℝ) → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f⊆qe 1 tau ∧ (∀ v,0≤f v) ∧ (∫ v,f v)=1 := by
  have hopen : IsOpen (qe 1 tau) := by
    have he : qe 1 tau=(fun v : Fin 1 → ℝ => v 0) ⁻¹' Ioo 0 tau := by
      ext v
      simp [qe,qdx,Fin.forall_fin_one]
    rw [he]
    exact isOpen_Ioo.preimage (continuous_apply 0)
  have hmem : (fun _ : Fin 1 => tau/2)∈qe 1 tau := by
    simp only [qe,𝕈,qdx,Fin.sum_univ_one]
    constructor
    · intro i; positivity
    · linarith
  obtain ⟨f,hs,hc,hf,h01,h1⟩ := exists_contDiff_tsupport_subset (n:=(⊤:ℕ∞)) (hopen.mem_nhds hmem)
  have hn : ∀ v,0≤f v := fun v => (h01 (Ā v)).1
  let A := ∫ v,f v
  have hA : 0<A := integral_pos_of_integrable_nonneg_nonzero hf.continuous
    (hf.continuous.integrable_of_hasCompactSupport hc) hn (by rw [h1]; norm_num)
  let g := fun v => f v/A
  have hgc : HasCompactSupport g := hc.comp_left (g:=fun x : ℝ => x/A) (by simp)
  have hgs : tsupport g⊆qe 1 tau :=
    (tsupport_comp_subset (g:=fun x : ℝ => x/A) (by simp) f).trans hs
  refine ⟨g,hf.div_const A,hgc,hgs,fun v => div_nonneg (hn v) hA.le,?_⟩
  rw [show g=(fun v => f v/A) from rfl,integral_div]
  exact div_self hA.ne'
theorem qkn {tau : ℝ} (htau : 0<tau) :
    ∃ f : (Fin 1 → ℝ) → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f⊆qe 1 tau ∧
      qV (qa tau f) tau ∧
      ContDiff ℝ ∞ (qa tau f) ∧
      HasCompactSupport (qa tau f) ∧
      qa tau f 0=1 := by
  obtain ⟨f,hf,hc,hs,_hn,h1⟩ := qfo htau
  refine ⟨f,hf,hc,hs,qaV tau f hs,
    qak tau f hc hf,qac tau f hc,?_⟩
  rw [q6 tau f hs 0 (fun _ => le_rfl)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,h1]
  intro v hv
  by_contra hne
  apply hv
  intro i
  exact (hs (subset_tsupport f hne)).1 i |>.le
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
theorem qjr {s K : ℕ} {lam : ℝ} (hlam : 0<lam)
    (a : ℕ → Fin s → ℕ)
    (ha : ∀ᶠ X : ℕ in atTop, ∀ j,a X j≤K*qb lam X) (c : ℂ) :
    Tendsto (fun X : ℕ =>
      (∑ u∈qh (h:=qb lam X) (fun j => (a X j:ℤ)),
        (qay (𝒝.image (qt (fun j => (a X j:ℤ)) u)):ℂ)*c)/
        (𝒜 X:ℂ)^s) atTop (𝓝 ((lam:ℂ)^s*c)) := by
  classical
  let H := qb lam
  let az := fun X j => (a X j:ℤ)
  have hL : ∀ᶠ X : ℕ in atTop,0<𝒜 X := by
    filter_upwards [eventually_ge_atTop 2] with X hX
    exact qw hX
  have hHL := qc2 hlam.le
  have hmean : Tendsto (fun X => qaH (h:=H X) (az X)) atTop (𝓝 1) := by
    apply qdo s (K:=K+1) (by omega) H az (qbV hlam)
    filter_upwards [ha] with X hX
    exact qfd (a X) hX
  have hh := ((𝓺.continuousAt.tendsto.comp hHL).pow s).mul
    (𝓺.continuousAt.tendsto.comp hmean)
  have hh' := hh.mul_const c
  simp only [𝕚,mul_one] at hh'
  apply hh'.congr'
  filter_upwards [hL,(qbV hlam).eventually_ge_atTop 1] with X hLX hHX
  have hHC : ((H X:ℕ):ℂ)≠0 := by exact_mod_cast (show H X≠0 by dsimp [H]; omega)
  have hLC : (𝒜 X:ℂ)≠0 := by exact_mod_cast ne_of_gt hLX
  change (((H X:ℝ)/(𝒜 X):ℝ):ℂ)^s * (qaH (h:=H X) (az X):ℂ)*c = _
  simp only [←𝓜,←𝓇,qaH, 𝔁,𝓶,𝓀]
  dsimp only [az,H]
  dsimp only [H] at hHC
  rw [div_pow]
  field_simp [hHC]
theorem qmD {s h : ℕ} (a : Fin (s+1) → ℕ) (u : Fin (s+1) → Fin h)
    (hu : u∈qh (fun j => (a j:ℤ))) :
    (fun j : Fin s => u j.castSucc)∈qh (fun j : Fin s => (a j.castSucc:ℤ)) := by
  classical
  simp only [qh,𝒞,𝒥,true_and] at hu ⊢
  exact hu.comp (Fin.castSucc_injective s)
theorem qjY {n s h : ℕ} (p : Fin n → Fin s)
    (a : Fin (s+1) → ℕ) (u : Fin (s+1) → Fin h)
    (hu : u∈qh (fun j => (a j:ℤ))) (i : Fin n) :
    qA p (fun j => a j.castSucc) (fun j => u j.castSucc) i≠
      a (Fin.last s)+(u (Fin.last s):ℕ) := by
  intro he
  have hj : qt (fun j => (a j:ℤ)) u (p i).castSucc=
      qt (fun j => (a j:ℤ)) u (Fin.last s) := by
    dsimp only [qA] at he
    dsimp only [qt]
    exact_mod_cast he
  have hi := (𝒞.mp hu).2 hj
  exact Fin.castSucc_ne_last (p i) hi
theorem qhz {n s h : ℕ} (p : Fin n → Fin s)
    (hp : 𝓨 p) (a : Fin (s+1) → ℕ) (u : Fin (s+1) → Fin h) :
    insert ((a (Fin.last s)+(u (Fin.last s):ℕ):ℕ):ℤ)
      (𝒝.image fun i => (qA p (fun j => a j.castSucc)
        (fun j => u j.castSucc) i:ℤ))=
      𝒝.image (qt (fun j => (a j:ℤ)) u) := by
  classical
  rw [qf6 p hp]
  ext x
  simp only [𝕅,𝒯,𝒥,true_and]
  constructor
  · rintro (rfl | ⟨j,rfl⟩)
    · exact ⟨Fin.last s,by simp only [qt,𝓣]⟩
    · exact ⟨j.castSucc,rfl⟩
  · rintro ⟨j,rfl⟩
    cases j using Fin.lastCases with
    | last => left; simp only [qt,𝓣]
    | cast j => exact Or.inr ⟨j,rfl⟩
theorem qfe (hBV : qN) {n s K : ℕ}
    {lam : ℝ} (hlam : 0<lam) (p : Fin n → Fin s) (hp : 𝓨 p)
    (a : ℕ → Fin (s+1) → ℕ)
    (ha : ∀ᶠ X : ℕ in atTop, ∀ j,a X j≤K*qb lam X)
    (F : (Fin n → ℝ) → ℝ) (rho : ℝ)
    (hrho : 0≤rho) (hrhohalf : rho<1/2) (hbudget : qV F rho)
    (hF : HasCompactSupport (fun v : EuclideanSpace ℝ (Fin n) => (F v.ofLp:ℂ)))
    (hFs : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin n) => (F v.ofLp:ℂ)))
    (M : ℝ) (hM : 0≤M) (hbound : ∀ v, (∀ i,0≤v i) → |F v|≤M) :
    Tendsto (fun X : ℕ => ∑ u∈qh (h:=qb lam X) (fun j => (a X j:ℤ)),
      (qj X (fun m => qd X F m
        (qA p (fun j => a X j.castSucc) (fun j => u j.castSucc))*
        theta (m+(a X (Fin.last s)+(u (Fin.last s):ℕ)))):ℂ)/(𝒜 X:ℂ)) atTop
      (𝓝 ((lam:ℂ)^(s+1)*qE
        (qq (qf (Fin n))
          (fun v => (F v.ofLp:ℂ)) hF hFs) (qJ (fun i => ((p i).val:ℤ))))) := by
  classical
  let B := qJ (fun i => ((p i).val:ℤ))
  let c := qE (qq (qf (Fin n))
    (fun v => (F v.ofLp:ℂ)) hF hFs) B
  let H := qb lam
  let az := fun X j => (a X j:ℤ)
  let f := fun X (u : Fin (s+1) → Fin (H X)) =>
    (qj X (fun m => qd X F m
      (qA p (fun j => a X j.castSucc) (fun j => u j.castSucc))*
      theta (m+(a X (Fin.last s)+(u (Fin.last s):ℕ)))):ℂ)/(𝒜 X:ℂ)
  let g := fun X (u : Fin (s+1) → Fin (H X)) =>
    (qay (𝒝.image (qt (az X) u)):ℂ)*c
  have hD : (0:ℝ)<(K+1:ℕ)*lam := mul_pos (by positivity) hlam
  have hH : ∀ᶠ X : ℕ in atTop, (((K+1)*H X:ℕ):ℝ)≤((K+1:ℕ):ℝ)*lam*(𝒜 X)^(1:ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with X hX
    simpa only [𝔃,𝓩,mul_assoc] using
      mul_le_mul_of_nonneg_left (qcx hlam.le hX) (𝒵 (K+1))
  obtain ⟨E,hE,herr⟩ := qf0 hBV F rho hrho hrhohalf hbudget
    hF hFs M hM hbound B (qhc _) s 2 (by omega)
    (qdq p hp) (fun X => (K+1)*H X) hD hH
  have hL : ∀ᶠ X : ℕ in atTop,0<𝒜 X := by
    filter_upwards [eventually_ge_atTop 2] with X hX
    exact qw hX
  have herror : ∀ᶠ X in atTop, ∀ u∈qh (az X),
      ‖(𝒜 X:ℂ)^(s+1)*f X u-g X u‖≤E X := by
    filter_upwards [herr,ha,hL,qcF hlam.le (2*(K+1))]
      with X hX haX hLX hcut
    intro u hu
    have hb (j : Fin (s+1)) : a X j+(u j:ℕ)≤(K+1)*H X := by
      have hi := (u j).isLt
      have hh := haX j
      dsimp [H] at hi
      dsimp [H]
      rw [Į,one_mul]
      omega
    have hz := hX (qA p (fun j => a X j.castSucc) (fun j => u j.castSucc))
      (qfz p _ _ (qmD (a X) u hu))
      (a X (Fin.last s)+(u (Fin.last s):ℕ)) (hb (Fin.last s))
      (qjY p (a X) u hu) ((K+1)*H X)
      (fun i => hb (p i).castSucc) (hb (Fin.last s))
      (by simpa only [ħ] using hcut)
    rw [qhz p hp] at hz
    have hLC : (𝒜 X:ℂ)≠0 := by exact_mod_cast ne_of_gt hLX
    convert hz using 1
    dsimp [f,g,c,az]
    congr 1
    rw [pow_succ]
    field_simp
  have he := qed (s+1) H az (fun X => 𝒜 X) E lam f g
    hL (qc2 hlam.le) hE herror
  have hmain : Tendsto (fun X => (∑ u∈qh (az X),g X u)/(𝒜 X:ℂ)^(s+1))
      atTop (𝓝 ((lam:ℂ)^(s+1)*c)) := by
    simpa only [g,az,H,←𝓜] using qjr hlam a ha c
  have hh := he.add hmain
  simp only [sub_add_cancel,zero_add] at hh
  exact hh
noncomputable def qaC {ι : Type*} [Fintype ι] (r : Setoid ι) :
    ι → Fin (𝒣 (Quotient r)) :=
  fun i => 𝓴 (Quotient r) (Quotient.mk r i)
theorem qbK {ι : Type*} [Fintype ι] (r : Setoid ι) :
    𝓨 (qaC r) := by
  intro j
  obtain ⟨i,hi⟩ := Quotient.mk_surjective ((𝓴 (Quotient r)).symm j)
  refine ⟨i,?_⟩
  simp only [qaC,hi,Equiv.apply_symm_apply]
theorem qbk {n : ℕ} (r : Setoid (Fin n)) (h a : ℕ)
    (b : {b // b∈qY (α:=Fin h) r}) :
    qA (qaC r) (fun _ => a)
      (qa0 r h a b).val=(fun i => a+(b.val i:ℕ)) := by
  funext i
  simp only [qA,qaC,qkm,Equiv.symm_apply_apply]
  rfl
theorem qiW {n : ℕ} (r : Setoid (Fin n)) (h a X : ℕ)
    (F : (Fin n → ℝ) → ℝ) :
    (∑ b∈qY (α:=Fin h) r,
      (qj X (fun m => qd X F m (fun i => a+(b i:ℕ))):ℂ))=
    ∑ u∈qh (s:=𝒣 (Quotient r)) (h:=h) (fun _ => (a:ℤ)),
      (qj X (fun m => qd X F m (qA (qaC r) (fun _ => a) u)):ℂ) := by
  classical
  conv_lhs => rw [←𝒿]
  conv_rhs => rw [←𝒿]
  apply 𝓚 (qa0 r h a)
  intro b
  rw [qbk]
theorem qkZ {n K : ℕ} {lam : ℝ} (hlam : 0<lam)
    (r : Setoid (Fin (n+1))) (a : ℕ → ℕ)
    (ha : ∀ᶠ X : ℕ in atTop,a X≤K*qb lam X)
    (F : (Fin (n+1) → ℝ) → ℝ) (rho : ℝ)
    (hrho : 0≤rho) (hrho1 : rho<1) (hbudget : qV F rho)
    (hF : HasCompactSupport (fun v : EuclideanSpace ℝ (Fin (n+1)) => (F v.ofLp:ℂ)))
    (hFs : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin (n+1)) => (F v.ofLp:ℂ)))
    (M : ℝ) (hM : 0≤M) (hbound : ∀ v, (∀ i,0≤v i) → |F v|≤M) :
    Tendsto (fun X : ℕ => ∑ b∈qY (α:=Fin (qb lam X)) r,
      (qj X (fun m => qd X F m (fun i => a X+(b i:ℕ))):ℂ)) atTop
      (𝓝 ((lam:ℂ)^𝒣 (Quotient r)*qE
        (qq (qf (Fin (n+1)))
          (fun v => (F v.ofLp:ℂ)) hF hFs)
        (qJ (fun i => (qp r i:ℤ))))) := by
  have hh := qes hlam (qaC r) (qbK r)
    (fun X _ => a X) (ha.mono (fun _ h _ => h)) F rho hrho hrho1 hbudget hF hFs M hM hbound
  have he : (fun X : ℕ => ∑ b∈qY (α:=Fin (qb lam X)) r,
      (qj X (fun m => qd X F m (fun i => a X+(b i:ℕ))):ℂ))=
      (fun X : ℕ => ∑ u∈qh (h:=qb lam X) (fun _ => (a X:ℤ)),
        (qj X (fun m => qd X F m (qA (qaC r) (fun _ => a X) u)):ℂ)) := by
    funext X
    exact qiW r _ _ _ F
  rw [he]
  exact hh
theorem qgm {n K : ℕ} {lam : ℝ} (hlam : 0<lam)
    (a : ℕ → ℕ) (ha : ∀ᶠ X : ℕ in atTop,a X≤K*qb lam X)
    (F : (Fin (n+1) → ℝ) → ℝ) (rho : ℝ)
    (hrho : 0≤rho) (hrho1 : rho<1) (hbudget : qV F rho)
    (hF : HasCompactSupport (fun v : EuclideanSpace ℝ (Fin (n+1)) => (F v.ofLp:ℂ)))
    (hFs : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin (n+1)) => (F v.ofLp:ℂ)))
    (M : ℝ) (hM : 0≤M) (hbound : ∀ v, (∀ i,0≤v i) → |F v|≤M)
    (k : Setoid (Fin (n+1)) → ℂ) :
    Tendsto (fun X : ℕ => ∑ b : Fin (n+1) → Fin (qb lam X),
      k (Setoid.ker b)*(qj X (fun m => qd X F m (fun i => a X+(b i:ℕ))):ℂ)) atTop
      (𝓝 (∑ r : Setoid (Fin (n+1)),k r*((lam:ℂ)^𝒣 (Quotient r)*qE
        (qq (qf (Fin (n+1)))
          (fun v => (F v.ofLp:ℂ)) hF hFs)
        (qJ (fun i => (qp r i:ℤ)))))) := by
  classical
  have hh := tendsto_finsetSum 𝒝 (fun r _ =>
    (qkZ hlam r a ha F rho hrho hrho1 hbudget hF hFs M hM hbound).const_mul (k r))
  apply hh.congr'
  exact Eventually.of_forall (fun X => by
    dsimp only
    calc
      (∑ r : Setoid (Fin (n+1)), k r*∑ b∈qY (α:=Fin (qb lam X)) r,
        (qj X (fun m => qd X F m (fun i => a X+(b i:ℕ))):ℂ)) =
        ∑ r : Setoid (Fin (n+1)), ∑ b∈qY (α:=Fin (qb lam X)) r,
          k (Setoid.ker b)*(qj X (fun m => qd X F m (fun i => a X+(b i:ℕ))):ℂ) := by
        apply 𝒡 rfl
        intro r _
        rw [𝒦]
        apply 𝒡 rfl
        intro b hb
        rw [(qcv r b).mp hb]
      _ = _ := qhh _
    apply 𝒡 (by ext b; simp)
    intro b _
    rfl)
def qo {n : ℕ} (e : Equiv.Perm (Fin n)) : Fin (n+n) → Fin n := Fin.append id e
theorem qff {n : ℕ} (e : Equiv.Perm (Fin n)) (r : Fin n) {K : Type*} [AddCommMonoid K]
    (w : Fin (n+n) → K) :
    (∑ i∈𝒝.filter (fun i => qo e i=r), w i)=w (r.castAdd n)+w ((e.symm r).natAdd n) := by
  classical
  rw [𝒹,Fin.sum_univ_add]
  simp [qo,←Equiv.eq_symm_apply]
@[simp] theorem qeJ {n : ℕ} (e : Equiv.Perm (Fin n)) (r : Fin n) :
    (𝒝.filter fun i => qo e i=r).card=2 := by
  simpa using qff e r (fun _ => (1:ℕ))
theorem qdF {n : ℕ} (e : Equiv.Perm (Fin n)) (r : Fin n) :
    @Finset.filter (Fin (n+n)) (fun i => qo e i=r)
      (fun _ => Classical.propDecidable _) 𝒝 =
      𝒝.filter (fun i => qo e i=r) := by
  ext i
  simp only [𝒞,𝒥,true_and]
theorem qlh {n : ℕ} (e : Equiv.Perm (Fin n)) (w : Fin (n+n) → ℂ) :
    qaj (qx (qo e) 𝒝) w =
      (∏ i,w i)*(∏ i : Fin n,(w (i.castAdd n)+w ((e.symm i).natAdd n))⁻¹) := by
  rw [qeH (qo e) 𝒝 (fun i => 𝒥 _) (by
    intro r _
    rw [qdF,qeJ])]
  simp only [qdF,qeJ,Finset.filter_true,
    qff]
noncomputable def qb9 {n : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin n) : EuclideanSpace ℝ (Fin (n+n)) :=
  EuclideanSpace.single (i.castAdd n) 1+EuclideanSpace.single ((e.symm i).natAdd n) 1
theorem qgB {n : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin n) (u : EuclideanSpace ℝ (Fin (n+n))) :
    qv (qf (Fin (n+n))) (qb9 e i) u =
      qz (u (i.castAdd n))+qz (u ((e.symm i).natAdd n)) := by
  unfold qb9
  simp only [qv,map_add,inner_add_right,Ň,
    qcN]
  simp [qz,EuclideanSpace.inner_single_right]
  ring
theorem qlH {n : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin n) :
    0<qf (Fin (n+n)) (qb9 e i) := by
  have h := congrArg ģ (qgB e i 0)
  simp only [qhM,ą,qlO] at h
  rw [h]
  norm_num
theorem qdG {n : ℕ} (e : Equiv.Perm (Fin n)) (y : Fin n → ℝ) :
    (qaQ (qb9 e) y).ofLp=Fin.append y (y ∘ e) := by
  classical
  ext i
  cases i using Fin.addCases with
  | left i => simp [qaQ,qb9,WithLp.ofLp_sum,𝔦,
      smul_eq_mul,Pi.single_apply,𝒺,qf4]
  | right i =>
    have he (x : Fin n) : i=e.symm x ↔ x=e i := by
      constructor
      · intro h; rw [h]; simp
      · intro h; rw [h]; simp
    simp [qaQ,qb9,WithLp.ofLp_sum,𝔦,
      smul_eq_mul,Pi.single_apply,𝒺,qkV,he]
theorem qfA {n : ℕ} (e : Equiv.Perm (Fin n))
    (F : EuclideanSpace ℝ (Fin (n+n)) → ℂ) (hF : HasCompactSupport F) (hFs : ContDiff ℝ ∞ F) :
    qE (qq (qf (Fin (n+n))) F hF hFs)
      (qx (qo e) 𝒝) =
      ∫ y, qI (q3 (Fin (n+n))) F (qaQ (qb9 e) y)
        ∂qD (Fin n) := by
  rw [←qdc (qf (Fin (n+n)))
    (q3 (Fin (n+n))) F hF hFs (qb9 e) (qlH e)]
  unfold qE
  apply integral_congr_ae
  filter_upwards [] with u
  rw [qW,qlh,qbT]
  simp only [qgB,mul_assoc]
theorem qf8 {n : ℕ} (e : Equiv.Perm (Fin n)) {tau : ℝ}
    (f : (Fin n → ℝ) → ℝ) (hf : HasCompactSupport f) (hfs : ContDiff ℝ ∞ f)
    (hsupp : tsupport f ⊆ qe n tau) (hsym : qat f)
    (hF : HasCompactSupport (fun v : EuclideanSpace ℝ (Fin (n+n)) =>
      (qa (tau+tau) (qi f f) v.ofLp:ℂ)))
    (hFs : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin (n+n)) =>
      (qa (tau+tau) (qi f f) v.ofLp:ℂ))) :
    qE (qq (qf (Fin (n+n)))
      (fun v => (qa (tau+tau) (qi f f) v.ofLp:ℂ)) hF hFs)
      (qx (qo e) 𝒝) = (q7 f:ℂ) := by
  rw [qfA]
  have he : (∫ y, qI (q3 (Fin (n+n)))
      (fun v : EuclideanSpace ℝ (Fin (n+n)) =>
        (qa (tau+tau) (qi f f) v.ofLp:ℂ)) (qaQ (qb9 e) y)
      ∂qD (Fin n)) =
      ∫ y, (f y^2:ℂ) ∂qD (Fin n) := by
    apply integral_congr_ae
    rw [qaO]
    filter_upwards [ae_restrict_mem (MeasurableSet.pi 𝕧 (fun _ _ => measurableSet_Ioi))] with y hy
    rw [qcl (tau+tau) (qi f f)
      (qn f f hf hf) (qs f f hfs hfs)
      (qU f f hsupp hsupp)]
    · rw [qdG,qa6,hsym,pow_two]
      simp only [𝒾]
    · intro i
      rw [qdG]
      cases i using Fin.addCases with
      | left i => simpa using (hy i (𝔐 i)).le
      | right i => simpa using (hy (e i) (𝔐 (e i))).le
  rw [he]
  simp_rw [←𝓶]
  rw [integral_complex_ofReal,qaO]
  congr 1
  unfold q7
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hfz : f y=0 := by
    by_contra hne
    exact hy (fun i _ => (hsupp (subset_tsupport f hne)).1 i)
  simp [hfz]
def qmi {ι α : Type*} (e : Equiv.Perm ι) : (ι → α) ≃ (ι → α) where
  toFun f := f ∘ e
  invFun f := f ∘ e.symm
  left_inv f := by funext i; simp
  right_inv f := by funext i; simp
theorem qc3 {n : ℕ} {α : Type*}
    (a b : Fin n → α) (hb : 𝒢                  b)
    (hab : 𝒱 a=𝒱 b) : ∃ e : Equiv.Perm (Fin n), b=a ∘ e := by
  classical
  have hs : ∀ i,∃ j,a j=b i := by
    intro i
    have : b i ∈ 𝒱 a := hab.symm ▸ Ā i
    exact this
  choose e he using hs
  have hei : 𝒢 e := by
    intro i j hij
    apply hb
    rw [←he i,←he j,hij]
  exact ⟨Equiv.ofBijective e ⟨hei,Finite.surjective_of_injective hei⟩,by funext i; exact (he i).symm⟩
noncomputable def qu {n : ℕ} (X h a : ℕ)
    (F : (Fin n → ℝ) → ℝ) (k : Setoid (Fin n) → ℝ) (m : ℕ) : ℝ :=
  ∑ b : Fin n → Fin h, k (Setoid.ker b)*qd X F m (fun i => a+(b i:ℕ))
noncomputable def ql {n p : ℕ}
    (k : Setoid (Fin n) → ℝ) (l : Setoid (Fin p) → ℝ) : Setoid (Fin (n+p)) → ℝ :=
  fun r => k (Setoid.comap (Fin.castAdd p) r)*l (Setoid.comap (Fin.natAdd n) r)
@[simp] theorem qhi {n p : ℕ} {α : Type*}
    (b : Fin n → α) (c : Fin p → α) :
    Setoid.comap (Fin.castAdd p) (Setoid.ker (Fin.append b c))=Setoid.ker b := by
  apply Setoid.ext
  intro i j
  change Fin.append b c (i.castAdd p)=Fin.append b c (j.castAdd p) ↔ b i=b j
  simp only [Fin.append_left]
@[simp] theorem qgn {n p : ℕ} {α : Type*}
    (b : Fin n → α) (c : Fin p → α) :
    Setoid.comap (Fin.natAdd n) (Setoid.ker (Fin.append b c))=Setoid.ker c := by
  apply Setoid.ext
  intro i j
  change Fin.append b c (i.natAdd n)=Fin.append b c (j.natAdd n) ↔ c i=c j
  simp only [Fin.append_right]
theorem qfN {n p : ℕ} (X h a m : ℕ)
    (F : (Fin n → ℝ) → ℝ) (G : (Fin p → ℝ) → ℝ)
    (k : Setoid (Fin n) → ℝ) (l : Setoid (Fin p) → ℝ) :
    qu X h a F k m * qu X h a G l m =
    qu X h a (qi F G) (ql k l) m := by
  classical
  unfold qu
  rw [𝔂,←𝔏]
  apply 𝔌 (Fin.appendEquiv n p)
  · intro bc; simp
  intro bc _
  rw [show (Fin.appendEquiv n p) bc=Fin.append bc.1 bc.2 from rfl]
  simp only [ql,qhi,qgn]
  have he : (fun i => a+((Fin.append bc.1 bc.2 i :Fin h):ℕ))=
      Fin.append (fun i => a+(bc.1 i:ℕ)) (fun i => a+(bc.2 i:ℕ)) := by
    funext i
    cases i using Fin.addCases <;> simp
  rw [he,qfL]
  ring
theorem qli (X h a : ℕ) {n : ℕ}
    (F : (Fin n → ℝ) → ℝ) (k : Setoid (Fin n) → ℝ) :
    qj X (qu X h a F k)=
    ∑ b : Fin n → Fin h, k (Setoid.ker b)*qj X (fun m => qd X F m (fun i => a+(b i:ℕ))) := by
  unfold qu
  rw [qaF]
  simp only [qbx]
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
theorem qiz {n K : ℕ} {lam : ℝ} (hlam : 0<lam)
    (a : ℕ → ℕ) (ha : ∀ᶠ X : ℕ in atTop,a X≤K*qb lam X)
    (F : (Fin (n+1) → ℝ) → ℝ) (rho : ℝ)
    (hrho : 0≤rho) (hrho1 : rho<1) (hbudget : qV F rho)
    (hF : HasCompactSupport (fun v : EuclideanSpace ℝ (Fin (n+1)) => (F v.ofLp:ℂ)))
    (hFs : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin (n+1)) => (F v.ofLp:ℂ)))
    (M : ℝ) (hM : 0≤M) (hbound : ∀ v, (∀ i,0≤v i) → |F v|≤M)
    (k : Setoid (Fin (n+1)) → ℝ) :
    Tendsto (fun X : ℕ => (qj X (qu X (qb lam X) (a X) F k):ℂ)) atTop
      (𝓝 (∑ r : Setoid (Fin (n+1)),(k r:ℂ)*((lam:ℂ)^𝒣 (Quotient r)*qE
        (qq (qf (Fin (n+1)))
          (fun v => (F v.ofLp:ℂ)) hF hFs)
        (qJ (fun i => (qp r i:ℤ)))))) := by
  simpa only [qli,𝓇,𝒾] using
    qgm hlam a ha F rho hrho hrho1 hbudget hF hFs M hM hbound
      (fun r => (k r:ℂ))
theorem qmW {X : ℕ} (hX : X≠0) (c : ℝ) : qj X (fun _ => c)=c := by
  unfold qj
  simp only [𝓂,ī,nsmul_eq_mul]
  rw [show 2*X-X=X by omega]
  simp [hX]
@[simp] theorem qmj (X h a m : ℕ)
    (F : (Fin 0 → ℝ) → ℝ) (k : Setoid (Fin 0) → ℝ) :
    qu X h a F k m=k ⊥*F 0 := by
  unfold qu
  simp only [qhN]
  have he (b : Fin 0 → Fin h) : Setoid.ker b=⊥ := by
    apply Setoid.ext
    intro i
    exact Fin.elim0 i
  simp only [he,𝓂,𝓁,𝕬,𝓅,pow_zero,one_nsmul]
theorem qgL {n K : ℕ} {lam : ℝ} (hlam : 0<lam)
    (a : ℕ → ℕ) (ha : ∀ᶠ X : ℕ in atTop,a X≤K*qb lam X)
    (F : (Fin n → ℝ) → ℝ) (rho : ℝ)
    (hrho : 0≤rho) (hrho1 : rho<1) (hbudget : qV F rho)
    (hF : HasCompactSupport F) (hFs : ContDiff ℝ ∞ F)
    (k : Setoid (Fin n) → ℝ) :
    ∃ c : ℝ,Tendsto (fun X : ℕ => qj X (qu X (qb lam X) (a X) F k))
      atTop (𝓝 c) := by
  cases n with
  | zero =>
    refine ⟨k ⊥*F 0,?_⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with X hX
    have he : qu X (qb lam X) (a X) F k=(fun _ => k ⊥*F 0) :=
      funext (fun m => qmj X _ _ m F k)
    rw [he,qmW (by omega : X≠0)]
  | succ n =>
    have hc : HasCompactSupport (fun v : EuclideanSpace ℝ (Fin (n+1)) => (F v.ofLp:ℂ)) :=
      (hF.comp_isClosedEmbedding (EuclideanSpace.equiv (Fin (n+1)) ℝ).toHomeomorph.isClosedEmbedding).comp_left
        𝒸
    have hs : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin (n+1)) => (F v.ofLp:ℂ)) :=
      𝔆.contDiff.comp (hFs.comp (EuclideanSpace.equiv (Fin (n+1)) ℝ).contDiff)
    obtain ⟨M,hM⟩ := hFs.continuous.bounded_above_of_compact_support hF
    have hM0 : 0≤M := (norm_nonneg (F 0)).trans (hM 0)
    have hh := qiz hlam a ha F rho hrho hrho1 hbudget hc hs M hM0
      (fun v _ => by simpa only [𝒬] using hM v) k
    exact ⟨_,𝓫.continuousAt.tendsto.comp hh⟩
theorem qV.tensor {n p : ℕ} {F : (Fin n → ℝ) → ℝ} {G : (Fin p → ℝ) → ℝ}
    {a b : ℝ} (hF : qV F a) (hG : qV G b) :
    qV (qi F G) (a+b) := by
  intro v hv hsum
  unfold qi
  rw [Fin.sum_univ_add] at hsum
  by_cases hf : a<∑ i : Fin n,v (i.castAdd p)
  · rw [hF _ (fun i => hv (i.castAdd p)) hf,zero_mul]
  · rw [hG _ (fun i => hv (i.natAdd n)) (by linarith),mul_zero]
theorem qhj {n K : ℕ} {lam : ℝ} (hlam : 0<lam)
    (a : ℕ → ℕ) (ha : ∀ᶠ X : ℕ in atTop,a X≤K*qb lam X)
    (F : (Fin n → ℝ) → ℝ) (rho : ℝ)
    (hrho : 0≤rho) (hrho4 : 4*rho<1) (hbudget : qV F rho)
    (hF : HasCompactSupport F) (hFs : ContDiff ℝ ∞ F)
    (k : Setoid (Fin n) → ℝ) :
    ∃ c : ℝ,Tendsto (fun X : ℕ => qj X
      (fun m => qu X (qb lam X) (a X) F k m^4)) atTop (𝓝 c) := by
  let F2 := qi F F
  let k2 := ql k k
  have hc2 := qn F F hF hF
  have hs2 := qs F F hFs hFs
  obtain ⟨c,hc⟩ := qgL hlam a ha (qi F2 F2)
    ((rho+rho)+(rho+rho)) (by positivity) (by linarith)
    ((hbudget.tensor hbudget).tensor (hbudget.tensor hbudget))
    (qn F2 F2 hc2 hc2) (qs F2 F2 hs2 hs2)
    (ql k2 k2)
  refine ⟨c,?_⟩
  convert hc using 1
  ext X
  congr 1
  funext m
  rw [←qfN,←qfN]
  ring
theorem ql3 {α : Type*} (S : Finset α) (f : α → ℝ) :
    (∑ i∈S,f i)^4≤(S.card:ℝ)^3*∑ i∈S,f i^4 := by
  have h1 := sq_sum_le_card_mul_sum_sq (s:=S) (f:=f)
  have h2 := sq_sum_le_card_mul_sum_sq (s:=S) (f:=fun i => f i^2)
  have h3 := mul_self_le_mul_self (sq_nonneg (∑ i∈S,f i)) h1
  have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (S.card:ℝ))
  simp only [←pow_mul] at h3 h4
  nlinarith only [h3,h4]
noncomputable def qc (n : ℕ) (r : Setoid (Fin n)) : ℝ :=
  if r=⊥ then (n.factorial:ℝ)⁻¹ else 0
noncomputable def qb0 (tau lam : ℝ) (k : ℕ)
    (f : (j : ℕ) → (Fin j → ℝ) → ℝ) (X m : ℕ) : ℝ :=
  ∑ j : Fin (k+1), qu X (qb lam X) (qb lam X+1)
    (qa tau (f j)) (qc j) m
theorem qcA {lam : ℝ} (hlam : 0<lam) :
    ∀ᶠ X : ℕ in atTop,qb lam X+1≤2*qb lam X := by
  filter_upwards [(qbV hlam).eventually_ge_atTop 1] with X hX
  omega
theorem qko {α : Type*} [Fintype α]
    (f : α → ℕ → ℕ → ℝ)
    (h : ∀ j,∃ c : ℝ,Tendsto (fun X => qj X (fun m => f j X m^4)) atTop (𝓝 c)) :
    ∃ M : ℝ,0<M ∧ ∀ᶠ X : ℕ in atTop,
      qj X (fun m => (∑ j,f j X m)^4)≤M := by
  classical
  choose c hc using h
  let C := (𝒣 α:ℝ)^3*∑ j,c j
  have ht : Tendsto (fun X => (𝒣 α:ℝ)^3*∑ j,qj X (fun m => f j X m^4))
      atTop (𝓝 C) := (tendsto_finsetSum 𝒝 (fun j _ => hc j)).const_mul _
  refine ⟨|C|+1,by positivity,?_⟩
  filter_upwards [(tendsto_order.mp ht).2 (|C|+1) (by linarith [le_abs_self C])] with X hX
  apply le_trans ?_ hX.le
  calc
    _ ≤ qj X (fun m => (𝒣 α:ℝ)^3*∑ j,f j X m^4) :=
      qmh _ _ (fun m _ => by
        simpa only [𝓁] using
          (ql3 𝒝 (fun j => f j X m)))
    _ = _ := by rw [qbx,qaF]
theorem qiX {tau lam : ℝ} {k : ℕ}
    (f : (j : ℕ) → (Fin j → ℝ) → ℝ) (hf : qL tau k f)
    (htau : 0≤tau) (htau4 : 4*tau<1) (hlam : 0<lam) :
    ∃ M : ℝ,0<M ∧ ∀ᶠ X : ℕ in atTop,
      qj X (fun m => qb0 tau lam k f X m^4)≤M := by
  apply qko
  intro j
  have hfj := hf.2.1 j (by omega : (j:ℕ)≤k)
  exact qhj hlam (fun X => qb lam X+1)
    (qcA hlam) (qa tau (f j)) tau htau htau4
    (qaV tau (f j) hfj.2.2.1)
    (qac tau (f j) hfj.2.1)
    (qak tau (f j) hfj.2.1 hfj.1) (qc j)
noncomputable def qF {n : ℕ} (e : Equiv.Perm (Fin n)) : Setoid (Fin (n+n)) :=
  Setoid.ker (qo e)
@[simp] theorem qhO {n : ℕ} (e : Equiv.Perm (Fin n)) :
    Setoid.comap (Fin.castAdd n) (qF e)=⊥ := by
  apply Setoid.ext
  intro i j
  change qo e (i.castAdd n)=qo e (j.castAdd n) ↔ i=j
  simp [qo]
@[simp] theorem qhk {n : ℕ} (e : Equiv.Perm (Fin n)) :
    Setoid.comap (Fin.natAdd n) (qF e)=⊥ := by
  apply Setoid.ext
  intro i j
  change qo e (i.natAdd n)=qo e (j.natAdd n) ↔ i=j
  simp [qo]
theorem qjZ {n : ℕ} : 𝒢 (@qF n) := by
  intro e f hef
  apply Equiv.ext
  intro i
  have he : (qF e) ((e i).castAdd n) (i.natAdd n) := by
    change qo e ((e i).castAdd n)=qo e (i.natAdd n)
    simp [qo]
  rw [hef] at he
  change qo f ((e i).castAdd n)=qo f (i.natAdd n) at he
  simpa [qo] using he
theorem qd0 {n : ℕ} (e : Equiv.Perm (Fin n)) :
    𝒣 (Quotient (qF e))=n := by
  have hs : 𝓨 (qo e) := by
    intro j
    exact ⟨j.castAdd n,by simp [qo]⟩
  have eqv : Quotient (qF e) ≃ Fin n :=
    Setoid.quotientKerEquivOfSurjective (qo e) hs
  exact (𝖓 eqv).trans (𝓅 n)
theorem qfg {α β : Type*} (f : α → β) :
    Setoid.ker f=⊥ ↔ 𝒢 f := by
  constructor
  · intro h x y hxy
    change (Setoid.ker f) x y at hxy
    rw [h] at hxy
    exact hxy
  · intro h
    apply Setoid.ext
    intro x y
    exact h.eq_iff
theorem qbb {m n : ℕ} (r : Setoid (Fin (m+n)))
    (h : Setoid.comap (Fin.castAdd n) r=⊥) :
    𝒢 (fun i : Fin m => qp r (i.castAdd n)) := by
  apply (qfg _).mp
  have he : Setoid.ker (fun i : Fin m => qp r (i.castAdd n))=
      Setoid.comap (Fin.castAdd n) (Setoid.ker (qp r)) := rfl
  rw [he,qcG,h]
theorem qa7 {m n : ℕ} (r : Setoid (Fin (m+n)))
    (h : Setoid.comap (Fin.natAdd m) r=⊥) :
    𝒢 (fun i : Fin n => qp r (i.natAdd m)) := by
  apply (qfg _).mp
  have he : Setoid.ker (fun i : Fin n => qp r (i.natAdd m))=
      Setoid.comap (Fin.natAdd m) (Setoid.ker (qp r)) := rfl
  rw [he,qcG,h]
theorem qgC {m n : ℕ} {α : Type*} (a : Fin m → α) (b : Fin n → α)
    (ha : 𝒢 a) (hb : 𝒢 b) (hab : 𝒱 a=𝒱 b) : m=n := by
  have e : Fin m ≃ Fin n := (Equiv.ofInjective a ha).trans
    ((Equiv.setCongr hab).trans (Equiv.ofInjective b hb).symm)
  simpa using 𝖓 e
theorem qhP {n : ℕ} (r : Setoid (Fin (n+n)))
    (hleft : Setoid.comap (Fin.castAdd n) r=⊥)
    (hright : Setoid.comap (Fin.natAdd n) r=⊥)
    (hrange : 𝒱 (fun i : Fin n => qp r (i.castAdd n))= 𝒱 (fun i : Fin n => qp r (i.natAdd n))) :
    ∃ e : Equiv.Perm (Fin n),r=qF e := by
  let a := fun i : Fin n => qp r (i.castAdd n)
  let b := fun i : Fin n => qp r (i.natAdd n)
  have ha : 𝒢 a := qbb r hleft
  have hb : 𝒢 b := qa7 r hright
  obtain ⟨e,he⟩ := qc3 a b hb hrange
  refine ⟨e,?_⟩
  rw [←qcG r]
  have hf : qp r=a ∘ qo e := by
    funext i
    cases i using Fin.addCases with
    | left i => simp [a,qo]
    | right i => simpa [b,qo] using congrFun he i
  rw [hf,qix _ _ ha]
  rfl
theorem qlj {n : ℕ} (e : Equiv.Perm (Fin n)) :
    qbj (qF e)=qx (qo e) 𝒝 := by
  classical
  have hi : 𝒝.image (qo e)=𝒝 := by
    ext j
    simp only [𝒯,𝒥,true_and,iff_true]
    exact ⟨j.castAdd n,by simp [qo]⟩
  rw [←hi]
  unfold qbj qJ
  ext S
  simp only [qH]
  have he (i j : Fin (n+n)) :
      (qp (qF e) i:ℤ)=(qp (qF e) j:ℤ) ↔
        qo e i=qo e j := by
    change (Setoid.ker (fun x => (qp (qF e) x:ℤ))) i j ↔
      (qF e) i j
    rw [qkX]
  simp_rw [he]
theorem qhl {n : ℕ} (c : ℂ) (A : Setoid (Fin (n+n)) → ℂ)
    (hzero : ∀ r,r∉𝒱 (@qF n) → A r=0)
    (hvalue : ∀ e : Equiv.Perm (Fin n),A (qF e)=c) :
    (∑ r,A r)=(n.factorial:ℂ)*c := by
  classical
  calc
    _ = ∑ r∈𝒝.image (@qF n),A r := by
      symm
      apply 𝔉 (𝔷 _)
      intro r _ hr
      apply hzero r
      rintro ⟨e,rfl⟩
      exact hr (𝔙 _ (𝒥 e))
    _ = ∑ e : Equiv.Perm (Fin n),A (qF e) := 𝕉 (fun _ _ _ _ h => qjZ h)
    _ = _ := by simp [hvalue,𝕞]
theorem qaw {n : ℕ} (F : (Fin n → ℝ) → ℝ) (hF : HasCompactSupport F) :
    HasCompactSupport (fun v : EuclideanSpace ℝ (Fin n) => (F v.ofLp:ℂ)) :=
  (hF.comp_isClosedEmbedding (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isClosedEmbedding).comp_left
    𝒸
theorem qaE {n : ℕ} (F : (Fin n → ℝ) → ℝ) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin n) => (F v.ofLp:ℂ)) :=
  𝔆.contDiff.comp (hF.comp (EuclideanSpace.equiv (Fin n) ℝ).contDiff)
noncomputable def qP {n : ℕ} (tau : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf : HasCompactSupport f) (hs : ContDiff ℝ ∞ f) (r : Setoid (Fin n)) : ℂ :=
  qE (qq (qf (Fin n))
    (fun v => (qa tau f v.ofLp:ℂ))
    (qaw _ (qac tau f hf))
    (qaE _ (qak tau f hf hs))) (qbj r)
theorem qeK {m n : ℕ} {tau : ℝ}
    (f : (Fin m → ℝ) → ℝ) (g : (Fin n → ℝ) → ℝ)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hfs : ContDiff ℝ ∞ f) (hgs : ContDiff ℝ ∞ g)
    (hsf : tsupport f⊆qe m tau) (hsg : tsupport g⊆qe n tau)
    (r : Setoid (Fin (m+n)))
    (hl : Setoid.comap (Fin.castAdd n) r=⊥) (hr : Setoid.comap (Fin.natAdd m) r=⊥)
    (hne : 𝒱 (fun i : Fin m => qp r (i.castAdd n))≠
      𝒱 (fun i : Fin n => qp r (i.natAdd m))) :
    qP (tau+tau) (qi f g)
      (qn f g hf hg) (qs f g hfs hgs) r=0 := by
  let a := fun i : Fin m => qp r (i.castAdd n)
  let b := fun i : Fin n => qp r (i.natAdd m)
  have ha := qbb r hl
  have hb := qa7 r hr
  have he : Fin.append a b=qp r := by
    funext i
    cases i using Fin.addCases <;> simp [a,b]
  have hfamily : qbj r=
      qx (Fin.append a b) (𝒝.image (Fin.append a b)) := by
    unfold qbj qJ
    ext S
    simp only [qH,he,ĝ]
  unfold qP
  rw [hfamily]
  convert qch f g hf hg hfs hgs hsf hsg a b ha hb hne
    (qaw _ (qac _ _ (qn f g hf hg)))
    (qaE _ (qak _ _
      (qn f g hf hg) (qs f g hfs hgs))) using 1
  congr 2
  ext x
  simp
theorem qkp {n : ℕ} {tau : ℝ}
    (f : (Fin n → ℝ) → ℝ) (hf : HasCompactSupport f) (hfs : ContDiff ℝ ∞ f)
    (hsf : tsupport f⊆qe n tau) (hsym : qat f)
    (e : Equiv.Perm (Fin n)) :
    qP (tau+tau) (qi f f)
      (qn f f hf hf) (qs f f hfs hfs) (qF e)=
      (q7 f:ℂ) := by
  unfold qP
  rw [qlj]
  exact qf8 e f hf hfs hsf hsym _ _
theorem qdM {n : ℕ} {tau : ℝ} (lam : ℝ)
    (f : (Fin n → ℝ) → ℝ) (hf : HasCompactSupport f) (hfs : ContDiff ℝ ∞ f)
    (hsf : tsupport f⊆qe n tau) (hsym : qat f) :
    (∑ r : Setoid (Fin (n+n)),
      (ql (qc n) (qc n) r:ℂ)*
        ((lam:ℂ)^𝒣 (Quotient r)*qP (tau+tau) (qi f f)
          (qn f f hf hf) (qs f f hfs hfs) r))=
      (qcI lam n*q7 f:ℂ) := by
  classical
  let A := fun r : Setoid (Fin (n+n)) =>
      (ql (qc n) (qc n) r:ℂ)*
        ((lam:ℂ)^𝒣 (Quotient r)*qP (tau+tau) (qi f f)
          (qn f f hf hf) (qs f f hfs hfs) r)
  have hz : ∀ r,r∉𝒱 (@qF n) → A r=0 := by
    intro r hr
    by_cases hl : Setoid.comap (Fin.castAdd n) r=⊥
    · by_cases hr' : Setoid.comap (Fin.natAdd n) r=⊥
      · have hne : 𝒱 (fun i : Fin n => qp r (i.castAdd n))≠
            𝒱 (fun i : Fin n => qp r (i.natAdd n)) := by
          intro he
          obtain ⟨e,rfl⟩ := qhP r hl hr' he
          exact hr ⟨e,rfl⟩
        simp only [A,qeK f f hf hf hfs hfs hsf hsf r hl hr' hne,mul_zero]
      · simp only [A,ql,qc,if_neg hr',mul_zero,𝒸,zero_mul]
    · simp only [A,ql,qc,if_neg hl,zero_mul,𝒸]
  have hv : ∀ e : Equiv.Perm (Fin n), A (qF e)=
      ((n.factorial:ℂ)⁻¹)^2*((lam:ℂ)^n*(q7 f:ℂ)) := by
    intro e
    simp only [A,ql,qhO,qhk,qc,
      ↓reduceIte,𝒾,𝔖,𝓀,
      qd0,qkp f hf hfs hsf hsym e,pow_two]
  have hh := qhl _ A hz hv
  change (∑ r,A r)=_
  rw [hh]
  have hn : (n.factorial:ℂ)≠0 := by exact_mod_cast n.factorial_ne_zero
  simp only [qcI,𝔁,𝓶,𝓀]
  field_simp
theorem qd1 {m n : ℕ} (hmn : m≠n) {tau : ℝ} (lam : ℝ)
    (f : (Fin m → ℝ) → ℝ) (g : (Fin n → ℝ) → ℝ)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hfs : ContDiff ℝ ∞ f) (hgs : ContDiff ℝ ∞ g)
    (hsf : tsupport f⊆qe m tau) (hsg : tsupport g⊆qe n tau) :
    (∑ r : Setoid (Fin (m+n)),
      (ql (qc m) (qc n) r:ℂ)*
        ((lam:ℂ)^𝒣 (Quotient r)*qP (tau+tau) (qi f g)
          (qn f g hf hg) (qs f g hfs hgs) r))=0 := by
  apply 𝔗
  intro r _
  by_cases hl : Setoid.comap (Fin.castAdd n) r=⊥
  · by_cases hr : Setoid.comap (Fin.natAdd m) r=⊥
    · have hne : 𝒱 (fun i : Fin m => qp r (i.castAdd n))≠
          𝒱 (fun i : Fin n => qp r (i.natAdd m)) := by
        intro he
        exact hmn (qgC _ _ (qbb r hl)
          (qa7 r hr) he)
      rw [qeK f g hf hg hfs hgs hsf hsg r hl hr hne,mul_zero,mul_zero]
    · simp only [ql,qc,if_neg hr,mul_zero,𝒸,zero_mul]
  · simp only [ql,qc,if_neg hl,zero_mul,𝒸]
theorem qiA {n X : ℕ} (hX : 2≤X) (h a m : ℕ)
    (F G : (Fin n → ℝ) → ℝ) (k : Setoid (Fin n) → ℝ)
    (hFG : ∀ v,(∀ i,0≤v i) → F v=G v) :
    qu X h a F k m=qu X h a G k m := by
  apply 𝒡 rfl
  intro b _
  rw [qce hX m _ F G hFG]
theorem qh3 {n p X : ℕ} (hX : 2≤X) (h a m : ℕ) {tau : ℝ}
    (f : (Fin n → ℝ) → ℝ) (g : (Fin p → ℝ) → ℝ)
    (hf : tsupport f⊆qe n tau) (hg : tsupport g⊆qe p tau)
    (k : Setoid (Fin n) → ℝ) (l : Setoid (Fin p) → ℝ) :
    qu X h a (qa tau f) k m*
      qu X h a (qa tau g) l m=
    qu X h a (qa (tau+tau) (qi f g)) (ql k l) m := by
  rw [qfN]
  apply qiA hX
  intro v hv
  let v1 := fun i : Fin n => v (i.castAdd p)
  let v2 := fun i : Fin p => v (i.natAdd n)
  have he : v=Fin.append v1 v2 := by
    funext i
    cases i using Fin.addCases <;> simp [v1,v2]
  rw [he,qa6]
  exact (qdf f g hf hg v1 v2 (fun i => hv _) (fun i => hv _)).symm
@[simp] theorem qmX {tau : ℝ} (f : (Fin 0 → ℝ) → ℝ)
    (hsf : tsupport f⊆qe 0 tau) (v : Fin 0 → ℝ) :
    qa tau f v=f 0 := by
  rw [q6 tau f hsf v (fun i => Fin.elim0 i)]
  rw [Measure.volume_pi_eq_dirac (0 : Fin 0 → ℝ)]
  have he : Ici v=(ķ : Set (Fin 0 → ℝ)) := by
    ext x
    simp only [Set.mem_Ici,𝔐,iff_true]
    exact fun i => Fin.elim0 i
  rw [he,setIntegral_univ]
  exact integral_dirac f 0
@[simp] theorem qnc (f : (Fin 0 → ℝ) → ℝ) : q7 f=f 0^2 := by
  unfold q7
  have he : (fun x => f x^2)=(fun _ : Fin 0 → ℝ => f 0^2) := by
    funext x
    rw [Subsingleton.elim x 0]
  rw [he,Measure.volume_pi_eq_dirac (0 : Fin 0 → ℝ)]
  simp
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
theorem qcf {n : ℕ} {tau : ℝ}
    (f : (Fin n → ℝ) → ℝ) (hsupp : tsupport f⊆qe n tau)
    (hsym : qat f) (e : Equiv.Perm (Fin n))
    (v : Fin n → ℝ) (hv : ∀ i,0≤v i) :
    qa tau f (v ∘ e)=qa tau f v := by
  change qa tau f (fun i => v (e i))=qa tau f v
  rw [q6 tau f hsupp _ (fun i => hv (e i)),
    q6 tau f hsupp _ hv]
  let q := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e.symm
  have hq : MeasurePreserving q volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) e.symm
  have hq_apply (x : Fin n → ℝ) : q x=x ∘ e := by
    funext i
    simp [q,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply]
  have he : q ⁻¹' {x : Fin n → ℝ | ∀ i,v (e i)≤x i}={x : Fin n → ℝ | ∀ i,v i≤x i} := by
    ext x
    simp only [Ě,𝕈,hq_apply,𝓈]
    constructor
    · intro h i
      simpa using h (e.symm i)
    · intro h i
      exact h (e i)
  have hh := hq.integral_comp' (fun x => ({x : Fin n → ℝ | ∀ i,v (e i)≤x i}).indicator f x)
  have hefun : (fun x => ({x : Fin n → ℝ | ∀ i,v (e i)≤x i}).indicator f (q x))=
      ({x : Fin n → ℝ | ∀ i,v i≤x i}).indicator f := by
    funext x
    have hx : (∀ i,v (e i)≤q x i) ↔ ∀ i,v i≤x i := by
      simpa only [Ě,𝕈] using
        (Set.ext_iff.mp he x)
    have hm : q x∈{x : Fin n → ℝ | ∀ i,v (e i)≤x i} ↔ x∈{x : Fin n → ℝ | ∀ i,v i≤x i} := hx
    by_cases hvx : x∈{x : Fin n → ℝ | ∀ i,v i≤x i}
    · rw [𝓖 (hm.mpr hvx),𝓖 hvx,hq_apply,hsym]
    · rw [𝓌 (fun h => hvx (hm.mp h)),𝓌 hvx]
  rw [hefun,integral_indicator (by measurability), integral_indicator (by measurability)] at hh
  exact hh.symm
theorem qdv {n X m : ℕ} (hX : 2≤X)
    (F : (Fin n → ℝ) → ℝ)
    (hF : ∀ (e : Equiv.Perm (Fin n)) v,(∀ i,0≤v i) → F (v ∘ e)=F v)
    (e : Equiv.Perm (Fin n)) (b : Fin n → ℕ) :
    qd X F m (b ∘ e)=qd X F m b := by
  classical
  unfold qd
  symm
  apply 𝔌 (qmi e)
  · intro d
    simp only [𝒭,qmi,Equiv.coe_fn_mk,𝓈]
    exact e.surjective.forall
  · intro d hd
    change qg X F d=qg X F (d ∘ e)
    unfold qg
    have hp : ∀ i,0<d i := fun i => 𝔡 ((𝒭.mp hd) i)
    have he : q1 X (d ∘ e)=(q1 X d) ∘ e := rfl
    rw [he,hF e _ (qbB hX hp)]
    congr 1
    exact (ŀ e _ _ (fun _ => rfl)).symm
noncomputable def qy {h n : ℕ}
    (S : {S : Finset (Fin h) // S.card=n}) : Fin n ↪ Fin h :=
  S.1.orderEmbOfFin S.2 |>.toEmbedding
theorem qdw {h n : ℕ} (S : {S : Finset (Fin h) // S.card=n}) :
    𝒝.image (qy S)=S.1 := by
  classical
  ext x
  simp only [𝒯,𝒥,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact (S.1.orderIsoOfFin S.2 i).2
  · intro hx
    refine ⟨(S.1.orderIsoOfFin S.2).symm ⟨x,hx⟩,?_⟩
    change ((S.1.orderIsoOfFin S.2) ((S.1.orderIsoOfFin S.2).symm ⟨x,hx⟩)).val=x
    simp
noncomputable def qbu {h n : ℕ}
    (t : {S : Finset (Fin h) // S.card=n} × Equiv.Perm (Fin n)) :
    {b : Fin n → Fin h // 𝒢 b} :=
  ⟨qy t.1 ∘ t.2,(qy t.1).injective.comp t.2.injective⟩
theorem qdk {h n : ℕ}
    (t : {S : Finset (Fin h) // S.card=n} × Equiv.Perm (Fin n)) :
    𝒝.image (qbu t).val=t.1.1 := by
  classical
  rw [←qdw t.1]
  ext x
  simp only [𝒯,𝒥,true_and,qbu,𝓈]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨t.2 i,hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨t.2.symm i,by simpa using hi⟩
theorem qfB (h n : ℕ) :
    ľ (qbu (h:=h) (n:=n)) := by
  classical
  constructor
  · rintro ⟨S,e⟩ ⟨T,d⟩ he
    have hST : S=T := by
      apply Subtype.ext
      rw [←qdk (S,e),←qdk (T,d),he]
    subst T
    have hed : e=d := by
      apply Equiv.ext
      intro i
      apply (qy S).injective
      exact congrFun (congrArg Subtype.val he) i
    subst d
    rfl
  · intro b
    let S : {S : Finset (Fin h) // S.card=n} :=
      ⟨𝒝.image b.val,by rw [𝓙 _ b.2]; simp⟩
    have he : 𝒱         (qy S)=𝒱         b.val := by
      ext x
      have hh := 𝔵.mp (qdw S) x
      simpa only [𝒯,𝒥,true_and,S,𝕠] using hh
    obtain ⟨e,he⟩ := qc3 (qy S) b.val b.2 he
    exact ⟨(S,e),Subtype.ext he.symm⟩
noncomputable def qbP {n : ℕ} (X h a : ℕ)
    (F : (Fin n → ℝ) → ℝ) (m : ℕ) : ℝ :=
  ∑ S : {S : Finset (Fin h) // S.card=n},
    qd X F m (fun i => a+(qy S i:ℕ))
theorem qiY {n X h a m : ℕ} (hX : 2≤X)
    (F : (Fin n → ℝ) → ℝ)
    (hsym : ∀ (e : Equiv.Perm (Fin n)) v,(∀ i,0≤v i) → F (v ∘ e)=F v) :
    qu X h a F (qc n) m=qbP X h a F m := by
  classical
  unfold qu
  have he : (∑ b : Fin n → Fin h, qc n (Setoid.ker b)*
      qd X F m (fun i => a+(b i:ℕ)))=
      ∑ b : {b : Fin n → Fin h // 𝒢 b},
        (n.factorial:ℝ)⁻¹*qd X F m (fun i => a+(b.val i:ℕ)) := by
    simp only [qc,Setoid.ker_eq_bot_iff,ite_mul,zero_mul]
    rw [←𝒹]
    exact 𝔶 (p:=fun b : Fin n → Fin h => 𝒢 b)
      (𝒝.filter fun b : Fin n → Fin h => 𝒢 b) (by simp) _
  rw [he]
  rw [←𝓚 (Equiv.ofBijective qbu (qfB h n))
    (fun t => (n.factorial:ℝ)⁻¹*qd X F m (fun i => a+((qbu t).val i:ℕ)))
    _ (fun _ => rfl)]
  rw [𝓪]
  unfold qbP
  apply 𝒡 rfl
  intro S _
  have hd (e : Equiv.Perm (Fin n)) :
      qd X F m (fun i => a+((qbu (S,e)).val i:ℕ))=
      qd X F m (fun i => a+(qy S i:ℕ)) :=
    qdv hX F hsym e (fun i => a+(qy S i:ℕ))
  simp only [hd,𝓂,𝓁,𝕞,𝓅,nsmul_eq_mul]
  have hn : (n.factorial:ℝ)≠0 := by exact_mod_cast 𝖗 n
  field_simp
noncomputable def qaU (tau lam : ℝ) (k : ℕ)
    (f : (j : ℕ) → (Fin j → ℝ) → ℝ) (X m : ℕ) : ℝ :=
  ∑ j : Fin (k+1), qbP X (qb lam X) (qb lam X+1)
    (qa tau (f j)) m
theorem qcP {tau lam : ℝ} {k X : ℕ}
    (f : (j : ℕ) → (Fin j → ℝ) → ℝ) (hf : qL tau k f)
    (hX : 2≤X) (m : ℕ) : qb0 tau lam k f X m=qaU tau lam k f X m := by
  unfold qb0 qaU
  apply 𝒡 rfl
  intro j _
  have hfj := hf.2.1 j (by omega : (j:ℕ)≤k)
  exact qiY hX _ (qcf _ hfj.2.2.1 hfj.2.2.2)
theorem qh4 {tau lam : ℝ} {k : ℕ}
    (f : (j : ℕ) → (Fin j → ℝ) → ℝ) (hf : qL tau k f)
    (htau : 0≤tau) (htau4 : 4*tau<1) (hlam : 0<lam) :
    ∃ M : ℝ,0<M ∧ ∀ᶠ X : ℕ in atTop,
      qj X (fun m => qaU tau lam k f X m^4)≤M := by
  obtain ⟨M,hM,h⟩ := qiX f hf htau htau4 hlam
  refine ⟨M,hM,?_⟩
  filter_upwards [h,eventually_ge_atTop 2] with X hX hX2
  simpa only [qcP f hf hX2] using hX
noncomputable def qaa (s h : ℕ) : Fin (s+1) → ℕ :=
  Fin.snoc (fun _ => h+1) 1
theorem qj0 {s h : ℕ} (u : Fin s → Fin h) (c : Fin h) :
    Fin.snoc u c∈qh (fun j => (qaa s h j:ℤ)) ↔
      u∈qh (fun _ : Fin s => ((h+1:ℕ):ℤ)) := by
  classical
  simp only [qh,𝒞,𝒥,true_and]
  constructor
  · intro hu i j hij
    have he : qt (fun j => (qaa s h j:ℤ)) (Fin.snoc u c) i.castSucc=
        qt (fun j => (qaa s h j:ℤ)) (Fin.snoc u c) j.castSucc := by
      simpa [qt,qaa] using hij
    exact Fin.castSucc_injective s (hu he)
  · intro hu i j hij
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => rfl
      | cast j =>
        have hj := (u j).isLt
        have hc := c.isLt
        simp only [qt,qaa,Fin.snoc_last,Fin.snoc_castSucc,𝓯,𝓣] at hij
        omega
    | cast i =>
      cases j using Fin.lastCases with
      | last =>
        have hi := (u i).isLt
        have hc := c.isLt
        simp only [qt,qaa,Fin.snoc_last,Fin.snoc_castSucc,𝓯,𝓣] at hij
        omega
      | cast j =>
        congr 1
        apply hu
        simpa [qt,qaa] using hij
noncomputable def qmv (s h : ℕ) :
    ({u // u∈qh (s:=s) (h:=h) (fun _ => ((h+1:ℕ):ℤ))} × Fin h) ≃
    {u // u∈qh (s:=s+1) (h:=h) (fun j => (qaa s h j:ℤ))} where
  toFun t := ⟨Fin.snoc t.1.1 t.2,(qj0 t.1.1 t.2).mpr t.1.2⟩
  invFun v := (⟨Fin.init v.1,by
      have hv : Fin.snoc (Fin.init v.1) (v.1 (Fin.last s))=v.1 := Fin.snoc_init_self v.1
      exact (qj0 _ _).mp (hv.symm ▸ v.2)⟩,v.1 (Fin.last s))
  left_inv t := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      simp [Fin.init]
    · simp
  right_inv v := by
    apply Subtype.ext
    exact Fin.snoc_init_self v.1
theorem qlI {s h : ℕ} (F : (Fin (s+1) → Fin h) → ℂ) :
    (∑ u∈qh (s:=s) (h:=h) (fun _ => ((h+1:ℕ):ℤ)),∑ c : Fin h,F (Fin.snoc u c))=
      ∑ v∈qh (s:=s+1) (h:=h) (fun j => (qaa s h j:ℤ)),F v := by
  classical
  conv_lhs => rw [←𝒿]
  conv_rhs => rw [←𝒿]
  calc
    _ = ∑ t : {u // u∈qh (s:=s) (h:=h) (fun _ => ((h+1:ℕ):ℤ))} × Fin h,
      F (Fin.snoc t.1.val t.2) := (𝓪 _).symm
    _ = _ := 𝓚 (qmv s h) _ _ (fun _ => rfl)
theorem qjs {n : ℕ} (r : Setoid (Fin n)) (h X : ℕ)
    (F : (Fin n → ℝ) → ℝ) :
    (∑ b∈qY (α:=Fin h) r,∑ c : Fin h,
      (qj X (fun m => qd X F m (fun i => h+1+(b i:ℕ))*theta (m+(1+(c:ℕ)))):ℂ)/(𝒜 X:ℂ))=
    ∑ v∈qh (s:=𝒣 (Quotient r)+1) (h:=h)
      (fun j => (qaa (𝒣 (Quotient r)) h j:ℤ)),
      (qj X (fun m => qd X F m
        (qA (qaC r) (fun j => qaa _ h j.castSucc)
          (fun j => v j.castSucc))*
        theta (m+(qaa (𝒣 (Quotient r)) h (Fin.last (𝒣 (Quotient r)))+(v (Fin.last _):ℕ)))):ℂ)/(𝒜 X:ℂ) := by
  classical
  rw [←qlI]
  simp only [qaa,Fin.snoc_castSucc,Fin.snoc_last]
  conv_lhs => rw [←𝒿]
  conv_rhs => rw [←𝒿]
  apply 𝓚 (qa0 r h ((h+1:ℕ):ℤ))
  intro b
  have he := qbk r h (h+1) b
  simp only [he]
theorem qiB {lam : ℝ} (hlam : 0<lam) (s : ℕ) :
    ∀ᶠ X : ℕ in atTop,∀ j,qaa s (qb lam X) j≤2*qb lam X := by
  filter_upwards [qcA hlam] with X hX j
  cases j using Fin.lastCases with
  | last => simp only [qaa,Fin.snoc_last]; omega
  | cast j => simpa only [qaa,Fin.snoc_castSucc] using hX
theorem qlJ (hBV : qN) {n : ℕ}
    {lam : ℝ} (hlam : 0<lam) (r : Setoid (Fin n))
    (F : (Fin n → ℝ) → ℝ) (rho : ℝ)
    (hrho : 0≤rho) (hrhohalf : rho<1/2) (hbudget : qV F rho)
    (hF : HasCompactSupport (fun v : EuclideanSpace ℝ (Fin n) => (F v.ofLp:ℂ)))
    (hFs : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin n) => (F v.ofLp:ℂ)))
    (M : ℝ) (hM : 0≤M) (hbound : ∀ v, (∀ i,0≤v i) → |F v|≤M) :
    Tendsto (fun X : ℕ => ∑ b∈qY (α:=Fin (qb lam X)) r,∑ c : Fin (qb lam X),
      (qj X (fun m => qd X F m (fun i => qb lam X+1+(b i:ℕ))*
        theta (m+(1+(c:ℕ)))):ℂ)/(𝒜 X:ℂ)) atTop
      (𝓝 ((lam:ℂ)^(𝒣 (Quotient r)+1)*qE
        (qq (qf (Fin n))
          (fun v => (F v.ofLp:ℂ)) hF hFs)
        (qJ (fun i => (qp r i:ℤ))))) := by
  have hh := qfe hBV hlam (qaC r) (qbK r)
    (fun X => qaa _ (qb lam X)) (qiB hlam _)
    F rho hrho hrhohalf hbudget hF hFs M hM hbound
  apply hh.congr'
  exact Eventually.of_forall fun X => (qjs r _ X F).symm
noncomputable def qaJ (X h m : ℕ) : ℝ :=
  (∑ c : Fin h,theta (m+(1+(c:ℕ))))/𝒜 X
theorem qmy (X : ℕ) (f : ℕ → ℝ) (a : ℝ) :
    qj X (fun m => f m/a)=qj X f/a := by
  simpa only [div_eq_mul_inv,mul_comm] using qbx X a⁻¹ f
theorem qhA {n X h : ℕ}
    (F : (Fin n → ℝ) → ℝ) (k : Setoid (Fin n) → ℝ) :
    (qj X (fun m => qu X h (h+1) F k m*qaJ X h m):ℂ)=
      ∑ b : Fin n → Fin h,(k (Setoid.ker b):ℂ)*∑ c : Fin h,
        (qj X (fun m => qd X F m (fun i => h+1+(b i:ℕ))*theta (m+(1+(c:ℕ)))):ℂ)/(𝒜 X:ℂ) := by
  classical
  have he (m : ℕ) : qu X h (h+1) F k m*qaJ X h m=
      ∑ b : Fin n → Fin h,∑ c : Fin h,
        k (Setoid.ker b)*(qd X F m (fun i => h+1+(b i:ℕ))*theta (m+(1+(c:ℕ))))/𝒜 X := by
    unfold qu qaJ
    rw [←mul_div_assoc,𝔂,𝓊]
    apply 𝒡 rfl
    intro b _
    rw [𝓊]
    apply 𝒡 rfl
    intro c _
    rw [mul_assoc]
  simp only [he,qaF,qmy,qbx, 𝓇,𝔁,𝒾]
  apply 𝒡 rfl
  intro b _
  simp only [𝒦,mul_div_assoc]
theorem qjt (hBV : qN) {n : ℕ}
    {lam : ℝ} (hlam : 0<lam)
    (F : (Fin n → ℝ) → ℝ) (rho : ℝ)
    (hrho : 0≤rho) (hrhohalf : rho<1/2) (hbudget : qV F rho)
    (hF : HasCompactSupport F) (hFs : ContDiff ℝ ∞ F)
    (k : Setoid (Fin n) → ℝ) :
    Tendsto (fun X : ℕ => (qj X (fun m =>
      qu X (qb lam X) (qb lam X+1) F k m*
        qaJ X (qb lam X) m):ℂ)) atTop
      (𝓝 (∑ r : Setoid (Fin n),(k r:ℂ)*((lam:ℂ)^(𝒣 (Quotient r)+1)*qE
        (qq (qf (Fin n))
          (fun v => (F v.ofLp:ℂ)) (qaw F hF) (qaE F hFs))
        (qbj r)))) := by
  classical
  obtain ⟨M,hM⟩ := hFs.continuous.bounded_above_of_compact_support hF
  have hh := tendsto_finsetSum 𝒝 (fun r _ =>
    (qlJ hBV hlam r F rho hrho hrhohalf hbudget
      (qaw F hF) (qaE F hFs) M
      ((norm_nonneg (F 0)).trans (hM 0)) (fun v _ => by simpa only [𝒬] using hM v)).const_mul (k r:ℂ))
  apply hh.congr'
  exact Eventually.of_forall (fun X => by
    dsimp only
    rw [qhA]
    calc
      (∑ r : Setoid (Fin n), (k r:ℂ)*∑ b∈qY (α:=Fin (qb lam X)) r,
        ∑ c : Fin (qb lam X),
        (qj X (fun m => qd X F m (fun i => qb lam X+1+(b i:ℕ))*
          theta (m+(1+(c:ℕ)))):ℂ)/(𝒜 X:ℂ)) =
        ∑ r : Setoid (Fin n),∑ b∈qY (α:=Fin (qb lam X)) r,
          (k (Setoid.ker b):ℂ)*∑ c : Fin (qb lam X),
            (qj X (fun m => qd X F m (fun i => qb lam X+1+(b i:ℕ))*
              theta (m+(1+(c:ℕ)))):ℂ)/(𝒜 X:ℂ) := by
        apply 𝒡 rfl
        intro r _
        rw [𝒦]
        apply 𝒡 rfl
        intro b hb
        rw [(qcv r b).mp hb]
      _ = _ := qhh _
    apply 𝒡 (by ext b; simp)
    intro b _
    rfl)
theorem qd2 (hBV : qN) {n p : ℕ} {tau lam : ℝ}
    (htau : 0≤tau) (htau2 : 2*tau<1/2) (hlam : 0<lam)
    (f : (Fin n → ℝ) → ℝ) (g : (Fin p → ℝ) → ℝ)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hfs : ContDiff ℝ ∞ f) (hgs : ContDiff ℝ ∞ g)
    (hsf : tsupport f⊆qe n tau) (hsg : tsupport g⊆qe p tau) :
    Tendsto (fun X : ℕ => (qj X (fun m =>
      qu X (qb lam X) (qb lam X+1) (qa tau f) (qc n) m*
      qu X (qb lam X) (qb lam X+1) (qa tau g) (qc p) m*
      qaJ X (qb lam X) m):ℂ))
      atTop (𝓝 ((lam:ℂ)*∑ r : Setoid (Fin (n+p)),
      (ql (qc n) (qc p) r:ℂ)*
        ((lam:ℂ)^𝒣 (Quotient r)*qP (tau+tau) (qi f g)
          (qn f g hf hg) (qs f g hfs hgs) r))) := by
  have hh := qjt hBV hlam
    (qa (tau+tau) (qi f g)) (tau+tau) (by positivity) (by linarith)
    (qaV _ _ (qU f g hsf hsg))
    (qac _ _ (qn f g hf hg))
    (qak _ _ (qn f g hf hg) (qs f g hfs hgs))
    (ql (qc n) (qc p))
  have he : (∑ r : Setoid (Fin (n+p)),
      (ql (qc n) (qc p) r:ℂ)*
        ((lam:ℂ)^(𝒣 (Quotient r)+1)*qP (tau+tau) (qi f g)
          (qn f g hf hg) (qs f g hfs hgs) r))=
      (lam:ℂ)*∑ r : Setoid (Fin (n+p)),
      (ql (qc n) (qc p) r:ℂ)*
        ((lam:ℂ)^𝒣 (Quotient r)*qP (tau+tau) (qi f g)
          (qn f g hf hg) (qs f g hfs hgs) r) := by
    rw [𝒦]
    apply 𝒡 rfl
    intro r _
    rw [pow_succ]
    ring
  change Tendsto _ _ (𝓝 (∑ r : Setoid (Fin (n+p)),
      (ql (qc n) (qc p) r:ℂ)*
        ((lam:ℂ)^(𝒣 (Quotient r)+1)*qP (tau+tau) (qi f g)
          (qn f g hf hg) (qs f g hfs hgs) r))) at hh
  rw [he] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 2] with X hX
  congr 2
  funext m
  rw [qh3 hX _ _ m f g hsf hsg _ _]
theorem qhm (hBV : qN) {n : ℕ} {tau lam : ℝ}
    (htau : 0≤tau) (htau2 : 2*tau<1/2) (hlam : 0<lam)
    (f : (Fin n → ℝ) → ℝ) (hf : HasCompactSupport f) (hfs : ContDiff ℝ ∞ f)
    (hsf : tsupport f⊆qe n tau) (hsym : qat f) :
    Tendsto (fun X : ℕ => qj X (fun m =>
      qu X (qb lam X) (qb lam X+1) (qa tau f) (qc n) m^2*
      qaJ X (qb lam X) m))
      atTop (𝓝 (lam*qcI lam n*q7 f)) := by
  have hh := qd2 hBV htau htau2 hlam f f hf hf hfs hfs hsf hsf
  rw [qdM lam f hf hfs hsf hsym] at hh
  have hh' := 𝓫.continuousAt.tendsto.comp hh
  simpa [𝒷,𝓽,←pow_two,mul_assoc] using hh'
theorem qhB (hBV : qN) {n p : ℕ} (hnp : n≠p) {tau lam : ℝ}
    (htau : 0≤tau) (htau2 : 2*tau<1/2) (hlam : 0<lam)
    (f : (Fin n → ℝ) → ℝ) (g : (Fin p → ℝ) → ℝ)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hfs : ContDiff ℝ ∞ f) (hgs : ContDiff ℝ ∞ g)
    (hsf : tsupport f⊆qe n tau) (hsg : tsupport g⊆qe p tau) :
    Tendsto (fun X : ℕ => qj X (fun m =>
      qu X (qb lam X) (qb lam X+1) (qa tau f) (qc n) m*
      qu X (qb lam X) (qb lam X+1) (qa tau g) (qc p) m*
      qaJ X (qb lam X) m))
      atTop (𝓝 0) := by
  have hh := qd2 hBV htau htau2 hlam f g hf hg hfs hgs hsf hsg
  rw [qd1 hnp lam f g hf hg hfs hgs hsf hsg,mul_zero] at hh
  exact 𝓫.continuousAt.tendsto.comp hh
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
theorem qiZ (hBV : qN) {tau lam : ℝ} {k : ℕ}
    (f : (j : ℕ) → (Fin j → ℝ) → ℝ) (hf : qL tau k f)
    (htau : 0≤tau) (htau2 : 2*tau<1/2) (hlam : 0<lam) :
    Tendsto (fun X : ℕ => qj X (fun m => qb0 tau lam k f X m^2*
      qaJ X (qb lam X) m))
      atTop (𝓝 (lam*qcp lam k f)) := by
  classical
  let H := fun (j : Fin (k+1)) X m => qu X (qb lam X) (qb lam X+1)
       (qa tau (f j)) (qc j) m
  have hp (i j : Fin (k+1)) :
      Tendsto (fun X : ℕ => qj X (fun m => H i X m*H j X m*qaJ X (qb lam X) m)) atTop
        (𝓝 (if i=j then lam*qcI lam i*q7 (f i) else 0)) := by
    have hfi := hf.2.1 i (by omega : (i:ℕ)≤k)
    have hfj := hf.2.1 j (by omega : (j:ℕ)≤k)
    by_cases hij : i=j
    · subst j
      simp only [↓reduceIte]
      simpa only [H,pow_two] using qhm hBV htau htau2 hlam
        (f i) hfi.2.1 hfi.1 hfi.2.2.1 hfi.2.2.2
    · simp only [if_neg hij]
      have hne : (i:ℕ)≠(j:ℕ) := fun h => hij (Fin.ext h)
      exact qhB hBV hne htau htau2 hlam
        (f i) (f j) hfi.2.1 hfj.2.1 hfi.1 hfj.1 hfi.2.2.1 hfj.2.2.1
  have hs := tendsto_finsetSum 𝒝 fun i _ =>
    tendsto_finsetSum 𝒝 fun j _ => hp i j
  have he (X : ℕ) : qj X (fun m => qb0 tau lam k f X m^2*qaJ X (qb lam X) m)=
      ∑ i : Fin (k+1),∑ j : Fin (k+1),qj X (fun m => H i X m*H j X m*qaJ X (qb lam X) m) := by
    unfold qb0
    simp only [pow_two,𝓜,𝒦,qaF]
    rw [𝓏]
  simp only [𝕡,𝒥,↓reduceIte] at hs
  have hv : (∑ i : Fin (k+1),lam*qcI lam i*q7 (f i))=lam*qcp lam k f := by
    simp only [mul_assoc,←𝒦]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun j : ℕ => qcI lam j*q7 (f j)) (k+1)
  rw [hv] at hs
  exact hs.congr' (Eventually.of_forall fun X => (he X).symm)
theorem qfC {n : ℕ} (f : (Fin (n+1) → ℝ) → ℝ)
    (hf : HasCompactSupport f) (hfs : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (qad f) := by
  let K := (fun v : Fin (n+1) → ℝ => -v (Fin.last n)) '' tsupport f
  have hK : IsCompact K := hf.isCompact.image (continuous_apply _ |>.neg)
  let g : (Fin n → ℝ) → ℝ → ℝ := fun t u => f (Fin.snoc t (-u))
  have hgs : ∀ t u,t∈(ķ : Set (Fin n → ℝ)) → u∉K → g t u=0 := by
    intro t u _ hu
    by_contra hn
    apply hu
    refine ⟨Fin.snoc t (-u),subset_tsupport f hn,?_⟩
    simp
  have hsm : ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => (Fin.snoc p.1 (-p.2) : Fin (n+1) → ℝ)) := by
    apply contDiff_pi.mpr
    intro i
    cases i using Fin.lastCases with
    | last => simpa using contDiff_snd.neg
    | cast i => simpa [𝒷] using (contDiff_apply ℝ ℝ i).comp contDiff_fst
  have hh := MeasureTheory.contDiffOn_convolution_right_with_param
    (μ:=volume) (ContinuousLinearMap.mul ℝ ℝ) isOpen_univ hK hgs
    (f:=fun _ : ℝ => (1:ℝ)) (continuous_const.locallyIntegrable) (hfs.comp hsm).contDiffOn
  have hg : ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × ℝ =>
      ((fun _ : ℝ => (1:ℝ)) ⋆[ContinuousLinearMap.mul ℝ ℝ,volume] g p.1) p.2) := by
    rwa [Set.univ_prod_univ,contDiffOn_univ] at hh
  have H := hg.comp (contDiff_id.prodMk (contDiff_const (c:=(0:ℝ))))
  change ContDiff ℝ ∞ (fun x => ∫ t : ℝ, f (Fin.snoc x t))
  simpa only [𝒷,convolution_def,ContinuousLinearMap.mul_apply',one_mul,
    zero_sub,g,neg_neg,qad,id_eq] using H
theorem qdg {n : ℕ} (f : (Fin (n+1) → ℝ) → ℝ)
    (hf : HasCompactSupport f) :
    tsupport (qad f) ⊆
      (fun v : Fin (n+1) → ℝ => fun i : Fin n => v i.castSucc) '' tsupport f := by
  have hk := hf.isCompact.image (continuous_pi (fun i : Fin n => continuous_apply i.castSucc))
  apply closure_minimal _ hk.isClosed
  intro t ht
  by_contra hn
  apply ht
  unfold qad
  apply integral_eq_zero_of_ae
  filter_upwards [] with u
  by_contra hfu
  exact hn ⟨Fin.snoc t u,subset_tsupport f hfu,by ext i; simp⟩
theorem qfh {n : ℕ} (f : (Fin (n+1) → ℝ) → ℝ)
    (hf : HasCompactSupport f) : HasCompactSupport (qad f) := by
  exact (hf.isCompact.image (continuous_pi (fun i : Fin n => continuous_apply i.castSucc))).of_isClosed_subset
    (isClosed_tsupport _) (qdg f hf)
theorem qbY {n : ℕ} {tau : ℝ}
    (f : (Fin (n+1) → ℝ) → ℝ) (hf : HasCompactSupport f)
    (hs : tsupport f⊆qe (n+1) tau) :
    tsupport (qad f) ⊆qe n tau := by
  intro t ht
  obtain ⟨v,hv,rfl⟩ := qdg f hf ht
  have hv' := hs hv
  refine ⟨fun i => hv'.1 i.castSucc,?_⟩
  have hh : qdx v=qdx (fun i : Fin n => v i.castSucc)+v (Fin.last n) := by
    exact Fin.sum_univ_castSucc (fun i => v i)
  have hp := hv'.1 (Fin.last n)
  linarith [hv'.2]
noncomputable def qk0 {n : ℕ} (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr e (Equiv.refl (Fin 1))).trans finSumFinEquiv)
@[simp] theorem qm7 {n : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin n) :
    qk0 e i.castSucc=(e i).castSucc := by
  change finSumFinEquiv ((Equiv.sumCongr e (Equiv.refl (Fin 1)))
    (finSumFinEquiv.symm (Fin.castAdd 1 i)))=Fin.castAdd 1 (e i)
  simp
@[simp] theorem qnb {n : ℕ} (e : Equiv.Perm (Fin n)) :
    qk0 e (Fin.last n)=Fin.last n := by
  change finSumFinEquiv ((Equiv.sumCongr e (Equiv.refl (Fin 1)))
    (finSumFinEquiv.symm (Fin.natAdd n (0 : Fin 1))))=Fin.natAdd n (0 : Fin 1)
  simp
theorem qi0 {n : ℕ} (f : (Fin (n+1) → ℝ) → ℝ)
    (hs : qat f) : qat (qad f) := by
  intro e t
  unfold qad
  apply integral_congr_ae
  filter_upwards [] with u
  have he : Fin.snoc (t ∘ e) u=(Fin.snoc t u : Fin (n+1) → ℝ) ∘ qk0 e := by
    ext i
    cases i using Fin.lastCases <;> simp
  rw [he,hs]
theorem qky {n : ℕ} (v : Fin n → ℝ) :
    Measure.pi (fun i => volume.restrict (Ici (v i)))=volume.restrict (Ici v) := by
  rw [←Measure.restrict_pi_pi]
  congr 1
  ext x
  simp
theorem qmw {n : ℕ} (v : Fin (n+1) → ℝ)
    (f : (Fin (n+1) → ℝ) → ℝ) (hf : IntegrableOn f (Ici v)) :
    (∫ x in Ici v,f x)=∫ y in Ici (fun i : Fin n => v i.castSucc),
      ∫ a in Ici (v (Fin.last n)),f (Fin.snoc y a) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)
  have hm := measurePreserving_piFinSuccAbove
    (fun i : Fin (n+1) => volume.restrict (Ici (v i))) (Fin.last n)
  have he : ∀ p : ℝ × (Fin n → ℝ), e.symm p=Fin.snoc p.2 p.1 := by
    intro p
    simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
  have hfi : Integrable f (Measure.pi (fun i => volume.restrict (Ici (v i)))) := by
    rw [qky]
    exact hf
  have hh := hm.symm.integral_comp' f
  have hi := (hm.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hfi
  dsimp only [e] at he
  simp only [Fin.succAbove_last_apply,he,𝒷,qky] at hh hi
  rw [←hh]
  exact integral_prod_symm _ hi
theorem qhC {n : ℕ} {tau : ℝ}
    (f : (Fin (n+1) → ℝ) → ℝ) (hf : HasCompactSupport f)
    (hfs : ContDiff ℝ ∞ f) (hs : tsupport f⊆qe (n+1) tau)
    (v : Fin n → ℝ) (hv : ∀ i,0≤v i) :
    qa tau f (Fin.snoc v 0)=qa tau (qad f) v := by
  have hs' := qbY f hf hs
  rw [q6 tau f hs,q6 tau _ hs' _ hv]
  · rw [qmw _ _ (hfs.continuous.integrable_of_hasCompactSupport hf).integrableOn]
    simp only [Fin.snoc_castSucc,Fin.snoc_last]
    apply setIntegral_congr_fun measurableSet_Ici
    intro t _
    exact (qeY (fun _ h => (hs (subset_tsupport f h)).1) t).symm
  · intro i
    cases i using Fin.lastCases <;> simp [hv]
noncomputable def qci (f : (j : ℕ) → (Fin j → ℝ) → ℝ)
    (j : ℕ) (t : Fin j → ℝ) : ℝ := f j t+qad (f (j+1)) t
theorem qL.all_properties {tau : ℝ} {k : ℕ}
    {f : (j : ℕ) → (Fin j → ℝ) → ℝ} (hf : qL tau k f) (j : ℕ) :
    ContDiff ℝ ∞ (f j) ∧ HasCompactSupport (f j) ∧
    tsupport (f j)⊆qe j tau ∧ qat (f j) := by
  by_cases hj : j≤k
  · exact hf.2.1 j hj
  · rw [hf.2.2 j (by omega)]
    refine ⟨contDiff_const,HasCompactSupport.zero,by simp,?_⟩
    intro e v
    rfl
theorem qdh {tau : ℝ} {k : ℕ}
    {f : (j : ℕ) → (Fin j → ℝ) → ℝ} (hf : qL tau k f) :
    qL tau k (qci f) := by
  refine ⟨hf.1,?_,?_⟩
  · intro j _
    obtain ⟨hjs,hjc,hjt,hjy⟩ := hf.all_properties j
    obtain ⟨hns,hnc,hnt,hny⟩ := hf.all_properties (j+1)
    refine ⟨hjs.add (qfC _ hnc hns),
      hjc.add (qfh _ hnc),?_,?_⟩
    · exact (tsupport_add (f j) (qad (f (j+1)))).trans
        (Set.union_subset hjt (qbY _ hnc hnt))
    · intro e v
      exact congrArg₂ (·+·) (hjy e v) (qi0 _ hny e v)
  · intro j hj
    have h1 := hf.2.2 j hj
    have h2 := hf.2.2 (j+1) (by omega)
    ext t
    simp [qci,h1,h2]
theorem qgM {tau : ℝ} {k : ℕ}
    {f : (j : ℕ) → (Fin j → ℝ) → ℝ} (hf : qL tau k f)
    (j : ℕ) (v : Fin j → ℝ) (hv : ∀ i,0≤v i) :
    qa tau (qci f j) v=
      qa tau (f j) v+qa tau (f (j+1)) (Fin.snoc v 0) := by
  obtain ⟨hjs,hjc,hjt,hjy⟩ := hf.all_properties j
  obtain ⟨hns,hnc,hnt,hny⟩ := hf.all_properties (j+1)
  have hg := (qdh hf).all_properties j
  rw [qhC _ hnc hns hnt v hv,
    q6 tau _ hg.2.2.1 _ hv,q6 tau _ hjt _ hv,
    q6 tau _ (qbY _ hnc hnt) _ hv]
  exact integral_add (hjs.continuous.integrable_of_hasCompactSupport hjc).integrableOn
    ((qfC _ hnc hns).continuous.integrable_of_hasCompactSupport
      (qfh _ hnc)).integrableOn
theorem qmS {n : ℕ} (X M : ℕ) (F G : (Fin n → ℝ) → ℝ) (b : Fin n → ℕ) :
    qd X (F+G) M b=qd X F M b+qd X G M b := by
  simp only [qd,qg,Pi.add_apply,mul_add,𝒺]
theorem qf9 {tau : ℝ} {k X M a : ℕ}
    {f : (j : ℕ) → (Fin j → ℝ) → ℝ} (hf : qL tau k f)
    (htau : tau<1) (hX : 2≤X) (hM : X<M+a) (hp : 𝒳 (M+a))
    (j : ℕ) (b : Fin j → ℕ) :
    qd X (qa tau (f j)) M b+
      qd X (qa tau (f (j+1))) M (Fin.snoc b a)=
      qd X (qa tau (qci f j)) M b := by
  have hn := hf.all_properties (j+1)
  rw [qfy hX hM hp _ htau (qaV tau _ hn.2.2.1)]
  rw [←qmS]
  apply qce hX
  intro v hv
  exact (qgM hf j v hv).symm
theorem qiC (X h m : ℕ) :
    qaJ X h m=q8 X (𝒩 0 h) m := by
  unfold qaJ q8
  congr 1
  have he : 𝒩 0 h=𝕍 1 (h+1) := by
    ext i
    simp only [𝒰,𝔀]
    omega
  rw [he,𝔱]
  simp only [Nat.add_sub_cancel_right]
  exact Fin.sum_univ_eq_sum_range (fun c : ℕ => theta (m+(1+c))) h
theorem qcw (hBV : qN) {tau lam : ℝ} {k : ℕ}
    (f : (j : ℕ) → (Fin j → ℝ) → ℝ) (hf : qL tau k f)
    (htau : 0≤tau) (htau2 : 2*tau<1/2) (hlam : 0<lam) :
    Tendsto (fun X : ℕ => qj X (fun m => qaU tau lam k f X m^2*
      q8 X (𝒩 0 (qb lam X)) m))
      atTop (𝓝 (lam*qcp lam k f)) := by
  apply (qiZ hBV f hf htau htau2 hlam).congr'
  filter_upwards [eventually_ge_atTop 2] with X hX
  simp only [qcP f hf hX,qiC]
noncomputable def qfp (F : (j : ℕ) → (Fin j → ℝ) → ℝ)
    (X M h a : ℕ) (S : Finset (Fin h)) : ℝ :=
  qd X (F S.card) M (fun i => a+(qy ⟨S,rfl⟩ i:ℕ))
theorem qbS {h n : ℕ} (S : {S : Finset (Fin h) // S.card=n}) :
    𝒱 (qy S)=(S.val : Set (Fin h)) := by
  ext x
  have hh := 𝔵.mp (qdw S) x
  simpa only [𝕠,𝒯,𝒥,true_and,č] using hh
theorem qju {X M h a n : ℕ} (hX : 2≤X)
    (F : (j : ℕ) → (Fin j → ℝ) → ℝ)
    (hF : ∀ j (e : Equiv.Perm (Fin j)) v,(∀ i,0≤v i) → F j (v ∘ e)=F j v)
    (S : Finset (Fin h)) (hn : S.card=n) (b : Fin n → Fin h)
    (hb : 𝒢 b) (hr : 𝒱 b=(S:Set (Fin h))) :
    qfp F X M h a S=qd X (F n) M (fun i => a+(b i:ℕ)) := by
  subst n
  obtain ⟨e,he⟩ := qc3 (qy ⟨S,rfl⟩) b hb
    ((qbS ⟨S,rfl⟩).trans hr.symm)
  rw [he]
  exact (qdv hX (F S.card) (hF S.card) e
    (fun i => a+(qy ⟨S,rfl⟩ i:ℕ))).symm
theorem qgo {h : ℕ} (S : Finset (Fin h)) {c : Fin h} (hc : c∉S) :
    𝒢 (Fin.snoc (qy ⟨S,rfl⟩) c) := by
  intro i j hij
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last => rfl
    | cast j =>
      simp only [Fin.snoc_last,Fin.snoc_castSucc] at hij
      have hj : qy ⟨S,rfl⟩ j∈S := by
        have hh : qy ⟨S,rfl⟩ j∈𝒱 (qy ⟨S,rfl⟩) := ⟨j,rfl⟩
        rwa [qbS] at hh
      exact False.elim (hc (hij.symm ▸ hj))
  | cast i =>
    cases j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last,Fin.snoc_castSucc] at hij
      have hi : qy ⟨S,rfl⟩ i∈S := by
        have hh : qy ⟨S,rfl⟩ i∈𝒱 (qy ⟨S,rfl⟩) := ⟨i,rfl⟩
        rwa [qbS] at hh
      exact False.elim (hc (hij ▸ hi))
    | cast j =>
      simp only [Fin.snoc_castSucc] at hij
      exact congrArg Fin.castSucc ((qy ⟨S,rfl⟩).injective hij)
theorem qh5 {h : ℕ} (S : Finset (Fin h)) (c : Fin h) :
    𝒱 (Fin.snoc (qy ⟨S,rfl⟩) c)=↑(insert c S : Finset (Fin h)) := by
  ext x
  simp only [𝕠,č,𝕅]
  constructor
  · rintro ⟨i,rfl⟩
    cases i using Fin.lastCases with
    | last => simp
    | cast i =>
      right
      simp only [Fin.snoc_castSucc]
      have hh : qy ⟨S,rfl⟩ i∈𝒱 (qy ⟨S,rfl⟩) := ⟨i,rfl⟩
      rwa [qbS] at hh
  · rintro (rfl | hx)
    · exact ⟨Fin.last _,by simp⟩
    · have hx' : x∈𝒱         (qy ⟨S,rfl⟩) := by rwa [qbS]
      obtain ⟨i,rfl⟩ := hx'
      exact ⟨i.castSucc,by simp⟩
theorem qjv {X M h a : ℕ} (hX : 2≤X)
    (F : (j : ℕ) → (Fin j → ℝ) → ℝ)
    (hF : ∀ j (e : Equiv.Perm (Fin j)) v,(∀ i,0≤v i) → F j (v ∘ e)=F j v)
    (S : Finset (Fin h)) {c : Fin h} (hc : c∉S) :
    qfp F X M h a (insert c S)=
      qd X (F (S.card+1)) M
        (Fin.snoc (fun i => a+(qy ⟨S,rfl⟩ i:ℕ)) (a+(c:ℕ))) := by
  rw [qju hX F hF _ (𝔭 hc)
    _ (qgo S hc) (qh5 S c)]
  congr 1
  funext i
  cases i using Fin.lastCases <;> simp
noncomputable def qa8 (tau : ℝ) (f : (j : ℕ) → (Fin j → ℝ) → ℝ)
    (X M h a : ℕ) (B : Finset (Fin h)) : ℝ :=
  ∑ S∈B.powerset,qfp (fun j => qa tau (f j)) X M h a S
theorem qgN {tau : ℝ} {k X M h a : ℕ}
    {f : (j : ℕ) → (Fin j → ℝ) → ℝ} (hf : qL tau k f)
    (htau : tau<1) (hX : 2≤X) (c : Fin h) (hM : X<M+(a+(c:ℕ)))
    (hp : 𝒳 (M+(a+(c:ℕ)))) :
    qa8 tau f X M h a 𝒝=
      qa8 tau (qci f) X M h a (𝒝.erase c) := by
  classical
  have hsym : ∀ j (e : Equiv.Perm (Fin j)) v,(∀ i,0≤v i) →
      qa tau (f j) (v ∘ e)=qa tau (f j) v := by
    intro j
    have hj := hf.all_properties j
    exact qcf _ hj.2.2.1 hj.2.2.2
  have he : (𝒝 : Finset (Fin h))=insert c (𝒝.erase c) := by simp
  unfold qa8
  conv_lhs => rw [he,Finset.sum_powerset_insert (𝖕 c 𝒝),←𝒺]
  apply 𝒡 rfl
  intro S hS
  have hc : c∉S := fun h => 𝖕 c 𝒝 ((𝔰.mp hS) h)
  rw [qjv hX _ hsym S hc]
  exact qf9 hf htau hX hM hp S.card _
theorem qgD {X M h a n : ℕ}
    (F : (j : ℕ) → (Fin j → ℝ) → ℝ) (S : Finset (Fin h)) (hn : S.card=n) :
    qfp F X M h a S=
      qd X (F n) M (fun i => a+(qy ⟨S,hn⟩ i:ℕ)) := by
  subst n
  rfl
theorem qlK (X M h a n : ℕ)
    (F : (j : ℕ) → (Fin j → ℝ) → ℝ) :
    (∑ S ∈ 𝔯 n (𝒝 : Finset (Fin h)),qfp F X M h a S)=
      qbP X h a (F n) M := by
  classical
  rw [𝔶 (p:=fun S : Finset (Fin h) => S.card=n)
    (𝔯 n 𝒝) (by intro S; simp)]
  unfold qbP
  apply 𝒡 rfl
  intro S _
  exact qgD F S.val S.property
@[simp] theorem qga (tau : ℝ) (n : ℕ) :
    qa tau (0 : (Fin n → ℝ) → ℝ)=0 := by
  ext v
  simp [qa,qbd,convolution_def]
@[simp] theorem qnd (X M : ℕ) {n : ℕ} (b : Fin n → ℕ) :
    qd X (0 : (Fin n → ℝ) → ℝ) M b=0 := by
  simp [qd,qg]
@[simp] theorem ql4 (X h a M n : ℕ) :
    qbP X h a (0 : (Fin n → ℝ) → ℝ) M=0 := by
  simp [qbP]
theorem qeB {tau : ℝ} {k X M h a : ℕ}
    {f : (j : ℕ) → (Fin j → ℝ) → ℝ} (hf : qL tau k f) (hk : k≤h) :
    qa8 tau f X M h a 𝒝=
      ∑ j : Fin (k+1),qbP X h a (qa tau (f j)) M := by
  unfold qa8
  rw [𝖔]
  simp only [𝓁,𝓅,qlK]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => qbP X h a (qa tau (f j)) M) (k+1)]
  symm
  apply 𝔉 (𝕢 (by omega : k+1≤h+1))
  intro j _ hj
  have hjk : k<j := by simp only [𝓗,not_lt] at hj; omega
  rw [hf.2.2 j hjk,qga,ql4]
theorem qeT {tau lam : ℝ} {k X M : ℕ}
    {f : (j : ℕ) → (Fin j → ℝ) → ℝ} (hf : qL tau k f)
    (hk : k≤qb lam X) :
    qaU tau lam k f X M=
      qa8 tau f X M (qb lam X) (qb lam X+1) 𝒝 := by
  exact (qeB hf hk).symm
noncomputable def qaG {n : ℕ} (X h a : ℕ)
    (F : (Fin n → ℝ) → ℝ) (B : Finset (Fin h)) (m : ℕ) : ℝ :=
  ∑ S : {S : Finset (Fin h) // S.card=n},
    if S.val⊆B then qd X F m (fun i => a+(qy S i:ℕ)) else 0
noncomputable def qZ {n : ℕ} (X h a : ℕ)
    (F : (Fin n → ℝ) → ℝ) (A : Setoid (Fin n) → ℝ) (B : Finset (Fin h)) (m : ℕ) : ℝ :=
  ∑ b : Fin n → Fin h,A (Setoid.ker b)*
    (if ∀ i,b i∈B then qd X F m (fun i => a+(b i:ℕ)) else 0)
theorem qj1 {h n : ℕ}
    (S : {S : Finset (Fin h) // S.card=n}) (e : Equiv.Perm (Fin n)) (B : Finset (Fin h)) :
    (∀ i,(qbu (S,e)).val i∈B) ↔ S.val⊆B := by
  constructor
  · intro hi x hx
    rw [←qdk (S,e)] at hx
    obtain ⟨i,_,rfl⟩ := 𝒯.mp hx
    exact hi i
  · intro hS i
    apply hS
    rw [←qdk (S,e)]
    exact 𝒯.mpr ⟨i,𝒥 _,rfl⟩
theorem qh6 {n X h a m : ℕ} (hX : 2≤X)
    (F : (Fin n → ℝ) → ℝ) (B : Finset (Fin h))
    (hsym : ∀ (e : Equiv.Perm (Fin n)) v,(∀ i,0≤v i) → F (v ∘ e)=F v) :
    qZ X h a F (qc n) B m=qaG X h a F B m := by
  classical
  unfold qZ
  have he : (∑ b : Fin n → Fin h,qc n (Setoid.ker b)*
      (if ∀ i,b i∈B then qd X F m (fun i => a+(b i:ℕ)) else 0))=
      ∑ b : {b : Fin n → Fin h // 𝒢 b},
        (n.factorial:ℝ)⁻¹*(if ∀ i,b.val i∈B then qd X F m (fun i => a+(b.val i:ℕ)) else 0) := by
    simp only [qc,Setoid.ker_eq_bot_iff,ite_mul,zero_mul]
    rw [←𝒹]
    exact 𝔶 (p:=fun b : Fin n → Fin h => 𝒢 b)
      (𝒝.filter fun b : Fin n → Fin h => 𝒢 b) (by simp) _
  rw [he]
  rw [←𝓚 (Equiv.ofBijective qbu (qfB h n))
    (fun t => (n.factorial:ℝ)⁻¹*(if ∀ i,(qbu t).val i∈B then
      qd X F m (fun i => a+((qbu t).val i:ℕ)) else 0)) _ (fun _ => rfl)]
  rw [𝓪]
  unfold qaG
  apply 𝒡 rfl
  intro S _
  have hd (e : Equiv.Perm (Fin n)) :
      qd X F m (fun i => a+((qbu (S,e)).val i:ℕ))=
      qd X F m (fun i => a+(qy S i:ℕ)) :=
    qdv hX F hsym e (fun i => a+(qy S i:ℕ))
  simp only [hd,qj1,𝓂,𝓁,𝕞,𝓅,nsmul_eq_mul]
  have hn : (n.factorial:ℝ)≠0 := by exact_mod_cast 𝖗 n
  rw [←mul_assoc, mul_inv_cancel₀ hn,one_mul]
theorem qiD (X M h a n : ℕ)
    (F : (j : ℕ) → (Fin j → ℝ) → ℝ) (B : Finset (Fin h)) :
    (∑ S ∈ 𝔯 n (𝒝 : Finset (Fin h)),
      if S⊆B then qfp F X M h a S else 0)=
      qaG X h a (F n) B M := by
  classical
  rw [𝔶 (p:=fun S : Finset (Fin h) => S.card=n)
    (𝔯 n 𝒝) (by intro S; simp)]
  unfold qaG
  apply 𝒡 rfl
  intro S _
  rw [qgD F S.val S.property]
@[simp] theorem qhD (X h a M n : ℕ) (B : Finset (Fin h)) :
    qaG X h a (0 : (Fin n → ℝ) → ℝ) B M=0 := by
  simp [qaG]
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
theorem qeu {tau : ℝ} {k X M h a : ℕ}
    {f : (j : ℕ) → (Fin j → ℝ) → ℝ} (hf : qL tau k f) (hk : k≤h)
    (B : Finset (Fin h)) :
    qa8 tau f X M h a B=
      ∑ j : Fin (k+1),qaG X h a (qa tau (f j)) B M := by
  classical
  unfold qa8
  have he : B.powerset=(𝒝.powerset : Finset (Finset (Fin h))).filter (fun S => S⊆B) := by
    ext S
    simp
  rw [he,𝒹,𝖔]
  simp only [𝓁,𝓅,qiD]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => qaG X h a (qa tau (f j)) B M) (k+1)]
  symm
  apply 𝔉 (𝕢 (by omega : k+1≤h+1))
  intro j _ hj
  have hjk : k<j := by simp only [𝓗,not_lt] at hj; omega
  rw [hf.2.2 j hjk,qga,qhD]
noncomputable def qb6 (tau lam : ℝ) (k : ℕ)
    (f : (j : ℕ) → (Fin j → ℝ) → ℝ) (X m : ℕ) (c : Fin (qb lam X)) : ℝ :=
  ∑ j : Fin (k+1),qZ X (qb lam X) (qb lam X+1)
    (qa tau (f j)) (qc j) (𝒝.erase c) m
theorem qeC {tau lam : ℝ} {k X m : ℕ}
    {f : (j : ℕ) → (Fin j → ℝ) → ℝ} (hf : qL tau k f)
    (hX : 2≤X) (hk : k≤qb lam X) (c : Fin (qb lam X)) :
    qb6 tau lam k f X m c=
      qa8 tau f X m (qb lam X) (qb lam X+1) (𝒝.erase c) := by
  rw [qeu hf hk]
  unfold qb6
  apply 𝒡 rfl
  intro j _
  have hj := hf.all_properties j
  exact qh6 hX _ _ (qcf _ hj.2.2.1 hj.2.2.2)
theorem qh7 {tau lam : ℝ} {k X m : ℕ}
    {f : (j : ℕ) → (Fin j → ℝ) → ℝ} (hf : qL tau k f)
    (htau : tau<1) (hX : 2≤X) (hk : k≤qb lam X) (hm : X < m)
    (c : Fin (qb lam X)) (hp : 𝒳 (m+(qb lam X+1+(c:ℕ)))) :
    qaU tau lam k f X m=qb6 tau lam k (qci f) X m c := by
  rw [qeT hf hk,
    qeC (qdh hf) hX hk]
  exact qgN hf htau hX c (by omega) hp
theorem qlk {s h : ℕ} (a : ℤ) (F : (Fin (s+1) → Fin h) → ℂ) :
    (∑ u∈qh (s:=s) (h:=h) (fun _ => a),∑ c : Fin h,
       if ∀ j,u j≠c then F (Fin.snoc u c) else 0)=
      ∑ v∈qh (s:=s+1) (h:=h) (fun _ => a),F v := by
  classical
  simp only [qh,𝒹,qdp]
  have he (u : Fin s → Fin h) :
      (if 𝒢 u then ∑ c : Fin h,if ∀ j,u j≠c then F (Fin.snoc u c) else 0 else 0)=
        ∑ c : Fin h,if 𝒢 u ∧ c∉𝒱 u then F (Fin.snoc u c) else 0 := by
    by_cases hu : 𝒢 u <;> simp [hu,𝕠]
  simp only [he]
  rw [𝓏]
  calc
    _ = ∑ t : Fin h × (Fin s → Fin h),
        if 𝒢 t.2 ∧ t.1∉𝒱 t.2 then F (Fin.snoc t.2 t.1) else 0 :=
      (𝓪 _).symm
    _ = _ := by
      apply 𝓚 (Fin.snocEquiv (fun _ : Fin (s+1) => Fin h))
      intro t
      change (if 𝒢 t.2 ∧ t.1∉𝒱 t.2 then F (Fin.snoc t.2 t.1) else 0)=
        (if 𝒢 (Fin.snoc t.2 t.1) then F (Fin.snoc t.2 t.1) else 0)
      exact if_congr Fin.snoc_injective_iff.symm rfl rfl
theorem qkq {n h : ℕ} (r : Setoid (Fin n)) (a : ℕ)
    (b : {b // b∈qY (α:=Fin h) r}) (c : Fin h) :
    (∀ i,b.val i≠c) ↔ ∀ j,(qa0 r h a b).val j≠c := by
  constructor
  · intro hb j
    obtain ⟨i,hi⟩ := (qbK r) j
    have he := congrFun (qbk r h a b) i
    simp only [qA,hi] at he
    have hv : (qa0 r h a b).val j=b.val i := by
      apply Fin.ext
      omega
    simpa only [hv] using hb i
  · intro hb i
    have he := congrFun (qbk r h a b) i
    simp only [qA] at he
    have hv : (qa0 r h a b).val (qaC r i)=b.val i := by
      apply Fin.ext
      omega
    simpa only [hv] using hb (qaC r i)
theorem qfi {n : ℕ} (r : Setoid (Fin n)) (h X : ℕ)
    (F : (Fin n → ℝ) → ℝ) :
    (∑ b∈qY (α:=Fin h) r,∑ c : Fin h,if ∀ i,b i≠c then
      (qj X (fun m => qd X F m (fun i => h+1+(b i:ℕ))*theta (m+(h+1+(c:ℕ)))):ℂ)/(𝒜 X:ℂ)
      else 0)=
    ∑ v∈qh (s:=𝒣 (Quotient r)+1) (h:=h) (fun _ => ((h+1:ℕ):ℤ)),
      (qj X (fun m => qd X F m
        (qA (qaC r) (fun _ => h+1) (fun j => v j.castSucc))*
        theta (m+(h+1+(v (Fin.last _):ℕ)))):ℂ)/(𝒜 X:ℂ) := by
  classical
  rw [←qlk]
  simp only [Fin.snoc_castSucc,Fin.snoc_last]
  conv_lhs => rw [←𝒿]
  conv_rhs => rw [←𝒿]
  apply 𝓚 (qa0 r h ((h+1:ℕ):ℤ))
  intro b
  rw [qbk r h (h+1) b]
  apply 𝒡 rfl
  intro c _
  simp only [←qkq r (h+1) b c]
theorem qgO (hBV : qN) {n : ℕ}
    {lam : ℝ} (hlam : 0<lam) (r : Setoid (Fin n))
    (F : (Fin n → ℝ) → ℝ) (rho : ℝ)
    (hrho : 0≤rho) (hrhohalf : rho<1/2) (hbudget : qV F rho)
    (hF : HasCompactSupport (fun v : EuclideanSpace ℝ (Fin n) => (F v.ofLp:ℂ)))
    (hFs : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin n) => (F v.ofLp:ℂ)))
    (M : ℝ) (hM : 0≤M) (hbound : ∀ v, (∀ i,0≤v i) → |F v|≤M) :
    Tendsto (fun X : ℕ => ∑ b∈qY (α:=Fin (qb lam X)) r,∑ c : Fin (qb lam X),
      if ∀ i,b i≠c then (qj X (fun m => qd X F m (fun i => qb lam X+1+(b i:ℕ))*
        theta (m+(qb lam X+1+(c:ℕ)))):ℂ)/(𝒜 X:ℂ) else 0) atTop
      (𝓝 ((lam:ℂ)^(𝒣 (Quotient r)+1)*qE
        (qq (qf (Fin n))
          (fun v => (F v.ofLp:ℂ)) hF hFs)
        (qJ (fun i => (qp r i:ℤ))))) := by
  have ha : ∀ᶠ X : ℕ in atTop,∀ _j : Fin (𝒣 (Quotient r)+1),
      qb lam X+1≤2*qb lam X := by
    filter_upwards [qcA hlam] with X hX j
    exact hX
  have hh := qfe hBV hlam (qaC r) (qbK r)
    (fun X _ => qb lam X+1) ha F rho hrho hrhohalf hbudget hF hFs M hM hbound
  apply hh.congr'
  exact Eventually.of_forall fun X => (qfi r _ X F).symm
noncomputable def qah (X h : ℕ) (H : ℕ → Fin h → ℝ) : ℝ :=
  qj X (fun m => ∑ c : Fin h,H m c*theta (m+(h+1+(c:ℕ)))/𝒜 X)
theorem qgp {n X h : ℕ}
    (F : (Fin n → ℝ) → ℝ) (k : Setoid (Fin n) → ℝ) :
    (qah X h (fun m c => qZ X h (h+1) F k (𝒝.erase c) m):ℂ)=
      ∑ b : Fin n → Fin h,(k (Setoid.ker b):ℂ)*∑ c : Fin h,if ∀ i,b i≠c then
        (qj X (fun m => qd X F m (fun i => h+1+(b i:ℕ))*theta (m+(h+1+(c:ℕ)))):ℂ)/(𝒜 X:ℂ)
        else 0 := by
  classical
  unfold qah qZ
  simp only [𝓵,𝒥,and_true,𝓜,𝓊,
    qaF,𝓇]
  rw [𝓏]
  apply 𝒡 rfl
  intro b _
  rw [𝒦]
  apply 𝒡 rfl
  intro c _
  by_cases hb : ∀ i,b i≠c
  · simp only [if_pos hb]
    simp only [←mul_div_assoc,qmy]
    simp only [mul_assoc,qbx,𝔁,𝒾]
  · simp only [if_neg hb,mul_zero,zero_mul,zero_div]
    simp [qj]
theorem qh8 (hBV : qN) {n : ℕ}
    {lam : ℝ} (hlam : 0<lam)
    (F : (Fin n → ℝ) → ℝ) (rho : ℝ)
    (hrho : 0≤rho) (hrhohalf : rho<1/2) (hbudget : qV F rho)
    (hF : HasCompactSupport F) (hFs : ContDiff ℝ ∞ F)
    (k : Setoid (Fin n) → ℝ) :
    Tendsto (fun X : ℕ => (qah X (qb lam X) (fun m c =>
      qZ X (qb lam X) (qb lam X+1) F k (𝒝.erase c) m):ℂ)) atTop
      (𝓝 (∑ r : Setoid (Fin n),(k r:ℂ)*((lam:ℂ)^(𝒣 (Quotient r)+1)*qE
        (qq (qf (Fin n))
          (fun v => (F v.ofLp:ℂ)) (qaw F hF) (qaE F hFs))
        (qbj r)))) := by
  classical
  obtain ⟨M,hM⟩ := hFs.continuous.bounded_above_of_compact_support hF
  have hh := tendsto_finsetSum 𝒝 (fun r _ =>
    (qgO hBV hlam r F rho hrho hrhohalf hbudget
      (qaw F hF) (qaE F hFs) M
      ((norm_nonneg (F 0)).trans (hM 0)) (fun v _ => by simpa only [𝒬] using hM v)).const_mul (k r:ℂ))
  apply hh.congr'
  exact Eventually.of_forall (fun X => by
    dsimp only
    rw [qgp]
    calc
      (∑ r : Setoid (Fin n), (k r:ℂ)*∑ b∈qY (α:=Fin (qb lam X)) r,
        ∑ c : Fin (qb lam X),if ∀ i,b i≠c then
        (qj X (fun m => qd X F m (fun i => qb lam X+1+(b i:ℕ))*
          theta (m+(qb lam X+1+(c:ℕ)))):ℂ)/(𝒜 X:ℂ) else 0) =
        ∑ r : Setoid (Fin n),∑ b∈qY (α:=Fin (qb lam X)) r,
          (k (Setoid.ker b):ℂ)*∑ c : Fin (qb lam X),if ∀ i,b i≠c then
            (qj X (fun m => qd X F m (fun i => qb lam X+1+(b i:ℕ))*
              theta (m+(qb lam X+1+(c:ℕ)))):ℂ)/(𝒜 X:ℂ) else 0 := by
        apply 𝒡 rfl
        intro r _
        rw [𝒦]
        apply 𝒡 rfl
        intro b hb
        rw [(qcv r b).mp hb]
      _ = _ := qhh _
    apply 𝒡 (by ext b; simp)
    intro b _
    rfl)
theorem ql5 {n p : ℕ} (X h a m : ℕ)
    (F : (Fin n → ℝ) → ℝ) (G : (Fin p → ℝ) → ℝ)
    (k : Setoid (Fin n) → ℝ) (l : Setoid (Fin p) → ℝ) (B : Finset (Fin h)) :
    qZ X h a F k B m*qZ X h a G l B m=
      qZ X h a (qi F G) (ql k l) B m := by
  classical
  unfold qZ
  rw [𝔂,←𝔏]
  apply 𝔌 (Fin.appendEquiv n p)
  · intro bc; simp
  intro bc _
  rw [show (Fin.appendEquiv n p) bc=Fin.append bc.1 bc.2 from rfl]
  simp only [ql,qhi,qgn]
  have he : (fun i => a+((Fin.append bc.1 bc.2 i :Fin h):ℕ))=
      Fin.append (fun i => a+(bc.1 i:ℕ)) (fun i => a+(bc.2 i:ℕ)) := by
    funext i
    cases i using Fin.addCases <;> simp
  rw [he,qfL]
  have hc : (∀ i,Fin.append bc.1 bc.2 i∈B) ↔ (∀ i,bc.1 i∈B) ∧ (∀ j,bc.2 j∈B) := by
    simp only [Fin.forall_fin_add,Fin.append_left,Fin.append_right]
  simp only [hc]
  split_ifs <;> simp_all
  all_goals ring
theorem qhE {n X : ℕ} (hX : 2≤X) (h a m : ℕ)
    (F G : (Fin n → ℝ) → ℝ) (k : Setoid (Fin n) → ℝ) (B : Finset (Fin h))
    (hFG : ∀ v,(∀ i,0≤v i) → F v=G v) :
    qZ X h a F k B m=qZ X h a G k B m := by
  apply 𝒡 rfl
  intro b _
  rw [qce hX m _ F G hFG]
theorem qhn {n p X : ℕ} (hX : 2≤X) (h a m : ℕ) {tau : ℝ}
    (f : (Fin n → ℝ) → ℝ) (g : (Fin p → ℝ) → ℝ)
    (hf : tsupport f⊆qe n tau) (hg : tsupport g⊆qe p tau)
    (k : Setoid (Fin n) → ℝ) (l : Setoid (Fin p) → ℝ) (B : Finset (Fin h)) :
    qZ X h a (qa tau f) k B m*
      qZ X h a (qa tau g) l B m=
    qZ X h a (qa (tau+tau) (qi f g)) (ql k l) B m := by
  rw [ql5]
  apply qhE hX
  intro v hv
  let v1 := fun i : Fin n => v (i.castAdd p)
  let v2 := fun i : Fin p => v (i.natAdd n)
  have he : v=Fin.append v1 v2 := by
    funext i
    cases i using Fin.addCases <;> simp [v1,v2]
  rw [he,qa6]
  exact (qdf f g hf hg v1 v2 (fun i => hv _) (fun i => hv _)).symm
theorem qlL {X h : ℕ} {H G : ℕ → Fin h → ℝ}
    (he : ∀ m c,H m c=G m c) : qah X h H=qah X h G := by
  unfold qah
  congr 1
  funext m
  exact 𝒡 rfl fun c _ => by rw [he]
theorem qjw {α : Type*} (X h : ℕ) (S : Finset α)
    (H : α → ℕ → Fin h → ℝ) :
    qah X h (fun m c => ∑ i∈S,H i m c)=∑ i∈S,qah X h (H i) := by
  unfold qah
  simp only [𝓜,𝓊,qaF]
  rw [𝓏]
theorem qdi (hBV : qN) {n p : ℕ} {tau lam : ℝ}
    (htau : 0≤tau) (htau2 : 2*tau<1/2) (hlam : 0<lam)
    (f : (Fin n → ℝ) → ℝ) (g : (Fin p → ℝ) → ℝ)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hfs : ContDiff ℝ ∞ f) (hgs : ContDiff ℝ ∞ g)
    (hsf : tsupport f⊆qe n tau) (hsg : tsupport g⊆qe p tau) :
    Tendsto (fun X : ℕ => (qah X (qb lam X) (fun m c =>
      qZ X (qb lam X) (qb lam X+1) (qa tau f) (qc n) (𝒝.erase c) m*
      qZ X (qb lam X) (qb lam X+1) (qa tau g) (qc p) (𝒝.erase c) m):ℂ))
      atTop (𝓝 ((lam:ℂ)*∑ r : Setoid (Fin (n+p)),
      (ql (qc n) (qc p) r:ℂ)*
        ((lam:ℂ)^𝒣 (Quotient r)*qP (tau+tau) (qi f g)
          (qn f g hf hg) (qs f g hfs hgs) r))) := by
  have hh := qh8 hBV hlam
    (qa (tau+tau) (qi f g)) (tau+tau) (by positivity) (by linarith)
    (qaV _ _ (qU f g hsf hsg))
    (qac _ _ (qn f g hf hg))
    (qak _ _ (qn f g hf hg) (qs f g hfs hgs))
    (ql (qc n) (qc p))
  have he : (∑ r : Setoid (Fin (n+p)),
      (ql (qc n) (qc p) r:ℂ)*
        ((lam:ℂ)^(𝒣 (Quotient r)+1)*qP (tau+tau) (qi f g)
          (qn f g hf hg) (qs f g hfs hgs) r))=
      (lam:ℂ)*∑ r : Setoid (Fin (n+p)),
      (ql (qc n) (qc p) r:ℂ)*
        ((lam:ℂ)^𝒣 (Quotient r)*qP (tau+tau) (qi f g)
          (qn f g hf hg) (qs f g hfs hgs) r) := by
    rw [𝒦]
    apply 𝒡 rfl
    intro r _
    rw [pow_succ]
    ring
  change Tendsto _ _ (𝓝 (∑ r : Setoid (Fin (n+p)),
      (ql (qc n) (qc p) r:ℂ)*
        ((lam:ℂ)^(𝒣 (Quotient r)+1)*qP (tau+tau) (qi f g)
          (qn f g hf hg) (qs f g hfs hgs) r))) at hh
  rw [he] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 2] with X hX
  apply congrArg (fun z : ℝ => (z:ℂ))
  symm
  apply qlL
  intro m c
  exact qhn hX _ _ m f g hsf hsg _ _ _
theorem qfO (hBV : qN) {n : ℕ} {tau lam : ℝ}
    (htau : 0≤tau) (htau2 : 2*tau<1/2) (hlam : 0<lam)
    (f : (Fin n → ℝ) → ℝ) (hf : HasCompactSupport f) (hfs : ContDiff ℝ ∞ f)
    (hsf : tsupport f⊆qe n tau) (hsym : qat f) :
    Tendsto (fun X : ℕ => qah X (qb lam X) (fun m c =>
      qZ X (qb lam X) (qb lam X+1) (qa tau f) (qc n) (𝒝.erase c) m^2))
      atTop (𝓝 (lam*qcI lam n*q7 f)) := by
  have hh := qdi hBV htau htau2 hlam f f hf hf hfs hfs hsf hsf
  rw [qdM lam f hf hfs hsf hsym] at hh
  have hh' := 𝓫.continuousAt.tendsto.comp hh
  simpa [𝒷,𝓽,←pow_two,mul_assoc] using hh'
theorem qgb (hBV : qN) {n p : ℕ} (hnp : n≠p) {tau lam : ℝ}
    (htau : 0≤tau) (htau2 : 2*tau<1/2) (hlam : 0<lam)
    (f : (Fin n → ℝ) → ℝ) (g : (Fin p → ℝ) → ℝ)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hfs : ContDiff ℝ ∞ f) (hgs : ContDiff ℝ ∞ g)
    (hsf : tsupport f⊆qe n tau) (hsg : tsupport g⊆qe p tau) :
    Tendsto (fun X : ℕ => qah X (qb lam X) (fun m c =>
      qZ X (qb lam X) (qb lam X+1) (qa tau f) (qc n) (𝒝.erase c) m*
      qZ X (qb lam X) (qb lam X+1) (qa tau g) (qc p) (𝒝.erase c) m))
      atTop (𝓝 0) := by
  have hh := qdi hBV htau htau2 hlam f g hf hg hfs hgs hsf hsg
  rw [qd1 hnp lam f g hf hg hfs hgs hsf hsg,mul_zero] at hh
  exact 𝓫.continuousAt.tendsto.comp hh
theorem qhF (hBV : qN) {tau lam : ℝ} {k : ℕ}
    (f : (j : ℕ) → (Fin j → ℝ) → ℝ) (hf : qL tau k f)
    (htau : 0≤tau) (htau2 : 2*tau<1/2) (hlam : 0<lam) :
    Tendsto (fun X : ℕ => qah X (qb lam X) (fun m c => qb6 tau lam k f X m c^2))
      atTop (𝓝 (lam*qcp lam k f)) := by
  classical
  let H := fun (j : Fin (k+1)) X m (c : Fin (qb lam X)) =>
    qZ X (qb lam X) (qb lam X+1)
      (qa tau (f j)) (qc j) (𝒝.erase c) m
  have hp (i j : Fin (k+1)) :
      Tendsto (fun X : ℕ => qah X (qb lam X) (fun m c => H i X m c*H j X m c)) atTop
        (𝓝 (if i=j then lam*qcI lam i*q7 (f i) else 0)) := by
    have hfi := hf.2.1 i (by omega : (i:ℕ)≤k)
    have hfj := hf.2.1 j (by omega : (j:ℕ)≤k)
    by_cases hij : i=j
    · subst j
      simp only [↓reduceIte]
      simpa only [H,pow_two] using qfO hBV htau htau2 hlam
        (f i) hfi.2.1 hfi.1 hfi.2.2.1 hfi.2.2.2
    · simp only [if_neg hij]
      have hne : (i:ℕ)≠(j:ℕ) := fun h => hij (Fin.ext h)
      exact qgb hBV hne htau htau2 hlam
        (f i) (f j) hfi.2.1 hfj.2.1 hfi.1 hfj.1 hfi.2.2.1 hfj.2.2.1
  have hs := tendsto_finsetSum 𝒝 fun i _ =>
    tendsto_finsetSum 𝒝 fun j _ => hp i j
  have he (X : ℕ) : qah X (qb lam X) (fun m c => qb6 tau lam k f X m c^2)=
      ∑ i : Fin (k+1),∑ j : Fin (k+1),qah X (qb lam X) (fun m c => H i X m c*H j X m c) := by
    simp only [qb6,pow_two,𝓜,𝒦,qjw]
    rw [𝓏]
  simp only [𝕡,𝒥,↓reduceIte] at hs
  have hv : (∑ i : Fin (k+1),lam*qcI lam i*q7 (f i))=lam*qcp lam k f := by
    simp only [mul_assoc,←𝒦]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun j : ℕ => qcI lam j*q7 (f j)) (k+1)
  rw [hv] at hs
  exact hs.congr' (Eventually.of_forall fun X => (he X).symm)
theorem qmY (X h m : ℕ) :
    q8 X (𝒩 h (2*h)) m=
      (∑ c : Fin h,theta (m+(h+1+(c:ℕ))))/𝒜 X := by
  unfold q8
  congr 1
  have he : 𝒩 h (2*h)=𝕍 (h+1) (h+1+h) := by
    ext i
    simp only [𝒰,𝔀]
    omega
  rw [he,𝔱]
  simp only [𝖌]
  symm
  exact Fin.sum_univ_eq_sum_range (fun c : ℕ => theta (m+(h+1+c))) h
theorem qev {tau lam : ℝ} {k X : ℕ}
    (f : (j : ℕ) → (Fin j → ℝ) → ℝ) (hf : qL tau k f)
    (htau : tau<1) (hX : 2≤X) (hk : k≤qb lam X) :
    qj X (fun m => qaU tau lam k f X m^2*
      q8 X (𝒩 (qb lam X) (2*qb lam X)) m)=
      qah X (qb lam X) (fun m c => qb6 tau lam k (qci f) X m c^2) := by
  classical
  unfold qah qj
  congr 1
  apply 𝒡 rfl
  intro m hm
  simp only [qmY,←mul_div_assoc,𝒦,𝓊]
  apply 𝒡 rfl
  intro c _
  by_cases hp : 𝒳 (m+(qb lam X+1+(c:ℕ)))
  · rw [qh7 hf htau hX hk (𝒰.mp hm).1 c hp]
  · simp [theta,hp]
theorem qeU (hBV : qN) {tau lam : ℝ} {k : ℕ}
    (f : (j : ℕ) → (Fin j → ℝ) → ℝ) (hf : qL tau k f)
    (htau : 0≤tau) (htau2 : 2*tau<1/2) (hlam : 0<lam) :
    Tendsto (fun X : ℕ => qj X (fun m => qaU tau lam k f X m^2*
      q8 X (𝒩 (qb lam X) (2*qb lam X)) m))
      atTop (𝓝 (qmm lam k f)) := by
  have hh := qhF hBV (qci f) (qdh hf)
    htau htau2 hlam
  change Tendsto _ _ (𝓝 (qmm lam k f)) at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 2,(qbV hlam).eventually_ge_atTop k] with X hX hk
  exact (qev f hf (by linarith) hX hk).symm
theorem qdO {n : ℕ} (e : Equiv.Perm (Fin n)) {tau : ℝ}
    (f : (Fin n → ℝ) → ℝ) (hf : HasCompactSupport f) (hfs : ContDiff ℝ ∞ f)
    (hsupp : tsupport f ⊆ qe n tau) (hsym : ∀ y, f (y ∘ e)=f y)
    (hF : HasCompactSupport (fun v : EuclideanSpace ℝ (Fin (n+n)) =>
      (qa (tau+tau) (qi f f) v.ofLp:ℂ)))
    (hFs : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin (n+n)) =>
      (qa (tau+tau) (qi f f) v.ofLp:ℂ))) :
    qE (qq (qf (Fin (n+n)))
      (fun v => (qa (tau+tau) (qi f f) v.ofLp:ℂ)) hF hFs)
      (qx (qo e) 𝒝) = (q7 f:ℂ) := by
  rw [qfA]
  have he : (∫ y, qI (q3 (Fin (n+n)))
      (fun v : EuclideanSpace ℝ (Fin (n+n)) =>
        (qa (tau+tau) (qi f f) v.ofLp:ℂ)) (qaQ (qb9 e) y)
      ∂qD (Fin n)) =
      ∫ y, (f y^2:ℂ) ∂qD (Fin n) := by
    apply integral_congr_ae
    rw [qaO]
    filter_upwards [ae_restrict_mem (MeasurableSet.pi 𝕧 (fun _ _ => measurableSet_Ioi))] with y hy
    rw [qcl (tau+tau) (qi f f)
      (qn f f hf hf) (qs f f hfs hfs)
      (qU f f hsupp hsupp)]
    · rw [qdG,qa6,hsym,pow_two]
      simp only [𝒾]
    · intro i
      rw [qdG]
      cases i using Fin.addCases with
      | left i => simpa using (hy i (𝔐 i)).le
      | right i => simpa using (hy (e i) (𝔐 (e i))).le
  rw [he]
  simp_rw [←𝓶]
  rw [integral_complex_ofReal,qaO]
  congr 1
  unfold q7
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hfz : f y=0 := by
    by_contra hne
    exact hy (fun i _ => (hsupp (subset_tsupport f hne)).1 i)
  simp [hfz]
theorem qlQ {n d : ℕ} (f : (Fin n → ℝ) → ℝ) (g : (Fin d → ℝ) → ℝ) :
    q7 (qi f g)=q7 f*q7 g := by
  unfold q7
  rw [←(qcg n d).integral_comp
    (qbD n d).measurableEmbedding]
  simp only [qec,qa6,mul_pow]
  rw [Measure.volume_eq_prod]
  exact integral_prod_mul (fun x => f x^2) (fun y => g y^2)
noncomputable def qb1 {n : ℕ} (e : Equiv.Perm (Fin n)) (d : ℕ) : Equiv.Perm (Fin (n+d)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr e (Equiv.refl (Fin d))).trans finSumFinEquiv)
@[simp] theorem qkz {n d : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin n) :
    qb1 e d (i.castAdd d)=(e i).castAdd d := by
  simp [qb1]
@[simp] theorem qj2 {n d : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin d) :
    qb1 e d (i.natAdd n)=i.natAdd n := by
  simp [qb1]
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
theorem qj3 {n d : ℕ} (e : Equiv.Perm (Fin n))
    (f : (Fin n → ℝ) → ℝ) (g : (Fin d → ℝ) → ℝ)
    (hf : ∀ y,f (y ∘ e)=f y) (v : Fin (n+d) → ℝ) :
    qi f g (v ∘ qb1 e d)=qi f g v := by
  simp only [qi,𝓈,qkz,qj2]
  congr 1
  exact hf (fun i => v (i.castAdd d))
noncomputable def qbv {n : ℕ} {α : Type*} (a : Fin n → α) (d : ℕ) :
    Fin (n+d) → α ⊕ Fin d := Fin.append (Sum.inl ∘ a) Sum.inr
@[simp] theorem qfP {n d : ℕ} {α : Type*} (a : Fin n → α) (i : Fin n) :
    qbv a d (i.castAdd d)=Sum.inl (a i) := by simp [qbv]
@[simp] theorem qfj {n d : ℕ} {α : Type*} (a : Fin n → α) (i : Fin d) :
    qbv a d (i.natAdd n)=Sum.inr i := by simp [qbv]
theorem qgc {n : ℕ} {α : Type*} (a : Fin n → α) (d : ℕ)
    (ha : 𝒢                  a) : 𝒢                  (qbv a d) := by
  intro i j h
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [qfP,qfj,Sum.inl.injEq,Sum.inr.injEq,
      Sum.inl_ne_inr,Sum.inr_ne_inl] at h
  · exact congrArg (Fin.castAdd d) (ha h)
  · exact congrArg (Fin.natAdd n) h
theorem qll {n p : ℕ} {α : Type*} (a : Fin n → α) (b : Fin p → α)
    (d : ℕ) (hab : 𝒱 a≠𝒱 b) :
    𝒱 (qbv a d)≠𝒱 (qbv b d) := by
  intro he
  apply hab
  ext x
  have hh : ∀ {n : ℕ} (a : Fin n → α), Sum.inl x∈𝒱 (qbv a d) ↔ x∈𝒱 a := by
    intro n a
    constructor
    · rintro ⟨i,hi⟩
      cases i using Fin.addCases with
      | left i => exact ⟨i,by simpa using hi⟩
      | right i => simp at hi
    · rintro ⟨i,rfl⟩; exact ⟨i.castAdd d,by simp⟩
  rw [←hh a,←hh b,he]
noncomputable def qbn {n p : ℕ} (r : Setoid (Fin (n+p))) (d : ℕ) :
    Fin ((n+d)+(p+d)) → ℕ ⊕ Fin d :=
  Fin.append (qbv (fun i : Fin n => qp r (i.castAdd p)) d)
    (qbv (fun i : Fin p => qp r (i.natAdd n)) d)
noncomputable def qbz {n p : ℕ} (r : Setoid (Fin (n+p))) (d : ℕ) :
    Finset (Finset (Fin ((n+d)+(p+d)))) := by
  classical
  exact qx (qbn r d) (𝒝.image (qbn r d))
theorem qfQ {n d : ℕ} (i : Fin n) (j : Fin d) : i.castAdd d≠j.natAdd n := by
  intro h
  have hh := congrArg Fin.val h
  simp only [Fin.val_castAdd,Fin.val_natAdd] at hh
  have hi := i.isLt
  omega
theorem qi3 {n d : ℕ} (i : Fin d) (j : Fin n) : i.natAdd n≠j.castAdd d :=
  (qfQ j i).symm
theorem qkr {n d : ℕ} (e : Equiv.Perm (Fin n)) :
    qbz (n:=n) (p:=n) (qF e) d=
      qx (qo (qb1 e d)) 𝒝 := by
  classical
  have he := qfc (qbn (n:=n) (p:=n) (qF e) d)
    (qo (qb1 e d))
  have hh : ∀ i j, qbn (n:=n) (p:=n) (qF e) d i=qbn (n:=n) (p:=n) (qF e) d j ↔
      qo (qb1 e d) i=qo (qb1 e d) j := by
    intro i j
    have hr (i j : Fin (n+n)) : qp (qF e) i=qp (qF e) j ↔
        qo e i=qo e j := by
      change (Setoid.ker (qp (qF e))) i j ↔ _
      rw [qcG]
      rfl
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [qbn,Fin.append_left,Fin.append_right,qo] <;>
      rename_i i j <;> cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [qfP,qfj,qkz,qj2,
        Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,Fin.castAdd_inj,Fin.natAdd_inj,
        hr,qo,Fin.append_left,Fin.append_right,ļ,Equiv.apply_eq_iff_eq,
        qfQ,qi3]
  have he' : qbz (qF e) d=
      qx (qo (qb1 e d))
        (𝒝.image (qo (qb1 e d))) := by
    ext S
    simpa only [qbz,qH] using 𝔵.mp (he hh) S
  rw [he']
  congr 1
  ext i
  simp only [𝒯,𝒥,true_and,iff_true]
  exact ⟨i.castAdd (n+d),by simp [qo]⟩
noncomputable def qbL {n p d : ℕ} (f : (Fin n → ℝ) → ℝ)
    (g : (Fin p → ℝ) → ℝ) (w : (Fin d → ℝ) → ℝ) :
    (Fin ((n+d)+(p+d)) → ℝ) → ℝ := qi (qi f w) (qi g w)
theorem qaW {n p d : ℕ} (f : (Fin n → ℝ) → ℝ)
    (g : (Fin p → ℝ) → ℝ) (w : (Fin d → ℝ) → ℝ)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) (hw : HasCompactSupport w) :
    HasCompactSupport (qbL f g w) :=
  qn _ _ (qn f w hf hw) (qn g w hg hw)
theorem qcn {n p d : ℕ} (f : (Fin n → ℝ) → ℝ)
    (g : (Fin p → ℝ) → ℝ) (w : (Fin d → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (qbL f g w) :=
  qs _ _ (qs f w hf hw) (qs g w hg hw)
noncomputable def qa9 {n p d : ℕ} (tau sigma : ℝ)
    (f : (Fin n → ℝ) → ℝ) (g : (Fin p → ℝ) → ℝ) (w : (Fin d → ℝ) → ℝ)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) (hw : HasCompactSupport w)
    (hfs : ContDiff ℝ ∞ f) (hgs : ContDiff ℝ ∞ g) (hws : ContDiff ℝ ∞ w)
    (r : Setoid (Fin (n+p))) : ℂ :=
  qE (qq (qf (Fin ((n+d)+(p+d))))
    (fun v => (qa ((tau+sigma)+(tau+sigma)) (qbL f g w) v.ofLp:ℂ))
    (qaw _ (qac _ _ (qaW f g w hf hg hw)))
    (qaE _ (qak _ _
      (qaW f g w hf hg hw) (qcn f g w hfs hgs hws))))
      (qbz r d)
theorem qeL {n p d : ℕ} {tau sigma : ℝ}
    (f : (Fin n → ℝ) → ℝ) (g : (Fin p → ℝ) → ℝ) (w : (Fin d → ℝ) → ℝ)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) (hw : HasCompactSupport w)
    (hfs : ContDiff ℝ ∞ f) (hgs : ContDiff ℝ ∞ g) (hws : ContDiff ℝ ∞ w)
    (hsf : tsupport f⊆qe n tau) (hsg : tsupport g⊆qe p tau)
    (hsw : tsupport w⊆qe d sigma)
    (r : Setoid (Fin (n+p)))
    (hl : Setoid.comap (Fin.castAdd p) r=⊥) (hr : Setoid.comap (Fin.natAdd n) r=⊥)
    (hne : 𝒱 (fun i : Fin n => qp r (i.castAdd p))≠
      𝒱 (fun i : Fin p => qp r (i.natAdd n))) :
    qa9 tau sigma f g w hf hg hw hfs hgs hws r=0 := by
  unfold qa9
  convert qch (qi f w) (qi g w)
    (qn f w hf hw) (qn g w hg hw)
    (qs f w hfs hws) (qs g w hgs hws)
    (qU f w hsf hsw) (qU g w hsg hsw)
    (qbv _ d) (qbv _ d)
    (qgc _ d (qbb r hl))
    (qgc _ d (qa7 r hr))
    (qll _ _ d hne)
    (qaw _ (qac _ _ (qaW f g w hf hg hw)))
    (qaE _ (qak _ _ (qaW f g w hf hg hw)
      (qcn f g w hfs hgs hws))) using 1
  congr 2
  ext x
  simp only [qbz,qbn,qH]
theorem qks {n d : ℕ} {tau sigma : ℝ}
    (f : (Fin n → ℝ) → ℝ) (w : (Fin d → ℝ) → ℝ)
    (hf : HasCompactSupport f) (hw : HasCompactSupport w)
    (hfs : ContDiff ℝ ∞ f) (hws : ContDiff ℝ ∞ w)
    (hsf : tsupport f⊆qe n tau) (hsw : tsupport w⊆qe d sigma)
    (hsym : qat f) (e : Equiv.Perm (Fin n)) :
    qa9 tau sigma f f w hf hf hw hfs hfs hws (qF e)=
      (q7 f*q7 w:ℂ) := by
  unfold qa9
  rw [qkr]
  have hh := qdO (qb1 e d) (qi f w)
    (qn f w hf hw) (qs f w hfs hws)
    (qU f w hsf hsw) (qj3 e f w (fun y => hsym e y))
    (qaw _ (qac _ _ (qaW f f w hf hf hw)))
    (qaE _ (qak _ _ (qaW f f w hf hf hw)
      (qcn f f w hfs hfs hws)))
  rw [qlQ,𝒾] at hh
  convert hh using 1
  rfl
noncomputable def qal (s d h : ℕ) : Fin (s+d) → ℕ :=
  Fin.append (fun _ => h+1) (fun _ => 1)
theorem qmk {s d h : ℕ} (u : Fin s → Fin h) (v : Fin d → Fin h) :
    Fin.append u v∈qh (fun j => (qal s d h j:ℤ)) ↔
      u∈qh (fun _ => ((h+1:ℕ):ℤ)) ∧ v∈qh (fun _ => (1:ℤ)) := by
  classical
  simp only [qh,𝒞,𝒥,true_and]
  constructor
  · intro hu
    constructor
    · intro i j hij
      have he : qt (fun k => (qal s d h k:ℤ)) (Fin.append u v) (i.castAdd d)=
          qt (fun k => (qal s d h k:ℤ)) (Fin.append u v) (j.castAdd d) := by
        simpa [qt,qal] using hij
      exact Fin.castAdd_inj.mp (hu he)
    · intro i j hij
      have he : qt (fun k => (qal s d h k:ℤ)) (Fin.append u v) (i.natAdd s)=
          qt (fun k => (qal s d h k:ℤ)) (Fin.append u v) (j.natAdd s) := by
        simpa [qt,qal] using hij
      have he' := congrArg Fin.val (hu he)
      simp only [Fin.val_natAdd] at he'
      exact Fin.ext (Nat.add_left_cancel he')
  · rintro ⟨hu,hv⟩ i j hij
    cases i using Fin.addCases with
    | left i =>
      cases j using Fin.addCases with
      | left j =>
        congr 1
        apply hu
        simpa [qt,qal] using hij
      | right j =>
        have hi := (u i).isLt
        have hj := (v j).isLt
        simp only [qt,qal,Fin.append_left,Fin.append_right,𝓣,𝓯] at hij
        omega
    | right i =>
      cases j using Fin.addCases with
      | left j =>
        have hi := (v i).isLt
        have hj := (u j).isLt
        simp only [qt,qal,Fin.append_left,Fin.append_right,𝓣,𝓯] at hij
        omega
      | right j =>
        congr 1
        apply hv
        simpa [qt,qal] using hij
noncomputable def qmZ (s d h : ℕ) :
    ({u // u∈qh (s:=s) (h:=h) (fun _ => ((h+1:ℕ):ℤ))} ×
      {v // v∈qh (s:=d) (h:=h) (fun _ => (1:ℤ))}) ≃
    {u // u∈qh (s:=s+d) (h:=h) (fun j => (qal s d h j:ℤ))} where
  toFun t := ⟨Fin.append t.1.1 t.2.1,(qmk t.1.1 t.2.1).mpr ⟨t.1.2,t.2.2⟩⟩
  invFun v := by
    let v1 := fun i : Fin s => v.1 (i.castAdd d)
    let v2 := fun i : Fin d => v.1 (i.natAdd s)
    have he : Fin.append v1 v2=v.1 := by
      funext i
      cases i using Fin.addCases <;> simp [v1,v2]
    have hv : v1∈qh (fun _ => ((h+1:ℕ):ℤ)) ∧ v2∈qh (fun _ => (1:ℤ)) :=
      (qmk v1 v2).mp (he.symm ▸ v.2)
    exact (⟨v1,hv.1⟩,⟨v2,hv.2⟩)
  left_inv t := by
    apply Prod.ext <;> apply Subtype.ext <;> funext i <;> simp
  right_inv v := by
    apply Subtype.ext
    funext i
    cases i using Fin.addCases <;> simp
theorem qmE {s d h : ℕ} {K : Type*} [AddCommMonoid K]
    (F : (Fin (s+d) → Fin h) → K) :
    (∑ u∈qh (s:=s) (h:=h) (fun _ => ((h+1:ℕ):ℤ)),
      ∑ v∈qh (s:=d) (h:=h) (fun _ => (1:ℤ)),F (Fin.append u v))=
      ∑ w∈qh (s:=s+d) (h:=h) (fun j => (qal s d h j:ℤ)),F w := by
  classical
  conv_lhs => rw [←𝒿]; arg 2; ext u; rw [←𝒿]
  conv_rhs => rw [←𝒿]
  calc
    _ = ∑ t : {u // u∈qh (s:=s) (h:=h) (fun _ => ((h+1:ℕ):ℤ))} ×
      {v // v∈qh (s:=d) (h:=h) (fun _ => (1:ℤ))},F (Fin.append t.1.val t.2.val) :=
        (𝓪 _).symm
    _ = _ := 𝓚 (qmZ s d h) _ _ (fun _ => rfl)
theorem qkt {lam : ℝ} (hlam : 0<lam) (s d : ℕ) :
    ∀ᶠ X : ℕ in atTop,∀ j,qal s d (qb lam X) j≤2*qb lam X := by
  filter_upwards [qcA hlam] with X hX j
  cases j using Fin.addCases with
  | left j => simpa only [qal,Fin.append_left] using hX
  | right j => simp only [qal,Fin.append_right]; omega
noncomputable def qa3 {n p : ℕ} (r : Setoid (Fin (n+p))) (d : ℕ) :
    Fin ((n+d)+(p+d)) → Fin (𝒣 (Quotient r)+d) :=
  Fin.append
    (Fin.append (fun i : Fin n => (qaC r (i.castAdd p)).castAdd d) (Fin.natAdd _))
    (Fin.append (fun i : Fin p => (qaC r (i.natAdd n)).castAdd d) (Fin.natAdd _))
theorem qjx {n p : ℕ} (r : Setoid (Fin (n+p))) (d : ℕ) :
    𝓨 (qa3 r d) := by
  intro i
  cases i using Fin.addCases with
  | left i =>
    obtain ⟨j,hj⟩ := qbK r i
    cases j using Fin.addCases with
    | left j => exact ⟨(j.castAdd d).castAdd (p+d),by simp [qa3,hj]⟩
    | right j => exact ⟨(j.castAdd d).natAdd (n+d),by simp [qa3,hj]⟩
  | right i => exact ⟨(i.natAdd n).castAdd (p+d),by simp [qa3]⟩
noncomputable def qbZ {n p d h : ℕ} (b : Fin (n+p) → Fin h) (c : Fin d → Fin h) :
    Fin ((n+d)+(p+d)) → ℕ :=
  Fin.append
    (Fin.append (fun i : Fin n => h+1+(b (i.castAdd p):ℕ)) (fun i => 1+(c i:ℕ)))
    (Fin.append (fun i : Fin p => h+1+(b (i.natAdd n):ℕ)) (fun i => 1+(c i:ℕ)))
theorem qmx {n p d h : ℕ} (r : Setoid (Fin (n+p)))
    (b : {b // b∈qY (α:=Fin h) r}) (c : Fin d → Fin h) :
    qA (qa3 r d) (qal _ d h)
      (Fin.append (qa0 r h (h+1) b).val c)=qbZ b.val c := by
  funext i
  have hb := qbk r h (h+1) b
  cases i using Fin.addCases <;> rename_i i <;> cases i using Fin.addCases <;>
    simp only [qa3,qbZ,Fin.append_left,Fin.append_right,qA,
      qal,Fin.append_left,Fin.append_right]
  · exact congrFun hb _
  · exact congrFun hb _
theorem qj4 {n p d h X : ℕ} (r : Setoid (Fin (n+p)))
    (F : (Fin ((n+d)+(p+d)) → ℝ) → ℝ) :
    (∑ b∈qY (α:=Fin h) r,∑ c∈qh (s:=d) (h:=h) (fun _ => (1:ℤ)),
      (qj X (fun m => qd X F m (qbZ b c)):ℂ))=
    ∑ v∈qh (s:=𝒣 (Quotient r)+d) (h:=h)
      (fun j => (qal _ d h j:ℤ)),
      (qj X (fun m => qd X F m (qA (qa3 r d)
        (qal _ d h) v)):ℂ) := by
  classical
  rw [←qmE]
  conv_lhs => rw [←𝒿]
  conv_rhs => rw [←𝒿]
  apply 𝓚 (qa0 r h ((h+1:ℕ):ℤ))
  intro b
  apply 𝒡 rfl
  intro c _
  have he := qmx r b c
  convert congrArg (fun sh => (qj X (fun m => qd X F m sh):ℂ)) he.symm using 1
  norm_cast
theorem qj5 {n d : ℕ} {tau sigma : ℝ} (lam : ℝ)
    (f : (Fin n → ℝ) → ℝ) (hf : HasCompactSupport f) (hfs : ContDiff ℝ ∞ f)
    (hsf : tsupport f⊆qe n tau) (hsym : qat f)
    (w : (Fin d → ℝ) → ℝ) (hw : HasCompactSupport w) (hws : ContDiff ℝ ∞ w)
    (hsw : tsupport w⊆qe d sigma) :
    (∑ r : Setoid (Fin (n+n)),
      (ql (qc n) (qc n) r:ℂ)*
        ((lam:ℂ)^𝒣 (Quotient r)*qa9 tau sigma f f w hf hf hw hfs hfs hws r))=
      (qcI lam n*q7 f*q7 w:ℂ) := by
  classical
  let A := fun r : Setoid (Fin (n+n)) =>
      (ql (qc n) (qc n) r:ℂ)*
        ((lam:ℂ)^𝒣 (Quotient r)*qa9 tau sigma f f w hf hf hw hfs hfs hws r)
  have hz : ∀ r,r∉𝒱 (@qF n) → A r=0 := by
    intro r hr
    by_cases hl : Setoid.comap (Fin.castAdd n) r=⊥
    · by_cases hr' : Setoid.comap (Fin.natAdd n) r=⊥
      · have hne : 𝒱 (fun i : Fin n => qp r (i.castAdd n))≠
            𝒱 (fun i : Fin n => qp r (i.natAdd n)) := by
          intro he
          obtain ⟨e,rfl⟩ := qhP r hl hr' he
          exact hr ⟨e,rfl⟩
        simp only [A,qeL f f w hf hf hw hfs hfs hws hsf hsf hsw r hl hr' hne,mul_zero]
      · simp only [A,ql,qc,if_neg hr',mul_zero,𝒸,zero_mul]
    · simp only [A,ql,qc,if_neg hl,zero_mul,𝒸]
  have hv : ∀ e : Equiv.Perm (Fin n), A (qF e)=
      ((n.factorial:ℂ)⁻¹)^2*((lam:ℂ)^n*((q7 f:ℂ)*(q7 w:ℂ))) := by
    intro e
    simp only [A,ql,qhO,qhk,qc,
      ↓reduceIte,𝒾,𝔖,𝓀,
      qd0,qks f w hf hw hfs hws hsf hsw hsym e,𝒾,pow_two]
  have hh := qhl _ A hz hv
  change (∑ r,A r)=_
  rw [hh]
  have hn : (n.factorial:ℂ)≠0 := by exact_mod_cast n.factorial_ne_zero
  simp only [qcI,𝔁,𝓶,𝓀]
  field_simp
theorem qku {m n d : ℕ} (hmn : m≠n) {tau sigma : ℝ} (lam : ℝ)
    (f : (Fin m → ℝ) → ℝ) (g : (Fin n → ℝ) → ℝ)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hfs : ContDiff ℝ ∞ f) (hgs : ContDiff ℝ ∞ g)
    (hsf : tsupport f⊆qe m tau) (hsg : tsupport g⊆qe n tau)
    (w : (Fin d → ℝ) → ℝ) (hw : HasCompactSupport w) (hws : ContDiff ℝ ∞ w)
    (hsw : tsupport w⊆qe d sigma) :
    (∑ r : Setoid (Fin (m+n)),
      (ql (qc m) (qc n) r:ℂ)*
        ((lam:ℂ)^𝒣 (Quotient r)*qa9 tau sigma f g w hf hg hw hfs hgs hws r))=0 := by
  apply 𝔗
  intro r _
  by_cases hl : Setoid.comap (Fin.castAdd n) r=⊥
  · by_cases hr : Setoid.comap (Fin.natAdd m) r=⊥
    · have hne : 𝒱 (fun i : Fin m => qp r (i.castAdd n))≠
          𝒱 (fun i : Fin n => qp r (i.natAdd m)) := by
        intro he
        exact hmn (qgC _ _ (qbb r hl)
          (qa7 r hr) he)
      rw [qeL f g w hf hg hw hfs hgs hws hsf hsg hsw r hl hr hne,mul_zero,mul_zero]
    · simp only [ql,qc,if_neg hr,mul_zero,𝒸,zero_mul]
  · simp only [ql,qc,if_neg hl,zero_mul,𝒸]
theorem qlm {n p : ℕ} (r : Setoid (Fin (n+p))) (d : ℕ) :
    qJ (fun i => ((qa3 r d i).val:ℤ))=qbz r d := by
  classical
  have he : ∀ i j, (qa3 r d i).val=(qa3 r d j).val ↔
      qbn r d i=qbn r d j := by
    intro i j
    rw [Fin.val_inj]
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [qbn,qa3,Fin.append_left,Fin.append_right] <;>
      rename_i i j <;> cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [Fin.append_left,Fin.append_right,qfP,qfj,
        Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,Fin.castAdd_inj,Fin.natAdd_inj,
        qfQ,qi3,qp,qaC,Fin.val_inj]
  ext S
  simp only [qJ,qbz,qH,ĝ,he]
theorem ql6 {n p d : ℕ} {lam : ℝ} (hlam : 0<lam)
    (r : Setoid (Fin (n+p)))
    (F : (Fin ((n+(d+1))+(p+(d+1))) → ℝ) → ℝ) (rho : ℝ)
    (hrho : 0≤rho) (hrho1 : rho<1) (hbudget : qV F rho)
    (hF : HasCompactSupport (fun v : EuclideanSpace ℝ (Fin ((n+(d+1))+(p+(d+1)))) => (F v.ofLp:ℂ)))
    (hFs : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin ((n+(d+1))+(p+(d+1)))) => (F v.ofLp:ℂ)))
    (M : ℝ) (hM : 0≤M) (hbound : ∀ v, (∀ i,0≤v i) → |F v|≤M) :
    Tendsto (fun X : ℕ => ∑ b∈qY (α:=Fin (qb lam X)) r,
      ∑ c∈qh (s:=d+1) (h:=qb lam X) (fun _ => (1:ℤ)),
        (qj X (fun m => qd X F m (qbZ b c)):ℂ)) atTop
      (𝓝 ((lam:ℂ)^(𝒣 (Quotient r)+(d+1))*qE
        (qq (qf (Fin ((n+(d+1))+(p+(d+1)))))
          (fun v => (F v.ofLp:ℂ)) hF hFs) (qbz r (d+1)))) := by
  have hh := qes hlam (qa3 r (d+1))
    (qjx r (d+1)) (fun X => qal _ (d+1) (qb lam X))
    (qkt hlam _ (d+1)) F rho hrho hrho1 hbudget hF hFs M hM hbound
  convert hh using 1
  · funext X
    exact qj4 r F
  · congr 3
    exact (qlm (n:=n) (p:=p) r (d+1)).symm
noncomputable def qaP {d : ℕ} (X h : ℕ) (H : ℕ → ℝ)
    (W : (Fin d → ℝ) → ℝ) : ℝ :=
  qj X (fun m => ∑ c∈qh (s:=d) (h:=h) (fun _ => (1:ℤ)),
    H m * qd X W m (fun i => 1+(c i:ℕ))^2)
theorem qkv {d : ℕ} {α : Type*} (X h : ℕ) (S : Finset α)
    (H : α → ℕ → ℝ) (W : (Fin d → ℝ) → ℝ) :
    qaP X h (fun m => ∑ i∈S,H i m) W=∑ i∈S,qaP X h (H i) W := by
  unfold qaP
  simp only [𝓜,qaF]
  rw [𝓏]
theorem qln {n p d X h : ℕ} {tau sigma : ℝ} (hX : 2≤X)
    (f : (Fin n → ℝ) → ℝ) (g : (Fin p → ℝ) → ℝ) (w : (Fin d → ℝ) → ℝ)
    (hsf : tsupport f⊆qe n tau) (hsg : tsupport g⊆qe p tau)
    (hsw : tsupport w⊆qe d sigma)
    (M : ℕ) (b : Fin (n+p) → Fin h) (c : Fin d → Fin h) :
    qd X (qa ((tau+sigma)+(tau+sigma)) (qbL f g w)) M (qbZ b c)=
      qd X (qa tau f) M (fun i => h+1+(b (i.castAdd p):ℕ))*
      qd X (qa tau g) M (fun i => h+1+(b (i.natAdd n):ℕ))*
      qd X (qa sigma w) M (fun i => 1+(c i:ℕ))^2 := by
  unfold qbL qbZ
  rw [qbO _ _ (qU f w hsf hsw)
    (qU g w hsg hsw) hX,
    qbO f w hsf hsw hX,
    qbO g w hsg hsw hX]
  ring
theorem qlo {n p d X : ℕ} {tau sigma : ℝ} (hX : 2≤X) (h : ℕ)
    (f : (Fin n → ℝ) → ℝ) (g : (Fin p → ℝ) → ℝ) (w : (Fin d → ℝ) → ℝ)
    (hsf : tsupport f⊆qe n tau) (hsg : tsupport g⊆qe p tau)
    (hsw : tsupport w⊆qe d sigma)
    (k : Setoid (Fin n) → ℝ) (l : Setoid (Fin p) → ℝ) :
    (qaP X h (fun m => qu X h (h+1) (qa tau f) k m*
      qu X h (h+1) (qa tau g) l m) (qa sigma w):ℂ)=
      ∑ b : Fin (n+p) → Fin h,(ql k l (Setoid.ker b):ℂ)*
        ∑ c∈qh (s:=d) (h:=h) (fun _ => (1:ℤ)),
        (qj X (fun m => qd X (qa ((tau+sigma)+(tau+sigma))
          (qbL f g w)) m (qbZ b c)):ℂ) := by
  have he (m : ℕ) (c : Fin d → Fin h) :
      qu X h (h+1) (qa tau f) k m*
      qu X h (h+1) (qa tau g) l m*
      qd X (qa sigma w) m (fun i => 1+(c i:ℕ))^2=
      ∑ b : Fin (n+p) → Fin h,ql k l (Setoid.ker b)*
        qd X (qa ((tau+sigma)+(tau+sigma)) (qbL f g w)) m (qbZ b c) := by
    simp only [qu,𝓜,𝒦]
    rw [𝓏,←𝔏]
    apply 𝔌 (Fin.appendEquiv n p)
    · intro bc; simp
    intro bc _
    rw [show (Fin.appendEquiv n p) bc=Fin.append bc.1 bc.2 from rfl,
      qln hX f g w hsf hsg hsw]
    simp only [ql,qhi,qgn,Fin.append_left,Fin.append_right]
    ring
  unfold qaP
  simp only [he,qaF,qbx,𝓇,𝒾]
  rw [𝓏]
  apply 𝒡 rfl
  intro b _
  rw [𝒦]
theorem ql7 {n p d : ℕ} {lam : ℝ} (hlam : 0<lam)
    (F : (Fin ((n+(d+1))+(p+(d+1))) → ℝ) → ℝ) (rho : ℝ)
    (hrho : 0≤rho) (hrho1 : rho<1) (hbudget : qV F rho)
    (hF : HasCompactSupport (fun v : EuclideanSpace ℝ (Fin ((n+(d+1))+(p+(d+1)))) => (F v.ofLp:ℂ)))
    (hFs : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin ((n+(d+1))+(p+(d+1)))) => (F v.ofLp:ℂ)))
    (M : ℝ) (hM : 0≤M) (hbound : ∀ v, (∀ i,0≤v i) → |F v|≤M)
    (k : Setoid (Fin (n+p)) → ℝ) :
    Tendsto (fun X : ℕ => ∑ b : Fin (n+p) → Fin (qb lam X),(k (Setoid.ker b):ℂ)*
      ∑ c∈qh (s:=d+1) (h:=qb lam X) (fun _ => (1:ℤ)),
        (qj X (fun m => qd X F m (qbZ b c)):ℂ)) atTop
      (𝓝 (∑ r : Setoid (Fin (n+p)),(k r:ℂ)*((lam:ℂ)^(𝒣 (Quotient r)+(d+1))*qE
        (qq (qf (Fin ((n+(d+1))+(p+(d+1)))))
          (fun v => (F v.ofLp:ℂ)) hF hFs) (qbz r (d+1))))) := by
  have hh := tendsto_finsetSum 𝒝 (fun r _ =>
    (ql6 hlam r F rho hrho hrho1 hbudget hF hFs M hM hbound).const_mul (k r:ℂ))
  apply hh.congr'
  exact Eventually.of_forall fun X => by
    dsimp only
    calc
      (∑ r : Setoid (Fin (n+p)),(k r:ℂ)*∑ b∈qY (α:=Fin (qb lam X)) r,
        ∑ c∈qh (s:=d+1) (h:=qb lam X) (fun _ => (1:ℤ)),
          (qj X (fun m => qd X F m (qbZ b c)):ℂ)) =
        ∑ r : Setoid (Fin (n+p)),∑ b∈qY (α:=Fin (qb lam X)) r,
          (k (Setoid.ker b):ℂ)*∑ c∈qh (s:=d+1) (h:=qb lam X) (fun _ => (1:ℤ)),
          (qj X (fun m => qd X F m (qbZ b c)):ℂ) := by
        apply 𝒡 rfl
        intro r _
        rw [𝒦]
        apply 𝒡 rfl
        intro b hb
        rw [(qcv r b).mp hb]
      _ = _ := qhh _
    apply 𝒡 (by ext b; simp)
    intro b _
    rfl
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
theorem qee {n p d : ℕ} {tau sigma lam : ℝ}
    (htau : 0≤tau) (hsigma : 0 ≤ sigma) (hbudget : 2*(tau+sigma)<1) (hlam : 0<lam)
    (f : (Fin n → ℝ) → ℝ) (g : (Fin p → ℝ) → ℝ)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hfs : ContDiff ℝ ∞ f) (hgs : ContDiff ℝ ∞ g)
    (hsf : tsupport f⊆qe n tau) (hsg : tsupport g⊆qe p tau)
    (w : (Fin (d+1) → ℝ) → ℝ) (hw : HasCompactSupport w) (hws : ContDiff ℝ ∞ w)
    (hsw : tsupport w⊆qe (d+1) sigma) :
    Tendsto (fun X : ℕ => (qaP X (qb lam X) (fun m =>
      qu X (qb lam X) (qb lam X+1) (qa tau f) (qc n) m*
      qu X (qb lam X) (qb lam X+1) (qa tau g) (qc p) m)
      (qa sigma w):ℂ)) atTop
      (𝓝 ((lam:ℂ)^(d+1)*∑ r : Setoid (Fin (n+p)),
        (ql (qc n) (qc p) r:ℂ)*
        ((lam:ℂ)^𝒣 (Quotient r)*qa9 tau sigma f g w hf hg hw hfs hgs hws r))) := by
  let P := qbL f g w
  have hPc : HasCompactSupport P := qaW f g w hf hg hw
  have hPs : ContDiff ℝ ∞ P := qcn f g w hfs hgs hws
  have hPb : tsupport P⊆qe _ ((tau+sigma)+(tau+sigma)) :=
    qU _ _ (qU f w hsf hsw) (qU g w hsg hsw)
  let F := qa ((tau+sigma)+(tau+sigma)) P
  have hFc := qac ((tau+sigma)+(tau+sigma)) P hPc
  have hFs := qak ((tau+sigma)+(tau+sigma)) P hPc hPs
  obtain ⟨M,hMb⟩ := hFs.continuous.bounded_above_of_compact_support hFc
  have hh := ql7 (n:=n) (p:=p) (d:=d) hlam F ((tau+sigma)+(tau+sigma))
    (by positivity) (by linarith) (qaV _ P hPb)
    (qaw F hFc) (qaE F hFs)
    (max 0 M) (le_max_left _ _) (fun v _ => by simpa only [𝒬] using (hMb v).trans (le_max_right 0 M))
    (ql (qc n) (qc p))
  have he : (∑ r : Setoid (Fin (n+p)),
      (ql (qc n) (qc p) r:ℂ)*
        ((lam:ℂ)^(𝒣 (Quotient r)+(d+1))*qa9 tau sigma f g w hf hg hw hfs hgs hws r)) =
      (lam:ℂ)^(d+1)*∑ r : Setoid (Fin (n+p)),
      (ql (qc n) (qc p) r:ℂ)*
        ((lam:ℂ)^𝒣 (Quotient r)*qa9 tau sigma f g w hf hg hw hfs hgs hws r) := by
    rw [𝒦]
    apply 𝒡 rfl
    intro r _
    rw [pow_add]
    ring
  change Tendsto _ _ (𝓝 (∑ r : Setoid (Fin (n+p)),
      (ql (qc n) (qc p) r:ℂ)*
        ((lam:ℂ)^(𝒣 (Quotient r)+(d+1))*qa9 tau sigma f g w hf hg hw hfs hgs hws r))) at hh
  rw [he] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 2] with X hX
  exact (qlo hX _ f g w hsf hsg hsw _ _).symm
theorem qhG {n d : ℕ} {tau sigma lam : ℝ}
    (htau : 0≤tau) (hsigma : 0 ≤ sigma) (hbudget : 2*(tau+sigma)<1) (hlam : 0<lam)
    (f : (Fin n → ℝ) → ℝ) (hf : HasCompactSupport f) (hfs : ContDiff ℝ ∞ f)
    (hsf : tsupport f⊆qe n tau) (hsym : qat f)
    (w : (Fin (d+1) → ℝ) → ℝ) (hw : HasCompactSupport w) (hws : ContDiff ℝ ∞ w)
    (hsw : tsupport w⊆qe (d+1) sigma) :
    Tendsto (fun X : ℕ => qaP X (qb lam X) (fun m =>
      qu X (qb lam X) (qb lam X+1) (qa tau f) (qc n) m^2)
      (qa sigma w)) atTop
      (𝓝 (lam^(d+1)*qcI lam n*q7 f*q7 w)) := by
  have hh := qee htau hsigma hbudget hlam f f hf hf hfs hfs hsf hsf w hw hws hsw
  rw [qj5 lam f hf hfs hsf hsym w hw hws hsw] at hh
  have hh' := 𝓫.continuousAt.tendsto.comp hh
  simpa [𝒷,←𝓶,𝓽,←pow_two,mul_assoc] using hh'
theorem qh9 {n p d : ℕ} (hnp : n≠p) {tau sigma lam : ℝ}
    (htau : 0≤tau) (hsigma : 0 ≤ sigma) (hbudget : 2*(tau+sigma)<1) (hlam : 0<lam)
    (f : (Fin n → ℝ) → ℝ) (g : (Fin p → ℝ) → ℝ)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hfs : ContDiff ℝ ∞ f) (hgs : ContDiff ℝ ∞ g)
    (hsf : tsupport f⊆qe n tau) (hsg : tsupport g⊆qe p tau)
    (w : (Fin (d+1) → ℝ) → ℝ) (hw : HasCompactSupport w) (hws : ContDiff ℝ ∞ w)
    (hsw : tsupport w⊆qe (d+1) sigma) :
    Tendsto (fun X : ℕ => qaP X (qb lam X) (fun m =>
      qu X (qb lam X) (qb lam X+1) (qa tau f) (qc n) m*
      qu X (qb lam X) (qb lam X+1) (qa tau g) (qc p) m)
      (qa sigma w)) atTop (𝓝 0) := by
  have hh := qee htau hsigma hbudget hlam f g hf hg hfs hgs hsf hsg w hw hws hsw
  rw [qku hnp lam f g hf hg hfs hgs hsf hsg w hw hws hsw,mul_zero] at hh
  exact 𝓫.continuousAt.tendsto.comp hh
theorem qjy {tau sigma lam : ℝ} {k d : ℕ}
    (f : (j : ℕ) → (Fin j → ℝ) → ℝ) (hf : qL tau k f)
    (htau : 0≤tau) (hsigma : 0 ≤ sigma) (hbudget : 2*(tau+sigma)<1) (hlam : 0<lam)
    (w : (Fin (d+1) → ℝ) → ℝ) (hw : HasCompactSupport w) (hws : ContDiff ℝ ∞ w)
    (hsw : tsupport w⊆qe (d+1) sigma) :
    Tendsto (fun X : ℕ => qaP X (qb lam X) (fun m => qb0 tau lam k f X m^2)
      (qa sigma w)) atTop (𝓝 (lam^(d+1)*q7 w*qcp lam k f)) := by
  classical
  let H := fun (j : Fin (k+1)) X m => qu X (qb lam X) (qb lam X+1)
       (qa tau (f j)) (qc j) m
  have hp (i j : Fin (k+1)) :
      Tendsto (fun X : ℕ => qaP X (qb lam X) (fun m => H i X m*H j X m)
        (qa sigma w)) atTop
        (𝓝 (if i=j then lam^(d+1)*qcI lam i*q7 (f i)*q7 w else 0)) := by
    have hfi := hf.2.1 i (by omega : (i:ℕ)≤k)
    have hfj := hf.2.1 j (by omega : (j:ℕ)≤k)
    by_cases hij : i=j
    · subst j
      simp only [↓reduceIte]
      simpa only [H,pow_two] using qhG htau hsigma hbudget hlam
        (f i) hfi.2.1 hfi.1 hfi.2.2.1 hfi.2.2.2 w hw hws hsw
    · simp only [if_neg hij]
      have hne : (i:ℕ)≠(j:ℕ) := fun h => hij (Fin.ext h)
      exact qh9 hne htau hsigma hbudget hlam
        (f i) (f j) hfi.2.1 hfj.2.1 hfi.1 hfj.1 hfi.2.2.1 hfj.2.2.1 w hw hws hsw
  have hs := tendsto_finsetSum 𝒝 fun i _ =>
    tendsto_finsetSum 𝒝 fun j _ => hp i j
  have he (X : ℕ) : qaP X (qb lam X) (fun m => qb0 tau lam k f X m^2)
      (qa sigma w)=
      ∑ i : Fin (k+1),∑ j : Fin (k+1),qaP X (qb lam X) (fun m => H i X m*H j X m)
        (qa sigma w) := by
    unfold qb0
    simp only [pow_two,𝔂,qkv]
    rfl
  simp only [𝕡,𝒥,↓reduceIte] at hs
  have hv : (∑ i : Fin (k+1),lam^(d+1)*qcI lam i*q7 (f i)*q7 w)=
      lam^(d+1)*q7 w*qcp lam k f := by
    have he : ∀ i : Fin (k+1),lam^(d+1)*qcI lam i*q7 (f i)*q7 w=
        (lam^(d+1)*q7 w)*(qcI lam i*q7 (f i)) := fun _ => by ring
    simp only [he,←𝒦]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun j : ℕ => qcI lam j*q7 (f j)) (k+1)
  rw [hv] at hs
  exact hs.congr' (Eventually.of_forall fun X => (he X).symm)
theorem qlM {h : ℕ} (b : Fin 2 → Fin h) :
    b∈qh (fun _ => (1:ℤ)) ↔ b 0≠b 1 := by
  simp only [qh,𝒞,𝒥,true_and]
  constructor
  · intro hb he
    have hh : qt (fun _ => (1:ℤ)) b 0=qt (fun _ => (1:ℤ)) b 1 := by simp only [qt,he]
    have hi := hb hh
    exact (by decide : (0:Fin 2)≠1) hi
  · intro hb i j hij
    have he : b i=b j := by
      apply Fin.ext
      exact_mod_cast (add_left_cancel (show (1:ℤ)+(b i:ℤ)=1+(b j:ℤ) from hij))
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hb he)
    · exact False.elim (hb he.symm)
    · rfl
theorem qlN {h : ℕ} (F : Fin h → Fin h → ℝ) :
    (∑ v∈qh (s:=2) (h:=h) (fun _ => (1:ℤ)),F (v 0) (v 1))=
      ∑ b : Fin h,∑ c : Fin h,if b≠c then F b c else 0 := by
  classical
  have he : qh (s:=2) (h:=h) (fun _ => (1:ℤ))=𝒝.filter (fun b => b 0≠b 1) := by
    ext b
    simp only [qlM,𝒞,𝒥,true_and]
  rw [he,𝒹]
  calc
    _ = ∑ bc : Fin h × Fin h, if bc.1≠bc.2 then F bc.1 bc.2 else 0 := 𝓚 (finTwoArrowEquiv (Fin h)) _ _ (fun _ => rfl)
    _ = _ := 𝓪 _
theorem qml (h : ℕ) (F : ℕ → ℝ) :
    (∑ b∈𝒩 0 h,F b)=∑ b : Fin h,F (1+b) := by
  have he : 𝒩 0 h=𝕍 1 (h+1) := by
    ext b
    simp only [𝒰,𝔀]
    omega
  rw [he,𝔱]
  simp only [𝕪,Finset.sum_range]
theorem qlp (h : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ b∈𝒩 0 h,∑ c∈(𝒩 0 h).erase b,F b c)=
      ∑ b : Fin h,∑ c : Fin h,if b≠c then F (1+b) (1+c) else 0 := by
  classical
  have he (b : ℕ) : (∑ c∈(𝒩 0 h).erase b,F b c)=
      ∑ c∈𝒩 0 h,if b≠c then F b c else 0 := by
    rw [←Finset.filter_ne,𝒹]
  simp_rw [he,qml]
  apply 𝒡 rfl
  intro b _
  apply 𝒡 rfl
  intro c _
  congr 1
  simp only [ne_eq,Nat.add_left_cancel_iff,Fin.val_inj]
theorem qi1 {tau : ℝ} {X : ℕ} (hX : 2≤X) (h : ℕ)
    (H : ℕ → ℝ) (g : (Fin 1 → ℝ) → ℝ)
    (hgs : tsupport g⊆qe 1 tau) :
    qaP X h H (qa (tau+tau) (qi g g))=
      ∑ b∈𝒩 0 h,∑ c∈(𝒩 0 h).erase b,
        qj X (fun m => H m*qd X (qa tau g) m (fun _ => b)^2*
          qd X (qa tau g) m (fun _ => c)^2) := by
  classical
  have hd (m : ℕ) (v : Fin 2 → Fin h) :
      qd X (qa (tau+tau) (qi g g)) m (fun i => 1+(v i:ℕ))=
        qd X (qa tau g) m (fun _ => 1+(v 0:ℕ))*
        qd X (qa tau g) m (fun _ => 1+(v 1:ℕ)) := by
    convert qbO g g hgs hgs hX m
      (fun _ => 1+(v 0:ℕ)) (fun _ => 1+(v 1:ℕ)) using 1
    congr 1
    funext i
    fin_cases i <;> rfl
  unfold qaP
  simp_rw [hd,mul_pow,←mul_assoc]
  rw [qaF]
  rw [qlN (fun b c : Fin h => qj X (fun m =>
    H m*qd X (qa tau g) m (fun _ => 1+(b:ℕ))^2*
      qd X (qa tau g) m (fun _ => 1+(c:ℕ))^2)),
    qlp]
theorem qgq {tau lam : ℝ} {k : ℕ}
    (f : (j : ℕ) → (Fin j → ℝ) → ℝ) (hf : qL tau k f)
    (htau : 0≤tau) (hbudget : 6*tau<1) (hlam : 0<lam)
    (g : (Fin 1 → ℝ) → ℝ) (hgc : HasCompactSupport g) (hgs : ContDiff ℝ ∞ g)
    (hgt : tsupport g⊆qe 1 tau) :
    Tendsto (fun X : ℕ => qaP X (qb lam X)
      (fun m => qaU tau lam k f X m^2)
      (qa (tau+tau) (qi g g)))
      atTop (𝓝 (lam^2*q7 g^2*qcp lam k f)) := by
  have hh := qjy f hf htau (by linarith : 0≤tau+tau)
    (by linarith : 2*(tau+(tau+tau))<1) hlam (d:=1) (qi g g)
    (qn g g hgc hgc) (qs g g hgs hgs)
    (qU g g hgt hgt)
  rw [qlQ,←pow_two] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 2] with X hX
  simp only [qcP f hf hX]
theorem qho (hBV : qN) {tau lam : ℝ} {k : ℕ}
    (f : (j : ℕ) → (Fin j → ℝ) → ℝ) (hf : qL tau k f)
    (htau : 0≤tau) (hbudget : 6*tau<1) (hlam : 0<lam)
    (hw : 0<qcp lam k f)
    (g : (Fin 1 → ℝ) → ℝ) (hgc : HasCompactSupport g) (hgs : ContDiff ℝ ∞ g)
    (hgt : tsupport g⊆qe 1 tau) (hg0 : qa tau g 0=1) :
    ∀ᶠ X : ℕ in atTop,
      qj X (fun m => qaU tau lam k f X m^2*
        q8 X (𝒩 0 (qb lam X)) m^2)≤
      (lam+lam^2*q7 g^2+1)*qcp lam k f := by
  let q := fun X : ℕ => 𝒜 (2*X+2*qb lam X)/𝒜 X
  let Z := qaU tau lam k f
  let E := fun X : ℕ => qaP X (qb lam X) (fun m => Z X m^2)
    (qa (tau+tau) (qi g g))
  have hlim := ((qet hlam.le).mul
    (qcw hBV f hf htau (by linarith) hlam)).add
    (((qet hlam.le).pow 2).mul
      (qgq f hf htau hbudget hlam g hgc hgs hgt))
  simp only [one_mul,one_pow] at hlim
  have hlim' : Tendsto (fun X : ℕ => q X*qj X (fun m => Z X m^2*
      q8 X (𝒩 0 (qb lam X)) m)+q X^2*E X)
      atTop (𝓝 ((lam+lam^2*q7 g^2)*qcp lam k f)) := by
    convert hlim using 1
    congr 1
    ring
  have hstrict : (lam+lam^2*q7 g^2)*qcp lam k f<
      (lam+lam^2*q7 g^2+1)*qcp lam k f := by nlinarith
  have hu := hlim'.eventually_lt_const hstrict
  filter_upwards [eventually_ge_atTop 2,hu] with X hX hU
  apply le_trans _ hU.le
  have hh := qf7 (X:=X) (Y:=2*X+2*qb lam X)
    hX (by omega) (𝒩 0 (qb lam X))
    (by intro m hm b hb; have := 𝒰.mp hm; have := 𝒰.mp hb; omega)
    (by intro m hm b hb; have := 𝒰.mp hm; have := 𝒰.mp hb; omega)
    (fun m => Z X m^2) (fun _ _ => sq_nonneg _) (qa tau g)
    (by linarith : tau<1) (qaV tau g hgt) hg0
  rw [←qi1 hX (qb lam X) (fun m => Z X m^2) g hgt] at hh
  simpa only [𝓣,𝔃,𝖁,q,E] using hh
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
noncomputable def qmF (T : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n≤T then f n else 0,by simp⟩
@[simp] theorem qm5 (T n : ℕ) (f : ArithmeticFunction ℝ) :
    qmF T f n=if n≤T then f n else 0 := rfl
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
noncomputable def qmn (x : ℝ) : ℂ := 𝒴 (𝓛*(2*Real.pi*x:ℝ))
@[simp] theorem qng : qmn 0=1 := by simp [qmn]
@[simp] theorem qnh (x : ℝ) : ‖qmn x‖=1 := by simp [qmn,𝔋               ]
@[simp] theorem qni (m : ℤ) : qmn m=1 := by
  unfold qmn
  have he : 𝓛 * ((2*Real.pi*(m:ℝ):ℝ):ℂ)=(m:ℂ)*(2*Real.pi*𝓛) := by
    push_cast
    ring
  rw [he,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
noncomputable def qaR {q : ℕ} (X : ℕ) (f : ArithmeticFunction ℝ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n∈𝒶 1 X,(f n:ℂ)*χ (n:ZMod q)
@[simp] theorem qm0 {q : ℕ} (X : ℕ)
    (f g : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    qaR X (f+g) χ=qaR X f χ+qaR X g χ := by
  simp [qaR,Ę,add_mul,𝒺]
@[simp] theorem qm1 {q : ℕ} (X : ℕ)
    (f g : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    qaR X (f-g) χ=qaR X f χ-qaR X g χ := by
  unfold qaR
  rw [←𝓆]
  apply 𝒡 rfl
  intro n _
  change ((f n-g n:ℝ):ℂ)*χ (n:ZMod q)=_
  push_cast
  ring
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
open Complex Filter Topology
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
open Complex Filter Topology
open Complex Filter Topology Set MeasureTheory Asymptotics
open Finset
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
open Complex Filter Topology
open Complex Filter Topology Set MeasureTheory Asymptotics
open Finset
open Complex Filter Topology Finset
open scoped ComplexOrder in
open scoped ComplexOrder in
open scoped ComplexOrder in
open Complex Filter Topology Finset Set MeasureTheory
open Complex Finset ArithmeticFunction
open scoped ComplexOrder
def qd3 (p : ℕ) (f g : ArithmeticFunction ℂ) : Prop :=
  ∀ k : ℕ, f (p^k) = g (p^k)
lemma qd3.refl (p : ℕ) (f : ArithmeticFunction ℂ) : qd3 p f f := fun _ => rfl
lemma qd3.mul {p : ℕ} (hp : p.Prime) {f f' g g' : ArithmeticFunction ℂ}
    (hf : qd3 p f f') (hg : qd3 p g g') : qd3 p (f*g) (f'*g') := by
  intro k
  simp only [Ĕ]
  apply 𝒡 rfl
  intro x hx
  obtain ⟨i,hi,hxi⟩ := (Ċ hp).mp (𝓭.mp
    (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).1
  obtain ⟨j,hj,hxj⟩ := (Ċ hp).mp (𝓭.mp
    (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).1
  rw [hxi,hxj,hf,hg]
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
open scoped ComplexOrder in
end
section
open Complex Finset ArithmeticFunction
end
section
open Complex Filter Topology Set MeasureTheory Finset
open scoped ComplexOrder in
end
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset
end
open Complex Filter Topology Finset
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Complex Filter Topology
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Complex Filter Topology
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Complex Real Set MeasureTheory Filter Topology
open Complex Filter Topology
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Complex Real Set MeasureTheory Filter Topology
open Complex Filter Topology
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Complex Real Set MeasureTheory Filter Topology
open Complex Filter Topology
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
end LargePrimeGaps
end OAI
open Filter OAI.LargePrimeGaps
open scoped Classical
theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro hBV prof C hC
  let tau : ℝ := 1/8
  let lam : ℝ := C+1
  have htau : 0<tau := by norm_num [tau]
  have hlam : 0<lam := by dsimp [lam]; linarith
  obtain ⟨g,hgs,hgc,hgt,_hgb,_hGc,_hGcompact,hg0⟩ := qkn htau
  let D := lam+lam^2*q7 g^2+1
  have hD : 0<D := by dsimp [D]; positivity
  let eps := lam^2/(16*D)
  have heps : 0<eps := by dsimp [eps]; positivity
  obtain ⟨k,f,hf,_hf0,hw,hv⟩ := prof lam tau eps hlam htau heps
  let w := qcp lam k f
  have hw' : 0<w := hw
  let a := lam*w/2
  let K := D*w
  let b := 2*(eps*w)
  have ha : 0<a := by dsimp [a]; positivity
  have hK : 0<K := mul_pos hD hw'
  have hab : a^2/K=4*(eps*w) := by
    dsimp [a,K,eps]
    field_simp
    ring
  have hb : b<a^2/K := by
    rw [hab]
    dsimp [b]
    nlinarith [mul_pos heps hw']
  obtain ⟨M,hM,hfourth⟩ := qh4 f hf htau.le
    (by norm_num [tau] : 4*tau<1) hlam
  let delta := (a^2/K-b)^2/M
  refine ⟨delta, div_pos (sq_pos_of_pos (sub_pos.mpr hb)) hM, ?_⟩
  have aux
    (W : ℕ → ℕ → ℝ) (a K b M : ℝ)
    (ha : 0<a) (hK : 0<K) (hM : 0<M) (hb : b<a^2/K)
    (hw : ∀ᶠ X : ℕ in atTop, ∀ m ∈ 𝒩 X (2*X), 0≤W X m)
    (hfirst : ∀ᶠ X : ℕ in atTop,
      a≤qj X (fun m => W X m*q8 X (𝒩 0 (qb (C+1) X)) m))
    (hdetect : ∀ᶠ X : ℕ in atTop,
      qj X (fun m => W X m*q8 X (𝒩 0 (qb (C+1) X)) m^2)≤K)
    (hsuppress : ∀ᶠ X : ℕ in atTop,
      qj X (fun m => W X m*q8 X
        (𝒩 (qb (C+1) X) (2*qb (C+1) X)) m)≤b)
    (hsecond : ∀ᶠ X : ℕ in atTop, qj X (fun m => W X m^2)≤M) :
      ∀ᶠ X : ℕ in atTop, ((a^2/K-b)^2/M)*(X:ℝ)≤((qi4 X (qb (C+1) X)).card:ℝ) := by
    filter_upwards [eventually_ge_atTop 2,hw,hfirst,hdetect,hsuppress,hsecond]
      with X hX hW hF hD hS hQ
    exact qib hX (W X) a K b M ha hK hM hb hW hF hD hS hQ
  refine aux
    (fun X m => qaU tau lam k f X m^2) a K b M ha hK hM hb ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun _ _ _ => sq_nonneg _
  · have hlim := qcw hBV f hf htau.le
      (by norm_num [tau] : 2*tau<1/2) hlam
    have hlt : a<lam*qcp lam k f := by
      change lam*w/2<lam*w
      nlinarith [mul_pos hlam hw']
    exact Eventually.mono ((tendsto_order.mp hlim).1 a hlt) fun _ h => h.le
  · exact qho hBV f hf htau.le
      (by norm_num [tau] : 6*tau<1) hlam hw g hgc hgs hgt hg0
  · have hlim := qeU hBV f hf htau.le
      (by norm_num [tau] : 2*tau<1/2) hlam
    have hV : qmm lam k f≤eps*w := (div_le_iff₀ hw).mp hv
    have hlt : qmm lam k f<b := by
      dsimp [b]
      nlinarith [mul_pos heps hw']
    exact Eventually.mono ((tendsto_order.mp hlim).2 b hlt) fun _ h => h.le
  · filter_upwards [hfourth] with X hX
    simpa only [←pow_mul] using hX

