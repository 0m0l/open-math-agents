import OMAReductions.R_Erdos448_erdos_448_variants_hall_tenenbaum_upper_bound_R1
import Mathlib
open Complex renaming norm_real → 𝓒,normSq_eq_norm_sq → 𝓗,cpow_def_of_ne_zero → 𝓲,ofReal_sub → 𝓵,ofReal_one → 𝓶,ofReal_log → 𝔐,norm_natCast_cpow_of_pos → 𝔒,log → 𝔙,exp → 𝔚,ofReal_natCast → 𝔱,one_cpow → 𝕡,exp_re → 𝕧,real_smul → 𝖈,ofReal_re → 𝖉,ofReal_inv → 𝖊,ofReal_im → 𝖋,ofReal_cpow → 𝖌,norm_natCast → 𝖍,norm_cpow_eq_rpow_re_of_pos → 𝖎,normSq_sub → 𝖏,normSq_add → 𝖐,neg_re → 𝖑,neg_im → 𝖒,natCast_mul_natCast_cpow → 𝖓,mul_re → 𝖔,mul_im → 𝖕,cpow_one → 𝖖,cpow_add → 𝖗,continuous_ofReal → 𝖘,add_re → 𝖙,add_im → 𝖚,abs_im_le_norm → 𝖛,I_re → 𝖜,I_im → 𝖝
open Filter renaming eventually_map → 𝔸
open Finset renaming mem_filter → 𝒩,sum_le_sum_of_subset_of_nonneg → 𝒰,range → 𝒱,sum_le_sum → 𝒲,mul_sum → 𝒶,sum_congr → 𝒽,mem_image → 𝒾,prod_nonneg → 𝒿,mem_powerset → 𝓃,mem_Icc → 𝓇,card_le_card → 𝓉,sum_image → 𝓊,Icc → 𝓋,prod_div_distrib → 𝓠,sum_filter → 𝓦,prod_congr → 𝓧,mem_sigma → 𝓫,mem_range → 𝓬,card_image_le → 𝓭,mem_product → 𝓸,sum_const → 𝓾,sum_add_distrib → 𝔀,mem_union_right → 𝔁,sum_comm → 𝔃,mem_union_left → 𝔅,card_union_le → 𝔊,prod_one_add → 𝔍,Ico → 𝔑,sum_nonneg → 𝔓,prod_const → 𝔔,mem_erase → 𝔜,prod_pos → 𝔡,sum_mul → 𝔦,le_sup → 𝔫,mem_image_of_mem → 𝔰,sum_sub_distrib → 𝔳,dvd_prod_of_mem → 𝔴,sum_range_succ → 𝔶,card_singleton → 𝔷,card → 𝕀,single_le_sum → 𝕂,filter_subset → 𝕃,disjoint_left → 𝕄,notMem_erase → 𝕍,induction_on → 𝕎,prod_subset → 𝕓,prod_filter → 𝕔,prod_attach → 𝕕,mem_biUnion → 𝕖,image_image → 𝕗,image_congr → 𝕘,sum_sigma → 𝕢,mem_inter → 𝕣,card_pos → 𝕦,mem_Ico → 𝕬,union_sdiff_of_subset → 𝖞,sup_mem_of_nonempty → 𝖟,sup_empty → Ā,sum_union_inter → ā,sum_sigma' → Ă,sum_sdiff → ă,sum_insert → Ą,sum_empty → ą,sum_Ico_eq_sum_range → Ć,sdiff_union_inter → ć,range_mono → Ĉ,prod_union → ĉ,prod_sum → Ċ,prod_singleton → ċ,prod_map → Č,prod_le_prod_of_subset_of_le_one → č,prod_le_prod → Ď,prod_le_one → ď,prod_filter_mul_prod_filter_not → Đ,prod_eq_zero → đ,prod_dvd_prod_of_subset → Ē,not_nonempty_iff_eq_empty → ē,mul_prod_erase → Ĕ,mul_def → ĕ,mem_union → Ė,mem_subtype → ė,mem_sdiff → Ę,mem_pi → ę,mem_of_mem_erase → Ě,mem_mul → ě,mem_insert_of_mem → Ĝ,mem_coe → ĝ,inter_eq_right → Ğ,image_subset_iff → ğ,filter_mem_eq_inter → Ġ,card_powerset → ġ,card_erase_add_one → Ģ,card_biUnion_le → ģ,biUnion_insert → Ĥ
open Function renaming Periodic → 𝓣
open Int renaming fract → 𝓛
open Nat renaming primesLE → 𝒞,mem_primesLE → 𝒢,cast_nonneg → 𝒦,prime_of_mem_primeFactors → 𝒪,pos_of_mem_divisors → 𝒯,dvd_of_mem_primeFactors → 𝒵,dvd_of_mem_divisors → 𝒸,prod_primeFactors_of_squarefree → 𝒹,pos_of_ne_zero → 𝒻,mem_divisors → 𝓁,one_mem_divisors → 𝓂,le_of_dvd → 𝓈,Primes → 𝓌,mul_comm → 𝓏,coprime_of_squarefree_mul → 𝓐,mem_primeFactors → 𝓘,prime_dvd_prime_iff_eq → 𝓙,mul_div_cancel' → 𝓜,cast_div_le → 𝓢,sub_add_cancel → 𝓥,dvd_div_iff_mul_dvd → 𝓨,cast_ne_zero → 𝓮,cast_prod → 𝓯,mul_pos → 𝓱,cast_mul → 𝓺,squarefree_mul → 𝓻,eq_zero_or_pos → 𝓼,le_of_mem_primeFactors → 𝓽,le_floor → 𝔇,floor_le → 𝔈,cast_one → 𝔉,prod_primeFactors_pow_factorization → 𝔎,card_multiples → 𝔖,cast_pow → 𝔟,count → 𝔢,primeFactors → 𝔣,divisors_mul → 𝔤,count_eq_card_filter_range → 𝔥,gcd_mul_of_coprime_of_dvd → 𝔧,exists_eq_succ_of_ne_zero → 𝔨,one_le_cast → 𝔪,cast_ofNat → 𝔮,eq_of_mul_eq_mul_right → 𝔯,support_factorization → 𝔲,mul_assoc → 𝔵,lt_or_ge → 𝕆,cast_add → 𝕊,primeFactors_mono → 𝕏,pos_of_dvd_of_pos → 𝕐,le_div_iff_mul_le → 𝕒,primeFactors_mul → 𝕜,mul_lt_mul_right → 𝕝,mul_le_mul_right → 𝕞,lt_floor_add_one → 𝕟,coprime_one_left → 𝕠,floor_le_floor → 𝕤,div_mul_cancel → 𝕥,gcd_dvd_right → 𝕩,factorial_pos → 𝕪,card_divisors → 𝕫,add_le_add → 𝕳,succ_mul → 𝕷,count_le → 𝕸,cast_sub → 𝕹,div_pos → 𝕻,cast_le → 𝕼,find → 𝖂
open Nat.Coprime renaming gcd_mul_left_cancel → 𝓎,mul_right → 𝔩,pow_right → 𝕽,pow_left → 𝕾,mul_left → 𝕿
open Nat.Prime renaming not_coprime_iff_dvd → 𝓪,dvd_mul → 𝖃,dvd_factorial → 𝖄
open Real renaming log → 𝒜,exp → 𝒥,log_nonneg → 𝒬,log_le_log → 𝒳,log_pos → 𝒴,exp_le_exp → 𝒷,cos → 𝓀,logb → 𝓅,exp_add → 𝓆,exp_nonneg → 𝓑,prod_one_add_le_exp_sum → 𝓓,rpow_pos_of_pos → 𝓔,log_le_sub_one_of_pos → 𝓖,norm_eq_abs → 𝓚,log_mul → 𝓩,rpow_def_of_pos → 𝓰,cos_le_one → 𝓳,add_one_le_exp → 𝓴,exp_pos → 𝓷,sqrt → 𝓹,exp_log → 𝔄,rpow_lt_one_of_one_lt_of_neg → 𝔗,log_pow → 𝔘,rpow_natCast → 𝔛,rpow_le_rpow_of_exponent_le → 𝔞,summable_nat_rpow_inv → 𝔬,log_lt_sub_one_of_pos → 𝔭,log_exp → 𝔹,log_div → 𝔾,le_log_iff_exp_le → 𝕁,exp_one_lt_three → 𝕌,neg_one_le_cos → 𝕙,exp_one_gt_two → 𝕚,exp_lt_one_iff → 𝕛,sqrt_nonneg → 𝕨,sqrt_pos → 𝕯,rpow_add → 𝕰,log_sqrt → 𝕱,log_prod → 𝕲,log_inv → 𝕴,exp_sum → 𝕵,dist_eq → 𝕶,sq_sqrt → Ħ,rpow_two → ħ,rpow_one → Ĩ,rpow_nonneg → ĩ,rpow_neg → Ī,rpow_natCast_mul → ī,rpow_mul → Ĭ,rpow_le_rpow → ĭ,pow_div_factorial_le_exp → Į,one_sub_inv_le_log_of_pos → į,one_lt_exp_iff → İ,one_le_sqrt → ı,one_le_rpow → Ĳ,one_le_exp_iff → ĳ,norm_of_nonneg → Ĵ,natFloor_logb_natCast → ĵ,logb_nonneg → Ķ,logb_mul → ķ,log_zero → ĸ,log_nonpos → Ĺ,log_nat_eq_sum_factorization → ĺ,log_le_rpow_div → Ļ,le_exp_of_log_le → ļ,exp_neg → Ľ,exp_nat_mul → ľ,exp_lt_exp → Ŀ,exp_le_one_iff → ŀ,cos_two_mul → Ł,cos_sq → ł
open Set renaming InjOn → 𝔂,ncard_coe_finset → 𝔏,univ_inter → 𝕭,inter_univ → 𝕮,range → 𝖀
open ZMod renaming prodEquivPi → 𝓿,val_natCast → ĥ


-- Derived from the merged proof of Erdos448.erdos_448.variants.hall_tenenbaum_distribution
-- (copied below, its OMA.solution renamed distribution_main); H1 drops the two limit conditions.

/-! # Natural distributions from approximations on residue classes

The Mertens estimates, squarefree weighted counts, energy decomposition,
scale estimates and powerful-factor helpers are adapted from the staged
Apache-2.0 proof `refs/hall_tenenbaum_upper_bound.lean`. That source credits
the Mertens estimates to @deepqntm's Romanoff argument, the powerful split
to `Erdos448.erdos_448.variants.erdos_tenenbaum.R1.H2.R1.H3.lean`, and its
coprime reduction to @marcusbuffett. The scale split here retains a short
logarithmic window on the second divisor for small cofactors.
-/

open Filter Topology Set

namespace OMA.Distribution

noncomputable abbrev freq (S : Set ℕ) (N : ℕ) : ℝ := S.partialDensity univ N

private theorem bounded_below (S : Set ℕ) :
    atTop.IsBoundedUnder (· ≥ ·) (freq S) :=
  ⟨0, 𝔸.mpr                     (.of_forall fun N =>
    show 0 ≤ freq S N from div_nonneg (𝒦               _) (𝒦               _))⟩

private theorem bounded_above (S : Set ℕ) :
    atTop.IsBoundedUnder (· ≤ ·) (freq S) :=
  ⟨1, 𝔸.mpr                     (.of_forall fun N => partialDensity_le_one S univ N)⟩

theorem freq_mono {A B : Set ℕ} (h : A ⊆ B) (N : ℕ) : freq A N ≤ freq B N := by
  apply div_le_div_of_nonneg_right _ (𝒦               _)
  exact_mod_cast ncard_le_ncard (inter_subset_inter_left _ (inter_subset_inter_left _ h))

theorem freq_cover {A B E : Set ℕ} (h : A ⊆ B ∪ E) (N : ℕ) :
    freq A N ≤ freq B N + freq E N := by
  refine (freq_mono h N).trans ?_
  simp only [freq, partialDensity, inter_univ, univ_inter, union_inter_distrib_right, ← add_div]
  apply div_le_div_of_nonneg_right _ (𝒦               _)
  exact_mod_cast ncard_union_le _ _

/-- At every precision there is a function with known level densities which
differs from the original by at most that precision off a small set. -/
def Approximable (f : ℕ → ℝ) : Prop :=
  ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ g : ℕ → ℝ,
    (∀ t : ℝ, ∃ d, {n | g n ≤ t}.HasDensity d) ∧
    ∀ᶠ N in atTop, freq {n | η < |f n - g n|} N ≤ δ

noncomputable def lowerCDF (f : ℕ → ℝ) (z : ℝ) := {n | f n ≤ z}.lowerDensity

theorem lowerCDF_mono (f : ℕ → ℝ) : Monotone (lowerCDF f) := by
  intro a b hab
  exact liminf_le_liminf (.of_forall fun N => freq_mono (fun _ h => le_trans h hab) N)
    (bounded_below _) (bounded_above _).isCoboundedUnder_ge

theorem level_density {f : ℕ → ℝ} (hf : Approximable f) {z : ℝ}
    (hz : ContinuousAt (lowerCDF f) z) : {n | f n ≤ z}.HasDensity (lowerCDF f z) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact eventually_lt_of_lt_liminf ha (bounded_below _)
  · intro b hb
    let δ := (b - lowerCDF f z) / 8
    have hd : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨r, hr, hc⟩ := Metric.continuousAt_iff.mp hz δ hd
    let η := r / 4
    have he : 0 < η := by dsimp [η]; positivity
    have hr' : dist (z + 2*η) z < r := by
      rw [𝕶           , add_sub_cancel_left, abs_of_nonneg (by positivity)]
      dsimp [η]
      linarith
    have hnear := (abs_lt.mp (show |lowerCDF f (z + 2*η) - lowerCDF f z| < δ from hc hr')).2
    obtain ⟨g, hg, hbad⟩ := hf η he δ hd
    obtain ⟨d, hlim⟩ := hg (z + η)
    have hl := tendsto_order.mp hlim
    have lower : d - 2*δ ≤ lowerCDF f (z + 2*η) := by
      apply le_liminf_of_le (bounded_above _).isCoboundedUnder_ge
      filter_upwards [hbad, hl.1 (d-δ) (by linarith)] with N hN hdN
      have h := freq_cover (A := {n | g n ≤ z+η}) (B := {n | f n ≤ z+2*η})
        (E := {n | η < |f n - g n|}) (fun n hn => by
          change f n ≤ z + 2*η ∨ η < |f n - g n|
          by_contra! h
          have := (abs_le.mp h.2).2
          change g n ≤ z+η at hn
          linarith) N
      change d - δ < freq {n | g n ≤ z+η} N at hdN
      change d - 2*δ ≤ freq {n | f n ≤ z+2*η} N
      linarith
    filter_upwards [hbad, hl.2 (d+δ) (by linarith)] with N hN hdN
    have h := freq_cover (A := {n | f n ≤ z}) (B := {n | g n ≤ z+η})
      (E := {n | η < |f n - g n|}) (fun n hn => by
        change g n ≤ z + η ∨ η < |f n - g n|
        by_contra! h
        have := (abs_le.mp h.2).1
        change f n ≤ z at hn
        linarith) N
    change freq {n | g n ≤ z+η} N < d + δ at hdN
    change freq {n | f n ≤ z} N < b
    dsimp [δ] at *
    linarith

theorem distribution_of_approximable {f : ℕ → ℝ} (hf : Approximable f)
    (hrange : ∀ n, f n ∈ Icc 0 1) :
    ∃ F : ℝ → ℝ, Monotone F ∧ Tendsto F atBot (𝓝 0) ∧ Tendsto F atTop (𝓝 1) ∧
      ∀ z : ℝ, ContinuousAt F z → {n | f n ≤ z}.HasDensity (F z) := by
  refine ⟨lowerCDF f, lowerCDF_mono f, ?_, ?_, fun _ => level_density hf⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with z hz
    have he : {n | f n ≤ z} = ∅ := eq_empty_iff_forall_notMem.mpr fun n hn =>
      (hz.not_ge ((hrange n).1.trans hn))
    simp only [lowerCDF, he]
    exact (Tendsto.liminf_eq (HasDensity.empty : (∅ : Set ℕ).HasDensity 0)).symm
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
    have hu : {n | f n ≤ z} = univ := eq_univ_iff_forall.mpr fun n => (hrange n).2.trans hz
    simp only [lowerCDF, hu]
    exact (Tendsto.liminf_eq (HasDensity.univ : (univ : Set ℕ).HasDensity 1)).symm

noncomputable def ratio (n : ℕ) : ℝ := (Erdos448.tauPlus n : ℝ) / n.divisors.card

theorem of_ratio_approximable (h : Approximable ratio) :
    type_of% @Erdos448.erdos_448.variants.hall_tenenbaum_distribution := by
  apply distribution_of_approximable h
  intro n
  exact ⟨div_nonneg (𝒦               _) (𝒦               _),
    div_le_one_of_le₀ (𝕼.mpr           (Erdos448.tauPlus_le_tau n)) (𝒦               _)⟩

-- Periodic counting adapted from the Erdos470 reduction in open-math-agents,
-- credited there to @marcusbuffett (Erdos697.density_exists).
theorem periodic_density_exact {p : ℕ → Prop} {d : ℕ}
    (hd : 0 < d) (hp : 𝓣                 p d) :
    {n : ℕ | p n}.HasDensity (freq {n | p n} d) := by
  classical
  let count := 𝔢         p
  let density : ℝ := (count d : ℝ) / (d : ℝ)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdensity : 0 ≤ density := div_nonneg (𝒦               _) hd'.le
  have hdensity_le : density ≤ 1 := by
    apply (div_le_one hd').mpr
    exact_mod_cast 𝕸            (p := p) (n := d)
  have hshift (n : ℕ) : 𝔢         (fun i ↦ p (i + d)) n = count n := by
    change 𝔢         (fun i ↦ p (i + d)) n = 𝔢         p n
    simp only [𝔥                             ]
    congr 1
    ext i
    simp only [𝒩                , hp i]
  have hblocks (q r : ℕ) : count (q * d + r) = q * count d + count r := by
    induction q with
    | zero => simp
    | succ q ih =>
      change 𝔢         p ((q + 1) * d + r) = (q + 1) * count d + count r
      rw [𝕷           , add_right_comm (q * d) d r, Nat.count_add', hshift]
      change count (q * d + r) + count d = (q + 1) * count d + count r
      rw [ih, 𝕷           , add_right_comm]
  have hncard (n : ℕ) : ({m : ℕ | p m} ∩ Set.Iio n).ncard = count n := by
    rw [show {m : ℕ | p m} ∩ Set.Iio n =
        (↑((𝒱            n).filter p) : Set ℕ) by ext m; simp [and_comm],
      𝔏                   , ← 𝔥                             ]
  have herr : ∀ᶠ n : ℕ in atTop, |(count n : ℝ) / (n : ℝ) - density| ≤ (d : ℝ) / n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    let r := n % d
    let q := n / d
    have hsplit : q * d + r = n := by simpa [q, r, mul_comm] using Nat.div_add_mod n d
    have hcount : q * count d + count r = count n := (hblocks q r).symm.trans (congrArg count hsplit)
    have hsplit' : (q : ℝ) * (d : ℝ) + (r : ℝ) = (n : ℝ) := by exact_mod_cast hsplit
    have hcount' : (q : ℝ) * (count d : ℝ) + (count r : ℝ) = (count n : ℝ) := by
      exact_mod_cast hcount
    have hd_mul : (d : ℝ) * density = (count d : ℝ) :=
      mul_div_cancel₀ _ hd'.ne'
    have hn' : (0 : ℝ) < n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn).bot_lt
    have hr : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.mod_lt n hd).le
    have hcount_r : (count r : ℝ) ≤ (r : ℝ) := by exact_mod_cast 𝕸            (p := p)
    have herror : (count n : ℝ) / (n : ℝ) - density =
        ((count r : ℝ) - (r : ℝ) * density) / (n : ℝ) := by
      apply (eq_div_iff hn'.ne').mpr
      calc
        _ = (count n : ℝ) - (n : ℝ) * density := by field_simp
        _ = _ := by rw [← hcount', ← hsplit', add_mul, mul_assoc, hd_mul]; ring
    rw [herror, abs_div, abs_of_pos hn']
    apply div_le_div_of_nonneg_right _ hn'.le
    apply abs_le.mpr
    constructor
    · have h := mul_le_mul_of_nonneg_left hdensity_le (𝒦               r)
      linarith [𝒦               (α := ℝ) (count r)]
    · have h := mul_nonneg (𝒦               (α := ℝ) r) hdensity
      linarith
  have ht : Tendsto (fun n : ℕ ↦ (count n : ℝ) / (n : ℝ) - density) atTop (𝓝 0) := by
    have hu := tendsto_const_div_atTop_nhds_zero_nat (d : ℝ)
    have hl : Tendsto (fun n : ℕ ↦ -((d : ℝ) / n)) atTop (𝓝 0) := by
      simpa only [neg_zero] using hu.neg
    refine hl.squeeze' hu ?_ ?_
    · exact herr.mono fun n hn ↦ (abs_le.mp hn).1
    · exact herr.mono fun n hn ↦ (abs_le.mp hn).2
  have hden : freq {n | p n} d = density := by simp [freq, partialDensity, hncard, density]
  rw [hden]
  simpa [Set.HasDensity, Set.partialDensity, hncard] using ht.add_const density

theorem periodic_hasDensity {p : ℕ → Prop} {d : ℕ}
    (hd : 0 < d) (hp : 𝓣                 p d) :
    ∃ δ : ℝ, {n : ℕ | p n}.HasDensity δ :=
  ⟨_, periodic_density_exact hd hp⟩

/-- A finite modulus suffices at each pair of error tolerances. -/
theorem of_gcd_approximation (h : ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ),
    ∃ D > 0, ∃ w : ℕ → ℝ, ∀ᶠ N in atTop,
      freq {n | η < |ratio n - w (n.gcd D)|} N ≤ δ) :
    type_of% @Erdos448.erdos_448.variants.hall_tenenbaum_distribution := by
  apply of_ratio_approximable
  intro η hη δ hδ
  obtain ⟨D, hD, w, hw⟩ := h η hη δ hδ
  refine ⟨fun n => w (n.gcd D), fun t => periodic_hasDensity hD ?_, hw⟩
  intro n
  change (w ((n + D).gcd D) ≤ t) = (w (n.gcd D) ≤ t)
  simp

end OMA.Distribution

namespace OMA.Distribution.Mertens

open scoped Classical
open Real Finset

theorem log_factorial_eq_sum (N : ℕ) :
    𝒜        (N.factorial : ℝ) =
      ∑ p ∈ 𝒞            N, ((N.factorial.factorization p : ℕ) : ℝ) * 𝒜        p := by
  rw [ĺ                                ]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [𝔲                        , 𝓘                   ] at hp
    rw [𝒢               ]
    exact ⟨(𝖄                       hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

theorem div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ 𝔑          1 (Nat.log p N + 1) := by
    simp only [𝕬             , le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := 𝕂                    (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

theorem real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

theorem log_factorial_le (N : ℕ) : 𝒜        (N.factorial : ℝ) ≤ N * 𝒜        N := by
  rcases 𝓼                  N with rfl | hN
  · simp
  rw [← 𝔘           ]
  apply 𝒳               (by exact_mod_cast 𝕪                 N)
  exact_mod_cast Nat.factorial_le_pow N

theorem log_factorial_ge (N : ℕ) : N * 𝒜        N - N ≤ 𝒜        (N.factorial : ℝ) := by
  rcases 𝓼                  N with rfl | hN
  · simp
  have h := Į                             (N : ℝ) (𝒦               N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast 𝕪                 N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := 𝒳               (by positivity) h
  rw [𝔹           , 𝔾            hNp.ne' hf.ne', 𝔘           ] at h2
  linarith


theorem summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => 𝒜        n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (𝔬.mpr                          (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases 𝕆            n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (𝒬               (by linarith))
      nlinarith
  · rcases 𝕆            n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : 𝒜        n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        Ļ                    hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← 𝕰             hn]; norm_num; ring
      have hpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := 𝓔                    hn _
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc 𝒜        n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ 𝒜        n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (𝒬               (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring

/-- Mertens' first theorem, upper half, over the naturals. -/
theorem sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ 𝒞            N, 𝒜        p / p ≤ 𝒜        N + 𝒜        4 := by
  rcases 𝓼                  N with rfl | hN
  · simp only [Nat.primesLE_zero, ą               , Nat.cast_zero, ĸ            , zero_add]
    exact 𝒬               (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ 𝒞            N, 𝒜        p * ((N : ℝ) / p - 1) ≤ 𝒜        (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply 𝒲                
    intro p hp
    have hpp := (𝒢.mp                hp).2
    have hl : 0 ≤ 𝒜        p := 𝒬               (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ 𝒞            N, 𝒜        p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ 𝒞            N, 𝒜        p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, 𝒶             , ← 𝔳                     ]
    apply 𝒽                rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (𝒦               N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ 𝒞            N, 𝒜        p / p ≤ N * (𝒜        N + 𝒜        4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

/-- The convergent sum over primes of `log p / (p (p - 1))`, which bounds the contribution of
higher prime powers in Legendre's formula. -/
noncomputable def primePowerConst : ℝ := ∑' n : ℕ, 𝒜        n / ((n : ℝ) * ((n : ℝ) - 1))

theorem sum_log_div_mul_sub_one_le (s : Finset ℕ) :
    ∑ p ∈ s, 𝒜        p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ primePowerConst := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases 𝕆            n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (𝒬               (by linarith))
    nlinarith

/-- Mertens' first theorem, lower half, over the naturals. -/
theorem sum_log_div_ge_nat (N : ℕ) :
    𝒜        N - 1 - primePowerConst ≤ ∑ p ∈ 𝒞            N, 𝒜        p / p := by
  rcases 𝓼                  N with rfl | hN
  · have := sum_log_div_mul_sub_one_le ∅
    simp at this ⊢
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : 𝒜        (N.factorial : ℝ) ≤
      ∑ p ∈ 𝒞            N, 𝒜        p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply 𝒲                
    intro p hp
    have hpp := (𝒢.mp                hp).2
    have hl : 0 ≤ 𝒜        p := 𝒬               (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := 𝓢              
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [𝕹            hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have hsplit : ∑ p ∈ 𝒞            N, 𝒜        p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ 𝒞            N, 𝒜        p / p +
        ∑ p ∈ 𝒞            N, 𝒜        p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← 𝔀                     , 𝒶             ]
    apply 𝒽                rfl
    intro p _
    ring
  rw [hsplit] at key
  have hK := sum_log_div_mul_sub_one_le (𝒞            N)
  have hf := log_factorial_ge N
  have : (N : ℝ) * (𝒜        N - 1 - primePowerConst) ≤ N * ∑ p ∈ 𝒞            N, 𝒜        p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr


theorem primePowerConst_nonneg : 0 ≤ primePowerConst := by
  have := sum_log_div_mul_sub_one_le ∅
  simpa using this

/-- The constant in Mertens' first theorem proved here. -/
noncomputable def mertens1Const : ℝ := 𝒜        4 + 1 + primePowerConst

theorem abs_sum_log_div_sub_log_le_nat (N : ℕ) :
    |∑ p ∈ 𝒞            N, 𝒜        p / p - 𝒜        N| ≤ mertens1Const := by
  have h1 := sum_log_div_le_nat N
  have h2 := sum_log_div_ge_nat N
  have h3 := primePowerConst_nonneg
  have h4 : 0 ≤ 𝒜        4 := 𝒬               (by norm_num)
  rw [abs_le]; unfold mertens1Const; constructor <;> linarith

theorem sum_succ_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ 𝒞            (N + 1), f p =
      (∑ p ∈ 𝒞            N, f p) + if (N + 1).Prime then f (N + 1) else 0 := by
  rw [Nat.primesLE_succ]
  split_ifs with h
  · rw [Ą                , add_comm]
    intro hm
    have := (𝒢.mp                hm).1
    omega
  · simp

theorem recip_step (N : ℕ) :
    (∑ p ∈ 𝒞            (N + 1), (1 : ℝ) / p) - ∑ p ∈ 𝒞            N, (1 : ℝ) / p =
      ((∑ p ∈ 𝒞            (N + 1), 𝒜        p / p) - ∑ p ∈ 𝒞            N, 𝒜        p / p) /
        𝒜        ((N + 1 : ℕ) : ℝ) := by
  rw [sum_succ_eq, sum_succ_eq]
  split_ifs with h
  · have hl : 0 < 𝒜        ((N + 1 : ℕ) : ℝ) :=
      𝒴            (by exact_mod_cast h.one_lt)
    field_simp
    ring
  · simp


/-- Elementary comparison of `log b - log a` with `(b - a) / b`, for `0 < a ≤ b ≤ a + 1`. -/
theorem abs_log_sub_log_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ a + 1) :
    |(b - a) / b - (𝒜        b - 𝒜        a)| ≤ 1 / a - 1 / b := by
  have hb : 0 < b := by linarith
  have hq : 0 < b / a := div_pos hb ha
  have hlog : 𝒜        b - 𝒜        a = 𝒜        (b / a) := (𝔾            hb.ne' ha.ne').symm
  have hup := 𝓖                          hq
  have hlo := į                              hq
  rw [inv_div] at hlo
  rw [hlog]
  have e1 : (b - a) / b = 1 - a / b := by field_simp
  have e2 : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp
  have e3 : b / a - 1 - (1 - a / b) = (b - a) * ((b - a) / (a * b)) := by field_simp
  have hnn : 0 ≤ (b - a) / (a * b) := div_nonneg (by linarith) (by positivity)
  have e4 : (b - a) * ((b - a) / (a * b)) ≤ (b - a) / (a * b) := by
    have : b - a ≤ 1 := by linarith
    nlinarith
  rw [abs_le, e2, e1]
  constructor <;> nlinarith

/-- Partial sums used in the proof of Mertens' second theorem. -/
noncomputable def mertensG (N : ℕ) : ℝ :=
  (∑ p ∈ 𝒞            N, (1 : ℝ) / p) - 𝒜        (𝒜        N) -
    ((∑ p ∈ 𝒞            N, 𝒜        p / p) - 𝒜        N) / 𝒜        N

theorem mertensG_step (N : ℕ) (hN : 2 ≤ N) :
    |mertensG (N + 1) - mertensG N| ≤
      (mertens1Const + 1) * (1 / 𝒜        N - 1 / 𝒜        ((N + 1 : ℕ) : ℝ)) := by
  set a := 𝒜        N with ha_def
  set b := 𝒜        ((N + 1 : ℕ) : ℝ) with hb_def
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : 0 < a := 𝒴            (by linarith)
  have hab : a ≤ b := 𝒳               (by linarith) (by push_cast; linarith)
  have hb : 0 < b := by linarith
  have hb1 : b ≤ a + 1 := by
    have h1 : b - a = 𝒜        (((N + 1 : ℕ) : ℝ) / N) :=
      (𝔾            (by positivity) (by positivity)).symm
    have h2 := 𝓖                          (x := ((N + 1 : ℕ) : ℝ) / N) (by positivity)
    have h3 : ((N + 1 : ℕ) : ℝ) / N - 1 ≤ 1 := by
      push_cast
      rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
      linarith
    linarith
  set S0 := ∑ p ∈ 𝒞            N, 𝒜        p / p
  set S1 := ∑ p ∈ 𝒞            (N + 1), 𝒜        p / p
  set F0 := ∑ p ∈ 𝒞            N, (1 : ℝ) / p
  set F1 := ∑ p ∈ 𝒞            (N + 1), (1 : ℝ) / p
  have hstep : F1 - F0 = (S1 - S0) / b := recip_step N
  have hR : |S0 - a| ≤ mertens1Const := abs_sum_log_div_sub_log_le_nat N
  have hdiff : mertensG (N + 1) - mertensG N =
      (S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (𝒜        b - 𝒜        a)) := by
    have e : mertensG (N + 1) - mertensG N =
        (F1 - F0) - (𝒜        b - 𝒜        a) - (S1 - b) / b + (S0 - a) / a := by
      simp only [mertensG]
      ring
    rw [e, hstep]
    field_simp
    ring
  have hE := abs_log_sub_log_sub_le ha hab hb1
  have hpos : 0 ≤ 1 / a - 1 / b := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le ha hab
  rw [hdiff]
  calc |(S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (𝒜        b - 𝒜        a))|
      ≤ |(S0 - a) * (1 / a - 1 / b)| + |(b - a) / b - (𝒜        b - 𝒜        a)| := abs_add_le _ _
    _ ≤ mertens1Const * (1 / a - 1 / b) + (1 / a - 1 / b) := by
      rw [abs_mul, abs_of_nonneg hpos]
      gcongr
    _ = (mertens1Const + 1) * (1 / a - 1 / b) := by ring

theorem abs_mertensG_sub_le (N : ℕ) (hN : 2 ≤ N) :
    |mertensG N - mertensG 2| ≤ (mertens1Const + 1) * (1 / 𝒜        2 - 1 / 𝒜        N) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hs := mertensG_step n hn
    calc |mertensG (n + 1) - mertensG 2|
        = |(mertensG (n + 1) - mertensG n) + (mertensG n - mertensG 2)| := by ring_nf
      _ ≤ |mertensG (n + 1) - mertensG n| + |mertensG n - mertensG 2| := abs_add_le _ _
      _ ≤ _ := add_le_add hs ih
      _ = _ := by push_cast; ring


/-- The constant in Mertens' second theorem over the naturals. -/
noncomputable def mertens2NatConst : ℝ :=
  |mertensG 2| + (2 * mertens1Const + 1) / 𝒜        2

theorem mertens1Const_nonneg : 0 ≤ mertens1Const := by
  have := primePowerConst_nonneg
  have h4 : 0 ≤ 𝒜        4 := 𝒬               (by norm_num)
  unfold mertens1Const; linarith

/-- **Mertens' second theorem** over the naturals: for `N ≥ 2`,
`|∑_{p ≤ N} 1 / p - log log N| ≤ mertens2NatConst`. -/
theorem abs_sum_inv_sub_log_log_le_nat (N : ℕ) (hN : 2 ≤ N) :
    |∑ p ∈ 𝒞            N, (1 : ℝ) / p - 𝒜        (𝒜        N)| ≤ mertens2NatConst := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hl2 : 0 < 𝒜        2 := 𝒴            (by norm_num)
  have hlN : 𝒜        2 ≤ 𝒜        N := 𝒳               (by norm_num) hN2
  have hlN0 : 0 < 𝒜        N := by linarith
  have hG := abs_mertensG_sub_le N hN
  have hR := abs_sum_log_div_sub_log_le_nat N
  have hC := mertens1Const_nonneg
  have e : ∑ p ∈ 𝒞            N, (1 : ℝ) / p - 𝒜        (𝒜        N) =
      mertensG 2 + (mertensG N - mertensG 2) +
        ((∑ p ∈ 𝒞            N, 𝒜        p / p) - 𝒜        N) / 𝒜        N := by
    rw [show mertensG 2 + (mertensG N - mertensG 2) = mertensG N by ring]
    unfold mertensG; ring
  rw [e]
  have h1 : |((∑ p ∈ 𝒞            N, 𝒜        p / p) - 𝒜        N) / 𝒜        N| ≤
      mertens1Const / 𝒜        2 := by
    rw [abs_div, abs_of_pos hlN0]
    calc _ ≤ mertens1Const / 𝒜        N := div_le_div_of_nonneg_right hR hlN0.le
      _ ≤ mertens1Const / 𝒜        2 := div_le_div_of_nonneg_left hC hl2 hlN
  have h2 : (mertens1Const + 1) * (1 / 𝒜        2 - 1 / 𝒜        N) ≤
      (mertens1Const + 1) / 𝒜        2 := by
    have : 0 ≤ 1 / 𝒜        N := by positivity
    have : (mertens1Const + 1) * (1 / 𝒜        2 - 1 / 𝒜        N) ≤
        (mertens1Const + 1) * (1 / 𝒜        2) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
    rw [div_eq_mul_one_div (mertens1Const + 1)]
    exact this
  have h3 : mertens2NatConst =
      |mertensG 2| + (mertens1Const + 1) / 𝒜        2 + mertens1Const / 𝒜        2 := by
    unfold mertens2NatConst; ring
  rw [h3]
  calc _ ≤ |mertensG 2 + (mertensG N - mertensG 2)| +
        |((∑ p ∈ 𝒞            N, 𝒜        p / p) - 𝒜        N) / 𝒜        N| := abs_add_le _ _
    _ ≤ |mertensG 2| + |mertensG N - mertensG 2| +
        |((∑ p ∈ 𝒞            N, 𝒜        p / p) - 𝒜        N) / 𝒜        N| := by
      gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith



/-- Reciprocal prime mass with log weight on a multiplicative interval. -/
theorem interval_log_mass {U V : ℕ} (hUV : U ≤ V) :
    (∑ p ∈ 𝒞            V \ 𝒞            U, 𝒜        p / p) ≤
      𝒜        V - 𝒜        U + 2 * mertens1Const := by
  have hsub : 𝒞            U ⊆ 𝒞            V := by
    intro p hp
    obtain ⟨h, hprime⟩ := 𝒢.mp                hp
    exact 𝒢.mpr                ⟨h.trans hUV, hprime⟩
  have heq := ă                hsub (f := fun p : ℕ => 𝒜        p / p)
  linarith [(abs_le.mp (abs_sum_log_div_sub_log_le_nat V)).2,
    (abs_le.mp (abs_sum_log_div_sub_log_le_nat U)).1]

end OMA.Distribution.Mertens

namespace OMA.Distribution

open Finset

/-- Delete a marked element of a weighted subset, then sum over its possible
replacements. The window can be any predicate on subsets. -/
theorem marked_window {α : Type*} [DecidableEq α] (P : Finset α)
    (w ℓ : α → ℝ) (good : Finset α → Prop) [DecidablePred good]
    (hw : ∀ p ∈ P, 0 ≤ w p) (hl : ∀ p ∈ P, 0 ≤ ℓ p)
    {L C : ℝ} (hL : ∀ S ⊆ P, good S → L ≤ ∑ p ∈ S, ℓ p)
    (hC : ∀ T ⊆ P, (∑ p ∈ P, if p ∉ T ∧ good (insert p T) then w p * ℓ p else 0) ≤ C) :
    L * (∑ S ∈ P.powerset with good S, ∏ p ∈ S, w p) ≤
      C * ∑ T ∈ P.powerset, ∏ p ∈ T, w p := by
  let wt := fun S : Finset α => ∏ p ∈ S, w p
  let term := fun (S : Finset α) (p : α) =>
    if good S ∧ p ∈ S then wt S * ℓ p else 0
  have expand (S : Finset α) (hS : S ⊆ P) (hg : good S) :
      ∑ p ∈ P, term S p = wt S * ∑ p ∈ S, ℓ p := by
    simp only [term, hg, true_and, ← sum_filter, Ġ                         ,
      Ğ.mpr                     hS, mul_sum]
  have bound (p : α) (hp : p ∈ P) :
      ∑ S ∈ P.powerset, term S p ≤
        ∑ T ∈ P.powerset, wt T * (if p ∉ T ∧ good (insert p T) then w p * ℓ p else 0) := by
    have hsplit := sum_powerset_insert (𝕍                   p P) (fun S => term S p)
    rw [insert_erase hp] at hsplit
    rw [hsplit]
    have hx (T : Finset α) (hT : T ∈ (P.erase p).powerset) : p ∉ T :=
      fun h => 𝕍                   p P (mem_powerset.mp hT h)
    have hzero : (∑ T ∈ (P.erase p).powerset, term T p) = 0 :=
      sum_eq_zero fun T hT => by simp [term, hx T hT]
    rw [hzero, zero_add]
    calc
      _ = ∑ T ∈ (P.erase p).powerset, wt T *
            (if p ∉ T ∧ good (insert p T) then w p * ℓ p else 0) := by
          apply sum_congr rfl
          intro T hT
          by_cases hg : good (insert p T) <;> simp [term, wt, hx T hT, hg, prod_insert (hx T hT)]
          ring
      _ ≤ _ := by
          apply sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr (erase_subset p P))
          intro T hT _
          apply mul_nonneg (prod_nonneg fun a ha => hw a (mem_powerset.mp hT ha))
          split
          · exact mul_nonneg (hw p hp) (hl p hp)
          · exact le_rfl
  change L * (∑ S ∈ P.powerset with good S, wt S) ≤ C * ∑ T ∈ P.powerset, wt T
  calc
    _ ≤ ∑ S ∈ P.powerset, ∑ p ∈ P, term S p := by
      rw [mul_sum, sum_filter]
      apply sum_le_sum
      intro S hS
      by_cases hg : good S
      · rw [if_pos hg, expand S (mem_powerset.mp hS) hg, mul_comm (wt S)]
        exact mul_le_mul_of_nonneg_right (hL S (mem_powerset.mp hS) hg)
          (prod_nonneg fun a ha => hw a (mem_powerset.mp hS ha))
      · simp [term, hg]
    _ ≤ ∑ p ∈ P, ∑ T ∈ P.powerset, wt T *
        (if p ∉ T ∧ good (insert p T) then w p * ℓ p else 0) := by
      rw [sum_comm]
      exact sum_le_sum bound
    _ ≤ _ := by
      rw [sum_comm, mul_sum]
      apply sum_le_sum
      intro T hT
      rw [← mul_sum, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC T (mem_powerset.mp hT))
        (prod_nonneg fun a ha => hw a (mem_powerset.mp hT ha))

end OMA.Distribution

namespace OMA.Distribution

open Finset

private theorem short_log_window (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (a W : ℝ) (hW : 0 ≤ W) :
    (∑ p ∈ P with a ≤ 𝒜        (p : ℕ) ∧ 𝒜        (p : ℕ) ≤ a+W, 𝒜        (p : ℕ) / p) ≤
      W + 2*Mertens.mertens1Const + 1 := by
  classical
  let Q := P.filter fun p => a ≤ 𝒜        (p : ℕ) ∧ 𝒜        (p : ℕ) ≤ a+W
  change (∑ p ∈ Q, 𝒜        (p : ℕ) / p) ≤ _
  by_cases h : Q.Nonempty
  · let u := Q.min' h
    let v := Q.max' h
    have hu : u ∈ Q := min'_mem Q h
    have hv : v ∈ Q := max'_mem Q h
    have huv : u ≤ v := le_max' Q u hu
    have hup := hp u (mem_filter.mp hu).1
    have hsub : Q.erase u ⊆ 𝒞            v \ 𝒞            u := by
      intro p hpe
      obtain ⟨hne, hq⟩ := mem_erase.mp hpe
      have hpu := lt_of_le_of_ne (min'_le Q p hq) hne.symm
      exact mem_sdiff.mpr ⟨𝒢.mpr               
        ⟨le_max' Q p hq, hp p (mem_filter.mp hq).1⟩,
        fun e => hpu.not_ge (𝒢.mp                e).1⟩
    have hs := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => 𝒜        (p : ℕ) / p) hsub
      (fun p hmem _ => div_nonneg (𝒬               (by
        exact_mod_cast (𝒢.mp                (mem_sdiff.mp hmem).1).2.one_lt.le)) (𝒦               _))
    have hsingle : 𝒜        u / u ≤ 1 := div_le_one_of_le₀
      ((𝓖                          (by exact_mod_cast hup.pos)).trans (by linarith)) (𝒦               _)
    have ha : a ≤ 𝒜        u := (mem_filter.mp hu).2.1
    have hb : 𝒜        v ≤ a+W := (mem_filter.mp hv).2.2
    have heq := sum_erase_add Q (fun p : ℕ => 𝒜        (p : ℕ) / p) hu
    linarith [Mertens.interval_log_mass huv]
  · rw [ē.mp                                h, sum_empty]
    linarith [Mertens.mertens1Const_nonneg]

/-- The weighted harmonic mass of squarefree products whose logarithm lies
in a short window, times its lower endpoint. The sum runs over prime supports. -/
theorem squarefree_window (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (a W : ℝ) (hW : 0 ≤ W) :
    a * (∑ S ∈ P.powerset with a ≤ (∑ p ∈ S, 𝒜        (p : ℕ)) ∧ (∑ p ∈ S, 𝒜        (p : ℕ)) ≤ a+W,
      ∏ p ∈ S, (1/(2*p) : ℝ)) ≤
    (W + 2*Mertens.mertens1Const + 1) *
      ∑ T ∈ P.powerset, ∏ p ∈ T, (1/(2*p) : ℝ) := by
  apply marked_window P (fun p : ℕ => (1/(2*p) : ℝ)) (fun p : ℕ => 𝒜        (p : ℕ))
    (fun S => a ≤ (∑ p ∈ S, 𝒜        (p : ℕ)) ∧ (∑ p ∈ S, 𝒜        (p : ℕ)) ≤ a+W)
    (fun _ _ => by positivity)
    (fun p h => 𝒬               (by exact_mod_cast (hp p h).one_lt.le))
    (fun _ _ h => h.1)
  intro T _
  let u := ∑ p ∈ T, 𝒜        (p : ℕ)
  refine le_trans ?_ (short_log_window P hp (a-u) W hW)
  rw [sum_filter]
  apply sum_le_sum
  intro p hp'
  have hlog : 0 ≤ 𝒜        (p : ℕ) := 𝒬               (by exact_mod_cast (hp p hp').one_lt.le)
  split_ifs with h h' h'
  · have hpos : (0:ℝ) < p := by exact_mod_cast (hp p hp').pos
    field_simp
    linarith
  · obtain ⟨hn, hlow, hhigh⟩ := h
    rw [sum_insert hn] at hlow hhigh
    exfalso
    apply h'
    dsimp [u]
    exact ⟨by linarith, by linarith⟩
  · exact div_nonneg hlog (𝒦               _)
  · exact le_rfl

end OMA.Distribution

namespace OMA.Distribution

open Finset

def smoothPart (P : Finset ℕ) (n : ℕ) := ∏ p ∈ P, p ^ n.factorization p

def capMod (P : Finset ℕ) (k : ℕ) := ∏ p ∈ P, p ^ k

theorem capMod_pos {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (k : ℕ) :
    0 < capMod P k := 𝔡               fun p h => pow_pos (hp p h).pos _

theorem smooth_cap {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (k n : ℕ)
    (h : ∀ p ∈ P, ¬ p^k ∣ n) : smoothPart P (n.gcd (capMod P k)) = smoothPart P n := by
  apply 𝓧                 rfl
  intro p hP
  have hn : n ≠ 0 := fun he => h p hP (he ▸ dvd_zero _)
  have hd := (capMod_pos hp k).ne'
  have hn' := lt_of_not_ge (mt ((hp p hP).pow_dvd_iff_le_factorization hn).mpr (h p hP))
  have hk := ((hp p hP).pow_dvd_iff_le_factorization hd).mp (𝔴                      (fun q : ℕ => q ^ k) hP)
  rw [Nat.factorization_gcd hn hd, Finsupp.inf_apply, inf_eq_left.mpr (hn'.le.trans hk)]

theorem multiples_density (d : ℕ) (hd : 0 < d) : {n : ℕ | d ∣ n}.HasDensity (1 / (d:ℝ)) := by
  have hp : 𝓣                 (fun n : ℕ => d ∣ n) d := fun n => by simp
  have hh := periodic_density_exact hd hp
  have hset : {n : ℕ | d ∣ n} ∩ Set.Iio d = {0} := by
    ext n
    change (d ∣ n ∧ n < d) ↔ n = 0
    constructor
    · rintro ⟨h, hlt⟩
      by_contra hn
      exact hlt.not_ge (𝓈             (𝒻                  hn) h)
    · rintro rfl
      exact ⟨dvd_zero d, hd⟩
  simpa [freq, Set.partialDensity, hset] using hh

private theorem freq_exists_le (P : Finset ℕ) (S : ℕ → Set ℕ) (N : ℕ) :
    freq {n | ∃ p ∈ P, n ∈ S p} N ≤ ∑ p ∈ P, freq (S p) N := by
  classical
  induction P using 𝕎                   with
  | empty => simp [freq, Set.partialDensity]
  | @insert p P h ih =>
    rw [sum_insert h]
    apply le_trans (freq_cover (B := S p) (E := {n | ∃ q ∈ P, n ∈ S q}) _ N)
      (add_le_add_right ih _)
    rintro n ⟨q,hq,hn⟩
    rcases mem_insert.mp hq with rfl | hq
    · exact Or.inl hn
    · exact Or.inr ⟨q,hq,hn⟩

theorem cap_error (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) {δ : ℝ} (hd : 0 < δ) :
    ∃ k : ℕ, ∀ᶠ N in atTop, freq {n | smoothPart P (n.gcd (capMod P k)) ≠ smoothPart P n} N ≤ δ := by
  have ht : Tendsto (fun k : ℕ => ∑ p ∈ P, ((p : ℝ)⁻¹)^k) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum P (fun p h => tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr (𝒦               p : (0:ℝ) ≤ p))
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast (hp p h).one_lt)))
  obtain ⟨k, hk⟩ := (ht.eventually_lt_const hd).exists
  refine ⟨k, ?_⟩
  have ht' : Tendsto (fun N => ∑ p ∈ P, freq {n | p^k ∣ n} N) atTop
      (𝓝 (∑ p ∈ P, ((p : ℝ)⁻¹)^k)) := by
    apply tendsto_finsetSum
    intro p h
    simpa [one_div, HasDensity, freq] using (multiples_density (p^k) (pow_pos (hp p h).pos k))
  filter_upwards [ht'.eventually_lt_const hk] with N hN
  refine le_trans (freq_mono (B := {n | ∃ p ∈ P, p^k ∣ n}) ?_ N) ((freq_exists_le ..).trans hN.le)
  intro n h
  by_contra! he
  apply h
  apply smooth_cap hp
  simpa using he

end OMA.Distribution

namespace OMA.Distribution

/-- Every level of every statistic of a fixed finite smooth part has density. -/
theorem smooth_level_density (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (w : ℕ → ℝ) (t : ℝ) :
    {n | w (smoothPart P n) ≤ t}.HasDensity {n | w (smoothPart P n) ≤ t}.lowerDensity := by
  let A := {n | w (smoothPart P n) ≤ t}
  change Tendsto (freq A) atTop (𝓝 A.lowerDensity)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact eventually_lt_of_lt_liminf ha (bounded_below A)
  · intro b hb
    let δ := (b-A.lowerDensity)/5
    have hd : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨k, hcap⟩ := cap_error P hp hd
    let E := {n : ℕ | smoothPart P (n.gcd (capMod P k)) ≠ smoothPart P n}
    let B := {n : ℕ | w (smoothPart P (n.gcd (capMod P k))) ≤ t}
    have hper : 𝓣                 (fun n => n ∈ B) (capMod P k) := by
      intro n
      simp [B]
    obtain ⟨d, hB⟩ := periodic_hasDensity (capMod_pos hp k) hper
    change Tendsto (freq B) atTop (𝓝 d) at hB
    have hab : A ⊆ B ∪ E := by
      intro n hn
      by_cases he : n ∈ E
      · exact Or.inr he
      · have heq : smoothPart P (n.gcd (capMod P k)) = smoothPart P n := Classical.not_not.mp he
        left
        change w (smoothPart P (n.gcd (capMod P k))) ≤ t
        rw [heq]
        exact hn
    have hba : B ⊆ A ∪ E := by
      intro n hn
      by_cases he : n ∈ E
      · exact Or.inr he
      · have heq : smoothPart P (n.gcd (capMod P k)) = smoothPart P n := Classical.not_not.mp he
        left
        change w (smoothPart P n) ≤ t
        rw [← heq]
        exact hn
    have hl : d-2*δ ≤ A.lowerDensity := by
      apply le_liminf_of_le (bounded_above A).isCoboundedUnder_ge
      filter_upwards [hcap, hB.eventually_const_lt (show d-δ < d by linarith)] with N hN hN'
      change d-2*δ ≤ freq A N
      change freq E N ≤ δ at hN
      linarith [freq_cover hba N]
    filter_upwards [hcap, hB.eventually_lt_const (show d < d+δ by linarith)] with N hN hN'
    change freq E N ≤ δ at hN
    have := freq_cover hab N
    dsimp [δ] at *
    linarith

theorem of_smooth_approximation (h : ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ),
    ∃ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧ ∃ w : ℕ → ℝ,
      ∀ᶠ N in atTop, freq {n | η < |ratio n - w (smoothPart P n)|} N ≤ δ) :
    type_of% @Erdos448.erdos_448.variants.hall_tenenbaum_distribution := by
  apply of_ratio_approximable
  intro η hη δ hδ
  obtain ⟨P,hp,w,hw⟩ := h η hη δ hδ
  exact ⟨fun n => w (smoothPart P n), fun t => ⟨_, smooth_level_density P hp w t⟩, hw⟩

end OMA.Distribution

namespace OMA.Distribution

open Finset
open scoped Pointwise

/-- Occupied bins contributed by the block with rough divisor e. -/
def blockBins (m e : ℕ) := m.divisors.image fun d => Nat.log 2 (d*e)

theorem bins_union (m r : ℕ) :
    ((m*r).divisors.image (Nat.log 2)) = r.divisors.biUnion (blockBins m) := by
  rw [𝔤               ]
  ext k
  simp only [𝒾               , ě             , 𝕖                 , blockBins]
  constructor
  · rintro ⟨_,⟨d,hd,e,he,rfl⟩,rfl⟩
    exact ⟨e,he,d,hd,rfl⟩
  · rintro ⟨e,he,d,hd,rfl⟩
    exact ⟨d*e,⟨d,hd,e,he,rfl⟩,rfl⟩

private theorem overlap_bound {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (I : Finset ι) (A : ι → Finset α) :
    ∑ i ∈ I, (A i).card ≤ (I.biUnion A).card +
      ∑ i ∈ I, ∑ j ∈ I, if i=j then 0 else (A i ∩ A j).card := by
  induction I using 𝕎                   with
  | empty => simp
  | @insert a I ha ih =>
    let c := fun i j => if i=j then 0 else (A i ∩ A j).card
    have hc : (A a ∩ I.biUnion A).card ≤ ∑ i ∈ I, c a i := by
      rw [inter_biUnion]
      refine card_biUnion_le.trans (sum_le_sum fun i hi => ?_)
      have hne : a ≠ i := by rintro rfl; exact ha hi
      simp [c, hne]
    have haux : ∑ i ∈ I, ∑ j ∈ I, c i j ≤ ∑ i ∈ I, ∑ j ∈ insert a I, c i j := by
      apply sum_le_sum
      intro i _
      rw [sum_insert ha]
      omega
    have hcard := card_union_add_card_inter (A a) (I.biUnion A)
    change ∑ i ∈ I, (A i).card ≤ (I.biUnion A).card + ∑ i ∈ I, ∑ j ∈ I, c i j at ih
    change ∑ i ∈ insert a I, (A i).card ≤ ((insert a I).biUnion A).card +
      ∑ i ∈ insert a I, ∑ j ∈ insert a I, c i j
    rw [sum_insert ha, Ĥ                    , sum_insert ha, sum_insert ha]
    omega

def coincidentPairs (m e e' : ℕ) := (m.divisors ×ˢ m.divisors).filter fun z =>
  Nat.log 2 (z.1*e) = Nat.log 2 (z.2*e')

theorem block_inter_le (m e e' : ℕ) :
    ((blockBins m e) ∩ (blockBins m e')).card ≤ (coincidentPairs m e e').card := by
  refine le_trans ?_ (𝓭                    (s := coincidentPairs m e e') (f := fun z => Nat.log 2 (z.1*e)))
  apply 𝓉                  
  intro k hk
  obtain ⟨⟨d,hd,hk₁⟩,⟨d',hd',hk₂⟩⟩ := (show _ ∧ _ from
    ⟨𝒾.mp                (𝕣.mp                hk).1, 𝒾.mp                (𝕣.mp                hk).2⟩)
  exact mem_image.mpr ⟨(d,d'), mem_filter.mpr ⟨mem_product.mpr ⟨hd,hd'⟩, hk₁.trans hk₂.symm⟩, hk₁⟩

/-- Excess of the pre-merge count over actual occupancy is bounded by
ordered divisor pairs from different blocks that land in the same bin. -/
theorem block_error (m r : ℕ) :
    Erdos448.tauPlus (m*r) ≤ ∑ e ∈ r.divisors, (blockBins m e).card ∧
    ∑ e ∈ r.divisors, (blockBins m e).card ≤ Erdos448.tauPlus (m*r) +
      ∑ e ∈ r.divisors, ∑ e' ∈ r.divisors, if e=e' then 0 else (coincidentPairs m e e').card := by
  rw [Erdos448.tauPlus, bins_union]
  refine ⟨card_biUnion_le, (overlap_bound r.divisors (blockBins m)).trans (Nat.add_le_add_left ?_ _)⟩
  refine sum_le_sum fun e _ => sum_le_sum fun e' _ => ?_
  split <;> first | exact le_rfl | exact block_inter_le ..

end OMA.Distribution

namespace OMA.Distribution

open Finset

theorem short_prime_mass_factor (S : Finset ℕ) {y v C : ℝ} (hC : 0 ≤ C) (hy : 1 < y) (hyv : y ≤ v)
    (hS : ∀ p ∈ S, p.Prime ∧ v ≤ (p:ℝ) ∧ (p:ℝ) ≤ C*v) :
    ∑ p ∈ S, (1:ℝ)/p ≤ C * 𝒜        4 / 𝒜        y := by
  have hv : 0 < v := by linarith
  have hlog := 𝒴            hy
  have hsum : (∑ p ∈ S, (1:ℝ)/p) * (v * 𝒜        y) ≤ Chebyshev.theta (C*v) := by
    rw [𝔦             , Chebyshev.theta_eq_sum_primesLE]
    apply le_trans (b := ∑ p ∈ S, 𝒜        p)
    · apply 𝒲                
      intro p hp
      obtain ⟨_,hvp,_⟩ := hS p hp
      have hp0 : 0 < (p:ℝ) := hv.trans_le hvp
      calc
        _ = (v / p) * 𝒜        y := by ring
        _ ≤ 1 * 𝒜        y := mul_le_mul_of_nonneg_right ((div_le_one hp0).2 hvp) hlog.le
        _ ≤ _ := by simpa using 𝒳               (by linarith : 0 < y) (hyv.trans hvp)
    · apply 𝒰                                    
      · intro p hp
        exact 𝒢.mpr                ⟨𝔇            (hS p hp).2.2,(hS p hp).1⟩
      · intro p hp _
        exact 𝒬               (by exact_mod_cast (𝒢.mp                hp).2.one_le)
  have h := hsum.trans (Chebyshev.theta_le_log4_mul_x (by positivity))
  apply (le_div_iff₀ hlog).2
  apply (mul_le_mul_iff_left₀ hv).mp
  nlinarith only [h]

theorem log_mean_le (X : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hs : ∀ n, ¬Squarefree n → f n = 0)
    (hdel : ∀ n, Squarefree n → ∀ p ∈ n.primeFactors, f n ≤ f (n/p)) :
    (∑ n ∈ 𝓋          1 X, f n * 𝒜        n) ≤
      𝒜        4 * X * ∑ m ∈ 𝓋          1 X, f m / m := by
  classical
  let I := 𝓋          1 X
  let S := I.sigma (fun n => n.primeFactors)
  let T := I.sigma (fun m => 𝒞            (X/m))
  let g (i : Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ := ⟨i.1/i.2, i.2⟩
  let F (i : Σ _ : ℕ, ℕ) := f i.1 * 𝒜        i.2
  have memS {n p : ℕ} (h : (⟨n,p⟩ : Σ _ : ℕ, ℕ) ∈ S) :
      (1 ≤ n ∧ n ≤ X) ∧ p ∈ n.primeFactors := by simpa [S,I] using h
  have hinj : 𝔂         g S := by
    rintro ⟨n,p⟩ hn ⟨m,q⟩ hm he
    obtain hpq : p = q := congrArg Sigma.snd he
    subst q
    have hd : n/p = m/p := congrArg Sigma.fst he
    have hn' := 𝓜                   (𝒵                           (memS hn).2)
    have hm' := 𝓜                   (𝒵                           (memS hm).2)
    have : n = m := by rw [← hn',hd,hm']
    subst m
    rfl
  have hsub : S.image g ⊆ T := by
    intro i hi
    obtain ⟨⟨n,p⟩,hn,rfl⟩ := 𝒾.mp                hi
    obtain ⟨⟨hn1,hnX⟩,hp⟩ := memS hn
    have hd := 𝒵                           hp
    have hpr := 𝒪                             hp
    have hm : 0 < n/p := 𝕻           (𝓈             hn1 hd) hpr.pos
    exact 𝓫.mpr                ⟨𝓇.mpr              ⟨hm,(Nat.div_le_self ..).trans hnX⟩,
      𝒢.mpr                ⟨(𝕒                     hm).2 (by change p * (n/p) ≤ X; rwa [𝓜                   hd]),hpr⟩⟩
  calc
    _ ≤ ∑ n ∈ I, ∑ p ∈ n.primeFactors, f (n/p) * 𝒜        p := by
      apply 𝒲                
      intro n _
      by_cases hn : Squarefree n
      · have he : 𝒜        n = ∑ p ∈ n.primeFactors, 𝒜        p := by
          conv_lhs => rw [← 𝒹                                   hn, 𝓯            ]
          exact 𝕲             (fun p hp => by exact_mod_cast (𝒪                             hp).ne_zero)
        rw [he, 𝒶             ]
        apply 𝒲                
        intro p hp
        apply mul_le_mul_of_nonneg_right (hdel n hn p hp)
        exact 𝒬               (by exact_mod_cast (𝒪                             hp).one_le)
      · rw [hs n hn, zero_mul]
        exact 𝔓                 fun p hp => mul_nonneg (hf _) (𝒬              
          (by exact_mod_cast (𝒪                             hp).one_le))
    _ = ∑ i ∈ S.image g, F i := by rw [𝓊                hinj]; exact Ă                 ..
    _ ≤ ∑ i ∈ T, F i := by
      apply 𝒰                                     hsub
      intro i hi _
      exact mul_nonneg (hf _) (𝒬               (by exact_mod_cast
        (𝒢.mp                (𝓫.mp                hi).2).2.one_le))
    _ = ∑ m ∈ I, f m * Chebyshev.theta (X/m : ℕ) := by
      simp only [T,F,𝕢               ,Chebyshev.theta_eq_sum_primesLE_log,𝒶             ]
    _ ≤ ∑ m ∈ I, 𝒜        4 * X * (f m / m) := by
      apply 𝒲                
      intro m hm
      have hm1 := (𝓇.mp              hm).1
      have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm1
      have hc : ((X/m : ℕ):ℝ) ≤ X / (m:ℝ) := 𝓢              
      calc
        _ ≤ f m * (𝒜        4 * ((X/m : ℕ):ℝ)) :=
          mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x (by positivity)) (hf _)
        _ ≤ f m * (𝒜        4 * (X/(m:ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by positivity)) (hf _)
        _ = _ := by ring
    _ = _ := (𝒶              ..).symm

noncomputable def squareWeight (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  if Squarefree n then ∏ p ∈ n.primeFactors, a p else 0

theorem squareWeight_harmonic (X : ℕ) (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p) :
    (∑ n ∈ 𝓋          1 X, squareWeight a n / n) ≤
      ∏ p ∈ 𝒞            X, (1 + a p / p) := by
  classical
  let S := (𝓋          1 X).filter Squarefree
  let w (s : Finset ℕ) := ∏ p ∈ s, a p / (p:ℝ)
  have hinj : 𝔂         𝔣                S := by
    intro m hm n hn h
    have hm' : Squarefree m := (𝒩.mp                 hm).2
    have hn' : Squarefree n := (𝒩.mp                 hn).2
    exact (𝒹                                   hm').symm.trans
      ((congrArg (fun s : Finset ℕ => ∏ p ∈ s, p) h).trans (𝒹                                   hn'))
  have hsub : S.image 𝔣                ⊆ (𝒞            X).powerset := by
    intro t ht
    obtain ⟨n,hn,rfl⟩ := 𝒾.mp                ht
    apply 𝓃.mpr                  
    intro p hp
    exact 𝒢.mpr                ⟨(𝓽                          hp).trans
      (𝓇.mp              (𝒩.mp                 hn).1).2, 𝒪                             hp⟩
  calc
    _ = ∑ n ∈ S, w n.primeFactors := by
      dsimp only [S]
      rw [𝓦                ]
      apply 𝒽                rfl
      intro n _
      by_cases hn : Squarefree n
      · simp only [w, squareWeight, if_pos hn, 𝓠                      ]
        rw [← 𝓯            , 𝒹                                   hn]
      · simp [squareWeight, hn]
    _ = ∑ t ∈ S.image 𝔣               , w t := (𝓊                hinj).symm
    _ ≤ ∑ t ∈ (𝒞            X).powerset, w t :=
      𝒰                                     hsub (fun _ _ _ =>
        𝒿                  (fun p _ => div_nonneg (ha p) (𝒦               _)))
    _ = _ := (𝔍                   _).symm

theorem weighted_log_sum (X : ℕ) (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ 1) :
    (∑ n ∈ 𝓋          1 X, squareWeight a n * 𝒜        n) ≤
      𝒜        4 * X * ∏ p ∈ 𝒞            X, (1 + a p / p) := by
  refine (log_mean_le X (squareWeight a) ?_ ?_ ?_).trans ?_
  · intro n
    unfold squareWeight
    split
    · exact 𝒿                  (fun p _ => ha p)
    · rfl
  · intro n hn
    simp [squareWeight, hn]
  · intro n hn p hp
    have hd := Nat.div_dvd_of_dvd (𝒵                           hp)
    simp only [squareWeight, if_pos hn, if_pos (hn.squarefree_of_dvd hd)]
    exact č                                       (𝕏                     hd hn.ne_zero)
      (fun i _ => ha i) (fun i _ _ => ha' i)

  · exact mul_le_mul_of_nonneg_left (squareWeight_harmonic X a ha) (by positivity)

theorem cutoff_product {X Y : ℕ} (hY : 2 ≤ Y) (hYX : Y ≤ X) {q : ℝ}
    (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    (∏ p ∈ 𝒞            X, (1 + (if p ≤ Y then q else 1) / p)) ≤
      𝒥        (𝒜        (𝒜        X) - (1-q) * 𝒜        (𝒜        Y) +
        (2-q)*Mertens.mertens2NatConst) := by
  apply (𝓓                            _ (fun p : ℕ =>
    div_nonneg (show 0 ≤ (if p ≤ Y then q else 1) by split <;> positivity) (𝒦               _))).trans
  apply 𝒷.mpr              
  have heq : (𝒞            X).filter (fun p => p ≤ Y) = 𝒞            Y := by
    ext p
    simp only [𝒩                , 𝒢               ]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hYX, h.2⟩,h.1⟩⟩
  have hsplit : (∑ p ∈ 𝒞            X, (if p ≤ Y then q else 1) / p) =
      (∑ p ∈ 𝒞            X, (1:ℝ)/p) - (1-q) * ∑ p ∈ 𝒞            Y, (1:ℝ)/p := by
    rw [← heq, 𝒶             , 𝓦                , ← 𝔳                     ]
    apply 𝒽                rfl
    intro p _
    split <;> ring
  rw [hsplit]
  have hx := (abs_le.mp (Mertens.abs_sum_inv_sub_log_log_le_nat X (hY.trans hYX))).2
  have hy := (abs_le.mp (Mertens.abs_sum_inv_sub_log_log_le_nat Y hY)).1
  nlinarith [mul_nonneg (sub_nonneg.mpr hq1)
    (sub_nonneg.mpr hy)]

/-- Remove the logarithm in the weighted mean by splitting at the square root.
All cutoffs and constants here are finite. -/
theorem weighted_count {X : ℕ} (hX : 2 ≤ X) (a : ℕ → ℝ)
    (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ 1) :
    (∑ n ∈ 𝓋          1 X, squareWeight a n) ≤
      𝓹         X + (2 / 𝒜        X) * (𝒜        4 * X *
        ∏ p ∈ 𝒞            X, (1 + a p / p)) := by
  classical
  let I := 𝓋          1 X
  let M := ⌊𝓹         X⌋₊
  have hlog : 0 < 𝒜        X := 𝒴            (by exact_mod_cast (show 1 < X by omega))
  have hsmall : (∑ n ∈ I, (if n ≤ M then (1:ℝ) else 0)) ≤ 𝓹         X := by
    rw [← 𝓦                , 𝓾               , nsmul_eq_mul, mul_one]
    apply le_trans (b := (M:ℝ)) _ (𝔈            (𝕨                _))
    exact_mod_cast (show (I.filter (fun n => n ≤ M)).card ≤ M by
      have hsub : I.filter (fun n => n ≤ M) ⊆ 𝓋          1 M :=
        fun n hn => 𝓇.mpr              ⟨(𝓇.mp              (𝒩.mp                 hn).1).1,
          (𝒩.mp                 hn).2⟩
      simpa using 𝓉                   hsub)
  have hmajor (n : ℕ) (hn : n ∈ I) : squareWeight a n ≤
      (if n ≤ M then (1:ℝ) else 0) + (2 / 𝒜        X) * (squareWeight a n * 𝒜        n) := by
    have hn1 := (𝓇.mp              hn).1
    have hwn : 0 ≤ squareWeight a n := by
      unfold squareWeight
      split
      · exact 𝒿                  (fun p _ => ha p)
      · rfl
    by_cases h : n ≤ M
    · rw [if_pos h]
      have hw1 : squareWeight a n ≤ 1 := by
        unfold squareWeight
        split
        · exact ď                  (fun p _ => ha p) (fun p _ => ha' p)
        · norm_num
      have hl := 𝒬               (by exact_mod_cast hn1 : (1:ℝ) ≤ n)
      exact hw1.trans (le_add_of_nonneg_right (by positivity))
    · rw [if_neg h, zero_add]
      have hn' : 𝓹         X < n := (Nat.floor_lt' (by omega)).mp (lt_of_not_ge h)
      have hl := 𝒳               (𝕯.mpr             (by positivity)) hn'.le
      rw [𝕱             (𝒦               _)] at hl
      have hc : 1 ≤ 2/𝒜        X * 𝒜        n := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog]
        linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) hwn]
  have h := 𝒲                 hmajor
  rw [𝔀                     , ← 𝒶             ] at h
  exact h.trans (add_le_add hsmall
    (mul_le_mul_of_nonneg_left (weighted_log_sum X a ha ha') (by positivity)))

theorem residual_weighted_count {R Y : ℕ} (hY : 2 ≤ Y) (hR : Y ≤ R)
    {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    (∑ n ∈ 𝓋          1 R, squareWeight (fun p => if p ≤ Y then q else 1) n) ≤
      (2 + 2 * 𝒜        4 * 𝒥        ((2-q)*Mertens.mertens2NatConst)) *
        R * 𝒥        (-(1-q)*𝒜        (𝒜        Y)) := by
  let v := (1-q)*𝒜        (𝒜        Y)
  have hR2 : (2:ℝ) ≤ R := by exact_mod_cast hY.trans hR
  have hY2 : (2:ℝ) ≤ Y := by exact_mod_cast hY
  have hRpos : 0 < (R:ℝ) := by linarith
  have hlogR := 𝒴            (show (1:ℝ) < R by linarith)
  have hlogY := 𝒴            (show (1:ℝ) < Y by linarith)
  have hroot : 1 ≤ 𝓹         R := (ı               ).mpr (by linarith)
  have hLY : 𝒜        Y ≤ 2 * 𝓹         R := by
    have h := 𝓖                          (𝕯.mpr             hRpos)
    rw [𝕱             hRpos.le] at h
    linarith [𝒳               (by linarith : 0 < (Y:ℝ)) (by exact_mod_cast hR : (Y:ℝ) ≤ R)]
  have hv : 𝒥        v ≤ 2 * 𝓹         R := by
    by_cases h : 0 ≤ 𝒜        (𝒜        Y)
    · apply le_trans _ hLY
      rw [← 𝔄            hlogY]
      exact 𝒷.mpr               (show v ≤ 𝒜        (𝒜        Y) by dsimp [v]; nlinarith)
    · have hn : v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_not_ge h)
      linarith [ŀ.mpr                   hn]
  have hsqrt : 𝓹         R ≤ 2 * R * 𝒥        (-v) := by
    rw [Ľ           , ← div_eq_mul_inv, le_div_iff₀ (𝓷            _)]
    nlinarith [mul_le_mul_of_nonneg_left hv (𝕨                R), Ħ            hRpos.le]
  have he := cutoff_product hY hR hq hq1
  have he' : (∏ p ∈ 𝒞            R, (1+(if p ≤ Y then q else 1)/p)) ≤
      𝒜        R * 𝒥        (-v) * 𝒥        ((2-q)*Mertens.mertens2NatConst) := by
    simpa only [v, sub_eq_add_neg, 𝓆           , 𝔄            hlogR] using he
  have hw := weighted_count (hY.trans hR) (fun p => if p ≤ Y then q else 1)
    (fun _ => by split <;> linarith) (fun _ => by split <;> linarith)
  have h4 : 0 ≤ 𝒜        4 := 𝒬               (by norm_num)
  apply hw.trans
  change _ ≤ _ * R * 𝒥        (-(1-q)*𝒜        (𝒜        Y))
  rw [neg_mul]
  calc
    _ ≤ 2 * R * 𝒥        (-v) + (2 / 𝒜        R) * (𝒜        4 * R *
        (𝒜        R * 𝒥        (-v) * 𝒥        ((2-q)*Mertens.mertens2NatConst))) := by gcongr

    _ = _ := by dsimp [v]; field_simp

/-- The cutoff may exceed the cofactor. Every prime divisor of an integer
in the sum is at most the cofactor bound. -/
theorem residual_weighted_count_min {R Y : ℕ} (hY : 2 ≤ Y) (hR : 2 ≤ R)
    {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    (∑ n ∈ Icc 1 R, squareWeight (fun p => if p ≤ Y then q else 1) n) ≤
      (2 + 2 * 𝒜        4 * 𝒥        ((2-q)*Mertens.mertens2NatConst)) *
        R * 𝒥        (-(1-q)*𝒜        (𝒜        (min R Y : ℕ))) := by
  refine le_trans (le_of_eq ?_) (residual_weighted_count (le_min hR hY) (min_le_left R Y) hq hq1)
  apply sum_congr rfl
  intro n hn
  unfold squareWeight
  split
  · apply prod_congr rfl
    intro p hp
    simp [(𝓽                          hp).trans (mem_Icc.mp hn).2]
  · rfl

noncomputable def phaseOccupancy (m : ℕ) (t : ℝ) : ℕ :=
  (m.divisors.image fun d : ℕ => ⌊𝓅         2 d + t⌋).card

noncomputable def phaseMean (m : ℕ) : ℝ :=
  ∫ t in (0:ℝ)..1, (phaseOccupancy m t : ℝ) / m.divisors.card

theorem phaseOccupancy_add_int (m : ℕ) (t : ℝ) (k : ℤ) :
    phaseOccupancy m (t+k) = phaseOccupancy m t := by
  unfold phaseOccupancy
  simp_rw [← add_assoc, Int.floor_add_intCast]
  let A := m.divisors.image fun d : ℕ => ⌊𝓅         2 d + t⌋
  calc
    _ = (A.image (fun z : ℤ => z+k)).card := congrArg 𝕀           (𝕗                  ..).symm
    _ = _ := card_image_of_injective _ (add_left_injective k)


theorem phaseOccupancy_fract (m : ℕ) (t : ℝ) :
    phaseOccupancy m (𝓛         t) = phaseOccupancy m t := by
  simpa using (phaseOccupancy_add_int m (𝓛         t) ⌊t⌋).symm

theorem phaseOccupancy_block {e : ℕ} (he : 0 < e) (m : ℕ) :
    phaseOccupancy m (𝓛         (𝓅         2 e)) = (blockBins m e).card := by
  rw [phaseOccupancy_fract]
  have eqs : m.divisors.image (fun d : ℕ => ⌊𝓅         2 d + 𝓅         2 e⌋) =
      (blockBins m e).image (fun n : ℕ => (n : ℤ)) := by
    rw [blockBins, 𝕗                 ]
    apply 𝕘                 
    intro d hd
    have hd' := 𝒯                       hd
    change ⌊𝓅         2 d + 𝓅         2 e⌋ = (Nat.log 2 (d*e) : ℤ)
    rw [← ķ             (𝓮.mpr                hd'.ne') (𝓮.mpr                he.ne'), ← 𝓺           ]
    have hpos : 1 ≤ ((d*e : ℕ):ℝ) := 𝔪.mpr               (𝓱           hd' he)
    exact ((Int.natCast_floor_eq_floor (Ķ                (by norm_num : 1 < (2:ℝ)) hpos)).symm).trans
      (congrArg (fun k : ℕ => (k:ℤ)) (ĵ                          2 (d*e)))
  exact (congrArg 𝕀           eqs).trans (card_image_of_injective _ Nat.cast_injective)

theorem phaseOccupancy_le (m : ℕ) (t : ℝ) : phaseOccupancy m t ≤ m.divisors.card :=
  card_image_le

/-- The finitely many potential phase changes on one period. -/
noncomputable def phaseBreaks (m : ℕ) : Finset ℝ :=
  m.divisors.image fun d : ℕ => 1 - 𝓛         (𝓅         2 d)

theorem phaseOccupancy_piecewise {m : ℕ} {s t : ℝ}
    (hs : s ∈ Set.Ico 0 1) (ht : t ∈ Set.Ico 0 1)
    (h : ∀ x ∈ phaseBreaks m, x ≤ s ↔ x ≤ t) :
    phaseOccupancy m s = phaseOccupancy m t := by
  apply congrArg 𝕀          
  apply 𝕘                 
  intro d hd
  let u := 𝓅         2 d
  have hx := h _ (mem_image_of_mem (fun d : ℕ => 1 - 𝓛         (𝓅         2 d)) hd)
  change 1 - 𝓛         u ≤ s ↔ 1 - 𝓛         u ≤ t at hx
  have hf (v : ℝ) (hv : v ∈ Set.Ico 0 1) :
      ⌊u+v⌋ = ⌊u⌋ + (if 1 - 𝓛         u ≤ v then 1 else 0) := by
    have h₁ := Int.fract_nonneg u
    have h₂ := Int.fract_lt_one u
    have h₃ := hv.1
    have h₄ := hv.2
    unfold 𝓛         at *
    split <;> apply Int.floor_eq_iff.mpr <;> push_cast <;> constructor <;> linarith
  change ⌊u+s⌋ = ⌊u+t⌋
  simp only [hf s hs, hf t ht, hx]

/-- Pre-merge occupancy, expressed as an average over the rough divisors. -/
noncomputable def blockAverage (m r : ℕ) : ℝ :=
  (∑ e ∈ r.divisors, (phaseOccupancy m (𝓛         (𝓅         2 e)):ℝ)) /
    ((m*r).divisors.card:ℝ)

theorem blockAverage_error (m r : ℕ) :
    ratio (m*r) ≤ blockAverage m r ∧
    blockAverage m r - ratio (m*r) ≤
      (∑ e ∈ r.divisors, ∑ f ∈ r.divisors, if e=f then 0 else (coincidentPairs m e f).card : ℕ) /
      ((m*r).divisors.card:ℝ) := by
  obtain ⟨hl,hu⟩ := block_error m r
  have hsum : (∑ e ∈ r.divisors, (phaseOccupancy m (𝓛         (𝓅         2 e)):ℝ)) =
      (∑ e ∈ r.divisors, (blockBins m e).card : ℕ) := by
    push_cast
    exact sum_congr rfl fun e he => by rw [phaseOccupancy_block (𝒯                       he)]
  rw [blockAverage, hsum, ratio, ← sub_div]
  constructor
  · gcongr
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact sub_le_iff_le_add'.mpr (by exact_mod_cast hu)

theorem of_block_estimates (B : Finset ℕ → ℕ → ℝ)
    (collision : ∀ η > (0:ℝ), ∀ δ > (0:ℝ), ∃ P : Finset ℕ,
      (∀ p ∈ P, Nat.Prime p) ∧ ∀ᶠ N in atTop, freq {n | η < |ratio n - B P n|} N ≤ δ)
    (mixing : ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) → ∀ η > (0:ℝ), ∀ δ > (0:ℝ),
      ∀ᶠ N in atTop, freq {n | η < |B P n - phaseMean (smoothPart P n)|} N ≤ δ) :
    type_of% @Erdos448.erdos_448.variants.hall_tenenbaum_distribution := by
  apply of_smooth_approximation
  intro η hη δ hδ
  obtain ⟨P,hP,hc⟩ := collision (η/2) (half_pos hη) (δ/2) (half_pos hδ)
  refine ⟨P,hP,phaseMean,?_⟩
  filter_upwards [hc, mixing P hP (η/2) (half_pos hη) (δ/2) (half_pos hδ)] with N h₁ h₂
  have cover : {n | η < |ratio n - phaseMean (smoothPart P n)|} ⊆
      {n | η/2 < |ratio n - B P n|} ∪ {n | η/2 < |B P n - phaseMean (smoothPart P n)|} := by
    intro n hn
    change η/2 < _ ∨ η/2 < _
    change η < _ at hn
    by_contra! h
    linarith [abs_sub_le (ratio n) (B P n) (phaseMean (smoothPart P n))]
  exact (freq_cover cover N).trans (by linarith)

end OMA.Distribution
namespace OMA.Distribution

def Powerful (d : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ d → p ^ 2 ∣ d

theorem powerful_split (n : ℕ) : 0 < n →
    ∃ d m : ℕ, 0 < d ∧ n = d * m ∧ d.Coprime m ∧ Squarefree m ∧ Powerful d := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro _
    by_cases hk1 : k = 1
    · subst hk1
      refine ⟨1, p, one_pos, by simp, 𝕠                    p, hp.squarefree, ?_⟩
      intro q hq hqd
      have := 𝓈             one_pos hqd
      have := hq.two_le
      omega
    · refine ⟨p ^ k, 1, pow_pos hp.pos k, by simp, Nat.coprime_one_right _, squarefree_one, ?_⟩
      intro q hq hqd
      have hqp : q = p := (𝓙                          hq hp).mp (hq.dvd_of_dvd_pow hqd)
      subst hqp
      exact pow_dvd_pow q (by omega)
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | one =>
    intro _
    refine ⟨1, 1, one_pos, by simp, 𝕠                    1, squarefree_one, ?_⟩
    intro q hq hqd
    have := 𝓈             one_pos hqd
    have := hq.two_le
    omega
  | coprime a b ha hb hab iha ihb =>
    intro _
    obtain ⟨d₁, m₁, hd₁, rfl, hc₁, hs₁, hp₁⟩ := iha (by omega)
    obtain ⟨d₂, m₂, hd₂, rfl, hc₂, hs₂, hp₂⟩ := ihb (by omega)
    have h12 : Nat.Coprime d₁ m₂ :=
      (hab.coprime_dvd_right (dvd_mul_left m₂ d₂)).coprime_dvd_left (dvd_mul_right d₁ m₁)
    have h21 : Nat.Coprime d₂ m₁ :=
      (hab.symm.coprime_dvd_right (dvd_mul_left m₁ d₁)).coprime_dvd_left (dvd_mul_right d₂ m₂)
    have hmm : Nat.Coprime m₁ m₂ :=
      (hab.coprime_dvd_right (dvd_mul_left m₂ d₂)).coprime_dvd_left (dvd_mul_left m₁ d₁)
    refine ⟨d₁ * d₂, m₁ * m₂, 𝓱           hd₁ hd₂, by ring, ?_, ?_, ?_⟩
    · exact 𝕿                    (𝔩                     hc₁ h12) (𝔩                     h21 hc₂)
    · exact (𝓻                  hmm).mpr ⟨hs₁, hs₂⟩
    · intro q hq hqd
      rcases (𝖃                 hq).mp hqd with h | h
      · exact Dvd.dvd.mul_right (hp₁ q hq h) d₂
      · exact Dvd.dvd.mul_left (hp₂ q hq h) d₁
/-- A uniform finite exponential-moment bound for divisibility by distinct
primes. Taking constant local weight z−1 gives the upper tail of the number
of small prime factors. -/
theorem prime_moment (X : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p) :
    (∑ i ∈ 𝒱            X, ∏ p ∈ P, (1 + if p ∣ i+1 then a p else 0)) ≤
      X * ∏ p ∈ P, (1 + a p / p) := by
  classical
  have hlocal (D : Finset ℕ) (hD : D ∈ P.powerset) (i : ℕ) :
      (∏ p ∈ D, (if p ∣ i+1 then a p else 0)) =
        if (∏ p ∈ D, p) ∣ i+1 then ∏ p ∈ D, a p else 0 := by
    by_cases h : ∀ p ∈ D, p ∣ i+1
    · have hsub : D ⊆ (i+1).primeFactors :=
        fun p hp => 𝓘.mpr                    ⟨hP p (𝓃.mp                   hD hp),h p hp,by omega⟩
      have hdiv := (Ē                              _ _ (fun p : ℕ => p) hsub).trans
        (Nat.prod_primeFactors_dvd _)
      rw [if_pos hdiv]
      exact 𝓧                 rfl fun p hp => if_pos (h p hp)
    · push Not at h
      obtain ⟨p,hp,hnd⟩ := h
      have hnot : ¬(∏ p ∈ D, p) ∣ i+1 := fun hd =>
        hnd ((𝔴                      (fun k : ℕ => k) hp).trans hd)
      rw [if_neg hnot]
      exact đ                   hp (if_neg hnd)
  simp_rw [𝔍                  ]
  rw [𝔃              , 𝒶             ]
  apply 𝒲                
  intro D hD
  simp_rw [hlocal D hD, ← 𝓦                ]
  rw [𝓾               , nsmul_eq_mul, 𝔖                 , 𝓠                      , ← 𝓯            ]
  calc
    _ ≤ ((X:ℝ) / (∏ p ∈ D, p : ℕ)) * ∏ p ∈ D, a p :=
      mul_le_mul_of_nonneg_right 𝓢               (𝒿                  fun p _ => ha p)
    _ = _ := by ring

def omegaLE (Y n : ℕ) : ℕ := ((𝒞            Y).filter (fun p => p ∣ n)).card

/-- Uniform finite tail estimate for the exceptional set, in exponential
form. Its exponent is strictly negative when z = b = 5/4. -/
theorem exceptional_count (X Y : ℕ) (hY : 2 ≤ Y) {z : ℝ} (hz : 1 < z) (b : ℝ) :
    (((𝒱            X).filter (fun i =>
      b * 𝒜        (𝒜        Y) < omegaLE Y (i+1))).card : ℝ) ≤
      X * 𝒥        ((z-1) * Mertens.mertens2NatConst +
        (z-1-b*𝒜        z) * 𝒜        (𝒜        Y)) := by
  classical
  let P := 𝒞            Y
  let I := (𝒱            X).filter (fun i => b * 𝒜        (𝒜        Y) < omegaLE Y (i+1))
  let u := b * 𝒜        (𝒜        Y) * 𝒜        z
  have hz0 : 0 < z := by linarith
  have hzlog := 𝒴            hz
  have hmoment := prime_moment X P (fun _ hp => (𝒢.mp                hp).2)
    (fun _ => z-1) (fun _ => by linarith)
  have he (i : ℕ) : (∏ p ∈ P, (1 + if p ∣ i+1 then z-1 else 0)) =
      z^(omegaLE Y (i+1)) := by
    unfold omegaLE
    rw [← 𝔔                ]
    rw [𝕔                 ]
    apply 𝓧                 rfl
    intro p _
    split <;> ring
  simp_rw [he] at hmoment
  have hmark : (I.card:ℝ) * 𝒥        u ≤ ∑ i ∈ 𝒱            X, z^(omegaLE Y (i+1)) := by
    calc
      _ = ∑ _i ∈ I, 𝒥        u := by simp
      _ ≤ ∑ i ∈ I, z^(omegaLE Y (i+1)) := by
        apply 𝒲                
        intro i hi
        rw [← 𝔛                , 𝓰                    hz0]
        apply 𝒷.mpr              
        dsimp [u]
        simpa [mul_comm (𝒜        z)] using
          (mul_le_mul_of_nonneg_right (𝒩.mp                 hi).2.le hzlog.le)
      _ ≤ _ := 𝒰                                     (𝕃                    ..)
        (fun i _ _ => pow_nonneg hz0.le _)
  have hp := 𝓓                            P (f := fun p => (z-1)/p)
    (fun p => div_nonneg (by linarith) (𝒦               _))
  have hsum : (∑ p ∈ P, (z-1)/(p:ℝ)) ≤ (z-1)*(Mertens.mertens2NatConst + 𝒜        (𝒜        Y)) := by
    have hm := (abs_le.mp (Mertens.abs_sum_inv_sub_log_log_le_nat Y hY)).2
    calc
      _ = (z-1)*∑ p ∈ P, (1:ℝ)/p := by rw [𝒶             ]; apply 𝒽                rfl; intros; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp [P]; linarith) (by linarith)
  have hall := (hmark.trans hmoment).trans
    (mul_le_mul_of_nonneg_left (hp.trans (𝒷.mpr               hsum)) (𝒦               X))
  change (I.card:ℝ) ≤ _
  apply (mul_le_mul_iff_left₀ (𝓷            u)).mp
  calc
    _ ≤ (X:ℝ) * 𝒥        ((z-1)*(Mertens.mertens2NatConst + 𝒜        (𝒜        Y))) := hall
    _ = ((X:ℝ) * 𝒥        ((z-1)*Mertens.mertens2NatConst +
        (z-1-b*𝒜        z)*𝒜        (𝒜        Y))) * 𝒥        u := by
      rw [mul_assoc (X:ℝ) _ (𝒥        u), ← 𝓆           ]
      congr 2
      dsimp [u]
      ring

/-- Choose a support D and then the primes of D placed on the first side of
an ordered coprime pair. The number of orientations cancels the pair weight. -/
theorem sum_orientations (P : Finset ℕ) (w : ℕ → ℝ) :
    (∑ D ∈ P.powerset, ∑ _A ∈ D.powerset, (1/2 : ℝ)^D.card * ∏ p ∈ D, w p) =
      ∏ p ∈ P, (1+w p) := by
  rw [𝔍                  ]
  apply 𝒽                rfl
  intro D _
  rw [𝓾               , nsmul_eq_mul, ġ                   , 𝔟           , 𝔮             ,
    ← mul_assoc, ← mul_pow]
  norm_num

theorem decay_exponents :
    0 < (5/4 : ℝ) * 𝒜        (5/4) - 1/4 ∧
    1/12 < (1/2 : ℝ) + (5/4) * 𝒜        (3/4) := by
  constructor
  · have h := 𝔭                          (by norm_num : 0 < (5/4 : ℝ)⁻¹) (by norm_num)
    rw [𝕴           ] at h
    norm_num at h
    linarith
  · have h := 𝔭                          (by norm_num : 0 < (3/4 : ℝ)⁻¹) (by norm_num)
    rw [𝕴           ] at h
    norm_num at h
    linarith
theorem squareWeight_mul {a : ℕ → ℝ} {s r : ℕ} (h : Squarefree (s*r)) :
    squareWeight a (s*r) = squareWeight a s * squareWeight a r := by
  classical
  have hc := 𝓐                             h
  obtain ⟨hs,hr⟩ := (𝓻                  hc).mp h
  rw [squareWeight, if_pos h, 𝕜                    hs.ne_zero hr.ne_zero,
    ĉ                 hc.disjoint_primeFactors, squareWeight, if_pos hs, squareWeight, if_pos hr]

private theorem prime_weight {n Y : ℕ} (hn : Squarefree n) (q : ℝ) :
    squareWeight (fun p => if p ≤ Y then q else 1) n = q^(omegaLE Y n) := by
  classical
  have sets : n.primeFactors.filter (· ≤ Y) = (𝒞            Y).filter (· ∣ n) := by
    ext p
    simp only [𝒩                ,Nat.mem_primeFactors_of_ne_zero hn.ne_zero,𝒢               ]
    tauto
  rw [squareWeight, if_pos hn, omegaLE, ← sets, ← 𝔔                , 𝕔                 ]

private theorem ordinary_multiplier {n Y : ℕ} {q b : ℝ} (hn : Squarefree n)
    (hq : 0 < q) (hq1 : q ≤ 1) (ho : (omegaLE Y n:ℝ) ≤ b*𝒜        (𝒜        Y)) :
    1 ≤ 𝒥        (-(b*𝒜        (𝒜        Y)*𝒜        q)) *
      squareWeight (fun p => if p ≤ Y then q else 1) n := by
  rw [prime_weight hn, ← 𝔛                , 𝓰                    hq, ← 𝓆           ]
  apply ĳ.mpr                  
  nlinarith [mul_le_mul_of_nonpos_right ho (Ĺ               hq.le hq1)]

/-- Count ordinary squarefree multiples of one fixed small support. All prime weights
on the support are retained and the residual factor is counted at the integer cutoff. -/
theorem ordinary_multiples {X Y s : ℕ} {q b : ℝ} (hY : 2 ≤ Y) (hR : 2 ≤ X/s)
    (_hs : 0 < s) (hq : 0 < q) (hq1 : q ≤ 1) :
    (((𝒱            X).filter (fun i => s ∣ i+1 ∧ Squarefree (i+1) ∧
      (omegaLE Y (i+1):ℝ) ≤ b * 𝒜        (𝒜        Y))).card:ℝ) ≤
      ((𝒥        (-(b*𝒜        (𝒜        Y)*𝒜        q)) *
       (2 + 2 * 𝒜        4 * 𝒥        ((2-q)*Mertens.mertens2NatConst))) *
        𝒥        (-(1-q)*𝒜        (𝒜        (min (X/s) Y : ℕ)))) *
      ((X:ℝ)/s * squareWeight (fun p => if p ≤ Y then q else 1) s) := by
  classical
  let a (p : ℕ) := if p ≤ Y then q else 1
  let L := 𝒥        (-(b*𝒜        (𝒜        Y)*𝒜        q))
  let S := (𝒱            X).filter (fun i => s ∣ i+1 ∧ Squarefree (i+1) ∧
    (omegaLE Y (i+1):ℝ) ≤ b * 𝒜        (𝒜        Y))
  let r (i : ℕ) := (i+1)/s
  have fac {i} (hi : i ∈ S) : s*r i = i+1 := 𝓜                   (𝒩.mp                 hi).2.1
  have nonneg (v : ℕ) : 0 ≤ squareWeight a v := by
    unfold squareWeight
    split
    · apply 𝒿                 
      intro p _
      dsimp [a]
      split <;> positivity
    · rfl
  have range : S.image r ⊆ 𝓋          1 (X/s) := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := 𝒾.mp                hu
    apply 𝓇.mpr             
    constructor
    · by_contra! h
      have h0 : r i = 0 := by omega
      have := fac hi
      simp [h0] at this
    · exact Nat.div_le_div_right (𝓬.mp                (𝒩.mp                 hi).1)
  have inj : 𝔂         r S := by
    intro i hi j hj e
    have h := (fac hi).symm.trans ((congrArg (s*·) e).trans (fac hj))
    omega
  have per {i} (hi : i ∈ S) : 1 ≤ (L*squareWeight a s)*squareWeight a (r i) := by
    obtain ⟨_,_,hf,ho⟩ := 𝒩.mp                 hi
    have h := ordinary_multiplier hf hq hq1 ho
    have hsf : Squarefree (s*r i) := (fac hi).symm ▸ hf
    change 1 ≤ L*squareWeight a (i+1) at h
    rw [← fac hi, squareWeight_mul hsf, ← mul_assoc] at h
    exact h
  have h4 : 0 ≤ 𝒜        4 := 𝒬               (by norm_num)
  have hL : 0 ≤ L := 𝓑               _
  let C := 2 + 2 * 𝒜        4 * 𝒥        ((2-q)*Mertens.mertens2NatConst)
  let V := 𝒥        (-(1-q)*𝒜        (𝒜        (min (X/s) Y : ℕ)))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hV : 0 ≤ V := 𝓑               _
  calc
    (S.card:ℝ) = ∑ _ ∈ S, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ S, (L*squareWeight a s)*squareWeight a (r i) :=
      𝒲                 (fun _ hi => per hi)
    _ = (L*squareWeight a s) * ∑ m ∈ S.image r, squareWeight a m := by
      rw [𝓊                inj, 𝒶             ]
    _ ≤ (L*squareWeight a s) * (C * ((X/s:ℕ):ℝ) * V) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hL (nonneg _))
      exact (𝒰                                     range (fun m _ _ => nonneg m)).trans
        (residual_weighted_count_min hY hR hq.le hq1)
    _ ≤ (L*squareWeight a s) * (C * ((X:ℝ)/s) * V) := by
      gcongr
      · exact mul_nonneg hL (nonneg _)
      · exact 𝓢              
    _ = _ := by dsimp [C,L,V,a]; ring
def supportValue (D : Finset ℕ) := ∏ p ∈ D, p

noncomputable def eligible (K : ℕ) (y : ℝ) (Y : ℕ) (D A : Finset ℕ) : Finset ℕ :=
  (𝒞            Y).filter fun p => y < p ∧ p * supportValue A < K * supportValue (D \ A)
    ∧ supportValue (D \ A) < K * (p * supportValue A)

private theorem supportValue_pos {D P : Finset ℕ} (h : D ⊆ P) (hp : ∀ p ∈ P, Nat.Prime p) :
    0 < supportValue D := 𝔡               (fun p hi => (hp p (h hi)).pos)


theorem eligible_mass (K : ℕ) (hK : 0 < K) {y : ℝ} (hy : 1 < y) {Y : ℕ} {D A : Finset ℕ}
    (hD : D ⊆ 𝒞            Y) (hA : A ⊆ D) :
    ∑ p ∈ eligible K y Y D A, (1:ℝ)/p ≤ (K:ℝ)^2 * 𝒜        4 / 𝒜        y := by
  let a : ℝ := supportValue A
  let b : ℝ := supportValue (D \ A)
  have ha : 0 < a := by
    dsimp [a]
    exact_mod_cast supportValue_pos (hA.trans hD) (fun _ h => (𝒢.mp                h).2)
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  apply short_prime_mass_factor _ (sq_nonneg _) hy (le_max_left y (b/(K*a)))
  intro p hp
  obtain ⟨hpr,h1,h2,h3⟩ := 𝒩.mp                 hp
  have hl : b < K*((p:ℝ)*a) := by dsimp [b,a]; exact_mod_cast h3
  have hu : (p:ℝ)*a < K*b := by dsimp [b,a]; exact_mod_cast h2
  have lo : b/(K*a) ≤ p := by rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨(𝒢.mp                hpr).2,max_le h1.le lo,?_⟩
  calc
    (p:ℝ) ≤ (K:ℝ)^2*(b/(K*a)) := by
      rw [show (K:ℝ)^2*(b/(K*a)) = K*b/a by field_simp]
      exact (le_div_iff₀ ha).mpr hu.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right ..) (sq_nonneg _)

noncomputable def scaleContribution (K : ℕ) (y : ℝ) (Y n : ℕ) : ℝ :=
  ∑ D ∈ (𝒞            Y).powerset, ∑ A ∈ D.powerset, ∑ p ∈ eligible K y Y D A,
    if p * supportValue D ∣ n then (1/2:ℝ)^D.card else 0

def reducedPairs (K n : ℕ) : Finset (ℕ × ℕ) :=
  (n.divisors ×ˢ n.divisors).filter fun z =>
    z.1.Coprime z.2 ∧ z.1*z.2 ∣ n ∧ z.1 < K*z.2 ∧ z.2 < K*z.1

def largestFactor (z : ℕ × ℕ) := (z.1*z.2).primeFactors.sup id

private theorem largest_mem {z : ℕ × ℕ} (h : 0 < largestFactor z) :
    largestFactor z ∈ (z.1*z.2).primeFactors := by
  have hne : (z.1*z.2).primeFactors.Nonempty := by
    by_contra! he
    simp only [largestFactor, he, Ā               , Nat.bot_eq_zero, lt_self_iff_false] at h
  simpa only [Set.image_id, ĝ             , largestFactor] using
    (𝖟                          (f := id) hne)

private theorem squarefree_tau {s : ℕ} (hs : Squarefree s) :
    s.divisors.card = 2^s.primeFactors.card := by
  rw [𝕫                 hs.ne_zero, ← 𝔔                ]
  exact 𝓧                 rfl (fun p hp => by
    rw [Nat.factorization_eq_one_of_squarefree hs (𝒪                             hp)
      (𝒵                           hp)])

private abbrev Label := Sigma (fun _ : Finset ℕ => Sigma (fun _ : Finset ℕ => ℕ))

private def label (z : ℕ × ℕ) : Label :=
  ⟨(z.1*z.2).primeFactors.erase (largestFactor z),z.1.primeFactors.erase (largestFactor z),largestFactor z⟩

private def decode (e : Label) : ℕ × ℕ :=
  (e.2.2 * supportValue e.2.1, supportValue (e.1 \ e.2.1))

private theorem label_properties {K n : ℕ} (hs : Squarefree n) {z : ℕ × ℕ}
    (hz : z ∈ reducedPairs K n) (hpos : 0 < largestFactor z) (hleft : largestFactor z ∣ z.1) :
    decode (label z) = z ∧ largestFactor z * supportValue (label z).1 = z.1*z.2 ∧
      (z.1*z.2).divisors.card = 2^((label z).1.card+1) := by
  have hs' := hs.squarefree_of_dvd (𝒩.mp                 hz).2.2.1
  have hc := (𝒩.mp                 hz).2.1
  obtain ⟨ha,hb⟩ := (𝓻                  hc).mp hs'
  let p := largestFactor z
  have hp : p ∈ (z.1*z.2).primeFactors := largest_mem hpos
  have hpa : p ∈ z.1.primeFactors := 𝓘.mpr                   
    ⟨𝒪                             hp,hleft,ha.ne_zero⟩
  have hdiff : (label z).1 \ (label z).2.1 = z.2.primeFactors := by
    change ((z.1*z.2).primeFactors.erase p) \ (z.1.primeFactors.erase p) = _
    rw [𝕜                    ha.ne_zero hb.ne_zero]
    have hdis := 𝕄.mp                    hc.disjoint_primeFactors
    ext x
    simp only [Ę               , 𝔜               , Ė               ]
    grind
  have prodErase {v : ℕ} (hv : Squarefree v) (hpv : p ∈ v.primeFactors) :
      p * supportValue (v.primeFactors.erase p) = v :=
    (Ĕ                     _ (fun i : ℕ => i) hpv).trans (𝒹                                   hv)
  refine ⟨Prod.ext (prodErase ha hpa) ?_,prodErase hs' hp,?_⟩
  · change supportValue ((label z).1 \ (label z).2.1) = _
    rw [hdiff]
    exact 𝒹                                   hb
  · rw [squarefree_tau hs']
    congr 1
    exact (Ģ                         hp).symm

noncomputable def orientedPairs (K n Y : ℕ) (y : ℝ) :=
  (reducedPairs K n).filter fun z => y < largestFactor z ∧ largestFactor z ≤ Y ∧ largestFactor z ∣ z.1

theorem oriented_bound {K n Y : ℕ} {y : ℝ} (hy : 1 < y) (hs : Squarefree n) :
    (∑ z ∈ orientedPairs K n Y y, (2:ℝ)/(z.1*z.2).divisors.card) ≤ scaleContribution K y Y n := by
  classical
  let S := orientedPairs K n Y y
  let T : Finset Label := (𝒞            Y).powerset.sigma fun D =>
    D.powerset.sigma fun A => eligible K y Y D A
  let w (e : Label) : ℝ := if e.2.2 * supportValue e.1 ∣ n then (1/2:ℝ)^e.1.card else 0
  have data {z : ℕ × ℕ} (hz : z ∈ S) := (𝒩.mp                 hz)
  have pos {z : ℕ × ℕ} (hz : z ∈ S) : 0 < largestFactor z := by
    have h := (data hz).2.1
    exact_mod_cast (show (0:ℝ) < largestFactor z by linarith)
  have key {z : ℕ × ℕ} (hz : z ∈ S) := label_properties hs (data hz).1 (pos hz) (data hz).2.2.2
  have sub : S.image label ⊆ T := by
    intro e he
    obtain ⟨z,hz,rfl⟩ := 𝒾.mp                he
    have h := data hz
    have hr := (𝒩.mp                 h.1).2
    have hp := largest_mem (pos hz)
    have hdec := (key hz).1
    have h1 := congrArg Prod.fst hdec
    have h2 := congrArg Prod.snd hdec
    change (label z).2.2 * supportValue (label z).2.1 = z.1 at h1
    change supportValue ((label z).1 \ (label z).2.1) = z.2 at h2
    apply 𝓫.mpr               
    constructor
    · apply 𝓃.mpr                  
      intro p hmem
      have hi := Ě                       hmem
      exact 𝒢.mpr                ⟨(𝔫             (f := id) hi).trans h.2.2.1,
        𝒪                             hi⟩
    · apply 𝓫.mpr               
      constructor
      · apply 𝓃.mpr                  
        intro p hmem
        obtain ⟨hne,ha⟩ := 𝔜.mp                hmem
        exact 𝔜.mpr                ⟨hne,𝕏                     (dvd_mul_right ..)
          (hs.squarefree_of_dvd hr.2.1).ne_zero ha⟩
      · apply 𝒩.mpr                
        refine ⟨𝒢.mpr                ⟨h.2.2.1,𝒪                             hp⟩,h.2.1,?_,?_⟩
        · simpa only [h1,h2] using hr.2.2.1
        · simpa only [h1,h2] using hr.2.2.2
  have inj : 𝔂         label S := fun a ha b hb hab =>
    (key ha).1.symm.trans ((congrArg decode hab).trans (key hb).1)
  calc
    _ = ∑ e ∈ S.image label, w e := by
      rw [𝓊                inj]
      apply 𝒽                rfl
      intro z hz
      have h := key hz
      have hd : (label z).2.2 * supportValue (label z).1 ∣ n :=
        h.2.1 ▸ (𝒩.mp                 (data hz).1).2.2.1
      dsimp only [w]
      rw [if_pos hd, h.2.2, pow_succ, 𝓺           , 𝔟           ]
      norm_num only [𝔮             , div_pow, one_pow]
      field_simp
    _ ≤ ∑ e ∈ T, w e := 𝒰                                     sub (fun _ _ _ => by
      dsimp [w]; split <;> positivity)
    _ = _ := by simp [T, w, 𝕢               , scaleContribution]
private noncomputable def pairMass (z : ℕ × ℕ) := (1:ℝ)/((z.1*z.2).divisors.card:ℝ)

private theorem swap_reduced {K n : ℕ} {z : ℕ × ℕ} (hz : z ∈ reducedPairs K n) :
    z.swap ∈ reducedPairs K n := by
  obtain ⟨hab,hcop,hd,h1,h2⟩ := 𝒩.mp                 hz
  obtain ⟨ha,hb⟩ := 𝓸.mp                  hab
  exact 𝒩.mpr                 ⟨𝓸.mpr                  ⟨hb,ha⟩,
    hcop.symm,by simpa [𝓏           ] using hd,h2,h1⟩

theorem scale_pair_bound {K n Y : ℕ} {y : ℝ} (hs : Squarefree n) (hy : 1 < y) :
    (∑ z ∈ (reducedPairs K n).filter (fun z => y < largestFactor z ∧ largestFactor z ≤ Y),
      pairMass z) ≤ scaleContribution K y Y n := by
  classical
  let T := orientedPairs K n Y y
  let S := (reducedPairs K n).filter (fun z => y < largestFactor z ∧ largestFactor z ≤ Y)
  have sub : S ⊆ T ∪ T.image Prod.swap := by
    intro z hz
    obtain ⟨hr,hl,hu⟩ := 𝒩.mp                 hz
    have hpos : 0 < largestFactor z := by exact_mod_cast (show (0:ℝ) < largestFactor z by linarith)
    have hm := largest_mem hpos
    have hp := 𝒪                             hm
    rcases hp.dvd_mul.mp (𝒵                           hm) with h | h
    · exact 𝔅                     _ (𝒩.mpr                 ⟨hr,hl,hu,h⟩)
    · have he : largestFactor z.swap = largestFactor z := by simp [largestFactor,𝓏           ]
      apply 𝔁                     
      exact 𝒾.mpr                ⟨z.swap,𝒩.mpr                
        ⟨swap_reduced hr,he ▸ hl, he ▸ hu, he ▸ h⟩,z.swap_swap⟩
  have hw (z : ℕ × ℕ) : 0 ≤ pairMass z := by dsimp [pairMass]; positivity
  calc
    _ ≤ ∑ z ∈ T ∪ T.image Prod.swap, pairMass z :=
      𝒰                                     sub (fun z _ _ => hw z)
    _ ≤ (∑ z ∈ T, pairMass z) + ∑ z ∈ T.image Prod.swap, pairMass z := by
      have h := ā                      (s₁ := T) (s₂ := T.image Prod.swap) (f := pairMass)
      linarith [𝔓                 (s := T ∩ T.image Prod.swap) (fun z _ => hw z)]
    _ = ∑ z ∈ T, (2:ℝ)/(z.1*z.2).divisors.card := by
      rw [𝓊                (fun _ _ _ _ e => Prod.swap_injective e), ← 𝔀                     ]
      apply 𝒽                rfl
      intro z _
      simp only [pairMass, Prod.fst_swap, Prod.snd_swap, 𝓏            z.2 z.1]
      ring
    _ ≤ _ := oriented_bound hy hs


def markedClose (K n r : ℕ) := (n.divisors ×ˢ n.divisors).filter fun z =>
  z.1 < K*z.2 ∧ z.2 < K*z.1 ∧ z.1.gcd r ≠ z.2.gcd r

def markedReduced (K n r : ℕ) := (reducedPairs K n).filter fun z => ¬(z.1*z.2).Coprime r

theorem markedClose_le_lifts (K n r : ℕ) :
    (markedClose K n r).card ≤ ∑ z ∈ markedReduced K n r, (n/(z.1*z.2)).divisors.card := by
  classical
  let lifts (z : ℕ × ℕ) := (n/(z.1*z.2)).divisors.image (fun g => (z.1*g,z.2*g))
  have sub : markedClose K n r ⊆ (markedReduced K n r).biUnion lifts := by
    rintro ⟨x,y⟩ hz
    obtain ⟨hxy,e₁,e₂,hdiff⟩ := 𝒩.mp                 hz
    obtain ⟨hx,hy⟩ := 𝓸.mp                  hxy
    have hx' := (𝓁.mp                hx).1
    have hy' := (𝓁.mp                hy).1
    have hn := (𝓁.mp                hx).2
    have hx0 := (𝒯                       hx).ne'
    have hy0 := (𝒯                       hy).ne'
    let g := x.gcd y
    let a := x/g
    let b := y/g
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (𝒻                  hx0)
    have hgx : g ∣ x := Nat.gcd_dvd_left .. 
    have hgy : g ∣ y := 𝕩                 ..
    have hgn := hgx.trans hx'
    have hax : a*g = x := 𝕥                  hgx
    have hby : b*g = y := 𝕥                  hgy
    have hc : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
    have ha : a ∣ n/g := (𝓨                       hgn).mpr (by simpa [𝓏           , hax, 𝓏            g a] using hx')
    have hb : b ∣ n/g := (𝓨                       hgn).mpr (by simpa [𝓏           , hby, 𝓏            g b] using hy')
    have hd : g*(a*b) ∣ n := (𝓨                       hgn).mp (hc.mul_dvd_of_dvd_of_dvd ha hb)
    have hab : a*b ∣ n := (dvd_mul_left ..).trans hd
    have hgne : n/(a*b) ≠ 0 := (𝕻           (𝓈             (𝒻                  hn) hab)
      (𝕐                     hab (𝒻                  hn))).ne'
    have ca : a < K*b := (𝕝                    hg).mp (by simpa only [hax,𝔵            ,hby] using e₁)
    have cb : b < K*a := (𝕝                    hg).mp (by simpa only [hax,𝔵            ,hby] using e₂)
    have hmark : ¬(a*b).Coprime r := by
      intro c
      apply hdiff
      rw [← hax,← hby,𝓎                               g (c.coprime_dvd_left (dvd_mul_right a b)),
        𝓎                               g (c.coprime_dvd_left (dvd_mul_left b a))]
    refine 𝕖.mpr                  ⟨(a,b), 𝒩.mpr                 ⟨𝒩.mpr                
      ⟨𝓸.mpr                  ⟨𝓁.mpr                ⟨(dvd_mul_right ..).trans hab,hn⟩,
        𝓁.mpr                ⟨(dvd_mul_left ..).trans hab,hn⟩⟩,hc,hab,ca,cb⟩,hmark⟩,?_⟩
    apply 𝒾.mpr               
    exact ⟨g,𝓁.mpr                ⟨(𝓨                       hab).mpr (by simpa [𝓏           ] using hd),hgne⟩,
      Prod.ext hax hby⟩
  exact (𝓉                   sub).trans (ģ.trans                     
    (𝒲                 (fun _ _ => 𝓭                   )))

noncomputable def markedSum (K n r : ℕ) : ℝ :=
  ∑ z ∈ markedReduced K n r, 1 / ((z.1*z.2).divisors.card : ℝ)

theorem markedClose_div_le {K r n : ℕ} (hn : Squarefree n) :
    ((markedClose K n r).card:ℝ)/n.divisors.card ≤ markedSum K n r := by
  have hpos (v : ℕ) (hv : v ≠ 0) : 0 < (v.divisors.card:ℝ) := by
    exact_mod_cast 𝕦.mpr               ⟨1,𝓂.mpr                    hv⟩
  apply (div_le_iff₀ (hpos n hn.ne_zero)).mpr
  rw [markedSum, 𝔦             ]
  apply le_trans (b := ∑ z ∈ markedReduced K n r, ((n/(z.1*z.2)).divisors.card:ℝ)) (by exact_mod_cast markedClose_le_lifts K n r)
  apply 𝒲                
  intro z hz
  let s := z.1*z.2
  have hd : s ∣ n := (𝒩.mp                 (𝒩.mp                 hz).1).2.2.1
  have hsn : s*(n/s) = n := 𝓜                   hd
  have hc : s.Coprime (n/s) := 𝓐                             (by rwa [hsn])
  have hτ : (n.divisors.card:ℝ) = s.divisors.card * ((n/s).divisors.card:ℝ) := by
    exact_mod_cast (congrArg (fun v : ℕ => v.divisors.card) hsn.symm).trans hc.card_divisors_mul
  change ((n/s).divisors.card:ℝ) ≤ 1/(s.divisors.card:ℝ)*n.divisors.card
  rw [hτ, ← mul_assoc, one_div_mul_cancel (hpos s ((𝕐                     hd (𝒻                  hn.ne_zero)).ne')).ne', one_mul]

end OMA.Distribution

namespace OMA.Distribution
open Finset

private theorem lt_twice_of_log_eq {x y : ℕ} (hy : y ≠ 0) (e : Nat.log 2 x = Nat.log 2 y) :
    x < 2*y := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
  rw [e, pow_succ] at h
  linarith [Nat.pow_log_le_self 2 hy]

theorem cross_pairs_le_marked {m r : ℕ} (hc : m.Coprime r) :
    (∑ e ∈ r.divisors, ∑ f ∈ r.divisors, if e=f then 0 else (coincidentPairs m e f).card)
      ≤ (markedClose 2 (m*r) r).card := by
  classical
  let U := (r.divisors ×ˢ r.divisors).filter fun z => z.1 ≠ z.2
  let T := U.sigma fun z => coincidentPairs m z.1 z.2
  let enc (z : (Σ _ : ℕ × ℕ, ℕ × ℕ)) := (z.2.1*z.1.1,z.2.2*z.1.2)
  have data {z} (hz : z ∈ T) := 𝓫.mp                hz
  have ge {z} (hz : z ∈ T) : (enc z).1.gcd r = z.1.1 ∧ (enc z).2.gcd r = z.1.2 := by
    obtain ⟨hu,hz'⟩ := data hz
    obtain ⟨he,hf⟩ := mem_product.mp (mem_filter.mp hu).1
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hz').1
    exact ⟨𝔧                             (hc.coprime_dvd_left (𝒸                       ha)) (𝒸                       he),
      𝔧                             (hc.coprime_dvd_left (𝒸                       hb)) (𝒸                       hf)⟩
  have inj : 𝔂         enc T := by
    rintro ⟨⟨e,f⟩,⟨a,b⟩⟩ hi ⟨⟨e',f'⟩,⟨a',b'⟩⟩ hj heq
    obtain ⟨hi₁,hi₂⟩ := ge hi
    obtain ⟨hj₁,hj₂⟩ := ge hj
    rw [heq] at hi₁ hi₂
    obtain rfl : e=e' := hi₁.symm.trans hj₁
    obtain rfl : f=f' := hi₂.symm.trans hj₂
    obtain ⟨he,hf⟩ := mem_product.mp (mem_filter.mp (data hi).1).1
    have ha : a = a' := 𝔯                          (𝒯                       he) (congrArg Prod.fst heq)
    have hb : b = b' := 𝔯                          (𝒯                       hf) (congrArg Prod.snd heq)
    cases ha; cases hb; rfl
  have sub : T.image enc ⊆ markedClose 2 (m*r) r := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    obtain ⟨hu,hv'⟩ := data hv
    obtain ⟨hprod,hne⟩ := mem_filter.mp hu
    obtain ⟨he,hf⟩ := mem_product.mp hprod
    obtain ⟨hab,hlog⟩ := mem_filter.mp hv'
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    have mult {a e : ℕ} (ha : a ∈ m.divisors) (he : e ∈ r.divisors) : a*e ∈ (m*r).divisors :=
      𝓁.mpr                ⟨Nat.mul_dvd_mul (𝒸                       ha) (𝒸                       he),
        mul_ne_zero (𝓁.mp                ha).2 (𝓁.mp                he).2⟩
    have h₁ := mult ha he
    have h₂ := mult hb hf
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h₁,h₂⟩,lt_twice_of_log_eq (𝒯                       h₂).ne' hlog,
      lt_twice_of_log_eq (𝒯                       h₁).ne' hlog.symm,by rwa [(ge hv).1,(ge hv).2]⟩
  calc
    _ = T.card := by
      simp only [T,U,card_sigma,sum_filter,sum_product]
      apply sum_congr rfl
      intro e _
      apply sum_congr rfl
      intro f _
      by_cases h : e=f <;> simp [h]
    _ = (T.image enc).card := (card_image_of_injOn inj).symm
    _ ≤ _ := 𝓉                   sub

theorem blockAverage_reduced {m r : ℕ} (hs : Squarefree (m*r)) :
    blockAverage m r - ratio (m*r) ≤ markedSum 2 (m*r) r :=
  (blockAverage_error m r).2.trans ((div_le_div_of_nonneg_right
    (by exact_mod_cast cross_pairs_le_marked (𝓐                             hs)) (𝒦               _)).trans
    (markedClose_div_le hs))

end OMA.Distribution

namespace OMA.Distribution
open Finset

/-- The upper endpoint of the support interval is retained until after
the logarithmic restriction on the second side has been extracted. -/
theorem near_window_geometry {X s a b K T : ℝ} (hK : 0 < K) (ha : 0 < a) (hb : 0 < b)
    (hs : s = a*b) (hlo : 𝒜        X - T ≤ 𝒜        s) (hhi : s ≤ X)
    (h₁ : a ≤ K*b) (h₂ : b ≤ K*a) :
    (𝒜        X - T - 𝒜        K)/2 ≤ 𝒜        b ∧
    𝒜        b ≤ (𝒜        X + 𝒜        K)/2 := by
  rw [hs, 𝓩            ha.ne' hb.ne'] at hlo
  have hx := 𝒳               (mul_pos ha hb) (hs ▸ hhi)
  rw [𝓩            ha.ne' hb.ne'] at hx
  have h₃ := 𝒳               ha h₁
  have h₄ := 𝒳               hb h₂
  rw [𝓩            hK.ne' hb.ne'] at h₃
  rw [𝓩            hK.ne' ha.ne'] at h₄
  constructor <;> linarith

noncomputable def halfMass (A : Finset ℕ) : ℝ := ∏ p ∈ A, (1/(2*p):ℝ)
noncomputable def logSupport (A : Finset ℕ) : ℝ := ∑ p ∈ A, 𝒜        (p:ℝ)

theorem halfMass_total_sq (Y : ℕ) (hY : 2 ≤ Y) :
    (∑ A ∈ (𝒞            Y).powerset, halfMass A)^2 ≤
      𝒥        Mertens.mertens2NatConst * 𝒜        Y := by
  have heq : (∑ A ∈ (𝒞            Y).powerset, halfMass A) =
      ∏ p ∈ 𝒞            Y, (1 + 1/(2*p):ℝ) := (prod_one_add _).symm
  rw [heq]
  have h := 𝓓                            (𝒞            Y)
    (fun p : ℕ => show 0 ≤ (1/(2*p):ℝ) by positivity)
  have h' := pow_le_pow_left₀ (prod_nonneg (fun _ _ => by positivity)) h 2
  refine h'.trans ?_
  rw [sq, ← 𝓆           , ← 𝔄            (𝒴            (show 1 < (Y:ℝ) by exact_mod_cast hY)),
    ← 𝓆           ]
  apply 𝒷.mpr              
  rw [← sum_add_distrib]
  simp_rw [show ∀ p : ℕ, (1/(2*p):ℝ)+1/(2*p)=1/p by intro p; ring]
  linarith [(abs_le.mp (Mertens.abs_sum_inv_sub_log_log_le_nat Y hY)).2]

/-- Harmonic bound for independent squarefree sides when the logarithm
of the second side belongs to an interval above one quarter of log X. -/
theorem near_scale_mass {X y a W : ℝ} {Y : ℕ} (hY : 2 ≤ Y) (hW : 0 ≤ W)
    (hx : 0 < 𝒜        X) (hy : 0 < 𝒜        y) (ha : 𝒜        X/4 ≤ a)
    (hYy : 𝒜        Y ≤ 2*𝒜        y) {C : ℝ} (hC : 0 ≤ C) :
    (C / 𝒜        y) *
      (∑ A ∈ (𝒞            Y).powerset, halfMass A) *
      (∑ B ∈ (𝒞            Y).powerset with a ≤ logSupport B ∧ logSupport B ≤ a+W, halfMass B) ≤
      8*C*𝒥        Mertens.mertens2NatConst * (W+2*Mertens.mertens1Const+1)/𝒜        X := by
  let H := ∑ A ∈ (𝒞            Y).powerset, halfMass A
  let L := ∑ B ∈ (𝒞            Y).powerset with a ≤ logSupport B ∧ logSupport B ≤ a+W, halfMass B
  let E := W+2*Mertens.mertens1Const+1
  have hH : 0 ≤ H := sum_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity
  have hL : 0 ≤ L := sum_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity
  have hE : 0 ≤ E := by dsimp [E]; linarith [Mertens.mertens1Const_nonneg]
  have hw : a*L ≤ E*H := squarefree_window _ (fun _ hp => (𝒢.mp                hp).2) a W hW
  have h₁ := (mul_le_mul_of_nonneg_right ha hL).trans hw
  have h₂ := mul_le_mul_of_nonneg_right h₁ hH
  have h₃ := mul_le_mul_of_nonneg_left ((halfMass_total_sq Y hY).trans
    (mul_le_mul_of_nonneg_left hYy (𝓑               _))) hE
  change C/𝒜        y*H*L ≤ _*E/𝒜        X
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hy hx]
  have h₄ : H*L*𝒜        X ≤ 8*𝒥        Mertens.mertens2NatConst*E*𝒜        y := by
    change E*H^2 ≤ _ at h₃
    nlinarith only [h₂,h₃]
  nlinarith only [mul_le_mul_of_nonneg_left h₄ hC]

end OMA.Distribution

open Filter Topology Finset
namespace OMA.Distribution

private theorem local_phase_factor {z : ℂ} {a c : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hc : c ≤ 1) (hz : ‖z‖ = a) (hz' : z.re = a*c) :
    ‖1-z‖ ≤ (1-a) * 𝒥        (4*a*(1-c)) := by
  have hsq : ‖1-z‖^2 = (1-a)^2 + 2*a*(1-c) := by
    rw [← 𝓗                        , 𝖏                 ]
    simp [𝓗                        , hz, hz']
    ring
  have ha2 : 1/4 ≤ (1-a)^2 := by nlinarith [mul_nonneg (show 0 ≤ 1/2-a by linarith) (show 0 ≤ 3/2-a by linarith)]
  have h₁ : 0 ≤ 4*a*(1-c) := by positivity
  have h₂ := 𝓴                   (4*a*(1-c))
  have h₃ : 0 ≤ 1-a := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left h₂ h₃)
  have h₄ := mul_nonneg (sub_nonneg.mpr ha2) h₁
  nlinarith [sq_nonneg ((1-a)*(4*a*(1-c))), mul_nonneg h₃ h₁, norm_nonneg (1-z)]

private theorem prime_factor_bound (p : 𝓌         ) (σ t : ℝ) (hσ : 1 < σ) :
    ‖(1 - (p:ℂ)^(-(σ:ℂ)))⁻¹‖ ≤
      𝒥        (4*((1-𝓀        (t*𝒜        p))/(p:ℝ))) *
      ‖(1 - (p:ℂ)^(-((σ:ℂ)+t*Complex.I)))⁻¹‖ := by
  let a := (p:ℝ)^(-σ)
  let z := (p:ℂ)^(-((σ:ℂ)+t*Complex.I))
  have hp : 1 < (p:ℝ) := by exact_mod_cast p.prop.one_lt
  have hp0 := zero_lt_one.trans hp
  have ha : 0 < a := 𝓔                    hp0 _
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast p.prop.two_le
  have hap : a ≤ 1/(p:ℝ) := by
    simpa [a,one_div,Ī             hp0.le] using 𝔞                                hp.le (show -σ ≤ -1 by linarith)
  have ha2 : a ≤ 1/2 := hap.trans (one_div_le_one_div_of_le (by norm_num) hp2)
  have hr : (p:ℂ)^(-(σ:ℂ)) = (a:ℂ) := by
    simpa [a] using (𝖌                   hp0.le (-σ)).symm
  have hz : ‖z‖ = a := by
    simp [z, 𝔒                                p.prop.pos, a]
  have hz' : z.re = a * 𝓀        (t*𝒜        p) := by
    rw [show z = 𝔚           (𝔙           (p:ℂ) * (-((σ:ℂ)+t*Complex.I))) from
      𝓲                           (by exact_mod_cast p.prop.ne_zero) _, 𝕧             ]
    have he := 𝔐                  hp0.le
    change ((𝒜        (p:ℝ):ℝ):ℂ) = 𝔙           (p:ℂ) at he
    simp only [← he, 𝖔             , 𝖕             , 𝖑             , 𝖒             , 𝖙             , 𝖚             , 𝖉                , 𝖋                , 𝖜           , 𝖝           ]
    simp [a, 𝓰                    hp0, mul_comm t]
  have hz0 : 0 < ‖1-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by
    intro h
    rw [← h,norm_one] at hz
    linarith))
  have h := local_phase_factor ha.le ha2 (𝓳               _) hz hz'
  have hc : 0 ≤ 1-𝓀        (t*𝒜        p) := sub_nonneg.mpr (𝓳               _)
  have hlt : 0 < 1-a := by linarith
  rw [hr, norm_inv, ← 𝓶                 , ← 𝓵                 , 𝓒                ,
    𝓚               , abs_of_pos hlt, norm_inv]
  change (1-a)⁻¹ ≤ _ * ‖1-z‖⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ hz0, inv_mul_eq_div, div_le_iff₀ hlt, mul_comm _ (1-a)]
  refine h.trans (mul_le_mul_of_nonneg_left (𝒷.mpr               ?_) hlt.le)
  have := mul_le_mul_of_nonneg_right hap hc
  linarith only [show a*(1-𝓀        (t*𝒜        p)) ≤ (1-𝓀        (t*𝒜        p))/(p:ℝ) by
    simpa [div_eq_mul_inv, mul_comm] using this]

open MeasureTheory in
/-- Abel summation followed by replacing floor(x) by x. On x > 1 the
resulting integrand has norm bounded by x to the power minus two. -/
private theorem zeta_integral_error {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s - s/(s-1)‖ ≤ ‖s‖ := by
  have hz := LSeries_eq_mul_integral' (fun _ : ℕ => (1:ℂ)) zero_le_one hs (by
    simpa using (Asymptotics.isBigO_refl (fun n : ℕ => (n:ℝ)) atTop))
  have hval : riemannZeta s = s * ∫ x : ℝ in Ioi 1, (⌊x⌋₊:ℂ)*(x:ℂ)^(-(s+1)) := by
    rw [← LSeries_one_eq_riemannZeta hs]
    change LSeries (fun _ => (1:ℂ)) s = _
    simpa using hz
  let f (x : ℝ) := ((⌊x⌋₊:ℂ)-(x:ℂ))*(x:ℂ)^(-(s+1))
  have hmain {x : ℝ} (hx : 1 < x) : (x:ℂ)*(x:ℂ)^(-(s+1)) = (x:ℂ)^(-s) := by
    calc
      _ = (x:ℂ)^((1:ℂ)+(-(s+1))) := by
        rw [𝖗                _ _ (by exact_mod_cast (zero_lt_one.trans hx).ne'),𝖖               ]
      _ = _ := by congr 1; ring
  have hbound {x : ℝ} (hx : 1 < x) : ‖f x‖ ≤ x^(-(2:ℝ)) := by
    have hx0 := zero_lt_one.trans hx
    have herr : ‖(⌊x⌋₊:ℂ)-(x:ℂ)‖ ≤ 1 := by
      rw [← 𝔱                     ,← 𝓵                 , 𝓒                ,𝓚               ,
        abs_of_nonpos (sub_nonpos.mpr (𝔈            hx0.le))]
      linarith [𝕟                    x]
    dsimp only [f]
    rw [norm_mul,𝖎                                   hx0]
    exact (mul_le_mul_of_nonneg_right herr (ĩ                hx0.le _)).trans
      (by rw [one_mul]; apply 𝔞                                hx.le; simp; linarith)
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : -(2:ℝ) < -1) zero_lt_one
  have hfi : IntegrableOn f (Ioi 1) := by
    have hmeas : Measurable f := by
      dsimp [f]
      apply Measurable.mul
      · exact ((measurable_of_countable (f := fun n : ℕ => (n:ℂ))).comp Nat.measurable_floor).sub 𝖘.measurable                        
      · fun_prop
    apply hi.mono' hmeas.aestronglyMeasurable
    exact (ae_restrict_mem measurableSet_Ioi).mono fun _ hx => hbound hx
  have hn := norm_integral_le_of_norm_le hi ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx => hbound hx)
  rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one] at hn
  norm_num at hn
  have hm := integrableOn_Ioi_cpow_of_lt (a := -s) (by simpa using hs) zero_lt_one
  have hsplit : (∫ x : ℝ in Ioi 1, (⌊x⌋₊:ℂ)*(x:ℂ)^(-(s+1))) =
      (∫ x : ℝ in Ioi 1, f x) + (s-1)⁻¹ := by
    have hh := integral_Ioi_cpow_of_lt (a := -s) (by simpa using hs) (c := (1:ℝ)) zero_lt_one
    have h' : (∫ x : ℝ in Ioi 1, (x:ℂ)^(-s)) = (s-1)⁻¹ := by
      rw [hh]; simp only [𝓶                 ,𝕡               ]
      rw [show -s+1 = -(s-1) by ring, div_eq_mul_inv,inv_neg]; ring
    rw [← h',← integral_add hfi hm]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only [f]
    rw [← hmain hx]
    ring
  rw [hval,hsplit,div_eq_mul_inv,mul_add,add_sub_cancel_right,norm_mul]
  simpa using mul_le_mul_of_nonneg_left hn (norm_nonneg s)



open MeasureTheory in
private theorem zeta_ratio_unbounded {t : ℝ} (ht : t ≠ 0) (M : ℝ) (hM : 0 ≤ M)
    (bound : ∀ σ : ℝ, 1 < σ → ‖riemannZeta (σ:ℂ)‖ ≤ M*‖riemannZeta ((σ:ℂ)+t*Complex.I)‖) :
    False := by
  let C := (2+|t|)/|t| + (2+|t|)
  have ht' : 0 < |t| := abs_pos.mpr ht
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let B := M*C+4
  have hB : 0 < B := by dsimp [B]; positivity
  let σ := 1+1/B
  have hσ : 1 < σ := by dsimp [σ]; linarith [one_div_pos.mpr hB]
  have hσ2 : σ ≤ 2 := by
    dsimp [σ]
    have h₁ : 1 ≤ B := by dsimp [B]; linarith [mul_nonneg hM hC]
    linarith [one_div_le_one_div_of_le zero_lt_one h₁]
  let s : ℂ := σ+t*Complex.I
  have him : s.im = t := by simp [s]
  have hre : s.re = σ := by simp [s]
  have hsn : ‖s‖ ≤ 2+|t| := by
    refine (norm_add_le _ _).trans ?_
    simp [𝓒                ,𝓚               ,abs_of_pos (zero_lt_one.trans hσ),hσ2]
  have hsd : |t| ≤ ‖s-1‖ := by simpa [him] using 𝖛                      (s-1)
  have hZ := zeta_integral_error (s := s) (hre ▸ hσ)
  have hZj : ‖riemannZeta s‖ ≤ C := by
    have hj := norm_sub_le (riemannZeta s - s/(s-1)) (-(s/(s-1)))
    simp only [sub_neg_eq_add,sub_add_cancel,norm_neg] at hj
    have hd : ‖s/(s-1)‖ ≤ (2+|t|)/|t| := by
      rw [norm_div]
      exact div_le_div₀ (by positivity) hsn ht' hsd
    exact hj.trans ((add_le_add (hZ.trans hsn) hd).trans_eq (add_comm ..))
  have hR := zeta_integral_error (s := (σ:ℂ)) hσ
  have hlow := norm_sub_le (riemannZeta (σ:ℂ)) (riemannZeta (σ:ℂ)-(σ:ℂ)/((σ:ℂ)-1))
  rw [sub_sub_cancel,norm_div,← 𝓶                 ,← 𝓵                 , 𝓒                ,𝓒                ,
    𝓚               ,𝓚               ,abs_of_pos (zero_lt_one.trans hσ),abs_of_pos (sub_pos.mpr hσ)] at hlow
  have hid : σ / (σ-1) = B+1 := by dsimp [σ]; field_simp; ring
  rw [hid] at hlow
  rw [𝓒                ,𝓚               ,abs_of_pos (zero_lt_one.trans hσ)] at hR
  have hu := (bound σ hσ).trans (mul_le_mul_of_nonneg_left hZj hM)
  rw [𝓵                 ,𝓶                 ] at hlow
  dsimp only [B] at hlow
  linarith


/-- The oscillating prime harmonic mass is unbounded at every nonzero frequency. -/
theorem prime_phase_divergence {t : ℝ} (ht : t ≠ 0) :
    ∀ M : ℝ, ∃ P : Finset 𝓌         , M < ∑ p ∈ P, (1-𝓀        (t*𝒜        p))/(p:ℝ) := by
  by_contra! h
  obtain ⟨M,hM⟩ := h
  have bound (σ : ℝ) (hσ : 1 < σ) : ‖riemannZeta (σ:ℂ)‖ ≤
      𝒥        (4*M) * ‖riemannZeta ((σ:ℂ)+t*Complex.I)‖ := by
    apply le_of_tendsto_of_tendsto
      (riemannZeta_eulerProduct_hasProd (s := (σ:ℂ)) (by simpa)).norm
      (tendsto_const_nhds.mul (riemannZeta_eulerProduct_hasProd
        (s := (σ:ℂ)+t*Complex.I) (by simpa)).norm)
    apply Eventually.of_forall
    intro P
    have h := prod_le_prod (s := P) (fun _ _ => norm_nonneg _) (fun p _ => prime_factor_bound p σ t hσ)
    rw [prod_mul_distrib, ← 𝕵           , ← mul_sum] at h
    exact h.trans (mul_le_mul_of_nonneg_right (𝒷.mpr               (by linarith [hM P])) (by positivity))
  exact zeta_ratio_unbounded ht _ (𝓑               _) bound

end OMA.Distribution

namespace OMA.Distribution

/-- Local cancellation from primes above any prescribed bound makes the
CRT majorant's expected value arbitrarily small. -/
theorem small_singleton_product {t : ℝ} (ht : t ≠ 0) (y : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finset 𝓌         , (∀ p ∈ P, y < (p:ℕ)) ∧
      ∏ p ∈ P, (1 - (1 - |𝓀        (t*𝒜        p/2)|)*(1/(p:ℝ)-1/(p:ℝ)^2)) < ε := by
  let w (p : 𝓌         ) := (1-𝓀        (t*𝒜        p))/(p:ℝ)
  let v (p : 𝓌         ) := (1-|𝓀        (t*𝒜        p/2)|)*(1/(p:ℝ)-1/(p:ℝ)^2)
  have hv (p : 𝓌         ) : w p ≤ 8*v p := by
    let u := t*𝒜        p/2
    have hx : |𝓀        u| ≤ 1 := abs_le.mpr ⟨𝕙                   _,𝓳               _⟩
    have hs := sq_abs (𝓀        u)
    have hd : 𝓀        (t*𝒜        p) = 2*(𝓀        u)^2-1 := by
      rw [← Ł               ]; congr 1; dsimp [u]; ring
    have h₁ : 1-𝓀        (t*𝒜        p) ≤ 4*(1-|𝓀        u|) := by
      rw [hd]
      nlinarith [sq_nonneg (1-|𝓀        u|)]
    have hp : (2:ℝ) ≤ p := by exact_mod_cast p.prop.two_le
    have hp' : 0 < (p:ℝ) := by linarith
    change _ ≤ 8*((1-|𝓀        u|)*(1/(p:ℝ)-1/(p:ℝ)^2))
    dsimp only [w]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h₁ hp'.le, mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ (p:ℝ)-2 by linarith)]
  let S := (𝒞            y).subtype Nat.Prime
  obtain ⟨T,hT⟩ := prime_phase_divergence ht ((∑ p ∈ S, w p) - 8*𝒜        ε)
  let P := T \ S
  have hP : ∀ p ∈ P, y < (p:ℕ) := by
    intro p hp
    have := (mem_sdiff.mp hp).2
    by_contra! hn
    exact this (ė.mpr                  (𝒢.mpr                ⟨hn,p.prop⟩))
  refine ⟨P,hP,?_⟩
  have hpos (p : 𝓌         ) : 0 ≤ w p := div_nonneg (sub_nonneg.mpr (𝓳               _)) (𝒦               _)
  have h₁ : ∑ p ∈ T ∩ S, w p ≤ ∑ p ∈ S, w p :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right (fun p _ _ => hpos p)
  have h₂ : (∑ p ∈ P, w p) + ∑ p ∈ T ∩ S, w p = ∑ p ∈ T, w p := by
    rw [← sum_union (by dsimp [P]; exact disjoint_sdiff_self_left.mono_right inter_subset_right)]
    exact congrArg (fun U : Finset 𝓌          => ∑ p ∈ U, w p) (ć                        T S)
  have h₃ := sum_le_sum (s := P) (fun p _ => hv p)
  rw [← mul_sum] at h₃
  change _ < ∑ p ∈ T, w p at hT
  have hv1 (p : 𝓌         ) : v p ≤ 1 := by
    have hp : (2:ℝ) ≤ p := by exact_mod_cast p.prop.two_le
    have hpp : 0 < (p:ℝ) := by linarith
    have hb : 1/(p:ℝ) ≤ 1 := (div_le_one hpp).mpr (by linarith)
    dsimp [v]
    have ha := abs_le.mpr ⟨𝕙                   (t*𝒜        p/2), 𝓳               _⟩
    exact mul_le_one₀ (by linarith [abs_nonneg (𝓀        (t*𝒜        p/2))])
      (by rw [sub_nonneg, one_div_le_one_div (by positivity) hpp]; nlinarith)
      (by linarith [show 0 ≤ 1/(p:ℝ)^2 by positivity])
  calc
    (∏ p ∈ P, (1-v p)) ≤ ∏ p ∈ P, 𝒥        (-v p) :=
      prod_le_prod (fun p _ => sub_nonneg.mpr (hv1 p)) (fun p _ => by linarith [𝓴                   (-v p)])
    _ < ε := by
      rw [← 𝕵           , sum_neg_distrib, ← 𝔄            hε]
      exact Ŀ.mpr               (by linarith)

end OMA.Distribution

open Finset Filter Topology
namespace OMA.Distribution

noncomputable def divisorCoeff (t : ℝ) (n : ℕ) : ℂ :=
  (∑ d ∈ n.divisors, (d:ℂ)^((t:ℂ)*Complex.I)) / n.divisors.card

theorem divisorCoeff_mul (t : ℝ) {m n : ℕ} (hc : m.Coprime n) :
    divisorCoeff t (m*n) = divisorCoeff t m * divisorCoeff t n := by
  unfold divisorCoeff
  rw [hc.card_divisors_mul, 𝓺           , div_mul_div_comm]
  congr 1
  rw [𝔤               , ĕ             , 𝓊                hc.mul_injOn_divisors, sum_mul_sum]
  simp [sum_product, 𝖓                               ]

theorem divisorCoeff_factorization (t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    divisorCoeff t n = ∏ p ∈ n.primeFactors, divisorCoeff t (p^n.factorization p) := by
  exact (Nat.multiplicative_factorization (divisorCoeff t) (fun _ _ => divisorCoeff_mul t)
    (by simp [divisorCoeff]) hn).trans (Nat.prod_factorization_eq_prod_primeFactors _)

theorem norm_divisorCoeff_le_one (t : ℝ) (n : ℕ) : ‖divisorCoeff t n‖ ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [divisorCoeff]
  have hc : 0 < n.divisors.card := card_pos.mpr ⟨1, 𝓂.mpr                    hn⟩
  rw [divisorCoeff, norm_div, 𝖍                   , div_le_one (by positivity)]
  refine (norm_sum_le ..).trans ?_
  have h (d : ℕ) (hd : d ∈ n.divisors) : ‖(d:ℂ)^((t:ℂ)*Complex.I)‖ = 1 := by
    simp [𝔒                                (𝒯                       hd)]
  simp [sum_congr rfl h]

theorem norm_divisorCoeff_prime (t : ℝ) {p : ℕ} (hp : p.Prime) :
    ‖divisorCoeff t p‖ = |𝓀        (t*𝒜        p/2)| := by
  have he := 𝔐                  (𝒦               p)
  change ((𝒜        p:ℝ):ℂ) = 𝔙           (p:ℂ) at he
  let u := t*𝒜        p
  have hpow : (p:ℂ)^((t:ℂ)*Complex.I) = 𝔚           ((u:ℂ)*Complex.I) := by
    rw [𝓲                           (by exact_mod_cast hp.ne_zero), ← he]
    congr 1
    dsimp [u]
    push_cast
    ring
  have hnorm : ‖1+𝔚           ((u:ℂ)*Complex.I)‖^2 = 4*(𝓀        (u/2))^2 := by
    rw [← 𝓗                        , 𝖐                 ]
    simp [𝓗                        , 𝕧             , ł          ]
    ring_nf
  have hp' := hp.ne_one.symm
  rw [divisorCoeff, hp.divisors, sum_insert (by simpa using hp'), sum_singleton,
    𝔉           , 𝕡               , card_insert_of_notMem (by simpa using hp'), 𝔷                    , hpow, norm_div]
  norm_num
  nlinarith [sq_abs (𝓀        (u/2)), abs_nonneg (𝓀        (u/2)),
    norm_nonneg (1+𝔚           ((u:ℂ)*Complex.I))]

/-- Retaining only exact first powers from a finite set majorizes the coefficient. -/
theorem divisorCoeff_majorant (t : ℝ) {n : ℕ} (hn : n ≠ 0) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    ‖divisorCoeff t n‖ ≤ ∏ p ∈ P,
      (if n.factorization p = 1 then |𝓀        (t*𝒜        p/2)| else 1) := by
  rw [divisorCoeff_factorization t hn, norm_prod]
  let Q := P.filter fun p => n.factorization p = 1
  have hQ : Q ⊆ n.primeFactors := by
    intro p hp
    have hv := (mem_filter.mp hp).2
    exact 𝓘.mpr                    ⟨hP p (mem_filter.mp hp).1,
      (hP p (mem_filter.mp hp).1).dvd_iff_one_le_factorization hn |>.mpr hv.ge,hn⟩
  calc
    _ ≤ ∏ p ∈ Q, ‖divisorCoeff t (p^n.factorization p)‖ :=
      prod_le_prod_of_subset_of_le_one hQ (fun _ _ => norm_nonneg _)
        (fun _ _ _ => norm_divisorCoeff_le_one ..)
    _ = ∏ p ∈ Q, |𝓀        (t*𝒜        p/2)| := by
      apply prod_congr rfl
      intro p hp
      rw [(mem_filter.mp hp).2, pow_one, norm_divisorCoeff_prime t (hP p (mem_filter.mp hp).1)]
    _ = _ := by simp [Q, prod_filter]

theorem crt_mean {ι : Type*} [Fintype ι] (a : ι → ℕ) [∀ i, NeZero (a i)]
    [NeZero (∏ i, a i)] (hc : Pairwise fun i j => Nat.Coprime (a i) (a j))
    (f : (i : ι) → ZMod (a i) → ℝ) :
    (∑ x : ZMod (∏ i, a i), ∏ i, f i ((𝓿                a hc x) i)) / (∏ i, a i : ℕ) =
      ∏ i, ((∑ x, f i x) / a i) := by
  classical
  rw [prod_div_distrib, 𝓯            ]
  congr 1
  calc
    _ = ∑ x : (∀ i, ZMod (a i)), ∏ i, f i (x i) :=
      (𝓿                a hc).toEquiv.sum_comp _
    _ = _ := by simp [prod_univ_sum]

end OMA.Distribution

namespace OMA.Distribution

/-- The nonzero multiples of p modulo p squared are exactly p,2p,...,(p-1)p. -/
private theorem card_singleton_residues {p : ℕ} (hp : p.Prime) :
    ((range (p^2)).filter (fun n => n ≠ 0 ∧ p ∣ n)).card = p-1 := by
  have e : p^2 = ((p^2)-1).succ := by have := hp.pos; nlinarith [𝓥                  (show 1 ≤ p^2 from pow_pos hp.pos 2)]
  conv_lhs => rw [e, Nat.card_multiples']
  apply Nat.div_eq_of_lt_le
  · have := 𝓥                  hp.one_le
    have := 𝓥                  (show 1 ≤ p^2 from pow_pos hp.pos 2)
    nlinarith
  · have := 𝓥                  hp.one_le
    have := 𝓥                  (show 1 ≤ p^2 from pow_pos hp.pos 2)
    nlinarith

noncomputable def singletonWeight (p : ℕ) (c : ℝ) (x : ZMod (p^2)) :=
  if x.val ≠ 0 ∧ p ∣ x.val then c else 1

theorem singleton_local_mean {p : ℕ} [NeZero (p^2)] (hp : p.Prime) (c : ℝ) :
    (∑ x : ZMod (p^2), singletonWeight p c x) / (p:ℝ)^2 =
      1 - (1-c)*(1/p - 1/(p:ℝ)^2) := by
  have hn := pow_pos hp.pos 2
  have hev : (∑ x : ZMod (p^2), singletonWeight p c x) =
      ∑ n ∈ range (p^2), (if n ≠ 0 ∧ p ∣ n then c else 1) := by
    rw [← Fin.sum_univ_eq_sum_range]
    unfold singletonWeight
    generalize hk : p^2 = k at *
    cases k with
    | zero => omega
    | succ k => rfl
  rw [hev]
  have shift (n : ℕ) : (if n ≠ 0 ∧ p ∣ n then c else 1) =
      1 + (if n ≠ 0 ∧ p ∣ n then c-1 else 0) := by split <;> ring
  simp_rw [shift]
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_range, card_singleton_residues hp]
  simp only [nsmul_eq_mul, 𝔟           , 𝕹            hp.one_le, 𝔉           , mul_one]
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp
  ring

end OMA.Distribution

namespace OMA.Distribution

noncomputable def scaleEdge (j : ℕ) : ℝ := 𝒥        (2^j)
noncomputable def scaleEnd (j : ℕ) : ℕ := ⌊scaleEdge (j+1)⌋₊

theorem edge_gt_one (j : ℕ) : 1 < scaleEdge j := İ.mpr                   (by positivity)

private theorem interval_cover {p M : ℕ} (hp : 3 ≤ p) (hm : (p:ℝ) ≤ scaleEdge M) :
    ∃ j ∈ 𝒱            M, scaleEdge j < p ∧ p ≤ scaleEnd j := by
  induction M with
  | zero =>
    have h : (3:ℝ) ≤ p := by exact_mod_cast hp
    simp only [scaleEdge, pow_zero] at hm
    linarith [𝕌                    ]
  | succ M ih =>
    by_cases h : (p:ℝ) ≤ scaleEdge M
    · obtain ⟨j,hj,hl,hr⟩ := ih h
      exact ⟨j,Ĉ                 (by omega) hj,hl,hr⟩
    · exact ⟨M,𝓬.mpr                (by omega),lt_of_not_ge h,𝔇            hm⟩
noncomputable def scaleStart (j : ℕ) := ⌊scaleEdge j⌋₊
private theorem scale_floor_ge_two (j : ℕ) : 2 ≤ scaleStart j := by
  apply 𝔇           
  have h : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  exact 𝕚.le.trans                   (𝒷.mpr               h)

private theorem scale_log (j : ℕ) : 𝒜        (scaleEdge j) = 2^j := 𝔹            _

private theorem scale_logs (j : ℕ) :
    𝒜        (scaleEnd j) ≤ 2 * 𝒜        (scaleEdge j) ∧
    j * 𝒜        2 - 𝒜        2 ≤ 𝒜        (𝒜        (scaleStart j)) := by
  let y := scaleEdge j
  let Y := scaleStart j
  have hy := edge_gt_one j
  have hY : (2:ℝ) ≤ Y := by exact_mod_cast scale_floor_ge_two j
  have hYl : 0 < 𝒜        Y := 𝒴            (by linarith)
  constructor
  · have h2 : 2 ≤ scaleEnd j := scale_floor_ge_two (j+1)
    calc
      _ ≤ 𝒜        (scaleEdge (j+1)) := 𝒳               (by exact_mod_cast (show 0 < scaleEnd j by omega))
        (𝔈            (𝓑               _))
      _ = _ := by rw [scale_log,scale_log,pow_succ]; ring
  · have hbound : y ≤ (Y:ℝ)^2 := by
      have := 𝕟                    y
      change y < (Y:ℝ)+1 at this
      nlinarith
    have hl := 𝒳               (show 0 < y from (𝓷            _)) hbound
    rw [𝔘           ] at hl
    have h := 𝒳               (𝒴            hy) hl
    rw [𝓩            (by norm_num) hYl.ne',scale_log,𝔘           ] at h
    norm_num only [𝔮             ] at h
    exact sub_le_iff_le_add.mpr (by simpa [add_comm] using h)

private theorem scale_decay (j : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    𝒥        (-d * 𝒜        (𝒜        (scaleStart j))) ≤
      𝒥        (d*𝒜        2) * 𝒥        (-(d*𝒜        2))^j := by
  rw [← ľ               ,← 𝓆           ]
  apply 𝒷.mpr              
  nlinarith [mul_le_mul_of_nonneg_left (scale_logs j).2 hd]

theorem active_scales (X : ℕ) :
    ∃ M : ℕ, (X:ℝ) ≤ scaleEdge M ∧ (∀ m, M = m+1 → (2:ℝ)^m ≤ 𝒜        X) := by
  have h : ∃ M : ℕ, (X:ℝ) ≤ scaleEdge M := by
    refine ⟨X,?_⟩
    have hX : X ≤ 2^X := by
      induction X with
      | zero => norm_num
      | succ k ih => rw [pow_succ]; have h := Nat.one_le_two_pow (n := k); omega
    have hR : (X:ℝ) ≤ 2^X := by exact_mod_cast hX
    exact hR.trans ((le_add_of_nonneg_right zero_le_one).trans (𝓴                   _))
  refine ⟨𝖂        h,Nat.find_spec h,?_⟩
  intro m hm
  have hn := Nat.find_min h (show m < 𝖂        h by omega)
  apply (𝕁                      (by
    have := lt_of_not_ge hn
    exact (𝓷            _).trans this)).mpr
  exact (lt_of_not_ge hn).le

private noncomputable def delta : ℝ := (5/4)*𝒜        (5/4) - 1/4


noncomputable def exceptionalSet (X j : ℕ) := (𝒱            X).filter fun i =>
  (5/4:ℝ)*𝒜        (𝒜        (scaleStart j)) < omegaLE (scaleStart j) (i+1)
/-- Summing a local estimate over the largest prime, the two disjoint factors,
and the prime support gives a single Euler product. -/
theorem scale_assembly (k : ℕ) (hk₀ : 0 < k) {Y : ℕ} {y C : ℝ} (hy : 1 < y) (hC : 0 ≤ C)
    (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p)
    (K : Finset ℕ → Finset ℕ → ℕ → ℝ)
    (hk : ∀ D ⊆ 𝒞            Y, ∀ A ⊆ D, ∀ p ∈ eligible k y Y D A,
      K D A p ≤ (C * ((1/2:ℝ)^D.card * ∏ l ∈ D, a l / l)) * (1/p)) :
    (∑ D ∈ (𝒞            Y).powerset, ∑ A ∈ D.powerset, ∑ p ∈ eligible k y Y D A, K D A p) ≤
      (C * ((k:ℝ)^2 * 𝒜        4 / 𝒜        y)) * ∏ l ∈ 𝒞            Y, (1 + a l / l) := by
  rw [← sum_orientations, 𝒶             ]
  apply 𝒲                
  intro D hD
  rw [𝒶             ]
  apply 𝒲                
  intro A hA
  have h := 𝒲                 (hk D (𝓃.mp                   hD) A (𝓃.mp                   hA))
  rw [← 𝒶             ] at h
  apply h.trans
  rw [mul_right_comm C]
  apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (eligible_mass k hk₀ hy (𝓃.mp                   hD) (𝓃.mp                   hA)) hC)
  exact mul_nonneg (by positivity) (𝒿                  (fun p _ => div_nonneg (ha p) (𝒦               _)))

def farCofactor (X s Y : ℕ) : Prop := 2 ≤ X/s ∧
  (4/5:ℝ)*𝒜        (𝒜        Y) ≤ 𝒜        (𝒜        (min (X/s) Y : ℕ))

private noncomputable def residualCoeff (Y : ℕ) (b q : ℝ) :=
  (𝒥        (-(b*𝒜        (𝒜        Y)*𝒜        q)) *
    (2+2*𝒜        4*𝒥        ((2-q)*Mertens.mertens2NatConst))) *
      𝒥        (-(1-q)*((4/5)*𝒜        (𝒜        Y)))

open scoped Classical in
noncomputable def smallScale (k X Y₀ : ℕ) (y : ℝ) (Y : ℕ) (b : ℝ) (n : ℕ) : ℝ :=
  ∑ D ∈ (𝒞            Y).powerset, ∑ A ∈ D.powerset, ∑ p ∈ eligible k y Y D A,
    if farCofactor X (p*supportValue D) Y₀ ∧ p*supportValue D ∣ n ∧ Squarefree n ∧
      (omegaLE Y₀ n:ℝ) ≤ b * 𝒜        (𝒜        Y₀) then (1/2:ℝ)^D.card else 0

theorem small_scale_sum (k : ℕ) (hk₀ : 0 < k) (X Y₀ Y : ℕ) (y b q : ℝ) (hy : 1 < y) (hY : 2 ≤ Y₀)
    (hlow : (Y₀:ℝ) ≤ y) (hq : 0 < q) (hq1 : q ≤ 1) :
    (∑ i ∈ 𝒱            X, smallScale k X Y₀ y Y b (i+1)) ≤
      ((X * residualCoeff Y₀ b q) * ((k:ℝ)^2 * 𝒜        4 / 𝒜        y)) *
        ∏ l ∈ 𝒞            Y, (1 + (if l ≤ Y₀ then q else 1) / l) := by
  classical
  let a (p : ℕ) := if p ≤ Y₀ then q else 1
  have ha (p : ℕ) : 0 ≤ a p := by dsimp [a]; split <;> linarith
  let C := residualCoeff Y₀ b q
  have hC : 0 ≤ C := by
    have h4 : 0 ≤ 𝒜        4 := 𝒬               (by norm_num)
    dsimp [C,residualCoeff]
    positivity
  let K (D A : Finset ℕ) (p : ℕ) := ∑ i ∈ 𝒱            X, if
    farCofactor X (p*supportValue D) Y₀ ∧ p*supportValue D ∣ i+1 ∧ Squarefree (i+1) ∧
      (omegaLE Y₀ (i+1):ℝ) ≤ b * 𝒜        (𝒜        Y₀) then (1/2:ℝ)^D.card else 0
  have hk (D : Finset ℕ) (hD : D ⊆ 𝒞            Y) (A : Finset ℕ) (_hA : A ⊆ D)
      (p : ℕ) (hp : p ∈ eligible k y Y D A) :
      K D A p ≤ (X * C * ((1/2:ℝ)^D.card * ∏ l ∈ D, a l / l)) * (1/p) := by
    let u := supportValue D
    let s := p*u
    have hDP (l : ℕ) (hl : l ∈ D) : l.Prime := (𝒢.mp                (hD hl)).2
    have hu : 0 < u := 𝔡               (fun l hl => (hDP l hl).pos)
    have hpr := (𝒢.mp                (𝒩.mp                 hp).1).2
    have hs : 0 < s := 𝓱           hpr.pos hu
    have hpY : Y₀ < p := by exact_mod_cast hlow.trans_lt (𝒩.mp                 hp).2.1
    have hprod : 0 ≤ ∏ l ∈ D, a l / l :=
      𝒿                  (fun l _ => div_nonneg (ha l) (𝒦               _))
    by_cases hsize : farCofactor X s Y₀
    · have hR := hsize.1
      have hmass := ordinary_multiples (X := X) (s := s) (b := b) hY hR hs hq hq1
      have hfit : squareWeight a s ≤ ∏ l ∈ D, a l := by
        by_cases hf : Squarefree s
        · have hc := 𝓐                             hf
          have hsf := (𝓻                  hc).mp hf
          rw [show s = p*u by rfl, squareWeight_mul hf, squareWeight, if_pos hsf.1,
            squareWeight, if_pos hsf.2, hpr.primeFactors, ċ                    ,
            show u.primeFactors = D from Nat.primeFactors_prod hDP]
          simp [a, hpY.not_ge]
        · simpa only [squareWeight,if_neg hf] using 𝒿                  (s := D) (fun l _ => ha l)
      dsimp only [K]
      change (∑ i ∈ 𝒱            X, if farCofactor X s Y₀ ∧ _ then _ else _) ≤ _
      simp only [hsize,true_and,← 𝓦                ,𝓾               ,nsmul_eq_mul]
      apply (mul_le_mul_of_nonneg_right hmass (show 0 ≤ (1/2:ℝ)^D.card by positivity)).trans
      have hsprod : 0 ≤ squareWeight a s := by
        unfold squareWeight; split
        · exact 𝒿                  (fun p _ => ha p)
        · rfl
      have hcoef := 𝒷.mpr               (mul_le_mul_of_nonpos_left hsize.2 (show -(1-q) ≤ 0 by linarith))
      apply le_trans (b := (C * ((X:ℝ)/s * squareWeight a s)) * (1/2:ℝ)^D.card)
      · dsimp only [C,residualCoeff,a]
        have h4 : 0 ≤ 𝒜        4 := 𝒬               (by norm_num)
        gcongr
      
      calc
        _ ≤ (C*((X:ℝ)/s * (∏ l ∈ D, a l)))*(1/2:ℝ)^D.card := by gcongr
        _ = _ := by
          rw [𝓠                      ]
          dsimp [s,u,supportValue]
          push_cast
          ring
    · have h0 : K D A p = 0 := by simp [K,show ¬farCofactor X (p*supportValue D) Y₀ from hsize]
      rw [h0]
      positivity
  have eq : (∑ i ∈ 𝒱            X, smallScale k X Y₀ y Y b (i+1)) =
      ∑ D ∈ (𝒞            Y).powerset, ∑ A ∈ D.powerset, ∑ p ∈ eligible k y Y D A, K D A p := by
    unfold smallScale K
    rw [𝔃              ]
    apply 𝒽                rfl
    intro D _
    rw [𝔃              ]
    exact 𝒽                rfl (fun _ _ => 𝔃              )
  rw [eq]
  exact scale_assembly k hk₀ hy (mul_nonneg (𝒦               X) hC) a ha K hk

private noncomputable def eta := (9/20:ℝ) + 5/4*𝒜        (3/4)
private theorem eta_pos : 0 < eta := by dsimp [eta]; linarith [decay_exponents.2]
private noncomputable def smallConst (k : ℕ) : ℝ :=
  2 * (k:ℝ)^2 * 𝒜        4 * (2+2*𝒜        4*𝒥        ((2-(3/4:ℝ))*Mertens.mertens2NatConst)) *
    𝒥        ((2-(3/4:ℝ))*Mertens.mertens2NatConst) * 𝒥        (eta*𝒜        2)
theorem small_scale_decay (k : ℕ) (hk : 0 < k) (X j : ℕ) :
    (∑ i ∈ 𝒱            X, smallScale k X (scaleStart j) (scaleEdge j) (scaleEnd j) (5/4) (i+1)) ≤
      X * smallConst k * 𝒥        (-(eta*𝒜        2))^j := by
  let Y := scaleStart j
  let Z := scaleEnd j
  let q := (3/4:ℝ)
  let b := (5/4:ℝ)
  let L := 𝒜        (𝒜        Y)
  let H := (2-q)*Mertens.mertens2NatConst
  let R := 2+2*𝒜        4*𝒥        H
  let G := 𝒜        (scaleEdge j)
  have hG : 0 < G := 𝒴            (edge_gt_one j)
  have h4 : 0 ≤ 𝒜        4 := 𝒬               (by norm_num)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hY := scale_floor_ge_two j
  have hZ : 2 ≤ Z := scale_floor_ge_two (j+1)
  have hlogZ : 0 < 𝒜        Z := 𝒴            (by exact_mod_cast (show 1 < Z by omega))
  have hYZ : Y ≤ Z := 𝕤                  (𝒷.mpr               (by
    rw [pow_succ]; have h := pow_pos (by norm_num : (0:ℝ) < 2) j; linarith))
  apply (small_scale_sum k hk X Y Z (scaleEdge j) b q (edge_gt_one j) hY
    (𝔈            (𝓑               _)) (by norm_num [q]) (by norm_num [q])).trans
  have prodB := cutoff_product hY hYZ (q := q) (by norm_num [q]) (by norm_num [q])
  have hp' : (∏ l ∈ 𝒞            Z, (1 + (if l ≤ Y then q else 1)/l)) ≤
      (2 * G) * 𝒥        (-(1-q)*L) * 𝒥        H := by
    have he : 𝒥        (𝒜        (𝒜        Z) - (1-q)*𝒜        (𝒜        Y) + H) =
        𝒜        Z * 𝒥        (-(1-q)*L) * 𝒥        H := by
      rw [sub_eq_add_neg,𝓆           ,𝓆           ,𝔄            hlogZ,neg_mul]
    apply prodB.trans
    rw [he]
    gcongr
    exact (scale_logs j).1
  have hcoeff : 0 ≤ residualCoeff Y b q := by dsimp [residualCoeff]; positivity
  have hident : (𝒥        (-(b*L*𝒜        q)) * 𝒥        (-(1-q)*((4/5)*L))) *
      𝒥        (-(1-q)*L) = 𝒥        (-eta*L) := by
    rw [← 𝓆           ,← 𝓆           ]
    congr 1
    dsimp [eta,q,b]
    ring
  calc
    _ ≤ (((X:ℝ) * residualCoeff Y b q) * ((k:ℝ)^2*𝒜        4/G)) *
        ((2*G) * 𝒥        (-(1-q)*L) * 𝒥        H) :=
      mul_le_mul_of_nonneg_left hp' (by positivity)
    _ = (X * (2*(k:ℝ)^2*𝒜        4*R*𝒥        H)) * 𝒥        (-eta*L) := by
      rw [← hident]
      change (((X:ℝ) * ((𝒥        (-(b*L*𝒜        q)) * R) * 𝒥        (-(1-q)*((4/5)*L)))) * _) * _ = _
      field_simp
    _ ≤ (X * (2*(k:ℝ)^2*𝒜        4*R*𝒥        H)) * (𝒥        (eta*𝒜        2) * 𝒥        (-(eta*𝒜        2))^j) :=
      mul_le_mul_of_nonneg_left (scale_decay j eta_pos.le) (by positivity)
    _ = _ := by dsimp [smallConst,R,H,q]; ring


end OMA.Distribution

namespace OMA.Distribution

theorem exceptional_scale_decay (X j : ℕ) :
    ((exceptionalSet X j).card:ℝ) ≤
      X * (𝒥        ((1/4)*Mertens.mertens2NatConst) * 𝒥        (delta*𝒜        2)) *
        𝒥        (-(delta*𝒜        2))^j := by
  have h := exceptional_count X (scaleStart j) (scale_floor_ge_two j)
    (z := (5/4:ℝ)) (by norm_num) (5/4)
  apply h.trans
  have he : (5/4:ℝ)-1-(5/4)*𝒜        (5/4) = -delta := by dsimp [delta]; ring
  rw [he,show (5/4:ℝ)-1=1/4 by norm_num,𝓆           ]
  have := scale_decay j (d := delta) decay_exponents.1.le
  calc
    _ ≤ X * (𝒥        ((1/4)*Mertens.mertens2NatConst) *
      (𝒥        (delta*𝒜        2) * 𝒥        (-(delta*𝒜        2))^j)) := by gcongr
    _ = _ := by ring
private theorem finite_geom {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ j ∈ 𝒱            m, r^j ≤ (1-r)⁻¹ := by
  rw [← tsum_geometric_of_lt_one hr hr1]
  exact (summable_geometric_of_lt_one hr hr1).sum_le_tsum _ (fun i _ => pow_nonneg hr i)

theorem finite_geom_tail {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (J M : ℕ) :
    ∑ j ∈ 𝔑          J M, r^j ≤ r^J * (1-r)⁻¹ := by
  rw [Ć                          ]
  simp_rw [pow_add, ← 𝒶             ]
  exact mul_le_mul_of_nonneg_left (finite_geom hr hr1 _) (pow_nonneg hr _)


end OMA.Distribution

namespace OMA.Distribution
open Finset

private theorem sum_residue_period {d : ℕ} [NeZero d] (f : ZMod d → ℝ) :
    ∑ i ∈ 𝒱            d, f i = ∑ x, f x := by
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ d =>
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem periodic_markov {d : ℕ} [NeZero d] (f : ZMod d → ℝ) (hf : ∀ x, 0 ≤ f x)
    {η δ : ℝ} (hη : 0 < η) (hm : (∑ x, f x) / d < η*δ) :
    ∀ᶠ N in atTop, freq {n : ℕ | η < f n} N ≤ δ := by
  classical
  let S := {n : ℕ | η < f n}
  have hpos := 𝒻                  (NeZero.ne d)
  have hp : 𝓣                 (fun n : ℕ => η < f n) d := by intro n; simp
  have h := periodic_density_exact hpos hp
  have hcard : freq S d = (((𝒱            d).filter fun i : ℕ => η < f i).card:ℝ)/d := by
    have e : S ∩ Set.Iio d = ((𝒱            d).filter fun i : ℕ => η < f i) := by
      ext i; simp [S,and_comm]
    simp only [freq, Set.partialDensity, 𝕮             , 𝕭             ,e,𝔏                   ]
    simp
  have hmark : η * (((𝒱            d).filter fun i : ℕ => η < f i).card:ℝ) ≤ ∑ x, f x := by
    rw [← sum_residue_period, ← nsmul_eq_mul', ← sum_const, sum_filter]
    apply sum_le_sum
    intro i _
    split
    · exact le_of_lt (by assumption)
    · exact hf _
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hpos
  rw [div_lt_iff₀ hd'] at hm
  have hdens : freq S d < δ := by
    rw [hcard, div_lt_iff₀ hd']
    apply (mul_lt_mul_iff_right₀ hη).mp
    linarith only [hmark,hm]
  exact (h.eventually_lt_const hdens).mono fun _ hh => hh.le

private theorem singletonWeight_nat {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (c : ℝ) :
    singletonWeight p c n = (if n.factorization p = 1 then c else 1) := by
  unfold singletonWeight
  rw [ĥ               ]
  have heq : n % p^2 ≠ 0 ∧ p ∣ n % p^2 ↔ n.factorization p = 1 := by
    rw [ne_eq, ← Nat.dvd_iff_mod_eq_zero, hp.pow_dvd_iff_le_factorization hn]
    have e : p ∣ n % p^2 ↔ p ∣ n := by
      have hmod : n % p^2 ≡ n [MOD p] := (Nat.mod_modEq n (p^2)).of_dvd (dvd_pow_self p (by decide))
      exact hmod.dvd_iff (dvd_refl _)
    rw [e, hp.dvd_iff_one_le_factorization hn]
    omega
  simp only [heq]

noncomputable def roughPart (y n : ℕ) :=
  ∏ p ∈ n.primeFactors with y < p, p^n.factorization p

theorem rough_factorization {y n p : ℕ} (hp : p.Prime) (hy : y < p) :
    (roughPart y n).factorization p = n.factorization p := by
  classical
  rw [roughPart, Nat.factorization_prod_apply (fun q hq =>
    pow_ne_zero _ (𝒪                             (mem_filter.mp hq).1).ne_zero)]
  by_cases h : p ∈ n.primeFactors
  · rw [sum_eq_single p]
    · exact Nat.factorization_pow_self hp
    · intro q hq hne
      simp [(𝒪                             (mem_filter.mp hq).1).factorization_pow, Finsupp.single_eq_of_ne hne.symm]
    · exact fun hn => (hn (mem_filter.mpr ⟨h,hy⟩)).elim
  · have h0 : n.factorization p = 0 := Finsupp.notMem_support_iff.mp h
    rw [h0]
    apply sum_eq_zero
    intro q hq
    have hne : p ≠ q := fun e => h (e ▸ (mem_filter.mp hq).1)
    simp [(𝒪                             (mem_filter.mp hq).1).factorization_pow,Finsupp.single_eq_of_ne hne]

theorem roughPart_pos (y n : ℕ) : 0 < roughPart y n :=
  prod_pos fun _ hp => pow_pos (𝒪                             (mem_filter.mp hp).1).pos _

theorem roughCoeff_in_density (y : ℕ) {t η δ : ℝ} (ht : t ≠ 0) (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, freq {n | η < ‖divisorCoeff t (roughPart y n)‖} N ≤ δ := by
  classical
  obtain ⟨P,hy,hP⟩ := small_singleton_product ht y (mul_pos hη (half_pos hδ))
  let a (p : P) := (p.val:ℕ)^2
  let d := ∏ p : P, a p
  have ha (p : P) : 0 < a p := pow_pos p.val.prop.pos _
  let (p : P) : NeZero (a p) := ⟨(ha p).ne'⟩
  have hd : 0 < d := prod_pos fun p _ => ha p
  let : NeZero d := ⟨hd.ne'⟩
  have hc : Pairwise fun i j : P => Nat.Coprime (a i) (a j) := by
    intro i j hij
    apply 𝕾                   
    apply 𝕽                    
    exact i.val.prop.coprime_iff_not_dvd.mpr (fun h => hij (Subtype.ext (Subtype.ext ((𝓙                          i.val.prop j.val.prop).mp h))))
  let c (p : 𝓌         ) := |𝓀        (t*𝒜        p/2)|
  let f (x : ZMod d) := ∏ i : P, singletonWeight (i.val:ℕ) (c i) (𝓿                a hc x i)
  have hf (x) : 0 ≤ f x := prod_nonneg fun i _ => by unfold singletonWeight; split <;> simp [c]
  have mean : (∑ x, f x) / d < η*(δ/2) := by
    rw [show (∑ x, f x) / d =
      ∏ p : P, ((∑ x, singletonWeight (p.val:ℕ) (c p) x) / (a p:ℝ)) from crt_mean a hc _]
    have eq (p : P) : (∑ x, singletonWeight (p.val:ℕ) (c p) x) / (a p:ℝ) =
        1-(1-c p)*(1/(p.val:ℝ)-1/(p.val:ℝ)^2) := by
      let : NeZero ((p.val:ℕ)^2) := ⟨(ha p).ne'⟩
      simpa only [a,𝔟           ] using singleton_local_mean p.val.prop (c p)
    simp_rw [eq]
    let g (p : 𝓌         ) := 1-(1-c p)*(1/(p:ℝ)-1/(p:ℝ)^2)
    change (∏ i ∈ P.attach, g i.val) < _
    rw [prod_attach]
    exact hP
  have major {n : ℕ} (hn : n ≠ 0) : ‖divisorCoeff t (roughPart y n)‖ ≤ f n := by
    let emb : 𝓌          ↪ ℕ := ⟨fun p => p.val,Subtype.coe_injective⟩
    let Q := P.map emb
    have hQ : ∀ p ∈ Q, Nat.Prime p := by
      intro p hp
      obtain ⟨q,_,rfl⟩ := mem_map.mp hp
      exact q.prop
    have h := divisorCoeff_majorant t (roughPart_pos y n).ne' Q hQ
    apply h.trans_eq
    dsimp only [Q]
    rw [Č              ]
    change _ = ∏ p : P, singletonWeight (p.val:ℕ) (c p) (𝓿                a hc (n:ZMod d) p)
    let g (p : 𝓌         ) := if (roughPart y n).factorization p = 1 then c p else 1
    change (∏ p ∈ P, g p) = _
    apply (𝕕                  P g).symm.trans
    apply prod_congr rfl
    intro p _
    dsimp only [g]
    simp only [map_natCast, Pi.natCast_apply]
    rw [singletonWeight_nat p.val.prop hn,rough_factorization p.val.prop (hy _ p.property)]
  have hz : ({0} : Set ℕ).HasDensity 0 := by
    change Tendsto _ atTop (𝓝 (0:ℝ))
    apply (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).congr'
    filter_upwards [eventually_gt_atTop 0] with N hN
    simp [Set.partialDensity, Set.singleton_inter_of_mem (Set.mem_Iio.mpr hN)]
  filter_upwards [periodic_markov f hf hη mean,hz.eventually_lt_const (half_pos hδ)] with N h₁ h₂
  have sub : {n | η < ‖divisorCoeff t (roughPart y n)‖} ⊆ {n : ℕ | η < f n} ∪ {0} := by
    intro n hn
    rcases eq_or_ne n 0 with rfl | hn'
    · exact Or.inr rfl
    · exact Or.inl (lt_of_lt_of_le hn (major hn'))
  exact (freq_cover sub N).trans (by linarith)

end OMA.Distribution

namespace OMA.Distribution
open Finset

/-- On the complementary range, taking the integer part of the cofactor
costs at most an extra log 2 in the logarithmic window. -/
theorem near_cofactor_log {X s Y : ℕ} (hs : 0 < s) (hsX : s ≤ X)
    (hY : 1 ≤ 𝒜        Y) (hn : ¬ farCofactor X s Y) :
    𝒜        X - (𝒜        Y)^((4:ℝ)/5) - 𝒜        2 ≤ 𝒜        s := by
  let R := X/s
  have hr : 1 ≤ R := (𝕒                     hs).mpr (by simpa using hsX)
  have hr' : 0 < (R:ℝ) := by exact_mod_cast hr
  have hy' : 0 < 𝒜        Y := by linarith
  have hpow := 𝓔                    hy' ((4:ℝ)/5)
  have hlog : 𝒜        R ≤ (𝒜        Y)^((4:ℝ)/5) := by
    by_cases h₂ : 2 ≤ R
    · have hbad : 𝒜        (𝒜        (min R Y : ℕ)) < (4/5)*𝒜        (𝒜        Y) :=
        lt_of_not_ge fun h => hn ⟨h₂,h⟩
      have hmin : R ≤ Y := by
        by_contra! h
        rw [min_eq_right h.le] at hbad
        linarith [𝒬               hY]
      rw [min_eq_left hmin] at hbad
      rw [𝓰                    hy',mul_comm]
      exact (ļ                     hbad.le)
    · have : R = 1 := by omega
      simp [this,hpow.le]
  have hsr : X < (R+1)*s := by simpa [R,mul_comm] using Nat.lt_mul_div_succ X hs
  have hX : 0 < (X:ℝ) := by exact_mod_cast hs.trans_le hsX
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hle : (X:ℝ) ≤ (2*R)*s := by
    exact_mod_cast (hsr.le.trans (𝕞                    s (by omega : R+1 ≤ 2*R)))
  have h := 𝒳               hX hle
  rw [𝓩            (by positivity) hs'.ne',𝓩            (by norm_num) hr'.ne'] at h
  linarith

private theorem disjoint_sides_sum (P : Finset ℕ) (w : Finset ℕ → Finset ℕ → ℝ)
    (hw : ∀ A B, 0 ≤ w A B) :
    (∑ D ∈ P.powerset, ∑ A ∈ D.powerset, w A (D \ A)) ≤
      ∑ A ∈ P.powerset, ∑ B ∈ P.powerset, w A B := by
  let T := P.powerset.sigma fun D => D.powerset
  let f (e : Σ _ : Finset ℕ, Finset ℕ) := (e.2,e.1 \ e.2)
  have un {e} (he : e ∈ T) : (f e).1 ∪ (f e).2 = e.1 := by
    have hs := mem_powerset.mp (mem_sigma.mp he).2
    exact 𝖞                            hs
  have inj : 𝔂         f T := by
    rintro ⟨D,A⟩ h ⟨E,B⟩ h' e
    have hD := (un h).symm.trans ((congrArg (fun z : Finset ℕ × Finset ℕ => z.1 ∪ z.2) e).trans (un h'))
    have hA : A=B := congrArg Prod.fst e
    cases hD; cases hA; rfl
  have sub : T.image f ⊆ P.powerset ×ˢ P.powerset := by
    intro z hz
    obtain ⟨e,he,rfl⟩ := 𝒾.mp                hz
    obtain ⟨hD,hA⟩ := mem_sigma.mp he
    have h := mem_powerset.mp hD
    exact mem_product.mpr ⟨mem_powerset.mpr ((mem_powerset.mp hA).trans h),
      mem_powerset.mpr (sdiff_subset.trans h)⟩
  calc
    _ = ∑ z ∈ T.image f, w z.1 z.2 := by rw [𝓊                inj]; simp [T,f,sum_sigma]
    _ ≤ ∑ z ∈ P.powerset ×ˢ P.powerset, w z.1 z.2 :=
      sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => hw ..)
    _ = _ := sum_product ..

private theorem log_support_value {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) :
    𝒜        (supportValue P) = logSupport P := by
  simp only [supportValue, 𝓯            , logSupport]
  exact 𝕲             (fun p h => 𝓮.mpr                (hp p h).ne_zero)

open scoped Classical in
/-- A finite contribution restricted by the second side of the pair. -/
noncomputable def windowScale (K Y : ℕ) (y a W : ℝ) (n : ℕ) :=
  ∑ D ∈ (𝒞            Y).powerset, ∑ A ∈ D.powerset, ∑ p ∈ eligible K y Y D A,
    if p * supportValue D ∣ n ∧ a ≤ logSupport (D \ A) ∧ logSupport (D \ A) ≤ a+W
      then (1/2:ℝ)^D.card else 0

theorem windowScale_sum {k Y : ℕ} (hk : 0 < k) (X : ℕ) {y a W : ℝ} (hy : 1 < y) :
    (∑ i ∈ range X, windowScale k Y y a W (i+1)) ≤
      X*((k:ℝ)^2*𝒜        4 / 𝒜        y) *
      (∑ A ∈ (𝒞            Y).powerset, halfMass A) *
      (∑ B ∈ (𝒞            Y).powerset with a ≤ logSupport B ∧ logSupport B ≤ a+W, halfMass B) := by
  classical
  let P := 𝒞            Y
  let c := (k:ℝ)^2*𝒜        4 / 𝒜        y
  have h4 := 𝒬               (by norm_num : (1:ℝ) ≤ 4)
  have hl := 𝒴            hy
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let w (A B : Finset ℕ) := if a ≤ logSupport B ∧ logSupport B ≤ a+W then halfMass A * halfMass B else 0
  have hm (A : Finset ℕ) : 0 ≤ halfMass A := prod_nonneg (fun _ _ => by positivity)
  have hw A B : 0 ≤ w A B := by
    dsimp [w]
    split
    · exact mul_nonneg (hm _) (hm _)
    · rfl
  have hhalf (S : Finset ℕ) : halfMass S = (1/2:ℝ)^S.card / supportValue S := by
    simp [halfMass, supportValue,div_eq_mul_inv,prod_mul_distrib,mul_comm]
  have loc (D : Finset ℕ) (hD : D ⊆ P) (A : Finset ℕ) (hA : A ⊆ D) :
      (∑ p ∈ eligible k y Y D A, ∑ i ∈ range X,
        if p*supportValue D ∣ i+1 ∧ a ≤ logSupport (D \ A) ∧ logSupport (D \ A) ≤ a+W
          then (1/2:ℝ)^D.card else 0) ≤ X*c*w A (D \ A) := by
    by_cases hn : a ≤ logSupport (D \ A) ∧ logSupport (D \ A) ≤ a+W
    · simp only [hn,and_true, w,if_true,← sum_filter,sum_const,nsmul_eq_mul,𝔖                 ]
      have he : halfMass A * halfMass (D \ A) = halfMass D := by
        simpa [halfMass,mul_comm] using (prod_sdiff hA (f := fun p : ℕ => (1/(2*p):ℝ)))
      rw [he]
      have nonneg : 0 ≤ halfMass D := prod_nonneg (fun _ _ => by positivity)
      calc
        _ ≤ ∑ p ∈ eligible k y Y D A, ((X:ℝ)*halfMass D)*(1/p) := by
          apply sum_le_sum
          intro p _
          refine (mul_le_mul_of_nonneg_right (𝓢               (m := X) (n := p*supportValue D)) (by positivity)).trans_eq ?_
          rw [hhalf,𝓺           ]; ring
        _ = ((X:ℝ)*halfMass D)*∑ p ∈ eligible k y Y D A, (1:ℝ)/p := (mul_sum ..).symm
        _ ≤ ((X:ℝ)*halfMass D)*c := mul_le_mul_of_nonneg_left (eligible_mass k hk hy hD hA) (by positivity)
        _ = _ := by ring
    · simp [hn,w]
  unfold windowScale
  rw [sum_comm]
  calc
    _ ≤ ∑ D ∈ P.powerset, ∑ A ∈ D.powerset, X*c*w A (D \ A) := by
      apply sum_le_sum
      intro D hD
      rw [sum_comm]
      apply sum_le_sum
      intro A hA
      rw [sum_comm]
      exact loc D (mem_powerset.mp hD) A (mem_powerset.mp hA)
    _ ≤ X*c*∑ A ∈ P.powerset, ∑ B ∈ P.powerset, w A B := by
      simp_rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (disjoint_sides_sum P w hw) (by positivity)
    _ = _ := by
      let V := P.powerset.filter fun B => a ≤ logSupport B ∧ logSupport B ≤ a+W
      have re (A : Finset ℕ) : (∑ B ∈ P.powerset, w A B) = halfMass A * ∑ B ∈ V, halfMass B := by
        simp only [V,mul_sum,sum_filter,w,mul_ite,mul_zero]
      simp_rw [re]
      rw [← sum_mul,← mul_assoc]

end OMA.Distribution

namespace OMA.Distribution

private noncomputable def localMass (p k : ℕ) : ℝ :=
  if k = 1 then 0 else ((k : ℝ) + 1) / (p : ℝ)^k

private theorem localMass_nonneg (p k : ℕ) : 0 ≤ localMass p k := by
  unfold localMass
  split <;> positivity

private theorem localMass_sum (p D : ℕ) (hp : 2 ≤ p) :
    ∑ k ∈ 𝒱            (D+2), localMass p k ≤ 1 + 8 / (p:ℝ)^2 := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hpos : (0:ℝ) < p := by linarith
  let F (k : ℕ) := (2*(k:ℝ)+4)/(p:ℝ)^k
  have step (k : ℕ) (hk : 2 ≤ k) : localMass p k + F (k+1) ≤ F k := by
    simp only [localMass, if_neg (show k ≠ 1 by omega), F, 𝕊           , 𝔉           , pow_succ]
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ (k:ℝ)+3 by positivity) (sub_nonneg.mpr h)]
  have aux (d : ℕ) : (∑ k ∈ 𝒱            (d+2), localMass p k) + F (d+2) ≤ 1 + F 2 := by
    induction d with
    | zero => simp [𝔶                    , localMass]
    | succ d ih =>
      rw [show d+1+2 = (d+2)+1 by omega, 𝔶                    , add_assoc]
      exact (add_le_add_right (step _ (by omega)) _).trans ih
  have hF : 0 ≤ F (D+2) := by dsimp [F]; positivity
  have := aux D
  norm_num [F] at this hF ⊢
  linarith

noncomputable def powerfulCut (D : ℕ) : Finset ℕ := by
  classical
  exact (𝓋          1 D).filter Powerful

theorem powerful_mass (D : ℕ) :
    (∑ n ∈ powerfulCut D, (n.divisors.card : ℝ)/n) ≤
       𝒥        (8 * ∑' k : ℕ, ((k:ℝ)^2)⁻¹) := by
  classical
  let S := powerfulCut D
  let P := 𝒞            D
  let code (n : ℕ) (p : ℕ) (_ : p ∈ P) := n.factorization p
  let W (f : ∀ p ∈ P, ℕ) := ∏ p ∈ P.attach, localMass p.1 (f p.1 p.2)
  have info {n : ℕ} (hn : n ∈ S) : 1 ≤ n ∧ n ≤ D ∧ Powerful n := by
    simpa [S, powerfulCut, and_assoc] using hn
  have support {n : ℕ} (hn : n ∈ S) : n.primeFactors ⊆ P := fun p hp =>
    𝒢.mpr                ⟨(𝓽                          hp).trans (info hn).2.1,
      𝒪                             hp⟩
  have outside {n p : ℕ} (h : p ∉ n.primeFactors) : n.factorization p = 0 := by
    exact Finsupp.notMem_support_iff.mp (by simpa only [𝔲                        ] using h)
  have valid {n : ℕ} (hn : n ∈ S) : code n ∈ P.pi (fun _ => 𝒱            (D+2)) := by
    apply ę.mpr            
    intro p hp
    apply 𝓬.mpr               
    change n.factorization p < D+2
    rw [n.factorization_def (𝒢.mp                hp).2]
    exact lt_of_le_of_lt (Nat.padicValNat_le_self n) (by have := (info hn).2.1; omega)
  have inject : 𝔂         code S := by
    intro a ha b hb e
    apply Nat.factorization_inj (show a ≠ 0 by have := (info ha).1; omega)
      (show b ≠ 0 by have := (info hb).1; omega)
    ext p
    by_cases hp : p ∈ P
    · exact congrArg (fun f : ∀ i ∈ P, ℕ => f p hp) e
    · rw [outside (fun h => hp (support ha h)), outside (fun h => hp (support hb h))]
  have mass {n : ℕ} (hn : n ∈ S) : W (code n) = (n.divisors.card:ℝ)/n := by
    have hn0 : n ≠ 0 := by have := (info hn).1; omega
    simp only [W, code]
    rw [𝕕                  P (fun p => localMass p (n.factorization p))]
    rw [← 𝕓                  (f := fun p => localMass p (n.factorization p)) (support hn) (fun p _ h => by simp [outside h, localMass])]
    calc
      _ = ∏ p ∈ n.primeFactors, (((n.factorization p:ℕ):ℝ)+1)/(p:ℝ)^(n.factorization p) := by
        apply 𝓧                 rfl
        intro p hp
        have hpr := 𝒪                             hp
        have h2 := (hpr.pow_dvd_iff_le_factorization hn0).mp
          ((info hn).2.2 p hpr (𝒵                           hp))
        simp [localMass, show n.factorization p ≠ 1 by omega]
      _ = _ := by
        rw [𝓠                      , 𝕫                 hn0, 𝓯            ]
        simp only [𝕊           , 𝔉           ]
        congr 1
        exact_mod_cast (𝔎                                       hn0).symm
  calc
    _ = ∑ f ∈ S.image code, W f := by
      rw [𝓊                inject]
      exact 𝒽                rfl (fun n hn => (mass hn).symm)
    _ ≤ ∑ f ∈ P.pi (fun _ => 𝒱            (D+2)), W f :=
      𝒰                                     (ğ.mpr                       (fun _ => valid))
        (fun _ _ _ => 𝒿                  (fun _ _ => localMass_nonneg ..))
    _ = ∏ p ∈ P, ∑ k ∈ 𝒱            (D+2), localMass p k := (Ċ               ..).symm
    _ ≤ ∏ p ∈ P, (1 + 8 / (p:ℝ)^2) := Ď                  
      (fun _ _ => 𝔓                 (fun _ _ => localMass_nonneg ..))
      (fun p hp => localMass_sum p D (𝒢.mp                hp).2.two_le)
    _ ≤ 𝒥        (∑ p ∈ P, 8 / (p:ℝ)^2) :=
      𝓓                            _ (fun p => by positivity)
    _ ≤ _ := by
      apply 𝒷.mpr              
      simp_rw [div_eq_mul_inv, ← 𝒶             ]
      gcongr
      apply Summable.sum_le_tsum _ (fun _ _ => by positivity)
      simpa only [ħ            ] using
        (𝔬.mpr                          (by norm_num : 1 < (2:ℝ)))

end OMA.Distribution

namespace OMA.Distribution
open Finset
open scoped Classical

theorem powerful_tail {δ : ℝ} (hδ : 0 < δ) :
    ∃ D : ℕ, ∀ S : Finset ℕ, (∀ d ∈ S, D < d ∧ Powerful d) →
        ∑ d ∈ S, (1:ℝ)/d < δ := by
  let w (n : ℕ) : ℝ := if Powerful n then 1/n else 0
  have hw n : 0 ≤ w n := by dsimp [w]; split <;> positivity
  have hs : Summable w := by
    apply summable_of_sum_range_le hw (c := 𝒥        (8 * ∑' k : ℕ, ((k:ℝ)^2)⁻¹))
    intro N
    refine le_trans ?_ (powerful_mass N)
    calc
      _ = ∑ n ∈ (range N).filter (fun n => 0<n ∧ Powerful n), (1:ℝ)/n := by
        rw [sum_filter]
        apply sum_congr rfl
        intro n _
        rcases eq_or_ne n 0 with rfl | hn
        · simp [w]
        · simp [w,𝒻                  hn]
      _ ≤ ∑ n ∈ powerfulCut N, (1:ℝ)/n := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
        intro n hn
        obtain ⟨hn,hn0,hp⟩ := mem_filter.mp hn
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hn0,(mem_range.mp hn).le⟩,hp⟩
      _ ≤ _ := by
        apply sum_le_sum
        intro n hn
        have hn0 := (mem_Icc.mp (mem_filter.mp hn).1).1
        apply div_le_div_of_nonneg_right _ (𝒦               _)
        exact_mod_cast (𝕦.mpr               ⟨1,𝓂.mpr                    (by omega)⟩ : 0 < n.divisors.card)
  obtain ⟨T,hT⟩ := summable_iff_vanishing_norm.mp hs δ hδ
  refine ⟨T.sup id,fun S hS => ?_⟩
  have h := hT S (𝕄.mpr                    fun d hd hd' => (hS d hd).1.not_ge (𝔫             (f := id) hd'))
  rw [Ĵ                   (sum_nonneg fun n _ => hw n)] at h
  simpa only [w,𝒽                rfl (fun d hd => if_pos (hS d hd).2 : ∀ d ∈ S, _)] using h

end OMA.Distribution

namespace OMA.Distribution
open Finset
open scoped Pointwise

theorem powerful_pair_transfer {k d v r : ℕ} (hd : 0 < d) (hc : d.Coprime r) :
    (markedClose k (d*v) r).card ≤ d.divisors.card^2 * (markedClose (k*d) v r).card := by
  let I := d.divisors ×ˢ d.divisors
  let L (b : ℕ × ℕ) := (markedClose (k*d) v r).image fun z => (b.1*z.1,b.2*z.2)
  have sub : markedClose k (d*v) r ⊆ I.biUnion L := by
    rintro ⟨x,y⟩ hz
    obtain ⟨hxy,h₁,h₂,h₃⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    rw [𝔤               ] at hx hy
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hx
    obtain ⟨c,hc',e,he,rfl⟩ := mem_mul.mp hy
    have hclose {a b c e : ℕ} (ha : a ∈ d.divisors) (hc' : c ∈ d.divisors)
        (h : a*b < k*(c*e)) : b < (k*d)*e := by
      have h₁ : b ≤ a*b := Nat.le_mul_of_pos_left _ (𝒯                       ha)
      have h₂ := Nat.mul_le_mul_left k (𝕞                    e (𝓈             hd (𝒸                       hc')))
      exact h₁.trans_lt (h.trans_le (h₂.trans_eq (𝔵             ..).symm))
    refine mem_biUnion.mpr ⟨(a,c),mem_product.mpr ⟨ha,hc'⟩,mem_image.mpr ⟨(b,e),?_,rfl⟩⟩
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hb,he⟩,hclose ha hc' h₁,hclose hc' ha h₂,?_⟩
    simpa only [𝓎                               b (hc.coprime_dvd_left (𝒸                       ha)),
      𝓎                               e (hc.coprime_dvd_left (𝒸                       hc'))] using h₃
  calc
    _ ≤ _ := 𝓉                   sub
    _ ≤ ∑ z ∈ I, (L z).card := card_biUnion_le
    _ ≤ ∑ _ ∈ I, (markedClose (k*d) v r).card := sum_le_sum fun _ _ => card_image_le
    _ = _ := by simp [I,sq]

theorem normalized_powerful_transfer {k d v r : ℕ} (hd : 0 < d) (hv : Squarefree v)
    (hc : d.Coprime v) (hr : r ∣ v) :
    ((markedClose k (d*v) r).card:ℝ)/(d*v).divisors.card ≤
      d.divisors.card * markedSum (k*d) v r := by
  have hD : 0 < (d.divisors.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨1,𝓂.mpr                    hd.ne'⟩
  have hV : 0 < (v.divisors.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨1,𝓂.mpr                    hv.ne_zero⟩
  rw [hc.card_divisors_mul,𝓺           ]
  calc
    _ ≤ ((d.divisors.card:ℝ)^2 * (markedClose (k*d) v r).card) / (d.divisors.card * (v.divisors.card:ℝ)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast powerful_pair_transfer (k := k) (v := v) hd (hc.coprime_dvd_right hr)
    _ = d.divisors.card * (((markedClose (k*d) v r).card:ℝ)/v.divisors.card) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (markedClose_div_le hv) hD.le

theorem smoothPart_mul_roughPart {n : ℕ} (hn : n ≠ 0) (y : ℕ) :
    smoothPart (𝒞            y) n * roughPart y n = n := by
  let P := n.primeFactors.filter fun p => p ≤ y
  have heq : smoothPart (𝒞            y) n = ∏ p ∈ P, p^n.factorization p := by
    symm
    apply 𝕓                 
    · intro p hp
      exact 𝒢.mpr                ⟨(mem_filter.mp hp).2,𝒪                             (mem_filter.mp hp).1⟩
    · intro p hp h
      have hn' : p ∉ n.primeFactors := fun h' => h (mem_filter.mpr ⟨h',(𝒢.mp                hp).1⟩)
      have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hn'
      simp [hz]
  rw [heq, roughPart]
  simpa only [P,not_le] using (Đ                                      n.primeFactors (fun p => p≤y)
    (fun p => p^n.factorization p)).trans (𝔎                                       hn).symm

theorem rough_prime_large {y n p : ℕ} (hp : p.Prime) (h : p ∣ roughPart y n) : y < p := by
  obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
  have hq' := 𝒪                             (mem_filter.mp hq).1
  have e := (𝓙                          hp hq').mp (hp.dvd_of_dvd_pow hpq)
  exact e ▸ (mem_filter.mp hq).2

theorem marked_largest {k y n v : ℕ} {z : ℕ × ℕ}
    (hz : z ∈ markedReduced k v (roughPart y n)) : y < largestFactor z := by
  obtain ⟨p,hp,hs,hr⟩ := 𝓪.mp                             (mem_filter.mp hz).2
  have hdiv := (mem_filter.mp (mem_filter.mp hz).1).1
  obtain ⟨ha,hb⟩ := mem_product.mp hdiv
  have hp' := 𝓘.mpr                    ⟨hp,hs,(𝓱           (𝒯                       ha) (𝒯                       hb)).ne'⟩
  exact (rough_prime_large hp hr).trans_le (𝔫             (f := id) hp')

end OMA.Distribution

namespace OMA.Distribution
open Finset

private noncomputable def nearWidth (Y₀ k : ℕ) :=
  ((𝒜        Y₀)^((4:ℝ)/5) + 𝒜        2)/2 + 𝒜        k

private noncomputable def nearLeft (X Y₀ k : ℕ) :=
  (𝒜        X - ((𝒜        Y₀)^((4:ℝ)/5) + 𝒜        2) - 𝒜        k)/2

theorem ordinary_scale_split {k n X Y₀ Y : ℕ} (hk : 0 < k) (hn : Squarefree n) (hnX : n ≤ X)
    {y b : ℝ} (hY : 1 ≤ 𝒜        Y₀) (ho : (omegaLE Y₀ n:ℝ) ≤ b*𝒜        (𝒜        Y₀)) :
    scaleContribution k y Y n ≤ smallScale k X Y₀ y Y b n +
      windowScale k Y y (nearLeft X Y₀ k) (nearWidth Y₀ k) n := by
  classical
  simp only [scaleContribution,smallScale,windowScale,← sum_add_distrib]
  apply sum_le_sum
  intro D hD
  apply sum_le_sum
  intro A hA
  apply sum_le_sum
  intro p hp
  let s := p*supportValue D
  let B := D \ A
  have hDP (q) (hq : q ∈ D) := (𝒢.mp                (mem_powerset.mp hD hq)).2
  have pr := (𝒢.mp                (mem_filter.mp hp).1).2
  have ha := mem_powerset.mp hA
  have hB : B ⊆ D := sdiff_subset
  have hP₁ : 0 < supportValue A := supportValue_pos ha hDP
  have hP₂ : 0 < supportValue B := supportValue_pos hB hDP
  have hs : 0 < s := 𝓱           pr.pos (supportValue_pos (Finset.Subset.rfl : D ⊆ D) hDP)
  have hprod : s = (p*supportValue A)*supportValue B := by
    dsimp [s,supportValue,B]
    rw [mul_assoc,mul_comm (∏ q ∈ A,q) _,prod_sdiff ha]
  by_cases hd : s ∣ n
  · by_cases hf : farCofactor X s Y₀
    · rw [if_pos hd,if_pos (show farCofactor X (p*supportValue D) Y₀ ∧ _ from ⟨hf,hd,hn,ho⟩)]
      apply le_add_of_nonneg_right
      split <;> positivity
    · have hsX := (𝓈             (𝒻                  hn.ne_zero) hd).trans hnX
      have hlog := near_cofactor_log hs hsX hY hf
      obtain ⟨_,_,h₁,h₂⟩ := mem_filter.mp hp
      have hgeo := near_window_geometry (s := (s:ℝ)) (X := (X:ℝ)) (K := (k:ℝ))
        (a := ((p*supportValue A:ℕ):ℝ)) (b := ((supportValue B:ℕ):ℝ))
        (T := (𝒜        Y₀)^((4:ℝ)/5)+𝒜        2)
        (by exact_mod_cast hk) (by exact_mod_cast 𝓱           pr.pos hP₁)
        (by exact_mod_cast hP₂) (by exact_mod_cast hprod) (by linarith)
        (by exact_mod_cast hsX) (by exact_mod_cast h₁.le) (by exact_mod_cast h₂.le)
      rw [log_support_value (fun q hq => hDP q (hB hq))] at hgeo
      have hw : nearLeft X Y₀ k ≤ logSupport B ∧ logSupport B ≤ nearLeft X Y₀ k + nearWidth Y₀ k := by
        dsimp [nearLeft,nearWidth]; constructor <;> linarith [hgeo.1,hgeo.2]
      change _ ≤ _ + (if s ∣ n ∧ _ then _ else _)
      rw [if_pos hd,if_pos (show s ∣ n ∧ _ from ⟨hd,hw⟩)]
      apply le_add_of_nonneg_left
      split <;> positivity
  · simp [s] at hd
    simp [hd]

noncomputable def tailMass (k J v : ℕ) :=
  ∑ z ∈ (reducedPairs k v).filter (fun z => scaleStart J < largestFactor z), pairMass z

theorem markedSum_le_tailMass (k J v n : ℕ) :
    markedSum k v (roughPart (scaleStart J) n) ≤ tailMass k J v :=
  sum_le_sum_of_subset_of_nonneg
    (fun _ hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,marked_largest hz⟩)
    (fun _ _ _ => by positivity)

theorem tailMass_scales {K J M v : ℕ} (hs : Squarefree v) (hM : (v:ℝ) ≤ scaleEdge M) :
    tailMass K J v ≤
      ∑ j ∈ 𝔑          J M, scaleContribution K (scaleEdge j) (scaleEnd j) v := by
  classical
  let R := (reducedPairs K v).filter fun z => scaleStart J < largestFactor z
  let f (j : ℕ) (z : ℕ × ℕ) := if scaleEdge j < largestFactor z ∧ largestFactor z ≤ scaleEnd j
    then pairMass z else 0
  have hpos (j z) : 0 ≤ f j z := by dsimp [f,pairMass]; split <;> positivity
  have main (z : ℕ × ℕ) (hz : z ∈ R) : pairMass z ≤ ∑ j ∈ 𝔑          J M, f j z := by
    have hlarge := (mem_filter.mp hz).2
    have h3 : 3 ≤ largestFactor z := lt_of_le_of_lt (scale_floor_ge_two J) hlarge
    have hp := largest_mem (show 0 < largestFactor z by omega)
    have hd := (𝒵                           hp).trans (mem_filter.mp (mem_filter.mp hz).1).2.2.1
    have hv := 𝓈             (𝒻                  hs.ne_zero) hd
    obtain ⟨j,hj,hl,hu⟩ := interval_cover h3 ((show (largestFactor z:ℝ) ≤ v by exact_mod_cast hv).trans hM)
    have hj' : J ≤ j := by
      by_contra! hj'
      have hm : scaleEnd j ≤ scaleStart J := 𝕤                 
        (𝒷.mpr               (pow_le_pow_right₀ (by norm_num) (show j+1 ≤ J by omega)))
      omega
    have hh := 𝕂                    (fun j _ => hpos j z) (𝕬.mpr              ⟨hj',mem_range.mp hj⟩)
    exact (if_pos ⟨hl,hu⟩ : f j z = _).symm.le.trans hh
  apply (sum_le_sum main).trans
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  refine le_trans (b := ∑ z ∈ reducedPairs K v, f j z) ?_ ?_
  · exact sum_le_sum_of_subset_of_nonneg (𝕃                    ..) (fun z _ _ => hpos j z)
  · simpa only [f, sum_filter] using scale_pair_bound (K := K) (Y := scaleEnd j) hs (edge_gt_one j)

end OMA.Distribution

namespace OMA.Distribution

private noncomputable def windowConst (k : ℕ) :=
  (8*(k:ℝ)^2*𝒜        4*𝒥        Mertens.mertens2NatConst) *
    (1+𝒜        2+𝒜        k+2*Mertens.mertens1Const+1)

private noncomputable def windowRate := (2:ℝ)^(-(1/5:ℝ))

theorem window_scale_decay {k : ℕ} (hk : 0 < k) :
    ∀ᶠ j : ℕ in atTop, ∀ X : ℕ, (2:ℝ)^j ≤ 𝒜        X →
      (∑ i ∈ 𝒱            X, windowScale k (scaleEnd j) (scaleEdge j)
        (nearLeft X (scaleStart j) k) (nearWidth (scaleStart j) k) (i+1)) ≤
        X * windowConst k * windowRate^j := by
  let q := windowRate
  have hq : 0 < q := 𝓔                    (by norm_num) _
  have hq1 : q < 1 := 𝔗                                 (by norm_num) (by norm_num)
  have hk' : 0 ≤ 𝒜        k := 𝒬               (𝔪.mpr               hk)
  have h₂ : 0 ≤ 𝒜        2 := 𝒬               (by norm_num)
  have decay := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1
  have grow := tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℝ) by norm_num)
  filter_upwards [decay.eventually_lt_const (show 0 < (1:ℝ)/4 by norm_num),
    grow.eventually_ge_atTop (4*(𝒜        2+𝒜        k)), eventually_ge_atTop 3] with j hj hbig hj3
  intro X hX
  let G := (2:ℝ)^j
  let Y := scaleStart j
  let W := nearWidth Y k
  let E := 1+𝒜        2+𝒜        k+2*Mertens.mertens1Const+1
  have hG : 1 ≤ G := one_le_pow₀ (by norm_num)
  have hp : G^((4:ℝ)/5) = G*q^j := by
    rw [show G^((4:ℝ)/5) = G^(1+(-(1/5:ℝ))) by norm_num]
    rw [𝕰             (by positivity),Ĩ            ]
    congr 1
    dsimp [G,q,windowRate]
    rw [← ī                     (by norm_num : 0 ≤ (2:ℝ)),
      ← 𝔛                 ((2:ℝ)^(-(1/5:ℝ))) j,← Ĭ             (by norm_num),mul_comm]
  have hlog : 0 < 𝒜        Y := 𝒴            (by exact_mod_cast scale_floor_ge_two j)
  have hY0 : 0 < (Y:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (scale_floor_ge_two j))
  have hY : 𝒜        Y ≤ G := (𝒳               hY0 (𝔈            (𝓑               G))).trans_eq (𝔹            G)
  have hp' := ĭ                 hlog.le hY (by norm_num : 0 ≤ (4:ℝ)/5)
  have hW : 0 ≤ W := by dsimp [W,nearWidth]; positivity
  have hL : 𝒜        X / 4 ≤ nearLeft X Y k := by
    dsimp [nearLeft]
    rw [hp] at hp'
    change 4*(𝒜        2+𝒜        k) ≤ G at hbig
    change G ≤ 𝒜        X at hX
    nlinarith [mul_le_mul_of_nonneg_left hj.le (zero_le_one.trans hG)]
  have hx : 0 < 𝒜        X := lt_of_lt_of_le (by positivity) hX
  have hW' : W + 2*Mertens.mertens1Const+1 ≤ E*G^((4:ℝ)/5) := by
    have hP := Ĳ                hG (by norm_num : (0:ℝ) ≤ 4/5)
    dsimp [W,nearWidth,E]
    nlinarith [mul_nonneg (sub_nonneg.mpr hP) (add_nonneg (add_nonneg h₂ hk') Mertens.mertens1Const_nonneg),
      mul_nonneg (sub_nonneg.mpr hP) Mertens.mertens1Const_nonneg]
  let C := (k:ℝ)^2*𝒜        4
  have hc : 0 ≤ C := mul_nonneg (sq_nonneg _) (𝒬               (by norm_num))
  have H := near_scale_mass (X := X) (y := scaleEdge j) (Y := scaleEnd j)
    (scale_floor_ge_two (j+1)) hW hx (𝒴            (edge_gt_one j)) hL (scale_logs j).1 hc
  apply (windowScale_sum hk X (y := scaleEdge j) (a := nearLeft X Y k) (W := W) (edge_gt_one j)).trans
  change X*(C/𝒜        (scaleEdge j))*_ * _ ≤ _
  rw [mul_assoc,mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using H) (𝒦               X))
  rw [mul_assoc (X:ℝ) (windowConst k)]
  apply mul_le_mul_of_nonneg_left _ (𝒦               X)
  apply (div_le_iff₀ hx).mpr
  have h₁ := mul_le_mul_of_nonneg_left hW' (show 0 ≤ 8*C*𝒥        Mertens.mertens2NatConst by positivity)
  have hC : 0 ≤ windowConst k := by
    dsimp [windowConst]; positivity [𝒬               (show (1:ℝ) ≤ 4 by norm_num), Mertens.mertens1Const_nonneg]
  have h₂' := mul_le_mul_of_nonneg_left hX (mul_nonneg hC (pow_nonneg hq.le j))
  rw [hp] at h₁
  change _ ≤ windowConst k*q^j*𝒜        X
  apply le_trans _ h₂'
  dsimp only [windowConst,C,E] at h₁ ⊢
  linarith only [h₁]

end OMA.Distribution

namespace OMA.Distribution
open Finset
open scoped Classical

noncomputable def exceptionalRatio := 𝒥        (-(delta*𝒜        2))
noncomputable def smallRatio := 𝒥        (-(eta*𝒜        2))
noncomputable def exceptionalConst := 𝒥        ((1/4)*Mertens.mertens2NatConst) * 𝒥        (delta*𝒜        2)

private theorem scale_start_log_ge {j : ℕ} (hj : 1 ≤ j) : 1 ≤ 𝒜        (scaleStart j) := by
  have he : (4:ℝ) ≤ scaleEdge j := by
    have h : (2:ℝ) ≤ 2^j := by simpa using pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) hj
    exact le_trans (by rw [show (2:ℝ)=1+1 by norm_num,𝓆           ]; nlinarith [𝕚                  ])
      (𝒷.mpr               h)
  have hY : 4 ≤ scaleStart j := 𝔇            (by exact_mod_cast he)
  have h' : 𝒥        1 ≤ (scaleStart j:ℝ) := 𝕌.le.trans                     (by exact_mod_cast (show 3 ≤ scaleStart j by omega))
  exact (𝕁                      (by exact_mod_cast (show 0 < scaleStart j by omega))).mpr h'

/-- Uniform over all finite counting cutoffs, including the last active scale. -/
theorem squarefree_tail_count {k : ℕ} (hk : 0 < k) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, ∀ X : ℕ,
      (((range X).filter fun i => Squarefree (i+1) ∧ η < tailMass k J (i+1)).card:ℝ) ≤ X*δ := by
  have he : 0 < exceptionalRatio := 𝓷            _
  have he' : exceptionalRatio < 1 := 𝕛.mpr                   (by
    have := decay_exponents.1; dsimp [delta]; exact neg_lt_zero.mpr (mul_pos this (𝒴            (by norm_num))))
  have hs : 0 < smallRatio := 𝓷            _
  have hs' : smallRatio < 1 := 𝕛.mpr                   (neg_lt_zero.mpr (mul_pos eta_pos (𝒴            (by norm_num))))
  have hw : 0 < windowRate := 𝓔                    (by norm_num) _
  have hw' : windowRate < 1 := 𝔗                                 (by norm_num) (by norm_num)
  let geom (r : ℝ) (J : ℕ) := r^J*(1-r)⁻¹
  have lim {r : ℝ} (h : 0 < r) (h' : r < 1) : Tendsto (geom r) atTop (𝓝 0) := by
    simpa [geom] using (tendsto_pow_atTop_nhds_zero_of_lt_one h.le h').mul_const ((1-r)⁻¹)
  have small : ∀ᶠ J : ℕ in atTop, exceptionalConst*geom exceptionalRatio J +
      (smallConst k*geom smallRatio J + windowConst k*geom windowRate J)/η < δ := by
    have h := ((lim he he').const_mul exceptionalConst).add
      ((((lim hs hs').const_mul (smallConst k)).add ((lim hw hw').const_mul (windowConst k))).div_const η)
    exact (show Tendsto _ atTop (𝓝 (0:ℝ)) by simpa using h).eventually_lt_const hδ
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp (window_scale_decay hk)
  filter_upwards [small,eventually_ge_atTop (max j₀ 1)] with J hJ hJ'
  intro X
  obtain ⟨M,hM,hact⟩ := active_scales X
  let I := 𝔑          J M
  let U := (range X).filter fun i => Squarefree (i+1) ∧ η < tailMass k J (i+1)
  let V := U \ I.biUnion (exceptionalSet X)
  let S (j i : ℕ) := smallScale k X (scaleStart j) (scaleEdge j) (scaleEnd j) (5/4) (i+1)
  let W (j i : ℕ) := windowScale k (scaleEnd j) (scaleEdge j) (nearLeft X (scaleStart j) k)
    (nearWidth (scaleStart j) k) (i+1)
  have hs0 j i : 0 ≤ S j i := by unfold S smallScale; positivity
  have hw0 j i : 0 ≤ W j i := by unfold W windowScale; positivity
  have hsum {i} (hi : i ∈ V) : η ≤ ∑ j ∈ I, (S j i + W j i) := by
    obtain ⟨hu,hexc⟩ := mem_sdiff.mp hi
    obtain ⟨hir,hf,hηi⟩ := mem_filter.mp hu
    have hix := mem_range.mp hir
    refine hηi.le.trans ((tailMass_scales hf ((show ((i+1:ℕ):ℝ) ≤ X by exact_mod_cast hix).trans hM)).trans ?_)
    apply sum_le_sum
    intro j hj
    have h1 : 1 ≤ j := (le_max_right j₀ 1).trans (hJ'.trans (mem_Ico.mp hj).1)
    apply ordinary_scale_split hk hf hix (scale_start_log_ge h1)
    exact le_of_not_gt (fun h => hexc (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hir,h⟩⟩))
  have active {j} (hj : j ∈ I) : (2:ℝ)^j ≤ 𝒜        X := by
    obtain ⟨m,rfl⟩ := 𝔨                             (by have := (mem_Ico.mp hj).2; omega : M ≠ 0)
    exact (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ (mem_Ico.mp hj).2)).trans (hact m rfl)
  have cover : U ⊆ I.biUnion (exceptionalSet X) ∪ V := by
    intro i hi
    by_cases h : i ∈ I.biUnion (exceptionalSet X)
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hi,h⟩)
  have hcount : (U.card:ℝ) ≤ (∑ j ∈ I, ((exceptionalSet X j).card:ℝ)) + V.card := by
    exact_mod_cast (𝓉                   cover).trans ((𝔊                    ..).trans (Nat.add_le_add_right card_biUnion_le _))
  have nt (c : ℝ) (hc : 0 ≤ c) (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
      (∑ j ∈ I, X*c*r^j) ≤ X*c*geom r J := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (finite_geom_tail hr hr' J M) (by positivity)
  have exc := (sum_le_sum (s := I) (fun j _ => exceptional_scale_decay X j)).trans
    (nt exceptionalConst (by dsimp [exceptionalConst]; positivity) _ he.le he')
  have h4 := 𝒬               (by norm_num : (1:ℝ) ≤ 4)
  have hsc : 0 ≤ smallConst k := by dsimp [smallConst]; positivity
  have hwc : 0 ≤ windowConst k := by dsimp [windowConst]; positivity [𝒬               (𝔪.mpr               hk), Mertens.mertens1Const_nonneg]
  have hSw := (sum_le_sum (s := I) (fun j _ => small_scale_decay k hk X j)).trans (nt _ hsc _ hs.le hs')
  have hWw := (sum_le_sum (s := I) (fun j hj => hj₀ j ((le_max_left j₀ 1).trans (hJ'.trans (mem_Ico.mp hj).1)) X (active hj))).trans (nt _ hwc _ hw.le hw')
  have hV : V ⊆ range X := fun _ hi => (mem_filter.mp (mem_sdiff.mp hi).1).1
  have vs : (V.card:ℝ)*η ≤ X*smallConst k*geom smallRatio J + X*windowConst k*geom windowRate J := by
    calc
      _ = ∑ _ ∈ V, η := by simp
      _ ≤ ∑ i ∈ V, ∑ j ∈ I, (S j i+W j i) := sum_le_sum fun _ h => hsum h
      _ = _ := sum_comm
      _ ≤ ∑ j ∈ I, ∑ i ∈ range X, (S j i+W j i) :=
        sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg hV (fun _ _ _ => add_nonneg (hs0 ..) (hw0 ..))
      _ ≤ _ := by simp_rw [sum_add_distrib]; exact add_le_add hSw hWw
  have vdiv := (le_div_iff₀ hη).mpr vs
  change (U.card:ℝ) ≤ _
  refine hcount.trans ((add_le_add exc vdiv).trans ?_)
  change _ ≤ (X:ℝ)*exceptionalConst*geom exceptionalRatio J at exc
  dsimp only [exceptionalRatio] at *
  convert mul_le_mul_of_nonneg_left hJ.le (𝒦               X) using 1; ring

end OMA.Distribution

namespace OMA.Distribution
open Finset

private theorem smooth_prime_small {p y n : ℕ} (hp : p.Prime) (h : p ∣ smoothPart (𝒞            y) n) :
    p ≤ y := by
  obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
  obtain ⟨hqy,hq'⟩ := 𝒢.mp                hq
  exact (𝓙                          hp hq').mp (hp.dvd_of_dvd_pow hpq) ▸ hqy

theorem smooth_coprime_rough (y n : ℕ) : (smoothPart (𝒞            y) n).Coprime (roughPart y n) := by
  by_contra h
  obtain ⟨p,hp,h₁,h₂⟩ := 𝓪.mp                             h
  exact (rough_prime_large hp h₂).not_ge (smooth_prime_small hp h₁)

theorem roughPart_dvd_squarefree_factor {n d v y : ℕ} (hn : n ≠ 0) (h : d*v = n) (hd : d ≤ y) :
    roughPart y n ∣ v := by
  have hd' : 0 < d := 𝒻                  (left_ne_zero_of_mul (h ▸ hn : d*v ≠ 0))
  have hc : d.Coprime (roughPart y n) := by
    by_contra h'
    obtain ⟨p,hp,hpd,hpr⟩ := 𝓪.mp                             h'
    exact (rough_prime_large hp hpr).not_ge ((𝓈             hd' hpd).trans hd)
  have hdvd : roughPart y n ∣ d*v := by
    rw [h]
    exact ⟨smoothPart (𝒞            y) n,(smoothPart_mul_roughPart hn y).symm.trans (𝓏            ..)⟩
  exact hc.symm.dvd_of_dvd_mul_left hdvd 

noncomputable def splitAverage (y n : ℕ) :=
  blockAverage (smoothPart (𝒞            y) n) (roughPart y n)

theorem collision_transfer {n d v J : ℕ} (hn : n ≠ 0) (h : d*v = n) (hd : d ≤ scaleStart J)
    (hv : Squarefree v) (hc : d.Coprime v) :
    |ratio n - splitAverage (scaleStart J) n| ≤ d.divisors.card * tailMass (2*d) J v := by
  let y := scaleStart J
  let m := smoothPart (𝒞            y) n
  let r := roughPart y n
  have hmr : m*r = n := smoothPart_mul_roughPart hn y
  have h₁ := blockAverage_error m r
  have h₂ := cross_pairs_le_marked (smooth_coprime_rough y n)
  have hd' : 0 < d := 𝒻                  (left_ne_zero_of_mul (h ▸ hn : d*v ≠ 0))
  change |ratio n - blockAverage m r| ≤ _
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (hmr ▸ h₁.1))]
  calc
    _ ≤ ((markedClose 2 n r).card:ℝ)/n.divisors.card := by
      rw [← hmr]
      exact h₁.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast h₂) (by positivity))
    _ ≤ d.divisors.card * markedSum (2*d) v r := by
      have hr : r ∣ v := roughPart_dvd_squarefree_factor hn h hd
      rw [← h]
      exact normalized_powerful_transfer hd' hv hc hr
    _ ≤ _ := mul_le_mul_of_nonneg_left (markedSum_le_tailMass (2*d) J v n) (𝒦               _)

theorem all_collision_count {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, ∀ X : ℕ,
      (((range X).filter fun i => η < |ratio (i+1) - splitAverage (scaleStart J) (i+1)|).card:ℝ) ≤ X*δ := by
  classical
  obtain ⟨D,hD⟩ := powerful_tail (half_pos hδ)
  let U := 𝓋          1 D
  let ε := δ/(2*(D+1:ℕ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have all : ∀ᶠ J : ℕ in atTop, ∀ d ∈ U, ∀ X : ℕ,
      (((range X).filter fun i => Squarefree (i+1) ∧ η/(d.divisors.card:ℝ) < tailMass (2*d) J (i+1)).card:ℝ) ≤ X*ε := by
    apply (eventually_all_finset U).mpr
    intro d hd
    have hd' : 0 < d := (𝓇.mp              hd).1
    have ht : 0 < d.divisors.card := card_pos.mpr ⟨1,𝓂.mpr                    hd'.ne'⟩
    exact squarefree_tail_count (𝓱           (by decide) hd') (div_pos hη (by positivity)) hε
  have grow : ∀ᶠ J : ℕ in atTop, D ≤ scaleStart J := by
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℝ) by norm_num)).eventually_ge_atTop D] with J hj
    apply 𝔇           
    exact hj.trans ((le_add_of_nonneg_right zero_le_one).trans (𝓴                   _))
  filter_upwards [all,grow] with J hJ hcut
  intro X
  let V := (powerfulCut X).filter fun d => D < d
  let L (d : ℕ) := (range X).filter fun i => d ∣ i+1
  let B (d : ℕ) := ((range X).filter fun i => Squarefree (i+1) ∧ η/d.divisors.card < tailMass (2*d) J (i+1)).image (fun i => d*(i+1)-1)
  have sub : (range X).filter (fun i => η < |ratio (i+1) - splitAverage (scaleStart J) (i+1)|) ⊆
      U.biUnion B ∪ V.biUnion L := by
    intro i hi
    obtain ⟨hir,hbad⟩ := mem_filter.mp hi
    have hix := mem_range.mp hir
    obtain ⟨d,v,hd,heq,hc,hv,hpow⟩ := powerful_split (i+1) (by omega)
    have hdv : d ∣ i+1 := ⟨v,heq⟩
    have hdx := (𝓈             (by omega) hdv).trans hix
    by_cases h : d ≤ D
    · have hT := hbad.trans_le (collision_transfer (by omega) heq.symm (h.trans hcut) hv hc)
      have ht : 0 < d.divisors.card := card_pos.mpr ⟨1,𝓂.mpr                    hd.ne'⟩
      apply 𝔅                    
      have hvx : v ≤ X := (𝓈             (Nat.succ_pos i) (show v ∣ i+1 from ⟨d,heq.trans (𝓏            ..)⟩)).trans hix
      obtain ⟨j,rfl⟩ := 𝔨                             hv.ne_zero
      refine mem_biUnion.mpr ⟨d,𝓇.mpr              ⟨hd,h⟩,𝒾.mpr                ⟨j,mem_filter.mpr
        ⟨𝓬.mpr                hvx,hv,(div_lt_iff₀ (by positivity)).mpr (by linarith only [hT])⟩,?_⟩⟩
      rw [← heq]; omega
    · apply 𝔁                     
      refine mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨mem_filter.mpr ⟨𝓇.mpr              ⟨hd,hdx⟩,hpow⟩,by omega⟩,
        mem_filter.mpr ⟨hir,hdv⟩⟩
  have h₁ : (∑ d ∈ U, ((B d).card:ℝ)) ≤ (U.card:ℝ)*(X*ε) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro d hd
    exact (𝕼.mpr           (𝓭                    (f := fun i => d*(i+1)-1) (s := (range X).filter
      fun i => Squarefree (i+1) ∧ η/d.divisors.card < tailMass (2*d) J (i+1)))).trans (hJ d hd X)
  have h₂ : (∑ d ∈ V, ((L d).card:ℝ)) ≤ X*(δ/2) := by
    calc
      _ ≤ ∑ d ∈ V, (X:ℝ)*(1/d) := sum_le_sum fun d _ => by
        simp only [L,𝔖                 ,mul_one_div]
        exact 𝓢              
      _ = _ := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hD V (fun d hd => ⟨(mem_filter.mp hd).2,(mem_filter.mp (mem_filter.mp hd).1).2⟩)).le (𝒦               X)
  have h₃ : (U.card:ℝ) * ε ≤ δ/2 := by
    simp only [U,Nat.card_Icc,Nat.add_sub_cancel,ε,𝕊           ,𝔉           ]
    rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  calc
    _ ≤ (∑ d ∈ U, ((B d).card:ℝ)) + ∑ d ∈ V, ((L d).card:ℝ) := by
      exact_mod_cast (𝓉                   sub).trans ((𝔊                    ..).trans (𝕳              card_biUnion_le card_biUnion_le))
    _ ≤ _ := by nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ (𝒦               X)]

end OMA.Distribution

namespace OMA.Distribution

/-- Neighborhood statements on this filter hold outside sets of density zero. -/
noncomputable def densityOne : Filter ℕ where
  sets := {A | ∀ δ > (0:ℝ), ∀ᶠ N in atTop, freq Aᶜ N ≤ δ}
  univ_sets := by intro δ hδ; exact Eventually.of_forall (fun _ => by simp [freq,Set.partialDensity,hδ.le])
  sets_of_superset := by
    intro A B ha hAB δ hδ
    exact (ha δ hδ).mono fun N hh => (freq_mono (compl_subset_compl.mpr hAB) N).trans hh
  inter_sets := by
    intro A B hA hB δ hδ
    filter_upwards [hA (δ/2) (half_pos hδ),hB (δ/2) (half_pos hδ)] with N ha hb
    rw [compl_inter]
    exact (freq_cover (Set.Subset.rfl : Aᶜ ∪ Bᶜ ⊆ Aᶜ ∪ Bᶜ) N).trans (by linarith)

theorem roughCoeff_tendsto (y : ℕ) {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun n => divisorCoeff t (roughPart y n)) densityOne (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  change ∀ δ > (0:ℝ), ∀ᶠ N in atTop, freq _ N ≤ δ
  intro δ hδ
  apply (roughCoeff_in_density y ht (half_pos hε) hδ).mono
  intro N hh
  exact (freq_mono (fun n hn => by
    change ¬dist _ _ < ε at hn
    rw [dist_zero_right] at hn
    change ε/2 < _
    linarith) N).trans hh

end OMA.Distribution


open Set Filter Topology MeasureTheory Finset
open scoped BoundedContinuousFunction ENNReal
namespace OMA.Distribution

abbrev Phase := AddCircle (1:ℝ)

noncomputable def uniformPhase : ProbabilityMeasure Phase := ⟨AddCircle.haarAddCircle,inferInstance⟩

private theorem test_integrable (f : C(Phase,ℂ)) (μ : ProbabilityMeasure Phase) :
    Integrable f (μ : Measure Phase) := f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem integral_dist_le (μ : ProbabilityMeasure Phase) (f g : C(Phase,ℂ)) :
    dist (∫ x, f x ∂(μ : Measure Phase)) (∫ x, g x ∂(μ : Measure Phase)) ≤ dist f g := by
  rw [dist_eq_norm,← integral_sub (test_integrable f μ) (test_integrable g μ)]
  simpa using norm_integral_le_of_norm_le_const (μ := (μ:Measure Phase))
    (ae_of_all _ (fun x => (dist_eq_norm (f x) (g x)) ▸ ContinuousMap.dist_apply_le_dist x))

/-- A circle probability measure is determined continuously by its integer
Fourier coefficients. The index filter may itself encode convergence in density. -/
theorem weak_phase_of_fourier {ι : Type*} {F : Filter ι} (μ : ι → ProbabilityMeasure Phase)
    (h : ∀ k : ℤ, Tendsto (fun i => ∫ x, fourier k x ∂(μ i:Measure Phase)) F
      (𝓝 (∫ x, fourier k x ∂(uniformPhase:Measure Phase)))) :
    Tendsto μ F (𝓝 uniformPhase) := by
  let good (f : C(Phase,ℂ)) := Tendsto (fun i => ∫ x, f x ∂(μ i:Measure Phase)) F
    (𝓝 (∫ x, f x ∂(uniformPhase:Measure Phase)))
  have hs (f : C(Phase,ℂ)) (hf : f ∈ Submodule.span ℂ (𝖀         (@fourier (1:ℝ)))) : good f := by
    induction hf using Submodule.span_induction with
    | mem f hf => obtain ⟨k,rfl⟩ := hf; exact h k
    | zero => simpa [good] using (tendsto_const_nhds (f := F) (x := (0:ℂ)))
    | add f g _ _ hf hg =>
      simpa [good,integral_add (test_integrable f _) (test_integrable g _)] using hf.add hg
    | smul c f _ hf =>
      simpa [good,integral_const_mul] using hf.const_mul c
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mpr
  intro u
  let f := u.toContinuousMap
  change good f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hd : Dense (Submodule.span ℂ (𝖀         (@fourier (1:ℝ))) : Set C(Phase,ℂ)) := by
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, span_fourier_closure_eq_top,Submodule.top_coe]
  obtain ⟨g,hg,hfg⟩ := hd.exists_dist_lt f (show 0 < ε/3 by linarith)
  filter_upwards [Metric.tendsto_nhds.mp (hs g hg) (ε/3) (by linarith)] with i hi
  have h₁ := integral_dist_le (μ i) f g
  have h₂ := integral_dist_le uniformPhase g f
  rw [dist_comm g f] at h₂
  exact (dist_triangle4 _ _ _ _).trans_lt (by linarith)

end OMA.Distribution

namespace OMA.Distribution

noncomputable def divisorPhaseMeasure (r : ℕ) (hr : r ≠ 0) : ProbabilityMeasure Phase :=
  let S := r.divisors
  let μ := ((S.card:ℝ≥0∞)⁻¹) • ∑ e ∈ S, Measure.dirac (𝓅         2 e : Phase)
  ⟨μ,⟨by
    have hc : 0 < S.card := card_pos.mpr ⟨1,𝓂.mpr                    hr⟩
    simp [μ,Measure.finsetSum_apply,ENNReal.inv_mul_cancel (𝓮.mpr                hc.ne') (ENNReal.natCast_ne_top _)]
  ⟩⟩

theorem integral_divisorPhaseMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {r : ℕ} (hr : r ≠ 0) (f : Phase → E) :
    ∫ x, f x ∂(divisorPhaseMeasure r hr : Measure Phase) =
      (r.divisors.card:ℝ)⁻¹ • ∑ e ∈ r.divisors, f (𝓅         2 e : Phase) := by
  change (∫ x, f x ∂((r.divisors.card:ℝ≥0∞)⁻¹ • ∑ e ∈ r.divisors, Measure.dirac (𝓅         2 e : Phase))) = _
  rw [integral_smul_measure,integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  simp

end OMA.Distribution

namespace OMA.Distribution
open MeasureTheory Finset AddCircle

private theorem phase_fourier_eval (k : ℤ) {e : ℕ} (he : 0 < e) :
    fourier k (𝓅         2 e : Phase) = (e:ℂ)^(((2*Real.pi*k / 𝒜        2:ℝ):ℂ)*Complex.I) := by
  rw [fourier_coe_apply, 𝓲                           (𝓮.mpr                he.ne')]
  have h := 𝔐                  (𝒦               e)
  change ((𝒜        e:ℝ):ℂ) = 𝔙           (e:ℂ) at h
  rw [← h,𝓅        ]
  push_cast
  congr 1
  ring

theorem roughPhase_weak (y : ℕ) :
    Tendsto (fun n => divisorPhaseMeasure (roughPart y n) (roughPart_pos y n).ne') densityOne (𝓝 uniformPhase) := by
  apply weak_phase_of_fourier
  intro k
  by_cases hk : k=0
  · subst k
    simpa using (tendsto_const_nhds (f := densityOne) (x := (1:ℂ)))
  let t : ℝ := 2*Real.pi*k/𝒜        2
  have ht : t ≠ 0 := by dsimp [t]; exact div_ne_zero (mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hk)) (𝒴            (by norm_num)).ne'
  have limit : (∫ x, fourier k x ∂(uniformPhase:Measure Phase)) = 0 := by
    have hh := congrFun (fourierCoeff_fourier (T := (1:ℝ)) k) 0
    simpa [fourierCoeff,Pi.single_eq_of_ne (Ne.symm hk),uniformPhase] using hh
  rw [limit]
  refine (roughCoeff_tendsto y ht).congr fun n => ?_
  rw [integral_divisorPhaseMeasure,divisorCoeff]
  simp_rw [𝖈                , 𝖊                 , 𝔱                     , div_eq_inv_mul]
  congr 1
  exact sum_congr rfl fun e he => (phase_fourier_eval k (𝒯                       he)).symm

noncomputable def circleOccupancy (m : ℕ) (x : Phase) := phaseOccupancy m (equivIco 1 0 x).val

theorem circleOccupancy_coe (m : ℕ) (t : ℝ) :
    circleOccupancy m (t:Phase) = phaseOccupancy m t := by
  unfold circleOccupancy
  change phaseOccupancy m (toIcoMod (by norm_num : 0 < (1:ℝ)) 0 t) = _
  simpa [toIcoMod_eq_fract_mul] using phaseOccupancy_fract m t

private theorem layer_frontier_finite (m k : ℕ) :
    (frontier {x : Phase | k < circleOccupancy m x}).Finite := by
  classical
  let F := insert (0:Phase) ((phaseBreaks m).image fun t : ℝ => (t:Phase))
  apply F.finite_toSet.subset
  intro x hx
  by_contra h
  have h₀ : x ≠ ((0:ℝ):Phase) := by simpa using fun e : x = 0 => h (e ▸ mem_insert_self ..)
  let u (z : Phase) := (equivIco (1:ℝ) 0 z).val
  have hu : ContinuousAt u x := continuous_subtype_val.continuousAt.comp (continuousAt_equivIco 1 0 h₀)
  have hmem z : u z ∈ Set.Ico 0 1 := by simpa [u] using (equivIco (1:ℝ) 0 z).property
  have hn (b : ℝ) (hb : b ∈ phaseBreaks m) : b ≠ u x := by
    rintro rfl
    apply h
    apply Ĝ                       
    exact 𝒾.mpr                ⟨u x,hb,coe_equivIco⟩
  have ev : ∀ᶠ z in 𝓝 x, ∀ b ∈ phaseBreaks m, b ≤ u z ↔ b ≤ u x := by
    apply (eventually_all_finset _).mpr
    intro b hb
    rcases lt_or_gt_of_ne (hn b hb) with hlt | hlt
    · exact (hu.tendsto.eventually_const_lt hlt).mono fun z hz => iff_of_true hz.le hlt.le
    · exact (hu.tendsto.eventually_lt_const hlt).mono fun z hz => iff_of_false hz.not_ge hlt.not_ge
  have same := ev.mono fun z hz => phaseOccupancy_piecewise (hmem z) (hmem x) hz
  let S := {x : Phase | k < circleOccupancy m x}
  by_cases hxm : x ∈ S
  · have near : S ∈ 𝓝 x := same.mono fun z hz => by
      change k < phaseOccupancy m (u z); rw [hz]; exact hxm
    exact hx.2 (mem_interior_iff_mem_nhds.mpr near)
  · have near : Sᶜ ∈ 𝓝 x := same.mono fun z hz => by
      change ¬k < phaseOccupancy m (u z); rw [hz]; exact hxm
    exact (mem_closure_iff_nhds.mp hx.1 Sᶜ near).elim (fun _ h => h.1 h.2)

private theorem layer_measurable (m k : ℕ) :
    MeasurableSet {x : Phase | k < circleOccupancy m x} := by
  let S := {x : Phase | k < circleOccupancy m x}
  have h : (S \ interior S).Finite := (layer_frontier_finite m k).subset (fun _ h => ⟨subset_closure h.1,h.2⟩)
  have eq : S = interior S ∪ (S \ interior S) := by ext z; simp; exact fun hz => interior_subset hz
  change MeasurableSet S
  rw [eq]
  exact isOpen_interior.measurableSet.union h.measurableSet

noncomputable def phaseStatistic (m : ℕ) (x : Phase) : ℝ := (circleOccupancy m x : ℝ)/m.divisors.card

private theorem statistic_integral (μ : ProbabilityMeasure Phase) (m : ℕ) :
    ∫ x, phaseStatistic m x ∂(μ:Measure Phase) =
      (∑ k ∈ range m.divisors.card, (μ:Measure Phase).real {x | k < circleOccupancy m x}) / m.divisors.card := by
  classical
  have he (x : Phase) : (circleOccupancy m x:ℝ) =
      ∑ k ∈ range m.divisors.card, ({z : Phase | k < circleOccupancy m z}:Set Phase).indicator (fun _ => (1:ℝ)) x := by
    have hf : (range m.divisors.card).filter (fun k => k < circleOccupancy m x) = range (circleOccupancy m x) := by
      ext k
      simp only [𝒩                ,𝓬               ,and_iff_right_iff_imp]
      exact fun h => h.trans_le (phaseOccupancy_le m _)
    simp only [Set.indicator_apply,Set.mem_ofPred_eq,← sum_filter,hf,sum_const,card_range,nsmul_eq_mul,mul_one]
  simp_rw [phaseStatistic,integral_div,he]
  rw [integral_finsetSum]
  · congr 1
    apply sum_congr rfl
    intro k _
    rw [integral_indicator (layer_measurable m k),setIntegral_const]
    simp [measureReal_def]
  · intro k _
    exact (integrable_const _).indicator (layer_measurable m k)

theorem fixed_phase_statistic (y m : ℕ) :
    Tendsto (fun n => ∫ x, phaseStatistic m x ∂(divisorPhaseMeasure (roughPart y n) (roughPart_pos y n).ne' : Measure Phase))
      densityOne (𝓝 (phaseMean m)) := by
  have avg : (∫ x, phaseStatistic m x ∂(uniformPhase:Measure Phase)) = phaseMean m := by
    rw [show (uniformPhase:Measure Phase) = haarAddCircle by rfl, integral_haarAddCircle]
    simp only [inv_one,one_smul]
    have h := AddCircle.intervalIntegral_preimage (1:ℝ) 0 (phaseStatistic m)
    simpa [phaseStatistic,phaseMean,circleOccupancy_coe] using h.symm
  rw [← avg]
  simp_rw [statistic_integral]
  apply Tendsto.div_const
  apply tendsto_finsetSum
  intro k _
  have hf : (uniformPhase:Measure Phase) (frontier {x : Phase | k < circleOccupancy m x}) = 0 := by
    change haarAddCircle _ = 0
    have he : (volume : Measure Phase) = haarAddCircle := by
      simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1:ℝ)))
    rw [← he]
    let : NullSingletonClass (volume : Measure Phase) := ⟨fun x => by
      simpa using (AddCircle.volume_closedBall (1:ℝ) (x := x) 0)⟩
    exact (layer_frontier_finite m k).measure_zero _
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' (roughPhase_weak y) hf)

end OMA.Distribution

namespace OMA.Distribution
open Finset MeasureTheory

private theorem splitAverage_integral (y n : ℕ) :
    splitAverage y n =
      ∫ x, phaseStatistic (smoothPart (𝒞            y) n) x
        ∂(divisorPhaseMeasure (roughPart y n) (roughPart_pos y n).ne' : Measure Phase) := by
  rw [integral_divisorPhaseMeasure,splitAverage,blockAverage,(smooth_coprime_rough y n).card_divisors_mul]
  simp only [phaseStatistic,circleOccupancy_coe,phaseOccupancy_fract,𝓺           ,smul_eq_mul,
    div_eq_mul_inv,mul_inv,← 𝔦             ]
  ring

theorem splitAverage_mixing (y : ℕ) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, freq {n | η < |splitAverage y n - phaseMean (smoothPart (𝒞            y) n)|} N ≤ δ := by
  classical
  let P := 𝒞            y
  obtain ⟨k,hcap⟩ := cap_error P (fun _ hp => (𝒢.mp                hp).2) (half_pos hδ)
  let D := capMod P k
  let M := D.divisors.image (smoothPart P)
  let good (n : ℕ) := ∀ m ∈ M, dist
    (∫ x, phaseStatistic m x ∂(divisorPhaseMeasure (roughPart y n) (roughPart_pos y n).ne' : Measure Phase))
    (phaseMean m) < η
  have ev : ∀ᶠ n in densityOne, good n := by
    apply (eventually_all_finset M).mpr
    intro m _
    exact Metric.tendsto_nhds.mp (fixed_phase_statistic y m) η hη
  have small : ∀ᶠ N in atTop, freq {n | ¬good n} N ≤ δ/2 := ev (δ/2) (half_pos hδ)
  have cov : {n | η < |splitAverage y n - phaseMean (smoothPart P n)|} ⊆
      {n | smoothPart P (n.gcd D) ≠ smoothPart P n} ∪ {n | ¬good n} := by
    intro n hn
    by_cases heq : smoothPart P (n.gcd D) = smoothPart P n
    · apply Or.inr
      intro hg
      have hmem : smoothPart P n ∈ M := heq ▸ 𝔰                       _
        (𝓁.mpr                ⟨𝕩                 ..,(capMod_pos (fun p hp => (𝒢.mp                hp).2) k).ne'⟩)
      have h := hg _ hmem
      rw [← splitAverage_integral,𝕶           ] at h
      exact hn.not_ge h.le
    · exact Or.inl heq
  filter_upwards [hcap,small] with N h₁ h₂
  exact (freq_cover cov N).trans (by change _ + _ ≤ δ; linarith)

private theorem freq_le_shift_count (S : Set ℕ) [DecidablePred (· ∈ S)] (N : ℕ) :
    freq S N ≤ (1+(((range N).filter fun i => i+1 ∈ S).card:ℝ))/N := by
  let B := (range N).filter fun i => i+1 ∈ S
  have cov : S ∩ Set.Iio N ⊆ (({0}:Finset ℕ) ∪ B.image Nat.succ : Finset ℕ) := by
    intro n hn
    cases n with
    | zero => exact 𝔅                     _ (mem_singleton_self _)
    | succ n => exact 𝔁                      _ (𝔰                       _ (mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_of_succ_lt hn.2),hn.1⟩))
  simp only [freq,Set.partialDensity,𝕮             ,𝕭             ]
  have hd : (Set.Iio N).ncard = N := by simp
  rw [hd]
  apply div_le_div_of_nonneg_right _ (𝒦               _)
  have h₁ := (Set.ncard_le_ncard cov).trans_eq (𝔏                    _)
  exact_mod_cast h₁.trans ((𝔊                    ..).trans
    (𝕳              (𝔷                     0).le 𝓭                   ))

theorem distribution_from_collision_and_mixing :
    type_of% @Erdos448.erdos_448.variants.hall_tenenbaum_distribution := by
  classical
  apply of_smooth_approximation
  intro η hη δ hδ
  obtain ⟨J,hJ⟩ := (all_collision_count (half_pos hη) (show 0 < δ/4 by linarith)).exists
  let y := scaleStart J
  let P := 𝒞            y
  refine ⟨P,fun _ h => (𝒢.mp                h).2, phaseMean,?_⟩
  let A := {n | η/2 < |ratio n - splitAverage y n|}
  let B := {n | η/2 < |splitAverage y n - phaseMean (smoothPart P n)|}
  have cov : {n | η < |ratio n - phaseMean (smoothPart P n)|} ⊆ A ∪ B := by
    intro n hn
    change η/2 < _ ∨ η/2 < _
    by_contra! h
    change η < _ at hn
    exact hn.not_ge (by linarith [abs_sub_le (ratio n) (splitAverage y n) (phaseMean (smoothPart P n))])
  filter_upwards [splitAverage_mixing y (half_pos hη) (half_pos hδ),
    (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).eventually_lt_const (show 0 < δ/4 by linarith),
    eventually_gt_atTop 0] with N hmix hzero hN
  have ht := freq_le_shift_count A N
  have hc : freq A N ≤ 1/N + δ/4 := by
    refine ht.trans ?_
    rw [add_div]
    apply add_le_add_right
    apply (div_le_iff₀ (by positivity : 0 < (N:ℝ))).mpr
    rw [mul_comm]
    convert! hJ N using 1
  exact (freq_cover cov N).trans (by change freq A N + freq B N ≤ δ; change freq B N ≤ δ/2 at hmix; linarith)

end OMA.Distribution

theorem distribution_main : type_of% @Erdos448.erdos_448.variants.hall_tenenbaum_distribution :=
  OMA.Distribution.distribution_from_collision_and_mixing

theorem OMA.solution : OMA.R_Erdos448_erdos_448_variants_hall_tenenbaum_upper_bound_R1.H1 := by
  obtain ⟨F, hmono, -, -, hd⟩ := distribution_main
  exact ⟨F, hmono, hd⟩
