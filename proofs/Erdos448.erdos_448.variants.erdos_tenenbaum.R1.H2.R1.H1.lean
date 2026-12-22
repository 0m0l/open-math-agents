import OMAReductions.R_Erdos448_erdos_448_variants_erdos_tenenbaum_R1_H2_R1
import Mathlib
open Filter renaming limsup_le_of_le → 𝔊,limsup_le_limsup → 𝕰,le_limsup_of_le → 𝕱
open Filter.Eventually renaming of_forall → 𝓗
open Finset renaming mem_filter → 𝒢,sum_le_sum → 𝒦,range → 𝒩,sum_le_sum_of_subset_of_nonneg → 𝒪,mul_sum → 𝒱,sum_congr → 𝒵,sum_add_distrib → 𝒷,mem_powerset → 𝒹,sum_comm → 𝒽,sum_nonneg → 𝒿,mem_Icc → 𝓀,prod_nonneg → 𝓁,mem_product → 𝓃,sum_filter → 𝓆,Icc → 𝓇,sum_const → 𝓈,mem_range → 𝓉,mem_image → 𝓊,card_le_card → 𝓌,mem_sdiff → 𝓍,prod_div_distrib → 𝓎,sum_image → 𝓒,prod_congr → 𝓨,mem_sigma → 𝓩,Ico → 𝓫,card_biUnion_le → 𝓬,card_pos → 𝓭,prod_one_add → 𝓲,mem_biUnion → 𝓵,prod_const → 𝓷,mem_erase → 𝓻,prod_dvd_prod_of_subset → 𝓼,sum_sub_distrib → 𝔈,mem_union_right → 𝔉,sum_range_succ → 𝔍,mem_union_left → 𝔎,single_le_sum → 𝔐,filter_subset → 𝔑,card_image_le → 𝔒,prod_filter → 𝔛,card_range → 𝔣,sum_sigma → 𝔤,prod_pos → 𝔩,sum_mul → 𝔭,mem_coe → 𝔮,mem_Ico → 𝔯,le_sup → 𝔰,sup_mem_of_nonempty → 𝕂,sup_empty → 𝕃,sum_union_inter → 𝕄,sum_sigma' → 𝕆,sum_range_reflect → 𝕊,sum_range_add_sum_Ico → 𝕌,sum_mul_sq_le_sq_mul_sq → 𝕍,sum_ite_eq' → 𝕎,sum_insert → 𝕏,sum_empty → 𝕐,sum_Ico_eq_sum_range → 𝕒,sdiff_subset → 𝕓,range_mono → 𝕔,prod_union → 𝕕,prod_sum → 𝕖,prod_subset → 𝕗,prod_singleton → 𝕘,prod_le_prod_of_subset_of_le_one → 𝕙,prod_le_prod → 𝕚,prod_le_one → 𝕛,prod_eq_zero → 𝕜,prod_attach → 𝕝,mul_prod_erase → 𝕞,mem_union → 𝕟,mem_pi → 𝕠,mem_of_mem_erase → 𝕡,mem_image_of_mem → 𝕢,image_subset_image → 𝕣,image_subset_iff → 𝕤,dvd_prod_of_mem → 𝕥,disjoint_left → 𝕦,card_union_le → 𝕧,card_product → 𝕨,card_powerset → 𝕩,card_image_of_injective → 𝕪,card_filter_le → 𝕫,card_erase_add_one → 𝕬,card_eq_sum_card_image → 𝕭,card_eq_sum_card_fiberwise → 𝕮,Ico_eq_empty_of_le → 𝕯
open Nat renaming primesLE → 𝒞,prime_of_mem_primeFactors → 𝒬,mem_primesLE → 𝒯,cast_nonneg → 𝒲,prod_primeFactors_of_squarefree → 𝒴,dvd_of_mem_primeFactors → 𝒶,pos_of_ne_zero → 𝓂,mem_divisors → 𝓋,mul_comm → 𝓏,cast_div_le → 𝓑,mul_div_cancel' → 𝓔,le_of_dvd → 𝓖,pos_of_mem_divisors → 𝓘,dvd_div_iff_mul_dvd → 𝓙,one_mem_divisors → 𝓛,coprime_of_squarefree_mul → 𝓜,squarefree_mul → 𝓦,eq_zero_or_pos → 𝓧,cast_prod → 𝓪,le_div_iff_mul_le → 𝓰,cast_ofNat → 𝓳,mem_primeFactors → 𝓴,card_multiples → 𝓸,primeFactors → 𝔀,le_of_mem_primeFactors → 𝔅,support_factorization → 𝔇,le_mul_of_pos_right → 𝔏,lt_or_ge → 𝔓,le_floor → 𝔔,floor_le → 𝔖,cast_mul → 𝔗,primeFactors_mono → 𝔙,pos_of_dvd_of_pos → 𝔚,mul_pos → 𝔜,primeFactors_mul → 𝔡,coprime_one_left → 𝔢,sub_add_cancel → 𝔦,one_le_two_pow → 𝔧,div_mul_cancel → 𝔨,factorial_pos → 𝔫,card_divisors → 𝔬,cast_pow → 𝔴,cast_one → 𝔵,cast_add → 𝔶,div_pos → 𝔷,find → 𝔾
open Nat.Coprime renaming mul_right → 𝔁,mul_left → 𝔸
open Real renaming log → 𝒜,exp → 𝒥,log_nonneg → 𝒰,log_le_log → 𝒳,exp_le_exp → 𝒸,log_pos → 𝒻,exp_nonneg → 𝒾,exp_add → 𝓅,prod_one_add_le_exp_sum → 𝓐,rpow_def_of_pos → 𝓓,norm_eq_abs → 𝓚,exp_lt_one_iff → 𝓠,log_pow → 𝓢,sqrt → 𝓣,log_le_sub_one_of_pos → 𝓥,exp_pos → 𝓮,exp_log → 𝓯,rpow_pos_of_pos → 𝓱,log_two_gt_d9 → 𝓶,log_inv → 𝓹,log_div → 𝓺,rpow_nonneg → 𝓽,exp_nat_mul → 𝓾,summable_nat_rpow_inv → 𝔃,log_lt_sub_one_of_pos → 𝔄,log_le_rpow_div → 𝔘,one_le_exp_iff → 𝔞,add_one_le_exp → 𝔟,rpow_natCast → 𝔥,sqrt_nonneg → 𝔪,sqrt_pos → 𝔱,log_sqrt → 𝔲,log_exp → 𝔳,sq_sqrt → 𝕲,rpow_zero → 𝕳,rpow_two → 𝕴,rpow_sub → 𝕵,rpow_one → 𝕶,rpow_le_rpow → 𝕷,rpow_add → 𝕸,pow_div_factorial_le_exp → 𝕹,one_sub_inv_le_log_of_pos → 𝕺,one_lt_exp_iff → 𝕻,one_le_sqrt → 𝕼,mul_rpow → 𝕽,log_zero → 𝕾,log_prod → 𝕿,log_nonpos → 𝖀,log_nat_eq_sum_factorization → 𝖁,log_mul → 𝖂,le_log_iff_exp_le → 𝖃,finsetProd_rpow → 𝖄,exp_zero → 𝖅,exp_one_lt_three → 𝖆,exp_one_gt_two → 𝖇,exp_neg → 𝖈,exp_le_one_iff → 𝖉,div_rpow → 𝖊,dist_eq → 𝖋
open Set renaming InjOn → 𝓿,inter_subset_inter_left → 𝔂,univ → 𝔹


-- Derived from the merged proof of Erdos448.erdos_448.variants.erdos_tenenbaum.R1.H2 (copied below, its OMA.solution renamed parent_main).
-- H1 restricts to squarefree arguments (monotonicity of upper density) and extends the small-t bound
-- to all t > 0 using upper density at most 1.

/-!
# The Hall–Tenenbaum upper bound for dyadic divisor occupancy

We bound the number of squarefree inputs with sparse divisor occupancy at every
finite cutoff. The energy of close divisor pairs is grouped by the largest
prime in their reduced support. Small supports use a fractional prime weight,
and large supports use a Rankin estimate. Summing over powerful factors
extends the finite bound to all inputs before taking the upper density.

The powerful decomposition is adapted from the Apache-2.0 open-math-agents proof
`Erdos448.erdos_448.variants.erdos_tenenbaum.R1.H2.R1.H3.lean`. The density
monotonicity and the coprime factor argument are adapted from its Apache-2.0
reduction `Erdos448.erdos_448.variants.erdos_tenenbaum.R1.H2.R1.lean`
(credited there to @marcusbuffett). The Mertens estimates in this file are from
the staged Apache-2.0 proof `Erdos448.erdos_448.variants.erdos_tenenbaum.R1.H1.lean`
(credit @deepqntm, with the estimates taken there from the Romanoff proof).
-/

namespace OMA.HT448

open Erdos448 Filter Set
open scoped Topology

def Powerful (d : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ d → p ^ 2 ∣ d

theorem powerful_split (n : ℕ) : 0 < n →
    ∃ d m : ℕ, 0 < d ∧ n = d * m ∧ d.Coprime m ∧ Squarefree m ∧ Powerful d := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro _
    by_cases hk1 : k = 1
    · subst hk1
      refine ⟨1, p, one_pos, by simp, 𝔢                    p, hp.squarefree, ?_⟩
      intro q hq hqd
      have := 𝓖             one_pos hqd
      have := hq.two_le
      omega
    · refine ⟨p ^ k, 1, pow_pos hp.pos k, by simp, Nat.coprime_one_right _, squarefree_one, ?_⟩
      intro q hq hqd
      have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqd)
      subst hqp
      exact pow_dvd_pow q (by omega)
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | one =>
    intro _
    refine ⟨1, 1, one_pos, by simp, 𝔢                    1, squarefree_one, ?_⟩
    intro q hq hqd
    have := 𝓖             one_pos hqd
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
    refine ⟨d₁ * d₂, m₁ * m₂, 𝔜           hd₁ hd₂, by ring, ?_, ?_, ?_⟩
    · exact 𝔸                    (𝔁                     hc₁ h12) (𝔁                     h21 hc₂)
    · exact (𝓦                  hmm).mpr ⟨hs₁, hs₂⟩
    · intro q hq hqd
      rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
      · exact Dvd.dvd.mul_right (hp₁ q hq h) d₂
      · exact Dvd.dvd.mul_left (hp₂ q hq h) d₁

private theorem upperMono {S T : Set ℕ} (h : S ⊆ T) : S.upperDensity ≤ T.upperDensity := by
  apply 𝕰                      
  · apply 𝓗                          
    intro n
    apply div_le_div_of_nonneg_right _ (𝒲               _)
    exact_mod_cast Set.ncard_le_ncard
      (𝔂                           _ (𝔂                           𝔹        h))
      ((Set.finite_Iio n).subset Set.inter_subset_right)
  · exact isCoboundedUnder_le_of_le atTop (x := (0:ℝ)) (fun _ => by unfold Set.partialDensity; positivity)
  · exact isBoundedUnder_of_eventually_le (a := (1:ℝ))
      (𝓗                           (fun _ => Set.partialDensity_le_one _ _ _))


def bad (t : ℝ) : Set ℕ := {m | (tauPlus m : ℝ) < t * m.divisors.card}

def squareBad (t : ℝ) : Set ℕ := {m | Squarefree m ∧ m ∈ bad t}

theorem bad_subset (t : ℝ) : bad t ⊆
    {n | ∃ d m : ℕ, 0 < d ∧ Powerful d ∧ n = d * m ∧ m ∈ squareBad (t * d.divisors.card)} := by
  intro n hn
  change (tauPlus n : ℝ) < t * n.divisors.card at hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp [tauPlus] at hn
  obtain ⟨d,m,hd,rfl,hdm,hm,hdf⟩ := powerful_split n (𝓂                  hn0)
  refine ⟨d,m,hd,hdf,rfl,hm,?_⟩
  have hdiv : m.divisors ⊆ (d*m).divisors := by
    intro a ha
    exact 𝓋.mpr                ⟨(𝓋.mp                ha).1.trans (dvd_mul_left _ _),hn0⟩
  have hτ : tauPlus m ≤ tauPlus (d*m) := 𝓌                   (𝕣                         hdiv)
  rw [hdm.card_divisors_mul, 𝔗           , ← mul_assoc] at hn
  exact lt_of_le_of_lt (by exact_mod_cast hτ) hn

def dilationBound : Prop := ∃ K > (0:ℝ), ∀ c : ℝ, 0 ≤ c → ∀ B : ℕ → Set ℕ,
    (∀ d, 0 < d → Powerful d → (B d).upperDensity ≤ c * d.divisors.card) →
    {n | ∃ d m : ℕ, 0 < d ∧ Powerful d ∧ n = d*m ∧ m ∈ B d}.upperDensity ≤ K*c

private theorem density_le_one (A : Set ℕ) : A.upperDensity ≤ 1 := by
  apply 𝔊                     
  · exact isCoboundedUnder_le_of_le atTop (x := (0:ℝ)) (fun _ => by unfold Set.partialDensity; positivity)
  · exact .of_forall (fun n => Set.partialDensity_le_one _ _ n)

private theorem density_nonneg (A : Set ℕ) : 0 ≤ A.upperDensity := by
  apply 𝕱                     
  · exact isBoundedUnder_of_eventually_le (a := (1:ℝ))
      (𝓗                           (fun _ => Set.partialDensity_le_one _ _ _))
  · intro b hb
    obtain ⟨n,hn⟩ := hb.exists
    exact le_trans (by unfold Set.partialDensity; positivity) hn

theorem of_squarefree (dilate : dilationBound)
    (square : ∃ C > (0 : ℝ), ∀ t : ℝ, 0 < t → t ≤ 1/2 →
      (squareBad t).upperDensity ≤ C * (t * 𝒜        (2/t))) :
    type_of% @Erdos448.erdos_448.variants.hall_tenenbaum_upper_bound := by
  obtain ⟨C,hC,hs⟩ := square
  obtain ⟨K,hK,hD⟩ := dilate
  let M := max C 4
  have hM : 0 < M := hC.trans_le (le_max_left ..)
  apply Asymptotics.IsBigO.of_bound (K*M)
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [pos, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with t ht ht'
  change t < 1/2 at ht'
  have hlog : 1/2 ≤ 𝒜        (2/t) := by
    have := 𝒳               (by norm_num : (0:ℝ) < 2)
      (show 2 ≤ 2/t by rw [le_div_iff₀ ht]; linarith)
    linarith [𝓶                 ]
  let B (d : ℕ) := squareBad (t*d.divisors.card)
  have bound := hD (M*(t*𝒜        (2/t))) (by positivity) B (by
    intro d hd _
    let D : ℝ := d.divisors.card
    have h1 : 1 ≤ D := by
      dsimp [D]
      exact_mod_cast (show 1 ≤ d.divisors.card from 𝓭.mpr               ⟨1,𝓛.mpr                    hd.ne'⟩)
    change (squareBad (t*D)).upperDensity ≤ M*(t*𝒜        (2/t))*D
    have htD : 0 < t * D := by positivity
    by_cases h : t*D ≤ 1/2
    · refine (hs _ htD h).trans ?_
      have hr : 𝒜        (2/(t*D)) ≤ 𝒜        (2/t) := by
        apply 𝒳               (by positivity)
        exact div_le_div_of_nonneg_left (by norm_num) ht (by nlinarith)
      calc
        _ ≤ C * ((t*D) * 𝒜        (2/t)) := by gcongr
        _ ≤ M * ((t*D) * 𝒜        (2/t)) := by
          apply mul_le_mul_of_nonneg_right (le_max_left ..)
          positivity
        _ = _ := by ring
    · refine (density_le_one _).trans ?_
      have h4 : 4 ≤ M := le_max_right ..
      have h2 : 2 ≤ M * 𝒜        (2/t) := by nlinarith [mul_nonneg (sub_nonneg.mpr h4) (show 0 ≤ 𝒜        (2/t) by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h2) htD.le])
  change ‖(bad t).upperDensity‖ ≤ K*M*‖t*𝒜        (2/t)‖
  rw [𝓚               , abs_of_nonneg (density_nonneg _), 𝓚               , abs_of_nonneg (by positivity)]
  simpa [mul_assoc] using (upperMono (bad_subset t)).trans bound

def energy (n : ℕ) : ℕ :=
  ∑ k ∈ n.divisors.image (Nat.log 2), ((n.divisors.filter (fun d => Nat.log 2 d = k)).card)^2

theorem energy_bound (n : ℕ) : n.divisors.card ^ 2 ≤ tauPlus n * energy n := by
  simpa only [one_mul, one_pow, 𝓈               , smul_eq_mul, mul_one,
    ← 𝕭                            , tauPlus, energy] using 𝕍                              (R := ℕ) (n.divisors.image (Nat.log 2))
    (fun _ => 1) (fun k => (n.divisors.filter (fun d => Nat.log 2 d = k)).card)

/-- Prime harmonic mass in an interval whose upper endpoint is at most four
times its lower endpoint. The lower endpoint can be larger than the scale y. -/
theorem short_prime_mass (S : Finset ℕ) {y v : ℝ} (hy : 1 < y) (hyv : y ≤ v)
    (hS : ∀ p ∈ S, p.Prime ∧ v ≤ (p:ℝ) ∧ (p:ℝ) ≤ 4*v) :
    ∑ p ∈ S, (1:ℝ)/p ≤ 4 * 𝒜        4 / 𝒜        y := by
  have hv : 0 < v := by linarith
  have hlog := 𝒻            hy
  have hsum : (∑ p ∈ S, (1:ℝ)/p) * (v * 𝒜        y) ≤ Chebyshev.theta (4*v) := by
    rw [𝔭             , Chebyshev.theta_eq_sum_primesLE]
    apply le_trans (b := ∑ p ∈ S, 𝒜        p)
    · apply 𝒦                
      intro p hp
      obtain ⟨_,hvp,_⟩ := hS p hp
      have hp0 : 0 < (p:ℝ) := hv.trans_le hvp
      calc
        _ = (v / p) * 𝒜        y := by ring
        _ ≤ 1 * 𝒜        y := mul_le_mul_of_nonneg_right ((div_le_one hp0).2 hvp) hlog.le
        _ ≤ _ := by simpa using 𝒳               (by linarith : 0 < y) (hyv.trans hvp)
    · apply 𝒪                                    
      · intro p hp
        exact 𝒯.mpr                ⟨𝔔            (hS p hp).2.2,(hS p hp).1⟩
      · intro p hp _
        exact 𝒰               (by exact_mod_cast (𝒯.mp                hp).2.one_le)
  have h := hsum.trans (Chebyshev.theta_le_log4_mul_x (by positivity))
  apply (le_div_iff₀ hlog).2
  apply (mul_le_mul_iff_left₀ hv).mp
  nlinarith only [h]

/-- Squarefree logarithmic mean estimate obtained by deleting one prime at a time. -/
theorem log_mean_le (X : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hs : ∀ n, ¬Squarefree n → f n = 0)
    (hdel : ∀ n, Squarefree n → ∀ p ∈ n.primeFactors, f n ≤ f (n/p)) :
    (∑ n ∈ 𝓇          1 X, f n * 𝒜        n) ≤
      𝒜        4 * X * ∑ m ∈ 𝓇          1 X, f m / m := by
  classical
  let I := 𝓇          1 X
  let S := I.sigma (fun n => n.primeFactors)
  let T := I.sigma (fun m => 𝒞            (X/m))
  let g (i : Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ := ⟨i.1/i.2, i.2⟩
  let F (i : Σ _ : ℕ, ℕ) := f i.1 * 𝒜        i.2
  have memS {n p : ℕ} (h : (⟨n,p⟩ : Σ _ : ℕ, ℕ) ∈ S) :
      (1 ≤ n ∧ n ≤ X) ∧ p ∈ n.primeFactors := by simpa [S,I] using h
  have hinj : 𝓿         g S := by
    rintro ⟨n,p⟩ hn ⟨m,q⟩ hm he
    obtain hpq : p = q := congrArg Sigma.snd he
    subst q
    have hd : n/p = m/p := congrArg Sigma.fst he
    have hn' := 𝓔                   (𝒶                           (memS hn).2)
    have hm' := 𝓔                   (𝒶                           (memS hm).2)
    have : n = m := by rw [← hn',hd,hm']
    subst m
    rfl
  have hsub : S.image g ⊆ T := by
    intro i hi
    obtain ⟨⟨n,p⟩,hn,rfl⟩ := 𝓊.mp                hi
    obtain ⟨⟨hn1,hnX⟩,hp⟩ := memS hn
    have hd := 𝒶                           hp
    have hpr := 𝒬                             hp
    have hm : 0 < n/p := 𝔷           (𝓖             hn1 hd) hpr.pos
    exact 𝓩.mpr                ⟨𝓀.mpr              ⟨hm,(Nat.div_le_self ..).trans hnX⟩,
      𝒯.mpr                ⟨(𝓰                     hm).2 (by change p * (n/p) ≤ X; rwa [𝓔                   hd]),hpr⟩⟩
  calc
    _ ≤ ∑ n ∈ I, ∑ p ∈ n.primeFactors, f (n/p) * 𝒜        p := by
      apply 𝒦                
      intro n _
      by_cases hn : Squarefree n
      · have he : 𝒜        n = ∑ p ∈ n.primeFactors, 𝒜        p := by
          conv_lhs => rw [← 𝒴                                   hn, 𝓪            ]
          exact 𝕿             (fun p hp => by exact_mod_cast (𝒬                             hp).ne_zero)
        rw [he, 𝒱             ]
        apply 𝒦                
        intro p hp
        apply mul_le_mul_of_nonneg_right (hdel n hn p hp)
        exact 𝒰               (by exact_mod_cast (𝒬                             hp).one_le)
      · rw [hs n hn, zero_mul]
        exact 𝒿                 fun p hp => mul_nonneg (hf _) (𝒰              
          (by exact_mod_cast (𝒬                             hp).one_le))
    _ = ∑ i ∈ S.image g, F i := by rw [𝓒                hinj]; exact 𝕆                 ..
    _ ≤ ∑ i ∈ T, F i := by
      apply 𝒪                                     hsub
      intro i hi _
      exact mul_nonneg (hf _) (𝒰               (by exact_mod_cast
        (𝒯.mp                (𝓩.mp                hi).2).2.one_le))
    _ = ∑ m ∈ I, f m * Chebyshev.theta (X/m : ℕ) := by
      simp only [T,F,𝔤               ,Chebyshev.theta_eq_sum_primesLE_log,𝒱             ]
    _ ≤ ∑ m ∈ I, 𝒜        4 * X * (f m / m) := by
      apply 𝒦                
      intro m hm
      have hm1 := (𝓀.mp              hm).1
      have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm1
      have hc : ((X/m : ℕ):ℝ) ≤ X / (m:ℝ) := 𝓑              
      calc
        _ ≤ f m * (𝒜        4 * ((X/m : ℕ):ℝ)) :=
          mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x (by positivity)) (hf _)
        _ ≤ f m * (𝒜        4 * (X/(m:ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by positivity)) (hf _)
        _ = _ := by ring
    _ = _ := (𝒱              ..).symm

noncomputable def squareWeight (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  if Squarefree n then ∏ p ∈ n.primeFactors, a p else 0

theorem squareWeight_harmonic (X : ℕ) (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p) :
    (∑ n ∈ 𝓇          1 X, squareWeight a n / n) ≤
      ∏ p ∈ 𝒞            X, (1 + a p / p) := by
  classical
  let S := (𝓇          1 X).filter Squarefree
  let w (s : Finset ℕ) := ∏ p ∈ s, a p / (p:ℝ)
  have hinj : 𝓿         𝔀                S := by
    intro m hm n hn h
    have hm' : Squarefree m := (𝒢.mp                 hm).2
    have hn' : Squarefree n := (𝒢.mp                 hn).2
    exact (𝒴                                   hm').symm.trans
      ((congrArg (fun s : Finset ℕ => ∏ p ∈ s, p) h).trans (𝒴                                   hn'))
  have hsub : S.image 𝔀                ⊆ (𝒞            X).powerset := by
    intro t ht
    obtain ⟨n,hn,rfl⟩ := 𝓊.mp                ht
    apply 𝒹.mpr                  
    intro p hp
    exact 𝒯.mpr                ⟨(𝔅                          hp).trans
      (𝓀.mp              (𝒢.mp                 hn).1).2, 𝒬                             hp⟩
  calc
    _ = ∑ n ∈ S, w n.primeFactors := by
      dsimp only [S]
      rw [𝓆                ]
      apply 𝒵                rfl
      intro n _
      by_cases hn : Squarefree n
      · simp only [w, squareWeight, if_pos hn, 𝓎                      ]
        rw [← 𝓪            , 𝒴                                   hn]
      · simp [squareWeight, hn]
    _ = ∑ t ∈ S.image 𝔀               , w t := (𝓒                hinj).symm
    _ ≤ ∑ t ∈ (𝒞            X).powerset, w t :=
      𝒪                                     hsub (fun _ _ _ =>
        𝓁                  (fun p _ => div_nonneg (ha p) (𝒲               _)))
    _ = _ := (𝓲                   _).symm

theorem weighted_log_sum (X : ℕ) (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ 1) :
    (∑ n ∈ 𝓇          1 X, squareWeight a n * 𝒜        n) ≤
      𝒜        4 * X * ∏ p ∈ 𝒞            X, (1 + a p / p) := by
  refine (log_mean_le X (squareWeight a) ?_ ?_ ?_).trans ?_
  · intro n
    unfold squareWeight
    split
    · exact 𝓁                  (fun p _ => ha p)
    · rfl
  · intro n hn
    simp [squareWeight, hn]
  · intro n hn p hp
    have hd := Nat.div_dvd_of_dvd (𝒶                           hp)
    simp only [squareWeight, if_pos hn, if_pos (hn.squarefree_of_dvd hd)]
    exact 𝕙                                       (𝔙                     hd hn.ne_zero)
      (fun i _ => ha i) (fun i _ _ => ha' i)

  · exact mul_le_mul_of_nonneg_left (squareWeight_harmonic X a ha) (by positivity)

/-- A uniform finite exponential-moment bound for divisibility by distinct
primes. Taking constant local weight z−1 gives the upper tail of the number
of small prime factors. -/
theorem prime_moment (X : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p) :
    (∑ i ∈ 𝒩            X, ∏ p ∈ P, (1 + if p ∣ i+1 then a p else 0)) ≤
      X * ∏ p ∈ P, (1 + a p / p) := by
  classical
  have hlocal (D : Finset ℕ) (hD : D ∈ P.powerset) (i : ℕ) :
      (∏ p ∈ D, (if p ∣ i+1 then a p else 0)) =
        if (∏ p ∈ D, p) ∣ i+1 then ∏ p ∈ D, a p else 0 := by
    by_cases h : ∀ p ∈ D, p ∣ i+1
    · have hsub : D ⊆ (i+1).primeFactors :=
        fun p hp => 𝓴.mpr                    ⟨hP p (𝒹.mp                   hD hp),h p hp,by omega⟩
      have hdiv := (𝓼                              _ _ (fun p : ℕ => p) hsub).trans
        (Nat.prod_primeFactors_dvd _)
      rw [if_pos hdiv]
      exact 𝓨                 rfl fun p hp => if_pos (h p hp)
    · push Not at h
      obtain ⟨p,hp,hnd⟩ := h
      have hnot : ¬(∏ p ∈ D, p) ∣ i+1 := fun hd =>
        hnd ((𝕥                      (fun k : ℕ => k) hp).trans hd)
      rw [if_neg hnot]
      exact 𝕜                   hp (if_neg hnd)
  simp_rw [𝓲                  ]
  rw [𝒽              , 𝒱             ]
  apply 𝒦                
  intro D hD
  simp_rw [hlocal D hD, ← 𝓆                ]
  rw [𝓈               , nsmul_eq_mul, 𝓸                 , 𝓎                      , ← 𝓪            ]
  calc
    _ ≤ ((X:ℝ) / (∏ p ∈ D, p : ℕ)) * ∏ p ∈ D, a p :=
      mul_le_mul_of_nonneg_right 𝓑               (𝓁                  fun p _ => ha p)
    _ = _ := by ring

end OMA.HT448

namespace OMA.HT448.Mertens

open scoped Classical
open Real Finset

theorem log_factorial_eq_sum (N : ℕ) :
    𝒜        (N.factorial : ℝ) =
      ∑ p ∈ 𝒞            N, ((N.factorial.factorization p : ℕ) : ℝ) * 𝒜        p := by
  rw [𝖁                                ]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [𝔇                        , 𝓴                   ] at hp
    rw [𝒯               ]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

theorem div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := 𝔐                    (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

theorem real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

theorem log_factorial_le (N : ℕ) : 𝒜        (N.factorial : ℝ) ≤ N * 𝒜        N := by
  rcases 𝓧                  N with rfl | hN
  · simp
  rw [← 𝓢           ]
  apply 𝒳               (by exact_mod_cast 𝔫                 N)
  exact_mod_cast Nat.factorial_le_pow N

theorem log_factorial_ge (N : ℕ) : N * 𝒜        N - N ≤ 𝒜        (N.factorial : ℝ) := by
  rcases 𝓧                  N with rfl | hN
  · simp
  have h := 𝕹                             (N : ℝ) (𝒲               N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast 𝔫                 N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := 𝒳               (by positivity) h
  rw [𝔳           , 𝓺            hNp.ne' hf.ne', 𝓢           ] at h2
  linarith


theorem summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => 𝒜        n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (𝔃.mpr                          (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases 𝔓            n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (𝒰               (by linarith))
      nlinarith
  · rcases 𝔓            n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : 𝒜        n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        𝔘                    hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← 𝕸             hn]; norm_num; ring
      have hpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := 𝓱                    hn _
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc 𝒜        n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ 𝒜        n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (𝒰               (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring

/-- Mertens' first theorem, upper half, over the naturals. -/
theorem sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ 𝒞            N, 𝒜        p / p ≤ 𝒜        N + 𝒜        4 := by
  rcases 𝓧                  N with rfl | hN
  · simp only [Nat.primesLE_zero, 𝕐               , Nat.cast_zero, 𝕾            , zero_add]
    exact 𝒰               (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ 𝒞            N, 𝒜        p * ((N : ℝ) / p - 1) ≤ 𝒜        (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply 𝒦                
    intro p hp
    have hpp := (𝒯.mp                hp).2
    have hl : 0 ≤ 𝒜        p := 𝒰               (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ 𝒞            N, 𝒜        p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ 𝒞            N, 𝒜        p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, 𝒱             , ← 𝔈                     ]
    apply 𝒵                rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (𝒲               N : (0 : ℝ) ≤ N)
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
  rcases 𝔓            n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (𝒰               (by linarith))
    nlinarith

/-- Mertens' first theorem, lower half, over the naturals. -/
theorem sum_log_div_ge_nat (N : ℕ) :
    𝒜        N - 1 - primePowerConst ≤ ∑ p ∈ 𝒞            N, 𝒜        p / p := by
  rcases 𝓧                  N with rfl | hN
  · have := sum_log_div_mul_sub_one_le ∅
    simp at this ⊢
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : 𝒜        (N.factorial : ℝ) ≤
      ∑ p ∈ 𝒞            N, 𝒜        p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply 𝒦                
    intro p hp
    have hpp := (𝒯.mp                hp).2
    have hl : 0 ≤ 𝒜        p := 𝒰               (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := 𝓑              
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpp.one_lt.le]; simp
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
    rw [← 𝒷                     , 𝒱             ]
    apply 𝒵                rfl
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
  have h4 : 0 ≤ 𝒜        4 := 𝒰               (by norm_num)
  rw [abs_le]; unfold mertens1Const; constructor <;> linarith

theorem sum_succ_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ 𝒞            (N + 1), f p =
      (∑ p ∈ 𝒞            N, f p) + if (N + 1).Prime then f (N + 1) else 0 := by
  rw [Nat.primesLE_succ]
  split_ifs with h
  · rw [𝕏                , add_comm]
    intro hm
    have := (𝒯.mp                hm).1
    omega
  · simp

theorem recip_step (N : ℕ) :
    (∑ p ∈ 𝒞            (N + 1), (1 : ℝ) / p) - ∑ p ∈ 𝒞            N, (1 : ℝ) / p =
      ((∑ p ∈ 𝒞            (N + 1), 𝒜        p / p) - ∑ p ∈ 𝒞            N, 𝒜        p / p) /
        𝒜        ((N + 1 : ℕ) : ℝ) := by
  rw [sum_succ_eq, sum_succ_eq]
  split_ifs with h
  · have hl : 0 < 𝒜        ((N + 1 : ℕ) : ℝ) :=
      𝒻            (by exact_mod_cast h.one_lt)
    field_simp
    ring
  · simp


/-- Elementary comparison of `log b - log a` with `(b - a) / b`, for `0 < a ≤ b ≤ a + 1`. -/
theorem abs_log_sub_log_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ a + 1) :
    |(b - a) / b - (𝒜        b - 𝒜        a)| ≤ 1 / a - 1 / b := by
  have hb : 0 < b := by linarith
  have hq : 0 < b / a := div_pos hb ha
  have hlog : 𝒜        b - 𝒜        a = 𝒜        (b / a) := (𝓺            hb.ne' ha.ne').symm
  have hup := 𝓥                          hq
  have hlo := 𝕺                              hq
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
  have ha : 0 < a := 𝒻            (by linarith)
  have hab : a ≤ b := 𝒳               (by linarith) (by push_cast; linarith)
  have hb : 0 < b := by linarith
  have hb1 : b ≤ a + 1 := by
    have h1 : b - a = 𝒜        (((N + 1 : ℕ) : ℝ) / N) :=
      (𝓺            (by positivity) (by positivity)).symm
    have h2 := 𝓥                          (x := ((N + 1 : ℕ) : ℝ) / N) (by positivity)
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
  have h4 : 0 ≤ 𝒜        4 := 𝒰               (by norm_num)
  unfold mertens1Const; linarith

/-- **Mertens' second theorem** over the naturals: for `N ≥ 2`,
`|∑_{p ≤ N} 1 / p - log log N| ≤ mertens2NatConst`. -/
theorem abs_sum_inv_sub_log_log_le_nat (N : ℕ) (hN : 2 ≤ N) :
    |∑ p ∈ 𝒞            N, (1 : ℝ) / p - 𝒜        (𝒜        N)| ≤ mertens2NatConst := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hl2 : 0 < 𝒜        2 := 𝒻            (by norm_num)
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


end OMA.HT448.Mertens

namespace OMA.HT448

/-- Euler-product saving from downweighting primes up to Y. The exponential
form keeps both prime cutoffs visible. -/
theorem cutoff_product {X Y : ℕ} (hY : 2 ≤ Y) (hYX : Y ≤ X) {q : ℝ}
    (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    (∏ p ∈ 𝒞            X, (1 + (if p ≤ Y then q else 1) / p)) ≤
      𝒥        (𝒜        (𝒜        X) - (1-q) * 𝒜        (𝒜        Y) +
        (2-q)*Mertens.mertens2NatConst) := by
  apply (𝓐                            _ (fun p : ℕ =>
    div_nonneg (show 0 ≤ (if p ≤ Y then q else 1) by split <;> positivity) (𝒲               _))).trans
  apply 𝒸.mpr              
  have heq : (𝒞            X).filter (fun p => p ≤ Y) = 𝒞            Y := by
    ext p
    simp only [𝒢                , 𝒯               ]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hYX, h.2⟩,h.1⟩⟩
  have hsplit : (∑ p ∈ 𝒞            X, (if p ≤ Y then q else 1) / p) =
      (∑ p ∈ 𝒞            X, (1:ℝ)/p) - (1-q) * ∑ p ∈ 𝒞            Y, (1:ℝ)/p := by
    rw [← heq, 𝒱             , 𝓆                , ← 𝔈                     ]
    apply 𝒵                rfl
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
    (∑ n ∈ 𝓇          1 X, squareWeight a n) ≤
      𝓣         X + (2 / 𝒜        X) * (𝒜        4 * X *
        ∏ p ∈ 𝒞            X, (1 + a p / p)) := by
  classical
  let I := 𝓇          1 X
  let M := ⌊𝓣         X⌋₊
  have hlog : 0 < 𝒜        X := 𝒻            (by exact_mod_cast (show 1 < X by omega))
  have hsmall : (∑ n ∈ I, (if n ≤ M then (1:ℝ) else 0)) ≤ 𝓣         X := by
    rw [← 𝓆                , 𝓈               , nsmul_eq_mul, mul_one]
    apply le_trans (b := (M:ℝ)) _ (𝔖            (𝔪                _))
    exact_mod_cast (show (I.filter (fun n => n ≤ M)).card ≤ M by
      have hsub : I.filter (fun n => n ≤ M) ⊆ 𝓇          1 M :=
        fun n hn => 𝓀.mpr              ⟨(𝓀.mp              (𝒢.mp                 hn).1).1,
          (𝒢.mp                 hn).2⟩
      simpa using 𝓌                   hsub)
  have hmajor (n : ℕ) (hn : n ∈ I) : squareWeight a n ≤
      (if n ≤ M then (1:ℝ) else 0) + (2 / 𝒜        X) * (squareWeight a n * 𝒜        n) := by
    have hn1 := (𝓀.mp              hn).1
    have hwn : 0 ≤ squareWeight a n := by
      unfold squareWeight
      split
      · exact 𝓁                  (fun p _ => ha p)
      · rfl
    by_cases h : n ≤ M
    · rw [if_pos h]
      have hw1 : squareWeight a n ≤ 1 := by
        unfold squareWeight
        split
        · exact 𝕛                  (fun p _ => ha p) (fun p _ => ha' p)
        · norm_num
      have hl := 𝒰               (by exact_mod_cast hn1 : (1:ℝ) ≤ n)
      exact hw1.trans (le_add_of_nonneg_right (by positivity))
    · rw [if_neg h, zero_add]
      have hn' : 𝓣         X < n := (Nat.floor_lt' (by omega)).mp (lt_of_not_ge h)
      have hl := 𝒳               (𝔱.mpr             (by positivity)) hn'.le
      rw [𝔲             (𝒲               _)] at hl
      have hc : 1 ≤ 2/𝒜        X * 𝒜        n := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog]
        linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) hwn]
  have h := 𝒦                 hmajor
  rw [𝒷                     , ← 𝒱             ] at h
  exact h.trans (add_le_add hsmall
    (mul_le_mul_of_nonneg_left (weighted_log_sum X a ha ha') (by positivity)))

/-- The Rankin tilt used for large divisor supports costs only an absolute
constant in the Euler product, uniformly for h log Y at most two. -/
theorem rankin_product {Y : ℕ} (hY : 2 ≤ Y) {h : ℝ} (hh : 0 ≤ h)
    (ht : h * 𝒜        Y ≤ 2) :
    (∏ p ∈ 𝒞            Y, (1 + (p:ℝ)^h / p)) ≤
      𝒥        (Mertens.mertens2NatConst + 6 * 𝒥        2) * 𝒜        Y := by
  have hy : (2:ℝ) ≤ Y := by exact_mod_cast hY
  have hlog : 0 < 𝒜        Y := 𝒻            (by linarith)
  apply (𝓐                            _ (fun p : ℕ =>
    div_nonneg (𝓽                (𝒲               _) _) (𝒲               _))).trans
  rw [← 𝓯            hlog, ← 𝓅           ]
  apply 𝒸.mpr              
  have hl (p : ℕ) (hp : p ∈ 𝒞            Y) :
      (p:ℝ)^h / p ≤ 1/p + 𝒥        2 * h * (𝒜        p / p) := by
    obtain ⟨hpY,hpr⟩ := 𝒯.mp                hp
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
    have hz : 0 ≤ 𝒜        p * h :=
      mul_nonneg (𝒰               (by exact_mod_cast hpr.one_le)) hh
    have hz2 : 𝒜        p * h ≤ 2 := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (𝒳               hp0 (by exact_mod_cast hpY)) hh).trans ht
    let z := 𝒜        p * h
    have he : 𝒥        z ≤ 1 + 𝒥        2 * z := by
      have h1 := mul_le_mul_of_nonneg_left (𝔟                   (-z)) (𝒾               z)
      rw [← 𝓅           , add_neg_cancel, 𝖅            ] at h1
      nlinarith [mul_le_mul_of_nonneg_right (𝒸.mpr               hz2) hz]
    rw [𝓓                    hp0]
    calc
      _ ≤ (1 + 𝒥        2 * z) / p := div_le_div_of_nonneg_right he hp0.le
      _ = _ := by dsimp [z]; ring
  have hs := 𝒦                 hl
  rw [𝒷                     , ← 𝒱             ] at hs
  have hM := (abs_le.mp (Mertens.abs_sum_inv_sub_log_log_le_nat Y hY)).2
  have h4 : 𝒜        4 ≤ 2 * 𝒜        Y := by
    have hl2 := 𝒳               (by norm_num : (0:ℝ)<2) hy
    rw [show (4:ℝ) = 2^2 by norm_num, 𝓢           ]
    norm_num at *
    linarith
  have hweighted : 𝒥        2 * h * (∑ p ∈ 𝒞            Y, 𝒜        p / p) ≤ 6 * 𝒥        2 := by
    have hp := (Mertens.sum_log_div_le_nat Y).trans (show 𝒜        Y + 𝒜        4 ≤ 3 * 𝒜        Y by linarith)
    have h3 : h * (∑ p ∈ 𝒞            Y, 𝒜        p / p) ≤ 6 := by
      nlinarith [mul_le_mul_of_nonneg_left hp hh]
    nlinarith [mul_le_mul_of_nonneg_left h3 (𝒾               2)]
  linarith

/-- The number of distinct prime divisors of n at most Y. -/
def omegaLE (Y n : ℕ) : ℕ := ((𝒞            Y).filter (fun p => p ∣ n)).card

/-- Uniform finite tail estimate for the exceptional set, in exponential
form. Its exponent is strictly negative when z = b = 5/4. -/
theorem exceptional_count (X Y : ℕ) (hY : 2 ≤ Y) {z : ℝ} (hz : 1 < z) (b : ℝ) :
    (((𝒩            X).filter (fun i =>
      b * 𝒜        (𝒜        Y) < omegaLE Y (i+1))).card : ℝ) ≤
      X * 𝒥        ((z-1) * Mertens.mertens2NatConst +
        (z-1-b*𝒜        z) * 𝒜        (𝒜        Y)) := by
  classical
  let P := 𝒞            Y
  let I := (𝒩            X).filter (fun i => b * 𝒜        (𝒜        Y) < omegaLE Y (i+1))
  let u := b * 𝒜        (𝒜        Y) * 𝒜        z
  have hz0 : 0 < z := by linarith
  have hzlog := 𝒻            hz
  have hmoment := prime_moment X P (fun _ hp => (𝒯.mp                hp).2)
    (fun _ => z-1) (fun _ => by linarith)
  have he (i : ℕ) : (∏ p ∈ P, (1 + if p ∣ i+1 then z-1 else 0)) =
      z^(omegaLE Y (i+1)) := by
    unfold omegaLE
    rw [← 𝓷                ]
    rw [𝔛                 ]
    apply 𝓨                 rfl
    intro p _
    split <;> ring
  simp_rw [he] at hmoment
  have hmark : (I.card:ℝ) * 𝒥        u ≤ ∑ i ∈ 𝒩            X, z^(omegaLE Y (i+1)) := by
    calc
      _ = ∑ _i ∈ I, 𝒥        u := by simp
      _ ≤ ∑ i ∈ I, z^(omegaLE Y (i+1)) := by
        apply 𝒦                
        intro i hi
        rw [← 𝔥                , 𝓓                    hz0]
        apply 𝒸.mpr              
        dsimp [u]
        simpa [mul_comm (𝒜        z)] using
          (mul_le_mul_of_nonneg_right (𝒢.mp                 hi).2.le hzlog.le)
      _ ≤ _ := 𝒪                                     (𝔑                    ..)
        (fun i _ _ => pow_nonneg hz0.le _)
  have hp := 𝓐                            P (f := fun p => (z-1)/p)
    (fun p => div_nonneg (by linarith) (𝒲               _))
  have hsum : (∑ p ∈ P, (z-1)/(p:ℝ)) ≤ (z-1)*(Mertens.mertens2NatConst + 𝒜        (𝒜        Y)) := by
    have hm := (abs_le.mp (Mertens.abs_sum_inv_sub_log_log_le_nat Y hY)).2
    calc
      _ = (z-1)*∑ p ∈ P, (1:ℝ)/p := by rw [𝒱             ]; apply 𝒵                rfl; intros; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp [P]; linarith) (by linarith)
  have hall := (hmark.trans hmoment).trans
    (mul_le_mul_of_nonneg_left (hp.trans (𝒸.mpr               hsum)) (𝒲               X))
  change (I.card:ℝ) ≤ _
  apply (mul_le_mul_iff_left₀ (𝓮            u)).mp
  calc
    _ ≤ (X:ℝ) * 𝒥        ((z-1)*(Mertens.mertens2NatConst + 𝒜        (𝒜        Y))) := hall
    _ = ((X:ℝ) * 𝒥        ((z-1)*Mertens.mertens2NatConst +
        (z-1-b*𝒜        z)*𝒜        (𝒜        Y))) * 𝒥        u := by
      rw [mul_assoc (X:ℝ) _ (𝒥        u), ← 𝓅           ]
      congr 2
      dsimp [u]
      ring

/-- Choose a support D and then the primes of D placed on the first side of
an ordered coprime pair. The number of orientations cancels the pair weight. -/
theorem sum_orientations (P : Finset ℕ) (w : ℕ → ℝ) :
    (∑ D ∈ P.powerset, ∑ _A ∈ D.powerset, (1/2 : ℝ)^D.card * ∏ p ∈ D, w p) =
      ∏ p ∈ P, (1+w p) := by
  rw [𝓲                  ]
  apply 𝒵                rfl
  intro D _
  rw [𝓈               , nsmul_eq_mul, 𝕩                   , 𝔴           , 𝓳             ,
    ← mul_assoc, ← mul_pow]
  norm_num

theorem decay_exponents :
    0 < (5/4 : ℝ) * 𝒜        (5/4) - 1/4 ∧
    1/12 < (1/2 : ℝ) + (5/4) * 𝒜        (3/4) := by
  constructor
  · have h := 𝔄                          (by norm_num : 0 < (5/4 : ℝ)⁻¹) (by norm_num)
    rw [𝓹           ] at h
    norm_num at h
    linarith
  · have h := 𝔄                          (by norm_num : 0 < (3/4 : ℝ)⁻¹) (by norm_num)
    rw [𝓹           ] at h
    norm_num at h
    linarith

end OMA.HT448

namespace OMA.HT448

private noncomputable def localMass (p k : ℕ) : ℝ :=
  if k = 1 then 0 else ((k : ℝ) + 1) / (p : ℝ)^k

private theorem localMass_nonneg (p k : ℕ) : 0 ≤ localMass p k := by
  unfold localMass
  split <;> positivity

private theorem localMass_sum (p D : ℕ) (hp : 2 ≤ p) :
    ∑ k ∈ 𝒩            (D+2), localMass p k ≤ 1 + 8 / (p:ℝ)^2 := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hpos : (0:ℝ) < p := by linarith
  let F (k : ℕ) := (2*(k:ℝ)+4)/(p:ℝ)^k
  have step (k : ℕ) (hk : 2 ≤ k) : localMass p k + F (k+1) ≤ F k := by
    simp only [localMass, if_neg (show k ≠ 1 by omega), F, 𝔶           , 𝔵           , pow_succ]
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ (k:ℝ)+3 by positivity) (sub_nonneg.mpr h)]
  have aux (d : ℕ) : (∑ k ∈ 𝒩            (d+2), localMass p k) + F (d+2) ≤ 1 + F 2 := by
    induction d with
    | zero => simp [𝔍                    , localMass]
    | succ d ih =>
      rw [show d+1+2 = (d+2)+1 by omega, 𝔍                    , add_assoc]
      exact (add_le_add_right (step _ (by omega)) _).trans ih
  have hF : 0 ≤ F (D+2) := by dsimp [F]; positivity
  have := aux D
  norm_num [F] at this hF ⊢
  linarith

noncomputable def powerfulCut (D : ℕ) : Finset ℕ := by
  classical
  exact (𝓇          1 D).filter Powerful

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
    𝒯.mpr                ⟨(𝔅                          hp).trans (info hn).2.1,
      𝒬                             hp⟩
  have outside {n p : ℕ} (h : p ∉ n.primeFactors) : n.factorization p = 0 := by
    exact Finsupp.notMem_support_iff.mp (by simpa only [𝔇                        ] using h)
  have valid {n : ℕ} (hn : n ∈ S) : code n ∈ P.pi (fun _ => 𝒩            (D+2)) := by
    apply 𝕠.mpr            
    intro p hp
    apply 𝓉.mpr               
    change n.factorization p < D+2
    rw [n.factorization_def (𝒯.mp                hp).2]
    exact lt_of_le_of_lt (Nat.padicValNat_le_self n) (by have := (info hn).2.1; omega)
  have inject : 𝓿         code S := by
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
    rw [𝕝                  P (fun p => localMass p (n.factorization p))]
    rw [← 𝕗                  (f := fun p => localMass p (n.factorization p)) (support hn) (fun p _ h => by simp [outside h, localMass])]
    calc
      _ = ∏ p ∈ n.primeFactors, (((n.factorization p:ℕ):ℝ)+1)/(p:ℝ)^(n.factorization p) := by
        apply 𝓨                 rfl
        intro p hp
        have hpr := 𝒬                             hp
        have h2 := (hpr.pow_dvd_iff_le_factorization hn0).mp
          ((info hn).2.2 p hpr (𝒶                           hp))
        simp [localMass, show n.factorization p ≠ 1 by omega]
      _ = _ := by
        rw [𝓎                      , 𝔬                 hn0, 𝓪            ]
        simp only [𝔶           , 𝔵           ]
        congr 1
        exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn0).symm
  calc
    _ = ∑ f ∈ S.image code, W f := by
      rw [𝓒                inject]
      exact 𝒵                rfl (fun n hn => (mass hn).symm)
    _ ≤ ∑ f ∈ P.pi (fun _ => 𝒩            (D+2)), W f :=
      𝒪                                     (𝕤.mpr                       (fun _ => valid))
        (fun _ _ _ => 𝓁                  (fun _ _ => localMass_nonneg ..))
    _ = ∏ p ∈ P, ∑ k ∈ 𝒩            (D+2), localMass p k := (𝕖               ..).symm
    _ ≤ ∏ p ∈ P, (1 + 8 / (p:ℝ)^2) := 𝕚                  
      (fun _ _ => 𝒿                 (fun _ _ => localMass_nonneg ..))
      (fun p hp => localMass_sum p D (𝒯.mp                hp).2.two_le)
    _ ≤ 𝒥        (∑ p ∈ P, 8 / (p:ℝ)^2) :=
      𝓐                            _ (fun p => by positivity)
    _ ≤ _ := by
      apply 𝒸.mpr              
      simp_rw [div_eq_mul_inv, ← 𝒱             ]
      gcongr
      apply Summable.sum_le_tsum _ (fun _ _ => by positivity)
      simpa only [𝕴            ] using
        (𝔃.mpr                          (by norm_num : 1 < (2:ℝ)))
end OMA.HT448
namespace OMA.HT448
open Erdos448 Filter Set
open scoped Topology

noncomputable def initialSegment (A : Set ℕ) (X : ℕ) : Finset ℕ := by
  classical
  exact (𝓇          1 X).filter (· ∈ A)

private theorem initialSegment_card_le (A : Set ℕ) (X : ℕ) :
    (initialSegment A X).card ≤ X := by
  classical
  simpa [initialSegment] using
    (𝕫                     (𝓇          1 X) (fun n => n ∈ A))

/-- Extend a bound on positive squarefree inputs to all positive inputs at the same
finite cutoff, summing over the powerful factor before taking any limits. -/
theorem finite_transfer {C t : ℝ} (hC : 0 ≤ C) (ht : 0 < t) (ht' : t ≤ 1/2)
    (hs : ∀ (u : ℝ), 0 < u → u ≤ 1/2 → ∀ X : ℕ,
      ((initialSegment (squareBad u) X).card:ℝ) ≤ X * (C * (u * 𝒜        (2/u)))) (X : ℕ) :
    ((initialSegment (bad t) X).card:ℝ) ≤ X *
      ((𝒥        (8 * ∑' k : ℕ, ((k:ℝ)^2)⁻¹) * max C 4) * (t * 𝒜        (2/t))) := by
  classical
  let M := max C 4
  let L := 𝒜        (2/t)
  have hL : 1/2 ≤ L := by
    have := 𝒳               (by norm_num : (0:ℝ) < 2)
      (show 2 ≤ 2/t by rw [le_div_iff₀ ht]; linarith)
    dsimp [L]
    linarith [𝓶                 ]
  have hL0 : 0 ≤ L := by linarith
  have hM : 4 ≤ M := le_max_right ..
  have hM0 : 0 ≤ M := by linarith
  let F (d : ℕ) := initialSegment (squareBad (t * d.divisors.card)) (X/d)
  have sub : initialSegment (bad t) X ⊆
      (powerfulCut X).biUnion (fun d => (F d).image (d * ·)) := by
    intro n hn
    obtain ⟨⟨hn1, hnX⟩, hbad⟩ := (show (1 ≤ n ∧ n ≤ X) ∧ n ∈ bad t by
      simpa [initialSegment] using hn)
    obtain ⟨d,m,hd,hp,rfl,hm⟩ := bad_subset t hbad
    have hm1 : m ≠ 0 := by rintro rfl; simp at hn1
    apply 𝓵.mpr                 
    refine ⟨d, ?_, 𝓊.mpr                ⟨m, ?_, rfl⟩⟩
    · have hdX := (𝔏                       d (𝓂                  hm1)).trans hnX
      exact 𝒢.mpr                 ⟨𝓀.mpr              ⟨hd,hdX⟩,hp⟩
    · have hmX : m ≤ X/d := (𝓰                     hd).mpr (by simpa [𝓏           ] using hnX)
      exact 𝒢.mpr                 ⟨𝓀.mpr              ⟨𝓂                  hm1,hmX⟩,hm⟩
  have count := (𝓌                   sub).trans
    ((𝓬                     ).trans (𝒦                 (fun _ _ => 𝔒                   )))
  have per (d : ℕ) (hd : d ∈ powerfulCut X) : ((F d).card:ℝ) ≤
      ((X:ℝ) * (M * (t * L))) * ((d.divisors.card:ℝ)/d) := by
    have hd0 := (𝓀.mp              (𝒢.mp                 hd).1).1
    let T : ℝ := d.divisors.card
    have hT : 1 ≤ T := by
      dsimp [T]
      exact_mod_cast (show 1 ≤ d.divisors.card from 𝓭.mpr               ⟨1, 𝓛.mpr                    (by omega : d ≠ 0)⟩)
    have hT0 : 0 ≤ T := by linarith
    have htu : 0 < t*T := by positivity
    have scale : ((F d).card:ℝ) ≤ ((X/d:ℕ):ℝ) * (M * ((t*T)*L)) := by
      by_cases h : t*T ≤ 1/2
      · apply (hs _ htu h _).trans
        apply mul_le_mul_of_nonneg_left _ (𝒲               _)
        have hlog : 𝒜        (2/(t*T)) ≤ L :=
          𝒳               (by positivity) (div_le_div_of_nonneg_left (by norm_num) ht (by nlinarith))
        calc
          _ ≤ C * ((t*T)*L) := by gcongr
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)
      · apply le_trans (b := ((X/d:ℕ):ℝ)) (by exact_mod_cast initialSegment_card_le _ _)
        have hML : 2 ≤ M * L := by nlinarith [mul_nonneg (sub_nonneg.mpr hM) hL0]
        have h1 : 1 ≤ M * ((t*T)*L) := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hML) htu.le]
        simpa using mul_le_mul_of_nonneg_left h1 (𝒲               (X/d))
    apply scale.trans
    calc
      _ ≤ (X/d:ℝ) * (M * ((t*T)*L)) :=
        mul_le_mul_of_nonneg_right 𝓑               (by positivity)
      _ = _ := by dsimp [T]; ring
  calc
    _ ≤ ∑ d ∈ powerfulCut X, ((F d).card:ℝ) := by exact_mod_cast count
    _ ≤ _ := 𝒦                 per
    _ = ((X:ℝ) * (M * (t * L))) * ∑ d ∈ powerfulCut X, ((d.divisors.card:ℝ)/d) := by
      rw [𝒱             ]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (powerful_mass X) (by positivity)).trans_eq (by ring)

theorem of_squarefree_finite (square : ∃ C ≥ (0:ℝ), ∀ t : ℝ, 0 < t → t ≤ 1/2 →
    ∀ X : ℕ, ((initialSegment (squareBad t) X).card:ℝ) ≤ X * (C * (t * 𝒜        (2/t)))) :
    type_of% @Erdos448.erdos_448.variants.hall_tenenbaum_upper_bound := by
  classical
  obtain ⟨C,hC,hs⟩ := square
  let K := 𝒥        (8 * ∑' k : ℕ, ((k:ℝ)^2)⁻¹) * max C 4
  apply Asymptotics.IsBigO.of_bound K
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with t ht ht'
  change 0 < t at ht
  change t < 1/2 at ht'
  have hlog : 0 ≤ 𝒜        (2/t) := 𝒰               (by rw [le_div_iff₀ ht]; linarith)
  change ‖(bad t).upperDensity‖ ≤ K * ‖t * 𝒜        (2/t)‖
  rw [𝓚               , abs_of_nonneg (density_nonneg _), 𝓚               , abs_of_nonneg (by positivity)]
  apply 𝔊                     
  · exact isCoboundedUnder_le_of_le atTop (x := (0:ℝ)) (fun _ => by unfold Set.partialDensity; positivity)
  filter_upwards [eventually_ge_atTop 1] with N hN
  have e : ((bad t ∩ 𝔹       ) ∩ Set.Iio N) = (initialSegment (bad t) (N-1) : Set ℕ) := by
    ext n
    have hz : 0 ∉ bad t := by simp [bad, tauPlus]
    simp only [Set.inter_univ, Set.mem_inter_iff, Set.mem_Iio, 𝔮             ,
      initialSegment, 𝒢                , 𝓀             ]
    constructor
    · intro ⟨hn,hlt⟩
      exact ⟨⟨by by_contra! h; exact hz (by simpa [show n = 0 by omega] using hn), by omega⟩,hn⟩
    · intro ⟨⟨_,h⟩,hn⟩
      exact ⟨hn,by omega⟩
  simp only [Set.partialDensity, e, Set.ncard_coe_finset, Set.univ_inter, Set.ncard_Iio_nat]
  apply (div_le_iff₀ (by exact_mod_cast (show 0 < N by omega))).mpr
  apply (finite_transfer hC ht ht'.le hs (N-1)).trans
  rw [mul_comm (K * _)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N 1)
    (by positivity)
end OMA.HT448
namespace OMA.HT448

def collisionPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (n.divisors ×ˢ n.divisors).filter fun z => Nat.log 2 z.1 = Nat.log 2 z.2

def reducedPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (n.divisors ×ˢ n.divisors).filter fun z =>
    z.1.Coprime z.2 ∧ z.1*z.2 ∣ n ∧ z.1 < 2*z.2 ∧ z.2 < 2*z.1

theorem energy_eq_collisionPairs (n : ℕ) : energy n = (collisionPairs n).card := by
  classical
  let B (k : ℕ) := n.divisors.filter (fun d => Nat.log 2 d = k)
  have hf {z : ℕ × ℕ} (hz : z ∈ collisionPairs n) :
      Nat.log 2 z.1 ∈ n.divisors.image (Nat.log 2) :=
    𝕢                       _ (𝓃.mp                  (𝒢.mp                 hz).1).1
  rw [𝕮                                 (f := fun z : ℕ × ℕ => Nat.log 2 z.1) (fun _ => hf)]
  apply 𝒵                rfl
  intro k _
  have e : (collisionPairs n).filter (fun z => Nat.log 2 z.1 = k) = B k ×ˢ B k := by
    ext z
    simp only [collisionPairs, B, 𝒢                , 𝓃                 ]
    grind
  rw [e, 𝕨                  , sq]

private theorem lt_twice_of_log_eq {x y : ℕ} (hy : y ≠ 0) (e : Nat.log 2 x = Nat.log 2 y) :
    x < 2*y := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
  rw [e, pow_succ] at h
  linarith [Nat.pow_log_le_self 2 hy]

theorem energy_le_lifts (n : ℕ) :
    energy n ≤ ∑ z ∈ reducedPairs n, (n/(z.1*z.2)).divisors.card := by
  classical
  let lifts (z : ℕ × ℕ) := (n/(z.1*z.2)).divisors.image (fun g => (z.1*g,z.2*g))
  have sub : collisionPairs n ⊆ (reducedPairs n).biUnion lifts := by
    rintro ⟨x,y⟩ hz
    obtain ⟨hxy,e⟩ := 𝒢.mp                 hz
    obtain ⟨hx,hy⟩ := 𝓃.mp                  hxy
    have hx' := (𝓋.mp                hx).1
    have hy' := (𝓋.mp                hy).1
    have hn := (𝓋.mp                hx).2
    have hx0 := (𝓘                       hx).ne'
    have hy0 := (𝓘                       hy).ne'
    let g := x.gcd y
    let a := x/g
    let b := y/g
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (𝓂                  hx0)
    have hgx : g ∣ x := Nat.gcd_dvd_left .. 
    have hgy : g ∣ y := Nat.gcd_dvd_right ..
    have hgn := hgx.trans hx'
    have hax : a*g = x := 𝔨                  hgx
    have hby : b*g = y := 𝔨                  hgy
    have hc : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
    have ha : a ∣ n/g := (𝓙                       hgn).mpr (by simpa [𝓏           , hax, 𝓏            g a] using hx')
    have hb : b ∣ n/g := (𝓙                       hgn).mpr (by simpa [𝓏           , hby, 𝓏            g b] using hy')
    have hd : g*(a*b) ∣ n := (𝓙                       hgn).mp (hc.mul_dvd_of_dvd_of_dvd ha hb)
    have hab : a*b ∣ n := (dvd_mul_left ..).trans hd
    have hgne : n/(a*b) ≠ 0 := (𝔷           (𝓖             (𝓂                  hn) hab)
      (𝔚                     hab (𝓂                  hn))).ne'
    have hclose (x y a b : ℕ) (hy0 : y ≠ 0) (e : Nat.log 2 x = Nat.log 2 y)
        (hax : a*g = x) (hby : b*g = y) : a < 2*b := by
      apply (Nat.mul_lt_mul_right hg).mp
      simpa [hax, Nat.mul_assoc, hby] using lt_twice_of_log_eq hy0 e
    refine 𝓵.mpr                  ⟨(a,b), 𝒢.mpr                 ⟨𝓃.mpr                 
      ⟨𝓋.mpr                ⟨(dvd_mul_right ..).trans hab,hn⟩,
       𝓋.mpr                ⟨(dvd_mul_left ..).trans hab,hn⟩⟩,
      hc,hab,hclose _ _ _ _ hy0 e hax hby,hclose _ _ _ _ hx0 e.symm hby hax⟩, ?_⟩
    apply 𝓊.mpr               
    exact ⟨g,𝓋.mpr                ⟨(𝓙                       hab).mpr (by simpa [𝓏           ] using hd),hgne⟩,
      Prod.ext hax hby⟩
  rw [energy_eq_collisionPairs]
  exact (𝓌                   sub).trans (𝓬.trans                     
    (𝒦                 (fun _ _ => 𝔒                   )))

noncomputable def reducedSum (n : ℕ) : ℝ :=
  ∑ z ∈ reducedPairs n, 1 / ((z.1*z.2).divisors.card : ℝ)

theorem energy_div_le_reducedSum {n : ℕ} (hn : Squarefree n) :
    (energy n:ℝ)/n.divisors.card ≤ reducedSum n := by
  have hpos (v : ℕ) (hv : v ≠ 0) : 0 < (v.divisors.card:ℝ) := by
    exact_mod_cast 𝓭.mpr               ⟨1,𝓛.mpr                    hv⟩
  apply (div_le_iff₀ (hpos n hn.ne_zero)).mpr
  rw [reducedSum, 𝔭             ]
  apply le_trans (b := ∑ z ∈ reducedPairs n, ((n/(z.1*z.2)).divisors.card:ℝ)) (by exact_mod_cast energy_le_lifts n)
  apply 𝒦                
  intro z hz
  let s := z.1*z.2
  have hd : s ∣ n := (𝒢.mp                 hz).2.2.1
  have hsn : s*(n/s) = n := 𝓔                   hd
  have hc : s.Coprime (n/s) := 𝓜                             (by rwa [hsn])
  have hτ : (n.divisors.card:ℝ) = s.divisors.card * ((n/s).divisors.card:ℝ) := by
    exact_mod_cast (congrArg (fun v : ℕ => v.divisors.card) hsn.symm).trans hc.card_divisors_mul
  change ((n/s).divisors.card:ℝ) ≤ 1/(s.divisors.card:ℝ)*n.divisors.card
  rw [hτ, ← mul_assoc, one_div_mul_cancel (hpos s ((𝔚                     hd (𝓂                  hn.ne_zero)).ne')).ne', one_mul]

end OMA.HT448
namespace OMA.HT448

theorem squareWeight_mul {a : ℕ → ℝ} {s r : ℕ} (h : Squarefree (s*r)) :
    squareWeight a (s*r) = squareWeight a s * squareWeight a r := by
  classical
  have hc := 𝓜                             h
  obtain ⟨hs,hr⟩ := (𝓦                  hc).mp h
  rw [squareWeight, if_pos h, 𝔡                    hs.ne_zero hr.ne_zero,
    𝕕                 hc.disjoint_primeFactors, squareWeight, if_pos hs, squareWeight, if_pos hr]

/-- An integer residual cutoff above the distinguished prime is already above Y. -/
theorem residual_range {X s p Y : ℕ} (hs : 0 < s) (h : s*s ≤ X)
    (hp : p ∣ s) (hy : Y ≤ p) : Y ≤ X/s :=
  (hy.trans (𝓖             hs hp)).trans ((𝓰                     hs).mpr h)

theorem residual_weighted_count {R Y : ℕ} (hY : 2 ≤ Y) (hR : Y ≤ R)
    {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    (∑ n ∈ 𝓇          1 R, squareWeight (fun p => if p ≤ Y then q else 1) n) ≤
      (2 + 2 * 𝒜        4 * 𝒥        ((2-q)*Mertens.mertens2NatConst)) *
        R * 𝒥        (-(1-q)*𝒜        (𝒜        Y)) := by
  let v := (1-q)*𝒜        (𝒜        Y)
  have hR2 : (2:ℝ) ≤ R := by exact_mod_cast hY.trans hR
  have hY2 : (2:ℝ) ≤ Y := by exact_mod_cast hY
  have hRpos : 0 < (R:ℝ) := by linarith
  have hlogR := 𝒻            (show (1:ℝ) < R by linarith)
  have hlogY := 𝒻            (show (1:ℝ) < Y by linarith)
  have hroot : 1 ≤ 𝓣         R := (𝕼               ).mpr (by linarith)
  have hLY : 𝒜        Y ≤ 2 * 𝓣         R := by
    have h := 𝓥                          (𝔱.mpr             hRpos)
    rw [𝔲             hRpos.le] at h
    linarith [𝒳               (by linarith : 0 < (Y:ℝ)) (by exact_mod_cast hR : (Y:ℝ) ≤ R)]
  have hv : 𝒥        v ≤ 2 * 𝓣         R := by
    by_cases h : 0 ≤ 𝒜        (𝒜        Y)
    · apply le_trans _ hLY
      rw [← 𝓯            hlogY]
      exact 𝒸.mpr               (show v ≤ 𝒜        (𝒜        Y) by dsimp [v]; nlinarith)
    · have hn : v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_not_ge h)
      linarith [𝖉.mpr                   hn]
  have hsqrt : 𝓣         R ≤ 2 * R * 𝒥        (-v) := by
    rw [𝖈           , ← div_eq_mul_inv, le_div_iff₀ (𝓮            _)]
    nlinarith [mul_le_mul_of_nonneg_left hv (𝔪                R), 𝕲            hRpos.le]
  have he := cutoff_product hY hR hq hq1
  have he' : (∏ p ∈ 𝒞            R, (1+(if p ≤ Y then q else 1)/p)) ≤
      𝒜        R * 𝒥        (-v) * 𝒥        ((2-q)*Mertens.mertens2NatConst) := by
    simpa only [v, sub_eq_add_neg, 𝓅           , 𝓯            hlogR] using he
  have hw := weighted_count (hY.trans hR) (fun p => if p ≤ Y then q else 1)
    (fun _ => by split <;> linarith) (fun _ => by split <;> linarith)
  have h4 : 0 ≤ 𝒜        4 := 𝒰               (by norm_num)
  apply hw.trans
  change _ ≤ _ * R * 𝒥        (-(1-q)*𝒜        (𝒜        Y))
  rw [neg_mul]
  calc
    _ ≤ 2 * R * 𝒥        (-v) + (2 / 𝒜        R) * (𝒜        4 * R *
        (𝒜        R * 𝒥        (-v) * 𝒥        ((2-q)*Mertens.mertens2NatConst))) := by gcongr
    _ = _ := by dsimp [v]; field_simp

end OMA.HT448
namespace OMA.HT448

def supportValue (D : Finset ℕ) := ∏ p ∈ D, p

noncomputable def eligible (y : ℝ) (Y : ℕ) (D A : Finset ℕ) : Finset ℕ :=
  (𝒞            Y).filter fun p => y < p ∧ p * supportValue A < 2 * supportValue (D \ A)
    ∧ supportValue (D \ A) < 2 * (p * supportValue A)

private theorem supportValue_pos {D P : Finset ℕ} (h : D ⊆ P) (hp : ∀ p ∈ P, Nat.Prime p) :
    0 < supportValue D := 𝔩               (fun p hi => (hp p (h hi)).pos)

theorem eligible_mass {y : ℝ} (hy : 1 < y) {Y : ℕ} {D A : Finset ℕ}
    (hD : D ⊆ 𝒞            Y) (hA : A ⊆ D) :
    ∑ p ∈ eligible y Y D A, (1:ℝ)/p ≤ 4 * 𝒜        4 / 𝒜        y := by
  let a : ℝ := supportValue A
  let b : ℝ := supportValue (D \ A)
  have ha : 0 < a := by
    dsimp [a]
    exact_mod_cast supportValue_pos (hA.trans hD) (fun _ h => (𝒯.mp                h).2)
  apply short_prime_mass _ hy (le_max_left y (b/(2*a)))
  intro p hp
  obtain ⟨hpr,h1,h2,h3⟩ := 𝒢.mp                 hp
  have hl : b < 2*((p:ℝ)*a) := by dsimp [b,a]; exact_mod_cast h3
  have hu : (p:ℝ)*a < 2*b := by dsimp [b,a]; exact_mod_cast h2
  have lo : b/(2*a) ≤ p := by rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨(𝒯.mp                hpr).2,max_le h1.le lo,?_⟩
  calc
    (p:ℝ) ≤ 4*(b/(2*a)) := by
      field_simp
      linarith
    _ ≤ _ := by gcongr; exact le_max_right .. 

/-- The support of the reduced pair is a set of primes, one of which is distinguished.
Every subset A of the other primes specifies one orientation. -/
noncomputable def scaleContribution (y : ℝ) (Y n : ℕ) : ℝ :=
  ∑ D ∈ (𝒞            Y).powerset, ∑ A ∈ D.powerset, ∑ p ∈ eligible y Y D A,
    if p * supportValue D ∣ n then (1/2:ℝ)^D.card else 0

theorem scale_sum_bound (X Y : ℕ) {y : ℝ} (hy : 1 < y) :
    (∑ i ∈ 𝒩            X, scaleContribution y Y (i+1)) ≤
      X * (4 * 𝒜        4 / 𝒜        y) *
        ∏ p ∈ 𝒞            Y, (1 + (1:ℝ)/p) := by
  classical
  let c := 4 * 𝒜        4 / 𝒜        y
  let P := 𝒞            Y
  unfold scaleContribution
  rw [𝒽              , ← sum_orientations P (fun p => (1:ℝ)/p), 𝒱             ]
  apply 𝒦                
  intro D hD
  rw [𝒽              , 𝒱             ]
  apply 𝒦                
  intro A hA
  rw [𝒽              ]
  let w := (1/2:ℝ)^D.card
  let u : ℝ := supportValue D
  have hu : 0 ≤ u := 𝒲               _
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have term (p : ℕ) : (∑ i ∈ 𝒩            X,
      if p * supportValue D ∣ i+1 then w else 0) ≤ ((X:ℝ)*w/u)*(1/p) := by
    rw [← 𝓆                , 𝓈               , nsmul_eq_mul, 𝓸                 ]
    calc
      _ ≤ ((X:ℝ)/(p * supportValue D : ℕ))*w :=
        mul_le_mul_of_nonneg_right 𝓑               hw
      _ = _ := by dsimp [u]; push_cast; ring
  have prodrec : (∏ p ∈ D, (1:ℝ)/p) = 1/u := by
    simp [u, supportValue]
  calc
    _ ≤ ∑ p ∈ eligible y Y D A, ((X:ℝ)*w/u)*(1/p) := 𝒦                 (fun p _ => term p)
    _ = ((X:ℝ)*w/u) * ∑ p ∈ eligible y Y D A, (1:ℝ)/p := (𝒱              ..).symm
    _ ≤ ((X:ℝ)*w/u)*c := mul_le_mul_of_nonneg_left
      (eligible_mass hy (𝒹.mp                   hD) (𝒹.mp                   hA)) (by positivity)
    _ = _ := by rw [prodrec]; dsimp [w,c]; ring

theorem scale_mean_uniform (X Y : ℕ) {y : ℝ} (hy : 1 < y) (hY : 2 ≤ Y)
    (hlog : 𝒜        Y ≤ 2*𝒜        y) :
    (∑ i ∈ 𝒩            X, scaleContribution y Y (i+1)) ≤
      X * (8 * 𝒜        4 * 𝒥        (Mertens.mertens2NatConst + 6 * 𝒥        2)) := by
  apply (scale_sum_bound X Y hy).trans
  have hp := rankin_product hY (show 0 ≤ (0:ℝ) by rfl) (by simp)
  simp only [𝕳             ] at hp
  have h4 : 0 ≤ 𝒜        4 := 𝒰               (by norm_num)
  have hy' := 𝒻            hy
  calc
    _ ≤ X * (4 * 𝒜        4 / 𝒜        y) *
        (𝒥        (Mertens.mertens2NatConst + 6 * 𝒥        2) * (2 * 𝒜        y)) := by
        gcongr
        exact hp.trans (mul_le_mul_of_nonneg_left hlog (𝒾               _))
    _ = _ := by field_simp; ring

end OMA.HT448
namespace OMA.HT448

def largestFactor (z : ℕ × ℕ) := (z.1*z.2).primeFactors.sup id

private theorem largest_mem {z : ℕ × ℕ} (h : 0 < largestFactor z) :
    largestFactor z ∈ (z.1*z.2).primeFactors := by
  have hne : (z.1*z.2).primeFactors.Nonempty := by
    by_contra! he
    simp only [largestFactor, he, 𝕃               , Nat.bot_eq_zero, lt_self_iff_false] at h
  simpa only [Set.image_id, 𝔮             , largestFactor] using
    (𝕂                          (f := id) hne)

private theorem squarefree_tau {s : ℕ} (hs : Squarefree s) :
    s.divisors.card = 2^s.primeFactors.card := by
  rw [𝔬                 hs.ne_zero, ← 𝓷                ]
  exact 𝓨                 rfl (fun p hp => by
    rw [Nat.factorization_eq_one_of_squarefree hs (𝒬                             hp)
      (𝒶                           hp)])

private abbrev Label := Sigma (fun _ : Finset ℕ => Sigma (fun _ : Finset ℕ => ℕ))

private def label (z : ℕ × ℕ) : Label :=
  ⟨(z.1*z.2).primeFactors.erase (largestFactor z),z.1.primeFactors.erase (largestFactor z),largestFactor z⟩

private def decode (e : Label) : ℕ × ℕ :=
  (e.2.2 * supportValue e.2.1, supportValue (e.1 \ e.2.1))

private theorem label_properties {n : ℕ} (hs : Squarefree n) {z : ℕ × ℕ}
    (hz : z ∈ reducedPairs n) (hpos : 0 < largestFactor z) (hleft : largestFactor z ∣ z.1) :
    decode (label z) = z ∧ largestFactor z * supportValue (label z).1 = z.1*z.2 ∧
      (z.1*z.2).divisors.card = 2^((label z).1.card+1) := by
  have hs' := hs.squarefree_of_dvd (𝒢.mp                 hz).2.2.1
  have hc := (𝒢.mp                 hz).2.1
  obtain ⟨ha,hb⟩ := (𝓦                  hc).mp hs'
  let p := largestFactor z
  have hp : p ∈ (z.1*z.2).primeFactors := largest_mem hpos
  have hpa : p ∈ z.1.primeFactors := 𝓴.mpr                   
    ⟨𝒬                             hp,hleft,ha.ne_zero⟩
  have hdiff : (label z).1 \ (label z).2.1 = z.2.primeFactors := by
    change ((z.1*z.2).primeFactors.erase p) \ (z.1.primeFactors.erase p) = _
    rw [𝔡                    ha.ne_zero hb.ne_zero]
    have hdis := 𝕦.mp                    hc.disjoint_primeFactors
    ext x
    simp only [𝓍               , 𝓻               , 𝕟               ]
    grind
  have prodErase {v : ℕ} (hv : Squarefree v) (hpv : p ∈ v.primeFactors) :
      p * supportValue (v.primeFactors.erase p) = v :=
    (𝕞                     _ (fun i : ℕ => i) hpv).trans (𝒴                                   hv)
  refine ⟨Prod.ext (prodErase ha hpa) ?_,prodErase hs' hp,?_⟩
  · change supportValue ((label z).1 \ (label z).2.1) = _
    rw [hdiff]
    exact 𝒴                                   hb
  · rw [squarefree_tau hs']
    congr 1
    exact (𝕬                         hp).symm

noncomputable def orientedPairs (n Y : ℕ) (y : ℝ) :=
  (reducedPairs n).filter fun z => y < largestFactor z ∧ largestFactor z ≤ Y ∧ largestFactor z ∣ z.1

theorem oriented_bound {n Y : ℕ} {y : ℝ} (hy : 1 < y) (hs : Squarefree n) :
    (∑ z ∈ orientedPairs n Y y, (2:ℝ)/(z.1*z.2).divisors.card) ≤ scaleContribution y Y n := by
  classical
  let S := orientedPairs n Y y
  let T : Finset Label := (𝒞            Y).powerset.sigma fun D =>
    D.powerset.sigma fun A => eligible y Y D A
  let w (e : Label) : ℝ := if e.2.2 * supportValue e.1 ∣ n then (1/2:ℝ)^e.1.card else 0
  have data {z : ℕ × ℕ} (hz : z ∈ S) := (𝒢.mp                 hz)
  have pos {z : ℕ × ℕ} (hz : z ∈ S) : 0 < largestFactor z := by
    have h := (data hz).2.1
    exact_mod_cast (show (0:ℝ) < largestFactor z by linarith)
  have key {z : ℕ × ℕ} (hz : z ∈ S) := label_properties hs (data hz).1 (pos hz) (data hz).2.2.2
  have sub : S.image label ⊆ T := by
    intro e he
    obtain ⟨z,hz,rfl⟩ := 𝓊.mp                he
    have h := data hz
    have hr := (𝒢.mp                 h.1).2
    have hp := largest_mem (pos hz)
    have hdec := (key hz).1
    have h1 := congrArg Prod.fst hdec
    have h2 := congrArg Prod.snd hdec
    change (label z).2.2 * supportValue (label z).2.1 = z.1 at h1
    change supportValue ((label z).1 \ (label z).2.1) = z.2 at h2
    apply 𝓩.mpr               
    constructor
    · apply 𝒹.mpr                  
      intro p hmem
      have hi := 𝕡                       hmem
      exact 𝒯.mpr                ⟨(𝔰             (f := id) hi).trans h.2.2.1,
        𝒬                             hi⟩
    · apply 𝓩.mpr               
      constructor
      · apply 𝒹.mpr                  
        intro p hmem
        obtain ⟨hne,ha⟩ := 𝓻.mp                hmem
        exact 𝓻.mpr                ⟨hne,𝔙                     (dvd_mul_right ..)
          (hs.squarefree_of_dvd hr.2.1).ne_zero ha⟩
      · apply 𝒢.mpr                
        refine ⟨𝒯.mpr                ⟨h.2.2.1,𝒬                             hp⟩,h.2.1,?_,?_⟩
        · simpa only [h1,h2] using hr.2.2.1
        · simpa only [h1,h2] using hr.2.2.2
  have inj : 𝓿         label S := fun a ha b hb hab =>
    (key ha).1.symm.trans ((congrArg decode hab).trans (key hb).1)
  calc
    _ = ∑ e ∈ S.image label, w e := by
      rw [𝓒                inj]
      apply 𝒵                rfl
      intro z hz
      have h := key hz
      have hd : (label z).2.2 * supportValue (label z).1 ∣ n :=
        h.2.1 ▸ (𝒢.mp                 (data hz).1).2.2.1
      dsimp only [w]
      rw [if_pos hd, h.2.2, pow_succ, 𝔗           , 𝔴           ]
      norm_num only [𝓳             , div_pow, one_pow]
      field_simp
    _ ≤ ∑ e ∈ T, w e := 𝒪                                     sub (fun _ _ _ => by
      dsimp [w]; split <;> positivity)
    _ = _ := by simp [T, w, 𝔤               , scaleContribution]

end OMA.HT448
namespace OMA.HT448

noncomputable def scaleEdge (j : ℕ) : ℝ := 𝒥        (2^j)
noncomputable def scaleEnd (j : ℕ) : ℕ := ⌊scaleEdge (j+1)⌋₊

theorem edge_gt_one (j : ℕ) : 1 < scaleEdge j := 𝕻.mpr                   (by positivity)

private theorem interval_cover {p M : ℕ} (hp : 3 ≤ p) (hm : (p:ℝ) ≤ scaleEdge M) :
    ∃ j ∈ 𝒩            M, scaleEdge j < p ∧ p ≤ scaleEnd j := by
  induction M with
  | zero =>
    have h : (3:ℝ) ≤ p := by exact_mod_cast hp
    simp only [scaleEdge, pow_zero] at hm
    linarith [𝖆                    ]
  | succ M ih =>
    by_cases h : (p:ℝ) ≤ scaleEdge M
    · obtain ⟨j,hj,hl,hr⟩ := ih h
      exact ⟨j,𝕔                 (by omega) hj,hl,hr⟩
    · exact ⟨M,𝓉.mpr                (by omega),lt_of_not_ge h,𝔔            hm⟩

private noncomputable def pairMass (z : ℕ × ℕ) := (1:ℝ)/((z.1*z.2).divisors.card:ℝ)

private theorem swap_reduced {n : ℕ} {z : ℕ × ℕ} (hz : z ∈ reducedPairs n) :
    z.swap ∈ reducedPairs n := by
  obtain ⟨hab,hcop,hd,h1,h2⟩ := 𝒢.mp                 hz
  obtain ⟨ha,hb⟩ := 𝓃.mp                  hab
  exact 𝒢.mpr                 ⟨𝓃.mpr                  ⟨hb,ha⟩,
    hcop.symm,by simpa [𝓏           ] using hd,h2,h1⟩

private theorem small_largest {n : ℕ} (hn : Squarefree n) {z : ℕ × ℕ}
    (hz : z ∈ reducedPairs n) (ht : largestFactor z ≤ 2) : z = (1,1) := by
  let s := z.1*z.2
  have hd := (𝒢.mp                 hz).2
  have hs : Squarefree s := hn.squarefree_of_dvd hd.2.1
  have sub : s.primeFactors ⊆ {2} := by
    intro p hp
    have h : p ≤ 2 := (𝔰             (f := id) hp).trans ht
    have := (𝒬                             hp).two_le
    simp [show p = 2 by omega]
  have hv : s ∣ 2 := by
    have := 𝓼                              s.primeFactors {2} (fun i : ℕ => i) sub
    simpa [𝒴                                   hs] using this
  have hdv := 𝓖             (by decide : 0 < 2) hv
  have hz1 : 0 < z.1 := 𝓘                       (𝓃.mp                  (𝒢.mp                 hz).1).1
  have hz2 : 0 < z.2 := 𝓘                       (𝓃.mp                  (𝒢.mp                 hz).1).2
  have ha : z.1 ≤ 2 := (𝔏                       _ hz2).trans hdv
  have hb : z.2 ≤ 2 := (Nat.le_mul_of_pos_left _ hz1).trans hdv
  have h1 := hd.2.2.1
  have h2 := hd.2.2.2
  change z.1 * z.2 ≤ 2 at hdv
  apply Prod.ext <;> simp only <;> grind

private theorem scale_pair_bound {n Y : ℕ} {y : ℝ} (hs : Squarefree n) (hy : 1 < y) :
    (∑ z ∈ (reducedPairs n).filter (fun z => y < largestFactor z ∧ largestFactor z ≤ Y),
      pairMass z) ≤ scaleContribution y Y n := by
  classical
  let T := orientedPairs n Y y
  let S := (reducedPairs n).filter (fun z => y < largestFactor z ∧ largestFactor z ≤ Y)
  have sub : S ⊆ T ∪ T.image Prod.swap := by
    intro z hz
    obtain ⟨hr,hl,hu⟩ := 𝒢.mp                 hz
    have hpos : 0 < largestFactor z := by exact_mod_cast (show (0:ℝ) < largestFactor z by linarith)
    have hm := largest_mem hpos
    have hp := 𝒬                             hm
    rcases hp.dvd_mul.mp (𝒶                           hm) with h | h
    · exact 𝔎                     _ (𝒢.mpr                 ⟨hr,hl,hu,h⟩)
    · have he : largestFactor z.swap = largestFactor z := by simp [largestFactor,𝓏           ]
      apply 𝔉                     
      exact 𝓊.mpr                ⟨z.swap,𝒢.mpr                
        ⟨swap_reduced hr,he ▸ hl, he ▸ hu, he ▸ h⟩,z.swap_swap⟩
  have hw (z : ℕ × ℕ) : 0 ≤ pairMass z := by dsimp [pairMass]; positivity
  calc
    _ ≤ ∑ z ∈ T ∪ T.image Prod.swap, pairMass z :=
      𝒪                                     sub (fun z _ _ => hw z)
    _ ≤ (∑ z ∈ T, pairMass z) + ∑ z ∈ T.image Prod.swap, pairMass z := by
      have h := 𝕄                      (s₁ := T) (s₂ := T.image Prod.swap) (f := pairMass)
      linarith [𝒿                 (s := T ∩ T.image Prod.swap) (fun z _ => hw z)]
    _ = ∑ z ∈ T, (2:ℝ)/(z.1*z.2).divisors.card := by
      rw [𝓒                (fun _ _ _ _ e => Prod.swap_injective e), ← 𝒷                     ]
      apply 𝒵                rfl
      intro z _
      simp only [pairMass, Prod.fst_swap, Prod.snd_swap, 𝓏            z.2 z.1]
      ring
    _ ≤ _ := oriented_bound hy hs

theorem reducedSum_scales {n M : ℕ} (hs : Squarefree n) (hM : (n:ℝ) ≤ scaleEdge M) :
    reducedSum n ≤ 1 + ∑ j ∈ 𝒩            M, scaleContribution (scaleEdge j) (scaleEnd j) n := by
  classical
  let R := reducedPairs n
  let f (j : ℕ) (z : ℕ × ℕ) := if scaleEdge j < largestFactor z ∧ largestFactor z ≤ scaleEnd j
    then pairMass z else 0
  have hpos (j z) : 0 ≤ f j z := by dsimp [f,pairMass]; split <;> positivity
  have main (z : ℕ × ℕ) (hz : z ∈ R) : pairMass z ≤ (if z = (1,1) then 1 else 0) +
      ∑ j ∈ 𝒩            M, f j z := by
    by_cases ht : largestFactor z ≤ 2
    · obtain rfl := small_largest hs hz ht
      simp [pairMass,𝒿                 (fun j _ => hpos j (1,1))]
    · have hp := largest_mem (show 0 < largestFactor z by omega)
      have hpn := (𝒶                           hp).trans (𝒢.mp                 hz).2.2.1
      have h := 𝓖             (𝓂                  hs.ne_zero) hpn
      obtain ⟨j,hj,hl,hu⟩ := interval_cover (show 3 ≤ largestFactor z by omega)
        ((show (largestFactor z:ℝ) ≤ n by exact_mod_cast h).trans hM)
      have hsingle := 𝔐                    (fun j _ => hpos j z) hj
      rw [show f j z = pairMass z from if_pos ⟨hl,hu⟩] at hsingle
      exact hsingle.trans (le_add_of_nonneg_left (by split <;> norm_num))
  have hdiag : (∑ z ∈ R, (if z = (1,1) then (1:ℝ) else 0)) ≤ 1 := by
    simp only [𝕎                 ]
    split <;> norm_num
  apply (𝒦                 main).trans
  rw [𝒷                     , 𝒽               (s := R)]
  refine add_le_add hdiag (𝒦                 fun j _ => ?_)
  simpa only [f, 𝓆                ] using scale_pair_bound (Y := scaleEnd j) hs (edge_gt_one j)

end OMA.HT448
namespace OMA.HT448

/-- Summing a local estimate over the largest prime, the two disjoint factors,
and the prime support gives a single Euler product. -/
theorem scale_assembly {Y : ℕ} {y C : ℝ} (hy : 1 < y) (hC : 0 ≤ C)
    (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p)
    (K : Finset ℕ → Finset ℕ → ℕ → ℝ)
    (hk : ∀ D ⊆ 𝒞            Y, ∀ A ⊆ D, ∀ p ∈ eligible y Y D A,
      K D A p ≤ (C * ((1/2:ℝ)^D.card * ∏ l ∈ D, a l / l)) * (1/p)) :
    (∑ D ∈ (𝒞            Y).powerset, ∑ A ∈ D.powerset, ∑ p ∈ eligible y Y D A, K D A p) ≤
      (C * (4 * 𝒜        4 / 𝒜        y)) * ∏ l ∈ 𝒞            Y, (1 + a l / l) := by
  rw [← sum_orientations, 𝒱             ]
  apply 𝒦                
  intro D hD
  rw [𝒱             ]
  apply 𝒦                
  intro A hA
  have h := 𝒦                 (hk D (𝒹.mp                   hD) A (𝒹.mp                   hA))
  rw [← 𝒱             ] at h
  apply h.trans
  rw [mul_right_comm C]
  apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (eligible_mass hy (𝒹.mp                   hD) (𝒹.mp                   hA)) hC)
  exact mul_nonneg (by positivity) (𝓁                  (fun p _ => div_nonneg (ha p) (𝒲               _)))

noncomputable def largeScale (X : ℕ) (y : ℝ) (Y n : ℕ) : ℝ :=
  ∑ D ∈ (𝒞            Y).powerset, ∑ A ∈ D.powerset, ∑ p ∈ eligible y Y D A,
    if X < (p * supportValue D)^2 ∧ p * supportValue D ∣ n then (1/2:ℝ)^D.card else 0

theorem large_scale_mean {X Y : ℕ} {y h : ℝ} (hX : 0 < X) (hY : 2 ≤ Y) (hy : 1 < y)
    (hh : 0 ≤ h) (ht : h * 𝒜        Y ≤ 2) (hlog : 𝒜        Y ≤ 2 * 𝒜        y) :
    (∑ i ∈ 𝒩            X, largeScale X y Y (i+1)) ≤
      X * 𝒥        (-(h * 𝒜        X / 2)) *
        (8 * 𝒥        2 * 𝒜        4 * 𝒥        (Mertens.mertens2NatConst + 6 * 𝒥        2)) := by
  classical
  let B := 𝒥        (-(h * 𝒜        X / 2))
  let C := (X:ℝ)*B*𝒥        2
  let K (D : Finset ℕ) (_ : Finset ℕ) (p : ℕ) := ∑ i ∈ 𝒩            X,
    if X < (p * supportValue D)^2 ∧ p * supportValue D ∣ i+1 then (1/2:ℝ)^D.card else 0
  have hk (D : Finset ℕ) (hD : D ⊆ 𝒞            Y) (A : Finset ℕ) (_hA : A ⊆ D)
      (p : ℕ) (hp : p ∈ eligible y Y D A) : K D A p ≤
      (C * ((1/2:ℝ)^D.card * ∏ l ∈ D, (l:ℝ)^h / l)) * (1/p) := by
    let u := supportValue D
    let s := p*u
    have hu0 : 0 < u := supportValue_pos hD (fun _ h => (𝒯.mp                h).2)
    have hpY := 𝒯.mp                (𝒢.mp                 hp).1
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hpY.2.pos
    have hs0 : 0 < (s:ℝ) := by exact_mod_cast 𝔜           hpY.2.pos hu0
    have hB := 𝓮            (-(h * 𝒜        X / 2))
    have hu : (∏ l ∈ D, (l:ℝ)^h / l) = (u:ℝ)^h/u := by
      rw [𝓎                      , 𝖄                    _ (fun l : ℕ => (l:ℝ)) (fun _ _ => 𝒲               _) h]
      simp only [u,supportValue,𝓪            ]
    rw [hu]
    have htilt : (p:ℝ)^h ≤ 𝒥        2 := by
      rw [𝓓                    hp0]
      apply 𝒸.mpr              
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (𝒳               hp0 (by exact_mod_cast hpY.1)) hh).trans ht
    by_cases he : X < s^2
    · have hxs : (X:ℝ) ≤ (s:ℝ)^2 := by exact_mod_cast he.le
      have hxx := 𝒳               (by exact_mod_cast hX) hxs
      rw [𝓢           , 𝓳             ] at hxx
      have hfactor : 1 ≤ B * (s:ℝ)^h := by
        rw [𝓓                    hs0]
        dsimp [B]
        rw [← 𝓅           ]
        apply 𝔞.mpr                  
        nlinarith [mul_le_mul_of_nonneg_left hxx hh]
      have hfactor' : 1 ≤ B * 𝒥        2 * (u:ℝ)^h := by
        apply hfactor.trans
        dsimp [s]
        rw [𝔗           ,𝕽             hp0.le (𝒲               _)]
        calc
          _ ≤ B * (𝒥        2 * (u:ℝ)^h) := by gcongr
          _ = _ := by ring
      have hk' : K D A p = ((X/s:ℕ):ℝ) * (1/2:ℝ)^D.card := by
        dsimp only [K]
        change (∑ i ∈ 𝒩            X, if X < s^2 ∧ s ∣ i+1 then _ else _) = _
        simp only [he,true_and, ← 𝓆                , 𝓈               , nsmul_eq_mul, 𝓸                 ]
      rw [hk']
      calc
        _ ≤ ((X:ℝ)/s) * (1/2:ℝ)^D.card := mul_le_mul_of_nonneg_right 𝓑               (by positivity)
        _ ≤ (((X:ℝ)/s) * (1/2:ℝ)^D.card) * (B * 𝒥        2 * (u:ℝ)^h) := by
          simpa using mul_le_mul_of_nonneg_left hfactor' (show 0 ≤ ((X:ℝ)/s) * (1/2:ℝ)^D.card by positivity)
        _ = _ := by dsimp [s,C]; push_cast; ring
    · have ht0 : K D A p = 0 := by simp [K,show ¬X < (p*supportValue D)^2 from he]
      rw [ht0]
      dsimp [C,B]
      positivity
  have ha := scale_assembly hy (show 0 ≤ C by dsimp [C,B]; positivity) _ (fun p => 𝓽                (𝒲               p) _) K hk
  have eq : (∑ i ∈ 𝒩            X, largeScale X y Y (i+1)) =
      ∑ D ∈ (𝒞            Y).powerset, ∑ A ∈ D.powerset, ∑ p ∈ eligible y Y D A, K D A p := by
    unfold largeScale K
    rw [𝒽              ]
    apply 𝒵                rfl
    intro D _
    rw [𝒽              ]
    exact 𝒵                rfl (fun _ _ => 𝒽              )
  rw [eq]
  apply ha.trans
  have h4 : 0 ≤ 𝒜        4 := 𝒰               (by norm_num)
  have hy0 := 𝒻            hy
  have hc : 0 ≤ C := by dsimp [C,B]; positivity
  calc
    _ ≤ (C * (4 * 𝒜        4 / 𝒜        y)) *
      (𝒥        (Mertens.mertens2NatConst + 6 * 𝒥        2) * (2 * 𝒜        y)) :=
      mul_le_mul_of_nonneg_left ((rankin_product hY hh ht).trans
        (mul_le_mul_of_nonneg_left hlog (𝒾               _))) (by positivity)
    _ = _ := by dsimp [C,B]; field_simp; ring

end OMA.HT448
namespace OMA.HT448

noncomputable def scaleStart (j : ℕ) := ⌊scaleEdge j⌋₊
private theorem scale_floor_ge_two (j : ℕ) : 2 ≤ scaleStart j := by
  apply 𝔔           
  have h : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  exact 𝖇.le.trans                   (𝒸.mpr               h)

private theorem scale_log (j : ℕ) : 𝒜        (scaleEdge j) = 2^j := 𝔳            _

private theorem scale_logs (j : ℕ) :
    𝒜        (scaleEnd j) ≤ 2 * 𝒜        (scaleEdge j) ∧
    j * 𝒜        2 - 𝒜        2 ≤ 𝒜        (𝒜        (scaleStart j)) := by
  let y := scaleEdge j
  let Y := scaleStart j
  have hy := edge_gt_one j
  have hY : (2:ℝ) ≤ Y := by exact_mod_cast scale_floor_ge_two j
  have hYl : 0 < 𝒜        Y := 𝒻            (by linarith)
  constructor
  · have h2 : 2 ≤ scaleEnd j := scale_floor_ge_two (j+1)
    calc
      _ ≤ 𝒜        (scaleEdge (j+1)) := 𝒳               (by exact_mod_cast (show 0 < scaleEnd j by omega))
        (𝔖            (𝒾               _))
      _ = _ := by rw [scale_log,scale_log,pow_succ]; ring
  · have hbound : y ≤ (Y:ℝ)^2 := by
      have := Nat.lt_floor_add_one y
      change y < (Y:ℝ)+1 at this
      nlinarith
    have hl := 𝒳               (show 0 < y from (𝓮            _)) hbound
    rw [𝓢           ] at hl
    have h := 𝒳               (𝒻            hy) hl
    rw [𝖂            (by norm_num) hYl.ne',scale_log,𝓢           ] at h
    norm_num only [𝓳             ] at h
    exact sub_le_iff_le_add.mpr (by simpa [add_comm] using h)

private theorem scale_decay (j : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    𝒥        (-d * 𝒜        (𝒜        (scaleStart j))) ≤
      𝒥        (d*𝒜        2) * 𝒥        (-(d*𝒜        2))^j := by
  rw [← 𝓾               ,← 𝓅           ]
  apply 𝒸.mpr              
  nlinarith [mul_le_mul_of_nonneg_left (scale_logs j).2 hd]

theorem active_scales (X : ℕ) :
    ∃ M : ℕ, (X:ℝ) ≤ scaleEdge M ∧ (∀ m, M = m+1 → (2:ℝ)^m ≤ 𝒜        X) := by
  have h : ∃ M : ℕ, (X:ℝ) ≤ scaleEdge M := by
    refine ⟨X,?_⟩
    have hX : X ≤ 2^X := by
      induction X with
      | zero => norm_num
      | succ k ih => rw [pow_succ]; have h := 𝔧                  (n := k); omega
    have hR : (X:ℝ) ≤ 2^X := by exact_mod_cast hX
    exact hR.trans ((le_add_of_nonneg_right zero_le_one).trans (𝔟                   _))
  refine ⟨𝔾        h,Nat.find_spec h,?_⟩
  intro m hm
  have hn := Nat.find_min h (show m < 𝔾        h by omega)
  apply (𝖃                      (by
    have := lt_of_not_ge hn
    exact (𝓮            _).trans this)).mpr
  exact (lt_of_not_ge hn).le

private noncomputable def delta : ℝ := (5/4)*𝒜        (5/4) - 1/4
private noncomputable def eta : ℝ := (1/2)+(5/4)*𝒜        (3/4)

noncomputable def exceptionalSet (X j : ℕ) := (𝒩            X).filter fun i =>
  (5/4:ℝ)*𝒜        (𝒜        (scaleStart j)) < omegaLE (scaleStart j) (i+1)

theorem exceptional_scale_decay (X j : ℕ) :
    ((exceptionalSet X j).card:ℝ) ≤
      X * (𝒥        ((1/4)*Mertens.mertens2NatConst) * 𝒥        (delta*𝒜        2)) *
        𝒥        (-(delta*𝒜        2))^j := by
  have h := exceptional_count X (scaleStart j) (scale_floor_ge_two j)
    (z := (5/4:ℝ)) (by norm_num) (5/4)
  apply h.trans
  have he : (5/4:ℝ)-1-(5/4)*𝒜        (5/4) = -delta := by dsimp [delta]; ring
  rw [he,show (5/4:ℝ)-1=1/4 by norm_num,𝓅           ]
  have := scale_decay j (d := delta) decay_exponents.1.le
  calc
    _ ≤ X * (𝒥        ((1/4)*Mertens.mertens2NatConst) *
      (𝒥        (delta*𝒜        2) * 𝒥        (-(delta*𝒜        2))^j)) := by gcongr
    _ = _ := by ring

end OMA.HT448
namespace OMA.HT448

private theorem prime_weight {n Y : ℕ} (hn : Squarefree n) (q : ℝ) :
    squareWeight (fun p => if p ≤ Y then q else 1) n = q^(omegaLE Y n) := by
  classical
  have sets : n.primeFactors.filter (· ≤ Y) = (𝒞            Y).filter (· ∣ n) := by
    ext p
    simp only [𝒢                ,Nat.mem_primeFactors_of_ne_zero hn.ne_zero,𝒯               ]
    tauto
  rw [squareWeight, if_pos hn, omegaLE, ← sets, ← 𝓷                , 𝔛                 ]

private theorem ordinary_multiplier {n Y : ℕ} {q b : ℝ} (hn : Squarefree n)
    (hq : 0 < q) (hq1 : q ≤ 1) (ho : (omegaLE Y n:ℝ) ≤ b*𝒜        (𝒜        Y)) :
    1 ≤ 𝒥        (-(b*𝒜        (𝒜        Y)*𝒜        q)) *
      squareWeight (fun p => if p ≤ Y then q else 1) n := by
  rw [prime_weight hn, ← 𝔥                , 𝓓                    hq, ← 𝓅           ]
  apply 𝔞.mpr                  
  nlinarith [mul_le_mul_of_nonpos_right ho (𝖀               hq.le hq1)]

/-- Count ordinary squarefree multiples of one fixed small support. All prime weights
on the support are retained and the residual factor is counted at the integer cutoff. -/
theorem ordinary_multiples {X Y s : ℕ} {q b : ℝ} (hY : 2 ≤ Y) (hR : Y ≤ X/s)
    (_hs : 0 < s) (hq : 0 < q) (hq1 : q ≤ 1) :
    (((𝒩            X).filter (fun i => s ∣ i+1 ∧ Squarefree (i+1) ∧
      (omegaLE Y (i+1):ℝ) ≤ b * 𝒜        (𝒜        Y))).card:ℝ) ≤
      ((𝒥        (-(b*𝒜        (𝒜        Y)*𝒜        q)) *
       (2 + 2 * 𝒜        4 * 𝒥        ((2-q)*Mertens.mertens2NatConst))) *
        𝒥        (-(1-q)*𝒜        (𝒜        Y))) *
      ((X:ℝ)/s * squareWeight (fun p => if p ≤ Y then q else 1) s) := by
  classical
  let a (p : ℕ) := if p ≤ Y then q else 1
  let L := 𝒥        (-(b*𝒜        (𝒜        Y)*𝒜        q))
  let S := (𝒩            X).filter (fun i => s ∣ i+1 ∧ Squarefree (i+1) ∧
    (omegaLE Y (i+1):ℝ) ≤ b * 𝒜        (𝒜        Y))
  let r (i : ℕ) := (i+1)/s
  have fac {i} (hi : i ∈ S) : s*r i = i+1 := 𝓔                   (𝒢.mp                 hi).2.1
  have nonneg (v : ℕ) : 0 ≤ squareWeight a v := by
    unfold squareWeight
    split
    · apply 𝓁                 
      intro p _
      dsimp [a]
      split <;> positivity
    · rfl
  have range : S.image r ⊆ 𝓇          1 (X/s) := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := 𝓊.mp                hu
    apply 𝓀.mpr             
    constructor
    · by_contra! h
      have h0 : r i = 0 := by omega
      have := fac hi
      simp [h0] at this
    · exact Nat.div_le_div_right (𝓉.mp                (𝒢.mp                 hi).1)
  have inj : 𝓿         r S := by
    intro i hi j hj e
    have h := (fac hi).symm.trans ((congrArg (s*·) e).trans (fac hj))
    omega
  have per {i} (hi : i ∈ S) : 1 ≤ (L*squareWeight a s)*squareWeight a (r i) := by
    obtain ⟨_,_,hf,ho⟩ := 𝒢.mp                 hi
    have h := ordinary_multiplier hf hq hq1 ho
    have hsf : Squarefree (s*r i) := (fac hi).symm ▸ hf
    change 1 ≤ L*squareWeight a (i+1) at h
    rw [← fac hi, squareWeight_mul hsf, ← mul_assoc] at h
    exact h
  have h4 : 0 ≤ 𝒜        4 := 𝒰               (by norm_num)
  have hL : 0 ≤ L := 𝒾               _
  let C := 2 + 2 * 𝒜        4 * 𝒥        ((2-q)*Mertens.mertens2NatConst)
  let V := 𝒥        (-(1-q)*𝒜        (𝒜        Y))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hV : 0 ≤ V := 𝒾               _
  calc
    (S.card:ℝ) = ∑ _ ∈ S, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ S, (L*squareWeight a s)*squareWeight a (r i) :=
      𝒦                 (fun _ hi => per hi)
    _ = (L*squareWeight a s) * ∑ m ∈ S.image r, squareWeight a m := by
      rw [𝓒                inj, 𝒱             ]
    _ ≤ (L*squareWeight a s) * (C * ((X/s:ℕ):ℝ) * V) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hL (nonneg _))
      exact (𝒪                                     range (fun m _ _ => nonneg m)).trans
        (residual_weighted_count hY hR hq.le hq1)
    _ ≤ (L*squareWeight a s) * (C * ((X:ℝ)/s) * V) := by
      gcongr
      · exact mul_nonneg hL (nonneg _)
      · exact 𝓑              
    _ = _ := by dsimp [C,L,V,a]; ring

end OMA.HT448
namespace OMA.HT448

private noncomputable def residualCoeff (Y : ℕ) (b q : ℝ) :=
  (𝒥        (-(b*𝒜        (𝒜        Y)*𝒜        q)) *
    (2+2*𝒜        4*𝒥        ((2-q)*Mertens.mertens2NatConst))) *
      𝒥        (-(1-q)*𝒜        (𝒜        Y))

noncomputable def smallScale (X Y₀ : ℕ) (y : ℝ) (Y : ℕ) (b : ℝ) (n : ℕ) : ℝ :=
  ∑ D ∈ (𝒞            Y).powerset, ∑ A ∈ D.powerset, ∑ p ∈ eligible y Y D A,
    if (p*supportValue D)^2 ≤ X ∧ p*supportValue D ∣ n ∧ Squarefree n ∧
      (omegaLE Y₀ n:ℝ) ≤ b * 𝒜        (𝒜        Y₀) then (1/2:ℝ)^D.card else 0

theorem small_scale_sum (X Y₀ Y : ℕ) (y b q : ℝ) (hy : 1 < y) (hY : 2 ≤ Y₀)
    (hlow : (Y₀:ℝ) ≤ y) (hq : 0 < q) (hq1 : q ≤ 1) :
    (∑ i ∈ 𝒩            X, smallScale X Y₀ y Y b (i+1)) ≤
      ((X * residualCoeff Y₀ b q) * (4 * 𝒜        4 / 𝒜        y)) *
        ∏ l ∈ 𝒞            Y, (1 + (if l ≤ Y₀ then q else 1) / l) := by
  classical
  let a (p : ℕ) := if p ≤ Y₀ then q else 1
  have ha (p : ℕ) : 0 ≤ a p := by dsimp [a]; split <;> linarith
  let C := residualCoeff Y₀ b q
  have hC : 0 ≤ C := by
    have h4 : 0 ≤ 𝒜        4 := 𝒰               (by norm_num)
    dsimp [C,residualCoeff]
    positivity
  let K (D A : Finset ℕ) (p : ℕ) := ∑ i ∈ 𝒩            X, if
    (p*supportValue D)^2 ≤ X ∧ p*supportValue D ∣ i+1 ∧ Squarefree (i+1) ∧
      (omegaLE Y₀ (i+1):ℝ) ≤ b * 𝒜        (𝒜        Y₀) then (1/2:ℝ)^D.card else 0
  have hk (D : Finset ℕ) (hD : D ⊆ 𝒞            Y) (A : Finset ℕ) (_hA : A ⊆ D)
      (p : ℕ) (hp : p ∈ eligible y Y D A) :
      K D A p ≤ (X * C * ((1/2:ℝ)^D.card * ∏ l ∈ D, a l / l)) * (1/p) := by
    let u := supportValue D
    let s := p*u
    have hDP (l : ℕ) (hl : l ∈ D) : l.Prime := (𝒯.mp                (hD hl)).2
    have hu : 0 < u := 𝔩               (fun l hl => (hDP l hl).pos)
    have hpr := (𝒯.mp                (𝒢.mp                 hp).1).2
    have hs : 0 < s := 𝔜           hpr.pos hu
    have hpY : Y₀ < p := by exact_mod_cast hlow.trans_lt (𝒢.mp                 hp).2.1
    have hprod : 0 ≤ ∏ l ∈ D, a l / l :=
      𝓁                  (fun l _ => div_nonneg (ha l) (𝒲               _))
    by_cases hsize : s^2 ≤ X
    · have hR := residual_range hs (show s*s ≤ X by simpa [sq] using hsize)
          (dvd_mul_right p u) hpY.le
      have hmass := ordinary_multiples (X := X) (s := s) (b := b) hY hR hs hq hq1
      have hfit : squareWeight a s ≤ ∏ l ∈ D, a l := by
        by_cases hf : Squarefree s
        · have hc := 𝓜                             hf
          have hsf := (𝓦                  hc).mp hf
          rw [show s = p*u by rfl, squareWeight_mul hf, squareWeight, if_pos hsf.1,
            squareWeight, if_pos hsf.2, hpr.primeFactors, 𝕘                    ,
            show u.primeFactors = D from Nat.primeFactors_prod hDP]
          simp [a, hpY.not_ge]
        · simpa only [squareWeight,if_neg hf] using 𝓁                  (s := D) (fun l _ => ha l)
      dsimp only [K]
      change (∑ i ∈ 𝒩            X, if s^2 ≤ X ∧ _ then _ else _) ≤ _
      simp only [hsize,true_and,← 𝓆                ,𝓈               ,nsmul_eq_mul]
      apply (mul_le_mul_of_nonneg_right hmass (show 0 ≤ (1/2:ℝ)^D.card by positivity)).trans
      change (C * ((X:ℝ)/s * squareWeight a s)) * _ ≤ _
      calc
        _ ≤ (C*((X:ℝ)/s * (∏ l ∈ D, a l)))*(1/2:ℝ)^D.card := by gcongr
        _ = _ := by
          rw [𝓎                      ]
          dsimp [s,u,supportValue]
          push_cast
          ring
    · have h0 : K D A p = 0 := by simp [K,show ¬(p*supportValue D)^2 ≤ X from hsize]
      rw [h0]
      positivity
  have eq : (∑ i ∈ 𝒩            X, smallScale X Y₀ y Y b (i+1)) =
      ∑ D ∈ (𝒞            Y).powerset, ∑ A ∈ D.powerset, ∑ p ∈ eligible y Y D A, K D A p := by
    unfold smallScale K
    rw [𝒽              ]
    apply 𝒵                rfl
    intro D _
    rw [𝒽              ]
    exact 𝒵                rfl (fun _ _ => 𝒽              )
  rw [eq]
  exact scale_assembly hy (mul_nonneg (𝒲               X) hC) a ha K hk

end OMA.HT448
namespace OMA.HT448

/-- Choice of the first scale with exceptional proportion at most t. -/
theorem choose_cutoff {t d : ℝ} (ht : 0 < t) (ht1 : t ≤ 1/2) (hd : 0 < d) :
    ∃ J : ℕ, 𝒥        (-d)^J ≤ t ∧ (J:ℝ) ≤ 𝒜        (1/t)/d + 1 := by
  let v := 𝒜        (1/t)/d
  refine ⟨⌈v⌉₊,?_,?_⟩
  · rw [← 𝓾               , ← 𝓯            ht]
    apply 𝒸.mpr              
    have h := (div_le_iff₀ hd).mp (Nat.le_ceil v)
    rw [one_div,𝓹           ] at h
    linarith
  · apply (Nat.ceil_lt_add_one _).le
    exact div_nonneg (𝒰               (by rw [le_div_iff₀ ht]; linarith)) hd.le

private theorem finite_geom {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ j ∈ 𝒩            m, r^j ≤ (1-r)⁻¹ := by
  rw [← tsum_geometric_of_lt_one hr hr1]
  exact (summable_geometric_of_lt_one hr hr1).sum_le_tsum _ (fun i _ => pow_nonneg hr i)

theorem finite_geom_tail {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (J M : ℕ) :
    ∑ j ∈ 𝓫          J M, r^j ≤ r^J * (1-r)⁻¹ := by
  rw [𝕒                          ]
  simp_rw [pow_add, ← 𝒱             ]
  exact mul_le_mul_of_nonneg_left (finite_geom hr hr1 _) (pow_nonneg hr _)

/-- All active Rankin remainders together cost a bounded constant.
The last index m satisfies 2^m ≤ log X. -/
theorem finite_rankin_sum {X : ℕ} {m : ℕ} (hm : (2:ℝ)^m ≤ 𝒜        X) :
    (∑ j ∈ 𝒩            (m+1), 𝒥        (-(𝒜        X / (2 * 2^j)))) ≤
      (1 - 𝒥        (-(1/2:ℝ)))⁻¹ := by
  let r := 𝒥        (-(1/2:ℝ))
  calc
    _ ≤ ∑ j ∈ 𝒩            (m+1), r^(m+1-1-j) := by
      apply 𝒦                
      intro j hj
      have hjm : j ≤ m := by simpa using 𝓉.mp                hj
      rw [Nat.add_sub_cancel, ← 𝓾               ]
      apply 𝒸.mpr              
      have h : (m-j:ℕ) ≤ (2:ℕ)^(m-j) := by
        induction (m-j) with
        | zero => norm_num
        | succ k ih => rw [pow_succ]; have := 𝔧                  (n := k); omega
      have h' : ((m-j:ℕ):ℝ) ≤ (2:ℝ)^(m-j) := by exact_mod_cast h
      have hh : ((m-j:ℕ):ℝ) * (2:ℝ)^j ≤ 𝒜        X := by
        calc
          _ ≤ (2:ℝ)^(m-j)*2^j := by gcongr
          _ = 2^m := by rw [← pow_add,𝔦                  hjm]
          _ ≤ _ := hm
      have : ((m-j:ℕ):ℝ)/2 ≤ 𝒜        X / (2*2^j) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith
    _ = ∑ j ∈ 𝒩            (m+1), r^j := 𝕊                        _ _
    _ ≤ _ := finite_geom (𝒾               _) (𝓠.mpr                   (by norm_num)) _

/-- Finite Markov with a late-scale exceptional set. The exceptional terms are
counted once for each scale where they occur. -/
theorem finite_markov {α : Type*} [DecidableEq α] (U B : Finset α)
    (sub : B ⊆ U) (E : ℕ → α → ℝ) (A : ℕ → Finset α) (J M : ℕ) {t : ℝ}
    (ht : 0 ≤ t) (hn : ∀ j x, 0 ≤ E j x)
    (hb : ∀ x ∈ B, 1 ≤ t * (1 + ∑ j ∈ 𝒩            M, E j x)) :
    (B.card:ℝ) ≤ (∑ j ∈ 𝓫          J M, ((A j).card:ℝ)) +
      t * (U.card + (∑ j ∈ 𝒩            (min J M), ∑ x ∈ U, E j x) +
        ∑ j ∈ 𝓫          J M, ∑ x ∈ U \ A j, E j x) := by
  classical
  let I := 𝓫          J M
  let V := B \ I.biUnion A
  have cover : B ⊆ I.biUnion A ∪ V := by
    intro x hx
    by_cases h : x ∈ I.biUnion A
    · exact 𝔎                     _ h
    · exact 𝔉                      _ (𝓍.mpr                ⟨hx,h⟩)
  have hc : B.card ≤ (∑ j ∈ I, (A j).card) + V.card :=
    (𝓌                   cover).trans
      ((𝕧                    _ _).trans (Nat.add_le_add_right 𝓬                      _))
  have hV : V ⊆ U := fun x hx => sub (𝓍.mp                hx).1
  have hI : 𝓫          (min J M) M = I := by
    by_cases h : J ≤ M
    · simp [I,min_eq_left h]
    · simp [I,min_eq_right (le_of_not_ge h),𝕯                         (le_of_not_ge h)]
  have hv : (V.card:ℝ) ≤ t * (U.card + (∑ j ∈ 𝒩            (min J M), ∑ x ∈ U, E j x) +
      ∑ j ∈ I, ∑ x ∈ U \ A j, E j x) := by
    calc
      _ = ∑ _ ∈ V, (1:ℝ) := by simp
      _ ≤ ∑ x ∈ V, t * (1 + ∑ j ∈ 𝒩            M, E j x) :=
        𝒦                 (fun x hx => hb x (𝓍.mp                hx).1)
      _ = t * (V.card + (∑ j ∈ 𝒩            (min J M), ∑ x ∈ V, E j x) +
          ∑ j ∈ I, ∑ x ∈ V, E j x) := by
        rw [← 𝒱             , 𝒷                     , 𝒽               (s := V),
          ← 𝕌                            _ (min_le_right J M), hI]
        simp [add_assoc]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ ht
        refine add_le_add (add_le_add (by exact_mod_cast 𝓌                   hV) ?_) ?_
        · exact 𝒦                 (fun j _ => 𝒪                                     hV (fun x _ _ => hn j x))
        · apply 𝒦                
          intro j hj
          apply 𝒪                                     _ (fun x _ _ => hn j x)
          intro x hx
          exact 𝓍.mpr                ⟨hV hx, fun h =>
            (𝓍.mp                hx).2 (𝓵.mpr                  ⟨j,hj,h⟩)⟩
  exact (show (B.card:ℝ) ≤ (∑ j ∈ I, ((A j).card:ℝ)) + V.card by exact_mod_cast hc).trans
    (add_le_add_right hv _)

end OMA.HT448
namespace OMA.HT448

private noncomputable def meanConst :=
  8 * 𝒜        4 * 𝒥        (Mertens.mertens2NatConst + 6 * 𝒥        2)
private noncomputable def rankinConst :=
  8 * 𝒥        2 * 𝒜        4 * 𝒥        (Mertens.mertens2NatConst + 6 * 𝒥        2)
private noncomputable def smallConst :=
  8 * 𝒜        4 * (2+2*𝒜        4*𝒥        ((2-(3/4:ℝ))*Mertens.mertens2NatConst)) *
    𝒥        ((2-(3/4:ℝ))*Mertens.mertens2NatConst) * 𝒥        (eta*𝒜        2)
private noncomputable def excConst :=
  𝒥        ((1/4)*Mertens.mertens2NatConst) * 𝒥        (delta*𝒜        2)

theorem small_scale_decay (X j : ℕ) :
    (∑ i ∈ 𝒩            X, smallScale X (scaleStart j) (scaleEdge j) (scaleEnd j) (5/4) (i+1)) ≤
      X * smallConst * 𝒥        (-(eta*𝒜        2))^j := by
  let Y := scaleStart j
  let Z := scaleEnd j
  let q := (3/4:ℝ)
  let b := (5/4:ℝ)
  let L := 𝒜        (𝒜        Y)
  let H := (2-q)*Mertens.mertens2NatConst
  let R := 2+2*𝒜        4*𝒥        H
  let G := 𝒜        (scaleEdge j)
  have hG : 0 < G := 𝒻            (edge_gt_one j)
  have h4 : 0 ≤ 𝒜        4 := 𝒰               (by norm_num)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hY := scale_floor_ge_two j
  have hZ : 2 ≤ Z := scale_floor_ge_two (j+1)
  have hlogZ : 0 < 𝒜        Z := 𝒻            (by exact_mod_cast (show 1 < Z by omega))
  have hYZ : Y ≤ Z := Nat.floor_le_floor (𝒸.mpr               (by
    rw [pow_succ]; have h := pow_pos (by norm_num : (0:ℝ) < 2) j; linarith))
  apply (small_scale_sum X Y Z (scaleEdge j) b q (edge_gt_one j) hY
    (𝔖            (𝒾               _)) (by norm_num [q]) (by norm_num [q])).trans
  have prodB := cutoff_product hY hYZ (q := q) (by norm_num [q]) (by norm_num [q])
  have hp' : (∏ l ∈ 𝒞            Z, (1 + (if l ≤ Y then q else 1)/l)) ≤
      (2 * G) * 𝒥        (-(1-q)*L) * 𝒥        H := by
    have he : 𝒥        (𝒜        (𝒜        Z) - (1-q)*𝒜        (𝒜        Y) + H) =
        𝒜        Z * 𝒥        (-(1-q)*L) * 𝒥        H := by
      rw [sub_eq_add_neg,𝓅           ,𝓅           ,𝓯            hlogZ,neg_mul]
    apply prodB.trans
    rw [he]
    gcongr
    exact (scale_logs j).1
  have hcoeff : 0 ≤ residualCoeff Y b q := by dsimp [residualCoeff]; positivity
  have hident : (𝒥        (-(b*L*𝒜        q)) * 𝒥        (-(1-q)*L)) *
      𝒥        (-(1-q)*L) = 𝒥        (-eta*L) := by
    rw [← 𝓅           ,← 𝓅           ]
    congr 1
    dsimp [eta,q,b]
    ring
  calc
    _ ≤ (((X:ℝ) * residualCoeff Y b q) * (4*𝒜        4/G)) *
        ((2*G) * 𝒥        (-(1-q)*L) * 𝒥        H) :=
      mul_le_mul_of_nonneg_left hp' (by positivity)
    _ = (X * (8*𝒜        4*R*𝒥        H)) * 𝒥        (-eta*L) := by
      rw [← hident]
      change (((X:ℝ) * ((𝒥        (-(b*L*𝒜        q)) * R) * 𝒥        (-(1-q)*L))) * _) * _ = _
      field_simp
      ring
    _ ≤ (X * (8*𝒜        4*R*𝒥        H)) * (𝒥        (eta*𝒜        2) * 𝒥        (-(eta*𝒜        2))^j) :=
      mul_le_mul_of_nonneg_left (scale_decay j (by have h := decay_exponents.2; change 0 ≤ (1/2:ℝ)+5/4*𝒜        (3/4); linarith)) (by positivity)
    _ = _ := by dsimp [smallConst,R,H,q]; ring

private noncomputable def actualScale (j n : ℕ) : ℝ :=
  if Squarefree n then scaleContribution (scaleEdge j) (scaleEnd j) n else 0

private theorem contribution_nonneg (y : ℝ) (Y n : ℕ) : 0 ≤ scaleContribution y Y n := by
  unfold scaleContribution
  exact 𝒿                 (fun _ _ => 𝒿                 (fun _ _ =>
    𝒿                 (fun _ _ => by split <;> positivity)))

private theorem actual_nonneg (j n : ℕ) : 0 ≤ actualScale j n := by
  unfold actualScale
  split
  · exact contribution_nonneg .. 
  · rfl

private theorem actual_mean (X j : ℕ) :
    (∑ i ∈ 𝒩            X, actualScale j (i+1)) ≤ X * meanConst := by
  apply le_trans _ (scale_mean_uniform X _ (edge_gt_one j) (scale_floor_ge_two (j+1)) (scale_logs j).1)
  exact 𝒦                 (fun i _ => by unfold actualScale; split <;> first | rfl | exact contribution_nonneg ..)

private theorem ordinary_mean (X j : ℕ) (hX : 0 < X) :
    (∑ i ∈ 𝒩            X \ exceptionalSet X j, actualScale j (i+1)) ≤
      X * smallConst * 𝒥        (-(eta*𝒜        2))^j +
      X * 𝒥        (-(𝒜        X / (2*2^j))) * rankinConst := by
  let y := scaleEdge j
  let Y := scaleEnd j
  let Y₀ := scaleStart j
  let S (i : ℕ) := smallScale X Y₀ y Y (5/4) (i+1)
  let T (i : ℕ) := largeScale X y Y (i+1)
  have hST (i : ℕ) : 0 ≤ S i + T i := by
    dsimp [S,T,smallScale,largeScale]
    apply add_nonneg <;> exact 𝒿                 (fun _ _ => 𝒿                 (fun _ _ =>
      𝒿                 (fun _ _ => by split <;> positivity)))
  have hin (i : ℕ) (hi : i ∈ 𝒩            X \ exceptionalSet X j) :
      actualScale j (i+1) ≤ S i + T i := by
    by_cases hs : Squarefree (i+1)
    · obtain ⟨hiX,hno⟩ := 𝓍.mp                hi
      have ho : (omegaLE Y₀ (i+1):ℝ) ≤ (5/4:ℝ)*𝒜        (𝒜        Y₀) :=
        le_of_not_gt (fun he => hno (𝒢.mpr                 ⟨hiX,he⟩))
      simp only [actualScale,if_pos hs,scaleContribution,S,T,smallScale,largeScale,← 𝒷                     ]
      apply 𝒦                
      intro D _
      apply 𝒦                
      intro A _
      apply 𝒦                
      intro p _
      simp only [hs, ho, and_self, and_true]
      by_cases h : (p*supportValue D)^2 ≤ X <;> simp [h,not_lt.mpr,lt_of_not_ge]
    · simpa only [actualScale,if_neg hs] using hST i
  have hsum := (𝒦                 hin).trans (𝒪                                    
    𝕓                   (fun i _ _ => hST i))
  rw [𝒷                     ] at hsum
  apply hsum.trans
  apply add_le_add (small_scale_decay X j)
  let h : ℝ := (2^j)⁻¹
  have hp : 0 < (2:ℝ)^j := by positivity
  have ht : h * 𝒜        Y ≤ 2 := by
    have hlog := (scale_logs j).1
    rw [scale_log] at hlog
    dsimp [h]
    rw [inv_mul_eq_div,div_le_iff₀ hp]
    exact hlog
  have hbig := large_scale_mean hX (scale_floor_ge_two (j+1)) (edge_gt_one j)
    (show 0 ≤ h by dsimp [h]; positivity) ht (scale_logs j).1
  have eq : 𝒜        X / (2*2^j) = h*𝒜        X/2 := by dsimp [h]; ring
  rw [eq]
  exact hbig

end OMA.HT448
namespace OMA.HT448

private theorem bad_energy {n : ℕ} {t : ℝ} (hb : n ∈ squareBad t) {M : ℕ}
    (hM : (n:ℝ) ≤ scaleEdge M) :
    1 ≤ t * (1 + ∑ j ∈ 𝒩            M, actualScale j n) := by
  obtain ⟨hs,ht⟩ := hb
  change (Erdos448.tauPlus n:ℝ) < t*n.divisors.card at ht
  have hT : 0 < (n.divisors.card:ℝ) := by
    exact_mod_cast 𝓭.mpr               ⟨1,𝓛.mpr                    hs.ne_zero⟩
  have hcol : (n.divisors.card:ℝ)^2 ≤ Erdos448.tauPlus n * (energy n:ℝ) := by
    exact_mod_cast energy_bound n
  have he := (energy_div_le_reducedSum hs).trans (reducedSum_scales hs hM)
  simp only [actualScale, if_pos hs]
  have ht0 : 0 < t := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h hT.le,𝒲               (α := ℝ) (Erdos448.tauPlus n)]
  apply le_trans _ (mul_le_mul_of_nonneg_left he ht0.le)
  rw [← mul_div_assoc,le_div_iff₀ hT,one_mul]
  apply (mul_le_mul_iff_left₀ hT).mp
  have h := mul_le_mul_of_nonneg_right ht.le (𝒲               (α := ℝ) (energy n))
  nlinarith only [hcol,h]

open scoped Classical in
private theorem squareBad_count_eq (t : ℝ) (X : ℕ) :
    (initialSegment (squareBad t) X).card =
      ((𝒩            X).filter (fun i => i+1 ∈ squareBad t)).card := by
  classical
  let S := (𝒩            X).filter (fun i => i+1 ∈ squareBad t)
  have e : initialSegment (squareBad t) X = S.image (·+1) := by
    ext n
    simp only [initialSegment,𝒢                ,𝓀             ,𝓊               ,S,𝓉               ]
    constructor
    · rintro ⟨⟨hn,hX⟩,h⟩
      refine ⟨n-1,⟨by omega,?_⟩,by omega⟩
      simpa [𝔦                  hn] using h
    · rintro ⟨i,⟨hi,h⟩,rfl⟩
      exact ⟨⟨by omega,by omega⟩,h⟩
  rw [e,𝕪                              _ (fun _ _ h => Nat.add_right_cancel h)]

theorem squarefree_finite : ∃ C ≥ (0:ℝ), ∀ t : ℝ, 0 < t → t ≤ 1/2 →
    ∀ X : ℕ, ((initialSegment (squareBad t) X).card:ℝ) ≤ X * (C * (t * 𝒜        (2/t))) := by
  classical
  let d := delta * 𝒜        2
  let a := 𝒥        (-d)
  let b := 𝒥        (-(eta * 𝒜        2))
  let r := 𝒥        (-(1/2:ℝ))
  have h2 := 𝒻            (by norm_num : (1:ℝ) < 2)
  have hd : 0 < d := mul_pos decay_exponents.1 h2
  have heta : 0 < eta := by change 0 < (1/2:ℝ)+5/4*𝒜        (3/4); linarith [decay_exponents.2]
  have ha : a < 1 := 𝓠.mpr                   (neg_neg_of_pos hd)
  have hb : b < 1 := 𝓠.mpr                   (neg_neg_of_pos (mul_pos heta h2))
  have hr : r < 1 := 𝓠.mpr                   (by norm_num)
  have ha0 : 0 ≤ a := 𝒾               _
  have hb0 : 0 ≤ b := 𝒾               _
  have h4 := 𝒰               (by norm_num : (1:ℝ) ≤ 4)
  have hu : 0 ≤ meanConst := by dsimp [meanConst]; positivity
  have hv : 0 ≤ smallConst := by dsimp [smallConst]; positivity
  have hw : 0 ≤ rankinConst := by dsimp [rankinConst]; positivity
  have hx : 0 ≤ excConst := by dsimp [excConst]; positivity
  have ha' : 0 < 1-a := sub_pos.mpr ha
  have hb' : 0 < 1-b := sub_pos.mpr hb
  have hr' : 0 < 1-r := sub_pos.mpr hr
  let F := excConst * (1-a)⁻¹ + 1 + meanConst + smallConst * (1-b)⁻¹ + rankinConst * (1-r)⁻¹
  have hF : 0 ≤ F := by dsimp [F]; positivity
  refine ⟨2*F+meanConst/d,by positivity,?_⟩
  intro t ht ht1 X
  rw [squareBad_count_eq]
  by_cases hX : X = 0
  · subst X; simp
  have hX0 : 0 < X := 𝓂                  hX
  obtain ⟨M,hM,hactive⟩ := active_scales X
  obtain ⟨J,hJ,hJ'⟩ := choose_cutoff ht ht1 hd
  let I := 𝓫          J M
  let E (j i : ℕ) := actualScale j (i+1)
  let B := (𝒩            X).filter (fun i => i+1 ∈ squareBad t)
  have point (i : ℕ) (hi : i ∈ B) : 1 ≤ t * (1 + ∑ j ∈ 𝒩            M, E j i) :=
    bad_energy (𝒢.mp                 hi).2 ((show ((i+1:ℕ):ℝ) ≤ X by exact_mod_cast
      (𝓉.mp                (𝒢.mp                 hi).1)).trans hM)
  have hmark := finite_markov (𝒩            X) B (𝔑                    ..) E
    (exceptionalSet X) J M ht.le (fun j i => actual_nonneg j (i+1)) point
  have hexc : (∑ j ∈ I, ((exceptionalSet X j).card:ℝ)) ≤
      X * excConst * (t * (1-a)⁻¹) := by
    apply (𝒦                 (fun j (_ : j ∈ I) => exceptional_scale_decay X j)).trans
    change (∑ j ∈ I, ((X:ℝ)*excConst)*a^j) ≤ _
    rw [← 𝒱             ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (finite_geom_tail ha0 ha J M).trans (mul_le_mul_of_nonneg_right hJ (by positivity))
  have hearly : (∑ j ∈ 𝒩            (min J M), ∑ i ∈ 𝒩            X, E j i) ≤ J*(X*meanConst) := by
    apply (𝒦                 (fun j (_ : j ∈ 𝒩            (min J M)) => actual_mean X j)).trans
    simp only [𝓈               ,𝔣                ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left J M) (by positivity)
  let err (j : ℕ) := 𝒥        (-(𝒜        X / (2*2^j)))
  have herr : (∑ j ∈ I, err j) ≤ (1-r)⁻¹ := by
    apply (𝒪                                     (show I ⊆ 𝒩            M from fun j hj =>
      𝓉.mpr                (𝔯.mp              hj).2) (fun j _ _ => 𝒾               _)).trans
    cases M with
    | zero => simpa using (inv_nonneg.mpr hr'.le)
    | succ m => exact finite_rankin_sum (hactive m rfl)
  have hlate : (∑ j ∈ I, ∑ i ∈ 𝒩            X \ exceptionalSet X j, E j i) ≤
      X*smallConst*(1-b)⁻¹ + (X*rankinConst)*(1-r)⁻¹ := by
    apply (𝒦                 (fun j (_ : j ∈ I) => ordinary_mean X j hX0)).trans
    change (∑ j ∈ I, (X*smallConst*b^j + X*err j*rankinConst)) ≤ _
    simp_rw [mul_right_comm (X:ℝ) (err _) rankinConst]
    rw [𝒷                     ,← 𝒱             ,← 𝒱             ]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) (mul_le_mul_of_nonneg_left herr (by positivity))
    exact (𝒪                                     (show I ⊆ 𝒩            M from
      fun _ h => 𝓉.mpr                (𝔯.mp              h).2) (fun j _ _ => pow_nonneg hb0 j)).trans (finite_geom hb0 hb M)
  rw [𝔣                ] at hmark
  apply hmark.trans
  apply (add_le_add hexc (mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right hearly (X:ℝ)) hlate) ht.le)).trans
  have hlog := 𝓺            (by norm_num : (2:ℝ) ≠ 0) ht.ne'
  have hL : 1/2 ≤ 𝒜        (2/t) := by
    have h := 𝒳               (by norm_num : (0:ℝ)<2) (show 2 ≤ 2/t by rw [le_div_iff₀ ht]; linarith)
    linarith [𝓶                 ]
  have hL' : 𝒜        (1/t) ≤ 𝒜        (2/t) := by rw [one_div,𝓹           ,hlog]; linarith
  calc
    _ ≤ X*t*(F + meanConst/d*𝒜        (1/t)) := by
      apply le_trans (b := X*excConst*(t*(1-a)⁻¹) + t*
        (X+(𝒜        (1/t)/d+1)*(X*meanConst)+(X*smallConst*(1-b)⁻¹+(X*rankinConst)*(1-r)⁻¹))) _ ?_
      · gcongr
      · apply le_of_eq
        dsimp [F]
        ring
    _ ≤ X*t*((2*F+meanConst/d)*𝒜        (2/t)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_left hL hF, mul_le_mul_of_nonneg_left hL' (div_nonneg hu hd.le)]
    _ = _ := by ring

end OMA.HT448

theorem parent_main : OMA.R_Erdos448_erdos_448_variants_erdos_tenenbaum_R1.H2 := by
  intro η hη
  have hO := OMA.HT448.of_squarefree_finite OMA.HT448.squarefree_finite
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨K, hK⟩ := hO
  set K' := max K 1
  have hK' : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK_le : K ≤ K' := le_max_left _ _
  refine ⟨K' * ((2 : ℝ) ^ η / η), by positivity, ?_⟩
  have hpos : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
  have hlt1 : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hK, hpos, hlt1] with ε hbound hε0 hε1
  have h2ε : (1 : ℝ) ≤ 2 / ε := by
    rw [one_le_div hε0]
    linarith
  have hlog_nn : 0 ≤ 𝒜        (2 / ε) := 𝒰               h2ε
  have hrhs_nn : 0 ≤ ε * 𝒜        (2 / ε) := mul_nonneg hε0.le hlog_nn
  have hd_le : ({n : ℕ | (Erdos448.tauPlus n : ℝ) < ε * (n.divisors.card : ℝ)}).upperDensity
      ≤ K' * (ε * 𝒜        (2 / ε)) := by
    have h1 := le_trans (le_abs_self _) (by simpa [𝓚               , abs_of_nonneg hε0.le, abs_of_nonneg hlog_nn] using hbound)
    exact h1.trans (mul_le_mul_of_nonneg_right hK_le hrhs_nn)
  have hlog_rpow : 𝒜        (2 / ε) ≤ (2 / ε) ^ η / η :=
    𝔘                    (by positivity) hη
  have hpow : ε * ((2 / ε) ^ η / η) = ((2 : ℝ) ^ η / η) * ε ^ (1 - η) := by
    rw [𝖊             (by norm_num) hε0.le, 𝕵             hε0, 𝕶            ]
    have hεη : (ε ^ η) ≠ 0 := (𝓱                    hε0 η).ne'
    field_simp [hεη]
  calc ({n : ℕ | (Erdos448.tauPlus n : ℝ) < ε * (n.divisors.card : ℝ)}).upperDensity
      ≤ K' * (ε * 𝒜        (2 / ε)) := hd_le
    _ ≤ K' * (ε * ((2 / ε) ^ η / η)) := by
        gcongr
    _ = K' * ((2 : ℝ) ^ η / η) * ε ^ (1 - η) := by
        rw [hpow]; ring

theorem OMA.solution : OMA.R_Erdos448_erdos_448_variants_erdos_tenenbaum_R1_H2_R1.H1 := by
  intro s hs0 hs1
  obtain ⟨C, hC, hev⟩ := parent_main (1 - s) (by linarith)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  have hδs : 0 < δ ^ s := 𝓱                    hδ s
  refine ⟨C + (δ ^ s)⁻¹, by positivity, ?_⟩
  intro t ht
  have hts : 0 ≤ t ^ s := 𝓽                ht.le s
  have hsub : {m : ℕ | Squarefree m ∧ (Erdos448.tauPlus m : ℝ) < t * m.divisors.card} ⊆
      {n : ℕ | (Erdos448.tauPlus n : ℝ) < t * (n.divisors.card : ℝ)} := fun m hm => hm.2
  rcases lt_or_ge t δ with htδ | htδ
  · have hdist : dist t 0 < δ := by
      rw [𝖋           , sub_zero, abs_of_pos ht]
      exact htδ
    have hb := hball hdist (show t ∈ Set.Ioi (0:ℝ) from ht)
    rw [show 1 - (1 - s) = s by ring] at hb
    calc _ ≤ _ := OMA.HT448.upperMono hsub
      _ ≤ C * t ^ s := hb
      _ ≤ (C + (δ ^ s)⁻¹) * t ^ s := by
        apply mul_le_mul_of_nonneg_right _ hts
        have := inv_pos.mpr hδs
        linarith
  · have hle : δ ^ s ≤ t ^ s := 𝕷                 hδ.le htδ hs0.le
    calc _ ≤ (1 : ℝ) := OMA.HT448.density_le_one _
      _ = (δ ^ s)⁻¹ * δ ^ s := (inv_mul_cancel₀ hδs.ne').symm
      _ ≤ (δ ^ s)⁻¹ * t ^ s := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hδs).le
      _ ≤ (C + (δ ^ s)⁻¹) * t ^ s := by
        apply mul_le_mul_of_nonneg_right _ hts
        linarith
