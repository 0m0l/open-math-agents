import FormalConjectures.ErdosProblems.«239»
import Mathlib
open ArithmeticFunction renaming vonMangoldt_nonneg → 𝒞,mul_apply → 𝒩,LSeriesSummable_mul → 𝓀,intCoe_apply → 𝓆,moebius → 𝓎,zeta → 𝓐,zeta_apply_ne → 𝓛,LSeries_mul' → 𝓠,map_zero → 𝓥,vonMangoldt_sum → 𝔡,vonMangoldt_mul_zeta → 𝔢,vonMangoldt_apply_prime → 𝔣,moebius_apply_prime_pow → 𝔤,moebius_apply_prime → 𝔥,moebius_apply_one → 𝔦,log_apply → 𝔧,isMultiplicative_moebius → 𝔨,coe_mul_zeta_apply → 𝔩,coe_moebius_mul_coe_zeta → 𝔪
open ArithmeticFunction.IsMultiplicative renaming iff_ne_zero → 𝒷,eq_iff_eq_on_prime_powers → 𝓮
open Complex renaming norm_exp_ofReal_mul_I → 𝒱,exp → 𝒲,norm_real → 𝒳,ofReal_natCast → 𝒴,ofReal_mul → 𝒵,ofReal_div → 𝓉,ofReal_re → 𝓋,exp_add → 𝓑,ofReal_one → 𝓖,ofReal_add → 𝓗,log → 𝓘,abs_re_le_norm → 𝓜,ofReal_neg → 𝓪,norm_exp → 𝓭,exp_ofReal_mul_I_re → 𝓳,cpow_def_of_ne_zero → 𝓴,mul_re → 𝓷,continuous_ofReal → 𝓸,ofReal_zero → 𝔁,natCast_log → 𝔂,conj_ofReal → 𝔃,re_le_norm → 𝔇,ofReal_sum → 𝔈,ofReal_sub → 𝔉,ofReal_inv → 𝔊,ofReal_exp → 𝔍,ofReal_im → 𝔑,hasSum_re → 𝔒,one_re → 𝔜,neg_re → 𝔞,summable_log_one_add_of_summable → 𝕁,sub_re → 𝕂,sq_norm → 𝕃,re_sum → 𝕄,re_add_im → 𝕆,re → 𝕊,ofReal_cpow → 𝕌,ofRealCLM → 𝕍,norm_natCast_cpow_of_pos → 𝕎,norm_log_one_add_sub_self_le → 𝕏,norm_I → 𝕐,mul_im → 𝕒,mul_conj → 𝕓,im → 𝕔,ext → 𝕕,exp_zero → 𝕖,exp_re → 𝕗,exp_conj → 𝕘,cpow_neg → 𝕙,conj_I → 𝕚,add_re → 𝕛,abs_im_le_norm → 𝕜
open Filter.Eventually renaming of_forall → 𝒻
open Finset renaming prod_le_prod → 𝓧,range → 𝓬,sum_congr → 𝓰,sum_range_succ' → 𝓽,mem_range → 𝔘,sum_mul → 𝔟,sum_range_succ → 𝕝,sum_le_sum_of_subset_of_nonneg → 𝕞,sum_eq_zero → 𝕟,sum_apply → 𝕠,subset_biUnion_of_mem → 𝕡,prod_le_one → 𝕢,mul_sum → 𝕣,abs_sum_le_sum_abs → 𝕤,abs_prod → 𝕥,Icc → 𝕦
open Function renaming comp_def → 𝓊,Injective → 𝕀
open Int renaming floor_mono → 𝓨,lt_floor_add_one → 𝓩,floor_le → 𝓱,card_Icc_of_le → 𝔛,floor_nonneg → 𝔭
open Nat renaming cast_pos → 𝒪,cast_nonneg → 𝒰,pos_of_ne_zero → 𝒶,one_le_iff_ne_zero → 𝒹,lt_succ_of_le → 𝒿,cast_ne_zero → 𝓁,prime_of_mem_primeFactors → 𝓂,sum_divisorsAntidiagonal → 𝓅,two_le_of_mem_primesLE → 𝓇,mem_primesLE → 𝓈,prod_factorization_pow_eq_self → 𝓌,le_of_dvd → 𝓒,eq_zero_or_pos → 𝓙,prime_of_mem_primesLE → 𝓚,cast_div_le → 𝓦,mem_divisors → 𝓵,le_floor_iff → 𝓶,mem_divisorsAntidiagonal → 𝓹,mem_smoothNumbers_of_lt → 𝓺,sum_divisors_prime_pow → 𝓼,cast_mul → 𝔄,cast_add → 𝔅,le_div_iff_mul_le → 𝔏,factorization_mul → 𝔐,floor_div_eq_div → 𝔔,mul_div_cancel' → 𝔖,mem_primesBelow → 𝔗,mul_div_cancel → 𝔚,div_eq_of_lt → 𝔬,lt_succ_iff → 𝔮,ne_of_gt → 𝔵,cast_one → 𝔶,abs_cast → 𝔷,div_pos → 𝔸
open Nat.Primes renaming summable_rpow → 𝓲
open Real renaming log → 𝒜,exp → 𝒢,cos → 𝒦,norm_eq_abs → 𝒬,log_nonneg → 𝒯,exp_log → 𝒸,log_pos → 𝒽,exp_le_exp → 𝒾,log_le_log → 𝓃,tendsto_log_atTop → 𝓏,norm_of_nonneg → 𝓔,exp_nonneg → 𝓢,cos_le_one → 𝓣,add_one_le_exp → 𝓫,exp_neg → 𝓯,log_mul → 𝓾,exp_sum → 𝓿,exp_add → 𝔀,sin → 𝔎,exp_le_one_iff → 𝔓,contDiff_exp → 𝔙,exp_lt_exp → 𝔫,cos_zero → 𝔯,log_div → 𝔰,exp_sub → 𝔱,exp_pos → 𝔲,dist_eq → 𝔳,cos_neg → 𝔴,summable_one_div_nat_pow → 𝕧,summable_one_div_int_pow → 𝕨,sin_zero → 𝕩,rpow_two → 𝕪,rpow_neg → 𝕫,rpow_def_of_pos → 𝕬,prod_one_add_le_exp_sum → 𝕭,pi_pos → 𝕮,one_sub_inv_le_log_of_pos → 𝕯,neg_one_le_cos → 𝕰,log_pos_iff → 𝕱,log_le_sub_one_of_pos → 𝕲,hasDerivAt_sin → 𝕳,hasDerivAt_cos → 𝕴,fourierInv_eq' → 𝕵,abs_cos_le_one → 𝕶
open Set renaming indicator_of_notMem → 𝓍,indicator_of_mem → 𝓓,mem_iUnion → 𝓻,InjOn → 𝔹


/-! # A mean value for sign-valued multiplicative functions

Wirsing proved this theorem in 1967. This file assembles the project's
formalizations of the summable prime case, the compactness step, the uniform
Halász estimate and the divergence of the nonconstant twists. They are the
merged proofs of H1, H2.R1.H1, H2.R1.H2 and H3 under the first reduction of
Problem 239. The divisor-mean argument and the doubled-phase inequality
come from reduction #4089. The final theorem applies these results directly.
-/

section

/-! Möbius inversion: `g = f * μ` is multiplicative with `|g p| = 1 - f p` and `|g (p^k)| ≤ 2`,
so `|g d| / d` is multiplicative with local factors at most `1 + (1 - f p) / p + 4 / p^2`.
The Euler product over smooth numbers bounds every partial sum of `|g d| / d` by
`exp (∑ p, ((1 - f p) / p + 4 / p^2))`, which is finite by hypothesis. -/

namespace O2E239H1
open ArithmeticFunction Finset

/-- `f` as an arithmetic function (value `0` at `0`). -/
noncomputable def Fa (f : ℕ → ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else f n, if_pos rfl⟩

lemma Fa_apply (f : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) : Fa f n = f n := by
  show (if n = 0 then (0:ℝ) else f n) = f n
  exact if_neg hn

lemma Fa_mult (f : ℕ → ℝ) (hmul : ∀ m n, m.Coprime n → f (m*n) = f m * f n) (h1 : f 1 = 1) :
    (Fa f).IsMultiplicative := by
  refine ⟨by rw [Fa_apply f one_ne_zero, h1], ?_⟩
  intro m n hmn
  rcases 𝓙                  m with rfl | hm
  · rw [zero_mul, 𝓥                          , zero_mul]
  rcases 𝓙                  n with rfl | hn
  · rw [mul_zero, 𝓥                          , mul_zero]
  rw [Fa_apply f (Nat.mul_ne_zero hm.ne' hn.ne'), Fa_apply f hm.ne', Fa_apply f hn.ne',
    hmul m n hmn]

/-- The Möbius transform of `f`. -/
noncomputable def G (f : ℕ → ℝ) : ArithmeticFunction ℝ :=
  Fa f * (𝓎                          : ArithmeticFunction ℝ)

lemma G_prime_pow (f : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    G f (p ^ (j + 1)) = Fa f (p ^ (j + 1)) - Fa f (p ^ j) := by
  rw [G, mul_comm, 𝒩                           ,
    𝓅                            (fun a b => (𝓎                          : ArithmeticFunction ℝ) a * Fa f b),
    𝓼                          hp, 𝓽                     , 𝓽                     ]
  have hz : ∀ x ∈ range j, (𝓎                          : ArithmeticFunction ℝ) (p ^ (x + 1 + 1)) *
      Fa f (p ^ (j + 1) / p ^ (x + 1 + 1)) = 0 := by
    intro x _
    rw [𝓆                              , 𝔤                                          hp (by omega)]
    simp
  rw [𝕟                  hz, 𝓆                              , 𝓆                              ,
    zero_add, pow_zero, pow_one, 𝔥                                      hp,
    𝔦                                   , Nat.div_one, pow_succ, 𝔚                  _ hp.pos]
  push_cast
  ring

lemma G_mult (f : ℕ → ℝ) (hmul : ∀ m n, m.Coprime n → f (m*n) = f m * f n) (h1 : f 1 = 1) :
    (G f).IsMultiplicative :=
  (Fa_mult f hmul h1).mul 𝔨.intCast                                          

lemma G_inv (f : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) : f n = ∑ d ∈ n.divisors, G f d := by
  have h : G f * (𝓐                       : ArithmeticFunction ℝ) = Fa f := by
    rw [G, mul_assoc, 𝔪                                          , mul_one]
  rw [← 𝔩                                    , h, Fa_apply f (by omega)]

lemma G_le_two (f : ℕ → ℝ) (hpm : ∀ n ≥ 1, f n = 1 ∨ f n = -1)
    (hmul : ∀ m n, m.Coprime n → f (m*n) = f m * f n) (h1 : f 1 = 1) {p : ℕ}
    (hp : p.Prime) (k : ℕ) : |G f (p ^ k)| ≤ 2 := by
  have hb : ∀ n, |Fa f n| ≤ 1 := by
    intro n
    rcases 𝓙                  n with rfl | hn
    · simp
    · rw [Fa_apply f hn.ne']
      rcases hpm n hn with h | h <;> simp [h]
  rcases k with _ | j
  · have : G f 1 = 1 := (G_mult f hmul h1).map_one
    simp [this]
  · rw [G_prime_pow f hp j]
    calc |Fa f (p ^ (j + 1)) - Fa f (p ^ j)| ≤ |Fa f (p ^ (j + 1))| + |Fa f (p ^ j)| := abs_sub _ _
      _ ≤ 2 := by linarith [hb (p ^ (j + 1)), hb (p ^ j)]


/-- `|G f d| / d`. -/
noncomputable def H (f : ℕ → ℝ) (d : ℕ) : ℝ := |G f d| / d

lemma H_nonneg (f : ℕ → ℝ) (d : ℕ) : 0 ≤ H f d := div_nonneg (abs_nonneg _) (𝒰               _)

section
variable (f : ℕ → ℝ) (hpm : ∀ n ≥ 1, f n = 1 ∨ f n = -1)
  (hmul : ∀ m n, m.Coprime n → f (m*n) = f m * f n) (h1 : f 1 = 1)
include hmul h1

lemma H_one : H f 1 = 1 := by simp [H, (G_mult f hmul h1).map_one]

lemma H_mul {m n : ℕ} (hmn : m.Coprime n) : H f (m * n) = H f m * H f n := by
  simp only [H, (G_mult f hmul h1).map_mul_of_coprime hmn, abs_mul, 𝔄           ]
  rw [mul_div_mul_comm]

include hpm

lemma H_pp_le {p : ℕ} (hp : p.Prime) (k : ℕ) : H f (p ^ k) ≤ 2 * (1 / (p:ℝ)) ^ k := by
  unfold H
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hpos : (0:ℝ) < (p:ℝ) ^ k := pow_pos hp0 k
  rw [Nat.cast_pow, div_le_iff₀ hpos, one_div, inv_pow, mul_assoc, inv_mul_cancel₀ hpos.ne',
    mul_one]
  exact G_le_two f hpm hmul h1 hp k

lemma H_summ {p : ℕ} (hp : p.Prime) : Summable (fun k : ℕ => ‖H f (p ^ k)‖) := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hr : 1 / (p:ℝ) < 1 := by rw [div_lt_one (by linarith)]; exact hp1
  have hg : Summable (fun k : ℕ => 2 * (1 / (p:ℝ)) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) hr).mul_left 2
  refine hg.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
  rw [𝓔                   (H_nonneg f _)]
  exact H_pp_le f hpm hmul h1 hp k

omit hmul in
lemma H_p {p : ℕ} (hp : p.Prime) : H f (p ^ (0 + 1)) = (1 - f p) / p := by
  have hg : G f (p ^ (0 + 1)) = f p - 1 := by
    rw [G_prime_pow f hp 0, pow_one, pow_zero, Fa_apply f hp.ne_zero, Fa_apply f one_ne_zero, h1]
  unfold H
  rw [hg, zero_add, pow_one]
  congr 1
  rcases hpm p hp.one_lt.le with h | h
  · rw [h]; norm_num
  · rw [h]; norm_num

lemma tail_le {p : ℕ} (hp : p.Prime) (hs2 : Summable (fun k => H f (p ^ (k + 1 + 1)))) :
    ∑' k, H f (p ^ (k + 1 + 1)) ≤ 4 / (p:ℝ) ^ 2 := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hr0 : 0 < 1 / (p:ℝ) := by positivity
  have hrh : 1 / (p:ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  have hr1 : 1 / (p:ℝ) < 1 := by linarith
  have hgs : Summable (fun k : ℕ => 2 * (1 / (p:ℝ)) ^ 2 * (1 / (p:ℝ)) ^ k) :=
    (summable_geometric_of_lt_one hr0.le hr1).mul_left _
  have htail : ∑' k, H f (p ^ (k + 1 + 1)) ≤ ∑' k : ℕ, 2 * (1 / (p:ℝ)) ^ 2 * (1 / (p:ℝ)) ^ k := by
    refine hs2.tsum_le_tsum (fun k => ?_) hgs
    calc H f (p ^ (k + 1 + 1)) ≤ 2 * (1 / (p:ℝ)) ^ (k + 1 + 1) := H_pp_le f hpm hmul h1 hp _
      _ = 2 * (1 / (p:ℝ)) ^ 2 * (1 / (p:ℝ)) ^ k := by ring
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1] at htail
  refine htail.trans ?_
  generalize hr : 1 / (p:ℝ) = r at hr0 hrh hr1
  have h4 : 4 / (p:ℝ) ^ 2 = 4 * r ^ 2 := by rw [← hr]; ring
  rw [h4]
  have h1r : 0 < 1 - r := by linarith
  have hinv : (1 - r)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ h1r (by norm_num)]; linarith
  have hr2 : 0 ≤ 2 * r ^ 2 := by positivity
  calc 2 * r ^ 2 * (1 - r)⁻¹ ≤ 2 * r ^ 2 * 2 := mul_le_mul_of_nonneg_left hinv hr2
    _ = 4 * r ^ 2 := by ring

lemma local_le {p : ℕ} (hp : p.Prime) :
    ∑' k, H f (p ^ k) ≤ 1 + ((1 - f p) / p + 4 / (p:ℝ) ^ 2) := by
  have hs : Summable (fun k => H f (p ^ k)) := (H_summ f hpm hmul h1 hp).of_norm
  have hs1 : Summable (fun k => H f (p ^ (k + 1))) :=
    (summable_nat_add_iff (f := fun k => H f (p ^ k)) 1).mpr hs
  have hs2 : Summable (fun k => H f (p ^ (k + 1 + 1))) :=
    (summable_nat_add_iff (f := fun k => H f (p ^ (k + 1))) 1).mpr hs1
  rw [hs.tsum_eq_zero_add, hs1.tsum_eq_zero_add]
  have e0 : H f (p ^ 0) = 1 := by rw [pow_zero]; exact H_one f hmul h1
  rw [e0, H_p f hpm h1 hp]
  linarith [tail_le f hpm hmul h1 hp hs2]
end

theorem main_H1 : ∀ f : ℕ → ℝ, (∀ n ≥ 1, f n = 1 ∨ f n = -1) →
    (∀ m n, m.Coprime n → f (m*n) = f m * f n) → f 1 = 1 →
    Summable (fun p : Nat.Primes => (1 - f p) / (p.val : ℝ)) →
    ∃ g : ℕ → ℝ, Summable (fun d : ℕ => |g d| / d) ∧
      ∀ n ≥ 1, f n = ∑ d ∈ n.divisors, g d := by
  intro f hpm hmul h1 hsum
  refine ⟨G f, ?_, fun n hn => G_inv f hn⟩
  change Summable (fun d => H f d)
  have hle1 : ∀ n ≥ 1, f n ≤ 1 := fun n hn => by rcases hpm n hn with h | h <;> norm_num [h]
  let b : ℕ → ℝ := fun n => if n.Prime then (1 - f n) / n + 4 / (n:ℝ) ^ 2 else 0
  have hb0 : ∀ n, 0 ≤ b n := by
    intro n
    by_cases hn : n.Prime
    · simp only [b, if_pos hn]
      have := hle1 n hn.one_lt.le
      have : 0 ≤ (1 - f n) / n := div_nonneg (by linarith) (𝒰               _)
      positivity
    · simp only [b, if_neg hn, le_refl]
  have hA : Summable (({p | p.Prime} : Set ℕ).indicator (fun n : ℕ => (1 - f n) / (n:ℝ))) :=
    summable_subtype_iff_indicator.mp hsum
  have hC : Summable (fun n : ℕ => 4 / (n:ℝ) ^ 2) := by
    have := (𝕧                             (p := 2)).mpr one_lt_two
    exact (this.mul_left 4).congr (fun n => by ring)
  have hbs : Summable b := by
    refine (hA.add hC).of_nonneg_of_le hb0 (fun n => ?_)
    by_cases hn : n.Prime
    · simp only [b, if_pos hn]
      rw [𝓓                    (show n ∈ {p : ℕ | p.Prime} from hn)]
    · simp only [b, if_neg hn, 𝓍                       (show n ∉ {p : ℕ | p.Prime} from hn),
        zero_add]
      positivity
  apply summable_of_sum_range_le (H_nonneg f) (c := 𝒢        (∑' n, b n))
  intro N
  obtain ⟨_, hhas⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (H_one f hmul h1) (fun hmn => H_mul f hmul h1 hmn) (fun hp => H_summ f hpm hmul h1 hp) N
  have hhas' := (hasSum_subtype_iff_indicator (f := H f) (s := N.smoothNumbers)).mp hhas
  have hA1 : ∑ d ∈ range N, H f d ≤ ∏ p ∈ N.primesBelow, ∑' n, H f (p ^ n) := by
    calc ∑ d ∈ range N, H f d = ∑ d ∈ range N, (N.smoothNumbers).indicator (H f) d := by
          apply sum_congr rfl
          intro d hd
          rcases 𝓙                  d with rfl | hd0
          · rw [𝓍                       (by simp [Nat.mem_smoothNumbers])]
            simp [H]
          · rw [𝓓                    (𝓺                           hd0 (mem_range.mp hd))]
      _ ≤ _ := sum_le_hasSum _ (fun i _ => Set.indicator_nonneg (fun j _ => H_nonneg f j) i) hhas'
  have hA2 : ∏ p ∈ N.primesBelow, ∑' n, H f (p ^ n) ≤ 𝒢        (∑' n, b n) := by
    calc ∏ p ∈ N.primesBelow, ∑' n, H f (p ^ n) ≤ ∏ p ∈ N.primesBelow, 𝒢        (b p) := by
          apply prod_le_prod (fun p _ => tsum_nonneg (fun n => H_nonneg f _))
          intro p hp
          have hpr := Nat.prime_of_mem_primesBelow hp
          calc ∑' n, H f (p ^ n) ≤ 1 + ((1 - f p) / p + 4 / (p:ℝ) ^ 2) :=
                local_le f hpm hmul h1 hpr
            _ ≤ 𝒢        (b p) := by
                simp only [b, if_pos hpr]
                linarith [𝓫                   ((1 - f p) / p + 4 / (p:ℝ) ^ 2)]
      _ = 𝒢        (∑ p ∈ N.primesBelow, b p) := (𝓿            _ _).symm
      _ ≤ 𝒢        (∑' n, b n) := 𝒾.mpr               (hbs.sum_le_tsum _ (fun i _ => hb0 i))
  linarith

end O2E239H1

end

section

/-!
# Compactness: pointwise divergence of a nonnegative prime series gives a common finite sum

For each `t` the series `∑_p (1 - f p * cos (t * log p)) / p` has nonnegative terms and is not
summable, so some finite partial sum exceeds `B`. That partial sum is continuous in `t`, hence
exceeds `B` on a neighbourhood of `t`. Finitely many neighbourhoods cover `[-T, T]`, and the union
of the corresponding finite sets of primes works for every `t` in the interval.
-/

namespace Erdos239CompactStep

open Finset Filter Real
open scoped Topology

theorem compact_step : ∀ f : ℕ → ℝ, (∀ n ≥ 1, |f n| ≤ 1) →
    (∀ t : ℝ, ¬ Summable (fun p : Nat.Primes =>
      (1 - f p * cos (t * log p.val)) / p.val)) →
    ∀ T B : ℝ, ∃ S : Finset Nat.Primes, ∀ t ∈ Set.Icc (-T) T,
      B < ∑ p ∈ S, (1 - f p * cos (t * log p.val)) / p.val := by
  intro f hf hdiv T B
  have hnn : ∀ (t : ℝ) (p : Nat.Primes),
      0 ≤ (1 - f p * cos (t * log p.val)) / p.val := by
    intro t p
    have hp : (0 : ℝ) < p.val := by exact_mod_cast p.prop.pos
    have h1 : |f p| ≤ 1 := hf p p.prop.one_le
    have h2 : |cos (t * log p.val)| ≤ 1 := abs_cos_le_one _
    have h3 : f p * cos (t * log p.val) ≤ 1 :=
      calc f p * cos (t * log p.val) ≤ |f p * cos (t * log p.val)| := le_abs_self _
        _ = |f p| * |cos (t * log p.val)| := abs_mul _ _
        _ ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    exact div_nonneg (sub_nonneg.mpr h3) hp.le
  have hpt : ∀ t : ℝ, ∃ S : Finset Nat.Primes,
      B < ∑ p ∈ S, (1 - f p * cos (t * log p.val)) / p.val := by
    intro t
    by_contra hcon
    exact hdiv t (summable_of_sum_le (fun p => hnn t p)
      (fun S => not_lt.mp (fun h => hcon ⟨S, h⟩)))
  choose S hS using hpt
  have hopen : ∀ t : ℝ,
      IsOpen {s : ℝ | B < ∑ p ∈ S t, (1 - f p * cos (s * log p.val)) / p.val} := by
    intro t
    exact isOpen_lt continuous_const (continuous_finsetSum _ (fun p _ => by fun_prop))
  obtain ⟨F, hF⟩ := (isCompact_Icc (a := -T) (b := T)).elim_finite_subcover
    (fun t : ℝ => {s : ℝ | B < ∑ p ∈ S t, (1 - f p * cos (s * log p.val)) / p.val}) hopen
    (fun s _ => 𝓻.mpr              ⟨s, hS s⟩)
  refine ⟨F.biUnion S, fun t ht => ?_⟩
  obtain ⟨u, hu⟩ := 𝓻.mp              (hF ht)
  obtain ⟨huF, hut⟩ := 𝓻.mp              hu
  exact lt_of_lt_of_le hut (𝕞                                    
    (𝕡                            S huF) (fun p _ _ => hnn t p))

end Erdos239CompactStep

end

section

/-!
# The uniform-distance Halász mean-value estimate for bounded real multiplicative functions

The proof first removes the summable prime-power correction. For the completely
multiplicative core it combines two arithmetic log-weight expansions with smooth
Fourier inversion, unit-band mean-square estimates, and Euler product decay.
The cutoff is then removed via its discrete error estimate.

The analytic structure is inspired by Granville, Harper and Soundararajan,
arXiv:1706.03755. The target uniform-distance formulation is the upstream
Erdős 239 reduction by Marcus Buffett.
-/

namespace OMA239Independent

/- Source section: 239-smoothed-convergence.lean -/
section


/- Source section: 239-smoothed-limit.lean -/
section


/- Source section: 239-mangoldt-score-product.lean -/
section


/- Source section: 239-lseries-energy.lean -/
section
open MeasureTheory
open Finset MeasureTheory
open scoped ComplexConjugate
open Finset
open scoped ArithmeticFunction


/- Source section: 239-shifted-band.lean -/
section



theorem tent_cosine_integral (a M : ℝ) (ha : a ≠ 0) :
    (∫ t in (0 : ℝ)..M, (M-t)*𝒦        (a*t)) = (1-𝒦        (a*M))/a^2 := by
  let F (t : ℝ) := (M-t)*𝔎        (a*t)/a - 𝒦        (a*t)/a^2
  have hd (t : ℝ) : HasDerivAt F ((M-t)*𝒦        (a*t)) t := by
    have hsub : HasDerivAt (fun x : ℝ => M-x) (-1) t :=
      by simpa [Pi.sub_def, id] using (hasDerivAt_const t M).sub (hasDerivAt_id t)
    have hmul : HasDerivAt (fun x : ℝ => a*x) a t := by
      simpa using (hasDerivAt_id t).const_mul a
    have hs : HasDerivAt (fun x : ℝ => 𝔎        (a*x)) (𝒦        (a*t)*a) t :=
      (𝕳                   (a*t)).comp t hmul
    have hc : HasDerivAt (fun x : ℝ => 𝒦        (a*x)) (-𝔎        (a*t)*a) t :=
      (𝕴                   (a*t)).comp t hmul
    have hD := ((hsub.mul hs).div_const a).sub (hc.div_const (a^2))
    change HasDerivAt (fun x : ℝ => (M-x)*𝔎        (a*x)/a - 𝒦        (a*x)/a^2) _ t at hD
    convert hD using 1
    field_simp
    <;> ring
  have hcont : Continuous (fun t : ℝ => (M-t)*𝒦        (a*t)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hcont.intervalIntegrable _ _)]
  simp only [F, sub_self, zero_mul, zero_div, zero_sub, mul_zero, 𝕩            , 𝔯            ]
  ring

theorem tent_cosine_integral_abs_le (a M : ℝ) (ha : a ≠ 0) :
    |∫ t in (0 : ℝ)..M, (M-t)*𝒦        (a*t)| ≤ 2/a^2 := by
  rw [tent_cosine_integral a M ha, abs_of_nonneg]
  · apply div_le_div_of_nonneg_right _ (sq_nonneg a)
    linarith [𝕰                   (a*M)]
  · exact div_nonneg (sub_nonneg.mpr (𝓣               _)) (sq_nonneg _)


theorem tent_cosine_energy_bound (a M : ℝ) (hM : 0 ≤ M) :
    |∫ t in (0 : ℝ)..M, (M-t)*𝒦        (a*t)| ≤ M^2/2 := by
  have hi : (∫ t in (0 : ℝ)..M, (M-t)*𝒦        (a*t)) ≥ 0 := by
    by_cases ha : a = 0
    · simp only [ha, zero_mul, 𝔯            , mul_one]
      apply intervalIntegral.integral_nonneg hM
      intro t ht
      exact sub_nonneg.mpr ht.2
    · rw [tent_cosine_integral _ _ ha]
      exact div_nonneg (sub_nonneg.mpr (𝓣               _)) (sq_nonneg _)
  rw [abs_of_nonneg hi]
  have hI : (∫ t in (0 : ℝ)..M, M-t) = M^2/2 := by
    have hc : IntervalIntegrable (fun _ : ℝ => M) volume 0 M := continuous_const.intervalIntegrable _ _
    have ht : IntervalIntegrable (fun t : ℝ => t) volume 0 M := continuous_id.intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hc ht, intervalIntegral.integral_const, integral_id]
    simp [smul_eq_mul]
    ring
  rw [← hI]
  have hc : Continuous (fun t : ℝ => (M-t)*𝒦        (a*t)) := by fun_prop
  have hC : Continuous (fun t : ℝ => M-t) := by fun_prop
  exact intervalIntegral.integral_mono_on hM (hc.intervalIntegrable ..) (hC.intervalIntegrable ..)
    (fun t ht => mul_le_of_le_one_right (sub_nonneg.mpr ht.2) (𝓣               _))


noncomputable def tentBinKernel (M : ℝ) (k : ℤ) : ℝ :=
  (M^2+16)/(1+(k : ℝ)^2)

theorem tentBinKernel_nonneg (M : ℝ) (k : ℤ) : 0 ≤ tentBinKernel M k := by
  unfold tentBinKernel
  positivity

theorem tentBinKernel_even (M : ℝ) (k : ℤ) : tentBinKernel M (-k) = tentBinKernel M k := by
  simp [tentBinKernel]

theorem tentBinKernel_summable (M : ℝ) : Summable (tentBinKernel M) := by
  classical
  let z : ℤ → ℝ := fun k => if k=0 then M^2+16 else 0
  have hz : Summable z := by
    apply summable_of_finite_support
    apply (Set.finite_singleton (0 : ℤ)).subset
    intro k hk
    by_contra h
    have hn : k ≠ 0 := by simpa using h
    exact hk (by simp [z,hn])
  have hs : Summable (fun k : ℤ => (M^2+16)*(1/(k : ℝ)^2) + z k) :=
    ((𝕨.mpr                             (by decide : 1 < (2 : ℕ))).mul_left _).add hz
  refine hs.of_nonneg_of_le (tentBinKernel_nonneg M) ?_
  intro k
  by_cases hk : k = 0
  · subst k
    simp [tentBinKernel,z]
  have hr : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hr2 : 0 < (k : ℝ)^2 := sq_pos_of_ne_zero hr
  simp only [z, if_neg hk, add_zero, tentBinKernel, mul_one_div]
  exact div_le_div_of_nonneg_left (by positivity) hr2 (by linarith)

theorem tent_integral_le_bin_kernel (M x y : ℝ) (i j : ℤ) (hM : 0 ≤ M)
    (hix : (i : ℝ) ≤ x) (hxi : x < (i : ℝ)+1)
    (hjy : (j : ℝ) ≤ y) (hyj : y < (j : ℝ)+1) :
    |∫ t in (0 : ℝ)..M, (M-t)*𝒦        ((x-y)*t)| ≤ tentBinKernel M (i-j) := by
  have he : ((i-j : ℤ) : ℝ) = (i : ℝ)-(j : ℝ) := by push_cast; rfl
  rw [tentBinKernel, he]
  let D := |(i : ℝ)-(j : ℝ)|
  have hD : 0 ≤ D := abs_nonneg _
  have hsqD : D^2 = ((i : ℝ)-(j : ℝ))^2 := sq_abs _
  rw [← hsqD]
  by_cases hsmall : D ≤ 1
  · refine (tent_cosine_energy_bound (x-y) M hM).trans ?_
    apply (le_div_iff₀ (by positivity)).2
    have hm := mul_nonneg (sq_nonneg M) (show 0 ≤ 1-D^2 by nlinarith)
    nlinarith only [hm]
  have hD2 : 2 ≤ D := by
    have hdint : |i-j| ≥ (2 : ℤ) := by
      have hh : (1 : ℤ) < |i-j| := by
        have h := lt_of_not_ge hsmall
        change (1 : ℝ) < |(i : ℝ)-(j : ℝ)| at h
        exact_mod_cast h
      omega
    have hh : (2 : ℝ) ≤ ((|i-j| : ℤ) : ℝ) := by exact_mod_cast hdint
    simpa [D,Int.cast_abs] using hh
  have hdist : D-1 ≤ |x-y| := by
    rcases abs_cases ((i : ℝ)-(j : ℝ)) with ⟨h,_⟩ | ⟨h,_⟩
    · dsimp [D]
      rw [h]
      linarith [le_abs_self (x-y)]
    · dsimp [D]
      rw [h]
      linarith [neg_le_abs (x-y)]
  have hdpos : 0 < |x-y| := by linarith
  have hne : x-y ≠ 0 := abs_pos.mp hdpos
  refine (tent_cosine_integral_abs_le (x-y) M hne).trans ?_
  have hx2 : (D/2)^2 ≤ (x-y)^2 := by
    rw [← sq_abs (x-y)]
    have hh : D/2 ≤ |x-y| := by linarith
    exact pow_le_pow_left₀ (by positivity) hh 2
  calc
    _ ≤ 2/(D/2)^2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hx2
    _ = 8/D^2 := by field_simp; ring
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      have ha := mul_nonneg (sq_nonneg M) (sq_nonneg D)
      nlinarith only [ha, hD2, sq_nonneg (D-2)]



noncomputable def exponentialScore {ι : Type*} (s : Finset ι) (a freq : ι → ℝ) (t : ℝ) : ℂ :=
  ∑ i ∈ s, (a i : ℂ) * 𝒲           (((freq i*t : ℝ) : ℂ) * Complex.I)

theorem exponentialScore_pair_re (a b x y t : ℝ) :
    (((a : ℂ) * 𝒲           (((x*t : ℝ) : ℂ) * Complex.I)) *
      conj ((b : ℂ) * 𝒲           (((y*t : ℝ) : ℂ) * Complex.I))).re =
      a*b*𝒦        ((x-y)*t) := by
  rw [map_mul, 𝔃                  , ← 𝕘               , map_mul,
    𝔃                  , 𝕚             ]
  have he : ((a : ℂ) * 𝒲           (((x*t : ℝ) : ℂ) * Complex.I)) *
      ((b : ℂ) * 𝒲           (((y*t : ℝ) : ℂ) * (-Complex.I))) =
      ((a*b : ℝ) : ℂ) * 𝒲           ((((x-y)*t : ℝ) : ℂ) * Complex.I) := by
    have hExp : (((x*t : ℝ) : ℂ)*Complex.I) + (((y*t : ℝ) : ℂ)*(-Complex.I)) =
        (((x-y)*t : ℝ) : ℂ)*Complex.I := by
      apply 𝕕           <;> simp [𝓷             , 𝕒             ] <;> ring
    rw [mul_mul_mul_comm, ← 𝓑              , hExp, ← 𝒵                 ]
  rw [he, 𝓷             ]
  simp only [𝓋                , 𝔑                , zero_mul, sub_zero, 𝓳                          ]

theorem norm_exponentialScore_sq {ι : Type*} (s : Finset ι) (a freq : ι → ℝ) (t : ℝ) :
    ‖exponentialScore s a freq t‖^2 =
      ∑ i ∈ s, ∑ j ∈ s, a i*a j*𝒦        ((freq i-freq j)*t) := by
  let z := exponentialScore s a freq t
  have hz : ‖z‖^2 = (z * conj z).re := by
    rw [𝕓               , 𝕃              , 𝓋                ]
  rw [hz]
  simp only [z, exponentialScore, map_sum, sum_mul, mul_sum, 𝕄             ]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [exponentialScore_pair_re, mul_comm (a j) (a i),
    show (freq j-freq i)*t = -((freq i-freq j)*t) by ring, 𝔴           ]

theorem tent_exponential_energy_identity {ι : Type*} (s : Finset ι)
    (a freq : ι → ℝ) (M : ℝ) :
    (∫ t in (0 : ℝ)..M, (M-t)*‖exponentialScore s a freq t‖^2) =
      ∑ i ∈ s, ∑ j ∈ s, a i*a j*(∫ t in (0 : ℝ)..M, (M-t)*𝒦        ((freq i-freq j)*t)) := by
  have hs : (fun t : ℝ => (M-t)*‖exponentialScore s a freq t‖^2) =
      fun t : ℝ => ∑ i ∈ s, ∑ j ∈ s, (a i*a j)*((M-t)*𝒦        ((freq i-freq j)*t)) := by
    funext t
    rw [norm_exponentialScore_sq, mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    ring
  rw [hs, intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro i hi
    rw [intervalIntegral.integral_finsetSum]
    · apply sum_congr rfl
      intro j hj
      rw [intervalIntegral.integral_const_mul]
    · intro j hj
      exact (show Continuous (fun t : ℝ => (a i*a j)*((M-t)*𝒦        ((freq i-freq j)*t))) by
        fun_prop).intervalIntegrable _ _
  · intro i hi
    have h : ∀ j ∈ s, IntervalIntegrable
        (fun t : ℝ => (a i*a j)*((M-t)*𝒦        ((freq i-freq j)*t))) volume 0 M := by
      intro j hj
      exact (show Continuous (fun t : ℝ => (a i*a j)*((M-t)*𝒦        ((freq i-freq j)*t))) by
        fun_prop).intervalIntegrable _ _
    have he : (∑ j ∈ s, fun t : ℝ => (a i*a j)*((M-t)*𝒦        ((freq i-freq j)*t))) =
        fun t : ℝ => ∑ j ∈ s, (a i*a j)*((M-t)*𝒦        ((freq i-freq j)*t)) := by
      funext t
      rw [𝕠               ]
    rw [← he]
    exact IntervalIntegrable.sum s h



theorem finite_symmetric_row_bound {ι : Type*} (s : Finset ι) (b : ι → ℝ)
    (K : ι → ι → ℝ) (C : ℝ)
    (hK : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ K i j)
    (hsym : ∀ i ∈ s, ∀ j ∈ s, K i j = K j i)
    (hrow : ∀ i ∈ s, ∑ j ∈ s, K i j ≤ C) :
    (∑ i ∈ s, ∑ j ∈ s, K i j * b i * b j) ≤ C * ∑ i ∈ s, (b i)^2 := by
  have hpoint (i j : ι) (hi : i ∈ s) (hj : j ∈ s) :
      K i j * b i * b j ≤ (K i j * (b i)^2 + K i j * (b j)^2)/2 := by
    have hsq : 0 ≤ K i j * (b i-b j)^2 := mul_nonneg (hK i hi j hj) (sq_nonneg _)
    nlinarith only [hsq]
  have hswap :
      (∑ i ∈ s, ∑ j ∈ s, K i j * (b j)^2) =
      (∑ i ∈ s, ∑ j ∈ s, K i j * (b i)^2) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [hsym j hj i hi]
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (K i j * (b i)^2 + K i j * (b j)^2)/2 := by
      exact sum_le_sum fun i hi => sum_le_sum fun j hj => hpoint i j hi hj
    _ = ∑ i ∈ s, ∑ j ∈ s, K i j * (b i)^2 := by
      simp only [div_eq_mul_inv, add_mul, sum_add_distrib, ← sum_mul, hswap]
      ring
    _ = ∑ i ∈ s, (∑ j ∈ s, K i j) * (b i)^2 := by simp only [sum_mul]
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hrow i hi) (sq_nonneg _)


theorem symmetric_difference_kernel_bound (s : Finset ℤ) (b : ℤ → ℝ)
    (K : ℤ → ℝ) (hK : ∀ n, 0 ≤ K n) (heven : ∀ n, K (-n) = K n)
    (hsum : Summable K) :
    (∑ i ∈ s, ∑ j ∈ s, K (i-j) * b i * b j) ≤
      (∑' n : ℤ, K n) * ∑ i ∈ s, (b i)^2 := by
  classical
  refine finite_symmetric_row_bound s b (fun i j => K (i-j)) _ (fun i _ j _ => hK (i-j)) ?_ ?_
  · intro i hi j hj
    rw [show i-j = -(j-i) by omega, heven]
  · intro i hi
    let f (j : ℤ) := i-j
    have hinj : 𝕀                  f := by
      intro j k h
      dsimp [f] at h
      omega
    calc
      _ = ∑ k ∈ s.image f, K k := (sum_image hinj.injOn).symm
      _ ≤ _ := hsum.sum_le_tsum _ fun n _ => hK n


theorem binned_quadratic_identity {ι : Type*} (A : Finset ι) (I : Finset ℤ)
    (b : ι → ℤ) (w : ι → ℝ) (K : ℤ → ℝ) (h : ∀ a ∈ A, b a ∈ I) :
    (∑ a ∈ A, ∑ c ∈ A, K (b a-b c)*w a*w c) =
      ∑ i ∈ I, ∑ j ∈ I, K (i-j)*
        (∑ a ∈ A.filter (fun a => b a=i), w a)*
        (∑ c ∈ A.filter (fun c => b c=j), w c) := by
  classical
  rw [← sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro i hi
  have hnormalize : ∀ a ∈ A.filter (fun a => b a=i),
      (∑ c ∈ A, K (b a-b c)*w a*w c) =
        ∑ j ∈ I, K (i-j)*w a*(∑ c ∈ A.filter (fun c => b c=j), w c) := by
    intro a ha
    rw [(mem_filter.mp ha).2, ← sum_fiberwise_of_maps_to h]
    apply sum_congr rfl
    intro j hj
    rw [mul_sum]
    apply sum_congr rfl
    intro c hc
    rw [(mem_filter.mp hc).2]
  rw [sum_congr rfl hnormalize, sum_comm]
  apply sum_congr rfl
  intro j hj
  simp only [mul_sum, sum_mul]
  rw [sum_comm]

theorem binned_quadratic_bound {ι : Type*} (A : Finset ι) (I : Finset ℤ)
    (b : ι → ℤ) (w : ι → ℝ) (K : ℤ → ℝ) (C : ℝ)
    (h : ∀ a ∈ A, b a ∈ I) (hK : ∀ n, 0 ≤ K n) (heven : ∀ n, K (-n) = K n)
    (hsum : Summable K) (_hC : 0 ≤ C)
    (hw : ∀ i ∈ I, |∑ a ∈ A.filter (fun a => b a=i), w a| ≤ C) :
    (∑ a ∈ A, ∑ c ∈ A, K (b a-b c)*w a*w c) ≤
      (∑' n : ℤ, K n) * (I.card * C^2) := by
  rw [binned_quadratic_identity A I b w K h]
  refine (symmetric_difference_kernel_bound I (fun i => ∑ a ∈ A.filter (fun a => b a=i), w a)
    K hK heven hsum).trans ?_
  apply mul_le_mul_of_nonneg_left _ (tsum_nonneg hK)
  calc
    _ ≤ ∑ i ∈ I, C^2 := by
      apply sum_le_sum
      intro i hi
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hw i hi) 2
      simpa using hsq
    _ = _ := by simp [nsmul_eq_mul]


theorem tent_band_energy_bound {ι : Type*} (A : Finset ι) (I : Finset ℤ)
    (a freq : ι → ℝ) (b : ι → ℤ) (C M : ℝ) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hbin : ∀ k ∈ A, b k ∈ I)
    (hf : ∀ k ∈ A, (b k : ℝ) ≤ freq k ∧ freq k < (b k : ℝ)+1)
    (hw : ∀ i ∈ I, (∑ k ∈ A.filter (fun k => b k=i), |a k|) ≤ C) :
    (∫ t in (0 : ℝ)..M, (M-t)*‖exponentialScore A a freq t‖^2) ≤
      (∑' n : ℤ, tentBinKernel M n) * (I.card * C^2) := by
  rw [tent_exponential_energy_identity]
  calc
    _ ≤ ∑ i ∈ A, ∑ j ∈ A, tentBinKernel M (b i-b j) * |a i| * |a j| := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      let J : ℝ := ∫ t in (0 : ℝ)..M, (M-t)*𝒦        ((freq i-freq j)*t)
      change a i*a j*J ≤ _
      have hk : |J| ≤ tentBinKernel M (b i-b j) :=
        tent_integral_le_bin_kernel M _ _ _ _ hM (hf i hi).1 (hf i hi).2 (hf j hj).1 (hf j hj).2
      calc
        _ ≤ |a i*a j*J| := le_abs_self _
        _ = |a i| * |a j| * |J| := by rw [abs_mul, abs_mul]
        _ ≤ |a i| * |a j| * tentBinKernel M (b i-b j) :=
          mul_le_mul_of_nonneg_left hk (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = _ := by ring
    _ ≤ _ := binned_quadratic_bound A I b (fun k => |a k|) (tentBinKernel M) C hbin
      (tentBinKernel_nonneg M) (tentBinKernel_even M) (tentBinKernel_summable M) hC
      (fun i hi => by
        rw [abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)]
        exact hw i hi)

theorem band_energy_bound {ι : Type*} (A : Finset ι) (I : Finset ℤ)
    (a freq : ι → ℝ) (b : ι → ℤ) (C T : ℝ) (hT : 0 < T) (hC : 0 ≤ C)
    (hbin : ∀ k ∈ A, b k ∈ I)
    (hf : ∀ k ∈ A, (b k : ℝ) ≤ freq k ∧ freq k < (b k : ℝ)+1)
    (hw : ∀ i ∈ I, (∑ k ∈ A.filter (fun k => b k=i), |a k|) ≤ C) :
    (∫ t in (0 : ℝ)..T, ‖exponentialScore A a freq t‖^2) ≤
      ((∑' n : ℤ, tentBinKernel (2*T) n) * (I.card * C^2))/T := by
  let E (t : ℝ) := ‖exponentialScore A a freq t‖^2
  let W (t : ℝ) := (2*T-t)*E t
  have hE : Continuous E := by
    unfold E exponentialScore
    fun_prop
  have hW : Continuous W := (continuous_const.sub continuous_id).mul hE
  have h1 : T*(∫ t in (0 : ℝ)..T, E t) ≤ ∫ t in (0 : ℝ)..T, W t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hT.le
      ((continuous_const.mul hE).intervalIntegrable _ _) (hW.intervalIntegrable _ _) ?_
    intro t ht
    exact mul_le_mul_of_nonneg_right (by linarith [ht.2]) (sq_nonneg _)
  have h2 : (∫ t in (0 : ℝ)..T, W t) ≤ ∫ t in (0 : ℝ)..(2*T), W t := by
    have hnon : 0 ≤ ∫ t in T..(2*T), W t := by
      apply intervalIntegral.integral_nonneg (by linarith)
      intro t ht
      exact mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg _)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hW.intervalIntegrable 0 T) (hW.intervalIntegrable T (2*T))]
    linarith
  have h3 := tent_band_energy_bound A I a freq b C (2*T) (by positivity) hC hbin hf hw
  apply (le_div_iff₀ hT).2
  rw [mul_comm]
  exact h1.trans (h2.trans h3)


noncomputable def complexScore {ι : Type*} (s : Finset ι) (a : ι → ℂ) (freq : ι → ℝ) (t : ℝ) : ℂ :=
  ∑ i ∈ s, a i * 𝒲           (((freq i*t : ℝ) : ℂ) * Complex.I)

theorem complexScore_add_time {ι : Type*} (s : Finset ι) (a : ι → ℂ) (freq : ι → ℝ) (T t : ℝ) :
    complexScore s a freq (t+T) =
      complexScore s (fun i => a i*𝒲           (((freq i*T : ℝ) : ℂ)*Complex.I)) freq t := by
  unfold complexScore
  apply sum_congr rfl
  intro i hi
  rw [mul_add, 𝓗                 , add_mul, 𝓑              ]
  ring

theorem complexScore_real_imag {ι : Type*} (s : Finset ι) (a : ι → ℂ) (freq : ι → ℝ) (t : ℝ) :
    complexScore s a freq t = exponentialScore s (fun i => (a i).re) freq t +
      exponentialScore s (fun i => (a i).im) freq t * Complex.I := by
  unfold complexScore exponentialScore
  rw [sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have he := 𝕆                 (a i)
  nth_rw 1 [← he]
  ring

theorem complexScore_energy {ι : Type*} (s : Finset ι) (a : ι → ℂ) (freq : ι → ℝ) (t : ℝ) :
    ‖complexScore s a freq t‖^2 ≤
      2*‖exponentialScore s (fun i => (a i).re) freq t‖^2 +
      2*‖exponentialScore s (fun i => (a i).im) freq t‖^2 := by
  rw [complexScore_real_imag]
  let Q := exponentialScore s (fun i => (a i).re) freq t
  let R := exponentialScore s (fun i => (a i).im) freq t
  have h := norm_add_le Q (R*Complex.I)
  rw [norm_mul, 𝕐             , mul_one] at h
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  change ‖Q+R*Complex.I‖^2 ≤ _
  exact hsq.trans (by nlinarith only [sq_nonneg (‖Q‖-‖R‖)])

theorem shifted_complex_band_energy {ι : Type*} (A : Finset ι) (I : Finset ℤ)
    (a : ι → ℂ) (freq : ι → ℝ) (b : ι → ℤ) (C T x : ℝ) (hT : 0 < T) (hC : 0 ≤ C)
    (hbin : ∀ k ∈ A, b k ∈ I)
    (hf : ∀ k ∈ A, (b k : ℝ) ≤ freq k ∧ freq k < (b k : ℝ)+1)
    (hw : ∀ i ∈ I, (∑ k ∈ A.filter (fun k => b k=i), ‖a k‖) ≤ C) :
    (∫ t in x..(T+x), ‖complexScore A a freq t‖^2) ≤
      4*(((∑' n : ℤ, tentBinKernel (2*T) n)*(I.card*C^2))/T) := by
  let a' (i : ι) : ℂ := a i*𝒲           (((freq i*x : ℝ) : ℂ)*Complex.I)
  have ha' (i : ι) : ‖a' i‖ = ‖a i‖ := by
    dsimp only [a']
    rw [norm_mul, 𝒱                            , mul_one]
  have hh := intervalIntegral.integral_comp_add_right (a := (0:ℝ)) (b := T)
    (fun t : ℝ => ‖complexScore A a freq t‖^2) x
  simp only [zero_add] at hh
  rw [← hh]
  have htranslate :
      (∫ t in (0:ℝ)..T, ‖complexScore A a freq (t+x)‖^2) =
      ∫ t in (0:ℝ)..T, ‖complexScore A a' freq t‖^2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    change ‖complexScore A a freq (t+x)‖^2 = ‖complexScore A a' freq t‖^2
    rw [complexScore_add_time]
  rw [htranslate]
  let Q (t : ℝ) : ℝ := ‖exponentialScore A (fun i => (a' i).re) freq t‖^2
  let R (t : ℝ) : ℝ := ‖exponentialScore A (fun i => (a' i).im) freq t‖^2
  let W (t : ℝ) : ℝ := ‖complexScore A a' freq t‖^2
  have hQ : Continuous Q := by unfold Q exponentialScore; fun_prop
  have hR : Continuous R := by unfold R exponentialScore; fun_prop
  have hW : Continuous W := by unfold W complexScore; fun_prop
  have hQR : Continuous (fun t => 2*Q t+2*R t) :=
    (continuous_const.mul hQ).add (continuous_const.mul hR)
  have hQr := band_energy_bound A I (fun i => (a' i).re) freq b C T hT hC hbin hf (by
    intro i hi
    refine (sum_le_sum fun j hj => ?_).trans (hw i hi)
    rw [← ha' j]
    exact 𝓜                      _)
  have hRr := band_energy_bound A I (fun i => (a' i).im) freq b C T hT hC hbin hf (by
    intro i hi
    refine (sum_le_sum fun j hj => ?_).trans (hw i hi)
    rw [← ha' j]
    exact 𝕜                      _)
  calc
    _ ≤ ∫ t in (0:ℝ)..T, (2*Q t+2*R t) :=
      intervalIntegral.integral_mono_on hT.le (hW.intervalIntegrable ..) (hQR.intervalIntegrable ..)
        (fun t _ => complexScore_energy _ _ _ _)
    _ = 2*(∫ t in (0:ℝ)..T, Q t)+2*(∫ t in (0:ℝ)..T, R t) := by
      have hq : IntervalIntegrable (fun t => (2:ℝ)*Q t) volume 0 T :=
        (continuous_const.mul hQ).intervalIntegrable _ _
      have hr : IntervalIntegrable (fun t => (2:ℝ)*R t) volume 0 T :=
        (continuous_const.mul hR).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hq hr,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ _ := by
      change (2 * (∫ t in (0:ℝ)..T, Q t) + 2 * (∫ t in (0:ℝ)..T, R t)) ≤ _
      linarith [hQr,hRr]

end

/- Source section: 239-mangoldt-tail-mass.lean -/
section


noncomputable def mangoldtLogScoreCoeff (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  c n * Λ n / (n : ℝ)

theorem chebyshev_bin_mass (A : Finset ℕ) (c : ℕ → ℝ) (i : ℤ)
    (hA : ∀ n ∈ A, 0 < n) (hc : ∀ n ∈ A, |c n| ≤ 1) :
    (∑ n ∈ A.filter (fun n : ℕ => ⌊𝒜        (n : ℝ)⌋=i), |mangoldtLogScoreCoeff c n|) ≤
      (𝒜        4+4)*𝒢        1 := by
  let U := 𝒢        ((i : ℝ)+1)
  let D := A.filter (fun n : ℕ => ⌊𝒜        (n : ℝ)⌋=i)
  have hbin (n : ℕ) (hn : n ∈ D) : 𝒢        (i : ℝ) ≤ n ∧ (n : ℝ) < U := by
    obtain ⟨hm,he⟩ := mem_filter.mp hn
    have hp : (0 : ℝ) < (n : ℝ) := 𝒪.mpr            (hA n hm)
    have h1 := 𝓱            (𝒜        (n : ℝ))
    have h2 := 𝓩                    (𝒜        (n : ℝ))
    rw [he] at h1 h2
    refine ⟨?_,?_⟩
    · simpa only [𝒸            hp] using 𝒾.mpr               h1
    · simpa only [U, 𝒸            hp] using 𝔫.mpr               h2
  have hsubset : D ⊆ Icc 0 ⌊U⌋₊ := by
    intro n hn
    exact mem_Icc.mpr ⟨Nat.zero_le _, (𝓶                (𝓢               _)).2 (hbin n hn).2.le⟩
  have h₁ (n : ℕ) (hn : n ∈ D) :
      |mangoldtLogScoreCoeff c n| ≤ (𝒢        (i : ℝ))⁻¹ * Λ n := by
    obtain ⟨hm,he⟩ := mem_filter.mp hn
    rw [mangoldtLogScoreCoeff, abs_div, abs_mul,
      abs_of_nonneg (𝒞                                     (n := n)),
      abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from 𝒰               n)]
    calc
      _ ≤ (1 : ℝ)*Λ n/(n : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hc n hm)
          𝒞                                    ) (𝒰               _)
      _ ≤ Λ n / 𝒢        (i : ℝ) := by
        rw [one_mul]
        exact div_le_div_of_nonneg_left 𝒞                                    
          (𝔲            _) (hbin n hn).1
      _ = _ := by rw [div_eq_inv_mul]
  calc
    _ ≤ ∑ n ∈ D, (𝒢        (i : ℝ))⁻¹*Λ n := sum_le_sum h₁
    _ ≤ ∑ n ∈ Icc 0 ⌊U⌋₊, (𝒢        (i : ℝ))⁻¹*Λ n :=
      sum_le_sum_of_subset_of_nonneg hsubset (fun n hn hnot => by positivity)
    _ = (𝒢        (i : ℝ))⁻¹*Chebyshev.psi U := by
      rw [← mul_sum, ← Chebyshev.psi_eq_sum_Icc]
    _ ≤ (𝒢        (i : ℝ))⁻¹*((𝒜        4+4)*U) :=
      mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self (𝓢               _)) (by positivity)
    _ = _ := by
      rw [show U = 𝒢        (i : ℝ)*𝒢        1 from 𝔀            _ _]
      field_simp


theorem mangoldt_log_interval_mass (A : Finset ℕ) (lo hi : ℝ) (hlo : lo ≤ hi)
    (hA : ∀ n ∈ A, 0 < n ∧ lo ≤ 𝒜        (n : ℝ) ∧ 𝒜        (n : ℝ) ≤ hi) :
    (∑ n ∈ A, Λ n/(n : ℝ)) ≤ (hi-lo+2)*((𝒜        4+4)*𝒢        1) := by
  classical
  let b (n : ℕ) : ℤ := ⌊𝒜        (n : ℝ)⌋
  let I : Finset ℤ := Icc ⌊lo⌋ ⌊hi⌋
  let C := (𝒜        4+4)*𝒢        1
  have hC : 0 ≤ C := by
    dsimp [C]
    have := 𝒯               (show (1 : ℝ) ≤ 4 by norm_num)
    positivity
  have hbin : ∀ n ∈ A, b n ∈ I := by
    intro n hn
    exact mem_Icc.mpr ⟨𝓨              (hA n hn).2.1, 𝓨              (hA n hn).2.2⟩
  have hcard : (I.card : ℝ) ≤ hi-lo+2 := by
    have hI : (I.card : ℤ) = ⌊hi⌋ + 1 - ⌊lo⌋ :=
      𝔛                  (a := ⌊lo⌋) (b := ⌊hi⌋) ((𝓨              hlo).trans (by omega))
    have hR : (I.card : ℝ) = (⌊hi⌋ : ℤ) + 1 - (⌊lo⌋ : ℤ) := by exact_mod_cast hI
    rw [hR]
    linarith [𝓱            hi, 𝓩                    lo]
  rw [← sum_fiberwise_of_maps_to hbin (fun n => Λ n/(n : ℝ))]
  calc
    _ ≤ ∑ i ∈ I, C := by
      apply sum_le_sum
      intro i hi'
      have h := chebyshev_bin_mass A (fun _ => 1) i (fun n hn => (hA n hn).1)
        (fun n hn => by norm_num)
      have heq : (∑ n ∈ A.filter (fun n => b n=i), Λ n/(n : ℝ)) =
          ∑ n ∈ A.filter (fun n => b n=i), |mangoldtLogScoreCoeff (fun _ => 1) n| := by
        apply sum_congr rfl
        intro n hn
        simp only [mangoldtLogScoreCoeff, one_mul]
        rw [abs_of_nonneg (div_nonneg 𝒞                                     (𝒰               _))]
      rw [heq]
      exact h
    _ = (I.card : ℝ)*C := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hC

end

/- Source section: 239-smooth-lseries.lean -/
section



noncomputable def twistedWeight (c : ℕ → ℝ) (t : ℝ) (n : ℕ) : ℂ :=
  (((c n / (n : ℝ) : ℝ) : ℂ) * 𝒲           (((t*𝒜        n : ℝ) : ℂ)*Complex.I))

theorem norm_twistedWeight (c : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    ‖twistedWeight c t n‖ = |c n|/(n : ℝ) := by
  rw [twistedWeight, norm_mul, 𝒱                            , mul_one,
    𝒳                , 𝒬               , abs_div, show |(n : ℝ)| = (n : ℝ) from abs_of_nonneg (𝒰               n)]

theorem twistedWeight_multiplicative (c : ℕ → ℝ) (t : ℝ)
    (hc : ∀ a b : ℕ, c (a*b) = c a*c b) (a b : ℕ) :
    twistedWeight c t (a*b) = twistedWeight c t a * twistedWeight c t b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [twistedWeight]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [twistedWeight]
  rw [twistedWeight, twistedWeight, twistedWeight, hc, 𝔄           ,
    𝓾            (𝓁.mpr                ha) (𝓁.mpr                hb)]
  have he :
      (((t*(𝒜        a+𝒜        b) : ℝ) : ℂ)*Complex.I) =
      (((t*𝒜        a : ℝ) : ℂ)*Complex.I) + (((t*𝒜        b : ℝ) : ℂ)*Complex.I) := by
    rw [mul_add, 𝓗                 , add_mul]
  rw [he, 𝓑              ,
    show c a*c b/((a : ℝ)*(b : ℝ)) = (c a/(a : ℝ))*(c b/(b : ℝ)) by rw [div_mul_div_comm],
    𝒵                 , mul_mul_mul_comm]

noncomputable def twistedWeightHom (c : ℕ → ℝ) (t : ℝ) (h1 : c 1 = 1)
    (hc : ∀ a b : ℕ, c (a*b) = c a*c b) : ℕ →* ℂ where
  toFun := twistedWeight c t
  map_one' := by simp [twistedWeight,h1]
  map_mul' := twistedWeight_multiplicative c t hc

theorem smooth_twisted_euler (c : ℕ → ℝ) (t : ℝ) (N : ℕ) (h1 : c 1 = 1)
    (hc : ∀ a b : ℕ, c (a*b) = c a*c b) (hb : ∀ n : ℕ, |c n| ≤ 1) :
    Summable (fun n : (N+1).smoothNumbers => ‖twistedWeight c t n.val‖) ∧
      HasSum (fun n : (N+1).smoothNumbers => twistedWeight c t n.val)
        (∏ p ∈ N.primesLE, (1-twistedWeight c t p)⁻¹) := by
  let m := twistedWeightHom c t h1 hc
  have hp (p : ℕ) (h : p.Prime) : ‖m p‖ < 1 := by
    change ‖twistedWeight c t p‖ < 1
    rw [norm_twistedWeight]
    have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast h.one_lt
    exact (div_lt_iff₀ (by linarith : (0 : ℝ) < p)).2 (by simpa using (hb p).trans_lt hpR)
  exact EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := m) (fun {p} => hp p) (N+1)



noncomputable def LPhasePoint (t : ℝ) : ℂ := 1-((t : ℝ) : ℂ)*Complex.I

noncomputable def LPhaseTerm (a : ℕ → ℂ) (t : ℝ) (n : ℕ) : ℂ :=
  (a n/(n : ℂ)) * 𝒲           (((t*𝒜        n : ℝ) : ℂ)*Complex.I)

theorem LSeries_term_phase (a : ℕ → ℂ) (t : ℝ) (n : ℕ) :
    LSeries.term a (LPhasePoint t) n = LPhaseTerm a t n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LPhaseTerm]
  rw [LSeries.term_def, if_neg hn, div_eq_mul_inv, ← 𝕙               , LPhaseTerm,
    𝓴                           (𝓁.mpr                hn), ← 𝔂                  ]
  have harg :
      ((𝒜        n : ℝ) : ℂ) * (-LPhasePoint t) =
        -((𝒜        n : ℝ) : ℂ) + (((t*𝒜        n : ℝ) : ℂ)*Complex.I) := by
    unfold LPhasePoint
    rw [𝒵                 ]
    ring
  rw [harg, 𝓑              , ← 𝓪                 , ← 𝔍                 ,
      𝓯           , 𝒸            (𝒪.mpr            (𝒶                  hn)),
      𝔊                 , 𝒴                     , div_eq_mul_inv, mul_assoc]

theorem LSeries_phase (a : ℕ → ℂ) (t : ℝ) :
    LSeries a (LPhasePoint t) = ∑' n : ℕ, LPhaseTerm a t n := by
  unfold LSeries
  apply tsum_congr
  intro n
  exact LSeries_term_phase a t n

theorem phaseSummable (a : ℕ → ℂ) (t : ℝ)
    (hs : Summable (fun n : ℕ => ‖a n / (n : ℂ)‖)) :
    LSeriesSummable a (LPhasePoint t) := by
  unfold LSeriesSummable
  apply Summable.of_norm
  refine hs.congr fun n => ?_
  rw [LSeries_term_phase, LPhaseTerm, norm_mul, 𝒱                            , mul_one]

theorem triple_LSeries_phase (a b c : ArithmeticFunction ℂ) (t : ℝ)
    (ha : LSeriesSummable a (LPhasePoint t)) (hb : LSeriesSummable b (LPhasePoint t))
    (hc : LSeriesSummable c (LPhasePoint t)) :
    (∑' n : ℕ, LPhaseTerm (a*(b*c) : ArithmeticFunction ℂ) t n) =
      (∑' n : ℕ, LPhaseTerm a t n) * (∑' n : ℕ, LPhaseTerm b t n) *
        (∑' n : ℕ, LPhaseTerm c t n) := by
  simp only [← LSeries_phase]
  rw [𝓠                               ha (𝓀                                      hb hc),
    𝓠                               hb hc, mul_assoc]


noncomputable def arithOfReal (f : ArithmeticFunction ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => ((f n : ℝ) : ℂ), by simp⟩

theorem arithOfReal_apply (f : ArithmeticFunction ℝ) (n : ℕ) :
    arithOfReal f n = ((f n : ℝ) : ℂ) := rfl

theorem arithOfReal_mul (f g : ArithmeticFunction ℝ) :
    arithOfReal (f*g) = arithOfReal f * arithOfReal g := by
  ext n
  simp only [arithOfReal_apply, 𝒩                           , 𝔈                 , 𝒵                 ]

noncomputable def smoothPart (f : ArithmeticFunction ℝ) (N : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n∈(N+1).smoothNumbers then f n else 0, by
    split_ifs <;> simp⟩

theorem smoothPart_agrees (f : ArithmeticFunction ℝ) (N n : ℕ) (hn : n ≤ N) :
    smoothPart f N n = f n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  change (if n∈(N+1).smoothNumbers then f n else 0) = f n
  rw [if_pos (𝓺                           (𝒶                  hn0) (𝒿                 hn))]

theorem convolution_agrees_below (f g F G : ArithmeticFunction ℝ) (N : ℕ)
    (hf : ∀ n ≤ N, f n=F n) (hg : ∀ n ≤ N, g n=G n) :
    ∀ n ≤ N, (f*g) n = (F*G) n := by
  intro n hn
  rw [𝒩                           , 𝒩                           ]
  apply sum_congr rfl
  intro uv huv
  have h := 𝓹.mp                            huv
  rw [hf _ ((𝓒             (𝒶                  h.2) ⟨uv.2,h.1.symm⟩).trans hn),
    hg _ ((𝓒             (𝒶                  h.2) ⟨uv.1,by rw [mul_comm,h.1]⟩).trans hn)]

theorem normSum_smoothPart (f : ArithmeticFunction ℝ) (N : ℕ)
    (h1 : f 1 = 1) (hm : ∀ m n : ℕ, f (m*n) = f m * f n) (hf : ∀ n : ℕ, |f n| ≤ 1) :
    Summable (fun n : ℕ => ‖arithOfReal (smoothPart f N) n/(n : ℂ)‖) := by
  have hs := (smooth_twisted_euler f 0 N h1 hm hf).1
  have hS : Summable (((N+1).smoothNumbers).indicator (fun n : ℕ => ‖twistedWeight f 0 n‖)) :=
    summable_subtype_iff_indicator.mp hs
  refine hS.congr fun n => ?_
  by_cases hn : n∈(N+1).smoothNumbers
  · rw [𝓓                    hn, norm_twistedWeight, arithOfReal_apply]
    change _ = ‖(((if n∈(N+1).smoothNumbers then f n else 0) : ℝ) : ℂ)/(n : ℂ)‖
    rw [if_pos hn, ← 𝒴                     , ← 𝓉                 , 𝒳                , 𝒬               ,
      abs_div, abs_of_nonneg (show (0:ℝ) ≤ n by positivity)]
  · rw [𝓍                       hn]
    change 0 = ‖(((if n∈(N+1).smoothNumbers then f n else 0) : ℝ) : ℂ)/(n : ℂ)‖
    simp [hn]

theorem smoothPart_LSeries_product (f : ArithmeticFunction ℝ) (N : ℕ) (t : ℝ)
    (h1 : f 1 = 1) (hm : ∀ m n : ℕ, f (m*n) = f m * f n) (hf : ∀ n : ℕ, |f n| ≤ 1) :
    LSeries (arithOfReal (smoothPart f N)) (LPhasePoint t) =
      ∏ p ∈ N.primesLE, (1-twistedWeight f t p)⁻¹ := by
  have hs := (smooth_twisted_euler f t N h1 hm hf).2.tsum_eq
  rw [_root_.tsum_subtype] at hs
  rw [LSeries_phase, ← hs]
  apply tsum_congr
  intro n
  by_cases hn : n∈(N+1).smoothNumbers
  · rw [𝓓                    hn, LPhaseTerm, arithOfReal_apply]
    change ((((if n∈(N+1).smoothNumbers then f n else 0) : ℝ) : ℂ)/(n : ℂ)) * _ = _
    rw [if_pos hn, twistedWeight, 𝓉                 , 𝒴                     ]
  · rw [𝓍                       hn, LPhaseTerm, arithOfReal_apply]
    change ((((if n∈(N+1).smoothNumbers then f n else 0) : ℝ) : ℂ)/(n : ℂ)) * _ = 0
    simp [hn]

end


theorem LSeries_finite_score (g : ArithmeticFunction ℝ) (A : Finset ℕ) (t : ℝ)
    (hg : ∀ n ∉ A, g n = 0) :
    LSeries (arithOfReal g) (LPhasePoint t) =
      complexScore A (fun n : ℕ => (((g n/(n : ℝ) : ℝ) : ℂ)))
        (fun n : ℕ => 𝒜        n) t := by
  rw [LSeries_phase, tsum_eq_sum (s := A)]
  · apply sum_congr rfl
    intro n hn
    rw [LPhaseTerm, arithOfReal_apply, ← 𝒴                     , ← 𝓉                 ]
    ring
  · intro n hn
    simp [LPhaseTerm, arithOfReal_apply, hg n hn]

theorem mangoldt_LSeries_unit_energy (g : ArithmeticFunction ℝ) (A : Finset ℕ) (N : ℕ)
    (D : ℝ) (hN : 0 < N) (hD : 0 ≤ D)
    (hA : A ⊆ Icc 1 N) (hs : ∀ n ∉ A, g n=0)
    (hg : ∀ n ∈ A, |g n| ≤ D*Λ n) (k : ℤ) :
    (∫ t in (k : ℝ)..((k : ℝ)+1),
      ‖LSeries (arithOfReal g) (LPhasePoint (2*Real.pi*t))‖^2) ≤
      (2*Real.pi)⁻¹ * (4*(((∑' z : ℤ, tentBinKernel (2*(2*Real.pi)) z)*
        ((𝒜        N+1)*(D*((𝒜        4+4)*𝒢        1))^2))/(2*Real.pi))) := by
  let I : Finset ℤ := Icc 0 ⌊𝒜        (N : ℝ)⌋
  let f (n : ℕ) : ℝ := 𝒜        (n : ℝ)
  let b (n : ℕ) : ℤ := ⌊f n⌋
  let C := (𝒜        4+4)*𝒢        1
  let a (n : ℕ) : ℂ := (((g n/(n : ℝ) : ℝ) : ℂ))
  have hC : 0 ≤ C := by
    dsimp [C]
    have := 𝒯               (show (1 : ℝ) ≤ 4 by norm_num)
    positivity
  have hlog : 0 ≤ 𝒜        (N : ℝ) := 𝒯               (by exact_mod_cast hN)
  have hbin : ∀ n ∈ A, b n ∈ I := by
    intro n hn
    obtain ⟨hn1,hnN⟩ := mem_Icc.mp (hA hn)
    exact mem_Icc.mpr ⟨𝔭.mpr                (𝒯               (by exact_mod_cast hn1)),
      𝓨              (𝓃               (𝒪.mpr            hn1) (by exact_mod_cast hnN))⟩
  have hfreq : ∀ n ∈ A, (b n : ℝ) ≤ f n ∧ f n < (b n : ℝ)+1 :=
    fun n _ => ⟨𝓱            _, 𝓩                    _⟩
  have hmass : ∀ i ∈ I, (∑ n ∈ A.filter (fun n => b n=i), ‖a n‖) ≤ D*C := by
    intro i hi
    have hC' := chebyshev_bin_mass A (fun _ => 1) i
      (fun n hn => (mem_Icc.mp (hA hn)).1) (fun n hn => by norm_num)
    calc
      _ ≤ ∑ n ∈ A.filter (fun n => b n=i), D*|mangoldtLogScoreCoeff (fun _ => 1) n| := by
        apply sum_le_sum
        intro n hn
        have hnA := (mem_filter.mp hn).1
        change ‖((g n / (n : ℝ) : ℝ) : ℂ)‖ ≤ _
        simp only [𝒳                , 𝒬               , abs_div,
          abs_of_nonneg (show (0:ℝ) ≤ n from 𝒰               n), mangoldtLogScoreCoeff, one_mul,
          abs_of_nonneg (𝒞                                     (n := n))]
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (hg n hnA) (𝒰               _)
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hC' hD
  have hcard : (I.card : ℝ) ≤ 𝒜        N+1 := by
    have hcardI : (I.card : ℤ) = ⌊𝒜        (N : ℝ)⌋+1 := by
      have hNf : 0 ≤ ⌊𝒜        (N : ℝ)⌋ := 𝔭.mpr                hlog
      simpa [I] using (𝔛                  (a := (0 : ℤ)) (b := ⌊𝒜        (N : ℝ)⌋) (by omega))
    have hcardR : (I.card : ℝ) = (⌊𝒜        (N : ℝ)⌋ : ℤ) + 1 := by exact_mod_cast hcardI
    rw [hcardR]
    linarith [𝓱            (𝒜        (N : ℝ))]
  have hT : 0 < 2*Real.pi := by positivity
  simp_rw [LSeries_finite_score g A _ hs]
  let F (t : ℝ) : ℝ := ‖complexScore A a f t‖^2
  have hh := intervalIntegral.integral_comp_mul_left F (a := (k : ℝ)) (b := (k : ℝ)+1) hT.ne'
  change (∫ t in (k : ℝ)..((k : ℝ)+1), F (2*Real.pi*t)) ≤ _
  rw [hh, smul_eq_mul]
  rw [show 2*Real.pi*((k : ℝ)+1) = 2*Real.pi+2*Real.pi*(k : ℝ) by ring]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hT.le)
  refine (shifted_complex_band_energy A I a f b (D*C) (2*Real.pi)
    (2*Real.pi*(k : ℝ)) hT (mul_nonneg hD hC) hbin hfreq hmass).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply div_le_div_of_nonneg_right _ hT.le
  apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (sq_nonneg _))
  exact tsum_nonneg (tentBinKernel_nonneg _)

end

/- Source section: 239-cell-product-bound.lean -/
section
open Filter MeasureTheory
open scoped Topology


theorem summable_cells_limit (J : ℕ → ℤ → ℝ) (B : ℤ → ℝ)
    (hB : Summable B) (hdom : ∀ᶠ N : ℕ in atTop, ∀ k : ℤ, ‖J N k‖ ≤ B k)
    (hlim : ∀ k : ℤ, Tendsto (fun N => J N k) atTop (𝓝 0)) :
    Tendsto (fun N => ∑' k : ℤ, J N k) atTop (𝓝 0) := by
  simpa using tendsto_tsum_of_dominated_convergence hB hlim hdom

theorem band_dominated_integral_limit (P Y : ℕ → ℝ → ℝ) (W : ℝ → ℝ)
    (B : ℤ → ℝ) (C G : ℝ)
    (hp : ∀ N t, 0 ≤ P N t) (hy : ∀ N t, 0 ≤ Y N t) (hw : ∀ t, 0 ≤ W t)
    (hB0 : ∀ k : ℤ, 0 ≤ B k) (hB : Summable B) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hW : ∀ (k : ℤ) (t : ℝ), t ∈ Set.Icc (k : ℝ) ((k : ℝ)+1) → W t ≤ B k)
    (hY : ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, Y N t ≤ G)
    (hYloc : ∀ (k : ℤ) (ε : ℝ), 0 < ε → ∀ᶠ N : ℕ in atTop,
       ∀ t : ℝ, t ∈ Set.Icc (k : ℝ) ((k : ℝ)+1) → Y N t ≤ ε)
    (hP : ∀ᶠ N : ℕ in atTop, ∀ k : ℤ, (∫ t in (k : ℝ)..((k : ℝ)+1), P N t) ≤ C)
    (hiP : ∀ N : ℕ, ∀ k : ℤ, IntervalIntegrable (P N) volume (k : ℝ) ((k : ℝ)+1))
    (hiF : ∀ N : ℕ, Integrable (fun t : ℝ => W t*Y N t*P N t)) :
    Tendsto (fun N : ℕ => ∫ t : ℝ, W t*Y N t*P N t) atTop (𝓝 0) := by
  let J (N : ℕ) (k : ℤ) := ∫ t in (k : ℝ)..((k : ℝ)+1), W t*Y N t*P N t
  have hJn (N : ℕ) (k : ℤ) : 0 ≤ J N k := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro t ht
    exact mul_nonneg (mul_nonneg (hw t) (hy N t)) (hp N t)
  have hJbound (N : ℕ) (k : ℤ) (M : ℝ) (hM : 0 ≤ M)
      (hNM : ∀ t : ℝ, t ∈ Set.Icc (k : ℝ) ((k : ℝ)+1) → Y N t ≤ M)
      (hNP : (∫ t in (k : ℝ)..((k : ℝ)+1), P N t) ≤ C) :
      J N k ≤ B k*M*C := by
    calc
      _ ≤ ∫ t in (k : ℝ)..((k : ℝ)+1), (B k*M)*P N t := by
        refine intervalIntegral.integral_mono_on (by linarith)
          ((hiF N).intervalIntegrable ..) ((hiP N k).const_mul _) ?_
        intro t ht
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hW k t ht) (hNM t ht) (hy N t) (hB0 k)) (hp N t)
      _ = (B k*M)*(∫ t in (k : ℝ)..((k : ℝ)+1), P N t) :=
        intervalIntegral.integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hNP (mul_nonneg (hB0 k) hM)
  have hd : ∀ᶠ N : ℕ in atTop, ∀ k : ℤ, ‖J N k‖ ≤ (G*C)*B k := by
    filter_upwards [hY,hP] with N hNY hNP k
    rw [𝒬               , abs_of_nonneg (hJn N k)]
    convert hJbound N k G hG (fun t _ => hNY t) (hNP k) using 1
    ring
  have hl (k : ℤ) : Tendsto (fun N => J N k) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨?_,?_⟩
    · intro b hb
      exact Eventually.of_forall fun N => hb.trans_le (hJn N k)
    · intro b hb
      have hD : 0 < B k*C+1 := by linarith [mul_nonneg (hB0 k) hC]
      let e := b/(B k*C+1)
      have he : 0 < e := div_pos hb hD
      filter_upwards [hYloc k e he,hP] with N hNY hNP
      have hlt : B k*e*C < b := by
        have hnum : (B k*C)*b < b*(B k*C+1) := by nlinarith only [hb]
        rw [show B k*e*C = ((B k*C)*b)/(B k*C+1) by dsimp [e]; ring]
        exact (div_lt_iff₀ hD).2 hnum
      exact (hJbound N k e he.le hNY (hNP k)).trans_lt hlt
  refine (summable_cells_limit J _ (hB.mul_left (G*C)) hd hl).congr fun N => ?_
  simpa only [J, zero_add] using ((hiF N).hasSum_intervalIntegral 0).tsum_eq


theorem interval_product_by_squares (P Q : ℝ → ℝ) (a b D : ℝ) (hab : a ≤ b) (hD : 0 < D)
    (hP : Continuous P) (hQ : Continuous Q) :
    (∫ t in a..b, P t*Q t) ≤
      ((D^2)*(∫ t in a..b, (P t)^2)+(∫ t in a..b, (Q t)^2))/(2*D) := by
  have hpot (t : ℝ) : (2*D)*(P t*Q t) ≤ (D^2)*(P t)^2+(Q t)^2 := by
    nlinarith only [sq_nonneg (D*P t-Q t)]
  have hC₁ : Continuous (fun t => (2*D)*(P t*Q t)) := continuous_const.mul (hP.mul hQ)
  have hC₂ : Continuous (fun t => (D^2)*(P t)^2+(Q t)^2) :=
    (continuous_const.mul (hP.pow 2)).add (hQ.pow 2)
  have hh : (∫ t in a..b, (2*D)*(P t*Q t)) ≤
      ∫ t in a..b, (D^2)*(P t)^2+(Q t)^2 :=
    intervalIntegral.integral_mono_on hab (hC₁.intervalIntegrable ..)
      (hC₂.intervalIntegrable ..) (fun t _ => hpot t)
  have hI₁ : IntervalIntegrable (fun t => (D^2)*(P t)^2) volume a b :=
    (continuous_const.mul (hP.pow 2)).intervalIntegrable _ _
  have hI₂ : IntervalIntegrable (fun t => (Q t)^2) volume a b :=
    (hQ.pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hI₁ hI₂,
    intervalIntegral.integral_const_mul] at hh
  apply (le_div_iff₀ (by positivity : 0 < 2*D)).2
  linarith

end

open Finset MeasureTheory
open scoped ArithmeticFunction

noncomputable def cellScoreConstant : ℝ :=
  let T := 2*Real.pi
  T⁻¹*4*((∑' z : ℤ, tentBinKernel (2*T) z)*((𝒜        4+4)*𝒢        1)^2/T)

theorem cellScoreConstant_nonneg : 0 ≤ cellScoreConstant := by
  unfold cellScoreConstant
  have hs : 0 ≤ ∑' z : ℤ, tentBinKernel (2*(2*Real.pi)) z :=
    tsum_nonneg (tentBinKernel_nonneg _)
  have hp : 0 < Real.pi := 𝕮          
  positivity

theorem score_energy_simple (g : ArithmeticFunction ℝ) (A : Finset ℕ) (N : ℕ)
    (D : ℝ) (hN : 0 < N) (hD : 0 ≤ D)
    (hA : A ⊆ Icc 1 N) (hs : ∀ n ∉ A, g n=0)
    (hg : ∀ n ∈ A, |g n| ≤ D*Λ n) (k : ℤ) :
    (∫ t in (k : ℝ)..((k : ℝ)+1),
      ‖LSeries (arithOfReal g) (LPhasePoint (2*Real.pi*t))‖^2) ≤
        cellScoreConstant*(𝒜        N+1)*D^2 := by
  refine (mangoldt_LSeries_unit_energy g A N D hN hD hA hs hg k).trans_eq ?_
  dsimp [cellScoreConstant]
  ring

theorem continuous_finite_LScore (g : ArithmeticFunction ℝ) (A : Finset ℕ)
    (hg : ∀ n ∉ A, g n=0) :
    Continuous (fun t : ℝ => LSeries (arithOfReal g) (LPhasePoint (2*Real.pi*t))) := by
  simp_rw [LSeries_finite_score g A _ hg]
  unfold complexScore
  fun_prop

theorem mangoldt_two_score_cell (a b : ArithmeticFunction ℝ) (A B : Finset ℕ)
    (N : ℕ) (K : ℝ) (hN : 0 < N) (hl : 1 ≤ 𝒜        (N : ℝ)) (hK : 0 ≤ K)
    (hA : A ⊆ Icc 1 N) (hB : B ⊆ Icc 1 N)
    (ha : ∀ n ∉ A, a n=0) (hb : ∀ n ∉ B, b n=0)
    (hca : ∀ n ∈ A, |a n| ≤ (K/𝒜        N)*Λ n)
    (hcb : ∀ n ∈ B, |b n| ≤ Λ n) (k : ℤ) :
    (∫ t in (k : ℝ)..((k : ℝ)+1),
      ‖LSeries (arithOfReal a) (LPhasePoint (2*Real.pi*t))‖ *
      ‖LSeries (arithOfReal b) (LPhasePoint (2*Real.pi*t))‖) ≤
      cellScoreConstant*(K^2+1) := by
  let P (t : ℝ) := ‖LSeries (arithOfReal a) (LPhasePoint (2*Real.pi*t))‖
  let Q (t : ℝ) := ‖LSeries (arithOfReal b) (LPhasePoint (2*Real.pi*t))‖
  let L := 𝒜        (N : ℝ)
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hl
  have hEp := score_energy_simple a A N (K/L) hN
    (div_nonneg hK hL.le) hA ha hca k
  have hEq := score_energy_simple b B N 1 hN zero_le_one hB hb
    (fun n hn => by simpa using hcb n hn) k
  refine (interval_product_by_squares P Q _ _ L (by linarith) hL
    ((continuous_finite_LScore a A ha).norm) ((continuous_finite_LScore b B hb).norm)).trans ?_
  apply (div_le_iff₀ (by positivity : 0 < 2*L)).2
  calc
    _ ≤ L^2*(cellScoreConstant*(L+1)*(K/L)^2)+cellScoreConstant*(L+1)*1^2 :=
      add_le_add (mul_le_mul_of_nonneg_left hEp (sq_nonneg L)) hEq
    _ = (L+1)*(cellScoreConstant*(K^2+1)) := by field_simp
    _ ≤ _ := by
      rw [mul_comm (cellScoreConstant*(K^2+1)) (2*L)]
      have htwo : L+1 ≤ 2*L := by dsimp [L] at *; linarith
      exact mul_le_mul_of_nonneg_right htwo
        (mul_nonneg cellScoreConstant_nonneg (by positivity))

end

/- Source section: 239-smooth-product-bounds.lean -/
section


/- Source section: 239-euler-main-bound.lean -/
section
open Finset
open Filter
open Filter Finset
open scoped Topology
open scoped ArithmeticFunction



theorem inv_one_add_le_exp_neg_half (d : ℝ) (hd : 0 ≤ d) (hD : d ≤ 1) :
    (1+d)⁻¹ ≤ 𝒢        (-d/2) := by
  have hpos : 0 < 1+d := by linarith
  have hdiv : d / 2 ≤ d / (1+d) :=
    div_le_div_of_nonneg_left hd hpos (by linarith)
  have he : d / (1+d) = 1-(1+d)⁻¹ := by
    field_simp
    ring
  have hlog : d/2 ≤ 𝒜        (1+d) :=
    hdiv.trans (he.le.trans (𝕯                              hpos))
  calc
    _ = 𝒢        (-𝒜        (1+d)) := by rw [𝓯           , 𝒸            hpos]
    _ ≤ _ := 𝒾.mpr               (by linarith)

theorem normalized_euler_factor (r : ℝ) (z : ℂ)
    (hr : 0 ≤ r) (hR : r ≤ (1/2 : ℝ)) (hz : ‖z‖ ≤ r) :
    (1-r) / ‖1-z‖ ≤ 𝒢        (-(r-z.re)/2) := by
  let d := r-z.re
  have hd : 0 ≤ d := by
    dsimp [d]
    linarith [𝔇                  z]
  have hD : d ≤ 1 := by
    dsimp [d]
    linarith [(abs_le.mp (𝓜                      z)).1]
  have hden : 1-r+d ≤ ‖1-z‖ := by
    have h := 𝔇                  (1-z)
    simp only [𝕂             , 𝔜             ] at h
    dsimp [d]
    linarith
  have hr' : 0 < 1-r := by linarith
  have hlower : (1-r)*(1+d) ≤ ‖1-z‖ := by
    have hm := mul_nonneg hr hd
    nlinarith
  have hlpos : 0 < (1-r)*(1+d) :=
    mul_pos hr' (by linarith)
  calc
    _ ≤ (1-r)/((1-r)*(1+d)) := div_le_div_of_nonneg_left hr'.le hlpos hlower
    _ = (1+d)⁻¹ := by
      have h1 : 1+d ≠ 0 := by linarith
      field_simp
    _ ≤ _ := inv_one_add_le_exp_neg_half d hd hD

theorem normalized_euler_product {ι : Type*}
    (s : Finset ι) (r : ι → ℝ) (z : ι → ℂ)
    (hr : ∀ j ∈ s, 0 ≤ r j) (hR : ∀ j ∈ s, r j ≤ (1/2 : ℝ))
    (hz : ∀ j ∈ s, ‖z j‖ ≤ r j) :
    (∏ j ∈ s, (1-r j)/‖1-z j‖) ≤
      𝒢        (-(∑ j ∈ s, (r j-(z j).re))/2) := by
  calc
    _ ≤ ∏ j ∈ s, 𝒢        (-(r j-(z j).re)/2) := by
      apply 𝓧                  
      · intro j hj
        exact div_nonneg (by linarith [hR j hj]) (norm_nonneg _)
      · intro j hj
        exact normalized_euler_factor (r j) (z j) (hr j hj) (hR j hj) (hz j hj)
    _ = _ := by
      rw [← 𝓿           ]
      congr 1
      rw [div_eq_mul_inv]
      simp only [div_eq_mul_inv, ← sum_mul, sum_neg_distrib]


noncomputable def primeTwist (f : ℕ → ℝ) (t : ℝ) (p : ℕ) : ℂ :=
  (((f p / (p : ℝ) : ℝ) : ℂ) * 𝒲           (((t*𝒜        p : ℝ) : ℂ) * Complex.I))

theorem primeTwist_re (f : ℕ → ℝ) (t : ℝ) (p : ℕ) :
    (primeTwist f t p).re = f p * 𝒦        (t*𝒜        p) / (p : ℝ) := by
  rw [primeTwist, 𝓷             ]
  simp only [𝓋                , 𝔑                , zero_mul, sub_zero,
    𝓳                          ]
  ring

theorem norm_primeTwist (f : ℕ → ℝ) (t : ℝ) (p : ℕ) :
    ‖primeTwist f t p‖ = |f p| / (p : ℝ) := by
  rw [primeTwist, norm_mul, 𝒱                            , mul_one,
    𝒳                , 𝒬               , abs_div, show |(p : ℝ)| = (p : ℝ) from abs_of_nonneg (𝒰               p)]

theorem normalized_prime_product_bound (s : Finset ℕ) (f : ℕ → ℝ) (t : ℝ)
    (hp : ∀ p ∈ s, p.Prime) (hf : ∀ p ∈ s, |f p| ≤ 1) :
    (∏ p ∈ s, (1-(p : ℝ)⁻¹)/‖1-primeTwist f t p‖) ≤
      𝒢        (-(∑ p ∈ s, (1-f p*𝒦        (t*𝒜        p))/(p : ℝ))/2) := by
  have h := normalized_euler_product s (fun p => (p : ℝ)⁻¹) (primeTwist f t)
    (fun p _ => by positivity)
    (fun p hP => by
      have hR : (2 : ℝ) ≤ p := by exact_mod_cast (hp p hP).two_le
      rw [one_div]
      exact (inv_le_inv₀ (show (0 : ℝ) < p by linarith) (by norm_num)).2 hR)
    (fun p hP => by
      rw [norm_primeTwist, ← one_div]
      exact div_le_div_of_nonneg_right (hf p hP) (𝒰               p))
  refine h.trans_eq ?_
  congr 3
  apply sum_congr rfl
  intro p hP
  rw [primeTwist_re, ← one_div, ← sub_div]


theorem uniform_normalized_euler_decay (f : ℕ → ℝ) (T : Set ℝ)
    (hf : ∀ p : ℕ, p.Prime → |f p| ≤ 1)
    (hD : ∀ B : ℝ, ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime) ∧
      ∀ t ∈ T, B < ∑ p ∈ S, (1-f p*𝒦        (t*𝒜        p))/(p : ℝ)) :
    ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ t ∈ T,
      (∏ p ∈ N.primesLE, (1-(p : ℝ)⁻¹)/‖1-primeTwist f t p‖) < ε := by
  intro ε hε
  obtain ⟨S,hSp,hS⟩ := hD (-2*𝒜        ε)
  filter_upwards [eventually_ge_atTop (S.sup id)] with N hN t ht
  have hs : S ⊆ N.primesLE := by
    intro p hp
    exact 𝓈.mpr                ⟨(le_sup (f := id) hp).trans hN, hSp p hp⟩
  have hprime : ∀ p ∈ N.primesLE, p.Prime := fun p hp => (𝓈.mp                hp).2
  have hmono :
      (∑ p ∈ S, (1-f p*𝒦        (t*𝒜        p))/(p : ℝ)) ≤
      ∑ p ∈ N.primesLE, (1-f p*𝒦        (t*𝒜        p))/(p : ℝ) := by
    apply sum_le_sum_of_subset_of_nonneg hs
    intro p hp hn
    apply div_nonneg _ (by positivity)
    apply sub_nonneg.mpr
    calc
      f p * 𝒦        (t*𝒜        p) ≤ |f p * 𝒦        (t*𝒜        p)| := le_abs_self _
      _ = |f p| * |𝒦        (t*𝒜        p)| := abs_mul _ _
      _ ≤ 1 := mul_le_one₀ (hf _ (hprime _ hp)) (abs_nonneg _) (𝕶                   _)
  have hdist := (hS t ht).trans_le hmono
  refine (normalized_prime_product_bound _ f t hprime (fun p hp => hf p (hprime p hp))).trans_lt ?_
  rw [← 𝒸            hε]
  exact 𝔫.mpr               (by linarith)



theorem weightedDilatedMean (F g : ℕ → ℝ) (L : ℝ)
    (hF0 : F 0 = 0) (hg0 : g 0 = 0)
    (hF : ∀ N, |F N| ≤ N)
    (hL : Tendsto (fun N : ℕ => F N / (N : ℝ)) atTop (𝓝 L))
    (hs : Summable (fun d : ℕ => |g d| / (d : ℝ))) :
    Tendsto (fun N : ℕ => (∑ d ∈ range (N+1), g d * F (N/d)) / (N : ℝ))
      atTop (𝓝 (∑' d : ℕ, g d * (L / (d : ℝ)))) := by
  let w (N d : ℕ) : ℝ := g d * F (N/d) / (N : ℝ)
  have hp (d : ℕ) : Tendsto (fun N => w N d) atTop (𝓝 (g d * (L/(d : ℝ)))) := by
    by_cases hd : d = 0
    · subst d
      simp [w, hg0]
    have hdpos : 0 < d := 𝒶                  hd
    have ht : Tendsto (fun N : ℕ => N/d) atTop atTop := by
      refine tendsto_atTop.2 fun k => ?_
      filter_upwards [eventually_ge_atTop (k*d)] with N hN
      exact (𝔏                     hdpos).2 hN
    have hq : Tendsto (fun N : ℕ => ((N/d : ℕ) : ℝ)/(N : ℝ)) atTop (𝓝 (d : ℝ)⁻¹) := by
      have h := (tendsto_nat_floor_mul_div_atTop
        (show 0 ≤ (d : ℝ)⁻¹ by positivity)).comp tendsto_natCast_atTop_atTop
      simpa [𝓊                , mul_comm (d : ℝ)⁻¹, ← div_eq_mul_inv,
        𝔔                   ] using h
    have hmul := ((hL.comp ht).mul hq).const_mul (g d)
    rw [← div_eq_mul_inv] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop d] with N hN
    have hdiv : (0 : ℝ) < ((N/d : ℕ) : ℝ) :=
      𝒪.mpr            (𝔸           hN hdpos)
    change g d * (F (N/d) / ((N/d : ℕ) : ℝ) * (((N/d : ℕ) : ℝ)/(N : ℝ))) = _
    simp only [w]
    field_simp
  have hb : ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, ‖w N d‖ ≤ |g d| / (d : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with N hN d
    rw [show ‖w N d‖ = |g d| * |F (N/d)| / (N : ℝ) by
      simp [w, 𝒬               ]]
    have hN' : (0 : ℝ) < N := 𝒪.mpr            hN
    calc
      |g d| * |F (N/d)| / (N : ℝ) ≤ |g d| * ((N/d : ℕ) : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hF _) (abs_nonneg _)) hN'.le
      _ ≤ |g d| * ((N : ℝ)/(d : ℝ)) / (N : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left 𝓦               (abs_nonneg _)) hN'.le
      _ = |g d| / (d : ℝ) := by rw [mul_div_assoc, div_div, mul_comm (d : ℝ), ← div_div,
        div_self hN'.ne', ← mul_div_assoc, mul_one]
  have h := tendsto_tsum_of_dominated_convergence hs hp hb
  refine h.congr' (Eventually.of_forall fun N => ?_)
  rw [tsum_eq_sum (s := range (N+1))]
  · simp only [w, div_eq_mul_inv, 𝔟             ]
  · intro d hd
    have hlt : N < d := by simpa using hd
    simp [w, 𝔬                hlt, hF0]


theorem convolution_sum (g c : ArithmeticFunction ℝ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, (g*c) n) =
      ∑ d ∈ range (N+1), g d * ∑ j ∈ Icc 1 (N/d), c j := by
  classical
  have hrewrite (n : ℕ) (hn : n ∈ Icc 1 N) :
      (g*c) n = ∑ d ∈ range (N+1), if d ∣ n then g d * c (n/d) else 0 := by
    rw [𝒩                           , 𝓅                            (fun a b => g a * c b),
      ← sum_filter]
    congr 1
    ext d
    simp only [𝓵               , mem_filter, mem_range]
    obtain ⟨hp, hle⟩ := mem_Icc.mp hn
    have hn0 : n ≠ 0 := by omega
    exact ⟨fun h => ⟨𝒿                 ((𝓒             (by omega) h.1).trans hle), h.1⟩,
      fun h => ⟨h.2, hn0⟩⟩
  rw [sum_congr rfl hrewrite, sum_comm]
  apply sum_congr rfl
  intro d _
  by_cases hd : d = 0
  · subst d
    simp
  have hdp : 0 < d := 𝒶                  hd
  rw [← sum_filter, mul_sum]
  symm
  apply sum_bij (fun j _ => d*j)
  · intro j hj
    obtain ⟨h1,h2⟩ := mem_Icc.mp hj
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩, dvd_mul_right d j⟩
    · exact 𝒹.2                      (mul_ne_zero hd (by omega))
    · rw [mul_comm]
      exact (𝔏                     hdp).1 h2
  · intro a ha b hb h
    exact Nat.eq_of_mul_eq_mul_left hdp h
  · intro n hn
    obtain ⟨hn, hdiv⟩ := mem_filter.mp hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp hn
    have hmul : d * (n / d) = n := 𝔖                   hdiv
    refine ⟨n/d, mem_Icc.mpr ⟨?_, Nat.div_le_div_right h2⟩, hmul⟩
    apply 𝒹.2                     
    intro hz
    rw [hz, mul_zero] at hmul
    omega
  · intro j hj
    rw [Nat.mul_div_cancel_left j hdp]

theorem convolution_preserves_mean (g c : ArithmeticFunction ℝ) (L : ℝ)
    (hc : ∀ n : ℕ, |c n| ≤ 1)
    (hL : Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, c n) / (N : ℝ)) atTop (𝓝 L))
    (hs : Summable (fun d : ℕ => |g d| / (d : ℝ))) :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, (g*c) n) / (N : ℝ)) atTop
      (𝓝 (∑' d : ℕ, g d * (L / (d : ℝ)))) := by
  let F (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, c n
  have hF0 : F 0 = 0 := by simp [F]
  have hF (N : ℕ) : |F N| ≤ N := by
    calc
      _ ≤ ∑ n ∈ Icc 1 N, |c n| := 𝕤                         _ _
      _ ≤ ∑ _ ∈ Icc 1 N, (1 : ℝ) := sum_le_sum fun n _ => hc n
      _ = N := by simp
  refine (weightedDilatedMean F g L hF0 g.map_zero hF hL hs).congr ?_
  intro N
  rw [convolution_sum]



theorem half_div_le_floor (N d : ℕ) (hd : 0 < d) (hle : d ≤ N) :
    (N : ℝ)/(2*(d : ℝ)) ≤ ((N/d : ℕ) : ℝ) := by
  have hq : 1 ≤ N/d := 𝔸           hle hd
  have h1 := Nat.div_add_mod N d
  have h2 := Nat.mod_lt N hd
  have h3 : d ≤ d * (N/d) := by
    simpa using Nat.mul_le_mul_left d hq
  have h4 : N ≤ 2 * (d * (N/d)) := by omega
  apply (div_le_iff₀ (by positivity)).2
  have h4R : (N : ℝ) ≤ 2 * ((d : ℝ) * ((N/d : ℕ) : ℝ)) := by exact_mod_cast h4
  nlinarith only [h4R]

theorem sum_mangoldt_log (N : ℕ) :
    (∑ n ∈ Icc 1 N, 𝒜        n) =
      ∑ d ∈ range (N+1), Λ d * ((N/d : ℕ) : ℝ) := by
  have h := convolution_sum Λ (𝓐                       : ArithmeticFunction ℝ) N
  rw [𝔢                                      ] at h
  simp only [𝔧                           ] at h
  rw [h]
  apply sum_congr rfl
  intro d hd
  congr 1
  calc
    _ = ∑ _ ∈ Icc 1 (N/d), (1 : ℝ) := by
      apply sum_congr rfl
      intro j hj
      have hj0 : j ≠ 0 := by have := (mem_Icc.mp hj).1; omega
      simp [𝓛                                hj0]
    _ = _ := by simp [nsmul_eq_mul]

theorem sum_primeLog_div_le_twice (N : ℕ) (hN : 0 < N) :
    (∑ p ∈ N.primesLE, 𝒜        p/(p : ℝ)) ≤ 2*𝒜        N := by
  have hn : (0 : ℝ) < N := 𝒪.mpr            hN
  have hsub : N.primesLE ⊆ range (N+1) := by
    intro p hp
    exact mem_range.mpr (𝒿                 (𝓈.mp                hp).1)
  have hterm : ∀ p ∈ N.primesLE, (N : ℝ)/2 * (𝒜        p/(p : ℝ)) ≤
      Λ p * ((N/p : ℕ) : ℝ) := by
    intro p hp
    obtain ⟨hpN,hpr⟩ := 𝓈.mp                hp
    rw [𝔣                                          hpr]
    have hpR1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.one_le
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hpr.ne_zero
    calc
      _ = 𝒜        p * ((N : ℝ)/(2*(p : ℝ))) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (half_div_le_floor N p hpr.pos hpN)
        (𝒯               hpR1)
  have hmain : (N : ℝ)/2 * (∑ p ∈ N.primesLE, 𝒜        p/(p : ℝ)) ≤
      (N : ℝ) * 𝒜        N := by
    rw [mul_sum]
    calc
      _ ≤ ∑ p ∈ N.primesLE, Λ p * ((N/p : ℕ) : ℝ) := sum_le_sum hterm
      _ ≤ ∑ d ∈ range (N+1), Λ d * ((N/d : ℕ) : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ =>
          mul_nonneg 𝒞                                     (𝒰               _))
      _ = ∑ n ∈ Icc 1 N, 𝒜        n := (sum_mangoldt_log N).symm
      _ ≤ ∑ _ ∈ Icc 1 N, 𝒜        N := by
        apply sum_le_sum
        intro n hp
        obtain ⟨hn1,hnN⟩ := mem_Icc.mp hp
        exact 𝓃               (𝒪.mpr            (by omega)) (by exact_mod_cast hnN)
      _ = _ := by simp [nsmul_eq_mul]
  nlinarith



theorem euler_shift_factor (r u : ℝ) (hr : 0 ≤ r) (hR : r ≤ 1/2) (hu : 0 ≤ u) :
    (1-r*𝒢        (-u))/(1-r) ≤ 𝒢        (2*r*u) := by
  have h1 : 0 < 1-r := by linarith
  have hu' : 1-𝒢        (-u) ≤ u := by linarith [𝓫                   (-u)]
  have hm : r*(1-𝒢        (-u)) ≤ r*u :=
    mul_le_mul_of_nonneg_left hu' hr
  have hsmall : r*u/(1-r) ≤ 2*r*u := by
    apply (div_le_iff₀ h1).2
    have hmul := mul_nonneg (mul_nonneg hr hu) (show 0 ≤ 1-2*r by linarith)
    nlinarith only [hmul]
  calc
    _ = 1 + r*(1-𝒢        (-u))/(1-r) := by field_simp; ring
    _ ≤ 1 + r*u/(1-r) := add_le_add_right (div_le_div_of_nonneg_right hm h1.le) 1
    _ ≤ 1+2*r*u := by linarith
    _ ≤ _ := by linarith [𝓫                   (2*r*u)]

theorem prime_euler_shift (N : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    (∏ p ∈ N.primesLE, (1-(p : ℝ)⁻¹*𝒢        (-(δ*𝒜        p)))/(1-(p : ℝ)⁻¹)) ≤
      𝒢        (2*δ*(∑ p ∈ N.primesLE, 𝒜        p/(p : ℝ))) := by
  have hinv (p : ℕ) (hp : p ∈ N.primesLE) : (p : ℝ)⁻¹ ≤ 1/2 := by
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast (𝓇                          hp)
    rw [one_div]
    exact (inv_le_inv₀ (show (0 : ℝ) < p by linarith) (by norm_num)).2 hpR
  have hlog (p : ℕ) (hp : p ∈ N.primesLE) : 0 ≤ 𝒜        (p : ℝ) :=
    𝒯               (by exact_mod_cast (𝓚                         hp).one_le)
  calc
    _ ≤ ∏ p ∈ N.primesLE, 𝒢        (2*(p : ℝ)⁻¹*(δ*𝒜        p)) := by
      apply 𝓧                  
      · intro p hp
        have he : 𝒢        (-(δ*𝒜        p)) ≤ 1 :=
          𝔓.mpr                   (neg_nonpos.mpr (mul_nonneg hδ (hlog p hp)))
        have hi : 0 ≤ (p : ℝ)⁻¹ := by positivity
        apply div_nonneg
        · have hh := mul_le_mul_of_nonneg_left he hi
          linarith [hinv p hp]
        · linarith [hinv p hp]
      · intro p hp
        exact euler_shift_factor _ _ (by positivity) (hinv p hp) (mul_nonneg hδ (hlog p hp))
    _ = _ := by
      rw [← 𝓿           ]
      congr 1
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      rw [div_eq_mul_inv]
      ring



noncomputable def zetaShift (δ : ℝ) : ℂ := ((1+δ : ℝ) : ℂ)

theorem shifted_real_prime (p : ℕ) (hp : p.Prime) (δ : ℝ) :
    (p : ℂ)^(-zetaShift δ) =
      (((p : ℝ)⁻¹ * 𝒢        (-(δ*𝒜        p)) : ℝ) : ℂ) := by
  have hpos : (0 : ℝ) < p := 𝒪.mpr            hp.pos
  rw [zetaShift, ← 𝓪                 , ← 𝒴                     ,
    ← 𝕌                   hpos.le]
  congr 1
  rw [𝕬                    hpos]
  rw [show 𝒜        (p : ℝ) * -(1+δ) = -𝒜        p + -(δ*𝒜        p) by ring,
    𝔀           , 𝓯           , 𝒸            hpos]

theorem shifted_real_factor_ge_one (p : ℕ) (hp : p.Prime) {δ : ℝ} (hδ : 0 ≤ δ) :
    1 ≤ (1-(p : ℝ)⁻¹*𝒢        (-(δ*𝒜        p)))⁻¹ := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hi : (p : ℝ)⁻¹ ≤ 1/2 := by
    rw [one_div]
    exact (inv_le_inv₀ (show (0 : ℝ) < p by linarith) (by norm_num)).2 hp2
  have hlog : 0 ≤ 𝒜        (p : ℝ) := 𝒯               (by linarith)
  have he : 𝒢        (-(δ*𝒜        p)) ≤ 1 :=
    𝔓.mpr                   (neg_nonpos.mpr (mul_nonneg hδ hlog))
  have hx := mul_le_mul_of_nonneg_left he (show 0 ≤ (p : ℝ)⁻¹ by positivity)
  have hh : 0 ≤ (p : ℝ)⁻¹*𝒢        (-(δ*𝒜        p)) := by positivity
  exact (one_le_inv₀ (by linarith)).2 (by linarith)

theorem shifted_real_factor_norm (p : ℕ) (hp : p.Prime) {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖(1-(p : ℂ)^(-zetaShift δ))⁻¹‖ =
      (1-(p : ℝ)⁻¹*𝒢        (-(δ*𝒜        p)))⁻¹ := by
  rw [shifted_real_prime p hp δ, ← 𝓖                 , ← 𝔉                 , ← 𝔊                 ,
    𝒳                , 𝒬               ]
  exact abs_of_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans (shifted_real_factor_ge_one p hp hδ))

theorem shifted_product_le_zeta (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (∏ p ∈ N.primesLE, (1-(p : ℝ)⁻¹*𝒢        (-(δ*𝒜        p)))⁻¹) ≤
      ‖riemannZeta (zetaShift δ)‖ := by
  have hz : 1 < (zetaShift δ).re := by simp [zetaShift, hδ]
  have ht := (riemannZeta_eulerProduct hz).norm
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop (N+1)] with M hM
  rw [norm_prod]
  have hS : N.primesLE ⊆ M.primesBelow := by
    intro p hp
    obtain ⟨hpN,hpr⟩ := 𝓈.mp                hp
    exact 𝔗.mpr                   ⟨(𝒿                 hpN).trans_le hM, hpr⟩
  calc
    _ = ∏ p ∈ N.primesLE, ‖(1-(p : ℂ)^(-zetaShift δ))⁻¹‖ := by
      exact prod_congr rfl fun p hp =>
        (shifted_real_factor_norm p (𝓈.mp                hp).2 hδ.le).symm
    _ ≤ _ := by
      refine prod_le_prod_of_subset_of_one_le hS (fun _ _ => norm_nonneg _) ?_
      intro p hp hn
      have hprime := (𝔗.mp                   hp).2
      rw [shifted_real_factor_norm p hprime hδ.le]
      exact shifted_real_factor_ge_one p hprime hδ.le


theorem zeta_inv_log_le_eventually :
    ∀ᶠ N : ℕ in atTop, ‖riemannZeta (zetaShift (𝒜        N)⁻¹)‖ ≤ 2*𝒜        N := by
  have hδ : Tendsto (fun N : ℕ => (𝒜        N)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (𝓏.comp                      tendsto_natCast_atTop_atTop)
  have hpos : ∀ᶠ N : ℕ in atTop, 0 < 𝒜        (N : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    apply 𝒽           
    exact_mod_cast (show 1 < N by omega)
  have hz : Tendsto (fun N : ℕ => zetaShift (𝒜        N)⁻¹) atTop (𝓝[≠] 1) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have ht : Continuous (fun x : ℝ => 1 + x) := continuous_const.add continuous_id
      have hreal : Tendsto (fun N : ℕ => (1 : ℝ) + (𝒜        N)⁻¹) atTop (𝓝 1) := by
        simpa [𝓊                ] using ht.continuousAt.tendsto.comp hδ
      simpa [zetaShift, 𝓊                ] using 𝓸.continuousAt.tendsto.comp                         hreal
    · filter_upwards [hpos] with N hN
      have hδpos : 0 < (𝒜        (N : ℝ))⁻¹ := inv_pos.mpr hN
      intro h
      change zetaShift (𝒜        N)⁻¹ = (1 : ℂ) at h
      have hr := congrArg 𝕊          h
      simp only [zetaShift, 𝓋                , 𝔜             ] at hr
      linarith
  have hzeta := (riemannZeta_residue_one.comp hz).norm
  have hbound : ∀ᶠ N : ℕ in atTop,
      ‖(zetaShift (𝒜        N)⁻¹-1)*riemannZeta (zetaShift (𝒜        N)⁻¹)‖ < 2 := by
    apply (tendsto_order.1 (show Tendsto _ atTop (𝓝 (1 : ℝ)) by simpa [𝓊                ] using hzeta)).2
    norm_num
  filter_upwards [hpos,hbound] with N hN hB
  have he : zetaShift (𝒜        N)⁻¹ - 1 = (((𝒜        (N : ℝ))⁻¹ : ℝ) : ℂ) := by
    rw [zetaShift, 𝓗                 , 𝓖                 ]
    ring
  rw [he, norm_mul, 𝒳                , 𝒬               ,
    abs_of_pos (inv_pos.mpr hN)] at hB
  have hb : ‖riemannZeta (zetaShift (𝒜        N)⁻¹)‖ / 𝒜        N < 2 := by
    rwa [div_eq_inv_mul]
  exact ((div_lt_iff₀ hN).1 hb).le


theorem base_euler_log_bound :
    ∀ᶠ N : ℕ in atTop,
      (∏ p ∈ N.primesLE, (1-(p : ℝ)⁻¹)⁻¹) ≤ (2*𝒢        4)*𝒜        N := by
  filter_upwards [zeta_inv_log_le_eventually, eventually_ge_atTop 2] with N hz hN
  have hl : 0 < 𝒜        (N : ℝ) := 𝒽            (by exact_mod_cast (show 1 < N by omega))
  let δ := (𝒜        (N : ℝ))⁻¹
  have hδ : 0 < δ := inv_pos.mpr hl
  have hnum : 2*δ*(∑ p ∈ N.primesLE, 𝒜        p/(p : ℝ)) ≤ 4 := by
    calc
      _ ≤ (2*δ)*(2*𝒜        N) :=
        mul_le_mul_of_nonneg_left (sum_primeLog_div_le_twice N (by omega)) (by positivity)
      _ = _ := by dsimp [δ]; field_simp; norm_num
  have hshift := (prime_euler_shift N δ hδ.le).trans (𝒾.mpr               hnum)
  have hinv (p : ℕ) (hp : p ∈ N.primesLE) :
      (1-(p : ℝ)⁻¹*𝒢        (-(δ*𝒜        p))) ≠ 0 := by
    have h := shifted_real_factor_ge_one p (𝓚                         hp) hδ.le
    intro hz0
    norm_num [hz0] at h
  have hprod :
      (∏ p ∈ N.primesLE, (1-(p : ℝ)⁻¹)⁻¹) =
        (∏ p ∈ N.primesLE, (1-(p : ℝ)⁻¹*𝒢        (-(δ*𝒜        p)))/(1-(p : ℝ)⁻¹)) *
        (∏ p ∈ N.primesLE, (1-(p : ℝ)⁻¹*𝒢        (-(δ*𝒜        p)))⁻¹) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    rw [div_eq_mul_inv, mul_comm (1-(p : ℝ)⁻¹*𝒢        (-(δ*𝒜        p))), mul_assoc,
      mul_inv_cancel₀ (hinv p hp), mul_one]
  rw [hprod]
  have hnonneg : 0 ≤ ∏ p ∈ N.primesLE, (1-(p : ℝ)⁻¹*𝒢        (-(δ*𝒜        p)))⁻¹ :=
    prod_nonneg fun p hp => (zero_le_one : (0 : ℝ) ≤ 1).trans
      (shifted_real_factor_ge_one p (𝓚                         hp) hδ.le)
  calc
    _ ≤ 𝒢        4 * ‖riemannZeta (zetaShift δ)‖ :=
      mul_le_mul hshift (shifted_product_le_zeta N hδ) hnonneg (𝓢               _)
    _ ≤ 𝒢        4 * (2*𝒜        N) := mul_le_mul_of_nonneg_left hz (𝓢               _)
    _ = _ := by ring

theorem uniform_twisted_euler_sublog (f : ℕ → ℝ) (T : Set ℝ)
    (hf : ∀ p : ℕ, p.Prime → |f p| ≤ 1)
    (hD : ∀ B : ℝ, ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime) ∧
      ∀ t ∈ T, B < ∑ p ∈ S, (1-f p*𝒦        (t*𝒜        p))/(p : ℝ)) :
    ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ t ∈ T,
      (∏ p ∈ N.primesLE, ‖1-primeTwist f t p‖⁻¹) < ε*𝒜        N := by
  intro ε hε
  let C := 2*𝒢        4
  have hC : 0 < C := by dsimp [C]; positivity
  have hsmall := uniform_normalized_euler_decay f T hf hD (ε/C) (div_pos hε hC)
  filter_upwards [hsmall,base_euler_log_bound,eventually_ge_atTop 2] with N hN hB h2 t ht
  have hlog : 0 < 𝒜        (N : ℝ) := 𝒽            (by exact_mod_cast (show 1 < N by omega))
  have hbase (p : ℕ) (hp : p ∈ N.primesLE) : (1-(p : ℝ)⁻¹) ≠ 0 := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (𝓇                          hp)
    have hi : (p : ℝ)⁻¹ ≤ 1/2 := by
      rw [one_div]
      exact (inv_le_inv₀ (show (0 : ℝ) < p by linarith) (by norm_num)).2 hp2
    linarith
  have hp :
      (∏ p ∈ N.primesLE, ‖1-primeTwist f t p‖⁻¹) =
        (∏ p ∈ N.primesLE, (1-(p : ℝ)⁻¹)/‖1-primeTwist f t p‖) *
        (∏ p ∈ N.primesLE, (1-(p : ℝ)⁻¹)⁻¹) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    rw [div_eq_mul_inv, mul_comm (1-(p : ℝ)⁻¹), mul_assoc,
      mul_inv_cancel₀ (hbase p hp), mul_one]
  have hnonneg : 0 ≤ ∏ p ∈ N.primesLE, (1-(p : ℝ)⁻¹)/‖1-primeTwist f t p‖ := by
    apply prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (𝓇                          hp)
    have hi : (p : ℝ)⁻¹ ≤ 1 := by
      exact (inv_le_one₀ (show (0 : ℝ) < p by linarith)).2 (by linarith)
    exact div_nonneg (by linarith) (norm_nonneg _)
  calc
    _ = _ := hp
    _ ≤ (∏ p ∈ N.primesLE, (1-(p : ℝ)⁻¹)/‖1-primeTwist f t p‖) * (C*𝒜        N) :=
      mul_le_mul_of_nonneg_left hB hnonneg
    _ < (ε/C)*(C*𝒜        N) := mul_lt_mul_of_pos_right (hN t ht) (mul_pos hC hlog)
    _ = _ := by field_simp

end

/- Source section: 239-smooth-lseries.lean -/
section
open Finset



end
open Finset Filter
open scoped Topology
theorem smoothLSeries_global_le (f : ArithmeticFunction ℝ) (N : ℕ) (t : ℝ)
    (h1 : f 1 = 1) (hm : ∀ m n : ℕ, f (m*n) = f m*f n) (hf : ∀ n : ℕ, |f n| ≤ 1) :
    ‖LSeries (arithOfReal (smoothPart f N)) (LPhasePoint t)‖ ≤
      ∏ p ∈ N.primesLE, (1-(p : ℝ)⁻¹)⁻¹ := by
  rw [smoothPart_LSeries_product f N t h1 hm hf, norm_prod]
  apply 𝓧                  
  · intro p hp
    exact norm_nonneg _
  · intro p hp
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast (𝓇                          hp)
    have hp0 : (0 : ℝ) < p := by linarith
    have hpinv : (p : ℝ)⁻¹ ≤ 1/2 := by
      rw [one_div]
      exact (inv_le_inv₀ hp0 (by norm_num)).2 hpR
    have hnorm : ‖twistedWeight f t p‖ ≤ (p : ℝ)⁻¹ := by
      rw [norm_twistedWeight, ← one_div]
      exact div_le_div_of_nonneg_right (hf p) hp0.le
    have hden : 1-(p : ℝ)⁻¹ ≤ ‖1-twistedWeight f t p‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (twistedWeight f t p)
      rw [norm_one] at h
      linarith
    have hn : 0 < 1-(p : ℝ)⁻¹ := by linarith
    rw [norm_inv]
    exact (inv_le_inv₀ (hn.trans_le hden) hn).2 hden

theorem smoothLSeries_normalized_global (f : ArithmeticFunction ℝ)
    (h1 : f 1 = 1) (hm : ∀ m n : ℕ, f (m*n) = f m*f n) (hf : ∀ n : ℕ, |f n| ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℝ,
      ‖LSeries (arithOfReal (smoothPart f N)) (LPhasePoint t)‖ / 𝒜        N ≤ 2*𝒢        4 := by
  filter_upwards [base_euler_log_bound,eventually_ge_atTop 2] with N hB hN t
  have hlog : 0 < 𝒜        (N : ℝ) := 𝒽            (by exact_mod_cast (show 1 < N by omega))
  exact (div_le_iff₀ hlog).2 ((smoothLSeries_global_le f N t h1 hm hf).trans hB)

theorem smoothLSeries_normalized_local (f : ArithmeticFunction ℝ) (T : Set ℝ)
    (h1 : f 1 = 1) (hm : ∀ m n : ℕ, f (m*n) = f m*f n) (hf : ∀ n : ℕ, |f n| ≤ 1)
    (hd : ∀ B : ℝ, ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime) ∧
      ∀ t ∈ T, B < ∑ p ∈ S, (1-f p*𝒦        (t*𝒜        p))/(p : ℝ)) :
    ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ t ∈ T,
      ‖LSeries (arithOfReal (smoothPart f N)) (LPhasePoint t)‖ / 𝒜        N < ε := by
  intro ε hε
  have h := uniform_twisted_euler_sublog f T (fun p _ => hf p) hd ε hε
  filter_upwards [h,eventually_ge_atTop 2] with N hB hN t ht
  have hlog : 0 < 𝒜        (N : ℝ) := 𝒽            (by exact_mod_cast (show 1 < N by omega))
  rw [smoothPart_LSeries_product f N t h1 hm hf, norm_prod]
  simp only [norm_inv]
  exact (div_lt_iff₀ hlog).2 (hB t ht)

end

/- Source section: 239-complex-integral-limit.lean -/
section

open Filter MeasureTheory
open scoped Topology

theorem complex_integral_limit_of_real_majorant (g : ℕ → ℝ → ℂ) (w : ℕ → ℝ → ℝ)
    (hw : ∀ N, Integrable (w N)) (hg : ∀ N, AEStronglyMeasurable (g N) volume)
    (hb : ∀ N t, ‖g N t‖ ≤ w N t)
    (hl : Tendsto (fun N : ℕ => ∫ t : ℝ, w N t) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => ∫ t : ℝ, g N t) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hl
  have hi : Integrable (g N) := (hw N).mono' (hg N) (𝒻                           (hb N))
  exact (norm_integral_le_integral_norm _).trans (integral_mono hi.norm (hw N) (hb N))

end

/- Source section: 239-schwartz-cells.lean -/
section

open MeasureTheory

theorem schwartz_cell_envelope (f : SchwartzMap ℝ ℂ) :
    ∃ B : ℤ → ℝ, (∀ k, 0 ≤ B k) ∧ Summable B ∧
      ∀ (k : ℤ) (t : ℝ), t ∈ Set.Icc (k : ℝ) ((k : ℝ)+1) → ‖f t‖ ≤ B k := by
  let D := SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ 2 0 f
  have hD : 0 ≤ D := add_nonneg (apply_nonneg ..) (apply_nonneg ..)
  let B (k : ℤ) := (3*D/16)*tentBinKernel 0 k
  refine ⟨B, fun k => mul_nonneg (by positivity) (tentBinKernel_nonneg _ _),
    (tentBinKernel_summable 0).mul_left _, ?_⟩
  intro k t ht
  have h0 := SchwartzMap.norm_le_seminorm ℝ f t
  have h2 := SchwartzMap.norm_pow_mul_le_seminorm ℝ f 2 t
  rw [𝒬               , sq_abs] at h2
  have hfreq : 1+(k : ℝ)^2 ≤ 3*(1+t^2) := by
    have hd : 0 ≤ t-(k : ℝ) := sub_nonneg.mpr ht.1
    have hb : t-(k : ℝ) ≤ 1 := by linarith [ht.2]
    have hs : (t-(k : ℝ))^2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (t+(t-(k : ℝ)))]
  change ‖f t‖ ≤ (3*D/16)*tentBinKernel 0 k
  have he : (3*D/16)*tentBinKernel 0 k = (3*D)/(1+(k : ℝ)^2) := by
    unfold tentBinKernel
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0), zero_add]
    ring
  rw [he]
  apply (le_div_iff₀ (by positivity)).2
  have hu : ‖f t‖*(1+t^2) ≤ D := by dsimp [D]; nlinarith only [h0,h2]
  calc
    _ ≤ ‖f t‖*(3*(1+t^2)) := mul_le_mul_of_nonneg_left hfreq (norm_nonneg _)
    _ = 3*(‖f t‖*(1+t^2)) := by ring
    _ ≤ 3*D := mul_le_mul_of_nonneg_left hu (by norm_num)

end

open Finset Filter MeasureTheory
open scoped ArithmeticFunction FourierTransform Topology

theorem finite_LScore_norm_le (g : ArithmeticFunction ℝ) (A : Finset ℕ)
    (hs : ∀ n ∉ A, g n=0) (t : ℝ) :
    ‖LSeries (arithOfReal g) (LPhasePoint t)‖ ≤ ∑ n ∈ A, |g n|/(n : ℝ) := by
  rw [LSeries_finite_score g A t hs]
  unfold complexScore
  refine (norm_sum_le _ _).trans_eq ?_
  apply sum_congr rfl
  intro n hn
  rw [norm_mul,𝒱                            ,mul_one,𝒳                ,𝒬               ,abs_div]
  rw [abs_of_nonneg (show (0:ℝ) ≤ n by positivity)]

theorem smoothPart_LSeries_continuous (f : ArithmeticFunction ℝ) (N : ℕ)
    (h1 : f 1=1) (hm : ∀ m n : ℕ, f (m*n)=f m*f n) (hf : ∀ n : ℕ, |f n| ≤ 1) :
    Continuous (fun t : ℝ => LSeries (arithOfReal (smoothPart f N)) (LPhasePoint (2*Real.pi*t))) := by
  simp_rw [smoothPart_LSeries_product f N _ h1 hm hf]
  apply continuous_finset_prod
  intro p hp
  apply Continuous.inv₀
  · unfold twistedWeight
    fun_prop
  · intro t
    have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.one_lt_of_mem_primesLE hp)
    have hn : ‖twistedWeight f (2*Real.pi*t) p‖ < 1 := by
      rw [norm_twistedWeight]
      exact (div_lt_iff₀ (by linarith : (0:ℝ) < p)).2 (by simpa using (hf p).trans_lt hpR)
    intro hz
    have he : twistedWeight f (2*Real.pi*t) p = 1 := (sub_eq_zero.mp hz).symm
    simpa [he] using hn

theorem smoothed_product_halasz_limit (f : ArithmeticFunction ℝ)
    (h1 : f 1=1) (hm : ∀ m n : ℕ, f (m*n)=f m*f n) (hf : ∀ n : ℕ, |f n| ≤ 1)
    (Hdist : ∀ (T B : ℝ), ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime) ∧
        ∀ t ∈ Set.Icc (-T) T, B < ∑ p ∈ S, (1-f p*𝒦        (t*𝒜        p))/(p : ℝ))
    (a b : ℕ → ArithmeticFunction ℝ) (A B : ℕ → Finset ℕ)
    (hA : ∀ N, A N ⊆ Icc 1 N) (hB : ∀ N, B N ⊆ Icc 1 N)
    (ha : ∀ N n, n ∉ A N → a N n=0) (hb : ∀ N n, n ∉ B N → b N n=0)
    (K : ℝ) (hK : 0 ≤ K)
    (hca : ∀ᶠ N : ℕ in atTop, ∀ n ∈ A N, |a N n| ≤ (K/𝒜        N)*Λ n)
    (hcb : ∀ N n, n∈B N → |b N n| ≤ Λ n)
    (h : SchwartzMap ℝ ℂ) :
    Tendsto (fun N : ℕ => ∫ t : ℝ,
      LSeries (arithOfReal (a N)) (LPhasePoint (2*Real.pi*t)) *
      LSeries (arithOfReal (b N)) (LPhasePoint (2*Real.pi*t)) *
      (LSeries (arithOfReal (smoothPart f N)) (LPhasePoint (2*Real.pi*t)) / (𝒜        N : ℂ)) *
      𝒲           (((-2*Real.pi*t*𝒜        N : ℝ) : ℂ)*Complex.I) *
      (𝓕 (h : ℝ → ℂ)) t) atTop (𝓝 0) := by
  let U (N : ℕ) (t : ℝ) := LSeries (arithOfReal (a N)) (LPhasePoint (2*Real.pi*t))
  let V (N : ℕ) (t : ℝ) := LSeries (arithOfReal (b N)) (LPhasePoint (2*Real.pi*t))
  let F (N : ℕ) (t : ℝ) := LSeries (arithOfReal (smoothPart f N)) (LPhasePoint (2*Real.pi*t))
  let P (N : ℕ) (t : ℝ) := ‖U N t‖*‖V N t‖
  let Y (N : ℕ) (t : ℝ) := ‖F N t‖ / 𝒜        N
  let W (t : ℝ) := ‖(𝓕 (h : ℝ → ℂ)) t‖
  have hlog0 (N : ℕ) : 0 ≤ 𝒜        (N : ℝ) := by
    rcases eq_or_ne N 0 with rfl | hn
    · simp
    · exact 𝒯               (by exact_mod_cast 𝒹.2                      hn)
  have hp (N : ℕ) (t : ℝ) : 0 ≤ P N t := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hy (N : ℕ) (t : ℝ) : 0 ≤ Y N t := div_nonneg (norm_nonneg _) (hlog0 N)
  have hw (t : ℝ) : 0 ≤ W t := norm_nonneg _
  have hcontU (N : ℕ) : Continuous (U N) := continuous_finite_LScore _ _ (ha N)
  have hcontV (N : ℕ) : Continuous (V N) := continuous_finite_LScore _ _ (hb N)
  have hcontF (N : ℕ) : Continuous (F N) := smoothPart_LSeries_continuous f N h1 hm hf
  have hcontP (N : ℕ) : Continuous (P N) := (hcontU N).norm.mul (hcontV N).norm
  have hcontY (N : ℕ) : Continuous (Y N) := (hcontF N).norm.div_const _
  obtain ⟨Env,hEnv0,hEnv,hWe⟩ := schwartz_cell_envelope (𝓕 h)
  let C := cellScoreConstant*(K^2+1)
  let G := 2*𝒢        4
  have hCe : 0 ≤ C := mul_nonneg cellScoreConstant_nonneg (by positivity)
  have hGe : 0 ≤ G := by dsimp [G]; positivity
  have hY : ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, Y N t ≤ G :=
    (smoothLSeries_normalized_global f h1 hm hf).mono (fun N h t => h _)
  have hYloc (k : ℤ) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ N : ℕ in atTop, ∀ t : ℝ,
        t ∈ Set.Icc (k : ℝ) ((k : ℝ)+1) → Y N t ≤ ε := by
    let T := 2*Real.pi*(|(k : ℝ)|+1)
    have hD := smoothLSeries_normalized_local f (Set.Icc (-T) T) h1 hm hf (Hdist T) ε hε
    filter_upwards [hD] with N hN t ht
    apply (hN (2*Real.pi*t) ?_).le
    have ht' : |t| ≤ |(k : ℝ)|+1 := by
      apply abs_le.mpr
      constructor <;> linarith [ht.1,ht.2,le_abs_self (k : ℝ),neg_le_abs (k : ℝ)]
    have hh := (abs_le.mp ht')
    have hπ : 0 ≤ 2*Real.pi := by positivity
    exact ⟨by dsimp [T]; nlinarith [mul_le_mul_of_nonneg_left hh.1 hπ],
      mul_le_mul_of_nonneg_left hh.2 hπ⟩
  have hP : ∀ᶠ N : ℕ in atTop, ∀ k : ℤ,
      (∫ t in (k : ℝ)..((k : ℝ)+1), P N t) ≤ C := by
    have hLg : ∀ᶠ N : ℕ in atTop, 1 ≤ 𝒜        (N : ℝ) :=
      (𝓏.comp                      tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
    filter_upwards [hca,hLg,eventually_ge_atTop 2] with N hα hL hN k
    exact mangoldt_two_score_cell _ _ _ _ N K (by omega) hL hK (hA N) (hB N)
      (ha N) (hb N) hα (hcb N) k
  have hiF (N : ℕ) : Integrable (fun t : ℝ => W t*Y N t*P N t) := by
    let aN := ∑ n ∈ A N, |a N n|/(n : ℝ)
    let bN := ∑ n ∈ B N, |b N n|/(n : ℝ)
    let fN := (∏ p ∈ N.primesLE, (1-(p : ℝ)⁻¹)⁻¹) / 𝒜        N
    have ha0 : 0 ≤ aN := sum_nonneg (fun _ _ => by positivity)
    have hb0 : 0 ≤ bN := sum_nonneg (fun _ _ => by positivity)
    have H (t : ℝ) : Y N t ≤ fN := div_le_div_of_nonneg_right
      (smoothLSeries_global_le f N _ h1 hm hf) (hlog0 N)
    have hF0 : 0 ≤ fN := (hy N 0).trans (H 0)
    have hWi : Integrable W := (𝓕 h).integrable.norm
    refine (hWi.mul_const (fN*(aN*bN))).mono' ?_ ?_
    · exact ((𝓕 h).continuous.norm.mul (hcontY N) |>.mul (hcontP N)).aestronglyMeasurable
    · exact Eventually.of_forall fun t => by
        rw [𝒬               , abs_of_nonneg (mul_nonneg (mul_nonneg (hw t) (hy N t)) (hp N t))]
        have ha' : ‖U N t‖ ≤ aN := finite_LScore_norm_le _ _ (ha N) _
        have hb' : ‖V N t‖ ≤ bN := finite_LScore_norm_le _ _ (hb N) _
        have hPQ : P N t ≤ aN*bN := mul_le_mul ha' hb' (norm_nonneg _) ha0
        calc
          W t*Y N t*P N t ≤ (W t*fN)*(aN*bN) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (H t) (hw t)) hPQ (hp N t)
              (mul_nonneg (hw t) hF0)
          _ = W t*(fN*(aN*bN)) := by ring
  have hlimit := band_dominated_integral_limit P Y W Env C G hp hy hw hEnv0 hEnv hCe hGe
    hWe hY hYloc hP (fun N k => (hcontP N).intervalIntegrable ..) hiF
  refine complex_integral_limit_of_real_majorant _ _ hiF ?_ ?_ hlimit
  · intro N
    have hph : Continuous (fun t : ℝ => 𝒲           (((-2*Real.pi*t*𝒜        N : ℝ) : ℂ)*Complex.I)) := by fun_prop
    exact (((hcontU N).mul (hcontV N)).mul ((hcontF N).div_const _) |>.mul hph |>.mul
      (𝓕 h).continuous).aestronglyMeasurable
  · intro N t
    simp only [norm_mul,norm_div,𝒱                            ,mul_one,𝒳                ,
      𝒬               ,abs_of_nonneg (hlog0 N)]
    dsimp [U,V,F,P,Y,W]
    apply le_of_eq
    ring

end

/- Source section: 239-triple-mellin-integral.lean -/
section


open Finset MeasureTheory
open scoped FourierTransform

noncomputable def phase (y t : ℝ) : ℂ :=
  𝒲           (((2*Real.pi*t*y : ℝ) : ℂ)*Complex.I)

theorem norm_phase (y t : ℝ) : ‖phase y t‖ = 1 :=
  𝒱                             _

theorem phase_sub (x y t : ℝ) : phase (x-y) t = phase x t * phase (-y) t := by
  unfold phase
  rw [← 𝓑              ]
  have he : 2*Real.pi*t*(x-y) = 2*Real.pi*t*x + 2*Real.pi*t*(-y) := by ring
  rw [he, 𝓗                 , add_mul]

theorem integrable_fourier_phase (h : SchwartzMap ℝ ℂ) (y : ℝ) :
    Integrable (fun t : ℝ => phase y t * (𝓕 (h : ℝ → ℂ)) t) := by
  have hf : Integrable (𝓕 (h : ℝ → ℂ)) := (𝓕 h).integrable
  refine hf.bdd_mul ?_ (c := (1 : ℝ)) ?_
  · exact (show Continuous (fun t : ℝ => phase y t) by unfold phase; fun_prop).aestronglyMeasurable
  · exact 𝒻                           fun t => (norm_phase y t).le

theorem schwartz_phase_inversion (h : SchwartzMap ℝ ℂ) (y : ℝ) :
    h y = ∫ t : ℝ, phase y t * (𝓕 (h : ℝ → ℂ)) t := by
  have hf : Integrable (𝓕 (h : ℝ → ℂ)) := (𝓕 h).integrable
  have he := h.integrable.fourierInv_fourier_eq hf h.continuous.continuousAt (v := y)
  rw [𝕵                  ] at he
  rw [← he]
  apply integral_congr_ae
  exact 𝒻                           fun t => by
    simp only [phase, smul_eq_mul, RCLike.inner_apply, show (starRingEnd ℝ) t = t from rfl, 𝒵                 ]
    congr 1
    ring

theorem finite_smoothed_mellin {ι : Type*} (A : Finset ι) (w : ι → ℂ) (freq : ι → ℝ)
    (shift : ℝ) (h : SchwartzMap ℝ ℂ) :
    (∑ n ∈ A, w n * h (freq n-shift)) =
      ∫ t : ℝ, ((∑ n ∈ A, w n*phase (freq n) t)*phase (-shift) t)*(𝓕 (h : ℝ → ℂ)) t := by
  have hs : (fun t : ℝ => ((∑ n ∈ A, w n*phase (freq n) t)*phase (-shift) t)*(𝓕 (h : ℝ → ℂ)) t)
      = fun t : ℝ => ∑ n ∈ A, w n*(phase (freq n-shift) t*(𝓕 (h : ℝ → ℂ)) t) := by
    funext t
    rw [sum_mul, sum_mul]
    apply sum_congr rfl
    intro n hn
    rw [phase_sub]
    ring
  rw [hs, integral_finsetSum A]
  · apply sum_congr rfl
    intro n hn
    rw [integral_const_mul, ← schwartz_phase_inversion]
  · intro n hn
    exact (integrable_fourier_phase h _).const_mul _


theorem smoothed_mellin {ι : Type*} [Countable ι] (w : ι → ℂ) (freq : ι → ℝ)
    (shift : ℝ) (h : SchwartzMap ℝ ℂ) (hw : Summable (fun a => ‖w a‖)) :
    (∑' n : ι, w n * h (freq n-shift)) =
      ∫ t : ℝ, ((∑' n : ι, w n*phase (freq n) t)*phase (-shift) t)*(𝓕 (h : ℝ → ℂ)) t := by
  let F (n : ι) (t : ℝ) := w n*(phase (freq n-shift) t*(𝓕 (h : ℝ → ℂ)) t)
  have hi (n : ι) : Integrable (F n) := (integrable_fourier_phase h _).const_mul _
  have hs : Summable (fun n : ι => ∫ t : ℝ, ‖F n t‖) := by
    have he (n : ι) : (∫ t : ℝ, ‖F n t‖) = ‖w n‖ * (∫ t : ℝ, ‖(𝓕 (h : ℝ → ℂ)) t‖) := by
      simp only [F, norm_mul, norm_phase, one_mul, integral_const_mul]
    exact (hw.mul_right _).congr (fun n => (he n).symm)
  calc
    _ = ∑' n : ι, ∫ t : ℝ, F n t := by
      apply tsum_congr
      intro n
      rw [schwartz_phase_inversion h (freq n-shift), ← integral_const_mul]
    _ = ∫ t : ℝ, ∑' n : ι, F n t := integral_tsum_of_summable_integral_norm hi hs
    _ = _ := by
      apply integral_congr_ae
      exact 𝒻                           fun t => by
        simp only [F, phase_sub]
        simp_rw [← mul_assoc]
        rw [tsum_mul_right, tsum_mul_right]


open Finset

open scoped ContDiff
noncomputable def cutoffBump (ε : ℝ) (he : 0 < ε) (hE : ε < 1/4) :
    ContDiffBump (1/2 : ℝ) :=
  ⟨1/2-ε, 1/2-ε/2, by linarith, by linarith⟩

theorem cutoffBump_one (ε : ℝ) (he : 0 < ε) (hE : ε < 1/4)
    (x : ℝ) (hx : ε ≤ x) (hX : x ≤ 1-ε) :
    cutoffBump ε he hE x = 1 := by
  apply ContDiffBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, 𝔳           , abs_le]
  dsimp [cutoffBump]
  constructor <;> linarith

theorem cutoffBump_zero_outside (ε : ℝ) (he : 0 < ε) (hE : ε < 1/4)
    (x : ℝ) (hx : x ≤ ε/2 ∨ 1-ε/2 ≤ x) :
    cutoffBump ε he hE x = 0 := by
  apply ContDiffBump.zero_of_le_dist
  rw [𝔳           ]
  dsimp [cutoffBump]
  rcases hx with hx | hx
  · linarith [neg_le_abs (x-1/2)]
  · linarith [le_abs_self (x-1/2)]

noncomputable def cutoffMellinFun (ε : ℝ) (he : 0 < ε) (hE : ε < 1/4)
    (y : ℝ) : ℂ :=
  ((𝒢        y * cutoffBump ε he hE (𝒢        y) : ℝ) : ℂ)

theorem cutoffMellinFun_compact (ε : ℝ) (he : 0 < ε) (hE : ε < 1/4) :
    HasCompactSupport (cutoffMellinFun ε he hE) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := 𝒜        (ε/2)) (b := 𝒜        (1-ε/2)))
  intro y hy
  have hp : 0 < ε/2 := by linarith
  have hq : 0 < 1-ε/2 := by linarith
  have hnonzero : cutoffBump ε he hE (𝒢        y) ≠ 0 := by
    intro h
    exact hy (by simp [cutoffMellinFun,h])
  constructor
  · by_contra! h
    have hx : 𝒢        y ≤ ε/2 := by
      rw [← 𝒸            hp]
      exact 𝒾.mpr               h.le
    exact hnonzero (cutoffBump_zero_outside ε he hE _ (Or.inl hx))
  · by_contra! h
    have hx : 1-ε/2 ≤ 𝒢        y := by
      rw [← 𝒸            hq]
      exact 𝒾.mpr               h.le
    exact hnonzero (cutoffBump_zero_outside ε he hE _ (Or.inr hx))

noncomputable def cutoffMellinSchwartz (ε : ℝ) (he : 0 < ε) (hE : ε < 1/4) :
    SchwartzMap ℝ ℂ :=
  (cutoffMellinFun_compact ε he hE).toSchwartzMap (by
    unfold cutoffMellinFun
    apply 𝕍.contDiff.comp                
    exact 𝔙.mul                 ((cutoffBump ε he hE).contDiff.comp 𝔙                ))


open Finset

theorem cutoff_discrete_error (a : ℕ → ℝ) (B ε : ℝ) (N : ℕ)
    (hN : 0 < N) (he : 0 < ε) (hE : ε < 1/4)
    (hB : 0 ≤ B) (ha : ∀ n ∈ Icc 1 N, |a n| ≤ B) :
    |(∑ n ∈ Icc 1 N, a n) -
       (∑ n ∈ Icc 1 N, a n * cutoffBump ε he hE ((n : ℝ)/N))|
      ≤ (2*(ε*N)+2)*B := by
  classical
  let Q := Icc 1 N
  let bad := Q.filter (fun n : ℕ => (n : ℝ) < ε*N ∨ (1-ε)*N < n)
  let K := ⌊ε*(N : ℝ)⌋₊
  have hNR : (0 : ℝ) < N := 𝒪.mpr            hN
  have hK : (K : ℝ) ≤ ε*N := Nat.floor_le (by positivity)
  have hcard : bad.card ≤ K+1+(K+1) := by
    let low := Q.filter (fun n : ℕ => (n : ℝ) < ε*N)
    let high := Q.filter (fun n : ℕ => (1-ε)*N < n)
    have heq : bad = low∪high := by
      ext n
      simp [bad,low,high,and_or_left]
    have hl : low ⊆ range (K+1) := by
      intro n hn
      obtain ⟨h1,h2⟩ := mem_filter.mp hn
      exact mem_range.mpr (𝒿                 ((𝓶               
        (show 0 ≤ ε*(N : ℝ) by positivity)).2 h2.le))
    have hh : high.image (fun n => N-n) ⊆ range (K+1) := by
      intro d hd
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hd
      obtain ⟨h1,h2⟩ := mem_filter.mp hn
      have hle := (mem_Icc.mp h1).2
      have hr : ((N-n : ℕ) : ℝ) ≤ ε*N := by
        rw [Nat.cast_sub hle]
        nlinarith
      exact mem_range.mpr (𝒿                 ((𝓶               
        (show 0 ≤ ε*(N : ℝ) by positivity)).2 hr))
    have hinj : 𝔹         (fun n : ℕ => N-n) (high : Set ℕ) := by
      intro n hn m hm hnm
      change N-n = N-m at hnm
      have hn' := (mem_Icc.mp (mem_filter.mp hn).1).2
      have hm' := (mem_Icc.mp (mem_filter.mp hm).1).2
      omega
    have hc₁ : low.card ≤ K+1 := by simpa using card_le_card hl
    have hc₂ : high.card ≤ K+1 := by
      rw [← card_image_of_injOn hinj]
      simpa using card_le_card hh
    rw [heq]
    exact (card_union_le _ _).trans (Nat.add_le_add hc₁ hc₂)
  have hcardR : (bad.card : ℝ) ≤ 2*(ε*N)+2 := by
    have hc : (bad.card : ℝ) ≤ (K : ℝ)+1+((K : ℝ)+1) := by exact_mod_cast hcard
    linarith
  let b := cutoffBump ε he hE
  have hterm (n : ℕ) (hn : n ∈ Q) :
      |a n-a n*b ((n : ℝ)/N)| ≤ if n∈bad then B else 0 := by
    by_cases hbad : n ∈ bad
    · rw [if_pos hbad]
      have h0 : 0 ≤ b ((n : ℝ)/N) := b.nonneg
      have h1 : b ((n : ℝ)/N) ≤ 1 := b.le_one
      rw [show a n-a n*b ((n : ℝ)/N)=a n*(1-b ((n : ℝ)/N)) by ring,
        abs_mul, abs_of_nonneg (show 0 ≤ 1-b ((n : ℝ)/N) by linarith)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith)).trans (ha n hn)
    · rw [if_neg hbad]
      have h : ¬((n : ℝ) < ε*N ∨ (1-ε)*N < n) := fun hx => hbad (mem_filter.mpr ⟨hn,hx⟩)
      have hL : ε ≤ (n : ℝ)/N := (le_div_iff₀ hNR).2 (le_of_not_gt fun hx => h (Or.inl hx))
      have hU : (n : ℝ)/N ≤ 1-ε := (div_le_iff₀ hNR).2 (le_of_not_gt fun hx => h (Or.inr hx))
      rw [show b ((n : ℝ)/N) = 1 from cutoffBump_one ε he hE _ hL hU]
      simp
  change |(∑ n ∈ Q, a n) - (∑ n ∈ Q, a n*b ((n : ℝ)/N))| ≤ _
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ Q, |a n-a n*b ((n : ℝ)/N)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Q, if n∈bad then B else 0 := sum_le_sum hterm
    _ = (bad.card : ℝ)*B := by
      rw [← sum_filter]
      have h : Q.filter (fun n => n∈bad) = bad := by
        ext n
        simp only [mem_filter]
        exact ⟨fun hn=>hn.2, fun hn=>⟨(mem_filter.mp hn).1,hn⟩⟩
      rw [h]
      simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcardR hB


theorem smoothed_triple_integral (a b c : ArithmeticFunction ℂ) (N : ℕ) (h : SchwartzMap ℝ ℂ)
    (ha : Summable (fun n : ℕ => ‖a n/(n : ℂ)‖))
    (hb : Summable (fun n : ℕ => ‖b n/(n : ℂ)‖))
    (hc : Summable (fun n : ℕ => ‖c n/(n : ℂ)‖))
    (hC : Summable (fun n : ℕ => ‖(a*(b*c)) n/(n : ℂ)‖)) :
    (∑' n : ℕ, ((a*(b*c)) n/(n : ℂ))*h (𝒜        n-𝒜        N)) =
      ∫ t : ℝ, (((LSeries a (LPhasePoint (2*Real.pi*t))) *
        (LSeries b (LPhasePoint (2*Real.pi*t))) *
        (LSeries c (LPhasePoint (2*Real.pi*t)))) *
        phase (-𝒜        N) t)*(𝓕 (h : ℝ → ℂ)) t := by
  rw [smoothed_mellin (fun n : ℕ => (a*(b*c)) n/(n : ℂ))
      (fun n : ℕ => 𝒜        n) (𝒜        N) h hC]
  apply integral_congr_ae
  exact 𝒻                           fun t => by
    have he : (∑' n : ℕ, (a*(b*c)) n/(n : ℂ)*phase (𝒜        n) t) =
        (∑' n : ℕ, LPhaseTerm (a*(b*c) : ArithmeticFunction ℂ) (2*Real.pi*t) n) := rfl
    change ((∑' n : ℕ, (a*(b*c)) n/(n : ℂ)*phase (𝒜        n) t)*phase (-𝒜        N) t)*(𝓕 (h : ℝ → ℂ)) t = _
    rw [he, triple_LSeries_phase a b c _ (phaseSummable _ _ ha)
      (phaseSummable _ _ hb) (phaseSummable _ _ hc)]
    simp only [← LSeries_phase]


theorem cutoff_weighted_coeff (d : ℕ → ℂ) (N : ℕ) (hN : N ≠ 0) (ε : ℝ)
    (he : 0 < ε) (hE : ε < 1/4) :
    (∑' n : ℕ, (d n/(n : ℂ))*cutoffMellinSchwartz ε he hE (𝒜        n-𝒜        N)) =
      (∑ n ∈ Icc 1 N, d n*((cutoffBump ε he hE ((n : ℝ)/N) : ℝ) : ℂ))/(N : ℂ) := by
  have hNR : (0 : ℝ) < N := 𝒪.mpr            (𝒶                  hN)
  rw [tsum_eq_sum (s := Icc 1 N)]
  · rw [div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro n hn
    have hnR : (0 : ℝ) < n := 𝒪.mpr            (mem_Icc.mp hn).1
    have hx : 𝒢        (𝒜        (n : ℝ)-𝒜        N) = (n : ℝ)/N := by
      rw [𝔱           , 𝒸            hnR, 𝒸            hNR]
    change (d n/(n : ℂ)) *
      (((𝒢        (𝒜        (n : ℝ)-𝒜        N)*cutoffBump ε he hE
        (𝒢        (𝒜        (n : ℝ)-𝒜        N))) : ℝ) : ℂ) = _
    rw [hx, 𝒵                 , 𝓉                 , 𝒴                     , 𝒴                     ]
    have hnC : (n : ℂ) ≠ 0 := 𝓁.mpr                (𝔵            (mem_Icc.mp hn).1)
    have hNC : (N : ℂ) ≠ 0 := 𝓁.mpr                hN
    field_simp
  · intro n hn
    by_cases hzero : n = 0
    · simp [hzero]
    have hgt : N < n := by
      by_contra! h
      exact hn (mem_Icc.mpr ⟨𝒹.mpr                      hzero,h⟩)
    have hnR : (0 : ℝ) < n := 𝒪.mpr            (𝒶                  hzero)
    have hx : 𝒢        (𝒜        (n : ℝ)-𝒜        N) = (n : ℝ)/N := by
      rw [𝔱           , 𝒸            hnR, 𝒸            hNR]
    have hratio : (1 : ℝ) ≤ (n : ℝ)/N := (one_le_div hNR).2 (by exact_mod_cast hgt.le)
    have hz : cutoffBump ε he hE ((n : ℝ)/N) = 0 :=
      cutoffBump_zero_outside ε he hE _ (Or.inr (by linarith))
    change (d n/(n : ℂ)) *
      (((𝒢        (𝒜        (n : ℝ)-𝒜        N)*cutoffBump ε he hE
        (𝒢        (𝒜        (n : ℝ)-𝒜        N))) : ℝ) : ℂ) = 0
    rw [hx,hz]
    simp

end

/- Source section: 239-sharp-approx.lean -/
section


/- Source section: 239-mean-expansion.lean -/
section


open Finset
open scoped ArithmeticFunction

noncomputable def logWeighted (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => f n * 𝒜        n, by simp⟩

noncomputable def mangoldtWeighted (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => f n * Λ n, by simp⟩

theorem logWeighted_convolution (f g : ArithmeticFunction ℝ) :
    logWeighted (f*g) = logWeighted f * g + f * logWeighted g := by
  ext n
  change ((f*g) n) * 𝒜        n = (logWeighted f*g) n + (f*logWeighted g) n
  simp only [𝒩                           , sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro u hu
  obtain ⟨hp,hN⟩ := 𝓹.mp                            hu
  have hm : u.1 ≠ 0 := fun h => hN (by simpa [h] using hp.symm)
  have hn : u.2 ≠ 0 := fun h => hN (by simpa [h] using hp.symm)
  change f u.1 * g u.2 * 𝒜        n =
    (f u.1 * 𝒜        u.1) * g u.2 + f u.1 * (g u.2 * 𝒜        u.2)
  rw [← hp, 𝔄           , 𝓾            (𝓁.mpr                hm) (𝓁.mpr                hn)]
  ring

theorem complete_log_convolution (f : ArithmeticFunction ℝ)
    (hf : ∀ a b : ℕ, f (a*b) = f a * f b) :
    logWeighted f = mangoldtWeighted f * f := by
  ext n
  change f n * 𝒜        n = (mangoldtWeighted f * f) n
  rw [← 𝔡                                 , mul_sum, 𝒩                           ,
    𝓅                            (fun a b => mangoldtWeighted f a * f b)]
  apply sum_congr rfl
  intro d hd
  have hdvd := (𝓵.mp                hd).1
  have hmul : d * (n/d) = n := 𝔖                   hdvd
  change f n * Λ d = f d * Λ d * f (n/d)
  conv_lhs => rw [← hmul, hf]
  ring

theorem complete_log_square_convolution (f : ArithmeticFunction ℝ)
    (hf : ∀ a b : ℕ, f (a*b) = f a * f b) :
    logWeighted (logWeighted f) =
      logWeighted (mangoldtWeighted f) * f + mangoldtWeighted f * (mangoldtWeighted f*f) := by
  calc
    _ = logWeighted (mangoldtWeighted f * f) := congrArg logWeighted (complete_log_convolution f hf)
    _ = logWeighted (mangoldtWeighted f) * f + mangoldtWeighted f * logWeighted f :=
      logWeighted_convolution _ _
    _ = _ := by rw [complete_log_convolution f hf]


theorem log_step_bound (n : ℕ) (hn : n ≠ 0) :
    (n : ℝ) * (𝒜        (n+1 : ℝ) - 𝒜        n) ≤ 1 := by
  have hnR : (0 : ℝ) < n := 𝒪.mpr            (𝒶                  hn)
  rw [← 𝔰            (by positivity) hnR.ne']
  have he : 0 < (n+1 : ℝ)/(n : ℝ) := by positivity
  have h := 𝕲                          he
  apply (mul_le_mul_of_nonneg_left h hnR.le).trans
  rw [show (n+1 : ℝ)/(n : ℝ)-1 = 1/(n : ℝ) by
    field_simp
    ring]
  rw [mul_one_div_cancel hnR.ne']

theorem sum_log_error (N : ℕ) :
    ∑ n ∈ Icc 1 N, (𝒜        (N : ℝ) - 𝒜        n) ≤ (N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hs : Icc 1 (N+1) = insert (N+1) (Icc 1 N) := by
      ext n
      simp only [mem_Icc, mem_insert]
      omega
    rw [hs, sum_insert (by simp)]
    rw [show 𝒜        ((N+1 : ℕ) : ℝ) - 𝒜        ((N+1 : ℕ) : ℝ) = 0 by exact sub_self _, zero_add]
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    have he : (∑ n ∈ Icc 1 N, (𝒜        ((N+1 : ℕ) : ℝ) - 𝒜        n)) =
        (∑ n ∈ Icc 1 N, (𝒜        (N : ℝ) - 𝒜        n)) +
          (N : ℝ) * (𝒜        (N+1 : ℝ) - 𝒜        N) := by
      have hterm : ∀ n : ℕ,
          𝒜        ((N+1 : ℕ) : ℝ) - 𝒜        n =
          (𝒜        (N : ℝ) - 𝒜        n) + (𝒜        (N+1 : ℝ) - 𝒜        N) := by
        intro n; rw [𝔅           , 𝔶           ]; ring
      rw [show (∑ n ∈ Icc 1 N, (𝒜        ((N+1 : ℕ) : ℝ) - 𝒜        n)) =
        ∑ n ∈ Icc 1 N, ((𝒜        (N : ℝ) - 𝒜        n) +
          (𝒜        (N+1 : ℝ) - 𝒜        N)) from sum_congr rfl fun n _ => hterm n]
      rw [sum_add_distrib]
      simp [nsmul_eq_mul]
      ring
    rw [he, 𝔅           , 𝔶           ]
    exact add_le_add ih (log_step_bound N hN)

theorem linear_log_weight_error (f : ℕ → ℝ) (hf : ∀ n ≥ 1, |f n| ≤ 1) (N : ℕ) :
    |𝒜        (N : ℝ) * (∑ n ∈ Icc 1 N, f n) -
        (∑ n ∈ Icc 1 N, f n * 𝒜        n)| ≤ (N : ℝ) := by
  rw [mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ Icc 1 N, |𝒜        (N : ℝ) * f n - f n * 𝒜        n| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Icc 1 N, (𝒜        (N : ℝ) - 𝒜        n) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hn1,hnN⟩ := mem_Icc.mp hn
      have hnR : (0 : ℝ) < n := 𝒪.mpr            (by omega)
      have hnd : 0 ≤ 𝒜        (N : ℝ) - 𝒜        n :=
        sub_nonneg.mpr (𝓃               hnR (by exact_mod_cast hnN))
      rw [show 𝒜        (N : ℝ) * f n - f n * 𝒜        n =
        f n * (𝒜        (N : ℝ) - 𝒜        n) by ring, abs_mul, abs_of_nonneg hnd]
      exact mul_le_of_le_one_left hnd (hf n hn1)
    _ ≤ _ := sum_log_error N


open Filter Finset
open scoped Topology

noncomputable def sumTo (f : ArithmeticFunction ℝ) (N : ℕ) := ∑ n ∈ Icc 1 N, f n

theorem complete_first_mean_expansion (f : ArithmeticFunction ℝ) (N : ℕ)
    (hf : ∀ m n : ℕ, f (m*n) = f m * f n)
    (hb : ∀ n : ℕ, |f n| ≤ 1) :
    |𝒜        (N : ℝ)*sumTo f N -
        (∑ d ∈ range (N+1), mangoldtWeighted f d*sumTo f (N/d))| ≤ (N : ℝ) := by
  have hsum := convolution_sum (mangoldtWeighted f) f N
  rw [← complete_log_convolution f hf] at hsum
  unfold sumTo
  rw [← hsum]
  exact linear_log_weight_error f (fun n _ => hb n) N

theorem abs_sumTo_le (f : ArithmeticFunction ℝ) (hb : ∀ n : ℕ, |f n| ≤ 1) (N : ℕ) :
    |sumTo f N| ≤ (N : ℝ) := by
  unfold sumTo
  calc
    _ ≤ ∑ n ∈ Icc 1 N, |f n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Icc 1 N, (1 : ℝ) := sum_le_sum fun n _ => hb n
    _ = _ := by simp

open scoped ArithmeticFunction

theorem complete_second_mean_expansion_error (f : ArithmeticFunction ℝ) (N : ℕ) (P : Finset ℕ)
    (hf : ∀ m n : ℕ, f (m*n) = f m * f n)
    (hb : ∀ n : ℕ, |f n| ≤ 1)
    (hp : ∀ d ∈ P, 0 < d ∧ 1 < N/d) :
    |(∑ d ∈ P, mangoldtWeighted f d*sumTo f (N/d)) -
        (∑ d ∈ P, (mangoldtWeighted f d/𝒜        ((N/d : ℕ) : ℝ)) *
          ∑ q ∈ range (N/d+1), mangoldtWeighted f q*sumTo f ((N/d)/q))| ≤
      ∑ d ∈ P, (Λ d * ((N/d : ℕ) : ℝ)) / 𝒜        ((N/d : ℕ) : ℝ) := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  let Q := N/d
  let c := mangoldtWeighted f d
  let S := sumTo f Q
  let A := ∑ q ∈ range (Q+1), mangoldtWeighted f q*sumTo f (Q/q)
  let L := 𝒜        (Q : ℝ)
  have hL : 0 < L := 𝒽            (by exact_mod_cast (hp d hd).2)
  have h0 : |L*S-A| ≤ Q := complete_first_mean_expansion f Q hf hb
  have hc : |c| ≤ Λ d := by
    change |f d*Λ d| ≤ Λ d
    rw [abs_mul, abs_of_nonneg (𝒞                                     (n:=d))]
    exact mul_le_of_le_one_left 𝒞                                     (hb d)
  change |c*S - (c/L)*A| ≤ (Λ d * (Q : ℝ))/L
  have he : c*S - (c/L)*A = (c*(L*S-A))/L := by
    field_simp
  rw [he, abs_div, abs_mul, abs_of_pos hL]
  exact div_le_div_of_nonneg_right
    (mul_le_mul hc h0 (abs_nonneg _) 𝒞                                    ) hL.le


noncomputable def restrictArith (f : ArithmeticFunction ℝ) (P : Finset ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ∈ P then f n else 0, by simp⟩

theorem convolution_sum_restrict (a b : ArithmeticFunction ℝ) (P : Finset ℕ) (N : ℕ)
    (hP : P ⊆ range (N+1)) :
    sumTo (restrictArith a P*b) N = ∑ d ∈ P, a d*sumTo b (N/d) := by
  unfold sumTo
  rw [convolution_sum]
  simp only [restrictArith]
  change (∑ d ∈ range (N+1), (if d∈P then a d else 0) * ∑ n ∈ Icc 1 (N/d), b n) = _
  simp_rw [ite_mul, zero_mul, ← sum_filter]
  have hF : (range (N+1)).filter (fun d => d∈P) = P := by
    ext d
    exact ⟨fun hd => (mem_filter.mp hd).2, fun hd => mem_filter.mpr ⟨hP hd,hd⟩⟩
  rw [hF]

noncomputable def mangoldtLogDenom (f : ArithmeticFunction ℝ) (N : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => mangoldtWeighted f d/𝒜        ((N/d : ℕ) : ℝ), by simp⟩

theorem complete_second_expansion_is_triple (f : ArithmeticFunction ℝ) (N : ℕ) (P : Finset ℕ)
    (hP : P ⊆ range (N+1)) :
    (∑ d ∈ P, (mangoldtWeighted f d/𝒜        ((N/d : ℕ) : ℝ)) *
          ∑ q ∈ range (N/d+1), mangoldtWeighted f q*sumTo f ((N/d)/q)) =
      sumTo (restrictArith (mangoldtLogDenom f N) P * (mangoldtWeighted f * f)) N := by
  rw [convolution_sum_restrict (mangoldtLogDenom f N) (mangoldtWeighted f * f) P N hP]
  apply sum_congr rfl
  intro d hd
  change (mangoldtLogDenom f N) d * _ = (mangoldtLogDenom f N) d * _
  congr 1
  unfold sumTo
  rw [convolution_sum]

end

/- Source section: 239-discarded-divisors.lean -/
section


open Filter Finset
open scoped Topology

open scoped ArithmeticFunction
open Finset
open scoped ArithmeticFunction
noncomputable def largeDenominatorSet (N : ℕ) (η : ℝ) : Finset ℕ :=
  (Icc 1 N).filter (fun d : ℕ => η*𝒜        N ≤ 𝒜        ((N/d : ℕ) : ℝ))

theorem largeDenominator_properties (N : ℕ) (η : ℝ) (hN : 1 < N) (hη : 0 < η)
    (d : ℕ) (hd : d ∈ largeDenominatorSet N η) :
    0 < d ∧ d ≤ N ∧ 1 < N/d ∧ η*𝒜        N ≤ 𝒜        ((N/d : ℕ) : ℝ) := by
  obtain ⟨hdI,hlog⟩ := mem_filter.mp hd
  obtain ⟨hd1,hdN⟩ := mem_Icc.mp hdI
  have hpos : 0 < η*𝒜        (N : ℝ) := mul_pos hη (𝒽            (by exact_mod_cast hN))
  have hl1 := hpos.trans_le hlog
  have hl : (1 : ℝ) < ((N/d : ℕ) : ℝ) :=
    (𝕱                (show 0 ≤ ((N/d : ℕ) : ℝ) by positivity)).mp hl1
  exact ⟨hd1,hdN,by exact_mod_cast hl,hlog⟩

theorem log_div_floor_lower (N d : ℕ) (hd : 0 < d) (hND : d ≤ N) :
    𝒜        (N : ℝ) - 𝒜        2 - 𝒜        (d : ℝ) ≤ 𝒜        ((N/d : ℕ) : ℝ) := by
  have hdR : (0 : ℝ) < d := 𝒪.mpr            hd
  have hNR : (0 : ℝ) < N := 𝒪.mpr            (hd.trans_le hND)
  have hdiv := 𝓃               (div_pos hNR (mul_pos (by norm_num) hdR))
    (half_div_le_floor N d hd hND)
  rwa [𝔰            hNR.ne' (by positivity), 𝓾            (by norm_num : (2:ℝ) ≠ 0) hdR.ne',
    ← sub_sub] at hdiv

theorem discarded_divisors_mass (N : ℕ) (η : ℝ) (hN : 1 < N) (hη : 0 < η) :
    (∑ d ∈ Icc 1 N \ largeDenominatorSet N η, Λ d/(d : ℝ)) ≤
      (η*𝒜        N+𝒜        2+2)*((𝒜        4+4)*𝒢        1) := by
  classical
  let lo := 𝒜        (N : ℝ) - 𝒜        2 - η*𝒜        N
  have hlN : 0 < 𝒜        (N : ℝ) := 𝒽            (by exact_mod_cast hN)
  have hlo : lo ≤ 𝒜        N := by
    dsimp [lo]
    linarith [mul_nonneg hη.le hlN.le, 𝒯               (show (1:ℝ) ≤ 2 by norm_num)]
  have hA (d : ℕ) (hd : d ∈ Icc 1 N \ largeDenominatorSet N η) :
      0 < d ∧ lo ≤ 𝒜        (d : ℝ) ∧ 𝒜        (d : ℝ) ≤ 𝒜        N := by
    obtain ⟨hdI,hnot⟩ := mem_sdiff.mp hd
    obtain ⟨hd1,hdN⟩ := mem_Icc.mp hdI
    have hg : 𝒜        ((N/d : ℕ) : ℝ) < η*𝒜        N := lt_of_not_ge
      (fun h => hnot (mem_filter.mpr ⟨hdI,h⟩))
    have hlog := log_div_floor_lower N d hd1 hdN
    refine ⟨hd1, ?_, 𝓃               (𝒪.mpr            hd1) (by exact_mod_cast hdN)⟩
    dsimp [lo]
    linarith
  refine (mangoldt_log_interval_mass _ lo _ hlo hA).trans_eq ?_
  dsimp [lo]
  ring

end

open Finset
open scoped ArithmeticFunction

noncomputable def outerScore (f : ArithmeticFunction ℝ) (N : ℕ) (η : ℝ) : ArithmeticFunction ℝ :=
  restrictArith (mangoldtLogDenom f N) (largeDenominatorSet N η)

noncomputable def innerScore (f : ArithmeticFunction ℝ) (N : ℕ) : ArithmeticFunction ℝ :=
  restrictArith (mangoldtWeighted f) (Icc 1 N)

theorem mangoldtWeighted_abs (f : ArithmeticFunction ℝ) (hb : ∀ n : ℕ, |f n| ≤ 1) (d : ℕ) :
    |mangoldtWeighted f d| ≤ Λ d := by
  change |f d*Λ d| ≤ Λ d
  rw [abs_mul,abs_of_nonneg (𝒞                                     (n := d))]
  exact mul_le_of_le_one_left 𝒞                                     (hb d)

theorem outerScore_bound (f : ArithmeticFunction ℝ) (hb : ∀ n, |f n| ≤ 1)
    (N : ℕ) (hN : 1 < N) (η : ℝ) (hη : 0 < η) (d : ℕ) :
    |outerScore f N η d| ≤ ((1/η)/𝒜        N)*Λ d := by
  have hlog : 0 < 𝒜        (N : ℝ) := 𝒽            (by exact_mod_cast hN)
  have hl : 0 < η*𝒜        N := mul_pos hη hlog
  change |if d ∈ largeDenominatorSet N η then mangoldtWeighted f d /
    𝒜        ((N/d : ℕ) : ℝ) else 0| ≤ _
  by_cases hd : d ∈ largeDenominatorSet N η
  · have h := (largeDenominator_properties N η hN hη d hd).2.2.2
    have hdpos := hl.trans_le h
    rw [if_pos hd,abs_div,abs_of_pos hdpos]
    calc
      _ ≤ Λ d / 𝒜        ((N/d : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (mangoldtWeighted_abs f hb d) hdpos.le
      _ ≤ Λ d / (η*𝒜        N) :=
        div_le_div_of_nonneg_left 𝒞                                     hl h
      _ = _ := by field_simp
  · rw [if_neg hd,abs_zero]
    exact mul_nonneg (div_nonneg (by positivity) hlog.le) 𝒞                                    

theorem innerScore_bound (f : ArithmeticFunction ℝ) (hb : ∀ n, |f n| ≤ 1)
    (N d : ℕ) : |innerScore f N d| ≤ Λ d := by
  change |if d∈Icc 1 N then mangoldtWeighted f d else 0| ≤ _
  split_ifs
  · exact mangoldtWeighted_abs f hb d
  · simpa using (𝒞                                     (n:=d))

theorem trimmed_first_error (f : ArithmeticFunction ℝ) (hb : ∀ n : ℕ, |f n| ≤ 1)
    (N : ℕ) (hN : 1 < N) (η : ℝ) (hη : 0 < η) :
    |(∑ d ∈ range (N+1), mangoldtWeighted f d*sumTo f (N/d)) -
       (∑ d ∈ largeDenominatorSet N η, mangoldtWeighted f d*sumTo f (N/d))|
     ≤ (N : ℝ)*((η*𝒜        N+𝒜        2+2)*((𝒜        4+4)*𝒢        1)) := by
  classical
  let P := largeDenominatorSet N η
  let Q := Icc 1 N
  have hP : P ⊆ Q := filter_subset _ _
  let w (d : ℕ) : ℝ := mangoldtWeighted f d*sumTo f (N/d)
  have hI : range (N+1) = insert 0 Q := by
    ext d
    simp [Q,𝔮              ]
    omega
  have hw : w 0 = 0 := by simp [w]
  have he : (∑ d ∈ range (N+1), w d) - (∑ d ∈ P, w d) = ∑ d ∈ Q \ P, w d := by
    rw [hI,sum_insert (by simp [Q]),hw,zero_add]
    have ht := sum_sdiff hP (f:=w)
    linarith
  change |(∑ d ∈ range (N+1), w d)-(∑ d ∈ P,w d)| ≤ _
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ Q \ P, (N : ℝ)*(Λ d/(d : ℝ)) := by
      apply sum_le_sum
      intro d hd
      have hdP := (mem_sdiff.mp hd).1
      have hd1 : 0 < d := (mem_Icc.mp hdP).1
      dsimp [w]
      rw [abs_mul]
      calc
        _ ≤ Λ d * ((N/d : ℕ) : ℝ) :=
          mul_le_mul (mangoldtWeighted_abs f hb d) (abs_sumTo_le f hb _) (abs_nonneg _)
            𝒞                                    
        _ ≤ Λ d*((N : ℝ)/(d : ℝ)) :=
          mul_le_mul_of_nonneg_left 𝓦               𝒞                                    
        _ = _ := by ring
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (discarded_divisors_mass N η hN hη) (𝒰               _)

end

/- Source section: 239-triple-coefficient-bound.lean -/
section

open Finset
open scoped ArithmeticFunction

theorem convolution_abs_le (a b A B : ArithmeticFunction ℝ)
    (ha : ∀ n : ℕ, |a n| ≤ A n) (hb : ∀ n : ℕ, |b n| ≤ B n) (n : ℕ) :
    |(a*b) n| ≤ (A*B) n := by
  simp only [𝒩                           ]
  calc
    _ ≤ ∑ d ∈ n.divisorsAntidiagonal, |a d.1 * b d.2| := abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply sum_le_sum
      intro d hd
      rw [abs_mul]
      exact mul_le_mul (ha _) (hb _) (abs_nonneg _) ((abs_nonneg _).trans (ha _))

theorem nonnegative_convolution (a b : ArithmeticFunction ℝ)
    (ha : ∀ n : ℕ, 0 ≤ a n) (hb : ∀ n : ℕ, 0 ≤ b n) (n : ℕ) :
    0 ≤ (a*b) n := by
  rw [𝒩                           ]
  exact sum_nonneg fun d _ => mul_nonneg (ha _) (hb _)

noncomputable def zetaReal : ArithmeticFunction ℝ := (𝓐                       : ArithmeticFunction ℝ)

theorem zetaReal_of_ne_zero (n : ℕ) (h : n ≠ 0) : zetaReal n = 1 := by
  simp [zetaReal, 𝓛                                h]

theorem zetaReal_complete (m n : ℕ) : zetaReal (m*n) = zetaReal m*zetaReal n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [zetaReal_of_ne_zero _ (mul_ne_zero hm hn), zetaReal_of_ne_zero _ hm, zetaReal_of_ne_zero _ hn]
  exact (one_mul _).symm

theorem mangoldtWeighted_zetaReal : mangoldtWeighted zetaReal = Λ := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  change zetaReal n*Λ n = Λ n
  rw [zetaReal_of_ne_zero _ hn, one_mul]

theorem mangoldt_triple_domination (f a b : ArithmeticFunction ℝ)
    (hf : ∀ n : ℕ, |f n| ≤ 1) (ha : ∀ n : ℕ, |a n| ≤ Λ n)
    (hb : ∀ n : ℕ, |b n| ≤ Λ n) {n : ℕ} (hn : n ≠ 0) :
    |(a*(b*f)) n| ≤ (𝒜        n)^2 := by
  have hzf (d : ℕ) : |f d| ≤ zetaReal d := by
    rcases eq_or_ne d 0 with rfl | hd
    · simp
    rw [zetaReal_of_ne_zero _ hd]
    exact hf _
  have h₁ := convolution_abs_le a (b*f) Λ (Λ*zetaReal) ha
    (convolution_abs_le b f Λ zetaReal hb hzf) n
  have hz := congrArg (fun F : ArithmeticFunction ℝ => F n)
    (complete_log_square_convolution zetaReal zetaReal_complete)
  rw [mangoldtWeighted_zetaReal] at hz
  change (zetaReal n * 𝒜        n) * 𝒜        n =
    (logWeighted Λ*zetaReal) n + (Λ*(Λ*zetaReal)) n at hz
  rw [zetaReal_of_ne_zero _ hn, one_mul] at hz
  have hn' : 0 ≤ (logWeighted Λ*zetaReal) n := by
    apply nonnegative_convolution
    · intro d
      change 0 ≤ Λ d * 𝒜        d
      apply mul_nonneg 𝒞                                    
      rcases eq_or_ne d 0 with rfl | hd
      · simp
      · exact 𝒯               (by exact_mod_cast (𝒹.2                      hd))
    · intro d
      rcases eq_or_ne d 0 with rfl | hd
      · simp
      rw [zetaReal_of_ne_zero _ hd]
      norm_num
  nlinarith

end

open Finset Filter MeasureTheory
open scoped ArithmeticFunction FourierTransform Topology

theorem normSum_finite_arith (f : ArithmeticFunction ℝ) (A : Finset ℕ)
    (hf : ∀ n ∉ A, f n = 0) :
    Summable (fun n : ℕ => ‖arithOfReal f n/(n : ℂ)‖) := by
  apply summable_of_hasFiniteSupport
  apply A.finite_toSet.subset
  intro n hn
  by_contra hnot
  exact hn (by change ‖arithOfReal f n/(n : ℂ)‖ = 0; rw [arithOfReal_apply,hf n hnot]; simp)

theorem normSum_triple_arith (a b c : ArithmeticFunction ℂ)
    (ha : Summable (fun n : ℕ => ‖a n/(n : ℂ)‖))
    (hb : Summable (fun n : ℕ => ‖b n/(n : ℂ)‖))
    (hc : Summable (fun n : ℕ => ‖c n/(n : ℂ)‖)) :
    Summable (fun n : ℕ => ‖(a*(b*c)) n/(n : ℂ)‖) := by
  have h := 𝓀                                      (phaseSummable _ 0 ha)
    (𝓀                                      (phaseSummable _ 0 hb) (phaseSummable _ 0 hc))
  unfold LSeriesSummable at h
  have H := h.norm
  simpa only [LSeries_term_phase,LPhaseTerm,zero_mul,𝔁                  ,
    𝕖               ,mul_one] using H

theorem smoothed_cutoff_limit (f : ArithmeticFunction ℝ)
    (h1 : f 1=1) (hm : ∀ m n : ℕ, f (m*n)=f m*f n) (hf : ∀ n : ℕ, |f n| ≤ 1)
    (Hdist : ∀ (T B : ℝ), ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime) ∧
        ∀ t ∈ Set.Icc (-T) T, B < ∑ p ∈ S, (1-f p*𝒦        (t*𝒜        p))/(p : ℝ))
    (η ε : ℝ) (hη : 0 < η) (he : 0 < ε) (hE : ε < 1/4) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ Icc 1 N, (outerScore f N η*(innerScore f N*f)) n *
        cutoffBump ε he hE ((n : ℝ)/N)) / ((N : ℝ)*𝒜        N)) atTop (𝓝 0) := by
  let a := fun N => outerScore f N η
  let b := innerScore f
  let A := fun N => largeDenominatorSet N η
  let B := fun N : ℕ => Icc 1 N
  let h := cutoffMellinSchwartz ε he hE
  have hA (N : ℕ) : A N ⊆ Icc 1 N := filter_subset _ _
  have ha (N n : ℕ) (hn : n ∉ A N) : a N n = 0 := by
    change (if n∈A N then mangoldtLogDenom f N n else 0) = 0
    rw [if_neg hn]
  have hb (N n : ℕ) (hn : n ∉ B N) : b N n = 0 := by
    change (if n∈B N then mangoldtWeighted f n else 0) = 0
    rw [if_neg hn]
  have hca : ∀ᶠ N : ℕ in atTop, ∀ n∈A N, |a N n| ≤ ((1/η)/𝒜        N)*Λ n := by
    filter_upwards [eventually_ge_atTop 2] with N hN n hn
    exact outerScore_bound f hf N (by omega) η hη n
  have hh := smoothed_product_halasz_limit f h1 hm hf Hdist a b A B hA
    (fun _ => Subset.rfl) ha hb (1/η) (by positivity) hca
    (fun N n _ => innerScore_bound f hf N n) h
  rw [← tendsto_ofReal_iff, 𝔁                  ]
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  let c := smoothPart f N
  let α := arithOfReal (a N)
  let β := arithOfReal (b N)
  let γ := arithOfReal c
  have hα := normSum_finite_arith (a N) (A N) (ha N)
  have hβ := normSum_finite_arith (b N) (B N) (hb N)
  have hγ := normSum_smoothPart f N h1 hm hf
  have hM := smoothed_triple_integral α β γ N h hα hβ hγ
    (normSum_triple_arith α β γ hα hβ hγ)
  rw [show h = cutoffMellinSchwartz ε he hE from rfl, cutoff_weighted_coeff _ N (by omega)] at hM
  have hcon : ∀ n ≤ N, (a N*(b N*c)) n = (a N*(b N*f)) n :=
    convolution_agrees_below _ _ _ _ N (fun _ _=>rfl)
      (convolution_agrees_below _ _ _ _ N (fun _ _=>rfl) (smoothPart_agrees f N))
  have hconv (n : ℕ) (hn : n ∈ Icc 1 N) :
      (α*(β*γ)) n = (((a N*(b N*f)) n : ℝ) : ℂ) := by
    change (arithOfReal (a N)*(arithOfReal (b N)*arithOfReal c)) n = _
    rw [← arithOfReal_mul, ← arithOfReal_mul, arithOfReal_apply, hcon n (mem_Icc.mp hn).2]
  have hsum :
      (∑ n ∈ Icc 1 N, (α*(β*γ)) n * ((cutoffBump ε he hE ((n : ℝ)/N) : ℝ) : ℂ)) =
        (((∑ n ∈ Icc 1 N, (a N*(b N*f)) n * cutoffBump ε he hE ((n : ℝ)/N)) : ℝ) : ℂ) := by
    rw [𝔈                 ]
    apply sum_congr rfl
    intro n hn
    rw [hconv n hn, 𝒵                 ]
  rw [hsum] at hM
  change (∫ t : ℝ, _) = _
  have hI : (∫ t : ℝ,
      LSeries α (LPhasePoint (2*Real.pi*t))*LSeries β (LPhasePoint (2*Real.pi*t))*
      (LSeries γ (LPhasePoint (2*Real.pi*t))/(𝒜        N : ℂ))*
      𝒲           (((-2*Real.pi*t*𝒜        N : ℝ) : ℂ)*Complex.I)*
      (𝓕 (h : ℝ → ℂ)) t) =
      (∫ t : ℝ, (LSeries α (LPhasePoint (2*Real.pi*t))*LSeries β (LPhasePoint (2*Real.pi*t))*
        LSeries γ (LPhasePoint (2*Real.pi*t)))*phase (-𝒜        N) t*(𝓕 (h : ℝ → ℂ)) t) /
        (𝒜        N : ℂ) := by
    rw [← integral_div]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      have hp : 𝒲           (((-2*Real.pi*t*𝒜        N : ℝ) : ℂ)*Complex.I) =
          phase (-𝒜        N) t := by
        unfold phase
        congr 2
        ring
      simp only [hp,div_eq_mul_inv]
      ring
  rw [hI, ← hM, 𝓉                 , 𝒵                 , 𝒴                     , div_div]


noncomputable def scaleArith (k : ℝ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => k*f n,by simp⟩

theorem scaleArith_mul (k : ℝ) (a b : ArithmeticFunction ℝ) :
    scaleArith k a*b = scaleArith k (a*b) := by
  ext n
  have h₁ (f : ArithmeticFunction ℝ) (m : ℕ) : scaleArith k f m = k*f m := rfl
  simp only [𝒩                           ,h₁, mul_assoc, 𝕣             ]

theorem sharp_triple_coeff_bound (f : ArithmeticFunction ℝ) (hf : ∀ n, |f n| ≤ 1)
    (N : ℕ) (η : ℝ) (hN : 1 < N) (hη : 0 < η) (n : ℕ) (hn : n ∈ Icc 1 N) :
    |(outerScore f N η*(innerScore f N*f)) n| ≤ 𝒜        N/η := by
  let L := η*𝒜        (N : ℝ)
  have hlog : 0 < 𝒜        (N : ℝ) := 𝒽            (by exact_mod_cast hN)
  have hL : 0 < L := mul_pos hη hlog
  have hscale (d : ℕ) : |scaleArith L (outerScore f N η) d| ≤ Λ d := by
    change |L*outerScore f N η d| ≤ _
    rw [abs_mul,abs_of_pos hL]
    have h := mul_le_mul_of_nonneg_left (outerScore_bound f hf N hN η hη d) hL.le
    refine h.trans_eq ?_
    dsimp [L]
    field_simp
  have h0 : n ≠ 0 := 𝔵            (mem_Icc.mp hn).1
  have hs := mangoldt_triple_domination f _ _ hf hscale (innerScore_bound f hf N) h0
  rw [scaleArith_mul] at hs
  change |L*(outerScore f N η*(innerScore f N*f)) n| ≤ (𝒜        n)^2 at hs
  rw [abs_mul,abs_of_pos hL] at hs
  have hnlog : 0 ≤ 𝒜        (n : ℝ) :=
    𝒯               (by exact_mod_cast (mem_Icc.mp hn).1)
  have hnL : 𝒜        (n : ℝ) ≤ 𝒜        N :=
    𝓃               (𝒪.mpr            (mem_Icc.mp hn).1) (by exact_mod_cast (mem_Icc.mp hn).2)
  apply (le_div_iff₀ hη).2
  have hh := hs.trans (pow_le_pow_left₀ hnlog hnL 2)
  dsimp [L] at hh
  apply (le_of_mul_le_mul_right _ hlog)
  calc
    _ = η*𝒜        N*|(outerScore f N η*(innerScore f N*f)) n| := by ring
    _ ≤ _ := by simpa [pow_two] using hh

theorem sharp_triple_limit (f : ArithmeticFunction ℝ)
    (h1 : f 1=1) (hm : ∀ m n : ℕ, f (m*n)=f m*f n) (hf : ∀ n : ℕ, |f n| ≤ 1)
    (Hdist : ∀ (T B : ℝ), ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime) ∧
        ∀ t ∈ Set.Icc (-T) T, B < ∑ p ∈ S, (1-f p*𝒦        (t*𝒜        p))/(p : ℝ))
    (η : ℝ) (hη : 0 < η) :
    Tendsto (fun N : ℕ => sumTo (outerScore f N η*(innerScore f N*f)) N /
      ((N : ℝ)*𝒜        N)) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero,𝒬               ]
  refine tendsto_order.2 ⟨fun x hx => Eventually.of_forall fun _ => hx.trans_le (abs_nonneg _),?_⟩
  intro δ hδ
  let ε := min (1/8 : ℝ) (η*δ/16)
  have he : 0 < ε := lt_min (by norm_num) (by positivity)
  have hE : ε < 1/4 := (min_le_left _ _).trans_lt (by norm_num)
  let Sm (N : ℕ) := (∑ n ∈ Icc 1 N, (outerScore f N η*(innerScore f N*f)) n *
      cutoffBump ε he hE ((n : ℝ)/N))/((N:ℝ)*𝒜        N)
  have hSm : Tendsto Sm atTop (𝓝 0) := smoothed_cutoff_limit f h1 hm hf Hdist η ε hη he hE
  have hNorm : Tendsto (fun N => |Sm N|) atTop (𝓝 0) := by simpa [𝒬               ] using hSm.norm
  have hSmB : ∀ᶠ N : ℕ in atTop, |Sm N| < δ/2 :=
    (tendsto_order.1 hNorm).2 _ (by positivity)
  have hInv0 : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hInv : Tendsto (fun N : ℕ => 2/(η*(N : ℝ))) atTop (𝓝 0) := by
    have heq : (fun N : ℕ => 2/(η*(N : ℝ))) = fun N : ℕ => (2/η)*(N : ℝ)⁻¹ := by
      funext N
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    rw [heq]
    simpa only [mul_zero] using hInv0.const_mul (2/η)
  have hInvB : ∀ᶠ N : ℕ in atTop, 2/(η*(N : ℝ)) < δ/4 :=
    (tendsto_order.1 hInv).2 _ (by positivity)
  filter_upwards [hSmB,hInvB,eventually_ge_atTop 2] with N hs hi hN
  let T := outerScore f N η*(innerScore f N*f)
  have hN' : 1 < N := by omega
  have hlog : 0 < 𝒜        (N : ℝ) := 𝒽            (by exact_mod_cast hN')
  have hNR : (0 : ℝ) < N := 𝒪.mpr            (by omega)
  have hden := mul_pos hNR hlog
  have hh := cutoff_discrete_error (fun n => T n) (𝒜        N/η) ε N (by omega) he hE
    (div_nonneg hlog.le hη.le) (fun n hn => sharp_triple_coeff_bound f hf N η hN' hη n hn)
  have hdiff : |sumTo T N/((N:ℝ)*𝒜        N)-Sm N| ≤ 2*ε/η+2/(η*(N : ℝ)) := by
    unfold Sm sumTo
    rw [← sub_div,abs_div,abs_of_pos hden]
    refine (div_le_div_of_nonneg_right hh hden.le).trans_eq ?_
    field_simp
    <;> ring
  have hside : 2*ε/η ≤ δ/8 := by
    apply (div_le_iff₀ hη).2
    have := min_le_right (1/8 : ℝ) (η*δ/16)
    dsimp [ε]
    nlinarith
  change |sumTo T N/((N:ℝ)*𝒜        N)| < δ
  have ht := abs_add_le (sumTo T N/((N:ℝ)*𝒜        N)-Sm N) (Sm N)
  rw [sub_add_cancel] at ht
  linarith


theorem trimmed_second_error (f : ArithmeticFunction ℝ) (N : ℕ)
    (hf : ∀ m n : ℕ, f (m*n) = f m * f n)
    (hb : ∀ n : ℕ, |f n| ≤ 1) (η : ℝ) (hη : 0 < η)
    (hN : 1 < N) (hL : 1 ≤ 𝒜        (N : ℝ)) :
    |(∑ d ∈ largeDenominatorSet N η, mangoldtWeighted f d*sumTo f (N/d)) -
      sumTo (outerScore f N η*(innerScore f N*f)) N| ≤
      (N : ℝ)*(3*((𝒜        4+4)*𝒢        1)/η) := by
  let P := largeDenominatorSet N η
  have hp (d : ℕ) (hd : d ∈ P) := largeDenominator_properties N η hN hη d hd
  have hP : P ⊆ range (N+1) := fun d hd => mem_range.mpr (𝒿                 (hp d hd).2.1)
  have hab := complete_second_mean_expansion_error f N P hf hb
    (fun d hd => ⟨(hp d hd).1,(hp d hd).2.2.1⟩)
  rw [complete_second_expansion_is_triple f N P hP] at hab
  have hcon : ∀ n ≤ N,
      (outerScore f N η*(mangoldtWeighted f*f)) n =
      (outerScore f N η*(innerScore f N*f)) n := by
    apply convolution_agrees_below _ _ _ _ N (fun _ _=>rfl)
    apply convolution_agrees_below _ _ _ _ N _ (fun _ _=>rfl)
    intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    have h := mem_Icc.mpr ⟨𝒹.mpr                      hn0,hn⟩
    change mangoldtWeighted f n = if n ∈ Icc 1 N then mangoldtWeighted f n else 0
    rw [if_pos h]
  have hEq : sumTo (outerScore f N η*(mangoldtWeighted f*f)) N =
      sumTo (outerScore f N η*(innerScore f N*f)) N := by
    unfold sumTo
    exact sum_congr rfl fun n hn => hcon n (mem_Icc.mp hn).2
  change |(∑ d∈P, mangoldtWeighted f d*sumTo f (N/d)) -
    sumTo (outerScore f N η*(mangoldtWeighted f*f)) N| ≤ _ at hab
  rw [hEq] at hab
  refine hab.trans ?_
  let L := 𝒜        (N : ℝ)
  let C := (𝒜        4+4)*𝒢        1
  have hlog : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hηL : 0 < η*L := mul_pos hη hlog
  have hNR : (0 : ℝ) < N := 𝒪.mpr            (by omega)
  have hC : 0 ≤ C := by
    dsimp [C]
    have := 𝒯               (show (1:ℝ) ≤ 4 by norm_num)
    positivity
  have hmass : ∑ d∈P, Λ d/(d : ℝ) ≤ (L+2)*C := by
    have H (d : ℕ) (hd : d∈P) :
        0 < d ∧ 0 ≤ 𝒜        (d : ℝ) ∧ 𝒜        (d : ℝ) ≤ L := by
      have hdP := hp d hd
      exact ⟨hdP.1, 𝒯               (by exact_mod_cast hdP.1),
        𝓃               (𝒪.mpr            hdP.1) (by exact_mod_cast hdP.2.1)⟩
    simpa [sub_zero] using mangoldt_log_interval_mass P 0 L hlog.le H
  calc
    _ ≤ ∑ d∈P, ((N : ℝ)/(η*L))*(Λ d/(d : ℝ)) := by
      apply sum_le_sum
      intro d hd
      have hdl : η*L ≤ 𝒜        ((N/d : ℕ) : ℝ) := (hp d hd).2.2.2
      have hdp : 0 < (d : ℝ) := 𝒪.mpr            (hp d hd).1
      have hΛ : 0 ≤ Λ d := 𝒞                                    
      calc
        _ ≤ (Λ d*((N : ℝ)/(d : ℝ)))/𝒜        ((N/d : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left 𝓦               hΛ) (hηL.trans_le hdl).le
        _ ≤ (Λ d*((N : ℝ)/(d : ℝ)))/(η*L) :=
          div_le_div_of_nonneg_left (by positivity) hηL hdl
        _ = _ := by ring
    _ ≤ ((N : ℝ)/(η*L))*((L+2)*C) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hmass (by positivity)
    _ ≤ ((N : ℝ)/(η*L))*(3*L*C) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hC
      dsimp [L] at *
      linarith
    _ = _ := by dsimp [C]; field_simp


theorem complete_mean_zero_uniform (f : ArithmeticFunction ℝ)
    (h1 : f 1=1) (hm : ∀ m n : ℕ, f (m*n)=f m*f n) (hf : ∀ n : ℕ, |f n| ≤ 1)
    (Hdist : ∀ (T B : ℝ), ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime) ∧
        ∀ t ∈ Set.Icc (-T) T, B < ∑ p ∈ S, (1-f p*𝒦        (t*𝒜        p))/(p : ℝ)) :
    Tendsto (fun N : ℕ => sumTo f N/(N:ℝ)) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero,𝒬               ]
  refine tendsto_order.2 ⟨fun z hz => Eventually.of_forall fun _ => hz.trans_le (abs_nonneg _),?_⟩
  intro δ hδ
  let C := (𝒜        4+4)*𝒢        1
  have hC : 0 ≤ C := by
    dsimp [C]
    have := 𝒯               (show (1:ℝ) ≤ 4 by norm_num)
    positivity
  let η := δ/(4*(C+1))
  have hη : 0 < η := div_pos hδ (by positivity)
  have hηC : η*C ≤ δ/4 := by
    dsimp [η]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < 4*(C+1))).2
    calc
      δ*C ≤ δ*(C+1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _ = _ := by ring
  let K := 1+C*(𝒜        2+2)+3*C/η
  have hK : 0 ≤ K := by
    dsimp [K]
    have := 𝒯               (show (1:ℝ) ≤ 2 by norm_num)
    positivity
  have hInv : Tendsto (fun N : ℕ => (𝒜        (N : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (𝓏.comp                      tendsto_natCast_atTop_atTop)
  have hK0 : Tendsto (fun N : ℕ => K/𝒜        N) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hInv.const_mul K
  have hKB : ∀ᶠ N : ℕ in atTop, K/𝒜        N < δ/4 :=
    (tendsto_order.1 hK0).2 _ (by positivity)
  have hLB : ∀ᶠ N : ℕ in atTop, 1 ≤ 𝒜        (N : ℝ) :=
    (𝓏.comp                      tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  let sharp (N : ℕ) := sumTo (outerScore f N η*(innerScore f N*f)) N
  have hs := (sharp_triple_limit f h1 hm hf Hdist η hη).norm
  have hsN : Tendsto (fun N => |sharp N/((N:ℝ)*𝒜        N)|) atTop (𝓝 0) := by
    simpa only [sharp,𝒬               ,norm_zero] using hs
  have hsB : ∀ᶠ N : ℕ in atTop, |sharp N/((N:ℝ)*𝒜        N)| < δ/4 :=
    (tendsto_order.1 hsN).2 _ (by positivity)
  filter_upwards [hKB,hLB,hsB,eventually_ge_atTop 2] with N hkn hLn hsN hN
  let L := 𝒜        (N : ℝ)
  let U := L*sumTo f N
  let V := ∑ d ∈ range (N+1), mangoldtWeighted f d*sumTo f (N/d)
  let W := ∑ d ∈ largeDenominatorSet N η, mangoldtWeighted f d*sumTo f (N/d)
  have hN' : 1 < N := by omega
  have hNR : (0:ℝ) < N := 𝒪.mpr            (by omega)
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hLn
  have hden : 0 < (N:ℝ)*L := mul_pos hNR hL
  have h1' : |U-V| ≤ (N:ℝ) := complete_first_mean_expansion f N hm hf
  have h2' : |V-W| ≤ (N:ℝ)*((η*L+𝒜        2+2)*C) :=
    trimmed_first_error f hf N hN' η hη
  have h3' : |W-sharp N| ≤ (N:ℝ)*(3*C/η) :=
    trimmed_second_error f N hm hf η hη hN' hLn
  have hsharp : |U| ≤ |sharp N|+(N:ℝ)*(η*L*C+K) := by
    have ht₁ := abs_add_le (U-V) V
    have ht₂ := abs_add_le (V-W) W
    have ht₃ := abs_add_le (W-sharp N) (sharp N)
    rw [sub_add_cancel] at ht₁ ht₂ ht₃
    have htotal : (N:ℝ)+(N:ℝ)*((η*L+𝒜        2+2)*C)+(N:ℝ)*(3*C/η) =
        (N:ℝ)*(η*L*C+K) := by dsimp [K]; ring
    linarith only [ht₁, ht₂, ht₃, h1', h2', h3', htotal]
  have hU : |sumTo f N/(N:ℝ)| = |U|/((N:ℝ)*L) := by
    dsimp [U]
    rw [abs_mul,abs_of_pos hL,abs_div,abs_of_pos hNR]
    field_simp [hL.ne',hNR.ne']
  rw [hU]
  refine (div_le_div_of_nonneg_right hsharp hden.le).trans_lt ?_
  have hsplit : (|sharp N|+(N:ℝ)*(η*L*C+K))/((N:ℝ)*L) =
      |sharp N/((N:ℝ)*L)|+η*C+K/L := by
    rw [abs_div,abs_of_pos hden]
    field_simp [hL.ne',hNR.ne']
    <;> ring
  rw [hsplit]
  have hkn' : K/L < δ/4 := hkn
  have hsN' : |sharp N/((N:ℝ)*L)| < δ/4 := hsN
  linarith only [hkn',hsN',hηC,hδ]

end

/- Source section: 239-complete-core-bridge-narrow.lean -/
section


open scoped BigOperators

noncomputable def primeExtension (a : ℕ → ℕ → ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod a, if_pos rfl⟩

theorem primeExtension_apply (a : ℕ → ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) :
    primeExtension a n = n.factorization.prod a := if_neg hn

theorem primeExtension_one (a : ℕ → ℕ → ℝ) : primeExtension a 1 = 1 := by
  rw [primeExtension_apply a one_ne_zero, Nat.factorization_one, Finsupp.prod_zero_index]

theorem primeExtension_multiplicative (a : ℕ → ℕ → ℝ) :
    (primeExtension a).IsMultiplicative := by
  refine 𝒷.2                                              
    ⟨primeExtension_one a, fun {m n} hm hn hmn => ?_⟩
  rw [primeExtension_apply a (mul_ne_zero hm hn), primeExtension_apply a hm,
    primeExtension_apply a hn, 𝔐                     hm hn]
  have h : Disjoint m.factorization.support n.factorization.support := hmn.disjoint_primeFactors
  rw [Finsupp.prod_add_index_of_disjoint h]

theorem primeExtension_power (a : ℕ → ℕ → ℝ) (ha : ∀ p, a p 0 = 1)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    primeExtension a (p^k) = a p k := by
  rw [primeExtension_apply a (pow_ne_zero _ hp.ne_zero), Nat.Prime.factorization_pow hp,
    Finsupp.prod_single_index (ha p)]

noncomputable def completeCore (f : ℕ → ℝ) : ArithmeticFunction ℝ :=
  primeExtension (fun p k => f p ^ k)

theorem completeCore_mul (f : ℕ → ℝ) (m n : ℕ) :
    completeCore f (m*n) = completeCore f m * completeCore f n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  unfold completeCore
  rw [primeExtension_apply _ (mul_ne_zero hm hn), primeExtension_apply _ hm,
    primeExtension_apply _ hn, 𝔐                     hm hn]
  exact Finsupp.prod_add_index' (fun p => pow_zero (f p)) (fun p k l => pow_add (f p) k l)

theorem completeCore_power (f : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    completeCore f (p^k) = f p ^ k :=
  primeExtension_power _ (fun _ => pow_zero _) hp k

theorem abs_completeCore_le_one (f : ℕ → ℝ)
    (hf : ∀ p : ℕ, p.Prime → |f p| ≤ 1) (n : ℕ) :
    |completeCore f n| ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [completeCore, primeExtension_apply _ hn]
  change |∏ p ∈ n.factorization.support, f p ^ (n.factorization p)| ≤ 1
  rw [𝕥              ]
  apply 𝕢                 
  · intro p hp
    exact abs_nonneg _
  · intro p hp
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hf p (𝓂                             hp))


noncomputable def correctionCoeff (f : ℕ → ℝ) (p : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => f (p^(k+1)) - f p * f (p^k)

noncomputable def primeCorrection (f : ℕ → ℝ) : ArithmeticFunction ℝ :=
  primeExtension (correctionCoeff f)

theorem correction_power (f : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    primeCorrection f (p^k) = correctionCoeff f p k :=
  primeExtension_power _ (fun _ => rfl) hp k

theorem correction_at_prime (f : ℕ → ℝ) (h1 : f 1 = 1) {p : ℕ} (hp : p.Prime) :
    primeCorrection f p = 0 := by
  rw [← pow_one p, correction_power f hp 1]
  simp [correctionCoeff, h1]

theorem correction_coeff_bound (f : ℕ → ℝ) (hf : ∀ n ≥ 1, |f n| ≤ 1)
    {p : ℕ} (hp : p.Prime) (k : ℕ) : |correctionCoeff f p k| ≤ 2 := by
  cases k with
  | zero => norm_num [correctionCoeff]
  | succ k =>
    rw [correctionCoeff]
    have hpos (i : ℕ) : 1 ≤ p^i := 𝒹.2                      (pow_ne_zero _ hp.ne_zero)
    calc
      _ ≤ |f (p^(k+1))| + |f p * f (p^k)| := abs_sub _ _
      _ ≤ 1 + 1 := by
        rw [abs_mul]
        exact add_le_add (hf _ (hpos _))
          (mul_le_one₀ (hf _ hp.one_le) (abs_nonneg _) (hf _ (hpos _)))
      _ = 2 := by ring

theorem correction_telescopes (f : ℕ → ℝ) (h1 : f 1 = 1) (p k : ℕ) :
    (∑ i ∈ 𝓬            (k+1), correctionCoeff f p i * f p ^ (k-i)) = f (p^k) := by
  induction k with
  | zero => simp [correctionCoeff, h1]
  | succ k ih =>
    rw [𝕝                    ]
    have he : (∑ i ∈ 𝓬            (k+1),
        correctionCoeff f p i * f p ^ (k+1-i)) =
        (∑ i ∈ 𝓬            (k+1), correctionCoeff f p i * f p ^ (k-i)) * f p := by
      rw [𝔟             ]
      apply 𝓰                rfl
      intro i hi
      have hi' := 𝔘.mp                hi
      rw [show k+1-i = (k-i)+1 by omega, pow_succ, mul_assoc]
    rw [he, ih]
    simp only [Nat.sub_self, pow_zero, mul_one, correctionCoeff]
    ring


theorem correction_convolution (f : ArithmeticFunction ℝ) (hf : f.IsMultiplicative) :
    primeCorrection f * completeCore f = f := by
  have hm : (primeCorrection f * completeCore f).IsMultiplicative :=
    (primeExtension_multiplicative _).mul (primeExtension_multiplicative _)
  apply (𝓮                                                             _ hm _ hf).2
  intro p k hp
  rw [𝒩                           , 𝓅                            (fun a b => primeCorrection f a * completeCore f b), 𝓼                          hp]
  trans ∑ i ∈ 𝓬            (k+1), correctionCoeff f p i * f p ^ (k-i)
  · apply 𝓰                rfl
    intro i hi
    have hik : i ≤ k := 𝔮.mp               (𝔘.mp                hi)
    have hd : p^k / p^i = p^(k-i) := by
      have hmul : p^(k-i) * p^i = p^k := by
        rw [← pow_add, Nat.sub_add_cancel hik]
      rw [← hmul, 𝔚                  _ (pow_pos hp.pos _)]
    rw [hd, correction_power f hp, completeCore_power f hp]
  · exact correction_telescopes f hf.1 p k


open Finset

noncomputable def correctionMajorant (p : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | k+2 => 2 * ((p : ℝ)⁻¹) ^ (k+2)

theorem correctionMajorant_nonnegative (p k : ℕ) : 0 ≤ correctionMajorant p k := by
  rcases k with _ | _ | k <;> simp [correctionMajorant]

theorem correctionMajorant_sum (p K : ℕ) (hp : 2 ≤ p) :
    ∑ k ∈ range K, correctionMajorant p k ≤
      1 + 2/((p : ℝ) * ((p : ℝ)-1)) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hq : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp0.le
  have hq1 : (p : ℝ)⁻¹ < 1 := (inv_lt_one₀ hp0).2 (by linarith)
  have hpos : 0 ≤ 2/((p : ℝ)*((p : ℝ)-1)) := div_nonneg (by norm_num) (mul_nonneg hp0.le (by linarith))
  rcases K with _ | _ | K
  · simp; linarith
  · simpa [correctionMajorant] using hpos
  rw [sum_range_succ', sum_range_succ']
  simp only [correctionMajorant]
  have hs := summable_geometric_of_lt_one hq hq1
  have hb := hs.sum_le_tsum (range K) (fun i _ => pow_nonneg hq i)
  rw [tsum_geometric_of_lt_one hq hq1] at hb
  have ht : (∑ i ∈ range K, 2*((p : ℝ)⁻¹) ^ (i+1+1)) ≤
      2/((p : ℝ)*((p : ℝ)-1)) := by
    have he : (∑ i ∈ range K, 2*((p : ℝ)⁻¹) ^ (i+1+1)) =
        ∑ i ∈ range K, (2*((p : ℝ)⁻¹)^2) * ((p : ℝ)⁻¹)^i := by
      apply 𝓰                rfl
      intro i hi
      rw [show i+1+1 = 2+i by omega, pow_add, mul_assoc]
    rw [he]
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
    have hne : (p : ℝ) ≠ 0 := hp0.ne'
    have hsub : (p : ℝ)-1 ≠ 0 := by linarith
    have hinv : 1-(p : ℝ)⁻¹ ≠ 0 := by linarith
    field_simp
  linarith

noncomputable def eulerCap (i : ℕ) : ℝ :=
    2 / (((i : ℝ)+2) * ((i : ℝ)+1))

theorem eulerCap_nonneg (i : ℕ) : 0 ≤ eulerCap i := by
  unfold eulerCap
  positivity

theorem sum_eulerCap (K : ℕ) : (∑ i ∈ range K, eulerCap i) = 2 - 2/((K : ℝ)+1) := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    rw [sum_range_succ, ih]
    simp only [Nat.cast_succ, eulerCap]
    have h1 : (K : ℝ)+1 ≠ 0 := by positivity
    have h2 : (K : ℝ)+2 ≠ 0 := by positivity
    have h3 : (K : ℝ)+1+1 ≠ 0 := by positivity
    field_simp
    ring

theorem prod_eulerCap_le (K : ℕ) : (∏ i ∈ range K, (1+eulerCap i)) ≤ 𝒢        2 := by
  refine (𝕭                            _ eulerCap_nonneg).trans ?_
  apply 𝒾.mpr              
  rw [sum_eulerCap]
  have h : 0 ≤ (2 : ℝ)/((K : ℝ)+1) := by positivity
  linarith

theorem eulerBound_Icc (N K : ℕ) :
    (∏ p ∈ Icc 2 N, ∑ k ∈ range K, correctionMajorant p k) ≤ 𝒢        2 := by
  calc
    _ ≤ ∏ p ∈ Icc 2 N, (1 + 2 / ((p : ℝ) * ((p : ℝ) - 1))) := by
      apply prod_le_prod
      · intro p hp
        exact sum_nonneg fun _ _ => correctionMajorant_nonnegative _ _
      · exact fun p hp => correctionMajorant_sum p K (mem_Icc.mp hp).1
    _ = ∏ i ∈ range (N+1-2), (1+eulerCap i) := by
      rw [show Icc 2 N = Ico 2 (N+1) by ext x; simp, prod_Ico_eq_prod_range]
      apply prod_congr rfl
      intro i hi
      rw [eulerCap, 𝔅           ]
      congr 2 <;> ring
    _ ≤ _ := prod_eulerCap_le _

theorem factorization_support_subset {N n : ℕ} (hn : 0 < n) (hN : n ≤ N) :
    n.factorization.support ⊆ Icc 2 N := by
  intro p hp
  have hprime : p.Prime := 𝓂                             hp
  exact mem_Icc.mpr ⟨hprime.two_le,
    (𝓒             hn (Nat.dvd_of_mem_primeFactors hp)).trans hN⟩

theorem primeCorrection_term_le (f : ℕ → ℝ) (hf : ∀ n ≥ 1, |f n| ≤ 1)
    (h1 : f 1 = 1) {n N : ℕ} (hn : 0 < n) (hN : n ≤ N) :
    |primeCorrection f n| / (n : ℝ) ≤
      ∏ p ∈ Icc 2 N, correctionMajorant p (n.factorization p) := by
  have hs := factorization_support_subset hn hN
  rw [primeCorrection, primeExtension_apply _ hn.ne']
  rw [Finsupp.prod_of_support_subset _ hs _ (fun _ _ => rfl)]
  have hnp : (n : ℝ) = ∏ p ∈ Icc 2 N, (p : ℝ) ^ n.factorization p := by
    have h := 𝓌                                  hn.ne'
    rw [Finsupp.prod_of_support_subset _ hs _ (fun _ _ => pow_zero _)] at h
    exact_mod_cast h.symm
  rw [hnp, abs_prod, ← prod_div_distrib]
  apply prod_le_prod
  · intro p hp
    positivity
  · intro p hp
    by_cases hzero : n.factorization p = 0
    · simp [hzero, correctionCoeff, correctionMajorant]
    have hpmem : p ∈ n.factorization.support := Finsupp.mem_support_iff.mpr hzero
    have hprime : p.Prime := 𝓂                             hpmem
    have hpp : 0 < (p : ℝ) := 𝒪.mpr            hprime.pos
    cases e : n.factorization p with
    | zero => contradiction
    | succ k =>
      cases k with
      | zero =>
        have hz : correctionCoeff f p 1 = 0 := by
          rw [← correction_power f hprime 1, pow_one, correction_at_prime f h1 hprime]
        simp [hz, correctionMajorant]
      | succ j =>
        change |correctionCoeff f p (j+1+1)| / (p : ℝ)^(j+1+1) ≤
          2 * ((p : ℝ)⁻¹)^(j+1+1)
        rw [inv_pow, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (correction_coeff_bound f hf hprime _) (pow_nonneg hpp.le _)


theorem finite_correction_majorants (N : ℕ) :
    (∑ n ∈ Icc 1 N, ∏ p ∈ Icc 2 N, correctionMajorant p (n.factorization p))
      ≤ ∏ p ∈ Icc 2 N, ∑ k ∈ range (N+1), correctionMajorant p k := by
  classical
  let S := Icc 2 N
  let D := Icc 1 N
  let enc (n : ℕ) : ∀ p ∈ S, ℕ := fun p _ => n.factorization p
  let weight (v : ∀ p ∈ S, ℕ) : ℝ := ∏ p ∈ S.attach, correctionMajorant p.val (v p.val p.property)
  have henc : 𝔹         enc (D : Set ℕ) := by
    intro n hn m hm h
    change n ∈ D at hn
    change m ∈ D at hm
    obtain ⟨hn1,hnN⟩ := mem_Icc.mp hn
    obtain ⟨hm1,hmN⟩ := mem_Icc.mp hm
    have hns : n.factorization.support ⊆ S := factorization_support_subset (by omega) hnN
    have hms : m.factorization.support ⊆ S := factorization_support_subset (by omega) hmN
    have he : n.factorization = m.factorization := by
      ext p
      by_cases hp : p ∈ S
      · exact congrFun (congrFun h p) hp
      · have hnp : n.factorization p = 0 := Finsupp.notMem_support_iff.mp (fun ht => hp (hns ht))
        have hmp : m.factorization p = 0 := Finsupp.notMem_support_iff.mp (fun ht => hp (hms ht))
        rw [hnp,hmp]
    calc
      n = n.factorization.prod (· ^ ·) := (𝓌                                  (by omega)).symm
      _ = m.factorization.prod (· ^ ·) := by rw [he]
      _ = m := 𝓌                                  (by omega)
  have hsub : D.image enc ⊆ S.pi (fun _ => range (N+1)) := by
    intro v hv
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hv
    rw [mem_pi]
    intro p hp
    change n.factorization p ∈ range (N+1)
    obtain ⟨hn1,hnN⟩ := mem_Icc.mp hn
    by_cases hz : n.factorization p = 0
    · simp [hz]
    have hp' : p.Prime := 𝓂                             (Finsupp.mem_support_iff.mpr hz)
    have hpow : p ^ n.factorization p ∣ n :=
      (hp'.pow_dvd_iff_le_factorization (by omega)).2 le_rfl
    rw [mem_range]
    exact (Nat.lt_pow_self hp'.one_lt).trans_le
      ((𝓒             (by omega) hpow).trans (Nat.le_succ_of_le hnN))
  calc
    _ = ∑ n ∈ D, weight (enc n) := by
      apply sum_congr rfl
      intro n hn
      exact (prod_attach S (fun p => correctionMajorant p (n.factorization p))).symm
    _ = ∑ v ∈ D.image enc, weight v := (sum_image henc).symm
    _ ≤ ∑ v ∈ S.pi (fun _ => range (N+1)), weight v :=
      sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ =>
        prod_nonneg fun p _ => correctionMajorant_nonnegative _ _)
    _ = _ := (prod_sum S (fun _ => range (N+1)) correctionMajorant).symm

theorem primeCorrection_summable (f : ℕ → ℝ) (hf : ∀ n ≥ 1, |f n| ≤ 1)
    (h1 : f 1 = 1) : Summable (fun d : ℕ => |primeCorrection f d| / (d : ℝ)) := by
  refine summable_of_sum_le (c := 𝒢        2) (fun d => by positivity) fun s => ?_
  let N := s.sup id
  have hs : s ⊆ insert 0 (Icc 1 N) := by
    intro d hd
    by_cases hz : d = 0
    · simp [hz]
    have hN : d ≤ N := le_sup (f := id) hd
    exact mem_insert_of_mem (mem_Icc.mpr ⟨by omega, hN⟩)
  calc
    _ ≤ ∑ d ∈ insert 0 (Icc 1 N), |primeCorrection f d| / (d : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ = ∑ d ∈ Icc 1 N, |primeCorrection f d| / (d : ℝ) := by
      rw [sum_insert (by simp)]
      simp
    _ ≤ ∑ d ∈ Icc 1 N, ∏ p ∈ Icc 2 N, correctionMajorant p (d.factorization p) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hd1, hdN⟩ := mem_Icc.mp hd
      exact primeCorrection_term_le f hf h1 (by omega) hdN
    _ ≤ _ := (finite_correction_majorants N).trans (eulerBound_Icc N (N+1))


open Filter Finset
open scoped Topology

def CompleteBoundedMean : Prop :=
  ∀ c : ArithmeticFunction ℝ, c 1 = 1 →
    (∀ m n : ℕ, c (m*n) = c m * c n) →
    (∀ n : ℕ, |c n| ≤ 1) →
    ∃ L, Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, c n) / (N : ℝ)) atTop (𝓝 L)

theorem original_of_completeBoundedMean (h : CompleteBoundedMean) :
    ∀ f : ℕ → ℝ,
    (∀ n ≥ 1, f n = 1 ∨ f n = -1) ∧
    (∀ m n, m.Coprime n → f (m * n) = f m * f n) ∧
    f 1 = 1 →
    ∃ L, Tendsto (fun N : ℕ ↦ (∑ n ∈ 𝕦          1 N, f n) / N) atTop (𝓝 L) := by
  intro f hf
  obtain ⟨hv, hm, h1⟩ := hf
  let fa : ArithmeticFunction ℝ := ⟨fun n => if n = 0 then 0 else f n, if_pos rfl⟩
  have hfa (n : ℕ) (hn : n ≠ 0) : fa n = f n := if_neg hn
  have hf1 : fa 1 = 1 := (hfa 1 one_ne_zero).trans h1
  have hfabs (n : ℕ) (hn : 1 ≤ n) : |fa n| ≤ 1 := by
    rw [hfa n (by omega)]
    rcases hv n hn with H | H <;> simp [H]
  have hfm : fa.IsMultiplicative := by
    refine 𝒷.2                                               ⟨hf1, fun {m n} hM hN hcop => ?_⟩
    rw [hfa _ (mul_ne_zero hM hN), hfa _ hM, hfa _ hN, hm _ _ hcop]
  have hc1 : completeCore fa 1 = 1 := primeExtension_one _
  have hcc : ∀ n, |completeCore fa n| ≤ 1 :=
    abs_completeCore_le_one _ fun p hp => hfabs p hp.one_le
  obtain ⟨L, hL⟩ := h _ hc1 (completeCore_mul _) hcc
  have ht := convolution_preserves_mean (primeCorrection fa) (completeCore fa) L hcc hL
    (primeCorrection_summable _ hfabs hf1)
  rw [correction_convolution fa hfm] at ht
  refine ⟨_, ht.congr fun N => ?_⟩
  congr 1
  apply sum_congr rfl
  intro n hn
  exact hfa n (by have := (mem_Icc.mp hn).1; omega)

end

open Filter Finset
open scoped Topology

theorem completely_multiplicative_core_mean_zero
    (f : ℕ → ℝ) (hf : ∀ n ≥ 1, |f n| ≤ 1)
    (hm : ∀ m n : ℕ, m.Coprime n → f (m*n)=f m*f n)
    (h1 : f 1=1)
    (hd : ∀ T B : ℝ, ∃ S : Finset Nat.Primes, ∀ t ∈ Set.Icc (-T) T,
      B < ∑ p ∈ S, (1-f p*𝒦        (t*𝒜        p.val))/(p.val : ℝ)) :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, f n)/(N:ℝ)) atTop (𝓝 0) := by
  let fa : ArithmeticFunction ℝ := ⟨fun n => if n=0 then 0 else f n, if_pos rfl⟩
  have hfa (n : ℕ) (hn : n ≠ 0) : fa n = f n := if_neg hn
  have hf1 : fa 1=1 := (hfa 1 one_ne_zero).trans h1
  have hfb (n : ℕ) (hn : 1 ≤ n) : |fa n| ≤ 1 := by
    rw [hfa n (by omega)]
    exact hf n hn
  have hfm : fa.IsMultiplicative := by
    refine 𝒷.2                                               ⟨hf1,fun {m n} hM hN hcop => ?_⟩
    rw [hfa _ (mul_ne_zero hM hN), hfa _ hM,hfa _ hN,hm _ _ hcop]
  let c := completeCore fa
  have hc1 : c 1=1 := primeExtension_one _
  have hcM (m n : ℕ) : c (m*n)=c m*c n := completeCore_mul _ _ _
  have hcB : ∀ n, |c n| ≤ 1 :=
    abs_completeCore_le_one _ fun p hp => hfb p hp.one_le
  have hcP (p : ℕ) (hp : p.Prime) : c p=f p := by
    change completeCore fa p=f p
    rw [← pow_one p, completeCore_power fa hp 1, pow_one, pow_one, hfa p hp.ne_zero]
  have hD : ∀ T B : ℝ, ∃ S : Finset ℕ, (∀ p ∈ S,p.Prime) ∧
      ∀ t ∈ Set.Icc (-T) T, B < ∑ p ∈ S, (1-c p*𝒦        (t*𝒜        p))/(p:ℝ) := by
    intro T B
    obtain ⟨S,hS⟩ := hd T B
    let e : Nat.Primes ↪ ℕ := ⟨Subtype.val,Subtype.val_injective⟩
    refine ⟨S.map e,?_,?_⟩
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
      exact q.property
    · intro t ht
      rw [sum_map]
      have heq : (∑ p ∈ S, (1-c (e p)*𝒦        (t*𝒜        (e p)))/(e p:ℝ)) =
          ∑ p ∈ S, (1-f p*𝒦        (t*𝒜        p.val))/(p.val:ℝ) := by
        apply sum_congr rfl
        intro p hp
        change (1-c p.val*𝒦        (t*𝒜        p.val))/(p.val:ℝ) = _
        rw [hcP p.val p.property]
      rw [heq]
      exact hS t ht
  have hmean := complete_mean_zero_uniform c hc1 hcM hcB hD
  have hlim := convolution_preserves_mean (primeCorrection fa) c 0 hcB hmean
    (primeCorrection_summable fa hfb hf1)
  have hconv : primeCorrection fa*c = fa := correction_convolution fa hfm
  rw [hconv] at hlim
  simp only [zero_div,mul_zero,tsum_zero] at hlim
  refine hlim.congr fun N => ?_
  congr 1
  apply sum_congr rfl
  intro n hn
  exact hfa n (by have := (mem_Icc.mp hn).1; omega)

end OMA239Independent

end

section

/-! If the prime series of (1 - cos (t log p)) / p converged, the Euler product would give
|zeta (sigma + i t)| at least a constant multiple of zeta sigma for every sigma > 1. The
zeta function is continuous at 1 + i t, while (sigma - 1) zeta sigma tends to one, which is
a contradiction as sigma decreases to 1. -/

open Filter Topology

namespace OMA239

lemma re_log_bound {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    |(-𝓘           (1 - z)).re - z.re| ≤ ‖z‖ ^ 2 := by
  have h1 : ‖-z‖ < 1 := by
    rw [norm_neg]
    linarith
  have h2 := 𝕏                                    h1
  rw [norm_neg] at h2
  have h3 : (1 - ‖z‖)⁻¹ ≤ 2 := by
    have h : (1 / 2 : ℝ) ≤ 1 - ‖z‖ := by linarith
    calc (1 - ‖z‖)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h
      _ = 2 := by norm_num
  have h4 : ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 ≤ ‖z‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖z‖)
    linarith
  have h5 : (-𝓘           (1 - z)).re - z.re = -(𝓘           (1 + -z) - -z).re := by
    rw [← sub_eq_add_neg, sub_neg_eq_add, 𝕛             , 𝔞             ]
    ring
  rw [h5, abs_neg]
  exact (𝓜                      _).trans (h2.trans h4)

lemma term_bound (t σ : ℝ) (hσ : 1 < σ) (p : Nat.Primes) :
    (-𝓘           (1 - ((p : ℕ) : ℂ) ^ (-(σ : ℂ)))).re ≤
      ((1 - 𝒦        (t * 𝒜        (p.val : ℝ))) / (p.val : ℝ) + 2 / (p.val : ℝ) ^ 2) +
      (-𝓘           (1 - ((p : ℕ) : ℂ) ^ (-((σ : ℂ) + t * Complex.I)))).re := by
  have hp2 : (2 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.prop.two_le
  have hp0 : (0 : ℝ) < (p.val : ℝ) := by linarith
  obtain ⟨L, hL⟩ : ∃ L, L = 𝒜        (p.val : ℝ) := ⟨_, rfl⟩
  have hLpos : 0 < L := by
    rw [hL]
    exact 𝒽            (by linarith)
  have hexpL : 𝒢        L = (p.val : ℝ) := by rw [hL, 𝒸            hp0]
  obtain ⟨x, hx⟩ : ∃ x, x = 𝒢        (-(L * σ)) := ⟨_, rfl⟩
  have hxpos : 0 < x := by
    rw [hx]
    exact 𝔲            _
  have hxle : x ≤ 1 / (p.val : ℝ) := by
    have h1 : 𝒢        (-(L * σ)) ≤ 𝒢        (-L) := 𝒾.2               (by nlinarith)
    rwa [𝓯            L, hexpL, ← one_div, ← hx] at h1
  have hxhalf : x ≤ 1 / 2 := hxle.trans (one_div_le_one_div_of_le (by norm_num) hp2)
  have hz : ∀ s : ℂ, ((p : ℕ) : ℂ) ^ (-s) = 𝒲           (-((L : ℂ) * s)) := by
    intro s
    rw [𝓴                           (by exact_mod_cast p.prop.ne_zero), ← 𝔂                  ,
      ← hL, mul_neg]
  have hzσ : ((p : ℕ) : ℂ) ^ (-(σ : ℂ)) = ((x : ℝ) : ℂ) := by
    rw [hz, hx, 𝔍                 , 𝓪                 , 𝒵                 ]
  have hre : (-((L : ℂ) * ((σ : ℂ) + t * Complex.I))).re = -(L * σ) := by simp
  have him : (-((L : ℂ) * ((σ : ℂ) + t * Complex.I))).im = -(L * t) := by simp
  have hzs_norm : ‖((p : ℕ) : ℂ) ^ (-((σ : ℂ) + t * Complex.I))‖ = x := by
    rw [hz, 𝓭               , hre, ← hx]
  have hzs_re : (((p : ℕ) : ℂ) ^ (-((σ : ℂ) + t * Complex.I))).re = x * 𝒦        (t * L) := by
    rw [hz, 𝕗             , hre, him, 𝔴           , mul_comm L t, ← hx]
  have ha := re_log_bound (z := ((p : ℕ) : ℂ) ^ (-((σ : ℂ) + t * Complex.I)))
    (by rw [hzs_norm]; exact hxhalf)
  have hb := re_log_bound (z := ((p : ℕ) : ℂ) ^ (-(σ : ℂ)))
    (by rw [hzσ, 𝒳                , 𝓔                   hxpos.le]; exact hxhalf)
  rw [hzs_norm, hzs_re] at ha
  rw [hzσ, 𝒳                , 𝓔                   hxpos.le, 𝓋                ] at hb
  have hcos : 0 ≤ 1 - 𝒦        (t * L) := by linarith [𝓣               (t * L)]
  have h1 : x * (1 - 𝒦        (t * L)) ≤ (1 - 𝒦        (t * L)) / (p.val : ℝ) := by
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left hxle hcos
  have h2 : x ^ 2 ≤ 1 / (p.val : ℝ) ^ 2 := by
    rw [← one_div_pow]
    exact pow_le_pow_left₀ hxpos.le hxle 2
  have h3 : 2 / (p.val : ℝ) ^ 2 = 2 * (1 / (p.val : ℝ) ^ 2) := by ring
  have ha' := (abs_le.1 ha).1
  have hb' := (abs_le.1 hb).2
  rw [hzσ, ← hL]
  linarith

theorem main_thm (t : ℝ) (ht : t ≠ 0) :
    ¬ Summable (fun p : Nat.Primes =>
      (1 - 𝒦        (t * 𝒜        (p.val : ℝ))) / (p.val : ℝ)) := by
  intro hsum
  have hsq : Summable (fun p : Nat.Primes => 2 / (p.val : ℝ) ^ 2) := by
    have h := (𝓲                        (r := -2)).2 (by norm_num)
    refine (h.mul_left 2).congr (fun p => ?_)
    rw [𝕫             (𝒰               _), 𝕪            , div_eq_mul_inv]
  have hc := hsum.add hsq
  have hlog : ∀ s : ℂ, 1 < s.re →
      Summable (fun p : Nat.Primes => -𝓘           (1 - ((p : ℕ) : ℂ) ^ (-s))) := by
    intro s hs
    have h1 : Summable (fun p : Nat.Primes => -(((p : ℕ) : ℂ) ^ (-s))) := by
      refine (Summable.of_norm ?_).neg
      have h := (𝓲                        (r := -s.re)).2 (by linarith)
      refine h.congr (fun p => ?_)
      rw [𝕎                                p.prop.pos, 𝔞             ]
    have h2 := (𝕁                                        h1).neg
    refine h2.congr (fun p => ?_)
    rw [sub_eq_add_neg]
  obtain ⟨C, hC⟩ : ∃ C, C = ∑' p : Nat.Primes,
      ((1 - 𝒦        (t * 𝒜        (p.val : ℝ))) / (p.val : ℝ) + 2 / (p.val : ℝ) ^ 2) :=
    ⟨_, rfl⟩
  have key : ∀ σ : ℝ, 1 < σ →
      ‖riemannZeta (σ : ℂ)‖ ≤ 𝒢        C * ‖riemannZeta ((σ : ℂ) + t * Complex.I)‖ := by
    intro σ hσ
    have hs1 : 1 < ((σ : ℂ)).re := by simpa using hσ
    have hs2 : 1 < ((σ : ℂ) + t * Complex.I).re := by simpa using hσ
    have hA := 𝔒                 (hlog _ hs2).hasSum
    have hB := 𝔒                 (hlog _ hs1).hasSum
    have hle := hasSum_le (fun p => term_bound t σ hσ p) hB (hc.hasSum.add hA)
    rw [← riemannZeta_eulerProduct_exp_log hs1, ← riemannZeta_eulerProduct_exp_log hs2,
      𝓭               , 𝓭               , ← 𝔀           , 𝒾              , hC]
    exact hle
  have hs0 : (1 : ℂ) + t * Complex.I ≠ 1 := by
    intro h
    have h1 := congrArg 𝕔          h
    simp at h1
    exact ht h1
  have hcont : ContinuousAt riemannZeta (1 + t * Complex.I) :=
    (differentiableAt_riemannZeta hs0).continuousAt
  have h0 : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝 (1 : ℝ)) (𝓝 (1 : ℂ)) := by
    have h := 𝓸.tendsto                         1
    rwa [𝓖                 ] at h
  have hpath : Tendsto (fun σ : ℝ => (σ : ℂ) + t * Complex.I) (𝓝[>] (1 : ℝ))
      (𝓝 (1 + t * Complex.I)) := (h0.add_const _).mono_left nhdsWithin_le_nhds
  have hb : Tendsto (fun σ : ℝ => ‖riemannZeta ((σ : ℂ) + t * Complex.I)‖) (𝓝[>] (1 : ℝ))
      (𝓝 ‖riemannZeta (1 + t * Complex.I)‖) := (hcont.tendsto.comp hpath).norm
  have hto : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨h0.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    intro h
    have h1 : σ = 1 := by exact_mod_cast (Set.mem_singleton_iff.1 h)
    exact (ne_of_gt hσ) h1
  have hres := (riemannZeta_residue_one.comp hto).norm
  have hup : Tendsto (fun σ : ℝ => (σ - 1) *
      (𝒢        C * ‖riemannZeta ((σ : ℂ) + t * Complex.I)‖)) (𝓝[>] (1 : ℝ))
      (𝓝 ((1 - 1) * (𝒢        C * ‖riemannZeta (1 + t * Complex.I)‖))) :=
    (((continuous_sub_right (1 : ℝ)).tendsto 1).mono_left nhdsWithin_le_nhds).mul
      (hb.const_mul _)
  have hfin := le_of_tendsto_of_tendsto hres hup (by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    change ‖((σ : ℂ) - 1) * riemannZeta (σ : ℂ)‖ ≤
      (σ - 1) * (𝒢        C * ‖riemannZeta ((σ : ℂ) + t * Complex.I)‖)
    have hσ1 : (1 : ℝ) < σ := hσ
    have hn : ‖(σ : ℂ) - 1‖ = σ - 1 := by
      rw [← 𝓖                 , ← 𝔉                 , 𝒳                ,
        𝓔                   (by linarith)]
    rw [norm_mul, hn]
    exact mul_le_mul_of_nonneg_left (key σ hσ1) (by linarith))
  rw [norm_one, sub_self, zero_mul] at hfin
  linarith

end OMA239

end

open Filter Finset Real
open scoped Topology

private lemma divisor_mean (f g : ℕ → ℝ) (hs : Summable (fun d : ℕ => |g d|/d))
    (hg : ∀ n ≥ 1, f n = ∑ d ∈ n.divisors, g d) :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, f n) / N) atTop
      (𝓝 (∑' d : ℕ, g d / d)) := by
  classical
  let w (N d : ℕ) : ℝ := g d * ((N/d : ℕ) : ℝ) / N
  have hlim (d : ℕ) : Tendsto (fun N : ℕ => w N d) atTop (𝓝 (g d / d)) := by
    have h := (tendsto_nat_floor_mul_div_atTop
      (show 0 ≤ (d : ℝ)⁻¹ by positivity)).comp tendsto_natCast_atTop_atTop
    have hh : Tendsto (fun N : ℕ => ((N/d : ℕ) : ℝ) / N) atTop (𝓝 (d : ℝ)⁻¹) := by
      simpa [𝓊                , mul_comm (d : ℝ)⁻¹, ← div_eq_mul_inv, 𝔔                   ] using h
    simpa [w, div_eq_mul_inv, mul_assoc] using hh.const_mul (g d)
  have hbound : ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, ‖w N d‖ ≤ |g d| / d := by
    filter_upwards [eventually_gt_atTop 0] with N hN d
    have hn : (0 : ℝ) < N := 𝒪.mpr            hN
    change ‖g d * ((N/d : ℕ) : ℝ) / N‖ ≤ _
    rw [𝒬               , abs_div, abs_mul, 𝔷           , 𝔷           ]
    rw [div_le_iff₀ hn]
    have hb := mul_le_mul_of_nonneg_left (𝓦               (α := ℝ) (m := N) (n := d)) (abs_nonneg (g d))
    convert hb using 1 <;> ring
  have h := tendsto_tsum_of_dominated_convergence hs hlim hbound
  apply h.congr'
  filter_upwards with N
  change (∑' d, w N d) = _
  rw [tsum_eq_sum (s := range (N+1)) (fun d hd => by
    have hlt : N < d := by simpa using hd
    simp [w, 𝔬                hlt])]
  simp only [w, ← sum_div]
  congr 1
  have hrewrite (n : ℕ) (hn : n ∈ Icc 1 N) :
      f n = ∑ d ∈ range (N+1), if d ∣ n then g d else 0 := by
    rw [hg n (mem_Icc.mp hn).1, ← sum_filter]
    congr 1
    ext d
    simp only [𝓵               , mem_filter, mem_range]
    obtain ⟨hp, hle⟩ := mem_Icc.mp hn
    exact ⟨fun h => ⟨𝒿                 ((𝓒             hp h.1).trans hle), h.1⟩,
      fun h => ⟨h.2, by omega⟩⟩
  rw [sum_congr rfl hrewrite, sum_comm]
  apply sum_congr rfl
  intro d _
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  have he : (Icc 1 N).filter (d ∣ ·) = (range (N+1)).filter (fun k => k ≠ 0 ∧ d ∣ k) := by
    ext k
    simp only [mem_filter, mem_Icc, mem_range]
    omega
  rw [he, Nat.card_multiples']

/-- Every sign-valued multiplicative function has a Cesàro mean. -/
theorem OMA.solution : type_of% @Erdos239.erdos_239 := by
  intro f ⟨hsign, hmul, hone⟩
  by_cases hsum : Summable (fun p : Nat.Primes => (1 - f p) / (p.val : ℝ))
  · obtain ⟨g, hg, hfg⟩ := O2E239H1.main_H1 f hsign hmul hone hsum
    exact ⟨_, divisor_mean f g hg hfg⟩
  have hbounded (n : ℕ) (hn : 1 ≤ n) : |f n| ≤ 1 := by
    rcases hsign n hn with h | h <;> simp [h]
  refine ⟨0, OMA239Independent.completely_multiplicative_core_mean_zero f hbounded hmul hone
    (Erdos239CompactStep.compact_step f hbounded ?_)⟩
  intro t ht
  by_cases hzero : t = 0
  · subst t
    exact hsum (by simpa using ht)
  apply OMA239.main_thm (2 * t) (mul_ne_zero (by norm_num) hzero)
  apply Summable.of_nonneg_of_le (f := fun p : Nat.Primes =>
    4 * ((1 - f p * cos (t * log p.val)) / p.val))
  · intro p
    exact div_nonneg (sub_nonneg.mpr (cos_le_one _)) (𝒰               _)
  · intro p
    rw [mul_assoc 2 t, cos_two_mul, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (𝒰               _)
    rcases hsign p p.property.one_lt.le with hp | hp <;>
      rw [hp] <;> nlinarith [sq_nonneg (1 + cos (t * log p.val)),
        sq_nonneg (1 - cos (t * log p.val))]
  · exact ht.mul_left 4
