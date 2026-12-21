import FormalConjectures.Paper.LatinSquare
import Mathlib
open Complex renaming I → 𝒨,exp → 𝒶,norm_natCast → 𝓏,exp_add → 𝔊,normSq_eq_norm_sq → 𝔎,exp_int_mul_two_pi_mul_I → 𝔟,mul_conj → 𝔦,ofReal_ne_zero → 𝔸,exp_eq_one_iff → 𝔹,conj_ofReal → 𝕈,ofReal_re → 𝕙,I_ne_zero → 𝕚,norm_prod → 𝖂,norm_conj → 𝖃,exp_zero → 𝖄,exp_ne_zero → 𝖅,exp_conj → 𝖆,continuous_re → 𝖇,continuous_ofReal → 𝖈,conj_I → 𝖉
open Filter renaming eventually_ge_atTop → 𝔍,Tendsto → 𝕩,atTop → 𝕬
open Finite renaming injective_iff_bijective → 𝔇
open Finset renaming mem_filter → 𝒜,mem_univ → 𝒝,univ → 𝒞,mem_singleton → 𝒠,mem_image → 𝒣,sum_congr → 𝒤,mem_insert → 𝒥,disjoint_left → 𝒧,range → 𝒬,mem_of_mem_erase → 𝒭,card_univ → 𝒯,sum_const → 𝒱,mem_erase → 𝒲,mem_insert_self → 𝒳,mem_biUnion → 𝒵,mem_product → 𝒷,pair_comm → 𝒹,mul_sum → 𝒺,card_pos → 𝒼,mem_sdiff → 𝒽,card_biUnion → 𝒿,sum_bij → 𝓀,mem_range → 𝓁,card_pair → 𝓂,card_image_of_injective → 𝓃,sum_le_sum → 𝓄,sum_filter → 𝓉,sum_mul → 𝓋,mem_insert_of_mem → 𝓌,mem_singleton_self → 𝓔,subset_univ → 𝓘,card_eq_two → 𝓙,mem_coe → 𝓚,prod_congr → 𝓛,card_le_card_of_injOn → 𝓜,card_le_card → 𝓡,add_sum_erase → 𝓨,induction_on → 𝓫,prod_mul_distrib → 𝓬,sum_biUnion → 𝓮,sum_add_distrib → 𝓯,card_insert_of_notMem → 𝓰,card_image_of_injOn → 𝓴,prod_eq_zero → 𝓹,sum_filter_add_sum_filter_not → 𝓺,card_erase_of_mem → 𝓼,sum_comm → 𝓽,mem_powersetCard → 𝔁,inter_univ → 𝔄,card_sdiff → 𝔅,image_injective → 𝔆,sum_sub_distrib → 𝔑,card_bij → 𝔓,prod_coe_sort → 𝔘,sum_le_sum_of_subset_of_nonneg → 𝔙,powersetCard → 𝔚,card_product → 𝔛,card_le_univ → 𝔜,card_sdiff_add_card_eq_card → 𝔞,card_equiv → 𝔡,card_empty → 𝔢,not_nonempty_iff_eq_empty → 𝔣,sum_fiberwise_of_maps_to → 𝔧,sum_image → 𝔭,sum_pair → 𝔳,sum_div → 𝔴,abs_sum_le_sum_abs → 𝔶,ne_of_mem_erase → 𝔿,sum_const_zero → 𝕃,card_filter_le → 𝕄,sum_singleton → 𝕇,sum_product' → 𝕎,notMem_empty → 𝕏,insert_erase → 𝕐,erase_insert → 𝕑,card_eq_zero → 𝕒,sum_eq_zero → 𝕖,prod_subset → 𝕗,card_eq_one → 𝕘,sum_nonneg → 𝕢,sum_insert → 𝕣,sum_ite → 𝕨,surjOn_of_injOn_of_card_le → 𝖌,sum_tsub_distrib → 𝖍,sum_subset → 𝖎,sum_range_id_mul_two → 𝖏,sum_neg_distrib → 𝖐,sum_filter_of_ne → 𝖑,sum_fiberwise' → 𝖒,sum_equiv → 𝖓,sum_eq_single → 𝖔,sum_const_nat → 𝖕,sum_coe_sort → 𝖖,sum_add_sum_compl → 𝖗,subset_insert → 𝖘,prod_range_add_one_eq_factorial → 𝖙,prod_pow → 𝖚,prod_pos → 𝖛,prod_insert → 𝖜,prod_fiberwise' → 𝖝,prod_div_distrib → 𝖞,prod_const → 𝖟,prod_biUnion → Ā,mem_union → ā,induction → Ă,image_insert → ă,filter_subset_filter → Ą,filter_congr_decidable → ą,filter → Ć,ext → ć,erase_subset → Ĉ,eq_univ_of_card → ĉ,eq_of_subset_of_card_le → Ċ,card_union_le → ċ,card_singleton → Č,card_range → č,card_powersetCard → Ď,card_le_one → ď,card_filter → Đ,card_compl → đ
open Fintype renaming card → 𝒢,card_fin → 𝒦,card_subtype → 𝓅,sum_prod_type → 𝓊,card_coe → 𝓎,card_perm → 𝓑,card_subtype_compl → 𝓒,card_congr → 𝓗,prod_sum → 𝓪,equivFinOfCardEq → 𝔏,card_subtype_eq → 𝔐,bijective_iff_injective_and_card → 𝔔,card_pos → 𝔥,card_eq_zero_iff → 𝔵,card_pos_iff → 𝕂,card_prod → 𝕕,card_sum → 𝕠,card_fun → 𝕡,sum_sum_type → 𝕽,sum_equiv → 𝕾,equivOfCardEq → 𝕿,card_lt_of_injective_not_surjective → 𝖀,card_eq → 𝖁
open Function renaming onFun → 𝒸,Injective → 𝒻,Bijective → 𝓖,comp_apply → 𝔋,update_of_ne → 𝔷,Surjective → 𝕁,comp_def → 𝕍,comp → 𝕦,update → 𝕺,ne_iff → 𝕻,injective_id → 𝕼
open Function.Embedding renaming ext → 𝔝
open Int renaming induction_on → 𝓻
open List renaming nodup_cons → 𝓲,ofFn → 𝔱,length_ofFn → 𝔲,take_succ_cons → į,nodup_ofFn → İ,mem_toFinset → ı,mem_take_iff_getElem → Ĳ,mem_ofFn → ĳ,mem_cons → Ĵ,getElem_ofFn → ĵ
open Matrix renaming of_apply → 𝔌,transpose_apply → 𝖊,of → 𝖋
open Nat renaming pos_of_ne_zero → 𝒾,mul_le_mul_left → 𝓇,cast_ne_zero → 𝓈,cast_pos → 𝓍,factorial_succ → 𝓐,factorial_pos → 𝓓,cast_mul → 𝓣,factorial_ne_zero → 𝓧,cast_sub → 𝓱,pow_log_le_self → 𝓾,pow_le_pow_left → 𝓿,cast_nonneg → 𝔂,sub_add_cancel → 𝔃,descFactorial_pos → 𝔉,mod_eq_of_lt → 𝔒,descFactorial_succ → 𝔖,add_sub_cancel → 𝔤,cast_one → 𝔯,lt_succ_of_le → 𝔰,mul_sub_left_distrib → 𝕀,cast_add → 𝕉,one_le_iff_ne_zero → 𝕊,mul_factorial_pred → 𝕌,le_log_iff_pow_le → 𝕔,card → 𝕛,le_zero → 𝕜,pow_le_pow_right → 𝕟,sub_le → 𝕤,mod_eq_sub_mod → 𝕥,multinomial → 𝕫,mul_le_mul → 𝕯,cast_ofNat → 𝕰,card_congr → 𝕱,cast_sum → 𝕸,zero_le → 𝕹
open Real renaming exp → 𝒩,log → 𝒪,sqrt → 𝒰,exp_pos → 𝓢,exp_nat_mul → 𝓥,log_le_sub_one_of_pos → 𝓦,rpow_natCast → 𝓩,sqrt_nonneg → 𝓭,sqrt_pos_of_pos → 𝓵,sq_sqrt → 𝓶,log_mul → 𝓷,log_div → 𝓸,exp_le_exp → 𝔀,exp_nonneg → 𝔕,log_pow → 𝔨,log_inv → 𝔩,exp_add → 𝔪,dist_eq → 𝔫,sqrt_le_left → 𝔬,rpow_le_rpow_of_exponent_le → 𝔮,log_sqrt → 𝔺,log_prod → 𝔾,log_le_log_iff → 𝕝,exp_lt_one_iff → 𝕞,pi_ne_zero → 𝕪,rpow_mul → 𝕭,rpow_add → 𝕮,log_exp → 𝕳,exp_sub → 𝕴,exp_neg → 𝕵,exp_log → 𝕶,tendsto_exp_atBot → Ę,sum_le_exp_of_nonneg → ę,sqrt_pos → Ě,sqrt_mul → ě,sqrt_le_sqrt → Ĝ,rpow_pos_of_pos → ĝ,rpow_one → Ğ,rpow_neg → ğ,rpow_lt_one → Ġ,rpow_le_rpow_of_nonpos → ġ,rpow_inv_natCast_pow → Ģ,rpow_def_of_pos → ģ,pi_pos → Ĥ,one_lt_rpow → ĥ,norm_of_nonneg → Ħ,log_le_iff_le_exp → ħ,le_log_one_add_of_nonneg → Ĩ,isLittleO_log_id_atTop → ĩ,geom_mean_le_arith_mean → Ī,exp_zero → ī,exp_mul → Ĭ,exp_bound_div_one_sub_of_interval → ĭ,continuous_exp → Į
open Set renaming InjOn → 𝕅
open ZMod renaming stdAddChar → 𝒡,finEquiv → 𝒴,val_natCast_of_lt → 𝓆,card → 𝓠,isPrimitive_stdAddChar → 𝓳,stdAddChar_apply → 𝔈,natCast_zmod_val → 𝔗,val → 𝕓,val_eq_zero → 𝕧,val_add → 𝕲,val_lt → 𝕷,val_injective → Ē,toCircle_apply → ē,neg_eq_self_iff → Ĕ,natCast_self → ĕ,natCast_mod → Ė,injective_stdAddChar → ė


section RedScope
-- Credit: @jacklarmer.
namespace OMA.R_LatinSquare_numTransversalsZn_R2

/-- An exponential lower bound for complete mappings with a prescribed value at zero. -/
def H1 : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ n : ℕ, 3 ≤ n → Odd n →
    a ^ n * (n-1).factorial ≤
      (𝕛 {σ : Equiv.Perm (ZMod n) // 𝓖 (fun x ↦ x + σ x) ∧ σ 0 = 0} : ℝ)

/-- The finite upper bound obtained by pairing factors of the entropy product. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → (LatinSquare.z (2*k+1) : ℝ) ≤
    (3/4 : ℝ)^k * (2*k+1).factorial

lemma cyclic_transversals_eq_complete_mappings (n : ℕ) (hn : 0 < n) :
    LatinSquare.z n = 𝕛 {σ : Equiv.Perm (ZMod n) // 𝓖 fun x ↦ x + σ x} := by
  classical
  cases n with
  | zero => omega
  | succ k =>
    let X := Fin (k + 1)
    let T := {f : X → X // 𝒻 f ∧ 𝒻 (fun x ↦ x + f x)}
    let C := {σ : Equiv.Perm X // 𝓖 fun x ↦ x + σ x}
    have bij (f : X → X) (hf : 𝒻 f) : 𝓖 f :=
      (𝔔 f).mpr ⟨hf, rfl⟩
    let e : T ≃ C :=
      { toFun := fun ⟨f, hf, hs⟩ ↦ ⟨Equiv.ofBijective f (bij f hf), bij _ hs⟩
        invFun := fun ⟨σ, hs⟩ ↦ ⟨σ, σ.injective, hs.injective⟩
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨σ, _⟩ ↦ by
          apply Subtype.ext
          apply Equiv.ext
          intro x
          rfl }
    unfold LatinSquare.z numTransversals
    rw [← Nat.card_eq_fintype_card]
    exact 𝕱 e

lemma complete_mappings_factor (n : ℕ) (_hn : 0 < n) :
    𝕛 {σ : Equiv.Perm (ZMod n) // 𝓖 fun x ↦ x + σ x} =
      n * 𝕛 {σ : Equiv.Perm (ZMod n) // 𝓖 (fun x ↦ x + σ x) ∧ σ 0 = 0} := by
  let G := ZMod n
  let C := {σ : Equiv.Perm G // 𝓖 fun x ↦ x + σ x}
  let D := {σ : Equiv.Perm G // 𝓖 (fun x ↦ x + σ x) ∧ σ 0 = 0}
  let t (a : G) : Equiv.Perm G :=
    { toFun := fun x ↦ x + a
      invFun := fun x ↦ x - a
      left_inv := fun x ↦ add_sub_cancel_right x a
      right_inv := fun x ↦ sub_add_cancel x a }
  let shift (p : C) (a : G) : C :=
    ⟨p.1.trans (t a), by
      have h := (t a).bijective.comp p.2
      simpa only [𝕍, Equiv.trans_apply, t, Equiv.coe_fn_mk, add_assoc] using h⟩
  let e : C ≃ G × D :=
    { toFun := fun p ↦ (p.1 0, ⟨(shift p (-(p.1 0))).1,
        (shift p (-(p.1 0))).2, by simp [shift, t]⟩)
      invFun := fun q ↦ shift ⟨q.2.1, q.2.2.1⟩ q.1
      left_inv := by
        intro p
        apply Subtype.ext
        apply Equiv.ext
        intro x
        simp [shift, t]
      right_inv := by
        rintro ⟨a, σ, hs, hz⟩
        apply Prod.ext
        · simp [shift, t, hz]
        · apply Subtype.ext
          apply Equiv.ext
          intro x
          simp [shift, t, hz, add_assoc] }
  simpa only [Nat.card_prod, Nat.card_zmod, G, C, D] using 𝕱 e

theorem main : H1 → H2 → type_of% @LatinSquare.numTransversalsZn := by
  rintro ⟨a, ha, lower⟩ upper
  let b := min a (1/2 : ℝ)
  have hb : 0 < b := lt_min ha (by norm_num)
  refine ⟨b, hb, (99/100 : ℝ), by norm_num, lt_of_le_of_lt (min_le_right _ _) (by norm_num), ?_⟩
  intro n hn odd
  constructor
  · have pos : 0 < n := by omega
    have idcard := (cyclic_transversals_eq_complete_mappings n pos).trans
      (complete_mappings_factor n pos)
    have hfac : (n : ℝ) * (n-1).factorial = n.factorial := by
      exact_mod_cast 𝕌 pos.ne'
    rw [idcard, 𝓣, ← hfac]
    calc
      b ^ n * ((n : ℝ) * (n-1).factorial) = (n : ℝ) * (b ^ n * (n-1).factorial) := by ring
      _ ≤ (n : ℝ) * (a ^ n * (n-1).factorial) := by
        gcongr
        exact min_le_left _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (lower n hn odd) (by positivity)
  · obtain ⟨k, rfl⟩ := odd
    have hk : 1 ≤ k := by omega
    refine (upper k hk).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    calc
      (3/4 : ℝ) ^ k ≤ ((99/100 : ℝ)^3) ^ k :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) k
      _ = (99/100 : ℝ)^(3*k) := (pow_mul _ _ _).symm
      _ ≤ (99/100 : ℝ)^(2*k+1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

end OMA.R_LatinSquare_numTransversalsZn_R2
end RedScope

namespace ChildH1
-- Source: proofs/LatinSquare.growthRateZn.lean
section

-- Source: reductions/LatinSquare.growthRateZn.R1.lean
section

-- Credit: @marcusbuffett
namespace OMA.R_LatinSquare_growthRateZn_R1
open LatinSquare Real Filter
open scoped Topology

/-- Eberhard–Manners–Mrazović's enumeration of transversals in odd cyclic groups. -/
def H1 : Prop := Tendsto (fun k : ℕ ↦ let n := 2*k+1; (z n : ℝ) / ((n.factorial : ℝ)^2 / (n : ℝ)^(n-1))) atTop (𝓝 (exp (-(1/2))))

/-- The logarithm of the factorial normalization, divided by the order, tends to minus one. -/
def H2 : Prop := Tendsto (fun n : ℕ ↦ (log (n.factorial : ℝ) -
  ((n : ℝ)-1)*log n) / n) atTop (𝓝 (-1))

theorem main : H1 → H2 → type_of% @LatinSquare.growthRateZn := by
  intro count stirling
  let n (k : ℕ) := 2*k+1
  let q (k : ℕ) := (z (n k) : ℝ) / (((n k).factorial : ℝ)^2 / (n k : ℝ)^(n k-1))
  have hn : Tendsto n atTop atTop := by
    refine tendsto_atTop.2 (fun m ↦ ?_)
    filter_upwards [eventually_ge_atTop m] with k hk
    dsimp [n]
    omega
  have hNr : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hq : Tendsto q atTop (𝓝 (exp (-(1/2)))) := count
  have small := (hq.log (exp_pos _).ne').div_atTop hNr
  have sum := (stirling.comp hn).add small
  rw [add_zero] at sum
  apply sum.congr'
  filter_upwards [hq.eventually (lt_mem_nhds (exp_pos _))] with k hpos
  have hn1 : 1 ≤ n k := by dsimp [n]; omega
  have hnr : (0 : ℝ) < n k := by exact_mod_cast hn1
  have fpos : (0 : ℝ) < (n k).factorial := by positivity
  have zpos : (0 : ℝ) < z (n k) := by
    dsimp [q] at hpos
    exact (div_pos_iff_of_pos_right (by positivity)).mp hpos
  change (log ((n k).factorial : ℝ) - ((n k : ℝ)-1) * log (n k)) / (n k) +
    log (q k) / (n k) = 1 / (2 * (k : ℝ) + 1) * log ((z (n k) : ℝ) / (n k).factorial)
  have castN : (n k : ℝ) = 2*(k : ℝ)+1 := by simp [n]
  rw [← castN]
  simp (disch := positivity) only [q,𝓸,𝔨, 𝓱 hn1, 𝔯,𝕰]
  ring

end OMA.R_LatinSquare_growthRateZn_R1

end

-- Source: reductions/LatinSquare.growthRateZn.R1.H1.R1.lean
section

-- Reduction LatinSquare.growthRateZn.R1.H1.R1 of LatinSquare.growthRateZn.R1.H1
-- Credit: @Narden91

/-!
# Eberhard-Manners-Mrazović Fourier Circle-Method Reduction for Cyclic Latin Square Transversals

This reduction proves `OMA.R_LatinSquare_growthRateZn_R1.H1` (the asymptotic transversal count
`z(2k + 1) ~ exp(-1/2) * n!^2 / n^(n - 1)` for the Cayley table of `ℤ / nℤ`, `n = 2k + 1`)
by formalizing the exact discrete Fourier circle method of Eberhard, Manners, and Mrazović
(*Additive triples of bijections, or the toroidal semiqueens problem*, J. Eur. Math. Soc. 21
(2019), 441-463, `arXiv:1510.05987`).

For each odd `n = 2k + 1` and character `r : Fin n → ZMod n`, let
`F_n(r) = ∑ π : Equiv.Perm (Fin n), ∏ i : Fin n, exp(2πi (r i * (π i).val) / n)`
be the Fourier coefficient of the set of permutations in `(ZMod n)^n`.

Inside `main`, we prove completely unconditionally:
1. **Additive-triple bijection (`card_additive_triples_eq`):** multiplying `LatinSquare.z n` by `n!`
   gives the exact count of triples `(π₁, π₂, π₃) ∈ (Equiv.Perm (Fin n))³` satisfying
   `∀ i, π₁ i + π₂ i = π₃ i` in `Fin n`.
2. **Additive character orthogonality on `ZMod n` (`sum_exp_zmod_mul`):** for every `n > 0`
   (no primality assumption needed), `∑_{x : ZMod n} e_n(x * d) = if d = 0 then n else 0`.
3. **Exact Fourier third-moment identity (`fourier_third_moment_eq`):**
   `∑_{r : Fin n → ZMod n} F_n(r)^2 * conj(F_n(r)) = n^n * n! * z(n)`.
4. **Major/minor arc splitting and normalization:** partitioning characters `r : Fin n → ZMod n`
   by defect count `∃ c : ZMod n, #{i : r i ≠ c} ≤ Nat.log 2 n` into major arcs (`H1`) and minor
   arcs (`H2`), normalizing by `n * (n!)^3`, and taking real parts yields the target limit.

The reduction cleanly isolates the two analytic milestones of Eberhard-Manners-Mrazović (2019):
* `H1` (major-arc main term): the normalized sum over characters with at most `Nat.log 2 n`
  deviations from a constant value converges to `exp(-1/2)`.
* `H2` (minor-arc cancellation): the normalized sum over the remaining high-defect characters
  converges to `0`.
-/

namespace OMA.R_LatinSquare_growthRateZn_R1_H1_R1

open Filter
open scoped Topology BigOperators

/-- Eberhard-Manners-Mrazović major-arc evaluation: for odd `n = 2k + 1`, the normalized Fourier
third moment summed over characters `r : Fin n → ZMod n` differing from some constant `c : ZMod n`
in at most `Nat.log 2 n` coordinates converges to `exp(-1/2)`. -/
def H1 : Prop :=
  Tendsto
    (fun k : ℕ =>
      let n : ℕ := 2 * k + 1
      let F : (Fin n → ZMod n) → ℂ := fun r =>
        ∑ π : Equiv.Perm (Fin n), ∏ i : Fin n, 𝒶 (2 * Real.pi * 𝒨 *
            (((r i * ((π i).val : ZMod n)).val : ℕ) : ℂ) / (n : ℂ))
      (∑ r ∈ (𝒞 : Finset (Fin n → ZMod n)).filter
          (fun r => ∃ c : ZMod n,
            ((𝒞 : Finset (Fin n)).filter (fun i => r i ≠ c)).card ≤ Nat.log 2 n),
        F r ^ 2 * starRingEnd ℂ (F r)) /
        ((n : ℂ) * (n.factorial : ℂ) ^ 3))
    atTop (𝓝 ((𝒩 (-(1 / 2 : ℝ)) : ℝ) : ℂ))

/-- Eberhard-Manners-Mrazović minor-arc cancellation: for odd `n = 2k + 1`, the normalized Fourier
third moment summed over characters `r : Fin n → ZMod n` differing from every constant `c : ZMod n`
in strictly more than `Nat.log 2 n` coordinates converges to `0`. -/
def H2 : Prop :=
  Tendsto
    (fun k : ℕ =>
      let n : ℕ := 2 * k + 1
      let F : (Fin n → ZMod n) → ℂ := fun r =>
        ∑ π : Equiv.Perm (Fin n), ∏ i : Fin n, 𝒶 (2 * Real.pi * 𝒨 *
            (((r i * ((π i).val : ZMod n)).val : ℕ) : ℂ) / (n : ℂ))
      (∑ r ∈ (𝒞 : Finset (Fin n → ZMod n)).filter
          (fun r => ¬ ∃ c : ZMod n,
            ((𝒞 : Finset (Fin n)).filter (fun i => r i ≠ c)).card ≤ Nat.log 2 n),
        F r ^ 2 * starRingEnd ℂ (F r)) /
        ((n : ℂ) * (n.factorial : ℂ) ^ 3))
    atTop (𝓝 (0 : ℂ))

section Proof

private lemma card_additive_triples_eq (n : ℕ) :
    ((𝒞 : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n))).filter
        (fun t => ∀ i : Fin n, t.1 i + t.2.1 i = t.2.2 i)).card =
      n.factorial * LatinSquare.z n := by
  have hL : LatinSquare.z n = 𝒢 {σ : Fin n → Fin n // 𝒻 σ ∧ 𝒻 (fun i : Fin n => i + σ i)} := by
    unfold LatinSquare.z numTransversals
    refine 𝓗 (Equiv.subtypeEquivRight fun σ => ?_)
    simp [IsTransversal, 𝔌]
  have hT : ((𝒞 : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n))).filter
        (fun t => ∀ i : Fin n, t.1 i + t.2.1 i = t.2.2 i)).card = 𝒢 {t : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n) //
        ∀ i : Fin n, t.1 i + t.2.1 i = t.2.2 i} := by
    rw [𝓅]
  rw [hT, hL]
  have heq :
      (Equiv.Perm (Fin n) ×
        {σ : Fin n → Fin n // 𝒻 σ ∧ 𝒻 (fun i : Fin n => i + σ i)}) ≃
      {t : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n) //
        ∀ i : Fin n, t.1 i + t.2.1 i = t.2.2 i} :=
    { toFun := fun ⟨π₁, ⟨σ, hσ, hsum⟩⟩ =>
        let eσ : Equiv.Perm (Fin n) := Equiv.ofBijective σ (𝔇.mp hσ)
        let eτ : Equiv.Perm (Fin n) :=
          Equiv.ofBijective (fun i : Fin n => i + σ i) (𝔇.mp hsum)
        ⟨(π₁, π₁.trans eσ, π₁.trans eτ), fun i => by
          change π₁ i + σ (π₁ i) = π₁ i + σ (π₁ i)
          rfl⟩
      invFun := fun ⟨⟨π₁, π₂, π₃⟩, h⟩ =>
        ⟨π₁, ⟨fun j => π₂ (π₁.symm j),
          π₂.injective.comp π₁.symm.injective,
          by
            have hfun : (fun j : Fin n => j + π₂ (π₁.symm j)) = fun j => π₃ (π₁.symm j) := by
              funext j
              have hj := h (π₁.symm j)
              simpa using hj
            rw [hfun]
            exact π₃.injective.comp π₁.symm.injective⟩⟩
      left_inv := fun ⟨π₁, ⟨σ, hσ, hsum⟩⟩ => by
        ext i
        · rfl
        · simp [Equiv.trans_apply, Equiv.ofBijective_apply]
      right_inv := fun ⟨⟨π₁, π₂, π₃⟩, h⟩ => by
        apply Subtype.ext
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · apply Equiv.ext
          intro i
          simp [Equiv.trans_apply, Equiv.ofBijective_apply]
        · apply Equiv.ext
          intro i
          simpa [Equiv.trans_apply, Equiv.ofBijective_apply] using h i }
  rw [← 𝓗 heq, 𝕕, 𝓑, 𝒦]

private lemma exp_zmod_add {n : ℕ} [NeZero n] (a b : ZMod n) :
    𝒶 (2 * Real.pi * 𝒨 * (((a + b).val : ℕ) : ℂ) / (n : ℂ)) = 𝒶 (2 * Real.pi * 𝒨 * ((a.val : ℕ) : ℂ) / (n : ℂ)) * 𝒶 (2 * Real.pi * 𝒨 * ((b.val : ℕ) : ℂ) / (n : ℂ)) := by
  have hn : (n : ℂ) ≠ 0 := 𝓈.mpr (NeZero.ne n)
  rw [← 𝔊]
  have hval : (a + b).val + n * ((a.val + b.val) / n) = a.val + b.val := by
    rw [𝕲]
    exact Nat.mod_add_div (a.val + b.val) n
  set q : ℕ := (a.val + b.val) / n
  have hvalC : (((a + b).val : ℕ) : ℂ) + (n : ℂ) * (q : ℂ) = (a.val : ℂ) + (b.val : ℂ) := by
    exact_mod_cast hval
  have hdiff :
      2 * Real.pi * 𝒨 * (((a + b).val : ℕ) : ℂ) / (n : ℂ) -
        (2 * Real.pi * 𝒨 * ((a.val : ℕ) : ℂ) / (n : ℂ) +
          2 * Real.pi * 𝒨 * ((b.val : ℕ) : ℂ) / (n : ℂ)) =
      (-(q : ℤ) : ℂ) * (2 * Real.pi * 𝒨) := by
    have hsub : (((a + b).val : ℕ) : ℂ) - (a.val : ℂ) - (b.val : ℂ) = -((n : ℂ) * (q : ℂ)) := by
      linear_combination hvalC
    calc
      2 * Real.pi * 𝒨 * (((a + b).val : ℕ) : ℂ) / (n : ℂ) -
          (2 * Real.pi * 𝒨 * ((a.val : ℕ) : ℂ) / (n : ℂ) +
            2 * Real.pi * 𝒨 * ((b.val : ℕ) : ℂ) / (n : ℂ))
          = 2 * Real.pi * 𝒨 * ((((a + b).val : ℕ) : ℂ) - (a.val : ℂ) - (b.val : ℂ)) / (n : ℂ) := by
              ring
      _ = 2 * Real.pi * 𝒨 * (-((n : ℂ) * (q : ℂ))) / (n : ℂ) := by rw [hsub]
      _ = (-(q : ℤ) : ℂ) * (2 * Real.pi * 𝒨) := by
          push_cast
          field_simp [hn]
  have hexp_eq :
      2 * Real.pi * 𝒨 * (((a + b).val : ℕ) : ℂ) / (n : ℂ) =
        (2 * Real.pi * 𝒨 * ((a.val : ℕ) : ℂ) / (n : ℂ) +
          2 * Real.pi * 𝒨 * ((b.val : ℕ) : ℂ) / (n : ℂ)) +
        (-(q : ℤ) : ℂ) * (2 * Real.pi * 𝒨) := by
    linear_combination hdiff
  have hq_exp : 𝒶 ((-(q : ℤ) : ℂ) * (2 * Real.pi * 𝒨)) = 1 := by
    rw [← Int.cast_neg]
    exact 𝔟 (-(q : ℤ))
  rw [hexp_eq, 𝔊, hq_exp, mul_one]

private lemma exp_zmod_conj {n : ℕ} [NeZero n] (a : ZMod n) :
    starRingEnd ℂ (𝒶 (2 * Real.pi * 𝒨 * ((a.val : ℕ) : ℂ) / (n : ℂ))) = 𝒶 (2 * Real.pi * 𝒨 * (((-a).val : ℕ) : ℂ) / (n : ℂ)) := by
  have h1 :
      starRingEnd ℂ (𝒶 (2 * Real.pi * 𝒨 * ((a.val : ℕ) : ℂ) / (n : ℂ))) * 𝒶 (2 * Real.pi * 𝒨 * ((a.val : ℕ) : ℂ) / (n : ℂ)) = 1 := by
    rw [← 𝖆]
    have hconj :
        starRingEnd ℂ (2 * Real.pi * 𝒨 * ((a.val : ℕ) : ℂ) / (n : ℂ)) =
          -(2 * Real.pi * 𝒨 * ((a.val : ℕ) : ℂ) / (n : ℂ)) := by
      simp only [map_div₀, map_mul, map_ofNat, 𝕈, 𝖉, map_natCast]
      ring
    rw [hconj, ← 𝔊, neg_add_cancel, 𝖄]
  have h2 :
      𝒶 (2 * Real.pi * 𝒨 * (((-a).val : ℕ) : ℂ) / (n : ℂ)) * 𝒶 (2 * Real.pi * 𝒨 * ((a.val : ℕ) : ℂ) / (n : ℂ)) = 1 := by
    rw [← exp_zmod_add (-a) a, neg_add_cancel]
    simp
  exact mul_right_cancel₀ (𝖅 _) (h1.trans h2.symm)

private lemma exp_zmod_ne_one {n : ℕ} [NeZero n] {d : ZMod n} (hd : d ≠ 0) :
    𝒶 (2 * Real.pi * 𝒨 * ((d.val : ℕ) : ℂ) / (n : ℂ)) ≠ 1 := by
  intro h
  obtain ⟨k, hk⟩ := 𝔹.mp h
  have h2piI : (2 * Real.pi * 𝒨 : ℂ) ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := 𝔸.mpr 𝕪
    exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) 𝕚
  have hn : (n : ℂ) ≠ 0 := 𝓈.mpr (NeZero.ne n)
  have hrat : ((d.val : ℕ) : ℂ) / (n : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ h2piI
    calc
      2 * Real.pi * 𝒨 * (((d.val : ℕ) : ℂ) / (n : ℂ))
          = 2 * Real.pi * 𝒨 * ((d.val : ℕ) : ℂ) / (n : ℂ) := by ring
      _ = (k : ℂ) * (2 * Real.pi * 𝒨) := hk
      _ = 2 * Real.pi * 𝒨 * (k         : ℂ) := by ring
  have hmul : ((d.val : ℕ) : ℂ) = (k : ℂ) * (n : ℂ) := (div_eq_iff hn).mp hrat
  have hmulZ : (d.val : ℤ) = k * (n : ℤ) := by exact_mod_cast hmul
  have hlt : d.val < n := 𝕷 d
  have hpos : 0 < d.val := by
    by_contra h0
    have hz : d.val = 0 := by omega
    exact hd ((𝕧 d).mp hz)
  have hk_lt : k < 1 := by nlinarith
  have hk_gt : 0 < k := by nlinarith
  omega

private lemma sum_exp_zmod_mul {n : ℕ} [NeZero n] (d : ZMod n) :
    (∑ x : ZMod n, 𝒶 (2 * Real.pi * 𝒨 * (((x * d).val : ℕ) : ℂ) / (n : ℂ))) =
      if d = 0 then (n : ℂ) else 0 := by
  by_cases hd : d = 0
  · subst hd
    simp [𝓠]
  · rw [if_neg hd]
    set S : ℂ :=
      ∑ x : ZMod n, 𝒶 (2 * Real.pi * 𝒨 * (((x * d).val : ℕ) : ℂ) / (n : ℂ))
    set ζ : ℂ := 𝒶 (2 * Real.pi * 𝒨 * ((d.val : ℕ) : ℂ) / (n : ℂ))
    have hζ : ζ ≠ 1 := exp_zmod_ne_one hd
    have hmul : ζ * S = S := by
      dsimp [S, ζ]
      rw [𝒺]
      have hterm : ∀ x : ZMod n, 𝒶 (2 * Real.pi * 𝒨 * ((d.val : ℕ) : ℂ) / (n : ℂ)) * 𝒶 (2 * Real.pi * 𝒨 * (((x * d).val : ℕ) : ℂ) / (n : ℂ)) = 𝒶 (2 * Real.pi * 𝒨 * ((((x + 1) * d).val : ℕ) : ℂ) / (n : ℂ)) := by
        intro x
        rw [← exp_zmod_add d (x * d)]
        have harg : d + x * d = (x + 1) * d := by ring
        rw [harg]
      simp_rw [hterm]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod n))
        (fun y : ZMod n => 𝒶 (2 * Real.pi * 𝒨 * (((y * d).val : ℕ) : ℂ) / (n : ℂ)))
    have hzero : (ζ - 1) * S = 0 := by linear_combination hmul
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hζ)

private lemma sum_prod_exp_zmod {n : ℕ} [NeZero n] (g : Fin n → ZMod n) :
    (∑ r : Fin n → ZMod n, ∏ i : Fin n, 𝒶 (2 * Real.pi * 𝒨 * (((r i * g i).val : ℕ) : ℂ) / (n : ℂ))) =
      if ∀ i : Fin n, g i = 0 then (n : ℂ) ^ n else 0 := by
  rw [← 𝓪 (fun i x => 𝒶 (2 * Real.pi * 𝒨 * (((x * g i).val : ℕ) : ℂ) / (n : ℂ)))]
  simp_rw [sum_exp_zmod_mul]
  by_cases hg : ∀ i : Fin n, g i = 0
  · rw [if_pos hg]
    simp [hg]
  · rw [if_neg hg]
    push Not at hg
    obtain ⟨i₀, hi₀⟩ := hg
    exact 𝓹 (𝒝 i₀) (if_neg hi₀)

private lemma fin_add_eq_iff_zmod {n : ℕ} [NeZero n] (a b c : Fin n) :
    ((a.val : ZMod n) + (b.val : ZMod n) + -(c.val : ZMod n) = 0) ↔ a + b = c := by
  have hcast : (((a + b : Fin n).val : ℕ) : ZMod n) = (a.val : ZMod n) + (b.val : ZMod n) := by
    rw [Fin.val_add, Ė, 𝕉]
  rw [← hcast, add_neg_eq_zero]
  constructor
  · intro h
    have hv := congrArg 𝕓 h
    rw [𝓆 (a + b).isLt, 𝓆 c.isLt] at hv
    exact Fin.ext hv
  · intro h
    rw [h]

private lemma fourier_third_moment_eq (n : ℕ) [NeZero n] :
    (∑ r : Fin n → ZMod n,
        (∑ π : Equiv.Perm (Fin n), ∏ i : Fin n, 𝒶 (2 * Real.pi * 𝒨 *
              (((r i * ((π i).val : ZMod n)).val : ℕ) : ℂ) / (n : ℂ))) ^ 2 *
          starRingEnd ℂ (∑ π : Equiv.Perm (Fin n), ∏ i : Fin n, 𝒶 (2 * Real.pi * 𝒨 *
              (((r i * ((π i).val : ZMod n)).val : ℕ) : ℂ) / (n : ℂ)))) =
      (n : ℂ) ^ n * (n.factorial : ℂ) * (LatinSquare.z n : ℂ) := by
  let w : (Fin n → ZMod n) → Equiv.Perm (Fin n) → ℂ := fun r π =>
    ∏ i : Fin n, 𝒶 (2 * Real.pi * 𝒨 *
        (((r i * ((π i).val : ZMod n)).val : ℕ) : ℂ) / (n : ℂ))
  have hterm : ∀ r : Fin n → ZMod n,
      (∑ π : Equiv.Perm (Fin n), w r π) ^ 2 *
          starRingEnd ℂ (∑ π : Equiv.Perm (Fin n), w r π) =
        ∑ t : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          ∏ i : Fin n, 𝒶 (2 * Real.pi * 𝒨 *
              (((r i * (((t.1 i).val : ZMod n) + ((t.2.1 i).val : ZMod n) +
                -((t.2.2 i).val : ZMod n))).val : ℕ) : ℂ) / (n : ℂ)) := by
    intro r
    rw [sq, map_sum]
    have hconj_w : ∀ π : Equiv.Perm (Fin n),
        starRingEnd ℂ (w r π) =
          ∏ i : Fin n, 𝒶 (2 * Real.pi * 𝒨 *
              (((r i * -((π i).val : ZMod n)).val : ℕ) : ℂ) / (n : ℂ)) := by
      intro π
      dsimp [w]
      rw [map_prod]
      refine 𝓛 rfl fun i _ => ?_
      rw [exp_zmod_conj, mul_neg]
    have hexpand :
        (∑ π : Equiv.Perm (Fin n), w r π) * (∑ π : Equiv.Perm (Fin n), w r π) *
            (∑ π : Equiv.Perm (Fin n), starRingEnd ℂ (w r π)) =
          ∑ π₁ : Equiv.Perm (Fin n), ∑ π₂ : Equiv.Perm (Fin n), ∑ π₃ : Equiv.Perm (Fin n),
            w r π₁ * w r π₂ * starRingEnd ℂ (w r π₃) := by
      rw [𝓋, 𝓋]
      refine 𝒤 rfl fun π₁ _ => ?_
      have hinner : w r π₁ * (∑ π₂ : Equiv.Perm (Fin n), w r π₂) =
          ∑ π₂ : Equiv.Perm (Fin n), w r π₁ * w r π₂ := 𝒺 _ _ _
      rw [hinner, 𝓋]
      refine 𝒤 rfl fun π₂ _ => 𝒺 _ _ _
    rw [hexpand, 𝓊]
    simp_rw [𝓊]
    refine 𝒤 rfl fun π₁ _ => 𝒤 rfl fun π₂ _ => 𝒤 rfl fun π₃ _ => ?_
    rw [hconj_w]
    dsimp [w]
    rw [← 𝓬, ← 𝓬]
    refine 𝓛 rfl fun i _ => ?_
    rw [← exp_zmod_add, ← exp_zmod_add]
    have harg :
        r i * ((π₁ i).val : ZMod n) + r i * ((π₂ i).val : ZMod n) +
            r i * -((π₃ i).val : ZMod n) =
          r i * (((π₁ i).val : ZMod n) + ((π₂ i).val : ZMod n) + -((π₃ i).val : ZMod n)) := by
      ring
    rw [harg]
  change (∑ r : Fin n → ZMod n,
    (∑ π : Equiv.Perm (Fin n), w r π) ^ 2 * starRingEnd ℂ (∑ π : Equiv.Perm (Fin n), w r π)) = _
  simp_rw [hterm]
  rw [𝓽]
  simp_rw [sum_prod_exp_zmod]
  have hiff : ∀ t : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      (∀ i : Fin n, ((t.1 i).val : ZMod n) + ((t.2.1 i).val : ZMod n) +
          -((t.2.2 i).val : ZMod n) = 0) ↔
        (∀ i : Fin n, t.1 i + t.2.1 i = t.2.2 i) := fun t =>
    forall_congr' fun i => fin_add_eq_iff_zmod (t.1 i) (t.2.1 i) (t.2.2 i)
  simp_rw [hiff]
  rw [𝕨, 𝕃, add_zero, 𝒱, nsmul_eq_mul,
    card_additive_triples_eq n]
  push_cast
  ring

end Proof

theorem main : H1 → H2 → OMA.R_LatinSquare_growthRateZn_R1.H1 := by
  intro h1 h2
  have hsum := h1.add h2
  rw [add_zero] at hsum
  have hre := 𝖇.continuousAt.tendsto.comp hsum
  rw [𝕙] at hre
  refine hre.congr fun k => ?_
  dsimp only [𝔋]
  set n : ℕ := 2 * k + 1
  have : NeZero n := ⟨by dsimp [n]; omega⟩
  have hsplit := 𝓺 (s := (𝒞                                              : Finset (Fin n → ZMod n)))
      (p := fun r : Fin n → ZMod n =>
        ∃ c : ZMod n,
          ((𝒞 : Finset (Fin n)).filter (fun i => r i ≠ c)).card ≤ Nat.log 2 n)
      (f := fun r : Fin n → ZMod n =>
        (∑ π : Equiv.Perm (Fin n), ∏ i : Fin n, 𝒶 (2 * Real.pi * 𝒨 *
              (((r i * ((π i).val : ZMod n)).val : ℕ) : ℂ) / (n : ℂ))) ^ 2 *
          starRingEnd ℂ (∑ π : Equiv.Perm (Fin n), ∏ i : Fin n, 𝒶 (2 * Real.pi * 𝒨 *
              (((r i * ((π i).val : ZMod n)).val : ℕ) : ℂ) / (n : ℂ))))
  rw [← add_div, hsplit, fourier_third_moment_eq n]
  have hn_pos : 0 < n := by dsimp [n]; omega
  have hn_ne : (n : ℂ) ≠ 0 := 𝓈.mpr hn_pos.ne'
  have hfac_ne : (n.factorial : ℂ) ≠ 0 := 𝓈.mpr (𝓧 n)
  have hpow : (n : ℂ) ^ n = (n : ℂ) * (n : ℂ) ^ (n - 1) := by
    rw [← pow_succ', 𝔃 hn_pos]
  have hval :
      ((n : ℂ) ^ n * (n.factorial : ℂ) * (LatinSquare.z n : ℂ)) /
          ((n : ℂ) * (n.factorial : ℂ) ^ 3) =
        (((LatinSquare.z n : ℝ) /
            ((n.factorial : ℝ) ^ 2 / (n : ℝ) ^ (n - 1)) : ℝ) : ℂ) := by
    rw [hpow]
    push_cast
    field_simp [hn_ne, hfac_ne]
  rw [hval, 𝕙]

end OMA.R_LatinSquare_growthRateZn_R1_H1_R1

end

-- Source: proofs/LatinSquare.growthRateZn.R1.H2.lean
section

-- Step LatinSquare.growthRateZn.R1.H2
-- Credit: @caa1982

open Real Filter
open scoped Topology

theorem OMA.latinGrowthStirling : OMA.R_LatinSquare_growthRateZn_R1.H2 := by
  have hst : Tendsto Stirling.stirlingSeq atTop (𝓝 (𝒰 Real.pi)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi
  have hlogst : Tendsto (fun n : ℕ => 𝒪 (Stirling.stirlingSeq n) / (n : ℝ)) atTop (𝓝 0) :=
    (hst.log (Ě.mpr Ĥ).ne').div_atTop tendsto_natCast_atTop_atTop
  have hlogn : Tendsto (fun n : ℕ => 𝒪 (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    ĩ.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hconst : Tendsto (fun n : ℕ => (𝒪 2 / 2) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hcomb : Tendsto (fun n : ℕ =>
      -1 + 𝒪 (Stirling.stirlingSeq n) / (n : ℝ) +
        (𝒪 2 / 2) / (n : ℝ) + (3 / 2 : ℝ) * (𝒪 (n : ℝ) / (n : ℝ)))
      atTop (𝓝 (-1)) := by
    simpa using (((tendsto_const_nhds (x := (-1 : ℝ))).add hlogst).add hconst).add
      (hlogn.const_mul (3 / 2 : ℝ))
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hst_pos : 0 < Stirling.stirlingSeq n := by
    rw [Stirling.stirlingSeq]
    positivity
  have hfac_eq : (n.factorial : ℝ) =
      Stirling.stirlingSeq n * (𝒰 (2 * (n : ℝ)) * ((n : ℝ) / 𝒩 1) ^ n) := by
    rw [Stirling.stirlingSeq]
    have hden : 𝒰 (2 * (n : ℝ)) * ((n : ℝ) / 𝒩 1) ^ n ≠ 0 := by positivity
    field_simp [hden]
  have hlog_fac : 𝒪 (n.factorial : ℝ) = 𝒪 (Stirling.stirlingSeq n) + (𝒪 2 + 𝒪 (n : ℝ)) / 2 +
        (n : ℝ) * (𝒪 (n : ℝ) - 1) := by
    rw [hfac_eq, 𝓷 hst_pos.ne' (by positivity), 𝓷 (by positivity) (by positivity), 𝔺 (by positivity), 𝓷 (by norm_num) hn_pos.ne', 𝔨, 𝓸 hn_pos.ne' (𝓢 1).ne', 𝕳]
    ring
  rw [hlog_fac]
  field_simp [hn_pos.ne']
  ring

end

-- Source: proofs/LatinSquare.growthRateZn.R1.H1.R1.H1.lean
-- Credit: @minimumnz (major-arc evaluation, commit 00a80a53c6cb)
section

/-!
# Eberhard-Manners-Mrazović Major-Arc Evaluation for Cyclic Latin Square Transversals

Proves `OMA.R_LatinSquare_growthRateZn_R1_H1_R1.H1`: for odd `n = 2k + 1`, the normalized
Fourier third moment summed over major-arc characters (differing from a constant in at most
`Nat.log 2 n` coordinates) converges to `exp(-1/2)`.
-/

open Finset Filter
open scoped BigOperators Topology Classical

namespace LatinSquareMajorArc

/- ### Section 1: Additive characters on `ZMod n` and shift invariance for odd `n` -/

private noncomputable def eZ (n : ℕ) (a : ZMod n) : ℂ := 𝒶 (2 * Real.pi * 𝒨 * ((a.val : ℕ) : ℂ) / (n : ℂ))

private lemma eZ_zero (n : ℕ) : eZ n 0 = 1 := by
  simp [eZ]

private lemma eZ_add {n : ℕ} [NeZero n] (a b : ZMod n) : eZ n (a + b) = eZ n a * eZ n b := by
  dsimp only [eZ]
  rw [← 𝔊]
  set q : ℕ := (a.val + b.val) / n
  have hval : ((a + b).val : ℕ) + n * q = a.val + b.val := by
    rw [𝕲, add_comm, Nat.div_add_mod]
  have hcast : (((a + b).val : ℕ) : ℂ) = ((a.val : ℕ) : ℂ) + ((b.val : ℕ) : ℂ) -
      (n : ℂ) * (q : ℂ) := by
    have h1 : (((a + b).val : ℕ) : ℂ) + (n : ℂ) * (q : ℂ) =
        ((a.val : ℕ) : ℂ) + ((b.val : ℕ) : ℂ) := by exact_mod_cast hval
    linear_combination h1
  have hn : (n : ℂ) ≠ 0 := 𝓈.mpr (NeZero.ne n)
  have hexp : 2 * Real.pi * 𝒨 * (((a + b).val : ℕ) : ℂ) / (n : ℂ) =
      (2 * Real.pi * 𝒨 * ((a.val : ℕ) : ℂ) / (n : ℂ) +
        2 * Real.pi * 𝒨 * ((b.val : ℕ) : ℂ) / (n : ℂ)) +
      ((-(q : ℤ) : ℤ) : ℂ) * (2 * Real.pi * 𝒨) := by
    rw [hcast]
    push_cast
    field_simp [hn]
    ring
  rw [hexp, 𝔊, 𝔟, mul_one]

private lemma eZ_sum {n : ℕ} [NeZero n] {ι : Type*} (s : Finset ι) (f : ι → ZMod n) :
    eZ n (∑ i ∈ s, f i) = ∏ i ∈ s, eZ n (f i) := by
  classical
  induction s using 𝓫 with
  | empty => simp [eZ_zero]
  | insert a s ha ih => rw [𝕣 ha, 𝖜 ha, eZ_add, ih]

private lemma eZ_ne_one {n : ℕ} [NeZero n] {d : ZMod n} (hd : d ≠ 0) : eZ n d ≠ 1 := by
  intro h
  obtain ⟨k, hk⟩ := 𝔹.mp h
  have h2piI : (2 * Real.pi * 𝒨 : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (𝔸.mpr 𝕪)) 𝕚
  have hn : (n : ℂ) ≠ 0 := 𝓈.mpr (NeZero.ne n)
  have hrat : ((d.val : ℕ) : ℂ) / (n : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ h2piI
    calc 2 * Real.pi * 𝒨 * (((d.val : ℕ) : ℂ) / (n : ℂ))
        = 2 * Real.pi * 𝒨 * ((d.val : ℕ) : ℂ) / (n : ℂ) := by ring
      _ = (k : ℂ) * (2 * Real.pi * 𝒨) := hk
      _ = 2 * Real.pi * 𝒨 * (k         : ℂ) := by ring
  have hmul : ((d.val : ℕ) : ℂ) = (k : ℂ) * (n : ℂ) := (div_eq_iff hn).mp hrat
  have hmulZ : (d.val : ℤ) = k * (n : ℤ) := by exact_mod_cast hmul
  have hlt : d.val < n := 𝕷 d
  have hpos : 0 < d.val := 𝒾 fun hz => hd ((𝕧 d).mp hz)
  have : 0 < k := by nlinarith
  have : k < 1 := by nlinarith
  omega

private lemma sum_eZ_mul {n : ℕ} [NeZero n] (d : ZMod n) :
    (∑ x : ZMod n, eZ n (x * d)) = if d = 0 then (n : ℂ) else 0 := by
  by_cases hd : d = 0
  · subst hd; simp [eZ_zero, 𝓠]
  · rw [if_neg hd]
    set S : ℂ := ∑ x : ZMod n, eZ n (x * d)
    have hmul : eZ n d * S = S := by
      dsimp only [S]
      rw [𝒺]
      have hterm (x : ZMod n) : eZ n d * eZ n (x * d) = eZ n ((x + 1) * d) := by
        rw [← eZ_add]; congr 1; ring
      simp_rw [hterm]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) (fun y : ZMod n => eZ n (y * d))
    have hzero : (eZ n d - 1) * S = 0 := by linear_combination hmul
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (eZ_ne_one hd))

private noncomputable def Fchar (n : ℕ) (r : Fin n → ZMod n) : ℂ :=
  ∑ π : Equiv.Perm (Fin n), ∏ i : Fin n, eZ n (r i * ((π i).val : ZMod n))

private lemma sum_fin_zmod_eq_zero_of_odd {n : ℕ} (hodd : Odd n) :
    (∑ i : Fin n, (i.val : ZMod n)) = 0 := by
  obtain ⟨k, rfl⟩ := hodd
  have hsum : ∑ i : Fin (2 * k + 1), i.val = k * (2 * k + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun x => x)]
    have h2 := 𝖏 (2 * k + 1)
    have h3 : (2 * k + 1) * (2 * k + 1 - 1) = (k * (2 * k + 1)) * 2 := by
      rw [𝔤]; ring
    omega
  calc (∑ i : Fin (2 * k + 1), (i.val : ZMod (2 * k + 1)))
      = ((∑ i : Fin (2 * k + 1), i.val : ℕ) : ZMod (2 * k + 1)) := by push_cast; rfl
    _ = ((k * (2 * k + 1) : ℕ) : ZMod (2 * k + 1)) := by rw [hsum]
    _ = 0 := by rw [𝓣, ĕ, mul_zero]

private lemma Fchar_shift {n : ℕ} [NeZero n] (hodd : Odd n) (r : Fin n → ZMod n) (c : ZMod n) :
    Fchar n (fun i => r i + c) = Fchar n r := by
  dsimp only [Fchar]
  refine 𝒤 rfl fun π _ => ?_
  rw [← eZ_sum, ← eZ_sum]
  congr 1
  have h1 : ∑ i : Fin n, (r i + c) * ((π i).val : ZMod n) =
      (∑ i : Fin n, r i * ((π i).val : ZMod n)) + c * (∑ i : Fin n, ((π i).val : ZMod n)) := by
    rw [𝒺, ← 𝓯]
    refine 𝒤 rfl fun i _ => by ring
  rw [h1, Equiv.sum_comp π (fun j : Fin n => (j.val : ZMod n)), sum_fin_zmod_eq_zero_of_odd hodd,
    mul_zero, add_zero]

/- ### Section 2: Reduction to fixed-support normalized coefficients and signed permutation expansion -/

private noncomputable def aNorm (n d : ℕ) (r : Fin d → ZMod n) : ℂ :=
  (∑ σ : Fin d ↪ Fin n, ∏ i : Fin d, eZ n (r i * ((σ i).val : ZMod n))) /
    ((n.descFactorial d : ℕ) : ℂ)

private lemma Fchar_div_factorial_eq_aNorm {n : ℕ} [NeZero n] (r : Fin n → ZMod n)
    (S : Finset (Fin n)) (hsupp : ∀ i : Fin n, i ∉ S → r i = 0)
    (eS : Fin S.card ≃ S) :
    Fchar n r / (n.factorial : ℂ) = aNorm n S.card (fun i => r (eS i).1) := by
  classical
  let d := S.card
  have hd_le : d ≤ n := (𝔜 S).trans_eq (𝒦 n)
  have hfac_eq : (n.factorial : ℂ) = ((n.descFactorial d : ℕ) : ℂ) * ((n - d).factorial : ℂ) := by
    have hnat : ∀ k ≤ n, n.descFactorial k * (n - k).factorial = n.factorial := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [𝔖, mul_comm (n - k), mul_assoc,
          show (n - k) * (n - (k + 1)).factorial = (n - k).factorial by
            cases hnk : n - k with
            | zero => omega
            | succ m =>
              have : n - (k + 1) = m := by omega
              rw [this, 𝓐]]
        exact ih (by omega)
    exact_mod_cast (hnat d hd_le).symm
  have hfac_sub_ne : ((n - d).factorial : ℂ) ≠ 0 := 𝓈.mpr (𝓧 _)
  have hdesc_ne : ((n.descFactorial d : ℕ) : ℂ) ≠ 0 :=
    𝓈.mpr (𝔉.mpr hd_le).ne'
  -- Group permutations `π : Perm (Fin n)` by their restriction `σ : Fin d ↪ Fin n`, `i ↦ π (eS i)`
  let restrict (π : Equiv.Perm (Fin n)) : Fin d ↪ Fin n :=
    ⟨fun i => π (eS i).1, fun i j h => eS.injective (Subtype.ext (π.injective h))⟩
  have hprod_eq (π : Equiv.Perm (Fin n)) :
      (∏ i : Fin n, eZ n (r i * ((π i).val : ZMod n))) =
      ∏ i : Fin d, eZ n (r (eS i).1 * ((restrict π i).val : ZMod n)) := by
    have h1 : (∏ i : Fin n, eZ n (r i * ((π i).val : ZMod n))) =
        ∏ i ∈ S, eZ n (r i * ((π i).val : ZMod n)) := by
      symm
      refine 𝕗 (𝓘 S) fun i _ hi => ?_
      rw [hsupp i hi, zero_mul, eZ_zero]
    rw [h1, ← 𝔘 S]
    exact (Equiv.prod_comp eS (fun x : S => eZ n (r x.1 * ((π x.1).val : ZMod n)))).symm
  have hfiber_card (σ : Fin d ↪ Fin n) :
      ((𝒞 : Finset (Equiv.Perm (Fin n))).filter (fun π => restrict π = σ)).card =
      (n - d).factorial := by
    -- Bijection with `Equiv.Perm {x : Fin n // x ∉ S}` via fixing a single extension `π₀`
    have himg_card : (𝒞.image σ).card = d := by
      rw [𝓃 _ σ.injective, 𝒯, 𝒦]
    have hcompl_card : 𝒢 {x : Fin n // x ∉ S} = 𝒢 {y : Fin n // y ∉ 𝒞.image σ} := by
      rw [𝓒, 𝓒, 𝓅, 𝓅]
      simp [Đ, himg_card, d]
    let eCompl : {x : Fin n // x ∉ S} ≃ {y : Fin n // y ∉ 𝒞.image σ} := 𝕿 hcompl_card
    have hcard_compl : 𝒢 {x : Fin n // x ∉ S} = n - d := by
      rw [𝓒, 𝒦, 𝓅]
      have : (𝒞.filter (· ∈ S)).card = d := by simp [d]
      rw [this]
    -- Build an explicit equivalence between `{π | restrict π = σ}` and `Equiv.Perm {x : Fin n // x ∉ S}`
    let mkPerm (τ : Equiv.Perm {x : Fin n // x ∉ S}) : Equiv.Perm (Fin n) :=
      { toFun := fun x => if hx : x ∈ S then σ (eS.symm ⟨x, hx⟩) else (eCompl (τ ⟨x, hx⟩)).1
        invFun := fun y =>
          if hy : y ∈ 𝒞.image σ then
            (eS (Classical.choose (𝒣.mp hy))).1
          else (τ.symm (eCompl.symm ⟨y, hy⟩)).1
        left_inv := fun x => by
          by_cases hx : x ∈ S
          · have himg : σ (eS.symm ⟨x, hx⟩) ∈ 𝒞.image σ :=
              𝒣.mpr ⟨eS.symm ⟨x, hx⟩, 𝒝 _, rfl⟩
            simp only [hx, ↓reduceDIte, himg]
            have hspec := (Classical.choose_spec (𝒣.mp himg)).2
            have heq : Classical.choose (𝒣.mp himg) = eS.symm ⟨x, hx⟩ :=
              σ.injective hspec
            rw [heq, Equiv.apply_symm_apply]
          · have hnot : (eCompl (τ ⟨x, hx⟩)).1 ∉ 𝒞.image σ := (eCompl (τ ⟨x, hx⟩)).2
            simp only [hx, ↓reduceDIte, hnot]
            have h1 : eCompl.symm ⟨(eCompl (τ ⟨x, hx⟩)).1, hnot⟩ = τ ⟨x, hx⟩ :=
              eCompl.symm_apply_apply _
            rw [h1, Equiv.symm_apply_apply]
        right_inv := fun y => by
          by_cases hy : y ∈ 𝒞.image σ
          · simp only [hy, ↓reduceDIte]
            have hmem : (eS (Classical.choose (𝒣.mp hy))).1 ∈ S :=
              (eS (Classical.choose (𝒣.mp hy))).2
            simp only [hmem, ↓reduceDIte]
            have hsub : (⟨(eS (Classical.choose (𝒣.mp hy))).1, hmem⟩ : S) =
                eS (Classical.choose (𝒣.mp hy)) := rfl
            rw [hsub, Equiv.symm_apply_apply]
            exact (Classical.choose_spec (𝒣.mp hy)).2
          · have hnot : (τ.symm (eCompl.symm ⟨y, hy⟩)).1 ∉ S :=
              (τ.symm (eCompl.symm ⟨y, hy⟩)).2
            simp only [hy, ↓reduceDIte, hnot]
            have h1 : τ ⟨(τ.symm (eCompl.symm ⟨y, hy⟩)).1, hnot⟩ = eCompl.symm ⟨y, hy⟩ :=
              τ.apply_symm_apply _
            rw [h1, Equiv.apply_symm_apply] }
    have hcard_eq :
        ((𝒞 : Finset (Equiv.Perm (Fin n))).filter (fun π => restrict π = σ)).card =
        (𝒞 : Finset (Equiv.Perm {x : Fin n // x ∉ S})).card := by
      refine 𝔓 (fun π hπ => ?_) ?_ ?_ ?_
      · -- Extract the permutation on `Sᶜ` from `π`
        have hres : restrict π = σ := (𝒜.mp hπ).2
        have hmaps (x : {x : Fin n // x ∉ S}) : π x.1 ∉ 𝒞.image σ := by
          intro hm
          obtain ⟨i, _, hi⟩ := 𝒣.mp hm
          have h1 : π (eS i).1 = π x.1 := by
            have := congrArg (fun f : Fin d ↪ Fin n => f i) hres
            exact this.trans hi
          exact x.2 ((π.injective h1) ▸ (eS i).2)
        have hinv_maps (y : {y : Fin n // y ∉ 𝒞.image σ}) : π.symm y.1 ∉ S := by
          intro hm
          have h1 : y.1 = σ (eS.symm ⟨π.symm y.1, hm⟩) := by
            have := congrArg (fun f : Fin d ↪ Fin n => f (eS.symm ⟨π.symm y.1, hm⟩)) hres
            change π (eS (eS.symm ⟨π.symm y.1, hm⟩)).1 = σ (eS.symm ⟨π.symm y.1, hm⟩) at this
            rw [Equiv.apply_symm_apply] at this
            simpa using this
          exact y.2 (𝒣.mpr ⟨_, 𝒝 _, h1.symm⟩)
        exact
          { toFun := fun x => eCompl.symm ⟨π x.1, hmaps x⟩
            invFun := fun x => ⟨π.symm (eCompl x).1, hinv_maps (eCompl x)⟩
            left_inv := fun x => by
              apply Subtype.ext; dsimp only
              rw [Equiv.apply_symm_apply]; exact π.symm_apply_apply x.1
            right_inv := fun x => by
              dsimp only
              have h1 : (⟨π (π.symm (eCompl x).1), hmaps ⟨π.symm (eCompl x).1, hinv_maps (eCompl x)⟩⟩ :
                  {y : Fin n // y ∉ 𝒞.image σ}) = eCompl x := by
                apply Subtype.ext; exact π.apply_symm_apply (eCompl x).1
              rw [h1, Equiv.symm_apply_apply] }
      · intro _ _; exact 𝒝 _
      · intro π₁ hπ₁ π₂ hπ₂ heq
        have hres₁ : restrict π₁ = σ := (𝒜.mp hπ₁).2
        have hres₂ : restrict π₂ = σ := (𝒜.mp hπ₂).2
        apply Equiv.ext; intro x
        by_cases hx : x ∈ S
        · have h1 := congrArg (fun f : Fin d ↪ Fin n => f (eS.symm ⟨x, hx⟩)) (hres₁.trans hres₂.symm)
          change π₁ (eS (eS.symm ⟨x, hx⟩)).1 = π₂ (eS (eS.symm ⟨x, hx⟩)).1 at h1
          rwa [Equiv.apply_symm_apply] at h1
        · have h1 := congrArg (fun τ : Equiv.Perm {x : Fin n // x ∉ S} => (eCompl (τ ⟨x, hx⟩)).1) heq
          simpa using h1
      · intro τ _
        refine ⟨mkPerm τ, ?_, ?_⟩
        · refine 𝒜.mpr ⟨𝒝 _, ?_⟩
          apply 𝔝; intro i
          change (if hx : (eS i).1 ∈ S then σ (eS.symm ⟨(eS i).1, hx⟩) else (eCompl (τ ⟨(eS i).1, hx⟩)).1) = σ i
          rw [dif_pos (eS i).2]
          have hsub : (⟨(eS i).1, (eS i).2⟩ : S) = eS i := rfl
          rw [hsub, Equiv.symm_apply_apply]
        · apply Equiv.ext; intro x
          dsimp only [mkPerm, Equiv.coe_fn_mk]
          simp [x.2]
    rw [hcard_eq, 𝒯, 𝓑, hcard_compl]
  -- Assemble the fiberwise sum
  have hF_eq : Fchar n r = ((n - d).factorial : ℂ) *
      ∑ σ : Fin d ↪ Fin n, ∏ i : Fin d, eZ n (r (eS i).1 * ((σ i).val : ZMod n)) := by
    dsimp only [Fchar]
    simp_rw [hprod_eq]
    rw [← 𝔧 (g := restrict) (t := 𝒞) (fun _ _ => 𝒝 _)]
    rw [𝒺]
    refine 𝒤 rfl fun σ _ => ?_
    rw [𝒤 rfl fun π hπ => by rw [(𝒜.mp hπ).2]]
    rw [𝒱, hfiber_card σ, nsmul_eq_mul]
  rw [hF_eq, hfac_eq, aNorm]
  dsimp only [d] at hfac_sub_ne hdesc_ne ⊢
  field_simp [hfac_sub_ne, hdesc_ne]

/-- Signed permutation identity: `∑_{π ∈ S_d, x ∘ π = x} sgn(π) = 1_{x injective}`. -/
private lemma sum_sign_fixing_eq_ite_injective {d : ℕ} {α : Type*} [DecidableEq α] (x : Fin d → α) :
    (∑ π ∈ (𝒞 : Finset (Equiv.Perm (Fin d))).filter (fun π => ∀ i, x (π i) = x i),
      ((Equiv.Perm.sign π : ℤ) : ℂ)) = if 𝒻 x then 1 else 0 := by
  classical
  by_cases hinj : 𝒻 x
  · rw [if_pos hinj]
    have hfilt : (𝒞 : Finset (Equiv.Perm (Fin d))).filter (fun π => ∀ i, x (π i) = x i) = {1} := by
      ext π
      simp only [𝒜, 𝒝, true_and, 𝒠]
      constructor
      · intro h; apply Equiv.ext; intro i; exact hinj (h i)
      · rintro rfl i; rfl
    rw [hfilt, 𝕇, map_one]; norm_num
  · rw [if_neg hinj]
    have hex : ∃ i j : Fin d, i ≠ j ∧ x i = x j := by
      by_contra h
      push Not at h
      exact hinj fun i j hij => by_contra fun hne => h i j hne hij
    obtain ⟨i, j, hij, hxij⟩ := hex
    let τ : Equiv.Perm (Fin d) := Equiv.swap i j
    have hτ_fix (a : Fin d) : x (τ a) = x a := by
      dsimp only [τ]
      by_cases ha1 : a = i
      · subst ha1; rw [Equiv.swap_apply_left]; exact hxij.symm
      · by_cases ha2 : a = j
        · subst ha2; rw [Equiv.swap_apply_right]; exact hxij
        · rw [Equiv.swap_apply_of_ne_of_ne ha1 ha2]
    have hτ_sign : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hij
    let S := (𝒞 : Finset (Equiv.Perm (Fin d))).filter (fun π => ∀ a, x (π a) = x a)
    have hmul : (∑ π ∈ S, ((Equiv.Perm.sign π : ℤ) : ℂ)) =
        -(∑ π ∈ S, ((Equiv.Perm.sign π : ℤ) : ℂ)) := by
      rw [← 𝖐]
      refine 𝓀 (fun π _ => τ * π) ?_ ?_ ?_ ?_
      · intro π hπ
        refine 𝒜.mpr ⟨𝒝 _, fun a => ?_⟩
        rw [Equiv.Perm.mul_apply, hτ_fix, (𝒜.mp hπ).2 a]
      · intro π₁ _ π₂ _ h; exact mul_left_cancel h
      · intro π hπ
        refine ⟨τ * π, 𝒜.mpr ⟨𝒝 _, fun a => ?_⟩, ?_⟩
        · rw [Equiv.Perm.mul_apply, hτ_fix, (𝒜.mp hπ).2 a]
        · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
      · intro π _
        rw [map_mul, hτ_sign]
        simp
    linear_combination hmul / 2

/-- Orbit finsets of a permutation `π : Perm (Fin d)`. -/
private noncomputable def permOrbits {d : ℕ} (π : Equiv.Perm (Fin d)) : Finset (Finset (Fin d)) :=
  by classical
  exact 𝒞.image fun i           : Fin d => 𝒞.filter fun j : Fin d => π.SameCycle i j

private lemma mem_permOrbits_iff {d : ℕ} (π : Equiv.Perm (Fin d)) (O : Finset (Fin d)) :
    O ∈ permOrbits π ↔ ∃ i : Fin d, O = 𝒞.filter fun j : Fin d => π.SameCycle i j := by
  classical
  simp [permOrbits, eq_comm]

private lemma permOrbits_disjoint {d : ℕ} (π : Equiv.Perm (Fin d)) :
    (permOrbits π : Set (Finset (Fin d))).PairwiseDisjoint id := by
  classical
  intro O₁ hO₁ O₂ hO₂ hne
  obtain ⟨i₁, rfl⟩ := (mem_permOrbits_iff π O₁).mp hO₁
  obtain ⟨i₂, rfl⟩ := (mem_permOrbits_iff π O₂).mp hO₂
  rw [𝒸, 𝒧]
  intro j hj₁ hj₂
  have h1 : π.SameCycle i₁ j := (𝒜.mp hj₁).2
  have h2 : π.SameCycle i₂ j := (𝒜.mp hj₂).2
  have h12 : π.SameCycle i₁ i₂ := h1.trans h2.symm
  apply hne
  ext k
  simp only [𝒜, 𝒝, true_and]
  exact ⟨fun hk => h12.symm.trans hk, fun hk => h12.trans hk⟩

private lemma permOrbits_biUnion {d : ℕ} (π : Equiv.Perm (Fin d)) :
    (permOrbits π).biUnion id = 𝒞 := by
  classical
  ext i
  simp only [𝒵, id_eq, 𝒝, iff_true]
  exact ⟨𝒞.filter fun j => π.SameCycle i j,
    (mem_permOrbits_iff π _).mpr ⟨i, rfl⟩,
    𝒜.mpr ⟨𝒝 i, Equiv.Perm.SameCycle.refl π i⟩⟩

private lemma permOrbits_nonempty {d : ℕ} (π : Equiv.Perm (Fin d)) {O : Finset (Fin d)}
    (hO : O ∈ permOrbits π) : O.Nonempty := by
  classical
  obtain ⟨i, rfl⟩ := (mem_permOrbits_iff π O).mp hO
  exact ⟨i, 𝒜.mpr ⟨𝒝 i, Equiv.Perm.SameCycle.refl π i⟩⟩

/-- Predicate: `r` sums to `0` on every cycle (orbit) of `π`. -/
private def PermOrth {n d : ℕ} (π : Equiv.Perm (Fin d)) (r : Fin d → ZMod n) : Prop :=
  ∀ O ∈ permOrbits π, ∑ i ∈ O, r i = 0

/-- Key signed permutation expansion (EMM §3):
`aNorm n d r = (1 / (n)_d) * ∑_{π ∈ S_d, P_π ⊥ r} sgn(π) * n^{|orbits π|}`. -/
private lemma aNorm_eq_perm_sum {n d : ℕ} [NeZero n] (r : Fin d → ZMod n) :
    aNorm n d r =
      (∑ π ∈ (𝒞 : Finset (Equiv.Perm (Fin d))).filter (fun π => PermOrth π r),
        ((Equiv.Perm.sign π : ℤ) : ℂ) * (n : ℂ) ^ (permOrbits π).card) /
      ((n.descFactorial d : ℕ) : ℂ) := by
  classical
  dsimp only [aNorm]
  congr 1
  -- Step 1: Rewrite sum over embeddings `Fin d ↪ Fin n` as sum over all `x : Fin d → ZMod n` with injectivity indicator
  let eFin : Fin n ≃ ZMod n := 𝒴 n
  have heFin_val (a : Fin n) : ((a.val : ZMod n)) = eFin a := by
    cases n with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ m =>
      have : (eFin a).val = a.val := rfl
      apply Ē (m + 1)
      rw [𝓆 a.isLt, this]
  have h1 : (∑ σ : Fin d ↪ Fin n, ∏ i : Fin d, eZ n (r i * ((σ i).val : ZMod n))) =
      ∑ x : Fin d → ZMod n,
        (if 𝒻 x then (1 : ℂ) else 0) * ∏ i : Fin d, eZ n (r i * x i) := by
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [← 𝓉]
    refine 𝓀 (fun σ _ => fun i => eFin (σ i)) ?_ ?_ ?_ ?_
    · intro σ _
      exact 𝒜.mpr ⟨𝒝 _, eFin.injective.comp σ.injective⟩
    · intro σ₁ _ σ₂ _ h
      apply 𝔝; intro i
      exact eFin.injective (congrFun h i)
    · intro x hx
      have hxin : 𝒻 x := (𝒜.mp hx).2
      refine ⟨⟨fun i => eFin.symm (x i), eFin.symm.injective.comp hxin⟩, 𝒝 _, ?_⟩
      ext i; simp
    · intro σ _
      refine 𝓛 rfl fun i _ => by rw [heFin_val]
  rw [h1]
  -- Step 2: Expand `if Function.Injective x then 1 else 0` via `sum_sign_fixing_eq_ite_injective` and swap sums
  simp_rw [← sum_sign_fixing_eq_ite_injective]
  simp_rw [𝓋]
  have hswap :
      (∑ x : Fin d → ZMod n,
        ∑ π ∈ (𝒞 : Finset (Equiv.Perm (Fin d))).filter (fun π => ∀ i, x (π i) = x i),
          ((Equiv.Perm.sign π : ℤ) : ℂ) * ∏ i : Fin d, eZ n (r i * x i)) =
      ∑ π : Equiv.Perm (Fin d), ((Equiv.Perm.sign π : ℤ) : ℂ) *
        ∑ x ∈ (𝒞 : Finset (Fin d → ZMod n)).filter (fun x => ∀ i, x (π i) = x i),
          ∏ i : Fin d, eZ n (r i * x i) := by
    simp_rw [𝓉, 𝒺]
    rw [𝓽]
    refine 𝒤 rfl fun π _ => 𝒤 rfl fun x _ => by
      split_ifs <;> simp
  rw [hswap]
  -- Step 3: Evaluate the inner sum over `x` constant on orbits of `π`
  have hinner (π : Equiv.Perm (Fin d)) :
      (∑ x ∈ (𝒞 : Finset (Fin d → ZMod n)).filter (fun x => ∀ i, x (π i) = x i),
        ∏ i : Fin d, eZ n (r i * x i)) =
      if PermOrth π r then (n : ℂ) ^ (permOrbits π).card else 0 := by
    let orbOf (i : Fin d) : permOrbits π :=
      ⟨𝒞.filter fun j => π.SameCycle i j, (mem_permOrbits_iff π _).mpr ⟨i, rfl⟩⟩
    have horb_mem (i : Fin d) : i ∈ (orbOf i).1 :=
      𝒜.mpr ⟨𝒝 i, Equiv.Perm.SameCycle.refl π i⟩
    have horb_eq {i j : Fin d} (h : π.SameCycle i j) : orbOf i = orbOf j := by
      apply Subtype.ext; ext k
      simp only [orbOf, 𝒜, 𝒝, true_and]
      exact ⟨fun hk => h.symm.trans hk, fun hk => h.trans hk⟩
    have hbij :
        (∑ x ∈ (𝒞 : Finset (Fin d → ZMod n)).filter (fun x => ∀ i, x (π i) = x i),
          ∏ i : Fin d, eZ n (r i * x i)) =
        ∑ y : permOrbits π → ZMod n, ∏ O : permOrbits π, eZ n (y O * ∑ i ∈ O.1, r i) := by
      refine 𝓀 (fun x _ => fun O => x (permOrbits_nonempty π O.2).choose) ?_ ?_ ?_ ?_
      · intro _ _; exact 𝒝 _
      · intro x₁ hx₁ x₂ hx₂ heq
        have hfix₁ := (𝒜.mp hx₁).2
        have hfix₂ := (𝒜.mp hx₂).2
        have hconst (x : Fin d → ZMod n) (hfix : ∀ i, x (π i) = x i) {i j : Fin d}
            (hsc : π.SameCycle i j) : x j = x i := by
          obtain ⟨m, rfl⟩ := hsc
          induction m using 𝓻 with
          | zero => simp
          | succ k ih =>
            rw [show (k : ℤ) + 1 = 1 + (k : ℤ) by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply, hfix, ih]
          | pred k ih =>
            have hinv : ∀ a, x (π⁻¹ a) = x a := fun a => by simpa using (hfix (π⁻¹ a)).symm
            rw [show -(k : ℤ) - 1 = (-1 : ℤ) + -(k : ℤ) by ring, zpow_add, zpow_neg_one,
              Equiv.Perm.mul_apply, hinv, ih]
        ext i
        have hi_mem : (permOrbits_nonempty π (orbOf i).2).choose ∈ (orbOf i).1 :=
          (permOrbits_nonempty π (orbOf i).2).choose_spec
        have hsc : π.SameCycle i (permOrbits_nonempty π (orbOf i).2).choose :=
          (𝒜.mp hi_mem).2
        have h1 := hconst x₁ hfix₁ hsc
        have h2 := hconst x₂ hfix₂ hsc
        have h3 := congrFun heq (orbOf i)
        rw [← h1, ← h2, h3]
      · intro y _
        refine ⟨fun i => y (orbOf i), 𝒜.mpr ⟨𝒝 _, fun i => ?_⟩, ?_⟩
        · exact congrArg y (horb_eq (i := i) (j := π i) ⟨1, by simp⟩).symm
        · ext O
          have hmem := (permOrbits_nonempty π O.2).choose_spec
          have hOeq : orbOf (permOrbits_nonempty π O.2).choose = O := by
            obtain ⟨i₀, hi₀⟩ := (mem_permOrbits_iff π O.1).mp O.2
            have hmem' : (permOrbits_nonempty π O.2).choose ∈ 𝒞.filter fun j => π.SameCycle i₀ j :=
              hi₀ ▸ hmem
            have hsc : π.SameCycle i₀ (permOrbits_nonempty π O.2).choose := (𝒜.mp hmem').2
            apply Subtype.ext
            refine (ć fun k => ?_).trans hi₀.symm
            simp only [orbOf, 𝒜, 𝒝, true_and]
            exact ⟨fun hk => hsc.trans hk, fun hk => hsc.symm.trans hk⟩
          change y (orbOf (permOrbits_nonempty π O.2).choose) = y O
          rw [hOeq]
      · intro x hx
        have hfix := (𝒜.mp hx).2
        have hconst {i j : Fin d} (hsc : π.SameCycle i j) : x j = x i := by
          obtain ⟨m, rfl⟩ := hsc
          induction m using 𝓻 with
          | zero => simp
          | succ k ih =>
            rw [show (k : ℤ) + 1 = 1 + (k : ℤ) by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply, hfix, ih]
          | pred k ih =>
            have hinv : ∀ a, x (π⁻¹ a) = x a := fun a => by simpa using (hfix (π⁻¹ a)).symm
            rw [show -(k : ℤ) - 1 = (-1 : ℤ) + -(k : ℤ) by ring, zpow_add, zpow_neg_one,
              Equiv.Perm.mul_apply, hinv, ih]
        have hprod_split : (∏ i : Fin d, eZ n (r i * x i)) =
            ∏ O ∈ permOrbits π, ∏ i ∈ O, eZ n (r i * x i) := by
          conv_lhs => rw [← permOrbits_biUnion π]
          rw [Ā (permOrbits_disjoint π)]
          rfl
        rw [hprod_split, ← 𝔘 (permOrbits π)]
        refine 𝓛 rfl fun O _ => ?_
        rw [← eZ_sum, 𝒺]
        congr 1
        refine 𝒤 rfl fun i hi => ?_
        obtain ⟨i₀, hi₀⟩ := (mem_permOrbits_iff π O.1).mp O.2
        have hch := (permOrbits_nonempty π O.2).choose_spec
        have hi' : i ∈ 𝒞.filter fun j => π.SameCycle i₀ j := hi₀ ▸ hi
        have hch' : (permOrbits_nonempty π O.2).choose ∈ 𝒞.filter fun j => π.SameCycle i₀ j := hi₀ ▸ hch
        have hsc1 : π.SameCycle i₀ i := (𝒜.mp hi').2
        have hsc2 : π.SameCycle i₀ (permOrbits_nonempty π O.2).choose := (𝒜.mp hch').2
        rw [hconst (hsc2.symm.trans hsc1), mul_comm]
    have hps := 𝓪 (fun (O : permOrbits π) (y : ZMod n) => eZ n (y * ∑ i ∈ O.1, r i))
    rw [hbij, ← hps]
    simp_rw [sum_eZ_mul]
    by_cases horth : PermOrth π r
    · rw [if_pos horth]
      have h1 : ∀ O : permOrbits π, (if ∑ i ∈ O.1, r i = 0 then (n : ℂ) else 0) = (n : ℂ) :=
        fun O => if_pos (horth O.1 O.2)
      simp_rw [h1, 𝖟, 𝒯, 𝓎]
    · rw [if_neg horth]
      dsimp only [PermOrth] at horth
      push Not at horth
      obtain ⟨O, hO, hne⟩ := horth
      exact 𝓹 (𝒝 ⟨O, hO⟩) (if_neg hne)
  simp_rw [hinner]
  rw [𝓉]
  refine 𝒤 rfl fun π _ => by split_ifs <;> simp

private lemma permOrbits_card_le_of_no_fixed {d : ℕ} {π : Equiv.Perm (Fin d)}
    (hder : ∀ i : Fin d, π i ≠ i) : 2 * (permOrbits π).card ≤ d := by
  classical
  have hge2 (O : Finset (Fin d)) (hO : O ∈ permOrbits π) : 2 ≤ O.card := by
    obtain ⟨i, rfl⟩ := (mem_permOrbits_iff π O).mp hO
    have h1 : i ∈ 𝒞.filter fun j => π.SameCycle i j :=
      𝒜.mpr ⟨𝒝 i, Equiv.Perm.SameCycle.refl π i⟩
    have h2 : π i ∈ 𝒞.filter fun j => π.SameCycle i j :=
      𝒜.mpr ⟨𝒝 (π i), ⟨1, by simp⟩⟩
    have hsub : ({i, π i} : Finset (Fin d)) ⊆ 𝒞.filter fun j => π.SameCycle i j := by
      intro x hx; simp only [𝒥, 𝒠] at hx
      rcases hx with rfl | rfl <;> assumption
    calc 2 = ({i, π i} : Finset (Fin d)).card := (𝓂 (hder i).symm).symm
      _ ≤ _ := 𝓡 hsub
  have hsum : ∑ O ∈ permOrbits π, O.card = d := by
    have := 𝒿 (permOrbits_disjoint π)
    rw [permOrbits_biUnion π, 𝒯, 𝒦] at this
    exact this.symm
  calc 2 * (permOrbits π).card = ∑ _O ∈ permOrbits π, 2 := by simp [mul_comm]
    _ ≤ ∑ O ∈ permOrbits π, O.card := 𝓄 hge2
    _ = d := hsum

private lemma derangement_of_permOrth_nonzero {n d : ℕ} {π : Equiv.Perm (Fin d)}
    {r : Fin d → ZMod n} (hr : ∀ i, r i ≠ 0) (horth : PermOrth π r) :
    ∀ i : Fin d, π i ≠ i := by
  classical
  intro i hfix
  let O := 𝒞.filter fun j : Fin d => π.SameCycle i j
  have hO_eq : O = {i} := by
    ext j
    simp only [O, 𝒜, 𝒝, true_and, 𝒠]
    constructor
    · rintro ⟨m, rfl⟩
      induction m using 𝓻 with
      | zero => simp
      | succ k ih => rw [zpow_add_one, Equiv.Perm.mul_apply, hfix]; exact ih
      | pred k ih =>
        have hinv : π⁻¹ i = i := by simpa using congrArg (fun x => π⁻¹ x) hfix.symm
        rw [show -(k : ℤ) - 1 = (-1 : ℤ) + -(k : ℤ) by ring, zpow_add, zpow_neg_one,
          Equiv.Perm.mul_apply, ih, hinv]
    · rintro rfl; exact Equiv.Perm.SameCycle.refl π j
  have hsum0 := horth O ((mem_permOrbits_iff π O).mpr ⟨i, rfl⟩)
  rw [hO_eq, 𝕇] at hsum0
  exact hr i hsum0

/- ### Section 3: Bipartite block-equation counting over `ZMod n` and triple-join deficit -/

/-- Bipartite adjacency step generated by edge set `t`. -/
private def bipStep {U V E : Type*} (u : E → U) (v : E → V) (t : Finset E) (x y : U ⊕ V) : Prop :=
  ∃ e ∈ t, (x = Sum.inl (u e) ∧ y = Sum.inr (v e)) ∨ (x = Sum.inr (v e) ∧ y = Sum.inl (u e))

/-- Number of connected components of the bipartite multigraph `(U ⊕ V, s)` with endpoints `u, v`. -/
private noncomputable def bipComp {U V E : Type*} [Fintype U] [Fintype V]
    (s : Finset E) (u : E → U) (v : E → V) : ℕ := by
  classical
  let hset : Setoid (U ⊕ V) := ⟨Relation.EqvGen (bipStep u v s), Relation.EqvGen.is_equivalence _⟩
  exact 𝒢 (Quotient hset)

private lemma bipComp_empty {U V E : Type*} [Fintype U] [Fintype V] (u : E → U) (v : E → V) :
    bipComp (∅ : Finset E) u v = 𝒢 U + 𝒢 V := by
  classical
  dsimp only [bipComp]
  have hreq : ∀ x y : U ⊕ V, Relation.EqvGen (bipStep u v (∅ : Finset E)) x y ↔ x = y := by
    intro x y
    constructor
    · intro h
      induction h with
      | rel _ _ hab => obtain ⟨_, h, _⟩ := hab; exact absurd h (𝕏 _)
      | refl _ => rfl
      | symm _ _ _ ih' => exact ih'.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    · rintro rfl; exact Relation.EqvGen.refl _
  let S : Setoid (U ⊕ V) := ⟨Relation.EqvGen (bipStep u v (∅ : Finset E)), Relation.EqvGen.is_equivalence _⟩
  have heq : 𝒢 (Quotient S) = 𝒢 (U ⊕ V) :=
    (𝓗 (Equiv.ofBijective (Quotient.mk S) ⟨fun a b h => (hreq a b).mp (Quotient.exact h), Quotient.exists_rep⟩)).symm
  rw [heq, 𝕠]

private lemma eqvGen_insert_iff {U V E : Type*} [DecidableEq E]
    (u : E → U) (v : E → V) (t : Finset E) (e : E) (x y : U ⊕ V) :
    Relation.EqvGen (bipStep u v (insert e t)) x y ↔
      Relation.EqvGen (bipStep u v t) x y ∨
      ((Relation.EqvGen (bipStep u v t) x (Sum.inl (u e)) ∨ Relation.EqvGen (bipStep u v t) x (Sum.inr (v e))) ∧
       (Relation.EqvGen (bipStep u v t) y (Sum.inl (u e)) ∨ Relation.EqvGen (bipStep u v t) y (Sum.inr (v e)))) := by
  let R := Relation.EqvGen (bipStep u v t)
  let R' := Relation.EqvGen (bipStep u v (insert e t))
  constructor
  · intro h
    induction h with
    | rel a b hab =>
      obtain ⟨e', he', hc⟩ := hab
      rcases 𝒥.mp he' with rfl | he't
      · right
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Or.inl (Relation.EqvGen.refl _), Or.inr (Relation.EqvGen.refl _)⟩
        · exact ⟨Or.inr (Relation.EqvGen.refl _), Or.inl (Relation.EqvGen.refl _)⟩
      · left; exact Relation.EqvGen.rel _ _ ⟨e', he't, hc⟩
    | refl a => left; exact Relation.EqvGen.refl a
    | symm a b _ ih =>
      rcases ih with h | ⟨h1, h2⟩
      · left; exact Relation.EqvGen.symm _ _ h
      · right; exact ⟨h2, h1⟩
    | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with h1 | ⟨h1a, h1b⟩
      · rcases ih2 with h2 | ⟨h2a, h2b⟩
        · left; exact Relation.EqvGen.trans _ _ _ h1 h2
        · right
          refine ⟨?_, h2b⟩
          rcases h2a with h | h
          · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 h)
          · exact Or.inr (Relation.EqvGen.trans _ _ _ h1 h)
      · rcases ih2 with h2 | ⟨_, h2b⟩
        · right
          refine ⟨h1a, ?_⟩
          rcases h1b with h | h
          · exact Or.inl (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2) h)
          · exact Or.inr (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2) h)
        · right; exact ⟨h1a, h2b⟩
  · intro h
    have hmono : ∀ a b, R a b → R' a b := fun a b hab => by
      induction hab with
      | rel x y hxy =>
        obtain ⟨e', he', hc⟩ := hxy
        exact Relation.EqvGen.rel _ _ ⟨e', 𝓌 he', hc⟩
      | refl x => exact Relation.EqvGen.refl x
      | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    have hedge : R' (Sum.inl (u e)) (Sum.inr (v e)) :=
      Relation.EqvGen.rel _ _ ⟨e, 𝒳 e t, Or.inl ⟨rfl, rfl⟩⟩
    rcases h with h | ⟨hx, hy⟩
    · exact hmono x y h
    · rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact Relation.EqvGen.trans _ _ _ (hmono _ _ hx) (Relation.EqvGen.symm _ _ (hmono _ _ hy))
      · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ (hmono _ _ hx) hedge) (Relation.EqvGen.symm _ _ (hmono _ _ hy))
      · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ (hmono _ _ hx) (Relation.EqvGen.symm _ _ hedge)) (Relation.EqvGen.symm _ _ (hmono _ _ hy))
      · exact Relation.EqvGen.trans _ _ _ (hmono _ _ hx) (Relation.EqvGen.symm _ _ (hmono _ _ hy))

private lemma bipComp_insert {U V E : Type*} [Fintype U] [Fintype V] [DecidableEq E]
    (u : E → U) (v : E → V) (t : Finset E) (e : E) :
    bipComp (insert e t) u v =
      if Relation.EqvGen (bipStep u v t) (Sum.inl (u e)) (Sum.inr (v e)) then
        bipComp t u v
      else bipComp t u v - 1 := by
  classical
  let S₁ : Setoid (U ⊕ V) := ⟨Relation.EqvGen (bipStep u v t), Relation.EqvGen.is_equivalence _⟩
  let S₂ : Setoid (U ⊕ V) := ⟨Relation.EqvGen (bipStep u v (insert e t)), Relation.EqvGen.is_equivalence _⟩
  let q : Quotient S₁ → Quotient S₂ := Quotient.lift (Quotient.mk S₂) fun a b h =>
    Quotient.sound ((eqvGen_insert_iff u v t e a b).mpr (Or.inl h))
  have hq_surj : 𝕁 q := fun y => by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep y
    exact ⟨Quotient.mk S₁ a, rfl⟩
  let c₁ : Quotient S₁ := Quotient.mk S₁ (Sum.inl (u e))
  let c₂ : Quotient S₁ := Quotient.mk S₁ (Sum.inr (v e))
  have hq_eq_iff (x y : Quotient S₁) : q x = q y ↔ x = y ∨ ((x = c₁ ∨ x = c₂) ∧ (y = c₁ ∨ y = c₂)) := by
    induction x using Quotient.ind with | _ a =>
    induction y using Quotient.ind with | _ b =>
    constructor
    · intro h
      have hrel := (eqvGen_insert_iff u v t e a b).mp (Quotient.exact h)
      rcases hrel with h1 | ⟨ha, hb⟩
      · left; exact Quotient.sound h1
      · right
        exact ⟨ha.elim (fun h => Or.inl (Quotient.sound h)) (fun h => Or.inr (Quotient.sound h)),
               hb.elim (fun h => Or.inl (Quotient.sound h)) (fun h => Or.inr (Quotient.sound h))⟩
    · intro h
      rcases h with h | ⟨ha, hb⟩
      · rw [h]
      · apply Quotient.sound
        change Relation.EqvGen (bipStep u v (insert e t)) a b
        rw [eqvGen_insert_iff]
        right
        exact ⟨ha.elim (fun h => Or.inl (Quotient.exact h)) (fun h => Or.inr (Quotient.exact h)),
               hb.elim (fun h => Or.inl (Quotient.exact h)) (fun h => Or.inr (Quotient.exact h))⟩
  dsimp only [bipComp]
  split_ifs with hconn
  · have hc_eq : c₁ = c₂ := Quotient.sound hconn
    have hq_inj : 𝒻 q := by
      intro x y hxy
      rcases (hq_eq_iff x y).mp hxy with h | ⟨ha, hb⟩
      · exact h
      · rw [hc_eq] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rfl
    exact (𝓗 (Equiv.ofBijective q ⟨hq_inj, hq_surj⟩)).symm
  · have hc_ne : c₁ ≠ c₂ := fun h => hconn (Quotient.exact h)
    have hcard_pos : 1 ≤ 𝒢 (Quotient S₁) := by
      have : Nonempty (Quotient S₁) := ⟨c₁⟩
      exact 𝔥
    have hbij : 𝒢 {x : Quotient S₁ // x ≠ c₂} = 𝒢 (Quotient S₂) := by
      refine 𝓗 (Equiv.ofBijective (fun x : {x : Quotient S₁ // x ≠ c₂} => q x.1) ⟨?_, ?_⟩)
      · intro x y hxy
        apply Subtype.ext
        rcases (hq_eq_iff x.1 y.1).mp hxy with h | ⟨ha, hb⟩
        · exact h
        · have hx1 : x.1 = c₁ := ha.resolve_right x.2
          have hy1 : y.1 = c₁ := hb.resolve_right y.2
          exact hx1.trans hy1.symm
      · intro y
        obtain ⟨x, rfl⟩ := hq_surj y
        by_cases hx : x = c₂
        · subst hx
          refine ⟨⟨c₁, hc_ne⟩, ?_⟩
          exact (hq_eq_iff c₁ c₂).mpr (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)
        · exact ⟨⟨x, hx⟩, rfl⟩
    rw [← hbij, 𝓒, 𝔐]

private lemma card_le_add_bipComp {U V E : Type*} [Fintype U] [Fintype V] [DecidableEq E]
    (u : E → U) (v : E → V) (t : Finset E) :
    𝒢 U + 𝒢 V ≤ t.card + bipComp t u v := by
  induction t using 𝓫 with
  | empty => rw [𝔢, zero_add, bipComp_empty]
  | @insert e t het iht =>
    rw [𝓰 het, bipComp_insert]
    split_ifs <;> omega

/-- Key bipartite counting lemma over arbitrary `ZMod n` (composite `n` allowed!):
the number of edge-labelings `r : s → ZMod n` with zero sum at every vertex of `U` and `V`
is at most `n ^ (s.card + bipComp s u v - card U - card V)`. -/
private lemma card_bipartite_zero_sum_le {n : ℕ} [NeZero n] {U V E : Type*}
    [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [DecidableEq E]
    (s : Finset E) (u : E → U) (v : E → V) :
    ((𝒞 : Finset (s → ZMod n)).filter fun r =>
      (∀ a : U, ∑ e : s, (if u e.1 = a then r e else 0) = 0) ∧
      (∀ b : V, ∑ e : s, (if v e.1 = b then r e else 0) = 0)).card ≤
    n ^ (s.card + bipComp s u v - 𝒢 U - 𝒢 V) := by
  classical
  induction hcard : s.card generalizing s with
  | zero =>
    have hs : s = ∅ := 𝕒.mp hcard
    subst hs
    refine (𝕄 _ _).trans ?_
    simp [Nat.one_le_pow _ _ (NeZero.pos n)]
  | succ m ih =>
    let Sol (t : Finset E) := (𝒞 : Finset (t → ZMod n)).filter fun r =>
      (∀ a : U, ∑ e : t, (if u e.1 = a then r e else 0) = 0) ∧
      (∀ b : V, ∑ e : t, (if v e.1 = b then r e else 0) = 0)
    -- Case 1: There exists an edge `e₀ ∈ s` whose endpoints remain connected in `s.erase e₀`
    by_cases hcyc : ∃ e₀ ∈ s, Relation.EqvGen (bipStep u v (s.erase e₀)) (Sum.inl (u e₀)) (Sum.inr (v e₀))
    · obtain ⟨e₀, he₀, hconn⟩ := hcyc
      let s' := s.erase e₀
      have hs'_card : s'.card = m := by rw [𝓼 he₀, hcard]; omega
      have hcomp_eq : bipComp s u v = bipComp s' u v := by
        have hins : insert e₀ s' = s := 𝕐 he₀
        rw [← hins, bipComp_insert, if_pos hconn]
      have hcomp_ge : 𝒢 U + 𝒢 V ≤ m + bipComp s' u v := by
        simpa [hs'_card] using card_le_add_bipComp u v s'
      have hfiber_le (val : ZMod n) :
          ((Sol s).filter fun r => r ⟨e₀, he₀⟩ = val).card ≤ (Sol s').card := by
        by_cases hne : ((Sol s).filter fun r => r ⟨e₀, he₀⟩ = val).Nonempty
        · obtain ⟨r₀, hr₀⟩ := hne
          have hr₀_sol := (𝒜.mp hr₀).1
          have hr₀_val := (𝒜.mp hr₀).2
          refine 𝓜
            (fun r => fun e : s' => r ⟨e.1, 𝒭 e.2⟩ - r₀ ⟨e.1, 𝒭 e.2⟩) ?_ ?_
          · intro r hr
            simp only [𝓚] at hr
            have hr_sol := (𝒜.mp hr).1
            have hr_val := (𝒜.mp hr).2
            refine 𝒜.mpr ⟨𝒝 _, ?_, ?_⟩
            · intro a
              have h1 := (𝒜.mp hr_sol).2.1 a
              have h2 := (𝒜.mp hr₀_sol).2.1 a
              have hdiff : ∑ e : s, (if u e.1 = a then r e - r₀ e else 0) = 0 := by
                have : (∑ e : s, (if u e.1 = a then r e - r₀ e else 0)) =
                    (∑ e : s, (if u e.1 = a then r e else 0)) - (∑ e : s, (if u e.1 = a then r₀ e else 0)) := by
                  rw [← 𝔑]; refine 𝒤 rfl fun e _ => by split_ifs <;> ring
                rw [this, h1, h2, sub_self]
              have hzero0 : (if u e₀ = a then r ⟨e₀, he₀⟩ - r₀ ⟨e₀, he₀⟩ else 0) = 0 := by
                rw [hr_val, hr₀_val, sub_self, ite_self]
              have hdiff' : ∑ e ∈ 𝒞.erase (⟨e₀, he₀⟩ : s), (if u e.1 = a then r e - r₀ e else 0) = 0 := by
                rw [← 𝓨 _ _ (𝒝 (⟨e₀, he₀⟩ : s)), hzero0, zero_add] at hdiff
                exact hdiff
              trans (∑ e ∈ 𝒞.erase (⟨e₀, he₀⟩ : s), if u e.1 = a then r e - r₀ e else 0)
              · refine 𝓀 (fun (e : s') _ => (⟨e.1, 𝒭 e.2⟩ : s)) ?_ ?_ ?_ ?_
                · intro e _
                  exact 𝒲.mpr ⟨fun h => (𝒲.mp e.2).1 (congrArg Subtype.val h), 𝒝 _⟩
                · intro a₁ _ a₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
                · intro e he
                  exact ⟨⟨e.1, 𝒲.mpr ⟨fun h => (𝒲.mp he).1 (Subtype.ext h), e.2⟩⟩, 𝒝 _, rfl⟩
                · intro _ _; rfl
              · exact hdiff'
            · intro b
              have h1 := (𝒜.mp hr_sol).2.2 b
              have h2 := (𝒜.mp hr₀_sol).2.2 b
              have hdiff : ∑ e : s, (if v e.1 = b then r e - r₀ e else 0) = 0 := by
                have : (∑ e : s, (if v e.1 = b then r e - r₀ e else 0)) =
                    (∑ e : s, (if v e.1 = b then r e else 0)) - (∑ e : s, (if v e.1 = b then r₀ e else 0)) := by
                  rw [← 𝔑]; refine 𝒤 rfl fun e _ => by split_ifs <;> ring
                rw [this, h1, h2, sub_self]
              have hzero0 : (if v e₀ = b then r ⟨e₀, he₀⟩ - r₀ ⟨e₀, he₀⟩ else 0) = 0 := by
                rw [hr_val, hr₀_val, sub_self, ite_self]
              have hdiff' : ∑ e ∈ 𝒞.erase (⟨e₀, he₀⟩ : s), (if v e.1 = b then r e - r₀ e else 0) = 0 := by
                rw [← 𝓨 _ _ (𝒝 (⟨e₀, he₀⟩ : s)), hzero0, zero_add] at hdiff
                exact hdiff
              trans (∑ e ∈ 𝒞.erase (⟨e₀, he₀⟩ : s), if v e.1 = b then r e - r₀ e else 0)
              · refine 𝓀 (fun (e : s') _ => (⟨e.1, 𝒭 e.2⟩ : s)) ?_ ?_ ?_ ?_
                · intro e _
                  exact 𝒲.mpr ⟨fun h => (𝒲.mp e.2).1 (congrArg Subtype.val h), 𝒝 _⟩
                · intro a₁ _ a₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
                · intro e he
                  exact ⟨⟨e.1, 𝒲.mpr ⟨fun h => (𝒲.mp he).1 (Subtype.ext h), e.2⟩⟩, 𝒝 _, rfl⟩
                · intro _ _; rfl
              · exact hdiff'
          · intro r₁ hr₁ r₂ hr₂ heq
            simp only [𝓚] at hr₁ hr₂
            ext ⟨e, he⟩
            by_cases hee : e = e₀
            · subst hee
              exact (𝒜.mp hr₁).2.trans (𝒜.mp hr₂).2.symm
            · exact sub_left_inj.mp (congrFun heq ⟨e, 𝒲.mpr ⟨hee, he⟩⟩)
        · rw [𝔣.mp hne, 𝔢]; exact 𝕹 _
      have htot : (Sol s).card ≤ n * (Sol s').card := by
        have hpart : (Sol s).card = ∑ val : ZMod n, ((Sol s).filter fun r => r ⟨e₀, he₀⟩ = val).card := by
          rw [← 𝒿]
          · congr 1; ext r; simp
          · intro a _ b _ hab; dsimp only [𝒸]; rw [𝒧]
            intro r h1 h2; exact hab ((𝒜.mp h1).2.symm.trans (𝒜.mp h2).2)
        rw [hpart]
        calc ∑ val : ZMod n, ((Sol s).filter fun r => r ⟨e₀, he₀⟩ = val).card
            ≤ ∑ _val : ZMod n, (Sol s').card := 𝓄 fun val _ => hfiber_le val
          _ = n * (Sol s').card := by simp [𝓠]
      have hih := ih s' hs'_card
      have hexp : m + 1 + bipComp s u v - 𝒢 U - 𝒢 V =
          (m + bipComp s' u v - 𝒢 U - 𝒢 V) + 1 := by
        rw [hcomp_eq]; omega
      rw [hexp, pow_succ, mul_comm]
      exact htot.trans (𝓇 n hih)
    · -- Case 2: Every edge `e ∈ s` is a bridge (forest), so there is a leaf (degree-1 vertex) forcing `r e₀ = 0`!
      push Not at hcyc
      -- Every subset `t ⊆ s` has `bipComp t u v + t.card = card U + card V`
      have hforest : ∀ t : Finset E, t ⊆ s → t.card + bipComp t u v = 𝒢 U + 𝒢 V := by
        intro t ht
        induction t using 𝓫 with
        | empty => rw [𝔢, zero_add, bipComp_empty]
        | @insert e t het iht =>
          have he_s : e ∈ s := ht (𝒳 e t)
          have ht_s : t ⊆ s := (𝖘 e t).trans ht
          have hnot_conn : ¬ Relation.EqvGen (bipStep u v t) (Sum.inl (u e)) (Sum.inr (v e)) := by
            intro h
            have hmono : ∀ a b, Relation.EqvGen (bipStep u v t) a b →
                Relation.EqvGen (bipStep u v (s.erase e)) a b := by
              intro a b hab
              induction hab with
              | rel a b hab =>
                obtain ⟨e', he', hc⟩ := hab
                have hne : e' ≠ e := fun h' => het (h' ▸ he')
                exact Relation.EqvGen.rel _ _ ⟨e', 𝒲.mpr ⟨hne, ht_s he'⟩, hc⟩
              | refl a => exact Relation.EqvGen.refl a
              | symm a b _ ih' => exact Relation.EqvGen.symm _ _ ih'
              | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
            exact hcyc e he_s (hmono _ _ h)
          have hih_t := iht ht_s
          rw [𝓰 het, bipComp_insert, if_neg hnot_conn]
          have hpos : 1 ≤ bipComp t u v := by
            dsimp only [bipComp]
            have : Nonempty (Quotient (⟨Relation.EqvGen (bipStep u v t), Relation.EqvGen.is_equivalence _⟩ : Setoid (U ⊕ V))) :=
              ⟨Quotient.mk _ (Sum.inl (u e))⟩
            exact 𝔥
          omega
      have hcomp_s : s.card + bipComp s u v = 𝒢 U + 𝒢 V := hforest s Subset.rfl
      -- Count active (non-isolated) vertices in `U ⊕ V`
      let deg (x : U ⊕ V) : ℕ :=
        match x with
        | Sum.inl a => (s.filter fun e => u e = a).card
        | Sum.inr b => (s.filter fun e => v e = b).card
      let Active : Finset (U ⊕ V) := 𝒞.filter fun x => 0 < deg x
      have hsum_deg : ∑ x ∈ Active, deg x = 2 * s.card := by
        have h1 : ∑ x ∈ Active, deg x = ∑ x : U ⊕ V, deg x := 𝖎 (𝓘 _) fun x _ hx => by
            simp only [Active, 𝒜, 𝒝, true_and, not_lt, 𝕜] at hx
            exact hx
        rw [h1, 𝕽]
        have hU : ∑ a : U, (s.filter fun e => u e = a).card = s.card := by
          rw [← 𝒿]
          · congr 1; ext e; simp
          · intro a _ b _ hab; dsimp only [𝒸]; rw [𝒧]
            intro e h1 h2; exact hab ((𝒜.mp h1).2.symm.trans (𝒜.mp h2).2)
        have hV : ∑ b : V, (s.filter fun e => v e = b).card = s.card := by
          rw [← 𝒿]
          · congr 1; ext e; simp
          · intro a _ b _ hab; dsimp only [𝒸]; rw [𝒧]
            intro e h1 h2; exact hab ((𝒜.mp h1).2.symm.trans (𝒜.mp h2).2)
        dsimp only [deg]; rw [hU, hV]; omega
      -- Every isolated vertex (`deg x = 0`) is its own singleton component, and `s` is nonempty so `Active` has ≥ 1 component
      have hActive_gt : s.card < Active.card := by
        let S : Setoid (U ⊕ V) := ⟨Relation.EqvGen (bipStep u v s), Relation.EqvGen.is_equivalence _⟩
        have hiso_inj : 𝕅 (Quotient.mk S) ((𝒞 \ Active : Finset (U ⊕ V)) : Set (U ⊕ V)) := by
          intro x hx y hy hxy
          have hx0 : deg x = 0 := by
            simp only [𝓚, 𝒽, 𝒝, true_and, Active, 𝒜, not_lt, 𝕜] at hx; exact hx
          have hrel : Relation.EqvGen (bipStep u v s) x y := Quotient.exact hxy
          have hno_step : ∀ z, ¬ bipStep u v s x z := by
            rintro z ⟨e, he, ⟨h1, _⟩ | ⟨h1, _⟩⟩
            · subst h1; have hpos : 0 < deg (Sum.inl (u e)) := 𝒼.mpr ⟨e, 𝒜.mpr ⟨he, rfl⟩⟩; omega
            · subst h1; have hpos : 0 < deg (Sum.inr (v e)) := 𝒼.mpr ⟨e, 𝒜.mpr ⟨he, rfl⟩⟩; omega
          -- Any `EqvGen` path starting at an isolated vertex stays at `x`
          have hstay : ∀ a b, Relation.EqvGen (bipStep u v s) a b → (a = x → b = x) ∧ (b = x → a = x) := by
            intro a b h
            induction h with
            | rel a b hab =>
              refine ⟨fun ha => ?_, fun hb => ?_⟩
              · subst ha; exact absurd hab (hno_step b)
              · subst hb
                obtain ⟨e, he, hc⟩ := hab
                exact absurd ⟨e, he, hc.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩ (hno_step a)
            | refl a => exact ⟨id, id⟩
            | symm a b _ ih' => exact ⟨ih'.2, ih'.1⟩
            | trans a b c _ _ ih1 ih2 => exact ⟨fun ha => ih2.1 (ih1.1 ha), fun hc => ih1.2 (ih2.2 hc)⟩
          exact ((hstay x y hrel).1 rfl).symm
        obtain ⟨e_any, he_any⟩ := 𝒼.mp (by omega : 0 < s.card)
        have hact_mem : Sum.inl (u e_any) ∈ Active :=
          𝒜.mpr ⟨𝒝 _, 𝒼.mpr ⟨e_any, 𝒜.mpr ⟨he_any, rfl⟩⟩⟩
        have hnot_img : Quotient.mk S (Sum.inl (u e_any)) ∉ (𝒞 \ Active).image (Quotient.mk S) := by
          intro hmem
          obtain ⟨x, hx, hxq⟩ := 𝒣.mp hmem
          have hx0 : deg x = 0 := by
            simp only [𝒽, 𝒝, true_and, Active, 𝒜, not_lt, 𝕜] at hx
            exact hx
          have hrel : Relation.EqvGen (bipStep u v s) x (Sum.inl (u e_any)) := Quotient.exact hxq
          have hno_step : ∀ z, ¬ bipStep u v s x z := by
            rintro z ⟨e, he, ⟨h1, _⟩ | ⟨h1, _⟩⟩
            · subst h1; have hpos : 0 < deg (Sum.inl (u e)) := 𝒼.mpr ⟨e, 𝒜.mpr ⟨he, rfl⟩⟩; omega
            · subst h1; have hpos : 0 < deg (Sum.inr (v e)) := 𝒼.mpr ⟨e, 𝒜.mpr ⟨he, rfl⟩⟩; omega
          have hstay : ∀ a b, Relation.EqvGen (bipStep u v s) a b → (a = x → b = x) ∧ (b = x → a = x) := by
            intro a b h
            induction h with
            | rel a b hab =>
              refine ⟨fun ha => ?_, fun hb => ?_⟩
              · subst ha; exact absurd hab (hno_step b)
              · subst hb; obtain ⟨e, he, hc⟩ := hab
                exact absurd ⟨e, he, hc.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩ (hno_step a)
            | refl a => exact ⟨id, id⟩
            | symm a b _ ih' => exact ⟨ih'.2, ih'.1⟩
            | trans a b c _ _ ih1 ih2 => exact ⟨fun ha => ih2.1 (ih1.1 ha), fun hc => ih1.2 (ih2.2 hc)⟩
          have heq : Sum.inl (u e_any) = x := (hstay _ _ hrel).1 rfl
          have hpos := (𝒜.mp hact_mem).2
          rw [heq] at hpos; omega
        have hcomp_ge' : (𝒞 \ Active).card + 1 ≤ bipComp s u v := by
          have hsub : insert (Quotient.mk S (Sum.inl (u e_any))) ((𝒞 \ Active).image (Quotient.mk S)) ⊆
              𝒞 := 𝓘 _
          have hc := 𝓡 hsub
          rw [𝓰 hnot_img, 𝓴 hiso_inj, 𝒯] at hc
          exact hc
        have htot_uv : (𝒞 \ Active).card + Active.card = 𝒢 U + 𝒢 V := by
          have := 𝔞 (𝓘 Active)
          rw [𝒯, 𝕠] at this
          exact this
        omega
      -- By pigeonhole, some `x ∈ Active` has `deg x = 1`!
      have hleaf : ∃ x ∈ Active, deg x = 1 := by
        by_contra h
        push Not at h
        have hge2 : ∀ x ∈ Active, 2 ≤ deg x := fun x hx => by
          have h1 := (𝒜.mp hx).2
          have hne := h x hx
          omega
        have hsum_ge : 2 * Active.card ≤ ∑ x ∈ Active, deg x := by
          calc 2 * Active.card = ∑ _x ∈ Active, 2 := by simp [mul_comm]
            _ ≤ ∑ x ∈ Active, deg x := 𝓄 hge2
        omega
      obtain ⟨x_leaf, _, hdeg1⟩ := hleaf
      -- Extract the unique edge `e₀ ∈ s` incident to `x_leaf`, and prove `∀ r ∈ Sol s, r ⟨e₀, he₀⟩ = 0`
      have hex_zero : ∃ e₀ : E, ∃ he₀ : e₀ ∈ s, ∀ r ∈ Sol s, r ⟨e₀, he₀⟩ = 0 := by
        cases x_leaf with
        | inl a =>
          obtain ⟨e₀, he₀_eq⟩ := 𝕘.mp hdeg1
          have he₀_mem : e₀ ∈ s.filter (fun e => u e = a) := by rw [he₀_eq]; simp
          have he₀ : e₀ ∈ s := (𝒜.mp he₀_mem).1
          refine ⟨e₀, he₀, fun r hr => ?_⟩
          have hsum := (𝒜.mp hr).2.1 a
          rw [← 𝓨 _ _ (𝒝 (⟨e₀, he₀⟩ : s))] at hsum
          have hu0 : u e₀ = a := (𝒜.mp he₀_mem).2
          have hrest : ∑ e ∈ 𝒞.erase (⟨e₀, he₀⟩ : s), (if u e.1 = a then r e else 0) = 0 := by
            refine 𝕖 fun e he => ?_
            split_ifs with hua
            · exfalso
              have hmem : e.1 ∈ s.filter fun e' => u e' = a := 𝒜.mpr ⟨e.2, hua⟩
              rw [he₀_eq, 𝒠] at hmem
              exact (𝒲.mp he).1 (Subtype.ext hmem)
            · rfl
          rw [if_pos hu0, hrest, add_zero] at hsum
          exact hsum
        | inr b =>
          obtain ⟨e₀, he₀_eq⟩ := 𝕘.mp hdeg1
          have he₀_mem : e₀ ∈ s.filter (fun e => v e = b) := by rw [he₀_eq]; simp
          have he₀ : e₀ ∈ s := (𝒜.mp he₀_mem).1
          refine ⟨e₀, he₀, fun r hr => ?_⟩
          have hsum := (𝒜.mp hr).2.2 b
          rw [← 𝓨 _ _ (𝒝 (⟨e₀, he₀⟩ : s))] at hsum
          have hv0 : v e₀ = b := (𝒜.mp he₀_mem).2
          have hrest : ∑ e ∈ 𝒞.erase (⟨e₀, he₀⟩ : s), (if v e.1 = b then r e else 0) = 0 := by
            refine 𝕖 fun e he => ?_
            split_ifs with hvb
            · exfalso
              have hmem : e.1 ∈ s.filter fun e' => v e' = b := 𝒜.mpr ⟨e.2, hvb⟩
              rw [he₀_eq, 𝒠] at hmem
              exact (𝒲.mp he).1 (Subtype.ext hmem)
            · rfl
          rw [if_pos hv0, hrest, add_zero] at hsum
          exact hsum
      obtain ⟨e₀, he₀, hr0⟩ := hex_zero
      let s' := s.erase e₀
      have hs'_card : s'.card = m := by rw [𝓼 he₀, hcard]; omega
      have hle_s' : (Sol s).card ≤ (Sol s').card := by
        refine 𝓜 (fun r => fun e                            : s' => r ⟨e.1, 𝒭 e.2⟩) ?_ ?_
        · intro r hr
          simp only [𝓚] at hr
          refine 𝒜.mpr ⟨𝒝 _, ?_, ?_⟩
          · intro a
            have h1 := (𝒜.mp hr).2.1 a
            rw [← 𝓨 _ _ (𝒝 (⟨e₀, he₀⟩ : s)), hr0 r hr, ite_self, zero_add] at h1
            trans (∑ e ∈ 𝒞.erase (⟨e₀, he₀⟩ : s), if u e.1 = a then r e else 0)
            · refine 𝓀 (fun (e : s') _ => (⟨e.1, 𝒭 e.2⟩ : s)) ?_ ?_ ?_ ?_
              · intro e _; exact 𝒲.mpr ⟨fun h => (𝒲.mp e.2).1 (congrArg Subtype.val h), 𝒝 _⟩
              · intro a₁ _ a₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
              · intro e he; exact ⟨⟨e.1, 𝒲.mpr ⟨fun h => (𝒲.mp he).1 (Subtype.ext h), e.2⟩⟩, 𝒝 _, rfl⟩
              · intro _ _; rfl
            · exact h1
          · intro b
            have h1 := (𝒜.mp hr).2.2 b
            rw [← 𝓨 _ _ (𝒝 (⟨e₀, he₀⟩ : s)), hr0 r hr, ite_self, zero_add] at h1
            trans (∑ e ∈ 𝒞.erase (⟨e₀, he₀⟩ : s), if v e.1 = b then r e else 0)
            · refine 𝓀 (fun (e : s') _ => (⟨e.1, 𝒭 e.2⟩ : s)) ?_ ?_ ?_ ?_
              · intro e _; exact 𝒲.mpr ⟨fun h => (𝒲.mp e.2).1 (congrArg Subtype.val h), 𝒝 _⟩
              · intro a₁ _ a₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
              · intro e he; exact ⟨⟨e.1, 𝒲.mpr ⟨fun h => (𝒲.mp he).1 (Subtype.ext h), e.2⟩⟩, 𝒝 _, rfl⟩
              · intro _ _; rfl
            · exact h1
        · intro r₁ hr₁ r₂ hr₂ heq
          simp only [𝓚] at hr₁ hr₂
          ext ⟨e, he⟩
          by_cases hee : e = e₀
          · subst hee; exact (hr0 r₁ hr₁).trans (hr0 r₂ hr₂).symm
          · exact congrFun heq ⟨e, 𝒲.mpr ⟨hee, he⟩⟩
      have hih := ih s' hs'_card
      have hs'_comp : s'.card + bipComp s' u v = 𝒢 U + 𝒢 V :=
        hforest s' (Ĉ e₀ s)
      have hexp_eq : m + bipComp s' u v - 𝒢 U - 𝒢 V =
          m + 1 + bipComp s u v - 𝒢 U - 𝒢 V := by omega
      rw [← hexp_eq]
      exact hle_s'.trans hih

/- ### Section 3.2: Join partitions, triple-join deficit `18 * j ≤ 8 * t`, and single-triple bound -/

/-- Equivalence relation on `Fin t` generated by two permutations `α, β`. -/
private def joinRel {t : ℕ} (α β : Equiv.Perm (Fin t)) : Fin t → Fin t → Prop :=
  Relation.EqvGen fun i j => α.SameCycle i j ∨ β.SameCycle i j

private def joinSetoid {t : ℕ} (α β : Equiv.Perm (Fin t)) : Setoid (Fin t) :=
  ⟨joinRel α β, Relation.EqvGen.is_equivalence _⟩

/-- Number of blocks in the join partition `P_α ∨ P_β` on `Fin t`. -/
private noncomputable def joinComp {t : ℕ} (α β : Equiv.Perm (Fin t)) : ℕ := by
  classical
  exact 𝒢 (Quotient (joinSetoid α β))

private lemma bipComp_permOrbits_eq_joinComp {t : ℕ} (α β : Equiv.Perm (Fin t)) :
    let u : Fin t → permOrbits α := fun i => ⟨𝒞.filter fun j => α.SameCycle i j, (mem_permOrbits_iff α _).mpr ⟨i, rfl⟩⟩
    let v : Fin t → permOrbits β := fun i => ⟨𝒞.filter fun j => β.SameCycle i j, (mem_permOrbits_iff β _).mpr ⟨i, rfl⟩⟩
    bipComp (𝒞 : Finset (Fin t)) u v = joinComp α β := by
  classical
  intro u v
  dsimp only [bipComp, joinComp]
  let S₁ : Setoid (permOrbits α ⊕ permOrbits β) :=
    ⟨Relation.EqvGen (bipStep u v 𝒞), Relation.EqvGen.is_equivalence _⟩
  let S₂ : Setoid (Fin t) := joinSetoid α β
  have hu_same (i j : Fin t) : u i = u j ↔ α.SameCycle i j := by
    constructor
    · intro h
      have hmem : j ∈ (u j).1 := 𝒜.mpr ⟨𝒝 j, Equiv.Perm.SameCycle.refl α j⟩
      rw [← h] at hmem
      exact (𝒜.mp hmem).2
    · intro h
      apply Subtype.ext; ext k
      simp only [u, 𝒜, 𝒝, true_and]
      exact ⟨fun hk => h.symm.trans hk, fun hk => h.trans hk⟩
  have hv_same (i j : Fin t) : v i = v j ↔ β.SameCycle i j := by
    constructor
    · intro h
      have hmem : j ∈ (v j).1 := 𝒜.mpr ⟨𝒝 j, Equiv.Perm.SameCycle.refl β j⟩
      rw [← h] at hmem
      exact (𝒜.mp hmem).2
    · intro h
      apply Subtype.ext; ext k
      simp only [v, 𝒜, 𝒝, true_and]
      exact ⟨fun hk => h.symm.trans hk, fun hk => h.trans hk⟩
  let rep : (permOrbits α ⊕ permOrbits β) → Fin t
    | Sum.inl O => (permOrbits_nonempty α O.2).choose
    | Sum.inr O => (permOrbits_nonempty β O.2).choose
  have hrep_u (i : Fin t) : α.SameCycle i (rep (Sum.inl (u i))) := by
    have hmem := (permOrbits_nonempty α (u i).2).choose_spec
    exact (𝒜.mp hmem).2
  have hrep_v (i : Fin t) : β.SameCycle i (rep (Sum.inr (v i))) := by
    have hmem := (permOrbits_nonempty β (v i).2).choose_spec
    exact (𝒜.mp hmem).2
  have hu_rep (O : permOrbits α) : u (rep (Sum.inl O)) = O := by
    obtain ⟨i₀, hi₀⟩ := (mem_permOrbits_iff α O.1).mp O.2
    have hmem : rep (Sum.inl O) ∈ 𝒞.filter fun j => α.SameCycle i₀ j :=
      hi₀ ▸ (permOrbits_nonempty α O.2).choose_spec
    have hsc : α.SameCycle i₀ (rep (Sum.inl O)) := (𝒜.mp hmem).2
    apply Subtype.ext; rw [hi₀]; ext k
    simp only [u, 𝒜, 𝒝, true_and]
    exact ⟨fun hk => hsc.trans hk, fun hk => hsc.symm.trans hk⟩
  have hv_rep (O : permOrbits β) : v (rep (Sum.inr O)) = O := by
    obtain ⟨i₀, hi₀⟩ := (mem_permOrbits_iff β O.1).mp O.2
    have hmem : rep (Sum.inr O) ∈ 𝒞.filter fun j => β.SameCycle i₀ j :=
      hi₀ ▸ (permOrbits_nonempty β O.2).choose_spec
    have hsc : β.SameCycle i₀ (rep (Sum.inr O)) := (𝒜.mp hmem).2
    apply Subtype.ext; rw [hi₀]; ext k
    simp only [v, 𝒜, 𝒝, true_and]
    exact ⟨fun hk => hsc.trans hk, fun hk => hsc.symm.trans hk⟩
  let toQ2 : Quotient S₁ → Quotient S₂ := Quotient.lift (fun x => Quotient.mk S₂ (rep x)) fun x y h => by
    apply Quotient.sound
    change joinRel α β (rep x) (rep y)
    induction h with
    | rel a b hab =>
      obtain ⟨e, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hab
      · exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.rel (r := fun i j => α.SameCycle i j ∨ β.SameCycle i j) _ _ (Or.inl (hrep_u e).symm))
          (Relation.EqvGen.rel (r := fun i j => α.SameCycle i j ∨ β.SameCycle i j) _ _ (Or.inr (hrep_v e)))
      · exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.rel (r := fun i j => α.SameCycle i j ∨ β.SameCycle i j) _ _ (Or.inr (hrep_v e).symm))
          (Relation.EqvGen.rel (r := fun i j => α.SameCycle i j ∨ β.SameCycle i j) _ _ (Or.inl (hrep_u e)))
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  let toQ1 : Quotient S₂ → Quotient S₁ := Quotient.lift (fun i => Quotient.mk S₁ (Sum.inl (u i))) fun i j h => by
    apply Quotient.sound
    change Relation.EqvGen (bipStep u v 𝒞) (Sum.inl (u i)) (Sum.inl (u j))
    induction h with
    | rel a b hab =>
      rcases hab with ha | hb
      · rw [(hu_same a b).mpr ha]; exact Relation.EqvGen.refl _
      · have h1 : Relation.EqvGen (bipStep u v 𝒞) (Sum.inl (u a)) (Sum.inr (v a)) :=
          Relation.EqvGen.rel _ _ ⟨a, 𝒝 a, Or.inl ⟨rfl, rfl⟩⟩
        have h2 : Relation.EqvGen (bipStep u v 𝒞) (Sum.inr (v b)) (Sum.inl (u b)) :=
          Relation.EqvGen.rel _ _ ⟨b, 𝒝 b, Or.inr ⟨rfl, rfl⟩⟩
        rw [(hv_same a b).mpr hb] at h1
        exact Relation.EqvGen.trans _ _ _ h1 h2
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  refine 𝓗 ⟨toQ2, toQ1, ?_, ?_⟩
  · intro x
    induction x using Quotient.ind with | _ a =>
    cases a with
    | inl O =>
      change Quotient.mk S₁ (Sum.inl (u (rep (Sum.inl O)))) = Quotient.mk S₁ (Sum.inl O)
      rw [hu_rep O]
    | inr O =>
      change Quotient.mk S₁ (Sum.inl (u (rep (Sum.inr O)))) = Quotient.mk S₁ (Sum.inr O)
      apply Quotient.sound
      have h := Relation.EqvGen.rel (r := bipStep u v 𝒞)
        (Sum.inl (u (rep (Sum.inr O)))) (Sum.inr (v (rep (Sum.inr O))))
        ⟨rep (Sum.inr O), 𝒝 _, Or.inl ⟨rfl, rfl⟩⟩
      rwa [hv_rep O] at h
  · intro y
    induction y using Quotient.ind with | _ i =>
    change Quotient.mk S₂ (rep (Sum.inl (u i))) = Quotient.mk S₂ i
    exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl (hrep_u i).symm))

/-- Predicate: `π₁, π₂, π₃` share NO common 2-cycle on `Fin t`. -/
private def NoCommonPair {t : ℕ} (π₁ π₂ π₃ : Equiv.Perm (Fin t)) : Prop :=
  ∀ i : Fin t, ¬ (π₁ i ≠ i ∧ π₁ (π₁ i) = i ∧ π₂ i = π₁ i ∧ π₂ (π₁ i) = i ∧ π₃ i = π₁ i ∧ π₃ (π₁ i) = i)

/-- Triple-join deficit: for any 3 derangements with no common 2-cycle on `Fin t`,
at least one of the three pairwise joins has at most `4t / 9` blocks (`18 * j ≤ 8 * t`). -/
private lemma triple_join_deficit {t : ℕ} {π₁ π₂ π₃ : Equiv.Perm (Fin t)}
    (hd₁ : ∀ i, π₁ i ≠ i) (hd₂ : ∀ i, π₂ i ≠ i) (hd₃ : ∀ i, π₃ i ≠ i)
    (hnc : NoCommonPair π₁ π₂ π₃) :
    18 * joinComp π₁ π₂ ≤ 8 * t ∨ 18 * joinComp π₂ π₃ ≤ 8 * t ∨ 18 * joinComp π₃ π₁ ≤ 8 * t := by
  classical
  let blk (α β : Equiv.Perm (Fin t)) (i : Fin t) : Finset (Fin t) :=
    𝒞.filter fun j => joinRel α β i j
  have hblk_card_sum (α β : Equiv.Perm (Fin t)) :
      (∑ i : Fin t, (1 : ℚ) / ((blk α β i).card : ℚ)) = (joinComp α β : ℚ) := by
    let S := joinSetoid α β
    have hpart : (𝒞 : Finset (Fin t)) =
        (𝒞 : Finset (Quotient S)).biUnion fun q => 𝒞.filter fun i => Quotient.mk S i = q := by
      ext i; simp
    have hdisj : ((𝒞 : Finset (Quotient S)) : Set (Quotient S)).PairwiseDisjoint
        (fun q => 𝒞.filter fun i => Quotient.mk S i = q) := by
      intro q₁ _ q₂ _ hne; dsimp only [𝒸]; rw [𝒧]
      intro i h1 h2; exact hne ((𝒜.mp h1).2.symm.trans (𝒜.mp h2).2)
    conv_lhs => rw [hpart, 𝓮 hdisj]
    have hterm (q : Quotient S) :
        (∑ i ∈ 𝒞.filter fun i => Quotient.mk S i = q, (1 : ℚ) / ((blk α β i).card : ℚ)) = 1 := by
      obtain ⟨i₀, rfl⟩ := Quotient.exists_rep q
      have hset_eq : (𝒞.filter fun i => Quotient.mk S i = Quotient.mk S i₀) = blk α β i₀ := by
        ext i; simp only [𝒜, 𝒝, true_and, blk]
        exact ⟨fun h => (Quotient.exact h).symm, fun h => Quotient.sound h.symm⟩
      rw [hset_eq]
      have hsame (i : Fin t) (hi : i ∈ blk α β i₀) : blk α β i = blk α β i₀ := by
        have hrel : joinRel α β i₀ i := (𝒜.mp hi).2
        ext k; simp only [blk, 𝒜, 𝒝, true_and]
        exact ⟨fun hk => Relation.EqvGen.trans _ _ _ hrel hk,
               fun hk => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hrel) hk⟩
      have hne : (blk α β i₀).Nonempty := ⟨i₀, 𝒜.mpr ⟨𝒝 i₀, Relation.EqvGen.refl _⟩⟩
      have hpos : ((blk α β i₀).card : ℚ) ≠ 0 := 𝓈.mpr (𝒼.mpr hne).ne'
      rw [𝒤 rfl fun i hi => by rw [hsame i hi], 𝒱, nsmul_eq_mul]
      field_simp [hpos]
    simp_rw [hterm, 𝒱, 𝒯, nsmul_eq_mul, mul_one]
    rfl
  have hblk_ge2 (α β : Equiv.Perm (Fin t)) (hd : ∀ i, α i ≠ i) (i : Fin t) : 2 ≤ (blk α β i).card := by
    have h1 : i ∈ blk α β i := 𝒜.mpr ⟨𝒝 i, Relation.EqvGen.refl _⟩
    have h2 : α i ∈ blk α β i :=
      𝒜.mpr ⟨𝒝 (α i), Relation.EqvGen.rel _ _ (Or.inl ⟨1, by simp⟩)⟩
    have hsub : ({i, α i} : Finset (Fin t)) ⊆ blk α β i := by
      intro x hx; simp only [𝒥, 𝒠] at hx; rcases hx with rfl | rfl <;> assumption
    calc 2 = ({i, α i} : Finset (Fin t)).card := (𝓂 (hd i).symm).symm
      _ ≤ _ := 𝓡 hsub
  have hblk_ge3 (i : Fin t) :
      3 ≤ (blk π₁ π₂ i).card ∨ 3 ≤ (blk π₂ π₃ i).card ∨ 3 ≤ (blk π₃ π₁ i).card := by
    by_contra h
    push Not at h
    have h12 : (blk π₁ π₂ i).card = 2 := by have := hblk_ge2 π₁ π₂ hd₁ i; omega
    have h23 : (blk π₂ π₃ i).card = 2 := by have := hblk_ge2 π₂ π₃ hd₂ i; omega
    have h31 : (blk π₃ π₁ i).card = 2 := by have := hblk_ge2 π₃ π₁ hd₃ i; omega
    have heq_pair (α β : Equiv.Perm (Fin t)) (hdα : ∀ x, α x ≠ x) (hc : (blk α β i).card = 2) :
        blk α β i = {i, α i} := by
      have hsub : ({i, α i} : Finset (Fin t)) ⊆ blk α β i := by
        intro x hx; simp only [𝒥, 𝒠] at hx
        rcases hx with rfl | rfl
        · exact 𝒜.mpr ⟨𝒝 x, Relation.EqvGen.refl _⟩
        · exact 𝒜.mpr ⟨𝒝 (α i), Relation.EqvGen.rel _ _ (Or.inl ⟨1, by simp⟩)⟩
      exact (Ċ hsub (by rw [hc, 𝓂 (hdα i).symm])).symm
    have hB12 : blk π₁ π₂ i = {i, π₁ i} := heq_pair π₁ π₂ hd₁ h12
    have hB23 : blk π₂ π₃ i = {i, π₂ i} := heq_pair π₂ π₃ hd₂ h23
    have hB31 : blk π₃ π₁ i = {i, π₃ i} := heq_pair π₃ π₁ hd₃ h31
    have hπ₁_sq : π₁ (π₁ i) = i := by
      have hmem : π₁ (π₁ i) ∈ blk π₁ π₂ i :=
        𝒜.mpr ⟨𝒝 _, Relation.EqvGen.rel _ _ (Or.inl ⟨2, by simp [sq]⟩)⟩
      rw [hB12, 𝒥, 𝒠] at hmem
      exact hmem.resolve_right (hd₁ (π₁ i))
    have hπ₂_i : π₂ i = π₁ i := by
      have hmem : π₂ i ∈ blk π₁ π₂ i :=
        𝒜.mpr ⟨𝒝 _, Relation.EqvGen.rel _ _ (Or.inr ⟨1, by simp⟩)⟩
      rw [hB12, 𝒥, 𝒠] at hmem
      exact hmem.resolve_left (hd₂ i)
    have hπ₂_sq : π₂ (π₁ i) = i := by
      rw [← hπ₂_i]
      have hmem : π₂ (π₂ i) ∈ blk π₂ π₃ i :=
        𝒜.mpr ⟨𝒝 _, Relation.EqvGen.rel _ _ (Or.inl ⟨2, by simp [sq]⟩)⟩
      rw [hB23, 𝒥, 𝒠] at hmem
      exact hmem.resolve_right (hd₂ (π₂ i))
    have hπ₃_i : π₃ i = π₁ i := by
      have hmem : π₃ i ∈ blk π₂ π₃ i :=
        𝒜.mpr ⟨𝒝 _, Relation.EqvGen.rel _ _ (Or.inr ⟨1, by simp⟩)⟩
      rw [hB23, hπ₂_i, 𝒥, 𝒠] at hmem
      exact hmem.resolve_left (hd₃ i)
    have hπ₃_sq : π₃ (π₁ i) = i := by
      rw [← hπ₃_i]
      have hmem : π₃ (π₃ i) ∈ blk π₃ π₁ i :=
        𝒜.mpr ⟨𝒝 _, Relation.EqvGen.rel _ _ (Or.inl ⟨2, by simp [sq]⟩)⟩
      rw [hB31, 𝒥, 𝒠] at hmem
      exact hmem.resolve_right (hd₃ (π₃ i))
    exact hnc i ⟨hd₁ i, hπ₁_sq, hπ₂_i, hπ₂_sq, hπ₃_i, hπ₃_sq⟩
  have hpt (i : Fin t) :
      ((1 : ℚ) / 2 - 1 / ((blk π₁ π₂ i).card : ℚ)) +
      ((1 : ℚ) / 2 - 1 / ((blk π₂ π₃ i).card : ℚ)) +
      ((1 : ℚ) / 2 - 1 / ((blk π₃ π₁ i).card : ℚ)) ≥ (1 : ℚ) / 6 := by
    have h1 : (1 : ℚ) / ((blk π₁ π₂ i).card : ℚ) ≤ 1 / 2 := by
      have : (2 : ℚ) ≤ ((blk π₁ π₂ i).card : ℚ) := by exact_mod_cast hblk_ge2 π₁ π₂ hd₁ i
      exact one_div_le_one_div_of_le (by norm_num) this
    have h2 : (1 : ℚ) / ((blk π₂ π₃ i).card : ℚ) ≤ 1 / 2 := by
      have : (2 : ℚ) ≤ ((blk π₂ π₃ i).card : ℚ) := by exact_mod_cast hblk_ge2 π₂ π₃ hd₂ i
      exact one_div_le_one_div_of_le (by norm_num) this
    have h3 : (1 : ℚ) / ((blk π₃ π₁ i).card : ℚ) ≤ 1 / 2 := by
      have : (2 : ℚ) ≤ ((blk π₃ π₁ i).card : ℚ) := by exact_mod_cast hblk_ge2 π₃ π₁ hd₃ i
      exact one_div_le_one_div_of_le (by norm_num) this
    rcases hblk_ge3 i with hg | hg | hg
    · have : (1 : ℚ) / ((blk π₁ π₂ i).card : ℚ) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hg)
      linarith
    · have : (1 : ℚ) / ((blk π₂ π₃ i).card : ℚ) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hg)
      linarith
    · have : (1 : ℚ) / ((blk π₃ π₁ i).card : ℚ) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hg)
      linarith
  have hsum : (t : ℚ) / 6 ≤
      ((t : ℚ) / 2 - (joinComp π₁ π₂ : ℚ)) +
      ((t : ℚ) / 2 - (joinComp π₂ π₃ : ℚ)) +
      ((t : ℚ) / 2 - (joinComp π₃ π₁ : ℚ)) := by
    have h1 := 𝓄 fun i (_ : i ∈ 𝒞) => hpt i
    simp only [𝓯, 𝔑, 𝒱, 𝒯, 𝒦, nsmul_eq_mul, hblk_card_sum] at h1
    linarith
  by_contra hnot
  push Not at hnot
  have hq1 : 8 * (t : ℚ) < 18 * (joinComp π₁ π₂ : ℚ) := by exact_mod_cast hnot.1
  have hq2 : 8 * (t : ℚ) < 18 * (joinComp π₂ π₃ : ℚ) := by exact_mod_cast hnot.2.1
  have hq3 : 8 * (t : ℚ) < 18 * (joinComp π₃ π₁ : ℚ) := by exact_mod_cast hnot.2.2
  linarith

/-- Single-triple bound on `Fin t` with no common 2-cycles:
`n^{b₁ + b₂ + b₃} * #{r : Fin t → ZMod n | P(π₁), P(π₂), P(π₃) ⊥ r} ≤ n^{2t - t/18}`. -/
private lemma triple_orth_count_mul_pow_le {n t : ℕ} [NeZero n]
    {π₁ π₂ π₃ : Equiv.Perm (Fin t)}
    (hd₁ : ∀ i, π₁ i ≠ i) (hd₂ : ∀ i, π₂ i ≠ i) (hd₃ : ∀ i, π₃ i ≠ i)
    (hnc : NoCommonPair π₁ π₂ π₃) :
    ((n : ℝ) ^ ((permOrbits π₁).card + (permOrbits π₂).card + (permOrbits π₃).card)) *
      (((𝒞 : Finset (Fin t → ZMod n)).filter
        (fun r => PermOrth π₁ r ∧ PermOrth π₂ r ∧ PermOrth π₃ r)).card : ℝ) ≤
    (n : ℝ) ^ (2 * (t : ℝ) - (t : ℝ) / 18) := by
  classical
  have hpair_bound (α β γ : Equiv.Perm (Fin t)) (hdγ : ∀ i, γ i ≠ i)
      (hperm : ∀ r : Fin t → ZMod n,
        (PermOrth π₁ r ∧ PermOrth π₂ r ∧ PermOrth π₃ r) → (PermOrth α r ∧ PermOrth β r))
      (hsum_b : (permOrbits π₁).card + (permOrbits π₂).card + (permOrbits π₃).card =
        (permOrbits α).card + (permOrbits β).card + (permOrbits γ).card)
      (hj : 18 * joinComp α β ≤ 8 * t) :
      ((n : ℝ) ^ ((permOrbits π₁).card + (permOrbits π₂).card + (permOrbits π₃).card)) *
        (((𝒞 : Finset (Fin t → ZMod n)).filter
          (fun r => PermOrth π₁ r ∧ PermOrth π₂ r ∧ PermOrth π₃ r)).card : ℝ) ≤
      (n : ℝ) ^ (2 * (t : ℝ) - (t : ℝ) / 18) := by
    let u : Fin t → permOrbits α := fun i => ⟨𝒞.filter fun j => α.SameCycle i j, (mem_permOrbits_iff α _).mpr ⟨i, rfl⟩⟩
    let v : Fin t → permOrbits β := fun i => ⟨𝒞.filter fun j => β.SameCycle i j, (mem_permOrbits_iff β _).mpr ⟨i, rfl⟩⟩
    have hcount_le :
        ((𝒞 : Finset (Fin t → ZMod n)).filter
          (fun r => PermOrth π₁ r ∧ PermOrth π₂ r ∧ PermOrth π₃ r)).card ≤
        n ^ (t + joinComp α β - (permOrbits α).card - (permOrbits β).card) := by
      have hbip := card_bipartite_zero_sum_le (n := n) (𝒞 : Finset (Fin t)) u v
      rw [𝒯, 𝒦, bipComp_permOrbits_eq_joinComp α β, 𝓎, 𝓎] at hbip
      refine le_trans ?_ hbip
      refine 𝓜 (fun r => fun e : (𝒞 : Finset (Fin t)) => r e.1) ?_ ?_
      · intro r hr
        simp only [𝓚] at hr
        have ⟨hα, hβ⟩ := hperm r (𝒜.mp hr).2
        refine 𝒜.mpr ⟨𝒝 _, fun O => ?_, fun O => ?_⟩
        · have hO := hα O.1 O.2
          trans (∑ i ∈ O.1, r i)
          · have h1 : (∑ e : (𝒞 : Finset (Fin t)), if u e.1 = O then r e.1 else 0) =
                ∑ i : Fin t, if i ∈ O.1 then r i else 0 := by
              refine 𝓀 (fun e _ => e.1) (fun _ _ => 𝒝 _)
                (fun _ _ _ _ h => Subtype.ext h) (fun i _ => ⟨⟨i, 𝒝 i⟩, 𝒝 _, rfl⟩) ?_
              intro e _
              have hiff : u e.1 = O ↔ e.1 ∈ O.1 := by
                obtain ⟨i₀, hi₀⟩ := (mem_permOrbits_iff α O.1).mp O.2
                constructor
                · intro heq; rw [← heq]; exact 𝒜.mpr ⟨𝒝 _, Equiv.Perm.SameCycle.refl α _⟩
                · intro hmem
                  rw [hi₀] at hmem
                  have hsc : α.SameCycle i₀ e.1 := (𝒜.mp hmem).2
                  apply Subtype.ext; rw [hi₀]; ext k
                  simp only [u, 𝒜, 𝒝, true_and]
                  exact ⟨fun hk => hsc.trans hk, fun hk => hsc.symm.trans hk⟩
              simp [hiff]
            rw [h1, ← 𝓉]
            congr 1; ext i; simp
          · exact hO
        · have hO := hβ O.1 O.2
          trans (∑ i ∈ O.1, r i)
          · have h1 : (∑ e : (𝒞 : Finset (Fin t)), if v e.1 = O then r e.1 else 0) =
                ∑ i : Fin t, if i ∈ O.1 then r i else 0 := by
              refine 𝓀 (fun e _ => e.1) (fun _ _ => 𝒝 _)
                (fun _ _ _ _ h => Subtype.ext h) (fun i _ => ⟨⟨i, 𝒝 i⟩, 𝒝 _, rfl⟩) ?_
              intro e _
              have hiff : v e.1 = O ↔ e.1 ∈ O.1 := by
                obtain ⟨i₀, hi₀⟩ := (mem_permOrbits_iff β O.1).mp O.2
                constructor
                · intro heq; rw [← heq]; exact 𝒜.mpr ⟨𝒝 _, Equiv.Perm.SameCycle.refl β _⟩
                · intro hmem
                  rw [hi₀] at hmem
                  have hsc : β.SameCycle i₀ e.1 := (𝒜.mp hmem).2
                  apply Subtype.ext; rw [hi₀]; ext k
                  simp only [v, 𝒜, 𝒝, true_and]
                  exact ⟨fun hk => hsc.trans hk, fun hk => hsc.symm.trans hk⟩
              simp [hiff]
            rw [h1, ← 𝓉]
            congr 1; ext i; simp
          · exact hO
      · intro r₁ _ r₂ _ heq; ext i; exact congrFun heq ⟨i, 𝒝 i⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast NeZero.pos n
    have hge : (permOrbits α).card + (permOrbits β).card ≤ t + joinComp α β := by
      have := card_le_add_bipComp u v (𝒞           : Finset (Fin t))
      rw [𝒯, 𝒦, bipComp_permOrbits_eq_joinComp α β, 𝓎, 𝓎] at this
      exact this
    have hγ := permOrbits_card_le_of_no_fixed hdγ
    have hexp_nat : (permOrbits α).card + (permOrbits β).card + (permOrbits γ).card +
        (t + joinComp α β - (permOrbits α).card - (permOrbits β).card) =
        t + joinComp α β + (permOrbits γ).card := by omega
    have hexp_real : ((t + joinComp α β + (permOrbits γ).card : ℕ) : ℝ) ≤ 2 * (t : ℝ) - (t : ℝ) / 18 := by
      have h1 : (18 : ℝ) * (joinComp α β : ℝ) ≤ 8 * (t : ℝ) := by exact_mod_cast hj
      have h2 : (2 : ℝ) * ((permOrbits γ).card : ℝ) ≤ (t : ℝ) := by exact_mod_cast hγ
      push_cast
      linarith
    calc ((n : ℝ) ^ ((permOrbits π₁).card + (permOrbits π₂).card + (permOrbits π₃).card)) *
          (((𝒞 : Finset (Fin t → ZMod n)).filter
            (fun r => PermOrth π₁ r ∧ PermOrth π₂ r ∧ PermOrth π₃ r)).card : ℝ)
        ≤ (n : ℝ) ^ ((permOrbits α).card + (permOrbits β).card + (permOrbits γ).card) *
          (n : ℝ) ^ (t + joinComp α β - (permOrbits α).card - (permOrbits β).card) := by
            rw [hsum_b]
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcount_le) (by positivity)
      _ = (n : ℝ) ^ ((t + joinComp α β + (permOrbits γ).card : ℕ) : ℝ) := by
            rw [← pow_add, hexp_nat, 𝓩]
      _ ≤ (n : ℝ) ^ (2 * (t : ℝ) - (t : ℝ) / 18) := 𝔮 hn1 hexp_real
  rcases triple_join_deficit hd₁ hd₂ hd₃ hnc with h12 | h23 | h31
  · exact hpair_bound π₁ π₂ π₃ hd₃ (fun _ h => ⟨h.1, h.2.1⟩) rfl h12
  · exact hpair_bound π₂ π₃ π₁ hd₁ (fun _ h => ⟨h.2.1, h.2.2⟩) (by omega) h23
  · exact hpair_bound π₃ π₁ π₂ hd₂ (fun _ h => ⟨h.2.2, h.1⟩) (by omega) h31

/- ### Section 4: Common 2-cycles, matching counts, geometric tail, and main limit `exp(-1/2)` -/

/-- Set of common 2-cycles shared by all three permutations `π₁, π₂, π₃` on `Fin d`. -/
private noncomputable def commonPairs {d : ℕ} (π₁ π₂ π₃ : Equiv.Perm (Fin d)) :
    Finset (Finset (Fin d)) := by
  classical
  exact 𝒞.filter fun e : Finset (Fin d) =>
    ∃ i j : Fin d, i ≠ j ∧ e = {i, j} ∧
      π₁ i = j ∧ π₁ j = i ∧ π₂ i = j ∧ π₂ j = i ∧ π₃ i = j ∧ π₃ j = i

/-- Set of all `p`-matchings (sets of `p` pairwise disjoint 2-element subsets) on `α`. -/
private noncomputable def matchingsOn (α : Type*) [Fintype α] [DecidableEq α] (p : ℕ) :
    Finset (Finset (Finset α)) := by
  classical
  exact 𝒞.filter fun P : Finset (Finset α) =>
    P.card = p ∧ (∀ e ∈ P, e.card = 2) ∧ (P : Set (Finset α)).PairwiseDisjoint id

/-- Exact count of `p`-matchings on a finite set of cardinality `d`:
`|matchingsOn α p| * (2^p * p! * (d - 2p)!) = d!`. -/
private lemma card_matchingsOn {α : Type*} [Fintype α] [DecidableEq α] (p : ℕ)
    (h2p : 2 * p ≤ 𝒢 α) :
    (matchingsOn α p).card * (2 ^ p * p.factorial * (𝒢 α - 2 * p).factorial) =
    (𝒢 α).factorial := by
  classical
  induction p generalizing α with
  | zero =>
    have h0 : matchingsOn α 0 = {∅} := by
      ext P
      simp only [matchingsOn, 𝒜, 𝒝, true_and, 𝒠, 𝕒]
      constructor
      · exact fun h => h.1
      · rintro rfl; exact ⟨rfl, fun _ h => absurd h (𝕏 _), by simp⟩
    rw [h0, Č]; simp
  | succ p ih =>
    set d := 𝒢 α
    -- Double count pairs `(P, (a, b))` where `P ∈ matchingsOn α (p + 1)` and `{a, b} ∈ P` (`a ≠ b`)
    let Pairs := (𝒞 : Finset (α × α)).filter fun ab => ab.1 ≠ ab.2
    let Good := (matchingsOn α (p + 1) ×ˢ Pairs).filter fun x => ({x.2.1, x.2.2} : Finset α) ∈ x.1
    -- Count 1: Fix `P ∈ matchingsOn α (p + 1)`; there are `2 * (p + 1)` choices of `(a, b)` with `{a, b} ∈ P`
    have hcnt1 : Good.card = (matchingsOn α (p + 1)).card * (2 * (p + 1)) := by
      have hfib (P : Finset (Finset α)) (hP : P ∈ matchingsOn α (p + 1)) :
          (Pairs.filter fun ab => ({ab.1, ab.2} : Finset α) ∈ P).card = 2 * (p + 1) := by
        obtain ⟨hPcard, hP2, _⟩ := (𝒜.mp hP).2
        have hpart : Pairs.filter (fun ab => ({ab.1, ab.2} : Finset α) ∈ P) =
            P.biUnion fun e => Pairs.filter fun ab => ({ab.1, ab.2} : Finset α) = e := by
          ext ab; simp only [𝒜, 𝒵]
          exact ⟨fun ⟨h1, h2⟩ => ⟨_, h2, h1, rfl⟩, fun ⟨_, h1, h2, h3⟩ => ⟨h2, h3.symm ▸ h1⟩⟩
        rw [hpart, 𝒿]
        · have heach (e : Finset α) (he : e ∈ P) :
              (Pairs.filter fun ab => ({ab.1, ab.2} : Finset α) = e).card = 2 := by
            obtain ⟨x, y, hxy, rfl⟩ := 𝓙.mp (hP2 e he)
            have hset : Pairs.filter (fun ab => ({ab.1, ab.2} : Finset α) = {x, y}) = {(x, y), (y, x)} := by
              ext ⟨a, b⟩
              simp only [Pairs, 𝒜, 𝒝, true_and, 𝒥, 𝒠, Prod.mk.injEq]
              constructor
              · rintro ⟨hab, hpair⟩
                have ha : a ∈ ({x, y} : Finset α) := hpair ▸ 𝒳 a {b}
                have hb : b ∈ ({x, y} : Finset α) := hpair ▸ 𝓌 (𝓔 b)
                simp only [𝒥, 𝒠] at ha hb
                rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
                · exact absurd rfl hab
                · exact Or.inl ⟨rfl, rfl⟩
                · exact Or.inr ⟨rfl, rfl⟩
                · exact absurd rfl hab
              · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact ⟨hxy, rfl⟩
                · exact ⟨hxy.symm, 𝒹 a b⟩
            rw [hset, 𝓂]
            intro h; exact hxy (Prod.mk.inj h).1
          rw [𝒤 rfl heach, 𝒱, hPcard, smul_eq_mul, mul_comm]
        · intro e₁ _ e₂ _ hne; dsimp only [𝒸]; rw [𝒧]
          intro ab h1 h2; exact hne ((𝒜.mp h1).2.symm.trans (𝒜.mp h2).2)
      have hpart : Good = (matchingsOn α (p + 1)).biUnion fun P =>
          (Pairs.filter fun ab => ({ab.1, ab.2} : Finset α) ∈ P).image fun ab => (P, ab) := by
        ext ⟨P, ab⟩
        simp only [Good, 𝒜, 𝒷, 𝒵, 𝒣,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hP, hab⟩, hmem⟩; exact ⟨P, hP, ab, ⟨hab, hmem⟩, rfl, rfl⟩
        · rintro ⟨P', hP', ab', ⟨hab', hmem'⟩, rfl, rfl⟩; exact ⟨⟨hP', hab'⟩, hmem'⟩
      rw [hpart, 𝒿]
      · refine (𝒤 rfl fun P hP => ?_).trans (by rw [𝒱, smul_eq_mul])
        rw [𝓃 _ (fun _ _ h => (Prod.mk.inj h).2), hfib P hP]
      · intro P₁ _ P₂ _ hne; dsimp only [𝒸]; rw [𝒧]
        intro x h1 h2
        obtain ⟨_, _, h1'⟩ := 𝒣.mp h1
        obtain ⟨_, _, h2'⟩ := 𝒣.mp h2
        exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
    -- Count 2: Fix `(a, b) ∈ Pairs`; removing `{a, b}` bijects with `matchingsOn {x : α // x ≠ a ∧ x ≠ b} p`
    have hcnt2 : Good.card * (2 ^ p * p.factorial * (d - 2 * (p + 1)).factorial) = d.factorial := by
      have hfib_ab (ab : α × α) (hab : ab ∈ Pairs) :
          ((matchingsOn α (p + 1)).filter fun P => ({ab.1, ab.2} : Finset α) ∈ P).card *
            (2 ^ p * p.factorial * (d - 2 * (p + 1)).factorial) = (d - 2).factorial := by
        have hne : ab.1 ≠ ab.2 := (𝒜.mp hab).2
        let β := {x : α // x ≠ ab.1 ∧ x ≠ ab.2}
        have hβ_card : 𝒢 β = d - 2 := by
          have hsub : ({ab.1, ab.2} : Finset α).card = 2 := 𝓂 hne
          have heq : 𝒢 β = (𝒞 \ ({ab.1, ab.2} : Finset α)).card := by
            rw [𝓅]
            congr 1; ext x; simp [not_or]
          rw [heq, 𝔅, 𝔄, 𝒯, hsub]
        have hbij :
            ((matchingsOn α (p + 1)).filter fun P => ({ab.1, ab.2} : Finset α) ∈ P).card =
            (matchingsOn β p).card := by
          let lift (Q : Finset (Finset β)) : Finset (Finset α) :=
            insert {ab.1, ab.2} (Q.image fun e => e.image Subtype.val)
          refine (𝔓 (fun Q _ => lift Q) ?_ ?_ ?_).symm
          · intro Q hQ
            obtain ⟨hQc, hQ2, hQdisj⟩ := (𝒜.mp hQ).2
            have hnot : ({ab.1, ab.2} : Finset α) ∉ Q.image fun e => e.image Subtype.val := by
              intro hm
              obtain ⟨e, he, heq⟩ := 𝒣.mp hm
              have ha : ab.1 ∈ e.image Subtype.val := heq.symm ▸ 𝒳 ab.1 {ab.2}
              obtain ⟨x, _, hx⟩ := 𝒣.mp ha
              exact x.2.1 hx
            have hinj_img : 𝕅 (fun e : Finset β => e.image Subtype.val) Q := fun e₁ _ e₂ _ h => 𝔆 Subtype.val_injective h
            refine 𝒜.mpr ⟨𝒜.mpr ⟨𝒝 _, ?_, ?_, ?_⟩, 𝒳 _ _⟩
            · dsimp only [lift]
              rw [𝓰 hnot, 𝓴 hinj_img, hQc]
            · intro e he
              rcases 𝒥.mp he with rfl | he'
              · exact 𝓂 hne
              · obtain ⟨e', he'', rfl⟩ := 𝒣.mp he'
                rw [𝓃 _ Subtype.val_injective, hQ2 e' he'']
            · intro e₁ he₁ e₂ he₂ hne'
              dsimp only [𝒸]
              rw [𝒧]
              intro x hx₁ hx₂
              rcases 𝒥.mp he₁ with rfl | h1' <;> rcases 𝒥.mp he₂ with rfl | h2'
              · exact hne' rfl
              · obtain ⟨e₂', _, rfl⟩ := 𝒣.mp h2'
                obtain ⟨y, _, rfl⟩ := 𝒣.mp hx₂
                rcases 𝒥.mp hx₁ with h | h
                · exact y.2.1 h
                · exact y.2.2 (𝒠.mp h)
              · obtain ⟨e₁', _, rfl⟩ := 𝒣.mp h1'
                obtain ⟨y, _, rfl⟩ := 𝒣.mp hx₁
                rcases 𝒥.mp hx₂ with h | h
                · exact y.2.1 h
                · exact y.2.2 (𝒠.mp h)
              · obtain ⟨e₁', he₁', rfl⟩ := 𝒣.mp h1'
                obtain ⟨e₂', he₂', rfl⟩ := 𝒣.mp h2'
                obtain ⟨y₁, hy₁, rfl⟩ := 𝒣.mp hx₁
                obtain ⟨y₂, hy₂, hyeq⟩ := 𝒣.mp hx₂
                have hy : y₁ = y₂ := Subtype.ext hyeq.symm
                subst hy
                exact 𝒧.mp (hQdisj he₁' he₂' fun h => hne' (by rw [h])) hy₁ hy₂
          · intro Q₁ hQ₁ Q₂ hQ₂ heq
            have hnot (Q : Finset (Finset β)) : ({ab.1, ab.2} : Finset α) ∉ Q.image fun e => e.image Subtype.val := by
              intro hm; obtain ⟨e, _, heq'⟩ := 𝒣.mp hm
              have ha : ab.1 ∈ e.image Subtype.val := heq'.symm ▸ 𝒳 ab.1 {ab.2}
              obtain ⟨x, _, hx⟩ := 𝒣.mp ha; exact x.2.1 hx
            have her := congrArg (fun S => S.erase ({ab.1, ab.2} : Finset α)) heq
            simp only [lift, 𝕑 (hnot Q₁), 𝕑 (hnot Q₂)] at her
            ext e
            constructor
            · intro he
              have hm : e.image Subtype.val ∈ Q₂.image fun e' => e'.image Subtype.val :=
                her ▸ 𝒣.mpr ⟨e, he, rfl⟩
              obtain ⟨e', he', heq'⟩ := 𝒣.mp hm
              rwa [𝔆 Subtype.val_injective heq'] at he'
            · intro he
              have hm : e.image Subtype.val ∈ Q₁.image fun e' => e'.image Subtype.val :=
                her.symm ▸ 𝒣.mpr ⟨e, he, rfl⟩
              obtain ⟨e', he', heq'⟩ := 𝒣.mp hm
              rwa [𝔆 Subtype.val_injective heq'] at he'
          · intro P hP
            have hmem : ({ab.1, ab.2} : Finset α) ∈ P := (𝒜.mp hP).2
            obtain ⟨hPc, hP2, hPdisj⟩ := (𝒜.mp (𝒜.mp hP).1).2
            let P' := P.erase {ab.1, ab.2}
            let down (e : Finset α) : Finset β := 𝒞.filter fun x : β => x.1 ∈ e
            have hdown_img (e : Finset α) (he : e ∈ P') : (down e).image Subtype.val = e := by
              ext x
              simp only [𝒣, down, 𝒜, 𝒝, true_and, Subtype.exists]
              constructor
              · rintro ⟨y, _, hy, rfl⟩; exact hy
              · intro hx
                have hdisj := hPdisj (𝒭 he) hmem (𝔿 he)
                have hnotab : x ∉ ({ab.1, ab.2} : Finset α) := 𝒧.mp hdisj hx
                simp only [𝒥, 𝒠, not_or] at hnotab
                exact ⟨x, hnotab, hx, rfl⟩
            refine ⟨P'.image down, ?_, ?_⟩
            · refine 𝒜.mpr ⟨𝒝 _, ?_, ?_, ?_⟩
              · have hinj : 𝕅 down P' := fun e₁ he₁ e₂ he₂ h => by
                  rw [← hdown_img e₁ he₁, ← hdown_img e₂ he₂, h]
                rw [𝓴 hinj, 𝓼 hmem, hPc]; omega
              · intro e he
                obtain ⟨e', he', rfl⟩ := 𝒣.mp he
                have h1 := hdown_img e' he'
                rw [← 𝓃 (down e') Subtype.val_injective, h1]
                exact hP2 e' (𝒭 he')
              · intro e₁ he₁ e₂ he₂ hne'
                obtain ⟨e₁', he₁', rfl⟩ := 𝒣.mp he₁
                obtain ⟨e₂', he₂', rfl⟩ := 𝒣.mp he₂
                dsimp only [𝒸]; rw [𝒧]
                intro x hx₁ hx₂
                exact 𝒧.mp
                  (hPdisj (𝒭 he₁') (𝒭 he₂') fun h => hne' (by rw [h]))
                  (𝒜.mp hx₁).2 (𝒜.mp hx₂).2
            · dsimp only [lift]
              have himg_eq : (P'.image down).image (fun e => e.image Subtype.val) = P' := by
                ext e
                simp only [𝒣]
                constructor
                · rintro ⟨_, ⟨e', he', rfl⟩, rfl⟩; rwa [hdown_img e' he']
                · intro he; exact ⟨down e, ⟨e, he, rfl⟩, hdown_img e he⟩
              rw [himg_eq, 𝕐 hmem]
        rw [hbij]
        have hih := ih (α := β) (by rw [hβ_card]; omega)
        rw [hβ_card] at hih
        simpa [show d - 2 - 2 * p = d - 2 * (p + 1) by omega] using hih
      have hpart : Good = Pairs.biUnion fun ab =>
          ((matchingsOn α (p + 1)).filter fun P => ({ab.1, ab.2} : Finset α) ∈ P).image fun P => (P, ab) := by
        ext ⟨P, ab⟩
        simp only [Good, 𝒜, 𝒷, 𝒵, 𝒣,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hP, hab⟩, hmem⟩; exact ⟨ab, hab, P, ⟨hP, hmem⟩, rfl, rfl⟩
        · rintro ⟨ab', hab', P', ⟨hP', hmem'⟩, rfl, rfl⟩; exact ⟨⟨hP', hab'⟩, hmem'⟩
      have hPairs_card : Pairs.card = d * (d - 1) := by
        have hdiag : Pairs = 𝒞 \ (𝒞.image fun a : α => (a, a)) := by
          ext ⟨a, b⟩; simp [Pairs]
        rw [hdiag, 𝔅, 𝔄, 𝒯, 𝕕, 𝓃 _ (fun _ _ h => (Prod.mk.inj h).1), 𝒯]
        change d * d - d = d * (d - 1)
        cases d with
        | zero => simp
        | succ d' =>
          calc (d' + 1) * (d' + 1) - (d' + 1) = (d' + 1) * d' + (d' + 1) - (d' + 1) := by ring
            _ = (d' + 1) * d' := 𝔤 _ _
      rw [hpart, 𝒿, 𝓋]
      · have heach (ab : α × α) (hab : ab ∈ Pairs) :
            (((matchingsOn α (p + 1)).filter fun P => ({ab.1, ab.2} : Finset α) ∈ P).image fun P => (P, ab)).card *
              (2 ^ p * p.factorial * (d - 2 * (p + 1)).factorial) = (d - 2).factorial := by
          rw [𝓃 _ (fun _ _ h => (Prod.mk.inj h).1)]
          exact hfib_ab ab hab
        rw [𝒤 rfl heach, 𝒱, hPairs_card, smul_eq_mul]
        have hd2 : 2 ≤ d := by omega
        calc d * (d - 1) * (d - 2).factorial = d * ((d - 1) * (d - 2).factorial) := by ring
          _ = d * (d - 1).factorial := by
              rw [show d - 1 = (d - 2) + 1 by omega, 𝓐]
          _ = d.factorial := by
              rw [show d = (d - 1) + 1 by omega, 𝓐, 𝔤]
      · intro ab₁ _ ab₂ _ hne; dsimp only [𝒸]; rw [𝒧]
        intro x h1 h2
        obtain ⟨_, _, h1'⟩ := 𝒣.mp h1
        obtain ⟨_, _, h2'⟩ := 𝒣.mp h2
        exact hne ((Prod.mk.inj h1').2.trans (Prod.mk.inj h2').2.symm)
    rw [hcnt1] at hcnt2
    calc (matchingsOn α (p + 1)).card * (2 ^ (p + 1) * (p + 1).factorial * (d - 2 * (p + 1)).factorial)
        = (matchingsOn α (p + 1)).card * (2 * (p + 1)) * (2 ^ p * p.factorial * (d - 2 * (p + 1)).factorial) := by
            rw [pow_succ, 𝓐]; ring
      _ = d.factorial := hcnt2

/-- Factoring out the `p` common 2-cycles of a derangement triple `(π₁, π₂, π₃)` on `Fin d`
gives `n^{b₁ + b₂ + b₃} * CountNZ(π₁, π₂, π₃) ≤ n^{2d - t/18}` where `t = d - 2p`. -/
private lemma derangement_triple_bound {n d : ℕ} [NeZero n]
    {π₁ π₂ π₃ : Equiv.Perm (Fin d)}
    (hd₁ : ∀ i, π₁ i ≠ i) (hd₂ : ∀ i, π₂ i ≠ i) (hd₃ : ∀ i, π₃ i ≠ i) :
    let p := (commonPairs π₁ π₂ π₃).card
    let t := d - 2 * p
    ((n : ℝ) ^ ((permOrbits π₁).card + (permOrbits π₂).card + (permOrbits π₃).card)) *
      (((𝒞 : Finset (Fin d → {x : ZMod n // x ≠ 0})).filter
        (fun r : Fin d → {x : ZMod n // x ≠ 0} => PermOrth π₁ (fun i => (r i).1) ∧ PermOrth π₂ (fun i => (r i).1) ∧
          PermOrth π₃ (fun i => (r i).1))).card : ℝ) ≤
    (n : ℝ) ^ (2 * (d : ℝ) - (t : ℝ) / 18) := by
  classical
  intro p t
  let P := commonPairs π₁ π₂ π₃
  have hP_disj : (P : Set (Finset (Fin d))).PairwiseDisjoint id := by
    intro e₁ he₁ e₂ he₂ hne
    obtain ⟨i₁, j₁, hij₁, rfl, h1a, h1b, _, _, _, _⟩ := (𝒜.mp he₁).2
    obtain ⟨i₂, j₂, hij₂, rfl, h2a, h2b, _, _, _, _⟩ := (𝒜.mp he₂).2
    dsimp only [𝒸]; rw [𝒧]
    intro x hx₁ hx₂
    have hx₁' : x = i₁ ∨ x = j₁ := by simpa [𝒥, 𝒠] using hx₁
    have hx₂' : x = i₂ ∨ x = j₂ := by simpa [𝒥, 𝒠] using hx₂
    apply hne
    rcases hx₁' with rfl | rfl <;> rcases hx₂' with h | h
    · subst h; rw [← h1a, h2a]
    · subst h; rw [← h1a, h2b, 𝒹]
    · subst h; rw [← h1b, h2a, 𝒹]
    · subst h; rw [← h1b, h2b]
  have hP_card2 (e : Finset (Fin d)) (he : e ∈ P) : e.card = 2 := by
    obtain ⟨i, j, hij, rfl, _⟩ := (𝒜.mp he).2
    exact 𝓂 hij
  let U : Finset (Fin d) := P.biUnion id
  have hU_card : U.card = 2 * p := by
    rw [𝒿 hP_disj]
    simp_rw [id_eq]
    have : ∑ e ∈ P, e.card = ∑ _e ∈ P, 2 := 𝒤 rfl hP_card2
    rw [this, 𝒱, smul_eq_mul, mul_comm]
  have h2p_le : 2 * p ≤ d := by
    have := (𝔜 U).trans_eq (𝒦 d)
    omega
  let R : Finset (Fin d) := 𝒞 \ U
  have hR_card : R.card = t := by
    rw [𝔅, 𝔄, 𝒯, 𝒦, hU_card]
  -- Each `π_k` preserves `U` and `R`, and its orbits split into `P` plus the orbits on `R`
  have hP_orbits (π : Equiv.Perm (Fin d))
      (hπP : ∀ e ∈ P, ∃ i j : Fin d, i ≠ j ∧ e = {i, j} ∧ π i = j ∧ π j = i) :
      P ⊆ permOrbits π ∧ (∀ x ∈ R, π x ∈ R) := by
    constructor
    · intro e he
      obtain ⟨i, j, hij, rfl, h1, h2⟩ := hπP e he
      rw [mem_permOrbits_iff]
      refine ⟨i, ?_⟩
      ext k
      simp only [𝒥, 𝒠, 𝒜, 𝒝, true_and]
      constructor
      · rintro (rfl | rfl)
        · exact Equiv.Perm.SameCycle.refl π k
        · exact ⟨1, by simp [h1]⟩
      · rintro ⟨m, rfl⟩
        have hstep : ∀ z : ℤ, (π ^ z) i = i ∨ (π ^ z) i = j := fun z => by
          induction z using 𝓻 with
          | zero => left; simp
          | succ k ih =>
            rw [show (k : ℤ) + 1 = 1 + (k : ℤ) by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply]
            rcases ih with h | h
            · right; rw [h, h1]
            · left; rw [h, h2]
          | pred k ih =>
            have hi1 : π⁻¹ i = j := by rw [← h2]; simp
            have hj1 : π⁻¹ j = i := by rw [← h1]; simp
            rw [show -(k : ℤ) - 1 = (-1 : ℤ) + -(k : ℤ) by ring, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
            rcases ih with h | h
            · right; rw [h, hi1]
            · left; rw [h, hj1]
        exact hstep m
    · intro x hx
      have hx_notU : x ∉ U := (𝒽.mp hx).2
      refine 𝒽.mpr ⟨𝒝 _, fun hπU => hx_notU ?_⟩
      obtain ⟨e, heP, hπe⟩ := 𝒵.mp hπU
      obtain ⟨i, j, _, rfl, h1, h2⟩ := hπP e heP
      refine 𝒵.mpr ⟨{i, j}, heP, ?_⟩
      simp only [id_eq, 𝒥, 𝒠] at hπe ⊢
      rcases hπe with h | h
      · right; exact π.injective (h.trans h2.symm)
      · left; exact π.injective (h.trans h1.symm)
  have hP1 := hP_orbits π₁ fun e he => by obtain ⟨i, j, hij, rfl, h1, h2, _⟩ := (𝒜.mp he).2; exact ⟨i, j, hij, rfl, h1, h2⟩
  have hP2 := hP_orbits π₂ fun e he => by obtain ⟨i, j, hij, rfl, _, _, h1, h2, _⟩ := (𝒜.mp he).2; exact ⟨i, j, hij, rfl, h1, h2⟩
  have hP3 := hP_orbits π₃ fun e he => by obtain ⟨i, j, hij, rfl, _, _, _, _, h1, h2⟩ := (𝒜.mp he).2; exact ⟨i, j, hij, rfl, h1, h2⟩
  -- Restrict `π₁, π₂, π₃` to `Fin t` via an equivalence `eR : Fin t ≃ R`
  let eR : Fin t ≃ R := (𝔏 (by rw [𝓎, hR_card])).symm
  let restrictPerm (π : Equiv.Perm (Fin d)) (hR : ∀ x ∈ R, π x ∈ R) : Equiv.Perm (Fin t) :=
    have hinv : ∀ x ∈ R, π.symm x ∈ R := fun x hx => by
      by_contra hnot
      have hU : π.symm x ∈ U := by simpa [R] using hnot
      -- Since `π` maps `R` into `R` (finite), `π` is surjective on `R`, so `π⁻¹` maps `R` into `R`
      have hsurj : Set.SurjOn π (R : Set (Fin d)) (R : Set (Fin d)) := 𝖌 π (fun a ha => hR a ha) (fun a _ b _ h => π.injective h) le_rfl
      obtain ⟨y, hyR, hyx⟩ := hsurj hx
      have : π.symm x = y := π.injective (by simpa using hyx.symm)
      exact hnot (this ▸ hyR)
    { toFun := fun i => eR.symm ⟨π (eR i).1, hR _ (eR i).2⟩
      invFun := fun i => eR.symm ⟨π.symm (eR i).1, hinv _ (eR i).2⟩
      left_inv := fun i => by simp
      right_inv := fun i => by simp }
  let σ₁ := restrictPerm π₁ hP1.2
  let σ₂ := restrictPerm π₂ hP2.2
  let σ₃ := restrictPerm π₃ hP3.2
  have hσ_der (π : Equiv.Perm (Fin d)) (hd : ∀ x, π x ≠ x) (hR : ∀ x ∈ R, π x ∈ R) :
      ∀ i : Fin t, restrictPerm π hR i ≠ i := by
    intro i h
    have h1 := congrArg (fun k => (eR k).1) h
    simp only [restrictPerm, Equiv.coe_fn_mk, Equiv.apply_symm_apply] at h1
    exact hd (eR i).1 h1
  have hσ_nc : NoCommonPair σ₁ σ₂ σ₃ := by
    intro i ⟨h1, h2, h3, h4, h5, h6⟩
    let a := (eR i).1
    let b := (eR (σ₁ i)).1
    have hab : a ≠ b := fun h => h1 (eR.injective (Subtype.ext h.symm))
    have haR : a ∈ R := (eR i).2
    have hmemP : ({a, b} : Finset (Fin d)) ∈ P := by
      refine 𝒜.mpr ⟨𝒝 _, a, b, hab, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change π₁ (eR i).1 = (eR (σ₁ i)).1; simp [σ₁, restrictPerm]
      · have := congrArg (fun k => (eR k).1) h2; change π₁ (eR (σ₁ i)).1 = (eR i).1; simpa [σ₁, restrictPerm] using this
      · have := congrArg (fun k => (eR k).1) h3; change π₂ (eR i).1 = (eR (σ₁ i)).1; simpa [σ₂, restrictPerm] using this
      · have := congrArg (fun k => (eR k).1) h4; change π₂ (eR (σ₁ i)).1 = (eR i).1; simpa [σ₂, restrictPerm] using this
      · have := congrArg (fun k => (eR k).1) h5; change π₃ (eR i).1 = (eR (σ₁ i)).1; simpa [σ₃, restrictPerm] using this
      · have := congrArg (fun k => (eR k).1) h6; change π₃ (eR (σ₁ i)).1 = (eR i).1; simpa [σ₃, restrictPerm] using this
    exact (𝒽.mp haR).2 (𝒵.mpr ⟨{a, b}, hmemP, 𝒳 a {b}⟩)
  -- Helper: `(eR ((restrictPerm π hR ^ m) i)).1 = (π ^ m) (eR i).1`
  have hpow_restrict (π : Equiv.Perm (Fin d)) (hR : ∀ x ∈ R, π x ∈ R) (m : ℤ) (i : Fin t) :
      (eR (((restrictPerm π hR) ^ m) i)).1 = (π ^ m) (eR i).1 := by
    induction m using 𝓻 with
    | zero => simp
    | succ k ih =>
      rw [show (k : ℤ) + 1 = 1 + (k : ℤ) by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply,
        zpow_add, zpow_one, Equiv.Perm.mul_apply]
      have h1 : (eR ((restrictPerm π hR) (((restrictPerm π hR) ^ (k : ℤ)) i))).1 =
          π (eR (((restrictPerm π hR) ^ (k : ℤ)) i)).1 := by simp [restrictPerm]
      rw [h1, ih]
    | pred k ih =>
      rw [show -(k : ℤ) - 1 = (-1 : ℤ) + -(k : ℤ) by ring, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
        zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      have h1 : (eR ((restrictPerm π hR)⁻¹ (((restrictPerm π hR) ^ (-(k : ℤ))) i))).1 =
          π⁻¹ (eR (((restrictPerm π hR) ^ (-(k : ℤ))) i)).1 := by
        change (eR ((restrictPerm π hR).symm _)).1 = π.symm _
        simp [restrictPerm]
      rw [h1, ih]
  -- Orbit count relation: `(permOrbits π).card = p + (permOrbits σ).card`
  have horb_card (π : Equiv.Perm (Fin d)) (hPsub : P ⊆ permOrbits π) (hR : ∀ x ∈ R, π x ∈ R) :
      (permOrbits π).card = p + (permOrbits (restrictPerm π hR)).card := by
    have hsc_iff (i j : Fin t) :
        (restrictPerm π hR).SameCycle i j ↔ π.SameCycle (eR i).1 (eR j).1 := by
      constructor
      · rintro ⟨m, rfl⟩; exact ⟨m, (hpow_restrict π hR m i).symm⟩
      · rintro ⟨m, hm⟩; exact ⟨m, eR.injective (Subtype.ext ((hpow_restrict π hR m i).trans hm))⟩
    have hpowR_mem (x : Fin d) (hxR : x ∈ R) (m : ℤ) : (π ^ m) x ∈ R := by
      have h1 := hpow_restrict π hR m (eR.symm ⟨x, hxR⟩)
      simp only [Equiv.apply_symm_apply] at h1
      rw [← h1]
      exact (eR (((restrictPerm π hR) ^ m) (eR.symm ⟨x, hxR⟩))).2
    have hsdiff : ((permOrbits π) \ P).card = (permOrbits (restrictPerm π hR)).card := by
      refine (𝔓 (fun O _ => O.image fun i => (eR i).1) ?_ ?_ ?_).symm
      · intro O hO
        obtain ⟨i, rfl⟩ := (mem_permOrbits_iff _ O).mp hO
        refine 𝒽.mpr ⟨?_, ?_⟩
        · rw [mem_permOrbits_iff]
          refine ⟨(eR i).1, ?_⟩
          ext x
          simp only [𝒣, 𝒜, 𝒝, true_and]
          constructor
          · rintro ⟨j, hsc, rfl⟩; exact (hsc_iff i j).mp hsc
          · intro hsc
            have hxR : x ∈ R := by obtain ⟨m, rfl⟩ := hsc; exact hpowR_mem (eR i).1 (eR i).2 m
            exact ⟨eR.symm ⟨x, hxR⟩, (hsc_iff i _).mpr (by simpa using hsc), by simp⟩
        · intro hmemP
          have h1 : (eR i).1 ∈ U := 𝒵.mpr ⟨_, hmemP,
            𝒣.mpr ⟨i, 𝒜.mpr ⟨𝒝 i, Equiv.Perm.SameCycle.refl _ i⟩, rfl⟩⟩
          exact (𝒽.mp (eR i).2).2 h1
      · intro O₁ _ O₂ _ heq
        exact 𝔆 (fun a b h => eR.injective (Subtype.ext h)) heq
      · intro O hO
        have hO_orb := (𝒽.mp hO).1
        have hO_notP := (𝒽.mp hO).2
        obtain ⟨x, hxO⟩ := permOrbits_nonempty π hO_orb
        have hxR : x ∈ R := by
          refine 𝒽.mpr ⟨𝒝 x, fun hxU => hO_notP ?_⟩
          obtain ⟨e, heP, hxe⟩ := 𝒵.mp hxU
          have hdisj := permOrbits_disjoint π hO_orb (hPsub heP)
          by_cases hOe : O = e
          · exact hOe ▸ heP
          · exact absurd hxe (𝒧.mp (hdisj hOe) hxO)
        let i := eR.symm ⟨x, hxR⟩
        refine ⟨𝒞.filter fun j => (restrictPerm π hR).SameCycle i j,
          (mem_permOrbits_iff _ _).mpr ⟨i, rfl⟩, ?_⟩
        obtain ⟨x₀, hx₀⟩ := (mem_permOrbits_iff π O).mp hO_orb
        rw [hx₀] at hxO ⊢
        have hsc0 : π.SameCycle x₀ x := (𝒜.mp hxO).2
        ext y
        simp only [𝒣, 𝒜, 𝒝, true_and]
        constructor
        · rintro ⟨j, hsc, rfl⟩
          exact hsc0.trans (by simpa [i] using (hsc_iff i j).mp hsc)
        · intro hscy
          have hxy : π.SameCycle x y := hsc0.symm.trans hscy
          have hyR : y ∈ R := by obtain ⟨m, rfl⟩ := hxy; exact hpowR_mem x hxR m
          exact ⟨eR.symm ⟨y, hyR⟩, (hsc_iff i _).mpr (by simpa [i] using hxy), by simp⟩
    have hcard_eq := 𝔞 hPsub
    have hP_card_eq : P.card = p := rfl
    omega
  -- Count bound: `CountNZ d ≤ (n - 1)^p * Count_all(σ₁, σ₂, σ₃)`
  have hcount_split :
      ((𝒞 : Finset (Fin d → {x : ZMod n // x ≠ 0})).filter
        (fun r => PermOrth π₁ (fun i => (r i).1) ∧ PermOrth π₂ (fun i => (r i).1) ∧
          PermOrth π₃ (fun i => (r i).1))).card ≤
      (n - 1) ^ p *
        ((𝒞 : Finset (Fin t → ZMod n)).filter
          (fun r => PermOrth σ₁ r ∧ PermOrth σ₂ r ∧ PermOrth σ₃ r)).card := by
    let repP (e : P) : Fin d := (𝒼.mp (by rw [hP_card2 e.1 e.2]; decide)).choose
    have hrepP_mem (e : P) : repP e ∈ e.1 := (𝒼.mp (by rw [hP_card2 e.1 e.2]; decide)).choose_spec
    let SolR := (𝒞 : Finset (Fin t → ZMod n)).filter fun r => PermOrth σ₁ r ∧ PermOrth σ₂ r ∧ PermOrth σ₃ r
    have hcard_prod : ((𝒞 : Finset (P → {x : ZMod n // x ≠ 0})) ×ˢ SolR).card =
        (n - 1) ^ p * SolR.card := by
      rw [𝔛, 𝒯, 𝕡, 𝓎, 𝓒, 𝓠, 𝔐]
    rw [← hcard_prod]
    have horb_lift (π : Equiv.Perm (Fin d)) (hR : ∀ x ∈ R, π x ∈ R) (i : Fin t) :
        (𝒞.filter fun j => (restrictPerm π hR).SameCycle i j).image (fun j => (eR j).1) ∈ permOrbits π := by
      rw [mem_permOrbits_iff]
      refine ⟨(eR i).1, ?_⟩
      ext x
      simp only [𝒣, 𝒜, 𝒝, true_and]
      constructor
      · rintro ⟨j, ⟨m, rfl⟩, rfl⟩
        exact ⟨m, (hpow_restrict π hR m i).symm⟩
      · rintro ⟨m, hm⟩
        exact ⟨((restrictPerm π hR) ^ m) i, ⟨m, rfl⟩, (hpow_restrict π hR m i).trans hm⟩
    refine 𝓜
      (fun r => (fun e : P => r (repP e), fun i : Fin t => (r (eR i).1).1)) ?_ ?_
    · intro r hr
      simp only [𝓚] at hr
      obtain ⟨h1, h2, h3⟩ := (𝒜.mp hr).2
      refine 𝒷.mpr ⟨𝒝 _, 𝒜.mpr ⟨𝒝 _, ?_, ?_, ?_⟩⟩
      · intro O hO
        obtain ⟨i, rfl⟩ := (mem_permOrbits_iff σ₁ O).mp hO
        have hsum := h1 _ (horb_lift π₁ hP1.2 i)
        rwa [𝔭 (fun a _ b _ h => eR.injective (Subtype.ext h))] at hsum
      · intro O hO
        obtain ⟨i, rfl⟩ := (mem_permOrbits_iff σ₂ O).mp hO
        have hsum := h2 _ (horb_lift π₂ hP2.2 i)
        rwa [𝔭 (fun a _ b _ h => eR.injective (Subtype.ext h))] at hsum
      · intro O hO
        obtain ⟨i, rfl⟩ := (mem_permOrbits_iff σ₃ O).mp hO
        have hsum := h3 _ (horb_lift π₃ hP3.2 i)
        rwa [𝔭 (fun a _ b _ h => eR.injective (Subtype.ext h))] at hsum
    · intro r₁ hr₁ r₂ hr₂ heq
      simp only [𝓚] at hr₁ hr₂
      have heq1 := (Prod.mk.inj heq).1
      have heq2 := (Prod.mk.inj heq).2
      ext x
      by_cases hxU : x ∈ U
      · obtain ⟨e, heP, hxe⟩ := 𝒵.mp hxU
        obtain ⟨a, b, hab, rfl, _⟩ := (𝒜.mp heP).2
        have hsum₁ := (𝒜.mp hr₁).2.1 {a, b} (hP1.1 heP)
        have hsum₂ := (𝒜.mp hr₂).2.1 {a, b} (hP1.1 heP)
        rw [𝔳 hab] at hsum₁ hsum₂
        have hrep := hrepP_mem ⟨{a, b}, heP⟩
        have hreq := congrArg Subtype.val (congrFun heq1 ⟨{a, b}, heP⟩)
        have hxe' : x = a ∨ x = b := by simpa [𝒥, 𝒠] using hxe
        have hrep' : repP ⟨{a, b}, heP⟩ = a ∨ repP ⟨{a, b}, heP⟩ = b := by
          simpa [𝒥, 𝒠] using hrep
        rcases hrep' with hr | hr <;> rw [hr] at hreq <;> rcases hxe' with rfl | rfl
        · exact hreq
        · linear_combination hsum₁ - hsum₂ - hreq
        · linear_combination hsum₁ - hsum₂ - hreq
        · exact hreq
      · have hxR : x ∈ R := 𝒽.mpr ⟨𝒝 x, hxU⟩
        have h1 := congrFun heq2 (eR.symm ⟨x, hxR⟩)
        simpa using h1
  -- Combine with `triple_orth_count_mul_pow_le` on `Fin t`
  have htb := triple_orth_count_mul_pow_le (n := n) (hσ_der π₁ hd₁ hP1.2)
    (hσ_der π₂ hd₂ hP2.2) (hσ_der π₃ hd₃ hP3.2) hσ_nc
  have hb1 := horb_card π₁ hP1.1 hP1.2
  have hb2 := horb_card π₂ hP2.1 hP2.2
  have hb3 := horb_card π₃ hP3.1 hP3.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast 𝕤 n 1
  calc ((n : ℝ) ^ ((permOrbits π₁).card + (permOrbits π₂).card + (permOrbits π₃).card)) *
        (((𝒞           : Finset (Fin d → {x : ZMod n // x ≠ 0})).filter
          (fun r => PermOrth π₁ (fun i => (r i).1) ∧ PermOrth π₂ (fun i => (r i).1) ∧
            PermOrth π₃ (fun i => (r i).1))).card : ℝ)
      ≤ ((n : ℝ) ^ (3 * p) * (n : ℝ) ^ ((permOrbits σ₁).card + (permOrbits σ₂).card + (permOrbits σ₃).card)) *
        (((n - 1 : ℕ) : ℝ) ^ p *
          (((𝒞 : Finset (Fin t → ZMod n)).filter
            (fun r => PermOrth σ₁ r ∧ PermOrth σ₂ r ∧ PermOrth σ₃ r)).card : ℝ)) := by
          rw [hb1, hb2, hb3, show p + (permOrbits σ₁).card + (p + (permOrbits σ₂).card) + (p + (permOrbits σ₃).card) =
            3 * p + ((permOrbits σ₁).card + (permOrbits σ₂).card + (permOrbits σ₃).card) by omega, pow_add]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcount_split) (by positivity)
    _ = ((n : ℝ) ^ (3 * p) * ((n - 1 : ℕ) : ℝ) ^ p) *
        ((n : ℝ) ^ ((permOrbits σ₁).card + (permOrbits σ₂).card + (permOrbits σ₃).card) *
          (((𝒞 : Finset (Fin t → ZMod n)).filter
            (fun r => PermOrth σ₁ r ∧ PermOrth σ₂ r ∧ PermOrth σ₃ r)).card : ℝ)) := by ring
    _ ≤ ((n : ℝ) ^ (3 * p) * (n : ℝ) ^ p) * (n : ℝ) ^ (2 * (t : ℝ) - (t : ℝ) / 18) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (𝔂 _) hn1_le p) (by positivity))
            htb (by positivity) (by positivity)
    _ = (n : ℝ) ^ (4 * (p : ℝ)) * (n : ℝ) ^ (2 * (t : ℝ) - (t : ℝ) / 18) := by
          rw [← pow_add, show 3 * p + p = 4 * p by omega, ← 𝓩]; push_cast; rfl
    _ = (n : ℝ) ^ (2 * (d : ℝ) - (t : ℝ) / 18) := by
          rw [← 𝕮 hn_pos]
          congr 1
          have hd_eq : (d : ℝ) = 2 * (p : ℝ) + (t : ℝ) := by exact_mod_cast (show d = 2 * p + t by omega)
          linarith

/- ### Section 5: Exact `t = 0` matching involution, `t > 0` error bound, and major-arc convergence -/

private lemma exists_partner_of_matching {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (P : Finset (Finset α)) (hP : P ∈ matchingsOn α m) (hm : 2 * m = 𝒢 α) (x : α) :
    ∃ y : α, y ≠ x ∧ ({x, y} : Finset α) ∈ P := by
  classical
  have hPcard : P.card = m := (𝒜.mp hP).2.1
  have hP2 : ∀ e ∈ P, e.card = 2 := (𝒜.mp hP).2.2.1
  have hPdisj : (P : Set (Finset α)).PairwiseDisjoint id := (𝒜.mp hP).2.2.2
  have hbiU : P.biUnion id = 𝒞 := by
    apply ĉ
    rw [𝒿 hPdisj]
    simp_rw [id_eq]
    rw [𝒤 rfl fun e he => hP2 e he, 𝒱, hPcard, smul_eq_mul, mul_comm, hm]
  have hx : x ∈ P.biUnion id := hbiU ▸ 𝒝 x
  obtain ⟨e, heP, hxe⟩ := 𝒵.mp hx
  obtain ⟨a, b, hab, rfl⟩ := 𝓙.mp (hP2 e heP)
  rcases 𝒥.mp hxe with rfl | hxb
  · exact ⟨b, hab.symm, heP⟩
  · rw [𝒠.mp hxb]
    exact ⟨a, hab, by rwa [𝒹]⟩

/-- Given a perfect matching `P ∈ matchingsOn α m` with `2 * m = Fintype.card α`, construct the
unique fixed-point-free involution whose 2-cycles are the pairs in `P`. -/
private noncomputable def invOfMatching {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (P : Finset (Finset α)) (hP : P ∈ matchingsOn α m) (hm : 2 * m = 𝒢 α) :
    Equiv.Perm α :=
  let f : α → α := fun x => (exists_partner_of_matching P hP hm x).choose
  have hf_inv : ∀ x : α, f (f x) = x := fun x => by
    have hPdisj : (P : Set (Finset α)).PairwiseDisjoint id := (𝒜.mp hP).2.2.2
    have h1 := (exists_partner_of_matching P hP hm x).choose_spec
    have h2 := (exists_partner_of_matching P hP hm (f x)).choose_spec
    have heq : ({f x, f (f x)} : Finset α) = {f x, x} := by
      by_contra hne
      exact 𝒧.mp (hPdisj h2.2 (by rw [𝒹]; exact h1.2) hne)
        (𝒳 _ _) (𝒳 _ _)
    have hmem : f (f x) ∈ ({f x, x} : Finset α) :=
      heq ▸ 𝓌 (𝓔 _)
    simp only [𝒥, 𝒠] at hmem
    exact hmem.resolve_left h2.1
  ⟨f, f, hf_inv, hf_inv⟩

private lemma invOfMatching_pair_mem {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (P : Finset (Finset α)) (hP : P ∈ matchingsOn α m) (hm : 2 * m = 𝒢 α) (x : α) :
    invOfMatching P hP hm x ≠ x ∧ ({x, invOfMatching P hP hm x} : Finset α) ∈ P :=
  (exists_partner_of_matching P hP hm x).choose_spec

private lemma invOfMatching_invol {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (P : Finset (Finset α)) (hP : P ∈ matchingsOn α m) (hm : 2 * m = 𝒢 α) (x : α) :
    invOfMatching P hP hm (invOfMatching P hP hm x) = x :=
  (invOfMatching P hP hm).symm_apply_apply x

private lemma invOfMatching_apply_of_pair {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (P : Finset (Finset α)) (hP : P ∈ matchingsOn α m) (hm : 2 * m = 𝒢 α)
    {a b : α} (hab : a ≠ b) (hmem : ({a, b} : Finset α) ∈ P) :
    invOfMatching P hP hm a = b := by
  have hPdisj : (P : Set (Finset α)).PairwiseDisjoint id := (𝒜.mp hP).2.2.2
  have ⟨hne, hpair⟩ := invOfMatching_pair_mem P hP hm a
  have heq : ({a, invOfMatching P hP hm a} : Finset α) = {a, b} := by
    by_contra h
    exact 𝒧.mp (hPdisj hpair hmem h)
      (𝒳 a _) (𝒳 a _)
  have h1 : invOfMatching P hP hm a ∈ ({a, b} : Finset α) :=
    heq ▸ 𝓌 (𝓔 _)
  simp only [𝒥, 𝒠] at h1
  exact h1.resolve_left hne

private lemma permOrbits_invOfMatching {m : ℕ} (P : Finset (Finset (Fin (2 * m))))
    (hP : P ∈ matchingsOn (Fin (2 * m)) m) :
    permOrbits (invOfMatching P hP (𝒦 (2 * m)).symm) = P := by
  classical
  let π := invOfMatching P hP (𝒦 (2 * m)).symm
  have hP2 : ∀ e ∈ P, e.card = 2 := (𝒜.mp hP).2.2.1
  have hpow (x : Fin (2 * m)) (k : ℤ) : (π ^ k) x = x ∨ (π ^ k) x = π x := by
    induction k using 𝓻 with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [show (k : ℤ) + 1 = 1 + (k : ℤ) by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      rcases ih with h | h
      · exact Or.inr (by rw [h])
      · exact Or.inl (by rw [h]; exact invOfMatching_invol P hP _ x)
    | pred k ih =>
      have hinv : π⁻¹ = π := by
        apply Equiv.ext; intro y
        exact π.symm_apply_eq.mpr (invOfMatching_invol P hP _ y).symm
      rw [show -(k : ℤ) - 1 = (-1 : ℤ) + -(k : ℤ) by ring, zpow_add, zpow_neg_one, hinv, Equiv.Perm.mul_apply]
      rcases ih with h | h
      · exact Or.inr (by rw [h])
      · exact Or.inl (by rw [h]; exact invOfMatching_invol P hP _ x)
  have horb (x : Fin (2 * m)) :
      (𝒞.filter fun y => π.SameCycle x y) = {x, π x} := by
    ext y
    simp only [𝒜, 𝒝, true_and, 𝒥, 𝒠]
    constructor
    · rintro ⟨k, rfl⟩; exact hpow x k
    · rintro (rfl | rfl)
      · exact Equiv.Perm.SameCycle.refl π y
      · exact ⟨1, by simp⟩
  ext e
  constructor
  · intro he
    obtain ⟨x, rfl⟩ := (mem_permOrbits_iff π e).mp he
    rw [horb x]
    exact (invOfMatching_pair_mem P hP _ x).2
  · intro he
    obtain ⟨a, b, hab, rfl⟩ := 𝓙.mp (hP2 e he)
    have hπa : π a = b := invOfMatching_apply_of_pair P hP _ hab he
    rw [mem_permOrbits_iff]
    exact ⟨a, by rw [horb a, hπa]⟩

private lemma sign_invOfMatching {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ {m : ℕ} (P : Finset (Finset α)) (hP : P ∈ matchingsOn α m) (hm : 2 * m = 𝒢 α),
      Equiv.Perm.sign (invOfMatching P hP hm) = (-1 : ℤˣ) ^ m := by
  intro m
  induction m generalizing α with
  | zero =>
    intro P hP hm
    have hcard0 : 𝒢 α = 0 := by omega
    haveI : IsEmpty α := 𝔵.mp hcard0
    have heq : invOfMatching P hP hm = 1 := by ext x; exact IsEmpty.elim ‹IsEmpty α› x
    rw [heq, map_one, pow_zero]
  | succ m ih =>
    intro P hP hm
    classical
    obtain ⟨hPc, hP2, hPdisj⟩ := (𝒜.mp hP).2
    have hPne : P.Nonempty := 𝒼.mp (by omega)
    obtain ⟨e₀, he₀P⟩ := hPne
    obtain ⟨a, b, hab, rfl⟩ := 𝓙.mp (hP2 e₀ he₀P)
    let β := {x : α // x ≠ a ∧ x ≠ b}
    have hβ_card : 𝒢 β = 𝒢 α - 2 := by
      have heq : 𝒢 β = (𝒞 \ ({a, b} : Finset α)).card := by
        rw [𝓅]; congr 1; ext x; simp [not_or]
      rw [heq, 𝔅, 𝔄, 𝒯, 𝓂 hab]
    let P' := P.erase {a, b}
    let down (e : Finset α) : Finset β := 𝒞.filter fun x : β => x.1 ∈ e
    have hdown_img (e : Finset α) (he : e ∈ P') : (down e).image Subtype.val = e := by
      ext x
      simp only [𝒣, down, 𝒜, 𝒝, true_and, Subtype.exists]
      constructor
      · rintro ⟨y, _, hy, rfl⟩; exact hy
      · intro hx
        have hdisj := hPdisj (𝒭 he) he₀P (𝔿 he)
        have hnotab : x ∉ ({a, b} : Finset α) := 𝒧.mp hdisj hx
        simp only [𝒥, 𝒠, not_or] at hnotab
        exact ⟨x, hnotab, hx, rfl⟩
    let Q : Finset (Finset β) := P'.image down
    have hQ : Q ∈ matchingsOn β m := by
      refine 𝒜.mpr ⟨𝒝 _, ?_, ?_, ?_⟩
      · have hinj : 𝕅 down P' := fun e₁ he₁ e₂ he₂ h => by
          rw [← hdown_img e₁ he₁, ← hdown_img e₂ he₂, h]
        rw [𝓴 hinj, 𝓼 he₀P, hPc]; omega
      · intro e he
        obtain ⟨e', he', rfl⟩ := 𝒣.mp he
        rw [← 𝓃 (down e') Subtype.val_injective, hdown_img e' he']
        exact hP2 e' (𝒭 he')
      · intro e₁ he₁ e₂ he₂ hne'
        obtain ⟨e₁', he₁', rfl⟩ := 𝒣.mp he₁
        obtain ⟨e₂', he₂', rfl⟩ := 𝒣.mp he₂
        dsimp only [𝒸]; rw [𝒧]
        intro x hx₁ hx₂
        exact 𝒧.mp
          (hPdisj (𝒭 he₁') (𝒭 he₂') fun h => hne' (by rw [h]))
          (𝒜.mp hx₁).2 (𝒜.mp hx₂).2
    have hm' : 2 * m = 𝒢 β := by omega
    let τ := invOfMatching Q hQ hm'
    let π := invOfMatching P hP hm
    -- Lift `τ` to `Equiv.Perm α` fixing `a, b`, so `π = Equiv.swap a b * τ_lift`
    let τ_lift : Equiv.Perm α :=
      { toFun := fun x => if hx : x ≠ a ∧ x ≠ b then (τ ⟨x, hx⟩).1 else x
        invFun := fun x => if hx : x ≠ a ∧ x ≠ b then (τ.symm ⟨x, hx⟩).1 else x
        left_inv := fun x => by
          dsimp only
          by_cases hx : x ≠ a ∧ x ≠ b
          · rw [dif_pos hx]
            have h2 : (τ ⟨x, hx⟩).1 ≠ a ∧ (τ ⟨x, hx⟩).1 ≠ b := (τ ⟨x, hx⟩).2
            rw [dif_pos h2]
            exact congrArg Subtype.val (τ.symm_apply_apply ⟨x, hx⟩)
          · rw [dif_neg hx, dif_neg hx]
        right_inv := fun x => by
          dsimp only
          by_cases hx : x ≠ a ∧ x ≠ b
          · rw [dif_pos hx]
            have h2 : (τ.symm ⟨x, hx⟩).1 ≠ a ∧ (τ.symm ⟨x, hx⟩).1 ≠ b := (τ.symm ⟨x, hx⟩).2
            rw [dif_pos h2]
            exact congrArg Subtype.val (τ.apply_symm_apply ⟨x, hx⟩)
          · rw [dif_neg hx, dif_neg hx] }
    have hπ_eq : π = Equiv.swap a b * τ_lift := by
      apply Equiv.ext; intro x
      rw [Equiv.Perm.mul_apply]
      by_cases hxa : x = a
      · rw [hxa]
        have hnot : ¬ (a ≠ a ∧ a ≠ b) := fun h => h.1 rfl
        change π a = Equiv.swap a b (if hx : a ≠ a ∧ a ≠ b then (τ ⟨a, hx⟩).1 else a)
        rw [dif_neg hnot, Equiv.swap_apply_left]
        exact invOfMatching_apply_of_pair P hP hm hab he₀P
      · by_cases hxb : x = b
        · rw [hxb]
          have hnot : ¬ (b ≠ a ∧ b ≠ b) := fun h => h.2 rfl
          change π b = Equiv.swap a b (if hx : b ≠ a ∧ b ≠ b then (τ ⟨b, hx⟩).1 else b)
          rw [dif_neg hnot, Equiv.swap_apply_right]
          exact invOfMatching_apply_of_pair P hP hm hab.symm (by rwa [𝒹])
        · have hx : x ≠ a ∧ x ≠ b := ⟨hxa, hxb⟩
          change π x = Equiv.swap a b (if hx' : x ≠ a ∧ x ≠ b then (τ ⟨x, hx'⟩).1 else x)
          rw [dif_pos hx]
          have h2 := (τ ⟨x, hx⟩).2
          rw [Equiv.swap_apply_of_ne_of_ne h2.1 h2.2]
          have ⟨hne, hmemQ⟩ := invOfMatching_pair_mem Q hQ hm' ⟨x, hx⟩
          obtain ⟨e', he'P', hdown_eq⟩ := 𝒣.mp hmemQ
          have himg : ({x, (τ ⟨x, hx⟩).1} : Finset α) = e' := by
            rw [← hdown_img e' he'P', hdown_eq]
            simp [ă]; rfl
          have hmemP : ({x, (τ ⟨x, hx⟩).1} : Finset α) ∈ P := himg ▸ 𝒭 he'P'
          exact invOfMatching_apply_of_pair P hP hm (fun h => hne (Subtype.ext h.symm)) hmemP
    have hsign_lift : Equiv.Perm.sign τ_lift = Equiv.Perm.sign τ := by
      have heq_of : τ_lift = Equiv.Perm.ofSubtype τ := by
        apply Equiv.ext; intro x
        by_cases hx : x ≠ a ∧ x ≠ b
        · change (if hx' : x ≠ a ∧ x ≠ b then (τ ⟨x, hx'⟩).1 else x) = Equiv.Perm.ofSubtype τ x
          rw [dif_pos hx, Equiv.Perm.ofSubtype_apply_of_mem τ hx]
        · change (if hx' : x ≠ a ∧ x ≠ b then (τ ⟨x, hx'⟩).1 else x) = Equiv.Perm.ofSubtype τ x
          rw [dif_neg hx, Equiv.Perm.ofSubtype_apply_of_not_mem τ hx]
      rw [heq_of, Equiv.Perm.sign_ofSubtype]
    change Equiv.Perm.sign π = (-1 : ℤˣ) ^ (m + 1)
    rw [hπ_eq, map_mul, Equiv.Perm.sign_swap hab, hsign_lift, ih Q hQ hm', pow_succ']

private lemma commonPairs_invOfMatching {m : ℕ} (P : Finset (Finset (Fin (2 * m))))
    (hP : P ∈ matchingsOn (Fin (2 * m)) m) :
    let π := invOfMatching P hP (𝒦 (2 * m)).symm
    commonPairs π π π = P := by
  classical
  intro π
  have hP2 : ∀ e ∈ P, e.card = 2 := (𝒜.mp hP).2.2.1
  ext e
  simp only [commonPairs, 𝒜, 𝒝, true_and]
  constructor
  · rintro ⟨i, j, hij, rfl, h1, _, _, _, _, _⟩
    rw [← h1]
    exact (invOfMatching_pair_mem P hP _ i).2
  · intro he
    obtain ⟨a, b, hab, rfl⟩ := 𝓙.mp (hP2 e he)
    have h1 := invOfMatching_apply_of_pair P hP (𝒦 (2 * m)).symm hab he
    have h2 := invOfMatching_apply_of_pair P hP (𝒦 (2 * m)).symm hab.symm (by rwa [𝒹])
    exact ⟨a, b, hab, rfl, h1, h2, h1, h2, h1, h2⟩

private lemma eq_invOfMatching_of_commonPairs {m : ℕ}
    {π₁ π₂ π₃ : Equiv.Perm (Fin (2 * m))} {P : Finset (Finset (Fin (2 * m)))}
    (hP : P ∈ matchingsOn (Fin (2 * m)) m) (hcp : commonPairs π₁ π₂ π₃ = P) :
    π₁ = invOfMatching P hP (𝒦 (2 * m)).symm ∧
    π₂ = invOfMatching P hP (𝒦 (2 * m)).symm ∧
    π₃ = invOfMatching P hP (𝒦 (2 * m)).symm := by
  classical
  let π₀ := invOfMatching P hP (𝒦 (2 * m)).symm
  have hmatch (x : Fin (2 * m)) : π₁ x = π₀ x ∧ π₂ x = π₀ x ∧ π₃ x = π₀ x := by
    have ⟨hne, hmem⟩ := invOfMatching_pair_mem P hP (𝒦 (2 * m)).symm x
    have hmem_cp : ({x, π₀ x} : Finset (Fin (2 * m))) ∈ commonPairs π₁ π₂ π₃ := hcp ▸ hmem
    obtain ⟨a, b, hab, hpair, h1a, h1b, h2a, h2b, h3a, h3b⟩ := (𝒜.mp hmem_cp).2
    have hx : x ∈ ({a, b} : Finset (Fin (2 * m))) := hpair ▸ 𝒳 x {π₀ x}
    have hy : π₀ x ∈ ({a, b} : Finset (Fin (2 * m))) :=
      hpair ▸ 𝓌 (𝓔 (π₀ x))
    simp only [𝒥, 𝒠] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with hy | hy
    · exact absurd hy hne
    · rw [hy]; exact ⟨h1a, h2a, h3a⟩
    · rw [hy]; exact ⟨h1b, h2b, h3b⟩
    · exact absurd hy hne
  exact ⟨Equiv.ext fun x => (hmatch x).1, Equiv.ext fun x => (hmatch x).2.1,
    Equiv.ext fun x => (hmatch x).2.2⟩

private lemma countNZ_invOfMatching {n m : ℕ} [NeZero n] (P : Finset (Finset (Fin (2 * m))))
    (hP : P ∈ matchingsOn (Fin (2 * m)) m) :
    let π := invOfMatching P hP (𝒦 (2 * m)).symm
    ((𝒞 : Finset (Fin (2 * m) → {x : ZMod n // x ≠ 0})).filter
      (fun r => PermOrth π (fun i => (r i).1))).card = (n - 1) ^ m := by
  classical
  intro π
  obtain ⟨hPc, hP2, hPdisj⟩ := (𝒜.mp hP).2
  have horb : permOrbits π = P := permOrbits_invOfMatching P hP
  let repP (e : P) : Fin (2 * m) := (𝒼.mp (by rw [hP2 e.1 e.2]; decide)).choose
  have hrep_mem (e : P) : repP e ∈ e.1 := (𝒼.mp (by rw [hP2 e.1 e.2]; decide)).choose_spec
  have hcard_fun : (𝒞 : Finset (P → {x : ZMod n // x ≠ 0})).card = (n - 1) ^ m := by
    rw [𝒯, 𝕡, 𝓎, hPc, 𝓒, 𝓠, 𝔐]
  rw [← hcard_fun]
  refine 𝔓 (fun r _ => fun e : P => r (repP e)) ?_ ?_ ?_
  · intro _ _; exact 𝒝 _
  · intro r₁ hr₁ r₂ hr₂ heq
    have ho₁ : PermOrth π (fun i => (r₁ i).1) := (𝒜.mp hr₁).2
    have ho₂ : PermOrth π (fun i => (r₂ i).1) := (𝒜.mp hr₂).2
    ext x
    have ⟨hne, hmem⟩ := invOfMatching_pair_mem P hP (𝒦 (2 * m)).symm x
    have hsum₁ := ho₁ {x, π x} (horb.symm ▸ hmem)
    have hsum₂ := ho₂ {x, π x} (horb.symm ▸ hmem)
    rw [𝔳 hne.symm] at hsum₁ hsum₂
    have hrep := hrep_mem ⟨{x, π x}, hmem⟩
    have hreq := congrArg Subtype.val (congrFun heq ⟨{x, π x}, hmem⟩)
    simp only [𝒥, 𝒠] at hrep
    rcases hrep with hr | hr <;> rw [hr] at hreq
    · exact hreq
    · linear_combination hsum₁ - hsum₂ - hreq
  · intro g _
    let rFun (x : Fin (2 * m)) : {z : ZMod n // z ≠ 0} :=
      let e : P := ⟨{x, π x}, (invOfMatching_pair_mem P hP (𝒦 (2 * m)).symm x).2⟩
      if x = repP e then g e else ⟨-(g e).1, neg_ne_zero.mpr (g e).2⟩
    refine ⟨rFun, 𝒜.mpr ⟨𝒝 _, ?_⟩, ?_⟩
    · intro O hO
      rw [horb] at hO
      obtain ⟨a, b, hab, rfl⟩ := 𝓙.mp (hP2 O hO)
      have hπa : π a = b := invOfMatching_apply_of_pair P hP _ hab hO
      have hπb : π b = a := invOfMatching_apply_of_pair P hP _ hab.symm (by rwa [𝒹])
      have hea : (⟨{a, π a}, (invOfMatching_pair_mem P hP (𝒦 (2 * m)).symm a).2⟩ : P) = ⟨{a, b}, hO⟩ :=
        Subtype.ext (by change ({a, π a} : Finset (Fin (2 * m))) = {a, b}; rw [hπa])
      have heb : (⟨{b, π b}, (invOfMatching_pair_mem P hP (𝒦 (2 * m)).symm b).2⟩ : P) = ⟨{a, b}, hO⟩ :=
        Subtype.ext (by change ({b, π b} : Finset (Fin (2 * m))) = {a, b}; rw [hπb, 𝒹])
      rw [𝔳 hab]
      dsimp only [rFun]
      rw [hea, heb]
      have hrep := hrep_mem ⟨{a, b}, hO⟩
      simp only [𝒥, 𝒠] at hrep
      rcases hrep with hr | hr
      · rw [if_pos hr.symm, if_neg (by rw [hr]; exact hab.symm)]; simp
      · rw [if_neg (by rw [hr]; exact hab), if_pos hr.symm]; simp
    · ext e
      have hrm := hrep_mem e
      have ⟨hne, hmem⟩ := invOfMatching_pair_mem P hP (𝒦 (2 * m)).symm (repP e)
      have heq : (⟨{repP e, π (repP e)}, hmem⟩ : P) = e := by
        apply Subtype.ext
        by_contra h
        exact 𝒧.mp (hPdisj hmem e.2 h) (𝒳 _ _) hrm
      dsimp only [rFun]
      rw [heq, if_pos rfl]

/-- For a fixed `p`-matching `P` on `Fin d`, the number of triples `(π₁, π₂, π₃)` of permutations
on `Fin d` with `commonPairs π₁ π₂ π₃ = P` is at most `((d - 2 * p)!) ^ 3`. -/
private lemma card_triples_with_commonPairs_le {d p : ℕ} (P : Finset (Finset (Fin d)))
    (hP : P ∈ matchingsOn (Fin d) p) :
    ((𝒞 : Finset (Equiv.Perm (Fin d) × Equiv.Perm (Fin d) × Equiv.Perm (Fin d))).filter
      (fun π => commonPairs π.1 π.2.1 π.2.2 = P)).card ≤ ((d - 2 * p).factorial) ^ 3 := by
  classical
  obtain ⟨hPc, hP2, hPdisj⟩ := (𝒜.mp hP).2
  let U : Finset (Fin d) := P.biUnion id
  have hU_card : U.card = 2 * p := by
    rw [𝒿 hPdisj]
    simp_rw [id_eq]
    rw [𝒤 rfl fun e he => hP2 e he, 𝒱, hPc, smul_eq_mul, mul_comm]
  let R : Finset (Fin d) := 𝒞 \ U
  have hR_card : R.card = d - 2 * p := by
    rw [𝔅, 𝔄, 𝒯, 𝒦, hU_card]
  have hsingle : ((𝒞 : Finset (Equiv.Perm (Fin d))).filter
      (fun π => ∀ e ∈ P, ∀ a b : Fin d, a ≠ b → e = {a, b} → π a = b ∧ π b = a)).card ≤
      (d - 2 * p).factorial := by
    let eR : Fin (d - 2 * p) ≃ R := (𝔏 (by rw [𝓎, hR_card])).symm
    have hcard_perm : (𝒞 : Finset (Equiv.Perm (Fin (d - 2 * p)))).card = (d - 2 * p).factorial := by
      rw [𝒯, 𝓑, 𝒦]
    rw [← hcard_perm]
    have hR_closed (π : Equiv.Perm (Fin d))
        (hπ : ∀ e ∈ P, ∀ a b : Fin d, a ≠ b → e = {a, b} → π a = b ∧ π b = a) :
        ∀ x ∈ R, π x ∈ R := by
      intro x hx
      refine 𝒽.mpr ⟨𝒝 _, fun hmem => ?_⟩
      obtain ⟨e, heP, hxe⟩ := 𝒵.mp hmem
      obtain ⟨a, b, hab, rfl⟩ := 𝓙.mp (hP2 e heP)
      have ⟨h1, h2⟩ := hπ {a, b} heP a b hab rfl
      have hxe' : π x = a ∨ π x = b := by simpa [𝒥, 𝒠] using hxe
      have hxU : x ∈ U := 𝒵.mpr ⟨{a, b}, heP, by
        rcases hxe' with h | h
        · rw [π.injective (h.trans h2.symm)]; exact 𝓌 (𝓔 b)
        · rw [π.injective (h.trans h1.symm)]; exact 𝒳 a {b}⟩
      exact (𝒽.mp hx).2 hxU
    let restrictR (π : Equiv.Perm (Fin d)) : Equiv.Perm (Fin (d - 2 * p)) :=
      if hπ : ∀ e ∈ P, ∀ a b : Fin d, a ≠ b → e = {a, b} → π a = b ∧ π b = a then
        let f : Fin (d - 2 * p) → Fin (d - 2 * p) := fun i => eR.symm ⟨π (eR i).1, hR_closed π hπ _ (eR i).2⟩
        Equiv.ofBijective f (𝔇.mp fun i j h =>
          eR.injective (Subtype.ext (π.injective (congrArg Subtype.val (eR.symm.injective h)))))
      else 1
    refine 𝓜 restrictR (fun _ _ => 𝒝 _) ?_
    intro π₁ h₁ π₂ h₂ heq
    have hπ₁ := (𝒜.mp h₁).2
    have hπ₂ := (𝒜.mp h₂).2
    apply Equiv.ext; intro x
    by_cases hxU : x ∈ U
    · obtain ⟨e, heP, hxe⟩ := 𝒵.mp hxU
      obtain ⟨a, b, hab, rfl⟩ := 𝓙.mp (hP2 e heP)
      have ⟨h1a, h1b⟩ := hπ₁ {a, b} heP a b hab rfl
      have ⟨h2a, h2b⟩ := hπ₂ {a, b} heP a b hab rfl
      have hxe' : x = a ∨ x = b := by simpa [𝒥, 𝒠] using hxe
      rcases hxe' with rfl | rfl
      · exact h1a.trans h2a.symm
      · exact h1b.trans h2b.symm
    · have hxR : x ∈ R := 𝒽.mpr ⟨𝒝 x, hxU⟩
      have h1 := congrArg (fun σ : Equiv.Perm (Fin (d - 2 * p)) => (eR (σ (eR.symm ⟨x, hxR⟩))).1) heq
      simp only [restrictR, dif_pos hπ₁, dif_pos hπ₂, Equiv.ofBijective_apply, Equiv.apply_symm_apply] at h1
      exact h1
  let S := (𝒞 : Finset (Equiv.Perm (Fin d))).filter
    (fun π => ∀ e ∈ P, ∀ a b : Fin d, a ≠ b → e = {a, b} → π a = b ∧ π b = a)
  have hsub : ((𝒞 : Finset (Equiv.Perm (Fin d) × Equiv.Perm (Fin d) × Equiv.Perm (Fin d))).filter
      (fun π => commonPairs π.1 π.2.1 π.2.2 = P)) ⊆ S ×ˢ (S ×ˢ S) := by
    intro ⟨π₁, π₂, π₃⟩ hmem
    have hcp : commonPairs π₁ π₂ π₃ = P := (𝒜.mp hmem).2
    have hprop : ∀ e ∈ P, ∀ a b : Fin d, a ≠ b → e = {a, b} →
        (π₁ a = b ∧ π₁ b = a) ∧ (π₂ a = b ∧ π₂ b = a) ∧ (π₃ a = b ∧ π₃ b = a) := by
      intro e heP a b hab heq
      have hcp_e : e ∈ commonPairs π₁ π₂ π₃ := hcp.symm ▸ heP
      obtain ⟨i, j, hij, heij, h1i, h1j, h2i, h2j, h3i, h3j⟩ := (𝒜.mp hcp_e).2
      have ha : a ∈ ({i, j} : Finset (Fin d)) := (heq.symm.trans heij) ▸ 𝒳 a {b}
      have hb : b ∈ ({i, j} : Finset (Fin d)) :=
        (heq.symm.trans heij) ▸ 𝓌 (𝓔 b)
      simp only [𝒥, 𝒠] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact ⟨⟨h1i, h1j⟩, ⟨h2i, h2j⟩, ⟨h3i, h3j⟩⟩
      · exact ⟨⟨h1j, h1i⟩, ⟨h2j, h2i⟩, ⟨h3j, h3i⟩⟩
      · exact absurd rfl hab
    exact 𝒷.mpr ⟨𝒜.mpr ⟨𝒝 _, fun e he a b hab h => (hprop e he a b hab h).1⟩,
      𝒷.mpr ⟨𝒜.mpr ⟨𝒝 _, fun e he a b hab h => (hprop e he a b hab h).2.1⟩,
        𝒜.mpr ⟨𝒝 _, fun e he a b hab h => (hprop e he a b hab h).2.2⟩⟩⟩
  calc _ ≤ (S ×ˢ (S ×ˢ S)).card := 𝓡 hsub
    _ = S.card ^ 3 := by rw [𝔛, 𝔛]; ring
    _ ≤ ((d - 2 * p).factorial) ^ 3 := 𝓿 hsingle 3

/-- Real-valued `d`-th defect layer of the normalized major-arc sum. -/
private noncomputable def layerSum (n d : ℕ) [NeZero n] : ℝ :=
  ((n.choose d : ℕ) : ℝ) *
    ∑ r : Fin d → {x : ZMod n // x ≠ 0},
      ((∑ π ∈ (𝒞 : Finset (Equiv.Perm (Fin d))).filter (fun π => PermOrth π (fun i => (r i).1)),
          ((Equiv.Perm.sign π : ℤ) : ℝ) * (n : ℝ) ^ (permOrbits π).card) /
        ((n.descFactorial d : ℕ) : ℝ)) ^ 3

private lemma two_mul_log_two_lt_of_odd {n : ℕ} (hodd : Odd n) : 2 * Nat.log 2 n < n := by
  obtain ⟨k, rfl⟩ := hodd
  by_cases h : Nat.log 2 (2 * k + 1) ≤ 2
  · interval_cases hL : Nat.log 2 (2 * k + 1)
    · omega
    · have := 𝓾 2 (by omega : 2 * k + 1 ≠ 0); rw [hL] at this; omega
    · have := 𝓾 2 (by omega : 2 * k + 1 ≠ 0); rw [hL] at this; omega
  · have h3 : 3 ≤ Nat.log 2 (2 * k + 1) := by omega
    have hpow : ∀ m : ℕ, 3 ≤ m → 2 * m < 2 ^ m := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm3 : m = 2
        · subst hm3; decide
        · have := ih (by omega)
          rw [pow_succ]; omega
    exact (hpow _ h3).trans_le (𝓾 2 (by omega))

/-- For odd `n`, the normalized major-arc sum equals the real sum `∑_{d ≤ Nat.log 2 n} layerSum n d`. -/
private lemma major_arc_eq_sum_layerSum {n : ℕ} [NeZero n] (hodd : Odd n) :
    (∑ r ∈ (𝒞 : Finset (Fin n → ZMod n)).filter
        (fun r => ∃ c : ZMod n,
          ((𝒞 : Finset (Fin n)).filter (fun i => r i ≠ c)).card ≤ Nat.log 2 n),
      Fchar n r ^ 2 * starRingEnd ℂ (Fchar n r)) /
      ((n : ℂ) * (n.factorial : ℂ) ^ 3) =
    ((∑ d ∈ 𝒬 (Nat.log 2 n + 1), layerSum n d : ℝ) : ℂ) := by
  classical
  set L := Nat.log 2 n
  have h2L : 2 * L < n := two_mul_log_two_lt_of_odd hodd
  have hn_ne : (n : ℂ) ≠ 0 := 𝓈.mpr (NeZero.ne n)
  have hfac_ne : (n.factorial : ℂ) ≠ 0 := 𝓈.mpr (𝓧 n)
  -- Step 1: Unique `c` partitions the major arcs into `n` shifted copies of the `c = 0` ball
  let Ball (c : ZMod n) := (𝒞 : Finset (Fin n → ZMod n)).filter
    (fun r => ((𝒞 : Finset (Fin n)).filter (fun i => r i ≠ c)).card ≤ L)
  have hdisj : ((𝒞 : Finset (ZMod n)) : Set (ZMod n)).PairwiseDisjoint Ball := by
    intro c₁ _ c₂ _ hne
    dsimp only [𝒸]; rw [𝒧]
    intro r h1 h2
    have hc1 := (𝒜.mp h1).2
    have hc2 := (𝒜.mp h2).2
    have huniv : 𝒞 ⊆
        (𝒞.filter fun i : Fin n => r i ≠ c₁) ∪ (𝒞.filter fun i : Fin n => r i ≠ c₂) := by
      intro i _
      simp only [ā, 𝒜, 𝒝, true_and]
      by_cases h : r i = c₁
      · exact Or.inr (fun h' => hne (h.symm.trans h'))
      · exact Or.inl h
    have hcard := 𝓡 huniv
    rw [𝒯, 𝒦] at hcard
    have hle := hcard.trans (ċ _ _)
    omega
  have hpart : (𝒞 : Finset (Fin n → ZMod n)).filter
      (fun r => ∃ c : ZMod n, ((𝒞 : Finset (Fin n)).filter (fun i => r i ≠ c)).card ≤ L) =
      𝒞.biUnion Ball := by
    ext r; simp [Ball]
  rw [hpart, 𝓮 hdisj]
  have hshift_ball (c : ZMod n) :
      (∑ r ∈ Ball c, Fchar n r ^ 2 * starRingEnd ℂ (Fchar n r)) =
      ∑ r ∈ Ball 0, Fchar n r ^ 2 * starRingEnd ℂ (Fchar n r) := by
    refine 𝓀 (fun r _ => fun i => r i - c) ?_ ?_ ?_ ?_
    · intro r hr
      refine 𝒜.mpr ⟨𝒝 _, ?_⟩
      have hcard := (𝒜.mp hr).2
      simpa [sub_ne_zero] using hcard
    · intro r₁ _ r₂ _ h
      ext i; exact sub_left_injective (congrFun h i)
    · intro r hr
      refine ⟨fun i => r i + c, 𝒜.mpr ⟨𝒝 _, ?_⟩, ?_⟩
      · have hcard := (𝒜.mp hr).2
        simpa [add_eq_right] using hcard
      · ext i; simp
    · intro r _
      have hf : Fchar n (fun i => r i - c) = Fchar n r := by
        simpa [sub_eq_add_neg] using Fchar_shift hodd r (-c)
      rw [hf]
  rw [𝒤 rfl fun c _ => hshift_ball c, 𝒱, 𝒯, 𝓠,
    nsmul_eq_mul]
  -- Cancel `n` and push `(n!)^3` inside the sum
  have hdiv_eq :
      ((n : ℂ) * ∑ r ∈ Ball 0, Fchar n r ^ 2 * starRingEnd ℂ (Fchar n r)) / ((n : ℂ) * (n.factorial : ℂ) ^ 3) =
      ∑ r ∈ Ball 0, (Fchar n r / (n.factorial : ℂ)) ^ 2 * starRingEnd ℂ (Fchar n r / (n.factorial : ℂ)) := by
    rw [mul_div_mul_left _ _ hn_ne, 𝔴]
    refine 𝒤 rfl fun r _ => ?_
    rw [map_div₀, map_natCast]
    field_simp [hfac_ne]
  rw [hdiv_eq]
  -- Step 2: Partition `Ball 0` by support `S = {i | r i ≠ 0}` of cardinality `d ≤ L`
  let supp (r : Fin n → ZMod n) : Finset (Fin n) := 𝒞.filter fun i => r i ≠ 0
  let Subsets := 𝒬 (L + 1) |>.biUnion fun d => 𝔚 d (𝒞 : Finset (Fin n))
  have hBall_part : Ball 0 = Subsets.biUnion fun S => (𝒞 : Finset (Fin n → ZMod n)).filter (fun r => supp r = S) := by
    ext r
    simp only [Ball, Subsets, 𝒜, 𝒝, true_and, 𝒵, 𝓁, 𝔁, 𝓘, true_and, supp]
    constructor
    · intro h; exact ⟨𝒞.filter (fun i => r i ≠ 0), ⟨_, 𝔰 h, rfl⟩, rfl⟩
    · rintro ⟨S, ⟨d, hd, hSc⟩, rfl⟩; omega
  have hSub_disj : (Subsets : Set (Finset (Fin n))).PairwiseDisjoint
      (fun S => (𝒞 : Finset (Fin n → ZMod n)).filter (fun r => supp r = S)) := by
    intro S₁ _ S₂ _ hne
    dsimp only [𝒸]; rw [𝒧]
    intro r h1 h2; exact hne ((𝒜.mp h1).2.symm.trans (𝒜.mp h2).2)
  rw [hBall_part, 𝓮 hSub_disj]
  have hRange_disj : (𝒬 (L + 1) : Set ℕ).PairwiseDisjoint
      (fun d => 𝔚 d (𝒞 : Finset (Fin n))) := by
    intro d₁ _ d₂ _ hne
    dsimp only [𝒸]; rw [𝒧]
    intro S h1 h2
    exact hne ((𝔁.mp h1).2.symm.trans (𝔁.mp h2).2)
  rw [𝓮 hRange_disj]
  push_cast
  refine 𝒤 rfl fun d _ => ?_
  have hS_eq (S : Finset (Fin n)) (hS : S ∈ 𝔚 d (𝒞 : Finset (Fin n))) :
      (∑ r ∈ (𝒞 : Finset (Fin n → ZMod n)).filter (fun r => supp r = S),
        (Fchar n r / (n.factorial : ℂ)) ^ 2 * starRingEnd ℂ (Fchar n r / (n.factorial : ℂ))) =
      ((∑ r : Fin d → {x : ZMod n // x ≠ 0},
        ((∑ π ∈ (𝒞 : Finset (Equiv.Perm (Fin d))).filter (fun π => PermOrth π (fun i => (r i).1)),
            ((Equiv.Perm.sign π : ℤ) : ℝ) * (n : ℝ) ^ (permOrbits π).card) /
          ((n.descFactorial d : ℕ) : ℝ)) ^ 3 : ℝ) : ℂ) := by
    have hSc : S.card = d := (𝔁.mp hS).2
    let eS : Fin d ≃ S := (𝔏 (by rw [𝓎, hSc])).symm
    let eS' : Fin S.card ≃ S := (Fin.castOrderIso hSc).toEquiv.trans eS
    push_cast
    refine 𝓀 (fun r hr => fun i : Fin d => ⟨r (eS i).1, by
        have hsupp := (𝒜.mp hr).2
        have hm : (eS i).1 ∈ supp r := hsupp.symm ▸ (eS i).2
        exact (𝒜.mp hm).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact 𝒝 _
    · intro r₁ h₁ r₂ h₂ heq
      have hs₁ := (𝒜.mp h₁).2
      have hs₂ := (𝒜.mp h₂).2
      ext x
      by_cases hxS : x ∈ S
      · have h1 := congrArg Subtype.val (congrFun heq (eS.symm ⟨x, hxS⟩))
        simpa using h1
      · have h1 : r₁ x = 0 := by
          by_contra hnz
          exact hxS (hs₁ ▸ 𝒜.mpr ⟨𝒝 x, hnz⟩)
        have h2 : r₂ x = 0 := by
          by_contra hnz
          exact hxS (hs₂ ▸ 𝒜.mpr ⟨𝒝 x, hnz⟩)
        exact h1.trans h2.symm
    · intro g _
      let rFun (x : Fin n) : ZMod n := if hx : x ∈ S then (g (eS.symm ⟨x, hx⟩)).1 else 0
      refine ⟨rFun, 𝒜.mpr ⟨𝒝 _, ?_⟩, ?_⟩
      · ext x
        simp only [supp, 𝒜, 𝒝, true_and, rFun]
        by_cases hx : x ∈ S
        · simp [hx, (g (eS.symm ⟨x, hx⟩)).2]
        · simp [hx]
      · ext i; simp [rFun, (eS i).2]
    · intro r hr
      have hsupp_eq : supp r = S := (𝒜.mp hr).2
      have hzero : ∀ i : Fin n, i ∉ S → r i = 0 := fun i hi => by
        by_contra hnz; exact hi (hsupp_eq ▸ 𝒜.mpr ⟨𝒝 i, hnz⟩)
      have ha := Fchar_div_factorial_eq_aNorm r S hzero eS'
      rw [ha, aNorm_eq_perm_sum]
      -- Cast `S.card` to `d`
      subst hSc
      have heS'_eq : eS' = eS := by ext i; rfl
      rw [heS'_eq]
      set valR : ℝ := (∑ π ∈ (𝒞 : Finset (Equiv.Perm (Fin S.card))).filter
          (fun π => PermOrth π (fun i => r (eS i).1)),
          ((Equiv.Perm.sign π : ℤ) : ℝ) * (n : ℝ) ^ (permOrbits π).card) /
        ((n.descFactorial S.card : ℕ) : ℝ)
      have hcast :
          (∑ π ∈ (𝒞 : Finset (Equiv.Perm (Fin S.card))).filter
            (fun π => PermOrth π (fun i => r (eS i).1)),
            ((Equiv.Perm.sign π : ℤ) : ℂ) * (n : ℂ) ^ (permOrbits π).card) /
          ((n.descFactorial S.card : ℕ) : ℂ) = (valR : ℂ) := by
        dsimp only [valR]; push_cast; rfl
      rw [hcast, 𝕈, ← pow_succ]
  rw [𝒤 rfl hS_eq, 𝒱, Ď, 𝒯, 𝒦, nsmul_eq_mul]
  dsimp only [layerSum]; push_cast; rfl

/-- Exact main term at even layer `d = 2m`. -/
private noncomputable def mainTerm (n m : ℕ) : ℝ :=
  ((-1 / 2 : ℝ) ^ m / (m.factorial : ℝ)) *
    ((n : ℝ) ^ (3 * m) * ((n - 1 : ℕ) : ℝ) ^ m / ((n.descFactorial (2 * m) : ℕ) : ℝ) ^ 2)

/-- Error term at layer `d`: sum over all derangement triples with `2 * |commonPairs| < d`. -/
private noncomputable def errTerm (n d : ℕ) [NeZero n] : ℝ :=
  if Even d then layerSum n d - mainTerm n (d / 2) else layerSum n d

/-- Bound on `|errTerm n d|` from `derangement_triple_bound`, `card_matchingsOn`, and
`card_triples_with_commonPairs_le`. -/
private lemma abs_errTerm_le {n d : ℕ} [NeZero n] (hd : d ≤ n) :
    |errTerm n d| ≤
      ((n : ℝ) ^ d / ((n.descFactorial d : ℕ) : ℝ)) ^ 2 *
        ∑ p ∈ (𝒬 (d + 1)).filter (fun p => 2 * p < d),
          (((d - 2 * p).factorial : ℝ) ^ 2 / ((2 : ℝ) ^ p * (p.factorial : ℝ))) *
            (n : ℝ) ^ (-(((d - 2 * p : ℕ) : ℝ) / 18)) := by
  classical
  have hdesc_pos : (0 : ℝ) < ((n.descFactorial d : ℕ) : ℝ) := by
    exact_mod_cast 𝔉.mpr hd
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast 𝓓 d
  have hchoose_eq : ((n.choose d : ℕ) : ℝ) / ((n.descFactorial d : ℕ) : ℝ) ^ 3 =
      1 / ((d.factorial : ℝ) * ((n.descFactorial d : ℕ) : ℝ) ^ 2) := by
    have hnd : (n.descFactorial d : ℝ) = (d.factorial : ℝ) * (n.choose d : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n d
    field_simp [hdesc_pos.ne', hfac_pos.ne']
    nlinarith
  -- Expand `layerSum n d` as a sum over triples `(π₁, π₂, π₃)` of derangements
  let Der := (𝒞 : Finset (Equiv.Perm (Fin d))).filter (fun π => ∀ i, π i ≠ i)
  let Triples := Der ×ˢ (Der ×ˢ Der)
  let termT (π : Equiv.Perm (Fin d) × Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) : ℝ :=
    ((Equiv.Perm.sign π.1 : ℤ) : ℝ) * ((Equiv.Perm.sign π.2.1 : ℤ) : ℝ) * ((Equiv.Perm.sign π.2.2 : ℤ) : ℝ) *
      (n : ℝ) ^ ((permOrbits π.1).card + (permOrbits π.2.1).card + (permOrbits π.2.2).card) *
      (((𝒞 : Finset (Fin d → {x : ZMod n // x ≠ 0})).filter
        (fun r => PermOrth π.1 (fun i => (r i).1) ∧ PermOrth π.2.1 (fun i => (r i).1) ∧
          PermOrth π.2.2 (fun i => (r i).1))).card : ℝ)
  have hlayer_eq : layerSum n d =
      (1 / ((d.factorial : ℝ) * ((n.descFactorial d : ℕ) : ℝ) ^ 2)) * ∑ π ∈ Triples, termT π := by
    dsimp only [layerSum]
    have h1 : ∀ r : Fin d → {x : ZMod n // x ≠ 0},
        ((∑ π ∈ (𝒞 : Finset (Equiv.Perm (Fin d))).filter (fun π => PermOrth π (fun i => (r i).1)),
            ((Equiv.Perm.sign π : ℤ) : ℝ) * (n : ℝ) ^ (permOrbits π).card) /
          ((n.descFactorial d : ℕ) : ℝ)) ^ 3 =
        (1 / ((n.descFactorial d : ℕ) : ℝ) ^ 3) *
          ∑ π ∈ Triples,
            if PermOrth π.1 (fun i => (r i).1) ∧ PermOrth π.2.1 (fun i => (r i).1) ∧ PermOrth π.2.2 (fun i => (r i).1) then
              ((Equiv.Perm.sign π.1 : ℤ) : ℝ) * ((Equiv.Perm.sign π.2.1 : ℤ) : ℝ) * ((Equiv.Perm.sign π.2.2 : ℤ) : ℝ) *
                (n : ℝ) ^ ((permOrbits π.1).card + (permOrbits π.2.1).card + (permOrbits π.2.2).card)
            else 0 := by
      intro r
      rw [div_pow, div_eq_mul_inv, mul_comm, one_div]
      congr 1
      have hsub : (𝒞 : Finset (Equiv.Perm (Fin d))).filter (fun π => PermOrth π (fun i => (r i).1)) =
          Der.filter (fun π => PermOrth π (fun i => (r i).1)) := by
        ext π
        simp only [Der, 𝒜, 𝒝, true_and]
        exact ⟨fun h => ⟨derangement_of_permOrth_nonzero (fun i => (r i).2) h, h⟩, fun h => h.2⟩
      rw [hsub, pow_three]
      simp_rw [𝓉]
      rw [𝓋, 𝓋]
      simp_rw [𝒺]
      rw [← 𝕎]
      simp_rw [← 𝕎]
      -- Match product nesting `Der ×ˢ (Der ×ˢ Der)` vs `(Der ×ˢ Der) ×ˢ Der`
      have hreassoc :
          (∑ x ∈ (Der ×ˢ Der) ×ˢ Der,
            (if PermOrth x.1.1 (fun i => (r i).1) then ((Equiv.Perm.sign x.1.1 : ℤ) : ℝ) * (n : ℝ) ^ (permOrbits x.1.1).card else 0) *
            ((if PermOrth x.1.2 (fun i => (r i).1) then ((Equiv.Perm.sign x.1.2 : ℤ) : ℝ) * (n : ℝ) ^ (permOrbits x.1.2).card else 0) *
            (if PermOrth x.2 (fun i => (r i).1) then ((Equiv.Perm.sign x.2 : ℤ) : ℝ) * (n : ℝ) ^ (permOrbits x.2).card else 0))) =
          ∑ π ∈ Triples,
            if PermOrth π.1 (fun i => (r i).1) ∧ PermOrth π.2.1 (fun i => (r i).1) ∧ PermOrth π.2.2 (fun i => (r i).1) then
              ((Equiv.Perm.sign π.1 : ℤ) : ℝ) * ((Equiv.Perm.sign π.2.1 : ℤ) : ℝ) * ((Equiv.Perm.sign π.2.2 : ℤ) : ℝ) *
                (n : ℝ) ^ ((permOrbits π.1).card + (permOrbits π.2.1).card + (permOrbits π.2.2).card)
            else 0 := by
        refine 𝓀 (fun x _ => (x.1.1, x.1.2, x.2)) ?_ ?_ ?_ ?_
        · intro x hx
          rcases 𝒷.mp hx with ⟨h12, h3⟩
          rcases 𝒷.mp h12 with ⟨h1, h2⟩
          exact 𝒷.mpr ⟨h1, 𝒷.mpr ⟨h2, h3⟩⟩
        · intro x₁ _ x₂ _ h
          rcases x₁ with ⟨⟨a₁, b₁⟩, c₁⟩; rcases x₂ with ⟨⟨a₂, b₂⟩, c₂⟩
          simp only [Prod.mk.injEq] at h ⊢; tauto
        · intro ⟨a, b, c⟩ h
          rcases 𝒷.mp h with ⟨ha, hbc⟩
          rcases 𝒷.mp hbc with ⟨hb, hc⟩
          exact ⟨((a, b), c), 𝒷.mpr ⟨𝒷.mpr ⟨ha, hb⟩, hc⟩, rfl⟩
        · intro ⟨⟨a, b⟩, c⟩ _
          by_cases h1 : PermOrth a (fun i => (r i).1) <;>
          by_cases h2 : PermOrth b (fun i => (r i).1) <;>
          by_cases h3 : PermOrth c (fun i => (r i).1) <;>
          simp [h1, h2, h3, pow_add] <;> ring
      exact hreassoc
    simp_rw [h1, ← 𝒺]
    rw [← mul_assoc, show ((n.choose d : ℕ) : ℝ) * (1 / ((n.descFactorial d : ℕ) : ℝ) ^ 3) =
      ((n.choose d : ℕ) : ℝ) / ((n.descFactorial d : ℕ) : ℝ) ^ 3 by ring, hchoose_eq]
    congr 1
    rw [𝓽]
    refine 𝒤 rfl fun π _ => ?_
    rw [𝕨, 𝕃, add_zero, 𝒱, nsmul_eq_mul, mul_comm]
  -- Partition `Triples` into `t = 0` (when `Even d`) and `t > 0` (`2 * (commonPairs ...).card < d`)
  have hcp_le (π : Equiv.Perm (Fin d) × Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) :
      2 * (commonPairs π.1 π.2.1 π.2.2).card ≤ d := by
    let P := commonPairs π.1 π.2.1 π.2.2
    have hP2 : ∀ e ∈ P, e.card = 2 := fun e he => by
      obtain ⟨i, j, hij, rfl, _⟩ := (𝒜.mp he).2; exact 𝓂 hij
    have hPdisj : (P : Set (Finset (Fin d))).PairwiseDisjoint id := by
      intro e₁ h₁ e₂ h₂ hne
      obtain ⟨i₁, j₁, hij₁, rfl, h1i, h1j, _⟩ := (𝒜.mp h₁).2
      obtain ⟨i₂, j₂, hij₂, rfl, h2i, h2j, _⟩ := (𝒜.mp h₂).2
      dsimp only [𝒸]; rw [𝒧]
      intro x hx₁ hx₂
      have hx₁' : x = i₁ ∨ x = j₁ := by simpa [𝒥, 𝒠] using hx₁
      have hx₂' : x = i₂ ∨ x = j₂ := by simpa [𝒥, 𝒠] using hx₂
      apply hne
      rcases hx₁' with rfl | rfl <;> rcases hx₂' with h | h
      · subst h; rw [h1i.symm.trans h2i]
      · subst h; rw [𝒹, h1i.symm.trans h2j]
      · subst h; rw [𝒹, h1j.symm.trans h2i]
      · subst h; rw [h1j.symm.trans h2j]
    calc 2 * P.card = (P.biUnion id).card := by
          rw [𝒿 hPdisj]; simp_rw [id_eq]
          rw [𝒤 rfl hP2, 𝒱, smul_eq_mul, mul_comm]
      _ ≤ (𝒞 : Finset (Fin d)).card := 𝔜 _
      _ = d := by rw [𝒯, 𝒦]
  have herr_eq : errTerm n d =
      (1 / ((d.factorial : ℝ) * ((n.descFactorial d : ℕ) : ℝ) ^ 2)) *
        ∑ π ∈ Triples.filter (fun π => 2 * (commonPairs π.1 π.2.1 π.2.2).card < d), termT π := by
    dsimp only [errTerm]
    by_cases hev : Even d
    · rw [if_pos hev, hlayer_eq]
      obtain ⟨m, hd_eq⟩ := hev
      have h2m : d = 2 * m := by omega
      subst h2m
      have hm_div : (2 * m) / 2 = m := by omega
      rw [hm_div]
      -- Split `Triples` into `2 * |commonPairs| = 2 * m` and `< 2 * m`
      have hsplit := 𝓺 Triples
        (fun π => 2 * (commonPairs π.1 π.2.1 π.2.2).card < 2 * m) termT
      have hmain_eq :
          (1 / (((2 * m).factorial : ℝ) * ((n.descFactorial (2 * m) : ℕ) : ℝ) ^ 2)) *
            ∑ π ∈ Triples.filter (fun π => ¬ 2 * (commonPairs π.1 π.2.1 π.2.2).card < 2 * m), termT π =
          mainTerm n m := by
        -- Biject `Triples.filter (2 * |commonPairs| = 2m)` with `matchingsOn (Fin (2*m)) m`
        have hbij :
            (∑ π ∈ Triples.filter (fun π => ¬ 2 * (commonPairs π.1 π.2.1 π.2.2).card < 2 * m), termT π) =
            ∑ P ∈ matchingsOn (Fin (2 * m)) m,
              ((-1 : ℝ) ^ m * (n : ℝ) ^ (3 * m) * ((n - 1 : ℕ) : ℝ) ^ m) := by
          refine 𝓀 (fun π _ => commonPairs π.1 π.2.1 π.2.2) ?_ ?_ ?_ ?_
          · intro π hπ
            have hge : 2 * (commonPairs π.1 π.2.1 π.2.2).card = 2 * m := by
              have h1 := (𝒜.mp hπ).2
              have h2 := hcp_le π
              omega
            refine 𝒜.mpr ⟨𝒝 _, by omega, ?_, ?_⟩
            · intro e he; obtain ⟨i, j, hij, rfl, _⟩ := (𝒜.mp he).2; exact 𝓂 hij
            · intro e₁ h₁ e₂ h₂ hne
              obtain ⟨i₁, j₁, hij₁, rfl, h1i, h1j, _⟩ := (𝒜.mp h₁).2
              obtain ⟨i₂, j₂, hij₂, rfl, h2i, h2j, _⟩ := (𝒜.mp h₂).2
              dsimp only [𝒸]; rw [𝒧]
              intro x hx₁ hx₂
              have hx₁' : x = i₁ ∨ x = j₁ := by simpa [𝒥, 𝒠] using hx₁
              have hx₂' : x = i₂ ∨ x = j₂ := by simpa [𝒥, 𝒠] using hx₂
              apply hne
              rcases hx₁' with rfl | rfl <;> rcases hx₂' with h | h
              · subst h; rw [h1i.symm.trans h2i]
              · subst h; rw [𝒹, h1i.symm.trans h2j]
              · subst h; rw [𝒹, h1j.symm.trans h2i]
              · subst h; rw [h1j.symm.trans h2j]
          · intro π hπ π' hπ' heq
            have hP : commonPairs π.1 π.2.1 π.2.2 ∈ matchingsOn (Fin (2 * m)) m := by
              have h1 := (𝒜.mp hπ).2
              have h2 := hcp_le π
              refine 𝒜.mpr ⟨𝒝 _, by omega, ?_, ?_⟩
              · intro e he; obtain ⟨i, j, hij, rfl, _⟩ := (𝒜.mp he).2; exact 𝓂 hij
              · intro e₁ h₁ e₂ h₂ hne
                obtain ⟨i₁, j₁, hij₁, rfl, h1i, h1j, _⟩ := (𝒜.mp h₁).2
                obtain ⟨i₂, j₂, hij₂, rfl, h2i, h2j, _⟩ := (𝒜.mp h₂).2
                dsimp only [𝒸]; rw [𝒧]
                intro x hx₁ hx₂
                have hx₁' : x = i₁ ∨ x = j₁ := by simpa [𝒥, 𝒠] using hx₁
                have hx₂' : x = i₂ ∨ x = j₂ := by simpa [𝒥, 𝒠] using hx₂
                apply hne
                rcases hx₁' with rfl | rfl <;> rcases hx₂' with h | h
                · subst h; rw [h1i.symm.trans h2i]
                · subst h; rw [𝒹, h1i.symm.trans h2j]
                · subst h; rw [𝒹, h1j.symm.trans h2i]
                · subst h; rw [h1j.symm.trans h2j]
            have ⟨a1, a2, a3⟩ := eq_invOfMatching_of_commonPairs hP rfl
            have ⟨b1, b2, b3⟩ := eq_invOfMatching_of_commonPairs hP heq.symm
            exact Prod.ext (a1.trans b1.symm) (Prod.ext (a2.trans b2.symm) (a3.trans b3.symm))
          · intro P hP
            let π₀ := invOfMatching P hP (𝒦 (2 * m)).symm
            have hder : π₀ ∈ Der := 𝒜.mpr ⟨𝒝 _, fun i => (invOfMatching_pair_mem P hP _ i).1⟩
            have hcp0 := commonPairs_invOfMatching P hP
            refine ⟨(π₀, π₀, π₀), 𝒜.mpr ⟨𝒷.mpr ⟨hder, 𝒷.mpr ⟨hder, hder⟩⟩, ?_⟩, hcp0⟩
            rw [hcp0, (𝒜.mp hP).2.1]; omega
          · intro π hπ
            set P := commonPairs π.1 π.2.1 π.2.2 with hP_def
            have hP : P ∈ matchingsOn (Fin (2 * m)) m := by
              have h1 := (𝒜.mp hπ).2
              have h2 := hcp_le π
              have hPcard : P.card = (commonPairs π.1 π.2.1 π.2.2).card := rfl
              refine 𝒜.mpr ⟨𝒝 _, by omega, ?_, ?_⟩
              · intro e he; obtain ⟨i, j, hij, rfl, _⟩ := (𝒜.mp he).2; exact 𝓂 hij
              · intro e₁ h₁ e₂ h₂ hne
                obtain ⟨i₁, j₁, hij₁, rfl, h1i, h1j, _⟩ := (𝒜.mp h₁).2
                obtain ⟨i₂, j₂, hij₂, rfl, h2i, h2j, _⟩ := (𝒜.mp h₂).2
                dsimp only [𝒸]; rw [𝒧]
                intro x hx₁ hx₂
                have hx₁' : x = i₁ ∨ x = j₁ := by simpa [𝒥, 𝒠] using hx₁
                have hx₂' : x = i₂ ∨ x = j₂ := by simpa [𝒥, 𝒠] using hx₂
                apply hne
                rcases hx₁' with rfl | rfl <;> rcases hx₂' with h | h
                · subst h; rw [h1i.symm.trans h2i]
                · subst h; rw [𝒹, h1i.symm.trans h2j]
                · subst h; rw [𝒹, h1j.symm.trans h2i]
                · subst h; rw [h1j.symm.trans h2j]
            have ⟨e1, e2, e3⟩ := eq_invOfMatching_of_commonPairs hP hP_def.symm
            set π₀ := invOfMatching P hP (𝒦 (2 * m)).symm
            dsimp only [termT]
            rw [e1, e2, e3]
            have hsign : ((Equiv.Perm.sign π₀ : ℤ) : ℝ) = (-1 : ℝ) ^ m := by
              rw [sign_invOfMatching]; push_cast; rfl
            have horb : (permOrbits π₀).card = m := by
              rw [permOrbits_invOfMatching P hP, (𝒜.mp hP).2.1]
            have hcnt : ((𝒞 : Finset (Fin (2 * m) → {x : ZMod n // x ≠ 0})).filter
                (fun r => PermOrth π₀ (fun i => (r i).1) ∧ PermOrth π₀ (fun i => (r i).1) ∧
                  PermOrth π₀ (fun i => (r i).1))).card = (n - 1) ^ m := by
              simpa [and_self] using countNZ_invOfMatching (n := n) P hP
            rw [hsign, horb, hcnt]
            have hneg3 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = (-1 : ℝ) ^ m := by
              rw [← pow_add, ← pow_add, show m + m + m = 2 * m + m by omega, pow_add, pow_mul]
              norm_num
            rw [hneg3, show m + m + m = 3 * m by omega]
            push_cast; ring
        rw [hbij, 𝒱, nsmul_eq_mul]
        have hcm := card_matchingsOn (α := Fin (2 * m)) m (by rw [𝒦])
        rw [𝒦, Nat.sub_self, Nat.factorial_zero, mul_one] at hcm
        have hcmR : ((matchingsOn (Fin (2 * m)) m).card : ℝ) * ((2 : ℝ) ^ m * (m.factorial : ℝ)) =
            ((2 * m).factorial : ℝ) := by exact_mod_cast hcm
        have h2m_ne : ((2 * m).factorial : ℝ) ≠ 0 := by exact_mod_cast 𝓧 (2 * m)
        have hm_ne : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast 𝓧 m
        have h2_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
        have hcardR : ((matchingsOn (Fin (2 * m)) m).card : ℝ) =
            ((2 * m).factorial : ℝ) / ((2 : ℝ) ^ m * (m.factorial : ℝ)) :=
          eq_div_of_mul_eq (mul_ne_zero h2_ne hm_ne) hcmR
        rw [hcardR]
        dsimp only [mainTerm]
        rw [show (-1 / 2 : ℝ) ^ m = (-1 : ℝ) ^ m / (2 : ℝ) ^ m by rw [div_pow]]
        field_simp [h2m_ne, hm_ne, h2_ne, hdesc_pos.ne']
      rw [← hsplit, mul_add, hmain_eq, add_sub_cancel_right]
    · rw [if_neg hev, hlayer_eq]
      congr 1
      symm
      refine 𝖑 fun π _ _ => ?_
      have hle := hcp_le π
      have hne : 2 * (commonPairs π.1 π.2.1 π.2.2).card ≠ d :=
        fun h => hev ⟨(commonPairs π.1 π.2.1 π.2.2).card, by omega⟩
      omega
  rw [herr_eq, abs_mul, abs_of_pos (by positivity)]
  -- Group the remaining triples by `p = (commonPairs π).card` (with `2 * p < d`) and `P = commonPairs π`
  let Rem := Triples.filter (fun π => 2 * (commonPairs π.1 π.2.1 π.2.2).card < d)
  have hpart_Rem :
      ∑ π ∈ Rem, |termT π| =
      ∑ p ∈ (𝒬 (d + 1)).filter (fun p => 2 * p < d),
        ∑ P ∈ matchingsOn (Fin d) p,
          ∑ π ∈ Rem.filter (fun π => commonPairs π.1 π.2.1 π.2.2 = P), |termT π| := by
    have hP_mem (π : Equiv.Perm (Fin d) × Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) :
        commonPairs π.1 π.2.1 π.2.2 ∈ matchingsOn (Fin d) (commonPairs π.1 π.2.1 π.2.2).card := by
      refine 𝒜.mpr ⟨𝒝 _, rfl, ?_, ?_⟩
      · intro e he; obtain ⟨i, j, hij, rfl, _⟩ := (𝒜.mp he).2; exact 𝓂 hij
      · intro e₁ h₁ e₂ h₂ hne
        obtain ⟨i₁, j₁, hij₁, rfl, h1i, h1j, _⟩ := (𝒜.mp h₁).2
        obtain ⟨i₂, j₂, hij₂, rfl, h2i, h2j, _⟩ := (𝒜.mp h₂).2
        dsimp only [𝒸]; rw [𝒧]
        intro x hx₁ hx₂
        have hx₁' : x = i₁ ∨ x = j₁ := by simpa [𝒥, 𝒠] using hx₁
        have hx₂' : x = i₂ ∨ x = j₂ := by simpa [𝒥, 𝒠] using hx₂
        apply hne
        rcases hx₁' with rfl | rfl <;> rcases hx₂' with h | h
        · subst h; rw [h1i.symm.trans h2i]
        · subst h; rw [𝒹, h1i.symm.trans h2j]
        · subst h; rw [𝒹, h1j.symm.trans h2i]
        · subst h; rw [h1j.symm.trans h2j]
    have hRem_eq : Rem = ((𝒬 (d + 1)).filter (fun p => 2 * p < d)).biUnion fun p =>
        (matchingsOn (Fin d) p).biUnion fun P => Rem.filter (fun π => commonPairs π.1 π.2.1 π.2.2 = P) := by
      ext π
      simp only [𝒵, 𝒜, 𝓁]
      constructor
      · intro hπ
        have hlt := (𝒜.mp hπ).2
        exact ⟨(commonPairs π.1 π.2.1 π.2.2).card, ⟨by omega, hlt⟩,
          commonPairs π.1 π.2.1 π.2.2, hP_mem π, hπ, rfl⟩
      · rintro ⟨_, _, _, _, hπ, _⟩; exact hπ
    conv_lhs => rw [hRem_eq]
    rw [𝓮]
    · refine 𝒤 rfl fun p _ => 𝓮 ?_
      intro P₁ _ P₂ _ hne; dsimp only [𝒸]; rw [𝒧]
      intro π h1 h2; exact hne ((𝒜.mp h1).2.symm.trans (𝒜.mp h2).2)
    · intro p₁ _ p₂ _ hne; dsimp only [𝒸]; rw [𝒧]
      intro π h1 h2
      obtain ⟨P₁, hP₁, h1'⟩ := 𝒵.mp h1
      obtain ⟨P₂, hP₂, h2'⟩ := 𝒵.mp h2
      have hPeq : P₁ = P₂ := (𝒜.mp h1').2.symm.trans (𝒜.mp h2').2
      subst hPeq
      exact hne ((𝒜.mp hP₁).2.1.symm.trans (𝒜.mp hP₂).2.1)
  have htri : |∑ π ∈ Rem, termT π| ≤ ∑ π ∈ Rem, |termT π| := 𝔶 _ _
  calc (1 / ((d.factorial : ℝ) * ((n.descFactorial d : ℕ) : ℝ) ^ 2)) * |∑ π ∈ Rem, termT π|
      ≤ (1 / ((d.factorial : ℝ) * ((n.descFactorial d : ℕ) : ℝ) ^ 2)) * ∑ π ∈ Rem, |termT π| :=
          mul_le_mul_of_nonneg_left htri (by positivity)
    _ = (1 / ((d.factorial : ℝ) * ((n.descFactorial d : ℕ) : ℝ) ^ 2)) *
        ∑ p ∈ (𝒬 (d + 1)).filter (fun p => 2 * p < d),
          ∑ P ∈ matchingsOn (Fin d) p,
            ∑ π ∈ Rem.filter (fun π => commonPairs π.1 π.2.1 π.2.2 = P), |termT π| := by rw [hpart_Rem]
    _ ≤ (1 / ((d.factorial : ℝ) * ((n.descFactorial d : ℕ) : ℝ) ^ 2)) *
        ∑ p ∈ (𝒬 (d + 1)).filter (fun p => 2 * p < d),
          ((matchingsOn (Fin d) p).card : ℝ) * (((d - 2 * p).factorial : ℝ) ^ 3 *
            (n : ℝ) ^ (2 * (d : ℝ) - ((d - 2 * p : ℕ) : ℝ) / 18)) := by
          refine mul_le_mul_of_nonneg_left (𝓄 fun p hp => ?_) (by positivity)
          have h2p : 2 * p < d := (𝒜.mp hp).2
          calc ∑ P ∈ matchingsOn (Fin d) p,
                ∑ π ∈ Rem.filter (fun π => commonPairs π.1 π.2.1 π.2.2 = P), |termT π|
              ≤ ∑ P ∈ matchingsOn (Fin d) p,
                  (((d - 2 * p).factorial : ℝ) ^ 3 * (n : ℝ) ^ (2 * (d : ℝ) - ((d - 2 * p : ℕ) : ℝ) / 18)) := by
                refine 𝓄 fun P hP => ?_
                have hterm_le : ∀ π ∈ Rem.filter (fun π => commonPairs π.1 π.2.1 π.2.2 = P),
                    |termT π| ≤ (n : ℝ) ^ (2 * (d : ℝ) - ((d - 2 * p : ℕ) : ℝ) / 18) := by
                  intro π hπ
                  have hTri : π ∈ Triples := (𝒜.mp (𝒜.mp hπ).1).1
                  have hcp : commonPairs π.1 π.2.1 π.2.2 = P := (𝒜.mp hπ).2
                  rcases 𝒷.mp hTri with ⟨h1, h23⟩
                  rcases 𝒷.mp h23 with ⟨h2, h3⟩
                  have hd1 := (𝒜.mp h1).2
                  have hd2 := (𝒜.mp h2).2
                  have hd3 := (𝒜.mp h3).2
                  have hsign_abs (σ : Equiv.Perm (Fin d)) : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
                    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
                  have habs : |termT π| =
                      (n : ℝ) ^ ((permOrbits π.1).card + (permOrbits π.2.1).card + (permOrbits π.2.2).card) *
                        (((𝒞 : Finset (Fin d → {x : ZMod n // x ≠ 0})).filter
                          (fun r => PermOrth π.1 (fun i => (r i).1) ∧ PermOrth π.2.1 (fun i => (r i).1) ∧
                            PermOrth π.2.2 (fun i => (r i).1))).card : ℝ) := by
                    dsimp only [termT]
                    rw [abs_mul, abs_mul, abs_mul, abs_mul, hsign_abs, hsign_abs, hsign_abs,
                      one_mul, one_mul, one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (𝔂 _)]
                  rw [habs]
                  have hdb := derangement_triple_bound (n := n) hd1 hd2 hd3
                  rwa [hcp, (𝒜.mp hP).2.1] at hdb
                calc ∑ π ∈ Rem.filter (fun π => commonPairs π.1 π.2.1 π.2.2 = P), |termT π|
                    ≤ ∑ _π ∈ Rem.filter (fun π => commonPairs π.1 π.2.1 π.2.2 = P),
                        (n : ℝ) ^ (2 * (d : ℝ) - ((d - 2 * p : ℕ) : ℝ) / 18) := 𝓄 hterm_le
                  _ = ((Rem.filter (fun π => commonPairs π.1 π.2.1 π.2.2 = P)).card : ℝ) *
                        (n : ℝ) ^ (2 * (d : ℝ) - ((d - 2 * p : ℕ) : ℝ) / 18) := by
                        rw [𝒱, nsmul_eq_mul]
                  _ ≤ (((d - 2 * p).factorial : ℝ) ^ 3) * (n : ℝ) ^ (2 * (d : ℝ) - ((d - 2 * p : ℕ) : ℝ) / 18) := by
                        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                        have hsub : Rem.filter (fun π => commonPairs π.1 π.2.1 π.2.2 = P) ⊆
                            𝒞.filter (fun π => commonPairs π.1 π.2.1 π.2.2 = P) := Ą _ (𝓘 _)
                        exact_mod_cast (𝓡 hsub).trans (card_triples_with_commonPairs_le P hP)
            _ = ((matchingsOn (Fin d) p).card : ℝ) * (((d - 2 * p).factorial : ℝ) ^ 3 *
                  (n : ℝ) ^ (2 * (d : ℝ) - ((d - 2 * p : ℕ) : ℝ) / 18)) := by
                rw [𝒱, nsmul_eq_mul]
    _ = ((n : ℝ) ^ d / ((n.descFactorial d : ℕ) : ℝ)) ^ 2 *
        ∑ p ∈ (𝒬 (d + 1)).filter (fun p => 2 * p < d),
          (((d - 2 * p).factorial : ℝ) ^ 2 / ((2 : ℝ) ^ p * (p.factorial : ℝ))) *
            (n : ℝ) ^ (-(((d - 2 * p : ℕ) : ℝ) / 18)) := by
          rw [𝒺, 𝒺]
          refine 𝒤 rfl fun p hp => ?_
          have h2p : 2 * p < d := (𝒜.mp hp).2
          have hcm := card_matchingsOn (α := Fin d) p (by rw [𝒦]; omega)
          rw [𝒦] at hcm
          have hcmR : ((matchingsOn (Fin d) p).card : ℝ) *
              ((2 : ℝ) ^ p * (p.factorial : ℝ) * ((d - 2 * p).factorial : ℝ)) = (d.factorial : ℝ) := by
            exact_mod_cast hcm
          have hcardR : ((matchingsOn (Fin d) p).card : ℝ) / (d.factorial : ℝ) =
              1 / ((2 : ℝ) ^ p * (p.factorial : ℝ) * ((d - 2 * p).factorial : ℝ)) := by
            have h1 : (2 : ℝ) ^ p * (p.factorial : ℝ) * ((d - 2 * p).factorial : ℝ) ≠ 0 := by positivity
            rw [div_eq_div_iff hfac_pos.ne' h1]; linarith
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast NeZero.pos n
          have hrpow : (n : ℝ) ^ (2 * (d : ℝ) - ((d - 2 * p : ℕ) : ℝ) / 18) =
              ((n : ℝ) ^ d) ^ 2 * (n : ℝ) ^ (-(((d - 2 * p : ℕ) : ℝ) / 18)) := by
            rw [sub_eq_add_neg, 𝕮 hn_pos, ← pow_mul, ← 𝓩]
            congr 1; push_cast; ring
          rw [hrpow]
          have htf_ne : ((d - 2 * p).factorial : ℝ) ≠ 0 := by exact_mod_cast 𝓧 _
          have hp_ne : (2 : ℝ) ^ p * (p.factorial : ℝ) ≠ 0 := by positivity
          calc (1 / ((d.factorial : ℝ) * ((n.descFactorial d : ℕ) : ℝ) ^ 2)) *
                (((matchingsOn (Fin d) p).card : ℝ) * (((d - 2 * p).factorial : ℝ) ^ 3 *
                  (((n : ℝ) ^ d) ^ 2 * (n : ℝ) ^ (-(((d - 2 * p : ℕ) : ℝ) / 18)))))
              = (((matchingsOn (Fin d) p).card : ℝ) / (d.factorial : ℝ)) *
                ((n : ℝ) ^ d / ((n.descFactorial d : ℕ) : ℝ)) ^ 2 *
                (((d - 2 * p).factorial : ℝ) ^ 3 * (n : ℝ) ^ (-(((d - 2 * p : ℕ) : ℝ) / 18))) := by
                rw [div_pow]; field_simp [hfac_pos.ne', hdesc_pos.ne']
            _ = (1 / ((2 : ℝ) ^ p * (p.factorial : ℝ) * ((d - 2 * p).factorial : ℝ))) *
                ((n : ℝ) ^ d / ((n.descFactorial d : ℕ) : ℝ)) ^ 2 *
                (((d - 2 * p).factorial : ℝ) ^ 3 * (n : ℝ) ^ (-(((d - 2 * p : ℕ) : ℝ) / 18))) := by
                rw [hcardR]
            _ = ((n : ℝ) ^ d / ((n.descFactorial d : ℕ) : ℝ)) ^ 2 *
                ((((d - 2 * p).factorial : ℝ) ^ 2 / ((2 : ℝ) ^ p * (p.factorial : ℝ))) *
                  (n : ℝ) ^ (-(((d - 2 * p : ℕ) : ℝ) / 18))) := by
                field_simp [htf_ne, hp_ne]

/-- For `n ≥ 128` and `d ≤ Nat.log 2 n`, `(n)_d / n^d ≥ 1 / 2`. -/
private lemma descFactorial_div_pow_ge_half {n d : ℕ} (hn : 128 ≤ n) (hd : d ≤ Nat.log 2 n) :
    (1 / 2 : ℝ) ≤ ((n.descFactorial d : ℕ) : ℝ) / (n : ℝ) ^ d := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  -- First show `2 * (Nat.log 2 n)^2 ≤ n`
  have hlog2 : 2 * (Nat.log 2 n) ^ 2 ≤ n := by
    set L := Nat.log 2 n
    have hL7 : 7 ≤ L := by
      have : 2 ^ 7 ≤ n := by omega
      exact (𝕔 (by decide) (by omega)).mpr this
    have hpow : ∀ m : ℕ, 7 ≤ m → 2 * m ^ 2 ≤ 2 ^ m := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases h6 : m = 6
        · subst h6; decide
        · have h1 := ih (by omega)
          have h2 : (m + 1) ^ 2 ≤ 2 * m ^ 2 := by nlinarith
          calc 2 * (m + 1) ^ 2 ≤ 2 * (2 * m ^ 2) := 𝓇 2 h2
            _ ≤ 2 * 2 ^ m := 𝓇 2 h1
            _ = 2 ^ (m + 1) := by rw [pow_succ, mul_comm]
    exact (hpow L hL7).trans (𝓾 2 (by omega))
  have hd2 : 2 * d ^ 2 ≤ n := (𝓇 2 (𝓿 hd 2)).trans hlog2
  -- By induction on `d`, `(n)_d / n^d ≥ 1 - d^2 / n`
  have hprod : ∀ k : ℕ, k ≤ d → 1 - (k : ℝ) ^ 2 / (n : ℝ) ≤ ((n.descFactorial k : ℕ) : ℝ) / (n : ℝ) ^ k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : k ≤ n := by nlinarith
      have hstep : ((n.descFactorial (k + 1) : ℕ) : ℝ) / (n : ℝ) ^ (k + 1) =
          (((n.descFactorial k : ℕ) : ℝ) / (n : ℝ) ^ k) * (1 - (k : ℝ) / (n : ℝ)) := by
        rw [𝔖, 𝓣, 𝓱 hk_le, pow_succ]
        field_simp [hn_pos.ne']
      rw [hstep]
      have h1 : 0 ≤ 1 - (k : ℝ) / (n : ℝ) := by
        have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le
        rw [sub_nonneg, div_le_one hn_pos]; exact this
      have h2 := ih (by omega)
      calc 1 - ((k + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ)
          ≤ (1 - (k : ℝ) ^ 2 / (n : ℝ)) * (1 - (k : ℝ) / (n : ℝ)) := by
            have hkn : (k : ℝ) ^ 2 * (k : ℝ) ≥ 0 := by positivity
            have hdiff : (1 - (k : ℝ) ^ 2 / (n : ℝ)) * (1 - (k : ℝ) / (n : ℝ)) -
                (1 - ((k + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ)) =
                ((k : ℝ) + 1) / (n : ℝ) + (k : ℝ) ^ 3 / (n : ℝ) ^ 2 := by
              push_cast; field_simp [hn_pos.ne']; ring
            have hpos : 0 ≤ ((k : ℝ) + 1) / (n : ℝ) + (k : ℝ) ^ 3 / (n : ℝ) ^ 2 := by positivity
            linarith
        _ ≤ (((n.descFactorial k : ℕ) : ℝ) / (n : ℝ) ^ k) * (1 - (k : ℝ) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right h2 h1
  have hhd := hprod d le_rfl
  have hd2R : (d : ℝ) ^ 2 / (n : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
    have hnat : d ^ 2 * 2 ≤ 1 * n := by omega
    exact_mod_cast hnat
  linarith

/-- For `d ≥ 360`, `(d : ℝ) ^ 2 * (2 : ℝ) ^ (-(d : ℝ) / 18) ≤ 1 / 2`. -/
private lemma sq_mul_two_rpow_le_half {d : ℕ} (hd : 360 ≤ d) :
    (d : ℝ) ^ 2 * (2 : ℝ) ^ (-(d : ℝ) / 18) ≤ 1 / 2 := by
  have hpow : ∀ k : ℕ, 20 ≤ k → 2 * (18 * k + 18) ^ 2 ≤ 2 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h19 : k = 19
      · subst h19; norm_num
      · have h1 := ih (by omega)
        have h2 : (18 * (k + 1) + 18) ^ 2 ≤ 2 * (18 * k + 18) ^ 2 := by nlinarith
        calc 2 * (18 * (k + 1) + 18) ^ 2 ≤ 2 * (2 * (18 * k + 18) ^ 2) := 𝓇 2 h2
          _ ≤ 2 * 2 ^ k := 𝓇 2 h1
          _ = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
  set k := d / 18
  have hk20 : 20 ≤ k := by omega
  have hd_le : d ≤ 18 * k + 18 := by omega
  have h1 : 2 * (d : ℝ) ^ 2 ≤ (2 : ℝ) ^ k := by
    have : 2 * d ^ 2 ≤ 2 ^ k := (𝓇 2 (𝓿 hd_le 2)).trans (hpow k hk20)
    exact_mod_cast this
  have h2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ ((d : ℝ) / 18) := by
    rw [← 𝓩]
    refine 𝔮 (by norm_num) ?_
    have : (18 * k : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.mul_div_le d 18
    linarith
  have h3 : 2 * (d : ℝ) ^ 2 ≤ (2 : ℝ) ^ ((d : ℝ) / 18) := h1.trans h2
  have h4 : (2 : ℝ) ^ (-(d : ℝ) / 18) = ((2 : ℝ) ^ ((d : ℝ) / 18))⁻¹ := by
    rw [neg_div, ğ (by norm_num)]
  rw [h4]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((d : ℝ) / 18) := by positivity
  rw [← div_eq_mul_inv, div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Uniform summable tail bound: for `n ≥ 128` and `360 ≤ d ≤ Nat.log 2 n`,
`|layerSum n d| ≤ 4 * (d + 1) * (1 / 2) ^ (d / 2)`. -/
private lemma abs_layerSum_tail_le {n d : ℕ} [NeZero n] (hn : 128 ≤ n) (hd360 : 360 ≤ d)
    (hd : d ≤ Nat.log 2 n) :
    |layerSum n d| ≤ 4 * ((d : ℝ) + 1) * (1 / 2 : ℝ) ^ (d / 2) := by
  have hd_le_n : d ≤ n := hd.trans (Nat.log_le_self 2 n)
  have hrat := descFactorial_div_pow_ge_half hn hd
  have hdesc_pos : (0 : ℝ) < ((n.descFactorial d : ℕ) : ℝ) := by
    exact_mod_cast 𝔉.mpr hd_le_n
  have hinv_le : ((n : ℝ) ^ d / ((n.descFactorial d : ℕ) : ℝ)) ^ 2 ≤ 4 := by
    have h1 : (n : ℝ) ^ d / ((n.descFactorial d : ℕ) : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hdesc_pos]
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ d)).mp hrat
      linarith
    have h0 : 0 ≤ (n : ℝ) ^ d / ((n.descFactorial d : ℕ) : ℝ) := by positivity
    nlinarith
  have h2d_le_n : (2 : ℝ) ^ d ≤ (n : ℝ) := by
    have : 2 ^ d ≤ n := (𝕟 (by decide) hd).trans (𝓾 2 (by omega))
    exact_mod_cast this
  have herr_le : |errTerm n d| ≤ 4 * (d : ℝ) * (1 / 2 : ℝ) ^ (d / 2) := by
    have hbase := abs_errTerm_le (n := n) hd_le_n
    refine hbase.trans ?_
    have hsum_le :
        ∑ p ∈ (𝒬 (d + 1)).filter (fun p => 2 * p < d),
          (((d - 2 * p).factorial : ℝ) ^ 2 / ((2 : ℝ) ^ p * (p.factorial : ℝ))) *
            (n : ℝ) ^ (-(((d - 2 * p : ℕ) : ℝ) / 18)) ≤
        (d : ℝ) * (1 / 2 : ℝ) ^ (d / 2) := by
      have hterm (p : ℕ) (hp : p ∈ (𝒬 (d + 1)).filter (fun p => 2 * p < d)) :
          (((d - 2 * p).factorial : ℝ) ^ 2 / ((2 : ℝ) ^ p * (p.factorial : ℝ))) *
            (n : ℝ) ^ (-(((d - 2 * p : ℕ) : ℝ) / 18)) ≤ (1 / 2 : ℝ) ^ (d / 2) := by
        set t := d - 2 * p
        have ht_le_d : t ≤ d := 𝕤 d (2 * p)
        have hfac_le : (t.factorial : ℝ) ≤ (d : ℝ) ^ t := by
          have : t.factorial ≤ t ^ t := Nat.factorial_le_pow t
          have : t.factorial ≤ d ^ t := this.trans (𝓿 ht_le_d t)
          exact_mod_cast this
        have hn_rpow : (n : ℝ) ^ (-((t : ℝ) / 18)) ≤ ((2 : ℝ) ^ (-(d : ℝ) / 18)) ^ t := by
          have h1 : ((2 : ℝ) ^ d) ^ (-((t : ℝ) / 18)) = ((2 : ℝ) ^ (-(d : ℝ) / 18)) ^ t := by
            rw [← 𝓩 (2 : ℝ) d, ← 𝕭 (by norm_num),
              ← 𝓩 ((2 : ℝ) ^ (-(d : ℝ) / 18)) t, ← 𝕭 (by norm_num)]
            congr 1; ring
          rw [← h1]
          exact ġ (by positivity) h2d_le_n (by linarith [show (0 : ℝ) ≤ (t : ℝ) / 18 by positivity])
        have hpfac : (1 : ℝ) ≤ (p.factorial : ℝ) := by exact_mod_cast 𝓓 p
        have hp_le : 1 / ((2 : ℝ) ^ p * (p.factorial : ℝ)) ≤ (1 / 2 : ℝ) ^ p := by
          rw [one_div_pow]
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith [show (0 : ℝ) < (2 : ℝ) ^ p by positivity])
        have hsq := sq_mul_two_rpow_le_half hd360
        calc ((t.factorial : ℝ) ^ 2 / ((2 : ℝ) ^ p * (p.factorial : ℝ))) * (n : ℝ) ^ (-((t : ℝ) / 18))
            = (1 / ((2 : ℝ) ^ p * (p.factorial : ℝ))) * ((t.factorial : ℝ) ^ 2 * (n : ℝ) ^ (-((t : ℝ) / 18))) := by ring
          _ ≤ (1 / 2 : ℝ) ^ p * (((d : ℝ) ^ t) ^ 2 * ((2 : ℝ) ^ (-(d : ℝ) / 18)) ^ t) := by
                refine mul_le_mul hp_le ?_ (by positivity) (by positivity)
                exact mul_le_mul (pow_le_pow_left₀ (𝔂 _) hfac_le 2) hn_rpow (by positivity) (by positivity)
          _ = (1 / 2 : ℝ) ^ p * ((d : ℝ) ^ 2 * (2 : ℝ) ^ (-(d : ℝ) / 18)) ^ t := by
                rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm t 2]
          _ ≤ (1 / 2 : ℝ) ^ p * (1 / 2 : ℝ) ^ t := by
                exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsq t) (by positivity)
          _ = (1 / 2 : ℝ) ^ (p + t) := by rw [← pow_add]
          _ ≤ (1 / 2 : ℝ) ^ (d / 2) := by
                exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      calc _ ≤ ∑ _p ∈ (𝒬 (d + 1)).filter (fun p => 2 * p < d), (1 / 2 : ℝ) ^ (d / 2) := 𝓄 hterm
        _ = (((𝒬 (d + 1)).filter (fun p => 2 * p < d)).card : ℝ) * (1 / 2 : ℝ) ^ (d / 2) := by
              rw [𝒱, nsmul_eq_mul]
        _ ≤ (d : ℝ) * (1 / 2 : ℝ) ^ (d / 2) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hsub : (𝒬 (d + 1)).filter (fun p => 2 * p < d) ⊆ 𝒬 d := fun p hp => by
                rw [𝓁]; have := (𝒜.mp hp).2; omega
              exact_mod_cast (𝓡 hsub).trans_eq (č d)
    calc ((n : ℝ) ^ d / ((n.descFactorial d : ℕ) : ℝ)) ^ 2 * _
        ≤ 4 * ((d : ℝ) * (1 / 2 : ℝ) ^ (d / 2)) :=
          mul_le_mul hinv_le hsum_le (𝕢 fun _ _ => by positivity) (by norm_num)
      _ = 4 * (d : ℝ) * (1 / 2 : ℝ) ^ (d / 2) := by ring
  by_cases hev : Even d
  · have hsplit : layerSum n d = mainTerm n (d / 2) + errTerm n d := by
      dsimp only [errTerm]; rw [if_pos hev]; ring
    have h2m : 2 * (d / 2) = d := by obtain ⟨m, rfl⟩ := hev; omega
    have hmain_le : |mainTerm n (d / 2)| ≤ 4 * (1 / 2 : ℝ) ^ (d / 2) := by
      dsimp only [mainTerm]
      have hfac_pos : (0 : ℝ) < ((d / 2).factorial : ℝ) := by exact_mod_cast 𝓓 (d / 2)
      have hrat_nn : 0 ≤ (n : ℝ) ^ (3 * (d / 2)) * ((n - 1 : ℕ) : ℝ) ^ (d / 2) / ((n.descFactorial d : ℕ) : ℝ) ^ 2 := by positivity
      rw [h2m, abs_mul, abs_div, abs_pow, abs_of_pos hfac_pos, abs_of_nonneg hrat_nn]
      have h1 : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [h1]
      have hfac1 : (1 : ℝ) ≤ ((d / 2).factorial : ℝ) := by exact_mod_cast 𝓓 (d / 2)
      have hdiv_le : (1 / 2 : ℝ) ^ (d / 2) / ((d / 2).factorial : ℝ) ≤ (1 / 2 : ℝ) ^ (d / 2) :=
        div_le_self (by positivity) hfac1
      have hratio_le : (n : ℝ) ^ (3 * (d / 2)) * ((n - 1 : ℕ) : ℝ) ^ (d / 2) / ((n.descFactorial d : ℕ) : ℝ) ^ 2 ≤ 4 := by
        have hn1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast 𝕤 n 1
        calc (n : ℝ) ^ (3 * (d / 2)) * ((n - 1 : ℕ) : ℝ) ^ (d / 2) / ((n.descFactorial d : ℕ) : ℝ) ^ 2
            ≤ (n : ℝ) ^ (3 * (d / 2)) * (n : ℝ) ^ (d / 2) / ((n.descFactorial d : ℕ) : ℝ) ^ 2 := by
              gcongr
          _ = ((n : ℝ) ^ d / ((n.descFactorial d : ℕ) : ℝ)) ^ 2 := by
              rw [← pow_add, show 3 * (d / 2) + d / 2 = 2 * d by omega, div_pow, ← pow_mul, mul_comm d 2]
          _ ≤ 4 := hinv_le
      calc _ ≤ (1 / 2 : ℝ) ^ (d / 2) * 4 := mul_le_mul hdiv_le hratio_le (by positivity) (by positivity)
        _ = 4 * (1 / 2 : ℝ) ^ (d / 2) := by ring
    rw [hsplit]
    calc |mainTerm n (d / 2) + errTerm n d|
        ≤ |mainTerm n (d / 2)| + |errTerm n d| := abs_add_le _ _
      _ ≤ 4 * (1 / 2 : ℝ) ^ (d / 2) + 4 * (d : ℝ) * (1 / 2 : ℝ) ^ (d / 2) := add_le_add hmain_le herr_le
      _ = 4 * ((d : ℝ) + 1) * (1 / 2 : ℝ) ^ (d / 2) := by ring
  · have heq : layerSum n d = errTerm n d := by dsimp only [errTerm]; rw [if_neg hev]
    rw [heq]
    calc |errTerm n d| ≤ 4 * (d : ℝ) * (1 / 2 : ℝ) ^ (d / 2) := herr_le
      _ ≤ 4 * ((d : ℝ) + 1) * (1 / 2 : ℝ) ^ (d / 2) := by
          have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (d / 2) := by positivity
          nlinarith

/-- For fixed `d`, `((2k + 1)_d) / (2k + 1)^d → 1`. -/
private lemma tendsto_descFactorial_div_pow (d : ℕ) :
    Tendsto (fun k : ℕ => (((2 * k + 1).descFactorial d : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ d)
      atTop (𝓝 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hlin : Tendsto (fun k : ℕ => (1 : ℝ) - (d : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) atTop (𝓝 (1 - 0)) := by
      refine tendsto_const_nhds.sub ?_
      have hinf : Tendsto (fun k : ℕ => ((2 * k + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun k => by dsimp only [id]; omega) tendsto_id)
      exact tendsto_const_nhds.div_atTop hinf
    rw [sub_zero] at hlin
    have hmul := ih.mul hlin
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [𝔍 d] with k hk
    have hdk : d ≤ 2 * k + 1 := by omega
    have hn_ne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [𝔖, 𝓣, 𝓱 hdk, pow_succ]
    field_simp [hn_ne]

/-- For fixed `d`, `layerSum (2k + 1) d` converges to `(-1/2)^m / m!` if `d = 2m`, else `0`. -/
private lemma tendsto_layerSum_fixed (d : ℕ) :
    Tendsto (fun k : ℕ =>
        haveI : NeZero (2 * k + 1) := ⟨by omega⟩
        layerSum (2 * k + 1) d) atTop
      (𝓝 (if Even d then (-1 / 2 : ℝ) ^ (d / 2) / ((d / 2).factorial : ℝ) else 0)) := by
  have herr_tendsto : Tendsto (fun k : ℕ =>
      haveI : NeZero (2 * k + 1) := ⟨by omega⟩
      errTerm (2 * k + 1) d) atTop (𝓝 0) := by
    have hupper : Tendsto (fun k : ℕ =>
        (((2 * k + 1 : ℕ) : ℝ) ^ d / (((2 * k + 1).descFactorial d : ℕ) : ℝ)) ^ 2 *
          ∑ p ∈ (𝒬 (d + 1)).filter (fun p => 2 * p < d),
            (((d - 2 * p).factorial : ℝ) ^ 2 / ((2 : ℝ) ^ p * (p.factorial : ℝ))) *
              ((2 * k + 1 : ℕ) : ℝ) ^ (-(((d - 2 * p : ℕ) : ℝ) / 18))) atTop (𝓝 0) := by
      have hrat : Tendsto (fun k : ℕ => (((2 * k + 1 : ℕ) : ℝ) ^ d / (((2 * k + 1).descFactorial d : ℕ) : ℝ)) ^ 2)
          atTop (𝓝 ((1 : ℝ)⁻¹ ^ 2)) := by
        have h1 := (tendsto_descFactorial_div_pow d).inv₀ (by norm_num)
        exact (h1.congr fun k => by rw [inv_div]).pow 2
      have hsum : Tendsto (fun k : ℕ =>
          ∑ p ∈ (𝒬 (d + 1)).filter (fun p => 2 * p < d),
            (((d - 2 * p).factorial : ℝ) ^ 2 / ((2 : ℝ) ^ p * (p.factorial : ℝ))) *
              ((2 * k + 1 : ℕ) : ℝ) ^ (-(((d - 2 * p : ℕ) : ℝ) / 18))) atTop (𝓝 0) := by
        rw [show (0 : ℝ) = ∑ _p ∈ (𝒬 (d + 1)).filter (fun p => 2 * p < d), (0 : ℝ) by simp]
        refine tendsto_finsetSum _ fun p hp => ?_
        have h2p : 2 * p < d := (𝒜.mp hp).2
        have hexp : -(((d - 2 * p : ℕ) : ℝ) / 18) < 0 := by
          have : (0 : ℝ) < ((d - 2 * p : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 2 * p by omega)
          linarith
        have hinf : Tendsto (fun k : ℕ => ((2 * k + 1 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun k => by dsimp only [id]; omega) tendsto_id)
        have hrp := (tendsto_rpow_neg_atTop (neg_pos.mpr hexp)).comp hinf
        have hrp' : Tendsto (fun k : ℕ => ((2 * k + 1 : ℕ) : ℝ) ^ (-(((d - 2 * p : ℕ) : ℝ) / 18))) atTop (𝓝 0) :=
          hrp.congr fun k => by dsimp only [𝔋]; rw [neg_neg]
        simpa using hrp'.const_mul (((d - 2 * p).factorial : ℝ) ^ 2 / ((2 : ℝ) ^ p * (p.factorial : ℝ)))
      simpa using hrat.mul hsum
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [𝔍 d] with k hk
    have : NeZero (2 * k + 1) := ⟨by omega⟩
    exact abs_errTerm_le (n := 2 * k + 1) (by omega)
  by_cases hev : Even d
  · rw [if_pos hev]
    have h2m : 2 * (d / 2) = d := by obtain ⟨m, rfl⟩ := hev; omega
    have hmain : Tendsto (fun k : ℕ => mainTerm (2 * k + 1) (d / 2)) atTop
        (𝓝 ((-1 / 2 : ℝ) ^ (d / 2) / ((d / 2).factorial : ℝ))) := by
      dsimp only [mainTerm]
      have hratio : Tendsto (fun k : ℕ =>
          ((2 * k + 1 : ℕ) : ℝ) ^ (3 * (d / 2)) * (((2 * k + 1) - 1 : ℕ) : ℝ) ^ (d / 2) /
            (((2 * k + 1).descFactorial (2 * (d / 2)) : ℕ) : ℝ) ^ 2) atTop (𝓝 1) := by
        have h1 : Tendsto (fun k : ℕ => ((((2 * k + 1) - 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) ^ (d / 2))
            atTop (𝓝 (1 ^ (d / 2))) := by
          have hlin : Tendsto (fun k : ℕ => (1 : ℝ) - 1 / ((2 * k + 1 : ℕ) : ℝ)) atTop (𝓝 (1 - 0)) := by
            have hinf : Tendsto (fun k : ℕ => ((2 * k + 1 : ℕ) : ℝ)) atTop atTop :=
              tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun k => by dsimp only [id]; omega) tendsto_id)
            exact tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hinf)
          rw [sub_zero] at hlin
          refine (hlin.congr fun k => ?_).pow (d / 2)
          have hn_ne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          rw [show (2 * k + 1) - 1 = 2 * k by omega]; push_cast; field_simp [hn_ne]; ring
        have h2 : Tendsto (fun k : ℕ =>
            ((((2 * k + 1 : ℕ) : ℝ) ^ (2 * (d / 2)) / (((2 * k + 1).descFactorial (2 * (d / 2)) : ℕ) : ℝ))) ^ 2)
            atTop (𝓝 ((1 : ℝ)⁻¹ ^ 2)) :=
          (((tendsto_descFactorial_div_pow (2 * (d / 2))).inv₀ (by norm_num)).congr fun k => by rw [inv_div]).pow 2
        have h12 := h1.mul h2
        rw [one_pow, inv_one, one_pow, mul_one] at h12
        refine h12.congr' ?_
        filter_upwards [𝔍 d] with k hk
        have hn_ne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hd_ne : (((2 * k + 1).descFactorial (2 * (d / 2)) : ℕ) : ℝ) ≠ 0 := by
          exact_mod_cast (𝔉.mpr (by omega                     : 2 * (d / 2) ≤ 2 * k + 1)).ne'
        rw [div_pow, div_pow, ← pow_mul]
        have hpow_eq : ((2 * k + 1 : ℕ) : ℝ) ^ (2 * (d / 2) * 2) =
            ((2 * k + 1 : ℕ) : ℝ) ^ (3 * (d / 2)) * ((2 * k + 1 : ℕ) : ℝ) ^ (d / 2) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow_eq]; field_simp [hn_ne, hd_ne]
      simpa using hratio.const_mul ((-1 / 2 : ℝ) ^ (d / 2) / ((d / 2).factorial : ℝ))
    have hadd := hmain.add herr_tendsto
    rw [add_zero] at hadd
    exact hadd.congr fun k => by dsimp only [errTerm]; rw [if_pos hev]; ring
  · rw [if_neg hev]
    exact herr_tendsto.congr fun k => by dsimp only [errTerm]; rw [if_neg hev]

private lemma real_major_arc_tendsto :
    Tendsto
      (fun k : ℕ =>
        haveI : NeZero (2 * k + 1) := ⟨by omega⟩
        ∑ d ∈ 𝒬 (Nat.log 2 (2 * k + 1) + 1), layerSum (2 * k + 1) d)
      atTop (𝓝 (𝒩 (-(1 / 2        : ℝ)))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step 1: Exponential series `∑_{m=0}^{M-1} (-1/2)^m / m! → exp(-1/2)`
  have hexp_sum : HasSum (fun m : ℕ => (-1 / 2 : ℝ) ^ m / (m.factorial : ℝ)) (𝒩 (-(1 / 2 : ℝ))) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (-(1 / 2 : ℝ))
    simpa [Real.exp_eq_exp_ℝ, neg_div] using h
  -- Step 2: Summability of the tail `4 * (d + 1) * (1 / 2) ^ (d / 2)` by dominating with `100 * (4 / 5)^d`
  have htail_summable : Summable (fun d : ℕ => 4 * ((d : ℝ) + 1) * (1 / 2 : ℝ) ^ (d / 2)) := by
    have hgeom : Summable (fun d : ℕ => (100 : ℝ) * (4 / 5 : ℝ) ^ d) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 100
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun d => ?_) hgeom
    set m := d / 2
    have hd_le : d ≤ 2 * m + 1 := by omega
    have hdom_m : ∀ k : ℕ, 4 * ((2 * k + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k ≤ 80 * (16 / 25 : ℝ) ^ k := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih =>
        have hstep : ((2 * (k + 1) + 2 : ℕ) : ℝ) / ((2 * k + 2 : ℕ) : ℝ) ≤ 25 / 16 * 2 := by
          have hpos : (0 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := by positivity
          rw [div_le_iff₀ hpos]; push_cast; linarith
        by_cases hk : k ≤ 4
        · interval_cases k <;> norm_num
        · have hk5 : 5 ≤ k := by omega
          have hlin : (4 : ℝ) * ((2 * (k + 1) + 2 : ℕ) : ℝ) ≤ (32 / 25 : ℝ) * (4 * ((2 * k + 2 : ℕ) : ℝ)) := by
            push_cast
            have hkR : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk5
            linarith
          calc 4 * ((2 * (k + 1) + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1)
              ≤ (32 / 25 : ℝ) * (4 * ((2 * k + 2 : ℕ) : ℝ)) * ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ)) := by
                rw [pow_succ]; exact mul_le_mul_of_nonneg_right hlin (by positivity)
            _ = (16 / 25 : ℝ) * (4 * ((2 * k + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) := by ring
            _ ≤ (16 / 25 : ℝ) * (80 * (16 / 25 : ℝ) ^ k) := mul_le_mul_of_nonneg_left ih (by norm_num)
            _ = 80 * (16 / 25 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
    have h1 : 4 * ((d : ℝ) + 1) * (1 / 2 : ℝ) ^ m ≤ 4 * ((2 * m + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m := by
      have : (d : ℝ) + 1 ≤ ((2 * m + 2 : ℕ) : ℝ) := by exact_mod_cast (show d + 1 ≤ 2 * m + 2 by omega)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num)) (by positivity)
    have h2 : 80 * (16 / 25 : ℝ) ^ m ≤ 100 * (4 / 5 : ℝ) ^ d := by
      have hp : (4 / 5 : ℝ) ^ (2 * m + 1) ≤ (4 / 5 : ℝ) ^ d :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hd_le
      have heq : (4 / 5 : ℝ) ^ (2 * m + 1) = (4 / 5 : ℝ) * (16 / 25 : ℝ) ^ m := by
        rw [pow_succ, pow_mul]; norm_num; ring
      linarith [mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 100)]
    exact (h1.trans (hdom_m m)).trans h2
  -- Pick `M ≥ 180` (so `2 * M ≥ 360`) large enough for both `ε/3` bounds
  obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp hexp_sum.tendsto_sum_nat) (ε / 3) (by linarith)
  have htail_tendsto : 𝕩 (fun N : ℕ => ∑' d : ℕ, 4 * (((d + N : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ ((d + N) / 2))
      𝕬 (nhds 0) := by
    have h1 := tendsto_sum_nat_add (fun d : ℕ => 4 * ((d : ℝ) + 1) * (1 / 2 : ℝ) ^ (d / 2))
    simpa [add_comm] using h1
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp htail_tendsto) (ε / 3) (by linarith)
  set M := max 180 (max M₁ N₂)
  have hM_180 : 180 ≤ M := le_max_left _ _
  have hM_M1 : M₁ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM_N2 : N₂ ≤ 2 * M := by omega
  have hpart1 : |∑ m ∈ 𝒬 M, (-1 / 2 : ℝ) ^ m / (m.factorial : ℝ) - 𝒩 (-(1 / 2 : ℝ))| < ε / 3 := by
    simpa [𝔫] using hM₁ M hM_M1
  have hpart2 : ∑' d : ℕ, 4 * (((d + 2 * M : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ ((d + 2 * M) / 2) < ε / 3 := by
    have h := hN₂ (2 * M) hM_N2
    rw [𝔫, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => by positivity)] at h
    exact h
  -- Step 3: Finite prefix `∑_{d < 2*M} layerSum (2k+1) d → ∑_{m < M} (-1/2)^m / m!`
  have hprefix_lim :
      𝕩 (fun k : ℕ =>
          haveI : NeZero (2 * k + 1) := ⟨by omega⟩
          ∑ d ∈ 𝒬 (2 * M), layerSum (2 * k + 1) d)
        𝕬 (nhds (∑ m ∈ 𝒬 M, (-1 / 2                       : ℝ) ^ m / (m.factorial : ℝ))) := by
    have hsum := tendsto_finsetSum (𝒬 (2 * M)) fun d _ => tendsto_layerSum_fixed d
    have heq : (∑ d ∈ 𝒬 (2 * M),
        if Even d then (-1 / 2 : ℝ) ^ (d / 2) / ((d / 2).factorial : ℝ) else 0) =
        ∑ m ∈ 𝒬 M, (-1 / 2 : ℝ) ^ m / (m.factorial : ℝ) := by
      rw [← 𝓉]
      refine 𝓀 (fun d _ => d / 2) ?_ ?_ ?_ ?_
      · intro d hd; rw [𝓁]; have := 𝓁.mp (𝒜.mp hd).1; omega
      · intro d₁ h₁ d₂ h₂ heq
        obtain ⟨m₁, rfl⟩ := (𝒜.mp h₁).2
        obtain ⟨m₂, rfl⟩ := (𝒜.mp h₂).2
        omega
      · intro m hm
        exact ⟨2 * m, 𝒜.mpr ⟨𝓁.mpr (by have := 𝓁.mp hm; omega),
          ⟨m, by omega⟩⟩, by omega⟩
      · intro _ _; rfl
    rwa [heq] at hsum
  obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp hprefix_lim) (ε / 3) (by linarith)
  refine ⟨max K₁ (max 64 (2 ^ (2 * M))), fun k hk => ?_⟩
  have hk1 : K₁ ≤ k := (le_max_left _ _).trans hk
  have hk64 : 64 ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hkM : 2 ^ (2 * M) ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  have hn128 : 128 ≤ 2 * k + 1 := by omega
  have hlogM : 2 * M ≤ Nat.log 2 (2 * k + 1) :=
    (𝕔 (by decide) (by omega)).mpr (by omega)
  haveI : NeZero (2 * k + 1) := ⟨by omega⟩
  rw [𝔫]
  set A := ∑ d ∈ 𝒬 (2 * M), layerSum (2 * k + 1) d
  set B := ∑ d ∈ (𝒬 (Nat.log 2 (2 * k + 1) + 1)).filter (fun d => 2 * M ≤ d), layerSum (2 * k + 1) d
  set S := ∑ m ∈ 𝒬 M, (-1 / 2 : ℝ) ^ m / (m.factorial : ℝ)
  set E := 𝒩 (-(1 / 2 : ℝ))
  have hsplit : ∑ d ∈ 𝒬 (Nat.log 2 (2 * k + 1) + 1), layerSum (2 * k + 1) d = A + B := by
    have h1 := 𝓺 (𝒬 (Nat.log 2 (2 * k + 1) + 1))
      (fun d => d < 2 * M) (fun d => layerSum (2 * k + 1) d)
    have hlt : (𝒬 (Nat.log 2 (2 * k + 1) + 1)).filter (fun d => d < 2 * M) = 𝒬 (2 * M) := by
      ext d; simp only [𝒜, 𝓁]; omega
    have hge : (𝒬 (Nat.log 2 (2 * k + 1) + 1)).filter (fun d => ¬ d < 2 * M) =
        (𝒬 (Nat.log 2 (2 * k + 1) + 1)).filter (fun d => 2 * M ≤ d) := by
      ext d; simp only [𝒜, not_lt]
    rw [← h1, hlt, hge]
  have hpart3 : |A - S| < ε / 3 := by simpa [𝔫, A, S] using hK₁ k hk1
  have htail_le : |B| < ε / 3 := by
    calc |B| ≤ ∑ d ∈ (𝒬 (Nat.log 2 (2 * k + 1) + 1)).filter (fun d => 2 * M ≤ d),
            |layerSum (2 * k + 1) d| := 𝔶 _ _
      _ ≤ ∑ d ∈ (𝒬 (Nat.log 2 (2 * k + 1) + 1)).filter (fun d => 2 * M ≤ d),
            4 * ((d : ℝ) + 1) * (1 / 2 : ℝ) ^ (d / 2) := by
          refine 𝓄 fun d hd => ?_
          have h1 := 𝓁.mp (𝒜.mp hd).1
          have h2 := (𝒜.mp hd).2
          exact abs_layerSum_tail_le hn128 (by omega) (by omega)
      _ = ∑ j ∈ 𝒬 (Nat.log 2 (2 * k + 1) + 1 - 2 * M),
            4 * (((j + 2 * M : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ ((j + 2 * M) / 2) := by
          refine 𝓀 (fun d _ => d - 2 * M) ?_ ?_ ?_ ?_
          · intro d hd; rw [𝓁]
            have h1 := 𝓁.mp (𝒜.mp hd).1
            have h2 := (𝒜.mp hd).2; omega
          · intro d₁ h₁ d₂ h₂ heq
            have a1 := (𝒜.mp h₁).2; have a2 := (𝒜.mp h₂).2; omega
          · intro j hj
            refine ⟨j + 2 * M, 𝒜.mpr ⟨𝓁.mpr (by have := 𝓁.mp hj; omega),
              by omega⟩, by omega⟩
          · intro d hd; have h2 := (𝒜.mp hd).2
            rw [𝔃 h2]
      _ ≤ ∑' j : ℕ, 4 * (((j + 2 * M : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ ((j + 2 * M) / 2) := by
          let f : ℕ → ℝ := fun d => 4 * ((d : ℝ) + 1) * (1 / 2 : ℝ) ^ (d / 2)
          have hsh : Summable (fun j : ℕ => f (j + 2 * M)) :=
            (summable_nat_add_iff (2 * M)).mpr htail_summable
          exact hsh.sum_le_tsum _ (fun _ _ => by positivity)
      _ < ε / 3 := hpart2
  rw [hsplit]
  have htri : |A + B - E| ≤ |A - S| + |S - E| + |B| := by
    calc |A + B - E| = |(A - S) + (S - E) + B| := by ring_nf
      _ ≤ |(A - S) + (S - E)| + |B| := abs_add_le _ _
      _ ≤ |A - S| + |S - E| + |B| := by linarith [abs_add_le (A - S) (S - E)]
  linarith

end LatinSquareMajorArc

theorem OMA.latinGrowthMajorArc : OMA.R_LatinSquare_growthRateZn_R1_H1_R1.H1 := by
  dsimp only [OMA.R_LatinSquare_growthRateZn_R1_H1_R1.H1]
  refine (𝖈.continuousAt.tendsto.comp LatinSquareMajorArc.real_major_arc_tendsto).congr fun k => ?_
  dsimp only [𝔋]
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  exact (LatinSquareMajorArc.major_arc_eq_sum_layerSum ⟨k, rfl⟩).symm

end

-- Source: latinMinor.lean
-- Credit: @peters (minor-arc reduction and spectral estimates, PR #113170)
section

/-!
# Balanced sparse and medium characters for the minor arcs

For the unnormalized permutation Fourier transform on a cyclic group, translation of the range
annihilates every character whose coordinates have nonzero sum. Parseval and invariance under
permuting coordinates give a finite bound on any union or subset of large frequency orbits.
Their normalized cubic contribution has norm at most 1/n. The remaining two estimates concern
balanced, small-orbit characters, divided at one percent defect from a constant.

The Parseval and orbit argument follows Section 2 of Eberhard, Manners and Mrazović,
*Additive triples of bijections, or the toroidal semiqueens problem*.
https://arxiv.org/abs/1510.05987
-/

open Finset
open scoped BigOperators ComplexConjugate

namespace OMA.R_LatinSquare_growthRateZn_R1_H1_R1_H2_R1.Estimates

theorem castFinEquiv {n : ℕ} [NeZero n] (i : Fin n) :
    (i.val:ZMod n) = 𝒴 n i := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact 𝔗 (n := n+1) i

theorem characterFormula {n : ℕ} [NeZero n] (a : ZMod n) : 𝒡 a = 𝒶 (2*Real.pi*𝒨*(a.val:ℂ)/(n:ℂ)) := by
  rw [𝔈, ē]

set_option maxHeartbeats 1600000 in
/-- The nonzero-sum frequencies vanish. For any collection of the remaining frequencies whose
coordinate orbits satisfy the stated threshold, Parseval bounds the normalized cubic sum. -/
theorem spectralEstimates (n : ℕ) [NeZero n] :
    let F : (Fin n → ZMod n) → ℂ := fun r =>
      ∑ π : Equiv.Perm (Fin n), ∏ i, 𝒡 (r i * ((π i).val:ZMod n))
    let orbit (r : Fin n → ZMod n) := univ.image fun σ : Equiv.Perm (Fin n) => r ∘ σ
    (∀ r : Fin n → ZMod n, (∑ i, r i) ≠ 0 → F r = 0) ∧
    (∀ s : Finset (Fin n → ZMod n), (∀ r ∈ s, (n^n)^3 ≤ n.factorial^3*(orbit r).card) →
      ‖(∑ r ∈ s, F r^2*starRingEnd ℂ (F r))/((n:ℂ)*(n.factorial:ℂ)^3)‖ ≤ 1/(n:ℝ)) := by
  classical
  let phase (r v : Fin n → ZMod n) : ℂ := ∏ i, 𝒡 (r i*v i)
  let coefficient (r : Fin n → ZMod n) : ℂ :=
    ∑ π : Equiv.Perm (Fin n), phase r (fun i => ((π i).val:ZMod n))
  let frequencyOrbit (r : Fin n → ZMod n) : Finset (Fin n → ZMod n) :=
    univ.image fun σ : Equiv.Perm (Fin n) => r ∘ σ
  have phaseSub (r v w : Fin n → ZMod n) :
      phase r v * starRingEnd ℂ (phase r w) = phase r (fun i => v i-w i) := by
    unfold phase
    rw [map_prod, ← 𝓬]
    refine 𝓛 rfl fun i _ => ?_
    change 𝒡 (r i*v i)*starRingEnd ℂ (𝒡 (r i*w i)) = 𝒡 (r i*(v i-w i))
    rw [sub_eq_add_neg, mul_add, mul_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
  have phaseOrthogonal (v : Fin n → ZMod n) :
      (∑ r : Fin n → ZMod n, phase r v) = if ∀ i, v i=0 then (n:ℂ)^n else 0 := by
    unfold phase
    rw [← 𝓪 (fun i x => 𝒡 (x*v i))]
    have scalar (d : ZMod n) : (∑ a : ZMod n, 𝒡 (a*d)) = if d=0 then (n:ℂ) else 0 := by
      by_cases h : d = 0
      · simp [h, 𝓠]
      · rw [if_neg h]
        simpa only [AddChar.mulShift_apply, mul_comm] using AddChar.sum_eq_zero_of_ne_one (𝓳 n h)
    simp_rw [scalar]
    split_ifs with hv
    · simp [hv]
    · push Not at hv
      obtain ⟨i,hi⟩ := hv
      exact 𝓹 (mem_univ i) (if_neg hi)
  have permutationParseval :
      (∑ r : Fin n → ZMod n, ‖coefficient r‖^2) = (n:ℝ)^n*(n.factorial:ℝ) := by
    classical
    let V (π : Equiv.Perm (Fin n)) (i : Fin n) : ZMod n := (π i).val
    have hterm (r : Fin n → ZMod n) : coefficient r * starRingEnd ℂ (coefficient r) =
        ∑ t : Equiv.Perm (Fin n) × Equiv.Perm (Fin n), phase r (fun i => V t.1 i - V t.2 i) := by
      change (∑ π, phase r (V π)) * starRingEnd ℂ (∑ π, phase r (V π)) = _
      rw [map_sum, 𝓋, 𝓊]
      refine 𝒤 rfl fun π _ => ?_
      rw [𝒺]
      exact 𝒤 rfl fun τ _ => phaseSub r (V π) (V τ)
    have equal (π τ : Equiv.Perm (Fin n)) : (∀ i, V π i-V τ i = 0) ↔ π=τ := by
      constructor
      · intro hh
        ext i
        have val := congrArg 𝕓 (sub_eq_zero.mp (hh i))
        simpa only [V, 𝓆 (π i).isLt, 𝓆 (τ i).isLt] using val
      · rintro rfl i
        simp
    have hc : (∑ r : Fin n → ZMod n, coefficient r*starRingEnd ℂ (coefficient r)) = (n:ℂ)^n*(n.factorial:ℂ) := by
      simp_rw [hterm]
      rw [𝓽]
      simp_rw [phaseOrthogonal, equal]
      rw [𝓊]
      simp [𝓑, mul_comm]
    simp_rw [𝔦, 𝔎] at hc
    exact_mod_cast hc
  have coefficientReindex (r : Fin n → ZMod n) (σ : Equiv.Perm (Fin n)) :
      coefficient (r ∘ σ) = coefficient r := by
    classical
    let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := {
      toFun := fun π => σ.symm.trans π
      invFun := fun π => σ.trans π
      left_inv := fun π => by ext i; simp
      right_inv := fun π => by ext i; simp }
    unfold coefficient
    rw [← e.sum_comp (fun π : Equiv.Perm (Fin n) => phase r (fun i => ((π i).val:ZMod n)))]
    refine 𝒤 rfl fun π _ => ?_
    unfold phase
    rw [← Equiv.prod_comp σ (fun j => 𝒡 (r j * (((e π) j).val : ZMod n)))]
    simp [e]
  have orbitSquareBound (r : Fin n → ZMod n) :
      ((frequencyOrbit r).card:ℝ)*‖coefficient r‖^2 ≤ (n:ℝ)^n*(n.factorial:ℝ) := by
    classical
    have eq (s) (hs : s ∈ frequencyOrbit r) : coefficient s = coefficient r := by
      obtain ⟨σ,_,rfl⟩ := 𝒣.mp hs
      exact coefficientReindex r σ
    calc
      _ = ∑ s ∈ frequencyOrbit r, ‖coefficient r‖^2 := by simp
      _ = ∑ s ∈ frequencyOrbit r, ‖coefficient s‖^2 := 𝒤 rfl (fun s hs => by rw [eq s hs])
      _ ≤ ∑ s : Fin n → ZMod n, ‖coefficient s‖^2 := 𝔙
        (𝓘 _) (fun i _ _ => by positivity)
      _ = _ := permutationParseval
  have highCoefficient (r : Fin n → ZMod n)
      (h : (n^n)^3 ≤ n.factorial^3*(frequencyOrbit r).card) :
      ‖coefficient r‖ ≤ (n.factorial:ℝ)^2/(n:ℝ)^n := by
    let N := (n:ℝ)^n
    let A := (n.factorial:ℝ)
    let V := ((frequencyOrbit r).card:ℝ)
    have n0 : n ≠ 0 := NeZero.ne n
    have Npos : 0 < N := by dsimp [N]; positivity
    have Apos : 0 < A := by dsimp [A]; positivity
    have hv : N^3 ≤ A^3*V := by dsimp [N,A,V]; exact_mod_cast h
    have ob : V*‖coefficient r‖^2 ≤ N*A := orbitSquareBound r
    have hs : (N*‖coefficient r‖)^2 ≤ (A^2)^2 := by
      apply (mul_le_mul_iff_right₀ Npos).mp
      calc
        N*(N*‖coefficient r‖)^2 = N^3*‖coefficient r‖^2 := by ring
        _ ≤ (A^3*V)*‖coefficient r‖^2 := mul_le_mul_of_nonneg_right hv (by positivity)
        _ = A^3*(V*‖coefficient r‖^2) := by ring
        _ ≤ A^3*(N*A) := mul_le_mul_of_nonneg_left ob (by positivity)
        _ = N*(A^2)^2 := by ring
    have ht := (sq_le_sq₀ (mul_nonneg Npos.le (norm_nonneg _)) (sq_nonneg A)).mp hs
    exact (le_div_iff₀ Npos).mpr (by rwa [mul_comm])
  have highThirdMoment (s : Finset (Fin n → ZMod n))
      (h : ∀ r ∈ s, (n^n)^3 ≤ n.factorial^3*(frequencyOrbit r).card) :
      ‖(∑ r ∈ s, coefficient r^2*starRingEnd ℂ (coefficient r))/
        ((n:ℂ)*(n.factorial:ℂ)^3)‖ ≤ 1/(n:ℝ) := by
    classical
    let A := (n.factorial:ℝ)
    let N := (n:ℝ)^n
    have n0 : n ≠ 0 := NeZero.ne n
    have np : (0:ℝ) < n := by exact_mod_cast 𝒾 n0
    have Apos : 0 < A := by dsimp [A]; positivity
    have Npos : 0 < N := by dsimp [N]; positivity
    have ob : (∑ r ∈ s, ‖coefficient r‖^2) ≤ N*A := by
      rw [← permutationParseval]
      exact 𝔙 (𝓘 _) (fun i _ _ => by positivity)
    have lim : ‖∑ r ∈ s, coefficient r^2*starRingEnd ℂ (coefficient r)‖ ≤ A^3 := calc
      _ ≤ ∑ r ∈ s, ‖coefficient r^2*starRingEnd ℂ (coefficient r)‖ := norm_sum_le _ _
      _ = ∑ r ∈ s, ‖coefficient r‖^2*‖coefficient r‖ := by simp
      _ ≤ ∑ r ∈ s, ‖coefficient r‖^2*(A^2/N) := 𝓄
        (fun r hr => mul_le_mul_of_nonneg_left (highCoefficient r (h r hr)) (sq_nonneg _))
      _ = (∑ r ∈ s, ‖coefficient r‖^2)*(A^2/N) := (𝓋 ..).symm
      _ ≤ (N*A)*(A^2/N) := mul_le_mul_of_nonneg_right ob (by positivity)
      _ = _ := by field_simp [Npos.ne']
    rw [norm_div, norm_mul, norm_pow, 𝓏, 𝓏]
    calc
      _ ≤ A^3/((n:ℝ)*A^3) := div_le_div_of_nonneg_right lim (by positivity)
      _ = 1/(n:ℝ) := by field_simp [np.ne',Apos.ne']
  have zeroOffBalanced (r : Fin n → ZMod n) (h : ∑ i, r i ≠ 0) :
      coefficient r = 0 := by
    classical
    let T := Equiv.addRight (1:Fin n)
    let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := {
      toFun := fun π => π.trans T
      invFun := fun π => π.trans T.symm
      left_inv := fun π => by ext i; simp
      right_inv := fun π => by ext i; simp }
    have hc (s : Finset (Fin n)) : 𝒡 (∑ i ∈ s, r i) = ∏ i ∈ s, 𝒡 (r i) := by
      induction s using Ă with
      | empty => simp
      | @insert i s hi ih => simp [hi, AddChar.map_add_eq_mul, ih]
    have shifted (π : Equiv.Perm (Fin n)) :
        phase r (fun i => (((e π) i).val:ZMod n)) =
        phase r (fun i => ((π i).val:ZMod n)) * 𝒡 (∑ i, r i) := by
      unfold phase
      rw [hc, ← 𝓬]
      refine 𝓛 rfl fun i _ => ?_
      dsimp only
      have eq : (((e π) i).val : ZMod n) = ((π i).val:ZMod n) + 1 := by
        rw [castFinEquiv, castFinEquiv]
        change 𝒴 n (π i+1) = 𝒴 n (π i)+1
        rw [map_add, map_one]
      rw [eq, mul_add, mul_one, AddChar.map_add_eq_mul]
    have inv : coefficient r = coefficient r * 𝒡 (∑ i, r i) := by
      unfold coefficient
      calc
        (∑ π : Equiv.Perm (Fin n), phase r (fun i => ((π i).val:ZMod n))) =
            ∑ π : Equiv.Perm (Fin n), phase r (fun i => (((e π) i).val:ZMod n)) :=
          (e.sum_comp (fun π => phase r (fun i => ((π i).val:ZMod n)))).symm
        _ = _ := by simp_rw [shifted]; rw [𝓋]
    have hn : 𝒡 (∑ i, r i) ≠ 1 := by
      intro hh
      exact h (ė (hh.trans (𝒡 (N := n)).map_zero_eq_one.symm))
    have hz : coefficient r*(𝒡 (∑ i, r i)-1) = 0 := by linear_combination -inv
    exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hn)
  exact ⟨zeroOffBalanced, highThirdMoment⟩

end OMA.R_LatinSquare_growthRateZn_R1_H1_R1_H2_R1.Estimates

open Finset Filter
open scoped BigOperators Topology Classical

namespace OMA.R_LatinSquare_growthRateZn_R1_H1_R1_H2_R1.Estimates

theorem filterClassical {ι : Type*} (s : Finset ι) (p : ι → Prop) [d : DecidablePred p] :
    s.filter p = @Ć ι p (fun _ => Classical.propDecidable _) s :=
  @ą ι s p d (fun _ => Classical.propDecidable _)

theorem partitionThird {ι : Type*} [Fintype ι] (M B G S : ι → Prop)
    (w : ι → ℂ) (hz : ∀ i, ¬B i → w i=0) :
    (∑ i ∈ univ.filter M, w i) = (∑ i ∈ univ.filter (fun i => M i ∧ G i), w i) +
      (∑ i ∈ univ.filter (fun i => M i ∧ B i ∧ ¬G i ∧ S i), w i) +
      (∑ i ∈ univ.filter (fun i => M i ∧ B i ∧ ¬G i ∧ ¬S i), w i) := by
  simp only [𝓉]
  rw [← 𝓯, ← 𝓯]
  refine 𝒤 rfl fun i _ => ?_
  by_cases hm : M i <;> by_cases hb : B i <;> by_cases hg : G i <;> by_cases hs : S i <;>
    simp [hm,hb,hg,hs,hz]

theorem normMass {ι : Type*} (n : ℕ) (F : ι → ℂ) (s : Finset ι) :
    ‖(∑ r ∈ s, F r^2*starRingEnd ℂ (F r))/((n:ℂ)*(n.factorial:ℂ)^3)‖ ≤
      (∑ r ∈ s, ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3) := by
  rw [norm_div, norm_mul, norm_pow, 𝓏, 𝓏]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  exact 𝓄 (fun r _ => by simp [pow_succ])

set_option maxHeartbeats 600000 in
theorem splitEstimate {ι : Type*} [Fintype ι] (n : ℕ) (M B G S : ι → Prop) (F : ι → ℂ)
    (balanced : ∀ r, ¬B r → F r = 0)
    (high : ∀ s : Finset ι, (∀ r ∈ s, G r) →
      ‖(∑ r ∈ s, F r^2*starRingEnd ℂ (F r))/((n:ℂ)*(n.factorial:ℂ)^3)‖ ≤ 1/(n:ℝ)) :
    ‖(∑ r ∈ univ.filter M, F r^2*starRingEnd ℂ (F r))/((n:ℂ)*(n.factorial:ℂ)^3)‖ ≤
      1/(n:ℝ) + (∑ r ∈ univ.filter (fun r => M r ∧ B r ∧ ¬G r ∧ S r), ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3) +
        (∑ r ∈ univ.filter (fun r => M r ∧ B r ∧ ¬G r ∧ ¬S r), ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3) := by
  let w := fun r => F r^2*starRingEnd ℂ (F r)
  have hw : ∀ r, ¬B r → w r=0 := fun r hr => by
    have hf : F r=0 := balanced r hr
    simp [w,hf]
  rw [partitionThird M B G S w hw, add_div, add_div]
  refine (norm_add_le _ _).trans (add_le_add ?_ (normMass n F (univ.filter (fun r => M r ∧ B r ∧ ¬G r ∧ ¬S r))))
  refine (norm_add_le _ _).trans (add_le_add ?_ (normMass n F (univ.filter (fun r => M r ∧ B r ∧ ¬G r ∧ S r))))
  exact high (univ.filter (fun r => M r ∧ G r)) (fun r hr => (𝒜.mp hr).2.2)

set_option maxHeartbeats 1200000 in
theorem pointwiseSplit (n : ℕ) [NeZero n] (M S : (Fin n → ZMod n) → Prop) :
    let F : (Fin n → ZMod n) → ℂ := fun r =>
      ∑ π : Equiv.Perm (Fin n), ∏ i, 𝒡 (r i*((π i).val:ZMod n))
    let orbit (r : Fin n → ZMod n) := univ.image fun σ : Equiv.Perm (Fin n) => r ∘ σ
    let G (r : Fin n → ZMod n) := (n^n)^3 ≤ n.factorial^3*(orbit r).card
    let B (r : Fin n → ZMod n) := (∑ i, r i)=0
    ‖(∑ r ∈ univ.filter M, F r^2*starRingEnd ℂ (F r))/((n:ℂ)*(n.factorial:ℂ)^3)‖ ≤
      1/(n:ℝ) + (∑ r ∈ univ.filter (fun r => M r ∧ B r ∧ ¬G r ∧ S r), ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3) +
        (∑ r ∈ univ.filter (fun r => M r ∧ B r ∧ ¬G r ∧ ¬S r), ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3) := by
  intro F orbit G B
  obtain ⟨balanced, high⟩ := spectralEstimates n
  simpa only [filterClassical] using (splitEstimate n M B G S F balanced high)

end OMA.R_LatinSquare_growthRateZn_R1_H1_R1_H2_R1.Estimates

open Finset Filter OMA.R_LatinSquare_growthRateZn_R1_H1_R1_H2_R1.Estimates
open scoped BigOperators Topology Classical

namespace OMA.R_LatinSquare_growthRateZn_R1_H1_R1_H2_R1

/-- The absolute cubic mass of balanced characters between logarithmic defect and one percent defect,
after deleting the large permutation orbits. -/
def H1 : Prop :=
  Tendsto (fun k : ℕ =>
    let n : ℕ := 2*k+1
    let F : (Fin n → ZMod n) → ℂ := fun r =>
      ∑ π : Equiv.Perm (Fin n), ∏ i, 𝒡 (r i*((π i).val:ZMod n))
    let orbit (r : Fin n → ZMod n) := univ.image fun σ : Equiv.Perm (Fin n) => r ∘ σ
    let minor (r : Fin n → ZMod n) := ¬ ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ Nat.log 2 n
    let near (r : Fin n → ZMod n) := ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ n/100
    (∑ r ∈ univ.filter (fun r => minor r ∧ (∑ i, r i) = 0 ∧
      ¬ ((n^n)^3 ≤ n.factorial^3*(orbit r).card) ∧ near r), ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3)) atTop (𝓝 0)

/-- The absolute cubic mass of balanced characters separated from every constant by more than
one percent of the coordinates, after deleting the large permutation orbits. -/
def H2 : Prop :=
  Tendsto (fun k : ℕ =>
    let n : ℕ := 2*k+1
    let F : (Fin n → ZMod n) → ℂ := fun r =>
      ∑ π : Equiv.Perm (Fin n), ∏ i, 𝒡 (r i*((π i).val:ZMod n))
    let orbit (r : Fin n → ZMod n) := univ.image fun σ : Equiv.Perm (Fin n) => r ∘ σ
    let minor (r : Fin n → ZMod n) := ¬ ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ Nat.log 2 n
    let near (r : Fin n → ZMod n) := ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ n/100
    (∑ r ∈ univ.filter (fun r => minor r ∧ (∑ i, r i) = 0 ∧
      ¬ ((n^n)^3 ≤ n.factorial^3*(orbit r).card) ∧ ¬ near r), ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3)) atTop (𝓝 0)

section Proof

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_LatinSquare_growthRateZn_R1_H1_R1.H2 := by
  intro ha hb
  let mass (k : ℕ) (sparse : Bool) :=
    let n : ℕ := 2*k+1
    let F : (Fin n → ZMod n) → ℂ := fun r =>
      ∑ π : Equiv.Perm (Fin n), ∏ i, 𝒡 (r i*((π i).val:ZMod n))
    let orbit (r : Fin n → ZMod n) := univ.image fun σ : Equiv.Perm (Fin n) => r ∘ σ
    let minor (r : Fin n → ZMod n) := ¬ ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ Nat.log 2 n
    let near (r : Fin n → ZMod n) := ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ n/100
    (∑ r ∈ univ.filter (fun r => minor r ∧ (∑ i, r i) = 0 ∧
      ¬ ((n^n)^3 ≤ n.factorial^3*(orbit r).card) ∧ if sparse then near r else ¬ near r), ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3)
  change Tendsto (fun k => mass k true) atTop (𝓝 0) at ha
  change Tendsto (fun k => mass k false) atTop (𝓝 0) at hb
  have oddTop : Tendsto (fun k : ℕ => 2*k+1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with k hk using (by omega)
  have castTop : Tendsto (fun k : ℕ => ((2*k+1 : ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp oddTop
  have invn : Tendsto (fun k : ℕ => 1/((2*k+1 : ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop castTop
  have lim : Tendsto (fun k : ℕ => 1/((2*k+1 : ℕ):ℝ)+mass k true+mass k false) atTop (𝓝 0) := by
    simpa only [add_zero] using (invn.add ha).add hb
  unfold OMA.R_LatinSquare_growthRateZn_R1_H1_R1.H2
  refine squeeze_zero_norm (fun k => ?_) lim
  dsimp only
  simp_rw [← characterFormula]
  simpa [mass, filterClassical] using (pointwiseSplit (2*k+1)
    (fun r => ¬ ∃ c : ZMod (2*k+1), (univ.filter (fun i => r i ≠ c)).card ≤ Nat.log 2 (2*k+1))
    (fun r => ∃ c : ZMod (2*k+1), (univ.filter (fun i => r i ≠ c)).card ≤ (2*k+1)/100))

end Proof

end OMA.R_LatinSquare_growthRateZn_R1_H1_R1_H2_R1

end

-- Source: .oma/OrbitAverage.lean
section

open Finset
namespace OrbitAverage
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]

def occ (r : A → B) (j : B) := (univ.filter fun i => r i = j).card
noncomputable def cls (r : A → B) : Finset (A → B) := by
  classical exact univ.filter fun s => ∀ j, occ s j = occ r j

lemma occ_comp (r : A → B) (p : Equiv.Perm A) (j : B) : occ (r ∘ p) j = occ r j := by
  classical
  apply 𝔡 p
  simp [𝕦]

lemma mem_cls_iff (r s : A → B) : s ∈ cls r ↔ ∃ p : Equiv.Perm A, s = r ∘ p := by
  classical
  simp only [cls,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    have hh (j : B) : Nonempty ({i // s i = j} ≃ {i // r i = j}) := by
      apply 𝖁.mp
      simpa [occ, 𝓅] using h j
    let e := fun j => (hh j).some
    exact ⟨Equiv.ofFiberEquiv e, funext fun i => (Equiv.ofFiberEquiv_map e i).symm⟩
  · rintro ⟨p,rfl⟩; exact occ_comp r p

theorem average [DecidableEq A] (r : A → B) (g : (A → B) → ℂ) :
    ((cls r).card : ℂ) * (∑ p : Equiv.Perm A, g (r ∘ p)) =
      ((𝒢 A).factorial : ℂ) * ∑ s ∈ cls r, g s := by
  classical
  have row (s : A → B) (hs : s ∈ cls r) :
      (∑ p : Equiv.Perm A, g (s ∘ p)) = ∑ p : Equiv.Perm A, g (r ∘ p) := by
    obtain ⟨q,rfl⟩ := (mem_cls_iff _ _).1 hs
    exact Equiv.sum_comp (Equiv.mulLeft q) (fun p : Equiv.Perm A => g (r ∘ p))
  have col (p : Equiv.Perm A) : (∑ s ∈ cls r, g (s ∘ p)) = ∑ s ∈ cls r, g s := by
    let e : (A → B) ≃ (A → B) := { toFun := fun f => f ∘ p, invFun := fun f => f ∘ p.symm,
                                     left_inv := fun f => by ext; simp, right_inv := fun f => by ext; simp }
    apply 𝖓 e _ (fun _ _ => rfl)
    intro s; simp [cls, e, occ_comp]
  calc
    _ = ∑ s ∈ cls r, ∑ p : Equiv.Perm A, g (s ∘ p) := by
      symm; calc
        _ = ∑ _s ∈ cls r, ∑ p : Equiv.Perm A, g (r ∘ p) := sum_congr rfl row
        _ = _ := by simp
    _ = _ := by rw [sum_comm]; simp_rw [col]; simp [𝓑]

end OrbitAverage

end

-- Source: .oma/ProfileOrbit.lean
section

open Finset OrbitAverage
namespace ProfileOrbit
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem factorial_eq (r : A → B) :
    (cls r).card * (∏ j, (occ r j).factorial) = (𝒢 A).factorial := by
  classical
  have h := average r (fun s => if s = r then (1:ℂ) else 0)
  have hr : r ∈ cls r := (mem_cls_iff r r).mpr ⟨1,rfl⟩
  have hh : (∑ p : Equiv.Perm A, if r ∘ p = r then (1:ℂ) else 0) =
      (𝒢 {p : Equiv.Perm A // r ∘ p = r} : ℂ) := by simp [𝓅]
  simp only [hh, sum_ite_eq', hr, if_true, mul_one] at h
  rw [DomMulAct.stabilizer_card] at h
  simpa [occ, 𝓅] using (show (cls r).card *
    (∏ j, (𝒢 {a // r a = j}).factorial) = _ by exact_mod_cast h)

lemma sum_occ (r : A → B) : ∑ j, occ r j = 𝒢 A := by
  classical
  simpa [occ,𝓅] using (𝓗 (Equiv.sigmaFiberEquiv r))

theorem card_cls (r : A → B) : (cls r).card = 𝕫 univ (occ r) := by
  have h := Nat.multinomial_spec univ (occ r)
  rw [sum_occ] at h
  have hg := factorial_eq r
  rw [mul_comm, ← h] at hg
  exact Nat.eq_of_mul_eq_mul_left (prod_pos fun _ _ => 𝓓 _) hg

lemma pow_le_choose (a b : ℕ) (h : a ≤ b) : 2^a ≤ (a+b).choose a := by
  induction a generalizing b with
  | zero => simp
  | succ a ih =>
    have hba : a+1 ≤ b := h
    have h1 := ih b (by omega)
    have hh : (a+(a+1)).choose (a+1) = (a+(a+1)).choose a := by
      rw [← Nat.choose_symm (show a ≤ a+(a+1) by omega)]; congr 1 <;> omega
    have h2 := (ih (a+1) (by omega)).trans (hh.symm.le.trans
      (Nat.choose_le_choose (a+1) (show a+(a+1) ≤ a+b by omega)))
    rw [Nat.succ_add, Nat.choose_succ_succ, pow_succ]; exact (Nat.mul_two _).le.trans (Nat.add_le_add h1 h2)

/-- An orbit with no class larger than M grows at least exponentially in the defect. -/
lemma multinomial_ge {B : Type*} [DecidableEq B] (s : Finset B) (f : B → ℕ)
    (p : B) (hp : p ∉ s) (hmax : ∀ i ∈ s, f i ≤ f p) :
    2^(∑ i ∈ s, f i) ≤ 𝕫 (insert p s) f := by
  induction s using 𝓫 with
  | empty => simp
  | @insert a s ha ih =>
    have hap : a ≠ p := by grind
    have hps : p ∉ s := by grind
    have ho := ih hps (fun i hi => hmax _ (mem_insert_of_mem hi))
    rw [insert_comm, Nat.multinomial_insert (by grind : a ∉ insert p s), sum_insert ha, pow_add]
    refine 𝕯 (pow_le_choose _ _ ?_) ho
    rw [sum_insert hps]; exact (hmax a (mem_insert_self _ _)).trans (Nat.le_add_right _ _)

end ProfileOrbit

end

-- Source: .oma/Sparseval.lean
section

open Finset
namespace Sparseval

/-- A positive-radius bound directly from the support-counting identity, with no
complex integration or alternating sums. Here Q is the normalized L² mass. -/
theorem radius_bound {n m : ℕ} (hm : m ≤ n) (Q : ℕ → ℝ) (hQ : ∀ k, 0 ≤ Q k)
    (hcount : ∀ j ≤ n, ∑ k ∈ range (j+1), ((n-k).choose (j-k) : ℝ) * Q k =
      (n : ℝ)^j / j.factorial) {x : ℝ} (hx : 0 ≤ x) :
    Q m * x^m * (1+x)^(n-m) ≤ 𝒩 (n*x) := by
  have ht (i : ℕ) (hi : i ≤ n-m) :
      Q m * x^m * (x^i * ((n-m).choose i : ℝ)) ≤ (n*x)^(m+i) / (m+i).factorial := by
    have h := single_le_sum (f := fun k => ((n-k).choose (m+i-k) : ℝ) * Q k)
      (fun k _ => mul_nonneg (𝔂 _) (hQ k)) (show m ∈ range (m+i+1) by simp)
    rw [hcount _ (by omega), Nat.add_sub_cancel_left] at h
    calc
      _ = (((n-m).choose i : ℝ) * Q m) * x^(m+i) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h (pow_nonneg hx (m+i))
      _ = _ := by rw [mul_pow]; ring
  calc
    _ = ∑ i ∈ range (n-m+1), Q m * x^m * (x^i * ((n-m).choose i : ℝ)) := by
      rw [add_comm (1:ℝ), add_pow, mul_sum]; simp
    _ ≤ ∑ i ∈ range (n-m+1), (n*x)^(m+i) / (m+i).factorial :=
      sum_le_sum fun i hi => ht _ (by simpa using hi)
    _ ≤ ∑ i ∈ range (m+(n-m+1)), (n*x)^i / i.factorial := by
      rw [sum_range_add (fun i => (n*x)^i / (i.factorial : ℝ)) m (n-m+1)]
      exact le_add_of_nonneg_left (sum_nonneg fun i _ => by positivity)
    _ ≤ _ := ę (by positivity) _

/-- Optimizing the radius gives the correct square-root binomial exponential rate.
The form with x^m on the left avoids negative powers at m = 0. -/
theorem sparse_mass {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) (Q : ℕ → ℝ)
    (hQ : ∀ k, 0 ≤ Q k)
    (hcount : ∀ j ≤ n, ∑ k ∈ range (j+1), ((n-k).choose (j-k) : ℝ) * Q k =
      (n : ℝ)^j / j.factorial) :
    let x := 𝒰 ((m:ℝ)/n)
    Q m * x^m ≤ 𝒩 ((m:ℝ)/2 + m*x) := by
  dsimp only
  set x := 𝒰 ((m:ℝ)/n)
  have hx : 0 ≤ x := 𝓭 _
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm' : (m:ℝ) ≤ n := by exact_mod_cast hm
  have hsq : x^2 * n = m := by
    rw [𝓶 (by positivity            : (0:ℝ) ≤ m/n)]; field_simp
  have hl := Ĩ hx
  have hl' : x - x^2/2 ≤ 𝒪 (1+x) := by
    refine le_trans ?_ hl
    apply (le_div_iff₀ (by linarith : 0 < x + 2)).mpr
    nlinarith [pow_nonneg hx 3]
  have hr := radius_bound hm Q hQ hcount hx
  have he : (1+x)^(n-m) = 𝒩 (((n:ℝ)-m)*𝒪 (1+x)) := by
    rw [← 𝓱 hm, 𝓥, 𝕶 (by positivity)]
  rw [he] at hr
  apply (le_div_iff₀ (𝓢 _)).2 at hr
  rw [← 𝕴] at hr
  refine hr.trans (𝔀.mpr ?_)
  have hh := mul_le_mul_of_nonneg_left hl' (sub_nonneg.mpr hm')
  nlinarith [mul_nonneg (𝔂 m : (0:ℝ) ≤ m) (sq_nonneg x)]

end Sparseval

end

-- Source: .oma/SparsePointwise.lean
section

open Finset
open scoped BigOperators

namespace LatinSquare.SparsePointwise

variable {n : ℕ} [NeZero n]

noncomputable def coeff (s : Finset (Fin n)) (r : Fin n → ZMod n) : ℂ :=
  ∑ π : Equiv.Perm (Fin n), 𝒡 (∑ i ∈ s, r i * ((π i).val : ZMod n))

theorem coeff_actual (r : Fin n → ZMod n) : coeff univ r =
    ∑ π : Equiv.Perm (Fin n), ∏ i, 𝒡 (r i * ((π i).val : ZMod n)) := by
  apply 𝒤 rfl; intro π _
  generalize (univ : Finset (Fin n)) = s
  induction s using 𝓫 with
  | empty => simp
  | insert i s hi ih => simp [hi, AddChar.map_add_eq_mul, ih]

def bump (r : Fin n → ZMod n) (j : Fin n) (a : ZMod n) (i : Fin n) :=
  r i + if i = j then a else 0

/-- Eberhard–Manners–Mrazović (6.1), without division. -/
theorem contraction (s : Finset (Fin n)) (r : Fin n → ZMod n) {k : Fin n}
    (hk : k ∉ s) (ha : r k ≠ 0) :
    ((n - s.card : ℕ) : ℂ) * coeff (insert k s) r =
      -(∑ j ∈ s, coeff s (bump r j (r k))) := by
  classical
  let v (π : Equiv.Perm (Fin n)) (i : Fin n) : ZMod n := (π i).val
  let t (π : Equiv.Perm (Fin n)) (j : Fin n) := 𝒡
    ((∑ i ∈ s, r i * v π i) + r k * v π j)
  let T (j : Fin n) := ∑ π : Equiv.Perm (Fin n), t π j
  have orth (π : Equiv.Perm (Fin n)) : ∑ j, t π j = 0 := by
    simp only [t, AddChar.map_add_eq_mul, ← 𝒺]
    apply mul_eq_zero_of_right
    have hv (i : Fin n) : (i.val : ZMod n) = 𝒴 n i := by
      cases n with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ n => exact 𝔗 (n := n+1) i
    let e := π.trans (𝒴 n).toEquiv
    change ∑ i, 𝒡 (r k * ((π i).val : ZMod n)) = 0
    simp_rw [hv]
    change ∑ i, 𝒡 (r k * e i) = 0
    rw [e.sum_comp (fun x => 𝒡 (r k * x))]
    simpa only [AddChar.mulShift_apply, mul_comm] using
      AddChar.sum_eq_zero_of_ne_one (𝓳 n ha)
  have zero : ∑ j, T j = 0 := by
    simp only [T]; rw [𝓽]; simp [orth]
  have inside (j) (hj : j ∈ s) : T j = coeff s (bump r j (r k)) := by
    unfold T coeff
    refine 𝒤 rfl fun π _ => ?_
    unfold t
    apply congrArg (𝒡 (N := n))
    simp [bump, add_mul, 𝓯, ite_mul, hj, v]
  have outside (j) (hj : j ∉ s) : T j = coeff (insert k s) r := by
    let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := {
      toFun := fun π => (Equiv.swap k j).trans π
      invFun := fun π => (Equiv.swap k j).trans π
      left_inv := fun π => by ext; simp
      right_inv := fun π => by ext; simp }
    change (∑ π, t π j) = ∑ π, 𝒡 (∑ i ∈ insert k s, r i * v π i)
    rw [← e.sum_comp (fun π => 𝒡 (∑ i ∈ insert k s, r i * v π i))]
    refine 𝒤 rfl fun π _ => ?_
    rw [𝕣 hk, add_comm]
    have eqi (i) (hi : i ∈ s) : v (e π) i = v π i := by
      simp [v, e, Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hi hk) (ne_of_mem_of_not_mem hi hj)]
    rw [show (∑ i ∈ s, r i * v (e π) i) = ∑ i ∈ s, r i * v π i from
      𝒤 rfl (fun i hi => congrArg (fun x => r i * x) (eqi i hi))]
    simp [t, v, e]
  have h := 𝖗 s T
  rw [zero, 𝒤 rfl inside, 𝒤 rfl (fun j hj => outside j (mem_compl.mp hj))] at h
  simp only [sum_const, nsmul_eq_mul, card_compl, 𝒦] at h
  linear_combination h

/-- Odd-order groups admit a pivot cancelling at most half the nonzero frequencies. -/
theorem pivot (hn : Odd n) (s : Finset (Fin n)) (hs : s.Nonempty) (r : Fin n → ZMod n)
    (hr : ∀ i ∈ s, r i ≠ 0) : ∃ k ∈ s, 2 * (s.filter (fun i => r i = -r k)).card ≤ s.card := by
  classical
  let A (k : Fin n) := s.filter (fun i => r i = -r k)
  obtain ⟨k,hk,hmin⟩ := s.exists_min_image (fun k => (A k).card) hs
  refine ⟨k,hk,?_⟩
  change 2 * (A k).card ≤ s.card
  by_cases he : (A k).Nonempty
  · obtain ⟨j,hj⟩ := he
    obtain ⟨hjs,hjk⟩ := mem_filter.mp hj
    have hneq : -r k ≠ r k := by
      intro hh
      rcases (Ĕ _).mp hh with hh|hh
      · exact hr k hk hh
      · obtain ⟨x,hx⟩ := hn; omega
    have hd : Disjoint (A k) (A j) := by
      apply 𝒧.mpr
      intro i hi hij
      have h1 := (mem_filter.mp hi).2
      have h2 := (mem_filter.mp hij).2
      simp only [hjk, neg_neg] at h2
      exact hneq (h1.symm.trans h2)
    have hsub : A k ∪ A j ⊆ s := union_subset (filter_subset ..) (filter_subset ..)
    have hcard := card_le_card hsub
    rw [card_union_of_disjoint hd] at hcard
    have := hmin j hjs
    omega
  · simp [𝔣.mp he]

theorem coeff_erase {s : Finset (Fin n)} {j : Fin n} (hj : j ∈ s)
    (r : Fin n → ZMod n) (h : r j = 0) : coeff s r = coeff (s.erase j) r := by
  unfold coeff
  refine 𝒤 rfl fun π _ => ?_
  rw [← insert_erase hj, sum_insert (notMem_erase _ _), h, zero_mul, zero_add, erase_insert (notMem_erase _ _)]

/-- A convenient relaxed version of (6.2) for induction. -/
theorem step (hn : Odd n) (s : Finset (Fin n)) (hs : s.Nonempty) (r : Fin n → ZMod n)
    (hr : ∀ i ∈ s, r i ≠ 0) (u w : ℝ) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (h1 : ∀ (t : Finset (Fin n)) (a : Fin n → ZMod n), t.card = s.card-1 →
      (∀ i ∈ t, a i ≠ 0) → ‖coeff t a‖ ≤ u)
    (h2 : ∀ (t : Finset (Fin n)) (a : Fin n → ZMod n), t.card = s.card-2 →
      (∀ i ∈ t, a i ≠ 0) → ‖coeff t a‖ ≤ w) :
    ((n:ℝ) - s.card + 1) * ‖coeff s r‖ ≤ (s.card:ℝ)*u + (s.card:ℝ)/2*w := by
  classical
  obtain ⟨k,hk,hkcard⟩ := pivot hn s hs r hr
  let t := s.erase k
  have ht : t.card = s.card - 1 := card_erase_of_mem hk
  have hc := contraction t r (k := k) (notMem_erase _ _) (hr k hk)
  rw [show insert k t = s from insert_erase hk] at hc
  have hnorm := congrArg norm hc
  simp only [norm_mul, norm_natCast, norm_neg] at hnorm
  have hcn : s.card ≤ n := by simpa using card_le_univ s
  have hspos := hs.card_pos
  have hc' : ((n-t.card:ℕ):ℝ) = (n:ℝ)-s.card+1 := by
    rw [ht, 𝓱 (by omega), 𝓱 (by omega : 1 ≤ s.card)]
    push_cast; ring
  rw [hc'] at hnorm
  let p (j : Fin n) := r j = -r k
  have hterm (j) (hj : j ∈ t) : ‖coeff t (bump r j (r k))‖ ≤ u + (if p j then w else 0) := by
    have hjs := (mem_erase.mp hj).2
    by_cases hp : p j
    · rw [if_pos hp, coeff_erase hj _ (by simp [bump, show r j = -r k from hp])]
      apply le_trans (h2 _ _ (by rw [card_erase_of_mem hj, ht]; omega) ?_) (by linarith)
      intro i hi
      obtain ⟨hij,hit⟩ := mem_erase.mp hi
      simpa [bump,hij] using hr i ((mem_erase.mp hit).2)
    · rw [if_neg hp, add_zero]
      apply h1 _ _ ht
      intro i hi
      by_cases hij : i=j
      · subst i; simpa [p, bump, add_eq_zero_iff_eq_neg] using hp
      · simpa [bump,hij] using hr i ((mem_erase.mp hi).2)
  have hsub : t.filter p ⊆ s.filter p := filter_subset_filter _ (erase_subset _ _)
  have hpcard := card_le_card hsub
  have hhalf : ((t.filter p).card:ℝ)*2 ≤ s.card := by
    exact_mod_cast (show (t.filter p).card*2 ≤ s.card by change 2*(s.filter p).card ≤ s.card at hkcard; omega)
  calc
    _ = _ := hnorm
    _ ≤ ∑ j ∈ t, ‖coeff t (bump r j (r k))‖ := norm_sum_le ..
    _ ≤ ∑ j ∈ t, (u + (if p j then w else 0)) := sum_le_sum hterm
    _ = (t.card:ℝ)*u + ((t.filter p).card:ℝ)*w := by
      rw [sum_add_distrib, ← 𝓉 p (fun _ => w)]
      simp [nsmul_eq_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast (show t.card ≤ s.card by omega)) hu)
      (mul_le_mul_of_nonneg_right (by linarith) hw)

noncomputable def B (n : ℕ) : ℕ → ℝ
  | 0 => n.factorial
  | m+1 => B n m * (17/20) * 𝒰 (((m+1 : ℕ):ℝ)/n)

lemma B_nonneg (n m : ℕ) : 0 ≤ B n m := by
  induction m with
  | zero => simp [B]
  | succ m ih => rw [B]; positivity

private lemma numeric (N M : ℝ) (hN : 0 < N) (hm : 2 ≤ M) (hl : M*100 ≤ N)
    (small : M = 2 ∨ 3 ≤ M) :
    let x := 𝒰 ((M-1)/N)
    let y := 𝒰 (M/N)
    M*((if M=2 then 0 else 1)*(17/20)*x + 1/2) ≤
      (N-M+1)*(17/20)^2*x*y := by
  dsimp only
  let x := 𝒰 ((M-1)/N)
  let y := 𝒰 (M/N)
  change M*((if M=2 then 0 else 1)*(17/20)*x + 1/2) ≤ (N-M+1)*(17/20)^2*x*y
  have hx : 0 ≤ x := 𝓭 _
  have hy : 0 ≤ y := 𝓭 _
  have xx : x^2 = (M-1)/N := 𝓶 (div_nonneg (by linarith) hN.le)
  have yy : y^2 = M/N := 𝓶 (div_nonneg (by linarith) hN.le)
  have ysmall : y ≤ 1/10 := by
    have : y^2 ≤ 1/100 := by rw [yy]; apply (div_le_iff₀ hN).mpr; linarith
    nlinarith
  suffices goal : y^2*((if M=2 then 0 else 1)*(17/20)*x+1/2) ≤ (99/100)*(17/20)^2*x*y by
    calc
      _ = N*(y^2*((if M=2 then 0 else 1)*(17/20)*x+1/2)) := by rw [yy]; field_simp
      _ ≤ N*((99/100)*(17/20)^2*x*y) := mul_le_mul_of_nonneg_left goal hN.le
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right (show N*(99/100) ≤ N-M+1 by linarith) (show 0 ≤ (17/20:ℝ)^2*x*y by positivity)
        linarith only [this]
  rcases small with he|he
  · rw [if_pos he]
    have hx' : 7/10*y ≤ x := by
      have hs : (7/10)^2*y^2 ≤ x^2 := by
        rw [xx, yy, ← mul_div_assoc]; apply div_le_div_of_nonneg_right _ hN.le; linarith
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hx' hy]
  · rw [if_neg (by linarith : M ≠ 2)]
    have hx' : 4/5*y ≤ x := by
      have hs : (4/5)^2*y^2 ≤ x^2 := by
        rw [xx, yy, ← mul_div_assoc]; apply div_le_div_of_nonneg_right _ hN.le; linarith
      nlinarith
    have hxy := mul_le_mul_of_nonneg_right hx' hy
    have hxy' := mul_le_mul_of_nonneg_right ysmall (mul_nonneg hx hy)
    nlinarith only [hxy,hxy',mul_nonneg hx hy]

theorem singleton_zero (k : Fin n) (r : Fin n → ZMod n) (hr : r k ≠ 0) :
    coeff {k} r = 0 := by
  have h := contraction ∅ r (k:=k) (by simp) hr
  simpa [NeZero.ne n] using h

theorem sparse_aux (hn : Odd n) (m : ℕ) (s : Finset (Fin n)) (hs : s.card = m)
    (r : Fin n → ZMod n) (hr : ∀ i ∈ s, r i ≠ 0) (hl : m*100 ≤ n) : ‖coeff s r‖ ≤ B n m := by
  classical
  induction m using Nat.strong_induction_on generalizing s r with
  | h m ih =>
    match m with
    | 0 => obtain rfl := card_eq_zero.mp hs; simp [coeff,B,𝓑]
    | 1 => obtain ⟨k,rfl⟩ := card_eq_one.mp hs; rw [singleton_zero k r (hr k (by simp)), norm_zero]; exact B_nonneg ..
    | k+2 =>
      let M : ℝ := (k:ℝ)+2
      let N : ℝ := n
      let x := 𝒰 ((M-1)/N)
      let y := 𝒰 (M/N)
      let c : ℝ := if M=2 then 0 else 1
      have hc : 0 ≤ c := by dsimp [c]; split <;> norm_num
      have hm : (s.card:ℝ) = M := by simp [hs,M]
      have hN : 0 < N := by dsimp [N]; exact_mod_cast NeZero.pos n
      have hM : M*100 ≤ N := by dsimp [N,M]; exact_mod_cast hl
      have hstep := step hn s (card_pos.mp (by omega)) r hr (c*B n (k+1)) (B n k)
        (mul_nonneg hc (B_nonneg ..)) (B_nonneg ..) (by
          intro t a ht ha
          have ht' : t.card = k+1 := by omega
          by_cases he : M=2
          · have hk : k=0 := by dsimp [M] at he; exact_mod_cast (show (k:ℝ)=0 by linarith)
            obtain ⟨i,rfl⟩ := card_eq_one.mp (show t.card=1 by omega)
            simp [c,he,singleton_zero i a (ha i (by simp))]
          · simpa [c,he] using ih (k+1) (by omega) t ht' a ha (by omega)) (by
          intro t a ht ha; exact ih k (by omega) t (by omega) a ha (by omega))
      rw [hm] at hstep
      have hnum := numeric N M hN (by dsimp [M]; linarith [𝔂 (α:=ℝ) k]) hM (by
        by_cases hk : k=0
        · left; simp [hk,M]
        · right
          dsimp [M]
          exact_mod_cast (show 3 ≤ k+2 by omega))
      change M*(c*(17/20)*x+1/2) ≤ (N-M+1)*(17/20)^2*x*y at hnum
      have b1 : B n (k+1) = B n k * (17/20) * x := by simp [B,x,M,N]; ring_nf <;> simp
      have b2 : B n (k+2) = B n (k+1) * (17/20) * y := by simp [B,y,M,N,𝕉]; ring_nf <;> simp
      have pos : 0 < N-M+1 := by linarith
      apply (le_of_mul_le_mul_left _ pos)
      calc
        (N-M+1)*‖coeff s r‖ ≤ _ := hstep
        _ = (M*(c*(17/20)*x+1/2))*B n k := by rw [b1]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hnum (B_nonneg ..)
        _ = (N-M+1)*B n (k+2) := by rw [b2,b1]; ring

lemma B_formula (n m : ℕ) : B n m = (n.factorial:ℝ)*(17/20)^m* 𝒰 ((m.factorial:ℝ)/(n:ℝ)^m) := by
  induction m with
  | zero => simp [B]
  | succ m ih =>
    rw [B, ih, pow_succ (17/20:ℝ), 𝓐, 𝓣, pow_succ (n:ℝ)]
    have he : (((m+1:ℕ):ℝ)*m.factorial) / ((n:ℝ)^m * n) =
        ((m.factorial:ℝ)/(n:ℝ)^m)*(((m+1:ℕ):ℝ)/n) := by ring
    rw [he, ě (by positivity)]
    ring

/-- Normalized pointwise bound for the permutation Fourier coefficient, with no implicit
constant and no lower cutoff on support size. -/
theorem pointwise (hn : Odd n) (r : Fin n → ZMod n) :
    let m := (univ.filter (fun i => r i ≠ 0)).card
    m*100 ≤ n →
    ‖(∑ π : Equiv.Perm (Fin n), ∏ i, 𝒡 (r i * ((π i).val : ZMod n))) /
        (n.factorial:ℂ)‖ ≤ (17/20:ℝ)^m * 𝒰 ((m.factorial:ℝ)/(n:ℝ)^m) := by
  classical
  let s := univ.filter (fun i => r i ≠ 0)
  intro m hl
  have h := sparse_aux hn s.card s rfl r (fun i hi => (mem_filter.mp hi).2) hl
  have he : coeff univ r = coeff s r := by
    unfold coeff
    refine 𝒤 rfl fun π _ => ?_
    apply congrArg (𝒡 (N:=n))
    exact (sum_subset (subset_univ s) (fun i _ hi => by
      have : r i = 0 := by simpa [s] using hi
      simp [this])).symm
  rw [← coeff_actual, he, norm_div, 𝓏]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [B_formula] at h
  change _ ≤ ((17/20:ℝ)^s.card * 𝒰 ((s.card.factorial:ℝ)/(n:ℝ)^s.card)) * n.factorial
  linarith only [h]

end LatinSquare.SparsePointwise

end

-- Source: .oma/SupportCount.lean
section

open Finset
open scoped BigOperators ComplexConjugate

namespace LatinSquare.SupportCount

variable {n : ℕ} [NeZero n]

noncomputable def coeff (r : Fin n → ZMod n) : ℂ :=
  ∑ π : Equiv.Perm (Fin n), ∏ i, 𝒡 (r i * ((π i).val : ZMod n))

def supp (r : Fin n → ZMod n) : Finset (Fin n) := univ.filter fun i => r i ≠ 0

noncomputable def Q (n : ℕ) [NeZero n] (k : ℕ) : ℝ :=
  ∑ r ∈ (univ : Finset (Fin n → ZMod n)).filter (fun r => (supp r).card = k),
    ‖coeff r‖ ^ 2 / (n.factorial : ℝ) ^ 2

omit [NeZero n] in
private theorem card_agree (s : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    ((univ : Finset (Equiv.Perm (Fin n))).filter
      (fun τ => ∀ i ∈ s, π i = τ i)).card = (n - s.card).factorial := by
  classical
  let T := (univ : Finset (Equiv.Perm (Fin n))).filter (fun τ => ∀ i ∈ s, π i = τ i)
  let S : Finset (Fin n) := sᶜ
  let rel (τ : T) : Equiv.Perm (Fin n) := τ.val.trans π.symm
  have hs (τ : T) : (rel τ).support ⊆ S := by
    intro i hi
    apply mem_compl.mpr
    intro his
    have ht := (mem_filter.mp τ.property).2 i his
    exact (Equiv.Perm.mem_support.mp hi) (by simp [rel, ← ht])
  let e : T ≃ Equiv.Perm S :=
    { toFun := fun τ => (rel τ).subtypePerm (Equiv.Perm.isInvariant_of_support_le (hs τ))
      invFun := fun σ => ⟨σ.ofSubtype.trans π, mem_filter.mpr ⟨mem_univ _, fun i hi => by
        rw [Equiv.trans_apply, Equiv.Perm.ofSubtype_apply_of_not_mem σ (show i ∉ S by simpa [S] using hi)]⟩⟩
      left_inv := fun τ => by
        apply Subtype.ext
        change (Equiv.Perm.ofSubtype ((rel τ).subtypePerm _) : Equiv.Perm (Fin n)).trans π = τ.val
        rw [Equiv.Perm.ofSubtype_subtypePerm _ (fun i hi => hs τ (Equiv.Perm.mem_support.mpr hi))]
        ext i
        simp [rel]
      right_inv := fun σ => by
        apply Equiv.ext
        intro i
        apply Subtype.ext
        simp [rel, Equiv.Perm.subtypePerm_apply, Equiv.Perm.ofSubtype_apply_of_mem σ i.property] }
  change T.card = _
  simpa [𝓑, S, đ] using 𝓗 e

private theorem fixed_support (s : Finset (Fin n)) :
    ∑ r ∈ (univ : Finset (Fin n → ZMod n)).filter (fun r => supp r ⊆ s), ‖coeff r‖ ^ 2 =
      (n : ℝ) ^ s.card * n.factorial * (n - s.card).factorial := by
  classical
  let T := (univ : Finset (Fin n → ZMod n)).filter (fun r => supp r ⊆ s)
  let e : (s → ZMod n) ≃ T :=
    { toFun := fun a => ⟨fun i => if h : i ∈ s then a ⟨i, h⟩ else 0,
        mem_filter.mpr ⟨mem_univ _, fun i hi => by
          by_contra hn
          simp [supp, hn] at hi⟩⟩
      invFun := fun r i => r.val i
      left_inv := fun a => by funext i; simp [i.property]
      right_inv := fun r => by
        apply Subtype.ext
        funext i
        by_cases hi : i ∈ s
        · simp [hi]
        · simp only [dif_neg hi]
          by_contra hn
          exact hi ((mem_filter.mp r.property).2 (by simpa [supp] using Ne.symm hn)) }
  let V (π : Equiv.Perm (Fin n)) (i : Fin n) : ZMod n := (π i).val
  let phase (a : s → ZMod n) (v : s → ZMod n) : ℂ := ∏ i, 𝒡 (a i * v i)
  have hcoeff (a : s → ZMod n) : coeff (e a).val = ∑ π : Equiv.Perm (Fin n), phase a (fun i => V π i) := by
    apply sum_congr rfl
    intro π _
    change (∏ i, 𝒡 ((e a).val i * V π i)) = ∏ i : s, 𝒡 (a i * V π i)
    calc
      _ = ∏ i ∈ s, 𝒡 ((e a).val i * V π i) := by
        symm
        exact 𝕗 (subset_univ _) (fun i _ hi => by simp [e, hi])
      _ = ∏ i : s, 𝒡 ((e a).val i * V π i) := (𝔘 s _).symm
      _ = _ := 𝓛 rfl fun i _ => by simp [e, i.property]
  have phaseSub (a v w : s → ZMod n) :
      phase a v * starRingEnd ℂ (phase a w) = phase a (fun i => v i - w i) := by
    unfold phase
    rw [map_prod, ← 𝓬]
    refine 𝓛 rfl fun i _ => ?_
    change 𝒡 (a i*v i)*starRingEnd ℂ (𝒡 (a i*w i)) = 𝒡 (a i*(v i-w i))
    rw [sub_eq_add_neg, mul_add, mul_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
  have phaseOrthogonal (v : s → ZMod n) :
      (∑ a : s → ZMod n, phase a v) = if ∀ i, v i=0 then (n:ℂ)^s.card else 0 := by
    unfold phase
    rw [← 𝓪 (fun i x => 𝒡 (x*v i))]
    have scalar (d : ZMod n) : (∑ a : ZMod n, 𝒡 (a*d)) = if d=0 then (n:ℂ) else 0 := by
      by_cases h : d = 0
      · simp [h, 𝓠]
      · rw [if_neg h]
        simpa only [AddChar.mulShift_apply, mul_comm] using AddChar.sum_eq_zero_of_ne_one (𝓳 n h)
    simp_rw [scalar]
    split_ifs with hv
    · simp [hv]
    · push Not at hv
      obtain ⟨i,hi⟩ := hv
      exact 𝓹 (mem_univ i) (if_neg hi)
  have hterm (a : s → ZMod n) : coeff (e a).val * starRingEnd ℂ (coeff (e a).val) =
      ∑ t : Equiv.Perm (Fin n) × Equiv.Perm (Fin n), phase a (fun i => V t.1 i - V t.2 i) := by
    rw [hcoeff, map_sum, 𝓋, 𝓊]
    refine 𝒤 rfl fun π _ => ?_
    rw [𝒺]
    exact 𝒤 rfl fun τ _ => phaseSub a (fun i => V π i) (fun i => V τ i)
  have agree (π τ : Equiv.Perm (Fin n)) : (∀ i : s, V π i - V τ i = 0) ↔ ∀ i ∈ s, π i = τ i := by
    constructor
    · intro hh i hi
      apply Fin.ext
      have val := congrArg 𝕓 (sub_eq_zero.mp (hh ⟨i, hi⟩))
      simpa only [V, 𝓆 (π i).isLt, 𝓆 (τ i).isLt] using val
    · intro hh i
      simp [V, hh i i.property]
  have hc : (∑ a : s → ZMod n, coeff (e a).val * starRingEnd ℂ (coeff (e a).val)) =
      (n:ℂ)^s.card * n.factorial * (n - s.card).factorial := by
    simp_rw [hterm]
    rw [𝓽]
    simp_rw [phaseOrthogonal, agree]
    rw [𝓊]
    simp_rw [← 𝓉, 𝒱, nsmul_eq_mul, card_agree]
    simp [𝓑, mul_comm, mul_left_comm, mul_assoc]
  simp_rw [𝔦, 𝔎] at hc
  have hr : (∑ a : s → ZMod n, ‖coeff (e a).val‖^2) =
      (n:ℝ)^s.card * n.factorial * (n - s.card).factorial := by exact_mod_cast hc
  rw [e.sum_comp (fun r => ‖coeff r.val‖^2)] at hr
  exact (𝖖 T (fun r => ‖coeff r‖^2)).symm.trans hr

theorem Q_nonneg (n : ℕ) [NeZero n] (k : ℕ) : 0 ≤ Q n k := by
  unfold Q
  exact 𝕢 fun r _ => by positivity

/-- Double-count a frequency of support size `k` once for each containing `j`-set. -/
theorem hcount (n : ℕ) [NeZero n] (j : ℕ) (hj : j ≤ n) :
    ∑ k ∈ range (j + 1), ((n - k).choose (j - k) : ℝ) * Q n k =
      (n : ℝ) ^ j / j.factorial := by
  classical
  let U : Finset (Fin n → ZMod n) := univ
  let S := (univ : Finset (Fin n)).powersetCard j
  let sz (r : Fin n → ZMod n) := (supp r).card
  let c (k : ℕ) : ℝ := (n - k).choose (j - k)
  let w (r : Fin n → ZMod n) : ℝ := ‖coeff r‖ ^ 2 / (n.factorial : ℝ) ^ 2
  calc
    _ = ∑ k ∈ range (j + 1), ∑ r ∈ U.filter (fun r => sz r = k), c (sz r) * w r := by
      apply sum_congr rfl
      intro k _
      change c k * (∑ r ∈ U.filter (fun r => sz r = k), w r) = _
      rw [mul_sum]
      exact sum_congr rfl fun r hr => by rw [(mem_filter.mp hr).2]
    _ = ∑ r ∈ U.filter (fun r => sz r ∈ range (j + 1)), c (sz r) * w r :=
      sum_fiberwise_eq_sum_filter U (range (j + 1)) sz (fun r => c (sz r) * w r)
    _ = ∑ r ∈ U, ∑ s ∈ S, if supp r ⊆ s then w r else 0 := by
      rw [sum_filter]
      apply sum_congr rfl
      intro r _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      by_cases hr : sz r ≤ j
      · rw [if_pos (mem_range.mpr (𝔰 hr))]
        dsimp [S, c, sz]
        rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) hr]
        simp
      · rw [if_neg (fun h => hr (Nat.le_of_lt_succ (mem_range.mp h)))]
        have he : S.filter (fun s => supp r ⊆ s) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro s hs
          obtain ⟨hs, hr'⟩ := mem_filter.mp hs
          exact hr ((card_le_card hr').trans (mem_powersetCard.mp hs).2.le)
        simp [he]
    _ = ∑ s ∈ S, ∑ r ∈ U.filter (fun r => supp r ⊆ s), w r := by
      rw [sum_comm]
      simp only [sum_filter]
    _ = ∑ _ ∈ S, (n : ℝ) ^ j * n.factorial * (n - j).factorial / (n.factorial : ℝ) ^ 2 := by
      apply sum_congr rfl
      intro s hs
      simp only [w, ← sum_div, U, fixed_support, (mem_powersetCard.mp hs).2]
    _ = _ := by
      have hc : (n.choose j : ℝ) * j.factorial * (n - j).factorial = n.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
      simp only [sum_const, S, card_powersetCard, card_univ, 𝒦, nsmul_eq_mul]
      have hn0 : (n.factorial : ℝ) ≠ 0 := by positivity
      have hj0 : (j.factorial : ℝ) ≠ 0 := by positivity
      field_simp
      calc
        _ = (n : ℝ) ^ j * ((n.choose j : ℝ) * j.factorial * (n - j).factorial) := by ring
        _ = _ := by rw [hc]

end LatinSquare.SupportCount

end

-- Source: .oma/SparseTail.lean
section

open Finset Filter
open scoped Topology

namespace SparseTail

private theorem factorial_upper {m : ℕ} (hm : 0 < m) :
    (m.factorial : ℝ) ≤ (2 * 𝒩 1 * m)^2 * ((m : ℝ) / 𝒩 1)^m := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : Stirling.stirlingSeq m ≤ 𝒩 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    have h := Stirling.stirlingSeq'_antitone (𝕹 k)
    change Stirling.stirlingSeq (k+1) ≤ Stirling.stirlingSeq 1 at h
    rw [Stirling.stirlingSeq_one] at h
    have hroot : (1 : ℝ) ≤ √2 := by
      calc
        (1 : ℝ) = √1 := by simp
        _ ≤ _ := Ĝ (by norm_num)
    exact h.trans (div_le_self (𝔕 _) hroot)
  unfold Stirling.stirlingSeq at hs
  apply (div_le_iff₀ (by positivity)).mp at hs
  refine hs.trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hroot : √(2 * (m : ℝ)) ≤ 2 * (m : ℝ) := by
    apply (𝔬 (by positivity)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hm1) (show (0:ℝ) ≤ m by positivity)]
  have he : (1 : ℝ) ≤ 𝒩 1 := by
    rw [← ī]
    exact 𝔀.mpr (by norm_num)
  have hb : (1 : ℝ) ≤ 2 * 𝒩 1 * m := by
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hm1)]
  calc
    _ ≤ 𝒩 1 * (2 * (m : ℝ)) := mul_le_mul_of_nonneg_left hroot (𝔕 _)
    _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 2 * 𝒩 1 * (m : ℝ) by positivity)]

/-- Multiplying normalized mass by the pointwise bound leaves only a polynomial
factor and a geometric factor. The exponential parts of Stirling and the mass
bound cancel at the radius `sqrt (m/n)`. -/
theorem scalar_bound {n m : ℕ} (hm : 0 < m) (hsparse : 100 * m ≤ n)
    (Q : ℕ → ℝ) (hQ : ∀ k, 0 ≤ Q k)
    (hcount : ∀ j ≤ n, ∑ k ∈ range (j+1), ((n-k).choose (j-k) : ℝ) * Q k =
      (n : ℝ)^j / j.factorial)
    {C U : ℝ} (hC : 0 ≤ C)
    (hU : U ≤ C * (17/20)^m * 𝒰 ((m.factorial : ℝ) / (n : ℝ)^m)) :
    Q m * U ≤ (2 * 𝒩 1 * C) * (m : ℝ) * ((17/20) * 𝒩 (1/10))^m := by
  have hn : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  set x := 𝒰 ((m:ℝ)/n)
  have hx : 0 ≤ x := 𝓭 _
  have hx2 : x^2 = (m:ℝ)/n := 𝓶 (by positivity)
  have hxsmall : x ≤ 1/10 := by
    apply (𝔬 (by norm_num)).2
    apply (div_le_iff₀ hn').2
    have h : (100 : ℝ) * m ≤ n := by exact_mod_cast hsparse
    linarith
  let t := x^m * 𝒩 (-(m:ℝ)/2)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht2 : t^2 = ((m : ℝ) / 𝒩 1)^m / (n : ℝ)^m := by
    calc
      t^2 = (x^2)^m * 𝒩 (-(m:ℝ)) := by
        dsimp [t]
        rw [mul_pow, ← pow_mul x, Nat.mul_comm m 2, pow_mul x, ← 𝓥]
        rw [show ((2 : ℕ) : ℝ) * (-(m : ℝ) / 2) = -(m : ℝ) by push_cast; ring]
      _ = _ := by
        rw [hx2, show -(m : ℝ) = (m : ℝ) * (-1) by ring, 𝓥, 𝕵, ← mul_pow, ← div_pow]
        congr 1
        ring
  have hf : 𝒰 ((m.factorial : ℝ)/(n:ℝ)^m) ≤ (2 * 𝒩 1 * m) * t := by
    apply (𝔬 (by positivity)).2
    rw [mul_pow, ht2, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (factorial_upper hm) (by positivity)
  have hmass : Q m * x^m ≤ 𝒩 ((m:ℝ)/2 + m*x) :=
    Sparseval.sparse_mass hn (by omega) Q hQ hcount
  have hprod : Q m * t ≤ 𝒩 ((m:ℝ)/10) := by
    calc
      _ = (Q m * x^m) * 𝒩 (-(m:ℝ)/2) := by dsimp [t]; ring
      _ ≤ 𝒩 ((m:ℝ)/2 + m*x) * 𝒩 (-(m:ℝ)/2) :=
        mul_le_mul_of_nonneg_right hmass (𝔕 _)
      _ ≤ _ := by
        rw [← 𝔪]
        exact 𝔀.mpr (by linarith [mul_le_mul_of_nonneg_left hxsmall hm'.le])
  calc
    _ ≤ Q m * (C * (17/20)^m * 𝒰 ((m.factorial : ℝ) / (n : ℝ)^m)) :=
      mul_le_mul_of_nonneg_left hU (hQ _)
    _ ≤ Q m * (C * (17/20)^m * ((2 * 𝒩 1 * m) * t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf (by positivity)) (hQ _)
    _ = (2 * 𝒩 1 * C * (m : ℝ) * (17/20)^m) * (Q m * t) := by ring
    _ ≤ (2 * 𝒩 1 * C * (m        : ℝ) * (17/20)^m) * 𝒩 ((m:ℝ)/10) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = _ := by
      rw [mul_pow, ← 𝓥]
      ring_nf

/-- Base two logarithms give a suitable moving lower cutoff. -/
theorem tendsto_log_two : Tendsto (Nat.log 2) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (2^k)] with n hn
  exact Nat.le_log_of_pow_le (by decide) hn

/-- The sparse portion above any diverging cutoff contributes a vanishing
normalized mass. Bounds are needed only eventually, allowing restriction to odd
orders or hypotheses that hold only once the order is large. -/
theorem sparse_tail_tendsto {l : Filter ℕ} {L : ℕ → ℕ} (hL : Tendsto L l atTop)
    (s : ℕ → Finset ℕ) (Q U : ℕ → ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hdata : ∀ᶠ n in l,
      (∀ k, 0 ≤ Q n k) ∧
      (∀ j ≤ n, ∑ k ∈ range (j+1), ((n-k).choose (j-k) : ℝ) * Q n k =
        (n : ℝ)^j / j.factorial) ∧
      (∀ m ∈ s n, L n ≤ m ∧ 0 < m ∧ 100*m ≤ n ∧ 0 ≤ U n m ∧
        U n m ≤ C * (17/20)^m * 𝒰 ((m.factorial : ℝ) / (n : ℝ)^m))) :
    Tendsto (fun n => ∑ m ∈ s n, Q n m * U n m) l (𝓝 0) := by
  let r : ℝ := (17/20) * 𝒩 (1/10)
  let g (m : ℕ) : ℝ := (2 * 𝒩 1 * C) * ((m : ℝ) * r^m)
  have hg0 (m : ℕ) : 0 ≤ g m := by dsimp [g, r]; positivity
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr : ‖r‖ < 1 := by
    rw [Ħ hr0]
    have h := ĭ (x := 1/10) (by norm_num) (by norm_num)
    dsimp [r]
    linarith
  have hg : Summable g := by
    apply Summable.mul_left
    simpa using (summable_pow_mul_geometric_of_norm_lt_one 1 hr)
  have hgt := (tendsto_sum_nat_add g).comp hL
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgt
  · filter_upwards [hdata] with n ⟨hQ, _, hs⟩
    exact sum_nonneg fun m hm => mul_nonneg (hQ m) (hs m hm).2.2.2.1
  · filter_upwards [hdata] with n ⟨hQ, hc, hs⟩
    calc
      _ ≤ ∑ m ∈ s n, g m := by
        refine sum_le_sum fun m hm => ?_
        obtain ⟨_, hmpos, hmn, _, hU⟩ := hs m hm
        simpa only [g, r, ← mul_assoc] using scalar_bound hmpos hmn (Q n) hQ hc hC hU
      _ = ∑ k ∈ (s n).image (fun m => m - L n), g (k + L n) := by
        rw [sum_image (f := fun k => g (k + L n)) (fun a ha b hb hab => by
          have hla := (hs a (𝓚.mp ha)).1
          have hlb := (hs b (𝓚.mp hb)).1
          omega)]
        exact sum_congr rfl fun m hm => by rw [𝔃 (hs m hm).1]
      _ ≤ _ := (hg.comp_injective (fun a b hab => by omega)).sum_le_tsum _ (fun k _ => hg0 _)

end SparseTail

end

-- Source: .oma/SparseActual.lean
section

open Finset Filter
open scoped BigOperators Topology

namespace LatinSquare.SparseActual

open SupportCount
variable {n : ℕ} [NeZero n]

/-- Translating every frequency by a constant changes the Fourier coefficient only by
an overall unit phase. -/
theorem norm_shift (r : Fin n → ZMod n) (c : ZMod n) :
    ‖coeff (fun i => r i + c)‖ = ‖coeff r‖ := by
  let g (i : Fin n) := 𝒡 (c * (i.val : ZMod n))
  have hg : ‖∏ i, g i‖ = 1 := by simp [g, 𝔈, Circle.norm_coe]
  unfold coeff
  simp_rw [add_mul, AddChar.map_add_eq_mul, prod_mul_distrib]
  have hπ (π : Equiv.Perm (Fin n)) : (∏ i, 𝒡 (c * ((π i).val : ZMod n))) = ∏ i, g i := Equiv.prod_comp π g
  simp_rw [hπ, ← sum_mul, norm_mul, hg, mul_one]

noncomputable def U (n m : ℕ) : ℝ := (17/20:ℝ)^m * 𝒰 ((m.factorial:ℝ)/(n:ℝ)^m)

def sizes (n : ℕ) := Icc (Nat.log 2 n + 1) (n/100)

private noncomputable def weight (r : Fin n → ZMod n) := (‖coeff r‖ / (n.factorial:ℝ))^3

private def defect (r : Fin n → ZMod n) (c : ZMod n) := (univ.filter (fun i => r i ≠ c)).card

private theorem one_center (c : ZMod n) :
    (∑ r ∈ univ.filter (fun r => defect r c ∈ sizes n), weight r) =
      ∑ r ∈ univ.filter (fun r : Fin n → ZMod n => (supp r).card ∈ sizes n), weight r := by
  classical
  let e := Equiv.addRight (fun _ : Fin n => c)
  have hdef (r : Fin n → ZMod n) : defect (e r) c = (supp r).card := by
    simp [e,defect,supp]
  have hw (r : Fin n → ZMod n) : weight (e r) = weight r := by
    unfold weight; rw [show e r = (fun i => r i + c) from rfl, norm_shift]
  rw [sum_filter, sum_filter, ← Equiv.sum_comp e (fun r => if defect r c ∈ sizes n then weight r else 0)]
  simp only [hdef, hw]

/-- Cover by the possible centers (without requiring uniqueness), gaining just the factor
`n` from the diagonal translation orbit. -/
private theorem all_centers (S : Finset (Fin n → ZMod n))
    (hs : ∀ r ∈ S, ∃ c, defect r c ∈ sizes n) :
    ∑ r ∈ S, weight r ≤ (n:ℝ) * ∑ r ∈ univ.filter (fun r : Fin n → ZMod n => (supp r).card ∈ sizes n), weight r := by
  classical
  let w (c : ZMod n) (r : Fin n → ZMod n) := if defect r c ∈ sizes n then weight r else 0
  have hp (c) (r) : 0 ≤ w c r := by dsimp [w,weight]; split <;> positivity
  calc
    _ ≤ ∑ r ∈ S, ∑ c, w c r := by
      refine sum_le_sum fun r hr => ?_
      obtain ⟨c,hc⟩ := hs r hr
      calc
        _ = w c r := (if_pos hc).symm
        _ ≤ _ := single_le_sum (fun i _ => hp i r) (mem_univ c)
    _ ≤ ∑ r, ∑ c, w c r := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun r _ _ => sum_nonneg (fun c _ => hp c r))
    _ = ∑ c : ZMod n, ∑ r ∈ univ.filter (fun r : Fin n → ZMod n => (supp r).card ∈ sizes n), weight r := by
      rw [sum_comm]; refine sum_congr rfl fun c _ => ?_
      simpa only [sum_filter, w] using one_center c
    _ = _ := by simp [nsmul_eq_mul, 𝓠]

theorem finite_bound (hn : Odd n) (S : Finset (Fin n → ZMod n))
    (hs : ∀ r ∈ S, (¬ ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ Nat.log 2 n) ∧
      ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ n/100) :
    (∑ r ∈ S, ‖coeff r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3) ≤ ∑ m ∈ sizes n, Q n m * U n m := by
  classical
  have hp : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hc := all_centers S (by
    intro r hr
    obtain ⟨hlo,c,hhi⟩ := hs r hr
    exact ⟨c,mem_Icc.mpr ⟨by have h := not_le.mp (fun h => hlo ⟨c,h⟩); exact h,hhi⟩⟩)
  have hmass : (∑ r ∈ univ.filter (fun r : Fin n → ZMod n => (supp r).card ∈ sizes n), weight r) ≤
      ∑ m ∈ sizes n, Q n m * U n m := by
    rw [← sum_fiberwise_eq_sum_filter univ (sizes n) (fun r : Fin n → ZMod n => (supp r).card) weight]
    refine sum_le_sum fun m hm => ?_
    unfold Q
    rw [sum_mul]
    refine sum_le_sum fun r hr => ?_
    have hsupp := (mem_filter.mp hr).2
    have hhi := (mem_Icc.mp hm).2
    have hle : m*100 ≤ n := by omega
    have hu := SparsePointwise.pointwise hn r (by change (supp r).card*100 ≤ n; rwa [hsupp])
    change ‖coeff r / (n.factorial:ℂ)‖ ≤ U n (supp r).card at hu
    rw [hsupp, norm_div, 𝓏] at hu
    calc
      _ = (‖coeff r‖^2/(n.factorial:ℝ)^2) * (‖coeff r‖/(n.factorial:ℝ)) := by unfold weight; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)
  calc
    _ = (∑ r ∈ S, weight r) / n := by simp only [weight, div_pow, ← sum_div]; ring
    _ ≤ _ := (div_le_iff₀ hp).mpr (hc.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hmass hp.le))

private noncomputable def Q' (n m : ℕ) : ℝ := if h : n=0 then 0 else
  haveI : NeZero n := ⟨h⟩
  Q n m

private theorem Q'_eq (n m : ℕ) [NeZero n] : Q' n m = Q n m := by simp [Q', NeZero.ne n]

private theorem tail : Tendsto (fun n => ∑ m ∈ sizes n, Q' n m * U n m) atTop (𝓝 0) := by
  apply SparseTail.sparse_tail_tendsto SparseTail.tendsto_log_two (sizes) Q' U (C:=1) (by norm_num)
  filter_upwards [eventually_ge_atTop 1] with n hn
  haveI : NeZero n := ⟨by omega⟩
  simp only [Q'_eq]
  refine ⟨Q_nonneg n, hcount n, ?_⟩
  intro m hm
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hm
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · unfold U; positivity
  · simp [U]

/-- The absolute cubic sum over *any* subset of the near-constant minor arcs vanishes
on the exact `n (n!)³` normalization. In particular one may impose the balance and
small-orbit filters without needing to prove that they are preserved by our cover. -/
theorem actual_tendsto (S : (k : ℕ) → Finset (Fin (2*k+1) → ZMod (2*k+1)))
    (hs : ∀ k r, r ∈ S k →
      (¬ ∃ c, (univ.filter (fun i => r i ≠ c)).card ≤ Nat.log 2 (2*k+1)) ∧
      ∃ c, (univ.filter (fun i => r i ≠ c)).card ≤ (2*k+1)/100) :
    Tendsto (fun k => (∑ r ∈ S k, ‖coeff r‖^3)/(((2*k+1:ℕ):ℝ)*((2*k+1).factorial:ℝ)^3))
      atTop (𝓝 0) := by
  have oddTop : Tendsto (fun k : ℕ => 2*k+1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with k hk using (by omega)
  refine squeeze_zero (fun k => by positivity) (fun k => ?_) (tail.comp oddTop)
  simpa only [𝔋, Q'_eq] using finite_bound (n:=2*k+1) ⟨k,by omega⟩ (S k) (hs k)

open scoped Classical in
/-- The exact `H1` statement (with balanced characters and small orbits). -/
theorem sparse_minor :
  Tendsto (fun k : ℕ =>
    let n : ℕ := 2*k+1
    let F : (Fin n → ZMod n) → ℂ := fun r =>
      ∑ π : Equiv.Perm (Fin n), ∏ i, 𝒡 (r i*((π i).val:ZMod n))
    let orbit (r : Fin n → ZMod n) := univ.image fun σ : Equiv.Perm (Fin n) => r ∘ σ
    let minor (r : Fin n → ZMod n) := ¬ ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ Nat.log 2 n
    let near (r : Fin n → ZMod n) := ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ n/100
    (∑ r ∈ univ.filter (fun r => minor r ∧ (∑ i, r i) = 0 ∧
      ¬ ((n^n)^3 ≤ n.factorial^3*(orbit r).card) ∧ near r), ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3)) atTop (𝓝 0) := by
  apply actual_tendsto
  intro k r hr
  obtain ⟨hm,_,_,hn⟩ := (mem_filter.mp hr).2
  exact ⟨hm,hn⟩

end LatinSquare.SparseActual

end

-- Source: .oma/ProfileCount.lean
section

open scoped BigOperators
open Finset Filter

namespace LatinSquare

/-- A frequency histogram with `n` slots and total weight `n`. -/
abbrev FrequencyProfile (n : ℕ) := {f : Fin n → Fin (n + 1) // ∑ i, (f i : ℕ) = n}

def profileSupport {n : ℕ} (f : Fin n → Fin (n + 1)) : ℕ :=
  (univ.filter (fun i => (f i : ℕ) ≠ 0)).card

noncomputable def profileOrbit {n : ℕ} (f : Fin n → Fin (n + 1)) : ℝ :=
  (n.factorial : ℝ) / ∏ i, (Nat.factorial (f i : ℕ) : ℝ)

private theorem factorial_mul_shifted (a b : ℕ) :
    (a + 1).factorial * (b + 1).factorial ≤ (a + b + 1).factorial := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) + 1 = (a + b + 1) + 1 by omega, 𝓐 (a + b + 1), 𝓐 (b + 1), mul_left_comm (a + 1).factorial]
    exact 𝕯 (by omega) ih

private theorem prod_factorial_shifted {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∏ i ∈ s, (f i + 1).factorial ≤ ((∑ i ∈ s, f i) + 1).factorial := by
  classical
  induction s using 𝓫 with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (𝓇 _ ih).trans (factorial_mul_shifted _ _)

private theorem profile_prod_factorial_le {n : ℕ} (f : FrequencyProfile n) :
    ∏ i, (f.1 i : ℕ).factorial ≤ (n - profileSupport f.1 + 1).factorial := by
  let s := univ.filter (fun i => (f.1 i : ℕ) ≠ 0)
  have hsum : ∑ i ∈ s, (f.1 i : ℕ) = n := by
    exact (sum_filter_of_ne fun _ _ h => h).trans f.2
  have hsum' : (∑ i ∈ s, ((f.1 i : ℕ) - 1)) = n - s.card := by
    rw [𝖍 s (g := fun _ => 1) (fun i hi =>
      𝕊.mpr (mem_filter.mp hi).2)]
    exact congrArg₂ (· - ·) hsum (by simp)
  have hprod : ∏ i ∈ s, (f.1 i : ℕ).factorial = ∏ i, (f.1 i : ℕ).factorial := by
    exact prod_filter_of_ne fun i _ h hi => h (by simp [hi])
  rw [← hprod, profileSupport, ← hsum']
  refine (le_of_eq (prod_congr rfl fun i hi => ?_)).trans
    (prod_factorial_shifted s (fun i => (f.1 i : ℕ) - 1))
  congr 1
  exact (𝔃 (𝕊.mpr (mem_filter.mp hi).2)).symm

/-- A uniform exponential bound on orbit size forces the support to have vanishing density. -/
theorem eventually_support_mul_le (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ f : FrequencyProfile n,
      profileOrbit f.1 ≤ 𝒩 (10 * (n : ℝ)) → A * profileSupport f.1 ≤ n := by
  obtain ⟨B, hB⟩ := exists_nat_gt (𝒩 (20 * (A : ℝ)))
  filter_upwards [eventually_ge_atTop (2 * A * (B + 1) + B)] with n hn f hf
  let k := profileSupport f.1
  have hk : k ≤ n := (card_filter_le _ _).trans (by simp)
  -- Bounding the denominator by `m!` leaves `n - m` factors, each at least `B`.
  let m := max (n - k + 1) B
  have hm₀ : B ≤ m := le_max_right _ _
  have hm₁ : n - k + 1 ≤ m := le_max_left _ _
  by_cases hk0 : k = 0
  · simp [← show k = profileSupport f.1 from rfl, hk0]
  have hmn : m ≤ n := max_le (by omega) (by omega)
  have hfact : m.factorial * B ^ (n - m) ≤ n.factorial := by
    have h := Nat.factorial_mul_pow_sub_le_factorial hmn
    exact (𝓇 _ (𝓿 hm₀ _)).trans h
  have hden : (∏ i, ((f.1 i : ℕ).factorial : ℝ)) ≤ (m.factorial : ℝ) := by
    exact_mod_cast (profile_prod_factorial_le f).trans (Nat.factorial_le hm₁)
  have hdenpos : 0 < ∏ i, ((f.1 i : ℕ).factorial : ℝ) :=
    prod_pos fun i _ => 𝓍.mpr (𝓓 _)
  have hcast : (m.factorial : ℝ) * (B : ℝ) ^ (n - m) ≤ (n.factorial : ℝ) := by exact_mod_cast hfact
  have hkexp : (B : ℝ) ^ (n - m) ≤ 𝒩 (10 * (n : ℝ)) := by
    apply le_trans _ hf
    apply (le_div_iff₀ hdenpos).mpr
    exact (mul_le_mul_of_nonneg_left hden (by positivity)).trans (by simpa [mul_comm] using hcast)
  have hlog : 20 * (A : ℝ) * ((n - m : ℕ) : ℝ) ≤ 10 * (n : ℝ) := by
    apply 𝔀.mp
    rw [Ĭ, 𝓩]
    exact (pow_le_pow_left₀ (𝔕 _) hB.le _).trans hkexp
  have hnat : 2 * A * (n - m) ≤ n := by
    have : ((2 * A * (n - m) : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hkm : k ≤ (n - m) + (B + 1) := by
    rcases le_total (n - k + 1) B with h | h
    · have : m = B := max_eq_right h
      omega
    · have : m = n - k + 1 := max_eq_left h
      omega
  have hh := 𝓇 (2 * A) hkm
  rw [Nat.mul_add, mul_assoc] at hh
  change A * k ≤ n
  omega

/-- The finite set of profiles whose permutation orbit has size at most `exp (10*n)`. -/
noncomputable def smallFrequencyProfiles (n : ℕ) : Finset (Fin n → Fin (n + 1)) := by
  classical
  exact univ.filter fun f => (∑ i, (f i : ℕ)) = n ∧ profileOrbit f ≤ 𝒩 (10 * (n : ℝ))

@[simp] theorem mem_smallFrequencyProfiles {n : ℕ} {f : Fin n → Fin (n + 1)} :
    f ∈ smallFrequencyProfiles n ↔
      (∑ i, (f i : ℕ)) = n ∧ profileOrbit f ≤ 𝒩 (10 * (n : ℝ)) := by
  classical
  simp [smallFrequencyProfiles]

/-- The number of small-orbit profiles is subexponential in `n`. -/
theorem eventually_card_smallFrequencyProfiles_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((smallFrequencyProfiles n).card : ℝ) ≤ 𝒩 (ε * (n : ℝ)) := by
  let s := 𝒩 (-ε / 3)
  have hs0 : 0 < s := 𝓢 _
  have hs1 : s < 1 := 𝕞.mpr (by linarith)
  have hs' : 0 < (1 - s)^2 := by positivity [sub_pos.mpr hs1]
  obtain ⟨A, hA⟩ := (eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hs0.le hs1).eventually (gt_mem_nhds hs')))
  specialize hA A le_rfl
  filter_upwards [eventually_support_mul_le A] with n hn
  -- Each positive coordinate has the extra weight `s^A`. The support bound makes
  -- the product weight at least `s^(2*n)` on every profile in the set.
  let w (j : Fin (n + 1)) := s ^ ((j : ℕ) + if (j : ℕ) = 0 then 0 else A)
  have hw0 (j) : 0 ≤ w j := by dsimp [w]; positivity
  have hw : ∑ j, w j ≤ s⁻¹ := by
    have hw' (j : Fin n) : w j.succ ≤ s ^ A * s ^ (j : ℕ) := by
      calc
        w j.succ = (s ^ A * s ^ (j : ℕ)) * s := by
          simp only [w, Fin.val_succ, Nat.succ_ne_zero, if_false, pow_add]
          ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) hs1.le
    have hgeom : ∑ j : Fin n, s ^ (j : ℕ) ≤ (1 - s)⁻¹ := by
      rw [Fin.sum_univ_eq_sum_range]
      rw [← one_div, le_div_iff₀ (sub_pos.mpr hs1), geom_sum_mul_neg]
      exact sub_le_self _ (by positivity)
    calc
      ∑ j, w j = 1 + ∑ j : Fin n, w j.succ := by rw [Fin.sum_univ_succ]; simp [w]
      _ ≤ 1 + s ^ A * ∑ j : Fin n, s ^ (j : ℕ) := by
        rw [mul_sum]
        exact add_le_add_right (sum_le_sum fun j _ => hw' j) _
      _ ≤ 1 + (1 - s) ^ 2 * (1 - s)⁻¹ := by gcongr
      _ = 2 - s := by field_simp [ne_of_gt (sub_pos.mpr hs1)]; ring
      _ ≤ s⁻¹ := by
        rw [← one_div, le_div_iff₀ hs0]
        nlinarith [sq_nonneg (1 - s)]
  have hlower (f : Fin n → Fin (n + 1)) (hf : f ∈ smallFrequencyProfiles n) :
      s ^ (2 * n) ≤ ∏ i, w (f i) := by
    obtain ⟨hfst, hfnd⟩ := mem_smallFrequencyProfiles.mp hf
    have hk := hn ⟨f, hfst⟩ hfnd
    simp only [w, prod_pow_eq_pow_sum, sum_add_distrib, hfst]
    have h : (∑ i : Fin n, if (f i : ℕ) = 0 then 0 else A) = A * profileSupport f := by
      rw [profileSupport, mul_comm A, ← 𝖕 (fun _ _ => rfl :
        ∀ x ∈ univ.filter (fun i => (f i : ℕ) ≠ 0), (fun _ => A) x = A), sum_filter]
      exact sum_congr rfl fun i _ => by by_cases h : (f i : ℕ) = 0 <;> simp [h]
    rw [h]
    apply pow_le_pow_of_le_one hs0.le hs1.le
    exact (Nat.add_le_add_left hk _).trans_eq (by omega)
  have hbound : ((smallFrequencyProfiles n).card : ℝ) * s ^ (2 * n) ≤ (s⁻¹)^n := by
    calc
      _ = ∑ _f ∈ smallFrequencyProfiles n, s ^ (2 * n) := by simp
      _ ≤ ∑ f ∈ smallFrequencyProfiles n, ∏ i, w (f i) := sum_le_sum hlower
      _ ≤ ∑ f : Fin n → Fin (n + 1), ∏ i, w (f i) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun f _ _ => prod_nonneg fun i _ => hw0 (f i))
      _ = (∑ j, w j)^n := by rw [← 𝓪]; simp
      _ ≤ (s⁻¹)^n := pow_le_pow_left₀ (sum_nonneg fun j _ => hw0 j) hw _
  apply (le_of_mul_le_mul_right ?_ (by positivity : 0 < s ^ (2 * n)))
  refine hbound.trans_eq ?_
  simp only [s, ← 𝕵, ← 𝓥, ← 𝔪, 𝓣, 𝕰]
  congr 1
  ring

end LatinSquare

end

-- Source: .oma/MediumFourier.lean
section

open Finset
open scoped BigOperators ComplexConjugate

namespace MediumFourier

lemma scalarOrth {n : ℕ} [NeZero n] (d : ZMod n) :
    (∑ x : ZMod n, 𝒡 (d*x)) = if d=0 then (n:ℂ) else 0 := by
  split_ifs with h
  · simp [h, 𝓠]
  · simpa only [AddChar.mulShift_apply] using AddChar.sum_eq_zero_of_ne_one (𝓳 n h)

noncomputable def wave {n : ℕ} [NeZero n] (u : ZMod n → ℂ) (x : ZMod n) : ℂ :=
  ∑ j, u j * 𝒡 (j*x)

lemma energy {n : ℕ} [NeZero n] (u : ZMod n → ℂ) :
    ∑ x, ‖wave u x‖^2 = (n:ℝ)*∑ j, ‖u j‖^2 := by
  have h (x : ZMod n) : wave u x * conj (wave u x) =
      ∑ p : ZMod n × ZMod n, (u p.1 * conj (u p.2)) * 𝒡 ((p.1-p.2)*x) := by
    rw [wave, map_sum, sum_mul, 𝓊]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj, map_mul (starRingEnd ℂ)]
    ring
  have hh : (∑ x, wave u x * conj (wave u x)) = (n:ℂ)*∑ j, u j * conj (u j) := by
    simp_rw [h]
    rw [sum_comm]
    simp_rw [← mul_sum, scalarOrth, sub_eq_zero]
    rw [𝓊, mul_sum]
    simp [mul_comm]
  simp_rw [𝔦, 𝔎] at hh
  exact_mod_cast hh

lemma productWave {n : ℕ} [NeZero n] (u : ZMod n → ℂ) (hu : ∑ j, ‖u j‖^2 = 1) :
    ‖∏ x, wave u x‖ ≤ 1 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast 𝒾 (NeZero.ne n)
  have h := Ī (univ : Finset (ZMod n)) (fun _ => (1:ℝ))
    (fun x => ‖wave u x‖^2) (by simp) (by simpa [𝓠] using hn) (fun _ _ => sq_nonneg _)
  simp only [Ğ, sum_const, card_univ, 𝓠, nsmul_eq_mul, mul_one, one_mul,
    energy, hu, div_self hn.ne'] at h
  have hg : (∏ x, ‖wave u x‖^2) ≤ 1 := by
    by_contra! hgt
    exact (not_lt_of_ge h) (ĥ hgt (inv_pos.mpr hn))
  rw [norm_prod]
  rw [𝖚] at hg
  nlinarith [sq_nonneg (∏ x, ‖wave u x‖ - 1)]

abbrev Word (n : ℕ) := ZMod n → ZMod n
abbrev Torus (n : ℕ) := ZMod n → ZMod (n+1)

def count {n : ℕ} [NeZero n] (s : Word n) (j : ZMod n) := (univ.filter (fun i => s i = j)).card

noncomputable def mono {n : ℕ} [NeZero n] (s : Word n) (t : Torus n) : ℂ :=
  ∏ j, 𝒡 ((count s j : ZMod (n+1))*t j)

lemma groupFactors {n : ℕ} [NeZero n] (s : Word n) (f : ZMod n → ℂ) :
    (∏ x, f (s x)) = ∏ j, f j ^ count s j := by
  simpa [count] using (𝖝 univ s f).symm

lemma torusOrth {n : ℕ} [NeZero n] (s r : Word n) :
    ∑ t : Torus n, mono s t * conj (mono r t) =
      if count s = count r then (𝒢 (Torus n):ℂ) else 0 := by
  classical
  have pair (t : Torus n) : mono s t * conj (mono r t) =
      ∏ j, 𝒡 (((count s j : ZMod (n+1)) - (count r j : ZMod (n+1)))*t j) := by
    unfold mono
    rw [map_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
  simp_rw [pair]
  rw [← 𝓪 (fun j x => 𝒡 (((count s j : ZMod (n+1)) - (count r j : ZMod (n+1)))*x))]
  simp_rw [scalarOrth, sub_eq_zero]
  have bound (v : Word n) (j : ZMod n) : count v j < n+1 := by
    have h := 𝕄 (s := univ) (fun i => v i = j)
    simpa [count, 𝓠, Nat.lt_succ_iff] using h
  have inj (j : ZMod n) : ((count s j : ZMod (n+1)) = count r j) ↔ count s j = count r j := by
    constructor
    · intro h
      simpa only [𝓆 (bound s j), 𝓆 (bound r j)] using congrArg 𝕓 h
    · exact fun h => congrArg _ h
  simp_rw [inj]
  split_ifs with h
  · simp [h, Torus, 𝓠]
  · obtain ⟨j,hj⟩ := 𝕻.mp h
    exact 𝓹 (mem_univ j) (if_neg hj)

noncomputable def atom {n : ℕ} [NeZero n] (s : Word n) : ℂ := ∏ x, 𝒡 (s x*x)

/-- Finite torus coefficient extraction; the radii may be chosen after the occupancy is fixed. -/
theorem occupancyCoefficient {n : ℕ} [NeZero n] (r : Word n) (w : ZMod n → ℂ)
    (hw : ∑ j, ‖w j‖^2 = 1) :
    ‖(∏ j, w j ^ count r j) * (∑ s : Word n with count s = count r, atom s)‖ ≤ 1 := by
  classical
  let u (t : Torus n) (j : ZMod n) := w j * 𝒡 (t j)
  let P (t : Torus n) := ∏ x, wave (u t) x
  let W (s : Word n) := ∏ j, w j ^ count s j
  have expansion (t : Torus n) : P t = ∑ s : Word n, (W s * atom s) * mono s t := by
    unfold P wave
    rw [𝓪]
    refine sum_congr rfl fun s _ => ?_
    unfold u atom
    simp only [prod_mul_distrib]
    rw [groupFactors s w, groupFactors s (fun j => 𝒡 (t j))]
    simp only [mono, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, W]
    ring
  let N := 𝒢 (Torus n)
  have ident : (∑ t : Torus n, P t * conj (mono r t)) =
      (N:ℂ) * (W r * ∑ s : Word n with count s = count r, atom s) := by
    simp_rw [expansion, 𝓋, mul_assoc (W _ * atom _)]
    rw [sum_comm]
    simp_rw [← 𝒺, torusOrth]
    rw [mul_sum, mul_sum, sum_filter]
    refine sum_congr rfl fun s _ => ?_
    by_cases h : count s = count r
    · simp only [h, if_true, W, N]; ring
    · simp [h]
  have maj (t : Torus n) : ‖P t * conj (mono r t)‖ ≤ 1 := by
    have hm : ‖mono r t‖ = 1 := by simp [mono, 𝔈, Circle.norm_coe]
    rw [norm_mul, 𝖃, hm, mul_one]
    apply productWave
    simpa [u, 𝔈, Circle.norm_coe] using hw
  have H := (norm_sum_le (univ : Finset (Torus n)) (fun t => P t * conj (mono r t))).trans
    (sum_le_sum (fun t _ => maj t))
  rw [ident, norm_mul, 𝓏] at H
  have hn : 0 < (N:ℝ) := by exact_mod_cast 𝔥
  apply (mul_le_mul_iff_right₀ hn).mp
  simpa [N, W] using H

lemma countSum {n : ℕ} [NeZero n] (r : Word n) : ∑ j, count r j = n := by
  simpa [count, 𝓠] using (𝖒 univ r (fun _ => (1:ℕ)))

/-- The optimized radii give the medium entropy estimate in occupancy-class normalization. -/
theorem optimized {n : ℕ} [NeZero n] (r : Word n) :
    (∏ j, (𝒰 ((count r j : ℝ)/n)) ^ count r j) *
      ‖∑ s : Word n with count s = count r, atom s‖ ≤ 1 := by
  let w (j : ZMod n) : ℂ := 𝒰 ((count r j : ℝ)/n)
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hw : ∑ j, ‖w j‖^2 = 1 := by
    have hsq (j : ZMod n) : ‖w j‖^2 = (count r j : ℝ)/n := by
      simpa [w, abs_of_nonneg (𝓭 _)] using 𝓶 (show (0:ℝ) ≤ (count r j : ℝ)/n by positivity)
    simp_rw [hsq]
    rw [← 𝔴, ← 𝕸, countSum, div_self hn]
  simpa [w, 𝖂, norm_pow, abs_of_nonneg (𝓭 _)] using occupancyCoefficient r w hw

lemma finCast {n : ℕ} [NeZero n] (i : Fin n) : (i.val : ZMod n) = 𝒴 n i := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact 𝔗 (n := n+1) i

/-- Convert between permutation orbits of words on `ZMod n` and the original transform. -/
theorem permutationReindex {n : ℕ} [NeZero n] (r : Fin n → ZMod n) :
    (∑ π : Equiv.Perm (Fin n), ∏ i, 𝒡 (r i * ((π i).val : ZMod n))) =
      ∑ σ : Equiv.Perm (ZMod n), atom ((r ∘ (𝒴 n).symm) ∘ σ) := by
  let e := (𝒴 n).toEquiv
  let E := (Equiv.inv (Equiv.Perm (Fin n))).trans e.permCongr
  rw [← E.sum_comp (fun σ => atom ((r ∘ (𝒴 n).symm) ∘ σ))]
  refine sum_congr rfl fun π _ => ?_
  unfold atom
  rw [← (π.trans e).prod_comp]
  simp [E, Equiv.Perm.inv_def, finCast, e]

/-- The medium-entropy pointwise estimate for the unnormalized cyclic permutation transform.
The product is the square root of the empirical profile probability, with `0^0 = 1`. -/
theorem permutationBound {n : ℕ} [NeZero n] (f : Fin n → ZMod n) :
    let r := f ∘ (𝒴 n).symm
    (∏ j, (𝒰 ((count r j : ℝ)/n)) ^ count r j) *
      ((OrbitAverage.cls r).card *
        ‖∑ π : Equiv.Perm (Fin n), ∏ i, 𝒡 (f i * ((π i).val : ZMod n))‖) ≤
      (n.factorial : ℝ) := by
  classical
  let r := f ∘ (𝒴 n).symm
  let R := ∏ j, (𝒰 ((count r j : ℝ)/n)) ^ count r j
  have hcls : OrbitAverage.cls r = univ.filter (fun s : Word n => count s = count r) := by
    ext s
    unfold OrbitAverage.cls
    simp only [mem_filter, mem_univ, true_and, funext_iff]
    rfl
  have ha := congrArg norm (OrbitAverage.average r atom)
  simp only [norm_mul, 𝓏, 𝓠] at ha
  change R * (_ * _) ≤ _
  rw [permutationReindex, ha, mul_left_comm R, hcls]
  calc
    _ ≤ (n.factorial : ℝ) * 1 := mul_le_mul_of_nonneg_left (optimized r) (by positivity)
    _ = _ := mul_one _

end MediumFourier

end

-- Source: .oma/EntropyStirling.lean
section

open Finset
open scoped BigOperators

namespace EntropyStirling

theorem log_factorial_lower (m : ℕ) :
    (m : ℝ) * 𝒪 m - m ≤ 𝒪 (m.factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      let x : ℝ := (m : ℝ) + 1
      have hx : 0 < x := by dsimp [x]; positivity
      have hx' : 0 < x + 1 := by positivity
      have h := 𝓦 (div_pos hx' hx)
      rw [𝓸 hx'.ne' hx.ne'] at h
      have hm := mul_le_mul_of_nonneg_left h hx.le
      have he : x * ((x + 1) / x - 1) = 1 := by field_simp; ring
      rw [he] at hm
      rw [𝓐, 𝓣, 𝓷 (by positivity) (by positivity)]
      push_cast
      change (x + 1) * 𝒪 (x + 1) - (x + 1) ≤ 𝒪 (x + 1) + 𝒪 ((m + 1).factorial : ℝ)
      push_cast at ih
      change x * 𝒪 x - x ≤ _ at ih
      nlinarith only [hm, ih]

/-- A convenient exponential bound on the inverse permutation density. -/
theorem pow_div_factorial_le_exp (n : ℕ) :
    (n : ℝ) ^ n / (n.factorial : ℝ) ≤ 𝒩 n := by
  by_cases hn : n = 0
  · simp [hn]
  have hn' : (0 : ℝ) < n := 𝓍.mpr (𝒾 hn)
  have hf : (0 : ℝ) < n.factorial := 𝓍.mpr (𝓓 _)
  apply (ħ (div_pos (pow_pos hn' _) hf)).mp
  rw [𝓸 (pow_ne_zero _ hn'.ne') hf.ne', 𝔨]
  linarith only [log_factorial_lower n]

private theorem log_factorial_upper (m : ℕ) :
    𝒪 ((m + 1).factorial : ℝ) ≤
      (m + 1 : ℝ) * 𝒪 (m + 1) - (m + 1) + (1 + 𝒪 (m + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let x : ℝ := (m : ℝ) + 1
    have hx : 0 < x := by dsimp [x]; positivity
    have hx' : 0 < x + 1 := by positivity
    have h := 𝓦 (div_pos hx hx')
    rw [𝓸 hx.ne' hx'.ne'] at h
    have hm := mul_le_mul_of_nonneg_left h hx'.le
    have he : (x + 1) * (x / (x + 1) - 1) = -1 := by field_simp; ring
    rw [he] at hm
    push_cast
    change 𝒪 ((m + 1 + 1).factorial : ℝ) ≤
      (x + 1) * 𝒪 (x + 1) - (x + 1) + (1 + 𝒪 (x + 1))
    rw [𝓐, 𝓣, 𝓷 (by positivity) (by positivity)]
    push_cast
    change 𝒪 (x + 1) + 𝒪 ((m + 1).factorial : ℝ) ≤ _
    change _ ≤ x * 𝒪 x - x + (1 + 𝒪 x) at ih
    nlinarith only [hm, ih]

private theorem log_factorial_with_error (δ : ℝ) (hδ : 0 < δ) (m : ℕ) :
    𝒪 (m.factorial : ℝ) ≤ (m : ℝ) * 𝒪 m - m +
      (δ * m + if m = 0 then 0 else -𝒪 δ) := by
  cases m with
  | zero => simp
  | succ m =>
    have hm : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
    have h := 𝓦 (mul_pos hδ hm)
    rw [𝓷 hδ.ne' hm.ne'] at h
    have h' := log_factorial_upper m
    push_cast at h ⊢
    linarith only [h, h']

private theorem log_radius_factor {n : ℕ} (hn : 0 < n) (m : ℕ) :
    𝒪 (𝒰 ((m : ℝ) / n) ^ m) =
      (m : ℝ) * (𝒪 m - 𝒪 n) / 2 := by
  by_cases hm : m = 0
  · simp [hm]
  have hm' : (0 : ℝ) < m := 𝓍.mpr (𝒾 hm)
  have hn' : (0 : ℝ) < n := 𝓍.mpr hn
  rw [𝔨, 𝔺 (div_nonneg hm'.le hn'.le), 𝓸 hm'.ne' hn'.ne']
  ring

/-- The inverse optimized radius is bounded by the square root of the multinomial
coefficient, up to `exp (ε*n)` if the occupied-bin density is sufficiently small. -/
theorem inverse_radius_le (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℕ, ∀ {ι : Type*} [Fintype ι] {n : ℕ}, 0 < n →
      ∀ a : ι → ℕ, (∑ j, a j = n) →
      A * (univ.filter (fun j => a j ≠ 0)).card ≤ n →
      (∏ j, 𝒰 ((a j : ℝ) / n) ^ a j)⁻¹ ≤ 𝒰 ((n.factorial : ℝ) / ∏ j, ((a j).factorial : ℝ)) * 𝒩 (ε * n) := by
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε zero_lt_one
  have hδε : δ ≤ ε := min_le_left _ _
  obtain ⟨A, hA⟩ := exists_nat_gt (-𝒪 δ / ε)
  refine ⟨A, ?_⟩
  intro ι _ n hn a ha hk
  classical
  have hnr : (0 : ℝ) < n := 𝓍.mpr hn
  have hsum : ∑ j, (a j : ℝ) = n := by exact_mod_cast ha
  have hkr : (A : ℝ) * ((univ.filter (fun j => a j ≠ 0)).card : ℝ) ≤ n := by exact_mod_cast hk
  have herr : -𝒪 δ * ((univ.filter (fun j => a j ≠ 0)).card : ℝ) ≤ ε * n := by
    calc
      _ ≤ ((A : ℝ) * ε) * _ := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hε).mp hA).le (by positivity)
      _ = ε * ((A : ℝ) * _) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hkr hε.le
  have hcount : (∑ j, if a j = 0 then 0 else -𝒪 δ) =
      -𝒪 δ * ((univ.filter (fun j => a j ≠ 0)).card : ℝ) := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : a j = 0 <;> simp [hj]
  have hfact := sum_le_sum (s := (univ : Finset ι)) fun j _ =>
    log_factorial_with_error δ hδ (a j)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum, hcount] at hfact
  have hnrFac := log_factorial_lower n
  have hδn := mul_le_mul_of_nonneg_right hδε hnr.le
  have hfacPos (m : ℕ) : 0 < (m.factorial : ℝ) := 𝓍.mpr (𝓓 _)
  have hprodPos : 0 < ∏ j, ((a j).factorial : ℝ) := prod_pos fun j _ => hfacPos _
  have hrfPos (j : ι) : 0 < 𝒰 ((a j : ℝ) / n) ^ a j := by
    by_cases hj : a j = 0
    · simp [hj]
    · exact pow_pos (𝓵 (div_pos (𝓍.mpr (𝒾 hj)) hnr)) _
  have hrPos : 0 < ∏ j, 𝒰 ((a j : ℝ) / n) ^ a j := prod_pos fun j _ => hrfPos j
  have hdPos := div_pos (hfacPos n) hprodPos
  have hePos := 𝓢 (ε * (n : ℝ))
  apply (𝕝 (inv_pos.mpr hrPos) (mul_pos (𝓵 hdPos) hePos)).mp
  rw [𝔩, 𝓷 (𝓵 hdPos).ne' hePos.ne', 𝕳, 𝔺 hdPos.le, 𝓸 (hfacPos n).ne' hprodPos.ne', 𝔾 (fun j _ => (hrfPos j).ne'), 𝔾 (fun j _ => (hfacPos (a j)).ne')]
  simp_rw [log_radius_factor hn]
  rw [← sum_div]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsum]
  linarith only [hfact, hnrFac, hδn, herr]

end EntropyStirling

end

-- Source: .oma/MediumActual.lean
section

open Finset Filter OrbitAverage LatinSquare
open scoped BigOperators Topology Classical

namespace MediumActual

noncomputable section

private abbrev Frequency (n : ℕ) := Fin n → ZMod n

private def coeff {n : ℕ} [NeZero n] (r : Frequency n) : ℂ :=
  ∑ π : Equiv.Perm (Fin n), ∏ i, 𝒡 (r i * ((π i).val : ZMod n))

private def orbit {n : ℕ} (r : Frequency n) : Finset (Frequency n) :=
  univ.image fun σ : Equiv.Perm (Fin n) => r ∘ σ

private theorem orbit_eq_cls {n : ℕ} [NeZero n] (r : Frequency n) : orbit r = cls r := by
  ext s
  simp [orbit, mem_cls_iff, eq_comm]

private def hist {n : ℕ} [NeZero n] (r : Frequency n) : Fin n → Fin (n + 1) :=
  fun j => ⟨occ r (𝒴 n j), 𝔰 ((card_filter_le _ _).trans (by simp))⟩

private theorem hist_sum {n : ℕ} [NeZero n] (r : Frequency n) : ∑ j, (hist r j : ℕ) = n := by
  calc
    _ = ∑ j, occ r j := (𝒴 n).toEquiv.sum_comp (occ r)
    _ = n := by rw [ProfileOrbit.sum_occ, 𝒦]

private theorem mem_cls_hist {n : ℕ} [NeZero n] (r s : Frequency n) :
    s ∈ cls r ↔ hist s = hist r := by
  simp only [cls, mem_filter, mem_univ, true_and, funext_iff, Fin.ext_iff, hist]
  exact ⟨fun h i => h _, fun h j => by simpa using h ((𝒴 n).symm j)⟩

private theorem hist_orbit {n : ℕ} [NeZero n] (r : Frequency n) :
    profileOrbit (hist r) = ((cls r).card : ℝ) := by
  unfold profileOrbit
  apply (div_eq_iff (ne_of_gt (prod_pos fun i _ => 𝓍.mpr (𝓓 _)))).mpr
  have h := ProfileOrbit.factorial_eq r
  rw [𝒦] at h
  exact_mod_cast (show (cls r).card * (∏ j, (hist r j : ℕ).factorial) = n.factorial by
    rw [show (∏ j, (hist r j : ℕ).factorial) = ∏ j, (occ r j).factorial from
      (𝒴 n).toEquiv.prod_comp (fun j => (occ r j).factorial)]
    exact h).symm

private theorem transported_occ {n : ℕ} [NeZero n] (r : Frequency n) (j : ZMod n) :
    occ (r ∘ (𝒴 n).symm) j = occ r j := by
  apply 𝔡 (𝒴 n).symm.toEquiv
  simp [𝕦]

private theorem transported_card {n : ℕ} [NeZero n] (r : Frequency n) :
    (cls (r ∘ (𝒴 n).symm)).card = (cls r).card := by
  rw [ProfileOrbit.card_cls, ProfileOrbit.card_cls]
  rw [show occ (r ∘ (𝒴 n).symm) = occ r from funext (transported_occ r)]

private theorem transported_support {n : ℕ} [NeZero n] (r : Frequency n) :
    (univ.filter fun j => occ r j ≠ 0).card = profileSupport (hist r) := by
  unfold profileSupport
  apply 𝔡 (𝒴 n).symm.toEquiv
  intro j
  rw [𝒜, 𝒜]
  simp only [mem_univ, true_and, hist, Fin.val_mk]
  change (occ r j ≠ 0) ↔ occ r (𝒴 n ((𝒴 n).symm j)) ≠ 0
  rw [RingEquiv.apply_symm_apply]

private theorem defect_card {n : ℕ} (r : Frequency n) (j : ZMod n) :
    (univ.filter fun i => r i ≠ j).card = n - occ r j := by
  have h : occ r j + (univ.filter fun i => r i ≠ j).card = n := by
    simpa only [occ, card_univ, 𝒦] using
      (card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => r i = j))
  omega

private theorem orbit_defect {n : ℕ} [NeZero n] (r : Frequency n)
    (hr : ¬ ∃ j : ZMod n, (univ.filter fun i => r i ≠ j).card ≤ n / 100) :
    2 ^ (n / 100) ≤ (cls r).card := by
  obtain ⟨j, _, hj⟩ := exists_max_image univ (occ r) univ_nonempty
  have hj' := ProfileOrbit.multinomial_ge (univ.erase j) (occ r) j (by simp)
    (fun i _ => hj i (mem_univ i))
  have hins : insert j (univ.erase j) = (univ : Finset (ZMod n)) := insert_erase (mem_univ j)
  rw [hins, ← ProfileOrbit.card_cls] at hj'
  have hsum := sum_erase_add (univ : Finset (ZMod n)) (occ r) (mem_univ j)
  rw [ProfileOrbit.sum_occ, 𝒦] at hsum
  have hd : n / 100 < n - occ r j := lt_of_not_ge fun h => hr ⟨j, (defect_card r j).symm ▸ h⟩
  exact (𝕟 (by decide : 0 < 2) (by omega)).trans hj'

private theorem sqrt_orbit_lower {n : ℕ} [NeZero n] (hn : 200 ≤ n) (r : Frequency n)
    (hr : ¬ ∃ j : ZMod n, (univ.filter fun i => r i ≠ j).card ≤ n / 100) :
    𝒩 ((n : ℝ) / 800) ≤ 𝒰 ((cls r).card : ℝ) := by
  have h2 : (1 : ℝ) / 2 ≤ 𝒪 2 := by
    have h := 𝓦 (show (0 : ℝ) < 2⁻¹ by norm_num)
    rw [𝔩] at h
    norm_num at h
    linarith
  have hnr : (n : ℝ) ≤ 200 * ((n / 100 : ℕ) : ℝ) := by exact_mod_cast (show n ≤ 200 * (n / 100) by omega)
  have hlog : (n : ℝ) / 400 ≤ ((n / 100 : ℕ) : ℝ) * 𝒪 2 := by
    linarith only [hnr, mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (↑(n / 100 : ℕ) : ℝ) by positivity)]
  have hexp : 𝒩 ((n : ℝ) / 400) ≤ ((cls r).card : ℝ) := calc
    _ ≤ 𝒩 (((n / 100 : ℕ) : ℝ) * 𝒪 2) := 𝔀.mpr hlog
    _ = (2 : ℝ) ^ (n / 100) := by rw [𝓥, 𝕶 (by norm_num : (0 : ℝ) < 2)]
    _ ≤ _ := by exact_mod_cast orbit_defect r hr
  apply (sq_le_sq₀ (𝓢 _).le (𝓭 _)).mp
  rw [𝓶 (by positivity), pow_two, ← 𝔪]
  exact (show (n : ℝ) / 800 + (n : ℝ) / 800 = n / 400 by ring) ▸ hexp

private theorem small_orbit {n : ℕ} [NeZero n] (r : Frequency n)
    (h : ¬ (n ^ n)^3 ≤ n.factorial^3 * (orbit r).card) :
    profileOrbit (hist r) ≤ 𝒩 (10 * (n : ℝ)) := by
  rw [hist_orbit, ← orbit_eq_cls]
  have hn : (0 : ℝ) < n := 𝓍.mpr (𝒾 (NeZero.ne n))
  have ht := EntropyStirling.pow_div_factorial_le_exp n
  have hc : (n.factorial : ℝ)^3 * ((orbit r).card : ℝ) < ((n : ℝ)^n)^3 := by
    exact_mod_cast lt_of_not_ge h
  calc
    _ ≤ (((n : ℝ)^n) / (n.factorial : ℝ))^3 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      simpa [mul_comm] using hc.le
    _ ≤ (𝒩 (n : ℝ))^3 := pow_le_pow_left₀ (by positivity) ht _
    _ = 𝒩 (3 * (n : ℝ)) := by rw [← 𝓥]; norm_num
    _ ≤ _ := 𝔀.mpr (by linarith)

private theorem radiusBound {n : ℕ} [NeZero n] (r : Frequency n) (ε : ℝ)
    (hε : (∏ j, 𝒰 ((occ r j : ℝ) / n) ^ occ r j)⁻¹ ≤ 𝒰 ((cls r).card : ℝ) * 𝒩 (ε * n)) :
    ‖coeff r‖ / (n.factorial : ℝ) ≤ 𝒩 (ε * n) / 𝒰 ((cls r).card : ℝ) := by
  let D : ℝ := (cls r).card
  let R : ℝ := ∏ j, 𝒰 ((occ r j : ℝ) / n) ^ occ r j
  have hD : 0 < D := by
    dsimp [D]
    exact 𝓍.mpr (card_pos.mpr ⟨r, (mem_cls_hist r r).mpr rfl⟩)
  have hR : 0 < R := by
    apply prod_pos
    intro j _
    by_cases hj : occ r j = 0
    · simp [hj]
    · exact pow_pos (𝓵 (div_pos (𝓍.mpr (𝒾 hj))
        (𝓍.mpr (𝒾 (NeZero.ne n))))) _
  have h := MediumFourier.permutationBound r
  dsimp only at h
  change (∏ j, 𝒰 ((occ (r ∘ (𝒴 n).symm) j : ℝ) / n) ^
    occ (r ∘ (𝒴 n).symm) j) * (_ * ‖coeff r‖) ≤ _ at h
  simp_rw [transported_occ, transported_card] at h
  change R * (D * ‖coeff r‖) ≤ _ at h
  change R⁻¹ ≤ 𝒰 D * 𝒩 (ε * n) at hε
  have hf : (0 : ℝ) < n.factorial := by positivity
  have hs : 0 < 𝒰 D := 𝓵 hD
  have h' : R * (D * (‖coeff r‖ / (n.factorial : ℝ))) ≤ 1 := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hf, one_mul]
    exact h
  apply (le_div_iff₀ hs).mpr
  apply (mul_le_mul_iff_left₀ hs).mp
  calc
    (‖coeff r‖ / (n.factorial : ℝ) * 𝒰 D) * 𝒰 D = D * (‖coeff r‖ / (n.factorial : ℝ)) := by
      rw [mul_assoc, ← pow_two, 𝓶 hD.le, mul_comm]
    _ ≤ R⁻¹ := by rwa [← one_div, le_div_iff₀ hR, mul_comm]
    _ ≤ 𝒰 D * 𝒩 (ε * n) := hε
    _ = _ := mul_comm _ _

private def medium {n : ℕ} [NeZero n] : Finset (Frequency n) :=
  univ.filter fun r =>
    (¬ ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ Nat.log 2 n) ∧
    (∑ i, r i) = 0 ∧ ¬ ((n^n)^3 ≤ n.factorial^3*(orbit r).card) ∧
    ¬ ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ n/100

private def mass (n : ℕ) [NeZero n] : ℝ :=
  (∑ r ∈ medium (n := n), ‖coeff r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3)

private theorem sum_by_hist {n : ℕ} [NeZero n] (s : Finset (Frequency n)) (w : Frequency n → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (hm : ∀ r ∈ s, hist r ∈ smallFrequencyProfiles n)
    (hw : ∀ r ∈ s, w r * ((cls r).card : ℝ) ≤ C) :
    ∑ r ∈ s, w r ≤ ((smallFrequencyProfiles n).card : ℝ) * C := by
  rw [← sum_fiberwise_of_maps_to hm w, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p _ => ?_
  let fiber := s.filter fun r => hist r = p
  change ∑ r ∈ fiber, w r ≤ C
  by_cases he : fiber.Nonempty
  · obtain ⟨r, hr⟩ := he
    have hp : hist r = p := (mem_filter.mp hr).2
    have hsub : fiber ⊆ cls r := fun t ht => (mem_cls_hist _ _).mpr ((mem_filter.mp ht).2.trans hp.symm)
    have hD : (0 : ℝ) < (cls r).card := 𝓍.mpr (card_pos.mpr ⟨r, hsub hr⟩)
    have hcard : (fiber.card : ℝ) ≤ (cls r).card := by exact_mod_cast card_le_card hsub
    calc
      _ ≤ ∑ _t ∈ fiber, C / ((cls r).card : ℝ) := by
        refine sum_le_sum fun t ht => (le_div_iff₀ hD).mpr ?_
        have h := hw t (mem_filter.mp ht).1
        have hd : ((cls t).card : ℝ) = (cls r).card := by
          rw [← hist_orbit, ← hist_orbit, (mem_cls_hist _ _).mp (hsub ht)]
        rwa [hd] at h
      _ = (fiber.card : ℝ) * (C / ((cls r).card : ℝ)) := by simp
      _ ≤ ((cls r).card : ℝ) * (C / ((cls r).card : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard (div_nonneg hC hD.le)
      _ = C := by field_simp
  · rw [not_nonempty_iff_eq_empty.mp he, sum_empty]
    exact hC

private theorem decay_atTop :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], mass n ≤ 𝒩 (-(1/4000 : ℝ) * n) := by
  let ε : ℝ := 1/4000
  have hε : 0 < ε := by norm_num [ε]
  obtain ⟨A, hA⟩ := EntropyStirling.inverse_radius_le ε hε
  filter_upwards [eventually_ge_atTop (200 : ℕ), eventually_support_mul_le A,
      eventually_card_smallFrequencyProfiles_le ε hε] with n hn hs hc
  intro inst
  let X (r : Frequency n) := ‖coeff r‖ / (n.factorial : ℝ)
  have hsmall (r) (hr : r ∈ medium (n := n)) : profileOrbit (hist r) ≤ 𝒩 (10 * (n : ℝ)) :=
    small_orbit r (mem_filter.mp hr).2.2.2.1
  have hpoint (r) (hr : r ∈ medium (n := n)) : X r ^ 3 * ((cls r).card : ℝ) ≤ 𝒩 (-2*ε*n) := by
    let D : ℝ := (cls r).card
    let S := 𝒰 D
    have hS : 0 < S := (𝓢 _).trans_le (sqrt_orbit_lower hn r (mem_filter.mp hr).2.2.2.2)
    have hSD : S^2 = D := 𝓶 (by dsimp [D]; positivity)
    have hk := hs ⟨hist r, hist_sum r⟩ (hsmall r hr)
    change A * profileSupport (hist r) ≤ n at hk
    rw [← transported_support] at hk
    have high := hA (𝒾 (NeZero.ne n)) (occ r)
      (by simpa using ProfileOrbit.sum_occ r) hk
    have hden : (n.factorial : ℝ) / (∏ j, ((occ r j).factorial : ℝ)) = D := by
      change _ = ((cls r).card : ℝ)
      rw [← hist_orbit]
      unfold profileOrbit
      rw [show (∏ j, ((hist r j : ℕ).factorial : ℝ)) = ∏ j, ((occ r j).factorial : ℝ) from
        (𝒴 n).toEquiv.prod_comp (fun j => ((occ r j).factorial : ℝ))]
    rw [hden] at high
    have hp := radiusBound r ε high
    have hx : 0 ≤ X r := by dsimp [X]; positivity
    calc
      _ ≤ (𝒩 (ε * n) / S)^3 * D :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hp _) (by positivity)
      _ = 𝒩 (3*ε*n) / S := by
        rw [← hSD, div_pow, ← 𝓥]
        rw [show ((3 : ℕ) : ℝ) * (ε * n) = 3*ε*n by push_cast; ring]
        field_simp [hS.ne']
      _ ≤ 𝒩 (3*ε*n) / 𝒩 ((n               : ℝ) / 800) := by
        apply div_le_div_of_nonneg_left (𝓢 _).le (𝓢 _)
        exact sqrt_orbit_lower hn r (mem_filter.mp hr).2.2.2.2
      _ = _ := by rw [← 𝕴]; congr 1; dsimp [ε]; ring
  have hsum := sum_by_hist medium (fun r => X r ^ 3) _ (𝓢 _).le
    (fun r hr => mem_smallFrequencyProfiles.mpr ⟨hist_sum r, hsmall r hr⟩) hpoint
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  calc
    mass n = (∑ r ∈ medium, X r ^ 3) / (n : ℝ) := by
      simp only [mass, X, div_pow, ← sum_div, div_div, mul_comm (n : ℝ)]
    _ ≤ ∑ r ∈ medium, X r ^ 3 := div_le_self (sum_nonneg fun r _ => by positivity) hn'
    _ ≤ ((smallFrequencyProfiles n).card : ℝ) * 𝒩 (-2*ε*n) := hsum
    _ ≤ 𝒩 (ε*n) * 𝒩 (-2*ε*n) := mul_le_mul_of_nonneg_right hc (𝓢 _).le
    _ = _ := by rw [← 𝔪]; congr 1; ring

/-- The balanced, medium-defect, small-orbit part of the normalized absolute cubic mass vanishes. -/
theorem main : Tendsto (fun k : ℕ =>
    let n : ℕ := 2*k+1
    let F : (Fin n → ZMod n) → ℂ := fun r =>
      ∑ π : Equiv.Perm (Fin n), ∏ i, 𝒡 (r i*((π i).val:ZMod n))
    let orbit (r : Fin n → ZMod n) := univ.image fun σ : Equiv.Perm (Fin n) => r ∘ σ
    let minor (r : Fin n → ZMod n) := ¬ ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ Nat.log 2 n
    let near (r : Fin n → ZMod n) := ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ n/100
    (∑ r ∈ univ.filter (fun r => minor r ∧ (∑ i, r i) = 0 ∧
      ¬ ((n^n)^3 ≤ n.factorial^3*(orbit r).card) ∧ ¬ near r), ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3)) atTop (𝓝 0) := by
  change Tendsto (fun k : ℕ => mass (2*k+1)) atTop (𝓝 0)
  have oddTop : Tendsto (fun k : ℕ => 2*k+1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with k hk using (by omega)
  have castTop : Tendsto (fun k : ℕ => ((2*k+1 : ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp oddTop
  have hexp : Tendsto (fun k : ℕ => 𝒩 (-(1/4000 : ℝ) * ((2*k+1 : ℕ):ℝ))) atTop (𝓝 0) :=
    Ę.comp (castTop.const_mul_atTop_of_neg (by norm_num))
  refine squeeze_zero' (Eventually.of_forall (fun k => by unfold mass; positivity)) ?_ hexp
  filter_upwards [oddTop.eventually decay_atTop] with k hk
  exact hk

end

end MediumActual

end

-- Sparse support-counting identity: Eberhard–Manners–Mrazović, §5.
-- uses note #477253
theorem OMA.latinGrowth : type_of% @LatinSquare.growthRateZn :=
  OMA.R_LatinSquare_growthRateZn_R1.main
    (OMA.R_LatinSquare_growthRateZn_R1_H1_R1.main OMA.latinGrowthMajorArc (OMA.R_LatinSquare_growthRateZn_R1_H1_R1_H2_R1.main LatinSquare.SparseActual.sparse_minor MediumActual.main))
    OMA.latinGrowthStirling
end

-- Source: reductions/LatinSquare.numTransversalsZn.R1.lean
section

-- Credit: @marcusbuffett. @MechaNuggan also noted the logarithmic rate and diagonal in the desk notes.
namespace OMA.R_LatinSquare_numTransversalsZn_R1
open _root_.LatinSquare Filter Set
open scoped Topology

/-- The logarithmic growth-rate conclusion of Eberhard, Manners and Mrazović. -/
def H1 : Prop := Tendsto (fun k : ℕ ↦ (1 : ℝ) / (2*k+1) * 𝒪 (z (2*k+1) / (2*k+1).factorial)) atTop (𝓝 (-1))

/-- The diagonal is a transversal in odd order, while negation is not. -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n → Odd n → 0 < z n ∧ z n < n.factorial

/-- A convergent sequence strictly inside the open unit interval, with interior
limit, has a uniform positive distance from both endpoints. -/
def H3 : Prop := ∀ (u : ℕ → ℝ) (x : ℝ), Tendsto u atTop (𝓝 x) → x ∈ Ioo 0 1 →
  (∀ n ≥ 1, u n ∈ Ioo 0 1) →
  ∃ a b : ℝ, 0 < a ∧ b < 1 ∧ a < b ∧ ∀ n ≥ 1, u n ∈ Icc a b

theorem main : H1 → H2 → H3 → type_of% @LatinSquare.numTransversalsZn := by
  intro rate strict uniform
  let u (k : ℕ) := ((z (2*k+1) : ℝ) / (2*k+1).factorial) ^ (((2*k+1 : ℕ) : ℝ)⁻¹)
  have bounds (k : ℕ) (hk : 1 ≤ k) : u k ∈ Ioo 0 1 := by
    have hodd : Odd (2*k+1) := ⟨k,rfl⟩
    obtain ⟨hp,hl⟩ := strict (2*k+1) (by omega) hodd
    have hr : (z (2*k+1) : ℝ) / (2*k+1).factorial < 1 := by
      apply (div_lt_one (by positivity)).mpr
      exact_mod_cast hl
    exact ⟨ĝ (by positivity) _, Ġ (by positivity) hr (by positivity)⟩
  have rootRate : Tendsto u atTop (𝓝 (𝒩 (-1))) := by
    apply (Į.continuousAt.tendsto.comp rate).congr'
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hp := (strict (2*k+1) (by omega) ⟨k,rfl⟩).1
    dsimp [𝕍,u]
    rw [ģ (by positivity)]
    congr 1
    push_cast
    ring
  obtain ⟨a,b,ha,hb,hab,hh⟩ := uniform u _ rootRate
    ⟨𝓢 _,𝕞.mpr (by norm_num)⟩ bounds
  refine ⟨a,ha,b,hb,hab,?_⟩
  rintro n hn ⟨k,rfl⟩
  obtain ⟨hl,hu⟩ := hh k (by omega)
  have he : (u k) ^ (2*k+1) = (z (2*k+1) : ℝ) / (2*k+1).factorial := Ģ (by positivity) (by omega)
  have l := pow_le_pow_left₀ ha.le hl (2*k+1)
  have h := pow_le_pow_left₀ (ha.le.trans hl) hu (2*k+1)
  rw [he] at l h
  exact ⟨(le_div_iff₀ (by positivity)).mp l,(div_le_iff₀ (by positivity)).mp h⟩

end OMA.R_LatinSquare_numTransversalsZn_R1
end

-- Source: proofs/LatinSquare.numTransversalsZn.R1.H2.lean
section

-- Step LatinSquare.numTransversalsZn.R1.H2
-- Credit: @caa1982

open _root_.LatinSquare

theorem OMA.strictCounts : OMA.R_LatinSquare_numTransversalsZn_R1.H2 := by
  intro n hn hodd
  obtain ⟨k, rfl⟩ := hodd
  constructor
  · rw [z, numTransversals, 𝕂]
    refine ⟨⟨id, 𝕼, ?_⟩⟩
    intro i j hij
    simp only [𝔌, id_eq] at hij
    have hval := congrArg Fin.val hij
    simp only [Fin.val_add] at hval
    have hi := i.isLt
    have hj := j.isLt
    have hmi : (i.val + i.val) % (2 * k + 1) =
        if i.val + i.val < 2 * k + 1 then i.val + i.val else i.val + i.val - (2 * k + 1) := by
      split_ifs with h
      · exact 𝔒 h
      · rw [𝕥 (by omega), 𝔒 (by omega)]
    have hmj : (j.val + j.val) % (2 * k + 1) =
        if j.val + j.val < 2 * k + 1 then j.val + j.val else j.val + j.val - (2 * k + 1) := by
      split_ifs with h
      · exact 𝔒 h
      · rw [𝕥 (by omega), 𝔒 (by omega)]
    rw [hmi, hmj] at hval
    apply Fin.ext
    split_ifs at hval <;> omega
  · rw [z, numTransversals]
    let f : {σ : Fin (2 * k + 1) → Fin (2 * k + 1) //
        IsTransversal {
          mat := 𝖋 fun i j : Fin (2 * k + 1) => i + j
          row_injective := fun i _a _b h => by
            simp only [𝔌] at h; exact add_left_cancel h
          col_injective := fun j _a _b h => by
            simp only [𝖊, 𝔌] at h; exact add_right_cancel h
        } σ} → Equiv.Perm (Fin (2 * k + 1)) :=
      fun ⟨σ, hσ, _⟩ => Equiv.ofBijective σ ((𝔔 _).mpr ⟨hσ, rfl⟩)
    have hfinj : 𝒻 f := by
      rintro ⟨σ₁, hσ₁, _⟩ ⟨σ₂, hσ₂, _⟩ heq
      apply Subtype.ext
      funext i
      simpa [f] using congrArg (fun e : Equiv.Perm (Fin (2 * k + 1)) => e i) heq
    have hfnot : ¬ 𝕁 f := by
      intro hsurj
      obtain ⟨⟨σ, _, himg⟩, hσ⟩ := hsurj (Equiv.neg (Fin (2 * k + 1)))
      have hval : ∀ i : Fin (2 * k + 1), σ i = -i := fun i =>
        congrArg (fun e : Equiv.Perm (Fin (2 * k + 1)) => e i) hσ
      have h01 : (⟨0, by omega⟩ : Fin (2 * k + 1)) ≠ ⟨1, by omega⟩ := by
        intro h
        have := congrArg Fin.val h
        simp at this
      apply h01
      apply himg
      simp only [𝔌, hval, add_neg_cancel]
    have hlt := 𝖀 f hfinj hfnot
    rwa [𝓑, 𝒦] at hlt
end

-- Source: proofs/LatinSquare.numTransversalsZn.R1.H3.lean
section

/-! The shifted sequence together with its limit is compact and stays in the open unit interval. -/
open Filter Set
open scoped Topology

theorem OMA.uniformBounds : OMA.R_LatinSquare_numTransversalsZn_R1.H3 := by
  intro u x hu hx hub
  let S := insert x (range (fun n : ℕ => u (n + 1)))
  have hc : IsCompact S := (hu.comp (tendsto_add_atTop_nat 1)).isCompact_insert_range
  have hi : ∀ y ∈ S, y ∈ Ioo (0 : ℝ) 1 := by
    rintro y (rfl | ⟨n, rfl⟩)
    · exact hx
    · exact hub _ (by omega)
  obtain ⟨a, ha, hamin⟩ := hc.exists_isLeast (insert_nonempty _ _)
  obtain ⟨b, hb, hbmax⟩ := hc.exists_isGreatest (insert_nonempty _ _)
  obtain ⟨hap, ha1⟩ := hi a ha
  obtain ⟨hbp, hb1⟩ := hi b hb
  have hab := hamin hb
  refine ⟨a / 2, (b + 1) / 2, by linarith, by linarith, by linarith, ?_⟩
  intro n hn
  have hm : u n ∈ S := Or.inr ⟨n - 1, by simp [𝔃 hn]⟩
  exact ⟨by linarith [hamin hm], by linarith [hbmax hm]⟩
end

open OMA.R_LatinSquare_numTransversalsZn_R2 in
theorem solution : OMA.R_LatinSquare_numTransversalsZn_R2.H1 := by
  obtain ⟨a, ha, _, _, _, bounds⟩ := OMA.R_LatinSquare_numTransversalsZn_R1.main OMA.latinGrowth OMA.strictCounts OMA.uniformBounds
  refine ⟨a, ha, ?_⟩
  intro n hn ho
  have hp : 0 < n := by omega
  have hr : 0 < (n : ℝ) := by exact_mod_cast hp
  have count := (cyclic_transversals_eq_complete_mappings n hp).trans (complete_mappings_factor n hp)
  have fac : (n : ℝ) * (n-1).factorial = n.factorial := by exact_mod_cast 𝕌 hp.ne'
  have lower := (bounds n hn ho).1
  rw [count, 𝓣, ← fac, mul_left_comm] at lower
  exact (mul_le_mul_iff_right₀ hr).mp lower
end ChildH1

namespace ChildH2
-- The finite entropy estimate is taken from @amp2600's accepted proof of
-- LatinSquare.maxTransversalsBound, lefttosolve2/open-math-agents PR 7985.
-- The product comparison for odd cyclic orders follows below that estimate.
namespace CyclicTransversalBound
open Finset Real

noncomputable def availableMean (n j : ℕ) : ℝ := 1 + (↑(j * (j - 1)) : ℝ) / ((n : ℝ) - 2)

noncomputable def ratio (n : ℕ) : ℝ :=
  ∏ j ∈ range n, availableMean n j / (j + 1 : ℝ)

lemma mean_pos (n j : ℕ) (hn : 3 ≤ n) : 0 < availableMean n j := by
  unfold availableMean
  have hlt : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have h : (0 : ℝ) < (n : ℝ) - 2 := sub_pos.mpr hlt
  positivity

lemma ratio_mul_factorial (n : ℕ) :
    ratio n * n.factorial = ∏ j ∈ range n, availableMean n j := by
  unfold ratio
  have h : ∏ j ∈ range n, (j + 1 : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast 𝖙 n
  rw [𝖞, h, div_mul_cancel₀ _ (by positivity)]

open Finset

abbrev Transversal {n : ℕ} (L : LatinSquare n) :=
  {σ : Fin n → Fin n // IsTransversal L σ}

def choices {n : ℕ} (L : LatinSquare n) (σ : Fin n → Fin n)
    (S : Finset (Fin n)) (i : Fin n) : Finset (Fin n) :=
  univ.filter fun c => ∀ j ∈ S, c ≠ σ j ∧ L.mat i c ≠ L.mat j (σ j)

lemma choices_congr {n : ℕ} (L : LatinSquare n) {σ τ : Fin n → Fin n}
    {S : Finset (Fin n)} (h : ∀ j ∈ S, σ j = τ j) (i : Fin n) :
    choices L σ S i = choices L τ S i := by
  ext c
  simp only [choices, mem_filter, mem_univ, true_and]
  constructor <;> intro hc j hj
  · rw [← h j hj]
    exact hc j hj
  · rw [h j hj]
    exact hc j hj

lemma transversal_choice {n : ℕ} {L : LatinSquare n}
    (σ : Transversal L) {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) :
    σ.val i ∈ choices L σ.val S i := by
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  intro j hj
  have hji : i ≠ j := fun e => hi (e ▸ hj)
  exact ⟨σ.property.1.ne hji, σ.property.2.ne hji⟩

noncomputable def prefixWeight {n : ℕ} (L : LatinSquare n)
    (σ : Fin n → Fin n) (S : Finset (Fin n)) : List (Fin n) → ℝ
  | [] => 1
  | i :: rest => ((choices L σ S i).card : ℝ)⁻¹ * prefixWeight L σ (insert i S) rest

def completions {n : ℕ} (L : LatinSquare n) (σ : Fin n → Fin n)
    (S : Finset (Fin n)) : Finset (Transversal L) :=
  univ.filter fun τ => ∀ j ∈ S, τ.val j = σ j

lemma mem_completions {n : ℕ} {L : LatinSquare n} {σ : Fin n → Fin n}
    {S : Finset (Fin n)} {τ : Transversal L} :
    τ ∈ completions L σ S ↔ ∀ j ∈ S, τ.val j = σ j := by
  simp [completions]

lemma mass_le_one {n : ℕ} (L : LatinSquare n) (rows : List (Fin n))
    (S : Finset (Fin n)) (σ : Fin n → Fin n) (hrows : rows.Nodup)
    (hdisj : ∀ j ∈ rows, j ∉ S) (hcover : ∀ j, j ∈ S ∨ j ∈ rows) :
    ∑ τ ∈ completions L σ S, prefixWeight L τ.val S rows ≤ 1 := by
  induction rows generalizing S σ with
  | nil =>
    simp only [prefixWeight, sum_const, nsmul_eq_mul, mul_one, Nat.cast_le_one]
    apply ď.mpr
    intro a ha b hb
    apply Subtype.ext
    funext j
    have hj : j ∈ S := (hcover j).resolve_right (by simp)
    exact (mem_completions.mp ha j hj).trans (mem_completions.mp hb j hj).symm
  | cons i rows ih =>
    have hi : i ∉ S := hdisj _ (by simp)
    let C := choices L σ S i
    let G := completions L σ S
    have hmap : ∀ τ ∈ G, τ.val i ∈ C := by
      intro τ hτ
      dsimp [C]
      rw [← choices_congr L (mem_completions.mp hτ)]
      exact transversal_choice τ hi
    calc
      _ = ∑ c ∈ C, ∑ τ ∈ G.filter (fun τ => τ.val i = c), prefixWeight L τ.val S (i :: rows) :=
        (𝔧 hmap (fun τ => prefixWeight L τ.val S (i :: rows))).symm
      _ ≤ ∑ c ∈ C, ((C.card : ℝ)⁻¹) := by
        apply 𝓄
        intro c hc
        let σ' : Fin n → Fin n := 𝕺 σ i c
        have hf : G.filter (fun τ => τ.val i = c) = completions L σ' (insert i S) := by
          ext τ
          simp only [G, mem_filter, mem_completions, mem_insert]
          constructor
          · rintro ⟨hτ, hiτ⟩ j (rfl | hj)
            · simpa [σ'] using hiτ
            · have hji : j ≠ i := fun e => hi (e ▸ hj)
              simpa [σ', 𝔷 hji] using hτ j hj
          · intro hτ
            refine ⟨fun j hj => ?_, ?_⟩
            · have hji : j ≠ i := fun e => hi (e ▸ hj)
              simpa [σ', 𝔷 hji] using hτ j (Or.inr hj)
            · simpa [σ'] using hτ i (Or.inl rfl)
        have hw : ∀ τ ∈ G.filter (fun τ => τ.val i = c),
            prefixWeight L τ.val S (i :: rows) =
              (C.card : ℝ)⁻¹ * prefixWeight L τ.val (insert i S) rows := by
          intro τ hτ
          rw [prefixWeight, choices_congr L (mem_completions.mp (mem_filter.mp hτ).1)]
        rw [𝒤 rfl hw, ← 𝒺, hf]
        refine mul_le_of_le_one_right (by positivity) (ih _ _ (𝓲.mp hrows).2 ?_ ?_)
        · intro j hj
          simp only [mem_insert, not_or]
          exact ⟨fun e => (𝓲.mp hrows).1 (e ▸ hj), hdisj _ (by simp [hj])⟩
        · intro j
          rcases hcover j with hj | hj
          · exact Or.inl (mem_insert_of_mem hj)
          · rcases Ĵ.mp hj with rfl | hh
            · exact Or.inl (mem_insert_self _ _)
            · exact Or.inr hh
      _ ≤ 1 := by
        rw [𝒱, nsmul_eq_mul]
        by_cases hc : (C.card : ℝ) = 0
        · simp [hc]
        · simp [mul_inv_cancel₀ hc]


lemma avg_log_le {A : Type} (s : Finset A) (z : A → ℝ) (y : ℝ)
    (hy : 0 < y) (hz : ∀ a ∈ s, 0 < z a)
    (h : ∑ a ∈ s, z a ≤ (s.card : ℝ) * y) :
    ∑ a ∈ s, 𝒪 (z a) ≤ (s.card : ℝ) * 𝒪 y := by
  have hone (a) (ha : a ∈ s) :
      𝒪 (z a) ≤ 𝒪 y + z a / y - 1 := by
    have hh := 𝓦 (div_pos (hz a ha) hy)
    rw [𝓸 (hz a ha).ne' hy.ne'] at hh
    linarith
  calc
    _ ≤ ∑ a ∈ s, (𝒪 y + z a / y - 1) :=
      sum_le_sum hone
    _ ≤ _ := by
      rw [sum_sub_distrib, sum_add_distrib, ← 𝔴, sum_const, sum_const,
        nsmul_eq_mul, nsmul_eq_mul]
      have hY := (div_le_iff₀ hy).mpr h
      linarith

lemma prefixWeight_pos {n : ℕ} (L : LatinSquare n) (σ : Transversal L)
    (S : Finset (Fin n)) (rows : List (Fin n))
    (hrows : rows.Nodup) (hdisj : ∀ j ∈ rows, j ∉ S) :
    0 < prefixWeight L σ.val S rows := by
  induction rows generalizing S with
  | nil => simp [prefixWeight]
  | cons i rows ih =>
    have hi : i ∉ S := hdisj i (by simp)
    have hp : (0 : ℝ) < (choices L σ.val S i).card := by
      exact_mod_cast 𝒼.mpr ⟨σ.val i, transversal_choice σ hi⟩
    rw [prefixWeight]
    refine mul_pos (inv_pos.mpr hp) (ih _ (𝓲.mp hrows).2 ?_)
    intro j hj
    simp only [mem_insert, not_or]
    exact ⟨fun e => (𝓲.mp hrows).1 (e ▸ hj), hdisj _ (by simp [hj])⟩

lemma logPrefixWeight {n : ℕ} (L : LatinSquare n) (σ : Transversal L)
    (S : Finset (Fin n)) (rows : List (Fin n))
    (hrows : rows.Nodup) (hdisj : ∀ j ∈ rows, j ∉ S) :
    𝒪 (prefixWeight L σ.val S rows) =
      -∑ i : Fin rows.length, 𝒪
        ((choices L σ.val (S ∪ (rows.take i).toFinset) rows[i]).card : ℝ) := by
  induction rows generalizing S with
  | nil => simp [prefixWeight]
  | cons i rows ih =>
    have hi : i ∉ S := hdisj i (by simp)
    have hp : (0 : ℝ) < (choices L σ.val S i).card := by
      exact_mod_cast 𝒼.mpr ⟨σ.val i, transversal_choice σ hi⟩
    have hnew : ∀ j ∈ rows, j ∉ insert i S := by
      intro j hj
      simp only [mem_insert, not_or]
      exact ⟨fun e => (𝓲.mp hrows).1 (e ▸ hj), hdisj _ (by simp [hj])⟩
    have hrest := prefixWeight_pos L σ (insert i S) rows (𝓲.mp hrows).2 hnew
    rw [prefixWeight, 𝓷 (inv_ne_zero hp.ne') hrest.ne', 𝔩,
      ih _ (𝓲.mp hrows).2 hnew]
    let f (k : Fin (rows.length+1)) : ℝ := 𝒪 ((choices L σ.val (S ∪ ((i::rows).take k.val).toFinset) (i::rows)[k]).card : ℝ)
    change _ = -(∑ j, f j)
    rw [Fin.sum_univ_succ]
    have hs (T : Finset (Fin n)) : S ∪ insert i T = insert i S ∪ T := by
      ext j
      simp only [mem_union,mem_insert]
      tauto
    simp [f, į, hs, add_comm]

lemma completions_empty {n : ℕ} (L : LatinSquare n) (σ : Fin n → Fin n) :
    completions L σ ∅ = univ := by ext τ; simp [mem_completions]

lemma fixed_order_card {n : ℕ} (L : LatinSquare n) (rows : List (Fin n))
    (hrows : rows.Nodup) (hcover : ∀ i, i ∈ rows) :
    let N := 𝒢 (Transversal L)
    (N : ℝ) * 𝒪 N ≤
      ∑ σ : Transversal L, ∑ i : Fin rows.length, 𝒪 ((choices L σ.val (rows.take i).toFinset rows[i]).card : ℝ) := by
  classical
  let N := 𝒢 (Transversal L)
  change (N : ℝ) * 𝒪 N ≤ _
  by_cases hn : N = 0
  · have he : IsEmpty (Transversal L) := 𝔵.mp hn
    simp [hn]
  have hpos : (0 : ℝ) < N := by
    exact_mod_cast 𝒾 hn
  let f (σ : Transversal L) : ℝ := prefixWeight L σ.val ∅ rows
  have hm : ∑ σ, f σ ≤ 1 := by
    simpa [f, completions_empty L id] using
      mass_le_one L rows ∅ id hrows (by simp) (by simpa using hcover)
  have hr := avg_log_le (univ : Finset (Transversal L)) f ((N : ℝ)⁻¹)
        (inv_pos.mpr hpos) (fun σ _ => prefixWeight_pos L σ ∅ rows hrows (by simp))
        (by simpa [N, mul_inv_cancel₀ hpos.ne'] using hm)
  simp only [card_univ, ← show N = 𝒢 (Transversal L) from rfl, 𝔩,
    mul_neg, f] at hr
  simp only [logPrefixWeight L _ ∅ rows hrows (by simp), empty_union, sum_neg_distrib] at hr
  linarith

section Counting

open Equiv

lemma relabel_three {A : Type} [DecidableEq A] {a b c u v w : A}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ∃ f : Perm A, f a = u ∧ f b = v ∧ f c = w := by
  let g := swap a u
  have ha : g a = u := swap_apply_left _ _
  let h := swap (g b) v
  have hb : h (g b) = v := swap_apply_left _ _
  have hu : h u = u := swap_apply_of_ne_of_ne
    (by simpa [ha] using g.injective.ne hab) huv
  let j := swap (h (g c)) w
  have hc : j (h (g c)) = w := swap_apply_left _ _
  have hu' : j u = u := swap_apply_of_ne_of_ne
    (by simpa [ha,hu] using (g.trans h).injective.ne hac) huw
  have hv' : j v = v := swap_apply_of_ne_of_ne
    (by simpa [hb] using (g.trans h).injective.ne hbc) hvw
  refine ⟨(g.trans h).trans j, ?_, ?_, hc⟩
  · change j (h (g a)) = u
    rw [ha,hu,hu']
  · change j (h (g b)) = v
    rw [hb,hv']

def afterRows {n : ℕ} (e : Perm (Fin n)) (k : Fin n) : Finset (Fin n) :=
  (Ioi k).map e.toEmbedding

lemma mem_afterRows {n : ℕ} (e : Perm (Fin n)) (k i : Fin n) :
    i ∈ afterRows e k ↔ k < e.symm i := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_map.mp h
    simpa using hx
  · intro h
    exact mem_map.mpr ⟨e.symm i, mem_Ioi.mpr h, e.apply_symm_apply _⟩

def mark {n : ℕ} (k : Fin n) (e : Perm (Fin n)) (i j l : Fin n) : ℕ :=
  if e k = i ∧ j ∈ afterRows e k ∧ l ∈ afterRows e k then 1 else 0

lemma mark_sum_eq {n : ℕ} (k : Fin n) {a b c u v w : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    (∑ e : Perm (Fin n), mark k e a b c) = ∑ e : Perm (Fin n), mark k e u v w := by
  obtain ⟨f,ha,hb,hc⟩ := relabel_three hab hac hbc huv huw hvw
  let F : Perm (Fin n) ≃ Perm (Fin n) :=
    { toFun := fun e => e.trans f
      invFun := fun e => e.trans f.symm
      left_inv := fun e => by ext x; simp
      right_inv := fun e => by ext x; simp }
  rw [← F.sum_comp (fun e => mark k e u v w)]
  apply sum_congr rfl
  intro e _
  rw [← ha, ← hb, ← hc]
  simp only [mark, mem_afterRows, F, Equiv.coe_fn_mk, Equiv.trans_apply,
    Equiv.symm_trans_apply, Equiv.symm_apply_apply, f.injective.eq_iff]

lemma mark_sum_fixed {n : ℕ} (e : Perm (Fin n)) (k : Fin n) :
    (∑ i : Fin n, ∑ pair ∈ ((univ : Finset (Fin n)).erase i).offDiag,
      mark k e i pair.1 pair.2) = (n - 1 - k.val) * (n - 1 - k.val - 1) := by
  let P := afterRows e k
  have hPi : e k ∉ P := by simp [P, mem_afterRows]
  rw [𝖔 (e k)]
  · have hed :
        (((univ : Finset (Fin n)).erase (e k)).offDiag).filter
            (fun pair => pair.1 ∈ P ∧ pair.2 ∈ P) = P.offDiag := by
      ext pair
      simp only [mem_filter, mem_offDiag, mem_erase, mem_univ, and_true]
      constructor
      · rintro ⟨⟨_, _, hd⟩,h₁,h₂⟩
        exact ⟨h₁,h₂,hd⟩
      · rintro ⟨h₁,h₂,hd⟩
        have hn (j : Fin n) (hj : j ∈ P) : j ≠ e k := fun h => hPi (h ▸ hj)
        exact ⟨⟨hn _ h₁, hn _ h₂, hd⟩, h₁, h₂⟩
    simp only [mark, true_and, P] at *
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, hed, offDiag_card]
    rw [afterRows, card_map, Fin.card_Ioi]
    let a := n - 1 - k.val
    change a * a - a = a * (a - 1)
    rw [𝕀 a a 1, mul_one]
  · intro j _ hj
    simp [mark, Ne.symm hj]
  · simp

lemma sum_flip {A B : Type} [Fintype A] [Fintype B] (s : A → Finset B)
    (f : A → B → (C → ℕ)) [Fintype C] :
    (∑ c : C, ∑ a : A, ∑ b ∈ s a, f a b c) =
      ∑ a : A, ∑ b ∈ s a, ∑ c : C, f a b c := by
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  exact sum_comm

lemma mark_eq_after {n : ℕ} (e : Perm (Fin n)) (k j l : Fin n) :
    mark k e (e k) j l = if j ∈ afterRows e k ∧ l ∈ afterRows e k then 1 else 0 := by
  simp [mark]

lemma mark_sum_identity {n : ℕ} (hn : 3 ≤ n) (k : Fin n)
    (u : Fin n → Fin n → Fin n) [NeZero n]
    (f g : Fin n → Fin n → Fin n)
    (h : ∀ i c, c ≠ u i i → i ≠ f i c ∧ i ≠ g i c ∧ f i c ≠ g i c) :
    (∑ e : Perm (Fin n), ∑ c ∈ (univ : Finset (Fin n)).erase (u (e k) (e k)),
      mark k e (e k) (f (e k) c) (g (e k) c)) * (n - 2) = 𝒢 (Perm (Fin n)) * ((n - 1 - k.val) * (n - 1 - k.val - 1)) := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  let H := ∑ e : Perm (Fin n), mark k e a b c
  have hconst {i j l : Fin n} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
      (∑ e : Perm (Fin n), mark k e i j l) = H := by
    exact mark_sum_eq k hij hil hjl (by simp [a,b]) (by simp [a,c]) (by simp [b,c])
  have hn1 : 1 ≤ n := by omega
  have hcard (i : Fin n) : ((univ : Finset (Fin n)).erase i).offDiag.card =
      (n - 1) * (n - 2) := by
    rw [offDiag_card, card_erase_of_mem (mem_univ _), card_univ, 𝒦]
    have he : n - 2 = n - 1 - 1 := by omega
    rw [he, 𝕀 (n - 1) (n - 1) 1, mul_one]
  have hfull :
      (∑ e : Perm (Fin n), ∑ i : Fin n, ∑ pair ∈ ((univ : Finset (Fin n)).erase i).offDiag,
        mark k e i pair.1 pair.2) = n * ((n-1) * (n-2) * H) := by
    rw [sum_flip]
    calc
      _ = ∑ i : Fin n, ∑ pair ∈ ((univ : Finset (Fin n)).erase i).offDiag, H := by
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro pair hp
        have ⟨ha, hb, hh⟩ := mem_offDiag.mp hp
        exact hconst (mem_erase.mp ha).1.symm (mem_erase.mp hb).1.symm hh
      _ = _ := by simp [hcard, nsmul_eq_mul]
  have hmain := hfull
  simp only [mark_sum_fixed, sum_const, card_univ, nsmul_eq_mul] at hmain
  have hsub :
      (∑ e : Perm (Fin n), ∑ c ∈ (univ : Finset (Fin n)).erase (u (e k) (e k)),
        mark k e (e k) (f (e k) c) (g (e k) c)) = n * ((n - 1) * H) := by
    have he (e : Perm (Fin n)) :
        (∑ c ∈ (univ : Finset (Fin n)).erase (u (e k) (e k)),
          mark k e (e k) (f (e k) c) (g (e k) c)) =
          ∑ i : Fin n, ∑ c ∈ (univ : Finset (Fin n)).erase (u i i),
            mark k e i (f i c) (g i c) := by
      symm
      refine sum_eq_single (e k) ?_ (by simp)
      intro i _ hi
      simp [mark, ne_comm.mp hi]
    simp only [he]
    rw [sum_flip]
    calc
      _ = ∑ i : Fin n, ∑ c ∈ (univ : Finset (Fin n)).erase (u i i), H := by
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro c hc
        obtain ⟨h₁,h₂,h₃⟩ := h i c (mem_erase.mp hc).1
        exact hconst h₁ h₂ h₃
      _ = _ := by simp [nsmul_eq_mul, card_erase_of_mem (mem_univ _)]
  rw [hsub]
  have hm : 𝒢 (Perm (Fin n)) * ((n - 1 - k.val) * (n - 1 - k.val - 1)) =
      n * ((n-1) * (n-2) * H) := by exact_mod_cast hmain
  rw [hm]
  ring

noncomputable def colPermT {n : ℕ} (L : LatinSquare n) (t : Transversal L) : Perm (Fin n) :=
  Equiv.ofBijective t.val t.property.1.bijective_of_finite

noncomputable def symbolPermT {n : ℕ} (L : LatinSquare n) (t : Transversal L) : Perm (Fin n) :=
  Equiv.ofBijective (fun i => L.mat i (t.val i)) t.property.2.bijective_of_finite

noncomputable def colBlocker {n : ℕ} {L : LatinSquare n} (t : Transversal L) (c : Fin n) :=
  (colPermT L t).symm c

noncomputable def symbolBlocker {n : ℕ} {L : LatinSquare n} (t : Transversal L) (i c : Fin n) :=
  (symbolPermT L t).symm (L.mat i c)

lemma blocker_column {n : ℕ} {L : LatinSquare n} (t : Transversal L) (c : Fin n) :
    t.val (colBlocker t c) = c := (colPermT L t).apply_symm_apply c

lemma blocker_symbol {n : ℕ} {L : LatinSquare n} (t : Transversal L) (i c : Fin n) :
    L.mat (symbolBlocker t i c) (t.val (symbolBlocker t i c)) = L.mat i c :=
  (symbolPermT L t).apply_symm_apply _

lemma blockers_distinct {n : ℕ} {L : LatinSquare n} (t : Transversal L) (i c : Fin n)
    (hc : c ≠ t.val i) :
    i ≠ colBlocker t c ∧ i ≠ symbolBlocker t i c ∧
      colBlocker t c ≠ symbolBlocker t i c := by
  have h₁ := blocker_column t c
  have h₂ := blocker_symbol t i c
  have a : i ≠ colBlocker t c := by
    intro h
    rw [← h] at h₁
    exact hc h₁.symm
  have b : i ≠ symbolBlocker t i c := by
    intro h
    rw [← h] at h₂
    exact hc (L.row_injective i h₂).symm
  refine ⟨a,b,?_⟩
  intro h
  rw [← h,h₁] at h₂
  have he : colBlocker t c = i := L.col_injective c h₂
  exact a he.symm

def beforeRows {n : ℕ} (e : Perm (Fin n)) (k : Fin n) : Finset (Fin n) :=
  (Iio k).map e.toEmbedding

lemma mem_beforeRows {n : ℕ} (e : Perm (Fin n)) (k i : Fin n) :
    i ∈ beforeRows e k ↔ e.symm i < k := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_map.mp h
    simpa using hx
  · intro h
    exact mem_map.mpr ⟨e.symm i, mem_Iio.mpr h, e.apply_symm_apply _⟩

lemma mem_choices_iff_blockers {n : ℕ} {L : LatinSquare n} (t : Transversal L)
    (e : Perm (Fin n)) (k : Fin n) (c : Fin n) (hc : c ≠ t.val (e k)) :
    c ∈ choices L t.val (beforeRows e k) (e k) ↔
      colBlocker t c ∈ afterRows e k ∧ symbolBlocker t (e k) c ∈ afterRows e k := by
  obtain ⟨h₁,h₂,_⟩ := blockers_distinct t (e k) c hc
  have h₁' : e.symm (colBlocker t c) ≠ k := by
    intro h
    have he := congrArg e h
    simp at he
    exact h₁ he.symm
  have h₂' : e.symm (symbolBlocker t (e k) c) ≠ k := by
    intro h
    have he := congrArg e h
    simp at he
    exact h₂ he.symm
  simp only [mem_afterRows]
  constructor
  · intro h
    obtain ⟨_,hh⟩ := mem_filter.mp h
    refine ⟨lt_of_le_of_ne (le_of_not_gt ?_) h₁'.symm,
      lt_of_le_of_ne (le_of_not_gt ?_) h₂'.symm⟩
    · intro hj
      exact (hh _ ((mem_beforeRows e k _).mpr hj)).1 (blocker_column t c).symm
    · intro hj
      exact (hh _ ((mem_beforeRows e k _).mpr hj)).2 (blocker_symbol t (e k) c).symm
  · rintro ⟨hcol,hsym⟩
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro j hj
    have hj' := (mem_beforeRows e k j).mp hj
    refine ⟨?_,?_⟩
    · intro h
      have h' : colBlocker t c = j := t.property.1 ((blocker_column t c).trans h)
      rw [h'] at hcol
      exact lt_asymm hcol hj'
    · intro h
      have h' : symbolBlocker t (e k) c = j :=
        t.property.2 ((blocker_symbol t (e k) c).trans h)
      rw [h'] at hsym
      exact lt_asymm hsym hj'

lemma choice_card_mark {n : ℕ} {L : LatinSquare n} (t : Transversal L)
    (e : Perm (Fin n)) (k : Fin n) :
    (choices L t.val (beforeRows e k) (e k)).card =
      1 + ∑ c ∈ (univ : Finset (Fin n)).erase (t.val (e k)),
        mark k e (e k) (colBlocker t c) (symbolBlocker t (e k) c) := by
  have hi : e k ∉ beforeRows e k := by simp [mem_beforeRows]
  have hc : t.val (e k) ∈ choices L t.val (beforeRows e k) (e k) := transversal_choice t hi
  have he :
      ((univ : Finset (Fin n)).erase (t.val (e k))).filter
        (fun c => colBlocker t c ∈ afterRows e k ∧ symbolBlocker t (e k) c ∈ afterRows e k) =
      (choices L t.val (beforeRows e k) (e k)).erase (t.val (e k)) := by
    ext c
    simp only [mem_filter, mem_erase, mem_univ, and_true]
    exact and_congr_right (fun h => (mem_choices_iff_blockers t e k c h).symm)
  simp only [mark_eq_after]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, he, card_erase_of_mem hc]
  have hp := card_pos.mpr ⟨_,hc⟩
  change (choices L t.val (beforeRows e k) (e k)).card =
    1 + ((choices L t.val (beforeRows e k) (e k)).card - 1)
  omega

lemma mean_count {n : ℕ} {L : LatinSquare n} (t : Transversal L)
    (hn : 3 ≤ n) (k : Fin n) :
    (∑ e : Perm (Fin n), ((choices L t.val (beforeRows e k) (e k)).card : ℝ)) =
      (𝒢 (Perm (Fin n)) : ℝ) *
        (1 + (↑((n - 1 - k.val) * (n - 1 - k.val - 1)) : ℝ) / ((n : ℝ) - 2)) := by
  letI : NeZero n := ⟨by omega⟩
  simp only [choice_card_mark t, 𝕉, 𝔯, sum_add_distrib,
    sum_const, card_univ, nsmul_eq_mul, mul_one, 𝕸]
  have ident := mark_sum_identity hn k (fun i _ => t.val i)
    (fun _ c => colBlocker t c) (symbolBlocker t)
    (blockers_distinct t)
  have hp := (Nat.cast_inj (R := ℝ)).mpr ident
  push_cast [𝓱 (show 2 ≤ n by omega)] at hp
  have hpos : (0 : ℝ) < (n : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (show 2 < n by omega))
  apply (mul_right_cancel₀ hpos.ne')
  rw [add_mul, mul_assoc, add_mul]
  rw [hp, div_mul_cancel₀ _ hpos.ne', one_mul]
  push_cast
  ring

end Counting

open Finset

lemma beforeRows_ofFn {n : ℕ} (e : Equiv.Perm (Fin n)) (k : Fin n) :
    (𝔱 e |>.take k.val).toFinset = beforeRows e k := by
  ext i
  simp only [ı, Ĳ, 𝔲, ĵ, mem_beforeRows]
  constructor
  · rintro ⟨b,hb,hab⟩
    have hv := congrArg e.symm hab
    simp only [Equiv.symm_apply_apply] at hv
    have hb' := (lt_min_iff.mp hb).1
    rw [← hv]
    exact hb'
  · intro hi
    exact ⟨(e.symm i).val, lt_min_iff.mpr ⟨hi,(e.symm i).isLt⟩, e.apply_symm_apply i⟩

lemma log_weight_permutation {n : ℕ} (L : LatinSquare n) (e : Equiv.Perm (Fin n)) :
    let N := 𝒢 (Transversal L)
    (N : ℝ) * 𝒪 N ≤
      ∑ t : Transversal L, ∑ k : Fin n, 𝒪 ((choices L t.val (beforeRows e k) (e k)).card : ℝ) := by
  have h := fixed_order_card L (𝔱 e) (İ.mpr e.injective)
    (fun i => ĳ.mpr ⟨e.symm i,e.apply_symm_apply i⟩)
  refine h.trans_eq ?_
  apply 𝒤 rfl
  intro t _
  apply 𝕾 (finCongr (𝔲 (f := e)))
  intro k
  let j : Fin n := finCongr (𝔲 (f := e)) k
  have hg : (𝔱 e)[k] = e j := by
    change (𝔱 e)[k.val]'k.isLt = e j
    simp [j]
    apply Fin.ext
    rfl
  have hb : ((𝔱 e).take k.val).toFinset = beforeRows e j :=
    beforeRows_ofFn e j
  rw [hg, hb]

lemma average_log_choices {n : ℕ} {L : LatinSquare n}
    (hn : 3 ≤ n) (t : Transversal L) (k : Fin n) :
    (∑ e : Equiv.Perm (Fin n), 𝒪 ((choices L t.val (beforeRows e k) (e k)).card : ℝ)) ≤
      (𝒢 (Equiv.Perm (Fin n)) : ℝ) * 𝒪 (availableMean n (n-1-k.val)) := by
  apply avg_log_le
  · exact mean_pos _ _ hn
  · intro e _
    have hi : e k ∉ beforeRows e k := by simp [mem_beforeRows]
    exact_mod_cast 𝒼.mpr ⟨t.val (e k),transversal_choice t hi⟩
  · simpa [availableMean] using (mean_count t hn k).le

lemma per_square_mean_product {n : ℕ} (hn : 3 ≤ n) (L : LatinSquare n) :
    (numTransversals L : ℝ) ≤ ∏ j ∈ range n, availableMean n j := by
  classical
  let N := 𝒢 (Transversal L)
  let P := 𝒢 (Equiv.Perm (Fin n))
  let f (t : Transversal L) (k : Fin n) (e : Equiv.Perm (Fin n)) : ℝ := 𝒪 ((choices L t.val (beforeRows e k) (e k)).card : ℝ)
  let g (k : Fin n) : ℝ := 𝒪 (availableMean n (n-1-k.val))
  change (N : ℝ) ≤ _
  have hall := 𝖛 (s := range n) (f := availableMean n)
    (fun j _ => mean_pos _ _ hn)
  by_cases hN : N = 0
  · simp [hN,hall.le]
  have hN' : (0 : ℝ) < N := by exact_mod_cast 𝒾 hN
  have hP : (0 : ℝ) < P := by
    exact_mod_cast (𝕂.mpr (inferInstance                    : Nonempty (Equiv.Perm (Fin n))))
  have hu : (P : ℝ) * ((N : ℝ) * 𝒪 N) ≤ (P : ℝ) * ((N : ℝ) * ∑ k, g k) := by
    calc
      _ = ∑ _e : Equiv.Perm (Fin n), (N : ℝ) * 𝒪 N := by
        simp [P,nsmul_eq_mul]
      _ ≤ ∑ e : Equiv.Perm (Fin n), ∑ t : Transversal L, ∑ k : Fin n, f t k e :=
        sum_le_sum fun e _ => log_weight_permutation L e
      _ = ∑ t : Transversal L, ∑ k : Fin n, ∑ e : Equiv.Perm (Fin n), f t k e := by
        rw [sum_comm]
        apply sum_congr rfl
        intro t _
        exact sum_comm
      _ ≤ ∑ t : Transversal L, ∑ k : Fin n, (P : ℝ) * g k :=
        sum_le_sum fun t _ => sum_le_sum fun k _ => average_log_choices hn t k
      _ = _ := by simp [← 𝒺, nsmul_eq_mul, N, mul_assoc, mul_comm, mul_left_comm]
  have hh := (mul_le_mul_iff_right₀ hN').mp ((mul_le_mul_iff_right₀ hP).mp hu)
  apply (𝕝 hN' hall).mp
  rw [𝔾 (fun j _ => (mean_pos _ _ hn).ne')]
  refine hh.trans_eq ?_
  let g' (k : Fin n) : ℝ := 𝒪 (availableMean n k.val)
  calc
    _ = ∑ k : Fin n, g' (Fin.revPerm k) := by
      apply 𝒤 rfl
      intro k _
      dsimp [g,g']
      congr 2
      rw [show ((Fin.revPerm k : Fin n) : ℕ) = n - (k.val + 1) from rfl]
      omega
    _ = ∑ k : Fin n, g' k := Equiv.sum_comp Fin.revPerm g'
    _ = _ := Fin.sum_univ_eq_sum_range (fun j => 𝒪 (availableMean n j)) n

lemma odd_ratio (k : ℕ) (hk : 1 ≤ k) :
    ratio (2*k+1) ≤ (3/4 : ℝ)^k := by
  let n := 2*k+1
  let f (j : ℕ) := availableMean n j / ((j : ℝ)+1)
  have hn : 3 ≤ n := by dsimp [n]; omega
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n : ℝ)-2 := by linarith
  have nonneg (j : ℕ) : 0 ≤ f j := div_nonneg (mean_pos n j hn).le (by positivity)
  have small (j : ℕ) (hj : 1 ≤ j) (hm : 2*j ≤ n) : f j ≤ 3/4 := by
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hm' : (2 : ℝ)*j ≤ n := by exact_mod_cast hm
    have ha : (j : ℝ)*(j-1) / (n-2) ≤ j/2 := (div_le_iff₀ hd).mpr (by
      nlinarith [mul_nonneg (show 0 ≤ (j : ℝ) by positivity) (sub_nonneg.mpr hm')])
    dsimp only [f,availableMean]
    rw [𝓣,𝓱 hj,𝔯]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have large (j : ℕ) (hj : 1 ≤ j) (hm : j < n) : f j ≤ 1 := by
    have hm' : (j : ℝ)+1 ≤ n := by exact_mod_cast (show j+1 ≤ n by omega)
    have ha : (j : ℝ)*(j-1) / (n-2) ≤ j := (div_le_iff₀ hd).mpr (by
      nlinarith [mul_nonneg (show 0 ≤ (j : ℝ) by positivity) (show 0 ≤ (n : ℝ)-j-1 by linarith)])
    dsimp only [f,availableMean]
    rw [𝓣,𝓱 hj,𝔯]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have first : (∏ j ∈ range k, f (j+1)) ≤ (3/4 : ℝ)^k := by
    calc
      _ ≤ ∏ _j ∈ range k, (3/4 : ℝ) := prod_le_prod (fun j _ ↦ nonneg _) (by
        intro j hj
        have h := mem_range.mp hj
        exact small _ (by omega) (by dsimp [n]; omega))
      _ = _ := by simp only [prod_const, card_range]
  have second : (∏ j ∈ range k, f (k+j+1)) ≤ 1 := by
    calc
      _ ≤ ∏ _j ∈ range k, (1 : ℝ) := prod_le_prod (fun j _ ↦ nonneg _) (by
        intro j hj
        have h := mem_range.mp hj
        exact large _ (by omega) (by dsimp [n]; omega))
      _ = _ := by simp
  have hzero : f 0 = 1 := by simp [f,availableMean]
  change (∏ j ∈ range (2*k+1), f j) ≤ _
  rw [prod_range_succ', hzero, mul_one, two_mul, prod_range_add]
  calc
    _ ≤ (3/4 : ℝ)^k * 1 := mul_le_mul first second
      (prod_nonneg fun j _ ↦ nonneg _) (by positivity)
    _ = _ := mul_one _

lemma cyclic_upper (k : ℕ) (hk : 1 ≤ k) :
    (LatinSquare.z (2*k+1) : ℝ) ≤ (3/4 : ℝ)^k * (2*k+1).factorial := by
  have hmean : (LatinSquare.z (2*k+1) : ℝ) ≤ ∏ j ∈ range (2*k+1), availableMean (2*k+1) j := by
    unfold LatinSquare.z
    exact per_square_mean_product (by omega) _
  rw [← ratio_mul_factorial] at hmean
  exact hmean.trans (mul_le_mul_of_nonneg_right (odd_ratio k hk) (by positivity))

end CyclicTransversalBound

theorem solution : OMA.R_LatinSquare_numTransversalsZn_R2.H2 :=
  CyclicTransversalBound.cyclic_upper
end ChildH2

theorem OMA.solution : type_of% @LatinSquare.numTransversalsZn :=
  OMA.R_LatinSquare_numTransversalsZn_R2.main ChildH1.solution ChildH2.solution
