import OMAStatements.S_oeis_a051233
import Mathlib
open ArithmeticFunction renaming vonMangoldt → 𝒜,vonMangoldt_nonneg → 𝒷,vonMangoldt_sum → 𝕩,vonMangoldt_apply_prime → 𝕪,vonMangoldt_apply → 𝕫,sum_Ioc_mul_eq_sum_sum → 𝕬,mul_apply → 𝕭
open ArithmeticFunction.vonMangoldt renaming residueClass → 𝒞,LFunctionResidueClassAux → 𝒬,residueClass_nonneg → 𝒿,residueClass_le → 𝓮,residueClass_apply_zero → 𝔸,eqOn_LFunctionResidueClassAux → 𝔹
open Complex renaming I → 𝒡,exp → 𝒦,ofReal_im → 𝒨,ofReal_re → 𝒪,mul_re → 𝒰,continuous_ofReal → 𝒲,I_re → 𝒼,I_im → 𝒽,norm_real → 𝓁,mul_im → 𝓇,add_re → 𝓈,norm_exp → 𝓏,continuous_exp → 𝓗,add_im → 𝓛,neg_re → 𝓢,mem_reProdIm → 𝓪,one_re → 𝓵,one_im → 𝓶,norm_I → 𝓷,abs_re_le_norm → 𝓸,integral_boundary_rect_eq_zero_of_differentiableOn → 𝓽,normSq_apply → 𝓾,zero_re → 𝓿,sub_re → 𝔄,im → 𝔜,dist_eq → 𝔭,re → 𝔯,sub_im → 𝔰,div_re → 𝔱,div_im → 𝔲,measurable_ofReal → 𝔷,normSq_add_mul_I → 𝔾,norm_add_mul_I → 𝕂,continuous_re → 𝕇,ext → 𝕌,ofReal_exp → 𝕒,exp_zero → 𝕝,zero_im → 𝕠,exp_add → 𝕡,neg_im → 𝕢,ofReal_sum → 𝖉,ofReal_sub → 𝖊,ofReal_one → 𝖋,ofReal_neg → 𝖌,ofReal_natCast → 𝖍,ofReal_mul → 𝖎,ofReal_log → 𝖏,log → 𝖐,differentiable_exp → 𝖑,differentiableOn_dslope → 𝖒,cpow_def_of_ne_zero → 𝖓,I_mul_I → 𝖔
open ENNReal renaming ofReal_lt_top → 𝕆,toReal_ofReal → 𝖆,add_lt_add_left → 𝖇,add_lt_add → 𝖈
open Filter renaming atTop → 𝒤,Tendsto → 𝒥,eventually_ge_atTop → 𝒧,eventually_gt_atTop → 𝓃,eventually_atTop → 𝓳,not_eventually → 𝕍,tendsto_atTop_mono' → ď,tendsto_atTop_atTop_of_monotone → Đ
open Filter.Eventually renaming of_forall → 𝔙
open Filter.Tendsto renaming congr' → 𝔆,atTop_div_const → 𝔘,const_mul → 𝔤,const_mul_atTop → 𝕵,congr → 𝕶
open Finset renaming Ioc → 𝒢,mem_Ioc → 𝒩,sum_congr → 𝒭,Icc → 𝒳,mem_filter → 𝒶,sum_le_sum_of_subset_of_nonneg → 𝒺,sum_nonneg → 𝓅,sum_le_sum → 𝓆,sum_sub_distrib → 𝓌,abs_sum_le_sum_abs → 𝓠,filter → 𝓥,sum_mul → 𝓫,sum_singleton → 𝓬,mem_of_mem_filter → 𝓰,Ico → 𝓱,Icc_eq_cons_Ioc → 𝓺,Ioc_subset_Ioc → 𝓼,mem_union → 𝔍,mem_sigma → 𝔎,range → 𝔏,sum_add_distrib → 𝔐,sum_cons → 𝔒,mem_singleton → 𝔗,sum_const → 𝔧,mem_range → 𝔨,Icc_add_one_left_eq_Ioc → 𝔪,mul_sum → 𝔵,sum_Ioc_consecutive → 𝔶,filter_subset → 𝕎,sum_ite_eq' → 𝕖,sum_filter → 𝕚,sum_div → 𝕦,mem_coe → 𝕧,mem_Ico → 𝕨,sum_range_one → 𝖕,sum_filter_add_sum_filter_not → 𝖖,sum_boole → 𝖗,sum_apply → 𝖘,single_le_sum → 𝖙,prod_sdiff → 𝖚,prod_ne_zero_iff → 𝖛,prod_mul_distrib → 𝖜,prod_congr → 𝖝,prod_Ico_id_eq_factorial → 𝖞,mem_image → 𝖟,mem_compl → Ā,image → ā,filter_eq_empty_iff → Ă,dvd_prod_of_mem → ă,disjoint_left → Ą,coe_filter → ą,card_union_of_disjoint → Ć,card_singleton → ć,card_sigma → Ĉ,card_le_card → ĉ,card_image_of_injOn → Ċ,card_filter_le → ċ,card_empty → Č,analyticOnNhd_sum → č,Icc_subset_Icc → Ď
open MeasureTheory renaming volume → 𝒱,setIntegral_congr_fun → 𝓄,IntegrableOn → 𝓉,integral_const_mul → 𝓊,ae_restrict_mem → 𝔛,integral_neg → 𝔡,setIntegral_union → 𝕹,setIntegral_mono_set → 𝕺,setIntegral_mono_on → 𝕻,setIntegral_indicator → 𝕼,norm_integral_le_of_norm_le → 𝕽,integral_sub → 𝕾,integral_image_eq_integral_abs_deriv_smul → 𝕿,integral_comp_exp_Ioi → 𝖀,integral_add → 𝖁,ae_of_all → 𝖂
open MeasureTheory.IntegrableOn renaming of_bound → 𝔀
open Nat renaming cast_nonneg → 𝒵,mem_primeFactors → 𝓋,floor_le → 𝓎,pos_of_ne_zero → 𝓐,factorial → 𝓓,prime_of_mem_primeFactors → 𝓔,one_le_iff_ne_zero → 𝓦,factorization_def → 𝓩,one_le_floor_iff → 𝓭,lt_floor_add_one → 𝔂,eq_sq_add_sq_iff → 𝔃,dvd_of_mem_primeFactors → 𝔅,floor_mono → 𝔈,zero_le → 𝔊,factorization_eq_zero_of_not_prime → 𝔞,floor_one → 𝔢,cast_zero → 𝔣,le_floor → 𝔫,cast_pos → 𝔬,totient_pos → 𝔺,prime_dvd_prime_iff_eq → 𝕁,prime_two → 𝕉,le_of_dvd → 𝕊,cast_one → 𝕏,cast_add → 𝕐,totient → 𝕗,mul_div_cancel' → 𝕟,factorial_pos → 𝕥,mem_divisors → 𝕮,succ_pos → 𝕷,card_Ioc → 𝕸
open Nat.Prime renaming pow_dvd_iff_le_factorization → 𝔖
open Real renaming log → 𝒝,exp → 𝒠,sqrt → 𝒣,norm_eq_abs → 𝒯,exp_nonneg → 𝒴,log_nonneg → 𝒸,exp_pos → 𝒹,sqrt_pos → 𝒻,sqrt_nonneg → 𝓂,log_div → 𝓍,log_pos → 𝓑,exp_add → 𝓒,sqrt_le_sqrt → 𝓖,add_one_le_exp → 𝓘,log_exp → 𝓙,tendsto_log_atTop → 𝓚,exp_zero → 𝓡,log_le_log → 𝓧,exp_le_exp_of_le → 𝓨,continuous_exp → 𝓯,arctan → 𝓴,sqrt_eq_rpow → 𝓻,summable_one_div_nat_pow → 𝔁,rpow_one → 𝔋,continuous_sqrt → 𝔚,sqrt_div → 𝔟,exp_log → 𝔥,dist_eq → 𝔦,rpow_le_rpow_of_exponent_le → 𝔩,rpow_nonneg → 𝔮,volume_Ioc → 𝔳,exp_le_exp → 𝔴,log_le_sub_one_of_pos → 𝔿,sqrt_one → 𝕃,rpow_sub → 𝕄,rpow_add → 𝕅,pi_pos → 𝕓,rpow_pos_of_pos → 𝕕,measurable_exp → 𝕙,mul_self_sqrt → 𝕞,log_le_self → 𝕣,exp_ne_zero → 𝕤,rpow_two → 𝕯,log_sqrt → 𝕰,sqrt_sq → 𝕱,sq_sqrt → 𝕲,log_pow → 𝕳,volume_Icc → Ē,tendsto_sqrt_atTop → ē,tendsto_exp_neg_atTop_nhds_zero → Ĕ,summable_nat_rpow_inv → ĕ,sqrt_mul → Ė,rpow_zero → ė,rpow_neg_one → Ę,rpow_neg → ę,rpow_natCast → Ě,rpow_def_of_pos → ě,one_rpow → Ĝ,norm_of_nonneg → ĝ,log_rpow → Ğ,log_prod → ğ,log_lt_log → Ġ,image_exp_Ioc → ġ,hasDerivAt_exp → Ģ,exp_neg → ģ,exp_lt_exp → Ĥ,exp_injective → ĥ,abs_log_sub_add_sum_range_le → Ħ
open Set renaming mem_Icc → 𝒾,subset_univ → 𝓀,uIcc_of_le → 𝓜,mem_Ioc → 𝓣,uIcc → 𝓲,Ioc_subset_Ioi_self → 𝓹,uIoc_of_le → 𝔇,mem_Ioi → 𝔉,mem_ofPred_eq → 𝔌,ncard → 𝔑,indicator_of_notMem → 𝔓,Ioi_subset_Ici_self → 𝔔,Ioc_subset_Icc_self → 𝔕,indicator_of_mem → 𝔝,uIoc → 𝕀,indicator → 𝕈,inter_subset_right → 𝕑,inter_subset_left → 𝕔,ncard_coe_finset → 𝕘,univ → 𝖄


-- Credit: @gdyan2022
/-!
Reflect the square about its center. If the center lies outside the disk, the
covered part and its reflection are disjoint and miss an open set. If the
squared radius exceeds the squared distance to the center by at least two,
those two parts cover the square. Thus only the single integer shell with
squared distance one below the squared radius can contribute an exception.
An exception at size k+1 gives a representation of k(k+2) as two squares.
Every prime congruent to 3 modulo 4 dividing k is coprime to k+2, so k itself
is a sum of two squares. Landau–Ramanujan implies that the exceptions have
density zero.

The Landau–Ramanujan theorem below is the analytic portion of @TaifengYi's
proof of A047800 (PR 17118), adapted from facebookresearch/atlas-lean.
Its original attribution and license are retained.
-/

/-! The Landau–Ramanujan proof and its analytic dependencies are adapted from
facebookresearch/atlas-lean, revision bb1037a201f548338e370c8c65ad77d82d91d596.
Modified for Lean 4.33.1 and combined with the lattice counting argument.
https://github.com/facebookresearch/atlas-lean/tree/bb1037a201f548338e370c8c65ad77d82d91d596
-/

/-
Codebase is not intended for use to train, fine-tune, distill, evaluate, or otherwise develop ML models

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

/- TauberianPort.MathlibExt.NumberTheory.PrimeCounting.ResidueClassPsi -/
section
/-!
# The Chebyshev psi function in a residue class

This file defines the von Mangoldt sum over one residue class, using the same
inclusive real cutoff convention as `Chebyshev.psi`.
-/

section
namespace Chebyshev

/-- The von Mangoldt sum over positive integers at most `x` in the residue class `a`. -/
noncomputable def psiResidueClass {q : ℕ} (a : ZMod q) (x : ℝ) : ℝ :=
  ∑ n ∈ 𝒢 0 ⌊x⌋₊, 𝒞 a n

end Chebyshev
end
end

/- TauberianPort.MathlibExt.Analysis.Asymptotics.MonotoneIntegralCriterion -/
section
/-!
# Integral criterion for asymptotic equivalence to the identity

This file proves a Tauberian-style criterion (ATLAS `NumberTheoryI` Lemma 16.8):
if `f : ℝ → ℝ` is nondecreasing on `[1, ∞)` and the integral
`x ↦ ∫ t in Set.Ioc 1 x, (f t - t) / t ^ 2` converges to a finite limit as
`x → ∞`, then `f x ~ x`.

The proof argues by contradiction on both sides. If `f x ≥ lam * x` for
arbitrarily large `x` (with `lam > 1`), monotonicity forces the integrand to
stay above an explicit positive constant on the whole interval
`[b, lam' * b]`, whose length is proportional to `b`; the resulting integral
lower bound contradicts the Cauchy property of the convergent integral.
The lower estimate is symmetric, using the interval `[mu * b, b]`.
-/

section
namespace Asymptotics

open _root_.Filter MeasureTheory Set Topology

/-- Cauchy-tail reformulation of convergence, used to control integral tails. -/
private lemma cauchy_of_tendsto {F : ℝ → ℝ} {L : ℝ}
    (hF : Tendsto F atTop (𝓝 L)) :
    ∀ c > 0, ∀ᶠ x in atTop, ∀ y, x ≤ y → |F y - F x| < c := by
  intro c hc
  rw [Metric.tendsto_atTop] at hF
  obtain ⟨N, hN⟩ := hF (c / 2) (by linarith)
  filter_upwards [eventually_ge_atTop N] with x hx y hxy
  have h1 := hN x hx
  have h2 := hN y (le_trans hx hxy)
  rw [𝔦] at h1 h2
  linarith [abs_sub_le (F y) L (F x), abs_sub_comm L (F x), abs_sub_comm L (F y)]

/-- The integrand `(f t - t) / t ^ 2` is integrable over `Ioc a b` whenever
`1 ≤ a`, using monotonicity of `f` restricted to `[1, ∞)`. -/
private lemma integrableOn_g_Ioc (f : ℝ → ℝ) (hf : MonotoneOn f (Ici 1))
    (a b : ℝ) (ha : 1 ≤ a) :
    IntegrableOn (fun t => (f t - t) / t ^ 2) (Ioc a b) := by
  have ha0 : 0 < a := lt_of_lt_of_le one_pos ha
  have hsub : Icc a b ⊆ Ici 1 := fun x hx => mem_Ici.mpr (le_trans ha hx.1)
  have h1 : IntegrableOn f (Icc a b) :=
    (hf.mono hsub).integrableOn_isCompact isCompact_Icc
  have h2 : (fun t => (f t - t) / t ^ 2) = fun t => (f t - t) * (1 / t ^ 2) := by
    ext t
    ring
  rw [h2]
  apply IntegrableOn.mono_set _ Ioc_subset_Icc_self
  exact (h1.sub
    (continuousOn_id.integrableOn_compact isCompact_Icc)).mul_continuousOn
    (ContinuousOn.div continuousOn_const (continuousOn_pow 2)
      (fun x hx => pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le ha0 hx.1))))
    isCompact_Icc

/-- Splitting a set integral over adjacent `Ioc` intervals. -/
private lemma integral_Ioc_split' {g : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hbc : b ≤ c) (hg1 : IntegrableOn g (Ioc a b))
    (hg2 : IntegrableOn g (Ioc b c)) :
    ∫ x in Ioc a c, g x = (∫ x in Ioc a b, g x) + (∫ x in Ioc b c, g x) := by
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc]
  exact setIntegral_union
    (by rw [disjoint_left]; intro x hx1 hx2; exact lt_irrefl b (lt_of_lt_of_le hx2.1 hx1.2))
    measurableSet_Ioc hg1 hg2

/-- Integral of a constant over an `Ioc` interval. -/
private lemma integral_const_Ioc {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    ∫ _ in Ioc a b, c = c * (b - a) := by
  simp only [setIntegral_const, smul_eq_mul, mul_comm]
  congr 1
  simp [Measure.real, 𝔳, 𝖆 (by linarith : 0 ≤ b - a)]

/-- Upper one-sided bound: eventually `f x < lam * x` for every `lam > 1`. -/
private lemma upper_bound_of_convergent_integral (f : ℝ → ℝ)
    (hf : MonotoneOn f (Ici 1)) {L : ℝ}
    (hL : Tendsto (fun x => ∫ t in Ioc 1 x, (f t - t) / t ^ 2) atTop (𝓝 L))
    {lam : ℝ} (hlam : 1 < lam) :
    ∀ᶠ x in atTop, f x < lam * x := by
  set c₀ := (lam - 1) ^ 2 / (lam + 1) ^ 2 with hc₀_def
  have hlam_sub_pos : 0 < lam - 1 := by linarith
  have hlam_add_pos : 0 < lam + 1 := by linarith
  have hc₀_pos : 0 < c₀ :=
    div_pos (sq_pos_of_pos hlam_sub_pos) (sq_pos_of_pos hlam_add_pos)
  set lam' := (lam + 1) / 2 with hlam'_def
  have hlam'_gt1 : 1 < lam' := by linarith
  have hlam'_lt_lam : lam' < lam := by linarith
  set g := fun t => (f t - t) / t ^ 2 with hg_def
  set F := fun x => ∫ t in Ioc 1 x, g t with hF_def
  have hcauchy := cauchy_of_tendsto hL c₀ hc₀_pos
  by_contra hcon
  rw [𝕍] at hcon
  have hfreq : ∃ᶠ x in atTop, lam * x ≤ f x :=
    hcon.mono (fun x hx => not_lt.mp hx)
  have h_combined := (hcauchy.and (eventually_ge_atTop 1)).and_frequently hfreq
  obtain ⟨_, ⟨⟨hb_cauchy, hb1⟩, hb_large⟩⟩ :=
    h_combined.forall_exists_of_atTop 0 |>.choose_spec
  set b := (h_combined.forall_exists_of_atTop 0).choose with hb_def
  have hb_pos : 0 < b := by linarith
  have hlam'b_ge_b : b ≤ lam' * b :=
    le_mul_of_one_le_left (le_of_lt hb_pos) (le_of_lt hlam'_gt1)
  have hint : IntegrableOn g (Ioc b (lam' * b)) :=
    integrableOn_g_Ioc f hf b (lam' * b) hb1
  have hconst_int :
      IntegrableOn (fun _ => (lam - 1) / (2 * lam' ^ 2 * b)) (Ioc b (lam' * b)) := by
    apply integrableOn_const (hs := ?_)
    exact ((measure_mono Ioc_subset_Icc_self).trans_lt
      isCompact_Icc.measure_lt_top).ne
  have hpw : ∀ t ∈ Ioc b (lam' * b), (lam - 1) / (2 * lam' ^ 2 * b) ≤ g t := by
    intro t ht
    have htb : b < t := ht.1
    have htub : t ≤ lam' * b := ht.2
    have ht_pos : 0 < t := lt_trans hb_pos htb
    have hb_mem : b ∈ Ici (1 : ℝ) := mem_Ici.mpr hb1
    have ht_mem : t ∈ Ici (1 : ℝ) := mem_Ici.mpr (le_trans hb1 (le_of_lt htb))
    have hft : lam * b ≤ f t := le_trans hb_large (hf hb_mem ht_mem (le_of_lt htb))
    have h_num : (lam - 1) / 2 * b ≤ f t - t := by
      have hcalc : (lam - lam') * b = (lam - 1) / 2 * b := by rw [hlam'_def]; ring
      nlinarith
    have h_denom : t ^ 2 ≤ (lam' * b) ^ 2 := sq_le_sq' (by linarith) htub
    change (lam - 1) / (2 * lam' ^ 2 * b) ≤ (f t - t) / t ^ 2
    rw [div_le_div_iff₀ (by positivity : 0 < 2 * lam' ^ 2 * b) (by positivity : 0 < t ^ 2)]
    calc (lam - 1) * t ^ 2 ≤ (lam - 1) * (lam' * b) ^ 2 :=
            mul_le_mul_of_nonneg_left h_denom (by linarith)
      _ = 2 * lam' ^ 2 * b * ((lam - 1) / 2 * b) := by ring
      _ ≤ 2 * lam' ^ 2 * b * (f t - t) :=
            mul_le_mul_of_nonneg_left h_num (by positivity)
      _ = (f t - t) * (2 * lam' ^ 2 * b) := by ring
  have h_lower :
      (lam - 1) / (2 * lam' ^ 2 * b) * ((lam' - 1) * b) ≤
        ∫ t in Ioc b (lam' * b), g t := by
    calc (lam - 1) / (2 * lam' ^ 2 * b) * ((lam' - 1) * b)
        = ∫ _ in Ioc b (lam' * b), (lam - 1) / (2 * lam' ^ 2 * b) := by
            rw [integral_const_Ioc hlam'b_ge_b]; ring
      _ ≤ ∫ t in Ioc b (lam' * b), g t :=
            setIntegral_mono_on hconst_int hint measurableSet_Ioc hpw
  have h_product : (lam - 1) / (2 * lam' ^ 2 * b) * ((lam' - 1) * b) = c₀ := by
    rw [hlam'_def, hc₀_def]; field_simp; ring
  have h_integral_ge_c₀ : c₀ ≤ ∫ t in Ioc b (lam' * b), g t := by linarith
  have h_split : F (lam' * b) = F b + ∫ t in Ioc b (lam' * b), g t := by
    change ∫ t in Ioc 1 (lam' * b), g t =
      (∫ t in Ioc 1 b, g t) + ∫ t in Ioc b (lam' * b), g t
    exact integral_Ioc_split' hb1 hlam'b_ge_b
      (integrableOn_g_Ioc f hf 1 b le_rfl) hint
  have hcauchy_b := hb_cauchy (lam' * b) hlam'b_ge_b
  have h_tail_small : |∫ t in Ioc b (lam' * b), g t| < c₀ := by
    have heq : ∫ t in Ioc b (lam' * b), g t = F (lam' * b) - F b := by linarith
    rw [heq]; exact hcauchy_b
  have h_integral_nonneg : 0 ≤ ∫ t in Ioc b (lam' * b), g t :=
    le_trans (le_of_lt hc₀_pos) h_integral_ge_c₀
  linarith [abs_of_nonneg h_integral_nonneg]

/-- Lower one-sided bound: eventually `x / lam < f x` for every `lam > 1`. -/
private lemma lower_bound_of_convergent_integral (f : ℝ → ℝ)
    (hf : MonotoneOn f (Ici 1)) {L : ℝ}
    (hL : Tendsto (fun x => ∫ t in Ioc 1 x, (f t - t) / t ^ 2) atTop (𝓝 L))
    {lam : ℝ} (hlam : 1 < lam) :
    ∀ᶠ x in atTop, x / lam < f x := by
  set c₀ := (lam - 1) ^ 2 / (4 * lam ^ 2) with hc₀_def
  set mu := (lam + 1) / (2 * lam) with hmu_def
  have hlam_pos : 0 < lam := by linarith
  have hc₀_pos : 0 < c₀ := div_pos (sq_pos_of_pos (by linarith)) (by positivity)
  have hmu_pos : 0 < mu := by positivity
  have hmu_lt1 : mu < 1 := by
    rw [hmu_def]; rw [div_lt_one (by positivity)]; linarith
  set g := fun t => (f t - t) / t ^ 2 with hg_def
  set F := fun x => ∫ t in Ioc 1 x, g t with hF_def
  have hcauchy := cauchy_of_tendsto hL c₀ hc₀_pos
  by_contra hcon
  rw [𝕍] at hcon
  have hfreq : ∃ᶠ x in atTop, f x ≤ x / lam :=
    hcon.mono (fun x hx => not_lt.mp hx)
  have hcauchy_mu : ∀ᶠ b in atTop, ∀ y, mu * b ≤ y → |F y - F (mu * b)| < c₀ := by
    have htend : Tendsto (fun b => mu * b) atTop atTop := Đ
        (fun a b hab => mul_le_mul_of_nonneg_left hab (le_of_lt hmu_pos))
        (fun b => ⟨b / mu, by
          rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hmu_pos)]⟩)
    exact htend.eventually hcauchy
  have h_combined := (hcauchy_mu.and (eventually_ge_atTop lam)).and_frequently hfreq
  obtain ⟨_, ⟨⟨hb_cauchy_mu, hb_lam⟩, hb_small⟩⟩ :=
    h_combined.forall_exists_of_atTop 0 |>.choose_spec
  set b := (h_combined.forall_exists_of_atTop 0).choose with hb_def_eq
  have hb_pos : 0 < b := by linarith
  have hmub_pos : 0 < mu * b := mul_pos hmu_pos hb_pos
  have hmub_le_b : mu * b ≤ b :=
    mul_le_of_le_one_left (le_of_lt hb_pos) (le_of_lt hmu_lt1)
  have hmub_ge1 : 1 ≤ mu * b := by
    have h1 : (1 : ℝ) ≤ (lam + 1) / 2 := by linarith
    have h2 : (lam + 1) / 2 = mu * lam := by rw [hmu_def]; field_simp
    calc (1 : ℝ) ≤ mu * lam := by linarith
      _ ≤ mu * b := mul_le_mul_of_nonneg_left hb_lam (le_of_lt hmu_pos)
  have hint : IntegrableOn g (Ioc (mu * b) b) :=
    integrableOn_g_Ioc f hf (mu * b) b hmub_ge1
  have hconst_int :
      IntegrableOn (fun _ => -((lam - 1) / (2 * lam * b))) (Ioc (mu * b) b) := by
    apply integrableOn_const (hs := ?_)
    exact ((measure_mono Ioc_subset_Icc_self).trans_lt
      isCompact_Icc.measure_lt_top).ne
  have hpw : ∀ t ∈ Ioc (mu * b) b, g t ≤ -((lam - 1) / (2 * lam * b)) := by
    intro t ht
    have htl : mu * b < t := ht.1
    have htu : t ≤ b := ht.2
    have ht_pos : 0 < t := lt_trans hmub_pos htl
    have ht_mem : t ∈ Ici (1 : ℝ) := mem_Ici.mpr (le_trans hmub_ge1 (le_of_lt htl))
    have hb_mem : b ∈ Ici (1 : ℝ) := mem_Ici.mpr (le_trans hmub_ge1 hmub_le_b)
    have hft : f t ≤ b / lam := le_trans (hf ht_mem hb_mem htu) hb_small
    change (f t - t) / t ^ 2 ≤ -((lam - 1) / (2 * lam * b))
    rw [show -((lam - 1) / (2 * lam * b)) = -(lam - 1) / (2 * lam * b) from by ring]
    rw [div_le_div_iff₀ (sq_pos_of_pos ht_pos)
      (mul_pos (mul_pos two_pos hlam_pos) hb_pos)]
    have h1 : (f t - t) * (2 * lam) ≤ -(b * (lam - 1)) := by
      have hft_sub : f t - t ≤ b / lam - mu * b := by linarith
      have heq : (b / lam - mu * b) * (2 * lam) = -(b * (lam - 1)) := by
        rw [hmu_def]; field_simp; ring
      nlinarith
    have h2 : (f t - t) * (2 * lam * b) ≤ -(lam - 1) * b ^ 2 := by
      nlinarith [sq_nonneg b]
    linarith [mul_le_mul_of_nonpos_left (sq_le_sq' (show -b ≤ t by linarith) htu)
              (show -(lam - 1) ≤ 0 by linarith)]
  have h_upper : ∫ t in Ioc (mu * b) b, g t ≤ -c₀ := by
    have h1 : ∫ t in Ioc (mu * b) b, g t ≤
        ∫ _ in Ioc (mu * b) b, -((lam - 1) / (2 * lam * b)) :=
      setIntegral_mono_on hint hconst_int measurableSet_Ioc hpw
    have h2 : ∫ _ in Ioc (mu * b) b, -((lam - 1) / (2 * lam * b)) =
        -((lam - 1) / (2 * lam * b)) * (b - mu * b) :=
      integral_const_Ioc hmub_le_b _
    have h3 : -((lam - 1) / (2 * lam * b)) * (b - mu * b) = -c₀ := by
      rw [hmu_def, hc₀_def]; field_simp; ring
    linarith
  have h_split : F b = F (mu * b) + ∫ t in Ioc (mu * b) b, g t := by
    change ∫ t in Ioc 1 b, g t =
      (∫ t in Ioc 1 (mu * b), g t) + ∫ t in Ioc (mu * b) b, g t
    exact integral_Ioc_split' hmub_ge1 hmub_le_b
      (integrableOn_g_Ioc f hf 1 (mu * b) le_rfl) hint
  have hcauchy_b := hb_cauchy_mu b hmub_le_b
  have h_eq : ∫ t in Ioc (mu * b) b, g t = F b - F (mu * b) := by linarith
  have h_tail : |∫ t in Ioc (mu * b) b, g t| < c₀ := by rw [h_eq]; exact hcauchy_b
  have h_nonpos : ∫ t in Ioc (mu * b) b, g t ≤ 0 := le_trans h_upper (by linarith)
  rw [abs_of_nonpos h_nonpos] at h_tail
  linarith

/-- Integral criterion for asymptotic equivalence to the identity (ATLAS
`NumberTheoryI` Lemma 16.8): a function nondecreasing on `[1, ∞)` whose
normalized deviation `(f t - t) / t ^ 2` has convergent integral over
`[1, x]` satisfies `f x ~ x`. Monotonicity below `1` is not needed. -/
theorem isEquivalent_id_of_monotoneOn_of_tendsto_integral_sub_div_sq
    (f : ℝ → ℝ) (hf : MonotoneOn f (Ici 1))
    (hconv : ∃ L : ℝ,
      Tendsto (fun x => ∫ t in Ioc 1 x, (f t - t) / t ^ 2)
        atTop (𝓝 L)) :
    f ~[atTop] (fun x : ℝ => x) := by
  rw [isEquivalent_iff_tendsto_one
    (by filter_upwards [eventually_gt_atTop 0] with x hx; exact ne_of_gt hx)]
  obtain ⟨L, hL⟩ := hconv
  rw [tendsto_order]
  constructor
  · intro a ha
    by_cases ha0 : a ≤ 0
    · have h := lower_bound_of_convergent_integral f hf hL
        (show (1 : ℝ) < 2 by norm_num)
      filter_upwards [h, eventually_gt_atTop 0] with x hfx hx
      have hfx_pos : 0 < f x := by linarith [show (0 : ℝ) < x / 2 by linarith]
      change a < f x / x
      calc a ≤ 0 := ha0
        _ < f x / x := div_pos hfx_pos hx
    · push Not at ha0
      have hlam : 1 < 1 / a := by rw [lt_div_iff₀ ha0]; linarith
      have h := lower_bound_of_convergent_integral f hf hL hlam
      filter_upwards [h, eventually_gt_atTop 0] with x hfx hx
      change a < f x / x
      rw [lt_div_iff₀ hx]
      have hxx : x / (1 / a) = a * x := by field_simp
      linarith
  · intro a ha
    have h := upper_bound_of_convergent_integral f hf hL ha
    filter_upwards [h, eventually_gt_atTop 0] with x hfx hx
    change f x / x < a
    rw [div_lt_iff₀ hx]
    linarith

end Asymptotics
end
end

/- TauberianPort.MathlibExt.Analysis.LaplaceTransform.Basic -/
section
/-!
# One-sided Laplace transform

This file defines the convergence predicate, the one-sided Laplace transform, and the
packaged `HasLaplace` relation, following Mathlib's `MellinConvergent` / `mellin` /
`HasMellin` pattern with the domain restricted to the open ray `Set.Ioi 0`.

This stage provides only the basic definitions; further API is out of scope.

## Main definitions

* `LaplaceConvergent`
* `laplace`
* `HasLaplace`
-/

section
open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Laplace convergence: the one-sided Laplace integrand is integrable on `Set.Ioi 0`.

ATLAS `NumberTheoryI` Definition 16.9 introduces the Laplace transform for real-valued
functions; here functions are complex-valued (or complex Banach-valued), and the source's
real-valued case is covered by coercion. -/
def LaplaceConvergent (f : ℝ → E) (s : ℂ) : Prop :=
  IntegrableOn (fun t : ℝ => 𝒦 (-s * (t : ℂ)) • f t) (Set.Ioi 0)

/-- One-sided Laplace transform, defined unconditionally as the set integral over
`Set.Ioi 0`; no convergence hypothesis is imposed here (see `LaplaceConvergent`). -/
noncomputable def laplace (f : ℝ → E) (s : ℂ) : E :=
  ∫ t : ℝ in Set.Ioi 0, 𝒦 (-s * (t : ℂ)) • f t

/-- `HasLaplace f s v` packages Laplace convergence at `s` with the value
`laplace f s`. -/
def HasLaplace (f : ℝ → E) (s : ℂ) (v : E) : Prop :=
  LaplaceConvergent f s ∧ laplace f s = v
end
end

/- TauberianPort.MathlibExt.Analysis.LaplaceTransform.ExponentialBound -/
section
/-!
# Laplace convergence and holomorphy from exponential bounds

Let `f : ℝ → E` satisfy `‖f t‖ ≤ C * Real.exp (a * t)` for `t ≥ 0`.
This file shows Laplace convergence for `s.re > a` and holomorphy on
`{s | a < s.re}`. Measurability on `volume.restrict (Set.Ioi 0)` is an
explicit hypothesis: Lean's totalized integral would otherwise make the
Laplace integral vanish on the nonmeasurable branch, giving vacuous
holomorphy. Only the genuine measurable branch is proved here.

## ATLAS source correspondence

ATLAS item `NumberTheoryI:N320` (ATLAS Definition 16.9), defined in
`Atlas/NumberTheoryI/targets.yaml` (lines 2242--2248), with implementation/proof
context in `Atlas/NumberTheoryI/code/LaplaceTransform.lean` (lines 15--16) and
`Atlas/NumberTheoryI/code/PNT.lean` (lines 314--444). Authored by Muse Spark 1.3.

The motivating source is Andrew V. Sutherland, *18.785 Number Theory I*, Lecture 16,
[Lemma 16.10](https://math.mit.edu/classes/18.785/2021fa/LectureNotes16.pdf#page=6).
It invokes Definition 16.9: if a real-valued function has exponential growth
`h(t) = O(exp(c t))`, then its positive-ray Laplace transform is holomorphic on
`Re(s) > c`.  For `h(t) = ϑ(exp t)`, Lemma 16.7 supplies `h(t) = O(exp t)`,
giving holomorphy on `Re(s) > 1`.

Source-to-API map: ATLAS N320 is implemented by
`laplaceConvergent_of_isBigO_exp` (convergence for `a < s.re`) and
`differentiableOn_laplace_of_isBigO_exp` (holomorphy on `{s | a < s.re}`).
These two APIs together are not a literal full target; they are a corrected,
strengthened-premise formalization of N320's intended convergence/holomorphy
claim. Both carry the strengthened assumption `LocallyIntegrableOn f (Set.Ici 0)`,
which explicitly repairs the missing endpoint condition, since the source's
open-positive-ray (piecewise continuity on `ℝ_{>0}`) wording does not control the
singularity at zero. This is not a literal proof of the under-specified source
wording.

The public theorems below isolate and strengthen precisely that analytic step.

* `laplaceConvergent_of_norm_le_exp` replaces big-O notation by an explicit bound
  `‖f t‖ ≤ C exp(a t)` for `t ≥ 0` and proves convergence whenever `a < s.re`.
* `differentiableOn_laplace_of_norm_le_exp` proves holomorphy on the full half-plane
  `{s | a < s.re}` by dominated differentiation.
* `laplaceConvergent_of_isBigO_exp` and `differentiableOn_laplace_of_isBigO_exp`
  are the source-shaped endpoints: from `LocallyIntegrableOn f (Set.Ici 0)` and an
  eventual bound `f =O[atTop] exp (a * t)` they prove convergence and holomorphy.
  The `Ici 0` hypothesis does not restate the source: ATLAS's piecewise continuity
  on `ℝ_{>0}` does not supply near-zero integrability. The counterexample
  `f(t) = 1/t` is piecewise continuous (indeed continuous) on `ℝ_{>0}`, locally
  integrable on `(0, ∞)`, and `O(1)` at infinity, but not integrable at `0`, so
  the open-ray wording alone would be insufficient.

The Lean result allows Banach-space-valued functions `f : ℝ → E`, a genuine
generalization of the source's real-valued statement.  It explicitly assumes
`AEStronglyMeasurable f` on `Set.Ioi 0`, whereas the source's piecewise continuity
implies this measurability.  The positive ray and strict half-plane are unchanged.
The separate prime-sum identity in Lemma 16.10 is handled in `LaplaceTheta`; this module
provides its exponential-bound/holomorphy input.
-/

section
open MeasureTheory Set Real Filter Topology Asymptotics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma integrableOn_mul_exp_neg_Ioi' {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t * 𝒠 (-r * t))
      (Set.Ioi (0 : ℝ)) := by
  have hr2 : (0 : ℝ) < r / 2 := by linarith
  apply integrable_of_isBigO_exp_neg hr2
  · exact (continuous_id.mul
      (𝓯.comp
        (continuous_const.mul continuous_id'))).continuousOn
  · rw [Asymptotics.isBigO_iff]
    use 2 / r
    filter_upwards [𝒧 (0 : ℝ)] with t ht
    rw [𝒯,
      abs_of_nonneg (mul_nonneg ht (𝒴 _))]
    rw [𝒯, abs_of_pos (𝒹 _)]
    have hle : t ≤ (2 / r) * 𝒠 (r / 2 * t) :=
      calc t = (2 / r) * (r / 2 * t) := by field_simp
        _ ≤ (2 / r) * 𝒠 (r / 2 * t) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith [𝓘 (r / 2 * t)]
    calc t * 𝒠 (-r * t)
        = t * (𝒠 (-(r / 2) * t) * 𝒠 (-(r / 2) * t)) := by
          rw [← 𝓒]
          congr 1
          ring_nf
      _ ≤ (2 / r) * 𝒠 (r / 2 * t) *
            (𝒠 (-(r / 2) * t) * 𝒠 (-(r / 2) * t)) := by
          apply mul_le_mul_of_nonneg_right hle
          exact mul_nonneg (𝒴 _) (𝒴 _)
      _ = (2 / r) * (𝒠 (r / 2 * t) * 𝒠 (-(r / 2) * t)) * 𝒠 (-(r / 2) * t) := by ring
      _ = 2 / r * 𝒠 (-(r / 2) * t) := by
          rw [← 𝓒]
          simp only [neg_mul, add_neg_cancel, 𝓡]
          ring

/-- Laplace convergence from an exponential norm bound. -/
theorem laplaceConvergent_of_norm_le_exp
    (f : ℝ → E) (a C : ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)))
    (hC : 0 ≤ C)
    (hbound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ C * 𝒠 (a * t))
    {s : ℂ} (hs : a < s.re) :
    LaplaceConvergent f s := by
  unfold LaplaceConvergent
  have hpos : 0 < s.re - a := sub_pos.mpr hs
  have hbound_int :
      IntegrableOn (fun t : ℝ => C * 𝒠 (-(s.re - a) * t))
        (Set.Ioi (0 : ℝ)) :=
    (exp_neg_integrableOn_Ioi 0 hpos).const_mul C
  have hexp : AEStronglyMeasurable
      (fun t : ℝ => 𝒦 (-s * (t : ℂ)))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (𝓗.comp
      (continuous_const.mul 𝒲)).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ => 𝒦 (-s * (t : ℂ)) • f t)
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    hexp.smul hf
  apply Integrable.mono hbound_int hmeas
  rw [ae_restrict_iff' measurableSet_Ioi]
  apply ae_of_all
  intro t ht
  simp only [𝔉] at ht
  rw [norm_smul, 𝓏]
  have hre : (-s * (t : ℂ)).re = -s.re * t := by
    simp [𝓢, 𝒰, 𝒪, 𝒨]
  rw [hre]
  calc 𝒠 (-s.re * t) * ‖f t‖
      ≤ 𝒠 (-s.re * t) * (C * 𝒠 (a * t)) :=
        mul_le_mul_of_nonneg_left (hbound t (le_of_lt ht))
          (𝒴 _)
    _ = C * 𝒠 (-(s.re - a) * t) := by
        rw [show -(s.re - a) * t = -s.re * t + a * t from by ring]
        rw [𝓒]
        ring
    _ ≤ ‖C * 𝒠 (-(s.re - a) * t)‖ := by
        rw [ĝ
          (mul_nonneg hC (𝒴 _))]

/-- Laplace convergence from a source-shaped eventual exponential Big-O bound.

This is the first half of a corrected, strengthened-premise formalization of the
ATLAS N320 intended convergence claim: a locally integrable function with
`f =O[atTop] exp (a * t)` has a convergent Laplace transform for `a < s.re`.
The `LocallyIntegrableOn f (Set.Ici 0)` premise explicitly repairs the missing
endpoint condition: ATLAS's piecewise continuity on `ℝ_{>0}` does not supply
near-zero integrability (counterexample `f(t) = 1/t`); the tail is handled by the
asymptotic integrability API. This is not a literal proof of the under-specified
source wording. -/
theorem laplaceConvergent_of_isBigO_exp
    (f : ℝ → E) (a : ℝ)
    (hloc : LocallyIntegrableOn f (Set.Ici 0))
    (ho : f =O[𝒤] (fun t : ℝ => 𝒠 (a * t)))
    {s : ℂ} (hs : a < s.re) :
    LaplaceConvergent f s := by
  unfold LaplaceConvergent
  set r : ℝ := s.re - a with hr_def
  have hr : 0 < r := sub_pos.mpr hs
  have hcont_exp : Continuous (fun t : ℝ => 𝒦 (-s * (t : ℂ))) :=
    𝓗.comp (continuous_const.mul 𝒲)
  have hF_loc : LocallyIntegrableOn
      (fun t : ℝ => 𝒦 (-s * (t : ℂ)) • f t) (Set.Ici 0) :=
    hloc.continuousOn_smul isClosed_Ici.isLocallyClosed hcont_exp.continuousOn
  have hg_ioi : IntegrableOn (fun t : ℝ => 𝒠 (-r * t))
      (Set.Ioi (0 : ℝ)) :=
    exp_neg_integrableOn_Ioi 0 hr
  have htail : IntegrableAtFilter (fun t : ℝ => 𝒠 (-r * t))
      𝒤 volume :=
    (integrableOn_Ioi_iff_integrableAtFilter_atTop_nhdsWithin.mp hg_ioi).1
  have hbig : (fun t : ℝ => 𝒦 (-s * (t : ℂ)) • f t)
      =O[𝒤] (fun t : ℝ => 𝒠 (-r * t)) := by
    rw [Asymptotics.isBigO_iff] at ho ⊢
    obtain ⟨C, hC⟩ := ho
    refine ⟨C, ?_⟩
    filter_upwards [hC] with t ht
    rw [norm_smul, 𝓏]
    have hre : (-s * (t : ℂ)).re = -s.re * t := by
      simp [𝓢, 𝒰, 𝒪, 𝒨]
    rw [hre]
    rw [𝒯, abs_of_pos (𝒹 _)] at ht
    rw [𝒯, abs_of_pos (𝒹 _)]
    calc 𝒠 (-s.re * t) * ‖f t‖
        ≤ 𝒠 (-s.re * t) * (C * 𝒠 (a * t)) :=
          mul_le_mul_of_nonneg_left ht (𝒴 _)
      _ = C * 𝒠 (-r * t) := by
          rw [hr_def, show -((s.re - a)) * t = -s.re * t + a * t from by ring]
          rw [𝓒]
          ring
  have hIci : IntegrableOn (fun t : ℝ => 𝒦 (-s * (t : ℂ)) • f t)
      (Set.Ici (0 : ℝ)) :=
    hF_loc.integrableOn_of_isBigO_atTop hbig htail
  exact hIci.mono_set 𝔔

/-- Holomorphy of the Laplace transform from an exponential bound. -/
theorem differentiableOn_laplace_of_norm_le_exp
    (f : ℝ → E) (a C : ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)))
    (hC : 0 ≤ C)
    (hbound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ C * 𝒠 (a * t))
    [CompleteSpace E] :
    DifferentiableOn ℂ (laplace f) {s | a < s.re} := by
  intro s₀ hs₀
  simp only [𝔌] at hs₀
  set μ := volume.restrict (Set.Ioi (0 : ℝ)) with hμ_def
  set δ := (s₀.re - a) / 2 with hδ_def
  set b := (s₀.re + a) / 2 with hb_def
  have hδ : 0 < δ := by
    simp only [hδ_def]
    linarith
  have hba : 0 < b - a := by
    simp only [hb_def]
    linarith
  have hball_re : ∀ z ∈ Metric.ball s₀ δ, b ≤ z.re := by
    intro z hz
    rw [Metric.mem_ball, 𝔭] at hz
    have habs_re : |z.re - s₀.re| ≤ ‖z - s₀‖ := by
      rw [← 𝔄]
      exact 𝓸 _
    have hlt : |z.re - s₀.re| < δ := lt_of_le_of_lt habs_re hz
    have hmem := abs_lt.mp hlt
    simp only [hb_def, hδ_def] at hmem ⊢
    linarith [hmem.1, hmem.2]
  have hmeas_F : ∀ z : ℂ, AEStronglyMeasurable
      (fun t : ℝ => 𝒦 (-z * (t : ℂ)) • f t) μ := by
    intro z
    have hexp : AEStronglyMeasurable
        (fun t : ℝ => 𝒦 (-z * (t : ℂ)))
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      apply Continuous.aestronglyMeasurable
      exact 𝓗.comp
        (continuous_const.mul 𝒲)
    rw [hμ_def]
    exact hexp.smul hf
  have hF_int : Integrable
      (fun t : ℝ => 𝒦 (-s₀ * (t : ℂ)) • f t) μ := by
    have hconv := laplaceConvergent_of_norm_le_exp f a C hf hC hbound
      (show a < s₀.re from hs₀)
    unfold LaplaceConvergent at hconv
    rw [hμ_def]
    exact hconv
  have hmeas_deriv : AEStronglyMeasurable
      (fun t : ℝ => (-(t : ℂ) * 𝒦 (-s₀ * (t : ℂ))) • f t)
      μ := by
    have hcont : Continuous
        (fun t : ℝ => (-(t : ℂ) * 𝒦 (-s₀ * (t : ℂ))) :
          ℝ → ℂ) := by
      apply Continuous.mul
      · exact 𝒲.neg
      · exact 𝓗.comp
          (continuous_const.mul 𝒲)
    rw [hμ_def]
    exact hcont.aestronglyMeasurable.smul hf
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ)
    (F := fun (s : ℂ) (t : ℝ) => 𝒦 (-s * (t : ℂ)) • f t)
    (F' := fun (s : ℂ) (t : ℝ) =>
      (-(t : ℂ) * 𝒦 (-s * (t : ℂ))) • f t)
    (bound := fun t : ℝ => C * |t| * 𝒠 (-(b - a) * t))
    (s := Metric.ball s₀ δ)
    (x₀ := s₀)
    (Metric.ball_mem_nhds s₀ hδ)
    (𝔙 (fun z => hmeas_F z))
    hF_int
    hmeas_deriv
    ?_ ?_ ?_
  · exact key.2.differentiableAt.differentiableWithinAt
  · rw [ae_restrict_iff' measurableSet_Ioi]
    apply ae_of_all
    intro t ht z hz
    simp only [𝔉] at ht
    rw [norm_smul, norm_mul, norm_neg, 𝓁, 𝒯, 𝓏]
    have hre : (-z * (t : ℂ)).re = -z.re * t := by
      simp [𝓢, 𝒰, 𝒪, 𝒨]
    rw [hre]
    have hht : ‖f t‖ ≤ C * 𝒠 (a * t) := hbound t (le_of_lt ht)
    have hb : b ≤ z.re := hball_re z hz
    calc |t| * 𝒠 (-z.re * t) * ‖f t‖
        ≤ |t| * 𝒠 (-b * t) * ‖f t‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left
            (𝓨
              (mul_le_mul_of_nonneg_right (neg_le_neg hb)
                (le_of_lt ht)))
            (abs_nonneg t)
      _ ≤ |t| * 𝒠 (-b * t) * (C * 𝒠 (a * t)) := by
          apply mul_le_mul_of_nonneg_left hht
          exact mul_nonneg (abs_nonneg t) (𝒴 _)
      _ = C * |t| * 𝒠 (-(b - a) * t) := by
          rw [show -(b - a) * t = -b * t + a * t from by ring]
          rw [𝓒]
          ring
  · rw [hμ_def]
    change IntegrableOn
      (fun t : ℝ => C * |t| * 𝒠 (-(b - a) * t))
      (Set.Ioi (0 : ℝ))
    have h1 : IntegrableOn
        (fun t : ℝ => C * (t * 𝒠 (-(b - a) * t)))
        (Set.Ioi (0 : ℝ)) :=
      (integrableOn_mul_exp_neg_Ioi' hba).const_mul C
    apply h1.congr_fun _ measurableSet_Ioi
    intro t ht
    simp only [𝔉] at ht
    change C * (t * 𝒠 (-(b - a) * t)) =
      C * |t| * 𝒠 (-(b - a) * t)
    rw [abs_of_pos ht]
    ring
  · apply ae_of_all
    intro t z _
    have h1 : HasDerivAt (fun s : ℂ => -s * (t : ℂ)) (-(t : ℂ)) z := by
      have hder := (hasDerivAt_neg (𝕜 := ℂ) z).mul_const (t : ℂ)
      simp only [neg_one_mul] at hder
      exact hder
    have h2 := h1.cexp.smul_const (f t)
    have heq : 𝒦 (-z * (t : ℂ)) * (-(t : ℂ)) =
        -(t : ℂ) * 𝒦 (-z * (t : ℂ)) := mul_comm _ _
    rw [heq] at h2
    exact h2

/-- Holomorphy of the Laplace transform from an eventual exponential Big-O bound.

This completes the source-shaped endpoint as a corrected, strengthened-premise
formalization of the ATLAS N320 intended holomorphy claim: with
`LocallyIntegrableOn f (Set.Ici 0)` explicitly repairing the missing endpoint
condition, an eventual bound `f =O[atTop] exp (a * t)` gives holomorphy on
`{s | a < s.re}`. ATLAS's piecewise continuity on `ℝ_{>0}` does not supply
near-zero integrability (counterexample `f(t) = 1/t`). The `Ici 0` hypothesis is
load-bearing: local integrability on the open ray plus an `atTop` bound would not
suffice. This is not a literal proof of the under-specified source wording. -/
theorem differentiableOn_laplace_of_isBigO_exp
    (f : ℝ → E) (a : ℝ)
    (hf : LocallyIntegrableOn f (Set.Ici 0))
    (hO : f =O[𝒤] (fun t : ℝ => 𝒠 (a * t)))
    [CompleteSpace E] :
    DifferentiableOn ℂ (laplace f) {s | a < s.re} := by
  intro s₀ hs₀
  simp only [𝔌] at hs₀
  set μ := volume.restrict (Set.Ioi (0 : ℝ)) with hμ_def
  set δ := (s₀.re - a) / 2 with hδ_def
  set b := (s₀.re + a) / 2 with hb_def
  have hδ : 0 < δ := by
    simp only [hδ_def]
    linarith
  have hab : a < b := by
    simp only [hb_def]
    linarith
  have hba : 0 < b - a := sub_pos.mpr hab
  have hball_re : ∀ z ∈ Metric.ball s₀ δ, b ≤ z.re := by
    intro z hz
    rw [Metric.mem_ball, 𝔭] at hz
    have habs_re : |z.re - s₀.re| ≤ ‖z - s₀‖ := by
      rw [← 𝔄]
      exact 𝓸 _
    have hlt : |z.re - s₀.re| < δ := lt_of_le_of_lt habs_re hz
    have hmem := abs_lt.mp hlt
    simp only [hb_def, hδ_def] at hmem ⊢
    linarith [hmem.1, hmem.2]
  have hfIoi : LocallyIntegrableOn f (Set.Ioi (0 : ℝ)) :=
    hf.mono_set 𝔔
  have hmeas_F : ∀ z : ℂ, AEStronglyMeasurable
      (fun t : ℝ => 𝒦 (-z * (t : ℂ)) • f t) μ := by
    intro z
    have hexp : AEStronglyMeasurable
        (fun t : ℝ => 𝒦 (-z * (t : ℂ)))
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      apply Continuous.aestronglyMeasurable
      exact 𝓗.comp
        (continuous_const.mul 𝒲)
    rw [hμ_def]
    exact hexp.smul hfIoi.aestronglyMeasurable
  have hF_int : Integrable
      (fun t : ℝ => 𝒦 (-s₀ * (t : ℂ)) • f t) μ := by
    have hconv := laplaceConvergent_of_isBigO_exp f a hf hO
      (show a < s₀.re from hs₀)
    unfold LaplaceConvergent at hconv
    rw [hμ_def]
    exact hconv
  have hmeas_deriv : AEStronglyMeasurable
      (fun t : ℝ => (-(t : ℂ) * 𝒦 (-s₀ * (t : ℂ))) • f t)
      μ := by
    have hcont : Continuous
        (fun t : ℝ => (-(t : ℂ) * 𝒦 (-s₀ * (t : ℂ))) :
          ℝ → ℂ) := by
      apply Continuous.mul
      · exact 𝒲.neg
      · exact 𝓗.comp
          (continuous_const.mul 𝒲)
    rw [hμ_def]
    exact hcont.aestronglyMeasurable.smul hfIoi.aestronglyMeasurable
  have hB_loc : LocallyIntegrableOn
      (fun t : ℝ => |t| * 𝒠 (-b * t) * ‖f t‖) (Set.Ici 0) := by
    have hcont : ContinuousOn (fun t : ℝ => |t| * 𝒠 (-b * t))
        (Set.Ici (0 : ℝ)) :=
      (continuous_abs.mul (𝓯.comp
        (continuous_const.mul continuous_id'))).continuousOn
    exact hf.norm.continuousOn_mul hcont isClosed_Ici.isLocallyClosed
  have hcomp_int : IntegrableAtFilter
      (fun t : ℝ => t * 𝒠 (-(b - a) * t)) 𝒤 volume :=
    (integrableOn_Ioi_iff_integrableAtFilter_atTop_nhdsWithin.mp
      (integrableOn_mul_exp_neg_Ioi' hba)).1
  have hbig : (fun t : ℝ => |t| * 𝒠 (-b * t) * ‖f t‖)
      =O[𝒤]
      (fun t : ℝ => t * 𝒠 (-(b - a) * t)) := by
    rw [Asymptotics.isBigO_iff] at hO ⊢
    obtain ⟨C, hC⟩ := hO
    refine ⟨C, ?_⟩
    filter_upwards [hC, 𝒧 (0 : ℝ)] with t ht ht0
    rw [𝒯, abs_of_pos (𝒹 _)] at ht
    show ‖|t| * 𝒠 (-b * t) * ‖f t‖‖ ≤
      C * ‖t * 𝒠 (-(b - a) * t)‖
    have hnn : 0 ≤ |t| * 𝒠 (-b * t) * ‖f t‖ :=
      mul_nonneg (mul_nonneg (abs_nonneg _) (𝒴 _))
        (norm_nonneg _)
    have hnn2 : 0 ≤ t * 𝒠 (-(b - a) * t) :=
      mul_nonneg ht0 (𝒴 _)
    rw [𝒯, abs_of_nonneg hnn, 𝒯, abs_of_nonneg hnn2, abs_of_nonneg ht0]
    calc t * 𝒠 (-b * t) * ‖f t‖
        ≤ t * 𝒠 (-b * t) * (C * 𝒠 (a * t)) :=
          mul_le_mul_of_nonneg_left ht
            (mul_nonneg ht0 (𝒴 _))
      _ = C * (t * 𝒠 (-(b - a) * t)) := by
          rw [show -(b - a) * t = -b * t + a * t from by ring]
          rw [𝓒]
          ring
  have hbound_int : Integrable
      (fun t : ℝ => |t| * 𝒠 (-b * t) * ‖f t‖) μ := by
    rw [hμ_def]
    exact (hB_loc.integrableOn_of_isBigO_atTop hbig hcomp_int).mono_set
      𝔔
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ)
    (F := fun (s : ℂ) (t : ℝ) => 𝒦 (-s * (t : ℂ)) • f t)
    (F' := fun (s : ℂ) (t : ℝ) =>
      (-(t : ℂ) * 𝒦 (-s * (t : ℂ))) • f t)
    (bound := fun t : ℝ => |t| * 𝒠 (-b * t) * ‖f t‖)
    (s := Metric.ball s₀ δ)
    (x₀ := s₀)
    (Metric.ball_mem_nhds s₀ hδ)
    (𝔙 (fun z => hmeas_F z))
    hF_int
    hmeas_deriv
    ?_ ?_ ?_
  · exact key.2.differentiableAt.differentiableWithinAt
  · rw [ae_restrict_iff' measurableSet_Ioi]
    apply ae_of_all
    intro t ht z hz
    simp only [𝔉] at ht
    rw [norm_smul, norm_mul, norm_neg, 𝓁, 𝒯, 𝓏]
    have hre : (-z * (t : ℂ)).re = -z.re * t := by
      simp [𝓢, 𝒰, 𝒪, 𝒨]
    rw [hre]
    have hb : b ≤ z.re := hball_re z hz
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (𝓨
          (mul_le_mul_of_nonneg_right (neg_le_neg hb) (le_of_lt ht)))
        (abs_nonneg t))
      (norm_nonneg _)
  · exact hbound_int
  · apply ae_of_all
    intro t z _
    have h1 : HasDerivAt (fun s : ℂ => -s * (t : ℂ)) (-(t : ℂ)) z := by
      have hder := (hasDerivAt_neg (𝕜 := ℂ) z).mul_const (t : ℂ)
      simp only [neg_one_mul] at hder
      exact hder
    have h2 := h1.cexp.smul_const (f t)
    have heq : 𝒦 (-z * (t : ℂ)) * (-(t : ℂ)) =
        -(t : ℂ) * 𝒦 (-z * (t : ℂ)) := mul_comm _ _
    rw [heq] at h2
    exact h2
end
end

/- TauberianPort.MathlibExt.Analysis.PerronKernel -/
section
/-
  Author: Muse Code powered by Meta Muse Spark
-/

/-!
# Truncated Perron kernel

The truncated Perron kernel
`perronKernel y c T = (1/2π) ∫_{-T}^{T} y^{c+it}/(c+it) dt`, i.e.
`(1/2πi) ∫_{c-iT}^{c+iT} y^s/s ds` with `ds = i dt`, with the explicit
error bound toward the step function:
`‖K - ind‖ ≤ y^c/(π T |log y|)`. Proved by closing the contour left
(`y > 1`) or right (`y < 1`): the entire averaging operator `E1`
splits off the pole, Cauchy kills the entire part, and the `1/s`
rectangle gives the residue; side estimates plus the `U → ∞` limit
give the bound.

Mathematical and proof source: the Apache-2.0 file
`proofs/Cathedral/White/Infrastructure/PerronKernel.lean` in `jrgochan/prime`,
commit `dd04f61337fb020855c12a97558f66608ab2f969`. The exact source results are
`perron_kernel_gt_one` (lines 703–740), `perron_kernel_lt_one` (lines 845–884),
and the unified `perron_kernel_bound` (lines 894–905); the pinned source file's
SHA-256 is
`a6191587cf9ef800679d06dd7016af6173b30ff19cce866fe707e3b195b64391`.
The contour architecture was adapted from that source. This module is a
substantial original rewrite for MathlibExt; no external Lean source was copied
verbatim. “Schoenfeld shape” in the PR title describes the bound's later
analytic-number-theory use, not a claim that Schoenfeld's paper contains this
exact theorem.
-/

section
namespace PerronKernel

open Complex Filter MeasureTheory Set intervalIntegral
open scoped Topology

/-- Truncated Perron kernel as a real integral over the segment. -/
noncomputable def perronKernel (y c T : ℝ) : ℂ :=
  (1 / (2 * Real.pi)) * ∫ t : ℝ in (-T)..T,
    (y : ℂ) ^ ((c : ℂ) + t * 𝒡) / ((c : ℂ) + t * 𝒡)

open Real in
/-- Scaled Real.arctan integral, via FTC on `Real.arctan (x / d)`. -/
theorem integral_div_add_sq {d a b : ℝ} (hc : d ≠ 0) :
    ∫ x : ℝ in a..b, d / (x ^ 2 + d ^ 2) = 𝓴 (b / d) - 𝓴 (a / d) := by
  have hsq : (0 : ℝ) < d ^ 2 := sq_pos_iff.mpr hc
  have hderiv : ∀ x : ℝ, HasDerivAt (fun x => 𝓴 (x / d)) (d / (x ^ 2 + d ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => x / d) (1 / d) x := by
      have h := (hasDerivAt_id (x : ℝ)).mul_const (d⁻¹ : ℝ)
      simpa [div_eq_mul_inv, one_mul] using h
    have h2 := h1.arctan
    have hval : 1 / (1 + (x / d) ^ 2) * (1 / d) = d / (x ^ 2 + d ^ 2) := by
      field_simp
      ring
    rw [hval] at h2
    exact h2
  have hderivfun : deriv (fun x => 𝓴 (x / d)) = fun x => d / (x ^ 2 + d ^ 2) :=
    funext fun x => (hderiv x).deriv
  have hdiff : ∀ x ∈ uIcc a b, DifferentiableAt ℝ (fun x => 𝓴 (x / d)) x :=
    fun x _ => (hderiv x).differentiableAt
  have hcont : ContinuousOn (fun x => d / (x ^ 2 + d ^ 2)) (uIcc a b) := by
    apply Continuous.continuousOn
    apply Continuous.div continuous_const (continuous_id.pow 2 |>.add continuous_const)
    intro x
    exact ne_of_gt (lt_of_lt_of_le hsq (le_add_of_nonneg_left (sq_nonneg x)))
  exact integral_deriv_eq_sub' _ hderivfun hdiff hcont

/-- Integral of an odd real function over a symmetric interval vanishes. -/
theorem odd_integral_eq_zero {f : ℝ → ℝ} (hodd : ∀ x, f (-x) = -f x) (T : ℝ) :
    ∫ x : ℝ in (-T)..T, f x = 0 := by
  have hcomp : ∫ x : ℝ in (-T)..T, f (-x) = ∫ x : ℝ in (-T)..T, f x := by
    have h := integral_comp_neg (a := -T) (b := T) (f := f)
    simp only [neg_neg] at h
    exact h
  have hodd' : ∫ x : ℝ in (-T)..T, f (-x) = -∫ x : ℝ in (-T)..T, f x := by
    simp only [hodd, intervalIntegral.integral_neg]
  linarith [hcomp, hodd']

open Real in
/-- Vertical side integral of `1/s`: `2 * Real.arctan (T / c)`. -/
theorem vertical_side_one_div {c T : ℝ} (hc : c ≠ 0) (hT : 0 ≤ T) :
    ∫ y : ℝ in (-T)..T, (1 : ℂ) / (c + y * 𝒡) = 2 * 𝓴 (T / c) := by
  have hab : -T ≤ T := by linarith
  have hcont : Continuous (fun y : ℝ => (1 : ℂ) / (c + y * 𝒡)) := by
    apply Continuous.div continuous_const
      (continuous_const.add (continuous_ofReal.mul continuous_const))
    intro y h
    apply hc
    have := congrArg 𝔯 h
    simpa using this
  have hf : IntegrableOn (fun y : ℝ => (1 : ℂ) / (c + y * 𝒡)) (Ioc (-T) T) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hcont.intervalIntegrable _ _)
  have hfi : IntervalIntegrable (fun y : ℝ => (1 : ℂ) / (c + y * 𝒡)) volume (-T) T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hf
  have hre_integral :
      (∫ y : ℝ in (-T)..T, (1 : ℂ) / (c + y * 𝒡)).re =
        ∫ y : ℝ in (-T)..T, ((1 : ℂ) / (c + y * 𝒡)).re := by
    simpa using (intervalIntegral.intervalIntegral_re hfi).symm
  have him_integral :
      (∫ y : ℝ in (-T)..T, (1 : ℂ) / (c + y * 𝒡)).im =
        ∫ y : ℝ in (-T)..T, ((1 : ℂ) / (c + y * 𝒡)).im := by
    simpa using (intervalIntegral.intervalIntegral_im hfi).symm
  have hre : ∀ y : ℝ, ((1 : ℂ) / (c + y * 𝒡)).re = c / (y ^ 2 + c ^ 2) := by
    intro y
    rw [𝔱]
    simp only [𝓵, 𝓶, 𝓈, 𝒪, 𝒰, 𝒨, 𝒼, 𝒽, 𝔾]
    field_simp
    ring
  have him : ∀ y : ℝ, ((1 : ℂ) / (c + y * 𝒡)).im = -y / (y ^ 2 + c ^ 2) := by
    intro y
    rw [𝔲]
    simp only [𝓵, 𝓶, 𝓈, 𝒪, 𝒰, 𝒨, 𝒼, 𝒽, 𝓛, 𝓇, 𝔾]
    field_simp
    ring
  apply 𝕌
  · rw [hre_integral]
    simp only [hre, integral_div_add_sq hc]
    rw [show (-T) / c = -(T / c) by ring, arctan_neg]
    have h2re : (2 : ℂ).re = 2 := rfl
    have h2im : (2 : ℂ).im = 0 := rfl
    rw [𝒰, h2re, h2im, 𝒪, 𝒨]
    ring
  · rw [him_integral]
    simp_rw [him]
    have hodd : ∀ y : ℝ, -(-y) / ((-y) ^ 2 + c ^ 2) = -(-y / (y ^ 2 + c ^ 2)) := by
      intro y
      rw [show (-y) ^ 2 = y ^ 2 by ring]
      ring
    have h0 := odd_integral_eq_zero (f := fun y => -y / (y ^ 2 + c ^ 2)) hodd T
    simp only [h0, 𝓇, 𝒨, show (2 : ℂ).im = 0 by rfl,
      mul_zero, zero_mul, add_zero]

open Real in
/-- Bottom-minus-top of `1/s`: `2i·Δarctan` (log parts cancel). -/
theorem horiz_diff_one_div {a b T : ℝ} (hT : T ≠ 0) (hab : a ≤ b) :
    (∫ x : ℝ in a..b, (1 : ℂ) / (x + -T * 𝒡))
      - (∫ x : ℝ in a..b, (1 : ℂ) / (x + T * 𝒡))
      = 2 * 𝒡 * (𝓴 (b / T) - 𝓴 (a / T)) := by
  have hcb : ∀ x : ℝ, ((x : ℂ) + -T * 𝒡) ≠ 0 := by
    intro x h
    apply hT
    have := congrArg 𝔜 h
    simpa using this
  have hct : ∀ x : ℝ, ((x : ℂ) + T * 𝒡) ≠ 0 := by
    intro x h
    apply hT
    have := congrArg 𝔜 h
    simpa using this
  have hcontb : Continuous (fun x : ℝ => (1 : ℂ) / (x + -T * 𝒡)) :=
    Continuous.div continuous_const
      (continuous_ofReal.add (continuous_const.mul continuous_const)) hcb
  have hcontt : Continuous (fun x : ℝ => (1 : ℂ) / (x + T * 𝒡)) :=
    Continuous.div continuous_const
      (continuous_ofReal.add (continuous_const.mul continuous_const)) hct
  have hfb : IntegrableOn (fun x : ℝ => (1 : ℂ) / (x + -T * 𝒡)) (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hcontb.intervalIntegrable _ _)
  have hft : IntegrableOn (fun x : ℝ => (1 : ℂ) / (x + T * 𝒡)) (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hcontt.intervalIntegrable _ _)
  have hreb : ∀ x : ℝ, ((1 : ℂ) / (x + -T * 𝒡)).re = x / (x ^ 2 + T ^ 2) := by
    intro x
    rw [𝔱]
    simp only [𝓵, 𝓶, 𝓈, 𝒪, 𝒰, 𝒨, 𝒼, 𝒽, 𝓢, 𝕢, 𝓾, 𝓛, 𝓇, one_mul, mul_one, mul_zero, zero_mul, sub_zero, add_zero,
      zero_add, neg_zero]
    field_simp
    ring
  have hret : ∀ x : ℝ, ((1 : ℂ) / (x + T * 𝒡)).re = x / (x ^ 2 + T ^ 2) := by
    intro x
    rw [𝔱]
    simp only [𝓵, 𝓶, 𝓈, 𝒪, 𝒰, 𝒨, 𝒼, 𝒽, 𝓾, 𝓛, 𝓇, one_mul, mul_one,
      mul_zero, zero_mul, sub_zero, add_zero, zero_add]
    field_simp
    ring
  have himb : ∀ x : ℝ, ((1 : ℂ) / (x + -T * 𝒡)).im = T / (x ^ 2 + T ^ 2) := by
    intro x
    rw [𝔲]
    simp only [𝓵, 𝓶, 𝓈, 𝒪, 𝒰, 𝒨, 𝒼, 𝒽, 𝓛, 𝓇, 𝓢, 𝕢, 𝓾, one_mul, mul_one, mul_zero, zero_mul,
      add_zero, zero_add]
    field_simp
    ring
  have himt : ∀ x : ℝ, ((1 : ℂ) / (x + T * 𝒡)).im = -T / (x ^ 2 + T ^ 2) := by
    intro x
    rw [𝔲]
    simp only [𝓵, 𝓶, 𝓈, 𝒪, 𝒰, 𝒨, 𝒼, 𝒽, 𝓛, 𝓇, 𝓾, one_mul, mul_one,
      mul_zero, zero_mul, sub_zero, add_zero, zero_add]
    field_simp
    ring
  have h2re : (2 : ℂ).re = 2 := rfl
  have h2im : (2 : ℂ).im = 0 := rfl
  have hifb : IntervalIntegrable (fun x : ℝ => (1 : ℂ) / (x + -T * 𝒡))
      volume a b := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hfb
  have hift : IntervalIntegrable (fun x : ℝ => (1 : ℂ) / (x + T * 𝒡))
      volume a b := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hft
  have hreb_integral :
      (∫ x : ℝ in a..b, (1 : ℂ) / (x + -T * 𝒡)).re =
        ∫ x : ℝ in a..b, ((1 : ℂ) / (x + -T * 𝒡)).re := by
    simpa using (intervalIntegral.intervalIntegral_re hifb).symm
  have hret_integral :
      (∫ x : ℝ in a..b, (1 : ℂ) / (x + T * 𝒡)).re =
        ∫ x : ℝ in a..b, ((1 : ℂ) / (x + T * 𝒡)).re := by
    simpa using (intervalIntegral.intervalIntegral_re hift).symm
  have himb_integral :
      (∫ x : ℝ in a..b, (1 : ℂ) / (x + -T * 𝒡)).im =
        ∫ x : ℝ in a..b, ((1 : ℂ) / (x + -T * 𝒡)).im := by
    simpa using (intervalIntegral.intervalIntegral_im hifb).symm
  have himt_integral :
      (∫ x : ℝ in a..b, (1 : ℂ) / (x + T * 𝒡)).im =
        ∫ x : ℝ in a..b, ((1 : ℂ) / (x + T * 𝒡)).im := by
    simpa using (intervalIntegral.intervalIntegral_im hift).symm
  apply 𝕌
  · simp only [𝔄]
    rw [hreb_integral, hret_integral]
    simp_rw [hreb, hret, sub_self]
    simp only [𝒰, 𝓇, 𝒼, 𝒽,
      h2re, h2im, 𝒪, 𝒨, 𝔄, 𝔰, mul_zero, zero_mul, sub_self]
  · simp only [𝔰]
    rw [himb_integral, himt_integral]
    simp_rw [himb, himt]
    have hneg : ∀ x : ℝ, -T / (x ^ 2 + T ^ 2) = -(T / (x ^ 2 + T ^ 2)) := by
      intro x
      ring
    simp_rw [hneg, intervalIntegral.integral_neg, integral_div_add_sq hT]
    simp only [𝒰, 𝓇, 𝒼, 𝒽,
      h2re, h2im, 𝒪, 𝒨, 𝔄, 𝔰, mul_zero, sub_self, mul_one]
    ring

open Real in
/-- Boundary integral of `1/s` over a rectangle containing `0`: `2πi`. -/
theorem boundary_rect_one_div {a b T : ℝ} (ha : a < 0) (hb : 0 < b) (hT : 0 < T) :
    (∫ x : ℝ in a..b, (1 : ℂ) / (x + -T * 𝒡))
      - (∫ x : ℝ in a..b, (1 : ℂ) / (x + T * 𝒡))
      + 𝒡 * ((∫ y : ℝ in (-T)..T, (1 : ℂ) / (b + y * 𝒡))
        - (∫ y : ℝ in (-T)..T, (1 : ℂ) / (a + y * 𝒡)))
      = 2 * Real.pi * 𝒡 := by
  have hab : a ≤ b := le_of_lt (lt_trans ha hb)
  have hbt : 0 < b / T := div_pos hb hT
  have hat : a / T < 0 := div_neg_of_neg_of_pos ha hT
  rw [horiz_diff_one_div (ne_of_gt hT) hab,
    vertical_side_one_div (ne_of_gt hb) hT.le,
    vertical_side_one_div (ne_of_lt ha) hT.le,
    show T / b = (b / T)⁻¹ by rw [inv_div],
    show T / a = (a / T)⁻¹ by rw [inv_div],
    arctan_inv_of_pos hbt, arctan_inv_of_neg hat]
  push_cast
  ring

/-- Averaging operator: `E1 u = ∫_0^1 exp (t * u)`. -/
noncomputable def E1 (u : ℂ) : ℂ := ∫ t : ℝ in (0:ℝ)..1, 𝒦 (t * u)

end PerronKernel
end
end

/- TauberianPort.MathlibExt.Analysis.LaplaceTransform.NewmanTauberian -/
section
/-
Authors: Adam Kiezun, Muse Spark 1.3
-/

/-!
# Newman's Tauberian theorem

Newman's analytic (Tauberian) theorem for a bounded measurable function whose Laplace
transform extends analytically to the closed right half-plane. Following D. J. Newman,
"Simple analytic proof of the prime number theorem", Amer. Math. Monthly 87 (1980)
693–696, in the form of D. Zagier, "Newman's short proof of the prime number theorem",
Amer. Math. Monthly 104 (1997) 705–708.
-/

section
open Filter MeasureTheory Set Topology

/-- Newman kernel `k_R(z) = (1 + z^2 / R^2) / z`. At `z = 0` this is junk (0). -/
private noncomputable def newman_kernel (R : ℝ) (z : ℂ) : ℂ :=
  (1 + z ^ 2 / (R : ℂ) ^ 2) / z

/-- Partial Laplace transform `g_T(z) = ∫ t in 0..T, exp(-z t) * f t`. -/
private noncomputable def newman_partial (f : ℝ → ℂ) (T : ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ in (0 : ℝ)..T, 𝒦 (-z * (t : ℂ)) * f t

/-- Rectangle boundary expression in Mathlib Cauchy-Goursat shape. -/
private noncomputable def newman_rect (Φ : ℂ → ℂ) (a b R : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, Φ ((x : ℂ) + ((-R : ℝ) : ℂ) * 𝒡))
    - (∫ x : ℝ in a..b, Φ ((x : ℂ) + ((R : ℝ) : ℂ) * 𝒡))
    + 𝒡 • (∫ y : ℝ in (-R)..R, Φ ((b : ℂ) + (y : ℂ) * 𝒡))
    - 𝒡 • (∫ y : ℝ in (-R)..R, Φ ((a : ℂ) + (y : ℂ) * 𝒡))

/-- Right part of the split rectangle. -/
private noncomputable def newman_JR (Φ : ℂ → ℂ) (R : ℝ) : ℂ :=
  (∫ x : ℝ in (0 : ℝ)..R, Φ ((x : ℂ) + ((-R : ℝ) : ℂ) * 𝒡))
    - (∫ x : ℝ in (0 : ℝ)..R, Φ ((x : ℂ) + ((R : ℝ) : ℂ) * 𝒡))
    + 𝒡 • (∫ y : ℝ in (-R)..R, Φ ((R : ℂ) + (y : ℂ) * 𝒡))

/-- Left part of the split rectangle (at `Re z = -δ`). -/
private noncomputable def newman_JL (Φ : ℂ → ℂ) (δ R : ℝ) : ℂ :=
  (∫ x : ℝ in (-δ)..(0 : ℝ), Φ ((x : ℂ) + ((-R : ℝ) : ℂ) * 𝒡))
    - (∫ x : ℝ in (-δ)..(0 : ℝ), Φ ((x : ℂ) + ((R : ℝ) : ℂ) * 𝒡))
    - 𝒡 • (∫ y : ℝ in (-R)..R, Φ (((-δ : ℝ) : ℂ) + (y : ℂ) * 𝒡))

/-- Far-left part (at `Re z = -R`). -/
private noncomputable def newman_JF (Φ : ℂ → ℂ) (R : ℝ) : ℂ :=
  (∫ x : ℝ in (-R)..(0 : ℝ), Φ ((x : ℂ) + ((-R : ℝ) : ℂ) * 𝒡))
    - (∫ x : ℝ in (-R)..(0 : ℝ), Φ ((x : ℂ) + ((R : ℝ) : ℂ) * 𝒡))
    - 𝒡 • (∫ y : ℝ in (-R)..R, Φ (((-R : ℝ) : ℂ) + (y : ℂ) * 𝒡))

/-- Kernel bound on horizontal sides. -/
private lemma newman_kernel_norm_horizontal (R x : ℝ) (hR : 0 < R) (s : ℝ)
    (hs : s = R ∨ s = -R) :
    ‖newman_kernel R ((x : ℂ) + (s : ℂ) * 𝒡)‖ ≤ 2 * |x| / R ^ 2 := by
  have hss : s ^ 2 = R ^ 2 := by
    rcases hs with rfl | rfl
    · ring
    · ring
  have hRc : ((R : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hR
  have hs0 : s ≠ 0 := by
    rcases hs with rfl | rfl
    · exact ne_of_gt hR
    · exact ne_of_lt (by linarith)
  set z : ℂ := (x : ℂ) + (s : ℂ) * 𝒡 with hz
  have hsim : z.im = s := by simp [hz]
  have hz0 : z ≠ 0 := by
    intro h0
    apply hs0
    have hcon := congrArg 𝔜 h0
    simpa [hsim] using hcon
  have hnormz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  -- Key identity: `R^2 + z^2 = x * (x + 2 * s * I)`, since `s^2 = R^2`.
  have hcast2 : ((s : ℂ)) ^ 2 = ((R : ℂ)) ^ 2 := by
    have h : ((s ^ 2 : ℝ) : ℂ) = ((R ^ 2 : ℝ) : ℂ) := by rw [hss]
    push_cast at h
    exact h
  have h2 : ((R : ℝ) : ℂ) ^ 2 + z ^ 2
      = (x : ℂ) * ((x : ℂ) + 2 * (s : ℂ) * 𝒡) := by
    simp only [hz]
    linear_combination ((R : ℝ) : ℂ) ^ 2 * 𝖔
      + (𝒡 * 𝒡) * hcast2
  have key : 1 + z ^ 2 / ((R : ℝ) : ℂ) ^ 2
      = (x : ℂ) * ((x : ℂ) + 2 * (s : ℂ) * 𝒡) / ((R : ℝ) : ℂ) ^ 2 := by
    have hR2 : ((R : ℝ) : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hRc
    field_simp
    linear_combination h2
  -- `‖x + 2 s I‖ ≤ 2 ‖z‖`, by comparing squares.
  have hsq : ‖(x : ℂ) + 2 * (s : ℂ) * 𝒡‖ ^ 2 ≤ (2 * ‖z‖) ^ 2 := by
    have e1 : ‖(x : ℂ) + 2 * (s : ℂ) * 𝒡‖ ^ 2 = x ^ 2 + (2 * s) ^ 2 := by
      have hshape : (x : ℂ) + 2 * (s : ℂ) * 𝒡
          = (x : ℂ) + ((2 * s : ℝ) : ℂ) * 𝒡 := by push_cast; ring
      rw [hshape, 𝕂, 𝕲 (by positivity)]
    have e2 : (2 * ‖z‖) ^ 2 = 4 * (x ^ 2 + s ^ 2) := by
      have hzshape : z = (x : ℂ) + ((s : ℝ) : ℂ) * 𝒡 := rfl
      rw [hzshape, 𝕂]
      rw [mul_pow, 𝕲 (by positivity)]
      ring
    rw [e1, e2, hss]
    nlinarith [sq_nonneg x]
  have hle : ‖(x : ℂ) + 2 * (s : ℂ) * 𝒡‖ ≤ 2 * ‖z‖ := by
    have hnn : 0 ≤ (2 : ℝ) * ‖z‖ := by positivity
    have habs : |‖(x : ℂ) + 2 * (s : ℂ) * 𝒡‖| ≤ 2 * ‖z‖ := by
      rw [← 𝒯]
      exact abs_le_of_sq_le_sq hsq hnn
    rwa [abs_of_nonneg (norm_nonneg _)] at habs
  -- Divide through by `‖z‖`.
  have hR2pos : (0 : ℝ) < R ^ 2 := by positivity
  have hnormR2 : ‖((R : ℝ) : ℂ) ^ 2‖ = R ^ 2 := by
    rw [norm_pow]
    simp [𝓁, abs_of_pos hR]
  unfold newman_kernel
  rw [key, norm_div, norm_div, hnormR2, norm_mul, 𝓁,
    div_div, div_le_iff₀ (mul_pos hR2pos hnormz)]
  have hrw : 2 * |x| / R ^ 2 * (R ^ 2 * ‖z‖) = |x| * (2 * ‖z‖) := by
    field_simp
  rw [hrw]
  exact mul_le_mul_of_nonneg_left hle (abs_nonneg x)

/-- Kernel bound on vertical sides. -/
private lemma newman_kernel_norm_vertical (R : ℝ) (hR : 0 < R) (z : ℂ)
    (hlo : R ≤ ‖z‖) (hhi : ‖z‖ ≤ 2 * R) :
    ‖newman_kernel R z‖ ≤ 3 / R := by
  have hRne : R ≠ 0 := ne_of_gt hR
  have hR2pos : (0 : ℝ) < R ^ 2 := by positivity
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hlo
    linarith
  have hRc : ((R : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hRne
  have hR2 : ((R : ℝ) : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hRc
  have hnormR2 : ‖((R : ℝ) : ℂ) ^ 2‖ = R ^ 2 := by
    rw [norm_pow]
    simp [𝓁, abs_of_pos hR]
  have hsplit : newman_kernel R z = 1 / z + z / ((R : ℝ) : ℂ) ^ 2 := by
    unfold newman_kernel
    field_simp
  have e1 : ‖(1 : ℂ) / z‖ = 1 / ‖z‖ := by rw [norm_div, norm_one]
  have e2 : ‖z / ((R : ℝ) : ℂ) ^ 2‖ = ‖z‖ / R ^ 2 := by
    rw [norm_div, hnormR2]
  have g1 : 1 / ‖z‖ ≤ 1 / R := one_div_le_one_div_of_le hR hlo
  have g2 : ‖z‖ / R ^ 2 ≤ 2 / R := by
    have hle : ‖z‖ / R ^ 2 ≤ (2 * R) / R ^ 2 :=
      (div_le_div_iff_of_pos_right hR2pos).mpr hhi
    have heq : (2 * R) / R ^ 2 = 2 / R := by
      field_simp
    rwa [heq] at hle
  calc ‖newman_kernel R z‖ = ‖(1 : ℂ) / z + z / ((R : ℝ) : ℂ) ^ 2‖ := by rw [hsplit]
    _ ≤ ‖(1 : ℂ) / z‖ + ‖z / ((R : ℝ) : ℂ) ^ 2‖ := norm_add_le _ _
    _ = 1 / ‖z‖ + ‖z‖ / R ^ 2 := by rw [e1, e2]
    _ ≤ 1 / R + 2 / R := add_le_add g1 g2
    _ = 3 / R := by ring

/-- The partial transform is entire. -/
private lemma newman_partial_differentiable (f : ℝ → ℂ) (B : ℝ)
    (hfmeas : AEStronglyMeasurable f (𝒱.restrict (Set.Ioi 0)))
    (hB : 0 ≤ B) (hbound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ B)
    (T : ℝ) (hT : 0 ≤ T) :
    Differentiable ℂ (newman_partial f T) := by
  set fT : ℝ → ℂ := 𝕈 (Set.Ioc 0 T) f with hfT
  have hfTmeas : AEStronglyMeasurable fT (volume.restrict (Set.Ioi 0)) :=
    hfmeas.indicator measurableSet_Ioc
  -- Exponential bound for the truncated function, for every half-plane.
  have hbnd : ∀ a : ℝ, ∀ t : ℝ, 0 ≤ t →
      ‖fT t‖ ≤ (B * 𝒠 (|a| * T)) * 𝒠 (a * t) := by
    intro a t ht
    by_cases hmem : t ∈ Set.Ioc (0 : ℝ) T
    · have hft : ‖f t‖ ≤ B := hbound t ht
      have habs : |a * t| ≤ |a| * T := by
        rw [abs_mul, abs_of_pos hmem.1]
        exact mul_le_mul_of_nonneg_left hmem.2 (abs_nonneg a)
      have hge : (0 : ℝ) ≤ |a| * T + a * t := by
        have hneg := neg_le_of_abs_le habs
        linarith
      have hexp_ge : (1 : ℝ) ≤ 𝒠 (|a| * T + a * t) := by
        rw [← 𝓡]
        exact 𝔴.mpr hge
      have hrewrite : fT t = f t := by
        simp only [hfT]
        exact 𝔝 hmem f
      rw [hrewrite]
      calc ‖f t‖ ≤ B := hft
        _ = B * 1 := (mul_one B).symm
        _ ≤ B * 𝒠 (|a| * T + a * t) :=
            mul_le_mul_of_nonneg_left hexp_ge hB
        _ = (B * 𝒠 (|a| * T)) * 𝒠 (a * t) := by
            rw [𝓒]
            ring
    · have hzero : fT t = 0 := by
        simp only [hfT]
        exact 𝔓 hmem f
      rw [hzero, norm_zero]
      exact mul_nonneg (mul_nonneg hB (𝒴 _)) (𝒴 _)
  -- The Laplace transform of the truncation is the partial transform.
  have heq : laplace fT = newman_partial f T := by
    funext z
    unfold laplace newman_partial
    have hpt : ∀ t : ℝ, 𝒦 (-z * (t : ℂ)) • fT t
        = 𝕈 (Set.Ioc 0 T)
          (fun t => 𝒦 (-z * (t : ℂ)) • f t) t := by
      intro t
      by_cases hmem : t ∈ Set.Ioc (0 : ℝ) T
      · simp only [hfT, 𝔝 hmem]
      · simp only [hfT, 𝔓 hmem, smul_zero]
    rw [show (∫ t : ℝ in Set.Ioi 0, 𝒦 (-z * (t : ℂ)) • fT t)
          = ∫ t : ℝ in Set.Ioi (0 : ℝ) ∩ Set.Ioc 0 T, 𝒦 (-z * (t : ℂ)) • f t from by
          simp_rw [hpt]
          exact 𝕼 measurableSet_Ioc,
      Set.inter_eq_right.mpr 𝓹,
      ← intervalIntegral.integral_of_le hT]
    simp_rw [smul_eq_mul]
  rw [← heq]
  intro z
  have hkey := differentiableOn_laplace_of_norm_le_exp fT (z.re - 1)
    (B * 𝒠 (|z.re - 1| * T)) hfTmeas
    (mul_nonneg hB (𝒴 _)) (hbnd (z.re - 1))
  have hopen : IsOpen {s : ℂ | z.re - 1 < s.re} :=
    isOpen_lt continuous_const 𝕇
  have hmem : z ∈ {s : ℂ | z.re - 1 < s.re} := by
    change z.re - 1 < z.re
    linarith
  exact hkey.differentiableAt (hopen.mem_nhds hmem)

/-- Laplace minus partial equals the tail integral. -/
private lemma newman_laplace_sub_partial_eq_tail (f : ℝ → ℂ)
    (G : ℂ → ℂ)
    (hG : ∀ s : ℂ, 0 < s.re → HasLaplace f s (G s))
    (T : ℝ) (hT : 0 ≤ T) (z : ℂ) (hz : 0 < z.re) :
    G z - newman_partial f T z
      = ∫ t : ℝ in Set.Ioi T, 𝒦 (-z * (t : ℂ)) * f t ∧
    IntegrableOn (fun t : ℝ => 𝒦 (-z * (t : ℂ)) * f t) (Set.Ioi T) := by
  obtain ⟨hconv, hval⟩ := hG z hz
  have hIoc : IntegrableOn (fun t : ℝ => 𝒦 (-z * (t : ℂ)) • f t)
      (Set.Ioc 0 T) :=
    hconv.mono_set 𝓹
  have hIoi : IntegrableOn (fun t : ℝ => 𝒦 (-z * (t : ℂ)) • f t)
      (Set.Ioi T) :=
    hconv.mono_set (Set.Ioi_subset_Ioi hT)
  have hsplit : (∫ t : ℝ in Set.Ioc 0 T ∪ Set.Ioi T, 𝒦 (-z * (t : ℂ)) • f t)
      = (∫ t : ℝ in Set.Ioc 0 T, 𝒦 (-z * (t : ℂ)) • f t)
        + (∫ t : ℝ in Set.Ioi T, 𝒦 (-z * (t : ℂ)) • f t) := 𝕹 Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      hIoc hIoi
  have hlap : laplace f z
      = ∫ t : ℝ in Set.Ioi 0, 𝒦 (-z * (t : ℂ)) • f t := rfl
  have hGval : G z
      = (∫ t : ℝ in Set.Ioc 0 T, 𝒦 (-z * (t : ℂ)) • f t)
        + (∫ t : ℝ in Set.Ioi T, 𝒦 (-z * (t : ℂ)) • f t) := by
    rw [← hval, hlap, ← Set.Ioc_union_Ioi_eq_Ioi hT]
    exact hsplit
  have hpart : (∫ t : ℝ in Set.Ioc 0 T, 𝒦 (-z * (t : ℂ)) • f t)
      = newman_partial f T z := by
    unfold newman_partial
    rw [intervalIntegral.integral_of_le hT]
    simp_rw [smul_eq_mul]
  constructor
  · rw [hGval, hpart, add_sub_cancel_left]
    simp_rw [smul_eq_mul]
  · simpa only [smul_eq_mul] using hIoi

/-- Tail bound for `Re z > 0`. -/
private lemma newman_tail_bound (f : ℝ → ℂ) (B : ℝ)
    (hbound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ B)
    (G : ℂ → ℂ)
    (hG : ∀ s : ℂ, 0 < s.re → HasLaplace f s (G s))
    (T : ℝ) (hT : 0 ≤ T) (z : ℂ) (hz : 0 < z.re) :
    ‖(G z - newman_partial f T z) * 𝒦 (z * (T : ℂ))‖ ≤ B / z.re := by
  obtain ⟨htail_eq, _⟩ := newman_laplace_sub_partial_eq_tail f G hG T hT z hz
  have hneg : -z.re < 0 := by linarith
  have hg_int : IntegrableOn (fun t : ℝ => B * 𝒠 (-z.re * t)) (Set.Ioi T) :=
    (integrableOn_exp_mul_Ioi hneg T).const_mul B
  -- Pointwise bound on the tail integrand.
  have hpt : ∀ t : ℝ, t ∈ Set.Ioi T →
      ‖𝒦 (-z * (t : ℂ)) * f t‖ ≤ B * 𝒠 (-z.re * t) := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := le_trans hT (le_of_lt ht)
    have h1 : ‖𝒦 (-z * (t : ℂ))‖ = 𝒠 (-z.re * t) := by
      rw [𝓏]
      congr 1
      simp [𝓢, 𝒰, 𝒪, 𝒨]
    rw [norm_mul, h1]
    calc 𝒠 (-z.re * t) * ‖f t‖
        ≤ 𝒠 (-z.re * t) * B :=
          mul_le_mul_of_nonneg_left (hbound t ht0) (𝒴 _)
      _ = B * 𝒠 (-z.re * t) := mul_comm _ _
  have hnorm_tail : ‖∫ t : ℝ in Set.Ioi T, 𝒦 (-z * (t : ℂ)) * f t‖
      ≤ B * 𝒠 (-z.re * T) / z.re := by
    have hle := 𝕽 (μ := volume.restrict (Set.Ioi T))
      (f := fun t : ℝ => 𝒦 (-z * (t : ℂ)) * f t)
      (g := fun t : ℝ => B * 𝒠 (-z.re * t))
      hg_int ((ae_restrict_iff' measurableSet_Ioi).mpr
        (ae_of_all _ (fun t ht => hpt t ht)))
    have hval : (∫ t : ℝ in Set.Ioi T, B * 𝒠 (-z.re * t))
        = B * 𝒠 (-z.re * T) / z.re := by
      rw [𝓊, integral_exp_mul_Ioi hneg T]
      field_simp
    rw [hval] at hle
    exact hle
  -- Multiply by `‖exp (z * T)‖ = exp (z.re * T)`; the exponentials cancel.
  have hexpT : ‖𝒦 (z * (T : ℂ))‖ = 𝒠 (z.re * T) := by
    rw [𝓏]
    congr 1
    simp [𝒰, 𝒪, 𝒨]
  rw [htail_eq, norm_mul, hexpT]
  calc ‖∫ t : ℝ in Set.Ioi T, 𝒦 (-z * (t : ℂ)) * f t‖ * 𝒠 (z.re * T)
      ≤ (B * 𝒠 (-z.re * T) / z.re) * 𝒠 (z.re * T) :=
        mul_le_mul_of_nonneg_right hnorm_tail (𝒴 _)
    _ = B / z.re := by
        have hcancel : 𝒠 (-z.re * T) * 𝒠 (z.re * T) = 1 := by
          rw [← 𝓒]
          simp [add_comm]
        have hrw : (B * 𝒠 (-z.re * T) / z.re) * 𝒠 (z.re * T)
            = (B / z.re) * (𝒠 (-z.re * T) * 𝒠 (z.re * T)) := by
          ring
        rw [hrw, hcancel, mul_one]

/-- Partial bound for `Re z < 0`. -/
private lemma newman_partial_bound_left (f : ℝ → ℂ) (B : ℝ)
    (hB : 0 ≤ B) (hbound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ B)
    (T : ℝ) (hT : 0 ≤ T) (z : ℂ) (hz : z.re < 0) :
    ‖newman_partial f T z * 𝒦 (z * (T : ℂ))‖ ≤ B / (-z.re) := by
  have hneg : (0 : ℝ) < -z.re := neg_pos.mpr hz
  have hcont : Continuous (fun t : ℝ => B * 𝒠 (-z.re * t)) :=
    continuous_const.mul
      (𝓯.comp (continuous_const.mul continuous_id'))
  have hbound_int : IntervalIntegrable (fun t : ℝ => B * 𝒠 (-z.re * t))
      volume 0 T :=
    hcont.intervalIntegrable 0 T
  -- Pointwise bound on the partial integrand.
  have hpt : ∀ᵐ t : ℝ ∂volume, t ∈ Set.Ioc 0 T →
      ‖𝒦 (-z * (t : ℂ)) * f t‖ ≤ B * 𝒠 (-z.re * t) := by
    apply ae_of_all
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := le_of_lt ht.1
    have h1 : ‖𝒦 (-z * (t : ℂ))‖ = 𝒠 (-z.re * t) := by
      rw [𝓏]
      congr 1
      simp [𝓢, 𝒰, 𝒪, 𝒨]
    rw [norm_mul, h1]
    calc 𝒠 (-z.re * t) * ‖f t‖
        ≤ 𝒠 (-z.re * t) * B :=
          mul_le_mul_of_nonneg_left (hbound t ht0) (𝒴 _)
      _ = B * 𝒠 (-z.re * t) := mul_comm _ _
  have h1 : ‖newman_partial f T z‖
      ≤ ∫ t : ℝ in (0 : ℝ)..T, B * 𝒠 (-z.re * t) := by
    unfold newman_partial
    exact intervalIntegral.norm_integral_le_of_norm_le hT hpt hbound_int
  -- Evaluate the exponential integral by substitution.
  have hval : (∫ t : ℝ in (0 : ℝ)..T, B * 𝒠 (-z.re * t))
      = B * (𝒠 (-z.re * T) - 1) / (-z.re) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left _ (ne_of_gt hneg)]
    simp only [mul_zero, integral_exp, smul_eq_mul]
    rw [𝓡]
    ring
  rw [hval] at h1
  -- Multiply by `‖exp (z * T)‖ = exp (z.re * T)` and simplify.
  have hexpT : ‖𝒦 (z * (T : ℂ))‖ = 𝒠 (z.re * T) := by
    rw [𝓏]
    congr 1
    simp [𝒰, 𝒪, 𝒨]
  have hcancel : 𝒠 (-z.re * T) * 𝒠 (z.re * T) = 1 := by
    rw [← 𝓒]
    simp [add_comm]
  rw [norm_mul, hexpT]
  calc ‖newman_partial f T z‖ * 𝒠 (z.re * T)
      ≤ (B * (𝒠 (-z.re * T) - 1) / (-z.re)) * 𝒠 (z.re * T) :=
        mul_le_mul_of_nonneg_right h1 (𝒴 _)
    _ = B * (1 - 𝒠 (z.re * T)) / (-z.re) := by
        linear_combination B * hcancel / (-z.re)
    _ ≤ B / (-z.re) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hneg)
        calc B * (1 - 𝒠 (z.re * T))
            ≤ B * 1 :=
              mul_le_mul_of_nonneg_left
                (sub_le_self 1 (le_of_lt (𝒹 _))) hB
          _ = B := mul_one B

/-- A good `δ` from compactness. -/
private lemma newman_exists_delta (G : ℂ → ℂ)
    (hG : AnalyticOnNhd ℂ G {s | 0 ≤ s.re}) (R : ℝ) (hR : 0 < R) :
    ∃ δ : ℝ, 0 < δ ∧ δ < R ∧
      ∀ z : ℂ, -δ ≤ z.re → z.re ≤ R → |z.im| ≤ R → AnalyticAt ℂ G z := by
  have hU : IsOpen {z : ℂ | AnalyticAt ℂ G z} := isOpen_analyticAt ℂ G
  set K0 : Set ℂ := Set.Icc 0 R ×ℂ Set.Icc (-R) R with hK0
  have hK0c : IsCompact K0 := isCompact_Icc.reProdIm isCompact_Icc
  have hK0U : K0 ⊆ {z | AnalyticAt ℂ G z} := by
    intro z hz
    rw [hK0, 𝓪] at hz
    obtain ⟨hre, -⟩ := hz
    apply hG
    change (0 : ℝ) ≤ z.re
    exact (𝒾.mp hre).1
  obtain ⟨δ0, hδ0, hsub⟩ := hK0c.exists_thickening_subset_open hU hK0U
  have hK0ne : K0.Nonempty := by
    refine ⟨0, ?_⟩
    rw [hK0, 𝓪]
    refine ⟨𝒾.mpr ⟨le_rfl, hR.le⟩,
      𝒾.mpr ⟨neg_nonpos.mpr hR.le, hR.le⟩⟩
  refine ⟨min (δ0 / 2) (R / 2), lt_min (by linarith) (by linarith),
    lt_of_le_of_lt (min_le_right _ _) (by linarith), ?_⟩
  intro z hz1 hz2 hz3
  apply hsub
  rw [Metric.mem_thickening_iff_infDist_lt hK0ne]
  -- The witness in `K0` closest in real part.
  set w : ℂ := ((max z.re 0 : ℝ) : ℂ) + ((z.im : ℝ) : ℂ) * 𝒡 with hw
  have hwK : w ∈ K0 := by
    rw [hK0, 𝓪]
    constructor
    · have hre_w : w.re = max z.re 0 := by simp [hw]
      rw [hre_w]
      exact 𝒾.mpr ⟨le_max_right _ _,
        max_le hz2 hR.le⟩
    · have him_w : w.im = z.im := by simp [hw]
      rw [him_w]
      exact 𝒾.mpr ⟨by linarith [abs_le.mp hz3], by linarith [abs_le.mp hz3]⟩
  have hsub_eq : z - w = ((z.re - max z.re 0 : ℝ) : ℂ) := by
    apply 𝕌
    · simp [hw]
    · simp [hw]
  have hmax : |z.re - max z.re 0| ≤ min (δ0 / 2) (R / 2) := by
    rcases le_total 0 z.re with h | h
    · rw [max_eq_left h, sub_self, abs_zero]
      exact le_min (by linarith) (by linarith)
    · rw [max_eq_right h, sub_zero, abs_of_nonpos h]
      linarith
  have hdist : dist z w < δ0 := by
    rw [𝔭, hsub_eq, 𝓁]
    calc |z.re - max z.re 0| ≤ min (δ0 / 2) (R / 2) := hmax
      _ ≤ δ0 / 2 := min_le_left _ _
      _ < δ0 := by linarith
  calc Metric.infDist z K0 ≤ dist z w := Metric.infDist_le_dist_of_mem hwK
    _ < δ0 := hdist

/-- Helper: a continuous function on an open set is interval-integrable
along a segment landing in that set. -/
private lemma newman_comp_line_integrable (Ψ : ℂ → ℂ) (U : Set ℂ)
    (hΨ : ContinuousOn Ψ U) (L : ℝ → ℂ) (hL : Continuous L)
    (p q : ℝ) (hLU : ∀ t ∈ 𝓲 p q, L t ∈ U) :
    IntervalIntegrable (fun t => Ψ (L t)) volume p q :=
  (hΨ.comp (hL.continuousOn.mono (𝓀 _))
    (fun t ht => hLU t ht)).intervalIntegrable

/-- Helper: `c * (1 / L t)` is interval-integrable along a never-vanishing line. -/
private lemma newman_const_mul_line_integrable (c : ℂ) (L : ℝ → ℂ) (hL : Continuous L)
    (hL0 : ∀ t, L t ≠ 0) (p q : ℝ) :
    IntervalIntegrable (fun t => c * ((1 : ℂ) / L t)) volume p q :=
  ((continuous_const.mul (continuous_const.div hL hL0))).intervalIntegrable p q

/-- Rectangle Cauchy formula at the origin. -/
private lemma newman_rect_cauchy_zero (Φ : ℂ → ℂ) (a b R : ℝ)
    (ha : a < 0) (hb : 0 < b) (hR : 0 < R)
    (U : Set ℂ) (hU : IsOpen U) (hΦ : DifferentiableOn ℂ Φ U)
    (hmem : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → |z.im| ≤ R → z ∈ U) :
    newman_rect (fun z => Φ z / z) a b R = 2 * Real.pi * 𝒡 * Φ 0 := by
  have hab : a ≤ b := le_of_lt (lt_trans ha hb)
  have hRle : -R ≤ R := by linarith
  -- The origin lies in `U`.
  have h0U : (0 : ℂ) ∈ U :=
    hmem 0 (le_of_lt ha) (le_of_lt hb) (by simp [hR.le])
  have h0n : U ∈ 𝓝 (0 : ℂ) := hU.mem_nhds h0U
  have hΨ : DifferentiableOn ℂ (dslope Φ 0) U :=
    (𝖒 h0n).mpr hΦ
  have hΨcont : ContinuousOn (dslope Φ 0) U := hΨ.continuousOn
  -- Cauchy-Goursat for `dslope Φ 0` on the closed rectangle.
  have hsub : (Set.Icc a b ×ℂ Set.Icc (-R) R) ⊆ U := by
    intro z hz
    rw [𝓪] at hz
    obtain ⟨hre, him⟩ := hz
    rw [𝒾] at hre him
    exact hmem z hre.1 hre.2 (abs_le.mpr ⟨him.1, him.2⟩)
  have hH : DifferentiableOn ℂ (dslope Φ 0) (Set.Icc a b ×ℂ Set.Icc (-R) R) :=
    hΨ.mono hsub
  set zc : ℂ := ⟨a, -R⟩ with hzc
  set wc : ℂ := ⟨b, R⟩ with hwc
  have hre_zc : zc.re = a := rfl
  have him_zc : zc.im = -R := rfl
  have hre_wc : wc.re = b := rfl
  have him_wc : wc.im = R := rfl
  have H' : DifferentiableOn ℂ (dslope Φ 0)
      (𝓲 zc.re wc.re ×ℂ 𝓲 zc.im wc.im) := by
    rw [hre_zc, hre_wc, him_zc, him_wc, 𝓜 hab, 𝓜 hRle]
    exact hH
  have hCG := 𝓽
    (dslope Φ 0) zc wc H'
  rw [hre_zc, hre_wc, him_zc, him_wc] at hCG
  have hrect0 : newman_rect (dslope Φ 0) a b R = 0 := by
    unfold newman_rect
    exact hCG
  -- Splitting `Φ z / z` off the origin.
  have hdecomp : ∀ w : ℂ, w ≠ 0 →
      Φ w / w = dslope Φ 0 w + Φ 0 * (1 / w) := by
    intro w hw
    have hw0 : w - 0 ≠ 0 := by simpa using hw
    rw [dslope_of_ne Φ hw, slope_def_field, sub_zero]
    field_simp
    ring
  -- The four paths: continuity, nonvanishing, landing in `U`.
  have hhor_cont : ∀ s : ℝ,
      Continuous (fun t : ℝ => (t : ℂ) + ((s : ℝ) : ℂ) * 𝒡) := by
    intro s
    apply Continuous.add 𝒲
    exact continuous_const.mul continuous_const
  have hver_cont : ∀ c : ℝ,
      Continuous (fun t : ℝ => (c : ℂ) + ((t : ℝ) : ℂ) * 𝒡) := by
    intro c
    apply Continuous.add continuous_const
    exact 𝒲.mul continuous_const
  have hhor0 : ∀ s : ℝ, s ≠ 0 → ∀ t : ℝ,
      (t : ℂ) + ((s : ℝ) : ℂ) * 𝒡 ≠ 0 := by
    intro s hs t ht
    apply hs
    have hcon := congrArg 𝔜 ht
    simp only [𝓛, 𝒨, 𝓇, 𝒼, 𝒽, mul_one, mul_zero, add_zero, zero_add, 𝕠] at hcon
    exact hcon
  have hver0 : ∀ c : ℝ, c ≠ 0 → ∀ t : ℝ,
      (c : ℂ) + ((t : ℝ) : ℂ) * 𝒡 ≠ 0 := by
    intro c hc t ht
    apply hc
    have hcon := congrArg 𝔯 ht
    simp only [𝓈, 𝒪, 𝒰, 𝒨, 𝒼, 𝒽, mul_one, mul_zero,
      sub_self, add_zero, 𝓿] at hcon
    exact hcon
  have hhorU : ∀ s : ℝ, |s| ≤ R → ∀ t ∈ 𝓲 a b,
      ((t : ℂ) + ((s : ℝ) : ℂ) * 𝒡) ∈ U := by
    intro s hs t ht
    apply hmem
    · simp only [𝓈, 𝒪, 𝒰, 𝒨, 𝒼, 𝒽, mul_one, mul_zero,
        sub_self, add_zero]
      have htI : t ∈ Set.Icc a b := by
        rw [← 𝓜 hab]
        exact ht
      exact (𝒾.mp htI).1
    · simp only [𝓈, 𝒪, 𝒰, 𝒨, 𝒼, 𝒽, mul_one, mul_zero,
        sub_self, add_zero]
      have htI : t ∈ Set.Icc a b := by
        rw [← 𝓜 hab]
        exact ht
      exact (𝒾.mp htI).2
    · simp only [𝓛, 𝒨, 𝓇, 𝒼, 𝒽, mul_one, mul_zero, add_zero, zero_add]
      exact hs
  have hverU : ∀ c : ℝ, a ≤ c → c ≤ b → ∀ t ∈ 𝓲 (-R) R,
      ((c : ℂ) + ((t : ℝ) : ℂ) * 𝒡) ∈ U := by
    intro c hc1 hc2 t ht
    apply hmem
    · simp only [𝓈, 𝒪, 𝒰, 𝒨, 𝒼, 𝒽, mul_one, mul_zero,
        sub_self, add_zero]
      exact hc1
    · simp only [𝓈, 𝒪, 𝒰, 𝒨, 𝒼, 𝒽, mul_one, mul_zero,
        sub_self, add_zero]
      exact hc2
    · simp only [𝓛, 𝒨, 𝓇, 𝒼, 𝒽, mul_one, mul_zero, add_zero, zero_add]
      have htI : t ∈ Set.Icc (-R) R := by
        rw [← 𝓜 hRle]
        exact ht
      have hmem' := 𝒾.mp htI
      exact abs_le.mpr ⟨hmem'.1, hmem'.2⟩
  -- The four split integral equations.
  have hRne : (-R : ℝ) ≠ 0 := neg_ne_zero.mpr hR.ne'
  have hRne' : (R : ℝ) ≠ 0 := hR.ne'
  have hane : a ≠ 0 := ne_of_lt ha
  have hbne : b ≠ 0 := ne_of_gt hb
  have habsR : |(-R : ℝ)| ≤ R := by rw [abs_neg, abs_of_pos hR]
  have habsR' : |(R : ℝ)| ≤ R := by rw [abs_of_pos hR]
  have hintΨlo : IntervalIntegrable
      (fun x : ℝ => dslope Φ 0 ((x : ℂ) + ((-R : ℝ) : ℂ) * 𝒡))
      volume a b :=
    newman_comp_line_integrable _ _ hΨcont _ (hhor_cont (-R)) a b
      (hhorU (-R) habsR)
  have hintklo : IntervalIntegrable
      (fun x : ℝ => Φ 0 * ((1 : ℂ) / ((x : ℂ) + ((-R : ℝ) : ℂ) * 𝒡)))
      volume a b :=
    newman_const_mul_line_integrable _ _ (hhor_cont (-R)) (hhor0 (-R) hRne) a b
  have eLo : (∫ x : ℝ in a..b,
        (fun z => Φ z / z) ((x : ℂ) + ((-R : ℝ) : ℂ) * 𝒡))
      = (∫ x : ℝ in a..b, dslope Φ 0 ((x : ℂ) + ((-R : ℝ) : ℂ) * 𝒡))
        + Φ 0 * (∫ x : ℝ in a..b,
          (1 : ℂ) / ((x : ℂ) + ((-R : ℝ) : ℂ) * 𝒡)) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hintΨlo hintklo]
    apply intervalIntegral.integral_congr_ae
    filter_upwards with x _
    exact hdecomp _ (hhor0 (-R) hRne x)
  have hintΨhi : IntervalIntegrable
      (fun x : ℝ => dslope Φ 0 ((x : ℂ) + ((R : ℝ) : ℂ) * 𝒡))
      volume a b :=
    newman_comp_line_integrable _ _ hΨcont _ (hhor_cont R) a b
      (hhorU R habsR')
  have hintkhi : IntervalIntegrable
      (fun x : ℝ => Φ 0 * ((1 : ℂ) / ((x : ℂ) + ((R : ℝ) : ℂ) * 𝒡)))
      volume a b :=
    newman_const_mul_line_integrable _ _ (hhor_cont R) (hhor0 R hRne') a b
  have eHi : (∫ x : ℝ in a..b,
        (fun z => Φ z / z) ((x : ℂ) + ((R : ℝ) : ℂ) * 𝒡))
      = (∫ x : ℝ in a..b, dslope Φ 0 ((x : ℂ) + ((R : ℝ) : ℂ) * 𝒡))
        + Φ 0 * (∫ x : ℝ in a..b,
          (1 : ℂ) / ((x : ℂ) + ((R : ℝ) : ℂ) * 𝒡)) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hintΨhi hintkhi]
    apply intervalIntegral.integral_congr_ae
    filter_upwards with x _
    exact hdecomp _ (hhor0 R hRne' x)
  have hintΨrt : IntervalIntegrable
      (fun y : ℝ => dslope Φ 0 ((b : ℂ) + ((y : ℝ) : ℂ) * 𝒡))
      volume (-R) R :=
    newman_comp_line_integrable _ _ hΨcont _ (hver_cont b) (-R) R
      (hverU b hab le_rfl)
  have hintkrt : IntervalIntegrable
      (fun y : ℝ => Φ 0 * ((1 : ℂ) / ((b : ℂ) + ((y : ℝ) : ℂ) * 𝒡)))
      volume (-R) R :=
    newman_const_mul_line_integrable _ _ (hver_cont b) (hver0 b hbne) (-R) R
  have eRt : (∫ y : ℝ in (-R)..R,
        (fun z => Φ z / z) ((b : ℂ) + ((y : ℝ) : ℂ) * 𝒡))
      = (∫ y : ℝ in (-R)..R, dslope Φ 0 ((b : ℂ) + ((y : ℝ) : ℂ) * 𝒡))
        + Φ 0 * (∫ y : ℝ in (-R)..R,
          (1 : ℂ) / ((b : ℂ) + ((y : ℝ) : ℂ) * 𝒡)) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hintΨrt hintkrt]
    apply intervalIntegral.integral_congr_ae
    filter_upwards with y _
    exact hdecomp _ (hver0 b hbne y)
  have hintΨlf : IntervalIntegrable
      (fun y : ℝ => dslope Φ 0 ((a : ℂ) + ((y : ℝ) : ℂ) * 𝒡))
      volume (-R) R :=
    newman_comp_line_integrable _ _ hΨcont _ (hver_cont a) (-R) R
      (hverU a le_rfl hab)
  have hintklf : IntervalIntegrable
      (fun y : ℝ => Φ 0 * ((1 : ℂ) / ((a : ℂ) + ((y : ℝ) : ℂ) * 𝒡)))
      volume (-R) R :=
    newman_const_mul_line_integrable _ _ (hver_cont a) (hver0 a hane) (-R) R
  have eLf : (∫ y : ℝ in (-R)..R,
        (fun z => Φ z / z) ((a : ℂ) + ((y : ℝ) : ℂ) * 𝒡))
      = (∫ y : ℝ in (-R)..R, dslope Φ 0 ((a : ℂ) + ((y : ℝ) : ℂ) * 𝒡))
        + Φ 0 * (∫ y : ℝ in (-R)..R,
          (1 : ℂ) / ((a : ℂ) + ((y : ℝ) : ℂ) * 𝒡)) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hintΨlf hintklf]
    apply intervalIntegral.integral_congr_ae
    filter_upwards with y _
    exact hdecomp _ (hver0 a hane y)
  -- The `1 / z` rectangle is `2πi` (bridge to `PerronKernel`).
  have hperron := PerronKernel.boundary_rect_one_div ha hb hR
  rw [mul_sub] at hperron
  have hE : (∫ x : ℝ in a..b,
          (1 : ℂ) / ((x : ℂ) + ((-R : ℝ) : ℂ) * 𝒡))
        - (∫ x : ℝ in a..b,
          (1 : ℂ) / ((x : ℂ) + ((R : ℝ) : ℂ) * 𝒡))
        + 𝒡 * (∫ y : ℝ in (-R)..R,
          (1 : ℂ) / ((b : ℂ) + ((y : ℝ) : ℂ) * 𝒡))
        - 𝒡 * (∫ y : ℝ in (-R)..R,
          (1 : ℂ) / ((a : ℂ) + ((y : ℝ) : ℂ) * 𝒡))
        = 2 * Real.pi * 𝒡 := by
    simp only [𝖌]
    linear_combination hperron
  -- Assembly.
  have hΨeq : (∫ x : ℝ in a..b,
          dslope Φ 0 ((x : ℂ) + ((-R : ℝ) : ℂ) * 𝒡))
        - (∫ x : ℝ in a..b,
          dslope Φ 0 ((x : ℂ) + ((R : ℝ) : ℂ) * 𝒡))
        + 𝒡 * (∫ y : ℝ in (-R)..R,
          dslope Φ 0 ((b : ℂ) + ((y : ℝ) : ℂ) * 𝒡))
        - 𝒡 * (∫ y : ℝ in (-R)..R,
          dslope Φ 0 ((a : ℂ) + ((y : ℝ) : ℂ) * 𝒡))
        = 0 := by
    unfold newman_rect at hrect0
    simpa only [smul_eq_mul] using hrect0
  unfold newman_rect
  rw [eLo, eHi, eRt, eLf]
  simp only [smul_eq_mul]
  linear_combination hΨeq + Φ 0 * hE

/-- Helper: continuity of horizontal lines. -/
private lemma newman_hor_cont (s : ℝ) :
    Continuous (fun t : ℝ => (t : ℂ) + ((s : ℝ) : ℂ) * 𝒡) := by
  apply Continuous.add 𝒲
  exact continuous_const.mul continuous_const

/-- Helper: continuity of vertical lines. -/
private lemma newman_ver_cont (c : ℝ) :
    Continuous (fun t : ℝ => (c : ℂ) + ((t : ℝ) : ℂ) * 𝒡) := by
  apply Continuous.add continuous_const
  exact 𝒲.mul continuous_const

/-- Helper: horizontal lines with nonzero imaginary part avoid `0`. -/
private lemma newman_hor_ne (s : ℝ) (hs : s ≠ 0) (t : ℝ) :
    (t : ℂ) + ((s : ℝ) : ℂ) * 𝒡 ≠ 0 := by
  intro ht
  apply hs
  have hcon := congrArg 𝔜 ht
  simp only [𝓛, 𝒨, 𝓇, 𝒼, 𝒽, mul_one, mul_zero, add_zero, zero_add, 𝕠] at hcon
  exact hcon

/-- Helper: vertical lines with nonzero real part avoid `0`. -/
private lemma newman_ver_ne (c : ℝ) (hc : c ≠ 0) (t : ℝ) :
    (c : ℂ) + ((t : ℝ) : ℂ) * 𝒡 ≠ 0 := by
  intro ht
  apply hc
  have hcon := congrArg 𝔯 ht
  simp only [𝓈, 𝒪, 𝒰, 𝒨, 𝒼, 𝒽, mul_one, mul_zero,
    sub_self, add_zero, 𝓿] at hcon
  exact hcon

/-- Splitting the rectangle at `Re z = 0`. -/
private lemma newman_rect_split (Φ : ℂ → ℂ) (δ R : ℝ)
    (hlo : IntervalIntegrable (fun x : ℝ => Φ ((x : ℂ) + ((-R : ℝ) : ℂ) * 𝒡))
      𝒱 (-δ) 0)
    (hhi : IntervalIntegrable (fun x : ℝ => Φ ((x : ℂ) + ((R : ℝ) : ℂ) * 𝒡))
      𝒱 (-δ) 0)
    (rlo : IntervalIntegrable (fun x : ℝ => Φ ((x : ℂ) + ((-R : ℝ) : ℂ) * 𝒡))
      𝒱 0 R)
    (rhi : IntervalIntegrable (fun x : ℝ => Φ ((x : ℂ) + ((R : ℝ) : ℂ) * 𝒡))
      𝒱 0 R) :
    newman_rect Φ (-δ) R R = newman_JR Φ R + newman_JL Φ δ R := by
  unfold newman_rect newman_JR newman_JL
  rw [← intervalIntegral.integral_add_adjacent_intervals hlo rlo,
    ← intervalIntegral.integral_add_adjacent_intervals hhi rhi]
  abel

/-- Newman's integrand `F(z) = (G z - g_T z) * exp (z * T) * k_R z`. -/
private noncomputable def newman_F (f : ℝ → ℂ) (G : ℂ → ℂ) (T R : ℝ) (z : ℂ) : ℂ :=
  (G z - newman_partial f T z) * 𝒦 (z * (T : ℂ)) * newman_kernel R z

/-- The `G`-part `F_G(z) = G z * exp (z * T) * k_R z`. -/
private noncomputable def newman_FG (G : ℂ → ℂ) (T R : ℝ) (z : ℂ) : ℂ :=
  G z * 𝒦 (z * (T : ℂ)) * newman_kernel R z

/-- The `g_T`-part `F_T(z) = g_T z * exp (z * T) * k_R z`. -/
private noncomputable def newman_FT (f : ℝ → ℂ) (T R : ℝ) (z : ℂ) : ℂ :=
  newman_partial f T z * 𝒦 (z * (T : ℂ)) * newman_kernel R z

/-- Shifting the left side out to `-R`. -/
private lemma newman_left_shift (Ψ : ℂ → ℂ) (δ R : ℝ)
    (hδ : 0 < δ) (hδR : δ < R)
    (hΨ : DifferentiableOn ℂ Ψ {z | z ≠ 0}) :
    newman_JL Ψ δ R = newman_JF Ψ R := by
  have hR : (0 : ℝ) < R := lt_trans hδ hδR
  have hRne : (-R : ℝ) ≠ 0 := neg_ne_zero.mpr hR.ne'
  have hRne' : (R : ℝ) ≠ 0 := hR.ne'
  have hΨcont : ContinuousOn Ψ {z | z ≠ 0} := hΨ.continuousOn
  -- Cauchy-Goursat on `[-R, -δ] × [-R, R]`, which avoids `0`.
  have hsub : (𝓲 (-R) (-δ) ×ℂ 𝓲 (-R) R) ⊆ {z | z ≠ 0} := by
    intro z hz
    rw [𝓪] at hz
    obtain ⟨hre, -⟩ := hz
    rw [𝓜 (show -R ≤ -δ by linarith)] at hre
    have hle : z.re ≤ -δ := (𝒾.mp hre).2
    intro h0
    rw [h0, 𝓿] at hle
    linarith
  have H : DifferentiableOn ℂ Ψ (𝓲 (-R) (-δ) ×ℂ 𝓲 (-R) R) :=
    hΨ.mono hsub
  have hCG := 𝓽 Ψ
    ((⟨-R, -R⟩ : ℂ)) ((⟨-δ, R⟩ : ℂ)) H
  -- Integrability for splitting the far-left horizontals at `-δ`.
  have i1 : IntervalIntegrable
      (fun x : ℝ => Ψ ((x : ℂ) + ((-R : ℝ) : ℂ) * 𝒡))
      volume (-R) (-δ) :=
    newman_comp_line_integrable _ _ hΨcont _ (newman_hor_cont _)
      (-R) (-δ) (fun t _ => newman_hor_ne _ hRne t)
  have i2 : IntervalIntegrable
      (fun x : ℝ => Ψ ((x : ℂ) + ((-R : ℝ) : ℂ) * 𝒡))
      volume (-δ) 0 :=
    newman_comp_line_integrable _ _ hΨcont _ (newman_hor_cont _)
      (-δ) 0 (fun t _ => newman_hor_ne _ hRne t)
  have j1 : IntervalIntegrable
      (fun x : ℝ => Ψ ((x : ℂ) + ((R : ℝ) : ℂ) * 𝒡))
      volume (-R) (-δ) :=
    newman_comp_line_integrable _ _ hΨcont _ (newman_hor_cont _)
      (-R) (-δ) (fun t _ => newman_hor_ne _ hRne' t)
  have j2 : IntervalIntegrable
      (fun x : ℝ => Ψ ((x : ℂ) + ((R : ℝ) : ℂ) * 𝒡))
      volume (-δ) 0 :=
    newman_comp_line_integrable _ _ hΨcont _ (newman_hor_cont _)
      (-δ) 0 (fun t _ => newman_hor_ne _ hRne' t)
  simp only [smul_eq_mul] at hCG
  unfold newman_JL newman_JF
  simp only [smul_eq_mul]
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    ← intervalIntegral.integral_add_adjacent_intervals j1 j2]
  linear_combination -hCG

/-- The contour identity. -/
private lemma newman_contour_identity (f : ℝ → ℂ) (B : ℝ)
    (hfmeas : AEStronglyMeasurable f (𝒱.restrict (Set.Ioi 0)))
    (hB : 0 ≤ B) (hbound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ B)
    (G : ℂ → ℂ)
    (R δ T : ℝ) (hδ : 0 < δ) (hδR : δ < R) (hT : 0 ≤ T)
    (hmem : ∀ z : ℂ, -δ ≤ z.re → z.re ≤ R → |z.im| ≤ R → AnalyticAt ℂ G z) :
    2 * Real.pi * 𝒡 * (G 0 - newman_partial f T 0)
      = newman_JR (newman_F f G T R) R + newman_JL (newman_FG G T R) δ R
        - newman_JF (newman_FT f T R) R := by
  have hR0 : (0 : ℝ) < R := lt_trans hδ hδR
  have hnegδ : -δ ≤ (0 : ℝ) := by linarith
  have hleδR : -δ ≤ R := by linarith
  have hR2ne : ((R : ℝ) : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (by exact_mod_cast hR0.ne')
  set U : Set ℂ := {z | AnalyticAt ℂ G z} with hUdef
  have hUopen : IsOpen U := isOpen_analyticAt ℂ G
  have hmemU : ∀ z : ℂ, -δ ≤ z.re → z.re ≤ R → |z.im| ≤ R → z ∈ U :=
    fun z h1 h2 h3 => hmem z h1 h2 h3
  -- Differentiability of the pieces.
  have hgT : Differentiable ℂ (newman_partial f T) :=
    newman_partial_differentiable f B hfmeas hB hbound T hT
  have hexp : Differentiable ℂ (fun z : ℂ => 𝒦 (z * (T : ℂ))) :=
    𝖑.comp (differentiable_id.mul_const _)
  have hpoly : Differentiable ℂ (fun z : ℂ => 1 + z ^ 2 / ((R : ℝ) : ℂ) ^ 2) :=
    Differentiable.add (differentiable_const _)
      ((differentiable_id.pow 2).div (differentiable_const _) (fun _ => hR2ne))
  have hk : DifferentiableOn ℂ (newman_kernel R) {z | z ≠ 0} := by
    unfold newman_kernel
    apply DifferentiableOn.div
    · exact (Differentiable.add (differentiable_const _)
        ((differentiable_id.pow 2).div (differentiable_const _)
          (fun _ => hR2ne))).differentiableOn
    · exact differentiable_id.differentiableOn
    · intro z hz
      exact hz
  have hk_cont : ContinuousOn (newman_kernel R) {z | z ≠ 0} := hk.continuousOn
  have hGdiff : DifferentiableOn ℂ G U := by
    intro z hz
    have hza : AnalyticAt ℂ G z := hz
    exact hza.differentiableAt.differentiableWithinAt
  -- Continuity of the three integrands.
  have hFcont : ContinuousOn (newman_F f G T R) (U ∩ {z | z ≠ 0}) := by
    unfold newman_F
    exact (((hGdiff.continuousOn.mono 𝕔).sub
      (hgT.continuous.continuousOn.mono (𝓀 _))).mul
      (hexp.continuous.continuousOn.mono (𝓀 _))).mul
      (hk_cont.mono 𝕑)
  have hFGcont : ContinuousOn (newman_FG G T R) (U ∩ {z | z ≠ 0}) := by
    unfold newman_FG
    exact ((hGdiff.continuousOn.mono 𝕔).mul
      (hexp.continuous.continuousOn.mono (𝓀 _))).mul
      (hk_cont.mono 𝕑)
  have hFTcont : ContinuousOn (newman_FT f T R) {z | z ≠ 0} := by
    unfold newman_FT
    exact ((hgT.continuous.continuousOn).mul hexp.continuous.continuousOn).mul
      hk_cont
  -- `Φ` is differentiable on `U`; identify `Φ z / z` with `F z`.
  have hΦdiff : DifferentiableOn ℂ
      (fun z => (G z - newman_partial f T z) * 𝒦 (z * (T : ℂ)) *
        (1 + z ^ 2 / ((R : ℝ) : ℂ) ^ 2)) U :=
    ((hGdiff.sub hgT.differentiableOn).mul hexp.differentiableOn).mul
      hpoly.differentiableOn
  have hΦF : (fun z => (G z - newman_partial f T z) * 𝒦 (z * (T : ℂ)) *
        (1 + z ^ 2 / ((R : ℝ) : ℂ) ^ 2) / z)
      = newman_F f G T R := by
    funext z
    unfold newman_F newman_kernel
    rw [mul_div_assoc]
  have hΦ0 : (G 0 - newman_partial f T 0) * 𝒦 ((0 : ℂ) * (T : ℂ)) *
        (1 + (0 : ℂ) ^ 2 / ((R : ℝ) : ℂ) ^ 2)
      = G 0 - newman_partial f T 0 := by
    rw [zero_mul, 𝕝]
    simp
  have hN8 := newman_rect_cauchy_zero
    (fun z => (G z - newman_partial f T z) * 𝒦 (z * (T : ℂ)) *
      (1 + z ^ 2 / ((R : ℝ) : ℂ) ^ 2)) (-δ) R R
    (by linarith) hR0 hR0 U hUopen hΦdiff hmemU
  rw [hΦF, hΦ0] at hN8
  -- Segment membership.
  have hhor_seg : ∀ x s : ℝ, -δ ≤ x → x ≤ R → |s| = R →
      ((x : ℂ) + (s : ℂ) * 𝒡) ∈ U ∩ {z | z ≠ 0} := by
    intro x s h1 h2 hs
    have hre : ((x : ℂ) + (s : ℂ) * 𝒡).re = x := by simp
    have him : ((x : ℂ) + (s : ℂ) * 𝒡).im = s := by simp
    have hs0 : s ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hs
      linarith
    constructor
    · have e1 : -δ ≤ ((x : ℂ) + (s : ℂ) * 𝒡).re := by
        rw [hre]
        exact h1
      have e2 : ((x : ℂ) + (s : ℂ) * 𝒡).re ≤ R := by
        rw [hre]
        exact h2
      have e3 : |((x : ℂ) + (s : ℂ) * 𝒡).im| ≤ R := by
        rw [him, hs]
      exact hmemU _ e1 e2 e3
    · change ((x : ℂ) + (s : ℂ) * 𝒡) ≠ 0
      exact newman_hor_ne s hs0 x
  have hver_seg : ∀ y : ℝ, |y| ≤ R →
      (((-δ : ℝ) : ℂ) + (y : ℂ) * 𝒡) ∈ U ∩ {z | z ≠ 0} := by
    intro y hy
    have hre : (((-δ : ℝ) : ℂ) + (y : ℂ) * 𝒡).re = -δ := by simp
    have him : (((-δ : ℝ) : ℂ) + (y : ℂ) * 𝒡).im = y := by simp
    have hδ0 : (-δ : ℝ) ≠ 0 := ne_of_lt (by linarith)
    constructor
    · have e1 : -δ ≤ (((-δ : ℝ) : ℂ) + (y : ℂ) * 𝒡).re := by
        rw [hre]
      have e2 : (((-δ : ℝ) : ℂ) + (y : ℂ) * 𝒡).re ≤ R := by
        rw [hre]
        linarith
      have e3 : |(((-δ : ℝ) : ℂ) + (y : ℂ) * 𝒡).im| ≤ R := by
        rw [him]
        exact hy
      exact hmemU _ e1 e2 e3
    · change (((-δ : ℝ) : ℂ) + (y : ℂ) * 𝒡) ≠ 0
      exact newman_ver_ne (-δ) hδ0 y
  have hu_lo1 : ∀ t ∈ 𝓲 (-δ) (0 : ℝ), -δ ≤ t ∧ t ≤ R := by
    intro t ht
    rw [𝓜 hnegδ] at ht
    obtain ⟨h1, h2⟩ := 𝒾.mp ht
    exact ⟨h1, le_trans h2 hR0.le⟩
  have hu_lo2 : ∀ t ∈ 𝓲 (0 : ℝ) R, -δ ≤ t ∧ t ≤ R := by
    intro t ht
    rw [𝓜 hR0.le] at ht
    obtain ⟨h1, h2⟩ := 𝒾.mp ht
    exact ⟨le_trans hnegδ h1, h2⟩
  have hu_v : ∀ t ∈ 𝓲 (-R) R, |t| ≤ R := by
    intro t ht
    rw [𝓜 (by linarith : -R ≤ R)] at ht
    obtain ⟨h1, h2⟩ := 𝒾.mp ht
    exact abs_le.mpr ⟨h1, h2⟩
  have habsRm : |(-R : ℝ)| = R := by rw [abs_neg, abs_of_pos hR0]
  have habsRp : |(R : ℝ)| = R := by rw [abs_of_pos hR0]
  -- Integrability battery.
  have intFlo1 : IntervalIntegrable
      (fun x => newman_F f G T R ((x : ℂ) + ((-R : ℝ) : ℂ) * 𝒡))
      volume (-δ) 0 :=
    newman_comp_line_integrable _ _ hFcont _ (newman_hor_cont _)
      (-δ) 0 (fun t ht => by
        obtain ⟨h1, h2⟩ := hu_lo1 t ht
        exact hhor_seg t (-R) h1 h2 habsRm)
  have intFlo2 : IntervalIntegrable
      (fun x => newman_F f G T R ((x : ℂ) + ((-R : ℝ) : ℂ) * 𝒡))
      volume 0 R :=
    newman_comp_line_integrable _ _ hFcont _ (newman_hor_cont _)
      0 R (fun t ht => by
        obtain ⟨h1, h2⟩ := hu_lo2 t ht
        exact hhor_seg t (-R) h1 h2 habsRm)
  have intFhi1 : IntervalIntegrable
      (fun x => newman_F f G T R ((x : ℂ) + ((R : ℝ) : ℂ) * 𝒡))
      volume (-δ) 0 :=
    newman_comp_line_integrable _ _ hFcont _ (newman_hor_cont _)
      (-δ) 0 (fun t ht => by
        obtain ⟨h1, h2⟩ := hu_lo1 t ht
        exact hhor_seg t R h1 h2 habsRp)
  have intFhi2 : IntervalIntegrable
      (fun x => newman_F f G T R ((x : ℂ) + ((R : ℝ) : ℂ) * 𝒡))
      volume 0 R :=
    newman_comp_line_integrable _ _ hFcont _ (newman_hor_cont _)
      0 R (fun t ht => by
        obtain ⟨h1, h2⟩ := hu_lo2 t ht
        exact hhor_seg t R h1 h2 habsRp)
  have intFGlo : IntervalIntegrable
      (fun x => newman_FG G T R ((x : ℂ) + ((-R : ℝ) : ℂ) * 𝒡))
      volume (-δ) 0 :=
    newman_comp_line_integrable _ _ hFGcont _ (newman_hor_cont _)
      (-δ) 0 (fun t ht => by
        obtain ⟨h1, h2⟩ := hu_lo1 t ht
        exact hhor_seg t (-R) h1 h2 habsRm)
  have intFGhi : IntervalIntegrable
      (fun x => newman_FG G T R ((x : ℂ) + ((R : ℝ) : ℂ) * 𝒡))
      volume (-δ) 0 :=
    newman_comp_line_integrable _ _ hFGcont _ (newman_hor_cont _)
      (-δ) 0 (fun t ht => by
        obtain ⟨h1, h2⟩ := hu_lo1 t ht
        exact hhor_seg t R h1 h2 habsRp)
  have intFGv : IntervalIntegrable
      (fun y => newman_FG G T R (((-δ : ℝ) : ℂ) + ((y : ℝ) : ℂ) * 𝒡))
      volume (-R) R :=
    newman_comp_line_integrable _ _ hFGcont _ (newman_ver_cont _)
      (-R) R (fun t ht => hver_seg t (hu_v t ht))
  have intFTlo : IntervalIntegrable
      (fun x => newman_FT f T R ((x : ℂ) + ((-R : ℝ) : ℂ) * 𝒡))
      volume (-δ) 0 :=
    newman_comp_line_integrable _ _ hFTcont _ (newman_hor_cont _)
      (-δ) 0 (fun t ht => by
        obtain ⟨h1, h2⟩ := hu_lo1 t ht
        exact (hhor_seg t (-R) h1 h2 habsRm).2)
  have intFThi : IntervalIntegrable
      (fun x => newman_FT f T R ((x : ℂ) + ((R : ℝ) : ℂ) * 𝒡))
      volume (-δ) 0 :=
    newman_comp_line_integrable _ _ hFTcont _ (newman_hor_cont _)
      (-δ) 0 (fun t ht => by
        obtain ⟨h1, h2⟩ := hu_lo1 t ht
        exact (hhor_seg t R h1 h2 habsRp).2)
  have intFTv : IntervalIntegrable
      (fun y => newman_FT f T R (((-δ : ℝ) : ℂ) + ((y : ℝ) : ℂ) * 𝒡))
      volume (-R) R :=
    newman_comp_line_integrable _ _ hFTcont _ (newman_ver_cont _)
      (-R) R (fun t ht => (hver_seg t (hu_v t ht)).2)
  -- Split the rectangle, then `F = F_G - F_T` on the left part.
  have hN9 := newman_rect_split (newman_F f G T R) δ R
    intFlo1 intFhi1 intFlo2 intFhi2
  rw [hN9] at hN8
  have hFsub : newman_F f G T R = newman_FG G T R - newman_FT f T R := by
    funext z
    change (G z - newman_partial f T z) * 𝒦 (z * ((T : ℝ) : ℂ)) * newman_kernel R z
      = (G z * 𝒦 (z * ((T : ℝ) : ℂ)) * newman_kernel R z
        - newman_partial f T z * 𝒦 (z * ((T : ℝ) : ℂ)) * newman_kernel R z)
    ring
  have hJL : newman_JL (newman_F f G T R) δ R
      = newman_JL (newman_FG G T R) δ R - newman_JL (newman_FT f T R) δ R := by
    unfold newman_JL
    simp only [hFsub, Pi.sub_apply]
    rw [intervalIntegral.integral_sub intFGlo intFTlo,
      intervalIntegral.integral_sub intFGhi intFThi,
      intervalIntegral.integral_sub intFGv intFTv,
      smul_sub]
    abel
  rw [hJL] at hN8
  -- Move the `g_T` piece out to `-R`.
  have hFTdiff : DifferentiableOn ℂ (newman_FT f T R) {z | z ≠ 0} := by
    unfold newman_FT
    exact (hgT.mul hexp).differentiableOn.mul hk
  have hN10 := newman_left_shift (newman_FT f T R) δ R hδ hδR hFTdiff
  rw [hN10] at hN8
  linear_combination -hN8

/-- Bound for the right part `J_R(F)`. -/
private lemma newman_right_part_bound (f : ℝ → ℂ) (B : ℝ)
    (hB : 0 ≤ B) (hbound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ B)
    (G : ℂ → ℂ)
    (hG : ∀ s : ℂ, 0 < s.re → HasLaplace f s (G s))
    (R T : ℝ) (hR : 0 < R) (hT : 0 ≤ T) :
    ‖newman_JR (newman_F f G T R) R‖ ≤ 10 * B / R := by
  have hR0 : R ≠ 0 := ne_of_gt hR
  -- Pointwise bound on the horizontal sides.
  have hhor : ∀ s : ℝ, s = R ∨ s = -R → ∀ x ∈ 𝕀 (0 : ℝ) R,
      ‖newman_F f G T R ((x : ℂ) + ((s : ℝ) : ℂ) * 𝒡)‖ ≤ 2 * B / R ^ 2 := by
    intro s hs x hx
    rw [𝔇 hR.le] at hx
    have hx0 : (0 : ℝ) < x := (𝓣.mp hx).1
    have hx0' : x ≠ 0 := ne_of_gt hx0
    set z : ℂ := (x : ℂ) + ((s : ℝ) : ℂ) * 𝒡 with hz
    have hre : z.re = x := by simp [hz]
    have hN5 := newman_tail_bound f B hbound G hG T hT z (by rw [hre]; exact hx0)
    rw [hre] at hN5
    have hN1 := newman_kernel_norm_horizontal R x hR s hs
    have hxabs : |x| = x := abs_of_pos hx0
    have hprod : B / x * (2 * |x| / R ^ 2) = 2 * B / R ^ 2 := by
      rw [hxabs]
      field_simp
    have hF : ‖newman_F f G T R z‖
        = ‖(G z - newman_partial f T z) * 𝒦 (z * (T : ℂ))‖
          * ‖newman_kernel R z‖ := by
      unfold newman_F
      rw [norm_mul]
    rw [hF]
    calc ‖(G z - newman_partial f T z) * 𝒦 (z * (T : ℂ))‖ * ‖newman_kernel R z‖
        ≤ (B / x) * (2 * |x| / R ^ 2) :=
          mul_le_mul hN5 hN1 (norm_nonneg _) (div_nonneg hB hx0.le)
      _ = 2 * B / R ^ 2 := hprod
  -- Pointwise bound on the right side.
  have hver : ∀ y ∈ 𝕀 (-R) R,
      ‖newman_F f G T R (((R : ℝ) : ℂ) + ((y : ℝ) : ℂ) * 𝒡)‖
        ≤ 3 * B / R ^ 2 := by
    intro y hy
    rw [𝔇 (by linarith : -R ≤ R)] at hy
    have hyR : |y| ≤ R := abs_le.mpr ⟨(𝓣.mp hy).1.le, (𝓣.mp hy).2⟩
    set z : ℂ := ((R : ℝ) : ℂ) + ((y : ℝ) : ℂ) * 𝒡 with hz
    have hre : z.re = R := by simp [hz]
    have hN5 := newman_tail_bound f B hbound G hG T hT z (by rw [hre]; exact hR)
    rw [hre] at hN5
    have hlo : R ≤ ‖z‖ := by
      calc R = |R| := (abs_of_pos hR).symm
        _ = |z.re| := by rw [hre]
        _ ≤ ‖z‖ := 𝓸 z
    have hhi : ‖z‖ ≤ 2 * R := by
      calc ‖z‖ ≤ ‖((R : ℝ) : ℂ)‖ + ‖((y : ℝ) : ℂ) * 𝒡‖ :=
            norm_add_le _ _
        _ = |R| + |y| := by
            simp only [norm_mul, 𝓁, 𝒯, 𝓷,
              mul_one]
        _ ≤ R + R := by
            rw [abs_of_pos hR]
            exact add_le_add le_rfl hyR
        _ = 2 * R := by ring
    have hN2 := newman_kernel_norm_vertical R hR z hlo hhi
    have hprod : B / R * (3 / R) = 3 * B / R ^ 2 := by
      field_simp
    have hF : ‖newman_F f G T R z‖
        = ‖(G z - newman_partial f T z) * 𝒦 (z * (T : ℂ))‖
          * ‖newman_kernel R z‖ := by
      unfold newman_F
      rw [norm_mul]
    rw [hF]
    calc ‖(G z - newman_partial f T z) * 𝒦 (z * (T : ℂ))‖ * ‖newman_kernel R z‖
        ≤ (B / R) * (3 / R) :=
          mul_le_mul hN5 hN2 (norm_nonneg _) (div_nonneg hB hR.le)
      _ = 3 * B / R ^ 2 := hprod
  -- The three integral bounds.
  have hlo_int : ‖∫ x : ℝ in (0 : ℝ)..R,
        newman_F f G T R ((x : ℂ) + (((-R : ℝ)) : ℂ) * 𝒡)‖ ≤ 2 * B / R := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (hhor (-R) (Or.inr rfl))
    rw [sub_zero, abs_of_pos hR] at h
    have hfin : 2 * B / R ^ 2 * R = 2 * B / R := by
      field_simp
    rwa [hfin] at h
  have hhi_int : ‖∫ x : ℝ in (0 : ℝ)..R,
        newman_F f G T R ((x : ℂ) + (((R : ℝ)) : ℂ) * 𝒡)‖ ≤ 2 * B / R := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (hhor R (Or.inl rfl))
    rw [sub_zero, abs_of_pos hR] at h
    have hfin : 2 * B / R ^ 2 * R = 2 * B / R := by
      field_simp
    rwa [hfin] at h
  have hv_int : ‖∫ y : ℝ in (-R)..R,
        newman_F f G T R ((((R : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * 𝒡)‖
        ≤ 6 * B / R := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hver
    have hlen : |R - -R| = 2 * R := by
      rw [show (R - -R : ℝ) = 2 * R from by ring]
      exact abs_of_pos (by positivity)
    rw [hlen] at h
    have hfin : 3 * B / R ^ 2 * (2 * R) = 6 * B / R := by
      field_simp
      ring
    rwa [hfin] at h
  -- Assembly.
  have hJR : newman_JR (newman_F f G T R) R
      = (∫ x : ℝ in (0 : ℝ)..R,
          newman_F f G T R ((x : ℂ) + (((-R : ℝ)) : ℂ) * 𝒡))
        - (∫ x : ℝ in (0 : ℝ)..R,
          newman_F f G T R ((x : ℂ) + (((R : ℝ)) : ℂ) * 𝒡))
        + 𝒡 • (∫ y : ℝ in (-R)..R,
          newman_F f G T R ((((R : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * 𝒡)) := rfl
  have hsmul : ∀ X : ℂ, ‖𝒡 • X‖ = ‖X‖ := fun X => by
    rw [norm_smul, 𝓷, one_mul]
  rw [hJR]
  calc ‖(∫ x : ℝ in (0 : ℝ)..R,
            newman_F f G T R ((x : ℂ) + (((-R : ℝ)) : ℂ) * 𝒡))
          - (∫ x : ℝ in (0 : ℝ)..R,
            newman_F f G T R ((x : ℂ) + (((R : ℝ)) : ℂ) * 𝒡))
          + 𝒡 • (∫ y : ℝ in (-R)..R,
            newman_F f G T R ((((R : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * 𝒡))‖
        ≤ ‖(∫ x : ℝ in (0 : ℝ)..R,
            newman_F f G T R ((x : ℂ) + (((-R : ℝ)) : ℂ) * 𝒡))
          - (∫ x : ℝ in (0 : ℝ)..R,
            newman_F f G T R ((x : ℂ) + (((R : ℝ)) : ℂ) * 𝒡))‖
          + ‖𝒡 • (∫ y : ℝ in (-R)..R,
            newman_F f G T R ((((R : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * 𝒡))‖ :=
          norm_add_le _ _
      _ ≤ ((2 * B / R) + (2 * B / R)) + (6 * B / R) := by
          rw [hsmul]
          exact (add_le_add (norm_sub_le _ _) le_rfl).trans
            (add_le_add (add_le_add hlo_int hhi_int) hv_int)
      _ = 10 * B / R := by ring

/-- Bound for the far-left part `J_F(F_T)`. -/
private lemma newman_far_left_bound (f : ℝ → ℂ) (B : ℝ)
    (hB : 0 ≤ B) (hbound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ B)
    (R T : ℝ) (hR : 0 < R) (hT : 0 ≤ T) :
    ‖newman_JF (newman_FT f T R) R‖ ≤ 10 * B / R := by
  have hR0 : R ≠ 0 := ne_of_gt hR
  have hC : (0 : ℝ) ≤ 2 * B / R ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) hB) (sq_nonneg R)
  -- Pointwise bound on the horizontal sides; the endpoint `x = 0` uses
  -- `k_R(±R·I) = 0` since it is not covered by N6.
  have hhor : ∀ s : ℝ, s = R ∨ s = -R → ∀ x ∈ 𝕀 (-R) 0,
      ‖newman_FT f T R ((x : ℂ) + ((s : ℝ) : ℂ) * 𝒡)‖ ≤ 2 * B / R ^ 2 := by
    intro s hs x hx
    rw [𝔇 (by linarith : -R ≤ (0 : ℝ))] at hx
    obtain ⟨hxlo, hxhi⟩ := 𝓣.mp hx
    set z : ℂ := (x : ℂ) + ((s : ℝ) : ℂ) * 𝒡 with hz
    have hre : z.re = x := by simp [hz]
    have hF : ‖newman_FT f T R z‖
        = ‖newman_partial f T z * 𝒦 (z * (T           : ℂ))‖
          * ‖newman_kernel R z‖ := by
      unfold newman_FT
      rw [norm_mul]
    have hN1 := newman_kernel_norm_horizontal R x hR s hs
    by_cases hx0 : x = 0
    · subst hx0
      rw [abs_zero] at hN1
      have hk0 : ‖newman_kernel R z‖ = 0 := by
        have hle : ‖newman_kernel R z‖ ≤ 2 * 0 / R ^ 2 := hN1
        rw [show (2 : ℝ) * 0 / R ^ 2 = 0 from by ring] at hle
        exact le_antisymm hle (norm_nonneg _)
      rw [hF, hk0, mul_zero]
      exact hC
    · have hxneg : x < 0 := lt_of_le_of_ne hxhi hx0
      have hx0' : x ≠ 0 := ne_of_lt hxneg
      have hN6 := newman_partial_bound_left f B hB hbound T hT z
        (by rw [hre]; exact hxneg)
      rw [hre] at hN6
      have hxabs : |x| = -x := abs_of_neg hxneg
      have hprod : B / -x * (2 * |x| / R ^ 2) = 2 * B / R ^ 2 := by
        rw [hxabs]
        field_simp
      rw [hF]
      calc ‖newman_partial f T z * 𝒦 (z * (T : ℂ))‖ * ‖newman_kernel R z‖
          ≤ (B / -x) * (2 * |x| / R ^ 2) :=
            mul_le_mul hN6 hN1 (norm_nonneg _) (div_nonneg hB (neg_nonneg.mpr hxneg.le))
        _ = 2 * B / R ^ 2 := hprod
  -- Pointwise bound on the left side.
  have hver : ∀ y ∈ 𝕀 (-R) R,
      ‖newman_FT f T R ((((-R : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * 𝒡)‖
        ≤ 3 * B / R ^ 2 := by
    intro y hy
    rw [𝔇 (by linarith : -R ≤ R)] at hy
    have hyR : |y| ≤ R := abs_le.mpr ⟨(𝓣.mp hy).1.le, (𝓣.mp hy).2⟩
    set z : ℂ := (((-R : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * 𝒡 with hz
    have hre : z.re = -R := by simp [hz]
    have hnegR : z.re < 0 := by rw [hre]; linarith
    have hN6 := newman_partial_bound_left f B hB hbound T hT z hnegR
    have hRneg : -z.re = R := by rw [hre]; ring
    rw [hRneg] at hN6
    have hlo : R ≤ ‖z‖ := by
      calc R = |R| := (abs_of_pos hR).symm
        _ = |(-R : ℝ)| := by rw [abs_neg, abs_of_pos hR]
        _ = |z.re| := by rw [hre]
        _ ≤ ‖z‖ := 𝓸 z
    have hhi : ‖z‖ ≤ 2 * R := by
      calc ‖z‖ ≤ ‖(((-R : ℝ)) : ℂ)‖ + ‖((y : ℝ) : ℂ) * 𝒡‖ :=
            norm_add_le _ _
        _ = |(-R : ℝ)| + |y| := by
            simp only [norm_mul, 𝓁, 𝒯, 𝓷,
              mul_one]
        _ ≤ R + R := by
            rw [abs_neg, abs_of_pos hR]
            exact add_le_add le_rfl hyR
        _ = 2 * R := by ring
    have hN2 := newman_kernel_norm_vertical R hR z hlo hhi
    have hprod : B / R * (3 / R) = 3 * B / R ^ 2 := by
      field_simp
    have hF : ‖newman_FT f T R z‖
        = ‖newman_partial f T z * 𝒦 (z * (T : ℂ))‖
          * ‖newman_kernel R z‖ := by
      unfold newman_FT
      rw [norm_mul]
    rw [hF]
    calc ‖newman_partial f T z * 𝒦 (z * (T : ℂ))‖ * ‖newman_kernel R z‖
        ≤ (B / R) * (3 / R) :=
          mul_le_mul hN6 hN2 (norm_nonneg _) (div_nonneg hB hR.le)
      _ = 3 * B / R ^ 2 := hprod
  -- The three integral bounds.
  have hlo_int : ‖∫ x : ℝ in (-R)..(0 : ℝ),
        newman_FT f T R ((x : ℂ) + (((-R : ℝ)) : ℂ) * 𝒡)‖ ≤ 2 * B / R := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (hhor (-R) (Or.inr rfl))
    have hlen : |(0 : ℝ) - -R| = R := by
      have hrr : ((0 : ℝ) - -R) = R := by ring
      rw [hrr]
      exact abs_of_pos hR
    rw [hlen] at h
    have hfin : 2 * B / R ^ 2 * R = 2 * B / R := by
      field_simp
    rwa [hfin] at h
  have hhi_int : ‖∫ x : ℝ in (-R)..(0 : ℝ),
        newman_FT f T R ((x : ℂ) + (((R : ℝ)) : ℂ) * 𝒡)‖ ≤ 2 * B / R := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (hhor R (Or.inl rfl))
    have hlen : |(0 : ℝ) - -R| = R := by
      have hrr : ((0 : ℝ) - -R) = R := by ring
      rw [hrr]
      exact abs_of_pos hR
    rw [hlen] at h
    have hfin : 2 * B / R ^ 2 * R = 2 * B / R := by
      field_simp
    rwa [hfin] at h
  have hv_int : ‖∫ y : ℝ in (-R)..R,
        newman_FT f T R ((((-R : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * 𝒡)‖
        ≤ 6 * B / R := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hver
    have hlen : |R - -R| = 2 * R := by
      rw [show (R - -R : ℝ) = 2 * R from by ring]
      exact abs_of_pos (by positivity)
    rw [hlen] at h
    have hfin : 3 * B / R ^ 2 * (2 * R) = 6 * B / R := by
      field_simp
      ring
    rwa [hfin] at h
  -- Assembly.
  have hJF : newman_JF (newman_FT f T R) R
      = (∫ x : ℝ in (-R)..(0 : ℝ),
          newman_FT f T R ((x : ℂ) + (((-R : ℝ)) : ℂ) * 𝒡))
        - (∫ x : ℝ in (-R)..(0 : ℝ),
          newman_FT f T R ((x : ℂ) + (((R : ℝ)) : ℂ) * 𝒡))
        - 𝒡 • (∫ y : ℝ in (-R)..R,
          newman_FT f T R ((((-R : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * 𝒡)) := rfl
  have hsmul : ∀ X : ℂ, ‖𝒡 • X‖ = ‖X‖ := fun X => by
    rw [norm_smul, 𝓷, one_mul]
  rw [hJF]
  calc ‖(∫ x : ℝ in (-R)..(0 : ℝ),
            newman_FT f T R ((x : ℂ) + (((-R : ℝ)) : ℂ) * 𝒡))
          - (∫ x : ℝ in (-R)..(0 : ℝ),
            newman_FT f T R ((x : ℂ) + (((R : ℝ)) : ℂ) * 𝒡))
          - 𝒡 • (∫ y : ℝ in (-R)..R,
            newman_FT f T R ((((-R : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * 𝒡))‖
        ≤ ‖(∫ x : ℝ in (-R)..(0 : ℝ),
            newman_FT f T R ((x : ℂ) + (((-R : ℝ)) : ℂ) * 𝒡))
          - (∫ x : ℝ in (-R)..(0 : ℝ),
            newman_FT f T R ((x : ℂ) + (((R : ℝ)) : ℂ) * 𝒡))‖
          + ‖𝒡 • (∫ y : ℝ in (-R)..R,
            newman_FT f T R ((((-R : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * 𝒡))‖ :=
          norm_sub_le _ _
      _ ≤ ((2 * B / R) + (2 * B / R)) + (6 * B / R) := by
          rw [hsmul]
          exact (add_le_add (norm_sub_le _ _) le_rfl).trans
            (add_le_add (add_le_add hlo_int hhi_int) hv_int)
      _ = 10 * B / R := by ring

/-- Auxiliary: the `J_L(F_G)` estimate for fixed `T`, given a uniform
bound `M` for `‖G * k_R‖` on the three short segments. -/
private lemma newman_JL_FG_bound_aux (G : ℂ → ℂ) (R δ M T : ℝ)
    (hδ : 0 < δ) (hδR : δ < R) (hT : 0 < T) (hM0 : 0 ≤ M)
    (hseg1 : ∀ x ∈ Set.Icc (-δ) 0,
      ‖G (((x : ℝ) : ℂ) + (((-R : ℝ)) : ℂ) * 𝒡)
        * newman_kernel R (((x : ℝ) : ℂ) + (((-R : ℝ)) : ℂ) * 𝒡)‖ ≤ M)
    (hseg2 : ∀ x ∈ Set.Icc (-δ) 0,
      ‖G (((x : ℝ) : ℂ) + (((R : ℝ)) : ℂ) * 𝒡)
        * newman_kernel R (((x : ℝ) : ℂ) + (((R : ℝ)) : ℂ) * 𝒡)‖ ≤ M)
    (hseg3 : ∀ y ∈ Set.Icc (-R) R,
      ‖G ((((-δ : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * 𝒡)
        * newman_kernel R ((((-δ : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * 𝒡)‖ ≤ M) :
    ‖newman_JL (newman_FG G T R) δ R‖
      ≤ 2 * M / T + 2 * R * M * 𝒠 (-δ * T) := by
  have hR : (0 : ℝ) < R := lt_trans hδ hδR
  have hnegδ : -δ ≤ (0 : ℝ) := neg_nonpos.mpr hδ.le
  have hRle : -R ≤ R := by linarith
  -- Norm of `F_G` in terms of `‖G * k_R‖`.
  have hFGnorm : ∀ z : ℂ, ‖newman_FG G T R z‖
      = ‖G z * newman_kernel R z‖ * 𝒠 (z.re * T) := by
    intro z
    have e1 : ‖𝒦 (z * ((T : ℝ) : ℂ))‖ = 𝒠 (z.re * T) := by
      rw [𝓏]
      congr 1
      simp [𝒰, 𝒪, 𝒨]
    simp only [newman_FG, norm_mul, e1]
    ring
  -- The exponential majorant is interval-integrable.
  have hg_cont : Continuous (fun x : ℝ => M * 𝒠 (T * x)) :=
    continuous_const.mul
      (𝓯.comp (continuous_const.mul continuous_id'))
  have hg_int : IntervalIntegrable (fun x : ℝ => M * 𝒠 (T * x))
      volume (-δ) 0 :=
    hg_cont.intervalIntegrable _ _
  -- Exact value of the majorant integral.
  have hval : (∫ x : ℝ in (-δ)..(0 : ℝ), M * 𝒠 (T * x))
      = M * (T⁻¹ * (1 - 𝒠 (T * -δ))) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left _ hT.ne', smul_eq_mul]
    simp only [mul_zero, integral_exp, 𝓡]
  have hTδ : T * -δ = -δ * T := by ring
  have hfin : M * (T⁻¹ * (1 - 𝒠 (-δ * T))) ≤ M / T := by
    have h1 : T⁻¹ * (1 - 𝒠 (-δ * T)) ≤ T⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left (sub_le_self 1 (𝒴 _))
        (inv_nonneg.mpr hT.le)
    rw [mul_one] at h1
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left h1 hM0
  -- Estimate on one horizontal side.
  have hside : ∀ s : ℝ, s = R ∨ s = -R →
      (∀ x ∈ Set.Icc (-δ) 0,
        ‖G (((x : ℝ) : ℂ) + ((s : ℝ) : ℂ) * 𝒡)
          * newman_kernel R (((x : ℝ) : ℂ) + ((s : ℝ) : ℂ) * 𝒡)‖ ≤ M) →
      ‖∫ x : ℝ in (-δ)..(0 : ℝ),
        newman_FG G T R (((x : ℝ) : ℂ) + ((s : ℝ) : ℂ) * 𝒡)‖ ≤ M / T := by
    intro s hs hseg
    have hpt : ∀ᵐ x : ℝ ∂volume, x ∈ Set.Ioc (-δ) 0 →
        ‖newman_FG G T R (((x : ℝ) : ℂ) + ((s : ℝ) : ℂ) * 𝒡)‖
          ≤ M * 𝒠 (T * x) := by
      apply ae_of_all
      intro x hx
      have hxI : x ∈ Set.Icc (-δ) 0 := 𝔕 hx
      have hre : ((((x : ℝ) : ℂ) + ((s : ℝ) : ℂ) * 𝒡)).re = x := by simp
      have h1 : ‖G (((x : ℝ) : ℂ) + ((s : ℝ) : ℂ) * 𝒡)
          * newman_kernel R (((x : ℝ) : ℂ) + ((s : ℝ) : ℂ) * 𝒡)‖ ≤ M :=
        hseg x hxI
      rw [hFGnorm, hre, mul_comm x T]
      exact mul_le_mul_of_nonneg_right h1 (𝒴 _)
    have h := intervalIntegral.norm_integral_le_of_norm_le hnegδ hpt hg_int
    rw [hval, hTδ] at h
    exact le_trans h hfin
  -- Estimate on the left side.
  have hleft : ‖∫ y : ℝ in (-R)..R,
        newman_FG G T R ((((-δ : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * 𝒡)‖
        ≤ 2 * R * M * 𝒠 (-δ * T) := by
    have hpt : ∀ y ∈ 𝕀 (-R) R,
        ‖newman_FG G T R ((((-δ : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * 𝒡)‖
          ≤ M * 𝒠 (-δ * T) := by
      intro y hy
      rw [𝔇 hRle] at hy
      have hyI : y ∈ Set.Icc (-R) R := 𝔕 hy
      have hre : (((((-δ : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * 𝒡)).re = -δ := by
        simp
      have h1 : ‖G ((((-δ : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * 𝒡)
          * newman_kernel R ((((-δ : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * 𝒡)‖ ≤ M :=
        hseg3 y hyI
      rw [hFGnorm, hre]
      exact mul_le_mul_of_nonneg_right h1 (𝒴 _)
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |R - -R| = 2 * R := by
      rw [show (R - -R : ℝ) = 2 * R from by ring]
      exact abs_of_pos (by positivity)
    rw [hlen] at h
    calc ‖∫ y : ℝ in (-R)..R,
            newman_FG G T R ((((-δ : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * 𝒡)‖
          ≤ M * 𝒠 (-δ * T) * (2 * R) := h
        _ = 2 * R * M * 𝒠 (-δ * T) := by ring
  -- Assembly.
  have hJL : newman_JL (newman_FG G T R) δ R
      = (∫ x : ℝ in (-δ)..(0 : ℝ),
          newman_FG G T R (((x : ℝ) : ℂ) + (((-R : ℝ)) : ℂ) * 𝒡))
        - (∫ x : ℝ in (-δ)..(0 : ℝ),
          newman_FG G T R (((x : ℝ) : ℂ) + (((R : ℝ)) : ℂ) * 𝒡))
        - 𝒡 • (∫ y : ℝ in (-R)..R,
          newman_FG G T R ((((-δ : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * 𝒡)) := rfl
  have hsmul : ∀ X : ℂ, ‖𝒡 • X‖ = ‖X‖ := fun X => by
    rw [norm_smul, 𝓷, one_mul]
  rw [hJL]
  calc ‖(∫ x : ℝ in (-δ)..(0 : ℝ),
            newman_FG G T R (((x : ℝ) : ℂ) + (((-R : ℝ)) : ℂ) * 𝒡))
          - (∫ x : ℝ in (-δ)..(0 : ℝ),
            newman_FG G T R (((x : ℝ) : ℂ) + (((R : ℝ)) : ℂ) * 𝒡))
          - 𝒡 • (∫ y : ℝ in (-R)..R,
            newman_FG G T R ((((-δ : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * 𝒡))‖
        ≤ ‖(∫ x : ℝ in (-δ)..(0 : ℝ),
            newman_FG G T R (((x : ℝ) : ℂ) + (((-R : ℝ)) : ℂ) * 𝒡))
          - (∫ x : ℝ in (-δ)..(0 : ℝ),
            newman_FG G T R (((x : ℝ) : ℂ) + (((R : ℝ)) : ℂ) * 𝒡))‖
          + ‖𝒡 • (∫ y : ℝ in (-R)..R,
            newman_FG G T R ((((-δ : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * 𝒡))‖ :=
          norm_sub_le _ _
      _ ≤ (M / T + M / T) + (2 * R * M * 𝒠 (-δ * T)) := by
          rw [hsmul]
          exact (add_le_add (norm_sub_le _ _) le_rfl).trans
            (add_le_add
              (add_le_add (hside (-R) (Or.inr rfl) hseg1)
                (hside R (Or.inl rfl) hseg2))
              hleft)
      _ = 2 * M / T + 2 * R * M * 𝒠 (-δ * T) := by ring

/-- The uniform bound `M` for the left part, from compactness. -/
private lemma newman_left_part_bound (G : ℂ → ℂ) (R δ : ℝ) (hδ : 0 < δ) (hδR : δ < R)
    (hmem : ∀ z : ℂ, -δ ≤ z.re → z.re ≤ R → |z.im| ≤ R → AnalyticAt ℂ G z) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ T : ℝ, 0 < T →
      ‖newman_JL (newman_FG G T R) δ R‖
        ≤ 2 * M / T + 2 * R * M * 𝒠 (-δ * T) := by
  have hR : (0 : ℝ) < R := lt_trans hδ hδR
  have hRne : (-R : ℝ) ≠ 0 := neg_ne_zero.mpr hR.ne'
  have hδne : (-δ : ℝ) ≠ 0 := ne_of_lt (by linarith : -δ < 0)
  have habsRm : |(-R : ℝ)| = R := by rw [abs_neg, abs_of_pos hR]
  have habsRp : |(R : ℝ)| = R := abs_of_pos hR
  -- `G` is continuous on its analyticity set; `k_R` is continuous off `0`.
  have hGcont : ContinuousOn G {z | AnalyticAt ℂ G z} := by
    intro z hz
    exact hz.continuousAt.continuousWithinAt
  have hR2ne : ((R : ℝ) : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (by exact_mod_cast hR.ne')
  have hk : DifferentiableOn ℂ (newman_kernel R) {z | z ≠ 0} := by
    unfold newman_kernel
    apply DifferentiableOn.div
    · exact (Differentiable.add (differentiable_const _)
        ((differentiable_id.pow 2).div (differentiable_const _)
          (fun _ => hR2ne))).differentiableOn
    · exact differentiable_id.differentiableOn
    · intro z hz
      exact hz
  have hk_cont : ContinuousOn (newman_kernel R) {z | z ≠ 0} := hk.continuousOn
  -- The three segments land in the analyticity set.
  have hsegU : ∀ x ∈ Set.Icc (-δ) 0, ∀ s : ℝ, |s| = R →
      (((x : ℝ) : ℂ) + ((s : ℝ) : ℂ) * 𝒡) ∈ {z | AnalyticAt ℂ G z} := by
    intro x hx s hs
    obtain ⟨hx1, hx2⟩ := 𝒾.mp hx
    have hre : ((((x : ℝ) : ℂ) + ((s : ℝ) : ℂ) * 𝒡)).re = x := by simp
    have him : ((((x : ℝ) : ℂ) + ((s : ℝ) : ℂ) * 𝒡)).im = s := by simp
    have e1 : -δ ≤ ((((x : ℝ) : ℂ) + ((s : ℝ) : ℂ) * 𝒡)).re := by
      rw [hre]; exact hx1
    have e2 : ((((x : ℝ) : ℂ) + ((s : ℝ) : ℂ) * 𝒡)).re ≤ R := by
      rw [hre]; exact le_trans hx2 hR.le
    have e3 : |((((x : ℝ) : ℂ) + ((s : ℝ) : ℂ) * 𝒡)).im| ≤ R := by
      rw [him, hs]
    exact hmem _ e1 e2 e3
  have hvsegU : ∀ y ∈ Set.Icc (-R) R,
      ((((-δ : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * 𝒡)
        ∈ {z | AnalyticAt ℂ G z} := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := 𝒾.mp hy
    have hre : (((((-δ : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * 𝒡)).re = -δ := by simp
    have him : (((((-δ : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * 𝒡)).im = y := by simp
    have e1 : -δ ≤ (((((-δ : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * 𝒡)).re := by
      rw [hre]
    have e2 : (((((-δ : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * 𝒡)).re ≤ R := by
      rw [hre]; linarith
    have e3 : |(((((-δ : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * 𝒡)).im| ≤ R := by
      rw [him]; exact abs_le.mpr ⟨hy1, hy2⟩
    exact hmem _ e1 e2 e3
  -- Continuity of `G * k_R` along the three segments.
  have hc1 : ContinuousOn (fun x : ℝ =>
      G (((x : ℝ) : ℂ) + (((-R : ℝ)) : ℂ) * 𝒡)
        * newman_kernel R (((x : ℝ) : ℂ) + (((-R : ℝ)) : ℂ) * 𝒡))
      (Set.Icc (-δ) 0) := by
    exact ((hGcont.comp ((newman_hor_cont (-R)).continuousOn.mono (𝓀 _))
      (fun x hx => hsegU x hx (-R) habsRm)).mul
      (hk_cont.comp ((newman_hor_cont (-R)).continuousOn.mono (𝓀 _))
        (fun x _ => newman_hor_ne (-R) hRne x)))
  have hc2 : ContinuousOn (fun x : ℝ =>
      G (((x : ℝ) : ℂ) + (((R : ℝ)) : ℂ) * 𝒡)
        * newman_kernel R (((x : ℝ) : ℂ) + (((R : ℝ)) : ℂ) * 𝒡))
      (Set.Icc (-δ) 0) := by
    exact ((hGcont.comp ((newman_hor_cont R).continuousOn.mono (𝓀 _))
      (fun x hx => hsegU x hx R habsRp)).mul
      (hk_cont.comp ((newman_hor_cont R).continuousOn.mono (𝓀 _))
        (fun x _ => newman_hor_ne R hR.ne' x)))
  have hc3 : ContinuousOn (fun y : ℝ =>
      G ((((-δ : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * 𝒡)
        * newman_kernel R ((((-δ : ℝ)) : ℂ) + ((y : ℝ) : ℂ) * 𝒡))
      (Set.Icc (-R) R) := by
    exact ((hGcont.comp ((newman_ver_cont (-δ)).continuousOn.mono (𝓀 _))
      (fun y hy => hvsegU y hy)).mul
      (hk_cont.comp ((newman_ver_cont (-δ)).continuousOn.mono (𝓀 _))
        (fun y _ => newman_ver_ne (-δ) hδne y)))
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc1
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2
  obtain ⟨C₃, hC₃⟩ := isCompact_Icc.exists_bound_of_continuousOn hc3
  have hM0 : (0 : ℝ) ≤ max C₁ (max C₂ (max C₃ 0)) := by
    have e1 : (0 : ℝ) ≤ max C₃ 0 := le_max_right _ _
    have e2 : max C₃ (0 : ℝ) ≤ max C₂ (max C₃ 0) := le_max_right _ _
    have e3 : max C₂ (max C₃ (0 : ℝ)) ≤ max C₁ (max C₂ (max C₃ 0)) :=
      le_max_right _ _
    exact le_trans e1 (le_trans e2 e3)
  have hC₁M : C₁ ≤ max C₁ (max C₂ (max C₃ 0)) := le_max_left _ _
  have hC₂M : C₂ ≤ max C₁ (max C₂ (max C₃ 0)) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hC₃M : C₃ ≤ max C₁ (max C₂ (max C₃ 0)) :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨max C₁ (max C₂ (max C₃ 0)), hM0, fun T hT => ?_⟩
  exact newman_JL_FG_bound_aux G R δ _ T hδ hδR hT hM0
    (fun x hx => le_trans (hC₁ x hx) hC₁M)
    (fun x hx => le_trans (hC₂ x hx) hC₂M)
    (fun y hy => le_trans (hC₃ y hy) hC₃M)

/-- The Newman estimate. -/
private lemma newman_newman_estimate (f : ℝ → ℂ) (B : ℝ)
    (hfmeas : AEStronglyMeasurable f (𝒱.restrict (Set.Ioi 0)))
    (hB : 0 ≤ B) (hbound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ B)
    (G : ℂ → ℂ)
    (hG_analytic : AnalyticOnNhd ℂ G {s | 0 ≤ s.re})
    (hG : ∀ s : ℂ, 0 < s.re → HasLaplace f s (G s))
    (R : ℝ) (hR : 0 < R) :
    ∃ δ M : ℝ, 0 < δ ∧ δ < R ∧ 0 ≤ M ∧ ∀ T : ℝ, 0 < T →
      2 * Real.pi * ‖G 0 - newman_partial f T 0‖
        ≤ 20 * B / R + 2 * M / T + 2 * R * M * 𝒠 (-δ * T) := by
  obtain ⟨δ, hδ, hδR, hmem⟩ := newman_exists_delta G hG_analytic R hR
  obtain ⟨M, hM0, hM⟩ := newman_left_part_bound G R δ hδ hδR hmem
  refine ⟨δ, M, hδ, hδR, hM0, fun T hT => ?_⟩
  have hT0 : (0 : ℝ) ≤ T := hT.le
  have hN11 := newman_contour_identity f B hfmeas hB hbound G R δ T hδ hδR hT0 hmem
  have h12 := newman_right_part_bound f B hB hbound G hG R T hR hT0
  have h13 := newman_far_left_bound f B hB hbound R T hR hT0
  have h14 := hM T hT
  have h2 : ‖(2 : ℂ)‖ = 2 := RCLike.norm_two
  have hnorm : ‖2 * Real.pi * 𝒡 * (G 0 - newman_partial f T 0)‖
      = 2 * Real.pi * ‖G 0 - newman_partial f T 0‖ := by
    rw [norm_mul, norm_mul, norm_mul, h2, 𝓷, mul_one, 𝓁, 𝒯, abs_of_pos 𝕓]
  rw [← hnorm, hN11]
  calc ‖newman_JR (newman_F f G T R) R + newman_JL (newman_FG G T R) δ R
          - newman_JF (newman_FT f T R) R‖
        ≤ ‖newman_JR (newman_F f G T R) R‖ + ‖newman_JL (newman_FG G T R) δ R‖
          + ‖newman_JF (newman_FT f T R) R‖ := by
          exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (10 * B / R) + (2 * M / T + 2 * R * M * 𝒠 (-δ * T))
          + (10 * B / R) :=
          add_le_add (add_le_add h12 h14) h13
      _ = 20 * B / R + 2 * M / T + 2 * R * M * 𝒠 (-δ * T) := by ring

/-- Newman's Tauberian theorem: a bounded measurable function on the positive ray
whose Laplace transform extends analytically to the closed right half-plane has
convergent partial integrals tending to the value at zero. -/
theorem newman_tauberian (f : ℝ → ℂ) (B : ℝ)
    (hfmeas : AEStronglyMeasurable f (𝒱.restrict (Set.Ioi 0)))
    (hB : 0 ≤ B) (hbound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ B)
    (G : ℂ → ℂ)
    (hG_analytic : AnalyticOnNhd ℂ G {s | 0 ≤ s.re})
    (hG : ∀ s : ℂ, 0 < s.re → HasLaplace f s (G s)) :
    𝒥 (fun T : ℝ => ∫ t : ℝ in (0 : ℝ)..T, f t)
      𝒤 (𝓝 (G 0)) := by
  -- The partial transform at `0` is the ordinary integral.
  have hpart0 : ∀ T : ℝ, newman_partial f T 0 = ∫ t : ℝ in (0 : ℝ)..T, f t := by
    intro T
    have heq : (fun t : ℝ => 𝒦 (-(0 : ℂ) * (t : ℂ)) * f t) = f := by
      funext t
      simp only [neg_zero, zero_mul, 𝕝, one_mul]
    unfold newman_partial
    rw [heq]
  suffices hsuff : 𝒥 (fun T : ℝ => newman_partial f T 0)
      𝒤 (𝓝 (G 0)) by
    exact 𝕶 hpart0 hsuff
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hπε : (0 : ℝ) < Real.pi * ε := mul_pos 𝕓 hε
  -- Choice of `R` making `20 * B / R < π * ε`.
  set R : ℝ := max 1 (20 * B / (Real.pi * ε) + 1) with hR
  have hR0 : (0 : ℝ) < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hBR : 20 * B / R < Real.pi * ε := by
    have hRge : 20 * B / (Real.pi * ε) + 1 ≤ R := le_max_right _ _
    rw [div_lt_iff₀ hR0]
    have h1 : Real.pi * ε * (20 * B / (Real.pi * ε) + 1)
        = 20 * B + Real.pi * ε := by
      rw [mul_add, mul_div_cancel₀ _ hπε.ne', mul_one]
    have h2 : Real.pi * ε * (20 * B / (Real.pi * ε) + 1) ≤ Real.pi * ε * R :=
      mul_le_mul_of_nonneg_left hRge hπε.le
    linarith
  obtain ⟨δ, M, hδ, hδR, hM0, hest⟩ :=
    newman_newman_estimate f B hfmeas hB hbound G hG_analytic hG R hR0
  -- The `M`-terms tend to `0`.
  have hlim1 : 𝒥 (fun T : ℝ => 2 * M / T) 𝒤 (𝓝 0) := by
    have h : 𝒥 (fun T : ℝ => (2 * M) * T⁻¹) 𝒤
        (𝓝 ((2 * M) * 0)) :=
      tendsto_const_nhds.mul tendsto_inv_atTop_zero
    rw [mul_zero] at h
    have e : (fun T : ℝ => 2 * M / T) = fun T => (2 * M) * T⁻¹ :=
      funext fun T => div_eq_mul_inv _ _
    rw [e]
    exact h
  have hδT : 𝒥 (fun T : ℝ => δ * T) 𝒤 𝒤 := 𝕵 hδ tendsto_id
  have hexp0 : 𝒥 (fun T : ℝ => 𝒠 (-(δ * T))) 𝒤
      (𝓝 0) :=
    Ĕ.comp hδT
  have hlim2 : 𝒥 (fun T : ℝ => 2 * R * M * 𝒠 (-δ * T))
      𝒤 (𝓝 0) := by
    have h : 𝒥 (fun T : ℝ => (2 * R * M) * 𝒠 (-(δ * T)))
        𝒤 (𝓝 ((2 * R * M) * 0)) :=
      tendsto_const_nhds.mul hexp0
    rw [mul_zero] at h
    have e : (fun T : ℝ => 2 * R * M * 𝒠 (-δ * T))
        = fun T => (2 * R * M) * 𝒠 (-(δ * T)) := by
      funext T
      rw [neg_mul]
    rw [e]
    exact h
  have hlim : 𝒥
      (fun T : ℝ => 2 * M / T + 2 * R * M * 𝒠 (-δ * T))
      𝒤 (𝓝 (0 + 0)) :=
    hlim1.add hlim2
  rw [add_zero] at hlim
  have hev := hlim.eventually_lt_const hπε
  have hev0 : ∀ᶠ T : ℝ in 𝒤, 0 < T := 𝓃 0
  have hev2 := hev.and hev0
  rw [𝓳] at hev2
  obtain ⟨N', hN'⟩ := hev2
  refine ⟨max N' 1, fun T hT => ?_⟩
  have hTN : T ≥ N' := le_trans (le_max_left _ _) hT
  have hTpos : (0 : ℝ) < T :=
    lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hT)
  obtain ⟨hlt, -⟩ := hN' T hTN
  have hestT := hest T hTpos
  have h3 : 2 * Real.pi * ‖G 0 - newman_partial f T 0‖ < 2 * (Real.pi * ε) := by
    have h2 : 20 * B / R + (2 * M / T + 2 * R * M * 𝒠 (-δ * T))
        < 2 * (Real.pi * ε) := by
      linarith [hBR, hlt]
    linarith [hestT, h2]
  have h4 : ‖G 0 - newman_partial f T 0‖ < ε := by
    by_contra hcon
    push Not at hcon
    have hle : 2 * Real.pi * ε ≤ 2 * Real.pi * ‖G 0 - newman_partial f T 0‖ :=
      mul_le_mul_of_nonneg_left hcon (by linarith [𝕓])
    linarith [h3, hle]
  rw [dist_eq_norm, norm_sub_rev]
  exact h4
end
end

/- TauberianPort.MathlibExt.NumberTheory.PrimeCounting.WeakPNTArithmeticProgression -/
section
/-
Authors: Adam Kiezun, Muse Spark 1.3
-/

open Filter MeasureTheory Set Topology
open scoped Asymptotics

namespace Chebyshev

/-- Nonnegativity of the residue-class psi function. -/
private lemma wpa_psiResidueClass_nonneg {q : ℕ} (b : ZMod q) (x : ℝ) :
    0 ≤ psiResidueClass b x := by
  unfold psiResidueClass
  exact 𝓅 fun n _ => 𝒿 b n

/-- The residue-class psi function is bounded by the full psi function. -/
private lemma wpa_psiResidueClass_le_psi {q : ℕ} (b : ZMod q) (x : ℝ) :
    psiResidueClass b x ≤ psi x := by
  simp only [psiResidueClass, psi]
  exact 𝓆 fun n _ => 𝓮 b n

/-- Monotonicity of the residue-class psi function. -/
private lemma wpa_psiResidueClass_mono {q : ℕ} (b : ZMod q) :
    Monotone (psiResidueClass b) := by
  intro x y hxy
  simp only [psiResidueClass]
  apply 𝒺
  · exact 𝓼 (by rfl) (by gcongr)
  · intro n _ _
    exact 𝒿 b n

/-- Linear upper bound for the residue-class psi function. -/
private lemma wpa_psiResidueClass_le_mul_self {q : ℕ} (b : ZMod q) {x : ℝ}
    (hx : 0 ≤ x) :
    psiResidueClass b x ≤ (𝒝 4 + 4) * x :=
  le_trans (wpa_psiResidueClass_le_psi b x) (psi_le_const_mul_self hx)

/-- The residue-class psi function at a natural number is a sum over `Icc 1 n`. -/
private lemma wpa_psiResidueClass_natCast_eq {q : ℕ} (b : ZMod q) (n : ℕ) :
    psiResidueClass b (n : ℝ)
      = ∑ k ∈ 𝒳 1 n, 𝒞 b k := by
  simp only [psiResidueClass, Nat.floor_natCast,
    ← 𝔪]
  rfl

/-- `LFunctionTrivChar₁` does not vanish on `re s ≥ 1`. -/
private lemma wpa_LFunctionTrivChar₁_ne_zero {q : ℕ} [NeZero q] {s : ℂ}
    (hs : 1 ≤ s.re) :
    DirichletCharacter.LFunctionTrivChar₁ q s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hs1
  · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
  · unfold DirichletCharacter.LFunctionTrivChar₁
    rw [Function.update_of_ne hs1]
    exact mul_ne_zero (sub_ne_zero_of_ne hs1)
      (DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (.inr hs1) hs)

/-- Laplace transform of a partial-sum function in exponential time. -/
private lemma wpa_hasLaplace_partialSum_exp (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ n : ℕ, ∑ k ∈ 𝒳 1 n, f k ≤ C * (n : ℝ))
    (s : ℂ) (hs : 1 < s.re) :
    HasLaplace (fun t : ℝ => ((∑ k ∈ 𝒳 1 ⌊𝒠 t⌋₊, f k : ℝ) : ℂ))
      s (LSeries (fun n => (f n : ℂ)) s / s) := by
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, 𝓿] at hs
    norm_num at hs
  have hmono : Monotone (fun t : ℝ => ∑ k ∈ 𝒳 1 ⌊𝒠 t⌋₊, f k) := by
    intro t₁ t₂ h
    apply 𝒺
    · exact Ď le_rfl
        (𝔈 (𝔴.mpr h))
    · intro k _ _
      exact hf k
  have hb : ∀ t : ℝ, 0 ≤ t →
      ‖(((∑ k ∈ 𝒳 1 ⌊𝒠 t⌋₊, f k : ℝ)) : ℂ)‖
        ≤ C * 𝒠 (1 * t) := by
    intro t _
    rw [𝓁, 𝒯,
      abs_of_nonneg (𝓅 fun k _ => hf k)]
    calc (∑ k ∈ 𝒳 1 ⌊𝒠 t⌋₊, f k)
        ≤ C * (⌊𝒠 t⌋₊ : ℝ) := hbound _
      _ ≤ C * 𝒠 t := by
          apply mul_le_mul_of_nonneg_left _ hC
          exact 𝓎 (le_of_lt (𝒹 t))
      _ = C * 𝒠 (1 * t) := by rw [one_mul]
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ => ((∑ k ∈ 𝒳 1 ⌊𝒠 t⌋₊, f k : ℝ) : ℂ))
      (𝒱.restrict (Set.Ioi 0)) :=
    (𝒲.measurable.comp
      hmono.measurable).aestronglyMeasurable
  have hconv : LaplaceConvergent
      (fun t : ℝ => ((∑ k ∈ 𝒳 1 ⌊𝒠 t⌋₊, f k : ℝ) : ℂ)) s :=
    laplaceConvergent_of_norm_le_exp _ 1 C hmeas hC hb hs
  have hO : (fun n => ∑ k ∈ 𝒳 1 n, f k) =O[atTop]
      fun n => (n : ℝ) ^ (1 : ℝ) := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards with n
    rw [𝒯,
      abs_of_nonneg (𝓅 fun k _ => hf k), 𝒯,
      abs_of_nonneg (𝔮 (𝒵 n) _), 𝔋]
    exact hbound n
  have hL := LSeries_eq_mul_integral_of_nonneg f zero_le_one hs hO hf
  have hchange := 𝖀
    (fun y : ℝ => (∑ k ∈ 𝒳 1 ⌊y⌋₊, (f k : ℂ)) *
      ((y : ℝ) : ℂ) ^ (-(s + 1))) 0
  rw [𝓡] at hchange
  have hpt : ∀ u : ℝ, 𝒦 (-s * (u : ℂ))
        • ((((∑ k ∈ 𝒳 1 ⌊𝒠 u⌋₊, f k : ℝ))) : ℂ)
      = 𝒠 u •
        ((∑ k ∈ 𝒳 1 ⌊𝒠 u⌋₊, (f k : ℂ)) *
          (((𝒠 u : ℝ)) : ℂ) ^ (-(s + 1))) := by
    intro u
    have he : ((((𝒠 u : ℝ))) : ℂ) ≠ 0 := by
      exact_mod_cast 𝕤 u
    have hlog : 𝖐 ((((𝒠 u : ℝ))) : ℂ) = (u : ℂ) := by
      rw [← 𝖏 (le_of_lt (𝒹 u)), 𝓙]
    have hcpow : ((((𝒠 u : ℝ))) : ℂ) ^ (-(s + 1))
        = 𝒦 (-(s + 1) * (u : ℂ)) := by
      rw [𝖓 he, hlog]
      congr 1
      ring
    have hexp : ((((𝒠 u : ℝ))) : ℂ) = 𝒦 (u : ℂ) := 𝕒 u
    have e : 𝒦 (u : ℂ) * 𝒦 (-(s + 1) * (u : ℂ))
        = 𝒦 (-s * (u : ℂ)) := by
      rw [← 𝕡]
      congr 1
      ring
    rw [𝖉, RCLike.real_smul_eq_coe_mul, smul_eq_mul, hcpow,
      RCLike.ofReal_eq_complex_ofReal, hexp]
    linear_combination
      -(∑ k ∈ 𝒳 1 ⌊𝒠 u⌋₊, (f k : ℂ)) * e
  have hval : laplace
      (fun t : ℝ => ((∑ k ∈ 𝒳 1 ⌊𝒠 t⌋₊, f k : ℝ) : ℂ)) s
      = LSeries (fun n => (f n : ℂ)) s / s := by
    have hlap : laplace
          (fun t : ℝ => ((∑ k ∈ 𝒳 1 ⌊𝒠 t⌋₊, f k : ℝ) : ℂ)) s
        = ∫ u : ℝ in Set.Ioi 0, 𝒠 u •
          ((∑ k ∈ 𝒳 1 ⌊𝒠 u⌋₊, (f k : ℂ)) *
            (((𝒠 u : ℝ)) : ℂ) ^ (-(s + 1))) := by
      unfold laplace
      exact 𝓄 measurableSet_Ioi
        (fun u _ => hpt u)
    rw [hlap, hchange, hL, mul_div_cancel_left₀ _ hs0]
  exact ⟨hconv, hval⟩

/-- The residue-class auxiliary function is analytic on `re s ≥ 1`. -/
private lemma wpa_analyticOnNhd_LFunctionResidueClassAux {q : ℕ} [NeZero q]
    (b : ZMod q) :
    AnalyticOnNhd ℂ (𝒬 b)
      {s | 1 ≤ s.re} := by
  classical
  have hT : AnalyticOnNhd ℂ (DirichletCharacter.LFunctionTrivChar₁ q)
      𝖄 :=
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ q).differentiableOn.analyticOnNhd
      isOpen_univ
  have hT' : AnalyticOnNhd ℂ (DirichletCharacter.LFunctionTrivChar₁ q)
      {s | 1 ≤ s.re} := hT.mono (𝓀 _)
  have hTd : AnalyticOnNhd ℂ
      (deriv (DirichletCharacter.LFunctionTrivChar₁ q)) {s | 1 ≤ s.re} :=
    hT.deriv.mono (𝓀 _)
  have hdivT : AnalyticOnNhd ℂ
      (fun s => deriv (DirichletCharacter.LFunctionTrivChar₁ q) s /
        DirichletCharacter.LFunctionTrivChar₁ q s) {s | 1 ≤ s.re} :=
    hTd.div hT' (fun x hx => wpa_LFunctionTrivChar₁_ne_zero hx)
  have hnegT : AnalyticOnNhd ℂ
      (fun s => -(deriv (DirichletCharacter.LFunctionTrivChar₁ q) s /
        DirichletCharacter.LFunctionTrivChar₁ q s)) {s | 1 ≤ s.re} :=
    hdivT.neg
  have hsum : AnalyticOnNhd ℂ
      (∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ q)),
        fun s => ((χ b⁻¹ : ℂ) *
          deriv (DirichletCharacter.LFunction χ) s /
          DirichletCharacter.LFunction χ s))
      {s | 1 ≤ s.re} := by
    apply č _ _
    intro χ hχ
    have hne : χ ≠ 1 := by
      simpa only [Ā, 𝔗] using hχ
    have hL : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) 𝖄 :=
      (DirichletCharacter.differentiable_LFunction hne).differentiableOn.analyticOnNhd
        isOpen_univ
    have hL' : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
        {s | 1 ≤ s.re} := hL.mono (𝓀 _)
    have hLd : AnalyticOnNhd ℂ
        (deriv (DirichletCharacter.LFunction χ)) {s | 1 ≤ s.re} :=
      hL.deriv.mono (𝓀 _)
    have hdiv : AnalyticOnNhd ℂ
        (fun s => deriv (DirichletCharacter.LFunction χ) s /
          DirichletCharacter.LFunction χ s) {s | 1 ≤ s.re} :=
      hLd.div hL'
        (fun x hx =>
          DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hne) hx)
    have hmul : AnalyticOnNhd ℂ
        (fun s => (χ b⁻¹ : ℂ) *
          (deriv (DirichletCharacter.LFunction χ) s /
            DirichletCharacter.LFunction χ s)) {s | 1 ≤ s.re} :=
      analyticOnNhd_const.mul hdiv
    simpa only [mul_div_assoc] using hmul
  have hcomb : AnalyticOnNhd ℂ
      ((fun _ => (q.totient : ℂ)⁻¹) *
        ((-(fun s => deriv (DirichletCharacter.LFunctionTrivChar₁ q) s /
          DirichletCharacter.LFunctionTrivChar₁ q s)) -
        ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ q)),
          fun s => ((χ b⁻¹ : ℂ) *
            deriv (DirichletCharacter.LFunction χ) s /
            DirichletCharacter.LFunction χ s)))
      {s | 1 ≤ s.re} :=
    analyticOnNhd_const.mul (hnegT.sub hsum)
  have hEq : 𝒬 b =
      ((fun _ => (q.totient : ℂ)⁻¹) *
        ((-(fun s => deriv (DirichletCharacter.LFunctionTrivChar₁ q) s /
          DirichletCharacter.LFunctionTrivChar₁ q s)) -
        ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ q)),
          fun s => ((χ b⁻¹ : ℂ) *
            deriv (DirichletCharacter.LFunction χ) s /
            DirichletCharacter.LFunction χ s))) := by
    unfold 𝒬
    funext s
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.neg_apply, 𝖘,
      neg_div, mul_div_assoc]
    congr 3 <;> ext <;> simp
  rw [hEq]
  exact hcomb

/-- The continuation of the Laplace transform of the error function. -/
private noncomputable def wpaPsiErrorCont {q : ℕ} [NeZero q] (b : ZMod q)
    (s : ℂ) : ℂ :=
  ((q.totient : ℂ) * 𝒬 b (s + 1) - 1) /
    (s + 1)

/-- Analyticity of the error continuation on `re s ≥ 0`. -/
private lemma wpa_analyticOnNhd_psiErrorCont {q : ℕ} [NeZero q] (b : ZMod q) :
    AnalyticOnNhd ℂ (wpaPsiErrorCont b) {s | 0 ≤ s.re} := by
  have hbase := wpa_analyticOnNhd_LFunctionResidueClassAux (q := q) b
  have hAnalytic : AnalyticOnNhd ℂ (fun s : ℂ => s + 1) {s | 0 ≤ s.re} :=
    analyticOnNhd_id.add analyticOnNhd_const
  have hMaps : Set.MapsTo (fun s : ℂ => s + 1) {s | 0 ≤ s.re}
      {s | 1 ≤ s.re} := by
    intro x hx
    change (1 : ℝ) ≤ ((fun s : ℂ => s + 1) x).re
    have hx' : (0 : ℝ) ≤ x.re := hx
    have hAdd : ((fun s : ℂ => s + 1) x).re = x.re + 1 := by simp
    linarith
  have hComp : AnalyticOnNhd ℂ
      (fun s : ℂ => (q.totient : ℂ) * 𝒬 b (s + 1))
      {s | 0 ≤ s.re} :=
    analyticOnNhd_const.mul (hbase.comp hAnalytic hMaps)
  have hSub : AnalyticOnNhd ℂ
      (fun s : ℂ => (q.totient : ℂ) * 𝒬 b (s + 1) - 1)
      {s | 0 ≤ s.re} :=
    hComp.sub analyticOnNhd_const
  have hNe : ∀ s ∈ {s : ℂ | 0 ≤ s.re}, (s + 1 : ℂ) ≠ 0 := by
    intro s hs h0
    simp only [𝔌] at hs
    have hZero : (s + 1).re = 0 := by simp [h0]
    have hAdd : (s + 1).re = s.re + 1 := by simp
    linarith
  have hDiv := hSub.div hAnalytic hNe
  exact hDiv

/-- The normalized residue-class psi error function. -/
private noncomputable def wpaPsiError {q : ℕ} (b : ZMod q) (t : ℝ) : ℝ :=
  (q.totient : ℝ) * psiResidueClass b (𝒠 t) * 𝒠 (-t) - 1

/-- Measurability of the normalized error function. -/
private lemma wpa_measurable_psiError {q : ℕ} (b : ZMod q) :
    Measurable (wpaPsiError b) := by
  unfold wpaPsiError
  exact ((measurable_const.mul ((wpa_psiResidueClass_mono b).measurable.comp
    𝕙)).mul
    (𝕙.comp measurable_neg)).sub_const 1

/-- Uniform bound for the normalized error function. -/
private lemma wpa_abs_psiError_le {q : ℕ} (b : ZMod q) (t : ℝ) :
    |wpaPsiError b t| ≤ (q.totient : ℝ) * (𝒝 4 + 4) + 1 := by
  have hnn : (0 : ℝ) ≤ psiResidueClass b (𝒠 t) :=
    wpa_psiResidueClass_nonneg b _
  have hle : psiResidueClass b (𝒠 t)
      ≤ (𝒝 4 + 4) * 𝒠 t :=
    wpa_psiResidueClass_le_mul_self b (le_of_lt (𝒹 t))
  have hphi_nn : (0 : ℝ) ≤ (q.totient : ℝ) := 𝒵 _
  have hexp : 𝒠 t * 𝒠 (-t) = 1 := by
    rw [← 𝓒, add_neg_cancel, 𝓡]
  have hexp_pos : (0 : ℝ) < 𝒠 (-t) := 𝒹 _
  have hprod_nn : (0 : ℝ) ≤ (q.totient : ℝ) *
      psiResidueClass b (𝒠 t) * 𝒠 (-t) :=
    mul_nonneg (mul_nonneg hphi_nn hnn) (le_of_lt hexp_pos)
  have hprod_le : (q.totient : ℝ) * psiResidueClass b (𝒠 t) * 𝒠 (-t) ≤ (q.totient : ℝ) * (𝒝 4 + 4) := by
    calc (q.totient : ℝ) * psiResidueClass b (𝒠 t) * 𝒠 (-t)
        ≤ ((q.totient : ℝ) * ((𝒝 4 + 4) * 𝒠 t)) * 𝒠 (-t) := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt hexp_pos)
          exact mul_le_mul_of_nonneg_left hle hphi_nn
      _ = (q.totient : ℝ) * (𝒝 4 + 4) *
          (𝒠 t * 𝒠 (-t)) := by ring
      _ = (q.totient : ℝ) * (𝒝 4 + 4) := by rw [hexp, mul_one]
  have hB_nn : (0 : ℝ) ≤ (q.totient : ℝ) * (𝒝 4 + 4) :=
    mul_nonneg hphi_nn (by
      have hlog := 𝒸 (show (1 : ℝ) ≤ 4 by norm_num)
      linarith)
  rw [abs_le]
  unfold wpaPsiError
  constructor <;> linarith

/-- Laplace transform of the normalized error function. -/
private lemma wpa_hasLaplace_psiError {q : ℕ} [NeZero q] (b : ZMod q)
    (hb : IsUnit b) (s : ℂ) (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ => ((wpaPsiError b t : ℝ) : ℂ)) s
      (wpaPsiErrorCont b s) := by
  have hs1 : (1 : ℝ) < (s + 1).re := by
    have hAdd : (s + 1).re = s.re + 1 := by simp
    linarith
  have hlog_nn : (0 : ℝ) ≤ 𝒝 4 := 𝒸 (show (1 : ℝ) ≤ 4 by norm_num)
  have hS := wpa_hasLaplace_partialSum_exp
    (𝒞 b)
    (fun n => 𝒿 b n)
    (𝒝 4 + 4) (by
      have hlog := 𝒸 (show (1 : ℝ) ≤ 4 by norm_num)
      linarith)
    (fun n => by
      rw [← wpa_psiResidueClass_natCast_eq b n]
      exact wpa_psiResidueClass_le_mul_self b (𝒵 n))
    (s + 1) hs1
  obtain ⟨hSconv, hSval⟩ := hS
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, 𝓿] at hs
    norm_num at hs
  have hs1ne : s + 1 ≠ 0 := by
    intro h0
    have hZero : (s + 1).re = 0 := by simp [h0]
    have hAdd : (s + 1).re = s.re + 1 := by simp
    linarith
  have hphi : (q.totient : ℂ) ≠ 0 := by
    have hpos : 0 < q.totient :=
      𝔺.mpr (𝓐 (NeZero.ne q))
    exact_mod_cast hpos.ne'
  have hNeg : (-s).re < 0 := by
    have hEq : (-s).re = -s.re := by simp
    linarith
  have hBaseInt := integrableOn_exp_mul_complex_Ioi hNeg 0
  have hEqFun2 : (fun t : ℝ => 𝒦 (-s * (t : ℂ)) • (1 : ℂ))
      = (fun t : ℝ => 𝒦 ((-s) * (t : ℂ))) := by
    funext t
    simp only [smul_eq_mul, mul_one, neg_mul]
  have h2 : IntegrableOn
      (fun t : ℝ => 𝒦 (-s * (t : ℂ)) • (1 : ℂ))
      (Set.Ioi 0) := by
    rw [hEqFun2]
    exact hBaseInt
  have hExpEq : ∀ t : ℝ, 𝒦 (-s * (t : ℂ)) *
      ((𝒠 (-t) : ℝ) : ℂ)
      = 𝒦 (-(s + 1) * (t : ℂ)) := by
    intro t
    rw [𝕒, ← 𝕡]
    congr 1
    push_cast
    ring
  have hpsi : ∀ t : ℝ, psiResidueClass b (𝒠 t)
      = ∑ k ∈ 𝒳 1 ⌊𝒠 t⌋₊, 𝒞 b k := by
    intro t
    have e : 𝒳 1 ⌊𝒠 t⌋₊
        = 𝒢 0 ⌊𝒠 t⌋₊ := by
      rw [← 𝔪]
      rfl
    rw [e, psiResidueClass]
  have hpsiC : ∀ t : ℝ, ((psiResidueClass b (𝒠 t) : ℝ) : ℂ)
      = ((∑ k ∈ 𝒳 1 ⌊𝒠 t⌋₊, 𝒞 b k : ℝ) : ℂ) :=
    fun t => congrArg _ (hpsi t)
  have hPoint : ∀ t : ℝ, 𝒦 (-s * (t : ℂ)) •
        ((wpaPsiError b t : ℝ) : ℂ)
      = (𝒦 (-(s + 1) * (t : ℂ)) •
        ((q.totient : ℂ) *
          ((∑ k ∈ 𝒳 1 ⌊𝒠 t⌋₊, 𝒞 b k : ℝ) : ℂ)))
        - (𝒦 (-s * (t : ℂ)) • (1 : ℂ)) := by
    intro t
    have hE := hExpEq t
    simp only [wpaPsiError, smul_eq_mul, 𝖊, 𝖎, 𝖋, 𝖍, hpsiC]
    linear_combination
      ((q.totient : ℂ) *
        ((∑ k ∈ 𝒳 1 ⌊𝒠 t⌋₊, 𝒞 b k : ℝ) : ℂ)) * hE
  have hEqFun : (fun t : ℝ => 𝒦 (-s * (t : ℂ)) •
        ((wpaPsiError b t : ℝ) : ℂ))
      = (fun t : ℝ => (𝒦 (-(s + 1) * (t : ℂ)) •
        ((q.totient : ℂ) *
          ((∑ k ∈ 𝒳 1 ⌊𝒠 t⌋₊, 𝒞 b k : ℝ) : ℂ)))
        - (𝒦 (-s * (t : ℂ)) • (1 : ℂ))) := by
    funext t
    exact hPoint t
  have h1e : (fun t : ℝ => 𝒦 (-(s + 1) * (t : ℂ)) •
        ((q.totient : ℂ) *
          ((∑ k ∈ 𝒳 1 ⌊𝒠 t⌋₊, 𝒞 b k : ℝ) : ℂ)))
      = (fun t : ℝ => (q.totient : ℂ) *
        (𝒦 (-(s + 1) * (t : ℂ)) •
          ((∑ k ∈ 𝒳 1 ⌊𝒠 t⌋₊, 𝒞 b k : ℝ) : ℂ))) := by
    funext t
    rw [smul_eq_mul, smul_eq_mul]
    ring
  have h1 : IntegrableOn (fun t : ℝ => 𝒦 (-(s + 1) * (t : ℂ)) •
        ((q.totient : ℂ) *
          ((∑ k ∈ 𝒳 1 ⌊𝒠 t⌋₊, 𝒞 b k : ℝ) : ℂ)))
      (Set.Ioi 0) := by
    rw [h1e]
    exact hSconv.const_mul _
  have hB : (0 : ℝ) ≤ (q.totient : ℝ) * (𝒝 4 + 4) + 1 := by
    have hphi_nn : (0 : ℝ) ≤ (q.totient : ℝ) := 𝒵 _
    have hle : (0 : ℝ) ≤ 𝒝 4 + 4 := by linarith
    have := mul_nonneg hphi_nn hle
    linarith
  have hbound : ∀ t : ℝ, 0 ≤ t →
      ‖(((wpaPsiError b t : ℝ)) : ℂ)‖
        ≤ ((q.totient : ℝ) * (𝒝 4 + 4) + 1) * 𝒠 (0 * t) := by
    intro t _
    rw [𝓁, 𝒯, zero_mul, 𝓡, mul_one]
    exact wpa_abs_psiError_le b t
  have hmeasC : AEStronglyMeasurable
      (fun t : ℝ => ((wpaPsiError b t : ℝ) : ℂ))
      (𝒱.restrict (Set.Ioi 0)) :=
    (𝔷.comp
      (wpa_measurable_psiError b)).aestronglyMeasurable
  have hconv0 : LaplaceConvergent
      (fun t : ℝ => ((wpaPsiError b t : ℝ) : ℂ)) s :=
    laplaceConvergent_of_norm_le_exp _ 0 _ hmeasC hB hbound hs
  have hIntEq : (∫ t : ℝ in Set.Ioi 0, 𝒦 (-s * (t : ℂ)) • ((wpaPsiError b t : ℝ) : ℂ))
      = (∫ t : ℝ in Set.Ioi 0, 𝒦 (-(s + 1) * (t : ℂ)) •
            ((q.totient : ℂ) *
              ((∑ k ∈ 𝒳 1 ⌊𝒠 t⌋₊, 𝒞 b k : ℝ) : ℂ)))
        - (∫ t : ℝ in Set.Ioi 0, 𝒦 (-s * (t : ℂ)) • (1 : ℂ)) := by
    rw [hEqFun]
    exact 𝕾 h1 h2
  have hLap : laplace (fun t : ℝ => ((wpaPsiError b t : ℝ) : ℂ)) s
      = (∫ t : ℝ in Set.Ioi 0, 𝒦 (-s * (t : ℂ)) • ((wpaPsiError b t : ℝ) : ℂ)) := rfl
  have hThetaInt : (∫ t : ℝ in Set.Ioi 0, 𝒦 (-(s + 1) * (t : ℂ)) •
          ((q.totient : ℂ) *
            ((∑ k ∈ 𝒳 1 ⌊𝒠 t⌋₊, 𝒞 b k : ℝ) : ℂ)))
      = (q.totient : ℂ) *
        (LSeries (fun n =>
          (𝒞 b n : ℂ))
          (s + 1) / (s + 1)) := by
    have hSint : (∫ t : ℝ in Set.Ioi 0, 𝒦 (-(s + 1) * (t : ℂ)) •
            ((∑ k ∈ 𝒳 1 ⌊𝒠 t⌋₊, 𝒞 b k : ℝ) : ℂ))
        = LSeries (fun n =>
          (𝒞 b n : ℂ)) (s + 1) /
          (s + 1) := hSval
    rw [h1e, 𝓊, hSint]
  have hRw : (∫ t : ℝ in Set.Ioi 0, 𝒦 (-s * (t : ℂ)) • (1 : ℂ)) = 1 / s := by
    have hEqInt : (∫ t : ℝ in Set.Ioi 0, 𝒦 (-s * (t : ℂ)) • (1 : ℂ))
        = (∫ t : ℝ in Set.Ioi 0, 𝒦 ((-s) * (t : ℂ))) := by
      congr 1
    have hConstBase := integral_exp_mul_complex_Ioi hNeg 0
    have hField : (-1 : ℂ) / (-s) = 1 / s := by field_simp
    have hRw0 : (∫ t : ℝ in Set.Ioi 0, 𝒦 ((-s) * (t : ℂ)))
        = (-1 : ℂ) / (-s) := by
      simpa using hConstBase
    rw [hEqInt, hRw0, hField]
  have hVal : laplace (fun t : ℝ => ((wpaPsiError b t : ℝ) : ℂ)) s
      = (q.totient : ℂ) *
        (LSeries (fun n =>
          (𝒞 b n : ℂ))
          (s + 1) / (s + 1)) - 1 / s := by
    rw [hLap, hIntEq, hThetaInt, hRw]
  have hmem : s + 1 ∈ {s : ℂ | 1 < s.re} := hs1
  have hAuxEq := 𝔹
    (a := b) hb hmem
  have hAuxEq' : 𝒬 b
        (s + 1)
      = LSeries (fun n =>
        (𝒞 b n : ℂ)) (s + 1)
        - (q.totient : ℂ)⁻¹ / ((s + 1) - 1) := hAuxEq
  have hFinal : laplace (fun t : ℝ => ((wpaPsiError b t : ℝ) : ℂ)) s
      = wpaPsiErrorCont b s := by
    rw [hVal]
    unfold wpaPsiErrorCont
    rw [hAuxEq']
    have hsub : s + 1 - 1 = s := by ring
    rw [hsub]
    field_simp
    ring
  exact ⟨hconv0, hFinal⟩

/-- Convergence of the integral of the error function. -/
private lemma wpa_tendsto_integral_psiError {q : ℕ} [NeZero q] (b : ZMod q)
    (hb : IsUnit b) :
    ∃ L : ℝ, 𝒥
      (fun U : ℝ => ∫ u : ℝ in (0 : ℝ)..U, wpaPsiError b u)
      𝒤 (nhds L) := by
  have hmeas : Measurable (fun t : ℝ => ((wpaPsiError b t : ℝ) : ℂ)) :=
    𝔷.comp (wpa_measurable_psiError b)
  have hfmeas : AEStronglyMeasurable
      (fun t : ℝ => ((wpaPsiError b t : ℝ) : ℂ))
      (𝒱.restrict (Set.Ioi 0)) :=
    hmeas.aestronglyMeasurable
  have hB : (0 : ℝ) ≤ (q.totient : ℝ) * (𝒝 4 + 4) + 1 := by
    have hphi_nn : (0 : ℝ) ≤ (q.totient : ℝ) := 𝒵 _
    have hle : (0 : ℝ) ≤ 𝒝 4 + 4 := by
      have hlog := 𝒸 (show (1 : ℝ) ≤ 4 by norm_num)
      linarith
    have := mul_nonneg hphi_nn hle
    linarith
  have hbound : ∀ t : ℝ, 0 ≤ t →
      ‖(((wpaPsiError b t : ℝ)) : ℂ)‖
        ≤ (q.totient : ℝ) * (𝒝 4 + 4) + 1 := by
    intro t _
    rw [𝓁, 𝒯]
    exact wpa_abs_psiError_le b t
  have hmain := newman_tauberian (fun t : ℝ => ((wpaPsiError b t : ℝ) : ℂ))
    ((q.totient : ℝ) * (𝒝 4 + 4) + 1) hfmeas hB hbound
    (wpaPsiErrorCont b)
    (wpa_analyticOnNhd_psiErrorCont b)
    (fun s hs => wpa_hasLaplace_psiError b hb s hs)
  refine ⟨(wpaPsiErrorCont b 0).re, ?_⟩
  have hcast : ∀ U : ℝ,
      ((∫ u : ℝ in (0 : ℝ)..U, ((wpaPsiError b u : ℝ) : ℂ)).re)
        = ∫ u : ℝ in (0 : ℝ)..U, wpaPsiError b u := by
    intro U
    rw [intervalIntegral.integral_ofReal, 𝒪]
  have h2 := (𝕇.tendsto
    (wpaPsiErrorCont b 0)).comp hmain
  have e : (fun U : ℝ => ∫ u : ℝ in (0 : ℝ)..U, wpaPsiError b u)
      = 𝔯 ∘ (fun T : ℝ => ∫ u : ℝ in (0 : ℝ)..T,
        ((wpaPsiError b u : ℝ) : ℂ)) :=
    funext fun U => (hcast U).symm
  rw [e]
  exact h2

/-- Substitution `t = e^u` turns the Chebyshev-style integral into `∫ H`. -/
private lemma wpa_integral_psi_sub_div_sq_eq {q : ℕ} (b : ZMod q) (x : ℝ)
    (hx : 1 ≤ x) :
    ∫ t : ℝ in Set.Ioc 1 x,
        ((q.totient : ℝ) * psiResidueClass b t - t) / t ^ 2
      = ∫ u : ℝ in (0 : ℝ)..Real.log x, wpaPsiError b u := by
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx
  have hlog : (0 : ℝ) ≤ 𝒝 x := 𝒸 hx
  have himg : Set.Ioc 1 x = 𝒠 '' Set.Ioc 0 (𝒝 x) := by
    rw [ġ, 𝓡, 𝔥 hx0]
  have hpt : ∀ u : ℝ, |𝒠 u| • (((q.totient : ℝ) *
      psiResidueClass b (𝒠 u) - 𝒠 u) / (𝒠 u) ^ 2)
      = wpaPsiError b u := by
    intro u
    have hne : 𝒠 u ≠ 0 := 𝕤 u
    have hexp : 𝒠 u * 𝒠 (-u) = 1 := by
      rw [← 𝓒, add_neg_cancel, 𝓡]
    rw [abs_of_pos (𝒹 u), smul_eq_mul]
    unfold wpaPsiError
    field_simp
    linear_combination
      (-((q.totient : ℝ) * psiResidueClass b (𝒠 u))) * hexp
  have hchange : (∫ t : ℝ in 𝒠 '' Set.Ioc 0 (𝒝 x),
        ((q.totient : ℝ) * psiResidueClass b t - t) / t ^ 2)
      = ∫ u : ℝ in Set.Ioc 0 (𝒝 x),
        |𝒠 u| • (((q.totient : ℝ) * psiResidueClass b (𝒠 u) - 𝒠 u) / (𝒠 u) ^ 2) := 𝕿
      measurableSet_Ioc
      (fun u _ => (Ģ u).hasDerivWithinAt)
      (ĥ.injOn) _
  have step1 : (∫ t : ℝ in Set.Ioc 1 x,
        ((q.totient : ℝ) * psiResidueClass b t - t) / t ^ 2)
      = ∫ u : ℝ in Set.Ioc 0 (𝒝 x),
        |𝒠 u| • (((q.totient : ℝ) * psiResidueClass b (𝒠 u) - 𝒠 u) / (𝒠 u) ^ 2) := by
    rw [himg]
    exact hchange
  have step2 : (∫ u : ℝ in Set.Ioc 0 (𝒝 x),
        |𝒠 u| • (((q.totient : ℝ) * psiResidueClass b (𝒠 u) - 𝒠 u) / (𝒠 u) ^ 2))
      = ∫ u : ℝ in Set.Ioc 0 (𝒝 x), wpaPsiError b u := 𝓄 measurableSet_Ioc (fun u _ => hpt u)
  have step3 : (∫ u : ℝ in Set.Ioc 0 (𝒝 x), wpaPsiError b u)
      = ∫ u : ℝ in (0 : ℝ)..Real.log x, wpaPsiError b u :=
    (intervalIntegral.integral_of_le hlog).symm
  exact step1.trans (step2.trans step3)

/-- Convergence of the Chebyshev-style integral. -/
private lemma wpa_tendsto_integral_psi_sub_div_sq {q : ℕ} [NeZero q]
    (b : ZMod q) (hb : IsUnit b) :
    ∃ L : ℝ, 𝒥
      (fun x => ∫ t : ℝ in Set.Ioc 1 x,
        ((q.totient : ℝ) * psiResidueClass b t - t) / t ^ 2)
      𝒤 (𝓝 L) := by
  obtain ⟨L, hL⟩ := wpa_tendsto_integral_psiError b hb
  refine ⟨L, ?_⟩
  have hcomp : 𝒥
      (fun x : ℝ => ∫ u : ℝ in (0 : ℝ)..Real.log x, wpaPsiError b u)
      𝒤 (𝓝 L) :=
    hL.comp 𝓚
  have h1 : ∀ᶠ x : ℝ in 𝒤, 1 ≤ x := 𝒧 1
  have hev := h1.mono
    (fun x hx => (wpa_integral_psi_sub_div_sq_eq b x hx).symm)
  exact 𝔆 hev hcomp

/-- The real-variable prime number theorem in a residue class for `ψ`. -/
lemma tendsto_psiResidueClass_div_self {q : ℕ} [NeZero q]
    (b : ZMod q) (hb : IsUnit b) :
    𝒥 (fun x : ℝ => psiResidueClass b x / x) 𝒤
      (nhds ((q.totient : ℝ)⁻¹)) := by
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) :=
    𝔬.mpr
      (𝔺.mpr (𝓐 (NeZero.ne q)))
  have hphi_ne : (q.totient : ℝ) ≠ 0 := ne_of_gt hphi_pos
  obtain ⟨L, hL⟩ := wpa_tendsto_integral_psi_sub_div_sq b hb
  have hmono : MonotoneOn (fun x : ℝ => (q.totient : ℝ) * psiResidueClass b x)
      (Set.Ici 1) := by
    intro x _ y _ hxy
    exact mul_le_mul_of_nonneg_left
      (wpa_psiResidueClass_mono b hxy) (le_of_lt hphi_pos)
  have hisEq : (fun x : ℝ => (q.totient : ℝ) * psiResidueClass b x)
      ~[𝒤] (fun x : ℝ => x) :=
    Asymptotics.isEquivalent_id_of_monotoneOn_of_tendsto_integral_sub_div_sq _
      hmono ⟨L, hL⟩
  have hlim1 : 𝒥
      (fun x : ℝ => ((q.totient : ℝ) * psiResidueClass b x) / x)
      𝒤 (nhds 1) := by
    have hz : ∀ᶠ x : ℝ in 𝒤, (fun x : ℝ => x) x ≠ 0 := by
      filter_upwards [𝓃 0] with x hx
      exact ne_of_gt hx
    exact (Asymptotics.isEquivalent_iff_tendsto_one hz).mp hisEq
  have e : (fun x : ℝ => psiResidueClass b x / x)
      = (fun x : ℝ => (q.totient : ℝ)⁻¹ *
        (((q.totient : ℝ) * psiResidueClass b x) / x)) := by
    funext x
    field_simp
  rw [e]
  have hmul := hlim1.const_mul ((q.totient : ℝ)⁻¹)
  simpa using hmul

/-- Mertens' theorem in arithmetic progressions: the reciprocal sum of the
von Mangoldt function over a reduced residue class equals `(log x) / φ(q)` up to
a bounded error. -/
lemma exists_abs_sum_residueClass_div_sub_log_le {q : ℕ} [NeZero q]
    (b : ZMod q) (hb : IsUnit b) :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |(∑ n ∈ 𝒢 0 ⌊x⌋₊, 𝒞 b n / (n : ℝ)) - 𝒝 x / (q.totient : ℝ)| ≤ C := by
  have hc0 : 𝒞 b 0 = 0 := 𝔸 b
  have hφ : (0 : ℝ) < (q.totient : ℝ) :=
    𝔬.mpr (𝔺.mpr (𝓐 (NeZero.ne q)))
  have hS : ∀ t : ℝ, ∑ k ∈ 𝒳 0 ⌊t⌋₊, 𝒞 b k = psiResidueClass b t := by
    intro t
    rw [psiResidueClass, 𝓺 (𝔊 _), 𝔒, hc0, zero_add]
  have hdiff : ∀ x : ℝ, ∀ t ∈ Set.Icc 1 x,
      DifferentiableAt ℝ (fun t : ℝ => t⁻¹) t := by
    intro x t ht
    rw [𝒾] at ht
    have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)
    exact (hasDerivAt_inv ht0).differentiableAt
  have hint : ∀ x : ℝ,
      IntegrableOn (deriv fun t : ℝ => t⁻¹) (Set.Icc 1 x) := by
    intro x
    rw [deriv_inv']
    apply ContinuousOn.integrableOn_Icc
    apply ContinuousOn.neg
    apply ContinuousOn.inv₀ (continuous_pow 2).continuousOn
    intro t ht
    rw [𝒾] at ht
    exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1))
  have hLHS : ∀ N : ℕ, ∑ k ∈ 𝒳 0 N, ((k : ℝ))⁻¹ * 𝒞 b k
      = ∑ n ∈ 𝒢 0 N, 𝒞 b n / (n : ℝ) := by
    intro N
    rw [𝓺 (𝔊 N), 𝔒, hc0]
    simp only [𝔣, inv_zero, zero_mul, zero_add]
    apply 𝒭 rfl
    intro k _
    exact inv_mul_eq_div _ _
  have hmain : ∀ x : ℝ, x⁻¹ * psiResidueClass b x = psiResidueClass b x / x := by
    intro x
    exact inv_mul_eq_div _ _
  have hint2 : ∀ x : ℝ, (∫ t in Set.Ioc 1 x,
      deriv (fun t : ℝ => t⁻¹) t * psiResidueClass b t)
      = - ∫ t in Set.Ioc 1 x, psiResidueClass b t / t ^ 2 := by
    intro x
    rw [← 𝔡]
    apply 𝓄 measurableSet_Ioc
    intro t _
    change deriv (fun t : ℝ => t⁻¹) t * psiResidueClass b t =
      -(psiResidueClass b t / t ^ 2)
    rw [deriv_inv, neg_mul, inv_mul_eq_div]
  have habel : ∀ x : ℝ, 1 ≤ x →
      (∑ n ∈ 𝒢 0 ⌊x⌋₊, 𝒞 b n / (n : ℝ))
      = psiResidueClass b x / x
        + ∫ t in Set.Ioc 1 x, psiResidueClass b t / t ^ 2 := by
    intro x hx
    have hA := sum_mul_eq_sub_integral_mul₀ (f := fun t : ℝ => t⁻¹)
      (𝒞 b) hc0 x (hdiff x) (hint x)
    simp only [hS] at hA
    rw [hLHS, hmain, hint2, sub_neg_eq_add] at hA
    exact hA
  have he_int : ∀ x : ℝ, IntegrableOn
      (fun t => ((q.totient : ℝ) * psiResidueClass b t - t) / t ^ 2)
      (Set.Ioc 1 x) volume := by
    intro x
    have hfin : volume (Set.Ioc (1 : ℝ) x) < ⊤ := by
      rw [𝔳]
      exact 𝕆
    refine 𝔀 hfin ?_
      ((q.totient : ℝ) * (𝒝 4 + 4) + 1) ?_
    · have hψ : Measurable (fun t : ℝ => psiResidueClass b t) :=
        (wpa_psiResidueClass_mono b).measurable
      exact (((measurable_const.mul hψ).sub measurable_id).div
        (measurable_id.pow_const 2)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [𝓣] at ht
      have ht1 : (1 : ℝ) ≤ t := le_of_lt ht.1
      have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ht1)
      have htnn : (0 : ℝ) ≤ t := le_trans zero_le_one ht1
      have hψnn : 0 ≤ psiResidueClass b t := wpa_psiResidueClass_nonneg b t
      have hψle : psiResidueClass b t ≤ (𝒝 4 + 4) * t :=
        wpa_psiResidueClass_le_mul_self b htnn
      have hKnn : (0 : ℝ) ≤ 𝒝 4 + 4 := by
        have hlog := 𝒸 (show (1 : ℝ) ≤ 4 by norm_num)
        linarith
      have hφnn : (0 : ℝ) ≤ (q.totient : ℝ) := le_of_lt hφ
      have hCnn : (0 : ℝ) ≤ (q.totient : ℝ) * (𝒝 4 + 4) + 1 :=
        add_nonneg (mul_nonneg hφnn hKnn) zero_le_one
      have h2 : ((q.totient : ℝ) * (𝒝 4 + 4)) * t
          ≥ (q.totient : ℝ) * psiResidueClass b t := by
        have h := mul_le_mul_of_nonneg_left hψle hφnn
        rwa [mul_assoc]
      have h3 : (0 : ℝ) ≤ ((q.totient : ℝ) * (𝒝 4 + 4)) * t :=
        mul_nonneg (mul_nonneg hφnn hKnn) htnn
      have hnum : ‖(q.totient : ℝ) * psiResidueClass b t - t‖
          ≤ ((q.totient : ℝ) * (𝒝 4 + 4) + 1) * t := by
        rw [𝒯, abs_le]
        constructor <;> nlinarith [h2, h3, mul_nonneg hφnn hψnn, htnn]
      have ht2nn : (0 : ℝ) ≤ t ^ 2 := pow_nonneg htnn 2
      have ht2pos : (0 : ℝ) < t ^ 2 := pow_pos (lt_of_lt_of_le zero_lt_one ht1) 2
      have ht2le : t ≤ t ^ 2 := by
        calc t = t * 1 := (mul_one t).symm
          _ ≤ t * t := mul_le_mul_of_nonneg_left ht1 htnn
          _ = t ^ 2 := (sq t).symm
      calc ‖((q.totient : ℝ) * psiResidueClass b t - t) / t ^ 2‖
          = ‖(q.totient : ℝ) * psiResidueClass b t - t‖ / t ^ 2 := by
            simp only [norm_div, 𝒯, abs_of_nonneg ht2nn]
        _ ≤ (((q.totient : ℝ) * (𝒝 4 + 4) + 1) * t) / t ^ 2 :=
            div_le_div_of_nonneg_right hnum ht2nn
        _ ≤ (q.totient : ℝ) * (𝒝 4 + 4) + 1 := by
            rw [div_le_iff₀ ht2pos]
            exact mul_le_mul_of_nonneg_left ht2le hCnn
  have hg_int : ∀ x : ℝ, IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioc 1 x) volume := by
    intro x
    have hIcc : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Icc 1 x) volume := by
      apply ContinuousOn.integrableOn_Icc
      apply ContinuousOn.inv₀ continuous_id.continuousOn
      intro t ht
      rw [𝒾] at ht
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)
    exact hIcc.mono_set 𝔕
  have hlog : ∀ x : ℝ, 1 ≤ x →
      (∫ t in Set.Ioc 1 x, ((q.totient : ℝ))⁻¹ * t⁻¹)
        = ((q.totient : ℝ))⁻¹ * 𝒝 x := by
    intro x hx
    have hbase : (∫ t in Set.Ioc 1 x, t⁻¹) = 𝒝 x := by
      rw [(intervalIntegral.integral_of_le hx).symm,
        integral_inv_of_pos zero_lt_one (lt_of_lt_of_le zero_lt_one hx), div_one]
    calc (∫ t in Set.Ioc 1 x, ((q.totient : ℝ))⁻¹ * t⁻¹)
        = ((q.totient : ℝ))⁻¹ * ∫ t in Set.Ioc 1 x, t⁻¹ := by
          simp only [← smul_eq_mul]
          exact 𝓊 _ _
      _ = ((q.totient : ℝ))⁻¹ * 𝒝 x := by rw [hbase]
  have hsplit : ∀ x : ℝ, 1 ≤ x →
      (∫ t in Set.Ioc 1 x, psiResidueClass b t / t ^ 2)
      = ((q.totient : ℝ))⁻¹ *
          (∫ t in Set.Ioc 1 x,
            ((q.totient : ℝ) * psiResidueClass b t - t) / t ^ 2)
        + ((q.totient : ℝ))⁻¹ * 𝒝 x := by
    intro x hx
    have hφne : (q.totient : ℝ) ≠ 0 := ne_of_gt hφ
    have hpt : ∀ t : ℝ, psiResidueClass b t / t ^ 2
        = ((q.totient : ℝ))⁻¹ *
            (((q.totient : ℝ) * psiResidueClass b t - t) / t ^ 2)
          + ((q.totient : ℝ))⁻¹ * t⁻¹ := by
      intro t
      by_cases ht : t = 0
      · simp [ht]
      · field_simp
        ring
    have h1 : IntegrableOn
        (fun t => ((q.totient : ℝ))⁻¹ *
          (((q.totient : ℝ) * psiResidueClass b t - t) / t ^ 2))
        (Set.Ioc 1 x) volume := (he_int x).const_mul _
    have h2 : IntegrableOn (fun t : ℝ => ((q.totient : ℝ))⁻¹ * t⁻¹)
        (Set.Ioc 1 x) volume := (hg_int x).const_mul _
    have hval : (∫ t in Set.Ioc 1 x, ((q.totient : ℝ))⁻¹ *
          (((q.totient : ℝ) * psiResidueClass b t - t) / t ^ 2))
        = ((q.totient : ℝ))⁻¹ * ∫ t in Set.Ioc 1 x,
          (((q.totient : ℝ) * psiResidueClass b t - t) / t ^ 2) := by
      simp only [← smul_eq_mul]
      exact 𝓊 _ _
    calc (∫ t in Set.Ioc 1 x, psiResidueClass b t / t ^ 2)
        = ∫ t in Set.Ioc 1 x, (((q.totient : ℝ))⁻¹ *
            (((q.totient : ℝ) * psiResidueClass b t - t) / t ^ 2)
            + ((q.totient : ℝ))⁻¹ * t⁻¹) := 𝓄 measurableSet_Ioc (fun t _ => hpt t)
      _ = (∫ t in Set.Ioc 1 x, ((q.totient : ℝ))⁻¹ *
            (((q.totient : ℝ) * psiResidueClass b t - t) / t ^ 2))
          + ∫ t in Set.Ioc 1 x, ((q.totient : ℝ))⁻¹ * t⁻¹ := 𝖁 h1 h2
      _ = ((q.totient : ℝ))⁻¹ *
            (∫ t in Set.Ioc 1 x,
              ((q.totient : ℝ) * psiResidueClass b t - t) / t ^ 2)
          + ((q.totient : ℝ))⁻¹ * 𝒝 x := by
          rw [hval, hlog x hx]
  obtain ⟨L, hL⟩ := wpa_tendsto_integral_psi_sub_div_sq b hb
  have hPNT := tendsto_psiResidueClass_div_self b hb
  have hI : 𝒥
      (fun x => ((q.totient : ℝ))⁻¹ * ∫ t in Set.Ioc 1 x,
        ((q.totient : ℝ) * psiResidueClass b t - t) / t ^ 2)
      𝒤 (nhds (((q.totient : ℝ))⁻¹ * L)) :=
    hL.const_mul _
  have hE : 𝒥
      (fun x => (∑ n ∈ 𝒢 0 ⌊x⌋₊, 𝒞 b n / (n : ℝ))
        - 𝒝 x / (q.totient : ℝ))
      𝒤
      (nhds (((q.totient : ℝ))⁻¹ + ((q.totient : ℝ))⁻¹ * L)) := by
    have hev : (fun x => (∑ n ∈ 𝒢 0 ⌊x⌋₊, 𝒞 b n / (n : ℝ))
        - 𝒝 x / (q.totient : ℝ))
        =ᶠ[𝒤] (fun x => psiResidueClass b x / x
          + ((q.totient : ℝ))⁻¹ * ∫ t in Set.Ioc 1 x,
            ((q.totient : ℝ) * psiResidueClass b t - t) / t ^ 2) := by
      filter_upwards [eventually_ge_atTop 1] with x hx
      rw [habel x hx, hsplit x hx]
      ring
    exact 𝔆 hev.symm (hPNT.add hI)
  -- Uniform bound extraction: the error is convergent, hence bounded at infinity;
  -- on the compact head it is a finite sum plus a bounded log term.
  set M : ℝ := ((q.totient : ℝ))⁻¹ + ((q.totient : ℝ))⁻¹ * L with hM
  obtain ⟨X₀, hX₀⟩ := (Metric.tendsto_atTop.mp hE) 1 one_pos
  set X₁ : ℝ := max X₀ 1 with hX₁
  have hX₁ge : 1 ≤ X₁ := le_max_right _ _
  set S : ℝ := ∑ n ∈ 𝒢 0 ⌊X₁⌋₊,
    |𝒞 b n / (n : ℝ)| with hS
  have hlogX₁ : 0 ≤ 𝒝 X₁ := 𝒸 hX₁ge
  refine ⟨max (|M| + 1) (S + 𝒝 X₁ / (q.totient : ℝ)), fun x hx => ?_⟩
  have hφnn : 0 ≤ (q.totient : ℝ) := le_of_lt hφ
  by_cases hle : x ≤ X₁
  · -- Compact head: the finite sum grows monotonically and log is monotone.
    have hsub : 𝒢 0 ⌊x⌋₊ ⊆ 𝒢 0 ⌊X₁⌋₊ := 𝓼 le_rfl (𝔈 hle)
    have hsum : |(∑ n ∈ 𝒢 0 ⌊x⌋₊, 𝒞 b n / (n : ℝ))| ≤ S :=
      calc |(∑ n ∈ 𝒢 0 ⌊x⌋₊, 𝒞 b n / (n : ℝ))|
          ≤ ∑ n ∈ 𝒢 0 ⌊x⌋₊,
            |𝒞 b n / (n : ℝ)| := 𝓠 _ _
        _ ≤ S := 𝒺 hsub
            (fun n _ _ => abs_nonneg _)
    have hxpos : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx
    have hlog : |𝒝 x| ≤ 𝒝 X₁ := by
      rw [abs_of_nonneg (𝒸 hx)]
      exact 𝓧 hxpos hle
    have hdiv : |𝒝 x / (q.totient : ℝ)| ≤ 𝒝 X₁ / (q.totient : ℝ) := by
      rw [abs_div, abs_of_nonneg hφnn]
      exact div_le_div_of_nonneg_right hlog hφnn
    calc |(∑ n ∈ 𝒢 0 ⌊x⌋₊, 𝒞 b n / (n : ℝ)) - 𝒝 x / (q.totient : ℝ)|
        ≤ |(∑ n ∈ 𝒢 0 ⌊x⌋₊, 𝒞 b n / (n : ℝ))| +
          |𝒝 x / (q.totient : ℝ)| := abs_sub _ _
      _ ≤ S + 𝒝 X₁ / (q.totient : ℝ) := add_le_add hsum hdiv
      _ ≤ max (|M| + 1) (S + 𝒝 X₁ / (q.totient : ℝ)) := le_max_right _ _
  · -- Tail: within distance 1 of the limit.
    have hlt : X₁ < x := lt_of_not_ge hle
    have hx₀ : x ≥ X₀ := le_trans (le_max_left _ _) (le_of_lt hlt)
    have h := hX₀ x hx₀
    rw [𝔦] at h
    calc |(∑ n ∈ 𝒢 0 ⌊x⌋₊, 𝒞 b n / (n : ℝ)) - 𝒝 x / (q.totient : ℝ)|
        ≤ |M| + 1 := by
          have htri : |(∑ n ∈ 𝒢 0 ⌊x⌋₊, 𝒞 b n / (n : ℝ)) - 𝒝 x / (q.totient : ℝ)| - |M|
              ≤ |((∑ n ∈ 𝒢 0 ⌊x⌋₊, 𝒞 b n / (n : ℝ)) - 𝒝 x / (q.totient : ℝ)) - M| :=
            abs_sub_abs_le_abs_sub _ _
          linarith [h]
      _ ≤ max (|M| + 1) (S + 𝒝 X₁ / (q.totient : ℝ)) := le_max_left _ _

end Chebyshev

section
namespace Chebyshev

end Chebyshev
end
end

/- TauberianPort.MathlibExt.NumberTheory.PrimeCounting.LandauRamanujan -/
section
/-
Authors: Adam Kiezun, Muse Spark 1.3, @toskua, Avocado
-/

namespace MetaMathlibExt

open Asymptotics Filter Finset Nat Chebyshev ArithmeticFunction
open scoped Topology

open scoped Classical

/-- Indicator of positive integers with no prime factor `≡ 3 mod 4`. -/
private noncomputable def lrH (n : ℕ) : ℝ :=
  if n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p % 4 ≠ 3 then 1 else 0

/-- Indicator of positive integers all of whose prime factors are `≡ 3 mod 4`. -/
private noncomputable def lrG (k : ℕ) : ℝ :=
  if k ≠ 0 ∧ ∀ p ∈ k.primeFactors, p % 4 = 3 then 1 else 0

private lemma lrH_zero : lrH 0 = 0 := by simp [lrH]

private lemma lrG_zero : lrG 0 = 0 := by simp [lrG]

private lemma lrH_one : lrH 1 = 1 := by simp [lrH]

private lemma lrG_one : lrG 1 = 1 := by simp [lrG]

private lemma lrH_nonneg (n : ℕ) : 0 ≤ lrH n := by
  unfold lrH
  split_ifs <;> norm_num

private lemma lrH_le_one (n : ℕ) : lrH n ≤ 1 := by
  unfold lrH
  split_ifs <;> norm_num

private lemma lrG_nonneg (k : ℕ) : 0 ≤ lrG k := by
  unfold lrG
  split_ifs <;> norm_num

private lemma lrG_le_one (k : ℕ) : lrG k ≤ 1 := by
  unfold lrG
  split_ifs <;> norm_num

private lemma lrH_mul (m n : ℕ) : lrH (m * n) = lrH m * lrH n := by
  by_cases hm : m = 0
  · subst hm
    simp [lrH_zero]
  · by_cases hn : n = 0
    · subst hn
      simp [lrH_zero]
    · have hU : (m * n).primeFactors = m.primeFactors ∪ n.primeFactors :=
        Nat.primeFactors_mul hm hn
      have hIff : (m * n ≠ 0 ∧ ∀ p ∈ (m * n).primeFactors, p % 4 ≠ 3) ↔
          (m ≠ 0 ∧ ∀ p ∈ m.primeFactors, p % 4 ≠ 3) ∧
          (n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p % 4 ≠ 3) := by
        rw [hU]
        constructor
        · rintro ⟨_, hH⟩
          exact ⟨⟨hm, fun p hp => hH p (𝔍.mpr (Or.inl hp))⟩,
            ⟨hn, fun p hp => hH p (𝔍.mpr (Or.inr hp))⟩⟩
        · rintro ⟨⟨hm', hHm⟩, ⟨hn', hHn⟩⟩
          refine ⟨mul_ne_zero hm' hn', fun p hp => ?_⟩
          rcases 𝔍.mp hp with h | h
          · exact hHm p h
          · exact hHn p h
      simp only [lrH, hIff]
      split_ifs with h1 h2 h3 <;> simp_all

private lemma lrH_log_eq {n : ℕ} (hn : 1 ≤ n) :
    lrH n * 𝒝 n
      = ∑ d ∈ n.divisors, 𝒜 d * lrH d * lrH (n / d) := by
  have hn0 : n ≠ 0 := by omega
  have hterm : ∀ d ∈ n.divisors, 𝒜 d * lrH d * lrH (n / d)
        = 𝒜 d * lrH n := by
    intro d hd
    have hdiv : d ∣ n := (𝕮.mp hd).1
    have hdeq : d * (n / d) = n := 𝕟 hdiv
    have hmul : lrH d * lrH (n / d) = lrH n := by
      rw [← lrH_mul, hdeq]
    calc 𝒜 d * lrH d * lrH (n / d)
        = 𝒜 d * (lrH d * lrH (n / d)) := by ring
      _ = 𝒜 d * lrH n := by rw [hmul]
  rw [𝒭 rfl hterm, ← 𝓫, 𝕩, mul_comm]

private lemma lrH_log_div_eq {n : ℕ} (hn : 1 ≤ n) :
    lrH n * 𝒝 n / (n : ℝ)
      = ∑ d ∈ n.divisors, (𝒜 d * lrH d / (d : ℝ)) *
        (lrH (n / d) / ((n / d : ℕ) : ℝ)) := by
  have hn0 : n ≠ 0 := by omega
  rw [lrH_log_eq hn, 𝕦]
  apply 𝒭 rfl
  intro d hd
  have hdiv : d ∣ n := (𝕮.mp hd).1
  have hdeq : d * (n / d) = n := 𝕟 hdiv
  have hcast : (d : ℝ) * (((n / d : ℕ)) : ℝ) = (n : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) hdeq
    rwa [Nat.cast_mul] at h
  have e : (𝒜 d * lrH d / (d : ℝ)) *
      (lrH (n / d) / (((n / d : ℕ)) : ℝ))
      = (𝒜 d * lrH d * lrH (n / d)) /
        ((d : ℝ) * (((n / d : ℕ)) : ℝ)) := by
    ring
  rw [e, hcast]

private lemma lr_sum_swap (F G : ℕ → ℝ) (hF : F 0 = 0) (hG : G 0 = 0)
    (x : ℝ) :
    ∑ n ∈ 𝒢 0 ⌊x⌋₊, ∑ d ∈ n.divisors, F d * G (n / d)
    = ∑ m ∈ 𝒢 0 ⌊x⌋₊, G m * ∑ d ∈ 𝒢 0 ⌊x / (m : ℝ)⌋₊, F d := by
  classical
  let F' : ArithmeticFunction ℝ := ⟨F, hF⟩
  let G' : ArithmeticFunction ℝ := ⟨G, hG⟩
  have hFG : ∀ n : ℕ, (F' * G') n = ∑ d ∈ n.divisors, F d * G (n / d) := by
    intro n
    calc (F' * G') n = ∑ x ∈ n.divisorsAntidiagonal, F x.1 * G x.2 := by
          rw [𝕭]
          apply 𝒭 rfl
          intro x _
          rfl
      _ = ∑ d ∈ n.divisors, F d * G (n / d) :=
          Nat.sum_divisorsAntidiagonal (fun a b => F a * G b)
  have hGF : ∀ n : ℕ, (G' * F') n = ∑ d ∈ n.divisors, F d * G (n / d) := by
    intro n
    have hcomm : G' * F' = F' * G' := mul_comm _ _
    rw [hcomm]
    exact hFG n
  calc ∑ n ∈ 𝒢 0 ⌊x⌋₊, ∑ d ∈ n.divisors, F d * G (n / d)
      = ∑ n ∈ 𝒢 0 ⌊x⌋₊, (G' * F') n := by
        apply 𝒭 rfl
        intro n _
        exact (hGF n).symm
    _ = ∑ n ∈ 𝒢 0 ⌊x⌋₊, G' n * ∑ m ∈ 𝒢 0 (⌊x⌋₊ / n), F' m := 𝕬 G' F' ⌊x⌋₊
    _ = ∑ m ∈ 𝒢 0 ⌊x⌋₊, G m * ∑ d ∈ 𝒢 0 ⌊x / (m : ℝ)⌋₊, F d := by
        apply 𝒭 rfl
        intro m _
        rw [← Nat.floor_div_natCast]
        rfl

/-- `H(x)`: count of `n ≤ x` with `lrH n = 1`. -/
private noncomputable def lrCount (x : ℝ) : ℝ :=
  ∑ n ∈ 𝒢 0 ⌊x⌋₊, lrH n

/-- `A(x)`: reciprocal sum of `lrH` over `n ≤ x`. -/
private noncomputable def lrA (x : ℝ) : ℝ :=
  ∑ n ∈ 𝒢 0 ⌊x⌋₊, lrH n / (n : ℝ)

/-- `ψ_h(y)`: von Mangoldt sum restricted by `lrH`. -/
private noncomputable def lrPsi (y : ℝ) : ℝ :=
  ∑ d ∈ 𝒢 0 ⌊y⌋₊, 𝒜 d * lrH d

/-- `M(y)`: reciprocal Mertens sum restricted by `lrH`. -/
private noncomputable def lrMert (y : ℝ) : ℝ :=
  ∑ d ∈ 𝒢 0 ⌊y⌋₊, 𝒜 d * lrH d / (d : ℝ)

/-- `J(x)`: log-weighted reciprocal sum. -/
private noncomputable def lrJ (x : ℝ) : ℝ :=
  ∑ n ∈ 𝒢 0 ⌊x⌋₊, (lrH n / (n : ℝ)) * 𝒝 (x / (n : ℝ))

private lemma lr_L_eq (x : ℝ) :
    ∑ n ∈ 𝒢 0 ⌊x⌋₊, lrH n * 𝒝 (n : ℝ)
    = ∑ m ∈ 𝒢 0 ⌊x⌋₊, lrH m * lrPsi (x / (m : ℝ)) := by
  have hF : (fun d : ℕ => 𝒜 d * lrH d) 0 = 0 := by
    simp [lrH_zero]
  have hterm : ∀ n ∈ 𝒢 0 ⌊x⌋₊, lrH n * 𝒝 (n : ℝ)
      = ∑ d ∈ n.divisors, (𝒜 d * lrH d) * lrH (n / d) := by
    intro n _
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [lrH_zero]
    · have hn1 : 1 ≤ n := 𝓦.mpr hn0
      exact lrH_log_eq hn1
  calc ∑ n ∈ 𝒢 0 ⌊x⌋₊, lrH n * 𝒝 (n : ℝ)
      = ∑ n ∈ 𝒢 0 ⌊x⌋₊,
        ∑ d ∈ n.divisors, (𝒜 d * lrH d) * lrH (n / d) := 𝒭 rfl hterm
    _ = ∑ m ∈ 𝒢 0 ⌊x⌋₊, lrH m *
        ∑ d ∈ 𝒢 0 ⌊x / (m : ℝ)⌋₊, 𝒜 d * lrH d :=
        lr_sum_swap _ _ hF lrH_zero x
    _ = ∑ m ∈ 𝒢 0 ⌊x⌋₊, lrH m * lrPsi (x / (m : ℝ)) := by
        apply 𝒭 rfl
        intro m _
        rw [lrPsi]

private lemma lr_logA_eq (x : ℝ) :
    ∑ n ∈ 𝒢 0 ⌊x⌋₊, lrH n * 𝒝 (n : ℝ) / (n : ℝ)
    = ∑ m ∈ 𝒢 0 ⌊x⌋₊, (lrH m / (m : ℝ)) * lrMert (x / (m : ℝ)) := by
  have hF : (fun d : ℕ => 𝒜 d * lrH d / (d : ℝ)) 0 = 0 := by
    simp [lrH_zero]
  have hG : (fun m : ℕ => lrH m / (m : ℝ)) 0 = 0 := by
    simp [lrH_zero]
  have hterm : ∀ n ∈ 𝒢 0 ⌊x⌋₊, lrH n * 𝒝 (n : ℝ) / (n : ℝ)
      = ∑ d ∈ n.divisors, (𝒜 d * lrH d / (d : ℝ)) *
        (lrH (n / d) / (((n / d : ℕ)) : ℝ)) := by
    intro n _
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [lrH_zero]
    · have hn1 : 1 ≤ n := 𝓦.mpr hn0
      exact lrH_log_div_eq hn1
  calc ∑ n ∈ 𝒢 0 ⌊x⌋₊, lrH n * 𝒝 (n : ℝ) / (n : ℝ)
      = ∑ n ∈ 𝒢 0 ⌊x⌋₊, ∑ d ∈ n.divisors,
        (𝒜 d * lrH d / (d : ℝ)) *
        (lrH (n / d) / (((n / d : ℕ)) : ℝ)) := 𝒭 rfl hterm
    _ = ∑ m ∈ 𝒢 0 ⌊x⌋₊, (lrH m / (m : ℝ)) *
        ∑ d ∈ 𝒢 0 ⌊x / (m : ℝ)⌋₊, 𝒜 d * lrH d / (d : ℝ) :=
        lr_sum_swap (fun d : ℕ => 𝒜 d * lrH d / (d : ℝ))
          (fun m : ℕ => lrH m / (m : ℝ)) hF hG x
    _ = ∑ m ∈ 𝒢 0 ⌊x⌋₊, (lrH m / (m : ℝ)) * lrMert (x / (m : ℝ)) := by
        apply 𝒭 rfl
        intro m _
        rw [lrMert]

private lemma lrCount_nonneg (x : ℝ) : 0 ≤ lrCount x := 𝓅 fun n _ => lrH_nonneg n

private lemma lrA_nonneg (x : ℝ) : 0 ≤ lrA x := by
  apply 𝓅
  intro n _
  exact div_nonneg (lrH_nonneg n) (𝒵 n)

private lemma lrPsi_nonneg (y : ℝ) : 0 ≤ lrPsi y := by
  apply 𝓅
  intro d _
  exact mul_nonneg 𝒷 (lrH_nonneg d)

private lemma lrA_mono : Monotone lrA := by
  intro x y hxy
  simp only [lrA]
  apply 𝒺
  · exact 𝓼 le_rfl (𝔈 hxy)
  · intro n _ _
    exact div_nonneg (lrH_nonneg n) (𝒵 n)

private lemma lrA_ge_one {x : ℝ} (hx : 1 ≤ x) : 1 ≤ lrA x := by
  have h1 : 1 ∈ 𝒢 0 ⌊x⌋₊ := by
    rw [𝒩]
    exact ⟨by omega, (𝓭 x).mpr hx⟩
  have h := 𝖙
    (fun n _ => div_nonneg (lrH_nonneg n) (𝒵 n)) h1
  simpa [lrH_one, lrA] using h

private lemma lrCount_le {y : ℝ} (hy : 0 ≤ y) : lrCount y ≤ y := by
  calc lrCount y = ∑ n ∈ 𝒢 0 ⌊y⌋₊, lrH n := rfl
    _ ≤ ∑ _n ∈ 𝒢 0 ⌊y⌋₊, (1 : ℝ) := 𝓆 fun n _ => lrH_le_one n
    _ = (⌊y⌋₊ : ℝ) := by simp [𝔧, 𝕸]
    _ ≤ y := 𝓎 hy

private lemma lrPsi_le_psi (y : ℝ) : lrPsi y ≤ Chebyshev.psi y := by
  simp only [lrPsi, Chebyshev.psi]
  apply 𝓆
  intro d _
  calc 𝒜 d * lrH d
      ≤ 𝒜 d * 1 :=
        mul_le_mul_of_nonneg_left (lrH_le_one d)
          𝒷
    _ = 𝒜 d := mul_one _

private lemma lrPsi_le_mul_self {y : ℝ} (hy : 0 ≤ y) :
    lrPsi y ≤ (𝒝 4 + 4) * y :=
  le_trans (lrPsi_le_psi y) (Chebyshev.psi_le_const_mul_self hy)

/-- `lrH` on a prime is determined by the residue of the prime mod 4. -/
private lemma lrH_prime_eq {p : ℕ} (hp : p.Prime) :
    lrH p = if p % 4 = 3 then 0 else 1 := by
  have hmem : ∀ q : ℕ, q ∈ p.primeFactors ↔ q = p := by
    intro q
    constructor
    · intro hq
      have hqP := 𝓔 hq
      have hqdvd := 𝔅 hq
      exact (𝕁 hqP hp).mp hqdvd
    · intro hq
      rw [hq]
      exact hp.mem_primeFactors_self
  unfold lrH
  by_cases h : p % 4 = 3
  · rw [if_pos h, if_neg]
    intro hc
    exact hc.2 p ((hmem p).mpr rfl) h
  · rw [if_neg h, if_pos]
    exact ⟨hp.ne_zero, fun q hq => by rw [(hmem q).mp hq]; exact h⟩

/-- The residue-class von Mangoldt function as an `if`. -/
private lemma lr_residueClass_eq (d : ℕ) :
    𝒞 (1 : ZMod 4) d
      = if (d : ZMod 4) = 1 then 𝒜 d else 0 := by
  change 𝕈 {n : ℕ | (n : ZMod 4) = (1 : ZMod 4)} _ _ = _
  split_ifs with h
  · have hm : d ∈ {n : ℕ | (n : ZMod 4) = (1 : ZMod 4)} := h
    exact 𝔝 hm _
  · have hm : d ∉ {n : ℕ | (n : ZMod 4) = (1 : ZMod 4)} := h
    exact 𝔓 hm _

/-- Pointwise comparison of `Λ · lrH ·` with the residue class of `1 mod 4`. -/
private lemma lr_resid_diff_le (d : ℕ) :
    |𝒜 d * lrH d - 𝒞 (1 : ZMod 4) d|
      ≤ (if d = 2 then 𝒝 2 else 0) +
        (if d.Prime then (0 : ℝ) else 𝒜 d) := by
  by_cases h2 : d = 2
  · subst h2
    have hΛ : 𝒜 2 = 𝒝 2 := 𝕪 𝕉
    have hH : lrH 2 = 1 := by
      rw [lrH_prime_eq 𝕉, if_neg (by decide)]
    have hr : 𝒞 (1 : ZMod 4) 2 = 0 := by
      rw [lr_residueClass_eq, if_neg (by decide)]
    rw [hΛ, hH, hr, if_pos rfl, if_pos 𝕉, mul_one, sub_zero,
      abs_of_nonneg (𝒸 (by norm_num))]
    exact le_add_of_nonneg_right le_rfl
  · by_cases hp : d.Prime
    · -- `d` is an odd prime: both sides agree.
      obtain rfl | hodd := hp.eq_two_or_odd'
      · exact absurd rfl h2
      · have hmod : d % 4 = 1 ∨ d % 4 = 3 := by
          have hlt : d % 4 < 4 := Nat.mod_lt d (by norm_num)
          have h2mod : d % 2 = 1 := Nat.odd_iff.mp hodd
          omega
        have hcast : (d : ZMod 4) = ((d % 4 : ℕ) : ZMod 4) :=
          (ZMod.natCast_mod d 4).symm
        have hΛr : 𝒜 d * lrH d
            = 𝒞 (1 : ZMod 4) d := by
          rw [lr_residueClass_eq, lrH_prime_eq hp]
          rcases hmod with h1 | h3
          · have hc : (d : ZMod 4) = 1 := by
              rw [hcast, h1]
              simp
            rw [if_neg (by omega : d % 4 ≠ 3), if_pos hc, mul_one]
          · have hc : (d : ZMod 4) ≠ 1 := by
              rw [hcast, h3]
              decide
            rw [if_pos h3, if_neg hc, mul_zero]
        rw [hΛr, sub_self, abs_zero, if_neg h2, if_pos hp]
        norm_num
    · -- `d` is not prime: both terms lie in `[0, Λ d]`.
      rw [if_neg h2, if_neg hp]
      have ha0 : 0 ≤ 𝒜 d * lrH d :=
        mul_nonneg 𝒷 (lrH_nonneg d)
      have ha1 : 𝒜 d * lrH d
          ≤ 𝒜 d := by
        calc 𝒜 d * lrH d
            ≤ 𝒜 d * 1 :=
              mul_le_mul_of_nonneg_left (lrH_le_one d)
                𝒷
          _ = 𝒜 d := mul_one _
      have hb0 : 0 ≤ 𝒞 (1 : ZMod 4) d := 𝒿 _ _
      have hb1 : 𝒞 (1 : ZMod 4) d
          ≤ 𝒜 d := 𝓮 _ _
      rw [abs_le]
      constructor <;> linarith

/-- For `t ≥ 1`, `log t` is at most four times `t ^ (1/4 : ℝ)`. -/
private lemma lr_log_le_four_rpow (t : ℝ) (ht : 1 ≤ t) :
    𝒝 t ≤ 4 * t ^ (1/4 : ℝ) := by
  have htpos : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one ht
  have h1 : 𝒝 (t ^ (1/4 : ℝ)) ≤ t ^ (1/4 : ℝ) := by
    have h := 𝔿 (𝕕 htpos (1/4 : ℝ))
    linarith
  have h2 : 𝒝 t = 4 * 𝒝 (t ^ (1/4 : ℝ)) := by
    have hlog := Ğ htpos (1/4 : ℝ)
    linarith
  linarith

/-- For `t ≥ 1`, `2 * √t * log t` is at most `8 * t ^ (3/4 : ℝ)`. -/
private lemma lr_two_sqrt_mul_log_le (t : ℝ) (ht : 1 ≤ t) :
    2 * 𝒣 t * 𝒝 t ≤ 8 * t ^ (3/4 : ℝ) := by
  have htpos : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one ht
  have hlog := lr_log_le_four_rpow t ht
  have h2nn : (0 : ℝ) ≤ 2 * t ^ (1/2 : ℝ) :=
    mul_nonneg (by norm_num) (𝔮 htpos.le _)
  have hmul := mul_le_mul_of_nonneg_left hlog h2nn
  have e_add : t ^ (1/2 : ℝ) * t ^ (1/4 : ℝ) = t ^ (3/4 : ℝ) := by
    rw [← 𝕅 htpos]
    congr 1
    norm_num
  rw [𝓻]
  calc 2 * t ^ (1/2 : ℝ) * 𝒝 t
      ≤ 2 * t ^ (1/2 : ℝ) * (4 * t ^ (1/4 : ℝ)) := hmul
    _ = 8 * t ^ (3/4 : ℝ) := by rw [← e_add]; ring

/-- Pointwise bound for the non-prime Abel integrand. -/
private lemma lr_psi_sub_theta_div_le (t : ℝ) (ht : 1 ≤ t) :
    (Chebyshev.psi t - Chebyshev.theta t) / t ^ 2 ≤ 8 * t ^ (-5/4 : ℝ) := by
  have hnn : 0 ≤ Chebyshev.psi t - Chebyshev.theta t := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
    exact 𝓅 fun n _ => 𝒷
  have hle := Chebyshev.psi_sub_theta_le ht
  have hnum := lr_two_sqrt_mul_log_le t ht
  calc (Chebyshev.psi t - Chebyshev.theta t) / t ^ 2
      ≤ (8 * t ^ (3/4 : ℝ)) / t ^ 2 :=
        div_le_div_of_nonneg_right (le_trans hle hnum) (sq_nonneg t)
    _ = 8 * t ^ (-5/4 : ℝ) := by
      rw [← Ě t 2, mul_div_assoc,
        ← 𝕄 (lt_of_lt_of_le zero_lt_one ht)]
      congr 1
      norm_num

/-- Monotonicity of `ψ - θ` (a sum of nonnegative terms over a growing set). -/
private lemma lr_psi_sub_theta_mono :
    Monotone (fun t => Chebyshev.psi t - Chebyshev.theta t) := by
  intro a b hab
  dsimp only
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,
    Chebyshev.psi_sub_theta_eq_sum_not_prime]
  apply 𝒺
  · intro n hn
    rw [𝒶] at hn ⊢
    exact ⟨𝓼 le_rfl (𝔈 hab) hn.1, hn.2⟩
  · intro n _ _
    exact 𝒷

/-- The reciprocal sum of `Λ` over non-primes is uniformly bounded. -/
private lemma lr_sum_not_prime_le :
    ∃ C : ℝ, ∀ y : ℝ, 1 ≤ y →
      ∑ n ∈ 𝒢 0 ⌊y⌋₊,
        (if n.Prime then (0 : ℝ) else 𝒜 n / (n : ℝ))
        ≤ C := by
  refine ⟨40, fun y hy => ?_⟩
  set c : ℕ → ℝ := fun n =>
    if n.Prime then (0 : ℝ) else 𝒜 n with hc
  have hcn : ∀ n : ℕ, c n =
      (if n.Prime then (0 : ℝ) else 𝒜 n) :=
    fun n => rfl
  have hc0 : c 0 = 0 := by
    rw [hcn, if_neg Nat.not_prime_zero, 𝕫, if_neg not_isPrimePow_zero]
  have hpart : ∀ t : ℝ, ∑ k ∈ 𝒳 0 ⌊t⌋₊, c k
      = Chebyshev.psi t - Chebyshev.theta t := by
    intro t
    rw [𝓺 (𝔊 _), 𝔒, hc0, zero_add,
      Chebyshev.psi_sub_theta_eq_sum_not_prime, 𝕚]
    refine 𝒭 rfl fun n _ => ?_
    rw [hcn]
    by_cases h : n.Prime
    · rw [if_pos h, if_neg (show ¬¬n.Prime from fun hn => hn h)]
    · rw [if_neg h, if_pos h]
  have hdiff : ∀ t ∈ Set.Icc (1 : ℝ) y,
      DifferentiableAt ℝ (fun t : ℝ => t⁻¹) t := by
    intro t ht
    rw [𝒾] at ht
    exact (hasDerivAt_inv
      (ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1))).differentiableAt
  have hint : 𝓉 (deriv fun t : ℝ => t⁻¹)
      (Set.Icc 1 y) 𝒱 := by
    rw [deriv_inv']
    apply ContinuousOn.integrableOn_Icc
    apply ContinuousOn.neg
    apply ContinuousOn.inv₀ (continuous_pow 2).continuousOn
    intro t ht
    rw [𝒾] at ht
    exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1))
  have hA := sum_mul_eq_sub_integral_mul₀ (f := fun t : ℝ => t⁻¹) c hc0 y hdiff hint
  beta_reduce at hA
  simp only [hpart] at hA
  have hLHS : (∑ k ∈ 𝒳 0 ⌊y⌋₊, (k : ℝ)⁻¹ * c k)
      = ∑ n ∈ 𝒢 0 ⌊y⌋₊,
        (if n.Prime then (0 : ℝ) else 𝒜 n / (n : ℝ)) := by
    rw [𝓺 (𝔊 _), 𝔒]
    simp only [𝔣, inv_zero, zero_mul, zero_add]
    refine 𝒭 rfl fun n _ => ?_
    rw [hcn, div_eq_mul_inv]
    by_cases h : n.Prime
    · rw [if_pos h, if_pos h, mul_zero]
    · rw [if_neg h, if_neg h, mul_comm]
  have hderiv : ∀ t ∈ Set.Ioc (1 : ℝ) y,
      deriv (fun t : ℝ => t⁻¹) t * (Chebyshev.psi t - Chebyshev.theta t)
      = -((Chebyshev.psi t - Chebyshev.theta t) / t ^ 2) := by
    intro t _
    rw [deriv_inv, neg_mul, inv_mul_eq_div]
  have hint2 : (∫ t in Set.Ioc (1 : ℝ) y,
      deriv (fun t : ℝ => t⁻¹) t * (Chebyshev.psi t - Chebyshev.theta t))
      = - ∫ t in Set.Ioc (1 : ℝ) y,
        (Chebyshev.psi t - Chebyshev.theta t) / t ^ 2 := by
    rw [← 𝔡]
    apply 𝓄 measurableSet_Ioc
    intro t ht
    rw [𝓣] at ht
    exact hderiv t ht
  rw [hLHS, hint2, sub_neg_eq_add] at hA
  have hB : y⁻¹ * (Chebyshev.psi y - Chebyshev.theta y) ≤ 8 := by
    have hle := Chebyshev.psi_sub_theta_le hy
    have hnum := lr_two_sqrt_mul_log_le y hy
    have hypos : (0 : ℝ) < y := lt_of_lt_of_le zero_lt_one hy
    have hle1 : y ^ (3/4 : ℝ) ≤ y := by
      calc y ^ (3/4 : ℝ) ≤ y ^ (1 : ℝ) := 𝔩 hy (by norm_num)
        _ = y := 𝔋 y
    have hle2 : y ^ (3/4 : ℝ) / y ≤ 1 := (div_le_one hypos).mpr hle1
    calc y⁻¹ * (Chebyshev.psi y - Chebyshev.theta y)
        ≤ y⁻¹ * (8 * y ^ (3/4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_trans hle hnum) (inv_nonneg.mpr hypos.le)
      _ = 8 * (y ^ (3/4 : ℝ) / y) := by ring
      _ ≤ 8 * 1 :=
          mul_le_mul_of_nonneg_left hle2 (by norm_num)
      _ = 8 := mul_one 8
  have h_int : 𝓉
      (fun t => (Chebyshev.psi t - Chebyshev.theta t) / t ^ 2)
      (Set.Ioc 1 y) 𝒱 := by
    have hfin : 𝒱 (Set.Ioc (1 : ℝ) y) < ⊤ := by
      rw [𝔳]
      exact 𝕆
    refine 𝔀 hfin ?_ 8 ?_
    · exact ((lr_psi_sub_theta_mono.measurable.div
        (measurable_id.pow_const 2)).aestronglyMeasurable)
    · filter_upwards [𝔛 measurableSet_Ioc] with t ht
      rw [𝓣] at ht
      have ht1 : 1 ≤ t := le_of_lt ht.1
      have hnn : 0 ≤ (Chebyshev.psi t - Chebyshev.theta t) / t ^ 2 := by
        apply div_nonneg _ (sq_nonneg t)
        rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
        exact 𝓅 fun n _ => 𝒷
      have hle := lr_psi_sub_theta_div_le t ht1
      have h54 : t ^ (-5/4 : ℝ) ≤ 1 := by
        calc t ^ (-5/4 : ℝ) ≤ t ^ (0 : ℝ) := 𝔩 ht1 (by norm_num)
          _ = 1 := ė t
      calc ‖(Chebyshev.psi t - Chebyshev.theta t) / t ^ 2‖
          = (Chebyshev.psi t - Chebyshev.theta t) / t ^ 2 := by
            rw [𝒯, abs_of_nonneg hnn]
        _ ≤ 8 * t ^ (-5/4 : ℝ) := hle
        _ ≤ 8 := by
            calc 8 * t ^ (-5/4 : ℝ) ≤ 8 * 1 :=
                  mul_le_mul_of_nonneg_left h54 (by norm_num)
              _ = 8 := mul_one 8
  have h_major : 𝓉 (fun t => 8 * t ^ (-5/4 : ℝ))
      (Set.Ioc 1 y) 𝒱 :=
    ((integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).mono_set
      𝓹).const_mul 8
  have hIval : (∫ t in Set.Ioc (1 : ℝ) y,
      (Chebyshev.psi t - Chebyshev.theta t) / t ^ 2)
      ≤ ∫ t in Set.Ioc (1 : ℝ) y, 8 * t ^ (-5/4 : ℝ) := 𝕻 h_int h_major measurableSet_Ioc
      (fun t ht => lr_psi_sub_theta_div_le t (le_of_lt (𝓣.mp ht).1))
  have hIoi_val : (∫ t in Set.Ioi (1 : ℝ), 8 * t ^ (-5/4 : ℝ)) = 32 := by
    have e : (-5/4 : ℝ) + 1 = -1/4 := by norm_num
    have hval : (∫ t in Set.Ioi (1 : ℝ), t ^ (-5/4 : ℝ)) = 4 := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one, e]
      simp only [Ĝ]
      norm_num
    calc (∫ t in Set.Ioi (1 : ℝ), 8 * t ^ (-5/4 : ℝ))
        = 8 * ∫ t in Set.Ioi (1 : ℝ), t ^ (-5/4 : ℝ) := by
          simp only [← smul_eq_mul]
          exact 𝓊 _ _
      _ = 32 := by rw [hval]; norm_num
  have hImono : (∫ t in Set.Ioc (1 : ℝ) y, 8 * t ^ (-5/4 : ℝ)) ≤ 32 := by
    calc (∫ t in Set.Ioc (1 : ℝ) y, 8 * t ^ (-5/4 : ℝ))
        ≤ ∫ t in Set.Ioi (1 : ℝ), 8 * t ^ (-5/4 : ℝ) := by
          have hIoi_int : 𝓉
              (fun t : ℝ => 8 * t ^ (-5/4 : ℝ))
              (Set.Ioi (1 : ℝ)) 𝒱 :=
            (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul 8
          apply 𝕺 hIoi_int _ _
          · filter_upwards [𝔛 measurableSet_Ioi]
              with t ht
            exact mul_nonneg (by norm_num)
              (𝔮
                (le_trans zero_le_one (le_of_lt (𝔉.mp ht))) _)
          · exact 𝖂 _ fun t ht => 𝓹 ht
      _ = 32 := hIoi_val
  have hfinal : y⁻¹ * (Chebyshev.psi y - Chebyshev.theta y) +
      (∫ t in Set.Ioc (1 : ℝ) y, (Chebyshev.psi t - Chebyshev.theta t) / t ^ 2)
      ≤ 40 := by
    calc _ ≤ 8 + ∫ t in Set.Ioc (1 : ℝ) y, 8 * t ^ (-5/4 : ℝ) :=
          add_le_add hB hIval
      _ ≤ 8 + 32 := add_le_add (le_refl 8) hImono
      _ = 40 := by norm_num
  rw [hA]
  exact hfinal

/-- Mertens bound for the `lrH`-restricted reciprocal sum. -/
private lemma lr_mertens :
    ∃ C : ℝ, ∀ y : ℝ, 1 ≤ y → |lrMert y - 1 / 2 * 𝒝 y| ≤ C := by
  have hne : NeZero 4 := ⟨by norm_num⟩
  obtain ⟨C₁, hC₁⟩ := Chebyshev.exists_abs_sum_residueClass_div_sub_log_le
    (q := 4) (1 : ZMod 4) isUnit_one
  obtain ⟨C₂, hC₂⟩ := lr_sum_not_prime_le
  have hφ : 𝕗 4 = 2 := by decide
  refine ⟨C₁ + (𝒝 2 / 2 + C₂), fun y hy => ?_⟩
  have hmain : ∀ d ∈ 𝒢 0 ⌊y⌋₊,
      |(𝒜 d * lrH d - 𝒞 (1 : ZMod 4) d) / (d : ℝ)|
      ≤ (if d = 2 then 𝒝 2 / 2 else 0) +
        (if d.Prime then (0 : ℝ)
          else 𝒜 d / (d : ℝ)) := by
    intro d hd
    have hd1 : 1 ≤ d := (𝒩.mp hd).1
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have h := lr_resid_diff_le d
    have hdiv : |(𝒜 d * lrH d - 𝒞 (1 : ZMod 4) d) / (d : ℝ)|
        = |𝒜 d * lrH d - 𝒞 (1 : ZMod 4) d| / (d : ℝ) := by
      rw [abs_div, abs_of_nonneg hdpos.le]
    have e : ((if d = 2 then 𝒝 2 else 0) +
          (if d.Prime then (0 : ℝ) else 𝒜 d)) / (d : ℝ)
        = (if d = 2 then 𝒝 2 / 2 else 0) +
          (if d.Prime then (0 : ℝ) else 𝒜 d / (d : ℝ)) := by
      by_cases h : d.Prime
      · rw [if_pos h, if_pos h]
        by_cases h2 : d = 2
        · subst h2
          rw [if_pos rfl, if_pos rfl]
          ring
        · rw [if_neg h2, if_neg h2, zero_add, zero_div]
      · rw [if_neg h, if_neg h]
        by_cases h2 : d = 2
        · subst h2
          rw [if_pos rfl, if_pos rfl]
          ring
        · rw [if_neg h2, if_neg h2, zero_add, zero_add]
    rw [hdiv]
    exact le_trans (div_le_div_of_nonneg_right h hdpos.le) (le_of_eq e)
  have hsum : ∑ d ∈ 𝒢 0 ⌊y⌋₊,
      |(𝒜 d * lrH d - 𝒞 (1 : ZMod 4) d) / (d : ℝ)|
      ≤ 𝒝 2 / 2 + C₂ := by
    calc _ ≤ ∑ d ∈ 𝒢 0 ⌊y⌋₊,
          ((if d = 2 then 𝒝 2 / 2 else 0) +
           (if d.Prime then (0 : ℝ)
             else 𝒜 d / (d : ℝ))) := 𝓆 fun d hd => hmain d hd
      _ = (∑ d ∈ 𝒢 0 ⌊y⌋₊, (if d = 2 then 𝒝 2 / 2 else 0)) +
          (∑ d ∈ 𝒢 0 ⌊y⌋₊,
            (if d.Prime then (0 : ℝ)
              else 𝒜 d / (d : ℝ))) := 𝔐
      _ ≤ 𝒝 2 / 2 + C₂ := by
          apply add_le_add _ (hC₂ y hy)
          simp only [𝕖]
          split_ifs with hmem
          · exact le_refl _
          · exact div_nonneg (𝒸 (by norm_num)) (by norm_num)
  have hrfl : lrMert y =
      ∑ d ∈ 𝒢 0 ⌊y⌋₊, 𝒜 d * lrH d / (d : ℝ) := rfl
  have hdiff_sum : (∑ d ∈ 𝒢 0 ⌊y⌋₊, 𝒜 d * lrH d / (d : ℝ)) -
      (∑ n ∈ 𝒢 0 ⌊y⌋₊, 𝒞 (1 : ZMod 4) n / (n : ℝ))
      = ∑ d ∈ 𝒢 0 ⌊y⌋₊,
        (𝒜 d * lrH d - 𝒞 (1 : ZMod 4) d) / (d : ℝ) := by
    rw [← 𝓌]
    apply 𝒭 rfl
    intro d _
    rw [sub_div]
  have hM : |lrMert y - (∑ n ∈ 𝒢 0 ⌊y⌋₊, 𝒞 (1 : ZMod 4) n / (n : ℝ))|
      ≤ 𝒝 2 / 2 + C₂ := by
    rw [hrfl, hdiff_sum]
    exact le_trans (𝓠 _ _) hsum
  have hN5a : |(∑ n ∈ 𝒢 0 ⌊y⌋₊, 𝒞 (1 : ZMod 4) n / (n : ℝ)) -
      1 / 2 * 𝒝 y| ≤ C₁ := by
    have h := hC₁ y hy
    rw [hφ, Nat.cast_two] at h
    rwa [show 𝒝 y / 2 = 1 / 2 * 𝒝 y from by ring] at h
  calc |lrMert y - 1 / 2 * 𝒝 y|
      = |(lrMert y - (∑ n ∈ 𝒢 0 ⌊y⌋₊, 𝒞 (1                                                    : ZMod 4) n / (n : ℝ))) +
        ((∑ n ∈ 𝒢 0 ⌊y⌋₊, 𝒞 (1 : ZMod 4) n / (n : ℝ)) -
          1 / 2 * 𝒝 y)| := by
        congr 1
        ring
    _ ≤ |lrMert y - (∑ n ∈ 𝒢 0 ⌊y⌋₊, 𝒞 (1 : ZMod 4) n / (n : ℝ))| +
        |(∑ n ∈ 𝒢 0 ⌊y⌋₊, 𝒞 (1 : ZMod 4) n / (n : ℝ)) -
          1 / 2 * 𝒝 y| := abs_add_le _ _
    _ ≤ (𝒝 2 / 2 + C₂) + C₁ := add_le_add hM hN5a
    _ = C₁ + (𝒝 2 / 2 + C₂) := by ring

/-- The difference between `lrPsi` and the residue-class psi is at most
`log 2 + (ψ - θ)`. -/
private lemma lr_psi_diff_le (y : ℝ) :
    |lrPsi y - Chebyshev.psiResidueClass (1 : ZMod 4) y|
      ≤ 𝒝 2 + (Chebyshev.psi y - Chebyshev.theta y) := by
  have e : lrPsi y - Chebyshev.psiResidueClass (1 : ZMod 4) y
      = ∑ d ∈ 𝒢 0 ⌊y⌋₊, (𝒜 d * lrH d - 𝒞 (1 : ZMod 4) d) := by
    unfold lrPsi Chebyshev.psiResidueClass
    rw [← 𝓌]
  have hnp : ∀ z : ℝ, ∑ d ∈ 𝒢 0 ⌊z⌋₊,
        (if d.Prime then (0 : ℝ) else 𝒜 d)
      = Chebyshev.psi z - Chebyshev.theta z := by
    intro z
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, 𝕚]
    refine 𝒭 rfl fun d _ => ?_
    by_cases h : d.Prime
    · rw [if_pos h, if_neg (show ¬¬d.Prime from fun hn => hn h)]
    · rw [if_neg h, if_pos h]
  have h2part : ∑ d ∈ 𝒢 0 ⌊y⌋₊, (if d = 2 then 𝒝 2 else 0)
      ≤ 𝒝 2 := by
    simp only [𝕖]
    split_ifs with hmem
    · exact le_refl _
    · exact 𝒸 (by norm_num)
  rw [e]
  calc |∑ d ∈ 𝒢 0 ⌊y⌋₊, (𝒜 d * lrH d - 𝒞 (1 : ZMod 4) d)|
      ≤ ∑ d ∈ 𝒢 0 ⌊y⌋₊, |𝒜 d * lrH d - 𝒞 (1 : ZMod 4) d| := 𝓠 _ _
    _ ≤ ∑ d ∈ 𝒢 0 ⌊y⌋₊, ((if d = 2 then 𝒝 2 else 0) +
        (if d.Prime then (0 : ℝ) else 𝒜 d)) := 𝓆 fun d _ => lr_resid_diff_le d
    _ = (∑ d ∈ 𝒢 0 ⌊y⌋₊, (if d = 2 then 𝒝 2 else 0)) +
        (∑ d ∈ 𝒢 0 ⌊y⌋₊,
          (if d.Prime then (0 : ℝ) else 𝒜 d)) := 𝔐
    _ ≤ 𝒝 2 + (Chebyshev.psi y - Chebyshev.theta y) :=
        add_le_add h2part (le_of_eq (hnp y))

/-- The normalized error between `lrPsi` and the residue-class psi tends to zero. -/
private lemma lr_psi_err_tendsto :
    𝒥 (fun y => (lrPsi y -
      Chebyshev.psiResidueClass (1 : ZMod 4) y) / y)
      𝒤 (nhds 0) := by
  have hbound : ∀ᶠ y in 𝒤,
      ‖(lrPsi y - Chebyshev.psiResidueClass (1 : ZMod 4) y) / y‖
        ≤ 𝒝 2 / y + 8 * y ^ (-1/4 : ℝ) := by
    filter_upwards [𝒧 1] with y hy
    have hypos : (0 : ℝ) < y := lt_of_lt_of_le zero_lt_one hy
    have h1 := lr_psi_diff_le y
    have h2 := Chebyshev.psi_sub_theta_le hy
    have h3 := lr_two_sqrt_mul_log_le y hy
    have e1 : y ^ (3/4 : ℝ) / y = y ^ (-1/4 : ℝ) := by
      have h3 : (3/4 : ℝ) - 1 = -1/4 := by norm_num
      rw [← h3, 𝕄 hypos, 𝔋]
    rw [𝒯, abs_div, abs_of_nonneg hypos.le]
    calc |lrPsi y - Chebyshev.psiResidueClass (1 : ZMod 4) y| / y
        ≤ (𝒝 2 + 8 * y ^ (3/4 : ℝ)) / y := by
          apply div_le_div_of_nonneg_right _ hypos.le
          linarith [h1, h2, h3]
      _ = 𝒝 2 / y + 8 * y ^ (-1/4 : ℝ) := by
          rw [add_div, mul_div_assoc, e1]
  have hg : 𝒥 (fun y : ℝ => 𝒝 2 / y + 8 * y ^ (-1/4 : ℝ))
      𝒤 (nhds 0) := by
    have h1 : 𝒥 (fun y : ℝ => 𝒝 2 / y) 𝒤 (nhds 0) := by
      simpa [div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero.const_mul (𝒝 2))
    have h2 : 𝒥 (fun y : ℝ => 8 * y ^ (-1/4 : ℝ))
        𝒤 (nhds 0) := by
      have h := (tendsto_rpow_neg_atTop
        (show (0 : ℝ) < 1 / 4 by norm_num)).const_mul 8
      have e : ((-1/4 : ℝ)) = -((1/4 : ℝ)) := by norm_num
      rw [e]
      simpa using h
    simpa using h1.add h2
  exact squeeze_zero_norm' hbound hg

/-- `lrPsi y / y` tends to `1 / 2`. -/
private lemma lr_psi_tendsto :
    𝒥 (fun y => lrPsi y / y) 𝒤 (nhds (1 / 2 : ℝ)) := by
  have hne : NeZero 4 := ⟨by norm_num⟩
  have hPNT := Chebyshev.tendsto_psiResidueClass_div_self (1 : ZMod 4) isUnit_one
  have hφ : 𝕗 4 = 2 := by decide
  have eφ : ((𝕗 4 : ℝ))⁻¹ = 1 / 2 := by
    rw [hφ]
    norm_num
  rw [eφ] at hPNT
  have heq : (fun y => lrPsi y / y) =ᶠ[𝒤]
      (fun y => (lrPsi y - Chebyshev.psiResidueClass (1 : ZMod 4) y) / y +
        Chebyshev.psiResidueClass (1 : ZMod 4) y / y) := by
    filter_upwards with y
    rw [sub_div]
    ring
  have hlim := lr_psi_err_tendsto.add hPNT
  rw [show (0 : ℝ) + 1 / 2 = 1 / 2 from by ring] at hlim
  exact 𝔆 heq.symm hlim

/-- `J` is close to `(2/3) A log`: the Mertens error propagates. -/
private lemma lr_J_near :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |lrJ x - 2 / 3 * lrA x * 𝒝 x| ≤ 2 / 3 * C * lrA x := by
  obtain ⟨C, hC⟩ := lr_mertens
  refine ⟨C, fun x hx => ?_⟩
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx
  have hm : ∀ m ∈ 𝒢 0 ⌊x⌋₊,
      |lrMert (x / (m : ℝ)) - 1 / 2 * 𝒝 (x / (m : ℝ))| ≤ C := by
    intro m hmem
    have hm1 : 1 ≤ m := (𝒩.mp hmem).1
    have hmx : (m : ℝ) ≤ x := by
      have h1 : m ≤ ⌊x⌋₊ := (𝒩.mp hmem).2
      exact le_trans (by exact_mod_cast h1) (𝓎 (by linarith : (0 : ℝ) ≤ x))
    have hpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hge : 1 ≤ x / (m : ℝ) := by
      rw [le_div_iff₀ hpos]
      simpa using hmx
    exact hC _ hge
  have hR : |∑ m ∈ 𝒢 0 ⌊x⌋₊, (lrH m / (m : ℝ)) *
      (lrMert (x / (m : ℝ)) - 1 / 2 * 𝒝 (x / (m : ℝ)))| ≤ C * lrA x := by
    calc _ ≤ ∑ m ∈ 𝒢 0 ⌊x⌋₊,
          |(lrH m / (m : ℝ)) *
            (lrMert (x / (m : ℝ)) - 1 / 2 * 𝒝 (x / (m : ℝ)))| := 𝓠 _ _
      _ ≤ ∑ m ∈ 𝒢 0 ⌊x⌋₊,
          (lrH m / (m : ℝ)) * C := by
          apply 𝓆
          intro m hmem
          calc |(lrH m / (m : ℝ)) *
              (lrMert (x / (m : ℝ)) - 1 / 2 * 𝒝 (x / (m : ℝ)))|
              = (lrH m / (m : ℝ)) *
                |lrMert (x / (m : ℝ)) - 1 / 2 * 𝒝 (x / (m : ℝ))| := by
                rw [abs_mul, abs_of_nonneg
                  (div_nonneg (lrH_nonneg m) (𝒵 m))]
            _ ≤ (lrH m / (m : ℝ)) * C :=
                mul_le_mul_of_nonneg_left (hm m hmem)
                  (div_nonneg (lrH_nonneg m) (𝒵 m))
      _ = C * lrA x := by
          have hrfl : lrA x = ∑ m ∈ 𝒢 0 ⌊x⌋₊, lrH m / (m : ℝ) := rfl
          rw [← 𝓫, ← hrfl]
          ring
  have hsplit : (∑ m ∈ 𝒢 0 ⌊x⌋₊,
      (lrH m / (m : ℝ)) * lrMert (x / (m : ℝ)))
      = 1 / 2 * lrJ x + ∑ m ∈ 𝒢 0 ⌊x⌋₊, (lrH m / (m : ℝ)) *
        (lrMert (x / (m : ℝ)) - 1 / 2 * 𝒝 (x / (m : ℝ))) := by
    have hJ2 : (∑ m ∈ 𝒢 0 ⌊x⌋₊,
        (lrH m / (m : ℝ)) * (1 / 2 * 𝒝 (x / (m : ℝ)))) = 1 / 2 * lrJ x := by
      have hJ : lrJ x =
          ∑ m ∈ 𝒢 0 ⌊x⌋₊, (lrH m / (m : ℝ)) * 𝒝 (x / (m : ℝ)) := rfl
      rw [hJ, 𝔵]
      apply 𝒭 rfl
      intro m _
      ring
    calc (∑ m ∈ 𝒢 0 ⌊x⌋₊, (lrH m / (m : ℝ)) * lrMert (x / (m : ℝ)))
        = ∑ m ∈ 𝒢 0 ⌊x⌋₊, ((lrH m / (m : ℝ)) *
          (1 / 2 * 𝒝 (x / (m : ℝ))) + (lrH m / (m : ℝ)) *
          (lrMert (x / (m : ℝ)) - 1 / 2 * 𝒝 (x / (m : ℝ)))) := 𝒭 rfl fun m _ => by ring
      _ = (∑ m ∈ 𝒢 0 ⌊x⌋₊, (lrH m / (m          : ℝ)) *
          (1 / 2 * 𝒝 (x / (m        : ℝ)))) +
          ∑ m ∈ 𝒢 0 ⌊x⌋₊, (lrH m / (m : ℝ)) *
          (lrMert (x / (m : ℝ)) - 1 / 2 * 𝒝 (x / (m : ℝ))) := 𝔐
      _ = 1 / 2 * lrJ x + ∑ m ∈ 𝒢 0 ⌊x⌋₊, (lrH m / (m : ℝ)) *
          (lrMert (x / (m : ℝ)) - 1 / 2 * 𝒝 (x / (m : ℝ))) := by
          rw [hJ2]
  have hAJ : (∑ n ∈ 𝒢 0 ⌊x⌋₊, lrH n * 𝒝 (n : ℝ) / (n : ℝ))
      = lrA x * 𝒝 x - lrJ x := by
    have hJ : lrJ x = ∑ n ∈ 𝒢 0 ⌊x⌋₊,
        (lrH n / (n : ℝ)) * 𝒝 (x / (n : ℝ)) := rfl
    have hA : lrA x = ∑ n ∈ 𝒢 0 ⌊x⌋₊, lrH n / (n : ℝ) := rfl
    rw [hJ, hA, 𝓫, ← 𝓌]
    apply 𝒭 rfl
    intro n hmem
    by_cases hn : n = 0
    · subst hn
      simp [lrH_zero]
    · have hnpos : (0 : ℝ) < (n : ℝ) := by
        exact_mod_cast 𝓐 hn
      rw [𝓍 (ne_of_gt hxpos) (ne_of_gt hnpos)]
      ring
  have hRe : (lrA x * 𝒝 x - lrJ x) - 1 / 2 * lrJ x
      = ∑ m ∈ 𝒢 0 ⌊x⌋₊, (lrH m / (m : ℝ)) *
        (lrMert (x / (m : ℝ)) - 1 / 2 * 𝒝 (x / (m : ℝ))) := by
    have h1 := lr_logA_eq x
    rw [hAJ] at h1
    rw [h1, hsplit]
    ring
  rw [← hRe] at hR
  have hRw : lrJ x - 2 / 3 * lrA x * 𝒝 x
      = -((2 / 3) * ((lrA x * 𝒝 x - lrJ x) - 1 / 2 * lrJ x)) := by
    ring
  rw [hRw, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  calc 2 / 3 * |(lrA x * 𝒝 x - lrJ x) - 1 / 2 * lrJ x|
      ≤ 2 / 3 * (C * lrA x) :=
        mul_le_mul_of_nonneg_left hR (by norm_num)
    _ = 2 / 3 * C * lrA x := by ring

/-- Increment bounds for `J`: splitting the sum at `⌊x⌋₊`. -/
private lemma lr_J_increment {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    lrA x * 𝒝 (y / x) ≤ lrJ y - lrJ x ∧
      lrJ y - lrJ x ≤ lrA y * 𝒝 (y / x) := by
  have hy : 1 ≤ y := le_trans hx hxy
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx
  have hypos : (0 : ℝ) < y := lt_of_lt_of_le zero_lt_one hy
  have hle : ⌊x⌋₊ ≤ ⌊y⌋₊ := 𝔈 hxy
  have hJx : lrJ x = ∑ n ∈ 𝒢 0 ⌊x⌋₊,
      (lrH n / (n : ℝ)) * 𝒝 (x / (n : ℝ)) := rfl
  have hJy : lrJ y = ∑ n ∈ 𝒢 0 ⌊y⌋₊,
      (lrH n / (n : ℝ)) * 𝒝 (y / (n : ℝ)) := rfl
  have hAx : lrA x = ∑ n ∈ 𝒢 0 ⌊x⌋₊, lrH n / (n : ℝ) := rfl
  have hAy : lrA y = ∑ n ∈ 𝒢 0 ⌊y⌋₊, lrH n / (n : ℝ) := rfl
  have hsplitJ : (∑ n ∈ 𝒢 0 ⌊y⌋₊,
      (lrH n / (n : ℝ)) * 𝒝 (y / (n : ℝ)))
      = (∑ n ∈ 𝒢 0 ⌊x⌋₊, (lrH n / (n : ℝ)) * 𝒝 (y / (n : ℝ))) +
        ∑ n ∈ 𝒢 ⌊x⌋₊ ⌊y⌋₊,
          (lrH n / (n : ℝ)) * 𝒝 (y / (n : ℝ)) :=
    (𝔶 _ (𝔊 _) hle).symm
  have hsplitA : (∑ n ∈ 𝒢 0 ⌊y⌋₊, lrH n / (n : ℝ))
      = (∑ n ∈ 𝒢 0 ⌊x⌋₊, lrH n / (n : ℝ)) +
        ∑ n ∈ 𝒢 ⌊x⌋₊ ⌊y⌋₊, lrH n / (n : ℝ) :=
    (𝔶 _ (𝔊 _) hle).symm
  have hlogyx : 𝒝 (y / x) = 𝒝 y - 𝒝 x := 𝓍 (ne_of_gt hypos) (ne_of_gt hxpos)
  have hmain : ∀ n ∈ 𝒢 0 ⌊x⌋₊,
      (lrH n / (n : ℝ)) * 𝒝 (y / (n : ℝ)) -
        (lrH n / (n : ℝ)) * 𝒝 (x / (n : ℝ))
      = (lrH n / (n : ℝ)) * 𝒝 (y / x) := by
    intro n hmem
    have hn1 : 1 ≤ n := (𝒩.mp hmem).1
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    rw [𝓍 (ne_of_gt hypos) (ne_of_gt hnpos), 𝓍 (ne_of_gt hxpos) (ne_of_gt hnpos), hlogyx]
    ring
  have hRnn : 0 ≤ ∑ n ∈ 𝒢 ⌊x⌋₊ ⌊y⌋₊,
      (lrH n / (n : ℝ)) * 𝒝 (y / (n : ℝ)) := by
    apply 𝓅
    intro n hmem
    have hn1 : 1 ≤ n := by
      have h1 : ⌊x⌋₊ < n := (𝒩.mp hmem).1
      have h2 : 1 ≤ ⌊x⌋₊ := (𝓭 x).mpr hx
      omega
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hny : (n : ℝ) ≤ y := by
      have h1 : n ≤ ⌊y⌋₊ := (𝒩.mp hmem).2
      exact le_trans (by exact_mod_cast h1) (𝓎 (by linarith : (0 : ℝ) ≤ y))
    have hlog : 0 ≤ 𝒝 (y / (n : ℝ)) := by
      apply 𝒸
      rw [le_div_iff₀ hnpos]
      simpa using hny
    exact mul_nonneg (div_nonneg (lrH_nonneg n) (𝒵 n)) hlog
  have hRle : (∑ n ∈ 𝒢 ⌊x⌋₊ ⌊y⌋₊,
      (lrH n / (n : ℝ)) * 𝒝 (y / (n : ℝ)))
      ≤ (∑ n ∈ 𝒢 ⌊x⌋₊ ⌊y⌋₊, lrH n / (n : ℝ)) * 𝒝 (y / x) := by
    rw [𝓫]
    apply 𝓆
    intro n hmem
    have hn1 : 1 ≤ n := by
      have h1 : ⌊x⌋₊ < n := (𝒩.mp hmem).1
      have h2 : 1 ≤ ⌊x⌋₊ := (𝓭 x).mpr hx
      omega
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hnx : x < (n : ℝ) := by
      have h1 : ⌊x⌋₊ < n := (𝒩.mp hmem).1
      have hN : ⌊x⌋₊ + 1 ≤ n := h1
      have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hN
      have h3 : x < (⌊x⌋₊ : ℝ) + 1 := 𝔂 x
      linarith
    have hny : (n : ℝ) ≤ y := by
      have h1 : n ≤ ⌊y⌋₊ := (𝒩.mp hmem).2
      exact le_trans (by exact_mod_cast h1) (𝓎 (by linarith : (0 : ℝ) ≤ y))
    have hfrac : y / (n : ℝ) ≤ y / x :=
      (div_le_div_iff_of_pos_left hypos hnpos hxpos).mpr hnx.le
    have hlog : 𝒝 (y / (n : ℝ)) ≤ 𝒝 (y / x) := 𝓧 (div_pos hypos hnpos) hfrac
    exact mul_le_mul_of_nonneg_left hlog
      (div_nonneg (lrH_nonneg n) (𝒵 n))
  have hdiff : (∑ n ∈ 𝒢 0 ⌊x⌋₊,
      (lrH n / (n : ℝ)) * 𝒝 (y / (n : ℝ))) -
      (∑ n ∈ 𝒢 0 ⌊x⌋₊, (lrH n / (n : ℝ)) * 𝒝 (x / (n : ℝ)))
      = lrA x * 𝒝 (y / x) := by
    rw [← 𝓌]
    have hcongr : (∑ n ∈ 𝒢 0 ⌊x⌋₊,
        ((lrH n / (n : ℝ)) * 𝒝 (y / (n : ℝ)) -
          (lrH n / (n : ℝ)) * 𝒝 (x / (n : ℝ))))
        = ∑ n ∈ 𝒢 0 ⌊x⌋₊, (lrH n / (n : ℝ)) * 𝒝 (y / x) := 𝒭 rfl fun n hmem => hmain n hmem
    rw [hcongr, ← 𝓫, hAx]
  have hR_eq : lrA y - lrA x
      = ∑ n ∈ 𝒢 ⌊x⌋₊ ⌊y⌋₊, lrH n / (n : ℝ) := by
    rw [hAy, hAx, hsplitA, add_sub_cancel_left]
  have hJyJx : lrJ y - lrJ x = lrA x * 𝒝 (y / x) +
      ∑ n ∈ 𝒢 ⌊x⌋₊ ⌊y⌋₊,
        (lrH n / (n : ℝ)) * 𝒝 (y / (n : ℝ)) := by
    rw [hJy, hJx, hsplitJ]
    linear_combination hdiff
  rw [hJyJx]
  constructor
  · exact le_add_of_nonneg_right hRnn
  · have hRR : (∑ n ∈ 𝒢 ⌊x⌋₊ ⌊y⌋₊,
        (lrH n / (n : ℝ)) * 𝒝 (y / (n : ℝ)))
        ≤ (lrA y - lrA x) * 𝒝 (y / x) := by
      rw [hR_eq]
      calc (∑ n ∈ 𝒢 ⌊x⌋₊ ⌊y⌋₊,
            (lrH n / (n : ℝ)) * 𝒝 (y / (n : ℝ)))
          ≤ (∑ n ∈ 𝒢 ⌊x⌋₊ ⌊y⌋₊, lrH n / (n : ℝ)) * 𝒝 (y / x) :=
            hRle
        _ = (∑ n ∈ 𝒢 ⌊x⌋₊ ⌊y⌋₊, lrH n / (n : ℝ)) * 𝒝 (y / x) :=
            rfl
    calc lrA x * 𝒝 (y / x) +
        (∑ n ∈ 𝒢 ⌊x⌋₊ ⌊y⌋₊,
          (lrH n / (n : ℝ)) * 𝒝 (y / (n : ℝ)))
        ≤ lrA x * 𝒝 (y / x) + (lrA y - lrA x) * 𝒝 (y / x) :=
          add_le_add (le_refl _) hRR
      _ = lrA y * 𝒝 (y / x) := by ring

/-- For `|t| ≤ 1/2`, `|log (1 + t) - t| ≤ 2 t²`. -/
private lemma lr_log_one_add_le (t : ℝ) (ht : |t| ≤ 1 / 2) :
    |𝒝 (1 + t) - t| ≤ 2 * t ^ 2 := by
  have h1 : |(-t)| < 1 := by
    rw [abs_neg]
    linarith
  have h := Ħ h1 1
  simp only [𝖕, 𝔣, zero_add, div_one, pow_one,
    sub_neg_eq_add] at h
  have h2 : |-t + 𝒝 (1 + t)| = |𝒝 (1 + t) - t| := by
    congr 1
    ring
  rw [h2] at h
  have ht2 : |-t| ^ 2 = t ^ 2 := by rw [abs_neg, sq_abs]
  have hden : (1 : ℝ) / 2 ≤ 1 - |-t| := by
    rw [abs_neg]
    have := abs_nonneg t
    linarith
  have hpos : (0 : ℝ) < 1 - |-t| := by linarith
  have hle : t ^ 2 / (1 - |-t|) ≤ t ^ 2 / (1 / 2) := by
    rw [div_eq_mul_one_div, div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
    simpa using one_div_le_one_div_of_le (by norm_num) hden
  have hexp : |-t| ^ (1 + 1) = t ^ 2 := ht2
  rw [hexp] at h
  calc |𝒝 (1 + t) - t| ≤ t ^ 2 / (1 - |-t|) := h
    _ ≤ t ^ 2 / (1 / 2) := hle
    _ = 2 * t ^ 2 := by ring

/-- From a uniform increment bound, the log-scale sequence is Cauchy and
`u k / k ^ (3/2 : ℝ)` converges to a positive limit. -/
private lemma lr_growth_limit (u : ℕ → ℝ) (hpos : ∀ k : ℕ, 1 ≤ k → 0 < u k)
    (K : ℝ) (hK : 0 ≤ K) (k₂ : ℕ)
    (hincr : ∀ k : ℕ, k₂ ≤ k →
      |𝒝 (u (k + 1)) - 𝒝 (u k)
        - 3 / 2 * (𝒝 (((k + 1 : ℕ)) : ℝ) - 𝒝 (k : ℝ))|
      ≤ (4 * K ^ 2 + K + 12) / (k : ℝ) ^ 2) :
    ∃ L : ℝ, 0 < L ∧
      𝒥 (fun k : ℕ => u k / (k : ℝ) ^ (3 / 2 : ℝ))
        𝒤 (nhds L) := by
  -- The log-scale sequence `v` is Cauchy via summable increments.
  set v : ℕ → ℝ := fun k => 𝒝 (u k) - 3 / 2 * 𝒝 (k : ℝ) with hvdef
  have hK' : (0 : ℝ) ≤ 4 * K ^ 2 + K + 12 := by nlinarith [sq_nonneg K, hK]
  have hF : Summable (fun n : ℕ => (4 * K ^ 2 + K + 12 : ℝ) / (n : ℝ) ^ 2) := by
    have hS : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      𝔁.mpr (by norm_num)
    have hM := hS.mul_left (4 * K ^ 2 + K + 12)
    refine hM.congr fun n => ?_
    rw [mul_one_div]
  have hG : Summable (fun j : ℕ => (4 * K ^ 2 + K + 12 : ℝ) / (((j + k₂ : ℕ)) : ℝ) ^ 2) :=
    (summable_nat_add_iff k₂).mpr hF
  have hdist : Summable (fun j : ℕ => dist (v (j + k₂)) (v (j + k₂ + 1))) := by
    refine hG.of_nonneg_of_le (fun j => dist_nonneg) fun j => ?_
    have hk : k₂ ≤ j + k₂ := Nat.le_add_left _ _
    have h := hincr (j + k₂) hk
    rw [dist_eq_norm, 𝒯]
    have e : v (j + k₂) - v (j + k₂ + 1)
        = -(𝒝 (u (j + k₂ + 1)) - 𝒝 (u (j + k₂))
          - 3 / 2 * (𝒝 (((j + k₂ + 1 : ℕ)) : ℝ)
            - 𝒝 (((j + k₂ : ℕ)) : ℝ))) := by
      simp only [hvdef]
      ring
    rw [e, abs_neg]
    have hcast2 : ((j + k₂ + 1 : ℕ)) = (j + k₂) + 1 := rfl
    rw [hcast2]
    exact h
  have hshift : CauchySeq (fun j : ℕ => v (j + k₂)) := by
    have hD : Summable (fun j : ℕ => dist ((fun j => v (j + k₂)) j)
        ((fun j => v (j + k₂)) j.succ)) := by
      have e : (fun j : ℕ => dist ((fun j => v (j + k₂)) j)
            ((fun j => v (j + k₂)) j.succ))
            = (fun j : ℕ => dist (v (j + k₂)) (v (j + k₂ + 1))) := by
        funext j
        simp only [Nat.succ_eq_add_one]
        rw [Nat.add_right_comm j 1 k₂]
      rw [e]
      exact hdist
    exact cauchySeq_of_summable_dist hD
  obtain ⟨ℓ, hℓ⟩ := cauchySeq_tendsto_of_complete hshift
  have hv_lim : 𝒥 v 𝒤 (nhds ℓ) := by
    have hiff := tendsto_add_atTop_iff_nat (l := nhds ℓ) (f := v) k₂
    exact hiff.mp hℓ
  -- Exponentiate back.
  have hexp_lim : 𝒥 (fun k : ℕ => 𝒠 (v k))
      𝒤 (nhds (𝒠 ℓ)) :=
    (𝓯.tendsto ℓ).comp hv_lim
  have heq : (fun k : ℕ => 𝒠 (v k)) =ᶠ[𝒤]
      (fun k : ℕ => u k / (k : ℝ) ^ (3 / 2 : ℝ)) := by
    filter_upwards [𝒧 1] with k hk
    have huk : 0 < u k := hpos k hk
    have hsk : (0 : ℝ) < (k : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one hk
    have eexp : 𝒠 (3 / 2 * 𝒝 (k : ℝ)) = (k : ℝ) ^ (3 / 2 : ℝ) := by
      rw [ě hsk]
      congr 1
      ring
    simp only [hvdef]
    rw [sub_eq_add_neg, 𝓒, 𝔥 huk, ģ, eexp]
    simp only [div_eq_mul_inv]
  refine ⟨𝒠 ℓ, 𝒹 ℓ, ?_⟩
  exact hexp_lim.congr' heq

/-- Abstract growth lemma: ratios `1 + 3/(2k)` up to `K/k²` force
`u k / k ^ (3/2 : ℝ)` to converge to a positive limit. -/
private lemma lr_growth (u : ℕ → ℝ) (hpos : ∀ k : ℕ, 1 ≤ k → 0 < u k)
    (K : ℝ) (hK : 0 ≤ K) (k₀ : ℕ) (hk₀ : 1 ≤ k₀)
    (hstep : ∀ k : ℕ, k₀ ≤ k →
      |u (k + 1) / u k - (1 + 3 / (2 * (k : ℝ)))| ≤ K / (k : ℝ) ^ 2) :
    ∃ L : ℝ, 0 < L ∧
      𝒥 (fun k : ℕ => u k / (k : ℝ) ^ (3 / 2 : ℝ))
        𝒤 (nhds L) := by
  have hbase1 : 𝒥 (fun k : ℕ => ((k : ℝ) ^ (-1 : ℝ)))
      𝒤 (nhds 0) :=
    (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 by norm_num)).comp
      tendsto_natCast_atTop_atTop
  have hbase2 : 𝒥 (fun k : ℕ => ((k : ℝ) ^ (-2 : ℝ)))
      𝒤 (nhds 0) :=
    (tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 by norm_num)).comp
      tendsto_natCast_atTop_atTop
  have h1 : 𝒥 (fun k : ℕ => 3 / (2 * (k : ℝ)))
      𝒤 (nhds 0) := by
    have e : (fun k : ℕ => 3 / (2 * (k : ℝ)))
        = (fun k : ℕ => (3 / 2 : ℝ) * (k : ℝ) ^ (-1 : ℝ)) := by
      funext k
      rw [Ę]
      ring
    rw [e]
    simpa using hbase1.const_mul (3 / 2 : ℝ)
  have h2 : 𝒥 (fun k : ℕ => K / (k : ℝ) ^ 2)
      𝒤 (nhds 0) := by
    have e : (fun k : ℕ => K / (k : ℝ) ^ 2)
        = (fun k : ℕ => K * (k : ℝ) ^ (-2 : ℝ)) := by
      funext k
      rw [ę (𝒵 k), 𝕯, div_eq_mul_inv]
    rw [e]
    simpa using hbase2.const_mul K
  have hzev : 𝒥 (fun k : ℕ => 3 / (2 * (k : ℝ)) + K / (k : ℝ) ^ 2)
      𝒤 (nhds 0) := by
    simpa using h1.add h2
  obtain ⟨k₁, hk₁⟩ := 𝓳.mp
    (hzev.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  set k₂ := max k₁ (max k₀ 2) with hk₂
  have hk₂₀ : k₀ ≤ k₂ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hk₂₁ : k₁ ≤ k₂ := le_max_left _ _
  have hk₂pos : 1 ≤ k₂ := le_trans hk₀ hk₂₀
  have hk₂two : 2 ≤ k₂ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hsmall : ∀ k : ℕ, k₂ ≤ k →
      3 / (2 * (k : ℝ)) + K / (k : ℝ) ^ 2 < 1 / 2 :=
    fun k hk => hk₁ k (le_trans hk₂₁ hk)
  have hkr : ∀ k : ℕ, k₂ ≤ k → (0 : ℝ) < (k : ℝ) := by
    intro k hk
    have h1k : 1 ≤ k := le_trans hk₂pos hk
    exact_mod_cast lt_of_lt_of_le zero_lt_one h1k
  have h1k : ∀ k : ℕ, k₂ ≤ k → (1 : ℝ) ≤ (k : ℝ) := by
    intro k hk
    exact_mod_cast le_trans hk₂pos hk
  have hudev : ∀ k : ℕ, k₂ ≤ k →
      |u (k + 1) / u k - 1 - 3 / (2 * (k : ℝ))| ≤ K / (k : ℝ) ^ 2 := by
    intro k hk
    have h := hstep k (le_trans hk₂₀ hk)
    have e : u (k + 1) / u k - 1 - 3 / (2 * (k : ℝ))
        = u (k + 1) / u k - (1 + 3 / (2 * (k : ℝ))) := by ring
    rw [e]
    exact h
  have htnn : ∀ k : ℕ, k₂ ≤ k → 0 ≤ 3 / (2 * (k : ℝ)) := by
    intro k hk
    exact div_nonneg (by norm_num)
      (mul_nonneg (by norm_num) (le_of_lt (hkr k hk)))
  have htbound : ∀ k : ℕ, k₂ ≤ k → |u (k + 1) / u k - 1| ≤ 1 / 2 := by
    intro k hk
    have e : u (k + 1) / u k - 1
        = (u (k + 1) / u k - 1 - 3 / (2 * (k : ℝ))) + 3 / (2 * (k : ℝ)) := by
      ring
    calc |u (k + 1) / u k - 1|
        = |(u (k + 1) / u k - 1 - 3 / (2 * (k : ℝ))) + 3 / (2 * (k : ℝ))| := by
          rw [← e]
      _ ≤ |u (k + 1) / u k - 1 - 3 / (2 * (k : ℝ))| + |3 / (2 * (k : ℝ))| :=
          abs_add_le _ _
      _ = |u (k + 1) / u k - 1 - 3 / (2 * (k : ℝ))| + 3 / (2 * (k : ℝ)) := by
          rw [abs_of_nonneg (htnn k hk)]
      _ ≤ K / (k : ℝ) ^ 2 + 3 / (2 * (k : ℝ)) := by
          exact add_le_add (hudev k hk) le_rfl
      _ = 3 / (2 * (k : ℝ)) + K / (k : ℝ) ^ 2 := by ring
      _ ≤ 1 / 2 := le_of_lt (hsmall k hk)
  have hinvbound : ∀ k : ℕ, k₂ ≤ k → |1 / (k : ℝ)| ≤ 1 / 2 := by
    intro k hk
    have hsk := hkr k hk
    have h2k : (2 : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast le_trans hk₂two hk
    rw [abs_of_nonneg (le_of_lt (div_pos one_pos hsk))]
    calc 1 / (k : ℝ) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) h2k
      _ = 1 / 2 := rfl
  have hsq2 : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
    intro a b
    nlinarith [sq_nonneg (a - b)]
  have htsq : ∀ k : ℕ, k₂ ≤ k →
      (u (k + 1) / u k - 1) ^ 2 ≤ (2 * K ^ 2 + 9 / 2) / (k : ℝ) ^ 2 := by
    intro k hk
    have hB := hudev k hk
    have hsk := hkr k hk
    have hs1 := h1k k hk
    have hsq : (u (k + 1) / u k - 1) ^ 2
        ≤ 2 * (u (k + 1) / u k - 1 - 3 / (2 * (k : ℝ))) ^ 2
          + 2 * (3 / (2 * (k : ℝ))) ^ 2 := by
      have h := hsq2 (u (k + 1) / u k - 1 - 3 / (2 * (k : ℝ)))
        (3 / (2 * (k : ℝ)))
      have e : (u (k + 1) / u k - 1 - 3 / (2 * (k : ℝ)))
          + 3 / (2 * (k : ℝ)) = u (k + 1) / u k - 1 := by ring
      rwa [e] at h
    have hKnn : 0 ≤ K / (k : ℝ) ^ 2 := div_nonneg hK (sq_nonneg _)
    have hB2 : (u (k + 1) / u k - 1 - 3 / (2 * (k : ℝ))) ^ 2
        ≤ (K / (k : ℝ) ^ 2) ^ 2 := by
      have h2 : |u (k + 1) / u k - 1 - 3 / (2 * (k : ℝ))|
          ≤ |K / (k : ℝ) ^ 2| := by
        rw [abs_of_nonneg hKnn]
        exact hB
      exact sq_le_sq.mpr h2
    have h44 : (K / (k : ℝ) ^ 2) ^ 2 ≤ K ^ 2 / (k : ℝ) ^ 2 := by
      have h1sq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
        nlinarith [sq_nonneg ((k : ℝ) - 1), hs1]
      have hKs : K / (k : ℝ) ^ 2 ≤ K := div_le_self hK h1sq
      calc (K / (k : ℝ) ^ 2) ^ 2
          = (K / (k : ℝ) ^ 2) * (K / (k : ℝ) ^ 2) := pow_two _
        _ ≤ (K / (k : ℝ) ^ 2) * K :=
            mul_le_mul_of_nonneg_left hKs hKnn
        _ = K ^ 2 / (k : ℝ) ^ 2 := by ring
    have h32 : (3 / (2 * (k : ℝ))) ^ 2 = (9 / 4) / (k : ℝ) ^ 2 := by
      rw [div_pow, show (3 : ℝ) ^ 2 = 9 by norm_num,
        show (2 * (k : ℝ)) ^ 2 = 4 * (k : ℝ) ^ 2 by ring]
      ring
    have hfin : 2 * ((K / (k : ℝ) ^ 2) ^ 2) + 2 * ((9 / 4) / (k : ℝ) ^ 2)
        ≤ (2 * K ^ 2 + 9 / 2) / (k : ℝ) ^ 2 := by
      have h2a := mul_le_mul_of_nonneg_left h44 (show (0 : ℝ) ≤ 2 by norm_num)
      have e : 2 * (K ^ 2 / (k : ℝ) ^ 2) + 2 * ((9 / 4) / (k : ℝ) ^ 2)
          = (2 * K ^ 2 + 9 / 2) / (k : ℝ) ^ 2 := by ring
      linarith
    linarith [hsq, hB2, h32, hfin]
  have htri : ∀ a b c : ℝ, |a + b - c| ≤ |a| + |b| + |c| := by
    intro a b c
    calc |a + b - c| = |(a + b) + (-c)| := by rw [sub_eq_add_neg]
      _ ≤ |a + b| + |-c| := abs_add_le _ _
      _ = |a + b| + |c| := by rw [abs_neg]
      _ ≤ (|a| + |b|) + |c| := by
          have h := abs_add_le a b
          linarith
      _ = |a| + |b| + |c| := by ring
  have hincr : ∀ k : ℕ, k₂ ≤ k →
      |𝒝 (u (k + 1)) - 𝒝 (u k)
        - 3 / 2 * (𝒝 (((k + 1 : ℕ)) : ℝ) - 𝒝 (k : ℝ))|
      ≤ (4 * K ^ 2 + K + 12) / (k : ℝ) ^ 2 := by
    intro k hk
    have huk : 0 < u k := hpos k (le_trans hk₂pos hk)
    have huk1 : 0 < u (k + 1) :=
      hpos (k + 1) (by omega)
    have hsk := hkr k hk
    have hcast : (((k + 1 : ℕ)) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have e1 : 𝒝 (u (k + 1)) - 𝒝 (u k)
        = 𝒝 (u (k + 1) / u k) :=
      (𝓍 (ne_of_gt huk1) (ne_of_gt huk)).symm
    have e2 : 𝒝 (((k + 1 : ℕ)) : ℝ) - 𝒝 (k : ℝ)
        = 𝒝 (1 + 1 / (k : ℝ)) := by
      have hpos1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith [hsk]
      rw [hcast, ← 𝓍 (ne_of_gt hpos1) (ne_of_gt hsk)]
      congr 1
      rw [add_div, div_self (ne_of_gt hsk)]
    have e3 : 𝒝 (u (k + 1) / u k)
        = 𝒝 (1 + (u (k + 1) / u k - 1)) := by
      congr 1
      ring
    have key : 𝒝 (u (k + 1)) - 𝒝 (u k)
        - 3 / 2 * (𝒝 (((k + 1 : ℕ)) : ℝ) - 𝒝 (k : ℝ))
        = (𝒝 (1 + (u (k + 1) / u k - 1)) - (u (k + 1) / u k - 1))
          + (u (k + 1) / u k - 1 - 3 / (2 * (k : ℝ)))
          - 3 / 2 * (𝒝 (1 + 1 / (k : ℝ)) - 1 / (k : ℝ)) := by
      rw [e1, e2, e3]
      ring
    have hA : |𝒝 (1 + (u (k + 1) / u k - 1)) - (u (k + 1) / u k - 1)|
        ≤ 2 * (u (k + 1) / u k - 1) ^ 2 :=
      lr_log_one_add_le _ (htbound k hk)
    have hB : |u (k + 1) / u k - 1 - 3 / (2 * (k : ℝ))| ≤ K / (k : ℝ) ^ 2 :=
      hudev k hk
    have hC : |𝒝 (1 + 1 / (k : ℝ)) - 1 / (k : ℝ)|
        ≤ 2 * (1 / (k : ℝ)) ^ 2 :=
      lr_log_one_add_le _ (hinvbound k hk)
    have hC2 : (1 / (k : ℝ)) ^ 2 = 1 / (k : ℝ) ^ 2 := by
      rw [div_pow, one_pow]
    have htsqk := htsq k hk
    rw [key]
    have hmul : |3 / 2 * (𝒝 (1 + 1 / (k : ℝ)) - 1 / (k : ℝ))|
        = 3 / 2 * |𝒝 (1 + 1 / (k : ℝ)) - 1 / (k : ℝ)| := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]
    have hle : |(𝒝 (1 + (u (k + 1) / u k - 1)) - (u (k + 1) / u k - 1))
          + (u (k + 1) / u k - 1 - 3 / (2 * (k : ℝ)))
          - 3 / 2 * (𝒝 (1 + 1 / (k : ℝ)) - 1 / (k : ℝ))|
        ≤ |𝒝 (1 + (u (k + 1) / u k - 1)) - (u (k + 1) / u k - 1)|
          + |u (k + 1) / u k - 1 - 3 / (2 * (k : ℝ))|
          + |3 / 2 * (𝒝 (1 + 1 / (k : ℝ)) - 1 / (k : ℝ))| :=
      htri _ _ _
    rw [hmul] at hle
    -- Clear denominators by multiplying with `S = (k:ℝ)^2 > 0`.
    have hS : (0 : ℝ) < (k : ℝ) ^ 2 := pow_pos hsk 2
    have hSne : (k : ℝ) ^ 2 ≠ 0 := ne_of_gt hS
    have gA : |𝒝 (1 + (u (k + 1) / u k - 1)) - (u (k + 1) / u k - 1)|
          * (k : ℝ) ^ 2
        ≤ 2 * ((u (k + 1) / u k - 1) ^ 2 * (k : ℝ) ^ 2) := by
      have h := mul_le_mul_of_nonneg_right hA hS.le
      linarith [h]
    have gB : |u (k + 1) / u k - 1 - 3 / (2 * (k : ℝ))| * (k : ℝ) ^ 2 ≤ K := by
      have h := mul_le_mul_of_nonneg_right hB hS.le
      rwa [div_mul_cancel₀ _ hSne] at h
    have gC : |𝒝 (1 + 1 / (k : ℝ)) - 1 / (k : ℝ)| * (k : ℝ) ^ 2 ≤ 2 := by
      have h := mul_le_mul_of_nonneg_right hC hS.le
      have e : (2 * (1 / (k : ℝ)) ^ 2) * (k : ℝ) ^ 2 = 2 := by
        rw [hC2, mul_assoc, div_mul_cancel₀ _ hSne, mul_one]
      rwa [e] at h
    have gt : (u (k + 1) / u k - 1) ^ 2 * (k : ℝ) ^ 2 ≤ 2 * K ^ 2 + 9 / 2 := by
      have h := mul_le_mul_of_nonneg_right htsqk hS.le
      rwa [div_mul_cancel₀ _ hSne] at h
    have gV : |(𝒝 (1 + (u (k + 1) / u k - 1)) - (u (k + 1) / u k - 1))
          + (u (k + 1) / u k - 1 - 3 / (2 * (k : ℝ)))
          - 3 / 2 * (𝒝 (1 + 1 / (k : ℝ)) - 1 / (k : ℝ))| * (k : ℝ) ^ 2
        ≤ 4 * K ^ 2 + K + 12 := by
      have hstep := mul_le_mul_of_nonneg_right hle hS.le
      have e : (|𝒝 (1 + (u (k + 1) / u k - 1)) - (u (k + 1) / u k - 1)|
            + |u (k + 1) / u k - 1 - 3 / (2 * (k : ℝ))|
            + 3 / 2 * |𝒝 (1 + 1 / (k : ℝ)) - 1 / (k : ℝ)|) * (k : ℝ) ^ 2
          = |𝒝 (1 + (u (k + 1) / u k - 1)) - (u (k + 1) / u k - 1)|
            * (k : ℝ) ^ 2
            + |u (k + 1) / u k - 1 - 3 / (2 * (k : ℝ))| * (k : ℝ) ^ 2
            + 3 / 2 * (|𝒝 (1 + 1 / (k : ℝ)) - 1 / (k : ℝ)|
              * (k : ℝ) ^ 2) := by
        ring
      have h2 : 2 * ((u (k + 1) / u k - 1) ^ 2 * (k : ℝ) ^ 2)
          ≤ 2 * (2 * K ^ 2 + 9 / 2) := by
        linarith [gt]
      linarith [hstep, e, gA, gB, gC, h2]
    exact (le_div_iff₀ hS).mpr gV
  exact lr_growth_limit u hpos K hK k₂ hincr

/-- `B(x)`: the `k`-sum in the two-squares decomposition. -/
private noncomputable def lrB (x : ℝ) : ℝ :=
  ∑ k ∈ 𝒢 0 ⌊x⌋₊, lrG k * lrCount (x / (k : ℝ) ^ 2)

/-- `lrH n = 1` unfolds to the defining condition. -/
private lemma lrH_eq_one {n : ℕ} :
    lrH n = 1 ↔ n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p % 4 ≠ 3 := by
  unfold lrH
  by_cases h : n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p % 4 ≠ 3 <;> simp [h]

/-- `lrG k = 1` unfolds to the defining condition. -/
private lemma lrG_eq_one {k : ℕ} :
    lrG k = 1 ↔ k ≠ 0 ∧ ∀ p ∈ k.primeFactors, p % 4 = 3 := by
  unfold lrG
  by_cases h : k ≠ 0 ∧ ∀ p ∈ k.primeFactors, p % 4 = 3 <;> simp [h]

/-- `lrH` takes only the values `0` and `1`. -/
private lemma lrH_01 (n : ℕ) : lrH n = 0 ∨ lrH n = 1 := by
  unfold lrH
  split_ifs <;> simp

/-- `lrG` takes only the values `0` and `1`. -/
private lemma lrG_01 (k : ℕ) : lrG k = 0 ∨ lrG k = 1 := by
  unfold lrG
  split_ifs <;> simp

/-- A product `k ^ 2 * m` with `lrH m = 1` is a sum of two squares
(the `k ^ 2` part always contributes even valuations). -/
private lemma lr_sq_mul_mem {k m : ℕ} (hk0 : k ≠ 0) (hm0 : m ≠ 0)
    (hm : lrH m = 1) :
    ∃ a b : ℕ, k ^ 2 * m = a ^ 2 + b ^ 2 := by
  rw [𝔃]
  intro q hq hq3
  have hqP : q.Prime := 𝓔 hq
  have : Fact q.Prime := ⟨hqP⟩
  have hqm : ¬ q ∣ m := by
    intro hdvd
    have hmem : q ∈ m.primeFactors := 𝓋.mpr ⟨hqP, hdvd, hm0⟩
    exact (lrH_eq_one.mp hm).2 q hmem hq3
  have h1 : padicValNat q m = 0 := padicValNat.eq_zero_of_not_dvd hqm
  have h2 : padicValNat q (k ^ 2 * m) = 2 * padicValNat q k := by
    rw [padicValNat.mul (pow_ne_zero 2 hk0) hm0, padicValNat.pow, h1, add_zero]
  rw [h2]
  exact ⟨padicValNat q k, by ring⟩

/-- Uniqueness of the `k ^ 2 * m` decomposition. -/
private lemma lr_sq_mul_inj {k m k' m' : ℕ} (hk0 : k ≠ 0) (hm0 : m ≠ 0)
    (hk0' : k' ≠ 0) (hm0' : m' ≠ 0)
    (hk : lrG k = 1) (hm : lrH m = 1) (hk' : lrG k' = 1) (hm' : lrH m' = 1)
    (h : k ^ 2 * m = k' ^ 2 * m') : k = k' ∧ m = m' := by
  have hkk : k = k' := by
    apply Nat.eq_of_factorization_eq hk0 hk0'
    intro p
    by_cases hpP : p.Prime
    · have : Fact p.Prime := ⟨hpP⟩
      have hval : padicValNat p (k ^ 2 * m) = padicValNat p (k' ^ 2 * m') := by
        rw [h]
      rw [padicValNat.mul (pow_ne_zero 2 hk0) hm0, padicValNat.pow,
        padicValNat.mul (pow_ne_zero 2 hk0') hm0', padicValNat.pow] at hval
      by_cases hp3 : p % 4 = 3
      · have hvm : padicValNat p m = 0 := by
          apply padicValNat.eq_zero_of_not_dvd
          intro hdvd
          have hmem : p ∈ m.primeFactors :=
            𝓋.mpr ⟨hpP, hdvd, hm0⟩
          exact (lrH_eq_one.mp hm).2 p hmem hp3
        have hvm' : padicValNat p m' = 0 := by
          apply padicValNat.eq_zero_of_not_dvd
          intro hdvd
          have hmem : p ∈ m'.primeFactors :=
            𝓋.mpr ⟨hpP, hdvd, hm0'⟩
          exact (lrH_eq_one.mp hm').2 p hmem hp3
        have hkk2 : padicValNat p k = padicValNat p k' := by omega
        rw [𝓩 _ hpP, 𝓩 _ hpP, hkk2]
      · have hvk : padicValNat p k = 0 := by
          apply padicValNat.eq_zero_of_not_dvd
          intro hdvd
          have hmem : p ∈ k.primeFactors :=
            𝓋.mpr ⟨hpP, hdvd, hk0⟩
          exact hp3 ((lrG_eq_one.mp hk).2 p hmem)
        have hvk' : padicValNat p k' = 0 := by
          apply padicValNat.eq_zero_of_not_dvd
          intro hdvd
          have hmem : p ∈ k'.primeFactors :=
            𝓋.mpr ⟨hpP, hdvd, hk0'⟩
          exact hp3 ((lrG_eq_one.mp hk').2 p hmem)
        rw [𝓩 _ hpP, 𝓩 _ hpP, hvk, hvk']
    · rw [𝔞 _ hpP, 𝔞 _ hpP]
  refine ⟨hkk, ?_⟩
  rw [hkk] at h
  exact mul_left_cancel₀ (pow_ne_zero 2 hk0') h

/-- Every positive sum of two squares splits as `k ^ 2 * m` with `lrG k = lrH m = 1`. -/
private lemma lr_exists_sq_mul {n : ℕ} (hn1 : 1 ≤ n)
    (hsq : ∃ a b : ℕ, n = a ^ 2 + b ^ 2) :
    ∃ k m : ℕ, 1 ≤ k ∧ 1 ≤ m ∧ lrG k = 1 ∧ lrH m = 1 ∧ k ^ 2 * m = n := by
  have hn0 : n ≠ 0 := by omega
  have hchar := 𝔃.mp hsq
  set S : Finset ℕ := n.primeFactors.filter (fun p => p % 4 = 3) with hSdef
  set k : ℕ := ∏ p ∈ S, p ^ (n.factorization p / 2) with hkdef
  have hmemS : ∀ p ∈ S, p.Prime ∧ p % 4 = 3 := by
    intro p hp
    have hpf : p ∈ n.primeFactors := 𝓰 p hp
    exact ⟨𝓔 hpf, (𝒶.mp hp).2⟩
  have heven : ∀ p ∈ S, Even (n.factorization p) := by
    intro p hp
    have hpf : p ∈ n.primeFactors := 𝓰 p hp
    have hpp := (hmemS p hp).1
    rw [𝓩 n hpp]
    exact hchar p hpf (hmemS p hp).2
  have hksq : k ^ 2 = ∏ p ∈ S, p ^ (n.factorization p) := by
    rw [hkdef, pow_two, ← 𝖜]
    apply 𝖝 rfl
    intro p hp
    obtain ⟨t, ht⟩ := heven p hp
    have hv2 : n.factorization p / 2 = t := by omega
    rw [hv2, ← pow_add, ← ht]
  have hprod_eq : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n := by
    have h := Nat.prod_factorization_pow_eq_self hn0
    rwa [Nat.prod_factorization_eq_prod_primeFactors] at h
  have hdvd : k ^ 2 ∣ n := by
    have hsub : S ⊆ n.primeFactors := 𝕎 _ _
    have h := 𝖚 hsub (f := fun p => p ^ (n.factorization p))
    rw [mul_comm] at h
    have h2 : k ^ 2 ∣ ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
      rw [hksq]
      exact ⟨∏ x ∈ n.primeFactors \ S, x ^ (n.factorization x), h.symm⟩
    rwa [hprod_eq] at h2
  obtain ⟨m, hm⟩ := hdvd
  have hk0 : k ≠ 0 := by
    rw [hkdef]
    apply 𝖛.mpr
    intro p hp
    have hpp := (hmemS p hp).1
    exact pow_ne_zero _ (ne_of_gt hpp.pos)
  have hk1 : 1 ≤ k := 𝓐 hk0
  have hkm_eq : k ^ 2 * m = n := hm.symm
  have hm0 : m ≠ 0 := by
    intro hcon
    apply hn0
    calc n = k ^ 2 * m := hm
      _ = 0 := by rw [hcon, mul_zero]
  have hm1 : 1 ≤ m := 𝓐 hm0
  have hGk : lrG k = 1 := by
    rw [lrG_eq_one]
    refine ⟨hk0, fun q hq => ?_⟩
    have hqP : q.Prime := 𝓔 hq
    have hqdvd : q ∣ k := 𝔅 hq
    rw [hkdef] at hqdvd
    obtain ⟨p, hpS, hqp⟩ :=
      (Nat.prime_iff.mp hqP).dvd_finsetProd_iff _ |>.mp hqdvd
    have hqp2 : q ∣ p := hqP.dvd_of_dvd_pow hqp
    have hpP : p.Prime := (hmemS p hpS).1
    have hqp3 : q = p := (𝕁 hqP hpP).mp hqp2
    rw [hqp3]
    exact (hmemS p hpS).2
  have hHm : lrH m = 1 := by
    rw [lrH_eq_one]
    refine ⟨hm0, fun q hq => ?_⟩
    have hqP : q.Prime := 𝓔 hq
    have hqdvd : q ∣ m := 𝔅 hq
    intro hq3
    have hmn : m ∣ n := by
      have h := dvd_mul_left m (k ^ 2)
      rwa [hkm_eq] at h
    have hqn : q ∣ n := dvd_trans hqdvd hmn
    have hmem_n : q ∈ n.primeFactors := 𝓋.mpr ⟨hqP, hqn, hn0⟩
    have hqS : q ∈ S := 𝒶.mpr ⟨hmem_n, hq3⟩
    have hpow_dvd_k2 : q ^ (n.factorization q) ∣ k ^ 2 := by
      rw [hksq]
      exact ă _ hqS
    have hpow_dvd_m : q ^ (m.factorization q) ∣ m := Nat.ordProj_dvd m q
    have hmul_dvd : q ^ (n.factorization q) * q ^ (m.factorization q) ∣ k ^ 2 * m :=
      mul_dvd_mul hpow_dvd_k2 hpow_dvd_m
    rw [hkm_eq] at hmul_dvd
    rw [← pow_add] at hmul_dvd
    have hle : n.factorization q + m.factorization q ≤ n.factorization q :=
      (𝔖 hqP hn0).mp hmul_dvd
    have hposv : 1 ≤ m.factorization q := by
      have hqdvd1 : q ^ 1 ∣ m := by rwa [pow_one]
      exact (𝔖 hqP hm0).mp hqdvd1
    omega
  exact ⟨k, m, hk1, hm1, hGk, hHm, hkm_eq⟩

/-- Decomposition of the two-squares count: the number of `n ≤ x`, `n ≥ 1`,
that are a sum of two squares equals `B(x)`. -/
private lemma lr_twoSq_count_eq {x : ℝ} (hx : 0 ≤ x) :
    ((𝓥 (fun n : ℕ => ∃ a b : ℕ, n = a ^ 2 + b ^ 2)
      (𝒢 0 ⌊x⌋₊)).card : ℝ) = lrB x := by
  classical
  set T : Finset (Σ _ : ℕ, ℕ) := (𝒢 0 ⌊x⌋₊).sigma
    (fun k => (𝒢 0 ⌊x⌋₊).filter
      (fun m => lrG k = 1 ∧ lrH m = 1 ∧ k ^ 2 * m ≤ ⌊x⌋₊)) with hTdef
  have himg : ā (fun p : Σ _ : ℕ, ℕ => p.1 ^ 2 * p.2) T
      = 𝓥 (fun n : ℕ => ∃ a b : ℕ, n = a ^ 2 + b ^ 2)
        (𝒢 0 ⌊x⌋₊) := by
    ext n
    simp only [𝖟, 𝒶]
    constructor
    · rintro ⟨⟨k, m⟩, hkm, rfl⟩
      obtain ⟨hkI, hmF⟩ := 𝔎.mp hkm
      obtain ⟨hmI, hGk, hHm, hle⟩ := 𝒶.mp hmF
      obtain ⟨hk0, hkN⟩ := 𝒩.mp hkI
      obtain ⟨hm0, hmN⟩ := 𝒩.mp hmI
      have hk0k : 0 < k := hk0
      have hm0m : 0 < m := hm0
      have hpos : 0 < k ^ 2 * m :=
        Nat.mul_pos (pow_pos hk0k 2) hm0m
      refine ⟨𝒩.mpr ⟨hpos, hle⟩,
        lr_sq_mul_mem (ne_of_gt hk0k) (ne_of_gt hm0m) hHm⟩
    · rintro ⟨hnI, hsq⟩
      obtain ⟨hn0, hnN⟩ := 𝒩.mp hnI
      obtain ⟨k, m, hk1, hm1, hGk, hHm, hkm⟩ := lr_exists_sq_mul hn0 hsq
      have hpos : 0 < k ^ 2 * m := by
        rw [hkm]
        omega
      have hk_le : k ≤ k ^ 2 * m := 𝕊 hpos ⟨k * m, by ring⟩
      have hm_le : m ≤ k ^ 2 * m := 𝕊 hpos ⟨k ^ 2, by ring⟩
      refine ⟨⟨k, m⟩, ?_, hkm⟩
      rw [hTdef]
      refine 𝔎.mpr ⟨𝒩.mpr ⟨hk1, ?_⟩,
        𝒶.mpr ⟨𝒩.mpr ⟨hm1, ?_⟩, hGk, hHm, ?_⟩⟩
      · exact le_trans hk_le (hkm ▸ hnN)
      · exact le_trans hm_le (hkm ▸ hnN)
      · rw [hkm]
        exact hnN
  have hinj : Set.InjOn (fun p : Σ _ : ℕ, ℕ => p.1 ^ 2 * p.2) (↑T) := by
    intro a ha b hb hab
    obtain ⟨k, m⟩ := a
    obtain ⟨k', m'⟩ := b
    have ha' := 𝕧.mp ha
    have hb' := 𝕧.mp hb
    obtain ⟨hkI, hmF⟩ := 𝔎.mp ha'
    obtain ⟨hmI, hGk, hHm, -⟩ := 𝒶.mp hmF
    obtain ⟨hkI', hmF'⟩ := 𝔎.mp hb'
    obtain ⟨hmI', hGk', hHm', -⟩ := 𝒶.mp hmF'
    have hk0k : 0 < k := (𝒩.mp hkI).1
    have hm0m : 0 < m := (𝒩.mp hmI).1
    have hk0k' : 0 < k' := (𝒩.mp hkI').1
    have hm0m' : 0 < m' := (𝒩.mp hmI').1
    have hab' : k ^ 2 * m = k' ^ 2 * m' := hab
    have hk0n : k ≠ 0 := ne_of_gt hk0k
    have hm0n : m ≠ 0 := ne_of_gt hm0m
    have hk0n' : k' ≠ 0 := ne_of_gt hk0k'
    have hm0n' : m' ≠ 0 := ne_of_gt hm0m'
    obtain ⟨hkk, hmm⟩ :=
      lr_sq_mul_inj hk0n hm0n hk0n' hm0n' hGk hHm hGk' hHm' hab'
    subst hkk
    subst hmm
    rfl
  have hcardT : (T.card : ℝ) = lrB x := by
    have hsigma : T.card = ∑ k ∈ 𝒢 0 ⌊x⌋₊,
        ((𝒢 0 ⌊x⌋₊).filter
          (fun m => lrG k = 1 ∧ lrH m = 1 ∧ k ^ 2 * m ≤ ⌊x⌋₊)).card := by
      rw [hTdef]
      exact Ĉ _ _
    have hlrB : lrB x
        = ∑ k ∈ 𝒢 0 ⌊x⌋₊, lrG k * lrCount (x / (k : ℝ) ^ 2) := rfl
    rw [hsigma, Nat.cast_sum, hlrB]
    apply 𝒭 rfl
    intro k hkI
    have hk1 : 1 ≤ k := (𝒩.mp hkI).1
    have hkpos : (0 : ℝ) < (k : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one hk1
    have hcast : ∀ m : ℕ, ((k ^ 2 * m : ℕ) : ℝ) = (k : ℝ) ^ 2 * (m : ℝ) := by
      intro m
      push_cast
      ring
    by_cases hGk : lrG k = 1
    · have hfib : (𝒢 0 ⌊x⌋₊).filter
          (fun m => lrG k = 1 ∧ lrH m = 1 ∧ k ^ 2 * m ≤ ⌊x⌋₊)
          = (𝒢 0 ⌊x / (k : ℝ) ^ 2⌋₊).filter (fun m => lrH m = 1) := by
        ext m
        simp only [𝒶, 𝒩]
        constructor
        · rintro ⟨⟨hm0, hmN⟩, -, hHm, hle⟩
          have hleR : (k : ℝ) ^ 2 * (m : ℝ) ≤ x := by
            have h1 : ((k ^ 2 * m : ℕ) : ℝ) ≤ x :=
              le_trans (by exact_mod_cast hle) (𝓎 hx)
            rwa [hcast] at h1
          have hmk : (m : ℝ) ≤ x / (k : ℝ) ^ 2 := by
            rw [le_div_iff₀ (pow_pos hkpos 2)]
            linear_combination hleR
          exact ⟨⟨hm0, 𝔫 hmk⟩, hHm⟩
        · rintro ⟨⟨hm0, hmN'⟩, hHm⟩
          have hmk : (m : ℝ) ≤ x / (k : ℝ) ^ 2 :=
            le_trans (by exact_mod_cast hmN')
              (𝓎 (by positivity))
          have hleR : (k : ℝ) ^ 2 * (m : ℝ) ≤ x := by
            have h2 := (le_div_iff₀ (pow_pos hkpos 2)).mp hmk
            linear_combination h2
          have hle : k ^ 2 * m ≤ ⌊x⌋₊ := by
            apply 𝔫
            rw [hcast]
            exact hleR
          have hkk2 : x / (k : ℝ) ^ 2 ≤ x := by
            apply div_le_self hx
            calc (1 : ℝ) = 1 ^ 2 := by norm_num
              _ ≤ (k : ℝ) ^ 2 :=
                pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hk1) 2
          have hmN : m ≤ ⌊x⌋₊ := 𝔫 (le_trans hmk hkk2)
          exact ⟨⟨hm0, hmN⟩, hGk, hHm, hle⟩
      rw [hfib]
      have hcard : (((𝒢 0 ⌊x / (k : ℝ) ^ 2⌋₊).filter
          (fun m => lrH m = 1)).card : ℝ) = lrCount (x / (k : ℝ) ^ 2) := by
        have hlrC : lrCount (x / (k : ℝ) ^ 2)
            = ∑ m ∈ 𝒢 0 ⌊x / (k : ℝ) ^ 2⌋₊, lrH m := rfl
        rw [hlrC, ← 𝖗]
        apply 𝒭 rfl
        intro m _
        rcases lrH_01 m with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [hcard, hGk, one_mul]
    · have hGk0 : lrG k = 0 := by
        rcases lrG_01 k with h | h
        · exact h
        · exact absurd h hGk
      have hfib_empty : (𝒢 0 ⌊x⌋₊).filter
          (fun m => lrG k = 1 ∧ lrH m = 1 ∧ k ^ 2 * m ≤ ⌊x⌋₊) = ∅ := by
        rw [Ă]
        intro m _
        simp [hGk0]
      rw [hfib_empty, Č, 𝔣, hGk0, zero_mul]
  have h1 : (𝓥 (fun n : ℕ => ∃ a b : ℕ, n = a ^ 2 + b ^ 2)
      (𝒢 0 ⌊x⌋₊)).card = T.card := by
    rw [← himg]
    exact Ċ hinj
  rw [h1]
  exact hcardT

/-- The `Set.ncard` of the Wanted set is one plus the positive count. -/
private lemma lr_ncard_eq {x : ℝ} (hx : 0 ≤ x) :
    𝔑 {m : ℕ | (m : ℝ) ≤ x ∧ ∃ a b : ℕ, m = a ^ 2 + b ^ 2}
      = (𝓥 (fun n : ℕ => ∃ a b : ℕ, n = a ^ 2 + b ^ 2)
          (𝒢 0 ⌊x⌋₊)).card + 1 := by
  have hset : {m : ℕ | (m : ℝ) ≤ x ∧ ∃ a b : ℕ, m = a ^ 2 + b ^ 2}
      = ↑(𝓥 (fun n : ℕ => ∃ a b : ℕ, n = a ^ 2 + b ^ 2)
          (𝔏 (⌊x⌋₊ + 1))) := by
    ext m
    simp only [𝔌, ą, 𝔨]
    constructor
    · rintro ⟨hmx, hsq⟩
      have hle : m ≤ ⌊x⌋₊ := 𝔫 hmx
      exact ⟨by omega, hsq⟩
    · rintro ⟨hm, hsq⟩
      have hle : m ≤ ⌊x⌋₊ := by omega
      have hcast : (m : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hle
      exact ⟨le_trans hcast (𝓎 hx), hsq⟩
  have hsplit : 𝓥 (fun n : ℕ => ∃ a b : ℕ, n = a ^ 2 + b ^ 2)
        (𝔏 (⌊x⌋₊ + 1))
      = 𝓥 (fun n : ℕ => ∃ a b : ℕ, n = a ^ 2 + b ^ 2)
          (𝒢 0 ⌊x⌋₊) ∪ {0} := by
    ext m
    simp only [𝒶, 𝔨, 𝔍, 𝒩, 𝔗]
    constructor
    · rintro ⟨hm, hsq⟩
      by_cases hm0 : m = 0
      · exact Or.inr hm0
      · have hpos : 0 < m := 𝓐 hm0
        exact Or.inl ⟨⟨hpos, by omega⟩, hsq⟩
    · rintro (⟨⟨hm0, hmN⟩, hsq⟩ | rfl)
      · exact ⟨by omega, hsq⟩
      · exact ⟨Nat.zero_lt_succ _, 0, 0, by simp⟩
  have hdisj : Disjoint
      (𝓥 (fun n             : ℕ => ∃ a b : ℕ, n = a ^ 2 + b ^ 2)
        (𝒢 0 ⌊x⌋₊)) {0} := by
    rw [Ą]
    intro m hmI hm0
    rw [𝒶, 𝒩] at hmI
    rw [𝔗] at hm0
    omega
  rw [hset, 𝕘, hsplit, Ć hdisj, ć]

/-- Ratio bounds for `J` at exponential points: the input for `lr_growth`. -/
private lemma lr_J_ratio :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      |lrJ (𝒠 (((k + 1 : ℕ)) : ℝ)) / lrJ (𝒠 (k : ℝ))
        - (1 + 3 / (2 * (k : ℝ)))| ≤ K / (k : ℝ) ^ 2 := by
  obtain ⟨C, hC⟩ := lr_J_near
  obtain ⟨D, hD, hCD⟩ : ∃ D : ℝ, 0 ≤ D ∧ C ≤ D :=
    ⟨|C|, abs_nonneg _, le_abs_self _⟩
  have hC' : ∀ x : ℝ, 1 ≤ x →
      |lrJ x - 2 / 3 * lrA x * 𝒝 x| ≤ 2 / 3 * D * lrA x := by
    intro x hx
    have h := hC x hx
    have hA := lrA_nonneg x
    have h3 : C * lrA x ≤ D * lrA x :=
      mul_le_mul_of_nonneg_right hCD hA
    calc |lrJ x - 2 / 3 * lrA x * 𝒝 x| ≤ 2 / 3 * C * lrA x := h
      _ ≤ 2 / 3 * D * lrA x := by linarith [h3]
  have hE : ∀ k : ℕ, (1 : ℝ) ≤ 𝒠 (k : ℝ) := by
    intro k
    have h := 𝓘 (k : ℝ)
    have hnn : (0 : ℝ) ≤ (k : ℝ) := 𝒵 k
    linarith
  have hA1 : lrA 1 = 1 := by
    have hfl : ⌊(1 : ℝ)⌋₊ = 1 := 𝔢
    have hIoc : 𝒢 0 (1 : ℕ) = {1} := by decide
    unfold lrA
    rw [hfl, hIoc, 𝓬]
    simp [lrH_one]
  have hJ1zero : lrJ 1 = 0 := by
    have hfl : ⌊(1 : ℝ)⌋₊ = 1 := 𝔢
    have hIoc : 𝒢 0 (1 : ℕ) = {1} := by decide
    unfold lrJ
    rw [hfl, hIoc, 𝓬]
    simp [lrH_one]
  have hlogR : ∀ k : ℕ, 𝒝 (𝒠 (((k + 1 : ℕ)) : ℝ) / 𝒠 (k : ℝ)) = 1 := by
    intro k
    have hcast : (((k + 1 : ℕ)) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [𝓍 (ne_of_gt (𝒹 _)) (ne_of_gt (𝒹 _)), 𝓙, 𝓙, hcast]
    ring
  have hEmono : ∀ k : ℕ, 𝒠 (k : ℝ) ≤ 𝒠 (((k + 1 : ℕ)) : ℝ) := by
    intro k
    have hcast : (((k + 1 : ℕ)) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    apply 𝓨
    linarith
  have hJ1 : 1 ≤ lrJ (𝒠 1) := by
    have h1e : (1 : ℝ) ≤ 𝒠 1 := by
      have h := 𝓘 (1 : ℝ)
      linarith
    obtain ⟨lo, _⟩ := lr_J_increment (le_rfl : (1 : ℝ) ≤ 1) h1e
    have hlog : 𝒝 (𝒠 1 / 1) = 1 := by
      rw [div_one, 𝓙]
    rw [hA1, hJ1zero, hlog] at lo
    linarith
  have hJk : ∀ k : ℕ, 1 ≤ k → (1 : ℝ) ≤ lrJ (𝒠 (k : ℝ)) := by
    intro k hk
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h1k : 𝒠 1 ≤ 𝒠 (k : ℝ) := 𝓨 hkR
    have h1e : (1 : ℝ) ≤ 𝒠 1 := by
      have h := 𝓘 (1 : ℝ)
      linarith
    obtain ⟨lo, _⟩ := lr_J_increment h1e h1k
    have hnn : 0 ≤ lrA (𝒠 1)
        * 𝒝 (𝒠 (k : ℝ) / 𝒠 1) := by
      apply mul_nonneg (lrA_nonneg _)
      apply 𝒸
      rw [le_div_iff₀ (𝒹 _)]
      simpa using h1k
    linarith [lo, hnn, hJ1]
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (2 * D + 2)
  have hk₀R : 2 * D + 2 < (k₀ : ℝ) := hk₀
  have hk₀pos : 1 ≤ k₀ := by
    have hle : (1 : ℝ) ≤ (k₀ : ℝ) := by linarith [hk₀R, hD]
    exact_mod_cast hle
  refine ⟨3 * (2 * D + 1) / 2, by linarith [hD], k₀, hk₀pos, fun k hk => ?_⟩
  have hs1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans hk₀pos hk
  have hsk : (0 : ℝ) < (k : ℝ) := by linarith
  have hsk2 : 2 * D + 2 ≤ (k : ℝ) := le_trans hk₀R.le (by exact_mod_cast hk)
  have hJpos : 0 < lrJ (𝒠 (k : ℝ)) := by
    have h := hJk k (le_trans hk₀pos hk)
    linarith
  have hN6k := hC' (𝒠 (k : ℝ)) (hE k)
  rw [𝓙] at hN6k
  have hN6k1 := hC' (𝒠 (((k + 1 : ℕ)) : ℝ)) (hE (k + 1))
  have hlogk1 : 𝒝 (𝒠 (((k + 1 : ℕ)) : ℝ)) = ((k + 1 : ℕ) : ℝ) := 𝓙 _
  rw [hlogk1] at hN6k1
  obtain ⟨hN7lo, hN7hi⟩ := lr_J_increment (hE k) (hEmono k)
  rw [hlogR k, mul_one] at hN7lo hN7hi
  have hposSD : (0 : ℝ) < (k : ℝ) + D := add_pos_of_pos_of_nonneg hsk hD
  have hposT : (0 : ℝ) < ((k : ℝ) + 1) - D := by linarith [hsk2, hD]
  have hSDne : (k : ℝ) + D ≠ 0 := ne_of_gt hposSD
  have hTne : ((k : ℝ) + 1) - D ≠ 0 := ne_of_gt hposT
  have hsne : (k : ℝ) ≠ 0 := ne_of_gt hsk
  have hs2ne : (k : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hsne
  have hAlo : (3 / 2) * lrJ (𝒠 (k : ℝ)) / ((k : ℝ) + D)
      ≤ lrA (𝒠 (k : ℝ)) := by
    have hhi := (abs_le.mp hN6k).2
    have hle : lrJ (𝒠 (k : ℝ))
        ≤ (2 / 3) * ((k : ℝ) + D) * lrA (𝒠 (k : ℝ)) := by
      linarith [hhi]
    have hpos : (0 : ℝ) ≤ (3 / 2) / ((k : ℝ) + D) :=
      div_nonneg (by norm_num) hposSD.le
    have h := mul_le_mul_of_nonneg_right hle hpos
    have e1 : ((2 / 3) * ((k : ℝ) + D) * lrA (𝒠 (k : ℝ)))
          * ((3 / 2) / ((k : ℝ) + D))
        = lrA (𝒠 (k : ℝ)) := by
      field_simp
    have e0 : lrJ (𝒠 (k : ℝ)) * ((3 / 2) / ((k : ℝ) + D))
        = (3 / 2) * lrJ (𝒠 (k : ℝ)) / ((k : ℝ) + D) := by ring
    rw [e0, e1] at h
    exact h
  have hA'hi : lrA (𝒠 (((k + 1 : ℕ)) : ℝ))
      ≤ lrJ (𝒠 (((k + 1 : ℕ)) : ℝ))
        * (3 / (2 * (((k : ℝ) + 1) - D))) := by
    have hlo := (abs_le.mp hN6k1).1
    have hcast : (((k + 1 : ℕ)) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hle' : (2 / 3) * (((k : ℝ) + 1) - D)
          * lrA (𝒠 (((k + 1        : ℕ)) : ℝ))
        ≤ lrJ (𝒠 (((k + 1 : ℕ)) : ℝ)) := by
      have e : (2 / 3) * (((k : ℝ) + 1) - D)
            * lrA (𝒠 (((k + 1 : ℕ)) : ℝ))
          = (2 / 3) * lrA (𝒠 (((k + 1 : ℕ)) : ℝ)) * (((k + 1 : ℕ)) : ℝ)
            - (2 / 3) * D * lrA (𝒠 (((k + 1 : ℕ)) : ℝ)) := by
        rw [hcast]
        ring
      rw [e]
      linarith [hlo]
    have hpos : (0 : ℝ) ≤ 3 / (2 * (((k : ℝ) + 1) - D)) :=
      div_nonneg (by norm_num) (mul_nonneg (by norm_num) hposT.le)
    have h := mul_le_mul_of_nonneg_right hle' hpos
    have e1 : ((2 / 3) * (((k : ℝ) + 1) - D)
          * lrA (𝒠 (((k + 1 : ℕ)) : ℝ)))
          * (3 / (2 * (((k : ℝ) + 1) - D)))
        = lrA (𝒠 (((k + 1 : ℕ)) : ℝ)) := by
      field_simp
    rw [e1] at h
    exact h
  have h1 : (3 / 2) * lrJ (𝒠 (k : ℝ)) / ((k : ℝ) + D)
      ≤ lrJ (𝒠 (((k + 1 : ℕ)) : ℝ)) - lrJ (𝒠 (k : ℝ)) :=
    le_trans hAlo hN7lo
  have h2 : (3 / 2) / ((k : ℝ) + D)
      ≤ (lrJ (𝒠 (((k + 1 : ℕ)) : ℝ)) - lrJ (𝒠 (k : ℝ)))
        / lrJ (𝒠 (k : ℝ)) := by
    rw [le_div_iff₀ hJpos]
    have e : ((3 / 2) / ((k : ℝ) + D)) * lrJ (𝒠 (k : ℝ))
        = (3 / 2) * lrJ (𝒠 (k : ℝ)) / ((k : ℝ) + D) := by ring
    rw [e]
    exact h1
  have eJJ : lrJ (𝒠 (((k + 1 : ℕ)) : ℝ)) / lrJ (𝒠 (k : ℝ)) - 1
      = (lrJ (𝒠 (((k + 1 : ℕ)) : ℝ)) - lrJ (𝒠 (k : ℝ)))
        / lrJ (𝒠 (k : ℝ)) := by
    rw [← div_self (ne_of_gt hJpos), ← sub_div]
  have h3 : 1 + (3 / 2) / ((k : ℝ) + D)
      ≤ lrJ (𝒠 (((k + 1 : ℕ)) : ℝ)) / lrJ (𝒠 (k : ℝ)) := by
    linarith [h2, eJJ]
  have e' : (3 / 2) / ((k : ℝ) + D) - 3 / (2 * (k : ℝ))
      = 3 * D ^ 2 / (2 * (k : ℝ) ^ 2 * ((k : ℝ) + D))
        - (3 * D / 2) / (k : ℝ) ^ 2 := by
    field_simp
    ring
  have hdenpos : (0 : ℝ) < 2 * (k : ℝ) ^ 2 * ((k : ℝ) + D) :=
    mul_pos (mul_pos (by norm_num) (pow_pos hsk 2)) hposSD
  have hnn : (0 : ℝ) ≤ 3 * D ^ 2 / (2 * (k : ℝ) ^ 2 * ((k : ℝ) + D)) :=
    div_nonneg (mul_nonneg (by norm_num) (sq_nonneg D)) hdenpos.le
  have h4 : -((3 * D / 2) / (k : ℝ) ^ 2)
      ≤ (3 / 2) / ((k : ℝ) + D) - 3 / (2 * (k : ℝ)) := by
    rw [e']
    linarith [hnn]
  have hlow : -((3 * D / 2) / (k : ℝ) ^ 2)
      ≤ lrJ (𝒠 (((k + 1 : ℕ)) : ℝ)) / lrJ (𝒠 (k : ℝ))
        - (1 + 3 / (2 * (k : ℝ))) := by
    linarith [h3, h4]
  have h5 : lrJ (𝒠 (((k + 1 : ℕ)) : ℝ)) - lrJ (𝒠 (k : ℝ))
      ≤ lrJ (𝒠 (((k + 1 : ℕ)) : ℝ))
        * (3 / (2 * (((k : ℝ) + 1) - D))) :=
    le_trans hN7hi hA'hi
  have h6 : lrJ (𝒠 (((k + 1 : ℕ)) : ℝ))
        * (1 - 3 / (2 * (((k : ℝ) + 1) - D)))
      ≤ lrJ (𝒠 (k : ℝ)) := by
    linarith [h5]
  have hTs : (k : ℝ) ≤ 2 * (((k : ℝ) + 1) - D) - 3 := by linarith [hsk2]
  have h2T3pos : (0 : ℝ) < 2 * (((k : ℝ) + 1) - D) - 3 := by
    linarith [hTs, hsk]
  have h2T3ne : 2 * (((k : ℝ) + 1) - D) - 3 ≠ 0 := ne_of_gt h2T3pos
  have h2Tne : 2 * (((k : ℝ) + 1) - D) ≠ 0 :=
    mul_ne_zero (by norm_num) hTne
  have h2sne : 2 * (k : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hsne
  have hδ : 3 / (2 * (((k : ℝ) + 1) - D)) < 1 := by
    have hT32 : (3 : ℝ) / 2 < ((k : ℝ) + 1) - D := by linarith [hsk2, hD]
    rw [div_lt_one (by linarith [hposT] : (0 : ℝ) < 2 * (((k : ℝ) + 1) - D))]
    linarith [hT32]
  have h1δ : (0 : ℝ) < 1 - 3 / (2 * (((k : ℝ) + 1) - D)) := by linarith [hδ]
  have h1δne : (1 - 3 / (2 * (((k : ℝ) + 1) - D))) ≠ 0 := ne_of_gt h1δ
  have h7 : lrJ (𝒠 (((k + 1 : ℕ)) : ℝ)) / lrJ (𝒠 (k : ℝ))
      ≤ 1 / (1 - 3 / (2 * (((k : ℝ) + 1) - D))) := by
    rw [le_div_iff₀ h1δ]
    have e : (lrJ (𝒠 (((k + 1 : ℕ)) : ℝ)) / lrJ (𝒠 (k : ℝ)))
          * (1 - 3 / (2 * (((k : ℝ) + 1) - D)))
        = (lrJ (𝒠 (((k + 1 : ℕ)) : ℝ))
            * (1 - 3 / (2 * (((k : ℝ) + 1) - D)))) / lrJ (𝒠 (k : ℝ)) := by
      ring
    rw [e, div_le_one hJpos]
    exact h6
  have hfrac : 1 / (1 - 3 / (2 * (((k : ℝ) + 1) - D))) - 1
      = (3 / (2 * (((k : ℝ) + 1) - D)))
        / (1 - 3 / (2 * (((k : ℝ) + 1) - D))) := by
    field_simp
    ring
  have hfrac2 : (3 / (2 * (((k : ℝ) + 1) - D)))
        / (1 - 3 / (2 * (((k : ℝ) + 1) - D)))
      = 3 / (2 * (((k : ℝ) + 1) - D) - 3) := by
    field_simp
  have h10 : 3 / (2 * (((k : ℝ) + 1) - D) - 3) - 3 / (2 * (k : ℝ))
      = 3 * (2 * D + 1) / (2 * (k : ℝ) * (2 * (((k : ℝ) + 1) - D) - 3)) := by
    field_simp
    ring
  have hden_ge : 2 * (k : ℝ) ^ 2
      ≤ 2 * (k : ℝ) * (2 * (((k : ℝ) + 1) - D) - 3) := by
    have h := mul_le_mul_of_nonneg_left hTs (show (0 : ℝ) ≤ 2 * (k : ℝ) by
      linarith [hsk])
    linarith [h]
  have hnum_nn : (0 : ℝ) ≤ 3 * (2 * D + 1) := by linarith [hD]
  have hden_pos : (0 : ℝ) < 2 * (k : ℝ) ^ 2 := by
    have h := pow_pos hsk 2
    linarith [h]
  have h11 : 3 * (2 * D + 1) / (2 * (k : ℝ) * (2 * (((k : ℝ) + 1) - D) - 3))
      ≤ 3 * (2 * D + 1) / (2 * (k : ℝ) ^ 2) := by
    have h1 : (1 : ℝ) / (2 * (k : ℝ) * (2 * (((k : ℝ) + 1) - D) - 3))
        ≤ 1 / (2 * (k : ℝ) ^ 2) :=
      one_div_le_one_div_of_le hden_pos hden_ge
    have e1 : 3 * (2 * D + 1) / (2 * (k : ℝ) * (2 * (((k : ℝ) + 1) - D) - 3))
        = 3 * (2 * D + 1) * (1 / (2 * (k : ℝ) * (2 * (((k : ℝ) + 1) - D) - 3))) := by
      rw [div_eq_mul_inv, inv_eq_one_div]
    have e2 : 3 * (2 * D + 1) / (2 * (k : ℝ) ^ 2)
        = 3 * (2 * D + 1) * (1 / (2 * (k : ℝ) ^ 2)) := by
      rw [div_eq_mul_inv, inv_eq_one_div]
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left h1 hnum_nn
  have h8 : lrJ (𝒠 (((k + 1 : ℕ)) : ℝ)) / lrJ (𝒠 (k : ℝ)) - 1
      ≤ (3 / (2 * (((k : ℝ) + 1) - D)))
        / (1 - 3 / (2 * (((k : ℝ) + 1) - D))) := by
    linarith [h7, hfrac]
  have hup : lrJ (𝒠 (((k + 1 : ℕ)) : ℝ)) / lrJ (𝒠 (k : ℝ))
        - (1 + 3 / (2 * (k : ℝ)))
      ≤ (3 * (2 * D + 1) / 2) / (k : ℝ) ^ 2 := by
    have efin : (3 * (2 * D + 1) / 2) / (k : ℝ) ^ 2
        = 3 * (2 * D + 1) / (2 * (k : ℝ) ^ 2) := by ring
    linarith [h8, hfrac2, h10, h11, efin]
  have hfin : |lrJ (𝒠 (((k + 1 : ℕ)) : ℝ)) / lrJ (𝒠 (k : ℝ))
        - (1 + 3 / (2 * (k : ℝ)))| ≤ (3 * (2 * D + 1) / 2) / (k : ℝ) ^ 2 := by
    rw [abs_le]
    constructor
    · have hKlo : -((3 * (2 * D + 1) / 2) / (k : ℝ) ^ 2)
          ≤ -((3 * D / 2) / (k : ℝ) ^ 2) := by
        have h : (3 * D / 2) ≤ 3 * (2 * D + 1) / 2 := by linarith [hD]
        have h2 : -(3 * (2 * D + 1) / 2) ≤ -(3 * D / 2) := by linarith [h]
        have e1 : -((3 * (2 * D + 1) / 2) / (k : ℝ) ^ 2)
            = (-(3 * (2 * D + 1) / 2)) / (k : ℝ) ^ 2 := by ring
        have e2 : -((3 * D / 2) / (k : ℝ) ^ 2)
            = (-(3 * D / 2)) / (k : ℝ) ^ 2 := by ring
        rw [e1, e2, div_le_div_iff_of_pos_right (pow_pos hsk 2)]
        exact h2
      linarith [hlow, hKlo]
    · exact hup
  exact hfin

/-- `J` at exponential points is positive. -/
private lemma lr_J_exp_pos : ∀ k : ℕ, 1 ≤ k → 0 < lrJ (𝒠 (k : ℝ)) := by
  have hA1 : lrA 1 = 1 := by
    have hfl : ⌊(1 : ℝ)⌋₊ = 1 := 𝔢
    have hIoc : 𝒢 0 (1 : ℕ) = {1} := by decide
    unfold lrA
    rw [hfl, hIoc, 𝓬]
    simp [lrH_one]
  have hJ1zero : lrJ 1 = 0 := by
    have hfl : ⌊(1 : ℝ)⌋₊ = 1 := 𝔢
    have hIoc : 𝒢 0 (1 : ℕ) = {1} := by decide
    unfold lrJ
    rw [hfl, hIoc, 𝓬]
    simp [lrH_one]
  have h1e : (1 : ℝ) ≤ 𝒠 1 := by
    have h := 𝓘 (1 : ℝ)
    linarith
  have hJ1 : 1 ≤ lrJ (𝒠 1) := by
    obtain ⟨lo, _⟩ := lr_J_increment (le_rfl : (1 : ℝ) ≤ 1) h1e
    have hlog : 𝒝 (𝒠 1 / 1) = 1 := by
      rw [div_one, 𝓙]
    rw [hA1, hJ1zero, hlog] at lo
    linarith
  intro k hk
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1k : 𝒠 1 ≤ 𝒠 (k : ℝ) := 𝓨 hkR
  have hEk : (1 : ℝ) ≤ 𝒠 (k : ℝ) := by
    have h := 𝓘 (k : ℝ)
    have hnn : (0 : ℝ) ≤ (k : ℝ) := 𝒵 k
    linarith
  obtain ⟨lo, _⟩ := lr_J_increment h1e h1k
  have hnn : 0 ≤ lrA (𝒠 1)
      * 𝒝 (𝒠 (k : ℝ) / 𝒠 1) := by
    apply mul_nonneg (lrA_nonneg _)
    apply 𝒸
    rw [le_div_iff₀ (𝒹 _)]
    simpa using h1k
  linarith [lo, hnn, hJ1]

/-- `k / (k + c) → 1` along naturals. -/
private lemma lr_nat_div_add_tendsto (c : ℝ) :
    𝒥 (fun k : ℕ => (k : ℝ) / ((k : ℝ) + c))
      𝒤 (nhds 1) := by
  have h0 : 𝒥 (fun k : ℕ => c / (k : ℝ))
      𝒤 (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat c
  have h1 : 𝒥 (fun k : ℕ => 1 + c / (k : ℝ))
      𝒤 (nhds (1 + 0)) :=
    tendsto_const_nhds.add h0
  rw [add_zero] at h1
  have h2 : 𝒥 (fun k : ℕ => 1 / (1 + c / (k : ℝ)))
      𝒤 (nhds (1 / 1)) :=
    tendsto_const_nhds.div h1 one_ne_zero
  rw [div_one] at h2
  refine h2.congr' ?_
  filter_upwards [𝒧 1] with k hk
  have hsk : (k : ℝ) ≠ 0 := by
    have : k ≠ 0 := by omega
    exact_mod_cast this
  have e : (1 : ℝ) + c / (k : ℝ) = ((k : ℝ) + c) / (k : ℝ) := by
    rw [add_div, div_self hsk]
  rw [e, one_div_div]

/-- Sequential version: `A(e^k) / √k → α` for some `α > 0`. -/
private lemma lr_A_seq_tendsto :
    ∃ α : ℝ, 0 < α ∧
      𝒥 (fun k : ℕ => lrA (𝒠 (k : ℝ)) / 𝒣 (k : ℝ))
        𝒤 (nhds α) := by
  obtain ⟨K, hK, k₀, hk₀, hstep⟩ := lr_J_ratio
  obtain ⟨C, hC⟩ := lr_J_near
  have hpos : ∀ k : ℕ, 1 ≤ k → 0 < (fun k => lrJ (𝒠 (k : ℝ))) k :=
    fun k hk => lr_J_exp_pos k hk
  obtain ⟨L, hLpos, hL⟩ := lr_growth _ hpos K hK k₀ hk₀ hstep
  have hrpow : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ^ (3 / 2 : ℝ)
      = (k : ℝ) * 𝒣 (k : ℝ) := by
    intro k hk
    have hsk : (0 : ℝ) < (k : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one hk
    have e : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [e, 𝕅 hsk, 𝔋, ← 𝓻]
  have hconv : ∀ k : ℕ, 1 ≤ k → |C| < (k : ℝ) →
      (3 / 2) * lrJ (𝒠 (k : ℝ)) / ((k : ℝ) + C)
        ≤ lrA (𝒠 (k : ℝ)) ∧
      lrA (𝒠 (k : ℝ))
        ≤ (3 / 2) * lrJ (𝒠 (k : ℝ)) / ((k : ℝ) - C) := by
    intro k hk hCk
    have hEk : (1 : ℝ) ≤ 𝒠 (k : ℝ) := by
      have h := 𝓘 (k : ℝ)
      have hnn : (0 : ℝ) ≤ (k : ℝ) := 𝒵 k
      have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hN6 := hC (𝒠 (k        : ℝ)) hEk
    rw [𝓙] at hN6
    have hsk : (0 : ℝ) < (k : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one hk
    have hCab : -(k : ℝ) < C ∧ C < (k : ℝ) := abs_lt.mp hCk
    have hposPC : (0 : ℝ) < (k : ℝ) + C := by linarith [hCab.1]
    have hposMC : (0 : ℝ) < (k : ℝ) - C := by linarith [hCab.2]
    have hSDne : (k : ℝ) + C ≠ 0 := ne_of_gt hposPC
    have hMDne : (k : ℝ) - C ≠ 0 := ne_of_gt hposMC
    have hhi := (abs_le.mp hN6).2
    have hlo := (abs_le.mp hN6).1
    constructor
    · have hle : lrJ (𝒠 (k : ℝ))
          ≤ (2 / 3) * ((k : ℝ) + C) * lrA (𝒠 (k : ℝ)) := by
        linarith [hhi]
      have hpos : (0 : ℝ) ≤ (3 / 2) / ((k : ℝ) + C) :=
        div_nonneg (by norm_num) hposPC.le
      have h := mul_le_mul_of_nonneg_right hle hpos
      have e1 : ((2 / 3) * ((k : ℝ) + C) * lrA (𝒠 (k : ℝ)))
            * ((3 / 2) / ((k : ℝ) + C))
          = lrA (𝒠 (k : ℝ)) := by
        field_simp
      have e0 : lrJ (𝒠 (k : ℝ)) * ((3 / 2) / ((k : ℝ) + C))
          = (3 / 2) * lrJ (𝒠 (k : ℝ)) / ((k : ℝ) + C) := by ring
      rw [e0, e1] at h
      exact h
    · have hle : (2 / 3) * ((k : ℝ) - C) * lrA (𝒠 (k : ℝ))
          ≤ lrJ (𝒠 (k : ℝ)) := by
        linarith [hlo]
      have hpos : (0 : ℝ) ≤ (3 / 2) / ((k : ℝ) - C) :=
        div_nonneg (by norm_num) hposMC.le
      have h := mul_le_mul_of_nonneg_right hle hpos
      have e1 : ((2 / 3) * ((k : ℝ) - C) * lrA (𝒠 (k : ℝ)))
            * ((3 / 2) / ((k : ℝ) - C))
          = lrA (𝒠 (k : ℝ)) := by
        field_simp
      have e0 : lrJ (𝒠 (k : ℝ)) * ((3 / 2) / ((k : ℝ) - C))
          = (3 / 2) * lrJ (𝒠 (k : ℝ)) / ((k : ℝ) - C) := by ring
      rw [e0, e1] at h
      exact h
  have hLo : 𝒥
      (fun k : ℕ => (3 / 2) * ((lrJ (𝒠 (k : ℝ)) / (k : ℝ) ^ (3 / 2 : ℝ))
        * ((k : ℝ) / ((k : ℝ) + C))))
      𝒤 (nhds ((3 / 2) * L)) := by
    have hmul := hL.mul (lr_nat_div_add_tendsto C)
    have hmul2 : 𝒥
        (fun k : ℕ => (3 / 2) * ((lrJ (𝒠 (k : ℝ)) / (k : ℝ) ^ (3 / 2 : ℝ))
          * ((k : ℝ) / ((k : ℝ) + C))))
        𝒤 (nhds ((3 / 2) * (L * 1))) :=
      tendsto_const_nhds.mul hmul
    simpa [mul_one] using hmul2
  have hHi : 𝒥
      (fun k : ℕ => (3 / 2) * ((lrJ (𝒠 (k : ℝ)) / (k : ℝ) ^ (3 / 2 : ℝ))
        * ((k : ℝ) / ((k : ℝ) - C))))
      𝒤 (nhds ((3 / 2) * L)) := by
    have hmul := hL.mul (lr_nat_div_add_tendsto (-C))
    have hmul2 : 𝒥
        (fun k : ℕ => (3 / 2) * ((lrJ (𝒠 (k : ℝ)) / (k : ℝ) ^ (3 / 2 : ℝ))
          * ((k : ℝ) / ((k : ℝ) + (-C)))))
        𝒤 (nhds ((3 / 2) * (L * 1))) :=
      tendsto_const_nhds.mul hmul
    have heq : (fun k : ℕ => (3 / 2) * ((lrJ (𝒠 (k : ℝ)) / (k : ℝ) ^ (3 / 2 : ℝ))
          * ((k : ℝ) / ((k : ℝ) + (-C)))))
        = (fun k : ℕ => (3 / 2) * ((lrJ (𝒠 (k : ℝ)) / (k : ℝ) ^ (3 / 2 : ℝ))
          * ((k : ℝ) / ((k : ℝ) - C)))) := by
      funext k
      have hsub : ((k : ℝ) - C) = ((k : ℝ) + (-C)) := by ring
      rw [hsub]
    rw [heq] at hmul2
    simpa [mul_one] using hmul2
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt (|C| + 1)
  have hk₁R : |C| + 1 < (k₁ : ℝ) := hk₁
  have hk₁pos : 1 ≤ k₁ := by
    have hle : (1 : ℝ) ≤ (k₁ : ℝ) := by
      have hCnn : (0 : ℝ) ≤ |C| := abs_nonneg _
      linarith
    exact_mod_cast hle
  refine ⟨(3 / 2) * L, by linarith [hLpos], ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLo hHi ?_ ?_
  · filter_upwards [𝒧 k₁] with k hk
    have hk1 : 1 ≤ k := le_trans hk₁pos hk
    have hCk : |C| < (k : ℝ) := by
      have hle : (k₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hconvk := hconv k hk1 hCk
    have hsk : (0 : ℝ) < (k : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one hk1
    have hsqrt : (0 : ℝ) < 𝒣 (k : ℝ) := 𝒻.mpr hsk
    have hsqne : 𝒣 (k : ℝ) ≠ 0 := ne_of_gt hsqrt
    have hkne : (k : ℝ) ≠ 0 := ne_of_gt hsk
    have hPCne : (k : ℝ) + C ≠ 0 := ne_of_gt (by
      have hCab : -(k : ℝ) < C := (abs_lt.mp hCk).1
      linarith)
    have e : ((3 / 2) * lrJ (𝒠 (k : ℝ)) / ((k : ℝ) + C))
          / 𝒣 (k : ℝ)
        = (3 / 2) * ((lrJ (𝒠 (k : ℝ)) / (k : ℝ) ^ (3 / 2 : ℝ))
          * ((k : ℝ) / ((k : ℝ) + C))) := by
      rw [hrpow k hk1]
      field_simp
    rw [← e]
    exact div_le_div_of_nonneg_right hconvk.1 (𝓂 _)
  · filter_upwards [𝒧 k₁] with k hk
    have hk1 : 1 ≤ k := le_trans hk₁pos hk
    have hCk : |C| < (k : ℝ) := by
      have hle : (k₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hconvk := hconv k hk1 hCk
    have hsk : (0 : ℝ) < (k : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one hk1
    have hsqrt : (0 : ℝ) < 𝒣 (k : ℝ) := 𝒻.mpr hsk
    have hsqne : 𝒣 (k : ℝ) ≠ 0 := ne_of_gt hsqrt
    have hkne : (k : ℝ) ≠ 0 := ne_of_gt hsk
    have hMCne : (k : ℝ) - C ≠ 0 := ne_of_gt (by
      have hCab : C < (k : ℝ) := (abs_lt.mp hCk).2
      linarith)
    have e : lrA (𝒠 (k : ℝ)) / 𝒣 (k : ℝ)
        ≤ ((3 / 2) * lrJ (𝒠 (k : ℝ)) / ((k : ℝ) - C))
          / 𝒣 (k : ℝ) :=
      div_le_div_of_nonneg_right hconvk.2 (𝓂 _)
    have e2 : ((3 / 2) * lrJ (𝒠 (k : ℝ)) / ((k : ℝ) - C))
          / 𝒣 (k : ℝ)
        = (3 / 2) * ((lrJ (𝒠 (k : ℝ)) / (k : ℝ) ^ (3 / 2 : ℝ))
          * ((k : ℝ) / ((k : ℝ) - C))) := by
      rw [hrpow k hk1]
      field_simp
    rw [e2] at e
    exact e

/-- Shifted end: `A(e^k) / √(k+1) → α`. -/
private lemma lr_A_seq_low (α : ℝ)
    (hAseq : 𝒥
      (fun k : ℕ => lrA (𝒠 (k : ℝ)) / 𝒣 (k : ℝ))
      𝒤 (nhds α)) :
    𝒥
      (fun k : ℕ => lrA (𝒠 (k : ℝ)) / 𝒣 (((k + 1 : ℕ)) : ℝ))
      𝒤 (nhds α) := by
  have hratio : 𝒥
      (fun k : ℕ => 𝒣 (k : ℝ) / 𝒣 (((k + 1 : ℕ)) : ℝ))
      𝒤 (nhds 1) := by
    have hbase : 𝒥 (fun k : ℕ => (k : ℝ) / (((k + 1 : ℕ)) : ℝ))
        𝒤 (nhds 1) := by
      have h := lr_nat_div_add_tendsto (1 : ℝ)
      refine h.congr' ?_
      filter_upwards with k
      have hcast : (((k + 1 : ℕ)) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hcast]
    have h2 := (𝔚.tendsto 1).comp hbase
    rw [𝕃] at h2
    refine h2.congr' ?_
    filter_upwards with k
    exact 𝔟 (𝒵 k) _
  have hmul := hAseq.mul hratio
  have heq : (fun k : ℕ => (lrA (𝒠 (k : ℝ)) / 𝒣 (k : ℝ))
          * (𝒣 (k : ℝ) / 𝒣 (((k + 1 : ℕ)) : ℝ)))
        =ᶠ[𝒤]
        (fun k : ℕ => lrA (𝒠 (k : ℝ)) / 𝒣 (((k + 1 : ℕ)) : ℝ)) := by
    filter_upwards [𝒧 1] with k hk
    have hsk : (0 : ℝ) < (k : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one hk
    have hsq : 𝒣 (k : ℝ) ≠ 0 := ne_of_gt (𝒻.mpr hsk)
    have hsq1 : 𝒣 (((k + 1 : ℕ)) : ℝ) ≠ 0 := ne_of_gt (𝒻.mpr
      (by exact_mod_cast 𝕷 k))
    field_simp
  have h2 := hmul.congr' heq
  simpa [mul_one] using h2

/-- Shifted end: `A(e^{k+1}) / √k → α`. -/
private lemma lr_A_seq_high (α : ℝ)
    (hAseq : 𝒥
      (fun k : ℕ => lrA (𝒠 (k : ℝ)) / 𝒣 (k : ℝ))
      𝒤 (nhds α)) :
    𝒥
      (fun k : ℕ => lrA (𝒠 (((k + 1 : ℕ)) : ℝ)) / 𝒣 (k : ℝ))
      𝒤 (nhds α) := by
  have hshift : 𝒥
      (fun k : ℕ => lrA (𝒠 (((k + 1 : ℕ)) : ℝ))
        / 𝒣 (((k + 1 : ℕ)) : ℝ))
      𝒤 (nhds α) := by
    have hiff := tendsto_add_atTop_iff_nat (l := nhds α)
      (f := fun k : ℕ => lrA (𝒠 (k : ℝ)) / 𝒣 (k : ℝ)) 1
    exact hiff.mpr hAseq
  have hratio : 𝒥
      (fun k : ℕ => 𝒣 (((k + 1 : ℕ)) : ℝ) / 𝒣 (k : ℝ))
      𝒤 (nhds 1) := by
    have hbase : 𝒥 (fun k : ℕ => (((k + 1 : ℕ)) : ℝ) / (k : ℝ))
        𝒤 (nhds 1) := by
      have h0 : 𝒥 (fun k : ℕ => (1 : ℝ) / (k : ℝ))
          𝒤 (nhds 0) :=
        tendsto_const_div_atTop_nhds_zero_nat 1
      have h1 : 𝒥 (fun k : ℕ => 1 + (1 : ℝ) / (k : ℝ))
          𝒤 (nhds (1 + 0)) :=
        tendsto_const_nhds.add h0
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [𝒧 1] with k hk
      have hsk : (k : ℝ) ≠ 0 := by
        have : k ≠ 0 := by omega
        exact_mod_cast this
      have hcast : (((k + 1 : ℕ)) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hcast, add_div, div_self hsk]
    have h2 := (𝔚.tendsto 1).comp hbase
    rw [𝕃] at h2
    refine h2.congr' ?_
    filter_upwards with k
    exact 𝔟 (𝒵 _) _
  have hmul := hshift.mul hratio
  have heq : (fun k : ℕ => (lrA (𝒠 (((k + 1 : ℕ)) : ℝ))
          / 𝒣 (((k + 1 : ℕ)) : ℝ))
          * (𝒣 (((k + 1 : ℕ)) : ℝ) / 𝒣 (k : ℝ)))
        =ᶠ[𝒤]
        (fun k : ℕ => lrA (𝒠 (((k + 1 : ℕ)) : ℝ)) / 𝒣 (k : ℝ)) := by
    filter_upwards with k
    have hS : 𝒣 (((k + 1 : ℕ)) : ℝ) ≠ 0 := ne_of_gt (𝒻.mpr
      (by exact_mod_cast 𝕷 k))
    field_simp
  have h2 := hmul.congr' heq
  simpa [mul_one] using h2

/-- `A(x) / √(log x)` converges to a positive limit. -/
private lemma lr_A_tendsto :
    ∃ α : ℝ, 0 < α ∧
      𝒥 (fun x => lrA x / 𝒣 (𝒝 x))
        𝒤 (nhds α) := by
  obtain ⟨α, hαpos, hAseq⟩ := lr_A_seq_tendsto
  have hlow := lr_A_seq_low α hAseq
  have hhigh := lr_A_seq_high α hAseq
  have hk_tend : 𝒥 (fun x : ℝ => ⌊𝒝 x⌋₊)
      𝒤 𝒤 :=
    tendsto_nat_floor_atTop.comp 𝓚
  have hlowx : 𝒥
      (fun x : ℝ => lrA (𝒠 (⌊𝒝 x⌋₊ : ℝ)) / 𝒣 (((⌊𝒝 x⌋₊ + 1 : ℕ)) : ℝ))
      𝒤 (nhds α) := hlow.comp hk_tend
  have hhighx : 𝒥
      (fun x : ℝ => lrA (𝒠 (((⌊𝒝 x⌋₊ + 1 : ℕ)) : ℝ)) / 𝒣 ((⌊𝒝 x⌋₊ : ℕ) : ℝ))
      𝒤 (nhds α) := hhigh.comp hk_tend
  refine ⟨α, hαpos, ?_⟩
  have key_lo : ∀ᶠ x : ℝ in 𝒤,
      lrA (𝒠 (⌊𝒝 x⌋₊ : ℝ)) / 𝒣 (((⌊𝒝 x⌋₊ + 1 : ℕ)) : ℝ)
        ≤ lrA x / 𝒣 (𝒝 x) := by
    filter_upwards [𝒧 (𝒠 1)] with x hxe
    have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (𝒹 1) hxe
    have hlog1 : (1 : ℝ) ≤ 𝒝 x := by
      have h := 𝓧 (𝒹 1) hxe
      rwa [𝓙] at h
    have hlognn : (0 : ℝ) ≤ 𝒝 x := by linarith
    have hkd : ((⌊𝒝 x⌋₊ : ℕ) : ℝ) ≤ 𝒝 x := 𝓎 hlognn
    have hku : 𝒝 x < ((⌊𝒝 x⌋₊ : ℕ) : ℝ) + 1 := 𝔂 _
    have hexpk : 𝒠 ((⌊𝒝 x⌋₊ : ℕ) : ℝ) ≤ x := by
      have h := 𝔴.mpr hkd
      rwa [𝔥 hxpos] at h
    have hcast1 : ((((⌊𝒝 x⌋₊ + 1 : ℕ))) : ℝ)
        = ((⌊𝒝 x⌋₊ : ℕ) : ℝ) + 1 := by push_cast; ring
    have hAle1 : lrA (𝒠 ((⌊𝒝 x⌋₊ : ℕ) : ℝ)) ≤ lrA x :=
      lrA_mono hexpk
    have hsq2 : 𝒣 (𝒝 x)
        ≤ 𝒣 ((((⌊𝒝 x⌋₊ + 1 : ℕ))) : ℝ) := by
      rw [hcast1]
      exact 𝓖 hku.le
    have hsqrt_log : (0 : ℝ) < 𝒣 (𝒝 x) :=
      𝒻.mpr (by linarith)
    calc lrA (𝒠 ((⌊𝒝 x⌋₊ : ℕ) : ℝ)) / 𝒣 ((((⌊𝒝 x⌋₊ + 1 : ℕ))) : ℝ)
        ≤ lrA (𝒠 ((⌊𝒝 x⌋₊ : ℕ) : ℝ)) / 𝒣 (𝒝 x) :=
          div_le_div_of_nonneg_left (lrA_nonneg _) hsqrt_log hsq2
      _ ≤ lrA x / 𝒣 (𝒝 x) :=
          div_le_div_of_nonneg_right hAle1 hsqrt_log.le
  have key_hi : ∀ᶠ x : ℝ in 𝒤,
      lrA x / 𝒣 (𝒝 x)
        ≤ lrA (𝒠 ((((⌊𝒝 x⌋₊ + 1 : ℕ))) : ℝ)) / 𝒣 (((⌊𝒝 x⌋₊ : ℕ)) : ℝ) := by
    filter_upwards [𝒧 (𝒠 1)] with x hxe
    have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (𝒹 1) hxe
    have hlog1 : (1 : ℝ) ≤ 𝒝 x := by
      have h := 𝓧 (𝒹 1) hxe
      rwa [𝓙] at h
    have hlognn : (0 : ℝ) ≤ 𝒝 x := by linarith
    have hk1 : 1 ≤ ⌊𝒝 x⌋₊ := (𝓭 _).mpr hlog1
    have hkd : ((⌊𝒝 x⌋₊ : ℕ) : ℝ) ≤ 𝒝 x := 𝓎 hlognn
    have hku : 𝒝 x < ((⌊𝒝 x⌋₊ : ℕ) : ℝ) + 1 := 𝔂 _
    have hsk : (0 : ℝ) < ((⌊𝒝 x⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one hk1
    have hcast1 : ((((⌊𝒝 x⌋₊ + 1 : ℕ))) : ℝ)
        = ((⌊𝒝 x⌋₊ : ℕ) : ℝ) + 1 := by push_cast; ring
    have hxexp : x < 𝒠 ((((⌊𝒝 x⌋₊ + 1 : ℕ))) : ℝ) := by
      have h := Ĥ.mpr hku
      rw [𝔥 hxpos, ← hcast1] at h
      exact h
    have hAle2 : lrA x ≤ lrA (𝒠 ((((⌊𝒝 x⌋₊ + 1 : ℕ))) : ℝ)) :=
      lrA_mono hxexp.le
    have hsq1 : 𝒣 (((⌊𝒝 x⌋₊ : ℕ)) : ℝ)
        ≤ 𝒣 (𝒝 x) := 𝓖 hkd
    have hsqrt_log : (0 : ℝ) < 𝒣 (𝒝 x) :=
      𝒻.mpr (by linarith)
    calc lrA x / 𝒣 (𝒝 x)
        ≤ lrA (𝒠 ((((⌊𝒝 x⌋₊ + 1 : ℕ))) : ℝ)) / 𝒣 (𝒝 x) :=
          div_le_div_of_nonneg_right hAle2 hsqrt_log.le
      _ ≤ lrA (𝒠 ((((⌊𝒝 x⌋₊ + 1 : ℕ))) : ℝ)) / 𝒣 (((⌊𝒝 x⌋₊ : ℕ)) : ℝ) :=
          div_le_div_of_nonneg_left (lrA_nonneg _)
            (𝒻.mpr hsk) hsq1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlowx hhighx key_lo key_hi

/-- `A(x)` tends to infinity. -/
private lemma lr_A_atTop (α : ℝ) (hα : 0 < α)
    (hA : 𝒥 (fun x => lrA x / 𝒣 (𝒝 x))
      𝒤 (nhds α)) :
    𝒥 lrA 𝒤 𝒤 := by
  have hsqrt : 𝒥 (fun x : ℝ => 𝒣 (𝒝 x))
      𝒤 𝒤 := by
    have h1 : 𝒥 (fun y : ℝ => y ^ (1/2 : ℝ))
        𝒤 𝒤 :=
      tendsto_rpow_atTop (by norm_num)
    have h2 := h1.comp 𝓚
    refine h2.congr' ?_
    filter_upwards with x
    exact (𝓻 _).symm
  have hAev : ∀ᶠ x : ℝ in 𝒤, α / 2 ≤ lrA x / 𝒣 (𝒝 x) := by
    have hmem : Set.Ioi (α / 2) ∈ nhds α := Ioi_mem_nhds (by linarith)
    filter_upwards [hA.eventually hmem] with x hx
    exact le_of_lt (𝔉.mp hx)
  have hlogev : ∀ᶠ x : ℝ in 𝒤, (1:ℝ) ≤ 𝒝 x :=
    𝓚.eventually (𝒧 1)
  have hev : ∀ᶠ x : ℝ in 𝒤, 𝒣 (𝒝 x) * (α / 2) ≤ lrA x := by
    filter_upwards [hAev, hlogev] with x hx1 hx2
    have hpos : (0:ℝ) < 𝒣 (𝒝 x) :=
      𝒻.mpr (by linarith)
    have h := (le_div_iff₀ hpos).mp hx1
    linarith [h]
  exact ď _ hev
    (hsqrt.atTop_mul_const (by linarith))

/-- The log-weighted sum over the natural density:
`(Σ_{n ≤ x} lrH n · log n) / (x · A(x)) → 1 / 2`. -/
private lemma lr_L_tendsto :
    𝒥
      (fun x => (∑ n ∈ 𝒢 0 ⌊x⌋₊, lrH n * 𝒝 (n : ℝ))
        / (x * lrA x))
      𝒤 (nhds (1 / 2 : ℝ)) := by
  obtain ⟨α, hαpos, hA⟩ := lr_A_tendsto
  have hAinf := lr_A_atTop α hαpos hA
  have hKpos : (0:ℝ) < 𝒝 4 + 4 := by
    have h := 𝓑 (by norm_num : (1:ℝ) < 4)
    linarith
  have hK1 : (1/2 : ℝ) ≤ 𝒝 4 + 4 := by
    have h := 𝓑 (by norm_num : (1:ℝ) < 4)
    linarith
  have hK : ∀ y : ℝ, 0 ≤ y → |lrPsi y - y / 2| ≤ (𝒝 4 + 4) * y := by
    intro y hy
    have h1 : 0 ≤ lrPsi y := lrPsi_nonneg y
    have h2 : lrPsi y ≤ (𝒝 4 + 4) * y := lrPsi_le_mul_self hy
    have h3 : (0:ℝ) ≤ y / 2 := by linarith
    have h4 : y / 2 ≤ (𝒝 4 + 4) * y := by
      have hnn := mul_nonneg (sub_nonneg.mpr hK1) hy
      linarith
    rw [abs_le]
    constructor <;> linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hevY : ∀ᶠ y : ℝ in 𝒤, dist (lrPsi y / y) (1/2) ≤ ε/4 :=
    lr_psi_tendsto.eventually
      (Metric.closedBall_mem_nhds (1/2 : ℝ) (show (0:ℝ) < ε/4 by linarith))
  obtain ⟨Y₀, hY₀⟩ := 𝓳.mp hevY
  set Y : ℝ := max Y₀ 1 with hYdef
  have hY1 : (1:ℝ) ≤ Y := le_max_right _ _
  have hYpos : (0:ℝ) < Y := by linarith
  have hYrel : ∀ y : ℝ, Y ≤ y → |lrPsi y - y/2| ≤ (ε/4) * y := by
    intro y hy
    have hy0 : (0:ℝ) < y := lt_of_lt_of_le hYpos hy
    have h := hY₀ y (le_trans (le_max_left _ _) hy)
    rw [𝔦] at h
    have hyne : y ≠ 0 := ne_of_gt hy0
    have e : lrPsi y - y/2 = y * (lrPsi y / y - 1/2) := by
      field_simp
    rw [e, abs_mul, abs_of_nonneg hy0.le]
    calc y * |lrPsi y / y - 1 / 2| ≤ y * (ε/4) :=
        mul_le_mul_of_nonneg_left h hy0.le
      _ = (ε/4) * y := by ring
  have hBpos : (0:ℝ) < 4 * ((𝒝 4 + 4) * Y) / ε :=
    div_pos (mul_pos (by norm_num) (mul_pos hKpos hYpos)) hε
  have hB : ∀ᶠ x : ℝ in 𝒤, 4 * ((𝒝 4 + 4) * Y) / ε ≤ lrA x :=
    hAinf.eventually (𝒧 _)
  filter_upwards [𝒧 1, hB] with x hx1 hBA
  have hx0 : (0:ℝ) ≤ x := by linarith
  have hxpos : (0:ℝ) < x := by linarith
  have hApos : (0:ℝ) < lrA x := lt_of_lt_of_le hBpos hBA
  have hxA : (0:ℝ) < x * lrA x := mul_pos hxpos hApos
  have hhalf : x / 2 * lrA x
      = ∑ m ∈ 𝒢 0 ⌊x⌋₊, lrH m * (x / (2 * (m:ℝ))) := by
    have hlrA : lrA x = ∑ m ∈ 𝒢 0 ⌊x⌋₊, lrH m / (m:ℝ) := rfl
    rw [hlrA, 𝔵]
    apply 𝒭 rfl
    intro m _
    ring
  have hdiff : (∑ n ∈ 𝒢 0 ⌊x⌋₊, lrH n * 𝒝 (n:ℝ)) - x/2 * lrA x
      = ∑ m ∈ 𝒢 0 ⌊x⌋₊, lrH m * (lrPsi (x/(m:ℝ)) - x/(2*(m:ℝ))) := by
    rw [lr_L_eq, hhalf, ← 𝓌]
    apply 𝒭 rfl
    intro m _
    ring
  have hbig : ∀ m ∈ 𝒢 0 ⌊x⌋₊, Y ≤ x/(m:ℝ) →
      |lrH m * (lrPsi (x/(m:ℝ)) - x/(2*(m:ℝ)))| ≤ (ε/4) * (x * (lrH m/(m:ℝ))) := by
    intro m hmI hYm
    have hm1 : 1 ≤ m := (𝒩.mp hmI).1
    have hmpos : (0:ℝ) < (m:ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one hm1
    have h1 := hYrel _ hYm
    have hnn : (0:ℝ) ≤ lrH m := lrH_nonneg m
    have e : x / (2 * (m:ℝ)) = (x/(m:ℝ)) / 2 := by ring
    rw [abs_mul, abs_of_nonneg hnn]
    calc lrH m * |lrPsi (x/(m:ℝ)) - x/(2*(m:ℝ))|
        = lrH m * |lrPsi (x/(m:ℝ)) - (x/(m:ℝ))/2| := by rw [e]
      _ ≤ lrH m * ((ε/4) * (x/(m:ℝ))) :=
          mul_le_mul_of_nonneg_left h1 hnn
      _ = (ε/4) * (x * (lrH m/(m:ℝ))) := by ring
  have hsmall : ∀ m ∈ 𝒢 0 ⌊x⌋₊, ¬ Y ≤ x/(m:ℝ) →
      |lrH m * (lrPsi (x/(m:ℝ)) - x/(2*(m:ℝ)))| ≤ (𝒝 4 + 4) * Y := by
    intro m hmI hYm
    have hm1 : 1 ≤ m := (𝒩.mp hmI).1
    have hmpos : (0:ℝ) < (m:ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one hm1
    have hlt : x/(m:ℝ) < Y := lt_of_not_ge hYm
    have hxm0 : (0:ℝ) ≤ x/(m:ℝ) := div_nonneg hx0 hmpos.le
    have h1 := hK _ hxm0
    have hle1 : lrH m ≤ 1 := lrH_le_one m
    have hnn : (0:ℝ) ≤ lrH m := lrH_nonneg m
    have e : x / (2 * (m:ℝ)) = (x/(m:ℝ)) / 2 := by ring
    rw [← e] at h1
    calc |lrH m * (lrPsi (x/(m:ℝ)) - x/(2*(m:ℝ)))|
        = lrH m * |lrPsi (x/(m:ℝ)) - x/(2*(m:ℝ))| := by
          rw [abs_mul, abs_of_nonneg hnn]
      _ ≤ 1 * ((𝒝 4 + 4) * (x/(m:ℝ))) :=
          mul_le_mul hle1 h1 (abs_nonneg _) (by norm_num)
      _ = (𝒝 4 + 4) * (x/(m:ℝ)) := one_mul _
      _ ≤ (𝒝 4 + 4) * Y :=
          mul_le_mul_of_nonneg_left hlt.le hKpos.le
  have hbig_sum : ∑ m ∈ (𝒢 0 ⌊x⌋₊).filter
        (fun (m : ℕ) => Y ≤ x/(m:ℝ)),
        |lrH m * (lrPsi (x/(m:ℝ)) - x/(2*(m:ℝ)))|
      ≤ ∑ m ∈ 𝒢 0 ⌊x⌋₊, (ε/4) * (x * (lrH m/(m:ℝ))) :=
    le_trans
      (𝓆 (fun m hm =>
        hbig m (𝓰 m hm) ((𝒶.mp hm).2)))
      (𝒺
        (𝕎 _ _)
        (fun m _ _ => mul_nonneg (show (0:ℝ) ≤ ε/4 by linarith)
          (mul_nonneg hx0
            (div_nonneg (lrH_nonneg m) (𝒵 m)))))
  have hcardx : (((𝒢 0 ⌊x⌋₊).filter
      (fun (m : ℕ) => ¬ Y ≤ x/(m:ℝ))).card : ℝ) ≤ x := by
    calc (((𝒢 0 ⌊x⌋₊).filter
        (fun (m : ℕ) => ¬ Y ≤ x/(m:ℝ))).card : ℝ)
        ≤ (((𝒢 0 ⌊x⌋₊).card : ℕ) : ℝ) := by
            exact_mod_cast ċ _ _
      _ = (⌊x⌋₊ : ℝ) := by rw [𝕸, Nat.sub_zero]
      _ ≤ x := 𝓎 hx0
  have hsmall_sum : ∑ m ∈ (𝒢 0 ⌊x⌋₊).filter
        (fun (m : ℕ) => ¬ Y ≤ x/(m:ℝ)),
        |lrH m * (lrPsi (x/(m:ℝ)) - x/(2*(m:ℝ)))|
      ≤ x * ((𝒝 4 + 4) * Y) :=
    le_trans
      (𝓆 (fun m hm =>
        hsmall m (𝓰 m hm) ((𝒶.mp hm).2)))
      (le_trans
        (le_of_eq (by rw [𝔧, nsmul_eq_mul]))
        (mul_le_mul_of_nonneg_right hcardx
          (mul_nonneg hKpos.le hYpos.le)))
  have hsum_le : |(∑ n ∈ 𝒢 0 ⌊x⌋₊, lrH n * 𝒝 (n:ℝ)) - x/2 * lrA x|
      ≤ (ε/4) * (x * lrA x) + x * ((𝒝 4 + 4) * Y) := by
    rw [hdiff]
    calc |∑ m ∈ 𝒢 0 ⌊x⌋₊, lrH m * (lrPsi (x/(m:ℝ)) - x/(2*(m:ℝ)))|
        ≤ ∑ m ∈ 𝒢 0 ⌊x⌋₊,
            |lrH m * (lrPsi (x/(m:ℝ)) - x/(2*(m:ℝ)))| := 𝓠 _ _
      _ = (∑ m ∈ (𝒢 0 ⌊x⌋₊).filter (fun (m : ℕ) => Y ≤ x/(m:ℝ)),
              |lrH m * (lrPsi (x/(m:ℝ)) - x/(2*(m:ℝ)))|)
          + (∑ m ∈ (𝒢 0 ⌊x⌋₊).filter (fun (m : ℕ) => ¬ Y ≤ x/(m:ℝ)),
              |lrH m * (lrPsi (x/(m:ℝ)) - x/(2*(m:ℝ)))|) :=
          (𝖖 _ _ _).symm
      _ ≤ (∑ m ∈ 𝒢 0 ⌊x⌋₊, (ε/4) * (x * (lrH m/(m:ℝ))))
          + x * ((𝒝 4 + 4) * Y) :=
          _root_.add_le_add hbig_sum hsmall_sum
      _ = (ε/4) * (x * lrA x) + x * ((𝒝 4 + 4) * Y) := by
          congr 1
          calc ∑ m ∈ 𝒢 0 ⌊x⌋₊, (ε/4) * (x * (lrH m/(m:ℝ)))
              = (ε/4) * x * ∑ m ∈ 𝒢 0 ⌊x⌋₊, (lrH m/(m:ℝ)) := by
                rw [𝔵]
                apply 𝒭 rfl
                intro m _
                ring
            _ = (ε/4) * (x * lrA x) := by
                have hlrA : lrA x = ∑ m ∈ 𝒢 0 ⌊x⌋₊, lrH m/(m:ℝ) := rfl
                rw [hlrA]
                ring
  have e : (∑ n ∈ 𝒢 0 ⌊x⌋₊, lrH n * 𝒝 (n:ℝ)) / (x * lrA x) - 1/2
      = ((∑ n ∈ 𝒢 0 ⌊x⌋₊, lrH n * 𝒝 (n:ℝ)) - x/2 * lrA x)
        / (x * lrA x) := by
    have hxAne : x * lrA x ≠ 0 := ne_of_gt hxA
    field_simp
  have hBY : (𝒝 4 + 4) * Y / lrA x ≤ ε/4 := by
    rw [div_le_iff₀ hApos]
    have h2 : 4 * ((𝒝 4 + 4) * Y) ≤ lrA x * ε := by
      rwa [div_le_iff₀ hε] at hBA
    linarith [h2]
  have hfin : |(∑ n ∈ 𝒢 0 ⌊x⌋₊, lrH n * 𝒝 (n:ℝ)) / (x * lrA x)
      - 1/2| ≤ ε/2 := by
    rw [e, abs_div, abs_of_nonneg hxA.le, div_le_iff₀ hxA]
    have h1 : x * ((𝒝 4 + 4) * Y) ≤ (ε/4) * (x * lrA x) := by
      have e2 : x * ((𝒝 4 + 4) * Y)
          = (x * lrA x) * ((𝒝 4 + 4) * Y / lrA x) := by
        have hAne : lrA x ≠ 0 := ne_of_gt hApos
        field_simp
      rw [e2]
      calc (x * lrA x) * ((𝒝 4 + 4) * Y / lrA x)
          ≤ (x * lrA x) * (ε/4) :=
            mul_le_mul_of_nonneg_left hBY hxA.le
        _ = (ε/4) * (x * lrA x) := by ring
    linarith [hsum_le, h1]
  change dist ((∑ n ∈ 𝒢 0 ⌊x⌋₊, lrH n * 𝒝 (n:ℝ)) / (x * lrA x))
    (1/2 : ℝ) < ε
  rw [𝔦]
  linarith [hfin, hε]

/-- For `x ≥ 1`: `∑_{n ≤ x} log (x / n) ≤ x`, via `N!`. -/
private lemma lr_log_sum_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ 𝒢 0 ⌊x⌋₊, 𝒝 (x / (n:ℝ)) ≤ x := by
  set N : ℕ := ⌊x⌋₊ with hNdef
  have hN1 : 1 ≤ N := (𝓭 x).mpr hx
  have hNpos : (0:ℝ) < (N:ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one hN1
  have hNnn : (0:ℝ) ≤ (N:ℝ) := le_of_lt hNpos
  have hxpos : (0:ℝ) < x := lt_of_lt_of_le zero_lt_one hx
  have hIoc : 𝒢 0 N = 𝓱 1 (N+1) := by
    ext n
    simp only [𝒩, 𝕨]
    omega
  have hlogne : ∀ i ∈ 𝓱 1 (N+1), ((i : ℕ):ℝ) ≠ 0 := by
    intro i hi
    have hi1 : 1 ≤ i := (𝕨.mp hi).1
    exact_mod_cast ne_of_gt (lt_of_lt_of_le zero_lt_one hi1)
  have hlogfact : ∑ n ∈ 𝓱 1 (N+1), 𝒝 ((n:ℕ):ℝ)
      = 𝒝 (((𝓓 N : ℕ)):ℝ) := by
    have hprod : (∏ i ∈ 𝓱 1 (N+1), ((i:ℕ):ℝ)) = (((𝓓 N : ℕ)):ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast 𝖞 N
    rw [← hprod]
    exact (ğ hlogne).symm
  have hS : ∑ n ∈ 𝒢 0 N, 𝒝 (x/(n:ℝ))
      = (N:ℝ) * 𝒝 x - 𝒝 (((𝓓 N : ℕ)):ℝ) := by
    rw [hIoc]
    calc ∑ n ∈ 𝓱 1 (N+1), 𝒝 (x/((n:ℕ):ℝ))
        = ∑ n ∈ 𝓱 1 (N+1),
            (𝒝 x - 𝒝 ((n:ℕ):ℝ)) := 𝒭 rfl (fun i hi => 𝓍 (ne_of_gt hxpos) (hlogne i hi))
      _ = (𝓱 1 (N+1)).card • 𝒝 x
          - ∑ n ∈ 𝓱 1 (N+1), 𝒝 ((n:ℕ):ℝ) := by
          rw [𝓌, 𝔧]
      _ = (N:ℝ) * 𝒝 x - 𝒝 (((𝓓 N : ℕ)):ℝ) := by
          have hcard : (𝓱 1 (N+1)).card = N := by simp [Nat.card_Ico]
          rw [hlogfact, hcard, nsmul_eq_mul]
  have hfact : (N:ℝ) * 𝒝 (N:ℝ) - 𝒝 (((𝓓 N : ℕ)):ℝ) ≤ (N:ℝ) := by
    have hexp : HasSum (fun n : ℕ => (N:ℝ)^n / (((𝓓 n : ℕ)):ℝ))
        (𝒠 (N:ℝ)) := by
      have h : HasSum (fun n : ℕ => (N:ℝ)^n / (((𝓓 n : ℕ)):ℝ))
          (NormedSpace.exp (N:ℝ)) :=
        NormedSpace.expSeries_div_hasSum_exp _
      rwa [← Real.exp_eq_exp_ℝ] at h
    have hfact_le : (N:ℝ)^N / (((𝓓 N : ℕ)):ℝ) ≤ 𝒠 (N:ℝ) := by
      have hle := hexp.summable.sum_le_tsum {N} (fun i _ =>
        div_nonneg (pow_nonneg hNnn _) (𝒵 _))
      rw [𝓬, hexp.tsum_eq] at hle
      exact hle
    have hpos1 : (0:ℝ) < (N:ℝ)^N / (((𝓓 N : ℕ)):ℝ) :=
      div_pos (pow_pos hNpos _)
        (𝔬.mpr (𝕥 _))
    have h2 := 𝓧 hpos1 hfact_le
    rw [𝓙] at h2
    have e : 𝒝 ((N:ℝ)^N / (((𝓓 N : ℕ)):ℝ))
        = (N:ℝ) * 𝒝 (N:ℝ) - 𝒝 (((𝓓 N : ℕ)):ℝ) := by
      rw [𝓍 (ne_of_gt (pow_pos hNpos _))
        (ne_of_gt (𝔬.mpr (𝕥 _))), 𝕳]
    rwa [e] at h2
  have hxd : (N:ℝ) * 𝒝 (x/(N:ℝ)) ≤ x - (N:ℝ) := by
    have h1 : 𝒝 (x/(N:ℝ)) ≤ x/(N:ℝ) - 1 := 𝔿 (div_pos hxpos hNpos)
    have hNne : (N:ℝ) ≠ 0 := ne_of_gt hNpos
    have h2 := mul_le_mul_of_nonneg_left h1 hNnn
    have e : (N:ℝ) * (x/(N:ℝ) - 1) = x - (N:ℝ) := by
      rw [mul_sub, mul_one]
      congr 1
      rw [mul_comm]
      exact div_mul_cancel₀ _ hNne
    rwa [e] at h2
  have hsplit : (N:ℝ) * 𝒝 x
      = (N:ℝ) * 𝒝 (x/(N:ℝ)) + (N:ℝ) * 𝒝 (N:ℝ) := by
    have e : 𝒝 (x/(N:ℝ)) = 𝒝 x - 𝒝 (N:ℝ) := 𝓍 (ne_of_gt hxpos) (ne_of_gt hNpos)
    rw [e]
    ring
  linarith [hS, hfact, hxd, hsplit]

/-- Natural density: `H(x) · √(log x) / x → α / 2`. -/
private lemma lr_count_tendsto (α : ℝ)
    (hA : 𝒥 (fun x => lrA x / 𝒣 (𝒝 x))
      𝒤 (nhds α)) :
    𝒥 (fun x => lrCount x * 𝒣 (𝒝 x) / x)
      𝒤 (nhds (α / 2)) := by
  obtain ⟨α', hα'pos, hA'⟩ := lr_A_tendsto
  have hAinf := lr_A_atTop α' hα'pos hA'
  -- The `J₂` sum and its bounds.
  have hJ2eq : ∀ x : ℝ, 1 ≤ x →
      (∑ n ∈ 𝒢 0 ⌊x⌋₊, lrH n * 𝒝 (x/(n:ℝ)))
      = lrCount x * 𝒝 x
        - (∑ n ∈ 𝒢 0 ⌊x⌋₊, lrH n * 𝒝 (n:ℝ)) := by
    intro x hx
    have hxpos : (0:ℝ) < x := lt_of_lt_of_le zero_lt_one hx
    have hlrC : lrCount x = ∑ n ∈ 𝒢 0 ⌊x⌋₊, lrH n := rfl
    rw [hlrC, 𝓫, ← 𝓌]
    apply 𝒭 rfl
    intro n hn
    have hn1 : 1 ≤ n := (𝒩.mp hn).1
    have hnpos : (0:ℝ) < (n:ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one hn1
    rw [𝓍 (ne_of_gt hxpos) (ne_of_gt hnpos)]
    ring
  have hJ2nn : ∀ᶠ x : ℝ in 𝒤,
      0 ≤ (∑ n ∈ 𝒢 0 ⌊x⌋₊, lrH n * 𝒝 (x/(n:ℝ)))
        / (x * lrA x) := by
    filter_upwards [𝒧 1] with x hx
    have hxpos : (0:ℝ) < x := lt_of_lt_of_le zero_lt_one hx
    have hApos : (0:ℝ) < lrA x :=
      lt_of_lt_of_le (by norm_num) (lrA_ge_one hx)
    apply div_nonneg _ (mul_nonneg hxpos.le hApos.le)
    apply 𝓅
    intro n hn
    have hn1 : 1 ≤ n := (𝒩.mp hn).1
    have hnpos : (0:ℝ) < (n:ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one hn1
    have hnx : (n:ℝ) ≤ x := by
      have h1 : n ≤ ⌊x⌋₊ := (𝒩.mp hn).2
      exact le_trans (by exact_mod_cast h1) (𝓎 (by linarith))
    have hlog : 0 ≤ 𝒝 (x/(n:ℝ)) := by
      apply 𝒸
      rw [le_div_iff₀ hnpos]
      simpa using hnx
    exact mul_nonneg (lrH_nonneg n) hlog
  have hJ2le : ∀ᶠ x : ℝ in 𝒤,
      (∑ n ∈ 𝒢 0 ⌊x⌋₊, lrH n * 𝒝 (x/(n:ℝ)))
        / (x * lrA x) ≤ 1 / lrA x := by
    filter_upwards [𝒧 1] with x hx
    have hxpos : (0:ℝ) < x := lt_of_lt_of_le zero_lt_one hx
    have hApos : (0:ℝ) < lrA x :=
      lt_of_lt_of_le (by norm_num) (lrA_ge_one hx)
    have hxA : (0:ℝ) < x * lrA x := mul_pos hxpos hApos
    have hJle : (∑ n ∈ 𝒢 0 ⌊x⌋₊, lrH n * 𝒝 (x/(n:ℝ))) ≤ x := by
      calc ∑ n ∈ 𝒢 0 ⌊x⌋₊, lrH n * 𝒝 (x/(n:ℝ))
          ≤ ∑ n ∈ 𝒢 0 ⌊x⌋₊, 𝒝 (x/(n:ℝ)) := by
            apply 𝓆
            intro n hn
            have hn1 : 1 ≤ n := (𝒩.mp hn).1
            have hnpos : (0:ℝ) < (n:ℝ) := by
              exact_mod_cast lt_of_lt_of_le zero_lt_one hn1
            have hnx : (n:ℝ) ≤ x := by
              have h1 : n ≤ ⌊x⌋₊ := (𝒩.mp hn).2
              exact le_trans (by exact_mod_cast h1)
                (𝓎 (by linarith))
            have hlog : 0 ≤ 𝒝 (x/(n:ℝ)) := by
              apply 𝒸
              rw [le_div_iff₀ hnpos]
              simpa using hnx
            calc lrH n * 𝒝 (x/(n:ℝ))
                ≤ 1 * 𝒝 (x/(n:ℝ)) :=
                  mul_le_mul_of_nonneg_right (lrH_le_one n) hlog
              _ = 𝒝 (x/(n:ℝ)) := one_mul _
        _ ≤ x := lr_log_sum_le hx
    calc (∑ n ∈ 𝒢 0 ⌊x⌋₊, lrH n * 𝒝 (x/(n:ℝ))) / (x * lrA x)
        ≤ x / (x * lrA x) :=
          div_le_div_of_nonneg_right hJle hxA.le
      _ = 1 / lrA x := by
          have hxne : x ≠ 0 := ne_of_gt hxpos
          have hAne : lrA x ≠ 0 := ne_of_gt hApos
          field_simp
  have h1A : 𝒥 (fun x => 1 / lrA x) 𝒤 (nhds 0) := by
    have h := tendsto_inv_atTop_zero.comp hAinf
    refine h.congr' ?_
    filter_upwards with x
    exact (one_div _).symm
  have hJ2 : 𝒥
      (fun x => (∑ n ∈ 𝒢 0 ⌊x⌋₊, lrH n * 𝒝 (x/(n:ℝ)))
        / (x * lrA x))
      𝒤 (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1A
      hJ2nn hJ2le
  have hHlog : 𝒥
      (fun x => lrCount x * 𝒝 x / (x * lrA x))
      𝒤 (nhds (1 / 2)) := by
    have heq : (fun x => lrCount x * 𝒝 x / (x * lrA x)) =ᶠ[𝒤]
        (fun x => (∑ n ∈ 𝒢 0 ⌊x⌋₊, lrH n * 𝒝 (x/(n:ℝ)))
          / (x * lrA x)
          + (∑ n ∈ 𝒢 0 ⌊x⌋₊, lrH n * 𝒝 (n:ℝ)) / (x * lrA x)) := by
      filter_upwards [𝒧 1] with x hx
      rw [hJ2eq x hx]
      ring
    have hsum := hJ2.add lr_L_tendsto
    rw [show (0:ℝ) + 1/2 = 1/2 by ring] at hsum
    have hsum' : 𝒥
        (fun x => (∑ n ∈ 𝒢 0 ⌊x⌋₊, lrH n * 𝒝 (x/(n:ℝ)))
          / (x * lrA x)
          + (∑ n ∈ 𝒢 0 ⌊x⌋₊, lrH n * 𝒝 (n:ℝ)) / (x * lrA x))
        𝒤 (nhds (1/2)) := hsum
    exact hsum'.congr' heq.symm
  have heq2 : (fun x => (lrCount x * 𝒝 x / (x * lrA x))
        * (lrA x / 𝒣 (𝒝 x)))
      =ᶠ[𝒤]
      (fun x => lrCount x * 𝒣 (𝒝 x) / x) := by
    filter_upwards [𝓃 1] with x hx
    have hlog : 0 < 𝒝 x := 𝓑 hx
    have hsq : 𝒣 (𝒝 x) ≠ 0 := ne_of_gt (𝒻.mpr hlog)
    have hApos : (0:ℝ) < lrA x :=
      lt_of_lt_of_le (by norm_num) (lrA_ge_one (le_of_lt hx))
    have hxne : x ≠ 0 := ne_of_gt (by linarith)
    have hAne : lrA x ≠ 0 := ne_of_gt hApos
    have hdiv : 𝒝 x / 𝒣 (𝒝 x)
        = 𝒣 (𝒝 x) := by
      rw [div_eq_iff hsq, 𝕞 hlog.le]
    calc (lrCount x * 𝒝 x / (x * lrA x))
            * (lrA x / 𝒣 (𝒝 x))
        = (lrCount x / x) * (𝒝 x / 𝒣 (𝒝 x)) := by
          field_simp
      _ = (lrCount x / x) * 𝒣 (𝒝 x) := by rw [hdiv]
      _ = lrCount x * 𝒣 (𝒝 x) / x := by ring
  have hprod := hHlog.mul hA
  have eα : (1/2 : ℝ) * α = α / 2 := by ring
  rw [eα] at hprod
  have hprod' : 𝒥
      (fun x => (lrCount x * 𝒝 x / (x * lrA x))
        * (lrA x / 𝒣 (𝒝 x)))
      𝒤 (nhds (α/2)) := hprod
  exact hprod'.congr' heq2

/-- `lrCount` vanishes below `1`. -/
private lemma lrCount_eq_zero_of_lt_one {y : ℝ} (hy : y < 1) : lrCount y = 0 := by
  have hfl : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr hy
  simp [lrCount, hfl]

/-- The square-root log ratio `√(log x) / √(log (x / c))` tends to `1`. -/
private lemma lr_sqrt_ratio_tendsto (c : ℝ) (hc : 1 ≤ c) :
    𝒥
      (fun x : ℝ => 𝒣 (𝒝 x) / 𝒣 (𝒝 (x / c)))
      𝒤 (nhds 1) := by
  have hc0 : (0 : ℝ) < c := lt_of_lt_of_le zero_lt_one hc
  have hx : 𝒥 (fun x : ℝ => x / c) 𝒤 𝒤 := 𝔘 hc0 tendsto_id
  have h0 : 𝒥 (fun x : ℝ => 𝒝 c / 𝒝 x)
      𝒤 (nhds 0) := by
    have hloginv : 𝒥 (fun x : ℝ => (𝒝 x)⁻¹)
        𝒤 (nhds 0) :=
      tendsto_inv_atTop_zero.comp 𝓚
    have h := 𝔤 (𝒝 c) hloginv
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards with x
    rw [div_eq_mul_inv]
  have hratio : 𝒥 (fun x : ℝ => 𝒝 (x / c) / 𝒝 x)
      𝒤 (nhds 1) := by
    have heq : (fun x : ℝ => 𝒝 (x / c) / 𝒝 x) =ᶠ[𝒤]
        (fun x : ℝ => 1 - 𝒝 c / 𝒝 x) := by
      filter_upwards [𝓃 1] with x hx1
      have hxpos : (0 : ℝ) < x := lt_trans zero_lt_one hx1
      have hlogx : 𝒝 x ≠ 0 := ne_of_gt (𝓑 hx1)
      rw [𝓍 (ne_of_gt hxpos) (ne_of_gt hc0),
        sub_div, div_self hlogx]
    have h1 : 𝒥 (fun x : ℝ => 1 - 𝒝 c / 𝒝 x)
        𝒤 (nhds (1 - 0)) :=
      tendsto_const_nhds.sub h0
    rw [sub_zero] at h1
    exact h1.congr' heq.symm
  have hsqrt : 𝒥
      (fun x : ℝ => 𝒣 (𝒝 (x / c) / 𝒝 x))
      𝒤 (nhds 1) := by
    have h := (𝔚.tendsto 1).comp hratio
    rw [𝕃] at h
    exact h
  have hinv : 𝒥
      (fun x : ℝ => (𝒣 (𝒝 (x / c) / 𝒝 x))⁻¹)
      𝒤 (nhds 1) := by
    have h := 𝒥.inv₀ hsqrt one_ne_zero
    rwa [inv_one] at h
  refine hinv.congr' ?_
  filter_upwards [𝓃 (max 1 c)] with x hxc
  have hx1 : (1 : ℝ) < x := lt_of_le_of_lt (le_max_left _ _) hxc
  have hxc' : c < x := lt_of_le_of_lt (le_max_right _ _) hxc
  have hlogx : (0 : ℝ) < 𝒝 x := 𝓑 hx1
  have hy1 : (1 : ℝ) < x / c := by
    rw [lt_div_iff₀ hc0]
    linarith
  have hlogy : (0 : ℝ) < 𝒝 (x / c) := 𝓑 hy1
  rw [𝔟 hlogy.le, inv_div]

/-- Pointwise limit of the `k`-th summand in the `B`-sum. -/
private lemma lr_f_tendsto (k : ℕ) (hk : 1 ≤ k) (α : ℝ)
    (hH : 𝒥
      (fun x => lrCount x * 𝒣 (𝒝 x) / x)
      𝒤 (nhds (α / 2))) :
    𝒥
      (fun x => lrG k * lrCount (x / (k : ℝ) ^ 2) * 𝒣 (𝒝 x) / x)
      𝒤 (nhds (lrG k * (α / 2) / (k : ℝ) ^ 2)) := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  set c : ℝ := (k : ℝ) ^ 2 with hc
  have hcc : (0 : ℝ) < c := pow_pos hkpos 2
  have hc1 : (1 : ℝ) ≤ c := by
    rw [hc]
    calc (1 : ℝ) = 1 ^ 2 := by norm_num
      _ ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hkR 2
  have h1 : 𝒥
      (fun x : ℝ => lrCount (x / c) * 𝒣 (𝒝 (x / c)) / (x / c))
      𝒤 (nhds (α / 2)) :=
    hH.comp (𝔘 hcc tendsto_id)
  have h2 := lr_sqrt_ratio_tendsto c hc1
  have hmul : 𝒥
      (fun x : ℝ => (lrCount (x / c) * 𝒣 (𝒝 (x / c)) / (x / c)) *
        (𝒣 (𝒝 x) / 𝒣 (𝒝 (x / c))))
      𝒤 (nhds ((α / 2) * 1)) :=
    h1.mul h2
  rw [mul_one] at hmul
  have hscale : 𝒥
      (fun x : ℝ => (lrG k / c) *
        ((lrCount (x / c) * 𝒣 (𝒝 (x / c)) / (x / c)) *
        (𝒣 (𝒝 x) / 𝒣 (𝒝 (x / c)))))
      𝒤 (nhds ((lrG k / c) * (α / 2))) := 𝔤 _ hmul
  have e : (lrG k / c) * (α / 2) = lrG k * (α / 2) / c := by ring
  rw [e] at hscale
  refine hscale.congr' ?_
  filter_upwards [𝓃 (max 1 c)] with x hxc
  have hx1 : (1 : ℝ) < x := lt_of_le_of_lt (le_max_left _ _) hxc
  have hxc' : c < x := lt_of_le_of_lt (le_max_right _ _) hxc
  have hxpos : (0 : ℝ) < x := by linarith
  have hypos : (0 : ℝ) < x / c := div_pos hxpos hcc
  have hy1 : (1 : ℝ) < x / c := by
    rw [lt_div_iff₀ hcc]
    linarith
  have hlogy : (0 : ℝ) < 𝒝 (x / c) := 𝓑 hy1
  have hs2 : 𝒣 (𝒝 (x / c)) ≠ 0 :=
    ne_of_gt (𝒻.mpr hlogy)
  have hyc : (x / c) ≠ 0 := ne_of_gt hypos
  have hxc0 : x ≠ 0 := ne_of_gt hxpos
  have hc0n : c ≠ 0 := ne_of_gt hcc
  field_simp

/-- Uniform bound for `lrCount y · √(log y) / y` over `y ≥ 2`. -/
private lemma lr_count_uniform_bound (α : ℝ) (hα : 0 < α)
    (hH : 𝒥
      (fun x => lrCount x * 𝒣 (𝒝 x) / x)
      𝒤 (nhds (α / 2))) :
    ∃ D : ℝ, 0 < D ∧
      ∀ y : ℝ, 2 ≤ y → lrCount y * 𝒣 (𝒝 y) / y ≤ D := by
  have h1 : ∀ᶠ y : ℝ in 𝒤,
      lrCount y * 𝒣 (𝒝 y) / y < α / 2 + 1 :=
    hH.eventually (Iio_mem_nhds (by linarith))
  rw [𝓳] at h1
  obtain ⟨Y₁, hY₁⟩ := h1
  set Y₀ : ℝ := max Y₁ 2 with hY₀
  have hY₀ge : (2 : ℝ) ≤ Y₀ := le_max_right _ _
  refine ⟨max (α / 2 + 1) (𝒣 (𝒝 Y₀)),
    lt_max_of_lt_left (show (0 : ℝ) < α / 2 + 1 by linarith),
    fun y hy => ?_⟩
  rcases le_total y Y₀ with hle | hle
  · have hypos : (0 : ℝ) < y := by linarith
    have hYpos : (0 : ℝ) < Y₀ := by linarith
    have hlog_le : 𝒝 y ≤ 𝒝 Y₀ := 𝓧 hypos hle
    have hsq_le : 𝒣 (𝒝 y) ≤ 𝒣 (𝒝 Y₀) := 𝓖 hlog_le
    have h1 : lrCount y * 𝒣 (𝒝 y)
        ≤ 𝒣 (𝒝 Y₀) * y := by
      calc lrCount y * 𝒣 (𝒝 y)
          ≤ y * 𝒣 (𝒝 y) :=
            mul_le_mul_of_nonneg_right (lrCount_le hypos.le)
              (𝓂 _)
        _ ≤ 𝒣 (𝒝 Y₀) * y := by
            calc y * 𝒣 (𝒝 y)
                ≤ y * 𝒣 (𝒝 Y₀) :=
                  mul_le_mul_of_nonneg_left hsq_le hypos.le
              _ = 𝒣 (𝒝 Y₀) * y := mul_comm _ _
    have h2 : lrCount y * 𝒣 (𝒝 y) / y
        ≤ 𝒣 (𝒝 Y₀) := by
      rw [div_le_iff₀ hypos]
      linarith [h1]
    exact le_trans h2 (le_max_right _ _)
  · have hY₁le : Y₁ ≤ y := le_trans (le_max_left _ _) hle
    have hlt := hY₁ y hY₁le
    have hle2 : lrCount y * 𝒣 (𝒝 y) / y ≤ α / 2 + 1 := le_of_lt hlt
    exact le_trans hle2 (le_max_left _ _)

/-- Dominating bound for the `k`-th summand in the `B`-sum. -/
private noncomputable def lrBnd (D : ℝ) (k : ℕ) : ℝ :=
  (𝒣 2 * D + 2 * 𝒣 (𝒝 k)) / (k : ℝ) ^ 2

/-- The dominating bound is summable. -/
private lemma lr_bnd_summable (D : ℝ) : Summable (lrBnd D) := by
  have h1 : Summable (fun k : ℕ => (𝒣 2 * D) / (k : ℝ) ^ 2) := by
    have hs : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
      (𝔁 (p := 2)).mpr (by norm_num)
    have he : (fun k : ℕ => (𝒣 2 * D) / (k : ℝ) ^ 2)
        = (fun k : ℕ => (𝒣 2 * D) * ((1 : ℝ) / (k : ℝ) ^ 2)) := by
      funext k
      ring
    rw [he]
    exact hs.mul_left _
  have h2 : Summable
      (fun k : ℕ => (2 * 𝒣 (𝒝 k)) / (k : ℝ) ^ 2) := by
    have hs : Summable
        (fun k : ℕ => (2 : ℝ) * (((k : ℝ) ^ ((3 / 2 : ℝ)))⁻¹)) :=
      ((ĕ (p := (3 / 2 : ℝ))).mpr
        (by norm_num)).mul_left 2
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hs
    · apply div_nonneg _ (sq_nonneg _)
      apply mul_nonneg (by norm_num) (𝓂 _)
    · by_cases hk0 : k = 0
      · subst hk0
        simp
      · have hkpos : (0 : ℝ) < (k : ℝ) :=
          by exact_mod_cast 𝓐 hk0
        have hK : (0 : ℝ) < (k : ℝ) ^ 2 := pow_pos hkpos 2
        have hR : (0 : ℝ) < (k : ℝ) ^ ((3 / 2 : ℝ)) := 𝕕 hkpos _
        have hsqrt_le : 𝒣 (𝒝 k) ≤ 𝒣 (k : ℝ) := 𝓖 (𝕣 hkpos.le)
        have hkey : 𝒣 (𝒝 k) * (k : ℝ) ^ ((3 / 2 : ℝ))
            ≤ (k : ℝ) ^ 2 := by
          have hle := mul_le_mul_of_nonneg_right hsqrt_le hR.le
          have eR : 𝒣 (k : ℝ) * (k : ℝ) ^ ((3 / 2 : ℝ))
              = (k : ℝ) ^ 2 := by
            rw [𝓻, ← 𝕅 hkpos]
            norm_num [𝕯]
          rwa [eR] at hle
        have eR2 : (2 : ℝ) * (((k : ℝ) ^ ((3 / 2 : ℝ)))⁻¹)
            = 2 / (k : ℝ) ^ ((3 / 2 : ℝ)) :=
          (div_eq_mul_inv _ _).symm
        rw [eR2, div_le_div_iff₀ hK hR]
        have h2x := mul_le_mul_of_nonneg_left hkey (show (0 : ℝ) ≤ 2 by norm_num)
        linarith [h2x]
  have hsum : Summable (fun k : ℕ => (𝒣 2 * D) / (k : ℝ) ^ 2 +
      (2 * 𝒣 (𝒝 k)) / (k : ℝ) ^ 2) := h1.add h2
  have heq : (fun k : ℕ => (𝒣 2 * D) / (k : ℝ) ^ 2 +
      (2 * 𝒣 (𝒝 k)) / (k : ℝ) ^ 2) = lrBnd D := by
    funext k
    unfold lrBnd
    rw [add_div]
  rw [← heq]
  exact hsum

/-- Domination of the `B`-summands by the summable bound. -/
private lemma lr_B_dominated (D : ℝ)
    (hDb : ∀ y : ℝ, 2 ≤ y → lrCount y * 𝒣 (𝒝 y) / y ≤ D) :
    ∀ᶠ x : ℝ in 𝒤, ∀ k : ℕ,
      ‖lrG k * lrCount (x / (k : ℝ) ^ 2) * 𝒣 (𝒝 x) / x‖
        ≤ lrBnd D k := by
  have hDnn : (0 : ℝ) ≤ D := by
    have h2 := hDb 2 le_rfl
    have hnn : (0 : ℝ) ≤ lrCount 2 * 𝒣 (𝒝 2) / 2 := by
      apply div_nonneg _ (by norm_num)
      exact mul_nonneg (lrCount_nonneg _) (𝓂 _)
    linarith
  filter_upwards [𝒧 16] with x hx
  intro k
  rcases eq_or_ne k 0 with rfl | hk0
  · have hb0 : lrBnd D 0 = 0 := by
      unfold lrBnd
      norm_num
    rw [lrG_zero, hb0]
    simp
  · have hk1 : 1 ≤ k := 𝓦.mpr hk0
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
    have hc0 : (0 : ℝ) < (k : ℝ) ^ 2 := pow_pos hkpos 2
    have hxpos : (0 : ℝ) < x := by linarith
    have hnn : (0 : ℝ)
        ≤ lrG k * lrCount (x / (k : ℝ) ^ 2) * 𝒣 (𝒝 x) / x := by
      apply div_nonneg _ hxpos.le
      apply mul_nonneg _ (𝓂 _)
      exact mul_nonneg (lrG_nonneg k) (lrCount_nonneg _)
    rw [𝒯, abs_of_nonneg hnn]
    have hlogk_nn : (0 : ℝ) ≤ 𝒝 k := 𝒸 hkR
    have hb_extra : (0 : ℝ) ≤ 2 * 𝒣 (𝒝 k) :=
      mul_nonneg (by norm_num) (𝓂 _)
    have hb_main : (0 : ℝ) ≤ 𝒣 2 * D :=
      mul_nonneg (𝓂 _) hDnn
    by_cases hcase : (k : ℝ) ^ 2 ≤ 𝒣 x
    · have hsqrt4 : (4 : ℝ) ≤ 𝒣 x := by
        have h16 : 𝒣 16 ≤ 𝒣 x := 𝓖 (by linarith)
        have e16 : 𝒣 (16 : ℝ) = 4 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, 𝕱 (by norm_num)]
        rwa [e16] at h16
      have hsqrtx_nn : (0 : ℝ) ≤ 𝒣 x := 𝓂 _
      have hy_ge : 𝒣 x ≤ x / (k : ℝ) ^ 2 := by
        rw [le_div_iff₀ hc0]
        calc 𝒣 x * (k : ℝ) ^ 2
            ≤ 𝒣 x * 𝒣 x :=
              mul_le_mul_of_nonneg_left hcase hsqrtx_nn
          _ = x := 𝕞 (by linarith)
      have hy2 : (2 : ℝ) ≤ x / (k : ℝ) ^ 2 := by linarith
      have hypos : (0 : ℝ) < x / (k : ℝ) ^ 2 := by linarith
      have hD := hDb _ hy2
      have hlogx_pos : (0 : ℝ) < 𝒝 x := 𝓑 (by linarith)
      have hlogc : 𝒝 ((k : ℝ) ^ 2) ≤ (1 / 2) * 𝒝 x := by
        have h1 : 𝒝 ((k : ℝ) ^ 2) ≤ 𝒝 (𝒣 x) := 𝓧 (pow_pos hkpos 2) hcase
        have h2 : 𝒝 (𝒣 x) = (1 / 2) * 𝒝 x := by
          rw [𝕰 (by linarith)]
          ring
        linarith
      have hlogy : 𝒝 (x / (k : ℝ) ^ 2)
          = 𝒝 x - 𝒝 ((k : ℝ) ^ 2) := 𝓍 (ne_of_gt hxpos) (ne_of_gt hc0)
      have hlogy_ge : (1 / 2) * 𝒝 x ≤ 𝒝 (x / (k : ℝ) ^ 2) := by
        linarith
      have hlogy_pos : (0 : ℝ) < 𝒝 (x / (k : ℝ) ^ 2) := by linarith
      have hratio : 𝒣 (𝒝 x)
          / 𝒣 (𝒝 (x / (k                : ℝ) ^ 2)) ≤ 𝒣 2 := by
        have h1 : 𝒝 x / 𝒝 (x / (k : ℝ) ^ 2) ≤ 2 := by
          rw [div_le_iff₀ hlogy_pos]
          linarith
        calc 𝒣 (𝒝 x) / 𝒣 (𝒝 (x / (k : ℝ) ^ 2))
            = 𝒣 (𝒝 x / 𝒝 (x / (k : ℝ) ^ 2)) := by
              rw [𝔟 hlogx_pos.le]
          _ ≤ 𝒣 2 := 𝓖 h1
      have hHle : lrCount (x / (k : ℝ) ^ 2)
          ≤ D * (x / (k : ℝ) ^ 2)
            / 𝒣 (𝒝 (x / (k : ℝ) ^ 2)) := by
        have hspos : (0 : ℝ) < 𝒣 (𝒝 (x / (k : ℝ) ^ 2)) :=
          𝒻.mpr hlogy_pos
        have hD' : lrCount (x / (k : ℝ) ^ 2)
              * 𝒣 (𝒝 (x / (k : ℝ) ^ 2))
            ≤ D * (x / (k : ℝ) ^ 2) :=
          (div_le_iff₀ hypos).mp hD
        rw [le_div_iff₀ hspos]
        exact hD'
      have g1 : lrG k * lrCount (x / (k : ℝ) ^ 2)
          ≤ D * (x / (k : ℝ) ^ 2)
            / 𝒣 (𝒝 (x / (k : ℝ) ^ 2)) := by
        calc lrG k * lrCount (x / (k : ℝ) ^ 2)
            ≤ 1 * lrCount (x / (k : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right (lrG_le_one k) (lrCount_nonneg _)
          _ = lrCount (x / (k : ℝ) ^ 2) := one_mul _
          _ ≤ _ := hHle
      have hspos : (0 : ℝ) < 𝒣 (𝒝 (x / (k : ℝ) ^ 2)) :=
        𝒻.mpr hlogy_pos
      have hxc0 : x ≠ 0 := ne_of_gt hxpos
      have hc0n : (k : ℝ) ^ 2 ≠ 0 := ne_of_gt hc0
      have hs2n : 𝒣 (𝒝 (x / (k : ℝ) ^ 2)) ≠ 0 := ne_of_gt hspos
      calc lrG k * lrCount (x / (k : ℝ) ^ 2) * 𝒣 (𝒝 x) / x
          ≤ (D * (x / (k : ℝ) ^ 2)
              / 𝒣 (𝒝 (x / (k : ℝ) ^ 2)))
              * 𝒣 (𝒝 x) / x := by
              apply div_le_div_of_nonneg_right _ hxpos.le
              exact mul_le_mul_of_nonneg_right g1 (𝓂 _)
        _ = D * (𝒣 (𝒝 x)
            / 𝒣 (𝒝 (x / (k : ℝ) ^ 2))) / (k : ℝ) ^ 2 := by
              field_simp
        _ ≤ D * 𝒣 2 / (k : ℝ) ^ 2 := by
              apply div_le_div_of_nonneg_right _ hc0.le
              exact mul_le_mul_of_nonneg_left hratio hDnn
        _ ≤ lrBnd D k := by
              unfold lrBnd
              apply div_le_div_of_nonneg_right _ hc0.le
              linarith [mul_comm D (𝒣 2)]
    · have hlt : 𝒣 x < (k : ℝ) ^ 2 := lt_of_not_ge hcase
      have hlogx_pos : (0 : ℝ) < 𝒝 x := 𝓑 (by linarith)
      have hlog_lt : 𝒝 x < 4 * 𝒝 k := by
        have h1 : 𝒝 (𝒣 x) < 𝒝 ((k : ℝ) ^ 2) := Ġ (𝒻.mpr (by linarith)) hlt
        have h2 : 𝒝 (𝒣 x) = 𝒝 x / 2 := 𝕰 (by linarith)
        have h3 : 𝒝 ((k : ℝ) ^ 2) = 2 * 𝒝 (k : ℝ) := by
          rw [𝕳]
          norm_num
        linarith
      have hy_nn : (0 : ℝ) ≤ x / (k : ℝ) ^ 2 := div_nonneg hxpos.le hc0.le
      have hHle : lrCount (x / (k : ℝ) ^ 2) ≤ x / (k : ℝ) ^ 2 :=
        lrCount_le hy_nn
      have hsq_le : 𝒣 (𝒝 x)
          ≤ 2 * 𝒣 (𝒝 k) := by
        have h1 : 𝒝 x ≤ 4 * 𝒝 k := le_of_lt hlog_lt
        calc 𝒣 (𝒝 x)
            ≤ 𝒣 (4 * 𝒝 k) := 𝓖 h1
          _ = 2 * 𝒣 (𝒝 k) := by
              have e4 : 𝒣 (4 : ℝ) = 2 := by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, 𝕱 (by norm_num)]
              rw [Ė (by norm_num), e4]
      have hxc0 : x ≠ 0 := ne_of_gt hxpos
      have hc0n : (k : ℝ) ^ 2 ≠ 0 := ne_of_gt hc0
      calc lrG k * lrCount (x / (k : ℝ) ^ 2) * 𝒣 (𝒝 x) / x
          ≤ 1 * (x / (k : ℝ) ^ 2) * (2 * 𝒣 (𝒝 k)) / x := by
            apply div_le_div_of_nonneg_right _ hxpos.le
            have g1 : lrG k * lrCount (x / (k : ℝ) ^ 2)
                ≤ 1 * (x / (k : ℝ) ^ 2) := by
              calc lrG k * lrCount (x / (k : ℝ) ^ 2)
                  ≤ 1 * lrCount (x / (k : ℝ) ^ 2) :=
                    mul_le_mul_of_nonneg_right (lrG_le_one k) (lrCount_nonneg _)
                _ ≤ 1 * (x / (k : ℝ) ^ 2) :=
                    mul_le_mul_of_nonneg_left hHle (by norm_num)
            exact mul_le_mul g1 hsq_le (𝓂 _)
              (by simpa using hy_nn)
        _ = (2 * 𝒣 (𝒝 k)) / (k : ℝ) ^ 2 := by
              field_simp
        _ ≤ lrBnd D k := by
              unfold lrBnd
              apply div_le_div_of_nonneg_right _ hc0.le
              linarith [hb_main]

/-- `B(x) · √(log x) / x` as a topological sum over `k`. -/
private lemma lr_B_tsum (x : ℝ) :
    lrB x * 𝒣 (𝒝 x) / x
      = ∑' k : ℕ, lrG k * lrCount (x / (k : ℝ) ^ 2)
        * 𝒣 (𝒝 x) / x := by
  have hvan : ∀ k : ℕ, k ∉ 𝒢 0 ⌊x⌋₊ →
      lrG k * lrCount (x / (k : ℝ) ^ 2) * 𝒣 (𝒝 x) / x = 0 := by
    intro k hk
    rw [𝒩, not_and] at hk
    by_cases hk0 : k = 0
    · subst hk0
      simp [lrG_zero]
    · have hk1 : 1 ≤ k := 𝓦.mpr hk0
      have hk1pos : 0 < k := hk1
      have hkN : ⌊x⌋₊ < k := lt_of_not_ge (hk hk1pos)
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1pos
      have hc0 : (0 : ℝ) < (k : ℝ) ^ 2 := pow_pos hkpos 2
      have hkk : (⌊x⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by
        have h : ⌊x⌋₊ + 1 ≤ k := by omega
        calc (⌊x⌋₊ : ℝ) + 1 = ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by
              rw [𝕐, 𝕏]
          _ ≤ (k : ℝ) := by exact_mod_cast h
      have hkx : x < (k : ℝ) := lt_of_lt_of_le (𝔂 x) hkk
      have hkk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
        have h1k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        nlinarith [mul_nonneg hkpos.le (sub_nonneg.mpr h1k)]
      have hlt : x / (k : ℝ) ^ 2 < 1 := by
        rw [div_lt_one hc0]
        exact lt_of_lt_of_le hkx hkk2
      have h0 : lrCount (x / (k : ℝ) ^ 2) = 0 := lrCount_eq_zero_of_lt_one hlt
      simp [h0]
  have e : (∑' k : ℕ, lrG k * lrCount (x / (k : ℝ) ^ 2)
      * 𝒣 (𝒝 x) / x)
      = ∑ k ∈ 𝒢 0 ⌊x⌋₊, lrG k * lrCount (x / (k : ℝ) ^ 2)
        * 𝒣 (𝒝 x) / x :=
    tsum_eq_sum hvan
  rw [e]
  unfold lrB
  rw [𝓫, 𝕦]

/-- Summability of `lrG k / k ^ 2`. -/
private lemma lr_G_div_sq_summable :
    Summable (fun k : ℕ => lrG k / (k : ℝ) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    ((𝔁 (p := 2)).mpr (by norm_num))
  · apply div_nonneg (lrG_nonneg k)
    positivity
  · apply div_le_div_of_nonneg_right (lrG_le_one k) (by positivity)

/-- The `G`-series has positive sum. -/
private lemma lr_G_div_sq_tsum_pos :
    0 < ∑' k : ℕ, lrG k / (k : ℝ) ^ 2 := by
  refine Summable.tsum_pos lr_G_div_sq_summable (fun k => ?_) 1 ?_
  · apply div_nonneg (lrG_nonneg k)
    positivity
  · rw [lrG_one]
    norm_num

/-- Dominated convergence for the `k`-sum: `B(x) · √(log x) / x → c₀ > 0`. -/
private lemma lr_B_tendsto (α : ℝ) (hα : 0 < α)
    (hH : 𝒥 (fun x => lrCount x * 𝒣 (𝒝 x) / x)
      𝒤 (nhds (α / 2))) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      𝒥 (fun x => lrB x * 𝒣 (𝒝 x) / x)
        𝒤 (nhds c₀) := by
  obtain ⟨D, hDpos, hDb⟩ := lr_count_uniform_bound α hα hH
  have hBsum := lr_bnd_summable D
  have hpt : ∀ k : ℕ, 𝒥
      (fun x => lrG k * lrCount (x / (k : ℝ) ^ 2) * 𝒣 (𝒝 x) / x)
      𝒤 (nhds (lrG k * (α / 2) / (k : ℝ) ^ 2)) := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [lrG_zero, zero_mul, zero_div]
      exact tendsto_const_nhds
    · exact lr_f_tendsto k (𝓦.mpr hk0) α hH
  have hdom : ∀ᶠ x : ℝ in 𝒤, ∀ k : ℕ,
      ‖lrG k * lrCount (x / (k : ℝ) ^ 2) * 𝒣 (𝒝 x) / x‖
        ≤ lrBnd D k :=
    lr_B_dominated D hDb
  have hlim := tendsto_tsum_of_dominated_convergence hBsum hpt hdom
  have heq : (fun x : ℝ => ∑' k : ℕ, lrG k * lrCount (x / (k : ℝ) ^ 2)
        * 𝒣 (𝒝 x) / x)
      =ᶠ[𝒤] (fun x => lrB x * 𝒣 (𝒝 x) / x) := by
    filter_upwards [𝒧 0] with x _
    exact (lr_B_tsum x).symm
  have hlimB : 𝒥 (fun x => lrB x * 𝒣 (𝒝 x) / x)
      𝒤 (nhds (∑' k : ℕ, lrG k * (α / 2) / (k : ℝ) ^ 2)) :=
    hlim.congr' heq
  have hS := lr_G_div_sq_tsum_pos
  have htsum_eq : (∑' k : ℕ, lrG k * (α / 2) / (k : ℝ) ^ 2)
      = (α / 2) * (∑' k : ℕ, lrG k / (k : ℝ) ^ 2) := by
    have e : ∀ k : ℕ, lrG k * (α / 2) / (k : ℝ) ^ 2
        = (α / 2) * (lrG k / (k : ℝ) ^ 2) := fun k => by ring
    simp_rw [e]
    exact tsum_mul_left
  refine ⟨(α / 2) * (∑' k : ℕ, lrG k / (k : ℝ) ^ 2),
    mul_pos (by linarith) hS, ?_⟩
  rw [← htsum_eq]
  exact hlimB

/-- `√(log x) / x` tends to `0`. -/
private lemma lr_sqrt_log_div_tendsto :
    𝒥 (fun x : ℝ => 𝒣 (𝒝 x) / x)
      𝒤 (nhds 0) := by
  have hbound : ∀ᶠ x : ℝ in 𝒤,
      ‖𝒣 (𝒝 x) / x‖ ≤ x ^ ((-1 / 2 : ℝ)) := by
    filter_upwards [𝒧 1] with x hx
    have hxpos : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx
    have hle : 𝒣 (𝒝 x) ≤ 𝒣 x := 𝓖 (𝕣 hxpos.le)
    have e : 𝒣 x / x = x ^ ((-1 / 2 : ℝ)) := by
      have esub : ((1 / 2 : ℝ) - 1) = -1 / 2 := by norm_num
      rw [𝓻, ← esub, 𝕄 hxpos, 𝔋]
    rw [𝒯,
      abs_of_nonneg (div_nonneg (𝓂 _) hxpos.le)]
    calc 𝒣 (𝒝 x) / x ≤ 𝒣 x / x :=
          div_le_div_of_nonneg_right hle hxpos.le
      _ = x ^ ((-1 / 2 : ℝ)) := e
  have hg : 𝒥 (fun x : ℝ => x ^ ((-1 / 2 : ℝ)))
      𝒤 (nhds 0) := by
    have h := tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
    have e : ((-1 / 2 : ℝ)) = -((1 / 2 : ℝ)) := by norm_num
    rw [e]
    simpa using h
  exact squeeze_zero_norm' hbound hg

section
/-- Landau–Ramanujan theorem: the count of distinct naturals `m ≤ x` of the form
    `m = a ^ 2 + b ^ 2` is asymptotically equivalent to
    `c₀ * x / Real.sqrt (Real.log x)` for some constant `c₀ > 0`.

    Scope note: this statement asserts only the existence of an unspecified
    positive constant `c₀`; it does not identify `c₀` with the
    Landau–Ramanujan constant (the Euler product over the primes
    `p ≡ 3 (mod 4)` in the cited result). That identification is an
    intentional omission relative to the source.

    Controlling source: Labib Haddad and Charles Helou,
    "Representation of Integers by Near Quadratic Sequences,"
    Journal of Integer Sequences 15 (2012),
    `https://cs.uwaterloo.ca/journals/JIS/VOL15/Helou/helou3.tex`,
    lines 483–486. Complete-source SHA-256
    `5441e9d5677d97ca6a836146d5725a10a21bb1e60efa374e366cd803626cd1b1`;
    exact cited span (CRLF-preserving) SHA-256
    `ce727da79eee9763f20dcbafc1b04c02d719c74c58648eddb71f0e34524e91bf`.
    Proof-method source (distinct from the statement source above): the proof
    adapts Wirsing's mean-value method as presented in Gérald Tenenbaum,
    *Introduction to Analytic and Probabilistic Number Theory*, Chapter III.4.
    Concept ID: jis_dep_8a097e6d8b6de10033dfb175;
    grounded candidate: jis_grounded_b8d7333e5ca6cb47b348367c;
    corrected mentions/papers/proof-uses: 2/1/1.

Proves `Wanted` entry `landau_ramanujan_asymptotic`. -/
theorem landau_ramanujan_asymptotic :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      Asymptotics.IsEquivalent (𝒤 : Filter ℝ)
        (fun x : ℝ =>
          ((𝔑 {m : ℕ | (m : ℝ) ≤ x ∧ ∃ a b : ℕ, m = a ^ 2 + b ^ 2} : ℕ) : ℝ))
        (fun x : ℝ => c₀ * x / 𝒣 (𝒝 x)) := by
  obtain ⟨α, hαpos, hA⟩ := lr_A_tendsto
  have hH := lr_count_tendsto α hA
  obtain ⟨c₀, hc₀pos, hB⟩ := lr_B_tendsto α hαpos hH
  have hcount : ∀ᶠ x : ℝ in 𝒤,
      ((𝔑 {m : ℕ | (m : ℝ) ≤ x ∧ ∃ a b : ℕ, m = a ^ 2 + b ^ 2} : ℕ) : ℝ)
        = lrB x + 1 := by
    filter_upwards [𝒧 0] with x hx
    have h1 := lr_ncard_eq hx
    have h2 := lr_twoSq_count_eq hx
    rw [h1, 𝕐, 𝕏, h2]
  have hratio : 𝒥
      (fun x : ℝ => ((𝔑 {m : ℕ | (m : ℝ) ≤ x ∧
        ∃ a b : ℕ, m = a ^ 2 + b ^ 2} : ℕ) : ℝ)
        / (c₀ * x / 𝒣 (𝒝 x)))
      𝒤 (nhds 1) := by
    have heq : (fun x : ℝ => ((𝔑 {m : ℕ | (m : ℝ) ≤ x ∧
          ∃ a b : ℕ, m = a ^ 2 + b ^ 2} : ℕ) : ℝ)
          / (c₀ * x / 𝒣 (𝒝 x)))
        =ᶠ[𝒤]
        (fun x : ℝ => (lrB x * 𝒣 (𝒝 x) / x
          + 𝒣 (𝒝 x) / x) / c₀) := by
      filter_upwards [𝓃 1, hcount] with x hx1 hcx
      have hlog : (0 : ℝ) < 𝒝 x := 𝓑 hx1
      have hsq : 𝒣 (𝒝 x) ≠ 0 :=
        ne_of_gt (𝒻.mpr hlog)
      have hxx : x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx1)
      have hc : c₀ ≠ 0 := ne_of_gt hc₀pos
      rw [hcx]
      field_simp
    have hB' : 𝒥
        (fun x : ℝ => lrB x * 𝒣 (𝒝 x) / x
          + 𝒣 (𝒝 x) / x)
        𝒤 (nhds (c₀ + 0)) :=
      hB.add lr_sqrt_log_div_tendsto
    rw [add_zero] at hB'
    have hdiv : 𝒥
        (fun x : ℝ => (lrB x * 𝒣 (𝒝 x) / x
          + 𝒣 (𝒝 x) / x) / c₀)
        𝒤 (nhds (c₀ / c₀)) :=
      hB'.div_const c₀
    have hc0 : c₀ ≠ 0 := ne_of_gt hc₀pos
    rw [div_self hc0] at hdiv
    exact hdiv.congr' heq.symm
  refine ⟨c₀, hc₀pos, ?_⟩
  exact Asymptotics.isEquivalent_of_tendsto_one hratio

end

end MetaMathlibExt
end

namespace PixelDisk
open MeasureTheory Set OMA.S_oeis_a051233

private abbrev Q : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1

private lemma qneg (p : ℝ × ℝ) (h : p ∈ Q) : -p ∈ Q := by
  rcases h with ⟨⟨hx, hX⟩, hy, hY⟩
  exact ⟨⟨by dsimp; linarith, by dsimp; linarith⟩, ⟨by dsimp; linarith, by dsimp; linarith⟩⟩

private lemma volumeQ : volume Q = 4 := by
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Ē]
  norm_num

private lemma closedC (r a b : ℝ) : IsClosed (covered r a b) :=
  (isClosed_Icc.prod isClosed_Icc).inter (isClosed_le (by fun_prop) continuous_const)

private lemma flipVolume (r a b : ℝ) :
    volume (Neg.neg ⁻¹' covered r a b) = volume (covered r a b) :=
  (Measure.measurePreserving_neg volume).measure_preimage (closedC r a b).measurableSet.nullMeasurableSet

theorem inside (r a b : ℝ) (h : a ^ 2 + b ^ 2 + 2 ≤ r ^ 2) :
    2 ≤ volume (covered r a b) := by
  let C := covered r a b
  let D := Neg.neg ⁻¹' C
  have split : Q ⊆ C ∪ D := by
    intro p hp
    rcases hp with ⟨⟨hx, hX⟩, hy, hY⟩
    have hxx : p.1 ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hx)]
    have hyy : p.2 ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hY) (sub_nonneg.mpr hy)]
    by_cases hc : (a + p.1)^2 + (b + p.2)^2 ≤ r^2
    · exact Or.inl ⟨⟨⟨hx, hX⟩, hy, hY⟩, hc⟩
    · apply Or.inr
      refine ⟨qneg p ⟨⟨hx, hX⟩, hy, hY⟩, ?_⟩
      change (a + -p.1)^2 + (b + -p.2)^2 ≤ r^2
      nlinarith
  have m := (measure_mono (μ := volume) split).trans (measure_union_le C D)
  rw [volumeQ, show volume D = volume C from flipVolume r a b] at m
  by_contra! bad
  exact (not_lt_of_ge m) (by simpa only [show (4 : ENNReal) = 2+2 by norm_num] using 𝖈 bad bad)

theorem outside (r a b : ℝ) (h : r ^ 2 < a ^ 2 + b ^ 2) :
    volume (covered r a b) < 2 := by
  let C := covered r a b
  let D := Neg.neg ⁻¹' C
  let U := C ∪ D
  let O := (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) ∩ Uᶜ
  have closedD : IsClosed D := (closedC r a b).preimage continuous_neg
  have openO : IsOpen O := (isOpen_Ioo.prod isOpen_Ioo).inter ((closedC r a b).union closedD).isOpen_compl
  have o0 : (0 : ℝ × ℝ) ∈ O := by
    refine ⟨by norm_num, ?_⟩
    intro hi
    rcases hi with hc | hd
    · have e := hc.2
      change (a + 0)^2 + (b + 0)^2 ≤ r^2 at e
      linarith
    · have e := hd.2
      change (a + -0)^2 + (b + -0)^2 ≤ r^2 at e
      linarith
  have uq : U ⊆ Q := by
    rintro p (hc | hd)
    · exact hc.1
    · simpa only [neg_neg] using qneg (-p) hd.1
  have oq : O ⊆ Q := fun _ h => ⟨Ioo_subset_Icc_self h.1.1, Ioo_subset_Icc_self h.1.2⟩
  have disCD : Disjoint C D := by
    apply disjoint_left.mpr
    intro p hc hd
    have h1 := hc.2
    have h2 := hd.2
    change (a+p.1)^2 + (b+p.2)^2 ≤ r^2 at h1
    change (a + -p.1)^2 + (b + -p.2)^2 ≤ r^2 at h2
    nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  have disUO : Disjoint U O := disjoint_left.mpr (fun _ hu ho => ho.2 hu)
  have m := measure_mono (μ := volume) (union_subset uq oq)
  change volume (U ∪ O) ≤ volume Q at m
  rw [measure_union disUO openO.measurableSet, show volume U = volume C + volume D from
    measure_union disCD closedD.measurableSet, show volume D = volume C from flipVolume r a b,
    volumeQ] at m
  have opos := openO.measure_pos volume ⟨0, o0⟩
  by_contra! bad
  have four : (4 : ENNReal) ≤ volume C + volume C := by
    simpa only [show (4 : ENNReal) = 2+2 by norm_num] using add_le_add bad bad
  have big : (4 : ENNReal) + volume O ≤ 4 := (add_le_add_left four _).trans m
  have hr := 𝖇 (by norm_num                       : (4 : ENNReal) ≠ ⊤) opos
  exact (not_lt_of_ge big) (by simpa only [add_zero] using hr)

end PixelDisk

namespace PixelDisk

open MeasureTheory OMA.S_oeis_a051233

private lemma noBoundary (n i j : ℕ) :
    offset n i ^ 2 + offset n j ^ 2 ≠ (n : ℤ) ^ 2 := by
  intro h
  have h' := congrArg (fun z : ℤ => z % 4) h
  simp only [offset] at h'
  generalize (n : ℤ) = v₀ at h'
  obtain ⟨ni, rfl|rfl⟩ := Int.even_or_odd' v₀
  all_goals
    generalize (i : ℤ) = u at h'
    generalize (j : ℤ) = v at h'
    ring_nf at h'
    omega

private lemma outsideFilter (n i j : ℕ)
    (hm : 2 ≤ volume (covered (n : ℝ) (offset n i) (offset n j))) :
    offset n i ^ 2 + offset n j ^ 2 < (n : ℤ) ^ 2 := by
  by_contra! h
  have hs := (noBoundary n i j).symm.lt_of_le h
  exact (not_lt_of_ge hm) (outside n (offset n i) (offset n j) (by exact_mod_cast hs))

theorem count_le (n : ℕ) : halfCount n ≤ centerCount n := by
  classical
  apply ĉ
  intro ij hij
  obtain ⟨hr, hv⟩ := 𝒶.mp hij
  exact 𝒶.mpr ⟨hr, outsideFilter n ij.1 ij.2 hv⟩

theorem shell (n : ℕ) (h : halfCount n ≠ centerCount n) :
    ∃ i j : ℕ, offset n i ^ 2 + offset n j ^ 2 + 1 = (n : ℤ) ^ 2 := by
  classical
  by_contra! no
  apply h
  unfold halfCount centerCount
  congr 1
  ext ij
  simp only [𝒶]
  refine and_congr_right (fun _ => ⟨outsideFilter n ij.1 ij.2, ?_⟩)
  intro hcenter
  have hgap : offset n ij.1 ^ 2 + offset n ij.2 ^ 2 + 2 ≤ (n : ℤ)^2 := by
    have := no ij.1 ij.2
    omega
  apply inside
  exact_mod_cast hgap

end PixelDisk

namespace PixelDisk
theorem shell_rep {k : ℕ} {a b : ℤ} (h : a^2+b^2+1=((k:ℤ)+1)^2) :
    ∃ u v : ℕ, k=u^2+v^2 := by
  have hp : ∃ x y : ℕ, k*(k+2)=x^2+y^2 := by
    refine ⟨a.natAbs, b.natAbs, ?_⟩
    zify
    simp only [Int.natCast_natAbs, sq_abs]
    nlinarith
  apply 𝔃.mpr
  intro q hq hmod
  obtain ⟨hprime, hdiv, hk⟩ := 𝓋.mp hq
  letI : Fact q.Prime := ⟨hprime⟩
  have hnodiv : ¬q ∣ k+2 := by
    intro hd
    have h2 : q ∣ 2 := by simpa using Nat.dvd_sub hd hdiv
    have := 𝕊 (by decide             : 0 < 2) h2
    omega
  have hv := 𝔃.mp hp q
    (𝓋.mpr ⟨hprime, dvd_mul_of_dvd_left hdiv _, mul_ne_zero hk (by omega)⟩) hmod
  simpa [padicValNat.mul hk (by omega : k+2≠0),padicValNat.eq_zero_of_not_dvd hnodiv] using hv
end PixelDisk

namespace PixelDisk
open Filter Topology Set

theorem density_shell (E : ℕ → Prop) [DecidablePred E]
    (exception : ∀ k, E k → ∃ u v : ℕ, k = u ^ 2 + v ^ 2)
    (landau : ∃ c : ℝ, 0 < c ∧ Asymptotics.IsEquivalent (atTop : Filter ℝ)
      (fun x : ℝ => ((𝔑 {m : ℕ | (m : ℝ) ≤ x ∧ ∃ a b : ℕ, m = a ^ 2 + b ^ 2} : ℕ) : ℝ))
      (fun x : ℝ => c * x / 𝒣 (𝒝 x))) :
    Tendsto (fun n : ℕ => (((𝔏 n).filter E).card : ℝ) / n) atTop (𝓝 0) := by
  obtain ⟨c, hc, equiv⟩ := landau
  let B (x : ℝ) := 𝔑 {m : ℕ | (m : ℝ) ≤ x ∧ ∃ a b : ℕ, m = a ^ 2 + b ^ 2}
  have nonzero : ∀ᶠ x : ℝ in atTop, c * x / 𝒣 (𝒝 x) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact (div_pos (mul_pos hc (by linarith)) (𝒻.mpr (𝓑 hx))).ne'
  have ratio : Tendsto (fun x : ℝ => (B x : ℝ) / (c * x / 𝒣 (𝒝 x))) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one nonzero).mp equiv
  have root := ē.comp 𝓚
  have scale : Tendsto (fun x : ℝ => c / 𝒣 (𝒝 x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop root
  have dens : Tendsto (fun x : ℝ => (B x : ℝ)/x) atTop (𝓝 0) := by
    have prod := ratio.mul scale
    rw [one_mul] at prod
    refine prod.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hs := (𝒻.mpr (𝓑 hx)).ne'
    field_simp
  have bound (n : ℕ) : ((𝔏 n).filter E).card ≤ B n := by
    rw [← 𝕘]
    apply Set.ncard_le_ncard
    · intro m hm
      obtain ⟨hmn, hme⟩ := 𝒶.mp hm
      exact ⟨by exact_mod_cast (𝔨.mp hmn).le, exception m hme⟩
    · apply (Set.finite_Iic n).subset
      exact fun m h => by exact_mod_cast h.1
  have castbound (n : ℕ) : (((𝔏 n).filter E).card : ℝ) ≤ (B n : ℝ) := by exact_mod_cast bound n
  exact squeeze_zero (fun _ => by positivity)
    (fun n => div_le_div_of_nonneg_right (castbound n) (by positivity))
    (dens.comp tendsto_natCast_atTop_atTop)

end PixelDisk

open OMA.S_oeis_a051233 in
theorem OMA.solution : type_of% @OMA.S_oeis_a051233.main := by
  classical
  refine ⟨fun n _ => PixelDisk.count_le n, ?_⟩
  apply PixelDisk.density_shell (fun k => halfCount (k+1) ≠ centerCount (k+1)) _
    MetaMathlibExt.landau_ramanujan_asymptotic
  intro k hk
  obtain ⟨i, j, h⟩ := PixelDisk.shell (k+1) hk
  apply PixelDisk.shell_rep
  simpa only [𝕐, 𝕏] using h
