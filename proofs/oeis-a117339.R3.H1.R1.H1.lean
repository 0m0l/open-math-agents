import OMAReductions.R_oeis_a117339_R3_H1_R1
open Complex renaming norm_natCast → 𝒣,exp → 𝒥,norm_intCast → 𝒵,norm_real → 𝓇,I → 𝓧,norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le → 𝓩,norm_exp_le_exp_norm → 𝓰,exp_nat_mul → 𝓲,ofReal_intCast → 𝔞,ofReal_sum → 𝔰,ofReal_mul → 𝔱,exp_sum → 𝕄,exp_add → 𝕅,ofReal_exp → 𝕶,ofReal_eq_zero → 𝕷,isPrimitiveRoot_exp → 𝕸,hasDerivAt_exp → 𝕹,exp_ne_zero → 𝕺,exp_eq_exp_iff_exists_int → 𝕻,differentiableOn_dslope → 𝕼,circleIntegral_eq_zero_of_differentiable_on_off_countable → 𝕽
open Finset renaming Icc → 𝒜,range → 𝒠,sum_congr → 𝒢,mem_Icc → 𝒤,mul_sum → 𝒨,prod_congr → 𝒩,prod_le_prod → 𝒰,mem_range → 𝒱,mem_filter → 𝒶,prod_mul_distrib → 𝒷,sum_le_sum → 𝒹,mem_of_mem_erase → 𝒿,prod_nonneg → 𝓃,mem_product → 𝓄,sum_mul → 𝓅,prod_const → 𝓈,ne_of_mem_erase → 𝓓,prod_pow_eq_pow_sum → 𝓚,prod_ne_zero_iff → 𝓜,sum_insert → 𝓠,sum_sub_distrib → 𝓡,sum_add_distrib → 𝓢,mul_prod_erase → 𝓨,sum_const → 𝓪,sum_eq_sum_Ico_succ_bot → 𝓫,sum_eq_single → 𝓭,single_le_sum → 𝓮,prod_pos → 𝓱,mem_coe → 𝓵,prod_insert → 𝓶,prod_Icc_succ_top → 𝓷,mem_insert_of_mem → 𝓸,mem_insert_self → 𝓺,sum_comm → 𝓻,filter_subset → 𝔃,disjoint_left → 𝔄,sum_coe_sort → 𝔅,range_eq_Ico → 𝔆,induction_on → 𝔇,sum_nonneg → 𝔊,nonempty_iff_ne_empty → 𝔑,Ico → 𝔔,sum_div → 𝔖,mem_Ico → 𝔗,card_erase_of_mem → 𝔙,mem_powersetCard → 𝔝,sum_range_succ' → 𝔣,sum_range_succ → 𝔨,sum_const_zero → 𝔩,mem_singleton → 𝔪,add_sum_erase → 𝔫,prod_product → 𝔮,card_le_card → 𝔯,sum_product → 𝔲,sum_mul_sum → 𝔳,sum_ite_eq' → 𝔴,sum_eq_zero → 𝔵,sum_disjSum → 𝔶,prod_union → 𝔺,prod_nbij' → 𝔾,prod_image → 𝔿,mem_insert → 𝕀,mem_union → 𝕂,mem_erase → 𝕃,prod_pow → 𝕈,card_pos → 𝕉,abs_prod → 𝕊,mem_map → 𝕍,mem_pi → 𝕑,union_subset → 𝖁,sum_update_of_mem → 𝖂,sum_subset → 𝖃,sum_singleton → 𝖄,sum_range → 𝖅,sum_neg_distrib → 𝖆,sum_map → 𝖇,sum_le_sum_of_subset → 𝖈,sum_le_card_nsmul → 𝖉,sum_ite_mem → 𝖊,sum_image → 𝖋,sum_fiberwise_of_maps_to → 𝖌,sum_equiv → 𝖍,sum_eq_zero_iff → 𝖎,sum_Icc_succ_top → 𝖏,sdiff_singleton_eq_erase → 𝖐,range_subset_range → 𝖑,prod_sum → 𝖒,prod_subset → 𝖓,prod_sdiff → 𝖔,prod_induction → 𝖕,prod_eq_zero → 𝖖,prod_div_distrib → 𝖗,prod_const_one → 𝖘,prod_cons → 𝖙,prod_attach → 𝖚,one_le_prod → 𝖛,not_subset → 𝖜,mem_sdiff → 𝖝,mem_image → 𝖞,mem_disjSum → 𝖟,mem_cons_self → Ā,mem_cons_of_mem → ā,lcm_dvd → Ă,inter_eq_right → ă,image_erase → Ą,exists_max_image → ą,esymm_map_val → Ć,erase_subset → ć,erase_insert_of_ne → Ĉ,erase_insert → ĉ,eq_of_subset_of_card_le → Ċ,dvd_lcm → ċ,cons_induction → Č,card_union_of_disjoint → č,card_singleton → Ď,card_range → ď,card_product → Đ,card_pi → đ,card_map → Ē,card_image_of_injective → ē,card_filter_le → Ĕ,abs_sum_le_sum_abs → ĕ
open Fintype renaming card_coe → 𝔌,card → 𝔛
open Function renaming iterate_succ_apply' → 𝔍,comp_apply → 𝔧,update_self → 𝕳,update_of_ne → 𝕴,update → 𝕵
open Int renaming cast_ne_zero → 𝓁,cast_mul → 𝓆,one_le_abs → 𝓛,cast_natCast → 𝓯,cast_prod → 𝔉,cast_pow → 𝔏,cast_one → 𝔐,norm_eq_abs → 𝕔,castRingHom → 𝕕,cast_sum → 𝕢
open List renaming mem_filter → 𝓿,prod_append → ħ,filter_sublist → Ĩ,filter_eq_nil_iff → ĩ,filter_append_perm → Ī,filter_append → ī,count_pos_iff → Ĭ,count_filter → ĭ,count_eq_zero → Į,append_nil → į
open List.Perm renaming count_eq → 𝔦
open MvPolynomial renaming eval → 𝔂,psum → 𝔜,mul_esymm_eq_sum → 𝕤,eval_X → 𝕥,esymm → 𝕦,aeval_esymm_eq_multiset_esymm → 𝕧,aeval_eq_eval → 𝕨
open Nat renaming cast_nonneg → 𝒡,mul_le_mul_left → 𝒦,cast_ne_zero → 𝒭,add_sub_cancel → 𝒴,factorial_ne_zero → 𝒸,mul_le_mul_right → 𝒺,sub_add_cancel → 𝓀,succ_le_of_lt → 𝓂,lt_succ_iff → 𝓉,pow_le_pow_left → 𝓊,card_Icc → 𝓋,zero_le → 𝓌,mul_pos → 𝓍,pos_of_dvd_of_pos → 𝓏,pow_le_pow_right → 𝓐,le_mul_of_pos_right → 𝓒,primeFactorsList_count_eq → 𝓔,factorial_succ → 𝓖,cast_injective → 𝓗,le_mul_of_pos_left → 𝓘,factorial_pos → 𝓙,prime_of_mem_primeFactorsList → 𝓣,choose_le_two_pow → 𝓬,add_le_add_right → 𝓳,add_one_mul_choose_eq → 𝓹,cast_pow → 𝓽,cast_mul → 𝓾,one_le_iff_ne_zero → 𝔀,div_le_self → 𝔁,ceil_lt_add_one → 𝔈,pos_of_ne_zero → 𝔋,cast_one → 𝔎,lcmUpto → 𝔓,primeFactorsList_unique → 𝔘,prod_primeFactorsList → 𝔡,add_mul_mod_self_left → 𝔢,le_of_dvd → 𝔤,cast_zero → 𝔥,mul_comm → 𝔭,le_ceil → 𝔸,lcmUpto_ne_zero → 𝕁,lt_of_lt_of_le → 𝕆,choose_ne_zero → 𝕇,add_sub_of_le → 𝕌,succ_le_succ → 𝕎,mod_eq_of_lt → 𝕏,le_add_right → 𝕐,zero_lt_one → 𝕒,le_self_pow → 𝕓,cast → 𝕖,one_le_pow → 𝕙,choose_mul → 𝕚,cast_succ → 𝕜,succ_pos → 𝕟,le_of_eq → 𝕠,cast_sub → 𝕡,add_mul → 𝕣,sub_le → 𝕩
open Rat renaming cast_natCast → 𝔒,cast_div → 𝕞
open Real renaming exp → 𝒝,log → 𝒞,exp_add → 𝒧,exp_nat_mul → 𝒪,exp_le_exp → 𝒬,log_mul → 𝒯,exp_pos → 𝒲,log_le_log → 𝒳,log_pow → 𝒻,log_nonneg → 𝒼,log_le_sub_one_of_pos → 𝒽,exp_log → 𝒾,norm_eq_abs → 𝓎,add_one_le_exp → 𝓑,log_div → 𝓥,exp_neg → 𝓦,exp_nonneg → 𝓴,log_exp → 𝓼,one_le_exp → 𝔕,exp_le_one_iff → 𝔹,log_prod → 𝕗,exp_zero → 𝕘,log_pos → 𝕛,pi_pos → 𝕝,two_le_pi → Ě,sum_le_exp_of_nonneg → ě,rpow_one → Ĝ,rpow_le_rpow_of_exponent_le → ĝ,pow_div_factorial_le_exp → Ğ,log_zpow → ğ,log_two_gt_d9 → Ġ,log_inv → ġ,log_five_gt_d9 → Ģ,le_exp_log → ģ,exp_sum → Ĥ,exp_sub → ĥ,exp_one_gt_d9 → Ħ
open Set renaming univ → 𝔚,mem_univ → 𝔬
open ZMod renaming natCast_eq_zero_iff → 𝔟,natCast_zmod_val → Ę,coe_mul_inv_eq_one → ę


/-
OEIS A117339. Eventual periodicity for all positive starting values.
Credit for this work and submission: @fstyou.

The proof uses the explicit Baker estimate for independent logarithms.
The portions in namespace RiemannMasullo.Baker are adapted from
the RiemannMasullo project at commit 89c238a735ad91e7b6bb43ab17ddf795fe539b98,
ForMathlib/NumberTheory/Transcendental/Baker, with local Mathlib 4.33.1
compatibility changes. The upstream authors ported those lemmas from HOL Light
at commit 1a0c0e6b182cd9e271946ba8d78f7942619f4acb, following Alan Baker,
Transcendental Number Theory, Chapter 3. See that project and its PR 7682
for module-by-module attribution. The original notices are retained below.

https://github.com/mccorvie/riemann-masullo/pull/7682
https://github.com/jrh13/hol-light/tree/1a0c0e6b182cd9e271946ba8d78f7942619f4acb/Baker

HOL Light copyright notice, licence and disclaimer

                     (c) University of Cambridge 1998
                  (c) Copyright, John Harrison and others 1998-2012

        Some files in this package are distributed under other licenses;
        please check individual files or subdirectories for such cases.

                            All rights reserved.

Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions are
met:

 o Redistributions of source code must retain the above copyright
   notice, this list of conditions and the following disclaimer.

 o Redistributions in binary form must reproduce the above copyright
   notice, this list of conditions and the following disclaimer in the
   documentation and/or other materials provided with the
   distribution.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
"AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
HOLDER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
(INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.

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
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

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

-- Delta
section

/-! # Feldman Delta-functions, basis polynomials and common multiples

Ported from HOL Light, Baker/delta.ml (jrh13/hol-light, commit 1a0c0e6). -/

namespace RiemannMasullo.Baker

/-! ### Elementary arithmetic -/

-- HOL Light: Baker/delta.ml, NPRODUCT_SHIFT_BINOM.
theorem nproduct_shift_binom (s h : ℕ) :
    ∏ j ∈ 𝒜 1 h, (s + j) = h.factorial * (s + h).choose h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [𝓷 (by omega), ih, 𝓖, ← Nat.add_assoc, mul_assoc,
      mul_comm ((s + h).choose h), 𝓹]
    ring

-- HOL Light: Baker/delta.ml, BINOM_LE_EXP.
theorem binom_le_exp (n k : ℕ) : n.choose k ≤ 2 ^ n := 𝓬 n k

-- HOL Light: Baker/delta.ml, FACT_DIVIDES_NPRODUCT_AP.
private theorem delta_fact_dvd_nproduct_ap (q r h : ℕ) :
    h.factorial ∣ q ^ h * ∏ j ∈ 𝒜 1 h, (r + q * j) := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  by_cases hpq : p ∣ q
  · have hk : k ≤ h := by
      have h1 := (hp.pow_dvd_iff_le_factorization (𝒸 h)).1 hpk
      have h2 := Nat.factorization_factorial_le_div_pred hp h
      have h3 : h / (p - 1) ≤ h := 𝔁 _ _
      omega
    exact Dvd.dvd.mul_right ((pow_dvd_pow p hk).trans (pow_dvd_pow_of_dvd hpq h)) _
  · apply Dvd.dvd.mul_left
    have hcop : Nat.Coprime q (p ^ k) :=
      ((Nat.Prime.coprime_iff_not_dvd hp).2 hpq).symm.pow_right k
    have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
    rw [← 𝔟]
    set s : ℕ := ((r : ZMod (p ^ k)) * (q : ZMod (p ^ k))⁻¹).val with hs
    have hs' : ((s : ℕ) : ZMod (p ^ k)) = r * (q : ZMod (p ^ k))⁻¹ := Ę _
    have hqi : (q : ZMod (p ^ k)) * (q : ZMod (p ^ k))⁻¹ = 1 := ę q hcop
    have hprod : ((∏ j ∈ 𝒜 1 h, (r + q * j) : ℕ) : ZMod (p ^ k)) =
        (q : ZMod (p ^ k)) ^ h * ((∏ j ∈ 𝒜 1 h, (s + j) : ℕ) : ZMod (p ^ k)) := by
      push_cast
      rw [show (q : ZMod (p ^ k)) ^ h = ∏ j ∈ 𝒜 1 h, (q : ZMod (p ^ k)) by simp,
        ← 𝒷]
      refine 𝒩 rfl fun j _ => ?_
      rw [hs']
      linear_combination (-(r : ZMod (p ^ k))) * hqi
    rw [hprod, nproduct_shift_binom]
    push_cast
    rw [(𝔟 _ _).2 hpk]
    simp

/-! ### Higher derivatives of products with a linear factor and of multiples -/

-- HOL Light: Baker/delta.ml, HIGHER_COMPLEX_DERIVATIVE_ID_SUB_CONST.
private theorem delta_iteratedDeriv_sub_const (a : ℂ) (i : ℕ) (z : ℂ) :
    iteratedDeriv i (fun w : ℂ => w - a) z =
      if i = 0 then z - a else if i = 1 then 1 else 0 := by
  obtain (_ | _ | i) := i
  · simp
  · simp [iteratedDeriv_succ']
  · simp [iteratedDeriv_succ', iteratedDeriv_const]

-- HOL Light: Baker/delta.ml, HIGHER_COMPLEX_DERIVATIVE_MUL_SUB_FACTOR.
theorem higher_complex_derivative_mul_sub_factor (g : ℂ → ℂ) (s : Set ℂ) (a : ℂ) (n : ℕ) (z : ℂ)
    (hs : IsOpen s) (hg : DifferentiableOn ℂ g s) (hz : z ∈ s) :
    iteratedDeriv (n + 1) (fun w => (w - a) * g w) z =
      (z - a) * iteratedDeriv (n + 1) g z + ((n + 1 : ℕ) : ℂ) * iteratedDeriv n g z := by
  have hg' : ContDiffAt ℂ ((n + 1 : ℕ) : WithTop ℕ∞) g z :=
    (hg.analyticAt (hs.mem_nhds hz)).contDiffAt
  have hf : ContDiffAt ℂ ((n + 1 : ℕ) : WithTop ℕ∞) (fun w : ℂ => w - a) z := by fun_prop
  rw [iteratedDeriv_fun_mul hf hg', 𝔣, 𝔣]
  simp [delta_iteratedDeriv_sub_const]
  ring

-- HOL Light: Baker/delta.ml, HIGHER_COMPLEX_DERIVATIVE_MUL_LINEAR_FACTOR.
theorem higher_complex_derivative_mul_linear_factor (g : ℂ → ℂ) (c : ℂ) (m : ℕ) (z : ℂ)
    (hg : Differentiable ℂ g) :
    iteratedDeriv m (fun w => (w + c) * g w) z =
      (z + c) * iteratedDeriv m g z + (m : ℂ) * iteratedDeriv (m - 1) g z := by
  rcases m with _ | n
  · simp
  · have h := higher_complex_derivative_mul_sub_factor g 𝔚 (-c) n z isOpen_univ
      hg.differentiableOn (𝔬 z)
    simpa [sub_neg_eq_add] using h

/-! ### Integrality of normalized derivatives of products of linear factors -/

-- HOL Light: Baker/delta.ml, CPRODUCT_LINEAR_DERIVATIVE_INTEGER_GEN.
theorem cproduct_linear_derivative_integer_gen {A : Type*} (U : Finset A) (c : A → ℕ) (x M : ℂ)
    (h : ∀ u ∈ U, x + (c u : ℂ) ≠ 0 ∧ ∃ k : ℤ, M / (x + (c u : ℂ)) = (k : ℂ)) (m : ℕ) :
    ∃ k : ℤ, M ^ m * (iteratedDeriv m (fun z : ℂ => ∏ u ∈ U, (z + (c u : ℂ))) x /
      ((m.factorial : ℂ) * ∏ u ∈ U, (x + (c u : ℂ)))) = (k : ℂ) := by
  induction U using Č generalizing m with
  | empty =>
    rcases m with _ | m
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp [iteratedDeriv_const]⟩
  | cons a U ha ih =>
    have hU : ∀ u ∈ U, x + (c u : ℂ) ≠ 0 ∧ ∃ k : ℤ, M / (x + (c u : ℂ)) = (k : ℂ) :=
      fun u hu => h u (ā hu)
    obtain ⟨hy, q, hq⟩ := h a (Ā a U)
    have hP : ∏ u ∈ U, (x + (c u : ℂ)) ≠ 0 := 𝓜.2 fun u hu => (hU u hu).1
    have hd : Differentiable ℂ (fun z : ℂ => ∏ u ∈ U, (z + (c u : ℂ))) := by fun_prop
    simp only [𝖙]
    rw [higher_complex_derivative_mul_linear_factor _ (c a : ℂ) m x hd]
    rcases m with _ | m
    · obtain ⟨k0, hk0⟩ := ih hU 0
      refine ⟨k0, ?_⟩
      rw [← hk0]
      simp only [pow_zero, Nat.factorial_zero, 𝔎, 𝔥, one_mul, zero_mul,
        add_zero]
      field_simp
    · obtain ⟨k0, hk0⟩ := ih hU (m + 1)
      obtain ⟨k1, hk1⟩ := ih hU m
      refine ⟨k0 + q * k1, ?_⟩
      have hm : ((m : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
      have hf : (m.factorial : ℂ) ≠ 0 := 𝒭.2 (𝒸 m)
      push_cast
      rw [← hk0, ← hk1, ← hq, 𝓖]
      push_cast
      field_simp
      ring

-- HOL Light: Baker/delta.ml, CPRODUCT_LINEAR_DERIVATIVE_INTEGER.
theorem cproduct_linear_derivative_integer {A : Type*} (U : Finset A) (c : A → ℕ) (x N : ℕ)
    (h : ∀ u ∈ U, x + c u ≠ 0 ∧ (x + c u) ∣ N) (m : ℕ) :
    ∃ k : ℤ, (N : ℂ) ^ m * (iteratedDeriv m (fun z : ℂ => ∏ u ∈ U, (z + (c u : ℂ))) (x : ℂ) /
      ((m.factorial : ℂ) * ∏ u ∈ U, ((x : ℂ) + (c u : ℂ)))) = (k : ℂ) := by
  refine cproduct_linear_derivative_integer_gen U c (x : ℂ) (N : ℂ) (fun u hu => ?_) m
  obtain ⟨h0, q, rfl⟩ := h u hu
  have h0' : (x : ℂ) + (c u : ℂ) ≠ 0 := by exact_mod_cast h0
  refine ⟨h0', q, ?_⟩
  push_cast
  field_simp

/-! ### The Feldman Delta-functions -/

/-- HOL Light: Baker/delta.ml, feldman_delta. The Feldman function
`Δ(z; k) = (z + 1) ⋯ (z + k) / k !`. -/
noncomputable def feldmanDelta (k : ℕ) (z : ℂ) : ℂ :=
  (∏ j ∈ 𝒜 1 k, (z + (j : ℂ))) / (k.factorial : ℂ)

-- HOL Light: Baker/delta.ml, HOLOMORPHIC_ON_FELDMAN_DELTA.
private theorem delta_differentiable_feldmanDelta (k : ℕ) : Differentiable ℂ (feldmanDelta k) := by
  unfold feldmanDelta
  fun_prop

-- HOL Light: Baker/delta.ml, FELDMAN_DELTA_NUM.
theorem feldman_delta_num (k x : ℕ) : feldmanDelta k (x : ℂ) = ((x + k).choose k : ℂ) := by
  have h2 : (∏ j ∈ 𝒜 1 k, ((x : ℂ) + (j : ℂ))) =
      (k.factorial : ℂ) * ((x + k).choose k : ℂ) := by
    exact_mod_cast congrArg (𝕖 : ℕ → ℂ) (nproduct_shift_binom x k)
  rw [feldmanDelta, h2, mul_div_cancel_left₀ _ (𝒭.2 (𝒸 k))]

-- HOL Light: Baker/delta.ml, FELDMAN_DELTA_BOUND.
private theorem delta_feldman_delta_bound (k : ℕ) (z : ℂ) (n : ℕ) (hz : ‖z‖ ≤ n) :
    ‖feldmanDelta k z‖ ≤ 2 ^ (n + k) := by
  rw [feldmanDelta, norm_div, norm_prod, 𝒣, div_le_iff₀ (by positivity)]
  calc ∏ j ∈ 𝒜 1 k, ‖z + (j : ℂ)‖ ≤ ∏ j ∈ 𝒜 1 k, ((n : ℝ) + (j : ℝ)) :=
        by
        gcongr with j hj
        exact (norm_add_le _ _).trans (by simpa using hz)
    _ = (k.factorial : ℝ) * ((n + k).choose k : ℝ) := by
        exact_mod_cast congrArg (𝕖 : ℕ → ℝ) (nproduct_shift_binom n k)
    _ ≤ 2 ^ (n + k) * (k.factorial : ℝ) := by
        rw [mul_comm]
        gcongr
        exact_mod_cast 𝓬 (n + k) k

-- HOL Light: Baker/delta.ml, FELDMAN_DELTA_RATIONAL.
private theorem delta_feldman_delta_rational (h q r : ℕ) (hq : q ≠ 0) :
    ∃ k : ℤ, (q : ℂ) ^ (2 * h) * feldmanDelta h ((r : ℂ) / (q : ℂ)) = (k : ℂ) := by
  obtain ⟨d, hd⟩ := delta_fact_dvd_nproduct_ap q r h
  have hq' : (q : ℂ) ≠ 0 := 𝒭.2 hq
  have hf : (h.factorial : ℂ) ≠ 0 := 𝒭.2 (𝒸 h)
  have h1 : (q : ℂ) ^ h * ∏ j ∈ 𝒜 1 h, ((r : ℂ) / (q : ℂ) + (j : ℂ)) =
      ((∏ j ∈ 𝒜 1 h, (r + q * j) : ℕ) : ℂ) := by
    rw [show (q : ℂ) ^ h = ∏ j ∈ 𝒜 1 h, (q : ℂ) by simp, ← 𝒷]
    push_cast
    refine 𝒩 rfl fun j _ => ?_
    field_simp
  have h2 : (q : ℂ) ^ h * ((∏ j ∈ 𝒜 1 h, (r + q * j) : ℕ) : ℂ) =
      (h.factorial : ℂ) * (d : ℂ) := by exact_mod_cast congrArg (𝕖 : ℕ → ℂ) hd
  refine ⟨d, ?_⟩
  rw [feldmanDelta, two_mul, pow_add, mul_assoc, ← mul_div_assoc, h1, ← mul_div_assoc, h2,
    mul_div_cancel_left₀ _ hf]
  simp

/-! ### The basis polynomials -/

/-- HOL Light: Baker/delta.ml, feldman_basis. The basis polynomial
`Δ(z; a) * Δ(z; h) ^ (b + 1)`. -/
noncomputable def feldmanBasis (h a b : ℕ) (z : ℂ) : ℂ :=
  feldmanDelta a z * feldmanDelta h z ^ (b + 1)

-- HOL Light: Baker/delta.ml, FELDMAN_BASIS_CPRODUCT.
theorem feldman_basis_cproduct (h a b : ℕ) (w : ℂ) :
    feldmanBasis h a b w =
      (∏ u ∈ (({0} : Finset ℕ) ×ˢ 𝒜 1 a) ∪ (𝒜 1 (b + 1) ×ˢ 𝒜 1 h),
        (w + (u.2 : ℂ))) / ((a.factorial * h.factorial ^ (b + 1) : ℕ) : ℂ) := by
  have hdisj : Disjoint (({0} : Finset ℕ) ×ˢ 𝒜 1 a)
      (𝒜 1 (b + 1) ×ˢ 𝒜 1 h) := by
    rw [𝔄]
    rintro ⟨i, j⟩ h1 h2
    simp only [𝓄, 𝔪, 𝒤] at h1 h2
    omega
  rw [𝔺 hdisj, 𝔮, 𝔮]
  simp only [Ď, pow_one, 𝓈, 𝓋, 𝒴,
    feldmanBasis, feldmanDelta, div_pow]
  push_cast
  rw [div_mul_div_comm]

-- HOL Light: Baker/delta.ml, HOLOMORPHIC_ON_FELDMAN_BASIS.
theorem holomorphic_on_feldman_basis (h a b : ℕ) (s : Set ℂ) :
    DifferentiableOn ℂ (feldmanBasis h a b) s := by
  have : Differentiable ℂ (feldmanBasis h a b) := by
    unfold feldmanBasis
    exact (delta_differentiable_feldmanDelta a).mul ((delta_differentiable_feldmanDelta h).pow _)
  exact this.differentiableOn

-- HOL Light: Baker/delta.ml, FELDMAN_BASIS_NUM.
private theorem delta_feldman_basis_num (h a b x : ℕ) :
    feldmanBasis h a b (x : ℂ) = (((x + a).choose a * (x + h).choose h ^ (b + 1) : ℕ) : ℂ) := by
  simp [feldmanBasis, feldman_delta_num]

/-- HOL Light: Baker/delta.ml, FELDMAN_BASIS_DERIV_INTEGER. If `a ≤ h` and `N` is a common
multiple of `x + 1, …, x + h`, then `N ^ m` times the `m`-th derivative of the basis polynomial at
`x`, divided by `m !`, is an integer. -/
theorem feldman_basis_deriv_integer (h a b x N : ℕ) (hah : a ≤ h)
    (hN : ∀ i, 1 ≤ i → i ≤ h → (x + i) ∣ N) (m : ℕ) :
    ∃ k : ℤ, (N : ℂ) ^ m * (iteratedDeriv m (feldmanBasis h a b) (x : ℂ) / (m.factorial : ℂ)) =
      (k : ℂ) := by
  set U : Finset (ℕ × ℕ) :=
    (({0} : Finset ℕ) ×ˢ 𝒜 1 a) ∪ (𝒜 1 (b + 1) ×ˢ 𝒜 1 h) with hUdef
  set K : ℕ := a.factorial * h.factorial ^ (b + 1) with hKdef
  have hfun : feldmanBasis h a b = fun w => (∏ u ∈ U, (w + (u.2 : ℂ))) / (K : ℂ) :=
    funext (feldman_basis_cproduct h a b)
  have hmem : ∀ u ∈ U, 1 ≤ u.2 ∧ u.2 ≤ h := by
    rintro ⟨i, j⟩ hu
    simp only [hUdef, 𝕂, 𝓄, 𝔪, 𝒤] at hu
    omega
  have hU : ∀ u ∈ U, x + u.2 ≠ 0 ∧ (x + u.2) ∣ N := fun u hu =>
    ⟨by have := (hmem u hu).1; omega, hN u.2 (hmem u hu).1 (hmem u hu).2⟩
  obtain ⟨k, hk⟩ := cproduct_linear_derivative_integer U (fun u => u.2) x N hU m
  have hP : ∏ u ∈ U, ((x : ℂ) + (u.2 : ℂ)) ≠ 0 :=
    𝓜.2 fun u hu => by exact_mod_cast (hU u hu).1
  have hK : (K : ℂ) ≠ 0 := 𝒭.2 (by positivity)
  have hf : (m.factorial : ℂ) ≠ 0 := 𝒭.2 (𝒸 m)
  have hnum : (∏ u ∈ U, ((x : ℂ) + (u.2 : ℂ))) / (K : ℂ) =
      (((x + a).choose a * (x + h).choose h ^ (b + 1) : ℕ) : ℂ) := by
    rw [← delta_feldman_basis_num, feldman_basis_cproduct]
  refine ⟨k * ((x + a).choose a * (x + h).choose h ^ (b + 1) : ℕ), ?_⟩
  rw [hfun, iteratedDeriv_div_const, 𝓆, 𝓯, ← hk, ← hnum]
  field_simp

-- HOL Light: Baker/delta.ml, FELDMAN_BASIS_RATIONAL.
theorem feldman_basis_rational (h a b q r : ℕ) (hq : q ≠ 0) :
    ∃ k : ℤ, (q : ℂ) ^ (2 * a + 2 * h * (b + 1)) * feldmanBasis h a b ((r : ℂ) / (q : ℂ)) =
      (k : ℂ) := by
  obtain ⟨ka, hka⟩ := delta_feldman_delta_rational a q r hq
  obtain ⟨kh, hkh⟩ := delta_feldman_delta_rational h q r hq
  refine ⟨ka * kh ^ (b + 1), ?_⟩
  push_cast
  rw [← hka, ← hkh, feldmanBasis]
  ring

-- HOL Light: Baker/delta.ml, FELDMAN_BASIS_POLYFUN.
theorem feldman_basis_polyfun (h a b : ℕ) :
    ∃ e : ℕ → ℂ, e (a + h * (b + 1)) ≠ 0 ∧
      ∀ z, feldmanBasis h a b z = ∑ i ∈ 𝒠 (a + h * (b + 1) + 1), e i * z ^ i := by
  open Polynomial in
  have key : ∀ k : ℕ, (∏ j ∈ 𝒜 1 k, (X + C (j : ℂ))).Monic ∧
      (∏ j ∈ 𝒜 1 k, (X + C (j : ℂ))).natDegree = k := by
    intro k
    refine ⟨monic_prod_of_monic _ _ fun j _ => monic_X_add_C _, ?_⟩
    rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_add_C _]
    simp only [natDegree_X_add_C]
    simp
  open Polynomial in
  set Q : ℂ[X] := (∏ j ∈ 𝒜 1 a, (X + C (j : ℂ))) *
    (∏ j ∈ 𝒜 1 h, (X + C (j : ℂ))) ^ (b + 1) with hQ
  have hmonic : Q.Monic := (key a).1.mul ((key h).1.pow _)
  have hdeg : Q.natDegree = a + h * (b + 1) := by
    rw [hQ, ((key a).1).natDegree_mul ((key h).1.pow _), ((key h).1).natDegree_pow, (key a).2,
      (key h).2, mul_comm]
  set K : ℂ := (a.factorial : ℂ) * (h.factorial : ℂ) ^ (b + 1) with hK
  have hK0 : K ≠ 0 := by
    have h1 : (a.factorial : ℂ) ≠ 0 := 𝒭.2 (𝒸 a)
    have h2 : (h.factorial : ℂ) ≠ 0 := 𝒭.2 (𝒸 h)
    exact mul_ne_zero h1 (pow_ne_zero _ h2)
  refine ⟨fun i => Q.coeff i / K, ?_, fun z => ?_⟩
  · have : Q.coeff (a + h * (b + 1)) = 1 := by rw [← hdeg]; exact hmonic.coeff_natDegree
    simp [this, hK0]
  · have heval : Q.eval z = ∑ i ∈ 𝒠 (a + h * (b + 1) + 1), Q.coeff i * z ^ i := by
      rw [← hdeg]; exact Polynomial.eval_eq_sum_range z
    have hQz : Q.eval z = (∏ j ∈ 𝒜 1 a, (z + (j : ℂ))) *
        (∏ j ∈ 𝒜 1 h, (z + (j : ℂ))) ^ (b + 1) := by
      simp [hQ, Polynomial.eval_prod]
    have : feldmanBasis h a b z = Q.eval z / K := by
      rw [hQz, hK, feldmanBasis, feldmanDelta, feldmanDelta, div_pow, div_mul_div_comm]
    rw [this, heval, 𝔖]
    exact 𝒢 rfl fun i _ => by ring

-- HOL Light: Baker/delta.ml, FELDMAN_BASIS_DERIV_BOUND_UNIFORM.
theorem feldman_basis_deriv_bound_uniform (h L a b j : ℕ) (z : ℂ) (N : ℕ)
    (hah : a < h) (hbL : b ≤ L) (hz : ‖z‖ + 1 ≤ N) :
    ‖iteratedDeriv j (feldmanBasis h a b) z / (j.factorial : ℂ)‖ ≤ 2 ^ ((L + 2) * (N + h)) := by
  have hC : ∀ w ∈ Metric.sphere z 1,
      ‖feldmanBasis h a b w‖ ≤ 2 ^ ((N + a) + (b + 1) * (N + h)) := by
    intro w hw
    have hw' : ‖w‖ ≤ N := by
      have h1 : ‖w - z‖ = 1 := by simpa [dist_eq_norm] using hw
      calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ N := by linarith
    rw [feldmanBasis, norm_mul, norm_pow, pow_add (2 : ℝ) (N + a), pow_mul' (2 : ℝ)]
    gcongr <;> exact delta_feldman_delta_bound _ _ _ hw'
  have hd : Differentiable ℂ (feldmanBasis h a b) := fun w =>
    (holomorphic_on_feldman_basis h a b 𝔚).differentiableAt Filter.univ_mem
  have hcauchy := 𝓩 j one_pos
    hd.diffContOnCl hC
  have hexp : (N + a) + (b + 1) * (N + h) ≤ (L + 2) * (N + h) := by
    have := 𝒺 (N + h) (show b + 1 ≤ L + 1 by omega)
    nlinarith
  rw [norm_div, 𝒣, div_le_iff₀ (by positivity)]
  calc ‖iteratedDeriv j (feldmanBasis h a b) z‖
      ≤ (j.factorial : ℝ) * 2 ^ ((N + a) + (b + 1) * (N + h)) / 1 ^ j := hcauchy
    _ = 2 ^ ((N + a) + (b + 1) * (N + h)) * (j.factorial : ℝ) := by simp [mul_comm]
    _ ≤ 2 ^ ((L + 2) * (N + h)) * (j.factorial : ℝ) := by
        gcongr
        norm_num

/-! ### Common multiples of consecutive integers -/

-- HOL Light: Baker/delta.ml, NUMSEG_COMMON_MULTIPLE.
theorem numseg_common_multiple (n : ℕ) :
    ∃ M : ℕ, M ≠ 0 ∧ (∀ i, 1 ≤ i → i ≤ n → i ∣ M) ∧ (M : ℝ) ≤ 𝒝 (18 * (n : ℝ)) := by
  refine ⟨𝔓 n, 𝕁 n, fun i h1 h2 => ?_, ?_⟩
  · exact ċ (f := id) (𝒤.2 ⟨h1, h2⟩)
  · have hpos : (0 : ℝ) < 𝔓 n := by exact_mod_cast Nat.lcmUpto_pos n
    rw [← 𝒾 hpos, 𝒬, ← Chebyshev.psi_eq_log_lcmUpto]
    have h1 := Chebyshev.psi_le_const_mul_self (x := (n : ℝ)) (𝒡 n)
    have h4 : 𝒞 4 ≤ 3 := by
      have := 𝒽 (show (0 : ℝ) < 4 by norm_num)
      linarith
    nlinarith [𝒡 (α := ℝ) n]

private theorem shifted_choose_dvd_lcmUpto {n k : ℕ} (pos : 0 < k) (bound : k ≤ n) :
    k * n.choose k ∣ 𝔓 n := by
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.mul_ne_zero pos.ne' (𝕇 bound))
    (𝕁 n)]
  intro p prime
  rw [Nat.factorization_lcmUpto n prime, Nat.factorization_mul pos.ne' (𝕇 bound),
    Finsupp.add_apply]
  let indices := 𝔔 1 (p.log n + 1)
  let divides := indices.filter fun i => p ^ i ∣ k
  let carries := indices.filter fun i => p ^ i ≤ k % p ^ i + (n - k) % p ^ i
  have disjoint : Disjoint divides carries := by
    rw [𝔄]
    intro i hd hc
    have zero := Nat.dvd_iff_mod_eq_zero.mp (𝒶.mp hd).2
    have carry := (𝒶.mp hc).2
    have remainder : (n - k) % p ^ i < p ^ i := Nat.mod_lt _ (Nat.pow_pos prime.pos)
    omega
  have unionBound : (divides ∪ carries).card ≤ indices.card := 𝔯 (𝖁 (𝔃 ..) (𝔃 ..))
  rw [č disjoint] at unionBound
  rw [Nat.factorization_choose prime bound (Nat.lt_add_one _),
    Nat.factorization_eq_card_pow_dvd_of_lt prime pos (bound.trans_lt (Nat.lt_pow_succ_log_self prime.one_lt n))]
  simpa [indices, divides, carries, Nat.card_Ico] using unionBound

/-- HOL Light: Baker/delta.ml, SHIFTED_COMMON_MULTIPLE (with NAIR_DIVIDES and
BINOM_SHIFT_PRODUCT). -/
private theorem delta_shifted_common_multiple (x k L : ℕ) (hL : ∀ i, 1 ≤ i → i ≤ k → i ∣ L)
    (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ k) : (x + j) ∣ L * (x + k).choose k := by
  have hlcm : 𝔓 k ∣ L := Ă fun i hi => hL i (𝒤.1 hi).1 (𝒤.1 hi).2
  have hnair : j * k.choose j ∣ L := (shifted_choose_dvd_lcmUpto h1 h2).trans hlcm
  refine Dvd.dvd.trans ?_ (Nat.mul_dvd_mul_right hnair _)
  obtain ⟨J, rfl⟩ : ∃ J, j = J + 1 := ⟨j - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = J + 1 + m := ⟨k - (J + 1), by omega⟩
  have hA : (x + (J + 1 + m)).choose (J + 1 + m) * (J + 1 + m).choose (J + 1) =
      (x + (J + 1 + m)).choose (J + 1) * (x + m).choose m := by
    rw [𝕚 (show J + 1 ≤ J + 1 + m by omega)]
    congr 2 <;> omega
  have hB : (x + (J + 1 + m)).choose (x + (J + 1)) * (x + (J + 1)).choose (J + 1) =
      (x + (J + 1 + m)).choose (J + 1) * (x + m).choose x := by
    rw [𝕚 (show J + 1 ≤ x + (J + 1) by omega)]
    congr 2 <;> omega
  have hs1 : (x + (J + 1 + m)).choose (x + (J + 1)) = (x + (J + 1 + m)).choose m :=
    Nat.choose_symm_of_eq_add (by omega)
  have hs2 : (x + m).choose x = (x + m).choose m := Nat.choose_symm_add
  have hC : (x + J + 1) * (x + J).choose J = (x + (J + 1)).choose (J + 1) * (J + 1) := 𝓹 (x + J) J
  rw [hs1, hs2] at hB
  refine ⟨(x + J).choose J * (x + (J + 1 + m)).choose m, ?_⟩
  calc (J + 1) * (J + 1 + m).choose (J + 1) * (x + (J + 1 + m)).choose (J + 1 + m)
      = (J + 1) * ((x + (J + 1 + m)).choose (J + 1 + m) * (J + 1 + m).choose (J + 1)) := by ring
    _ = (J + 1) * ((x + (J + 1 + m)).choose m * (x + (J + 1)).choose (J + 1)) := by
        rw [hA, ← hB]
    _ = ((x + (J + 1)).choose (J + 1) * (J + 1)) * (x + (J + 1 + m)).choose m := by ring
    _ = (x + (J + 1)) * ((x + J).choose J * (x + (J + 1 + m)).choose m) := by
        rw [← hC]; ring

-- HOL Light: Baker/delta.ml, BINOM_UPPER_BOUND_EXP.
private theorem delta_binom_upper_bound_exp (x k : ℕ) (hk : 1 ≤ k) :
    ((x + k).choose k : ℝ) ≤ (𝒝 1 * (((x : ℝ) + (k : ℝ)) / (k : ℝ))) ^ k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast 𝓙 k
  have h1 : ((x + k).choose k : ℝ) ≤ (((x + k : ℕ) : ℝ)) ^ k / (k.factorial : ℝ) :=
    Nat.choose_le_pow_div k (x + k)
  have h2 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ 𝒝 k := Ğ _ hk0.le k
  have h3 : 𝒝 1 ^ k = 𝒝 k := by rw [← 𝒪, mul_one]
  calc ((x + k).choose k : ℝ) ≤ (((x + k : ℕ) : ℝ)) ^ k / (k.factorial : ℝ) := h1
    _ = (((x : ℝ) + (k : ℝ)) / (k : ℝ)) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
        push_cast
        rw [div_pow]
        field_simp
    _ ≤ (((x : ℝ) + (k : ℝ)) / (k : ℝ)) ^ k * 𝒝 k := by gcongr
    _ = (𝒝 1 * (((x : ℝ) + (k : ℝ)) / (k : ℝ))) ^ k := by rw [mul_pow, h3, mul_comm]

-- HOL Light: Baker/delta.ml, SHIFTED_COMMON_MULTIPLE_BOUND.
theorem shifted_common_multiple_bound (x k : ℕ) (hk : 1 ≤ k) :
    ∃ N : ℕ, N ≠ 0 ∧ (∀ j, 1 ≤ j → j ≤ k → (x + j) ∣ N) ∧
      (N : ℝ) ≤ (𝒝 19 * (((x : ℝ) + (k : ℝ)) / (k : ℝ))) ^ k := by
  obtain ⟨L, hL0, hLdvd, hLle⟩ := numseg_common_multiple k
  refine ⟨L * (x + k).choose k, mul_ne_zero hL0 (Nat.choose_pos (by omega)).ne',
    delta_shifted_common_multiple x k L hLdvd, ?_⟩
  have hb := delta_binom_upper_bound_exp x k hk
  have h19 : 𝒝 19 ^ k = 𝒝 (18 * (k : ℝ)) * 𝒝 1 ^ k := by
    rw [← 𝒪, ← 𝒪, ← 𝒧]
    congr 1
    ring
  calc ((L * (x + k).choose k : ℕ) : ℝ) = (L : ℝ) * ((x + k).choose k : ℝ) := by push_cast; ring
    _ ≤ 𝒝 (18 * (k : ℝ)) * (𝒝 1 * (((x : ℝ) + (k : ℝ)) / (k : ℝ))) ^ k := by
        gcongr
    _ = (𝒝 19 * (((x : ℝ) + (k : ℝ)) / (k : ℝ))) ^ k := by
        rw [mul_pow, mul_pow, h19]
        ring

end RiemannMasullo.Baker

end

-- IntPoly
section

/-! # Integer polynomial expressions in several complex variables and the Liouville inequality

Ported from HOL Light, Baker/intpoly.ml and Baker/liouville_inequality.ml, with what they need from
Baker/algebraic.ml (jrh13/hol-light, commit 1a0c0e6). -/

namespace RiemannMasullo.Baker

/-- HOL Light: Baker/intpoly.ml, intpoly. `intpoly V n b g` says that `g` is a polynomial with
integer coefficients in the variables `x r`, `r ∈ V`, of degree at most `n r` in `x r`, whose
coefficients have absolute sum at most `b`; the terms are indexed by a finite set of naturals.

Deviation: `V` is a `Finset ℕ` (every HOL lemma that uses the product assumes `FINITE v`), and the
coefficients `c k` are integers, cast to `ℝ` and `ℂ` where used, for HOL's `integer (c k)`. -/
def intpoly (V : Finset ℕ) (n : ℕ → ℕ) (b : ℝ) (g : (ℕ → ℂ) → ℂ) : Prop :=
  ∃ (s : Finset ℕ) (c : ℕ → ℤ) (e : ℕ → ℕ → ℕ),
    (∀ k ∈ s, ∀ r ∈ V, e k r ≤ n r) ∧
    ∑ k ∈ s, |(c k : ℝ)| ≤ b ∧
    ∀ x, g x = ∑ k ∈ s, (c k : ℂ) * ∏ r ∈ V, x r ^ e k r

/-- The terms of an `intpoly` may be indexed by a finite set of any type. -/
private theorem intpoly_of_finset {ι : Type*} {V : Finset ℕ} {n : ℕ → ℕ} {b : ℝ}
    {g : (ℕ → ℂ) → ℂ} (s : Finset ι) (c : ι → ℤ) (e : ι → ℕ → ℕ)
    (he : ∀ k ∈ s, ∀ r ∈ V, e k r ≤ n r) (hc : ∑ k ∈ s, |(c k : ℝ)| ≤ b)
    (hg : ∀ x, g x = ∑ k ∈ s, (c k : ℂ) * ∏ r ∈ V, x r ^ e k r) : intpoly V n b g := by
  classical
  let f := s.equivFin
  have key : ∀ {M : Type} [AddCommMonoid M] (F : ι → M),
      ∑ k ∈ 𝒠 s.card, (if h : k < s.card then F (f.symm ⟨k, h⟩) else 0) =
        ∑ k ∈ s, F k := by
    intro M _ F
    rw [𝖅 (fun k => if h : k < s.card then F (f.symm ⟨k, h⟩) else 0)]
    rw [← 𝔅 s F, ← Equiv.sum_comp f.symm]
    exact 𝒢 rfl fun i _ => by simp
  refine ⟨𝒠 s.card, fun k => if h : k < s.card then c (f.symm ⟨k, h⟩) else 0,
    fun k => if h : k < s.card then e (f.symm ⟨k, h⟩) else fun _ => 0, ?_, ?_, ?_⟩
  · intro k hk r hr
    have hk' : k < s.card := 𝒱.mp hk
    simp only [hk', ↓reduceDIte]
    exact he _ (f.symm ⟨k, hk'⟩).2 r hr
  · rw [← key (fun k => |(c k : ℝ)|)] at hc
    refine le_trans (le_of_eq (𝒢 rfl fun k hk => ?_)) hc
    have hk' : k < s.card := 𝒱.mp hk
    simp [hk']
  · intro x
    rw [hg x, ← key (fun k => (c k : ℂ) * ∏ r ∈ V, x r ^ e k r)]
    refine 𝒢 rfl fun k hk => ?_
    have hk' : k < s.card := 𝒱.mp hk
    simp [hk']

-- HOL Light: Baker/intpoly.ml, INTPOLY_EQ.
theorem intpoly_eq {V : Finset ℕ} {n : ℕ → ℕ} {b : ℝ} {g g' : (ℕ → ℂ) → ℂ}
    (hg : intpoly V n b g) (h : ∀ x, g' x = g x) : intpoly V n b g' := by
  rwa [show g' = g from funext h]

-- HOL Light: Baker/intpoly.ml, INTPOLY_MONO.
theorem intpoly_mono {V : Finset ℕ} {n n' : ℕ → ℕ} {b b' : ℝ} {g : (ℕ → ℂ) → ℂ}
    (hg : intpoly V n b g) (hn : ∀ r ∈ V, n r ≤ n' r) (hb : b ≤ b') : intpoly V n' b' g := by
  obtain ⟨s, c, e, he, hc, hgx⟩ := hg
  exact ⟨s, c, e, fun k hk r hr => (he k hk r hr).trans (hn r hr), hc.trans hb, hgx⟩

-- HOL Light: Baker/intpoly.ml, INTPOLY_EQ_ON.
theorem intpoly_eq_on {V : Finset ℕ} {n : ℕ → ℕ} {b : ℝ} {g : (ℕ → ℂ) → ℂ} {x y : ℕ → ℂ}
    (hg : intpoly V n b g) (h : ∀ r ∈ V, x r = y r) : g x = g y := by
  obtain ⟨s, c, e, -, -, hgx⟩ := hg
  rw [hgx, hgx]
  refine 𝒢 rfl fun k _ => ?_
  congr 1
  exact 𝒩 rfl fun r hr => by rw [h r hr]

-- HOL Light: Baker/intpoly.ml, INTPOLY_BOUND_POS.
theorem intpoly_bound_pos {V : Finset ℕ} {n : ℕ → ℕ} {b : ℝ} {g : (ℕ → ℂ) → ℂ}
    (hg : intpoly V n b g) : 0 ≤ b := by
  obtain ⟨s, c, e, -, hc, -⟩ := hg
  exact (𝔊 fun k _ => abs_nonneg _).trans hc

-- HOL Light: Baker/intpoly.ml, INTPOLY_CONST.
theorem intpoly_const (V : Finset ℕ) (n : ℕ → ℕ) {b : ℝ} (c : ℤ) (hc : |(c : ℝ)| ≤ b) :
    intpoly V n b (fun _ => (c : ℂ)) := by
  refine ⟨{0}, fun _ => c, fun _ _ => 0, fun _ _ r _ => 𝓌 _, by simpa using hc, ?_⟩
  intro x
  simp

-- HOL Light: Baker/intpoly.ml, INTPOLY_VAR.

-- HOL Light: Baker/intpoly.ml, INTPOLY_ADD.
theorem intpoly_add {V : Finset ℕ} {n : ℕ → ℕ} {b1 b2 : ℝ} {g1 g2 : (ℕ → ℂ) → ℂ}
    (h1 : intpoly V n b1 g1) (h2 : intpoly V n b2 g2) :
    intpoly V n (b1 + b2) (fun x => g1 x + g2 x) := by
  obtain ⟨s1, c1, e1, he1, hc1, hg1⟩ := h1
  obtain ⟨s2, c2, e2, he2, hc2, hg2⟩ := h2
  refine intpoly_of_finset (s1.disjSum s2) (Sum.elim c1 c2) (Sum.elim e1 e2) ?_ ?_ ?_
  · intro k hk r hr
    rcases 𝖟.mp hk with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · exact he1 a ha r hr
    · exact he2 a ha r hr
  · rw [𝔶]
    exact add_le_add hc1 hc2
  · intro x
    rw [𝔶, hg1, hg2]
    rfl

-- HOL Light: Baker/intpoly.ml, INTPOLY_MUL.
theorem intpoly_mul {V : Finset ℕ} {n1 n2 : ℕ → ℕ} {b1 b2 : ℝ} {g1 g2 : (ℕ → ℂ) → ℂ}
    (h1 : intpoly V n1 b1 g1) (h2 : intpoly V n2 b2 g2) :
    intpoly V (fun r => n1 r + n2 r) (b1 * b2) (fun x => g1 x * g2 x) := by
  have hb2 := intpoly_bound_pos h2
  obtain ⟨s1, c1, e1, he1, hc1, hg1⟩ := h1
  obtain ⟨s2, c2, e2, he2, hc2, hg2⟩ := h2
  refine intpoly_of_finset (s1 ×ˢ s2) (fun p => c1 p.1 * c2 p.2)
    (fun p r => e1 p.1 r + e2 p.2 r) ?_ ?_ ?_
  · intro k hk r hr
    obtain ⟨hk1, hk2⟩ := 𝓄.mp hk
    exact add_le_add (he1 _ hk1 r hr) (he2 _ hk2 r hr)
  · rw [𝔲]
    have : ∑ i ∈ s1, ∑ j ∈ s2, |((c1 i * c2 j : ℤ) : ℝ)| =
        (∑ i ∈ s1, |(c1 i : ℝ)|) * ∑ j ∈ s2, |(c2 j : ℝ)| := by
      rw [𝔳]
      exact 𝒢 rfl fun i _ => 𝒢 rfl fun j _ => by
        rw [𝓆, abs_mul]
    rw [this]
    exact mul_le_mul hc1 hc2 (𝔊 fun k _ => abs_nonneg _)
      ((𝔊 fun k _ => abs_nonneg _).trans hc1)
  · intro x
    rw [𝔲, hg1, hg2, 𝔳]
    refine 𝒢 rfl fun i _ => 𝒢 rfl fun j _ => ?_
    simp only [pow_add, 𝒷, 𝓆]
    ring

-- HOL Light: Baker/intpoly.ml, INTPOLY_NEG.
theorem intpoly_neg {V : Finset ℕ} {n : ℕ → ℕ} {b : ℝ} {g : (ℕ → ℂ) → ℂ}
    (hg : intpoly V n b g) : intpoly V n b (fun x => -g x) := by
  obtain ⟨s, c, e, he, hc, hgx⟩ := hg
  refine ⟨s, fun k => -c k, e, he, by simpa using hc, fun x => ?_⟩
  change -g x = _
  rw [hgx, ← 𝖆]
  exact 𝒢 rfl fun k _ => by push_cast; ring

-- HOL Light: Baker/intpoly.ml, INTPOLY_SUB.
theorem intpoly_sub {V : Finset ℕ} {n : ℕ → ℕ} {b1 b2 : ℝ} {g1 g2 : (ℕ → ℂ) → ℂ}
    (h1 : intpoly V n b1 g1) (h2 : intpoly V n b2 g2) :
    intpoly V n (b1 + b2) (fun x => g1 x - g2 x) := by
  simpa only [sub_eq_add_neg] using intpoly_add h1 (intpoly_neg h2)

-- HOL Light: Baker/intpoly.ml, INTPOLY_POW.
theorem intpoly_pow {V : Finset ℕ} {n : ℕ → ℕ} {b : ℝ} {g : (ℕ → ℂ) → ℂ}
    (hg : intpoly V n b g) (k : ℕ) :
    intpoly V (fun r => k * n r) (b ^ k) (fun x => g x ^ k) := by
  induction k with
  | zero => simpa using intpoly_const V (fun r => 0 * n r) (b := 1) 1 (by simp)
  | succ k ih =>
    refine intpoly_eq (intpoly_mono (intpoly_mul ih hg) (n' := fun r => (k + 1) * n r)
      (b' := b ^ (k + 1)) (fun r _ => by simp [Nat.succ_mul]) (by rw [pow_succ])) ?_
    intro x
    rw [pow_succ]

-- HOL Light: Baker/intpoly.ml, INTPOLY_VSUM.
theorem intpoly_vsum {A : Type*} {V : Finset ℕ} {n : ℕ → ℕ} {b : A → ℝ}
    {g : A → (ℕ → ℂ) → ℂ} {t : Finset A} (h : ∀ i ∈ t, intpoly V n (b i) (g i)) :
    intpoly V n (∑ i ∈ t, b i) (fun x => ∑ i ∈ t, g i x) := by
  classical
  induction t using 𝔇 with
  | empty => simpa using intpoly_const V n (b := 0) 0 (by simp)
  | insert a t ha ih =>
    simp only [𝓠 ha]
    exact intpoly_add (h a (𝓺 a t))
      (ih fun i hi => h i (𝓸 hi))

-- HOL Light: Baker/intpoly.ml, INTPOLY_CPRODUCT.
theorem intpoly_cproduct {A : Type*} {V : Finset ℕ} {n : A → ℕ → ℕ} {b : A → ℝ}
    {g : A → (ℕ → ℂ) → ℂ} {t : Finset A} (h : ∀ i ∈ t, intpoly V (n i) (b i) (g i)) :
    intpoly V (fun r => ∑ i ∈ t, n i r) (∏ i ∈ t, b i) (fun x => ∏ i ∈ t, g i x) := by
  classical
  induction t using 𝔇 with
  | empty => simpa using intpoly_const V (fun _ => 0) (b := 1) 1 (by simp)
  | insert a t ha ih =>
    simp only [𝓠 ha, 𝓶 ha]
    exact intpoly_mul (h a (𝓺 a t))
      (ih fun i hi => h i (𝓸 hi))

-- HOL Light: Baker/intpoly.ml, INTPOLY_BOUND.
theorem intpoly_bound {V : Finset ℕ} {n : ℕ → ℕ} {b : ℝ} {g : (ℕ → ℂ) → ℂ} {x : ℕ → ℂ}
    {m : ℕ → ℝ} (hg : intpoly V n b g) (hx : ∀ r ∈ V, ‖x r‖ ≤ m r ∧ 1 ≤ m r) :
    ‖g x‖ ≤ b * ∏ r ∈ V, m r ^ n r := by
  obtain ⟨s, c, e, he, hc, hgx⟩ := hg
  have hP : 0 ≤ ∏ r ∈ V, m r ^ n r := 𝓃 fun r hr => pow_nonneg (zero_le_one.trans (hx r hr).2) _
  rw [hgx]
  calc ‖∑ k ∈ s, (c k : ℂ) * ∏ r ∈ V, x r ^ e k r‖
      ≤ ∑ k ∈ s, |(c k : ℝ)| * ∏ r ∈ V, m r ^ n r := by
        refine norm_sum_le_of_le _ fun k hk => ?_
        rw [norm_mul, norm_prod, 𝒵]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine 𝒰 (fun r _ => norm_nonneg _) ?_
        intro r hr
        rw [norm_pow]
        exact (pow_le_pow_left₀ (norm_nonneg _) (hx r hr).1 _).trans
          (pow_le_pow_right₀ (hx r hr).2 (he k hk r hr))
    _ = (∑ k ∈ s, |(c k : ℝ)|) * ∏ r ∈ V, m r ^ n r := by rw [𝓅]
    _ ≤ b * ∏ r ∈ V, m r ^ n r := mul_le_mul_of_nonneg_right hc hP

-- HOL Light: Baker/intpoly.ml, INTPOLY_MONOMIAL.
theorem intpoly_monomial {V s : Finset ℕ} (k : ℕ → ℕ) (hs : s ⊆ V) :
    intpoly V (fun r => if r ∈ s then k r else 0) 1 (fun x => ∏ r ∈ s, x r ^ k r) := by
  refine ⟨{0}, fun _ => 1, fun _ r => if r ∈ s then k r else 0, fun _ _ _ _ => le_rfl,
    by simp, fun x => ?_⟩
  simp only [𝖄, 𝔐, one_mul]
  rw [← 𝖓 hs fun r _ hr => by simp [hr]]
  exact 𝒩 rfl fun r hr => by simp [hr]

-- HOL Light: Baker/intpoly.ml, INTPOLY_CMUL.
theorem intpoly_cmul {V : Finset ℕ} {n : ℕ → ℕ} {b : ℝ} {g : (ℕ → ℂ) → ℂ} (a : ℤ)
    (hg : intpoly V n b g) : intpoly V n (|(a : ℝ)| * b) (fun x => (a : ℂ) * g x) := by
  obtain ⟨s, c, e, he, hc, hgx⟩ := hg
  refine ⟨s, fun k => a * c k, e, he, ?_, fun x => ?_⟩
  · simp only [𝓆, abs_mul, ← 𝒨]
    exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
  · change (a : ℂ) * g x = _
    rw [hgx, 𝒨]
    exact 𝒢 rfl fun k _ => by push_cast; ring

-- HOL Light: Baker/intpoly.ml, INTPOLY_NUM_MUL.
theorem intpoly_num_mul {V : Finset ℕ} {n : ℕ → ℕ} {b : ℝ} {g : (ℕ → ℂ) → ℂ} (k : ℕ)
    (hg : intpoly V n b g) : intpoly V n ((k : ℝ) * b) (fun x => (k : ℂ) * g x) := by
  simpa using intpoly_cmul (k : ℤ) hg

/-! ### Cartesian products -/

/-- HOL Light: sets.ml, cartesian_product. The dependent cartesian product of the finite sets
`s i`, `i ∈ k`, as a finite set of functions `K → A` that take the value `default` outside `k`.

Deviation: HOL's `cartesian_product k s` consists of the functions that are `ARB` outside `k`
(`EXTENSIONAL k`); here `ARB` is `default`, so for `A = ℕ` the functions are `0` outside `k`. The
membership rule is `mem_cartesianProduct`. -/
def cartesianProduct {K A : Type*} [DecidableEq K] [Inhabited A] (k : Finset K)
    (s : K → Finset A) : Finset (K → A) :=
  (k.pi s).map ⟨fun f i => if h : i ∈ k then f i h else default, by
    intro f f' hff'
    funext i hi
    simpa [hi] using congrFun hff' i⟩

-- HOL Light: sets.ml, IN_CARTESIAN_PRODUCT.
theorem mem_cartesianProduct {K A : Type*} [DecidableEq K] [Inhabited A] {k : Finset K}
    {s : K → Finset A} {x : K → A} :
    x ∈ cartesianProduct k s ↔ (∀ i ∈ k, x i ∈ s i) ∧ ∀ i, i ∉ k → x i = default := by
  constructor
  · intro hx
    obtain ⟨f, hf, rfl⟩ := 𝕍.mp hx
    rw [𝕑] at hf
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · change (if h : i ∈ k then f i h else default) ∈ s i
      simpa only [hi, ↓reduceDIte] using hf i hi
    · change (if h : i ∈ k then f i h else default) = default
      simp only [hi, ↓reduceDIte]
  · rintro ⟨h1, h2⟩
    refine 𝕍.mpr ⟨fun i _ => x i, 𝕑.mpr fun i hi => h1 i hi, ?_⟩
    funext i
    change (if h : i ∈ k then x i else default) = x i
    by_cases hi : i ∈ k
    · simp only [hi, ↓reduceDIte]
    · simp only [hi, ↓reduceDIte, h2 i hi]

-- HOL Light: sets.ml, RESTRICTION_IN_CARTESIAN_PRODUCT.
theorem restriction_mem_cartesianProduct {K A : Type*} [DecidableEq K] [Inhabited A]
    {k : Finset K} {s : K → Finset A} {f : K → A} (h : ∀ i ∈ k, f i ∈ s i) :
    (fun i => if i ∈ k then f i else default) ∈ cartesianProduct k s :=
  mem_cartesianProduct.mpr ⟨fun i hi => by simpa [hi] using h i hi, fun i hi => by simp [hi]⟩

-- HOL Light: Baker/intpoly.ml, VSUM_CPRODUCT_CARTESIAN_PRODUCT.
theorem vsum_cproduct_cartesian_product {K A R : Type*} [DecidableEq K] [Inhabited A]
    [CommSemiring R] (k : Finset K) (s : K → Finset A) (f : K → A → R) :
    ∑ x ∈ cartesianProduct k s, ∏ i ∈ k, f i (x i) = ∏ i ∈ k, ∑ a ∈ s i, f i a := by
  rw [𝖒, cartesianProduct, 𝖇]
  refine 𝒢 rfl fun p _ => ?_
  rw [← 𝖚]
  refine 𝒩 rfl fun i _ => ?_
  change f i.1 (if h : i.1 ∈ k then p i.1 h else default) = f i.1 (p i.1 i.2)
  simp only [i.2, ↓reduceDIte]

-- HOL Light: Baker/intpoly.ml, CARD_CARTESIAN_PRODUCT.
theorem card_cartesian_product {K A : Type*} [DecidableEq K] [Inhabited A] (k : Finset K)
    (s : K → Finset A) : (cartesianProduct k s).card = ∏ i ∈ k, (s i).card := by
  rw [cartesianProduct, Ē, đ]

-- HOL Light: Baker/intpoly.ml, CARD_CARTESIAN_PRODUCT_NUMSEG.
theorem card_cartesian_product_numseg (V : Finset ℕ) (d : ℕ → ℕ) :
    (cartesianProduct V fun r => 𝒜 1 (d r)).card = ∏ r ∈ V, d r := by
  simp [card_cartesian_product]

/-! ### Newton identities and power sums (Baker/algebraic.ml) -/

section Newton

private theorem intpoly_aux_esymm {A : Type*} (s : Finset A) (z : A → ℂ) (k : ℕ) :
    𝔂 (fun i : s => z i) (𝕦 s ℂ k) =
      ∑ t ∈ s.powersetCard k, ∏ i ∈ t, z i := by
  have h := 𝕧 (R := ℂ) s k (fun i : s => z i)
  rw [𝕨] at h
  rw [h, ← Ć]
  exact congrArg (fun M : Multiset ℂ => M.esymm k) (Multiset.attach_map_val' s.val z)

private theorem intpoly_aux_psum {A : Type*} (s : Finset A) (z : A → ℂ) (m : ℕ) :
    𝔂 (fun i : s => z i) (𝔜 s ℂ m) = ∑ i ∈ s, z i ^ m := by
  simp only [𝔜, map_sum, map_pow, 𝕥]
  exact 𝔅 s (fun i => z i ^ m)

/-- Newton identities: integer power sums give integer `k! e_k`. -/
private theorem intpoly_aux_newton_esymm {A : Type*} (S : Subring ℂ) (s : Finset A) (z : A → ℂ)
    (h : ∀ m, 1 ≤ m → ∑ i ∈ s, z i ^ m ∈ S) (k : ℕ) :
    (k.factorial : ℂ) * ∑ t ∈ s.powersetCard k, ∏ i ∈ t, z i ∈ S := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    have key := congrArg (𝔂 fun i : s => z i)
      (𝕤 s ℂ k)
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_sum,
      intpoly_aux_esymm, intpoly_aux_psum] at key
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [𝓖, 𝓾, mul_comm ((j + 1 : ℕ) : ℂ), mul_assoc, key,
      mul_left_comm, 𝒨]
    refine S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) _) (S.sum_mem fun a ha => ?_)
    obtain ⟨ha1, ha2⟩ := 𝒶.mp ha
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp ha1
    have hdvd : a.1.factorial ∣ j.factorial := Nat.factorial_dvd_factorial (by omega)
    obtain ⟨q, hq⟩ := hdvd
    have : (j.factorial : ℂ) * ((-1) ^ a.1 * (∑ t ∈ s.powersetCard a.1, ∏ i ∈ t, z i) *
        ∑ i ∈ s, z i ^ a.2) = (q : ℂ) * (-1) ^ a.1 *
        ((a.1.factorial : ℂ) * ∑ t ∈ s.powersetCard a.1, ∏ i ∈ t, z i) * ∑ i ∈ s, z i ^ a.2 := by
      rw [hq]; push_cast; ring
    rw [this]
    exact S.mul_mem (S.mul_mem (S.mul_mem (natCast_mem S q) (S.pow_mem (S.neg_mem S.one_mem) _))
      (ih _ (by omega))) (h _ (by omega))

end Newton

-- HOL Light: Baker/algebraic.ml, POWER_SUMS_INTEGER_LOWER_BOUND.
theorem power_sums_integer_lower_bound {A : Type*} (s : Finset A) (z : A → ℂ) (a : A) (b : ℝ)
    (ha : a ∈ s) (hza : z a ≠ 0) (hb : 1 ≤ b) (hz : ∀ i ∈ s, ‖z i‖ ≤ b)
    (hint : ∀ m, 1 ≤ m → ∃ k : ℤ, ∑ i ∈ s, z i ^ m = (k : ℂ)) :
    ((s.card.factorial : ℝ) * b ^ (s.card - 1))⁻¹ ≤ ‖z a‖ := by
  classical
  set T := s.filter fun i => z i ≠ 0 with hT
  have haT : a ∈ T := 𝒶.mpr ⟨ha, hza⟩
  have hTs : T ⊆ s := 𝔃 _ _
  have hcard : T.card ≤ s.card := 𝔯 hTs
  have hTpos : 1 ≤ T.card := 𝕉.mpr ⟨a, haT⟩
  -- the elementary symmetric function of degree `T.card` is the product over `T`
  have hes : ∑ t ∈ s.powersetCard T.card, ∏ i ∈ t, z i = ∏ i ∈ T, z i := by
    refine 𝓭 T (fun t ht hne => ?_) fun h => ?_
    · obtain ⟨hts, htc⟩ := 𝔝.mp ht
      have : ¬ t ⊆ T := fun hsub => hne (Ċ hsub (by omega))
      obtain ⟨i, hit, hiT⟩ := 𝖜.mp this
      refine 𝖖 hit ?_
      by_contra hzi
      exact hiT (𝒶.mpr ⟨hts hit, hzi⟩)
    · exact absurd (𝔝.mpr ⟨hTs, rfl⟩) h
  have hmem := intpoly_aux_newton_esymm (𝕕 ℂ).range s z
    (fun m hm => by obtain ⟨k, hk⟩ := hint m hm; exact ⟨k, hk.symm⟩) T.card
  obtain ⟨q, hq⟩ := hmem
  rw [hes] at hq
  have hprod : ∏ i ∈ T, z i ≠ 0 :=
    𝓜.mpr fun i hi => (𝒶.mp hi).2
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, eq_intCast, zero_eq_mul, Nat.cast_eq_zero] at hq
    exact hq.elim (𝒸 _) hprod
  have h1 : (1 : ℝ) ≤ (T.card.factorial : ℝ) * ‖∏ i ∈ T, z i‖ := by
    have := congrArg norm hq
    simp only [eq_intCast, 𝒵, norm_mul, 𝒣] at this
    rw [← this]
    exact_mod_cast 𝓛 hq0
  have hb0 : (0 : ℝ) ≤ b := zero_le_one.trans hb
  have h2 : ‖∏ i ∈ T, z i‖ ≤ ‖z a‖ * b ^ (s.card - 1) := by
    rw [← 𝓨 T z haT, norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ∏ i ∈ T.erase a, ‖z i‖ ≤ ∏ _i ∈ T.erase a, b := 𝒰 (fun i _ => norm_nonneg _) fun i hi =>
            hz i (hTs (𝒿 hi))
      _ = b ^ (T.card - 1) := by rw [𝓈, 𝔙 haT]
      _ ≤ b ^ (s.card - 1) := pow_le_pow_right₀ hb (by omega)
  have hfact : (T.card.factorial : ℝ) ≤ (s.card.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le hcard
  have hpos : (0 : ℝ) < (s.card.factorial : ℝ) * b ^ (s.card - 1) :=
    mul_pos (by exact_mod_cast 𝓙 _) (pow_pos (zero_lt_one.trans_le hb) _)
  rw [inv_le_iff_one_le_mul₀ hpos]
  calc (1 : ℝ) ≤ (T.card.factorial : ℝ) * ‖∏ i ∈ T, z i‖ := h1
    _ ≤ (s.card.factorial : ℝ) * (‖z a‖ * b ^ (s.card - 1)) :=
        mul_le_mul hfact h2 (norm_nonneg _) (by positivity)
    _ = ‖z a‖ * ((s.card.factorial : ℝ) * b ^ (s.card - 1)) := by ring

-- HOL Light: Baker/intpoly.ml, INTPOLY_CARTESIAN_SUM_INTEGER.
theorem intpoly_cartesian_sum_integer {V : Finset ℕ} {n : ℕ → ℕ} {b : ℝ} {g : (ℕ → ℂ) → ℂ}
    (d : ℕ → ℕ) (rho : ℕ → ℕ → ℂ) (hg : intpoly V n b g)
    (hrho : ∀ r m, r ∈ V → ∃ k : ℤ, ∑ i ∈ 𝒜 1 (d r), rho r i ^ m = (k : ℂ)) :
    ∃ k : ℤ, ∑ t ∈ cartesianProduct V fun r => 𝒜 1 (d r), g (fun r => rho r (t r)) =
      (k : ℂ) := by
  obtain ⟨s, c, e, -, -, hgx⟩ := hg
  suffices h : ∑ t ∈ cartesianProduct V fun r => 𝒜 1 (d r), g (fun r => rho r (t r)) ∈
      (𝕕 ℂ).range by
    obtain ⟨k, hk⟩ := h
    exact ⟨k, hk.symm⟩
  simp only [hgx]
  rw [𝓻]
  refine Subring.sum_mem _ fun k _ => ?_
  rw [← 𝒨,
    vsum_cproduct_cartesian_product V (fun r => 𝒜 1 (d r)) (fun r i => rho r i ^ e k r)]
  refine Subring.mul_mem _ ⟨c k, rfl⟩ (Subring.prod_mem _ fun r hr => ?_)
  obtain ⟨q, hq⟩ := hrho r (e k r) hr
  exact ⟨q, hq.symm⟩

-- HOL Light: Baker/intpoly.ml, INTPOLY_LIOUVILLE_MONIC.
theorem intpoly_liouville_monic {V : Finset ℕ} {n : ℕ → ℕ} {b : ℝ} {g : (ℕ → ℂ) → ℂ}
    (d : ℕ → ℕ) (rho : ℕ → ℕ → ℂ) (t0 : ℕ → ℕ) (m : ℕ → ℝ) (hg : intpoly V n b g)
    (hrho : ∀ r k, r ∈ V → ∃ q : ℤ, ∑ i ∈ 𝒜 1 (d r), rho r i ^ k = (q : ℂ))
    (hnorm : ∀ r ∈ V, ∀ i ∈ 𝒜 1 (d r), ‖rho r i‖ ≤ m r)
    (hm : ∀ r ∈ V, 1 ≤ m r)
    (ht0 : t0 ∈ cartesianProduct V fun r => 𝒜 1 (d r))
    (hne : g (fun r => rho r (t0 r)) ≠ 0) :
    (((∏ r ∈ V, d r).factorial : ℝ) *
      max 1 (b * ∏ r ∈ V, m r ^ n r) ^ ((∏ r ∈ V, d r) - 1))⁻¹ ≤
      ‖g (fun r => rho r (t0 r))‖ := by
  have h := power_sums_integer_lower_bound (cartesianProduct V fun r => 𝒜 1 (d r))
    (fun t => g (fun r => rho r (t r))) t0 (max 1 (b * ∏ r ∈ V, m r ^ n r)) ht0 hne
    (le_max_left _ _) (fun t ht => le_max_of_le_right (intpoly_bound hg fun r hr =>
      ⟨hnorm r hr (t r) ((mem_cartesianProduct.mp ht).1 r hr), hm r hr⟩))
    (fun k _ => intpoly_cartesian_sum_integer d rho (intpoly_pow hg k) hrho)
  rwa [card_cartesian_product_numseg] at h

/-! ### The Liouville inequality (Baker/liouville_inequality.ml) -/

-- HOL Light: Baker/liouville_inequality.ml, INTEGER_POLY_ROOTS_SCALED.

-- HOL Light: Baker/liouville_inequality.ml, INTEGER_POLY_ROOT_BOUND.

-- HOL Light: Baker/liouville_inequality.ml, INTPOLY_SCALE.
theorem intpoly_scale {V : Finset ℕ} {n : ℕ → ℕ} {b : ℝ} {g : (ℕ → ℂ) → ℂ} (a : ℕ → ℤ)
    (hg : intpoly V n b g) (ha : ∀ r ∈ V, a r ≠ 0) :
    intpoly V n (b * ∏ r ∈ V, |(a r : ℝ)| ^ n r)
      (fun y => (∏ r ∈ V, (a r : ℂ) ^ n r) * g (fun r => y r / (a r : ℂ))) := by
  obtain ⟨s, c, e, he, hc, hgx⟩ := hg
  refine ⟨s, fun k => c k * ∏ r ∈ V, a r ^ (n r - e k r), e, he, ?_, fun y => ?_⟩
  · calc ∑ k ∈ s, |((c k * ∏ r ∈ V, a r ^ (n r - e k r) : ℤ) : ℝ)|
        ≤ ∑ k ∈ s, |(c k : ℝ)| * ∏ r ∈ V, |(a r : ℝ)| ^ n r := by
          refine 𝒹 fun k hk => ?_
          rw [𝓆, abs_mul, 𝔉, 𝕊]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          refine 𝒰 (fun r _ => abs_nonneg _) fun r hr => ?_
          rw [𝔏, abs_pow]
          exact pow_le_pow_right₀ (by exact_mod_cast 𝓛 (ha r hr)) (𝕩 _ _)
      _ = (∑ k ∈ s, |(c k : ℝ)|) * ∏ r ∈ V, |(a r : ℝ)| ^ n r := by rw [𝓅]
      _ ≤ b * ∏ r ∈ V, |(a r : ℝ)| ^ n r :=
          mul_le_mul_of_nonneg_right hc (𝓃 fun r _ => pow_nonneg (abs_nonneg _) _)
  · change (∏ r ∈ V, (a r : ℂ) ^ n r) * g (fun r => y r / (a r : ℂ)) = _
    rw [hgx, 𝒨]
    refine 𝒢 rfl fun k hk => ?_
    rw [𝓆, 𝔉, mul_left_comm, mul_assoc, ← 𝒷,
      ← 𝒷]
    congr 1
    refine 𝒩 rfl fun r hr => ?_
    have har : (a r : ℂ) ≠ 0 := 𝓁.mpr (ha r hr)
    have hsplit : (a r : ℂ) ^ n r = (a r : ℂ) ^ (n r - e k r) * (a r : ℂ) ^ e k r := by
      rw [← pow_add, 𝓀 (he k hk r hr)]
    rw [hsplit, div_pow, 𝔏]
    field_simp

-- HOL Light: Baker/liouville_inequality.ml, LIOUVILLE_INEQ_LEMMA.

section
open Finset
/-- The cyclic conjugates of a root of an integer have integral power sums. -/
theorem radical_power_sums {k : ℕ} {z ζ : ℂ} {a : ℤ}
    (primitive : IsPrimitiveRoot ζ k) (root : z ^ k = (a : ℂ)) (m : ℕ) :
    ∃ c : ℤ, (∑ i ∈ range k, (z * ζ ^ i) ^ m) = (c : ℂ) := by
  have factor : (∑ i ∈ range k, (z * ζ ^ i) ^ m) =
      z ^ m * ∑ i ∈ range k, (ζ ^ m) ^ i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [mul_pow, ← pow_mul, 𝔭 i m, pow_mul]
  rw [factor]
  by_cases divides : k ∣ m
  · obtain ⟨e, rfl⟩ := divides
    have hone := (primitive.pow_eq_one_iff_dvd (k * e)).2 ⟨e, rfl⟩
    refine ⟨a ^ e * k, ?_⟩
    simp [hone, pow_mul z, root, sum_const, nsmul_eq_mul]
  · have hne : ζ ^ m - 1 ≠ 0 := sub_ne_zero.mpr fun one =>
      divides ((primitive.pow_eq_one_iff_dvd m).mp one)
    have hzero : (∑ i ∈ range k, (ζ ^ m) ^ i) = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_right hne
      rw [geom_sum_mul, ← pow_mul, 𝔭 m k, pow_mul, primitive.pow_eq_one, one_pow,
        sub_self]
    exact ⟨0, by simp [hzero]⟩

/-- Scaling a root of the rational (a/b) by (b) gives a root of an integer.
Its conjugates can be listed explicitly using roots of unity. -/
theorem integral_radical_conjugates {k : ℕ} {z : ℂ} (a b : ℤ)
    (hk : 0 < k) (hb : b ≠ 0) (root : z ^ k = (a : ℂ) / b) :
    ∃ ρ : ℕ → ℂ, ρ 1 = (b : ℂ) * z ∧
      (∀ i ∈ Icc 1 k, ‖ρ i‖ = ‖(b : ℂ) * z‖) ∧
      ∀ m : ℕ, ∃ c : ℤ, (∑ i ∈ Icc 1 k, ρ i ^ m) = (c : ℂ) := by
  let ζ := 𝒥 (2 * Real.pi * 𝓧 / k)
  have primitive : IsPrimitiveRoot ζ k := 𝕸 _ hk.ne'
  let w := (b : ℂ) * z
  have integral : w ^ k = ((b ^ (k - 1) * a : ℤ) : ℂ) := by
    dsimp only [w]
    rw [mul_pow, root]
    conv_lhs => lhs; rw [show k = k - 1 + 1 by omega, pow_succ]
    push_cast
    field_simp [𝓁.mpr hb]
  refine ⟨fun i => w * ζ ^ (i - 1), by simp [w], fun i _ => ?_, fun m => ?_⟩
  · rw [norm_mul, norm_pow, primitive.norm'_eq_one hk.ne', one_pow, mul_one]
  · rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, 𝒴]
    simpa only [Nat.add_comm 1, 𝒴] using
      radical_power_sums primitive integral m

/-- Evaluation at bounded rational inputs with a common denominator cleared. -/
theorem intpoly_rational_scaled_value {V : Finset ℕ} {n : ℕ → ℕ} {B : ℝ}
    {g : (ℕ → ℂ) → ℂ} (a b : ℕ → ℤ) (H : ℕ → ℝ) (poly : intpoly V n B g)
    (data : ∀ r ∈ V, b r ≠ 0 ∧ |(a r : ℝ)| ≤ H r ∧ |(b r : ℝ)| ≤ H r) :
    ∃ c : ℤ, |(c : ℝ)| ≤ B * ∏ r ∈ V, H r ^ n r ∧
      (c : ℂ) = (∏ r ∈ V, (b r : ℂ) ^ n r) * g (fun r => (a r : ℂ) / b r) := by
  obtain ⟨s, c, e, degree, coefficients, evaluate⟩ := poly
  let term (j : ℕ) (r : ℕ) := a r ^ e j r * b r ^ (n r - e j r)
  let C := ∑ j ∈ s, c j * ∏ r ∈ V, term j r
  refine ⟨C, ?_, ?_⟩
  · have terms (j : ℕ) (hj : j ∈ s) (r : ℕ) (hr : r ∈ V) :
        |(term j r : ℝ)| ≤ H r ^ n r := by
      obtain ⟨_, ha, hb⟩ := data r hr
      dsimp [term]
      simp only [𝓆, 𝔏, abs_mul, abs_pow]
      have heightNonneg : 0 ≤ H r := (abs_nonneg _).trans ha
      calc
        _ ≤ H r ^ e j r * H r ^ (n r - e j r) :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha _)
            (pow_le_pow_left₀ (abs_nonneg _) hb _) (by positivity) (by positivity)
        _ = _ := by rw [← pow_add, 𝕌 (degree j hj r hr)]
    have Pnonneg : 0 ≤ ∏ r ∈ V, H r ^ n r := prod_nonneg fun r hr =>
      pow_nonneg ((abs_nonneg _).trans (data r hr).2.1) _
    simp only [C, 𝕢]
    calc
      |∑ j ∈ s, ((c j * ∏ r ∈ V, term j r : ℤ) : ℝ)| ≤
          ∑ j ∈ s, |((c j * ∏ r ∈ V, term j r : ℤ) : ℝ)| := ĕ _ _
      _ ≤ ∑ j ∈ s, |(c j : ℝ)| * ∏ r ∈ V, H r ^ n r := by
        refine sum_le_sum fun j hj => ?_
        simp only [𝓆, 𝔉, abs_mul, 𝕊]
        exact mul_le_mul_of_nonneg_left
          (prod_le_prod (fun r _ => abs_nonneg _) fun r hr => terms j hj r hr) (abs_nonneg _)
      _ ≤ B * ∏ r ∈ V, H r ^ n r := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right coefficients Pnonneg
  · simp only [C, 𝕢, 𝓆, 𝔉]
    rw [evaluate, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [mul_left_comm, ← prod_mul_distrib]
    congr 1
    exact prod_congr rfl fun r hr => by
      simp only [term, 𝓆, 𝔏, div_pow]
      have splitPower : (b r : ℂ) ^ n r =
          (b r : ℂ) ^ e j r * (b r : ℂ) ^ (n r - e j r) := by
        rw [← pow_add, 𝕌 (degree j hj r hr)]
      rw [splitPower]
      field_simp [𝓁.mpr (data r hr).1]

/-- For rational inputs, clearing denominators gives a lower bound directly in `ℤ`. -/
theorem intpoly_rational_lower_bound {V : Finset ℕ} {n : ℕ → ℕ} {bound : ℝ}
    {g : (ℕ → ℂ) → ℂ} (p q : ℕ → ℤ) (poly : intpoly V n bound g)
    (denoms : ∀ r ∈ V, q r ≠ 0)
    (nonzero : g (fun r => (p r : ℂ) / q r) ≠ 0) :
    (∏ r ∈ V, |(q r : ℝ)| ^ n r)⁻¹ ≤ ‖g (fun r => (p r : ℂ) / q r)‖ := by
  let normDenom := ∏ r ∈ V, |(q r : ℝ)| ^ n r
  let clear := ∏ r ∈ V, (q r : ℂ) ^ n r
  let value := g (fun r => (p r : ℂ) / q r)
  obtain ⟨integer, -, h⟩ := intpoly_rational_scaled_value p q
    (fun r => max |(p r : ℝ)| |(q r : ℝ)|) poly (fun r hr => ⟨denoms r hr, le_max_left .., le_max_right ..⟩)
  change (integer : ℂ) = clear * value at h
  have clear_ne : clear ≠ 0 :=
    prod_ne_zero_iff.mpr fun r hr => pow_ne_zero _ (𝓁.mpr (denoms r hr))
  have integer_ne : integer ≠ 0 := by
    intro zero
    have product_ne := mul_ne_zero clear_ne nonzero
    exact product_ne (by simpa [zero] using h)
  have norm_clear : ‖clear‖ = normDenom := by
    simp [clear, normDenom, norm_prod, norm_pow, 𝒵]
  have positive : 0 < normDenom := norm_clear ▸ norm_pos_iff.mpr clear_ne
  rw [inv_le_iff_one_le_mul₀ positive, mul_comm, ← norm_clear, ← norm_mul, ← h, 𝒵]
  exact_mod_cast 𝓛 integer_ne

private theorem norm_scaled_radical_le {k : ℕ} {z : ℂ} {a b : ℤ} {H : ℝ}
    (hk : 0 < k) (hb : b ≠ 0) (haH : |(a : ℝ)| ≤ H) (hbH : |(b : ℝ)| ≤ H)
    (root : z ^ k = (a : ℂ) / b) : ‖(b : ℂ) * z‖ ≤ H := by
  have Hnonneg := (abs_nonneg (a : ℝ)).trans haH
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) Hnonneg hk.ne').mp
  calc
    ‖(b : ℂ) * z‖ ^ k = ‖(b : ℂ) ^ (k - 1) * a‖ := by
      rw [← norm_pow, mul_pow, root]
      conv_lhs => arg 1; lhs; rw [show k = k - 1 + 1 by omega, pow_succ]
      congr 1
      field_simp [𝓁.mpr hb]
    _ = |(b : ℝ)| ^ (k - 1) * |(a : ℝ)| := by rw [norm_mul, norm_pow, 𝒵, 𝒵]
    _ ≤ H ^ (k - 1) * H :=
      mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hbH _) haH (abs_nonneg _) (by positivity)
    _ = H ^ k := by rw [← pow_succ, 𝓀 hk]

/-- Liouville's inequality at roots of rational numbers, with explicit cyclic conjugates. -/
theorem intpoly_radical_liouville {V : Finset ℕ} {n : ℕ → ℕ} {B : ℝ}
    {g : (ℕ → ℂ) → ℂ} {k : ℕ} {θ : ℕ → ℂ} {a b : ℕ → ℤ} {H : ℕ → ℝ}
    (hk : 0 < k) (poly : intpoly V n B g)
    (data : ∀ r ∈ V, |(a r : ℝ)| ≤ H r ∧ |(b r : ℝ)| ≤ H r ∧ b r ≠ 0 ∧
      θ r ^ k = (a r : ℂ) / b r) (ne : g θ ≠ 0) :
    let D := ∏ _r ∈ V, k
    let P := ∏ r ∈ V, H r ^ n r
    (((D.factorial : ℝ) * max 1 (B * P * P) ^ (D - 1)) * P)⁻¹ ≤ ‖g θ‖ := by
  classical
  intro D P
  have denom (r : ℕ) (hr : r ∈ V) : b r ≠ 0 := (data r hr).2.2.1
  have cap (r : ℕ) (hr : r ∈ V) : 1 ≤ H r :=
    (by exact_mod_cast 𝓛 (denom r hr) : (1 : ℝ) ≤ |(b r : ℝ)|).trans (data r hr).2.1
  have existsFamily (r : ℕ) : ∃ ρ : ℕ → ℂ, r ∈ V →
      ρ 1 = (b r : ℂ) * θ r ∧ (∀ i ∈ Icc 1 k, ‖ρ i‖ ≤ H r) ∧
        ∀ m, ∃ c : ℤ, (∑ i ∈ Icc 1 k, ρ i ^ m) = (c : ℂ) := by
    by_cases hr : r ∈ V
    · obtain ⟨ρ, atOne, bounded, powers⟩ :=
        integral_radical_conjugates (b := b r) (z := θ r) (a r) hk
          (denom r hr) (data r hr).2.2.2
      exact ⟨ρ, fun _ => ⟨atOne, fun i hi => (bounded i hi).le.trans
        (norm_scaled_radical_le hk (denom r hr) (data r hr).1
          (data r hr).2.1 (data r hr).2.2.2), powers⟩⟩
    · exact ⟨fun _ => 0, fun inside => (hr inside).elim⟩
  choose ρ family using existsFamily
  let t := fun r => if r ∈ V then 1 else default
  have t_mem : t ∈ cartesianProduct V (fun _ => Icc 1 k) :=
    restriction_mem_cartesianProduct fun _ _ => mem_Icc.mpr ⟨le_rfl, hk⟩
  let Q := ∏ r ∈ V, |(b r : ℝ)| ^ n r
  let Z := ∏ r ∈ V, (b r : ℂ) ^ n r
  have value : g (fun r => ρ r (t r) / (b r : ℂ)) = g θ := by
    apply intpoly_eq_on poly
    intro r hr
    rw [show t r = 1 by simp [t, hr], (family r hr).1]
    exact mul_div_cancel_left₀ _ (𝓁.mpr (denom r hr))
  have Zne : Z ≠ 0 := prod_ne_zero_iff.mpr fun r hr =>
    pow_ne_zero _ (𝓁.mpr (denom r hr))
  have lower := intpoly_liouville_monic (fun _ => k) ρ t H
    (intpoly_scale b poly denom) (fun r m hr => (family r hr).2.2 m)
    (fun r hr => (family r hr).2.1) cap t_mem
    (by change Z * g _ ≠ 0; rw [value]; exact mul_ne_zero Zne ne)
  change (((D.factorial : ℝ) * max 1 (B * Q * P) ^ (D - 1))⁻¹) ≤
    ‖Z * g (fun r => ρ r (t r) / (b r : ℂ))‖ at lower
  have Znorm : ‖Z‖ = Q := by simp [Z, Q, norm_prod, norm_pow, 𝒵]
  rw [value, norm_mul, Znorm] at lower
  have Qpos : 0 < Q := Znorm ▸ norm_pos_iff.mpr Zne
  have Qle : Q ≤ P := prod_le_prod (fun r _ => pow_nonneg (abs_nonneg _) _)
    fun r hr => pow_le_pow_left₀ (abs_nonneg _) (data r hr).2.1 _
  have Bnonneg := intpoly_bound_pos poly
  have Ppos := Qpos.trans_le Qle
  have factor : max 1 (B * Q * P) ^ (D - 1) ≤ max 1 (B * P * P) ^ (D - 1) := by
    gcongr
  have factPos : (0 : ℝ) < D.factorial := by exact_mod_cast 𝓙 _
  rw [inv_le_iff_one_le_mul₀ (mul_pos factPos (pow_pos (by positivity) _))] at lower
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  calc
    1 ≤ Q * ‖g θ‖ * ((D.factorial : ℝ) * max 1 (B * Q * P) ^ (D - 1)) := lower
    _ ≤ P * ‖g θ‖ * ((D.factorial : ℝ) * max 1 (B * P * P) ^ (D - 1)) := by gcongr
    _ = ‖g θ‖ * ((D.factorial : ℝ) * max 1 (B * P * P) ^ (D - 1) * P) := by ring

theorem linear_root_as_fraction {z : ℂ} {a : ℕ → ℤ} {d : ℕ}
    (linear : d = 1) (denom_ne : a d ≠ 0)
    (root : ∑ j ∈ range (d + 1), (a j : ℂ) * z ^ j = 0) :
    z = ((-a 0 : ℤ) : ℂ) / a 1 := by
  subst d
  norm_num [sum_range_succ] at root
  apply (eq_div_iff (𝓁.mpr denom_ne)).mpr
  push_cast
  linear_combination root

/-- The original Liouville bound on a family of linear input polynomials
follows by clearing denominators. -/
theorem intpoly_liouville_linear {V : Finset ℕ} {n : ℕ → ℕ} {b : ℝ} {g : (ℕ → ℂ) → ℂ}
    (theta : ℕ → ℂ) (a : ℕ → ℕ → ℤ) (d : ℕ → ℕ) (h : ℕ → ℝ)
    (hg : intpoly V n b g)
    (ha : ∀ r ∈ V, (∀ j, |(a r j : ℝ)| ≤ h r) ∧ a r (d r) ≠ 0 ∧
      ∑ j ∈ 𝒠 (d r + 1), (a r j : ℂ) * theta r ^ j = 0)
    (hne : g theta ≠ 0) (linear : ∀ r ∈ V, d r = 1) :
    (((∏ r ∈ V, d r).factorial : ℝ) *
      (max 1 (b * ((∏ r ∈ V, h r ^ n r) *
          ∏ r ∈ V, (h r * (1 + (d r : ℝ) * h r)) ^ n r)) ^ ((∏ r ∈ V, d r) - 1) *
        ∏ r ∈ V, h r ^ n r))⁻¹ ≤ ‖g theta‖ := by
  have den (r : ℕ) (hr : r ∈ V) : a r 1 ≠ 0 := linear r hr ▸ (ha r hr).2.1
  have agree : g (fun r => ((-a r 0 : ℤ) : ℂ) / a r 1) = g theta :=
    intpoly_eq_on hg fun r hr => (linear_root_as_fraction (linear r hr) (ha r hr).2.1 (ha r hr).2.2).symm
  have rational := intpoly_rational_lower_bound (fun r => -a r 0) (fun r => a r 1)
    hg den (by rwa [agree])
  rw [agree] at rational
  have degrees : (∏ r ∈ V, d r) = 1 := prod_eq_one linear
  simp only [degrees, Nat.factorial_one, 𝔎, Nat.sub_self, pow_zero, one_mul]
  apply le_trans (inv_anti₀ ?_ ?_) rational
  · exact prod_pos fun r hr => pow_pos (abs_pos.mpr (𝓁.mpr (den r hr))) _
  · exact prod_le_prod (fun r _ => pow_nonneg (abs_nonneg _) _)
      fun r hr => pow_le_pow_left₀ (abs_nonneg _) ((ha r hr).1 1) _

end
end RiemannMasullo.Baker

end

-- Auxiliary
section

/-! # The auxiliary function of Baker in single-variable form

Ported from HOL Light, Baker/auxiliary.ml (jrh13/hol-light, commit 1a0c0e6), with
`CARD_BAKER_INDEX` from Baker/aux_arith.ml.

For a multi-index `m = (m 0, …, m (n - 1))` the auxiliary function is
`F_m(z) = ∑_λ p(λ) D^(m 0) G_λ(z) ∏_{r=1}^{n-1} (γ_r lg_r)^(m r) exp(z ∑_{r=1}^{n-1} γ_r lg_r)`,
with `λ = (a, b, mu)`, `a < h`, `b ≤ L`, `mu r ≤ L` for `1 ≤ r ≤ n`, `γ_r = mu r + mu n * beta r`
and `G_λ(w) = feldmanBasis h a b w * exp(mu n * beta 0 * w)`.

Products and sums are bracketed as HOL Light parses them (to the right). -/

namespace RiemannMasullo.Baker

/-! ### Definitions -/

/-- HOL Light: Baker/auxiliary.ml, baker_index. The index set of the auxiliary function: the
triples `(a, b, mu)` with `a < h`, `b ≤ L` and `mu` in the cartesian product of `n` copies of
`0..L` (indexed by `1..n`, and `0` outside `1..n`). -/
def bakerIndex (h L n : ℕ) : Finset (ℕ × ℕ × (ℕ → ℕ)) := 𝒠 h ×ˢ
    (𝒠 (L + 1) ×ˢ cartesianProduct (𝒜 1 n) (fun _ => 𝒠 (L + 1)))

/-- HOL Light: Baker/auxiliary.ml, baker_gamma. The number `γ_r = mu r + mu n * beta r`. -/
noncomputable def bakerGamma (n : ℕ) (beta : ℕ → ℂ) (mu : ℕ → ℕ) (r : ℕ) : ℂ :=
  (mu r : ℂ) + (mu n : ℂ) * beta r

/-- HOL Light: Baker/auxiliary.ml, baker_term. The term of the auxiliary function belonging to
the index `x = (a, b, mu)`.

Deviation: HOL defines it by pattern matching on the triple `(a, b, mu)`; here it is a function
of `x` with `a = x.1`, `b = x.2.1`, `mu = x.2.2`. The coefficient family `p` is integer-valued
(HOL: real-valued, and an integer in every use). -/
noncomputable def bakerTerm (n h : ℕ) (p : ℕ × ℕ × (ℕ → ℕ) → ℤ) (beta lg : ℕ → ℂ) (m : ℕ → ℕ)
    (x : ℕ × ℕ × (ℕ → ℕ)) (z : ℂ) : ℂ :=
  ((p x : ℤ) : ℂ) *
    (iteratedDeriv (m 0)
        (fun w => feldmanBasis h x.1 x.2.1 w * 𝒥 (((x.2.2 n : ℂ) * beta 0) * w)) z *
      ((∏ r ∈ 𝒜 1 (n - 1), (bakerGamma n beta x.2.2 r * lg r) ^ m r) * 𝒥 (z * ∑ r ∈ 𝒜 1 (n - 1), bakerGamma n beta x.2.2 r * lg r)))

/-- HOL Light: Baker/auxiliary.ml, baker_aux. The auxiliary function `F_m` of Baker as a function
of one variable. -/
noncomputable def bakerAux (n h L : ℕ) (p : ℕ × ℕ × (ℕ → ℕ) → ℤ) (beta lg : ℕ → ℂ) (m : ℕ → ℕ)
    (z : ℂ) : ℂ :=
  ∑ x ∈ bakerIndex h L n, bakerTerm n h p beta lg m x z

/-- HOL Light: Baker/auxiliary.ml, baker_omega. The exponent
`mu n * beta 0 + ∑_{r=1}^{n-1} γ_r lg_r` of a term. -/
noncomputable def bakerOmega (n : ℕ) (beta lg : ℕ → ℂ) (mu : ℕ → ℕ) : ℂ :=
  (mu n : ℂ) * beta 0 + ∑ r ∈ 𝒜 1 (n - 1), bakerGamma n beta mu r * lg r

/-- HOL Light: Baker/auxiliary.ml, baker_algterm. The term of the algebraic counterpart of the
auxiliary function: the true logarithm `lg n` in the exponent, and no factor `∏ lg r ^ m r`.

Deviation: a function of `x` with `a = x.1`, `b = x.2.1`, `mu = x.2.2`, and `p` integer-valued,
as for `bakerTerm`. -/
noncomputable def bakerAlgterm (n h : ℕ) (p : ℕ × ℕ × (ℕ → ℕ) → ℤ) (beta lg : ℕ → ℂ) (m : ℕ → ℕ)
    (x : ℕ × ℕ × (ℕ → ℕ)) (z : ℂ) : ℂ :=
  ((p x : ℤ) : ℂ) *
    ((∑ j ∈ 𝒠 (m 0 + 1), ((m 0).choose j : ℂ) *
        (iteratedDeriv j (feldmanBasis h x.1 x.2.1) z * ((x.2.2 n : ℂ) * beta 0) ^ (m 0 - j))) *
      ((∏ r ∈ 𝒜 1 (n - 1), bakerGamma n beta x.2.2 r ^ m r) * 𝒥 (z * ∑ r ∈ 𝒜 1 n, (x.2.2 r : ℂ) * lg r)))

/-- HOL Light: Baker/auxiliary.ml, baker_alg. The algebraic counterpart of the auxiliary
function. -/
noncomputable def bakerAlg (n h L : ℕ) (p : ℕ × ℕ × (ℕ → ℕ) → ℤ) (beta lg : ℕ → ℂ) (m : ℕ → ℕ)
    (z : ℂ) : ℂ :=
  ∑ x ∈ bakerIndex h L n, bakerAlgterm n h p beta lg m x z

/-! ### The index set -/

/-- Membership in `bakerIndex` (HOL Light unfolds `baker_index`, `IN_CROSS` and
`cartesian_product` for this). -/
theorem mem_bakerIndex {h L n a b : ℕ} {mu : ℕ → ℕ} :
    (a, b, mu) ∈ bakerIndex h L n ↔
      a < h ∧ b ≤ L ∧ (∀ r ∈ 𝒜 1 n, mu r ≤ L) ∧ ∀ r, r ∉ 𝒜 1 n → mu r = 0 := by
  simp only [bakerIndex, 𝓄, 𝒱, mem_cartesianProduct, 𝓉, Nat.default_eq_zero]

-- HOL Light: Baker/aux_arith.ml, CARD_BAKER_INDEX.
theorem card_baker_index (h L n : ℕ) :
    (bakerIndex h L n).card = h * ((L + 1) * (L + 1) ^ n) := by
  simp [bakerIndex, card_cartesian_product]

/-! ### The derivative relation -/

-- HOL Light: Baker/auxiliary.ml, CPRODUCT_POW_INCREMENT.
theorem cproduct_pow_increment (s : Finset ℕ) (x : ℕ → ℂ) (m : ℕ → ℕ) (i : ℕ) (hi : i ∈ s) :
    ∏ r ∈ s, x r ^ (if r = i then m r + 1 else m r) = x i * ∏ r ∈ s, x r ^ m r := by
  have h1 : ∏ r ∈ s.erase i, x r ^ (if r = i then m r + 1 else m r) =
      ∏ r ∈ s.erase i, x r ^ m r := 𝒩 rfl fun r hr => by rw [if_neg (𝓓 hr)]
  rw [← 𝓨 s _ hi, ← 𝓨 s (fun r => x r ^ m r) hi, h1]
  simp only [↓reduceIte]
  ring

private theorem auxiliary_differentiable_feldmanBasis (h a b : ℕ) :
    Differentiable ℂ (feldmanBasis h a b) :=
  differentiableOn_univ.mp (holomorphic_on_feldman_basis h a b 𝔚)

private theorem auxiliary_differentiable_baker_g (h a b : ℕ) (c : ℂ) :
    Differentiable ℂ (fun w => feldmanBasis h a b w * 𝒥 (c * w)) :=
  (auxiliary_differentiable_feldmanBasis h a b).mul
    ((differentiable_id.const_mul c).cexp)

private theorem auxiliary_hasDerivAt (c P s : ℂ) (G : ℂ → ℂ) (hG : Differentiable ℂ G) (k : ℕ)
    (z : ℂ) :
    HasDerivAt (fun z => c * (iteratedDeriv k G z * (P * 𝒥 (z * s))))
      (c * (iteratedDeriv (k + 1) G z * (P * 𝒥 (z * s))) +
        c * (iteratedDeriv k G z * ((s * P) * 𝒥 (z * s)))) z := by
  have hD : HasDerivAt (iteratedDeriv k G) (iteratedDeriv (k + 1) G z) z := by
    rw [iteratedDeriv_succ]
    exact ((ContDiff.differentiable_iteratedDeriv' k hG.contDiff) z).hasDerivAt
  have hE : HasDerivAt (fun y : ℂ => 𝒥 (y * s)) (𝒥 (z * s) * s) z := by
    simpa using ((hasDerivAt_id z).mul_const s).cexp
  exact ((hD.mul (hE.const_mul P)).const_mul c).congr_deriv (by ring)

-- HOL Light: Baker/auxiliary.ml, BAKER_TERM_HAS_DERIVATIVE.
theorem baker_term_has_derivative (n h : ℕ) (p : ℕ × ℕ × (ℕ → ℕ) → ℤ) (beta lg : ℕ → ℂ)
    (m : ℕ → ℕ) (a b : ℕ) (mu : ℕ → ℕ) (z : ℂ) :
    HasDerivAt (fun z => bakerTerm n h p beta lg m (a, b, mu) z)
      (bakerTerm n h p beta lg (fun r => if r = 0 then m r + 1 else m r) (a, b, mu) z +
        ∑ i ∈ 𝒜 1 (n - 1),
          bakerTerm n h p beta lg (fun r => if r = i then m r + 1 else m r) (a, b, mu) z) z := by
  have key := auxiliary_hasDerivAt ((p (a, b, mu) : ℤ) : ℂ)
    (∏ r ∈ 𝒜 1 (n - 1), (bakerGamma n beta mu r * lg r) ^ m r)
    (∑ r ∈ 𝒜 1 (n - 1), bakerGamma n beta mu r * lg r)
    (fun w => feldmanBasis h a b w * 𝒥 (((mu n : ℂ) * beta 0) * w))
    (auxiliary_differentiable_baker_g h a b _) (m 0) z
  refine HasDerivAt.congr_deriv key ?_
  have hP0 : ∀ r ∈ 𝒜 1 (n - 1),
      (bakerGamma n beta mu r * lg r) ^ (if r = 0 then m r + 1 else m r) =
        (bakerGamma n beta mu r * lg r) ^ m r := fun r hr => by
    rw [if_neg (by have := 𝒤.mp hr; omega)]
  have hsum : ∑ i ∈ 𝒜 1 (n - 1),
      bakerTerm n h p beta lg (fun r => if r = i then m r + 1 else m r) (a, b, mu) z =
      ∑ i ∈ 𝒜 1 (n - 1), ((p (a, b, mu) : ℤ) : ℂ) *
        (iteratedDeriv (m 0)
            (fun w => feldmanBasis h a b w * 𝒥 (((mu n : ℂ) * beta 0) * w)) z *
          (((bakerGamma n beta mu i * lg i) *
              ∏ r ∈ 𝒜 1 (n - 1), (bakerGamma n beta mu r * lg r) ^ m r) * 𝒥 (z * ∑ r ∈ 𝒜 1 (n - 1), bakerGamma n beta mu r * lg r))) := by
    refine 𝒢 rfl fun i hi => ?_
    have hi0 : ¬ 0 = i := by have := 𝒤.mp hi; omega
    simp only [bakerTerm, if_neg hi0]
    rw [cproduct_pow_increment _ (fun r => bakerGamma n beta mu r * lg r) m i hi]
  rw [hsum]
  simp only [bakerTerm, ↓reduceIte]
  rw [𝒩 rfl hP0]
  simp only [← 𝒨, ← 𝓅]

-- HOL Light: Baker/auxiliary.ml, BAKER_AUX_HAS_DERIVATIVE.
theorem baker_aux_has_derivative (n h L : ℕ) (p : ℕ × ℕ × (ℕ → ℕ) → ℤ) (beta lg : ℕ → ℂ)
    (m : ℕ → ℕ) (z : ℂ) (_hn : 1 ≤ n) :
    HasDerivAt (bakerAux n h L p beta lg m)
      (∑ i ∈ 𝒠 (n - 1 + 1),
        bakerAux n h L p beta lg (fun r => if r = i then m r + 1 else m r) z) z := by
  have hI : 𝔔 (0 + 1) (n - 1 + 1) = 𝒜 1 (n - 1) := by
    ext r
    simp only [𝔗, 𝒤]
    omega
  simp only [bakerAux]
  rw [𝓻]
  refine HasDerivAt.fun_sum fun x _ => ?_
  obtain ⟨a, b, mu⟩ := x
  rw [𝔆, 𝓫 (by omega), hI]
  exact baker_term_has_derivative n h p beta lg m a b mu z

-- HOL Light: Baker/auxiliary.ml, BAKER_AUX_HOLOMORPHIC.
theorem baker_aux_holomorphic (n h L : ℕ) (p : ℕ × ℕ × (ℕ → ℕ) → ℤ) (beta lg : ℕ → ℂ)
    (m : ℕ → ℕ) (s : Set ℂ) (hn : 1 ≤ n) :
    DifferentiableOn ℂ (bakerAux n h L p beta lg m) s := fun z _ =>
  (baker_aux_has_derivative n h L p beta lg m z hn).differentiableAt.differentiableWithinAt

-- HOL Light: Baker/auxiliary.ml, BAKER_AUX_DERIVATIVE.
theorem baker_aux_derivative (n h L : ℕ) (p : ℕ × ℕ × (ℕ → ℕ) → ℤ) (beta lg : ℕ → ℂ)
    (m : ℕ → ℕ) (hn : 1 ≤ n) :
    deriv (bakerAux n h L p beta lg m) = fun z => ∑ i ∈ 𝒠 (n - 1 + 1),
      bakerAux n h L p beta lg (fun r => if r = i then m r + 1 else m r) z :=
  funext fun z => (baker_aux_has_derivative n h L p beta lg m z hn).deriv

/-! ### Explicit form of the terms and the upper bound -/

-- HOL Light: Baker/auxiliary.ml, FACT_LE_POW.
theorem fact_le_pow (j m : ℕ) (hjm : j ≤ m) : j.factorial ≤ m ^ j :=
  (Nat.factorial_le_pow j).trans (𝓊 hjm j)

-- HOL Light: Baker/auxiliary.ml, SUM_BINOM_FACT_POW_LE.
private theorem auxiliary_sum_binom_fact_pow_le (m : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    ∑ j ∈ 𝒠 (m + 1), (m.choose j : ℝ) * j.factorial * x ^ (m - j) ≤
      ((m : ℝ) + x) ^ m := by
  rw [add_pow]
  refine 𝒹 fun j hj => ?_
  have hjm : j ≤ m := 𝓉.mp (𝒱.mp hj)
  have hf : (j.factorial : ℝ) ≤ (m : ℝ) ^ j := by exact_mod_cast fact_le_pow j m hjm
  calc (m.choose j : ℝ) * j.factorial * x ^ (m - j)
      ≤ (m.choose j : ℝ) * (m : ℝ) ^ j * x ^ (m - j) := by gcongr
    _ = (m : ℝ) ^ j * x ^ (m - j) * (m.choose j : ℝ) := by ring

-- HOL Light: Baker/auxiliary.ml, BAKER_TERM_EXPLICIT.
theorem baker_term_explicit (n h : ℕ) (p : ℕ × ℕ × (ℕ → ℕ) → ℤ) (beta lg : ℕ → ℂ) (m : ℕ → ℕ)
    (a b : ℕ) (mu : ℕ → ℕ) (z : ℂ) :
    bakerTerm n h p beta lg m (a, b, mu) z =
      ((p (a, b, mu) : ℤ) : ℂ) *
        ((∑ j ∈ 𝒠 (m 0 + 1), ((m 0).choose j : ℂ) *
            (iteratedDeriv j (feldmanBasis h a b) z * ((mu n : ℂ) * beta 0) ^ (m 0 - j))) *
          ((∏ r ∈ 𝒜 1 (n - 1), (bakerGamma n beta mu r * lg r) ^ m r) * 𝒥 (z * bakerOmega n beta lg mu))) := by
  have hB : ContDiffAt ℂ ((m 0 : ℕ) : WithTop ℕ∞) (feldmanBasis h a b) z :=
    (auxiliary_differentiable_feldmanBasis h a b).contDiff.contDiffAt
  have hE : ContDiffAt ℂ ((m 0 : ℕ) : WithTop ℕ∞)
      (fun w : ℂ => 𝒥 (((mu n : ℂ) * beta 0) * w)) z := by fun_prop
  simp only [bakerTerm, bakerOmega]
  rw [iteratedDeriv_fun_mul hB hE]
  simp only [iteratedDeriv_cexp_const_mul]
  have hS : ∑ j ∈ 𝒠 (m 0 + 1), ((m 0).choose j : ℂ) *
        iteratedDeriv j (feldmanBasis h a b) z *
        (((mu n : ℂ) * beta 0) ^ (m 0 - j) * 𝒥 (((mu n : ℂ) * beta 0) * z)) =
      (∑ j ∈ 𝒠 (m 0 + 1), ((m 0).choose j : ℂ) *
        (iteratedDeriv j (feldmanBasis h a b) z * ((mu n : ℂ) * beta 0) ^ (m 0 - j))) * 𝒥 (((mu n : ℂ) * beta 0) * z) := by
    rw [𝓅]
    exact 𝒢 rfl fun j _ => by ring
  rw [hS, mul_add z, 𝕅, mul_comm z ((mu n : ℂ) * beta 0)]
  ring

-- HOL Light: Baker/auxiliary.ml, BAKER_DPART_BOUND.
theorem baker_dpart_bound (h L a b m : ℕ) (z : ℂ) (N : ℕ) (c : ℂ) (X : ℝ)
    (hah : a < h) (hbL : b ≤ L) (hz : ‖z‖ + 1 ≤ N) (hc : ‖c‖ ≤ X) :
    ‖∑ j ∈ 𝒠 (m + 1), (m.choose j : ℂ) *
        (iteratedDeriv j (feldmanBasis h a b) z * c ^ (m - j))‖ ≤
      2 ^ ((L + 2) * (N + h)) * ((m : ℝ) + X) ^ m := by
  have hX : 0 ≤ X := (norm_nonneg c).trans hc
  have hD : ∀ j, ‖iteratedDeriv j (feldmanBasis h a b) z‖ ≤
      j.factorial * 2 ^ ((L + 2) * (N + h)) := by
    intro j
    have h1 := feldman_basis_deriv_bound_uniform h L a b j z N hah hbL hz
    rw [norm_div, 𝒣, div_le_iff₀ (by positivity)] at h1
    linarith
  calc ‖∑ j ∈ 𝒠 (m + 1), (m.choose j : ℂ) *
        (iteratedDeriv j (feldmanBasis h a b) z * c ^ (m - j))‖
      ≤ ∑ j ∈ 𝒠 (m + 1), (m.choose j : ℝ) *
          ((j.factorial * 2 ^ ((L + 2) * (N + h))) * X ^ (m - j)) := by
        refine norm_sum_le_of_le _ fun j _ => ?_
        rw [norm_mul, norm_mul, norm_pow, 𝒣]
        gcongr
        exact hD j
    _ = 2 ^ ((L + 2) * (N + h)) *
          ∑ j ∈ 𝒠 (m + 1), (m.choose j : ℝ) * j.factorial * X ^ (m - j) := by
        rw [𝒨]
        exact 𝒢 rfl fun j _ => by ring
    _ ≤ 2 ^ ((L + 2) * (N + h)) * ((m : ℝ) + X) ^ m := by
        gcongr
        exact auxiliary_sum_binom_fact_pow_le m X hX

-- HOL Light: Baker/auxiliary.ml, BAKER_GAMMA_BOUND.
theorem baker_gamma_bound (n : ℕ) (beta : ℕ → ℂ) (mu : ℕ → ℕ) (r L : ℕ)
    (hr : mu r ≤ L) (hn : mu n ≤ L) :
    ‖bakerGamma n beta mu r‖ ≤ L * (1 + ‖beta r‖) := by
  have h1 : (mu r : ℝ) ≤ L := by exact_mod_cast hr
  have h2 : (mu n : ℝ) ≤ L := by exact_mod_cast hn
  calc ‖bakerGamma n beta mu r‖ ≤ ‖(mu r : ℂ)‖ + ‖(mu n : ℂ) * beta r‖ := norm_add_le _ _
    _ = (mu r : ℝ) + (mu n : ℝ) * ‖beta r‖ := by
        rw [norm_mul, 𝒣, 𝒣]
    _ ≤ L + L * ‖beta r‖ := by gcongr
    _ = L * (1 + ‖beta r‖) := by ring

-- HOL Light: Baker/auxiliary.ml, BAKER_OMEGA_SPLIT.
theorem baker_omega_split (n : ℕ) (beta lg : ℕ → ℂ) (mu : ℕ → ℕ) (hn : 1 ≤ n) :
    bakerOmega n beta lg mu =
      ∑ r ∈ 𝒜 1 n, (mu r : ℂ) * lg r +
        (mu n : ℂ) * (beta 0 + ∑ r ∈ 𝒜 1 (n - 1), beta r * lg r - lg n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h1 : ∑ r ∈ 𝒜 1 k, ((mu r : ℂ) + (mu (k + 1) : ℂ) * beta r) * lg r =
      ∑ r ∈ 𝒜 1 k, (mu r : ℂ) * lg r +
        (mu (k + 1) : ℂ) * ∑ r ∈ 𝒜 1 k, beta r * lg r := by
    rw [𝒨, ← 𝓢]
    exact 𝒢 rfl fun r _ => by ring
  simp only [bakerOmega, bakerGamma, 𝒴]
  rw [h1, 𝖏 (by omega)]
  ring

-- HOL Light: Baker/auxiliary.ml, BAKER_OMEGA_BOUND_DELTA.
theorem baker_omega_bound_delta (n : ℕ) (beta lg : ℕ → ℂ) (mu : ℕ → ℕ) (L : ℕ)
    (hmu : ∀ r ∈ 𝒜 1 n, mu r ≤ L) (hn : 1 ≤ n) :
    ‖bakerOmega n beta lg mu‖ ≤
      L * (∑ r ∈ 𝒜 1 n, ‖lg r‖ +
        ‖beta 0 + ∑ r ∈ 𝒜 1 (n - 1), beta r * lg r - lg n‖) := by
  rw [baker_omega_split n beta lg mu hn, mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [𝒨]
    refine norm_sum_le_of_le _ fun r hr => ?_
    rw [norm_mul, 𝒣]
    gcongr
    exact hmu r hr
  · rw [norm_mul, 𝒣]
    gcongr
    exact hmu n (𝒤.mpr ⟨hn, le_rfl⟩)

-- HOL Light: Baker/auxiliary.ml, BAKER_TERM_BOUND.
theorem baker_term_bound (n h L : ℕ) (p : ℕ × ℕ × (ℕ → ℕ) → ℤ) (beta lg : ℕ → ℂ) (m : ℕ → ℕ)
    (a b : ℕ) (mu : ℕ → ℕ) (z : ℂ) (N : ℕ) (P : ℝ)
    (hn : 1 ≤ n) (hah : a < h) (hbL : b ≤ L) (hmu : ∀ r ∈ 𝒜 1 n, mu r ≤ L)
    (hp : |(p (a, b, mu) : ℝ)| ≤ P) (hz : ‖z‖ + 1 ≤ N) :
    ‖bakerTerm n h p beta lg m (a, b, mu) z‖ ≤
      P * (2 ^ ((L + 2) * (N + h)) *
        (((m 0 : ℝ) + L * ‖beta 0‖) ^ m 0 *
          ((∏ r ∈ 𝒜 1 (n - 1), (L * ((1 + ‖beta r‖) * ‖lg r‖)) ^ m r) * 𝒝 (N * (L * (∑ r ∈ 𝒜 1 n, ‖lg r‖ +
              ‖beta 0 + ∑ r ∈ 𝒜 1 (n - 1), beta r * lg r - lg n‖)))))) := by
  have hP : 0 ≤ P := (abs_nonneg _).trans hp
  have hmun : mu n ≤ L := hmu n (𝒤.mpr ⟨hn, le_rfl⟩)
  have hmun' : (mu n : ℝ) ≤ L := by exact_mod_cast hmun
  have hzN : ‖z‖ ≤ N := by linarith
  have h1 := baker_dpart_bound h L a b (m 0) z N ((mu n : ℂ) * beta 0) (L * ‖beta 0‖) hah hbL hz
    (by rw [norm_mul, 𝒣]; gcongr)
  have h2 : ∏ r ∈ 𝒜 1 (n - 1), ‖(bakerGamma n beta mu r * lg r) ^ m r‖ ≤
      ∏ r ∈ 𝒜 1 (n - 1), (L * ((1 + ‖beta r‖) * ‖lg r‖)) ^ m r := by
    refine 𝒰 (fun _ _ => norm_nonneg _) fun r hr => ?_
    have hg := baker_gamma_bound n beta mu r L
      (hmu r (by have := 𝒤.mp hr; exact 𝒤.mpr ⟨this.1, by omega⟩)) hmun
    rw [norm_pow, norm_mul, ← mul_assoc]
    gcongr
  have h3 : ‖𝒥 (z * bakerOmega n beta lg mu)‖ ≤ 𝒝 (N * (L * (∑ r ∈ 𝒜 1 n, ‖lg r‖ +
        ‖beta 0 + ∑ r ∈ 𝒜 1 (n - 1), beta r * lg r - lg n‖))) := by
    refine (𝓰 _).trans (𝒬.mpr ?_)
    rw [norm_mul]
    exact mul_le_mul hzN (baker_omega_bound_delta n beta lg mu L hmu hn) (norm_nonneg _)
      (𝒡 _)
  rw [baker_term_explicit, norm_mul, norm_mul, norm_mul, norm_prod, 𝒵]
  calc |(p (a, b, mu) : ℝ)| * (‖∑ j ∈ 𝒠 (m 0 + 1), ((m 0).choose j : ℂ) *
          (iteratedDeriv j (feldmanBasis h a b) z * ((mu n : ℂ) * beta 0) ^ (m 0 - j))‖ *
        ((∏ r ∈ 𝒜 1 (n - 1), ‖(bakerGamma n beta mu r * lg r) ^ m r‖) *
          ‖𝒥 (z * bakerOmega n beta lg mu)‖))
      ≤ P * ((2 ^ ((L + 2) * (N + h)) * ((m 0 : ℝ) + L * ‖beta 0‖) ^ m 0) *
          ((∏ r ∈ 𝒜 1 (n - 1), (L * ((1 + ‖beta r‖) * ‖lg r‖)) ^ m r) * 𝒝 (N * (L * (∑ r ∈ 𝒜 1 n, ‖lg r‖ +
              ‖beta 0 + ∑ r ∈ 𝒜 1 (n - 1), beta r * lg r - lg n‖))))) := by
        gcongr
    _ = _ := by ring

private theorem auxiliary_sum_bound {ι : Type*} (s : Finset ι) (f : ι → ℂ) (C : ℝ)
    (hf : ∀ x ∈ s, ‖f x‖ ≤ C) : ‖∑ x ∈ s, f x‖ ≤ s.card * C :=
  (norm_sum_le _ _).trans ((𝖉 _ _ _ hf).trans_eq (nsmul_eq_mul _ _))

-- HOL Light: Baker/auxiliary.ml, BAKER_AUX_BOUND.
theorem baker_aux_bound (n h L : ℕ) (p : ℕ × ℕ × (ℕ → ℕ) → ℤ) (beta lg : ℕ → ℂ) (m : ℕ → ℕ)
    (z : ℂ) (N : ℕ) (P : ℝ)
    (hn : 1 ≤ n) (hp : ∀ x ∈ bakerIndex h L n, |(p x : ℝ)| ≤ P) (hz : ‖z‖ + 1 ≤ N) :
    ‖bakerAux n h L p beta lg m z‖ ≤
      ((bakerIndex h L n).card : ℝ) *
        (P * (2 ^ ((L + 2) * (N + h)) *
          (((m 0 : ℝ) + L * ‖beta 0‖) ^ m 0 *
            ((∏ r ∈ 𝒜 1 (n - 1), (L * ((1 + ‖beta r‖) * ‖lg r‖)) ^ m r) * 𝒝 (N * (L * (∑ r ∈ 𝒜 1 n, ‖lg r‖ +
                ‖beta 0 + ∑ r ∈ 𝒜 1 (n - 1), beta r * lg r - lg n‖))))))) := by
  refine auxiliary_sum_bound _ _ _ fun x hx => ?_
  obtain ⟨a, b, mu⟩ := x
  obtain ⟨hah, hbL, hmu, -⟩ := mem_bakerIndex.mp hx
  exact baker_term_bound n h L p beta lg m a b mu z N P hn hah hbL hmu (hp _ hx) hz

/-! ### The algebraic counterpart -/

-- HOL Light: Baker/auxiliary.ml, NORM_CEXP_SUB_1_LE.
theorem norm_cexp_sub_1_le (z : ℂ) : ‖𝒥 z - 1‖ ≤ ‖z‖ * 𝒝 ‖z‖ := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := 𝒥)
    (f' := 𝒥) (s := Metric.closedBall (0 : ℂ) ‖z‖) (C := 𝒝 ‖z‖) (x := 0) (y := z)
    (fun w _ => (𝕹 w).hasDerivWithinAt)
    (fun w hw => (𝓰 w).trans
      (𝒬.mpr (by simpa using hw)))
    (convex_closedBall _ _) (by simp) (by simp)
  simpa [mul_comm] using h

-- HOL Light: Baker/auxiliary.ml, BAKER_TERM_ALGTERM.
theorem baker_term_algterm (n h : ℕ) (p : ℕ × ℕ × (ℕ → ℕ) → ℤ) (beta lg : ℕ → ℂ) (m : ℕ → ℕ)
    (a b : ℕ) (mu : ℕ → ℕ) (z : ℂ) (hn : 1 ≤ n) :
    bakerTerm n h p beta lg m (a, b, mu) z =
      (∏ r ∈ 𝒜 1 (n - 1), lg r ^ m r) *
        (bakerAlgterm n h p beta lg m (a, b, mu) z * 𝒥 (z * ((mu n : ℂ) *
            (beta 0 + ∑ r ∈ 𝒜 1 (n - 1), beta r * lg r - lg n)))) := by
  have hprod : ∏ r ∈ 𝒜 1 (n - 1), (bakerGamma n beta mu r * lg r) ^ m r =
      (∏ r ∈ 𝒜 1 (n - 1), bakerGamma n beta mu r ^ m r) *
        ∏ r ∈ 𝒜 1 (n - 1), lg r ^ m r := by
    rw [← 𝒷]
    exact 𝒩 rfl fun r _ => mul_pow _ _ _
  rw [baker_term_explicit, baker_omega_split n beta lg mu hn, hprod, mul_add z, 𝕅]
  simp only [bakerAlgterm]
  ring

-- HOL Light: Baker/auxiliary.ml, BAKER_ALGTERM_BOUND.
theorem baker_algterm_bound (n h L : ℕ) (p : ℕ × ℕ × (ℕ → ℕ) → ℤ) (beta lg : ℕ → ℂ) (m : ℕ → ℕ)
    (a b : ℕ) (mu : ℕ → ℕ) (z : ℂ) (N : ℕ) (P : ℝ)
    (hn : 1 ≤ n) (hah : a < h) (hbL : b ≤ L) (hmu : ∀ r ∈ 𝒜 1 n, mu r ≤ L)
    (hp : |(p (a, b, mu) : ℝ)| ≤ P) (hz : ‖z‖ + 1 ≤ N) :
    ‖bakerAlgterm n h p beta lg m (a, b, mu) z‖ ≤
      P * (2 ^ ((L + 2) * (N + h)) *
        (((m 0 : ℝ) + L * ‖beta 0‖) ^ m 0 *
          ((∏ r ∈ 𝒜 1 (n - 1), (L * (1 + ‖beta r‖)) ^ m r) * 𝒝 (N * (L * ∑ r ∈ 𝒜 1 n, ‖lg r‖))))) := by
  have hP : 0 ≤ P := (abs_nonneg _).trans hp
  have hmun : mu n ≤ L := hmu n (𝒤.mpr ⟨hn, le_rfl⟩)
  have hmun' : (mu n : ℝ) ≤ L := by exact_mod_cast hmun
  have hzN : ‖z‖ ≤ N := by linarith
  have h1 := baker_dpart_bound h L a b (m 0) z N ((mu n : ℂ) * beta 0) (L * ‖beta 0‖) hah hbL hz
    (by rw [norm_mul, 𝒣]; gcongr)
  have h2 : ∏ r ∈ 𝒜 1 (n - 1), ‖bakerGamma n beta mu r ^ m r‖ ≤
      ∏ r ∈ 𝒜 1 (n - 1), (L * (1 + ‖beta r‖)) ^ m r := by
    refine 𝒰 (fun _ _ => norm_nonneg _) fun r hr => ?_
    have hg := baker_gamma_bound n beta mu r L
      (hmu r (by have := 𝒤.mp hr; exact 𝒤.mpr ⟨this.1, by omega⟩)) hmun
    rw [norm_pow]
    gcongr
  have h3 : ‖𝒥 (z * ∑ r ∈ 𝒜 1 n, (mu r : ℂ) * lg r)‖ ≤ 𝒝 (N * (L * ∑ r ∈ 𝒜 1 n, ‖lg r‖)) := by
    refine (𝓰 _).trans (𝒬.mpr ?_)
    rw [norm_mul]
    refine mul_le_mul hzN ?_ (norm_nonneg _) (𝒡 _)
    rw [𝒨]
    refine norm_sum_le_of_le _ fun r hr => ?_
    rw [norm_mul, 𝒣]
    gcongr
    exact hmu r hr
  simp only [bakerAlgterm]
  rw [norm_mul, norm_mul, norm_mul, norm_prod, 𝒵]
  calc |(p (a, b, mu) : ℝ)| * (‖∑ j ∈ 𝒠 (m 0 + 1), ((m 0).choose j : ℂ) *
          (iteratedDeriv j (feldmanBasis h a b) z * ((mu n : ℂ) * beta 0) ^ (m 0 - j))‖ *
        ((∏ r ∈ 𝒜 1 (n - 1), ‖bakerGamma n beta mu r ^ m r‖) *
          ‖𝒥 (z * ∑ r ∈ 𝒜 1 n, (mu r : ℂ) * lg r)‖))
      ≤ P * ((2 ^ ((L + 2) * (N + h)) * ((m 0 : ℝ) + L * ‖beta 0‖) ^ m 0) *
          ((∏ r ∈ 𝒜 1 (n - 1), (L * (1 + ‖beta r‖)) ^ m r) * 𝒝 (N * (L * ∑ r ∈ 𝒜 1 n, ‖lg r‖)))) := by
        gcongr
    _ = _ := by ring

-- HOL Light: Baker/auxiliary.ml, BAKER_AUX_ALG_APPROX.
theorem baker_aux_alg_approx (n h L : ℕ) (p : ℕ × ℕ × (ℕ → ℕ) → ℤ) (beta lg : ℕ → ℂ)
    (m : ℕ → ℕ) (z : ℂ) (N : ℕ) (P : ℝ)
    (hn : 1 ≤ n) (hp : ∀ x ∈ bakerIndex h L n, |(p x : ℝ)| ≤ P) (hz : ‖z‖ + 1 ≤ N) :
    ‖bakerAux n h L p beta lg m z -
        (∏ r ∈ 𝒜 1 (n - 1), lg r ^ m r) * bakerAlg n h L p beta lg m z‖ ≤
      ((bakerIndex h L n).card : ℝ) *
        ((P * (2 ^ ((L + 2) * (N + h)) *
          (((m 0 : ℝ) + L * ‖beta 0‖) ^ m 0 *
            ((∏ r ∈ 𝒜 1 (n - 1), (L * ((1 + ‖beta r‖) * ‖lg r‖)) ^ m r) * 𝒝 (N * (L * ∑ r ∈ 𝒜 1 n, ‖lg r‖)))))) *
          (N * (L * (‖beta 0 + ∑ r ∈ 𝒜 1 (n - 1), beta r * lg r - lg n‖ * 𝒝 (N * (L *
              ‖beta 0 + ∑ r ∈ 𝒜 1 (n - 1), beta r * lg r - lg n‖)))))) := by
  simp only [bakerAux, bakerAlg]
  rw [𝒨, ← 𝓡]
  refine auxiliary_sum_bound _ _ _ fun x hx => ?_
  obtain ⟨a, b, mu⟩ := x
  obtain ⟨hah, hbL, hmu, -⟩ := mem_bakerIndex.mp hx
  have hmun : (mu n : ℝ) ≤ L := by
    exact_mod_cast hmu n (𝒤.mpr ⟨hn, le_rfl⟩)
  have hzN : ‖z‖ ≤ N := by linarith
  have hP : 0 ≤ P := (abs_nonneg _).trans (hp _ hx)
  rw [baker_term_algterm n h p beta lg m a b mu z hn]
  generalize beta 0 + ∑ r ∈ 𝒜 1 (n - 1), beta r * lg r - lg n = d
  have hA := baker_algterm_bound n h L p beta lg m a b mu z N P hn hah hbL hmu (hp _ hx) hz
  have hprod : ∏ r ∈ 𝒜 1 (n - 1), (L * ((1 + ‖beta r‖) * ‖lg r‖)) ^ m r =
      (∏ r ∈ 𝒜 1 (n - 1), (L * (1 + ‖beta r‖)) ^ m r) *
        ∏ r ∈ 𝒜 1 (n - 1), ‖lg r‖ ^ m r := by
    rw [← 𝒷]
    exact 𝒩 rfl fun r _ => by rw [← mul_pow, mul_assoc]
  have hw : ‖z * ((mu n : ℂ) * d)‖ ≤ N * (L * ‖d‖) := by
    rw [norm_mul, norm_mul, 𝒣]
    gcongr
  have hE : ‖𝒥 (z * ((mu n : ℂ) * d)) - 1‖ ≤
      N * (L * (‖d‖ * 𝒝 (N * (L * ‖d‖)))) :=
    calc ‖𝒥 (z * ((mu n : ℂ) * d)) - 1‖
        ≤ ‖z * ((mu n : ℂ) * d)‖ * 𝒝 ‖z * ((mu n : ℂ) * d)‖ := norm_cexp_sub_1_le _
      _ ≤ (N * (L * ‖d‖)) * 𝒝 (N * (L * ‖d‖)) := by gcongr
      _ = N * (L * (‖d‖ * 𝒝 (N * (L * ‖d‖)))) := by ring
  have hl : ‖∏ r ∈ 𝒜 1 (n - 1), lg r ^ m r‖ =
      ∏ r ∈ 𝒜 1 (n - 1), ‖lg r‖ ^ m r := by
    rw [norm_prod]
    exact 𝒩 rfl fun r _ => norm_pow _ _
  have hfac : (∏ r ∈ 𝒜 1 (n - 1), lg r ^ m r) *
        (bakerAlgterm n h p beta lg m (a, b, mu) z * 𝒥 (z * ((mu n : ℂ) * d))) -
      (∏ r ∈ 𝒜 1 (n - 1), lg r ^ m r) * bakerAlgterm n h p beta lg m (a, b, mu) z =
      ((∏ r ∈ 𝒜 1 (n - 1), lg r ^ m r) * bakerAlgterm n h p beta lg m (a, b, mu) z) *
        (𝒥 (z * ((mu n : ℂ) * d)) - 1) := by ring
  rw [hfac, norm_mul, norm_mul, hl, hprod]
  refine mul_le_mul ?_ hE (norm_nonneg _) (by positivity)
  calc (∏ r ∈ 𝒜 1 (n - 1), ‖lg r‖ ^ m r) * ‖bakerAlgterm n h p beta lg m (a, b, mu) z‖
      ≤ (∏ r ∈ 𝒜 1 (n - 1), ‖lg r‖ ^ m r) *
          (P * (2 ^ ((L + 2) * (N + h)) *
            (((m 0 : ℝ) + L * ‖beta 0‖) ^ m 0 *
              ((∏ r ∈ 𝒜 1 (n - 1), (L * (1 + ‖beta r‖)) ^ m r) * 𝒝 (N * (L * ∑ r ∈ 𝒜 1 n, ‖lg r‖)))))) := by
        gcongr
    _ = _ := by ring

end RiemannMasullo.Baker

end

-- Bounds
section

/-! # Exp-form bounds for the auxiliary function and the Liouville bound

Ported from HOL Light, Baker/bounds.ml (jrh13/hol-light, commit 1a0c0e6), with
`REAL_TWO_POW_LE_EXP` and `REAL_LE_1_MUL` from Baker/lemmas.ml.

`baker_aux_exp_bound` and `baker_approx_exp_bound` restate `baker_aux_bound` and
`baker_aux_alg_approx` with all factors bounded by exponentials. `liouville_exp_lower` bounds the
left-hand side of `intpoly_liouville` below by an exponential, and `liouville_exp_lower_mono`
gives the monotonicity of that exponential in `b`, `nn` and `H`.

Products and sums are bracketed as HOL Light parses them (to the right). -/

namespace RiemannMasullo.Baker

/-! ### Elementary bounds -/

-- HOL Light: Baker/lemmas.ml, REAL_LE_1_MUL.
theorem real_le_1_mul (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) : 1 ≤ x * y :=
  one_le_mul_of_one_le_of_one_le hx hy

-- HOL Light: Baker/lemmas.ml, REAL_TWO_POW_LE_EXP.
theorem real_two_pow_le_exp (a : ℕ) : (2 : ℝ) ^ a ≤ 𝒝 (a : ℝ) := by
  have h : (2 : ℝ) ≤ 𝒝 1 := by linarith [𝓑 (1 : ℝ)]
  calc (2 : ℝ) ^ a ≤ 𝒝 1 ^ a := pow_le_pow_left₀ (by norm_num) h a
    _ = 𝒝 (a : ℝ) := by rw [← 𝒪, mul_one]

-- HOL Light: Baker/bounds.ml, REAL_LE_EXP_SELF.
theorem real_le_exp_self (x : ℝ) : x ≤ 𝒝 x := by
  linarith [𝓑 x]

-- HOL Light: Baker/bounds.ml, FACT_LE_SELF_EXP.
theorem fact_le_self_exp (n : ℕ) : n.factorial ≤ n ^ n :=
  fact_le_pow n n le_rfl

-- HOL Light: Baker/bounds.ml, PRODUCT_GE_1.
theorem product_ge_1 {A : Type*} (f : A → ℝ) (s : Finset A) (hf : ∀ x ∈ s, 1 ≤ f x) :
    1 ≤ ∏ x ∈ s, f x := by
  calc (1 : ℝ) = ∏ _x ∈ s, (1 : ℝ) := by simp
    _ ≤ ∏ x ∈ s, f x := 𝒰 (fun _ _ => zero_le_one) hf

/-! ### The factors of the auxiliary bounds -/

-- HOL Light: Baker/bounds.ml, CARD_BAKER_INDEX_EXP_BOUND.
theorem card_baker_index_exp_bound (h L n : ℕ) :
    ((bakerIndex h L n).card : ℝ) ≤ 𝒝 (h : ℝ) * 𝒝 (((n + 1 : ℕ) : ℝ) * (L : ℝ)) := by
  have hL : ((L : ℝ) + 1) ≤ 𝒝 (L : ℝ) := 𝓑 _
  have h1 : ((L : ℝ) + 1) * ((L : ℝ) + 1) ^ n ≤ 𝒝 (((n + 1 : ℕ) : ℝ) * (L : ℝ)) := by
    rw [𝒪, pow_succ']
    gcongr
  rw [card_baker_index]
  push_cast
  have h2 := real_le_exp_self (h : ℝ)
  push_cast at h1
  gcongr

-- HOL Light: Baker/bounds.ml, BAKER_POWERS_EXP_BOUND.
private theorem bounds_baker_powers_exp_bound (n L k : ℕ) (beta lg : ℕ → ℂ) (m : ℕ → ℕ)
    (Bb Lam : ℝ) (hn : 1 ≤ n) (hL : 1 ≤ L) (hLk : L ≤ k) (hBb : 1 ≤ Bb) (hLam : 1 ≤ Lam)
    (hbeta : ∀ j, j < n → ‖beta j‖ ≤ Bb) (hlg : ∀ r ∈ 𝒜 1 n, ‖lg r‖ ≤ Lam)
    (hm : ∑ r ∈ 𝒠 (n - 1 + 1), m r ≤ k) :
    ((m 0 : ℝ) + L * ‖beta 0‖) ^ m 0 *
        ∏ r ∈ 𝒜 1 (n - 1), (L * ((1 + ‖beta r‖) * ‖lg r‖)) ^ m r ≤ 𝒝 (((2 * k : ℕ) : ℝ) * 𝒞 (2 * (k * (Bb * Lam)))) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hL.trans hLk
  have hLk' : (L : ℝ) ≤ k := by exact_mod_cast hLk
  have hBL : 1 ≤ Bb * Lam := real_le_1_mul _ _ hBb hLam
  have hBBL : Bb ≤ Bb * Lam := le_mul_of_one_le_right (by linarith) hLam
  have hkBL : (k : ℝ) ≤ k * (Bb * Lam) := le_mul_of_one_le_right (by linarith) hBL
  have hkB : (k : ℝ) * Bb ≤ k * (Bb * Lam) := by gcongr
  have hc1 : 1 ≤ 2 * ((k : ℝ) * (Bb * Lam)) := by linarith
  have hI : 𝔔 (0 + 1) (n - 1 + 1) = 𝒜 1 (n - 1) := by
    ext r
    simp only [𝔗, 𝒤]
    omega
  rw [𝔆, 𝓫 (by omega), hI] at hm
  rw [𝒪, 𝒾 (by linarith)]
  have hm0 : (m 0 : ℝ) ≤ k := by exact_mod_cast (𝕐 _ _).trans hm
  have hA : (m 0 : ℝ) + L * ‖beta 0‖ ≤ 2 * ((k : ℝ) * (Bb * Lam)) := by
    have h1 : (L : ℝ) * ‖beta 0‖ ≤ k * Bb :=
      mul_le_mul hLk' (hbeta 0 (by omega)) (norm_nonneg _) (by linarith)
    linarith
  have hB : ∀ r ∈ 𝒜 1 (n - 1),
      (L : ℝ) * ((1 + ‖beta r‖) * ‖lg r‖) ≤ 2 * ((k : ℝ) * (Bb * Lam)) := by
    intro r hr
    have hr' := 𝒤.mp hr
    have h1 : ‖beta r‖ ≤ Bb := hbeta r (by omega)
    have h2 : ‖lg r‖ ≤ Lam := hlg r (𝒤.mpr ⟨hr'.1, by omega⟩)
    have h3 : (1 + ‖beta r‖) * ‖lg r‖ ≤ (2 * Bb) * Lam :=
      mul_le_mul (by linarith) h2 (norm_nonneg _) (by linarith)
    calc (L : ℝ) * ((1 + ‖beta r‖) * ‖lg r‖) ≤ k * ((2 * Bb) * Lam) :=
          mul_le_mul hLk' h3 (by positivity) (by linarith)
      _ = 2 * ((k : ℝ) * (Bb * Lam)) := by ring
  calc ((m 0 : ℝ) + L * ‖beta 0‖) ^ m 0 *
        ∏ r ∈ 𝒜 1 (n - 1), (L * ((1 + ‖beta r‖) * ‖lg r‖)) ^ m r
      ≤ (2 * ((k : ℝ) * (Bb * Lam))) ^ m 0 *
        ∏ r ∈ 𝒜 1 (n - 1), (2 * ((k : ℝ) * (Bb * Lam))) ^ m r := by
        refine mul_le_mul (pow_le_pow_left₀ (by positivity) hA _)
          (𝒰 (fun r _ => by positivity) fun r hr =>
            pow_le_pow_left₀ (by positivity) (hB r hr) _)
          (𝓃 fun r _ => by positivity) (by positivity)
    _ = (2 * ((k : ℝ) * (Bb * Lam))) ^ (m 0 + ∑ r ∈ 𝒜 1 (n - 1), m r) := by
        rw [𝓚, pow_add]
    _ ≤ (2 * ((k : ℝ) * (Bb * Lam))) ^ (2 * k) := pow_le_pow_right₀ hc1 (by omega)

/-- HOL Light: Baker/bounds.ml, BAKER_AUX_EXP_COMMON (with BAKER_EXP_BOUND_ARITH). -/
private theorem bounds_baker_aux_exp_common (n h L k : ℕ) (beta lg : ℕ → ℂ) (m : ℕ → ℕ) (N : ℕ)
    (P Bb Lam X Y : ℝ) (hn : 1 ≤ n) (hL : 1 ≤ L) (hLk : L ≤ k) (hBb : 1 ≤ Bb) (hLam : 1 ≤ Lam)
    (hP : 0 ≤ P) (hbeta : ∀ j, j < n → ‖beta j‖ ≤ Bb)
    (hlg : ∀ r ∈ 𝒜 1 n, ‖lg r‖ ≤ Lam)
    (hm : ∑ r ∈ 𝒠 (n - 1 + 1), m r ≤ k) (hXY : X ≤ Y) :
    ((bakerIndex h L n).card : ℝ) *
      (P * (2 ^ ((L + 2) * (N + h)) *
        (((m 0 : ℝ) + L * ‖beta 0‖) ^ m 0 *
          ((∏ r ∈ 𝒜 1 (n - 1), (L * ((1 + ‖beta r‖) * ‖lg r‖)) ^ m r) * 𝒝 X)))) ≤
      P * 𝒝 ((h : ℝ) + (((n + 1 : ℕ) : ℝ) * (L : ℝ) +
        (((L + 2 : ℕ) : ℝ) * ((N + h : ℕ) : ℝ) +
          (((2 * k : ℕ) : ℝ) * 𝒞 (2 * (k * (Bb * Lam))) + Y)))) := by
  have hc := card_baker_index_exp_bound h L n
  have h2 : (2 : ℝ) ^ ((L + 2) * (N + h)) ≤ 𝒝 (((L + 2 : ℕ) : ℝ) * ((N + h : ℕ) : ℝ)) := by
    have := real_two_pow_le_exp ((L + 2) * (N + h))
    rwa [𝓾] at this
  have h3 := bounds_baker_powers_exp_bound n L k beta lg m Bb Lam hn hL hLk hBb hLam hbeta hlg hm
  have h4 : 𝒝 X ≤ 𝒝 Y := 𝒬.mpr hXY
  have hpr : 0 ≤ ∏ r ∈ 𝒜 1 (n - 1), ((L : ℝ) * ((1 + ‖beta r‖) * ‖lg r‖)) ^ m r := 𝓃 fun r _ => by positivity
  have hA : 0 ≤ ((m 0 : ℝ) + L * ‖beta 0‖) ^ m 0 := by positivity
  have h34 : ((m 0 : ℝ) + L * ‖beta 0‖) ^ m 0 *
      (∏ r ∈ 𝒜 1 (n - 1), (L * ((1 + ‖beta r‖) * ‖lg r‖)) ^ m r) * 𝒝 X ≤ 𝒝 (((2 * k : ℕ) : ℝ) * 𝒞 (2 * (k * (Bb * Lam)))) * 𝒝 Y :=
    mul_le_mul h3 h4 (𝓴 _) (𝓴 _)
  have h234 : (2 : ℝ) ^ ((L + 2) * (N + h)) * (((m 0 : ℝ) + L * ‖beta 0‖) ^ m 0 *
      (∏ r ∈ 𝒜 1 (n - 1), (L * ((1 + ‖beta r‖) * ‖lg r‖)) ^ m r) * 𝒝 X) ≤ 𝒝 (((L + 2 : ℕ) : ℝ) * ((N + h : ℕ) : ℝ)) *
        (𝒝 (((2 * k : ℕ) : ℝ) * 𝒞 (2 * (k * (Bb * Lam)))) * 𝒝 Y) :=
    mul_le_mul h2 h34 (mul_nonneg (mul_nonneg hA hpr) (𝓴 _)) (𝓴 _)
  have hall := mul_le_mul hc h234
    (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hA hpr) (𝓴 _)))
    (by positivity)
  have hfin := mul_le_mul_of_nonneg_left hall hP
  rw [𝒧, 𝒧, 𝒧, 𝒧]
  refine le_trans (le_of_eq ?_) (hfin.trans (le_of_eq ?_)) <;> ring

/-! ### Exp-form bounds for the auxiliary function -/

-- HOL Light: Baker/bounds.ml, BAKER_AUX_EXP_BOUND.
theorem baker_aux_exp_bound (n h L k : ℕ) (p : ℕ × ℕ × (ℕ → ℕ) → ℤ) (beta lg : ℕ → ℂ)
    (m : ℕ → ℕ) (z : ℂ) (N : ℕ) (P Bb Lam : ℝ)
    (hn : 1 ≤ n) (hL : 1 ≤ L) (hLk : L ≤ k) (hBb : 1 ≤ Bb) (hLam : 1 ≤ Lam) (hP : 0 ≤ P)
    (hp : ∀ x ∈ bakerIndex h L n, |(p x : ℝ)| ≤ P)
    (hbeta : ∀ j, j < n → ‖beta j‖ ≤ Bb)
    (hlg : ∀ r ∈ 𝒜 1 n, ‖lg r‖ ≤ Lam)
    (hsum : ∑ r ∈ 𝒜 1 n, ‖lg r‖ ≤ Lam)
    (hlin : ‖beta 0 + ∑ r ∈ 𝒜 1 (n - 1), beta r * lg r - lg n‖ ≤ 1)
    (hm : ∑ r ∈ 𝒠 (n - 1 + 1), m r ≤ k) (hz : ‖z‖ + 1 ≤ N) :
    ‖bakerAux n h L p beta lg m z‖ ≤
      P * 𝒝 ((h : ℝ) + (((n + 1 : ℕ) : ℝ) * (L : ℝ) +
        (((L + 2 : ℕ) : ℝ) * ((N + h : ℕ) : ℝ) +
          (((2 * k : ℕ) : ℝ) * 𝒞 (2 * (k * (Bb * Lam))) +
            (N : ℝ) * ((L : ℝ) * (Lam + 1)))))) := by
  refine (baker_aux_bound n h L p beta lg m z N P hn hp hz).trans ?_
  refine bounds_baker_aux_exp_common n h L k beta lg m N P Bb Lam _ _ hn hL hLk hBb hLam hP
    hbeta hlg hm ?_
  gcongr

-- HOL Light: Baker/bounds.ml, BAKER_APPROX_EXP_BOUND.
theorem baker_approx_exp_bound (n h L k : ℕ) (p : ℕ × ℕ × (ℕ → ℕ) → ℤ) (beta lg : ℕ → ℂ)
    (m : ℕ → ℕ) (z : ℂ) (N : ℕ) (P Bb Lam d0 : ℝ)
    (hn : 1 ≤ n) (hL : 1 ≤ L) (hLk : L ≤ k) (hBb : 1 ≤ Bb) (hLam : 1 ≤ Lam) (hP : 0 ≤ P)
    (hp : ∀ x ∈ bakerIndex h L n, |(p x : ℝ)| ≤ P)
    (hbeta : ∀ j, j < n → ‖beta j‖ ≤ Bb)
    (hlg : ∀ r ∈ 𝒜 1 n, ‖lg r‖ ≤ Lam)
    (hsum : ∑ r ∈ 𝒜 1 n, ‖lg r‖ ≤ Lam) (hd0 : 0 ≤ d0)
    (hlin : ‖beta 0 + ∑ r ∈ 𝒜 1 (n - 1), beta r * lg r - lg n‖ ≤ d0)
    (hm : ∑ r ∈ 𝒠 (n - 1 + 1), m r ≤ k) (hz : ‖z‖ + 1 ≤ N) :
    ‖bakerAux n h L p beta lg m z -
        (∏ r ∈ 𝒜 1 (n - 1), lg r ^ m r) * bakerAlg n h L p beta lg m z‖ ≤
      P * (𝒝 ((h : ℝ) + (((n + 1 : ℕ) : ℝ) * (L : ℝ) +
        (((L + 2 : ℕ) : ℝ) * ((N + h : ℕ) : ℝ) +
          (((2 * k : ℕ) : ℝ) * 𝒞 (2 * (k * (Bb * Lam))) +
            (N : ℝ) * ((L : ℝ) * Lam))))) *
        ((N : ℝ) * ((L : ℝ) * (d0 * 𝒝 ((N : ℝ) * ((L : ℝ) * d0)))))) := by
  refine (baker_aux_alg_approx n h L p beta lg m z N P hn hp hz).trans ?_
  have hX : (N : ℝ) * ((L : ℝ) * ∑ r ∈ 𝒜 1 n, ‖lg r‖) ≤ (N : ℝ) * ((L : ℝ) * Lam) := by
    gcongr
  have h2 : (N : ℝ) * ((L : ℝ) *
      (‖beta 0 + ∑ r ∈ 𝒜 1 (n - 1), beta r * lg r - lg n‖ * 𝒝 ((N : ℝ) *
        ((L : ℝ) * ‖beta 0 + ∑ r ∈ 𝒜 1 (n - 1), beta r * lg r - lg n‖)))) ≤
      (N : ℝ) * ((L : ℝ) * (d0 * 𝒝 ((N : ℝ) * ((L : ℝ) * d0)))) := by
    gcongr
  have key := mul_le_mul
    (bounds_baker_aux_exp_common n h L k beta lg m N P Bb Lam _ _ hn hL hLk hBb hLam hP
      hbeta hlg hm hX) h2 (by positivity) (by positivity)
  refine (le_of_eq ?_).trans (key.trans (le_of_eq ?_)) <;> ring

/-! ### The Liouville bound in exp form -/

/-- HOL Light: Baker/bounds.ml, LIOUVILLE_PRODUCT_BOUND (with LIOUVILLE_HEIGHT_ARITH). -/
private theorem bounds_liouville_product_bound (v : Finset ℕ) (d : ℕ → ℕ) (H : ℕ → ℝ)
    (nn : ℕ → ℕ) (hH : ∀ r ∈ v, 1 ≤ H r) :
    1 ≤ ∏ r ∈ v, H r ^ nn r ∧
      1 ≤ ∏ r ∈ v, (H r * (1 + (d r : ℝ) * H r)) ^ nn r ∧
      (∏ r ∈ v, H r ^ nn r) * ∏ r ∈ v, (H r * (1 + (d r : ℝ) * H r)) ^ nn r ≤
        ∏ r ∈ v, (((d r + 1 : ℕ) : ℝ) * H r ^ 3) ^ nn r := by
  refine ⟨product_ge_1 _ _ fun r hr => one_le_pow₀ (hH r hr),
    product_ge_1 _ _ fun r hr => one_le_pow₀ ?_, ?_⟩
  · have h1 := hH r hr
    have h2 : (0 : ℝ) ≤ (d r : ℝ) * H r := by positivity
    exact real_le_1_mul _ _ h1 (by linarith)
  · rw [← 𝒷]
    refine 𝒰 (fun r hr => ?_) fun r hr => ?_
    · have h1 := hH r hr
      have h0 : 0 ≤ H r := by linarith
      positivity
    · have h1 := hH r hr
      have h0 : 0 ≤ H r := by linarith
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      push_cast
      have h3 : 0 ≤ H r * H r * (H r - 1) := mul_nonneg (by positivity) (by linarith)
      nlinarith [h3]

-- HOL Light: Baker/bounds.ml, LIOUVILLE_EXP_ARITH.
private theorem bounds_liouville_exp_arith (D : ℕ) (b Q R W : ℝ) (hD : 1 ≤ D) (hb : 1 ≤ b)
    (hQ : 1 ≤ Q) (hR : 1 ≤ R) (hW : b * (Q * R) ≤ W) :
    0 < (D.factorial : ℝ) * (max 1 (b * (Q * R)) ^ (D - 1) * Q) ∧
      (D.factorial : ℝ) * (max 1 (b * (Q * R)) ^ (D - 1) * Q) ≤ ((D : ℝ) * W) ^ D := by
  have hQR : 1 ≤ Q * R := real_le_1_mul _ _ hQ hR
  have hbQR : 1 ≤ b * (Q * R) := real_le_1_mul _ _ hb hQR
  have hQle : Q ≤ Q * R := le_mul_of_one_le_right (by linarith) hR
  have hQRle : Q * R ≤ b * (Q * R) := le_mul_of_one_le_left (by linarith) hb
  have hQW : Q ≤ W := by linarith
  rw [max_eq_right hbQR]
  have hfac : (0 : ℝ) < D.factorial := by exact_mod_cast D.factorial_pos
  refine ⟨by positivity, ?_⟩
  have hf : (D.factorial : ℝ) ≤ (D : ℝ) ^ D := by exact_mod_cast fact_le_self_exp D
  have hpow : (b * (Q * R)) ^ (D - 1) ≤ W ^ (D - 1) := pow_le_pow_left₀ (by linarith) hW _
  have hW0 : 0 ≤ W := by linarith
  calc (D.factorial : ℝ) * ((b * (Q * R)) ^ (D - 1) * Q)
      ≤ (D : ℝ) ^ D * (W ^ (D - 1) * W) :=
        mul_le_mul hf (mul_le_mul hpow hQW (by linarith) (by positivity)) (by positivity)
          (by positivity)
    _ = ((D : ℝ) * W) ^ D := by
        rw [← pow_succ, 𝓀 hD, mul_pow]

-- HOL Light: Baker/bounds.ml, LIOUVILLE_EXP_IDENTITY.
private theorem bounds_liouville_exp_identity (v : Finset ℕ) (d : ℕ → ℕ) (H : ℕ → ℝ)
    (nn : ℕ → ℕ) (b : ℝ) (D : ℕ) (hH : ∀ r ∈ v, 1 ≤ H r) (hb : 1 ≤ b) (hD : 1 ≤ D) :
    𝒝 ((D : ℝ) * (𝒞 (D : ℝ) + (𝒞 b +
        ∑ r ∈ v, (nn r : ℝ) * 𝒞 (((d r + 1 : ℕ) : ℝ) * H r ^ 3)))) =
      ((D : ℝ) * (b * ∏ r ∈ v, (((d r + 1 : ℕ) : ℝ) * H r ^ 3) ^ nn r)) ^ D := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  rw [𝒪, 𝒧, 𝒧, 𝒾 hD0, 𝒾 (by linarith), Ĥ]
  congr 3
  refine 𝒩 rfl fun r hr => ?_
  have h1 := hH r hr
  have h0 : 0 < H r := by linarith
  rw [𝒪, 𝒾 (by positivity)]

-- HOL Light: Baker/bounds.ml, LIOUVILLE_EXP_LOWER.
theorem liouville_exp_lower (v : Finset ℕ) (d : ℕ → ℕ) (H : ℕ → ℝ) (nn : ℕ → ℕ) (b : ℝ)
    (hdH : ∀ r ∈ v, 1 ≤ d r ∧ 1 ≤ H r) (hb : 1 ≤ b) :
    𝒝 (-(((∏ r ∈ v, d r : ℕ) : ℝ) *
        (𝒞 ((∏ r ∈ v, d r : ℕ) : ℝ) + (𝒞 b +
          ∑ r ∈ v, (nn r : ℝ) * 𝒞 (((d r + 1 : ℕ) : ℝ) * H r ^ 3))))) ≤
      (((∏ r ∈ v, d r).factorial : ℝ) *
        (max 1 (b * ((∏ r ∈ v, H r ^ nn r) *
            ∏ r ∈ v, (H r * (1 + (d r : ℝ) * H r)) ^ nn r)) ^ ((∏ r ∈ v, d r) - 1) *
          ∏ r ∈ v, H r ^ nn r))⁻¹ := by
  have hD : 1 ≤ ∏ r ∈ v, d r := 𝖛 fun r hr => (hdH r hr).1
  have hH : ∀ r ∈ v, 1 ≤ H r := fun r hr => (hdH r hr).2
  obtain ⟨hQ, hR, hQRW⟩ := bounds_liouville_product_bound v d H nn hH
  obtain ⟨hpos, hle⟩ := bounds_liouville_exp_arith (∏ r ∈ v, d r) b _ _
    (b * ∏ r ∈ v, (((d r + 1 : ℕ) : ℝ) * H r ^ 3) ^ nn r) hD hb hQ hR
    (mul_le_mul_of_nonneg_left hQRW (by linarith))
  rw [𝓦, bounds_liouville_exp_identity v d H nn b _ hH hb hD]
  exact inv_anti₀ hpos hle

-- HOL Light: Baker/bounds.ml, LIOUVILLE_EXP_LOWER_MONO.
theorem liouville_exp_lower_mono (v : Finset ℕ) (d : ℕ → ℕ) (H H' : ℕ → ℝ) (nn nn' : ℕ → ℕ)
    (b b' : ℝ) (_hd : ∀ r ∈ v, 1 ≤ d r) (hb : 1 ≤ b) (hbb' : b ≤ b')
    (hnH : ∀ r ∈ v, nn r ≤ nn' r ∧ 1 ≤ H r ∧ H r ≤ H' r) :
    𝒝 (-(((∏ r ∈ v, d r : ℕ) : ℝ) *
        (𝒞 ((∏ r ∈ v, d r : ℕ) : ℝ) + (𝒞 b' +
          ∑ r ∈ v, (nn' r : ℝ) * 𝒞 (((d r + 1 : ℕ) : ℝ) * H' r ^ 3))))) ≤ 𝒝 (-(((∏ r ∈ v, d r : ℕ) : ℝ) *
        (𝒞 ((∏ r ∈ v, d r : ℕ) : ℝ) + (𝒞 b +
          ∑ r ∈ v, (nn r : ℝ) * 𝒞 (((d r + 1 : ℕ) : ℝ) * H r ^ 3))))) := by
  have hlogb : 𝒞 b ≤ 𝒞 b' := 𝒳 (by linarith) hbb'
  have hs : ∑ r ∈ v, (nn r : ℝ) * 𝒞 (((d r + 1 : ℕ) : ℝ) * H r ^ 3) ≤
      ∑ r ∈ v, (nn' r : ℝ) * 𝒞 (((d r + 1 : ℕ) : ℝ) * H' r ^ 3) := by
    refine 𝒹 fun r hr => ?_
    obtain ⟨h1, h2, h3⟩ := hnH r hr
    have h0 : 0 ≤ H r := by linarith
    have hd1 : (1 : ℝ) ≤ ((d r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 (d r)
    have hx : 1 ≤ ((d r + 1 : ℕ) : ℝ) * H r ^ 3 := real_le_1_mul _ _ hd1 (one_le_pow₀ h2)
    have hxx : ((d r + 1 : ℕ) : ℝ) * H r ^ 3 ≤ ((d r + 1 : ℕ) : ℝ) * H' r ^ 3 := by gcongr
    exact mul_le_mul (by exact_mod_cast h1) (𝒳 (by linarith) hxx)
      (𝒼 hx) (by positivity)
  rw [𝒬, neg_le_neg_iff]
  gcongr

end RiemannMasullo.Baker

end

-- CoreBounds
section

/-! # The bound functions of the parametric core of the Baker method

Ported from HOL Light, Baker/parametric_core.ml (jrh13/hol-light, commit 1a0c0e6): the
definitions only. They are kept in a file of their own because both the parametric core and
the numeric layer use them. -/

namespace RiemannMasullo.Baker

/-- HOL Light: Baker/parametric_core.ml, baker_ub. The size of the auxiliary function on a
disc of radius `N`. -/
noncomputable def bakerUb (n h L k : ℕ) (P Bb Lam : ℝ) (N : ℕ) : ℝ :=
  P * 𝒝 ((h : ℝ) + ((n + 1 : ℕ) : ℝ) * (L : ℝ) + ((L + 2 : ℕ) : ℝ) * ((N + h : ℕ) : ℝ) +
    ((2 * k : ℕ) : ℝ) * 𝒞 (2 * (k : ℝ) * Bb * Lam) + (N : ℝ) * (L : ℝ) * (Lam + 1))

/-- HOL Light: Baker/parametric_core.ml, baker_err. The distance of the auxiliary function
from its algebraic counterpart. -/
noncomputable def bakerErr (n h L k : ℕ) (P Bb Lam d0 : ℝ) (N : ℕ) : ℝ :=
  P * 𝒝 ((h : ℝ) + ((n + 1 : ℕ) : ℝ) * (L : ℝ) + ((L + 2 : ℕ) : ℝ) * ((N + h : ℕ) : ℝ) +
    ((2 * k : ℕ) : ℝ) * 𝒞 (2 * (k : ℝ) * Bb * Lam) + (N : ℝ) * (L : ℝ) * Lam) *
    ((N : ℝ) * (L : ℝ) * d0 * 𝒝 ((N : ℝ) * (L : ℝ) * d0))

/-- HOL Light: Baker/parametric_core.ml, baker_pbound. The Siegel bound for the coefficients
of the auxiliary function. -/
noncomputable def bakerPbound (n h L k : ℕ) (V : Finset ℕ) (G : ℝ) (H : ℕ → ℝ) (e : ℕ → ℕ) : ℝ :=
  ((bakerIndex h L n).card : ℝ) *
    max 1 ((𝒝 (36 * (h : ℝ)) ^ k * 2 ^ ((L + 2) * ((h + 1) + h)) * ((k : ℝ) + 1) ^ k *
        (2 * (L : ℝ) * G) ^ k) *
      ∏ r ∈ V, (2 * H r) ^ ((if r ∈ 𝒜 1 n then L * h else 0) + k * e r))

/-- HOL Light: Baker/parametric_core.ml, baker_nmax. The size of a common multiple of
`l + 1, …, l + h` for `l ≤ R`. -/
noncomputable def bakerNmax (h R : ℕ) : ℝ :=
  (𝒝 19 * ((R : ℝ) + (h : ℝ)) / (h : ℝ)) ^ h

/-- HOL Light: Baker/parametric_core.ml, baker_liou5. The Liouville lower bound of Lemma 5. -/
noncomputable def bakerLiou5 (n h L k : ℕ) (V : Finset ℕ) (G : ℝ) (H : ℕ → ℝ) (e d : ℕ → ℕ)
    (P : ℝ) (R : ℕ) : ℝ := 𝒝 (-(((∏ r ∈ V, d r : ℕ) : ℝ) *
    (𝒞 ((∏ r ∈ V, d r : ℕ) : ℝ) + 𝒞 (((bakerIndex h L n).card : ℝ) * P *
        (bakerNmax h R ^ k * 2 ^ ((L + 2) * ((R + 1) + h)) * ((k : ℝ) + 1) ^ k *
          (2 * (L : ℝ) * G) ^ k)) +
      ∑ r ∈ V, (((if r ∈ 𝒜 1 n then L * R else 0) + k * e r : ℕ) : ℝ) * 𝒞 (((d r + 1 : ℕ) : ℝ) * H r ^ 3))))

/-- HOL Light: Baker/parametric_core.ml, baker_liou7. The Liouville lower bound of Lemma 7. -/
noncomputable def bakerLiou7 (n h L k : ℕ) (d : ℕ → ℕ) (H : ℕ → ℝ) (P : ℝ) (X7 lmax : ℕ) : ℝ := 𝒝 (-(((∏ r ∈ 𝒜 1 n, k * d r : ℕ) : ℝ) *
    (𝒞 ((∏ r ∈ 𝒜 1 n, k * d r : ℕ) : ℝ) + 𝒞 (((bakerIndex h L n).card : ℝ) *
        (P * (k : ℝ) ^ (2 * h * (L + 2)) * 2 ^ ((L + 2) * (X7 + h)))) +
      ∑ r ∈ 𝒜 1 n, ((L * lmax : ℕ) : ℝ) * 𝒞 (((k * d r + 1 : ℕ) : ℝ) * H r ^ 3))))

/-- HOL Light: Baker/parametric_core.ml, baker_vb. The gap of the dichotomy of Lemma 6. -/
noncomputable def bakerVb (n h L k : ℕ) (V : Finset ℕ) (G : ℝ) (H : ℕ → ℝ) (e d : ℕ → ℕ)
    (P Bb Lam d0 lmin Gn : ℝ) (R : ℕ) : ℝ :=
  lmin ^ k * bakerLiou5 n h L k V G H e d P R / (bakerNmax h R ^ k * Gn ^ k) -
    bakerErr n h L k P Bb Lam d0 (R + 1)

end RiemannMasullo.Baker

end

-- Estimates
section

/-! # Explicit logarithmic estimates for the bound functions of the parametric core

Ported from HOL Light, Baker/estimates.ml (jrh13/hol-light, commit 1a0c0e6).

`M` bounds `n`, the degree product `∏ r ∈ V, d r`, `Lam`, `log (1 / lmin)` and the height sum
`∑ r ∈ Icc 1 n, log ((d r + 1) * H r ^ 3)`; `h` bounds `M`, `log k`, `log G`, `log Bb`, `log Gn`
and `∑ r ∈ V, e r * log ((d r + 1) * H r ^ 3)`. The bound functions of `CoreBounds.lean` are
compared with exponentials of `bakerLu`, `bakerLw` and `bakerL7`, explicit polynomials in the
parameters, so that the numeric layer (`Param.lean`) chooses the parameters by elementary
comparisons. -/

namespace RiemannMasullo.Baker

/-! ### The explicit exponents -/

/-- HOL Light: Baker/estimates.ml, baker_lu. The explicit exponent bounding `log (bakerUb …)`. -/
noncomputable def bakerLu (M : ℝ) (L k h N : ℕ) : ℝ :=
  51 * (h : ℝ) * (k : ℝ) + (3 * M + 15) * (L : ℝ) * (h : ℝ) + (M + 4) * (L : ℝ) * (N : ℝ)

/-- HOL Light: Baker/estimates.ml, baker_lw. The explicit exponent of the Liouville bound of
Lemma 5, divided by the common multiple and the denominator power. -/
noncomputable def bakerLw (M : ℝ) (D L k h R : ℕ) : ℝ :=
  ((D : ℝ) + 1) * (k : ℝ) * (h : ℝ) * (19 + 𝒞 (((R : ℝ) + (h : ℝ)) / (h : ℝ))) +
    (50 * (D : ℝ) + 2) * (h : ℝ) * (k : ℝ) + (D : ℝ) * (3 * M + 12) * (L : ℝ) * (h : ℝ) +
    (D : ℝ) * (M + 9) * (L : ℝ) * (R : ℝ)

/-- HOL Light: Baker/estimates.ml, baker_l7. The explicit exponent of the Liouville bound of
Lemma 7; `lk` stands for an upper bound of `log k`. -/
noncomputable def bakerL7 (M : ℝ) (D n L k h X7 lmax : ℕ) (lk : ℝ) : ℝ :=
  (D : ℝ) * (k : ℝ) ^ n *
    (((n : ℝ) + 1) * (h : ℝ) + (3 * M + 12) * (L : ℝ) * (h : ℝ) + 43 * (h : ℝ) * (k : ℝ) +
      6 * (h : ℝ) * (L : ℝ) * lk + 6 * (L : ℝ) * (X7 : ℝ) +
      (L : ℝ) * (lmax : ℝ) * ((n : ℝ) * (lk + 1) + M))

/-! ### Elementary facts about `log`, products and sums -/

-- HOL Light: Baker/estimates.ml, LOG_LE_SELF.
theorem log_le_self (x : ℝ) (hx : 0 < x) : 𝒞 x ≤ x := by
  have := 𝒽 hx
  linarith

private theorem estimates_log_two_le_one : 𝒞 2 ≤ 1 := by
  have := 𝒽 (show (0 : ℝ) < 2 by norm_num)
  linarith

private theorem estimates_log_num_suc_le (k : ℕ) (hk : 1 ≤ k) :
    𝒞 ((k : ℝ) + 1) ≤ 1 + 𝒞 k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 𝒞 ((k : ℝ) + 1) ≤ 𝒞 (2 * k) := 𝒳 (by linarith) (by linarith)
  rw [𝒯 (by norm_num) (ne_of_gt (by linarith))] at h1
  linarith [estimates_log_two_le_one]

private theorem estimates_log_pow4 (a b c w : ℝ) (x y z t : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hw : 0 < w) :
    𝒞 (a ^ x * b ^ y * c ^ z * w ^ t) =
      (x : ℝ) * 𝒞 a + (y : ℝ) * 𝒞 b + (z : ℝ) * 𝒞 c +
        (t : ℝ) * 𝒞 w := by
  rw [𝒯 (by positivity) (by positivity), 𝒯 (by positivity) (by positivity), 𝒯 (by positivity) (by positivity), 𝒻, 𝒻, 𝒻, 𝒻]

private theorem estimates_pow4_ge_one (a b c w : ℝ) (x y z t : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) (hw : 1 ≤ w) : 1 ≤ a ^ x * b ^ y * c ^ z * w ^ t :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha) (one_le_pow₀ hb)) (one_le_pow₀ hc))
    (one_le_pow₀ hw)

private theorem estimates_prod_pos (s : Finset ℕ) (d : ℕ → ℕ) (hd : ∀ r ∈ s, 1 ≤ d r) :
    1 ≤ ∏ r ∈ s, d r := 𝓂 (𝓱 fun r hr => 𝕆 𝕒 (hd r hr))

private theorem estimates_prod_subset_le (V : Finset ℕ) (n : ℕ) (d : ℕ → ℕ)
    (hV : 𝒜 1 n ⊆ V) (hd : ∀ r ∈ V, 1 ≤ d r) :
    ∏ r ∈ 𝒜 1 n, d r ≤ ∏ r ∈ V, d r := by
  rw [← 𝖔 hV]
  exact 𝓘 _
    (estimates_prod_pos _ d fun r hr => hd r (𝖝.1 hr).1)

/-! ### The common multiple bound `bakerNmax` -/

-- HOL Light: Baker/estimates.ml, BAKER_NMAX_LOG.
theorem baker_nmax_log (h R : ℕ) (hh : 1 ≤ h) :
    1 ≤ bakerNmax h R ∧
      𝒞 (bakerNmax h R) = (h : ℝ) * (19 + 𝒞 (((R : ℝ) + (h : ℝ)) / (h : ℝ))) := by
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hR0 : (0 : ℝ) ≤ R := 𝒡 R
  have h1 : 1 ≤ ((R : ℝ) + h) / h := by
    rw [le_div_iff₀ hh0]; linarith
  have h2 : (1 : ℝ) ≤ 𝒝 19 := 𝔕 (by norm_num)
  have h3 : 𝒝 19 * ((R : ℝ) + h) / h = 𝒝 19 * (((R : ℝ) + h) / h) := by ring
  rw [bakerNmax, h3]
  refine ⟨one_le_pow₀ (one_le_mul_of_one_le_of_one_le h2 h1), ?_⟩
  rw [𝒻, 𝒯 (𝒲 _).ne' (ne_of_gt (by linarith)), 𝓼]

/-! ### Estimates shared by the bounds -/

private theorem estimates_hnl_le (h L n : ℕ) (M : ℝ) (hh : 1 ≤ h) (hL : 1 ≤ L)
    (hn : (n : ℝ) ≤ M) : (h : ℝ) + ((n + 1 : ℕ) : ℝ) * (L : ℝ) ≤ (M + 2) * (L : ℝ) * (h : ℝ) := by
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hn0 : (0 : ℝ) ≤ n := 𝒡 n
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 hL') (by linarith : (0 : ℝ) ≤ h),
    mul_nonneg (sub_nonneg.2 hn) (by linarith : (0 : ℝ) ≤ L),
    mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ M) (by linarith : (0 : ℝ) ≤ L))
      (sub_nonneg.2 hh'),
    mul_nonneg (by linarith : (0 : ℝ) ≤ L) (sub_nonneg.2 hh')]

private theorem estimates_log_card_le (h L n : ℕ) (M : ℝ) (hh : 1 ≤ h) (hL : 1 ≤ L)
    (hn : (n : ℝ) ≤ M) :
    1 ≤ ((bakerIndex h L n).card : ℝ) ∧
      𝒞 ((bakerIndex h L n).card : ℝ) ≤ (M + 2) * (L : ℝ) * (h : ℝ) := by
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hL0 : (0 : ℝ) ≤ L := 𝒡 L
  have hc : ((bakerIndex h L n).card : ℝ) = (h : ℝ) * ((L : ℝ) + 1) ^ (n + 1) := by
    rw [card_baker_index]; push_cast; ring
  rw [hc]
  constructor
  · exact one_le_mul_of_one_le_of_one_le hh' (one_le_pow₀ (by linarith))
  · rw [𝒯 (ne_of_gt (by linarith)) (ne_of_gt (pow_pos (by linarith) _)), 𝒻]
    have h1 : 𝒞 (h : ℝ) ≤ h := log_le_self _ (by linarith)
    have h2 : 𝒞 ((L : ℝ) + 1) ≤ L := by
      have := 𝒽 (show (0 : ℝ) < L + 1 by linarith)
      linarith
    have h3 : ((n + 1 : ℕ) : ℝ) * 𝒞 ((L : ℝ) + 1) ≤ ((n + 1 : ℕ) : ℝ) * L :=
      mul_le_mul_of_nonneg_left h2 (𝒡 _)
    linarith [estimates_hnl_le h L n M hh hL hn]

private theorem estimates_log_x_bound (h L k : ℕ) (G : ℝ) (R : ℕ) (hh : 1 ≤ h) (hR : h ≤ R)
    (hL : 1 ≤ L) (hLk : L ≤ k) (hG : 1 ≤ G) (hlG : 𝒞 G ≤ h) (hlk : 𝒞 k ≤ h) :
    (((L + 2) * ((R + 1) + h) : ℕ) : ℝ) * 𝒞 2 + (k : ℝ) * 𝒞 ((k : ℝ) + 1) +
      (k : ℝ) * 𝒞 (2 * (L : ℝ) * G) ≤ 9 * (L : ℝ) * (R : ℝ) + 5 * (h : ℝ) * (k : ℝ) := by
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hR' : (h : ℝ) ≤ R := by exact_mod_cast hR
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLk' : (L : ℝ) ≤ k := by exact_mod_cast hLk
  have hk : 1 ≤ k := hL.trans hLk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 𝒞 ((k : ℝ) + 1) ≤ 1 + h := by linarith [estimates_log_num_suc_le k hk]
  have h2 : 𝒞 (2 * (L : ℝ) * G) ≤ 1 + 2 * h := by
    rw [𝒯 (ne_of_gt (by linarith)) (ne_of_gt (by linarith)), 𝒯 (by norm_num) (ne_of_gt (by linarith))]
    have : 𝒞 (L : ℝ) ≤ 𝒞 k := 𝒳 (by linarith) hLk'
    linarith [estimates_log_two_le_one]
  have h3 : (((L + 2) * ((R + 1) + h) : ℕ) : ℝ) ≤ 9 * (L : ℝ) * (R : ℝ) := by
    push_cast
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * L - 2)
        (by linarith : (0 : ℝ) ≤ (R : ℝ) + 1 + h),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * (L : ℝ)) (by linarith : (0 : ℝ) ≤ 2 * (R : ℝ) - 1 - h)]
  have h4 : (((L + 2) * ((R + 1) + h) : ℕ) : ℝ) * 𝒞 2 ≤
      (((L + 2) * ((R + 1) + h) : ℕ) : ℝ) * 1 :=
    mul_le_mul_of_nonneg_left estimates_log_two_le_one (𝒡 _)
  have h5 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ k)
  have h6 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ k)
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ k) (sub_nonneg.2 hh')]

private theorem estimates_log_2h_le (d : ℕ) (x : ℝ) (hd : 1 ≤ d) (hx : 1 ≤ x) :
    0 ≤ 𝒞 (2 * x) ∧ 𝒞 (2 * x) ≤ 𝒞 (((d + 1 : ℕ) : ℝ) * x ^ 3) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨𝒼 (by linarith), 𝒳 (by linarith) ?_⟩
  push_cast
  have h1 : x ≤ x ^ 3 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x)
      (mul_nonneg (sub_nonneg.2 hx) (by linarith : (0 : ℝ) ≤ x + 1))]
  nlinarith [mul_nonneg (sub_nonneg.2 hd') (by linarith : (0 : ℝ) ≤ x ^ 3)]

private theorem estimates_sum_if_split (V : Finset ℕ) (n c k : ℕ) (e : ℕ → ℕ) (w : ℕ → ℝ)
    (hV : 𝒜 1 n ⊆ V) :
    ∑ r ∈ V, (((if r ∈ 𝒜 1 n then c else 0) + k * e r : ℕ) : ℝ) * w r =
      (c : ℝ) * ∑ r ∈ 𝒜 1 n, w r + (k : ℝ) * ∑ r ∈ V, (e r : ℝ) * w r := by
  have h1 : ∀ r ∈ V, (((if r ∈ 𝒜 1 n then c else 0) + k * e r : ℕ) : ℝ) * w r =
      (if r ∈ 𝒜 1 n then (c : ℝ) * w r else 0) + (k : ℝ) * ((e r : ℝ) * w r) := by
    intro r _
    split_ifs <;> push_cast <;> ring
  rw [𝒢 rfl h1, 𝓢, ← 𝒨, 𝖊,
    ă.2 hV, ← 𝒨]

private theorem estimates_sum_if_le (V : Finset ℕ) (n c k : ℕ) (e : ℕ → ℕ) (w : ℕ → ℝ) (M : ℝ)
    (h : ℕ) (hV : 𝒜 1 n ⊆ V) (hM : ∑ r ∈ 𝒜 1 n, w r ≤ M)
    (hh : ∑ r ∈ V, (e r : ℝ) * w r ≤ h) :
    ∑ r ∈ V, (((if r ∈ 𝒜 1 n then c else 0) + k * e r : ℕ) : ℝ) * w r ≤
      (c : ℝ) * M + (k : ℝ) * (h : ℝ) := by
  rw [estimates_sum_if_split V n c k e w hV]
  exact add_le_add (mul_le_mul_of_nonneg_left hM (𝒡 c))
    (mul_le_mul_of_nonneg_left hh (𝒡 k))

private theorem estimates_log_pi_le (V : Finset ℕ) (n : ℕ) (d : ℕ → ℕ) (H : ℕ → ℝ) (e : ℕ → ℕ)
    (c k : ℕ) (M : ℝ) (h : ℕ) (hV : 𝒜 1 n ⊆ V) (hd : ∀ r ∈ V, 1 ≤ d r ∧ 1 ≤ H r)
    (hM : ∑ r ∈ 𝒜 1 n, 𝒞 (((d r + 1 : ℕ) : ℝ) * H r ^ 3) ≤ M)
    (hh : ∑ r ∈ V, (e r : ℝ) * 𝒞 (((d r + 1 : ℕ) : ℝ) * H r ^ 3) ≤ h) :
    1 ≤ ∏ r ∈ V, (2 * H r) ^ ((if r ∈ 𝒜 1 n then c else 0) + k * e r) ∧
      𝒞 (∏ r ∈ V, (2 * H r) ^ ((if r ∈ 𝒜 1 n then c else 0) + k * e r)) ≤
        (c : ℝ) * M + (k : ℝ) * (h : ℝ) := by
  constructor
  · refine 𝖕 _ (fun x : ℝ => 1 ≤ x)
      (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl ?_
    intro r hr
    exact one_le_pow₀ (by linarith [(hd r hr).2])
  · rw [𝕗 fun r hr => ne_of_gt (pow_pos (by linarith [(hd r hr).2]) _)]
    refine le_trans (𝒹 fun r hr => ?_)
      (estimates_sum_if_le V n c k e _ M h hV hM hh)
    rw [𝒻]
    exact mul_le_mul_of_nonneg_left (estimates_log_2h_le (d r) (H r) (hd r hr).1 (hd r hr).2).2
      (𝒡 _)

private theorem estimates_log_kd_le (k d : ℕ) (x lk : ℝ) (hk : 1 ≤ k) (hx : 1 ≤ x)
    (hlk : 𝒞 k ≤ lk) :
    𝒞 (((k * d + 1 : ℕ) : ℝ) * x ^ 3) ≤
      (lk + 1) + 𝒞 (((d + 1 : ℕ) : ℝ) * x ^ 3) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hx3 : 0 < x ^ 3 := pow_pos (by linarith) 3
  have hd0 : (0 : ℝ) ≤ d := 𝒡 d
  have hkd : (0 : ℝ) < ((k * d + 1 : ℕ) : ℝ) := by positivity
  have hd1 : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have h1 : 𝒞 (((k * d + 1 : ℕ) : ℝ) * x ^ 3) ≤ 𝒞 (((k : ℝ) + 1) * (((d + 1 : ℕ) : ℝ) * x ^ 3)) := by
    apply 𝒳 (mul_pos hkd hx3)
    push_cast
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ k + d) hx3.le]
  rw [𝒯 (ne_of_gt (by linarith)) (mul_pos hd1 hx3).ne'] at h1
  linarith [estimates_log_num_suc_le k hk]

/-! ### The Siegel height bound `bakerPbound` -/

-- HOL Light: Baker/estimates.ml, BAKER_PBOUND_LOG_LE.
theorem baker_pbound_log_le (n h L k : ℕ) (V : Finset ℕ) (G : ℝ) (H : ℕ → ℝ) (e d : ℕ → ℕ)
    (M : ℝ) (_ : 1 ≤ n) (hh : 1 ≤ h) (hL : 1 ≤ L) (hLk : L ≤ k) (hV : 𝒜 1 n ⊆ V)
    (hd : ∀ r ∈ V, 1 ≤ d r ∧ 1 ≤ H r) (hG : 1 ≤ G) (hnM : (n : ℝ) ≤ M)
    (hM : ∑ r ∈ 𝒜 1 n, 𝒞 (((d r + 1 : ℕ) : ℝ) * H r ^ 3) ≤ M)
    (hlG : 𝒞 G ≤ h) (hlk : 𝒞 k ≤ h)
    (hsum : ∑ r ∈ V, (e r : ℝ) * 𝒞 (((d r + 1 : ℕ) : ℝ) * H r ^ 3) ≤ h) :
    1 ≤ bakerPbound n h L k V G H e ∧
      𝒞 (bakerPbound n h L k V G H e) ≤
        43 * (h : ℝ) * (k : ℝ) + (2 * M + 10) * (L : ℝ) * (h : ℝ) := by
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLk' : (L : ℝ) ≤ k := by exact_mod_cast hLk
  have hk : 1 ≤ k := hL.trans hLk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2LG : 1 ≤ 2 * (L : ℝ) * G := by nlinarith
  have hxb := estimates_log_x_bound h L k G h hh le_rfl hL hLk hG hlG hlk
  obtain ⟨hC1, hC⟩ := estimates_log_card_le h L n M hh hL hnM
  obtain ⟨hQ1, hQ⟩ := estimates_log_pi_le V n d H e (L * h) k M h hV hd hM hsum
  have he36 : 1 ≤ 𝒝 (36 * (h : ℝ)) := 𝔕 (by linarith)
  have hX1 := estimates_pow4_ge_one (𝒝 (36 * (h : ℝ))) 2 ((k : ℝ) + 1) (2 * (L : ℝ) * G)
    k ((L + 2) * ((h + 1) + h)) k k he36 (by norm_num) (by linarith) h2LG
  have hX := estimates_log_pow4 (𝒝 (36 * (h : ℝ))) 2 ((k : ℝ) + 1) (2 * (L : ℝ) * G)
    k ((L + 2) * ((h + 1) + h)) k k (𝒲 _) (by norm_num) (by linarith) (by linarith)
  rw [𝓼] at hX
  rw [bakerPbound]
  have hXQ := one_le_mul_of_one_le_of_one_le hX1 hQ1
  rw [max_eq_right hXQ]
  refine ⟨one_le_mul_of_one_le_of_one_le hC1 hXQ, ?_⟩
  rw [𝒯 (ne_of_gt (by linarith)) (ne_of_gt (by linarith)), 𝒯 (ne_of_gt (by linarith)) (ne_of_gt (by linarith)), hX]
  push_cast at hQ hxb ⊢
  nlinarith [mul_le_mul_of_nonneg_right hLk' (by linarith : (0 : ℝ) ≤ h)]

/-! ### The bounds `bakerUb` and `bakerErr` for the auxiliary function -/

-- HOL Light: Baker/estimates.ml, BAKER_UB_LOG_LE.
theorem baker_ub_log_le (n h L k : ℕ) (P Bb Lam : ℝ) (N : ℕ) (M : ℝ)
    (_ : 1 ≤ n) (hh : 1 ≤ h) (hL : 1 ≤ L) (hLk : L ≤ k) (hP : 1 ≤ P) (hBb : 1 ≤ Bb)
    (hLam : 1 ≤ Lam) (hLamM : Lam ≤ M) (hnM : (n : ℝ) ≤ M) (hMh : M ≤ h)
    (hlk : 𝒞 k ≤ h) (hlBb : 𝒞 Bb ≤ h)
    (hlP : 𝒞 P ≤ 43 * (h : ℝ) * (k : ℝ) + (2 * M + 10) * (L : ℝ) * (h : ℝ)) :
    𝒞 (bakerUb n h L k P Bb Lam N) ≤ bakerLu M L k h N := by
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLk' : (L : ℝ) ≤ k := by exact_mod_cast hLk
  have hk' : (1 : ℝ) ≤ k := by linarith
  have hN0 : (0 : ℝ) ≤ N := 𝒡 N
  have hlog : 𝒞 (2 * (k : ℝ) * Bb * Lam) ≤ 1 + 3 * h := by
    rw [𝒯 (ne_of_gt (by positivity)) (ne_of_gt (by linarith)), 𝒯 (ne_of_gt (by linarith)) (ne_of_gt (by linarith)), 𝒯 (by norm_num) (ne_of_gt (by linarith))]
    linarith [estimates_log_two_le_one, log_le_self Lam (by linarith)]
  have h1 : ((2 * k : ℕ) : ℝ) * 𝒞 (2 * (k : ℝ) * Bb * Lam) ≤
      ((2 * k : ℕ) : ℝ) * (1 + 3 * h) :=
    mul_le_mul_of_nonneg_left hlog (𝒡 _)
  have h2 := estimates_hnl_le h L n M hh hL hnM
  have h3 : ((L + 2 : ℕ) : ℝ) * ((N + h : ℕ) : ℝ) ≤ 3 * (L : ℝ) * N + 3 * (L : ℝ) * h := by
    push_cast
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * L - 2) (by linarith : (0 : ℝ) ≤ (N : ℝ) + h)]
  have h4 : (N : ℝ) * (L : ℝ) * (Lam + 1) ≤ (N : ℝ) * (L : ℝ) * (M + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [bakerUb, bakerLu, 𝒯 (ne_of_gt (by linarith)) (𝒲 _).ne', 𝓼]
  push_cast at h1 h2 h3 ⊢
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ k) (sub_nonneg.2 hh')]

-- HOL Light: Baker/estimates.ml, BAKER_ERR_LE_UB.
theorem baker_err_le_ub (n h L k : ℕ) (P Bb Lam d0 : ℝ) (N : ℕ) (hP : 0 ≤ P) (hd0 : 0 ≤ d0)
    (hNL : (N : ℝ) * (L : ℝ) * d0 ≤ 1) :
    bakerErr n h L k P Bb Lam d0 N ≤ 𝒝 1 * ((N : ℝ) * (L : ℝ) * d0) * bakerUb n h L k P Bb Lam N := by
  rw [bakerErr, bakerUb]
  set A : ℝ := (h : ℝ) + ((n + 1 : ℕ) : ℝ) * (L : ℝ) + ((L + 2 : ℕ) : ℝ) * ((N + h : ℕ) : ℝ) +
    ((2 * k : ℕ) : ℝ) * 𝒞 (2 * (k : ℝ) * Bb * Lam) with hA
  have hE : 𝒝 (A + (N : ℝ) * (L : ℝ) * (Lam + 1)) = 𝒝 (A + (N : ℝ) * (L : ℝ) * Lam) * 𝒝 ((N : ℝ) * (L : ℝ)) := by
    rw [← 𝒧]; congr 1; ring
  rw [hE]
  have h1 : 𝒝 ((N : ℝ) * (L : ℝ) * d0) ≤ 𝒝 1 * 𝒝 ((N : ℝ) * (L : ℝ)) := by
    rw [← 𝒧]
    apply 𝒬.2
    nlinarith [mul_nonneg (𝒡 N : (0 : ℝ) ≤ N) (𝒡 L : (0 : ℝ) ≤ L)]
  have h2 : 0 ≤ P * 𝒝 (A + (N : ℝ) * (L : ℝ) * Lam) * ((N : ℝ) * (L : ℝ) * d0) := by
    positivity
  calc P * 𝒝 (A + (N : ℝ) * (L : ℝ) * Lam) *
        ((N : ℝ) * (L : ℝ) * d0 * 𝒝 ((N : ℝ) * (L : ℝ) * d0))
      = P * 𝒝 (A + (N : ℝ) * (L : ℝ) * Lam) * ((N : ℝ) * (L : ℝ) * d0) * 𝒝 ((N : ℝ) * (L : ℝ) * d0) := by ring
    _ ≤ P * 𝒝 (A + (N : ℝ) * (L : ℝ) * Lam) * ((N : ℝ) * (L : ℝ) * d0) *
          (𝒝 1 * 𝒝 ((N : ℝ) * (L : ℝ))) := mul_le_mul_of_nonneg_left h1 h2
    _ = _ := by ring

/-! ### The Liouville bound of Lemma 5 -/

private theorem estimates_exp_ratio_lower (D Y lmin : ℝ) (k : ℕ) (nm Gn W : ℝ) (hl : 0 < lmin)
    (hnm : 0 < nm) (hGn : 0 < Gn)
    (hW : D * Y + (k : ℝ) * 𝒞 lmin⁻¹ + (k : ℝ) * 𝒞 nm + (k : ℝ) * 𝒞 Gn ≤ W) :
    𝒝 (-W) ≤ lmin ^ k * 𝒝 (-(D * Y)) / (nm ^ k * Gn ^ k) := by
  rw [ġ] at hW
  have h1 : lmin ^ k * 𝒝 (-(D * Y)) / (nm ^ k * Gn ^ k) = 𝒝 ((k : ℝ) * 𝒞 lmin + -(D * Y) -
        ((k : ℝ) * 𝒞 nm + (k : ℝ) * 𝒞 Gn)) := by
    rw [ĥ, 𝒧, 𝒧, 𝒪, 𝒪, 𝒪, 𝒾 hl, 𝒾 hnm, 𝒾 hGn]
  rw [h1]
  apply 𝒬.2
  linarith

private theorem estimates_liou5_log_le (n h L k : ℕ) (V : Finset ℕ) (G : ℝ) (H : ℕ → ℝ)
    (e d : ℕ → ℕ) (P : ℝ) (R : ℕ) (M : ℝ)
    (_ : 1 ≤ n) (hh : 1 ≤ h) (hR : h ≤ R) (hL : 1 ≤ L) (hLk : L ≤ k)
    (hV : 𝒜 1 n ⊆ V) (hd : ∀ r ∈ V, 1 ≤ d r ∧ 1 ≤ H r) (hG : 1 ≤ G) (hP : 1 ≤ P)
    (hnM : (n : ℝ) ≤ M) (hDM : ((∏ r ∈ V, d r : ℕ) : ℝ) ≤ M)
    (hM : ∑ r ∈ 𝒜 1 n, 𝒞 (((d r + 1 : ℕ) : ℝ) * H r ^ 3) ≤ M)
    (hMh : M ≤ h) (hlG : 𝒞 G ≤ h) (hlk : 𝒞 k ≤ h)
    (hsum : ∑ r ∈ V, (e r : ℝ) * 𝒞 (((d r + 1 : ℕ) : ℝ) * H r ^ 3) ≤ h)
    (hlP : 𝒞 P ≤ 43 * (h : ℝ) * (k : ℝ) + (2 * M + 10) * (L : ℝ) * (h : ℝ)) :
    𝒞 ((∏ r ∈ V, d r : ℕ) : ℝ) + 𝒞 (((bakerIndex h L n).card : ℝ) * P *
          (bakerNmax h R ^ k * 2 ^ ((L + 2) * ((R + 1) + h)) * ((k : ℝ) + 1) ^ k *
            (2 * (L : ℝ) * G) ^ k)) +
        ∑ r ∈ V, (((if r ∈ 𝒜 1 n then L * R else 0) + k * e r : ℕ) : ℝ) * 𝒞 (((d r + 1 : ℕ) : ℝ) * H r ^ 3) ≤
      (k : ℝ) * 𝒞 (bakerNmax h R) + 50 * (h : ℝ) * (k : ℝ) +
        (3 * M + 12) * (L : ℝ) * (h : ℝ) + (M + 9) * (L : ℝ) * (R : ℝ) := by
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLk' : (L : ℝ) ≤ k := by exact_mod_cast hLk
  have hk' : (1 : ℝ) ≤ k := by linarith
  have hnm1 := (baker_nmax_log h R hh).1
  have h2LG : 1 ≤ 2 * (L : ℝ) * G := by nlinarith
  obtain ⟨hC1, hC⟩ := estimates_log_card_le h L n M hh hL hnM
  have hxb := estimates_log_x_bound h L k G R hh hR hL hLk hG hlG hlk
  have hS := estimates_sum_if_le V n (L * R) k e
    (fun r => 𝒞 (((d r + 1 : ℕ) : ℝ) * H r ^ 3)) M h hV hM hsum
  have hD1 : (1 : ℝ) ≤ ((∏ r ∈ V, d r : ℕ) : ℝ) := by
    exact_mod_cast estimates_prod_pos V d fun r hr => (hd r hr).1
  have hlD : 𝒞 ((∏ r ∈ V, d r : ℕ) : ℝ) ≤ h :=
    le_trans (log_le_self _ (by linarith)) (by linarith)
  have hX1 := estimates_pow4_ge_one (bakerNmax h R) 2 ((k : ℝ) + 1) (2 * (L : ℝ) * G)
    k ((L + 2) * ((R + 1) + h)) k k hnm1 (by norm_num) (by linarith) h2LG
  have hX := estimates_log_pow4 (bakerNmax h R) 2 ((k : ℝ) + 1) (2 * (L : ℝ) * G)
    k ((L + 2) * ((R + 1) + h)) k k (by linarith) (by norm_num) (by linarith) (by linarith)
  rw [𝒯 (ne_of_gt (by nlinarith)) (ne_of_gt (by linarith)), 𝒯 (ne_of_gt (by linarith)) (ne_of_gt (by linarith)), hX]
  push_cast at hS hxb hlD ⊢
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ h) (sub_nonneg.2 hk')]

-- HOL Light: Baker/estimates.ml, BAKER_LIOU5_EXP_LOWER.
theorem baker_liou5_exp_lower (n h L k : ℕ) (V : Finset ℕ) (G : ℝ) (H : ℕ → ℝ)
    (e d : ℕ → ℕ) (P Gn lmin : ℝ) (R : ℕ) (M : ℝ)
    (_ : 1 ≤ n) (hh : 1 ≤ h) (hR : h ≤ R) (hL : 1 ≤ L) (hLk : L ≤ k)
    (hV : 𝒜 1 n ⊆ V) (hd : ∀ r ∈ V, 1 ≤ d r ∧ 1 ≤ H r) (hG : 1 ≤ G) (hP : 1 ≤ P)
    (hGn : 1 ≤ Gn) (hlmin : 0 < lmin) (_ : lmin ≤ 1)
    (hnM : (n : ℝ) ≤ M) (hDM : ((∏ r ∈ V, d r : ℕ) : ℝ) ≤ M)
    (hM : ∑ r ∈ 𝒜 1 n, 𝒞 (((d r + 1 : ℕ) : ℝ) * H r ^ 3) ≤ M)
    (hllmin : 𝒞 lmin⁻¹ ≤ M) (hMh : M ≤ h)
    (hlG : 𝒞 G ≤ h) (hlk : 𝒞 k ≤ h) (hlGn : 𝒞 Gn ≤ h)
    (hsum : ∑ r ∈ V, (e r : ℝ) * 𝒞 (((d r + 1 : ℕ) : ℝ) * H r ^ 3) ≤ h)
    (hlP : 𝒞 P ≤ 43 * (h : ℝ) * (k : ℝ) + (2 * M + 10) * (L : ℝ) * (h : ℝ)) :
    𝒝 (-(bakerLw M (∏ r ∈ V, d r) L k h R)) ≤
      lmin ^ k * bakerLiou5 n h L k V G H e d P R / (bakerNmax h R ^ k * Gn ^ k) := by
  obtain ⟨hnm1, hnml⟩ := baker_nmax_log h R hh
  have hk0 : (0 : ℝ) ≤ k := 𝒡 k
  have hD0 : (0 : ℝ) ≤ ((∏ r ∈ V, d r : ℕ) : ℝ) := 𝒡 _
  have hlog := estimates_liou5_log_le n h L k V G H e d P R M ‹_› hh hR hL hLk hV hd hG hP hnM hDM
    hM hMh hlG hlk hsum hlP
  have hDY := mul_le_mul_of_nonneg_left hlog hD0
  have h1 := mul_le_mul_of_nonneg_left (hllmin.trans hMh) hk0
  have h2 := mul_le_mul_of_nonneg_left hlGn hk0
  rw [bakerLiou5]
  apply estimates_exp_ratio_lower _ _ _ _ _ _ _ hlmin (by linarith) (by linarith)
  rw [bakerLw, hnml] at *
  nlinarith

/-! ### The Liouville bound of Lemma 7 -/

private theorem estimates_liou7_log_le (n h L k : ℕ) (d : ℕ → ℕ) (H : ℕ → ℝ) (P : ℝ)
    (X7 lmax : ℕ) (lk : ℝ) (V : Finset ℕ) (M : ℝ)
    (_ : 1 ≤ n) (hh : 1 ≤ h) (hX7 : h ≤ X7) (hL : 1 ≤ L) (hLk : L ≤ k)
    (hV : 𝒜 1 n ⊆ V) (hd : ∀ r ∈ V, 1 ≤ d r ∧ 1 ≤ H r) (hP : 1 ≤ P)
    (hnM : (n : ℝ) ≤ M) (hDM : ((∏ r ∈ V, d r : ℕ) : ℝ) ≤ M)
    (hM : ∑ r ∈ 𝒜 1 n, 𝒞 (((d r + 1 : ℕ) : ℝ) * H r ^ 3) ≤ M)
    (hMh : M ≤ h) (hlk : 𝒞 k ≤ h) (hlk' : 𝒞 k ≤ lk)
    (hlP : 𝒞 P ≤ 43 * (h : ℝ) * (k : ℝ) + (2 * M + 10) * (L : ℝ) * (h : ℝ)) :
    𝒞 ((∏ r ∈ 𝒜 1 n, k * d r : ℕ) : ℝ) + 𝒞 (((bakerIndex h L n).card : ℝ) *
          (P * (k : ℝ) ^ (2 * h * (L + 2)) * 2 ^ ((L + 2) * (X7 + h)))) +
        ∑ r ∈ 𝒜 1 n, ((L * lmax : ℕ) : ℝ) * 𝒞 (((k * d r + 1 : ℕ) : ℝ) * H r ^ 3) ≤
      ((n : ℝ) + 1) * (h : ℝ) + (3 * M + 12) * (L : ℝ) * (h : ℝ) + 43 * (h : ℝ) * (k : ℝ) +
        6 * (h : ℝ) * (L : ℝ) * lk + 6 * (L : ℝ) * (X7 : ℝ) +
        (L : ℝ) * (lmax : ℝ) * ((n : ℝ) * (lk + 1) + M) := by
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hX7' : (h : ℝ) ≤ X7 := by exact_mod_cast hX7
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLk' : (L : ℝ) ≤ k := by exact_mod_cast hLk
  have hk : 1 ≤ k := hL.trans hLk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlk0 : 0 ≤ 𝒞 k := 𝒼 hk'
  have hn0 : (0 : ℝ) ≤ n := 𝒡 n
  have hlmax0 : (0 : ℝ) ≤ lmax := 𝒡 lmax
  -- the first logarithm
  have hprod : (∏ r ∈ 𝒜 1 n, k * d r) = k ^ n * ∏ r ∈ 𝒜 1 n, d r := by
    rw [𝒷, 𝓈, 𝓋, 𝒴]
  have hDn1 : (1 : ℝ) ≤ ((∏ r ∈ 𝒜 1 n, d r : ℕ) : ℝ) := by
    exact_mod_cast estimates_prod_pos _ d fun r hr => (hd r (hV hr)).1
  have hDnV : ((∏ r ∈ 𝒜 1 n, d r : ℕ) : ℝ) ≤ ((∏ r ∈ V, d r : ℕ) : ℝ) := by
    exact_mod_cast estimates_prod_subset_le V n d hV fun r hr => (hd r hr).1
  have hA : 𝒞 ((∏ r ∈ 𝒜 1 n, k * d r : ℕ) : ℝ) ≤ ((n : ℝ) + 1) * (h : ℝ) := by
    rw [hprod, 𝓾, 𝓽, 𝒯 (ne_of_gt (pow_pos (by linarith) _)) (ne_of_gt (by linarith)), 𝒻]
    have h1 := mul_le_mul_of_nonneg_left hlk hn0
    have h2 := log_le_self ((∏ r ∈ 𝒜 1 n, d r : ℕ) : ℝ) (by linarith)
    linarith
  -- the second logarithm
  obtain ⟨hC1, hC⟩ := estimates_log_card_le h L n M hh hL hnM
  have hkp : (0 : ℝ) < (k : ℝ) ^ (2 * h * (L + 2)) := pow_pos (by linarith) _
  have h2p : (0 : ℝ) < 2 ^ ((L + 2) * (X7 + h)) := by positivity
  have hB : 𝒞 (((bakerIndex h L n).card : ℝ) *
      (P * (k : ℝ) ^ (2 * h * (L + 2)) * 2 ^ ((L + 2) * (X7 + h)))) = 𝒞 ((bakerIndex h L n).card : ℝ) + 𝒞 P +
        ((2 * h * (L + 2) : ℕ) : ℝ) * 𝒞 k +
        (((L + 2) * (X7 + h) : ℕ) : ℝ) * 𝒞 2 := by
    rw [𝒯 (ne_of_gt (by linarith))
        (ne_of_gt (mul_pos (mul_pos (by linarith) hkp) h2p)), 𝒯 (ne_of_gt (mul_pos (by linarith) hkp)) h2p.ne', 𝒯 (ne_of_gt (by linarith)) hkp.ne', 𝒻, 𝒻]
    ring
  have hB1 : ((2 * h * (L + 2) : ℕ) : ℝ) * 𝒞 k ≤ 6 * (h : ℝ) * (L : ℝ) * lk := by
    have h1 : ((2 * h * (L + 2) : ℕ) : ℝ) ≤ 6 * (h : ℝ) * (L : ℝ) := by
      push_cast
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ h) (sub_nonneg.2 hL')]
    calc ((2 * h * (L + 2) : ℕ) : ℝ) * 𝒞 k
        ≤ ((2 * h * (L + 2) : ℕ) : ℝ) * lk := mul_le_mul_of_nonneg_left hlk' (𝒡 _)
      _ ≤ 6 * (h : ℝ) * (L : ℝ) * lk := mul_le_mul_of_nonneg_right h1 (by linarith)
  have hB2 : (((L + 2) * (X7 + h) : ℕ) : ℝ) * 𝒞 2 ≤ 6 * (L : ℝ) * (X7 : ℝ) := by
    have h1 : (((L + 2) * (X7 + h) : ℕ) : ℝ) ≤ 6 * (L : ℝ) * (X7 : ℝ) := by
      push_cast
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * L - 2)
          (by linarith : (0 : ℝ) ≤ (X7 : ℝ) + h),
        mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * (L : ℝ)) (sub_nonneg.2 hX7')]
    calc (((L + 2) * (X7 + h) : ℕ) : ℝ) * 𝒞 2
        ≤ (((L + 2) * (X7 + h) : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left estimates_log_two_le_one (𝒡 _)
      _ ≤ 6 * (L : ℝ) * (X7 : ℝ) := by linarith
  -- the sum
  have hS : ∑ r ∈ 𝒜 1 n, ((L * lmax : ℕ) : ℝ) * 𝒞 (((k * d r + 1 : ℕ) : ℝ) * H r ^ 3) ≤
      (L : ℝ) * (lmax : ℝ) * ((n : ℝ) * (lk + 1) + M) := by
    rw [← 𝒨, 𝓾]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc ∑ r ∈ 𝒜 1 n, 𝒞 (((k * d r + 1 : ℕ) : ℝ) * H r ^ 3)
        ≤ ∑ r ∈ 𝒜 1 n, ((lk + 1) + 𝒞 (((d r + 1 : ℕ) : ℝ) * H r ^ 3)) := 𝒹 fun r hr =>
            estimates_log_kd_le k (d r) (H r) lk hk (hd r (hV hr)).2 hlk'
      _ ≤ (n : ℝ) * (lk + 1) + M := by
          rw [𝓢, 𝓪, 𝓋, 𝒴,
            nsmul_eq_mul]
          linarith
  rw [hB]
  linarith

-- HOL Light: Baker/estimates.ml, BAKER_LIOU7_EXP_LOWER.
theorem baker_liou7_exp_lower (n h L k : ℕ) (d : ℕ → ℕ) (H : ℕ → ℝ) (P : ℝ)
    (X7 lmax : ℕ) (lk : ℝ) (V : Finset ℕ) (M : ℝ)
    (_ : 1 ≤ n) (hh : 1 ≤ h) (hX7 : h ≤ X7) (hL : 1 ≤ L) (hLk : L ≤ k)
    (hV : 𝒜 1 n ⊆ V) (hd : ∀ r ∈ V, 1 ≤ d r ∧ 1 ≤ H r) (hP : 1 ≤ P)
    (hnM : (n : ℝ) ≤ M) (hDM : ((∏ r ∈ V, d r : ℕ) : ℝ) ≤ M)
    (hM : ∑ r ∈ 𝒜 1 n, 𝒞 (((d r + 1 : ℕ) : ℝ) * H r ^ 3) ≤ M)
    (hMh : M ≤ h) (hlk : 𝒞 k ≤ h) (hlk' : 𝒞 k ≤ lk)
    (hlP : 𝒞 P ≤ 43 * (h : ℝ) * (k : ℝ) + (2 * M + 10) * (L : ℝ) * (h : ℝ)) :
    𝒝 (-(bakerL7 M (∏ r ∈ V, d r) n L k h X7 lmax lk)) ≤
      bakerLiou7 n h L k d H P X7 lmax := by
  have hlog := estimates_liou7_log_le n h L k d H P X7 lmax lk V M ‹_› hh hX7 hL hLk hV hd hP hnM
    hDM hM hMh hlk hlk' hlP
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hL.trans hLk
  have hlk0 : 0 ≤ lk := le_trans (𝒼 hk') hlk'
  have hM0 : 0 ≤ M := le_trans (𝒡 n) hnM
  rw [bakerLiou7, bakerL7]
  set B : ℝ := ((n : ℝ) + 1) * (h : ℝ) + (3 * M + 12) * (L : ℝ) * (h : ℝ) +
    43 * (h : ℝ) * (k : ℝ) + 6 * (h : ℝ) * (L : ℝ) * lk + 6 * (L : ℝ) * (X7 : ℝ) +
    (L : ℝ) * (lmax : ℝ) * ((n : ℝ) * (lk + 1) + M) with hBdef
  have hB0 : 0 ≤ B := by rw [hBdef]; positivity
  have hprod : ((∏ r ∈ 𝒜 1 n, k * d r : ℕ) : ℝ) ≤
      ((∏ r ∈ V, d r : ℕ) : ℝ) * (k : ℝ) ^ n := by
    have h1 : (∏ r ∈ 𝒜 1 n, k * d r) = (∏ r ∈ 𝒜 1 n, d r) * k ^ n := by
      rw [𝒷, 𝓈, 𝓋, 𝒴, mul_comm]
    rw [h1]
    exact_mod_cast 𝒺 _
      (estimates_prod_subset_le V n d hV fun r hr => (hd r hr).1)
  apply 𝒬.2
  apply neg_le_neg
  calc _ ≤ ((∏ r ∈ 𝒜 1 n, k * d r : ℕ) : ℝ) * B :=
        mul_le_mul_of_nonneg_left hlog (𝒡 _)
    _ ≤ ((∏ r ∈ V, d r : ℕ) : ℝ) * (k : ℝ) ^ n * B := mul_le_mul_of_nonneg_right hprod hB0

end RiemannMasullo.Baker

end

-- Siegel
section

/-! # Siegel lemma, over the integers and for algebraic coefficients

Ported from HOL Light, Baker/siegel.ml (jrh13/hol-light, commit 1a0c0e6). -/

namespace RiemannMasullo.Baker

section
open Finset

local instance {α β : Type*} [Fintype α] [Fintype β] : SeminormedAddCommGroup (Matrix α β ℤ) :=
  Matrix.seminormedAddCommGroup

-- The exponent in Mathlib's Siegel bound is at most one when there
-- are at least twice as many unknowns as equations.
theorem siegel_lemma_half {E J : Type*} (u : E → J → ℤ) (eqs : Finset E) (unk : Finset J)
    (U : ℝ) (hunk : unk ≠ ∅) (hU : 1 ≤ U)
    (hu : ∀ i ∈ eqs, ∀ j ∈ unk, |(u i j : ℝ)| ≤ U)
    (hcard : 2 * eqs.card ≤ unk.card) :
    ∃ x : J → ℤ, (∀ j ∈ unk, |(x j : ℝ)| ≤ (unk.card : ℝ) * U) ∧ ¬ (∀ j ∈ unk, x j = 0) ∧
      ∀ i ∈ eqs, ∑ j ∈ unk, u i j * x j = 0 := by
  classical
  obtain ⟨j₀, hj₀⟩ := 𝔑.mpr hunk
  have positive : 0 < unk.card := 𝕉.mpr ⟨j₀, hj₀⟩
  have one : (1 : ℝ) ≤ (unk.card : ℝ) := by exact_mod_cast positive
  have boundOne : (1 : ℝ) ≤ (unk.card : ℝ) * U := one_le_mul_of_one_le_of_one_le one hU
  rcases eqs.eq_empty_or_nonempty with empty | nonempty
  · refine ⟨fun _ => 1, fun _ _ => by simpa, fun h => one_ne_zero (h j₀ hj₀), ?_⟩
    simp [empty]
  let A : Matrix eqs unk ℤ := fun i j => u i j
  have eqCount : 0 < 𝔛 eqs := by simpa using nonempty.card_pos
  have count : 𝔛 eqs < 𝔛 unk := by
    rw [𝔌, 𝔌]
    omega
  have A_bound : ‖A‖ ≤ U := by
    rw [Matrix.norm_le_iff (zero_le_one.trans hU)]
    exact fun i j => by simpa only [𝕔] using hu i i.2 j j.2
  obtain ⟨t, nonzero, kernel, normBound⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A count eqCount
  simp only [𝔌] at normBound
  have twice : 2 * (eqs.card : ℝ) ≤ (unk.card : ℝ) := by exact_mod_cast hcard
  have eqPos : (0 : ℝ) < eqs.card := by exact_mod_cast nonempty.card_pos
  have denom : 0 < (unk.card : ℝ) - eqs.card := by linarith
  have exponent : (eqs.card : ℝ) / ((unk.card : ℝ) - eqs.card) ≤ 1 := by
    rw [div_le_iff₀ denom]
    linarith
  have coordinate (j : unk) : |(t j : ℝ)| ≤ (unk.card : ℝ) * U := calc
    _ ≤ ‖t‖ := by simpa only [𝕔] using norm_le_pi_norm t j
    _ ≤ _ := normBound
    _ ≤ ((unk.card : ℝ) * max 1 ‖A‖) ^ (1 : ℝ) := ĝ (one_le_mul_of_one_le_of_one_le one (le_max_left ..)) exponent
    _ ≤ _ := by
      rw [Ĝ]
      exact mul_le_mul_of_nonneg_left (max_le hU A_bound) (𝒡 _)
  let x (j : J) := if hj : j ∈ unk then t ⟨j, hj⟩ else 0
  have on (j : unk) : x j = t j := dif_pos j.2
  refine ⟨x, (fun j hj => by simpa only [on ⟨j, hj⟩] using coordinate ⟨j, hj⟩),
    (fun zero => nonzero (funext fun j => (on j).symm.trans (zero j j.2))), fun i hi => ?_⟩
  have equation := congrFun kernel ⟨i, hi⟩
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at equation
  rw [← 𝔅 unk]
  simpa only [on] using equation

/-- Siegel's lemma with rational coefficients uses one integer equation per input equation. -/
theorem algebraic_siegel_linear {E J : Type*} {V : Finset ℕ} {n : ℕ → ℕ} {B : ℝ}
    (g : E → J → (ℕ → ℂ) → ℂ) (eqs : Finset E) (unk : Finset J)
    (theta : ℕ → ℂ) (a : ℕ → ℕ → ℤ) (d : ℕ → ℕ) (H : ℕ → ℝ)
    (hunk : unk ≠ ∅)
    (data : ∀ r ∈ V, 1 ≤ d r ∧ (∀ j, |(a r j : ℝ)| ≤ H r) ∧ a r (d r) ≠ 0 ∧
      ∑ j ∈ range (d r + 1), (a r j : ℂ) * theta r ^ j = 0)
    (poly : ∀ i ∈ eqs, ∀ j ∈ unk, intpoly V n B (g i j))
    (hcard : 2 * ((∏ r ∈ V, d r) * eqs.card) ≤ unk.card)
    (linear : ∀ r ∈ V, d r = 1) :
    ∃ x : J → ℤ,
      (∀ j ∈ unk, |(x j : ℝ)| ≤
        (unk.card : ℝ) * max 1 (B * ∏ r ∈ V, (2 * H r) ^ n r)) ∧
      ¬ (∀ j ∈ unk, x j = 0) ∧
      ∀ i ∈ eqs, ∑ j ∈ unk, (x j : ℂ) * g i j theta = 0 := by
  classical
  let p := fun r => -a r 0
  let q := fun r => a r 1
  let denominator := ∏ r ∈ V, (q r : ℂ) ^ n r
  have qne (r : ℕ) (hr : r ∈ V) : q r ≠ 0 := by
    simpa only [q, linear r hr] using (data r hr).2.2.1
  have roots (r : ℕ) (hr : r ∈ V) : theta r = (p r : ℂ) / q r :=
    linear_root_as_fraction (linear r hr) (data r hr).2.2.1 (data r hr).2.2.2
  have clear (i : E) (j : J) : ∃ v : ℤ, i ∈ eqs → j ∈ unk →
      |(v : ℝ)| ≤ B * ∏ r ∈ V, H r ^ n r ∧
      (v : ℂ) = denominator * g i j theta := by
    by_cases inside : i ∈ eqs ∧ j ∈ unk
    · have poly' := poly i inside.1 j inside.2
      obtain ⟨v, size, eq⟩ := intpoly_rational_scaled_value p q H poly'
        (fun r hr => ⟨qne r hr, by simpa [p] using (data r hr).2.1 0, (data r hr).2.1 1⟩)
      exact ⟨v, fun _ _ => ⟨size, eq.trans (congrArg (denominator * ·)
        (intpoly_eq_on poly' fun r hr => (roots r hr).symm))⟩⟩
    · exact ⟨0, fun hi hj => (inside ⟨hi, hj⟩).elim⟩
  choose coefficient coef using clear
  have degreeProduct : (∏ r ∈ V, d r) = 1 := prod_eq_one linear
  rw [degreeProduct, one_mul] at hcard
  have heightNonneg (r : ℕ) (hr : r ∈ V) : 0 ≤ H r := (abs_nonneg _).trans ((data r hr).2.1 1)
  have scaleBound : ∏ r ∈ V, H r ^ n r ≤ ∏ r ∈ V, (2 * H r) ^ n r := by
    apply prod_le_prod
    · exact fun r hr => pow_nonneg (heightNonneg r hr) _
    · exact fun r hr => pow_le_pow_left₀ (heightNonneg r hr) (by linarith [heightNonneg r hr]) _
  obtain ⟨x, size, nonzero, equations⟩ :=
    siegel_lemma_half coefficient eqs unk (max 1 (B * ∏ r ∈ V, (2 * H r) ^ n r))
      hunk (le_max_left _ _) (fun i hi j hj => le_max_of_le_right
        ((coef i j hi hj).1.trans (mul_le_mul_of_nonneg_left scaleBound (intpoly_bound_pos (poly i hi j hj))))) hcard
  have denomNe : denominator ≠ 0 := prod_ne_zero_iff.mpr fun r hr =>
    pow_ne_zero _ (𝓁.mpr (qne r hr))
  refine ⟨x, size, nonzero, fun i hi => (mul_eq_zero.mp ?_).resolve_left denomNe⟩
  have h := congrArg (fun c : ℤ => (c : ℂ)) (equations i hi)
  push_cast at h
  rw [mul_sum]
  convert h using 1
  refine sum_congr rfl fun j hj => ?_
  rw [(coef i j hi hj).2]
  ring
end
end RiemannMasullo.Baker

end

-- AuxArith
section

/-! # Arithmetic of the auxiliary function: Baker Lemmas 4, 5 and 7

Ported from HOL Light, Baker/aux_arith.ml (jrh13/hol-light, commit 1a0c0e6).

The algebraic counterpart of the auxiliary function at an integer point `l`, multiplied by the
denominators `N ^ m 0 * g_n ^ |m|`, is an integer polynomial expression (`intpoly`) in the
algebraic numbers involved, with explicit bounds. The Siegel lemma then gives Lemma 4, and the
Liouville inequality gives the second parts of Lemma 5 and of Lemma 7.

Products of real and complex numbers are written as the HOL text reads, with Lean's
association (to the left), as in `CoreBounds.lean`. `CARD_BAKER_INDEX` of the HOL file is
`card_baker_index` in `Auxiliary.lean`. -/

namespace RiemannMasullo.Baker

/-! ### Rearranging the algebraic term -/

-- HOL Light: Baker/aux_arith.ml, CEXP_LINEAR_COMBINATION_NUM.
theorem cexp_linear_combination_num (s : Finset ℕ) (lg : ℕ → ℂ) (mu : ℕ → ℕ) (l : ℕ) :
    𝒥 ((l : ℂ) * ∑ r ∈ s, (mu r : ℂ) * lg r) =
      ∏ r ∈ s, 𝒥 (lg r) ^ (mu r * l) := by
  rw [𝒨, 𝕄]
  refine 𝒩 rfl fun r _ => ?_
  rw [← 𝓲]
  congr 1
  push_cast
  ring

private theorem auxArith_sum_range (n : ℕ) (m : ℕ → ℕ) :
    ∑ i ∈ 𝒠 (n - 1 + 1), m i = m 0 + ∑ i ∈ 𝒜 1 (n - 1), m i := by
  have hI : 𝔔 (0 + 1) (n - 1 + 1) = 𝒜 1 (n - 1) := by
    ext r
    simp only [𝔗, 𝒤]
    omega
  rw [𝔆, 𝓫 (by omega), hI]

-- When the linear form has no constant term, only the highest derivative survives.
private theorem baker_algterm_rearrange (n h : ℕ) (beta lg theta gg : ℕ → ℂ) (N l : ℕ)
    (m : ℕ → ℕ) (a b : ℕ) (mu : ℕ → ℕ) (hn : 1 ≤ n)
    (htheta : ∀ r ∈ 𝒜 1 n, theta r = 𝒥 (lg r))
    (hbeta : ∀ j, j < n → beta j * gg n = -(gg j)) (beta_zero : beta 0 = 0) :
    (N : ℂ) ^ m 0 * gg n ^ (∑ i ∈ 𝒠 (n - 1 + 1), m i) *
        bakerAlgterm n h (fun _ => 1) beta lg m (a, b, mu) (l : ℂ) =
      ((N : ℂ) ^ m 0 * iteratedDeriv (m 0) (feldmanBasis h a b) (l : ℂ) * gg n ^ m 0) *
        (∏ r ∈ 𝒜 1 (n - 1), ((mu r : ℂ) * gg n - (mu n : ℂ) * gg r) ^ m r) *
        ∏ r ∈ 𝒜 1 n, theta r ^ (mu r * l) := by
  have hexp : 𝒥 ((l : ℂ) * ∑ r ∈ 𝒜 1 n, (mu r : ℂ) * lg r) =
      ∏ r ∈ 𝒜 1 n, theta r ^ (mu r * l) := by
    rw [cexp_linear_combination_num]
    exact 𝒩 rfl fun r hr => by rw [htheta r hr]
  have hprod : gg n ^ (∑ i ∈ 𝒜 1 (n - 1), m i) *
      ∏ r ∈ 𝒜 1 (n - 1), bakerGamma n beta mu r ^ m r =
      ∏ r ∈ 𝒜 1 (n - 1), ((mu r : ℂ) * gg n - (mu n : ℂ) * gg r) ^ m r := by
    rw [← 𝓚, ← 𝒷]
    refine 𝒩 rfl fun r hr => ?_
    rw [← mul_pow]
    congr 1
    have relation := hbeta r (by have := 𝒤.mp hr; omega)
    simp only [bakerGamma]
    linear_combination (mu n : ℂ) * relation
  have derivative :
      (∑ j ∈ 𝒠 (m 0 + 1), ((m 0).choose j : ℂ) *
        (iteratedDeriv j (feldmanBasis h a b) (l : ℂ) * ((mu n : ℂ) * beta 0) ^ (m 0 - j))) =
        iteratedDeriv (m 0) (feldmanBasis h a b) (l : ℂ) := by
    rw [𝓭 (m 0)]
    · simp [beta_zero]
    · intro j hj ne
      have lower := 𝒱.mp hj
      simp [beta_zero, zero_pow (show m 0 - j ≠ 0 by omega)]
    · simp
  simp only [bakerAlgterm, 𝔐, one_mul]
  rw [derivative, hexp, auxArith_sum_range, pow_add, ← hprod]
  ring


-- HOL Light: Baker/aux_arith.ml, BAKER_GAMMAPROD_INTPOLY.
theorem baker_gammaprod_intpoly (L : ℕ) (g : ℕ → (ℕ → ℂ) → ℂ) (V : Finset ℕ) (e : ℕ → ℕ)
    (G : ℝ) (n : ℕ) (m mu : ℕ → ℕ) (hn : 1 ≤ n) (hL : 1 ≤ L) (hG : 1 ≤ G)
    (hg : ∀ j, j ≤ n → intpoly V e G (g j)) (hmu : ∀ r ∈ 𝒜 1 n, mu r ≤ L) :
    intpoly V (fun r => (∑ i ∈ 𝒜 1 (n - 1), m i) * e r)
      ((2 * (L : ℝ) * G) ^ (∑ i ∈ 𝒜 1 (n - 1), m i))
      (fun x => ∏ r ∈ 𝒜 1 (n - 1),
        ((mu r : ℂ) * g n x - (mu n : ℂ) * g r x) ^ m r) := by
  have hG0 : 0 ≤ G := by linarith
  have _hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hmun : (mu n : ℝ) ≤ L := by
    exact_mod_cast hmu n (𝒤.mpr ⟨hn, le_rfl⟩)
  have hP := intpoly_cproduct (V := V) (t := 𝒜 1 (n - 1))
    (n := fun i r => m i * e r)
    (b := fun i => ((mu i : ℝ) * G + (mu n : ℝ) * G) ^ m i)
    (g := fun i x => ((mu i : ℂ) * g n x - (mu n : ℂ) * g i x) ^ m i)
    (fun i hi => intpoly_pow (intpoly_sub (intpoly_num_mul (mu i) (hg n le_rfl))
      (intpoly_num_mul (mu n) (hg i (by have := 𝒤.mp hi; omega)))) (m i))
  refine intpoly_mono hP (fun r _ => le_of_eq (𝓅 _ _ _).symm) ?_
  rw [← 𝓚]
  refine 𝒰 (fun i _ => by positivity) fun i hi => ?_
  have hmui : (mu i : ℝ) ≤ L := by
    exact_mod_cast hmu i (by
      have := 𝒤.mp hi
      exact 𝒤.mpr ⟨this.1, by omega⟩)
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have h1 : (mu i : ℝ) * G ≤ L * G := mul_le_mul_of_nonneg_right hmui hG0
  have h2 : (mu n : ℝ) * G ≤ L * G := mul_le_mul_of_nonneg_right hmun hG0
  linarith

/-! ### `N ^ m 0 * g_n ^ |m|` times the algebraic term is an `intpoly` in `theta` -/

-- HOL Light: Baker/aux_arith.ml, BAKER_ALGTERM_INTPOLY.
theorem baker_algterm_intpoly (n h L : ℕ) (beta lg theta : ℕ → ℂ) (V : Finset ℕ)
    (g : ℕ → (ℕ → ℂ) → ℂ) (e : ℕ → ℕ) (G : ℝ) (N l : ℕ) (m : ℕ → ℕ) (a b : ℕ) (mu : ℕ → ℕ)
    (hn : 1 ≤ n) (hL : 1 ≤ L) (hG : 1 ≤ G) (hV : 𝒜 1 n ⊆ V)
    (htheta : ∀ r ∈ 𝒜 1 n, theta r = 𝒥 (lg r))
    (hg : ∀ j, j ≤ n → intpoly V e G (g j))
    (hbeta : ∀ j, j < n → beta j * g n theta = -(g j theta))
    (beta_zero : beta 0 = 0)
    (hdiv : ∀ i, 1 ≤ i → i ≤ h → (l + i) ∣ N)
    (hx : (a, b, mu) ∈ bakerIndex h L n) :
    ∃ psi : (ℕ → ℂ) → ℂ,
      intpoly V (fun r => (if r ∈ 𝒜 1 n then L * l else 0) +
          (∑ i ∈ 𝒠 (n - 1 + 1), m i) * e r)
        ((N : ℝ) ^ m 0 * 2 ^ ((L + 2) * ((l + 1) + h)) * ((m 0 : ℝ) + 1) ^ m 0 *
          (2 * (L : ℝ) * G) ^ (∑ i ∈ 𝒠 (n - 1 + 1), m i)) psi ∧
      psi theta = (N : ℂ) ^ m 0 * g n theta ^ (∑ i ∈ 𝒠 (n - 1 + 1), m i) *
        bakerAlgterm n h (fun _ => 1) beta lg m (a, b, mu) (l : ℂ) := by
  obtain ⟨hah, hbL, hmu, -⟩ := mem_bakerIndex.mp hx
  obtain ⟨integer, integral⟩ := feldman_basis_deriv_integer h a b l N hah.le hdiv (m 0)
  have integral_derivative :
      (N : ℂ) ^ m 0 * iteratedDeriv (m 0) (feldmanBasis h a b) (l : ℂ) =
        ((m 0).factorial * integer : ℤ) := by
    push_cast
    have nz : (((m 0).factorial : ℕ) : ℂ) ≠ 0 := 𝒭.mpr (𝒸 _)
    rw [← mul_div_assoc] at integral
    exact (div_eq_iff nz).mp integral |>.trans (mul_comm _ _)
  have integral_bound :
      |(integer : ℝ)| ≤ (N : ℝ) ^ m 0 * 2 ^ ((L + 2) * ((l + 1) + h)) := by
    have derivative := feldman_basis_deriv_bound_uniform h L a b (m 0) (l : ℂ) (l + 1) hah hbL (by simp)
    rw [← 𝒵, ← integral, norm_mul, norm_pow, 𝒣]
    exact mul_le_mul_of_nonneg_left derivative (by positivity)
  have factBound : ((m 0).factorial : ℝ) ≤ ((m 0 : ℝ) + 1) ^ m 0 := by
    have step : ((m 0).factorial : ℝ) ≤ (m 0 : ℝ) ^ m 0 := by exact_mod_cast fact_le_pow (m 0) (m 0) le_rfl
    exact step.trans (pow_le_pow_left₀ (𝒡 _) (by linarith) _)
  have gBound : G ≤ 2 * (L : ℝ) * G := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  have polynomial := intpoly_cmul ((m 0).factorial * integer : ℤ) (intpoly_pow (hg n le_rfl) (m 0))
  have h1 : intpoly V (fun r => m 0 * e r)
      ((N : ℝ) ^ m 0 * 2 ^ ((L + 2) * ((l + 1) + h)) * ((m 0 : ℝ) + 1) ^ m 0 *
        (2 * (L : ℝ) * G) ^ m 0)
      (fun x => (((m 0).factorial * integer : ℤ) : ℂ) * g n x ^ m 0) := by
    refine intpoly_mono polynomial (fun _ _ => le_rfl) ?_
    rw [𝓆, abs_mul, 𝓯, abs_of_nonneg (𝒡 _), mul_comm _ |(integer : ℝ)|]
    gcongr
  have h2 := baker_gammaprod_intpoly L g V e G n m mu hn hL hG hg hmu
  have h3 := intpoly_monomial (V := V) (s := 𝒜 1 n) (fun r => mu r * l) hV
  refine ⟨_, intpoly_mono (intpoly_mul (intpoly_mul h1 h2) h3) (fun r _ => ?_) ?_, ?_⟩
  · rw [auxArith_sum_range, 𝕣]
    split_ifs with hr
    · have := 𝒺 l (hmu r hr)
      omega
    · omega
  · rw [auxArith_sum_range, pow_add]
    apply le_of_eq
    ring
  · rw [← integral_derivative]
    exact (baker_algterm_rearrange n h beta lg theta (fun j => g j theta) N l m a b mu hn htheta
      hbeta beta_zero).symm


/-! ### Baker Lemma 4, arithmetic part -/

-- HOL Light: Baker/aux_arith.ml, BAKER_ALGTERM_LINEAR.
theorem baker_algterm_linear (n h : ℕ) (p : ℕ × ℕ × (ℕ → ℕ) → ℤ) (beta lg : ℕ → ℂ)
    (m : ℕ → ℕ) (x : ℕ × ℕ × (ℕ → ℕ)) (z : ℂ) :
    bakerAlgterm n h p beta lg m x z =
      ((p x : ℤ) : ℂ) * bakerAlgterm n h (fun _ => 1) beta lg m x z := by
  simp only [bakerAlgterm, 𝔐, one_mul]

-- HOL Light: Baker/aux_arith.ml, BAKER_ALGTERM_RESTRICT.
theorem baker_algterm_restrict (n h : ℕ) (p : ℕ × ℕ × (ℕ → ℕ) → ℤ) (beta lg : ℕ → ℂ)
    (m : ℕ → ℕ) (x : ℕ × ℕ × (ℕ → ℕ)) (z : ℂ) :
    bakerAlgterm n h p beta lg (fun i => if i ∈ 𝒠 (n - 1 + 1) then m i else 0) x z =
      bakerAlgterm n h p beta lg m x z := by
  have h0 : (0 : ℕ) ∈ 𝒠 (n - 1 + 1) := 𝒱.mpr (by omega)
  have hprod : ∏ r ∈ 𝒜 1 (n - 1),
        bakerGamma n beta x.2.2 r ^ (if r ∈ 𝒠 (n - 1 + 1) then m r else 0) =
      ∏ r ∈ 𝒜 1 (n - 1), bakerGamma n beta x.2.2 r ^ m r := 𝒩 rfl fun r hr => by
      rw [if_pos (𝒱.mpr (by have := 𝒤.mp hr; omega))]
  simp only [bakerAlgterm, if_pos h0, hprod]

-- HOL Light: Baker/aux_arith.ml, BAKER_ALG_RESTRICT.
theorem baker_alg_restrict (n h L : ℕ) (p : ℕ × ℕ × (ℕ → ℕ) → ℤ) (beta lg : ℕ → ℂ)
    (m : ℕ → ℕ) (z : ℂ) :
    bakerAlg n h L p beta lg (fun i => if i ∈ 𝒠 (n - 1 + 1) then m i else 0) z =
      bakerAlg n h L p beta lg m z := by
  simp only [bakerAlg, baker_algterm_restrict]

-- HOL Light: Baker/aux_arith.ml, NSUM_RESTRICTION.
theorem nsum_restriction (s : Finset ℕ) (m : ℕ → ℕ) :
    ∑ i ∈ s, (if i ∈ s then m i else 0) = ∑ i ∈ s, m i := 𝒢 rfl fun i hi => by rw [if_pos hi]

/-- HOL Light: Baker/aux_arith.ml, BAKER_LEMMA4_ARITH. Baker's Lemma 4, arithmetic part: there
are integers `p x`, not all zero and of controlled size, such that the algebraic counterpart of
the auxiliary function vanishes at `l = 1, …, h` for all `m` with `|m| ≤ k`. -/
theorem baker_lemma4_arith (n h L k : ℕ) (beta lg theta : ℕ → ℂ) (V : Finset ℕ)
    (g : ℕ → (ℕ → ℂ) → ℂ) (e : ℕ → ℕ) (G : ℝ) (N : ℕ) (a : ℕ → ℕ → ℤ) (d : ℕ → ℕ)
    (H : ℕ → ℝ)
    (hn : 1 ≤ n) (hL : 1 ≤ L) (hh : 1 ≤ h) (hG : 1 ≤ G) (hV : 𝒜 1 n ⊆ V)
    (htheta : ∀ r ∈ 𝒜 1 n, theta r = 𝒥 (lg r))
    (hg : ∀ j, j ≤ n → intpoly V e G (g j))
    (hgn : g n theta ≠ 0)
    (hbeta : ∀ j, j < n → beta j * g n theta = -(g j theta))
    (beta_zero : beta 0 = 0)
    (linear : ∀ r ∈ V, d r = 1)
    (ha : ∀ r ∈ V, 1 ≤ d r ∧ (∀ j, |(a r j : ℝ)| ≤ H r) ∧ a r (d r) ≠ 0 ∧
      ∑ j ∈ 𝒠 (d r + 1), (a r j : ℂ) * theta r ^ j = 0)
    (hN : N ≠ 0) (hdiv : ∀ i, 1 ≤ i → i ≤ 2 * h → i ∣ N)
    (hcount : 2 * (∏ r ∈ V, d r) * (k + 1) ^ n ≤ (L + 1) * (L + 1) ^ n) :
    ∃ p : ℕ × ℕ × (ℕ → ℕ) → ℤ,
      (∀ x ∈ bakerIndex h L n, |(p x : ℝ)| ≤ ((bakerIndex h L n).card : ℝ) *
        max 1 (((N : ℝ) ^ k * 2 ^ ((L + 2) * ((h + 1) + h)) * ((k : ℝ) + 1) ^ k *
            (2 * (L : ℝ) * G) ^ k) *
          ∏ r ∈ V, (2 * H r) ^ ((if r ∈ 𝒜 1 n then L * h else 0) + k * e r))) ∧
      ¬ (∀ x ∈ bakerIndex h L n, p x = 0) ∧
      ∀ (l : ℕ) (m : ℕ → ℕ), 1 ≤ l → l ≤ h → ∑ i ∈ 𝒠 (n - 1 + 1), m i ≤ k →
        bakerAlg n h L p beta lg m (l : ℂ) = 0 := by
  classical
  obtain ⟨Mset, hMset⟩ : ∃ Mset : Finset (ℕ → ℕ), Mset =
      (cartesianProduct (𝒠 (n - 1 + 1)) fun _ => 𝒠 (k + 1)).filter
        fun m => ∑ i ∈ 𝒠 (n - 1 + 1), m i ≤ k := ⟨_, rfl⟩
  have hMcard : Mset.card ≤ (k + 1) ^ n := by
    rw [hMset]
    refine (Ĕ _ _).trans ?_
    rw [card_cartesian_product]
    simp [𝓀 hn]
  obtain ⟨eqs, heqs⟩ : ∃ eqs : Finset (ℕ × (ℕ → ℕ)), eqs = 𝒜 1 h ×ˢ Mset := ⟨_, rfl⟩
  have hecard : eqs.card ≤ h * (k + 1) ^ n := by
    rw [heqs, Đ, 𝓋, 𝒴]
    exact 𝒦 h hMcard
  obtain ⟨nexp, hnexp⟩ : ∃ nexp : ℕ → ℕ, nexp =
      fun r => (if r ∈ 𝒜 1 n then L * h else 0) + k * e r := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (N : ℝ) ^ k * 2 ^ ((L + 2) * ((h + 1) + h)) *
      ((k : ℝ) + 1) ^ k * (2 * (L : ℝ) * G) ^ k := ⟨_, rfl⟩
  have hex : ∀ (i : ℕ × (ℕ → ℕ)) (x : ℕ × ℕ × (ℕ → ℕ)), ∃ psi : (ℕ → ℂ) → ℂ,
      i ∈ eqs → x ∈ bakerIndex h L n →
        intpoly V nexp B psi ∧
        psi theta = (N : ℂ) ^ i.2 0 * g n theta ^ (∑ j ∈ 𝒠 (n - 1 + 1), i.2 j) *
          bakerAlgterm n h (fun _ => 1) beta lg i.2 x (i.1 : ℂ) := by
    rintro ⟨l, m⟩ ⟨a', b', mu⟩
    by_cases hc : (l, m) ∈ eqs ∧ (a', b', mu) ∈ bakerIndex h L n
    · obtain ⟨hi, hx⟩ := hc
      rw [heqs] at hi
      obtain ⟨hl, hm⟩ := 𝓄.mp hi
      obtain ⟨hl1, hlh⟩ := 𝒤.mp hl
      rw [hMset] at hm
      have hmk : ∑ i ∈ 𝒠 (n - 1 + 1), m i ≤ k := (𝒶.mp hm).2
      obtain ⟨psi, hpsi1, hpsi2⟩ := baker_algterm_intpoly (beta_zero := beta_zero) n h L beta lg theta V g e G N l m
        a' b' mu hn hL hG hV htheta hg hbeta
        (fun i hi1 hih => hdiv (l + i) (by omega) (by omega)) hx
      refine ⟨psi, fun _ _ => ⟨intpoly_mono hpsi1 (fun r _ => ?_) ?_, hpsi2⟩⟩
      · rw [hnexp]
        change (if r ∈ 𝒜 1 n then L * l else 0) +
            (∑ i ∈ 𝒠 (n - 1 + 1), m i) * e r ≤
          (if r ∈ 𝒜 1 n then L * h else 0) + k * e r
        have h1 : L * l ≤ L * h := 𝒦 L hlh
        have h2 := 𝒺 (e r) hmk
        split_ifs <;> omega
      · have hm0 : m 0 ≤ k :=
          (𝓮 (f := m) (fun _ _ => 𝓌 _)
            (𝒱.mpr (by omega))).trans hmk
        have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast 𝔀.mpr hN
        have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
        have hLG : (1 : ℝ) ≤ 2 * (L : ℝ) * G := by nlinarith
        have hm0' : (m 0 : ℝ) ≤ k := by exact_mod_cast hm0
        have hm00 : (0 : ℝ) ≤ m 0 := 𝒡 _
        have i1 : (N : ℝ) ^ m 0 ≤ (N : ℝ) ^ k := pow_le_pow_right₀ hN1 hm0
        have i2 : (2 : ℝ) ^ ((L + 2) * ((l + 1) + h)) ≤ 2 ^ ((L + 2) * ((h + 1) + h)) :=
          pow_le_pow_right₀ (by norm_num) (𝒦 _ (by omega))
        have i3 : ((m 0 : ℝ) + 1) ^ m 0 ≤ ((k : ℝ) + 1) ^ k :=
          (pow_le_pow_right₀ (by linarith) hm0).trans
            (pow_le_pow_left₀ (by linarith) (by linarith) k)
        have i4 : (2 * (L : ℝ) * G) ^ (∑ i ∈ 𝒠 (n - 1 + 1), m i) ≤
            (2 * (L : ℝ) * G) ^ k := pow_le_pow_right₀ hLG hmk
        rw [hB]
        exact mul_le_mul (mul_le_mul (mul_le_mul i1 i2 (by positivity) (by positivity)) i3
          (by positivity) (by positivity)) i4 (by positivity) (by positivity)
    · exact ⟨fun _ => 0, fun hi hx => absurd ⟨hi, hx⟩ hc⟩
  choose psi hpsi using hex
  have hunk : bakerIndex h L n ≠ ∅ :=
    𝔑.mp ⟨(0, 0, fun _ => 0),
      mem_bakerIndex.mpr ⟨by omega, 𝓌 _, fun _ _ => 𝓌 _, fun _ _ => rfl⟩⟩
  have hcard : 2 * ((∏ r ∈ V, d r) * eqs.card) ≤ (bakerIndex h L n).card := by
    rw [card_baker_index]
    calc 2 * ((∏ r ∈ V, d r) * eqs.card)
        ≤ 2 * ((∏ r ∈ V, d r) * (h * (k + 1) ^ n)) := 𝒦 _ (𝒦 _ hecard)
      _ = h * (2 * (∏ r ∈ V, d r) * (k + 1) ^ n) := by ring
      _ ≤ h * ((L + 1) * (L + 1) ^ n) := 𝒦 h hcount
  obtain ⟨p, hp1, hp2, hp3⟩ := algebraic_siegel_linear (V := V) (n := nexp) (B := B) (linear := linear)
    (fun i x => psi i x) eqs (bakerIndex h L n) theta a d H hunk ha
    (fun i hi x hx => (hpsi i x hi hx).1) hcard
  refine ⟨p, ?_, hp2, fun l m hl1 hlh hmk => ?_⟩
  · subst hB hnexp
    exact hp1
  rw [← baker_alg_restrict n h L p beta lg m (l : ℂ)]
  obtain ⟨m', hm'⟩ : ∃ m' : ℕ → ℕ, m' =
      fun i => if i ∈ 𝒠 (n - 1 + 1) then m i else 0 := ⟨_, rfl⟩
  rw [← hm']
  have hsm : ∑ i ∈ 𝒠 (n - 1 + 1), m' i = ∑ i ∈ 𝒠 (n - 1 + 1), m i := by
    rw [hm']
    exact nsum_restriction _ m
  have hmem : (l, m') ∈ eqs := by
    rw [heqs, hMset, hm']
    refine 𝓄.mpr ⟨𝒤.mpr ⟨hl1, hlh⟩, 𝒶.mpr
      ⟨restriction_mem_cartesianProduct fun i hi => 𝒱.mpr ?_, ?_⟩⟩
    · exact Nat.lt_succ_of_le ((𝓮 (f := m) (fun _ _ => 𝓌 _)
        hi).trans hmk)
    · rw [← hm']
      exact hsm.le.trans hmk
  have key := hp3 (l, m') hmem
  have hsum : ∑ x ∈ bakerIndex h L n, ((p x : ℤ) : ℂ) * psi (l, m') x theta =
      ((N : ℂ) ^ m' 0 * g n theta ^ (∑ j ∈ 𝒠 (n - 1 + 1), m' j)) *
        bakerAlg n h L p beta lg m' (l : ℂ) := by
    simp only [bakerAlg]
    rw [𝒨]
    refine 𝒢 rfl fun x hx => ?_
    rw [(hpsi (l, m') x hmem hx).2, baker_algterm_linear n h p]
    ring
  rw [hsum] at key
  exact (mul_eq_zero.mp key).resolve_left
    (mul_ne_zero (pow_ne_zero _ (𝒭.mpr hN)) (pow_ne_zero _ hgn))

/-! ### Baker Lemma 5, arithmetic part -/

private theorem auxArith_sum_intpoly {J : Type*} (idx : Finset J) (V : Finset ℕ) (nexp : ℕ → ℕ)
    (B : ℝ) (theta : ℕ → ℂ) (p : J → ℤ) (P : ℝ) (c : ℂ) (f : J → ℂ) (hB0 : 0 ≤ B)
    (hp : ∀ x ∈ idx, |(p x : ℝ)| ≤ P)
    (hex : ∀ x ∈ idx, ∃ psi : (ℕ → ℂ) → ℂ, intpoly V nexp B psi ∧ psi theta = c * f x) :
    ∃ psi : (ℕ → ℂ) → ℂ, intpoly V nexp ((idx.card : ℝ) * P * B) psi ∧
      psi theta = c * ∑ x ∈ idx, (p x : ℂ) * f x := by
  classical
  have hex' : ∀ x, ∃ psi : (ℕ → ℂ) → ℂ, x ∈ idx → intpoly V nexp B psi ∧ psi theta = c * f x := by
    intro x
    by_cases hx : x ∈ idx
    · obtain ⟨psi, hpsi⟩ := hex x hx
      exact ⟨psi, fun _ => hpsi⟩
    · exact ⟨fun _ => 0, fun h => absurd h hx⟩
  choose psi hpsi using hex'
  refine ⟨fun x => ∑ y ∈ idx, (p y : ℂ) * psi y x,
    intpoly_mono (intpoly_vsum (b := fun y => |(p y : ℝ)| * B)
      (g := fun y x => (p y : ℂ) * psi y x) fun y hy => intpoly_cmul (p y) (hpsi y hy).1)
      (fun _ _ => le_rfl) ?_, ?_⟩
  · calc ∑ y ∈ idx, |(p y : ℝ)| * B ≤ ∑ _y ∈ idx, P * B := 𝒹 fun y hy => mul_le_mul_of_nonneg_right (hp y hy) hB0
      _ = (idx.card : ℝ) * P * B := by rw [𝓪, nsmul_eq_mul]; ring
  · change ∑ y ∈ idx, (p y : ℂ) * psi y theta = _
    rw [𝒨]
    refine 𝒢 rfl fun y hy => ?_
    rw [(hpsi y hy).2]
    ring

-- HOL Light: Baker/aux_arith.ml, BAKER_ALG_INTPOLY.
theorem baker_alg_intpoly (n h L : ℕ) (beta lg theta : ℕ → ℂ) (V : Finset ℕ)
    (g : ℕ → (ℕ → ℂ) → ℂ) (e : ℕ → ℕ) (G : ℝ) (N l : ℕ) (m : ℕ → ℕ)
    (p : ℕ × ℕ × (ℕ → ℕ) → ℤ) (P : ℝ)
    (hn : 1 ≤ n) (hL : 1 ≤ L) (hG : 1 ≤ G) (hV : 𝒜 1 n ⊆ V)
    (htheta : ∀ r ∈ 𝒜 1 n, theta r = 𝒥 (lg r))
    (hg : ∀ j, j ≤ n → intpoly V e G (g j))
    (hbeta : ∀ j, j < n → beta j * g n theta = -(g j theta))
    (beta_zero : beta 0 = 0)
    (hdiv : ∀ i, 1 ≤ i → i ≤ h → (l + i) ∣ N)
    (hp : ∀ x ∈ bakerIndex h L n, |(p x : ℝ)| ≤ P) :
    ∃ psi : (ℕ → ℂ) → ℂ,
      intpoly V (fun r => (if r ∈ 𝒜 1 n then L * l else 0) +
          (∑ i ∈ 𝒠 (n - 1 + 1), m i) * e r)
        (((bakerIndex h L n).card : ℝ) * P *
          ((N : ℝ) ^ m 0 * 2 ^ ((L + 2) * ((l + 1) + h)) * ((m 0 : ℝ) + 1) ^ m 0 *
            (2 * (L : ℝ) * G) ^ (∑ i ∈ 𝒠 (n - 1 + 1), m i))) psi ∧
      psi theta = (N : ℂ) ^ m 0 * g n theta ^ (∑ i ∈ 𝒠 (n - 1 + 1), m i) *
        bakerAlg n h L p beta lg m (l : ℂ) := by
  have hG0 : 0 ≤ G := by linarith
  have hsum : bakerAlg n h L p beta lg m (l : ℂ) = ∑ x ∈ bakerIndex h L n,
      ((p x : ℤ) : ℂ) * bakerAlgterm n h (fun _ => 1) beta lg m x (l : ℂ) := by
    simp only [bakerAlg]
    exact 𝒢 rfl fun x _ => baker_algterm_linear n h p beta lg m x _
  rw [hsum]
  exact auxArith_sum_intpoly (bakerIndex h L n) V _ _ theta p P _
    (fun x => bakerAlgterm n h (fun _ => 1) beta lg m x (l : ℂ)) (by positivity) hp
    fun x hx => baker_algterm_intpoly (beta_zero := beta_zero) n h L beta lg theta V g e G N l m x.1 x.2.1 x.2.2 hn hL hG
      hV htheta hg hbeta hdiv hx

/-- HOL Light: Baker/aux_arith.ml, BAKER_LEMMA5_ARITH. Baker's Lemma 5, arithmetic part: a
nonzero value of the algebraic counterpart of the auxiliary function at an integer point is
bounded below (Liouville inequality). -/
theorem baker_lemma5_arith (n h L : ℕ) (beta lg theta : ℕ → ℂ) (V : Finset ℕ)
    (g : ℕ → (ℕ → ℂ) → ℂ) (e : ℕ → ℕ) (G : ℝ) (N l : ℕ) (m : ℕ → ℕ)
    (p : ℕ × ℕ × (ℕ → ℕ) → ℤ) (P : ℝ) (a : ℕ → ℕ → ℤ) (d : ℕ → ℕ) (H : ℕ → ℝ)
    (hn : 1 ≤ n) (hL : 1 ≤ L) (hG : 1 ≤ G) (hV : 𝒜 1 n ⊆ V)
    (htheta : ∀ r ∈ 𝒜 1 n, theta r = 𝒥 (lg r))
    (hg : ∀ j, j ≤ n → intpoly V e G (g j))
    (hbeta : ∀ j, j < n → beta j * g n theta = -(g j theta))
    (beta_zero : beta 0 = 0)
    (hdiv : ∀ i, 1 ≤ i → i ≤ h → (l + i) ∣ N)
    (hp : ∀ x ∈ bakerIndex h L n, |(p x : ℝ)| ≤ P)
    (linear : ∀ r ∈ V, d r = 1)
    (ha : ∀ r ∈ V, (∀ j, |(a r j : ℝ)| ≤ H r) ∧ a r (d r) ≠ 0 ∧
      ∑ j ∈ 𝒠 (d r + 1), (a r j : ℂ) * theta r ^ j = 0)
    (hN : N ≠ 0) (hgn : g n theta ≠ 0)
    (hne : bakerAlg n h L p beta lg m (l : ℂ) ≠ 0) :
    (((∏ r ∈ V, d r).factorial : ℝ) *
        max 1 (((bakerIndex h L n).card : ℝ) * P *
            ((N : ℝ) ^ m 0 * 2 ^ ((L + 2) * ((l + 1) + h)) * ((m 0 : ℝ) + 1) ^ m 0 *
              (2 * (L : ℝ) * G) ^ (∑ i ∈ 𝒠 (n - 1 + 1), m i)) *
          (∏ r ∈ V, H r ^ ((if r ∈ 𝒜 1 n then L * l else 0) +
            (∑ i ∈ 𝒠 (n - 1 + 1), m i) * e r)) *
          ∏ r ∈ V, (H r * (1 + (d r : ℝ) * H r)) ^
            ((if r ∈ 𝒜 1 n then L * l else 0) +
              (∑ i ∈ 𝒠 (n - 1 + 1), m i) * e r)) ^ ((∏ r ∈ V, d r) - 1) *
        ∏ r ∈ V, H r ^ ((if r ∈ 𝒜 1 n then L * l else 0) +
          (∑ i ∈ 𝒠 (n - 1 + 1), m i) * e r))⁻¹ ≤
      ‖(N : ℂ) ^ m 0 * g n theta ^ (∑ i ∈ 𝒠 (n - 1 + 1), m i) *
        bakerAlg n h L p beta lg m (l : ℂ)‖ := by
  obtain ⟨psi, hpsi1, hpsi2⟩ := baker_alg_intpoly (beta_zero := beta_zero) n h L beta lg theta V g e G N l m p P hn hL hG
    hV htheta hg hbeta hdiv hp
  have hne' : psi theta ≠ 0 := by
    rw [hpsi2]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (𝒭.mpr hN))
      (pow_ne_zero _ hgn)) hne
  have key := intpoly_liouville_linear theta a d H hpsi1 ha hne' linear
  rw [hpsi2] at key
  simp only [mul_assoc] at key ⊢
  exact key

/-! ### Baker Lemma 7, arithmetic part -/

-- HOL Light: Baker/aux_arith.ml, VSUM_POLY_POW_SUBST.

-- HOL Light: Baker/aux_arith.ml, BAKER_ALG_ZERO.
theorem baker_alg_zero (n h L : ℕ) (p : ℕ × ℕ × (ℕ → ℕ) → ℤ) (beta lg : ℕ → ℂ) (z : ℂ) :
    bakerAlg n h L p beta lg (fun _ => 0) z =
      ∑ x ∈ bakerIndex h L n, ((p x : ℤ) : ℂ) * feldmanBasis h x.1 x.2.1 z * 𝒥 (z * ∑ r ∈ 𝒜 1 n, (x.2.2 r : ℂ) * lg r) := by
  simp only [bakerAlg, bakerAlgterm]
  refine 𝒢 rfl fun x _ => ?_
  simp [mul_assoc]

-- HOL Light: Baker/aux_arith.ml, CEXP_LINEAR_COMBINATION_RATIONAL.
theorem cexp_linear_combination_rational (s : Finset ℕ) (lg : ℕ → ℂ) (mu : ℕ → ℕ) (l k : ℕ)
    (hk : 1 ≤ k) :
    𝒥 ((l : ℂ) / (k : ℂ) * ∑ r ∈ s, (mu r : ℂ) * lg r) =
      ∏ r ∈ s, 𝒥 (lg r / (k : ℂ)) ^ (mu r * l) := by
  have hk0 : (k : ℂ) ≠ 0 := 𝒭.mpr (by omega)
  rw [𝒨, 𝕄]
  refine 𝒩 rfl fun r _ => ?_
  rw [← 𝓲]
  congr 1
  push_cast
  field_simp

-- HOL Light: Baker/aux_arith.ml, CEXP_DIV_POW.
theorem cexp_div_pow (z : ℂ) (k : ℕ) (hk : 1 ≤ k) :
    𝒥 (z / (k : ℂ)) ^ k = 𝒥 z := by
  have hk0 : (k : ℂ) ≠ 0 := 𝒭.mpr (by omega)
  rw [← 𝓲]
  congr 1
  field_simp

private theorem auxArith_feldman_delta_bound (k : ℕ) (z : ℂ) (n : ℕ) (hz : ‖z‖ ≤ n) :
    ‖feldmanDelta k z‖ ≤ 2 ^ (n + k) := by
  have h1 : ‖feldmanDelta k z‖ ≤ ‖feldmanDelta k (n : ℂ)‖ := by
    simp only [feldmanDelta, norm_div, norm_prod]
    refine div_le_div_of_nonneg_right
      (𝒰 (fun _ _ => norm_nonneg _) fun j _ => ?_) (norm_nonneg _)
    calc ‖z + (j : ℂ)‖ ≤ ‖z‖ + ‖(j : ℂ)‖ := norm_add_le _ _
      _ ≤ (n : ℝ) + (j : ℝ) := by rw [𝒣]; linarith
      _ = ‖(n : ℂ) + (j : ℂ)‖ := by
          rw [show (n : ℂ) + (j : ℂ) = ((n + j : ℕ) : ℂ) by push_cast; rfl, 𝒣, Nat.cast_add]
  rw [feldman_delta_num, 𝒣] at h1
  exact h1.trans (by exact_mod_cast binom_le_exp (n + k) k)

-- HOL Light: Baker/delta.ml, FELDMAN_BASIS_BOUND.
private theorem auxArith_feldman_basis_bound (h a b : ℕ) (z : ℂ) (n : ℕ) (hz : ‖z‖ ≤ n) :
    ‖feldmanBasis h a b z‖ ≤ 2 ^ ((n + a) + (b + 1) * (n + h)) := by
  rw [feldmanBasis, norm_mul, norm_pow, pow_add (2 : ℝ) (n + a), pow_mul' (2 : ℝ)]
  gcongr <;> exact auxArith_feldman_delta_bound _ _ _ hz

/-- HOL Light: Baker/aux_arith.ml, BAKER_LEMMA7_ARITH. Baker's Lemma 7, arithmetic part: a
nonzero value of the algebraic counterpart with `m = 0` at a rational point `l / k` is bounded
below (Liouville inequality for the numbers `exp (lg r / k)`, roots of `a_r (X ^ k)`). -/
theorem baker_lemma7_arith (n h L : ℕ) (beta lg : ℕ → ℂ) (p : ℕ × ℕ × (ℕ → ℕ) → ℤ) (P : ℝ)
    (k l X : ℕ) (a : ℕ → ℕ → ℤ) (d : ℕ → ℕ) (H : ℕ → ℝ)
    (_hn : 1 ≤ n) (_hh : 1 ≤ h) (hk : 1 ≤ k) (hl : l ≤ k * X)
    (hp : ∀ x ∈ bakerIndex h L n, |(p x : ℝ)| ≤ P)
    (linear : ∀ r ∈ 𝒜 1 n, d r = 1)
    (ha : ∀ r ∈ 𝒜 1 n, 1 ≤ d r ∧ (∀ j, |(a r j : ℝ)| ≤ H r) ∧ a r (d r) ≠ 0 ∧
      ∑ j ∈ 𝒠 (d r + 1), (a r j : ℂ) * 𝒥 (lg r) ^ j = 0)
    (hne : bakerAlg n h L p beta lg (fun _ => 0) ((l : ℂ) / (k : ℂ)) ≠ 0) :
    (((∏ r ∈ 𝒜 1 n, k * d r).factorial : ℝ) *
        max 1 (((bakerIndex h L n).card : ℝ) *
            (P * (k : ℝ) ^ (2 * h * (L + 2)) * 2 ^ ((L + 2) * (X + h))) *
          (∏ r ∈ 𝒜 1 n, H r ^ (L * l)) *
          ∏ r ∈ 𝒜 1 n, (H r * (1 + ((k * d r : ℕ) : ℝ) * H r)) ^ (L * l)) ^
          ((∏ r ∈ 𝒜 1 n, k * d r) - 1) *
        ∏ r ∈ 𝒜 1 n, H r ^ (L * l))⁻¹ ≤
      ‖(k : ℂ) ^ (2 * h * (L + 2)) *
        bakerAlg n h L p beta lg (fun _ => 0) ((l : ℂ) / (k : ℂ))‖ := by
  classical
  have hk0 : k ≠ 0 := by omega
  have hkC : (k : ℂ) ≠ 0 := 𝒭.mpr hk0
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = 2 * h * (L + 2) := ⟨_, rfl⟩
  rw [← hE]
  have hex : ∀ x : ℕ × ℕ × (ℕ → ℕ), ∃ c : ℤ, x ∈ bakerIndex h L n →
      |(c : ℝ)| ≤ (k : ℝ) ^ E * 2 ^ ((L + 2) * (X + h)) ∧
      (c : ℂ) = (k : ℂ) ^ E * feldmanBasis h x.1 x.2.1 ((l : ℂ) / (k : ℂ)) := by
    rintro ⟨a', b', mu⟩
    by_cases hx : (a', b', mu) ∈ bakerIndex h L n
    · obtain ⟨hah, hbL, -, -⟩ := mem_bakerIndex.mp hx
      have hle : 2 * a' + 2 * h * (b' + 1) ≤ E := by
        have := 𝒦 h (show b' + 1 ≤ L + 1 by omega)
        rw [hE]
        nlinarith
      obtain ⟨c0, hc0⟩ := feldman_basis_rational h a' b' k l hk0
      have hc : (((k : ℤ) ^ (E - (2 * a' + 2 * h * (b' + 1))) * c0 : ℤ) : ℂ) =
          (k : ℂ) ^ E * feldmanBasis h a' b' ((l : ℂ) / (k : ℂ)) := by
        push_cast
        rw [← hc0, ← mul_assoc, ← pow_add, 𝓀 hle]
      refine ⟨_, fun _ => ⟨?_, hc⟩⟩
      rw [← 𝒵, hc, norm_mul, norm_pow, 𝒣]
      have hz : ‖(l : ℂ) / (k : ℂ)‖ ≤ X := by
        rw [norm_div, 𝒣, 𝒣, div_le_iff₀ hkR]
        exact_mod_cast (by rw [𝔭]; exact hl : l ≤ X * k)
      have hfb := auxArith_feldman_basis_bound h a' b' _ X hz
      have hexp : (X + a') + (b' + 1) * (X + h) ≤ (L + 2) * (X + h) := by
        have := 𝒺 (X + h) (show b' + 1 ≤ L + 1 by omega)
        nlinarith
      exact mul_le_mul_of_nonneg_left (hfb.trans (pow_le_pow_right₀ (by norm_num) hexp))
        (by positivity)
    · exact ⟨0, fun h => absurd h hx⟩
  choose c hc using hex
  obtain ⟨psi, hpsidef⟩ : ∃ psi : (ℕ → ℂ) → ℂ, ∀ x, psi x =
      ∑ y ∈ bakerIndex h L n, ((p y * c y : ℤ) : ℂ) *
        ∏ r ∈ 𝒜 1 n, x r ^ (y.2.2 r * l) := ⟨_, fun _ => rfl⟩
  have hpsi1 : intpoly (𝒜 1 n) (fun _ => L * l)
      (((bakerIndex h L n).card : ℝ) * (P * (k : ℝ) ^ E * 2 ^ ((L + 2) * (X + h)))) psi := by
    refine intpoly_eq (intpoly_mono (intpoly_vsum (n := fun _ => L * l)
      (b := fun y => |((p y * c y : ℤ) : ℝ)| * 1)
      (g := fun y x => ((p y * c y : ℤ) : ℂ) * ∏ r ∈ 𝒜 1 n, x r ^ (y.2.2 r * l))
      fun y hy => intpoly_cmul _ (intpoly_mono (intpoly_monomial (V := 𝒜 1 n)
        (s := 𝒜 1 n) (fun r => y.2.2 r * l) subset_rfl) (fun r hr => ?_) le_rfl))
      (fun _ _ => le_rfl) ?_) hpsidef
    · have := (mem_bakerIndex.mp (show (y.1, y.2.1, y.2.2) ∈ bakerIndex h L n from hy)).2.2.1 r hr
      change (if r ∈ 𝒜 1 n then y.2.2 r * l else 0) ≤ L * l
      rw [if_pos hr]
      exact 𝒺 l this
    · calc ∑ y ∈ bakerIndex h L n, |((p y * c y : ℤ) : ℝ)| * 1
          ≤ ∑ _y ∈ bakerIndex h L n, P * ((k : ℝ) ^ E * 2 ^ ((L + 2) * (X + h))) := by
            refine 𝒹 fun y hy => ?_
            rw [mul_one, 𝓆, abs_mul]
            exact mul_le_mul (hp y hy) (hc y hy).1 (abs_nonneg _)
              ((abs_nonneg _).trans (hp y hy))
        _ = _ := by rw [𝓪, nsmul_eq_mul]; ring
  have hpsi2 : psi (fun r => 𝒥 (lg r / (k : ℂ))) =
      (k : ℂ) ^ E * bakerAlg n h L p beta lg (fun _ => 0) ((l : ℂ) / (k : ℂ)) := by
    rw [hpsidef, baker_alg_zero, 𝒨]
    refine 𝒢 rfl fun y hy => ?_
    rw [cexp_linear_combination_rational _ _ _ _ _ hk]
    push_cast
    rw [(hc y hy).2]
    ring
  let indices := 𝒜 1 n
  let rootAt (r : ℕ) : ℂ := 𝒥 (lg r / (k : ℂ))
  let degreeProduct := ∏ r ∈ indices, k
  let heightProduct := ∏ r ∈ indices, H r ^ (L * l)
  let wideProduct := ∏ r ∈ indices, (H r * (1 + ((k * d r : ℕ) : ℝ) * H r)) ^ (L * l)
  let coefficientBound := ((bakerIndex h L n).card : ℝ) *
    (P * (k : ℝ) ^ E * 2 ^ ((L + 2) * (X + h)))
  have denom (r : ℕ) (hr : r ∈ indices) : a r 1 ≠ 0 :=
    linear r hr ▸ (ha r hr).2.2.1
  have heightOne (r : ℕ) (hr : r ∈ indices) : 1 ≤ H r :=
    (by exact_mod_cast 𝓛 (denom r hr) : (1 : ℝ) ≤ |(a r 1 : ℝ)|).trans
      ((ha r hr).2.1 1)
  have power (r : ℕ) (hr : r ∈ indices) : rootAt r ^ k = ((-a r 0 : ℤ) : ℂ) / a r 1 :=
    (cexp_div_pow _ k hk).trans
      (linear_root_as_fraction (linear r hr) (ha r hr).2.2.1 (ha r hr).2.2.2)
  have hpsi_ne : psi rootAt ≠ 0 := by
    rw [show psi rootAt = _ from hpsi2]
    exact mul_ne_zero (pow_ne_zero _ hkC) hne
  have key := intpoly_radical_liouville (a := fun r => -a r 0) (b := fun r => a r 1)
    (θ := rootAt) (H := H) (show 0 < k by omega) hpsi1
    (fun r hr => ⟨by simpa using (ha r hr).2.1 0, (ha r hr).2.1 1, denom r hr, power r hr⟩)
    hpsi_ne
  change (((degreeProduct.factorial : ℝ) *
    max 1 (coefficientBound * heightProduct * heightProduct) ^ (degreeProduct - 1)) *
    heightProduct)⁻¹ ≤ ‖psi rootAt‖ at key
  have enlarge : heightProduct ≤ wideProduct := by
    apply 𝒰
    · exact fun r hr => pow_nonneg (zero_le_one.trans (heightOne r hr)) _
    · intro r hr
      refine pow_le_pow_left₀ (zero_le_one.trans (heightOne r hr)) ?_ _
      have nonnegative : 0 ≤ ((k * d r : ℕ) : ℝ) * H r :=
        mul_nonneg (𝒡 _) (zero_le_one.trans (heightOne r hr))
      exact le_mul_of_one_le_right (zero_le_one.trans (heightOne r hr)) (by linarith)
  have posHeight : 0 < heightProduct := 𝓱 fun r hr => pow_pos (zero_lt_one.trans_le (heightOne r hr)) _
  have posFact : (0 : ℝ) < degreeProduct.factorial := by exact_mod_cast 𝓙 _
  have nonnegB : 0 ≤ coefficientBound := intpoly_bound_pos hpsi1
  have weaken :
      ((degreeProduct.factorial : ℝ) *
        max 1 (coefficientBound * heightProduct * wideProduct) ^ (degreeProduct - 1) *
        heightProduct)⁻¹ ≤
      ((degreeProduct.factorial : ℝ) *
        max 1 (coefficientBound * heightProduct * heightProduct) ^ (degreeProduct - 1) *
        heightProduct)⁻¹ := by
    apply inv_anti₀ (by positivity)
    gcongr
  have exactDegree : (∏ r ∈ 𝒜 1 n, k * d r) = degreeProduct := 𝒩 rfl fun r hr => by rw [linear r hr, mul_one]
  have result := weaken.trans key
  rw [show psi rootAt = _ from hpsi2] at result
  simpa only [exactDegree, indices, coefficientBound, heightProduct, wideProduct, mul_assoc] using result
end RiemannMasullo.Baker

end

-- Residue
section

/-! # Taylor expansion, residues on circles and the interpolation bound

Ported from HOL Light, Baker/residue.ml (jrh13/hol-light, commit 1a0c0e6). -/

namespace RiemannMasullo.Baker

open Finset Metric Function
open scoped Nat Real Topology

/-! ### Taylor expansion with holomorphic remainder -/

private theorem residue_iterate_dslope_expansion (f : ℂ → ℂ) (a : ℂ) (k : ℕ) (z : ℂ) :
    f z = ∑ j ∈ range k, ((swap dslope a)^[j] f) a * (z - a) ^ j +
      (z - a) ^ k * ((swap dslope a)^[k] f) z := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := sub_smul_dslope ((swap dslope a)^[k] f) a z
    rw [smul_eq_mul] at h
    rw [𝔨, 𝔍, pow_succ]
    change f z = _ + (z - a) ^ k * (z - a) * dslope ((swap dslope a)^[k] f) a z
    rw [ih]
    linear_combination -(z - a) ^ k * h

private theorem residue_iterate_dslope_self (f : ℂ → ℂ) (a : ℂ) (hf : AnalyticAt ℂ f a) (j : ℕ) :
    ((swap dslope a)^[j] f) a = iteratedDeriv j f a / (j ! : ℂ) := by
  have hp := hf.hasFPowerSeriesAt
  have h := (hp.has_fpower_series_iterate_dslope_fslope j).coeff_zero 1
  rw [← h, ← FormalMultilinearSeries.coeff, FormalMultilinearSeries.coeff_iterate_fslope,
    zero_add, FormalMultilinearSeries.coeff_ofScalars]

private theorem residue_iterate_dslope_differentiableOn (f : ℂ → ℂ) (s : Set ℂ) (a : ℂ)
    (hs : IsOpen s) (hf : DifferentiableOn ℂ f s) (ha : a ∈ s) (k : ℕ) :
    DifferentiableOn ℂ ((swap dslope a)^[k] f) s := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [𝔍]
    exact (𝕼 (hs.mem_nhds ha)).2 ih

-- HOL Light: Baker/residue.ml, HOLOMORPHIC_TAYLOR_EXPANSION.
theorem holomorphic_taylor_expansion (f : ℂ → ℂ) (s : Set ℂ) (a : ℂ) (n : ℕ)
    (hs : IsOpen s) (hf : DifferentiableOn ℂ f s) (ha : a ∈ s) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g s ∧
      ∀ z ∈ s, f z = ∑ j ∈ 𝒠 (n + 1),
          iteratedDeriv j f a / (j ! : ℂ) * (z - a) ^ j +
        (z - a) ^ (n + 1) * g z := by
  refine ⟨(swap dslope a)^[n + 1] f,
    residue_iterate_dslope_differentiableOn f s a hs hf ha _, fun z _ => ?_⟩
  have hfa : AnalyticAt ℂ f a := hf.analyticAt (hs.mem_nhds ha)
  rw [residue_iterate_dslope_expansion f a (n + 1) z]
  congr 1
  exact 𝒢 rfl fun j _ => by rw [residue_iterate_dslope_self f a hfa j]

/-! ### Residues of principal parts on a circle -/

private theorem residue_not_mem_of_mem_sphere {s : Finset ℂ} {c : ℂ} {r : ℝ}
    (hs : ∀ a ∈ s, ‖a - c‖ < r) {z : ℂ} (hz : z ∈ sphere c r) : z ∉ s := by
  intro hzs
  have := hs z hzs
  rw [mem_sphere_iff_norm] at hz
  linarith

private theorem residue_singular_parts_circlepath (h : ℂ → ℂ) (R : ℂ → ℂ → ℂ) (i : ℂ → ℂ)
    (s : Finset ℂ) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (hs : ∀ a ∈ s, ‖a - c‖ < r)
    (hR : ∀ a ∈ s, DifferentiableOn ℂ (R a) {a}ᶜ ∧ (∮ z in C(c, r), R a z) = i a)
    (hg : ∀ a ∈ s, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (↑(s.erase a) : Set ℂ)ᶜ ∧
      ∀ z, z ∉ s → h z = R a z + g z)
    (hh : DifferentiableOn ℂ h (↑s : Set ℂ)ᶜ) :
    (∮ z in C(c, r), h z) = ∑ a ∈ s, i a := by
  choose! g hg using hg
  let E : ℂ → ℂ := fun z =>
    if z ∈ s then g z z - ∑ b ∈ s.erase z, R b z else h z - ∑ b ∈ s, R b z
  have hE : Differentiable ℂ E := by
    intro z0
    by_cases hz : z0 ∈ s
    · have hopen : IsOpen ((↑(s.erase z0) : Set ℂ)ᶜ) :=
        (s.erase z0).finite_toSet.isClosed.isOpen_compl
      have hmem : z0 ∈ ((↑(s.erase z0) : Set ℂ)ᶜ) := by simp
      have hd : DifferentiableOn ℂ (fun z => g z0 z - ∑ b ∈ s.erase z0, R b z)
          ((↑(s.erase z0) : Set ℂ)ᶜ) := by
        refine (hg z0 hz).1.sub (DifferentiableOn.fun_sum fun b hb => ?_)
        refine (hR b (𝒿 hb)).1.mono fun z hz' => ?_
        rintro rfl
        exact hz' hb
      refine (hd.differentiableAt (hopen.mem_nhds hmem)).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hmem] with z hz'
      by_cases hzs : z ∈ s
      · have hzz : z = z0 := by
          by_contra hne
          exact hz' (𝓵.2 (𝕃.2 ⟨hne, hzs⟩))
        subst hzz
        simp [E, hzs]
      · simp only [E, hzs, ite_false]
        rw [(hg z0 hz).2 z hzs, ← 𝔫 s _ hz]
        ring
    · have hopen : IsOpen ((↑s : Set ℂ)ᶜ) := s.finite_toSet.isClosed.isOpen_compl
      have hmem : z0 ∈ ((↑s : Set ℂ)ᶜ) := by simpa using hz
      have hd : DifferentiableOn ℂ (fun z => h z - ∑ b ∈ s, R b z) ((↑s : Set ℂ)ᶜ) := by
        refine hh.sub (DifferentiableOn.fun_sum fun b hb => ?_)
        refine (hR b hb).1.mono fun z hz' => ?_
        rintro rfl
        exact hz' hb
      refine (hd.differentiableAt (hopen.mem_nhds hmem)).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hmem] with z hz'
      have hzs : z ∉ s := by simpa using hz'
      simp [E, hzs]
  have hRint : ∀ b ∈ s, CircleIntegrable (R b) c r := fun b hb =>
    ContinuousOn.circleIntegrable hr.le ((hR b hb).1.continuousOn.mono fun z hz => by
      rintro rfl
      exact residue_not_mem_of_mem_sphere hs hz hb)
  have hEint : CircleIntegrable E c r := hE.continuous.continuousOn.circleIntegrable hr.le
  have hcongr : (∮ z in C(c, r), h z) = ∮ z in C(c, r), E z + ∑ b ∈ s, R b z := by
    refine circleIntegral.integral_congr hr.le fun z hz => ?_
    have hzs : z ∉ s := residue_not_mem_of_mem_sphere hs hz
    simp [E, hzs]
  have hsum : CircleIntegrable (fun z => ∑ b ∈ s, R b z) c r := by
    have := CircleIntegrable.sum s hRint
    convert this using 1
    funext z
    simp
  rw [hcongr, circleIntegral.integral_add hEint hsum, circleIntegral.integral_fun_sum hRint, 𝕽 hr.le
      Set.countable_empty hE.continuous.continuousOn (fun z _ => hE z), zero_add]
  exact 𝒢 rfl fun b hb => (hR b hb).2

private theorem residue_principal_part_integral (q : ℕ → ℂ) (m : ℕ) (hm : 1 ≤ m) (a c : ℂ)
    (r : ℝ) (hr : 0 < r) (ha : ‖a - c‖ < r) :
    (∮ z in C(c, r), ∑ j ∈ 𝒠 (m - 1 + 1), q j * ((z - a)⁻¹) ^ (m - j)) =
      2 * π * 𝓧 * q (m - 1) := by
  have hball : a ∈ ball c r := mem_ball_iff_norm.2 ha
  have hne : ∀ z ∈ sphere c r, z - a ≠ 0 := fun z hz h0 => by
    rw [sub_eq_zero] at h0
    subst h0
    rw [mem_sphere_iff_norm] at hz
    linarith
  have hint : ∀ j ∈ 𝒠 (m - 1 + 1),
      CircleIntegrable (fun z => q j * ((z - a)⁻¹) ^ (m - j)) c r := fun j _ =>
    ContinuousOn.circleIntegrable hr.le (continuousOn_const.mul
      (((continuousOn_id.sub continuousOn_const).inv₀ hne).pow _))
  rw [circleIntegral.integral_fun_sum hint]
  have hterm : ∀ j ∈ 𝒠 (m - 1 + 1),
      (∮ z in C(c, r), q j * ((z - a)⁻¹) ^ (m - j)) =
        if j = m - 1 then 2 * π * 𝓧 * q (m - 1) else 0 := by
    intro j hj
    rw [𝒱] at hj
    rw [circleIntegral.integral_const_mul]
    split_ifs with hjm
    · subst hjm
      have h1 : m - (m - 1) = 1 := by omega
      simp only [h1, pow_one]
      rw [circleIntegral.integral_sub_inv_of_mem_ball hball]
      ring
    · have hfun : (fun z : ℂ => ((z - a)⁻¹) ^ (m - j)) =
          fun z : ℂ => (z - a) ^ (-((m - j : ℕ) : ℤ)) := by
        funext z
        rw [zpow_neg, zpow_natCast, inv_pow]
      have hn : (-((m - j : ℕ) : ℤ)) ≠ -1 := by omega
      have h0 := circleIntegral.integral_sub_zpow_of_ne hn c a r
      rw [show (∮ z in C(c, r), ((z - a)⁻¹) ^ (m - j)) =
        ∮ z in C(c, r), (z - a) ^ (-((m - j : ℕ) : ℤ)) from by rw [hfun], h0, mul_zero]
  rw [𝒢 rfl hterm, 𝔴 (𝒠 (m - 1 + 1)) (m - 1)]
  simp

-- HOL Light: Baker/residue.ml, RESIDUE_PRINCIPAL_PARTS_CIRCLEPATH.
theorem residue_principal_parts_circlepath (h : ℂ → ℂ) (s : Finset ℂ) (m : ℂ → ℕ)
    (q : ℂ → ℕ → ℂ) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (hs : ∀ a ∈ s, ‖a - c‖ < r ∧ 1 ≤ m a)
    (hh : DifferentiableOn ℂ h (↑s : Set ℂ)ᶜ)
    (hg : ∀ a ∈ s, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (↑(s.erase a) : Set ℂ)ᶜ ∧
      ∀ z, z ∉ s → h z = ∑ j ∈ 𝒠 (m a - 1 + 1),
        q a j * ((z - a)⁻¹) ^ (m a - j) + g z) :
    (∮ z in C(c, r), h z) = 2 * π * 𝓧 * ∑ a ∈ s, q a (m a - 1) := by
  rw [𝒨]
  refine residue_singular_parts_circlepath h
    (fun a z => ∑ j ∈ 𝒠 (m a - 1 + 1), q a j * ((z - a)⁻¹) ^ (m a - j)) _ s c r hr
    (fun a ha => (hs a ha).1) (fun a ha => ⟨?_, ?_⟩) hg hh
  · refine DifferentiableOn.fun_sum fun j _ => ?_
    refine (differentiableOn_const _).mul (DifferentiableOn.pow ?_ _)
    exact (differentiableOn_id.sub (differentiableOn_const _)).inv fun z hz => sub_ne_zero.2 hz
  · exact residue_principal_part_integral (q a) (m a) (hs a ha).2 a c r hr (hs a ha).1

/-! ### The residue theorem for an entire function over a product of powers -/

private theorem residue_prod_pow_ne_zero (u : Finset ℂ) (m : ℂ → ℕ) (z : ℂ) (hz : z ∉ u) :
    ∏ b ∈ u, (z - b) ^ m b ≠ 0 :=
  𝓜.2 fun _ hb => pow_ne_zero _ (sub_ne_zero.2 fun h => hz (h ▸ hb))

private theorem residue_differentiableOn_inv_linear_prod (u : Finset ℂ) (t : ℕ) (w : ℂ) :
    DifferentiableOn ℂ (fun z => ((z - w) * ∏ b ∈ u, (z - b) ^ (t + 1))⁻¹)
      ((↑(insert w u) : Set ℂ)ᶜ) := by
  refine DifferentiableOn.inv ?_ fun z hz => ?_
  · exact (differentiableOn_id.sub (differentiableOn_const _)).mul
      (DifferentiableOn.fun_finsetProd fun b _ =>
        (differentiableOn_id.sub (differentiableOn_const _)).pow _)
  · have hzw : z ≠ w := fun h => hz (𝓵.2 (h ▸ 𝓺 _ _))
    have hzu : z ∉ u := fun h => hz (𝓵.2 (𝓸 h))
    exact mul_ne_zero (sub_ne_zero.2 hzw) (residue_prod_pow_ne_zero u (fun _ => t + 1) z hzu)

private theorem residue_differentiableOn_div_prod_pow (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (u : Finset ℂ) (m : ℂ → ℕ) :
    DifferentiableOn ℂ (fun z => f z / ∏ b ∈ u, (z - b) ^ m b) (↑u : Set ℂ)ᶜ := by
  refine hf.differentiableOn.div (DifferentiableOn.fun_finsetProd fun _ _ => ?_) fun z hz => ?_
  · exact ((differentiableOn_id.sub (differentiableOn_const _)).pow _)
  · exact residue_prod_pow_ne_zero u m z (by simpa using hz)

-- HOL Light: Baker/residue.ml, RESIDUE_CPRODUCT_CIRCLEPATH.
theorem residue_cproduct_circlepath (f : ℂ → ℂ) (s : Finset ℂ) (m : ℂ → ℕ) (c : ℂ) (r : ℝ)
    (hr : 0 < r) (hf : Differentiable ℂ f) (hs : ∀ a ∈ s, ‖a - c‖ < r ∧ 1 ≤ m a) :
    (∮ z in C(c, r), f z / ∏ a ∈ s, (z - a) ^ m a) =
      2 * π * 𝓧 * ∑ a ∈ s,
        iteratedDeriv (m a - 1) (fun z => f z / ∏ b ∈ s.erase a, (z - b) ^ m b) a /
          ((m a - 1) ! : ℂ) := by
  refine residue_principal_parts_circlepath (fun z => f z / ∏ a ∈ s, (z - a) ^ m a) s m
    (fun a j => iteratedDeriv j (fun z => f z / ∏ b ∈ s.erase a, (z - b) ^ m b) a / (j ! : ℂ))
    c r hr hs (residue_differentiableOn_div_prod_pow f hf s m) fun a ha => ?_
  have hopen : IsOpen ((↑(s.erase a) : Set ℂ)ᶜ) :=
    (s.erase a).finite_toSet.isClosed.isOpen_compl
  obtain ⟨g, hgd, hg⟩ := holomorphic_taylor_expansion
    (fun z => f z / ∏ b ∈ s.erase a, (z - b) ^ m b) _ a (m a - 1) hopen
    (residue_differentiableOn_div_prod_pow f hf (s.erase a) m) (by simp)
  refine ⟨g, hgd, fun z hz => ?_⟩
  have hza : z - a ≠ 0 := sub_ne_zero.2 fun h => hz (h ▸ ha)
  have hm : m a - 1 + 1 = m a := 𝓀 (hs a ha).2
  have hzmem : z ∈ ((↑(s.erase a) : Set ℂ)ᶜ) := fun h =>
    hz (𝒿 (𝓵.1 h))
  have hz' := hg z hzmem
  rw [hm] at hz'
  have hprod : ∏ b ∈ s, (z - b) ^ m b = (z - a) ^ m a * ∏ b ∈ s.erase a, (z - b) ^ m b :=
    (𝓨 s (fun b => (z - b) ^ m b) ha).symm
  have hpne : (z - a) ^ m a ≠ 0 := pow_ne_zero _ hza
  have hstep : f z / ∏ b ∈ s, (z - b) ^ m b =
      (f z / ∏ b ∈ s.erase a, (z - b) ^ m b) / (z - a) ^ m a := by
    rw [hprod, div_div, mul_comm]
  rw [hstep, hz', hm, add_div, mul_div_cancel_left₀ _ hpne, 𝔖]
  congr 1
  refine 𝒢 rfl fun j hj => ?_
  have hj' : j ≤ m a := (𝒱.1 hj).le
  rw [inv_pow, pow_sub₀ _ hza hj']
  field_simp

-- HOL Light: Baker/residue.ml, HIGHER_COMPLEX_DERIVATIVE_MUL_DIV_FACT.
theorem higher_complex_derivative_mul_div_fact (f g : ℂ → ℂ) (s : Set ℂ) (n : ℕ) (z : ℂ)
    (hs : IsOpen s) (hf : DifferentiableOn ℂ f s) (hg : DifferentiableOn ℂ g s) (hz : z ∈ s) :
    iteratedDeriv n (fun x => f x * g x) z / (n ! : ℂ) =
      ∑ j ∈ 𝒠 (n + 1), iteratedDeriv j f z / (j ! : ℂ) *
        iteratedDeriv (n - j) g z / ((n - j) ! : ℂ) := by
  have hf' : ContDiffAt ℂ n f z := (hf.contDiffOn hs).contDiffAt (hs.mem_nhds hz)
  have hg' : ContDiffAt ℂ n g z := (hg.contDiffOn hs).contDiffAt (hs.mem_nhds hz)
  rw [iteratedDeriv_fun_mul hf' hg', 𝔖]
  refine 𝒢 rfl fun j hj => ?_
  have hj' : j ≤ n := 𝓉.1 (𝒱.1 hj)
  have hc : (n.choose j : ℂ) = (n ! : ℂ) / ((j ! : ℂ) * ((n - j) ! : ℂ)) := by
    rw [Nat.choose_eq_factorial_div_factorial hj',
      Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hj')
        (by exact_mod_cast (𝓍 (𝓙 _) (𝓙 _)).ne')]
    push_cast
    ring
  have h1 : (n ! : ℂ) ≠ 0 := 𝒭.2 (𝒸 _)
  have h2 : (j ! : ℂ) ≠ 0 := 𝒭.2 (𝒸 _)
  have h3 : ((n - j) ! : ℂ) ≠ 0 := 𝒭.2 (𝒸 _)
  rw [hc]
  field_simp

/-! ### The interpolation identity and the bound -/

-- HOL Light: Baker/residue.ml, INTERPOLATION_RESIDUE_CIRCLEPATH.
theorem interpolation_residue_circlepath (f : ℂ → ℂ) (s : Finset ℂ) (t : ℕ) (w c : ℂ) (r : ℝ)
    (hf : Differentiable ℂ f) (hw : w ∉ s) (hwc : ‖w - c‖ < r) (hs : ∀ a ∈ s, ‖a - c‖ < r) :
    (∮ z in C(c, r), f z / ((z - w) * ∏ a ∈ s, (z - a) ^ (t + 1))) =
      2 * π * 𝓧 *
        (f w / ∏ a ∈ s, (w - a) ^ (t + 1) +
          ∑ a ∈ s, ∑ j ∈ 𝒠 (t + 1),
            iteratedDeriv j f a / (j ! : ℂ) *
              iteratedDeriv (t - j)
                (fun z => ((z - w) * ∏ b ∈ s.erase a, (z - b) ^ (t + 1))⁻¹) a /
              ((t - j) ! : ℂ)) := by
  have hr : 0 < r := (norm_nonneg _).trans_lt hwc
  set m : ℂ → ℕ := fun a => if a = w then 1 else t + 1 with hm
  have hmw : m w = 1 := by simp [hm]
  have hms : ∀ a ∈ s, m a = t + 1 := fun a ha => by
    have : a ≠ w := fun h => hw (h ▸ ha)
    simp [hm, this]
  have hprod : ∀ (u : Finset ℂ), u ⊆ s → ∀ z : ℂ,
      ∏ b ∈ u, (z - b) ^ m b = ∏ b ∈ u, (z - b) ^ (t + 1) := fun u hu z => 𝒩 rfl fun b hb => by rw [hms b (hu hb)]
  have key := residue_cproduct_circlepath f (insert w s) m c r hr hf (fun a ha => by
    rcases 𝕀.1 ha with rfl | ha
    · exact ⟨hwc, by rw [hmw]⟩
    · exact ⟨hs a ha, by rw [hms a ha]; omega⟩)
  have hL : ∀ z : ℂ, ∏ a ∈ insert w s, (z - a) ^ m a =
      (z - w) * ∏ a ∈ s, (z - a) ^ (t + 1) := fun z => by
    rw [𝓶 hw, hmw, pow_one, hprod s subset_rfl z]
  simp only [hL] at key
  rw [key, 𝓠 hw, ĉ hw, hmw]
  congr 2
  · simp [hprod s subset_rfl]
  · refine 𝒢 rfl fun a ha => ?_
    have haw : a ≠ w := fun h => hw (h ▸ ha)
    have hwa : w ∉ s.erase a := fun h => hw (𝒿 h)
    have hfun : (fun z => f z / ∏ b ∈ (insert w s).erase a, (z - b) ^ m b) =
        fun z => f z * ((z - w) * ∏ b ∈ s.erase a, (z - b) ^ (t + 1))⁻¹ := by
      funext z
      rw [Ĉ haw.symm, 𝓶 hwa, hmw, pow_one,
        hprod (s.erase a) (ć _ _) z, div_eq_mul_inv]
    rw [hfun, hms a ha, 𝒴]
    have hopen : IsOpen ((↑(insert w (s.erase a)) : Set ℂ)ᶜ) :=
      (insert w (s.erase a)).finite_toSet.isClosed.isOpen_compl
    refine higher_complex_derivative_mul_div_fact f _ _ t a hopen hf.differentiableOn
      (residue_differentiableOn_inv_linear_prod (s.erase a) t w) ?_
    simp [haw]

-- HOL Light: Baker/residue.ml, INTERPOLATION_RESIDUE_SUM_BOUND.
theorem interpolation_residue_sum_bound (f : ℂ → ℂ) (s : Finset ℂ) (t : ℕ) (w : ℂ) (d : ℝ)
    (U : ℂ → ℝ) (_hw : w ∉ s) (hd : 0 < d)
    (hsep : ∀ a ∈ s, d < ‖w - a‖ ∧ ∀ b ∈ s, b ≠ a → d < ‖b - a‖)
    (hU : ∀ a z, a ∈ s → ‖z - a‖ = d →
      ‖((z - w) * ∏ b ∈ s.erase a, (z - b) ^ (t + 1))⁻¹‖ ≤ U a) :
    ‖∑ a ∈ s, ∑ j ∈ 𝒠 (t + 1),
        iteratedDeriv j f a / (j ! : ℂ) *
          iteratedDeriv (t - j)
            (fun z => ((z - w) * ∏ b ∈ s.erase a, (z - b) ^ (t + 1))⁻¹) a /
          ((t - j) ! : ℂ)‖ ≤
      ∑ a ∈ s, ∑ j ∈ 𝒠 (t + 1),
        ‖iteratedDeriv j f a‖ / (j ! : ℝ) * U a / d ^ (t - j) := by
  refine (norm_sum_le _ _).trans (𝒹 fun a ha => ?_)
  refine (norm_sum_le _ _).trans (𝒹 fun j _ => ?_)
  obtain ⟨hwa, hba⟩ := hsep a ha
  have hsub : closedBall a d ⊆ ((↑(insert w (s.erase a)) : Set ℂ)ᶜ) := by
    intro z hz hmem
    rw [mem_closedBall_iff_norm] at hz
    rcases 𝕀.1 (𝓵.1 hmem) with rfl | hb
    · linarith
    · have := hba z (𝒿 hb) (𝓓 hb)
      linarith
  have hdiff : DifferentiableOn ℂ
      (fun z => ((z - w) * ∏ b ∈ s.erase a, (z - b) ^ (t + 1))⁻¹)
      ((↑(insert w (s.erase a)) : Set ℂ)ᶜ) :=
    residue_differentiableOn_inv_linear_prod (s.erase a) t w
  have hcauchy := 𝓩 (t - j) hd
    (hdiff.diffContOnCl_ball hsub) (C := U a)
    (fun z hz => hU a z ha (mem_sphere_iff_norm.1 hz))
  have hk : (0 : ℝ) < ((t - j) ! : ℝ) := by positivity
  have hj : (0 : ℝ) < (j ! : ℝ) := by positivity
  have hdk : (0 : ℝ) < d ^ (t - j) := pow_pos hd _
  rw [norm_div, norm_mul, norm_div, 𝒣, 𝒣]
  have h2 : ‖iteratedDeriv (t - j)
      (fun z => ((z - w) * ∏ b ∈ s.erase a, (z - b) ^ (t + 1))⁻¹) a‖ / ((t - j) ! : ℝ) ≤
      U a / d ^ (t - j) := by
    rw [div_le_iff₀ hk]
    calc _ ≤ _ := hcauchy
      _ = U a / d ^ (t - j) * ((t - j) ! : ℝ) := by ring
  calc ‖iteratedDeriv j f a‖ / (j ! : ℝ) * ‖iteratedDeriv (t - j)
          (fun z => ((z - w) * ∏ b ∈ s.erase a, (z - b) ^ (t + 1))⁻¹) a‖ / ((t - j) ! : ℝ)
      = ‖iteratedDeriv j f a‖ / (j ! : ℝ) * (‖iteratedDeriv (t - j)
          (fun z => ((z - w) * ∏ b ∈ s.erase a, (z - b) ^ (t + 1))⁻¹) a‖ / ((t - j) ! : ℝ)) := by
        ring
    _ ≤ ‖iteratedDeriv j f a‖ / (j ! : ℝ) * (U a / d ^ (t - j)) := by gcongr
    _ = ‖iteratedDeriv j f a‖ / (j ! : ℝ) * U a / d ^ (t - j) := by ring

-- HOL Light: Baker/residue.ml, INTERPOLATION_RESIDUE_BOUND.
theorem interpolation_residue_bound (f : ℂ → ℂ) (s : Finset ℂ) (t : ℕ) (w c : ℂ) (r d M mu : ℝ)
    (U : ℂ → ℝ) (hf : Differentiable ℂ f) (hw : w ∉ s) (hwc : ‖w - c‖ < r)
    (hs : ∀ a ∈ s, ‖a - c‖ < r) (hd : 0 < d)
    (hsep : ∀ a ∈ s, d < ‖w - a‖ ∧ ∀ b ∈ s, b ≠ a → d < ‖b - a‖)
    (hmu : 0 < mu)
    (hR : ∀ z, ‖z - c‖ = r →
      ‖f z‖ ≤ M ∧ mu ≤ ‖(z - w) * ∏ a ∈ s, (z - a) ^ (t + 1)‖)
    (hU : ∀ a z, a ∈ s → ‖z - a‖ = d →
      ‖((z - w) * ∏ b ∈ s.erase a, (z - b) ^ (t + 1))⁻¹‖ ≤ U a) :
    ‖f w‖ ≤ ‖∏ a ∈ s, (w - a) ^ (t + 1)‖ *
      (r * M / mu +
        ∑ a ∈ s, ∑ j ∈ 𝒠 (t + 1),
          ‖iteratedDeriv j f a‖ / (j ! : ℝ) * U a / d ^ (t - j)) := by
  have hr : 0 < r := (norm_nonneg _).trans_lt hwc
  have hM : 0 ≤ M := by
    have h := (hR (c + r) (by simp [abs_of_pos hr])).1
    exact (norm_nonneg _).trans h
  have hid := interpolation_residue_circlepath f s t w c r hf hw hwc hs
  have hsum := interpolation_residue_sum_bound f s t w d U hw hd hsep hU
  have hint : ‖∮ z in C(c, r), f z / ((z - w) * ∏ a ∈ s, (z - a) ^ (t + 1))‖ ≤
      2 * π * r * (M / mu) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hr.le fun z hz => ?_
    obtain ⟨h1, h2⟩ := hR z (mem_sphere_iff_norm.1 hz)
    rw [norm_div]
    exact div_le_div₀ hM h1 hmu h2
  set P := ∏ a ∈ s, (w - a) ^ (t + 1) with hP
  set Y := ∑ a ∈ s, ∑ j ∈ 𝒠 (t + 1),
      iteratedDeriv j f a / (j ! : ℂ) *
        iteratedDeriv (t - j)
          (fun z => ((z - w) * ∏ b ∈ s.erase a, (z - b) ^ (t + 1))⁻¹) a /
        ((t - j) ! : ℂ) with hY
  have hPne : P ≠ 0 := residue_prod_pow_ne_zero s (fun _ => t + 1) w hw
  have hA : ‖f w / P + Y‖ ≤ r * M / mu := by
    rw [hid, norm_mul] at hint
    have h2pi : ‖(2 * π * 𝓧 : ℂ)‖ = 2 * π := by
      simp [abs_of_pos 𝕝]
    rw [h2pi] at hint
    have hpos : (0 : ℝ) < 2 * π := by positivity
    have : 2 * π * ‖f w / P + Y‖ ≤ 2 * π * (r * M / mu) := by
      calc _ ≤ _ := hint
        _ = _ := by ring
    exact le_of_mul_le_mul_left this hpos
  have hx : ‖f w / P‖ ≤ r * M / mu + ‖Y‖ := by
    have : f w / P = (f w / P + Y) - Y := by ring
    rw [this]
    exact (norm_sub_le _ _).trans (by linarith)
  have hfw : ‖f w‖ = ‖P‖ * ‖f w / P‖ := by
    rw [norm_div, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hPne)]
  rw [hfw]
  exact mul_le_mul_of_nonneg_left (hx.trans (by linarith)) (norm_nonneg _)

end RiemannMasullo.Baker

end

-- Extrap
section

/-! # The extrapolation argument: Baker Lemmas 6 and 7, analytic part

Ported from HOL Light, Baker/extrap.ml (jrh13/hol-light, commit 1a0c0e6).

For an abstract family `f m` of entire functions indexed by multi-indices `m : ℕ → ℕ` and closed
under differentiation with coefficients, `D (f m) = ∑ i < n, c m i * f (m + e_i) + c0 m * f m`:
bounds for the derivatives from bounds for the family, the interpolation bound for the nodes
`1, …, R` of multiplicity `S + 1` with explicit constants, one extrapolation step and the
induction over a sequence of steps (Lemma 6), and the bound at the rational points `l / k` from
smallness at the nodes `1, …, X` (Lemma 7, analytic part).

Conventions of this file (the same in every statement): HOL's `Cx(&l)` for a natural number `l`
is the cast `(l : ℂ)`; `complex_derivative g = \z. …` is `deriv g = fun z => …`; a hypothesis
`A /\ B ==> C` under a quantifier is curried to `A → B → C`; HOL's `a * b / c`, which HOL parses
as `a * (b / c)`, is written with the same tokens and Lean's parse `(a * b) / c`. -/

namespace RiemannMasullo.Baker

open Finset
open scoped Nat

/-! ### Higher derivatives of a family closed under differentiation -/

-- HOL Light: Baker/extrap.ml, HIGHER_COMPLEX_DERIVATIVE_VSUM.
theorem higher_complex_derivative_vsum {A : Type*} (f : A → ℂ → ℂ) (s : Set ℂ) (t : Finset A)
    (n : ℕ) (z : ℂ) (hs : IsOpen s) (hf : ∀ i ∈ t, DifferentiableOn ℂ (f i) s) (hz : z ∈ s) :
    iteratedDeriv n (fun w => ∑ i ∈ t, f i w) z = ∑ i ∈ t, iteratedDeriv n (f i) z :=
  iteratedDeriv_fun_sum fun i hi => ((hf i hi).contDiffOn hs).contDiffAt (hs.mem_nhds hz)

-- HOL Light: Baker/extrap.ml, HIGHER_COMPLEX_DERIVATIVE_LINCOMB.
theorem higher_complex_derivative_lincomb {A : Type*} (g : A → ℂ → ℂ) (h : ℂ → ℂ) (a : A → ℂ)
    (b : ℂ) (s : Finset A) (j : ℕ) (z : ℂ) (hg : ∀ i ∈ s, Differentiable ℂ (g i))
    (hh : Differentiable ℂ h) :
    iteratedDeriv j (fun w => ∑ i ∈ s, a i * g i w + b * h w) z =
      ∑ i ∈ s, a i * iteratedDeriv j (g i) z + b * iteratedDeriv j h z := by
  have hcd : ∀ {u : ℂ → ℂ}, Differentiable ℂ u → ContDiffAt ℂ j u z := fun hu =>
    (hu.differentiableOn.contDiffOn isOpen_univ).contDiffAt (isOpen_univ.mem_nhds (𝔬 z))
  have h1 : ContDiffAt ℂ j (fun w => ∑ i ∈ s, a i * g i w) z :=
    hcd (Differentiable.fun_sum fun i hi => (differentiable_const _).mul (hg i hi))
  have h2 : ContDiffAt ℂ j (fun w => b * h w) z := hcd ((differentiable_const _).mul hh)
  rw [iteratedDeriv_fun_add h1 h2,
    higher_complex_derivative_vsum (fun i w => a i * g i w) 𝔚 s j z isOpen_univ
      (fun i hi => ((differentiable_const _).mul (hg i hi)).differentiableOn) (𝔬 z)]
  congr 1
  · exact 𝒢 rfl fun i _ => by simp
  · simp

-- HOL Light: Baker/extrap.ml, NSUM_INCREMENT.
theorem nsum_increment (s : Finset ℕ) (m : ℕ → ℕ) (i : ℕ) (hi : i ∈ s) :
    ∑ r ∈ s, (if r = i then m r + 1 else m r) = ∑ r ∈ s, m r + 1 := by
  have h : ∀ r ∈ s, (if r = i then m r + 1 else m r) = m r + if r = i then 1 else 0 :=
    fun r _ => by split_ifs <;> rfl
  rw [𝒢 rfl h, 𝓢, 𝔴 s i]
  simp [hi]

-- HOL Light: Baker/extrap.ml, DERIVATIVE_FAMILY_BOUND_COEFF.
theorem derivative_family_bound_coeff (f : (ℕ → ℕ) → ℂ → ℂ) (c : (ℕ → ℕ) → ℕ → ℂ)
    (c0 : (ℕ → ℕ) → ℂ) (n S N : ℕ) (eps : ℝ) (z : ℂ)
    (hn : 1 ≤ n) (hf : ∀ m, Differentiable ℂ (f m))
    (hD : ∀ m, deriv (f m) = fun w =>
      ∑ i ∈ 𝒠 (n - 1 + 1), c m i * f (fun r => if r = i then m r + 1 else m r) w +
        c0 m * f m w)
    (hN : ∀ m, ∑ r ∈ 𝒠 (n - 1 + 1), m r < S →
      ∑ i ∈ 𝒠 (n - 1 + 1), ‖c m i‖ + ‖c0 m‖ ≤ (N : ℝ))
    (he : ∀ m, ∑ r ∈ 𝒠 (n - 1 + 1), m r ≤ S → ‖f m z‖ ≤ eps) :
    ∀ j m, ∑ r ∈ 𝒠 (n - 1 + 1), m r + j ≤ S →
      ‖iteratedDeriv j (f m) z‖ ≤ (N : ℝ) ^ j * eps := by
  have _ := hn
  have heps : 0 ≤ eps := (norm_nonneg _).trans (he (fun _ => 0) (by simp))
  intro j
  induction j with
  | zero =>
    intro m hm
    simpa using he m (by omega)
  | succ j ih =>
    intro m hm
    rw [iteratedDeriv_succ', hD m,
      higher_complex_derivative_lincomb _ _ _ _ _ _ _ (fun i _ => hf _) (hf m)]
    have hNm := hN m (by omega)
    have hpos : 0 ≤ (N : ℝ) ^ j * eps := by positivity
    calc ‖∑ i ∈ 𝒠 (n - 1 + 1),
            c m i * iteratedDeriv j (f (fun r => if r = i then m r + 1 else m r)) z +
          c0 m * iteratedDeriv j (f m) z‖
        ≤ ∑ i ∈ 𝒠 (n - 1 + 1), ‖c m i‖ * ((N : ℝ) ^ j * eps) +
          ‖c0 m‖ * ((N : ℝ) ^ j * eps) := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
            (𝒹 fun i hi => ?_)) ?_)
          · rw [norm_mul]
            refine mul_le_mul_of_nonneg_left (ih _ ?_) (norm_nonneg _)
            rw [nsum_increment _ m i hi]
            omega
          · rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (ih m (by omega)) (norm_nonneg _)
      _ = (∑ i ∈ 𝒠 (n - 1 + 1), ‖c m i‖ + ‖c0 m‖) * ((N : ℝ) ^ j * eps) := by
          rw [add_mul, 𝓅]
      _ ≤ (N : ℝ) * ((N : ℝ) ^ j * eps) := mul_le_mul_of_nonneg_right hNm hpos
      _ = (N : ℝ) ^ (j + 1) * eps := by ring

/-! ### Elementary estimates -/

private theorem extrap_real_abs_sub_num_ge_1 (m n : ℕ) (h : m ≠ n) :
    (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    exact le_abs.2 (Or.inr (by linarith))
  · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    exact le_abs.2 (Or.inl (by linarith))

private theorem extrap_norm_natCast_sub (x y : ℕ) :
    ‖(x : ℂ) - (y : ℂ)‖ = |(x : ℝ) - (y : ℝ)| := by
  have : (x : ℂ) - (y : ℂ) = (((x : ℝ) - (y : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [this, 𝓇, 𝓎]

private theorem extrap_nproduct_shift_binom (s h : ℕ) :
    ∏ j ∈ 𝒜 1 h, (s + j) = h ! * (s + h).choose h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [𝓷 (by omega), ih, 𝓖, ← add_assoc]
    have := 𝓹 (s + h) h
    calc h ! * (s + h).choose h * (s + h + 1) = h ! * ((s + h + 1) * (s + h).choose h) := by ring
      _ = h ! * ((s + h + 1).choose (h + 1) * (h + 1)) := by rw [this]
      _ = (h + 1) * h ! * (s + h + 1).choose (h + 1) := by ring

private theorem extrap_nproduct_shift_delete_bound (W R r : ℕ) (hr : 1 ≤ r) (hrR : r ≤ R)
    (hRW : R ≤ W) :
    (∏ b ∈ 𝒜 1 R, (W + b)) * 2 ^ (R - 1) ≤ W * 16 ^ W * (r - 1)! * (R - r)! := by
  rw [extrap_nproduct_shift_binom]
  have hfact : R ! = R * ((R - 1).choose (R - r) * (R - r)! * (r - 1)!) := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := R - 1) (k := R - r) (by omega)
    rw [show R - 1 - (R - r) = r - 1 by omega] at h
    rw [h]
    cases R with
    | zero => omega
    | succ k => simp [𝓖]
  have hc1 : (R - 1).choose (R - r) ≤ 2 ^ (R - 1) := 𝓬 _ _
  have hc2 : (W + R).choose R ≤ 2 ^ (W + R) := 𝓬 _ _
  have hpow : 2 ^ (R - 1) * 2 ^ (W + R) * 2 ^ (R - 1) ≤ 16 ^ W := by
    rw [← pow_add, ← pow_add, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
    exact 𝓐 (by norm_num) (by omega)
  rw [hfact]
  calc R * ((R - 1).choose (R - r) * (R - r)! * (r - 1)!) * (W + R).choose R * 2 ^ (R - 1)
      ≤ R * (2 ^ (R - 1) * (R - r)! * (r - 1)!) * 2 ^ (W + R) * 2 ^ (R - 1) := by gcongr
    _ = (2 ^ (R - 1) * 2 ^ (W + R) * 2 ^ (R - 1)) * (R * ((r - 1)! * (R - r)!)) := by ring
    _ ≤ 16 ^ W * (W * ((r - 1)! * (R - r)!)) := by gcongr
    _ = W * 16 ^ W * (r - 1)! * (R - r)! := by ring

private theorem extrap_prod_cast_Icc (k : ℕ) : ∏ c ∈ 𝒜 1 k, (c : ℝ) = (k ! : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [𝓷 (by omega), ih, 𝓖]
    push_cast
    ring

private theorem extrap_product_abs_diff_delete (r R : ℕ) (hr : 1 ≤ r) (hrR : r ≤ R) :
    ∏ b ∈ (𝒜 1 R).erase r, |(r : ℝ) - (b : ℝ)| =
      ((r - 1)! : ℝ) * ((R - r)! : ℝ) := by
  have hsplit : (𝒜 1 R).erase r = 𝒜 1 (r - 1) ∪ 𝒜 (r + 1) R := by
    ext x
    simp only [𝕃, 𝒤, 𝕂]
    omega
  have hdisj : Disjoint (𝒜 1 (r - 1)) (𝒜 (r + 1) R) :=
    𝔄.2 fun x h1 h2 => by
      simp only [𝒤] at h1 h2
      omega
  rw [hsplit, 𝔺 hdisj, ← extrap_prod_cast_Icc, ← extrap_prod_cast_Icc]
  congr 1
  · refine 𝔾 (fun b => r - b) (fun c => r - c) ?_ ?_ ?_ ?_ ?_
    · intro b hb
      simp only [𝒤] at hb ⊢
      omega
    · intro b hb
      simp only [𝒤] at hb ⊢
      omega
    · intro b hb
      simp only [𝒤] at hb
      omega
    · intro b hb
      simp only [𝒤] at hb
      omega
    · intro b hb
      simp only [𝒤] at hb
      have hbr : (b : ℝ) ≤ r := by exact_mod_cast (by omega : b ≤ r)
      rw [𝕡 (by omega), abs_of_nonneg (by linarith)]
  · refine 𝔾 (fun b => b - r) (fun c => c + r) ?_ ?_ ?_ ?_ ?_
    · intro b hb
      simp only [𝒤] at hb ⊢
      omega
    · intro b hb
      simp only [𝒤] at hb ⊢
      omega
    · intro b hb
      simp only [𝒤] at hb
      omega
    · intro b hb
      simp only [𝒤] at hb
      omega
    · intro b hb
      simp only [𝒤] at hb
      have hbr : (r : ℝ) ≤ b := by exact_mod_cast (by omega : r ≤ b)
      rw [𝕡 (by omega), abs_sub_comm, abs_of_nonneg (by linarith)]

private theorem extrap_real_pow_ratio_inv_le (x y c e : ℝ) (k : ℕ) (hx : 0 ≤ x)
    (hxc : x ≤ c * y) (hy : 0 < y) (he : 0 < e) :
    x ^ k * (e⁻¹ * y ^ k)⁻¹ ≤ e * c ^ k := by
  have hyk : 0 < y ^ k := pow_pos hy k
  have h1 : x ^ k ≤ c ^ k * y ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hx hxc k
  have e1 : x ^ k * (e⁻¹ * y ^ k)⁻¹ = e * (x ^ k / y ^ k) := by
    rw [mul_inv, inv_inv]
    ring
  rw [e1]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hyk).2 h1) he.le

/-! ### Interpolation bound for a finite set of nodes of multiplicity `S + 1` -/

private theorem extrap_circle_nodes_lower_bound (s : Finset ℂ) (w z : ℂ) (t : ℕ) (rho : ℝ)
    (hw : ‖w‖ ≤ rho / 2) (hs : ∀ a ∈ s, ‖a‖ ≤ rho / 2) (hz : ‖z‖ = rho) :
    (rho / 2) * (rho / 2) ^ (s.card * (t + 1)) ≤
      ‖(z - w) * ∏ a ∈ s, (z - a) ^ (t + 1)‖ := by
  have h0 : 0 ≤ rho / 2 := (norm_nonneg _).trans hw
  have hsub : ∀ a : ℂ, ‖a‖ ≤ rho / 2 → rho / 2 ≤ ‖z - a‖ := fun a ha => by
    have := norm_sub_norm_le z a
    linarith
  rw [norm_mul, norm_prod]
  have hpow : (rho / 2) ^ (s.card * (t + 1)) = ∏ _a ∈ s, (rho / 2) ^ (t + 1) := by
    rw [𝓈, ← pow_mul, mul_comm]
  rw [hpow]
  refine mul_le_mul (hsub w hw) (𝒰 (fun _ _ => by positivity) fun a ha => ?_)
    (𝓃 fun _ _ => by positivity) (norm_nonneg _)
  rw [norm_pow]
  exact pow_le_pow_left₀ h0 (hsub a (hs a ha)) _

private theorem extrap_small_circle_nodes_upper_bound (s : Finset ℂ) (w a z : ℂ) (d : ℝ)
    (t : ℕ) (hd : 0 < d) (hwa : 2 * d ≤ ‖w - a‖)
    (hab : ∀ b ∈ s, b ≠ a → 2 * d ≤ ‖a - b‖) (hz : ‖z - a‖ = d) :
    ‖((z - w) * ∏ b ∈ s.erase a, (z - b) ^ (t + 1))⁻¹‖ ≤
      (d * (∏ b ∈ s.erase a, ‖a - b‖ / 2) ^ (t + 1))⁻¹ := by
  have hQ : 0 < ∏ b ∈ s.erase a, ‖a - b‖ / 2 := 𝓱 fun b hb => by
    have := hab b (𝒿 hb) (𝓓 hb)
    linarith
  rw [norm_inv, norm_mul, norm_prod]
  simp only [norm_pow]
  rw [𝕈]
  refine inv_anti₀ (mul_pos hd (pow_pos hQ _)) ?_
  have h1 : d ≤ ‖z - w‖ := by
    have h := norm_add_le (w - z) (z - a)
    rw [show w - z + (z - a) = w - a by ring, norm_sub_rev w z] at h
    linarith
  have h2 : ∏ b ∈ s.erase a, ‖a - b‖ / 2 ≤ ∏ b ∈ s.erase a, ‖z - b‖ := 𝒰 (fun _ _ => by positivity) fun b hb => by
      have hb' := hab b (𝒿 hb) (𝓓 hb)
      have h := norm_add_le (a - z) (z - b)
      rw [show a - z + (z - b) = a - b by ring, norm_sub_rev a z] at h
      linarith
  exact mul_le_mul h1 (pow_le_pow_left₀ hQ.le h2 _) (pow_nonneg hQ.le _) (norm_nonneg _)

private theorem extrap_taylor_coeff_sum_bound (g : ℕ → ℝ) (n S : ℕ) (eps u d : ℝ)
    (heps : 0 ≤ eps) (hu : 0 ≤ u) (hd : 0 < d) (hd1 : d ≤ 1)
    (hg : ∀ j, j ≤ S → g j ≤ (n : ℝ) ^ j * eps) :
    ∑ j ∈ 𝒠 (S + 1), g j / (j ! : ℝ) * u / d ^ (S - j) ≤
      eps * u * d⁻¹ ^ S * 𝒝 n := by
  have hdi : 1 ≤ d⁻¹ := (one_le_inv₀ hd).2 hd1
  have hdi0 : 0 ≤ d⁻¹ := by positivity
  calc ∑ j ∈ 𝒠 (S + 1), g j / (j ! : ℝ) * u / d ^ (S - j)
      ≤ ∑ j ∈ 𝒠 (S + 1), (n : ℝ) ^ j / (j ! : ℝ) * (eps * u * d⁻¹ ^ S) := by
        refine 𝒹 fun j hj => ?_
        have hj' : j ≤ S := 𝓉.1 (𝒱.1 hj)
        have hfac : (0 : ℝ) < (j ! : ℝ) := by positivity
        have h1 : g j / (j ! : ℝ) ≤ (n : ℝ) ^ j * eps / (j ! : ℝ) :=
          div_le_div_of_nonneg_right (hg j hj') hfac.le
        have h2 : d⁻¹ ^ (S - j) ≤ d⁻¹ ^ S := pow_le_pow_right₀ hdi (𝕩 _ _)
        calc g j / (j ! : ℝ) * u / d ^ (S - j) = g j / (j ! : ℝ) * (u * d⁻¹ ^ (S - j)) := by
              rw [inv_pow]
              ring
          _ ≤ (n : ℝ) ^ j * eps / (j ! : ℝ) * (u * d⁻¹ ^ S) :=
              mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 hu)
                (mul_nonneg hu (pow_nonneg hdi0 _)) (by positivity)
          _ = (n : ℝ) ^ j / (j ! : ℝ) * (eps * u * d⁻¹ ^ S) := by ring
    _ = (∑ j ∈ 𝒠 (S + 1), (n : ℝ) ^ j / (j ! : ℝ)) * (eps * u * d⁻¹ ^ S) := by
        rw [𝓅]
    _ ≤ 𝒝 n * (eps * u * d⁻¹ ^ S) :=
        mul_le_mul_of_nonneg_right (ě (𝒡 n) _)
          (by positivity)
    _ = eps * u * d⁻¹ ^ S * 𝒝 n := by ring

private theorem extrap_interpolation_nodes_bound (f : ℂ → ℂ) (s : Finset ℂ) (S : ℕ) (w : ℂ)
    (rho d M eps : ℝ) (n : ℕ) (hf : Differentiable ℂ f) (hrho : 0 < rho)
    (hw : ‖w‖ ≤ rho / 2) (hs : ∀ a ∈ s, ‖a‖ ≤ rho / 2) (hd : 0 < d) (hd1 : d ≤ 1)
    (hwa : ∀ a ∈ s, 2 * d ≤ ‖w - a‖)
    (hab : ∀ a ∈ s, ∀ b ∈ s, b ≠ a → 2 * d ≤ ‖a - b‖)
    (hM : ∀ z, ‖z‖ = rho → ‖f z‖ ≤ M) (heps : 0 ≤ eps)
    (hder : ∀ a ∈ s, ∀ j, j ≤ S → ‖iteratedDeriv j f a‖ ≤ (n : ℝ) ^ j * eps) :
    ‖f w‖ ≤ ‖∏ a ∈ s, (w - a) ^ (S + 1)‖ *
        (rho * M / ((rho / 2) * (rho / 2) ^ (s.card * (S + 1)))) +
      eps * d⁻¹ ^ S * 𝒝 n *
        ∑ a ∈ s, ‖∏ b ∈ s, (w - b) ^ (S + 1)‖ *
          (d * (∏ b ∈ s.erase a, ‖a - b‖ / 2) ^ (S + 1))⁻¹ := by
  have hws : w ∉ s := fun h => by
    have := hwa w h
    rw [sub_self, norm_zero] at this
    linarith
  have hU0 : ∀ a : ℂ, 0 ≤ (d * (∏ b ∈ s.erase a, ‖a - b‖ / 2) ^ (S + 1))⁻¹ := fun a =>
    inv_nonneg.2 (mul_nonneg hd.le (pow_nonneg (𝓃 fun _ _ => by positivity) _))
  have hmu : 0 < (rho / 2) * (rho / 2) ^ (s.card * (S + 1)) := by positivity
  have key := interpolation_residue_bound f s S w 0 rho d M
    ((rho / 2) * (rho / 2) ^ (s.card * (S + 1)))
    (fun a => (d * (∏ b ∈ s.erase a, ‖a - b‖ / 2) ^ (S + 1))⁻¹) hf hws
    (by rw [sub_zero]; linarith)
    (fun a ha => by rw [sub_zero]; linarith [hs a ha]) hd
    (fun a ha => ⟨by linarith [hwa a ha], fun b hb hne => by
      have := hab a ha b hb hne
      rw [norm_sub_rev] at this
      linarith⟩)
    hmu
    (fun z hz => by
      rw [sub_zero] at hz
      exact ⟨hM z hz, extrap_circle_nodes_lower_bound s w z S rho hw hs hz⟩)
    (fun a z ha hz => extrap_small_circle_nodes_upper_bound s w a z d S hd (hwa a ha)
      (fun b hb hne => hab a ha b hb hne) hz)
  refine key.trans ?_
  rw [mul_add]
  refine add_le_add le_rfl ?_
  calc ‖∏ a ∈ s, (w - a) ^ (S + 1)‖ *
        ∑ a ∈ s, ∑ j ∈ 𝒠 (S + 1), ‖iteratedDeriv j f a‖ / (j ! : ℝ) *
          (d * (∏ b ∈ s.erase a, ‖a - b‖ / 2) ^ (S + 1))⁻¹ / d ^ (S - j)
      ≤ ‖∏ a ∈ s, (w - a) ^ (S + 1)‖ *
        ∑ a ∈ s, eps * (d * (∏ b ∈ s.erase a, ‖a - b‖ / 2) ^ (S + 1))⁻¹ * d⁻¹ ^ S * 𝒝 n := by
        refine mul_le_mul_of_nonneg_left (𝒹 fun a ha => ?_) (norm_nonneg _)
        exact extrap_taylor_coeff_sum_bound (fun j => ‖iteratedDeriv j f a‖) n S eps _ d heps
          (hU0 a) hd hd1 (fun j hj => hder a ha j hj)
    _ = _ := by
        rw [𝒨, 𝒨]
        refine 𝒢 rfl fun a _ => ?_
        ring

/-! ### Integer nodes `1, …, R` -/

private theorem extrap_integer_nodes_product_ratio (w : ℂ) (R r W : ℕ) (hr : 1 ≤ r)
    (hrR : r ≤ R) (hRW : R ≤ W) (hw : ‖w‖ ≤ W) :
    ∏ b ∈ 𝒜 1 R, ‖w - (b : ℂ)‖ ≤
      ((W : ℝ) * 16 ^ W) * ∏ b ∈ (𝒜 1 R).erase r, (|(r : ℝ) - (b : ℝ)| / 2) := by
  have h1 : ∏ b ∈ 𝒜 1 R, ‖w - (b : ℂ)‖ ≤ ∏ b ∈ 𝒜 1 R, ((W : ℝ) + b) := 𝒰 (fun _ _ => norm_nonneg _) fun b _ => by
      calc ‖w - (b : ℂ)‖ ≤ ‖w‖ + ‖(b : ℂ)‖ := norm_sub_le _ _
        _ ≤ W + b := by rw [𝒣]; linarith
  have h2 := extrap_nproduct_shift_delete_bound W R r hr hrR hRW
  have h2' : (∏ b ∈ 𝒜 1 R, ((W : ℝ) + b)) * 2 ^ (R - 1) ≤
      W * 16 ^ W * ((r - 1)! : ℝ) * ((R - r)! : ℝ) := by exact_mod_cast h2
  have hcard : ((𝒜 1 R).erase r).card = R - 1 := by
    rw [𝔙 (𝒤.2 ⟨hr, hrR⟩), 𝓋, 𝒴]
  rw [𝖗, 𝓈, hcard,
    extrap_product_abs_diff_delete r R hr hrR]
  have hy : (0 : ℝ) < 2 ^ (R - 1) := by positivity
  rw [← mul_div_assoc, le_div_iff₀ hy]
  calc (∏ b ∈ 𝒜 1 R, ‖w - (b : ℂ)‖) * 2 ^ (R - 1)
      ≤ (∏ b ∈ 𝒜 1 R, ((W : ℝ) + b)) * 2 ^ (R - 1) :=
        mul_le_mul_of_nonneg_right h1 hy.le
    _ ≤ W * 16 ^ W * ((r - 1)! : ℝ) * ((R - r)! : ℝ) := h2'
    _ = _ := by ring

private theorem extrap_interpolation_main_term_bound (x rho M : ℝ) (W R S : ℕ) (hx : 0 ≤ x)
    (hxW : x ≤ (2 * (W : ℝ)) ^ R) (hM : 0 ≤ M) (hrho : 0 < rho) :
    x ^ (S + 1) * (rho * M / ((rho / 2) * (rho / 2) ^ (R * (S + 1)))) ≤
      2 * M * (4 * (W : ℝ) / rho) ^ (R * (S + 1)) := by
  have hX : x ^ (S + 1) ≤ (2 * (W : ℝ)) ^ (R * (S + 1)) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ hx hxW _
  have hA : 0 < (rho / 2) ^ (R * (S + 1)) := by positivity
  have h4 : (4 * (W : ℝ) / rho) ^ (R * (S + 1)) =
      (2 * (W : ℝ)) ^ (R * (S + 1)) / (rho / 2) ^ (R * (S + 1)) := by
    rw [← div_pow]
    congr 1
    field_simp
    ring
  have key : ∀ A B X : ℝ, 0 < A → X ≤ B →
      X * (rho * M / ((rho / 2) * A)) ≤ 2 * M * (B / A) := by
    intro A B X hA hXB
    have e : X * (rho * M / ((rho / 2) * A)) = 2 * M * (X / A) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hXB hA.le) (by positivity)
  rw [h4]
  exact key _ _ _ hA hX

private theorem extrap_norm_cproduct_integer_nodes (w : ℂ) (R S : ℕ) :
    ‖∏ a ∈ (𝒜 1 R).image (fun r : ℕ => (r : ℂ)), (w - a) ^ S‖ =
      (∏ b ∈ 𝒜 1 R, ‖w - (b : ℂ)‖) ^ S := by
  rw [𝔿 fun x _ y _ h => 𝓗 h, norm_prod, ← 𝕈]
  exact 𝒩 rfl fun b _ => norm_pow _ _

private theorem extrap_product_integer_nodes_delete (R r : ℕ) :
    ∏ b ∈ ((𝒜 1 R).image (fun x : ℕ => (x : ℂ))).erase (r : ℂ), ‖(r : ℂ) - b‖ / 2 =
      ∏ b ∈ (𝒜 1 R).erase r, (|(r : ℝ) - (b : ℝ)| / 2) := by
  rw [← Ą (f := fun x : ℕ => (x : ℂ)) 𝓗, 𝔿 fun x _ y _ h => 𝓗 h]
  exact 𝒩 rfl fun b _ => by rw [extrap_norm_natCast_sub]

-- HOL Light: Baker/extrap.ml, INTEGER_NODES_INTERPOLATION_BOUND.
theorem integer_nodes_interpolation_bound (f : ℂ → ℂ) (n R S q W : ℕ) (w : ℂ) (rho M eps : ℝ)
    (hf : Differentiable ℂ f) (hR : 1 ≤ R) (hRW : R ≤ W) (hq : 1 ≤ q) (hw : ‖w‖ ≤ (W : ℝ))
    (hsep : ∀ r : ℕ, 1 ≤ r → r ≤ R → (q : ℝ)⁻¹ ≤ ‖w - (r : ℂ)‖)
    (hrho : 4 * (W : ℝ) ≤ rho)
    (hM : ∀ z : ℂ, ‖z‖ = rho → ‖f z‖ ≤ M)
    (hd : ∀ r j : ℕ, 1 ≤ r → r ≤ R → j ≤ S →
      ‖iteratedDeriv j f (r : ℂ)‖ ≤ (n : ℝ) ^ j * eps) :
    ‖f w‖ ≤ 2 * M * (4 * (W : ℝ) / rho) ^ (R * (S + 1)) +
      eps * 2 * (q : ℝ) * (R : ℝ) * (2 * (q : ℝ)) ^ S * 𝒝 n *
        ((W : ℝ) * 16 ^ W) ^ (S + 1) := by
  have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast hR.trans hRW
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hrho0 : 0 < rho := by linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans
    (hM (rho : ℂ) (by rw [𝓇, 𝓎, abs_of_pos hrho0]))
  have heps : 0 ≤ eps := by
    have h := hd 1 0 le_rfl hR (𝓌 _)
    rw [pow_zero, one_mul] at h
    exact (norm_nonneg _).trans h
  have hd0 : 0 < (2 * (q : ℝ))⁻¹ := by positivity
  have hd1 : (2 * (q : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h2d : 2 * (2 * (q : ℝ))⁻¹ = (q : ℝ)⁻¹ := by
    field_simp
  have hmem : ∀ a ∈ (𝒜 1 R).image (fun r : ℕ => (r : ℂ)),
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ R ∧ (r : ℂ) = a := fun a ha => by
    obtain ⟨r, hr, rfl⟩ := 𝖞.1 ha
    exact ⟨r, (𝒤.1 hr).1, (𝒤.1 hr).2, rfl⟩
  have key := extrap_interpolation_nodes_bound f
    ((𝒜 1 R).image (fun r : ℕ => (r : ℂ))) S w rho (2 * (q : ℝ))⁻¹ M eps n hf hrho0
    (by linarith)
    (fun a ha => by
      obtain ⟨r, _, hr2, rfl⟩ := hmem a ha
      have : (r : ℝ) ≤ W := by exact_mod_cast hr2.trans hRW
      rw [𝒣]
      linarith)
    hd0 hd1
    (fun a ha => by
      obtain ⟨r, hr1, hr2, rfl⟩ := hmem a ha
      rw [h2d]
      exact hsep r hr1 hr2)
    (fun a ha b hb hne => by
      obtain ⟨x, _, _, rfl⟩ := hmem a ha
      obtain ⟨y, _, _, rfl⟩ := hmem b hb
      have hxy : x ≠ y := fun h => hne (by rw [h])
      rw [h2d, extrap_norm_natCast_sub]
      exact (inv_le_one_of_one_le₀ hq1).trans (extrap_real_abs_sub_num_ge_1 x y hxy))
    hM heps
    (fun a ha j hj => by
      obtain ⟨r, hr1, hr2, rfl⟩ := hmem a ha
      exact hd r j hr1 hr2 hj)
  have hcard : ((𝒜 1 R).image (fun r : ℕ => (r : ℂ))).card = R := by
    rw [ē _ 𝓗, 𝓋, 𝒴]
  rw [𝖋 fun x _ y _ h => 𝓗 h, hcard, inv_inv] at key
  simp only [extrap_norm_cproduct_integer_nodes, extrap_product_integer_nodes_delete] at key
  have hPw0 : 0 ≤ ∏ b ∈ 𝒜 1 R, ‖w - (b : ℂ)‖ := 𝓃 fun _ _ => norm_nonneg _
  have hPwW : ∏ b ∈ 𝒜 1 R, ‖w - (b : ℂ)‖ ≤ (2 * (W : ℝ)) ^ R := by
    calc ∏ b ∈ 𝒜 1 R, ‖w - (b : ℂ)‖ ≤ ∏ _b ∈ 𝒜 1 R, (2 * (W : ℝ)) := 𝒰 (fun _ _ => norm_nonneg _) fun b hb => by
            have : (b : ℝ) ≤ W := by exact_mod_cast (𝒤.1 hb).2.trans hRW
            calc ‖w - (b : ℂ)‖ ≤ ‖w‖ + ‖(b : ℂ)‖ := norm_sub_le _ _
              _ ≤ 2 * W := by rw [𝒣]; linarith
      _ = (2 * (W : ℝ)) ^ R := by
          rw [𝓈, 𝓋, 𝒴]
  have hterm1 := extrap_interpolation_main_term_bound _ rho M W R S hPw0 hPwW hM0 hrho0
  have hterm2 : ∀ r ∈ 𝒜 1 R,
      (∏ b ∈ 𝒜 1 R, ‖w - (b : ℂ)‖) ^ (S + 1) *
        ((2 * (q : ℝ))⁻¹ *
          (∏ b ∈ (𝒜 1 R).erase r, (|(r : ℝ) - (b : ℝ)| / 2)) ^ (S + 1))⁻¹ ≤
      (2 * (q : ℝ)) * ((W : ℝ) * 16 ^ W) ^ (S + 1) := by
    intro r hr
    have hr' := 𝒤.1 hr
    have hQ : 0 < ∏ b ∈ (𝒜 1 R).erase r, (|(r : ℝ) - (b : ℝ)| / 2) := 𝓱 fun b hb => by
        have := extrap_real_abs_sub_num_ge_1 r b (𝓓 hb).symm
        linarith
    exact extrap_real_pow_ratio_inv_le _ _ ((W : ℝ) * 16 ^ W) (2 * (q : ℝ)) (S + 1) hPw0
      (extrap_integer_nodes_product_ratio w R r W hr'.1 hr'.2 hRW hw) hQ (by positivity)
  have hcoef : 0 ≤ eps * (2 * (q : ℝ)) ^ S * 𝒝 n := by positivity
  calc ‖f w‖ ≤ _ := key
    _ ≤ 2 * M * (4 * (W : ℝ) / rho) ^ (R * (S + 1)) +
        eps * (2 * (q : ℝ)) ^ S * 𝒝 n *
          ∑ _r ∈ 𝒜 1 R, (2 * (q : ℝ)) * ((W : ℝ) * 16 ^ W) ^ (S + 1) :=
        add_le_add hterm1 (mul_le_mul_of_nonneg_left (𝒹 hterm2) hcoef)
    _ = _ := by
        rw [𝓪, 𝓋, 𝒴, nsmul_eq_mul]
        ring

/-! ### Baker Lemma 6: the extrapolation step and the induction -/

-- HOL Light: Baker/extrap.ml, EXTRAPOLATION_STEP_COEFF.
theorem extrapolation_step_coeff (f : (ℕ → ℕ) → ℂ → ℂ) (c : (ℕ → ℕ) → ℕ → ℂ)
    (c0 : (ℕ → ℕ) → ℂ) (n R R' S : ℕ) (rho M V eps : ℝ) (N : ℕ)
    (hn : 1 ≤ n) (hf : ∀ m, Differentiable ℂ (f m))
    (hD : ∀ m, deriv (f m) = fun z =>
      ∑ i ∈ 𝒠 (n - 1 + 1), c m i * f (fun r => if r = i then m r + 1 else m r) z +
        c0 m * f m z)
    (hN : ∀ m, ∑ r ∈ 𝒠 (n - 1 + 1), m r < 2 * S →
      ∑ i ∈ 𝒠 (n - 1 + 1), ‖c m i‖ + ‖c0 m‖ ≤ (N : ℝ))
    (hR : 1 ≤ R) (hRR : R ≤ R') (hrho : 4 * (R' : ℝ) ≤ rho)
    (he : ∀ (m : ℕ → ℕ) (r : ℕ), ∑ r ∈ 𝒠 (n - 1 + 1), m r ≤ 2 * S → 1 ≤ r → r ≤ R →
      ‖f m (r : ℂ)‖ ≤ eps)
    (hM : ∀ (m : ℕ → ℕ) (z : ℂ), ∑ r ∈ 𝒠 (n - 1 + 1), m r ≤ S → ‖z‖ = rho →
      ‖f m z‖ ≤ M)
    (hV : ∀ (m : ℕ → ℕ) (l : ℕ), ∑ r ∈ 𝒠 (n - 1 + 1), m r ≤ S → R < l → l ≤ R' →
      ‖f m (l : ℂ)‖ ≤ eps ∨ V < ‖f m (l : ℂ)‖)
    (hbound : 2 * M * (4 * (R' : ℝ) / rho) ^ (R * (S + 1)) +
      eps * 2 * (R : ℝ) * 2 ^ S * 𝒝 N * ((R' : ℝ) * 16 ^ R') ^ (S + 1) ≤ V) :
    ∀ (m : ℕ → ℕ) (l : ℕ), ∑ r ∈ 𝒠 (n - 1 + 1), m r ≤ S → R < l → l ≤ R' →
      ‖f m (l : ℂ)‖ ≤ eps := by
  intro m l hm hl1 hl2
  rcases hV m l hm hl1 hl2 with h | h
  · exact h
  exfalso
  have hb := integer_nodes_interpolation_bound (f m) N R S 1 R' (l : ℂ) rho M eps (hf m) hR hRR
    le_rfl (by rw [𝒣]; exact_mod_cast hl2)
    (fun r hr1 hr2 => by
      rw [extrap_norm_natCast_sub, 𝔎, inv_one]
      exact extrap_real_abs_sub_num_ge_1 l r (by omega))
    hrho (fun z hz => hM m z hm hz)
    (fun r j hr1 hr2 hj =>
      derivative_family_bound_coeff f c c0 n (2 * S) N eps (r : ℂ) hn hf hD hN
        (fun m' hm' => he m' r hm' hr1 hr2) j m (by omega))
  rw [𝔎, mul_one, mul_one] at hb
  linarith

-- HOL Light: Baker/extrap.ml, EXTRAPOLATION_INDUCTION_COEFF.
theorem extrapolation_induction_coeff (f : (ℕ → ℕ) → ℂ → ℂ) (c : (ℕ → ℕ) → ℕ → ℂ)
    (c0 : (ℕ → ℕ) → ℂ) (n : ℕ) (R S : ℕ → ℕ) (rho M V : ℕ → ℝ) (eps : ℝ) (J N : ℕ)
    (hn : 1 ≤ n) (hf : ∀ m, Differentiable ℂ (f m))
    (hD : ∀ m, deriv (f m) = fun z =>
      ∑ i ∈ 𝒠 (n - 1 + 1), c m i * f (fun r => if r = i then m r + 1 else m r) z +
        c0 m * f m z)
    (hN : ∀ m, ∑ r ∈ 𝒠 (n - 1 + 1), m r < S 0 →
      ∑ i ∈ 𝒠 (n - 1 + 1), ‖c m i‖ + ‖c0 m‖ ≤ (N : ℝ))
    (hR0 : 1 ≤ R 0)
    (hstep : ∀ K, K < J →
      R K ≤ R (K + 1) ∧ 2 * S (K + 1) ≤ S K ∧
      4 * (R (K + 1) : ℝ) ≤ rho K ∧
      (∀ (m : ℕ → ℕ) (z : ℂ), ∑ r ∈ 𝒠 (n - 1 + 1), m r ≤ S (K + 1) → ‖z‖ = rho K →
        ‖f m z‖ ≤ M K) ∧
      (∀ (m : ℕ → ℕ) (l : ℕ), ∑ r ∈ 𝒠 (n - 1 + 1), m r ≤ S (K + 1) → R K < l →
        l ≤ R (K + 1) → ‖f m (l : ℂ)‖ ≤ eps ∨ V K < ‖f m (l : ℂ)‖) ∧
      2 * M K * (4 * (R (K + 1) : ℝ) / rho K) ^ (R K * (S (K + 1) + 1)) +
        eps * 2 * (R K : ℝ) * 2 ^ S (K + 1) * 𝒝 N *
          ((R (K + 1) : ℝ) * 16 ^ R (K + 1)) ^ (S (K + 1) + 1) ≤ V K)
    (h0 : ∀ (m : ℕ → ℕ) (l : ℕ), ∑ r ∈ 𝒠 (n - 1 + 1), m r ≤ S 0 → 1 ≤ l → l ≤ R 0 →
      ‖f m (l : ℂ)‖ ≤ eps) :
    ∀ (m : ℕ → ℕ) (l : ℕ), ∑ r ∈ 𝒠 (n - 1 + 1), m r ≤ S J → 1 ≤ l → l ≤ R J →
      ‖f m (l : ℂ)‖ ≤ eps := by
  have main : ∀ K, K ≤ J → 1 ≤ R K ∧ S K ≤ S 0 ∧
      ∀ (m : ℕ → ℕ) (l : ℕ), ∑ r ∈ 𝒠 (n - 1 + 1), m r ≤ S K → 1 ≤ l → l ≤ R K →
        ‖f m (l : ℂ)‖ ≤ eps := by
    intro K
    induction K with
    | zero => exact fun _ => ⟨hR0, le_rfl, h0⟩
    | succ K ih =>
      intro hK
      obtain ⟨hRK, hSK, hK0⟩ := ih (by omega)
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hstep K (by omega)
      refine ⟨by omega, by omega, ?_⟩
      have step := extrapolation_step_coeff f c c0 n (R K) (R (K + 1)) (S (K + 1)) (rho K) (M K)
        (V K) eps N hn hf hD (fun m hm => hN m (by omega)) hRK h1 h3
        (fun m r hm hr1 hr2 => hK0 m r (by omega) hr1 hr2) h4 h5 h6
      intro m l hm hl1 hl2
      by_cases hl : l ≤ R K
      · exact hK0 m l (by omega) hl1 hl
      · exact step m l hm (by omega) hl2
  exact (main J le_rfl).2.2

-- HOL Light: Baker/extrap.ml, EXTRAPOLATION_INDUCTION.
theorem extrapolation_induction (f : (ℕ → ℕ) → ℂ → ℂ) (n : ℕ) (R S : ℕ → ℕ)
    (rho M V : ℕ → ℝ) (eps : ℝ) (J : ℕ)
    (hn : 1 ≤ n) (hf : ∀ m, Differentiable ℂ (f m))
    (hD : ∀ m, deriv (f m) = fun z =>
      ∑ i ∈ 𝒠 (n - 1 + 1), f (fun r => if r = i then m r + 1 else m r) z)
    (hR0 : 1 ≤ R 0)
    (hstep : ∀ K, K < J →
      R K ≤ R (K + 1) ∧ 2 * S (K + 1) ≤ S K ∧
      4 * (R (K + 1) : ℝ) ≤ rho K ∧
      (∀ (m : ℕ → ℕ) (z : ℂ), ∑ r ∈ 𝒠 (n - 1 + 1), m r ≤ S (K + 1) → ‖z‖ = rho K →
        ‖f m z‖ ≤ M K) ∧
      (∀ (m : ℕ → ℕ) (l : ℕ), ∑ r ∈ 𝒠 (n - 1 + 1), m r ≤ S (K + 1) → R K < l →
        l ≤ R (K + 1) → ‖f m (l : ℂ)‖ ≤ eps ∨ V K < ‖f m (l : ℂ)‖) ∧
      2 * M K * (4 * (R (K + 1) : ℝ) / rho K) ^ (R K * (S (K + 1) + 1)) +
        eps * 2 * (R K : ℝ) * 2 ^ S (K + 1) * 𝒝 n *
          ((R (K + 1) : ℝ) * 16 ^ R (K + 1)) ^ (S (K + 1) + 1) ≤ V K)
    (h0 : ∀ (m : ℕ → ℕ) (l : ℕ), ∑ r ∈ 𝒠 (n - 1 + 1), m r ≤ S 0 → 1 ≤ l → l ≤ R 0 →
      ‖f m (l : ℂ)‖ ≤ eps) :
    ∀ (m : ℕ → ℕ) (l : ℕ), ∑ r ∈ 𝒠 (n - 1 + 1), m r ≤ S J → 1 ≤ l → l ≤ R J →
      ‖f m (l : ℂ)‖ ≤ eps := by
  have hnn : n - 1 + 1 = n := 𝓀 hn
  refine extrapolation_induction_coeff f (fun _ _ => 1) (fun _ => 0) n R S rho M V eps J n hn hf
    (fun m => ?_) (fun m _ => ?_) hR0 hstep h0
  · rw [hD m]
    funext z
    simp
  · simp [hnn]

/-! ### Baker Lemma 7, analytic part: the rational points `l / k` -/

/-- HOL Light: Baker/extrap.ml, RATIONAL_EXTRAPOLATION_COEFF_GEN. Baker Lemma 7 with coefficients,
analytic part: the bound for the member `f m0` at a rational point `l / q` with `l ≤ q X` that is
not one of the nodes `1, …, X` (also at `l = 0`), from smallness of the members with
`|m| ≤ |m0| + Y` at the nodes. -/
theorem rational_extrapolation_coeff_gen (f : (ℕ → ℕ) → ℂ → ℂ) (c : (ℕ → ℕ) → ℕ → ℂ)
    (c0 : (ℕ → ℕ) → ℂ) (n X Y : ℕ) (m0 : ℕ → ℕ) (q l : ℕ) (rho M eps : ℝ) (N : ℕ)
    (hn : 1 ≤ n) (hf : ∀ m, Differentiable ℂ (f m))
    (hD : ∀ m, deriv (f m) = fun z =>
      ∑ i ∈ 𝒠 (n - 1 + 1), c m i * f (fun r => if r = i then m r + 1 else m r) z +
        c0 m * f m z)
    (hN : ∀ m, ∑ r ∈ 𝒠 (n - 1 + 1), m r < ∑ r ∈ 𝒠 (n - 1 + 1), m0 r + Y →
      ∑ i ∈ 𝒠 (n - 1 + 1), ‖c m i‖ + ‖c0 m‖ ≤ (N : ℝ))
    (hX : 1 ≤ X) (hq : 1 ≤ q) (hl : l ≤ q * X) (hdiv : ¬ q ∣ l ∨ l = 0)
    (hrho : 4 * (X : ℝ) ≤ rho)
    (hM : ∀ z : ℂ, ‖z‖ = rho → ‖f m0 z‖ ≤ M)
    (he : ∀ (m : ℕ → ℕ) (r : ℕ),
      ∑ r ∈ 𝒠 (n - 1 + 1), m r ≤ ∑ r ∈ 𝒠 (n - 1 + 1), m0 r + Y →
      1 ≤ r → r ≤ X → ‖f m (r : ℂ)‖ ≤ eps) :
    ‖f m0 ((l : ℂ) / (q : ℂ))‖ ≤ 2 * M * (4 * (X : ℝ) / rho) ^ (X * (Y + 1)) +
      eps * 2 * (q : ℝ) * (X : ℝ) * (2 * (q : ℝ)) ^ Y * 𝒝 N *
        ((X : ℝ) * 16 ^ X) ^ (Y + 1) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  refine integer_nodes_interpolation_bound (f m0) N X Y q X ((l : ℂ) / (q : ℂ)) rho M eps
    (hf m0) hX le_rfl hq ?_ ?_ hrho hM ?_
  · rw [norm_div, 𝒣, 𝒣, div_le_iff₀ hq0]
    exact_mod_cast (by rw [mul_comm]; exact hl : l ≤ X * q)
  · intro r hr1 _
    have hne : l ≠ q * r := by
      rintro rfl
      rcases hdiv with h | h
      · exact h (dvd_mul_right _ _)
      · rcases Nat.mul_eq_zero.1 h with h | h <;> omega
    have e : (l : ℂ) / (q : ℂ) - (r : ℂ) =
        ((((l : ℝ) - ((q * r : ℕ) : ℝ)) / (q : ℝ) : ℝ) : ℂ) := by
      push_cast
      field_simp
    rw [e, 𝓇, 𝓎, abs_div, abs_of_pos hq0, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (extrap_real_abs_sub_num_ge_1 l (q * r) hne) hq0.le
  · intro r j hr1 hr2 hj
    exact derivative_family_bound_coeff f c c0 n (∑ r ∈ 𝒠 (n - 1 + 1), m0 r + Y) N
      eps (r : ℂ) hn hf hD hN (fun m hm => he m r hm hr1 hr2) j m0 (by omega)

-- HOL Light: Baker/extrap.ml, RATIONAL_EXTRAPOLATION.
theorem rational_extrapolation (f : (ℕ → ℕ) → ℂ → ℂ) (n X Y k l : ℕ) (rho M eps : ℝ)
    (hn : 1 ≤ n) (hf : ∀ m, Differentiable ℂ (f m))
    (hD : ∀ m, deriv (f m) = fun z =>
      ∑ i ∈ 𝒠 (n - 1 + 1), f (fun r => if r = i then m r + 1 else m r) z)
    (hX : 1 ≤ X) (hk : 1 ≤ k) (hl : l ≤ k * X) (hdiv : ¬ k ∣ l ∨ l = 0)
    (hrho : 4 * (X : ℝ) ≤ rho)
    (hM : ∀ z : ℂ, ‖z‖ = rho → ‖f (fun _ => 0) z‖ ≤ M)
    (he : ∀ (m : ℕ → ℕ) (r : ℕ), ∑ r ∈ 𝒠 (n - 1 + 1), m r ≤ Y → 1 ≤ r → r ≤ X →
      ‖f m (r : ℂ)‖ ≤ eps) :
    ‖f (fun _ => 0) ((l : ℂ) / (k : ℂ))‖ ≤ 2 * M * (4 * (X : ℝ) / rho) ^ (X * (Y + 1)) +
      eps * 2 * (k : ℝ) * (X : ℝ) * (2 * (k : ℝ)) ^ Y * 𝒝 n *
        ((X : ℝ) * 16 ^ X) ^ (Y + 1) := by
  have hnn : n - 1 + 1 = n := 𝓀 hn
  have h0 : ∑ r ∈ 𝒠 (n - 1 + 1), (fun _ : ℕ => (0 : ℕ)) r = 0 := 𝔩
  refine rational_extrapolation_coeff_gen f (fun _ _ => 1) (fun _ => 0) n X Y (fun _ => 0) k l
    rho M eps n hn hf (fun m => ?_) (fun m _ => ?_) hX hk hl hdiv hrho hM
    (fun m r hm hr1 hr2 => he m r (by rw [h0, zero_add] at hm; exact hm) hr1 hr2)
  · rw [hD m]
    funext z
    simp
  · simp [hnn]

-- HOL Light: Baker/extrap.ml, RATIONAL_EXTRAPOLATION_ALL.
theorem rational_extrapolation_all (f : (ℕ → ℕ) → ℂ → ℂ) (n X Y k l : ℕ) (rho M eps : ℝ)
    (hn : 1 ≤ n) (hf : ∀ m, Differentiable ℂ (f m))
    (hD : ∀ m, deriv (f m) = fun z =>
      ∑ i ∈ 𝒠 (n - 1 + 1), f (fun r => if r = i then m r + 1 else m r) z)
    (hX : 1 ≤ X) (hk : 1 ≤ k) (hl : l ≤ k * X)
    (hrho : 4 * (X : ℝ) ≤ rho)
    (hM : ∀ z : ℂ, ‖z‖ = rho → ‖f (fun _ => 0) z‖ ≤ M)
    (he : ∀ (m : ℕ → ℕ) (r : ℕ), ∑ r ∈ 𝒠 (n - 1 + 1), m r ≤ Y → 1 ≤ r → r ≤ X →
      ‖f m (r : ℂ)‖ ≤ eps) :
    ‖f (fun _ => 0) ((l : ℂ) / (k : ℂ))‖ ≤ 2 * M * (4 * (X : ℝ) / rho) ^ (X * (Y + 1)) +
      eps * 2 * (k : ℝ) * (X : ℝ) * (2 * (k : ℝ)) ^ Y * 𝒝 n *
        ((X : ℝ) * 16 ^ X) ^ (Y + 1) := by
  by_cases hdiv : ¬ k ∣ l ∨ l = 0
  · exact rational_extrapolation f n X Y k l rho M eps hn hf hD hX hk hl hdiv hrho hM he
  rw [not_or, not_not] at hdiv
  obtain ⟨⟨x, rfl⟩, hl0⟩ := hdiv
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hx1 : 1 ≤ x := 𝔀.2 fun h => hl0 (by rw [h, mul_zero])
  have hxX : x ≤ X := Nat.le_of_mul_le_mul_left hl (by omega)
  have hrho0 : 0 ≤ rho := by linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans
    (hM (rho : ℂ) (by rw [𝓇, 𝓎, abs_of_nonneg hrho0]))
  have h0 : ∑ r ∈ 𝒠 (n - 1 + 1), (fun _ : ℕ => (0 : ℕ)) r ≤ Y := by
    rw [𝔩]
    exact 𝓌 _
  have hnode : ‖f (fun _ => 0) (((k * x : ℕ) : ℂ) / (k : ℂ))‖ ≤ eps := by
    rw [𝓾, mul_div_cancel_left₀ _ hkc]
    exact he (fun _ => 0) x h0 hx1 hxX
  have heps : 0 ≤ eps := (norm_nonneg _).trans hnode
  have hfac : (1 : ℝ) ≤ 2 * (k : ℝ) * (X : ℝ) * (2 * (k : ℝ)) ^ Y * 𝒝 n *
      ((X : ℝ) * 16 ^ X) ^ (Y + 1) := by
    have h16 : (1 : ℝ) ≤ 16 ^ X := one_le_pow₀ (by norm_num)
    refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) hk1) hX1) (one_le_pow₀ (by linarith)))
      (𝔕 (𝒡 n)))
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hX1 h16))
  have hfirst : 0 ≤ 2 * M * (4 * (X : ℝ) / rho) ^ (X * (Y + 1)) := by positivity
  calc ‖f (fun _ => 0) (((k * x : ℕ) : ℂ) / (k : ℂ))‖ ≤ eps := hnode
    _ ≤ eps * (2 * (k : ℝ) * (X : ℝ) * (2 * (k : ℝ)) ^ Y * 𝒝 n *
        ((X : ℝ) * 16 ^ X) ^ (Y + 1)) := le_mul_of_one_le_right heps hfac
    _ ≤ 2 * M * (4 * (X : ℝ) / rho) ^ (X * (Y + 1)) +
        eps * 2 * (k : ℝ) * (X : ℝ) * (2 * (k : ℝ)) ^ Y * 𝒝 n *
          ((X : ℝ) * 16 ^ X) ^ (Y + 1) := by
        have e : eps * 2 * (k : ℝ) * (X : ℝ) * (2 * (k : ℝ)) ^ Y * 𝒝 n *
            ((X : ℝ) * 16 ^ X) ^ (Y + 1) =
          eps * (2 * (k : ℝ) * (X : ℝ) * (2 * (k : ℝ)) ^ Y * 𝒝 n *
            ((X : ℝ) * 16 ^ X) ^ (Y + 1)) := by ring
        rw [e]
        linarith

end RiemannMasullo.Baker

end

-- ExpPoly
section

/-! # Uniqueness of exponential polynomials; polynomials of distinct degrees

Ported from HOL Light, Baker/expoly.ml (jrh13/hol-light, commit 1a0c0e6), together with the generic
lemmas `COMPLEX_POLYFUN_SHIFT` and `COMPLEX_POLYFUN_TRUNCATE` of Baker/lemmas.ml.

If `∑ i, P i l * w i ^ l = 0` for all `l < ∑ i, (deg (P i) + 1)`, with pairwise distinct nonzero
nodes `w i`, then all `P i` vanish (this replaces the determinant Lemma 3 of Baker, *Transcendental
Number Theory*, Ch. 3). Also the shift `x ↦ x + 1` of polynomials and the linear independence of
polynomials of pairwise distinct exact degrees (which replaces Baker's Lemma 2). -/

namespace RiemannMasullo.Baker

open Finset Polynomial

-- HOL Light: Baker/lemmas.ml, COMPLEX_POLYFUN_TRUNCATE.
theorem complex_polyfun_truncate (M n : ℕ) (c : ℕ → ℂ) (x : ℂ) (hnM : n ≤ M) :
    ∑ t ∈ 𝒠 (M + 1), (if t ≤ n then c t else 0) * x ^ t =
      ∑ t ∈ 𝒠 (n + 1), c t * x ^ t := by
  have hsub : 𝒠 (n + 1) ⊆ 𝒠 (M + 1) :=
    𝖑.2 (by omega)
  rw [← 𝖃 hsub]
  · refine 𝒢 rfl fun t ht => ?_
    rw [if_pos (by simpa [𝓉] using ht)]
  · intro t _ ht
    rw [if_neg (by simpa [𝓉] using ht), zero_mul]

/-- The polynomial with coefficients `c 0, …, c d`. -/
private noncomputable def expolyPoly (d : ℕ) (c : ℕ → ℂ) : ℂ[X] :=
  ∑ t ∈ 𝒠 (d + 1), C (c t) * X ^ t

private theorem expoly_eval (d : ℕ) (c : ℕ → ℂ) (x : ℂ) :
    (expolyPoly d c).eval x = ∑ t ∈ 𝒠 (d + 1), c t * x ^ t := by
  simp [expolyPoly, eval_finsetSum]

private theorem expoly_coeff (d : ℕ) (c : ℕ → ℂ) (t : ℕ) :
    (expolyPoly d c).coeff t = if t ≤ d then c t else 0 := by
  simp [expolyPoly, coeff_C_mul, coeff_X_pow]

/-- Polynomial form of the core statement, by induction on the total number `N` of coefficients
via the difference operator `u l ↦ u (l + 1) - w a * u l`. -/
private theorem expoly_core {A : Type*} [DecidableEq A] :
    ∀ (N : ℕ) (s : Finset A) (w : A → ℂ) (e : A → ℕ) (P : A → ℂ[X]),
      ∑ i ∈ s, e i = N → (∀ i ∈ s, w i ≠ 0) → (∀ i ∈ s, ∀ j ∈ s, w i = w j → i = j) →
      (∀ i ∈ s, (P i).degree < (e i : WithBot ℕ)) →
      (∀ l : ℕ, l < N → ∑ i ∈ s, (P i).eval (l : ℂ) * w i ^ l = 0) → ∀ i ∈ s, P i = 0 := by
  intro N
  induction N with
  | zero =>
    intro s w e P hsum _ _ hdeg _ i hi
    have h0 : e i = 0 := (𝖎.1 hsum) i hi
    have := hdeg i hi
    rw [h0] at this
    exact degree_eq_bot.1 (Nat.WithBot.lt_zero_iff.1 this)
  | succ N ih =>
    intro s w e P hsum hw0 hinj hdeg hvan
    obtain ⟨a, ha, hea⟩ : ∃ a ∈ s, e a ≠ 0 := by
      by_contra hcon
      push Not at hcon
      rw [𝔵 hcon] at hsum
      omega
    have hcomp : ∀ Q : ℂ[X], Q ≠ 0 → (Q.comp (X + C 1)).degree = Q.degree ∧
        (Q.comp (X + C 1)).leadingCoeff = Q.leadingCoeff := by
      intro Q hQ
      have hlc : (Q.comp (X + C 1)).leadingCoeff = Q.leadingCoeff := by
        rw [leadingCoeff_comp (by rw [natDegree_X_add_C]; exact one_ne_zero),
          leadingCoeff_X_add_C, one_pow, mul_one]
      have hne : Q.comp (X + C 1) ≠ 0 := by
        rw [← leadingCoeff_ne_zero, hlc]
        exact leadingCoeff_ne_zero.2 hQ
      refine ⟨?_, hlc⟩
      rw [degree_eq_natDegree hne, degree_eq_natDegree hQ, natDegree_comp, natDegree_X_add_C,
        mul_one]
    have hcomple : ∀ Q : ℂ[X], (Q.comp (X + C 1)).degree ≤ Q.degree := by
      intro Q
      by_cases hQ : Q = 0
      · simp [hQ]
      · exact (hcomp Q hQ).1.le
    have hCmul : ∀ (z : ℂ) (Q : ℂ[X]), (C z * Q).degree ≤ Q.degree := by
      intro z Q
      by_cases hz : z = 0
      · simp [hz]
      · exact (degree_C_mul hz).le
    set P' : A → ℂ[X] := fun i => C (w i) * (P i).comp (X + C 1) - C (w a) * P i with hP'
    have hres := ih s w (𝕵 e a (e a - 1)) P' ?_ hw0 hinj ?_ ?_
    · -- all the differenced parts vanish
      have hne : ∀ i ∈ s, i ≠ a → P i = 0 := by
        intro i hi hia
        by_contra hPi
        have h1 : C (w i) * (P i).comp (X + C 1) = C (w a) * P i := sub_eq_zero.1 (hres i hi)
        have h2 := congrArg leadingCoeff h1
        rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_C,
          (hcomp _ hPi).2] at h2
        exact hia (hinj i hi a ha (mul_right_cancel₀ (leadingCoeff_ne_zero.2 hPi) h2))
      have hstep : ∀ x : ℂ, (P a).eval (x + 1) = (P a).eval x := by
        intro x
        have h1 := congrArg (eval x) (hres a ha)
        simp only [hP', eval_sub, eval_mul, eval_C, eval_comp, eval_add, eval_X, eval_zero] at h1
        have h2 : w a * ((P a).eval (x + 1) - (P a).eval x) = 0 := by linear_combination h1
        exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (hw0 a ha))
      have h0 : (P a).eval 0 = 0 := by
        have h1 := hvan 0 (𝕟 N)
        rw [𝓭 a (fun i hi hia => by simp [hne i hi hia])
          (fun h => absurd ha h)] at h1
        simpa using h1
      have hnat : ∀ n : ℕ, (P a).eval (n : ℂ) = 0 := by
        intro n
        induction n with
        | zero => simpa using h0
        | succ n ihn => rw [𝕜, hstep, ihn]
      have hPa : P a = 0 := by
        apply eq_of_infinite_eval_eq
        refine (Set.infinite_range_of_injective (𝓗 (R := ℂ))).mono ?_
        rintro _ ⟨n, rfl⟩
        simp [hnat n]
      intro i hi
      by_cases hia : i = a
      · rw [hia, hPa]
      · exact hne i hi hia
    · rw [𝖂 ha, 𝖐]
      have := 𝔫 s e ha
      omega
    · intro i hi
      by_cases hia : i = a
      · subst hia
        rw [𝕳]
        have hrw : P' i = C (w i) * ((P i).comp (X + C 1) - P i) := by simp [hP', mul_sub]
        by_cases hPi : P i = 0
        · rw [hrw, hPi]
          simp
        · have hlt : ((P i).comp (X + C 1) - P i).degree < (P i).degree :=
            degree_sub_lt_right (hcomp _ hPi).1 hPi (hcomp _ hPi).2
          have hnat : (P i).natDegree < e i :=
            (natDegree_lt_iff_degree_lt hPi).2 (hdeg i hi)
          calc (P' i).degree ≤ ((P i).comp (X + C 1) - P i).degree := by
                rw [hrw]; exact hCmul _ _
            _ < (P i).degree := hlt
            _ ≤ ((P i).natDegree : WithBot ℕ) := degree_le_natDegree
            _ ≤ ((e i - 1 : ℕ) : WithBot ℕ) := by exact_mod_cast Nat.le_sub_one_of_lt hnat
      · rw [𝕴 hia]
        refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
        · exact lt_of_le_of_lt ((hCmul _ _).trans (hcomple _)) (hdeg i hi)
        · exact lt_of_le_of_lt (hCmul _ _) (hdeg i hi)
    · intro l hl
      have h1 := hvan (l + 1) (by omega)
      have h2 := hvan l (by omega)
      have : ∑ i ∈ s, (P' i).eval (l : ℂ) * w i ^ l =
          ∑ i ∈ s, (P i).eval ((l + 1 : ℕ) : ℂ) * w i ^ (l + 1) -
            w a * ∑ i ∈ s, (P i).eval (l : ℂ) * w i ^ l := by
        rw [𝒨, ← 𝓡]
        refine 𝒢 rfl fun i _ => ?_
        simp only [hP', eval_sub, eval_mul, eval_C, eval_comp, eval_add, eval_X, 𝕜]
        ring
      rw [this, h1, h2]
      ring

-- HOL Light: Baker/expoly.ml, EXPOLY_UNIQUENESS.
theorem expoly_uniqueness {A : Type*} (s : Finset A) (w : A → ℂ) (e : A → ℕ) (c : A → ℕ → ℂ)
    (hw0 : ∀ i ∈ s, w i ≠ 0) (hinj : ∀ i ∈ s, ∀ j ∈ s, w i = w j → i = j)
    (hvan : ∀ l : ℕ, l < ∑ i ∈ s, (e i + 1) →
      ∑ i ∈ s, (∑ t ∈ 𝒠 (e i + 1), c i t * (l : ℂ) ^ t) * w i ^ l = 0) :
    ∀ i ∈ s, ∀ t, t ≤ e i → c i t = 0 := by
  classical
  have hres := expoly_core (∑ i ∈ s, (e i + 1)) s w (fun i => e i + 1)
    (fun i => expolyPoly (e i) (c i)) rfl hw0 hinj ?_ ?_
  · intro i hi t ht
    have := congrArg (fun Q : ℂ[X] => Q.coeff t) (hres i hi)
    simpa [expoly_coeff, ht] using this
  · intro i _
    rw [degree_lt_iff_coeff_zero]
    intro m hm
    rw [expoly_coeff, if_neg (by omega)]
  · intro l hl
    simpa only [expoly_eval] using hvan l hl

-- HOL Light: Baker/expoly.ml, EXPOLY_UNIQUENESS_POLYFUN.
theorem expoly_uniqueness_polyfun {A : Type*} (s : Finset A) (w : A → ℂ) (e : A → ℕ)
    (P : A → ℂ → ℂ)
    (hw0 : ∀ i ∈ s, w i ≠ 0) (hinj : ∀ i ∈ s, ∀ j ∈ s, w i = w j → i = j)
    (hP : ∀ i ∈ s, ∃ c : ℕ → ℂ, ∀ x, P i x = ∑ t ∈ 𝒠 (e i + 1), c t * x ^ t)
    (hvan : ∀ l : ℕ, l < ∑ i ∈ s, (e i + 1) → ∑ i ∈ s, P i (l : ℂ) * w i ^ l = 0) :
    ∀ i ∈ s, ∀ x, P i x = 0 := by
  classical
  choose! c hc using hP
  have hres := expoly_uniqueness s w e c hw0 hinj (fun l hl => by
    rw [← hvan l hl]
    exact 𝒢 rfl fun i hi => by rw [hc i hi])
  intro i hi x
  rw [hc i hi]
  exact 𝔵 fun t ht => by
    rw [hres i hi t (by simpa [𝓉] using ht), zero_mul]

-- HOL Light: Baker/expoly.ml, COMPLEX_POLYFUN_DISTINCT_DEGREES.
theorem complex_polyfun_distinct_degrees {A : Type*} (s : Finset A) (p : A → ℕ → ℂ)
    (deg : A → ℕ) (N : ℕ) (a : A → ℂ)
    (hp : ∀ i ∈ s, deg i ≤ N ∧ p i (deg i) ≠ 0 ∧ ∀ k, deg i < k → p i k = 0)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, deg i = deg j → i = j)
    (hsum : ∀ x : ℂ, ∑ i ∈ s, a i * ∑ k ∈ 𝒠 (N + 1), p i k * x ^ k = 0) :
    ∀ i ∈ s, a i = 0 := by
  classical
  have hcoef : ∀ k, k ≤ N → ∑ i ∈ s, a i * p i k = 0 := by
    intro k hk
    have hpoly : expolyPoly N (fun k => ∑ i ∈ s, a i * p i k) = 0 := by
      apply Polynomial.funext
      intro x
      rw [expoly_eval, eval_zero, ← hsum x]
      simp only [𝒨, 𝓅]
      rw [𝓻]
      exact 𝒢 rfl fun i _ => 𝒢 rfl fun t _ => by ring
    have := congrArg (fun Q : ℂ[X] => Q.coeff k) hpoly
    simpa [expoly_coeff, hk] using this
  by_contra hcon
  push Not at hcon
  obtain ⟨i0, hi0, hai0⟩ := hcon
  obtain ⟨i, hi, hmax⟩ := ą (s.filter fun i => a i ≠ 0) deg
    ⟨i0, 𝒶.2 ⟨hi0, hai0⟩⟩
  obtain ⟨his, hai⟩ := 𝒶.1 hi
  have h1 := hcoef (deg i) (hp i his).1
  rw [𝓭 i ?_ (fun h => absurd his h)] at h1
  · exact (mul_ne_zero hai (hp i his).2.1) h1
  · intro j hj hji
    by_cases haj : a j = 0
    · rw [haj, zero_mul]
    · have hle := hmax j (𝒶.2 ⟨hj, haj⟩)
      have hlt : deg j < deg i :=
        lt_of_le_of_ne hle fun h => hji (hinj j hj i his h)
      rw [(hp j hj).2.2 _ hlt, mul_zero]

-- HOL Light: Baker/expoly.ml, COMPLEX_POLYFUN_DISTINCT_DEGREES_FUN.
theorem complex_polyfun_distinct_degrees_fun {A : Type*} (s : Finset A) (P : A → ℂ → ℂ)
    (deg : A → ℕ) (a : A → ℂ)
    (hP : ∀ i ∈ s, ∃ c : ℕ → ℂ, c (deg i) ≠ 0 ∧
      ∀ x, P i x = ∑ k ∈ 𝒠 (deg i + 1), c k * x ^ k)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, deg i = deg j → i = j)
    (hsum : ∀ x : ℂ, ∑ i ∈ s, a i * P i x = 0) :
    ∀ i ∈ s, a i = 0 := by
  classical
  choose! c hc0 hc using hP
  have hle : ∀ i ∈ s, deg i ≤ ∑ j ∈ s, deg j := fun i hi => 𝓮 (f := deg) (fun _ _ => 𝓌 _) hi
  refine complex_polyfun_distinct_degrees s (fun i k => if k ≤ deg i then c i k else 0) deg
    (∑ j ∈ s, deg j) a (fun i hi => ⟨hle i hi, ?_, ?_⟩) hinj ?_
  · simpa using hc0 i hi
  · intro k hk
    rw [if_neg (by omega)]
  · intro x
    refine Eq.trans ?_ (hsum x)
    refine 𝒢 rfl fun i hi => ?_
    rw [complex_polyfun_truncate _ _ _ _ (hle i hi), hc i hi]

end RiemannMasullo.Baker

end

-- Sec4
section

/-! # The final step of Baker, Ch. 3, sec. 4: an integer relation

Ported from HOL Light, Baker/sec4.ml (jrh13/hol-light, commit 1a0c0e6).

If the auxiliary exponential polynomial
`∑_(a,b,mu) p(a,b,mu) B_{a,b}(l/k) exp(l (∑_r mu_r lg_r) / k)` (`B_{a,b} = feldmanBasis h a b`,
`a < h`, `b ≤ L`, `0 ≤ mu_r ≤ L`) vanishes at `l = 0, …, h (L+2) (L+1)^n - 1` and `p` is not
identically zero, then two distinct nodes `exp((∑_r mu_r lg_r) / k)` coincide, and if moreover
`L (|lg_1| + ⋯ + |lg_n|) < 2 π k` there are integers `b_r`, `|b_r| ≤ L`, not all zero, with
`b_1 lg_1 + ⋯ + b_n lg_n = 0` (Baker, *Transcendental Number Theory*, Ch. 3, sec. 4).

Products and quotients are bracketed as HOL Light parses them. -/

namespace RiemannMasullo.Baker

-- HOL Light: Baker/sec4.ml, COMPLEX_POLYFUN_VSUM.
theorem complex_polyfun_vsum {A : Type*} (s : Finset A) (f : A → ℂ → ℂ) (d : ℕ)
    (hf : ∀ i ∈ s, ∃ c : ℕ → ℂ, ∀ z, f i z = ∑ t ∈ 𝒠 (d + 1), c t * z ^ t) :
    ∃ c : ℕ → ℂ, ∀ z, ∑ i ∈ s, f i z = ∑ t ∈ 𝒠 (d + 1), c t * z ^ t := by
  choose! c hc using hf
  refine ⟨fun t => ∑ i ∈ s, c i t, fun z => ?_⟩
  rw [𝒢 rfl fun i hi => hc i hi z, 𝓻]
  exact 𝒢 rfl fun t _ => (𝓅 _ _ _).symm

-- HOL Light: Baker/sec4.ml, COMPLEX_POLYFUN_SCALE_ARG.
theorem complex_polyfun_scale_arg (f : ℂ → ℂ) (e : ℕ → ℂ) (d D : ℕ) (u w : ℂ) (hdD : d ≤ D)
    (hf : ∀ z, f z = ∑ i ∈ 𝒠 (d + 1), e i * z ^ i) :
    ∃ c : ℕ → ℂ, ∀ x, u * f (x / w) = ∑ t ∈ 𝒠 (D + 1), c t * x ^ t := by
  refine ⟨fun t => if t ≤ d then u * (e t / w ^ t) else 0, fun x => ?_⟩
  rw [complex_polyfun_truncate D d (fun t => u * (e t / w ^ t)) x hdD, hf, 𝒨]
  refine 𝒢 rfl fun t _ => ?_
  rw [div_pow]
  ring

-- HOL Light: Baker/sec4.ml, FELDMAN_BASIS_DEGREE_INJ.
theorem feldman_basis_degree_inj (h a b a' b' : ℕ) (ha : a < h) (ha' : a' < h)
    (heq : a + h * (b + 1) = a' + h * (b' + 1)) : a = a' ∧ b = b' := by
  have h1 : (a + h * (b + 1)) % h = a := by
    rw [𝔢, 𝕏 ha]
  have h2 : (a' + h * (b' + 1)) % h = a' := by
    rw [𝔢, 𝕏 ha']
  have haa : a = a' := by rw [← h1, ← h2, heq]
  subst haa
  have hpos : 0 < h := by omega
  have := Nat.eq_of_mul_eq_mul_left hpos (Nat.add_left_cancel heq)
  exact ⟨rfl, by omega⟩

-- HOL Light: Baker/sec4.ml, FELDMAN_BASIS_DEGREE_BOUND.
theorem feldman_basis_degree_bound (h L a b : ℕ) (ha : a < h) (hb : b ≤ L) :
    a + h * (b + 1) ≤ h * (L + 2) - 1 := by
  have h1 : h * (b + 1) ≤ h * (L + 1) := 𝒦 h (by omega)
  have h2 : h * (L + 2) = h * (L + 1) + h := by ring
  omega

-- HOL Light: Baker/sec4.ml, BAKER_NODES_COINCIDE.
theorem baker_nodes_coincide (n h L k : ℕ) (p : ℕ × ℕ × (ℕ → ℕ) → ℤ) (lg : ℕ → ℂ)
    (_hn : 1 ≤ n) (hh : 1 ≤ h) (hk : 1 ≤ k)
    (hp : ¬ ∀ x ∈ bakerIndex h L n, p x = 0)
    (hvan : ∀ l : ℕ, l < h * (L + 2) * (L + 1) ^ n →
      ∑ x ∈ bakerIndex h L n,
        (p x : ℂ) * (feldmanBasis h x.1 x.2.1 ((l : ℂ) / (k : ℂ)) * 𝒥 ((l : ℂ) * ((∑ r ∈ 𝒜 1 n, (x.2.2 r : ℂ) * lg r) / (k : ℂ)))) = 0) :
    ∃ mu mu' : ℕ → ℕ,
      mu ∈ cartesianProduct (𝒜 1 n) (fun _ => 𝒠 (L + 1)) ∧
      mu' ∈ cartesianProduct (𝒜 1 n) (fun _ => 𝒠 (L + 1)) ∧
      mu ≠ mu' ∧
      𝒥 ((∑ r ∈ 𝒜 1 n, (mu r : ℂ) * lg r) / (k : ℂ)) = 𝒥 ((∑ r ∈ 𝒜 1 n, (mu' r : ℂ) * lg r) / (k : ℂ)) := by
  classical
  by_contra hno
  apply hp
  set T : Finset (ℕ → ℕ) := cartesianProduct (𝒜 1 n) (fun _ => 𝒠 (L + 1))
    with hT
  have hk0 : (k : ℂ) ≠ 0 := 𝒭.2 (by omega)
  have hmemT : ∀ x ∈ bakerIndex h L n, x.2.2 ∈ T := by
    intro x hx
    simp only [bakerIndex, 𝓄] at hx
    exact hx.2.2
  have hmem : ∀ x ∈ bakerIndex h L n, x.1 < h ∧ x.2.1 ≤ L := by
    intro x hx
    simp only [bakerIndex, 𝓄, 𝒱] at hx
    exact ⟨hx.1, by omega⟩
  have hzero : ∀ mu ∈ T, ∀ x : ℂ,
      ∑ y ∈ (bakerIndex h L n).filter (fun y => y.2.2 = mu),
        (p y : ℂ) * feldmanBasis h y.1 y.2.1 (x / (k : ℂ)) = 0 := by
    refine expoly_uniqueness_polyfun T
      (fun mu => 𝒥 ((∑ r ∈ 𝒜 1 n, (mu r : ℂ) * lg r) / (k : ℂ)))
      (fun _ => h * (L + 2) - 1)
      (fun mu x => ∑ y ∈ (bakerIndex h L n).filter (fun y => y.2.2 = mu),
        (p y : ℂ) * feldmanBasis h y.1 y.2.1 (x / (k : ℂ)))
      (fun _ _ => 𝕺 _) ?_ ?_ ?_
    · intro i hi j hj hij
      by_contra hne
      exact hno ⟨i, j, hi, hj, hne, hij⟩
    · intro mu _
      refine complex_polyfun_vsum _ _ _ fun y hy => ?_
      have hy' := hmem y (𝒶.1 hy).1
      obtain ⟨e, -, he⟩ := feldman_basis_polyfun h y.1 y.2.1
      exact complex_polyfun_scale_arg _ e _ _ _ _
        (feldman_basis_degree_bound h L y.1 y.2.1 hy'.1 hy'.2) he
    · intro l hl
      have hcard : ∑ _i ∈ T, (h * (L + 2) - 1 + 1) = h * (L + 2) * (L + 1) ^ n := by
        have hpos : 1 ≤ h * (L + 2) := 𝓍 (by omega) (by omega)
        rw [𝓪, hT, card_cartesian_product, 𝓈, ď, 𝓋, 𝒴, 𝓀 hpos, smul_eq_mul, mul_comm]
      rw [hcard] at hl
      rw [← hvan l hl, ← 𝖌 hmemT]
      refine 𝒢 rfl fun mu _ => ?_
      rw [𝓅]
      refine 𝒢 rfl fun y hy => ?_
      rw [(𝒶.1 hy).2, ← 𝓲, mul_assoc]
  intro x hx
  have hx' := hmem x hx
  have key := complex_polyfun_distinct_degrees_fun
    ((bakerIndex h L n).filter (fun y => y.2.2 = x.2.2))
    (fun y z => feldmanBasis h y.1 y.2.1 z) (fun y => y.1 + h * (y.2.1 + 1))
    (fun y => (p y : ℂ)) (fun y _ => feldman_basis_polyfun h y.1 y.2.1) ?_ ?_ x
    (𝒶.2 ⟨hx, rfl⟩)
  · exact_mod_cast key
  · intro i hi j hj hij
    rw [𝒶] at hi hj
    obtain ⟨h1, h2⟩ := feldman_basis_degree_inj h i.1 i.2.1 j.1 j.2.1 (hmem i hi.1).1
      (hmem j hj.1).1 hij
    exact Prod.ext h1 (Prod.ext h2 (hi.2.trans hj.2.symm))
  · intro z
    have := hzero x.2.2 (hmemT x hx) ((k : ℂ) * z)
    rwa [mul_div_cancel_left₀ z hk0] at this

private theorem sec4_vsum_num_comb_sub_norm_le (n L : ℕ) (mu mu' : ℕ → ℕ) (lg : ℕ → ℂ)
    (hmu : ∀ r ∈ 𝒜 1 n, mu r ≤ L ∧ mu' r ≤ L) :
    ‖∑ r ∈ 𝒜 1 n, (mu r : ℂ) * lg r - ∑ r ∈ 𝒜 1 n, (mu' r : ℂ) * lg r‖ ≤
      (L : ℝ) * ∑ r ∈ 𝒜 1 n, ‖lg r‖ := by
  rw [← 𝓡, 𝒨]
  refine norm_sum_le_of_le _ fun r hr => ?_
  rw [← sub_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h1 : ((mu r : ℂ) - (mu' r : ℂ)) = (((mu r : ℝ) - (mu' r : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [h1, 𝓇, 𝓎, abs_le]
  have h2 : (mu r : ℝ) ≤ L := by exact_mod_cast (hmu r hr).1
  have h3 : (mu' r : ℝ) ≤ L := by exact_mod_cast (hmu r hr).2
  have h4 : (0 : ℝ) ≤ mu r := 𝒡 _
  have h5 : (0 : ℝ) ≤ mu' r := 𝒡 _
  constructor <;> linarith

-- HOL Light: Baker/sec4.ml, BAKER_INTEGER_RELATION.
theorem baker_integer_relation (n h L k : ℕ) (p : ℕ × ℕ × (ℕ → ℕ) → ℤ) (lg : ℕ → ℂ)
    (hn : 1 ≤ n) (hh : 1 ≤ h) (hk : 1 ≤ k)
    (hp : ¬ ∀ x ∈ bakerIndex h L n, p x = 0)
    (hvan : ∀ l : ℕ, l < h * (L + 2) * (L + 1) ^ n →
      ∑ x ∈ bakerIndex h L n,
        (p x : ℂ) * (feldmanBasis h x.1 x.2.1 ((l : ℂ) / (k : ℂ)) * 𝒥 ((l : ℂ) * ((∑ r ∈ 𝒜 1 n, (x.2.2 r : ℂ) * lg r) / (k : ℂ)))) = 0)
    (hL : (L : ℝ) * ∑ r ∈ 𝒜 1 n, ‖lg r‖ < 2 * Real.pi * (k : ℝ)) :
    ∃ b : ℕ → ℤ,
      (∀ r ∈ 𝒜 1 n, |(b r : ℝ)| ≤ (L : ℝ)) ∧
      (¬ ∀ r ∈ 𝒜 1 n, (b r : ℝ) = 0) ∧
      ∑ r ∈ 𝒜 1 n, (b r : ℂ) * lg r = 0 := by
  obtain ⟨mu, mu', hmu, hmu', hne, hexp⟩ := baker_nodes_coincide n h L k p lg hn hh hk hp hvan
  rw [mem_cartesianProduct] at hmu hmu'
  have hle : ∀ r ∈ 𝒜 1 n, mu r ≤ L ∧ mu' r ≤ L := fun r hr =>
    ⟨𝓉.1 (𝒱.1 (hmu.1 r hr)),
      𝓉.1 (𝒱.1 (hmu'.1 r hr))⟩
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hk0 : (k : ℂ) ≠ 0 := 𝒭.2 (by omega)
  obtain ⟨j, hj⟩ := 𝕻.1 hexp
  have hdiff : ∑ r ∈ 𝒜 1 n, (mu r : ℂ) * lg r - ∑ r ∈ 𝒜 1 n, (mu' r : ℂ) * lg r =
      (k : ℂ) * ((j : ℂ) * (2 * (Real.pi : ℂ) * 𝓧)) := by
    field_simp at hj
    linear_combination hj
  have hnorm := sec4_vsum_num_comb_sub_norm_le n L mu mu' lg hle
  rw [hdiff] at hnorm
  have hjnorm : ‖(k : ℂ) * ((j : ℂ) * (2 * (Real.pi : ℂ) * 𝓧))‖ =
      (k : ℝ) * (|(j : ℝ)| * (2 * Real.pi)) := by
    simp [abs_of_pos 𝕝]
  rw [hjnorm] at hnorm
  have hj0 : j = 0 := by
    by_contra hj0
    have h1 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast 𝓛 hj0
    have h2 : (k : ℝ) * (1 * (2 * Real.pi)) ≤ (k : ℝ) * (|(j : ℝ)| * (2 * Real.pi)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h1 (by positivity)) hkpos.le
    linarith
  rw [hj0] at hdiff
  refine ⟨fun r => (mu r : ℤ) - (mu' r : ℤ), fun r hr => ?_, fun hall => hne ?_, ?_⟩
  · have h2 : (mu r : ℝ) ≤ L := by exact_mod_cast (hle r hr).1
    have h3 : (mu' r : ℝ) ≤ L := by exact_mod_cast (hle r hr).2
    have h4 : (0 : ℝ) ≤ mu r := 𝒡 _
    have h5 : (0 : ℝ) ≤ mu' r := 𝒡 _
    push_cast
    rw [abs_le]
    constructor <;> linarith
  · funext r
    by_cases hr : r ∈ 𝒜 1 n
    · have := hall r hr
      push_cast at this
      exact_mod_cast sub_eq_zero.1 this
    · rw [hmu.2 r hr, hmu'.2 r hr]
  · have : ∀ r ∈ 𝒜 1 n, (((mu r : ℤ) - (mu' r : ℤ) : ℤ) : ℂ) * lg r =
        (mu r : ℂ) * lg r - (mu' r : ℂ) * lg r := fun r _ => by push_cast; ring
    rw [𝒢 rfl this, 𝓡, hdiff]
    simp

end RiemannMasullo.Baker

end

-- ParametricCore
section

/-! # The parametric core of the Baker method

Ported from HOL Light, Baker/parametric_core.ml (jrh13/hol-light, commit 1a0c0e6): Lemmas 4–7
and section 4 of Baker, *Transcendental Number Theory*, Ch. 3, assembled into one parametric
contradiction. The bound functions are in `CoreBounds.lean`. -/

namespace RiemannMasullo.Baker

/-- The number of indices of the auxiliary function is at least `1`. -/
private theorem parametricCore_card_ge_one (h L n : ℕ) (hh : 1 ≤ h) :
    (1 : ℝ) ≤ ((bakerIndex h L n).card : ℝ) := by
  rw [card_baker_index]
  exact_mod_cast 𝓂 (𝓍 hh (by positivity))

/-- `baker_aux_exp_bound` with the bound written as `bakerUb`. -/
private theorem parametricCore_aux_ub (n h L k : ℕ) (p : ℕ × ℕ × (ℕ → ℕ) → ℤ) (beta lg : ℕ → ℂ)
    (m : ℕ → ℕ) (z : ℂ) (N : ℕ) (P Bb Lam : ℝ)
    (hn : 1 ≤ n) (hL : 1 ≤ L) (hLk : L ≤ k) (hBb : 1 ≤ Bb) (hLam : 1 ≤ Lam) (hP : 0 ≤ P)
    (hp : ∀ x ∈ bakerIndex h L n, |(p x : ℝ)| ≤ P)
    (hbeta : ∀ j, j < n → ‖beta j‖ ≤ Bb)
    (hlg : ∀ r ∈ 𝒜 1 n, ‖lg r‖ ≤ Lam)
    (hsum : ∑ r ∈ 𝒜 1 n, ‖lg r‖ ≤ Lam)
    (hlin : ‖beta 0 + ∑ r ∈ 𝒜 1 (n - 1), beta r * lg r - lg n‖ ≤ 1)
    (hm : ∑ r ∈ 𝒠 (n - 1 + 1), m r ≤ k) (hz : ‖z‖ + 1 ≤ N) :
    ‖bakerAux n h L p beta lg m z‖ ≤ bakerUb n h L k P Bb Lam N := by
  have := baker_aux_exp_bound n h L k p beta lg m z N P Bb Lam hn hL hLk hBb hLam hP hp hbeta
    hlg hsum hlin hm hz
  simpa only [bakerUb, mul_assoc, add_assoc] using this

/-- `baker_approx_exp_bound` with the bound written as `bakerErr`. -/
private theorem parametricCore_aux_err (n h L k : ℕ) (p : ℕ × ℕ × (ℕ → ℕ) → ℤ)
    (beta lg : ℕ → ℂ) (m : ℕ → ℕ) (z : ℂ) (N : ℕ) (P Bb Lam d0 : ℝ)
    (hn : 1 ≤ n) (hL : 1 ≤ L) (hLk : L ≤ k) (hBb : 1 ≤ Bb) (hLam : 1 ≤ Lam) (hP : 0 ≤ P)
    (hp : ∀ x ∈ bakerIndex h L n, |(p x : ℝ)| ≤ P)
    (hbeta : ∀ j, j < n → ‖beta j‖ ≤ Bb)
    (hlg : ∀ r ∈ 𝒜 1 n, ‖lg r‖ ≤ Lam)
    (hsum : ∑ r ∈ 𝒜 1 n, ‖lg r‖ ≤ Lam) (hd0 : 0 ≤ d0)
    (hlin : ‖beta 0 + ∑ r ∈ 𝒜 1 (n - 1), beta r * lg r - lg n‖ ≤ d0)
    (hm : ∑ r ∈ 𝒠 (n - 1 + 1), m r ≤ k) (hz : ‖z‖ + 1 ≤ N) :
    ‖bakerAux n h L p beta lg m z -
        (∏ r ∈ 𝒜 1 (n - 1), lg r ^ m r) * bakerAlg n h L p beta lg m z‖ ≤
      bakerErr n h L k P Bb Lam d0 N := by
  have := baker_approx_exp_bound n h L k p beta lg m z N P Bb Lam d0 hn hL hLk hBb hLam hP hp
    hbeta hlg hsum hd0 hlin hm hz
  simpa only [bakerErr, mul_assoc, add_assoc] using this

-- HOL Light: Baker/parametric_core.ml, CPRODUCT_LG_POW_LOWER.
theorem cproduct_lg_pow_lower (n : ℕ) (lg : ℕ → ℂ) (m : ℕ → ℕ) (k : ℕ) (lmin : ℝ)
    (_hn : 1 ≤ n) (hlmin : 0 < lmin) (hlmin1 : lmin ≤ 1)
    (hlg : ∀ r ∈ 𝒜 1 n, lmin ≤ ‖lg r‖)
    (hm : ∑ i ∈ 𝒠 (n - 1 + 1), m i ≤ k) :
    lmin ^ k ≤ ‖∏ r ∈ 𝒜 1 (n - 1), lg r ^ m r‖ := by
  rw [norm_prod]
  simp only [norm_pow]
  have hsub : ∑ r ∈ 𝒜 1 (n - 1), m r ≤ k := by
    refine le_trans (𝖈 ?_) hm
    intro r hr
    simp only [𝒤, 𝒱] at hr ⊢
    omega
  calc lmin ^ k ≤ lmin ^ (∑ r ∈ 𝒜 1 (n - 1), m r) :=
        pow_le_pow_of_le_one hlmin.le hlmin1 hsub
    _ = ∏ r ∈ 𝒜 1 (n - 1), lmin ^ m r := (𝓚 _ _ _).symm
    _ ≤ _ := 𝒰 (fun r _ => pow_nonneg hlmin.le _) (fun r hr => by
        refine pow_le_pow_left₀ hlmin.le (hlg r ?_) _
        simp only [𝒤] at hr ⊢
        omega)

-- HOL Light: Baker/parametric_core.ml, NORM_LOWER_FROM_APPROX.
theorem norm_lower_from_approx (A er : ℝ) (f u : ℂ) (hA : A ≤ ‖u‖) (hf : ‖f - u‖ ≤ er) :
    A - er ≤ ‖f‖ := by
  have := norm_sub_norm_le u f
  rw [norm_sub_rev] at this
  linarith

-- HOL Light: Baker/parametric_core.ml, BAKER_DICHOTOMY.
theorem baker_dichotomy (n : ℕ) (lg theta : ℕ → ℂ) (V : Finset ℕ)
    (g : ℕ → (ℕ → ℂ) → ℂ) (e : ℕ → ℕ) (G : ℝ) (a : ℕ → ℕ → ℤ) (d : ℕ → ℕ) (H : ℕ → ℝ)
    (beta : ℕ → ℂ) (h L k : ℕ) (p : ℕ × ℕ × (ℕ → ℕ) → ℤ) (P Bb Lam d0 lmin Gn : ℝ)
    (Rm l : ℕ) (m : ℕ → ℕ)
    (hn : 1 ≤ n) (hL : 1 ≤ L) (hLk : L ≤ k) (hh : 1 ≤ h) (hG : 1 ≤ G)
    (hV : 𝒜 1 n ⊆ V)
    (htheta : ∀ r ∈ 𝒜 1 n, theta r = 𝒥 (lg r))
    (hg : ∀ j, j ≤ n → intpoly V e G (g j))
    (hgn : g n theta ≠ 0) (hGn : ‖g n theta‖ ≤ Gn) (hGn1 : 1 ≤ Gn)
    (hbeta : ∀ j, j < n → beta j * g n theta = -(g j theta))
    (beta_zero : beta 0 = 0)
    (linear : ∀ r ∈ V, d r = 1)
    (ha : ∀ r ∈ V, 1 ≤ d r ∧ 1 ≤ H r ∧ (∀ j, |(a r j : ℝ)| ≤ H r) ∧ a r (d r) ≠ 0 ∧
      ∑ j ∈ 𝒠 (d r + 1), (a r j : ℂ) * theta r ^ j = 0)
    (hp : ∀ x ∈ bakerIndex h L n, |(p x : ℝ)| ≤ P)
    (hP : 1 ≤ P)
    (hBb : 1 ≤ Bb) (hbetaB : ∀ j, j < n → ‖beta j‖ ≤ Bb)
    (hLam : 1 ≤ Lam) (hlgLam : ∀ r ∈ 𝒜 1 n, ‖lg r‖ ≤ Lam)
    (hsumLam : ∑ r ∈ 𝒜 1 n, ‖lg r‖ ≤ Lam)
    (hlmin : 0 < lmin) (hlmin1 : lmin ≤ 1) (hlglmin : ∀ r ∈ 𝒜 1 n, lmin ≤ ‖lg r‖)
    (hd0 : 0 ≤ d0)
    (hdelta : ‖beta 0 + ∑ r ∈ 𝒜 1 (n - 1), beta r * lg r - lg n‖ ≤ d0)
    (hlRm : l ≤ Rm) (hm : ∑ i ∈ 𝒠 (n - 1 + 1), m i ≤ k) :
    ‖bakerAux n h L p beta lg m (l : ℂ)‖ ≤ bakerErr n h L k P Bb Lam d0 (Rm + 1) ∨
      bakerVb n h L k V G H e d P Bb Lam d0 lmin Gn Rm ≤ ‖bakerAux n h L p beta lg m (l : ℂ)‖ := by
  have hP0 : 0 ≤ P := by linarith
  have hG0 : 0 ≤ G := by linarith
  have approx := parametricCore_aux_err n h L k p beta lg m (l : ℂ) (Rm + 1) P Bb Lam d0 hn hL hLk
    hBb hLam hP0 hp hbetaB hlgLam hsumLam hd0 hdelta hm
    (by rw [𝒣]; exact_mod_cast 𝕎 hlRm)
  by_cases halg : bakerAlg n h L p beta lg m (l : ℂ) = 0
  · left
    rwa [halg, mul_zero, sub_zero] at approx
  right
  obtain ⟨Nl, hNl0, hNldiv, hNlle⟩ := shifted_common_multiple_bound l h hh
  have hNl1 : (1 : ℝ) ≤ Nl := by exact_mod_cast 𝔀.2 hNl0
  have hNlmax : (Nl : ℝ) ≤ bakerNmax h Rm := by
    refine hNlle.trans ?_
    unfold bakerNmax
    have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
    have hlR : (l : ℝ) ≤ Rm := by exact_mod_cast hlRm
    rw [mul_div_assoc]
    gcongr
  have hnmax0 : 0 ≤ bakerNmax h Rm := by linarith
  have l5 := baker_lemma5_arith (linear := linear) (beta_zero := beta_zero) n h L beta lg theta V g e G Nl l m p P a d H hn hL hG hV htheta
    hg hbeta hNldiv hp (fun r hr => ⟨(ha r hr).2.2.1, (ha r hr).2.2.2.1, (ha r hr).2.2.2.2⟩)
    hNl0 hgn halg
  have hm0s : m 0 ≤ ∑ i ∈ 𝒠 (n - 1 + 1), m i := 𝓮 (f := m) (fun _ _ => 𝓌 _)
      (𝒱.2 (𝕟 _))
  have hcp := cproduct_lg_pow_lower n lg m k lmin hn hlmin hlmin1 hlglmin hm
  obtain ⟨s, hs⟩ : ∃ s, s = ∑ i ∈ 𝒠 (n - 1 + 1), m i := ⟨_, rfl⟩
  rw [← hs] at l5 hm hm0s
  have hm0k : m 0 ≤ k := hm0s.trans hm
  obtain ⟨b5, hb5def⟩ : ∃ b5 : ℝ, b5 = ((bakerIndex h L n).card : ℝ) * P *
      ((Nl : ℝ) ^ m 0 * 2 ^ ((L + 2) * ((l + 1) + h)) * ((m 0 : ℝ) + 1) ^ m 0 *
        (2 * (L : ℝ) * G) ^ s) := ⟨_, rfl⟩
  rw [← hb5def] at l5
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h2LG : 1 ≤ 2 * (L : ℝ) * G := by nlinarith
  have hcard1 := parametricCore_card_ge_one h L n hh
  have hb5 : 1 ≤ b5 := by
    rw [hb5def]
    refine real_le_1_mul _ _ (real_le_1_mul _ _ hcard1 hP) (real_le_1_mul _ _ (real_le_1_mul _ _
      (real_le_1_mul _ _ (one_le_pow₀ hNl1) (one_le_pow₀ (by norm_num))) (one_le_pow₀ ?_))
      (one_le_pow₀ h2LG))
    linarith [(𝒡 (m 0) : (0 : ℝ) ≤ m 0)]
  have h1 : (Nl : ℝ) ^ m 0 ≤ bakerNmax h Rm ^ k :=
    (pow_le_pow_right₀ hNl1 hm0k).trans (pow_le_pow_left₀ (by linarith) hNlmax k)
  have h2 : (2 : ℝ) ^ ((L + 2) * ((l + 1) + h)) ≤ 2 ^ ((L + 2) * ((Rm + 1) + h)) :=
    pow_le_pow_right₀ (by norm_num) (by gcongr)
  have h3 : ((m 0 : ℝ) + 1) ^ m 0 ≤ ((k : ℝ) + 1) ^ k := by
    have hm0k' : (m 0 : ℝ) ≤ k := by exact_mod_cast hm0k
    have hm00 : (0 : ℝ) ≤ m 0 := 𝒡 _
    exact (pow_le_pow_right₀ (by linarith) hm0k).trans
      (pow_le_pow_left₀ (by linarith) (by linarith) k)
  have h4 : (2 * (L : ℝ) * G) ^ s ≤ (2 * (L : ℝ) * G) ^ k := pow_le_pow_right₀ h2LG hm
  have hbb' : b5 ≤ ((bakerIndex h L n).card : ℝ) * P *
      (bakerNmax h Rm ^ k * 2 ^ ((L + 2) * ((Rm + 1) + h)) * ((k : ℝ) + 1) ^ k *
        (2 * (L : ℝ) * G) ^ k) := by
    rw [hb5def]
    have hm00 : (0 : ℝ) ≤ m 0 := 𝒡 _
    gcongr
  have lel := liouville_exp_lower V d H
    (fun r => (if r ∈ 𝒜 1 n then L * l else 0) + s * e r) b5
    (fun r hr => ⟨(ha r hr).1, (ha r hr).2.1⟩) hb5
  have mono := liouville_exp_lower_mono V d H H
    (fun r => (if r ∈ 𝒜 1 n then L * l else 0) + s * e r)
    (fun r => (if r ∈ 𝒜 1 n then L * Rm else 0) + k * e r) b5 _
    (fun r hr => (ha r hr).1) hb5 hbb' (fun r hr => ⟨by
      refine Nat.add_le_add ?_ (𝒺 _ hm)
      split_ifs
      · exact 𝒦 _ hlRm
      · exact le_rfl, (ha r hr).2.1, le_rfl⟩)
  have hliou : bakerLiou5 n h L k V G H e d P Rm ≤
      ‖(Nl : ℂ) ^ m 0 * g n theta ^ s * bakerAlg n h L p beta lg m (l : ℂ)‖ := by
    refine le_trans (le_of_eq ?_) (mono.trans (lel.trans (le_trans (le_of_eq ?_) l5)))
    · simp only [bakerLiou5, add_assoc]
    · simp only [mul_assoc]
  have hGn0 : 0 ≤ Gn := by linarith
  have hg2 : ‖g n theta‖ ^ s ≤ Gn ^ k :=
    (pow_le_pow_left₀ (norm_nonneg _) hGn s).trans (pow_le_pow_right₀ hGn1 hm)
  have hnb : ‖(Nl : ℂ) ^ m 0 * g n theta ^ s * bakerAlg n h L p beta lg m (l : ℂ)‖ ≤
      (bakerNmax h Rm ^ k * Gn ^ k) * ‖bakerAlg n h L p beta lg m (l : ℂ)‖ := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, 𝒣]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul h1 hg2 (pow_nonneg (norm_nonneg _) _) (pow_nonneg hnmax0 _)) (norm_nonneg _)
  have hpos : 0 < bakerNmax h Rm ^ k * Gn ^ k :=
    mul_pos (pow_pos (by linarith) k) (pow_pos (by linarith) k)
  have hdiv : bakerLiou5 n h L k V G H e d P Rm / (bakerNmax h Rm ^ k * Gn ^ k) ≤
      ‖bakerAlg n h L p beta lg m (l : ℂ)‖ := by
    rw [div_le_iff₀ hpos, mul_comm]
    exact hliou.trans hnb
  have hliou0 : 0 ≤ bakerLiou5 n h L k V G H e d P Rm := by
    unfold bakerLiou5
    exact (𝒲 _).le
  have hprod : lmin ^ k * (bakerLiou5 n h L k V G H e d P Rm /
        (bakerNmax h Rm ^ k * Gn ^ k)) ≤
      ‖(∏ r ∈ 𝒜 1 (n - 1), lg r ^ m r) * bakerAlg n h L p beta lg m (l : ℂ)‖ := by
    rw [norm_mul]
    exact mul_le_mul hcp hdiv (div_nonneg hliou0 hpos.le) (norm_nonneg _)
  rw [bakerVb, mul_div_assoc]
  exact norm_lower_from_approx _ _ _ _ hprod approx

/-- HOL Light: Baker/parametric_core.ml, BAKER_CORE_PARAMETRIC. The parametric contradiction of
the Baker method: data and parameters satisfying the numeric inequalities stated with the bound
functions cannot exist. -/
theorem baker_core_parametric (n : ℕ) (lg theta : ℕ → ℂ) (V : Finset ℕ)
    (g : ℕ → (ℕ → ℂ) → ℂ) (e : ℕ → ℕ) (G : ℝ) (a : ℕ → ℕ → ℤ) (d : ℕ → ℕ) (H : ℕ → ℝ)
    (beta : ℕ → ℂ) (h L k : ℕ) (R S rho : ℕ → ℕ) (J X7 rhoX : ℕ)
    (eps Bb Lam d0 lmin Gn : ℝ)
    (hn : 1 ≤ n) (hL : 1 ≤ L) (hLk : L ≤ k) (hh : 1 ≤ h) (hG : 1 ≤ G)
    (hV : 𝒜 1 n ⊆ V)
    (htheta : ∀ r ∈ 𝒜 1 n, theta r = 𝒥 (lg r))
    (hg : ∀ j, j ≤ n → intpoly V e G (g j))
    (hgn : g n theta ≠ 0) (hGn : ‖g n theta‖ ≤ Gn) (hGn1 : 1 ≤ Gn)
    (hbeta : ∀ j, j < n → beta j * g n theta = -(g j theta))
    (beta_zero : beta 0 = 0)
    (linear : ∀ r ∈ V, d r = 1)
    (ha : ∀ r ∈ V, 1 ≤ d r ∧ 1 ≤ H r ∧ (∀ j, |(a r j : ℝ)| ≤ H r) ∧ a r (d r) ≠ 0 ∧
      ∑ j ∈ 𝒠 (d r + 1), (a r j : ℂ) * theta r ^ j = 0)
    (hind : ∀ b : ℕ → ℤ, (∀ r ∈ 𝒜 1 n, |(b r : ℝ)| ≤ L) →
      ∑ r ∈ 𝒜 1 n, (b r : ℂ) * lg r = 0 → ∀ r ∈ 𝒜 1 n, b r = 0)
    (hBb : 1 ≤ Bb) (hbetaB : ∀ j, j < n → ‖beta j‖ ≤ Bb)
    (hLam : 1 ≤ Lam) (hlgLam : ∀ r ∈ 𝒜 1 n, ‖lg r‖ ≤ Lam)
    (hsumLam : ∑ r ∈ 𝒜 1 n, ‖lg r‖ ≤ Lam)
    (hlmin : 0 < lmin) (hlmin1 : lmin ≤ 1) (hlglmin : ∀ r ∈ 𝒜 1 n, lmin ≤ ‖lg r‖)
    (hd0 : 0 ≤ d0) (hd01 : d0 ≤ 1)
    (hdelta : ‖beta 0 + ∑ r ∈ 𝒜 1 (n - 1), beta r * lg r - lg n‖ ≤ d0)
    (hcount : 2 * (∏ r ∈ V, d r) * (k + 1) ^ n ≤ (L + 1) * (L + 1) ^ n)
    (herr0 : bakerErr n h L k (bakerPbound n h L k V G H e) Bb Lam d0 (h + 1) ≤ eps)
    (hR0 : R 0 = h) (hS0 : S 0 = k)
    (hRmono : ∀ K, K < J → R K ≤ R (K + 1))
    (hShalf : ∀ K, K < J → 2 * S (K + 1) ≤ S K)
    (hrho : ∀ K, K < J → 4 * R (K + 1) ≤ rho K)
    (herr : ∀ K, K < J →
      bakerErr n h L k (bakerPbound n h L k V G H e) Bb Lam d0 (R (K + 1) + 1) ≤ eps)
    (hvbpos : ∀ K, K < J →
      0 < bakerVb n h L k V G H e d (bakerPbound n h L k V G H e) Bb Lam d0 lmin Gn (R (K + 1)))
    (hstep : ∀ K, K < J →
      2 * bakerUb n h L k (bakerPbound n h L k V G H e) Bb Lam (rho K + 1) *
          (4 * (R (K + 1) : ℝ) / (rho K : ℝ)) ^ (R K * (S (K + 1) + 1)) +
        eps * 2 * (R K : ℝ) * 2 ^ S (K + 1) * 𝒝 n *
          ((R (K + 1) : ℝ) * 16 ^ R (K + 1)) ^ (S (K + 1) + 1) ≤
        bakerVb n h L k V G H e d (bakerPbound n h L k V G H e) Bb Lam d0 lmin Gn (R (K + 1)) / 2)
    (hX7 : h * (L + 2) * (L + 1) ^ n ≤ k * X7) (hX7R : X7 ≤ R J) (hrhoX : 4 * R J ≤ rhoX)
    (hlem7 : (k : ℝ) ^ (2 * h * (L + 2)) *
        (2 * bakerUb n h L k (bakerPbound n h L k V G H e) Bb Lam (rhoX + 1) *
            (4 * (R J : ℝ) / (rhoX : ℝ)) ^ (R J * (S J + 1)) +
          eps * 2 * (k : ℝ) * (R J : ℝ) * (2 * (k : ℝ)) ^ S J * 𝒝 n *
            ((R J : ℝ) * 16 ^ R J) ^ (S J + 1) +
          bakerErr n h L k (bakerPbound n h L k V G H e) Bb Lam d0 (X7 + 1)) <
        bakerLiou7 n h L k d H (bakerPbound n h L k V G H e) X7 (h * (L + 2) * (L + 1) ^ n))
    (hLLam : (L : ℝ) * Lam < 2 * Real.pi * (k : ℝ)) : False := by
  have hG0 : 0 ≤ G := by linarith
  have hk1 : 1 ≤ k := hL.trans hLk
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hcard1 := parametricCore_card_ge_one h L n hh
  set P := bakerPbound n h L k V G H e with hPdef
  obtain ⟨N, hN0, hNdiv, hNle⟩ := numseg_common_multiple (2 * h)
  have hNle' : (N : ℝ) ≤ 𝒝 (36 * (h : ℝ)) := by
    refine hNle.trans (le_of_eq ?_)
    congr 1
    push_cast
    ring
  obtain ⟨p, hpb, hpne, hpvan⟩ := baker_lemma4_arith (linear := linear) (beta_zero := beta_zero) n h L k beta lg theta V g e G N a d H hn hL
    hh hG hV htheta hg hgn hbeta
    (fun r hr => ⟨(ha r hr).1, (ha r hr).2.2.1, (ha r hr).2.2.2.1, (ha r hr).2.2.2.2⟩)
    hN0 hNdiv hcount
  have hp : ∀ x ∈ bakerIndex h L n, |(p x : ℝ)| ≤ P := by
    intro x hx
    refine (hpb x hx).trans ?_
    rw [hPdef, bakerPbound]
    refine mul_le_mul_of_nonneg_left
      (max_le_max le_rfl (mul_le_mul_of_nonneg_right ?_ ?_)) (𝒡 _)
    · gcongr
    · exact 𝓃 fun r hr => pow_nonneg (by linarith [(ha r hr).2.1]) _
  have hP1 : 1 ≤ P := by
    rw [hPdef, bakerPbound]
    exact real_le_1_mul _ _ hcard1 (le_max_left _ _)
  have hP0 : 0 ≤ P := by linarith
  have hf : ∀ m, Differentiable ℂ (bakerAux n h L p beta lg m) := fun m =>
    differentiableOn_univ.1 (baker_aux_holomorphic n h L p beta lg m 𝔚 hn)
  have hD := fun m => baker_aux_derivative n h L p beta lg m hn
  have ub : ∀ (m : ℕ → ℕ) (z : ℂ) (N : ℕ), ∑ r ∈ 𝒠 (n - 1 + 1), m r ≤ k →
      ‖z‖ + 1 ≤ N → ‖bakerAux n h L p beta lg m z‖ ≤ bakerUb n h L k P Bb Lam N :=
    fun m z N hm hz => parametricCore_aux_ub n h L k p beta lg m z N P Bb Lam hn hL hLk hBb hLam
      hP0 hp hbetaB hlgLam hsumLam (hdelta.trans hd01) hm hz
  have err : ∀ (m : ℕ → ℕ) (z : ℂ) (N : ℕ), ∑ r ∈ 𝒠 (n - 1 + 1), m r ≤ k →
      ‖z‖ + 1 ≤ N → ‖bakerAux n h L p beta lg m z -
        (∏ r ∈ 𝒜 1 (n - 1), lg r ^ m r) * bakerAlg n h L p beta lg m z‖ ≤
      bakerErr n h L k P Bb Lam d0 N :=
    fun m z N hm hz => parametricCore_aux_err n h L k p beta lg m z N P Bb Lam d0 hn hL hLk hBb
      hLam hP0 hp hbetaB hlgLam hsumLam hd0 hdelta hm hz
  have h0 : ∀ (m : ℕ → ℕ) (l : ℕ), ∑ r ∈ 𝒠 (n - 1 + 1), m r ≤ S 0 → 1 ≤ l →
      l ≤ R 0 → ‖bakerAux n h L p beta lg m (l : ℂ)‖ ≤ eps := by
    intro m l hm hl1 hlR
    rw [hS0] at hm
    rw [hR0] at hlR
    have := err m (l : ℂ) (h + 1) hm
      (by rw [𝒣]; exact_mod_cast 𝕎 hlR)
    rw [hpvan l m hl1 hlR hm, mul_zero, sub_zero] at this
    exact this.trans herr0
  have hSR : ∀ K, K ≤ J → S K ≤ k ∧ h ≤ R K := by
    intro K
    induction K with
    | zero => intro _; exact ⟨hS0.le, hR0.ge⟩
    | succ K ih =>
      intro hK
      have hK' : K < J := hK
      obtain ⟨h1, h2⟩ := ih hK'.le
      have := hShalf K hK'
      have := hRmono K hK'
      constructor <;> omega
  have hJ : ∀ (m : ℕ → ℕ) (l : ℕ), ∑ r ∈ 𝒠 (n - 1 + 1), m r ≤ S J → 1 ≤ l →
      l ≤ R J → ‖bakerAux n h L p beta lg m (l : ℂ)‖ ≤ eps := by
    refine extrapolation_induction (fun m => bakerAux n h L p beta lg m) n R S
      (fun K => (rho K : ℝ)) (fun K => bakerUb n h L k P Bb Lam (rho K + 1))
      (fun K => bakerVb n h L k V G H e d P Bb Lam d0 lmin Gn (R (K + 1)) / 2) eps J hn hf hD
      (hR0 ▸ hh) (fun K hK => ⟨hRmono K hK, hShalf K hK, by exact_mod_cast hrho K hK, ?_, ?_,
        hstep K hK⟩) h0
    · intro m z hm hz
      refine ub m z (rho K + 1) (hm.trans (hSR (K + 1) hK).1) ?_
      rw [hz]
      push_cast
      exact le_rfl
    · intro m l hm _ hl
      have hvb := hvbpos K hK
      rcases baker_dichotomy (linear := linear) (beta_zero := beta_zero) n lg theta V g e G a d H beta h L k p P Bb Lam d0 lmin Gn (R (K + 1))
        l m hn hL hLk hh hG hV htheta hg hgn hGn hGn1 hbeta ha hp hP1 hBb hbetaB hLam hlgLam
        hsumLam hlmin hlmin1 hlglmin hd0 hdelta hl (hm.trans (hSR (K + 1) hK).1) with h1 | h1
      · exact Or.inl (h1.trans (herr K hK))
      · exact Or.inr (by linarith)
  obtain ⟨hSJ, hRJ⟩ := hSR J le_rfl
  have halg : ∀ l : ℕ, l < h * (L + 2) * (L + 1) ^ n →
      bakerAlg n h L p beta lg (fun _ => 0) ((l : ℂ) / (k : ℂ)) = 0 := by
    intro l hl
    by_contra hne
    have hlX7 : l ≤ k * X7 := hl.le.trans hX7
    have hlRJ : l ≤ k * R J := hlX7.trans (𝒦 k hX7R)
    have hrat := rational_extrapolation_all (fun m => bakerAux n h L p beta lg m) n (R J) (S J)
      k l (rhoX : ℝ) (bakerUb n h L k P Bb Lam (rhoX + 1)) eps hn hf hD (hh.trans hRJ) hk1 hlRJ
      (by exact_mod_cast hrhoX)
      (fun z hz => ub (fun _ => 0) z (rhoX + 1) (by simp)
        (by rw [hz]; push_cast; exact le_rfl))
      hJ
    have l7 := baker_lemma7_arith (linear := fun r hr => linear r (hV hr)) n h L beta lg p P k l X7 a d H hn hh hk1 hlX7 hp
      (fun r hr => by
        have := ha r (hV hr)
        rw [htheta r hr] at this
        exact ⟨this.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2⟩) hne
    have hb7 : 1 ≤ ((bakerIndex h L n).card : ℝ) *
        (P * (k : ℝ) ^ (2 * h * (L + 2)) * 2 ^ ((L + 2) * (X7 + h))) :=
      real_le_1_mul _ _ hcard1 (real_le_1_mul _ _ (real_le_1_mul _ _ hP1 (one_le_pow₀ hk1R))
        (one_le_pow₀ (by norm_num)))
    have lel7 := liouville_exp_lower (𝒜 1 n) (fun r => k * d r) H (fun _ => L * l) _
      (fun r hr => ⟨𝓂 (𝓍 hk1 (ha r (hV hr)).1), (ha r (hV hr)).2.1⟩)
      hb7
    have mono7 := liouville_exp_lower_mono (𝒜 1 n) (fun r => k * d r) H H
      (fun _ => L * l) (fun _ => L * (h * (L + 2) * (L + 1) ^ n)) _ _
      (fun r hr => 𝓂 (𝓍 hk1 (ha r (hV hr)).1)) hb7 le_rfl
      (fun r hr => ⟨𝒦 L hl.le, (ha r (hV hr)).2.1, le_rfl⟩)
    have hliou : bakerLiou7 n h L k d H P X7 (h * (L + 2) * (L + 1) ^ n) ≤
        ‖(k : ℂ) ^ (2 * h * (L + 2)) *
          bakerAlg n h L p beta lg (fun _ => 0) ((l : ℂ) / (k : ℂ))‖ := by
      refine le_trans (le_of_eq ?_) (mono7.trans (lel7.trans (le_trans (le_of_eq ?_) l7)))
      · simp only [bakerLiou7, add_assoc]
      · simp only [mul_assoc]
    have err7 := err (fun _ => 0) ((l : ℂ) / (k : ℂ)) (X7 + 1) (by simp) (by
      rw [norm_div, 𝒣, 𝒣]
      push_cast
      have hk0 : (0 : ℝ) < k := by linarith
      have : (l : ℝ) ≤ X7 * k := by rw [mul_comm]; exact_mod_cast hlX7
      linarith [(div_le_iff₀ hk0).2 this])
    simp only [pow_zero, 𝖘, one_mul] at err7
    have htri := norm_sub_norm_le (bakerAlg n h L p beta lg (fun _ => 0) ((l : ℂ) / (k : ℂ)))
      (bakerAux n h L p beta lg (fun _ => 0) ((l : ℂ) / (k : ℂ)))
    rw [norm_sub_rev] at htri
    have halg_le := (show ‖bakerAlg n h L p beta lg (fun _ => 0) ((l : ℂ) / (k : ℂ))‖ ≤
        ‖bakerAux n h L p beta lg (fun _ => 0) ((l : ℂ) / (k : ℂ))‖ +
          ‖bakerAux n h L p beta lg (fun _ => 0) ((l : ℂ) / (k : ℂ)) -
            bakerAlg n h L p beta lg (fun _ => 0) ((l : ℂ) / (k : ℂ))‖ by linarith).trans
      (add_le_add hrat err7)
    have hmul := mul_le_mul_of_nonneg_left halg_le
      (pow_nonneg (𝒡 k) (2 * h * (L + 2)) : (0 : ℝ) ≤ (k : ℝ) ^ (2 * h * (L + 2)))
    rw [norm_mul, norm_pow, 𝒣] at hliou
    exact lt_irrefl _ (hlem7.trans_le (hliou.trans hmul))
  obtain ⟨b, hb, hbne, hbsum⟩ := baker_integer_relation n h L k p lg hn hh hk1 hpne
    (fun l hl => by
      have := halg l hl
      rw [baker_alg_zero] at this
      rw [← this]
      refine 𝒢 rfl fun x _ => ?_
      rw [mul_assoc]
      congr 3
      ring)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsumLam (𝒡 L)) hLLam)
  exact hbne fun r hr => by exact_mod_cast hind b hb hbsum r hr

end RiemannMasullo.Baker

end

-- Param
section

/-! # The numeric layer of the Baker method: explicit parameters

Ported from HOL Light, Baker/param.ml (jrh13/hol-light, commit 1a0c0e6).

Parameters for `baker_core_parametric` and the verification of all its numeric hypotheses. With
`D = ∏ r ∈ V, d r`, `a = 8 D + 8`, `c = a + 2`, a base `q` (natural, huge) and `h` (natural, of
the size of the logarithm of the heights):
`k = q ^ (c (n + 1))`, `L = 2 D q ^ (c n)`, `R K = h q ^ K`, `S K = k / 2 ^ K`,
`rho K = 4 q ^ a R (K + 1)`, `J = c (2 n ^ 2 + 2 n) + 2`, `X7 = h (L + 2) ^ (n + 1)`,
`rhoX = 4 q ^ a R J`, `eps = exp (-(q ^ e1 h))` with `e1 = c (n + 1) + J + 4`.

The main result is `baker_core_numeric`. -/

namespace RiemannMasullo.Baker

/-! ### The parameters -/

/-- HOL Light: Baker/param.ml, baker_a. The exponent `a = 8 D + 8` of the radius ratio. -/
def bakerA (D : ℕ) : ℕ := 8 * D + 8

/-- HOL Light: Baker/param.ml, baker_c. The exponent `c = 8 D + 10`. -/
def bakerC (D : ℕ) : ℕ := 8 * D + 10

/-- HOL Light: Baker/param.ml, baker_kpar. The parameter `k = q ^ (c (n + 1))`. -/
def bakerKpar (n D q : ℕ) : ℕ := q ^ (bakerC D * (n + 1))

/-- HOL Light: Baker/param.ml, baker_Lpar. The parameter `L = 2 D q ^ (c n)`. -/
def bakerLpar (n D q : ℕ) : ℕ := 2 * D * q ^ (bakerC D * n)

/-- HOL Light: Baker/param.ml, baker_J. The number `J = c (2 n n + 2 n) + 2` of extrapolation
steps. -/
def bakerJ (n D : ℕ) : ℕ := bakerC D * (2 * n * n + 2 * n) + 2

/-- HOL Light: Baker/param.ml, baker_e1. The exponent `e1 = c (n + 1) + J + 4` of `eps`. -/
def bakerE1 (n D : ℕ) : ℕ := bakerC D * (n + 1) + bakerJ n D + 4

/-! ### Elementary facts about the parameters and powers of `q` -/

-- HOL Light: Baker/param.ml, BAKER_C_EQ.
theorem baker_c_eq (D : ℕ) : bakerC D = bakerA D + 2 := by
  rw [bakerC, bakerA]

private theorem param_log_two_le_one : 𝒞 2 ≤ 1 := by
  have := 𝒽 (show (0 : ℝ) < 2 by norm_num)
  linarith

private theorem param_pow_count_le (K : ℕ) : ((K : ℝ) + 2) * 2 ^ K ≤ 2 * 4 ^ K := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    have h1 : (2 : ℝ) ^ K ≤ 4 ^ K := pow_le_pow_left₀ (by norm_num) (by norm_num) K
    have h2 : (0 : ℝ) < 2 ^ K := by positivity
    push_cast
    rw [pow_succ, pow_succ]
    linarith

private theorem param_div_suc_le (k m : ℕ) (hm : m ≠ 0) :
    (k : ℝ) / (m : ℝ) ≤ ((k / m + 1 : ℕ) : ℝ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast 𝔋 hm
  rw [div_le_iff₀ hm']
  have h1 := Nat.lt_div_mul_add (a := k) (𝔋 hm)
  have h2 : k ≤ (k / m + 1) * m := by rw [𝕣, Nat.one_mul]; omega
  exact_mod_cast h2

private theorem param_log_pow_add1_le (q K : ℕ) (hq : 1 ≤ q) :
    𝒞 ((q : ℝ) ^ (K + 1) + 1) ≤ 1 + ((K : ℝ) + 1) * 𝒞 q := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (1 : ℝ) ≤ (q : ℝ) ^ (K + 1) := one_le_pow₀ hq'
  have h2 : 𝒞 ((q : ℝ) ^ (K + 1) + 1) ≤ 𝒞 (2 * (q : ℝ) ^ (K + 1)) := 𝒳 (by linarith) (by linarith)
  rw [𝒯 (by norm_num) (ne_of_gt (by linarith)), 𝒻] at h2
  push_cast at h2
  linarith [param_log_two_le_one]

-- HOL Light: Baker/param.ml, BAKER_KPAR_REAL.
theorem baker_kpar_real (n D q : ℕ) :
    (bakerKpar n D q : ℝ) = (q : ℝ) ^ (bakerC D * n) * (q : ℝ) ^ bakerA D * (q : ℝ) ^ 2 := by
  rw [bakerKpar, baker_c_eq]
  push_cast
  ring

-- HOL Light: Baker/param.ml, BAKER_LPAR_REAL.
theorem baker_lpar_real (n D q : ℕ) :
    (bakerLpar n D q : ℝ) = 2 * (D : ℝ) * (q : ℝ) ^ (bakerC D * n) := by
  rw [bakerLpar]
  push_cast
  ring

-- HOL Light: Baker/param.ml, BAKER_PAR_POS.
theorem baker_par_pos (n D q : ℕ) (hD : 1 ≤ D) (hq : 1 ≤ q) :
    1 ≤ bakerLpar n D q ∧ 1 ≤ bakerKpar n D q := by
  have hq0 : 0 < q := hq
  constructor
  · rw [bakerLpar]; exact 𝓍 (𝓍 (by norm_num) hD) (pow_pos hq0 _)
  · rw [bakerKpar]; exact pow_pos hq0 _

-- HOL Light: Baker/param.ml, BAKER_C_POS.
theorem baker_c_pos (D : ℕ) : 1 ≤ bakerC D := by
  rw [bakerC]; omega

/-! ### The extrapolation step (Lemma 6) -/

private theorem param_step_core (M Dr hr Q A B QK T l lg Kr : ℝ) (hD1 : 1 ≤ Dr) (hDM : Dr ≤ M)
    (hh : 1 ≤ hr) (hQ : 4 ≤ Q) (hA : 1 ≤ A) (hB : 1 ≤ B) (hQK : 1 ≤ QK) (hT : 0 < T)
    (hl : 112 ≤ l) (hTQ : T ≤ QK) (hKr : (Kr + 2) * T ≤ 2 * QK) (hlg : lg ≤ 1 + (Kr + 1) * l)
    (hbig : 2176 * M ^ 3 * T ≤ Q) :
    51 * hr * (B * A * Q ^ 2) + (3 * M + 15) * (2 * Dr * B) * hr +
          (M + 4) * (2 * Dr * B) * (4 * A * hr * Q * QK + 1) +
        ((Dr + 1) * (B * A * Q ^ 2) * hr * (19 + lg) + (50 * Dr + 2) * hr * (B * A * Q ^ 2) +
          Dr * (3 * M + 12) * (2 * Dr * B) * hr +
          Dr * (M + 9) * (2 * Dr * B) * (hr * Q * QK)) + 3 ≤
      hr * QK * (B * A * Q ^ 2 / (2 * T)) * (8 * (Dr + 1)) * l := by
  have hM1 : 1 ≤ M := hD1.trans hDM
  have hD0 : 0 < Dr := by linarith
  have hM0 : 0 < M := by linarith
  have hh0 : 0 < hr := by linarith
  have hQ0 : 0 < Q := by linarith
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hQK0 : 0 < QK := by linarith
  have hl0 : 0 < l := by linarith
  have hT' : T ≠ 0 := hT.ne'
  obtain ⟨k, hk⟩ : ∃ k, k = B * A * Q ^ 2 := ⟨_, rfl⟩
  rw [← hk]
  have hk1 : 1 ≤ k := by
    rw [hk]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hB hA)
      (one_le_pow₀ (by linarith))
  have hk0 : 0 < k := by linarith
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = hr * QK * (k / (2 * T)) * (8 * (Dr + 1)) * l := ⟨_, rfl⟩
  rw [← hZ]
  have c1 : (Dr + 1) * k * hr * (19 + lg) ≤ Z / 2 := by
    have h1 : 19 + lg ≤ (Kr + 2) * l := by linarith
    have h2 : Kr + 2 ≤ 2 * QK / T := by rw [le_div_iff₀ hT]; exact hKr
    have h3 : (Kr + 2) * l ≤ 2 * QK / T * l := mul_le_mul_of_nonneg_right h2 hl0.le
    have h4 : (Dr + 1) * k * hr * (19 + lg) ≤ (Dr + 1) * k * hr * (2 * QK / T * l) :=
      mul_le_mul_of_nonneg_left (h1.trans h3) (by positivity)
    have h5 : (Dr + 1) * k * hr * (2 * QK / T * l) = Z / 2 := by
      rw [hZ]; field_simp; ring
    linarith
  have c2 : 51 * hr * k + (50 * Dr + 2) * hr * k + 3 ≤ Z / 8 := by
    have h1 : 1 / 2 ≤ QK / (2 * T) := by rw [le_div_iff₀ (by linarith)]; linarith
    have h2 : 56 ≤ l * (QK / (2 * T)) := by
      linarith [mul_nonneg (sub_nonneg.2 hl) (sub_nonneg.2 h1)]
    have h3 : 1 ≤ hr * k := one_le_mul_of_one_le_of_one_le hh hk1
    have h4 : (Dr + 1) * (hr * k) * 56 ≤ (Dr + 1) * (hr * k) * (l * (QK / (2 * T))) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h5 : (Dr + 1) * (hr * k) * (l * (QK / (2 * T))) = Z / 8 := by
      rw [hZ]; field_simp
    linarith [mul_nonneg hD0.le (by linarith : (0 : ℝ) ≤ hr * k)]
  have c3 : (3 * M + 15) * (2 * Dr * B) * hr +
      (M + 4) * (2 * Dr * B) * (4 * A * hr * Q * QK + 1) +
      Dr * (3 * M + 12) * (2 * Dr * B) * hr +
      Dr * (M + 9) * (2 * Dr * B) * (hr * Q * QK) ≤ Z / 8 := by
    obtain ⟨U, hU⟩ : ∃ U, U = hr * A * Q * QK := ⟨_, rfl⟩
    have hQQK : 1 ≤ Q * QK := one_le_mul_of_one_le_of_one_le (by linarith) hQK
    have hU1 : 1 ≤ U := by
      have h1 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hh hA) hQQK
      rw [hU]; linarith
    have hhU : hr ≤ U := by
      have h1 := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hA hQQK) hh0.le
      rw [hU]; linarith
    have hRU : hr * Q * QK ≤ U := by
      have h1 := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ hr * Q * QK)
      rw [hU]; linarith
    have hNU : 4 * A * hr * Q * QK + 1 ≤ 5 * U := by
      rw [hU] at hU1 ⊢; linarith
    have hDB0 : 0 ≤ 2 * Dr * B := by positivity
    have hU0 : 0 < U := by linarith
    obtain ⟨Y, hY⟩ : ∃ Y, Y = 2 * Dr * B * U := ⟨_, rfl⟩
    have y1 : 2 * Dr * B * hr ≤ Y := by rw [hY]; exact mul_le_mul_of_nonneg_left hhU hDB0
    have y2 : 2 * Dr * B * (4 * A * hr * Q * QK + 1) ≤ 5 * Y := by
      have h1 := mul_le_mul_of_nonneg_left hNU hDB0
      rw [hY]; linarith
    have y3 : 2 * Dr * B * (hr * Q * QK) ≤ Y := by
      rw [hY]; exact mul_le_mul_of_nonneg_left hRU hDB0
    have hY0 : 0 ≤ Y := by rw [hY]; positivity
    have s1 := mul_le_mul_of_nonneg_left y1 (by linarith : (0 : ℝ) ≤ 3 * M + 15)
    have s2 := mul_le_mul_of_nonneg_left y2 (by linarith : (0 : ℝ) ≤ M + 4)
    have s3 := mul_le_mul_of_nonneg_left y1 (by positivity : (0 : ℝ) ≤ Dr * (3 * M + 12))
    have s4 := mul_le_mul_of_nonneg_left y3 (by positivity : (0 : ℝ) ≤ Dr * (M + 9))
    have s5 : 8 * M + 35 + Dr * (4 * M + 21) ≤ 68 * M ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right hDM (by linarith : (0 : ℝ) ≤ 4 * M + 21),
        mul_nonneg (sub_nonneg.2 hM1) hM0.le,
        mul_nonneg (sub_nonneg.2 hM1) (by linarith : (0 : ℝ) ≤ M + 1)]
    have s6 := mul_le_mul_of_nonneg_right s5 hY0
    have s7 : 272 * (M ^ 2 * T) * Dr ≤ Q := by
      have h1 : M ^ 2 * T * Dr ≤ M ^ 2 * T * M := mul_le_mul_of_nonneg_left hDM (by positivity)
      linarith [mul_nonneg (pow_nonneg hM0.le 3) hT.le]
    have s8 : 272 * (M ^ 2 * T) * Dr * Q ≤ (Dr + 1) * l * (Q * Q) := by
      have h1 := mul_le_mul_of_nonneg_right s7 hQ0.le
      have h2 : 1 ≤ (Dr + 1) * l := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ Q * Q)
      linarith
    have s9 : 68 * M ^ 2 * Y ≤ Z / 8 := by
      have e1 : 68 * M ^ 2 * Y = hr * B * A * QK * (136 * M ^ 2 * Dr * Q) := by
        rw [hY, hU]; ring
      have e2 : Z / 8 = hr * B * A * QK * ((Dr + 1) * (Q * Q) * l / (2 * T)) := by
        rw [hZ, hk]; field_simp
      rw [e1, e2]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [le_div_iff₀ (by linarith)]
      linarith
    linarith
  have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
  linarith

-- HOL Light: Baker/param.ml, BAKER_STEP_NUM.
theorem baker_step_num (M : ℝ) (D n q h K : ℕ) (_ : 1 ≤ n) (hD : 1 ≤ D) (hDM : (D : ℝ) ≤ M)
    (hh : 1 ≤ h) (hq : 4 ≤ q) (hlq : 112 ≤ 𝒞 q)
    (hbig : 2176 * M ^ 3 * 2 ^ K ≤ (q : ℝ)) :
    bakerLu M (bakerLpar n D q) (bakerKpar n D q) h (4 * q ^ bakerA D * (h * q ^ (K + 1)) + 1) +
        bakerLw M D (bakerLpar n D q) (bakerKpar n D q) h (h * q ^ (K + 1)) + 3 ≤
      ((h * q ^ K : ℕ) : ℝ) * ((bakerKpar n D q / 2 ^ (K + 1) + 1 : ℕ) : ℝ) * (bakerA D : ℝ) * 𝒞 q := by
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hq' : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have hA : (1 : ℝ) ≤ (q : ℝ) ^ bakerA D := one_le_pow₀ (by linarith)
  have hB : (1 : ℝ) ≤ (q : ℝ) ^ (bakerC D * n) := one_le_pow₀ (by linarith)
  have hQK : (1 : ℝ) ≤ (q : ℝ) ^ K := one_le_pow₀ (by linarith)
  have hT : (0 : ℝ) < 2 ^ K := by positivity
  have hTQ : (2 : ℝ) ^ K ≤ (q : ℝ) ^ K := pow_le_pow_left₀ (by norm_num) (by linarith) K
  have hKr : ((K : ℝ) + 2) * 2 ^ K ≤ 2 * (q : ℝ) ^ K := by
    have h1 := param_pow_count_le K
    have h4 : (4 : ℝ) ^ K ≤ (q : ℝ) ^ K := pow_le_pow_left₀ (by norm_num) hq' K
    linarith
  have hh0 : (h : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hRh : (((h * q ^ (K + 1) : ℕ) : ℝ) + (h : ℝ)) / (h : ℝ) = (q : ℝ) ^ (K + 1) + 1 := by
    push_cast; field_simp
  have hlg := param_log_pow_add1_le q K (by omega)
  have core := param_step_core M D h q ((q : ℝ) ^ bakerA D) ((q : ℝ) ^ (bakerC D * n))
    ((q : ℝ) ^ K) (2 ^ K) (𝒞 q) (𝒞 ((q : ℝ) ^ (K + 1) + 1)) K hD' hDM hh' hq' hA hB
    hQK hT hlq hTQ hKr hlg hbig
  have hk := baker_kpar_real n D q
  have hL := baker_lpar_real n D q
  have ha : (bakerA D : ℝ) = 8 * ((D : ℝ) + 1) := by rw [bakerA]; push_cast; ring
  have hs := param_div_suc_le (bakerKpar n D q) (2 ^ (K + 1)) (by positivity)
  have hZ : (h : ℝ) * (q : ℝ) ^ K *
        ((q : ℝ) ^ (bakerC D * n) * (q : ℝ) ^ bakerA D * (q : ℝ) ^ 2 / (2 * 2 ^ K)) *
        (8 * ((D : ℝ) + 1)) * 𝒞 q ≤
      ((h * q ^ K : ℕ) : ℝ) * ((bakerKpar n D q / 2 ^ (K + 1) + 1 : ℕ) : ℝ) * (bakerA D : ℝ) * 𝒞 q := by
    have h1 : ((bakerKpar n D q : ℕ) : ℝ) / (2 * 2 ^ K) ≤
        ((bakerKpar n D q / 2 ^ (K + 1) + 1 : ℕ) : ℝ) := by
      have h2 : (2 : ℝ) * 2 ^ K = ((2 ^ (K + 1) : ℕ) : ℝ) := by push_cast; ring
      rw [h2]; exact hs
    rw [ha, ← hk, show ((h * q ^ K : ℕ) : ℝ) = (h : ℝ) * (q : ℝ) ^ K by push_cast; ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)) (by linarith)
  refine le_trans (le_of_eq_of_le ?_ core) hZ
  rw [bakerLu, bakerLw, hk, hL, hRh]
  push_cast
  ring

/-! ### Lemma 7: the exponent `bakerL7` against the extrapolation exponent at the last step -/

private theorem param_l7_core (M Dr nr hr Lr kr X lm lk P3 Ln1 kn : ℝ)
    (hD : 1 ≤ Dr) (hDM : Dr ≤ M) (hn0 : 0 ≤ nr) (hnM : nr ≤ M) (hh : 1 ≤ hr) (hL : 1 ≤ Lr)
    (hk : 1 ≤ kr) (hkL : kr ≤ Lr * Ln1) (hlk : 1 ≤ lk) (hP3 : 1 ≤ P3) (hLn1 : 1 ≤ Ln1)
    (hkn : 1 ≤ kn) (_ : 0 ≤ X) (_ : 0 ≤ lm)
    (hX : X ≤ hr * P3 * Ln1) (hlm : lm ≤ hr * P3 * Ln1) :
    Dr * kn * ((nr + 1) * hr + (3 * M + 12) * Lr * hr + 43 * hr * kr + 6 * hr * Lr * lk +
          6 * Lr * X + Lr * lm * (nr * (lk + 1) + M)) + 6 * hr * Lr * lk + 2 ≤
      (8 * M + 75) * Dr * kn * P3 * hr * (Lr * Ln1) * lk := by
  have hM1 : 1 ≤ M := hD.trans hDM
  have hM0 : 0 < M := by linarith
  have hD0 : 0 < Dr := by linarith
  have hh0 : 0 < hr := by linarith
  have hL0 : 0 < Lr := by linarith
  have hk0 : 0 < kr := by linarith
  have hlk0 : 0 < lk := by linarith
  have hP30 : 0 < P3 := by linarith
  have hLn10 : 0 < Ln1 := by linarith
  have hkn0 : 0 < kn := by linarith
  obtain ⟨Ln2, hLn2⟩ : ∃ Ln2, Ln2 = Lr * Ln1 := ⟨_, rfl⟩
  rw [← hLn2] at hkL ⊢
  have hLL : Lr ≤ Ln2 := by rw [hLn2]; exact le_mul_of_one_le_right hL0.le hLn1
  have hLn20 : 0 < Ln2 := by linarith
  obtain ⟨G, hG⟩ : ∃ G, G = hr * Ln2 * lk * P3 := ⟨_, rfl⟩
  have hlkP : 1 ≤ lk * P3 := one_le_mul_of_one_le_of_one_le hlk hP3
  have g0 : hr * Ln2 ≤ G := by
    rw [hG]; linarith [mul_le_mul_of_nonneg_left hlkP (by positivity : 0 ≤ hr * Ln2)]
  have g1 : hr ≤ G := by
    linarith [mul_le_mul_of_nonneg_left (hL.trans hLL) hh0.le]
  have g2 : Lr * hr ≤ G := by
    linarith [mul_le_mul_of_nonneg_left hLL hh0.le]
  have g3 : hr * kr ≤ G := by
    linarith [mul_le_mul_of_nonneg_left hkL hh0.le]
  have g4 : hr * Lr * lk ≤ G := by
    rw [hG]
    linarith [mul_le_mul_of_nonneg_left hLL (by positivity : 0 ≤ hr * lk),
      mul_le_mul_of_nonneg_left hP3 (by positivity : 0 ≤ hr * Ln2 * lk)]
  have g5 : hr * P3 * Ln2 ≤ G := by
    rw [hG]; linarith [mul_le_mul_of_nonneg_left hlk (by positivity : 0 ≤ hr * P3 * Ln2)]
  have g6 : Lr * X ≤ hr * P3 * Ln2 := by
    rw [hLn2]; linarith [mul_le_mul_of_nonneg_left hX hL0.le]
  have g7 : Lr * lm ≤ hr * P3 * Ln2 := by
    rw [hLn2]; linarith [mul_le_mul_of_nonneg_left hlm hL0.le]
  have g8 : nr * (lk + 1) + M ≤ 3 * M * lk := by
    linarith [mul_le_mul_of_nonneg_right hnM hlk0.le, mul_le_mul_of_nonneg_left hlk hM0.le]
  have g9 : Lr * lm * (nr * (lk + 1) + M) ≤ 3 * M * G := by
    have h1 := mul_le_mul g7 g8 (by positivity) (by positivity)
    rw [hG]; linarith
  have hG0 : 0 ≤ G := by linarith
  have b1 : (nr + 1) * hr ≤ 2 * M * G := mul_le_mul (by linarith) g1 hh0.le (by linarith)
  have b2 := mul_le_mul_of_nonneg_left g2 (by linarith : (0 : ℝ) ≤ 3 * M + 12)
  have hB : (nr + 1) * hr + (3 * M + 12) * Lr * hr + 43 * hr * kr + 6 * hr * Lr * lk +
      6 * Lr * X + Lr * lm * (nr * (lk + 1) + M) ≤ (8 * M + 67) * G := by
    linarith
  have h1 := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ Dr * kn)
  have hDk : 1 ≤ Dr * kn := one_le_mul_of_one_le_of_one_le hD hkn
  have h2 := mul_le_mul_of_nonneg_right hDk (by linarith : (0 : ℝ) ≤ 8 * G)
  subst hG
  linarith

-- HOL Light: Baker/param.ml, BAKER_L7_BOUND.
theorem baker_l7_bound (M : ℝ) (D n L k h X7 lmax : ℕ) (lk : ℝ) (_ : 1 ≤ n) (hD : 1 ≤ D)
    (hDM : (D : ℝ) ≤ M) (hnM : (n : ℝ) ≤ M) (hh : 1 ≤ h) (hL : 1 ≤ L) (hk : 1 ≤ k)
    (hkL : (k : ℝ) ≤ (L : ℝ) ^ (n + 2)) (hlk : 1 ≤ lk)
    (hX7 : (X7 : ℝ) ≤ (h : ℝ) * 3 ^ (n + 1) * (L : ℝ) ^ (n + 1))
    (hlmax : (lmax : ℝ) ≤ (h : ℝ) * 3 ^ (n + 1) * (L : ℝ) ^ (n + 1)) :
    bakerL7 M D n L k h X7 lmax lk + 6 * (h : ℝ) * (L : ℝ) * lk + 2 ≤
      (8 * M + 75) * (D : ℝ) * (k : ℝ) ^ n * 3 ^ (n + 1) * (h : ℝ) * (L : ℝ) ^ (n + 2) * lk := by
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkL' : (k : ℝ) ≤ (L : ℝ) * (L : ℝ) ^ (n + 1) := by rw [← pow_succ']; exact hkL
  have core := param_l7_core M D n h L k X7 lmax lk (3 ^ (n + 1)) ((L : ℝ) ^ (n + 1))
    ((k : ℝ) ^ n) hD' hDM (𝒡 n) hnM hh' hL' hk' hkL' hlk
    (one_le_pow₀ (by norm_num)) (one_le_pow₀ hL') (one_le_pow₀ hk') (𝒡 _)
    (𝒡 _) hX7 hlmax
  rw [bakerL7]
  refine le_trans (le_of_eq ?_) (core.trans (le_of_eq ?_)) <;> ring

-- HOL Light: Baker/param.ml, BAKER_J_EXP.
theorem baker_j_exp (n D : ℕ) :
    bakerJ n D + bakerC D * (n + 1) =
      bakerC D * (n + 1) * n + bakerC D * n * (n + 2) + (bakerC D + 2) := by
  rw [bakerJ]; ring

private theorem param_pow6_le (M : ℝ) (D n : ℕ) (hD : 1 ≤ D) (hDM : (D : ℝ) ≤ M) :
    (D : ℝ) * 3 ^ (n + 1) * 2 ^ (n + 2) * (D : ℝ) ^ (n + 2) ≤ (6 * M) ^ (n + 3) := by
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hM1 : 1 ≤ M := hD'.trans hDM
  have hM0 : 0 ≤ M := by linarith
  have h3 : (3 : ℝ) ^ (n + 1) ≤ 3 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hDn : (D : ℝ) ^ (n + 2) ≤ M ^ (n + 2) := pow_le_pow_left₀ (by linarith) hDM _
  have e : (6 * M) ^ (n + 3) = 6 * M * (3 ^ (n + 2) * 2 ^ (n + 2) * M ^ (n + 2)) := by
    rw [pow_succ, show (6 : ℝ) * M = 3 * 2 * M by ring, mul_pow, mul_pow]; ring
  rw [e]
  have h1 : (D : ℝ) * 3 ^ (n + 1) ≤ M * 3 ^ (n + 2) := mul_le_mul hDM h3 (by positivity) hM0
  have h2 : (D : ℝ) * 3 ^ (n + 1) * 2 ^ (n + 2) ≤ M * 3 ^ (n + 2) * 2 ^ (n + 2) :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  have h4 : (D : ℝ) * 3 ^ (n + 1) * 2 ^ (n + 2) * (D : ℝ) ^ (n + 2) ≤
      M * 3 ^ (n + 2) * 2 ^ (n + 2) * M ^ (n + 2) :=
    mul_le_mul h2 hDn (by positivity) (by positivity)
  have h5 : 0 ≤ M * 3 ^ (n + 2) * 2 ^ (n + 2) * M ^ (n + 2) := by positivity
  linarith

-- HOL Light: Baker/param.ml, BAKER_KL_LE.
theorem baker_kl_le (n D q : ℕ) (hn : 1 ≤ n) (hD : 1 ≤ D) (hq : 1 ≤ q) :
    (bakerKpar n D q : ℝ) ≤ (bakerLpar n D q : ℝ) ^ (n + 2) := by
  have h1 : bakerKpar n D q ≤ bakerLpar n D q ^ (n + 2) := by
    rw [bakerKpar, bakerLpar]
    have h2 : n + 1 ≤ n * (n + 2) := by nlinarith
    calc q ^ (bakerC D * (n + 1)) ≤ q ^ (bakerC D * n * (n + 2)) := 𝓐 hq (by rw [mul_assoc]; exact 𝒦 _ h2)
      _ = (q ^ (bakerC D * n)) ^ (n + 2) := pow_mul _ _ _
      _ ≤ (2 * D * q ^ (bakerC D * n)) ^ (n + 2) := 𝓊 (𝓘 _ (by omega)) _
  exact_mod_cast h1

-- HOL Light: Baker/param.ml, BAKER_X7_LE.
theorem baker_x7_le (h L n : ℕ) (hL : 1 ≤ L) :
    ((h * (L + 2) ^ (n + 1) : ℕ) : ℝ) ≤ (h : ℝ) * 3 ^ (n + 1) * (L : ℝ) ^ (n + 1) := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h1 : ((L : ℝ) + 2) ^ (n + 1) ≤ (3 * (L : ℝ)) ^ (n + 1) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  rw [mul_pow] at h1
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h1 (𝒡 h : (0 : ℝ) ≤ h)]

-- HOL Light: Baker/param.ml, BAKER_LMAX_LE.
theorem baker_lmax_le (h L n : ℕ) (hL : 1 ≤ L) :
    ((h * (L + 2) * (L + 1) ^ n : ℕ) : ℝ) ≤ (h : ℝ) * 3 ^ (n + 1) * (L : ℝ) ^ (n + 1) := by
  have h1 : h * (L + 2) * (L + 1) ^ n ≤ h * (L + 2) ^ (n + 1) :=
    calc h * (L + 2) * (L + 1) ^ n ≤ h * (L + 2) * (L + 2) ^ n := 𝒦 _ (𝓊 (by omega) _)
      _ = h * (L + 2) ^ (n + 1) := by ring
  exact le_trans (by exact_mod_cast h1) (baker_x7_le h L n hL)

-- HOL Light: Baker/param.ml, BAKER_LW_POS.
theorem baker_lw_pos (M : ℝ) (D L k h R : ℕ) (hM : 0 ≤ M) (hh : 1 ≤ h) :
    0 ≤ bakerLw M D L k h R := by
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hR0 : (0 : ℝ) ≤ R := 𝒡 R
  have hlog : 0 ≤ 𝒞 (((R : ℝ) + (h : ℝ)) / (h : ℝ)) := 𝒼 (by rw [le_div_iff₀ hh0]; linarith)
  rw [bakerLw]
  positivity

private theorem param_l7_power_core (M κ W Tj C ar hr l A B s Kq P : ℝ) (_ : 0 ≤ M)
    (_ : 0 ≤ κ) (_ : 0 ≤ W) (hT : 0 < Tj) (hh : 0 ≤ hr) (hl : 0 ≤ l) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hP : 0 ≤ P) (har : 0 ≤ ar)
    (hmain : (8 * M + 75) * κ * W * (2 * Tj) ≤ C * ar) (hPK : P * Kq = A * B * C)
    (hKs : Kq ≤ s * Tj) :
    (8 * M + 75) * κ * W * (hr * l * A * B) ≤ hr * P * s * ar * l / 2 := by
  have h1 := mul_le_mul_of_nonneg_right hmain (by positivity : 0 ≤ hr * l * A * B)
  have h2 := mul_le_mul_of_nonneg_left hKs (by positivity : 0 ≤ hr * l * ar * P)
  have h4 : C * ar * (hr * l * A * B) = hr * l * ar * P * Kq := by
    rw [show C * ar * (hr * l * A * B) = hr * l * ar * (A * B * C) by ring, ← hPK]; ring
  have h3 : (2 * ((8 * M + 75) * κ * W * (hr * l * A * B))) * Tj ≤ (hr * P * s * ar * l) * Tj := by
    linarith
  have h5 := le_of_mul_le_mul_right h3 hT
  linarith

-- HOL Light: Baker/param.ml, BAKER_L7_POWER_NUM.
theorem baker_l7_power_num (M : ℝ) (D n q h : ℕ) (_ : 1 ≤ n) (hD : 1 ≤ D) (hDM : (D : ℝ) ≤ M)
    (_ : 1 ≤ h) (hq : 4 ≤ q) (hlq : 1 ≤ 𝒞 q)
    (hq2 : ((bakerC D * (n + 1) : ℕ) : ℝ) * (8 * M + 75) * (6 * M) ^ (n + 3) *
      2 ^ (bakerJ n D + 1) ≤ (q : ℝ)) :
    (8 * M + 75) * (D : ℝ) * (bakerKpar n D q : ℝ) ^ n * 3 ^ (n + 1) * (h : ℝ) *
        (bakerLpar n D q : ℝ) ^ (n + 2) * (((bakerC D * (n + 1) : ℕ) : ℝ) * 𝒞 q) ≤
      ((h * q ^ bakerJ n D : ℕ) : ℝ) * ((bakerKpar n D q / 2 ^ bakerJ n D + 1 : ℕ) : ℝ) *
        (bakerA D : ℝ) * 𝒞 q / 2 := by
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hM1 : 1 ≤ M := hD'.trans hDM
  have hM0 : 0 ≤ M := by linarith
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hq0 : (0 : ℝ) < q := by linarith
  have hκ0 : (0 : ℝ) ≤ ((bakerC D * (n + 1) : ℕ) : ℝ) := 𝒡 _
  have hW := param_pow6_le M D n hD hDM
  have hT : (0 : ℝ) < 2 ^ bakerJ n D := by positivity
  have ha1 : (1 : ℝ) ≤ (bakerA D : ℝ) := by
    exact_mod_cast (by rw [bakerA]; omega : 1 ≤ bakerA D)
  have hC : (q : ℝ) ≤ (q : ℝ) ^ (bakerC D + 2) := le_self_pow₀ hq' (by omega)
  have hmain : (8 * M + 75) * ((bakerC D * (n + 1) : ℕ) : ℝ) *
      ((D : ℝ) * 3 ^ (n + 1) * 2 ^ (n + 2) * (D : ℝ) ^ (n + 2)) * (2 * 2 ^ bakerJ n D) ≤
      (q : ℝ) ^ (bakerC D + 2) * (bakerA D : ℝ) := by
    have h1 : (8 * M + 75) * ((bakerC D * (n + 1) : ℕ) : ℝ) * (2 * 2 ^ bakerJ n D) *
        ((D : ℝ) * 3 ^ (n + 1) * 2 ^ (n + 2) * (D : ℝ) ^ (n + 2)) ≤
        (8 * M + 75) * ((bakerC D * (n + 1) : ℕ) : ℝ) * (2 * 2 ^ bakerJ n D) *
          (6 * M) ^ (n + 3) := mul_le_mul_of_nonneg_left hW (by positivity)
    have h2 : (q : ℝ) ^ (bakerC D + 2) * 1 ≤ (q : ℝ) ^ (bakerC D + 2) * (bakerA D : ℝ) :=
      mul_le_mul_of_nonneg_left ha1 (by positivity)
    rw [pow_succ 2 (bakerJ n D)] at hq2
    linarith
  have hPK : (q : ℝ) ^ bakerJ n D * (q : ℝ) ^ (bakerC D * (n + 1)) =
      (q : ℝ) ^ (bakerC D * (n + 1) * n) * (q : ℝ) ^ (bakerC D * n * (n + 2)) *
        (q : ℝ) ^ (bakerC D + 2) := by
    rw [← pow_add, ← pow_add, ← pow_add, baker_j_exp]
  have hk : (bakerKpar n D q : ℝ) = (q : ℝ) ^ (bakerC D * (n + 1)) := by
    rw [bakerKpar]; exact 𝓽 q _
  have hKs : (q : ℝ) ^ (bakerC D * (n + 1)) ≤
      ((bakerKpar n D q / 2 ^ bakerJ n D + 1 : ℕ) : ℝ) * 2 ^ bakerJ n D := by
    have h1 := param_div_suc_le (bakerKpar n D q) (2 ^ bakerJ n D) (by positivity)
    have h2 : ((2 ^ bakerJ n D : ℕ) : ℝ) = 2 ^ bakerJ n D := by simp
    rw [h2, div_le_iff₀ hT] at h1
    rw [← hk]; exact h1
  have core := param_l7_power_core M ((bakerC D * (n + 1) : ℕ) : ℝ)
    ((D : ℝ) * 3 ^ (n + 1) * 2 ^ (n + 2) * (D : ℝ) ^ (n + 2)) (2 ^ bakerJ n D)
    ((q : ℝ) ^ (bakerC D + 2)) (bakerA D) h (𝒞 q) ((q : ℝ) ^ (bakerC D * (n + 1) * n))
    ((q : ℝ) ^ (bakerC D * n * (n + 2))) ((bakerKpar n D q / 2 ^ bakerJ n D + 1 : ℕ) : ℝ)
    ((q : ℝ) ^ (bakerC D * (n + 1))) ((q : ℝ) ^ bakerJ n D) hM0 hκ0 (by positivity) hT
    (by positivity) (by linarith) (by positivity) (by positivity) (by positivity) (by positivity)
    hmain hPK hKs
  rw [hk, baker_lpar_real]
  refine le_trans (le_of_eq ?_) (core.trans (le_of_eq ?_))
  · ring
  · push_cast; ring

-- HOL Light: Baker/param.ml, BAKER_LEMMA7_NUM.
theorem baker_lemma7_num (M : ℝ) (D n q h : ℕ) (hn : 1 ≤ n) (hD : 1 ≤ D) (hDM : (D : ℝ) ≤ M)
    (hnM : (n : ℝ) ≤ M) (hh : 1 ≤ h) (hq : 4 ≤ q) (hlq : 112 ≤ 𝒞 q)
    (hq1 : 2176 * M ^ 3 * 2 ^ bakerJ n D ≤ (q : ℝ))
    (hq2 : ((bakerC D * (n + 1) : ℕ) : ℝ) * (8 * M + 75) * (6 * M) ^ (n + 3) *
      2 ^ (bakerJ n D + 1) ≤ (q : ℝ)) :
    bakerLu M (bakerLpar n D q) (bakerKpar n D q) h
          (4 * q ^ bakerA D * (h * q ^ bakerJ n D) + 1) + 1 +
        (bakerL7 M D n (bakerLpar n D q) (bakerKpar n D q) h
            (h * (bakerLpar n D q + 2) ^ (n + 1))
            (h * (bakerLpar n D q + 2) * (bakerLpar n D q + 1) ^ n)
            (((bakerC D * (n + 1) : ℕ) : ℝ) * 𝒞 q) +
          6 * (h : ℝ) * (bakerLpar n D q : ℝ) * (((bakerC D * (n + 1) : ℕ) : ℝ) * 𝒞 q) +
          2) ≤
      ((h * q ^ bakerJ n D : ℕ) : ℝ) * ((bakerKpar n D q / 2 ^ bakerJ n D + 1 : ℕ) : ℝ) *
        (bakerA D : ℝ) * 𝒞 q := by
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hM1 : 1 ≤ M := hD'.trans hDM
  have hM0 : 0 ≤ M := by linarith
  have hq1' : 1 ≤ q := by omega
  have hq' : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have hl0 : 0 ≤ 𝒞 q := by linarith
  obtain ⟨hL1, hk1⟩ := baker_par_pos n D q hD hq1'
  have hκ1 : (1 : ℝ) ≤ ((bakerC D * (n + 1) : ℕ) : ℝ) := by
    exact_mod_cast (by rw [bakerC]; exact 𝓍 (by omega) (by omega) :
      1 ≤ bakerC D * (n + 1))
  have hlk1 : 1 ≤ ((bakerC D * (n + 1) : ℕ) : ℝ) * 𝒞 q :=
    one_le_mul_of_one_le_of_one_le hκ1 (by linarith)
  have hl7 := baker_l7_bound M D n (bakerLpar n D q) (bakerKpar n D q) h
    (h * (bakerLpar n D q + 2) ^ (n + 1))
    (h * (bakerLpar n D q + 2) * (bakerLpar n D q + 1) ^ n)
    (((bakerC D * (n + 1) : ℕ) : ℝ) * 𝒞 q) hn hD hDM hnM hh hL1 hk1
    (baker_kl_le n D q hn hD hq1') hlk1 (baker_x7_le h _ n hL1) (baker_lmax_le h _ n hL1)
  have hpow := baker_l7_power_num M D n q h hn hD hDM hh hq (by linarith) hq2
  obtain ⟨J', hJ'⟩ : ∃ J', bakerJ n D = J' + 1 := ⟨bakerJ n D - 1, by rw [bakerJ]; omega⟩
  have hbig : 2176 * M ^ 3 * 2 ^ J' ≤ (q : ℝ) := by
    rw [hJ', pow_succ 2 J'] at hq1
    linarith [mul_nonneg (pow_nonneg hM0 3) (by positivity : (0 : ℝ) ≤ 2 ^ J')]
  have hstep := baker_step_num M D n q h J' hn hD hDM hh hq hlq hbig
  have hlw := baker_lw_pos M D (bakerLpar n D q) (bakerKpar n D q) h (h * q ^ (J' + 1)) hM0 hh
  rw [hJ'] at hpow ⊢
  have hRJ : ((h * q ^ (J' + 1) : ℕ) : ℝ) = (q : ℝ) * ((h * q ^ J' : ℕ) : ℝ) := by
    push_cast; ring
  rw [hRJ] at hpow ⊢
  have hYX0 : 0 ≤ ((h * q ^ J' : ℕ) : ℝ) * ((bakerKpar n D q / 2 ^ (J' + 1) + 1 : ℕ) : ℝ) *
      (bakerA D : ℝ) * 𝒞 q := by positivity
  have hq4 := mul_le_mul_of_nonneg_right hq' hYX0
  linarith

/-! ### Exponential bounds for the error terms of the extrapolation -/

private theorem param_two_le_exp_one : (2 : ℝ) ≤ 𝒝 1 := by
  linarith [𝓑 (1 : ℝ)]

private theorem param_exp_neg_one_le : 𝒝 (-1) ≤ 1 / 2 := by
  rw [𝓦, one_div]
  exact inv_anti₀ (by norm_num) param_two_le_exp_one

private theorem param_exp_neg_three_le : 𝒝 (-3) ≤ 1 / 16 := by
  have h1 : (16 : ℝ) ≤ 𝒝 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, 𝒪]
    calc (16 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ 𝒝 1 ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Ħ]) 3
  rw [𝓦, one_div]
  exact inv_anti₀ (by norm_num) h1

private theorem param_exp_neg_two_lt : 𝒝 (-2) < 1 / 3 := by
  have h1 : (3 : ℝ) < 𝒝 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, 𝒪]
    calc (3 : ℝ) < 2 ^ 2 := by norm_num
      _ ≤ 𝒝 1 ^ 2 := pow_le_pow_left₀ (by norm_num) param_two_le_exp_one 2
  rw [𝓦, one_div]
  exact inv_strictAnti₀ (by norm_num) h1

private theorem param_nat_le_exp (x : ℕ) : (x : ℝ) ≤ 𝒝 x := by
  linarith [𝓑 (x : ℝ)]

private theorem param_two_pow_le_exp (s : ℕ) : (2 : ℝ) ^ s ≤ 𝒝 s := by
  rw [← mul_one (s : ℝ), 𝒪]
  exact pow_le_pow_left₀ (by norm_num) param_two_le_exp_one s

private theorem param_num_mul_16_pow_le_exp (y : ℕ) :
    (y : ℝ) * 16 ^ y ≤ 𝒝 (5 * (y : ℝ)) := by
  have h16 : (16 : ℝ) ≤ 𝒝 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, 𝒪]
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ 𝒝 1 ^ 4 := pow_le_pow_left₀ (by norm_num) param_two_le_exp_one 4
  have h1 : (16 : ℝ) ^ y ≤ 𝒝 ((y : ℝ) * 4) := by
    rw [𝒪]; exact pow_le_pow_left₀ (by norm_num) h16 y
  calc (y : ℝ) * 16 ^ y ≤ 𝒝 y * 𝒝 ((y : ℝ) * 4) :=
        mul_le_mul (param_nat_le_exp y) h1 (by positivity) (𝒲 _).le
    _ = 𝒝 (5 * (y : ℝ)) := by rw [← 𝒧]; congr 1; ring

private theorem param_term2_exp_le (x y s n : ℕ) :
    2 * (x : ℝ) * 2 ^ s * 𝒝 n * ((y : ℝ) * 16 ^ y) ^ (s + 1) ≤ 𝒝 (1 + (x : ℝ) + (s : ℝ) + (n : ℝ) + 5 * (y : ℝ) * ((s : ℝ) + 1)) := by
  have h5 : ((y : ℝ) * 16 ^ y) ^ (s + 1) ≤ 𝒝 (5 * (y : ℝ)) ^ (s + 1) :=
    pow_le_pow_left₀ (by positivity) (param_num_mul_16_pow_le_exp y) _
  calc 2 * (x : ℝ) * 2 ^ s * 𝒝 n * ((y : ℝ) * 16 ^ y) ^ (s + 1)
      ≤ 𝒝 1 * 𝒝 x * 𝒝 s * 𝒝 n * 𝒝 (5 * (y : ℝ)) ^ (s + 1) :=
        mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul param_two_le_exp_one (param_nat_le_exp x)
          (by positivity) (by positivity)) (param_two_pow_le_exp s) (by positivity)
          (by positivity)) le_rfl (by positivity) (by positivity)) h5 (by positivity)
          (by positivity)
    _ = 𝒝 (1 + (x : ℝ) + (s : ℝ) + (n : ℝ) + 5 * (y : ℝ) * ((s : ℝ) + 1)) := by
        rw [← 𝒪, ← 𝒧, ← 𝒧, ← 𝒧, ← 𝒧]
        congr 1; push_cast; ring

private theorem param_term12_exp_le (k x s n : ℕ) :
    2 * (k : ℝ) * (x : ℝ) * (2 * (k : ℝ)) ^ s * 𝒝 n * ((x : ℝ) * 16 ^ x) ^ (s + 1) ≤ 𝒝 (1 + (k : ℝ) + (x : ℝ) + (s : ℝ) * (1 + (k : ℝ)) + (n : ℝ) +
        5 * (x : ℝ) * ((s : ℝ) + 1)) := by
  have h2k : 2 * (k : ℝ) ≤ 𝒝 (1 + (k : ℝ)) := by
    rw [𝒧]
    exact mul_le_mul param_two_le_exp_one (param_nat_le_exp k) (by positivity) (by positivity)
  have h5 : ((x : ℝ) * 16 ^ x) ^ (s + 1) ≤ 𝒝 (5 * (x : ℝ)) ^ (s + 1) :=
    pow_le_pow_left₀ (by positivity) (param_num_mul_16_pow_le_exp x) _
  have h2ks : (2 * (k : ℝ)) ^ s ≤ 𝒝 (1 + (k : ℝ)) ^ s :=
    pow_le_pow_left₀ (by positivity) h2k s
  calc 2 * (k : ℝ) * (x : ℝ) * (2 * (k : ℝ)) ^ s * 𝒝 n * ((x : ℝ) * 16 ^ x) ^ (s + 1)
      ≤ 𝒝 (1 + (k : ℝ)) * 𝒝 x * 𝒝 (1 + (k : ℝ)) ^ s * 𝒝 n * 𝒝 (5 * (x : ℝ)) ^ (s + 1) :=
        mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul h2k (param_nat_le_exp x)
          (by positivity) (by positivity)) h2ks (by positivity)
          (by positivity)) le_rfl (by positivity) (by positivity)) h5 (by positivity)
          (by positivity)
    _ = 𝒝 (1 + (k : ℝ) + (x : ℝ) + (s : ℝ) * (1 + (k : ℝ)) + (n : ℝ) +
          5 * (x : ℝ) * ((s : ℝ) + 1)) := by
        rw [← 𝒪, ← 𝒪, ← 𝒧, ← 𝒧,
          ← 𝒧, ← 𝒧]
        congr 1; push_cast; ring

/-! ### The simple conditions -/

-- HOL Light: Baker/param.ml, BAKER_L_LE_K.
theorem baker_l_le_k (n D q : ℕ) (_ : 1 ≤ q) (h2 : 2 * D ≤ q) :
    bakerLpar n D q ≤ bakerKpar n D q := by
  have hc : bakerC D ≠ 0 := by have := baker_c_pos D; omega
  rw [bakerLpar, bakerKpar, show bakerC D * (n + 1) = bakerC D + bakerC D * n by ring, pow_add]
  exact 𝒺 _ (h2.trans (𝕓 hc q))

-- HOL Light: Baker/param.ml, BAKER_SIEGEL_NUM.
theorem baker_siegel_num (n D q : ℕ) (_ : 1 ≤ n) (hD : 1 ≤ D) (hq : 1 ≤ q) :
    2 * D * (bakerKpar n D q + 1) ^ n ≤ (bakerLpar n D q + 1) * (bakerLpar n D q + 1) ^ n := by
  obtain ⟨-, hk1⟩ := baker_par_pos n D q hD hq
  have h1 : (bakerKpar n D q + 1) ^ n ≤ (2 * bakerKpar n D q) ^ n := 𝓊 (by omega) _
  have h2 : D ≤ D ^ (n + 1) := 𝕓 (by omega) D
  calc 2 * D * (bakerKpar n D q + 1) ^ n ≤ 2 * D * (2 * bakerKpar n D q) ^ n := 𝒦 _ h1
    _ = 2 ^ (n + 1) * q ^ (bakerC D * n * (n + 1)) * D := by rw [bakerKpar]; ring
    _ ≤ 2 ^ (n + 1) * q ^ (bakerC D * n * (n + 1)) * D ^ (n + 1) := 𝒦 _ h2
    _ = bakerLpar n D q * bakerLpar n D q ^ n := by rw [bakerLpar]; ring
    _ ≤ (bakerLpar n D q + 1) * (bakerLpar n D q + 1) ^ n :=
        Nat.mul_le_mul (by omega) (𝓊 (by omega) _)

-- HOL Light: Baker/param.ml, BAKER_LLAM_LT.
theorem baker_llam_lt (n D q : ℕ) (Lam : ℝ) (hq : 1 ≤ q) (_ : 0 ≤ Lam)
    (h : 2 * (D : ℝ) * Lam ≤ (q : ℝ)) :
    (bakerLpar n D q : ℝ) * Lam < 2 * Real.pi * (bakerKpar n D q : ℝ) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hB : (0 : ℝ) < (q : ℝ) ^ (bakerC D * n) := pow_pos (by linarith) _
  have hc : bakerC D ≠ 0 := by have := baker_c_pos D; omega
  have hqc : (q : ℝ) ≤ (q : ℝ) ^ bakerC D := le_self_pow₀ hq' hc
  have hk : (bakerKpar n D q : ℝ) = (q : ℝ) ^ bakerC D * (q : ℝ) ^ (bakerC D * n) := by
    rw [bakerKpar]; push_cast; ring
  rw [baker_lpar_real, hk]
  have h1 := mul_le_mul_of_nonneg_right (h.trans hqc) hB.le
  have h2 : (0 : ℝ) < (q : ℝ) ^ bakerC D * (q : ℝ) ^ (bakerC D * n) :=
    mul_pos (pow_pos (by linarith) _) hB
  nlinarith [mul_le_mul_of_nonneg_right Ě h2.le]

-- HOL Light: Baker/param.ml, BAKER_X7_LE_R.
theorem baker_x7_le_r (n D q h : ℕ) (_ : 1 ≤ n) (hD : 1 ≤ D) (hq : 6 * D ≤ q) :
    h * (bakerLpar n D q + 2) ^ (n + 1) ≤ h * q ^ bakerJ n D := by
  have hq1 : 1 ≤ q := by omega
  apply 𝒦
  have hx : 0 < q ^ (bakerC D * n) := pow_pos (show 0 < q from hq1) _
  have h1 : bakerLpar n D q + 2 ≤ q ^ (bakerC D * n + 1) := by
    rw [bakerLpar, pow_succ]
    have h2 : 1 ≤ D * q ^ (bakerC D * n) := 𝓍 hD hx
    calc 2 * D * q ^ (bakerC D * n) + 2 ≤ 6 * D * q ^ (bakerC D * n) := by nlinarith
      _ ≤ q ^ (bakerC D * n) * q := by rw [mul_comm]; exact 𝒦 _ hq
  have hexp : (bakerC D * n + 1) * (n + 1) ≤ bakerJ n D := by
    rw [bakerJ]
    have hc := baker_c_pos D
    generalize bakerC D = c at hc ⊢
    nlinarith [𝒺 n hc, 𝓌 (c * n * n), 𝓌 (c * n)]
  calc (bakerLpar n D q + 2) ^ (n + 1) ≤ (q ^ (bakerC D * n + 1)) ^ (n + 1) := 𝓊 h1 _
    _ = q ^ ((bakerC D * n + 1) * (n + 1)) := (pow_mul _ _ _).symm
    _ ≤ q ^ bakerJ n D := 𝓐 hq1 hexp

-- HOL Light: Baker/param.ml, BAKER_S_HALF.
theorem baker_s_half (k K : ℕ) : 2 * (k / 2 ^ (K + 1)) ≤ k / 2 ^ K := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul]
  exact Nat.mul_div_le _ 2

-- HOL Light: Baker/param.ml, BAKER_ZBOUND.
theorem baker_zbound (D n q h K m : ℕ) (_ : 1 ≤ D) (hq : 8 * D + 8 ≤ q)
    (hK : K ≤ bakerJ n D) :
    ((h * q ^ K : ℕ) : ℝ) * ((bakerKpar n D q / 2 ^ m + 1 : ℕ) : ℝ) * (bakerA D : ℝ) * 𝒞 q ≤
      (h : ℝ) * (q : ℝ) ^ (bakerC D * (n + 1) + bakerJ n D + 3) := by
  have hq1 : 1 ≤ q := by omega
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast (by omega : 2 ≤ q)
  have hh0 : (0 : ℝ) ≤ h := 𝒡 h
  have hqJ : (0 : ℝ) < (q : ℝ) ^ bakerJ n D := pow_pos (by linarith) _
  have hqk : (0 : ℝ) < (q : ℝ) ^ (bakerC D * (n + 1)) := pow_pos (by linarith) _
  have h1 : ((h * q ^ K : ℕ) : ℝ) ≤ (h : ℝ) * (q : ℝ) ^ bakerJ n D := by
    push_cast
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hK) hh0
  have hk1 : 1 ≤ bakerKpar n D q := (baker_par_pos n D q ‹_› hq1).2
  have h2 : ((bakerKpar n D q / 2 ^ m + 1 : ℕ) : ℝ) ≤ 2 * (q : ℝ) ^ (bakerC D * (n + 1)) := by
    have h3 : bakerKpar n D q / 2 ^ m + 1 ≤ 2 * bakerKpar n D q := by
      have := 𝔁 (bakerKpar n D q) (2 ^ m); omega
    calc ((bakerKpar n D q / 2 ^ m + 1 : ℕ) : ℝ) ≤ ((2 * bakerKpar n D q : ℕ) : ℝ) := by
          exact_mod_cast h3
      _ = 2 * (q : ℝ) ^ (bakerC D * (n + 1)) := by rw [bakerKpar]; push_cast; ring
  have h3 : (bakerA D : ℝ) ≤ q := by exact_mod_cast (by rw [bakerA]; exact hq : bakerA D ≤ q)
  have h4 : 𝒞 q ≤ q := log_le_self _ (by linarith)
  have hl0 : 0 ≤ 𝒞 q := 𝒼 (by linarith)
  calc ((h * q ^ K : ℕ) : ℝ) * ((bakerKpar n D q / 2 ^ m + 1 : ℕ) : ℝ) * (bakerA D : ℝ) * 𝒞 q
      ≤ (h : ℝ) * (q : ℝ) ^ bakerJ n D * (2 * (q : ℝ) ^ (bakerC D * (n + 1))) * q * q :=
        mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
          (by positivity) (by positivity)) h4 hl0 (by positivity)
    _ ≤ (h : ℝ) * (q : ℝ) ^ bakerJ n D * ((q : ℝ) * (q : ℝ) ^ (bakerC D * (n + 1))) * q * q := by
        have h5 : 2 * (q : ℝ) ^ (bakerC D * (n + 1)) ≤ (q : ℝ) * (q : ℝ) ^ (bakerC D * (n + 1)) :=
          mul_le_mul_of_nonneg_right hq' hqk.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h5 (by positivity)) (by linarith)) (by linarith)
    _ = (h : ℝ) * (q : ℝ) ^ (bakerC D * (n + 1) + bakerJ n D + 3) := by ring

/-! ### The exponent `e1` of `eps` and the unit `U = h q ^ (c (n + 1) + J + 3)` -/

private theorem param_inv_pow_exp (q a m : ℕ) (hq : 1 ≤ q) :
    (((q : ℝ) ^ a)⁻¹) ^ m = 𝒝 (-((m : ℝ) * (a : ℝ) * 𝒞 q)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : (q : ℝ) ^ a = 𝒝 ((a : ℝ) * 𝒞 q) := by
    rw [𝒪, 𝒾 hq0]
  rw [h1, ← 𝓦, ← 𝒪]
  congr 1; ring

private theorem param_ratio (q a R : ℕ) (hR : 1 ≤ R) (hq : 1 ≤ q) :
    4 * (R : ℝ) / ((4 * q ^ a * R : ℕ) : ℝ) = ((q : ℝ) ^ a)⁻¹ := by
  have hR' : (R : ℝ) ≠ 0 := 𝒭.2 (by omega)
  have hq' : (q : ℝ) ≠ 0 := 𝒭.2 (by omega)
  have hqa : (q : ℝ) ^ a ≠ 0 := pow_ne_zero _ hq'
  push_cast
  rw [inv_eq_one_div, div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hqa) hR') hqa]
  ring

private theorem param_kpow_le (k h L : ℕ) (hk : 1 ≤ k) (hL : 1 ≤ L) :
    (k : ℝ) ^ (2 * h * (L + 2)) ≤ 𝒝 (6 * (h : ℝ) * (L : ℝ) * 𝒞 k) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hl0 : 0 ≤ 𝒞 k := 𝒼 hk'
  have h1 : (k : ℝ) ^ (2 * h * (L + 2)) = 𝒝 (((2 * h * (L + 2) : ℕ) : ℝ) * 𝒞 k) := by
    rw [𝒪, 𝒾 (by linarith)]
  rw [h1]
  apply 𝒬.2
  apply mul_le_mul_of_nonneg_right _ hl0
  push_cast
  nlinarith [mul_nonneg (𝒡 h : (0 : ℝ) ≤ h) (sub_nonneg.2 hL')]

-- HOL Light: Baker/param.ml, BAKER_KAP_LE_J.
theorem baker_kap_le_j (n D : ℕ) (hn : 1 ≤ n) : bakerC D * (n + 1) ≤ bakerJ n D := by
  rw [bakerJ]
  have h1 : n + 1 ≤ 2 * n * n + 2 * n := by nlinarith
  exact (𝒦 _ h1).trans (𝕐 _ _)

private theorem param_units_core (hr A B C Q : ℝ) (hh : 1 ≤ hr) (hA : 1 ≤ A) (hAB : A ≤ B)
    (hC : 4096 ≤ C) (hQ : 16 ≤ Q) :
    1 ≤ hr * (A * B * C) ∧ 16 * (hr * (A * B * C)) ≤ A * B * C * Q * hr ∧
      hr * B ≤ hr * (A * B * C) ∧ A ≤ hr * (A * B * C) ∧
      5 * (hr * B) * (A + 1) ≤ hr * (A * B * C) ∧ 2 * (hr * B) * A ≤ hr * (A * B * C) ∧
      A * (1 + A) ≤ hr * (A * B * C) := by
  have hB : 1 ≤ B := hA.trans hAB
  have hhB : 1 ≤ hr * B := one_le_mul_of_one_le_of_one_le hh hB
  have hW1 : 1 ≤ hr * B * A := one_le_mul_of_one_le_of_one_le hhB hA
  have hWC := mul_le_mul_of_nonneg_left hC (by linarith : (0 : ℝ) ≤ hr * B * A)
  have hAW := mul_le_mul_of_nonneg_right hhB (by linarith : (0 : ℝ) ≤ A)
  have hBW := mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ hr * B)
  have hAA := mul_le_mul_of_nonneg_left hAB (by linarith : (0 : ℝ) ≤ A)
  have hAB' := mul_le_mul_of_nonneg_right hh (by nlinarith : (0 : ℝ) ≤ A * B)
  have hWCQ := mul_le_mul_of_nonneg_left hQ (by nlinarith : (0 : ℝ) ≤ hr * B * A * C)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

-- HOL Light: Baker/param.ml, BAKER_UNITS.
theorem baker_units (n D q h : ℕ) (hn : 1 ≤ n) (hq : 16 ≤ q) (hh : 1 ≤ h) :
    1 ≤ (h : ℝ) * (q : ℝ) ^ (bakerC D * (n + 1) + bakerJ n D + 3) ∧
      16 * ((h : ℝ) * (q : ℝ) ^ (bakerC D * (n + 1) + bakerJ n D + 3)) ≤
        (q : ℝ) ^ bakerE1 n D * (h : ℝ) ∧
      (∀ K, K ≤ bakerJ n D → ((h * q ^ K : ℕ) : ℝ) ≤
        (h : ℝ) * (q : ℝ) ^ (bakerC D * (n + 1) + bakerJ n D + 3)) ∧
      (bakerKpar n D q : ℝ) ≤ (h : ℝ) * (q : ℝ) ^ (bakerC D * (n + 1) + bakerJ n D + 3) ∧
      5 * ((h * q ^ bakerJ n D : ℕ) : ℝ) * ((bakerKpar n D q : ℝ) + 1) ≤
        (h : ℝ) * (q : ℝ) ^ (bakerC D * (n + 1) + bakerJ n D + 3) ∧
      2 * ((h * q ^ bakerJ n D : ℕ) : ℝ) * (bakerKpar n D q : ℝ) ≤
        (h : ℝ) * (q : ℝ) ^ (bakerC D * (n + 1) + bakerJ n D + 3) ∧
      (bakerKpar n D q : ℝ) * (1 + (bakerKpar n D q : ℝ)) ≤
        (h : ℝ) * (q : ℝ) ^ (bakerC D * (n + 1) + bakerJ n D + 3) := by
  have hκJ := baker_kap_le_j n D hn
  have hq' : (16 : ℝ) ≤ q := by exact_mod_cast hq
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hA : (1 : ℝ) ≤ (q : ℝ) ^ (bakerC D * (n + 1)) := one_le_pow₀ (by linarith)
  have hAB : (q : ℝ) ^ (bakerC D * (n + 1)) ≤ (q : ℝ) ^ bakerJ n D :=
    pow_le_pow_right₀ (by linarith) hκJ
  have hC : (4096 : ℝ) ≤ (q : ℝ) ^ 3 :=
    calc (4096 : ℝ) = 16 ^ 3 := by norm_num
      _ ≤ (q : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hq' 3
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := param_units_core h ((q : ℝ) ^ (bakerC D * (n + 1)))
    ((q : ℝ) ^ bakerJ n D) ((q : ℝ) ^ 3) q hh' hA hAB hC hq'
  have hU : (q : ℝ) ^ (bakerC D * (n + 1) + bakerJ n D + 3) =
      (q : ℝ) ^ (bakerC D * (n + 1)) * (q : ℝ) ^ bakerJ n D * (q : ℝ) ^ 3 := by
    rw [pow_add, pow_add]
  have hE : (q : ℝ) ^ bakerE1 n D =
      (q : ℝ) ^ (bakerC D * (n + 1)) * (q : ℝ) ^ bakerJ n D * (q : ℝ) ^ 3 * q := by
    rw [bakerE1, pow_add, pow_add]; ring
  have hk : (bakerKpar n D q : ℝ) = (q : ℝ) ^ (bakerC D * (n + 1)) := by
    rw [bakerKpar]; exact 𝓽 q _
  have hRJ : ((h * q ^ bakerJ n D : ℕ) : ℝ) = (h : ℝ) * (q : ℝ) ^ bakerJ n D := by push_cast; ring
  rw [hU, hE, hk, hRJ]
  refine ⟨c1, c2, ?_, c4, c5, c6, c7⟩
  intro K hK
  have h1 : ((h * q ^ K : ℕ) : ℝ) ≤ (h : ℝ) * (q : ℝ) ^ bakerJ n D := by
    push_cast
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hK) (by linarith)
  exact h1.trans c3

/-! ### The numeric core -/

private theorem param_step_assemble (ub lu lw Z E vb r : ℝ) (x y s n m : ℕ)
    (hub : ub ≤ 𝒝 lu) (hZ : lu + lw + 3 ≤ Z) (hr : r ^ m = 𝒝 (-Z))
    (hvb : 𝒝 (-lw) / 2 ≤ vb)
    (hE : 1 + (x : ℝ) + (s : ℝ) + (n : ℝ) + 5 * (y : ℝ) * ((s : ℝ) + 1) + lw + 3 ≤ E) :
    2 * ub * r ^ m + 𝒝 (-E) * 2 * (x : ℝ) * 2 ^ s * 𝒝 n *
        ((y : ℝ) * 16 ^ y) ^ (s + 1) ≤ vb / 2 := by
  have hw : 0 < 𝒝 (-lw) := 𝒲 _
  have he3 := param_exp_neg_three_le
  have t1 : 2 * ub * r ^ m ≤ 2 * (𝒝 (-lw) * 𝒝 (-3)) := by
    rw [hr, ← 𝒧]
    have h1 : ub * 𝒝 (-Z) ≤ 𝒝 lu * 𝒝 (-Z) :=
      mul_le_mul_of_nonneg_right hub (𝒲 _).le
    rw [← 𝒧] at h1
    have h2 : 𝒝 (lu + -Z) ≤ 𝒝 (-lw + -3) := 𝒬.2 (by linarith)
    linarith
  have t2 : 𝒝 (-E) * 2 * (x : ℝ) * 2 ^ s * 𝒝 n * ((y : ℝ) * 16 ^ y) ^ (s + 1) ≤ 𝒝 (-lw) * 𝒝 (-3) := by
    have h1 := param_term2_exp_le x y s n
    calc 𝒝 (-E) * 2 * (x : ℝ) * 2 ^ s * 𝒝 n * ((y : ℝ) * 16 ^ y) ^ (s + 1)
        = 𝒝 (-E) * (2 * (x : ℝ) * 2 ^ s * 𝒝 n * ((y : ℝ) * 16 ^ y) ^ (s + 1)) := by
          ring
      _ ≤ 𝒝 (-E) * 𝒝 (1 + (x : ℝ) + (s : ℝ) + (n : ℝ) + 5 * (y : ℝ) * ((s : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left h1 (𝒲 _).le
      _ = 𝒝 (-E + (1 + (x : ℝ) + (s : ℝ) + (n : ℝ) + 5 * (y : ℝ) * ((s : ℝ) + 1))) :=
          (𝒧 _ _).symm
      _ ≤ 𝒝 (-lw + -3) := 𝒬.2 (by linarith)
      _ = 𝒝 (-lw) * 𝒝 (-3) := 𝒧 _ _
  nlinarith [mul_le_mul_of_nonneg_left he3 hw.le]

private theorem param_lem7_assemble (ub lu l7 T6 Z E err liou r kp : ℝ) (kk x s n m : ℕ)
    (hub : ub ≤ 𝒝 lu) (hZ : lu + 1 + (l7 + T6 + 2) ≤ Z)
    (hr : r ^ m = 𝒝 (-Z)) (hkp0 : 0 ≤ kp) (hkp : kp ≤ 𝒝 T6)
    (hE : 1 + (kk : ℝ) + (x : ℝ) + (s : ℝ) * (1 + (kk : ℝ)) + (n : ℝ) +
      5 * (x : ℝ) * ((s : ℝ) + 1) + (l7 + T6 + 2) ≤ E)
    (herr : err ≤ 𝒝 (-E)) (hliou : 𝒝 (-l7) ≤ liou) :
    kp * (2 * ub * r ^ m + 𝒝 (-E) * 2 * (kk : ℝ) * (x : ℝ) * (2 * (kk : ℝ)) ^ s * 𝒝 n * ((x : ℝ) * 16 ^ x) ^ (s + 1) + err) < liou := by
  obtain ⟨T, hT⟩ : ∃ T, T = l7 + T6 + 2 := ⟨_, rfl⟩
  rw [← hT] at hZ hE
  have heT : 0 < 𝒝 (-T) := 𝒲 _
  have t1 : 2 * ub * r ^ m ≤ 𝒝 (-T) := by
    rw [hr]
    have h1 : ub * 𝒝 (-Z) ≤ 𝒝 lu * 𝒝 (-Z) :=
      mul_le_mul_of_nonneg_right hub (𝒲 _).le
    rw [← 𝒧] at h1
    have h2 : 𝒝 (lu + -Z) ≤ 𝒝 (-T + -1) := 𝒬.2 (by linarith)
    have h3 : 𝒝 (-T + -1) = 𝒝 (-T) * 𝒝 (-1) := 𝒧 _ _
    linarith [mul_le_mul_of_nonneg_left param_exp_neg_one_le heT.le]
  have t2 : 𝒝 (-E) * 2 * (kk : ℝ) * (x : ℝ) * (2 * (kk : ℝ)) ^ s * 𝒝 n *
      ((x : ℝ) * 16 ^ x) ^ (s + 1) ≤ 𝒝 (-T) := by
    have h1 := param_term12_exp_le kk x s n
    calc 𝒝 (-E) * 2 * (kk : ℝ) * (x : ℝ) * (2 * (kk : ℝ)) ^ s * 𝒝 n *
          ((x : ℝ) * 16 ^ x) ^ (s + 1)
        = 𝒝 (-E) * (2 * (kk : ℝ) * (x : ℝ) * (2 * (kk : ℝ)) ^ s * 𝒝 n *
            ((x : ℝ) * 16 ^ x) ^ (s + 1)) := by ring
      _ ≤ 𝒝 (-E) * 𝒝 (1 + (kk : ℝ) + (x : ℝ) + (s : ℝ) * (1 + (kk : ℝ)) + (n : ℝ) +
            5 * (x : ℝ) * ((s : ℝ) + 1)) := mul_le_mul_of_nonneg_left h1 (𝒲 _).le
      _ = 𝒝 (-E + (1 + (kk : ℝ) + (x : ℝ) + (s : ℝ) * (1 + (kk : ℝ)) + (n : ℝ) +
            5 * (x : ℝ) * ((s : ℝ) + 1))) := (𝒧 _ _).symm
      _ ≤ 𝒝 (-T) := 𝒬.2 (by linarith)
  have p1 : (0 : ℝ) ≤ (s : ℝ) * (1 + (kk : ℝ)) := by positivity
  have p2 : (0 : ℝ) ≤ 5 * (x : ℝ) * ((s : ℝ) + 1) := by positivity
  have p3 : (0 : ℝ) ≤ (kk : ℝ) := 𝒡 _
  have p4 : (0 : ℝ) ≤ (x : ℝ) := 𝒡 _
  have p5 : (0 : ℝ) ≤ (n : ℝ) := 𝒡 _
  have t3 : err ≤ 𝒝 (-T) := herr.trans (𝒬.2 (by linarith))
  have hsum := add_le_add (add_le_add t1 t2) t3
  refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_left hsum hkp0).trans
    (mul_le_mul_of_nonneg_right hkp (by positivity))) ?_
  have h2 : 𝒝 T6 * 𝒝 (-T) = 𝒝 (-l7) * 𝒝 (-2) := by
    rw [← 𝒧, ← 𝒧]; congr 1; rw [hT]; ring
  have h3 := param_exp_neg_two_lt
  have h4 : 0 < 𝒝 (-l7) := 𝒲 _
  nlinarith [mul_lt_mul_of_pos_left h3 h4]

private theorem param_err_bound (err ub NL d0 U E E' : ℝ) (hub0 : 0 ≤ ub)
    (hd00 : 0 ≤ d0) (herr : NL * d0 ≤ 1 → err ≤ 𝒝 1 * (NL * d0) * ub)
    (hub : ub ≤ 𝒝 U) (hNL : NL ≤ U) (hU1 : 1 ≤ U) (hUE : 16 * U ≤ E)
    (hEE : 16 * E ≤ E') (hd0 : d0 ≤ 𝒝 (-E')) : err ≤ 𝒝 (-E) := by
  have hNLe : NL ≤ 𝒝 U := hNL.trans (by linarith [𝓑 U])
  have hUE' : 𝒝 U ≤ 𝒝 E' := 𝒬.2 (by linarith)
  have h1 : NL * d0 ≤ 𝒝 U * 𝒝 (-E') :=
    mul_le_mul hNLe hd0 hd00 (𝒲 _).le
  have h2 : NL * d0 ≤ 1 := by
    have h : 𝒝 E' * 𝒝 (-E') = 1 := by
      rw [← 𝒧, add_neg_cancel, 𝕘]
    nlinarith [mul_le_mul_of_nonneg_right hUE' (𝒲 (-E')).le]
  have h3 := herr h2
  have h4 : 𝒝 1 * (NL * d0) * ub ≤ 𝒝 1 * (𝒝 U * 𝒝 (-E')) * 𝒝 U :=
    mul_le_mul (mul_le_mul_of_nonneg_left h1 (𝒲 _).le) hub hub0 (by positivity)
  have h5 : 𝒝 1 * (𝒝 U * 𝒝 (-E')) * 𝒝 U = 𝒝 (1 + (U + -E') + U) := by
    rw [𝒧, 𝒧, 𝒧]
  have h6 : 𝒝 (1 + (U + -E') + U) ≤ 𝒝 (-E) := 𝒬.2 (by linarith)
  linarith

/-- HOL Light: Baker/param.ml, BAKER_CORE_NUMERIC. The numeric core of the Baker method: for the
explicit parameters all numeric hypotheses of `baker_core_parametric` hold, so data as in
`baker_core_parametric` with `M` bounding `n`, the degree product, `Lam`, the heights of the
`theta r` and `log (1 / lmin)`, `q` large in terms of `M`, `n`, the degree product, and `h`
bounding `M`, `log k`, `log G`, `log Bb`, `log Gn` and the heights of the extra variables, cannot
have `‖beta 0 + ∑ beta r * lg r - lg n‖ ≤ exp (-(q ^ (e1 + 1) * h))`. -/
theorem baker_core_numeric (n : ℕ) (lg theta : ℕ → ℂ) (V : Finset ℕ)
    (g : ℕ → (ℕ → ℂ) → ℂ) (e : ℕ → ℕ) (G : ℝ) (a : ℕ → ℕ → ℤ) (d : ℕ → ℕ) (H : ℕ → ℝ)
    (beta : ℕ → ℂ) (Bb Lam d0 lmin Gn M : ℝ) (q h : ℕ)
    (hn : 1 ≤ n) (hG : 1 ≤ G) (hV : 𝒜 1 n ⊆ V)
    (htheta : ∀ r ∈ 𝒜 1 n, theta r = 𝒥 (lg r))
    (hg : ∀ j, j ≤ n → intpoly V e G (g j))
    (hgn : g n theta ≠ 0) (hGn : ‖g n theta‖ ≤ Gn) (hGn1 : 1 ≤ Gn)
    (hbeta : ∀ j, j < n → beta j * g n theta = -(g j theta))
    (beta_zero : beta 0 = 0)
    (linear : ∀ r ∈ V, d r = 1)
    (ha : ∀ r ∈ V, 1 ≤ d r ∧ 1 ≤ H r ∧ (∀ j, |(a r j : ℝ)| ≤ H r) ∧ a r (d r) ≠ 0 ∧
      ∑ j ∈ 𝒠 (d r + 1), (a r j : ℂ) * theta r ^ j = 0)
    (hind : ∀ b : ℕ → ℤ,
      (∀ r ∈ 𝒜 1 n, |(b r : ℝ)| ≤ bakerLpar n (∏ r ∈ V, d r) q) →
      ∑ r ∈ 𝒜 1 n, (b r : ℂ) * lg r = 0 → ∀ r ∈ 𝒜 1 n, b r = 0)
    (hBb : 1 ≤ Bb) (hbetaB : ∀ j, j < n → ‖beta j‖ ≤ Bb)
    (hLam : 1 ≤ Lam) (hlgLam : ∀ r ∈ 𝒜 1 n, ‖lg r‖ ≤ Lam)
    (hsumLam : ∑ r ∈ 𝒜 1 n, ‖lg r‖ ≤ Lam)
    (hlmin : 0 < lmin) (hlmin1 : lmin ≤ 1) (hlglmin : ∀ r ∈ 𝒜 1 n, lmin ≤ ‖lg r‖)
    (hnM : (n : ℝ) ≤ M) (hDM : ((∏ r ∈ V, d r : ℕ) : ℝ) ≤ M) (hLamM : Lam ≤ M)
    (hM : ∑ r ∈ 𝒜 1 n, 𝒞 (((d r + 1 : ℕ) : ℝ) * H r ^ 3) ≤ M)
    (hllmin : 𝒞 lmin⁻¹ ≤ M)
    (hlq : 112 ≤ 𝒞 q)
    (hq1 : 2176 * M ^ 3 * 2 ^ bakerJ n (∏ r ∈ V, d r) ≤ (q : ℝ))
    (hq2 : ((bakerC (∏ r ∈ V, d r) * (n + 1) : ℕ) : ℝ) * (8 * M + 75) * (6 * M) ^ (n + 3) *
      2 ^ (bakerJ n (∏ r ∈ V, d r) + 1) ≤ (q : ℝ))
    (hh : 1 ≤ h) (hMh : M ≤ h)
    (hlk : 𝒞 (bakerKpar n (∏ r ∈ V, d r) q) ≤ h)
    (hlG : 𝒞 G ≤ h) (hlBb : 𝒞 Bb ≤ h) (hlGn : 𝒞 Gn ≤ h)
    (hsum : ∑ r ∈ V, (e r : ℝ) * 𝒞 (((d r + 1 : ℕ) : ℝ) * H r ^ 3) ≤ h)
    (hdelta : ‖beta 0 + ∑ r ∈ 𝒜 1 (n - 1), beta r * lg r - lg n‖ ≤ d0)
    (hd0 : d0 ≤ 𝒝 (-((q : ℝ) ^ (bakerE1 n (∏ r ∈ V, d r) + 1) * (h : ℝ)))) : False := by
  have hdr : ∀ r ∈ V, 1 ≤ d r ∧ 1 ≤ H r := fun r hr => ⟨(ha r hr).1, (ha r hr).2.1⟩
  have hD1 : 1 ≤ ∏ r ∈ V, d r := 𝓂 (𝓱 fun r hr => 𝕆 𝕒 (ha r hr).1)
  set D := ∏ r ∈ V, d r with hDdef
  have hD1' : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hM1 : 1 ≤ M := hD1'.trans hDM
  have hM0 : 0 ≤ M := by linarith
  have hJpow : (1 : ℝ) ≤ 2 ^ bakerJ n D := one_le_pow₀ (by norm_num)
  have hM3 : M ≤ M ^ 3 := by
    nlinarith [mul_nonneg hM0 (mul_nonneg (sub_nonneg.2 hM1) (by linarith : (0 : ℝ) ≤ M + 1))]
  have hMM3 : M * M ≤ M ^ 3 := by
    nlinarith [mul_nonneg (mul_nonneg hM0 hM0) (sub_nonneg.2 hM1)]
  have hM3J : M ^ 3 ≤ M ^ 3 * 2 ^ bakerJ n D := le_mul_of_one_le_right (by positivity) hJpow
  have hqr : 16 * (D : ℝ) + 16 ≤ q := by linarith
  have hq16D : 16 * D + 16 ≤ q := by exact_mod_cast hqr
  have hq16 : 16 ≤ q := by omega
  have hq8 : 8 * D + 8 ≤ q := by omega
  have hq6 : 6 * D ≤ q := by omega
  have hq2D : 2 * D ≤ q := by omega
  have hq1' : 1 ≤ q := by omega
  have hq0 : 0 < q := hq1'
  have hq4 : 4 ≤ q := by omega
  have hq16' : (16 : ℝ) ≤ q := by exact_mod_cast hq16
  have hLam2 : 2 * (D : ℝ) * Lam ≤ q := by
    have h1 : (D : ℝ) * Lam ≤ M * M := mul_le_mul hDM hLamM (by linarith) hM0
    linarith
  obtain ⟨hL1, hk1⟩ := baker_par_pos n D q hD1 hq1'
  have hLk := baker_l_le_k n D q hq1' hq2D
  have hcount := baker_siegel_num n D q hn hD1 hq1'
  have hd00 : 0 ≤ d0 := le_trans (norm_nonneg _) hdelta
  have hd01 : d0 ≤ 1 := hd0.trans (𝔹.2 (neg_nonpos.2 (by positivity)))
  obtain ⟨hU1, hUE, hRU, hkU, h5U, h2U, hkkU⟩ := baker_units n D q h hn hq16 hh
  have hlem7num := baker_lemma7_num M D n q h hn hD1 hDM hnM hh hq4 hlq hq1 hq2
  have hstepnum : ∀ K, K < bakerJ n D →
      bakerLu M (bakerLpar n D q) (bakerKpar n D q) h (4 * q ^ bakerA D * (h * q ^ (K + 1)) + 1) +
          bakerLw M D (bakerLpar n D q) (bakerKpar n D q) h (h * q ^ (K + 1)) + 3 ≤
        ((h * q ^ K : ℕ) : ℝ) * ((bakerKpar n D q / 2 ^ (K + 1) + 1 : ℕ) : ℝ) * (bakerA D : ℝ) * 𝒞 q := fun K hK => by
    apply baker_step_num M D n q h K hn hD1 hDM hh hq4 hlq
    have h1 : (2 : ℝ) ^ K ≤ 2 ^ bakerJ n D := pow_le_pow_right₀ (by norm_num) hK.le
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2176 * M ^ 3)
    linarith
  have hlogk : 𝒞 (bakerKpar n D q : ℝ) =
      ((bakerC D * (n + 1) : ℕ) : ℝ) * 𝒞 q := by
    rw [bakerKpar, 𝓽, 𝒻]
  have hlq0 : 0 ≤ 𝒞 q := by linarith
  have hE16 : 16 * ((q : ℝ) ^ bakerE1 n D * (h : ℝ)) ≤
      (q : ℝ) ^ (bakerE1 n D + 1) * (h : ℝ) := by
    have h1 : (q : ℝ) ^ (bakerE1 n D + 1) * (h : ℝ) =
        (q : ℝ) * ((q : ℝ) ^ bakerE1 n D * (h : ℝ)) := by rw [pow_succ]; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right hq16' (by positivity)
  have hhU : (h : ℝ) ≤ (h : ℝ) * (q : ℝ) ^ (bakerC D * (n + 1) + bakerJ n D + 3) := by
    simpa using hRU 0 (𝓌 _)
  have hZU : ∀ K m, K ≤ bakerJ n D →
      ((h * q ^ K : ℕ) : ℝ) * ((bakerKpar n D q / 2 ^ m + 1 : ℕ) : ℝ) * (bakerA D : ℝ) * 𝒞 q ≤
        (h : ℝ) * (q : ℝ) ^ (bakerC D * (n + 1) + bakerJ n D + 3) :=
    fun K m hK => baker_zbound D n q h K m hD1 hq8 hK
  -- abbreviations
  set L := bakerLpar n D q with hLdef
  set k := bakerKpar n D q with hkdef
  set J := bakerJ n D with hJdef
  set U : ℝ := (h : ℝ) * (q : ℝ) ^ (bakerC D * (n + 1) + J + 3) with hUdef
  set E : ℝ := (q : ℝ) ^ bakerE1 n D * (h : ℝ) with hEdef
  set lk : ℝ := ((bakerC D * (n + 1) : ℕ) : ℝ) * 𝒞 q with hlkdef
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hnU : (n : ℝ) ≤ U := by linarith
  obtain ⟨hP1, hlP⟩ := baker_pbound_log_le n h L k V G H e d M hn hh hL1 hLk hV hdr hG hnM hM hlG
    hlk hsum
  set P := bakerPbound n h L k V G H e with hPdef
  have hub0 : ∀ N, 0 < bakerUb n h L k P Bb Lam N := fun N => by
    rw [bakerUb]; exact mul_pos (by linarith) (𝒲 _)
  have hub : ∀ N, bakerUb n h L k P Bb Lam N ≤ 𝒝 (bakerLu M L k h N) := fun N =>
    (ģ _).trans (𝒬.2
      (baker_ub_log_le n h L k P Bb Lam N M hn hh hL1 hLk hP1 hBb hLam hLamM hnM hMh hlk hlBb hlP))
  have hlu0 : ∀ N, 0 ≤ bakerLu M L k h N := fun N => by rw [bakerLu]; positivity
  have hlw0 : ∀ R, 0 ≤ bakerLw M D L k h R := fun R => baker_lw_pos M D L k h R hM0 hh
  have hlk0 : 0 ≤ lk := by rw [hlkdef]; positivity
  have hl70 : 0 ≤ bakerL7 M D n L k h (h * (L + 2) ^ (n + 1)) (h * (L + 2) * (L + 1) ^ n) lk := by
    rw [bakerL7]; positivity
  have hT60 : 0 ≤ 6 * (h : ℝ) * (L : ℝ) * lk := by positivity
  have hZJ := hZU J J le_rfl
  have hRK : ∀ K, h ≤ h * q ^ K := fun K => 𝓒 _ (pow_pos hq0 _)
  have hRK1 : ∀ K, 1 ≤ h * q ^ K := fun K => hh.trans (hRK K)
  have hqa : 0 < 4 * q ^ bakerA D := 𝓍 (by norm_num) (pow_pos hq0 _)
  -- the error term is at most `eps`
  have herrN : ∀ N, N ≤ h * q ^ J + 1 → bakerErr n h L k P Bb Lam d0 N ≤ 𝒝 (-E) := by
    intro N hN
    have hluN : bakerLu M L k h N ≤ U := by
      have hNN : (N : ℝ) ≤ ((4 * q ^ bakerA D * (h * q ^ J) + 1 : ℕ) : ℝ) := by
        exact_mod_cast hN.trans (𝓳 (𝓘 _ hqa) 1)
      have h1 : bakerLu M L k h N ≤ bakerLu M L k h (4 * q ^ bakerA D * (h * q ^ J) + 1) := by
        rw [bakerLu, bakerLu]
        have h2 := mul_le_mul_of_nonneg_left hNN (by positivity : (0 : ℝ) ≤ (M + 4) * (L : ℝ))
        linarith
      linarith
    have hNL : (N : ℝ) * (L : ℝ) ≤ U := by
      have h1 : (N : ℝ) ≤ 2 * ((h * q ^ J : ℕ) : ℝ) := by
        exact_mod_cast (by have := hRK1 J; omega : N ≤ 2 * (h * q ^ J))
      have h2 : (L : ℝ) ≤ k := by exact_mod_cast hLk
      exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans h2U
    exact param_err_bound _ _ ((N : ℝ) * (L : ℝ)) d0 U E _ (hub0 N).le hd00
      (fun h1 => baker_err_le_ub n h L k P Bb Lam d0 N (by linarith) hd00 h1)
      ((hub N).trans (𝒬.2 hluN)) hNL hU1 hUE hE16 hd0
  have herr0 : bakerErr n h L k P Bb Lam d0 (h + 1) ≤ 𝒝 (-E) :=
    herrN _ (𝓳 (hRK J) 1)
  have herr : ∀ K, K < J → bakerErr n h L k P Bb Lam d0 (h * q ^ (K + 1) + 1) ≤ 𝒝 (-E) :=
    fun K hK => herrN _ (𝓳
      (𝒦 _ (𝓐 hq1' hK)) 1)
  have hlwU : ∀ K, K < J → bakerLw M D L k h (h * q ^ (K + 1)) ≤ U := fun K hK => by
    have h1 := hstepnum K hK
    have h2 := hlu0 (4 * q ^ bakerA D * (h * q ^ (K + 1)) + 1)
    have h3 := hZU K (K + 1) hK.le
    linarith
  -- the gap of the dichotomy
  have hvb : ∀ K, K < J → 𝒝 (-(bakerLw M D L k h (h * q ^ (K + 1)))) / 2 ≤
      bakerVb n h L k V G H e d P Bb Lam d0 lmin Gn (h * q ^ (K + 1)) := by
    intro K hK
    have h1 : 𝒝 (-(bakerLw M D L k h (h * q ^ (K + 1)))) ≤
        lmin ^ k * bakerLiou5 n h L k V G H e d P (h * q ^ (K + 1)) /
          (bakerNmax h (h * q ^ (K + 1)) ^ k * Gn ^ k) :=
      baker_liou5_exp_lower n h L k V G H e d P Gn lmin (h * q ^ (K + 1)) M hn hh (hRK _)
        hL1 hLk hV hdr hG hP1 hGn1 hlmin hlmin1 hnM hDM hM hllmin hMh hlG hlk hlGn hsum hlP
    have h2 := herr K hK
    have h3 := hlwU K hK
    have h4 : 𝒝 (-E) ≤ 𝒝 (-(bakerLw M D L k h (h * q ^ (K + 1)))) / 2 := by
      calc 𝒝 (-E) ≤ 𝒝 (-(bakerLw M D L k h (h * q ^ (K + 1))) + -1) :=
            𝒬.2 (by linarith)
        _ = 𝒝 (-(bakerLw M D L k h (h * q ^ (K + 1)))) * 𝒝 (-1) := 𝒧 _ _
        _ ≤ 𝒝 (-(bakerLw M D L k h (h * q ^ (K + 1)))) * (1 / 2) :=
            mul_le_mul_of_nonneg_left param_exp_neg_one_le (𝒲 _).le
        _ = 𝒝 (-(bakerLw M D L k h (h * q ^ (K + 1)))) / 2 := by ring
    rw [bakerVb]
    linarith
  have hvbpos : ∀ K, K < J →
      0 < bakerVb n h L k V G H e d P Bb Lam d0 lmin Gn (h * q ^ (K + 1)) := fun K hK =>
    lt_of_lt_of_le (by positivity) (hvb K hK)
  -- the extrapolation steps
  have hstep : ∀ K, K < J →
      2 * bakerUb n h L k P Bb Lam (4 * q ^ bakerA D * (h * q ^ (K + 1)) + 1) *
          (4 * ((h * q ^ (K + 1) : ℕ) : ℝ) / ((4 * q ^ bakerA D * (h * q ^ (K + 1)) : ℕ) : ℝ)) ^
            (h * q ^ K * (k / 2 ^ (K + 1) + 1)) + 𝒝 (-E) * 2 * ((h * q ^ K : ℕ) : ℝ) * 2 ^ (k / 2 ^ (K + 1)) * 𝒝 n *
          (((h * q ^ (K + 1) : ℕ) : ℝ) * 16 ^ (h * q ^ (K + 1))) ^ (k / 2 ^ (K + 1) + 1) ≤
        bakerVb n h L k V G H e d P Bb Lam d0 lmin Gn (h * q ^ (K + 1)) / 2 := by
    intro K hK
    refine param_step_assemble _ _ (bakerLw M D L k h (h * q ^ (K + 1))) _ E _ _ (h * q ^ K)
      (h * q ^ (K + 1)) (k / 2 ^ (K + 1)) n _ (hub _) (hstepnum K hK) ?_ (hvb K hK) ?_
    · rw [param_ratio q (bakerA D) _ (hRK1 _) hq1', param_inv_pow_exp q _ _ hq1']
      congr 1; push_cast; ring
    · have h1 := hRU K hK.le
      have h2 : ((k / 2 ^ (K + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast 𝔁 _ _
      have h3 : ((h * q ^ (K + 1) : ℕ) : ℝ) ≤ ((h * q ^ J : ℕ) : ℝ) := by
        exact_mod_cast 𝒦 _ (𝓐 hq1' hK)
      have h4 : 5 * ((h * q ^ (K + 1) : ℕ) : ℝ) * (((k / 2 ^ (K + 1) : ℕ) : ℝ) + 1) ≤ U :=
        le_trans (mul_le_mul (mul_le_mul_of_nonneg_left h3 (by norm_num)) (by linarith)
          (by positivity) (by positivity)) h5U
      have h5 := hlwU K hK
      linarith
  -- Lemma 7
  have hX7R : h * (L + 2) ^ (n + 1) ≤ h * q ^ J := baker_x7_le_r n D q h hn hD1 hq6
  have hX7h : h ≤ h * (L + 2) ^ (n + 1) := 𝓒 _ (pow_pos (by omega) _)
  have hlem7 : (k : ℝ) ^ (2 * h * (L + 2)) *
      (2 * bakerUb n h L k P Bb Lam (4 * q ^ bakerA D * (h * q ^ J) + 1) *
          (4 * ((h * q ^ J : ℕ) : ℝ) / ((4 * q ^ bakerA D * (h * q ^ J) : ℕ) : ℝ)) ^
            (h * q ^ J * (k / 2 ^ J + 1)) + 𝒝 (-E) * 2 * (k : ℝ) * ((h * q ^ J : ℕ) : ℝ) * (2 * (k : ℝ)) ^ (k / 2 ^ J) * 𝒝 n * (((h * q ^ J : ℕ) : ℝ) * 16 ^ (h * q ^ J)) ^ (k / 2 ^ J + 1) +
        bakerErr n h L k P Bb Lam d0 (h * (L + 2) ^ (n + 1) + 1)) <
      bakerLiou7 n h L k d H P (h * (L + 2) ^ (n + 1)) (h * (L + 2) * (L + 1) ^ n) := by
    have hliou : 𝒝 (-(bakerL7 M D n L k h (h * (L + 2) ^ (n + 1))
        (h * (L + 2) * (L + 1) ^ n) lk)) ≤
        bakerLiou7 n h L k d H P (h * (L + 2) ^ (n + 1)) (h * (L + 2) * (L + 1) ^ n) :=
      baker_liou7_exp_lower n h L k d H P (h * (L + 2) ^ (n + 1)) (h * (L + 2) * (L + 1) ^ n) lk
        V M hn hh hX7h hL1 hLk hV hdr hP1 hnM hDM hM hMh hlk (le_of_eq hlogk) hlP
    refine param_lem7_assemble _ _ _ (6 * (h : ℝ) * (L : ℝ) * lk) _ E _ _ _ _ k (h * q ^ J)
      (k / 2 ^ J) n _ (hub _) hlem7num ?_ (by positivity) ?_ ?_
      (herrN _ (𝓳 hX7R 1)) hliou
    · rw [param_ratio q (bakerA D) _ (hRK1 _) hq1', param_inv_pow_exp q _ _ hq1']
      congr 1; push_cast; ring
    · have h1 := param_kpow_le k h L hk1 hL1
      rw [hlogk] at h1; exact h1
    · have h1 := hRU J le_rfl
      have h2 : ((k / 2 ^ J : ℕ) : ℝ) ≤ k := by exact_mod_cast 𝔁 _ _
      have hk0 : (0 : ℝ) ≤ k := 𝒡 k
      have h3 : ((k / 2 ^ J : ℕ) : ℝ) * (1 + (k : ℝ)) ≤ U :=
        le_trans (mul_le_mul_of_nonneg_right h2 (by linarith)) hkkU
      have h4 : 5 * ((h * q ^ J : ℕ) : ℝ) * (((k / 2 ^ J : ℕ) : ℝ) + 1) ≤ U :=
        le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) h5U
      have h5 := hlu0 (4 * q ^ bakerA D * (h * q ^ J) + 1)
      linarith
  -- the remaining simple conditions
  have hX7 : h * (L + 2) * (L + 1) ^ n ≤ k * (h * (L + 2) ^ (n + 1)) :=
    calc h * (L + 2) * (L + 1) ^ n ≤ h * (L + 2) * (L + 2) ^ n := 𝒦 _ (𝓊 (by omega) _)
      _ = h * (L + 2) ^ (n + 1) := by ring
      _ ≤ k * (h * (L + 2) ^ (n + 1)) := 𝓘 _ hk1
  have hLLam : (L : ℝ) * Lam < 2 * Real.pi * (k : ℝ) :=
    baker_llam_lt n D q Lam hq1' (by linarith) hLam2
  exact baker_core_parametric (linear := linear) (beta_zero := beta_zero) n lg theta V g e G a d H beta h L k (fun K => h * q ^ K)
    (fun K => k / 2 ^ K) (fun K => 4 * q ^ bakerA D * (h * q ^ (K + 1))) J
    (h * (L + 2) ^ (n + 1)) (4 * q ^ bakerA D * (h * q ^ J)) (𝒝 (-E)) Bb Lam d0 lmin Gn
    hn hL1 hLk hh hG hV htheta hg hgn hGn hGn1 hbeta ha hind hBb hbetaB hLam hlgLam hsumLam
    hlmin hlmin1 hlglmin hd00 hd01 hdelta hcount herr0 (by simp) (by simp)
    (fun K _ => 𝒦 _ (𝓐 hq1' (Nat.le_succ K)))
    (fun K _ => baker_s_half k K)
    (fun K _ => 𝕠 (by ring) |>.trans (𝒺 _
      (𝓒 4 (pow_pos hq0 (bakerA D)))))
    herr hvbpos hstep hX7 hX7R
    (𝕠 (by ring) |>.trans (𝒺 _
      (𝓒 4 (pow_pos hq0 (bakerA D)))))
    hlem7 hLLam

end RiemannMasullo.Baker

end

-- Explicit
section

/-! Explicit parameters for the rational logarithm estimate. -/

namespace RiemannMasullo.Baker

/-- HOL Light: Baker/explicit.ml, baker_qreq. The explicit lower bound for the base `q`. -/
noncomputable def bakerQreq (n Dm : ℕ) (M : ℝ) : ℝ :=
  max (𝒝 112)
    (max (2176 * M ^ 3 * 2 ^ bakerJ n Dm)
      (((bakerC Dm * (n + 1) : ℕ) : ℝ) * (8 * M + 75) * (6 * M) ^ (n + 3) *
        2 ^ (bakerJ n Dm + 1)))

-- The height ceiling is at most this coefficient times the logarithm of B.
noncomputable def rationalBakerExponent (n : ℕ) (M : ℝ) (q : ℕ) : ℝ :=
  (q : ℝ) ^ (bakerE1 n 1 + 1) * (2 * (4 * M + n + 3 + 𝒞 (bakerKpar n 1 q) + 1) + 1)

end RiemannMasullo.Baker

end

-- Quantitative
section

/-! Polynomial bounds on the explicit Baker parameters at rational bases. -/

namespace RiemannMasullo.Baker

theorem exists_polynomial_base (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ M : ℝ, 1 ≤ M → ∃ q : ℕ,
      bakerQreq n 1 M ≤ (q : ℝ) ∧ (q : ℝ) ≤ A * M ^ (n + 4) := by
  let a : ℝ := 2176 * 2 ^ bakerJ n 1
  let b : ℝ := (bakerC 1 * (n + 1) : ℕ) * 83 * 6 ^ (n + 3) * 2 ^ (bakerJ n 1 + 1)
  let A := 𝒝 112 + a + b + 1
  have an : 0 ≤ a := by dsimp only [a]; positivity
  have bn : 0 ≤ b := by dsimp only [b]; positivity
  have An : 0 < A := by dsimp only [A]; linarith [𝒲 (112 : ℝ)]
  refine ⟨A, An, fun M hM => ?_⟩
  let q := ⌈bakerQreq n 1 M⌉₊
  have nonnegM : 0 ≤ M := zero_le_one.trans hM
  have peak : 1 ≤ M ^ (n + 4) := one_le_pow₀ hM
  have first : 𝒝 112 ≤ A * M ^ (n + 4) - 1 := by
    have base := le_mul_of_one_le_right (𝒲 (112 : ℝ)).le peak
    have excess : 1 ≤ (a + b + 1) * M ^ (n + 4) := by
      exact (by linarith : 1 ≤ a + b + 1).trans
        (le_mul_of_one_le_right (by linarith) peak)
    dsimp only [A]
    nlinarith only [base, excess]
  have second : 2176 * M ^ 3 * 2 ^ bakerJ n 1 ≤ A * M ^ (n + 4) - 1 := by
    have smaller := pow_le_pow_right₀ hM (show 3 ≤ n + 4 by omega)
    have base := mul_le_mul_of_nonneg_left smaller an
    have excess : 1 ≤ (𝒝 112 + b + 1) * M ^ (n + 4) := by
      have pos := 𝒲 (112 : ℝ)
      exact (by linarith : 1 ≤ 𝒝 112 + b + 1).trans
        (le_mul_of_one_le_right (by linarith) peak)
    calc
      _ = a * M ^ 3 := by dsimp only [a]; ring1
      _ ≤ _ := by dsimp only [A]; nlinarith only [base, excess]
  have third : (((bakerC 1 * (n + 1) : ℕ) : ℝ) * (8 * M + 75) * (6 * M) ^ (n + 3) *
        2 ^ (bakerJ n 1 + 1)) ≤ A * M ^ (n + 4) - 1 := by
    have small : 8 * M + 75 ≤ 83 * M := by linarith
    have base : (((bakerC 1 * (n + 1) : ℕ) : ℝ) * (8 * M + 75) * (6 * M) ^ (n + 3) *
        2 ^ (bakerJ n 1 + 1)) ≤ b * M ^ (n + 4) := calc
      _ ≤ (((bakerC 1 * (n + 1) : ℕ) : ℝ) * (83 * M) * (6 * M) ^ (n + 3) *
          2 ^ (bakerJ n 1 + 1)) := by gcongr
      _ = _ := by
        rw [mul_pow, show n + 4 = (n + 3) + 1 by omega, pow_succ M (n + 3)]
        dsimp only [b]
        push_cast
        ring1
    have excess : 1 ≤ (𝒝 112 + a + 1) * M ^ (n + 4) := by
      have pos := 𝒲 (112 : ℝ)
      exact (by linarith : 1 ≤ 𝒝 112 + a + 1).trans
        (le_mul_of_one_le_right (by linarith) peak)
    dsimp only [A]
    nlinarith only [base, excess]
  have requirement : bakerQreq n 1 M ≤ A * M ^ (n + 4) - 1 :=
    max_le first (max_le second third)
  have reqPos : 0 ≤ bakerQreq n 1 M := (𝒲 (112 : ℝ)).le.trans (le_max_left ..)
  refine ⟨q, 𝔸 _, ?_⟩
  exact (𝔈 reqPos).le.trans (by linarith)

private theorem rationalBakerExponent_le (n q : ℕ) {M : ℝ} (qpos : 0 < q) :
    rationalBakerExponent n M q ≤ (q : ℝ) ^ (bakerE1 n 1 + 1) *
      (8 * M + 2 * (bakerC 1 * (n + 1) : ℕ) * (q : ℝ) + 2 * (n : ℝ) + 9) := by
  have logK : 𝒞 (bakerKpar n 1 q) ≤ (bakerC 1 * (n + 1) : ℕ) * (q : ℝ) := by
    rw [bakerKpar, 𝓽, 𝒻]
    exact mul_le_mul_of_nonneg_left
      (log_le_self _ (by exact_mod_cast qpos)) (𝒡 _)
  unfold rationalBakerExponent
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Rational bases of bounded logarithmic height admit a common polynomial
upper bound for the exponent in Baker's explicit conclusion. -/
theorem exists_rational_baker_parameters (n : ℕ) :
    ∃ (A : ℝ) (d : ℕ), 0 < A ∧ 0 < d ∧ ∀ M : ℝ, 1 ≤ M → ∃ q C : ℕ,
      bakerQreq n 1 (4 * M + (n : ℝ) + 3) ≤ (q : ℝ) ∧
      rationalBakerExponent n M q ≤ (C : ℝ) ∧ (C : ℝ) ≤ A * M ^ d := by
  obtain ⟨A, Apos, base⟩ := exists_polynomial_base n
  let s := n + 4
  let p := bakerE1 n 1 + 1
  let E : ℝ := (bakerC 1 * (n + 1) : ℕ)
  let D : ℝ := A * (n + 7 : ℝ) ^ s
  let F := 8 + 2 * E * D + 2 * (n : ℝ) + 9
  let d := s * p + s
  have Dpos : 0 < D := by dsimp only [D]; positivity
  have Fpos : 0 < F := by dsimp only [F, E]; positivity
  refine ⟨D ^ p * F + 1, d, by positivity, by dsimp [d, s]; omega, fun M hM => ?_⟩
  have Mp : 0 < M := zero_lt_one.trans_le hM
  let X := 4 * M + (n : ℝ) + 3
  have Xbig : 1 ≤ X := by dsimp only [X]; linarith [𝒡 (α := ℝ) n]
  obtain ⟨q, req, small⟩ := base X Xbig
  have qr : (0 : ℝ) < (q : ℝ) := (𝒲 (112 : ℝ)).trans_le ((le_max_left ..).trans req)
  have qpos : 0 < q := by exact_mod_cast qr
  have Xsmall : X ≤ (n + 7 : ℝ) * M := by
    dsimp only [X]
    nlinarith [mul_nonneg (𝒡 (α := ℝ) n) (show 0 ≤ M - 1 by linarith)]
  have qBound : (q : ℝ) ≤ D * M ^ s := calc
    _ ≤ A * X ^ s := small
    _ ≤ A * (((n : ℝ) + 7) * M) ^ s :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans Xbig) Xsmall s) Apos.le
    _ = _ := by rw [mul_pow]; dsimp only [D]; ring1
  have qs : (q : ℝ) ^ p ≤ D ^ p * M ^ (s * p) := by
    have raised := pow_le_pow_left₀ qr.le qBound p
    rwa [mul_pow, ← pow_mul] at raised
  have Msmall : M ≤ M ^ s := by
    simpa only [pow_one] using pow_le_pow_right₀ hM (show 1 ≤ s by dsimp [s]; omega)
  have one : 1 ≤ M ^ s := one_le_pow₀ hM
  have bracket : 8 * M + 2 * E * (q : ℝ) + 2 * (n : ℝ) + 9 ≤ F * M ^ s := by
    have scaledQ := mul_le_mul_of_nonneg_left qBound (by dsimp only [E]; positivity : 0 ≤ 2 * E)
    have scaledExtra := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ 2 * n + 9) one
    dsimp only [F]
    nlinarith only [scaledQ, scaledExtra, Msmall]
  have prod := mul_le_mul qs bracket (by dsimp only [E]; positivity) (by positivity)
  have rated := rationalBakerExponent_le (M := M) n q qpos
  have total : rationalBakerExponent n M q ≤ D ^ p * F * M ^ d := calc
    _ ≤ _ := rated
    _ ≤ D ^ p * M ^ (s * p) * (F * M ^ s) := prod
    _ = _ := by dsimp only [d]; rw [pow_add]; ring1
  let C := ⌈rationalBakerExponent n M q⌉₊
  have nonneg : 0 ≤ rationalBakerExponent n M q := by
    unfold rationalBakerExponent
    have lK : 0 ≤ 𝒞 (bakerKpar n 1 q) := 𝒼 (by
      exact_mod_cast 𝕙 _ _ (𝓂 qpos))
    positivity
  refine ⟨q, C, req, 𝔸 _, ?_⟩
  have ceil := (𝔈 nonneg).le
  have extra : 1 ≤ M ^ d := one_le_pow₀ hM
  calc
    _ ≤ rationalBakerExponent n M q + 1 := ceil
    _ ≤ _ := by nlinarith only [total, extra]

end RiemannMasullo.Baker

end

-- RationalLogarithms
section

/-! The explicit Baker estimate for positive rational bases. -/

namespace RiemannMasullo.Baker

open Finset

/-- An integer linear form in independent logarithms of positive
rationals has a lower bound with polynomial dependence on their height
parameter. -/
theorem lowerBound_rational_logs (n : ℕ) (nPos : 1 ≤ n) :
    ∃ (K : ℝ) (degree : ℕ), 0 < K ∧ 0 < degree ∧
      ∀ (numer denom : ℕ → ℕ) (b : ℕ → ℤ) (M B : ℝ),
        1 ≤ M → 2 ≤ B →
        (∀ r ∈ Icc 1 n, 0 < numer r ∧ 0 < denom r ∧ |(b r : ℝ)| ≤ B) →
        let logAt (r : ℕ) := 𝒞 ((numer r : ℝ) / denom r)
        (∀ c : ℕ → ℤ, ∑ r ∈ Icc 1 n, (c r : ℝ) * logAt r = 0 → ∀ r ∈ Icc 1 n, c r = 0) →
        (∀ r ∈ Icc 1 n, 𝒝 (-M) ≤ |logAt r|) →
        (∑ r ∈ Icc 1 n, |logAt r|) ≤ M →
        (∑ r ∈ Icc 1 n, 𝒞 (2 * (max (numer r) (denom r) : ℕ) ^ 3 : ℝ)) ≤ M →
        b n ≠ 0 → -K * M ^ degree * 𝒞 B ≤ 𝒞 |∑ r ∈ Icc 1 n, (b r : ℝ) * logAt r| := by
  obtain ⟨K, degree, Kpos, dpos, params⟩ := exists_rational_baker_parameters n
  refine ⟨K, degree, Kpos, dpos, ?_⟩
  intro numer denom b M B Mbig Bbig input
  dsimp only
  intro independent logLower logSum heights last
  let logAt (r : ℕ) := 𝒞 ((numer r : ℝ) / denom r)
  let lg (r : ℕ) : ℂ := logAt r
  let a (r j : ℕ) : ℤ := if j = 0 then -(numer r : ℤ) else if j = 1 then denom r else 0
  let H (r : ℕ) : ℝ := (max (numer r) (denom r) : ℕ)
  obtain ⟨q, C, req, cexp, cBound⟩ := params M Mbig
  have expRat (r : ℕ) (hr : r ∈ Icc 1 n) : 𝒥 (lg r) = ((numer r : ℝ) / denom r : ℝ) := by
    have positive : (0 : ℝ) < (numer r : ℝ) / denom r := div_pos
      (by exact_mod_cast (input r hr).1) (by exact_mod_cast (input r hr).2.1)
    dsimp only [lg, logAt]
    rw [← 𝕶, 𝒾 positive]
  have bases (r : ℕ) (hr : r ∈ Icc 1 n) : 1 ≤ (1 : ℕ) ∧ 1 ≤ H r ∧
      (∀ j, |(a r j : ℝ)| ≤ H r) ∧ a r 1 ≠ 0 ∧
      ∑ j ∈ range (1 + 1), (a r j : ℂ) * 𝒥 (lg r) ^ j = 0 := by
    obtain ⟨pn, pd, _⟩ := input r hr
    have numLe : (numer r : ℝ) ≤ H r := by dsimp only [H]; exact_mod_cast le_max_left (numer r) (denom r)
    have denLe : (denom r : ℝ) ≤ H r := by dsimp only [H]; exact_mod_cast le_max_right (numer r) (denom r)
    have denPos : 0 < (denom r : ℝ) := by exact_mod_cast pd
    refine ⟨le_rfl, (show (1 : ℝ) ≤ denom r by exact_mod_cast pd).trans denLe, ?_, ?_, ?_⟩
    · intro j
      by_cases h0 : j = 0
      · simpa only [a, if_pos h0, Int.cast_neg, 𝓯, abs_neg,
          abs_of_nonneg (𝒡 (α := ℝ) (numer r))] using numLe
      · by_cases h1 : j = 1
        · simpa only [a, if_neg h0, if_pos h1, 𝓯, abs_of_nonneg denPos.le] using denLe
        · simp [a, h0, h1, show 0 ≤ H r from denPos.le.trans denLe]
    · simpa [a] using pd.ne'
    · rw [expRat r hr]
      norm_num [𝔨, a]
      have hd : (denom r : ℂ) ≠ 0 := by exact_mod_cast pd.ne'
      field_simp
      ring1
  have rel (c : ℕ → ℤ) (zero : ∑ r ∈ Icc 1 n, (c r : ℂ) * lg r = 0) : ∀ r ∈ Icc 1 n, c r = 0 := by
    apply independent c
    change ∑ r ∈ Icc 1 n, (c r : ℝ) * logAt r = 0
    have cast : ((∑ r ∈ Icc 1 n, (c r : ℝ) * logAt r : ℝ) : ℂ) = 0 := by
      simpa only [𝔰, 𝔱, 𝔞, lg] using zero
    exact 𝕷.mp cast
  -- Integer coefficients are constant polynomials. The last coefficient
  -- has absolute value at least one, so dividing by it only improves the bound.
  let theta (r : ℕ) : ℂ := 𝒥 (lg r)
  let coeff (j : ℕ) : ℤ := if j = 0 then 0 else b j
  let g (j : ℕ) (_ : ℕ → ℂ) : ℂ := coeff j
  let divisor : ℂ := b n
  let beta (j : ℕ) : ℂ := -g j theta / divisor
  let V := Icc 1 n
  let limit : ℝ := 4 * M + n + 3
  let logarithms : ℝ := 1 + ∑ r ∈ V, ‖lg r‖
  let qPower : ℝ := (q : ℝ) ^ (bakerE1 n 1 + 1)
  have Bpositive : 0 < B := by linarith
  have Bhalf : 1 / 2 ≤ 𝒞 B :=
    (by linarith [Ġ] : 1 / 2 ≤ 𝒞 2).trans (𝒳 (by norm_num) Bbig)
  have logs : ∑ r ∈ V, ‖lg r‖ ≤ M := by
    simpa only [V, lg, 𝓇, 𝓎] using logSum
  have logAtMost (r : ℕ) (hr : r ∈ V) : ‖lg r‖ ≤ logarithms := by
    have each := single_le_sum (f := fun r => ‖lg r‖) (fun r _ => norm_nonneg _) hr
    dsimp [logarithms]
    linarith
  have logarithmsOne : 1 ≤ logarithms := le_add_of_nonneg_right (sum_nonneg fun r _ => norm_nonneg (lg r))
  have logSize : 𝒝 112 ≤ (q : ℝ) := (le_max_left ..).trans req
  have qPositive : 0 < q := by exact_mod_cast (𝒲 (112 : ℝ)).trans_le logSize
  have logq : 112 ≤ 𝒞 (q : ℝ) := by
    simpa only [𝓼] using 𝒳 (𝒲 _) logSize
  have middle : 2176 * limit ^ 3 * 2 ^ bakerJ n 1 ≤ (q : ℝ) :=
    (le_max_of_le_right (le_max_left ..)).trans req
  have outer : ((bakerC 1 * (n + 1) : ℕ) : ℝ) * (8 * limit + 75) * (6 * limit) ^ (n + 3) *
      2 ^ (bakerJ n 1 + 1) ≤ (q : ℝ) :=
    (le_max_of_le_right (le_max_right ..)).trans req
  let kernelLog := 𝒞 (bakerKpar n 1 q)
  have kernelLogNonnegative : 0 ≤ kernelLog := by
    apply 𝒼
    rw [bakerKpar]
    exact_mod_cast 𝕙 _ _ (𝓂 qPositive)
  let baseHeight := limit + kernelLog
  let h := ⌈baseHeight + 𝒞 B⌉₊
  have limitOne : 1 ≤ limit := by dsimp [limit]; linarith [𝒡 (α := ℝ) n]
  have baseNonnegative : 0 ≤ baseHeight := by dsimp [baseHeight]; linarith
  have hLower : baseHeight + 𝒞 B ≤ (h : ℝ) := 𝔸 _
  have hUpper : (h : ℝ) ≤ baseHeight + 𝒞 B + 1 :=
    (𝔈 (show 0 ≤ baseHeight + 𝒞 B by linarith)).le
  have hBound : (h : ℝ) ≤ (2 * (baseHeight + 1) + 1) * 𝒞 B := by
    have scaled := mul_le_mul_of_nonneg_left Bhalf (show 0 ≤ 2 * (baseHeight + 1) by linarith)
    linarith only [scaled, hUpper]
  have cLower : qPower * (2 * (baseHeight + 1) + 1) ≤ (C : ℝ) := cexp
  have coeffBound (j : ℕ) (hj : j ≤ n) : |(coeff j : ℝ)| ≤ B := by
    by_cases hz : j = 0
    · simp [coeff, hz, Bpositive.le]
    · simpa [coeff, hz] using (input j (mem_Icc.mpr ⟨by omega, hj⟩)).2.2
  have lastValue : g n theta = divisor := by
    simp [g, coeff, divisor, show n ≠ 0 by omega]
  have divisorNonzero : divisor ≠ 0 := by dsimp [divisor]; exact_mod_cast last
  have divisorOne : 1 ≤ ‖divisor‖ := by
    dsimp only [divisor]
    rw [𝒵]
    exact_mod_cast 𝓛 last
  have gBound (j : ℕ) (hj : j ≤ n) : ‖g j theta‖ ≤ B := by
    simpa only [g, 𝒵] using coeffBound j hj
  have betaBound (j : ℕ) (hj : j < n) : ‖beta j‖ ≤ B := by
    dsimp only [beta]
    rw [norm_div, norm_neg]
    exact (div_le_self (norm_nonneg _) divisorOne).trans (gBound j hj.le)
  let complexForm := ∑ r ∈ V, (b r : ℂ) * lg r
  have formSplit : complexForm = (∑ r ∈ Icc 1 (n - 1), (b r : ℂ) * lg r) + divisor * lg n := by
    obtain ⟨i, eq⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
    dsimp only [complexForm, V, divisor]
    rw [eq, 𝒴, sum_Icc_succ_top (by omega)]
  have delta : beta 0 + ∑ r ∈ Icc 1 (n - 1), beta r * lg r - lg n = -complexForm / divisor := by
    have terms : (∑ r ∈ Icc 1 (n - 1), beta r * lg r) =
        -(∑ r ∈ Icc 1 (n - 1), (b r : ℂ) * lg r) / divisor := by
      rw [← sum_neg_distrib, sum_div]
      refine sum_congr rfl fun r hr => ?_
      have positive := (mem_Icc.mp hr).1
      simp only [beta, g, coeff, if_neg (show r ≠ 0 by omega)]
      ring
    rw [terms, show beta 0 = 0 by simp [beta, g, coeff], zero_add, formSplit]
    field_simp
    ring
  have realForm : ((∑ r ∈ V, (b r : ℝ) * logAt r : ℝ) : ℂ) = complexForm := by
    simp only [complexForm, 𝔰, 𝔱, 𝔞, lg]
  have normForm : ‖complexForm‖ = |∑ r ∈ V, (b r : ℝ) * logAt r| := by
    rw [← realForm, 𝓇, 𝓎]
  have complexNonzero : complexForm ≠ 0 := by
    intro zero
    exact last (rel b zero n (mem_Icc.mpr ⟨nPos, le_rfl⟩))
  have coreBound : -(C : ℝ) * 𝒞 B ≤ 𝒞 ‖complexForm‖ := by
    by_contra! tooSmall
    have formSmall : ‖complexForm‖ ≤ 𝒝 (-(C : ℝ) * 𝒞 B) := by
      rw [← 𝒾 (norm_pos_iff.mpr complexNonzero)]
      exact 𝒬.mpr tooSmall.le
    have powerBound : qPower * (h : ℝ) ≤ (C : ℝ) * 𝒞 B := calc
      _ ≤ qPower * ((2 * (baseHeight + 1) + 1) * 𝒞 B) :=
        mul_le_mul_of_nonneg_left hBound (by dsimp [qPower]; positivity)
      _ = qPower * (2 * (baseHeight + 1) + 1) * 𝒞 B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right cLower (by linarith)
    have small : ‖complexForm‖ ≤ 𝒝 (-(qPower * (h : ℝ))) :=
      formSmall.trans (𝒬.mpr (by linarith))
    have degrees : (∏ r ∈ V, (1 : ℕ)) = 1 := by simp
    have hBig : limit ≤ (h : ℝ) := by dsimp [baseHeight] at hLower; linarith
    exact baker_core_numeric (beta_zero := by simp [beta, g, coeff]) n lg theta V g (fun _ => 0) B a (fun _ => 1) H beta B logarithms
      ‖complexForm‖ (𝒝 (-M)) B limit q h nPos (by linarith) (Subset.rfl)
      (fun _ _ => rfl) (fun j hj => intpoly_const V _ _ (coeffBound j hj))
      (lastValue ▸ divisorNonzero) (gBound n le_rfl) (by linarith)
      (fun j _ => by rw [lastValue]; exact div_mul_cancel₀ _ divisorNonzero)
      (fun _ _ => rfl) bases (fun c _ => rel c)
      (by linarith) betaBound logarithmsOne logAtMost (by dsimp [logarithms]; linarith)
      (𝒲 _) (𝔹.mpr (by linarith))
      (fun r hr => by simpa only [lg, 𝓇, 𝓎] using logLower r hr)
      (by dsimp [limit]; linarith) (by simpa [degrees] using limitOne)
      (by dsimp [logarithms, limit]; linarith [𝒡 (α := ℝ) n])
      (by
        simpa only [H, show (1 + 1 : ℕ) = 2 by decide, Nat.cast_ofNat] using
          heights.trans (show M ≤ limit by dsimp [limit]; linarith [𝒡 (α := ℝ) n]))
      (by rw [← 𝓦, neg_neg, 𝓼]; dsimp [limit]; linarith [𝒡 (α := ℝ) n])
      logq (by simpa only [degrees] using middle) (by simpa only [degrees] using outer)
      (by exact_mod_cast limitOne.trans hBig) hBig
      (by rw [degrees]; dsimp [baseHeight] at hLower; linarith)
      (by linarith) (by linarith) (by linarith)
      (by simp)
      (by rw [delta, norm_div, norm_neg]; exact div_le_self (norm_nonneg _) divisorOne)
      (by simpa only [degrees] using small)
  rw [normForm] at coreBound
  have scaled := mul_le_mul_of_nonneg_right cBound (show 0 ≤ 𝒞 B by linarith)
  change -K * M ^ degree * 𝒞 B ≤ 𝒞 |∑ r ∈ V, (b r : ℝ) * logAt r|
  nlinarith only [scaled, coreBound]

/-- Move a nonzero coefficient to the last position before applying the
quantitative estimate. -/
theorem lowerBound_nonzero_rational_logs (n : ℕ) (nPos : 1 ≤ n) :
    ∃ (K : ℝ) (degree : ℕ), 0 < K ∧ 0 < degree ∧
      ∀ (numer denom : ℕ → ℕ) (b : ℕ → ℤ) (M B : ℝ),
        1 ≤ M → 2 ≤ B →
        (∀ r ∈ Icc 1 n, 0 < numer r ∧ 0 < denom r ∧ |(b r : ℝ)| ≤ B) →
        let logAt (r : ℕ) := 𝒞 ((numer r : ℝ) / denom r)
        (∀ c : ℕ → ℤ, ∑ r ∈ Icc 1 n, (c r : ℝ) * logAt r = 0 → ∀ r ∈ Icc 1 n, c r = 0) →
        (∀ r ∈ Icc 1 n, 𝒝 (-M) ≤ |logAt r|) →
        (∑ r ∈ Icc 1 n, |logAt r|) ≤ M →
        (∑ r ∈ Icc 1 n, 𝒞 (2 * (max (numer r) (denom r) : ℕ) ^ 3 : ℝ)) ≤ M →
        (∑ r ∈ Icc 1 n, (b r : ℝ) * logAt r) ≠ 0 →
        -K * M ^ degree * 𝒞 B ≤ 𝒞 |∑ r ∈ Icc 1 n, (b r : ℝ) * logAt r| := by
  obtain ⟨K, degree, Kpos, dpos, estimate⟩ := lowerBound_rational_logs n nPos
  refine ⟨K, degree, Kpos, dpos, ?_⟩
  intro numer denom b M B Mbig Bbig input
  dsimp only
  intro independent logLower logSum heights nonzero
  have some : ∃ i ∈ Icc 1 n, b i ≠ 0 := by
    by_contra! absent
    exact nonzero (sum_eq_zero fun r hr => by simp [absent r hr])
  obtain ⟨i, hi, bi⟩ := some
  let swap := Equiv.swap i n
  have hn : n ∈ Icc 1 n := mem_Icc.mpr ⟨nPos, le_rfl⟩
  have mem (r : ℕ) (hr : r ∈ Icc 1 n) : swap r ∈ Icc 1 n := by
    by_cases fir : r = i
    · simpa [swap, fir] using hn
    · by_cases sec : r = n
      · simpa [swap, sec] using hi
      · simpa only [swap, Equiv.swap_apply_of_ne_of_ne fir sec] using hr
  have reverse (r : ℕ) : swap (swap r) = r := Equiv.swap_apply_self ..
  have inIcc (r : ℕ) : r ∈ Icc 1 n ↔ swap r ∈ Icc 1 n :=
    ⟨mem r, fun h => reverse r ▸ mem (swap r) h⟩
  have sumSwap (f : ℕ → ℝ) : (∑ r ∈ Icc 1 n, f (swap r)) = ∑ r ∈ Icc 1 n, f r := 𝖍 swap inIcc (fun _ _ => rfl)
  have indep' (c : ℕ → ℤ) (rel : ∑ r ∈ Icc 1 n, (c r : ℝ) * 𝒞 ((numer (swap r) : ℝ) / denom (swap r)) = 0) : ∀ r ∈ Icc 1 n, c r = 0 := by
    let f (r : ℕ) := ((c (swap r) : ℤ) : ℝ) * 𝒞 ((numer r : ℝ) / denom r)
    have newRel : ∑ r ∈ Icc 1 n, f r = 0 := by
      rw [← sumSwap f]
      simpa only [f, reverse] using rel
    intro r hr
    have he := independent (c ∘ swap) newRel (swap r) (mem r hr)
    simpa only [𝔧, reverse] using he
  have logSum' := (sumSwap (fun r => |𝒞 ((numer r : ℝ) / denom r)|)).trans_le logSum
  have heights' := (sumSwap (fun r => 𝒞 (2 * (max (numer r) (denom r) : ℕ) ^ 3 : ℝ))).trans_le heights
  have last : (b ∘ swap) n ≠ 0 := by simpa [swap] using bi
  have checked := estimate (numer ∘ swap) (denom ∘ swap) (b ∘ swap) M B Mbig Bbig
    (fun r hr => input (swap r) (mem r hr)) indep' (fun r hr => logLower (swap r) (mem r hr)) logSum' heights' last
  dsimp only [𝔧] at checked
  have sums := sumSwap (fun r => (b r : ℝ) * 𝒞 ((numer r : ℝ) / denom r))
  rw [sums] at checked
  exact checked

end RiemannMasullo.Baker

end

namespace A117339Separation

def Smooth (u : ℕ) : Prop :=
  0 < u ∧ ∀ p ∈ u.primeFactorsList, p ≤ 5

def PolynomialLogEstimate (K : ℝ) (degree : ℕ) : Prop :=
  ∀ {u v m n : ℕ},
    Smooth u → Smooth v → 0 < m → 0 < n → m * u ≠ n * v →
    let x := m * u
    let y := n * v
    let A := 𝒞 (max 5 (m * n) : ℕ)
    let Z := 𝒞 (max x y : ℕ)
    (-K * A ^ degree * (1 + 𝒞 (max 1 Z))) ≤ 𝒞 (𝒞 (((max x y : ℕ) : ℝ) / ((min x y : ℕ) : ℝ)))

def PolynomialLogSmoothBound : Prop :=
  ∃ (K : ℝ) (degree : ℕ), 0 < K ∧ 0 < degree ∧ PolynomialLogEstimate K degree

end A117339Separation

namespace A117339Windows

open A117339Separation

theorem smooth_eq_prime_powers {s : ℕ} (smooth : Smooth s) :
    s = 2 ^ s.factorization 2 * 3 ^ s.factorization 3 * 5 ^ s.factorization 5 := by
  have small : s.factorization.support ⊆ ({2, 3, 5} : Finset ℕ) := by
    intro p hp
    have pCount : s.primeFactorsList.count p ≠ 0 := by
      simpa only [𝓔] using Finsupp.mem_support_iff.mp hp
    have mem : p ∈ s.primeFactorsList := Ĭ.mp (𝔋 pCount)
    have prime := 𝓣 mem
    have upper := smooth.2 p mem
    have lower := prime.two_le
    have notFour : p ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ prime)
    have cases : p = 2 ∨ p = 3 ∨ p = 5 := by omega
    simpa using cases
  calc
    s = s.factorization.prod (· ^ ·) := (Nat.prod_factorization_pow_eq_self smooth.1.ne').symm
    _ = (∏ p ∈ ({2, 3, 5} : Finset ℕ), p ^ s.factorization p) :=
      s.factorization.prod_of_support_subset small (· ^ ·) (fun p _ => pow_zero p)
    _ = _ := by simp [𝓶, Nat.mul_assoc]

end A117339Windows

-- SmoothLogarithms
section

/-! Apply the rational logarithm estimate to the clearing coefficients. -/

namespace A117339Separation

open Finset A117339Windows RiemannMasullo.Baker

private def largePart (x : ℕ) : ℕ := (x.primeFactorsList.filter (fun p => decide (5 < p))).prod

private theorem largePart_dvd (x : ℕ) : largePart x ∣ x := by
  by_cases zero : x = 0
  · simp [zero]
  · have sub : (x.primeFactorsList.filter (fun p => decide (5 < p))).Sublist x.primeFactorsList := Ĩ
    simpa only [largePart, 𝔡 zero] using sub.prod_dvd_prod

private theorem largePart_mul_smooth {m u : ℕ} (mp : 0 < m) (us : Smooth u) :
    largePart (m * u) = largePart m := by
  unfold largePart
  have perm := (Nat.perm_primeFactorsList_mul mp.ne' us.1.ne').filter (fun p => decide (5 < p))
  have empty : (u.primeFactorsList.filter (fun p => decide (5 < p))) = [] := by
    apply ĩ.mpr
    intro p hp
    simp [not_lt_of_ge (us.2 p hp)]
  simpa only [ī, empty, į] using perm.prod_eq

private theorem largePart_factorization_lt {x p : ℕ} (small : p ≤ 5) :
    (largePart x).factorization p = 0 := by
  have wanted := 𝔘 (n := largePart x) rfl
    (fun q h => 𝓣 (𝓿.mp h).1)
  rw [← 𝓔, ← 𝔦 wanted]
  apply Į.mpr
  intro mem
  have := of_decide_eq_true (𝓿.mp mem).2
  omega

private theorem log_decomposition {x : ℕ} (xp : 0 < x) :
    𝒞 x = (x.factorization 2 : ℝ) * 𝒞 2 + (x.factorization 3 : ℝ) * 𝒞 3 +
      (x.factorization 5 : ℝ) * 𝒞 5 + 𝒞 (largePart x) := by
  let sm := (x.primeFactorsList.filter (fun p => decide (p ≤ 5))).prod
  have primeS (p : ℕ) (hp : p ∈ x.primeFactorsList.filter (fun p => decide (p ≤ 5))) : p.Prime := 𝓣 (𝓿.mp hp).1
  have perm := 𝔘 (n := sm) rfl primeS
  have mul : sm * largePart x = x := by
    have permutation := (Ī (fun p => decide (p ≤ 5)) x.primeFactorsList).prod_eq
    have complement : (fun p : ℕ => !decide (p ≤ 5)) = (fun p : ℕ => decide (5 < p)) := by
      funext p
      by_cases small : p ≤ 5
      · simp [small, Nat.not_lt_of_ge small]
      · simp [small, Nat.lt_of_not_ge small]
    have product : sm * largePart x = x.primeFactorsList.prod := by
      simpa only [largePart, sm, ħ, complement] using permutation
    exact product.trans (𝔡 xp.ne')
  have smooth : Smooth sm := by
    refine ⟨𝓏 ⟨largePart x, mul.symm⟩ xp, fun p hp => ?_⟩
    exact of_decide_eq_true (𝓿.mp (perm.mem_iff.mpr hp)).2
  have same (p : ℕ) (hp : p ≤ 5) : sm.factorization p = x.factorization p := by
    rw [← 𝓔, ← 𝓔, ← 𝔦 perm]
    exact ĭ (show decide (p ≤ 5) = true from decide_eq_true hp)
  have eq : sm = 2 ^ x.factorization 2 * 3 ^ x.factorization 3 * 5 ^ x.factorization 5 := by
    rw [smooth_eq_prime_powers smooth, same 2 (by decide), same 3 (by decide), same 5 (by decide)]
  have largePos : 0 < largePart x := 𝓏 (largePart_dvd x) xp
  have real : (x : ℝ) = (2 : ℝ) ^ x.factorization 2 * 3 ^ x.factorization 3 * 5 ^ x.factorization 5 * largePart x := by
    exact_mod_cast ((congrArg (· * largePart x) eq).symm.trans mul).symm
  conv_lhs => rw [real]
  rw [𝒯 (by positivity) (by exact_mod_cast largePos.ne'), 𝒯 (by positivity) (by positivity), 𝒯 (by positivity) (by positivity), 𝒻, 𝒻, 𝒻]

private theorem nat_log_ratio_abs {x y : ℕ} (xp : 0 < x) (yp : 0 < y) :
    |𝒞 ((x : ℝ) / y)| = 𝒞 (((max x y : ℕ) : ℝ) / ((min x y : ℕ) : ℝ)) := by
  have xr : (0 : ℝ) < x := by exact_mod_cast xp
  have yr : (0 : ℝ) < y := by exact_mod_cast yp
  rcases le_total x y with xy | yx
  · have logs := 𝒳 xr (show (x : ℝ) ≤ y by exact_mod_cast xy)
    rw [max_eq_right xy, min_eq_left xy, 𝓥 xr.ne' yr.ne', 𝓥 yr.ne' xr.ne',
      abs_of_nonpos (sub_nonpos.mpr logs), neg_sub]
  · have logs := 𝒳 yr (show (y : ℝ) ≤ x by exact_mod_cast yx)
    rw [max_eq_left yx, min_eq_right yx, 𝓥 xr.ne' yr.ne', abs_of_nonneg (sub_nonneg.mpr logs)]

private theorem rational_log_height {x y : ℕ} (xp : 0 < x) (yp : 0 < y) (unequal : x ≠ y) :
    (1 : ℝ) / (max x y : ℕ) ≤ |𝒞 ((x : ℝ) / y)| ∧
      |𝒞 ((x : ℝ) / y)| ≤ 𝒞 (max x y : ℕ) := by
  rw [nat_log_ratio_abs xp yp]
  let H := max x y
  let L := min x y
  have lp : 0 < L := lt_min xp yp
  have hl : L + 1 ≤ H := by
    rcases lt_or_gt_of_ne unequal with h | h
    · exact 𝓂 (by simpa [H, L, max_eq_right h.le, min_eq_left h.le] using h)
    · exact 𝓂 (by simpa [H, L, max_eq_left h.le, min_eq_right h.le] using h)
  have Lp : (0 : ℝ) < L := by exact_mod_cast lp
  have Hp : (0 : ℝ) < H := by exact_mod_cast xp.trans_le (le_max_left x y)
  have hlog := 𝒽 (div_pos Lp Hp)
  rw [𝓥 Lp.ne' Hp.ne'] at hlog
  have linear : (1 : ℝ) / H ≤ 1 - (L : ℝ) / H := by
    have hle : (1 : ℝ) ≤ H - (L : ℝ) := by
      have hl' : (L : ℝ) + 1 ≤ H := by exact_mod_cast hl
      linarith
    calc
      _ ≤ ((H : ℝ) - L) / H := div_le_div_of_nonneg_right hle Hp.le
      _ = _ := by rw [sub_div, div_self Hp.ne']
  change (1 : ℝ) / H ≤ 𝒞 ((H : ℝ) / L) ∧ 𝒞 ((H : ℝ) / L) ≤ 𝒞 H
  rw [𝓥 Hp.ne' Lp.ne']
  exact ⟨by linarith only [hlog, linear], by linarith [𝒼 (by exact_mod_cast lp : (1 : ℝ) ≤ L)]⟩

private theorem padicValRat_prod {p : ℕ} [Fact p.Prime] (s : Finset ℕ) (f : ℕ → ℚ)
    (nonzero : ∀ r ∈ s, f r ≠ 0) :
    padicValRat p (∏ r ∈ s, f r) = ∑ r ∈ s, padicValRat p (f r) := by
  classical
  induction s using 𝔇 with
  | empty => simp
  | insert r s absent ih =>
    have nr : f r ≠ 0 := nonzero r (mem_insert_self _ _)
    have ns (j : ℕ) (hj : j ∈ s) : f j ≠ 0 := nonzero j (mem_insert_of_mem hj)
    rw [prod_insert absent, sum_insert absent, padicValRat.mul nr (prod_ne_zero_iff.mpr ns), ih ns]

private theorem log_relation_valuation {p : ℕ} [Fact p.Prime] (s : Finset ℕ)
    (f : ℕ → ℚ) (c : ℕ → ℤ) (positive : ∀ r ∈ s, 0 < f r)
    (relation : ∑ r ∈ s, (c r : ℝ) * 𝒞 (f r) = 0) :
    ∑ r ∈ s, c r * padicValRat p (f r) = 0 := by
  have each (r : ℕ) (hr : r ∈ s) : (0 : ℝ) < (f r : ℝ) ^ c r :=
    zpow_pos (by exact_mod_cast positive r hr) _
  have pos : (0 : ℝ) < ∏ r ∈ s, (f r : ℝ) ^ c r := prod_pos each
  have logSum := 𝕗 (fun r hr => (each r hr).ne')
  simp only [ğ, relation] at logSum
  have prodOne : (∏ r ∈ s, (f r : ℝ) ^ c r) = 1 := by
    rw [← 𝒾 pos, logSum, 𝕘]
  have ratOne : (∏ r ∈ s, f r ^ c r) = 1 := by
    exact_mod_cast prodOne
  have values := padicValRat_prod (p := p) s (fun r => f r ^ c r) (fun r hr => zpow_ne_zero _ (positive r hr).ne')
  rw [ratOne, padicValRat.one] at values
  simpa only [padicValRat.zpow] using values.symm

private theorem padicValRat_large_ratio {p x y : ℕ} [Fact p.Prime] (small : p ≤ 5)
    (xp : 0 < largePart x) (yp : 0 < largePart y) :
    padicValRat p ((largePart x : ℚ) / largePart y) = 0 := by
  rw [padicValRat.div (by exact_mod_cast xp.ne') (by exact_mod_cast yp.ne')]
  simp only [padicValRat.of_nat, ← Nat.factorization_def _ (Fact.out : p.Prime),
    largePart_factorization_lt small, 𝔥, sub_zero]

private def smallPrime (r : ℕ) : ℕ := if r = 1 then 2 else if r = 2 then 3 else 5

private theorem smallPrime_prime (r : ℕ) : (smallPrime r).Prime := by
  unfold smallPrime
  split <;> try decide
  split <;> decide

private theorem smallPrime_bounds (r : ℕ) : 2 ≤ smallPrime r ∧ smallPrime r ≤ 5 := by
  unfold smallPrime
  split <;> try decide
  split <;> decide

private theorem smallPrime_injective {r t : ℕ} (hr : r ∈ Icc 1 3) (ht : t ∈ Icc 1 3)
    (same : smallPrime r = smallPrime t) : r = t := by
  obtain ⟨_, _⟩ := mem_Icc.mp hr
  obtain ⟨_, _⟩ := mem_Icc.mp ht
  interval_cases r <;> interval_cases t <;> simp [smallPrime] at *

private def formNumer (x r : ℕ) : ℕ := if r = 4 then largePart x else smallPrime r
private def formDenom (y r : ℕ) : ℕ := if r = 4 then largePart y else 1
private def formBase (x y r : ℕ) : ℚ := (formNumer x r : ℚ) / formDenom y r

private theorem form_independent {x y n : ℕ} (shape : n = 3 ∨ n = 4)
    (xp : 0 < largePart x) (yp : 0 < largePart y)
    (different : n = 4 → largePart x ≠ largePart y) (c : ℕ → ℤ)
    (relation : ∑ r ∈ Icc 1 n, (c r : ℝ) * 𝒞 ((formNumer x r : ℝ) / formDenom y r) = 0) : ∀ r ∈ Icc 1 n, c r = 0 := by
  let f := formBase x y
  have baseSmall (r : ℕ) (hr : r ≠ 4) : f r = (smallPrime r : ℚ) := by
    simp [f, formBase, formNumer, formDenom, hr]
  have baseBig : f 4 = (largePart x : ℚ) / largePart y := by simp [f, formBase, formNumer, formDenom]
  have positive (r : ℕ) (_ : r ∈ Icc 1 n) : 0 < f r := by
    by_cases eq : r = 4
    · rw [eq, baseBig]
      exact div_pos (by exact_mod_cast xp) (by exact_mod_cast yp)
    · rw [baseSmall r eq]
      exact_mod_cast (smallPrime_prime r).pos
  have rel : ∑ r ∈ Icc 1 n, (c r : ℝ) * 𝒞 (f r) = 0 := by
    simpa only [f, formBase, 𝕞, 𝔒] using relation
  have fixed (t : ℕ) (ht : t ∈ Icc 1 3) : c t = 0 := by
    let p := smallPrime t
    let _ : Fact p.Prime := ⟨smallPrime_prime t⟩
    have ht' : t ∈ Icc 1 n := by
      obtain ⟨tl, th⟩ := mem_Icc.mp ht
      exact mem_Icc.mpr ⟨tl, by omega⟩
    have enforce : ∑ r ∈ Icc 1 n, c r * padicValRat p (f r) = 0 :=
      log_relation_valuation (p := p) (Icc 1 n) f c positive rel
    have v (r : ℕ) (hr : r ∈ Icc 1 n) : padicValRat p (f r) = if r = t then 1 else 0 := by
      obtain ⟨rlo, rhi⟩ := mem_Icc.mp hr
      obtain ⟨tlo, thi⟩ := mem_Icc.mp ht
      by_cases eq : r = 4
      · rw [eq, baseBig, if_neg (by omega)]
        exact padicValRat_large_ratio (smallPrime_bounds t).2 xp yp
      · have hr' : r ∈ Icc 1 3 := mem_Icc.mpr ⟨rlo, by omega⟩
        rw [baseSmall r eq]
        by_cases same : r = t
        · subst r
          rw [if_pos rfl]
          exact padicValRat.self (smallPrime_prime t).one_lt
        · rw [if_neg same, padicValRat.of_nat]
          let _ : Fact (smallPrime r).Prime := ⟨smallPrime_prime r⟩
          have ne : p ≠ smallPrime r := fun he => same (smallPrime_injective hr' ht he.symm)
          rw [padicValNat_primes ne, 𝔥]
    calc
      c t = ∑ r ∈ Icc 1 n, (if r = t then c t else 0) := by simp [ht']
      _ = ∑ r ∈ Icc 1 n, c r * padicValRat p (f r) := by
        apply sum_congr rfl
        intro r hr
        rw [v r hr]
        split <;> simp_all
      _ = 0 := enforce
  intro r hr
  by_cases hr3 : r ∈ Icc 1 3
  · exact fixed r hr3
  · obtain ⟨rlo, rhi⟩ := mem_Icc.mp hr
    have rfour : r = 4 := by
      by_contra ne
      exact hr3 (mem_Icc.mpr ⟨rlo, by omega⟩)
    have nfour : n = 4 := by omega
    have isolate : ∑ j ∈ Icc 1 n, (c j : ℝ) * 𝒞 (f j) = (c r : ℝ) * 𝒞 (f r) := by
      apply sum_eq_single_of_mem r hr
      intro j hj ne
      obtain ⟨jlo, jhi⟩ := mem_Icc.mp hj
      simp [fixed j (mem_Icc.mpr ⟨jlo, by omega⟩)]
    have logNonzero : 𝒞 (f r) ≠ 0 := by
      rw [rfour, baseBig, 𝕞, 𝔒, 𝔒]
      have logHeight := (rational_log_height xp yp (different nfour)).1
      have positive : (0 : ℝ) < (1 : ℝ) / (max (largePart x) (largePart y) : ℕ) := by positivity
      exact abs_pos.mp (positive.trans_le logHeight)
    exact_mod_cast (mul_eq_zero.mp (isolate.symm.trans rel)).resolve_right logNonzero

private theorem form_height_inputs (s : Finset ℕ) (size : s.card ≤ 4) (lim : ℕ) (big : 5 ≤ lim)
    (num den : ℕ → ℕ) (data : ∀ r ∈ s, 0 < num r ∧ 0 < den r ∧ num r ≤ lim ∧ den r ≤ lim ∧ num r ≠ den r) :
    let A := 𝒞 lim
    (1 ≤ 20 * A) ∧
    (∀ r ∈ s, 𝒝 (-(20 * A)) ≤ |𝒞 ((num r : ℝ) / den r)|) ∧
    (∑ r ∈ s, |𝒞 ((num r : ℝ) / den r)|) ≤ 20 * A ∧
    (∑ r ∈ s, 𝒞 (2 * (max (num r) (den r) : ℕ) ^ 3 : ℝ)) ≤ 20 * A := by
  let A := 𝒞 lim
  have lower5 : (1 : ℝ) / 5 ≤ 𝒞 5 := by
    have h := (rational_log_height (x := 5) (y := 1) (by decide) (by decide) (by decide)).1
    simpa [abs_of_nonneg (𝒼 (by norm_num : (1 : ℝ) ≤ 5))] using h
  have log5le : 𝒞 5 ≤ A := 𝒳 (by norm_num) (by exact_mod_cast big)
  have log2le : 𝒞 2 ≤ A := 𝒳 (by norm_num)
    (by exact_mod_cast (show 2 ≤ lim by omega))
  have Ap : 0 < A := by linarith only [lower5, log5le]
  have smallLog (r : ℕ) (hr : r ∈ s) : |𝒞 ((num r : ℝ) / den r)| ≤ A := by
    obtain ⟨np, dp, nl, dl, ne⟩ := data r hr
    have p : (0 : ℝ) < (max (num r) (den r) : ℕ) := by
      exact_mod_cast np.trans_le (le_max_left (num r) (den r))
    exact (rational_log_height np dp ne).2.trans (𝒳 p (by exact_mod_cast max_le nl dl))
  have heightLog (r : ℕ) (hr : r ∈ s) : 𝒞 (2 * (max (num r) (den r) : ℕ) ^ 3 : ℝ) ≤ 4 * A := by
    obtain ⟨np, dp, nl, dl, ne⟩ := data r hr
    have p : (0 : ℝ) < (max (num r) (den r) : ℕ) := by
      exact_mod_cast np.trans_le (le_max_left (num r) (den r))
    have h := 𝒳 p (show (max (num r) (den r) : ℕ) ≤ (lim : ℝ) by exact_mod_cast max_le nl dl)
    rw [𝒯 (by norm_num) (by positivity), 𝒻]
    change 𝒞 2 + (3 : ℝ) * 𝒞 (max (num r) (den r) : ℕ) ≤ 4 * A
    linarith only [h, log2le]
  refine ⟨by linarith only [lower5, log5le], ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨np, dp, nl, dl, ne⟩ := data r hr
    have p : (0 : ℝ) < (max (num r) (den r) : ℕ) := by
      exact_mod_cast np.trans_le (le_max_left (num r) (den r))
    have h := 𝒳 p (show (max (num r) (den r) : ℕ) ≤ (lim : ℝ) by exact_mod_cast max_le nl dl)
    calc
      _ ≤ 𝒝 (-𝒞 (max (num r) (den r) : ℕ)) := 𝒬.mpr (by linarith only [h, Ap])
      _ = (1 : ℝ) / (max (num r) (den r) : ℕ) := by rw [𝓦, 𝒾 p, one_div]
      _ ≤ _ := (rational_log_height np dp ne).1
  · have h := sum_le_sum smallLog
    rw [sum_const, nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (size.trans (by decide : (4 : ℕ) ≤ 20))) Ap.le)
  · have h := sum_le_sum heightLog
    rw [sum_const, nsmul_eq_mul] at h
    have hr := mul_le_mul_of_nonneg_right (show (s.card : ℝ) ≤ 4 by exact_mod_cast size) (by positivity : 0 ≤ 4 * A)
    exact h.trans (hr.trans (by linarith only [Ap]))

private def formCoeffs (x y r : ℕ) : ℤ :=
  if r = 4 then 1 else (x.factorization (smallPrime r) : ℤ) - y.factorization (smallPrime r)

private theorem form_sum {x y n : ℕ} (xp : 0 < x) (yp : 0 < y) (shape : n = 3 ∨ n = 4)
    (same : n = 3 → largePart x = largePart y) :
    ∑ r ∈ Icc 1 n, (formCoeffs x y r : ℝ) * 𝒞 ((formNumer x r : ℝ) / formDenom y r) = 𝒞 ((x : ℝ) / y) := by
  have lx : 0 < largePart x := 𝓏 (largePart_dvd x) xp
  have ly : 0 < largePart y := 𝓏 (largePart_dvd y) yp
  rw [𝓥 (by exact_mod_cast xp.ne') (by exact_mod_cast yp.ne'), log_decomposition xp, log_decomposition yp]
  rcases shape with rfl | rfl
  · rw [show Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide, same rfl]
    simp [formCoeffs, formNumer, formDenom, smallPrime, 𝓠]
    ring1
  · rw [show Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide]
    simp [formCoeffs, formNumer, formDenom, smallPrime, 𝓠, 𝓥 (show (largePart x : ℝ) ≠ 0 by exact_mod_cast lx.ne')
        (show (largePart y : ℝ) ≠ 0 by exact_mod_cast ly.ne')]
    ring1

private theorem factorization_le_log_height {x p Y : ℕ} (xp : 0 < x) (p2 : 2 ≤ p) (upper : x ≤ Y) :
    (x.factorization p : ℝ) ≤ 𝒞 Y / 𝒞 2 := by
  have h : p ^ x.factorization p ≤ Y := (𝔤 xp (Nat.ordProj_dvd x p)).trans upper
  have ppos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have logPow := 𝒳 (pow_pos ppos (x.factorization p))
    (by exact_mod_cast h : (p : ℝ) ^ x.factorization p ≤ (Y : ℝ))
  rw [𝒻] at logPow
  have castP : (2 : ℝ) ≤ p := by exact_mod_cast p2
  have logBase := 𝒳 (by norm_num : (0 : ℝ) < 2) castP
  exact (le_div_iff₀ (𝕛 (by norm_num : (1 : ℝ) < 2))).mpr
    ((mul_le_mul_of_nonneg_left logBase (𝒡 _)).trans logPow)

private theorem smooth_log_bound_at_size (ranks : ℕ) (shape : ranks = 3 ∨ ranks = 4) :
    ∃ (K : ℝ) (degree : ℕ), 0 < K ∧ 0 < degree ∧ ∀ {u v m n : ℕ},
      Smooth u → Smooth v → 0 < m → 0 < n → m * u ≠ n * v →
      (ranks = 3 → largePart (m * u) = largePart (n * v)) →
      (ranks = 4 → largePart (m * u) ≠ largePart (n * v)) →
      let x := m * u
      let y := n * v
      let A := 𝒞 (max 5 (m * n) : ℕ)
      let Z := 𝒞 (max x y : ℕ)
      (-K * A ^ degree * (1 + 𝒞 (max 1 Z))) ≤ 𝒞 (𝒞 (((max x y : ℕ) : ℝ) / ((min x y : ℕ) : ℝ))) := by
  obtain ⟨K, degree, Kpos, degreePos, estimate⟩ := lowerBound_nonzero_rational_logs ranks (by omega)
  let J := (2 : ℝ) + 1 / 𝒞 2
  have log2pos : 0 < 𝒞 2 := 𝕛 (by norm_num)
  have divLog : 0 < (1 : ℝ) / 𝒞 2 := one_div_pos.mpr log2pos
  have Jbig : 1 ≤ J := by dsimp only [J]; linarith
  have Jpos : 0 < J := zero_lt_one.trans_le Jbig
  refine ⟨K * (20 : ℝ) ^ degree * J, degree, by positivity, degreePos, ?_⟩
  intro u v m n us vs mp np unequal same different
  let x := m * u
  let y := n * v
  let lim := max 5 (m * n)
  let A := 𝒞 lim
  let H := max x y
  let Z := 𝒞 H
  let B := (2 : ℝ) + Z / 𝒞 2
  have xp : 0 < x := 𝓍 mp us.1
  have yp : 0 < y := 𝓍 np vs.1
  have hxp : 0 < largePart x := 𝓏 (largePart_dvd x) xp
  have hyp : 0 < largePart y := 𝓏 (largePart_dvd y) yp
  have lxb : largePart x ≤ lim := by
    rw [show largePart x = largePart m from largePart_mul_smooth mp us]
    exact (𝔤 mp (largePart_dvd m)).trans ((𝓒 m np).trans (le_max_right _ _))
  have lyb : largePart y ≤ lim := by
    rw [show largePart y = largePart n from largePart_mul_smooth np vs]
    exact (𝔤 np (largePart_dvd n)).trans ((𝓘 n mp).trans (le_max_right _ _))
  have Znonneg : 0 ≤ Z := 𝒼 (by exact_mod_cast xp.trans_le (le_max_left x y))
  have Bbig : 2 ≤ B := le_add_of_nonneg_right (div_nonneg Znonneg log2pos.le)
  have Bpos : 0 < B := (by norm_num : (0 : ℝ) < 2).trans_le Bbig
  have card : (Icc 1 ranks).card ≤ 4 := by rw [𝓋]; omega
  have bounds (r : ℕ) (hr : r ∈ Icc 1 ranks) :
      0 < formNumer x r ∧ 0 < formDenom y r ∧ formNumer x r ≤ lim ∧ formDenom y r ≤ lim ∧
        formNumer x r ≠ formDenom y r := by
    by_cases eq : r = 4
    · have size := (mem_Icc.mp hr).2
      simp only [eq, formNumer, formDenom, if_true]
      exact ⟨hxp, hyp, lxb, lyb, different (by omega)⟩
    · have small := smallPrime_bounds r
      simp only [formNumer, formDenom, if_neg eq]
      exact ⟨(by omega), by decide, small.2.trans (le_max_left _ _), by dsimp [lim]; omega, by omega⟩
  have bBound (r : ℕ) : |(formCoeffs x y r : ℝ)| ≤ B := by
    by_cases eq : r = 4
    · simpa only [eq, formCoeffs, if_true, 𝔐, abs_one] using ((by norm_num : (1 : ℝ) ≤ 2).trans Bbig)
    · have xb := factorization_le_log_height xp (smallPrime_bounds r).1 (le_max_left x y)
      have yb := factorization_le_log_height yp (smallPrime_bounds r).1 (le_max_right x y)
      have bounded : |(x.factorization (smallPrime r) : ℝ) - y.factorization (smallPrime r)| ≤ Z / 𝒞 2 := by
        apply abs_le.mpr
        exact ⟨by linarith only [yb, 𝒡 (α := ℝ) (x.factorization (smallPrime r))],
          by linarith only [xb, 𝒡 (α := ℝ) (y.factorization (smallPrime r))]⟩
      simpa only [formCoeffs, if_neg eq, Int.cast_sub, 𝓯] using
        bounded.trans (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2))
  obtain ⟨Mbig, lower, logSum, ht⟩ := form_height_inputs (Icc 1 ranks) card lim (le_max_left _ _)
    (formNumer x) (formDenom y) bounds
  have sum := form_sum xp yp shape same
  have notZero : (∑ r ∈ Icc 1 ranks, (formCoeffs x y r : ℝ) * 𝒞 ((formNumer x r : ℝ) / formDenom y r)) ≠ 0 := by
    rw [sum]
    have h := (rational_log_height xp yp unequal).1
    have pos : (0 : ℝ) < (1 : ℝ) / (max x y : ℕ) := by positivity
    exact abs_pos.mp (pos.trans_le h)
  have result := estimate (formNumer x) (formDenom y) (formCoeffs x y) (20 * A) B Mbig Bbig
    (fun r hr => ⟨(bounds r hr).1, (bounds r hr).2.1, bBound r⟩)
    (form_independent shape hxp hyp different) lower logSum ht notZero
  rw [sum, nat_log_ratio_abs xp yp] at result
  have major : B ≤ J * max 1 Z := by
    have term := mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) Z) divLog.le
    have constant := mul_le_mul_of_nonneg_left (le_max_left (1 : ℝ) Z) (by norm_num : 0 ≤ (2 : ℝ))
    dsimp only [B, J]
    simp only [div_eq_mul_inv, one_mul] at term ⊢
    nlinarith only [term, constant]
  have logB := 𝒳 Bpos major
  rw [𝒯 Jpos.ne' (by positivity)] at logB
  have logMax : 0 ≤ 𝒞 (max 1 Z) := 𝒼 (le_max_left _ _)
  have logJ : 𝒞 J ≤ J := (𝒽 Jpos).trans (by linarith)
  have packed : 𝒞 B ≤ J * (1 + 𝒞 (max 1 Z)) := by
    have scaled := mul_le_mul_of_nonneg_right Jbig logMax
    nlinarith only [logB, logJ, scaled]
  have MB : 0 ≤ 20 * A := zero_le_one.trans Mbig
  have scaled := mul_le_mul_of_nonneg_left packed (mul_nonneg Kpos.le (pow_nonneg MB degree))
  rw [mul_pow] at scaled result
  change -(K * (20 : ℝ) ^ degree * J) * A ^ degree * (1 + 𝒞 (max 1 Z)) ≤ _
  nlinarith only [scaled, result]

/-- The formalized explicit Baker estimate supplies the remaining input
to the complete recurrence proof. -/
theorem polynomialLogSmoothBound_of_baker : PolynomialLogSmoothBound := by
  obtain ⟨K3, d3, p3, d3p, three⟩ := smooth_log_bound_at_size 3 (Or.inl rfl)
  obtain ⟨K4, d4, p4, d4p, four⟩ := smooth_log_bound_at_size 4 (Or.inr rfl)
  let degree := max d3 d4
  refine ⟨K3 + K4, degree, add_pos p3 p4, d3p.trans_le (le_max_left _ _), ?_⟩
  intro u v m n us vs mp np unequal
  let A := 𝒞 (max 5 (m * n) : ℕ)
  let Z := 𝒞 (max (m * u) (n * v) : ℕ)
  have Aone : 1 ≤ A := by
    have bound := 𝒳 (by norm_num : (0 : ℝ) < 5)
      (by exact_mod_cast le_max_left 5 (m * n) : (5 : ℝ) ≤ (max 5 (m * n) : ℕ))
    have lower := Ģ
    linarith
  have nonneg : 0 ≤ 1 + 𝒞 (max 1 Z) := by
    linarith [𝒼 (le_max_left 1 Z)]
  have cost (K : ℝ) (d : ℕ) (Kp : 0 < K) (le : K ≤ K3 + K4) (dle : d ≤ degree) :
      -(K3 + K4) * A ^ degree * (1 + 𝒞 (max 1 Z)) ≤ -K * A ^ d * (1 + 𝒞 (max 1 Z)) := by
    have power := pow_le_pow_right₀ Aone dle
    have hs := mul_le_mul_of_nonneg_right
      (mul_le_mul le power (pow_nonneg (zero_le_one.trans Aone) _) (add_nonneg p3.le p4.le)) nonneg
    nlinarith only [hs]
  by_cases same : largePart (m * u) = largePart (n * v)
  · exact (cost K3 d3 p3 (le_add_of_nonneg_right p4.le) (le_max_left _ _)).trans
      (three us vs mp np unequal (fun _ => same) (fun h => False.elim ((by decide : 3 ≠ 4) h)))
  · exact (cost K4 d4 p4 (le_add_of_nonneg_left p3.le) (le_max_right _ _)).trans
      (four us vs mp np unequal (fun h => False.elim ((by decide : 4 ≠ 3) h)) (fun _ => same))

end A117339Separation

end

theorem OMA.solution : OMA.R_oeis_a117339_R3_H1_R1.H1 :=
  A117339Separation.polynomialLogSmoothBound_of_baker
