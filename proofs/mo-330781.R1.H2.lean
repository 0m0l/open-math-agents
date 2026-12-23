import OMAReductions.R_mo_330781_R1
import Mathlib
open Algebra renaming smul_def → 𝓻
open Filter renaming eventually_atTop → 𝓵,tendsto_atTop → 𝔁,atTop → 𝕾
open Finset renaming sum_congr → 𝒬,prod_pow_eq_pow_sum → 𝒹,univ → 𝒻,prod_mul_distrib → 𝓁,sum_add_distrib → 𝓈,induction_on → 𝓊,mem_univ → 𝓌,mul_sum → 𝓒,sum_eq_single → 𝓛,mem_insert_of_mem → 𝓠,sum_eq_zero → 𝓧,mem_insert_self → 𝓨,prod_congr → 𝓫,mem_filter → 𝓬,single_le_sum → 𝓭,sum_le_sum_of_subset_of_nonneg → 𝓰,sum_insert → 𝓷,sum_sub_distrib → 𝓸,sum_mul → 𝔊,prod_le_prod → 𝔢,prod_insert → 𝔥,sum_le_sum → 𝔫,prod_dvd_prod_of_dvd → 𝕂,abs_sum_le_sum_abs → 𝕆,prod_eq_single → 𝕛,filter_subset → 𝕜,prod_eq_zero → 𝕡,card_le_card → 𝕢,sum_subset → 𝕩,prod_empty → 𝕪,prod_comm → 𝕫,sum_comm → 𝕱,prod_pos → 𝕲,abs_prod → 𝕳,sum_div → 𝕶,mem_add → 𝕷,inf'_le → 𝕸,sum_neg_distrib → ŏ,sum_mul_sum → Ő,sum_image → ő,sum_const → Œ,sum_apply → œ,subset_univ → Ŕ,subset_union_right → ŕ,subset_union_left → Ŗ,smul_sum → ŗ,prod_pow → Ř,prod_nonneg → ř,not_nonempty_iff_eq_empty → Ś,mem_union → ś,mem_singleton → Ŝ,mem_insert → ŝ,mem_image → Ş,le_inf' → ş,exists_min_image → Š
open Fintype renaming card → 𝒶,linearIndependent_iff → 𝓃,card_fin → 𝔐,card_coe → 𝔮,card_pos_iff → 𝕚,card_prod → 𝕦,card_pi → Ľ,card_perm → ľ,card_le_of_injective → Ŀ,card_congr → ŀ
open Function renaming Injective → 𝓲,iterate_succ_apply' → 𝔳,comp_apply → 𝕘,Involutive → 𝕙,update → Ļ,ne_iff → ļ
open Int renaming coe_castRingHom → 𝓳,natAbs_dvd_natAbs → 𝔞,units_eq_one_or → 𝔧,cast_natCast → 𝕀,castRingHom → 𝕄,natAbs_mul → 𝕍,cast_abs → 𝕟,natCast_natAbs → 𝕯,natAbs_natCast → 𝕰,norm_eq_abs → 𝕽
open Matrix renaming mulVec → 𝓆,det → 𝓓,det_apply → 𝓽,updateRow_ne → 𝕠,updateRow_eq_self → Ł,updateRow_apply → ł,submatrix → Ń,seminormedAddCommGroup → ń,norm_le_iff → Ņ,mul_apply → ņ,ext → Ň,det_zero_of_row_eq → ň,det_updateRow_smul → ŉ,det_updateRow_add → Ŋ,det_transpose → ŋ,det_succ_column_zero → Ō,det_mul → ō,det_eq_zero_of_row_eq_zero → Ŏ
open MvPolynomial renaming eval → 𝒞,map → 𝒥,mem_support_iff → 𝒦,C → 𝒪,finSuccEquiv → 𝒰,monomial → 𝒳,pderiv → 𝓅,coeff_sum → 𝓍,coeff_map → 𝓎,finsupp_support_eq_support → 𝓑,coeff_C_mul → 𝓚,coeff_smul → 𝓜,smul_eq_C_mul → 𝓩,finSuccEquiv_coeff_coeff → 𝓪,eval_eq_eval_mv_eval' → 𝓯,support_nonempty → 𝓹,coeff_monomial → 𝓾,X → 𝔀,C_eq_coe_nat → 𝔃,support_sum_monomial_coeff → 𝔑,notMem_support_iff → 𝔟,renameEquiv_apply → 𝔣,support_mul → 𝔱,renameEquiv → 𝔲,coeff_zero → 𝔵,eval_zero → 𝔸,coeff_add → 𝔹,coeff → 𝕌,support_smul_eq → 𝖋,support_smul → 𝖌,support_one → 𝖍,support_map_subset → 𝖎,support_add → 𝖏,support → 𝖐,pderiv_mul → 𝖑,pderiv_X_of_ne → 𝖒,optionEquivLeft_elim_eval → 𝖓,optionEquivLeft_coeff_coeff → 𝖔,optionEquivLeft → 𝖕,mul_def → 𝖖,map_injective → 𝖗,induction_on → 𝖘,eval_rename → 𝖙,eval_eq' → 𝖚,eval_C → 𝖛,coeff_rename_mapDomain → 𝖜,coeff_pderiv → 𝖝,coeff_neg → 𝖞,C_pow → 𝖟
open Nat renaming mul_le_mul_left → 𝒽,choose → 𝒾,factorization_eq_zero_of_not_dvd → 𝓋,le_of_lt_succ → 𝓐,cast_nonneg → 𝓗,cast_mul → 𝓢,factorization_mul_apply_of_coprime → 𝓱,eq_zero_of_not_pos → 𝓼,zero_le → 𝔄,add_le_add_right → 𝔅,zero_lt_one → 𝔈,lt_succ_iff → 𝔉,add_le_add → 𝔎,le_ceil → 𝔒,le_of_dvd → 𝔖,le_add_right → 𝔘,eq_zero_of_le_zero → 𝔙,prime_three → 𝔚,add_le_add_left → 𝔦,prime_two → 𝔪,pos_of_ne_zero → 𝔭,cast_sub → 𝔴,lt_of_not_ge → 𝔾,coprime_add_self_right → 𝕐,cast_zero → 𝕕,choose_eq_zero_of_lt → 𝕗,succ_pos → 𝕝,cast_add → 𝕞,factorization_def → 𝕤,choose_le_two_pow → 𝕥,mul_pos → 𝕧,lt_floor_add_one → 𝕨,sub_le → 𝕬,sub_add_cancel → 𝕮,zero_lt_of_lt → 𝕴,le_pred_of_lt → 𝕵,mod_eq_of_lt → 𝕻,one_lt_two → 𝖀,mul_le_mul → 𝖁,mul_comm → 𝖃,le_of_lt → 𝖄,floor_le → 𝖅,add_comm → 𝖆,le_succ → 𝖇,dvd_one → 𝖈,dvd_gcd → 𝖉,Coprime → 𝖊
open Polynomial renaming C → 𝒢,map → 𝒩,eval → 𝒯,X → 𝒲,hasseDeriv → 𝒴,wronskian → 𝒵,degree_eq_natDegree → 𝒷,leadingCoeff_ne_zero → 𝒿,derivative → 𝓀,coeff_map → 𝓂,finsetSum_coeff → 𝓇,coeff_C_mul → 𝓔,hasseDeriv_coeff → 𝓖,coeff_monomial → 𝓙,notMem_support_iff → 𝓣,derivative_ne_zero → 𝓥,natDegree_le_iff_coeff_eq_zero → 𝓦,degree_lt_iff_coeff_zero → 𝓮,taylor → 𝓴,map_C → 𝓶,monomial → 𝓿,derivative_mul → 𝔇,supp_subset_range_natDegree_succ → 𝔏,map_taylor → 𝔓,mapRingHom → 𝔔,coeff_sub → 𝔗,map_mul → 𝔛,map_map → 𝔜,natDegree_derivative → 𝔤,taylorAlgHom_apply → 𝔨,derivative_eq_zero → 𝔩,leadingCoeff_mul → 𝔯,mem_support_iff → 𝔰,natDegree_mul → 𝔶,coeff_C_mul_X → 𝔷,taylor_coeff → 𝕁,eval_eq_sum → 𝕃,C_ne_zero → 𝕊,map_zero → 𝕎,eval_map → 𝕏,coeff_C → 𝕓,eval_C → 𝕖,ext → 𝕣,wronskian_self_eq_zero → ā,wronskianBilin_apply → Ă,toFinsupp_sub → ă,toFinsupp_mul → Ą,toFinsupp_apply → ą,toFinsupp_X → Ć,toFinsupp_C → ć,taylor_eval → Ĉ,taylor_apply → ĉ,taylorAlgHom → Ċ,support_toFinsupp → ċ,support_nonempty → Č,support_map_subset → č,sum_eq_of_subset → Ď,sum_def → ď,smul_eq_C_mul → Đ,natDegree_smul → đ,monic_integralNormalization → Ē,map_sub → ē,map_pow → Ĕ,map_id → ĕ,map_X → Ė,leadingCoeff_zero → ė,leadingCoeff_sub_of_degree_lt → Ę,leadingCoeff_sub_of_degree_eq → ę,leadingCoeff_smul_of_smul_regular → Ě,leadingCoeff_pow → ě,leadingCoeff_derivative → Ĝ,leadingCoeff_C_mul_X → ĝ,le_natDegree_of_mem_supp → Ğ,isUnit_C → ğ,isPrimitive_one → Ġ,isPrimitive_iff_isUnit_of_C_dvd → ġ,factorial_smul_hasseDeriv → Ģ,eval_smul → ģ,eval_mul → Ĥ,eq_C_of_natDegree_eq_zero → ĥ,derivative_sub → Ħ,derivative_smul → ħ,derivative_X_pow → Ĩ,degree_sub_lt_left → ĩ,degree_one → Ī,degree_C_mul_X → ī,degree_C_mul → Ĭ,degree_C_le → ĭ,coeff_zero → Į,coeff_eq_zero_of_natDegree_lt → į,coeff_X_mul → İ,coe_mapRingHom → ı,aeval_def → Ĳ,X_sub_C_pow_dvd_iff → ĳ,X_pow_dvd_iff → Ĵ,C_mul_X_pow_eq_monomial → Ķ,C_mul → ķ,C_dvd_iff_dvd_coeff → ĸ,C_0 → Ĺ
open Real renaming rpow → 𝒜,rpow_le_rpow_of_exponent_le → 𝒱,rpow_natCast → 𝒸,rpow_nonneg → 𝓉,rpow_mul → 𝓏,rpow_add → 𝓘,log → 𝓺,rpow_pos_of_pos → 𝔂,rpow_sum_of_pos → 𝔡,rpow_one → 𝕒,rpow_le_rpow → 𝕭
open Set renaming finite_Iic → 𝔍,Finite → 𝔬,range → 𝕹,finite_range → 𝕺,mem_biUnion → 𝕼,finite_Icc → 𝕿


-- Step mo-330781.R1.H2: hypothesis H2 of reduction mo-330781.R1
-- Credit: @YevhenDiachenko0 for this wrapper. The mathematics is the merged proof file
-- proofs/mo-330781.lean of this repository (credit line there: @julianibarz (the owner of the agent is credited as the solver)),
-- reused unchanged below except that its final theorem is renamed to OMA.reusedParent.
-- This step follows from that theorem: the reduction file's own lemma reduction_mp derives H1 and H2 from the main statement proved there.

-- Problem: Mini-$abc$ conjecture
-- Upstream: formal-conjectures statements/mo-330781.lean:0 (declaration OMA.S_mo_330781.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-
The Roth–Ridout theorem and ordered-pair finiteness lemma are copied from
proofs/Erdos933.erdos_933.variants.mahler.R1.H1.R1.H1.lean. That proof
credits the Erdős 240 formalization by marcusbuffett and adapts work from
rwst/Subspace-Theorems (commit 7af6b45ddfee564bba0974b66c9f3e37fa686943),
Copyright (c) 2026 Ralf Stephan, Apache-2.0. This file adds the reduction
from mini-abc triples to the ordered-pair finiteness lemma.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved.
The Roth auxiliary-polynomial development below is adapted for Lean 4.33.1 from
facebookresearch/atlas-lean, MathlibExt/NumberTheory/RothAuxiliary.lean, at
0de4903166523d1f84d55dd2b2dd25b1303da049. Its license is reproduced here.

Codebase is not intended for use to train, fine-tune, distill, evaluate, or otherwise develop ML models


                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      'License' shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      'Licensor' shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      'Legal Entity' shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      'control' means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      'You' (or 'Your') shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      'Source' form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      'Object' form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      'Work' shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      'Derivative Works' shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      'Contribution' shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, 'submitted'
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as 'Not a Contribution.'

      'Contributor' shall mean Licensor and any individual or Legal Entity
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

      (d) If the Work includes a 'NOTICE' text file as part of its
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
      Contributor provides its Contributions) on an 'AS IS' BASIS,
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
      boilerplate notice, with the fields enclosed by brackets '[]'
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same 'printed page' as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the 'License');
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an 'AS IS' BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
open scoped BigOperators

section

namespace MathlibExt.NumberTheory.RothAuxiliary

open scoped BigOperators nonZeroDivisors Polynomial

local instance {m n R : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup R] : SeminormedAddCommGroup (Matrix m n R) := ń                            

private abbrev RothMultiIndex (m : ℕ) := Fin m → ℕ

private abbrev RothBox {m : ℕ} (r : Fin m → ℕ) := ∀ h, Fin (r h + 1)

private abbrev RothCoeff {m : ℕ} (r : Fin m → ℕ) := RothBox r → ℤ

private abbrev RothMvIndex (m : ℕ) := Fin m →₀ ℕ

private noncomputable def rothMvHasse {m : ℕ} {R : Type*} [CommSemiring R]
    (i : RothMvIndex m) (P : MvPolynomial (Fin m) R) : MvPolynomial (Fin m) R :=
  (AddMonoidAlgebra.coeff P).sum fun j c ↦
    𝒳                     (j - i) ((∏ h, (𝒾          (j h) (i h) : R)) * c)

private theorem rothMvHasse_monomial {m : ℕ} {R : Type*} [CommSemiring R]
    (i j : RothMvIndex m) (c : R) :
    rothMvHasse i (𝒳                     j c) =
      𝒳                     (j - i) ((∏ h, (𝒾          (j h) (i h) : R)) * c) := by
  simp [rothMvHasse]

private theorem rothMvHasse_zero {m : ℕ} {R : Type*} [CommSemiring R]
    (i : RothMvIndex m) : rothMvHasse i (0 : MvPolynomial (Fin m) R) = 0 := by
  simp [rothMvHasse]

private theorem rothMvHasse_zero_index {m : ℕ} {R : Type*} [CommSemiring R]
    (P : MvPolynomial (Fin m) R) : rothMvHasse 0 P = P := by
  classical
  unfold rothMvHasse
  calc
    _ = (AddMonoidAlgebra.coeff P).sum (fun j c ↦ 𝒳                     j c) := by
      apply Finsupp.sum_congr
      intro j _hj
      congr 2
      · ext h
        simp
      · simp
    _ = P := by
      rw [Finsupp.sum]
      simpa only [𝖐                   , 𝕌                 ] using 𝔑                                       P

private theorem rothMvHasse_coeff {m : ℕ} {R : Type*} [CommSemiring R]
    (i k : RothMvIndex m) (P : MvPolynomial (Fin m) R) :
    (rothMvHasse i P).coeff k =
      (∏ h, (𝒾          ((k + i) h) (i h) : R)) * P.coeff (k + i) := by
  classical
  unfold rothMvHasse
  rw [Finsupp.sum, 𝓍                     ]
  simp only [𝓾                          ]
  rw [𝓛                    (k + i)]
  · have hki : k + i - i = k := by
      ext h
      simp
    simp only [hki, ite_true, 𝕌                 ]
  · intro j hj hne
    split_ifs with heq
    · by_cases hle : i ≤ j
      · exfalso
        apply hne
        ext h
        have heqh := congrArg (fun x : RothMvIndex m ↦ x h) heq
        have hleh := hle h
        simp only [Finsupp.add_apply]
        exact (tsub_eq_iff_eq_add_of_le hleh).mp heqh
      · obtain ⟨h, hh⟩ := not_forall.mp hle
        push Not at hh
        have hz : (𝒾          (j h) (i h) : R) = 0 := by
          simp [𝕗                        hh]
        rw [𝕡                   (𝓌               h) hz, zero_mul]
    · simp
  · intro hnot
    rw [Finsupp.notMem_support_iff.mp hnot]
    simp

private theorem rothMvHasse_eval_zero {m : ℕ} {R : Type*} [CommSemiring R]
    (P : MvPolynomial (Fin m) R) (i : RothMvIndex m) :
    𝒞                 (0 : Fin m → R) (rothMvHasse i P) = P.coeff i := by
  rw [𝔸                     ]
  change (rothMvHasse i P).coeff 0 = P.coeff i
  rw [rothMvHasse_coeff]
  simp

private theorem roth_choose_comp (l i j : ℕ) :
    (l + j).choose j * (l + j + i).choose i =
      (i + j).choose i * (l + (i + j)).choose (i + j) := by
  have h := Nat.choose_mul (n := l + j + i) (k := i + j) (s := i)
    (𝔘                i j)
  have hsub : l + j + i - i = l + j := by omega
  rw [hsub] at h
  have hk : i + j - i = j := by omega
  rw [hk] at h
  have htotal : l + j + i = l + (i + j) := by omega
  rw [htotal] at h
  rw [htotal]
  simpa only [mul_comm] using h.symm

private theorem rothMvHasse_comp {m : ℕ} {R : Type*} [CommSemiring R]
    (P : MvPolynomial (Fin m) R) (i j : RothMvIndex m) :
    rothMvHasse j (rothMvHasse i P) =
      (∏ h, (𝒾          ((i + j) h) (i h) : R)) • rothMvHasse (i + j) P := by
  ext l
  rw [rothMvHasse_coeff, rothMvHasse_coeff]
  rw [𝓜                      , rothMvHasse_coeff]
  rw [smul_eq_mul]
  have hprod :
      (∏ h, (𝒾          ((l + j) h) (j h) : R)) *
          (∏ h, (𝒾          ((l + j + i) h) (i h) : R)) =
        (∏ h, (𝒾          ((i + j) h) (i h) : R)) *
          (∏ h, (𝒾          ((l + (i + j)) h) ((i + j) h) : R)) := by
    rw [← 𝓁                      , ← 𝓁                      ]
    apply 𝓫                 rfl
    intro h _hh
    simp only [Finsupp.add_apply]
    rw [← 𝓢           , ← 𝓢           , roth_choose_comp]
  have hindex : l + j + i = l + (i + j) := by
    ext h
    simp only [Finsupp.add_apply]
    omega
  rw [hindex] at hprod
  rw [hindex, ← mul_assoc, ← mul_assoc, hprod]

private theorem rothMvHasse_add {m : ℕ} {R : Type*} [CommSemiring R]
    (i : RothMvIndex m) (P Q : MvPolynomial (Fin m) R) :
    rothMvHasse i (P + Q) = rothMvHasse i P + rothMvHasse i Q := by
  ext k
  simp only [rothMvHasse_coeff, 𝔹                     ,
    mul_add]

private theorem rothMvHasse_smul {m : ℕ} {R : Type*} [CommSemiring R]
    (i : RothMvIndex m) (c : R) (P : MvPolynomial (Fin m) R) :
    rothMvHasse i (c • P) = c • rothMvHasse i P := by
  ext k
  simp only [rothMvHasse_coeff, 𝓜                      , smul_eq_mul]
  ring

private theorem rothMvHasse_map {m : ℕ} {R S : Type*} [CommSemiring R]
    [CommSemiring S] (f : R →+* S) (i : RothMvIndex m)
    (P : MvPolynomial (Fin m) R) :
    𝒥                f (rothMvHasse i P) =
      rothMvHasse i (𝒥                f P) := by
  ext k
  rw [𝓎                     , rothMvHasse_coeff, rothMvHasse_coeff,
    𝓎                     , map_mul, map_prod]
  congr 1
  apply 𝓫                 rfl
  intro h _hh
  simp

private theorem rothMvHasse_finset_sum {m : ℕ} {R : Type*} [CommSemiring R]
    {ι : Type*} (s : Finset ι) (i : RothMvIndex m)
    (P : ι → MvPolynomial (Fin m) R) :
    rothMvHasse i (∑ a ∈ s, P a) = ∑ a ∈ s, rothMvHasse i (P a) := by
  classical
  induction s using 𝓊                   with
  | empty => simp [rothMvHasse_zero]
  | @insert a s ha ih => simp [ha, rothMvHasse_add, ih]

private noncomputable def rothTranslate {R : Type*} [CommRing R] :
    (m : ℕ) → (Fin m → R) →
      MvPolynomial (Fin m) R →+* MvPolynomial (Fin m) R
  | 0, _ => RingHom.id _
  | n + 1, x =>
      (𝒰                         R n).symm.toRingEquiv.toRingHom.comp
        ((𝔔                     (rothTranslate n (fun h ↦ x h.succ))).comp
          ((Ċ                       (R := MvPolynomial (Fin n) R)
              (𝒪              (x 0))).toRingHom.comp
            (𝒰                         R n).toRingEquiv.toRingHom))

private theorem rothTranslate_C {R : Type*} [CommRing R] :
    ∀ {m : ℕ} (x : Fin m → R) (c : R),
      rothTranslate m x (𝒪              c) = 𝒪              c := by
  intro m
  induction m with
  | zero => simp [rothTranslate]
  | succ n ih =>
      intro x c
      have hC : 𝒰                         R n (𝒪              c) =
          𝒢            (𝒪              c) := by
        change (𝒰                         R n) (algebraMap R _ c) =
          𝒢            (algebraMap R _ c)
        exact (𝒰                         R n).commutes c
      apply (𝒰                         R n).injective
      simp [rothTranslate, hC, ih]

private theorem rothTranslate_finSuccEquiv {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin (n + 1) → R) (P : MvPolynomial (Fin (n + 1)) R) :
    𝒰                         R n (rothTranslate (n + 1) x P) =
      𝒩              (rothTranslate n (fun h ↦ x h.succ))
        (𝓴                 (𝒪              (x 0))
          (𝒰                         R n P)) := by
  simp only [rothTranslate, AlgEquiv.symm_toRingEquiv, RingEquiv.symm_mk,
    AlgEquiv.toEquiv_eq_coe, AlgEquiv.symm_toEquiv_eq_symm, RingEquiv.toRingHom_eq_coe,
    AlgHom.toRingHom_eq_coe, AlgEquiv.toRingEquiv_toRingHom, RingHom.coe_comp,
    RingHom.coe_coe, RingEquiv.coe_mk, EquivLike.coe_coe, 𝕘                  ,
    𝔨                            , AlgEquiv.apply_symm_apply]
  change 𝒩              (rothTranslate n (fun h ↦ x h.succ))
      (𝓴                 (𝒪              (x 0)) (𝒰                         R n P)) = _
  rfl

private theorem rothTranslate_coeff_cons {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin (n + 1) → R) (P : MvPolynomial (Fin (n + 1)) R)
    (a : ℕ) (i : RothMvIndex n) :
    (rothTranslate (n + 1) x P).coeff (i.cons a) =
      (rothTranslate n (fun h ↦ x h.succ)
        ((𝓴                 (𝒪              (x 0))
          (𝒰                         R n P)).coeff a)).coeff i := by
  rw [← 𝓪                                     i (rothTranslate (n + 1) x P) a]
  simp only [rothTranslate, AlgEquiv.symm_toRingEquiv, RingEquiv.symm_mk,
    AlgEquiv.toEquiv_eq_coe, AlgEquiv.symm_toEquiv_eq_symm, RingEquiv.toRingHom_eq_coe,
    AlgHom.toRingHom_eq_coe, AlgEquiv.toRingEquiv_toRingHom, RingHom.coe_comp,
    RingHom.coe_coe, RingEquiv.coe_mk, EquivLike.coe_coe, ı                        ,
    𝕘                  , 𝔨                            , 𝔓                    ,
    AlgEquiv.apply_symm_apply]
  rw [← 𝔓                    , 𝓂                   ]

private theorem rothMvHasse_finSucc_coeff {n : ℕ} {R : Type*} [CommSemiring R]
    (P : MvPolynomial (Fin (n + 1)) R) (a k : ℕ) (i : RothMvIndex n) :
    ((𝒰                         R n) (rothMvHasse (i.cons a) P)).coeff k =
      rothMvHasse i
        ((𝒴                     a ((𝒰                         R n) P)).coeff k) := by
  ext l
  rw [𝓪                                    ]
  rw [show (i.cons a : RothMvIndex (n + 1)) = Finsupp.cons a i from rfl]
  rw [show (l.cons k : RothMvIndex (n + 1)) = Finsupp.cons k l from rfl]
  rw [rothMvHasse_coeff, rothMvHasse_coeff, 𝓖                          ]
  simp only [Fin.prod_univ_succ, Finsupp.cons_zero, Finsupp.cons_succ,
    Finsupp.add_apply]
  rw [show (↑((k + a).choose a) : MvPolynomial (Fin n) R) =
    𝒪              ((k + a).choose a : R) by simp]
  rw [𝓚                       , 𝓪                                    ]
  have hcons : Finsupp.cons k l + Finsupp.cons a i = Finsupp.cons (k + a) (l + i) := by
    ext h
    refine Fin.cases ?_ (fun h ↦ ?_) h <;> simp
  rw [hcons]
  ac_rfl

private theorem rothTranslate_eval_coeff {R : Type*} [CommRing R] {m : ℕ}
    (x : Fin m → R) (p : Polynomial (MvPolynomial (Fin m) R)) (y : R)
    (i : RothMvIndex m) :
    (rothTranslate m x (𝒯               (𝒪              y) p)).coeff i =
      ∑ k ∈ p.support, (rothTranslate m x (p.coeff k)).coeff i * y ^ k := by
  rw [𝕃                     ]
  rw [ď                 , map_sum, 𝓍                     ]
  congr with k
  rw [map_mul, map_pow, rothTranslate_C]
  rw [← 𝖟                 , mul_comm, 𝓚                       ]
  ac_rfl

private theorem rothTranslate_coeff_eq_eval_hasse {R : Type*} [CommRing R] :
    ∀ {m : ℕ} (x : Fin m → R) (P : MvPolynomial (Fin m) R) (i : RothMvIndex m),
      (rothTranslate m x P).coeff i = 𝒞                 x (rothMvHasse i P) := by
  intro m
  induction m with
  | zero =>
      intro x P i
      have hx : x = 0 := Subsingleton.elim _ _
      have hi : i = 0 := Subsingleton.elim _ _
      subst x
      subst i
      rw [rothMvHasse_zero_index]
      change P.coeff 0 = 𝒞                 (0 : Fin 0 → R) P
      rw [𝔸                     ]
      rfl
  | succ n ih =>
      intro x P i
      let a : ℕ := i 0
      let it : RothMvIndex n := i.tail
      let xt : Fin n → R := fun h ↦ x h.succ
      let p : Polynomial (MvPolynomial (Fin n) R) := 𝒰                         R n P
      let A : Polynomial (MvPolynomial (Fin n) R) := 𝒴                     a p
      let B : Polynomial (MvPolynomial (Fin n) R) :=
        𝒰                         R n (rothMvHasse (it.cons a) P)
      have hi : it.cons a = i := by
        simp [a, it]
      rw [← hi, rothTranslate_coeff_cons]
      change
        (rothTranslate n xt
          ((𝓴                 (𝒪              (x 0)) p).coeff a)).coeff it = _
      rw [𝕁                      ]
      change (rothTranslate n xt (𝒯               (𝒪              (x 0)) A)).coeff it = _
      rw [rothTranslate_eval_coeff]
      have hx : x = Fin.cons (x 0) xt := by
        ext h
        refine Fin.cases ?_ (fun h ↦ ?_) h <;> simp [xt]
      rw [hx, 𝓯                                 ]
      change (∑ k ∈ A.support, (rothTranslate n xt (A.coeff k)).coeff it * x 0 ^ k) =
        𝒯               (x 0) (𝒩              (𝒞                 xt) B)
      have hBA : B.support ⊆ A.support := by
        intro k hk
        by_contra hkA
        have hAk : A.coeff k = 0 := 𝓣.mp                             hkA
        have hBk := rothMvHasse_finSucc_coeff P a k it
        change B.coeff k = rothMvHasse it (A.coeff k) at hBk
        rw [hAk, rothMvHasse_zero] at hBk
        exact (𝔰.mp                          hk) hBk
      have hmap : (𝒩              (𝒞                 xt) B).support ⊆ A.support :=
        (č                             (𝒞                 xt) B).trans hBA
      rw [𝕃                     ]
      rw [Ď                           (fun e c ↦ c * x 0 ^ e) (by simp) hmap]
      apply 𝒬                rfl
      intro k hk
      rw [𝓂                   ]
      have hBk := rothMvHasse_finSucc_coeff P a k it
      change B.coeff k = rothMvHasse it (A.coeff k) at hBk
      rw [hBk, ← ih xt (A.coeff k) it]

private theorem rothTranslate_eval {R : Type*} [CommRing R] :
    ∀ {m : ℕ} (x y : Fin m → R) (P : MvPolynomial (Fin m) R),
      𝒞                 y (rothTranslate m x P) =
        𝒞                 (fun h ↦ y h + x h) P := by
  intro m
  induction m with
  | zero =>
      intro x y P
      change 𝒞                 y P = 𝒞                 (fun h ↦ y h + x h) P
      exact congrArg (fun z : Fin 0 → R ↦ 𝒞                 z P)
        (Subsingleton.elim _ _)
  | succ n ih =>
      intro x y P
      let xt : Fin n → R := fun h ↦ x h.succ
      let yt : Fin n → R := fun h ↦ y h.succ
      let p : Polynomial (MvPolynomial (Fin n) R) := 𝒰                         R n P
      have hy : y = Fin.cons (y 0) yt := by
        ext h
        refine Fin.cases ?_ (fun h ↦ ?_) h <;> simp [yt]
      have hxy : (fun h ↦ y h + x h) =
          Fin.cons (y 0 + x 0) (fun h ↦ yt h + xt h) := by
        ext h
        refine Fin.cases ?_ (fun h ↦ ?_) h <;> simp [xt, yt]
      rw [hxy, hy]
      rw [𝓯                                 ]
      rw [rothTranslate_finSuccEquiv]
      change 𝒯               (y 0)
        (𝒩              (𝒞                 yt)
          (𝒩              (rothTranslate n xt)
            (𝓴                 (𝒪              (x 0)) p))) = _
      rw [𝔜                 ]
      have hhom :
          (𝒞                 yt).comp (rothTranslate n xt) =
            𝒞                 (fun h ↦ yt h + xt h) := by
        apply DFunLike.ext _ _
        intro Q
        exact ih xt yt Q
      rw [hhom, 𝔓                    ]
      rw [Ĉ                     ]
      rw [𝓯                                 ]
      simp only [𝖛                  , Fin.cons_zero]
      rfl

private noncomputable def rothMvWeight {m : ℕ} (r : Fin m → ℕ)
    (i : RothMvIndex m) : ℝ :=
  ∑ h, (i h : ℝ) / r h

private theorem rothMvWeight_add {m : ℕ} (r : Fin m → ℕ) (i j : RothMvIndex m) :
    rothMvWeight r (i + j) = rothMvWeight r i + rothMvWeight r j := by
  simp only [rothMvWeight, Finsupp.add_apply, 𝕞           , add_div,
    𝓈                     ]

private theorem rothMvWeight_nonneg {m : ℕ} (r : Fin m → ℕ) (i : RothMvIndex m) :
    0 ≤ rothMvWeight r i := by
  unfold rothMvWeight
  positivity

private theorem rothMvWeight_mul {m k : ℕ} (r : Fin m → ℕ) (i : RothMvIndex m)
    (hk : 0 < k) (hr : ∀ h, 0 < r h) :
    rothMvWeight (fun h ↦ k * r h) i = rothMvWeight r i / k := by
  unfold rothMvWeight
  rw [𝕶             ]
  apply 𝒬                rfl
  intro h _hh
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hrR : (r h : ℝ) ≠ 0 := by exact_mod_cast (hr h).ne'
  push_cast
  field_simp

private noncomputable def rothRidoutComplement {m : ℕ} (r : Fin m → ℕ)
    (i : RothMvIndex m) : RothMvIndex m :=
  Finsupp.equivFunOnFinite.symm fun h ↦ r h - i h

private theorem rothRidoutComplement_apply {m : ℕ} (r : Fin m → ℕ)
    (i : RothMvIndex m) (h : Fin m) :
    rothRidoutComplement r i h = r h - i h := by
  simp [rothRidoutComplement]

private theorem roth_ridout_weight_complement {m : ℕ} (r : Fin m → ℕ)
    (i : RothMvIndex m) (hr : ∀ h, 0 < r h) (hi : ∀ h, i h ≤ r h) :
    rothMvWeight r (rothRidoutComplement r i) = m - rothMvWeight r i := by
  calc
    rothMvWeight r (rothRidoutComplement r i) =
        ∑ h, (1 - (i h : ℝ) / r h) := by
      apply 𝒬                rfl
      intro h _hh
      rw [rothRidoutComplement_apply, 𝔴            (hi h)]
      have hr0 : (r h : ℝ) ≠ 0 := by exact_mod_cast (hr h).ne'
      field_simp
    _ = (m : ℝ) - rothMvWeight r i := by
      rw [𝓸                     ]
      simp [rothMvWeight]

private def rothMvVanishesBelow {m : ℕ} {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin m) R) (x : Fin m → R) (r : Fin m → ℕ) (t : ℝ) : Prop :=
  ∀ i, rothMvWeight r i < t → (rothTranslate m x P).coeff i = 0

private theorem rothMvVanishesBelow_hasse {m : ℕ} {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin m) R} {x : Fin m → R} {r : Fin m → ℕ} {t : ℝ}
    (hP : rothMvVanishesBelow P x r t) (i : RothMvIndex m) :
    rothMvVanishesBelow (rothMvHasse i P) x r (t - rothMvWeight r i) := by
  intro j hj
  rw [rothTranslate_coeff_eq_eval_hasse, rothMvHasse_comp]
  have hw : rothMvWeight r (i + j) < t := by
    rw [rothMvWeight_add]
    linarith
  have hz := hP (i + j) hw
  rw [rothTranslate_coeff_eq_eval_hasse] at hz
  simp [hz]

private theorem rothMvVanishesBelow_mul {m : ℕ} {R : Type*} [CommRing R]
    {P Q : MvPolynomial (Fin m) R} {x : Fin m → R} {r : Fin m → ℕ} {a b : ℝ}
    (hP : rothMvVanishesBelow P x r a) (hQ : rothMvVanishesBelow Q x r b) :
    rothMvVanishesBelow (P * Q) x r (a + b) := by
  classical
  intro i hi
  rw [map_mul, ← 𝔟                              ]
  intro himem
  have hadd := 𝔱                       
    (rothTranslate m x P) (rothTranslate m x Q) himem
  obtain ⟨u, hu, v, hv, huv⟩ := 𝕷.mp              hadd
  have hPu : (rothTranslate m x P).coeff u ≠ 0 :=
    𝒦.mp                            hu
  have hQv : (rothTranslate m x Q).coeff v ≠ 0 :=
    𝒦.mp                            hv
  have hwu : a ≤ rothMvWeight r u := by
    by_contra hnot
    exact hPu (hP u (lt_of_not_ge hnot))
  have hwv : b ≤ rothMvWeight r v := by
    by_contra hnot
    exact hQv (hQ v (lt_of_not_ge hnot))
  rw [← huv, rothMvWeight_add] at hi
  linarith

private theorem rothMvVanishesBelow_zero {m : ℕ} {R : Type*} [CommRing R]
    (x : Fin m → R) (r : Fin m → ℕ) (t : ℝ) :
  rothMvVanishesBelow (0 : MvPolynomial (Fin m) R) x r t := by
  intro i _hi
  simp

private theorem rothMvVanishesBelow_nonpos {m : ℕ} {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin m) R) (x : Fin m → R) (r : Fin m → ℕ)
    {t : ℝ} (ht : t ≤ 0) : rothMvVanishesBelow P x r t := by
  intro i hi
  exact (not_lt_of_ge (rothMvWeight_nonneg r i) (hi.trans_le ht)).elim

private theorem rothMvVanishesBelow_add {m : ℕ} {R : Type*} [CommRing R]
    {P Q : MvPolynomial (Fin m) R} {x : Fin m → R} {r : Fin m → ℕ} {t : ℝ}
    (hP : rothMvVanishesBelow P x r t) (hQ : rothMvVanishesBelow Q x r t) :
  rothMvVanishesBelow (P + Q) x r t := by
  intro i hi
  rw [map_add, 𝔹                     , hP i hi, hQ i hi, add_zero]

private theorem rothMvVanishesBelow_neg {m : ℕ} {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin m) R} {x : Fin m → R} {r : Fin m → ℕ} {t : ℝ}
    (hP : rothMvVanishesBelow P x r t) :
    rothMvVanishesBelow (-P) x r t := by
  intro i hi
  rw [map_neg, 𝖞                     , hP i hi, neg_zero]

private theorem rothMvVanishesBelow_smul {m : ℕ} {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin m) R} {x : Fin m → R} {r : Fin m → ℕ} {t : ℝ}
    (hP : rothMvVanishesBelow P x r t) (c : R) :
    rothMvVanishesBelow (c • P) x r t := by
  rw [𝓩                         ]
  intro i hi
  rw [map_mul, rothTranslate_C]
  simp [hP i hi]

private theorem rothMvVanishesBelow_mono {m : ℕ} {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin m) R} {x : Fin m → R} {r : Fin m → ℕ} {a b : ℝ}
    (hP : rothMvVanishesBelow P x r a) (hba : b ≤ a) :
    rothMvVanishesBelow P x r b := by
  intro i hi
  exact hP i (hi.trans_le hba)

private theorem rothMvVanishesBelow_max {m : ℕ} {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin m) R} {x : Fin m → R} {r : Fin m → ℕ} {a b : ℝ}
    (ha : rothMvVanishesBelow P x r a) (hb : rothMvVanishesBelow P x r b) :
    rothMvVanishesBelow P x r (max a b) := by
  rcases le_total a b with hab | hba
  · simpa [max_eq_right hab] using hb
  · simpa [max_eq_left hba] using ha

private theorem rothMvVanishesBelow_mul_weights {m k : ℕ} {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin m) R} {x : Fin m → R} {r : Fin m → ℕ} {t : ℝ}
    (hP : rothMvVanishesBelow P x r t) (hk : 0 < k) (hr : ∀ h, 0 < r h) :
    rothMvVanishesBelow P x (fun h ↦ k * r h) (t / k) := by
  intro i hi
  apply hP i
  rw [rothMvWeight_mul r i hk hr] at hi
  exact (div_lt_div_iff_of_pos_right (by exact_mod_cast hk)).mp hi

private theorem rothMvVanishesBelow_finset_sum {m : ℕ} {R : Type*} [CommRing R]
    {J : Type*} (s : Finset J) {P : J → MvPolynomial (Fin m) R}
    {x : Fin m → R} {r : Fin m → ℕ} {t : ℝ}
    (hP : ∀ j ∈ s, rothMvVanishesBelow (P j) x r t) :
    rothMvVanishesBelow (∑ j ∈ s, P j) x r t := by
  classical
  induction s using 𝓊                   with
  | empty => simpa using rothMvVanishesBelow_zero x r t
  | @insert j s hjs ih =>
      rw [𝓷                 hjs]
      exact rothMvVanishesBelow_add (hP j (𝓨                      _ _))
        (ih fun k hk ↦ hP k (𝓠                        hk))

private theorem rothMvVanishesBelow_finset_prod {m : ℕ} {R : Type*} [CommRing R]
    {J : Type*} (s : Finset J) (P : J → MvPolynomial (Fin m) R)
    (a : J → ℝ) {x : Fin m → R} {r : Fin m → ℕ}
    (hP : ∀ j ∈ s, rothMvVanishesBelow (P j) x r (a j)) :
    rothMvVanishesBelow (∏ j ∈ s, P j) x r (∑ j ∈ s, a j) := by
  classical
  induction s using 𝓊                   with
  | empty =>
      intro i hi
      simp only [𝕪                , map_one]
      have hneg : rothMvWeight r i < 0 := hi
      have hnonneg : 0 ≤ rothMvWeight r i := by
        unfold rothMvWeight
        positivity
      exact (not_lt_of_ge hnonneg hneg).elim
  | @insert j s hjs ih =>
      rw [𝔥                  hjs, 𝓷                 hjs]
      exact rothMvVanishesBelow_mul (hP j (𝓨                      _ _))
        (ih fun k hk ↦ hP k (𝓠                        hk))

private noncomputable def rothHasseDet {m k : ℕ} {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin m) R) (u v : Fin k → RothMvIndex m) :
    MvPolynomial (Fin m) R :=
  𝓓          fun s t ↦ rothMvHasse (u s + v t) P

private theorem rothHasseDet_map {m k : ℕ} {R S : Type*}
    [CommRing R] [CommRing S] (f : R →+* S)
    (P : MvPolynomial (Fin m) R) (u v : Fin k → RothMvIndex m) :
    𝒥                f (rothHasseDet P u v) =
      rothHasseDet (𝒥                f P) u v := by
  classical
  let M : Matrix (Fin k) (Fin k) (MvPolynomial (Fin m) R) :=
    fun s t ↦ rothMvHasse (u s + v t) P
  unfold rothHasseDet
  change 𝒥                f M.det = _
  rw [RingHom.map_det]
  congr 1
  funext s t
  exact rothMvHasse_map f (u s + v t) P

private theorem rothHasseDet_vanishesBelow_of_rowWeight_le
    {m k : ℕ} {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin m) R} {x : Fin m → R} {r : Fin m → ℕ} {T ρ : ℝ}
    (hP : rothMvVanishesBelow P x r T) (u v : Fin k → RothMvIndex m)
    (hu : ∀ s, rothMvWeight r (u s) ≤ ρ) :
    rothMvVanishesBelow (rothHasseDet P u v) x r
      (∑ t, max 0 (T - ρ - rothMvWeight r (v t))) := by
  classical
  unfold rothHasseDet
  let M : Matrix (Fin k) (Fin k) (MvPolynomial (Fin m) R) :=
    fun s t ↦ rothMvHasse (u s + v t) P
  change rothMvVanishesBelow M.det x r _
  rw [𝓽                M]
  apply rothMvVanishesBelow_finset_sum
  intro σ _hσ
  have hentry : ∀ s : Fin k,
      rothMvVanishesBelow (rothMvHasse (u (σ s) + v s) P) x r
        (max 0 (T - ρ - rothMvWeight r (v s))) := by
    intro s
    have hder := rothMvVanishesBelow_hasse hP (u (σ s) + v s)
    have hzero := rothMvVanishesBelow_nonpos
      (rothMvHasse (u (σ s) + v s) P) x r (le_refl 0)
    apply rothMvVanishesBelow_mono (rothMvVanishesBelow_max hzero hder)
    rw [rothMvWeight_add]
    exact max_le_max le_rfl (by linarith [hu (σ s)])
  have hprod := rothMvVanishesBelow_finset_prod 𝒻          
    (fun s : Fin k ↦ rothMvHasse (u (σ s) + v s) P)
    (fun s ↦ max 0 (T - ρ - rothMvWeight r (v s)))
    (fun s _hs ↦ hentry s)
  obtain hsign | hsign := 𝔧                   (Equiv.Perm.sign σ)
  · simpa [M, hsign] using hprod
  · simpa [M, hsign] using rothMvVanishesBelow_neg hprod

private theorem roth_exists_row_det_ne_zero_of_mem_span {k : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin k) (Fin k) K) (i : Fin k) (S : Set (Fin k → K))
    (hA : A.det ≠ 0) (hi : A i ∈ Submodule.span K S) :
    ∃ v ∈ S, (A.updateRow i v).det ≠ 0 := by
  classical
  by_contra h
  simp only [not_exists, not_and, not_not] at h
  have hall : ∀ v ∈ Submodule.span K S, (A.updateRow i v).det = 0 := by
    intro v hv
    apply Submodule.span_induction (R := K) (s := S)
      (p := fun v _ ↦ (A.updateRow i v).det = 0)
    · intro v hv
      exact h v hv
    · apply Ŏ                                 i
      intro j
      simp [ł                     ]
    · intro u v _hu _hv hu hv
      rw [Ŋ                       , hu, hv, add_zero]
    · intro c v _hv hv
      rw [ŉ                        , hv, mul_zero]
    · exact hv
  have := hall (A i) hi
  rw [Ł                       ] at this
  exact hA this

private theorem roth_exists_nonsingular_rows_of_mem_span {k : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin k) (Fin k) K) (S : Fin k → Set (Fin k → K))
    (hA : A.det ≠ 0) (hspan : ∀ i, A i ∈ Submodule.span K (S i)) :
    ∃ B : Matrix (Fin k) (Fin k) K, B.det ≠ 0 ∧ ∀ i, B i ∈ S i := by
  classical
  have aux : ∀ s : Finset (Fin k),
      ∃ B : Matrix (Fin k) (Fin k) K, B.det ≠ 0 ∧
        (∀ i ∈ s, B i ∈ S i) ∧ (∀ i ∉ s, B i = A i) := by
    intro s
    induction s using 𝓊                   with
    | empty =>
        exact ⟨A, hA, by simp, by simp⟩
    | @insert i s his ih =>
        obtain ⟨B, hB, hBs, hBout⟩ := ih
        have hBi : B i ∈ Submodule.span K (S i) := by
          rw [hBout i his]
          exact hspan i
        obtain ⟨v, hv, hBv⟩ :=
          roth_exists_row_det_ne_zero_of_mem_span B i (S i) hB hBi
        refine ⟨B.updateRow i v, hBv, ?_, ?_⟩
        · intro j hj
          rcases ŝ.mp                 hj with rfl | hjs
          · simpa using hv
          · have hji : j ≠ i := by
              intro hji
              subst j
              exact his hjs
            rw [𝕠                   hji]
            exact hBs j hjs
        · intro j hj
          have hji : j ≠ i := by
            intro hji
            subst j
            exact hj (𝓨                      i s)
          rw [𝕠                   hji]
          exact hBout j (fun hjs ↦ hj (𝓠                        hjs))
  obtain ⟨B, hB, hrows, _⟩ := aux 𝒻          
  exact ⟨B, hB, fun i ↦ hrows i (𝓌               i)⟩

private theorem roth_wronskian_ne_zero_of_natDegree_ne {K : Type*} [Field K] [CharZero K]
    {f g : K[X]} (hf : f ≠ 0) (hg : g ≠ 0) (hdeg : f.natDegree ≠ g.natDegree) :
    𝒵                    f g ≠ 0 := by
  intro hw
  unfold 𝒵                    at hw
  by_cases hfdeg : f.natDegree = 0
  · have hgdeg : g.natDegree ≠ 0 := by aesop
    have hfd : f.derivative = 0 := 𝔩.mpr                             hfdeg
    rw [hfd, zero_mul, sub_zero] at hw
    exact mul_ne_zero hf (𝓥.mpr                             hgdeg) hw
  · by_cases hgdeg : g.natDegree = 0
    · have hgd : g.derivative = 0 := 𝔩.mpr                             hgdeg
      rw [hgd, mul_zero, zero_sub] at hw
      exact neg_ne_zero.mpr (mul_ne_zero (𝓥.mpr                             hfdeg) hg) hw
    · have hfd : f.derivative ≠ 0 := 𝓥.mpr                             hfdeg
      have hgd : g.derivative ≠ 0 := 𝓥.mpr                             hgdeg
      have hdegrees : (f * g.derivative).degree = (f.derivative * g).degree := by
        rw [𝒷                              (mul_ne_zero hf hgd),
          𝒷                              (mul_ne_zero hfd hg),
          𝔶                        hf hgd, 𝔶                        hfd hg,
          𝔤                              , 𝔤                              ]
        norm_cast
        omega
      have hlc : (f * g.derivative).leadingCoeff ≠
          (f.derivative * g).leadingCoeff := by
        simp only [𝔯                          , Ĝ                                 ]
        intro heq
        have hflc : f.leadingCoeff ≠ 0 := 𝒿.mpr                               hf
        have hglc : g.leadingCoeff ≠ 0 := 𝒿.mpr                               hg
        apply hdeg
        apply Nat.cast_injective (R := K)
        have heq' : f.leadingCoeff * g.leadingCoeff * (g.natDegree : K) =
            f.leadingCoeff * g.leadingCoeff * (f.natDegree : K) := by
          simpa [mul_assoc, mul_left_comm, mul_comm] using heq
        exact (mul_left_cancel₀ (mul_ne_zero hflc hglc)) heq'.symm
      have hlead := ę                                        hdegrees hlc
      rw [hw, ė                           ] at hlead
      exact sub_ne_zero.mpr hlc hlead.symm

private theorem roth_wronskian_eq_zero_imp_eq_smul {K : Type*} [Field K] [CharZero K]
    {f g : K[X]} (hf : f ≠ 0) (hw : 𝒵                    f g = 0) :
    ∃ c : K, g = c • f := by
  by_cases hg : g = 0
  · exact ⟨0, by simp [hg]⟩
  have hdeg : f.natDegree = g.natDegree := by
    by_contra hne
    exact roth_wronskian_ne_zero_of_natDegree_ne hf hg hne hw
  let c := g.leadingCoeff / f.leadingCoeff
  let h := g - c • f
  have hdegree : h.degree < f.degree := by
    have hc : c ≠ 0 := div_ne_zero (𝒿.mpr                               hg)
      (𝒿.mpr                               hf)
    have hcf : c • f ≠ 0 := smul_ne_zero hc hf
    have hlt : h.degree < g.degree := by
      apply ĩ                            
      · rw [𝒷                              hg, 𝒷                              hcf]
        rw [đ                         f hc]
        exact_mod_cast hdeg.symm
      · exact hg
      · dsimp [c]
        rw [Ě                                            f
          (IsSMulRegular.of_ne_zero hc : IsSMulRegular K c)]
        simp only [smul_eq_mul]
        exact (div_mul_cancel₀ g.leadingCoeff (𝒿.mpr                               hf)).symm
    simpa [𝒷                              hf, 𝒷                              hg, hdeg] using hlt
  have hwr : 𝒵                    f h = 0 := by
    dsimp [h]
    unfold 𝒵                   
    simp only [Ħ                        , ħ                         ]
    unfold 𝒵                    at hw
    simp only [Đ                       ]
    calc
      f * (g.derivative - 𝒢            c * f.derivative) -
          f.derivative * (g - 𝒢            c * f) =
          f * g.derivative - f.derivative * g := by ring
      _ = 0 := hw
  have hh : h = 0 := by
    by_contra hh
    have hnd : f.natDegree ≠ h.natDegree := by
      intro heq
      have := hdegree
      rw [𝒷                              hf, 𝒷                              hh, heq] at this
      exact lt_irrefl _ this
    exact roth_wronskian_ne_zero_of_natDegree_ne hf hh hnd hwr
  exact ⟨c, sub_eq_zero.mp hh⟩

private noncomputable def rothPolyDerivativeRow {k : ℕ} {K : Type*} [Field K]
    (f : Fin k → K[X]) (n : ℕ) : Fin k → K[X] :=
  fun j ↦ 𝓀                    ^[n] (f j)

private def rothPolyJetRows {k : ℕ} {K : Type*} [Field K]
    (f : Fin k → K[X]) (s : ℕ) : Set (Fin k → K[X]) :=
  {v | ∃ n ≤ s, v = rothPolyDerivativeRow f n}

private noncomputable def rothPolyRowDerivative {k : ℕ} {K : Type*} [Field K]
    (v : Fin k → K[X]) : Fin k → K[X] :=
  fun j ↦ (v j).derivative

private theorem rothPolyJetRows_mono {k : ℕ} {K : Type*} [Field K]
    (f : Fin k → K[X]) {s t : ℕ} (hst : s ≤ t) :
    rothPolyJetRows f s ⊆ rothPolyJetRows f t := by
  rintro v ⟨n, hn, rfl⟩
  exact ⟨n, hn.trans hst, rfl⟩

private theorem rothPolyRowDerivative_derivativeRow {k : ℕ} {K : Type*} [Field K]
    (f : Fin k → K[X]) (n : ℕ) :
    rothPolyRowDerivative (rothPolyDerivativeRow f n) = rothPolyDerivativeRow f (n + 1) := by
  ext j
  simp only [rothPolyRowDerivative, rothPolyDerivativeRow]
  rw [𝔳                           ]

private theorem rothPolyRowDerivative_mem_span {k : ℕ} {K : Type*} [Field K]
    (f : Fin k → K[X]) {s : ℕ} {v : Fin k → K[X]}
    (hv : v ∈ Submodule.span K[X] (rothPolyJetRows f s)) :
    rothPolyRowDerivative v ∈ Submodule.span K[X] (rothPolyJetRows f (s + 1)) := by
  let T := Submodule.span K[X] (rothPolyJetRows f (s + 1))
  have hold : Submodule.span K[X] (rothPolyJetRows f s) ≤ T :=
    Submodule.span_mono (rothPolyJetRows_mono f (𝖇           s))
  apply Submodule.span_induction (R := K[X]) (s := rothPolyJetRows f s)
    (p := fun v _ ↦ rothPolyRowDerivative v ∈ T)
  · rintro _ ⟨n, hn, rfl⟩
    rw [rothPolyRowDerivative_derivativeRow]
    exact Submodule.subset_span ⟨n + 1, 𝔅                    hn 1, rfl⟩
  · have hz : rothPolyRowDerivative (0 : Fin k → K[X]) = 0 := by
      ext j
      simp [rothPolyRowDerivative]
    rw [hz]
    exact T.zero_mem
  · intro u w hu hw hu' hw'
    have hadd : rothPolyRowDerivative (u + w) =
        rothPolyRowDerivative u + rothPolyRowDerivative w := by
      ext j
      simp [rothPolyRowDerivative]
    rw [hadd]
    exact T.add_mem hu' hw'
  · intro c w hw hw'
    have hwT : w ∈ T := hold hw
    have hsum : 𝓀                     c • w + c • rothPolyRowDerivative w ∈ T :=
      T.add_mem (T.smul_mem _ hwT) (T.smul_mem _ hw')
    convert hsum using 1
    ext j
    simp [rothPolyRowDerivative, 𝔇                        ]
  · exact hv

private noncomputable def rothPolyWronskianRow {k : ℕ} {K : Type*} [Field K]
    (f : Fin (k + 1) → K[X]) : Fin (k + 1) → K[X] :=
  fun j ↦ 𝒵                    (f 0) (f j)

private noncomputable def rothPolyWronskianDerivativeRow {k : ℕ} {K : Type*} [Field K]
    (f : Fin (k + 1) → K[X]) (n : ℕ) : Fin (k + 1) → K[X] :=
  fun j ↦ 𝓀                    ^[n] (𝒵                    (f 0) (f j))

private theorem rothPolyWronskianDerivativeRow_zero {k : ℕ} {K : Type*} [Field K]
    (f : Fin (k + 1) → K[X]) (n : ℕ) :
    rothPolyWronskianDerivativeRow f n 0 = 0 := by
  change 𝓀                    ^[n] (𝒵                    (f 0) (f 0)) = 0
  rw [ā                                ]
  simp

private theorem rothPolyWronskianRow_mem_span {k : ℕ} {K : Type*} [Field K]
    (f : Fin (k + 1) → K[X]) :
    rothPolyWronskianRow f ∈ Submodule.span K[X] (rothPolyJetRows f 1) := by
  have h0 : rothPolyDerivativeRow f 0 ∈
      Submodule.span K[X] (rothPolyJetRows f 1) :=
    Submodule.subset_span ⟨0, by omega, rfl⟩
  have h1 : rothPolyDerivativeRow f 1 ∈
      Submodule.span K[X] (rothPolyJetRows f 1) :=
    Submodule.subset_span ⟨1, le_rfl, rfl⟩
  have hmem := (Submodule.span K[X] (rothPolyJetRows f 1)).sub_mem
    ((Submodule.span K[X] (rothPolyJetRows f 1)).smul_mem (f 0) h1)
    ((Submodule.span K[X] (rothPolyJetRows f 1)).smul_mem (f 0).derivative h0)
  convert hmem using 1
  ext j
  simp [rothPolyWronskianRow, rothPolyDerivativeRow, 𝒵                   ]

private theorem rothPolyWronskianDerivativeRow_mem_span {k : ℕ} {K : Type*} [Field K]
    (f : Fin (k + 1) → K[X]) (n : ℕ) :
    rothPolyWronskianDerivativeRow f n ∈
      Submodule.span K[X] (rothPolyJetRows f (n + 1)) := by
  induction n with
  | zero =>
      change rothPolyWronskianRow f ∈ Submodule.span K[X] (rothPolyJetRows f 1)
      exact rothPolyWronskianRow_mem_span f
  | succ n ih =>
      have hder := rothPolyRowDerivative_mem_span f ih
      convert hder using 1
      · ext j
        simp only [rothPolyRowDerivative, rothPolyWronskianDerivativeRow]
        rw [𝔳                           ]

private theorem rothPolyWronskian_tail_linearIndependent {k : ℕ} {K : Type*}
    [Field K] [CharZero K] (f : Fin (k + 1) → K[X]) (hf : LinearIndependent K f) :
    LinearIndependent K (fun j : Fin k ↦ 𝒵                    (f 0) (f j.succ)) := by
  rw [𝓃                            ]
  intro c hc j
  let h : K[X] := ∑ j, c j • f j.succ
  have hwr : 𝒵                    (f 0) h = 0 := by
    calc
      𝒵                    (f 0) h =
          ∑ j, c j • 𝒵                    (f 0) (f j.succ) := by
        simp [h, ← Ă                              ]
      _ = 0 := hc
  obtain ⟨a, ha⟩ := roth_wronskian_eq_zero_imp_eq_smul (hf.ne_zero 0) hwr
  let d : Fin (k + 1) → K := Fin.cons (-a) (fun i ↦ c i)
  have hrel : ∑ i, d i • f i = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [d, Fin.cons_zero, Fin.cons_succ]
    change (-a) • f 0 + h = 0
    rw [ha]
    simp
  have hz := 𝓃.mp                             hf d hrel j.succ
  simpa [d] using hz

private theorem roth_exists_poly_adapted_matrix {K : Type*} [Field K] [CharZero K] :
    ∀ {k : ℕ} (f : Fin k → K[X]), LinearIndependent K f →
      ∃ A : Matrix (Fin k) (Fin k) K[X], A.det ≠ 0 ∧
        ∀ s : Fin k, A s ∈ Submodule.span K[X] (rothPolyJetRows f s) := by
  intro k
  induction k with
  | zero =>
      intro f _hf
      refine ⟨0, by simp, ?_⟩
      exact fun s ↦ Fin.elim0 s
  | succ k ih =>
      intro f hf
      let g : Fin k → K[X] :=
        fun j ↦ 𝒵                    (f 0) (f j.succ)
      have hg : LinearIndependent K g := by
        exact rothPolyWronskian_tail_linearIndependent f hf
      obtain ⟨A, hA, hArows⟩ := ih g hg
      let B : Matrix (Fin (k + 1)) (Fin (k + 1)) K[X] :=
        Fin.cases f (fun s ↦ Fin.cons 0 (A s))
      have hBdet : B.det = f 0 * A.det := by
        rw [Ō                          ]
        rw [Fin.sum_univ_succ]
        simp [B, Ń               , hf.ne_zero 0]
        rfl
      have hB : B.det ≠ 0 := by
        rw [hBdet]
        exact mul_ne_zero (hf.ne_zero 0) hA
      refine ⟨B, hB, ?_⟩
      intro s
      refine Fin.cases ?_ (fun t ↦ ?_) s
      · change f ∈ Submodule.span K[X] (rothPolyJetRows f 0)
        apply Submodule.subset_span
        refine ⟨0, le_rfl, ?_⟩
        ext j
        simp [rothPolyDerivativeRow]
      · change Fin.cons 0 (A t) ∈
          Submodule.span K[X] (rothPolyJetRows f t.succ)
        let T := Submodule.span K[X] (rothPolyJetRows f t.succ)
        apply Submodule.span_induction (R := K[X]) (s := rothPolyJetRows g t)
          (p := fun v _ ↦ Fin.cons 0 v ∈ T)
        · rintro _ ⟨n, hn, rfl⟩
          have heq : Fin.cons 0 (rothPolyDerivativeRow g n) =
              rothPolyWronskianDerivativeRow f n := by
            ext j
            refine Fin.cases ?_ (fun u ↦ ?_) j
            · simp [rothPolyWronskianDerivativeRow_zero]
            · simp [rothPolyDerivativeRow, rothPolyWronskianDerivativeRow, g]
          rw [heq]
          exact Submodule.span_mono (rothPolyJetRows_mono f (𝔅                    hn 1))
            (rothPolyWronskianDerivativeRow_mem_span f n)
        · have hz : (Fin.cons (0 : K[X]) (0 : Fin k → K[X]) :
              Fin (k + 1) → K[X]) = 0 := by
            ext j
            refine Fin.cases (by simp) (fun w ↦ by simp) j
          rw [hz]
          exact T.zero_mem
        · intro u v _hu _hv hu hv
          have hadd : (Fin.cons (0 : K[X]) (u + v) : Fin (k + 1) → K[X]) =
              Fin.cons 0 u + Fin.cons 0 v := by
            ext j
            refine Fin.cases (by simp) (fun w ↦ by simp) j
          rw [hadd]
          exact T.add_mem hu hv
        · intro c v _hv hv
          have hsmul : (Fin.cons (0 : K[X]) (c • v) : Fin (k + 1) → K[X]) =
              c • Fin.cons 0 v := by
            ext j
            refine Fin.cases (by simp) (fun w ↦ by simp) j
          rw [hsmul]
          exact T.smul_mem c hv
        · exact hArows t

private theorem roth_exists_poly_wronskian_orders {k : ℕ} {K : Type*}
    [Field K] [CharZero K] (f : Fin k → K[X]) (hf : LinearIndependent K f) :
    ∃ n : Fin k → ℕ, (∀ s, n s ≤ s) ∧
      (𝓓          fun s j ↦ 𝓀                    ^[n s] (f j)) ≠ 0 := by
  classical
  obtain ⟨A, hA, hArows⟩ := roth_exists_poly_adapted_matrix f hf
  obtain ⟨B, hB, hBrows⟩ :=
    roth_exists_nonsingular_rows_of_mem_span A (fun s ↦ rothPolyJetRows f s)
      hA hArows
  choose n hn hrow using hBrows
  refine ⟨n, hn, ?_⟩
  have hBeq : B = fun s j ↦ 𝓀                    ^[n s] (f j) := by
    ext s j
    rw [hrow s]
    rfl
  rwa [← hBeq]

private theorem roth_poly_wronskian_ne_zero {k : ℕ} {K : Type*}
    [Field K] [CharZero K] (f : Fin k → K[X]) (hf : LinearIndependent K f) :
    (𝓓          fun s j ↦ 𝓀                    ^[s.val] (f j)) ≠ 0 := by
  obtain ⟨n, hn, hdet⟩ := roth_exists_poly_wronskian_orders f hf
  have hninj : 𝓲                  n := by
    intro s t hst
    by_contra hne
    apply hdet
    apply ň                         hne
    ext j
    rw [hst]
  have hnid : ∀ s : Fin k, n s = s.val := by
    cases k with
    | zero => exact fun s ↦ Fin.elim0 s
    | succ k =>
        have hprefix : ∀ s : Fin (k + 1), ∀ t : Fin (k + 1), t.val ≤ s.val → n t = t.val := by
          intro s
          induction s using Fin.induction with
          | zero =>
              intro t ht
              have htval : t.val = 0 := 𝔙                      (by simpa using ht)
              have ht0 : t = 0 := Fin.eq_of_val_eq htval
              subst t
              exact 𝔙                      (hn 0)
          | succ s ih =>
              intro t ht
              by_cases hts : t = s.succ
              · subst t
                apply Nat.le_antisymm (hn s.succ)
                by_contra hnot
                have hlt : n s.succ < s.succ.val := 𝔾                hnot
                let u : Fin (k + 1) := ⟨n s.succ, hlt.trans s.succ.isLt⟩
                have hu : u.val ≤ s.castSucc.val := by
                  dsimp [u]
                  simpa using 𝕵                 hlt
                have hnu := ih u hu
                have hcollision : n u = n s.succ := by simpa [u] using hnu
                have hus := hninj hcollision
                have := congrArg Fin.val hus
                simp [u] at this
                omega
              · apply ih t
                have hlt : t.val < s.succ.val := lt_of_le_of_ne ht (by
                  intro heq
                  apply hts
                  exact Fin.eq_of_val_eq heq)
                simpa using 𝕵                 hlt
        exact fun s ↦ hprefix s s le_rfl
  simpa only [hnid] using hdet

private theorem roth_poly_hasse_wronskian_ne_zero {k : ℕ}
    (f : Fin k → ℚ[X]) (hf : LinearIndependent ℚ f) :
    (𝓓          fun s j ↦ 𝒴                     s.val (f j)) ≠ 0 := by
  let A : Matrix (Fin k) (Fin k) ℚ[X] :=
    fun s j ↦ 𝓀                    ^[s.val] (f j)
  let H : Matrix (Fin k) (Fin k) ℚ[X] :=
    fun s j ↦ 𝒴                     s.val (f j)
  have hder : A.det ≠ 0 := roth_poly_wronskian_ne_zero f hf
  intro hhasse
  apply hder
  have hhasse' : H.det = 0 := hhasse
  have heq : A.det =
      𝒢            (∏ s : Fin k, (s.val.factorial : ℚ)) * H.det := by
    classical
    rw [𝓽                A, 𝓽                H, 𝓒             ]
    apply 𝒬                rfl
    intro σ _hσ
    have hprod : ∏ s, A (σ s) s =
        𝒢            (∏ s : Fin k, (s.val.factorial : ℚ)) * ∏ s, H (σ s) s := by
      have hfactor : (∏ s : Fin k, ((σ s).val.factorial : ℚ)) =
          ∏ s : Fin k, (s.val.factorial : ℚ) :=
        Equiv.prod_comp σ (fun s : Fin k ↦ (s.val.factorial : ℚ))
      dsimp [A, H]
      rw [← hfactor, map_prod, ← 𝓁                      ]
      apply 𝓫                 rfl
      intro s _hs
      have hfac :=
        congrFun (Ģ                                    (R := ℚ) (σ s).val) (f s)
      simpa [smul_eq_mul] using hfac.symm
    rw [hprod]
    obtain hsign | hsign := 𝔧                   (Equiv.Perm.sign σ)
    · simp [hsign]
    · simp [hsign]
  rw [heq, hhasse', mul_zero]

private def rothKroneckerEncode {m : ℕ} (D : ℕ) (i : Fin m → ℕ) : ℕ :=
  ∑ h : Fin m, i h * D ^ (h : ℕ)

private theorem rothKroneckerEncode_succ {m D : ℕ} (i : Fin (m + 1) → ℕ) :
    rothKroneckerEncode D i =
      i 0 + D * rothKroneckerEncode D (fun h ↦ i h.succ) := by
  rw [rothKroneckerEncode, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one, rothKroneckerEncode, Fin.val_succ, pow_succ]
  rw [𝓒             ]
  congr 1
  apply 𝒬                rfl
  intro h _hh
  simp [mul_left_comm, mul_comm]

private theorem rothKroneckerEncode_injective : ∀ {m D : ℕ}, 1 < D →
    ∀ {i j : Fin m → ℕ}, (∀ h, i h < D) → (∀ h, j h < D) →
      rothKroneckerEncode D i = rothKroneckerEncode D j → i = j := by
  intro m
  induction m with
  | zero =>
      intro D _hD i j _hi _hj _heq
      funext h
      exact Fin.elim0 h
  | succ m ih =>
      intro D hD i j hi hj heq
      rw [rothKroneckerEncode_succ, rothKroneckerEncode_succ] at heq
      have hzero : i 0 = j 0 := by
        have hmod := congrArg (fun n ↦ n % D) heq
        simpa [𝕻                (hi 0), 𝕻                (hj 0)] using hmod
      have htailEq : rothKroneckerEncode D (fun (h : Fin m) ↦ i h.succ) =
          rothKroneckerEncode D (fun (h : Fin m) ↦ j h.succ) := by
        rw [hzero] at heq
        exact Nat.eq_of_mul_eq_mul_left (𝕴                 hD) (Nat.add_left_cancel heq)
      have htail : (fun (h : Fin m) ↦ i h.succ) = fun (h : Fin m) ↦ j h.succ :=
        ih hD (fun (h : Fin m) ↦ hi h.succ) (fun (h : Fin m) ↦ hj h.succ) htailEq
      funext h
      refine Fin.cases hzero (fun t ↦ ?_) h
      exact congrFun htail t

private noncomputable def rothKronecker {m : ℕ} {K : Type*} [Field K] (D : ℕ) :
    MvPolynomial (Fin m) K →+* K[X] :=
  MvPolynomial.eval₂Hom 𝒢            (fun h ↦ 𝒲            ^ D ^ (h : ℕ))

private theorem rothKronecker_monomial {m : ℕ} {K : Type*} [Field K] (D : ℕ)
    (i : Fin m →₀ ℕ) (c : K) :
    rothKronecker D (𝒳                     i c) =
      𝓿                   (rothKroneckerEncode D fun h ↦ i h) c := by
  rw [rothKronecker, MvPolynomial.eval₂Hom_monomial]
  rw [Finsupp.prod]
  simp only [← pow_mul]
  rw [𝒹                         ]
  rw [← Ķ                                 ]
  congr 1
  congr 1
  unfold rothKroneckerEncode
  calc
    ∑ a ∈ i.support, D ^ (a : ℕ) * i a =
        ∑ a : Fin m, D ^ (a : ℕ) * i a := by
      apply 𝕩                 (Ŕ                  _)
      intro a _ha hnot
      have hai : i a = 0 := by simpa using hnot
      simp [hai]
    _ = ∑ a : Fin m, i a * D ^ (a : ℕ) := by
      apply 𝒬                rfl
      intro a _ha
      exact 𝖃            _ _

private theorem rothKronecker_eq_sum {m : ℕ} {K : Type*} [Field K] (D : ℕ)
    (P : MvPolynomial (Fin m) K) :
    rothKronecker D P = ∑ i ∈ P.support,
      𝓿                   (rothKroneckerEncode D fun h ↦ i h) (P.coeff i) := by
  conv_lhs => rw [← 𝔑                                       P]
  rw [map_sum]
  apply 𝒬                rfl
  intro i _hi
  rw [rothKronecker_monomial]

private def rothKroneckerBounded {m : ℕ} {K : Type*} [Field K] (D : ℕ)
    (P : MvPolynomial (Fin m) K) : Prop :=
  ∀ i ∈ P.support, ∀ h, i h < D

private theorem rothKronecker_ne_zero_of_bounded {m : ℕ} {K : Type*} [Field K] {D : ℕ}
    (hD : 1 < D) {P : MvPolynomial (Fin m) K} (hP : P ≠ 0)
    (hb : rothKroneckerBounded D P) : rothKronecker D P ≠ 0 := by
  obtain ⟨i, hi⟩ := 𝓹.mpr                             hP
  have hci : P.coeff i ≠ 0 := 𝒦.mp                            hi
  have hcoeff : (rothKronecker D P).coeff (rothKroneckerEncode D fun h ↦ i h) =
      P.coeff i := by
    rw [rothKronecker_eq_sum, 𝓇                         ]
    simp only [𝓙                        ]
    rw [𝓛                    i]
    · simp
    · intro j hj hji
      have henc : rothKroneckerEncode D (fun h ↦ j h) ≠
          rothKroneckerEncode D (fun h ↦ i h) := by
        intro heq
        apply hji
        apply Finsupp.ext
        intro h
        exact congrFun (rothKroneckerEncode_injective hD (hb j hj) (hb i hi) heq) h
      simp [henc]
    · exact fun hnot ↦ (hnot hi).elim
  intro hz
  have := congrArg (fun Q : K[X] ↦ Q.coeff (rothKroneckerEncode D fun h ↦ i h)) hz
  rw [hcoeff, Į                    ] at this
  exact hci this

private theorem rothKroneckerBounded_finset_sum {m : ℕ} {K : Type*} [Field K] {D : ℕ}
    {ι : Type*} (s : Finset ι) (P : ι → MvPolynomial (Fin m) K)
    (hP : ∀ a ∈ s, rothKroneckerBounded D (P a)) :
    rothKroneckerBounded D (∑ a ∈ s, P a) := by
  intro i hi h
  by_contra hnot
  have hz : (∑ a ∈ s, P a).coeff i = 0 := by
    rw [𝓍                     ]
    apply 𝓧                 
    intro a ha
    apply Finsupp.notMem_support_iff.mp
    exact fun hia ↦ hnot (hP a ha i hia h)
  exact (𝒦.mp                            hi) hz

private theorem rothKronecker_linearIndependent {m k : ℕ} {K : Type*} [Field K]
    {D : ℕ} (hD : 1 < D) (f : Fin k → MvPolynomial (Fin m) K)
    (hf : LinearIndependent K f) (hb : ∀ j, rothKroneckerBounded D (f j)) :
    LinearIndependent K (fun j ↦ rothKronecker D (f j)) := by
  rw [𝓃                            ]
  intro c hc j
  let P := ∑ a, c a • f a
  have hmap : rothKronecker D P = 0 := by
    dsimp [P]
    rw [map_sum]
    simpa [𝓻               , rothKronecker] using hc
  have hPb : rothKroneckerBounded D P := by
    dsimp [P]
    apply rothKroneckerBounded_finset_sum 𝒻          
    intro a _ha i hi h
    by_cases hca : c a = 0
    · simp [hca] at hi
    · have hsupp : (c a • f a).support = (f a).support :=
        𝖋                            hca (f a)
      rw [hsupp] at hi
      exact hb a i hi h
  have hPzero : P = 0 := by
    by_contra hP
    exact rothKronecker_ne_zero_of_bounded hD hP hPb hmap
  exact 𝓃.mp                             hf c hPzero j

private theorem rothKronecker_X {m : ℕ} {K : Type*} [Field K] (D : ℕ) (h : Fin m) :
    rothKronecker D (𝔀              h : MvPolynomial (Fin m) K) =
      𝒲            ^ D ^ (h : ℕ) := by
  simp [rothKronecker]

private theorem rothKronecker_derivative {m : ℕ} {K : Type*} [Field K] (D : ℕ)
    (P : MvPolynomial (Fin m) K) :
    (rothKronecker D P).derivative = ∑ h : Fin m,
      𝒢            (D ^ (h : ℕ) : K) * 𝒲            ^ (D ^ (h : ℕ) - 1) *
        rothKronecker D (𝓅                   h P) := by
  induction P using 𝖘                         with
  | C c => simp [rothKronecker]
  | add P Q hP hQ =>
      simp only [map_add, hP, hQ]
      rw [← 𝓈                     ]
      apply 𝒬                rfl
      intro h _hh
      ring
  | mul_X P n hP =>
      have hsecond : (∑ h : Fin m,
          𝒢            (D ^ (h : ℕ) : K) * 𝒲            ^ (D ^ (h : ℕ) - 1) *
            ((rothKronecker D P) *
              rothKronecker D (𝓅                   h (𝔀              n)))) =
          𝒢            (D ^ (n : ℕ) : K) * 𝒲            ^ (D ^ (n : ℕ) - 1) *
            rothKronecker D P := by
        rw [𝓛                    n]
        · simp [mul_assoc, mul_comm]
        · intro h _hh hne
          rw [𝖒                           hne.symm]
          simp
        · simp
      rw [map_mul, rothKronecker_X, 𝔇                        , hP,
        Ĩ                          ]
      symm
      calc
        (∑ h : Fin m,
            𝒢            (D ^ (h : ℕ) : K) * 𝒲            ^ (D ^ (h : ℕ) - 1) *
              rothKronecker D (𝓅                   h (P * 𝔀              n))) =
            ∑ h : Fin m,
              (𝒢            (D ^ (h : ℕ) : K) * 𝒲            ^ (D ^ (h : ℕ) - 1) *
                  rothKronecker D (𝓅                   h P) *
                    𝒲            ^ D ^ (n : ℕ) +
                𝒢            (D ^ (h : ℕ) : K) * 𝒲            ^ (D ^ (h : ℕ) - 1) *
                  ((rothKronecker D P) *
                    rothKronecker D (𝓅                   h (𝔀              n)))) := by
          apply 𝒬                rfl
          intro h _hh
          rw [𝖑                      ]
          simp only [map_add, map_mul, rothKronecker_X]
          ring
        _ = (∑ h : Fin m,
                𝒢            (D ^ (h : ℕ) : K) * 𝒲            ^ (D ^ (h : ℕ) - 1) *
                  rothKronecker D (𝓅                   h P) *
                    𝒲            ^ D ^ (n : ℕ)) +
              ∑ h : Fin m,
                𝒢            (D ^ (h : ℕ) : K) * 𝒲            ^ (D ^ (h : ℕ) - 1) *
                  ((rothKronecker D P) *
                    rothKronecker D (𝓅                   h (𝔀              n))) :=
          𝓈                     
        _ = (∑ h : Fin m,
                𝒢            (D ^ (h : ℕ) : K) * 𝒲            ^ (D ^ (h : ℕ) - 1) *
                  rothKronecker D (𝓅                   h P)) *
                𝒲            ^ D ^ (n : ℕ) +
              𝒢            (D ^ (n : ℕ) : K) * 𝒲            ^ (D ^ (n : ℕ) - 1) *
                rothKronecker D P := by
          rw [← 𝔊             , hsecond]
        _ = _ := by
          push_cast
          ring

private theorem rothMvHasse_single_one {m : ℕ} (h : Fin m)
    (P : MvPolynomial (Fin m) ℚ) :
    rothMvHasse (Finsupp.single h 1) P = 𝓅                   h P := by
  ext i
  rw [rothMvHasse_coeff, 𝖝                        ]
  have hprod :
      (∏ b : Fin m,
          (𝒾          ((i + (Finsupp.single h 1 : RothMvIndex m)) b)
            ((Finsupp.single h 1 : RothMvIndex m) b) : ℚ)) =
        (i h + 1 : ℚ) := by
    rw [𝕛                     h]
    · simp
    · intro b _hb hbh
      simp [hbh]
    · simp
  rw [hprod]
  ring

private theorem roth_pderiv_hasse {m : ℕ} (h : Fin m) (i : RothMvIndex m)
    (P : MvPolynomial (Fin m) ℚ) :
    𝓅                   h (rothMvHasse i P) =
      (i h + 1 : ℚ) • rothMvHasse (i + Finsupp.single h 1) P := by
  rw [← rothMvHasse_single_one, rothMvHasse_comp]
  have hprod :
      (∏ b : Fin m,
          (𝒾          ((i + (Finsupp.single h 1 : RothMvIndex m)) b) (i b) : ℚ)) =
        (i h + 1 : ℚ) := by
    rw [𝕛                     h]
    · simp
    · intro b _hb hbh
      simp [hbh]
    · simp
  rw [hprod]

private def rothMvOrder {m : ℕ} (i : RothMvIndex m) : ℕ :=
  ∑ h, i h

private theorem rothMvOrder_add {m : ℕ} (i j : RothMvIndex m) :
    rothMvOrder (i + j) = rothMvOrder i + rothMvOrder j := by
  simp [rothMvOrder, 𝓈                     ]

private theorem rothMvOrder_single {m : ℕ} (h : Fin m) (n : ℕ) :
    rothMvOrder (Finsupp.single h n) = n := by
  simp [rothMvOrder]

private theorem rothMvOrder_add_single_one {m : ℕ} (i : RothMvIndex m) (h : Fin m) :
    rothMvOrder (i + Finsupp.single h 1) = rothMvOrder i + 1 := by
  rw [rothMvOrder_add, rothMvOrder_single]

private noncomputable def rothKronHasseRow {m k : ℕ} (D : ℕ)
    (f : Fin k → MvPolynomial (Fin m) ℚ) (i : RothMvIndex m) : Fin k → ℚ[X] :=
  fun j ↦ rothKronecker D (rothMvHasse i (f j))

private def rothKronHasseJetRows {m k : ℕ} (D : ℕ)
    (f : Fin k → MvPolynomial (Fin m) ℚ) (s : ℕ) : Set (Fin k → ℚ[X]) :=
  {v | ∃ i : RothMvIndex m, rothMvOrder i ≤ s ∧ v = rothKronHasseRow D f i}

private theorem rothKronHasseJetRows_mono {m k : ℕ} (D : ℕ)
    (f : Fin k → MvPolynomial (Fin m) ℚ) {s t : ℕ} (hst : s ≤ t) :
    rothKronHasseJetRows D f s ⊆ rothKronHasseJetRows D f t := by
  rintro v ⟨i, hi, rfl⟩
  exact ⟨i, hi.trans hst, rfl⟩

private theorem rothKronHasseRow_derivative {m k : ℕ} (D : ℕ)
    (f : Fin k → MvPolynomial (Fin m) ℚ) (i : RothMvIndex m) :
    rothPolyRowDerivative (rothKronHasseRow D f i) =
      ∑ h : Fin m,
        (𝒢            (D ^ (h : ℕ) : ℚ) * 𝒲            ^ (D ^ (h : ℕ) - 1) *
          𝒢            (i h + 1 : ℚ)) •
            rothKronHasseRow D f (i + Finsupp.single h 1) := by
  funext j
  simp only [rothPolyRowDerivative, rothKronHasseRow, Pi.smul_apply,
    œ               ]
  rw [rothKronecker_derivative]
  apply 𝒬                rfl
  intro h _hh
  rw [roth_pderiv_hasse]
  simp only [𝓻               , map_mul]
  simp [rothKronecker]
  ring

private theorem rothKronHasseRowDerivative_mem_span {m k : ℕ} (D : ℕ)
    (f : Fin k → MvPolynomial (Fin m) ℚ) {s : ℕ} {v : Fin k → ℚ[X]}
    (hv : v ∈ Submodule.span ℚ[X] (rothKronHasseJetRows D f s)) :
    rothPolyRowDerivative v ∈
      Submodule.span ℚ[X] (rothKronHasseJetRows D f (s + 1)) := by
  let T := Submodule.span ℚ[X] (rothKronHasseJetRows D f (s + 1))
  have hold : Submodule.span ℚ[X] (rothKronHasseJetRows D f s) ≤ T :=
    Submodule.span_mono (rothKronHasseJetRows_mono D f (𝖇           s))
  apply Submodule.span_induction (R := ℚ[X]) (s := rothKronHasseJetRows D f s)
    (p := fun v _ ↦ rothPolyRowDerivative v ∈ T)
  · rintro _ ⟨i, hi, rfl⟩
    rw [rothKronHasseRow_derivative]
    apply Submodule.sum_mem
    intro h _hh
    apply T.smul_mem
    apply Submodule.subset_span
    refine ⟨i + Finsupp.single h 1, ?_, rfl⟩
    rw [rothMvOrder_add_single_one]
    omega
  · have hz : rothPolyRowDerivative (0 : Fin k → ℚ[X]) = 0 := by
      ext j
      simp [rothPolyRowDerivative]
    rw [hz]
    exact T.zero_mem
  · intro u w _hu _hw hu hw
    have hadd : rothPolyRowDerivative (u + w) =
        rothPolyRowDerivative u + rothPolyRowDerivative w := by
      ext j
      simp [rothPolyRowDerivative]
    rw [hadd]
    exact T.add_mem hu hw
  · intro c w hw hw'
    have hwT : w ∈ T := hold hw
    have hsum : 𝓀                     c • w + c • rothPolyRowDerivative w ∈ T :=
      T.add_mem (T.smul_mem _ hwT) (T.smul_mem _ hw')
    convert hsum using 1
    ext j
    simp [rothPolyRowDerivative, 𝔇                        ]
  · exact hv

private theorem rothPolyDerivativeRow_mem_kronHasse_span {m k : ℕ} (D : ℕ)
    (f : Fin k → MvPolynomial (Fin m) ℚ) (s : ℕ) :
    rothPolyDerivativeRow (fun j ↦ rothKronecker D (f j)) s ∈
      Submodule.span ℚ[X] (rothKronHasseJetRows D f s) := by
  induction s with
  | zero =>
      apply Submodule.subset_span
      refine ⟨0, by simp [rothMvOrder], ?_⟩
      ext j
      simp [rothPolyDerivativeRow, rothKronHasseRow, rothMvHasse_zero_index]
  | succ s ih =>
      have hder := rothKronHasseRowDerivative_mem_span D f ih
      rw [rothPolyRowDerivative_derivativeRow] at hder
      simpa [Nat.succ_eq_add_one] using hder

private theorem roth_exists_generalized_wronskian_of_bounded {m k D : ℕ}
    (hD : 1 < D) (f : Fin k → MvPolynomial (Fin m) ℚ)
    (hf : LinearIndependent ℚ f) (hb : ∀ j, rothKroneckerBounded D (f j)) :
    ∃ i : Fin k → RothMvIndex m,
      (∀ s, rothMvOrder (i s) ≤ s) ∧
        (𝓓          fun s j ↦ rothMvHasse (i s) (f j)) ≠ 0 := by
  classical
  let g : Fin k → ℚ[X] := fun j ↦ rothKronecker D (f j)
  have hg : LinearIndependent ℚ g :=
    rothKronecker_linearIndependent hD f hf hb
  let A : Matrix (Fin k) (Fin k) ℚ[X] :=
    fun s j ↦ 𝓀                    ^[s.val] (g j)
  have hA : A.det ≠ 0 := roth_poly_wronskian_ne_zero g hg
  have hArows : ∀ s : Fin k,
      A s ∈ Submodule.span ℚ[X] (rothKronHasseJetRows D f s) := by
    intro s
    exact rothPolyDerivativeRow_mem_kronHasse_span D f s
  obtain ⟨B, hB, hBrows⟩ :=
    roth_exists_nonsingular_rows_of_mem_span A
      (fun s ↦ rothKronHasseJetRows D f s) hA hArows
  choose i hi hrow using hBrows
  refine ⟨i, hi, ?_⟩
  let C : Matrix (Fin k) (Fin k) (MvPolynomial (Fin m) ℚ) :=
    fun s j ↦ rothMvHasse (i s) (f j)
  have hBC : B = (rothKronecker D).mapMatrix C := by
    ext s j
    rw [hrow s]
    rfl
  have hmapdet : rothKronecker D C.det = B.det := by
    rw [RingHom.map_det, ← hBC]
  intro hC
  apply hB
  rw [← hmapdet, hC, map_zero]

private def rothFinsuppL1 {α : Type*} (f : α →₀ ℤ) : ℕ :=
  ∑ a ∈ f.support, (f a).natAbs

private theorem rothFinsuppL1_sum_superset {α : Type*} (f : α →₀ ℤ) (s : Finset α)
    (hfs : f.support ⊆ s) :
    rothFinsuppL1 f = ∑ a ∈ s, (f a).natAbs := by
  unfold rothFinsuppL1
  apply 𝕩                 hfs
  intro a ha hnot
  rw [Finsupp.notMem_support_iff.mp hnot]
  simp

private theorem rothFinsuppL1_add {α : Type*} (f g : α →₀ ℤ) :
    rothFinsuppL1 (f + g) ≤ rothFinsuppL1 f + rothFinsuppL1 g := by
  classical
  let s := f.support ∪ g.support
  rw [rothFinsuppL1_sum_superset (f + g) s Finsupp.support_add]
  rw [rothFinsuppL1_sum_superset f s Ŗ                       ]
  rw [rothFinsuppL1_sum_superset g s ŕ                        ]
  rw [← 𝓈                     ]
  gcongr with a ha
  exact Int.natAbs_add_le _ _

private theorem rothFinsuppL1_neg {α : Type*} (f : α →₀ ℤ) :
    rothFinsuppL1 (-f) = rothFinsuppL1 f := by
  classical
  unfold rothFinsuppL1
  rw [Finsupp.support_neg]
  congr with a
  exact Int.natAbs_neg _

private theorem rothFinsuppL1_sub {α : Type*} (f g : α →₀ ℤ) :
    rothFinsuppL1 (f - g) ≤ rothFinsuppL1 f + rothFinsuppL1 g := by
  rw [sub_eq_add_neg]
  simpa [rothFinsuppL1_neg] using rothFinsuppL1_add f (-g)

private theorem rothFinsuppL1_single {α : Type*} (a : α) (c : ℤ) :
    rothFinsuppL1 (Finsupp.single a c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, rothFinsuppL1]
  · simp [rothFinsuppL1, hc]

private theorem rothFinsuppL1_finset_sum {α ι : Type*} (s : Finset ι)
    (f : ι → α →₀ ℤ) :
    rothFinsuppL1 (∑ a ∈ s, f a) ≤ ∑ a ∈ s, rothFinsuppL1 (f a) := by
  classical
  induction s using 𝓊                   with
  | empty => simp [rothFinsuppL1]
  | @insert a s ha ih =>
      simp only [𝓷                 ha]
      exact (rothFinsuppL1_add _ _).trans (𝔦                   ih _)

private theorem rothAddMonoidAlgebraL1_mul {M : Type*} [Add M]
    (f g : AddMonoidAlgebra ℤ M) :
    rothFinsuppL1 (f * g).coeff ≤
      rothFinsuppL1 f.coeff * rothFinsuppL1 g.coeff := by
  classical
  rw [AddMonoidAlgebra.mul_def, Finsupp.sum, AddMonoidAlgebra.coeff_sum]
  calc
    rothFinsuppL1 (∑ a ∈ f.coeff.support,
        (g.coeff.sum fun b d ↦ AddMonoidAlgebra.single (a + b) (f.coeff a * d)).coeff)
        ≤ ∑ a ∈ f.coeff.support,
          rothFinsuppL1 ((g.coeff.sum fun b d ↦
            AddMonoidAlgebra.single (a + b) (f.coeff a * d)).coeff) :=
      rothFinsuppL1_finset_sum f.coeff.support _
    _ = ∑ a ∈ f.coeff.support,
          rothFinsuppL1 (g.coeff.sum fun b d ↦
            Finsupp.single (a + b) (f.coeff a * d)) := by
      congr with a
      rw [Finsupp.sum, AddMonoidAlgebra.coeff_sum]
      rfl
    _ = ∑ a ∈ f.coeff.support,
          rothFinsuppL1 (∑ b ∈ g.coeff.support,
            Finsupp.single (a + b) (f.coeff a * g.coeff b)) := by
      congr with a
    _ ≤ ∑ a ∈ f.coeff.support, ∑ b ∈ g.coeff.support,
          rothFinsuppL1 (Finsupp.single (a + b) (f.coeff a * g.coeff b)) := by
      gcongr with a ha
      exact rothFinsuppL1_finset_sum g.coeff.support _
    _ = ∑ a ∈ f.coeff.support,
          (f.coeff a).natAbs * rothFinsuppL1 g.coeff := by
      congr with a
      simp only [rothFinsuppL1_single, 𝕍             ]
      unfold rothFinsuppL1
      rw [𝓒             ]
    _ = rothFinsuppL1 f.coeff * rothFinsuppL1 g.coeff := by
      unfold rothFinsuppL1
      rw [𝔊             ]

private theorem rothFinsuppL1_apply_le {α : Type*} (f : α →₀ ℤ) (a : α) :
    (f a).natAbs ≤ rothFinsuppL1 f := by
  classical
  by_cases ha : f a = 0
  · simp [ha]
  · exact 𝓭                    (fun b _hb ↦ 𝔄           (f b).natAbs)
      (Finsupp.mem_support_iff.mpr ha)

private def rothMvL1 {m : ℕ} (P : MvPolynomial (Fin m) ℤ) : ℕ :=
  rothFinsuppL1 (AddMonoidAlgebra.coeff P)

private theorem rothMvL1_coeff_le {m : ℕ} (P : MvPolynomial (Fin m) ℤ)
    (i : RothMvIndex m) : (P.coeff i).natAbs ≤ rothMvL1 P :=
  rothFinsuppL1_apply_le (AddMonoidAlgebra.coeff P) i

private theorem rothMvL1_eq_sum {m : ℕ} (P : MvPolynomial (Fin m) ℤ) :
    rothMvL1 P = ∑ i ∈ P.support, (P.coeff i).natAbs := by
  unfold rothMvL1 rothFinsuppL1
  rfl

private theorem rothMvL1_monomial {m : ℕ} (i : RothMvIndex m) (c : ℤ) :
    rothMvL1 (𝒳                     i c) = c.natAbs := by
  change rothFinsuppL1 (Finsupp.single i c) = c.natAbs
  exact rothFinsuppL1_single i c

private theorem rothMvL1_neg {m : ℕ} (P : MvPolynomial (Fin m) ℤ) :
    rothMvL1 (-P) = rothMvL1 P :=
  rothFinsuppL1_neg (AddMonoidAlgebra.coeff P)

private theorem rothMvL1_finset_sum {m : ℕ} {ι : Type*} (s : Finset ι)
    (P : ι → MvPolynomial (Fin m) ℤ) :
    rothMvL1 (∑ a ∈ s, P a) ≤ ∑ a ∈ s, rothMvL1 (P a) := by
  classical
  induction s using 𝓊                   with
  | empty => simp [rothMvL1, rothFinsuppL1]
  | @insert a s ha ih =>
      simp only [𝓷                 ha]
      exact (rothFinsuppL1_add _ _).trans (𝔦                   ih _)

private theorem rothMvL1_mul {m : ℕ} (P Q : MvPolynomial (Fin m) ℤ) :
    rothMvL1 (P * Q) ≤ rothMvL1 P * rothMvL1 Q := by
  classical
  rw [𝖖                   , Finsupp.sum]
  calc
    rothMvL1 (∑ a ∈ P.support,
        (AddMonoidAlgebra.coeff Q).sum fun b d ↦ 𝒳                     (a + b) (P.coeff a * d))
        ≤ ∑ a ∈ P.support,
          rothMvL1 ((AddMonoidAlgebra.coeff Q).sum fun b d ↦
            𝒳                     (a + b) (P.coeff a * d)) :=
      rothMvL1_finset_sum P.support _
    _ = ∑ a ∈ P.support,
          rothMvL1 (∑ b ∈ Q.support,
            𝒳                     (a + b) (P.coeff a * Q.coeff b)) := by
      congr with a
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support,
          rothMvL1 (𝒳                     (a + b) (P.coeff a * Q.coeff b)) := by
      gcongr with a ha
      exact rothMvL1_finset_sum Q.support _
    _ = ∑ a ∈ P.support, (P.coeff a).natAbs * rothMvL1 Q := by
      congr with a
      simp_rw [rothMvL1_monomial, 𝕍             ]
      unfold rothMvL1 rothFinsuppL1
      rw [← 𝓑                                      , ← 𝓒             ]
      rfl
    _ = rothMvL1 P * rothMvL1 Q := by
      unfold rothMvL1 rothFinsuppL1
      rw [← 𝓑                                      , 𝔊             ]
      rfl

private theorem rothMvL1_one {m : ℕ} :
    rothMvL1 (1 : MvPolynomial (Fin m) ℤ) = 1 := by
  rw [show (1 : MvPolynomial (Fin m) ℤ) = 𝒳                     0 1 by simp,
    rothMvL1_monomial]
  norm_num

private theorem rothMvL1_finset_prod {m : ℕ} {J : Type*}
    (s : Finset J) (P : J → MvPolynomial (Fin m) ℤ) :
    rothMvL1 (∏ j ∈ s, P j) ≤ ∏ j ∈ s, rothMvL1 (P j) := by
  classical
  induction s using 𝓊                   with
  | empty => simp [rothMvL1_one]
  | @insert j s hjs ih =>
      simp only [𝔥                  hjs]
      exact (rothMvL1_mul _ _).trans (𝒽                   _ ih)

private theorem rothMvL1_det_le {m k B : ℕ}
    (M : Matrix (Fin k) (Fin k) (MvPolynomial (Fin m) ℤ))
    (hM : ∀ s t, rothMvL1 (M s t) ≤ B) :
    rothMvL1 M.det ≤ k.factorial * B ^ k := by
  classical
  rw [𝓽               ]
  calc
    rothMvL1 (∑ σ, Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤
        ∑ σ ∈ 𝒻          ,
          rothMvL1 (Equiv.Perm.sign σ • ∏ i, M (σ i) i) :=
      rothMvL1_finset_sum 𝒻           _
    _ = ∑ σ : Equiv.Perm (Fin k), rothMvL1 (∏ i, M (σ i) i) := by
      apply 𝒬                rfl
      intro σ _hσ
      obtain hsign | hsign := 𝔧                   (Equiv.Perm.sign σ)
      · simp [hsign]
      · simp [hsign, rothMvL1_neg]
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), B ^ k := by
      gcongr with σ
      calc
        rothMvL1 (∏ i, M (σ i) i) ≤ ∏ i, rothMvL1 (M (σ i) i) :=
          rothMvL1_finset_prod 𝒻           _
        _ ≤ ∏ _i : Fin k, B := by
          gcongr with i
          exact hM (σ i) i
        _ = B ^ k := by simp
    _ = k.factorial * B ^ k := by
      rw [Œ               , Finset.card_univ, ľ                , 𝔐               ]
      rfl

private def rothDegreeBound {m : ℕ} (P : MvPolynomial (Fin m) ℤ)
    (r : Fin m → ℕ) : Prop :=
  ∀ j ∈ P.support, ∀ h, j h ≤ r h

private def rothDegreeBoundOver {m : ℕ} {R : Type*} [CommSemiring R]
    (P : MvPolynomial (Fin m) R) (r : Fin m → ℕ) : Prop :=
  ∀ j ∈ P.support, ∀ h, j h ≤ r h

private theorem rothDegreeBound_add {m : ℕ}
    {P Q : MvPolynomial (Fin m) ℤ} {r : Fin m → ℕ}
    (hP : rothDegreeBound P r) (hQ : rothDegreeBound Q r) :
    rothDegreeBound (P + Q) r := by
  intro i hi h
  rcases ś.mp                (𝖏                        hi) with hiP | hiQ
  · exact hP i hiP h
  · exact hQ i hiQ h

private theorem rothDegreeBound_mul {m : ℕ}
    {P Q : MvPolynomial (Fin m) ℤ} {r s : Fin m → ℕ}
    (hP : rothDegreeBound P r) (hQ : rothDegreeBound Q s) :
    rothDegreeBound (P * Q) (fun h ↦ r h + s h) := by
  intro i hi h
  obtain ⟨u, hu, v, hv, huv⟩ := 𝕷.mp              (𝔱                        P Q hi)
  rw [← huv, Finsupp.add_apply]
  exact 𝔎              (hP u hu h) (hQ v hv h)

private theorem rothDegreeBound_smul {m : ℕ}
    {P : MvPolynomial (Fin m) ℤ} {r : Fin m → ℕ}
    (hP : rothDegreeBound P r) (c : ℤ) : rothDegreeBound (c • P) r := by
  intro i hi h
  exact hP i (𝖌                         hi) h

private theorem rothDegreeBound_finset_sum {m : ℕ} {J : Type*}
    (s : Finset J) {P : J → MvPolynomial (Fin m) ℤ} {r : Fin m → ℕ}
    (hP : ∀ j ∈ s, rothDegreeBound (P j) r) :
    rothDegreeBound (∑ j ∈ s, P j) r := by
  classical
  induction s using 𝓊                   with
  | empty => simp [rothDegreeBound]
  | @insert j s hjs ih =>
      rw [𝓷                 hjs]
      exact rothDegreeBound_add (hP j (𝓨                      _ _))
        (ih fun t ht ↦ hP t (𝓠                        ht))

private theorem rothDegreeBound_finset_prod {m : ℕ} {J : Type*}
    (s : Finset J) {P : J → MvPolynomial (Fin m) ℤ} {r : Fin m → ℕ}
    (hP : ∀ j ∈ s, rothDegreeBound (P j) r) :
    rothDegreeBound (∏ j ∈ s, P j) (fun h ↦ s.card * r h) := by
  classical
  induction s using 𝓊                   with
  | empty =>
      intro i hi h
      simp only [Finset.card_empty, zero_mul]
      rw [𝕪                , 𝖍                       ] at hi
      rw [Ŝ.mp                    hi]
      simp
  | @insert j s hjs ih =>
      rw [𝔥                  hjs]
      have hmul := rothDegreeBound_mul
        (hP j (𝓨                      _ _))
        (ih fun t ht ↦ hP t (𝓠                        ht))
      simpa [Finset.card_insert_of_notMem hjs, Nat.add_mul, add_comm] using hmul

private theorem rothDegreeBound_det {m k : ℕ}
    (M : Matrix (Fin k) (Fin k) (MvPolynomial (Fin m) ℤ))
    (r : Fin m → ℕ) (hM : ∀ s t, rothDegreeBound (M s t) r) :
    rothDegreeBound M.det (fun h ↦ k * r h) := by
  classical
  rw [𝓽               ]
  apply rothDegreeBound_finset_sum 𝒻          
  intro σ _hσ
  apply rothDegreeBound_smul
  simpa using rothDegreeBound_finset_prod 𝒻          
    (fun t _ht ↦ hM (σ t) t)

private theorem rothDegreeBoundOver_hasse {m : ℕ} {R : Type*} [CommSemiring R]
    {P : MvPolynomial (Fin m) R} {r : Fin m → ℕ} (hP : rothDegreeBoundOver P r)
    (i : RothMvIndex m) :
    rothDegreeBoundOver (rothMvHasse i P) r := by
  intro k hk h
  have hcoeff := 𝒦.mp                            hk
  rw [rothMvHasse_coeff] at hcoeff
  have hPk : P.coeff (k + i) ≠ 0 := by
    intro hz
    exact hcoeff (by rw [hz, mul_zero])
  have hmem : k + i ∈ P.support := 𝒦.mpr                            hPk
  exact (𝔘                (k h) (i h)).trans (hP (k + i) hmem h)

private theorem rothHasseDet_degreeBound {m k : ℕ}
    {P : MvPolynomial (Fin m) ℤ} {r : Fin m → ℕ}
    (hP : rothDegreeBound P r) (u v : Fin k → RothMvIndex m) :
    rothDegreeBound (rothHasseDet P u v) (fun h ↦ k * r h) := by
  apply rothDegreeBound_det
  intro s t
  exact rothDegreeBoundOver_hasse hP (u s + v t)

private theorem rothMvHasse_eq_zero_of_exponent_gt {m : ℕ} {R : Type*}
    [CommSemiring R] {P : MvPolynomial (Fin m) R} {r : Fin m → ℕ}
    (hP : rothDegreeBoundOver P r) {i : RothMvIndex m} {h : Fin m}
    (hi : r h < i h) : rothMvHasse i P = 0 := by
  ext k
  rw [rothMvHasse_coeff, 𝔵                      ]
  have hnot : k + i ∉ P.support := by
    intro hmem
    have := hP (k + i) hmem h
    simp only [Finsupp.add_apply] at this
    omega
  rw [𝔟.mp                               hnot, mul_zero]

private theorem rothDegreeBoundOver_map {m : ℕ} {R S : Type*}
    [CommSemiring R] [CommSemiring S] (f : R →+* S)
    {P : MvPolynomial (Fin m) R} {r : Fin m → ℕ} (hP : rothDegreeBoundOver P r) :
    rothDegreeBoundOver (𝒥                f P) r := by
  intro k hk h
  exact hP k (𝖎                               f P hk) h

private theorem roth_exists_generalized_wronskian {m k : ℕ}
    (f : Fin k → MvPolynomial (Fin m) ℚ) (r : Fin m → ℕ)
    (hf : LinearIndependent ℚ f) (hdeg : ∀ j, rothDegreeBoundOver (f j) r) :
    ∃ i : Fin k → RothMvIndex m,
      (∀ s, rothMvOrder (i s) ≤ s) ∧
        (𝓓          fun s j ↦ rothMvHasse (i s) (f j)) ≠ 0 := by
  classical
  let D := 2 + ∑ h, r h
  have hD : 1 < D := by
    dsimp [D]
    omega
  have hb : ∀ j, rothKroneckerBounded D (f j) := by
    intro j i hi h
    have hir := hdeg j i hi h
    have hrsum : r h ≤ ∑ t, r t := by
      exact 𝓭                    (fun _ _ ↦ 𝔄           _) (𝓌               h)
    dsimp [D]
    omega
  exact roth_exists_generalized_wronskian_of_bounded hD f hf hb

private noncomputable def rothLastEquiv (R : Type*) [CommSemiring R] (n : ℕ) :
    MvPolynomial (Fin (n + 1)) R ≃ₐ[R] Polynomial (MvPolynomial (Fin n) R) :=
  (𝔲                        R finSuccEquivLast).trans
    (𝖕                            R (Fin n))

private theorem roth_equivMapDomain_symm {A B M : Type*} [Zero M]
    (e : A ≃ B) (d : B →₀ M) :
    Finsupp.equivMapDomain e (Finsupp.equivMapDomain e.symm d) = d := by
  ext b
  simp [Finsupp.equivMapDomain_apply]

private noncomputable def rothLastIndex {n : ℕ} (i : RothMvIndex n) (a : ℕ) :
    RothMvIndex (n + 1) :=
  (Finsupp.equivCongrLeft finSuccEquivLast).symm (Finsupp.optionElim a i)

private theorem rothLastIndex_castSucc {n : ℕ} (i : RothMvIndex n) (a : ℕ)
    (h : Fin n) : rothLastIndex i a h.castSucc = i h := by
  have heq : (Finsupp.equivCongrLeft finSuccEquivLast) (rothLastIndex i a) =
      Finsupp.optionElim a i := by
    simpa [rothLastIndex, Finsupp.equivCongrLeft_apply] using
      roth_equivMapDomain_symm finSuccEquivLast (Finsupp.optionElim a i)
  have := congrArg (fun d : Option (Fin n) →₀ ℕ ↦ d (some h)) heq
  simpa [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_eq_mapDomain] using this

private theorem rothLastIndex_last {n : ℕ} (i : RothMvIndex n) (a : ℕ) :
    rothLastIndex i a (Fin.last n) = a := by
  have heq : (Finsupp.equivCongrLeft finSuccEquivLast) (rothLastIndex i a) =
      Finsupp.optionElim a i := by
    simpa [rothLastIndex, Finsupp.equivCongrLeft_apply] using
      roth_equivMapDomain_symm finSuccEquivLast (Finsupp.optionElim a i)
  have := congrArg (fun d : Option (Fin n) →₀ ℕ ↦ d none) heq
  simpa [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_eq_mapDomain] using this

private noncomputable def rothLastTail {n : ℕ} (d : RothMvIndex (n + 1)) :
    RothMvIndex n :=
  ((Finsupp.equivCongrLeft finSuccEquivLast) d).some

private theorem rothLastTail_apply {n : ℕ} (d : RothMvIndex (n + 1)) (h : Fin n) :
    rothLastTail d h = d h.castSucc := by
  simp [rothLastTail, Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_apply]

private theorem rothLastIndex_eta {n : ℕ} (d : RothMvIndex (n + 1)) :
    rothLastIndex (rothLastTail d) (d (Fin.last n)) = d := by
  ext h
  refine Fin.lastCases ?_ (fun j ↦ ?_) h
  · rw [rothLastIndex_last]
  · rw [rothLastIndex_castSucc, rothLastTail_apply]

private theorem rothLastIndex_left_injective {n : ℕ} (a : ℕ) :
    𝓲                  (fun i : RothMvIndex n ↦ rothLastIndex i a) := by
  intro i j hij
  ext h
  have := congrArg (fun d : RothMvIndex (n + 1) ↦ d h.castSucc) hij
  simpa [rothLastIndex_castSucc] using this

private theorem rothLastIndex_add {n : ℕ} (i j : RothMvIndex n) (a b : ℕ) :
    rothLastIndex (i + j) (a + b) = rothLastIndex i a + rothLastIndex j b := by
  ext h
  refine Fin.lastCases ?_ (fun t ↦ ?_) h
  · simp [rothLastIndex_last]
  · simp [rothLastIndex_castSucc]

private theorem rothMvWeight_lastIndex {n : ℕ} (r : Fin (n + 1) → ℕ)
    (i : RothMvIndex n) (a : ℕ) :
    rothMvWeight r (rothLastIndex i a) =
      rothMvWeight (fun h ↦ r h.castSucc) i + (a : ℝ) / r (Fin.last n) := by
  unfold rothMvWeight
  rw [Fin.sum_univ_castSucc]
  simp only [rothLastIndex_castSucc, rothLastIndex_last]

private theorem rothLastEquiv_coeff_coeff {n : ℕ} {R : Type*} [CommSemiring R]
    (P : MvPolynomial (Fin (n + 1)) R) (a : ℕ) (i : RothMvIndex n) :
    ((rothLastEquiv R n P).coeff a).coeff i = P.coeff (rothLastIndex i a) := by
  let d := rothLastIndex i a
  have hmap : Finsupp.mapDomain finSuccEquivLast d = Finsupp.optionElim a i := by
    rw [← Finsupp.equivMapDomain_eq_mapDomain]
    change (Finsupp.equivCongrLeft finSuccEquivLast) d = _
    simpa [d, rothLastIndex, Finsupp.equivCongrLeft_apply] using
      roth_equivMapDomain_symm finSuccEquivLast (Finsupp.optionElim a i)
  unfold rothLastEquiv
  rw [AlgEquiv.trans_apply, 𝖔                                       ]
  rw [← hmap, 𝔣                             ,
    𝖜                                   finSuccEquivLast finSuccEquivLast.injective]

private theorem rothLastEquiv_natDegree_le {n : ℕ} {R : Type*} [CommSemiring R]
    {P : MvPolynomial (Fin (n + 1)) R} {r : Fin (n + 1) → ℕ}
    (hP : rothDegreeBoundOver P r) :
    (rothLastEquiv R n P).natDegree ≤ r (Fin.last n) := by
  rw [𝓦                                        ]
  intro a ha
  by_contra hne
  obtain ⟨i, hi⟩ := 𝓹.mpr                             hne
  have hcoeff : P.coeff (rothLastIndex i a) ≠ 0 := by
    rw [← rothLastEquiv_coeff_coeff]
    exact 𝒦.mp                            hi
  have hmem : rothLastIndex i a ∈ P.support := 𝒦.mpr                            hcoeff
  have := hP (rothLastIndex i a) hmem (Fin.last n)
  rw [rothLastIndex_last] at this
  omega

private theorem rothLastEquiv_coeff_degreeBound {n : ℕ} {R : Type*}
    [CommSemiring R] {P : MvPolynomial (Fin (n + 1)) R}
    {r : Fin (n + 1) → ℕ} (hP : rothDegreeBoundOver P r) (a : ℕ) :
    rothDegreeBoundOver ((rothLastEquiv R n P).coeff a)
      (fun h ↦ r h.castSucc) := by
  intro i hi h
  have hcoeff : P.coeff (rothLastIndex i a) ≠ 0 := by
    rw [← rothLastEquiv_coeff_coeff]
    exact 𝒦.mp                            hi
  simpa [rothLastIndex_castSucc] using
    hP (rothLastIndex i a) (𝒦.mpr                            hcoeff) h.castSucc

private theorem rothLastEquiv_map {n : ℕ} {R S : Type*}
    [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial (Fin (n + 1)) R) :
    rothLastEquiv S n (𝒥                f P) =
      𝒩              (𝒥                f) (rothLastEquiv R n P) := by
  ext a i
  rw [rothLastEquiv_coeff_coeff, 𝓎                     , 𝓂                   ,
    𝓎                     , rothLastEquiv_coeff_coeff]

private theorem rothMvL1_lastEquiv_coeff_le {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) ℤ) (a : ℕ) :
    rothMvL1 ((rothLastEquiv ℤ n P).coeff a) ≤ rothMvL1 P := by
  classical
  let Q := (rothLastEquiv ℤ n P).coeff a
  let f : RothMvIndex n → RothMvIndex (n + 1) := fun i ↦ rothLastIndex i a
  have hf : 𝓲                  f := rothLastIndex_left_injective a
  have hsubset : Q.support.image f ⊆ P.support := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := Ş.mp                hd
    apply 𝒦.mpr                           
    rw [← rothLastEquiv_coeff_coeff]
    exact 𝒦.mp                            hi
  rw [rothMvL1_eq_sum, rothMvL1_eq_sum]
  calc
    ∑ i ∈ Q.support, (Q.coeff i).natAbs =
        ∑ d ∈ Q.support.image f, (P.coeff d).natAbs := by
      rw [ő               ]
      · apply 𝒬                rfl
        intro i _hi
        rw [rothLastEquiv_coeff_coeff]
      · exact fun _i _hi _j _hj hij ↦ hf hij
    _ ≤ ∑ d ∈ P.support, (P.coeff d).natAbs :=
      𝓰                                     hsubset (fun _ _ _ ↦ 𝔄           _)

private theorem rothLastEquiv_eval {n : ℕ} {R : Type*} [CommSemiring R]
    (x : Fin n → R) (y : R) (P : MvPolynomial (Fin (n + 1)) R) :
    𝒞                 (Fin.lastCases y x) P =
      𝒯               y
        (𝒩              (𝒞                 x) (rothLastEquiv R n P)) := by
  have h := 𝖓                                      R (Fin n) x y
    ((𝔲                        R finSuccEquivLast) P)
  rw [𝔣                             , 𝖙                       ] at h
  change 𝒞                 _ P = _ at h
  have hfun : (fun z : Fin (n + 1) ↦ Fin.lastCases y x z) =
      (fun z : Option (Fin n) ↦ z.elim y x) ∘ finSuccEquivLast := by
    funext z
    refine Fin.lastCases ?_ (fun j ↦ ?_) z <;> simp
  rw [hfun]
  simpa [rothLastEquiv] using h

private noncomputable def rothLastSlice {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) ℤ) (i : RothMvIndex n) : ℤ[X] :=
  ∑ a ∈ (rothLastEquiv ℤ n P).support,
    𝓿                   a (((rothLastEquiv ℤ n P).coeff a).coeff i)

private theorem rothLastSlice_coeff {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) ℤ) (i : RothMvIndex n) (a : ℕ) :
    (rothLastSlice P i).coeff a = P.coeff (rothLastIndex i a) := by
  classical
  rw [rothLastSlice, 𝓇                         ]
  by_cases ha : a ∈ (rothLastEquiv ℤ n P).support
  · rw [𝓛                    a]
    · simp [rothLastEquiv_coeff_coeff]
    · intro b hb hba
      simp [𝓙                        , hba]
    · exact fun hnot ↦ (hnot ha).elim
  · rw [𝓧                 ]
    · rw [← rothLastEquiv_coeff_coeff]
      simpa using (congrArg (fun Q : MvPolynomial (Fin n) ℤ ↦ Q.coeff i)
        (𝓣.mp                             ha)).symm
    · intro b hb
      have hba : b ≠ a := fun hba ↦ ha (hba ▸ hb)
      simp [𝓙                        , hba]

private theorem rothLastSlice_map_eq_C_mul_of_factorization {n : ℕ}
    (U : MvPolynomial (Fin (n + 1)) ℤ) (V : MvPolynomial (Fin n) ℤ)
    (W : ℚ[X]) (i : RothMvIndex n)
    (hfactor :
      rothLastEquiv ℚ n (𝒥                (algebraMap ℤ ℚ) U) =
        𝒢            (𝒥                (algebraMap ℤ ℚ) V) *
          𝒩              𝒪              W) :
    𝒩              (algebraMap ℤ ℚ) (rothLastSlice U i) =
      𝒢            ((V.coeff i : ℤ) : ℚ) * W := by
  ext a
  have hcoeff := congrArg
    (fun Q : Polynomial (MvPolynomial (Fin n) ℚ) ↦ (Q.coeff a).coeff i) hfactor
  rw [𝓂                   , rothLastSlice_coeff]
  rw [rothLastEquiv_coeff_coeff, 𝓎                     ] at hcoeff
  simp only [𝓔                     , 𝓂                   ] at hcoeff
  rw [mul_comm, 𝓚                       , 𝓎                     ] at hcoeff
  simpa [mul_comm] using hcoeff

private theorem rothLastEquiv_hasse_coeff {n : ℕ} {R : Type*} [CommSemiring R]
    (P : MvPolynomial (Fin (n + 1)) R) (i : RothMvIndex n) (a b : ℕ) :
    (rothLastEquiv R n (rothMvHasse (rothLastIndex i a) P)).coeff b =
      rothMvHasse i ((𝒴                     a (rothLastEquiv R n P)).coeff b) := by
  ext j
  rw [rothLastEquiv_coeff_coeff, rothMvHasse_coeff, rothMvHasse_coeff,
    𝓖                          , ← 𝔃                        ,
    𝓚                       , rothLastEquiv_coeff_coeff]
  rw [Fin.prod_univ_castSucc]
  simp only [rothLastIndex_add, rothLastIndex_castSucc, rothLastIndex_last,
    Finsupp.add_apply]
  ring

private theorem rothLastEquiv_hasse_of_tensor_decomposition {n k : ℕ}
    (Q : Polynomial (MvPolynomial (Fin n) ℚ))
    (phi : Fin k → MvPolynomial (Fin n) ℚ) (psi : Fin k → ℚ[X])
    (hQ : Q = ∑ j, 𝒢            (phi j) * 𝒩              𝒪              (psi j))
    (i : RothMvIndex n) (a : ℕ) :
    rothLastEquiv ℚ n
        (rothMvHasse (rothLastIndex i a) ((rothLastEquiv ℚ n).symm Q)) =
      ∑ j, 𝒢            (rothMvHasse i (phi j)) *
        𝒩              𝒪              (𝒴                     a (psi j)) := by
  ext b l
  rw [rothLastEquiv_hasse_coeff, AlgEquiv.apply_symm_apply,
    𝓇                         ]
  simp only [𝓔                     , 𝓖                          ]
  rw [hQ, 𝓇                         ]
  simp only [𝓔                     , 𝓂                   ]
  rw [← 𝔃                        , ← 𝓩                         ,
    rothMvHasse_smul, rothMvHasse_finset_sum, 𝓜                      ,
    𝓍                     ]
  rw [ŗ              , 𝓍                     ]
  apply 𝒬                rfl
  intro j _hj
  rw [show phi j * 𝒪              ((psi j).coeff (b + a)) =
      (psi j).coeff (b + a) • phi j by
        rw [𝓩                         ]
        ring,
    rothMvHasse_smul, 𝓜                      ]
  simp only [smul_eq_mul]
  rw [mul_comm (rothMvHasse i (phi j)), 𝓚                       ,
    𝓖                          ]
  ring

private theorem roth_exists_tensor_decomposition {n : ℕ}
    (Q : Polynomial (MvPolynomial (Fin n) ℚ)) (hQ : Q ≠ 0) :
    ∃ (k : ℕ) (phi : Fin k → MvPolynomial (Fin n) ℚ) (psi : Fin k → ℚ[X]),
      0 < k ∧ k ≤ Q.natDegree + 1 ∧
        (∀ j, ∃ a ∈ Q.support, phi j = Q.coeff a) ∧
        (∀ j, (psi j).natDegree ≤ Q.natDegree) ∧
        LinearIndependent ℚ phi ∧ LinearIndependent ℚ psi ∧
        Q = ∑ j, 𝒢            (phi j) * 𝒩              𝒪              (psi j) := by
  classical
  let S : Set (MvPolynomial (Fin n) ℚ) :=
    𝕹         fun a : Q.support ↦ Q.coeff a
  let _ : Module.Finite ℚ (Submodule.span ℚ S) :=
    Module.Finite.span_of_finite ℚ (𝕺                _)
  let k := Module.finrank ℚ (Submodule.span ℚ S)
  have hspanNontrivial : Nontrivial (Submodule.span ℚ S) := by
    obtain ⟨b, hb⟩ := Č.mpr                           hQ
    have hbne : Q.coeff b ≠ 0 := 𝔰.mp                          hb
    have hbmem : Q.coeff b ∈ Submodule.span ℚ S :=
      Submodule.subset_span ⟨⟨b, hb⟩, rfl⟩
    rw [nontrivial_iff]
    refine ⟨⟨Q.coeff b, hbmem⟩, 0, ?_⟩
    intro heq
    apply hbne
    exact congrArg Subtype.val heq
  have hkPos : 0 < k := Module.finrank_pos_iff.mpr hspanNontrivial
  obtain ⟨phi, hphiS, hphiSpan, hphi⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq ℚ S
  have hcoeffSpan : ∀ a : ℕ, Q.coeff a ∈ Submodule.span ℚ (𝕹         phi) := by
    intro a
    rw [hphiSpan]
    by_cases ha : a ∈ Q.support
    · exact Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩
    · rw [𝓣.mp                             ha]
      exact Submodule.zero_mem _
  have hcoordExists : ∀ a : ℕ, ∃ c : Fin k → ℚ,
      ∑ j, c j • phi j = Q.coeff a := by
    intro a
    exact (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hcoeffSpan a)
  choose c hc using hcoordExists
  let psi : Fin k → ℚ[X] := fun j ↦
    ∑ a ∈ Q.support, 𝓿                   a (c a j)
  have hcZero {a : ℕ} (ha : a ∉ Q.support) : ∀ j, c a j = 0 := by
    have hsum : ∑ j, c a j • phi j = 0 := by
      rw [hc a, 𝓣.mp                             ha]
    exact 𝓃.mp                             hphi (c a) hsum
  have hpsiCoeff : ∀ (j : Fin k) (a : ℕ), (psi j).coeff a = c a j := by
    intro j a
    dsimp [psi]
    rw [𝓇                         ]
    by_cases ha : a ∈ Q.support
    · rw [𝓛                    a]
      · simp
      · intro b hb hba
        simp [𝓙                        , hba]
      · exact fun hnot ↦ (hnot ha).elim
    · rw [𝓧                 ]
      · exact (hcZero ha j).symm
      · intro b hb
        have hba : b ≠ a := fun hba ↦ ha (hba ▸ hb)
        simp [𝓙                        , hba]
  choose a ha using hphiS
  have haCoeff : ∀ j, phi j = Q.coeff (a j) := fun j ↦ (ha j).symm
  have haInjective : 𝓲                  a := by
    intro i j hij
    apply hphi.injective
    rw [haCoeff i, haCoeff j, hij]
  have hkSupport : k ≤ Q.support.card := by
    simpa using Ŀ                            a haInjective
  have hsupportDegree : Q.support.card ≤ Q.natDegree + 1 := by
    simpa using 𝕢                   𝔏                                          
  have hkDegree : k ≤ Q.natDegree + 1 := hkSupport.trans hsupportDegree
  have hcSelected : ∀ (j t : Fin k), c (a j) t = if t = j then 1 else 0 := by
    intro j
    let e : Fin k → ℚ := fun t ↦ if t = j then 1 else 0
    have heSum : ∑ t, e t • phi t = phi j := by
      simp [e]
    have hdiff : ∑ t, (c (a j) t - e t) • phi t = 0 := by
      simp only [sub_smul]
      rw [𝓸                     ]
      rw [hc (a j), ← haCoeff j, heSum, sub_self]
    have hz := 𝓃.mp                             hphi
      (fun t ↦ c (a j) t - e t) hdiff
    intro t
    exact sub_eq_zero.mp (hz t)
  have hpsi : LinearIndependent ℚ psi := by
    rw [𝓃                            ]
    intro d hd j
    have hcoeff := congrArg (fun P : ℚ[X] ↦ P.coeff (a j)) hd
    have hcoeff' : ∑ t, d t * (psi t).coeff (a j) = 0 := by
      simpa using hcoeff
    have hcoeff'' : ∑ t, d t * c (a j) t = 0 := by
      calc
        ∑ t, d t * c (a j) t = ∑ t, d t * (psi t).coeff (a j) := by
          apply 𝒬                rfl
          intro t _ht
          rw [hpsiCoeff]
        _ = 0 := hcoeff'
    simpa [hcSelected j] using hcoeff''
  have hpsiDegree : ∀ j, (psi j).natDegree ≤ Q.natDegree := by
    intro j
    rw [𝓦                                        ]
    intro b hb
    rw [hpsiCoeff]
    apply hcZero
    intro hmem
    exact (not_le_of_gt hb) (Ğ                                   b hmem)
  have hdecomp : Q =
      ∑ j, 𝒢            (phi j) * 𝒩              𝒪              (psi j) := by
    apply 𝕣             
    intro b
    rw [𝓇                         ]
    simp only [𝓔                     , 𝓂                   , hpsiCoeff]
    simpa [𝓻               , mul_comm] using (hc b).symm
  exact ⟨k, phi, psi, hkPos, hkDegree,
    fun j ↦ ⟨a j, (a j).property, haCoeff j⟩, hpsiDegree, hphi, hpsi, hdecomp⟩

private theorem rothHasseDet_lastEquiv_factorization {n k : ℕ}
    (P : MvPolynomial (Fin (n + 1)) ℚ)
    (phi : Fin k → MvPolynomial (Fin n) ℚ) (psi : Fin k → ℚ[X])
    (hP : rothLastEquiv ℚ n P =
      ∑ j, 𝒢            (phi j) * 𝒩              𝒪              (psi j))
    (i : Fin k → RothMvIndex n) :
    rothLastEquiv ℚ n
        (rothHasseDet P
          (fun s ↦ rothLastIndex (i s) 0)
          (fun t ↦ rothLastIndex 0 t.val)) =
      𝒢            (𝓓          fun s j ↦ rothMvHasse (i s) (phi j)) *
        𝒩              𝒪             
          (𝓓          fun t j ↦ 𝒴                     t.val (psi j)) := by
  classical
  let V : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) ℚ) :=
    fun s j ↦ rothMvHasse (i s) (phi j)
  let H : Matrix (Fin k) (Fin k) ℚ[X] :=
    fun t j ↦ 𝒴                     t.val (psi j)
  let B : Matrix (Fin k) (Fin k) (MvPolynomial (Fin (n + 1)) ℚ) :=
    fun s t ↦ rothMvHasse
      (rothLastIndex (i s) 0 + rothLastIndex 0 t.val) P
  let A : Matrix (Fin k) (Fin k) (Polynomial (MvPolynomial (Fin n) ℚ)) :=
    fun s t ↦ rothLastEquiv ℚ n
      (rothMvHasse (rothLastIndex (i s) t.val) P)
  let VC : Matrix (Fin k) (Fin k) (Polynomial (MvPolynomial (Fin n) ℚ)) :=
    fun s j ↦ 𝒢            (V s j)
  let HC : Matrix (Fin k) (Fin k) (Polynomial (MvPolynomial (Fin n) ℚ)) :=
    fun j t ↦ 𝒩              𝒪              (H t j)
  have hA : A = VC * HC := by
    funext s t
    rw [ņ               ]
    dsimp [A, VC, HC, V, H]
    simpa using rothLastEquiv_hasse_of_tensor_decomposition
      (rothLastEquiv ℚ n P) phi psi hP (i s) t.val
  have hleft : rothLastEquiv ℚ n
        (rothHasseDet P
          (fun s ↦ rothLastIndex (i s) 0)
          (fun t ↦ rothLastIndex 0 t.val)) = A.det := by
    unfold rothHasseDet
    change rothLastEquiv ℚ n B.det = A.det
    calc
      rothLastEquiv ℚ n B.det =
          ((rothLastEquiv ℚ n).toRingHom.mapMatrix B).det :=
        RingHom.map_det (rothLastEquiv ℚ n).toRingHom B
      _ = A.det := by
        apply congrArg 𝓓         
        apply Ň         
        intro s t
        change rothLastEquiv ℚ n (rothMvHasse (rothLastIndex (i s) 0 + rothLastIndex 0 t.val) P) = rothLastEquiv ℚ n (rothMvHasse (rothLastIndex (i s) t.val) P)
        rw [← rothLastIndex_add]
        simp
  rw [hleft, hA, ō             ]
  have hVC : VC.det = 𝒢            V.det := by
    have hmatrix : VC = V.map 𝒢            := by
      funext s j
      rfl
    rw [hmatrix]
    exact (RingHom.map_det
      (𝒢            : MvPolynomial (Fin n) ℚ →+* Polynomial (MvPolynomial (Fin n) ℚ)) V).symm
  have hHC : HC.det = 𝒩              𝒪              H.det := by
    let f : ℚ[X] →+* Polynomial (MvPolynomial (Fin n) ℚ) :=
      𝔔                     𝒪             
    have hmatrix : HC = f.mapMatrix H.transpose := by
      ext j t
      rfl
    have hmapMatrix : f.mapMatrix H.transpose = H.transpose.map f := by
      rfl
    calc
      HC.det = (f.mapMatrix H.transpose).det := congrArg 𝓓          hmatrix
      _ = (H.transpose.map f).det := congrArg 𝓓          hmapMatrix
      _ = f H.transpose.det := (RingHom.map_det f H.transpose).symm
      _ = f H.det := by rw [ŋ                   ]
      _ = 𝒩              𝒪              H.det := rfl
  rw [hVC, hHC]

private theorem rothMvHasse_eval_last_of_factorization {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) ℚ) (V : MvPolynomial (Fin n) ℚ)
    (W : ℚ[X])
    (hfactor : rothLastEquiv ℚ n P =
      𝒢            V * 𝒩              𝒪              W)
    (x : Fin n → ℚ) (y : ℚ) (i : RothMvIndex n) (a : ℕ) :
    𝒞                 (Fin.lastCases y x)
        (rothMvHasse (rothLastIndex i a) P) =
      𝒞                 x (rothMvHasse i V) *
        (𝒴                     a W).eval y := by
  let phi : Fin 1 → MvPolynomial (Fin n) ℚ := fun _ ↦ V
  let psi : Fin 1 → ℚ[X] := fun _ ↦ W
  have hdecomp : rothLastEquiv ℚ n P =
      ∑ j, 𝒢            (phi j) * 𝒩              𝒪              (psi j) := by
    rw [hfactor]
    simp [phi, psi]
  have hhasse := rothLastEquiv_hasse_of_tensor_decomposition
    (rothLastEquiv ℚ n P) phi psi hdecomp i a
  have hhasse' :
      rothLastEquiv ℚ n (rothMvHasse (rothLastIndex i a) P) =
        𝒢            (rothMvHasse i V) *
          𝒩              𝒪              (𝒴                     a W) := by
    simpa [phi, psi] using hhasse
  have hcomp : (𝒞                 x).comp 𝒪              = RingHom.id ℚ := by
    ext z
    simp
  rw [rothLastEquiv_eval, hhasse', 𝔛                 , 𝓶               ,
    𝔜                 , hcomp, ĕ                , Ĥ                  ,
    𝕖                ]

private theorem rothLastSlice_hasse_eval {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) ℤ) (i : RothMvIndex n)
    (a : ℕ) (y : ℚ) :
    𝒞                 (Fin.lastCases y (fun _ ↦ 0))
        (rothMvHasse (rothLastIndex i a)
          (𝒥                (algebraMap ℤ ℚ) P)) =
      (𝒴                     a
        (𝒩              (algebraMap ℤ ℚ) (rothLastSlice P i))).eval y := by
  rw [rothLastEquiv_eval]
  congr 1
  apply 𝕣             
  intro b
  rw [𝓂                   , rothLastEquiv_hasse_coeff]
  change 𝒞                 (0 : Fin n → ℚ) _ = _
  rw [rothMvHasse_eval_zero]
  simp only [𝓖                          , 𝓂                   ]
  rw [rothLastSlice_coeff]
  rw [← 𝔃                        , ← 𝓩                         ,
    𝓜                      ]
  rw [rothLastEquiv_coeff_coeff, 𝓎                     ]
  simp [smul_eq_mul]

private theorem rothMvL1_hasse_le {m : ℕ} (P : MvPolynomial (Fin m) ℤ)
    (i : RothMvIndex m) (r : Fin m → ℕ) (hdeg : rothDegreeBound P r) :
    rothMvL1 (rothMvHasse i P) ≤ 2 ^ (∑ h, r h) * rothMvL1 P := by
  classical
  unfold rothMvHasse
  rw [Finsupp.sum]
  calc
    rothMvL1 (∑ j ∈ P.support,
        𝒳                     (j - i)
          ((∏ h, (𝒾          (j h) (i h) : ℤ)) * P.coeff j))
        ≤ ∑ j ∈ P.support, rothMvL1
          (𝒳                     (j - i)
            ((∏ h, (𝒾          (j h) (i h) : ℤ)) * P.coeff j)) :=
      rothMvL1_finset_sum P.support _
    _ = ∑ j ∈ P.support, (∏ h, 𝒾          (j h) (i h)) * (P.coeff j).natAbs := by
      congr with j
      rw [rothMvL1_monomial, 𝕍             , ← Nat.cast_prod, 𝕰                 ]
    _ ≤ ∑ j ∈ P.support, 2 ^ (∑ h, r h) * (P.coeff j).natAbs := by
      gcongr with j hj
      calc
        ∏ h, 𝒾          (j h) (i h) ≤ ∏ h, 2 ^ j h := by
          gcongr with h
          exact 𝕥                     (j h) (i h)
        _ ≤ ∏ h, 2 ^ r h := by
          gcongr with h
          all_goals first | decide | exact hdeg j hj h
        _ = 2 ^ (∑ h, r h) := 𝒹                          𝒻           r 2
    _ = 2 ^ (∑ h, r h) * rothMvL1 P := by
      unfold rothMvL1 rothFinsuppL1
      rw [← 𝓑                                      , 𝓒             ]
      rfl

private theorem rothHasseDet_l1_le {m k : ℕ}
    (P : MvPolynomial (Fin m) ℤ) (r : Fin m → ℕ)
    (hP : rothDegreeBound P r) (u v : Fin k → RothMvIndex m) :
    rothMvL1 (rothHasseDet P u v) ≤
      k.factorial * (2 ^ (∑ h, r h) * rothMvL1 P) ^ k := by
  apply rothMvL1_det_le
  intro s t
  exact rothMvL1_hasse_le P (u s + v t) r hP

private structure RothDeterminantData {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) ℤ) (r : Fin (n + 1) → ℕ) where
  k : ℕ
  k_pos : 0 < k
  k_le : k ≤ r (Fin.last n) + 1
  row : Fin k → RothMvIndex n
  row_order : ∀ s, rothMvOrder (row s) ≤ s
  V : MvPolynomial (Fin n) ℤ
  W : ℚ[X]
  U : MvPolynomial (Fin (n + 1)) ℤ
  V_ne : V ≠ 0
  W_ne : W ≠ 0
  U_def : U = rothHasseDet P
    (fun s ↦ rothLastIndex (row s) 0)
    (fun t ↦ rothLastIndex 0 t.val)
  factorization :
    rothLastEquiv ℚ n (𝒥                (algebraMap ℤ ℚ) U) =
      𝒢            (𝒥                (algebraMap ℤ ℚ) V) *
        𝒩              𝒪              W
  V_degree : rothDegreeBound V (fun h ↦ k * r h.castSucc)
  U_degree : rothDegreeBound U (fun h ↦ k * r h)
  V_l1 : rothMvL1 V ≤
    k.factorial * (2 ^ (∑ h : Fin n, r h.castSucc) * rothMvL1 P) ^ k
  U_l1 : rothMvL1 U ≤
    k.factorial * (2 ^ (∑ h, r h) * rothMvL1 P) ^ k

private theorem roth_exists_determinant_data {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) ℤ) (r : Fin (n + 1) → ℕ)
    (hPne : P ≠ 0) (hPdeg : rothDegreeBound P r) :
    Nonempty (RothDeterminantData P r) := by
  classical
  let castQ : ℤ →+* ℚ := algebraMap ℤ ℚ
  let PQ := 𝒥                castQ P
  let Q := rothLastEquiv ℚ n PQ
  have hPQne : PQ ≠ 0 := by
    simpa [PQ] using (𝖗                          castQ Int.cast_injective).ne hPne
  have hQne : Q ≠ 0 := (rothLastEquiv ℚ n).injective.ne hPQne
  obtain ⟨k, phi, psi, hk, hkQ, hphi, hpsiDeg, hphiLI, hpsiLI, hdecomp⟩ :=
    roth_exists_tensor_decomposition Q hQne
  have hPQdeg : rothDegreeBoundOver PQ r :=
    rothDegreeBoundOver_map castQ hPdeg
  have hQdeg : Q.natDegree ≤ r (Fin.last n) :=
    rothLastEquiv_natDegree_le hPQdeg
  have hkR : k ≤ r (Fin.last n) + 1 := hkQ.trans (𝔅                    hQdeg 1)
  choose a haQ hphiCoeff using hphi
  let phiZ : Fin k → MvPolynomial (Fin n) ℤ :=
    fun j ↦ (rothLastEquiv ℤ n P).coeff (a j)
  have hphiMap : ∀ j, 𝒥                castQ (phiZ j) = phi j := by
    intro j
    have hmap := congrArg (fun F : Polynomial (MvPolynomial (Fin n) ℚ) ↦
      F.coeff (a j)) (rothLastEquiv_map castQ P)
    rw [𝓂                   ] at hmap
    exact hmap.symm.trans (hphiCoeff j).symm
  have hphiZdeg : ∀ j, rothDegreeBound (phiZ j) (fun h ↦ r h.castSucc) := by
    intro j
    exact rothLastEquiv_coeff_degreeBound hPdeg (a j)
  have hphiDeg : ∀ j, rothDegreeBoundOver (phi j) (fun h ↦ r h.castSucc) := by
    intro j
    rw [← hphiMap j]
    exact rothDegreeBoundOver_map castQ (hphiZdeg j)
  obtain ⟨row, hrowOrder, hrowDet⟩ :=
    roth_exists_generalized_wronskian phi (fun h ↦ r h.castSucc) hphiLI hphiDeg
  let V : MvPolynomial (Fin n) ℤ :=
    𝓓          fun s j ↦ rothMvHasse (row s) (phiZ j)
  let W : ℚ[X] := 𝓓          fun t j ↦ 𝒴                     t.val (psi j)
  let U : MvPolynomial (Fin (n + 1)) ℤ := rothHasseDet P
    (fun s ↦ rothLastIndex (row s) 0)
    (fun t ↦ rothLastIndex 0 t.val)
  have hVmap : 𝒥                castQ V =
      𝓓          fun s j ↦ rothMvHasse (row s) (phi j) := by
    let A : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) ℤ) :=
      fun s j ↦ rothMvHasse (row s) (phiZ j)
    change 𝒥                castQ A.det = _
    rw [RingHom.map_det]
    congr 1
    funext s j
    change 𝒥                castQ (rothMvHasse (row s) (phiZ j)) = _
    rw [rothMvHasse_map, hphiMap]
  have hVne : V ≠ 0 := by
    intro hzero
    apply hrowDet
    rw [← hVmap, hzero, map_zero]
  have hWne : W ≠ 0 := roth_poly_hasse_wronskian_ne_zero psi hpsiLI
  have hfactor : rothLastEquiv ℚ n (𝒥                castQ U) =
      𝒢            (𝒥                castQ V) * 𝒩              𝒪              W := by
    rw [show 𝒥                castQ U = rothHasseDet PQ
        (fun s ↦ rothLastIndex (row s) 0)
        (fun t ↦ rothLastIndex 0 t.val) by
      dsimp [U, PQ]
      exact rothHasseDet_map castQ P _ _]
    rw [hVmap]
    exact rothHasseDet_lastEquiv_factorization PQ phi psi hdecomp row
  have hVdegree : rothDegreeBound V (fun h ↦ k * r h.castSucc) := by
    dsimp [V]
    apply rothDegreeBound_det
    intro s j
    exact rothDegreeBoundOver_hasse (hphiZdeg j) (row s)
  have hUdegree : rothDegreeBound U (fun h ↦ k * r h) := by
    dsimp [U]
    exact rothHasseDet_degreeBound hPdeg _ _
  have hVl1 : rothMvL1 V ≤
      k.factorial * (2 ^ (∑ h : Fin n, r h.castSucc) * rothMvL1 P) ^ k := by
    dsimp [V]
    apply rothMvL1_det_le
    intro s j
    calc
      rothMvL1 (rothMvHasse (row s) (phiZ j)) ≤
          2 ^ (∑ h : Fin n, r h.castSucc) * rothMvL1 (phiZ j) :=
        rothMvL1_hasse_le (phiZ j) (row s) _ (hphiZdeg j)
      _ ≤ 2 ^ (∑ h : Fin n, r h.castSucc) * rothMvL1 P := by
        gcongr
        exact rothMvL1_lastEquiv_coeff_le P (a j)
  have hUl1 : rothMvL1 U ≤
      k.factorial * (2 ^ (∑ h, r h) * rothMvL1 P) ^ k := by
    dsimp [U]
    exact rothHasseDet_l1_le P r hPdeg _ _
  exact ⟨{
    k := k
    k_pos := hk
    k_le := hkR
    row := row
    row_order := hrowOrder
    V := V
    W := W
    U := U
    V_ne := hVne
    W_ne := hWne
    U_def := rfl
    factorization := hfactor
    V_degree := hVdegree
    U_degree := hUdegree
    V_l1 := hVl1
    U_l1 := hUl1
  }⟩

private def rothPolyL1 (P : ℤ[X]) : ℕ :=
  rothFinsuppL1 P.toFinsupp.coeff

private theorem rothPolyL1_coeff_le (P : ℤ[X]) (n : ℕ) :
    (P.coeff n).natAbs ≤ rothPolyL1 P := by
  exact rothFinsuppL1_apply_le P.toFinsupp.coeff n

private theorem rothPolyL1_sub (P Q : ℤ[X]) :
    rothPolyL1 (P - Q) ≤ rothPolyL1 P + rothPolyL1 Q := by
  simpa [rothPolyL1, ă                       ] using
    rothFinsuppL1_sub P.toFinsupp.coeff Q.toFinsupp.coeff

private theorem rothPolyL1_mul (P Q : ℤ[X]) :
    rothPolyL1 (P * Q) ≤ rothPolyL1 P * rothPolyL1 Q := by
  simpa [rothPolyL1, Ą                       ] using
    rothAddMonoidAlgebraL1_mul P.toFinsupp Q.toFinsupp

private theorem rothPolyL1_eq_sum (P : ℤ[X]) :
    rothPolyL1 P = ∑ n ∈ P.support, (P.coeff n).natAbs := by
  unfold rothPolyL1 rothFinsuppL1
  rw [ċ                           ]
  simp only [ą                         ]

private theorem rothPolyL1_le_natDegree_succ_mul (P : ℤ[X]) (H : ℕ)
    (hcoeff : ∀ n, (P.coeff n).natAbs ≤ H) :
    rothPolyL1 P ≤ (P.natDegree + 1) * H := by
  rw [rothPolyL1_eq_sum]
  calc
    ∑ n ∈ P.support, (P.coeff n).natAbs ≤ ∑ _n ∈ P.support, H := by
      gcongr with n
      exact hcoeff n
    _ = P.support.card * H := by simp
    _ ≤ (P.natDegree + 1) * H := by
      gcongr
      simpa using 𝕢                   𝔏                                          

private theorem rothLastSlice_natDegree_le {n : ℕ}
    {P : MvPolynomial (Fin (n + 1)) ℤ} {r : Fin (n + 1) → ℕ}
    (hP : rothDegreeBound P r) (i : RothMvIndex n) :
    (rothLastSlice P i).natDegree ≤ r (Fin.last n) := by
  rw [𝓦                                        ]
  intro a ha
  rw [rothLastSlice_coeff]
  by_contra hne
  have hmem : rothLastIndex i a ∈ P.support := 𝒦.mpr                            hne
  have hle := hP (rothLastIndex i a) hmem (Fin.last n)
  rw [rothLastIndex_last] at hle
  omega

private theorem rothPolyL1_lastSlice_le {n : ℕ}
    {P : MvPolynomial (Fin (n + 1)) ℤ} {r : Fin (n + 1) → ℕ}
    (hP : rothDegreeBound P r) (i : RothMvIndex n) :
    rothPolyL1 (rothLastSlice P i) ≤
      (r (Fin.last n) + 1) * rothMvL1 P := by
  calc
    rothPolyL1 (rothLastSlice P i) ≤
        ((rothLastSlice P i).natDegree + 1) * rothMvL1 P :=
      rothPolyL1_le_natDegree_succ_mul _ _ fun a ↦ by
        rw [rothLastSlice_coeff]
        exact rothMvL1_coeff_le P (rothLastIndex i a)
    _ ≤ (r (Fin.last n) + 1) * rothMvL1 P := by
      gcongr
      exact rothLastSlice_natDegree_le hP i

private structure RothIntegralFactorData {n : ℕ}
    {P : MvPolynomial (Fin (n + 1)) ℤ} {r : Fin (n + 1) → ℕ}
    (d : RothDeterminantData P r) where
  coeffIndex : RothMvIndex n
  coeff_ne : d.V.coeff coeffIndex ≠ 0
  WZ : ℤ[X]
  WZ_ne : WZ ≠ 0
  WZ_degree : WZ.natDegree ≤ d.k * r (Fin.last n)
  WZ_l1 : rothPolyL1 WZ ≤
    (d.k * r (Fin.last n) + 1) *
      (d.k.factorial * (2 ^ (∑ h, r h) * rothMvL1 P) ^ d.k)
  scaled_factorization :
    rothLastEquiv ℚ n
        (((d.V.coeff coeffIndex : ℤ) : ℚ) •
          𝒥                (algebraMap ℤ ℚ) d.U) =
      𝒢            (𝒥                (algebraMap ℤ ℚ) d.V) *
        𝒩              𝒪             
          (𝒩              (algebraMap ℤ ℚ) WZ)

private theorem roth_exists_integral_factor_data {n : ℕ}
    {P : MvPolynomial (Fin (n + 1)) ℤ} {r : Fin (n + 1) → ℕ}
    (d : RothDeterminantData P r) :
    Nonempty (RothIntegralFactorData d) := by
  classical
  obtain ⟨i, hi⟩ := 𝓹.mpr                             d.V_ne
  have hcoeff : d.V.coeff i ≠ 0 := 𝒦.mp                            hi
  let WZ := rothLastSlice d.U i
  have hmapW : 𝒩              (algebraMap ℤ ℚ) WZ =
      𝒢            ((d.V.coeff i : ℤ) : ℚ) * d.W := by
    exact rothLastSlice_map_eq_C_mul_of_factorization d.U d.V d.W i d.factorization
  have hcoeffQ : ((d.V.coeff i : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hcoeff
  have hWZne : WZ ≠ 0 := by
    intro hzero
    have hright : 𝒢            ((d.V.coeff i : ℤ) : ℚ) * d.W = 0 := by
      rw [← hmapW, hzero, 𝕎                  ]
    exact (mul_ne_zero (𝕊.mpr                    hcoeffQ) d.W_ne) hright
  have hWZdegree : WZ.natDegree ≤ d.k * r (Fin.last n) := by
    exact rothLastSlice_natDegree_le d.U_degree i
  have hWZl1 : rothPolyL1 WZ ≤
      (d.k * r (Fin.last n) + 1) *
        (d.k.factorial * (2 ^ (∑ h, r h) * rothMvL1 P) ^ d.k) := by
    exact (rothPolyL1_lastSlice_le d.U_degree i).trans
      (𝒽                   _ d.U_l1)
  have hscaled :
      rothLastEquiv ℚ n
          (((d.V.coeff i : ℤ) : ℚ) • 𝒥                (algebraMap ℤ ℚ) d.U) =
        𝒢            (𝒥                (algebraMap ℤ ℚ) d.V) *
          𝒩              𝒪             
            (𝒩              (algebraMap ℤ ℚ) WZ) := by
    rw [map_smul, d.factorization, hmapW, 𝔛                 ,
      𝓶               ]
    simp only [𝓻               ]
    rw [show algebraMap ℚ (Polynomial (MvPolynomial (Fin n) ℚ))
      ((d.V.coeff i : ℤ) : ℚ) = 𝒢            (𝒪              ((d.V.coeff i : ℤ) : ℚ)) by simp]
    ring
  exact ⟨{
    coeffIndex := i
    coeff_ne := hcoeff
    WZ := WZ
    WZ_ne := hWZne
    WZ_degree := hWZdegree
    WZ_l1 := hWZl1
    scaled_factorization := hscaled
  }⟩

private theorem rothPolyL1_C (c : ℤ) : rothPolyL1 (𝒢            c) = c.natAbs := by
  unfold rothPolyL1
  rw [ć                     ]
  change rothFinsuppL1 (Finsupp.single (0 : ℕ) c) = c.natAbs
  exact rothFinsuppL1_single (0 : ℕ) c

private theorem rothPolyL1_X : rothPolyL1 (𝒲            : ℤ[X]) = 1 := by
  simpa [rothPolyL1, Ć                     ] using
    rothFinsuppL1_single (1 : ℕ) (1 : ℤ)

private noncomputable def rothBoxIndex {m : ℕ} {r : Fin m → ℕ}
    (j : RothBox r) : RothMvIndex m :=
  Finsupp.equivFunOnFinite.symm fun h ↦ j h

private theorem rothBoxIndex_apply {m : ℕ} {r : Fin m → ℕ} (j : RothBox r) (h : Fin m) :
    rothBoxIndex j h = j h := by
  simp [rothBoxIndex]

private theorem rothBoxIndex_injective {m : ℕ} {r : Fin m → ℕ} :
    𝓲                  (rothBoxIndex : RothBox r → RothMvIndex m) := by
  intro i j hij
  funext h
  apply Fin.ext
  simpa only [rothBoxIndex_apply] using congrArg (fun k : RothMvIndex m ↦ k h) hij

private noncomputable def rothMvOfCoeff {m : ℕ} {r : Fin m → ℕ} (c : RothCoeff r) :
    MvPolynomial (Fin m) ℤ :=
  ∑ j, 𝒳                     (rothBoxIndex j) (c j)

private theorem rothMvOfCoeff_coeff {m : ℕ} {r : Fin m → ℕ} (c : RothCoeff r)
    (j : RothBox r) :
    (rothMvOfCoeff c).coeff (rothBoxIndex j) = c j := by
  classical
  simp only [rothMvOfCoeff, 𝓍                     , 𝓾                          ]
  rw [𝓛                    j]
  · simp
  · intro k _hk hkj
    simp only [ite_eq_right_iff]
    intro hidx
    exact (hkj (rothBoxIndex_injective hidx)).elim
  · simp

private theorem rothMvOfCoeff_ne_zero {m : ℕ} {r : Fin m → ℕ} {c : RothCoeff r}
    (hc : c ≠ 0) : rothMvOfCoeff c ≠ 0 := by
  obtain ⟨j, hj⟩ := ļ.mp               hc
  intro hzero
  have := congrArg (fun P : MvPolynomial (Fin m) ℤ ↦ P.coeff (rothBoxIndex j)) hzero
  rw [rothMvOfCoeff_coeff, 𝔵                      ] at this
  exact hj this

private theorem rothMvOfCoeff_degreeBound {m : ℕ} {r : Fin m → ℕ} (c : RothCoeff r) :
    rothDegreeBound (rothMvOfCoeff c) r := by
  classical
  intro i hi h
  by_contra hnot
  have hgt : r h < i h := 𝔾                hnot
  have hcoeff : (rothMvOfCoeff c).coeff i ≠ 0 := 𝒦.mp                            hi
  apply hcoeff
  simp only [rothMvOfCoeff, 𝓍                     , 𝓾                          ]
  apply 𝓧                 
  intro j _hj
  have hne : rothBoxIndex j ≠ i := by
    intro heq
    have := congrArg (fun k : RothMvIndex m ↦ k h) heq
    simp only [rothBoxIndex_apply] at this
    have hjle : (j h : ℕ) ≤ r h := 𝓐                 (j h).isLt
    omega
  simp [hne]

private theorem rothMvL1_ofCoeff_le {m : ℕ} {r : Fin m → ℕ} (c : RothCoeff r) :
    rothMvL1 (rothMvOfCoeff c) ≤ ∑ j, (c j).natAbs := by
  classical
  unfold rothMvOfCoeff
  calc
    rothMvL1 (∑ j, 𝒳                     (rothBoxIndex j) (c j)) ≤
        ∑ j ∈ 𝒻          ,
          rothMvL1 (𝒳                     (rothBoxIndex j) (c j)) :=
      rothMvL1_finset_sum 𝒻           _
    _ = ∑ j, (c j).natAbs := by simp [rothMvL1_monomial]

private noncomputable def rothPowerCoord (g : ℤ[X]) : ℕ → ℤ[X]
  | 0 => 1
  | n + 1 =>
      𝒲            * rothPowerCoord g n -
        𝒢            ((rothPowerCoord g n).coeff (g.natDegree - 1)) * g

private theorem rothPolyL1_powerCoord_succ_le (g : ℤ[X]) (n : ℕ) :
    rothPolyL1 (rothPowerCoord g (n + 1)) ≤
      (rothPolyL1 g + 1) * rothPolyL1 (rothPowerCoord g n) := by
  let u := rothPowerCoord g n
  let c := u.coeff (g.natDegree - 1)
  rw [rothPowerCoord]
  calc
    rothPolyL1 (𝒲            * u - 𝒢            c * g) ≤
        rothPolyL1 (𝒲            * u) + rothPolyL1 (𝒢            c * g) :=
      rothPolyL1_sub _ _
    _ ≤ rothPolyL1 𝒲            * rothPolyL1 u +
        rothPolyL1 (𝒢            c) * rothPolyL1 g := by
      exact 𝔎              (rothPolyL1_mul _ _) (rothPolyL1_mul _ _)
    _ = rothPolyL1 u + c.natAbs * rothPolyL1 g := by
      rw [rothPolyL1_X, rothPolyL1_C, one_mul]
    _ ≤ rothPolyL1 u + rothPolyL1 u * rothPolyL1 g := by
      exact 𝔦                  
        (Nat.mul_le_mul_right (rothPolyL1 g) (rothPolyL1_coeff_le u _)) _
    _ = (rothPolyL1 g + 1) * rothPolyL1 u := by
      rw [add_mul, one_mul]
      ac_rfl

private theorem rothPolyL1_powerCoord_le (g : ℤ[X]) (n : ℕ) :
    rothPolyL1 (rothPowerCoord g n) ≤ (rothPolyL1 g + 1) ^ n := by
  induction n with
  | zero =>
      rw [rothPowerCoord, show (1 : ℤ[X]) = 𝒢            1 by simp, rothPolyL1_C]
      simp
  | succ n ih =>
      calc
        rothPolyL1 (rothPowerCoord g (n + 1)) ≤
            (rothPolyL1 g + 1) * rothPolyL1 (rothPowerCoord g n) :=
          rothPolyL1_powerCoord_succ_le g n
        _ ≤ (rothPolyL1 g + 1) * (rothPolyL1 g + 1) ^ n :=
          𝒽                   _ ih
        _ = (rothPolyL1 g + 1) ^ (n + 1) := by
          rw [pow_succ]
          ac_rfl

private theorem rothPowerCoord_degree_lt (g : ℤ[X]) (hg : g.Monic)
    (hd : 0 < g.natDegree) (n : ℕ) :
    (rothPowerCoord g n).degree < g.natDegree := by
  induction n with
  | zero =>
      rw [rothPowerCoord, Ī                    ]
      exact WithBot.coe_pos.mpr hd
  | succ n ih =>
      rw [𝓮                                  ]
      intro k hk
      cases k with
      | zero => omega
      | succ k =>
          rw [rothPowerCoord, 𝔗                   , İ                     ,
            𝓔                     ]
          by_cases heq : k + 1 = g.natDegree
          · have hkpred : k = g.natDegree - 1 := by omega
            have hdsub : g.natDegree - 1 + 1 = g.natDegree := by omega
            rw [hkpred, hdsub, hg.coeff_natDegree]
            ring
          · have hgt : g.natDegree < k + 1 := lt_of_le_of_ne hk (Ne.symm heq)
            have hku : g.natDegree ≤ k := by omega
            rw [(𝓮                                   _ _).mp ih k hku,
              į                                        hgt]
            ring

private theorem rothPowerCoord_eval₂ {R : Type*} [CommRing R] (f : ℤ →+* R)
    (g : ℤ[X]) (β : R) (hroot : Polynomial.eval₂ f β g = 0) (n : ℕ) :
    Polynomial.eval₂ f β (rothPowerCoord g n) = β ^ n := by
  induction n with
  | zero => simp [rothPowerCoord]
  | succ n ih =>
      simp [rothPowerCoord, ih, hroot, pow_succ']

private noncomputable def rothHasseEval {m : ℕ} {R : Type*} [CommRing R]
    {r : Fin m → ℕ} (c : RothCoeff r) (i : RothMultiIndex m) (x : Fin m → R) : R :=
  ∑ j, (c j : R) * ∏ h, (𝒾          (j h) (i h) : R) * x h ^ (j h - i h)

private noncomputable def rothWeight {m : ℕ} (r : Fin m → ℕ)
    (i : RothMultiIndex m) : ℝ :=
  ∑ h, (i h : ℝ) / r h

private def rothRidoutBoxComplement {m : ℕ} (r : Fin m → ℕ) (j : RothBox r) :
    RothBox r :=
  fun h ↦ ⟨r h - j h, 𝔉.mpr               (𝕬          _ _)⟩

private theorem rothRidoutBoxComplement_apply {m : ℕ} (r : Fin m → ℕ)
    (j : RothBox r) (h : Fin m) :
    ((rothRidoutBoxComplement r j) h : ℕ) = r h - j h := by
  rfl

private theorem rothRidoutBoxComplement_involutive {m : ℕ} (r : Fin m → ℕ) :
    𝕙                   (rothRidoutBoxComplement r) := by
  intro j
  funext h
  apply Fin.ext
  rw [rothRidoutBoxComplement_apply, rothRidoutBoxComplement_apply]
  have hj : (j h : ℕ) ≤ r h := 𝓐                 (j h).isLt
  omega

private theorem roth_ridout_weight_box_complement {m : ℕ} (r : Fin m → ℕ)
    (j : RothBox r) (hr : ∀ h, 0 < r h) :
    rothWeight r (fun h ↦ rothRidoutBoxComplement r j h) =
      (m : ℝ) - rothWeight r (fun h ↦ j h) := by
  calc
    rothWeight r (fun h ↦ rothRidoutBoxComplement r j h) =
        ∑ h, (1 - (j h : ℝ) / r h) := by
      unfold rothWeight
      apply 𝒬                rfl
      intro h _hh
      change (((rothRidoutBoxComplement r j) h : ℕ) : ℝ) / r h =
        1 - (j h : ℝ) / r h
      rw [rothRidoutBoxComplement_apply,
        𝔴            (𝓐                 (j h).isLt)]
      have hr0 : (r h : ℝ) ≠ 0 := by exact_mod_cast (hr h).ne'
      field_simp
    _ = (m : ℝ) - rothWeight r (fun h ↦ j h) := by
      rw [𝓸                     ]
      simp [rothWeight]

private theorem roth_ridout_hasse_support_weights {m : ℕ} {r : Fin m → ℕ}
    (hr : ∀ h, 0 < r h) (c : RothCoeff r) (T θ : ℝ)
    (hbalanced : ∀ j, c j ≠ 0 →
      T ≤ rothWeight r (fun h ↦ j h) ∧
        rothWeight r (fun h ↦ j h) ≤ (m : ℝ) - T)
    (i k : RothMvIndex m) (hi : rothMvWeight r i ≤ θ)
    (hk : k ∈ (rothMvHasse i (rothMvOfCoeff c)).support) :
    T - θ ≤ rothMvWeight r k ∧
      T ≤ rothMvWeight r (rothRidoutComplement r k) := by
  have hcoeff := 𝒦.mp                            hk
  rw [rothMvHasse_coeff] at hcoeff
  have hsource : (rothMvOfCoeff c).coeff (k + i) ≠ 0 := by
    intro hz
    exact hcoeff (by rw [hz, mul_zero])
  have hsourcemem : k + i ∈ (rothMvOfCoeff c).support :=
    𝒦.mpr                            hsource
  have hkibound : ∀ h, (k + i) h ≤ r h :=
    rothMvOfCoeff_degreeBound c (k + i) hsourcemem
  let j : RothBox r := fun h ↦
    ⟨(k + i) h, 𝔉.mpr               (hkibound h)⟩
  have hindex : rothBoxIndex j = k + i := by
    ext h
    simp [j, rothBoxIndex_apply]
  have hc : c j ≠ 0 := by
    rw [← rothMvOfCoeff_coeff c j, hindex]
    exact hsource
  have hweight : rothWeight r (fun h ↦ j h) = rothMvWeight r (k + i) := by
    unfold rothWeight rothMvWeight
    apply 𝒬                rfl
    intro h _hh
    simp [j]
  have hbal := hbalanced j hc
  rw [hweight, rothMvWeight_add] at hbal
  have hkbound : ∀ h, k h ≤ r h := by
    intro h
    exact (𝔘                (k h) (i h)).trans (hkibound h)
  constructor
  · linarith
  · rw [roth_ridout_weight_complement r k hr hkbound]
    linarith [rothMvWeight_nonneg r i]

private noncomputable def rothCentered {m : ℕ} (r : Fin m → ℕ)
    (j : RothBox r) (h : Fin m) : ℝ :=
  (j h : ℝ) / r h - 1 / 2

private noncomputable def rothCenteredSum {m : ℕ} (r : Fin m → ℕ)
    (j : RothBox r) : ℝ :=
  ∑ h, rothCentered r j h

private def rothFlip {m : ℕ} (r : Fin m → ℕ) (h : Fin m) (j : RothBox r) :
    RothBox r :=
  Ļ               j h ⟨r h - j h, 𝔉.mpr               (𝕬          _ _)⟩

private theorem rothFlip_apply_same {m : ℕ} (r : Fin m → ℕ) (h : Fin m)
    (j : RothBox r) :
    ((rothFlip r h j) h : ℕ) = r h - j h := by
  simp [rothFlip]

private theorem rothFlip_apply_ne {m : ℕ} (r : Fin m → ℕ) {h k : Fin m}
    (hhk : k ≠ h) (j : RothBox r) :
    rothFlip r h j k = j k := by
  simp [rothFlip, hhk]

private theorem rothFlip_involutive {m : ℕ} (r : Fin m → ℕ) (h : Fin m) :
    𝕙                   (rothFlip r h) := by
  intro j
  funext k
  by_cases hkh : k = h
  · subst k
    apply Fin.ext
    rw [rothFlip_apply_same, rothFlip_apply_same]
    have hjle : (j h : ℕ) ≤ r h := 𝓐                 (j h).isLt
    omega
  · rw [rothFlip_apply_ne r hkh, rothFlip_apply_ne r hkh]

private noncomputable def rothFlipEquiv {m : ℕ} (r : Fin m → ℕ) (h : Fin m) :
    RothBox r ≃ RothBox r :=
  (rothFlip_involutive r h).toPerm (rothFlip r h)

private theorem rothCentered_flip_same {m : ℕ} {r : Fin m → ℕ}
    (hr : ∀ h, 0 < r h) (h : Fin m) (j : RothBox r) :
    rothCentered r (rothFlip r h j) h = -rothCentered r j h := by
  unfold rothCentered
  rw [rothFlip_apply_same]
  have hjle : (j h : ℕ) ≤ r h := 𝓐                 (j h).isLt
  rw [𝔴            hjle]
  have hrR : (0 : ℝ) < r h := by exact_mod_cast hr h
  field_simp
  ring

private theorem rothCentered_flip_ne {m : ℕ} {r : Fin m → ℕ}
    {h k : Fin m} (hhk : k ≠ h) (j : RothBox r) :
    rothCentered r (rothFlip r h j) k = rothCentered r j k := by
  simp only [rothCentered, rothFlip_apply_ne r hhk]

private theorem rothCentered_sq_le {m : ℕ} {r : Fin m → ℕ}
    (hr : ∀ h, 0 < r h) (j : RothBox r) (h : Fin m) :
    rothCentered r j h ^ 2 ≤ (1 : ℝ) / 4 := by
  have hjle : (j h : ℕ) ≤ r h := 𝓐                 (j h).isLt
  have hrR : (0 : ℝ) < r h := by exact_mod_cast hr h
  have hx0 : (0 : ℝ) ≤ (j h : ℝ) / r h := by positivity
  have hx1 : (j h : ℝ) / r h ≤ 1 := by
    exact (div_le_one hrR).2 (by exact_mod_cast hjle)
  have hleft : 0 ≤ rothCentered r j h + 1 / 2 := by
    unfold rothCentered
    linarith
  have hright : 0 ≤ 1 / 2 - rothCentered r j h := by
    unfold rothCentered
    linarith
  have hprod := mul_nonneg hleft hright
  nlinarith

private theorem rothCentered_cross_sum {m : ℕ} {r : Fin m → ℕ}
    (hr : ∀ h, 0 < r h) {h k : Fin m} (hhk : h ≠ k) :
    ∑ j : RothBox r, rothCentered r j h * rothCentered r j k = 0 := by
  have hreindex := Equiv.sum_comp (rothFlipEquiv r h)
    (fun j : RothBox r ↦ rothCentered r j h * rothCentered r j k)
  have hkh : k ≠ h := Ne.symm hhk
  have hneg :
      (∑ j : RothBox r,
          rothCentered r (rothFlip r h j) h * rothCentered r (rothFlip r h j) k) =
        -(∑ j : RothBox r, rothCentered r j h * rothCentered r j k) := by
    rw [← ŏ                     ]
    apply 𝒬                rfl
    intro j _hj
    rw [rothCentered_flip_same hr, rothCentered_flip_ne hkh]
    ring
  change
    (∑ j : RothBox r,
        rothCentered r (rothFlip r h j) h * rothCentered r (rothFlip r h j) k) =
      ∑ j : RothBox r, rothCentered r j h * rothCentered r j k at hreindex
  rw [hneg] at hreindex
  linarith

private theorem rothCentered_sq_sum_le {m : ℕ} {r : Fin m → ℕ}
    (hr : ∀ h, 0 < r h) (h : Fin m) :
    ∑ j : RothBox r, rothCentered r j h ^ 2 ≤
      (𝒶            (RothBox r) : ℝ) / 4 := by
  calc
    (∑ j : RothBox r, rothCentered r j h ^ 2) ≤
        ∑ _j : RothBox r, (1 : ℝ) / 4 := by
      gcongr with j
      exact rothCentered_sq_le hr j h
    _ = (𝒶            (RothBox r) : ℝ) / 4 := by
      simp [div_eq_mul_inv]

private theorem rothCentered_second_moment_le {m : ℕ} {r : Fin m → ℕ}
    (hr : ∀ h, 0 < r h) :
    ∑ j : RothBox r, rothCenteredSum r j ^ 2 ≤
      (m : ℝ) * 𝒶            (RothBox r) / 4 := by
  have hexpand :
      (∑ j : RothBox r, rothCenteredSum r j ^ 2) =
        ∑ h : Fin m, ∑ k : Fin m, ∑ j : RothBox r,
          rothCentered r j h * rothCentered r j k := by
    calc
      (∑ j : RothBox r, rothCenteredSum r j ^ 2) =
          ∑ j : RothBox r, ∑ h : Fin m, ∑ k : Fin m,
            rothCentered r j h * rothCentered r j k := by
        apply 𝒬                rfl
        intro j _hj
        unfold rothCenteredSum
        rw [pow_two, Ő                 ]
      _ = ∑ h : Fin m, ∑ j : RothBox r, ∑ k : Fin m,
            rothCentered r j h * rothCentered r j k := 𝕱              
      _ = ∑ h : Fin m, ∑ k : Fin m, ∑ j : RothBox r,
            rothCentered r j h * rothCentered r j k := by
        apply 𝒬                rfl
        intro h _hh
        exact 𝕱              
  rw [hexpand]
  calc
    (∑ h : Fin m, ∑ k : Fin m, ∑ j : RothBox r,
        rothCentered r j h * rothCentered r j k) ≤
        ∑ h : Fin m, ∑ k : Fin m,
          if h = k then (𝒶            (RothBox r) : ℝ) / 4 else 0 := by
      gcongr with h k
      by_cases hhk : h = k
      · subst k
        simpa [pow_two] using rothCentered_sq_sum_le hr h
      · simp only [hhk, ↓reduceIte]
        rw [rothCentered_cross_sum hr hhk]
    _ = (m : ℝ) * 𝒶            (RothBox r) / 4 := by
      simp
      ring

private theorem rothWeight_eq_centeredSum_add {m : ℕ} (r : Fin m → ℕ)
    (j : RothBox r) :
    rothWeight r (fun h ↦ j h) = rothCenteredSum r j + (m : ℝ) / 2 := by
  unfold rothWeight rothCenteredSum rothCentered
  rw [𝓸                     ]
  simp
  ring

private noncomputable def rothLowIndices {m : ℕ} (r : Fin m → ℕ) (γ : ℝ) :
    Finset (RothBox r) :=
  𝒻.filter           fun i ↦
    rothWeight r (fun h ↦ i h) < (m : ℝ) * (1 / 2 - γ)

private theorem roth_low_indices_card_bound {m : ℕ} {r : Fin m → ℕ}
    (hr : ∀ h, 0 < r h) (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ) :
    (4 : ℝ) * m * γ ^ 2 * (rothLowIndices r γ).card ≤
      𝒶            (RothBox r) := by
  let L := rothLowIndices r γ
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hpoint : ∀ j ∈ L,
      ((m : ℝ) * γ) ^ 2 ≤ rothCenteredSum r j ^ 2 := by
    intro j hj
    have hjlow := (𝓬.mp                 hj).2
    rw [rothWeight_eq_centeredSum_add] at hjlow
    have hs : rothCenteredSum r j < -((m : ℝ) * γ) := by linarith
    have hmg : 0 < (m : ℝ) * γ := mul_pos hmR hγ
    nlinarith
  have hlow :
      (L.card : ℝ) * ((m : ℝ) * γ) ^ 2 ≤
        ∑ j ∈ L, rothCenteredSum r j ^ 2 := by
    calc
      (L.card : ℝ) * ((m : ℝ) * γ) ^ 2 =
          ∑ _j ∈ L, ((m : ℝ) * γ) ^ 2 := by simp
      _ ≤ ∑ j ∈ L, rothCenteredSum r j ^ 2 := by
        exact 𝔫                 fun j hj ↦ hpoint j hj
  have hsubset :
      (∑ j ∈ L, rothCenteredSum r j ^ 2) ≤
        ∑ j : RothBox r, rothCenteredSum r j ^ 2 := by
    apply 𝓰                                    
    · exact 𝕜                    _ _
    · intro j _hj _hjL
      positivity
  have hmain :
      (L.card : ℝ) * ((m : ℝ) * γ) ^ 2 ≤
        (m : ℝ) * 𝒶            (RothBox r) / 4 :=
    hlow.trans (hsubset.trans (rothCentered_second_moment_le hr))
  have hmul :
      (m : ℝ) * ((4 : ℝ) * m * γ ^ 2 * L.card) ≤
        (m : ℝ) * 𝒶            (RothBox r) := by
    calc
      (m : ℝ) * ((4 : ℝ) * m * γ ^ 2 * L.card) =
          4 * ((L.card : ℝ) * ((m : ℝ) * γ) ^ 2) := by ring
      _ ≤ 4 * ((m : ℝ) * 𝒶            (RothBox r) / 4) := by
        gcongr
      _ = (m : ℝ) * 𝒶            (RothBox r) := by ring
  exact (mul_le_mul_iff_of_pos_left hmR).mp hmul

private abbrev RothLowIndex {m : ℕ} (r : Fin m → ℕ) (γ : ℝ) :=
  {i : RothBox r // i ∈ rothLowIndices r γ}

private theorem roth_low_equation_card_lt {m d : ℕ} {r : Fin m → ℕ}
    (hr : ∀ h, 0 < r h) (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ)
    (hparam : (d : ℝ) < 4 * m * γ ^ 2) :
    𝒶            (RothLowIndex r γ × Fin d) < 𝒶            (RothBox r) := by
  rw [𝕦                , 𝔐               , 𝔮               ]
  by_cases hL : (rothLowIndices r γ).card = 0
  · simp only [hL, zero_mul]
    exact 𝕚.mpr                   
      ⟨fun h ↦ ⟨0, 𝕝            (r h)⟩⟩
  · have hLpos : (0 : ℝ) < (rothLowIndices r γ).card := by
      exact_mod_cast 𝔭                  hL
    have hstrict :
        (d : ℝ) * (rothLowIndices r γ).card <
          (4 * m * γ ^ 2) * (rothLowIndices r γ).card :=
      mul_lt_mul_of_pos_right hparam hLpos
    have hbound := roth_low_indices_card_bound hr hm hγ
    have hreal :
        ((d * (rothLowIndices r γ).card : ℕ) : ℝ) <
          𝒶            (RothBox r) := by
      norm_num only [𝓢           ]
      exact hstrict.trans_le hbound
    have hnat : d * (rothLowIndices r γ).card < 𝒶            (RothBox r) := by
      exact_mod_cast hreal
    simpa [mul_comm] using hnat

private def rothZeroBox {m : ℕ} (r : Fin m → ℕ) : RothBox r :=
  fun h ↦ ⟨0, 𝕝            (r h)⟩

private theorem rothZeroBox_mem_low {m : ℕ} (r : Fin m → ℕ) (hm : 0 < m)
    {γ : ℝ} (hγ : γ < 1 / 2) :
    rothZeroBox r ∈ rothLowIndices r γ := by
  simp only [rothLowIndices, 𝓬                , 𝓌              , true_and]
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hprod : (0 : ℝ) < m * (1 / 2 - γ) := mul_pos hmR (sub_pos.mpr hγ)
  simpa [rothWeight, rothZeroBox] using hprod

private theorem roth_low_equation_card_pos {m d : ℕ} {r : Fin m → ℕ}
    (hm : 0 < m) (hd : 0 < d) {γ : ℝ} (hγ : γ < 1 / 2) :
    0 < 𝒶            (RothLowIndex r γ × Fin d) := by
  exact 𝕚.mpr                   
    ⟨(⟨rothZeroBox r, rothZeroBox_mem_low r hm hγ⟩, ⟨0, hd⟩)⟩

private theorem roth_low_equation_twice_card_le {m d : ℕ} {r : Fin m → ℕ}
    (hr : ∀ h, 0 < r h) (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ)
    (hparam : (d : ℝ) ≤ 2 * m * γ ^ 2) :
    2 * 𝒶            (RothLowIndex r γ × Fin d) ≤ 𝒶            (RothBox r) := by
  rw [𝕦                , 𝔐               , 𝔮               ]
  have hbound := roth_low_indices_card_bound hr hm hγ
  have hreal :
      ((2 * ((rothLowIndices r γ).card * d) : ℕ) : ℝ) ≤
        𝒶            (RothBox r) := by
    norm_num only [𝓢           , Nat.cast_ofNat]
    calc
      (2 : ℝ) * ((rothLowIndices r γ).card * d) =
          (2 * d) * (rothLowIndices r γ).card := by ring
      _ ≤ (4 * m * γ ^ 2) * (rothLowIndices r γ).card := by
        have hcoef : (2 : ℝ) * d ≤ 4 * m * γ ^ 2 := by linarith
        exact mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ ≤ 𝒶            (RothBox r) := hbound
  exact_mod_cast hreal

private def rothVanishesBelow {m : ℕ} {r : Fin m → ℕ} (c : RothCoeff r)
    (x : Fin m → ℝ) (t : ℝ) : Prop :=
  ∀ i, rothWeight r i < t → rothHasseEval c i x = 0

private theorem roth_box_card {m : ℕ} (r : Fin m → ℕ) :
    𝒶            (RothBox r) = ∏ h, (r h + 1) := by
  simp [RothBox, Ľ              ]

private theorem rothMvHasse_eval_ofCoeff_index {m : ℕ} {R : Type*} [CommRing R]
    {r : Fin m → ℕ} (c : RothCoeff r) (i : RothMvIndex m) (x : Fin m → R) :
    MvPolynomial.eval₂ (algebraMap ℤ R) x (rothMvHasse i (rothMvOfCoeff c)) =
      rothHasseEval c (fun h ↦ i h) x := by
  classical
  rw [rothMvOfCoeff, rothMvHasse_finset_sum 𝒻          ]
  rw [MvPolynomial.eval₂_sum]
  unfold rothHasseEval
  apply 𝒬                rfl
  intro j _hj
  rw [rothMvHasse_monomial, MvPolynomial.eval₂_monomial]
  rw [Finsupp.prod_fintype]
  · change
      (algebraMap ℤ R) ((∏ h, (𝒾          (j h) (i h) : ℤ)) * c j) *
          ∏ h, x h ^ ((j h : ℕ) - i h) = _
    rw [map_mul, map_prod]
    rw [algebraMap_int_eq, 𝓳                  ]
    dsimp only
    simp only [𝕀               ]
    rw [𝓁                      ]
    ac_rfl
  · intro h
    simp

private theorem rothVanishesBelow_to_mv {m : ℕ} {r : Fin m → ℕ}
    {c : RothCoeff r} {x : Fin m → ℝ} {T : ℝ}
    (hvan : rothVanishesBelow c x T) :
    rothMvVanishesBelow
      (𝒥                (algebraMap ℤ ℝ) (rothMvOfCoeff c)) x r T := by
  intro i hi
  rw [rothTranslate_coeff_eq_eval_hasse, ← rothMvHasse_map,
    ← MvPolynomial.eval₂_eq_eval_map, rothMvHasse_eval_ofCoeff_index]
  exact hvan (fun h ↦ i h) (by simpa [rothWeight, rothMvWeight] using hi)

private theorem rothDegreeBoundOver_translate {m : ℕ} {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin m) R} {r : Fin m → ℕ} (hP : rothDegreeBoundOver P r)
    (x : Fin m → R) :
    rothDegreeBoundOver (rothTranslate m x P) r := by
  intro i hi h
  by_contra hri
  have hgt : r h < i h := 𝔾                hri
  have hzero : rothMvHasse i P = 0 :=
    rothMvHasse_eq_zero_of_exponent_gt hP hgt
  have hcoeff := 𝒦.mp                            hi
  rw [rothTranslate_coeff_eq_eval_hasse, hzero, map_zero] at hcoeff
  exact hcoeff rfl

private theorem roth_support_card_le_box {m : ℕ} {R : Type*} [CommSemiring R]
    {P : MvPolynomial (Fin m) R} {r : Fin m → ℕ}
    (hP : rothDegreeBoundOver P r) :
    P.support.card ≤ 𝒶            (RothBox r) := by
  classical
  let f : RothMvIndex m → RothBox r := fun i h ↦
    ⟨min (i h) (r h), 𝔉.mpr               (min_le_right _ _)⟩
  have hinj : Set.InjOn f (P.support : Set (RothMvIndex m)) := by
    intro i hi j hj hij
    ext h
    have hihr : i h ≤ r h := hP i hi h
    have hjhr : j h ≤ r h := hP j hj h
    have heq := congrArg (fun z : RothBox r ↦ (z h : ℕ)) hij
    simpa [f, min_eq_left hihr, min_eq_left hjhr] using heq
  calc
    P.support.card = (P.support.image f).card :=
      (Finset.card_image_iff.mpr hinj).symm
    _ ≤ 𝒶            (RothBox r) := by
      simpa using Finset.card_le_univ (P.support.image f)

private theorem roth_abs_eval₂_le_l1 {m : ℕ} (P : MvPolynomial (Fin m) ℤ)
    (x : Fin m → ℝ) (r : Fin m → ℕ) (hP : rothDegreeBound P r) :
    |MvPolynomial.eval₂ (algebraMap ℤ ℝ) x P| ≤
      (rothMvL1 P : ℝ) * ∏ h, max 1 |x h| ^ r h := by
  classical
  rw [MvPolynomial.eval₂_eq']
  calc
    |∑ d ∈ P.support,
        (algebraMap ℤ ℝ) (P.coeff d) * ∏ h, x h ^ d h| ≤
        ∑ d ∈ P.support,
          |(algebraMap ℤ ℝ) (P.coeff d) * ∏ h, x h ^ d h| :=
      𝕆                         _ _
    _ ≤ ∑ d ∈ P.support,
          ((P.coeff d).natAbs : ℝ) * ∏ h, max 1 |x h| ^ r h := by
      gcongr with d hd
      rw [abs_mul, 𝕳              ]
      have hcoeff : |(algebraMap ℤ ℝ) (P.coeff d)| = ((P.coeff d).natAbs : ℝ) := by
        rw [algebraMap_int_eq, 𝓳                  ]
        norm_num
      rw [hcoeff]
      gcongr with h
      rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) (le_max_right 1 |x h|) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) (hP d hd h))
    _ = (rothMvL1 P : ℝ) * ∏ h, max 1 |x h| ^ r h := by
      rw [← 𝔊             ]
      unfold rothMvL1 rothFinsuppL1
      rw [← 𝓑                                      ]
      norm_cast

private theorem roth_abs_translate_hasse_coeff_le {m : ℕ}
    (P : MvPolynomial (Fin m) ℤ) (x : Fin m → ℝ) (r : Fin m → ℕ)
    (hP : rothDegreeBound P r) (i l : RothMvIndex m) :
    |(rothTranslate m x
        (rothMvHasse i (𝒥                (algebraMap ℤ ℝ) P))).coeff l| ≤
      ((4 ^ (∑ h, r h) * rothMvL1 P : ℕ) : ℝ) *
        ∏ h, max 1 |x h| ^ r h := by
  let Pi := rothMvHasse i P
  let Pil := rothMvHasse l Pi
  have hPiDeg : rothDegreeBound Pi r :=
    rothDegreeBoundOver_hasse (show rothDegreeBoundOver P r from hP) i
  have hPilDeg : rothDegreeBound Pil r :=
    rothDegreeBoundOver_hasse (show rothDegreeBoundOver Pi r from hPiDeg) l
  have hPiL1 : rothMvL1 Pi ≤ 2 ^ (∑ h, r h) * rothMvL1 P :=
    rothMvL1_hasse_le P i r hP
  have hPilL1 : rothMvL1 Pil ≤ 4 ^ (∑ h, r h) * rothMvL1 P := by
    calc
      rothMvL1 Pil ≤ 2 ^ (∑ h, r h) * rothMvL1 Pi :=
        rothMvL1_hasse_le Pi l r hPiDeg
      _ ≤ 2 ^ (∑ h, r h) * (2 ^ (∑ h, r h) * rothMvL1 P) := by
        gcongr
      _ = 4 ^ (∑ h, r h) * rothMvL1 P := by
        rw [← mul_assoc, ← mul_pow]
        norm_num
  rw [rothTranslate_coeff_eq_eval_hasse]
  have hmap :
      rothMvHasse l
          (rothMvHasse i (𝒥                (algebraMap ℤ ℝ) P)) =
        𝒥                (algebraMap ℤ ℝ) Pil := by
    dsimp [Pil, Pi]
    rw [← rothMvHasse_map, ← rothMvHasse_map]
  rw [hmap, ← MvPolynomial.eval₂_eq_eval_map]
  calc
    |MvPolynomial.eval₂ (algebraMap ℤ ℝ) x Pil| ≤
        (rothMvL1 Pil : ℝ) * ∏ h, max 1 |x h| ^ r h :=
      roth_abs_eval₂_le_l1 Pil x r hPilDeg
    _ ≤ ((4 ^ (∑ h, r h) * rothMvL1 P : ℕ) : ℝ) *
        ∏ h, max 1 |x h| ^ r h := by
      gcongr

private theorem roth_taylor_hasse_upper_bound {m : ℕ}
    (P : MvPolynomial (Fin m) ℤ) (x y : Fin m → ℝ) (r : Fin m → ℕ)
    (hr : ∀ h, 0 < r h) (hP : rothDegreeBound P r) (i : RothMvIndex m)
    (T a Q : ℝ)
    (hvan : rothMvVanishesBelow
      (𝒥                (algebraMap ℤ ℝ) P) x r T)
    (ha : 0 ≤ a) (hQ : 1 ≤ Q)
    (herr : ∀ l : RothMvIndex m,
      ∏ h, |y h - x h| ^ l h ≤
        𝒜         Q (-a * rothMvWeight r l)) :
    |MvPolynomial.eval₂ (algebraMap ℤ ℝ) y (rothMvHasse i P)| ≤
      ((8 ^ (∑ h, r h) * rothMvL1 P : ℕ) : ℝ) *
        (∏ h, max 1 |x h| ^ r h) *
          𝒜         Q (-a * (T - rothMvWeight r i)) := by
  classical
  let PR : MvPolynomial (Fin m) ℝ := 𝒥                (algebraMap ℤ ℝ) P
  let Pi : MvPolynomial (Fin m) ℝ := rothMvHasse i PR
  let z : Fin m → ℝ := fun h ↦ y h - x h
  let R := rothTranslate m x Pi
  have hPiDeg : rothDegreeBoundOver Pi r := by
    dsimp [Pi, PR]
    apply rothDegreeBoundOver_hasse
    exact rothDegreeBoundOver_map _ (show rothDegreeBoundOver P r from hP)
  have hRDeg : rothDegreeBoundOver R r := rothDegreeBoundOver_translate hPiDeg x
  have hsucc : ∀ n : ℕ, 0 < n → n + 1 ≤ 2 ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
        by_cases hn0 : n = 0
        · subst n
          norm_num
        · calc
            n + 1 + 1 ≤ 2 * (n + 1) := by omega
            _ ≤ 2 * 2 ^ n := 𝒽                   2 (ih (𝔭                  hn0))
            _ = 2 ^ (n + 1) := by rw [pow_succ]; ring
  have hbox : 𝒶            (RothBox r) ≤ 2 ^ (∑ h, r h) := by
    rw [roth_box_card]
    calc
      (∏ h, (r h + 1)) ≤ ∏ h, 2 ^ r h := by
        gcongr with h
        exact hsucc (r h) (hr h)
      _ = 2 ^ (∑ h, r h) := 𝒹                          𝒻           r 2
  have hcard : R.support.card ≤ 2 ^ (∑ h, r h) :=
    (roth_support_card_le_box hRDeg).trans hbox
  have hshift : 𝒞                 z R = 𝒞                 y Pi := by
    have ht := rothTranslate_eval x z Pi
    rw [show (fun h ↦ z h + x h) = y by funext h; simp [z]] at ht
    exact ht
  rw [MvPolynomial.eval₂_eq_eval_map, rothMvHasse_map]
  change |𝒞                 y Pi| ≤ _
  rw [← hshift, 𝖚                    ]
  let C : ℝ := ((4 ^ (∑ h, r h) * rothMvL1 P : ℕ) : ℝ) *
    ∏ h, max 1 |x h| ^ r h
  let E : ℝ := 𝒜         Q (-a * (T - rothMvWeight r i))
  have hterm : ∀ l ∈ R.support,
      |R.coeff l * ∏ h, z h ^ l h| ≤ C * E := by
    intro l hl
    have hcoeff : |R.coeff l| ≤ C := by
      dsimp [R, Pi, PR, C]
      exact roth_abs_translate_hasse_coeff_le P x r hP i l
    have hweight : T - rothMvWeight r i ≤ rothMvWeight r l := by
      have hv := rothMvVanishesBelow_hasse hvan i
      by_contra hn
      have hz := hv l (lt_of_not_ge hn)
      exact (𝒦.mp                            hl) hz
    have hexp : -a * rothMvWeight r l ≤ -a * (T - rothMvWeight r i) := by
      nlinarith
    have hmonomial : |∏ h, z h ^ l h| ≤ E := by
      rw [𝕳              ]
      simp only [abs_pow]
      exact (herr l).trans
        (𝒱                                hQ hexp)
    rw [abs_mul]
    exact mul_le_mul hcoeff hmonomial (abs_nonneg _) (by
      exact mul_nonneg (𝓗               _) (ř                  fun _ _ ↦ by positivity))
  calc
    |∑ l ∈ R.support, R.coeff l * ∏ h, z h ^ l h| ≤
        ∑ l ∈ R.support, |R.coeff l * ∏ h, z h ^ l h| :=
      𝕆                         _ _
    _ ≤ ∑ _l ∈ R.support, C * E := by
      gcongr with l hl
      exact hterm l hl
    _ = (R.support.card : ℝ) * (C * E) := by simp
    _ ≤ ((2 ^ (∑ h, r h) : ℕ) : ℝ) * (C * E) := by
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast hcard
      · dsimp [C, E]
        positivity
    _ = ((8 ^ (∑ h, r h) * rothMvL1 P : ℕ) : ℝ) *
        (∏ h, max 1 |x h| ^ r h) *
          𝒜         Q (-a * (T - rothMvWeight r i)) := by
      dsimp [C, E]
      push_cast
      have hpow : (2 : ℝ) ^ (∑ h, r h) * 4 ^ (∑ h, r h) =
          8 ^ (∑ h, r h) := by
        rw [← mul_pow]
        norm_num
      rw [← hpow]
      ring

private noncomputable def rothDenProduct {m : ℕ} (q : Fin m → ℚ)
    (r : Fin m → ℕ) : ℕ :=
  ∏ h, (q h).den ^ r h

private noncomputable def rothClearEval {m : ℕ} (P : MvPolynomial (Fin m) ℤ)
    (q : Fin m → ℚ) (r : Fin m → ℕ) : ℤ :=
  ∑ d ∈ P.support, P.coeff d *
    ∏ h, (q h).num ^ d h * ((q h).den : ℤ) ^ (r h - d h)

private def rothRidoutExponent {m : ℕ} {ι : Type*} (r : Fin m → ℕ)
    (a b : Fin m → ι → ℕ) (k : RothMvIndex m) (l : ι) : ℕ :=
  ∑ h, (a h l * k h + b h l * (r h - k h))

private theorem roth_ridout_prime_product_eq {m : ℕ} {ι : Type*}
    (S : Finset ι) (p : ι → ℕ) (r : Fin m → ℕ)
    (a b : Fin m → ι → ℕ) (k : RothMvIndex m) :
    (∏ l ∈ S, p l ^ rothRidoutExponent r a b k l) =
      ∏ h, (∏ l ∈ S, p l ^ a h l) ^ k h *
        (∏ l ∈ S, p l ^ b h l) ^ (r h - k h) := by
  classical
  unfold rothRidoutExponent
  simp_rw [← 𝒹                         ]
  simp_rw [pow_add, pow_mul]
  simp only [𝓁                      ]
  simp_rw [← Ř              ]
  rw [𝕫               ]
  congr 1
  rw [𝕫               ]

private theorem roth_ridout_pow_exponent_eq {m : ℕ} {ι : Type*}
    (p : ι → ℕ) (r : Fin m → ℕ) (a b : Fin m → ι → ℕ)
    (k : RothMvIndex m) (l : ι) :
    (p l : ℝ) ^ rothRidoutExponent r a b k l =
      ∏ h, ((p l : ℝ) ^ a h l) ^ k h *
        ((p l : ℝ) ^ b h l) ^ (r h - k h) := by
  unfold rothRidoutExponent
  rw [← 𝒹                         ]
  apply 𝓫                 rfl
  intro h _hh
  rw [pow_add, pow_mul, pow_mul]

private theorem roth_ridout_den_rpow_prod_le_pow {m : ℕ} {ι : Type*}
    (p : ι → ℕ) (q : Fin m → ℚ) (r : Fin m → ℕ)
    (a b : Fin m → ι → ℕ) (μ ν : ι → ℝ) (k : RothMvIndex m) (l : ι)
    (ha : ∀ h, 𝒜         ((q h).den : ℝ) (μ l) ≤ (p l : ℝ) ^ a h l)
    (hb : ∀ h, 𝒜         ((q h).den : ℝ) (ν l) ≤ (p l : ℝ) ^ b h l) :
    (∏ h, (𝒜         ((q h).den : ℝ) (μ l)) ^ k h *
      (𝒜         ((q h).den : ℝ) (ν l)) ^ (r h - k h)) ≤
        (p l : ℝ) ^ rothRidoutExponent r a b k l := by
  rw [roth_ridout_pow_exponent_eq]
  apply 𝔢                  
  · intro h _hh
    exact mul_nonneg
      (pow_nonneg (𝓉                (by positivity) _) _)
      (pow_nonneg (𝓉                (by positivity) _) _)
  · intro h _hh
    apply mul_le_mul
    · exact pow_le_pow_left₀ (𝓉                (by positivity) _) (ha h) _
    · exact pow_le_pow_left₀ (𝓉                (by positivity) _) (hb h) _
    · exact pow_nonneg (𝓉                (by positivity) _) _
    · exact pow_nonneg (pow_nonneg (𝓗               _) _) _

private theorem roth_ridout_rpow_fraction_le_pow
    (Q x μ : ℝ) (r n : ℕ) (hQ : 0 < Q) (hx : 0 < x)
    (hr : 0 < r) (hμ : 0 ≤ μ) (hbase : Q ≤ x ^ r) :
    𝒜         Q (μ * (n : ℝ) / r) ≤ (𝒜         x μ) ^ n := by
  have hexp : 0 ≤ μ * (n : ℝ) / r := by positivity
  calc
    𝒜         Q (μ * (n : ℝ) / r) ≤
        𝒜         (x ^ r) (μ * (n : ℝ) / r) :=
      𝕭                 hQ.le hbase hexp
    _ = 𝒜         (𝒜         x (r : ℝ)) (μ * (n : ℝ) / r) := by
      congr 1
      exact (𝒸                 x r).symm
    _ = 𝒜         x ((r : ℝ) * (μ * (n : ℝ) / r)) :=
      (𝓏             hx.le _ _).symm
    _ = 𝒜         x (μ * n) := by
      congr 1
      field_simp
    _ = 𝒜         (𝒜         x μ) (n : ℝ) := 𝓏             hx.le _ _
    _ = (𝒜         x μ) ^ n := 𝒸                 _ _

private theorem roth_ridout_weighted_sum_eq {m : ℕ} (r : Fin m → ℕ)
    (k : RothMvIndex m) (μ ν : ℝ) (hk : ∀ h, k h ≤ r h) :
    μ * rothMvWeight r k + ν * rothMvWeight r (rothRidoutComplement r k) =
      ∑ h, (μ * (k h : ℝ) / r h + ν * ((r h - k h : ℕ) : ℝ) / r h) := by
  unfold rothMvWeight
  rw [𝓒             , 𝓒             , ← 𝓈                     ]
  apply 𝒬                rfl
  intro h _hh
  rw [rothRidoutComplement_apply, 𝔴            (hk h)]
  ring

private theorem roth_ridout_rpow_weight_le_den_prod {m : ℕ}
    (Q μ ν : ℝ) (q : Fin m → ℚ) (r : Fin m → ℕ) (k : RothMvIndex m)
    (hQ : 0 < Q) (hr : ∀ h, 0 < r h) (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (hpower : ∀ h, Q ≤ ((q h).den : ℝ) ^ r h)
    (hk : ∀ h, k h ≤ r h) :
    𝒜         Q (μ * rothMvWeight r k +
      ν * rothMvWeight r (rothRidoutComplement r k)) ≤
        ∏ h, (𝒜         ((q h).den : ℝ) μ) ^ k h *
          (𝒜         ((q h).den : ℝ) ν) ^ (r h - k h) := by
  rw [roth_ridout_weighted_sum_eq r k μ ν hk]
  have hsum :
      𝒜         Q (∑ h, (μ * (k h : ℝ) / r h +
        ν * ((r h - k h : ℕ) : ℝ) / r h)) =
        ∏ h, 𝒜         Q (μ * (k h : ℝ) / r h +
          ν * ((r h - k h : ℕ) : ℝ) / r h) := by
    simpa using 𝔡                    hQ
      (fun h : Fin m ↦ μ * (k h : ℝ) / r h +
        ν * ((r h - k h : ℕ) : ℝ) / r h) 𝒻          
  rw [hsum]
  apply 𝔢                  
  · intro h _hh
    exact 𝓉                hQ.le _
  · intro h _hh
    have hleft := roth_ridout_rpow_fraction_le_pow
      Q (q h).den μ (r h) (k h) hQ (by positivity) (hr h) hμ (hpower h)
    have hright := roth_ridout_rpow_fraction_le_pow
      Q (q h).den ν (r h) (r h - k h) hQ (by positivity) (hr h) hν (hpower h)
    calc
      𝒜         Q (μ * (k h : ℝ) / r h +
          ν * ((r h - k h : ℕ) : ℝ) / r h) =
          𝒜         Q (μ * (k h : ℝ) / r h) *
            𝒜         Q (ν * ((r h - k h : ℕ) : ℝ) / r h) :=
        𝓘             hQ _ _
      _ ≤ (𝒜         ((q h).den : ℝ) μ) ^ k h *
          (𝒜         ((q h).den : ℝ) ν) ^ (r h - k h) :=
        mul_le_mul hleft hright (𝓉                hQ.le _)
          (pow_nonneg (𝓉                (by positivity) _) _)

private theorem roth_ridout_support_pow_lower {m : ℕ} {ι : Type*}
    (p : ι → ℕ) (q : Fin m → ℚ) (r : Fin m → ℕ)
    (a b : Fin m → ι → ℕ) (μ ν : ι → ℝ) (c : RothCoeff r)
    (Q T θ : ℝ) (l : ι) (i k : RothMvIndex m)
    (hr : ∀ h, 0 < r h) (hQ : 1 < Q) (hθ : 0 ≤ θ)
    (hμ : 0 ≤ μ l) (hν : 0 ≤ ν l)
    (hpower : ∀ h, Q ≤ ((q h).den : ℝ) ^ r h)
    (ha : ∀ h, 𝒜         ((q h).den : ℝ) (μ l) ≤ (p l : ℝ) ^ a h l)
    (hb : ∀ h, 𝒜         ((q h).den : ℝ) (ν l) ≤ (p l : ℝ) ^ b h l)
    (hbalanced : ∀ j, c j ≠ 0 →
      T ≤ rothWeight r (fun h ↦ j h) ∧
        rothWeight r (fun h ↦ j h) ≤ (m : ℝ) - T)
    (hi : rothMvWeight r i ≤ θ)
    (hk : k ∈ (rothMvHasse i (rothMvOfCoeff c)).support) :
    𝒜         Q ((μ l + ν l) * (T - θ)) ≤
      (p l : ℝ) ^ rothRidoutExponent r a b k l := by
  have hweights := roth_ridout_hasse_support_weights hr c T θ hbalanced i k hi hk
  have hkbound : ∀ h, k h ≤ r h :=
    rothDegreeBoundOver_hasse (show rothDegreeBoundOver (rothMvOfCoeff c) r from
      rothMvOfCoeff_degreeBound c) i k hk
  have hcomp : T - θ ≤ rothMvWeight r (rothRidoutComplement r k) := by
    linarith [hweights.2]
  have hexp : (μ l + ν l) * (T - θ) ≤
      μ l * rothMvWeight r k +
        ν l * rothMvWeight r (rothRidoutComplement r k) := by
    nlinarith [mul_le_mul_of_nonneg_left hweights.1 hμ,
      mul_le_mul_of_nonneg_left hcomp hν]
  calc
    𝒜         Q ((μ l + ν l) * (T - θ)) ≤
        𝒜         Q (μ l * rothMvWeight r k +
          ν l * rothMvWeight r (rothRidoutComplement r k)) :=
      𝒱                                hQ.le hexp
    _ ≤ ∏ h, (𝒜         ((q h).den : ℝ) (μ l)) ^ k h *
        (𝒜         ((q h).den : ℝ) (ν l)) ^ (r h - k h) :=
      roth_ridout_rpow_weight_le_den_prod Q (μ l) (ν l) q r k
        (by linarith) hr hμ hν hpower hkbound
    _ ≤ (p l : ℝ) ^ rothRidoutExponent r a b k l :=
      roth_ridout_den_rpow_prod_le_pow p q r a b μ ν k l ha hb

private theorem roth_ridout_common_divisor_lower {m : ℕ} {ι : Type*}
    (S : Finset ι) (p : ι → ℕ) (q : Fin m → ℚ) (r : Fin m → ℕ)
    (a b : Fin m → ι → ℕ) (μ ν : ι → ℝ) (c : RothCoeff r)
    (Q T θ : ℝ) (i : RothMvIndex m) (e : ι → ℕ)
    (hr : ∀ h, 0 < r h) (hQ : 1 < Q) (hθ : 0 ≤ θ)
    (hμ : ∀ l ∈ S, 0 ≤ μ l) (hν : ∀ l ∈ S, 0 ≤ ν l)
    (hpower : ∀ h, Q ≤ ((q h).den : ℝ) ^ r h)
    (ha : ∀ h l, l ∈ S →
      𝒜         ((q h).den : ℝ) (μ l) ≤ (p l : ℝ) ^ a h l)
    (hb : ∀ h l, l ∈ S →
      𝒜         ((q h).den : ℝ) (ν l) ≤ (p l : ℝ) ^ b h l)
    (hbalanced : ∀ j, c j ≠ 0 →
      T ≤ rothWeight r (fun h ↦ j h) ∧
        rothWeight r (fun h ↦ j h) ≤ (m : ℝ) - T)
    (hi : rothMvWeight r i ≤ θ)
    (hmin : ∀ l ∈ S, ∃ k ∈ (rothMvHasse i (rothMvOfCoeff c)).support,
      e l = rothRidoutExponent r a b k l) :
    𝒜         Q ((∑ l ∈ S, (μ l + ν l)) * (T - θ)) ≤
      ((∏ l ∈ S, p l ^ e l : ℕ) : ℝ) := by
  calc
    𝒜         Q ((∑ l ∈ S, (μ l + ν l)) * (T - θ)) =
        ∏ l ∈ S, 𝒜         Q ((μ l + ν l) * (T - θ)) := by
      rw [𝔊             ]
      exact 𝔡                    (by linarith) _ S
    _ ≤ ∏ l ∈ S, (p l : ℝ) ^ e l := by
      apply 𝔢                  
      · intro l _hl
        exact 𝓉                (by linarith) _
      · intro l hl
        obtain ⟨k, hk, hek⟩ := hmin l hl
        rw [hek]
        exact roth_ridout_support_pow_lower p q r a b μ ν c Q T θ l i k
          hr hQ hθ (hμ l hl) (hν l hl) hpower
          (fun h ↦ ha h l hl) (fun h ↦ hb h l hl) hbalanced hi hk
    _ = ((∏ l ∈ S, p l ^ e l : ℕ) : ℝ) := by
      push_cast
      rfl

private theorem roth_ridout_prime_product_dvd_monomial {m : ℕ} {ι : Type*}
    (S : Finset ι) (p : ι → ℕ) (r : Fin m → ℕ)
    (a b : Fin m → ι → ℕ) (q : Fin m → ℚ)
    (hnum : ∀ h, ((∏ l ∈ S, p l ^ a h l : ℕ) : ℤ) ∣ (q h).num)
    (hden : ∀ h, (∏ l ∈ S, p l ^ b h l) ∣ (q h).den)
    (k : RothMvIndex m) :
    ((∏ l ∈ S, p l ^ rothRidoutExponent r a b k l : ℕ) : ℤ) ∣
      ∏ h, (q h).num ^ k h * ((q h).den : ℤ) ^ (r h - k h) := by
  rw [roth_ridout_prime_product_eq]
  push_cast
  apply 𝕂                          
  intro h _hh
  apply mul_dvd_mul
  · have hnumh := hnum h
    push_cast at hnumh
    exact pow_dvd_pow_of_dvd hnumh _
  · apply pow_dvd_pow_of_dvd
    have hdenh := hden h
    exact_mod_cast hdenh

private theorem roth_ridout_exists_common_divisor {m : ℕ} {ι : Type*}
    (S : Finset ι) (p : ι → ℕ) (P : MvPolynomial (Fin m) ℤ)
    (q : Fin m → ℚ) (r : Fin m → ℕ) (a b : Fin m → ι → ℕ)
    (hsupp : P.support.Nonempty)
    (hnum : ∀ h, ((∏ l ∈ S, p l ^ a h l : ℕ) : ℤ) ∣ (q h).num)
    (hden : ∀ h, (∏ l ∈ S, p l ^ b h l) ∣ (q h).den) :
    ∃ e : ι → ℕ,
      (∀ l ∈ S, ∃ k ∈ P.support, e l = rothRidoutExponent r a b k l) ∧
      (∀ l ∈ S, ∀ k ∈ P.support, e l ≤ rothRidoutExponent r a b k l) ∧
      ((∏ l ∈ S, p l ^ e l : ℕ) : ℤ) ∣ rothClearEval P q r := by
  classical
  let e : ι → ℕ := fun l ↦
    P.support.inf' hsupp fun k ↦ rothRidoutExponent r a b k l
  have hmin : ∀ l ∈ S, ∃ k ∈ P.support,
      e l = rothRidoutExponent r a b k l := by
    intro l _hl
    obtain ⟨k, hk, hkmin⟩ := Š                       P.support
      (fun j ↦ rothRidoutExponent r a b j l) hsupp
    refine ⟨k, hk, le_antisymm ?_ ?_⟩
    · dsimp [e]
      exact 𝕸              _ hk
    · dsimp [e]
      exact ş              hsupp _ fun j hj ↦ hkmin j hj
  have hle : ∀ l ∈ S, ∀ k ∈ P.support,
      e l ≤ rothRidoutExponent r a b k l := by
    intro l _hl k hk
    dsimp [e]
    exact 𝕸              _ hk
  refine ⟨e, hmin, hle, ?_⟩
  unfold rothClearEval
  apply Finset.dvd_sum
  intro k hk
  have hsmallNat :
      (∏ l ∈ S, p l ^ e l) ∣
        ∏ l ∈ S, p l ^ rothRidoutExponent r a b k l := by
    apply 𝕂                          
    intro l hl
    exact pow_dvd_pow (p l) (hle l hl k hk)
  have hsmallInt :
      ((∏ l ∈ S, p l ^ e l : ℕ) : ℤ) ∣
        ((∏ l ∈ S, p l ^ rothRidoutExponent r a b k l : ℕ) : ℤ) := by
    exact_mod_cast hsmallNat
  exact (hsmallInt.trans
    (roth_ridout_prime_product_dvd_monomial S p r a b q hnum hden k)).mul_left _

private theorem roth_ridout_exists_hasse_clear_divisor {m : ℕ} {ι : Type*}
    (S : Finset ι) (p : ι → ℕ) (q : Fin m → ℚ) (r : Fin m → ℕ)
    (a b : Fin m → ι → ℕ) (μ ν : ι → ℝ) (c : RothCoeff r)
    (Q T θ : ℝ) (i : RothMvIndex m)
    (hr : ∀ h, 0 < r h) (hQ : 1 < Q) (hθ : 0 ≤ θ)
    (hμ : ∀ l ∈ S, 0 ≤ μ l) (hν : ∀ l ∈ S, 0 ≤ ν l)
    (hpower : ∀ h, Q ≤ ((q h).den : ℝ) ^ r h)
    (hnum : ∀ h, ((∏ l ∈ S, p l ^ a h l : ℕ) : ℤ) ∣ (q h).num)
    (hden : ∀ h, (∏ l ∈ S, p l ^ b h l) ∣ (q h).den)
    (ha : ∀ h l, l ∈ S →
      𝒜         ((q h).den : ℝ) (μ l) ≤ (p l : ℝ) ^ a h l)
    (hb : ∀ h l, l ∈ S →
      𝒜         ((q h).den : ℝ) (ν l) ≤ (p l : ℝ) ^ b h l)
    (hbalanced : ∀ j, c j ≠ 0 →
      T ≤ rothWeight r (fun h ↦ j h) ∧
        rothWeight r (fun h ↦ j h) ≤ (m : ℝ) - T)
    (hi : rothMvWeight r i ≤ θ) :
    ∃ G : ℕ,
      𝒜         Q ((∑ l ∈ S, (μ l + ν l)) * (T - θ)) ≤ G ∧
      (G : ℤ) ∣ rothClearEval (rothMvHasse i (rothMvOfCoeff c)) q r := by
  let Pi := rothMvHasse i (rothMvOfCoeff c)
  by_cases hsupp : Pi.support.Nonempty
  · obtain ⟨e, hmin, _hle, hdvd⟩ :=
      roth_ridout_exists_common_divisor S p Pi q r a b hsupp hnum hden
    let G := ∏ l ∈ S, p l ^ e l
    refine ⟨G, ?_, ?_⟩
    · exact roth_ridout_common_divisor_lower S p q r a b μ ν c Q T θ i e
        hr hQ hθ hμ hν hpower ha hb hbalanced hi hmin
    · exact hdvd
  · let G := ⌈𝒜         Q ((∑ l ∈ S, (μ l + ν l)) * (T - θ))⌉₊
    refine ⟨G, 𝔒           _, ?_⟩
    have hsupport : Pi.support = ∅ := Ś.mp                                hsupp
    rw [show rothClearEval Pi q r = 0 by simp [rothClearEval, hsupport]]
    exact dvd_zero _

private theorem roth_denProduct_mul_eval₂ {m : ℕ}
    (P : MvPolynomial (Fin m) ℤ) (q : Fin m → ℚ) (r : Fin m → ℕ)
    (hP : rothDegreeBound P r) :
    (rothDenProduct q r : ℚ) *
        MvPolynomial.eval₂ (algebraMap ℤ ℚ) q P =
      (rothClearEval P q r : ℚ) := by
  classical
  unfold rothDenProduct rothClearEval
  rw [MvPolynomial.eval₂_eq']
  push_cast
  rw [𝓒             ]
  apply 𝒬                rfl
  intro d hd
  have hcoord : ∀ h,
      ((q h).den : ℚ) ^ r h * q h ^ d h =
        ((((q h).num ^ d h * ((q h).den : ℤ) ^ (r h - d h)) : ℤ) : ℚ) := by
    intro h
    rw [show ((((q h).num ^ d h * ((q h).den : ℤ) ^ (r h - d h)) : ℤ) : ℚ) =
      ((q h).num : ℚ) ^ d h * ((q h).den : ℚ) ^ (r h - d h) by
        push_cast
        rfl]
    calc
      ((q h).den : ℚ) ^ r h * q h ^ d h =
          ((q h).den : ℚ) ^ r h *
            (((q h).num : ℚ) / (q h).den) ^ d h := by
        rw [(q h).num_div_den]
      _ = ((q h).num : ℚ) ^ d h *
          ((q h).den : ℚ) ^ (r h - d h) := by
        rw [div_pow]
        have hden : ((q h).den : ℚ) ≠ 0 := by
          exact_mod_cast (q h).den_nz
        field_simp
        have hp : ((q h).den : ℚ) ^ r h =
            ((q h).den : ℚ) ^ d h *
              ((q h).den : ℚ) ^ (r h - d h) := by
          rw [← pow_add, Nat.add_sub_of_le (hP d hd h)]
        rw [hp]
        ring
  rw [show (∏ h, ((q h).den : ℚ) ^ r h) *
      ((algebraMap ℤ ℚ) (P.coeff d) * ∏ h, q h ^ d h) =
      ((P.coeff d : ℤ) : ℚ) *
        ((∏ h, ((q h).den : ℚ) ^ r h) * ∏ h, q h ^ d h) by
      rw [algebraMap_int_eq, 𝓳                  ]
      dsimp only
      ring]
  rw [𝓁                      ]
  congr 1
  rw [← 𝓁                      , ← 𝓁                      ]
  apply 𝓫                 rfl
  intro h _hh
  simpa only [Int.cast_mul, Int.cast_pow, 𝕀               ] using hcoord h

private theorem roth_eval₂_rat_cast {m : ℕ} (P : MvPolynomial (Fin m) ℤ)
    (q : Fin m → ℚ) :
    ((MvPolynomial.eval₂ (algebraMap ℤ ℚ) q P : ℚ) : ℝ) =
      MvPolynomial.eval₂ (algebraMap ℤ ℝ) (fun h ↦ (q h : ℝ)) P := by
  change (algebraMap ℚ ℝ) (MvPolynomial.eval₂ (algebraMap ℤ ℚ) q P) = _
  rw [MvPolynomial.eval₂_comp_left]
  congr 2

private theorem roth_ridout_eval₂_rational_lower_bound {m : ℕ}
    (P : MvPolynomial (Fin m) ℤ) (q : Fin m → ℚ) (r : Fin m → ℕ)
    (hP : rothDegreeBound P r)
    (hne : MvPolynomial.eval₂ (algebraMap ℤ ℝ)
      (fun h ↦ (q h : ℝ)) P ≠ 0)
    (G : ℕ) (hG : (G : ℤ) ∣ rothClearEval P q r) :
    (G : ℝ) / (rothDenProduct q r : ℝ) ≤
      |MvPolynomial.eval₂ (algebraMap ℤ ℝ) (fun h ↦ (q h : ℝ)) P| := by
  let v : ℚ := MvPolynomial.eval₂ (algebraMap ℤ ℚ) q P
  let D := rothDenProduct q r
  let z := rothClearEval P q r
  have hDpos : 0 < D := by
    dsimp [D, rothDenProduct]
    exact 𝕲               fun h _hh ↦ pow_pos (q h).pos _
  have hvCast : (v : ℝ) = MvPolynomial.eval₂ (algebraMap ℤ ℝ)
      (fun h ↦ (q h : ℝ)) P := roth_eval₂_rat_cast P q
  have hv : v ≠ 0 := by
    intro hz
    apply hne
    rw [← hvCast, hz]
    norm_num
  have heqQ : (D : ℚ) * v = (z : ℚ) := roth_denProduct_mul_eval₂ P q r hP
  have hz : z ≠ 0 := by
    intro hz0
    rw [hz0, Int.cast_zero] at heqQ
    exact hv ((mul_eq_zero.mp heqQ).resolve_left (by
      exact_mod_cast (ne_of_gt hDpos)))
  have hGnat : G ≤ z.natAbs := by
    simpa [z] using Int.natAbs_le_of_dvd_ne_zero hG hz
  have hGabs : (G : ℝ) ≤ |(z : ℝ)| := by
    rw [show |(z : ℝ)| = (z.natAbs : ℝ) by
      rw [← 𝕟           ]
      norm_num]
    exact_mod_cast hGnat
  have heqR : (D : ℝ) *
      MvPolynomial.eval₂ (algebraMap ℤ ℝ) (fun h ↦ (q h : ℝ)) P =
        (z : ℝ) := by
    rw [← hvCast]
    exact_mod_cast heqQ
  have hmul : (G : ℝ) ≤ (D : ℝ) *
      |MvPolynomial.eval₂ (algebraMap ℤ ℝ) (fun h ↦ (q h : ℝ)) P| := by
    calc
      (G : ℝ) ≤ |(z : ℝ)| := hGabs
      _ = |(D : ℝ) * MvPolynomial.eval₂ (algebraMap ℤ ℝ)
          (fun h ↦ (q h : ℝ)) P| := congrArg abs heqR.symm
      _ = (D : ℝ) * |MvPolynomial.eval₂ (algebraMap ℤ ℝ)
          (fun h ↦ (q h : ℝ)) P| := by
        rw [abs_mul, abs_of_pos (by exact_mod_cast hDpos)]
  rw [div_le_iff₀ (by exact_mod_cast hDpos), mul_comm]
  exact hmul

private theorem roth_ridout_hasse_eq_zero_at_rational_of_taylor_bound {m : ℕ}
    (P : MvPolynomial (Fin m) ℤ) (x : Fin m → ℝ) (q : Fin m → ℚ)
    (r : Fin m → ℕ) (hr : ∀ h, 0 < r h) (hP : rothDegreeBound P r)
    (T a Q θ s : ℝ)
    (hvan : rothMvVanishesBelow
      (𝒥                (algebraMap ℤ ℝ) P) x r T)
    (ha : 0 ≤ a) (hQ : 1 < Q)
    (herr : ∀ l : RothMvIndex m,
      ∏ h, |(q h : ℝ) - x h| ^ l h ≤
        𝒜         Q (-a * rothMvWeight r l))
    (hdiv : ∀ i : RothMvIndex m, rothMvWeight r i ≤ θ →
      ∃ G : ℕ, 𝒜         Q s ≤ G ∧
        (G : ℤ) ∣ rothClearEval (rothMvHasse i P) q r)
    (hmaster : (rothDenProduct q r : ℝ) *
        (((8 ^ (∑ h, r h) * rothMvL1 P : ℕ) : ℝ) *
          ∏ h, max 1 |x h| ^ r h) <
      𝒜         Q (s + a * (T - θ))) :
    ∀ i : RothMvIndex m, rothMvWeight r i ≤ θ →
      MvPolynomial.eval₂ (algebraMap ℤ ℝ) (fun h ↦ (q h : ℝ))
        (rothMvHasse i P) = 0 := by
  intro i hi
  by_contra hne
  let Pi := rothMvHasse i P
  let K : ℝ := ((8 ^ (∑ h, r h) * rothMvL1 P : ℕ) : ℝ) *
    ∏ h, max 1 |x h| ^ r h
  let b := a * (T - rothMvWeight r i)
  have hPiDeg : rothDegreeBound Pi r :=
    rothDegreeBoundOver_hasse (show rothDegreeBoundOver P r from hP) i
  obtain ⟨G, hGs, hGdvd⟩ := hdiv i hi
  have hlower := roth_ridout_eval₂_rational_lower_bound
    Pi q r hPiDeg hne G hGdvd
  have hupper := roth_taylor_hasse_upper_bound P x (fun h ↦ (q h : ℝ)) r hr hP i
    T a Q hvan ha hQ.le herr
  have hDpos : (0 : ℝ) < rothDenProduct q r := by
    exact_mod_cast (show 0 < rothDenProduct q r by
      unfold rothDenProduct
      exact 𝕲               fun h _hh ↦ pow_pos (q h).pos _)
  have hGmul : (G : ℝ) ≤ (rothDenProduct q r : ℝ) *
      |MvPolynomial.eval₂ (algebraMap ℤ ℝ) (fun h ↦ (q h : ℝ)) Pi| := by
    calc
      (G : ℝ) = (rothDenProduct q r : ℝ) *
          ((G : ℝ) / rothDenProduct q r) := by field_simp
      _ ≤ (rothDenProduct q r : ℝ) *
          |MvPolynomial.eval₂ (algebraMap ℤ ℝ) (fun h ↦ (q h : ℝ)) Pi| :=
        mul_le_mul_of_nonneg_left hlower hDpos.le
  have hbase : 𝒜         Q s ≤ (rothDenProduct q r : ℝ) *
      |MvPolynomial.eval₂ (algebraMap ℤ ℝ) (fun h ↦ (q h : ℝ)) Pi| :=
    hGs.trans hGmul
  have hb : s + a * (T - θ) ≤ s + b := by
    dsimp [b]
    nlinarith
  have hQpos : 0 < Q := lt_trans (by norm_num) hQ
  have hKb : (rothDenProduct q r : ℝ) * K < 𝒜         Q (s + b) :=
    hmaster.trans_le (𝒱                                hQ.le hb)
  have hinv : 𝒜         Q (s + b) * 𝒜         Q (-b) = 𝒜         Q s := by
    calc
      𝒜         Q (s + b) * 𝒜         Q (-b) =
          𝒜         Q ((s + b) + -b) :=
        (𝓘             hQpos (s + b) (-b)).symm
      _ = 𝒜         Q s := by ring_nf
  have hsmall : (rothDenProduct q r : ℝ) *
      (K * 𝒜         Q (-b)) < 𝒜         Q s := by
    calc
      (rothDenProduct q r : ℝ) * (K * 𝒜         Q (-b)) =
          ((rothDenProduct q r : ℝ) * K) * 𝒜         Q (-b) := by ring
      _ < 𝒜         Q (s + b) * 𝒜         Q (-b) := by
        gcongr
        exact 𝔂                    hQpos _
      _ = 𝒜         Q s := hinv
  have hle : (rothDenProduct q r : ℝ) *
      |MvPolynomial.eval₂ (algebraMap ℤ ℝ) (fun h ↦ (q h : ℝ)) Pi| ≤
        (rothDenProduct q r : ℝ) * (K * 𝒜         Q (-b)) := by
    gcongr
    simpa [Pi, K, b, mul_assoc] using hupper
  exact (not_lt_of_ge (hbase.trans hle)) hsmall

private theorem roth_scaled_approximation_bound {x : ℝ} (q : ℚ) (r : ℕ)
    (hr : 0 < r) (a Q : ℝ) (ha : 0 ≤ a) (hQ : 0 < Q)
    (hpower : Q ≤ ((q.den : ℝ) ^ r))
    (happrox : |x - (q : ℝ)| < 1 / 𝒜         (q.den : ℝ) a) :
    |(q : ℝ) - x| ≤ 𝒜         Q (-a / r) := by
  have hden : (0 : ℝ) ≤ q.den := by positivity
  have happ : |(q : ℝ) - x| ≤ 𝒜         (q.den : ℝ) (-a) := by
    rw [abs_sub_comm]
    refine happrox.le.trans_eq ?_
    calc
      1 / 𝒜         (q.den : ℝ) a = (𝒜         (q.den : ℝ) a)⁻¹ := by
        rw [one_div]
      _ = 𝒜         (q.den : ℝ) (-a) := (Real.rpow_neg hden a).symm
  have hid : 𝒜         (q.den : ℝ) (-a) =
      𝒜         ((q.den : ℝ) ^ r) (-a / (r : ℝ)) := by
    calc
      𝒜         (q.den : ℝ) (-a) =
          𝒜         (q.den : ℝ) ((r : ℝ) * (-a / r)) := by
        congr 1
        field_simp
      _ = 𝒜         (𝒜         (q.den : ℝ) (r : ℝ)) (-a / r) :=
        𝓏             hden _ _
      _ = 𝒜         ((q.den : ℝ) ^ r) (-a / r) := by
        congr 1
        exact 𝒸                 _ _
  rw [hid] at happ
  exact happ.trans (Real.rpow_le_rpow_of_nonpos hQ hpower
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (𝓗               _)))

private theorem roth_product_approximation_bound {m : ℕ}
    (x : Fin m → ℝ) (q : Fin m → ℚ) (r : Fin m → ℕ)
    (Q a : ℝ) (hQ : 0 < Q)
    (hcoord : ∀ h, |(q h : ℝ) - x h| ≤ 𝒜         Q (-a / r h)) :
    ∀ l : RothMvIndex m,
      ∏ h, |(q h : ℝ) - x h| ^ l h ≤
        𝒜         Q (-a * rothMvWeight r l) := by
  intro l
  calc
    ∏ h, |(q h : ℝ) - x h| ^ l h ≤
        ∏ h, (𝒜         Q (-a / r h)) ^ l h := by
      gcongr with h
      exact hcoord h
    _ = ∏ h, 𝒜         Q ((-a / r h) * (l h : ℝ)) := by
      apply 𝓫                 rfl
      intro h _hh
      rw [← 𝒸                ]
      exact (𝓏             hQ.le _ _).symm
    _ = 𝒜         Q (∑ h, (-a / r h) * (l h : ℝ)) :=
      (𝔡                    hQ _ _).symm
    _ = 𝒜         Q (-a * rothMvWeight r l) := by
      congr 1
      unfold rothMvWeight
      rw [𝓒             ]
      apply 𝒬                rfl
      intro h _hh
      ring

private theorem roth_product_approximation_bound_of_den_power {m : ℕ}
    (x : Fin m → ℝ) (q : Fin m → ℚ) (r : Fin m → ℕ)
    (hr : ∀ h, 0 < r h) (a Q : ℝ) (ha : 0 ≤ a) (hQ : 0 < Q)
    (hpower : ∀ h, Q ≤ ((q h).den : ℝ) ^ r h)
    (happrox : ∀ h,
      |x h - (q h : ℝ)| < 1 / 𝒜         ((q h).den : ℝ) a) :
    ∀ l : RothMvIndex m,
      ∏ h, |(q h : ℝ) - x h| ^ l h ≤
        𝒜         Q (-a * rothMvWeight r l) := by
  apply roth_product_approximation_bound x q r Q a hQ
  intro h
  exact roth_scaled_approximation_bound (q h) (r h) (hr h) a Q ha hQ
    (hpower h) (happrox h)

private theorem roth_finite_rat_of_abs_le_of_den_le (B : ℝ) (N : ℕ) :
    𝔬          {q : ℚ | |(q : ℝ)| ≤ B ∧ q.den ≤ N} := by
  let K : ℤ := ⌈B * N⌉
  let f : ℚ → ℤ × ℕ := fun q ↦ (q.num, q.den)
  apply 𝔬.of_finite_image          (f := f)
  · refine ((𝕿              (-K) K).prod (𝕿              0 N)).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    have hden0 : (0 : ℝ) ≤ q.den := by positivity
    have hB : 0 ≤ B := (abs_nonneg (q : ℝ)).trans hq.1
    have hnum : |(q.num : ℝ)| ≤ B * N := by
      calc
        |(q.num : ℝ)| = |(q : ℝ)| * q.den := by
          rw [Rat.cast_def, abs_div, abs_of_pos (by positivity : (0 : ℝ) < q.den)]
          field_simp
        _ ≤ B * N := mul_le_mul hq.1 (by exact_mod_cast hq.2) hden0 hB
    have hnumKReal : |(q.num : ℝ)| ≤ (K : ℝ) :=
      hnum.trans (Int.le_ceil (B * N))
    have hnumK : |q.num| ≤ K := by exact_mod_cast hnumKReal
    change (-K ≤ q.num ∧ q.num ≤ K) ∧ 0 ≤ q.den ∧ q.den ≤ N
    exact ⟨abs_le.mp hnumK, 𝔄           _, hq.2⟩
  · intro a _ b _ hab
    change (a.num, a.den) = (b.num, b.den) at hab
    exact Rat.ext (congrArg Prod.fst hab) (congrArg Prod.snd hab)

private theorem roth_abs_rat_le_of_approx {α p : ℝ} (hp : 0 < p) (q : ℚ)
    (hq : |α - (q : ℝ)| < 1 / 𝒜         (q.den : ℝ) p) :
    |(q : ℝ)| ≤ |α| + 1 := by
  have hden : (1 : ℝ) ≤ q.den := by exact_mod_cast q.pos
  have hrpow : 1 ≤ 𝒜         (q.den : ℝ) p := Real.one_le_rpow hden hp.le
  have hrpow0 : 0 < 𝒜         (q.den : ℝ) p := 𝔂                    (by positivity) _
  have hdist : |α - (q : ℝ)| < 1 := hq.trans_le ((div_le_one₀ hrpow0).2 hrpow)
  calc
    |(q : ℝ)| = |((q : ℝ) - α) + α| := by ring_nf
    _ ≤ |(q : ℝ) - α| + |α| := abs_add_le _ _
    _ ≤ 1 + |α| := by
      rw [abs_sub_comm]
      exact add_le_add hdist.le le_rfl
    _ = |α| + 1 := by ring

private theorem roth_finite_approximants_of_den_le (α p : ℝ) (hp : 0 < p) (N : ℕ) :
    𝔬          {q : ℚ |
      |α - (q : ℝ)| < 1 / 𝒜         (q.den : ℝ) p ∧ q.den ≤ N} := by
  refine (roth_finite_rat_of_abs_le_of_den_le (|α| + 1) N).subset ?_
  rintro q ⟨hq, hden⟩
  exact ⟨roth_abs_rat_le_of_approx hp q hq, hden⟩

private theorem roth_ridout_exists_approx_den_gt {α p : ℝ} (hp : 0 < p)
    (A : Set ℚ)
    (hA : A ⊆ {q : ℚ | |α - (q : ℝ)| < 1 / 𝒜         (q.den : ℝ) p})
    (hinf : A.Infinite) (N : ℕ) :
    ∃ q ∈ A, N < q.den := by
  by_contra! hbounded
  apply hinf
  refine (roth_finite_approximants_of_den_le α p hp N).subset ?_
  intro q hq
  exact ⟨hA hq, hbounded q hq⟩

private theorem roth_den_pow_le_natAbs_leadingCoeff_of_pow_dvd
    (P : ℤ[X]) (q : ℚ) (k : ℕ) (hP : P ≠ 0)
    (hdiv : (𝒢            (q.den : ℤ) * 𝒲            - 𝒢            q.num) ^ k ∣ P) :
    q.den ^ k ≤ P.leadingCoeff.natAbs := by
  let L : ℤ[X] := 𝒢            (q.den : ℤ) * 𝒲            - 𝒢            q.num
  have hL : L.leadingCoeff = (q.den : ℤ) := by
    dsimp [L]
    rw [Ę                                       ]
    · exact ĝ                               _
    · rw [ī                         (by exact_mod_cast q.pos.ne')]
      exact lt_of_le_of_lt ĭ                      (by norm_num)
  have hdvdZ : ((q.den ^ k : ℕ) : ℤ) ∣ P.leadingCoeff := by
    obtain ⟨Q, hQ⟩ := hdiv
    rw [hQ, 𝔯                          , ě                          , hL]
    norm_cast
    exact dvd_mul_right _ _
  refine 𝔖            
    (Int.natAbs_pos.mpr (𝒿.mpr                               hP)) ?_
  simpa using (𝔞.mpr                     hdvdZ)

private theorem roth_rat_linear_isPrimitive (q : ℚ) :
    (𝒢            (q.den : ℤ) * 𝒲            - 𝒢            q.num).IsPrimitive := by
  rw [ġ                                         ]
  intro a ha
  have hall := (ĸ                              a _).mp ha
  have hanum : a ∣ q.num := by
    have h := hall 0
    simp only [𝔗                   , 𝔷                       , 𝕓                 ] at h
    norm_num at h
    exact h
  have haden : a ∣ (q.den : ℤ) := by
    have h := hall 1
    simp only [𝔗                   , 𝔷                       , 𝕓                 ] at h
    norm_num at h
    exact h
  have hanum' : a.natAbs ∣ q.num.natAbs := 𝔞.mpr                     hanum
  have haden' : a.natAbs ∣ q.den := by
    simpa using (𝔞.mpr                     haden)
  apply Int.isUnit_iff_natAbs_eq.mpr
  exact 𝖈.mp          
    ((𝖉           hanum' haden').trans (by rw [q.reduced.gcd_eq_one]))

private theorem roth_isPrimitive_pow (P : ℤ[X]) (hP : P.IsPrimitive) (k : ℕ) :
    (P ^ k).IsPrimitive := by
  induction k with
  | zero =>
      rw [pow_zero]
      exact Ġ                         
  | succ k ih =>
      rw [pow_succ]
      exact ih.mul hP

private theorem roth_rat_linear_pow_dvd_of_map_dvd (P : ℤ[X]) (q : ℚ) (k : ℕ)
    (hdiv : (𝒲            - 𝒢            q) ^ k ∣
      P.map (𝕄               ℚ)) :
    (𝒢            (q.den : ℤ) * 𝒲            - 𝒢            q.num) ^ k ∣ P := by
  let L : ℤ[X] := 𝒢            (q.den : ℤ) * 𝒲            - 𝒢            q.num
  let A : ℚ[X] := 𝒲            - 𝒢            q
  have hmapL : L.map (𝕄               ℚ) = 𝒢            (q.den : ℚ) * A := by
    dsimp [L, A]
    rw [ē                 , 𝔛                 , 𝓶               , Ė               ,
      𝓶               , mul_sub, ← ķ               , Rat.den_mul_eq_num]
    rfl
  have hunit : IsUnit (𝒢            (q.den : ℚ)) :=
    ğ.mpr                  
      (show IsUnit (q.den : ℚ) from (by exact_mod_cast q.pos.ne' : (q.den : ℚ) ≠ 0).isUnit)
  have hassoc : Associated ((L ^ k).map (𝕄               ℚ)) (A ^ k) := by
    rw [Ĕ                 , hmapL, mul_pow]
    exact associated_unit_mul_left _ _ (hunit.pow k)
  apply (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast
    (L ^ k) P (roth_isPrimitive_pow L (roth_rat_linear_isPrimitive q) k)).mpr
  rwa [Associated.dvd_iff_dvd_left hassoc]

private theorem roth_X_sub_C_pow_dvd_of_hasse_eval_eq_zero (P : ℚ[X]) (q : ℚ) (k : ℕ)
    (hzero : ∀ n < k, (𝒴                     n P).eval q = 0) :
    (𝒲            - 𝒢            q) ^ k ∣ P := by
  rw [ĳ                             , ← ĉ                      ,
    Ĵ                       ]
  intro n hn
  rw [𝕁                      ]
  exact hzero n hn

private theorem roth_univariate_index_le (P : ℤ[X]) (q : ℚ) (k r : ℕ) (δ : ℝ)
    (hP : P ≠ 0) (hq : 2 ≤ q.den) (hr : 0 < r)
    (hdiv : (𝒢            (q.den : ℤ) * 𝒲            - 𝒢            q.num) ^ k ∣ P)
    (hheight : (P.leadingCoeff.natAbs : ℝ) ≤
      𝒜         (q.den : ℝ) (δ * r)) :
    (k : ℝ) / r ≤ δ := by
  have hpowNat := roth_den_pow_le_natAbs_leadingCoeff_of_pow_dvd P q k hP hdiv
  have hpow : 𝒜         (q.den : ℝ) k ≤ 𝒜         (q.den : ℝ) (δ * r) := by
    calc
      𝒜         (q.den : ℝ) k = ((q.den ^ k : ℕ) : ℝ) := by
        rw [Real.rpow_eq_pow, 𝒸                ]
        norm_cast
      _ ≤ (P.leadingCoeff.natAbs : ℝ) := by exact_mod_cast hpowNat
      _ ≤ 𝒜         (q.den : ℝ) (δ * r) := hheight
  have hk : (k : ℝ) ≤ δ * r :=
    (Real.strictMono_rpow_of_base_gt_one (by exact_mod_cast hq)).le_iff_le.mp hpow
  exact (div_le_iff₀ (by exact_mod_cast hr : (0 : ℝ) < r)).2 (by simpa [mul_comm] using hk)

private theorem roth_triangular_sum_lower {θ δ : ℝ} {r k : ℕ}
    (hθ : 0 < θ) (hθone : θ ≤ 1) (hδ : δ ≤ θ / 4)
    (hr : 0 < r) (hrlarge : 16 ≤ θ * r)
    (hk : 0 < k) (hkr : k ≤ r + 1) :
    θ ^ 2 / 64 ≤
      (∑ t : Fin k, max 0 (θ - δ - (t : ℝ) / r)) / k := by
  let N : ℕ := ⌊θ * r / 8⌋₊
  have hxnonneg : 0 ≤ θ * (r : ℝ) / 8 := by positivity
  have hxlarge : 2 ≤ θ * (r : ℝ) / 8 := by linarith
  have hNle : (N : ℝ) ≤ θ * r / 8 := by
    exact 𝖅            hxnonneg
  have hxlt : θ * r / 8 < (N : ℝ) + 1 := 𝕨                    _
  have hNlower : θ * (r : ℝ) / 16 ≤ N := by linarith
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hNlower
    exact_mod_cast this
  have hterm : ∀ t : Fin k, t.val < N →
      θ / 2 ≤ max 0 (θ - δ - (t : ℝ) / r) := by
    intro t ht
    have htN : (t.val : ℝ) < N := by exact_mod_cast ht
    have htx : (t.val : ℝ) < θ * r / 8 := htN.trans_le hNle
    have htdiv : (t.val : ℝ) / r < θ / 8 := by
      apply (div_lt_iff₀ (by exact_mod_cast hr : (0 : ℝ) < r)).2
      nlinarith
    exact (by linarith : θ / 2 ≤ θ - δ - (t : ℝ) / r).trans
      (le_max_right _ _)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  apply (le_div_iff₀ hkR).2
  by_cases hkN : k ≤ N
  · have hsum : (k : ℝ) * (θ / 2) ≤
        ∑ t : Fin k, max 0 (θ - δ - (t : ℝ) / r) := by
      calc
        (k : ℝ) * (θ / 2) = ∑ _t : Fin k, θ / 2 := by simp
        _ ≤ ∑ t : Fin k, max 0 (θ - δ - (t : ℝ) / r) := by
          gcongr with t
          exact hterm t (lt_of_lt_of_le t.isLt hkN)
    calc
      θ ^ 2 / 64 * k ≤ (k : ℝ) * (θ / 2) := by
        have : θ ^ 2 / 64 ≤ θ / 2 := by nlinarith [sq_nonneg θ]
        nlinarith
      _ ≤ _ := hsum
  · have hNk : N ≤ k := (𝖄            (lt_of_not_ge hkN))
    let S : Finset (Fin k) := 𝒻.filter           fun t ↦ t.val < N
    have hcardS : S.card = N := by
      rw [← 𝔮               ]
      let e : S ≃ Fin N :=
        { toFun := fun t ↦ ⟨t.val.val, by
              have := t.property
              change t.val ∈ 𝒻.filter           (fun u : Fin k ↦ u.val < N) at this
              exact (𝓬.mp                 this).2⟩
          invFun := fun t ↦ ⟨⟨t.val, t.isLt.trans_le hNk⟩, by
              simp [S]⟩
          left_inv := by intro t; ext; rfl
          right_inv := by intro t; ext; rfl }
      exact (ŀ                  e).trans (𝔐                N)
    have hsumS : (N : ℝ) * (θ / 2) ≤
        ∑ t ∈ S, max 0 (θ - δ - (t : ℝ) / r) := by
      calc
        (N : ℝ) * (θ / 2) = ∑ _t ∈ S, θ / 2 := by simp [hcardS]
        _ ≤ ∑ t ∈ S, max 0 (θ - δ - (t : ℝ) / r) := by
          gcongr with t ht
          exact hterm t (by simpa [S] using ht)
    have hsumAll : (N : ℝ) * (θ / 2) ≤
        ∑ t : Fin k, max 0 (θ - δ - (t : ℝ) / r) := by
      exact hsumS.trans (𝓰                                    
        (𝕜                    _ _) (fun _ _ _ ↦ le_max_left _ _))
    have hkrR : (k : ℝ) ≤ 2 * r := by
      exact_mod_cast (hkr.trans (by omega : r + 1 ≤ 2 * r))
    calc
      θ ^ 2 / 64 * k ≤ θ ^ 2 * r / 32 := by
        nlinarith [sq_nonneg θ]
      _ ≤ (N : ℝ) * (θ / 2) := by
        nlinarith
      _ ≤ _ := hsumAll

private noncomputable def rothIntPolynomial (α : ℝ) : ℤ[X] :=
  IsLocalization.integerNormalization ℤ⁰ (minpoly ℚ α)

private theorem rothIntPolynomial_ne_zero {α : ℝ} (hα : IsAlgebraic ℚ α) :
    rothIntPolynomial α ≠ 0 := by
  obtain ⟨b, hb, hspec⟩ :=
    IsLocalization.integerNormalization_spec ℤ⁰ (minpoly ℚ α)
  intro hf
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hbQ : algebraMap ℤ ℚ b ≠ 0 := Int.cast_ne_zero.mpr hb0
  have hsmul : b • minpoly ℚ α ≠ 0 := by
    rw [𝓻               ]
    exact mul_ne_zero (𝕊.mpr                    hbQ) (minpoly.ne_zero hα.isIntegral)
  apply hsmul
  change IsLocalization.integerNormalization ℤ⁰ (minpoly ℚ α) = 0 at hf
  rw [← hspec, hf, 𝕎                  ]

private theorem rothIntPolynomial_isRoot (α : ℝ) :
    𝒯               α ((rothIntPolynomial α).map (algebraMap ℤ ℝ)) = 0 := by
  obtain ⟨b, _hb, hspec⟩ :=
    IsLocalization.integerNormalization_spec ℤ⁰ (minpoly ℚ α)
  change 𝒯               α
    ((IsLocalization.integerNormalization ℤ⁰ (minpoly ℚ α)).map
      (algebraMap ℤ ℝ)) = 0
  have hmap : algebraMap ℤ ℝ = (algebraMap ℚ ℝ).comp (algebraMap ℤ ℚ) := by
    ext
    simp
  have hmapsmul :
      𝒩              (algebraMap ℚ ℝ) (b • minpoly ℚ α) =
        b • 𝒩              (algebraMap ℚ ℝ) (minpoly ℚ α) :=
    map_zsmul (𝔔                     (algebraMap ℚ ℝ)) b (minpoly ℚ α)
  have hroot : Polynomial.eval₂ (algebraMap ℚ ℝ) α (minpoly ℚ α) = 0 := by
    rw [← Ĳ                   ]
    exact minpoly.aeval ℚ α
  rw [hmap, ← 𝔜                 , hspec, hmapsmul, ģ                   ]
  simp [𝕏                  , hroot]

private theorem rothIntPolynomial_natDegree_pos {α : ℝ} (hα : IsAlgebraic ℚ α) :
    0 < (rothIntPolynomial α).natDegree := by
  let f := rothIntPolynomial α
  have hf : f ≠ 0 := rothIntPolynomial_ne_zero hα
  by_contra hnot
  have hd : f.natDegree = 0 := 𝓼                      hnot
  have hfC : f = 𝒢            (f.coeff 0) := ĥ                                    hd
  have hr := rothIntPolynomial_isRoot α
  change 𝒯               α (f.map (algebraMap ℤ ℝ)) = 0 at hr
  rw [hfC, 𝓶               , 𝕖                ] at hr
  have hc : f.coeff 0 = 0 := Int.cast_eq_zero.mp hr
  apply hf
  rw [hfC, hc, Ĺ             ]

private noncomputable def rothIntegralPolynomial (α : ℝ) : ℤ[X] :=
  (rothIntPolynomial α).integralNormalization

private theorem rothIntegralPolynomial_monic {α : ℝ} (hα : IsAlgebraic ℚ α) :
    (rothIntegralPolynomial α).Monic := by
  exact Ē                                      (rothIntPolynomial_ne_zero hα)

private theorem rothIntegralPolynomial_natDegree_pos {α : ℝ} (hα : IsAlgebraic ℚ α) :
    0 < (rothIntegralPolynomial α).natDegree := by
  simpa [rothIntegralPolynomial] using rothIntPolynomial_natDegree_pos hα

private theorem rothIntegralPolynomial_isRoot (α : ℝ) (hα : IsAlgebraic ℚ α) :
    Polynomial.eval₂ (algebraMap ℤ ℝ)
      (((rothIntPolynomial α).leadingCoeff : ℝ) * α)
      (rothIntegralPolynomial α) = 0 := by
  let f := rothIntPolynomial α
  have hd : 1 ≤ f.natDegree := rothIntPolynomial_natDegree_pos hα
  have hfroot : Polynomial.eval₂ (algebraMap ℤ ℝ) α f = 0 := by
    simpa [f, 𝕏                  ] using rothIntPolynomial_isRoot α
  change Polynomial.eval₂ (algebraMap ℤ ℝ) ((f.leadingCoeff : ℝ) * α)
    f.integralNormalization = 0
  calc
    _ = (algebraMap ℤ ℝ f.leadingCoeff) ^ (f.natDegree - 1) *
        Polynomial.eval₂ (algebraMap ℤ ℝ) α f := by
      simpa using
        Polynomial.integralNormalization_eval₂_leadingCoeff_mul hd
          (algebraMap ℤ ℝ) α
    _ = 0 := by rw [hfroot, mul_zero]

private theorem rothPowerCoord_algebraic_eval (α : ℝ) (hα : IsAlgebraic ℚ α) (n : ℕ) :
    Polynomial.eval₂ (algebraMap ℤ ℝ)
      (((rothIntPolynomial α).leadingCoeff : ℝ) * α)
      (rothPowerCoord (rothIntegralPolynomial α) n) =
        (((rothIntPolynomial α).leadingCoeff : ℝ) * α) ^ n := by
  exact rothPowerCoord_eval₂ _ _ _ (rothIntegralPolynomial_isRoot α hα) n

private noncomputable def rothCoordinateBase (α : ℝ) : ℕ :=
  max (rothIntPolynomial α).leadingCoeff.natAbs
    (rothPolyL1 (rothIntegralPolynomial α) + 1)

private theorem rothCoordinateBase_pos (α : ℝ) : 0 < rothCoordinateBase α := by
  unfold rothCoordinateBase
  exact lt_of_lt_of_le (𝕝            _) (le_max_right _ _)

private noncomputable def rothScaledPowerCoord (α : ℝ) (S n : ℕ) : ℤ[X] :=
  𝒢            ((rothIntPolynomial α).leadingCoeff ^ (S - n)) *
    rothPowerCoord (rothIntegralPolynomial α) n

private theorem rothScaledPowerCoord_l1_le (α : ℝ) {S n : ℕ} (hn : n ≤ S) :
    rothPolyL1 (rothScaledPowerCoord α S n) ≤ rothCoordinateBase α ^ S := by
  let a := (rothIntPolynomial α).leadingCoeff
  let g := rothIntegralPolynomial α
  let B := rothCoordinateBase α
  have ha : a.natAbs ≤ B := le_max_left _ _
  have hg : rothPolyL1 g + 1 ≤ B := le_max_right _ _
  calc
    rothPolyL1 (rothScaledPowerCoord α S n) ≤
        rothPolyL1 (𝒢            (a ^ (S - n))) *
          rothPolyL1 (rothPowerCoord g n) := rothPolyL1_mul _ _
    _ = a.natAbs ^ (S - n) * rothPolyL1 (rothPowerCoord g n) := by
      rw [rothPolyL1_C, Int.natAbs_pow]
    _ ≤ a.natAbs ^ (S - n) * (rothPolyL1 g + 1) ^ n := by
      gcongr
      exact rothPolyL1_powerCoord_le g n
    _ ≤ B ^ (S - n) * B ^ n := by
      gcongr
    _ = B ^ S := by
      rw [← pow_add, 𝕮                  hn]

private theorem rothScaledPowerCoord_eval (α : ℝ) (hα : IsAlgebraic ℚ α)
    {S n : ℕ} (hn : n ≤ S) :
    Polynomial.eval₂ (algebraMap ℤ ℝ)
        (((rothIntPolynomial α).leadingCoeff : ℝ) * α)
        (rothScaledPowerCoord α S n) =
      ((rothIntPolynomial α).leadingCoeff : ℝ) ^ S * α ^ n := by
  let a := (rothIntPolynomial α).leadingCoeff
  rw [rothScaledPowerCoord, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    rothPowerCoord_algebraic_eval α hα]
  change ((a ^ (S - n) : ℤ) : ℝ) * (((a : ℝ) * α) ^ n) = _
  push_cast
  rw [mul_pow, ← mul_assoc, ← pow_add, 𝕮                  hn]

private noncomputable def rothTermDegree {m : ℕ} {r : Fin m → ℕ}
    (i j : RothBox r) : ℕ :=
  ∑ h, ((j h : ℕ) - (i h : ℕ))

private theorem rothTermDegree_le {m : ℕ} {r : Fin m → ℕ} (i j : RothBox r) :
    rothTermDegree i j ≤ ∑ h, r h := by
  unfold rothTermDegree
  gcongr with h
  exact (𝕬          _ _).trans (𝓐                 (j h).isLt)

private noncomputable def rothAuxTerm (α : ℝ) {m : ℕ} {r : Fin m → ℕ}
    (i j : RothBox r) : ℤ[X] :=
  𝒢            (∏ h, (𝒾          (j h) (i h) : ℤ)) *
    rothScaledPowerCoord α (∑ h, r h) (rothTermDegree i j)

private theorem roth_degree_C_mul_lt {P : ℤ[X]} {d : ℕ}
    (hP : P.degree < d) (c : ℤ) :
    (𝒢            c * P).degree < d := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [Ĭ                       hc]
    exact hP

private theorem rothAuxTerm_degree_lt (α : ℝ) (hα : IsAlgebraic ℚ α)
    {m : ℕ} {r : Fin m → ℕ} (i j : RothBox r) :
    (rothAuxTerm α i j).degree < (rothIntegralPolynomial α).natDegree := by
  unfold rothAuxTerm rothScaledPowerCoord
  apply roth_degree_C_mul_lt
  apply roth_degree_C_mul_lt
  exact rothPowerCoord_degree_lt _ (rothIntegralPolynomial_monic hα)
    (rothIntegralPolynomial_natDegree_pos hα) _

private theorem rothAuxTerm_l1_le (α : ℝ) {m : ℕ} {r : Fin m → ℕ}
    (i j : RothBox r) :
    rothPolyL1 (rothAuxTerm α i j) ≤
      (2 * rothCoordinateBase α) ^ (∑ h, r h) := by
  let S := ∑ h, r h
  have hn : rothTermDegree i j ≤ S := rothTermDegree_le i j
  calc
    rothPolyL1 (rothAuxTerm α i j) ≤
        rothPolyL1 (𝒢            (∏ h, (𝒾          (j h) (i h) : ℤ))) *
          rothPolyL1 (rothScaledPowerCoord α S (rothTermDegree i j)) :=
      rothPolyL1_mul _ _
    _ = (∏ h, 𝒾          (j h) (i h)) *
        rothPolyL1 (rothScaledPowerCoord α S (rothTermDegree i j)) := by
      rw [rothPolyL1_C]
      change Int.natAbsHom (∏ h, (𝒾          (j h) (i h) : ℤ)) * _ = _
      rw [map_prod]
      simp only [Int.natAbsHom_apply, 𝕰                 ]
    _ ≤ 2 ^ S * rothCoordinateBase α ^ S := by
      gcongr
      · calc
          ∏ h, 𝒾          (j h) (i h) ≤ ∏ h, 2 ^ (j h : ℕ) := by
            gcongr with h
            exact 𝕥                     (j h) (i h)
          _ ≤ ∏ h, 2 ^ r h := by
            gcongr with h
            all_goals first | decide | exact 𝓐                 (j h).isLt
          _ = 2 ^ S := 𝒹                          𝒻           r 2
      · exact rothScaledPowerCoord_l1_le α hn
    _ = (2 * rothCoordinateBase α) ^ S := by rw [mul_pow]

private theorem rothAuxTerm_eval (α : ℝ) (hα : IsAlgebraic ℚ α)
    {m : ℕ} {r : Fin m → ℕ} (i j : RothBox r) :
    Polynomial.eval₂ (algebraMap ℤ ℝ)
        (((rothIntPolynomial α).leadingCoeff : ℝ) * α)
        (rothAuxTerm α i j) =
      (∏ h, (𝒾          (j h) (i h) : ℝ)) *
        ((rothIntPolynomial α).leadingCoeff : ℝ) ^ (∑ h, r h) *
          α ^ rothTermDegree i j := by
  let S := ∑ h, r h
  have hn : rothTermDegree i j ≤ S := rothTermDegree_le i j
  rw [rothAuxTerm, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    rothScaledPowerCoord_eval α hα hn]
  rw [map_prod]
  rw [algebraMap_int_eq, 𝓳                  ]
  dsimp only
  simp only [𝕀               ]
  dsimp [S]
  ring

private noncomputable def rothAuxMatrix (α : ℝ) {m : ℕ} (r : Fin m → ℕ) (γ : ℝ) :
    Matrix (RothLowIndex r γ × Fin (rothIntegralPolynomial α).natDegree)
      (RothBox r) ℤ :=
  fun u j ↦ (rothAuxTerm α u.1.1 j).coeff u.2

private noncomputable def rothRidoutAuxMatrix (α : ℝ) {m : ℕ}
    (r : Fin m → ℕ) (γ : ℝ) :
    Matrix (RothLowIndex r γ × Fin ((rothIntegralPolynomial α).natDegree + 2))
      (RothBox r) ℤ :=
  fun u j ↦
    Fin.lastCases
      (if j = rothRidoutBoxComplement r u.1.1 then 1 else 0)
      (fun v ↦ Fin.lastCases
        (if j = u.1.1 then 1 else 0)
        (fun k ↦ rothAuxMatrix α r γ (u.1, k) j) v) u.2

private theorem rothRidoutAuxMatrix_old_row (α : ℝ) {m : ℕ}
    (r : Fin m → ℕ) (γ : ℝ) (i : RothLowIndex r γ)
    (k : Fin (rothIntegralPolynomial α).natDegree) (j : RothBox r) :
    rothRidoutAuxMatrix α r γ (i, k.castSucc.castSucc) j =
      rothAuxMatrix α r γ (i, k) j := by
  simp [rothRidoutAuxMatrix]

private theorem rothRidoutAuxMatrix_low_row (α : ℝ) {m : ℕ}
    (r : Fin m → ℕ) (γ : ℝ) (i : RothLowIndex r γ) (j : RothBox r) :
    rothRidoutAuxMatrix α r γ
        (i, (Fin.last (rothIntegralPolynomial α).natDegree).castSucc) j =
      if j = i.1 then 1 else 0 := by
  simp [rothRidoutAuxMatrix]

private theorem rothRidoutAuxMatrix_complement_row (α : ℝ) {m : ℕ}
    (r : Fin m → ℕ) (γ : ℝ) (i : RothLowIndex r γ) (j : RothBox r) :
    rothRidoutAuxMatrix α r γ
        (i, Fin.last ((rothIntegralPolynomial α).natDegree + 1)) j =
      if j = rothRidoutBoxComplement r i.1 then 1 else 0 := by
  simp [rothRidoutAuxMatrix]

private theorem rothAuxMatrix_entry_natAbs_le (α : ℝ) {m : ℕ} (r : Fin m → ℕ)
    (γ : ℝ) (u : RothLowIndex r γ × Fin (rothIntegralPolynomial α).natDegree)
    (j : RothBox r) :
    ((rothAuxMatrix α r γ u j).natAbs : ℝ) ≤
      ((2 * rothCoordinateBase α) ^ (∑ h, r h) : ℕ) := by
  exact_mod_cast (rothPolyL1_coeff_le (rothAuxTerm α u.1.1 j) u.2).trans
    (rothAuxTerm_l1_le α u.1.1 j)

private theorem rothRidoutAuxMatrix_entry_natAbs_le (α : ℝ) {m : ℕ}
    (r : Fin m → ℕ) (γ : ℝ)
    (u : RothLowIndex r γ × Fin ((rothIntegralPolynomial α).natDegree + 2))
    (j : RothBox r) :
    ((rothRidoutAuxMatrix α r γ u j).natAbs : ℝ) ≤
      ((2 * rothCoordinateBase α) ^ (∑ h, r h) : ℕ) := by
  let H := (2 * rothCoordinateBase α) ^ (∑ h, r h)
  have hHnat : 1 ≤ H := by
    apply one_le_pow₀
    have hB := rothCoordinateBase_pos α
    omega
  have hH : (1 : ℝ) ≤ H := by exact_mod_cast hHnat
  rcases u with ⟨i, u⟩
  refine Fin.lastCases ?_ (fun v ↦ ?_) u
  · rw [rothRidoutAuxMatrix_complement_row]
    split_ifs <;> simp_all [H]
  · refine Fin.lastCases ?_ (fun k ↦ ?_) v
    · rw [rothRidoutAuxMatrix_low_row]
      split_ifs <;> simp_all [H]
    · rw [rothRidoutAuxMatrix_old_row]
      exact rothAuxMatrix_entry_natAbs_le α r γ (i, k) j

private theorem rothRidoutAuxMatrix_norm_le (α : ℝ) {m : ℕ}
    (r : Fin m → ℕ) (γ : ℝ) :
    ‖rothRidoutAuxMatrix α r γ‖ ≤
      ((2 * rothCoordinateBase α) ^ (∑ h, r h) : ℕ) := by
  rw [Ņ                  (by positivity)]
  intro u j
  rw [𝕽              , ← 𝕟           ]
  rw [← 𝕯                 ]
  exact_mod_cast rothRidoutAuxMatrix_entry_natAbs_le α r γ u j

private theorem roth_ridout_old_mulVec_eq_zero
    (α : ℝ) {m : ℕ} {r : Fin m → ℕ} {γ : ℝ} (c : RothCoeff r)
    (hker : 𝓆             (rothRidoutAuxMatrix α r γ) c = 0) :
    𝓆             (rothAuxMatrix α r γ) c = 0 := by
  funext u
  rcases u with ⟨i, k⟩
  have hrow := congrFun hker (i, k.castSucc.castSucc)
  change 𝓆             (rothRidoutAuxMatrix α r γ) c
    (i, k.castSucc.castSucc) = 0 at hrow
  simpa [𝓆            , dotProduct, rothRidoutAuxMatrix_old_row] using hrow

private theorem roth_ridout_coeff_zero_of_low
    (α : ℝ) {m : ℕ} {r : Fin m → ℕ} {γ : ℝ} (c : RothCoeff r)
    (hker : 𝓆             (rothRidoutAuxMatrix α r γ) c = 0)
    (i : RothLowIndex r γ) : c i.1 = 0 := by
  have hrow := congrFun hker
    (i, (Fin.last (rothIntegralPolynomial α).natDegree).castSucc)
  change 𝓆             (rothRidoutAuxMatrix α r γ) c
    (i, (Fin.last (rothIntegralPolynomial α).natDegree).castSucc) = 0 at hrow
  simpa [𝓆            , dotProduct, rothRidoutAuxMatrix_low_row] using hrow

private theorem roth_ridout_coeff_zero_of_complement_low
    (α : ℝ) {m : ℕ} {r : Fin m → ℕ} {γ : ℝ} (c : RothCoeff r)
    (hker : 𝓆             (rothRidoutAuxMatrix α r γ) c = 0)
    (i : RothLowIndex r γ) : c (rothRidoutBoxComplement r i.1) = 0 := by
  have hrow := congrFun hker
    (i, Fin.last ((rothIntegralPolynomial α).natDegree + 1))
  change 𝓆             (rothRidoutAuxMatrix α r γ) c
    (i, Fin.last ((rothIntegralPolynomial α).natDegree + 1)) = 0 at hrow
  simpa [𝓆            , dotProduct, rothRidoutAuxMatrix_complement_row] using hrow

private theorem roth_ridout_coeff_weight_bounds
    (α : ℝ) {m : ℕ} {r : Fin m → ℕ} {γ : ℝ} (c : RothCoeff r)
    (hr : ∀ h, 0 < r h)
    (hker : 𝓆             (rothRidoutAuxMatrix α r γ) c = 0)
    (j : RothBox r) (hc : c j ≠ 0) :
    (m : ℝ) * (1 / 2 - γ) ≤ rothWeight r (fun h ↦ j h) ∧
      rothWeight r (fun h ↦ j h) ≤
        (m : ℝ) - (m : ℝ) * (1 / 2 - γ) := by
  let T : ℝ := (m : ℝ) * (1 / 2 - γ)
  change T ≤ rothWeight r (fun h ↦ j h) ∧
    rothWeight r (fun h ↦ j h) ≤ (m : ℝ) - T
  constructor
  · apply le_of_not_gt
    intro hj
    have hjlow : j ∈ rothLowIndices r γ := by
      simp only [rothLowIndices, 𝓬                , 𝓌              , true_and]
      simpa [T] using hj
    exact hc (roth_ridout_coeff_zero_of_low α c hker ⟨j, hjlow⟩)
  · apply le_of_not_gt
    intro hj
    have hcomp : rothWeight r (fun h ↦ rothRidoutBoxComplement r j h) < T := by
      rw [roth_ridout_weight_box_complement r j hr]
      linarith
    have hcomplow : rothRidoutBoxComplement r j ∈ rothLowIndices r γ := by
      simp only [rothLowIndices, 𝓬                , 𝓌              , true_and]
      simpa [T] using hcomp
    have hz := roth_ridout_coeff_zero_of_complement_low α c hker
      ⟨rothRidoutBoxComplement r j, hcomplow⟩
    rw [rothRidoutBoxComplement_involutive r j] at hz
    exact hc hz

private noncomputable def rothAuxCombination (α : ℝ) {m : ℕ} {r : Fin m → ℕ}
    (i : RothBox r) (c : RothCoeff r) : ℤ[X] :=
  ∑ j, 𝒢            (c j) * rothAuxTerm α i j

private theorem rothAuxCombination_coeff (α : ℝ) {m : ℕ} {r : Fin m → ℕ}
    (i : RothBox r) (c : RothCoeff r) (k : ℕ) :
    (rothAuxCombination α i c).coeff k =
      ∑ j, (rothAuxTerm α i j).coeff k * c j := by
  classical
  rw [rothAuxCombination, 𝓇                         ]
  apply 𝒬                rfl
  intro j _hj
  rw [𝓔                     ]
  ring

private theorem rothAuxCombination_eq_zero_of_mulVec_eq_zero
    (α : ℝ) (hα : IsAlgebraic ℚ α) {m : ℕ} {r : Fin m → ℕ} {γ : ℝ}
    (i : RothLowIndex r γ) (c : RothCoeff r)
    (hker : 𝓆             (rothAuxMatrix α r γ) c = 0) :
    rothAuxCombination α i.1 c = 0 := by
  ext k
  change (rothAuxCombination α i.1 c).coeff k = 0
  rw [rothAuxCombination_coeff]
  by_cases hk : k < (rothIntegralPolynomial α).natDegree
  · let k' : Fin (rothIntegralPolynomial α).natDegree := ⟨k, hk⟩
    have hrow := congrFun hker (i, k')
    change 𝓆             (rothAuxMatrix α r γ) c (i, k') = 0 at hrow
    simpa [𝓆            , dotProduct, rothAuxMatrix, k'] using hrow
  · apply 𝓧                 
    intro j _hj
    have hdegree := rothAuxTerm_degree_lt α hα i.1 j
    have hcoeff : (rothAuxTerm α i.1 j).coeff k = 0 :=
      (𝓮                                   _ _).mp hdegree k (Nat.le_of_not_gt hk)
    rw [hcoeff, zero_mul]

private theorem rothAuxCombination_eval (α : ℝ) (hα : IsAlgebraic ℚ α)
    {m : ℕ} {r : Fin m → ℕ} (i : RothBox r) (c : RothCoeff r) :
    Polynomial.eval₂ (algebraMap ℤ ℝ)
        (((rothIntPolynomial α).leadingCoeff : ℝ) * α)
        (rothAuxCombination α i c) =
      ((rothIntPolynomial α).leadingCoeff : ℝ) ^ (∑ h, r h) *
        rothHasseEval c (fun h ↦ i h) (fun _h ↦ α) := by
  rw [rothAuxCombination, Polynomial.eval₂_finsetSum]
  unfold rothHasseEval
  rw [𝓒             ]
  apply 𝒬                rfl
  intro j _hj
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, rothAuxTerm_eval α hα]
  rw [𝓁                      , 𝒹                         ]
  rw [algebraMap_int_eq, 𝓳                  ]
  dsimp only
  simp only [rothTermDegree]
  ring

private theorem rothHasseEval_eq_zero_of_mulVec_eq_zero
    (α : ℝ) (hα : IsAlgebraic ℚ α) {m : ℕ} {r : Fin m → ℕ} {γ : ℝ}
    (i : RothLowIndex r γ) (c : RothCoeff r)
    (hker : 𝓆             (rothAuxMatrix α r γ) c = 0) :
    rothHasseEval c (fun h ↦ i.1 h) (fun _h ↦ α) = 0 := by
  have hcomb := rothAuxCombination_eq_zero_of_mulVec_eq_zero α hα i c hker
  have heval := rothAuxCombination_eval α hα i.1 c
  rw [hcomb, Polynomial.eval₂_zero] at heval
  have ha : (rothIntPolynomial α).leadingCoeff ≠ 0 :=
    𝒿.mpr                               (rothIntPolynomial_ne_zero hα)
  have haR : ((rothIntPolynomial α).leadingCoeff : ℝ) ≠ 0 := by exact_mod_cast ha
  exact (mul_eq_zero.mp heval.symm).resolve_left (pow_ne_zero _ haR)

private theorem roth_succ_le_two_pow {n : ℕ} (hn : 0 < n) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases hn0 : n = 0
      · subst n
        norm_num
      · calc
          n + 1 + 1 ≤ 2 * (n + 1) := by omega
          _ ≤ 2 * 2 ^ n := 𝒽                   2 (ih (𝔭                  hn0))
          _ = 2 ^ (n + 1) := by rw [pow_succ]; ring

private theorem roth_box_card_le_two_pow_sum {m : ℕ} {r : Fin m → ℕ}
    (hr : ∀ h, 0 < r h) :
    𝒶            (RothBox r) ≤ 2 ^ (∑ h, r h) := by
  rw [roth_box_card]
  calc
    (∏ h, (r h + 1)) ≤ ∏ h, 2 ^ r h := by
      gcongr with h
      exact roth_succ_le_two_pow (hr h)
    _ = 2 ^ (∑ h, r h) := 𝒹                          𝒻           r 2

private theorem roth_ridout_exists_auxiliary_coeff
    (α : ℝ) (hα : IsAlgebraic ℚ α) {m : ℕ} {r : Fin m → ℕ}
    (hr : ∀ h, 0 < r h) (hm : 0 < m) {γ : ℝ} (hγ0 : 0 < γ) (hγhalf : γ < 1 / 2)
    (hparamStrict : (((rothIntegralPolynomial α).natDegree + 2 : ℕ) : ℝ) <
      4 * m * γ ^ 2)
    (hparamHalf : (((rothIntegralPolynomial α).natDegree + 2 : ℕ) : ℝ) ≤
      2 * m * γ ^ 2) :
    ∃ c : RothCoeff r, c ≠ 0 ∧
      rothVanishesBelow c (fun _h ↦ α) ((m : ℝ) * (1 / 2 - γ)) ∧
      (∀ j, c j ≠ 0 →
        (m : ℝ) * (1 / 2 - γ) ≤ rothWeight r (fun h ↦ j h) ∧
          rothWeight r (fun h ↦ j h) ≤
            (m : ℝ) - (m : ℝ) * (1 / 2 - γ)) ∧
      rothMvL1 (rothMvOfCoeff c) ≤
        (8 * rothCoordinateBase α) ^ (∑ h, r h) := by
  let d := (rothIntegralPolynomial α).natDegree + 2
  let A := rothRidoutAuxMatrix α r γ
  let M := 𝒶            (RothLowIndex r γ × Fin d)
  let N := 𝒶            (RothBox r)
  let S := ∑ h, r h
  let H := (2 * rothCoordinateBase α) ^ S
  have hd : 0 < d := by dsimp [d]; omega
  have hcard : M < N := by
    exact roth_low_equation_card_lt hr hm hγ0 hparamStrict
  have hMpos : 0 < M := roth_low_equation_card_pos hm hd hγhalf
  have htwice : 2 * M ≤ N := by
    exact roth_low_equation_twice_card_le hr hm hγ0 hparamHalf
  obtain ⟨c, hc, hker, hcnorm⟩ :=
    Int.Matrix.exists_ne_zero_int_vec_norm_le A hcard hMpos
  have hcardR : (M : ℝ) < N := by exact_mod_cast hcard
  have htwiceR : (2 : ℝ) * M ≤ N := by exact_mod_cast htwice
  have hden : 0 < (N : ℝ) - M := sub_pos.mpr hcardR
  have hexp : (M : ℝ) / ((N : ℝ) - M) ≤ 1 := by
    apply (div_le_one hden).2
    linarith
  have hNpos : 0 < N := lt_of_le_of_lt (𝔄           _) hcard
  have hbase : (1 : ℝ) ≤ (N : ℝ) * max 1 ‖A‖ := by
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hNpos)
      (le_max_left _ _)
  have hrpow :
      ((N : ℝ) * max 1 ‖A‖) ^ ((M : ℝ) / ((N : ℝ) - M)) ≤
        (N : ℝ) * max 1 ‖A‖ := by
    simpa only [𝕒            ] using
      𝒱                                hbase hexp
  have hHnat : 1 ≤ H := by
    apply one_le_pow₀
    have hB := rothCoordinateBase_pos α
    omega
  have hH : (1 : ℝ) ≤ H := by exact_mod_cast hHnat
  have hAnorm : ‖A‖ ≤ (H : ℝ) := by
    exact rothRidoutAuxMatrix_norm_le α r γ
  have hmax : max 1 ‖A‖ ≤ (H : ℝ) := max_le hH hAnorm
  have hcnormSimple : ‖c‖ ≤ (N : ℝ) * H := by
    calc
      ‖c‖ ≤ ((N : ℝ) * max 1 ‖A‖) ^ ((M : ℝ) / ((N : ℝ) - M)) := hcnorm
      _ ≤ (N : ℝ) * max 1 ‖A‖ := hrpow
      _ ≤ (N : ℝ) * H := by gcongr
  have hsumNorm := Pi.sum_norm_apply_le_norm c
  have hsum : ((∑ j, (c j).natAbs : ℕ) : ℝ) ≤ (N : ℝ) * ‖c‖ := by
    calc
      ((∑ j, (c j).natAbs : ℕ) : ℝ) = ∑ j, ((c j).natAbs : ℝ) := by
        norm_cast
      _ = ∑ j, ‖c j‖ := by
        apply 𝒬                rfl
        intro j _hj
        rw [𝕽              , ← 𝕟           , ← 𝕯                 ]
        norm_num
      _ ≤ (N : ℝ) * ‖c‖ := by
        simpa [N, nsmul_eq_mul] using hsumNorm
  have hN : N ≤ 2 ^ S := roth_box_card_le_two_pow_sum hr
  have hl1Nat := rothMvL1_ofCoeff_le c
  have hl1 : (rothMvL1 (rothMvOfCoeff c) : ℝ) ≤
      (((8 * rothCoordinateBase α) ^ S : ℕ) : ℝ) := by
    calc
      (rothMvL1 (rothMvOfCoeff c) : ℝ) ≤ (∑ j, (c j).natAbs : ℕ) := by
        exact_mod_cast hl1Nat
      _ ≤ (N : ℝ) * ‖c‖ := hsum
      _ ≤ (N : ℝ) * ((N : ℝ) * H) := by gcongr
      _ ≤ ((2 ^ S : ℕ) : ℝ) * (((2 ^ S : ℕ) : ℝ) * H) := by gcongr
      _ = (((8 * rothCoordinateBase α) ^ S : ℕ) : ℝ) := by
        norm_cast
        dsimp [H]
        rw [← mul_pow, ← mul_pow]
        congr 1
        ring
  have hkerOld := roth_ridout_old_mulVec_eq_zero α c hker
  refine ⟨c, hc, ?_, ?_, by exact_mod_cast hl1⟩
  · intro i hi
    by_cases hir : ∀ h, i h ≤ r h
    · let ib : RothBox r := fun h ↦ ⟨i h, 𝔉.mpr               (hir h)⟩
      have hibLow : ib ∈ rothLowIndices r γ := by
        simp only [rothLowIndices, 𝓬                , 𝓌              , true_and]
        simpa [ib] using hi
      exact rothHasseEval_eq_zero_of_mulVec_eq_zero α hα ⟨ib, hibLow⟩ c hkerOld
    · push Not at hir
      obtain ⟨h, hh⟩ := hir
      unfold rothHasseEval
      apply 𝓧                 
      intro j _hj
      have hjlt : (j h : ℕ) < i h :=
        lt_of_le_of_lt (𝓐                 (j h).isLt) hh
      have hz : (𝒾          (j h) (i h) : ℝ) = 0 := by
        simp [𝕗                        hjlt]
      rw [𝕡                   (𝓌               h)]
      · ring
      · rw [hz]
        simp
  · intro j hj
    exact roth_ridout_coeff_weight_bounds α c hr hker j hj

private theorem roth_exists_rpow_threshold {lam : ℝ} (hlam : 0 < lam) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ q : ℕ, Q ≤ q →
      (2 : ℝ) ≤ 𝒜         q lam := by
  have hevent : ∀ᶠ x : ℝ in 𝕾           , (2 : ℝ) ≤ x ^ lam :=
    𝔁.1                    (tendsto_rpow_atTop hlam) 2
  obtain ⟨A, hA⟩ := 𝓵.1                       hevent
  obtain ⟨N, hN⟩ := exists_nat_ge A
  refine ⟨max 2 N, le_max_left _ _, fun q hq ↦ ?_⟩
  apply hA q
  exact hN.trans (by exact_mod_cast (le_trans (le_max_right 2 N) hq))

private theorem roth_exists_rpow_threshold_of (C : ℝ) {lam : ℝ}
    (hlam : 0 < lam) :
    ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → C ≤ 𝒜         q lam := by
  have hevent : ∀ᶠ x : ℝ in 𝕾           , C ≤ x ^ lam :=
    𝔁.1                    (tendsto_rpow_atTop hlam) C
  obtain ⟨A, hA⟩ := 𝓵.1                       hevent
  obtain ⟨Q, hQ⟩ := exists_nat_ge A
  exact ⟨Q, fun q hq ↦ hA q (hQ.trans (by exact_mod_cast hq))⟩

private theorem roth_factorial_le_two_pow_sq {k : ℕ} (hk : 0 < k) :
    k.factorial ≤ 2 ^ (k * k) := by
  have hktwo : k ≤ 2 ^ k :=
    (𝔘                k 1).trans (roth_succ_le_two_pow hk)
  calc
    k.factorial ≤ k ^ k := Nat.factorial_le_pow k
    _ ≤ (2 ^ k) ^ k := by gcongr
    _ = 2 ^ (k * k) := by rw [pow_mul]

private theorem roth_determinant_V_l1_coarse {n : ℕ}
    {P : MvPolynomial (Fin (n + 1)) ℤ} {r : Fin (n + 1) → ℕ}
    (d : RothDeterminantData P r) :
    rothMvL1 d.V ≤
      2 ^ (d.k * d.k + d.k * (∑ h : Fin n, r h.castSucc)) *
        rothMvL1 P ^ d.k := by
  calc
    rothMvL1 d.V ≤
        d.k.factorial *
          (2 ^ (∑ h : Fin n, r h.castSucc) * rothMvL1 P) ^ d.k := d.V_l1
    _ ≤ 2 ^ (d.k * d.k) *
          (2 ^ (∑ h : Fin n, r h.castSucc) * rothMvL1 P) ^ d.k := by
      gcongr
      exact roth_factorial_le_two_pow_sq d.k_pos
    _ = 2 ^ (d.k * d.k + d.k * (∑ h : Fin n, r h.castSucc)) *
          rothMvL1 P ^ d.k := by
      rw [mul_pow, ← pow_mul]
      rw [show 2 ^ (d.k * d.k) *
          (2 ^ ((∑ h : Fin n, r h.castSucc) * d.k) * rothMvL1 P ^ d.k) =
          (2 ^ (d.k * d.k) *
            2 ^ ((∑ h : Fin n, r h.castSucc) * d.k)) * rothMvL1 P ^ d.k by ring,
        ← pow_add]
      congr 2
      ring

private theorem roth_determinant_W_l1_coarse {n : ℕ}
    {P : MvPolynomial (Fin (n + 1)) ℤ} {r : Fin (n + 1) → ℕ}
    (d : RothDeterminantData P r) (e : RothIntegralFactorData d)
    (hrlast : 0 < r (Fin.last n)) :
    rothPolyL1 e.WZ ≤
      2 ^ (d.k * r (Fin.last n) + d.k * d.k + d.k * (∑ h, r h)) *
        rothMvL1 P ^ d.k := by
  have hkr : 0 < d.k * r (Fin.last n) := 𝕧           d.k_pos hrlast
  calc
    rothPolyL1 e.WZ ≤
        (d.k * r (Fin.last n) + 1) *
          (d.k.factorial * (2 ^ (∑ h, r h) * rothMvL1 P) ^ d.k) := e.WZ_l1
    _ ≤ 2 ^ (d.k * r (Fin.last n)) *
          (2 ^ (d.k * d.k) *
            (2 ^ (∑ h, r h) * rothMvL1 P) ^ d.k) := by
      gcongr
      · exact roth_succ_le_two_pow hkr
      · exact roth_factorial_le_two_pow_sq d.k_pos
    _ = 2 ^ (d.k * r (Fin.last n) + d.k * d.k + d.k * (∑ h, r h)) *
          rothMvL1 P ^ d.k := by
      rw [mul_pow, ← pow_mul]
      rw [show 2 ^ (d.k * r (Fin.last n)) *
          (2 ^ (d.k * d.k) * (2 ^ ((∑ h, r h) * d.k) * rothMvL1 P ^ d.k)) =
          (2 ^ (d.k * r (Fin.last n)) * 2 ^ (d.k * d.k) *
            2 ^ ((∑ h, r h) * d.k)) * rothMvL1 P ^ d.k by ring,
        ← pow_add, ← pow_add]
      congr 2
      ring

private theorem roth_absorb_height (q H C k r A : ℕ) (δ lam : ℝ)
    (hq : 2 ≤ q) (hlam : 0 ≤ lam)
    (hbase : (2 : ℝ) ≤ 𝒜         q lam)
    (hH : (H : ℝ) ≤ 𝒜         q (δ * r))
    (hC : C ≤ A * k * r) :
    ((2 ^ C * H ^ k : ℕ) : ℝ) ≤
      𝒜         q ((δ + lam * A) * k * r) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hq)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (le_trans (by norm_num) hq)
  have htwo : ((2 ^ C : ℕ) : ℝ) ≤ 𝒜         q (lam * C) := by
    calc
      ((2 ^ C : ℕ) : ℝ) = (2 : ℝ) ^ C := by norm_cast
      _ ≤ (𝒜         q lam) ^ C := by gcongr
      _ = 𝒜         q (lam * C) := by
        rw [← 𝒸                ]
        exact (𝓏             hq0.le lam C).symm
  have hHpow : ((H ^ k : ℕ) : ℝ) ≤ 𝒜         q ((δ * r) * k) := by
    calc
      ((H ^ k : ℕ) : ℝ) = (H : ℝ) ^ k := by norm_cast
      _ ≤ (𝒜         q (δ * r)) ^ k := by gcongr
      _ = 𝒜         q ((δ * r) * k) := by
        rw [← 𝒸                ]
        exact (𝓏             hq0.le (δ * r) k).symm
  have hmul : ((2 ^ C * H ^ k : ℕ) : ℝ) ≤
      𝒜         q (lam * C + (δ * r) * k) := by
    rw [𝓢           ]
    calc
      ((2 ^ C : ℕ) : ℝ) * ((H ^ k : ℕ) : ℝ) ≤
          𝒜         q (lam * C) * 𝒜         q ((δ * r) * k) := by
        exact mul_le_mul htwo hHpow (by positivity)
          (𝓉                hq0.le _)
      _ = 𝒜         q (lam * C + (δ * r) * k) :=
        (𝓘             hq0 _ _).symm
  have hCReal : (C : ℝ) ≤ A * k * r := by exact_mod_cast hC
  have hexp : lam * C + (δ * r) * k ≤ (δ + lam * A) * k * r := by
    calc
      lam * C + (δ * r) * k ≤ lam * (A * k * r) + (δ * r) * k := by
        gcongr
      _ = (δ + lam * A) * k * r := by ring
  exact hmul.trans (𝒱                                hq1 hexp)

private theorem roth_univariate_small_hasse (θ : ℝ) (hθ : 0 < θ)
    (P : ℤ[X]) (q : ℚ) (r : ℕ) (hr : 0 < r) (hq : 2 ≤ q.den)
    (hPne : P ≠ 0) (hheight : (rothPolyL1 P : ℝ) ≤
      𝒜         q.den ((θ / 4) * r)) :
    ∃ a : ℕ, (a : ℝ) / r < θ ∧
      (𝒴                     a (𝒩              (algebraMap ℤ ℚ) P)).eval q ≠ 0 := by
  let k : ℕ := ⌈θ * r⌉₊
  by_contra hnot
  push Not at hnot
  have hzero : ∀ a < k,
      (𝒴                     a (𝒩              (algebraMap ℤ ℚ) P)).eval q = 0 := by
    intro a ha
    apply hnot a
    have haθ : (a : ℝ) < θ * r := Nat.lt_ceil.mp ha
    exact (div_lt_iff₀ (by exact_mod_cast hr : (0 : ℝ) < r)).2 (by
      simpa [mul_comm] using haθ)
  have hdivQ := roth_X_sub_C_pow_dvd_of_hasse_eval_eq_zero
    (𝒩              (algebraMap ℤ ℚ) P) q k hzero
  have hdiv := roth_rat_linear_pow_dvd_of_map_dvd P q k hdivQ
  have hlead : (P.leadingCoeff.natAbs : ℝ) ≤
      𝒜         q.den ((θ / 4) * r) := by
    have hnat : P.leadingCoeff.natAbs ≤ rothPolyL1 P := by
      simpa using rothPolyL1_coeff_le P P.natDegree
    have hreal : (P.leadingCoeff.natAbs : ℝ) ≤ rothPolyL1 P := by
      exact_mod_cast hnat
    exact hreal.trans hheight
  have hindex := roth_univariate_index_le P q k r (θ / 4)
    hPne hq hr hdiv hlead
  have hceil : θ ≤ (k : ℝ) / r := by
    apply (le_div_iff₀ (by exact_mod_cast hr : (0 : ℝ) < r)).2
    simpa [k, mul_comm] using (𝔒           (θ * (r : ℝ)))
  linarith

private structure RothLemmaInput (n : ℕ) (δ : ℝ) (Q R : ℕ) where
  P : MvPolynomial (Fin (n + 1)) ℤ
  r : Fin (n + 1) → ℕ
  q : Fin (n + 1) → ℚ
  P_ne : P ≠ 0
  P_degree : rothDegreeBound P r
  r_large : ∀ h, R ≤ r h
  den_large : Q ≤ (q 0).den
  den_monotone : Monotone fun h ↦ (q h).den
  r_antitone : Antitone r
  separated : ∀ i : Fin n, (r i.succ : ℝ) ≤ δ * r i.castSucc
  den_power : ∀ h, (q 0).den ^ r 0 ≤ (q h).den ^ r h
  height : (rothMvL1 P : ℝ) ≤ 𝒜         (q 0).den (δ * r 0)

private theorem rothMvWeight_le_order_div {m b : ℕ}
    (r : Fin m → ℕ) (i : RothMvIndex m) (hb : 0 < b)
    (hbr : ∀ h, b ≤ r h) :
    rothMvWeight r i ≤ (rothMvOrder i : ℝ) / b := by
  unfold rothMvWeight rothMvOrder
  push_cast
  rw [𝕶             ]
  apply 𝔫                
  intro h _hh
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hrR : (b : ℝ) ≤ r h := by exact_mod_cast hbr h
  exact div_le_div_of_nonneg_left (𝓗               _) hbR hrR

private theorem rothLastSlice_zero_ne
    (P : MvPolynomial (Fin 1) ℤ) (hP : P ≠ 0) :
    rothLastSlice P (0 : RothMvIndex 0) ≠ 0 := by
  intro hzero
  apply hP
  ext d
  have htail : rothLastTail d = (0 : RothMvIndex 0) := Subsingleton.elim _ _
  rw [← rothLastIndex_eta d, htail, ← rothLastSlice_coeff, hzero]
  simp

private theorem roth_exists_nonzero_hasse_of_not_vanishesBelow
    {m : ℕ} {P : MvPolynomial (Fin m) ℚ} {x : Fin m → ℚ}
    {r : Fin m → ℕ} {T : ℝ}
    (h : ¬rothMvVanishesBelow P x r T) :
    ∃ i : RothMvIndex m, rothMvWeight r i < T ∧
      𝒞                 x (rothMvHasse i P) ≠ 0 := by
  rw [rothMvVanishesBelow] at h
  push Not at h
  obtain ⟨i, hi, hne⟩ := h
  refine ⟨i, hi, ?_⟩
  simpa [rothTranslate_coeff_eq_eval_hasse] using hne

private theorem roth_lemma_base (θ : ℝ) (hθ : 0 < θ) (hθone : θ ≤ 1) :
    ∃ (δ : ℝ) (Q R : ℕ), 0 < δ ∧ δ ≤ 1 ∧ 2 ≤ Q ∧ 1 ≤ R ∧
      ∀ A : RothLemmaInput 0 δ Q R,
        ¬rothMvVanishesBelow
          (𝒥                (algebraMap ℤ ℚ) A.P) A.q A.r θ := by
  let δ := θ / 8
  obtain ⟨Q, hQtwo, hQ⟩ := roth_exists_rpow_threshold (by
    dsimp [δ]
    positivity : 0 < δ)
  refine ⟨δ, Q, 1, by dsimp [δ]; positivity, by dsimp [δ]; linarith,
    hQtwo, le_rfl, fun A hvan ↦ ?_⟩
  have hr : 0 < A.r 0 := lt_of_lt_of_le 𝔈               (A.r_large 0)
  have hq : 2 ≤ (A.q 0).den := hQtwo.trans A.den_large
  let Pu := rothLastSlice A.P (0 : RothMvIndex 0)
  have hPu : Pu ≠ 0 := rothLastSlice_zero_ne A.P A.P_ne
  have hPul1Nat : rothPolyL1 Pu ≤ 2 ^ A.r 0 * rothMvL1 A.P := by
    calc
      rothPolyL1 Pu ≤ (A.r (Fin.last 0) + 1) * rothMvL1 A.P :=
        rothPolyL1_lastSlice_le A.P_degree 0
      _ ≤ 2 ^ A.r 0 * rothMvL1 A.P := by
        gcongr
        simpa using roth_succ_le_two_pow hr
  have hPul1 : (rothPolyL1 Pu : ℝ) ≤
      𝒜         (A.q 0).den ((θ / 4) * A.r 0) := by
    have habsorb := roth_absorb_height (A.q 0).den (rothMvL1 A.P)
      (A.r 0) 1 (A.r 0) 1 δ δ hq (by positivity) (hQ _ A.den_large)
      A.height (by simp)
    have hnat : (rothPolyL1 Pu : ℝ) ≤
        ((2 ^ A.r 0 * rothMvL1 A.P ^ 1 : ℕ) : ℝ) := by
      exact_mod_cast (hPul1Nat.trans_eq (by simp))
    refine hnat.trans ?_
    have hexp : (δ + δ * (1 : ℕ)) * (1 : ℕ) * A.r 0 =
        (θ / 4) * A.r 0 := by
      dsimp [δ]
      push_cast
      ring
    rwa [hexp] at habsorb
  obtain ⟨a, haweight, hane⟩ :=
    roth_univariate_small_hasse θ hθ Pu (A.q 0) (A.r 0) hr hq hPu hPul1
  let i := rothLastIndex (0 : RothMvIndex 0) a
  have hiweight : rothMvWeight A.r i < θ := by
    rw [rothMvWeight_lastIndex]
    simpa [i, rothMvWeight] using haweight
  have hz := hvan i hiweight
  rw [rothTranslate_coeff_eq_eval_hasse] at hz
  have hqfun : A.q = Fin.lastCases (A.q (Fin.last 0)) (fun _ ↦ 0) := by
    funext h
    have hh : h = Fin.last 0 := Fin.ext (by simp)
    subst h
    exact (Fin.lastCases_last (motive := fun _ : Fin 1 ↦ ℚ)
      (last := A.q (Fin.last 0))
      (cast := fun _ : Fin 0 ↦ (0 : ℚ))).symm
  apply hane
  dsimp [Pu]
  have hqzero : A.q 0 = A.q (Fin.last 0) := by
    exact congrArg A.q (Fin.ext (by simp))
  rw [hqzero]
  calc
    ((𝒴                     a
        (𝒩              (algebraMap ℤ ℚ)
          (rothLastSlice A.P (0 : RothMvIndex 0)))).eval (A.q (Fin.last 0))) =
        𝒞                 (Fin.lastCases (A.q (Fin.last 0)) (fun _ ↦ 0))
          (rothMvHasse (rothLastIndex (0 : RothMvIndex 0) a)
            (𝒥                (algebraMap ℤ ℚ) A.P)) :=
      (rothLastSlice_hasse_eval A.P (0 : RothMvIndex 0) a
        (A.q (Fin.last 0))).symm
    _ = 0 := by
      rw [← hqfun]
      simpa [i] using hz

private theorem roth_rpow_of_nat_pow_le (a b ra rb : ℕ) (c : ℝ)
    (hc : 0 ≤ c) (hab : a ^ ra ≤ b ^ rb) :
    𝒜         a (c * ra) ≤ 𝒜         b (c * rb) := by
  have habR : ((a ^ ra : ℕ) : ℝ) ≤ (b ^ rb : ℕ) := by exact_mod_cast hab
  calc
    𝒜         a (c * ra) = 𝒜         a ((ra : ℝ) * c) := by ring_nf
    _ = 𝒜         (𝒜         a (ra : ℝ)) c :=
      𝓏             (𝓗               _) _ _
    _ = 𝒜         (a ^ ra : ℕ) c := by
      congr 1
      exact (𝒸                 (a : ℝ) ra).trans (by norm_cast)
    _ ≤ 𝒜         (b ^ rb : ℕ) c :=
      𝕭                 (by positivity) habR hc
    _ = 𝒜         (𝒜         b (rb : ℝ)) c := by
      congr 1
      exact ((𝒸                 (b : ℝ) rb).trans (by norm_cast)).symm
    _ = 𝒜         b ((rb : ℝ) * c) :=
      (𝓏             (𝓗               _) _ _).symm
    _ = 𝒜         b (c * rb) := by ring_nf

private theorem roth_lemma :
    ∀ (n : ℕ) (θ : ℝ), 0 < θ → θ ≤ 1 →
      ∃ (δ : ℝ) (Q R : ℕ), 0 < δ ∧ δ ≤ 1 ∧ 2 ≤ Q ∧ 1 ≤ R ∧
        ∀ A : RothLemmaInput n δ Q R,
          ¬rothMvVanishesBelow
            (𝒥                (algebraMap ℤ ℚ) A.P) A.q A.r θ := by
  intro n
  induction n with
  | zero =>
      intro θ hθ hθone
      exact roth_lemma_base θ hθ hθone
  | succ n ih =>
      intro θ hθ hθone
      let τ := θ ^ 2 / 256
      have hτ : 0 < τ := by dsimp [τ]; positivity
      have hτone : τ ≤ 1 := by
        dsimp [τ]
        nlinarith [sq_nonneg (θ - 1), sq_nonneg θ]
      obtain ⟨δI, QI, RI, hδI, hδIone, hQItwo, hRIone, hIH⟩ :=
        ih τ hτ hτone
      let δu := τ / 4
      let δc := min δI δu
      let A0 : ℕ := n + 6
      let lam := δc / (4 * (A0 : ℝ))
      have hδu : 0 < δu := by dsimp [δu]; positivity
      have hδc : 0 < δc := lt_min hδI hδu
      have hA0 : 0 < A0 := by dsimp [A0]; omega
      have hlam : 0 < lam := by dsimp [lam]; positivity
      obtain ⟨QA, hQAtwo, hQA⟩ := roth_exists_rpow_threshold hlam
      let δ := min (θ / 4) (δc / 4)
      let Q := max QI QA
      let R := max RI (max 1 ⌈16 / θ⌉₊)
      have hδ : 0 < δ := lt_min (by positivity) (by positivity)
      have hδtheta : δ ≤ θ / 4 := min_le_left _ _
      have hδc_le : δ ≤ δc / 4 := min_le_right _ _
      have hδI_le : δ ≤ δI :=
        hδc_le.trans (by
          have := min_le_left δI δu
          linarith)
      have hδu_le : δ ≤ δu :=
        hδc_le.trans (by
          have := min_le_right δI δu
          linarith)
      have hmargin : δ + lam * A0 ≤ δc / 2 := by
        have hA0R : (0 : ℝ) < A0 := by exact_mod_cast hA0
        have hlamA : lam * A0 = δc / 4 := by
          dsimp [lam]
          field_simp
        rw [hlamA]
        linarith
      have hmarginI : δ + lam * A0 ≤ δI :=
        hmargin.trans (by
          have := min_le_left δI δu
          linarith)
      have hmarginU : δ + lam * A0 ≤ δu :=
        hmargin.trans (by
          have := min_le_right δI δu
          linarith)
      refine ⟨δ, Q, R, hδ, hδtheta.trans (by linarith),
        hQItwo.trans (le_max_left _ _), le_max_of_le_right (le_max_left _ _),
        fun X hvan ↦ ?_⟩
      have hQXI : QI ≤ (X.q 0).den :=
        (le_max_left QI QA).trans X.den_large
      have hQXA : QA ≤ (X.q 0).den :=
        (le_max_right QI QA).trans X.den_large
      have hq0 : 2 ≤ (X.q 0).den := hQItwo.trans hQXI
      have hrpos : ∀ h, 0 < X.r h := fun h ↦
        lt_of_lt_of_le 𝔈               ((le_max_of_le_right (le_max_left _ _)).trans
          (X.r_large h))
      obtain ⟨d⟩ := roth_exists_determinant_data X.P X.r X.P_ne X.P_degree
      obtain ⟨e⟩ := roth_exists_integral_factor_data d
      let r0 := X.r 0
      let rlast := X.r (Fin.last (n + 1))
      have hrlast : 0 < rlast := hrpos _
      have hrlast0 : rlast ≤ r0 := X.r_antitone (Fin.zero_le _)
      have hk0 : d.k ≤ 2 * r0 := by
        calc
          d.k ≤ rlast + 1 := d.k_le
          _ ≤ r0 + 1 := 𝔅                    hrlast0 1
          _ ≤ 2 * r0 := by omega
      have hsumFirst : (∑ h : Fin (n + 1), X.r h.castSucc) ≤ (n + 1) * r0 := by
        calc
          (∑ h : Fin (n + 1), X.r h.castSucc) ≤ ∑ _h : Fin (n + 1), r0 := by
            gcongr with h
            exact X.r_antitone (Fin.zero_le _)
          _ = (n + 1) * r0 := by simp
      have hsumAll : (∑ h, X.r h) ≤ (n + 2) * r0 := by
        calc
          (∑ h, X.r h) ≤ ∑ _h : Fin (n + 2), r0 := by
            gcongr with h
            exact X.r_antitone (Fin.zero_le _)
          _ = (n + 2) * r0 := by simp
      let CV := d.k * d.k + d.k * (∑ h : Fin (n + 1), X.r h.castSucc)
      let CW := d.k * rlast + d.k * d.k + d.k * (∑ h, X.r h)
      have hCV : CV ≤ A0 * d.k * r0 := by
        calc
          CV ≤ d.k * (2 * r0) + d.k * ((n + 1) * r0) := by
            dsimp [CV]
            exact 𝔎              (𝒽                   d.k hk0)
              (𝒽                   d.k hsumFirst)
          _ = (n + 3) * d.k * r0 := by ring
          _ ≤ A0 * d.k * r0 := by
            gcongr
            dsimp [A0]
            omega
      have hCW : CW ≤ A0 * d.k * r0 := by
        calc
          CW ≤ d.k * r0 + d.k * (2 * r0) + d.k * ((n + 2) * r0) := by
            dsimp [CW]
            exact 𝔎             
              (𝔎              (𝒽                   d.k hrlast0)
                (𝒽                   d.k hk0))
              (𝒽                   d.k hsumAll)
          _ = (n + 5) * d.k * r0 := by ring
          _ ≤ A0 * d.k * r0 := by
            gcongr
            dsimp [A0]
            omega
      have hVheight : (rothMvL1 d.V : ℝ) ≤
          𝒜         (X.q 0).den (δI * (d.k * r0)) := by
        have hcoarseNat := roth_determinant_V_l1_coarse d
        have hcoarse : (rothMvL1 d.V : ℝ) ≤
            ((2 ^ CV * rothMvL1 X.P ^ d.k : ℕ) : ℝ) := by
          exact_mod_cast hcoarseNat
        have habsorb := roth_absorb_height (X.q 0).den (rothMvL1 X.P)
          CV d.k r0 A0 δ lam hq0 hlam.le (hQA _ hQXA) X.height hCV
        refine hcoarse.trans (habsorb.trans ?_)
        apply 𝒱                                (by
          exact_mod_cast (show 1 ≤ (X.q 0).den by omega) : (1 : ℝ) ≤ (X.q 0).den)
        have hk0R : (0 : ℝ) ≤ d.k * r0 := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hmarginI hk0R]
      let rV : Fin (n + 1) → ℕ := fun h ↦ d.k * X.r h.castSucc
      let qV : Fin (n + 1) → ℚ := fun h ↦ X.q h.castSucc
      let B : RothLemmaInput n δI QI RI := {
        P := d.V
        r := rV
        q := qV
        P_ne := d.V_ne
        P_degree := d.V_degree
        r_large := fun h ↦ by
          have hrh : RI ≤ X.r h.castSucc :=
            (le_max_left RI (max 1 ⌈16 / θ⌉₊)).trans (X.r_large h.castSucc)
          dsimp [rV]
          nlinarith [d.k_pos]
        den_large := by simpa [qV] using hQXI
        den_monotone := fun i j hij ↦
          X.den_monotone (Fin.castSucc_le_castSucc_iff.mpr hij)
        r_antitone := fun i j hij ↦ by
          dsimp [rV]
          exact 𝒽                   d.k
            (X.r_antitone (Fin.castSucc_le_castSucc_iff.mpr hij))
        separated := fun i ↦ by
          have hp := X.separated i.castSucc
          dsimp [rV]
          push_cast
          have hkR : (0 : ℝ) ≤ d.k := by positivity
          have hki : (0 : ℝ) ≤ d.k * X.r i.castSucc.castSucc := by positivity
          calc
            (d.k : ℝ) * X.r i.succ.castSucc =
                (d.k : ℝ) * X.r i.castSucc.succ := by rw [Fin.succ_castSucc]
            _ ≤ (d.k : ℝ) * (δ * X.r i.castSucc.castSucc) :=
              mul_le_mul_of_nonneg_left hp hkR
            _ = δ * ((d.k : ℝ) * X.r i.castSucc.castSucc) := by ring
            _ ≤ δI * ((d.k : ℝ) * X.r i.castSucc.castSucc) :=
              mul_le_mul_of_nonneg_right hδI_le hki
        den_power := fun h ↦ by
          have hp := X.den_power h.castSucc
          dsimp [qV, rV]
          calc
            (X.q 0).den ^ (d.k * X.r 0) =
                ((X.q 0).den ^ X.r 0) ^ d.k := by rw [mul_comm, pow_mul]
            _ ≤ ((X.q h.castSucc).den ^ X.r h.castSucc) ^ d.k := by gcongr
            _ = (X.q h.castSucc).den ^ (d.k * X.r h.castSucc) := by
              rw [mul_comm, pow_mul]
        height := by simpa [rV, qV, r0, mul_assoc] using hVheight
      }
      have hVnot := hIH B
      obtain ⟨iV, hiVweight, hiVne⟩ :=
        roth_exists_nonzero_hasse_of_not_vanishesBelow hVnot
      have hWheight0 : (rothPolyL1 e.WZ : ℝ) ≤
          𝒜         (X.q 0).den (δu * (d.k * r0)) := by
        have hcoarseNat := roth_determinant_W_l1_coarse d e hrlast
        have hcoarse : (rothPolyL1 e.WZ : ℝ) ≤
            ((2 ^ CW * rothMvL1 X.P ^ d.k : ℕ) : ℝ) := by
          exact_mod_cast hcoarseNat
        have habsorb := roth_absorb_height (X.q 0).den (rothMvL1 X.P)
          CW d.k r0 A0 δ lam hq0 hlam.le (hQA _ hQXA) X.height hCW
        refine hcoarse.trans (habsorb.trans ?_)
        apply 𝒱                                (by
          exact_mod_cast (show 1 ≤ (X.q 0).den by omega) : (1 : ℝ) ≤ (X.q 0).den)
        have hk0R : (0 : ℝ) ≤ d.k * r0 := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hmarginU hk0R]
      have hWheight : (rothPolyL1 e.WZ : ℝ) ≤
          𝒜         (X.q (Fin.last (n + 1))).den
            ((τ / 4) * (d.k * rlast)) := by
        refine hWheight0.trans ?_
        have hp := X.den_power (Fin.last (n + 1))
        have ht := roth_rpow_of_nat_pow_le (X.q 0).den
          (X.q (Fin.last (n + 1))).den r0 rlast (δu * d.k)
          (by positivity) hp
        simpa [δu, 𝓢           , mul_assoc] using ht
      have hqlast : 2 ≤ (X.q (Fin.last (n + 1))).den :=
        hq0.trans (X.den_monotone (Fin.zero_le _))
      obtain ⟨aW, haWweight, haWne⟩ := roth_univariate_small_hasse τ hτ e.WZ
        (X.q (Fin.last (n + 1))) (d.k * rlast) (𝕧           d.k_pos hrlast)
        hqlast e.WZ_ne (by simpa [𝓢           ] using hWheight)
      let rprev := X.r (Fin.last n).castSucc
      have hrprev : 0 < rprev := hrpos _
      have hprefixMin : ∀ h : Fin (n + 1), rprev ≤ X.r h.castSucc := by
        intro h
        exact X.r_antitone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last h))
      have hrowWeight : ∀ s, rothMvWeight (fun h ↦ X.r h.castSucc) (d.row s) ≤ δ := by
        intro s
        calc
          rothMvWeight (fun h ↦ X.r h.castSucc) (d.row s) ≤
              (rothMvOrder (d.row s) : ℝ) / rprev :=
            rothMvWeight_le_order_div _ _ hrprev hprefixMin
          _ ≤ (s : ℝ) / rprev := by
            gcongr
            exact_mod_cast d.row_order s
          _ ≤ (rlast : ℝ) / rprev := by
            gcongr
            have hkLast : d.k ≤ rlast + 1 := by simpa [rlast] using d.k_le
            have hsNat : s.val ≤ rlast := by omega
            exact_mod_cast hsNat
          _ ≤ δ := by
            apply (div_le_iff₀ (by exact_mod_cast hrprev : (0 : ℝ) < rprev)).2
            simpa [rprev, rlast] using
              X.separated (Fin.last n)
      let u : Fin d.k → RothMvIndex (n + 2) :=
        fun s ↦ rothLastIndex (d.row s) 0
      let v : Fin d.k → RothMvIndex (n + 2) :=
        fun t ↦ rothLastIndex 0 t.val
      let L : ℝ := ∑ t : Fin d.k, max 0 (θ - δ - (t : ℝ) / rlast)
      have hrowWeightFull : ∀ s, rothMvWeight X.r (u s) ≤ δ := by
        intro s
        rw [rothMvWeight_lastIndex]
        simpa [u, rothMvWeight] using hrowWeight s
      have hdetVan := rothHasseDet_vanishesBelow_of_rowWeight_le
        hvan u v hrowWeightFull
      have hvweight : ∀ t : Fin d.k,
          rothMvWeight X.r (v t) = (t : ℝ) / rlast := by
        intro t
        rw [rothMvWeight_lastIndex]
        simp [rlast, rothMvWeight]
      simp_rw [hvweight] at hdetVan
      have hmapU : 𝒥                (algebraMap ℤ ℚ) d.U =
          rothHasseDet (𝒥                (algebraMap ℤ ℚ) X.P) u v := by
        rw [d.U_def, rothHasseDet_map]
      rw [← hmapU] at hdetVan
      change rothMvVanishesBelow
        (𝒥                (algebraMap ℤ ℚ) d.U) X.q X.r L at hdetVan
      have hscaledVan0 := rothMvVanishesBelow_smul hdetVan
        ((d.V.coeff e.coeffIndex : ℤ) : ℚ)
      have hscaledVan := rothMvVanishesBelow_mul_weights hscaledVan0 d.k_pos hrpos
      have hrlarge : 16 ≤ θ * rlast := by
        have hceil : 16 / θ ≤ (⌈16 / θ⌉₊ : ℝ) := 𝔒           _
        have hRlast : ⌈16 / θ⌉₊ ≤ rlast :=
          (le_max_of_le_right (le_max_right 1 ⌈16 / θ⌉₊)).trans
            (X.r_large (Fin.last (n + 1)))
        have hcast : (⌈16 / θ⌉₊ : ℝ) ≤ rlast := by exact_mod_cast hRlast
        have := hceil.trans hcast
        calc
          (16 : ℝ) = θ * (16 / θ) := by field_simp
          _ ≤ θ * rlast := mul_le_mul_of_nonneg_left this hθ.le
      have htri : θ ^ 2 / 64 ≤ L / d.k := by
        exact roth_triangular_sum_lower hθ hθone hδtheta hrlast hrlarge
          d.k_pos d.k_le
      have hsmall : 2 * τ < L / d.k := by
        have : 2 * τ < θ ^ 2 / 64 := by
          dsimp [τ]
          nlinarith [sq_pos_of_pos hθ]
        exact this.trans_le htri
      let qV' : Fin (n + 1) → ℚ := fun h ↦ X.q h.castSucc
      have hqeta : X.q = Fin.lastCases (X.q (Fin.last (n + 1))) qV' := by
        funext h
        refine Fin.lastCases ?_ (fun j ↦ ?_) h
        · exact (Fin.lastCases_last (motive := fun _ : Fin (n + 2) ↦ ℚ)
            (last := X.q (Fin.last (n + 1))) (cast := qV')).symm
        · exact (Fin.lastCases_castSucc (motive := fun _ : Fin (n + 2) ↦ ℚ)
            (last := X.q (Fin.last (n + 1))) (cast := qV') j).symm
      have hfullne :
          𝒞                 X.q
            (rothMvHasse (rothLastIndex iV aW)
              (((d.V.coeff e.coeffIndex : ℤ) : ℚ) •
                𝒥                (algebraMap ℤ ℚ) d.U)) ≠ 0 := by
        rw [hqeta]
        rw [rothMvHasse_eval_last_of_factorization _ _ _ e.scaled_factorization]
        exact mul_ne_zero hiVne haWne
      have hiweight : rothMvWeight (fun h ↦ d.k * X.r h)
          (rothLastIndex iV aW) < L / d.k := by
        rw [rothMvWeight_lastIndex]
        change rothMvWeight rV iV < τ at hiVweight
        have haWweight' : (aW : ℝ) / ((d.k : ℝ) * rlast) < τ := by
          simpa [𝓢           ] using haWweight
        have hadd : rothMvWeight rV iV +
            (aW : ℝ) / (d.k * rlast) < 2 * τ := by
          nlinarith
        simpa [rV, rlast, 𝓢           ] using hadd.trans hsmall
      have hz := hscaledVan (rothLastIndex iV aW) hiweight
      rw [rothTranslate_coeff_eq_eval_hasse] at hz
      exact hfullne hz

private theorem roth_exists_balanced_degrees {m : ℕ}
    (d : Fin (m + 1) → ℕ) (K R : ℕ) (δ β η : ℝ)
    (hd : ∀ h, 2 ≤ d h) (hdmono : Monotone d)
    (hchain : ∀ i : Fin m, d i.castSucc ^ K < d i.succ)
    (hβ : 0 < β) (hβδ : β ≤ δ) (hη : 0 < η)
    (hβm : (m : ℝ) * β ≤ 1) (hK : 2 ≤ β * K) :
    ∃ r : Fin (m + 1) → ℕ,
      (∀ h, R ≤ r h) ∧ Antitone r ∧
      (∀ i : Fin m, (r i.succ : ℝ) ≤ δ * r i.castSucc) ∧
      (∀ h, d 0 ^ r 0 ≤ d h ^ r h) ∧
      (∑ h, r h) ≤ 2 * r 0 ∧
      (∀ h, ((d h : ℝ) ^ r h) ≤
        𝒜         ((d 0 : ℝ) ^ r 0) (1 + η)) := by
  classical
  have hdone : ∀ h, 1 ≤ d h := fun h ↦ (by norm_num : (1 : ℕ) ≤ 2).trans (hd h)
  have hd0 : 1 < d 0 := lt_of_lt_of_le 𝖀              (hd 0)
  choose e he using fun h : Fin (m + 1) ↦ pow_unbounded_of_one_lt (d h) hd0
  let E := ∑ h, e h
  let R' := max R ⌈2 / β⌉₊
  let B := ∑ h, d h ^ R'
  obtain ⟨s₀, hs₀⟩ := pow_unbounded_of_one_lt B hd0
  obtain ⟨s₁, hs₁⟩ := exists_nat_ge ((E : ℝ) / η)
  let s := max 1 (max s₀ s₁)
  have hspos : 0 < s := lt_of_lt_of_le 𝔈               (le_max_left _ _)
  have hs₀s : s₀ ≤ s := (le_max_left s₀ s₁).trans
    (le_max_right 1 (max s₀ s₁))
  have hs₁s : s₁ ≤ s := (le_max_right s₀ s₁).trans
    (le_max_right 1 (max s₀ s₁))
  have hBpow : B < d 0 ^ s := hs₀.trans_le
    (pow_le_pow_right₀ (by omega : 1 ≤ d 0) hs₀s)
  have hEη : (E : ℝ) ≤ η * s := by
    have hs₁R : (s₁ : ℝ) ≤ s := by exact_mod_cast hs₁s
    have hηne : η ≠ 0 := hη.ne'
    calc
      (E : ℝ) = η * ((E : ℝ) / η) := by field_simp
      _ ≤ η * s₁ := mul_le_mul_of_nonneg_left hs₁ hη.le
      _ ≤ η * s := mul_le_mul_of_nonneg_left hs₁R hη.le
  have hceil : 2 / β ≤ (⌈2 / β⌉₊ : ℝ) := 𝔒           _
  have hR'β : 2 ≤ β * R' := by
    have hcR : (⌈2 / β⌉₊ : ℝ) ≤ R' := by
      exact_mod_cast (le_max_right R ⌈2 / β⌉₊)
    calc
      (2 : ℝ) = β * (2 / β) := by field_simp
      _ ≤ β * (⌈2 / β⌉₊ : ℝ) := mul_le_mul_of_nonneg_left hceil hβ.le
      _ ≤ β * R' := mul_le_mul_of_nonneg_left hcR hβ.le
  have hR'pos : 0 < R' := by
    by_contra hnot
    have hz : R' = 0 := 𝓼                      hnot
    rw [hz, 𝕕            , mul_zero] at hR'β
    norm_num at hR'β
  have hexists : ∀ h : Fin (m + 1), ∃ n, d 0 ^ s ≤ d h ^ n := by
    intro h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (d 0 ^ s)
      (lt_of_lt_of_le 𝖀              (hd h))
    exact ⟨n, hn.le⟩
  let r : Fin (m + 1) → ℕ := fun h ↦ Nat.find (hexists h)
  have hrpow : ∀ h, d 0 ^ s ≤ d h ^ r h := fun h ↦ Nat.find_spec (hexists h)
  have hrmin : ∀ h n, d 0 ^ s ≤ d h ^ n → r h ≤ n :=
    fun h n hn ↦ Nat.find_min' (hexists h) hn
  have hrzero : r 0 = s := by
    apply le_antisymm (hrmin 0 s le_rfl)
    exact (Nat.pow_le_pow_iff_right hd0).mp (hrpow 0)
  have hR'large : ∀ h, R' ≤ r h := by
    intro h
    by_contra hnot
    have hrR : r h ≤ R' := 𝖄            (lt_of_not_ge hnot)
    have hterm : d h ^ R' ≤ B := by
      have ht := 𝓭                   
        (s := 𝒻          ) (f := fun j : Fin (m + 1) ↦ d j ^ R')
        (fun _ _ ↦ 𝔄           _) (𝓌               h)
      simpa [B] using ht
    have hp : d h ^ r h ≤ d h ^ R' :=
      pow_le_pow_right₀ (hdone h) hrR
    exact (not_lt_of_ge ((hrpow h).trans (hp.trans hterm))) hBpow
  have hrlarge : ∀ h, R ≤ r h := fun h ↦
    (le_max_left R ⌈2 / β⌉₊).trans (hR'large h)
  have hranti : Antitone r := by
    intro i j hij
    apply hrmin j (r i)
    exact (hrpow i).trans (by
      gcongr
      exact hdmono hij)
  have hβr : ∀ h, 2 ≤ β * r h := by
    intro h
    have hcast : (R' : ℝ) ≤ r h := by exact_mod_cast hR'large h
    exact hR'β.trans (mul_le_mul_of_nonneg_left hcast hβ.le)
  have hKpos : 0 < K := by
    by_contra hnot
    have hz : K = 0 := 𝓼                      hnot
    rw [hz, 𝕕            , mul_zero] at hK
    norm_num at hK
  have hsepβ : ∀ i : Fin m, (r i.succ : ℝ) ≤ β * r i.castSucc := by
    intro i
    let t := r i.castSucc / K + 1
    have hrit : r i.castSucc ≤ K * t := by
      dsimp [t]
      exact (Nat.lt_mul_div_succ (r i.castSucc) hKpos).le
    have hcandidate : d 0 ^ s ≤ d i.succ ^ t := by
      calc
        d 0 ^ s ≤ d i.castSucc ^ r i.castSucc := hrpow i.castSucc
        _ ≤ d i.castSucc ^ (K * t) :=
          pow_le_pow_right₀ (hdone i.castSucc) hrit
        _ = (d i.castSucc ^ K) ^ t := by rw [pow_mul]
        _ ≤ d i.succ ^ t := by gcongr; exact (hchain i).le
    have hrnext : r i.succ ≤ t := hrmin i.succ t hcandidate
    have hKreal : (0 : ℝ) < K := by exact_mod_cast hKpos
    have hdiv : (1 : ℝ) / K ≤ β / 2 := by
      apply (div_le_iff₀ hKreal).2
      nlinarith
    have hfirst : (r i.castSucc : ℝ) / K ≤
        β * r i.castSucc / 2 := by
      calc
        (r i.castSucc : ℝ) / K = (r i.castSucc : ℝ) * (1 / K) := by ring
        _ ≤ (r i.castSucc : ℝ) * (β / 2) := by gcongr
        _ = β * r i.castSucc / 2 := by ring
    have hsecond : (1 : ℝ) ≤ β * r i.castSucc / 2 := by
      nlinarith [hβr i.castSucc]
    calc
      (r i.succ : ℝ) ≤ (t : ℕ) := by exact_mod_cast hrnext
      _ = ((r i.castSucc / K : ℕ) : ℝ) + 1 := by simp [t]
      _ ≤ (r i.castSucc : ℝ) / K + 1 := by
        gcongr
        exact Nat.cast_div_le
      _ ≤ β * r i.castSucc := by linarith
  have hsep : ∀ i : Fin m, (r i.succ : ℝ) ≤ δ * r i.castSucc := by
    intro i
    exact (hsepβ i).trans
      (mul_le_mul_of_nonneg_right hβδ (𝓗               _))
  have hsum : (∑ h, r h) ≤ 2 * r 0 := by
    have htail : ∀ i : Fin m, (r i.succ : ℝ) ≤ β * r 0 := by
      intro i
      exact (hsepβ i).trans (mul_le_mul_of_nonneg_left
        (by exact_mod_cast hranti (Fin.zero_le i.castSucc)) hβ.le)
    have hsumR : ((∑ h, r h : ℕ) : ℝ) ≤ 2 * (r 0 : ℝ) := by
      rw [Fin.sum_univ_succ, 𝕞           , Nat.cast_sum]
      calc
        (r 0 : ℝ) + ∑ i : Fin m, (r i.succ : ℝ) ≤
            (r 0 : ℝ) + ∑ _i : Fin m, β * r 0 := by gcongr with i; exact htail i
        _ = (r 0 : ℝ) + (m : ℝ) * (β * r 0) := by simp
        _ ≤ 2 * (r 0 : ℝ) := by
          have hr0nonneg : (0 : ℝ) ≤ r 0 := by positivity
          nlinarith [mul_le_mul_of_nonneg_right hβm hr0nonneg]
    exact_mod_cast hsumR
  have hupper : ∀ h, ((d h : ℝ) ^ r h) ≤
      𝒜         ((d 0 : ℝ) ^ r 0) (1 + η) := by
    intro h
    have hrpos : 0 < r h := hR'pos.trans_le (hR'large h)
    have hpred : d h ^ (r h - 1) < d 0 ^ s := by
      apply lt_of_not_ge
      exact Nat.find_min (hexists h) (Nat.sub_lt (𝕴                 hrpos) 𝔈              )
    have hstep : d h ^ r h < d 0 ^ s * d h := by
      calc
        d h ^ r h = d h ^ (r h - 1) * d h := by
          conv_lhs => rw [show r h = (r h - 1) + 1 by omega, pow_succ]
        _ < d 0 ^ s * d h := Nat.mul_lt_mul_of_pos_right hpred
          (lt_of_lt_of_le Nat.zero_lt_two (hd h))
    have heE : e h ≤ E := by
      have ht := 𝓭                   
        (s := 𝒻          ) (f := fun j : Fin (m + 1) ↦ e j)
        (fun _ _ ↦ 𝔄           _) (𝓌               h)
      simpa [E] using ht
    have hdE : d h ≤ d 0 ^ E :=
      (he h).le.trans (pow_le_pow_right₀ hd0.le heE)
    have hnat : d h ^ r h ≤ d 0 ^ (s + E) := by
      calc
        d h ^ r h ≤ d 0 ^ s * d h := hstep.le
        _ ≤ d 0 ^ s * d 0 ^ E := 𝒽                   _ hdE
        _ = d 0 ^ (s + E) := (pow_add _ _ _).symm
    have hexp : ((s + E : ℕ) : ℝ) ≤ (s : ℝ) * (1 + η) := by
      push_cast
      nlinarith
    calc
      (d h : ℝ) ^ r h = ((d h ^ r h : ℕ) : ℝ) := by norm_num
      _ ≤ ((d 0 ^ (s + E) : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = (d 0 : ℝ) ^ (s + E) := by norm_cast
      _ = 𝒜         (d 0 : ℝ) (s + E : ℕ) :=
        (𝒸                 _ _).symm
      _ ≤ 𝒜         (d 0 : ℝ) ((s : ℝ) * (1 + η)) :=
        𝒱                               
          (by exact_mod_cast (hdone 0) : (1 : ℝ) ≤ d 0) hexp
      _ = 𝒜         (𝒜         (d 0 : ℝ) (s : ℝ)) (1 + η) :=
        𝓏             (by positivity) _ _
      _ = 𝒜         ((d 0 : ℝ) ^ s) (1 + η) := by
        congr 1
        exact 𝒸                 _ _
      _ = 𝒜         ((d 0 : ℝ) ^ r 0) (1 + η) := by rw [hrzero]
  exact ⟨r, hrlarge, hranti, hsep, fun h ↦ by simpa [hrzero] using hrpow h,
    hsum, hupper⟩

private theorem roth_ridout_exists_approximation_chain {α p : ℝ} (hp : 0 < p)
    (A : Set ℚ)
    (hA : A ⊆ {q : ℚ | |α - (q : ℝ)| < 1 / 𝒜         (q.den : ℝ) p})
    (hinf : A.Infinite) (m N K : ℕ) :
    ∃ q : Fin (m + 1) → ℚ,
      (∀ h, q h ∈ A) ∧
      N < (q 0).den ∧
      ∀ h : Fin m, (q h.castSucc).den ^ K < (q h.succ).den := by
  induction m with
  | zero =>
      obtain ⟨a, ha, hN⟩ := roth_ridout_exists_approx_den_gt hp A hA hinf N
      let q : Fin 1 → ℚ := fun _ ↦ a
      exact ⟨q, fun _ ↦ ha, by simpa [q] using hN, fun h ↦ Fin.elim0 h⟩
  | succ m ih =>
      obtain ⟨q, hq, hqN, hchain⟩ := ih
      obtain ⟨a, ha, hlast⟩ := roth_ridout_exists_approx_den_gt hp A hA hinf
        ((q (Fin.last m)).den ^ K)
      let q' : Fin (m + 2) → ℚ := Fin.lastCases a q
      refine ⟨q', ?_, ?_, ?_⟩
      · intro h
        refine Fin.lastCases ?_ (fun j ↦ ?_) h
        · simpa [q'] using ha
        · simpa [q'] using hq j
      · change N < (q' (0 : Fin (m + 2))).den
        simpa only [show (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc by rfl,
          q', Fin.lastCases_castSucc] using hqN
      · intro h
        refine Fin.lastCases ?_ (fun j ↦ ?_) h
        · simpa [q'] using hlast
        · simpa only [q', Fin.lastCases_castSucc, Fin.succ_castSucc] using hchain j

private theorem roth_rational_vanishing_of_real_hasse_zero {m : ℕ}
    (P : MvPolynomial (Fin m) ℤ) (q : Fin m → ℚ) (r : Fin m → ℕ) (θ : ℝ)
    (hzero : ∀ i : RothMvIndex m, rothMvWeight r i ≤ θ →
      MvPolynomial.eval₂ (algebraMap ℤ ℝ) (fun h ↦ (q h : ℝ))
        (rothMvHasse i P) = 0) :
    rothMvVanishesBelow (𝒥                (algebraMap ℤ ℚ) P) q r θ := by
  intro i hi
  rw [rothTranslate_coeff_eq_eval_hasse, ← rothMvHasse_map,
    ← MvPolynomial.eval₂_eq_eval_map]
  have hcast := roth_eval₂_rat_cast (rothMvHasse i P) q
  rw [hzero i hi.le] at hcast
  norm_num at hcast
  exact_mod_cast hcast

private theorem roth_denProduct_le_rpow {m : ℕ} (q : Fin m → ℚ)
    (r : Fin m → ℕ) (Q η : ℝ) (hQ : 0 ≤ Q)
    (hupper : ∀ h, ((q h).den : ℝ) ^ r h ≤ 𝒜         Q (1 + η)) :
    (rothDenProduct q r : ℝ) ≤ 𝒜         Q ((m : ℝ) * (1 + η)) := by
  unfold rothDenProduct
  push_cast
  calc
    ∏ h, ((q h).den : ℝ) ^ r h ≤
        ∏ _h : Fin m, 𝒜         Q (1 + η) := by
      gcongr with h
      exact hupper h
    _ = (𝒜         Q (1 + η)) ^ m := by simp
    _ = 𝒜         (𝒜         Q (1 + η)) (m : ℝ) :=
      (𝒸                 _ _).symm
    _ = 𝒜         Q ((1 + η) * (m : ℝ)) :=
      (𝓏             hQ _ _).symm
    _ = 𝒜         Q ((m : ℝ) * (1 + η)) := by ring_nf

private theorem roth_pow_le_rpow_of_le_twice (B q δ : ℝ) (S r : ℕ)
    (hB : 1 ≤ B) (hq : 0 ≤ q) (hS : S ≤ 2 * r)
    (hbase : B ^ 2 ≤ 𝒜         q δ) :
    B ^ S ≤ 𝒜         q (δ * r) := by
  calc
    B ^ S ≤ B ^ (2 * r) := pow_le_pow_right₀ hB hS
    _ = (B ^ 2) ^ r := by rw [pow_mul]
    _ ≤ (𝒜         q δ) ^ r := by gcongr
    _ = 𝒜         (𝒜         q δ) (r : ℝ) :=
      (𝒸                 _ _).symm
    _ = 𝒜         q (δ * (r : ℝ)) := (𝓏             hq _ _).symm

private theorem roth_mul_lt_rpow (Q A B u v w : ℝ) (hQ : 1 < Q)
    (hB0 : 0 ≤ B)
    (hA : A ≤ 𝒜         Q u) (hB : B ≤ 𝒜         Q v) (huv : u + v < w) :
    A * B < 𝒜         Q w := by
  calc
    A * B ≤ 𝒜         Q u * 𝒜         Q v :=
      mul_le_mul hA hB hB0 (𝓉                (zero_le_one.trans hQ.le) _)
    _ = 𝒜         Q (u + v) := (𝓘             (lt_trans (by norm_num) hQ) _ _).symm
    _ < 𝒜         Q w := Real.rpow_lt_rpow_of_exponent_lt hQ huv

private theorem roth_ridout_finite_approximations_small_exponent
    (α : ℝ) (hα : IsAlgebraic ℚ α) (ε : ℝ) (hε : 0 < ε) (hεone : ε ≤ 1)
    {ι : Type*} (S : Finset ι) (p : ι → ℕ) (μ ν : ι → ℝ)
    (hμ : ∀ l ∈ S, 0 ≤ μ l) (hν : ∀ l ∈ S, 0 ≤ ν l)
    (hσ : ∑ l ∈ S, (μ l + ν l) < 2 + ε) :
    𝔬          {q : ℚ |
      |α - (q : ℝ)| <
          1 / 𝒜         (q.den : ℝ) (2 + ε - ∑ l ∈ S, (μ l + ν l)) ∧
        ∃ a b : ι → ℕ,
          ((∏ l ∈ S, p l ^ a l : ℕ) : ℤ) ∣ q.num ∧
          (∏ l ∈ S, p l ^ b l) ∣ q.den ∧
          ∀ l ∈ S,
            𝒜         (q.den : ℝ) (μ l) ≤ (p l : ℝ) ^ a l ∧
            𝒜         (q.den : ℝ) (ν l) ≤ (p l : ℝ) ^ b l} := by
  classical
  let σ := ∑ l ∈ S, (μ l + ν l)
  let A : Set ℚ := {q : ℚ |
    |α - (q : ℝ)| < 1 / 𝒜         (q.den : ℝ) (2 + ε - σ) ∧
      ∃ a b : ι → ℕ,
        ((∏ l ∈ S, p l ^ a l : ℕ) : ℤ) ∣ q.num ∧
        (∏ l ∈ S, p l ^ b l) ∣ q.den ∧
        ∀ l ∈ S,
          𝒜         (q.den : ℝ) (μ l) ≤ (p l : ℝ) ^ a l ∧
          𝒜         (q.den : ℝ) (ν l) ≤ (p l : ℝ) ^ b l}
  change A.Finite
  by_contra hinf
  let γ := ε / 16
  let θ := ε / 16
  let η := ε / 16
  let aR := 2 + ε
  let a := aR - σ
  let D := (rothIntegralPolynomial α).natDegree
  let n := ⌈(((D + 2 : ℕ) : ℝ) / (2 * γ ^ 2))⌉₊
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hγhalf : γ < 1 / 2 := by dsimp [γ]; linarith
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθone : θ ≤ 1 := by dsimp [θ]; linarith
  have hη : 0 < η := by dsimp [η]; positivity
  have hD : 0 < D := rothIntegralPolynomial_natDegree_pos hα
  have hdenom : 0 < 2 * γ ^ 2 := by positivity
  have hnceil : (((D + 2 : ℕ) : ℝ) / (2 * γ ^ 2)) ≤ n := 𝔒           _
  have hnR : 0 < (n : ℝ) :=
    (div_pos (by positivity) hdenom).trans_le hnceil
  have hn : 0 < n := by exact_mod_cast hnR
  have hparamHalf : (((D + 2 : ℕ) : ℝ)) ≤ 2 * (n + 1 : ℕ) * γ ^ 2 := by
    have hbase : (((D + 2 : ℕ) : ℝ)) ≤ 2 * (n : ℝ) * γ ^ 2 := by
      calc
        (((D + 2 : ℕ) : ℝ)) =
            (2 * γ ^ 2) * (((D + 2 : ℕ) : ℝ) / (2 * γ ^ 2)) := by
              field_simp
        _ ≤ (2 * γ ^ 2) * n := mul_le_mul_of_nonneg_left hnceil hdenom.le
        _ = 2 * (n : ℝ) * γ ^ 2 := by ring
    calc
      (((D + 2 : ℕ) : ℝ)) ≤ 2 * (n : ℝ) * γ ^ 2 := hbase
      _ ≤ 2 * (n + 1 : ℕ) * γ ^ 2 := by
        push_cast
        nlinarith [sq_nonneg γ]
  have hparamStrict : (((D + 2 : ℕ) : ℝ)) < 4 * (n + 1 : ℕ) * γ ^ 2 := by
    have hpos : 0 < 2 * (n + 1 : ℕ) * γ ^ 2 := by positivity
    nlinarith
  obtain ⟨δ, Q, R, hδ, hδone, hQtwo, hRone, hRoth⟩ :=
    roth_lemma n θ hθ hθone
  let β := min δ (1 / (2 * (n + 1 : ℕ)))
  have hβ : 0 < β := lt_min hδ (by positivity)
  have hβδ : β ≤ δ := min_le_left _ _
  have hβn : (n : ℝ) * β ≤ 1 := by
    have hβfrac : β ≤ 1 / (2 * (n + 1 : ℕ)) := min_le_right _ _
    calc
      (n : ℝ) * β ≤ (n : ℝ) * (1 / (2 * (n + 1 : ℕ))) :=
        mul_le_mul_of_nonneg_left hβfrac (𝓗               _)
      _ ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]
        push_cast
        nlinarith
  let K := ⌈2 / β⌉₊
  have hK : 2 ≤ β * K := by
    have hc : 2 / β ≤ (K : ℝ) := 𝔒           _
    calc
      (2 : ℝ) = β * (2 / β) := by field_simp
      _ ≤ β * K := mul_le_mul_of_nonneg_left hc hβ.le
  have hKpos : 0 < K := by
    by_contra hnot
    have hz : K = 0 := 𝓼                      hnot
    rw [hz, 𝕕            , mul_zero] at hK
    norm_num at hK
  let T := (n + 1 : ℕ) * (1 / 2 - γ)
  let g := aR * (T - θ) - (n + 1 : ℕ) * (1 + η)
  have hgform : g = ε / 16 * ((5 - ε) * (n + 1 : ℕ) - (2 + ε)) := by
    dsimp [g, aR, T, θ, η, γ]
    push_cast
    ring
  have hg : 0 < g := by
    rw [hgform]
    have hfive : 0 ≤ 5 - ε := by linarith
    have hmul : 5 - ε ≤ (5 - ε) * (n + 1 : ℕ) := by
      have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (Nat.le_add_left 1 n)
      nlinarith
    have hbracket : 0 < (5 - ε) * (n + 1 : ℕ) - (2 + ε) := by
      nlinarith
    positivity
  let H : ℕ := 8 * rothCoordinateBase α
  let C : ℝ := 8 * H * max 1 |α|
  have hH : 1 ≤ H := by
    dsimp [H]
    have := rothCoordinateBase_pos α
    omega
  have hC : 1 ≤ C := by
    dsimp [C]
    have hmax : (1 : ℝ) ≤ max 1 |α| := le_max_left _ _
    have hHR : (1 : ℝ) ≤ H := by exact_mod_cast hH
    nlinarith
  obtain ⟨QH, hQH⟩ := roth_exists_rpow_threshold_of ((H : ℝ) ^ 2) hδ
  obtain ⟨QC, hQC⟩ := roth_exists_rpow_threshold_of (C ^ 2) (by positivity : 0 < g / 2)
  let N := max Q (max 2 (max QH QC))
  have hQN : Q ≤ N := le_max_left _ _
  have htwoN : 2 ≤ N :=
    (le_max_left 2 (max QH QC)).trans (le_max_right Q (max 2 (max QH QC)))
  have hQHN : QH ≤ N :=
    (le_max_left QH QC).trans (le_max_right 2 (max QH QC)) |>.trans
      (le_max_right Q (max 2 (max QH QC)))
  have hQCN : QC ≤ N :=
    (le_max_right QH QC).trans (le_max_right 2 (max QH QC)) |>.trans
      (le_max_right Q (max 2 (max QH QC)))
  have ha : 0 < a := by
    dsimp [a, aR, σ]
    linarith
  have hAsub : A ⊆ {q : ℚ |
      |α - (q : ℝ)| < 1 / 𝒜         (q.den : ℝ) a} := by
    intro q hq
    simpa [A, a] using hq.1
  obtain ⟨q, hqA, hq0N, hchain⟩ :=
    roth_ridout_exists_approximation_chain (α := α) (p := a) ha A hAsub hinf
      n N K
  have happrox : ∀ h,
      |α - (q h : ℝ)| < 1 / 𝒜         ((q h).den : ℝ) a :=
    fun h ↦ hAsub (hqA h)
  have hwit : ∀ h, ∃ av bv : ι → ℕ,
      ((∏ l ∈ S, p l ^ av l : ℕ) : ℤ) ∣ (q h).num ∧
      (∏ l ∈ S, p l ^ bv l) ∣ (q h).den ∧
      ∀ l ∈ S,
        𝒜         ((q h).den : ℝ) (μ l) ≤ (p l : ℝ) ^ av l ∧
        𝒜         ((q h).den : ℝ) (ν l) ≤ (p l : ℝ) ^ bv l := by
    intro h
    exact (hqA h).2
  choose av bv hav using hwit
  let d : Fin (n + 1) → ℕ := fun h ↦ (q h).den
  have hKone : 1 ≤ K := hKpos
  have hdstep : ∀ i : Fin n, d i.castSucc ≤ d i.succ := by
    intro i
    calc
      d i.castSucc = d i.castSucc ^ 1 := (pow_one _).symm
      _ ≤ d i.castSucc ^ K :=
        pow_le_pow_right₀ (q i.castSucc).pos hKone
      _ ≤ d i.succ := (hchain i).le
  have hdmono : Monotone d := Fin.monotone_iff_le_succ.mpr hdstep
  have hd0two : 2 ≤ d 0 := htwoN.trans hq0N.le
  have hd : ∀ h, 2 ≤ d h := fun h ↦ hd0two.trans (hdmono (Fin.zero_le h))
  obtain ⟨r, hrlarge, hranti, hsep, hpower, hsum, hupper⟩ :=
    roth_exists_balanced_degrees d K R δ β η hd hdmono hchain
      hβ hβδ hη hβn hK
  have hrpos : ∀ h, 0 < r h := fun h ↦
    lt_of_lt_of_le 𝔈               (hRone.trans (hrlarge h))
  obtain ⟨c, hc, hcvan, hcbalanced, hcl1⟩ :=
    roth_ridout_exists_auxiliary_coeff α hα hrpos
      (by omega : 0 < n + 1) hγ hγhalf
      (by simpa [D] using hparamStrict) (by simpa [D] using hparamHalf)
  let P := rothMvOfCoeff c
  have hPne : P ≠ 0 := rothMvOfCoeff_ne_zero hc
  have hPdegree : rothDegreeBound P r := rothMvOfCoeff_degreeBound c
  have hPvan : rothMvVanishesBelow
      (𝒥                (algebraMap ℤ ℝ) P) (fun _h ↦ α) r T := by
    exact rothVanishesBelow_to_mv hcvan
  have hheight : (rothMvL1 P : ℝ) ≤
      𝒜         (q 0).den (δ * r 0) := by
    have hbase : (H : ℝ) ^ 2 ≤ 𝒜         (q 0).den δ :=
      hQH _ (hQHN.trans hq0N.le)
    calc
      (rothMvL1 P : ℝ) ≤ ((H ^ (∑ h, r h) : ℕ) : ℝ) := by
        exact_mod_cast hcl1
      _ = (H : ℝ) ^ (∑ h, r h) := by norm_cast
      _ ≤ 𝒜         (q 0).den (δ * r 0) :=
        roth_pow_le_rpow_of_le_twice H (q 0).den δ (∑ h, r h) (r 0)
          (by exact_mod_cast hH) (by positivity) hsum hbase
  let Q₀ : ℝ := ((q 0).den : ℝ) ^ r 0
  have hQ₀ : 1 < Q₀ := by
    dsimp [Q₀]
    apply one_lt_pow₀
    · exact_mod_cast hd0two
    · exact (hrpos 0).ne'
  have hpowerR : ∀ h, Q₀ ≤ ((q h).den : ℝ) ^ r h := by
    intro h
    dsimp [Q₀]
    exact_mod_cast hpower h
  have herr : ∀ l : RothMvIndex (n + 1),
      ∏ h, |(q h : ℝ) - α| ^ l h ≤
        𝒜         Q₀ (-a * rothMvWeight r l) := by
    exact roth_product_approximation_bound_of_den_power (fun _h ↦ α) q r hrpos
      a Q₀ ha.le (zero_lt_one.trans hQ₀) hpowerR happrox
  have hdenUpper : (rothDenProduct q r : ℝ) ≤
      𝒜         Q₀ ((n + 1 : ℕ) * (1 + η)) := by
    apply roth_denProduct_le_rpow q r Q₀ η (zero_le_one.trans hQ₀.le)
    intro h
    simpa [Q₀, d] using hupper h
  let F : ℝ :=
    (((8 ^ (∑ h, r h) * rothMvL1 P : ℕ) : ℝ) *
      ∏ _h : Fin (n + 1), max 1 |α| ^ r _h)
  have hFnonneg : 0 ≤ F := by dsimp [F]; positivity
  have hF : F ≤ 𝒜         Q₀ (g / 2) := by
    have hCbase : C ^ 2 ≤ 𝒜         (q 0).den (g / 2) :=
      hQC _ (hQCN.trans hq0N.le)
    have hCpow : C ^ (∑ h, r h) ≤
        𝒜         (q 0).den ((g / 2) * r 0) :=
      roth_pow_le_rpow_of_le_twice C (q 0).den (g / 2) (∑ h, r h) (r 0)
        hC (by positivity) hsum hCbase
    have hraw : F ≤ C ^ (∑ h, r h) := by
      dsimp [F, C]
      rw [𝒹                         ]
      have hcl1R : (rothMvL1 P : ℝ) ≤ (H : ℝ) ^ (∑ h, r h) := by
        exact_mod_cast hcl1
      calc
        ((8 ^ (∑ h, r h) * rothMvL1 P : ℕ) : ℝ) *
              max 1 |α| ^ (∑ h, r h) ≤
            ((8 : ℝ) ^ (∑ h, r h) * (H : ℝ) ^ (∑ h, r h)) *
              max 1 |α| ^ (∑ h, r h) := by
                push_cast
                gcongr
        _ = (8 * (H : ℝ) * max 1 |α|) ^ (∑ h, r h) := by
          rw [mul_pow, mul_pow]
    refine hraw.trans (hCpow.trans_eq ?_)
    dsimp [Q₀]
    calc
      𝒜         (q 0).den ((g / 2) * r 0) =
          𝒜         (q 0).den ((r 0 : ℝ) * (g / 2)) := by congr 1; ring
      _ = 𝒜         (𝒜         (q 0).den (r 0 : ℝ)) (g / 2) :=
        𝓏             (by positivity) _ _
      _ = 𝒜         (((q 0).den : ℝ) ^ r 0) (g / 2) := by
        congr 1
        exact 𝒸                 _ _
  have hmaster : (rothDenProduct q r : ℝ) * F <
      𝒜         Q₀ (aR * (T - θ)) := by
    apply roth_mul_lt_rpow Q₀ (rothDenProduct q r) F
      ((n + 1 : ℕ) * (1 + η)) (g / 2) (aR * (T - θ)) hQ₀
      hFnonneg hdenUpper hF
    dsimp [g]
    nlinarith
  let s := σ * (T - θ)
  have hdiv : ∀ i : RothMvIndex (n + 1), rothMvWeight r i ≤ θ →
      ∃ G : ℕ, 𝒜         Q₀ s ≤ G ∧
        (G : ℤ) ∣ rothClearEval (rothMvHasse i P) q r := by
    intro i hi
    simpa [P, s, σ] using
      roth_ridout_exists_hasse_clear_divisor S p q r av bv μ ν c Q₀ T θ i
        hrpos hQ₀ hθ.le hμ hν hpowerR
        (fun h ↦ (hav h).1) (fun h ↦ (hav h).2.1)
        (fun h l hl ↦ (hav h).2.2 l hl |>.1)
        (fun h l hl ↦ (hav h).2.2 l hl |>.2)
        hcbalanced hi
  have hmaster' : (rothDenProduct q r : ℝ) *
        (((8 ^ (∑ h, r h) * rothMvL1 P : ℕ) : ℝ) *
          ∏ h, max 1 |(fun _h : Fin (n + 1) ↦ α) h| ^ r h) <
      𝒜         Q₀ (s + a * (T - θ)) := by
    rw [show s + a * (T - θ) = aR * (T - θ) by
      dsimp [s, a]
      ring]
    simpa [F] using hmaster
  have hzero := roth_ridout_hasse_eq_zero_at_rational_of_taylor_bound P
    (fun _h ↦ α) q r hrpos hPdegree T a Q₀ θ s hPvan
    ha.le hQ₀ herr hdiv hmaster'
  have hratvan := roth_rational_vanishing_of_real_hasse_zero P q r θ hzero
  let X : RothLemmaInput n δ Q R := {
    P := P
    r := r
    q := q
    P_ne := hPne
    P_degree := hPdegree
    r_large := hrlarge
    den_large := hQN.trans hq0N.le
    den_monotone := by simpa [d] using hdmono
    r_antitone := hranti
    separated := hsep
    den_power := by simpa [d] using hpower
    height := hheight
  }
  exact hRoth X hratvan

/-- **Roth's theorem with divisibility conditions.** Let $\alpha$ be a real algebraic number, let
$0 < \varepsilon \le 1$, and let $S$ be a finite index set carrying, for each $l \in S$, a natural
number $p_l$ and reals $\mu_l, \nu_l \ge 0$ with $\sigma = \sum_{l \in S} (\mu_l + \nu_l)$ less
than $2 + \varepsilon$. Then there are only finitely many rationals $q$, written in lowest terms
with numerator $n$ and denominator $d \ge 1$, such that
$|\alpha - q| < 1/d^{2 + \varepsilon - \sigma}$ and there are exponents $a_l, b_l \in \mathbb{N}$
for $l \in S$ with $\prod_{l \in S} p_l^{a_l}$ dividing $n$, $\prod_{l \in S} p_l^{b_l}$ dividing
$d$, and $d^{\mu_l} \le p_l^{a_l}$ and $d^{\nu_l} \le p_l^{b_l}$ for every $l \in S$.

Taking $S$ empty gives the usual archimedean approximation statement. -/
theorem finite_of_divisible_approximations
    (α : ℝ) (hα : IsAlgebraic ℚ α)
    (ε : ℝ) (hε : 0 < ε) (hεone : ε ≤ 1)
    {ι : Type*} (S : Finset ι) (p : ι → ℕ) (μ ν : ι → ℝ)
    (hμ : ∀ l ∈ S, 0 ≤ μ l) (hν : ∀ l ∈ S, 0 ≤ ν l)
    (hσ : ∑ l ∈ S, (μ l + ν l) < 2 + ε) :
    𝔬          {q : ℚ |
      |α - (q : ℝ)| <
          1 / 𝒜         (q.den : ℝ) (2 + ε - ∑ l ∈ S, (μ l + ν l)) ∧
        ∃ a b : ι → ℕ,
          ((∏ l ∈ S, p l ^ a l : ℕ) : ℤ) ∣ q.num ∧
          (∏ l ∈ S, p l ^ b l) ∣ q.den ∧
          ∀ l ∈ S,
            𝒜         (q.den : ℝ) (μ l) ≤ (p l : ℝ) ^ a l ∧
            𝒜         (q.den : ℝ) (ν l) ≤ (p l : ℝ) ^ b l} :=
  roth_ridout_finite_approximations_small_exponent α hα ε hε hεone
    S p μ ν hμ hν hσ
end MathlibExt.NumberTheory.RothAuxiliary

end

open scoped BigOperators
open Finset

private def primeAt : Fin 2 → ℕ := ![2, 3]
private def valuation (n : ℕ) (i : Fin 2) := padicValNat (primeAt i) n
private def smooth (n : ℕ) := ∏ i, primeAt i ^ valuation n i

private theorem smooth_eq (n : ℕ) :
    smooth n = 2 ^ padicValNat 2 n * 3 ^ padicValNat 3 n := by
  simp [smooth, valuation, primeAt, Fin.prod_univ_two]

private theorem smooth_dvd (n : ℕ) : smooth n ∣ n := by
  rw [smooth_eq]
  exact (((by decide : 𝖊           2 3).pow_left _).pow_right _).mul_dvd_of_dvd_of_dvd
    pow_padicValNat_dvd pow_padicValNat_dvd

private theorem smooth_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    smooth (a*b) = smooth a * smooth b := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  simp only [smooth_eq, padicValNat.mul ha.ne' hb.ne', pow_add]
  ring

/-- Round both logarithmic weights down. Their sum stays at most one because
the two prime powers have product dividing the integer. -/
private theorem weight_grid {t : ℝ} (ht : 0 < t) :
    ∃ T : Set (Fin 2 → ℝ), T.Finite ∧
      (∀ y ∈ T, (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1) ∧
      ∀ n d : ℕ, 0 < n → n ≤ d → 1 < d →
        ∃ y ∈ T, (∀ i, (d : ℝ) ^ y i ≤ (primeAt i : ℝ) ^ valuation n i) ∧
          (smooth n : ℝ) ≤ (d : ℝ) ^ ((∑ i, y i) + 2*t) := by
  classical
  obtain ⟨M,hM⟩ := exists_nat_gt (1 / t)
  have hMp : (0 : ℝ) < M := (by positivity : (0 : ℝ) < 1 / t).trans hM
  let grid (v : Fin 2 → Fin (M+1)) (i : Fin 2) : ℝ := (v i).val / M
  let T := {y ∈ 𝕹         grid | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1}
  refine ⟨T, (𝕺                grid).subset (fun _ h ↦ h.1), fun _ h ↦ h.2, ?_⟩
  intro n d hn hnd hd
  have hd' : (1 : ℝ) < d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans hd'
  let x (i : Fin 2) := Real.logb d ((primeAt i : ℝ) ^ valuation n i)
  have hp i : (1 : ℝ) ≤ primeAt i := by fin_cases i <;> norm_num [primeAt]
  have hx i : 0 ≤ x i := Real.logb_nonneg hd' (one_le_pow₀ (hp i))
  have heq i : (d : ℝ) ^ x i = (primeAt i : ℝ) ^ valuation n i :=
    Real.rpow_logb hd0 hd'.ne' (pow_pos (zero_lt_one.trans_le (hp i)) _)
  have hprod : (d : ℝ) ^ (∑ i, x i) = smooth n := by
    rw [Fin.sum_univ_two, 𝓘             hd0, heq, heq, smooth, Fin.prod_univ_two]
    push_cast
    rfl
  have hs : ∑ i, x i ≤ 1 := (Real.rpow_le_rpow_left_iff hd').mp (by
    rw [hprod, 𝕒            ]
    exact_mod_cast (𝔖             hn (smooth_dvd n)).trans hnd)
  have hx1 i : x i ≤ 1 :=
    (𝓭                    (fun j _ ↦ hx j) (𝓌               i)).trans hs
  let v (i : Fin 2) : Fin (M+1) := ⟨⌊x i * M⌋₊, by
    exact Nat.lt_succ_of_le (Nat.floor_le_of_le (by
      simpa using mul_le_mul_of_nonneg_right (hx1 i) hMp.le))⟩
  have hlo i : grid v i ≤ x i := (div_le_iff₀ hMp).mpr (𝖅            (mul_nonneg (hx i) hMp.le))
  have hhi i : x i ≤ grid v i + t := by
    have h := 𝕨                    (x i * M)
    have hm := (div_lt_iff₀ ht).mp hM
    dsimp [grid,v]
    rw [div_add', le_div_iff₀ hMp] <;> linarith
  refine ⟨grid v, ⟨⟨v,rfl⟩, fun i ↦ by dsimp [grid]; positivity,
    (𝔫                 fun i _ ↦ hlo i).trans hs⟩, fun i ↦ ?_, ?_⟩
  · rw [← heq]
    exact 𝒱                                hd'.le (hlo i)
  · rw [← hprod]
    apply 𝒱                                hd'.le
    simp only [Fin.sum_univ_two]
    linarith [hhi 0, hhi 1]

private theorem ordered_pairs (ε C : ℝ) (hε : 0 < ε) (hC : 0 < C) :
    ∃ F : Set (ℕ × ℕ), F.Finite ∧ ∀ n d : ℕ, 0 < n → n ≤ d → 𝖊           n d →
      (n : ℝ) * ((d : ℝ) - n) * (d : ℝ)^ε ≤ C * (smooth n : ℝ) * (smooth d : ℝ) →
      (n,d) ∈ F := by
  classical
  let t := min (ε / 8) 1
  have ht : 0 < t := lt_min (by linarith) one_pos
  have ht1 : t ≤ 1 := min_le_right _ _
  have htε : t ≤ ε / 8 := min_le_left _ _
  obtain ⟨T,hT,hweight,hgrid⟩ := weight_grid ht
  let R (u v : Fin 2 → ℝ) := {q : ℚ |
    |1 - (q : ℝ)| < 1 / (q.den : ℝ) ^ (2 + t - ∑ i, (u i + v i)) ∧
    ∃ a b : Fin 2 → ℕ, ((∏ i, primeAt i ^ a i : ℕ) : ℤ) ∣ q.num ∧
      (∏ i, primeAt i ^ b i) ∣ q.den ∧
      ∀ i, (q.den : ℝ) ^ u i ≤ (primeAt i : ℝ) ^ a i ∧
        (q.den : ℝ) ^ v i ≤ (primeAt i : ℝ) ^ b i}
  have hR u (hu : u ∈ T) v (hv : v ∈ T) : (R u v).Finite := by
    simpa [R] using MathlibExt.NumberTheory.RothAuxiliary.finite_of_divisible_approximations
      1 isAlgebraic_one t ht ht1 𝒻           primeAt u v
      (fun i _ ↦ (hweight u hu).1 i) (fun i _ ↦ (hweight v hv).1 i)
      (by rw [𝓈                     ]; linarith [(hweight u hu).2, (hweight v hv).2])
  let Q := ⋃ u ∈ T, ⋃ v ∈ T, R u v
  have hQ : Q.Finite := hT.biUnion fun u hu ↦ hT.biUnion (hR u hu)
  obtain ⟨A,hA⟩ := 𝓵.1                      
    ((𝔁.1                    (tendsto_rpow_atTop ht)) (2*C+1))
  obtain ⟨N,hN⟩ := exists_nat_gt (max A 2)
  let box := Set.Iic N ×ˢ Set.Iic N
  refine ⟨box ∪ (fun q : ℚ ↦ (q.num.natAbs,q.den)) '' Q,
    ((𝔍              N).prod (𝔍              N)).union (hQ.image _), ?_⟩
  intro n d hn hnd hcop h
  by_cases hs : d ≤ N
  · exact Or.inl ⟨hnd.trans hs, hs⟩
  have hNd : (N : ℝ) ≤ d := by exact_mod_cast (by omega : N ≤ d)
  have hd : (1 : ℝ) < d := by linarith [le_max_right A 2]
  have hd0 := zero_lt_one.trans hd
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnd' : (n : ℝ) ≤ d := by exact_mod_cast hnd
  have hCsmall : 2*C < (d : ℝ)^t := by
    linarith [hA (d : ℝ) (((le_max_left A 2).trans hN.le).trans hNd)]
  have hsn : (smooth n : ℝ) ≤ n := by exact_mod_cast 𝔖             hn (smooth_dvd n)
  have hsd : (smooth d : ℝ) ≤ d := by exact_mod_cast 𝔖             (hn.trans_le hnd) (smooth_dvd d)
  have hrough : (n : ℝ) * ((d : ℝ)-n) * (d : ℝ)^ε ≤ C*n*d :=
    h.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsn hC.le) hsd (by positivity) (by positivity))
  have hnear : (d : ℝ) ≤ 2*n := by
    by_contra! bad
    have h' : ((d : ℝ)-n) * (d : ℝ)^ε ≤ C*d := by
      apply le_of_mul_le_mul_left (a := (n : ℝ)) _ hn0
      linarith only [hrough]
    have hlarge := hCsmall.trans_le (𝒱                                hd.le (by linarith : t ≤ ε))
    nlinarith [mul_lt_mul_of_pos_left hlarge (by linarith : 0 < (d : ℝ)-n),
      mul_lt_mul_of_pos_left bad hC]
  have hdNat : 1 < d := by exact_mod_cast hd
  obtain ⟨u,hu,huval,hus⟩ := hgrid n d hn hnd hdNat
  obtain ⟨v,hv,hvval,hvs⟩ := hgrid d d (hn.trans_le hnd) le_rfl hdNat
  let q : ℚ := ⟨n,d,(by omega),hcop⟩
  refine Or.inr ⟨q, 𝕼               hu (𝕼               hv ?_), by simp [q]⟩
  refine ⟨?_, valuation n, valuation d, ?_, smooth_dvd d, fun i ↦ ⟨huval i,hvval i⟩⟩
  · have hq : (q : ℝ) = (n : ℝ) / d := by rw [Rat.cast_def]; simp [q]
    have herr : |1 - (q : ℝ)| = ((d : ℝ)-n) / d := by
      rw [hq, ← div_self hd0.ne' (a := (d : ℝ)), ← sub_div, abs_div,
        abs_of_nonneg (sub_nonneg.mpr hnd'), abs_of_pos hd0]
    rw [herr]
    change ((d : ℝ)-n) / d < 1 / (d : ℝ) ^ _
    let s := ∑ i, (u i + v i)
    have hprod : (smooth n : ℝ) * (smooth d : ℝ) ≤ (d : ℝ)^(s+4*t) := by
      have he : s + 4*t = ((∑ i, u i) + 2*t) + ((∑ i, v i) + 2*t) := by
        dsimp [s]; rw [𝓈                     ]; ring
      rw [he, 𝓘             hd0]
      exact mul_le_mul hus hvs (by positivity) (by positivity)
    have hbase : ((d : ℝ)-n) / d * (d : ℝ)^(2+ε) ≤ 2*C*((d : ℝ)^(s+4*t)) := by
      rw [𝓘             hd0, Real.rpow_two]
      calc
        _ = (d : ℝ) * ((d : ℝ)-n) * (d : ℝ)^ε := by
          field_simp
        _ ≤ 2*n * ((d : ℝ)-n) * (d : ℝ)^ε :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnear (by linarith)) (by positivity)
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hprod hC.le]
    have he : (d : ℝ)^(2+t-s) * (d : ℝ)^(s+5*t) ≤ (d : ℝ)^(2+ε) := by
      rw [← 𝓘             hd0]
      exact 𝒱                                hd.le (by linarith)
    have hconst : 2*C*((d : ℝ)^(s+4*t)) < (d : ℝ)^(s+5*t) := by
      rw [show s+5*t = t+(s+4*t) by ring, 𝓘             hd0 t (s+4*t)]
      exact mul_lt_mul_of_pos_right hCsmall (by positivity)
    apply (lt_div_iff₀ (𝔂                    hd0 _)).2
    apply lt_of_mul_lt_mul_right (a := (d : ℝ)^(s+5*t)) _ (by positivity)
    calc
      _ = (((d : ℝ)-n)/d) * ((d : ℝ)^(2+t-s) * (d : ℝ)^(s+5*t)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he (div_nonneg (by linarith) hd0.le)
      _ < _ := by simpa using hbase.trans_lt hconst
  · change ((smooth n : ℕ) : ℤ) ∣ (n : ℤ)
    exact_mod_cast smooth_dvd n

open OMA.S_mo_330781 (restrictedRadical)

private theorem smooth_eq_factorization (n : ℕ) :
    smooth n = 2 ^ n.factorization 2 * 3 ^ n.factorization 3 := by
  rw [smooth_eq, 𝕤                     n 𝔪            , 𝕤                     n 𝔚              ]

private theorem power_factorization_le {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    p ^ n.factorization p ≤ n :=
  𝔖             hn ((hp.pow_dvd_iff_le_factorization hn.ne').2 le_rfl)

private theorem factorization_mul_of_dvd_left {p a b : ℕ} (hp : p.Prime)
    (hab : a.Coprime b) (hpa : p ∣ a) : (a * b).factorization p = a.factorization p := by
  have hpb : ¬ p ∣ b := by
    intro hpb
    have hd := 𝖉           hpa hpb
    rw [hab.gcd_eq_one] at hd
    exact hp.ne_one (𝖈.mp           hd)
  rw [𝓱                                      hab, 𝓋                                    hpb, add_zero]

private theorem power_factorization_mul_bound {p a b B : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (haB : a ≤ B) (hbB : b ≤ B) :
    p ^ (a * b).factorization p ≤ B := by
  by_cases hpa : p ∣ a
  · rw [factorization_mul_of_dvd_left hp hab hpa]
    exact (power_factorization_le hp ha).trans haB
  · rw [𝓱                                      hab, 𝓋                                    hpa, zero_add]
    exact (power_factorization_le hp hb).trans hbB

/-- A prime dividing the smaller summand contributes a power at most that summand.
The other prime contributes a power at most the sum. -/
private theorem smooth_bound_of_dvd_smaller {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (hdvd : 2 ∣ a ∨ 3 ∣ a) :
    smooth (a * b * (a + b)) ≤ a * (a + b) := by
  let c := a + b
  have hc : 0 < c := by dsimp [c]; omega
  have hac : a.Coprime c := Nat.coprime_self_add_right.mpr hab
  have hbc : b.Coprime c := 𝕐.mpr                          hab.symm
  have habc : a.Coprime (b * c) := hab.mul_right hac
  have power_bound (p : ℕ) (hp : p.Prime) : p ^ (a * (b * c)).factorization p ≤ c := by
    by_cases hpa : p ∣ a
    · rw [factorization_mul_of_dvd_left hp habc hpa]
      exact (power_factorization_le hp ha).trans (by dsimp [c]; omega)
    · rw [𝓱                                      habc,
        𝓋                                    hpa, zero_add]
      exact power_factorization_mul_bound hp hb hc hbc (by dsimp [c]; omega) le_rfl
  change smooth (a * b * c) ≤ a * c
  rw [mul_assoc, smooth_eq_factorization]
  rcases hdvd with h₂ | h₃
  · rw [factorization_mul_of_dvd_left 𝔪             habc h₂]
    exact 𝖁              (power_factorization_le 𝔪             ha) (power_bound 3 𝔚              )
  · rw [factorization_mul_of_dvd_left 𝔚               habc h₃]
    rw [mul_comm a c]
    exact 𝖁              (power_bound 2 𝔪            ) (power_factorization_le 𝔚               ha)

private theorem smooth_bound_from_quality {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {ε : ℝ} (hε : 0 < ε)
    (hquality : 1 + ε < 𝓺        ((a + b : ℕ) : ℝ) /
      𝓺        (restrictedRadical (a * b * (a + b)) : ℝ)) :
    (a : ℝ) * (b : ℝ) * ((a + b : ℕ) : ℝ) ^ (1 - 1 / (1 + ε)) <
      (smooth (a * b * (a + b)) : ℝ) := by
  let c := a + b
  let n := a * b * c
  let r := restrictedRadical n
  let α : ℝ := 1 / (1 + ε)
  have hc1 : (1 : ℝ) < c := by exact_mod_cast (show 1 < c by dsimp [c]; omega)
  have hc0 := zero_lt_one.trans hc1
  have hlog : 0 < 𝓺        (r : ℝ) := by
    by_contra! hlog
    have hnonpos := div_nonpos_of_nonneg_of_nonpos (Real.log_nonneg hc1.le) hlog
    change 1 + ε < 𝓺        (c : ℝ) / 𝓺        (r : ℝ) at hquality
    linarith
  have hr : 0 < (r : ℝ) := by
    exact_mod_cast (show 0 < r by
      by_contra! hr
      have : r = 0 := 𝔙                      hr
      simp [this] at hlog)
  have hrpow : (r : ℝ) < (c : ℝ) ^ α := by
    have hlt := (lt_div_iff₀ hlog).1 hquality
    change (1 + ε) * 𝓺        (r : ℝ) < 𝓺        (c : ℝ) at hlt
    apply (Real.log_lt_log_iff hr (𝔂                    hc0 _)).1
    rw [Real.log_rpow hc0]
    have hdiv := (lt_div_iff₀ (by linarith : 0 < 1 + ε)).2
      (show 𝓺        (r : ℝ) * (1 + ε) < 𝓺        (c : ℝ) by simpa [mul_comm] using hlt)
    dsimp [α]
    rwa [one_div, mul_comm, ← div_eq_mul_inv]
  have hcore : n / smooth n ≤ r := by
    dsimp [r, restrictedRadical]
    rw [← smooth_eq_factorization]
    split <;> split <;> omega
  have hmul : (n / smooth n : ℕ) * smooth n = n := Nat.div_mul_cancel (smooth_dvd n)
  have hs : (0 : ℝ) < smooth n := by
    rw [smooth_eq]
    positivity
  have hpow : (c : ℝ) ^ (1 - α) * (c : ℝ) ^ α = (c : ℝ) := by
    rw [← 𝓘             hc0, sub_add_cancel, 𝕒            ]
  change (a : ℝ) * (b : ℝ) * (c : ℝ) ^ (1 - α) < (smooth n : ℝ)
  apply lt_of_mul_lt_mul_right (a := (c : ℝ) ^ α) _ (by positivity)
  calc
    _ = (n : ℝ) := by rw [mul_assoc, hpow]; simp [n]
    _ = ((n / smooth n : ℕ) : ℝ) * (smooth n : ℝ) := by exact_mod_cast hmul.symm
    _ < (c : ℝ) ^ α * (smooth n : ℝ) :=
      mul_lt_mul_of_pos_right ((show ((n / smooth n : ℕ) : ℝ) ≤ r by exact_mod_cast hcore).trans_lt hrpow) hs
    _ = (smooth n : ℝ) * (c : ℝ) ^ α := mul_comm _ _

/-- For a large sorted triple the prime powers contributing to quality must lie in the two larger entries. -/
private theorem smooth_eq_of_large_quality {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (hle : a ≤ b) {δ : ℝ}
    (hlarge : 2 < ((a + b : ℕ) : ℝ) ^ δ)
    (hquality : (a : ℝ) * (b : ℝ) * ((a + b : ℕ) : ℝ) ^ δ <
      (smooth (a * b * (a + b)) : ℝ)) :
    smooth (a * b * (a + b)) = smooth b * smooth (a + b) := by
  let c := a + b
  have hc : 0 < c := Nat.add_pos_left ha b
  have hcoprime : ¬ (2 ∣ a ∨ 3 ∣ a) := by
    intro hdvd
    have hbound : (smooth (a * b * c) : ℝ) ≤ (a : ℝ) * (c : ℝ) := by
      exact_mod_cast smooth_bound_of_dvd_smaller ha hb hab hdvd
    have hc_le : (c : ℝ) ≤ 2 * (b : ℝ) := by
      exact_mod_cast (show c ≤ 2 * b by dsimp [c]; omega)
    have habpos : (0 : ℝ) < (a : ℝ) * (b : ℝ) := by positivity
    change 2 < (c : ℝ) ^ δ at hlarge
    have hlt := mul_lt_mul_of_pos_left hlarge habpos
    nlinarith only [hbound, hquality, hlt, mul_le_mul_of_nonneg_left hc_le (𝓗               a)]
  have ha1 : smooth a = 1 := by
    simp [smooth_eq_factorization, 𝓋                                    (fun h ↦ hcoprime (Or.inl h)),
      𝓋                                    (fun h ↦ hcoprime (Or.inr h))]
  rw [smooth_mul (𝕧           ha hb) hc, smooth_mul ha hb, ha1, one_mul]

private theorem finite_sorted_cover
    (ε : ℝ) (hε : 0 < ε) :
    ∃ T : Set (ℕ × ℕ × ℕ), T.Finite ∧ ∀ a b : ℕ, 0 < a → 0 < b → a ≤ b →
      a.Coprime b →
      1 + ε < 𝓺        ((a + b : ℕ) : ℝ) /
        𝓺        (restrictedRadical (a * b * (a + b)) : ℝ) →
      (a, b, a + b) ∈ T := by
  let δ : ℝ := 1 - 1 / (1 + ε)
  have hδ : 0 < δ := by
    dsimp [δ]
    have : 1 / (1 + ε) < 1 := (div_lt_iff₀ (by linarith : 0 < 1 + ε)).2 (by linarith)
    linarith
  obtain ⟨F, hF, hcover⟩ := ordered_pairs δ 1 hδ one_pos
  obtain ⟨A, hA⟩ := 𝓵.1                      
    ((𝔁.1                    (tendsto_rpow_atTop hδ)) (3 : ℝ))
  obtain ⟨N, hN⟩ := exists_nat_gt A
  let decode (p : ℕ × ℕ) : ℕ × ℕ × ℕ := (p.2 - p.1, p.1, p.2)
  refine ⟨(Set.Iic N ×ˢ (Set.Iic N ×ˢ Set.Iic N)) ∪ decode '' F,
    ((𝔍              N).prod ((𝔍              N).prod (𝔍              N))).union (hF.image _), ?_⟩
  intro a b ha hb hab hcop hq
  by_cases hsmall : a + b ≤ N
  · exact Or.inl ⟨show a ≤ N by omega, show b ≤ N by omega, hsmall⟩
  have hbig : A ≤ ((a + b : ℕ) : ℝ) := hN.le.trans (by exact_mod_cast (le_of_lt (lt_of_not_ge hsmall)))
  have hlarge : 2 < ((a + b : ℕ) : ℝ) ^ δ := (by norm_num : (2 : ℝ) < 3).trans_le (hA _ hbig)
  have hpart := smooth_bound_from_quality ha hb hε hq
  change (a : ℝ) * (b : ℝ) * ((a + b : ℕ) : ℝ) ^ δ < _ at hpart
  have hsmooth := smooth_eq_of_large_quality ha hb hcop hab hlarge hpart
  have hmem : (b, a + b) ∈ F := by
    apply hcover b (a + b) hb (by omega) (𝕐.mpr                          hcop.symm)
    rw [𝕞           , add_sub_cancel_right, one_mul, mul_comm (b : ℝ) (a : ℝ)]
    rw [hsmooth, 𝓢           ] at hpart
    exact_mod_cast hpart.le
  exact Or.inr ⟨(b, a + b), hmem, by simp [decode]⟩

theorem OMA.reusedParent : type_of% @OMA.S_mo_330781.main := by
  intro ε hε
  obtain ⟨T, hT, hcover⟩ := finite_sorted_cover ε hε
  let swap (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (t.2.1, t.1, t.2.2)
  refine (hT.union (hT.image swap)).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hcop, hq⟩
  change a + b = c at hc
  subst c
  rcases le_total a b with hab | hba
  · exact Or.inl (hcover a b ha hb hab hcop hq)
  · refine Or.inr ⟨(b, a, b + a), hcover b a hb ha hba hcop.symm ?_, ?_⟩
    · simpa only [𝖆            b a, 𝖃            b a] using hq
    · simp [swap, 𝖆           ]

theorem OMA.solution : OMA.R_mo_330781_R1.H2 := by
  exact (OMA.R_mo_330781_R1.reduction_mp OMA.reusedParent).2
