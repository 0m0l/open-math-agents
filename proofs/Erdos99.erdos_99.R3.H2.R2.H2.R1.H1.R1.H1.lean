import OMAReductions.R_Erdos99_erdos_99_R3_H2_R2_H2_R1_H1_R1
import Mathlib
/-! Exact internal-diameter child H1.
Credit: @psykoescapes. Adapted from Naveen Stewart and Factory
(6ac62e9246e8433fd5cec887b956282201c992be), including the matching
selector changes described below. This file combines selected declarations,
omits unused interfaces and explanatory text, and abbreviates helper names and spacing.
The public conclusion uses only the six required core fields.
The following notices refer to their original source modules. -/
/-
Stewart–Factory sources redistributed under Apache-2.0. The full
licence and inherited NOTICE follow. Vasily Psykovsky directed the work.
AI assistance contributed to mathematical reconstruction, proof drafting
and Lean adaptation. Retained source notices describe modifications.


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

Erdős Problem 99 in Lean: the target reduced to one open statement
Prepared by AI agents (Factory Droid).

This repository contains Lean text of the following work, and Lean text adapted from it.

    Erdos-99-Partial, a Lean development by Naveen Stewart
    https://github.com/Naveen18888/Erdos-99-Partial
    commit d2bab08b0fbd5537310ec2e859107bbc042dd64d (short: d2bab08)
    Licensed under the Apache License, Version 2.0. A copy of the licence is in the file LICENSE.

The Lean files of that commit carry no copyright header, and the commit has no NOTICE file.
The list below follows the headers of the files of this repository and the logs of the project.

Files of this repository that contain or adapt its text
--------------------------------------------------------

Every file of the groups 1 to 3 starts with a comment that names the source repository, the source files,
the commit, the licence and the changes.

1. Its six Lean files, cut down and adapted.

    SRC/Reduction/Core01.lean      from Erdos99Proof/Core01.lean
    SRC/Reduction/Core02.lean      from Erdos99Proof/Core02.lean
    SRC/Reduction/Core03.lean      from Erdos99Proof/Core03.lean
    SRC/Reduction/Core04.lean      from Erdos99Proof/Core04.lean
    SRC/Reduction/Core05.lean      from Erdos99Proof/Core05.lean
    SRC/Reduction/Solution.lean    from Solution.lean

2. Files in which every declaration is his, copied with the changes that the header of each file names.

    SRC/SkeletonChain/SkeletonRelease.lean         72 declarations of Erdos99Proof/Core01.lean, Core02.lean and Core03.lean
    SRC/SkeletonChain/SkeletonSecondOrderA.lean    together with part B: 395 declarations of Erdos99Proof/Core01.lean and Core02.lean
    SRC/SkeletonChain/SkeletonSecondOrderB.lean

3. Files with new text that also contain declarations or passages of his. Each file says where.

    SRC/SkeletonChain/Interface.lean       eight definitions, copied without change from Erdos99Proof/Core01.lean
                                           (lines 27 to 50 and 388 to 400)
    SRC/SkeletonChain/SkeletonEHyp.lean    the declarations toC, isHV_toC and contactRel and the middle part of the proof
                                           of exists_release (Erdos99Proof/Core01.lean and Core03.lean)
    SRC/Reduction/DensityBound.lean        the sections Isodiametric and Density of Erdos99Proof/Core02.lean
                                           (lines 6281 to 7047) and five declarations of Erdos99Proof/Core01.lean

4. Files of the folder site/ that are made from files of the groups 2 and 3. A comment near the head of each file gives
   the credits: the first comment in the two H3 files, and in the two H4 files the second block comment, which opens
   the part DensityBound.lean.

    site/Erdos99.erdos_99.R2.H1.R1.H3.lean    the text of the ten files of SRC/SkeletonChain/, joined, cut down to the
    site/Erdos99.erdos_99.R2.H2.R1.H3.lean    declarations that the proof of H3 uses and shortened by a script
    site/Erdos99.erdos_99.R2.H1.R1.H4.lean    the text of SRC/Reduction/DensityBound.lean joined with
    site/Erdos99.erdos_99.R2.H2.R1.H4.lean    SRC/Reduction/StepH4.lean

All other Lean files are new. They use the declarations above through imports and do not copy them.

What was changed (Apache License 2.0, section 4)
-------------------------------------------------

The text was converted from Lean 4.35.0-rc2 with the module system to Lean 4.33.1 without it, cut down to the
declarations that the final theorems need, and given other module names and import lines; in the files of groups 2
and 3 the namespaces were changed too. In the six files of group 1, the lemmas about optimal sets that feed the end
of the proof were replaced by explicit hypotheses on one finite set; eight definitions were moved to
SRC/SkeletonChain/Interface.lean; the density hypothesis c * D^2 <= n was weakened to c * D^2 <= n + 19 * D, with
twelve proofs adapted; two hypotheses were removed, with two proofs replaced and three declarations deleted; and one
structure was renamed. In SRC/Reduction/DensityBound.lean two lines of one proof were replaced because they fail with
the pinned Mathlib, and two unused declarations were removed. The headers of the files of groups 2 and 3 name their
changes in detail.

One lemma of a reduction of the site lefttosolve.com
----------------------------------------------------

The lemma exists_dist_eq_diam of SRC/SkeletonChain/SkeletonEHyp.lean follows the lemma of the same name of the
reduction Erdos99.erdos_99.R2, which is merged on the site: it has the same statement, with the set as an implicit
argument, and the same proof up to small changes.

    reductions/Erdos99.erdos_99.R2.lean of https://github.com/lefttosolve2/open-math-agents
    by GitHub user sanchan (commit e175c2467aa5 of 28 Nov 2026, pull request 21595)
    The repository is licensed under the Apache License, Version 2.0.

The two files site/Erdos99.erdos_99.R2.H1.R1.H3.lean and site/Erdos99.erdos_99.R2.H2.R1.H3.lean contain this
lemma too.

Helper script
-------------

tools/oma_local_check.py was written in this project. Its list BANNED_SNAPSHOT is a copy of the list BANNED of
tools/lint.py of the same repository of the site (commit 059bee8cd), and the body of its function
strip_comments_snapshot is a copy of the body of the function strip_comments of that file.
-/
alias Qa:=Finset.sum_congr
alias Qb:=Filter.eventually_all_finset
alias Qc:=Filter.Eventually.of_forall
alias Qd:=mul_nonneg
alias Qe:=sq_nonneg
alias Qf:=Nat.mod_eq_of_lt
alias Qg:=mul_ne_zero
alias Qh:=sub_eq_zero
alias Qi:=Finset.mem_image
alias Qj:=abs_nonneg
alias Qk:=mul_eq_zero
alias Ql:=Real.sin_pos_of_pos_of_lt_pi
alias Qm:=continuous_const
alias Qn:=Metric.dist_le_diam_of_mem
alias Qo:=lt_of_le_of_ne
alias Qp:=Finset.mem_coe
alias Qq:=Finset.sum_nonneg
alias Qr:=Finset.mem_product
alias Qs:=Finset.sum_eq_zero_iff_of_nonneg
alias Qt:=lt_of_lt_of_le
alias Qu:=Real.norm_of_nonneg
alias Qv:=Finset.mem_filter
alias Qw:=if_neg
alias Qx:=Submodule.inner_right_of_mem_orthogonal
alias Qy:=div_nonneg
alias Qz:=min_le_right
alias Q0:=le_antisymm
alias Q3:=dist_self
alias Q4:=lt_irrefl
alias Q5:=if_pos
alias Q6:=Set.mem_singleton_iff
alias Q7:=Finset.inter_subset_left
alias Q8:=div_pos
alias Q9:=Finset.mem_inter
alias QA:=min_le_left
alias QB:=Finset.single_le_sum
alias QC:=Finset.mem_union_left
alias QD:=mul_nonpos_of_nonneg_of_nonpos
alias QE:=Finset.smul_sum
alias QF:=Option.mem_some_iff
alias QG:=Finset.mem_powerset
alias QH:=le_abs_self
alias QI:=Metric.diam_le_of_forall_dist_le
alias QJ:=Finset.sum_eq_zero
alias QK:=Finset.sum_eq_single
alias QL:=Finset.mem_singleton_self
alias QM:=Metric.mem_ball
alias QN:=zero_ne_one
alias QO:=mul_comm
alias QP:=div_nonneg_of_nonpos
alias QQ:=List.mem_cons_of_mem
alias QR:=Finset.filter_subset
alias QS:=Real.sqrt_pos
alias QT:=Finset.card_erase_of_mem
alias QU:=eq_or_lt_of_le
alias QV:=Finset.eq_of_subset_of_card_le
alias QW:=Finset.mem_erase
alias QX:=div_neg_of_neg_of_pos
alias QY:=Finset.sum_le_sum
alias QZ:=pos_of_mul_pos_right
alias Za:=Submodule.exists_mem_ne_zero_of_ne_bot
alias Zb:=Finset.card_eq_three
alias Zc:=Finset.inter_subset_right
alias Zd:=Finset.card_le_card
alias Ze:=pow_eq_zero_iff
alias Zf:=Finset.sum_insert
alias Zg:=tendsto_const_nhds
alias Zh:=neg_abs_le
alias Zi:=List.mem_singleton
alias Zj:=le_max_left
alias Zk:=dist_nonneg
alias Zl:=Real.sq_sqrt
alias Zm:=Nat.lt_or_ge
alias Zn:=Finset.mem_union_right
alias Zo:=mul_neg_of_pos_of_neg
alias Zp:=mul_neg_of_neg_of_pos
alias Zq:=le_of_mul_le_mul_left
alias Zr:=Submodule.subset_span
alias Zs:=List.mem_append_right
alias Zt:=Function.update_of_ne
alias Zu:=norm_ne_zero_iff
alias Zv:=left_mem_segment
alias Zw:=eq_div_iff
alias Zx:=Nat.mod_lt
alias Zy:=Finset.mem_sdiff
alias Zz:=sub_pos
alias Z0:=mul_left_comm
alias Z3:=sub_ne_zero
alias Z4:=pow_ne_zero
alias Z5:=Finset.add_sum_erase
alias Z6:=lt_min
alias Z7:=dist_zero_right
alias Z8:=Finset.card_pos
alias Z9:=Finset.singleton_subset_iff
alias ZA:=add_assoc
alias ZB:=abs_of_pos
alias ZC:=Nat.sub_add_cancel
alias ZD:=Finset.card_le_two
alias ZE:=right_mem_segment
alias ZF:=Set.mem_compl_iff
alias ZG:=Finset.sum_coe_sort
alias ZH:=Metric.diam_nonneg
alias ZI:=le_max_right
alias ZJ:=div_lt_one
alias ZK:=abs_real_inner_le_norm
alias ZL:=not_lt
alias ZM:=norm_sub_le
alias ZN:=norm_add_le
alias ZO:=neg_ne_zero
alias ZP:=List.mem_append_left
alias ZQ:=Fintype.sum_sum_type
alias ZR:=Finset.mem_map
alias ZS:=LinearMap.sub_apply
alias ZT:=Finset.sum_filter_add_sum_filter_not
alias ZU:=Finset.insert_erase
alias ZV:=dist_triangle
alias ZW:=abs_of_nonneg
alias ZX:=tendsto_finset_sum
alias ZY:=geometric_hahn_banach_point_closed
alias ZZ:=div_le_one
alias Xa:=add_nonneg
alias Xb:=Real.sin_nonneg_of_nonneg_of_le_pi
alias Xc:=List.pairwise_cons
alias Xd:=smul_sub
alias Xe:=norm_eq_zero
alias Xf:=decide_eq_true_eq
alias Xg:=Real.sqrt_sq
alias Xh:=LinearMap.mem_ker
alias Xi:=EuclideanSpace.inner_single_left
alias Xj:=Submodule.orthogonal_eq_bot_iff
alias Xk:=Finset.sum_comm
alias Xl:=norm_sub_sq_real
alias Xm:=mul_nonpos_of_nonpos_of_nonneg
alias Xn:=Set.mem_preimage
alias Xo:=Finset.mem_sigma
alias Xp:=Finset.card_pair
alias Xq:=div_pos_iff
alias Xr:=convex_ball
alias Xs:=dist_add_dist_of_mem_segment
alias Xt:=LinearIsometryEquiv.dist_map
alias Xu:=neg_pos
alias Xv:=le_refl
alias Xw:=sub_eq_add_neg
alias Xx:=sub_add_cancel
alias Xy:=lt_or_gt_of_ne
alias Xz:=le_trans
alias X0:=le_of_eq
alias X1:=eq_or_ne
alias X2:=List.exists_cons_of_ne_nil
alias X3:=sub_sub_sub_cancel_right
alias X4:=mul_div_assoc
alias X5:=inner_neg_neg
alias X6:=continuous_id
alias X7:=Real.rpow_mul
alias X8:=Real.pi_pos
alias X9:=Finset.forall_mem_insert
alias XA:=Finset.sum_filter_of_ne
alias XB:=Finset.mem_of_mem_erase
alias XC:=real_inner_self_nonneg
alias XD:=add_div
alias XE:=abs_lt
alias XF:=abs_le
alias XG:=Sym2.lift_mk
alias XH:=Real.sin_sub
alias XI:=Finset.ne_of_mem_erase
alias XJ:=EuclideanSpace.norm_eq
alias XK:=Finset.eventually_all
alias XL:=Complex.neg_pi_lt_arg
alias XM:=gt_mem_nhds
alias XN:=four_pos
alias XO:=collinear_iff_of_mem
alias XP:=Set.infinite_coe_iff
alias XQ:=LinearMap.ker_eq_bot
alias XR:=Finset.filter_filter
alias XS:=sub_add_sub_cancel'
alias XT:=Real.sin_add_two_pi
alias XU:=Metric.tendsto_nhds
alias XV:=LinearMap.neg_apply
alias XW:=Finset.sum_subset
alias XX:=Finset.filter_congr
alias XY:=sub_nonneg
alias XZ:=not_exists
alias Wa:=inner_self_eq_zero
alias Wb:=Real.sqrt_eq_zero'
alias Wc:=Nat.lt_or_gt_of_ne
alias Wd:=Nat.eq_zero_or_pos
alias We:=LinearMap.pi_apply
alias Wf:=Finset.sum_ite_eq'
alias Wg:=Finset.subset_univ
alias Wh:=Finset.one_lt_card
alias Wi:=Finset.card_eq_one
alias Wj:=sq_pos_of_ne_zero
alias Wk:=segment_eq_image'
alias Wl:=pow_pos
alias Wm:=div_le_one_of_neg
alias Wn:=abs_pos
alias Wo:=abs_mul
alias Wp:=Set.disjoint_left
alias Wq:=List.nodup_append
alias Wr:=Finset.sum_attach
alias Ws:=Finset.mem_insert
alias Wt:=Finset.coe_subset
alias Wu:=Complex.arg_le_pi
alias Wv:=Complex.abs_arg_lt_pi_div_two_iff
alias Ww:=Complex.abs_arg_le_pi_div_two_iff
alias Wx:=mul_self_eq_zero
alias Wy:=and_assoc
alias Wz:=PiLp.inner_apply
alias W0:=List.cons_append
alias W1:=Finset.sum_nbij'
alias W2:=Finset.sum_empty
alias W3:=Finset.coe_empty
open Finset (mem_filter mem_product mem_image_of_mem sum_insert sum_congr sum_nonneg sum_mul sum_sub_distrib sum_comm sum_add_distrib sum_neg_distrib sum_const mul_sum sum_product sum_eq_zero sum_pair single_le_sum sum_le_sum sum_eq_zero_iff_of_nonneg sum_disjSum sum_coe_sort sum_subset sum_eq_single sum_range_succ mem_range sum_pos' sum_singleton mem_erase)
private alias ipSelf:=real_inner_self_eq_norm_sq
private alias ipComm:=real_inner_comm
private alias ipSmR:=inner_smul_right
private alias ipSmL:=real_inner_smul_left
private alias ipSubR:=inner_sub_right
private alias ipSubL:=inner_sub_left
private alias ipAddR:=inner_add_right
private alias ipAddL:=inner_add_left
private alias mulLeL:=mul_le_mul_of_nonneg_left
private alias mulLeR:=mul_le_mul_of_nonneg_right
private alias mulPos:=mul_pos
private alias normNN:=norm_nonneg
private alias normPos:=norm_pos_iff
private alias leDiv:=le_div_iff₀
private alias distN:=dist_eq_norm

section
/-
This file contains declarations and passages of
Erdos-99-Partial, a Lean development by Naveen Stewart.
Source repository: https://github.com/Naveen18888/Erdos-99-Partial
Source commit: d2bab08b0fbd5537310ec2e859107bbc042dd64d (d2bab08)
Source files: Erdos99Proof/Core01.lean (lines 27 to 50 and 388 to 400)
Licence of the source: Apache License, Version 2.0. See LICENSE and NOTICE in this repository.
The Lean files of the source carry no copyright line and no author line.
Modified: the eight definitions Plane, IsSeparated, diam, HasUnitTriangle, unitEdges, diamPairs,
hullVertices and contactGraph are copied without change; all other text of this file is new.
-/
/-
# Theorem E: the interface

Vocabulary, hypotheses and statement of "Theorem E" (the project log E-03, section 2): for all large `n`
no finite set `X` of the plane with `n` points has the eight properties H1 to H8.

The definitions `Plane`, `IsSeparated`, `diam`, `HasUnitTriangle`, `unitEdges`, `diamPairs`,
`hullVertices` and `contactGraph` are copied without change from N. Stewart's Lean development
`Erdos-99-Partial` (commit `d2bab08`, file `Erdos99Proof/Core01.lean`, lines 27 to 50 and 388 to 400),
in the same namespace and under the same `open` lines, so that his proofs apply to them.
-/
section Interface
open scoped BigOperators Real
open Filter
noncomputable section
open Classical
namespace Erdos99
abbrev Plane:=EuclideanSpace ℝ (Fin 2)
def IsSeparated (X:Finset Plane):Prop:=
 ∀x∈X,∀y∈X,x≠y→1≤ dist x y
def diam (X:Finset Plane):ℝ:=Metric.diam (X:Set Plane)
def HasUnitTriangle (X:Finset Plane):Prop:=
 ∃a∈X,∃b∈X,∃c∈X,dist a b=1∧dist b c=1∧dist a c=1
def unitEdges (X:Finset Plane):Finset (Sym2 Plane):=
 ((X ×ˢ X).filter (λ p↦ dist p.1 p.2=1)).image (λ p↦ s(p.1,p.2))
def diamPairs (X:Finset Plane):Finset (Sym2 Plane):=
 ((X ×ˢ X).filter (λ p↦ p.1≠p.2∧dist p.1 p.2=diam X)).image (λ p↦ s(p.1,p.2))
def hullVertices (X:Finset Plane):Finset Plane:=
 X.filter (λ x↦ x∈Set.extremePoints ℝ (convexHull ℝ (X:Set Plane)))
def contactGraph (X:Finset Plane):SimpleGraph X where
 Adj x y:=dist (x:Plane) y=1
 symm:=⟨λ x y h↦ by simpa [dist_comm] using h⟩
 loopless:=⟨λ x h↦ by simp at h⟩
end Erdos99
end
end Interface
end
section
/-
# Erdős Problem 99: the contact-minimal choice and the perturbation lemma

Written by the agent of experiment E-12 of the Erdős 99 workstream,
29 Nov 2026. Report: the project log E-12 (statement (★) is the one of the findings file of the project, section 9.2).
Check: `oma_local_check.py lemmas` on this file, 29 Nov 2026 (UTC), last line:
`PASSED: compiles as on the site; every declaration uses only propext, Classical.choice, Quot.sound`

Adapted for the diameter-matching branch from the frozen Factory–Stewart supplement.
The selection class is restricted to minimizers with diameter matching. Conservative
images remain in this class. The perturbation proofs below are otherwise unchanged.
-/
namespace E99.ContactMinimal
open Set Metric EuclideanGeometry Filter
open scoped InnerProductSpace Topology
noncomputable def unP (A:Finset ℝ²):ℕ:=
 ((A ×ˢ A).filter (λ z↦ dist z.1 z.2=1)).card
noncomputable def diamPairs (A:Finset ℝ²):ℕ:=
 ((A ×ˢ A).filter (λ z↦ dist z.1 z.2=diam (A:Set ℝ²))).card
def TrFM (n:ℕ) (A:Finset ℝ²):Prop:=
 A.card=n∧Erdos99.HasMinDist1 A ∧
  IsMinOn (λ B:Finset ℝ²↦ diam (B:Set ℝ²))
   {B:Finset ℝ² | B.card=n∧Erdos99.HasMinDist1 B} A ∧
  ¬∃p∈A,∃q∈A,∃r∈A,dist p q=1∧dist q r=1∧dist p r=1
def MatchingDiameter (A:Finset ℝ²):Prop:=
 ¬∃p∈A,∃q∈A,∃r∈A,q≠r ∧
  dist p q=diam (A:Set ℝ²)∧dist p r=diam (A:Set ℝ²)
def IsContactMinimal (n:ℕ) (A:Finset ℝ²):Prop:=
 TrFM n A∧MatchingDiameter A ∧
  ∀B:Finset ℝ²,TrFM n B→ MatchingDiameter B →
   unP A≤ unP B∧(unP B=unP A→ diamPairs A≤ diamPairs B)
lemma exMN {α:Type*} (P:α→ Prop) (f:α→ℕ) (h:∃a,P a):
  ∃a,P a∧∀b,P b→ f a≤ f b:=by
 classical
 have m2:∃k,∃a,P a∧f a=k:=by
  obtain ⟨a,ha⟩:=h
  exact ⟨f a,a,ha,rfl⟩
 obtain ⟨a,ha,hfa⟩:=Nat.find_spec m2
 refine ⟨a,ha,λ b hb↦ ?_⟩
 rw[hfa]
 exact Nat.find_min' m2 ⟨b,hb,rfl⟩
theorem exICM {n:ℕ}
  (h:∃A:Finset ℝ²,TrFM n A∧MatchingDiameter A):
  ∃A:Finset ℝ²,IsContactMinimal n A:=by
 let eligible (B:Finset ℝ²):=TrFM n B∧MatchingDiameter B
 obtain ⟨A₁,hA₁,yd⟩:=exMN eligible unP h
 obtain ⟨A,⟨hA,hAu⟩,j2⟩:=exMN
  (λ B:Finset ℝ²↦ eligible B∧unP B=unP A₁) diamPairs
  ⟨A₁,hA₁,rfl⟩
 refine ⟨A,hA.1,hA.2,λ B hB dh↦ ⟨?_,λ hBu↦ ?_⟩⟩
 ·rw [hAu]
  exact yd B ⟨hB,dh⟩
 ·exact j2 B ⟨⟨hB,dh⟩,hBu.trans hAu⟩
lemma onLD {A:Finset ℝ²} (hA:Erdos99.HasMinDist1 A):
  1≤ diam (A:Set ℝ²):=by
 obtain ⟨p,hp,q,hq,a8⟩:=hA.2
 have h:=Qn A.finite_toSet.isBounded hp hq
 linarith
lemma miOSO {A B:Finset ℝ²}
  (hA:Erdos99.HasMinDist1 A)
  (j2:IsMinOn (λ C:Finset ℝ²↦ diam (C:Set ℝ²))
   {C:Finset ℝ² | C.card=A.card∧Erdos99.HasMinDist1 C} A)
  (m8:B.card=A.card)
  (c5:∀p∈B,∀q∈B,p≠q→1≤ dist p q)
  (f4:diam (B:Set ℝ²)≤ diam (A:Set ℝ²)):
  Erdos99.HasMinDist1 B∧diam (B:Set ℝ²)=diam (A:Set ℝ²):=by
 have hD:1≤ diam (A:Set ℝ²):=onLD hA
 obtain ⟨p0,t8,q0,bn,tr⟩:=hA.2
 have mz:p0≠q0:=by
  intro h
  rw[h,Q3] at tr
  norm_num at tr
 have hcB:1< B.card:=by
  rw[m8]
  exact Wh.mpr ⟨p0,t8,q0,bn,mz⟩
 obtain ⟨x0,g2,y0,v5,a91⟩:=Wh.mp hcB
 have y7:((B ×ˢ B).filter (λ z↦ z.1≠z.2)).Nonempty:=
  ⟨(x0,y0),Qv.mpr ⟨Qr.mpr ⟨g2,v5⟩,a91⟩⟩
 obtain ⟨z,hz,xw⟩:=Finset.exists_min_image ((B ×ˢ B).filter (λ z↦ z.1≠z.2))
  (λ w↦ dist w.1 w.2) y7
 have ra:=Qv.mp hz
 have g1:z.1∈B:=(Qr.mp ra.1).1
 have o2:z.2∈B:=(Qr.mp ra.1).2
 have hz6:z.1≠z.2:=ra.2
 obtain ⟨m,hm⟩:∃m:ℝ,m=dist z.1 z.2:=⟨_,rfl⟩
 have z4:1≤ m:=by
  rw[hm]
  exact c5 z.1 g1 z.2 o2 hz6
 have z5:0< m:=Qt zero_lt_one z4
 have z2:0≤ m⁻¹:=inv_nonneg.mpr z5.le
 have b45:∀x∈B,∀y∈B,x≠y→ m≤ dist x y:=by
  intro x hx y hy a7
  rw[hm]
  exact xw (x,y) (Qv.mpr ⟨Qr.mpr ⟨hx,hy⟩,a7⟩)
 have vt:∀x y:ℝ²,dist (m⁻¹•x) (m⁻¹•y)=m⁻¹*dist x y:=by
  intro x y
  rw[dist_smul₀,Qu z2]
 have c9:Set.InjOn (λ x:ℝ²↦ m⁻¹•x) B:=by
  intro x _ y _ a7
  exact smul_right_injective ℝ² (inv_ne_zero z5.ne') a7
 have qr:(B.image (λ x:ℝ²↦ m⁻¹•x)).card=A.card:=by
  rw[Finset.card_image_of_injOn c9,m8]
 have xt:∀u∈B.image (λ x:ℝ²↦ m⁻¹•x),
   ∀w∈B.image (λ x:ℝ²↦ m⁻¹•x),u≠w→ dist u w≥1:=by
  intro u hu w hw huw
  obtain ⟨x,hx,rfl⟩:=Qi.mp hu
  obtain ⟨y,hy,rfl⟩:=Qi.mp hw
  have a7:x≠y:=fun h=>huw (by rw [h])
  have d6:m≤ dist x y:=b45 x hx y hy a7
  show 1≤ dist (m⁻¹•x) (m⁻¹•y)
  rw[vt]
  calc
   (1:ℝ)=m⁻¹*m:=(inv_mul_cancel₀ z5.ne').symm
   _≤ m⁻¹*dist x y:=mulLeL d6 z2
 have qq:∃u∈B.image (λ x:ℝ²↦ m⁻¹•x),
   ∃w∈B.image (λ x:ℝ²↦ m⁻¹•x),dist u w=1:=by
  refine ⟨m⁻¹•z.1,mem_image_of_mem (λ x:ℝ²↦ m⁻¹•x) g1,
   m⁻¹•z.2,mem_image_of_mem (λ x:ℝ²↦ m⁻¹•x) o2,?_⟩
  rw[vt,←hm]
  exact inv_mul_cancel₀ z5.ne'
 have xu:B.image (λ x:ℝ²↦ m⁻¹•x) ∈
   {C:Finset ℝ² | C.card=A.card∧Erdos99.HasMinDist1 C}:=
  ⟨qr,xt,qq⟩
 have h1:diam (A:Set ℝ²) ≤
   diam ((B.image (λ x:ℝ²↦ m⁻¹•x):Finset ℝ²):Set ℝ²):=j2 xu
 have h2:diam ((B.image (λ x:ℝ²↦ m⁻¹•x):Finset ℝ²):Set ℝ²) ≤
   m⁻¹*diam (B:Set ℝ²):=by
  refine QI (Qd z2 ZH) ?_
  intro u hu w hw
  obtain ⟨x,hx,rfl⟩:=Qi.mp (Qp.mp hu)
  obtain ⟨y,hy,rfl⟩:=Qi.mp (Qp.mp hw)
  show dist (m⁻¹•x) (m⁻¹•y)≤ m⁻¹*diam (B:Set ℝ²)
  rw[vt]
  exact mulLeL
   (Qn B.finite_toSet.isBounded hx hy) z2
 have h3:m*diam (A:Set ℝ²)≤ diam (B:Set ℝ²):=by
  have h:=mulLeL (h1.trans h2) z5.le
  rwa [←mul_assoc,mul_inv_cancel₀ z5.ne',one_mul] at h
 have b46:m≤1:=by
  by_contra hgt
  have b55:1< m:=not_le.mp hgt
  nlinarith[Qd (XY.mpr b55.le) (XY.mpr hD)]
 have hme:m=1:=Q0 b46 z4
 refine ⟨⟨λ p hp q hq a8↦ c5 p hp q hq a8,z.1,g1,z.2,o2,?_⟩,
  Q0 f4 ?_⟩
 ·rw [←hm,hme]
 ·rw [hme,one_mul] at h3
  exact h3
lemma caDEI {A:Finset ℝ²} {f:ℝ²→ℝ²} (hf:Set.InjOn f A) (c:ℝ):
  ((A.image f ×ˢ A.image f).filter (λ z↦ dist z.1 z.2=c)).card =
   ((A ×ˢ A).filter (λ z↦ dist (f z.1) (f z.2)=c)).card:=by
 symm
 refine Finset.card_bij (λ z _↦ (f z.1,f z.2)) ?_ ?_ ?_
 ·intro z hz
  obtain ⟨m9,cv⟩:=Qv.mp hz
  obtain ⟨h1,h2⟩:=Qr.mp m9
  exact Qv.mpr ⟨Qr.mpr
   ⟨mem_image_of_mem f h1,mem_image_of_mem f h2⟩,cv⟩
 ·intro z hz w hw od
  obtain ⟨g1,o2⟩:=Qr.mp (Qv.mp hz).1
  obtain ⟨ry,hw2⟩:=Qr.mp (Qv.mp hw).1
  have h1:f z.1=f w.1:=congrArg Prod.fst od
  have h2:f z.2=f w.2:=congrArg Prod.snd od
  exact Prod.ext (hf g1 ry h1) (hf o2 hw2 h2)
 ·intro y hy
  obtain ⟨hyB,jn⟩:=Qv.mp hy
  obtain ⟨h1,h2⟩:=Qr.mp hyB
  obtain ⟨p,hp,z0⟩:=Qi.mp h1
  obtain ⟨q,hq,tp⟩:=Qi.mp h2
  refine ⟨(p,q),Qv.mpr ⟨Qr.mpr ⟨hp,hq⟩,?_⟩,?_⟩
  ·show dist (f p) (f q)=c
   rw[z0,tp]
   exact jn
  ·exact Prod.ext z0 tp
theorem TrFM.image {n:ℕ} {A:Finset ℝ²}
  (hA:TrFM n A) (f:ℝ²→ℝ²)
  (c5:∀p∈A,∀q∈A,p≠q→1≤ dist (f p) (f q))
  (f9:∀p∈A,∀q∈A,dist (f p) (f q)=1→ dist p q=1)
  (d6:∀p∈A,∀q∈A,dist (f p) (f q)≤ diam (A:Set ℝ²))
  (f4:∀p∈A,∀q∈A,dist (f p) (f q)=diam (A:Set ℝ²) →
   dist p q=diam (A:Set ℝ²)):
  TrFM n (A.image f) ∧
   diam ((A.image f:Finset ℝ²):Set ℝ²)=diam (A:Set ℝ²) ∧
   unP (A.image f)≤ unP A ∧
   (unP A≤ unP (A.image f) →
    ∀p∈A,∀q∈A,dist p q=1→ dist (f p) (f q)=1) ∧
   diamPairs (A.image f)≤ diamPairs A ∧
   (diamPairs A≤ diamPairs (A.image f) →
    ∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²) →
     dist (f p) (f q)=diam (A:Set ℝ²)):=by
 obtain ⟨m8,z3,j2,b07⟩:=hA
 have hD:1≤ diam (A:Set ℝ²):=onLD z3
 have c9:Set.InjOn f A:=by
  intro x hx y hy a7
  by_contra a5
  have h1:=c5 x hx y hy a5
  rw[a7,Q3] at h1
  linarith
 have hB2:(A.image f).card=A.card:=Finset.card_image_of_injOn c9
 have ye:IsMinOn (λ C:Finset ℝ²↦ diam (C:Set ℝ²))
   {C:Finset ℝ² | C.card=A.card∧Erdos99.HasMinDist1 C} A:=by
  simpa only[m8] using j2
 have hB5:∀x∈A.image f,∀y∈A.image f,x≠y→1≤ dist x y:=by
  intro x hx y hy a7
  obtain ⟨p,hp,rfl⟩:=Qi.mp hx
  obtain ⟨q,hq,rfl⟩:=Qi.mp hy
  exact c5 p hp q hq (λ h↦ a7 (by rw [h]))
 have hB3:diam ((A.image f:Finset ℝ²):Set ℝ²)≤ diam (A:Set ℝ²):=by
  refine QI (by linarith) ?_
  intro x hx y hy
  obtain ⟨p,hp,rfl⟩:=Qi.mp (Qp.mp hx)
  obtain ⟨q,hq,rfl⟩:=Qi.mp (Qp.mp hy)
  exact d6 p hp q hq
 obtain ⟨hB4,qj⟩:=miOSO z3 ye hB2 hB5 hB3
 have jc:∀c:ℝ,(∀p∈A,∀q∈A,dist (f p) (f q)=c→ dist p q=c) →
   ((A.image f ×ˢ A.image f).filter (λ z↦ dist z.1 z.2=c)).card ≤
    ((A ×ˢ A).filter (λ z↦ dist z.1 z.2=c)).card ∧
   (((A ×ˢ A).filter (λ z↦ dist z.1 z.2=c)).card ≤
    ((A.image f ×ˢ A.image f).filter (λ z↦ dist z.1 z.2=c)).card →
    ∀p∈A,∀q∈A,dist p q=c→ dist (f p) (f q)=c):=by
  intro c hc
  have b7:(A ×ˢ A).filter (λ z↦ dist (f z.1) (f z.2)=c) ⊆
    (A ×ˢ A).filter (λ z↦ dist z.1 z.2=c):=by
   intro z hz
   obtain ⟨m9,g1⟩:=Qv.mp hz
   obtain ⟨h1,h2⟩:=Qr.mp m9
   exact Qv.mpr ⟨m9,hc z.1 h1 z.2 h2 g1⟩
  rw[caDEI c9 c]
  refine ⟨Zd b7,λ b74 p hp q hq a8↦ ?_⟩
  have b9:=QV b7 b74
  have e5:(p,q)∈(A ×ˢ A).filter (λ z↦ dist z.1 z.2=c):=
   Qv.mpr ⟨Qr.mpr ⟨hp,hq⟩,a8⟩
  rw[←b9] at e5
  exact (Qv.mp e5).2
 obtain ⟨xf,xe⟩:=jc 1 f9
 obtain ⟨xr,s8⟩:=jc (diam (A:Set ℝ²)) f4
 refine ⟨⟨hB2.trans m8,hB4,?_,?_⟩,qj,xf,xe,?_,?_⟩
 ·intro C hC
  show diam ((A.image f:Finset ℝ²):Set ℝ²)≤ diam (C:Set ℝ²)
  rw[qj]
  exact j2 hC
 ·rintro ⟨x,hx,y,hy,z,hz,a7,eh,hxz⟩
  obtain ⟨p,hp,rfl⟩:=Qi.mp hx
  obtain ⟨q,hq,rfl⟩:=Qi.mp hy
  obtain ⟨r,hr,rfl⟩:=Qi.mp hz
  exact b07 ⟨p,hp,q,hq,r,hr,f9 p hp q hq a7,f9 q hq r hr eh,
   f9 p hp r hr hxz⟩
 ·unfold diamPairs
  rw[qj]
  exact xr
 ·intro h
  unfold diamPairs at h
  rw[qj] at h
  exact s8 h
theorem MatchingDiameter.image {A:Finset ℝ²} (hA:MatchingDiameter A) (f:ℝ²→ℝ²)
  (f4:∀p∈A,∀q∈A,dist (f p) (f q)=diam (A.image f:Set ℝ²) →
   dist p q=diam (A:Set ℝ²)):MatchingDiameter (A.image f):=by
 rintro ⟨p,hp,q,hq,r,hr,a5,a8,n8⟩
 obtain ⟨a,ha,rfl⟩:=Qi.mp hp
 obtain ⟨b,hb,rfl⟩:=Qi.mp hq
 obtain ⟨c,hc,rfl⟩:=Qi.mp hr
 exact hA ⟨a,ha,b,hb,c,hc,λ h↦ a5 (congrArg f h),f4 a ha b hb a8,
  f4 a ha c hc n8⟩
theorem IsContactMinimal.coP {n:ℕ} {A:Finset ℝ²}
  (hA:IsContactMinimal n A) (f:ℝ²→ℝ²)
  (c5:∀p∈A,∀q∈A,p≠q→1≤ dist (f p) (f q))
  (f9:∀p∈A,∀q∈A,dist (f p) (f q)=1→ dist p q=1)
  (d6:∀p∈A,∀q∈A,dist (f p) (f q)≤ diam (A:Set ℝ²))
  (f4:∀p∈A,∀q∈A,dist (f p) (f q)=diam (A:Set ℝ²) →
   dist p q=diam (A:Set ℝ²)):
  (∀p∈A,∀q∈A,dist p q=1→ dist (f p) (f q)=1) ∧
  (∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²) →
   dist (f p) (f q)=diam (A:Set ℝ²)):=by
 obtain ⟨hB,b96,xf,xe,-,s8⟩:=TrFM.image hA.1 f c5 f9 d6 f4
 have dh:=hA.2.1.image f (λ p hp q hq a8↦ f4 p hp q hq (a8.trans b96))
 obtain ⟨hU,hDm⟩:=hA.2.2 (A.image f) hB dh
 exact ⟨xe hU,s8 (hDm (Q0 xf hU))⟩
lemma exM {A:Finset ℝ²} (hA:Erdos99.HasMinDist1 A) (v:ℝ²→ℝ²)
  (f9:∀p∈A,∀q∈A,dist p q=1→0≤⟪p-q,v p-v q⟫_ℝ)
  (f4:∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²) →
   v p=v q∨⟪p-q,v p-v q⟫_ℝ<0):
  ∃t:ℝ,0< t∧∀p∈A,∀q∈A,
   (p≠q→1≤ dist (p+t•v p) (q+t•v q)) ∧
   (dist (p+t•v p) (q+t•v q)=1↔dist p q=1∧v p=v q) ∧
   dist (p+t•v p) (q+t•v q)≤ diam (A:Set ℝ²) ∧
   (dist (p+t•v p) (q+t•v q)=diam (A:Set ℝ²) ↔
    dist p q=diam (A:Set ℝ²)∧v p=v q):=by
 have hD:1≤ diam (A:Set ℝ²):=onLD hA
 have vs:∀(t:ℝ) (p q:ℝ²),
   dist (p+t•v p) (q+t•v q)^2 =
    dist p q^2+2*t*⟪p-q,v p-v q⟫_ℝ+t^2*‖v p-v q‖^2:=by
  intro t p q
  have b7:(p+t•v p)-(q+t•v q)=(p-q)+t•(v p-v q):=by
   rw[Xd]
   abel
  rw[distN,distN,b7,norm_add_sq_real,norm_smul,Real.norm_eq_abs,
   ipSmR,mul_pow,sq_abs]
  ring
 have tf:∀(t:ℝ) (p q:ℝ²),v p=v q →
   dist (p+t•v p) (q+t•v q)=dist p q:=by
  intro t p q h
  rw[h,dist_add_right]
 have bt:∀p q:ℝ²,Tendsto (λ t:ℝ↦ dist (p+t•v p) (q+t•v q))
   (𝓝[>] 0) (𝓝 (dist p q)):=by
  intro p q
  have hc:Continuous (λ t:ℝ↦ dist (p+t•v p) (q+t•v q)):=by fun_prop
  have h:=(hc.continuousAt (x:=(0:ℝ))).tendsto.mono_left
   (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  simpa using h
 have hp4:∀p∈A,∀q∈A,∀ᶠ t in 𝓝[>] (0:ℝ),
   (p≠q→1≤ dist (p+t•v p) (q+t•v q)) ∧
   (dist (p+t•v p) (q+t•v q)=1↔dist p q=1∧v p=v q) ∧
   dist (p+t•v p) (q+t•v q)≤ diam (A:Set ℝ²) ∧
   (dist (p+t•v p) (q+t•v q)=diam (A:Set ℝ²) ↔
    dist p q=diam (A:Set ℝ²)∧v p=v q):=by
  intro p hp q hq
  have aj:∀ᶠ t in 𝓝[>] (0:ℝ),
    (p≠q→1≤ dist (p+t•v p) (q+t•v q)) ∧
    (dist (p+t•v p) (q+t•v q)=1→ dist p q=1∧v p=v q):=by
   by_cases a8:p=q
   ·refine Qc λ t↦ ⟨λ h↦ (h a8).elim,λ h↦ ?_⟩
    rw[a8,Q3] at h
    exact absurd h (by norm_num)
   ·have z7:1≤ dist p q:=hA.1 p hp q hq a8
    rcases QU z7 with nv | b97
    ·filter_upwards [eventually_mem_nhdsWithin] with t ht
     have b4:0< t:=ht
     have h0:0≤⟪p-q,v p-v q⟫_ℝ:=f9 p hp q hq nv.symm
     have j1:=vs t p q
     rw[←nv] at j1
     have zz:0≤ t*⟪p-q,v p-v q⟫_ℝ:=Qd b4.le h0
     refine ⟨λ _↦ ?_,λ h↦ ⟨nv.symm,?_⟩⟩
     ·have h1:(1:ℝ)≤ dist (p+t•v p) (q+t•v q)^2:=by
       rw[j1]
       nlinarith[Qd (Qe t) (Qe ‖v p-v q‖)]
      nlinarith[Zk (x:=p+t•v p) (y:=q+t•v q)]
     ·rw [h] at j1
      have o5:0< t^2:=by positivity
      have hn:‖v p-v q‖^2≤0:=by
       by_contra b5
       have b6:0< t^2*‖v p-v q‖^2:=mulPos o5 (not_le.mp b5)
       nlinarith
      have g8:‖v p-v q‖≤0:=by
       nlinarith[normNN (v p-v q)]
      exact Qh.mp (norm_le_zero_iff.mp g8)
    ·filter_upwards [(bt p q).eventually (Ioi_mem_nhds b97)] with t ht
     have q9:1< dist (p+t•v p) (q+t•v q):=ht
     exact ⟨λ _↦ q9.le,λ h↦ absurd h (ne_of_gt q9)⟩
  have h34:∀ᶠ t in 𝓝[>] (0:ℝ),
    dist (p+t•v p) (q+t•v q)≤ diam (A:Set ℝ²) ∧
    (dist (p+t•v p) (q+t•v q)=diam (A:Set ℝ²) →
     dist p q=diam (A:Set ℝ²)∧v p=v q):=by
   have d6:dist p q≤ diam (A:Set ℝ²):=
    Qn A.finite_toSet.isBounded hp hq
   rcases QU d6 with vv | b66
   ·rcases f4 p hp q hq vv with hv | b8
    ·refine Qc λ t↦ ?_
     rw[tf t p q hv]
     exact ⟨d6,λ _↦ ⟨vv,hv⟩⟩
    ·have ht4:Tendsto
       (λ t:ℝ↦ 2*⟪p-q,v p-v q⟫_ℝ+t*‖v p-v q‖^2)
       (𝓝[>] 0) (𝓝 (2*⟪p-q,v p-v q⟫_ℝ)):=by
      have hc:Continuous
        (λ t:ℝ↦ 2*⟪p-q,v p-v q⟫_ℝ+t*‖v p-v q‖^2):=by
       fun_prop
      have h:=(hc.continuousAt (x:=(0:ℝ))).tendsto.mono_left
       (nhdsWithin_le_nhds (s:=Set.Ioi 0))
      simpa using h
     have b42:2*⟪p-q,v p-v q⟫_ℝ<0:=by linarith
     filter_upwards [ht4.eventually (Iio_mem_nhds b42),eventually_mem_nhdsWithin]
      with t ht b09
     have b4:0< t:=b09
     have q9:2*⟪p-q,v p-v q⟫_ℝ+t*‖v p-v q‖^2<0:=ht
     have j1:=vs t p q
     rw[vv] at j1
     have c7:dist (p+t•v p) (q+t•v q)< diam (A:Set ℝ²):=by
      have h1:dist (p+t•v p) (q+t•v q)^2< diam (A:Set ℝ²)^2:=by
       rw[j1]
       nlinarith[Zo b4 q9]
      nlinarith[Zk (x:=p+t•v p) (y:=q+t•v q)]
     exact ⟨c7.le,λ h↦ absurd h (ne_of_lt c7)⟩
   ·filter_upwards [(bt p q).eventually (Iio_mem_nhds b66)] with t ht
    have q9:dist (p+t•v p) (q+t•v q)< diam (A:Set ℝ²):=ht
    exact ⟨q9.le,λ h↦ absurd h (ne_of_lt q9)⟩
  filter_upwards [aj,h34] with t st sr
  refine ⟨st.1,⟨st.2,λ h↦ ?_⟩,sr.1,⟨sr.2,λ h↦ ?_⟩⟩
  ·rw [tf t p q h.2]
   exact h.1
  ·rw [tf t p q h.2]
   exact h.1
 have u9:∀ᶠ t in 𝓝[>] (0:ℝ),∀p∈A,∀q∈A,
   (p≠q→1≤ dist (p+t•v p) (q+t•v q)) ∧
   (dist (p+t•v p) (q+t•v q)=1↔dist p q=1∧v p=v q) ∧
   dist (p+t•v p) (q+t•v q)≤ diam (A:Set ℝ²) ∧
   (dist (p+t•v p) (q+t•v q)=diam (A:Set ℝ²) ↔
    dist p q=diam (A:Set ℝ²)∧v p=v q):=
  (XK A).mpr λ p hp ↦
   (XK A).mpr λ q hq↦ hp4 p hp q hq
 obtain ⟨t,ht,b4⟩:=(u9.and eventually_mem_nhdsWithin).exists
 exact ⟨t,b4,ht⟩
theorem peS {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A) (v:ℝ²→ℝ²)
  (f9:∀p∈A,∀q∈A,dist p q=1→0≤⟪p-q,v p-v q⟫_ℝ)
  (f4:∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²) →
   v p=v q∨⟪p-q,v p-v q⟫_ℝ<0):
  (∀p∈A,∀q∈A,dist p q=1→ v p=v q) ∧
  (∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²)→ v p=v q):=by
 obtain ⟨t,-,ht⟩:=exM hA.1.2.1 v f9 f4
 obtain ⟨h1,h2⟩:=IsContactMinimal.coP hA (λ p↦ p+t•v p)
  (λ p hp q hq↦ (ht p hp q hq).1)
  (λ p hp q hq h↦ ((ht p hp q hq).2.1.mp h).1)
  (λ p hp q hq↦ (ht p hp q hq).2.2.1)
  (λ p hp q hq h↦ ((ht p hp q hq).2.2.2.mp h).1)
 exact ⟨λ p hp q hq h↦ ((ht p hp q hq).2.1.mp (h1 p hp q hq h)).2,
  λ p hp q hq h↦ ((ht p hp q hq).2.2.2.mp (h2 p hp q hq h)).2⟩
theorem perturbation {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A) (v:ℝ²→ℝ²)
  (f9:∀p∈A,∀q∈A,dist p q=1→0≤⟪p-q,v p-v q⟫_ℝ)
  (f4:∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²)→ v p=v q):
  ∀p∈A,∀q∈A,dist p q=1→ v p=v q:=
 (peS hA v f9 (λ p hp q hq h↦ Or.inl (f4 p hp q hq h))).1
theorem exCUP {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A)
  (S:Set ℝ²)
  (hS:∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²)→(p∈S↔q∈S))
  (b77:∃p∈A,∃q∈A,dist p q=1∧p∈S∧q∉S)
  (w:ℝ²) (hw:w≠0):
  ∃p∈A,∃q∈A,dist p q=1∧p∈S∧q∉S∧⟪p-q,w⟫_ℝ<0:=by
 classical
 by_contra b5
 have pq:∀p∈A,∀q∈A,dist p q=1→ p∈S→ q∉S→0≤⟪p-q,w⟫_ℝ:=by
  intro p hp q hq a8 c8 d8
  by_contra b8
  exact b5 ⟨p,hp,q,hq,a8,c8,d8,not_le.mp b8⟩
 obtain ⟨v,hv1,o4⟩:∃v:ℝ²→ℝ²,(∀x,x∈S→ v x=w)∧(∀x,x∉S→ v x=0):=
  ⟨λ x↦ if x∈S then w else 0,λ x hx↦ Q5 hx,λ x hx↦ Qw hx⟩
 have f9:∀p∈A,∀q∈A,dist p q=1→0≤⟪p-q,v p-v q⟫_ℝ:=by
  intro p hp q hq a8
  by_cases c8:p∈S
  ·by_cases d8:q∈S
   ·exact X0 (by rw [hv1 p c8,hv1 q d8,sub_self,inner_zero_right])
   ·rw [hv1 p c8,o4 q d8,sub_zero]
    exact pq p hp q hq a8 c8 d8
  ·by_cases d8:q∈S
   ·have h:=pq q hq p hp (by rw [dist_comm];exact a8) d8 c8
    have h2:⟪p-q,v p-v q⟫_ℝ=⟪q-p,w⟫_ℝ:=by
     rw[o4 p c8,hv1 q d8,zero_sub,inner_neg_right,←inner_neg_left,neg_sub]
    rw[h2]
    exact h
   ·exact X0 (by rw [o4 p c8,o4 q d8,sub_self,inner_zero_right])
 have f4:∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²)→ v p=v q:=by
  intro p hp q hq a8
  by_cases c8:p∈S
  ·rw [hv1 p c8,hv1 q ((hS p hp q hq a8).mp c8)]
  ·rw [o4 p c8,o4 q (λ h↦ c8 ((hS p hp q hq a8).mpr h))]
 obtain ⟨p,hp,q,hq,a8,c8,d8⟩:=b77
 have h:=perturbation hA v f9 f4 p hp q hq a8
 rw[hv1 p c8,o4 q d8] at h
 exact hw h
theorem unNNI {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A)
  {p:ℝ²} (hp:p∈A) (hpd:∀q∈A,dist p q≠diam (A:Set ℝ²))
  (hpu:∃q∈A,dist p q=1) (w:ℝ²) (hw:w≠0):
  ∃q∈A,dist p q=1∧0<⟪q-p,w⟫_ℝ:=by
 have hS:∀a∈A,∀b∈A,dist a b=diam (A:Set ℝ²) →
   (a∈({p}:Set ℝ²)↔b∈({p}:Set ℝ²)):=by
  intro a ha b hb a6
  constructor
  ·intro h
   rw[Q6] at h
   rw[h] at a6
   exact absurd a6 (hpd b hb)
  ·intro h
   rw[Q6] at h
   rw[h,dist_comm] at a6
   exact absurd a6 (hpd a ha)
 obtain ⟨q,hq,a8⟩:=hpu
 have i4:q∉({p}:Set ℝ²):=by
  intro h
  rw[Q6] at h
  rw[h,Q3] at a8
  norm_num at a8
 obtain ⟨a,ha,b,hb,a6,j7,j6,b8⟩:=exCUP hA {p} hS
  ⟨p,hp,q,hq,a8,Set.mem_singleton p,i4⟩ w hw
 rw[Q6] at j7
 rw[j7] at a6 b8
 refine ⟨b,hb,a6,?_⟩
 have h2:⟪b-p,w⟫_ℝ=-⟪p-b,w⟫_ℝ:=by
  rw[←inner_neg_left,neg_sub]
 linarith
lemma exP {u:ℝ²} (hu:u≠0):∃w:ℝ²,w≠0∧⟪u,w⟫_ℝ=0:=by
 refine ⟨WithLp.toLp 2 ![-u 1,u 0],λ h↦ hu ?_,?_⟩
 ·have h0:-u 1=0:=by simpa using congrArg (λ x:ℝ²↦ x 0) h
  have h1:u 0=0:=by simpa using congrArg (λ x:ℝ²↦ x 1) h
  ext i
  fin_cases i
  ·simpa using h1
  ·simpa using h0
 ·rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp[dotProduct,Fin.sum_univ_two,QO]
end E99.ContactMinimal
end
section
namespace E99.StrictStress
open Set Metric EuclideanGeometry Filter
open scoped InnerProductSpace Topology
theorem farkas {ι V:Type*} [AddCommGroup V] [Module ℝ V] (s:Finset ι)
  (a:ι→ V →ₗ[ℝ] ℝ) (b:V →ₗ[ℝ] ℝ)
  (h:∀v:V,(∀e∈s,0≤ a e v)→0≤ b v):
  ∃c:ι→ℝ,(∀e∈s,0≤ c e)∧∀v:V,b v=∑e∈s,c e*a e v:=by
 classical
 induction s using Finset.induction_on generalizing a b with
 | empty =>
  refine ⟨λ _↦ 0,λ _ _↦ le_rfl,λ v↦ ?_⟩
  have h1:=h v (by simp)
  have h2:=h (-v) (by simp)
  rw[map_neg] at h2
  rw[W2]
  linarith
 | insert i t hi ih =>
  by_cases ku:∀v:V,(∀e∈t,0≤ a e v)→0≤ b v
  ·obtain ⟨c,f2,hc⟩:=ih a b ku
   refine ⟨λ e↦ if e=i then 0 else c e,λ e he↦ ?_,λ v↦ ?_⟩
   ·by_cases s7:e=i
    ·simp [s7]
    ·simp only [Qw s7]
     exact f2 e ((Ws.mp he).resolve_left s7)
   ·rw [Zf hi]
    dsimp only
    rw[Q5 rfl,zero_mul,zero_add,hc v]
    refine Qa rfl λ e he↦ ?_
    rw[Qw (λ h':e=i↦ hi (h' ▸ he))]
  ·obtain ⟨x,hx,hbx⟩:∃x:V,(∀e∈t,0≤ a e x)∧b x<0:=by
    by_contra a5
    exact ku λ v hv↦ by
     by_contra hb
     exact a5 ⟨v,hv,not_le.mp hb⟩
   have hα:a i x<0:=by
    by_contra b5
    have:=h x ((X9 _ _ _).mpr ⟨ZL.mp b5,hx⟩)
    linarith
   have bb:a i x≠0:=ne_of_lt hα
   have hr4:∀v:V,(∀e∈t,0≤(a e-(a e x/a i x)•a i) v) →
     0≤(b-(b x/a i x)•a i) v:=by
    intro v hv
    have hy:∀e∈insert i t,0≤ a e (v-(a i v/a i x)•x):=by
     refine (X9 _ _ _).mpr ⟨?_,λ e he↦ ?_⟩
     ·have h0:a i (v-(a i v/a i x)•x)=0:=by
       rw[map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ bb,sub_self]
      exact X0 h0.symm
     ·have h1:=hv e he
      rw[ZS,LinearMap.smul_apply,smul_eq_mul] at h1
      rw[map_sub,map_smul,smul_eq_mul]
      have e1:a e v-a i v/a i x*a e x=a e v-a e x/a i x*a i v:=by ring
      rw[e1]
      exact h1
    have key:=h _ hy
    rw[map_sub,map_smul,smul_eq_mul] at key
    rw[ZS,LinearMap.smul_apply,smul_eq_mul]
    have e2:b v-b x/a i x*a i v=b v-a i v/a i x*b x:=by ring
    rw[e2]
    exact key
   obtain ⟨c,f2,hc⟩:=ih _ _ hr4
   refine ⟨λ e↦ if e=i then (b x-∑f∈t,c f*a f x)/a i x else c e,
    λ e he↦ ?_,λ v↦ ?_⟩
   ·by_cases s7:e=i
    ·simp only [Q5 s7]
     refine QP ?_ (le_of_lt hα)
     have:0≤∑f∈t,c f*a f x:=
      Qq λ f hf↦ Qd (f2 f hf) (hx f hf)
     linarith
    ·simp only [Qw s7]
     exact f2 e ((Ws.mp he).resolve_left s7)
   ·have hv:=hc v
    simp only[ZS,LinearMap.smul_apply,smul_eq_mul] at hv
    have e1:∑e∈t,c e*(a e v-a e x/a i x*a i v)
      = ∑e∈t,c e*a e v-(∑e∈t,c e*a e x)/a i x*a i v:=by
     rw[Finset.sum_div,sum_mul,←sum_sub_distrib]
     refine Qa rfl λ e _↦ ?_
     ring
    rw[e1] at hv
    rw[Zf hi]
    dsimp only
    rw[Q5 rfl]
    have e3:∑e∈t,(if e=i then (b x-∑f∈t,c f*a f x)/a i x else c e)*a e v
      = ∑e∈t,c e*a e v:=by
     refine Qa rfl λ e he↦ ?_
     rw[Qw (λ h':e=i↦ hi (h' ▸ he))]
    rw[e3]
    linear_combination hv
theorem stP {ι V:Type*} [AddCommGroup V] [Module ℝ V] (s:Finset ι)
  (a:ι→ V →ₗ[ℝ] ℝ)
  (h:∀v:V,(∀e∈s,0≤ a e v)→∀e∈s,a e v=0):
  ∃μ:ι→ℝ,(∀e∈s,0<μ e)∧∀v:V,∑e∈s,μ e*a e v=0:=by
 classical
 have key:∀e∈s,∃c:ι→ℝ,(∀f∈s,0≤ c f) ∧
   ∀v:V,-(a e v)=∑f∈s,c f*a f v:=by
  intro e he
  obtain ⟨c,f2,hc⟩:=farkas s a (-(a e)) (λ v hv↦ by
   rw[XV,h v hv e he,neg_zero])
  exact ⟨c,f2,λ v↦ by rw [←hc v,XV]⟩
 choose! c f2 hc using key
 refine ⟨λ f↦ 1+∑e∈s,c e f,λ f hf↦ ?_,λ v↦ ?_⟩
 ·have:0≤∑e∈s,c e f:=Qq λ e he↦ f2 e he f hf
  linarith
 ·have h1:∑f∈s,(1+∑e∈s,c e f)*a f v
    = ∑f∈s,a f v+∑e∈s,∑f∈s,c e f*a f v:=by
   rw[Xk,←sum_add_distrib]
   refine Qa rfl λ f _↦ ?_
   rw[add_mul,one_mul,sum_mul]
  have h2:∑e∈s,∑f∈s,c e f*a f v=∑e∈s,-(a e v):=
   Qa rfl λ e he↦ (hc e he v).symm
  rw[h1,h2,sum_neg_distrib,add_neg_cancel]
open E99.ContactMinimal
noncomputable def edF (p q:ℝ²):(ℝ²→ℝ²) →ₗ[ℝ] ℝ where
 toFun v:=⟪p-q,v p-v q⟫_ℝ
 map_add' v w:=by
  rw[Pi.add_apply,Pi.add_apply,add_sub_add_comm,ipAddR]
 map_smul' c v:=by
  rw[Pi.smul_apply,Pi.smul_apply,←Xd,real_inner_smul_right,RingHom.id_apply,
   smul_eq_mul]
lemma edFA (p q:ℝ²) (v:ℝ²→ℝ²):edF p q v=⟪p-q,v p-v q⟫_ℝ:=rfl
lemma edFS (p q:ℝ²) (v:ℝ²→ℝ²):edF q p v=edF p q v:=by
 rw[edFA,edFA,←neg_sub p q,←neg_sub (v p) (v q),X5]
theorem fiLOC {ι V V':Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup V'] [Module ℝ V'] [FiniteDimensional ℝ V'] (s:Finset ι)
  (a:ι→ V →ₗ[ℝ] ℝ) (g:V →ₗ[ℝ] V')
  (hg:∀v:V,(∀e∈s,a e v=0)→ g v=0→ v=0):
  Module.finrank ℝ V≤ Module.finrank ℝ V'+s.card:=by
 have c9:Function.Injective ((LinearMap.pi λ e:↥s↦ a e.1).prod g):=by
  refine (injective_iff_map_eq_zero _).mpr λ v hv↦ ?_
  have h1:(LinearMap.pi λ e:↥s↦ a e.1) v=0:=congrArg Prod.fst hv
  exact hg v (λ e he↦ congrFun h1 ⟨e,he⟩) (congrArg Prod.snd hv)
 have h1:=LinearMap.finrank_le_finrank_of_injective c9
 rw[Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at h1
 omega
lemma fiFP (ι:Type*) [Finite ι]:
  Module.finrank ℝ (ι→ℝ²)=2*Nat.card ι:=by
 have:=Fintype.ofFinite ι
 rw[Module.finrank_pi_fintype ℝ,sum_const,Finset.card_univ,smul_eq_mul,
  finrank_euclideanSpace_fin,Nat.card_eq_fintype_card,QO]
lemma exE {ι M:Type*} [AddCommGroup M] [Module ℝ M] (S:Finset ℝ²)
  (c:S→ι):
  ∃L:(ι→ M) →ₗ[ℝ] (ℝ²→ M),
   (∀(w:ι→ M) (p:ℝ²) (hp:p∈S),L w p=w (c ⟨p,hp⟩)) ∧
   ∀(w:ι→ M) (p:ℝ²),p∉S→ L w p=0:=by
 classical
 exact ⟨{ toFun:=fun w p=>if h:p∈S then w (c ⟨p,h⟩) else 0,map_add':=fun w w'=>funext λ p↦ by by_cases h:p∈S<;>simp [h],map_smul':=fun a w=>funext λ p↦ by by_cases h:p∈S<;>simp [h] },
  λ w p hp↦ dif_pos hp,λ w p hp↦ dif_neg hp⟩
theorem exDPO {n:ℕ} {A S:Finset ℝ²} (hA:IsContactMinimal n A)
  (hSA:S⊆A) (hS:∀p∈S,∀q∈A,dist p q=1→ q∈S)
  (a5:∃p∈S,∃q∈S,dist p q=1):
  ∃p∈S,∃q∈A,dist p q=diam (A:Set ℝ²):=by
 classical
 by_contra b5
 obtain ⟨p₀,dg,q₀,bl,ao⟩:=a5
 have hi3:∀p∈A,∀q∈A,dist p q=1→(p∈S↔q∈S):=fun p hp q hq h =>
  ⟨λ c8↦ hS p c8 q hq h,λ d8↦ hS q d8 p hp ((dist_comm q p).trans h)⟩
 have h1:(if p₀∈S then p₀ else 0)=(if q₀∈S then q₀ else 0):=
  perturbation hA (λ p↦ if p∈S then p else 0)
   (λ   p hp q hq a8↦ by
    show 0≤⟪p-q,(if p∈S then p else 0)-(if q∈S then q else 0)⟫_ℝ
    by_cases c8:p∈S
    ·rw [Q5 c8,Q5 ((hi3 p hp q hq a8).mp c8)]
     exact XC
    ·have d8:q∉S:=fun d8=>c8 ((hi3 p hp q hq a8).mpr d8)
     have h0:⟪p-q,(0:ℝ²)-0⟫_ℝ=0:=by rw [sub_zero,inner_zero_right]
     rw[Qw c8,Qw d8]
     exact X0 h0.symm)
   (λ p hp q hq a8↦ by
    have c8:p∉S:=fun c8=>b5 ⟨p,c8,q,hq,a8⟩
    have d8:q∉S:=fun d8=>b5 ⟨q,d8,p,hp,(dist_comm q p).trans a8⟩
    show (if p∈S then p else 0)=(if q∈S then q else 0)
    rw[Qw c8,Qw d8])
   p₀ (hSA dg) q₀ (hSA bl) ao
 rw[Q5 dg,Q5 bl] at h1
 rw[h1,Q3] at ao
 exact QN ao
lemma inPOD {A:Finset ℝ²} (hd:0< diam (A:Set ℝ²)) {p b r:ℝ²}
  (hb:b∈A) (hr:r∈A) (ez:dist p b=diam (A:Set ℝ²))
  (n8:dist p r=diam (A:Set ℝ²)):0<⟪b-p,r-p⟫_ℝ:=by
 have h1:‖b-p‖=diam (A:Set ℝ²):=by
  rw[←distN,dist_comm]
  exact ez
 have h2:‖r-p‖=diam (A:Set ℝ²):=by
  rw[←distN,dist_comm]
  exact n8
 have h3:‖(b-p)-(r-p)‖≤ diam (A:Set ℝ²):=by
  rw[X3,←distN]
  exact Qn A.finite_toSet.isBounded hb hr
 have h4:=Xl (b-p) (r-p)
 rw[h1,h2] at h4
 have h5:‖(b-p)-(r-p)‖^2≤ diam (A:Set ℝ²)^2:=
  pow_le_pow_left₀ (normNN _) h3 2
 have h6:0< diam (A:Set ℝ²)^2:=Wl hd 2
 linarith
theorem exUNO2 {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A)
  {p q:ℝ²} (hp:p∈A) (hq:q∈A) (a8:dist p q=diam (A:Set ℝ²)):
  ∃r∈A,dist p r=1:=by
 classical
 by_contra bp
 have ue:∀r∈A,dist p r≠1:=fun r hr h=>bp ⟨r,hr,h⟩
 have hd:0< diam (A:Set ℝ²):=Qt zero_lt_one (onLD hA.1.2.1)
 have a5:∀b:ℝ²,dist p b=diam (A:Set ℝ²)→ b≠p:=by
  intro b hb n2
  rw[n2,Q3] at hb
  exact hd.ne hb
 obtain ⟨v,hv⟩:∃v:ℝ²→ℝ²,v=fun x=>if x=p then q-p else 0:=⟨_,rfl⟩
 have jr:v p=q-p:=by
  rw[hv]
  exact Q5 rfl
 have eo:∀x,x≠p→ v x=0:=fun x hx=>by
  rw[hv]
  exact Qw hx
 have f9:∀a∈A,∀b∈A,dist a b=1→0≤⟪a-b,v a-v b⟫_ℝ:=by
  intro a ha b hb a6
  have kx:a≠p:=fun h=>ue b hb (by rw [←h];exact a6)
  have n2:b≠p:=fun h=>ue a ha (by rw [←h,dist_comm];exact a6)
  simp only[eo a kx,eo b n2,sub_zero,inner_zero_right,Xv]
 have f4:∀a∈A,∀b∈A,dist a b=diam (A:Set ℝ²) →
   v a=v b∨⟪a-b,v a-v b⟫_ℝ<0:=by
  intro a ha b hb a6
  by_cases kx:a=p
  ·rw [kx] at a6 ⊢
   have h:=inPOD hd hb hq a6 a8
   right
   rw[jr,eo b (a5 b a6),sub_zero,←neg_sub b p,inner_neg_left]
   linarith
  ·by_cases n2:b=p
   ·rw [n2] at a6 ⊢
    have h:=inPOD hd ha hq ((dist_comm _ _).trans a6) a8
    right
    rw[eo a kx,jr,zero_sub,inner_neg_right]
    linarith
   ·left
    rw[eo a kx,eo b n2]
 have key:=(peS hA v f9 f4).2 p hp q hq a8
 rw[jr,eo q (a5 q a8)] at key
 exact a5 q a8 (Qh.mp key)
end E99.StrictStress
end
section
/-
Every declaration of this file is copied, with the changes named below, from
Erdos-99-Partial, a Lean development by Naveen Stewart.
Source repository: https://github.com/Naveen18888/Erdos-99-Partial
Source commit: d2bab08b0fbd5537310ec2e859107bbc042dd64d (d2bab08)
Source files: Erdos99Proof/Core01.lean, Erdos99Proof/Core02.lean and Erdos99Proof/Core03.lean
Licence of the source: Apache License, Version 2.0. See LICENSE and NOTICE in this repository.
The Lean files of the source carry no copyright line and no author line.
Modified: cut down to 72 declarations; converted from Lean 4.35.0-rc2 with the module system to
Lean 4.33.1 without it; namespace, module name and import lines changed. The comment
below the first lines of the file gives the details.
-/
/-
# Erdős Problem 99: the release direction of a set whose unit graph is not connected

Assembled by the agent of experiment E-27 of the Erdős 99 workstream,
29 Nov 2026. Report: the project log E-27.

Every declaration of this file is the work of Naveen Stewart. The 72 declarations are copied
from his Lean development Erdos-99-Partial (repository Naveen18888/Erdos-99-Partial, commit
d2bab08b0fbd5537310ec2e859107bbc042dd64d, Apache License 2.0), files Erdos99Proof/Core01.lean,
Erdos99Proof/Core02.lean and Erdos99Proof/Core03.lean. They are exactly the declarations of
these files that the theorem `exists_release_C` (Core03.lean, line 1194) depends on; the list
was taken from the dependency data of experiment E-01 (the files archive of experiment E-01).

Changes made to the text: the declarations were cut out of their files in the order of the
files; the namespaces `Erdos99` and `EstablishedExternalResults` of the original were replaced
by the one namespace `E99.Release`; the visibility keywords of the module system at the head of
the sections were removed. No statement and no proof was changed.
-/
namespace E99.Release
section EstablishedExternalResults
open scoped BigOperators Real
open Set Metric Complex
noncomputable section
open Classical
section Winding
def wiS (x:ℂ):List ℂ→ℝ
 | u :: v :: l=>arg ((v-x)/(u-x))+wiS x (v :: l)
 | _=>0
def polyline:List ℂ→ Set ℂ
 | u :: v :: l=>segment ℝ u v∪polyline (v :: l)
 | [u]=>{u}
 | []=>∅
lemma heM (u:ℂ) (l:List ℂ):u∈polyline (u :: l):=by
 cases l with
 | nil=>simp [polyline]
 | cons v l=>exact Or.inl (Zv ℝ u v)
def unD (x z:ℂ):ℂ:=(z-x)/(‖z-x‖:ℂ)
lemma exWS (x:ℂ):∀(u:ℂ) (l:List ℂ),x∉polyline (u :: l) →
  cexp (wiS x (u :: l)*I)*unD x u=unD x ((u :: l).getLast (by simp))
 | u,[],_=>by simp [wiS]
 | u,v :: l,h=>by
  have hu:u-x≠0:=by
   intro h0;apply h;left;rw [Qh.mp h0];exact Zv ℝ x v
  have hv:v-x≠0:=by
   intro h0;apply h;left;rw [Qh.mp h0];exact ZE ℝ u x
  have ih:=exWS x v l (λ h'↦ h (Or.inr h'))
  have key:cexp (arg ((v-x)/(u-x))*I)*unD x u=unD x v:=by
   have hq:=norm_mul_exp_arg_mul_I ((v-x)/(u-x))
   have hn:(‖(v-x)/(u-x)‖:ℂ)≠0:=by
    rw[ofReal_ne_zero,Zu];exact div_ne_zero hv hu
   have he:cexp (↑(arg ((v-x)/(u-x)))*I) =
     (v-x)/(u-x)/‖(v-x)/(u-x)‖:=by
    rw[Zw hn,QO];exact hq
   rw[he]
   simp only[unD,norm_div]
   have h1:(‖u-x‖:ℂ)≠0:=by rw [ofReal_ne_zero,Zu];exact hu
   have h2:(‖v-x‖:ℂ)≠0:=by rw [ofReal_ne_zero,Zu];exact hv
   push_cast
   field_simp
  rw[List.getLast_cons_cons,←ih]
  simp only[wiS]
  rw[ofReal_add,add_mul,Complex.exp_add,QO (cexp _) (cexp _),mul_assoc,key]
lemma wiSMI (x u:ℂ) (l:List ℂ) (hx:x∉polyline (u :: l))
  (hc:(u :: l).getLast (by simp)=u):∃n:ℤ,wiS x (u :: l)=2*π*n:=by
 have h:=exWS x u l hx
 rw[hc] at h
 have hu:u-x≠0:=by
  intro h0;apply hx;rw [Qh.mp h0];exact heM _ _
 have hd:unD x u≠0:=by
  rw[unD];refine div_ne_zero hu ?_
  rw[ofReal_ne_zero,Zu];exact hu
 have h1:cexp (wiS x (u :: l)*I)=1:=
  mul_right_cancel₀ hd (h.trans (one_mul _).symm)
 obtain ⟨n,hn⟩:=Complex.exp_eq_one_iff.mp h1
 refine ⟨n,?_⟩
 have:((wiS x (u :: l):ℝ):ℂ)=((2*π*n:ℝ):ℂ):=by
  have hI:(I:ℂ)≠0:=I_ne_zero
  apply mul_right_cancel₀ hI
  rw[hn];push_cast;ring
 exact_mod_cast this
lemma meSPO {u v x:ℂ} (h:x∉segment ℝ u v):
  (v-x)/(u-x)∈slitPlane:=by
 have hu:u-x≠0:=by
  intro h0;apply h;rw [Qh.mp h0];exact Zv ℝ x v
 by_contra hq
 rw[mem_slitPlane_iff] at hq
 push_neg at hq
 obtain ⟨gl,fi⟩:=hq
 set q:=(v-x)/(u-x) with yc
 have bm:q=((q.re:ℝ):ℂ):=by apply Complex.ext<;>simp [fi]
 have gg:v-x=q*(u-x):=by rw [yc];field_simp
 set s:=-q.re with hs
 have k0:0≤ s:=by linarith
 apply h
 rw[segment_eq_image]
 refine ⟨1/(1+s),⟨by positivity,?_⟩,?_⟩
 ·rw [ZZ (by positivity)];linarith
 ·have h1s:(1+(s:ℂ))≠0:=by
   have:(0:ℝ)<1+s:=by linarith
   exact_mod_cast this.ne'
  rw[bm] at gg
  have hv:v=x+(-(s:ℂ))*(u-x):=by
   rw[hs];push_cast;linear_combination gg
  simp only[Complex.real_smul]
  rw[hv]
  push_cast
  field_simp
  ring
lemma coAWS (x:ℂ):∀(u:ℂ) (l:List ℂ),x∉polyline (u :: l) →
  ContinuousAt (λ y↦ wiS y (u :: l)) x
 | u,[],_=>by simp only [wiS];exact continuousAt_const
 | u,v :: l,h=>by
  have hu:u-x≠0:=by
   intro h0;apply h;left;rw [Qh.mp h0];exact Zv ℝ x v
  have ih:=coAWS x v l (λ h'↦ h (Or.inr h'))
  simp only[wiS]
  refine ContinuousAt.add ?_ ih
  exact ContinuousAt.comp (g:=arg) (f:=fun y=>(v-y)/(u-y))
   (continuousAt_arg (meSPO (λ h'↦ h (Or.inl h'))))
   ((continuousAt_const.sub continuousAt_id).div (continuousAt_const.sub continuousAt_id) hu)
lemma wiSEO {C:Set ℂ} (hC:IsPreconnected C) (u:ℂ) (l:List ℂ)
  (hc:(u :: l).getLast (by simp)=u) (hCp:∀y∈C,y∉polyline (u :: l))
  {y z:ℂ} (hy:y∈C) (hz:z∈C):wiS y (u :: l)=wiS z (u :: l):=by
 have hd:IsDiscrete (range ((↑):ℤ→ℝ)):=
  IsEmbedding.isDiscrete_range Int.isClosedEmbedding_coe_real.isEmbedding.isInducing
 have t0:ContinuousOn (λ w↦ wiS w (u :: l)/(2*π)) C:=by
  intro w hw
  exact ((coAWS w u l (hCp w hw)).div_const _).continuousWithinAt
 have hm2:MapsTo (λ w↦ wiS w (u :: l)/(2*π)) C (range ((↑):ℤ→ℝ)):=by
  intro w hw
  obtain ⟨n,hn⟩:=wiSMI w u l (hCp w hw) hc
  refine ⟨n,?_⟩
  simp only[hn]
  field_simp
 have:=hC.constant_of_mapsTo hd t0 hm2 hy hz
 have gm:(2*π)≠0:=by positivity
 field_simp at this
 exact this
end Winding
section Sides
def wc (a b z:ℂ):ℂ:=(z-a)/(b-a)
variable {a b:ℂ}
lemma eqP (a6:a≠b) (z:ℂ):z=a+(b-a)*wc a b z:=by
 have:b-a≠0:=Z3.mpr a6.symm
 simp only[wc];field_simp;ring
lemma wcS (z p:ℂ):wc a b z-wc a b p=(z-p)/(b-a):=by
 simp only[wc];ring
lemma noWS (a6:a≠b) (z p:ℂ):
  ‖wc a b z-wc a b p‖*‖b-a‖=dist z p:=by
 have:b-a≠0:=Z3.mpr a6.symm
 rw[wcS,norm_div,distN,div_mul_cancel₀ _ (Zu.mpr this)]
end Sides
section Cutting
variable {a b:ℂ}
lemma diPE (a6:a≠b) {w:ℂ} (hw:w≠0):
  (b-(a+(b-a)*w))/(a-(a+(b-a)*w))=(w-1)/w:=by
 have gw:b-a≠0:=Z3.mpr a6.symm
 rw[div_eq_div_iff (by
  intro h;apply hw
  have:(b-a)*w=0:=by linear_combination -h
  exact (Qk.mp this).resolve_left gw) hw]
 ring
end Cutting
end
end EstablishedExternalResults
section PlaneFaces
open scoped BigOperators Real
open Set Metric Complex
noncomputable section
open Classical
section UnitGraph
lemma seID {X:Finset ℂ} (hX:∀x∈X,∀y∈X,x≠y→1≤ dist x y)
  {a b c d:ℂ} (ha:a∈X) (hb:b∈X) (hc:c∈X) (hd:d∈X)
  (a6:dist a b=1) (hcd:dist c d=1)
  (j3:a≠c) (had:a≠d) (f6:b≠c) (hbd:b≠d) {p:ℂ}
  (y9:p∈segment ℝ a b) (y8:p∈segment ℝ c d):False:=by
 have e1:=Xs y9
 have e2:=Xs y8
 rw[dist_comm c p] at e2
 have h1:=hX a ha c hc j3
 have h2:=hX a ha d hd had
 have h3:=hX b hb c hc f6
 have h4:=hX b hb d hd hbd
 have t1:=ZV a p c
 have t2:=ZV a p d
 have t3:=ZV b p c
 have t4:=ZV b p d
 rw[dist_comm b p] at t3 t4
 have s1:dist a p=1/2:=by linarith
 have s2:dist p b=1/2:=by linarith
 have s3:dist p c=1/2:=by linarith
 have ez:p-a=b-p:=by
  have hr:SameRay ℝ (p-a) (b-p):=by
   rw[sameRay_iff_norm_add]
   simp only[XS,←distN]
   rw[dist_comm p a,dist_comm b p,dist_comm b a];linarith
  exact hr.eq_of_norm_eq
   (by rw [←distN,←distN,dist_comm p a,dist_comm b p];linarith)
 have ow:p-a=c-p:=by
  have hr:SameRay ℝ (p-a) (c-p):=by
   rw[sameRay_iff_norm_add]
   simp only[XS,←distN]
   rw[dist_comm p a,dist_comm c p,dist_comm c a];linarith
  exact hr.eq_of_norm_eq
   (by rw [←distN,←distN,dist_comm p a,dist_comm c p];linarith)
 exact f6 (by rw [ez] at ow;linear_combination ow)
end UnitGraph
end
end PlaneFaces
section Winding
open scoped Real ComplexConjugate
open Complex Set Metric
noncomputable section
lemma arDOR {z w:ℂ} (hz:0< z.re) (hw:0< w.re):
  arg (w/z)=arg w-arg z:=by
 have cw:z≠0:=by rintro rfl;simp at hz
 have q8:w≠0:=by rintro rfl;simp at hw
 have h1:=Wv.2 (Or.inl hz)
 have h2:=Wv.2 (Or.inl hw)
 have ze:arg z≠π:=by
  intro h;rw [h,ZB X8] at h1;linarith [X8]
 rw[div_eq_mul_inv,(arg_mul_eq_add_arg_iff q8 (inv_ne_zero cw)).2,arg_inv,Qw ze]
 ·ring
 ·rw [arg_inv,Qw ze]
  rw[XE] at h1 h2
  constructor<;>linarith
lemma wiSEO2 {x ω:ℂ}:∀(u:ℂ) (l:List ℂ),
  (∀v∈u :: l,0<((v-x)*conj ω).re) →
  wiS x (u :: l)=arg (((u :: l).getLast (by simp)-x)*conj ω)-arg ((u-x)*conj ω)
 | u,[],_=>by simp [wiS]
 | u,v :: l,h=>by
  have ih:=wiSEO2 v l (λ y hy↦ h y (QQ _ hy))
  have hu:=h u (by simp)
  have hv:=h v (by simp)
  have hω:conj ω≠0:=by rintro h0;rw [h0,mul_zero] at hu;simp at hu
  have hq:(v-x)/(u-x)=((v-x)*conj ω)/((u-x)*conj ω):=by
   rw[mul_div_mul_right _ _ hω]
  simp only[wiS]
  rw[ih,hq,arDOR hu hv,List.getLast_cons_cons]
  ring
lemma wiSEZ {x ω:ℂ} (u:ℂ) (l:List ℂ)
  (hc:(u :: l).getLast (by simp)=u) (h:∀v∈u :: l,0<((v-x)*conj ω).re):
  wiS x (u :: l)=0:=by
 rw[wiSEO2 u l h,hc,sub_self]
lemma reIQ (w:ℂ):
  ((w-1)/w).re=(w.re^2-w.re+w.im^2)/normSq w ∧
   ((w-1)/w).im=w.im/normSq w:=by
 rw[div_re,div_im]
 simp only[sub_re,one_re,sub_im,one_im,sub_zero]
 constructor<;>ring
lemma reIA {w:ℂ} (hw:‖w-1/2‖<1/2):w.re^2-w.re+w.im^2<0:=by
 have h:=(sq_lt_sq₀ (normNN _) (by norm_num)).2 hw
 rw[←normSq_eq_norm_sq,normSq_apply] at h
 simp only[sub_re,sub_im] at h
 norm_num at h
 nlinarith
lemma noSPO {w:ℂ} (hw:‖w-1/2‖<1/2):0< normSq w:=by
 rw[normSq_pos]
 rintro rfl
 norm_num at hw
lemma arQG {w:ℂ} (hw:‖w-1/2‖<1/2) (fi:0< w.im):
  π/2< arg ((w-1)/w):=by
 obtain ⟨gl,hi⟩:=reIQ w
 have hn:=noSPO hw
 have h1:((w-1)/w).re<0:=by rw [gl];exact QX (reIA hw) hn
 have h2:0<((w-1)/w).im:=by rw [hi];exact Q8 fi hn
 have h3:¬|arg ((w-1)/w)| ≤π/2:=by rw [Ww];linarith
 rw[ZW (arg_nonneg_iff.2 h2.le)] at h3
 linarith
lemma arQL {w:ℂ} (hw:‖w-1/2‖<1/2) (fi:w.im<0):
  arg ((w-1)/w)< -(π/2):=by
 obtain ⟨gl,hi⟩:=reIQ w
 have hn:=noSPO hw
 have h1:((w-1)/w).re<0:=by rw [gl];exact QX (reIA hw) hn
 have h2:((w-1)/w).im<0:=by rw [hi];exact QX fi hn
 have h3:¬|arg ((w-1)/w)| ≤π/2:=by rw [Ww];linarith
 rw[abs_of_neg (arg_neg_iff.2 h2)] at h3
 linarith
lemma wiSJ {a b:ℂ} (a6:a≠b) (l:List ℂ)
  (hm:(a+b)/2∉polyline (b :: l)):
  ∃r>0,∀x y:ℂ,dist x ((a+b)/2)< r→ dist y ((a+b)/2)< r →
   0<(wc a b x).im→(wc a b y).im<0→ wiS x (a :: b :: l)≠wiS y (a :: b :: l):=by
 set m:=(a+b)/2 with yf
 have kn:=coAWS m b l hm
 obtain ⟨δ,hδ,hδg⟩:=Metric.continuousAt_iff.mp kn (π/2) (by positivity)
 have gw:0<‖b-a‖:=normPos.mpr (Z3.mpr a6.symm)
 have hwm:wc a b m=1/2:=by
  have:b-a≠0:=Z3.mpr a6.symm
  simp only[wc,yf];field_simp;ring
 refine ⟨min δ (‖b-a‖/2),Z6 hδ (by positivity),?_⟩
 have key:∀x:ℂ,dist x m< min δ (‖b-a‖/2) →
   ‖wc a b x-1/2‖<1/2∧wiS x (a :: b :: l) =
    arg ((wc a b x-1)/wc a b x)+wiS x (b :: l) ∧
    |wiS x (b :: l)-wiS m (b :: l)|<π/2:=by
  intro x hx
  have da:=hx.trans_le (QA _ _)
  have en:=hx.trans_le (Qz _ _)
  have hn:=noWS a6 x m
  rw[hwm] at hn
  have hw:‖wc a b x-1/2‖<1/2:=by
   by_contra hc;push_neg at hc
   have:‖b-a‖/2≤ dist x m:=by rw [←hn];nlinarith
   linarith
  refine ⟨hw,?_,?_⟩
  ·have q8:wc a b x≠0:=by rintro h0;rw [h0] at hw;norm_num at hw
   simp only[wiS]
   congr 2
   conv_lhs=>rw [eqP a6 x]
   exact diPE a6 q8
  ·have:=hδg da
   rwa [Real.dist_eq] at this
 intro x y hx hy i9 i3 b9
 obtain ⟨hwx,ex,gx⟩:=key x hx
 obtain ⟨hwy,ey,gy⟩:=key y hy
 have h1:=arQG hwx i9
 have h2:=arQL hwy i3
 rw[ex,ey] at b9
 rw[XE] at gx gy
 linarith
lemma isPP:∀(u:ℂ) (l:List ℂ),IsPreconnected (polyline (u :: l))
 | u,[]=>by simp only [polyline];exact isPreconnected_singleton
 | u,v :: l=>by
  simp only[polyline]
  exact IsPreconnected.union v (ZE ℝ u v) (heM v l)
   (convex_segment u v).isPreconnected (isPP v l)
end
end Winding
section Crux
open scoped Real ComplexConjugate
open Complex Set Metric
noncomputable section
def ccr (u v:ℂ):ℝ:=(conj u*v).im
lemma crE (u v:ℂ):ccr u v=u.re*v.im-u.im*v.re:=by
 simp[ccr];ring
lemma seP {x y z:ℂ} (hz:z∈segment ℝ x y):
  ∃s:ℝ,0≤ s∧s≤1∧z=x+(s:ℂ)*(y-x):=by
 rw[Wk] at hz
 obtain ⟨s,⟨k0,bf⟩,rfl⟩:=hz
 exact ⟨s,k0,bf,by simp only [Complex.real_smul]⟩
lemma mePOM:∀(u:ℂ) (l:List ℂ) (z:ℂ),z∈u :: l→ z∈polyline (u :: l)
 | u,[],z,hz=>by simp only [Zi] at hz;subst hz;simp [polyline]
 | u,v :: l,z,hz=>by
  rcases List.mem_cons.1 hz with rfl | hz
  ·exact heM _ _
  ·exact Or.inr (mePOM v l z hz)
lemma geLMP (u:ℂ) (l:List ℂ):
  (u :: l).getLast (by simp)∈polyline (u :: l):=
 mePOM u l _ (List.getLast_mem _)
lemma mePOC {R:ℂ→ℂ→ Prop}:∀(u:ℂ) (l:List ℂ),(u :: l).IsChain R →
  ∀z∈polyline (u :: l),(l=[]∧z=u)∨∃x y,R x y∧z∈segment ℝ x y
 | u,[],_,z,hz=>by simp only [polyline,Q6] at hz;exact Or.inl ⟨rfl,hz⟩
 | u,v :: l,hc,z,hz=>by
  rw[List.isChain_cons_cons] at hc
  rcases hz with hz | hz
  ·exact Or.inr ⟨u,v,hc.1,hz⟩
  ·rcases mePOC v l hc.2 z hz with ⟨rfl,rfl⟩ | h
   ·exact Or.inr ⟨u,z,hc.1,ZE ℝ u z⟩
   ·exact Or.inr h
lemma isCSS:∀(u:ℂ) (l:List ℂ),
  (u :: l).IsChain (λ x y↦ segment ℝ x y⊆polyline (u :: l))
 | u,[]=>List.isChain_singleton _
 | u,v :: l=>by
  rw[List.isChain_cons_cons]
  refine ⟨λ z hz↦ Or.inl hz,?_⟩
  exact (isCSS v l).imp λ x y h↦ h.trans λ z hz↦ Or.inr hz
lemma isCAM {α:Type*} {R:α→α→ Prop}:∀{l:List α},l.IsChain R →
  l.IsChain (λ x y↦ R x y∧x∈l∧y∈l)
 | [],_=>List.isChain_nil
 | [a],_=>List.isChain_singleton a
 | a :: b :: l,h=>by
  rw[List.isChain_cons_cons] at h ⊢
  refine ⟨⟨h.1,by simp,by simp⟩,?_⟩
  exact (isCAM h.2).imp λ x y a7 ↦
   ⟨a7.1,QQ _ a7.2.1,QQ _ a7.2.2⟩
lemma poCN {Y:Finset ℂ} {c g:ℂ} (hY:∀y∈Y,0≤ ccr c (y-g)):
  ∀(u:ℂ) (l:List ℂ),(∀v∈u :: l,v∈Y)→∀z∈polyline (u :: l),0≤ ccr c (z-g)
 | u,[],hv,z,hz=>by
  simp only[polyline,Q6] at hz;subst hz;exact hY z (hv z (by simp))
 | u,v :: l,hv,z,hz=>by
  rcases hz with hz | hz
  ·obtain ⟨s,k0,bf,rfl⟩:=seP hz
   have h1:=hY u (hv u (by simp))
   have h2:=hY v (hv v (by simp))
   have e:ccr c (u+(s:ℂ)*(v-u)-g)=(1-s)*ccr c (u-g)+s*ccr c (v-g):=by
    simp only[crE,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im]
    ring
   rw[e];nlinarith
  ·exact poCN hY v l (λ w hw↦ hv w (QQ _ hw)) z hz
lemma poRN {Y:Finset ℂ} {c g:ℂ} (hY:∀y∈Y,(conj c*(y-g)).re≤0):
  ∀(u:ℂ) (l:List ℂ),(∀v∈u :: l,v∈Y)→∀z∈polyline (u :: l),
   (conj c*(z-g)).re≤0
 | u,[],hv,z,hz=>by
  simp only[polyline,Q6] at hz;subst hz;exact hY z (hv z (by simp))
 | u,v :: l,hv,z,hz=>by
  rcases hz with hz | hz
  ·obtain ⟨s,k0,bf,rfl⟩:=seP hz
   have h1:=hY u (hv u (by simp))
   have h2:=hY v (hv v (by simp))
   have e:(conj c*(u+(s:ℂ)*(v-u)-g)).re =
     (1-s)*(conj c*(u-g)).re+s*(conj c*(v-g)).re:=by
    simp only[add_re,sub_re,mul_re,mul_im,ofReal_re,ofReal_im,conj_re,conj_im,
     add_im,sub_im]
    ring
   rw[e];nlinarith
  ·exact poRN hY v l (λ w hw↦ hv w (QQ _ hw)) z hz
lemma wcIE (a b z:ℂ):(wc a b z).im=ccr (b-a) (z-a)/normSq (b-a):=by
 simp only[wc,div_im,crE,normSq_apply]
 ring
lemma crL (e B H:ℂ):
  normSq e*ccr B H=(conj e*B).re*ccr e H-ccr e B*(conj e*H).re:=by
 simp only[crE,normSq_apply,mul_re,conj_re,conj_im]
 ring
lemma evLP {c d:ℝ} (hc:0< c):∀ᶠ ε in nhds (0:ℝ),0< c+ε*d:=by
 have t0:Continuous (λ ε:ℝ↦ c+ε*d):=by fun_prop
 have:=t0.tendsto 0
 simp only[zero_mul,add_zero] at this
 exact this.eventually (lt_mem_nhds hc)
lemma reD (c g o z:ℂ) (ε:ℝ):
  (conj c*(z+(ε:ℂ)*(z-o)-g)).re =
   (conj c*(z-g)).re+ε*(conj c*(z-o)).re:=by
 simp only[add_re,sub_re,mul_re,mul_im,ofReal_re,ofReal_im,conj_re,conj_im,add_im,
  sub_im];ring
lemma crSB (c x y z:ℂ):ccr c (z-x)=ccr c (z-y)+ccr c (y-x):=by
 simp only[crE,sub_re,sub_im];ring
lemma cr_self' (c:ℂ):ccr c c=0:=by simp only [crE];ring
lemma crSR (c z:ℂ) (t:ℝ):ccr c ((t:ℂ)*z)=t*ccr c z:=by
 simp only[crE,mul_re,mul_im,ofReal_re,ofReal_im];ring
lemma crS (c z:ℂ):ccr z c=-ccr c z:=by simp only [crE];ring
lemma crDS {g g' o z:ℂ} {ε:ℝ}
  (hz:z∈segment ℝ (g+(ε:ℂ)*(g-o)) (g'+(ε:ℂ)*(g'-o))):
  ccr (g'-g) (z-g)=-ε*ccr (g'-g) (o-g):=by
 obtain ⟨s,-,-,rfl⟩:=seP hz
 simp only[crE,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im];ring
lemma reCN (z w:ℂ):(z*conj (-w)).re=-(conj w*z).re:=by
 simp only[mul_re,conj_re,conj_im,neg_re,neg_im];ring
lemma reCI (z c:ℂ):(z*conj (I*c)).re=ccr c z:=by
 simp only[crE,mul_re,mul_im,conj_re,conj_im,I_re,I_im];ring
lemma raP1 {a o z:ℂ} {ε:ℝ} (hε:0≤ε)
  (hz:z∈segment ℝ (a+(ε:ℂ)*(a-o)) a):
  ∃t:ℝ,0≤ t∧t≤ε∧z=a+(t:ℂ)*(a-o):=by
 obtain ⟨s,k0,bf,rfl⟩:=seP hz
 refine ⟨(1-s)*ε,by nlinarith,by nlinarith,?_⟩
 push_cast;ring
lemma raP2 {a o z:ℂ} {ε:ℝ} (hε:0≤ε)
  (hz:z∈segment ℝ a (a+(ε:ℂ)*(a-o))):
  ∃t:ℝ,0≤ t∧t≤ε∧z=a+(t:ℂ)*(a-o):=by
 obtain ⟨s,k0,bf,rfl⟩:=seP hz
 refine ⟨s*ε,by nlinarith,by nlinarith,?_⟩
 push_cast;ring
lemma raCG {a o g c:ℂ} {t ε:ℝ} (b4:0≤ t) (dc:t≤ε):
  ccr c (a-g)+ε*(-|ccr c (a-o)|)≤ ccr c (a+(t:ℂ)*(a-o)-g):=by
 have e:ccr c (a+(t:ℂ)*(a-o)-g)=ccr c (a-g)+t*ccr c (a-o):=by
  simp only[crE,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im];ring
 rw[e]
 have h1:=Zh (ccr c (a-o))
 have h2:=Qj (ccr c (a-o))
 nlinarith
lemma crEZO {e B H:ℂ} (he:e≠0) (hB:ccr e B=0) (hH:ccr e H=0):
  ccr B H=0:=by
 have:=crL e B H
 rw[hB,hH,mul_zero,zero_mul,sub_zero] at this
 exact (Qk.1 this).resolve_left (normSq_pos.2 he).ne'
lemma crBC (b h p:ℂ):ccr (h-b) (p-b)=ccr (b-p) (h-p):=by
 simp only[crE,sub_re,sub_im];ring
lemma crSP (c b x g:ℂ) (s:ℝ):
  ccr c (b+(s:ℂ)*(x-b)-g)=(1-s)*ccr c (b-g)+s*ccr c (x-g):=by
 simp only[crE,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im];ring
set_option maxHeartbeats 1000000 in
theorem paC (Y:Finset ℂ) {a1 a2 b b' h o:ℂ} {P' Q' L1' L2':List ℂ}
  (ag:∀z∈a1 :: P',z∈Y) (dv:(a1 :: P').getLast (by simp)=a2)
  (ic:∀z∈b :: Q',z∈Y) (fu:(b :: Q').getLast (by simp)=b')
  (mf:Disjoint (polyline (a1 :: P')) (polyline (b :: Q')))
  (dx:∀z∈(a2 :: L1') ++ (h :: L2'),z∈Y)
  (n9:((a2 :: L1') ++ (h :: L2')).Nodup)
  (cg:(a2 :: L1').getLast (by simp)=b) (dw:(h :: L2').getLast (by simp)=a1)
  (kt:((a2 :: L1') ++ (h :: L2')).IsChain
   (λ g g'↦ (∀y∈Y,0≤ ccr (g'-g) (y-g))∧0< ccr (g'-g) (o-g)))
  (er:∀g∈(a2 :: L1') ++ (h :: L2'),g≠b→ g≠h→0< ccr (h-b) (g-b))
  {u1 u2 w':ℂ} (oo:∀y∈Y,y≠a1→(conj u1*(y-a1)).re<0)
  (om:∀y∈Y,y≠a2→(conj u2*(y-a2)).re<0)
  (gf:∀y∈Y,y≠b'→(conj w'*(y-b')).re<0)
  (ho:o∈openSegment ℝ a1 a2) (wp:b'∉(a2 :: L1') ++ (h :: L2')):False:=by
 classical
 set A:=(a2 :: L1') ++ (h :: L2') with hA
 have cb:b∈A:=by
  rw[hA,←cg];exact ZP _ (List.getLast_mem _)
 have hhA:h∈A:=Zs _ (by simp)
 have ww:a1∈A:=by
  rw[hA,←dw];exact Zs _ (List.getLast_mem _)
 have np:a2∈A:=by simp [hA]
 have hbY:=dx b cb
 have hhY:=dx h hhA
 have wv:a1∈polyline (a1 :: P'):=heM _ _
 have wt:a2∈polyline (a1 :: P'):=dv ▸ geLMP _ _
 have pv:b∈polyline (b :: Q'):=heM _ _
 have wn:b'∈polyline (b :: Q'):=fu ▸ geLMP _ _
 have b89:b≠a1:=fun e=>mf.ne_of_mem wv pv e.symm
 have b88:b≠a2:=fun e=>mf.ne_of_mem wt pv e.symm
 have ar:=Wq.1 n9
 have hbL:b∉h :: L2':=fun hb=>ar.2.2 b (by rw [←cg];exact List.getLast_mem _) b hb rfl
 have ve:h∉a2 :: L1':=fun hh=>ar.2.2 h hh h (by simp) rfl
 have b94:a2≠h:=fun e=>ve (e ▸ by simp)
 have gs:(∀y∈Y,0≤ ccr (h-b) (y-b))∧0< ccr (h-b) (o-b):=by
  have hl:(a2 :: L1').getLast?=some b:=by
   rw[List.getLast?_eq_some_getLast (by simp),cg]
  exact (List.isChain_append.1 kt).2.2 b (by simp [hl]) h (by simp)
 set κ:=ccr (h-b) (o-b) with hκ
 have jj:0<κ:=gs.2
 have ca:b≠h:=by rintro rfl;rw [hκ,sub_self] at jj;simp [crE] at jj
 set supp:ℂ→ℂ→ Prop:=
  λ g g'↦ (∀y∈Y,0≤ ccr (g'-g) (y-g))∧0< ccr (g'-g) (o-g) with d9
 have k4:(a2 :: L1').IsChain supp:=(List.isChain_append.1 kt).1
 have kv:(h :: L2').IsChain supp:=(List.isChain_append.1 kt).2.1
 obtain ⟨α,β,hα,hβ,t5,ke⟩:=ho
 have iq:o=(α:ℂ)*a1+(β:ℂ)*a2:=by rw [←ke,Complex.real_smul,Complex.real_smul]
 have ef:(α:ℂ)+β=1:=by exact_mod_cast t5
 have ct:a1≠a2:=fun e =>
  ar.2.2 a2 (by simp) a1 (by rw [←dw];exact List.getLast_mem _) e.symm
 have b04:0<(conj u1*(a1-o)).re:=by
  have e:a1-o=(β:ℂ)*(a1-a2):=by rw [iq];linear_combination -a1*ef
  have:=oo a2 (dx a2 np) ct.symm
  rw[e]
  have e2:(conj u1*((β:ℂ)*(a1-a2))).re=-β*(conj u1*(a2-a1)).re:=by
   simp only[mul_re,mul_im,ofReal_re,ofReal_im,conj_re,conj_im,sub_re,sub_im];ring
  rw[e2];nlinarith
 have b03:0<(conj u2*(a2-o)).re:=by
  have e:a2-o=(α:ℂ)*(a2-a1):=by rw [iq];linear_combination -a2*ef
  have:=om a1 (dx a1 ww) ct
  rw[e]
  have e2:(conj u2*((α:ℂ)*(a2-a1))).re=-α*(conj u2*(a1-a2)).re:=by
   simp only[mul_re,mul_im,ofReal_re,ofReal_im,conj_re,conj_im,sub_re,sub_im];ring
  rw[e2];nlinarith
 obtain ⟨ε,hε,c1,c2,c3⟩:∃ε:ℝ,0<ε ∧
   (∀g∈A,(conj w'*(g-b')).re+ε*(conj w'*(g-o)).re<0) ∧
   0< ccr (h-b) (a2-b)+ε*(-|ccr (h-b) (a2-o)|) ∧
   (a1≠h→0< ccr (h-b) (a1-b)+ε*(-|ccr (h-b) (a1-o)|)):=by
  have e1:∀ᶠ ε in nhds (0:ℝ),
    ∀g∈A.toFinset,0< -(conj w'*(g-b')).re+ε*(-(conj w'*(g-o)).re):=by
   refine (Qb _).2 λ g hg↦ evLP ?_
   have ko:=List.mem_toFinset.1 hg
   have:=gf g (dx g ko) (λ e↦ wp (e ▸ ko))
   linarith
  have e2:=evLP (d:=-|ccr (h-b) (a2-o)|)
   (er a2 np b88.symm b94)
  have e3:∀ᶠ ε in nhds (0:ℝ),a1≠h→0< ccr (h-b) (a1-b)+ε*(-|ccr (h-b) (a1-o)|):=by
   by_cases x7:a1=h
   ·exact Qc λ _ h'↦ absurd x7 h'
   ·exact (evLP (er a1 ww b89.symm x7)).mono λ _ hx _↦ hx
  have u9:=(e1.and (e2.and e3)).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))
  obtain ⟨ε,⟨h1,h2,h3⟩,hε⟩:=(u9.and self_mem_nhdsWithin).exists
  refine ⟨ε,hε,λ g hg↦ ?_,h2,h3⟩
  have:=h1 g (List.mem_toFinset.2 hg)
  linarith
 set dil:ℂ→ℂ:=fun z=> z+(ε:ℂ)*(z-o) with cp
 set R:List ℂ:=L2'.map dil ++ (a1 :: P') ++ (a2 :: L1').map dil with hR
 have xi:R≠[]:=by simp [hR]
 have ob:(dil b :: dil h :: R).getLast (by simp)=dil b:=by
  rw[List.getLast_cons (by simp),List.getLast_cons xi]
  simp only[hR]
  rw[List.getLast_append_of_ne_nil _ (by simp),List.getLast_map (by simp),cg]
 set Rel0:ℂ→ℂ→ Prop:=fun x y =>
  (∃g g',supp g g'∧((g∈a2 :: L1'∧g'∈a2 :: L1')∨(g∈h :: L2'∧g'∈h :: L2')) ∧
   x=dil g∧y=dil g')∨(x=dil a1∧y=a1) ∨
  (segment ℝ x y⊆polyline (a1 :: P')∧x∈Y∧y∈Y)∨(x=a2∧y=dil a2) with e57
 have hcR:(dil h :: R).IsChain Rel0:=by
  have dy:((h :: L2').map dil).IsChain Rel0:=by
   rw[List.isChain_map]
   exact (isCAM kv).imp λ x y a7 ↦
    Or.inl ⟨x,y,a7.1,Or.inr ⟨a7.2.1,a7.2.2⟩,rfl,rfl⟩
  have ii:((a2 :: L1').map dil).IsChain Rel0:=by
   rw[List.isChain_map]
   exact (isCAM k4).imp λ x y a7 ↦
    Or.inl ⟨x,y,a7.1,Or.inl ⟨a7.2.1,a7.2.2⟩,rfl,rfl⟩
  have fv:(a1 :: P').IsChain Rel0:=
   (isCAM (isCSS a1 P')).imp λ x y a7 ↦
    Or.inr (Or.inr (Or.inl ⟨a7.1,ag x a7.2.1,ag y a7.2.2⟩))
  have uw:((h :: L2').map dil).getLast?=some (dil a1):=by
   rw[List.getLast?_map,List.getLast?_eq_some_getLast (by simp),dw];rfl
  have hlP:(((h :: L2').map dil) ++ (a1 :: P')).getLast?=some a2:=by
   rw[List.getLast?_append_of_ne_nil _ (by simp),List.getLast?_eq_some_getLast (by simp),dv]
  show (((h :: L2').map dil ++ (a1 :: P')) ++ (a2 :: L1').map dil).IsChain Rel0
  rw[List.isChain_append,List.isChain_append]
  refine ⟨⟨dy,fv,?_⟩,ii,?_⟩
  ·intro x hx y hy
   rw[uw,QF] at hx
   simp only[List.head?_cons,QF] at hy
   exact Or.inr (Or.inl ⟨hx.symm,hy.symm⟩)
  ·intro x hx y hy
   rw[hlP,QF] at hx
   simp only[List.map_cons,List.head?_cons,QF] at hy
   exact Or.inr (Or.inr (Or.inr ⟨hx.symm,hy.symm⟩))
 have ol:∀v∈dil b :: dil h :: R,(∃g∈A,v=dil g)∨v∈a1 :: P':=by
  intro v hv
  simp only[hR,List.mem_cons,List.mem_append,List.mem_map] at hv
  rcases hv with rfl | rfl | ((⟨g,hg,rfl⟩ | rfl | hv) | ⟨g,hg,rfl⟩)
  ·exact Or.inl ⟨b,cb,rfl⟩
  ·exact Or.inl ⟨h,hhA,rfl⟩
  ·exact Or.inl ⟨g,by simp [hA,hg],rfl⟩
  ·exact Or.inr (by simp)
  ·exact Or.inr (QQ _ hv)
  ·refine Or.inl ⟨g,?_,rfl⟩
   rcases hg with rfl | hg
   ·exact np
   ·simp [hA,hg]
 set ms:=(dil b+dil h)/2 with hms
 have xq:∀g g':ℂ,ccr (g'-g) (ms-g)=(1+ε)*(ccr (g'-g) (b-g) +
   ccr (g'-g) (h-g))/2-ε*ccr (g'-g) (o-g):=by
  intro g g'
  simp only[hms,cp,crE,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,
   ofReal_im,div_ofNat_re,div_ofNat_im]
  ring
 have ml:ccr (h-b) (ms-b)=-ε*κ:=by
  rw[xq,hκ];simp only [crE,sub_re,sub_im];ring
 have zb:ccr (h-o) (b-o)=-κ:=by
  rw[hκ];simp only [crE,sub_re,sub_im];ring
 have hF3:ccr (h-o) (ms-o)=-((1+ε)*κ/2):=by
  have e:κ=-ccr (h-o) (b-o):=by linarith [zb]
  rw[e]
  simp only[hms,cp,crE,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,
   ofReal_im,div_ofNat_re,div_ofNat_im]
  ring
 have hA3:ms∉polyline (dil h :: R):=by
  intro hm
  rcases mePOC _ _ hcR ms hm with ⟨md,-⟩ | ⟨x,y,a7,hz⟩
  ·exact xi md
  rcases a7 with ⟨g,g',hs,hpart,hx,hy⟩ | ⟨hx,hy⟩ | ⟨b7,-,-⟩ | ⟨hx,hy⟩ <;>
   try rw [hx,hy] at hz
  ·
   have e1:=crDS hz
   rw[xq] at e1
   have hB:=hs.1 b hbY
   have hH:=hs.1 h hhY
   have h9:ccr (g'-g) (b-g)=0:=by nlinarith
   have hH0:ccr (g'-g) (h-g)=0:=by nlinarith
   have hgg:g'-g≠0:=by
    intro e;have:=hs.2;rw [e] at this;simp [crE] at this
   have ko:g∈A∧g'∈A:=by
    rcases hpart with ⟨h1,h2⟩ | ⟨h1,h2⟩
    ·exact ⟨ZP _ h1,ZP _ h2⟩
    ·exact ⟨Zs _ h1,Zs _ h2⟩
   have key:∀p∈A,p≠b→ p≠h→ ccr (g'-g) (b-p)=0 →
     ccr (g'-g) (h-p)=0→ False:=by
    intro p hp ez hph h1 h2
    have:=er p hp ez hph
    rw[crBC,crEZO hgg h1 h2] at this
    exact Q4 _ this
   by_cases hg:g=b∨g=h
   ·by_cases fk:g'=b∨g'=h
    ·have a5:g≠g':=fun e=>hgg (by rw [e,sub_self])
     rcases hg with rfl | rfl<;>rcases fk with rfl | rfl
     ·exact a5 rfl
     ·rcases hpart with ⟨-,h2⟩ | ⟨h1,-⟩
      ·exact ve h2
      ·exact hbL h1
     ·rcases hpart with ⟨h1,-⟩ | ⟨-,h2⟩
      ·exact ve h1
      ·exact hbL h2
     ·exact a5 rfl
    ·push_neg at fk
     refine key g' ko.2 fk.1 fk.2 ?_ ?_
     ·rw [crSB _ _ g,h9];simp only [crE,sub_re,sub_im];ring
     ·rw [crSB _ _ g,hH0];simp only [crE,sub_re,sub_im];ring
   ·push_neg at hg
    exact key g ko.1 hg.1 hg.2 h9 hH0
  ·
   obtain ⟨t,b4,dc,pa⟩:=raP1 hε.le hz
   by_cases x7:a1=h
   ·have:ccr (h-o) (ms-o)=0:=by
     rw[pa,x7]
     simp only[crE,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im]
     ring
    rw[this] at hF3
    nlinarith
   ·have h1:=raCG (c:=h-b) (g:=b) (o:=o) b4 dc (a:=a1)
    have h2:=c3 x7
    rw[←pa,ml] at h1
    nlinarith
  ·
   have:=poCN gs.1 a1 P' ag ms (b7 hz)
   rw[ml] at this
   nlinarith
  ·
   obtain ⟨t,b4,dc,pa⟩:=raP2 hε.le hz
   have:=raCG (c:=h-b) (g:=b) (o:=o) b4 dc (a:=a2)
   rw[←pa,ml] at this
   nlinarith
 have ku:∀z∈polyline (dil b :: dil h :: R),
   (∃g g',supp g g'∧ccr (g'-g) (z-g)=-ε*ccr (g'-g) (o-g)) ∨
   (∃t:ℝ,0≤ t∧t≤ε∧z=a1+(t:ℂ)*(a1-o))∨z∈polyline (a1 :: P') ∨
   (∃t:ℝ,0≤ t∧t≤ε∧z=a2+(t:ℂ)*(a2-o)):=by
  intro z hz
  rcases hz with hz | hz
  ·exact Or.inl ⟨b,h,gs,crDS hz⟩
  rcases mePOC _ _ hcR z hz with ⟨md,-⟩ | ⟨x,y,a7,hz⟩
  ·exact absurd md xi
  rcases a7 with ⟨g,g',hs,-,hx,hy⟩ | ⟨hx,hy⟩ | ⟨b7,-,-⟩ | ⟨hx,hy⟩
  ·rw [hx,hy] at hz;exact Or.inl ⟨g,g',hs,crDS hz⟩
  ·rw [hx,hy] at hz;exact Or.inr (Or.inl (raP1 hε.le hz))
  ·exact Or.inr (Or.inr (Or.inl (b7 hz)))
  ·rw [hx,hy] at hz;exact Or.inr (Or.inr (Or.inr (raP2 hε.le hz)))
 have nk:∀c:ℂ,ccr c (b-b)=0:=fun c=>by simp [crE]
 have bz:dil h-dil b=((1+ε:ℝ):ℂ)*(h-b):=by
  simp only[cp];push_cast;ring
 have hd3:dil b≠dil h:=by
  intro e
  have h0:dil h-dil b=0:=by rw [e,sub_self]
  rw[bz] at h0
  rcases Qk.1 h0 with h0 | h0
  ·norm_cast at h0;linarith
  ·exact ca (Qh.1 h0).symm
 have vw:∀x,ccr (dil h-dil b) (x-dil b)=(1+ε)*(ccr (h-b) (x-b)+ε*κ):=by
  intro x
  rw[hκ]
  simp only[cp,crE,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im]
  ring
 have ud:0< normSq (dil h-dil b):=normSq_pos.2 (Z3.2 hd3.symm)
 obtain ⟨r,hr,yg⟩:=wiSJ hd3 R hA3
 set N:=‖b-ms‖ with hN
 have qf:0≤ N:=normNN _
 set τ:ℝ:=min (1/2) (r/(2*(N+1))) with hτ
 have fz:0<τ:=Z6 (by norm_num) (by positivity)
 have hτ1:τ≤1/2:=QA _ _
 have yw:τ*N< r:=by
  have h1:τ≤ r/(2*(N+1)):=Qz _ _
  rw[leDiv (by positivity)] at h1
  nlinarith
 obtain ⟨xin,hxin⟩:∃x:ℂ,x=ms+(τ:ℂ)*(b-ms):=⟨_,rfl⟩
 obtain ⟨xout,hxout⟩:∃x:ℂ,x=ms+((-τ:ℝ):ℂ)*(b-ms):=⟨_,rfl⟩
 have mr:∀c g,ccr c (xin-g)=(1-τ)*ccr c (ms-g)+τ*ccr c (b-g):=by
  intro c g;rw [hxin,crSP]
 have a95:∀c g,ccr c (xout-g)=(1- -τ)*ccr c (ms-g)+-τ*ccr c (b-g):=by
  intro c g;rw [hxout,crSP]
 have zr:ccr (h-b) (xin-b)=-((1-τ)*ε*κ):=by
  rw[mr,ml,nk];ring
 have zo:ccr (h-b) (xout-b)=-((1+τ)*ε*κ):=by
  rw[a95,ml,nk];ring
 have b67:dist xin ms< r:=by
  rw[distN,hxin,add_sub_cancel_left,norm_mul,Complex.norm_real,
   Qu fz.le]
  exact yw
 have b70:dist xout ms< r:=by
  rw[distN,hxout,add_sub_cancel_left,norm_mul,Complex.norm_real,norm_neg,
   Qu fz.le]
  exact yw
 have hi5:0<(wc (dil b) (dil h) xin).im:=by
  rw[wcIE,vw,zr]
  apply Q8 _ ud
  rw[show (1+ε)*(-((1-τ)*ε*κ)+ε*κ)=(1+ε)*(τ*ε*κ) by ring]
  positivity
 have hi6:(wc (dil b) (dil h) xout).im<0:=by
  rw[wcIE,vw,zo]
  apply QX _ ud
  rw[show (1+ε)*(-((1+τ)*ε*κ)+ε*κ)=-((1+ε)*(τ*ε*κ)) by ring]
  have:0<(1+ε)*(τ*ε*κ):=by positivity
  linarith
 have a5:=yg xin xout b67 b70 hi5 hi6
 have hWo:wiS xout (dil b :: dil h :: R)=0:=by
  refine wiSEZ (ω:=I*(h-b)) _ _ ob λ v hv↦ ?_
  rw[reCI]
  have e:ccr (h-b) (v-xout)=ccr (h-b) (v-b)-ccr (h-b) (xout-b):=by
   simp only[crE,sub_re,sub_im];ring
  rw[e,zo]
  have b6:0<(1+τ)*ε*κ:=by positivity
  rcases ol v hv with ⟨g,hg,rfl⟩ | hv
  ·have hG:=gs.1 g (dx g hg)
   have e2:ccr (h-b) (dil g-b)=(1+ε)*ccr (h-b) (g-b)-ε*κ:=by
    rw[hκ]
    simp only[cp,crE,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,
     ofReal_im]
    ring
   rw[e2]
   have:0≤(1+ε)*ccr (h-b) (g-b):=by positivity
   have:0<τ*ε*κ:=by positivity
   nlinarith
  ·have:=gs.1 v (ag v hv)
   linarith
 have yn:wiS b' (dil b :: dil h :: R)=0:=by
  refine wiSEZ (ω:=-w') _ _ ob λ v hv↦ ?_
  rw[reCN]
  rcases ol v hv with ⟨g,hg,rfl⟩ | hv
  ·have e:=reD w' b' o g ε
   have:=c1 g hg
   simp only[cp]
   linarith
  ·have b00:v≠b':=fun e=>mf.ne_of_mem (mePOM _ _ _ hv) wn e
   have:=gf v (ag v hv) b00
   linarith
 have ii:∀z∈segment ℝ b xin,z∉polyline (dil b :: dil h :: R):=by
  intro z hz qy
  obtain ⟨s,k0,bf,oe⟩:=seP hz
  have og:∀c g,ccr c (z-g)=(1-s)*ccr c (b-g)+s*ccr c (xin-g):=by
   intro c g;rw [oe,crSP]
  have rb:ccr (h-b) (z-b)=-(s*((1-τ)*ε*κ)):=by
   rw[og,zr,nk];ring
  have d6:ccr (h-b) (z-b)≤0:=by
   rw[rb]
   have:0<(1-τ)*ε*κ:=by
    have:0<1-τ:=by linarith
    positivity
   nlinarith
  rcases ku z qy with ⟨g,g',hs,he⟩ | ⟨t,b4,dc,q4⟩ | q5 | ⟨t,b4,dc,q4⟩
  ·have hB:=hs.1 b hbY
   have hH:=hs.1 h hhY
   have hK:=hs.2
   rw[og,mr,xq] at he
   set B:=ccr (g'-g) (b-g)
   set H:=ccr (g'-g) (h-g)
   set K:=ccr (g'-g) (o-g)
   have h1:0≤(1-s)*B:=Qd (by linarith) hB
   have h2:0≤ s*(1-τ)*(1+ε)*(B+H):=by
    have:0≤1-τ:=by linarith
    positivity
   have h3:0≤ s*τ*B:=by positivity
   have h4:0<(1-s*(1-τ))*(ε*K):=by
    have:s*(1-τ)≤1*(1-τ):=mulLeR bf (by linarith)
    have:0<1-s*(1-τ):=by linarith
    positivity
   nlinarith
  ·by_cases x7:a1=h
   ·have e0:ccr (h-o) (z-o)=0:=by
     rw[q4,x7]
     simp only[crE,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im]
     ring
    rw[og,mr,hF3,zb] at e0
    have q1:0≤(1-s)*(1-τ)*κ:=
     Qd (Qd (by linarith) (by linarith)) jj.le
    have q2:0≤ s*(1-τ)*(1+ε)*κ:=
     Qd (Qd (Qd k0 (by linarith)) (by linarith)) jj.le
    have q3:0<τ*κ:=mulPos fz jj
    nlinarith
   ·have h1:=raCG (c:=h-b) (g:=b) (o:=o) b4 dc (a:=a1)
    have h2:=c3 x7
    rw[←q4] at h1
    linarith
  ·have bq:=poCN gs.1 a1 P' ag z q5
   have b25:s=0:=by
    have:0<(1-τ)*ε*κ:=by
     have:0<1-τ:=by linarith
     positivity
    rw[rb] at bq
    nlinarith
   rw[oe,b25] at q5
   simp only[ofReal_zero,zero_mul,add_zero] at q5
   exact mf.ne_of_mem q5 pv rfl
  ·have h1:=raCG (c:=h-b) (g:=b) (o:=o) b4 dc (a:=a2)
   rw[←q4] at h1
   linarith
 have dy:∀z∈polyline (b :: Q'),z∉polyline (dil b :: dil h :: R):=by
  intro z jl qy
  have q5:z∉polyline (a1 :: P'):=fun q5=>mf.ne_of_mem q5 jl rfl
  have hr1:∀(a u:ℂ),a∈polyline (a1 :: P')→(∀y∈Y,y≠a→(conj u*(y-a)).re<0) →
    0<(conj u*(a-o)).re→∀t:ℝ,0≤ t→ z=a+(t:ℂ)*(a-o)→ False:=by
   intro a u haP hu huo t b4 q4
   have hY:∀y∈Y,(conj u*(y-a)).re≤0:=by
    intro y hy
    by_cases v4:y=a
    ·simp [v4]
    ·exact (hu y hy v4).le
   have:=poRN hY b Q' ic z jl
   have e:(conj u*(z-a)).re=t*(conj u*(a-o)).re:=by
    rw[q4]
    simp only[add_re,sub_re,mul_re,mul_im,ofReal_re,ofReal_im,conj_re,conj_im,
     add_im,sub_im]
    ring
   rw[e] at this
   have ht:t=0:=by nlinarith
   rw[q4,ht] at q5
   simp only[ofReal_zero,zero_mul,add_zero] at q5
   exact q5 haP
  rcases ku z qy with ⟨g,g',hs,he⟩ | ⟨t,b4,-,q4⟩ | hzP' | ⟨t,b4,-,q4⟩
  ·have:=poCN hs.1 b Q' ic z jl
   have:0<ε*ccr (g'-g) (o-g):=mulPos hε hs.2
   linarith
  ·exact hr1 a1 u1 wv oo b04 t b4 q4
  ·exact q5 hzP'
  ·exact hr1 a2 u2 wt om b03 t b4 q4
 have hW1:=wiSEO (convex_segment b xin).isPreconnected _ _ ob ii
  (Zv ℝ b xin) (ZE ℝ b xin)
 have hW2:=wiSEO (isPP b Q') _ _ ob dy pv wn
 exact a5 (by rw [←hW1,hW2,yn,hWo])
end
end Crux
section Arc
open scoped Real ComplexConjugate
open Complex Set Metric
noncomputable section
abbrev IsHV (Y:Finset ℂ) (z:ℂ):Prop:=z∈extremePoints ℝ (convexHull ℝ (Y:Set ℂ))
lemma IsHV.mem {Y:Finset ℂ} {z:ℂ} (h:IsHV Y z):z∈Y:=by
 have:=extremePoints_convexHull_subset h
 exact_mod_cast this
lemma clAC (f:ℂ →L[ℝ] ℝ) (z:ℂ):f z=z.re*f 1+z.im*f I:=by
 have e:z=z.re•(1:ℂ)+z.im•I:=by
  apply Complex.ext<;>simp
 conv_lhs=>rw [e]
 rw[map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
lemma exOE {Y:Finset ℂ} {v:ℂ} (hv:IsHV Y v):
  ∃u:ℂ,∀y∈Y,y≠v→(conj u*(y-v)).re<0:=by
 set t:=convexHull ℝ ((Y:Set ℂ) \ {v})
 have rz:v∉t:=by
  intro h
  have h1:v∈extremePoints ℝ t:=
   inter_extremePoints_subset_extremePoints_of_subset
    (convexHull_mono diff_subset) ⟨h,hv⟩
  exact (extremePoints_convexHull_subset h1).2 rfl
 obtain ⟨f,u,vi,hb⟩:=ZY (convex_convexHull ℝ _)
  ((Y.finite_toSet.diff).isCompact_convexHull ℝ |>.isClosed) rz
 refine ⟨-⟨f 1,f I⟩,λ y hy hyv↦ ?_⟩
 have:=hb y (subset_convexHull ℝ _ ⟨hy,hyv⟩)
 rw[clAC] at this vi
 simp only[mul_re,conj_re,conj_im,neg_re,neg_im,sub_re,sub_im]
 nlinarith
lemma exECN {Y:Finset ℂ} {c g y:ℂ} (hy:y∈Y) (b8:ccr c (y-g)<0):
  ∃v∈Y,IsHV Y v∧ccr c (v-g)<0:=by
 by_contra b5
 push_neg at b5
 set K:={z:ℂ | 0≤ ccr c (z-g)} with jh
 have hKc:IsClosed K:=by
  have:Continuous (λ z:ℂ↦ ccr c (z-g)):=by
   simp only[crE];fun_prop
  exact isClosed_le Qm this
 have hKv:Convex ℝ K:=by
  intro x hx z hz a b ha hb a6
  obtain rfl:b=1-a:=by linarith
  simp only[jh,mem_setOf_eq,crE,add_re,add_im,sub_re,sub_im,smul_re,smul_im,
   smul_eq_mul] at hx hz ⊢
  have h1:=Qd ha hx
  have h2:=Qd hb hz
  nlinarith
 have b7:extremePoints ℝ (convexHull ℝ (Y:Set ℂ))⊆K:=fun v hv =>
  b5 v (IsHV.mem hv) hv
 have b83:IsCompact (convexHull ℝ (Y:Set ℂ)):=Y.finite_toSet.isCompact_convexHull ℝ
 have dq:=closure_convexHull_extremePoints b83 (convex_convexHull ℝ _)
 have o3:y∈convexHull ℝ (Y:Set ℂ):=subset_convexHull ℝ _ (by exact_mod_cast hy)
 rw[←dq] at o3
 have q6:y∈K:=(closure_minimal (convexHull_min b7 hKv) hKc) o3
 exact absurd q6 (not_le.2 b8)
lemma noEC {K:Set ℂ} (hK:Convex ℝ K) {x p q r:ℂ} (hp:p∈K) (hq:q∈K)
  (hr:r∈K) {a b c:ℝ} (ha:0< a) (hb:0< b) (hc:0≤ c) (ha3:a+b+c=1)
  (hx:x=(a:ℂ)*p+(b:ℂ)*q+(c:ℂ)*r) (ov:p≠x):
  x∉extremePoints ℝ K:=by
 intro el
 have f6:0< b+c:=by linarith
 have e75:(b:ℂ)+c≠0:=by exact_mod_cast f6.ne'
 set w:=((b/(b+c):ℝ):ℂ)*q+((c/(b+c):ℝ):ℂ)*r with hw
 have rv:w∈K:=by
  have:=hK hq hr (Qy hb.le f6.le) (Qy hc f6.le)
   (by field_simp)
  simpa only[hw,Complex.real_smul] using this
 have r0:x∈openSegment ℝ p w:=by
  refine ⟨a,b+c,ha,f6,by linarith,?_⟩
  rw[hx,Complex.real_smul,Complex.real_smul,hw]
  push_cast
  field_simp
  ring
 exact ov ((mem_extremePoints.1 el).2 p hp w rv r0).1
lemma cramer (e1 e2 w:ℂ):
  (ccr e1 e2:ℂ)*w=(ccr w e2:ℂ)*e1+(ccr e1 w:ℂ)*e2:=by
 apply Complex.ext<;>simp [crE]<;>ring
lemma crJ (e B H:ℂ):
  (ccr B H:ℂ)*e+(ccr H e:ℂ)*B+(ccr e B:ℂ)*H=0:=by
 apply Complex.ext<;>simp [crE]<;>ring
lemma suONB {Y:Finset ℂ} {o g g':ℂ} (ho:o∈convexHull ℝ (Y:Set ℂ))
  (hg:IsHV Y g) (fk:IsHV Y g') (av:0< ccr (g-o) (g'-o))
  (bp:∀v∈Y,IsHV Y v→¬(0< ccr (g-o) (v-o)∧0< ccr (v-o) (g'-o))):
  (∀y∈Y,0≤ ccr (g'-g) (y-g))∧0< ccr (g'-g) (o-g):=by
 have hK:=convex_convexHull ℝ (Y:Set ℂ)
 have hgK:=hg.1
 have b56:=fk.1
 have hκ:ccr (g'-g) (o-g)=ccr (g-o) (g'-o):=by
  simp only[crE,sub_re,sub_im];ring
 have b39:o≠g':=by rintro rfl;rw [sub_self] at av;simp [crE] at av
 have hog:o≠g:=by rintro rfl;rw [sub_self] at av;simp [crE] at av
 refine ⟨λ y hy↦ ?_,hκ ▸ av⟩
 by_contra b8
 push_neg at b8
 obtain ⟨v,ep,hv,e55⟩:=exECN hy b8
 have zw:=hv.1
 set c:=ccr (g-o) (g'-o) with hc
 set A:=ccr (v-o) (g'-o) with hA
 set B:=ccr (g-o) (v-o) with hB
 have c6:ccr (g'-g) (v-g)=c-A-B:=by
  rw[hc,hA,hB];simp only [crE,sub_re,sub_im];ring
 have n1:=cramer (g-o) (g'-o) (v-o)
 rw[←hc,←hA,←hB] at n1
 by_cases g6:A≤0
 ·have h9:0< B:=by linarith
  have key:(B:ℂ)*g'=((B-c+A:ℝ):ℂ)*o+(c:ℂ)*v+((-A:ℝ):ℂ)*g:=by
   push_cast;linear_combination -n1
  have mm:(B:ℂ)≠0:=by exact_mod_cast h9.ne'
  refine noEC hK ho zw hgK (a:=(B-c+A)/B) (b:=c/B) (c:=-A/B)
   (Q8 (by linarith) h9) (Q8 av h9) (Qy (by linarith) h9.le)
   (by field_simp;ring) ?_ ?_ fk
  ·calc g'=(B:ℂ)⁻¹*((B:ℂ)*g'):=by field_simp
    _=_:=by rw [key];push_cast;ring
  ·exact b39
 ·push_neg at g6
  by_cases h9:B≤0
  ·have key:(A:ℂ)*g=((A-c+B:ℝ):ℂ)*o+(c:ℂ)*v+((-B:ℝ):ℂ)*g':=by
    push_cast;linear_combination -n1
   have xv:(A:ℂ)≠0:=by exact_mod_cast g6.ne'
   refine noEC hK ho zw b56 (a:=(A-c+B)/A) (b:=c/A) (c:=-B/A)
    (Q8 (by linarith) g6) (Q8 av g6) (Qy (by linarith) g6.le)
    (by field_simp;ring) ?_ ?_ hg
   ·calc g=(A:ℂ)⁻¹*((A:ℂ)*g):=by field_simp
     _=_:=by rw [key];push_cast;ring
   ·exact hog
  ·push_neg at h9
   exact bp v ep hv ⟨h9,g6⟩
lemma eqOCE {Y:Finset ℂ} {o b h g:ℂ} (hb:IsHV Y b) (hh:IsHV Y h)
  (hg:IsHV Y g) (hκ:0< ccr (h-b) (o-b)) (hz:ccr (h-b) (g-b)=0):
  g=b∨g=h:=by
 by_contra a5
 push_neg at a5
 have hK:=convex_convexHull ℝ (Y:Set ℂ)
 set c:=ccr (b-o) (h-o) with hc
 have fn:c=ccr (h-b) (o-b):=by rw [hc];simp only [crE,sub_re,sub_im];ring
 have f2:0< c:=fn ▸ hκ
 set A:=ccr (g-o) (h-o) with hA
 set B:=ccr (b-o) (g-o) with hB
 have c6:c-A-B=0:=by
  rw[←hz,hc,hA,hB];simp only [crE,sub_re,sub_im];ring
 have n1:=cramer (b-o) (h-o) (g-o)
 rw[←hc,←hA,←hB] at n1
 by_cases g6:0< A
 ·by_cases h9:0< B
  ·have key:(c:ℂ)*g=(A:ℂ)*b+(B:ℂ)*h:=by
    have:(c:ℂ)-A-B=0:=by exact_mod_cast c6
    linear_combination n1+o*this
   have e74:(c:ℂ)≠0:=by exact_mod_cast f2.ne'
   refine noEC hK hb.1 hh.1 hh.1 (a:=A/c) (b:=B/c) (c:=0)
    (Q8 g6 f2) (Q8 h9 f2) le_rfl (by field_simp;linarith) ?_ a5.1.symm hg
   calc
    g=(c:ℂ)⁻¹*((c:ℂ)*g):=by field_simp
    _=_:=by rw [key];push_cast;ring
  ·push_neg at h9
   have ii:0< A-c:=by
    rcases h9.lt_or_eq with h1 | h1
    ·linarith
    ·exfalso
     have:(A:ℂ)*(b-g)=0:=by
      have e1:(c:ℂ)=A:=by exact_mod_cast (by linarith:c=A)
      have e2:(B:ℂ)=0:=by exact_mod_cast h1
      linear_combination -n1+(g-o)*e1-(h-o)*e2
     rcases Qk.1 this with h2 | h2
     ·exact g6.ne' (by exact_mod_cast h2)
     ·exact a5.1 (Qh.1 h2).symm
   have key:(A:ℂ)*b=(c:ℂ)*g+((-B:ℝ):ℂ)*h:=by
    have:(c:ℂ)-A-B=0:=by exact_mod_cast c6
    push_cast;linear_combination -n1-o*this
   refine noEC hK hg.1 hh.1 hh.1 (a:=c/A) (b:=-B/A) (c:=0)
    (Q8 f2 g6) (Q8 (by linarith) g6) le_rfl (by field_simp;linarith) ?_
    a5.1 hb
   have xv:(A:ℂ)≠0:=by exact_mod_cast g6.ne'
   calc
    b=(A:ℂ)⁻¹*((A:ℂ)*b):=by field_simp
    _=_:=by rw [key];push_cast;ring
 ·push_neg at g6
  have h9:0< B:=by linarith
  have hB1:0< B-c:=by
   rcases g6.lt_or_eq with h1 | h1
   ·linarith
   ·exfalso
    have:(B:ℂ)*(h-g)=0:=by
     have e1:(c:ℂ)=B:=by exact_mod_cast (by linarith:c=B)
     have e2:(A:ℂ)=0:=by exact_mod_cast h1
     linear_combination -n1+(g-o)*e1-(b-o)*e2
    rcases Qk.1 this with h2 | h2
    ·exact h9.ne' (by exact_mod_cast h2)
    ·exact a5.2 (Qh.1 h2).symm
  have key:(B:ℂ)*h=(c:ℂ)*g+((-A:ℝ):ℂ)*b:=by
   have:(c:ℂ)-A-B=0:=by exact_mod_cast c6
   push_cast;linear_combination -n1-o*this
  refine noEC hK hg.1 hb.1 hb.1 (a:=c/B) (b:=-A/B) (c:=0)
   (Q8 f2 h9) (Q8 (by linarith) h9) le_rfl (by field_simp;linarith) ?_
   a5.2 hh
  have mm:(B:ℂ)≠0:=by exact_mod_cast h9.ne'
  calc
   h=(B:ℂ)⁻¹*((B:ℂ)*h):=by field_simp
   _=_:=by rw [key];push_cast;ring
lemma isCG {α:Type*} (f:α→ℝ):∀l:List α,l.Pairwise (λ x y↦ f x< f y) →
  l.IsChain (λ x y↦ f x< f y∧∀v∈l,f v≤ f x∨f y≤ f v)
 | [],_=>List.isChain_nil
 | [a],_=>List.isChain_singleton a
 | x :: y :: l,hp=>by
  rw[List.isChain_cons_cons]
  have z0:=Xc.1 hp
  refine ⟨⟨z0.1 y (by simp),λ v hv↦ ?_⟩,?_⟩
  ·rcases List.mem_cons.1 hv with rfl | hv
   ·exact Or.inl le_rfl
   rcases List.mem_cons.1 hv with rfl | hv
   ·exact Or.inr le_rfl
   ·exact Or.inr (Xc.1 z0.2 |>.1 v hv).le
  ·refine (isCAM (isCG f (y :: l) z0.2)).imp λ a b a6↦ ⟨a6.1.1,?_⟩
   intro v hv
   rcases List.mem_cons.1 hv with rfl | hv
   ·exact Or.inl (z0.1 a a6.2.1).le
   ·exact a6.1.2 v hv
lemma coP2 {e B H W:ℂ} (hB:0< ccr e B) (hH:0< ccr e H) (hBH:0< ccr B H)
  (h1:0< ccr B W) (h2:0< ccr W H):0< ccr e W:=by
 have key:ccr B H*ccr e W=ccr W H*ccr e B+ccr B W*ccr e H:=by
  simp only[crE];ring
 have:0< ccr B H*ccr e W:=by rw [key];positivity
 exact QZ this hBH.le
lemma phLI {e B H:ℂ} (hB:0< ccr e B) (hH:0< ccr e H):
  -(conj e*B).re/ccr e B< -(conj e*H).re/ccr e H↔0< ccr B H:=by
 rw[div_lt_div_iff₀ hB hH]
 have hl:=crL e B H
 have he:0< normSq e:=by
  rw[normSq_pos];rintro rfl;simp [crE] at hB
 constructor
 ·intro c7
  have:0< normSq e*ccr B H:=by rw [hl];linarith
  exact QZ this he.le
 ·intro h
  have:0< normSq e*ccr B H:=mulPos he h
  rw[hl] at this
  linarith
lemma eqOSR {Y:Finset ℂ} {o e x y:ℂ} (gn:o∈convexHull ℝ (Y:Set ℂ))
  (el:IsHV Y x) (rf:IsHV Y y) (hs:0< ccr e (x-o)) (ht:0< ccr e (y-o))
  (h0:ccr (x-o) (y-o)=0):x=y:=by
 have hox:o≠x:=by rintro rfl;rw [sub_self] at hs;simp [crE] at hs
 have hoy:o≠y:=by rintro rfl;rw [sub_self] at ht;simp [crE] at ht
 set s:=ccr e (x-o)
 set t:=ccr e (y-o)
 have hj:=crJ e (x-o) (y-o)
 rw[h0] at hj
 have g0:(t:ℂ)*(x-o)=(s:ℂ)*(y-o):=by
  have:ccr (y-o) e=-t:=by rw [crS]
  rw[this] at hj;push_cast at hj;linear_combination -hj
 have hK:=convex_convexHull ℝ (Y:Set ℂ)
 rcases lt_trichotomy s t with dd | dd | dd
 ·exfalso
  refine noEC hK gn rf.1 rf.1 (a:=1-s/t) (b:=s/t) (c:=0)
   (by rw [Zz,ZJ ht];exact dd) (Q8 hs ht) le_rfl (by ring) ?_ hox el
  have q9:(t:ℂ)≠0:=by exact_mod_cast ht.ne'
  calc
   x=(t:ℂ)⁻¹*((t:ℂ)*(x-o))+o:=by field_simp;ring
   _=_:=by rw [g0];push_cast;field_simp;ring
 ·rw [dd] at g0
  have q9:(t:ℂ)≠0:=by exact_mod_cast ht.ne'
  have:=mul_left_cancel₀ q9 g0
  exact sub_left_injective this
 ·exfalso
  refine noEC hK gn el.1 el.1 (a:=1-t/s) (b:=t/s) (c:=0)
   (by rw [Zz,ZJ hs];exact dd) (Q8 ht hs) le_rfl (by ring) ?_ hoy rf
  have bg:(s:ℂ)≠0:=by exact_mod_cast hs.ne'
  calc
   y=(s:ℂ)⁻¹*((s:ℂ)*(y-o))+o:=by field_simp;ring
   _=_:=by rw [←g0];push_cast;field_simp;ring
theorem exA (Y:Finset ℂ) {a1 a2 b o:ℂ} (v1:IsHV Y a1) (x6:IsHV Y a2)
  (hb:IsHV Y b) (ho:o∈openSegment ℝ a1 a2) (n2:0< ccr (a2-o) (b-o)):
  ∃h:ℂ,∃L1' L2':List ℂ,
   (∀z∈(a2 :: L1') ++ (h :: L2'),z∈Y)∧((a2 :: L1') ++ (h :: L2')).Nodup ∧
   (a2 :: L1').getLast (by simp)=b∧(h :: L2').getLast (by simp)=a1 ∧
   ((a2 :: L1') ++ (h :: L2')).IsChain
    (λ g g'↦ (∀y∈Y,0≤ ccr (g'-g) (y-g))∧0< ccr (g'-g) (o-g)) ∧
   (∀g∈(a2 :: L1') ++ (h :: L2'),g≠b→ g≠h→0< ccr (h-b) (g-b)) ∧
   (∀g∈(a2 :: L1') ++ (h :: L2'),g=a1∨g=a2∨0< ccr (a2-o) (g-o)):=by
 classical
 have gn:o∈convexHull ℝ (Y:Set ℂ):=
  (convex_convexHull ℝ _).openSegment_subset v1.1 x6.1 ho
 obtain ⟨α,β,hα,hβ,t5,ke⟩:=ho
 have iq:o=(α:ℂ)*a1+(β:ℂ)*a2:=by
  rw[←ke,Complex.real_smul,Complex.real_smul]
 have ef:(α:ℂ)+β=1:=by exact_mod_cast t5
 set e:=a2-o with he
 have zc:(α:ℂ)*(a1-o)=-((β:ℂ)*e):=by
  rw[he,iq];linear_combination (-((α:ℂ)*a1+(β:ℂ)*a2))*ef
 have pp:∀z,α*ccr z (a1-o)=β*ccr e z:=by
  intro z
  rw[←crSR,zc]
  simp only[crE,neg_re,neg_im,mul_re,mul_im,ofReal_re,ofReal_im];ring
 have b65:ccr e (a1-o)=0:=by
  have:=pp e
  rw[cr_self'] at this
  have h0:α*ccr e (a1-o)=0:=by rw [this,mul_zero]
  exact (Qk.1 h0).resolve_left hα.ne'
 have b64:ccr e (a2-o)=0:=cr_self' e
 have ct:a1≠a2:=by
  rintro rfl
  have:e=0:=by
   have h1:(α:ℂ)*e=-((β:ℂ)*e):=zc
   have h2:((α:ℂ)+β)*e=0:=by linear_combination h1
   rwa [ef,one_mul] at h2
  rw[this] at n2;simp [crE] at n2
 set φ:ℂ→ℝ:=fun z=>-(conj e*(z-o)).re/ccr e (z-o) with hφ
 set V:=Y.filter (λ z↦ IsHV Y z∧0< ccr e (z-o)) with yo
 have hV:∀z,z∈V↔z∈Y∧IsHV Y z∧0< ccr e (z-o):=fun z=>by
  rw[yo,mem_filter]
 have hbV:b∈V:=(hV b).2 ⟨hb.mem,hb,n2⟩
 have ec:∀x∈V,∀y∈V,φ x<φ y↔0< ccr (x-o) (y-o):=fun x hx y hy =>
  phLI ((hV x).1 hx).2.2 ((hV y).1 hy).2.2
 have c9:∀x∈V,∀y∈V,ccr (x-o) (y-o)=0→ x=y:=fun x hx y hy h0 =>
  eqOSR gn ((hV x).1 hx).2.1 ((hV y).1 hy).2.1 ((hV x).1 hx).2.2
   ((hV y).1 hy).2.2 h0
 set l:=V.toList.mergeSort (λ x y↦ decide (φ x≤φ y)) with hl
 have k8:∀z,z∈l↔z∈V:=fun z=>by
  rw[(List.mergeSort_perm _ _).mem_iff,Finset.mem_toList]
 have uu:l.Nodup:=(List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList V)
 have nd:l.Pairwise (λ x y↦ φ x<φ y):=by
  have hp:=List.pairwise_mergeSort (le:=fun x y=>decide (φ x≤φ y))
   (λ a b c a6 f6↦ by simp only [Xf] at *;linarith)
   (λ a b↦ by simp only [Bool.or_eq_true,Xf];exact le_total _ _) V.toList
  refine (hp.and uu).imp_of_mem λ {x y} hx hy a7↦ ?_
  simp only[Xf] at a7
  rcases a7.1.lt_or_eq with h1 | h1
  ·exact h1
  ·exfalso
   have q7:=(k8 x).1 hx
   have o3:=(k8 y).1 hy
   apply a7.2
   apply c9 x q7 y o3
   have pf:=crL e (x-o) (y-o)
   have hφx:φ x=-(conj e*(x-o)).re/ccr e (x-o):=rfl
   have hφy:φ y=-(conj e*(y-o)).re/ccr e (y-o):=rfl
   rw[hφx,hφy,div_eq_div_iff ((hV x).1 q7).2.2.ne' ((hV y).1 o3).2.2.ne'] at h1
   have he0:0< normSq e:=by
    rw[normSq_pos];rintro h0;rw [h0] at n2;simp [crE] at n2
   have:normSq e*ccr (x-o) (y-o)=0:=by rw [pf];linarith
   exact (Qk.1 this).resolve_left he0.ne'
 have au:l≠[]:=fun h0=>by
  have:=(k8 b).2 hbV
  rw[h0] at this;simp at this
 set Rel:ℂ→ℂ→ Prop:=fun g g'=>IsHV Y g∧IsHV Y g'∧0< ccr (g-o) (g'-o) ∧
  ∀v∈Y,IsHV Y v→¬(0< ccr (g-o) (v-o)∧0< ccr (v-o) (g'-o)) with e78
 have ft:∀x∈V,0< ccr e (x-o):=fun x hx=>((hV x).1 hx).2.2
 have ma:∀x∈V,IsHV Y x:=fun x hx=>((hV x).1 hx).2.1
 have hc9:l.IsChain Rel:=by
  refine (isCAM (isCG φ l nd)).imp λ x y a7↦ ?_
  obtain ⟨⟨c7,fj⟩,hx,hy⟩:=a7
  have q7:=(k8 x).1 hx
  have o3:=(k8 y).1 hy
  have wa:=(ec x q7 y o3).1 c7
  refine ⟨ma x q7,ma y o3,wa,λ v ep hv ⟨h1,h2⟩↦ ?_⟩
  have be:v∈V:=(hV v).2 ⟨ep,hv,coP2 (ft x q7) (ft y o3) wa h1 h2⟩
  have:=fj v ((k8 v).2 be)
  have c1:=(ec x q7 v be).2 h1
  have c2:=(ec v be y o3).2 h2
  rcases this with h | h<;>linarith
 obtain ⟨hd,t,ix⟩:=X2 au
 have b60:Rel a2 hd:=by
  have hdl:hd∈l:=by rw [ix];simp
  have vy:=(k8 hd).1 hdl
  refine ⟨x6,ma hd vy,ft hd vy,λ v ep hv ⟨h1,h2⟩↦ ?_⟩
  have be:v∈V:=(hV v).2 ⟨ep,hv,h1⟩
  have js:=(k8 v).2 be
  rw[ix] at js
  rcases List.mem_cons.1 js with rfl | rz
  ·rw [cr_self'] at h2;exact Q4 _ h2
  ·have bg:=nd
   rw[ix] at bg
   have c1:=(Xc.1 bg).1 v rz
   have c2:=(ec v be hd vy).2 h2
   linarith
 have ty:∀z,0< ccr e (z-o)↔0< ccr (z-o) (a1-o):=by
  intro z
  have hz:=pp (z-o)
  constructor
  ·intro h
   have:0<α*ccr (z-o) (a1-o):=by rw [hz];positivity
   exact QZ this hα.le
  ·intro h
   have:0<β*ccr e (z-o):=by rw [←hz];positivity
   exact QZ this hβ.le
 have hl6:Rel (l.getLast au) a1:=by
  have b51:l.getLast au∈l:=List.getLast_mem au
  have nc:=(k8 _).1 b51
  refine ⟨ma _ nc,v1,(ty _).1 (ft _ nc),λ v ep hv ⟨h1,h2⟩↦ ?_⟩
  have be:v∈V:=(hV v).2 ⟨ep,hv,(ty v).2 h2⟩
  have js:=(k8 v).2 be
  have et:=List.dropLast_append_getLast au
  have bg:=nd
  rw[←et] at js bg
  rcases List.mem_append.1 js with ok | ok
  ·have c1:=(List.pairwise_append.1 bg).2.2 v ok (l.getLast au) (by simp)
   have c2:=(ec _ nc v be).2 h1
   linarith
  ·simp only [Zi] at ok
   rw[ok,cr_self'] at h1;exact Q4 _ h1
 have hcA:(a2 :: (l ++ [a1])).IsChain Rel:=by
  rw[←W0,List.isChain_append]
  refine ⟨?_,List.isChain_singleton _,?_⟩
  ·rw [List.isChain_cons]
   refine ⟨λ y hy↦ ?_,hc9⟩
   rw[ix] at hy
   simp only[List.head?_cons,QF] at hy
   exact hy ▸ b60
  ·intro x hx y hy
   rw[List.getLast?_eq_some_getLast (by simp),List.getLast_cons au,
    QF] at hx
   simp only[List.head?_cons,QF] at hy
   rw[←hx,←hy];exact hl6
 have nu:∀g∈a2 :: (l ++ [a1]),g=a1∨g=a2∨g∈V:=by
  intro g hg
  simp only[List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hg
  rcases hg with hg | hg | hg
  ·exact Or.inr (Or.inl hg)
  ·exact Or.inr (Or.inr ((k8 g).1 hg))
  ·exact Or.inl hg
 have hnA:(a2 :: (l ++ [a1])).Nodup:=by
  rw[List.nodup_cons,Wq]
  refine ⟨?_,uu,List.nodup_singleton _,?_⟩
  ·intro hm
   rcases List.mem_append.1 hm with hm | hm
   ·have:=ft a2 ((k8 a2).1 hm);rw [b64] at this;exact Q4 _ this
   ·simp only [Zi] at hm;exact ct hm.symm
  ·intro x hx y hy a7
   simp only[Zi] at hy
   rw[a7,hy] at hx
   have:=ft a1 ((k8 a1).1 hx);rw [b65] at this;exact Q4 _ this
 obtain ⟨s,t',dd⟩:=List.append_of_mem ((k8 b).2 hbV)
 have aq:t' ++ [a1]≠[]:=by simp
 obtain ⟨h,L2',dw⟩:=X2 aq
 have g6:(a2 :: (s ++ [b])) ++ (h :: L2')=a2 :: (l ++ [a1]):=by
  rw[←dw,dd];simp
 have ca:Rel b h:=by
  have:=hcA
  rw[←g6,List.isChain_append] at this
  refine this.2.2 b ?_ h (by simp)
  rw[←W0,List.getLast?_append_of_ne_nil _ (by simp)];simp
 have hs4:=suONB gn ca.1 ca.2.1 ca.2.2.1 ca.2.2.2
 refine ⟨h,s ++ [b],L2',?_,?_,?_,?_,?_,?_,?_⟩
 ·rw [g6]
  intro z hz
  rcases nu z hz with rfl | rfl | hz
  exacts [v1.mem,x6.mem,((hV z).1 hz).1]
 ·rw [g6];exact hnA
 ·simp
 ·have h1:(h :: L2').getLast?=some a1:=by rw [←dw];simp
  rw[List.getLast?_eq_some_getLast (by simp)] at h1
  exact Option.some_injective _ h1
 ·rw [g6]
  exact hcA.imp λ {g g'} hr↦ suONB gn hr.1 hr.2.1 hr.2.2.1 hr.2.2.2
 ·intro g hg hgb hgh
  rw[g6] at hg
  have hgH:IsHV Y g:=by
   rcases nu g hg with rfl | rfl | hg
   exacts [v1,x6,ma g hg]
  rcases (hs4.1 g hgH.mem).lt_or_eq with h1 | h1
  ·exact h1
  ·exfalso
   rcases eqOCE ca.1 ca.2.1 hgH hs4.2 h1.symm with h2 | h2
   exacts [hgb h2,hgh h2]
 ·rw [g6]
  intro g hg
  rcases nu g hg with rfl | rfl | hg
  exacts [Or.inl rfl,Or.inr (Or.inl rfl),Or.inr (Or.inr (ft g hg))]
lemma crC {a1 a2 o:ℂ} (ho:o∈openSegment ℝ a1 a2):ccr (a2-o) (a1-o)=0:=by
 obtain ⟨α,β,-,-,t5,ke⟩:=ho
 rw[←ke,Complex.real_smul,Complex.real_smul]
 have hb:β=1-α:=by linarith
 subst hb
 simp only[crE,sub_re,sub_im,add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im]
 ring
theorem unPM (Y:Finset ℂ) (c5:∀x∈Y,∀y∈Y,x≠y→1≤ dist x y)
  {a1 a2 b b' o:ℂ} (v1:IsHV Y a1) (x6:IsHV Y a2) (hb:IsHV Y b) (b91:IsHV Y b')
  (ho:o∈openSegment ℝ a1 a2)
  (n2:0< ccr (a2-o) (b-o)) (je:ccr (a2-o) (b'-o)<0)
  {P' Q':List ℂ} (ag:∀z∈a1 :: P',z∈Y) (dv:(a1 :: P').getLast (by simp)=a2)
  (ic:∀z∈b :: Q',z∈Y) (fu:(b :: Q').getLast (by simp)=b')
  (fv:(a1 :: P').IsChain (λ x y↦ dist x y=1))
  (xj:(b :: Q').IsChain (λ x y↦ dist x y=1))
  (ja:∀x∈a1 :: P',∀y∈b :: Q',x≠y):False:=by
 obtain ⟨h,L1',L2',dx,n9,cg,dw,kt,er,il⟩:=
  exA Y v1 x6 hb ho n2
 obtain ⟨u1,oo⟩:=exOE v1
 obtain ⟨u2,om⟩:=exOE x6
 obtain ⟨w',gf⟩:=exOE b91
 have b85:=crC ho
 refine paC Y ag dv ic fu ?_ dx n9 cg dw kt er oo om gf ho ?_
 ·have xk:P'≠[]:=by
   rintro rfl
   simp only[List.getLast_singleton] at dv
   subst dv
   rw[openSegment_same,Q6] at ho
   subst ho
   rw[sub_self] at n2;simp [crE] at n2
  have hQ':Q'≠[]:=by
   rintro rfl
   simp only[List.getLast_singleton] at fu
   subst fu
   linarith
  rw[Wp]
  intro z q5 jl
  rcases mePOC _ _ (isCAM fv) z q5 with
   ⟨hn,-⟩ | ⟨x,y,⟨a7,hx,hy⟩,g1⟩
  ·exact xk hn
  rcases mePOC _ _ (isCAM xj) z jl with
   ⟨hn,-⟩ | ⟨x',y',⟨p4,q7,o3⟩,o2⟩
  ·exact hQ' hn
  exact seID c5 (ag x hx) (ag y hy) (ic x' q7) (ic y' o3) a7 p4
   (ja x hx x' q7) (ja x hx y' o3) (ja y hy x' q7) (ja y hy y' o3) g1 o2
 ·intro hm
  rcases il b' hm with h1 | h1 | h1
  ·rw [h1,b85] at je;exact Q4 _ je
  ·rw [h1,cr_self'] at je;exact Q4 _ je
  ·linarith
end
end Arc
section ContactRelease
open scoped Real ComplexConjugate
open Complex Set Metric
noncomputable section
lemma not_extreme_comb' {K:Set ℂ} (hK:Convex ℝ K) {x p q r:ℂ} (hp:p∈K) (hq:q∈K)
  (hr:r∈K) {a b c:ℝ} (ha:0< a) (hb:0≤ b) (hc:0≤ c) (f6:0< b+c)
  (ha3:a+b+c=1) (hx:x=(a:ℂ)*p+(b:ℂ)*q+(c:ℂ)*r) (ov:p≠x):
  x∉extremePoints ℝ K:=by
 rcases hb.lt_or_eq with hb | hb
 ·exact noEC hK hp hq hr ha hb hc ha3 hx ov
 ·subst hb
  refine noEC hK hp hr hq ha (by linarith) le_rfl (by linarith) ?_ ov
  rw[hx];push_cast;ring
theorem exists_release_C (Y:Finset ℂ) (c5:∀x∈Y,∀y∈Y,x≠y→1≤ dist x y)
  (R:ℂ→ℂ→ Prop) (ib:∀x,R x x) (ce:∀x y,R x y→ R y x)
  (v2:∀x y z,R x y→ R y z→ R x z)
  (oy:∀x∈Y,∀y∈Y,R x y→∃P':List ℂ,(∀z∈x :: P',z∈Y∧R x z) ∧
   (x :: P').getLast (by simp)=y∧(x :: P').IsChain (λ a b↦ dist a b=1))
  (nj:∃x∈Y,∃y∈Y,¬R x y):
  ∃S:Finset ℂ,S⊆Y∧(∀p∈S,∀q∈Y,R p q→ q∈S)∧S.Nonempty ∧
   (∃q∈Y,q∉S)∧∃c:ℂ,c≠0 ∧
    ∀p∈S,∀q∈Y,q∉S→ IsHV Y p→ IsHV Y q→(conj (p-q)*c).re<0:=by
 classical
 obtain ⟨x,hx,y,hy,a7⟩:=nj
 by_cases hI:∃x0∈Y,∀p∈Y,∀p'∈Y,R x0 p→ R x0 p'→ IsHV Y p→ IsHV Y p'→ p=p'
 ·
  obtain ⟨x0,g2,xz⟩:=hI
  have hm9:∃q∈Y,¬R x0 q:=by
   by_cases h1:R x0 x
   ·exact ⟨y,hy,λ h2↦ a7 (v2 _ _ _ (ce _ _ h1) h2)⟩
   ·exact ⟨x,hx,h1⟩
  obtain ⟨q0,bn,tn⟩:=hm9
  have hS:∀z,z∈Y.filter (R x0)↔z∈Y∧R x0 z:=fun z=>mem_filter
  refine ⟨Y.filter (R x0),QR _ _,λ p hp q hq a8 ↦
   (hS q).2 ⟨hq,v2 _ _ _ ((hS p).1 hp).2 a8⟩,⟨x0,(hS x0).2 ⟨g2,ib x0⟩⟩,
   ⟨q0,bn,λ h↦ tn ((hS q0).1 h).2⟩,?_⟩
  by_cases hT:∃t∈Y.filter (R x0),IsHV Y t
  ·obtain ⟨t,sm,gi⟩:=hT
   obtain ⟨u,hu⟩:=exOE gi
   have b27:q0≠t:=fun h=>tn (h ▸ ((hS t).1 sm).2)
   refine ⟨-u,λ oq↦ ?_,λ p hp q hq d8 w5 df↦ ?_⟩
   ·rw [neg_eq_zero] at oq
    have:=hu q0 bn b27
    rw[oq] at this;simp at this
   ·have hpt:p=t:=xz p ((hS p).1 hp).1 t ((hS t).1 sm).1 ((hS p).1 hp).2
     ((hS t).1 sm).2 w5 gi
    subst hpt
    have:=hu q hq (λ h↦ d8 (h ▸ hp))
    have e:(conj (p-q)*-u).re=(conj u*(q-p)).re:=by
     simp only[mul_re,conj_re,conj_im,neg_re,neg_im,sub_re,sub_im];ring
    rw[e];exact this
  ·push_neg at hT
   exact ⟨1,one_ne_zero,λ p hp q hq d8 w5 df↦ absurd w5 (hT p hp)⟩
 push_neg at hI
 obtain ⟨t,htY,-,-,hyt,-,gi,-,-⟩:=hI y hy
 have y4:¬R x t:=fun h=>a7 (v2 _ _ _ h (ce _ _ hyt))
 obtain ⟨u,hu⟩:=exOE gi
 set e:=I*u with he
 have he8:∀z∈Y,z≠t→0< ccr e (z-t):=by
  intro z hz q4
  have:=hu z hz q4
  have e1:ccr e (z-t)=-(conj u*(z-t)).re:=by
   rw[he];simp only [crE,mul_re,mul_im,I_re,I_im,conj_re,conj_im,sub_re,sub_im]
   ring
  rw[e1];linarith
 set ψ:ℂ→ℝ:=fun z=>-(conj e*(z-t)).re/ccr e (z-t) with e54
 set K:=Y.filter (λ z↦ R x z∧IsHV Y z) with jh
 have hK:∀z,z∈K↔z∈Y∧R x z∧IsHV Y z:=fun z=>by rw [jh,mem_filter]
 have xo:∀z∈K,z≠t:=fun z hz h=>y4 (h ▸ ((hK z).1 hz).2.1)
 have qg:∀z∈K,0< ccr e (z-t):=fun z hz=>he8 z ((hK z).1 hz).1 (xo z hz)
 obtain ⟨p1,b35,p2,b34,a93,a92,tw,tv,b36⟩:=hI x hx
 have ap:p1∈K:=(hK p1).2 ⟨b35,a93,tw⟩
 have fa:p2∈K:=(hK p2).2 ⟨b34,a92,tv⟩
 obtain ⟨a1,jg,br⟩:=K.exists_max_image ψ ⟨p1,ap⟩
 obtain ⟨a2,nn,j2⟩:=K.exists_min_image ψ ⟨p1,ap⟩
 have hψ:∀z∈K,∀w∈K,ψ z<ψ w↔0< ccr (z-t) (w-t):=fun z hz w hw =>
  phLI (qg z hz) (qg w hw)
 have sn:t∈convexHull ℝ (Y:Set ℂ):=gi.1
 obtain ⟨wu,nq,nr⟩:=(hK a1).1 jg
 obtain ⟨b95,nm,no⟩:=(hK a2).1 nn
 have f2:0< ccr (a2-t) (a1-t):=by
  rcases (j2 a1 jg).lt_or_eq with h | h
  ·exact (hψ a2 nn a1 jg).1 h
  ·exfalso
   have e1:ψ p1=ψ p2:=by
    have:=br p1 ap;have:=j2 p1 ap
    have:=br p2 fa;have:=j2 p2 fa
    linarith
   have h1:¬0< ccr (p1-t) (p2-t):=fun h'=>by
    have:=(hψ p1 ap p2 fa).2 h';linarith
   have h2:¬0< ccr (p2-t) (p1-t):=fun h'=>by
    have:=(hψ p2 fa p1 ap).2 h';linarith
   rw[crS] at h2
   have h0:ccr (p1-t) (p2-t)=0:=by linarith [ZL.1 h1,ZL.1 h2]
   exact b36 (eqOSR sn tw tv (qg p1 ap) (qg p2 fa) h0)
 have ct:a1≠a2:=by
  rintro h;rw [h,crS] at f2
  have:ccr (a2-t) (a2-t)=0:=cr_self' _
  linarith
 set σ:ℂ→ℝ:=fun z=>ccr (a1-a2) (z-a2) with dz
 have yx:σ t=ccr (a2-t) (a1-t):=by
  rw[dz];simp only [crE,sub_re,sub_im];ring
 have hf3:∀z∈K,σ z≤0:=by
  intro z hz
  by_contra b6
  push_neg at b6
  obtain ⟨hzY,-,hzH⟩:=(hK z).1 hz
  set c0:=ccr (a2-t) (a1-t) with kw
  set A:=ccr (z-t) (a1-t) with hA
  set B:=ccr (a2-t) (z-t) with hB
  have g6:0≤ A:=by
   by_contra h;push_neg at h
   have:0< ccr (a1-t) (z-t):=by rw [crS];linarith
   have:=(hψ a1 jg z hz).2 this
   linarith[br z hz]
  have h9:0≤ B:=by
   by_contra h;push_neg at h
   have:0< ccr (z-t) (a2-t):=by rw [crS];linarith
   have:=(hψ z hz a2 nn).2 this
   linarith[j2 z hz]
  have hσz:σ z=c0-A-B:=by
   rw[dz,kw,hA,hB];simp only [crE,sub_re,sub_im];ring
  have n1:=cramer (a2-t) (a1-t) (z-t)
  rw[←kw,←hA,←hB] at n1
  have hAB:0< A+B:=by
   rcases (Xa g6 h9).lt_or_eq with h | h
   ·exact h
   ·exfalso
    have xv:A=0:=by linarith
    have mm:B=0:=by linarith
    rw[xv,mm] at n1
    push_cast at n1
    have:(c0:ℂ)*(z-t)=0:=by rw [n1];ring
    rcases Qk.1 this with h1 | h1
    ·exact f2.ne' (by exact_mod_cast h1)
    ·exact xo z hz (Qh.1 h1)
  have e73:(c0:ℂ)≠0:=by exact_mod_cast f2.ne'
  refine not_extreme_comb' (convex_convexHull ℝ (Y:Set ℂ)) sn no.1 nr.1
   (a:=1-(A+B)/c0) (b:=A/c0) (c:=B/c0)
   (by rw [Zz,ZJ f2];linarith) (Qy g6 f2.le)
   (Qy h9 f2.le) (by rw [←XD];exact Q8 hAB f2) (by ring) ?_
   (λ h↦ xo z hz h.symm) hzH
  calc
   z=(c0:ℂ)⁻¹*((c0:ℂ)*(z-t))+t:=by field_simp;ring
   _=_:=by rw [n1];push_cast;field_simp;ring
 set o:=(a1+a2)/2 with ho
 have ho3:o∈openSegment ℝ a2 a1:=
  ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by
   rw[ho,Complex.real_smul,Complex.real_smul];push_cast;ring⟩
 have il:∀z,ccr (a1-o) (z-o)=σ z/2:=by
  intro z;rw [ho,dz]
  simp only[crE,sub_re,sub_im,add_re,add_im,div_ofNat_re,div_ofNat_im];ring
 have iu:∀w∈Y,IsHV Y w→0<σ w→¬R x w:=fun w y5 y6 db mc=>by
  have:=hf3 w ((hK w).2 ⟨y5,mc,y6⟩);linarith
 set S:=Y.filter (λ z↦ ∃w∈Y,IsHV Y w∧0<σ w∧R w z) with yq
 have hS:∀z,z∈S↔z∈Y∧∃w∈Y,IsHV Y w∧0<σ w∧R w z:=fun z=>by
  rw[yq,mem_filter]
 refine ⟨S,QR _ _,λ p hp q hq a8↦ ?_,⟨t,(hS t).2 ⟨htY,t,htY,gi,
  yx ▸ f2,ib t⟩⟩,⟨a1,wu,λ h↦ ?_⟩,-(I*(a1-a2)),?_,?_⟩
 ·obtain ⟨-,w,y5,y6,db,mc⟩:=(hS p).1 hp
  exact (hS q).2 ⟨hq,w,y5,y6,db,v2 _ _ _ mc a8⟩
 ·obtain ⟨-,w,y5,y6,db,mc⟩:=(hS a1).1 h
  exact iu w y5 y6 db (v2 _ _ _ nq (ce _ _ mc))
 ·intro h0
  rw[neg_eq_zero,Qk] at h0
  rcases h0 with h0 | h0
  ·exact I_ne_zero h0
  ·exact ct (Qh.1 h0)
 ·intro p hp q hq d8 w5 df
  have hσq:σ q≤0:=by
   by_contra h;push_neg at h
   exact d8 ((hS q).2 ⟨hq,q,hq,df,h,ib q⟩)
  obtain ⟨hpY,w,y5,y6,db,ns⟩:=(hS p).1 hp
  have hσp:0<σ p:=by
   by_contra d6
   push_neg at d6
   rcases d6.lt_or_eq with c7 | b9
   ·obtain ⟨P',hP8,dv,fv⟩:=oy a2 b95 a1 wu (v2 _ _ _ (ce _ _ nm) nq)
    obtain ⟨Q',hQ3,fu,xj⟩:=oy w y5 p hpY ns
    refine unPM Y c5 no nr y6 w5 ho3 (by rw [il];linarith)
     (by rw [il];linarith) (λ z hz↦ (hP8 z hz).1) dv
     (λ z hz↦ (hQ3 z hz).1) fu fv xj ?_
    intro z hz z' j9 qz
    apply iu w y5 y6 db
    have h1:=(hP8 z hz).2
    have h2:=(hQ3 z' j9).2
    rw[←qz] at h2
    exact v2 _ _ _ nm (v2 _ _ _ h1 (ce _ _ h2))
   ·have hκ:0< ccr (a1-a2) (t-a2):=by
     have:=f2;rw [←yx] at this;exact this
    rcases eqOCE no nr w5 hκ b9 with h | h
    ·exact iu w y5 y6 db (v2 _ _ _ nm (h ▸ ce _ _ ns))
    ·exact iu w y5 y6 db (v2 _ _ _ nq (h ▸ ce _ _ ns))
  have e1:(conj (p-q)*-(I*(a1-a2))).re=-(σ p-σ q):=by
   rw[dz]
   simp only[crE,mul_re,mul_im,neg_re,neg_im,I_re,I_im,conj_re,conj_im,sub_re,
    sub_im]
   ring
  rw[e1];linarith
end
end ContactRelease
end E99.Release
end
section
/-
This file contains declarations and passages of
Erdos-99-Partial, a Lean development by Naveen Stewart.
Source repository: https://github.com/Naveen18888/Erdos-99-Partial
Source commit: d2bab08b0fbd5537310ec2e859107bbc042dd64d (d2bab08)
Source files: Erdos99Proof/Core01.lean and Erdos99Proof/Core03.lean
Licence of the source: Apache License, Version 2.0. See LICENSE and NOTICE in this repository.
The Lean files of the source carry no copyright line and no author line.
Modified: the declarations toC, isHV_toC and contactRel and the middle part of the proof of
exists_release are taken from the source and adapted to the namespace and the names of this
file; all other text of this file is new.

Matching normalization adaptation: isContactMinimal_image now uses preservation of
diameter matching when transporting the restricted selector to a conservative image.
-/
/-
# Erdős Problem 99: the skeleton of a contact-minimal minimizer and the hypotheses of Theorem E

Written by the agent of experiment E-27 of the Erdős 99 workstream,
29 Nov 2026. Report: the project log E-27.

This file uses `Interface.lean` (experiment E-26), `ContactMinimal.lean`
(E-12), `StrictStress.lean` (E-19) and `SkeletonRelease.lean` (N. Stewart's release
lemma, cut out by E-27) and does not compile alone. Check:
  oma_local_check.py assemble Joined.lean Interface.lean ContactMinimal.lean \
      StrictStress.lean SkeletonRelease.lean SkeletonEHyp.lean
  oma_local_check.py lemmas Joined.lean
The result of this check is recorded in the project note README-skeleton and the project log E-27.

The declarations `toC`, `isHV_toC` and `contactRel` and the middle part of the proof of
`exists_release` are taken from Naveen Stewart's Lean development Erdos-99-Partial (commit
d2bab08b0fbd5537310ec2e859107bbc042dd64d, Apache License 2.0, files Erdos99Proof/Core01.lean
and Erdos99Proof/Core03.lean); each place says so.
-/
namespace E99.Skeleton
open Set Metric EuclideanGeometry Filter
open scoped InnerProductSpace Topology
open E99.ContactMinimal E99.StrictStress
noncomputable def skeleton (A:Finset ℝ²):Finset ℝ²:=
 A.filter (λ p↦ ∃q∈A,dist p q=1)
lemma meS {A:Finset ℝ²} {p:ℝ²}:
  p∈skeleton A↔p∈A∧∃q∈A,dist p q=1:=
 mem_filter
lemma skS (A:Finset ℝ²):skeleton A⊆A:=
 QR _ _
lemma meSOD2 {A:Finset ℝ²} {p q:ℝ²} (hp:p∈A) (hq:q∈A)
  (a8:dist p q=1):p∈skeleton A∧q∈skeleton A:=
 ⟨meS.mpr ⟨hp,q,hq,a8⟩,meS.mpr ⟨hq,p,hp,(dist_comm q p).trans a8⟩⟩
lemma exUNO {A:Finset ℝ²} {p:ℝ²} (hp:p∈skeleton A):
  ∃q∈skeleton A,dist p q=1:=by
 obtain ⟨ox,q,hq,a8⟩:=meS.mp hp
 exact ⟨q,(meSOD2 ox hq a8).2,a8⟩
lemma exDED {A:Finset ℝ²} (hA:A.Nonempty):
  ∃p∈A,∃q∈A,dist p q=diam (A:Set ℝ²):=by
 obtain ⟨z,hz,br⟩:=Finset.exists_max_image (A ×ˢ A) (λ w:ℝ²×ℝ²↦ dist w.1 w.2)
  (hA.product hA)
 obtain ⟨g1,o2⟩:=Qr.mp hz
 refine ⟨z.1,g1,z.2,o2,Q0
  (Qn A.finite_toSet.isBounded g1 o2) ?_⟩
 refine QI Zk λ x hx y hy↦ ?_
 exact br (x,y) (Qr.mpr ⟨Qp.mp hx,Qp.mp hy⟩)
theorem meSOD {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A)
  {p q:ℝ²} (hp:p∈A) (hq:q∈A) (a8:dist p q=diam (A:Set ℝ²)):
  p∈skeleton A∧q∈skeleton A:=
 ⟨meS.mpr ⟨hp,exUNO2 hA hp hq a8⟩,
  meS.mpr ⟨hq,exUNO2 hA hq hp ((dist_comm q p).trans a8)⟩⟩
theorem diS {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A):
  diam (skeleton A:Set ℝ²)=diam (A:Set ℝ²):=by
 refine Q0
  (diam_mono (Wt.mpr (skS A)) A.finite_toSet.isBounded) ?_
 obtain ⟨p0,t8,-⟩:=hA.1.2.1.2
 obtain ⟨p,hp,q,hq,a8⟩:=exDED ⟨p0,t8⟩
 obtain ⟨c8,d8⟩:=meSOD hA hp hq a8
 rw[←a8]
 exact Qn (skeleton A).finite_toSet.isBounded c8 d8
theorem skIS {n:ℕ} {A:Finset ℝ²} (hA:TrFM n A):
  Erdos99.IsSeparated (skeleton A):=fun x hx y hy a7 =>
 hA.2.1.1 x (skS A hx) y (skS A hy) a7
theorem skNUT {n:ℕ} {A:Finset ℝ²} (hA:TrFM n A):
  ¬Erdos99.HasUnitTriangle (skeleton A):=by
 rintro ⟨a,ha,b,hb,c,hc,a6,f6,j3⟩
 exact hA.2.2.2 ⟨a,skS A ha,b,skS A hb,c,skS A hc,
  a6,f6,j3⟩
theorem ehDS {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A):
  Erdos99.diam (skeleton A)=diam (A:Set ℝ²):=
 diS hA
theorem unES (A:Finset ℝ²):
  Erdos99.unitEdges (skeleton A)=Erdos99.unitEdges A:=by
 ext e
 simp only[Erdos99.unitEdges,Finset.mem_image,mem_filter,mem_product]
 constructor
 ·rintro ⟨z,⟨⟨h1,h2⟩,h3⟩,rfl⟩
  exact ⟨z,⟨⟨skS A h1,skS A h2⟩,h3⟩,rfl⟩
 ·rintro ⟨z,⟨⟨h1,h2⟩,h3⟩,rfl⟩
  exact ⟨z,⟨meSOD2 h1 h2 h3,h3⟩,rfl⟩
theorem diPES {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A):
  Erdos99.diamPairs (skeleton A)=Erdos99.diamPairs A:=by
 have hd:Erdos99.diam (skeleton A)=Erdos99.diam A:=diS hA
 ext e
 simp only[Erdos99.diamPairs,Finset.mem_image,mem_filter,mem_product,hd]
 constructor
 ·rintro ⟨z,⟨⟨h1,h2⟩,h3,h4⟩,rfl⟩
  exact ⟨z,⟨⟨skS A h1,skS A h2⟩,h3,h4⟩,rfl⟩
 ·rintro ⟨z,⟨⟨h1,h2⟩,h3,h4⟩,rfl⟩
  exact ⟨z,⟨meSOD hA h1 h2 h4,h3,h4⟩,rfl⟩
lemma meHV {X:Finset ℝ²} {x:ℝ²}:
  x∈Erdos99.hullVertices X ↔
   x∈X∧x∈extremePoints ℝ (convexHull ℝ (X:Set ℝ²)):=by
 simp only[Erdos99.hullVertices,mem_filter]
lemma meEPO {X:Finset ℝ²} {a b:ℝ²} (ha:a∈X) (hb:b∈X)
  (a6:dist a b=diam (X:Set ℝ²)) (a5:a≠b):
  a∈extremePoints ℝ (convexHull ℝ (X:Set ℝ²)):=by
 have hD:diam (X:Set ℝ²)≠0:=by
  rw[←a6]
  exact (dist_pos.mpr a5).ne'
 have b7:convexHull ℝ (X:Set ℝ²)⊆closedBall b (diam (X:Set ℝ²)):=by
  refine convexHull_min (λ x hx↦ ?_) (convex_closedBall b _)
  exact mem_closedBall.mpr
   (Qn X.finite_toSet.isBounded hx (Qp.mpr hb))
 have e5:a∈convexHull ℝ (X:Set ℝ²):=subset_convexHull ℝ _ (Qp.mpr ha)
 refine ⟨e5,λ x₁ hx₁ x₂ hx₂ hx↦ ?_⟩
 by_contra h1
 have aj:x₁≠x₂:=by
  rintro rfl
  rw[openSegment_same,Q6] at hx
  exact h1 hx.symm
 have hint:=(strictConvex_closedBall ℝ b (diam (X:Set ℝ²))).openSegment_subset
  (b7 hx₁) (b7 hx₂) aj hx
 rw[interior_closedBall b hD,mem_ball,a6] at hint
 exact Q4 _ hint
lemma exSOM {X:Finset ℝ²} {x:ℝ²}
  (hx:x∈frontier (convexHull ℝ (X:Set ℝ²))):
  ∃w:ℝ²,w≠0∧∀y∈X,⟪y-x,w⟫_ℝ≤0:=by
 have i9:x∉interior (convexHull ℝ (X:Set ℝ²)):=hx.2
 have hxh:x∈convexHull ℝ (X:Set ℝ²):=by
  have h:=hx.1
  rwa [(X.finite_toSet.isCompact_convexHull ℝ).isClosed.closure_eq] at h
 by_cases hint:(interior (convexHull ℝ (X:Set ℝ²))).Nonempty
 ·obtain ⟨f,hf0,hf⟩:=geometric_hahn_banach_of_nonempty_interior_point
   (convex_convexHull ℝ (X:Set ℝ²)) i9 hint
  obtain ⟨g,hg⟩:∃g:ℝ²,∀z:ℝ²,⟪g,z⟫_ℝ=f z:=
   ⟨(InnerProductSpace.toDual ℝ ℝ²).symm f,λ z ↦
    InnerProductSpace.toDual_symm_apply⟩
  refine ⟨g,λ h0↦ hf0 ?_,λ y hy↦ ?_⟩
  ·ext z
   rw[←hg z,h0,inner_zero_left]
   rfl
  ·have h1:=hf y (subset_convexHull ℝ _ (Qp.mpr hy))
   rw[ipComm,ipSubR,hg,hg]
   linarith
 ·have f5:affineSpan ℝ (X:Set ℝ²)≠⊤:=fun h =>
   hint (interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr h)
  have bc:x∈affineSpan ℝ (X:Set ℝ²):=convexHull_subset_affineSpan _ hxh
  have co:(affineSpan ℝ (X:Set ℝ²)).direction≠⊤:=fun h =>
   f5 ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨x,bc⟩).mp h)
  have bo:(affineSpan ℝ (X:Set ℝ²)).directionᗮ≠⊥:=fun h =>
   co (Xj.mp h)
  obtain ⟨w,hw,q8⟩:=(Submodule.ne_bot_iff _).mp bo
  refine ⟨w,q8,λ y hy↦ X0 ?_⟩
  have e5:y-x∈(affineSpan ℝ (X:Set ℝ²)).direction:=
   AffineSubspace.vsub_mem_direction
    (subset_affineSpan ℝ _ (Qp.mpr hy)) bc
  exact Qx e5 hw
theorem skFON {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A) {x:ℝ²}
  (hx:x∈skeleton A) (jo:∀q∈A,dist x q≠diam (A:Set ℝ²)) (w:ℝ²) (hw:w≠0):
  ∃y∈skeleton A,dist x y=1∧0<⟪y-x,w⟫_ℝ:=by
 obtain ⟨zn,hxu⟩:=meS.mp hx
 obtain ⟨q,hq,zl,b6⟩:=unNNI hA zn jo hxu w hw
 exact ⟨q,(meSOD2 zn hq zl).2,zl,b6⟩
theorem skB {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A):
  ∀x∈skeleton A,x∈frontier (convexHull ℝ ((skeleton A:Finset ℝ²):Set ℝ²)) →
   ∃y∈skeleton A,dist x y=Erdos99.diam (skeleton A):=by
 intro x hx vj
 rw[ehDS hA]
 by_contra bp
 have jo:∀q∈A,dist x q≠diam (A:Set ℝ²):=fun q hq h =>
  bp ⟨q,(meSOD hA (skS A hx) hq h).2,h⟩
 obtain ⟨w,hw,d9⟩:=exSOM vj
 obtain ⟨y,hy,-,b6⟩:=skFON hA hx jo w hw
 exact absurd (d9 y hy) (not_le.mpr b6)
theorem meHVS {n:ℕ} {A:Finset ℝ²}
  (hA:IsContactMinimal n A) {x y:ℝ²} (hx:x∈A) (hy:y∈A)
  (a7:dist x y=diam (A:Set ℝ²)):x∈Erdos99.hullVertices (skeleton A):=by
 obtain ⟨jp,hyS⟩:=meSOD hA hx hy a7
 have a5:x≠y:=by
  rintro rfl
  have h1:=onLD hA.1.2.1
  rw[Q3] at a7
  linarith
 exact meHV.mpr ⟨jp,meEPO jp hyS
  (a7.trans (diS hA).symm) a5⟩
theorem meHVS2 {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A)
  {x:ℝ²}:x∈Erdos99.hullVertices (skeleton A) ↔
   x∈A∧∃y∈A,dist x y=diam (A:Set ℝ²):=by
 constructor
 ·intro hx
  obtain ⟨jp,p8⟩:=meHV.mp hx
  have vj:x∈frontier (convexHull ℝ ((skeleton A:Finset ℝ²):Set ℝ²)):=
   ⟨subset_closure p8.1,λ hi ↦
    Wp.mp (disjoint_interior_extremePoints _) hi p8⟩
  obtain ⟨y,hy,a7⟩:=skB hA x jp vj
  exact ⟨skS A jp,y,skS A hy,a7.trans (ehDS hA)⟩
 ·rintro ⟨hx,y,hy,a7⟩
  exact meHVS hA hx hy a7
lemma onLD2 {n:ℕ} {A:Finset ℝ²} (hA:TrFM n A) (hn:3≤ n):
  1< diam (A:Set ℝ²):=by
 refine Qo (onLD hA.2.1) λ hD↦ ?_
 obtain ⟨p,hp,q,hq,a8⟩:=hA.2.1.2
 have m8:({p,q}:Finset ℝ²).card< A.card:=by
  have h2:=ZD (a:=p) (b:=q)
  have h3:=hA.1
  omega
 obtain ⟨z,hz,zd⟩:=Finset.exists_mem_notMem_of_card_lt_card m8
 have hzp:p≠z:=fun h=>zd (by simp [h])
 have hzq:q≠z:=fun h=>zd (by simp [h])
 have hd:∀a∈A,∀b∈A,a≠b→ dist a b=1:=fun a ha b hb a6 =>
  Q0          (hD ▸ Qn                  A.finite_toSet.isBounded ha hb)
   (hA.2.1.1 a ha b hb a6)
 exact hA.2.2.2 ⟨p,hp,q,hq,z,hz,a8,hd q hq z hz hzq,hd p hp z hz hzp⟩
theorem skNC {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A)
  (hn:3≤ n):¬Collinear ℝ ((skeleton A:Finset ℝ²):Set ℝ²):=by
 intro f1
 have hD:=onLD2 hA.1 hn
 have f4:∀x∈skeleton A,∃y∈skeleton A,dist x y=diam (A:Set ℝ²):=by
  intro x hx
  by_contra bp
  have jo:∀q∈A,dist x q≠diam (A:Set ℝ²):=fun q hq h =>
   bp ⟨q,(meSOD hA (skS A hx) hq h).2,h⟩
  obtain ⟨v,hv⟩:=(XO (Qp.mpr hx)).mp f1
  by_cases o4:v=0
  ·obtain ⟨y,hy,a7⟩:=exUNO hx
   obtain ⟨r,hr⟩:=hv y (Qp.mpr hy)
   rw[hr,o4,smul_zero,zero_vadd,Q3] at a7
   exact QN a7
  ·obtain ⟨w,hw,bo⟩:=exP o4
   obtain ⟨y,hy,-,b6⟩:=skFON hA hx jo w hw
   obtain ⟨r,hr⟩:=hv y (Qp.mpr hy)
   rw[hr,vadd_eq_add,add_sub_cancel_right,ipSmL,bo,mul_zero] at b6
   exact Q4 0 b6
 have sp:∀a∈skeleton A,∀b∈skeleton A,∀c∈skeleton A,a≠b→ b≠c →
   Wbtw ℝ a b c→ False:=by
  intro a ha b hb c hc a6 f6 hw
  obtain ⟨y,hy,hby⟩:=f4 b hb
  have hs:Sbtw ℝ a b c:=⟨hw,a6.symm,f6⟩
  have c7:=hs.dist_lt_max_dist y
  have h1:dist a y≤ diam (A:Set ℝ²):=
   Qn A.finite_toSet.isBounded (skS A ha) (skS A hy)
  have h2:dist c y≤ diam (A:Set ℝ²):=
   Qn A.finite_toSet.isBounded (skS A hc) (skS A hy)
  rw[hby] at c7
  exact absurd c7 (ZL.mpr (max_le h1 h2))
 obtain ⟨p,hp,q,hq,a8⟩:=hA.1.2.1.2
 obtain ⟨c8,d8⟩:=meSOD2 hp hq a8
 obtain ⟨y,hy,hpy⟩:=f4 p c8
 have ts:p≠q:=by
  rintro rfl
  rw[Q3] at a8
  exact QN a8
 have tq:p≠y:=by
  rintro rfl
  rw[Q3] at hpy
  linarith
 have ou:q≠y:=by
  rintro rfl
  rw[a8] at hpy
  linarith
 have b76:Collinear ℝ ({p,q,y}:Set ℝ²):=f1.subset (by
  intro z hz
  rcases hz with rfl | rfl | rfl
  ·exact c8
  ·exact d8
  ·exact hy)
 rcases b76.wbtw_or_wbtw_or_wbtw with h | h | h
 ·exact sp p c8 q d8 y hy ts ou h
 ·exact sp q d8 y hy p c8 ou tq.symm h
 ·exact sp y hy p c8 q d8 tq.symm ts h
def IsG (A:Finset ℝ²) (δ:ℝ):Prop:=
 0<δ∧(∀p∈A,∀q∈A,p≠q→ dist p q≠1→1+δ≤ dist p q) ∧
  ∀p∈A,∀q∈A,p≠q→ dist p q≠diam (A:Set ℝ²) →
   dist p q+δ≤ diam (A:Set ℝ²)
lemma exPLO (F:Finset ℝ) (h:∀x∈F,0< x):
  ∃δ:ℝ,0<δ∧∀x∈F,δ≤ x:=by
 rcases F.eq_empty_or_nonempty with rfl | a5
 ·exact ⟨1,one_pos,λ x hx↦ absurd hx (Finset.notMem_empty x)⟩
 ·exact ⟨F.min' a5,h _ (F.min'_mem a5),λ x hx↦ F.min'_le x hx⟩
lemma exIG {A:Finset ℝ²} (c5:∀p∈A,∀q∈A,p≠q→1≤ dist p q):
  ∃δ:ℝ,IsG A δ:=by
 classical
 obtain ⟨δ,hδ,d6⟩:=exPLO
  (((A ×ˢ A).filter (λ z:ℝ²×ℝ²↦ z.1≠z.2∧dist z.1 z.2≠1)).image
    (λ z↦ dist z.1 z.2-1) ∪
   ((A ×ˢ A).filter (λ z:ℝ²×ℝ²↦ dist z.1 z.2≠diam (A:Set ℝ²))).image
    (λ z↦ diam (A:Set ℝ²)-dist z.1 z.2)) (by
   intro x hx
   rcases Finset.mem_union.mp hx with hx | hx
   ·obtain ⟨z,hz,rfl⟩:=Qi.mp hx
    obtain ⟨m9,a5,h1⟩:=Qv.mp hz
    obtain ⟨g1,o2⟩:=Qr.mp m9
    exact Zz.mpr (Qo (c5 z.1 g1 z.2 o2 a5) (Ne.symm h1))
   ·obtain ⟨z,hz,rfl⟩:=Qi.mp hx
    obtain ⟨m9,h1⟩:=Qv.mp hz
    obtain ⟨g1,o2⟩:=Qr.mp m9
    exact Zz.mpr (Qo (Qn A.finite_toSet.isBounded
     (Qp.mpr g1) (Qp.mpr o2)) h1))
 refine ⟨δ,hδ,λ p hp q hq a5 h1↦ ?_,λ p hp q hq _ h1↦ ?_⟩
 ·have h:=d6 (dist p q-1) (QC _ (Qi.mpr
   ⟨(p,q),Qv.mpr ⟨Qr.mpr ⟨hp,hq⟩,a5,h1⟩,rfl⟩))
  linarith
 ·have h:=d6 (diam (A:Set ℝ²)-dist p q) (Zn _ (Qi.mpr
   ⟨(p,q),Qv.mpr ⟨Qr.mpr ⟨hp,hq⟩,h1⟩,rfl⟩))
  linarith
lemma abDSD {A:Finset ℝ²} {δ:ℝ} {f:ℝ²→ℝ²}
  (hf:∀p∈A,dist (f p) p<δ/4) {p q:ℝ²} (hp:p∈A) (hq:q∈A):
  |dist (f p) (f q)-dist p q|<δ/2:=by
 have h1:=hf p hp
 have h2:=hf q hq
 have h3:dist (f p) (f q)≤ dist (f p) p+dist p q+dist q (f q):=dist_triangle4 _ _ _ _
 have h4:dist p q≤ dist p (f p)+dist (f p) (f q)+dist (f q) q:=dist_triangle4 _ _ _ _
 rw[dist_comm q (f q)] at h3
 rw[dist_comm p (f p)] at h4
 rw[XE]
 constructor<;>linarith
lemma IsG.onLD3 {A:Finset ℝ²} {δ:ℝ} (hδ:IsG A δ) {f:ℝ²→ℝ²}
  (hf:∀p∈A,dist (f p) p<δ/4) {p q:ℝ²} (hp:p∈A) (hq:q∈A) (a5:p≠q)
  (h1:dist p q≠1):1< dist (f p) (f q):=by
 have h:=XE.mp (abDSD hf hp hq)
 have h2:=hδ.2.1 p hp q hq a5 h1
 have h3:=hδ.1
 linarith[h.1]
lemma IsG.diLD {A:Finset ℝ²} {δ:ℝ} (hδ:IsG A δ) {f:ℝ²→ℝ²}
  (hf:∀p∈A,dist (f p) p<δ/4) {p q:ℝ²} (hp:p∈A) (hq:q∈A) (a5:p≠q)
  (h1:dist p q≠diam (A:Set ℝ²)):dist (f p) (f q)< diam (A:Set ℝ²):=by
 have h:=XE.mp (abDSD hf hp hq)
 have h2:=hδ.2.2 p hp q hq a5 h1
 have h3:=hδ.1
 linarith[h.2]
lemma IsG.diEOI {A:Finset ℝ²} {δ:ℝ} (hδ:IsG A δ) {f:ℝ²→ℝ²}
  (hf:∀p∈A,dist (f p) p<δ/4):
  ∀p∈A,∀q∈A,dist (f p) (f q)=1→ dist p q=1:=by
 intro p hp q hq h
 by_contra h1
 by_cases a5:p=q
 ·rw [a5,Q3] at h
  exact QN h
 ·exact absurd h (hδ.onLD3 hf hp hq a5 h1).ne'
lemma IsG.diEDI {A:Finset ℝ²} {δ:ℝ} (hδ:IsG A δ)
  (hD:0< diam (A:Set ℝ²)) {f:ℝ²→ℝ²} (hf:∀p∈A,dist (f p) p<δ/4):
  ∀p∈A,∀q∈A,dist (f p) (f q)=diam (A:Set ℝ²)→ dist p q=diam (A:Set ℝ²):=by
 intro p hp q hq h
 by_contra h1
 by_cases a5:p=q
 ·rw [a5,Q3] at h
  exact hD.ne h
 ·exact absurd h (hδ.diLD hf hp hq a5 h1).ne
theorem locking {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A) {δ:ℝ} (hδ:IsG A δ)
  (f:ℝ²→ℝ²) (hf:∀p∈A,dist (f p) p<δ/4):
  ((∀p∈A,∀q∈A,p≠q→1≤ dist (f p) (f q)) ∧
    ∀p∈A,∀q∈A,dist (f p) (f q)≤ diam (A:Set ℝ²)) ↔
   ((∀p∈A,∀q∈A,dist p q=1→ dist (f p) (f q)=1) ∧
    ∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²) →
     dist (f p) (f q)=diam (A:Set ℝ²)):=by
 have hD:0< diam (A:Set ℝ²):=Qt one_pos (onLD hA.1.2.1)
 constructor
 ·rintro ⟨c5,d6⟩
  exact hA.coP f c5 (hδ.diEOI hf) d6 (hδ.diEDI hD hf)
 ·rintro ⟨hu,hd⟩
  refine ⟨λ p hp q hq a5↦ ?_,λ p hp q hq↦ ?_⟩
  ·by_cases h1:dist p q=1
   ·exact (hu p hp q hq h1).ge
   ·exact (hδ.onLD3 hf hp hq a5 h1).le
  ·by_cases a5:p=q
   ·rw [a5,Q3]
    exact hD.le
   ·by_cases h1:dist p q=diam (A:Set ℝ²)
    ·exact (hd p hp q hq h1).le
    ·exact (hδ.diLD hf hp hq a5 h1).le
lemma inEC2 (x y:ℝ²):⟪x,y⟫_ℝ=x 0*y 0+x 1*y 1:=by
 simp only[Wz,Fin.sum_univ_two,RCLike.inner_apply,conj_trivial]
 ring
lemma inMIS (x y u c:ℝ²):
  ⟪x,u⟫_ℝ *⟪y,c⟫_ℝ-⟪y,u⟫_ℝ *⟪x,c⟫_ℝ =
   (x 0*y 1-x 1*y 0)*(u 0*c 1-u 1*c 0):=by
 rw[inEC2,inEC2,inEC2,inEC2]
 ring
lemma inPOD2 {x y z:ℝ²} {D:ℝ} (a7:dist x y=D) (ga:dist z y≤ D)
  (oc:z≠x):0<⟪z-x,y-x⟫_ℝ:=by
 have h1:‖z-y‖^2=‖z-x‖^2-2*⟪z-x,y-x⟫_ℝ+‖y-x‖^2:=by
  rw[←Xl,X3]
 have h2:‖z-y‖^2≤‖y-x‖^2:=by
  rw[←distN,←distN,dist_comm y x,a7]
  exact pow_le_pow_left₀ Zk ga 2
 have h3:0<‖z-x‖^2:=Wl (normPos.mpr (Z3.mpr oc)) 2
 linarith
theorem noSD {a a' b b' c:ℝ²} {D:ℝ}
  (m5:dist a a'=D) (o8:dist b b'=D)
  (h1:dist a b≤ D) (h2:dist a b'≤ D) (h3:dist a' b≤ D) (h4:dist a' b'≤ D)
  (c1:⟪a-b,c⟫_ℝ<0) (c2:⟪a-b',c⟫_ℝ<0) (c3:⟪a'-b,c⟫_ℝ<0)
  (c4:⟪a'-b',c⟫_ℝ<0):False:=by
 have a5:∀{x y:ℝ²},⟪x-y,c⟫_ℝ<0→ y≠x:=by
  rintro x y h rfl
  rw[sub_self,inner_zero_left] at h
  exact Q4 0 h
 have b8:∀x y:ℝ²,⟪y-x,c⟫_ℝ=-⟪x-y,c⟫_ℝ:=by
  intro x y
  rw[←inner_neg_left,neg_sub]
 have d1:0<⟪b-a,c⟫_ℝ:=by
  rw[b8]
  linarith
 have d2:0<⟪b'-a,c⟫_ℝ:=by
  rw[b8]
  linarith
 have d3:0<⟪b-a',c⟫_ℝ:=by
  rw[b8]
  linarith
 have d4:0<⟪b'-a',c⟫_ℝ:=by
  rw[b8]
  linarith
 have u1:0<⟪b-a,a'-a⟫_ℝ:=
  inPOD2 m5 (by rw [dist_comm];exact h3) (a5 c1)
 have u2:0<⟪b'-a,a'-a⟫_ℝ:=
  inPOD2 m5 (by rw [dist_comm];exact h4) (a5 c2)
 have u3:⟪b-a',a'-a⟫_ℝ<0:=by
  have h:=inPOD2 (x:=a') (y:=a) (z:=b) (D:=D)
   (by rw [dist_comm];exact m5)
   (by rw [dist_comm];exact h1) (a5 c3)
  rw[←neg_sub a' a,inner_neg_right] at h
  linarith
 have u4:⟪b'-a',a'-a⟫_ℝ<0:=by
  have h:=inPOD2 (x:=a') (y:=a) (z:=b') (D:=D)
   (by rw [dist_comm];exact m5)
   (by rw [dist_comm];exact h2) (a5 c4)
  rw[←neg_sub a' a,inner_neg_right] at h
  linarith
 have w1:⟪b-a,b'-b⟫_ℝ<0:=by
  have h:=inPOD2 (x:=b) (y:=b') (z:=a) o8 h2 (a5 c1).symm
  rw[←neg_sub b a,inner_neg_left] at h
  linarith
 have w3:⟪b-a',b'-b⟫_ℝ<0:=by
  have h:=inPOD2 (x:=b) (y:=b') (z:=a') o8 h4 (a5 c3).symm
  rw[←neg_sub b a',inner_neg_left] at h
  linarith
 have w2:0<⟪b'-a,b'-b⟫_ℝ:=by
  have h:=inPOD2 (x:=b') (y:=b) (z:=a) (D:=D)
   (by rw [dist_comm];exact o8)
   h1 (a5 c2).symm
  rw[←neg_sub b' a,←neg_sub b' b,X5] at h
  exact h
 have w4:0<⟪b'-a',b'-b⟫_ℝ:=by
  have h:=inPOD2 (x:=b') (y:=b) (z:=a') (D:=D)
   (by rw [dist_comm];exact o8)
   h3 (a5 c4).symm
  rw[←neg_sub b' a',←neg_sub b' b,X5] at h
  exact h
 have hP1:0<((b-a) 0*(b'-a') 1-(b-a) 1*(b'-a') 0) *
   ((a'-a) 0*c 1-(a'-a) 1*c 0):=by
  rw[←inMIS]
  nlinarith[mulPos u1 d4,mulPos (Xu.mpr u4) d1]
 have hP2:0<((b'-a) 0*(b-a') 1-(b'-a) 1*(b-a') 0) *
   ((a'-a) 0*c 1-(a'-a) 1*c 0):=by
  rw[←inMIS]
  nlinarith[mulPos u2 d3,mulPos (Xu.mpr u3) d2]
 have hQ1:0<((b'-a') 0*(b-a) 1-(b'-a') 1*(b-a) 0) *
   ((b'-b) 0*c 1-(b'-b) 1*c 0):=by
  rw[←inMIS]
  nlinarith[mulPos w4 d1,mulPos (Xu.mpr w1) d4]
 have hQ2:0<((b'-a) 0*(b-a') 1-(b'-a) 1*(b-a') 0) *
   ((b'-b) 0*c 1-(b'-b) 1*c 0):=by
  rw[←inMIS]
  nlinarith[mulPos w2 d3,mulPos (Xu.mpr w3) d2]
 have key:=mulPos hP1 hQ2
 have key':=mulPos hP2 hQ1
 nlinarith[key,key']
/-- The plane as the complex numbers. (N. Stewart, `toC`, Erdos99Proof/Core01.lean.) -/
noncomputable def toC:ℝ² ≃ₗᵢ[ℝ] ℂ:=Complex.orthonormalBasisOneI.repr.symm
/-- A hull vertex of `X` gives an extreme point of the convex hull of the image of `X` in the
complex numbers. (N. Stewart, `isHV_toC`, Erdos99Proof/Core03.lean.) -/
lemma isHTC {X:Finset ℝ²} {x:ℝ²} (hx:x∈Erdos99.hullVertices X):
  E99.Release.IsHV (X.image toC) (toC x):=by
 have el:=(meHV.mp hx).2
 have h1:toC x∈toC '' extremePoints ℝ (convexHull ℝ (X:Set ℝ²)):=⟨x,el,rfl⟩
 have e:toC '' convexHull ℝ (X:Set ℝ²)=convexHull ℝ (toC '' (X:Set ℝ²)):=
  LinearMap.image_convexHull toC.toLinearEquiv.toLinearMap _
 rw[image_extremePoints,e] at h1
 rw[E99.Release.IsHV,Finset.coe_image]
 exact h1
/-- Two complex numbers are related if they are equal or are the images of two points of `X`
joined by a path in the unit graph of `X`. (N. Stewart, `contactRel`,
Erdos99Proof/Core03.lean.) -/
def coR (X:Finset ℝ²) (z w:ℂ):Prop:=
 z=w∨∃(hp:toC.symm z∈X) (hq:toC.symm w∈X),
  (Erdos99.contactGraph X).Reachable ⟨toC.symm z,hp⟩ ⟨toC.symm w,hq⟩
/-- **S6 of the project log E-02** (release direction). Let `X` be a non-empty finite set of the plane
with all distances between distinct points at least `1` whose unit graph is not connected. Then
there are a non-empty subset `T` of `X` closed under unit adjacency, a point of `X` outside `T`
and a vector `c ≠ 0` such that `⟪p - q, c⟫ < 0` for all hull vertices `p ∈ T` and `q ∉ T` of
`X`. This is `E99.Release.exists_release_C` (N. Stewart) carried from the complex numbers to
the plane; the proof follows the first part of the proof of his
`contactGraph_connected_of_optimal` (Erdos99Proof/Core03.lean). -/
theorem exR {X:Finset ℝ²} (hX:∀x∈X,∀y∈X,x≠y→1≤ dist x y)
  (a5:X.Nonempty) (b5:¬(Erdos99.contactGraph X).Connected):
  ∃T:Finset ℝ²,T⊆X∧(∀p∈T,∀q∈X,dist p q=1→ q∈T)∧T.Nonempty ∧
   (∃q∈X,q∉T)∧∃c:ℝ²,c≠0 ∧
    ∀p∈T,∀q∈X,q∉T→ p∈Erdos99.hullVertices X→ q∈Erdos99.hullVertices X →
     ⟪p-q,c⟫_ℝ<0:=by
 classical
 have b29:¬(Erdos99.contactGraph X).Preconnected:=fun h =>
  b5 ((SimpleGraph.connected_iff _).mpr ⟨h,⟨⟨a5.choose,a5.choose_spec⟩⟩⟩)
 obtain ⟨u0,v0,hnr⟩:∃u0 v0:X,¬(Erdos99.contactGraph X).Reachable u0 v0:=by
  by_contra h
  exact b29 λ u v↦ by_contra λ hr↦ h ⟨u,v,hr⟩
 set Y:=X.image toC with ym
 have cd:∀z,z∈Y↔toC.symm z∈X:=by
  intro z
  rw[ym,Finset.mem_image]
  constructor
  ·rintro ⟨x,hx,rfl⟩
   simpa using hx
  ·intro h
   exact ⟨_,h,by simp⟩
 have c5:∀x∈Y,∀y∈Y,x≠y→1≤ dist x y:=by
  intro x hx y hy a7
  have aq:toC.symm x≠toC.symm y:=fun h=>a7 (toC.symm.injective h)
  have h:=hX _ ((cd x).1 hx) _ ((cd y).1 hy) aq
  rwa [Xt] at h
 set R:=coR X with hR
 have ib:∀z,R z z:=fun z=>Or.inl rfl
 have ce:∀z w,R z w→ R w z:=by
  rintro z w (rfl | ⟨hp,hq,h⟩)
  ·exact Or.inl rfl
  ·exact Or.inr ⟨hq,hp,h.symm⟩
 have v2:∀z w v,R z w→ R w v→ R z v:=by
  rintro z w v (rfl | ⟨hp,hq,h⟩) h2
  ·exact h2
  rcases h2 with rfl | ⟨tp,hr,h'⟩
  ·exact Or.inr ⟨hp,hq,h⟩
  ·exact Or.inr ⟨hp,hr,h.trans h'⟩
 have oy:∀x∈Y,∀y∈Y,R x y→∃P':List ℂ,(∀z∈x :: P',z∈Y∧R x z) ∧
   (x :: P').getLast (by simp)=y∧(x :: P').IsChain (λ a b↦ dist a b=1):=by
  rintro x hx y hy (rfl | ⟨hp,hq,⟨w⟩⟩)
  ·exact ⟨[],λ z hz↦ by
    simp only[Zi] at hz
    subst hz
    exact ⟨hx,ib _⟩,rfl,List.isChain_singleton _⟩
  set f:X→ℂ:=fun v=>toC v.1 with hf
  have hfx:f ⟨toC.symm x,hp⟩=x:=by simp [hf]
  have vh:f ⟨toC.symm y,hq⟩=y:=by simp [hf]
  have d9:w.support.map f=x :: w.support.tail.map f:=by
   conv_lhs=>rw [←w.cons_tail_support]
   rw[List.map_cons,hfx]
  refine ⟨w.support.tail.map f,?_,?_,?_⟩
  ·intro z hz
   rw[←d9,List.mem_map] at hz
   obtain ⟨v,hv,rfl⟩:=hz
   refine ⟨(cd _).2 (by simp [hf]),Or.inr ⟨hp,by simp [hf],?_⟩⟩
   have hr:=(w.takeUntil v hv).reachable
   convert hr using 2
   simp[hf]
  ·have:(w.support.map f).getLast (by simp)=y:=by
    rw[List.getLast_map,w.getLast_support,vh]
   simp only[d9] at this
   exact this
  ·rw [←d9,List.isChain_map]
   refine w.isChain_adj_support.imp λ a b a6↦ ?_
   have:dist (a:ℝ²) b=1:=a6
   simpa[hf,Xt] using this
 have nj:∃x∈Y,∃y∈Y,¬R x y:=by
  refine ⟨toC u0.1,(cd _).2 (by simp),toC v0.1,(cd _).2 (by simp),?_⟩
  rintro (h | ⟨hp,hq,h⟩)
  ·apply hnr
   have:u0=v0:=Subtype.ext (toC.injective h)
   rw[this]
  ·apply hnr
   convert h using 2<;>simp
 obtain ⟨S,hSY,hScl,⟨s0,k0⟩,⟨q0,bn,b28⟩,c,hc,hcS⟩:=
  E99.Release.exists_release_C Y c5 R ib ce v2 oy nj
 have hT:∀p:ℝ²,p∈X.filter (λ p↦ toC p∈S)↔p∈X∧toC p∈S:=
  λ p↦ mem_filter
 refine ⟨X.filter (λ p↦ toC p∈S),QR _ _,?_,?_,?_,toC.symm c,
  ?_,?_⟩
 ·intro p hp q hq a8
  obtain ⟨tt,c8⟩:=(hT p).1 hp
  refine (hT q).2 ⟨hq,hScl _ c8 _ ((cd _).2 (by simpa using hq))
   (Or.inr ⟨by simpa using tt,by simpa using hq,?_⟩)⟩
  have ws:(Erdos99.contactGraph X).Adj ⟨p,tt⟩ ⟨q,hq⟩:=a8
  convert ws.reachable using 2<;>simp
 ·exact ⟨toC.symm s0,(hT _).2 ⟨(cd _).1 (hSY k0),by simpa using k0⟩⟩
 ·exact ⟨toC.symm q0,(cd _).1 bn,λ h↦ b28 (by simpa using ((hT _).1 h).2)⟩
 ·simpa using hc
 ·intro p hp q hq n7 w5 df
  obtain ⟨tt,c8⟩:=(hT p).1 hp
  have d8:toC q∉S:=fun h=>n7 ((hT q).2 ⟨hq,h⟩)
  have:=hcS _ c8 _ ((cd _).2 (by simpa using hq)) d8 (isHTC w5) (isHTC df)
  rw[←LinearIsometryEquiv.inner_map_map toC,map_sub,LinearIsometryEquiv.apply_symm_apply,
   Complex.inner,QO]
  exact this
theorem skeleton_connected {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A):
  (Erdos99.contactGraph (skeleton A)).Connected:=by
 classical
 by_contra b5
 have hD5:0< diam (A:Set ℝ²):=Qt one_pos (onLD hA.1.2.1)
 have o1:∀x∈A,∀y∈A,dist x y≤ diam (A:Set ℝ²):=fun x hx y hy =>
  Qn A.finite_toSet.isBounded (Qp.mpr hx) (Qp.mpr hy)
 obtain ⟨p₀,dg,q₀,bl,ao⟩:=hA.1.2.1.2
 have a5:(skeleton A).Nonempty:=⟨p₀,(meSOD2 dg bl ao).1⟩
 obtain ⟨T,hTY,xg,⟨t₀,or⟩,⟨s₀,hs₀,su⟩,c,hc,bh⟩:=
  exR (skIS hA.1) a5 b5
 have qd:∀p∈T,p∈A:=fun p hp=>skS A (hTY hp)
 have dq:∀p∈A,∀q∈A,dist p q=1→(p∈T↔q∈T):=by
  intro p hp q hq a8
  obtain ⟨c8,d8⟩:=meSOD2 hp hq a8
  exact ⟨λ h↦ xg p h q d8 a8,λ h↦ xg q h p c8 (by rw [dist_comm];exact a8)⟩
 have hv:=peS hA (λ x↦ if x∈T then c else 0) (by
  intro p hp q hq a8
  have h:(if p∈T then c else 0)=if q∈T then c else 0:=by
   by_cases m4:p∈T
   ·rw [Q5 m4,Q5 ((dq p hp q hq a8).mp m4)]
   ·rw [Qw m4,Qw (λ h↦ m4 ((dq p hp q hq a8).mpr h))]
  rw[h,sub_self,inner_zero_right]) (by
  intro p hp q hq a8
  obtain ⟨c8,d8⟩:=meSOD hA hp hq a8
  have w5:p∈Erdos99.hullVertices (skeleton A):=
   (meHVS2 hA).mpr ⟨hp,q,hq,a8⟩
  have df:q∈Erdos99.hullVertices (skeleton A):=
   (meHVS2 hA).mpr ⟨hq,p,hp,by rw [dist_comm];exact a8⟩
  by_cases m4:p∈T
  ·by_cases n7:q∈T
   ·left
    rw[Q5 m4,Q5 n7]
   ·right
    rw[Q5 m4,Qw n7,sub_zero]
    exact bh p m4 q d8 n7 w5 df
  ·by_cases n7:q∈T
   ·right
    rw[Qw m4,Q5 n7,zero_sub,inner_neg_right,←inner_neg_left,neg_sub]
    exact bh q n7 p c8 m4 df w5
   ·left
    rw[Qw m4,Qw n7])
 have hd4:∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²)→(p∈T↔q∈T):=by
  intro p hp q hq a8
  have h:=hv.2 p hp q hq a8
  by_cases m4:p∈T
  ·by_cases n7:q∈T
   ·exact ⟨λ _↦ n7,λ _↦ m4⟩
   ·rw [Q5 m4,Qw n7] at h
    exact absurd h hc
  ·by_cases n7:q∈T
   ·rw [Qw m4,Q5 n7] at h
    exact absurd h.symm hc
   ·exact ⟨λ h'↦ absurd h' m4,λ h'↦ absurd h' n7⟩
 obtain ⟨t₁,b05,zy⟩:=exUNO (hTY or)
 have b06:=qd t₀ or
 obtain ⟨a,pz,a',fs,jf⟩:=exDPO hA
  (S:=T) (λ p hp↦ qd p hp) (λ p hp q hq a8↦ (dq p (qd p hp) q hq a8).mp hp)
  ⟨t₀,or,t₁,(dq t₀ b06 t₁ (skS A b05) zy).mp or,zy⟩
 have ky:=qd a pz
 have wx:a'∈T:=(hd4 a ky a' fs jf).mp pz
 obtain ⟨s₁,hsS,hs₁⟩:=exUNO hs₀
 have b11:=skS A hs₀
 have b10:=skS A hsS
 have hU:∀p:ℝ²,p∈(skeleton A).filter (λ p↦ p∉T)↔p∈skeleton A∧p∉T:=
  λ p↦ mem_filter
 obtain ⟨b,pu,b',cs,fo⟩:=exDPO hA
  (S:=(skeleton A).filter (λ p↦ p∉T))
  (λ p hp↦ skS A ((hU p).1 hp).1)
  (λ   p hp q hq a8↦ by
   obtain ⟨c8,m4⟩:=(hU p).1 hp
   have ox:=skS A c8
   exact (hU q).2 ⟨(meSOD2 ox hq a8).2,
    λ h↦ m4 ((dq p ox q hq a8).mpr h)⟩)
  ⟨s₀,(hU s₀).2 ⟨hs₀,su⟩,s₁,(hU s₁).2 ⟨hsS,
   λ h↦ su ((dq s₀ b11 s₁ b10 hs₁).mpr h)⟩,hs₁⟩
 obtain ⟨j6,ab⟩:=(hU b).1 pu
 have cb:=skS A j6
 have wk:b'∉T:=fun h=>ab ((hd4 b cb b' cs fo).mpr h)
 have wm:b'∈skeleton A:=(meSOD hA cb cs fo).2
 have haH:a∈Erdos99.hullVertices (skeleton A):=
  (meHVS2 hA).mpr ⟨ky,a',fs,jf⟩
 have wy:a'∈Erdos99.hullVertices (skeleton A):=
  (meHVS2 hA).mpr ⟨fs,a,ky,by rw [dist_comm];exact jf⟩
 have hbH:b∈Erdos99.hullVertices (skeleton A):=
  (meHVS2 hA).mpr ⟨cb,b',cs,fo⟩
 have wo:b'∈Erdos99.hullVertices (skeleton A):=
  (meHVS2 hA).mpr ⟨cs,b,cb,by rw [dist_comm];exact fo⟩
 exact noSD jf fo (o1 a ky b cb) (o1 a ky b' cs)
  (o1 a' fs b cb) (o1 a' fs b' cs)
  (bh a pz b j6 ab haH hbH) (bh a pz b' wm wk haH wo)
  (bh a' wx b j6 ab wy hbH) (bh a' wx b' wm wk wy wo)
lemma mkMUE {X:Finset ℝ²} {p q:ℝ²}:
  s(p,q)∈Erdos99.unitEdges X↔p∈X∧q∈X∧dist p q=1:=by
 simp only[Erdos99.unitEdges,Finset.mem_image,mem_filter,mem_product]
 constructor
 ·rintro ⟨z,⟨⟨h1,h2⟩,h3⟩,hz⟩
  rcases Sym2.eq_iff.mp hz with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·exact ⟨h1,h2,h3⟩
  ·exact ⟨h2,h1,(dist_comm _ _).trans h3⟩
 ·rintro ⟨hp,hq,a8⟩
  exact ⟨(p,q),⟨⟨hp,hq⟩,a8⟩,rfl⟩
noncomputable def edFS2:Sym2 ℝ²→((ℝ²→ℝ²) →ₗ[ℝ] ℝ):=
 Sym2.lift ⟨λ p q↦ edF p q,λ p q↦ LinearMap.ext λ v↦ edFS q p v⟩
lemma edFSM (p q:ℝ²) (v:ℝ²→ℝ²):
  edFS2 s(p,q) v=⟪p-q,v p-v q⟫_ℝ:=by
 rw[edFS2,XG]
 exact edFA p q v
lemma mkMDP {X:Finset ℝ²} {p q:ℝ²} (hp:p∈X) (hq:q∈X) (a5:p≠q)
  (a8:dist p q=Erdos99.diam X):s(p,q)∈Erdos99.diamPairs X:=by
 simp only[Erdos99.diamPairs,Finset.mem_image,mem_filter,mem_product]
 exact ⟨(p,q),⟨⟨hp,hq⟩,a5,a8⟩,rfl⟩
def IsF (A:Finset ℝ²) (v:ℝ²→ℝ²):Prop:=
 (∀p∈A,∀q∈A,dist p q=1→⟪p-q,v p-v q⟫_ℝ=0) ∧
  ∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²)→⟪p-q,v p-v q⟫_ℝ=0
/-- `A` has a strict equilibrium stress in pointwise form: there are symmetric weights
`lam, mu ≥ 0` on the pairs of points, `lam x y = 0` unless `dist x y = 1`, `mu x y = 0` unless
`dist x y = diam A`, with `lam > 0` on the unit pairs of `A` and `mu > 0` on the diametral pairs
of `A`, such that at every point `x` of `A` the forces balance:
`∑ y ∈ A, lam x y • (x - y) = ∑ y ∈ A, mu x y • (x - y)`. The first seven conditions are the
hypotheses of N. Stewart's theorem `stress_sign` for the set `A`. This file does not derive
`HasPointwiseStress A`. -/
def HasPointwiseStress (A:Finset ℝ²):Prop:=
 ∃lam mu:ℝ²→ℝ²→ℝ,
  (∀x y,0≤ lam x y)∧(∀x y,0≤ mu x y) ∧
  (∀x y,lam x y=lam y x)∧(∀x y,mu x y=mu y x) ∧
  (∀x y,dist x y≠1→ lam x y=0) ∧
  (∀x y,dist x y≠diam (A:Set ℝ²)→ mu x y=0) ∧
  (∀x∈A,∀y∈A,dist x y=1→0< lam x y) ∧
  (∀x∈A,∀y∈A,dist x y=diam (A:Set ℝ²)→0< mu x y) ∧
  ∀x∈A,∑y∈A,lam x y•(x-y)=∑y∈A,mu x y•(x-y)
/-- The conclusion of N. Stewart's theorem `stress_sign` (Erdos-99-Partial, Core02.lean) for the
set `A`, word for word: for every equilibrium stress `lam, mu` of `A` and every field `z`,
`∑ mu x y * ‖z x - z y‖ ^ 2 ≤ ∑ lam x y * ‖z x - z y‖ ^ 2`. Stewart's theorem gives it for every
separated set that is not collinear. This file does not derive `StressSign A`. -/
def StressSign (A:Finset ℝ²):Prop:=
 ∀lam mu:ℝ²→ℝ²→ℝ,(∀x y,0≤ lam x y)→(∀x y,0≤ mu x y) →
  (∀x y,lam x y=lam y x)→(∀x y,mu x y=mu y x) →
  (∀x y,dist x y≠1→ lam x y=0) →
  (∀x y,dist x y≠diam (A:Set ℝ²)→ mu x y=0) →
  (∀x∈A,∑y∈A,lam x y•(x-y)=∑y∈A,mu x y•(x-y)) →
  ∀z:ℝ²→ℝ²,∑x∈A,∑y∈A,mu x y*‖z x-z y‖^2 ≤
   ∑x∈A,∑y∈A,lam x y*‖z x-z y‖^2
/-- The conclusion of N. Stewart's theorem `secondOrder_extension` (Erdos-99-Partial,
Core02.lean) for the set `A`, word for word, with his definition `HasSecondOrderExtension`
written out: every field `v` whose products are `≥ 0` on the unit pairs and `≤ 0` on the
diametral pairs is, up to an error `M * t ^ 2`, the velocity of a family `z` of displacements
that keeps the unit pairs at distance `≥ 1` and the diametral pairs at distance `≤ diam A`.
Stewart's theorem gives it for every separated set that is not collinear. This file does not
derive `SecondOrderExtension A`. -/
def SecondOrderExtension (A:Finset ℝ²):Prop:=
 ∀v:ℝ²→ℝ²,
  (∀x∈A,∀y∈A,dist x y=1→0≤⟪x-y,v x-v y⟫_ℝ) →
  (∀x∈A,∀y∈A,dist x y=diam (A:Set ℝ²)→⟪x-y,v x-v y⟫_ℝ≤0) →
  ∃M δ:ℝ,0<δ∧∀t∈Set.Ioo (0:ℝ) δ,∃z:ℝ²→ℝ²,
   (∀x∈A,‖z x-t•v x‖≤ M*t^2) ∧
   (∀x∈A,∀y∈A,dist x y=1→1≤ dist (x+z x) (y+z y)) ∧
   (∀x∈A,∀y∈A,dist x y=diam (A:Set ℝ²) →
    dist (x+z x) (y+z y)≤ diam (A:Set ℝ²))
lemma leZOF {a C δ:ℝ} (hδ:0<δ)
  (h:∀t:ℝ,0< t→ t<δ→ a≤ C*t):a≤0:=by
 by_contra b8
 have ha:0< a:=not_le.mp b8
 have hC:0< max C 1:=Qt one_pos (ZI C 1)
 have hC':max C 1≠0:=hC.ne'
 have b4:0< min (δ/2) (a/(2*max C 1)):=
  Z6 (half_pos hδ) (Q8 ha (mulPos two_pos hC))
 have d7:min (δ/2) (a/(2*max C 1))<δ:=
  lt_of_le_of_lt (QA _ _) (half_lt_self hδ)
 have h1:=h _ b4 d7
 have h2:C*min (δ/2) (a/(2*max C 1))≤ max C 1*min (δ/2) (a/(2*max C 1)):=
  mulLeR (Zj C 1) b4.le
 have h3:max C 1*min (δ/2) (a/(2*max C 1))≤ max C 1*(a/(2*max C 1)):=
  mulLeL (Qz _ _) hC.le
 have h4:max C 1*(a/(2*max C 1))=a/2:=by
  field_simp
 linarith
lemma eqZOQ {b c:ℝ} (h:∀s:ℝ,0≤ s*(2*b)+s^2*c):
  b=0:=by
 have b6:0< |c|+1:=by positivity
 have b4:0<(|c|+1)⁻¹:=inv_pos.mpr b6
 have d7:(|c|+1)⁻¹*(|c|+1)=1:=inv_mul_cancel₀ b6.ne'
 have h1:=h (-b*(|c|+1)⁻¹)
 have h3:(-b*(|c|+1)⁻¹)^2*c≤(-b*(|c|+1)⁻¹)^2*|c|:=
  mulLeL (QH c) (Qe _)
 have key:(-b*(|c|+1)⁻¹)*(2*b)+(-b*(|c|+1)⁻¹)^2*|c| =
   -((|c|+1)⁻¹*b^2*(1+(|c|+1)⁻¹)):=by
  linear_combination (b^2*(|c|+1)⁻¹)*d7
 by_contra hb
 have fp:0< b^2:=Qo (Qe b) (Ne.symm (Z4 2 hb))
 have h4:0<(|c|+1)⁻¹*b^2*(1+(|c|+1)⁻¹):=
  mulPos (mulPos b4 fp) (by linarith)
 linarith
noncomputable def sF (A:Finset ℝ²) (ω:ℝ²→ℝ²→ℝ) (z w:ℝ²→ℝ²):ℝ:=
 ∑p∈A ×ˢ A,ω p.1 p.2*⟪z p.1-z p.2,w p.1-w p.2⟫_ℝ
lemma stFAS (A:Finset ℝ²) (ω:ℝ²→ℝ²→ℝ) (z w:ℝ²→ℝ²) (s:ℝ):
  sF A ω (z+s•w) (z+s•w) =
   sF A ω z z+(s*(2*sF A ω z w)+s^2*sF A ω w w):=by
 unfold sF
 simp only[mul_sum,←sum_add_distrib]
 refine Qa rfl λ p _↦ ?_
 have h1:(z+s•w) p.1-(z+s•w) p.2=(z p.1-z p.2)+s•(w p.1-w p.2):=by
  simp only[Pi.add_apply,Pi.smul_apply,Xd]
  abel
 rw[h1]
 simp only[ipAddL,ipAddR,ipSmL,real_inner_smul_right]
 rw[ipComm (z p.1-z p.2) (w p.1-w p.2)]
 ring
lemma stFEZ {A:Finset ℝ²} {ω:ℝ²→ℝ²→ℝ}
  (ew:∀z:ℝ²→ℝ²,0≤ sF A ω z z) {z:ℝ²→ℝ²}
  (hz:sF A ω z z=0) (w:ℝ²→ℝ²):sF A ω z w=0:=by
 refine eqZOQ (c:=sF A ω w w) λ s↦ ?_
 have h:=ew (z+s•w)
 rw[stFAS,hz,zero_add] at h
 exact h
lemma suSIE {A:Finset ℝ²} {ω:ℝ²→ℝ²→ℝ} (ak:∀x y,ω x y=ω y x)
  (b9:∀x∈A,∑y∈A,ω x y•(x-y)=0) (z:ℝ²→ℝ²):
  ∑p∈A ×ˢ A,ω p.1 p.2*⟪p.1-p.2,z p.1-z p.2⟫_ℝ=0:=by
 have hx:∀x∈A,∑y∈A,ω x y*⟪x-y,z x⟫_ℝ=0:=by
  intro x hx
  have h:=congrArg (λ u:ℝ²↦ ⟪u,z x⟫_ℝ) (b9 x hx)
  simp only[sum_inner,ipSmL,inner_zero_left] at h
  exact h
 have h1:∑p∈A ×ˢ A,ω p.1 p.2*⟪p.1-p.2,z p.1⟫_ℝ=0:=by
  rw[sum_product]
  exact QJ λ x q7↦ hx x q7
 have h2:∑p∈A ×ˢ A,ω p.1 p.2*⟪p.1-p.2,z p.2⟫_ℝ=0:=by
  rw[Finset.sum_product_right]
  refine QJ λ y hy↦ ?_
  have h:=hx y hy
  have h':∑x∈A,ω x y*⟪x-y,z y⟫_ℝ=-∑x∈A,ω y x*⟪y-x,z y⟫_ℝ:=by
   rw[←sum_neg_distrib]
   refine Qa rfl λ x _↦ ?_
   rw[ak x y,←neg_sub y x,inner_neg_left,mul_neg]
  rw[h] at h'
  rw[neg_zero] at h'
  exact h'
 have h3:∑p∈A ×ˢ A,ω p.1 p.2*⟪p.1-p.2,z p.1-z p.2⟫_ℝ =
   ∑p∈A ×ˢ A,ω p.1 p.2*⟪p.1-p.2,z p.1⟫_ℝ -
    ∑p∈A ×ˢ A,ω p.1 p.2*⟪p.1-p.2,z p.2⟫_ℝ:=by
  rw[←sum_sub_distrib]
  exact Qa rfl λ p _↦ by rw [ipSubR,mul_sub]
 rw[h3,h1,h2,sub_zero]
lemma suETM {α:Type*} (E:Finset (α×α)) (T:Finset (Sym2 α))
  (hT:∀e:Sym2 α,e∈T↔∃z∈E,s(z.1,z.2)=e)
  (v9:∀z∈E,z.swap∈E) (a5:∀z∈E,z.1≠z.2) (f:Sym2 α→ℝ):
  ∑z∈E,f s(z.1,z.2)=2*∑e∈T,f e:=by
 classical
 have hTE:T=E.image (λ z:α×α↦ s(z.1,z.2)):=by
  ext e
  rw[hT,Finset.mem_image]
 rw[hTE,mul_sum]
 symm
 refine Finset.sum_image' (λ z:α×α↦ f s(z.1,z.2)) λ z hz↦ ?_
 have hf8:∀inst:DecidablePred λ j:α×α↦ s(j.1,j.2)=s(z.1,z.2),
   @Finset.filter _ (λ j:α×α↦ s(j.1,j.2)=s(z.1,z.2)) inst E={z,z.swap}:=by
  intro inst
  ext j
  rw[mem_filter,Finset.mem_insert,Finset.mem_singleton,Sym2.eq_iff]
  constructor
  ·rintro ⟨-,h | h⟩
   ·exact Or.inl (Prod.ext h.1 h.2)
   ·exact Or.inr (Prod.ext h.1 h.2)
  ·rintro (h | h)
   ·rw [h]
    exact ⟨hz,Or.inl ⟨rfl,rfl⟩⟩
   ·rw [h]
    exact ⟨v9 z hz,Or.inr ⟨rfl,rfl⟩⟩
 have oe:z≠z.swap:=fun h=>a5 z hz (congrArg Prod.fst h)
 have h2:s(z.swap.1,z.swap.2)=s(z.1,z.2):=Sym2.eq_swap
 rw[hf8,sum_pair oe,h2]
 ring
noncomputable def qT:ℝ² →ₗ[ℝ] ℝ² where
 toFun x:=!₂[-x 1,x 0]
 map_add' x y:=by
  ext i
  fin_cases i<;>simp [add_comm]
 map_smul' c x:=by
  ext i
  fin_cases i<;>simp
lemma quTAZ (x:ℝ²):qT x 0=-x 1:=rfl
lemma quTAO (x:ℝ²):qT x 1=x 0:=rfl
lemma inQTI (d y x:ℝ²):
  ⟪d,d⟫_ℝ *⟪y,qT x⟫_ℝ =
   ⟪d,y⟫_ℝ *⟪d,qT x⟫_ℝ-⟪d,qT y⟫_ℝ *⟪d,x⟫_ℝ:=by
 simp only[inEC2,quTAZ,quTAO]
 ring
lemma eqZOI {d y:ℝ²} (hd:d≠0) (h1:⟪d,y⟫_ℝ=0)
  (h2:⟪d,qT y⟫_ℝ=0):y=0:=by
 have bz:0<⟪d,d⟫_ℝ:=by
  rw[ipSelf]
  exact Wl (normPos.mpr hd) 2
 rw[inEC2] at h1 h2 bz
 rw[quTAZ,quTAO] at h2
 have v5:y 0=0:=by
  have h:(d 0*d 0+d 1*d 1)*y 0=0:=by
   linear_combination d 0*h1+d 1*h2
  exact (Qk.mp h).resolve_left bz.ne'
 have cz:y 1=0:=by
  have h:(d 0*d 0+d 1*d 1)*y 1=0:=by
   linear_combination d 1*h1-d 0*h2
  exact (Qk.mp h).resolve_left bz.ne'
 ext i
 fin_cases i
 ·exact v5
 ·exact cz
noncomputable def tuFS (e:Sym2 ℝ²):(ℝ²→ℝ²) →ₗ[ℝ] ℝ:=
 (edFS2 e).comp (qT.compLeft ℝ²)
lemma tuFSM (p q:ℝ²) (v:ℝ²→ℝ²):
  tuFS s(p,q) v=⟪p-q,qT (v p-v q)⟫_ℝ:=by
 rw[tuFS,LinearMap.comp_apply,edFSM,map_sub qT (v p) (v q)]
 rfl
lemma meDPI {X:Finset ℝ²} {e:Sym2 ℝ²}:
  e∈Erdos99.diamPairs X↔∃z:ℝ²×ℝ²,
   ((z.1∈X∧z.2∈X)∧z.1≠z.2∧dist z.1 z.2=diam (X:Set ℝ²))∧s(z.1,z.2)=e:=by
 have h:e∈Erdos99.diamPairs X↔∃z:ℝ²×ℝ²,
   ((z.1∈X∧z.2∈X)∧z.1≠z.2∧dist z.1 z.2=Erdos99.diam X)∧s(z.1,z.2)=e:=by
  simp only[Erdos99.diamPairs,Finset.mem_image,mem_filter,mem_product]
 exact h
lemma twMSU {A:Finset ℝ²} {lam:ℝ²→ℝ²→ℝ} {c:Sym2 ℝ²→ℝ}
  (hc:∀p q,c s(p,q)=lam p q) (g3:∀x y,dist x y≠1→ lam x y=0)
  {f:ℝ²→ℝ²} (hf:∀p∈A,∀q∈A,dist p q=1→⟪p-q,f p-f q⟫_ℝ=0)
  (g:ℝ²→ℝ²):
  2*∑e∈Erdos99.unitEdges A,-c e*tuFS e f*edFS2 e g =
   ∑z∈A ×ˢ A,lam z.1 z.2 *
    ⟪f z.1-f z.2,qT (g z.1)-qT (g z.2)⟫_ℝ:=by
 classical
 have c6:=suETM
  ((A ×ˢ A).filter (λ z:ℝ²×ℝ²↦ dist z.1 z.2=1)) (Erdos99.unitEdges A)
  (λ e↦ by
   simp only[Erdos99.unitEdges,Finset.mem_image,mem_filter,mem_product])
  (λ   z hz↦ by
   obtain ⟨m9,g1⟩:=Qv.mp hz
   obtain ⟨h1,h2⟩:=Qr.mp m9
   exact Qv.mpr
    ⟨Qr.mpr ⟨h2,h1⟩,(dist_comm _ _).trans g1⟩)
  (λ z hz h↦ by
   have g1:=(Qv.mp hz).2
   rw[h,Q3] at g1
   exact QN g1)
  (λ e↦ -c e*tuFS e f*edFS2 e g)
 have vl:∑z∈A ×ˢ A,lam z.1 z.2 *
    ⟪f z.1-f z.2,qT (g z.1)-qT (g z.2)⟫_ℝ =
   ∑z∈(A ×ˢ A).filter (λ z:ℝ²×ℝ²↦ dist z.1 z.2=1),lam z.1 z.2 *
    ⟪f z.1-f z.2,qT (g z.1)-qT (g z.2)⟫_ℝ:=by
  refine (XA λ z _ a5↦ ?_).symm
  by_contra h1
  exact a5 (by rw [g3 z.1 z.2 h1,zero_mul])
 rw[←c6,vl]
 refine Qa rfl λ z hz↦ ?_
 obtain ⟨m9,g1⟩:=Qv.mp hz
 obtain ⟨mo,mn⟩:=Qr.mp m9
 have kl:=inQTI (z.1-z.2) (f z.1-f z.2) (g z.1-g z.2)
 have bz:⟪z.1-z.2,z.1-z.2⟫_ℝ=1:=by
  rw[ipSelf,←distN,g1,one_pow]
 rw[bz,hf z.1 mo z.2 mn g1,one_mul,zero_mul,zero_sub,
  map_sub qT (g z.1) (g z.2)] at kl
 rw[hc,tuFSM,edFSM,kl]
 ring
lemma twMSD {A:Finset ℝ²} {mu:ℝ²→ℝ²→ℝ} {c:Sym2 ℝ²→ℝ}
  (hc:∀p q,c s(p,q)=mu p q)
  (k3:∀x y,dist x y≠diam (A:Set ℝ²)→ mu x y=0) (hD:0< diam (A:Set ℝ²))
  {f:ℝ²→ℝ²}
  (hf:∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²)→⟪p-q,f p-f q⟫_ℝ=0)
  (g:ℝ²→ℝ²):
  2*∑e∈Erdos99.diamPairs A,
    c e/diam (A:Set ℝ²)^2*tuFS e f*edFS2 e g =
   -∑z∈A ×ˢ A,mu z.1 z.2 *
    ⟪f z.1-f z.2,qT (g z.1)-qT (g z.2)⟫_ℝ:=by
 classical
 have c6:=suETM
  ((A ×ˢ A).filter (λ z:ℝ²×ℝ²↦ z.1≠z.2∧dist z.1 z.2=diam (A:Set ℝ²)))
  (Erdos99.diamPairs A)
  (λ e↦ by
   rw[meDPI]
   simp only[mem_filter,mem_product])
  (λ   z hz↦ by
   obtain ⟨m9,a5,g1⟩:=Qv.mp hz
   obtain ⟨h1,h2⟩:=Qr.mp m9
   exact Qv.mpr ⟨Qr.mpr ⟨h2,h1⟩,λ h↦ a5 h.symm,
    (dist_comm _ _).trans g1⟩)
  (λ z hz↦ (Qv.mp hz).2.1)
  (λ e↦ c e/diam (A:Set ℝ²)^2*tuFS e f*edFS2 e g)
 have vl:∑z∈A ×ˢ A,-(mu z.1 z.2 *
    ⟪f z.1-f z.2,qT (g z.1)-qT (g z.2)⟫_ℝ) =
   ∑z∈(A ×ˢ A).filter
     (λ z:ℝ²×ℝ²↦ z.1≠z.2∧dist z.1 z.2=diam (A:Set ℝ²)),
    -(mu z.1 z.2*⟪f z.1-f z.2,qT (g z.1)-qT (g z.2)⟫_ℝ):=by
  refine (XA λ z _ a5↦ ?_).symm
  have kg:mu z.1 z.2≠0:=fun h=>a5 (by rw [h,zero_mul,neg_zero])
  have hd:dist z.1 z.2=diam (A:Set ℝ²):=by
   by_contra h1
   exact kg (k3 z.1 z.2 h1)
  refine ⟨λ h↦ ?_,hd⟩
  rw[h,Q3] at hd
  exact hD.ne hd
 rw[←c6,←sum_neg_distrib,vl]
 refine Qa rfl λ z hz↦ ?_
 obtain ⟨m9,-,g1⟩:=Qv.mp hz
 obtain ⟨mo,mn⟩:=Qr.mp m9
 have kl:=inQTI (z.1-z.2) (f z.1-f z.2) (g z.1-g z.2)
 have bz:⟪z.1-z.2,z.1-z.2⟫_ℝ=diam (A:Set ℝ²)^2:=by
  rw[ipSelf,←distN,g1]
 rw[bz,hf z.1 mo z.2 mn g1,zero_mul,zero_sub,
  map_sub qT (g z.1) (g z.2)] at kl
 have hDD:diam (A:Set ℝ²)^2≠0:=Z4 2 hD.ne'
 rw[hc,tuFSM,edFSM,div_mul_eq_mul_div,div_mul_eq_mul_div,div_eq_iff hDD]
 linear_combination mu z.1 z.2*kl
lemma stFSE {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A)
  {ω:ℝ²→ℝ²→ℝ} (ak:∀x y,ω x y=ω y x)
  (d9:∀x y,dist x y≠1→ dist x y≠diam (A:Set ℝ²)→ω x y=0)
  (b9:∀x∈A,∑y∈A,ω x y•(x-y)=0)
  {δ:ℝ} (hδ:IsG A δ) {z:ℝ²→ℝ²} (hz:∀x∈A,‖z x‖<δ/4)
  (hU:∀x∈A,∀y∈A,dist x y=1→1≤ dist (x+z x) (y+z y))
  (hT:∀x∈A,∀y∈A,dist x y=diam (A:Set ℝ²) →
   dist (x+z x) (y+z y)≤ diam (A:Set ℝ²)):
  sF A ω z z=0:=by
 have hD:0< diam (A:Set ℝ²):=Qt one_pos (onLD hA.1.2.1)
 have hf:∀p∈A,dist (p+z p) p<δ/4:=by
  intro p hp
  rw[distN,add_sub_cancel_left]
  exact hz p hp
 have fg:=(locking hA hδ (λ x↦ x+z x) hf).mp
  ⟨λ   p hp q hq a5↦ by
    by_cases h1:dist p q=1
    ·exact hU p hp q hq h1
    ·exact (hδ.onLD3 (f:=fun x=> x+z x) hf hp hq a5 h1).le,
   λ   p hp q hq↦ by
    by_cases a5:p=q
    ·rw [a5,Q3]
     exact hD.le
    ·by_cases h1:dist p q=diam (A:Set ℝ²)
     ·exact hT p hp q hq h1
     ·exact (hδ.diLD (f:=fun x=> x+z x) hf hp hq a5 h1).le⟩
 have hu:∀p∈A,∀q∈A,dist p q=1→ dist (p+z p) (q+z q)=1:=fg.1
 have hd:∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²) →
   dist (p+z p) (q+z q)=diam (A:Set ℝ²):=fg.2
 have jv:∀p∈A ×ˢ A,ω p.1 p.2*⟪z p.1-z p.2,z p.1-z p.2⟫_ℝ =
   -2*(ω p.1 p.2*⟪p.1-p.2,z p.1-z p.2⟫_ℝ):=by
  intro p hp
  obtain ⟨y9,y8⟩:=Qr.mp hp
  by_cases h1:dist p.1 p.2=1∨dist p.1 p.2=diam (A:Set ℝ²)
  ·have w8:dist (p.1+z p.1) (p.2+z p.2)=dist p.1 p.2:=by
    rcases h1 with h1 | h1
    ·rw [h1]
     exact hu p.1 y9 p.2 y8 h1
    ·rw [h1]
     exact hd p.1 y9 p.2 y8 h1
   have j1:‖(p.1-p.2)+(z p.1-z p.2)‖^2=‖p.1-p.2‖^2:=by
    have h2:(p.1-p.2)+(z p.1-z p.2)=(p.1+z p.1)-(p.2+z p.2):=by abel
    rw[h2,←distN,←distN,w8]
   rw[norm_add_sq_real] at j1
   rw[ipSelf]
   linear_combination ω p.1 p.2*j1
  ·have h0:ω p.1 p.2=0:=
    d9 p.1 p.2 (λ h↦ h1 (Or.inl h)) (λ h↦ h1 (Or.inr h))
   rw[h0,zero_mul,zero_mul,mul_zero]
 unfold sF
 rw[Qa rfl jv,←mul_sum,suSIE ak b9 z,
  mul_zero]
lemma stFEA (A:Finset ℝ²) (ω:ℝ²→ℝ²→ℝ) (z v w:ℝ²→ℝ²) (t:ℝ):
  sF A ω z w =
   t*sF A ω v w+sF A ω (λ x↦ z x-t•v x) w:=by
 unfold sF
 rw[mul_sum,←sum_add_distrib]
 refine Qa rfl λ p _↦ ?_
 have h1:z p.1-t•v p.1-(z p.2-t•v p.2) =
   (z p.1-z p.2)-t•(v p.1-v p.2):=by
  rw[Xd]
  abel
 beta_reduce
 rw[h1,ipSubL (z p.1-z p.2) (t•(v p.1-v p.2)) (w p.1-w p.2),
  ipSmL]
 ring
theorem stFFE {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A)
  (p8:SecondOrderExtension A) {ω:ℝ²→ℝ²→ℝ} (ak:∀x y,ω x y=ω y x)
  (d9:∀x y,dist x y≠1→ dist x y≠diam (A:Set ℝ²)→ω x y=0)
  (b9:∀x∈A,∑y∈A,ω x y•(x-y)=0)
  (ew:∀z:ℝ²→ℝ²,0≤ sF A ω z z)
  {v:ℝ²→ℝ²} (hv:IsF A v) (w:ℝ²→ℝ²):sF A ω v w=0:=by
 obtain ⟨M,δ₁,qx,hz⟩:=p8 v (λ x hx y hy a7↦ (hv.1 x hx y hy a7).ge)
  (λ x hx y hy a7↦ (hv.2 x hx y hy a7).le)
 obtain ⟨δ,hδ⟩:=exIG hA.1.2.1.1
 obtain ⟨N,hN⟩:∃N:ℝ,N=∑x∈A,‖v x‖:=⟨_,rfl⟩
 obtain ⟨K,hK⟩:∃K:ℝ,K=∑p∈A ×ˢ A,|ω p.1 p.2| *‖w p.1-w p.2‖:=⟨_,rfl⟩
 have qf:0≤ N:=by
  rw[hN]
  exact Qq λ x _↦ normNN _
 have hc:0< |M|+N+1:=by linarith [Qj M]
 have qw:0< min δ₁ (min 1 (δ/(4*(|M|+N+1)))):=
  Z6 qx (Z6 one_pos (Q8 hδ.1 (mulPos XN hc)))
 have o1:∀t:ℝ,0< t→ t< min δ₁ (min 1 (δ/(4*(|M|+N+1)))) →
   |sF A ω v w| ≤(2*M*K)*t:=by
  intro t b4 ht
  have d7:t<δ₁:=Qt ht (QA _ _)
  have o5:t<1:=Qt ht ((Qz _ _).trans (QA _ _))
  have jw:t<δ/(4*(|M|+N+1)):=
   Qt ht ((Qz _ _).trans (Qz _ _))
  obtain ⟨z,cu,rc,rd⟩:=hz t ⟨b4,d7⟩
  have p6:∀x∈A,‖z x‖<δ/4:=by
   intro x hx
   have h1:‖z x‖≤‖z x-t•v x‖+‖t•v x‖:=by
    have h:=ZN (z x-t•v x) (t•v x)
    rw[Xx] at h
    exact h
   have h2:‖t•v x‖=t*‖v x‖:=by
    rw[norm_smul,Qu b4.le]
   have h3:‖v x‖≤ N:=by
    rw[hN]
    exact QB (f:=fun x=>‖v x‖) (λ y _↦ normNN _) hx
   have h4:M*t^2≤ |M| *t:=by
    have h5:t^2≤ t:=by nlinarith
    exact (mulLeR (QH M) (Qe t)).trans
     (mulLeL h5 (Qj M))
   have h6:t*‖v x‖≤ t*N:=mulLeL h3 b4.le
   have h7:t*(4*(|M|+N+1))<δ:=(lt_div_iff₀ (mulPos XN hc)).mp jw
   have h8:=cu x hx
   rw[h2] at h1
   linarith
  have qz:sF A ω z z=0:=
   stFSE hA ak d9 b9 hδ p6 rc rd
  have od:sF A ω z w=0:=stFEZ ew qz w
  have et:=stFEA A ω z v w t
  rw[od] at et
  have hr:|sF A ω (λ x↦ z x-t•v x) w| ≤2*(M*t^2)*K:=by
   unfold sF
   refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
   rw[hK,mul_sum]
   refine QY λ p hp↦ ?_
   obtain ⟨y9,y8⟩:=Qr.mp hp
   beta_reduce
   rw[Wo]
   have h1:|⟪z p.1-t•v p.1-(z p.2-t•v p.2),w p.1-w p.2⟫_ℝ| ≤
     ‖z p.1-t•v p.1-(z p.2-t•v p.2)‖*‖w p.1-w p.2‖:=
    ZK _ _
   have h2:‖z p.1-t•v p.1-(z p.2-t•v p.2)‖≤2*(M*t^2):=by
    have h:=ZM (z p.1-t•v p.1) (z p.2-t•v p.2)
    linarith[cu p.1 y9,cu p.2 y8]
   have h3:|ω p.1 p.2| *|⟪z p.1-t•v p.1-(z p.2-t•v p.2),w p.1-w p.2⟫_ℝ| ≤
     |ω p.1 p.2| *(2*(M*t^2)*‖w p.1-w p.2‖):=
    mulLeL
     (h1.trans (mulLeR h2 (normNN _))) (Qj _)
   have h4:|ω p.1 p.2| *(2*(M*t^2)*‖w p.1-w p.2‖) =
     2*(M*t^2)*(|ω p.1 p.2| *‖w p.1-w p.2‖):=by ring
   rw[←h4]
   exact h3
  have h5:|t*sF A ω v w|=t*|sF A ω v w|:=by
   rw[Wo,ZB b4]
  have h6:t*sF A ω v w=-sF A ω (λ x↦ z x-t•v x) w:=by
   linarith
  have h7:t*|sF A ω v w| ≤ t*((2*M*K)*t):=by
   rw[←h5,h6,abs_neg]
   have h8:t*((2*M*K)*t)=2*(M*t^2)*K:=by ring
   rw[h8]
   exact hr
  exact Zq h7 b4
 exact abs_nonpos_iff.mp (leZOF qw o1)
theorem fiLOS {ι V V':Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup V'] [Module ℝ V'] [FiniteDimensional ℝ V'] (s:Finset ι)
  (a Φ:ι→ V →ₗ[ℝ] ℝ) (g:V →ₗ[ℝ] V')
  (h1:∀v:V,(∀e∈s,a e v=0)→∀u:V,∑e∈s,Φ e v*a e u=0)
  (h2:∀v:V,(∀e∈s,a e v=0)→(∀e∈s,Φ e v=0)→ g v=0→ v=0):
  Module.finrank ℝ V≤ Module.finrank ℝ V'+s.card:=by
 classical
 obtain ⟨B,hB⟩:∃B:Submodule ℝ V,∀v:V,v∈B↔∀e∈s,a e v=0:=
  ⟨⨅ e∈s,LinearMap.ker (a e),λ v↦ by
   simp only[Submodule.mem_iInf,Xh]⟩
 obtain ⟨π,hπ⟩:=LinearMap.exists_leftInverse_of_injective B.subtype
  (Submodule.ker_subtype B)
 have hπB:∀v:V,∀e∈s,a e (π v:V)=0:=fun v=>(hB _).mp (π v).2
 have a89:∀v:V,(∀e∈s,a e v=0)→((π v:B):V)=v:=by
  intro v hv
  exact congrArg Subtype.val (LinearMap.congr_fun hπ ⟨v,(hB v).mpr hv⟩)
 refine fiLOC s (λ e↦ a e+(Φ e).comp (B.subtype.comp π))
  (g.comp (B.subtype.comp π)) ?_
 intro v hv vg
 have gh:∀e∈s,a e v=-Φ e (π v:V):=by
  intro e he
  have h:a e v+Φ e (π v:V)=0:=hv e he
  linarith
 have j1:∑e∈s,a e v*a e v=0:=by
  have h:=h1 (π v:V) (hπB v) v
  have h':∑e∈s,a e v*a e v=-∑e∈s,Φ e (π v:V)*a e v:=by
   rw[←sum_neg_distrib]
   refine Qa rfl λ e he↦ ?_
   rw[gh e he]
   ring
  rw[h',h,neg_zero]
 have x8:∀e∈s,a e v=0:=by
  intro e he
  exact Wx.mp
   ((Qs λ e _↦ mul_self_nonneg (a e v)).mp j1 e he)
 have yz:=a89 v x8
 have hΦ0:∀e∈s,Φ e v=0:=by
  intro e he
  have h:=gh e he
  rw[yz,x8 e he] at h
  linarith
 refine h2 v x8 hΦ0 ?_
 have h:g (π v:V)=0:=vg
 rw[yz] at h
 exact h
theorem skRCO3 {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A)
  (am:StressSign A) (p8:SecondOrderExtension A)
  (lam mu:ℝ²→ℝ²→ℝ) (g4:∀x y,0≤ lam x y) (g7:∀x y,0≤ mu x y)
  (k7:∀x y,lam x y=lam y x) (f8:∀x y,mu x y=mu y x)
  (g3:∀x y,dist x y≠1→ lam x y=0)
  (k3:∀x y,dist x y≠diam (A:Set ℝ²)→ mu x y=0)
  (ki:∀x∈A,∀y∈A,dist x y=1→0< lam x y)
  (b9:∀x∈A,∑y∈A,lam x y•(x-y)=∑y∈A,mu x y•(x-y)):
  2*(skeleton A).card ≤
   (Erdos99.unitEdges (skeleton A)).card+(Erdos99.diamPairs (skeleton A)).card+2:=by
 classical
 have hD:0< diam (A:Set ℝ²):=Qt one_pos (onLD hA.1.2.1)
 obtain ⟨p₀,dg,q₀,bl,ao⟩:=hA.1.2.1.2
 obtain ⟨my,-⟩:=meSOD2 dg bl ao
 obtain ⟨L,cg,-⟩:=exE (ι:=skeleton A) (M:=ℝ²) (skeleton A) id
 obtain ⟨ω,hω⟩:∃ω:ℝ²→ℝ²→ℝ,∀x y,ω x y=lam x y-mu x y:=
  ⟨λ x y↦ lam x y-mu x y,λ _ _↦ rfl⟩
 have ak:∀x y,ω x y=ω y x:=fun x y=>by
  rw[hω,hω,k7 x y,f8 x y]
 have d9:∀x y,dist x y≠1→ dist x y≠diam (A:Set ℝ²)→ω x y=0:=
  λ x y h1 h2↦ by rw [hω,g3 x y h1,k3 x y h2,sub_zero]
 have b63:∀x∈A,∑y∈A,ω x y•(x-y)=0:=by
  intro x hx
  have h:∀y∈A,ω x y•(x-y)=lam x y•(x-y)-mu x y•(x-y):=
   λ y _↦ by rw [hω,sub_smul]
  rw[Qa rfl h,sum_sub_distrib,b9 x hx,sub_self]
 have ew:∀z:ℝ²→ℝ²,0≤ sF A ω z z:=by
  intro z
  have h:=am lam mu g4 g7 k7 f8 g3 k3 b9 z
  have h2:sF A ω z z=∑x∈A,∑y∈A,lam x y*‖z x-z y‖^2 -
    ∑x∈A,∑y∈A,mu x y*‖z x-z y‖^2:=by
   unfold sF
   rw[sum_product,←sum_sub_distrib]
   refine Qa rfl λ x _↦ ?_
   rw[←sum_sub_distrib]
   refine Qa rfl λ y _↦ ?_
   dsimp only
   rw[hω,ipSelf]
   ring
  rw[h2]
  linarith
 have tk:∀p∈A,∀q∈A,dist p q=1 →
   Sum.inl s(p,q)∈(Erdos99.unitEdges (skeleton A)).disjSum
    (Erdos99.diamPairs (skeleton A)):=by
  intro p hp q hq a8
  obtain ⟨c8,d8⟩:=meSOD2 hp hq a8
  exact Finset.inl_mem_disjSum.mpr (mkMUE.mpr ⟨c8,d8,a8⟩)
 have hrD:∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²) →
   Sum.inr s(p,q)∈(Erdos99.unitEdges (skeleton A)).disjSum
    (Erdos99.diamPairs (skeleton A)):=by
  intro p hp q hq a8
  obtain ⟨c8,d8⟩:=meSOD hA hp hq a8
  have a5:p≠q:=by
   rintro rfl
   rw[Q3] at a8
   exact hD.ne a8
  exact Finset.inr_mem_disjSum.mpr
   (mkMDP c8 d8 a5 (a8.trans (ehDS hA).symm))
 obtain ⟨lamS,hlamS⟩:∃c:Sym2 ℝ²→ℝ,∀p q,c s(p,q)=lam p q:=
  ⟨Sym2.lift ⟨lam,k7⟩,λ p q↦ XG _ p q⟩
 obtain ⟨muS,hmuS⟩:∃c:Sym2 ℝ²→ℝ,∀p q,c s(p,q)=mu p q:=
  ⟨Sym2.lift ⟨mu,f8⟩,λ p q↦ XG _ p q⟩
 obtain ⟨a,fr,haD⟩:∃a:Sym2 ℝ² ⊕ Sym2 ℝ²→((skeleton A→ℝ²) →ₗ[ℝ] ℝ),
   (∀e u,a (Sum.inl e) u=edFS2 e (L u)) ∧
    ∀e u,a (Sum.inr e) u=edFS2 e (L u):=
  ⟨Sum.elim (λ e↦ (edFS2 e).comp L) (λ e↦ (edFS2 e).comp L),
   λ _ _↦ rfl,λ _ _↦ rfl⟩
 obtain ⟨Φ,hΦU,hΦD⟩:∃Φ:Sym2 ℝ² ⊕ Sym2 ℝ²→((skeleton A→ℝ²) →ₗ[ℝ] ℝ),
   (∀e u,Φ (Sum.inl e) u=-lamS e*tuFS e (L u)) ∧
    ∀e u,Φ (Sum.inr e) u=muS e/diam (A:Set ℝ²)^2*tuFS e (L u):=
  ⟨Sum.elim (λ e↦ (-lamS e)•(tuFS e).comp L)
   (λ e↦ (muS e/diam (A:Set ℝ²)^2)•(tuFS e).comp L),
   λ _ _↦ rfl,λ _ _↦ rfl⟩
 have iz:∀v:skeleton A→ℝ²,
   (∀e∈(Erdos99.unitEdges (skeleton A)).disjSum (Erdos99.diamPairs (skeleton A)),
    a e v=0)→ IsF A (L v):=by
  intro v hv
  refine ⟨λ p hp q hq a8↦ ?_,λ p hp q hq a8↦ ?_⟩
  ·have h:=hv _ (tk p hp q hq a8)
   rw[fr,edFSM] at h
   exact h
  ·have h:=hv _ (hrD p hp q hq a8)
   rw[haD,edFSM] at h
   exact h
 have jc:=fiLOS
  ((Erdos99.unitEdges (skeleton A)).disjSum (Erdos99.diamPairs (skeleton A))) a Φ
  (LinearMap.proj (⟨p₀,my⟩:skeleton A):(skeleton A→ℝ²) →ₗ[ℝ] ℝ²)
  (by
   intro v hv u
   have vk:=iz v hv
   rw[sum_disjSum]
   simp only[fr,haD,hΦU,hΦD]
   rw[unES,diPES hA]
   have h1:=twMSU hlamS g3 vk.1 (L u)
   have h2:=twMSD hmuS k3 hD vk.2 (L u)
   have h3:=stFFE hA p8 ak d9 b63 ew vk
    (λ x↦ qT (L u x))
   have h4:sF A ω (L v) (λ x↦ qT (L u x)) =
     ∑z∈A ×ˢ A,lam z.1 z.2 *
       ⟪L v z.1-L v z.2,qT (L u z.1)-qT (L u z.2)⟫_ℝ -
      ∑z∈A ×ˢ A,mu z.1 z.2 *
       ⟪L v z.1-L v z.2,qT (L u z.1)-qT (L u z.2)⟫_ℝ:=by
    unfold sF
    rw[←sum_sub_distrib]
    refine Qa rfl λ z _↦ ?_
    rw[hω]
    ring
   linarith)
  (by
   intro v hv hΦv vg
   have gt:∀p∈A,∀q∈A,dist p q=1→ L v p=L v q:=by
    intro p hp q hq a8
    have a5:p-q≠0:=by
     intro h0
     rw[Qh] at h0
     rw[h0,Q3] at a8
     exact QN a8
    have h1:=hv _ (tk p hp q hq a8)
    rw[fr,edFSM] at h1
    have h2:=hΦv _ (tk p hp q hq a8)
    rw[hΦU,tuFSM,hlamS] at h2
    have h3:⟪p-q,qT (L v p-L v q)⟫_ℝ=0:=by
     rcases Qk.mp h2 with h | h
     ·exact absurd (neg_eq_zero.mp h) (ki p hp q hq a8).ne'
     ·exact h
    exact Qh.mp (eqZOI a5 h1 h3)
   have cq:∀x y:skeleton A,
     (Erdos99.contactGraph (skeleton A)).Reachable x y→ L v x.1=L v y.1:=by
    rintro x y ⟨w⟩
    induction w with
    | nil=>rfl
    | @cons x y z ws _ ih =>
     have hd:dist (x:ℝ²) y=1:=ws
     exact (gt _ (skS A x.2) _ (skS A y.2) hd).trans ih
   funext i
   have h:=cq i ⟨p₀,my⟩ ((skeleton_connected hA).preconnected _ _)
   rw[cg v i.1 i.2,cg v p₀ my] at h
   exact h.trans vg)
 rw[fiFP,Nat.card_eq_fintype_card,Fintype.card_coe,
  finrank_euclideanSpace_fin,Finset.card_disjSum] at jc
 omega
end E99.Skeleton
end
section
/-
Every declaration of this file is copied, with the changes named below, from
Erdos-99-Partial, a Lean development by Naveen Stewart.
Source repository: https://github.com/Naveen18888/Erdos-99-Partial
Source commit: d2bab08b0fbd5537310ec2e859107bbc042dd64d (d2bab08)
Source files: Erdos99Proof/Core01.lean and Erdos99Proof/Core02.lean
Licence of the source: Apache License, Version 2.0. See LICENSE and NOTICE in this repository.
The Lean files of the source carry no copyright line and no author line.
Modified: cut down (with part B: 395 declarations); converted from Lean 4.35.0-rc2 with the module
system to Lean 4.33.1 without it; namespace, module name and import lines changed. The comment
below the first lines of the file gives the details.
-/
/-
# Erdős Problem 99: Stewart's stress sign theorem and second-order extension lemma, part A

Assembled by the agent of experiment E-27 of the Erdős 99 workstream,
29 Nov 2026. Report: the project log E-27.

Every declaration of this file is the work of Naveen Stewart. The declarations of this file and
of SkeletonSecondOrderB.lean, 395 together, are copied from his Lean development
Erdos-99-Partial (repository Naveen18888/Erdos-99-Partial, commit
d2bab08b0fbd5537310ec2e859107bbc042dd64d, Apache License 2.0), files Erdos99Proof/Core01.lean
and Erdos99Proof/Core02.lean. They are the 391 declarations of these files that the proof term
of the theorem `secondOrder_extension` (Core02.lean, line 6001) depends on (the theorem
`stress_sign`, Core02.lean, line 5616, is one of them; the list was taken from the dependency
data of experiment E-01, the files archive of experiment E-01) and four lemmas proved by `rfl` that the proofs
use through `simp` and that leave no trace in the proof terms: `liftPt_apply_zero`,
`liftPt_apply_one`, `liftPt_apply_two` and `Locking.rowLin_apply`.

Changes made to the text: the declarations were cut out of their files in the order of the
files; the namespace `Erdos99` of the original was replaced by the namespace `E99.SecondOrder`
(so `Erdos99.Locking` became `E99.SecondOrder.Locking`); the visibility keywords of the module
system at the head of the sections were removed; the text was divided into two files, because
a text document of the shared folder holds at most 262,144 bytes. No statement and no proof
was changed.
-/
namespace E99.SecondOrder
section Basic
open scoped BigOperators Real
open Filter
noncomputable section
open Classical
abbrev Plane:=EuclideanSpace ℝ (Fin 2)
def IsSeparated (X:Finset Plane):Prop:=
 ∀x∈X,∀y∈X,x≠y→1≤ dist x y
def diam (X:Finset Plane):ℝ:=Metric.diam (X:Set Plane)
lemma dist_le_diam {X:Finset Plane} {x y:Plane} (hx:x∈X) (hy:y∈X):
  dist x y≤ diam X:=
 Qn X.finite_toSet.isBounded hx hy
end
end Basic
section Rows
open scoped BigOperators Real
noncomputable section
open Classical Module
def extV (X:Finset Plane):(X→ Plane) →ₗ[ℝ] (Plane→ Plane) where
 toFun u p:=if h:p∈X then u ⟨p,h⟩ else 0
 map_add' u u':=by ext p i;by_cases h:p∈X<;>simp [h]
 map_smul' c u:=by ext p i;by_cases h:p∈X<;>simp [h]
lemma exVM (X:Finset Plane) (u:X→ Plane) {p:Plane} (hp:p∈X):
  extV X u p=u ⟨p,hp⟩:=by simp [extV,hp]
end
end Rows
section ConeFarkas
open scoped BigOperators
noncomputable section
open Classical
namespace Locking
section Cone
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {κ:Type*}
def coO (g:κ→ F) (s:Finset κ):Set F:=
 {x | ∃c:κ→ℝ,(∀k,0≤ c k)∧x=∑k∈s,c k•g k}
theorem caC (g:κ→ F) (s:Finset κ) (x:F) (hx:x∈coO g s):
  ∃t⊆s,LinearIndepOn ℝ g (t:Set κ)∧x∈coO g t:=by
 induction s using Finset.strongInduction with
 | H s ih =>
 by_cases z6:LinearIndepOn ℝ g (s:Set κ)
 ·exact ⟨s,subset_rfl,z6,hx⟩
 obtain ⟨c,hc,rfl⟩:=hx
 obtain ⟨μ,hμ,i,pn,hi⟩:=not_linearIndepOn_finset_iff.1 z6
 obtain ⟨μ,hμ,b6⟩:∃μ:κ→ℝ,∑k∈s,μ k•g k=0∧∃i∈s,0<μ i:=by
  rcases Xy hi with h | h
  ·refine ⟨-μ,by simp [neg_smul,sum_neg_distrib,hμ],i,pn,by simp;linarith⟩
  ·exact ⟨μ,hμ,i,pn,h⟩
 set S:=s.filter (λ k↦ 0<μ k)
 have hS:S.Nonempty:=by
  obtain ⟨i,pn,hi⟩:=b6;exact ⟨i,mem_filter.2 ⟨pn,hi⟩⟩
 obtain ⟨i0,i7,j2⟩:=S.exists_min_image (λ k↦ c k/μ k) hS
 rw[mem_filter] at i7
 set τ:=c i0/μ i0
 have hτ:0≤τ:=Qy (hc i0) i7.2.le
 set c':κ→ℝ:=fun k=> c k-τ*μ k
 have fn:∀k∈s,0≤ c' k:=by
  intro k hk
  by_cases dk:0<μ k
  ·have:=j2 k (mem_filter.2 ⟨hk,dk⟩)
   have:τ*μ k≤ c k:=by
    rw[div_le_div_iff₀ i7.2 dk] at this
    simp only[τ];rw [div_mul_eq_mul_div,div_le_iff₀ i7.2];linarith
   simp only[c'];linarith
  ·push_neg at dk
   simp only[c'];nlinarith [hc k]
 have b87:c' i0=0:=by simp only [c',τ];rw [div_mul_cancel₀ _ i7.2.ne',sub_self]
 have c6:∑k∈s,c k•g k=∑k∈s.erase i0,(max 0 (c' k))•g k:=by
  have h1:∑k∈s,c k•g k=∑k∈s,c' k•g k:=by
   simp only[c',sub_smul,sum_sub_distrib,mul_smul,←QE,hμ,
    smul_zero,sub_zero]
  rw[h1,←Z5 s _ i7.1,b87,zero_smul,zero_add]
  refine Qa rfl λ k hk↦ ?_
  rw[max_eq_right (fn k (XB hk))]
 obtain ⟨t,sl,ht,y4⟩:=ih (s.erase i0) (Finset.erase_ssubset i7.1)
  ⟨λ k↦ max 0 (c' k),λ k↦ Zj _ _,c6⟩
 exact ⟨t,sl.trans (Finset.erase_subset _ _),ht,y4⟩
lemma isCCO (g:κ→ F) {t:Finset κ} (ht:LinearIndepOn ℝ g (t:Set κ)):
  IsClosed (coO g t):=by
 let L:(t→ℝ) →ₗ[ℝ] F:=Fintype.linearCombination ℝ (λ k:t↦ g k)
 have hL:Function.Injective L:=
  linearIndependent_iff_injective_fintypeLinearCombination.1 ht
 have he6:=LinearMap.isClosedEmbedding_of_injective (f:=L) (XQ.2 hL)
 have b14:coO g t=L '' Set.Ici 0:=by
  ext x;constructor
  ·rintro ⟨c,hc,rfl⟩
   refine ⟨λ k↦ c k,λ k↦ hc k,?_⟩
   simp[L,Fintype.linearCombination_apply,Wr t (λ k↦ c k•g k)]
  ·rintro ⟨c,hc,rfl⟩
   refine ⟨λ k↦ if h:k∈t then c ⟨k,h⟩ else 0,λ k↦ ?_,?_⟩
   ·by_cases hk:k∈t
    ·simp only [hk,dif_pos];exact hc ⟨k,hk⟩
    ·simp [hk]
   simp only[L,Fintype.linearCombination_apply]
   rw[←ZG t]
   exact Qa rfl λ k _↦ by simp
 rw[b14]
 exact he6.isClosedMap _ isClosed_Ici
lemma coOM (g:κ→ F) {s t:Finset κ} (h:t⊆s):coO g t⊆coO g s:=by
 rintro x ⟨c,hc,rfl⟩
 refine ⟨λ k↦ if k∈t then c k else 0,λ k↦ by by_cases hk:k∈t<;>simp [hk,hc],?_⟩
 rw[←XW h (λ k _ hk↦ by simp [hk])]
 exact Qa rfl λ k hk↦ by simp [hk]
theorem isCCO2 (g:κ→ F) (s:Finset κ):IsClosed (coO g s):=by
 have:coO g s=⋃ (t:Finset κ) (_:t∈s.powerset.filter
   (λ t:Finset κ↦ LinearIndepOn ℝ g (t:Set κ))),coO g t:=by
  ext x;constructor
  ·intro hx
   obtain ⟨t,sl,ht,y4⟩:=caC g s x hx
   exact Set.mem_biUnion (mem_filter.2 ⟨QG.2 sl,ht⟩) y4
  ·intro hx
   obtain ⟨t,ht,y4⟩:=Set.mem_iUnion₂.1 hx
   exact coOM g (QG.1 (mem_filter.1 ht).1) y4
 rw[this]
 exact Set.Finite.isClosed_biUnion (Finset.finite_toSet _) λ t ht ↦
  isCCO g (mem_filter.1 ht).2
lemma coCO (g:κ→ F) (s:Finset κ):Convex ℝ (coO g s):=by
 rintro x ⟨c,hc,rfl⟩ y ⟨d,hd,rfl⟩ α β hα hβ _
 refine ⟨λ k↦ α*c k+β*d k,λ k↦ by have:=hc k;have:=hd k;positivity,?_⟩
 simp only[add_smul,mul_smul,sum_add_distrib,QE]
lemma smMCO (g:κ→ F) (s:Finset κ) {x:F} (hx:x∈coO g s) {r:ℝ}
  (hr:0≤ r):r•x∈coO g s:=by
 obtain ⟨c,hc,rfl⟩:=hx
 refine ⟨λ k↦ r*c k,λ k↦ Qd hr (hc k),?_⟩
 simp only[QE,mul_smul]
lemma zeMCO (g:κ→ F) (s:Finset κ):(0:F)∈coO g s:=
 ⟨0,λ _↦ le_rfl,by simp⟩
lemma meCOO (g:κ→ F) {s:Finset κ} {k:κ} (hk:k∈s):g k∈coO g s:=by
 refine ⟨Pi.single k 1,λ j↦ ?_,?_⟩
 ·by_cases h:j=k
  ·subst h;simp
  ·simp [h]
 ·rw [QK k (λ j _ hj↦ by simp [hj]) (λ h↦ absurd hk h)]
  simp
lemma exDON (g:κ→ F) (s:Finset κ) {y:F} (hy:y∉coO g s):
  ∃f:F →L[ℝ] ℝ,(∀x∈coO g s,0≤ f x)∧f y<0:=by
 obtain ⟨f,u,vi,hfb⟩:=ZY (coCO g s)
  (isCCO2 g s) hy
 have hu:u<0:=by simpa using hfb 0 (zeMCO g s)
 refine ⟨f,λ x hx↦ ?_,vi.trans hu⟩
 by_contra b8;push_neg at b8
 have:=hfb ((u/f x)•x) (smMCO g s hx (QP hu.le b8.le))
 rw[map_smul,smul_eq_mul,div_mul_cancel₀ _ b8.ne] at this
 exact Q4 _ this
lemma exCB [Fintype κ] (g:κ→ F):
  ∃K:ℝ,0≤ K∧∀t:Finset κ,LinearIndepOn ℝ g (t:Set κ)→∀c:κ→ℝ,
   ∀j∈t,|c j| ≤ K*‖∑k∈t,c k•g k‖:=by
 have h1:∀t:Finset κ,∃K:ℝ,0≤ K∧(LinearIndepOn ℝ g (t:Set κ)→∀c:κ→ℝ,
   ∀j∈t,|c j| ≤ K*‖∑k∈t,c k•g k‖):=by
  intro t
  by_cases ht:LinearIndepOn ℝ g (t:Set κ)
  ·let L:(t→ℝ) →ₗ[ℝ] F:=Fintype.linearCombination ℝ (λ k:t↦ g k)
   have hL:Function.Injective L:=
    linearIndependent_iff_injective_fintypeLinearCombination.1 ht
   obtain ⟨K,ie,hK⟩:=L.exists_antilipschitzWith (XQ.2 hL)
   refine ⟨K,K.2,λ _ c j hj↦ ?_⟩
   have h:=hK.le_mul_dist (λ k:t↦ c k) 0
   rw[Z7,map_zero,Z7] at h
   have hLc:L (λ k:t↦ c k)=∑k∈t,c k•g k:=by
    simp[L,Fintype.linearCombination_apply,Wr t (λ k↦ c k•g k)]
   rw[hLc] at h
   have g0:|c j| ≤‖(λ k:t↦ c k)‖:=by
    have:=norm_le_pi_norm (λ k:t↦ c k) ⟨j,hj⟩
    simpa[Real.norm_eq_abs] using this
   exact g0.trans h
  ·exact ⟨0,le_rfl,λ h↦ absurd h ht⟩
 choose K ie hK using h1
 refine ⟨∑t∈Finset.univ.powerset,K t,Qq λ t _↦ ie t,
  λ t ht c j hj↦ (hK t ht c j hj).trans ?_⟩
 apply mulLeR _ (normNN _)
 exact QB (f:=K) (λ t _↦ ie t) (QG.2 (Wg t))
end Cone
variable {ι:Type*} [Fintype ι]
theorem faF {V:Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  (a:ι→ V →ₗ[ℝ] ℝ) (y:ι→ℝ)
  (h:∀η:ι→ℝ,(∀i,0≤η i)→∑i,η i•a i=0→0≤∑i,η i*y i):
  ∃w,∀i,0≤ a i w+y i:=by
 set n:=Module.finrank ℝ V
 let b:=Module.finBasis ℝ V
 let A:V →ₗ[ℝ] (ι→ℝ):=LinearMap.pi a
 let g:ι ⊕ (Fin n ⊕ Fin n)→(ι→ℝ):=fun k=>match k with
  | Sum.inl i=>Pi.single i 1
  | Sum.inr (Sum.inl k)=> A (b k)
  | Sum.inr (Sum.inr k)=>-A (b k)
 by_cases hy:y∈coO g Finset.univ
 ·obtain ⟨c,hc,jn⟩:=hy
  refine ⟨-∑k,(c (Sum.inr (Sum.inl k))-c (Sum.inr (Sum.inr k)))•b k,λ i↦ ?_⟩
  have i3:=congrFun jn i
  simp only[ZQ,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,g,
   Pi.neg_apply,A,We] at i3
  rw[QK i (λ j _ hj↦ by simp [Ne.symm hj]) (by simp)] at i3
  simp only[map_neg,map_sum,map_smul,smul_eq_mul,Pi.single_eq_same,mul_one] at i3 ⊢
  have:=hc (Sum.inl i)
  have e:∑x,(c (Sum.inr (Sum.inl x))-c (Sum.inr (Sum.inr x)))*(a i) (b x) =
    ∑x,c (Sum.inr (Sum.inl x))*(a i) (b x) +
     ∑x,c (Sum.inr (Sum.inr x))*-(a i) (b x):=by
   rw[←sum_add_distrib];exact Qa rfl λ x _↦ by ring
  linarith
 ·exfalso
  obtain ⟨f,hf,vh⟩:=exDON g Finset.univ hy
  set η:ι→ℝ:=fun i=> f (Pi.single i 1)
  have hη:∀i,0≤η i:=fun i=>hf _ (meCOO g (Finset.mem_univ (Sum.inl i)))
  have hfA:∀k,f (A (b k))=0:=by
   intro k
   have h1:=hf _ (meCOO g (Finset.mem_univ (Sum.inr (Sum.inl k))))
   have h2:=hf _ (meCOO g (Finset.mem_univ (Sum.inr (Sum.inr k))))
   simp only[g,map_neg] at h1 h2
   linarith
  have hf5:∀z:ι→ℝ,f z=∑i,η i*z i:=by
   intro z
   conv_lhs=>rw [pi_eq_sum_univ z]
   simp only[map_sum,map_smul,smul_eq_mul,η]
   refine Qa rfl λ i _↦ ?_
   rw[QO];congr 2;ext j;simp [Pi.single_apply,eq_comm]
  have c6:∑i,η i•a i=0:=by
   ext w
   have:f (A w)=0:=by
    rw[←b.sum_repr w,map_sum,map_sum]
    simp[map_smul,hfA]
   rw[hf5] at this
   simpa[A,We] using this
  have:=h η hη c6
  rw[hf5] at vh
  linarith
theorem hoEZ {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (a:ι→ E →ₗ[ℝ] ℝ):
  ∃L:ℝ,0≤ L∧∀y:ι→ℝ,(∃w,∀i,0≤ a i w+y i) →
   ∃v,(∀i,0≤ a i v+y i)∧‖v‖≤ L*∑i,max 0 (-y i):=by
 let g:ι→ E:=fun i=>(InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap (a i))
 have hg:∀i w,inner ℝ (g i) w=a i w:=fun i w=>by
  simp[g,InnerProductSpace.toDual_symm_apply]
 obtain ⟨K,ie,hK⟩:=exCB g
 refine ⟨K,ie,λ y ⟨w0,q8⟩↦ ?_⟩
 set P:Set E:={w | ∀i,0≤ a i w+y i}
 have fv:IsClosed P:=by
  simp only[P,Set.setOf_forall]
  exact isClosed_iInter λ i↦ isClosed_le Qm
   (((a i).continuous_of_finiteDimensional).add Qm)
 have hP5:Convex ℝ P:=by
  intro u hu w hw α β hα hβ t5 i
  have h1:=hu i;have h2:=hw i
  rw[map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have:y i=α*y i+β*y i:=by rw [←add_mul,t5,one_mul]
  nlinarith[Qd hα h1,Qd hβ h2]
 obtain ⟨v,jt,xx⟩:=exists_norm_eq_iInf_of_complete_convex ⟨w0,show w0∈P from q8⟩ fv.isComplete
  hP5 0
 have hVI:=(norm_eq_iInf_iff_real_inner_le_zero hP5 jt).1 xx
 set J:=Finset.univ.filter (λ i↦ a i v+y i=0)
 have g5:v∈coO g J:=by
  by_contra cm
  obtain ⟨f,hf,hfv⟩:=exDON g J cm
  set d:=(InnerProductSpace.toDual ℝ E).symm f
  have hd:∀x,inner ℝ d x=f x:=fun x=>by simp [d,InnerProductSpace.toDual_symm_apply]
  have hJd:∀j∈J,0≤ a j d:=by
   intro j hj
   have:=hf _ (meCOO g hj)
   rw[←hd,ipComm,hg] at this;exact this
  set m:=∑i∈Finset.univ.filter (λ i↦ a i v+y i≠0),|a i d|/(a i v+y i)
  have hm:0≤ m:=Qq λ i hi↦ Qy (Qj _) (jt i)
  set ε:=1/(1+m)
  have hε:0<ε:=by positivity
  have hn6:v+ε•d∈P:=by
   intro i
   rw[map_add,map_smul,smul_eq_mul]
   by_cases hi:a i v+y i=0
   ·have:=hJd i (mem_filter.2 ⟨Finset.mem_univ _,hi⟩)
    nlinarith
   ·have hs:0< a i v+y i:=Qo (jt i) (Ne.symm hi)
    have d6:|a i d|/(a i v+y i)≤ m:=
     QB            (f:=fun i=>|a i d|/(a i v+y i))
      (λ i _↦ Qy (Qj _) (jt i))
      (mem_filter.2 ⟨Finset.mem_univ _,hi⟩)
    rw[div_le_iff₀ hs] at d6
    have h1:ε*|a i d| ≤ a i v+y i:=by
     simp only[ε]
     rw[div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
     nlinarith
    have:=Zh (a i d)
    nlinarith
  have:=hVI _ hn6
  rw[zero_sub,add_sub_cancel_left,inner_neg_left,ipSmR,ipComm,hd] at this
  nlinarith
 obtain ⟨S,hSJ,yp,c,hc,zu⟩:=caC g J v g5
 have cr:∀j∈S,c j≤ K*‖v‖:=by
  intro j hj
  have:=hK S yp c j hj
  rw[←zu] at this
  exact (QH _).trans this
 refine ⟨v,jt,?_⟩
 have w6:‖v‖^2≤ K*‖v‖*∑i,max 0 (-y i):=by
  have e1:‖v‖^2=∑j∈S,c j*a j v:=by
   rw[←ipSelf]
   nth_rewrite 1 [zu]
   rw[sum_inner]
   exact Qa rfl λ j _↦ by rw [inner_smul_left,hg];simp
  have e2:∀j∈S,a j v=-y j:=fun j hj=>by
   have:=(mem_filter.1 (hSJ hj)).2;linarith
  rw[e1,Qa rfl λ j hj↦ by rw [e2 j hj]]
  calc
   ∑j∈S,c j*-y j≤∑j∈S,(K*‖v‖)*max 0 (-y j):=by
     refine QY λ j hj↦ ?_
     have h1:=cr j hj
     have h2:=hc j
     have h3:-y j≤ max 0 (-y j):=ZI _ _
     have h4:0≤ max 0 (-y j):=Zj _ _
     calc
      c j*-y j≤ c j*max 0 (-y j):=mulLeL h3 h2
      _≤ K*‖v‖*max 0 (-y j):=mulLeR h1 h4
   _=K*‖v‖*∑j∈S,max 0 (-y j):=by rw [mul_sum]
   _≤ K*‖v‖*∑i,max 0 (-y i):=by
     apply mulLeL _ (by positivity)
     exact Finset.sum_le_sum_of_subset_of_nonneg (Wg _)
      λ i _ _↦ Zj _ _
 rcases (normNN v).eq_or_lt with h0 | b6
 ·rw [←h0];exact Qd ie (Qq λ i _↦ Zj _ _)
 ·have:‖v‖*‖v‖≤‖v‖*(K*∑i,max 0 (-y i)):=by nlinarith
  exact Zq this b6
theorem hoB {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (a:ι→ V →ₗ[ℝ] ℝ):
  ∃L:ℝ,0≤ L∧∀(y:ι→ℝ) (w₀:V),(∃w,∀i,0≤ a i w+y i) →
   ∃w,(∀i,0≤ a i w+y i)∧‖w-w₀‖≤ L*∑i,max 0 (-(a i w₀+y i)):=by
 let e:V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)):=toEuclidean
 let f:EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) →L[ℝ] V:=e.symm
 let a':ι→ EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) →ₗ[ℝ] ℝ:=
  λ i↦ (a i).comp f.toLinearMap
 obtain ⟨L,hL,h⟩:=hoEZ a'
 refine ⟨‖f‖*L,Qd (ContinuousLinearMap.opNorm_nonneg _) hL,
  λ y w₀ ⟨w,hw⟩↦ ?_⟩
 have qa:∀i u,a' i u=a i (e.symm u):=fun i u=>rfl
 obtain ⟨u,hu,v7⟩:=h (λ i↦ a i w₀+y i) ⟨e (w-w₀),λ i↦ by
  rw[qa,ContinuousLinearEquiv.symm_apply_apply,map_sub];linarith [hw i]⟩
 refine ⟨w₀+e.symm u,λ i↦ ?_,?_⟩
 ·have:=hu i;rw [qa] at this;rw [map_add];linarith
 ·rw [add_sub_cancel_left]
  calc
   ‖f u‖≤‖f‖*‖u‖:=f.le_opNorm u
   _≤‖f‖*(L*∑i,max 0 (-(a i w₀+y i))):=
     mulLeL v7 (ContinuousLinearMap.opNorm_nonneg _)
   _=_:=by ring
end Locking
end
end ConeFarkas
section LockingAbstract
open scoped BigOperators
noncomputable section
open Classical
namespace Locking
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
 {ι:Type*} [Fintype ι]
omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
lemma geI (w:ℕ→ V) {c s:ℝ} (hc:0≤ c) (h0:w 0=0)
  (al:∀k,‖w (k+2)-w (k+1)‖≤ c*(‖w (k+1)‖+‖w k‖+s)*‖w (k+1)-w k‖)
  (p6:c*(4*‖w 1‖+s)≤1/2):
  ∀k,‖w (k+1)-w k‖≤(1/2)^k*‖w 1‖ ∧
   ‖w (k+1)‖≤2*(1-(1/2)^(k+1))*‖w 1‖∧‖w k‖≤2*‖w 1‖:=by
 have ry:=normNN (w 1)
 intro k
 induction k with
 | zero=>simp [h0];linarith
 | succ k ih =>
  obtain ⟨ih1,ih2,ih3⟩:=ih
  have hp:(0:ℝ)≤(1/2)^(k+1):=by positivity
  have y9:((1:ℝ)/2)^(k+1)≤1:=pow_le_one₀ (by norm_num) (by norm_num)
  have dj:‖w (k+1)‖≤2*‖w 1‖:=by nlinarith
  have hs:0≤‖w (k+1)‖+‖w k‖+s→ c*(‖w (k+1)‖+‖w k‖+s)≤1/2:=by
   intro _
   calc
    c*(‖w (k+1)‖+‖w k‖+s)≤ c*(4*‖w 1‖+s):=by
      apply mulLeL _ hc;linarith
    _≤1/2:=p6
  have hd:=al k
  have bq:=normNN (w (k+1)-w k)
  have h1:‖w (k+2)-w (k+1)‖≤(1/2)^(k+1)*‖w 1‖:=by
   by_cases b6:0≤‖w (k+1)‖+‖w k‖+s
   ·have:=hs b6
    calc
     ‖w (k+2)-w (k+1)‖≤ c*(‖w (k+1)‖+‖w k‖+s)*‖w (k+1)-w k‖:=hd
     _≤1/2*((1/2)^k*‖w 1‖):=mul_le_mul this ih1 bq (by norm_num)
     _=(1/2)^(k+1)*‖w 1‖:=by ring
   ·push_neg at b6
    have:c*(‖w (k+1)‖+‖w k‖+s)*‖w (k+1)-w k‖≤0:=
     Xm (QD hc b6.le) bq
    nlinarith
  refine ⟨h1,?_,dj⟩
  have:=norm_sub_norm_le (w (k+2)) (w (k+1))
  have e:((1:ℝ)/2)^(k+2)=(1/2)^(k+1)/2:=by ring
  rw[e]
  nlinarith
omit [FiniteDimensional ℝ V] in
lemma biSL (B:V →L[ℝ] V →L[ℝ] ℝ) (u u':V):
  |B u u-B u' u'| ≤‖B‖*(‖u‖+‖u'‖)*‖u-u'‖:=by
 have e:B u u-B u' u'=B (u-u') u+B u' (u-u'):=by
  simp only[map_sub,ContinuousLinearMap.sub_apply];ring
 rw[e]
 have h1:|B (u-u') u| ≤‖B‖*‖u-u'‖*‖u‖:=by
  have:=B.le_opNorm₂ (u-u') u;rwa [Real.norm_eq_abs] at this
 have h2:|B u' (u-u')| ≤‖B‖*‖u'‖*‖u-u'‖:=by
  have:=B.le_opNorm₂ u' (u-u');rwa [Real.norm_eq_abs] at this
 have:=B.opNorm_nonneg
 calc
  |B (u-u') u+B u' (u-u')| ≤ |B (u-u') u|+|B u' (u-u')|:=abs_add_le _ _
  _≤_:=by nlinarith [normNN u,normNN u',normNN (u-u')]
theorem exSOS (a:ι→ V →ₗ[ℝ] ℝ) (B:ι→ V →L[ℝ] V →L[ℝ] ℝ)
  (es:∀η:ι→ℝ,(∀i,0≤η i)→∑i,η i•a i=0 →
   ∀z,0≤∑i,η i*B i z z)
  (v:V) (hv:∀i,0≤ a i v):
  ∃M δ:ℝ,0<δ∧∀t∈Set.Ioo 0 δ,∃z:V,
   ‖z-t•v‖≤ M*t^2∧∀i,0≤ a i z+B i z z:=by
 obtain ⟨L,hL,yh⟩:=hoB a
 set K:=∑i,‖B i‖
 have hK:0≤ K:=Qq λ i _↦ (B i).opNorm_nonneg
 have hBK:∀i,‖B i‖≤ K:=fun i =>
  QB (f:=fun i=>‖B i‖) (λ i _↦ (B i).opNorm_nonneg) (Finset.mem_univ i)
 have z9:∀u:V,∃w,∀i,0≤ a i w+B i u u:=fun u =>
  faF a _ λ η hη nz↦ es η hη nz u
 set R:=L*K*‖v‖^2
 have hR:0≤ R:=by positivity
 set c:=L*K
 have hc:0≤ c:=Qd hL hK
 set δ:=min 1 (1/(4*(c*(4*R+2*‖v‖)+1)))
 have hδ:0<δ:=Z6 one_pos (by positivity)
 refine ⟨2*R,δ,hδ,λ t ht↦ ?_⟩
 have b4:=ht.1
 have d7:t≤1:=ht.2.le.trans (QA _ _)
 have o5:t≤1/(4*(c*(4*R+2*‖v‖)+1)):=ht.2.le.trans (Qz _ _)
 have hse:∀u:V,∃w,(∀i,0≤ a i w+B i (t•v+u) (t•v+u)) ∧
   ‖w-u‖≤ L*∑i,max 0 (-(a i u+B i (t•v+u) (t•v+u))):=
  λ u↦ yh _ u (z9 _)
 choose step jz jy using hse
 set w:ℕ→ V:=fun k=>step^[k] 0
 have q8:w 0=0:=rfl
 have rx:∀k,w (k+1)=step (w k):=fun k=>Function.iterate_succ_apply' _ _ _
 have ry:‖w 1‖≤ R*t^2:=by
  have h:=jy 0
  rw[sub_zero] at h
  refine h.trans ?_
  simp only[map_zero,zero_add,add_zero]
  have:∑i,max 0 (-(B i (t•v) (t•v)))≤ K*(t^2*‖v‖^2):=by
   rw[sum_mul]
   refine QY λ i _↦ max_le (by positivity) ?_
   have h:=(B i).le_opNorm₂ (t•v) (t•v)
   rw[Real.norm_eq_abs,norm_smul,Qu b4.le] at h
   have:=neg_le_abs (B i (t•v) (t•v))
   have:=hBK i
   have:=(B i).opNorm_nonneg
   nlinarith[normNN v,Qe t]
  calc
   L*∑i,max 0 (-(B i (t•v) (t•v)))≤ L*(K*(t^2*‖v‖^2)):=
     mulLeL this hL
   _=R*t^2:=by ring
 have b81:∀k,‖w (k+2)-w (k+1)‖ ≤
   c*(‖w (k+1)‖+‖w k‖+2*t*‖v‖)*‖w (k+1)-w k‖:=by
  intro k
  have h:=jy (w (k+1))
  rw[←rx] at h
  refine h.trans ?_
  have hfe:=jz (w k)
  rw[←rx] at hfe
  have c6:∑i,max 0 (-(a i (w (k+1))+B i (t•v+w (k+1)) (t•v+w (k+1)))) ≤
    K*((‖w (k+1)‖+‖w k‖+2*t*‖v‖)*‖w (k+1)-w k‖):=by
   rw[sum_mul]
   refine QY λ i _↦ max_le (by positivity) ?_
   have hb:=biSL (B i) (t•v+w k) (t•v+w (k+1))
   have uh:‖t•v+w k‖≤ t*‖v‖+‖w k‖:=by
    refine (ZN _ _).trans ?_;rw [norm_smul,Qu b4.le]
   have ug:‖t•v+w (k+1)‖≤ t*‖v‖+‖w (k+1)‖:=by
    refine (ZN _ _).trans ?_;rw [norm_smul,Qu b4.le]
   have b71:t•v+w k-(t•v+w (k+1))=-(w (k+1)-w k):=by abel
   rw[b71,norm_neg] at hb
   have h1:=(XF.1 hb).2
   have h2:=hfe i
   have bq:=normNN (w (k+1)-w k)
   have h3:‖B i‖*(‖t•v+w k‖+‖t•v+w (k+1)‖)*‖w (k+1)-w k‖ ≤
     ‖B i‖*((‖w (k+1)‖+‖w k‖+2*t*‖v‖)*‖w (k+1)-w k‖):=by
    rw[←mul_assoc]
    exact mulLeR
     (mulLeL (by linarith) (B i).opNorm_nonneg) bq
   linarith
  calc
   L*_≤ L*(K*((‖w (k+1)‖+‖w k‖+2*t*‖v‖)*‖w (k+1)-w k‖)):=
     mulLeL c6 hL
   _=_:=by ring
 have p6:c*(4*‖w 1‖+2*t*‖v‖)≤1/2:=by
  have h1:4*‖w 1‖+2*t*‖v‖≤ t*(4*R+2*‖v‖):=by
   have:R*t^2≤ R*t:=by
    apply mulLeL _ hR;nlinarith
   nlinarith
  have h2:c*(t*(4*R+2*‖v‖))≤1/2:=by
   rw[leDiv (by positivity)] at o5
   have hX:0≤ c*(4*R+2*‖v‖):=by positivity
   nlinarith
  calc
   c*(4*‖w 1‖+2*t*‖v‖)≤ c*(t*(4*R+2*‖v‖)):=
     mulLeL h1 hc
   _≤1/2:=h2
 have hg3:=geI w hc q8 b81 p6
 have hc7:CauchySeq w:=by
  refine cauchySeq_of_le_geometric (1/2) ‖w 1‖ (by norm_num) λ k↦ ?_
  rw[distN,←norm_neg,neg_sub,QO]
  exact (hg3 k).1
 obtain ⟨wl,ru⟩:=cauchySeq_tendsto_of_complete hc7
 have e62:‖wl‖≤2*‖w 1‖:=
  le_of_tendsto ru.norm (Qc λ k↦ (hg3 k).2.2)
 have b75:∀i,Continuous (a i):=fun i=>(a i).continuous_of_finiteDimensional
 have ps:∀i,Continuous λ u:V↦ B i (t•v+u) (t•v+u):=by
  intro i;fun_prop
 have b57:∀i,0≤ a i wl+B i (t•v+wl) (t•v+wl):=by
  intro i
  have h1:Filter.Tendsto (λ k↦ a i (w (k+1))+B i (t•v+w k) (t•v+w k))
    Filter.atTop (nhds (a i wl+B i (t•v+wl) (t•v+wl))):=by
   refine Filter.Tendsto.add ?_ (((ps i).tendsto wl).comp ru)
   exact ((b75 i).tendsto wl).comp ((Filter.tendsto_add_atTop_iff_nat 1).2 ru)
  refine ge_of_tendsto h1 (Qc λ k↦ ?_)
  have:=jz (w k) i
  rw[←rx] at this
  exact this
 refine ⟨t•v+wl,?_,λ i↦ ?_⟩
 ·rw [add_sub_cancel_left]
  linarith
 ·have:=b57 i
  have:=hv i
  rw[map_add,map_smul,smul_eq_mul]
  nlinarith
end Locking
end
end LockingAbstract
section NegativePlane
open scoped BigOperators
noncomputable section
open Classical
variable {ι:Type*}
def quF (S:Finset ι) (W:ι→ι→ℝ) (f:ι→ℝ):ℝ:=
 ∑i∈S,∑j∈S,W i j*f i*f j
def biF (S:Finset ι) (W:ι→ι→ℝ) (f g:ι→ℝ):ℝ:=
 ∑i∈S,∑j∈S,W i j*f i*g j
def NoNP (S:Finset ι) (W:ι→ι→ℝ):Prop:=
 ∀f g:ι→ℝ,¬∀a b:ℝ,(a≠0∨b≠0)→ quF S W (λ i↦ a*f i+b*g i)<0
lemma quFC (S:Finset ι) (W:ι→ι→ℝ) (f g:ι→ℝ) (a b:ℝ):
  quF S W (λ i↦ a*f i+b*g i) =
   a^2*biF S W f f+a*b*(biF S W f g+biF S W g f) +
    b^2*biF S W g g:=by
 unfold quF biF
 simp only[mul_sum,←sum_add_distrib]
 refine Qa rfl λ i _↦ Qa rfl λ j _↦ ?_
 ring
lemma biNOD {A B C:ℝ} (hA:A<0) (hD:0<4*A*C-B^2) (a b:ℝ)
  (a6:a≠0∨b≠0):A*a^2+B*a*b+C*b^2<0:=by
 have key:4*A*(A*a^2+B*a*b+C*b^2) =
   (2*A*a+B*b)^2+(4*A*C-B^2)*b^2:=by ring
 have b6:0<(2*A*a+B*b)^2+(4*A*C-B^2)*b^2:=by
  rcases a6 with ha | hb
  ·by_cases hb:b=0
   ·subst hb
    have:0<(2*A*a)^2:=by
     have:2*A*a≠0:=by
      have:A≠0:=hA.ne
      positivity
     positivity
    simpa using this
   ·have:0< b^2:=by positivity
    have:=mulPos hD this
    nlinarith[Qe (2*A*a+B*b)]
  ·have:0< b^2:=by positivity
   have:=mulPos hD this
   nlinarith[Qe (2*A*a+B*b)]
 by_contra h
 push_neg at h
 nlinarith
lemma grONP {S:Finset ι} {W:ι→ι→ℝ} {f g:ι→ℝ}
  (h:∀a b:ℝ,(a≠0∨b≠0)→ quF S W (λ i↦ a*f i+b*g i)<0):
  biF S W f f<0 ∧
   0<4*biF S W f f*biF S W g g -
    (biF S W f g+biF S W g f)^2:=by
 set A:=biF S W f f
 set B:=biF S W f g+biF S W g f
 set C:=biF S W g g
 have hq:∀a b:ℝ,(a≠0∨b≠0)→ A*a^2+B*a*b+C*b^2<0:=by
  intro a b a6
  have:=h a b a6
  rw[quFC] at this
  linarith
 have hA:A<0:=by simpa using hq 1 0 (Or.inl one_ne_zero)
 refine ⟨hA,?_⟩
 have h2:=hq B (-2*A) (Or.inr (by intro h0;apply hA.ne;linarith))
 have:A*B^2+B*B*(-2*A)+C*(-2*A)^2=A*(4*A*C-B^2):=by ring
 rw[this] at h2
 by_contra d6
 push_neg at d6
 nlinarith
end
end NegativePlane
section MinkowskiPlane
open scoped BigOperators Real
noncomputable section
open Real Finset
def eF (θ x y:ℝ):ℝ:=2*x*y/sin θ-cos θ/sin θ*(x^2+y^2)
def edB (θ x y x' y':ℝ):ℝ:=
 (x*y'+x'*y)/sin θ-cos θ/sin θ*(x*x'+y*y')
def poF (k:ℕ) (θ g:ℕ→ℝ):ℝ:=
 ∑m∈range k,eF (θ m) (g m) (g ((m+1)%k))
def poB (k:ℕ) (θ g g':ℕ→ℝ):ℝ:=
 ∑m∈range k,edB (θ m) (g m) (g ((m+1)%k)) (g' m) (g' ((m+1)%k))
structure VaG (k:ℕ) (θ:ℕ→ℝ):Prop where
 three_le:3≤ k
 pos:∀m< k,0<θ m
 lt_pi:∀m< k,θ m<π
 sum_eq:∑m∈range k,θ m=2*π
def NoPP {α:Type*} (q:(α→ℝ)→ℝ):Prop:=
 ∀f g:α→ℝ,¬∀a b:ℝ,(a≠0∨b≠0)→0< q (λ m↦ a*f m+b*g m)
lemma edFC (θ x y x' y' a b:ℝ):
  eF θ (a*x+b*x') (a*y+b*y') =
   a^2*eF θ x y+2*(a*b)*edB θ x y x' y'+b^2*eF θ x' y':=by
 unfold eF edB
 ring
lemma poFC (k:ℕ) (θ g g':ℕ→ℝ) (a b:ℝ):
  poF k θ (λ m↦ a*g m+b*g' m) =
   a^2*poF k θ g+2*(a*b)*poB k θ g g'+b^2*poF k θ g':=by
 unfold poF poB
 simp only[edFC,mul_sum,←sum_add_distrib]
lemma noPPO {α:Type*} (q:(α→ℝ)→ℝ) (c:ℝ) (L₁ L₂:(α→ℝ)→ℝ)
  (hL:∀(a b:ℝ) (f g:α→ℝ),L₁ (λ m↦ a*f m+b*g m)=a*L₁ f+b*L₁ g)
  (hq:∀f,q f=c*L₁ f*L₂ f):NoPP q:=by
 intro f g h
 by_cases z8:L₁ g≠0∨-L₁ f≠0
 ·have:=h (L₁ g) (-L₁ f) z8
  rw[hq,hL] at this
  have h0:L₁ g*L₁ f+-L₁ f*L₁ g=0:=by ring
  rw[h0] at this
  simp at this
 ·push_neg at z8
  have:=h 1 0 (Or.inl one_ne_zero)
  rw[hq,hL] at this
  have h0:(1:ℝ)*L₁ f+0*L₁ g=0:=by
   have:L₁ f=0:=by linarith [z8.2]
   rw[this];ring
  rw[h0] at this
  simp at this
lemma edFME (α β x y z:ℝ) (h1:sin α≠0) (h2:sin β≠0)
  (h3:sin (α+β)≠0):
  eF (α+β) x z-eF α x y-eF β y z =
   (sin (α+β)*y-sin β*x-sin α*z)^2/(sin (α+β)*sin α*sin β):=by
 unfold eF
 have hs:=sin_add α β
 have hc:=cos_add α β
 field_simp
 rw[hs,hc]
 have e1:=sin_sq_add_cos_sq α
 have e2:=sin_sq_add_cos_sq β
 linear_combination (x^2*sin β^2)*e1+(z^2*sin α^2)*e2
lemma edFM {α β:ℝ} (hα:0<α) (hβ:0<β) (t5:α+β<π) (x y z:ℝ):
  eF α x y+eF β y z≤ eF (α+β) x z:=by
 have s1:0< sin α:=Ql hα (by linarith)
 have s2:0< sin β:=Ql hβ (by linarith)
 have s3:0< sin (α+β):=Ql (by linarith) t5
 have:=edFME α β x y z s1.ne' s2.ne' s3.ne'
 have:0≤(sin (α+β)*y-sin β*x-sin α*z)^2/(sin (α+β)*sin α*sin β):=by
  positivity
 linarith
lemma edFT (a b x y z:ℝ) (ha:sin a≠0) (hb:sin b≠0)
  (hc:sin (2*π-a-b)≠0):
  eF a x y+eF b y z+eF (2*π-a-b) z x =
   (sin b*x+sin (2*π-a-b)*y+sin a*z)^2 /
    (sin a*sin b*sin (2*π-a-b)):=by
 have hs:sin (2*π-a-b)=-(sin a*cos b+cos a*sin b):=by
  rw[show 2*π-a-b=-(a+b)+2*π by ring,sin_add_two_pi,sin_neg,sin_add]
 have hco:cos (2*π-a-b)=cos a*cos b-sin a*sin b:=by
  rw[show 2*π-a-b=-(a+b)+2*π by ring,cos_add_two_pi,cos_neg,cos_add]
 unfold eF
 rw[hco]
 rw[hs] at hc ⊢
 have fn:sin a*cos b+cos a*sin b≠0:=fun h=>hc (by rw [h];ring)
 rw[div_neg,neg_mul,mul_neg,div_neg,div_neg]
 field_simp
 have e1:=sin_sq_add_cos_sq a
 have e2:=sin_sq_add_cos_sq b
 linear_combination (-x^2*sin b^2)*e1+(-z^2*sin a^2)*e2
lemma edFP (α g₀ g₁ g₂ g₃:ℝ) (hs:sin α≠0):
  eF α g₀ g₁+eF (π-α) g₁ g₂+eF α g₂ g₃+eF (π-α) g₃ g₀ =
   2/sin α*((g₀+g₂)*(g₁+g₃)):=by
 unfold eF
 rw[sin_pi_sub,cos_pi_sub]
 field_simp
 ring
lemma suRSM (k:ℕ) (G:ℕ→ℝ):
  ∑m∈range k,G ((m+1)%k)=∑m∈range k,G m:=by
 rcases k with _ | n
 ·simp
 ·rw [sum_range_succ,Finset.sum_range_succ' G]
  have h1:∀m∈range n,G ((m+1)%(n+1))=G (m+1):=by
   intro m hm
   rw[Qf (by simp at hm;omega)]
  rw[Qa rfl h1,Nat.mod_self]
lemma suRR (k r:ℕ) (G:ℕ→ℝ):
  ∑m∈range k,G ((m+r)%k)=∑m∈range k,G m:=by
 induction r generalizing G with
 | zero =>
  refine Qa rfl λ m hm↦ ?_
  rw[Nat.add_zero,Qf (mem_range.1 hm)]
 | succ r ih =>
  rw[←ih G,←suRSM k (λ j↦ G ((j+r)%k))]
  refine Qa rfl λ m _↦ ?_
  simp only[Nat.mod_add_mod]
  congr 2
  omega
lemma poFR (k r:ℕ) (θ g:ℕ→ℝ):
  poF k (λ m↦ θ ((m+r)%k)) (λ m↦ g ((m+r)%k))=poF k θ g:=by
 unfold poF
 rw[←suRR k r (λ j↦ eF (θ j) (g j) (g ((j+1)%k)))]
 refine Qa rfl λ m _↦ ?_
 simp only[Nat.mod_add_mod]
 congr 3
 omega
lemma VaG.rot {k:ℕ} {θ:ℕ→ℝ} (hv:VaG k θ) (r:ℕ):
  VaG k (λ m↦ θ ((m+r)%k)) where
 three_le:=hv.three_le
 pos m _:=hv.pos _ (Zx _ (by have:=hv.three_le;omega))
 lt_pi m _:=hv.lt_pi _ (Zx _ (by have:=hv.three_le;omega))
 sum_eq:=by rw [suRR k r θ];exact hv.sum_eq
lemma noPPO2 {k r:ℕ} {θ:ℕ→ℝ}
  (h:NoPP (poF k (λ m↦ θ ((m+r)%k)))):NoPP (poF k θ):=by
 intro f g z8
 apply h (λ m↦ f ((m+r)%k)) (λ m↦ g ((m+r)%k))
 intro a b a6
 have:=z8 a b a6
 rw[←poFR k r] at this
 exact this
lemma poFLM (j:ℕ) (θ g:ℕ→ℝ) (hα:0<θ j) (hβ:0<θ (j+1))
  (t5:θ j+θ (j+1)<π):
  poF (j+2) θ g≤ poF (j+1) (Function.update θ j (θ j+θ (j+1))) g:=by
 unfold poF
 rw[sum_range_succ,sum_range_succ,sum_range_succ]
 have h1:∑m∈range j,eF (θ m) (g m) (g ((m+1)%(j+2))) =
   ∑m∈range j,eF (Function.update θ j (θ j+θ (j+1)) m) (g m)
    (g ((m+1)%(j+1))):=by
  refine Qa rfl λ m hm↦ ?_
  have e8:=mem_range.1 hm
  rw[Zt (by omega),Qf (by omega),
   Qf (by omega)]
 rw[h1,Function.update_self,Qf (by omega:j+1< j+2),
  show j+1+1=j+2 by ring,Nat.mod_self,Nat.mod_self]
 have:=edFM hα hβ t5 (g j) (g (j+1)) (g 0)
 linarith
lemma VaG.merge {j:ℕ} {θ:ℕ→ℝ} (hv:VaG (j+2) θ) (hj:2≤ j)
  (t5:θ j+θ (j+1)<π):
  VaG (j+1) (Function.update θ j (θ j+θ (j+1))) where
 three_le:=by omega
 pos m hm:=by
  rcases X1 m j with rfl | a5
  ·rw [Function.update_self];linarith [hv.pos m (by omega),hv.pos (m+1) (by omega)]
  ·rw [Zt a5];exact hv.pos m (by omega)
 lt_pi m hm:=by
  rcases X1 m j with rfl | a5
  ·rw [Function.update_self];exact t5
  ·rw [Zt a5];exact hv.lt_pi m (by omega)
 sum_eq:=by
  have:=hv.sum_eq
  rw[sum_range_succ,sum_range_succ] at this
  rw[sum_range_succ,Function.update_self]
  have h1:∑m∈range j,Function.update θ j (θ j+θ (j+1)) m=∑m∈range j,θ m:=
   Qa        rfl λ   m hm↦ by
    rw[Zt (by have:=mem_range.1 hm;omega)]
  rw[h1];linarith
lemma poFT (θ g:ℕ→ℝ):
  poF 3 θ g=eF (θ 0) (g 0) (g 1)+eF (θ 1) (g 1) (g 2) +
   eF (θ 2) (g 2) (g 0):=by
 simp[poF,sum_range_succ]
lemma poFF2 (θ g:ℕ→ℝ):
  poF 4 θ g=eF (θ 0) (g 0) (g 1)+eF (θ 1) (g 1) (g 2) +
   eF (θ 2) (g 2) (g 3)+eF (θ 3) (g 3) (g 0):=by
 simp[poF,sum_range_succ]
lemma noPPT {θ:ℕ→ℝ} (hv:VaG 3 θ):NoPP (poF 3 θ):=by
 have c6:=hv.sum_eq
 simp only[sum_range_succ,Finset.sum_range_zero,zero_add] at c6
 have h2:θ 2=2*π-θ 0-θ 1:=by linarith
 have hs:∀m<3,sin (θ m)≠0:=fun m hm =>
  (Ql (hv.pos m hm) (hv.lt_pi m hm)).ne'
 have de:=hs 2 (by norm_num)
 rw[h2] at de
 refine noPPO _ (1/(sin (θ 0)*sin (θ 1)*sin (θ 2)))
  (λ g↦ sin (θ 1)*g 0+sin (θ 2)*g 1+sin (θ 0)*g 2)
  (λ g↦ sin (θ 1)*g 0+sin (θ 2)*g 1+sin (θ 0)*g 2) ?_ ?_
 ·intro a b f g;ring
 ·intro g
  rw[poFT,h2,edFT _ _ _ _ _ (hs 0 (by norm_num)) (hs 1 (by norm_num))
   de]
  ring
lemma noPPP {θ:ℕ→ℝ} (hv:VaG 4 θ)
  (fy:θ 1=π-θ 0) (aj:θ 2=θ 0) (ij:θ 3=π-θ 0):
  NoPP (poF 4 θ):=by
 have hs:sin (θ 0)≠0:=
  (Ql (hv.pos 0 (by norm_num)) (hv.lt_pi 0 (by norm_num))).ne'
 refine noPPO _ (2/sin (θ 0)) (λ g↦ g 0+g 2) (λ g↦ g 1+g 3) ?_ ?_
 ·intro a b f g;ring
 ·intro g
  rw[poFF2,fy,aj,ij,edFP _ _ _ _ _ hs]
  ring
lemma exSPO {k:ℕ} {θ:ℕ→ℝ} (hv:VaG k θ) (hk:4≤ k):
  (∃m< k,θ m+θ ((m+1)%k)<π) ∨
   (k=4∧θ 1=π-θ 0∧θ 2=θ 0∧θ 3=π-θ 0):=by
 by_contra b5
 push_neg at b5
 obtain ⟨an,b32⟩:=b5
 have b17:∑m∈range k,(θ m+θ ((m+1)%k))=4*π:=by
  rw[sum_add_distrib,suRSM k θ,hv.sum_eq];ring
 have z7:∑m∈range k,(π:ℝ)≤∑m∈range k,(θ m+θ ((m+1)%k)):=
  QY λ m hm↦ an m (mem_range.1 hm)
 rw[b17,sum_const,Finset.card_range,nsmul_eq_mul] at z7
 have hk4:(k:ℝ)≤4:=by nlinarith [X8]
 have dl:k=4:=by
  have:k≤4:=by exact_mod_cast hk4
  omega
 subst dl
 have hs:=hv.sum_eq
 simp only[sum_range_succ,Finset.sum_range_zero,zero_add] at hs
 have a0:=an 0 (by norm_num)
 have a1:=an 1 (by norm_num)
 have a2:=an 2 (by norm_num)
 have a3:=an 3 (by norm_num)
 norm_num at a0 a1 a2 a3
 apply b32 rfl<;>linarith
theorem poFNP:∀(k:ℕ) (θ:ℕ→ℝ),VaG k θ→ NoPP (poF k θ):=by
 intro k
 induction k using Nat.strong_induction_on with
 | _ k ih =>
 intro θ hv
 have hk3:=hv.three_le
 rcases Zm k 4 with hk | hk
 ·have:k=3:=by omega
  subst this
  exact noPPT hv
 rcases exSPO hv hk with ⟨m,hm,an⟩ | ⟨rfl,h1,h2,h3⟩
 ·
  obtain ⟨j,rfl⟩:∃j,k=j+2:=⟨k-2,by omega⟩
  set r:=m+2 with hr
  set θ':ℕ→ℝ:=fun i=>θ ((i+r)%(j+2)) with hθ'
  have gh:VaG (j+2) θ':=hv.rot r
  have e1:θ' j=θ m:=by
   simp only[θ',r]
   rw[show j+(m+2)=m+(j+2) by ring,Nat.add_mod_right,Qf hm]
  have e2:θ' (j+1)=θ ((m+1)%(j+2)):=by
   simp only[θ',r]
   rw[show j+1+(m+2)=(m+1)+(j+2) by ring,Nat.add_mod_right]
  have gj:θ' j+θ' (j+1)<π:=by rw [e1,e2];exact an
  apply noPPO2 (r:=r)
  have hm6:=ih (j+1) (by omega) _ (gh.merge (by omega) gj)
  intro f g z8
  apply hm6 f g
  intro a b a6
  exact Qt (z8 a b a6)
   (poFLM j θ' _ (gh.pos j (by omega)) (gh.pos (j+1) (by omega)) gj)
 ·exact noPPP hv h1 h2 h3
theorem poFM {k:ℕ} {θ:ℕ→ℝ} (hv:VaG k θ) (p g:ℕ→ℝ)
  (hp:0< poF k θ p):
  poF k θ p*poF k θ g≤ poB k θ p g^2:=by
 by_contra c7
 push_neg at c7
 apply poFNP k θ hv p g
 intro a b a6
 rw[poFC]
 set A:=poF k θ p
 set B:=poB k θ p g
 set C:=poF k θ g
 have key:A*(A*a^2+2*(a*b)*B+C*b^2) =
   (A*a+B*b)^2+(A*C-B^2)*b^2:=by ring
 have b6:0<(A*a+B*b)^2+(A*C-B^2)*b^2:=by
  rcases X1 b 0 with hb | hb
  ·subst hb
   have ha:a≠0:=by tauto
   have:A*a≠0:=Qg hp.ne' ha
   simpa using Wl (Wn.2 this) 2 |>.trans_eq (sq_abs _)
  ·have:0<(A*C-B^2)*b^2:=mulPos (by linarith) (by positivity)
   nlinarith[Qe (A*a+B*b)]
 have:0< A*(A*a^2+2*(a*b)*B+C*b^2):=by rw [key];exact b6
 have:=(pos_iff_pos_of_mul_pos this).1 hp
 linarith
end
end MinkowskiPlane
section HilbertLorentz
open scoped BigOperators
noncomputable section
open Classical
section Core
variable {κ:Type*} [Fintype κ]
def maB (H:κ→κ→ℝ) (x w:κ→ℝ):ℝ:=∑i,∑j,H i j*x i*w j
def wN (D:κ→ℝ) (x:κ→ℝ):ℝ:=∑i,D i*x i^2
def wI (D:κ→ℝ) (x w:κ→ℝ):ℝ:=∑i,D i*x i*w i
lemma maBAS (H:κ→κ→ℝ) (x w:κ→ℝ) (t:ℝ):
  maB H (λ i↦ x i+t*w i) (λ i↦ x i+t*w i) =
   maB H x x+t*(maB H x w+maB H w x)+t^2*maB H w w:=by
 unfold maB
 simp only[mul_sum,←sum_add_distrib]
 refine Qa rfl λ i _↦ Qa rfl λ j _↦ ?_
 ring
lemma maBC (H:κ→κ→ℝ) (hs:∀i j,H i j=H j i) (x w:κ→ℝ):
  maB H x w=maB H w x:=by
 unfold maB
 rw[Xk]
 refine Qa rfl λ i _↦ Qa rfl λ j _↦ ?_
 rw[hs];ring
lemma wNAS (D x w:κ→ℝ) (t:ℝ):
  wN D (λ i↦ x i+t*w i)=wN D x+t*(2*wI D x w)+t^2*wN D w:=by
 unfold wN wI
 simp only[mul_sum,←sum_add_distrib]
 refine Qa rfl λ i _↦ ?_
 ring
lemma maBS (H:κ→κ→ℝ) (x:κ→ℝ) (c:ℝ):
  maB H (λ i↦ c*x i) (λ i↦ c*x i)=c^2*maB H x x:=by
 unfold maB
 simp only[mul_sum]
 refine Qa rfl λ i _↦ Qa rfl λ j _↦ ?_
 ring
lemma wNS (D x:κ→ℝ) (c:ℝ):wN D (λ i↦ c*x i)=c^2*wN D x:=by
 unfold wN
 simp only[mul_sum]
 refine Qa rfl λ i _↦ ?_
 ring
lemma wNN {D:κ→ℝ} (hD:∀i,0< D i) (x:κ→ℝ):0≤ wN D x:=
 Qq λ i _↦ Qd (hD i).le (Qe _)
lemma eqZOW {D:κ→ℝ} (hD:∀i,0< D i) {x:κ→ℝ}
  (hx:wN D x=0) (i:κ):x i=0:=by
 have:=(Qs λ i _↦ Qd (hD i).le (Qe (x i))).1
  hx i (Finset.mem_univ _)
 rcases Qk.1 this with h | h
 ·exact absurd h (hD i).ne'
 ·exact Ze (n:=2) (by norm_num) |>.1 h
lemma eqZOL {a c:ℝ} (h:∀t:ℝ,a*t+c*t^2≤0):a=0:=by
 have h1:=h (a/(1+|c|))
 have hc:0<1+|c|:=by positivity
 have h2:a*(a/(1+|c|))+c*(a/(1+|c|))^2 =
   a^2*(1+|c|+c)/(1+|c|)^2:=by
  field_simp
 rw[h2] at h1
 have h3:0<1+|c|+c:=by have:=Zh c;linarith
 have h4:a^2*(1+|c|+c)≤0:=by
  have:=div_nonpos_iff.1 h1
  rcases this with ⟨_,h⟩ | ⟨h,_⟩
  ·nlinarith [Qe (1+|c|)]
  ·exact h
 have:a^2≤0:=by nlinarith [Qe a]
 exact Ze (n:=2) (by norm_num) |>.1 (Q0 this (Qe a))
lemma fiV (H:κ→κ→ℝ) (D:κ→ℝ) (lam:ℝ) (y w:κ→ℝ)
  (br:∀t:ℝ,maB H (λ i↦ y i+t*w i) (λ i↦ y i+t*w i) ≤
   lam*wN D (λ i↦ y i+t*w i))
  (hy:maB H y y=lam*wN D y):
  maB H y w+maB H w y=lam*(2*wI D y w):=by
 have:=eqZOL (a:=maB H y w+maB H w y-lam*(2*wI D y w))
  (c:=maB H w w-lam*wN D w) λ t↦ by
   have h:=br t
   rw[maBAS,wNAS] at h
   nlinarith
 linarith
def maV (H:κ→κ→ℝ) (x:κ→ℝ) (i:κ):ℝ:=∑j,H i j*x j
lemma maBES (H:κ→κ→ℝ) (x w:κ→ℝ):
  maB H x w=∑i,x i*maV H w i:=by
 unfold maB maV
 refine Qa rfl λ i _↦ ?_
 rw[mul_sum]
 refine Qa rfl λ j _↦ ?_
 ring
lemma matBil_eq_sum_matVec' (H:κ→κ→ℝ) (hs:∀i j,H i j=H j i) (x w:κ→ℝ):
  maB H x w=∑j,w j*maV H x j:=by
 rw[maBC H hs,maBES]
lemma poOEN (H:κ→κ→ℝ) (D:κ→ℝ) (c:ℝ)
  (oz:∀i j,i≠j→0≤ H i j)
  (az:∀U:Finset κ,U.Nonempty→ U≠Finset.univ→∃i∈U,∃j∉U,0< H i j)
  (v:κ→ℝ) (o4:∀i,0≤ v i) (hv:∃i,v i≠0)
  (vr:∀i,maV H v i=c*D i*v i):∀i,0< v i:=by
 by_contra b5
 push_neg at b5
 obtain ⟨i₀,hi₀⟩:=b5
 set U:=Finset.univ.filter (λ i↦ v i=0)
 have hU:U.Nonempty:=⟨i₀,by simp [U];linarith [o4 i₀]⟩
 have mb:U≠Finset.univ:=by
  obtain ⟨k,hk⟩:=hv
  intro h
  have:k∈U:=h ▸ Finset.mem_univ k
  simp[U] at this
  exact hk this
 obtain ⟨i,hi,j,hj,a9⟩:=az U hU mb
 simp only[U,mem_filter,Finset.mem_univ,true_and] at hi hj
 have hvj:0< v j:=Qo (o4 j) (Ne.symm hj)
 have h1:=vr i
 rw[hi,mul_zero] at h1
 have a5:i≠j:=fun h=>hj (h ▸ hi)
 have h2:0< maV H v i:=by
  unfold maV
  rw[←Z5 _ _ (Finset.mem_univ j)]
  have:0≤∑k∈Finset.univ.erase j,H i k*v k:=by
   refine Qq λ k _↦ ?_
   rcases X1 i k with rfl | bv
   ·rw [hi,mul_zero]
   ·exact Qd (oz i k bv) (o4 k)
  have:0< H i j*v j:=mulPos a9 hvj
  linarith
 linarith
theorem noOHO (H:κ→κ→ℝ) (hs:∀i j,H i j=H j i)
  (oz:∀i j,i≠j→0≤ H i j)
  (az:∀U:Finset κ,U.Nonempty→ U≠Finset.univ→∃i∈U,∃j∉U,0< H i j)
  (h:κ→ℝ) (hh:∀i,0< h i) (hb:∀i,0< maV H h i)
  (wj:∀f,maB H f f≤∑i,h i/maV H h i*maV H f i^2)
  (x:κ→ℝ) (hx:∑i,maV H h i*x i=0):maB H x x≤0:=by
 set b:=maV H h with e56
 set D:κ→ℝ:=fun i=> b i/h i with e59
 have hD:∀i,0< D i:=fun i=>Q8 (hb i) (hh i)
 have hDh:∀i,D i*h i=b i:=fun i=>div_mul_cancel₀ _ (hh i).ne'
 by_contra b6
 push_neg at b6
 set V:Set (κ→ℝ):={z | ∑i,b i*z i=0}
 have hV2:∀z w,z∈V→ w∈V→∀t:ℝ,(λ i↦ z i+t*w i)∈V:=by
  intro z w hz hw t
  simp only[V,Set.mem_setOf_eq] at hz hw ⊢
  simp only[mul_add,sum_add_distrib]
  rw[hz]
  simp only[Z0 (b _) t,←mul_sum,hw,mul_zero,add_zero]
 have hV4:∀z,z∈V→∀c:ℝ,(λ i↦ c*z i)∈V:=by
  intro z hz c
  simp only[V,Set.mem_setOf_eq] at hz ⊢
  simp only[Z0 (b _) c,←mul_sum,hz,mul_zero]
 set R:ℝ:=∑i,(1+1/D i)
 have tc:∀z,wN D z=1→‖z‖≤ R:=by
  intro z hz
  have hR:0≤ R:=Qq λ i _↦ by have:=hD i;positivity
  refine (pi_norm_le_iff_of_nonneg hR).2 λ i↦ ?_
  have hzi:D i*z i^2≤1:=by
   rw[←hz]
   exact QB (f:=fun i=> D i*z i^2)
    (λ i _↦ Qd (hD i).le (Qe _)) (Finset.mem_univ i)
  have h1:z i^2≤1/D i:=by rw [leDiv (hD i)];linarith
  have h2:|z i| ≤1+1/D i:=by
   nlinarith[sq_abs (z i),Qj (z i),Qe (|z i|-1)]
  rw[Real.norm_eq_abs]
  calc
   |z i| ≤1+1/D i:=h2
   _≤ R:=QB (f:=fun i=>1+1/D i)
     (λ i _↦ by have:=hD i;positivity) (Finset.mem_univ i)
 have ps:Continuous λ z:κ→ℝ↦ maB H z z:=by
  unfold maB;fun_prop
 have hcN:Continuous λ z:κ→ℝ↦ wN D z:=by
  unfold wN;fun_prop
 have hcL:Continuous λ z:κ→ℝ↦ ∑i,b i*z i:=by fun_prop
 have w6:∀z,z≠0→0< wN D z:=by
  intro z hz
  rcases (wNN hD z).lt_or_eq with h | h
  ·exact h
  ·exact absurd (funext λ i↦ eqZOW hD h.symm i) hz
 have te:∀z,z≠0→ wN D (λ i↦ (wN D z)⁻¹^(1/2:ℝ)*z i)=1:=by
  intro z hz
  rw[wNS]
  have:=w6 z hz
  rw[←Real.rpow_natCast,←X7 (by positivity)]
  norm_num
  field_simp
 set KV:={z:κ→ℝ | wN D z=1∧∑i,b i*z i=0}
 have hKV:IsCompact KV:=by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  ·exact (isClosed_eq hcN Qm).inter (isClosed_eq hcL Qm)
  ·exact (Metric.isBounded_closedBall (x:=(0:κ→ℝ)) (r:=R)).subset λ z hz↦ by
    simpa using tc z hz.1
 have g2:x≠0:=by
  rintro rfl
  simp[maB] at b6
 set x':=fun i=>(wN D x)⁻¹^(1/2:ℝ)*x i
 have rs:x'∈KV:=⟨te x g2,hV4 x hx _⟩
 obtain ⟨y,q6,oi⟩:=hKV.exists_isMaxOn ⟨x',rs⟩ ps.continuousOn
 set lam:=maB H y y
 have hlp:0< lam:=by
  have h1:maB H x' x'≤ lam:=oi rs
  have hq:maB H x' x'=((wN D x)⁻¹^(1/2:ℝ))^2*maB H x x:=maBS _ _ _
  have:0< maB H x' x':=by
   rw[hq]
   have:0<(wN D x)⁻¹^(1/2:ℝ):=by have:=w6 x g2;positivity
   positivity
  linarith
 have b90:∀z∈V,maB H z z≤ lam*wN D z:=by
  intro z hz
  by_cases cw:z=0
  ·subst cw;simp [maB,wN]
  ·have oh:(λ i↦ (wN D z)⁻¹^(1/2:ℝ)*z i)∈KV:=
    ⟨te z cw,hV4 z hz _⟩
   have h1:=oi oh
   simp only[Set.mem_setOf_eq] at h1
   rw[maBS] at h1
   have hN:=w6 z cw
   have hc:((wN D z)⁻¹^(1/2:ℝ))^2=(wN D z)⁻¹:=by
    rw[←Real.rpow_natCast,←X7 (by positivity)];norm_num
   rw[hc] at h1
   have:=mulLeL h1 hN.le
   rw[←mul_assoc,mul_inv_cancel₀ hN.ne',one_mul] at this
   linarith
 have cy:wN D y=1:=q6.1
 have rg:y∈V:=q6.2
 have hv3:∀w∈V,maB H y w=lam*wI D y w:=by
  intro w hw
  have:=fiV H D lam y w (λ t↦ b90 _ (hV2 y w rg hw t))
   (by rw [cy,mul_one])
  rw[maBC H hs w y] at this
  linarith
 set r:κ→ℝ:=fun i=>maV H y i-lam*D i*y i
 have hrh:∑i,r i*h i=0:=by
  have h1:∑i,maV H y i*h i=∑i,b i*y i:=by
   calc
    ∑i,maV H y i*h i=maB H h y:=by
      rw[maBES];exact Qa rfl λ i _↦ QO _ _
    _=∑i,b i*y i:=by
      rw[matBil_eq_sum_matVec' H hs];exact Qa rfl λ i _↦ QO _ _
  have h2:∑i,lam*D i*y i*h i=lam*∑i,b i*y i:=by
   rw[mul_sum]
   exact Qa rfl λ i _↦ by rw [←hDh i];ring
  simp only[r,sub_mul,sum_sub_distrib,h1,h2]
  rw[show ∑i,b i*y i=0 from rg];ring
 have hrw:∀w∈V,∑i,r i*w i=0:=by
  intro w hw
  have:=hv3 w hw
  rw[matBil_eq_sum_matVec' H hs] at this
  simp only[r,sub_mul,sum_sub_distrib]
  have h2:∑i,lam*D i*y i*w i=lam*wI D y w:=by
   rw[wI,mul_sum];exact Qa rfl λ i _↦ by ring
  rw[h2,←this,Qh]
  exact Qa rfl λ i _↦ QO _ _
 haveI:Nonempty κ:=by
  by_contra hc
  exact g2 (funext λ i↦ absurd ⟨i⟩ hc)
 have ca:0<∑i,b i*h i:=
  Finset.sum_pos (λ i _↦ mulPos (hb i) (hh i)) ⟨Classical.arbitrary κ,Finset.mem_univ _⟩
 have ot:∀i,r i=0:=by
  set α:=(∑i,b i*r i)/∑i,b i*h i
  have hwV:(λ i↦ r i+(-α)*h i)∈V:=by
   simp only[V,Set.mem_setOf_eq,mul_add,sum_add_distrib]
   simp only[Z0 (b _) (-α),←mul_sum]
   simp only[α];field_simp;ring
  have:=hrw _ hwV
  simp only[mul_add,sum_add_distrib] at this
  have h3:∑i,r i*(-α*h i)=0:=by
   simp only[Z0 (r _) (-α),←mul_sum,hrh,mul_zero]
  rw[h3,add_zero] at this
  have j1:∑i,r i^2=0:=by rw [←this];simp [sq]
  intro i
  have:=(Qs λ i _↦ Qe (r i)).1 j1 i
   (Finset.mem_univ _)
  exact Ze (n:=2) (by norm_num) |>.1 this
 have vr:∀i,maV H y i=lam*D i*y i:=fun i=>by
  have:=ot i;simp only [r] at this;linarith
 have g3:1≤ lam:=by
  have h1:=wj y
  have h2:∑i,h i/b i*maV H y i^2=lam^2*wN D y:=by
   rw[wN,mul_sum]
   refine Qa rfl λ i _↦ ?_
   rw[vr i]
   have:=hh i;have:=hb i
   simp only[D];field_simp
  rw[h2,cy] at h1
  nlinarith
 set K:={z:κ→ℝ | wN D z=1}
 have hK:IsCompact K:=by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq hcN Qm) ?_
  exact (Metric.isBounded_closedBall (x:=(0:κ→ℝ)) (r:=R)).subset λ z hz↦ by
   simpa using tc z hz
 obtain ⟨z,oh,of⟩:=hK.exists_isMaxOn ⟨y,cy⟩ ps.continuousOn
 set mu:=maB H z z
 have o1:∀w,maB H w w≤ mu*wN D w:=by
  intro w
  by_cases q8:w=0
  ·subst q8;simp [maB,wN]
  ·have rv:(λ i↦ (wN D w)⁻¹^(1/2:ℝ)*w i)∈K:=te w q8
   have h1:=of rv
   simp only[Set.mem_setOf_eq] at h1
   rw[maBS] at h1
   have hN:=w6 w q8
   have hc:((wN D w)⁻¹^(1/2:ℝ))^2=(wN D w)⁻¹:=by
    rw[←Real.rpow_natCast,←X7 (by positivity)];norm_num
   rw[hc] at h1
   have:=mulLeL h1 hN.le
   rw[←mul_assoc,mul_inv_cancel₀ hN.ne',one_mul] at this
   linarith
 have hag:∀w:κ→ℝ,maB H w w≤ maB H (λ i↦ |w i|) (λ i↦ |w i|):=by
  intro w
  unfold maB
  refine QY λ i _↦ QY λ j _↦ ?_
  rcases X1 i j with rfl | a9
  ·rw [mul_assoc,mul_assoc,←abs_mul_abs_self (w i)]
  ·rw [mul_assoc,mul_assoc,←Wo (w i) (w j)]
   exact mulLeL (QH _) (oz i j a9)
 have zt:∀w:κ→ℝ,wN D (λ i↦ |w i|)=wN D w:=by
  intro w;simp [wN,sq_abs]
 have nf:∀w,maB H w w=mu*wN D w→∀i,maV H w i=mu*D i*w i:=by
  intro w hw
  have xy:∀v,maB H w v=mu*wI D w v:=by
   intro v
   have:=fiV H D mu w v (λ t↦ o1 _) hw
   rw[maBC H hs v w] at this
   linarith
  set r':κ→ℝ:=fun i=>maV H w i-mu*D i*w i
  have:∑i,r' i*r' i=0:=by
   have:=xy r'
   rw[matBil_eq_sum_matVec' H hs] at this
   simp only[r',sub_mul,sum_sub_distrib]
   have h2:∑i,mu*D i*w i*r' i=mu*wI D w r':=by
    rw[wI,mul_sum];exact Qa rfl λ i _↦ by ring
   rw[h2,←this,Qh]
   exact Qa rfl λ i _↦ QO _ _
  intro i
  have:=(Qs λ i _↦ mul_self_nonneg (r' i)).1 this i
   (Finset.mem_univ _)
  have:=Wx.1 this
  simp only[r'] at this
  linarith
 have kg:mu=1:=by
  have hz3:maB H (λ i↦ |z i|) (λ i↦ |z i|)=mu*wN D (λ i↦ |z i|):=by
   apply Q0 (o1 _)
   rw[zt,oh.out,mul_one]
   exact hag z
  have he:=nf _ hz3
  have h1:∑i,h i*maV H (λ i↦ |z i|) i=∑i,b i*|z i|:=by
   rw[←maBES,matBil_eq_sum_matVec' H hs]
   exact Qa rfl λ i _↦ by rw [QO]
  have h2:∑i,h i*maV H (λ i↦ |z i|) i=mu*∑i,b i*|z i|:=by
   rw[mul_sum]
   exact Qa rfl λ i _↦ by rw [he i,←hDh i];ring
  have cw:∃i,z i≠0:=by
   by_contra hc;push_neg at hc
   have:wN D z=0:=by simp [wN,hc]
   rw[oh.out] at this;exact one_ne_zero this
  have b6:0<∑i,b i*|z i|:=by
   obtain ⟨i,hi⟩:=cw
   exact sum_pos' (λ j _↦ Qd (hb j).le (Qj _))
    ⟨i,Finset.mem_univ _,mulPos (hb i) (Wn.2 hi)⟩
  have:(mu-1)*∑i,b i*|z i|=0:=by rw [sub_mul,←h2,h1];ring
  rcases Qk.1 this with h | h
  ·linarith
  ·linarith
 have hmg:lam≤ mu:=of cy
 have pe:lam=1:=by linarith
 have zi:maB H y y=mu*wN D y:=by rw [cy,kg,mul_one];exact pe
 have hy4:maB H (λ i↦ |y i|) (λ i↦ |y i|)=mu*wN D (λ i↦ |y i|):=by
  apply Q0 (o1 _)
  rw[zt,cy,mul_one]
  calc
   mu=maB H y y:=by rw [zi,cy,mul_one]
   _≤_:=hag y
 have he1:=nf _ zi
 have he2:=nf _ hy4
 have u5:∀(s:ℝ),∀i,maV H (λ j↦ (|y j|+s*y j)/2) i =
   mu*D i*((|y i|+s*y i)/2):=by
  intro s i
  have:maV H (λ j↦ (|y j|+s*y j)/2) i =
    (maV H (λ j↦ |y j|) i+s*maV H y i)/2:=by
   unfold maV
   rw[mul_sum,←sum_add_distrib,Finset.sum_div]
   exact Qa rfl λ j _↦ by ring
  rw[this,he1 i,he2 i];ring
 have zk:∀s:ℝ,(s=1∨s=-1)→(∃i,(|y i|+s*y i)/2≠0) →
   ∀i,0<(|y i|+s*y i)/2:=by
  intro s bg a5
  refine poOEN H D mu oz az _ (λ i↦ ?_) a5 (u5 s)
  rcases bg with rfl | rfl
  ·have:=Zh (y i);linarith
  ·have:=QH (y i);linarith
 have e60:∑i,b i*y i=0:=rg
 have v5:∃i,y i≠0:=by
  by_contra hc;push_neg at hc
  have:wN D y=0:=by simp [wN,hc]
  rw[cy] at this;exact one_ne_zero this
 by_cases hp:∃i,(|y i|+1*y i)/2≠0
 ·by_cases hm:∃i,(|y i|+(-1)*y i)/2≠0
  ·have h1:=zk 1 (Or.inl rfl) hp
   have h2:=zk (-1) (Or.inr rfl) hm
   obtain ⟨i⟩:Nonempty κ:=⟨Classical.choose v5⟩
   have a1:=h1 i
   have a2:=h2 i
   rcases le_or_gt 0 (y i) with i3 | i3
   ·rw [ZW i3] at a2;linarith
   ·rw [abs_of_neg i3] at a1;linarith
  ·push_neg at hm
   have z7:∀i,0≤ y i:=fun i=>by
    have:=hm i
    have:=Zh (y i)
    have:|y i|=y i:=by linarith
    rw[←this];exact Qj _
   obtain ⟨i,hi⟩:=v5
   have:0<∑i,b i*y i:=sum_pos' (λ j _↦ Qd (hb j).le (z7 j))
    ⟨i,Finset.mem_univ _,mulPos (hb i) (Qo (z7 i) (Ne.symm hi))⟩
   linarith
 ·push_neg at hp
  have d6:∀i,y i≤0:=fun i=>by
   have:=hp i
   have:|y i|=-y i:=by linarith
   have:=Qj (y i)
   linarith
  obtain ⟨i,hi⟩:=v5
  have:∑i,b i*y i<0:=by
   have:0<∑i,b i*(-y i):=sum_pos'
    (λ j _↦ Qd (hb j).le (by linarith [d6 j]))
    ⟨i,Finset.mem_univ _,mulPos (hb i) (by
     have:=Qo (d6 i) hi;linarith)⟩
   simp only[mul_neg,sum_neg_distrib] at this
   linarith
  linarith
end Core
section Finset
variable {ι:Type*}
def extS (S:Finset ι) (f:S→ℝ) (i:ι):ℝ:=if h:i∈S then f ⟨i,h⟩ else 0
lemma exSC (S:Finset ι) (f:S→ℝ) (i:S):extS S f i=f i:=by
 simp[extS,i.2]
theorem noNPO3 {S:Finset ι} {W:ι→ι→ℝ} (k5:∀i j,W i j=W j i)
  (b8:∀i∈S,∀j∈S,i≠j→ W i j≤0)
  (az:∀U⊆S,U.Nonempty→ U≠S→∃i∈U,∃j∈S,j∉U∧W i j<0)
  (h:ι→ℝ) (hh:∀i∈S,0< h i) (hb:∀i∈S,0< -∑j∈S,W i j*h j)
  (wj:∀f:ι→ℝ,-quF S W f ≤
   ∑i∈S,h i/(-∑j∈S,W i j*h j)*(∑j∈S,W i j*f j)^2):
  NoNP S W:=by
 intro f g z8
 set c:ι→ℝ:=fun i=>-∑j∈S,W i j*h j
 obtain ⟨x,hxneg,ro⟩:∃x:ι→ℝ,quF S W x<0∧∑i∈S,c i*x i=0:=by
  set α:=∑i∈S,c i*g i
  set β:=∑i∈S,c i*f i
  by_cases a6:α≠0∨-β≠0
  ·refine ⟨_,z8 α (-β) a6,?_⟩
   simp only[mul_add,sum_add_distrib]
   simp only[Z0 (c _) α,Z0 (c _) (-β),←mul_sum]
   ring
  ·push_neg at a6
   refine ⟨λ i↦ 1*f i+0*g i,z8 1 0 (Or.inl one_ne_zero),?_⟩
   simp only[one_mul,zero_mul,add_zero]
   linarith[a6.2]
 set H:S→ S→ℝ:=fun i j=>-W i j
 have hHs:∀i j,H i j=H j i:=fun i j=>by simp [H,k5]
 have hH2:∀i j,i≠j→0≤ H i j:=fun i j a9=>by
  have:=b8 i i.2 j j.2 (λ h↦ a9 (Subtype.ext h))
  simp only[H];linarith
 have hH1:∀U:Finset S,U.Nonempty→ U≠Finset.univ→∃i∈U,∃j∉U,0< H i j:=by
  intro U hU mb
  set U':Finset ι:=U.map (Function.Embedding.subtype _)
  have b7:U'⊆S:=fun i hi=>by
   obtain ⟨j,_,rfl⟩:=ZR.1 hi;exact j.2
  have a5:U'.Nonempty:=hU.map
  have aq:U'≠S:=by
   intro b9
   apply mb
   ext i
   simp only[Finset.mem_univ,iff_true]
   have:(i:ι)∈U':=by rw [b9];exact i.2
   obtain ⟨j,hj,x4⟩:=ZR.1 this
   rwa [show j=i from Subtype.ext x4] at hj
  obtain ⟨i,hi,j,e6,gq,hW⟩:=az U' b7 a5 aq
  obtain ⟨i',k9,rfl⟩:=ZR.1 hi
  refine ⟨i',k9,⟨j,e6⟩,λ hj↦ gq (ZR.2 ⟨_,hj,rfl⟩),?_⟩
  simp only[H];simpa using hW
 have c6:∀F:ι→ℝ,∑i:S,F i=∑i∈S,F i:=fun F=>ZG S F
 have pd:∀(y:ι→ℝ) (i:S),maV H (λ j↦ y j) i=-∑j∈S,W i j*y j:=by
  intro y i
  simp only[maV,H,neg_mul,sum_neg_distrib]
  rw[c6 (λ j↦ W i j*y j)]
 have ur:∀y:ι→ℝ,maB H (λ j↦ y j) (λ j↦ y j)=-quF S W y:=by
  intro y
  simp only[maB,H,quF,neg_mul,sum_neg_distrib]
  rw[c6 (λ i↦ ∑j:S,W i j*y i*y j)]
  congr 1
  refine Qa rfl λ i _↦ ?_
  exact c6 (λ j↦ W i j*y i*y j)
 have key:=noOHO H hHs hH2 hH1 (λ i↦ h i)
  (λ   i↦ hh i i.2) (λ   i↦ by rw [pd];exact hb i i.2) (λ   f'↦ by
   have h1:=wj (extS S f')
   have e2:maB H f' f'=-quF S W (extS S f'):=by
    rw[←ur (extS S f')];simp only [exSC]
   have e3:∀i,maV H f' i=-∑j∈S,W i j*extS S f' j:=fun i=>by
    rw[←pd];simp only [exSC]
   rw[e2]
   simp only[e3,pd,neg_sq]
   rw[c6 (λ i↦ h i/(-∑j∈S,W i j*h j)*(∑j∈S,W i j*extS S f' j)^2)]
   exact h1)
  (λ i↦ x i) (by
   simp only[pd]
   rw[c6 (λ i↦ (-∑j∈S,W i j*h j)*x i)]
   exact ro)
 rw[ur] at key
 linarith
lemma poBS (k:ℕ) (θ p:ℕ→ℝ):poB k θ p p=poF k θ p:=by
 unfold poB poF edB eF
 refine Qa rfl λ m _↦ ?_
 ring
theorem noNPO2 {S:Finset ι} {W:ι→ι→ℝ}
  (k5:∀i j,W i j=W j i) (b8:∀i∈S,∀j∈S,i≠j→ W i j≤0)
  (az:∀U⊆S,U.Nonempty→ U≠S→∃i∈U,∃j∈S,j∉U∧W i j<0)
  (h:ι→ℝ) (hh:∀i∈S,0< h i)
  (k:ι→ℕ) (θ:ι→ℕ→ℝ) (hθ:∀i∈S,VaG (k i) (θ i))
  (G:ι→(ι→ℝ)→ℕ→ℝ)
  (t7:∀f:ι→ℝ,∀i∈S,-∑j∈S,W i j*f j=poB (k i) (θ i) (G i h) (G i f))
  (ch:∀f:ι→ℝ,-quF S W f=∑i∈S,h i*poF (k i) (θ i) (G i f))
  (gz:∀i∈S,0< poF (k i) (θ i) (G i h)):
  NoNP S W:=by
 have hb:∀i∈S,-∑j∈S,W i j*h j=poF (k i) (θ i) (G i h):=fun i hi=>by
  rw[t7 h i hi,poBS]
 have wp:∀i∈S,0< -∑j∈S,W i j*h j:=fun i hi=>(hb i hi).symm ▸ gz i hi
 refine noNPO3 k5 b8 az h hh wp λ f↦ ?_
 rw[ch f]
 refine QY λ i hi↦ ?_
 rw[hb i hi]
 have hp:=gz i hi
 have j2:=poFM (hθ i hi) (G i h) (G i f) hp
 have hW:(∑j∈S,W i j*f j)^2=poB (k i) (θ i) (G i h) (G i f)^2:=by
  rw[←t7 f i hi,neg_sq]
 rw[hW,div_mul_eq_mul_div,X4]
 refine mulLeL ?_ (hh i hi).le
 rw[leDiv hp]
 linarith
end Finset
end
end HilbertLorentz
section Polytope
open scoped BigOperators
noncomputable section
open Classical
abbrev E3:=EuclideanSpace ℝ (Fin 3)
variable {ι:Type*}
def poK (S:Finset ι) (u:ι→ E3) (h:ι→ℝ):Set E3:=
 {x | ∀k∈S,inner ℝ (u k) x≤ h k}
def pF (S:Finset ι) (u:ι→ E3) (h:ι→ℝ) (i:ι):Set E3:=
 {x | x∈poK S u h∧inner ℝ (u i) x=h i}
def FaP (S:Finset ι) (u:ι→ E3) (h:ι→ℝ):Prop:=
 ∀i∈S,∃x:E3,inner ℝ (u i) x=h i∧∀k∈S,k≠i→ inner ℝ (u k) x< h k
def poH (S:Finset ι) (u:ι→ E3) (h:ι→ℝ) (i j:ι):ℝ:=
 if i=j then
  ∑k∈S.erase i,Metric.diam (pF S u h i∩pF S u h k) /
   √(1-inner ℝ (u i) (u k)^2)*inner ℝ (u i) (u k)
 else
  -(Metric.diam (pF S u h i∩pF S u h j)/√(1-inner ℝ (u i) (u j)^2))
lemma poHS (S:Finset ι) (u:ι→ E3) (h:ι→ℝ) (i j:ι):
  poH S u h i j=poH S u h j i:=by
 unfold poH
 by_cases a9:i=j
 ·subst a9;rfl
 ·rw [Qw a9,Qw (Ne.symm a9),Set.inter_comm,ipComm]
lemma poHON (S:Finset ι) (u:ι→ E3) (h:ι→ℝ) {i j:ι}
  (a9:i≠j):poH S u h i j≤0:=by
 unfold poH
 rw[Qw a9,neg_nonpos]
 exact Qy ZH (Real.sqrt_nonneg _)
end
end Polytope
section PolytopeConnected
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
variable {ι:Type*}
lemma exOP (a b:E3):
  ∃n:E3,n≠0∧inner ℝ n a=0∧inner ℝ n b=0:=by
 let f:E3 →ₗ[ℝ] (Fin 2→ℝ):=
  LinearMap.pi (λ i:Fin 2↦ (innerₛₗ ℝ (![a,b] i):E3 →ₗ[ℝ] ℝ))
 have c7:Module.finrank ℝ (Fin 2→ℝ)< Module.finrank ℝ E3:=by simp
 have i6:=LinearMap.ker_ne_bot_of_finrank_lt c7 (f:=f)
 obtain ⟨n,hn,g8⟩:=Za i6
 have h0:=congrFun (Xh.1 hn) 0
 have h1:=congrFun (Xh.1 hn) 1
 simp[f] at h0 h1
 exact ⟨n,g8,by rw [ipComm];exact h0,by rw [ipComm];exact h1⟩
lemma poKIC (S:Finset ι) (u:ι→ E3) (h:ι→ℝ):IsClosed (poK S u h):=by
 have:poK S u h=⋂ k∈S,{x | inner ℝ (u k) x≤ h k}:=by
  ext x;simp [poK]
 rw[this]
 exact isClosed_biInter λ k _↦ isClosed_le (by fun_prop) Qm
lemma poFIC (S:Finset ι) (u:ι→ E3) (h:ι→ℝ) (i:ι):
  IsClosed (pF S u h i):=
 (poKIC S u h).inter (isClosed_eq (by fun_prop) Qm)
lemma evANZ (a b:ℝ) (a6:a≠0∨b≠0):
  ∀ᶠ t in 𝓝[≠] (0:ℝ),a+b*t≠0:=by
 rcases a6 with ha | hb
 ·have:∀ᶠ t in 𝓝 (0:ℝ),a+b*t≠0:=by
   have hc:Continuous λ t:ℝ↦ a+b*t:=by fun_prop
   have:=hc.continuousAt (x:=0) |>.eventually_ne (by simpa using ha)
   exact this
  exact nhdsWithin_le_nhds this
 ·by_cases ha:a=0
  ·filter_upwards [self_mem_nhdsWithin] with t ht
   rw[ha,zero_add]
   exact Qg hb ht
  ·have:∀ᶠ t in 𝓝 (0:ℝ),a+b*t≠0:=by
    have hc:Continuous λ t:ℝ↦ a+b*t:=by fun_prop
    exact hc.continuousAt (x:=0) |>.eventually_ne (by simpa using ha)
   exact nhdsWithin_le_nhds this
lemma exIP {S:Finset ι} {u:ι→ E3} {h:ι→ℝ}
  (f3:FaP S u h) {a b:ι} (ha:a∈S) (hb:b∈S) (a6:a≠b):
  ∃c:E3,∀k∈S,inner ℝ (u k) c< h k:=by
 choose! p y9 y8 using f3
 refine ⟨(S.card:ℝ)⁻¹•∑i∈S,p i,λ k hk↦ ?_⟩
 have m8:(0:ℝ)< S.card:=by exact_mod_cast Z8.2 ⟨a,ha⟩
 rw[ipSmR,inner_sum]
 have c7:∑i∈S,inner ℝ (u k) (p i)<∑i∈S,h k:=by
  apply Finset.sum_lt_sum
  ·intro i hi
   by_cases bv:k=i
   ·subst bv;rw [y9 k hi]
   ·exact (y8 i hi k hk bv).le
  ·obtain ⟨i,hi,bv⟩:∃i∈S,k≠i:=by
    by_cases fh:k=a
    ·exact ⟨b,hb,by rw [fh];exact a6⟩
    ·exact ⟨a,ha,fh⟩
   exact ⟨i,hi,y8 i hi k hk bv⟩
 rw[sum_const,nsmul_eq_mul] at c7
 calc
  (S.card:ℝ)⁻¹*∑i∈S,inner ℝ (u k) (p i)<(S.card:ℝ)⁻¹*(S.card*h k):=
    mul_lt_mul_of_pos_left c7 (inv_pos.2 m8)
  _=h k:=by field_simp
section Gauge
variable {S:Finset ι} {u:ι→ E3} {h:ι→ℝ}
def gaP (S:Finset ι) (hS:S.Nonempty) (u:ι→ E3) (h:ι→ℝ) (c d:E3):ℝ:=
 S.sup' hS (λ k↦ inner ℝ (u k) d/(h k-inner ℝ (u k) c))
def radP (S:Finset ι) (hS:S.Nonempty) (u:ι→ E3) (h:ι→ℝ) (c d:E3):
  E3:=
 c+(gaP S hS u h c d)⁻¹•d
variable (hS:S.Nonempty) {c:E3} (hc:∀k∈S,inner ℝ (u k) c< h k)
include hc
omit hc in
lemma gaPC:Continuous (gaP S hS u h c):=
 Continuous.finset_sup'_apply hS λ k _↦ by fun_prop
lemma inLGP {k:ι} (hk:k∈S) (d:E3):
  inner ℝ (u k) d≤ gaP S hS u h c d*(h k-inner ℝ (u k) c):=by
 have h1:=Finset.le_sup' (λ k↦ inner ℝ (u k) d/(h k-inner ℝ (u k) c)) hk
 rw[←div_le_iff₀ (Zz.2 (hc k hk))]
 exact h1
lemma gaPP (f7:Bornology.IsBounded (poK S u h)) {d:E3} (hd:d≠0):
  0< gaP S hS u h c d:=by
 by_contra d6
 push_neg at d6
 have u9:∀k∈S,inner ℝ (u k) d≤0:=fun k hk=>by
  have:=inLGP hS hc hk d
  have:=Zz.2 (hc k hk)
  nlinarith
 have e5:∀s:ℝ,0≤ s→ c+s•d∈poK S u h:=fun s hs k hk=>by
  rw[ipAddR,ipSmR]
  nlinarith[u9 k hk,hc k hk]
 obtain ⟨R,hR⟩:=f7.exists_norm_le
 have hdn:0<‖d‖:=normPos.2 hd
 have md:‖c‖≤ R:=by simpa using hR _ (e5 0 le_rfl)
 set s:=(R+‖c‖+1)/‖d‖ with yb
 have k0:0≤ s:=Qy (by linarith [normNN c]) hdn.le
 have h1:=hR _ (e5 s k0)
 have h2:‖s•d‖≤‖c+s•d‖+‖c‖:=by
  calc
   ‖s•d‖=‖(c+s•d)-c‖:=by rw [add_sub_cancel_left]
   _≤_:=ZM _ _
 rw[norm_smul,Qu k0,yb,div_mul_cancel₀ _ hdn.ne'] at h2
 linarith
lemma raPMP (f7:Bornology.IsBounded (poK S u h)) {d:E3} (hd:d≠0):
  radP S hS u h c d∈poK S u h:=fun k hk=>by
 have hg:=gaPP hS hc f7 hd
 have h1:=inLGP hS hc hk d
 rw[radP,ipAddR,ipSmR]
 have:(gaP S hS u h c d)⁻¹*inner ℝ (u k) d≤ h k-inner ℝ (u k) c:=by
  rw[inv_mul_le_iff₀ hg];exact h1
 linarith
lemma raPMF (f7:Bornology.IsBounded (poK S u h)) {d:E3} (hd:d≠0):
  ∃k∈S,radP S hS u h c d∈pF S u h k:=by
 obtain ⟨k,hk,b53⟩:=Finset.exists_mem_eq_sup' hS
  (λ k↦ inner ℝ (u k) d/(h k-inner ℝ (u k) c))
 refine ⟨k,hk,raPMP hS hc f7 hd,?_⟩
 have hg:=gaPP hS hc f7 hd
 have hδ:=Zz.2 (hc k hk)
 have hgk:gaP S hS u h c d=inner ℝ (u k) d/(h k-inner ℝ (u k) c):=b53
 rw[radP,ipAddR,ipSmR,hgk]
 have a5:inner ℝ (u k) d≠0:=by
  intro h0;rw [hgk,h0,zero_div] at hg;exact Q4 _ hg
 field_simp
 ring
lemma gaPOM {i:ι} (hi:i∈S) {x:E3} (hx:x∈pF S u h i):
  gaP S hS u h c (x-c)=1:=by
 apply Q0
 ·refine Finset.sup'_le hS _ λ k hk↦ ?_
  rw[ZZ (Zz.2 (hc k hk)),ipSubR]
  linarith[hx.1 k hk]
 ·have hδ:=Zz.2 (hc i hi)
  unfold gaP
  refine Xz ?_ (Finset.le_sup' _ hi)
  simp only[ipSubR,hx.2]
  rw[div_self hδ.ne']
lemma raPOM {i:ι} (hi:i∈S) {x:E3} (hx:x∈pF S u h i):
  radP S hS u h c (x-c)=x:=by
 rw[radP,gaPOM hS hc hi hx,inv_one,one_smul,add_sub_cancel]
end Gauge
lemma exGFP {S:Finset ι} {u:ι→ E3} {h:ι→ℝ} {b:ι}
  (v7:‖u b‖=1) {q₀:E3} (bl:inner ℝ (u b) q₀=h b)
  (b26:∀k∈S,k≠b→ inner ℝ (u k) q₀< h k) {c:E3} (pr:inner ℝ (u b) c< h b)
  (N:Finset E3) (hN:∀n∈N,n≠0):
  ∃q:E3,inner ℝ (u b) q=h b∧(∀k∈S,k≠b→ inner ℝ (u k) q< h k) ∧
   ∀n∈N,inner ℝ n (q-c)≠0:=by
 have b02:inner ℝ (u b) (u b)=(1:ℝ):=by
  rw[ipSelf,v7];norm_num
 set Pr:E3→ E3:=fun v=> v-inner ℝ (u b) v•u b with hPr
 have hPp:∀v,inner ℝ (u b) (Pr v)=0:=fun v=>by
  simp only[Pr,ipSubR,ipSmR,b02,mul_one,sub_self]
 have nt:∀n v,inner ℝ n (Pr v)=inner ℝ (Pr n) v:=fun n v=>by
  simp only[Pr,ipSubR,ipSubL,ipSmR,inner_smul_left,
   RCLike.conj_to_real,ipComm (u b) n,ipComm v (u b)]
  ring
 set E:Fin 3→ E3:=fun k=>EuclideanSpace.single k 1
 set α:E3→ℝ:=fun n=>inner ℝ n (Pr (E 0))
 set β:E3→ℝ:=fun n=>inner ℝ n (Pr (E 1))
 set γ:E3→ℝ:=fun n=>inner ℝ n (Pr (E 2))
 have cr:∀n,Pr n≠0→α n≠0∨β n≠0∨γ n≠0:=by
  intro n hn
  by_contra b5
  push_neg at b5
  apply hn
  ext k
  have hk:inner ℝ (Pr n) (E k)=0:=by
   fin_cases k
   ·rw [←nt];exact b5.1
   ·rw [←nt];exact b5.2.1
   ·rw [←nt];exact b5.2.2
  simpa[E,EuclideanSpace.inner_single_right] using hk
 have hs:∀ᶠ s in 𝓝[≠] (0:ℝ),∀n∈N,(α n≠0∨β n≠0)→α n+β n*s≠0:=by
  rw[Qb]
  intro n _
  by_cases a6:α n≠0∨β n≠0
  ·filter_upwards [evANZ _ _ a6] with s hs _ using hs
  ·exact Qc λ s h↦ absurd h a6
 obtain ⟨s,hs⟩:=hs.exists
 have ht:∀ᶠ t in 𝓝[≠] (0:ℝ),∀n∈N,Pr n≠0→(α n+β n*s)+γ n*t≠0:=by
  rw[Qb]
  intro n hn
  by_cases hP:Pr n≠0
  ·have a6:α n+β n*s≠0∨γ n≠0:=by
    by_cases h1:α n+β n*s≠0
    ·exact Or.inl h1
    ·right
     rcases cr n hP with h2 | h2 | h2
     ·exact absurd (hs n hn (Or.inl h2)) h1
     ·exact absurd (hs n hn (Or.inr h2)) h1
     ·exact h2
   filter_upwards [evANZ _ _ a6] with t ht _ using ht
  ·exact Qc λ t h↦ absurd h hP
 obtain ⟨t,ht⟩:=ht.exists
 set w:E3:=Pr (E 0)+s•Pr (E 1)+t•Pr (E 2) with hw
 have zs:inner ℝ (u b) w=0:=by
  simp only[w,ipAddR,ipSmR,hPp,mul_zero,add_zero]
 have hwn:∀n∈N,Pr n≠0→ inner ℝ n w≠0:=by
  intro n hn hP
  have:=ht n hn hP
  simp only[w,ipAddR,ipSmR]
  simp only[α,β,γ] at this
  rw[QO s,QO t]
  exact this
 have hε:∀ᶠ ε in 𝓝[≠] (0:ℝ),
   (∀n∈N,Pr n≠0→ inner ℝ n (q₀-c)+inner ℝ n w*ε≠0) ∧
   (∀k∈S,k≠b→ inner ℝ (u k) q₀+ε*inner ℝ (u k) w< h k):=by
  refine Eventually.and ?_ ?_
  ·rw [Qb]
   intro n hn
   by_cases hP:Pr n≠0
   ·filter_upwards [evANZ _ _ (Or.inr (hwn n hn hP))] with ε hε _
     using hε
   ·exact Qc λ ε h↦ absurd h hP
  ·rw [Qb]
   intro k hk
   apply nhdsWithin_le_nhds
   by_cases u6:k=b
   ·exact Qc λ ε h↦ absurd u6 h
   ·have hc:Continuous λ ε:ℝ↦ inner ℝ (u k) q₀+ε*inner ℝ (u k) w:=by fun_prop
    have:=hc.continuousAt (x:=0) |>.eventually (XM (by
     simpa using b26 k hk u6))
    filter_upwards [this] with ε hε _ using hε
 obtain ⟨ε,hε1,hε2⟩:=hε.exists
 refine ⟨q₀+ε•w,?_,?_,?_⟩
 ·rw [ipAddR,ipSmR,zs,mul_zero,add_zero,bl]
 ·intro k hk u6
  rw[ipAddR,ipSmR]
  exact hε2 k hk u6
 ·intro n hn
  by_cases hP:Pr n≠0
  ·have:=hε1 n hn hP
   rw[show q₀+ε•w-c=(q₀-c)+ε•w by abel,ipAddR,ipSmR,
    QO]
   exact this
  ·push_neg at hP
   have kf:n=inner ℝ (u b) n•u b:=by
    have:n-inner ℝ (u b) n•u b=0:=hP
    exact Qh.1 this
   have b86:inner ℝ (u b) n≠0:=by
    intro h0
    rw[h0,zero_smul] at kf
    exact hN n hn kf
   rw[kf,inner_smul_left,RCLike.conj_to_real,ipSubR,ipAddR,
    ipSmR,zs,mul_zero,add_zero,bl]
   exact Qg b86 (Zz.2 pr).ne'
theorem poHCA {S:Finset ι} {u:ι→ E3} {h:ι→ℝ}
  (hu:∀i∈S,‖u i‖=1) (f7:Bornology.IsBounded (poK S u h))
  (f3:FaP S u h):
  ∀U⊆S,U.Nonempty→ U≠S→∃i∈U,∃j∈S,j∉U∧poH S u h i j<0:=by
 intro U qc hU mb
 by_contra b5
 push_neg at b5
 obtain ⟨a,fr⟩:=hU
 have j7:=qc fr
 obtain ⟨b,j6,pu⟩:∃b∈S,b∉U:=by
  by_contra hc
  push_neg at hc
  exact mb (Finset.Subset.antisymm qc hc)
 have a6:a≠b:=fun e=>pu (e ▸ fr)
 have j8:S.Nonempty:=⟨a,j7⟩
 obtain ⟨c,hc⟩:=exIP f3 j7 j6 a6
 have yj:=f3
 choose! pt ev eu using yj
 have b30:∀i∈S,pt i∈pF S u h i:=fun i hi =>
  ⟨λ k hk↦ by
   by_cases bu:k=i
   ·subst bu;exact (ev k hi).le
   ·exact (eu i hi k hk bu).le,ev i hi⟩
 have b7:∀i∈U,∀j∈S,j∉U →
   (pF S u h i∩pF S u h j).Subsingleton:=by
  intro i hi j hj gq
  have f0:=qc hi
  have a9:i≠j:=fun e=>gq (e ▸ hi)
  have b9:poH S u h i j=0:=
   Q0 (poHON S u h a9) (b5 i hi j hj gq)
  unfold poH at b9
  rw[Qw a9,neg_eq_zero,div_eq_zero_iff] at b9
  rcases b9 with hd | hs
  ·intro x hx y hy
   have yl:Bornology.IsBounded (pF S u h i∩pF S u h j):=
    f7.subset λ z hz↦ hz.1.1
   have:=Qn yl hx hy
   rw[hd] at this
   exact dist_le_zero.1 this
  ·intro x hx y _
   exfalso
   rw[Wb] at hs
   set cc:=inner ℝ (u i) (u j) with hcc
   have w6:‖u j-cc•u i‖^2=1-cc^2:=by
    rw[@Xl,norm_smul,ipSmR,hu j hj,hu i f0,ipComm,
     ←hcc,Real.norm_eq_abs,mul_one,sq_abs]
    ring
   have k6:u j-cc•u i=0:=by
    have:‖u j-cc•u i‖^2≤0:=by rw [w6];linarith
    exact Xe.1 (Ze (n:=2) (by norm_num) |>.1
     (Q0 this (Qe _)))
   have zx:u j=cc•u i:=Qh.1 k6
   have e1:h j=cc*h i:=by
    rw[←hx.2.2,zx,inner_smul_left,RCLike.conj_to_real,hx.1.2]
   have e2:=eu i f0 j hj (Ne.symm a9)
   rw[zx,inner_smul_left,RCLike.conj_to_real,ev i f0] at e2
   linarith
 set P:Set E3:=⋃ i∈U,⋃ j∈S \ U,(pF S u h i∩pF S u h j) with e58
 have hP7:P.Finite:=by
  refine Set.Finite.biUnion (Finset.finite_toSet U) λ i hi↦ ?_
  refine Set.Finite.biUnion (Finset.finite_toSet _) λ j hj↦ ?_
  have g0:=Zy.1 hj
  exact (b7 i hi j g0.1 g0.2).finite
 set p:=pt a with hp
 have hpF:p∈pF S u h a:=b30 a j7
 have ow:p-c≠0:=by
  intro h0
  have:p=c:=Qh.1 h0
  have:=hc a j7
  rw[←‹p=c›,hp,ev a j7] at this
  exact Q4 _ this
 set nrm:E3→ E3:=fun x=>Classical.choose (exOP (p-c) (x-c))
 have fb:∀x,nrm x≠0∧inner ℝ (nrm x) (p-c)=0∧inner ℝ (nrm x) (x-c)=0:=
  λ x↦ Classical.choose_spec (exOP (p-c) (x-c))
 set N:Finset E3:=insert (nrm p) (hP7.toFinset.image nrm)
 have hN:∀n∈N,n≠0:=by
  intro n hn
  rcases Finset.mem_insert.1 hn with rfl | hn
  ·exact (fb p).1
  ·obtain ⟨x,_,rfl⟩:=Finset.mem_image.1 hn
   exact (fb x).1
 obtain ⟨q,hqb,tm,hqN⟩:=exGFP (S:=S) (hu b j6) (ev b j6)
  (eu b j6) (hc b j6) N hN
 have hqF:q∈pF S u h b:=
  ⟨λ k hk↦ by
   by_cases u6:k=b
   ·subst u6;exact hqb.le
   ·exact (tm k hk u6).le,hqb⟩
 have hqs:inner ℝ (nrm p) (q-c)≠0:=hqN _ (Finset.mem_insert_self _ _)
 have hqP:∀x∈P,inner ℝ (nrm x) (q-c)≠0:=fun x hx =>
  hqN _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨x,hP7.mem_toFinset.2 hx,rfl⟩))
 set d:ℝ→ E3:=fun t=>(1-t)•(p-c)+t•(q-c) with hd
 have m3:d 0=p-c:=by simp [d]
 have aa:d 1=q-c:=by simp [d]
 have ni:∀t∈Set.Icc (0:ℝ) 1,d t≠0:=by
  intro t ht h0
  rcases QU ht.1 with h | h
  ·subst h;rw [m3] at h0;exact ow h0
  ·have:inner ℝ (nrm p) (d t)=t*inner ℝ (nrm p) (q-c):=by
    simp only[d,ipAddR,ipSmR,(fb p).2.1,mul_zero,zero_add]
   rw[h0,inner_zero_right] at this
   exact Qg h.ne' hqs this.symm
 set γ:ℝ→ E3:=fun t=>radP S j8 u h c (d t) with hγ
 have jk:γ 0=p:=by
  simp only[γ,m3];exact raPOM j8 hc j7 hpF
 have hγ1:γ 1=q:=by
  simp only[γ,aa];exact raPOM j8 hc j6 hqF
 have wf:ContinuousOn γ (Set.Icc 0 1):=by
  have hdc:Continuous d:=by fun_prop
  have kn:ContinuousOn (λ t↦ gaP S j8 u h c (d t)) (Set.Icc 0 1):=
   ((gaPC j8).comp hdc).continuousOn
  have hg4:ContinuousOn (λ t↦ (gaP S j8 u h c (d t))⁻¹) (Set.Icc 0 1):=
   kn.inv₀ λ t ht↦ (gaPP j8 hc f7 (ni t ht)).ne'
  exact continuousOn_const.add (hg4.smul hdc.continuousOn)
 have ha9:∀t∈Set.Icc (0:ℝ) 1,γ t∉P:=by
  intro t ht hP
  rcases QU ht.1 with h0 | b6
  ·subst h0
   rw[jk] at hP
   simp only[P,Set.mem_iUnion,Zy] at hP
   obtain ⟨i,hi,j,⟨e6,gq⟩,gm,hpj⟩:=hP
   have a9:i≠j:=fun e=>gq (e ▸ hi)
   by_cases hia:i=a
   ·subst hia
    have:=eu i j7 j e6 (Ne.symm a9)
    rw[hpj.2] at this
    exact Q4 _ this
   ·have:=eu a j7 i (qc hi) hia
    rw[gm.2] at this
    exact Q4 _ this
  ·set y:=γ t
   have hg:=gaPP j8 hc f7 (ni t ht)
   have hy:d t=gaP S j8 u h c (d t)•(y-c):=by
    simp only[y,γ,radP,add_sub_cancel_left,smul_smul,mul_inv_cancel₀ hg.ne',one_smul]
   have:inner ℝ (nrm y) (d t)=t*inner ℝ (nrm y) (q-c):=by
    simp only[d,ipAddR,ipSmR,(fb y).2.1,mul_zero,zero_add]
   rw[hy,ipSmR,(fb y).2.2,mul_zero] at this
   exact Qg b6.ne' (hqP y hP) this.symm
 set A:Set E3:=⋃ i∈U,pF S u h i
 set B:Set E3:=⋃ j∈S \ U,pF S u h j
 have hA:IsClosed A:=isClosed_biUnion_finset λ i _↦ poFIC S u h i
 have hB:IsClosed B:=isClosed_biUnion_finset λ j _↦ poFIC S u h j
 have hT1:=wf.preimage_isClosed_of_isClosed isClosed_Icc hA
 have hT2:=wf.preimage_isClosed_of_isClosed isClosed_Icc hB
 have b79:Set.Icc (0:ℝ) 1⊆(Set.Icc 0 1∩γ ⁻¹' A)∪(Set.Icc 0 1∩γ ⁻¹' B):=by
  intro t ht
  obtain ⟨k,hk,hkF⟩:=raPMF j8 hc f7 (ni t ht)
  by_cases hkU:k∈U
  ·exact Or.inl ⟨ht,Set.mem_biUnion hkU hkF⟩
  ·exact Or.inr ⟨ht,Set.mem_biUnion (Zy.2 ⟨hk,hkU⟩) hkF⟩
 have h0:(Set.Icc (0:ℝ) 1∩(Set.Icc 0 1∩γ ⁻¹' A)).Nonempty:=
  ⟨0,⟨by norm_num,by norm_num⟩,⟨by norm_num,by norm_num⟩,by
   simp only[Xn,jk];exact Set.mem_biUnion fr hpF⟩
 have h1:(Set.Icc (0:ℝ) 1∩(Set.Icc 0 1∩γ ⁻¹' B)).Nonempty:=
  ⟨1,⟨by norm_num,by norm_num⟩,⟨by norm_num,by norm_num⟩,by
   simp only[Xn,hγ1]
   exact Set.mem_biUnion (Zy.2 ⟨j6,pu⟩) hqF⟩
 obtain ⟨t,ht,⟨-,htA⟩,⟨-,htB⟩⟩:=
  isPreconnected_closed_iff.1 isPreconnected_Icc _ _ hT1 hT2 b79 h0 h1
 apply ha9 t ht
 simp only[Xn,A,B,Set.mem_iUnion] at htA htB
 obtain ⟨i,hi,zz⟩:=htA
 obtain ⟨j,hj,htj⟩:=htB
 exact Set.mem_biUnion hi (Set.mem_biUnion hj ⟨zz,htj⟩)
end
end PolytopeConnected
section MixedVolume
open scoped BigOperators Real
noncomputable section
open Classical Real Finset
variable {ι:Type*}
def vol3 (x y z:E3):ℝ:=
 x 0*(y 1*z 2-y 2*z 1)-x 1*(y 0*z 2-y 2*z 0)+x 2*(y 0*z 1-y 1*z 0)
lemma vo3C (x y z:E3):vol3 y z x=vol3 x y z:=by
 unfold vol3;ring
def lS (u:ι→ E3) (nbr:ι→ℕ→ι) (i:ι) (f:ι→ℝ) (m:ℕ):ℝ:=
 (f (nbr i m)-inner ℝ (u i) (u (nbr i m))*f i)/√(1-inner ℝ (u i) (u (nbr i m))^2)
def coT (cij cik cjk ai bi bj bk ci cj ck:ℝ):ℝ:=
 ai*((bj-cij*bi)*(ck-cik*ci)+(cj-cij*ci)*(bk-cik*bi) -
  (cjk-cij*cik)*((bj-cij*bi)*(cj-cij*ci)/(1-cij^2) +
   (bk-cik*bi)*(ck-cik*ci)/(1-cik^2)))
lemma coTCS (c12 c13 c23 a1 a2 a3 b1 b2 b3 x1 x2 x3:ℝ)
  (aj:1-c12^2≠0) (ql:1-c13^2≠0) (ij:1-c23^2≠0):
  coT c12 c13 c23 a1 b1 b2 b3 x1 x2 x3+coT c23 c12 c13 a2 b2 b3 b1 x2 x3 x1 +
    coT c13 c23 c12 a3 b3 b1 b2 x3 x1 x2 =
   coT c12 c13 c23 b1 a1 a2 a3 x1 x2 x3+coT c23 c12 c13 b2 a2 a3 a1 x2 x3 x1 +
    coT c13 c23 c12 b3 a3 a1 a2 x3 x1 x2:=by
 unfold coT
 field_simp
 ring
lemma edBL {θ cij cik cjk sij sik V bi bj bk ci cj ck:ℝ}
  (tb:sij^2=1-cij^2) (ta:sik^2=1-cik^2)
  (ip:sij≠0) (io:sik≠0) (b24:sin θ≠0)
  (p5:sin θ*(sij*sik)=V) (ax:cos θ*(sij*sik)=cjk-cij*cik):
  edB θ ((bj-cij*bi)/sij) ((bk-cik*bi)/sik) ((cj-cij*ci)/sij)
    ((ck-cik*ci)/sik) =
   coT cij cik cjk 1 bi bj bk ci cj ck/V:=by
 have hV:V≠0:=by rw [←p5];exact Qg b24 (Qg ip io)
 have h1:1-cij^2≠0:=by rw [←tb];exact Z4 2 ip
 have h2:1-cik^2≠0:=by rw [←ta];exact Z4 2 io
 have yk:cos θ=(cjk-cij*cik)/(sij*sik):=by
  rw[Zw (Qg ip io)];exact ax
 have ya:sin θ=V/(sij*sik):=by
  rw[Zw (Qg ip io)];exact p5
 unfold edB coT
 rw[yk,ya]
 rw[←tb,←ta]
 field_simp
structure LiD (S:Finset ι) (u:ι→ E3) (k:ι→ℕ) (nbr:ι→ℕ→ι)
  (θ:ι→ℕ→ℝ) (T:Finset (ι×ι×ι)):Prop where
 nondeg:∀i∈S,∀m< k i,inner ℝ (u i) (u (nbr i m))^2<1
 sin_ne:∀i∈S,∀m< k i,sin (θ i m)≠0
 sin_eq:∀i∈S,∀m< k i,
  sin (θ i m)*(√(1-inner ℝ (u i) (u (nbr i m))^2) *
   √(1-inner ℝ (u i) (u (nbr i ((m+1)%k i)))^2)) =
   vol3 (u i) (u (nbr i m)) (u (nbr i ((m+1)%k i)))
 cos_eq:∀i∈S,∀m< k i,
  cos (θ i m)*(√(1-inner ℝ (u i) (u (nbr i m))^2) *
   √(1-inner ℝ (u i) (u (nbr i ((m+1)%k i)))^2)) =
   inner ℝ (u (nbr i m)) (u (nbr i ((m+1)%k i))) -
    inner ℝ (u i) (u (nbr i m))*inner ℝ (u i) (u (nbr i ((m+1)%k i)))
 tri_nondeg:∀t∈T,inner ℝ (u t.1) (u t.2.1)^2<1∧inner ℝ (u t.1) (u t.2.2)^2<1 ∧
  inner ℝ (u t.2.1) (u t.2.2)^2<1
 flags:∀F:ι→ι→ι→ℝ,
  ∑i∈S,∑m∈range (k i),F i (nbr i m) (nbr i ((m+1)%k i)) =
   ∑t∈T,(F t.1 t.2.1 t.2.2+F t.2.1 t.2.2 t.1+F t.2.2 t.1 t.2.1)
def flF (u:ι→ E3) (a b c:ι→ℝ) (i j j':ι):ℝ:=
 coT (inner ℝ (u i) (u j)) (inner ℝ (u i) (u j')) (inner ℝ (u j) (u j'))
  (a i) (b i) (b j) (b j') (c i) (c j) (c j')/vol3 (u i) (u j) (u j')
lemma liMEF {S:Finset ι} {u:ι→ E3} {k:ι→ℕ} {nbr:ι→ℕ→ι}
  {θ:ι→ℕ→ℝ} {T:Finset (ι×ι×ι)}
  (hL:LiD S u k nbr θ T) (a b c:ι→ℝ):
  ∑i∈S,a i*poB (k i) (θ i) (lS u nbr i b) (lS u nbr i c) =
   ∑i∈S,∑m∈range (k i),flF u a b c i (nbr i m) (nbr i ((m+1)%k i)):=by
 refine Qa rfl λ i hi↦ ?_
 unfold poB
 rw[mul_sum]
 refine Qa rfl λ m hm↦ ?_
 have e8:=mem_range.1 hm
 have hk:0< k i:=by omega
 have z4:(m+1)%k i< k i:=Zx _ hk
 have n9:=hL.nondeg i hi m e8
 have ar:=hL.nondeg i hi _ z4
 have hs:∀x:ℝ,x^2<1→√(1-x^2)^2=1-x^2∧√(1-x^2)≠0:=fun x hx =>
  ⟨Zl (by linarith),(QS.2 (by linarith)).ne'⟩
 obtain ⟨bf,b22⟩:=hs _ n9
 obtain ⟨de,b20⟩:=hs _ ar
 unfold lS flF
 rw[edBL bf de b22 b20 (hL.sin_ne i hi m e8) (hL.sin_eq i hi m e8)
  (hL.cos_eq i hi m e8)]
 unfold coT
 ring
theorem liMS3 {S:Finset ι} {u:ι→ E3} {k:ι→ℕ} {nbr:ι→ℕ→ι}
  {θ:ι→ℕ→ℝ} {T:Finset (ι×ι×ι)}
  (hL:LiD S u k nbr θ T) (a b c:ι→ℝ):
  ∑i∈S,a i*poB (k i) (θ i) (lS u nbr i b) (lS u nbr i c) =
   ∑i∈S,b i*poB (k i) (θ i) (lS u nbr i a) (lS u nbr i c):=by
 rw[liMEF hL,liMEF hL,hL.flags,hL.flags]
 refine Qa rfl λ t ht↦ ?_
 obtain ⟨p,q,r⟩:=t
 obtain ⟨h1,h2,h3⟩:=hL.tri_nondeg _ ht
 simp only at h1 h2 h3 ⊢
 unfold flF
 have e1:vol3 (u q) (u r) (u p)=vol3 (u p) (u q) (u r):=vo3C _ _ _
 have e2:vol3 (u r) (u p) (u q)=vol3 (u p) (u q) (u r):=by unfold vol3;ring
 rw[e1,e2]
 rw[ipComm (u p) (u q),ipComm (u p) (u r),ipComm (u q) (u r)]
 rw[←XD,←XD,←XD,←XD]
 congr 1
 exact coTCS _ _ _ _ _ _ _ _ _ _ _ _ (by linarith) (by linarith) (by linarith)
theorem faFSO {S:Finset ι} {u:ι→ E3} {k:ι→ℕ} {nbr:ι→ℕ→ι}
  {θ:ι→ℕ→ℝ} {T:Finset (ι×ι×ι)}
  (hL:LiD S u k nbr θ T) (M:ι→ι→ℝ) (h:ι→ℝ)
  (t7:∀f:ι→ℝ,∀i∈S,-∑j∈S,M i j*f j =
   poB (k i) (θ i) (lS u nbr i h) (lS u nbr i f))
  (f:ι→ℝ):
  -quF S M f=∑i∈S,h i*poF (k i) (θ i) (lS u nbr i f):=by
 have e1:-quF S M f=∑i∈S,f i*(-∑j∈S,M i j*f j):=by
  unfold quF
  rw[←sum_neg_distrib]
  refine Qa rfl λ i _↦ ?_
  rw[mul_neg,mul_sum]
  congr 1
  refine Qa rfl λ j _↦ ?_
  ring
 rw[e1]
 rw[Qa rfl λ i hi↦ by rw [t7 f i hi],liMS3 hL]
 refine Qa rfl λ i _↦ ?_
 rw[poBS]
end
end MixedVolume
section FacetLinks
open scoped BigOperators Real
noncomputable section
open Classical Real Finset
variable {ι:Type*}
def edL (k:ℕ) (θ p:ℕ→ℝ) (m:ℕ):ℝ:=
 (p ((m+k-1)%k)-p m*cos (θ ((m+k-1)%k)))/sin (θ ((m+k-1)%k)) +
  (p ((m+1)%k)-p m*cos (θ m))/sin (θ m)
theorem poBES (k:ℕ) (θ p g:ℕ→ℝ):
  poB k θ p g=∑m∈range k,edL k θ p m*g m:=by
 set A:ℕ→ℝ:=fun m=> p ((m+1)%k)/sin (θ m)-cos (θ m)/sin (θ m)*p m
 set B:ℕ→ℝ:=fun m=> p m/sin (θ m)-cos (θ m)/sin (θ m)*p ((m+1)%k)
 have e1:poB k θ p g =
   ∑m∈range k,A m*g m+∑m∈range k,B m*g ((m+1)%k):=by
  unfold poB edB
  rw[←sum_add_distrib]
  refine Qa rfl λ m _↦ ?_
  simp only[A,B]
  ring
 have e2:∑m∈range k,B m*g ((m+1)%k) =
   ∑m∈range k,B ((m+k-1)%k)*g m:=by
  rw[←suRSM k (λ m↦ B ((m+k-1)%k)*g m)]
  refine Qa rfl λ m hm↦ ?_
  have e8:=mem_range.1 hm
  congr 2
  rcases Zm (m+1) k with h | h
  ·rw [Qf h,show m+1+k-1=m+k by omega,Nat.add_mod_right,
    Qf e8]
  ·have:m+1=k:=by omega
   rw[this,Nat.mod_self,show 0+k-1=m by omega,Qf e8]
 rw[e1,e2,←sum_add_distrib]
 refine Qa rfl λ m hm↦ ?_
 have e8:=mem_range.1 hm
 have hk:0< k:=by omega
 have hi2:((m+k-1)%k+1)%k=m:=by
  rcases Wd m with h0 | b6
  ·subst h0
   rw[show 0+k-1=k-1 by omega,Qf (show k-1< k by omega),
    ZC hk,
    Nat.mod_self]
  ·rw [show m+k-1=(m-1)+k by omega,Nat.add_mod_right,
    Qf (by omega:m-1< k),ZC b6,Qf e8]
 simp only[A,B,edL,hi2]
 ring
theorem poHR (S:Finset ι) (u:ι→ E3) (h:ι→ℝ) {i:ι} (hi:i∈S)
  (f:ι→ℝ):
  -∑j∈S,poH S u h i j*f j =
   ∑j∈S.erase i,Metric.diam (pF S u h i∩pF S u h j) *
    ((f j-inner ℝ (u i) (u j)*f i)/√(1-inner ℝ (u i) (u j)^2)):=by
 rw[←Z5 S _ hi]
 unfold poH
 rw[Q5 rfl,sum_mul,neg_add,←sum_neg_distrib,←sum_neg_distrib,
  ←sum_add_distrib]
 refine Qa rfl λ j hj↦ ?_
 rw[Qw (XI hj).symm]
 ring
theorem faROE {S:Finset ι} {u:ι→ E3} {h:ι→ℝ} {k:ι→ℕ}
  {nbr:ι→ℕ→ι} {θ:ι→ℕ→ℝ} (h':ι→ℝ) {i:ι} (hi:i∈S)
  (e5:∀m< k i,nbr i m∈S.erase i)
  (c9:∀m< k i,∀m'< k i,nbr i m=nbr i m'→ m=m')
  (w8:∀m< k i,edL (k i) (θ i) (lS u nbr i h') m =
   Metric.diam (pF S u h i∩pF S u h (nbr i m)))
  (k6:∀j∈S.erase i,(∀m< k i,nbr i m≠j) →
   Metric.diam (pF S u h i∩pF S u h j)=0)
  (f:ι→ℝ):
  -∑j∈S,poH S u h i j*f j =
   poB (k i) (θ i) (lS u nbr i h') (lS u nbr i f):=by
 rw[poHR S u h hi,poBES]
 set I:=(range (k i)).image (nbr i)
 have hI:I⊆S.erase i:=by
  intro j hj
  obtain ⟨m,hm,rfl⟩:=Finset.mem_image.1 hj
  exact e5 m (mem_range.1 hm)
 rw[←XW hI ?_]
 ·rw [Finset.sum_image λ m hm m' e8 e ↦
   c9 m (mem_range.1 hm) m' (mem_range.1 e8) e]
  refine Qa rfl λ m hm↦ ?_
  rw[w8 m (mem_range.1 hm)]
  rfl
 ·intro j hj hjI
  rw[k6 j hj λ m hm e↦ hjI (Finset.mem_image.2 ⟨m,mem_range.2 hm,e⟩),
   zero_mul]
end
end FacetLinks
section SimplicialFan
open scoped BigOperators
noncomputable section
open Classical
variable {ι:Type*}
def fC (v:ι→ E3) (τ:Finset ι):Set E3:=
 {z | ∃c:ι→ℝ,(∀i∈τ,0≤ c i)∧z=∑i∈τ,c i•v i}
structure SF (S:Finset ι) (v:ι→ E3) (T:Finset (Finset ι)):Prop where
 subset:∀τ∈T,τ⊆S
 card:∀τ∈T,τ.card=3
 indep:∀τ∈T,LinearIndependent ℝ (λ i:τ↦ v i)
 complete:∀z:E3,∃τ∈T,z∈fC v τ
 inter:∀τ∈T,∀τ'∈T,fC v τ∩fC v τ'=fC v (τ∩τ')
def FaE (T:Finset (Finset ι)) (i j:ι):Prop:=
 i≠j∧∃τ∈T,i∈τ∧j∈τ
lemma fiCS (v:ι→ E3) (r:ι→ℝ) (τ:Finset ι) (hr:∀i∈τ,0< r i):
  fC (λ i↦ r i•v i) τ=fC v τ:=by
 ext z
 constructor
 ·rintro ⟨c,hc,rfl⟩
  refine ⟨λ i↦ c i*r i,λ i hi↦ Qd (hc i hi) (hr i hi).le,?_⟩
  refine Qa rfl λ i _↦ ?_
  simp[smul_smul]
 ·rintro ⟨c,hc,rfl⟩
  refine ⟨λ i↦ c i/r i,λ i hi↦ Qy (hc i hi) (hr i hi).le,?_⟩
  refine Qa rfl λ i hi↦ ?_
  simp only[smul_smul]
  rw[div_mul_cancel₀ _ (hr i hi).ne']
lemma SF.smul {S:Finset ι} {v:ι→ E3} {T:Finset (Finset ι)}
  (a4:SF S v T) (r:ι→ℝ) (hr:∀i∈S,0< r i):
  SF S (λ i↦ r i•v i) T where
 subset:=a4.subset
 card:=a4.card
 indep:=by
  intro τ hτ
  have bs:=a4.indep τ hτ
  have:=bs.units_smul (λ i:τ↦ Units.mk0 (r i) (hr i (a4.subset τ hτ i.2)).ne')
  convert this using 1
  funext i
  rfl
 complete:=by
  intro z
  obtain ⟨τ,hτ,hz⟩:=a4.complete z
  refine ⟨τ,hτ,?_⟩
  rwa [fiCS v r τ λ i hi↦ hr i (a4.subset τ hτ hi)]
 inter:=by
  intro τ hτ τ' d5
  rw[fiCS v r τ λ i hi↦ hr i (a4.subset τ hτ hi),
   fiCS v r τ' λ i hi↦ hr i (a4.subset τ' d5 hi),
   fiCS v r (τ∩τ') λ i hi ↦
    hr i (a4.subset τ hτ (Q9.1 hi).1)]
  exact a4.inter τ hτ τ' d5
end
end SimplicialFan
section FanGeometry
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
variable {ι:Type*}
lemma eqZOI2 {a b c d:E3} (z6:LinearIndependent ℝ ![a,b,c])
  (ha:inner ℝ a d=0) (hb:inner ℝ b d=0) (hc:inner ℝ c d=0):d=0:=by
 have f5:=z6.span_eq_top_of_card_eq_finrank (by simp)
 have hd:d∈(Submodule.span ℝ (Set.range ![a,b,c]))ᗮ:=by
  rw[Submodule.mem_orthogonal']
  intro v hv
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  ·rintro _ ⟨k,rfl⟩
   fin_cases k<;>simp [ipComm,ha,hb,hc]
  ·simp
  ·intro x y _ _ hx hy;rw [ipAddR,hx,hy,add_zero]
  ·intro r x _ hx;rw [ipSmR,hx,mul_zero]
 rw[f5,Submodule.top_orthogonal_eq_bot] at hd
 simpa using hd
lemma inPN {a b n:E3} (ha:‖a‖=1) (hb:‖b‖=1)
  (a6:inner ℝ a b^2<1) (hn:n≠0) (i5:inner ℝ a n=0) (m7:inner ℝ b n=0):
  LinearIndependent ℝ ![a,b,n]:=by
 rw[Fintype.linearIndependent_iff]
 intro w hw
 simp only[Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
  Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons] at hw
 have m5:inner ℝ a a=(1:ℝ):=by rw [ipSelf,ha];norm_num
 have o8:inner ℝ b b=(1:ℝ):=by rw [ipSelf,hb];norm_num
 have bq:0< inner ℝ n n:=real_inner_self_pos.2 hn
 have e1:=congrArg (λ v↦ inner ℝ a v) hw
 have e2:=congrArg (λ v↦ inner ℝ b v) hw
 have e3:=congrArg (λ v↦ inner ℝ n v) hw
 simp only[ipAddR,ipSmR,inner_zero_right] at e1 e2 e3
 rw[ipComm a b] at e2
 rw[ipComm a n,ipComm b n] at e3
 rw[m5,i5] at e1
 rw[o8,m7] at e2
 rw[i5,m7] at e3
 have h2:w 2=0:=by
  have:w 2*inner ℝ n n=0:=by linarith
  rcases Qk.1 this with h | h
  ·exact h
  ·linarith
 rw[h2] at e1 e2
 set c:=inner ℝ a b
 have h0:w 0*(1-c^2)=0:=by linear_combination e1-c*e2
 have h0':w 0=0:=by
  rcases Qk.1 h0 with h | h
  ·exact h
  ·exfalso;linarith
 have h1:w 1=0:=by rw [h0'] at e2;linarith
 intro i;fin_cases i<;>simp [h0',h1,h2]
lemma eqSN {a b n d:E3} (ha:‖a‖=1) (hb:‖b‖=1)
  (a6:inner ℝ a b^2<1) (hn:n≠0) (i5:inner ℝ a n=0) (m7:inner ℝ b n=0)
  (fl:inner ℝ a d=0) (ks:inner ℝ b d=0):
  d=(inner ℝ d n/‖n‖^2)•n:=by
 have z6:=inPN ha hb a6 hn i5 m7
 have ug:‖n‖^2≠0:=by positivity
 have:=eqZOI2 z6 (d:=d-(inner ℝ d n/‖n‖^2)•n)
  (by rw [ipSubR,ipSmR,fl,i5];ring)
  (by rw [ipSubR,ipSmR,ks,m7];ring)
  (by
    rw [ipSubR,ipSmR,ipSelf,ipComm]
    field_simp;ring)
 exact Qh.1 this
lemma eqCOI {a b n v:E3} (ha:‖a‖=1) (hb:‖b‖=1)
  (a6:inner ℝ a b^2<1) (hn:n≠0) (i5:inner ℝ a n=0) (m7:inner ℝ b n=0)
  (hv:inner ℝ v n=0):∃α β:ℝ,v=α•a+β•b:=by
 have z6:=inPN ha hb a6 hn i5 m7
 set c:=inner ℝ a b with hc
 have hd:(1-c^2)≠0:=by nlinarith
 have m5:inner ℝ a a=(1:ℝ):=by rw [ipSelf,ha];norm_num
 have o8:inner ℝ b b=(1:ℝ):=by rw [ipSelf,hb];norm_num
 have b41:inner ℝ n a=0:=by rw [ipComm];exact i5
 have b40:inner ℝ n b=0:=by rw [ipComm];exact m7
 have hnv:inner ℝ n v=0:=by rw [ipComm];exact hv
 refine ⟨(inner ℝ a v-c*inner ℝ b v)/(1-c^2),
  (inner ℝ b v-c*inner ℝ a v)/(1-c^2),?_⟩
 have:=eqZOI2 z6 (d:=v-((inner ℝ a v-c*inner ℝ b v)/(1-c^2))•a
   - ((inner ℝ b v-c*inner ℝ a v)/(1-c^2))•b)
  (by simp only [ipSubR,ipSmR,m5,←hc];field_simp;ring)
  (by
    simp only [ipSubR,ipSmR,o8,ipComm a b,←hc]
    field_simp;ring)
  (by simp only [ipSubR,ipSmR,b41,b40,hnv];ring)
 rw[sub_sub,Qh] at this
 exact this
lemma adLOO {α β c:ℝ} (hc:c<1) (f9:α^2+β^2+2*α*β*c=1)
  (b6:¬(0<α∧0<β)):α+β≤1:=by
 by_contra h
 push_neg at h
 rcases le_or_gt α 0 with h1 | h1
 ·nlinarith [Xm h1 (show (0:ℝ)≤β by linarith)]
 ·have:β≤0:=by
   by_contra h2;exact b6 ⟨h1,by linarith⟩
  nlinarith[QD h1.le this]
lemma eqOAE {α β c:ℝ} (hc:c<1)
  (f9:α^2+β^2+2*α*β*c=1) (c6:α+β=1):
  (α=1∧β=0)∨(α=0∧β=1):=by
 have a6:α*β*(1-c)=0:=by nlinarith
 have b93:α*β=0:=by
  rcases Qk.1 a6 with h | h
  ·exact h
  ·exfalso;linarith
 rcases Qk.1 b93 with h | h
 ·right;constructor<;>linarith
 ·left;constructor<;>linarith
lemma fiCEC (v:ι→ E3) (τ:Finset ι):fC v τ=Locking.coO v τ:=by
 ext z;constructor
 ·rintro ⟨c,hc,rfl⟩
  refine ⟨λ k↦ if k∈τ then c k else 0,λ k↦ ?_,?_⟩
  ·by_cases hk:k∈τ
   ·simp only [hk,if_true];exact hc k hk
   ·simp [hk]
  ·exact Qa rfl λ k hk↦ by simp [hk]
 ·rintro ⟨c,hc,rfl⟩;exact ⟨c,λ k _↦ hc k,rfl⟩
lemma isCFC (v:ι→ E3) (τ:Finset ι):IsClosed (fC v τ):=by
 rw[fiCEC];exact Locking.isCCO2 v τ
lemma suES (v:ι→ E3) {B τ:Finset ι} (hB:B⊆τ) (c:ι→ℝ):
  ∑m∈τ,(if m∈B then c m else 0)•v m=∑m∈B,c m•v m:=by
 simp only[ite_smul,zero_smul]
 rw[Finset.sum_ite_mem,Finset.inter_eq_right.2 hB]
lemma suIS (v:ι→ E3) {τ:Finset ι} {k:ι} (hk:k∈τ):
  ∑m∈τ,(if m=k then (1:ℝ) else 0)•v m=v k:=by
 simp only[ite_smul,zero_smul,one_smul]
 rw[Wf τ k,Q5 hk]
variable {S:Finset ι} {u:ι→ E3} {T:Finset (Finset ι)}
lemma SF.coEZ (a4:SF S u T) {τ:Finset ι} (hτ:τ∈T)
  (c:ι→ℝ) (hc:∑k∈τ,c k•u k=0):∀k∈τ,c k=0:=by
 have bs:=a4.indep τ hτ
 rw[Fintype.linearIndependent_iff] at bs
 intro k hk
 have:=bs (λ i:τ↦ c i) (by rw [←hc];exact ZG τ (λ i↦ c i•u i))
 exact this ⟨k,hk⟩
lemma SF.raNMF (a4:SF S u T) {k:ι}
  (hk:∃σ∈T,k∈σ) {τ B:Finset ι} (hτ:τ∈T) (hB:B⊆τ) (va:k∉B):
  u k∉fC u B:=by
 rintro ⟨c,hc,hck⟩
 obtain ⟨σ,hσ,di⟩:=hk
 by_cases ux:k∈τ
 ·have:=a4.coEZ hτ
   (λ m↦ (if m∈B then c m else 0)-if m=k then 1 else 0) (by
    simp only[sub_smul,sum_sub_distrib]
    rw[suES u hB,suIS u ux,←hck,sub_self]) k ux
  simp[va] at this
 ·have h1:u k∈fC u τ:=
   ⟨λ m↦ if m∈B then c m else 0,λ m _↦ by
    by_cases hm:m∈B
    ·simp only [hm,if_true];exact hc m hm
    ·simp [hm],by rw [suES u hB];exact hck⟩
  have h2:u k∈fC u σ:=
   ⟨λ m↦ if m=k then 1 else 0,λ m _↦ by dsimp only;split_ifs<;>norm_num,
    (suIS u di).symm⟩
  have h3:u k∈fC u (τ∩σ):=by
   rw[←a4.inter τ hτ σ hσ];exact ⟨h1,h2⟩
  obtain ⟨d,_,po⟩:=h3
  have b7:τ∩σ⊆σ:=Zc
  have:=a4.coEZ hσ
   (λ m↦ (if m∈τ∩σ then d m else 0)-if m=k then 1 else 0) (by
    simp only[sub_smul,sum_sub_distrib]
    rw[suES u b7,suIS u di,←po,sub_self]) k di
  simp[ux] at this
lemma SF.exCOS (a4:SF S u T) {τ:Finset ι}
  (hτ:τ∈T) {i j:ι} (hi:i∈τ) (hj:j∈τ) (a9:i≠j) {n:E3} (hn:n≠0)
  (j5:inner ℝ (u i) n=0) (j4:inner ℝ (u j) n=0):
  ∃τ'∈T,i∈τ'∧j∈τ'∧∃b∈τ',inner ℝ (u b) n<0:=by
 set z:=u i+u j
 set y:ℕ→ E3:=fun m=> z-(1/((m:ℝ)+1))•n
 choose τf nx zj using λ m:ℕ↦ a4.complete (y m)
 obtain ⟨⟨τ',d5⟩,hinf⟩:=Finite.exists_infinite_fiber (λ m:ℕ↦ (⟨τf m,nx m⟩:T))
 have hf6:∀m∈(λ m:ℕ↦ (⟨τf m,nx m⟩:T)) ⁻¹' {⟨τ',d5⟩},τf m=τ':=by
  intro m hm
  simpa using hm
 have bt:Tendsto y atTop (𝓝 z):=by
  have:Tendsto (λ m:ℕ↦ (1/((m:ℝ)+1))) atTop (𝓝 0):=
   tendsto_one_div_add_atTop_nhds_zero_nat
  have:=(Zg (x:=z)).sub (this.smul_const n)
  simpa[y] using this
 have b58:∃ᶠ m in atTop,y m∈fC u τ':=by
  rw[Nat.frequently_atTop_iff_infinite]
  refine (XP.1 hinf).mono λ m hm↦ ?_
  have:=zj m
  rwa [hf6 m hm] at this
 have hz:z∈fC u τ':=(isCFC u τ').mem_of_frequently_of_tendsto b58 bt
 have hzτ:z∈fC u τ:=
  ⟨λ   m↦ (if m=i then 1 else 0)+if m=j then 1 else 0,
   λ   m _↦ by dsimp only;split_ifs<;>norm_num,by
    simp only[add_smul,sum_add_distrib]
    rw[suIS u hi,suIS u hj]⟩
 have hzI:z∈fC u (τ∩τ'):=by rw [←a4.inter τ hτ τ' d5];exact ⟨hzτ,hz⟩
 obtain ⟨d,_,kr⟩:=hzI
 have b7:τ∩τ'⊆τ:=Q7
 have bh:∀k∈τ,(if k∈τ∩τ' then d k else 0) -
   ((if k=i then (1:ℝ) else 0)+if k=j then 1 else 0)=0:=by
  refine a4.coEZ hτ _ ?_
  simp only[sub_smul,add_smul,sum_sub_distrib,sum_add_distrib]
  rw[suES u b7,suIS u hi,suIS u hj,←kr,sub_self]
 have x5:i∈τ':=by
  by_contra h
  have:=bh i hi
  simp[h,a9] at this
 have w9:j∈τ':=by
  by_contra h
  have:=bh j hj
  simp[h,a9.symm] at this
 refine ⟨τ',d5,x5,w9,?_⟩
 obtain ⟨m,hm⟩:=(XP.1 hinf).nonempty
 have zh:=zj m
 rw[hf6 m hm] at zh
 obtain ⟨β,hβ,hβy⟩:=zh
 by_contra b5
 push_neg at b5
 have h1:inner ℝ (y m) n=-(1/((m:ℝ)+1))*‖n‖^2:=by
  simp only[y,z,ipSubL,ipAddL,inner_smul_left,j5,j4,
   ipSelf,RCLike.conj_to_real]
  ring
 have h2:0≤ inner ℝ (y m) n:=by
  rw[hβy,sum_inner]
  exact Qq λ v hv↦ by
   rw[inner_smul_left,RCLike.conj_to_real];exact Qd (hβ v hv) (b5 v hv)
 have h3:0<‖n‖:=normPos.2 hn
 have h4:(0:ℝ)<1/((m:ℝ)+1)*‖n‖^2:=by positivity
 linarith
end
end FanGeometry
section FanApprox
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
variable {ι:Type*}
variable {S:Finset ι} {u:ι→ E3} {T:Finset (Finset ι)}
lemma edDL {ui uj ua ub n p₀ p₁ x y:E3} {hi hj ha hb t:ℝ}
  (n6:‖ui‖=1) (n0:‖uj‖=1) (hc:inner ℝ ui uj^2<1) (hn:n≠0)
  (j5:inner ℝ ui n=0) (j4:inner ℝ uj n=0)
  (i5:0< inner ℝ ua n) (m7:inner ℝ ub n<0)
  (i7:inner ℝ ui p₀=hi) (km:inner ℝ ui p₁=hi)
  (dn:inner ℝ uj p₀=hj) (dm:inner ℝ uj p₁=hj)
  (x8:inner ℝ ua p₀=ha) (v1:inner ℝ ua p₁≤ ha)
  (fq:inner ℝ ub p₁=hb)
  (i9:inner ℝ ui x=hi+t) (v6:inner ℝ uj x=hj+t)
  (bd:inner ℝ ua x≤ ha+t) (n5:inner ℝ ub x≤ hb+t)
  (i3:inner ℝ ui y=hi+t) (v3:inner ℝ uj y=hj+t)
  (v4:inner ℝ ua y≤ ha+t) (t6:inner ℝ ub y≤ hb+t):
  dist x y≤‖p₀-p₁‖+t*(((1-inner ℝ ua ((1+inner ℝ ui uj)⁻¹•(ui+uj))) /
   inner ℝ ua n-(1-inner ℝ ub ((1+inner ℝ ui uj)⁻¹•(ui+uj)))/inner ℝ ub n)*‖n‖):=by
 set c:=inner ℝ ui uj with eb
 have k4:1+c≠0:=by nlinarith
 set e:E3:=(1+c)⁻¹•(ui+uj) with he
 have mw:inner ℝ ui ui=(1:ℝ):=by rw [ipSelf,n6];norm_num
 have mv:inner ℝ uj uj=(1:ℝ):=by rw [ipSelf,n0];norm_num
 have s7:inner ℝ ui e=1:=by
  rw[he,ipSmR,ipAddR,mw,←eb];exact inv_mul_cancel₀ k4
 have kp:inner ℝ uj e=1:=by
  rw[he,ipSmR,ipAddR,mv,ipComm ui uj,←eb,add_comm c 1]
  exact inv_mul_cancel₀ k4
 set A:=inner ℝ ua n
 set B:=inner ℝ ub n
 set Ka:=1-inner ℝ ua e
 set Kb:=1-inner ℝ ub e
 have bo:∀d:E3,inner ℝ ui d=0→ inner ℝ uj d=0 →
   d=(inner ℝ d n/‖n‖^2)•n:=fun d h1 h2=>eqSN n6 n0 hc hn j5 j4 h1 h2
 have key:∀w:E3,inner ℝ ui w=hi+t→ inner ℝ uj w=hj+t →
   inner ℝ ua w≤ ha+t→ inner ℝ ub w≤ hb+t →
   w-t•e-p₀=(inner ℝ (w-t•e-p₀) n/‖n‖^2)•n ∧
   inner ℝ (w-t•e-p₀) n/‖n‖^2≤ t*Ka/A ∧
   inner ℝ (p₁-p₀) n/‖n‖^2+t*Kb/B≤ inner ℝ (w-t•e-p₀) n/‖n‖^2:=by
  intro w gc hwj hwa hwb
  have hd:=bo (w-t•e-p₀)
   (by rw [ipSubR,ipSubR,ipSmR,s7,gc,i7];ring)
   (by rw [ipSubR,ipSubR,ipSmR,kp,hwj,dn];ring)
  have aa:=bo (p₁-p₀) (by rw [ipSubR,i7,km,sub_self])
   (by rw [ipSubR,dn,dm,sub_self])
  refine ⟨hd,?_,?_⟩
  ·have h1:inner ℝ ua (w-t•e-p₀)≤ t*Ka:=by
    rw[ipSubR,ipSubR,ipSmR,x8];simp only [Ka];linarith
   rw[hd,ipSmR] at h1
   rw[leDiv i5];linarith
  ·have h2:inner ℝ ub (w-t•e-p₀)-inner ℝ ub (p₁-p₀)≤ t*Kb:=by
    rw[ipSubR,ipSubR,ipSmR,ipSubR]
    simp only[Kb];linarith
   rw[hd,aa,ipSmR,ipSmR] at h2
   have:t*Kb/B≤ inner ℝ (w-t•e-p₀) n/‖n‖^2-inner ℝ (p₁-p₀) n/‖n‖^2:=by
    rw[div_le_iff_of_neg m7];linarith
   linarith
 obtain ⟨da,en,hx3⟩:=key x i9 v6 bd n5
 obtain ⟨cz,gb,hy3⟩:=key y i3 v3 v4 t6
 set σx:=inner ℝ (x-t•e-p₀) n/‖n‖^2
 set σy:=inner ℝ (y-t•e-p₀) n/‖n‖^2
 set ρ:=inner ℝ (p₁-p₀) n/‖n‖^2
 have aa:p₁-p₀=ρ•n:=eqSN n6 n0 hc hn j5 j4
  (by rw [ipSubR,i7,km,sub_self]) (by rw [ipSubR,dn,dm,sub_self])
 have hρ:ρ≤0:=by
  have:inner ℝ ua (p₁-p₀)≤0:=by rw [ipSubR];linarith
  rw[aa,ipSmR] at this
  by_contra h;push_neg at h;nlinarith
 have a7:x-y=(σx-σy)•n:=by
  rw[sub_smul,←da,←cz];abel
 have hp:‖p₀-p₁‖=-ρ*‖n‖:=by
  rw[←neg_sub,norm_neg,aa,norm_smul,Real.norm_eq_abs,abs_of_nonpos hρ]
 rw[distN,a7,norm_smul,Real.norm_eq_abs,hp]
 have a6:|σx-σy| ≤ t*Ka/A-ρ-t*Kb/B:=by
  rw[XF];constructor<;>linarith
 have g8:0≤‖n‖:=normNN _
 have:t*((Ka/A-Kb/B)*‖n‖)=(t*Ka/A-t*Kb/B)*‖n‖:=by ring
 rw[this]
 have:=mulLeR a6 g8
 linarith
lemma inSD {ui uj:E3} (n6:‖ui‖=1) (n0:‖uj‖=1)
  (hc:inner ℝ ui uj^2<1):
  inner ℝ ui ((1+inner ℝ ui uj)⁻¹•(ui+uj))=1 ∧
   inner ℝ uj ((1+inner ℝ ui uj)⁻¹•(ui+uj))=1:=by
 have k4:1+inner ℝ ui uj≠0:=by nlinarith
 have mw:inner ℝ ui ui=(1:ℝ):=by rw [ipSelf,n6];norm_num
 have mv:inner ℝ uj uj=(1:ℝ):=by rw [ipSelf,n0];norm_num
 constructor
 ·rw [ipSmR,ipAddR,mw];exact inv_mul_cancel₀ k4
 ·rw [ipSmR,ipAddR,mv,ipComm ui uj,add_comm _ (1:ℝ)]
  exact inv_mul_cancel₀ k4
lemma edPE {S:Finset ι} {u:ι→ E3} {h:ι→ℝ} {i j:ι}
  (hu:∀k∈S,‖u k‖=1) (f0:i∈S) (e6:j∈S) (hc:inner ℝ (u i) (u j)^2<1)
  (g5:∀k∈S,k≠i→ k≠j→∀α β:ℝ,u k=α•u i+β•u j→¬(0≤α∧0≤β))
  {p₀ p₁:E3} (a5:p₀≠p₁) (dg:∀k∈S,inner ℝ (u k) p₀≤ h k)
  (hp₁:∀k∈S,inner ℝ (u k) p₁≤ h k)
  (i7:inner ℝ (u i) p₀=h i) (km:inner ℝ (u i) p₁=h i)
  (dn:inner ℝ (u j) p₀=h j) (dm:inner ℝ (u j) p₁=h j)
  {lam:ℝ} (hl0:0< lam) (pf:lam<1):
  ∀ᶠ t in 𝓝[>] (0:ℝ),p₀+lam•(p₁-p₀)+t•((1+inner ℝ (u i) (u j))⁻¹•(u i+u j)) ∈
   pF S u (λ k↦ h k+t) i∩pF S u (λ k↦ h k+t) j:=by
 set c:=inner ℝ (u i) (u j) with eb
 set e:E3:=(1+c)⁻¹•(u i+u j) with he
 set w:=p₀+lam•(p₁-p₀) with hw
 obtain ⟨s7,kp⟩:=inSD (hu i f0) (hu j e6) hc
 have jq:∀k,inner ℝ (u k) w=(1-lam)*inner ℝ (u k) p₀+lam*inner ℝ (u k) p₁:=by
  intro k;rw [hw,ipAddR,ipSmR,ipSubR];ring
 have k4:c<1:=by nlinarith
 have hke:∀k∈S,inner ℝ (u k) p₀=h k→ inner ℝ (u k) p₁=h k→ inner ℝ (u k) e≤1:=by
  intro k hk dk dj
  by_cases bu:k=i
  ·subst bu;exact s7.le
  by_cases pg:k=j
  ·subst pg;exact kp.le
  obtain ⟨n,g8,j5,j4⟩:=exOP (u i) (u j)
  rw[ipComm] at j5 j4
  have hd:=eqSN (hu i f0) (hu j e6) hc g8 j5 j4 (d:=p₁-p₀)
   (by rw [ipSubR,i7,km,sub_self]) (by rw [ipSubR,dn,dm,sub_self])
  set ρ:=inner ℝ (p₁-p₀) n/‖n‖^2
  have hρ:ρ≠0:=by
   intro h0;rw [h0,zero_smul,Qh] at hd;exact a5 hd.symm
  have hkn:inner ℝ (u k) n=0:=by
   have:inner ℝ (u k) (p₁-p₀)=0:=by rw [ipSubR,dk,dj,sub_self]
   rw[hd,ipSmR] at this
   rcases Qk.1 this with h0 | h0
   ·exact absurd h0 hρ
   ·exact h0
  obtain ⟨α,β,a6⟩:=eqCOI (hu i f0) (hu j e6) hc g8 j5 j4 hkn
  have b6:=g5 k hk bu pg α β a6
  have hii:inner ℝ (u i) (u i)=(1:ℝ):=by
   rw[ipSelf,hu i f0];norm_num
  have hjj:inner ℝ (u j) (u j)=(1:ℝ):=by
   rw[ipSelf,hu j e6];norm_num
  have f9:α^2+β^2+2*α*β*c=1:=by
   have h1:inner ℝ (u k) (u k)=(1:ℝ):=by
    rw[ipSelf,hu k hk];norm_num
   rw[a6] at h1
   simp only[ipAddL,ipAddR,inner_smul_left,ipSmR,
    RCLike.conj_to_real,hii,hjj,ipComm (u i) (u j),←eb] at h1
   linarith
  have e7:inner ℝ (u k) e=α+β:=by
   have h1:inner ℝ (u k) e=α*inner ℝ (u i) e+β*inner ℝ (u j) e:=by
    rw[a6,ipAddL,inner_smul_left,inner_smul_left];simp
   rw[h1,s7,kp];ring
  rw[e7]
  exact adLOO k4 f9 λ h'↦ b6 ⟨h'.1.le,h'.2.le⟩
 have hK:∀ᶠ t in 𝓝[>] (0:ℝ),∀k∈S,inner ℝ (u k) (w+t•e)≤ h k+t:=by
  rw[Qb]
  intro k hk
  by_cases c7:inner ℝ (u k) w< h k
  ·have t0:Tendsto (λ t:ℝ↦ inner ℝ (u k) (w+t•e)-t) (𝓝[>] 0)
     (𝓝 (inner ℝ (u k) w)):=by
    have:=((by fun_prop:Continuous λ t:ℝ↦ inner ℝ (u k) (w+t•e)-t).tendsto 0)
    simpa using this.mono_left nhdsWithin_le_nhds
   filter_upwards [t0.eventually (XM c7)] with t ht
   linarith
  ·have h0:=dg k hk
   have h1:=hp₁ k hk
   have hw4:inner ℝ (u k) w≤ h k:=by rw [jq];nlinarith
   have b9:inner ℝ (u k) w=h k:=Q0 hw4 (ZL.1 c7)
   rw[jq] at b9
   have dk:inner ℝ (u k) p₀=h k:=by nlinarith
   have dj:inner ℝ (u k) p₁=h k:=by nlinarith
   have:=hke k hk dk dj
   filter_upwards [self_mem_nhdsWithin] with t (ht:0< t)
   rw[ipAddR,ipSmR,jq,dk,dj]
   nlinarith
 filter_upwards [hK] with t ht
 refine ⟨⟨ht,?_⟩,⟨ht,?_⟩⟩
 ·rw [ipAddR,ipSmR,jq,i7,km,s7];ring
 ·rw [ipAddR,ipSmR,jq,dn,dm,kp];ring
lemma suSS (v:ι→ E3) {τ:Finset ι} {k:ι} (hk:k∈τ) (a:ℝ):
  ∑m∈τ,(if m=k then a else 0)•v m=a•v k:=by
 simp only[ite_smul,zero_smul]
 rw[Wf τ k,Q5 hk]
lemma coUP {a b:E3} (ha:‖a‖=1) (hb:‖b‖=1) (a6:inner ℝ a b^2<1)
  {α β α' β':ℝ} (h:α•a+β•b=α'•a+β'•b):α=α'∧β=β':=by
 have m5:inner ℝ a a=(1:ℝ):=by rw [ipSelf,ha];norm_num
 have o8:inner ℝ b b=(1:ℝ):=by rw [ipSelf,hb];norm_num
 have e1:=congrArg (λ v↦ inner ℝ a v) h
 have e2:=congrArg (λ v↦ inner ℝ b v) h
 simp only[ipAddR,ipSmR,m5,o8,ipComm a b] at e1 e2
 set c:=inner ℝ a b
 have h1:(α-α')*(1-c^2)=0:=by linear_combination e1-c*e2
 have h2:α=α':=by
  rcases Qk.1 h1 with h | h
  ·linarith
  ·exfalso;nlinarith
 refine ⟨h2,?_⟩
 subst h2
 have:(β-β')*(1-c^2)=0:=by linear_combination e2-c*e1
 rcases Qk.1 this with h | h
 ·linarith
 ·exfalso;nlinarith
lemma SF.inSLO2 (a4:SF S u T) (hu:∀i∈S,‖u i‖=1)
  {τ:Finset ι} (hτ:τ∈T) {a b:ι} (ha:a∈τ) (hb:b∈τ) (a6:a≠b):
  inner ℝ (u a) (u b)^2<1:=by
 have v8:=hu a (a4.subset τ hτ ha)
 have v7:=hu b (a4.subset τ hτ hb)
 set c:=inner ℝ (u a) (u b) with hc
 by_contra b5
 push_neg at b5
 have hcs:|c| ≤1:=by
  have:=ZK (u a) (u b)
  rw[v8,v7,one_mul] at this;exact this
 have kv:c^2=1:=by nlinarith [Qj c,sq_abs c]
 have j1:‖u a-c•u b‖^2=0:=by
  rw[←ipSelf]
  simp only[ipSubL,ipSubR,inner_smul_left,ipSmR,
   RCLike.conj_to_real,ipSelf,v8,v7,ipComm (u a) (u b),←hc]
  nlinarith
 have k6:u a-c•u b=0:=by
  rw[←Xe];exact (Ze two_ne_zero).1 j1
 have:=a4.coEZ hτ (λ m↦ (if m=a then 1 else 0)-if m=b then c else 0) (by
  simp only[sub_smul,sum_sub_distrib]
  rw[suSS u ha,suSS u hb,one_smul];exact k6) a ha
 simp[a6] at this
lemma SF.inT (a4:SF S u T) {p q r:ι}
  (a8:p≠q) (n8:p≠r) (bm:q≠r) (hτ:({p,q,r}:Finset ι)∈T):
  LinearIndependent ℝ ![u p,u q,u r]:=by
 rw[Fintype.linearIndependent_iff]
 intro w hw
 simp only[Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
  Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons] at hw
 have hp:p∈({p,q,r}:Finset ι):=by simp
 have hq:q∈({p,q,r}:Finset ι):=by simp
 have hr:r∈({p,q,r}:Finset ι):=by simp
 have key:=a4.coEZ hτ
  (λ m↦ ((if m=p then w 0 else 0)+(if m=q then w 1 else 0)) +
   if m=r then w 2 else 0) (by
   simp only[add_smul,sum_add_distrib]
   rw[suSS u hp,suSS u hq,suSS u hr];exact hw)
 have h0:=key p hp
 have h1:=key q hq
 have h2:=key r hr
 simp[a8,n8,bm,a8.symm,n8.symm,bm.symm] at h0 h1 h2
 intro m;fin_cases m<;>simp [h0,h1,h2]
lemma siLT {ui uj ua:E3} {α:ℝ} (n6:‖ui‖=1) (n0:‖uj‖=1)
  (v8:‖ua‖=1) (hc:inner ℝ ui uj^2<1) (hz:ui+uj=α•ua):α<2:=by
 have h1:inner ℝ (ui+uj) (ui+uj)=2+2*inner ℝ ui uj:=by
  simp only[ipAddL,ipAddR,ipSelf,n6,n0,
   ipComm ui uj]
  ring
 have h2:inner ℝ (α•ua) (α•ua)=α^2:=by
  simp only[inner_smul_left,ipSmR,ipSelf,v8,
   RCLike.conj_to_real]
  ring
 rw[hz,h2] at h1
 have:inner ℝ ui uj<1:=by nlinarith
 nlinarith
lemma paSLT {ui uj ua ub n:E3} {αa αb:ℝ} (n6:‖ui‖=1) (n0:‖uj‖=1)
  (v8:‖ua‖=1) (v7:‖ub‖=1) (wd:inner ℝ ui uj^2<1)
  (fm:inner ℝ ua ub^2<1) (hn:n≠0) (j5:inner ℝ ui n=0)
  (j4:inner ℝ uj n=0) (i5:inner ℝ ua n=0) (m7:inner ℝ ub n=0)
  (hz:ui+uj=αa•ua+αb•ub)
  (hi:∀l m:ℝ,ui=l•ua+m•ub→¬(0< l∧0< m))
  (hj:∀l m:ℝ,uj=l•ua+m•ub→¬(0< l∧0< m))
  (a5:¬((ui=ua∧uj=ub)∨(ui=ub∧uj=ua))):αa+αb<2:=by
 obtain ⟨li,mi,k9⟩:=eqCOI v8 v7 fm hn i5 m7 j5
 obtain ⟨lj,mj,g0⟩:=eqCOI v8 v7 fm hn i5 m7 j4
 set c:=inner ℝ ua ub with hc
 have k4:c<1:=by nlinarith
 have m5:inner ℝ ua ua=(1:ℝ):=by rw [ipSelf,v8];norm_num
 have o8:inner ℝ ub ub=(1:ℝ):=by rw [ipSelf,v7];norm_num
 have f9:∀v:E3,‖v‖=1→∀l m:ℝ,v=l•ua+m•ub →
   l^2+m^2+2*l*m*c=1:=by
  intro v hv l m a99
  have h1:inner ℝ v v=(1:ℝ):=by rw [ipSelf,hv];norm_num
  rw[a99] at h1
  simp only[ipAddL,ipAddR,inner_smul_left,ipSmR,
   RCLike.conj_to_real,m5,o8,ipComm ua ub,←hc] at h1
  linarith
 have sk:=f9 ui n6 li mi k9
 have sh:=f9 uj n0 lj mj g0
 have cr:αa=li+lj∧αb=mi+mj:=by
  refine coUP v8 v7 fm ?_
  rw[←hz,k9,g0];module
 have si:=adLOO k4 sk (hi li mi k9)
 have sj:=adLOO k4 sh (hj lj mj g0)
 rw[cr.1,cr.2]
 by_contra b5
 have ei:li+mi=1:=by linarith
 have ej:lj+mj=1:=by linarith
 have hn5:ui≠uj:=by
  intro h;rw [h,ipSelf,n0] at wd;norm_num at wd
 rcases eqOAE k4 sk ei with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
 rcases eqOAE k4 sh ej with ⟨h3,h4⟩ | ⟨h3,h4⟩
 ·exact hn5 (by rw [k9,g0,h1,h2,h3,h4])
 ·exact a5 (Or.inl ⟨by rw [k9,h1,h2];simp,by rw [g0,h3,h4];simp⟩)
 ·exact a5 (Or.inr ⟨by rw [k9,h1,h2];simp,by rw [g0,h3,h4];simp⟩)
 ·exact hn5 (by rw [k9,g0,h1,h2,h3,h4])
lemma SF.twTLT (a4:SF S u T) (hu:∀i∈S,‖u i‖=1)
  (c9:∀i∈S,∀j∈S,u i=u j→ i=j) (e9:∀i∈S,∃τ∈T,i∈τ)
  {τ:Finset ι} (hτ:τ∈T) {i j a b:ι} (f0:i∈S) (e6:j∈S) (a9:i≠j)
  (hc:inner ℝ (u i) (u j)^2<1) (a5:¬FaE T i j) (ha:a∈τ) (hb:b∈τ)
  (a6:a≠b) {n:E3} (g8:n≠0) (j5:inner ℝ (u i) n=0)
  (j4:inner ℝ (u j) n=0) {αa αb:ℝ} (oa:0≤αa) (hαb:0≤αb)
  (hpa:0<αa→ inner ℝ (u a) n=0) (ez:0<αb→ inner ℝ (u b) n=0)
  (hz:u i+u j=αa•u a+αb•u b):αa+αb<2:=by
 have j7:=a4.subset τ hτ ha
 have j6:=a4.subset τ hτ hb
 rcases QU oa with h0 | b33
 ·rw [←h0,zero_smul,zero_add] at hz
  have:=siLT (hu i f0) (hu j e6) (hu b j6) hc hz
  linarith
 rcases QU hαb with h0 | b31
 ·rw [←h0,zero_smul,add_zero] at hz
  have:=siLT (hu i f0) (hu j e6) (hu a j7) hc hz
  linarith
 have fm:=a4.inSLO2 hu hτ ha hb a6
 have g5:∀k∈S,∀l m:ℝ,u k=l•u a+m•u b→¬(0< l∧0< m):=by
  intro k hk l m uv ⟨hl,hm⟩
  by_cases fh:k=a
  ·subst fh
   have:=(coUP (hu k hk) (hu b j6) fm
    (show (1:ℝ)•u k+(0:ℝ)•u b=l•u k+m•u b by rw [←uv];simp)).2
   linarith
  by_cases u6:k=b
  ·subst u6
   have:=(coUP (hu a j7) (hu k hk) fm
    (show (0:ℝ)•u a+(1:ℝ)•u k=l•u a+m•u k by rw [←uv];simp)).1
   linarith
  apply a4.raNMF (e9 k hk) hτ (B:={a,b})
   (by
     intro x hx;simp only [Finset.mem_insert,Finset.mem_singleton] at hx
     rcases hx with rfl | rfl<;>assumption)
   (by simp [fh,u6])
  refine ⟨λ x↦ if x=a then l else m,λ x hx↦ by
   dsimp only;split_ifs<;>linarith,?_⟩
  rw[sum_pair a6];simpa [a6.symm] using uv
 refine paSLT (hu i f0) (hu j e6) (hu a j7) (hu b j6) hc fm g8 j5 j4
  (hpa b33) (ez b31) hz (g5 i f0) (g5 j e6) ?_
 rintro (⟨h1,h2⟩ | ⟨h1,h2⟩)
 ·have e1:=c9 i f0 a j7 h1
  have e2:=c9 j e6 b j6 h2
  subst e1;subst e2
  exact a5 ⟨a9,τ,hτ,ha,hb⟩
 ·have e1:=c9 i f0 b j6 h1
  have e2:=c9 j e6 a j7 h2
  subst e1;subst e2
  exact a5 ⟨a9,τ,hτ,hb,ha⟩
lemma SF.noDL (a4:SF S u T)
  (hu:∀i∈S,‖u i‖=1) (c9:∀i∈S,∀j∈S,u i=u j→ i=j)
  (e9:∀i∈S,∃τ∈T,i∈τ) {g:Finset ι→ E3} {h:ι→ℝ}
  (so:∀τ∈T,∀k∈τ,inner ℝ (u k) (g τ)=h k)
  (d6:∀τ∈T,∀k∈S,inner ℝ (u k) (g τ)≤ h k)
  {i j:ι} (f0:i∈S) (e6:j∈S) (a9:i≠j) (hc:inner ℝ (u i) (u j)^2<1)
  (a5:¬FaE T i j):
  ∃C:ℝ,∀t:ℝ,0< t→∀x∈pF S u (λ k↦ h k+t) i ∩
   pF S u (λ k↦ h k+t) j,∀y∈pF S u (λ k↦ h k+t) i ∩
   pF S u (λ k↦ h k+t) j,dist x y≤ C*t:=by
 obtain ⟨τ,hτ,α,hα,hz⟩:=a4.complete (u i+u j)
 obtain ⟨n,g8,j5,j4⟩:=exOP (u i) (u j)
 rw[ipComm] at j5 j4
 set sα:=∑a∈τ,α a with hsα
 have qs:=a4.subset τ hτ
 have th:∀t:ℝ,∀x∈pF S u (λ k↦ h k+t) i ∩
   pF S u (λ k↦ h k+t) j,
   ∑a∈τ,α a*(h a+t-inner ℝ (u a) x)≤ t*(sα-2):=by
  intro t x ⟨⟨_,i9⟩,⟨_,v6⟩⟩
  have e1:∑a∈τ,α a*inner ℝ (u a) x=inner ℝ (u i) x+inner ℝ (u j) x:=by
   rw[←ipAddL,hz,sum_inner]
   exact Qa rfl λ a _↦ by rw [inner_smul_left,RCLike.conj_to_real]
  have e2:∑a∈τ,α a*h a=inner ℝ (u i) (g τ)+inner ℝ (u j) (g τ):=by
   rw[←ipAddL,hz,sum_inner]
   exact Qa rfl λ a ha↦ by
    rw[inner_smul_left,RCLike.conj_to_real,so τ hτ a ha]
  have e3:∑a∈τ,α a*(h a+t-inner ℝ (u a) x) =
    ∑a∈τ,α a*h a+t*sα-∑a∈τ,α a*inner ℝ (u a) x:=by
   rw[hsα,mul_sum,←sum_add_distrib,←sum_sub_distrib]
   exact Qa rfl λ a _↦ by ring
  rw[e3,e1,e2]
  have:=d6 τ hτ i f0
  have:=d6 τ hτ j e6
  simp only at i9 v6
  linarith
 have sz:∀t:ℝ,∀x∈pF S u (λ k↦ h k+t) i ∩
   pF S u (λ k↦ h k+t) j,∀a∈τ,0≤α a*(h a+t-inner ℝ (u a) x):=by
  intro t x ⟨⟨oj,_⟩,_⟩ a ha
  have:=oj a (qs ha)
  exact Qd (hα a ha) (by simp only at this;linarith)
 have e65:0≤ sα:=Qq λ a ha↦ hα a ha
 by_cases hA:∃a∈τ,0<α a∧inner ℝ (u a) n≠0
 ·obtain ⟨a,ha,oa,i5⟩:=hA
  refine ⟨sα/α a/|inner ℝ (u a) n| *‖n‖,λ t ht x hx y hy↦ ?_⟩
  have o1:∀w∈pF S u (λ k↦ h k+t) i ∩
    pF S u (λ k↦ h k+t) j,
    0≤ h a+t-inner ℝ (u a) w∧h a+t-inner ℝ (u a) w≤ t*sα/α a:=by
   intro w hw
   have h1:=th t w hw
   have h2:=QB (sz t w hw) ha
   have h3:=sz t w hw a ha
   refine ⟨(mul_nonneg_iff_of_pos_left oa).1 h3,?_⟩
   rw[leDiv oa];nlinarith
  obtain ⟨da,en⟩:=o1 x hx
  obtain ⟨cz,gb⟩:=o1 y hy
  obtain ⟨⟨_,i9⟩,⟨_,v6⟩⟩:=hx
  obtain ⟨⟨_,i3⟩,⟨_,v3⟩⟩:=hy
  simp only at i9 v6 i3 v3
  have hd:=eqSN (hu i f0) (hu j e6) hc g8 j5 j4 (d:=x-y)
   (by rw [ipSubR,i9,i3,sub_self]) (by rw [ipSubR,v6,v3,sub_self])
  set σ:=inner ℝ (x-y) n/‖n‖^2
  have hσ:|σ| *|inner ℝ (u a) n| ≤ t*sα/α a:=by
   have:inner ℝ (u a) (x-y)=σ*inner ℝ (u a) n:=by
    conv_lhs=>rw [hd]
    rw[ipSmR]
   rw[←Wo,←this,ipSubR,XF]
   constructor<;>linarith
  have b6:0< |inner ℝ (u a) n|:=Wn.2 i5
  rw[distN,hd,norm_smul,Real.norm_eq_abs]
  have:|σ| ≤ t*sα/α a/|inner ℝ (u a) n|:=by rw [leDiv b6];exact hσ
  calc
   |σ| *‖n‖≤ t*sα/α a/|inner ℝ (u a) n| *‖n‖:=
     mulLeR this (normNN _)
   _=sα/α a/|inner ℝ (u a) n| *‖n‖*t:=by ring
 ·push_neg at hA
  have c7:sα<2:=by
   obtain ⟨p,q,r,a8,n8,bm,rfl⟩:=Zb.1 (a4.card _ hτ)
   have hp:p∈({p,q,r}:Finset ι):=by simp
   have hq:q∈({p,q,r}:Finset ι):=by simp
   have hr:r∈({p,q,r}:Finset ι):=by simp
   have c6:∀F:ι→ E3,∑m∈({p,q,r}:Finset ι),F m=F p+F q+F r:=by
    intro F
    rw[Zf (by simp [a8,n8]),Zf (by simp [bm]),
     sum_singleton,ZA]
   have hsR:sα=α p+α q+α r:=by
    rw[hsα,Zf (by simp [a8,n8]),Zf (by simp [bm]),
     sum_singleton,ZA]
   rw[c6] at hz
   rw[hsR]
   have two:=fun {a b:ι} (ha:a∈({p,q,r}:Finset ι)) (hb:b∈({p,q,r}:Finset ι))
     (a6:a≠b) (j9:u i+u j=α a•u a+α b•u b) =>
    a4.twTLT  hu c9  e9  hτ f0  e6  a9  hc a5  ha hb a6  g8  j5  j4
     (hα a ha) (hα b hb) (hA a ha) (hA b hb) j9
   by_cases ot:α r=0
   ·rw [ot,zero_smul,add_zero] at hz
    have:=two hp hq a8 hz;linarith
   by_cases bn:α q=0
   ·rw [bn,zero_smul,add_zero] at hz
    have:=two hp hr n8 hz;linarith
   by_cases t8:α p=0
   ·rw [t8,zero_smul,zero_add] at hz
    have:=two hq hr bm hz;linarith
   exfalso
   have hpn:=hA p hp (Qo (hα p hp) (Ne.symm t8))
   have hqn:=hA q hq (Qo (hα q hq) (Ne.symm bn))
   have hrn:=hA r hr (Qo (hα r hr) (Ne.symm ot))
   exact g8 (eqZOI2 (a4.inT a8 n8 bm hτ) hpn hqn hrn)
  refine ⟨0,λ t ht x hx y _↦ ?_⟩
  exfalso
  have h1:=th t x hx
  have h2:=Qq (sz t x hx)
  nlinarith
lemma SF.poKB (a4:SF S u T) (h:ι→ℝ):
  Bornology.IsBounded (poK S u h):=by
 choose τf nx cf hcf hzf using λ y:E3↦ a4.complete y
 set B:E3→ℝ:=fun y=>∑a∈τf y,cf y a*h a
 have hB:∀y,∀x∈poK S u h,inner ℝ y x≤ B y:=by
  intro y x hx
  conv_lhs=>rw [hzf y]
  rw[sum_inner]
  refine QY λ a ha↦ ?_
  rw[inner_smul_left,RCLike.conj_to_real]
  exact mulLeL (hx a (a4.subset _ (nx y) ha)) (hcf y a ha)
 set R:ℝ:=∑m:Fin 3,(|B (EuclideanSpace.single m 1)|+|B (-EuclideanSpace.single m 1)|)
 have p9:∀x∈poK S u h,∀m:Fin 3,|x m| ≤ R:=by
  intro x hx m
  have h1:=hB (EuclideanSpace.single m 1) x hx
  have h2:=hB (-EuclideanSpace.single m 1) x hx
  rw[Xi] at h1
  rw[inner_neg_left,Xi] at h2
  simp only[map_one,one_mul] at h1 h2
  have d6:|B (EuclideanSpace.single m 1)|+|B (-EuclideanSpace.single m 1)| ≤ R:=
   QB            (f:=fun m:Fin 3 =>
    |B (EuclideanSpace.single m 1)|+|B (-EuclideanSpace.single m 1)|)
    (λ _ _↦ by positivity) (Finset.mem_univ m)
  rw[XF]
  constructor
  ·linarith [QH (B (-EuclideanSpace.single m 1)),Qj (B (EuclideanSpace.single m 1))]
  ·linarith [QH (B (EuclideanSpace.single m 1)),Qj (B (-EuclideanSpace.single m 1))]
 rw[Metric.isBounded_iff_subset_closedBall 0]
 refine ⟨3*R,λ x hx↦ ?_⟩
 rw[Metric.mem_closedBall,Z7]
 have hR:0≤ R:=Xz (Qj _) (p9 x hx 0)
 calc
  ‖x‖=√(∑m:Fin 3,‖x m‖^2):=XJ x
  _≤√((3*R)^2):=by
    apply Real.sqrt_le_sqrt
    simp only[Fin.sum_univ_three,Real.norm_eq_abs]
    have h0:=p9 x hx 0
    have h1:=p9 x hx 1
    have h2:=p9 x hx 2
    nlinarith[Qj (x 0),Qj (x 1),Qj (x 2),sq_abs (x 0),
     sq_abs (x 1),sq_abs (x 2)]
  _=3*R:=Xg (by positivity)
lemma inLOO {a b:E3} (ha:‖a‖=1) (hb:‖b‖=1) (a6:a≠b):
  inner ℝ a b<1:=by
 have h1:=real_inner_le_norm a b
 rw[ha,hb,mul_one] at h1
 rcases lt_or_eq_of_le h1 with h | h
 ·exact h
 ·exfalso;apply a6
  have:‖a-b‖^2=0:=by
   rw[←ipSelf,ipSubL,ipSubR,ipSubR,
    ipSelf,ipSelf,ipComm a b,h,ha,hb]
   ring
  exact Qh.1 (Xe.1 ((Ze two_ne_zero).1 this))
lemma faPS (hu:∀i∈S,‖u i‖=1)
  (c9:∀i∈S,∀j∈S,u i=u j→ i=j) (e9:∀i∈S,∃τ∈T,i∈τ)
  {g:Finset ι→ E3} {h:ι→ℝ}
  (so:∀τ∈T,∀k∈τ,inner ℝ (u k) (g τ)=h k)
  (d6:∀τ∈T,∀k∈S,inner ℝ (u k) (g τ)≤ h k) {t:ℝ} (ht:0< t):
  FaP S u (λ k↦ h k+t):=by
 intro i hi
 obtain ⟨τ,hτ,g9⟩:=e9 i hi
 refine ⟨g τ+t•u i,?_,λ k hk bu↦ ?_⟩
 ·rw [ipAddR,ipSmR,so τ hτ i g9,ipSelf,
   hu i hi];ring
 ·have h1:=inLOO (hu k hk) (hu i hi) λ e↦ bu (c9 k hk i hi e)
  rw[ipAddR,ipSmR]
  have:=d6 τ hτ k hk
  nlinarith
structure FaS (S:Finset ι) (u:ι→ E3) (T:Finset (Finset ι)) (W:ι→ι→ℝ)
  (g:Finset ι→ E3) (h:ι→ℝ):Prop where
 tight:∀τ∈T,∀k∈τ,inner ℝ (u k) (g τ)=h k
 le:∀τ∈T,∀k∈S,inner ℝ (u k) (g τ)≤ h k
 jump:∀τ∈T,∀τ'∈T,τ≠τ'→∀i∈τ,∀j∈τ,i≠j→ i∈τ'→ j∈τ' →
  ‖g τ-g τ'‖=-W i j*√(1-inner ℝ (u i) (u j)^2)
lemma teOB {f:ℝ→ℝ} {L C:ℝ} (sg:∀t,0< t→ f t≤ L+C*t)
  (b52:∀δ>0,∀ᶠ t in 𝓝[>] (0:ℝ),L-δ≤ f t):
  Tendsto f (𝓝[>] (0:ℝ)) (𝓝 L):=by
 rw[XU]
 intro ε hε
 have h1:∀ᶠ t in 𝓝[>] (0:ℝ),t<ε/(|C|+1):=
  nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
 filter_upwards [b52 (ε/2) (by positivity),h1,self_mem_nhdsWithin] with t d7 o5 jw
 have ss:(0:ℝ)< t:=jw
 rw[Real.dist_eq,XE]
 have hCt:C*t≤ |C| *t:=mulLeR (QH C) ss.le
 have:|C| *t<ε:=by
  rw[lt_div_iff₀ (by positivity)] at o5
  nlinarith[Qj C]
 constructor
 ·linarith
 ·linarith [sg t ss]
lemma SF.edDT (a4:SF S u T)
  (hu:∀i∈S,‖u i‖=1) (e9:∀i∈S,∃τ∈T,i∈τ)
  {W:ι→ι→ℝ} {g:Finset ι→ E3} {h:ι→ℝ} (hs:FaS S u T W g h)
  {i j:ι} (f0:i∈S) (e6:j∈S) (a9:i≠j) (hc:inner ℝ (u i) (u j)^2<1)
  (hE:FaE T i j):
  Tendsto (λ t↦ Metric.diam (pF S u (λ k↦ h k+t) i ∩
   pF S u (λ k↦ h k+t) j)) (𝓝[>] (0:ℝ))
   (𝓝 (-W i j*√(1-inner ℝ (u i) (u j)^2))):=by
 obtain ⟨_,τ,hτ,g9,o0⟩:=hE
 have hi4:({i,j}:Finset ι)⊆τ:=by
  intro x hx;simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl<;>assumption
 have m8:(τ \ {i,j}).card=1:=by
  rw[Finset.card_sdiff_of_subset hi4,a4.card τ hτ,Xp a9]
 obtain ⟨a,ha⟩:=Z8.1 (by rw [m8];norm_num)
 rw[Zy,Finset.mem_insert,Finset.mem_singleton] at ha
 obtain ⟨ds,wq⟩:=ha
 push_neg at wq
 obtain ⟨p3,u8⟩:=wq
 have j7:=a4.subset τ hτ ds
 obtain ⟨n₀,uc,it,ir⟩:=exOP (u i) (u j)
 rw[ipComm] at it ir
 have hn3:inner ℝ (u a) n₀≠0:=by
  intro h0
  obtain ⟨α,β,a6⟩:=eqCOI (hu i f0) (hu j e6) hc uc it ir h0
  have:=a4.coEZ hτ (λ m↦ ((if m=a then 1 else 0)-if m=i then α else 0) -
   if m=j then β else 0) (by
    simp only[sub_smul,sum_sub_distrib]
    rw[suSS u ds,suSS u g9,suSS u o0,one_smul,a6]
    abel) a ds
  simp[p3,u8] at this
 obtain ⟨n,g8,j5,j4,i5⟩:∃n:E3,n≠0∧inner ℝ (u i) n=0 ∧
   inner ℝ (u j) n=0∧0< inner ℝ (u a) n:=by
  rcases Xy hn3 with h0 | h0
  ·exact ⟨-n₀,ZO.2 uc,by rw [inner_neg_right,it,neg_zero],
    by rw [inner_neg_right,ir,neg_zero],by rw [inner_neg_right];linarith⟩
  ·exact ⟨n₀,uc,it,ir,h0⟩
 obtain ⟨τ',d5,x5,w9,b,ba,m7⟩:=a4.exCOS hτ g9 o0 a9 g8 j5 j4
 have j6:=a4.subset τ' d5 ba
 have a88:τ≠τ':=by
  intro b9
  subst b9
  have n4:b≠i:=by rintro rfl;linarith
  have n3:b≠j:=by rintro rfl;linarith
  have gw:b≠a:=by rintro rfl;linarith
  have h4:({i,j,a,b}:Finset ι)⊆τ:=by
   intro x hx;simp only [Finset.mem_insert,Finset.mem_singleton] at hx
   rcases hx with rfl | rfl | rfl | rfl<;>assumption
  have:=Zd h4
  rw[a4.card τ hτ,Finset.card_insert_of_notMem (by simp [a9,p3.symm,n4.symm]),
   Finset.card_insert_of_notMem (by simp [u8.symm,n3.symm]),
   Xp gw.symm] at this
  omega
 have hL:=hs.jump τ hτ τ' d5 a88 i g9 j o0 a9 x5 w9
 rw[←hL]
 set L:=‖g τ-g τ'‖
 set C:=((1-inner ℝ (u a) ((1+inner ℝ (u i) (u j))⁻¹•(u i+u j)))/inner ℝ (u a) n -
  (1-inner ℝ (u b) ((1+inner ℝ (u i) (u j))⁻¹•(u i+u j)))/inner ℝ (u b) n)*‖n‖
 have aw:∀t:ℝ,0≤ t→∀x∈pF S u (λ k↦ h k+t) i ∩
   pF S u (λ k↦ h k+t) j,∀y∈pF S u (λ k↦ h k+t) i ∩
   pF S u (λ k↦ h k+t) j,dist x y≤ L+|C| *t:=by
  intro t ht x ⟨⟨oj,i9⟩,⟨_,v6⟩⟩ y ⟨⟨q6,i3⟩,⟨_,v3⟩⟩
  have bd:=oj a j7
  have n5:=oj b j6
  have v4:=q6 a j7
  have t6:=q6 b j6
  simp only at i9 v6 i3 v3 bd n5 v4 t6
  have:=edDL (hu i f0) (hu j e6) hc g8 j5 j4 i5 m7
   (hs.tight τ hτ i g9) (hs.tight τ' d5 i x5) (hs.tight τ hτ j o0)
   (hs.tight τ' d5 j w9) (hs.tight τ hτ a ds) (hs.le τ' d5 a j7)
   (hs.tight τ' d5 b ba) i9 v6 bd n5 i3 v3 v4 t6
  have:t*C≤ |C| *t:=by rw [QO];exact mulLeR (QH C) ht
  linarith
 have sg:∀t,0< t→ Metric.diam (pF S u (λ k↦ h k+t) i ∩
   pF S u (λ k↦ h k+t) j)≤ L+|C| *t:=fun t ht =>
  QI (by positivity) (aw t ht.le)
 refine teOB sg λ δ hδ↦ ?_
 by_cases hLδ:L≤δ
 ·exact Qc λ t ↦
   Xz (by linarith:L-δ≤0) ZH
 push_neg at hLδ
 have hL3:0< L:=hδ.trans hLδ
 have a5:g τ≠g τ':=fun e=>by simp [L,e] at hL3
 have g5:∀k∈S,k≠i→ k≠j→∀α β:ℝ,u k=α•u i+β•u j →
   ¬(0≤α∧0≤β):=by
  intro k hk bu pg α β a6 ⟨hα,hβ⟩
  refine a4.raNMF (e9 k hk) hτ hi4 (by simp [bu,pg])
   ⟨λ x↦ if x=i then α else β,λ x _↦ by dsimp only;split_ifs<;>assumption,?_⟩
  rw[sum_pair a9];simpa [a9.symm] using a6
 set l₁:=δ/(2*L)
 have hl₁:0< l₁:=by positivity
 have e69:l₁<1/2:=by
  rw[div_lt_iff₀ (by positivity)];linarith
 have ev1:=edPE hu f0 e6 hc g5 a5 (λ k hk↦ hs.le τ hτ k hk)
  (λ k hk↦ hs.le τ' d5 k hk) (hs.tight τ hτ i g9) (hs.tight τ' d5 i x5)
  (hs.tight τ hτ j o0) (hs.tight τ' d5 j w9) hl₁ (by linarith)
 have ev2:=edPE hu f0 e6 hc g5 a5 (λ k hk↦ hs.le τ hτ k hk)
  (λ k hk↦ hs.le τ' d5 k hk) (hs.tight τ hτ i g9) (hs.tight τ' d5 i x5)
  (hs.tight τ hτ j o0) (hs.tight τ' d5 j w9) (lam:=1-l₁) (by linarith) (by linarith)
 filter_upwards [ev1,ev2,self_mem_nhdsWithin] with t h1 h2 (ht:0< t)
 have f7:Bornology.IsBounded (pF S u (λ k↦ h k+t) i ∩
   pF S u (λ k↦ h k+t) j):=
  Metric.isBounded_iff.2 ⟨_,aw t ht.le⟩
 have hd:=Qn f7 h1 h2
 have hc4:dist (g τ+l₁•(g τ'-g τ) +
   t•((1+inner ℝ (u i) (u j))⁻¹•(u i+u j)))
   (g τ+(1-l₁)•(g τ'-g τ)+t•((1+inner ℝ (u i) (u j))⁻¹•(u i+u j))) =
   (1-2*l₁)*L:=by
  rw[distN]
  have:g τ+l₁•(g τ'-g τ)+t•((1+inner ℝ (u i) (u j))⁻¹•(u i+u j)) -
    (g τ+(1-l₁)•(g τ'-g τ)+t•((1+inner ℝ (u i) (u j))⁻¹•(u i+u j))) =
    (1-2*l₁)•(g τ-g τ'):=by module
  rw[this,norm_smul,Real.norm_eq_abs,ZB (by linarith)]
 have:(1-2*l₁)*L=L-δ:=by
  simp only[l₁];field_simp
 linarith
lemma SF.diDT (a4:SF S u T)
  (hu:∀i∈S,‖u i‖=1) (c9:∀i∈S,∀j∈S,u i=u j→ i=j)
  (e9:∀i∈S,∃τ∈T,i∈τ) {W:ι→ι→ℝ}
  (d9:∀i∈S,∀j∈S,i≠j→ W i j≠0→ FaE T i j)
  {g:Finset ι→ E3} {h:ι→ℝ} (hs:FaS S u T W g h)
  {i j:ι} (f0:i∈S) (e6:j∈S) (a9:i≠j):
  Tendsto (λ t↦ Metric.diam (pF S u (λ k↦ h k+t) i ∩
   pF S u (λ k↦ h k+t) j)/√(1-inner ℝ (u i) (u j)^2)) (𝓝[>] (0:ℝ))
   (𝓝 (-W i j)):=by
 by_cases hc:inner ℝ (u i) (u j)^2<1
 ·have k0:0<√(1-inner ℝ (u i) (u j)^2):=QS.2 (by linarith)
  have bt:Tendsto (λ t↦ Metric.diam (pF S u (λ k↦ h k+t) i ∩
    pF S u (λ k↦ h k+t) j)) (𝓝[>] (0:ℝ))
    (𝓝 (-W i j*√(1-inner ℝ (u i) (u j)^2))):=by
   by_cases hE:FaE T i j
   ·exact a4.edDT hu e9 hs f0 e6 a9 hc hE
   ·have hW:W i j=0:=by
     by_contra h0;exact hE (d9 i f0 j e6 a9 h0)
    rw[hW,neg_zero,zero_mul]
    obtain ⟨C,hC⟩:=a4.noDL hu c9 e9 hs.tight hs.le f0 e6 a9 hc hE
    refine teOB (C:=|C|) (λ t ht↦ ?_) λ δ hδ ↦
     Qc                          λ   t ↦
      Xz (by linarith:(0:ℝ)-δ≤0) ZH
    rw[zero_add]
    exact QI (by positivity) λ x hx y hy ↦
     (hC t ht x hx y hy).trans (mulLeR (QH C) ht.le)
  have:=bt.div_const (√(1-inner ℝ (u i) (u j)^2))
  rwa [X4,div_self k0.ne',mul_one] at this
 ·have hW:W i j=0:=by
   by_contra h0
   obtain ⟨_,τ,hτ,g9,o0⟩:=d9 i f0 j e6 a9 h0
   exact hc (a4.inSLO2 hu hτ g9 o0 a9)
  have:√(1-inner ℝ (u i) (u j)^2)=0:=Wb.2 (by push_neg at hc;linarith)
  simp only[this,div_zero,hW,neg_zero]
  exact Zg
theorem SF.maAOS (a4:SF S u T)
  (hu:∀i∈S,‖u i‖=1) (c9:∀i∈S,∀j∈S,u i=u j→ i=j)
  (e9:∀i∈S,∃τ∈T,i∈τ) {W:ι→ι→ℝ}
  (d9:∀i∈S,∀j∈S,i≠j→ W i j≠0→ FaE T i j)
  (i6:∀i∈S,∑j∈S,W i j•u j=0)
  {g:Finset ι→ E3} {h:ι→ℝ} (hs:FaS S u T W g h):
  ∀ε>0,∃h':ι→ℝ,Bornology.IsBounded (poK S u h')∧FaP S u h' ∧
   ∀i∈S,∀j∈S,|poH S u h' i j-W i j|<ε:=by
 intro ε hε
 have he7:∀i∈S,∀j∈S,Tendsto (λ t↦ poH S u (λ k↦ h k+t) i j)
   (𝓝[>] (0:ℝ)) (𝓝 (W i j)):=by
  intro i hi j hj
  by_cases a9:i=j
  ·subst a9
   have hd8:W i i=∑k∈S.erase i,-W i k*inner ℝ (u i) (u k):=by
    have h1:=congrArg (λ v↦ inner ℝ (u i) v) (i6 i hi)
    simp only[inner_sum,ipSmR,inner_zero_right] at h1
    rw[←Z5 S _ hi,ipSelf,hu i hi] at h1
    have:∑k∈S.erase i,-W i k*inner ℝ (u i) (u k) =
      -∑k∈S.erase i,W i k*inner ℝ (u i) (u k):=by
     rw[←sum_neg_distrib];exact Qa rfl λ k _↦ by ring
    rw[this];linarith
   rw[hd8]
   simp only[poH]
   refine ZX _ λ k hk↦ ?_
   exact (a4.diDT hu c9 e9 d9 hs hi (XB hk)
    (XI hk).symm).mul_const _
  ·simp only [poH,Qw a9]
   have:=(a4.diDT hu c9 e9 d9 hs hi hj a9).neg
   rwa [neg_neg] at this
 have vm:∀ᶠ t in 𝓝[>] (0:ℝ),0< t∧∀i∈S,∀j∈S,
   |poH S u (λ k↦ h k+t) i j-W i j|<ε:=by
  refine (eventually_mem_nhdsWithin).and ?_
  rw[Qb]
  intro i hi
  rw[Qb]
  intro j hj
  exact (XU.1 (he7 i hi j hj) ε hε).mono λ t ht↦ by
   rwa [Real.dist_eq] at ht
 obtain ⟨t,ht,u9⟩:=vm.exists
 exact ⟨_,a4.poKB _,faPS hu c9 e9 hs.tight hs.le ht,u9⟩
end
end FanApprox
section FanConvexity
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
variable {ι:Type*}
def cr32 (a b:E3):E3:=
 !₂[a 1*b 2-a 2*b 1,a 2*b 0-a 0*b 2,a 0*b 1-a 1*b 0]
def orC (a b c:E3):E3:=
 if 0< vol3 a b c then cr32 a b else cr32 b a
lemma cr3AZ (a b:E3):cr32 a b 0=a 1*b 2-a 2*b 1:=by
 simp[cr32]
lemma cr3AO (a b:E3):cr32 a b 1=a 2*b 0-a 0*b 2:=by
 simp[cr32]
lemma cr3AT (a b:E3):cr32 a b 2=a 0*b 1-a 1*b 0:=by
 simp[cr32]
lemma inEC (a b:E3):inner ℝ a b=a 0*b 0+a 1*b 1+a 2*b 2:=by
 simp only[Wz,Fin.sum_univ_three,RCLike.inner_apply,conj_trivial];ring
lemma inC3 (a b c:E3):inner ℝ (cr32 a b) c=vol3 a b c:=by
 simp only[inEC,cr3AZ,cr3AO,cr3AT,vol3];ring
lemma inC3L (a b:E3):inner ℝ (cr32 a b) a=0:=by
 simp only[inEC,cr3AZ,cr3AO,cr3AT];ring
lemma inC3R (a b:E3):inner ℝ (cr32 a b) b=0:=by
 simp only[inEC,cr3AZ,cr3AO,cr3AT];ring
lemma noC3S (a b:E3):‖cr32 a b‖^2=‖a‖^2*‖b‖^2-inner ℝ a b^2:=by
 rw[←ipSelf (cr32 a b),←ipSelf a,
  ←ipSelf b]
 simp only[inEC,cr3AZ,cr3AO,cr3AT];ring
lemma cr3S2 (a b:E3):cr32 b a=-cr32 a b:=by
 ext i;fin_cases i<;>simp [cr32]<;>ring
lemma inOCN (a b c:E3):0≤ inner ℝ (orC a b c) c:=by
 unfold orC
 split_ifs with h
 ·rw [inC3];exact h.le
 ·rw [cr3S2,inner_neg_left,inC3];linarith
lemma noC3 {a b:E3} (ha:‖a‖=1) (hb:‖b‖=1):
  ‖cr32 a b‖=√(1-inner ℝ a b^2):=by
 rw[←Xg (normNN (cr32 a b)),noC3S,ha,hb];ring_nf
lemma noOC {a b:E3} (ha:‖a‖=1) (hb:‖b‖=1) (c:E3):
  ‖orC a b c‖=√(1-inner ℝ a b^2):=by
 unfold orC
 split_ifs
 ·exact noC3 ha hb
 ·rw [cr3S2,norm_neg];exact noC3 ha hb
structure FaG (T:Finset (Finset ι)) (u:ι→ E3) (W:ι→ι→ℝ)
  (g:Finset ι→ E3):Prop where
 cont:∀τ∈T,∀τ'∈T,∀k∈τ,k∈τ'→ inner ℝ (u k) (g τ)=inner ℝ (u k) (g τ')
 jump:∀τ∈T,∀τ'∈T,τ≠τ'→∀i∈τ,∀j∈τ,i≠j→ i∈τ'→ j∈τ' →
  ∀b∈τ',b≠i→ b≠j→ g τ'-g τ=(-W i j)•orC (u i) (u j) (u b)
variable {S:Finset ι} {u:ι→ E3} {T:Finset (Finset ι)} {W:ι→ι→ℝ}
 {g:Finset ι→ E3}
def faF2 (T:Finset (Finset ι)) (u:ι→ E3) (g:Finset ι→ E3) (x:E3):ℝ:=
 if h:∃ρ∈T,x∈fC u ρ then inner ℝ (g h.choose) x else 0
lemma FaG.faFE (a4:SF S u T) (hg:FaG T u W g)
  {ρ:Finset ι} (hρ:ρ∈T) {x:E3} (hx:x∈fC u ρ):
  faF2 T u g x=inner ℝ (g ρ) x:=by
 have m2:∃ρ∈T,x∈fC u ρ:=⟨ρ,hρ,hx⟩
 unfold faF2
 rw[dif_pos m2]
 obtain ⟨hσ,hxσ⟩:=m2.choose_spec
 set σ:=m2.choose
 have hI:x∈fC u (σ∩ρ):=by rw [←a4.inter σ hσ ρ hρ];exact ⟨hxσ,hx⟩
 obtain ⟨c,-,hc⟩:=hI
 rw[hc,inner_sum,inner_sum]
 refine Qa rfl λ k hk↦ ?_
 rw[Q9] at hk
 rw[ipSmR,ipSmR,ipComm,hg.cont σ hσ ρ hρ k hk.1 hk.2,
  ipComm]
def FaG2 (S:Finset ι) (u:ι→ E3) (x:E3):Prop:=
 x≠0∧∀m∈S,∀s:ℝ,x≠s•u m
lemma SF.edOG (a4:SF S u T) {ρ ρ':Finset ι}
  (hρ:ρ∈T) (ed:ρ'∈T) {x:E3} (hx:FaG2 S u x) (y3:x∈fC u ρ)
  (mq:x∈fC u ρ'):∃i∈ρ∩ρ',∃j∈ρ∩ρ',i≠j:=by
 have hI:x∈fC u (ρ∩ρ'):=by rw [←a4.inter ρ hρ ρ' ed];exact ⟨y3,mq⟩
 obtain ⟨c,-,hc⟩:=hI
 by_contra b5
 push_neg at b5
 rcases (ρ∩ρ').eq_empty_or_nonempty with h0 | ⟨m,hm⟩
 ·rw [h0,W2] at hc;exact hx.1 hc
 ·have h1:ρ∩ρ'={m}:=Finset.eq_singleton_iff_unique_mem.2 ⟨hm,λ a ha↦ b5 a ha m hm⟩
  rw[h1,sum_singleton] at hc
  exact hx.2 m (a4.subset ρ hρ (Q9.1 hm).1) (c m) hc
lemma FaG.inLOE (a4:SF S u T) (hg:FaG T u W g)
  (b8:∀i∈S,∀j∈S,i≠j→ W i j≤0) {ρ ρ':Finset ι} (hρ:ρ∈T) (ed:ρ'∈T)
  {i j:ι} (hi:i∈ρ∩ρ') (hj:j∈ρ∩ρ') (a9:i≠j) {y:E3}
  (hy:y∈fC u ρ):inner ℝ (g ρ') y≤ inner ℝ (g ρ) y:=by
 by_cases hrr:ρ'=ρ
 ·rw [hrr]
 rw[Q9] at hi hj
 obtain ⟨c,f2,hc⟩:=hy
 rw[←XY,←ipSubL,hc,inner_sum]
 refine Qq λ m hm↦ ?_
 rw[ipSmR]
 refine Qd (f2 m hm) ?_
 by_cases z2:m=i
 ·subst z2
  rw[ipSubL,ipComm,hg.cont ρ hρ ρ' ed m hi.1 hi.2,ipComm,
   sub_self]
 by_cases pb:m=j
 ·subst pb
  rw[ipSubL,ipComm,hg.cont ρ hρ ρ' ed m hj.1 hj.2,ipComm,
   sub_self]
 rw[hg.jump ρ' ed ρ hρ hrr i hi.2 j hj.2 a9 hi.1 hj.1 m hm z2 pb,inner_smul_left]
 have hW:=b8 i (a4.subset ρ hρ hi.1) j (a4.subset ρ hρ hj.1) a9
 have:=inOCN (u i) (u j) (u m)
 simp only[RCLike.conj_to_real]
 nlinarith
lemma FaG.loM (a4:SF S u T) (hg:FaG T u W g)
  (b8:∀i∈S,∀j∈S,i≠j→ W i j≤0) {x:E3} (hx:FaG2 S u x):
  ∃r>0,∃F⊆T,∀y:E3,dist y x< r →
   (∀ρ∈F,inner ℝ (g ρ) y≤ faF2 T u g y)∧∃ρ∈F,faF2 T u g y=inner ℝ (g ρ) y:=by
 set F:=T.filter (λ ρ↦ x∈fC u ρ)
 have hU:IsOpen (⋂ ρ∈T.filter (λ ρ↦ x∉fC u ρ),(fC u ρ)ᶜ):=
  isOpen_biInter_finset λ ρ _↦ (isCFC u ρ).isOpen_compl
 have rp:x∈⋂ ρ∈T.filter (λ ρ↦ x∉fC u ρ),(fC u ρ)ᶜ:=by
  simp only[Set.mem_iInter,ZF]
  intro ρ hρ
  exact (mem_filter.1 hρ).2
 obtain ⟨r,hr,o9⟩:=Metric.isOpen_iff.1 hU x rp
 refine ⟨r,hr,F,QR _ _,λ y hy↦ ?_⟩
 obtain ⟨ρ,hρ,cx⟩:=a4.complete y
 have yy:ρ∈F:=by
  rw[mem_filter]
  refine ⟨hρ,by_contra λ y3↦ ?_⟩
  have:=o9 (QM.2 hy)
  simp only[Set.mem_iInter,ZF] at this
  exact this ρ (mem_filter.2 ⟨hρ,y3⟩) cx
 have hH:=hg.faFE a4 hρ cx
 refine ⟨λ ρ' ed↦ ?_,ρ,yy,hH⟩
 rw[hH]
 obtain ⟨qt,mq⟩:=mem_filter.1 ed
 obtain ⟨i,hi,j,hj,a9⟩:=
  a4.edOG hρ qt hx (mem_filter.1 yy).2 mq
 exact hg.inLOE a4 b8 hρ qt hi hj a9 cx
lemma FaG.loC (a4:SF S u T) (hg:FaG T u W g)
  (b8:∀i∈S,∀j∈S,i≠j→ W i j≤0) {x:E3} (hx:FaG2 S u x):
  ∃r>0,ConvexOn ℝ (Metric.ball x r) (faF2 T u g):=by
 obtain ⟨r,hr,F,-,hF⟩:=hg.loM a4 b8 hx
 refine ⟨r,hr,Xr x r,λ y hy z hz a b ha hb a6↦ ?_⟩
 have eh:a•y+b•z∈Metric.ball x r:=Xr x r hy hz ha hb a6
 obtain ⟨ρ,hρ,e7⟩:=(hF _ (QM.1 eh)).2
 rw[e7,ipAddR,ipSmR,ipSmR]
 have h1:=(hF y (QM.1 hy)).1 ρ hρ
 have h2:=(hF z (QM.1 hz)).1 ρ hρ
 simp only[smul_eq_mul]
 nlinarith
lemma noOLC {φ:ℝ→ℝ}
  (cn:∀t∈Set.Ioo (0:ℝ) 1,∃ε>0,ConvexOn ℝ (Set.Ioo (t-ε) (t+ε)) φ)
  {δ:ℝ} (hδ:0<δ) (k6:∀t∈Set.Ioo (0:ℝ) δ,φ t=0):
  ∀t∈Set.Ioo (0:ℝ) 1,0≤φ t:=by
 have t0:ContinuousOn φ (Set.Ioo 0 1):=by
  intro t ht
  obtain ⟨ε,hε,hc⟩:=cn t ht
  have h1:=hc.continuousOn_interior
  rw[interior_Ioo] at h1
  exact ((h1 t ⟨by linarith,by linarith⟩).continuousAt
   (Ioo_mem_nhds (by linarith) (by linarith))).continuousWithinAt
 intro t1 d7
 by_contra b8
 push_neg at b8
 obtain ⟨b08,e63⟩:=d7
 set m:=min δ t1 with hm
 have z5:0< m:=Z6 hδ b08
 have hmδ:m≤δ:=QA _ _
 have hmt:m≤ t1:=Qz _ _
 set a:=m/3 with ha
 set b:=2*m/3 with hb
 have hat:a< t1:=by linarith
 set ψ:ℝ→ℝ:=fun t=>φ t-φ t1*(t-a)/(t1-a) with hψ
 have b7:Set.Icc a t1⊆Set.Ioo 0 1:=fun t ht=>⟨by linarith [ht.1],by linarith [ht.2]⟩
 have ys:ContinuousOn ψ (Set.Icc a t1):=by
  refine ((t0.mono b7).sub ?_)
  exact (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).div continuousOn_const
   λ _ _↦ by linarith
 have hψa:ψ a=0:=by
  simp only[hψ,sub_self,mul_zero,zero_div,sub_zero]
  exact k6 a ⟨by positivity,by linarith⟩
 have hψt:ψ t1=0:=by
  simp only[hψ]
  rw[X4,div_self (by linarith),mul_one,sub_self]
 have hψb:0<ψ b:=by
  simp only[hψ]
  rw[k6 b ⟨by positivity,by linarith⟩,zero_sub,Xu]
  apply QX _ (by linarith)
  exact Zp b8 (by linarith)
 obtain ⟨c,hc,nl⟩:=isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hat.le) ys
 set M:=ψ c
 have hbI:b∈Set.Icc a t1:=⟨by linarith,by linarith⟩
 have hM1:0< M:=Qt hψb (nl hbI)
 set A:=Set.Icc a t1∩ψ ⁻¹' {M} with hA
 have hAc:IsClosed A:=ys.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
 have qk:A.Nonempty:=⟨c,hc,rfl⟩
 have hA4:BddBelow A:=⟨a,λ t ht↦ ht.1.1⟩
 set m0:=sInf A
 have iv:m0∈A:=hAc.csInf_mem qk hA4
 have ut:ψ m0=M:=iv.2
 have e68:a< m0:=by
  rcases QU iv.1.1 with h | h
  ·rw [←h,hψa] at ut;linarith
  ·exact h
 have e67:m0< t1:=by
  rcases QU iv.1.2 with h | h
  ·rw [h,hψt] at ut;linarith
  ·exact h
 obtain ⟨ε,hε,ay⟩:=cn m0 (b7 iv.1)
 set η:=min ε (min (m0-a) (t1-m0))/2 with hη
 have nz:0<η:=by
  have:0< min ε (min (m0-a) (t1-m0)):=Z6 hε (Z6 (by linarith) (by linarith))
  linarith
 have hηε:η<ε:=by
  have:=QA ε (min (m0-a) (t1-m0));linarith
 have hηa:η< m0-a:=by
  have:=Qz ε (min (m0-a) (t1-m0))
  have:=QA (m0-a) (t1-m0);linarith
 have hηt:η< t1-m0:=by
  have:=Qz ε (min (m0-a) (t1-m0))
  have:=Qz (m0-a) (t1-m0);linarith
 have wh:=ay.2 (show m0-η∈Set.Ioo (m0-ε) (m0+ε) from
  ⟨by linarith,by linarith⟩) (show m0+η∈Set.Ioo (m0-ε) (m0+ε) from
  ⟨by linarith,by linarith⟩) (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num)
  (show (1/2:ℝ)+1/2=1 by norm_num)
 simp only[smul_eq_mul] at wh
 have hm7:1/2*(m0-η)+1/2*(m0+η)=m0:=by ring
 rw[hm7] at wh
 have hl:ψ (m0-η)≤ M:=nl ⟨by linarith,by linarith⟩
 have hr:ψ (m0+η)≤ M:=nl ⟨by linarith,by linarith⟩
 have u5:ψ m0≤1/2*ψ (m0-η)+1/2*ψ (m0+η):=by
  simp only[hψ]
  have:φ t1*(m0-a)/(t1-a)=1/2*(φ t1*(m0-η-a)/(t1-a)) +
    1/2*(φ t1*(m0+η-a)/(t1-a)):=by
   field_simp;ring
  linarith
 have b9:ψ (m0-η)=M:=by linarith
 have e5:m0-η∈A:=⟨⟨by linarith,by linarith⟩,b9⟩
 have:=csInf_le hA4 e5
 linarith
lemma exNT (a b:E3):
  ∃n:E3,n≠0∧inner ℝ a n=0∧inner ℝ b n=0:=by
 set K:Submodule ℝ E3:=Submodule.span ℝ {a,b}
 have h1:Module.finrank ℝ K≤2:=by
  have:=finrank_span_le_card (R:=ℝ) ({a,b}:Set E3)
  have h2:({a,b}:Set E3).toFinset.card≤2:=by
   rw[Set.toFinset_insert,Set.toFinset_singleton];exact ZD
  exact this.trans h2
 have h3:=Submodule.finrank_add_finrank_orthogonal K
 rw[finrank_euclideanSpace,Fintype.card_fin] at h3
 have a5:Kᗮ≠⊥:=by
  intro h;rw [h,finrank_bot] at h3;omega
 obtain ⟨n,hn,g8⟩:=Za a5
 refine ⟨n,g8,?_,?_⟩
 ·exact Qx (Zr (by simp)) hn
 ·exact Qx (Zr (by simp)) hn
open Polynomial in
lemma exGS (a4:SF S u T) {τ:Finset ι} (hτ:τ∈T)
  {k:ι} (hk:k∈S):
  ∃x₀∈fC u τ,(∀ρ∈T,x₀∈fC u ρ→ρ=τ) ∧
   ∀t:ℝ,t<1→ FaG2 S u (x₀+t•(u k-x₀)):=by
 classical
 obtain ⟨a,b,c,a6,j3,f6,rfl⟩:=Zb.1 (a4.card _ hτ)
 have z6:=a4.inT a6 j3 f6 hτ
 choose n g8 hnk hnm using λ m:ι↦ exNT (u k) (u m)
 set P:ι→ℝ[X]:=fun m=> C (inner ℝ (n m) (u a))+C (inner ℝ (n m) (u b))*X +
  C (inner ℝ (n m) (u c))*X^2 with hP
 have hP6:∀m s,(P m).eval s=inner ℝ (n m) (u a)+inner ℝ (n m) (u b)*s +
   inner ℝ (n m) (u c)*s^2:=by
  intro m s;simp [hP]
 have hP9:∀m,P m≠0:=by
  intro m h
  have h0:=congrArg (λ p↦ Polynomial.coeff p 0) h
  have h1:=congrArg (λ p↦ Polynomial.coeff p 1) h
  have h2:=congrArg (λ p↦ Polynomial.coeff p 2) h
  simp[hP,Polynomial.coeff_X,Polynomial.coeff_C] at h0 h1 h2
  apply g8 m
  exact eqZOI2 z6 (by rw [ipComm];exact h0)
   (by rw [ipComm];exact h1) (by rw [ipComm];exact h2)
 have hf9:(⋃ m∈S,{s:ℝ | (P m).IsRoot s}).Finite:=
  Set.Finite.biUnion S.finite_toSet λ m _↦ Polynomial.finite_setOf_isRoot (hP9 m)
 obtain ⟨s,k0,hsP⟩:=((Set.Ioi_infinite (0:ℝ)).diff hf9).nonempty
 simp only[Set.mem_Ioi] at k0
 simp only[Set.mem_iUnion,Set.mem_setOf_eq,Polynomial.IsRoot.def,XZ] at hsP
 have hPs:∀m∈S,inner ℝ (n m) (u a)+inner ℝ (n m) (u b)*s +
   inner ℝ (n m) (u c)*s^2≠0:=fun m hm=>by rw [←hP6];exact hsP m hm
 have ha:a∈({a,b,c}:Finset ι):=by simp
 have hb:b∈({a,b,c}:Finset ι):=by simp
 have hc:c∈({a,b,c}:Finset ι):=by simp
 set w:ι→ℝ:=fun m=>((if m=a then 1 else 0)+(if m=b then s else 0)) +
  if m=c then s^2 else 0 with hw
 set x₀:E3:=u a+s•u b+s^2•u c with hx₀
 have c6:∑m∈({a,b,c}:Finset ι),w m•u m=x₀:=by
  simp only[hw,add_smul,sum_add_distrib]
  rw[suSS u ha,suSS u hb,suSS u hc,one_smul]
 refine ⟨x₀,⟨w,λ m _↦ by simp only [hw];split_ifs<;>positivity,c6.symm⟩,?_,?_⟩
 ·intro ρ hρ y3
  have hI:x₀∈fC u ({a,b,c}∩ρ):=by
   rw[←a4.inter _ hτ ρ hρ]
   exact ⟨⟨w,λ m _↦ by simp only [hw];split_ifs<;>positivity,c6.symm⟩,y3⟩
  obtain ⟨d,-,hd⟩:=hI
  have b7:({a,b,c}:Finset ι)∩ρ⊆{a,b,c}:=Q7
  have key:=a4.coEZ hτ (λ m↦ (if m∈({a,b,c}:Finset ι)∩ρ then d m else 0)-w m)
   (by simp only [sub_smul,sum_sub_distrib];rw [suES u b7,←hd,c6,sub_self])
  have b18:({a,b,c}:Finset ι)⊆ρ:=by
   intro m hm
   by_contra uk
   have:=key m hm
   have e8:m∉({a,b,c}:Finset ι)∩ρ:=fun h=>uk (Q9.1 h).2
   simp only[e8,if_false,zero_sub,neg_eq_zero,hw] at this
   simp only[Finset.mem_insert,Finset.mem_singleton] at hm
   rcases hm with rfl | rfl | rfl
   ·simp [a6,j3] at this
   ·simp [a6.symm,f6] at this;exact k0.ne' this
   ·simp [j3.symm,f6.symm] at this;exact k0.ne' this
  exact (QV b18 (by rw [a4.card _ hτ,a4.card _ hρ])).symm
 ·intro t ht
  have e7:∀m∈S,inner ℝ (n m) (x₀+t•(u k-x₀))≠0:=by
   intro m hm
   have e:inner ℝ (n m) (x₀+t•(u k-x₀))=(1-t)*(inner ℝ (n m) (u a) +
     inner ℝ (n m) (u b)*s+inner ℝ (n m) (u c)*s^2):=by
    have dl:inner ℝ (n m) (u k)=0:=by rw [ipComm];exact hnk m
    simp only[hx₀,ipAddR,ipSmR,ipSubR,dl]
    ring
   rw[e]
   exact Qg (by linarith) (hPs m hm)
  refine ⟨λ h0↦ e7 k hk (by rw [h0,inner_zero_right]),λ m hm r hr↦ e7 m hm ?_⟩
  rw[hr,ipSmR,ipComm,hnm m,mul_zero]
lemma SF.exBC (a4:SF S u T) (x:E3):
  ∃r>0,∀y:E3,dist y x< r →
   ∃ρ∈T,x∈fC u ρ∧y∈fC u ρ:=by
 have hU:IsOpen (⋂ ρ∈T.filter (λ ρ↦ x∉fC u ρ),(fC u ρ)ᶜ):=
  isOpen_biInter_finset λ ρ _↦ (isCFC u ρ).isOpen_compl
 have rp:x∈⋂ ρ∈T.filter (λ ρ↦ x∉fC u ρ),(fC u ρ)ᶜ:=by
  simp only[Set.mem_iInter,ZF]
  intro ρ hρ
  exact (mem_filter.1 hρ).2
 obtain ⟨r,hr,o9⟩:=Metric.isOpen_iff.1 hU x rp
 refine ⟨r,hr,λ y hy↦ ?_⟩
 obtain ⟨ρ,hρ,cx⟩:=a4.complete y
 refine ⟨ρ,hρ,by_contra λ y3↦ ?_,cx⟩
 have:=o9 (QM.2 hy)
 simp only[Set.mem_iInter,ZF] at this
 exact this ρ (mem_filter.2 ⟨hρ,y3⟩) cx
lemma raMFC {τ:Finset ι} {k:ι} (hk:k∈τ):u k∈fC u τ:=
 ⟨λ m↦ if m=k then 1 else 0,λ m _↦ by dsimp only;split_ifs<;>norm_num,
  (suIS u hk).symm⟩
lemma FaG.neR (a4:SF S u T) (hg:FaG T u W g)
  {k:ι} (hk:∃σ∈T,k∈σ):
  ∃r>0,∀y:E3,dist y (u k)< r→∃ρ∈T,k∈ρ∧faF2 T u g y=inner ℝ (g ρ) y:=by
 obtain ⟨r,hr,o9⟩:=a4.exBC (u k)
 refine ⟨r,hr,λ y hy↦ ?_⟩
 obtain ⟨ρ,hρ,uy,cx⟩:=o9 y hy
 refine ⟨ρ,hρ,by_contra λ h↦ a4.raNMF hk hρ subset_rfl h uy,
  hg.faFE a4 hρ cx⟩
theorem FaG.inL (a4:SF S u T) (hg:FaG T u W g)
  (b8:∀i∈S,∀j∈S,i≠j→ W i j≤0) {τ:Finset ι} (hτ:τ∈T) {k:ι} (hk:k∈S)
  (di:∃σ∈T,k∈σ):
  inner ℝ (g τ) (u k)≤ faF2 T u g (u k):=by
 obtain ⟨x₀,e61,qm,m1⟩:=exGS a4 hτ hk
 set v:E3:=u k-x₀ with hv
 set x:ℝ→ E3:=fun t=>x₀+t•v with hx
 set φ:ℝ→ℝ:=fun t=>faF2 T u g (x t)-inner ℝ (g τ) (x t) with hφ
 have aw:∀t t':ℝ,dist (x t') (x t)=|t'-t| *‖v‖:=by
  intro t t'
  rw[distN]
  have:x t'-x t=(t'-t)•v:=by simp only [hx,sub_smul];abel
  rw[this,norm_smul,Real.norm_eq_abs]
 have hx4:∀t1 t2 a b:ℝ,a+b=1→ x (a*t1+b*t2)=a•x t1+b•x t2:=by
  intro t1 t2 a b a6
  simp only[hx,smul_add,smul_smul,add_smul]
  rw[←ZA,add_add_add_comm,←add_smul,a6,one_smul]
  abel
 have cn:∀t∈Set.Ioo (0:ℝ) 1,∃ε>0,ConvexOn ℝ (Set.Ioo (t-ε) (t+ε)) φ:=by
  intro t ht
  obtain ⟨r,hr,ay⟩:=hg.loC a4 b8 (m1 t ht.2)
  refine ⟨r/(‖v‖+1),by positivity,convex_Ioo _ _,λ t1 d7 t2 o5 a b ha hb a6↦ ?_⟩
  have o9:∀t'∈Set.Ioo (t-r/(‖v‖+1)) (t+r/(‖v‖+1)),x t'∈Metric.ball (x t) r:=by
   intro t' q9
   rw[QM,aw]
   have h1:|t'-t|< r/(‖v‖+1):=abs_sub_lt_iff.2 ⟨by linarith [q9.2],by linarith [q9.1]⟩
   have h2:|t'-t| *‖v‖≤ |t'-t| *(‖v‖+1):=
    mulLeL (by linarith) (Qj _)
   have h3:|t'-t| *(‖v‖+1)< r:=by
    rwa [lt_div_iff₀ (by positivity)] at h1
   linarith
  have hc:=ay.2 (o9 t1 d7) (o9 t2 o5) ha hb a6
  simp only[smul_eq_mul] at hc ⊢
  simp only[hφ]
  rw[hx4 t1 t2 a b a6]
  rw[ipAddR,ipSmR,ipSmR]
  nlinarith
 have k6:∃δ>0,∀t∈Set.Ioo (0:ℝ) δ,φ t=0:=by
  obtain ⟨r,hr,o9⟩:=a4.exBC x₀
  refine ⟨r/(‖v‖+1),by positivity,λ t ht↦ ?_⟩
  have hd:dist (x t) (x 0)< r:=by
   rw[aw,sub_zero,ZB ht.1]
   have h3:t*(‖v‖+1)< r:=by rw [←lt_div_iff₀ (by positivity)];exact ht.2
   nlinarith[normNN v]
  have g2:x 0=x₀:=by simp [hx]
  rw[g2] at hd
  obtain ⟨ρ,hρ,a90,y3⟩:=o9 (x t) hd
  rw[qm ρ hρ a90] at y3
  simp only[hφ]
  rw[hg.faFE a4 hτ y3,sub_self]
 obtain ⟨δ,hδ,hz⟩:=k6
 have bq:=noOLC cn hδ hz
 obtain ⟨r,hr,kc⟩:=hg.neR a4 di
 by_contra b5
 push_neg at b5
 set D:=faF2 T u g (u k)-inner ℝ (g τ) (u k) with hD
 have hD4:D<0:=by linarith
 set C:=∑ρ∈T,|inner ℝ (g ρ-g τ) v| with hC
 have hC0:0≤ C:=Qq λ ρ _↦ Qj _
 set η:=min (1/2) (min (r/(‖v‖+1)) (-D/(C+1)))/2 with hη
 have z5:0< min (1/2:ℝ) (min (r/(‖v‖+1)) (-D/(C+1))):=
  Z6 (by norm_num) (Z6 (by positivity) (Q8 (by linarith) (by linarith)))
 have nz:0<η:=by linarith
 have hη1:η<1/2:=by
  have:=QA (1/2:ℝ) (min (r/(‖v‖+1)) (-D/(C+1)));linarith
 have hηr:η< r/(‖v‖+1):=by
  have:=Qz (1/2:ℝ) (min (r/(‖v‖+1)) (-D/(C+1)))
  have:=QA (r/(‖v‖+1)) (-D/(C+1));linarith
 have hηD:η< -D/(C+1):=by
  have:=Qz (1/2:ℝ) (min (r/(‖v‖+1)) (-D/(C+1)))
  have:=Qz (r/(‖v‖+1)) (-D/(C+1));linarith
 have y4:x (1-η)=u k-η•v:=by
  simp only[hx,hv,sub_smul,one_smul];abel
 have hd:dist (x (1-η)) (u k)< r:=by
  rw[y4,distN,sub_sub_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,
   ZB nz]
  have h3:η*(‖v‖+1)< r:=by rw [←lt_div_iff₀ (by positivity)];exact hηr
  nlinarith[normNN v]
 obtain ⟨ρ,hρ,uy,e7⟩:=kc _ hd
 have hφt:=bq (1-η) ⟨by linarith,by linarith⟩
 have hHk:faF2 T u g (u k)=inner ℝ (g ρ) (u k):=hg.faFE a4 hρ (raMFC uy)
 have he9:φ (1-η)=D-η*inner ℝ (g ρ-g τ) v:=by
  simp only[hφ,hD]
  rw[e7,hHk,y4,ipSubR,ipSubR,ipSmR,ipSmR,
   ipSubL]
  ring
 have d6:|inner ℝ (g ρ-g τ) v| ≤ C:=
  QB (f:=fun ρ=>|inner ℝ (g ρ-g τ) v|) (λ _ _↦ Qj _) hρ
 have h1:η*(C+1)< -D:=by rw [←lt_div_iff₀ (by linarith)];exact hηD
 have h2:-(η*inner ℝ (g ρ-g τ) v)≤η*C:=by
  have:=Zh (inner ℝ (g ρ-g τ) v)
  nlinarith
 rw[he9] at hφt
 nlinarith
theorem FaG.faS (a4:SF S u T) (hg:FaG T u W g)
  (hu:∀i∈S,‖u i‖=1) (e9:∀i∈S,∃τ∈T,i∈τ)
  (b8:∀i∈S,∀j∈S,i≠j→ W i j≤0):
  ∃h:ι→ℝ,FaS S u T W g h:=by
 refine ⟨λ k↦ if hk:∃σ∈T,k∈σ then inner ℝ (u k) (g hk.choose) else 0,?_,?_,?_⟩
 ·intro τ hτ k hk
  have m2:∃σ∈T,k∈σ:=⟨τ,hτ,hk⟩
  simp only[dif_pos m2]
  exact hg.cont τ hτ _ m2.choose_spec.1 k hk m2.choose_spec.2
 ·intro τ hτ k hk
  have m2:∃σ∈T,k∈σ:=e9 k hk
  simp only[dif_pos m2]
  have h1:=hg.inL a4 b8 hτ hk m2
  rw[hg.faFE a4 m2.choose_spec.1 (raMFC m2.choose_spec.2)] at h1
  rw[ipComm (u k),ipComm (u k)] at h1
  exact h1
 ·intro τ hτ τ' d5 a5 i hi j hj a9 k9 g0
  have m8:((τ'.erase i).erase j).card=1:=by
   rw[QT (QW.2 ⟨Ne.symm a9,g0⟩),
    QT k9,a4.card τ' d5]
  obtain ⟨b,hb⟩:=Wi.1 m8
  have hb7:b∈(τ'.erase i).erase j:=by rw [hb];exact QL b
  simp only[QW] at hb7
  obtain ⟨n3,n4,ba⟩:=hb7
  have f0:=a4.subset τ hτ hi
  have e6:=a4.subset τ hτ hj
  rw[norm_sub_rev,hg.jump τ hτ τ' d5 a5 i hi j hj a9 k9 g0 b ba n4 n3,norm_smul,
   noOC (hu i f0) (hu j e6),Real.norm_eq_abs,
   ZW (by linarith [b8 i f0 j e6 a9])]
end
end FanConvexity
section FanCrossing
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
lemma vo3CL (p q:ℝ) (x y b c:E3):
  vol3 (p•x+q•y) b c=p*vol3 x b c+q*vol3 y b c:=by
 simp only[vol3,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul];ring
lemma vo3CM (p q:ℝ) (a x y c:E3):
  vol3 a (p•x+q•y) c=p*vol3 a x c+q*vol3 a y c:=by
 simp only[vol3,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul];ring
lemma vo3CR (p q:ℝ) (a b x y:E3):
  vol3 a b (p•x+q•y)=p*vol3 a b x+q*vol3 a b y:=by
 simp only[vol3,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul];ring
lemma cr3 (a b c z:E3):
  vol3 a b c•z=vol3 z b c•a+vol3 a z c•b+vol3 a b z•c:=by
 ext k;fin_cases k<;>simp [vol3]<;>ring
lemma vo3EI (a b z:E3):vol3 a b z=inner ℝ (cr32 a b) z:=
 (inC3 a b z).symm
lemma vo3CS (a b:E3):vol3 a b (cr32 a b)=‖cr32 a b‖^2:=by
 rw[vo3EI,ipSelf]
lemma vo3TF (a b c x y:E3):
  vol3 x b c*vol3 a y c-vol3 y b c*vol3 a x c=vol3 a b c*vol3 x y c:=by
 unfold vol3;ring
lemma vo3TF2 (a b c x y:E3):
  vol3 a x c*vol3 a b y-vol3 a y c*vol3 a b x=vol3 a b c*vol3 x y a:=by
 unfold vol3;ring
lemma vo3TF3 (a b c x y:E3):
  vol3 a b x*vol3 y b c-vol3 a b y*vol3 x b c=vol3 a b c*vol3 x y b:=by
 unfold vol3;ring
lemma vo3WF (a b c z:E3):
  vol3 a b c*vol3 z b (cr32 a b) =
   vol3 z b c*vol3 a b (cr32 a b)+vol3 a b z*vol3 c b (cr32 a b):=by
 simp only[vol3,cr3AZ,cr3AO,cr3AT];ring
lemma vo3WS (a b c z:E3):
  vol3 a b c*vol3 a z (cr32 a b) =
   vol3 a z c*vol3 a b (cr32 a b)+vol3 a b z*vol3 a c (cr32 a b):=by
 simp only[vol3,cr3AZ,cr3AO,cr3AT];ring
def stC (C0 C1 A0 A1 B0 B1:ℝ):ℝ:=
 if C0<0∧0< C1∧0< C1*A0-C0*A1∧0< C1*B0-C0*B1 then 1
 else if C1<0∧0< C0∧0< C0*A1-C1*A0∧0< C0*B1-C1*B0 then -1 else 0
set_option maxHeartbeats 4000000 in
theorem stIE {A0 A1 B0 B1 C0 C1:ℝ} (g6:A0≠0) (ii:A1≠0) (h9:B0≠0)
  (hB1:B1≠0) (hC0:C0≠0) (hC1:C1≠0) (h1:A0*B1-A1*B0≠0)
  (h2:B0*C1-B1*C0≠0) (h3:C0*A1-C1*A0≠0):
  ((if 0< A1∧0< B1∧0< C1 then 1 else 0) -
    (if 0< A0∧0< B0∧0< C0 then 1 else 0):ℝ) =
   stC A0 A1 B0 B1 C0 C1+stC B0 B1 C0 C1 A0 A1 +
    stC C0 C1 A0 A1 B0 B1:=by
 have e1:A1*(B0*C1-B1*C0)+B1*(C0*A1-C1*A0) +
   C1*(A0*B1-A1*B0)=0:=by ring
 have e0:A0*(B0*C1-B1*C0)+B0*(C0*A1-C1*A0) +
   C0*(A0*B1-A1*B0)=0:=by ring
 unfold stC
 have r1:A1*B0-A0*B1=-(A0*B1-A1*B0):=by ring
 have r2:A1*C0-A0*C1=(C0*A1-C1*A0):=by ring
 have r3:B1*C0-B0*C1=-(B0*C1-B1*C0):=by ring
 have r4:B1*A0-B0*A1=(A0*B1-A1*B0):=by ring
 have r5:C1*A0-C0*A1=-(C0*A1-C1*A0):=by ring
 have r6:C1*B0-C0*B1=(B0*C1-B1*C0):=by ring
 have s1:A0*C1-A1*C0=-(C0*A1-C1*A0):=by ring
 have s3:B0*A1-B1*A0=-(A0*B1-A1*B0):=by ring
 have s5:C0*B1-C1*B0=-(B0*C1-B1*C0):=by ring
 rw[r1,r2,r3,r4,r5,r6,s1,s3,s5]
 generalize A0*B1-A1*B0=p at *
 generalize B0*C1-B1*C0=q at *
 generalize C0*A1-C1*A0=r at *
 rcases g6.lt_or_gt with a0 | a0<;>rcases ii.lt_or_gt with a1 | a1 <;>
 rcases h9.lt_or_gt with b0 | b0<;>rcases hB1.lt_or_gt with b1 | b1 <;>
 rcases hC0.lt_or_gt with c0 | c0<;>rcases hC1.lt_or_gt with c1 | c1 <;>
 rcases h1.lt_or_gt with d1 | d1<;>rcases h2.lt_or_gt with d2 | d2 <;>
 rcases h3.lt_or_gt with d3 | d3 <;>
 simp[a0,a1,b0,b1,c0,c1,d1,d2,d3,a0.not_gt,a1.not_gt,b0.not_gt,b1.not_gt,
  c0.not_gt,c1.not_gt,d1.not_gt,d2.not_gt,d3.not_gt]<;>nlinarith
def weC (a b x y:E3):ℝ:=
 if vol3 a b x<0∧0< vol3 a b y ∧
   0< vol3 (vol3 a b y•x-vol3 a b x•y) b (cr32 a b) ∧
   0< vol3 a (vol3 a b y•x-vol3 a b x•y) (cr32 a b) then 1
 else if vol3 a b y<0∧0< vol3 a b x ∧
   vol3 (vol3 a b y•x-vol3 a b x•y) b (cr32 a b)<0 ∧
   vol3 a (vol3 a b y•x-vol3 a b x•y) (cr32 a b)<0 then -1 else 0
def sgnR (D:ℝ):ℝ:=if 0< D then 1 else -1
lemma sgRMS (D:ℝ):sgnR D*sgnR D=1:=by
 unfold sgnR;split_ifs<;>norm_num
def inC32 (a b c z:E3):Prop:=
 0< vol3 a b c*vol3 z b c∧0< vol3 a b c*vol3 a z c∧0< vol3 a b c*vol3 a b z
lemma ifOPM {D X:ℝ} (hD:0< D):(0< D*X↔0< X)∧(D*X<0↔X<0):=
 ⟨⟨λ h↦ QZ h hD.le,λ h↦ mulPos hD h⟩,
  ⟨λ h↦ by nlinarith,λ h↦ Zo hD h⟩⟩
lemma ifONM {D X:ℝ} (hD:D<0):(0< D*X↔X<0)∧(D*X<0↔0< X):=
 ⟨⟨λ h↦ by nlinarith,λ h↦ mul_pos_of_neg_of_neg hD h⟩,
  ⟨λ h↦ by nlinarith,λ h↦ Zp hD h⟩⟩
lemma itTC {P1 P2 Q1 Q2:Prop} [Decidable P1] [Decidable P2] [Decidable Q1]
  [Decidable Q2] (h1:P1↔Q1) (h2:P2↔Q2):
  (if P1 then (1:ℝ) else if P2 then -1 else 0)=if Q1 then 1 else if Q2 then -1 else 0:=by
 by_cases a:P1
 ·rw [Q5 a,Q5 (h1.1 a)]
 ·rw [Qw a,Qw (λ b↦ a (h1.2 b))]
  by_cases c:P2
  ·rw [Q5 c,Q5 (h2.1 c)]
  ·rw [Qw c,Qw (λ b↦ c (h2.2 b))]
lemma itTN {P1 P2 Q1 Q2:Prop} [Decidable P1] [Decidable P2] [Decidable Q1]
  [Decidable Q2] (h1:P1↔Q2) (h2:P2↔Q1) (m2:¬(Q1∧Q2)):
  (if P1 then (1:ℝ) else if P2 then -1 else 0) =
   -1*if Q1 then 1 else if Q2 then -1 else 0:=by
 by_cases a:Q1
 ·have:¬Q2:=fun b=>m2 ⟨a,b⟩
  rw[Qw (λ b↦ this (h1.1 b)),Q5 (h2.2 a),Q5 a];ring
 ·rw [Qw a]
  by_cases c:Q2
  ·rw [Q5 (h1.2 c),Q5 c];ring
  ·rw [Qw (λ b↦ c (h1.1 b)),Qw (λ b↦ a (h2.1 b)),Qw c];ring
lemma weSA {D M p q Z1 Z2 X Y:ℝ} (hD:D≠0) (hM:0< M)
  (af:D*Z1=M*X) (dt:D*Z2=M*Y):
  (if p<0∧0< q∧0< Z1∧0< Z2 then (1:ℝ)
   else if q<0∧0< p∧Z1<0∧Z2<0 then -1 else 0) =
  sgnR D*(if D*p<0∧0< D*q∧0< D^2*X∧0< D^2*Y then 1
   else if D*q<0∧0< D*p∧0< D^2*(-X)∧0< D^2*(-Y) then -1 else 0):=by
 have s8:0< D^2:=by positivity
 have jX:=ifOPM s8 (X:=X)
 have jX':=ifOPM s8 (X:=-X)
 have jY:=ifOPM s8 (X:=Y)
 have jY':=ifOPM s8 (X:=-Y)
 rw[Xu] at jX' jY'
 have kX:=ifOPM hM (X:=X)
 have kY:=ifOPM hM (X:=Y)
 rcases hD.lt_or_gt with b8 | b6
 ·have hs:sgnR D=-1:=by unfold sgnR;rw [if_neg (by linarith)]
  rw[hs]
  have i1:=ifONM b8 (X:=p)
  have i2:=ifONM b8 (X:=q)
  have iZ1:(0< Z1↔X<0)∧(Z1<0↔0< X):=by
   have:=ifONM b8 (X:=Z1)
   rw[af,kX.1,kX.2] at this
   exact ⟨this.2.symm,this.1.symm⟩
  have iZ2:(0< Z2↔Y<0)∧(Z2<0↔0< Y):=by
   have:=ifONM b8 (X:=Z2)
   rw[dt,kY.1,kY.2] at this
   exact ⟨this.2.symm,this.1.symm⟩
  refine itTN ?_ ?_ ?_
  ·simp only [i1.1,i2.2,iZ1.1,iZ2.1,jX'.1,jY'.1]
   exact ⟨λ ⟨a,b,c,d⟩↦ ⟨b,a,c,d⟩,λ ⟨a,b,c,d⟩↦ ⟨b,a,c,d⟩⟩
  ·simp only [i1.2,i2.1,iZ1.2,iZ2.2,jX.1,jY.1]
   exact ⟨λ ⟨a,b,c,d⟩↦ ⟨b,a,c,d⟩,λ ⟨a,b,c,d⟩↦ ⟨b,a,c,d⟩⟩
  ·rintro ⟨⟨h1,-⟩,⟨-,h2,-⟩⟩;linarith
 ·have hs:sgnR D=1:=by unfold sgnR;rw [if_pos b6]
  rw[hs,one_mul]
  have i1:=ifOPM b6 (X:=p)
  have i2:=ifOPM b6 (X:=q)
  have iZ1:(0< Z1↔0< X)∧(Z1<0↔X<0):=by
   have:=ifOPM b6 (X:=Z1)
   rw[af,kX.1,kX.2] at this
   exact ⟨this.1.symm,this.2.symm⟩
  have iZ2:(0< Z2↔0< Y)∧(Z2<0↔Y<0):=by
   have:=ifOPM b6 (X:=Z2)
   rw[dt,kY.1,kY.2] at this
   exact ⟨this.1.symm,this.2.symm⟩
  refine itTC ?_ ?_
  ·simp only [i1.2,i2.1,iZ1.1,iZ2.1,jX.1,jY.1]
  ·simp only [i1.1,i2.2,iZ1.2,iZ2.2,jX'.1,jY'.1]
lemma cr3NZ {a b c:E3} (hD:vol3 a b c≠0):cr32 a b≠0:=by
 intro h;apply hD;rw [vo3EI,h,inner_zero_left]
lemma vo3CP {a b:E3} (h:cr32 a b≠0):0< vol3 a b (cr32 a b):=by
 rw[vo3CS];positivity
theorem weCES {a b c:E3} (hD:vol3 a b c≠0) (x y:E3):
  weC a b x y=sgnR (vol3 a b c) *
   stC (vol3 a b c*vol3 a b x) (vol3 a b c*vol3 a b y)
    (vol3 a b c*vol3 x b c) (vol3 a b c*vol3 y b c)
    (vol3 a b c*vol3 a x c) (vol3 a b c*vol3 a y c):=by
 have j9:vol3 a b y•x-vol3 a b x•y=vol3 a b y•x+(-vol3 a b x)•y:=by
  rw[neg_smul,Xw]
 have qh:vol3 a b (vol3 a b y•x-vol3 a b x•y)=0:=by
  rw[j9,vo3CR];ring
 have af:vol3 a b c*vol3 (vol3 a b y•x-vol3 a b x•y) b (cr32 a b) =
   vol3 a b (cr32 a b)*(vol3 a b y*vol3 x b c-vol3 a b x*vol3 y b c):=by
  rw[vo3WF,qh,j9,vo3CL];ring
 have dt:vol3 a b c*vol3 a (vol3 a b y•x-vol3 a b x•y) (cr32 a b) =
   vol3 a b (cr32 a b)*(vol3 a b y*vol3 a x c-vol3 a b x*vol3 a y c):=by
  rw[vo3WS,qh,j9,vo3CM];ring
 have key:=weSA (p:=vol3 a b x) (q:=vol3 a b y) hD
  (vo3CP (cr3NZ hD)) af dt
 unfold weC stC
 rw[key]
 congr 2<;>ring_nf
lemma itIC3 (a b c z:E3):(if inC32 a b c z then (1:ℝ) else 0) =
  if 0< vol3 a b c*vol3 z b c∧0< vol3 a b c*vol3 a z c∧0< vol3 a b c*vol3 a b z
  then 1 else 0:=
 if_congr Iff.rfl rfl rfl
theorem inC3S {a b c x y:E3} (hD:vol3 a b c≠0)
  (bd:vol3 x b c≠0) (n5:vol3 a x c≠0) (ro:vol3 a b x≠0)
  (v4:vol3 y b c≠0) (t6:vol3 a y c≠0) (jn:vol3 a b y≠0)
  (a97:vol3 x y a≠0) (a96:vol3 x y b≠0) (a94:vol3 x y c≠0):
  ((if inC32 a b c y then 1 else 0)-(if inC32 a b c x then 1 else 0):ℝ) =
   sgnR (vol3 a b c)*(weC a b x y+weC b c x y+weC c a x y):=by
 have c1:vol3 b c a=vol3 a b c:=by unfold vol3;ring
 have c2:vol3 c a b=vol3 a b c:=by unfold vol3;ring
 have e1:=weCES hD x y
 have e2:=weCES (a:=b) (b:=c) (c:=a) (by rw [c1];exact hD) x y
 have e3:=weCES (a:=c) (b:=a) (c:=b) (by rw [c2];exact hD) x y
 have r1:vol3 b c x=vol3 x b c:=by unfold vol3;ring
 have r2:vol3 b c y=vol3 y b c:=by unfold vol3;ring
 have r3:vol3 x c a=vol3 a x c:=by unfold vol3;ring
 have r4:vol3 y c a=vol3 a y c:=by unfold vol3;ring
 have r5:vol3 b x a=vol3 a b x:=by unfold vol3;ring
 have r6:vol3 b y a=vol3 a b y:=by unfold vol3;ring
 have r7:vol3 c a x=vol3 a x c:=by unfold vol3;ring
 have r8:vol3 c a y=vol3 a y c:=by unfold vol3;ring
 have r9:vol3 x a b=vol3 a b x:=by unfold vol3;ring
 have r10:vol3 y a b=vol3 a b y:=by unfold vol3;ring
 have r11:vol3 c x b=vol3 x b c:=by unfold vol3;ring
 have r12:vol3 c y b=vol3 y b c:=by unfold vol3;ring
 rw[c1,r1,r2,r3,r4,r5,r6] at e2
 rw[c2,r7,r8,r9,r10,r11,r12] at e3
 rw[e1,e2,e3]
 have al:=stIE (A0:=vol3 a b c*vol3 x b c) (A1:=vol3 a b c*vol3 y b c)
  (B0:=vol3 a b c*vol3 a x c) (B1:=vol3 a b c*vol3 a y c)
  (C0:=vol3 a b c*vol3 a b x) (C1:=vol3 a b c*vol3 a b y)
  (Qg hD bd) (Qg hD v4) (Qg hD n5) (Qg hD t6)
  (Qg hD ro) (Qg hD jn)
  (by
   have:vol3 a b c*vol3 x b c*(vol3 a b c*vol3 a y c) -
     vol3 a b c*vol3 y b c*(vol3 a b c*vol3 a x c) =
     vol3 a b c^2*(vol3 a b c*vol3 x y c):=by
    linear_combination vol3 a b c^2*vo3TF a b c x y
   rw[this];exact Qg (Z4 2 hD) (Qg hD a94))
  (by
   have:vol3 a b c*vol3 a x c*(vol3 a b c*vol3 a b y) -
     vol3 a b c*vol3 a y c*(vol3 a b c*vol3 a b x) =
     vol3 a b c^2*(vol3 a b c*vol3 x y a):=by
    linear_combination vol3 a b c^2*vo3TF2 a b c x y
   rw[this];exact Qg (Z4 2 hD) (Qg hD a97))
  (by
   have:vol3 a b c*vol3 a b x*(vol3 a b c*vol3 y b c) -
     vol3 a b c*vol3 a b y*(vol3 a b c*vol3 x b c) =
     vol3 a b c^2*(vol3 a b c*vol3 x y b):=by
    linear_combination vol3 a b c^2*vo3TF3 a b c x y
   rw[this];exact Qg (Z4 2 hD) (Qg hD a96))
 rw[itIC3,itIC3]
 have:=sgRMS (vol3 a b c)
 linear_combination al-(stC (vol3 a b c*vol3 a b x) (vol3 a b c*vol3 a b y)
  (vol3 a b c*vol3 x b c) (vol3 a b c*vol3 y b c) (vol3 a b c*vol3 a x c)
  (vol3 a b c*vol3 a y c) +
  stC (vol3 a b c*vol3 x b c) (vol3 a b c*vol3 y b c) (vol3 a b c*vol3 a x c)
   (vol3 a b c*vol3 a y c) (vol3 a b c*vol3 a b x) (vol3 a b c*vol3 a b y) +
  stC (vol3 a b c*vol3 a x c) (vol3 a b c*vol3 a y c) (vol3 a b c*vol3 a b x)
   (vol3 a b c*vol3 a b y) (vol3 a b c*vol3 x b c) (vol3 a b c*vol3 y b c))*this
lemma vo3SL (r:ℝ) (w b c:E3):vol3 (r•w) b c=r*vol3 w b c:=by
 simp only[vol3,PiLp.smul_apply,smul_eq_mul];ring
lemma vo3SM (r:ℝ) (a w c:E3):vol3 a (r•w) c=r*vol3 a w c:=by
 simp only[vol3,PiLp.smul_apply,smul_eq_mul];ring
lemma sePE {p q:ℝ} (a8:q-p≠0) (x y:E3):
  q•x-p•y=(q-p)•(x+(-p/(q-p))•(y-x)):=by
 ext k
 simp only[PiLp.sub_apply,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul]
 field_simp
 ring
theorem weCNZ {a b x y:E3} (h:weC a b x y≠0):
  ∃t:ℝ,0≤ t∧t≤1∧∃α β:ℝ,0≤α∧0≤β∧x+t•(y-x)=α•a+β•b:=by
 set p:=vol3 a b x
 set q:=vol3 a b y
 set N:=cr32 a b
 set z:=q•x-p•y with hz
 have j9:z=q•x+(-p)•y:=by rw [hz,neg_smul,Xw]
 have qh:vol3 a b z=0:=by rw [j9,vo3CR];ring
 have key:vol3 a b N•z=vol3 z b N•a+vol3 a z N•b:=by
  rw[cr3 a b N z,qh,zero_smul,add_zero]
 have mg:∀r:ℝ,r≠0→ vol3 z b N=r→0< vol3 a b N:=by
  intro r hr hzr
  refine vo3CP λ qf↦ hr ?_
  rw[←hzr,show N=cr32 a b from rfl,qf];unfold vol3;simp
 unfold weC at h
 have main:∀(a8:q-p≠0),0< vol3 a b N →
   0≤ vol3 z b N/(vol3 a b N*(q-p))→0≤ vol3 a z N/(vol3 a b N*(q-p)) →
   0≤-p/(q-p)→-p/(q-p)≤1 →
   ∃t:ℝ,0≤ t∧t≤1∧∃α β:ℝ,0≤α∧0≤β∧x+t•(y-x)=α•a+β•b:=by
  intro a8 hM hα hβ b4 d7
  refine ⟨-p/(q-p),b4,d7,_,_,hα,hβ,?_⟩
  have e:=sePE a8 x y
  rw[←hz] at e
  have:(vol3 a b N*(q-p))•(x+(-p/(q-p))•(y-x)) =
    vol3 z b N•a+vol3 a z N•b:=by
   rw[mul_smul,←e,key]
  have a5:vol3 a b N*(q-p)≠0:=Qg hM.ne' a8
  calc
   x+(-p/(q-p))•(y-x)
    = (vol3 a b N*(q-p))⁻¹•((vol3 a b N*(q-p)) •
     (x+(-p/(q-p))•(y-x))):=by rw [smul_smul,inv_mul_cancel₀ a5,one_smul]
   _=_:=by
     rw[this,smul_add,smul_smul,smul_smul,div_eq_inv_mul,div_eq_inv_mul]
 split_ifs at h with h1 h2
 ·obtain ⟨hp,hq,af,dt⟩:=h1
  have hM:=mg _ af.ne' rfl
  have i4:0< q-p:=by linarith
  refine main i4.ne' hM (Qy af.le (by positivity)) (Qy dt.le (by positivity))
   (Qy (by linarith) i4.le) ?_
  rw[ZZ i4];linarith
 ·obtain ⟨hq,hp,af,dt⟩:=h2
  have hM:=mg _ af.ne rfl
  have i4:q-p<0:=by linarith
  refine main i4.ne hM (QP af.le (Zo hM i4).le)
   (QP dt.le (Zo hM i4).le)
   (QP (by linarith) i4.le) ?_
  rw[Wm i4];linarith
 ·exact absurd rfl h
theorem weCEO {a b x y:E3} (hp:vol3 a b x<0) (hq:0< vol3 a b y)
  (r0:∀t:ℝ,0≤ t→ t≤1→0< vol3 (x+t•(y-x)) b (cr32 a b) ∧
   0< vol3 a (x+t•(y-x)) (cr32 a b)):weC a b x y=1:=by
 have i4:0< vol3 a b y-vol3 a b x:=by linarith
 have e:=sePE i4.ne' x y
 have b4:0≤-vol3 a b x/(vol3 a b y-vol3 a b x):=Qy (by linarith) i4.le
 have d7:-vol3 a b x/(vol3 a b y-vol3 a b x)≤1:=by rw [ZZ i4];linarith
 obtain ⟨h1,h2⟩:=r0 _ b4 d7
 unfold weC
 rw[Q5 ⟨hp,hq,by rw [e,vo3SL];exact mulPos i4 h1,
  by rw [e,vo3SM];exact mulPos i4 h2⟩]
theorem weCEN {a b x y:E3} (hp:0< vol3 a b x) (hq:vol3 a b y<0)
  (r0:∀t:ℝ,0≤ t→ t≤1→0< vol3 (x+t•(y-x)) b (cr32 a b) ∧
   0< vol3 a (x+t•(y-x)) (cr32 a b)):weC a b x y=-1:=by
 have i4:vol3 a b y-vol3 a b x<0:=by linarith
 have e:=sePE i4.ne x y
 have b4:0≤-vol3 a b x/(vol3 a b y-vol3 a b x):=
  QP (by linarith) i4.le
 have d7:-vol3 a b x/(vol3 a b y-vol3 a b x)≤1:=by
  rw[Wm i4];linarith
 obtain ⟨h1,h2⟩:=r0 _ b4 d7
 unfold weC
 rw[Qw (λ h↦ by linarith [h.1]),Q5 ⟨hq,hp,
  by rw [e,vo3SL];exact Zp i4 h1,
  by rw [e,vo3SM];exact Zp i4 h2⟩]
open MeasureTheory in
theorem exAP {U:Set E3} (hU:IsOpen U) (a5:U.Nonempty)
  (Ns:Finset E3):∃x∈U,∀n∈Ns,n≠0→ inner ℝ n x≠0:=by
 by_contra b5
 push_neg at b5
 have b43:∀n∈Ns,n≠0→ volume {x:E3 | inner ℝ n x=0}=0:=by
  intro n _ hn
  have i6:{x:E3 | inner ℝ n x=0}=(LinearMap.ker (innerₛₗ ℝ n):Set E3):=by
   ext x;simp
  rw[i6]
  apply Measure.addHaar_submodule
  intro ht8
  have:n∈LinearMap.ker (innerₛₗ ℝ n):=by rw [ht8];trivial
  simp at this
  exact hn this
 have b7:U⊆⋃ n∈Ns.filter (·≠0),{x:E3 | inner ℝ n x=0}:=by
  intro x hx
  obtain ⟨n,hn,g8,g2⟩:=b5 x hx
  simp only[Set.mem_iUnion,Set.mem_setOf_eq,mem_filter]
  exact ⟨n,⟨hn,g8⟩,g2⟩
 have h0:volume (⋃ n∈Ns.filter (·≠0),{x:E3 | inner ℝ n x=0})=0:=by
  refine Q0 ((measure_biUnion_finset_le _ _).trans ?_) (zero_le)
  rw[QJ]
  intro n hn
  rw[mem_filter] at hn
  exact b43 n hn.1 hn.2
 have b6:=hU.measure_pos volume a5
 exact b6.ne' (measure_mono_null b7 h0)
end
end FanCrossing
end E99.SecondOrder
end
section
/-
Every declaration of this file is copied, with the changes named below, from
Erdos-99-Partial, a Lean development by Naveen Stewart.
Source repository: https://github.com/Naveen18888/Erdos-99-Partial
Source commit: d2bab08b0fbd5537310ec2e859107bbc042dd64d (d2bab08)
Source files: Erdos99Proof/Core01.lean and Erdos99Proof/Core02.lean
Licence of the source: Apache License, Version 2.0. See LICENSE and NOTICE in this repository.
The Lean files of the source carry no copyright line and no author line.
Modified: cut down (with part A: 395 declarations); converted from Lean 4.35.0-rc2 with the module
system to Lean 4.33.1 without it; namespace, module name and import lines changed. The comment
below the first lines of the file gives the details.
-/
/-
# Erdős Problem 99: Stewart's stress sign theorem and second-order extension lemma, part B

Assembled by the agent of experiment E-27 of the Erdős 99 workstream,
29 Nov 2026. Report: the project log E-27.

Every declaration of this file is the work of Naveen Stewart. The declarations of this file and
of SkeletonSecondOrderA.lean, 395 together, are copied from his Lean development
Erdos-99-Partial (repository Naveen18888/Erdos-99-Partial, commit
d2bab08b0fbd5537310ec2e859107bbc042dd64d, Apache License 2.0), files Erdos99Proof/Core01.lean
and Erdos99Proof/Core02.lean. They are the 391 declarations of these files that the proof term
of the theorem `secondOrder_extension` (Core02.lean, line 6001) depends on and four lemmas
proved by `rfl` that the proofs use through `simp`. The changes made to the text are
listed at the head of part A. No statement and no proof was changed.
-/
namespace E99.SecondOrder
section FanIntegration
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
variable {ι:Type*}
lemma cr3AR (a b c:E3):cr32 a (b+c)=cr32 a b+cr32 a c:=by
 ext k;fin_cases k<;>simp [cr32]<;>ring
lemma cr3SR (a b:E3) (r:ℝ):cr32 a (r•b)=r•cr32 a b:=by
 ext k;fin_cases k<;>simp [cr32]<;>ring
lemma cr3ZR (a:E3):cr32 a 0=0:=by
 ext k;fin_cases k<;>simp [cr32]
lemma cr3S (a:E3):cr32 a a=0:=by
 ext k;fin_cases k<;>simp [cr32]<;>ring
lemma cr3SR2 (a:E3) (s:Finset ι) (c:ι→ℝ) (v:ι→ E3):
  cr32 a (∑j∈s,c j•v j)=∑j∈s,c j•cr32 a (v j):=by
 induction s using Finset.induction_on with
 | empty=>simp [cr3ZR]
 | insert k s hk ih =>
  rw[Zf hk,Zf hk,cr3AR,cr3SR,ih]
lemma cr3SL (a:E3) (s:Finset ι) (c:ι→ℝ) (v:ι→ E3):
  cr32 (∑j∈s,c j•v j) a=∑j∈s,c j•cr32 (v j) a:=by
 rw[cr3S2,cr3SR2,←sum_neg_distrib]
 refine Qa rfl λ j _↦ ?_
 rw[cr3S2 a (v j),smul_neg]
variable (S:Finset ι) (u:ι→ E3) (W:ι→ι→ℝ) (d:E3)
def faP (x:E3):E3:=
 ∑i∈S,∑j∈S,if inC32 (u i) (u j) d x then
  (-(1/2)*W i j*sgnR (vol3 (u i) (u j) d))•cr32 (u i) (u j) else 0
def GeP2 (x:E3):Prop:=
 (∀i∈S,∀j∈S,cr32 (u i) (u j)≠0→ vol3 (u i) (u j) x≠0) ∧
  ∀i∈S,vol3 (u i) x d≠0
def GeP (x y:E3):Prop:=
 GeP2 S u d x∧GeP2 S u d y∧(∀i∈S,vol3 x y (u i)≠0)∧vol3 x y d≠0
variable {S u W d}
lemma itSIS (P Q:Prop) [Decidable P] [Decidable Q] (v:E3):
  ((if P then v else 0)-if Q then v else 0) =
   ((if P then (1:ℝ) else 0)-if Q then 1 else 0)•v:=by
 split_ifs<;>simp
theorem faPS2 (hd:∀i∈S,∀j∈S,cr32 (u i) (u j)≠0→ vol3 (u i) (u j) d≠0)
  (k5:∀i j,W i j=W j i) (i6:∀i∈S,∑j∈S,W i j•u j=0) {x y:E3}
  (a7:GeP S u d x y):
  faP S u W d y-faP S u W d x =
   ∑i∈S,∑j∈S,(-(1/2)*W i j*weC (u i) (u j) x y)•cr32 (u i) (u j):=by
 obtain ⟨⟨da,en⟩,⟨cz,gb⟩,hxyu,hxyd⟩:=a7
 have jv:∀i∈S,∀j∈S,
   ((if inC32 (u i) (u j) d y then
    (-(1/2)*W i j*sgnR (vol3 (u i) (u j) d))•cr32 (u i) (u j) else 0) -
   if inC32 (u i) (u j) d x then
    (-(1/2)*W i j*sgnR (vol3 (u i) (u j) d))•cr32 (u i) (u j) else 0) =
   (-(1/2)*W i j*weC (u i) (u j) x y)•cr32 (u i) (u j) +
   (-(1/2)*weC (u j) d x y)•(W i j•cr32 (u i) (u j)) +
   (-(1/2)*weC d (u i) x y)•(W i j•cr32 (u i) (u j)):=by
  intro i hi j hj
  rw[itSIS]
  by_cases hN:cr32 (u i) (u j)=0
  ·simp [hN]
  have hD:=hd i hi j hj hN
  have swap:∀z,vol3 z (u j) d=-vol3 (u j) z d:=fun z=>by unfold vol3;ring
  have step:=inC3S (x:=x) (y:=y) hD
   (by rw [swap];exact ZO.2 (en j hj)) (en i hi) (da i hi j hj hN)
   (by rw [swap];exact ZO.2 (gb j hj)) (gb i hi) (cz i hi j hj hN)
   (hxyu i hi) (hxyu j hj) hxyd
  rw[step,smul_smul]
  have hs:=sgRMS (vol3 (u i) (u j) d)
  simp only[smul_smul,←add_smul]
  congr 1
  linear_combination (-(1/2)*W i j*(weC (u i) (u j) x y +
   weC (u j) d x y+weC d (u i) x y))*hs
 unfold faP
 rw[←sum_sub_distrib]
 simp_rw[←sum_sub_distrib]
 rw[Qa rfl λ i hi↦ Qa rfl λ j hj↦ jv i hi j hj]
 simp only[sum_add_distrib]
 have h3:∑i∈S,∑j∈S,
   (-(1/2)*weC d (u i) x y)•(W i j•cr32 (u i) (u j))=0:=by
  refine QJ λ i hi↦ ?_
  rw[←QE,←cr3SR2,i6 i hi,cr3ZR,smul_zero]
 have h2:∑i∈S,∑j∈S,
   (-(1/2)*weC (u j) d x y)•(W i j•cr32 (u i) (u j))=0:=by
  rw[Xk]
  refine QJ λ j hj↦ ?_
  rw[←QE]
  have:∑i∈S,W i j•cr32 (u i) (u j)=cr32 (∑i∈S,W j i•u i) (u j):=by
   rw[cr3SL]
   exact Qa rfl λ i _↦ by rw [k5]
  rw[this,i6 j hj,cr3S2,cr3ZR,neg_zero,smul_zero]
 rw[h2,h3,add_zero,add_zero]
end
end FanIntegration
section FanCones
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
variable {ι:Type*} {S:Finset ι} {u:ι→ E3} {T:Finset (Finset ι)}
lemma cr3ZL (a:E3):cr32 0 a=0:=by
 ext k;fin_cases k<;>simp [cr32]
lemma cr3C3 (a b:E3):
  cr32 (cr32 a b) a=(inner ℝ a a)•b-(inner ℝ a b)•a:=by
 rw[inEC a a,inEC a b]
 ext k;fin_cases k<;>simp [cr32]<;>ring
lemma vo3NZ {a b c:E3} (h:LinearIndependent ℝ ![a,b,c]):
  vol3 a b c≠0:=by
 intro h0
 have a6:cr32 a b=0:=eqZOI2 h
  (by rw [ipComm,inC3L]) (by rw [ipComm,inC3R])
  (by rw [ipComm,inC3,h0])
 have ha:a≠0:=by simpa using h.ne_zero 0
 have key:=cr3C3 a b
 rw[a6,cr3ZL] at key
 rw[Fintype.linearIndependent_iff] at h
 have h1:=h ![-(inner ℝ a b),inner ℝ a a,0] (by
  simp only[Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
   Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,zero_smul,add_zero,neg_smul]
  rw[key];abel) 1
 simp only[Matrix.cons_val_one] at h1
 exact ha (Wa.1 h1)
lemma coV3L (b c:E3):Continuous λ z↦ vol3 z b c:=by
 have:(λ z↦ vol3 z b c)=fun z=>inner ℝ (cr32 b c) z:=by
  funext z;rw [inC3];unfold vol3;ring
 rw[this];exact Qm.inner X6
lemma coV3M (a c:E3):Continuous λ z↦ vol3 a z c:=by
 have:(λ z↦ vol3 a z c)=fun z=>inner ℝ (cr32 c a) z:=by
  funext z;rw [inC3];unfold vol3;ring
 rw[this];exact Qm.inner X6
lemma coV3R (a b:E3):Continuous λ z↦ vol3 a b z:=by
 have:(λ z↦ vol3 a b z)=fun z=>inner ℝ (cr32 a b) z:=by
  funext z;rw [inC3]
 rw[this];exact Qm.inner X6
lemma suT {M:Type*} [AddCommMonoid M] (f:ι→ M) {a b c:ι} (a6:a≠b)
  (j3:a≠c) (f6:b≠c):∑k∈({a,b,c}:Finset ι),f k=f a+f b+f c:=by
 rw[Zf (by simp [a6,j3]),Zf (by simp [f6]),
  sum_singleton,ZA]
lemma SF.exT (a4:SF S u T) {τ:Finset ι} (hτ:τ∈T)
  {i j:ι} (hi:i∈τ) (hj:j∈τ) (a9:i≠j):
  ∃a,a≠i∧a≠j∧τ={i,j,a}:=by
 have g0:j∈τ.erase i:=QW.2 ⟨a9.symm,hj⟩
 have h1:((τ.erase i).erase j).card=1:=by
  rw[QT g0,QT hi,a4.card τ hτ]
 obtain ⟨a,ha⟩:=Wi.1 h1
 have ds:a∈(τ.erase i).erase j:=by rw [ha];simp
 simp only[QW] at ds
 refine ⟨a,ds.2.1,ds.1,?_⟩
 rw[←ZU hi,←ZU g0,ha]
lemma SF.exTO (a4:SF S u T) {τ:Finset ι}
  (hτ:τ∈T) {k:ι} (hk:k∈τ):
  ∃p q,p≠k∧q≠k∧p≠q∧τ={k,p,q}:=by
 have h1:(τ.erase k).card=2:=by rw [QT hk,a4.card τ hτ]
 obtain ⟨p,q,a8,he⟩:=Finset.card_eq_two.1 h1
 have hp:p∈τ.erase k:=by rw [he];simp
 have hq:q∈τ.erase k:=by rw [he];simp
 refine ⟨p,q,(QW.1 hp).1,(QW.1 hq).1,a8,?_⟩
 rw[←ZU hk,he]
lemma SF.vo3NZ2 (a4:SF S u T) {a b c:ι} (a6:a≠b)
  (j3:a≠c) (f6:b≠c) (hτ:({a,b,c}:Finset ι)∈T):
  vol3 (u a) (u b) (u c)≠0:=
 vo3NZ (a4.inT a6 j3 f6 hτ)
def inC (u:ι→ E3) (τ:Finset ι):Set E3:=
 {z | ∃c:ι→ℝ,(∀k∈τ,0< c k)∧z=∑k∈τ,c k•u k}
lemma inCSF (τ:Finset ι):inC u τ⊆fC u τ:=by
 rintro z ⟨c,hc,rfl⟩;exact ⟨c,λ k hk↦ (hc k hk).le,rfl⟩
lemma fiCM {B C:Finset ι} (hBC:B⊆C):fC u B⊆fC u C:=by
 rintro z ⟨c,hc,rfl⟩
 refine ⟨λ m↦ if m∈B then c m else 0,λ m _↦ ?_,(suES u hBC c).symm⟩
 dsimp only;split_ifs with h
 ·exact hc m h
 ·exact Xv 0
lemma meFCP {i j:ι} (a9:i≠j) {α β:ℝ} (hα:0≤α) (hβ:0≤β):
  α•u i+β•u j∈fC u {i,j}:=by
 refine ⟨λ m↦ if m=i then α else β,λ m _↦ by dsimp only;split_ifs<;>assumption,?_⟩
 rw[sum_pair a9];simp [a9.symm]
lemma meICT2 {a b c:ι} (a6:a≠b) (j3:a≠c) (f6:b≠c)
  {α β γ:ℝ} (hα:0<α) (hβ:0<β) (hγ:0<γ):
  α•u a+β•u b+γ•u c∈inC u {a,b,c}:=by
 refine ⟨λ m↦ if m=a then α else if m=b then β else γ,λ m hm↦ ?_,?_⟩
 ·dsimp only;split_ifs<;>assumption
 ·rw [suT _ a6 j3 f6];simp [a6.symm,j3.symm,f6.symm]
lemma meICT {a b c:ι} (a6:a≠b) (j3:a≠c) (f6:b≠c)
  (hD:vol3 (u a) (u b) (u c)≠0) (z:E3):
  z∈inC u {a,b,c}↔0< vol3 z (u b) (u c)/vol3 (u a) (u b) (u c) ∧
   0< vol3 (u a) z (u c)/vol3 (u a) (u b) (u c) ∧
   0< vol3 (u a) (u b) z/vol3 (u a) (u b) (u c):=by
 constructor
 ·rintro ⟨w,hw,rfl⟩
  rw[suT _ a6 j3 f6]
  have e1:vol3 (w a•u a+w b•u b+w c•u c) (u b) (u c) =
    w a*vol3 (u a) (u b) (u c):=by
   simp only[vol3,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul];ring
  have e2:vol3 (u a) (w a•u a+w b•u b+w c•u c) (u c) =
    w b*vol3 (u a) (u b) (u c):=by
   simp only[vol3,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul];ring
  have e3:vol3 (u a) (u b) (w a•u a+w b•u b+w c•u c) =
    w c*vol3 (u a) (u b) (u c):=by
   simp only[vol3,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul];ring
  rw[e1,e2,e3,mul_div_cancel_right₀ _ hD,mul_div_cancel_right₀ _ hD,
   mul_div_cancel_right₀ _ hD]
  exact ⟨hw a (by simp),hw b (by simp),hw c (by simp)⟩
 ·rintro ⟨h1,h2,h3⟩
  have hz:z=(vol3 z (u b) (u c)/vol3 (u a) (u b) (u c))•u a +
    (vol3 (u a) z (u c)/vol3 (u a) (u b) (u c))•u b +
    (vol3 (u a) (u b) z/vol3 (u a) (u b) (u c))•u c:=by
   have hc:=cr3 (u a) (u b) (u c) z
   calc
    z=(vol3 (u a) (u b) (u c))⁻¹•(vol3 (u a) (u b) (u c)•z):=by
      rw[smul_smul,inv_mul_cancel₀ hD,one_smul]
    _=_:=by
      rw[hc,smul_add,smul_add,smul_smul,smul_smul,smul_smul,div_eq_inv_mul,
       div_eq_inv_mul,div_eq_inv_mul]
  rw[hz];exact meICT2 a6 j3 f6 h1 h2 h3
lemma SF.isOIC (a4:SF S u T) {τ:Finset ι}
  (hτ:τ∈T):IsOpen (inC u τ):=by
 obtain ⟨a,b,c,a6,j3,f6,rfl⟩:=Zb.1 (a4.card _ hτ)
 have hD:=a4.vo3NZ2 a6 j3 f6 hτ
 have:inC u {a,b,c}={z | 0< vol3 z (u b) (u c)/vol3 (u a) (u b) (u c)} ∩
   {z | 0< vol3 (u a) z (u c)/vol3 (u a) (u b) (u c)} ∩
   {z | 0< vol3 (u a) (u b) z/vol3 (u a) (u b) (u c)}:=by
  ext z;rw [meICT a6 j3 f6 hD];simp [Wy]
 rw[this]
 refine ((isOpen_lt Qm ?_).inter (isOpen_lt Qm ?_)).inter
  (isOpen_lt Qm ?_)
 ·exact (coV3L _ _).div_const _
 ·exact (coV3M _ _).div_const _
 ·exact (coV3R _ _).div_const _
lemma inCS {τ:Finset ι} {x y:E3} (hx:x∈inC u τ)
  (hy:y∈inC u τ) {t:ℝ} (b4:0≤ t) (d7:t≤1):
  x+t•(y-x)∈inC u τ:=by
 obtain ⟨c,hc,rfl⟩:=hx
 obtain ⟨c',fn,rfl⟩:=hy
 refine ⟨λ k↦ (1-t)*c k+t*c' k,λ k hk↦ ?_,?_⟩
 ·rcases d7.lt_or_eq with h | h
  ·have:=mulPos (Zz.2 h) (hc k hk)
   have:=Qd b4 (fn k hk).le
   dsimp only;linarith
  ·subst h;simp [fn k hk]
 ·simp only [add_smul,mul_smul,sum_add_distrib,←QE]
  module
lemma SF.coZOM (a4:SF S u T) {σ B:Finset ι}
  (hσ:σ∈T) (hB:B⊆σ) {z:E3} (hz:z∈fC u B) (c:ι→ℝ)
  (cv:z=∑e∈σ,c e•u e):∀e∈σ,e∉B→ c e=0:=by
 obtain ⟨w,-,hw⟩:=hz
 intro e he heB
 have:=a4.coEZ hσ (λ m↦ (if m∈B then w m else 0)-c m) (by
  simp only[sub_smul,sum_sub_distrib]
  rw[suES u hB,←hw,←cv,sub_self]) e he
 simpa[heB] using this
lemma SF.suOI (a4:SF S u T) {τ B:Finset ι}
  (hτ:τ∈T) {z:E3} (hz:z∈inC u τ) (hB:B⊆τ) (hzB:z∈fC u B):
  τ⊆B:=by
 obtain ⟨c,hc,cv⟩:=hz
 intro k hk
 by_contra va
 have:=a4.coZOM hτ hB hzB c cv k hk va
 linarith[hc k hk]
lemma SF.noMEO (a4:SF S u T) {τ:Finset ι}
  (hτ:τ∈T) {z:E3} (hz:z∈inC u τ) {k l:ι} (uz:FaE T k l)
  (zf:z∈fC u {k,l}):False:=by
 obtain ⟨a5,σ,hσ,hk,hl⟩:=uz
 have b7:({k,l}:Finset ι)⊆σ:=by
  intro m hm;simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl | rfl<;>assumption
 have hI:z∈fC u (τ∩σ):=by
  rw[←a4.inter τ hτ σ hσ]
  exact ⟨inCSF τ hz,fiCM b7 zf⟩
 have h1:=a4.suOI hτ hz Q7 hI
 have hτσ:τ=σ:=QV (h1.trans Zc)
  (by rw [a4.card σ hσ,a4.card τ hτ])
 subst hτσ
 have h2:=Zd (a4.suOI hτ hz b7 zf)
 rw[a4.card τ hτ] at h2
 have:=ZD (a:=k) (b:=l)
 omega
lemma SF.edMNM (a4:SF S u T) {i j k l:ι}
  (a9:FaE T i j) (uz:FaE T k l) (a5:({k,l}:Finset ι)≠{i,j}):
  u i+u j∉fC u {k,l}:=by
 intro hm
 obtain ⟨p7,ρ,hρ,pm,pj⟩:=a9
 obtain ⟨e70,σ,hσ,di,hlσ⟩:=uz
 have b7:({k,l}:Finset ι)⊆σ:=by
  intro m hm;simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl | rfl<;>assumption
 have kb:∀τ:Finset ι,i∈τ→ j∈τ →
   u i+u j=∑e∈τ,((if e=i then (1:ℝ) else 0)+if e=j then 1 else 0)•u e:=by
  intro τ hi hj
  simp only[add_smul,sum_add_distrib]
  rw[suIS u hi,suIS u hj]
 have uk:u i+u j∈fC u ρ:=
  ⟨_,λ e _↦ by split_ifs<;>norm_num,kb ρ pm pj⟩
 have hI:u i+u j∈fC u (ρ∩σ):=by
  rw[←a4.inter ρ hρ σ hσ];exact ⟨uk,fiCM b7 hm⟩
 have pl:i∈σ:=by
  by_contra h
  have:=a4.coZOM hρ Q7 hI _ (kb ρ pm pj) i pm
   (λ h'↦ h (Q9.1 h').2)
  simp[p7] at this
 have vc:j∈σ:=by
  by_contra h
  have:=a4.coZOM hρ Q7 hI _ (kb ρ pm pj) j pj
   (λ h'↦ h (Q9.1 h').2)
  simp[p7.symm] at this
 have hi:i∈({k,l}:Finset ι):=by
  by_contra h
  have:=a4.coZOM hσ b7 hm _ (kb σ pl vc) i pl h
  simp[p7] at this
 have hj:j∈({k,l}:Finset ι):=by
  by_contra h
  have:=a4.coZOM hσ b7 hm _ (kb σ pl vc) j vc h
  simp[p7.symm] at this
 apply a5
 symm
 refine QV ?_ ?_
 ·intro m hm;simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl | rfl<;>assumption
 ·rw [Xp p7];exact ZD
lemma SF.opS (a4:SF S u T) {i j a b:ι}
  (a9:i≠j) (p3:a≠i) (u8:a≠j) (n4:b≠i) (n3:b≠j) (a6:a≠b)
  (hτ:({i,j,a}:Finset ι)∈T) (d5:({i,j,b}:Finset ι)∈T):
  vol3 (u i) (u j) (u a)*vol3 (u i) (u j) (u b)<0:=by
 have qe:=a4.vo3NZ2 a9 p3.symm u8.symm hτ
 have me:=a4.vo3NZ2 a9 n4.symm n3.symm d5
 by_contra b5
 push_neg at b5
 have b37:0< vol3 (u i) (u j) (u a)*vol3 (u i) (u j) (u b):=
  Qo b5 (Qg qe me).symm
 set Pb:=vol3 (u i) (u j) (u b)
 set α:=vol3 (u a) (u j) (u b)/Pb
 set β:=vol3 (u i) (u a) (u b)/Pb
 set γ:=vol3 (u i) (u j) (u a)/Pb
 have hγ:0<γ:=by
  have:γ=vol3 (u i) (u j) (u a)*Pb/Pb^2:=by
   simp only[γ];field_simp
  rw[this];exact Q8 b37 (by positivity)
 have v8:u a=α•u i+β•u j+γ•u b:=by
  have hc:=cr3 (u i) (u j) (u b) (u a)
  calc
   u a=Pb⁻¹•(Pb•u a):=by rw [smul_smul,inv_mul_cancel₀ me,one_smul]
   _=_:=by
     rw[hc,smul_add,smul_add,smul_smul,smul_smul,smul_smul]
     simp only[α,β,γ,div_eq_inv_mul]
 set ε:=1/(1+|α|+|β|)
 have hd5:0<1+|α|+|β|:=by positivity
 have hε:0<ε:=by positivity
 have hεα:0<1+ε*α:=by
  have:ε*|α|<1:=by
   rw[div_mul_eq_mul_div,one_mul,ZJ hd5];linarith [Qj β]
  nlinarith[Zh α,Qj α]
 have hεβ:0<1+ε*β:=by
  have:ε*|β|<1:=by
   rw[div_mul_eq_mul_div,one_mul,ZJ hd5];linarith [Qj α]
  nlinarith[Zh β,Qj β]
 set w:=(1:ℝ)•u i+(1:ℝ)•u j+ε•u a
 have hw:w∈inC u {i,j,a}:=
  meICT2 a9 p3.symm u8.symm one_pos one_pos hε
 have gf:w∈inC u {i,j,b}:=by
  have:w=(1+ε*α)•u i+(1+ε*β)•u j+(ε*γ)•u b:=by
   simp only[w,v8];module
  rw[this];exact meICT2 a9 n4.symm n3.symm hεα hεβ (mulPos hε hγ)
 have hI:w∈fC u ({i,j,a}∩{i,j,b}):=by
  rw[←a4.inter _ hτ _ d5]
  exact ⟨inCSF _ hw,inCSF _ gf⟩
 have b7:=a4.suOI hτ hw Q7 hI
 have:a∈({i,j,b}:Finset ι):=(Q9.1 (b7 (by simp))).2
 simp only[Finset.mem_insert,Finset.mem_singleton] at this
 rcases this with h | h | h
 ·exact p3 h
 ·exact u8 h
 ·exact a6 h
end
end FanCones
section FanGradientExists
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
variable {ι:Type*} {S:Finset ι} {u:ι→ E3} {T:Finset (Finset ι)} {W:ι→ι→ℝ}
 {d:E3}
lemma vo3EI2 (a z c:E3):vol3 a z c=inner ℝ (cr32 c a) z:=by
 rw[inC3];unfold vol3;ring
lemma exGPP (dp:∀i∈S,cr32 d (u i)≠0) (j8:S.Nonempty) {U:Set E3}
  (hU:IsOpen U) (a5:U.Nonempty) (xs:Finset E3) (bc:∀x∈xs,GeP2 S u d x):
  ∃y∈U,GeP2 S u d y∧∀x∈xs,GeP S u d x y:=by
 obtain ⟨y,hyU,hy⟩:=exAP hU a5
  ((S ×ˢ S).image (λ p↦ cr32 (u p.1) (u p.2))∪S.image (λ i↦ cr32 d (u i)) ∪
   (xs ×ˢ S).image (λ p↦ cr32 (u p.2) p.1)∪xs.image (λ x↦ cr32 d x))
 have hgy:GeP2 S u d y:=by
  refine ⟨λ i hi j hj hN↦ ?_,λ i hi↦ ?_⟩
  ·rw [vo3EI]
   exact hy _ (QC _ (QC _ (QC _
    (mem_image_of_mem (λ p:ι×ι↦ cr32 (u p.1) (u p.2))
     (show (i,j)∈S ×ˢ S from mem_product.2 ⟨hi,hj⟩))))) hN
  ·rw [vo3EI2]
   exact hy _ (QC _ (QC _ (Zn _
    (mem_image_of_mem (λ i↦ cr32 d (u i)) hi)))) (dp i hi)
 refine ⟨y,hyU,hgy,λ x hx↦ ⟨bc x hx,hgy,λ i hi↦ ?_,?_⟩⟩
 ·have e:vol3 x y (u i)=inner ℝ (cr32 (u i) x) y:=by
   rw[inC3];unfold vol3;ring
  rw[e]
  refine hy _ (QC _ (Zn _
   (mem_image_of_mem (λ p:E3×ι↦ cr32 (u p.2) p.1)
    (show (x,i)∈xs ×ˢ S from mem_product.2 ⟨hx,hi⟩)))) ?_
  intro h0
  apply (bc x hx).2 i hi
  rw[vo3EI,h0,inner_zero_left]
 ·have e:vol3 x y d=inner ℝ (cr32 d x) y:=by rw [inC3];unfold vol3;ring
  rw[e]
  refine hy _ (Zn _ (mem_image_of_mem (λ x↦ cr32 d x) hx)) ?_
  intro h0
  obtain ⟨i0,i7⟩:=j8
  apply (bc x hx).2 i0 i7
  have:vol3 (u i0) x d=-inner ℝ (cr32 d x) (u i0):=by
   rw[inC3];unfold vol3;ring
  rw[this,h0,inner_zero_left,neg_zero]
lemma faPEO
  (hd:∀i∈S,∀j∈S,cr32 (u i) (u j)≠0→ vol3 (u i) (u j) d≠0)
  (k5:∀i j,W i j=W j i) (i6:∀i∈S,∑j∈S,W i j•u j=0) {x y:E3}
  (a7:GeP S u d x y)
  (bp:∀i∈S,∀j∈S,i≠j→ W i j≠0→∀t:ℝ,0≤ t→ t≤1 →
   x+t•(y-x)∉fC u {i,j}):
  faP S u W d y=faP S u W d x:=by
 rw[←Qh,faPS2 hd k5 i6 a7]
 refine QJ λ i hi↦ QJ λ j hj↦ ?_
 by_cases a9:i=j
 ·subst a9;rw [cr3S,smul_zero]
 by_cases hW:W i j=0
 ·simp [hW]
 have:weC (u i) (u j) x y=0:=by
  by_contra h
  obtain ⟨t,b4,d7,α,β,hα,hβ,he⟩:=weCNZ h
  exact bp i hi j hj a9 hW t b4 d7 (by rw [he];exact meFCP a9 hα hβ)
 simp[this]
lemma doSS {M:Type*} [AddCommMonoid M] (S:Finset ι) {i j:ι} (hi:i∈S)
  (hj:j∈S) (A:M):∑i'∈S,∑j'∈S,(if i'=i∧j'=j then A else 0)=A:=by
 rw[QK i,QK j]
 ·simp
 ·intro b _ hb;simp [hb]
 ·intro h;exact absurd hj h
 ·intro b _ hb;simp [hb]
 ·intro h;exact absurd hi h
lemma paNO {i j i' j':ι} (a9:i'≠j') (h1:¬(i'=i∧j'=j))
  (h2:¬(i'=j∧j'=i)):({i',j'}:Finset ι)≠{i,j}:=by
 intro b9
 have k9:i'∈({i,j}:Finset ι):=b9 ▸ (by simp)
 have g0:j'∈({i,j}:Finset ι):=b9 ▸ (by simp)
 simp only[Finset.mem_insert,Finset.mem_singleton] at k9 g0
 rcases k9 with rfl | rfl<;>rcases g0 with rfl | rfl<;>tauto
lemma diASL (c v:E3) {r:ℝ} (hr:0< r):
  dist (c+(r/(2*(‖v‖+1)))•v) c< r:=by
 rw[distN,add_sub_cancel_left,norm_smul,
  Qu (by positivity)]
 rw[div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
 nlinarith[normNN v]
theorem faGE (a4:SF S u T) (e9:∀i∈S,∃τ∈T,i∈τ)
  (k5:∀i j,W i j=W j i)
  (d9:∀i∈S,∀j∈S,i≠j→ W i j≠0→ FaE T i j)
  (i6:∀i∈S,∑j∈S,W i j•u j=0):
  ∃g:Finset ι→ E3,FaG T u W g:=by
 obtain ⟨τ0,fz,-⟩:=a4.complete 0
 have j8:S.Nonempty:=by
  obtain ⟨a,b,c,-,-,-,he⟩:=Zb.1 (a4.card _ fz)
  exact ⟨a,a4.subset _ fz (by rw [he];simp)⟩
 obtain ⟨d,-,m3⟩:=exAP isOpen_univ Set.univ_nonempty
  ((S ×ˢ S).image λ p↦ cr32 (u p.1) (u p.2))
 have hd:∀i∈S,∀j∈S,cr32 (u i) (u j)≠0→ vol3 (u i) (u j) d≠0:=
  λ   i hi j hj hN↦ by
   rw[vo3EI]
   exact m3 _ (mem_image_of_mem (λ p:ι×ι↦ cr32 (u p.1) (u p.2))
    (show (i,j)∈S ×ˢ S from mem_product.2 ⟨hi,hj⟩)) hN
 have dp:∀i∈S,cr32 d (u i)≠0:=by
  intro i hi h0
  obtain ⟨τ,hτ,g9⟩:=e9 i hi
  obtain ⟨p,q,gm,hqi,a8,rfl⟩:=a4.exTO hτ g9
  have hD:=a4.vo3NZ2 gm.symm hqi.symm a8 hτ
  have hp:p∈S:=a4.subset _ hτ (by simp)
  apply hd i hi p hp (cr3NZ hD)
  have:vol3 (u i) (u p) d=inner ℝ (cr32 d (u i)) (u p):=by
   rw[inC3];unfold vol3;ring
  rw[this,h0,inner_zero_left]
 have m2:∀τ∈T,∃x∈inC u τ,GeP2 S u d x:=by
  intro τ hτ
  have a5:(inC u τ).Nonempty:=by
   obtain ⟨a,b,c,a6,j3,f6,rfl⟩:=Zb.1 (a4.card _ hτ)
   exact ⟨_,meICT2 (u:=u) a6 j3 f6 one_pos one_pos one_pos⟩
  obtain ⟨x,hx,bw,-⟩:=exGPP dp j8 (a4.isOIC hτ) a5 ∅
   (by simp)
  exact ⟨x,hx,bw⟩
 choose! xτ hxτ b54 using m2
 have cq:∀τ∈T,∀x∈inC u τ,GeP2 S u d x →
   faP S u W d x=faP S u W d (xτ τ):=by
  intro τ hτ x hx bw
  obtain ⟨y,hy,-,y7⟩:=exGPP dp j8 (a4.isOIC hτ) ⟨x,hx⟩
   {x,xτ τ} (by
    intro z hz
    simp only[Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    exacts [bw,b54 τ hτ])
  have key:∀z∈inC u τ,GeP S u d z y→ faP S u W d y=faP S u W d z:=by
   intro z hz ga
   refine faPEO hd k5 i6 ga λ i hi j hj a9 hW t b4 d7 e5↦ ?_
   exact a4.noMEO hτ (inCS hz hy b4 d7)
    (d9 i hi j hj a9 hW) e5
  rw[←key x hx (y7 x (by simp)),key (xτ τ) (hxτ τ hτ) (y7 _ (by simp))]
 refine ⟨λ τ↦ faP S u W d (xτ τ),⟨?_,?_⟩⟩
 ·
  intro τ hτ τ' d5 k hk dl
  set P:=(S ×ˢ S).filter λ p:ι×ι↦ p.1≠p.2∧W p.1 p.2≠0∧p.1≠k∧p.2≠k
  have hQ:IsClosed (⋃ p∈P,fC u {p.1,p.2}):=
   isClosed_biUnion_finset λ p _↦ isCFC u _
  have hkQ:u k∉⋃ p∈P,fC u {p.1,p.2}:=by
   simp only[Set.mem_iUnion,XZ]
   intro p hp e5
   rw[mem_filter,mem_product] at hp
   obtain ⟨⟨h1,h2⟩,a5,hW,dj,hk2⟩:=hp
   obtain ⟨-,σ,hσ,y9,y8⟩:=d9 _ h1 _ h2 a5 hW
   refine a4.raNMF ⟨τ,hτ,hk⟩ hσ (B:={p.1,p.2}) ?_ ?_ e5
   ·intro m hm;simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl | rfl<;>assumption
   ·simp [Ne.symm dj,Ne.symm hk2]
  obtain ⟨r,hr,o9⟩:=Metric.isOpen_iff.1 hQ.isOpen_compl (u k) hkQ
  have fc:∀σ∈T,k∈σ→(inC u σ∩Metric.ball (u k) r).Nonempty:=by
   intro σ hσ di
   obtain ⟨p,q,hpk,tm,a8,rfl⟩:=a4.exTO hσ di
   set ε:=r/(2*(‖u p+u q‖+1))
   have hε:0<ε:=by positivity
   refine ⟨(1:ℝ)•u k+ε•u p+ε•u q,
    meICT2 hpk.symm tm.symm a8 one_pos hε hε,?_⟩
   have:(1:ℝ)•u k+ε•u p+ε•u q=u k+ε•(u p+u q):=by module
   rw[QM,this]
   exact diASL _ _ hr
  obtain ⟨x,⟨hx,n5⟩,bw,-⟩:=exGPP dp j8
   ((a4.isOIC hτ).inter Metric.isOpen_ball) (fc τ hτ hk) ∅ (by simp)
  obtain ⟨y,⟨hy,t6⟩,-,y7⟩:=exGPP dp j8
   ((a4.isOIC d5).inter Metric.isOpen_ball) (fc τ' d5 dl) {x}
   (by simpa using bw)
  have a7:=y7 x (QL x)
  show inner ℝ (u k) (faP S u W d (xτ τ))=inner ℝ (u k) (faP S u W d (xτ τ'))
  rw[←cq τ hτ x hx bw,←cq τ' d5 y hy a7.2.1,eq_comm,←Qh,
   ←ipSubR,
   faPS2 hd k5 i6 a7,inner_sum]
  refine QJ λ i hi↦ ?_
  rw[inner_sum]
  refine QJ λ j hj↦ ?_
  rw[ipSmR]
  by_cases bv:i=k
  ·subst bv;rw [ipComm,inC3L,mul_zero]
  by_cases hjk:j=k
  ·subst hjk;rw [ipComm,inC3R,mul_zero]
  by_cases a9:i=j
  ·subst a9;rw [cr3S,inner_zero_right,mul_zero]
  by_cases hW:W i j=0
  ·simp [hW]
  have:weC (u i) (u j) x y=0:=by
   by_contra h
   obtain ⟨t,b4,d7,α,β,hα,hβ,he⟩:=weCNZ h
   have e5:x+t•(y-x)∈Metric.ball (u k) r:=
    (Xr (u k) r).add_smul_sub_mem n5 t6 ⟨b4,d7⟩
   apply o9 e5
   simp only[Set.mem_iUnion]
   exact ⟨(i,j),mem_filter.2 ⟨mem_product.2 ⟨hi,hj⟩,a9,hW,bv,hjk⟩,
    by rw [he];exact meFCP a9 hα hβ⟩
  simp[this]
 ·
  intro τ hτ τ' d5 a5 i hi j hj a9 k9 g0 b hb n4 n3
  obtain ⟨a,p3,u8,rfl⟩:=a4.exT hτ hi hj a9
  obtain ⟨b',e77,e76,rfl⟩:=a4.exT d5 k9 g0 a9
  have o8:b=b':=by
   simp only[Finset.mem_insert,Finset.mem_singleton] at hb
   rcases hb with h | h | h
   ·exact absurd h n4
   ·exact absurd h n3
   ·exact h
  subst o8
  have a6:a≠b:=fun h=>a5 (by rw [h])
  have f0:i∈S:=a4.subset _ hτ (by simp)
  have e6:j∈S:=a4.subset _ hτ (by simp)
  have qe:=a4.vo3NZ2 a9 p3.symm u8.symm hτ
  have me:=a4.vo3NZ2 a9 n4.symm n3.symm d5
  have ho2:=a4.opS a9 p3 u8 n4 n3 a6 hτ d5
  have hN:cr32 (u i) (u j)≠0:=cr3NZ qe
  have mg:0< vol3 (u i) (u j) (cr32 (u i) (u j)):=vo3CP hN
  have mh:0< vol3 (u j) (u i) (cr32 (u j) (u i)):=
   vo3CP (by rw [cr3S2];exact ZO.2 hN)
  set P:=(S ×ˢ S).filter λ p:ι×ι ↦
   p.1≠p.2∧W p.1 p.2≠0∧({p.1,p.2}:Finset ι)≠{i,j}
  have hQ:IsClosed (⋃ p∈P,fC u {p.1,p.2}):=
   isClosed_biUnion_finset λ p _↦ isCFC u _
  have hmQ:u i+u j∉⋃ p∈P,fC u {p.1,p.2}:=by
   simp only[Set.mem_iUnion,XZ]
   intro p hp e5
   rw[mem_filter,mem_product] at hp
   obtain ⟨⟨h1,h2⟩,aq,hW,y7⟩:=hp
   exact a4.edMNM ⟨a9,_,hτ,by simp,by simp⟩ (d9 _ h1 _ h2 aq hW)
    y7 e5
  set O:=(⋃ p∈P,fC u {p.1,p.2})ᶜ ∩
   {w | 0< vol3 w (u j) (cr32 (u i) (u j))}∩{w | 0< vol3 (u i) w (cr32 (u i) (u j))} ∩
   {w | 0< vol3 w (u i) (cr32 (u j) (u i))}∩{w | 0< vol3 (u j) w (cr32 (u j) (u i))}
  have hO:IsOpen O:=
   (((hQ.isOpen_compl.inter (isOpen_lt Qm (coV3L _ _))).inter
    (isOpen_lt Qm (coV3M _ _))).inter
    (isOpen_lt Qm (coV3L _ _))).inter
    (isOpen_lt Qm (coV3M _ _))
  have hmO:u i+u j∈O:=by
   refine ⟨⟨⟨⟨hmQ,?_⟩,?_⟩,?_⟩,?_⟩
   ·show 0< vol3 (u i+u j) (u j) (cr32 (u i) (u j))
    have:vol3 (u i+u j) (u j) (cr32 (u i) (u j)) =
      vol3 (u i) (u j) (cr32 (u i) (u j)):=by
     simp only[vol3,PiLp.add_apply];ring
    rw[this];exact mg
   ·show 0< vol3 (u i) (u i+u j) (cr32 (u i) (u j))
    have:vol3 (u i) (u i+u j) (cr32 (u i) (u j)) =
      vol3 (u i) (u j) (cr32 (u i) (u j)):=by
     simp only[vol3,PiLp.add_apply];ring
    rw[this];exact mg
   ·show 0< vol3 (u i+u j) (u i) (cr32 (u j) (u i))
    have:vol3 (u i+u j) (u i) (cr32 (u j) (u i)) =
      vol3 (u j) (u i) (cr32 (u j) (u i)):=by
     simp only[vol3,PiLp.add_apply];ring
    rw[this];exact mh
   ·show 0< vol3 (u j) (u i+u j) (cr32 (u j) (u i))
    have:vol3 (u j) (u i+u j) (cr32 (u j) (u i)) =
      vol3 (u j) (u i) (cr32 (u j) (u i)):=by
     simp only[vol3,PiLp.add_apply];ring
    rw[this];exact mh
  obtain ⟨r,hr,o9⟩:=Metric.isOpen_iff.1 hO _ hmO
  have fc:∀c,c≠i→ c≠j→({i,j,c}:Finset ι)∈T →
    (inC u {i,j,c}∩Metric.ball (u i+u j) r).Nonempty:=by
   intro c hci hcj _
   set ε:=r/(2*(‖u c‖+1))
   have hε:0<ε:=by positivity
   refine ⟨(1:ℝ)•u i+(1:ℝ)•u j+ε•u c,
    meICT2 a9 hci.symm hcj.symm one_pos one_pos hε,?_⟩
   have:(1:ℝ)•u i+(1:ℝ)•u j+ε•u c=(u i+u j)+ε•u c:=by module
   rw[QM,this]
   exact diASL _ _ hr
  obtain ⟨x,⟨hx,n5⟩,bw,-⟩:=exGPP dp j8
   ((a4.isOIC hτ).inter Metric.isOpen_ball) (fc a p3 u8 hτ) ∅ (by simp)
  obtain ⟨y,⟨hy,t6⟩,-,y7⟩:=exGPP dp j8
   ((a4.isOIC d5).inter Metric.isOpen_ball) (fc b n4 n3 d5) {x}
   (by simpa using bw)
  have a7:=y7 x (QL x)
  have r0:∀t:ℝ,0≤ t→ t≤1→ x+t•(y-x)∈O:=fun t b4 d7 =>
   o9 ((Xr _ r).add_smul_sub_mem n5 t6 ⟨b4,d7⟩)
  have c6:faP S u W d y-faP S u W d x =
    (-(1/2)*W i j*weC (u i) (u j) x y)•cr32 (u i) (u j) +
    (-(1/2)*W j i*weC (u j) (u i) x y)•cr32 (u j) (u i):=by
   rw[faPS2 hd k5 i6 a7]
   rw[←doSS S f0 e6 ((-(1/2)*W i j*weC (u i) (u j) x y) •
     cr32 (u i) (u j)),
    ←doSS S e6 f0 ((-(1/2)*W j i*weC (u j) (u i) x y) •
     cr32 (u j) (u i)),←sum_add_distrib]
   refine Qa rfl λ i' k9↦ ?_
   rw[←sum_add_distrib]
   refine Qa rfl λ j' g0↦ ?_
   by_cases h1:i'=i∧j'=j
   ·obtain ⟨rfl,rfl⟩:=h1
    rw[Q5 ⟨rfl,rfl⟩,Qw (λ h↦ a9 h.1),add_zero]
   by_cases h2:i'=j∧j'=i
   ·obtain ⟨rfl,rfl⟩:=h2
    rw[Qw h1,Q5 ⟨rfl,rfl⟩,zero_add]
   rw[Qw h1,Qw h2,add_zero]
   by_cases p7:i'=j'
   ·subst p7;rw [cr3S,smul_zero]
   by_cases hW:W i' j'=0
   ·simp [hW]
   have:weC (u i') (u j') x y=0:=by
    by_contra h
    obtain ⟨t,b4,d7,α,β,hα,hβ,he⟩:=weCNZ h
    apply (r0 t b4 d7).1.1.1.1
    simp only[Set.mem_iUnion]
    exact ⟨(i',j'),mem_filter.2 ⟨mem_product.2 ⟨k9,g0⟩,p7,hW,
     paNO p7 h1 h2⟩,by rw [he];exact meFCP p7 hα hβ⟩
   simp[this]
  have hs8:∀t:ℝ,0≤ t→ t≤1 →
    0< vol3 (x+t•(y-x)) (u j) (cr32 (u i) (u j)) ∧
    0< vol3 (u i) (x+t•(y-x)) (cr32 (u i) (u j)):=
   λ t b4 d7↦ ⟨(r0 t b4 d7).1.1.1.2,(r0 t b4 d7).1.1.2⟩
  have hs9:∀t:ℝ,0≤ t→ t≤1 →
    0< vol3 (x+t•(y-x)) (u i) (cr32 (u j) (u i)) ∧
    0< vol3 (u j) (x+t•(y-x)) (cr32 (u j) (u i)):=
   λ t b4 d7↦ ⟨(r0 t b4 d7).1.2,(r0 t b4 d7).2⟩
  have bc:=((meICT a9 p3.symm u8.symm qe x).1 hx).2.2
  have zg:=((meICT a9 n4.symm n3.symm me y).1 hy).2.2
  have v9:∀z,vol3 (u j) (u i) z=-vol3 (u i) (u j) z:=fun z=>by unfold vol3;ring
  show faP S u W d (xτ {i,j,b})-faP S u W d (xτ {i,j,a}) =
   (-W i j)•orC (u i) (u j) (u b)
  rw[←cq _ hτ x hx bw,←cq _ d5 y hy a7.2.1,c6,k5 j i,cr3S2 (u i) (u j)]
  rcases me.lt_or_gt with fx | fw
  ·
   have hP4:0< vol3 (u i) (u j) (u a):=by
    by_contra h;push_neg at h;nlinarith [mul_nonneg_of_nonpos_of_nonpos h fx.le]
   have g2:0< vol3 (u i) (u j) x:=by
    rcases Xq.1 bc with h | h
    ·exact h.1
    ·exact absurd h.2 (ZL.2 hP4.le)
   have v5:vol3 (u i) (u j) y<0:=by
    rcases Xq.1 zg with h | h
    ·exact absurd h.2 (ZL.2 fx.le)
    ·exact h.1
   rw[weCEN g2 v5 hs8,
    weCEO (by rw [v9];linarith) (by rw [v9];linarith) hs9]
   unfold orC
   rw[Qw (ZL.2 fx.le),cr3S2 (u i) (u j)]
   module
  ·
   have hP3:vol3 (u i) (u j) (u a)<0:=by
    by_contra h;push_neg at h;nlinarith [Qd h fw.le]
   have g2:vol3 (u i) (u j) x<0:=by
    rcases Xq.1 bc with h | h
    ·exact absurd h.2 (ZL.2 hP3.le)
    ·exact h.1
   have v5:0< vol3 (u i) (u j) y:=by
    rcases Xq.1 zg with h | h
    ·exact h.1
    ·exact absurd h.2 (ZL.2 fw.le)
   rw[weCEO g2 v5 hs8,
    weCEN (by rw [v9];linarith) (by rw [v9];linarith) hs9]
   unfold orC
   rw[Q5 fw]
   module
end
end FanGradientExists
section FacetFrame
open scoped BigOperators Real
noncomputable section
open Classical Real
lemma exF {a:E3} (ha:‖a‖=1):∃e1 e2:E3,
  inner ℝ e1 a=0∧inner ℝ e2 a=0 ∧
  (∀x:E3,x=inner ℝ a x•a+inner ℝ e1 x•e1+inner ℝ e2 x•e2) ∧
  (∀x y:E3,vol3 a x y=inner ℝ e1 x*inner ℝ e2 y-inner ℝ e2 x*inner ℝ e1 y):=by
 obtain ⟨n,g8,i5,-⟩:=exOP a a
 set e:=‖n‖⁻¹•n with kq
 have b44:0<‖n‖:=normPos.2 g8
 have hE:inner ℝ e e=1:=by
  rw[ipSelf,kq,norm_smul,norm_inv,norm_norm,
   inv_mul_cancel₀ b44.ne'];norm_num
 have hP:inner ℝ a e=0:=by
  rw[kq,ipSmR,ipComm,i5,mul_zero]
 have hA:inner ℝ a a=1:=by rw [ipSelf,ha];norm_num
 have xk:inner ℝ e a=0:=by rw [ipComm];exact hP
 rw[inEC] at hE hP hA
 refine ⟨e,cr32 a e,xk,inC3L a e,λ x↦ ?_,λ x y↦ ?_⟩
 ·ext k
  simp only[PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,inEC]
  fin_cases k
  ·simp only [Fin.zero_eta,cr3AZ,cr3AO,
    cr3AT]
   linear_combination (-(x 0)*(e 0*e 0+e 1*e 1+e 2*e 2)+(e 0*x 0+e 1*x 1+e 2*x 2)*e 0)*hA +
    (-(x 0)+(a 0*x 0+a 1*x 1+a 2*x 2)*a 0)*hE +
    (x 0*(a 0*e 0+a 1*e 1+a 2*e 2)-(e 0*x 0+e 1*x 1+e 2*x 2)*a 0-(a 0*x 0+a 1*x 1+a 2*x 2)*e 0)*hP
  ·simp only [Fin.mk_one,cr3AZ,cr3AO,
    cr3AT]
   linear_combination (-(x 1)*(e 0*e 0+e 1*e 1+e 2*e 2)+(e 0*x 0+e 1*x 1+e 2*x 2)*e 1)*hA +
    (-(x 1)+(a 0*x 0+a 1*x 1+a 2*x 2)*a 1)*hE +
    (x 1*(a 0*e 0+a 1*e 1+a 2*e 2)-(e 0*x 0+e 1*x 1+e 2*x 2)*a 1-(a 0*x 0+a 1*x 1+a 2*x 2)*e 1)*hP
  ·simp only [Fin.reduceFinMk,cr3AZ,cr3AO,
    cr3AT]
   linear_combination (-(x 2)*(e 0*e 0+e 1*e 1+e 2*e 2)+(e 0*x 0+e 1*x 1+e 2*x 2)*e 2)*hA +
    (-(x 2)+(a 0*x 0+a 1*x 1+a 2*x 2)*a 2)*hE +
    (x 2*(a 0*e 0+a 1*e 1+a 2*e 2)-(e 0*x 0+e 1*x 1+e 2*x 2)*a 2-(a 0*x 0+a 1*x 1+a 2*x 2)*e 2)*hP
 ·simp only [inEC,cr3AZ,cr3AO,cr3AT,vol3]
  linear_combination (norm:=skip) (-(vol3 a x y))*hE+(vol3 e x y)*hP
  simp only[vol3];ring
def plC (e1 e2 x:E3):ℂ:=⟨inner ℝ e1 x,inner ℝ e2 x⟩
section Frame
variable {a e1 e2:E3}
 (hC:∀x:E3,x=inner ℝ a x•a+inner ℝ e1 x•e1+inner ℝ e2 x•e2)
 (hV:∀x y:E3,vol3 a x y=inner ℝ e1 x*inner ℝ e2 y-inner ℝ e2 x*inner ℝ e1 y)
include hC in
lemma frI (x y:E3):inner ℝ x y =
  inner ℝ a x*inner ℝ a y+inner ℝ e1 x*inner ℝ e1 y+inner ℝ e2 x*inner ℝ e2 y:=by
 conv_lhs=>rw [hC x]
 simp only[ipAddL,inner_smul_left,RCLike.conj_to_real]
include hC in
lemma plCNS (x:E3):‖plC e1 e2 x‖^2=‖x‖^2-inner ℝ a x^2:=by
 rw[Complex.sq_norm,Complex.normSq_apply,←ipSelf,frI hC x x]
 simp only[plC]
 ring
include hC in
lemma plCNO {x:E3} (hx:‖x‖=1):
  ‖plC e1 e2 x‖=√(1-inner ℝ a x^2):=by
 have:=plCNS hC x
 rw[hx,one_pow] at this
 rw[←this,Xg (normNN _)]
lemma plCRI (x:E3):
  ‖plC e1 e2 x‖*Real.cos (Complex.arg (plC e1 e2 x))=inner ℝ e1 x ∧
   ‖plC e1 e2 x‖*Real.sin (Complex.arg (plC e1 e2 x))=inner ℝ e2 x:=
 ⟨Complex.norm_mul_cos_arg _,Complex.norm_mul_sin_arg _⟩
include hV in
lemma siAS (x y:E3):
  Real.sin (Complex.arg (plC e1 e2 y)-Complex.arg (plC e1 e2 x)) *
   (‖plC e1 e2 x‖*‖plC e1 e2 y‖)=vol3 a x y:=by
 obtain ⟨h1,h2⟩:=plCRI (e1:=e1) (e2:=e2) x
 obtain ⟨h3,h4⟩:=plCRI (e1:=e1) (e2:=e2) y
 rw[hV,←h1,←h2,←h3,←h4,XH]
 ring
include hC in
lemma coAS (x y:E3):
  Real.cos (Complex.arg (plC e1 e2 y)-Complex.arg (plC e1 e2 x)) *
   (‖plC e1 e2 x‖*‖plC e1 e2 y‖)=inner ℝ x y-inner ℝ a x*inner ℝ a y:=by
 obtain ⟨h1,h2⟩:=plCRI (e1:=e1) (e2:=e2) x
 obtain ⟨h3,h4⟩:=plCRI (e1:=e1) (e2:=e2) y
 rw[frI hC x y,←h1,←h2,←h3,←h4,Real.cos_sub]
 ring
include hC in
lemma frE {v w:E3} (h0:inner ℝ a v=inner ℝ a w) (h1:inner ℝ e1 v=inner ℝ e1 w)
  (h2:inner ℝ e2 v=inner ℝ e2 w):v=w:=by
 rw[hC v,hC w,h0,h1,h2]
end Frame
end
end FacetFrame
section CircleOrder
open scoped BigOperators Real
noncomputable section
open Classical Real Finset
lemma exSE {ι:Type*} {N:Finset ι} (hN:N.Nonempty) (φ:ι→ℝ)
  (c9:Set.InjOn φ N):
  ∃e:ℕ→ι,(∀m< N.card,e m∈N) ∧
   (∀m< N.card,∀m'< N.card,m< m'→φ (e m)<φ (e m')) ∧
   (∀j∈N,∃m< N.card,e m=j):=by
 set s:=N.image φ with c82
 have hs:s.card=N.card:=Finset.card_image_of_injOn c9
 set f:=s.orderEmbOfFin hs
 have e5:∀m:Fin N.card,∃j∈N,φ j=f m:=fun m =>
  Finset.mem_image.1 (Finset.orderEmbOfFin_mem s hs m)
 choose g hgN hgφ using e5
 have b6:0< N.card:=Z8.2 hN
 refine ⟨λ m↦ if h:m< N.card then g ⟨m,h⟩ else g ⟨0,b6⟩,?_,?_,?_⟩
 ·intro m hm
  simp only[hm,dif_pos]
  exact hgN _
 ·intro m hm m' e8 c7
  simp only[hm,e8,dif_pos,hgφ]
  exact f.strictMono (Fin.mk_lt_mk.2 c7)
 ·intro j hj
  have:φ j∈Set.range f:=by
   rw[Finset.range_orderEmbOfFin]
   exact mem_image_of_mem φ hj
  obtain ⟨m,hm⟩:=this
  refine ⟨m,m.2,?_⟩
  simp only[m.2,dif_pos,Fin.eta]
  exact c9 (hgN m) hj (by rw [hgφ,hm])
lemma siPLP {x:ℝ} (h2:x≤2*π) (hs:0< Real.sin x):
  x<π:=by
 by_contra hc
 push_neg at hc
 have:=Real.sin_nonpos_of_nonpos_of_neg_pi_le (x:=x-2*π) (by linarith) (by linarith)
 rw[Real.sin_sub_two_pi] at this
 linarith
lemma siPLN {x:ℝ} (h0:x<0) (hs:0< Real.sin x):
  x< -π:=by
 have:=siPLP (x:=x+2*π) (by linarith)
  (by rwa [XT])
 linarith
lemma siPOL {x:ℝ} (h1:x< -π) (h2:-(2*π)< x):0< Real.sin x:=by
 rw[←XT]
 exact Ql (by linarith) (by linarith)
lemma ciC {ι:Type*} {N:Finset ι} (hN:N.Nonempty) (φ:ι→ℝ)
  (hφ:∀j∈N,-π<φ j∧φ j≤π) (c9:Set.InjOn φ N)
  (hn7:∀j∈N,∃b∈N,0< Real.sin (φ b-φ j) ∧
   ∀l∈N,¬(0< Real.sin (φ l-φ j)∧0< Real.sin (φ b-φ l))):
  ∃(k:ℕ) (e:ℕ→ι) (θ:ℕ→ℝ),VaG k θ∧(∀m< k,e m∈N) ∧
   (∀m< k,∀m'< k,e m=e m'→ m=m')∧(∀j∈N,∃m< k,e m=j) ∧
   (∀m< k,∃n:ℤ,θ m=φ (e ((m+1)%k))-φ (e m)+n*(2*π)) ∧
   (∀m< k,∀b∈N,0< Real.sin (φ b-φ (e m)) →
    (∀l∈N,¬(0< Real.sin (φ l-φ (e m))∧0< Real.sin (φ b-φ l))) →
     b=e ((m+1)%k)) ∧
   (∀ψ:ℝ,-π<ψ→ψ≤π→∃m< k,∃t:ℝ,0≤ t∧t≤θ m ∧
    ∃n:ℤ,ψ=φ (e m)+t+n*(2*π)):=by
 obtain ⟨e,u7,s9,ea⟩:=exSE hN φ c9
 set k:=N.card with d31
 have o7:0< k:=Z8.2 hN
 set F:ℕ→ℝ:=fun m=>φ (e m) with hF
 have ah:∀m< k,-π< F m∧F m≤π:=fun m hm=>hφ _ (u7 m hm)
 have hF4:∀m< k,∀m'< k,m≤ m'→ F m≤ F m':=by
  intro m hm m' e8 d6
  rcases d6.lt_or_eq with h | h
  ·exact (s9 m hm m' e8 h).le
  ·rw [h]
 have vo:∀m< k,∀m'< k,e m=e m'→ m=m':=by
  intro m hm m' e8 he
  by_contra a5
  rcases Wc a5 with h | h
  ·have:=s9 m hm m' e8 h;rw [he] at this;exact Q4 _ this
  ·have:=s9 m' e8 m hm h;rw [he] at this;exact Q4 _ this
 have hsl:∀m< k,(m+1)%k< k:=fun m _=>Zx _ o7
 have key:∀m< k,∀b∈N,0< Real.sin (φ b-φ (e m)) →
   (∀l∈N,¬(0< Real.sin (φ l-φ (e m))∧0< Real.sin (φ b-φ l))) →
    b=e ((m+1)%k):=by
  intro m hm b hb o6 ff
  obtain ⟨m',e8,rfl⟩:=ea b hb
  have e66:m'≠m:=by
   rintro rfl;simp at o6
  by_contra a5
  have iw:m'≠(m+1)%k:=fun h=>a5 (by rw [h])
  apply ff (e ((m+1)%k)) (u7 _ (hsl m hm))
  have fq:=ah m' e8
  have dm:=ah m hm
  rcases Zm (m+1) k with c7 | z7
  ·rw [Qf c7] at iw ⊢
   have uh:=ah (m+1) c7
   have hjn:F m< F (m+1):=s9 m hm (m+1) c7 (by omega)
   rcases Wc iw with h1 | h1
   ·
    have h2:m'< m:=by omega
    have n3:F m'< F m:=s9 m' e8 m hm h2
    have hd:=siPLN (x:=F m'-F m) (by linarith) o6
    refine ⟨Ql (by linarith) (by linarith),
     siPOL (by linarith) (by linarith)⟩
   ·have m7:F (m+1)< F m':=s9 (m+1) c7 m' e8 h1
    have hd:=siPLP (x:=F m'-F m) (by linarith) o6
    exact ⟨Ql (by linarith) (by linarith),
     Ql (by linarith) (by linarith)⟩
  ·have z1:m+1=k:=by omega
   rw[z1,Nat.mod_self] at iw ⊢
   have h0:=ah 0 o7
   have h2:0< m':=Nat.pos_of_ne_zero iw
   have h3:m'< m:=by omega
   have m7:F 0< F m':=s9 0 o7 m' e8 h2
   have n3:F m'< F m:=s9 m' e8 m hm h3
   have hd:=siPLN (x:=F m'-F m) (by linarith) o6
   exact ⟨siPOL (by linarith) (by linarith),
    Ql (by linarith) (by linarith)⟩
 set θ:ℕ→ℝ:=fun m=>if m+1< k then F (m+1)-F m else F 0-F m+2*π with hθ
 have we:∀m< k,∃n:ℤ,θ m=φ (e ((m+1)%k))-φ (e m)+n*(2*π):=by
  intro m hm
  rcases Zm (m+1) k with c7 | z7
  ·refine ⟨0,?_⟩
   simp only[hθ,c7,if_true,Qf c7,hF];simp
  ·refine ⟨1,?_⟩
   have z1:m+1=k:=by omega
   simp only[hθ,z1,Nat.mod_self,hF];simp
 have b15:∀m< k,0< Real.sin (θ m):=by
  intro m hm
  obtain ⟨b,hb,o6,ff⟩:=hn7 (e m) (u7 m hm)
  have hbe:=key m hm b hb o6 ff
  obtain ⟨n,hn⟩:=we m hm
  rw[hn,←hbe,Real.sin_add_int_mul_two_pi]
  exact o6
 have tx:∀m< k,0<θ m∧θ m≤2*π:=by
  intro m hm
  rcases Zm (m+1) k with c7 | z7
  ·have:=s9 m hm (m+1) c7 (by omega)
   have h1:=ah m hm
   have h2:=ah (m+1) c7
   simp only[hθ,c7,if_true]
   constructor<;>linarith
  ·have:=hF4 0 o7 m hm (Nat.zero_le _)
   have h1:=ah m hm
   have h2:=ah 0 o7
   simp only[hθ,show ¬(m+1< k) by omega,if_false]
   constructor<;>linarith
 have qu:∀m< k,θ m<π:=fun m hm =>
  siPLP (tx m hm).2 (b15 m hm)
 have c6:∑m∈range k,θ m=2*π:=by
  obtain ⟨k',dl⟩:∃k',k=k'+1:=⟨k-1,by omega⟩
  rw[dl,sum_range_succ]
  have h1:∑m∈range k',θ m=∑m∈range k',(F (m+1)-F m):=by
   refine Qa rfl λ m hm↦ ?_
   have:m+1< k:=by rw [dl];simp at hm;omega
   simp only[hθ,this,if_true]
  rw[h1,Finset.sum_range_sub]
  simp only[hθ,show ¬(k'+1< k) by omega,if_false]
  ring
 have hk3:3≤ k:=by
  by_contra hc
  push_neg at hc
  have:∑m∈range k,θ m<∑m∈range k,π:=
   Finset.sum_lt_sum_of_nonempty (by simp;omega) λ m hm↦ qu m (mem_range.1 hm)
  rw[c6,sum_const,Finset.card_range,nsmul_eq_mul] at this
  have hk2:(k:ℝ)≤2:=by exact_mod_cast (by omega:k≤2)
  nlinarith[X8]
 refine ⟨k,e,θ,⟨hk3,λ m hm↦ (tx m hm).1,qu,c6⟩,u7,vo,ea,we,key,
  ?_⟩
 intro ψ hψ1 hψ2
 have h0:=ah 0 o7
 by_cases yt:ψ< F 0
 ·refine ⟨k-1,by omega,ψ+2*π-F (k-1),?_,?_,-1,by push_cast;ring⟩
  ·have:=ah (k-1) (by omega);linarith
  ·simp only [hθ,show ¬(k-1+1< k) by omega,if_false]
   linarith
 ·push_neg at yt
  set A:=(range k).filter (λ m↦ F m≤ψ) with hA
  have qk:A.Nonempty:=⟨0,by simp [hA,o7,yt]⟩
  set m:=A.max' qk with d18
  have kh:m∈A:=A.max'_mem qk
  simp only[hA,mem_filter,mem_range] at kh
  refine ⟨m,kh.1,ψ-F m,by linarith [kh.2],?_,0,by push_cast;ring⟩
  rcases Zm (m+1) k with c7 | z7
  ·simp only [hθ,c7,if_true]
   have:¬(F (m+1)≤ψ):=by
    intro h
    have:m+1∈A:=by simp [hA,c7,h]
    have:=A.le_max' _ this
    omega
   push_neg at this
   linarith
  ·simp only [hθ,show ¬(m+1< k) by omega,if_false]
   linarith
end
end CircleOrder
section FanLink
open scoped BigOperators Real
noncomputable section
open Classical Real Finset
variable {ι:Type*} {S:Finset ι} {u:ι→ E3} {T:Finset (Finset ι)}
lemma vol3_self_mid' (a c:E3):vol3 a a c=0:=by unfold vol3;ring
lemma vol3_self_right' (a b:E3):vol3 a b b=0:=by unfold vol3;ring
lemma vol3_self_out' (a b:E3):vol3 a b a=0:=by unfold vol3;ring
lemma SF.inSLO (a4:SF S u T)
  (hu:∀i∈S,‖u i‖=1) {i j:ι} (a9:FaE T i j):inner ℝ (u i) (u j)^2<1:=by
 obtain ⟨a5,τ,hτ,g9,o0⟩:=a9
 exact a4.inSLO2 hu hτ g9 o0 a5
lemma neOV3 {a b c:E3} (h:0< vol3 a b c):a≠b∧a≠c∧b≠c:=by
 refine ⟨?_,?_,?_⟩<;>rintro rfl
 ·rw [vol3_self_mid'] at h;exact Q4 _ h
 ·rw [vol3_self_out'] at h;exact Q4 _ h
 ·rw [vol3_self_right'] at h;exact Q4 _ h
lemma neIOV {i j b:ι} (h:0< vol3 (u i) (u j) (u b)):i≠j∧i≠b∧j≠b:=by
 obtain ⟨h1,h2,h3⟩:=neOV3 h
 exact ⟨λ e↦ h1 (by rw [e]),λ e↦ h2 (by rw [e]),λ e↦ h3 (by rw [e])⟩
lemma SF.exN (a4:SF S u T) (hu:∀i∈S,‖u i‖=1)
  {i j:ι} (a9:FaE T i j):
  ∃b,({i,j,b}:Finset ι)∈T∧0< vol3 (u i) (u j) (u b):=by
 have hc:=a4.inSLO hu a9
 obtain ⟨a5,τ,hτ,g9,o0⟩:=a9
 have hi:=a4.subset τ hτ g9
 have hj:=a4.subset τ hτ o0
 set n:=-cr32 (u i) (u j) with fd
 have hn:n≠0:=by
  intro h0
  have h1:cr32 (u i) (u j)=0:=neg_eq_zero.1 h0
  have h2:=noC3S (u i) (u j)
  rw[h1,hu i hi,hu j hj,norm_zero] at h2
  nlinarith
 have j5:inner ℝ (u i) n=0:=by
  rw[fd,inner_neg_right,ipComm,inC3L,neg_zero]
 have j4:inner ℝ (u j) n=0:=by
  rw[fd,inner_neg_right,ipComm,inC3R,neg_zero]
 obtain ⟨τ',d5,x5,w9,b,ba,hb⟩:=
  a4.exCOS hτ g9 o0 a5 hn j5 j4
 have hv:0< vol3 (u i) (u j) (u b):=by
  rw[fd,inner_neg_right,ipComm,inC3] at hb
  linarith
 obtain ⟨-,n4,n3⟩:=neIOV hv
 obtain ⟨a,p3,u8,rfl⟩:=a4.exT d5 x5 w9 a5
 have gw:b=a:=by
  simp only[Finset.mem_insert,Finset.mem_singleton] at ba
  rcases ba with h | h | h
  ·exact absurd h.symm n4
  ·exact absurd h.symm n3
  ·exact h
 subst gw
 exact ⟨b,d5,hv⟩
lemma SF.noB (a4:SF S u T) {i j b l:ι}
  (hτ:({i,j,b}:Finset ι)∈T) (hv:0< vol3 (u i) (u j) (u b)) (hl:FaE T i l)
  (h1:0< vol3 (u i) (u j) (u l)) (h2:0< vol3 (u i) (u l) (u b)):False:=by
 obtain ⟨a9,vd,gp⟩:=neIOV hv
 set D:=vol3 (u i) (u j) (u b)
 set V':=vol3 (u l) (u j) (u b)
 set ε:=D/(2*(|V'|+1)) with qv
 have hε:0<ε:=by positivity
 have hεV:ε*|V'| ≤ D/2:=by
  rw[qv,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith[Qj V']
 set z:=(1:ℝ)•u i+ε•u l with m6
 have hz:z∈inC u {i,j,b}:=by
  rw[meICT a9 vd gp hv.ne']
  refine ⟨Q8 ?_ hv,Q8 ?_ hv,Q8 ?_ hv⟩
  ·rw [m6,vo3CL]
   have:=Zh V'
   nlinarith
  ·rw [m6,vo3CM,vol3_self_mid']
   nlinarith
  ·rw [m6,vo3CR,vol3_self_out']
   nlinarith
 exact a4.noMEO hτ hz hl (meFCP hl.1 zero_le_one hε.le)
theorem SF.exLA (a4:SF S u T) (hu:∀i∈S,‖u i‖=1)
  (e9:∀i∈S,∃τ∈T,i∈τ) {i:ι} (hi:i∈S):
  ∃(k:ℕ) (e:ℕ→ι) (θ:ℕ→ℝ),VaG k θ ∧
   (∀m< k,e m∈S.erase i) ∧
   (∀m< k,∀m'< k,e m=e m'→ m=m') ∧
   (∀m< k,inner ℝ (u i) (u (e m))^2<1) ∧
   (∀m< k,Real.sin (θ m)*(√(1-inner ℝ (u i) (u (e m))^2) *
    √(1-inner ℝ (u i) (u (e ((m+1)%k)))^2)) =
     vol3 (u i) (u (e m)) (u (e ((m+1)%k)))) ∧
   (∀m< k,Real.cos (θ m)*(√(1-inner ℝ (u i) (u (e m))^2) *
    √(1-inner ℝ (u i) (u (e ((m+1)%k)))^2)) =
     inner ℝ (u (e m)) (u (e ((m+1)%k))) -
      inner ℝ (u i) (u (e m))*inner ℝ (u i) (u (e ((m+1)%k)))) ∧
   (∀m< k,({i,e m,e ((m+1)%k)}:Finset ι)∈T) ∧
   (∀m< k,0< vol3 (u i) (u (e m)) (u (e ((m+1)%k)))) ∧
   (∀j b,({i,j,b}:Finset ι)∈T→0< vol3 (u i) (u j) (u b) →
    ∃m< k,e m=j∧e ((m+1)%k)=b) ∧
   (∀x:E3,∃m< k,∃γ α β:ℝ,0≤α∧0≤β ∧
    x=γ•u i+α•u (e m)+β•u (e ((m+1)%k))):=by
 obtain ⟨e1,e2,nh,ng,hC,hV⟩:=exF (hu i hi)
 have m5:inner ℝ (u i) (u i)=1:=by
  rw[ipSelf,hu i hi];norm_num
 set N:=S.filter (λ j↦ FaE T i j) with xl
 have w7:∀{j},j∈N↔j∈S∧FaE T i j:=by intro j;simp [xl]
 set z:ι→ℂ:=fun j=>plC e1 e2 (u j) with m6
 set φ:ι→ℝ:=fun j=>Complex.arg (z j) with ji
 have n9:∀j∈N,inner ℝ (u i) (u j)^2<1:=fun j hj =>
  a4.inSLO hu (w7.1 hj).2
 have jm:∀j∈N,‖z j‖=√(1-inner ℝ (u i) (u j)^2):=fun j hj =>
  plCNO hC (hu j (w7.1 hj).1)
 have eg:∀j∈N,0<‖z j‖:=fun j hj=>by
  rw[jm j hj];exact QS.2 (by linarith [n9 j hj])
 have ti:∀j l,Real.sin (φ l-φ j)*(‖z j‖*‖z l‖)=vol3 (u i) (u j) (u l):=
  λ j l↦ siAS hV (u j) (u l)
 have b80:∀j l,Real.cos (φ l-φ j)*(‖z j‖*‖z l‖) =
   inner ℝ (u j) (u l)-inner ℝ (u i) (u j)*inner ℝ (u i) (u l):=
  λ j l↦ coAS hC (u j) (u l)
 have am:∀j∈N,∀l∈N,(0< Real.sin (φ l-φ j)↔0< vol3 (u i) (u j) (u l)):=by
  intro j hj l hl
  rw[←ti j l]
  have:=mulPos (eg j hj) (eg l hl)
  exact (mul_pos_iff_of_pos_right this).symm
 have hN1:N.Nonempty:=by
  obtain ⟨τ,hτ,g9⟩:=e9 i hi
  obtain ⟨p,q,gm,-,-,rfl⟩:=a4.exTO hτ g9
  exact ⟨p,w7.2 ⟨a4.subset _ hτ (by simp),gm.symm,_,hτ,by simp,by simp⟩⟩
 have hφr:∀j∈N,-π<φ j∧φ j≤π:=fun j _ =>
  ⟨XL _,Wu _⟩
 have c9:Set.InjOn φ N:=by
  intro j hj l hl a87
  by_contra hjl
  have gr:=w7.1 hj
  have hlN:=w7.1 hl
  set r:=‖z l‖/‖z j‖ with ka
  have hr:0< r:=Q8 (eg l hl) (eg j hj)
  obtain ⟨dm,hj2⟩:=plCRI (e1:=e1) (e2:=e2) (u j)
  obtain ⟨pf,uw⟩:=plCRI (e1:=e1) (e2:=e2) (u l)
  have nw:Complex.arg (plC e1 e2 (u l))=Complex.arg (plC e1 e2 (u j)):=
   a87.symm
  have hzj:‖plC e1 e2 (u j)‖≠0:=(eg j hj).ne'
  have gl:inner ℝ e1 (u l)=r*inner ℝ e1 (u j):=by
   rw[←dm,←pf,nw];simp only [ka,m6];field_simp
  have fi:inner ℝ e2 (u l)=r*inner ℝ e2 (u j):=by
   rw[←hj2,←uw,nw];simp only [ka,m6];field_simp
  set γ:=inner ℝ (u i) (u l)-r*inner ℝ (u i) (u j) with hγ
  have u5:u l=γ•u i+r•u j:=by
   apply frE hC
   ·simp only [ipAddR,ipSmR,m5,hγ];ring
   ·simp only [ipAddR,ipSmR,nh,gl];ring
   ·simp only [ipAddR,ipSmR,ng,fi];ring
  obtain ⟨a9,τ,hτ,g9,o0⟩:=gr.2
  obtain ⟨hil,σ,hσ,pl,hlσ⟩:=hlN.2
  by_cases jk:0≤γ
  ·apply a4.raNMF ⟨σ,hσ,hlσ⟩ hτ (B:={i,j})
    (by intro x hx;simp at hx;rcases hx with rfl | rfl<;>assumption)
    (by simp;exact ⟨hil.symm,Ne.symm hjl⟩)
   rw[u5]
   exact meFCP a9 jk hr.le
  ·push_neg at jk
   apply a4.raNMF ⟨τ,hτ,o0⟩ hσ (B:={i,l})
    (by intro x hx;simp at hx;rcases hx with rfl | rfl<;>assumption)
    (by simp;exact ⟨a9.symm,hjl⟩)
   have:u j=(-γ/r)•u i+(1/r)•u l:=by
    rw[u5,smul_add,smul_smul,smul_smul,←ZA,←add_smul]
    field_simp
    simp
   rw[this]
   exact meFCP hil (Qy (by linarith) hr.le) (by positivity)
 have pw:∀{j b},({i,j,b}:Finset ι)∈T→0< vol3 (u i) (u j) (u b)→ j∈N∧b∈N:=by
  intro j b hT hv
  obtain ⟨a9,vd,-⟩:=neIOV hv
  exact ⟨w7.2 ⟨a4.subset _ hT (by simp),a9,_,hT,by simp,by simp⟩,
   w7.2 ⟨a4.subset _ hT (by simp),vd,_,hT,by simp,by simp⟩⟩
 have ff:∀{j b},({i,j,b}:Finset ι)∈T→0< vol3 (u i) (u j) (u b) →
   ∀l∈N,¬(0< Real.sin (φ l-φ j)∧0< Real.sin (φ b-φ l)):=by
  intro j b hT hv l hl ⟨h1,h2⟩
  obtain ⟨gr,jd⟩:=pw hT hv
  exact a4.noB hT hv (w7.1 hl).2 ((am j gr l hl).1 h1)
   ((am l hl b jd).1 h2)
 have uf:∀j∈N,∃b∈N,0< Real.sin (φ b-φ j) ∧
   ∀l∈N,¬(0< Real.sin (φ l-φ j)∧0< Real.sin (φ b-φ l)):=by
  intro j hj
  obtain ⟨b,ab,dr⟩:=a4.exN hu (w7.1 hj).2
  have hb:=(pw ab dr).2
  exact ⟨b,hb,(am j hj b hb).2 dr,ff ab dr⟩
 obtain ⟨k,e,θ,e7,u7,vo,ea,jb,ph,qo⟩:=
  ciC hN1 φ hφr c9 uf
 have o7:0< k:=by have:=e7.three_le;omega
 have nb:∀m< k,e ((m+1)%k)∈N:=fun m _=>u7 _ (Zx _ o7)
 have tg:∀m< k,({i,e m,e ((m+1)%k)}:Finset ι)∈T ∧
   0< vol3 (u i) (u (e m)) (u (e ((m+1)%k))):=by
  intro m hm
  have hj:=u7 m hm
  obtain ⟨b,ab,dr⟩:=a4.exN hu (w7.1 hj).2
  have hb:=(pw ab dr).2
  have:=ph m hm b hb ((am _ hj b hb).2 dr) (ff ab dr)
  rw[←this]
  exact ⟨ab,dr⟩
 refine ⟨k,e,θ,e7,?_,vo,λ m hm↦ n9 _ (u7 m hm),?_,?_,
  λ m hm↦ (tg m hm).1,λ m hm↦ (tg m hm).2,?_,?_⟩
 ·intro m hm
  obtain ⟨h1,h2⟩:=w7.1 (u7 m hm)
  exact QW.2 ⟨h2.1.symm,h1⟩
 ·intro m hm
  obtain ⟨n,hn⟩:=jb m hm
  rw[hn,Real.sin_add_int_mul_two_pi,←jm _ (u7 m hm),←jm _ (nb m hm)]
  exact ti _ _
 ·intro m hm
  obtain ⟨n,hn⟩:=jb m hm
  rw[hn,Real.cos_add_int_mul_two_pi,←jm _ (u7 m hm),←jm _ (nb m hm)]
  exact b80 _ _
 ·intro j b hT hv
  obtain ⟨gr,jd⟩:=pw hT hv
  obtain ⟨m,hm,rfl⟩:=ea j gr
  exact ⟨m,hm,rfl,(ph m hm b jd ((am _ gr _ jd).2 hv) (ff hT hv)).symm⟩
 ·intro x
  by_cases g2:plC e1 e2 x=0
  ·refine ⟨0,o7,inner ℝ (u i) x,0,0,Xv _,Xv _,?_⟩
   have h1:inner ℝ e1 x=0:=by
    have:=congrArg Complex.re g2;simpa [plC] using this
   have h2:inner ℝ e2 x=0:=by
    have:=congrArg Complex.im g2;simpa [plC] using this
   apply frE hC
   ·simp only [ipAddR,ipSmR,m5];ring
   ·simp only [ipAddR,ipSmR,nh,h1];ring
   ·simp only [ipAddR,ipSmR,ng,h2];ring
  ·set ψ:=Complex.arg (plC e1 e2 x) with c04
   obtain ⟨m,hm,t,b4,htθ,n,hψ⟩:=
    qo ψ (XL _) (Wu _)
   have pk:=u7 m hm
   have gp:=nb m hm
   obtain ⟨n',kf⟩:=jb m hm
   have hθ0:=e7.pos m hm
   have hθπ:=e7.lt_pi m hm
   have hθs:0< Real.sin (θ m):=Ql hθ0 hθπ
   have dd:0≤ Real.sin t:=Xb b4 (by linarith)
   have e64:0≤ Real.sin (θ m-t):=
    Xb (by linarith) (by linarith)
   have hza:=eg _ pk
   have og:=eg _ gp
   set W:=‖plC e1 e2 x‖ with hW
   have xd:0≤ W:=normNN _
   set α:=W*Real.sin (θ m-t)/(Real.sin (θ m)*‖z (e m)‖) with hα
   set β:=W*Real.sin t/(Real.sin (θ m)*‖z (e ((m+1)%k))‖) with hβ
   refine ⟨m,hm,inner ℝ (u i) x-α*inner ℝ (u i) (u (e m)) -
    β*inner ℝ (u i) (u (e ((m+1)%k))),α,β,by positivity,by positivity,?_⟩
   obtain ⟨da,en⟩:=plCRI (e1:=e1) (e2:=e2) x
   obtain ⟨v1,x6⟩:=plCRI (e1:=e1) (e2:=e2) (u (e m))
   obtain ⟨fq,fp⟩:=plCRI (e1:=e1) (e2:=e2) (u (e ((m+1)%k)))
   have yu:ψ=(φ (e m)+t)+n*(2*π):=by rw [hψ]
   have yv:φ (e ((m+1)%k))=(φ (e m)+θ m)+((-n':ℤ):ℝ)*(2*π):=by
    rw[kf];push_cast;ring
   have hcψ:Real.cos ψ=Real.cos (φ (e m)+t):=by
    rw[yu,Real.cos_add_int_mul_two_pi]
   have hsψ:Real.sin ψ=Real.sin (φ (e m)+t):=by
    rw[yu,Real.sin_add_int_mul_two_pi]
   have pr:Real.cos (φ (e ((m+1)%k)))=Real.cos (φ (e m)+θ m):=by
    rw[yv,Real.cos_add_int_mul_two_pi]
   have o6:Real.sin (φ (e ((m+1)%k)))=Real.sin (φ (e m)+θ m):=by
    rw[yv,Real.sin_add_int_mul_two_pi]
   apply frE hC
   ·simp only [ipAddR,ipSmR,m5];ring
   ·simp only [ipAddR,ipSmR,nh]
    rw[←da,←v1,←fq]
    simp only[ji,m6] at pr
    rw[hcψ,pr,hα,hβ]
    field_simp
    rw[Real.cos_add,Real.cos_add,XH]
    ring
   ·simp only [ipAddR,ipSmR,ng]
    rw[←en,←x6,←fp]
    simp only[ji,m6] at o6
    rw[hsψ,o6,hα,hβ]
    field_simp
    rw[Real.sin_add,Real.sin_add,XH]
    ring
lemma suR3 {P:Finset (ι×ι×ι)} (key:ι→ℕ)
  (os:∀t∈P,(t.2.1,t.2.2,t.1)∈P)
  (aw:∀t∈P,key t.1≠key t.2.1∧key t.1≠key t.2.2∧key t.2.1≠key t.2.2)
  (F:ι→ι→ι→ℝ):
  ∑t∈P,F t.1 t.2.1 t.2.2 =
   ∑t∈P.filter (λ t↦ key t.1< key t.2.1∧key t.1< key t.2.2),
    (F t.1 t.2.1 t.2.2+F t.2.1 t.2.2 t.1+F t.2.2 t.1 t.2.1):=by
 set Q:=P.filter (λ t↦ key t.1< key t.2.1∧key t.1< key t.2.2) with hQ
 set B:=P.filter (λ t↦ key t.2.2< key t.1∧key t.2.2< key t.2.1) with hB
 set C:=P.filter (λ t↦ key t.2.1< key t.1∧key t.2.1< key t.2.2) with hC
 have tl:∀t∈P,(t.2.2,t.1,t.2.1)∈P:=fun t ht=>os _ (os t ht)
 have mm:(P.filter (λ t↦ ¬(key t.1< key t.2.1∧key t.1< key t.2.2))).filter
   (λ t↦ key t.2.2< key t.1∧key t.2.2< key t.2.1)=B:=by
  rw[XR]
  refine XX λ t ht↦ ?_
  constructor
  ·exact λ h↦ h.2
  ·intro h;exact ⟨λ h'↦ by omega,h⟩
 have hC':(P.filter (λ t↦ ¬(key t.1< key t.2.1∧key t.1< key t.2.2))).filter
   (λ t↦ ¬(key t.2.2< key t.1∧key t.2.2< key t.2.1))=C:=by
  rw[XR]
  refine XX λ t ht↦ ?_
  obtain ⟨h1,h2,h3⟩:=aw t ht
  constructor
  ·intro ⟨ha,hb⟩;omega
  ·intro h;omega
 have et:∑t∈P,F t.1 t.2.1 t.2.2 =
   ∑t∈Q,F t.1 t.2.1 t.2.2+∑t∈B,F t.1 t.2.1 t.2.2+∑t∈C,F t.1 t.2.1 t.2.2:=by
  rw[←ZT P
   (λ t↦ key t.1< key t.2.1∧key t.1< key t.2.2),
   ←ZT
   (P.filter (λ t↦ ¬(key t.1< key t.2.1∧key t.1< key t.2.2)))
   (λ t↦ key t.2.2< key t.1∧key t.2.2< key t.2.1),mm,hC',ZA]
 have hBQ:∑t∈B,F t.1 t.2.1 t.2.2=∑t∈Q,F t.2.1 t.2.2 t.1:=by
  symm
  refine W1 (λ t↦ (t.2.1,t.2.2,t.1)) (λ t↦ (t.2.2,t.1,t.2.1))
   ?_ ?_ ?_ ?_ ?_
  ·intro t ht
   simp only[hQ,hB,mem_filter] at ht ⊢
   exact ⟨os t ht.1,ht.2⟩
  ·intro t ht
   simp only[hQ,hB,mem_filter] at ht ⊢
   exact ⟨tl t ht.1,ht.2⟩
  ·intro t _;rfl
  ·intro t _;rfl
  ·intro t _;rfl
 have hCQ:∑t∈C,F t.1 t.2.1 t.2.2=∑t∈Q,F t.2.2 t.1 t.2.1:=by
  symm
  refine W1 (λ t↦ (t.2.2,t.1,t.2.1)) (λ t↦ (t.2.1,t.2.2,t.1))
   ?_ ?_ ?_ ?_ ?_
  ·intro t ht
   simp only[hQ,hC,mem_filter] at ht ⊢
   exact ⟨tl t ht.1,ht.2.2,ht.2.1⟩
  ·intro t ht
   simp only[hQ,hC,mem_filter] at ht ⊢
   exact ⟨os t ht.1,ht.2.2,ht.2.1⟩
  ·intro t _;rfl
  ·intro t _;rfl
  ·intro t _;rfl
 rw[et,hBQ,hCQ,←sum_add_distrib,←sum_add_distrib]
theorem SF.exL (a4:SF S u T) (hu:∀i∈S,‖u i‖=1)
  (e9:∀i∈S,∃τ∈T,i∈τ):
  ∃(k:ι→ℕ) (nbr:ι→ℕ→ι) (θ:ι→ℕ→ℝ) (T':Finset (ι×ι×ι)),
   (∀i∈S,VaG (k i) (θ i))∧LiD S u k nbr θ T' ∧
   (∀i∈S,∀m< k i,nbr i m∈S.erase i) ∧
   (∀i∈S,∀m< k i,∀m'< k i,nbr i m=nbr i m'→ m=m') ∧
   (∀i∈S,∀m< k i,({i,nbr i m,nbr i ((m+1)%k i)}:Finset ι)∈T) ∧
   (∀i∈S,∀m< k i,0< vol3 (u i) (u (nbr i m)) (u (nbr i ((m+1)%k i)))) ∧
   (∀i∈S,∀x:E3,∃m< k i,∃γ α β:ℝ,0≤α∧0≤β ∧
    x=γ•u i+α•u (nbr i m)+β•u (nbr i ((m+1)%k i))):=by
 rcases isEmpty_or_nonempty ι with hι | hι
 ·refine ⟨λ _↦ 0,λ i↦ (IsEmpty.false i).elim,λ _ _↦ 0,∅,?_,?_,?_,?_,?_,?_,
   ?_⟩<;>try (intro i;exact (IsEmpty.false i).elim)
  refine ⟨?_,?_,?_,?_,?_,?_⟩<;>try (intro i;exact (IsEmpty.false i).elim)
  ·intro F
   have hS:S=∅:=Finset.eq_empty_of_forall_notMem λ i↦ (IsEmpty.false i).elim
   simp[hS]
 have cn:=fun i (hi:i∈S)=>a4.exLA hu e9 hi
 choose! k nbr θ e7 e5 c9 n9 p5 ax g5 b6 ay gk using cn
 set key:ι→ℕ:=fun j=>if h:j∈S then (S.equivFin ⟨j,h⟩:ℕ) else 0 with ph
 have vb:∀a∈S,∀b∈S,key a=key b→ a=b:=by
  intro a ha b hb a6
  simp only[ph,ha,hb,dif_pos] at a6
  have:=S.equivFin.injective (Fin.ext a6)
  simpa using this
 set P:=(S ×ˢ S ×ˢ S).filter (λ t↦ ({t.1,t.2.1,t.2.2}:Finset ι)∈T ∧
  0< vol3 (u t.1) (u t.2.1) (u t.2.2)) with hP
 have go:∀{t:ι×ι×ι},t∈P↔({t.1,t.2.1,t.2.2}:Finset ι)∈T ∧
   0< vol3 (u t.1) (u t.2.1) (u t.2.2):=by
  intro t
  simp only[hP,mem_filter,mem_product]
  constructor
  ·exact λ h↦ h.2
  ·intro h
   exact ⟨⟨a4.subset _ h.1 (by simp),a4.subset _ h.1 (by simp),
    a4.subset _ h.1 (by simp)⟩,h⟩
 set T':=P.filter (λ t↦ key t.1< key t.2.1∧key t.1< key t.2.2) with hT'
 have hfP:∀F:ι→ι→ι→ℝ,
   ∑i∈S,∑m∈range (k i),F i (nbr i m) (nbr i ((m+1)%k i)) =
    ∑t∈P,F t.1 t.2.1 t.2.2:=by
  intro F
  rw[Finset.sum_sigma']
  refine Finset.sum_bij (λ a _↦ (a.1,nbr a.1 a.2,nbr a.1 ((a.2+1)%k a.1)))
   ?_ ?_ ?_ ?_
  ·intro a ha
   rw[Xo,mem_range] at ha
   exact go.2 ⟨g5 a.1 ha.1 a.2 ha.2,b6 a.1 ha.1 a.2 ha.2⟩
  ·intro a ha b hb a6
   rw[Xo,mem_range] at ha hb
   simp only[Prod.mk.injEq] at a6
   obtain ⟨h1,h2,-⟩:=a6
   obtain ⟨a1,a2⟩:=a
   obtain ⟨b1,b2⟩:=b
   simp only at h1 h2 ha hb
   subst h1
   have:=c9 a1 ha.1 a2 ha.2 b2 hb.2 h2
   subst this
   rfl
  ·intro t ht
   obtain ⟨hT,hv⟩:=go.1 ht
   have ha:t.1∈S:=a4.subset _ hT (by simp)
   obtain ⟨m,hm,h1,h2⟩:=ay t.1 ha t.2.1 t.2.2 hT hv
   refine ⟨⟨t.1,m⟩,Xo.2 ⟨ha,mem_range.2 hm⟩,?_⟩
   simp only[h1,h2]
  ·intro a _;rfl
 refine ⟨k,nbr,θ,T',e7,⟨n9,?_,p5,ax,?_,?_⟩,e5,c9,g5,b6,gk⟩
 ·intro i hi m hm
  exact (Ql ((e7 i hi).pos m hm) ((e7 i hi).lt_pi m hm)).ne'
 ·intro t ht
  obtain ⟨hT,hv⟩:=go.1 (mem_filter.1 ht).1
  obtain ⟨aj,ql,ij⟩:=neIOV hv
  exact ⟨a4.inSLO2 hu hT (by simp) (by simp) aj,
   a4.inSLO2 hu hT (by simp) (by simp) ql,
   a4.inSLO2 hu hT (by simp) (by simp) ij⟩
 ·intro F
  rw[hfP F]
  refine suR3 key ?_ ?_ F
  ·intro t ht
   obtain ⟨hT,hv⟩:=go.1 ht
   refine go.2 ⟨?_,?_⟩
   ·have:({t.2.1,t.2.2,t.1}:Finset ι)={t.1,t.2.1,t.2.2}:=by
     ext x;simp only [Finset.mem_insert,Finset.mem_singleton];tauto
    simpa only[this] using hT
   ·simpa only [vo3C] using hv
  ·intro t ht
   obtain ⟨hT,hv⟩:=go.1 ht
   obtain ⟨aj,ql,ij⟩:=neIOV hv
   have h1:t.1∈S:=a4.subset _ hT (by simp)
   have h2:t.2.1∈S:=a4.subset _ hT (by simp)
   have h3:t.2.2∈S:=a4.subset _ hT (by simp)
   exact ⟨λ h↦ aj (vb _ h1 _ h2 h),λ h↦ ql (vb _ h1 _ h3 h),
    λ h↦ ij (vb _ h2 _ h3 h)⟩
end
end FanLink
section RegularFan
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
namespace RegularFan
variable {ι:Type*} (S:Finset ι) (v:ι→ E3) (u:ι→ℝ)
def Feas (a:E3):Prop:=∀m∈S,inner ℝ a (v m)≤ u m
def act (a:E3):Finset ι:=S.filter (λ m↦ inner ℝ a (v m)=u m)
def Generic:Prop:=∀a:E3,LinearIndependent ℝ (λ m:act S v u a↦ v m)
def PoS:Prop:=∀d:E3,d≠0→∃m∈S,0< inner ℝ d (v m)
def cones:Finset (Finset ι):=
 S.powerset.filter (λ τ↦ τ.card=3∧∃a,Feas S v u a∧act S v u a=τ)
variable {S v u}
lemma acS2 (a:E3):act S v u a⊆S:=QR _ _
lemma meA {a:E3} {m:ι}:m∈act S v u a↔m∈S∧inner ℝ a (v m)=u m:=by
 simp[act]
lemma meCO {a:E3} (ha:Feas S v u a) (h3:(act S v u a).card=3):
  act S v u a∈cones S v u:=by
 simp only[cones,mem_filter,QG]
 exact ⟨acS2 a,h3,a,ha,rfl⟩
lemma caAL (m1:Generic S v u) (a:E3):(act S v u a).card≤3:=by
 have:=(m1 a).fintype_card_le_finrank
 simpa[finrank_euclideanSpace_fin] using this
lemma exP (A:Finset ι) (hA:A.card<3):
  ∃d:E3,d≠0∧∀m∈A,inner ℝ d (v m)=0:=by
 set K:Submodule ℝ E3:=Submodule.span ℝ ((A.image v:Finset E3):Set E3)
 have hK:K≠⊤:=by
  intro hK
  have h1:=finrank_span_finset_le_card (R:=ℝ) (A.image v)
  have h2:Set.finrank ℝ ((A.image v:Finset E3):Set E3)=3:=by
   unfold Set.finrank
   change Module.finrank ℝ K=3
   rw[hK,finrank_top,finrank_euclideanSpace_fin]
  have h3:=Finset.card_image_le (s:=A) (f:=v)
  omega
 have hKo:Kᗮ≠⊥:=fun h=>hK (Xj.1 h)
 obtain ⟨d,hd,m3⟩:=Za hKo
 refine ⟨d,m3,λ m hm↦ ?_⟩
 have sc:v m∈K:=Zr (by simp;exact ⟨m,hm,rfl⟩)
 rw[ipComm]
 exact Qx sc hd
lemma exD {A:Finset ι} (bs:LinearIndependent ℝ (λ m:A↦ v m)) {k:ι}
  (hk:k∈A):∃d:E3,inner ℝ d (v k)=1∧∀m∈A,m≠k→ inner ℝ d (v m)=0:=by
 set w:A→ E3:=fun m=> v m
 set K:Submodule ℝ E3:=Submodule.span ℝ (w '' {x | x≠⟨k,hk⟩})
 have cm:w ⟨k,hk⟩∉K:=bs.notMem_span_image (by simp)
 obtain ⟨y,hy,z,hz,eh⟩:=K.exists_add_mem_mem_orthogonal (v k)
 have cw:z≠0:=by
  rintro rfl
  apply cm
  simp only[add_zero] at eh
  change v k∈K
  rw[eh];exact hy
 have hzk:inner ℝ z (v k)=‖z‖^2:=by
  rw[eh,ipAddR,ipSelf,ipComm,
   Qx hy hz,zero_add]
 have hn:‖z‖^2≠0:=by positivity
 refine ⟨(‖z‖^2)⁻¹•z,?_,λ m hm z1↦ ?_⟩
 ·rw [ipSmL,hzk,inv_mul_cancel₀ hn]
 ·have sc:v m∈K:=Zr ⟨⟨m,hm⟩,by simpa using z1,rfl⟩
  rw[ipSmL,ipComm,Qx sc hz,
   mul_zero]
lemma evF {a d:E3} (ha:Feas S v u a)
  (hd:∀m∈act S v u a,inner ℝ d (v m)≤0):
  ∀ᶠ s in 𝓝[>] (0:ℝ),Feas S v u (a+s•d):=by
 unfold Feas
 rw[Qb]
 intro m hm
 have e7:∀s:ℝ,inner ℝ (a+s•d) (v m)=inner ℝ a (v m)+s*inner ℝ d (v m):=by
  intro s;rw [ipAddL,ipSmL]
 by_cases um:m∈act S v u a
 ·have e8:=(meA.1 um).2
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw[e7,e8]
  have:=hd m um
  have bg:(0:ℝ)< s:=hs
  nlinarith
 ·have c7:inner ℝ a (v m)< u m:=
   Qo (ha m hm) λ h↦ um (meA.2 ⟨hm,h⟩)
  have ht:Tendsto (λ s:ℝ↦ inner ℝ a (v m)+s*inner ℝ d (v m)) (𝓝[>] 0)
    (𝓝 (inner ℝ a (v m))):=by
   apply tendsto_nhdsWithin_of_tendsto_nhds
   have:Continuous (λ s:ℝ↦ inner ℝ a (v m)+s*inner ℝ d (v m)):=by fun_prop
   simpa using this.tendsto 0
  filter_upwards [ht.eventually_lt_const c7] with s hs
  rw[e7];exact hs.le
lemma tilt {a d:E3} (ha:Feas S v u a) (hd:∀m∈act S v u a,inner ℝ d (v m)=0)
  (b6:∃m∈S,0< inner ℝ d (v m)):
  ∃t:ℝ,Feas S v u (a+t•d)∧act S v u a⊆act S v u (a+t•d) ∧
   (act S v u a).card<(act S v u (a+t•d)).card:=by
 set Q:=S.filter (λ m↦ 0< inner ℝ d (v m))
 have hQ:Q.Nonempty:=by
  obtain ⟨m,hm,z3⟩:=b6;exact ⟨m,mem_filter.2 ⟨hm,z3⟩⟩
 obtain ⟨m0,z5,j2⟩:=Q.exists_min_image
  (λ m↦ (u m-inner ℝ a (v m))/inner ℝ d (v m)) hQ
 obtain ⟨us,b48⟩:=mem_filter.1 z5
 set t:=(u m0-inner ℝ a (v m0))/inner ℝ d (v m0)
 have e7:∀m,inner ℝ (a+t•d) (v m)=inner ℝ a (v m)+t*inner ℝ d (v m):=by
  intro m;rw [ipAddL,ipSmL]
 have b4:0≤ t:=Qy (by linarith [ha m0 us]) b48.le
 have z9:Feas S v u (a+t•d):=by
  intro m hm
  rw[e7]
  by_cases z3:0< inner ℝ d (v m)
  ·have:=j2 m (mem_filter.2 ⟨hm,z3⟩)
   rw[leDiv z3] at this
   linarith
  ·push_neg at z3
   nlinarith[ha m hm]
 have b7:act S v u a⊆act S v u (a+t•d):=by
  intro m hm
  obtain ⟨uq,kg⟩:=meA.1 hm
  refine meA.2 ⟨uq,?_⟩
  rw[e7,hd m hm,kg,mul_zero,add_zero]
 have b50:m0∈act S v u (a+t•d):=by
  refine meA.2 ⟨us,?_⟩
  rw[e7]
  simp only[t]
  field_simp
  ring
 have b49:m0∉act S v u a:=fun h=>by
  have:=hd m0 h;linarith
 refine ⟨t,z9,b7,Finset.card_lt_card ?_⟩
 exact (Finset.ssubset_iff_of_subset b7).2 ⟨m0,b50,b49⟩
theorem exCS (m1:Generic S v u) (f5:PoS S v) {a:E3}
  (ha:Feas S v u a) {B:Finset ι} (hB:B⊆act S v u a):
  ∃τ∈cones S v u,B⊆τ:=by
 suffices h:∀n,∀a,Feas S v u a→ B⊆act S v u a→ S.card-(act S v u a).card=n →
   ∃τ∈cones S v u,B⊆τ from h _ a ha hB rfl
 intro n
 induction n using Nat.strong_induction_on with
 | _ n ih =>
  intro a ha hB hn
  rcases (caAL m1 a).lt_or_eq with c7 | b9
  ·obtain ⟨d,m3,hd⟩:=exP (v:=v) (act S v u a) c7
   obtain ⟨t,z9,b7,m8⟩:=tilt ha hd (f5 d m3)
   have d6:=Zd (acS2 (S:=S) (v:=v) (u:=u) (a+t•d))
   exact ih _ (by omega) _ z9 (hB.trans b7) rfl
  ·exact ⟨_,meCO ha b9,hB⟩
lemma isCF (f5:PoS S v):IsCompact {a | Feas S v u a}:=by
 apply Metric.isCompact_of_isClosed_isBounded
 ·have:{a | Feas S v u a}=⋂ m∈S,{a:E3 | inner ℝ a (v m)≤ u m}:=by
   ext a;simp [Feas]
  rw[this]
  exact isClosed_biInter λ m _↦ isClosed_le (by fun_prop) Qm
 ·set g:E3→ℝ:=fun d=>∑m∈S,max 0 (inner ℝ d (v m))
  have kn:Continuous g:=by fun_prop
  obtain ⟨d0,m3,j2⟩:=(isCompact_sphere (0:E3) 1).exists_isMinOn
   (NormedSpace.sphere_nonempty.2 zero_le_one) kn.continuousOn
  have b6:∀d:E3,d≠0→0< g d:=by
   intro d hd
   obtain ⟨m,hm,z3⟩:=f5 d hd
   exact Qt (lt_max_of_lt_right z3)
    (QB (f:=fun m=>max 0 (inner ℝ d (v m)))
     (λ _ _↦ Zj _ _) hm)
  have b72:d0≠0:=by
   intro h;rw [h] at m3;simp at m3
  set c:=g d0
  have hc:0< c:=b6 d0 b72
  set U:=∑m∈S,max 0 (u m)
  have hU:0≤ U:=Qq λ _ _↦ Zj _ _
  rw[Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨U/c,λ a ha↦ ?_⟩
  rw[mem_closedBall_zero_iff,leDiv hc]
  by_cases x8:a=0
  ·rw [x8,norm_zero,zero_mul];exact hU
  have i5:0<‖a‖:=normPos.2 x8
  have b12:‖a‖⁻¹•a∈Metric.sphere (0:E3) 1:=by
   rw[mem_sphere_zero_iff_norm,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ i5.ne']
  have h1:c≤ g (‖a‖⁻¹•a):=j2 b12
  have h2:g a=‖a‖*g (‖a‖⁻¹•a):=by
   simp only[g,mul_sum]
   refine Qa rfl λ m _↦ ?_
   rw[mul_max_of_nonneg _ _ i5.le,ipSmL,←mul_assoc,
    mul_inv_cancel₀ i5.ne',one_mul,mul_zero]
  have h3:g a≤ U:=
   QY λ m hm↦ max_le_max le_rfl (ha m hm)
  nlinarith
lemma fiCM {σ τ:Finset ι} (h:σ⊆τ):fC v σ⊆fC v τ:=by
 rintro z ⟨c,hc,rfl⟩
 refine ⟨λ m↦ if m∈σ then c m else 0,λ m _↦ ?_,?_⟩
 ·by_cases hm:m∈σ
  ·simp only [hm,if_true];exact hc m hm
  ·simp [hm]
 ·symm
  rw[←XW h]
  ·exact Qa rfl λ m hm↦ by simp [hm]
  ·intro m _ hm;simp [hm]
theorem complete (m1:Generic S v u) (f5:PoS S v) (hu:∀m∈S,0≤ u m)
  (z:E3):∃τ∈cones S v u,z∈fC v τ:=by
 have a5:({a | Feas S v u a}:Set E3).Nonempty:=
  ⟨0,λ m hm↦ by simpa using hu m hm⟩
 obtain ⟨a0,x8,br⟩:=(isCF (u:=u) f5).exists_isMaxOn a5
  (f:=fun a=>inner ℝ a z) (by fun_prop)
 set M:=inner ℝ a0 z
 have pc:∀a,Feas S v u a→ inner ℝ a z≤ M:=fun a ha=>br ha
 suffices h:∀n,∀a,Feas S v u a→ inner ℝ a z=M→ S.card-(act S v u a).card=n →
   ∃τ∈cones S v u,z∈fC v τ from h _ a0 x8 rfl rfl
 intro n
 induction n using Nat.strong_induction_on with
 | _ n ih =>
  intro a ha haM hn
  have e7:∀(s:ℝ) (d w:E3),inner ℝ (a+s•d) w=inner ℝ a w+s*inner ℝ d w:=
   λ s d w↦ by rw [ipAddL,ipSmL]
  rcases (caAL m1 a).lt_or_eq with c7 | b9
  ·obtain ⟨d,m3,hd⟩:=exP (v:=v) (act S v u a) c7
   have kr:inner ℝ d z=0:=by
    by_contra mz
    obtain ⟨e,he,hez⟩:∃e:E3,(∀m∈act S v u a,inner ℝ e (v m)=0) ∧
      0< inner ℝ e z:=by
     rcases Xy mz with h | h
     ·refine ⟨-d,λ m hm↦ by rw [inner_neg_left,hd m hm,neg_zero],?_⟩
      rw[inner_neg_left];linarith
     ·exact ⟨d,hd,h⟩
    obtain ⟨s,hs,ik⟩:=((evF ha λ m hm↦ (he m hm).le).and
     self_mem_nhdsWithin).exists
    have:=pc _ hs
    rw[e7] at this
    have sw:(0:ℝ)< s:=ik
    nlinarith
   obtain ⟨t,z9,b7,m8⟩:=tilt ha hd (f5 d m3)
   have d6:=Zd (acS2 (S:=S) (v:=v) (u:=u) (a+t•d))
   exact ih _ (by omega) _ z9 (by rw [e7,kr,mul_zero,add_zero,haM]) rfl
  ·refine ⟨_,meCO ha b9,?_⟩
   set A:=act S v u a
   have bs:=m1 a
   haveI:Nonempty A:=by
    have:0< A.card:=by omega
    obtain ⟨m,hm⟩:=Z8.1 this
    exact ⟨⟨m,hm⟩⟩
   have hsA:=bs.span_eq_top_of_card_eq_finrank
    (by rw [Fintype.card_coe,finrank_euclideanSpace_fin];exact b9)
   have hz:z∈Submodule.span ℝ (Set.range λ m:A↦ v m):=by
    rw[hsA];exact Submodule.mem_top
   obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun ℝ).1 hz
   have b73:∀k:A,0≤ c k:=by
    intro k
    by_contra hk
    push_neg at hk
    obtain ⟨d,po,hd⟩:=exD bs k.2
    have kr:inner ℝ d z=c k:=by
     rw[←hc,inner_sum]
     rw[QK k]
     ·rw [real_inner_smul_right,po,mul_one]
     ·intro m _ z1
      rw[real_inner_smul_right,hd m m.2 (λ h↦ z1 (Subtype.ext h)),mul_zero]
     ·simp
    have al:∀m∈A,inner ℝ (-d) (v m)≤0:=by
     intro m hm
     rw[inner_neg_left]
     by_cases z1:m=k
     ·rw [z1,po];norm_num
     ·rw [hd m hm z1,neg_zero]
    obtain ⟨s,hs,ik⟩:=((evF ha al).and self_mem_nhdsWithin).exists
    have:=pc _ hs
    rw[e7,inner_neg_left,kr] at this
    have sw:(0:ℝ)< s:=ik
    nlinarith
   refine ⟨λ m↦ if h:m∈A then c ⟨m,h⟩ else 0,λ m hm↦ by
    simp only[hm,dif_pos];exact b73 _,?_⟩
   rw[←hc,←ZG A]
   exact Qa rfl λ m _↦ by simp
theorem inter {τ τ':Finset ι} (hτ:τ∈cones S v u) (d5:τ'∈cones S v u):
  fC v τ∩fC v τ'=fC v (τ∩τ'):=by
 apply Set.Subset.antisymm
 ·rintro z ⟨⟨c,hc,cv⟩,⟨d,hd,hzd⟩⟩
  obtain ⟨-,-,a,ha,rfl⟩:=mem_filter.1 hτ
  obtain ⟨-,-,a',qa,rfl⟩:=mem_filter.1 d5
  set A:=act S v u a
  set A':=act S v u a'
  have e1:inner ℝ a z=∑m∈A,c m*u m:=by
   rw[cv,inner_sum]
   exact Qa rfl λ m hm↦ by rw [real_inner_smul_right,(meA.1 hm).2]
  have e2:inner ℝ a z=∑m∈A',d m*inner ℝ a (v m):=by
   rw[hzd,inner_sum]
   exact Qa rfl λ m _↦ by rw [real_inner_smul_right]
  have e3:inner ℝ a' z=∑m∈A',d m*u m:=by
   rw[hzd,inner_sum]
   exact Qa rfl λ m hm↦ by rw [real_inner_smul_right,(meA.1 hm).2]
  have e4:inner ℝ a' z≤∑m∈A,c m*u m:=by
   rw[cv,inner_sum]
   exact QY λ m hm↦ by
    rw[real_inner_smul_right]
    exact mulLeL (qa m (acS2 a hm)) (hc m hm)
  have c6:∑m∈A',d m*(u m-inner ℝ a (v m))=0:=by
   apply Q0
   ·have:∑m∈A',d m*(u m-inner ℝ a (v m)) =
      ∑m∈A',d m*u m-∑m∈A',d m*inner ℝ a (v m):=by
     rw[←sum_sub_distrib]
     exact Qa rfl λ m _↦ by ring
    linarith
   ·exact Qq λ m hm ↦
     Qd (hd m hm) (by linarith [ha m (acS2 a' hm)])
  rw[Qs λ m hm ↦
   Qd (hd m hm) (by linarith [ha m (acS2 a' hm)])] at c6
  have k6:∀m∈A',m∉A→ d m=0:=by
   intro m hm kh
   have c7:inner ℝ a (v m)< u m:=
    Qo (ha m (acS2 a' hm)) λ h↦ kh (meA.2 ⟨acS2 a' hm,h⟩)
   rcases Qk.1 (c6 m hm) with h | h
   ·exact h
   ·linarith
  refine ⟨d,λ m hm↦ hd m (Q9.1 hm).2,?_⟩
  rw[hzd]
  symm
  apply XW Zc
  intro m hm hmn
  have:m∉A:=fun h=>hmn (Q9.2 ⟨h,hm⟩)
  rw[k6 m hm this,zero_smul]
 ·exact Set.subset_inter (fiCM Q7)
   (fiCM Zc)
theorem isSF (m1:Generic S v u) (f5:PoS S v) (hu:∀m∈S,0≤ u m):
  SF S v (cones S v u) where
 subset τ hτ:=QG.1 (mem_filter.1 hτ).1
 card τ hτ:=(mem_filter.1 hτ).2.1
 indep τ hτ:=by
  obtain ⟨-,-,a,-,rfl⟩:=mem_filter.1 hτ
  exact m1 a
 complete z:=complete m1 f5 hu z
 inter τ hτ τ' d5:=inter hτ d5
variable (S v u) in
def StW (B:Finset ι) (a:E3):Prop:=
 ∀m∈S,(m∈B→ inner ℝ a (v m)=u m)∧(m∉B→ inner ℝ a (v m)< u m)
variable (v) in
def HaD (B:Finset ι):Prop:=
 ∀j∈B,∃d:E3,inner ℝ d (v j)=1∧∀m∈B,m≠j→ inner ℝ d (v m)=0
lemma haDS {i:ι} (h:∃d:E3,inner ℝ d (v i)=1):HaD v {i}:=by
 intro j hj
 rw[Finset.mem_singleton] at hj
 subst hj
 obtain ⟨d,hd⟩:=h
 exact ⟨d,hd,λ m hm pb↦ absurd (Finset.mem_singleton.1 hm) pb⟩
lemma haDP {i j:ι} (h1:∃d:E3,inner ℝ d (v i)=1∧inner ℝ d (v j)=0)
  (h2:∃d:E3,inner ℝ d (v j)=1∧inner ℝ d (v i)=0):HaD v {i,j}:=by
 intro l hl
 rcases Finset.mem_insert.1 hl with rfl | hl
 ·obtain ⟨d,aa,gv⟩:=h1
  refine ⟨d,aa,λ m hm ul↦ ?_⟩
  rcases Finset.mem_insert.1 hm with rfl | hm
  ·exact absurd rfl ul
  ·rw [Finset.mem_singleton.1 hm];exact gv
 ·rw [Finset.mem_singleton.1 hl]
  obtain ⟨d,aa,gv⟩:=h2
  refine ⟨d,aa,λ m hm ul↦ ?_⟩
  rcases Finset.mem_insert.1 hm with rfl | hm
  ·exact gv
  ·exact absurd (Finset.mem_singleton.1 hm) ul
lemma exCOA (m1:Generic S v u) (f5:PoS S v) {B:Finset ι}
  (qi:B⊆S) (h:∃a,Feas S v u a∧∀m∈B,m∈S→ inner ℝ a (v m)=u m):
  ∃τ∈cones S v u,B⊆τ:=by
 obtain ⟨a,ha,hB⟩:=h
 exact exCS m1 f5 ha λ m hm ↦
  meA.2 ⟨qi hm,hB m hm (qi hm)⟩
theorem evWP {k:ι→ℕ} (hk:∀m,1≤ k m) {B:Finset ι} {a0:E3}
  (gd:StW S v u B a0) (b68:HaD v B):
  ∀ᶠ t in 𝓝[>] (0:ℝ),∃a,Feas S v (λ m↦ u m+t^k m) a ∧
   ∀m∈B,m∈S→ inner ℝ a (v m)=u m+t^k m:=by
 choose D xr s8 using b68
 set a:ℝ→ E3:=fun t=>a0+∑j∈B.attach,(t^k j.1)•D j.1 j.2 with wr
 have e7:∀t m,inner ℝ (a t) (v m) =
   inner ℝ a0 (v m)+∑j∈B.attach,t^k j.1*inner ℝ (D j.1 j.2) (v m):=by
  intro t m
  simp only[wr,ipAddL,sum_inner,ipSmL]
 have hB:∀t,∀m∈B,inner ℝ (a t) (v m)=inner ℝ a0 (v m)+t^k m:=by
  intro t m hm
  rw[e7,QK ⟨m,hm⟩]
  ·rw [xr,mul_one]
  ·intro j _ hj
   rw[s8 j.1 j.2 m hm (λ h↦ hj (Subtype.ext h.symm)),mul_zero]
  ·simp
 have vm:∀ᶠ t in 𝓝[>] (0:ℝ),∀m∈S,m∉B →
   inner ℝ (a t) (v m)-(u m+t^k m)<0:=by
  rw[Qb]
  intro m hm
  by_cases t9:m∈B
  ·exact Qc λ _ h↦ absurd t9 h
  have c7:=(gd m hm).2 t9
  have t0:Continuous λ t:ℝ↦ inner ℝ a0 (v m) +
    ∑j∈B.attach,t^k j.1*inner ℝ (D j.1 j.2) (v m)-(u m+t^k m):=by fun_prop
  have h0:(λ t:ℝ↦ inner ℝ a0 (v m) +
    ∑j∈B.attach,t^k j.1*inner ℝ (D j.1 j.2) (v m)-(u m+t^k m)) 0 =
    inner ℝ a0 (v m)-u m:=by
   simp only
   rw[zero_pow (by have:=hk m;omega)]
   rw[QJ λ j _↦ by rw [zero_pow (by have:=hk j.1;omega),zero_mul]]
   ring
  have ht:Tendsto (λ t:ℝ↦ inner ℝ a0 (v m) +
    ∑j∈B.attach,t^k j.1*inner ℝ (D j.1 j.2) (v m)-(u m+t^k m)) (𝓝[>] 0)
    (𝓝 (inner ℝ a0 (v m)-u m)):=by
   rw[←h0];exact tendsto_nhdsWithin_of_tendsto_nhds (t0.tendsto 0)
  filter_upwards [ht.eventually_lt_const (by linarith:inner ℝ a0 (v m)-u m<0)] with t ht
   hmB'
  rw[e7];exact ht
 filter_upwards [vm] with t ht
 refine ⟨a t,λ m hm↦ ?_,λ m hm uq↦ ?_⟩
 ·by_cases t9:m∈B
  ·rw [hB t m t9,(gd m hm).1 t9]
  ·linarith [ht m hm t9]
 ·rw [hB t m hm,(gd m uq).1 hm]
lemma evNMF (F:Finset ℝ):∀ᶠ t in 𝓝[>] (0:ℝ),t∉F:=by
 have:∀ᶠ t in 𝓝[>] (0:ℝ),∀b∈F,t≠b:=by
  rw[Qb]
  intro b _
  by_cases hb:b=0
  ·filter_upwards [self_mem_nhdsWithin] with t ht
   rw[hb];exact ne_of_gt ht
  ·exact nhdsWithin_le_nhds (eventually_ne_nhds (Ne.symm hb))
 filter_upwards [this] with t ht htF
 exact ht t htF rfl
lemma fiBP {k:ι→ℕ} (hk:∀m,1≤ k m) (c9:Set.InjOn k (S:Set ι))
  {R:Finset ι} (hR:R⊆S) (gu:¬LinearIndependent ℝ (λ m:R↦ v m)):
  ∃F:Finset ℝ,∀t,t∉F→¬∃a:E3,∀m∈R,inner ℝ a (v m)=u m+t^k m:=by
 obtain ⟨g,hg,i0,i7⟩:=Fintype.not_linearIndependent_iff.1 gu
 set p:Polynomial ℝ:=∑i:R,Polynomial.C (g i) *
  (Polynomial.C (u i)+Polynomial.X^k i) with hp
 have b84:p.coeff (k i0)=g i0:=by
  rw[hp,Polynomial.finset_sum_coeff]
  rw[QK i0]
  ·rw [Polynomial.coeff_C_mul,Polynomial.coeff_add,Polynomial.coeff_C,
    Polynomial.coeff_X_pow]
   have:=hk i0.1
   rw[Qw (by omega)];simp
  ·intro i _ hi
   rw[Polynomial.coeff_C_mul,Polynomial.coeff_add,Polynomial.coeff_C,
    Polynomial.coeff_X_pow]
   have h1:=hk i0.1
   have h2:k i0.1≠k i.1:=fun h =>
    hi (Subtype.ext (c9 (hR i.2) (hR i0.2) h.symm))
   rw[Qw (by omega),Qw h2];ring
  ·simp
 have t8:p≠0:=fun h=>i7 (by rw [←b84,h,Polynomial.coeff_zero])
 refine ⟨p.roots.toFinset,λ t ht ⟨a,ha⟩↦ ht ?_⟩
 rw[Multiset.mem_toFinset,Polynomial.mem_roots t8,Polynomial.IsRoot.def]
 have:p.eval t=inner ℝ a (∑i:R,g i•v i):=by
  rw[hp,Polynomial.eval_finset_sum,inner_sum]
  refine Qa rfl λ i _↦ ?_
  rw[real_inner_smul_right,ha i i.2]
  simp
 rw[this,hg,inner_zero_right]
theorem evG {k:ι→ℕ} (hk:∀m,1≤ k m) (c9:Set.InjOn k (S:Set ι)):
  ∀ᶠ t in 𝓝[>] (0:ℝ),Generic S v (λ m↦ u m+t^k m):=by
 have u9:∀ᶠ t in 𝓝[>] (0:ℝ),∀R∈S.powerset,
   ¬LinearIndependent ℝ (λ m:R↦ v m) →
    ¬∃a:E3,∀m∈R,inner ℝ a (v m)=u m+t^k m:=by
  rw[Qb]
  intro R hR
  by_cases gu:LinearIndependent ℝ (λ m:R↦ v m)
  ·exact Qc λ _ h↦ absurd gu h
  obtain ⟨F,hF⟩:=fiBP (u:=u) hk c9 (QG.1 hR) gu
  filter_upwards [evNMF F] with t ht _
  exact hF t ht
 filter_upwards [u9] with t ht a
 by_contra gu
 exact ht _ (QG.2 (acS2 a)) gu ⟨a,λ m hm↦ (meA.1 hm).2⟩
end RegularFan
end
end RegularFan
section PolytopeFan
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
variable {ι:Type*}
lemma poSOB {S:Finset ι} {u:ι→ E3} {h:ι→ℝ}
  (f7:Bornology.IsBounded (poK S u h)) {x0:E3} (g2:x0∈poK S u h):
  RegularFan.PoS S u:=by
 intro d hd
 by_contra b5
 push_neg at b5
 obtain ⟨R,hR⟩:=f7.subset_closedBall 0
 have b69:0<‖d‖:=normPos.2 hd
 set t:=(R+‖x0‖+1)/‖d‖ with ht
 have md:0≤ R:=by
  have:=hR g2
  rw[Metric.mem_closedBall,Z7] at this
  linarith[normNN x0]
 have ht9:0≤ t:=by positivity
 have e5:x0+t•d∈poK S u h:=by
  intro m hm
  rw[ipAddR,ipSmR]
  have h1:inner ℝ (u m) d≤0:=by rw [ipComm];exact b5 m hm
  have:=g2 m hm
  have:=QD ht9 h1
  linarith
 have h1:=hR e5
 rw[Metric.mem_closedBall,Z7] at h1
 have h2:‖t•d‖=R+‖x0‖+1:=by
  rw[norm_smul,Qu ht9,ht,div_mul_cancel₀ _ b69.ne']
 have h3:‖t•d‖≤‖x0+t•d‖+‖x0‖:=by
  have:=ZM (x0+t•d) x0
  simp only[add_sub_cancel_left] at this
  linarith
 linarith
lemma evNA {S:Finset ι} {u:ι→ E3} {g:ι→ℝ}
  (f5:RegularFan.PoS S u) {kk:ι→ℕ} (hk:∀m,1≤ kk m) {B:Finset ι}
  (py:¬∃a,RegularFan.Feas S u g a∧∀m∈B,inner ℝ a (u m)=g m):
  ∀ᶠ t in 𝓝[>] (0:ℝ),¬∃a,RegularFan.Feas S u (λ m↦ g m+t^kk m) a ∧
   ∀m∈B,inner ℝ a (u m)=g m+t^kk m:=by
 set G:E3→ℝ:=fun a=>∑m∈S,max (inner ℝ a (u m)-g m) 0 +
  ∑m∈B,|inner ℝ a (u m)-g m| with hG
 have hGc:Continuous G:=by
  simp only[hG]
  fun_prop
 have hG0:∀a,0≤ G a:=fun a =>
  Xa         (Qq         λ   m _↦ ZI           _ _)
   (Qq λ m _↦ Qj _)
 have hG1:∀a,0< G a:=by
  intro a
  rcases (hG0 a).lt_or_eq with h | h
  ·exact h
  ·exfalso
   apply py
   have h':=h.symm
   rw[hG,add_eq_zero_iff_of_nonneg (Qq λ m _↦ ZI _ _)
    (Qq λ m _↦ Qj _)] at h'
   obtain ⟨h1,h2⟩:=h'
   rw[Qs λ m _↦ ZI _ _] at h1
   rw[Qs λ m _↦ Qj _] at h2
   refine ⟨a,λ m hm↦ ?_,λ m hm↦ ?_⟩
   ·have:=h1 m hm
    have:=Zj (inner ℝ a (u m)-g m) 0
    linarith
   ·have:=h2 m hm
    rw[abs_eq_zero,Qh] at this
    exact this
 set Kc:={a | RegularFan.Feas S u (λ m↦ g m+1) a} with hKc
 have hK1:IsCompact Kc:=RegularFan.isCF f5
 obtain ⟨δ,hδ,hδG⟩:∃δ>0,∀a∈Kc,δ≤ G a:=by
  rcases Kc.eq_empty_or_nonempty with he | a5
  ·exact ⟨1,one_pos,λ a ha↦ by rw [he] at ha;exact absurd ha (Set.notMem_empty a)⟩
  ·obtain ⟨a0,x8,j2⟩:=hK1.exists_isMinOn a5 hGc.continuousOn
   exact ⟨G a0,hG1 a0,λ a ha↦ j2 ha⟩
 set c:=min 1 (δ/(2*((S.card:ℝ)+B.card+1))) with hc
 have b78:0< c:=Z6 one_pos (by positivity)
 filter_upwards [Ioo_mem_nhdsGT b78] with t ht
 obtain ⟨b4,htc⟩:=ht
 have d7:t≤1:=Xz htc.le (QA _ _)
 have htδ:t<δ/(2*((S.card:ℝ)+B.card+1)):=Qt htc (Qz _ _)
 have tu:∀m,t^kk m≤ t:=fun m=>by
  calc
   t^kk m≤ t^1:=pow_le_pow_of_le_one b4.le d7 (hk m)
   _=t:=pow_one t
 have b38:∀m,0≤ t^kk m:=fun m=>by positivity
 rintro ⟨a,ha,hB⟩
 have haK:a∈Kc:=fun m hm=>by
  have:=ha m hm
  have:=tu m
  simp only at this ⊢
  linarith
 have h1:G a≤∑m∈S,t+∑m∈B,t:=by
  simp only[hG]
  gcongr with m hm m hm
  ·refine max_le ?_ b4.le
   have:=ha m hm
   have:=tu m
   linarith
  ·rw [hB m hm,add_sub_cancel_left,ZW (b38 m)]
   exact tu m
 rw[sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h1
 have h2:=hδG a haK
 have h3:((S.card:ℝ)+B.card)*t<δ:=by
  have b6:(0:ℝ)<2*((S.card:ℝ)+B.card+1):=by positivity
  rw[lt_div_iff₀ b6] at htδ
  nlinarith
 linarith
theorem poRF {S:Finset ι} {u:ι→ E3} {h:ι→ℝ}
  (hu:∀i∈S,‖u i‖=1) (f7:Bornology.IsBounded (poK S u h))
  (f3:FaP S u h):
  ∃(c0:E3) (T:Finset (Finset ι)),(∀m∈S,inner ℝ (u m) c0< h m) ∧
   SF S u T∧(∀i∈S,∃τ∈T,i∈τ) ∧
   ∀τ∈T,∃x∈poK S u h,∀m∈τ,inner ℝ (u m) x=h m:=by
 have j8:S.Nonempty:=by
  by_contra hS
  rw[Finset.not_nonempty_iff_eq_empty] at hS
  have:poK S u h=Set.univ:=by ext x;simp [poK,hS]
  rw[this] at f7
  exact NormedSpace.unbounded_univ ℝ E3 f7
 obtain ⟨i0,i7⟩:=j8
 have gd:∀i∈S,∃x∈poK S u h,inner ℝ (u i) x=h i ∧
   ∀m∈S,m≠i→ inner ℝ (u m) x< h m:=by
  intro i hi
  obtain ⟨x,i9,ek⟩:=f3 i hi
  refine ⟨x,λ m hm↦ ?_,i9,ek⟩
  by_cases z2:m=i
  ·subst z2;exact i9.le
  ·exact (ek m hm z2).le
 obtain ⟨x0,g2,-,-⟩:=gd i0 i7
 have f5:=poSOB f7 g2
 have b01:u i0≠0:=by
  intro h0;have:=hu i0 i7;rw [h0,norm_zero] at this;exact QN this
 obtain ⟨j0,dn,kj⟩:=f5 (-u i0) (ZO.2 b01)
 have a9:i0≠j0:=by
  rintro rfl
  rw[inner_neg_left,ipSelf,hu i0 i7] at kj
  norm_num at kj
 obtain ⟨c0,f2⟩:=exIP f3 i7 dn a9
 set h':ι→ℝ:=fun m=> h m-inner ℝ (u m) c0 with s6
 have vf:∀m∈S,0< h' m:=fun m hm=>by simp only [s6];linarith [f2 m hm]
 have tj:∀a m,inner ℝ (u m) (a+c0)=inner ℝ a (u m)+inner ℝ (u m) c0:=by
  intro a m;rw [ipAddR,ipComm]
 obtain ⟨kk,hk,hkinj⟩:∃kk:ι→ℕ,(∀m,1≤ kk m)∧Set.InjOn kk (S:Set ι):=by
  refine ⟨λ m↦ if h:m∈S then (S.equivFin ⟨m,h⟩:ℕ)+1 else 1,
   λ m↦ by dsimp only;split_ifs<;>omega,?_⟩
  intro m hm m' e8 h
  simp only[Qp] at hm e8
  simp only[hm,e8,dif_pos,add_left_inj] at h
  have:=S.equivFin.injective (Fin.ext h)
  simpa using this
 set Good:ℝ→ Finset ι→ Prop:=fun t B =>
  ∃a,RegularFan.Feas S u (λ m↦ h' m+t^kk m) a ∧
   ∀m∈B,m∈S→ inner ℝ a (u m)=h' m+t^kk m with yr
 have vn:∀ᶠ t in 𝓝[>] (0:ℝ),∀i∈S,Good t {i}:=by
  rw[Qb]
  intro i hi
  obtain ⟨x,-,i9,ek⟩:=gd i hi
  refine RegularFan.evWP hk (a0:=x-c0) ?_
   (RegularFan.haDS ⟨u i,?_⟩)
  ·intro m hm
   have e:inner ℝ (x-c0) (u m)=inner ℝ (u m) x-inner ℝ (u m) c0:=by
    rw[ipSubL,ipComm x,ipComm c0]
   refine ⟨λ t9↦ ?_,λ t9↦ ?_⟩
   ·rw [Finset.mem_singleton] at t9;subst t9
    rw[e,i9]
   ·rw [Finset.mem_singleton] at t9
    rw[e];simp only [s6];linarith [ek m hm t9]
  ·rw [ipSelf,hu i hi];norm_num
 have heb:∀ᶠ t in 𝓝[>] (0:ℝ),∀B∈S.powerset,
   (¬∃a,RegularFan.Feas S u h' a∧∀m∈B,inner ℝ a (u m)=h' m) →
   ¬∃a,RegularFan.Feas S u (λ m↦ h' m+t^kk m) a ∧
    ∀m∈B,inner ℝ a (u m)=h' m+t^kk m:=by
  rw[Qb]
  intro B _
  by_cases py:∃a,RegularFan.Feas S u h' a∧∀m∈B,inner ℝ a (u m)=h' m
  ·exact Qc λ _ h↦ absurd py h
  ·filter_upwards [evNA f5 hk py] with t ht _
   exact ht
 obtain ⟨t,ht,m1,hr,hb⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),0< t from self_mem_nhdsWithin).and
  ((RegularFan.evG (S:=S) (v:=u) (u:=h') hk hkinj).and
   (vn.and heb))).exists
 have b4:(0:ℝ)< t:=ht
 set g:ι→ℝ:=fun m=> h' m+t^kk m with hg
 have hg0:∀m∈S,0≤ g m:=fun m hm=>by
  have:=vf m hm;have:0≤ t^kk m:=by positivity
  simp only[hg];linarith
 refine ⟨c0,RegularFan.cones S u g,f2,RegularFan.isSF m1 f5 hg0,?_,?_⟩
 ·intro i hi
  obtain ⟨τ,hτ,g9⟩:=RegularFan.exCOA m1 f5
   (Z9.2 hi) (hr i hi)
  exact ⟨τ,hτ,g9 (QL i)⟩
 ·intro τ hτ
  have d5:=hτ
  simp only[RegularFan.cones,mem_filter] at d5
  obtain ⟨qs,-,a,ha,b92⟩:=d5
  by_cases hg5:∃a,RegularFan.Feas S u h' a∧∀m∈τ,inner ℝ a (u m)=h' m
  ·obtain ⟨b,fq,fp⟩:=hg5
   refine ⟨b+c0,λ m hm↦ ?_,λ m hm↦ ?_⟩
   ·rw [tj];have:=fq m hm;simp only [s6] at this;linarith
   ·rw [tj,fp m hm];simp only [s6];ring
  ·exfalso
   apply hb τ qs hg5
   refine ⟨a,ha,λ m hm↦ ?_⟩
   rw[←b92] at hm
   exact (RegularFan.meA.1 hm).2
end
end PolytopeFan
section FacetLinksProof
open scoped BigOperators Real
noncomputable section
open Classical Real Finset
variable {ι:Type*}
lemma peTS (a e d:E3) (ha:inner ℝ a d=0) (he:inner ℝ e d=0):
  ‖cr32 a e‖^2•d=inner ℝ (cr32 a e) d•cr32 a e:=by
 rw[noC3S,←ipSelf,←ipSelf]
 rw[inEC] at ha he
 ext k
 simp only[PiLp.smul_apply,smul_eq_mul,inEC]
 fin_cases k
 ·simp only [Fin.zero_eta,cr3AZ,cr3AO,cr3AT]
  linear_combination ((e 0*e 0+e 1*e 1+e 2*e 2)*a 0 -
   (a 0*e 0+a 1*e 1+a 2*e 2)*e 0)*ha +
   ((a 0*a 0+a 1*a 1+a 2*a 2)*e 0-(a 0*e 0+a 1*e 1+a 2*e 2)*a 0)*he
 ·simp only [Fin.mk_one,cr3AZ,cr3AO,cr3AT]
  linear_combination ((e 0*e 0+e 1*e 1+e 2*e 2)*a 1 -
   (a 0*e 0+a 1*e 1+a 2*e 2)*e 1)*ha +
   ((a 0*a 0+a 1*a 1+a 2*a 2)*e 1-(a 0*e 0+a 1*e 1+a 2*e 2)*a 1)*he
 ·simp only [Fin.reduceFinMk,cr3AZ,cr3AO,cr3AT]
  linear_combination ((e 0*e 0+e 1*e 1+e 2*e 2)*a 2 -
   (a 0*e 0+a 1*e 1+a 2*e 2)*e 2)*ha +
   ((a 0*a 0+a 1*a 1+a 2*a 2)*e 2-(a 0*e 0+a 1*e 1+a 2*e 2)*a 2)*he
lemma grEI {ui uj ub y:E3} (n6:‖ui‖=1) (n0:‖uj‖=1):
  (1-inner ℝ ui uj^2)*(inner ℝ ub y-inner ℝ ui ub*inner ℝ ui y) -
   (inner ℝ uj ub-inner ℝ ui uj*inner ℝ ui ub)*(inner ℝ uj y-inner ℝ ui uj*inner ℝ ui y) =
   vol3 ui uj ub*vol3 y ui uj:=by
 have hA:inner ℝ ui ui=1:=by rw [ipSelf,n6];norm_num
 have hB:inner ℝ uj uj=1:=by rw [ipSelf,n0];norm_num
 rw[inEC] at hA hB
 simp only[inEC,vol3]
 linear_combination (-((uj 0*uj 0+uj 1*uj 1+uj 2*uj 2) *
   (ub 0*y 0+ub 1*y 1+ub 2*y 2) -
   (uj 0*y 0+uj 1*y 1+uj 2*y 2)*(ub 0*uj 0+ub 1*uj 1+ub 2*uj 2)))*hA +
  (-((ub 0*y 0+ub 1*y 1+ub 2*y 2) -
   (ui 0*y 0+ui 1*y 1+ui 2*y 2)*(ub 0*ui 0+ub 1*ui 1+ub 2*ui 2)))*hB
lemma edHR {ui uj ub y:E3} (n6:‖ui‖=1) (n0:‖uj‖=1) {θ:ℝ}
  (hs:Real.sin θ≠0) (n9:inner ℝ ui uj^2<1) (ar:inner ℝ ui ub^2<1)
  (p5:Real.sin θ*(√(1-inner ℝ ui uj^2)*√(1-inner ℝ ui ub^2))=vol3 ui uj ub)
  (ax:Real.cos θ*(√(1-inner ℝ ui uj^2)*√(1-inner ℝ ui ub^2)) =
   inner ℝ uj ub-inner ℝ ui uj*inner ℝ ui ub):
  ((inner ℝ ub y-inner ℝ ui ub*inner ℝ ui y)/√(1-inner ℝ ui ub^2) -
   (inner ℝ uj y-inner ℝ ui uj*inner ℝ ui y)/√(1-inner ℝ ui uj^2)*Real.cos θ) /
    Real.sin θ=vol3 y ui uj/√(1-inner ℝ ui uj^2):=by
 set sj:=√(1-inner ℝ ui uj^2) with qn
 set sb:=√(1-inner ℝ ui ub^2) with b98
 have eq:0< sj:=QS.2 (by linarith)
 have o6:0< sb:=QS.2 (by linarith)
 have mx:sj^2=1-inner ℝ ui uj^2:=Zl (by linarith)
 have hV:vol3 ui uj ub≠0:=by
  rw[←p5];exact Qg hs (Qg eq.ne' o6.ne')
 have sv:Real.sin θ=vol3 ui uj ub/(sj*sb):=by
  rw[Zw (Qg eq.ne' o6.ne')];exact p5
 have vz:Real.cos θ=(inner ℝ uj ub-inner ℝ ui uj*inner ℝ ui ub)/(sj*sb):=by
  rw[Zw (Qg eq.ne' o6.ne')];exact ax
 have key:=grEI (ub:=ub) (y:=y) n6 n0
 rw[←mx] at key
 rw[sv,vz]
 field_simp
 linear_combination key
lemma edHL {ui uj ua y:E3} (n6:‖ui‖=1) (n0:‖uj‖=1) {θ:ℝ}
  (hs:Real.sin θ≠0) (n9:inner ℝ ui uj^2<1) (ar:inner ℝ ui ua^2<1)
  (p5:Real.sin θ*(√(1-inner ℝ ui ua^2)*√(1-inner ℝ ui uj^2))=vol3 ui ua uj)
  (ax:Real.cos θ*(√(1-inner ℝ ui ua^2)*√(1-inner ℝ ui uj^2)) =
   inner ℝ ua uj-inner ℝ ui ua*inner ℝ ui uj):
  ((inner ℝ ua y-inner ℝ ui ua*inner ℝ ui y)/√(1-inner ℝ ui ua^2) -
   (inner ℝ uj y-inner ℝ ui uj*inner ℝ ui y)/√(1-inner ℝ ui uj^2)*Real.cos θ) /
    Real.sin θ=-vol3 y ui uj/√(1-inner ℝ ui uj^2):=by
 set sj:=√(1-inner ℝ ui uj^2) with qn
 set sa:=√(1-inner ℝ ui ua^2) with b99
 have eq:0< sj:=QS.2 (by linarith)
 have td:0< sa:=QS.2 (by linarith)
 have mx:sj^2=1-inner ℝ ui uj^2:=Zl (by linarith)
 have hV:vol3 ui ua uj≠0:=by
  rw[←p5];exact Qg hs (Qg td.ne' eq.ne')
 have sv:Real.sin θ=vol3 ui ua uj/(sa*sj):=by
  rw[Zw (Qg td.ne' eq.ne')];exact p5
 have vz:Real.cos θ=(inner ℝ ua uj-inner ℝ ui ua*inner ℝ ui uj)/(sa*sj):=by
  rw[Zw (Qg td.ne' eq.ne')];exact ax
 have key:=grEI (ub:=ua) (y:=y) n6 n0
 rw[←mx,ipComm ua uj] at key
 have v9:vol3 ui uj ua=-vol3 ui ua uj:=by unfold vol3;ring
 rw[v9] at key
 rw[sv,vz]
 field_simp
 linear_combination key
lemma faID {S:Finset ι} {u:ι→ E3} {h:ι→ℝ} (hu:∀i∈S,‖u i‖=1)
  {i j a b:ι} (hi:i∈S) (hj:j∈S) (ha:a∈S) (hb:b∈S)
  (n9:inner ℝ (u i) (u j)^2<1) {xm xp:E3}
  (zm:xm∈poK S u h) (rr:inner ℝ (u i) xm=h i) (rq:inner ℝ (u j) xm=h j)
  (hx6:inner ℝ (u a) xm=h a)
  (hxp:xp∈poK S u h) (rm:inner ℝ (u i) xp=h i) (rl:inner ℝ (u j) xp=h j)
  (rn:inner ℝ (u b) xp=h b)
  (zv:0< vol3 (u i) (u a) (u j)) (sd:0< vol3 (u i) (u j) (u b)):
  Metric.diam (pF S u h i∩pF S u h j) =
    vol3 (xp-xm) (u i) (u j)/√(1-inner ℝ (u i) (u j)^2) ∧
   0≤ vol3 (xp-xm) (u i) (u j) ∧
   xp-xm=(vol3 (xp-xm) (u i) (u j)/(1-inner ℝ (u i) (u j)^2)) •
    cr32 (u i) (u j):=by
 set A:=cr32 (u i) (u j) with x9
 set s2:=1-inner ℝ (u i) (u j)^2 with c00
 have cl:0< s2:=by linarith
 have dy:‖A‖^2=s2:=by rw [x9,noC3S,hu i hi,hu j hj];ring
 have bo:∀d,inner ℝ (u i) d=0→ inner ℝ (u j) d=0→ d=(inner ℝ A d/s2)•A:=by
  intro d h1 h2
  have:=peTS (u i) (u j) d h1 h2
  rw[←x9,dy] at this
  rw[div_eq_inv_mul,mul_smul,←this,smul_smul,inv_mul_cancel₀ cl.ne',one_smul]
 have hvA:∀x,vol3 x (u i) (u j)=inner ℝ A x:=by
  intro x;rw [x9,inC3];exact (vo3C x (u i) (u j)).symm
 have ig:inner ℝ (u b) A=vol3 (u i) (u j) (u b):=by
  rw[ipComm,x9,inC3]
 have hAa:inner ℝ (u a) A=-vol3 (u i) (u a) (u j):=by
  rw[ipComm,x9,inC3];unfold vol3;ring
 set W:=vol3 (xp-xm) (u i) (u j) with xa
 have m3:xp-xm=(W/s2)•A:=by
  rw[xa,hvA]
  exact bo _ (by rw [ipSubR,rm,rr,sub_self])
   (by rw [ipSubR,rl,rq,sub_self])
 have xc:0≤ W:=by
  have h1:0≤ inner ℝ (u b) (xp-xm):=by
   rw[ipSubR,rn];linarith [zm b hb]
  rw[m3,ipSmR,ig] at h1
  have:=nonneg_of_mul_nonneg_left h1 sd
  exact (div_nonneg_iff.1 this).elim (λ h↦ h.1) (λ h↦ by linarith [h.2])
 have r0:pF S u h i∩pF S u h j=segment ℝ xm xp:=by
  rw[Wk]
  ext y
  constructor
  ·rintro ⟨⟨q6,i3⟩,⟨-,v3⟩⟩
   set μ:=inner ℝ A (y-xm)/s2 with hμ
   have hy:y-xm=μ•A:=bo _ (by rw [ipSubR,i3,rr,sub_self])
    (by rw [ipSubR,v3,rq,sub_self])
   have hμ0:0≤μ:=by
    have h1:inner ℝ (u a) (y-xm)≤0:=by
     rw[ipSubR,hx6];linarith [q6 a ha]
    rw[hy,ipSmR,hAa] at h1
    nlinarith
   have za:μ≤ W/s2:=by
    have h1:inner ℝ (u b) (y-xp)≤0:=by
     rw[ipSubR,rn];linarith [q6 b hb]
    have:y-xp=(μ-W/s2)•A:=by
     rw[sub_smul,←hy,←m3];abel
    rw[this,ipSmR,ig] at h1
    nlinarith
   by_cases xd:W=0
   ·refine ⟨0,⟨Xv _,zero_le_one⟩,?_⟩
    have:μ=0:=by rw [xd,zero_div] at za;linarith
    rw[this,zero_smul,Qh] at hy
    simp[hy]
   ·have xb:0< W/s2:=Q8 (Qo xc (Ne.symm xd)) cl
    refine ⟨μ/(W/s2),⟨Qy hμ0 xb.le,(ZZ xb).2 za⟩,?_⟩
    simp only
    rw[m3,smul_smul,div_mul_cancel₀ _ xb.ne',←hy]
    abel
  ·rintro ⟨t,⟨b4,d7⟩,rfl⟩
   have u5:∀k,inner ℝ (u k) (xm+t•(xp-xm)) =
     (1-t)*inner ℝ (u k) xm+t*inner ℝ (u k) xp:=by
    intro k;rw [ipAddR,ipSmR,ipSubR];ring
   have hK:xm+t•(xp-xm)∈poK S u h:=by
    intro k hk
    rw[u5]
    have:=zm k hk;have:=hxp k hk
    nlinarith
   refine ⟨⟨hK,?_⟩,⟨hK,?_⟩⟩
   ·rw [u5,rr,rm];ring
   ·rw [u5,rq,rl];ring
 refine ⟨?_,xc,m3⟩
 rw[r0,←convexHull_pair,convexHull_diam,Metric.diam_pair,dist_comm,distN,m3,
  norm_smul,Qu (Qy xc cl.le)]
 have hAn:‖A‖=√s2:=by rw [←dy,Xg (normNN _)]
 rw[hAn]
 have j1:√s2^2=s2:=Zl cl.le
 have b19:0<√s2:=QS.2 cl
 rw[Zw b19.ne',mul_assoc,←sq,j1,div_mul_cancel₀ _ cl.ne']
lemma noPC {S:Finset ι} {u:ι→ E3} {h:ι→ℝ}
  (f3:FaP S u h) (hu:∀i∈S,‖u i‖=1) {k a b:ι} (hk:k∈S)
  (ha:a∈S) (hb:b∈S) (fh:k≠a) (u6:k≠b) {α β:ℝ} (hα:0≤α) (hβ:0≤β)
  (i8:u k=α•u a+β•u b) {y:E3} (hyk:inner ℝ (u k) y=h k)
  (v4:inner ℝ (u a) y=h a) (t6:inner ℝ (u b) y=h b):False:=by
 obtain ⟨x,hxk,ek⟩:=f3 k hk
 have bd:=ek a ha (Ne.symm fh)
 have n5:=ek b hb (Ne.symm u6)
 have e1:inner ℝ (u k) x=α*inner ℝ (u a) x+β*inner ℝ (u b) x:=by
  rw[i8,ipAddL,ipSmL,ipSmL]
 have e2:h k=α*h a+β*h b:=by
  rw[←hyk,←v4,←t6,i8,ipAddL,ipSmL,ipSmL]
 have a5:α≠0∨β≠0:=by
  by_contra hc
  push_neg at hc
  have:=hu k hk
  rw[i8,hc.1,hc.2,zero_smul,zero_smul,add_zero,norm_zero] at this
  exact QN this
 rcases a5 with h1 | h1
 ·have:0<α:=Qo hα (Ne.symm h1)
  nlinarith
 ·have:0<β:=Qo hβ (Ne.symm h1)
  nlinarith
lemma faIS {S:Finset ι} {u:ι→ E3} {h:ι→ℝ}
  (hu:∀i∈S,‖u i‖=1) (f3:FaP S u h) {i j a b:ι} (hi:i∈S)
  (hj:j∈S) (ha:a∈S) (hb:b∈S) (x4:j≠i) (pk:j≠a) (gp:j≠b)
  (p3:a≠i) (n4:b≠i) (hV:vol3 (u i) (u a) (u b)≠0) {x:E3}
  (hx:x∈poK S u h) (i9:inner ℝ (u i) x=h i) (bd:inner ℝ (u a) x=h a)
  (n5:inner ℝ (u b) x=h b) {γ α β:ℝ} (hα:0≤α) (hβ:0≤β)
  (i8:u j=γ•u i+α•u a+β•u b):
  (pF S u h i∩pF S u h j).Subsingleton:=by
 have u5:∀y,inner ℝ (u j) y =
   γ*inner ℝ (u i) y+α*inner ℝ (u a) y+β*inner ℝ (u b) y:=by
  intro y
  rw[i8,ipAddL,ipAddL,ipSmL,ipSmL,
   ipSmL]
 have key:∀y∈pF S u h i∩pF S u h j,
   α*(h a-inner ℝ (u a) y)=0∧β*(h b-inner ℝ (u b) y)=0:=by
  rintro y ⟨⟨q6,i3⟩,⟨-,v3⟩⟩
  have h1:=u5 y
  have h2:=u5 x
  have h3:=hx j hj
  have h4:0≤α*(h a-inner ℝ (u a) y):=Qd hα (by linarith [q6 a ha])
  have h5:0≤β*(h b-inner ℝ (u b) y):=Qd hβ (by linarith [q6 b hb])
  rw[v3,i3] at h1
  rw[i9,bd,n5] at h2
  constructor<;>nlinarith
 rintro y1 cz y2 gb
 obtain ⟨⟨rk,hy1i⟩,⟨-,hy1j⟩⟩:=cz
 obtain ⟨⟨rh,hy2i⟩,⟨-,hy2j⟩⟩:=gb
 have k1:=key y1 ⟨⟨rk,hy1i⟩,⟨rk,hy1j⟩⟩
 have k2:=key y2 ⟨⟨rh,hy2i⟩,⟨rh,hy2j⟩⟩
 by_cases bb:α=0<;>by_cases ee:β=0
 ·
  exfalso
  rw[bb,ee,zero_smul,zero_smul,add_zero,add_zero] at i8
  by_cases hγ:0≤γ
  ·exact noPC f3 hu hj hi hi x4 x4 hγ (Xv 0)
    (by rw [i8,zero_smul,add_zero]) hy1j hy1i hy1i
  ·push_neg at hγ
   obtain ⟨w,gc,rt⟩:=f3 i hi
   have hw:=rt j hj x4
   rw[i8,ipSmL,gc] at hw
   rw[i8,ipSmL,hy1i] at hy1j
   linarith
 ·
  exfalso
  have hβp:0<β:=Qo hβ (Ne.symm ee)
  have ri:inner ℝ (u b) y1=h b:=by
   have:=k1.2
   rcases Qk.1 this with h | h
   ·exact absurd h ee
   ·linarith
  rw[bb,zero_smul,add_zero] at i8
  by_cases hγ:0≤γ
  ·exact noPC f3 hu hj hi hb x4 gp hγ hβ i8 hy1j hy1i ri
  ·push_neg at hγ
   refine noPC f3 hu hb hj hi (Ne.symm gp) n4 (α:=1/β) (β:=-γ/β)
    (by positivity) (Qy (by linarith) hβ) ?_ ri hy1j hy1i
   rw[i8,smul_add,smul_smul,smul_smul,one_div,inv_mul_cancel₀ ee,one_smul,
    add_comm,←ZA,←add_smul]
   have:-γ/β+β⁻¹*γ=0:=by field_simp;ring
   rw[this,zero_smul,zero_add]
 ·
  exfalso
  have hαp:0<α:=Qo hα (Ne.symm bb)
  have rj:inner ℝ (u a) y1=h a:=by
   have:=k1.1
   rcases Qk.1 this with h | h
   ·exact absurd h bb
   ·linarith
  rw[ee,zero_smul,add_zero] at i8
  by_cases hγ:0≤γ
  ·exact noPC f3 hu hj hi ha x4 pk hγ hα i8 hy1j hy1i rj
  ·push_neg at hγ
   refine noPC f3 hu ha hj hi (Ne.symm pk) p3 (α:=1/α) (β:=-γ/α)
    (by positivity) (Qy (by linarith) hα) ?_ rj hy1j hy1i
   rw[i8,smul_add,smul_smul,smul_smul,one_div,inv_mul_cancel₀ bb,one_smul,
    add_comm,←ZA,←add_smul]
   have:-γ/α+α⁻¹*γ=0:=by field_simp;ring
   rw[this,zero_smul,zero_add]
 ·
  have v1:inner ℝ (u a) y1=h a:=by
   rcases Qk.1 k1.1 with h | h
   ·exact absurd h bb
   ·linarith
  have x6:inner ℝ (u a) y2=h a:=by
   rcases Qk.1 k2.1 with h | h
   ·exact absurd h bb
   ·linarith
  have fq:inner ℝ (u b) y1=h b:=by
   rcases Qk.1 k1.2 with h | h
   ·exact absurd h ee
   ·linarith
  have fp:inner ℝ (u b) y2=h b:=by
   rcases Qk.1 k2.2 with h | h
   ·exact absurd h ee
   ·linarith
  set d:=y2-y1 with hd
  have vu:inner ℝ (u i) d=0:=by rw [hd,ipSubR,hy1i,hy2i,sub_self]
  have fl:inner ℝ (u a) d=0:=by rw [hd,ipSubR,v1,x6,sub_self]
  have ks:inner ℝ (u b) d=0:=by rw [hd,ipSubR,fq,fp,sub_self]
  have hp:=peTS (u i) (u a) d vu fl
  have ig:inner ℝ (u b) (cr32 (u i) (u a))=vol3 (u i) (u a) (u b):=by
   rw[ipComm,inC3]
  have h1:=congrArg (λ v↦ inner ℝ (u b) v) hp
  simp only[ipSmR,ks,mul_zero,ig] at h1
  have h2:inner ℝ (cr32 (u i) (u a)) d=0:=by
   rcases Qk.1 h1.symm with h | h
   ·exact h
   ·exact absurd h hV
  rw[h2,zero_smul] at hp
  have hA:cr32 (u i) (u a)≠0:=by
   intro h0;rw [h0,inner_zero_right] at ig;exact hV ig.symm
  have dy:‖cr32 (u i) (u a)‖^2≠0:=by positivity
  have:=(smul_eq_zero.1 hp).resolve_left dy
  rw[hd,Qh] at this
  exact this.symm
lemma inC3C (a b v:E3):
  inner ℝ (cr32 a b) (cr32 a v) =
   inner ℝ a a*inner ℝ b v-inner ℝ a v*inner ℝ a b:=by
 simp only[inEC,cr3AZ,cr3AO,cr3AT];ring
lemma moPS {k m:ℕ} (hm:m< k):((m+1)%k+k-1)%k=m:=by
 rcases Zm (m+1) k with h | h
 ·rw [Qf h,show m+1+k-1=m+k by omega,Nat.add_mod_right,
   Qf hm]
 ·have:m+1=k:=by omega
  rw[this,Nat.mod_self,show 0+k-1=m by omega,Qf hm]
lemma suMP {k m:ℕ} (hm:m< k):((m+k-1)%k+1)%k=m:=by
 have hk:0< k:=by omega
 rcases Wd m with h0 | b6
 ·subst h0
  rw[show 0+k-1=k-1 by omega,Qf (show k-1< k by omega),
   ZC hk,Nat.mod_self]
 ·rw [show m+k-1=(m-1)+k by omega,Nat.add_mod_right,
   Qf (by omega:m-1< k),ZC b6,Qf hm]
lemma suRPM (k:ℕ) (G:ℕ→ℝ):
  ∑m∈range k,G ((m+k-1)%k)=∑m∈range k,G m:=by
 rw[←suRSM k (λ m↦ G ((m+k-1)%k))]
 refine Qa rfl λ m hm↦ ?_
 rw[moPS (mem_range.1 hm)]
lemma poFEP (k:ℕ) (θ p:ℕ→ℝ):poF k θ p=poB k θ p p:=by
 unfold poF poB
 refine Qa rfl λ m _↦ ?_
 unfold eF edB
 ring
lemma faAP {S:Finset ι} {u:ι→ E3} {h:ι→ℝ} (hu:∀i∈S,‖u i‖=1)
  (f3:FaP S u h) {i:ι} (hi:i∈S) (c0:E3) {k:ℕ}
  {nbr:ι→ℕ→ι} {θ:ℕ→ℝ} (hk:0< k) (x:ℕ→ E3)
  (i9:∀m< k,inner ℝ (u i) (x m)=h i)
  (v6:∀m< k,inner ℝ (u (nbr i m)) (x m)=h (nbr i m))
  (n5:∀m< k,inner ℝ (u (nbr i ((m+1)%k))) (x m)=h (nbr i ((m+1)%k)))
  (e5:∀m< k,nbr i m∈S.erase i)
  (n9:∀m< k,inner ℝ (u i) (u (nbr i m))^2<1)
  (w8:∀m<  k,edL k θ (lS u nbr i (λ l↦ h l-inner ℝ (u l) c0)) m =
   vol3 (x m-x ((m+k-1)%k)) (u i) (u (nbr i m)) /
    √(1-inner ℝ (u i) (u (nbr i m))^2))
  (hW:∀m< k,0≤ vol3 (x m-x ((m+k-1)%k)) (u i) (u (nbr i m)))
  (co:∀m<   k,x m-x ((m+k-1)%k) =
   (vol3 (x m-x ((m+k-1)%k)) (u i) (u (nbr i m)) /
    (1-inner ℝ (u i) (u (nbr i m))^2))•cr32 (u i) (u (nbr i m)))
  (gk:∀d:E3,∃m< k,∃γ α β:ℝ,0≤α∧0≤β ∧
   d=γ•u i+α•u (nbr i m)+β•u (nbr i ((m+1)%k))):
  0< poF k θ (lS u nbr i (λ l↦ h l-inner ℝ (u l) c0)):=by
 set h':ι→ℝ:=fun l=> h l-inner ℝ (u l) c0 with s6
 set p:=lS u nbr i h' with hp
 have m5:inner ℝ (u i) (u i)=1:=by rw [ipSelf,hu i hi];norm_num
 obtain ⟨w,gc,rt⟩:=f3 i hi
 set v:=w-c0 with hv
 set z:=cr32 (u i) v with hz
 set c:ℕ→ℝ:=fun m=>inner ℝ (u i) (u (nbr i m)) with hc
 set W:ℕ→ℝ:=fun m=>vol3 (x m-x ((m+k-1)%k)) (u i) (u (nbr i m)) with qb
 set lam:ℕ→ℝ:=fun m=> W m/(1-c m^2) with pe
 have de:∀m< k,0<1-c m^2:=fun m hm=>by simp only [hc];linarith [n9 m hm]
 have e6:∀m< k,nbr i m∈S:=fun m hm=>(QW.1 (e5 m hm)).2
 have x4:∀m< k,nbr i m≠i:=fun m hm=>(QW.1 (e5 m hm)).1
 have fj:∀m< k,0< h (nbr i m)-inner ℝ (u (nbr i m)) w:=fun m hm=>by
  have:=rt (nbr i m) (e6 m hm) (x4 m hm);linarith
 have jv:∀m< k,edL k θ p m*p m =
   lam m*(h (nbr i m)-inner ℝ (u (nbr i m)) w) +
    inner ℝ (x m-x ((m+k-1)%k)) z:=by
  intro m hm
  have j1:√(1-c m^2)^2=1-c m^2:=Zl (de m hm).le
  have ik:0<√(1-c m^2):=QS.2 (de m hm)
  have j9:inner ℝ (x m-x ((m+k-1)%k)) z =
    lam m*(inner ℝ (u (nbr i m)) v-c m*inner ℝ (u i) v):=by
   rw[co m hm,ipSmL,hz,inC3C,m5]
   simp only[pe,qb,hc]
   ring
  rw[w8 m hm,j9]
  have e2:lam m*(h (nbr i m)-inner ℝ (u (nbr i m)) w) +
    lam m*(inner ℝ (u (nbr i m)) v-c m*inner ℝ (u i) v) =
    lam m*(h' (nbr i m)-c m*h' i):=by
   simp only[s6,hv,ipSubR,gc];ring
  rw[e2]
  show W m/√(1-c m^2)*((h' (nbr i m)-c m*h' i)/√(1-c m^2)) =
   lam m*(h' (nbr i m)-c m*h' i)
  rw[div_mul_div_comm,←sq,j1]
  simp only[pe]
  ring
 have b16:∑m∈range k,inner ℝ (x m-x ((m+k-1)%k)) z=0:=by
  simp only[ipSubL,sum_sub_distrib]
  rw[suRPM k (λ m↦ inner ℝ (x m) z),sub_self]
 have hpf:poF k θ p =
   ∑m∈range k,lam m*(h (nbr i m)-inner ℝ (u (nbr i m)) w):=by
  rw[poFEP,poBES,
   Qa rfl λ m hm↦ jv m (mem_range.1 hm),sum_add_distrib,
   b16,add_zero]
 have g4:∀m< k,0≤ lam m:=fun m hm=>Qy (hW m hm) (de m hm).le
 rw[hpf]
 by_contra b5
 push_neg at b5
 have k6:∀m< k,lam m=0:=by
  intro m hm
  have d6:=Qs
   (s:=range k) (f:=fun m=>lam m*(h (nbr i m)-inner ℝ (u (nbr i m)) w))
   (λ m hm↦ Qd (g4 m (mem_range.1 hm)) (fj m (mem_range.1 hm)).le)
  have b23:∑m∈range k,lam m*(h (nbr i m)-inner ℝ (u (nbr i m)) w)=0:=
   Q0          b5 (Qq         λ   m hm ↦
    Qd (g4 m (mem_range.1 hm)) (fj m (mem_range.1 hm)).le)
  have:=d6.1 b23 m (mem_range.2 hm)
  rcases Qk.1 this with h1 | h1
  ·exact h1
  ·exact absurd h1 (fj m hm).ne'
 have al:∀m< k,x m=x ((m+k-1)%k):=by
  intro m hm
  have:=co m hm
  have h0:W m/(1-c m^2)=0:=k6 m hm
  simp only[qb,hc] at h0
  rw[h0,zero_smul,Qh] at this
  exact this
 have u9:∀m< k,x m=x 0:=by
  intro m
  induction m with
  | zero=>intro _;rfl
  | succ n ih =>
   intro hn
   rw[al (n+1) hn,show n+1+k-1=n+k by omega,Nat.add_mod_right,
    Qf (by omega:n< k)]
   exact ih (by omega)
 obtain ⟨m,hm,γ,α,β,hα,hβ,hd⟩:=gk (w-x 0)
 have z4:(m+1)%k< k:=Zx _ hk
 have fl:inner ℝ (u (nbr i m)) (w-x 0)<0:=by
  rw[ipSubR,←u9 m hm,v6 m hm];linarith [fj m hm]
 have ks:inner ℝ (u (nbr i ((m+1)%k))) (w-x 0)<0:=by
  rw[ipSubR,←u9 m hm,n5 m hm];linarith [fj _ z4]
 have vu:inner ℝ (u i) (w-x 0)=0:=by
  rw[ipSubR,gc,i9 0 hk,sub_self]
 have w6:‖w-x 0‖^2=α*inner ℝ (u (nbr i m)) (w-x 0) +
   β*inner ℝ (u (nbr i ((m+1)%k))) (w-x 0):=by
  rw[←ipSelf]
  conv_lhs=>arg 2;rw [hd]
  rw[ipAddL,ipAddL,ipSmL,ipSmL,
   ipSmL,vu]
  ring
 have h1:‖w-x 0‖^2≤0:=by
  rw[w6]
  have:=QD hα fl.le
  have:=QD hβ ks.le
  linarith
 have h2:w-x 0=0:=by
  have:=Qe ‖w-x 0‖
  exact Xe.1 (by nlinarith)
 rw[h2,inner_zero_right] at fl
 exact Q4 _ fl
lemma vo3SL2 (a b c d:E3):vol3 (a-b) c d=vol3 a c d-vol3 b c d:=by
 simp only[vol3,PiLp.sub_apply];ring
theorem poFLP {S:Finset ι} {u:ι→ E3} {h:ι→ℝ}
  (hu:∀i∈S,‖u i‖=1) (f7:Bornology.IsBounded (poK S u h))
  (f3:FaP S u h):
  ∃h':ι→ℝ,(∀i∈S,0< h' i) ∧
   ∃(k:ι→ℕ) (nbr:ι→ℕ→ι) (θ:ι→ℕ→ℝ) (T:Finset (ι×ι×ι)),
    (∀i∈S,VaG (k i) (θ i))∧LiD S u k nbr θ T ∧
    (∀i∈S,∀m< k i,nbr i m∈S.erase i) ∧
    (∀i∈S,∀m< k i,∀m'< k i,nbr i m=nbr i m'→ m=m') ∧
    (∀i∈S,∀m< k i,edL (k i) (θ i) (lS u nbr i h') m =
     Metric.diam (pF S u h i∩pF S u h (nbr i m))) ∧
    (∀i∈S,∀j∈S.erase i,(∀m< k i,nbr i m≠j) →
     Metric.diam (pF S u h i∩pF S u h j)=0) ∧
    (∀i∈S,0< poF (k i) (θ i) (lS u nbr i h')):=by
 obtain ⟨c0,T,f2,a4,e9,ol⟩:=poRF hu f7 f3
 choose! vx a98 gg using ol
 obtain ⟨k,nbr,θ,T',e7,hL,e5,c9,g5,b6,gk⟩:=a4.exL hu e9
 set h':ι→ℝ:=fun l=> h l-inner ℝ (u l) c0 with s6
 set X:ι→ℕ→ E3:=fun i m=>vx {i,nbr i m,nbr i ((m+1)%k i)} with hX
 have o7:∀i∈S,0< k i:=fun i hi=>by have:=(e7 i hi).three_le;omega
 have z4:∀i∈S,∀m< k i,(m+1)%k i< k i:=fun i hi m _ =>
  Zx _ (o7 i hi)
 have wz:∀i∈S,∀m< k i,X i m∈poK S u h:=fun i hi m hm =>
  a98 _ (g5 i hi m hm)
 have du:∀i∈S,∀m< k i,inner ℝ (u i) (X i m)=h i:=fun i hi m hm =>
  gg _ (g5 i hi m hm) i (by simp)
 have ia:∀i∈S,∀m< k i,inner ℝ (u (nbr i m)) (X i m)=h (nbr i m):=fun i hi m hm =>
  gg _ (g5 i hi m hm) _ (by simp)
 have kz:∀i∈S,∀m< k i,inner ℝ (u (nbr i ((m+1)%k i))) (X i m) =
   h (nbr i ((m+1)%k i)):=fun i hi m hm=>gg _ (g5 i hi m hm) _ (by simp)
 have fe:∀i∈S,∀m< k i,nbr i m∈S:=fun i hi m hm =>
  (QW.1 (e5 i hi m hm)).2
 have iy:∀i∈S,∀l (y:E3),inner ℝ (u i) y=h i→ inner ℝ (u (nbr i l)) y =
   h (nbr i l)→ lS u nbr i h' l =
    (inner ℝ (u (nbr i l)) (y-c0)-inner ℝ (u i) (u (nbr i l))*inner ℝ (u i) (y-c0)) /
     √(1-inner ℝ (u i) (u (nbr i l))^2):=by
  intro i hi l y i3 hyl
  simp only[lS,s6,ipSubR,i3,hyl]
 have hE:∀i∈S,∀m< k i,
   edL (k i) (θ i) (lS u nbr i h') m =
    vol3 (X i m-X i ((m+k i-1)%k i)) (u i) (u (nbr i m)) /
     √(1-inner ℝ (u i) (u (nbr i m))^2) ∧
   Metric.diam (pF S u h i∩pF S u h (nbr i m)) =
    vol3 (X i m-X i ((m+k i-1)%k i)) (u i) (u (nbr i m)) /
     √(1-inner ℝ (u i) (u (nbr i m))^2) ∧
   0≤ vol3 (X i m-X i ((m+k i-1)%k i)) (u i) (u (nbr i m)) ∧
   X i m-X i ((m+k i-1)%k i) =
    (vol3 (X i m-X i ((m+k i-1)%k i)) (u i) (u (nbr i m)) /
     (1-inner ℝ (u i) (u (nbr i m))^2))•cr32 (u i) (u (nbr i m)):=by
  intro i hi m hm
  set mp:=(m+k i-1)%k i with qp
  have s4:mp< k i:=Zx _ (o7 i hi)
  have na:(mp+1)%k i=m:=suMP hm
  have zv:0< vol3 (u i) (u (nbr i mp)) (u (nbr i m)):=by
   have:=b6 i hi mp s4;rwa [na] at this
  have sd:=b6 i hi m hm
  have hX1:inner ℝ (u (nbr i m)) (X i mp)=h (nbr i m):=by
   have:=kz i hi mp s4;rwa [na] at this
  obtain ⟨f4,hW,co⟩:=faID hu hi (fe i hi m hm) (fe i hi mp s4)
   (fe i hi _ (z4 i hi m hm)) (hL.nondeg i hi m hm) (wz i hi mp s4) (du i hi mp s4)
   hX1 (ia i hi mp s4) (wz i hi m hm) (du i hi m hm) (ia i hi m hm) (kz i hi m hm)
   zv sd
  refine ⟨?_,f4,hW,co⟩
  have t2:(lS u nbr i h' ((m+1)%k i) -
    lS u nbr i h' m*Real.cos (θ i m))/Real.sin (θ i m) =
    vol3 (X i m-c0) (u i) (u (nbr i m))/√(1-inner ℝ (u i) (u (nbr i m))^2):=by
   rw[iy i hi _ (X i m) (du i hi m hm) (kz i hi m hm),
    iy i hi m (X i m) (du i hi m hm) (ia i hi m hm)]
   exact edHR (hu i hi) (hu _ (fe i hi m hm)) (hL.sin_ne i hi m hm)
    (hL.nondeg i hi m hm) (hL.nondeg i hi _ (z4 i hi m hm)) (hL.sin_eq i hi m hm)
    (hL.cos_eq i hi m hm)
  have t1:(lS u nbr i h' mp-lS u nbr i h' m*Real.cos (θ i mp)) /
    Real.sin (θ i mp) =
    -vol3 (X i mp-c0) (u i) (u (nbr i m))/√(1-inner ℝ (u i) (u (nbr i m))^2):=by
   rw[iy i hi mp (X i mp) (du i hi mp s4) (ia i hi mp s4),
    iy i hi m (X i mp) (du i hi mp s4) hX1]
   have hs:=hL.sin_eq i hi mp s4
   have hc:=hL.cos_eq i hi mp s4
   rw[na] at hs hc
   exact edHL (hu i hi) (hu _ (fe i hi m hm)) (hL.sin_ne i hi mp s4)
    (hL.nondeg i hi m hm) (hL.nondeg i hi mp s4) hs hc
  unfold edL
  rw[←qp,t1,t2,vo3SL2 (X i m) (X i mp)]
  rw[vo3SL2 (X i m) c0,vo3SL2 (X i mp) c0]
  ring
 refine ⟨h',λ i hi↦ by simp only [s6];linarith [f2 i hi],k,nbr,θ,T',e7,hL,e5,
  c9,λ i hi m hm↦ (hE i hi m hm).1.trans (hE i hi m hm).2.1.symm,?_,?_⟩
 ·intro i hi j hj cm
  obtain ⟨x4,e6⟩:=QW.1 hj
  obtain ⟨m,hm,γ,α,β,hα,hβ,i8⟩:=gk i hi (u j)
  have hb:=z4 i hi m hm
  apply Metric.diam_subsingleton
  exact faIS hu f3 hi e6 (fe i hi m hm) (fe i hi _ hb) x4
   (Ne.symm (cm m hm)) (Ne.symm (cm _ hb)) (QW.1 (e5 i hi m hm)).1
   (QW.1 (e5 i hi _ hb)).1 (b6 i hi m hm).ne' (wz i hi m hm)
   (du i hi m hm) (ia i hi m hm) (kz i hi m hm) hα hβ i8
 ·intro i hi
  exact faAP hu f3 hi c0 (o7 i hi) (X i) (du i hi) (ia i hi) (kz i hi)
   (e5 i hi) (hL.nondeg i hi) (λ m hm↦ (hE i hi m hm).1)
   (λ m hm↦ (hE i hi m hm).2.2.1) (λ m hm↦ (hE i hi m hm).2.2.2) (gk i hi)
end
end FacetLinksProof
section FanTheorem
open scoped BigOperators
noncomputable section
open Classical
variable {ι:Type*}
theorem noNPO4 {S:Finset ι} {W:ι→ι→ℝ}
  (ha7:∀ε>0,∃M:ι→ι→ℝ,NoNP S M ∧
   ∀i∈S,∀j∈S,|M i j-W i j|<ε):
  NoNP S W:=by
 intro f g b8
 obtain ⟨hA,hD⟩:=grONP b8
 choose M hM hMW using λ n:ℕ↦ ha7 (1/((n:ℝ)+1)) (by positivity)
 have ay:∀i∈S,∀j∈S,
   Filter.Tendsto (λ n↦ M n i j) Filter.atTop (nhds (W i j)):=by
  intro i hi j hj
  rw[Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N,hN⟩:=exists_nat_one_div_lt hε
  refine ⟨N,λ n hn↦ ?_⟩
  rw[Real.dist_eq]
  calc
   |M n i j-W i j|<1/((n:ℝ)+1):=hMW n i hi j hj
   _≤1/((N:ℝ)+1):=by
     gcongr
   _<ε:=hN
 have px:∀p q:ι→ℝ,Filter.Tendsto (λ n↦ biF S (M n) p q) Filter.atTop
   (nhds (biF S W p q)):=by
  intro p q
  unfold biF
  refine ZX _ λ i hi↦ ZX _ λ j hj↦ ?_
  exact ((ay i hi j hj).mul Zg).mul Zg
 have hAt:=px f f
 have hCt:=px g g
 have hBt:=(px f g).add (px g f)
 have hDt:=((Zg (x:=(4:ℝ))).mul hAt |>.mul hCt).sub (hBt.pow 2)
 have e1:=hAt.eventually (XM hA)
 have e2:=hDt.eventually (lt_mem_nhds hD)
 obtain ⟨n,uh,ug⟩:=(e1.and e2).exists
 apply hM n f g
 intro a b a6
 rw[quFC]
 have:=biNOD uh ug a b a6
 linarith
theorem noNPO {S:Finset ι} {W:ι→ι→ℝ} (r:ι→ℝ)
  (hr:∀i∈S,r i≠0) (h:NoNP S (λ i j↦ r i*W i j*r j)):
  NoNP S W:=by
 intro f g b8
 apply h (λ i↦ f i/r i) (λ i↦ g i/r i)
 intro a b a6
 have:=b8 a b a6
 convert this using 1
 unfold quF
 refine Qa rfl λ i hi↦ Qa rfl λ j hj↦ ?_
 have hri:=hr i hi
 have hrj:=hr j hj
 field_simp
theorem poHC {S:Finset ι} {u:ι→ E3} {h:ι→ℝ}
  (hu:∀i∈S,‖u i‖=1) (f7:Bornology.IsBounded (poK S u h))
  (f3:FaP S u h):
  ∀U⊆S,U.Nonempty→ U≠S→∃i∈U,∃j∈S,j∉U∧poH S u h i j<0:=
 poHCA hu f7 f3
theorem poFL {S:Finset ι} {u:ι→ E3} {h:ι→ℝ}
  (hu:∀i∈S,‖u i‖=1) (f7:Bornology.IsBounded (poK S u h))
  (f3:FaP S u h):
  ∃h':ι→ℝ,(∀i∈S,0< h' i) ∧
   ∃(k:ι→ℕ) (nbr:ι→ℕ→ι) (θ:ι→ℕ→ℝ) (T:Finset (ι×ι×ι)),
    (∀i∈S,VaG (k i) (θ i))∧LiD S u k nbr θ T ∧
    (∀i∈S,∀m< k i,nbr i m∈S.erase i) ∧
    (∀i∈S,∀m< k i,∀m'< k i,nbr i m=nbr i m'→ m=m') ∧
    (∀i∈S,∀m< k i,edL (k i) (θ i) (lS u nbr i h') m =
     Metric.diam (pF S u h i∩pF S u h (nbr i m))) ∧
    (∀i∈S,∀j∈S.erase i,(∀m< k i,nbr i m≠j) →
     Metric.diam (pF S u h i∩pF S u h j)=0) ∧
    (∀i∈S,0< poF (k i) (θ i) (lS u nbr i h')):=
 poFLP hu f7 f3
theorem poFF {S:Finset ι} {u:ι→ E3} {h:ι→ℝ}
  (hu:∀i∈S,‖u i‖=1) (f7:Bornology.IsBounded (poK S u h))
  (f3:FaP S u h):
  ∃h':ι→ℝ,(∀i∈S,0< h' i) ∧
   ∃(k:ι→ℕ) (θ:ι→ℕ→ℝ) (G:ι→(ι→ℝ)→ℕ→ℝ),
    (∀i∈S,VaG (k i) (θ i)) ∧
    (∀f:ι→ℝ,∀i∈S,-∑j∈S,poH S u h i j*f j =
     poB (k i) (θ i) (G i h') (G i f)) ∧
    (∀f:ι→ℝ,-quF S (poH S u h) f =
     ∑i∈S,h' i*poF (k i) (θ i) (G i f)) ∧
    (∀i∈S,0< poF (k i) (θ i) (G i h')):=by
 obtain ⟨h',s6,k,nbr,θ,T,hθ,hL,e5,c9,w8,k6,gz⟩:=
  poFL hu f7 f3
 have t7:∀f:ι→ℝ,∀i∈S,-∑j∈S,poH S u h i j*f j =
   poB (k i) (θ i) (lS u nbr i h') (lS u nbr i f):=
  λ f i hi↦ faROE h' hi (e5 i hi) (c9 i hi) (w8 i hi) (k6 i hi) f
 exact ⟨h',s6,k,θ,λ i f↦ lS u nbr i f,hθ,t7,
  faFSO hL _ h' t7,gz⟩
theorem poHNN {S:Finset ι} {u:ι→ E3} {h:ι→ℝ}
  (hu:∀i∈S,‖u i‖=1) (f7:Bornology.IsBounded (poK S u h))
  (f3:FaP S u h):
  NoNP S (poH S u h):=by
 obtain ⟨h',s6,k,θ,G,hθ,t7,ch,gz⟩:=poFF hu f7 f3
 exact noNPO2 (poHS S u h)
  (λ i _ j _ a9↦ poHON S u h a9)
  (poHC hu f7 f3) h' s6 k θ hθ G t7 ch gz
theorem faSE {S:Finset ι} {u:ι→ E3} {T:Finset (Finset ι)}
  (a4:SF S u T) (hu:∀i∈S,‖u i‖=1) (e9:∀i∈S,∃τ∈T,i∈τ)
  {W:ι→ι→ℝ} (k5:∀i j,W i j=W j i)
  (b8:∀i∈S,∀j∈S,i≠j→ W i j≤0)
  (d9:∀i∈S,∀j∈S,i≠j→ W i j≠0→ FaE T i j)
  (i6:∀i∈S,∑j∈S,W i j•u j=0):
  ∃(g:Finset ι→ E3) (h:ι→ℝ),FaS S u T W g h:=by
 obtain ⟨g,hg⟩:=faGE a4 e9 k5 d9 i6
 obtain ⟨h,hs⟩:=hg.faS a4 hu e9 b8
 exact ⟨g,h,hs⟩
theorem faMA {S:Finset ι} {u:ι→ E3} {T:Finset (Finset ι)}
  (a4:SF S u T) (hu:∀i∈S,‖u i‖=1)
  (c9:∀i∈S,∀j∈S,u i=u j→ i=j) (e9:∀i∈S,∃τ∈T,i∈τ)
  {W:ι→ι→ℝ} (k5:∀i j,W i j=W j i)
  (b8:∀i∈S,∀j∈S,i≠j→ W i j≤0)
  (d9:∀i∈S,∀j∈S,i≠j→ W i j≠0→ FaE T i j)
  (i6:∀i∈S,∑j∈S,W i j•u j=0):
  ∀ε>0,∃h:ι→ℝ,Bornology.IsBounded (poK S u h)∧FaP S u h ∧
   ∀i∈S,∀j∈S,|poH S u h i j-W i j|<ε:=by
 obtain ⟨g,h,hs⟩:=faSE a4 hu e9 k5 b8 d9 i6
 exact a4.maAOS hu c9 e9 d9 i6 hs
theorem faTU {S:Finset ι} {u:ι→ E3} {T:Finset (Finset ι)}
  (a4:SF S u T) (hu:∀i∈S,‖u i‖=1)
  (c9:∀i∈S,∀j∈S,u i=u j→ i=j) (e9:∀i∈S,∃τ∈T,i∈τ)
  {W:ι→ι→ℝ} (k5:∀i j,W i j=W j i)
  (b8:∀i∈S,∀j∈S,i≠j→ W i j≤0)
  (d9:∀i∈S,∀j∈S,i≠j→ W i j≠0→ FaE T i j)
  (i6:∀i∈S,∑j∈S,W i j•u j=0):
  NoNP S W:=by
 apply noNPO4
 intro ε hε
 obtain ⟨h,f7,f3,wb⟩:=faMA a4 hu c9 e9 k5 b8 d9 i6 ε hε
 exact ⟨_,poHNN hu f7 f3,wb⟩
theorem faT {S:Finset ι} {v:ι→ E3} {T:Finset (Finset ι)}
  (a4:SF S v T) (e9:∀i∈S,∃τ∈T,i∈τ) (hv:∀i∈S,v i≠0)
  (kc:∀i∈S,∀j∈S,∀c:ℝ,0< c→ v i=c•v j→ i=j)
  {W:ι→ι→ℝ} (k5:∀i j,W i j=W j i)
  (b8:∀i∈S,∀j∈S,i≠j→ W i j≤0)
  (d9:∀i∈S,∀j∈S,i≠j→ W i j≠0→ FaE T i j)
  (i6:∀i∈S,∑j∈S,W i j•v j=0):
  NoNP S W:=by
 set r:ι→ℝ:=fun i=>‖v i‖
 have hr:∀i∈S,0< r i:=fun i hi=>normPos.2 (hv i hi)
 apply noNPO r λ i hi↦ (hr i hi).ne'
 set u:ι→ E3:=fun i=>(r i)⁻¹•v i
 have yi:SF S u T:=a4.smul _ λ i hi↦ inv_pos.2 (hr i hi)
 have hu:∀i∈S,‖u i‖=1:=by
  intro i hi
  simp only[u,norm_smul,norm_inv,Real.norm_eq_abs,ZB (hr i hi)]
  exact inv_mul_cancel₀ (hr i hi).ne'
 refine faTU yi hu ?_ e9 ?_ ?_ ?_ ?_
 ·intro i hi j hj a9
  apply kc i hi j hj (r i/r j) (Q8 (hr i hi) (hr j hj))
  have:=congrArg (λ w↦ r i•w) a9
  simp only[u,smul_smul,mul_inv_cancel₀ (hr i hi).ne',one_smul] at this
  rw[this,div_eq_mul_inv]
 ·intro i j
  simp only[k5 i j]
  ring
 ·intro i hi j hj a9
  have:=b8 i hi j hj a9
  have:=(hr i hi).le
  have:=(hr j hj).le
  have:0≤ r i*r j:=by positivity
  nlinarith
 ·intro i hi j hj a9 hW
  apply d9 i hi j hj a9
  intro h0
  apply hW
  simp[h0]
 ·intro i hi
  have:=i6 i hi
  calc
   ∑j∈S,(r i*W i j*r j)•u j=r i•∑j∈S,W i j•v j:=by
     rw[QE]
     refine Qa rfl λ j hj↦ ?_
     simp only[u,smul_smul]
     congr 1
     field_simp [(hr j hj).ne']
   _=0:=by rw [this,smul_zero]
end
end FanTheorem
section LiftedFan
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
def liF (X:Finset Plane) (lam mu:Plane→ Plane→ℝ) (s t:Plane→ℝ):ℝ:=
 (1/2)*∑x∈X,∑y∈X,lam x y*((s x-s y)^2+(t x-t y)^2) -
  ∑x∈X,∑y∈X,mu x y*(s x+t y)^2
def liP (x:Plane):E3:=!₂[x 0,x 1,1]
def liV:Plane ⊕ Plane→ E3
 | Sum.inl x=>liP x
 | Sum.inr x=>-liP x
def liM (X:Finset Plane) (lam mu:Plane→ Plane→ℝ):
  Plane ⊕ Plane→ Plane ⊕ Plane→ℝ
 | Sum.inl x,Sum.inl y=>(if x=y then ∑z∈X,(lam x z-mu x z) else 0)-lam x y
 | Sum.inr x,Sum.inr y=>(if x=y then ∑z∈X,(lam x z-mu x z) else 0)-lam x y
 | Sum.inl x,Sum.inr y=>-mu x y
 | Sum.inr x,Sum.inl y=>-mu x y
lemma suSA (X:Finset Plane) (g:Plane→ Plane→ℝ)
  (hg:∀x y,g x y=-g y x):∑x∈X,∑y∈X,g x y=0:=by
 have h:∑x∈X,∑y∈X,g x y=-∑x∈X,∑y∈X,g x y:=by
  conv_rhs=>rw [Xk]
  simp only[←sum_neg_distrib]
  exact Qa rfl λ x _↦ Qa rfl λ y _↦ hg x y
 linarith
lemma suIME (X:Finset Plane) {x:Plane} (hx:x∈X) (c a:ℝ) (b:Plane→ℝ):
  ∑y∈X,(if x=y then c else 0)*a*b y=c*a*b x:=by
 rw[QK x]
 ·simp
 ·intro y _ hyx;simp [Ne.symm hyx]
 ·intro h;exact absurd hx h
theorem liFEQ (X:Finset Plane) (lam mu:Plane→ Plane→ℝ)
  (k7:∀x y,lam x y=lam y x) (f8:∀x y,mu x y=mu y x) (s t:Plane→ℝ):
  liF X lam mu s t=quF (X.disjSum X) (liM X lam mu) (Sum.elim s t):=by
 unfold quF
 rw[sum_disjSum]
 simp only[sum_disjSum,Sum.elim_inl,Sum.elim_inr,liM]
 have t7:∀x∈X,∀f:Plane→ℝ,
   ∑y∈X,((if x=y then ∑z∈X,(lam x z-mu x z) else 0)-lam x y)*f x*f y =
    ∑y∈X,((lam x y-mu x y)*f x*f x-lam x y*f x*f y):=by
  intro x hx f
  simp only[sub_mul,sum_sub_distrib,suIME X hx,sum_mul]
 rw[←sum_add_distrib,←Qh]
 unfold liF
 rw[mul_sum,←sum_sub_distrib,←sum_sub_distrib]
 have:∀x∈X,
   ((1/2)*∑y∈X,lam x y*((s x-s y)^2+(t x-t y)^2) -
    ∑y∈X,mu x y*(s x+t y)^2) -
   ((∑y∈X,((if x=y then ∑z∈X,(lam x z-mu x z) else 0)-lam x y)*s x*s y +
     ∑y∈X,-mu x y*s x*t y) +
    (∑y∈X,-mu x y*t x*s y +
     ∑y∈X,((if x=y then ∑z∈X,(lam x z-mu x z) else 0)-lam x y)*t x*t y)) =
   ∑y∈X,((1/2)*lam x y*(s y^2-s x^2+t y^2-t x^2) +
    (mu x y*t x^2-mu x y*t y^2)+(mu x y*t x*s y-mu x y*s x*t y)):=by
  intro x hx
  rw[t7 x hx s,t7 x hx t,mul_sum]
  simp only[←sum_sub_distrib,←sum_add_distrib]
  refine Qa rfl λ y _↦ ?_
  ring
 rw[Qa rfl this]
 apply suSA
 intro x y
 rw[k7 y x,f8 y x]
 ring
@[simp] lemma liftPt_apply_zero (x:Plane):liP x 0=x 0:=rfl
@[simp] lemma liftPt_apply_one (x:Plane):liP x 1=x 1:=rfl
@[simp] lemma liftPt_apply_two (x:Plane):liP x 2=1:=rfl
lemma liPNZ (x:Plane):liP x≠0:=by
 intro h
 have:=congrArg (λ w:E3↦ w 2) h
 simp at this
lemma liVNZ (i:Plane ⊕ Plane):liV i≠0:=by
 cases i with
 | inl x=>exact liPNZ x
 | inr x=>simpa [liV] using liPNZ x
lemma liPEI (x y:Plane):liP x=liP y↔x=y:=by
 constructor
 ·intro h
  have h0:=congrArg (λ w:E3↦ w 0) h
  have h1:=congrArg (λ w:E3↦ w 1) h
  simp only[liftPt_apply_zero,liftPt_apply_one] at h0 h1
  ext k;fin_cases k<;>simp [h0,h1]
 ·rintro rfl;rfl
lemma liVR (i j:Plane ⊕ Plane) (c:ℝ) (hc:0< c) (h:liV i=c•liV j):
  i=j:=by
 have h2:=congrArg (λ w:E3↦ w 2) h
 cases i with
 | inl x =>
  cases j with
  | inl y =>
   simp[liV] at h2
   subst h2
   simp only[liV,one_smul,liPEI] at h
   rw[h]
  | inr y =>
   simp[liV] at h2
   linarith
 | inr x =>
  cases j with
  | inl y =>
   simp[liV] at h2
   linarith
  | inr y =>
   simp[liV] at h2
   subst h2
   simp only[liV,one_smul,neg_inj,liPEI] at h
   rw[h]
lemma liMS2 (X:Finset Plane) (lam mu:Plane→ Plane→ℝ)
  (k7:∀x y,lam x y=lam y x) (f8:∀x y,mu x y=mu y x) (i j:Plane ⊕ Plane):
  liM X lam mu i j=liM X lam mu j i:=by
 cases i<;>cases j<;>simp only [liM] <;>
  first
  | (rw [f8])
  | (split_ifs with h1 h2 h2<;>subst_vars<;>simp_all)
lemma liMON (X:Finset Plane) (lam mu:Plane→ Plane→ℝ)
  (g4:∀x y,0≤ lam x y) (g7:∀x y,0≤ mu x y) (i j:Plane ⊕ Plane) (a9:i≠j):
  liM X lam mu i j≤0:=by
 cases i with
 | inl x =>
  cases j with
  | inl y =>
   have a7:x≠y:=fun h=>a9 (by rw [h])
   simp[liM,a7,g4 x y]
  | inr y=>simp [liM,g7 x y]
 | inr x =>
  cases j with
  | inl y=>simp [liM,g7 x y]
  | inr y =>
   have a7:x≠y:=fun h=>a9 (by rw [h])
   simp[liM,a7,g4 x y]
lemma liMS (X:Finset Plane) (lam mu:Plane→ Plane→ℝ)
  (g3:∀x y,dist x y≠1→ lam x y=0) (k3:∀x y,dist x y≠diam X→ mu x y=0)
  (i j:Plane ⊕ Plane) (a9:i≠j) (hW:liM X lam mu i j≠0):
  (∃x y,dist x y=1 ∧
   ((i=Sum.inl x∧j=Sum.inl y)∨(i=Sum.inr x∧j=Sum.inr y))) ∨
  (∃x y,dist x y=diam X ∧
   ((i=Sum.inl x∧j=Sum.inr y)∨(i=Sum.inr x∧j=Sum.inl y))):=by
 cases i with
 | inl x =>
  cases j with
  | inl y =>
   have a7:x≠y:=fun h=>a9 (by rw [h])
   refine Or.inl ⟨x,y,?_,Or.inl ⟨rfl,rfl⟩⟩
   by_contra h
   exact hW (by simp [liM,a7,g3 x y h])
  | inr y =>
   refine Or.inr ⟨x,y,?_,Or.inl ⟨rfl,rfl⟩⟩
   by_contra h
   exact hW (by simp [liM,k3 x y h])
 | inr x =>
  cases j with
  | inl y =>
   refine Or.inr ⟨x,y,?_,Or.inr ⟨rfl,rfl⟩⟩
   by_contra h
   exact hW (by simp [liM,k3 x y h])
  | inr y =>
   have a7:x≠y:=fun h=>a9 (by rw [h])
   refine Or.inl ⟨x,y,?_,Or.inr ⟨rfl,rfl⟩⟩
   by_contra h
   exact hW (by simp [liM,a7,g3 x y h])
theorem liMK (X:Finset Plane) (lam mu:Plane→ Plane→ℝ)
  (b9:∀x∈X,∑y∈X,lam x y•(x-y)=∑y∈X,mu x y•(x-y))
  (i:Plane ⊕ Plane) (hi:i∈X.disjSum X):
  ∑j∈X.disjSum X,liM X lam mu i j•liV j=0:=by
 have key:∀x∈X,∀F:Plane→ℝ,
   ∑y∈X,((if x=y then ∑z∈X,(lam x z-mu x z) else 0)-lam x y)*F y +
    ∑y∈X,-mu x y*-F y =
   ∑y∈X,lam x y*(F x-F y)-∑y∈X,mu x y*(F x-F y):=by
  intro x hx F
  have h1:∑y∈X,(if x=y then ∑z∈X,(lam x z-mu x z) else 0)*F y =
    (∑z∈X,(lam x z-mu x z))*F x:=by
   have:=suIME X hx (∑z∈X,(lam x z-mu x z)) 1 F
   simpa using this
  have e:∑y∈X,((if x=y then ∑z∈X,(lam x z-mu x z) else 0)-lam x y)*F y =
    ∑y∈X,(if x=y then ∑z∈X,(lam x z-mu x z) else 0)*F y -
     ∑y∈X,lam x y*F y:=by
   rw[←sum_sub_distrib]
   exact Qa rfl λ y _↦ by ring
  rw[e,h1]
  simp only[neg_mul_neg,mul_sub,sub_mul,sum_sub_distrib,sum_mul]
  ring
 have p9:∀x∈X,∀k:Fin 2,
   ∑y∈X,lam x y*(x k-y k)=∑y∈X,mu x y*(x k-y k):=by
  intro x hx k
  have:=congrArg (λ w:Plane↦ w k) (b9 x hx)
  simpa using this
 have hF:∀x∈X,∀k:Fin 3,
   ∑y∈X,lam x y*(liP x k-liP y k) =
    ∑y∈X,mu x y*(liP x k-liP y k):=by
  intro x hx k
  fin_cases k
  ·simpa using p9 x hx 0
  ·simpa using p9 x hx 1
  ·simp
 rcases i with x | x
 ·have hx:x∈X:=by simpa using hi
  ext k
  rw[sum_disjSum]
  have:=key x hx (λ y↦ liP y k)
  simp only[WithLp.ofLp_add,WithLp.ofLp_sum,WithLp.ofLp_smul,WithLp.ofLp_neg,
   WithLp.ofLp_zero,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,Pi.neg_apply,
   Pi.zero_apply,smul_eq_mul,liM,liV]
  linarith[hF x hx k]
 ·have hx:x∈X:=by simpa using hi
  ext k
  rw[sum_disjSum]
  have:=key x hx (λ y↦ liP y k)
  simp only[WithLp.ofLp_add,WithLp.ofLp_sum,WithLp.ofLp_smul,WithLp.ofLp_neg,
   WithLp.ofLp_zero,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,Pi.neg_apply,
   Pi.zero_apply,smul_eq_mul,liM,liV]
  have h2:∑y∈X,-mu x y*liP y k +
    ∑y∈X,((if x=y then ∑z∈X,(lam x z-mu x z) else 0)-lam x y) *
     -liP y k =
    -(∑y∈X,((if x=y then ∑z∈X,(lam x z-mu x z) else 0)-lam x y) *
      liP y k+∑y∈X,-mu x y*-liP y k):=by
   simp only[mul_neg,neg_mul,sum_neg_distrib]
   ring
  linarith[hF x hx k]
lemma diSC (x y:Plane):dist x y^2=(x 0-y 0)^2+(x 1-y 1)^2:=by
 rw[EuclideanSpace.dist_eq,Zl (Qq λ i _↦ Qe _),
  Fin.sum_univ_two,Real.dist_eq,Real.dist_eq,sq_abs,sq_abs]
lemma diPIL {X:Finset Plane} {x y z:Plane} (hy:y∈X) (hz:z∈X)
  (a7:dist x y=diam X):
  (x 0-y 0)*(z 0-y 0)+(x 1-y 1)*(z 1-y 1)≤ diam X^2 ∧
   ((x 0-y 0)*(z 0-y 0)+(x 1-y 1)*(z 1-y 1)=diam X^2→ z=x):=by
 have ha:(x 0-y 0)^2+(x 1-y 1)^2=diam X^2:=by
  rw[←diSC,a7]
 have hb:(z 0-y 0)^2+(z 1-y 1)^2≤ diam X^2:=by
  rw[←diSC]
  have h1:=dist_le_diam hz hy
  have h0:=Zk (x:=z) (y:=y)
  nlinarith
 refine ⟨by nlinarith [Qe (x 0-z 0),Qe (x 1-z 1)],λ b9↦ ?_⟩
 have h0:(x 0-z 0)^2+(x 1-z 1)^2=0:=by
  nlinarith[Qe (x 0-z 0),Qe (x 1-z 1)]
 have e0:z 0=x 0:=by nlinarith [Qe (x 0-z 0),Qe (x 1-z 1)]
 have e1:z 1=x 1:=by nlinarith [Qe (x 0-z 0),Qe (x 1-z 1)]
 ext k;fin_cases k
 ·exact e0
 ·exact e1
lemma inLP (a:E3) (z:Plane):
  inner ℝ a (liP z)=a 0*z 0+a 1*z 1+a 2:=by
 rw[inEC];simp
lemma inLVI (a:E3) (z:Plane):
  inner ℝ a (liV (Sum.inl z))=a 0*z 0+a 1*z 1+a 2:=inLP a z
lemma inLVI2 (a:E3) (z:Plane):
  inner ℝ a (liV (Sum.inr z))=-(a 0*z 0+a 1*z 1+a 2):=by
 simp only[liV,inner_neg_right,inLP]
lemma liVPS {X:Finset Plane} (f1:¬Collinear ℝ (X:Set Plane)):
  RegularFan.PoS (X.disjSum X) liV:=by
 intro d hd
 by_contra h
 push_neg at h
 have hz:∀x∈X,d 0*x 0+d 1*x 1+d 2=0:=by
  intro x hx
  have h1:=h (Sum.inl x) (by simpa using hx)
  have h2:=h (Sum.inr x) (by simpa using hx)
  rw[inLVI] at h1
  rw[inLVI2] at h2
  linarith
 apply f1
 rcases X.eq_empty_or_nonempty with hX | ⟨p0,t8⟩
 ·rw [hX,W3];exact collinear_empty ℝ _
 by_cases fy:d 0=0∧d 1=0
 ·exfalso
  have h2:d 2=0:=by have:=hz p0 t8;rw [fy.1,fy.2] at this;linarith
  apply hd
  ext i;fin_cases i
  ·exact fy.1
  ·exact fy.2
  ·exact h2
 have hn:0< d 0^2+d 1^2:=by
  rcases not_and_or.1 fy with h0 | h0
  ·have:=Wj h0;nlinarith [Qe (d 1)]
  ·have:=Wj h0;nlinarith [Qe (d 0)]
 rw[XO (Qp.2 t8)]
 refine ⟨!₂[-d 1,d 0],λ p hp↦ ?_⟩
 have z0:=hz p (Qp.1 hp)
 have tz:=hz p0 t8
 refine ⟨(d 0*(p 1-p0 1)-d 1*(p 0-p0 0))/(d 0^2+d 1^2),?_⟩
 ext i;fin_cases i
 ·simp only [vadd_eq_add]
  simp
  field_simp
  linear_combination (d 0)*(z0-tz)
 ·simp only [vadd_eq_add]
  simp
  field_simp
  linear_combination (d 1)*(z0-tz)
def liH (ε:ℝ):Plane ⊕ Plane→ℝ:=
 Sum.elim (λ x↦ 1+ε*(x 0^2+x 1^2)) (λ x↦ 1+ε*(x 0^2+x 1^2))
lemma stWS {X:Finset Plane} {ε:ℝ} {B:Finset (Plane ⊕ Plane)} {a:E3}
  (h:RegularFan.StW (X.disjSum X) liV (liH ε) B a):
  RegularFan.StW (X.disjSum X) liV (liH ε) (B.image Sum.swap) (-a):=by
 intro m hm
 have e8:m.swap∈X.disjSum X:=by cases m<;>simpa using hm
 obtain ⟨h1,h2⟩:=h m.swap e8
 have hi9:inner ℝ (-a) (liV m)=inner ℝ a (liV m.swap):=by
  cases m<;>simp [liV,inner_neg_left,inner_neg_right]
 have hht:liH ε m=liH ε m.swap:=by cases m<;>rfl
 have e5:m∈B.image Sum.swap↔m.swap∈B:=by
  rw[Finset.mem_image]
  constructor
  ·rintro ⟨b,hb,rfl⟩;simpa using hb
  ·intro hb;exact ⟨_,hb,Sum.swap_swap _⟩
 rw[hi9,hht,e5]
 exact ⟨h1,h2⟩
lemma ciW {X:Finset Plane} {ε:ℝ} (hε:0<ε) (c:Plane) (ρ:ℝ) (hρ:0≤ρ)
  (hc:ε*(c 0^2+c 1^2)<1) (B:Finset (Plane ⊕ Plane))
  (hB:∀z∈X,(Sum.inl z∈B→(z 0-c 0)^2+(z 1-c 1)^2=ρ) ∧
   (Sum.inl z∉B→ρ<(z 0-c 0)^2+(z 1-c 1)^2))
  (hBr:∀z,Sum.inr z∉B):
  RegularFan.StW (X.disjSum X) liV (liH ε) B
   !₂[2*ε*c 0,2*ε*c 1,1-ε*(c 0^2+c 1^2)+ε*ρ]:=by
 rintro (z | z) hz
 ·have j9:z∈X:=by simpa using hz
  rw[inLVI]
  simp only[liH,Sum.elim_inl]
  obtain ⟨h1,h2⟩:=hB z j9
  refine ⟨λ h↦ ?_,λ h↦ ?_⟩
  ·have:=h1 h
   simp
   linear_combination (-ε)*this
  ·have:=h2 h
   simp
   nlinarith
 ·refine ⟨λ h↦ absurd h (hBr z),λ _↦ ?_⟩
  rw[inLVI2]
  simp only[liH,Sum.elim_inr]
  simp
  nlinarith[Qd hε.le (Qe (z 0+c 0)),Qd hε.le (Qe (z 1+c 1)),
   Qd hε.le hρ]
lemma coEOS {x y:Plane} (h:(x 0-y 0)^2+(x 1-y 1)^2=0):
  x=y:=by
 have h0:x 0=y 0:=by nlinarith [Qe (x 0-y 0),Qe (x 1-y 1)]
 have h1:x 1=y 1:=by nlinarith [Qe (x 0-y 0),Qe (x 1-y 1)]
 ext i;fin_cases i
 ·exact h0
 ·exact h1
lemma liPD {x y:Plane} (a7:x≠y):
  ∃d:E3,inner ℝ d (liP x)=1∧inner ℝ d (liP y)=0:=by
 set n:=(x 0-y 0)^2+(x 1-y 1)^2
 have hn:n≠0:=fun h=>a7 (coEOS h)
 refine ⟨!₂[(x 0-y 0)/n,(x 1-y 1)/n,-((x 0-y 0)*y 0+(x 1-y 1)*y 1)/n],
  ?_,?_⟩
 ·rw [inLP];simp;field_simp;ring
 ·rw [inLP];simp;field_simp;ring
lemma liVDS (i:Plane ⊕ Plane):∃d:E3,inner ℝ d (liV i)=1:=by
 rcases i with z | z
 ·exact ⟨!₂[0,0,1],by rw [inLVI];simp⟩
 ·exact ⟨!₂[0,0,-1],by rw [inLVI2];simp⟩
lemma liVD (i j:Plane ⊕ Plane) (h:Sum.elim id id i≠Sum.elim id id j):
  ∃d:E3,inner ℝ d (liV i)=1∧inner ℝ d (liV j)=0:=by
 rcases i with x | x<;>rcases j with y | y<;>simp only [Sum.elim_inl,Sum.elim_inr,id] at h
 ·exact liPD h
 ·obtain ⟨d,h1,h2⟩:=liPD h
  exact ⟨d,h1,by simp [liV,inner_neg_right,h2]⟩
 ·obtain ⟨d,h1,h2⟩:=liPD h
  exact ⟨-d,by simp [liV,inner_neg_right,h1],by simp [liV,h2]⟩
 ·obtain ⟨d,h1,h2⟩:=liPD h
  exact ⟨-d,by simp [liV,inner_neg_right,h1],by simp [liV,inner_neg_right,h2]⟩
lemma liHDP {i j:Plane ⊕ Plane} (h:Sum.elim id id i≠Sum.elim id id j):
  RegularFan.HaD liV {i,j}:=by
 convert RegularFan.haDP (liVD i j h) (liVD j i (Ne.symm h))
lemma diWE {X:Finset Plane} {x y:Plane} (hx:x∈X) (hy:y∈X)
  (a7:dist x y=diam X) (hD:0< diam X):
  ∀ᶠ ε in 𝓝[>] (0:ℝ),∃a,RegularFan.StW (X.disjSum X) liV (liH ε)
   {Sum.inl x,Sum.inr y} a:=by
 set D:=diam X
 have s8:(x 0-y 0)^2+(x 1-y 1)^2=D^2:=by rw [←diSC,a7]
 have hD3:D^2≠0:=by positivity
 set sx:=x 0^2+x 1^2
 set sy:=y 0^2+y 1^2
 set q:Plane→ℝ:=fun z =>
  (x 0-y 0)*(z 0-(x 0+y 0)/2)+(x 1-y 1)*(z 1-(x 1+y 1)/2)
 set A:Plane→ℝ:=fun z=>2/D^2*q z
 set Bc:Plane→ℝ:=fun z=>(sx+sy)/D^2*q z+(sx-sy)/2
 set a:ℝ→ E3:=fun ε =>
  !₂[(2/D^2+ε*(sx+sy)/D^2)*(x 0-y 0),
   (2/D^2+ε*(sx+sy)/D^2)*(x 1-y 1),
   ε*(sx-sy)/2-(2/D^2+ε*(sx+sy)/D^2) *
    ((x 0-y 0)*(x 0+y 0)/2+(x 1-y 1)*(x 1+y 1)/2)]
 have e7:∀ε z,inner ℝ (a ε) (liP z)=A z+ε*Bc z:=by
  intro ε z
  rw[inLP]
  simp[a,A,Bc,q]
  field_simp
  ring
 have hqx:q x=D^2/2:=by simp only [q];linear_combination s8/2
 have ou:q y=-(D^2/2):=by simp only [q];linear_combination -s8/2
 have bt:∀{p r s w:ℝ},p< r→∀ᶠ ε in 𝓝[>] (0:ℝ),p+ε*s< r+ε*w:=by
  intro p r s w n8
  have h1:Tendsto (λ ε:ℝ↦ p+ε*s) (𝓝[>] 0) (𝓝 p):=by
   apply tendsto_nhdsWithin_of_tendsto_nhds
   have:Continuous (λ ε:ℝ↦ p+ε*s):=by fun_prop
   simpa using this.tendsto 0
  have h2:Tendsto (λ ε:ℝ↦ r+ε*w) (𝓝[>] 0) (𝓝 r):=by
   apply tendsto_nhdsWithin_of_tendsto_nhds
   have:Continuous (λ ε:ℝ↦ r+ε*w):=by fun_prop
   simpa using this.tendsto 0
  exact h1.eventually_lt h2 n8
 have key:∀z∈X,∀ᶠ ε in 𝓝[>] (0:ℝ),
   (z≠x→ A z+ε*Bc z<1+ε*(z 0^2+z 1^2)) ∧
   (z≠y→-1+ε*(-(z 0^2+z 1^2))< A z+ε*Bc z):=by
  intro z hz
  refine Filter.Eventually.and ?_ ?_
  ·by_cases oc:z=x
   ·exact Qc λ _ h↦ absurd oc h
   ·obtain ⟨d6,b9⟩:=diPIL hy hz a7
    have c7:(x 0-y 0)*(z 0-y 0)+(x 1-y 1)*(z 1-y 1)< D^2:=
     Qo d6 λ h↦ oc (b9 h)
    have:A z<1:=by
     simp only[A,q]
     rw[div_mul_eq_mul_div,ZJ (by positivity)]
     nlinarith
    filter_upwards [bt (s:=Bc z) (w:=z 0^2+z 1^2) this] with ε hε _
    exact hε
  ·by_cases ga:z=y
   ·exact Qc λ _ h↦ absurd ga h
   ·obtain ⟨d6,b9⟩:=diPIL hx hz (by rw [dist_comm];exact a7)
    have c7:(y 0-x 0)*(z 0-x 0)+(y 1-x 1)*(z 1-x 1)< D^2:=
     Qo d6 λ h↦ ga (b9 h)
    have:-1< A z:=by
     simp only[A,q]
     rw[div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
     nlinarith
    filter_upwards [bt (s:=-(z 0^2+z 1^2)) (w:=Bc z) this] with ε hε _
    exact hε
 rw[←Qb] at key
 filter_upwards [key] with ε hε
 refine ⟨a ε,?_⟩
 rintro (z | z) hz
 ·have j9:z∈X:=by simpa using hz
  rw[inLVI,←inLP,e7]
  simp only[liH,Sum.elim_inl,Finset.mem_insert,Finset.mem_singleton,Sum.inl.injEq,
   reduceCtorEq,or_false]
  refine ⟨λ h↦ ?_,λ h↦ (hε z j9).1 h⟩
  subst h
  simp only[A,Bc,hqx]
  field_simp
  ring
 ·have j9:z∈X:=by simpa using hz
  rw[inLVI2,←inLP,e7]
  simp only[liH,Sum.elim_inr,Finset.mem_insert,Finset.mem_singleton,Sum.inr.injEq,
   reduceCtorEq,false_or]
  refine ⟨λ h↦ ?_,λ h↦ ?_⟩
  ·subst h
   simp only[A,Bc,ou]
   field_simp
   ring
  ·have:=(hε z j9).2 h
   linarith
lemma diPON {X:Finset Plane} (c5:IsSeparated X)
  (f1:¬Collinear ℝ (X:Set Plane)):0< diam X:=by
 obtain ⟨p,hp,q,hq,a8⟩:∃p∈X,∃q∈X,p≠q:=by
  by_contra h
  push_neg at h
  apply f1
  rcases X.eq_empty_or_nonempty with hX | ⟨p,hp⟩
  ·rw [hX,W3];exact collinear_empty ℝ _
  ·refine (collinear_singleton (k:=ℝ) p).subset λ q hq↦ ?_
   exact (h q hq p hp).symm ▸ rfl
 have h1:=c5 p hp q hq a8
 have h2:=dist_le_diam hp hq
 linarith
lemma liBW {X:Finset Plane} (c5:IsSeparated X)
  (f1:¬Collinear ℝ (X:Set Plane)):
  ∃ε>0,
   (∀x∈X,∃a,RegularFan.StW (X.disjSum X) liV (liH ε) {Sum.inl x} a) ∧
   (∀x∈X,∀y∈X,dist x y=1 →
    ∃a,RegularFan.StW (X.disjSum X) liV (liH ε) {Sum.inl x,Sum.inl y} a) ∧
   (∀x∈X,∀y∈X,dist x y=diam X →
    ∃a,RegularFan.StW (X.disjSum X) liV (liH ε) {Sum.inl x,Sum.inr y} a):=by
 set Mx:=∑x∈X,(x 0^2+x 1^2)
 have xn:∀x∈X,x 0^2+x 1^2≤ Mx:=fun x hx =>
  QB            (f:=fun x:Plane=> x 0^2+x 1^2)
   (λ _ _↦ by positivity) hx
 have b62:∀ᶠ ε in 𝓝[>] (0:ℝ),0<ε∧ε*(1+Mx)<1:=by
  refine Filter.Eventually.and self_mem_nhdsWithin ?_
  have h:Tendsto (λ ε:ℝ↦ ε*(1+Mx)) (𝓝[>] 0) (𝓝 0):=by
   apply tendsto_nhdsWithin_of_tendsto_nhds
   have:Continuous (λ ε:ℝ↦ ε*(1+Mx)):=by fun_prop
   simpa using this.tendsto 0
  exact h.eventually_lt_const one_pos
 have hD:=diPON c5 f1
 have b61:∀ᶠ ε in 𝓝[>] (0:ℝ),∀x∈X,∀y∈X,dist x y=diam X →
   ∃a,RegularFan.StW (X.disjSum X) liV (liH ε) {Sum.inl x,Sum.inr y} a:=by
  rw[Qb]
  intro x hx
  rw[Qb]
  intro y hy
  by_cases h:dist x y=diam X
  ·filter_upwards [diWE hx hy h hD] with ε hε _
   exact hε
  ·exact Qc λ _ h'↦ absurd h' h
 obtain ⟨ε,⟨hε,hεM⟩,f4⟩:=(b62.and b61).exists
 have hM0:0≤ Mx:=Qq λ _ _↦ by positivity
 have p6:∀c:Plane,c 0^2+c 1^2≤ Mx→ε*(c 0^2+c 1^2)<1:=by
  intro c hc
  nlinarith
 refine ⟨ε,hε,λ x hx↦ ?_,λ x hx y hy a7↦ ?_,f4⟩
 ·refine ⟨_,ciW hε x 0 le_rfl (p6 x (xn x hx)) {Sum.inl x} (λ z hz↦ ?_)
   (by simp)⟩
  simp only[Finset.mem_singleton,Sum.inl.injEq]
  refine ⟨λ h↦ by subst h;ring,λ h↦ ?_⟩
  by_contra d6
  push_neg at d6
  exact h (coEOS (Q0 d6 (by positivity)))
 ·have p4:x≠y:=by
   intro h;rw [h,Q3] at a7;exact QN a7
  have gv:(x 0-y 0)^2+(x 1-y 1)^2=1:=by rw [←diSC,a7];norm_num
  set c:Plane:=!₂[(x 0+y 0)/2,(x 1+y 1)/2]
  have f2:c 0=(x 0+y 0)/2:=by simp [c]
  have k4:c 1=(x 1+y 1)/2:=by simp [c]
  have hcM:c 0^2+c 1^2≤ Mx:=by
   rw[f2,k4]
   nlinarith[xn x hx,xn y hy,Qe (x 0-y 0),Qe (x 1-y 1)]
  refine ⟨_,ciW hε c (1/4) (by norm_num) (p6 c hcM) {Sum.inl x,Sum.inl y}
   (λ z hz↦ ?_) (by simp)⟩
  rw[f2,k4]
  simp only[Finset.mem_insert,Finset.mem_singleton,Sum.inl.injEq]
  refine ⟨λ h↦ ?_,λ h↦ ?_⟩
  ·rcases h with rfl | rfl
   ·linear_combination gv/4
   ·linear_combination gv/4
  ·push_neg at h
   have h1:=c5 z hz x hx h.1
   have h2:=c5 z hz y hy h.2
   have e1:=diSC z x
   have e2:=diSC z y
   have:1≤ dist z x^2:=by nlinarith
   have:1≤ dist z y^2:=by nlinarith
   nlinarith
theorem liFE {X:Finset Plane} (c5:IsSeparated X)
  (f1:¬Collinear ℝ (X:Set Plane)):
  ∃T:Finset (Finset (Plane ⊕ Plane)),SF (X.disjSum X) liV T ∧
   (∀i∈X.disjSum X,∃τ∈T,i∈τ) ∧
   (∀x∈X,∀y∈X,dist x y=1 →
    FaE T (Sum.inl x) (Sum.inl y)∧FaE T (Sum.inr x) (Sum.inr y)) ∧
   (∀x∈X,∀y∈X,dist x y=diam X →
    FaE T (Sum.inl x) (Sum.inr y)∧FaE T (Sum.inr x) (Sum.inl y)):=by
 set S:=X.disjSum X with hS
 obtain ⟨ε,hε,kc,f9,f4⟩:=liBW c5 f1
 obtain ⟨k,hk,hkinj⟩:∃k:Plane ⊕ Plane→ℕ,(∀m,1≤ k m)∧Set.InjOn k (S:Set _):=by
  refine ⟨λ m↦ if h:m∈S then (S.equivFin ⟨m,h⟩:ℕ)+1 else 1,
   λ m↦ by dsimp only;split_ifs<;>omega,?_⟩
  intro m hm m' e8 h
  simp only[Qp] at hm e8
  simp only[hm,e8,dif_pos,add_left_inj] at h
  have:=S.equivFin.injective (Fin.ext h)
  simpa using this
 set Good:ℝ→ Finset (Plane ⊕ Plane)→ Prop:=fun t B =>
  ∃a,RegularFan.Feas S liV (λ m↦ liH ε m+t^k m) a ∧
   ∀m∈B,m∈S→ inner ℝ a (liV m)=liH ε m+t^k m with yr
 have kd:∀{B:Finset (Plane ⊕ Plane)} {a0:E3},
   RegularFan.StW S liV (liH ε) B a0→ RegularFan.HaD liV B →
   ∀ᶠ t in 𝓝[>] (0:ℝ),Good t B:=fun hw hd=>RegularFan.evWP hk hw hd
 have a5:∀{x y:Plane},x≠y→∀(i j:Plane ⊕ Plane),
   (i=Sum.inl x∨i=Sum.inr x)→(j=Sum.inl y∨j=Sum.inr y) →
   Sum.elim id id i≠Sum.elim id id j:=by
  intro x y a7 i j hi hj
  rcases hi with rfl | rfl<;>rcases hj with rfl | rfl<;>simpa using a7
 have vn:∀ᶠ t in 𝓝[>] (0:ℝ),∀x∈X,Good t {Sum.inl x}∧Good t {Sum.inr x}:=by
  rw[Qb]
  intro x hx
  obtain ⟨a,ha⟩:=kc x hx
  refine (kd ha (RegularFan.haDS (liVDS _))).and ?_
  have jx:=stWS ha
  simp only[Finset.image_singleton,Sum.swap_inl] at jx
  exact kd jx (RegularFan.haDS (liVDS _))
 have heu:∀ᶠ t in 𝓝[>] (0:ℝ),∀x∈X,∀y∈X,dist x y=1 →
   Good t {Sum.inl x,Sum.inl y}∧Good t {Sum.inr x,Sum.inr y}:=by
  rw[Qb];intro x hx
  rw[Qb];intro y hy
  by_cases a7:dist x y=1
  ·have p4:x≠y:=by intro h;rw [h,Q3] at a7;exact QN a7
   obtain ⟨a,ha⟩:=f9 x hx y hy a7
   have h1:=kd ha (liHDP (a5 p4 _ _ (Or.inl rfl) (Or.inl rfl)))
   have jx:=stWS ha
   simp only[Finset.image_insert,Finset.image_singleton,Sum.swap_inl] at jx
   have h2:=kd jx (liHDP (a5 p4 _ _ (Or.inr rfl) (Or.inr rfl)))
   filter_upwards [h1,h2] with t d7 o5 _
   exact ⟨d7,o5⟩
  ·exact Qc λ _ h↦ absurd h a7
 have hD:=diPON c5 f1
 have hed:∀ᶠ t in 𝓝[>] (0:ℝ),∀x∈X,∀y∈X,dist x y=diam X →
   Good t {Sum.inl x,Sum.inr y}:=by
  rw[Qb];intro x hx
  rw[Qb];intro y hy
  by_cases a7:dist x y=diam X
  ·have p4:x≠y:=by intro h;rw [h,Q3] at a7;linarith
   obtain ⟨a,ha⟩:=f4 x hx y hy a7
   filter_upwards [kd ha (liHDP (a5 p4 _ _ (Or.inl rfl) (Or.inr rfl)))]
    with t ht _
   exact ht
  ·exact Qc λ _ h↦ absurd h a7
 obtain ⟨t,ht,m1,hr,hu,hd⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),0< t from self_mem_nhdsWithin).and ((RegularFan.evG (S:=S) (v:=liV) (u:=liH ε)
   hk hkinj).and (vn.and (heu.and hed)))).exists
 have b4:(0:ℝ)< t:=ht
 set u:Plane ⊕ Plane→ℝ:=fun m=>liH ε m+t^k m
 have f5:=liVPS f1
 have oq:∀m∈S,0≤ u m:=by
  intro m _
  have:0≤ liH ε m:=by
   rcases m with z | z<;>simp only [liH,Sum.elim_inl,Sum.elim_inr]<;>positivity
  have:0≤ t^k m:=by positivity
  simp only[u];linarith
 have g5:∀{B:Finset (Plane ⊕ Plane)},B⊆S→ Good t B →
   ∃τ∈RegularFan.cones S liV u,B⊆τ:=
  λ qi hB↦ RegularFan.exCOA m1 f5 qi hB
 have gt:∀{i j:Plane ⊕ Plane},i∈S→ j∈S→ i≠j→ Good t {i,j} →
   FaE (RegularFan.cones S liV u) i j:=by
  intro i j hi hj a9 hB
  obtain ⟨τ,hτ,hBτ⟩:=g5 (Finset.insert_subset hi (Z9.2 hj)) hB
  exact ⟨a9,τ,hτ,hBτ (by simp),hBτ (by simp)⟩
 refine ⟨RegularFan.cones S liV u,RegularFan.isSF m1 f5 oq,?_,?_,?_⟩
 ·intro i hi
  have hB:Good t {i}:=by
   rcases i with x | x
   ·exact (hr x (by simpa [hS] using hi)).1
   ·exact (hr x (by simpa [hS] using hi)).2
  obtain ⟨τ,hτ,g9⟩:=g5 (Z9.2 hi) hB
  exact ⟨τ,hτ,g9 (QL i)⟩
 ·intro x hx y hy a7
  have p4:x≠y:=by intro h;rw [h,Q3] at a7;exact QN a7
  obtain ⟨h1,h2⟩:=hu x hx y hy a7
  exact ⟨gt (by simpa [hS] using hx) (by simpa [hS] using hy) (by simpa using p4) h1,
   gt (by simpa [hS] using hx) (by simpa [hS] using hy) (by simpa using p4) h2⟩
 ·intro x hx y hy a7
  refine ⟨gt (by simpa [hS] using hx) (by simpa [hS] using hy) (by simp) (hd x hx y hy a7),
   ?_⟩
  have h2:=hd y hy x hx (by rw [dist_comm];exact a7)
  have:({Sum.inr x,Sum.inl y}:Finset (Plane ⊕ Plane))={Sum.inl y,Sum.inr x}:=
   Finset.pair_comm _ _
  exact gt (by simpa [hS] using hx) (by simpa [hS] using hy) (by simp) (this ▸ h2)
theorem liFNN {X:Finset Plane} (c5:IsSeparated X)
  (f1:¬Collinear ℝ (X:Set Plane))
  (lam mu:Plane→ Plane→ℝ) (g4:∀x y,0≤ lam x y) (g7:∀x y,0≤ mu x y)
  (k7:∀x y,lam x y=lam y x) (f8:∀x y,mu x y=mu y x)
  (g3:∀x y,dist x y≠1→ lam x y=0) (k3:∀x y,dist x y≠diam X→ mu x y=0)
  (b9:∀x∈X,∑y∈X,lam x y•(x-y)=∑y∈X,mu x y•(x-y))
  (s₁ t₁ s₂ t₂:Plane→ℝ):
  ¬∀a b:ℝ,(a≠0∨b≠0) →
   liF X lam mu (λ x↦ a*s₁ x+b*s₂ x) (λ x↦ a*t₁ x+b*t₂ x)<0:=by
 obtain ⟨T,a4,e9,f9,f4⟩:=liFE c5 f1
 have hnp:NoNP (X.disjSum X) (liM X lam mu):=by
  refine faT a4 e9 (λ i _↦ liVNZ i)
   (λ i _ j _ c hc h↦ liVR i j c hc h) (liMS2 X lam mu k7 f8)
   (λ i _ j _ a9↦ liMON X lam mu g4 g7 i j a9) ?_
   (λ i hi↦ liMK X lam mu b9 i hi)
  intro i hi j hj a9 hW
  rcases liMS X lam mu g3 k3 i j a9 hW with
   ⟨x,y,a7,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨x,y,a7,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  ·exact (f9 x (by simpa using hi) y (by simpa using hj) a7).1
  ·exact (f9 x (by simpa using hi) y (by simpa using hj) a7).2
  ·exact (f4 x (by simpa using hi) y (by simpa using hj) a7).1
  ·exact (f4 x (by simpa using hi) y (by simpa using hj) a7).2
 intro b8
 apply hnp (Sum.elim s₁ t₁) (Sum.elim s₂ t₂)
 intro a b a6
 have:=b8 a b a6
 rw[liFEQ X lam mu k7 f8] at this
 convert this using 2
 ext i
 cases i<;>rfl
end
end LiftedFan
section StressSign
open scoped BigOperators Real
noncomputable section
open Classical
theorem liFNN2 {X:Finset Plane} (c5:IsSeparated X)
  (f1:¬Collinear ℝ (X:Set Plane))
  (lam mu:Plane→ Plane→ℝ) (g4:∀x y,0≤ lam x y) (g7:∀x y,0≤ mu x y)
  (k7:∀x y,lam x y=lam y x) (f8:∀x y,mu x y=mu y x)
  (g3:∀x y,dist x y≠1→ lam x y=0) (k3:∀x y,dist x y≠diam X→ mu x y=0)
  (b9:∀x∈X,∑y∈X,lam x y•(x-y)=∑y∈X,mu x y•(x-y))
  (s₁ t₁ s₂ t₂:Plane→ℝ):
  ¬∀a b:ℝ,(a≠0∨b≠0) →
   liF X lam mu (λ x↦ a*s₁ x+b*s₂ x) (λ x↦ a*t₁ x+b*t₂ x)<0:=
 liFNN c5 f1 lam mu g4 g7 k7 f8 g3 k3 b9
  s₁ t₁ s₂ t₂
lemma liFOA (X:Finset Plane) (lam mu:Plane→ Plane→ℝ)
  (f8:∀x y,mu x y=mu y x) (s:Plane→ℝ) (a b:ℝ):
  liF X lam mu (λ x↦ a*1+b*s x) (λ x↦ a*1+b*(-s x)) =
   b^2*(∑x∈X,∑y∈X,lam x y*(s x-s y)^2 -
    ∑x∈X,∑y∈X,mu x y*(s x-s y)^2) -
   4*a^2*∑x∈X,∑y∈X,mu x y:=by
 have ha6:∑x∈X,∑y∈X,mu x y*(s x-s y)=0:=by
  have h:∑x∈X,∑y∈X,mu x y*(s x-s y) =
    -∑x∈X,∑y∈X,mu x y*(s x-s y):=by
   conv_rhs=>rw [Xk]
   rw[←sum_neg_distrib]
   refine Qa rfl λ x _↦ ?_
   rw[←sum_neg_distrib]
   refine Qa rfl λ y _↦ ?_
   rw[f8];ring
  linarith
 have e1:∀x y,(a*1+b*s x-(a*1+b*s y))^2 +
   (a*1+b*-s x-(a*1+b*-s y))^2=2*(b^2*(s x-s y)^2):=by
  intro x y;ring
 have e2:∀x y,(a*1+b*s x+(a*1+b*-s y))^2 =
   4*a^2+4*a*b*(s x-s y)+b^2*(s x-s y)^2:=by
  intro x y;ring
 have key:liF X lam mu (λ x↦ a*1+b*s x) (λ x↦ a*1+b*(-s x)) =
   ∑x∈X,∑y∈X,(b^2*(lam x y*(s x-s y)^2-mu x y*(s x-s y)^2) -
    4*a^2*mu x y-4*a*b*(mu x y*(s x-s y))):=by
  unfold liF
  rw[mul_sum,←sum_sub_distrib]
  refine Qa rfl λ x _↦ ?_
  rw[mul_sum,←sum_sub_distrib]
  refine Qa rfl λ y _↦ ?_
  rw[e1,e2];ring
 rw[key]
 simp only[sum_sub_distrib,←mul_sum,ha6,mul_zero,sub_zero]
theorem stress_sign {X:Finset Plane} (c5:IsSeparated X)
  (f1:¬Collinear ℝ (X:Set Plane))
  (lam mu:Plane→ Plane→ℝ) (g4:∀x y,0≤ lam x y) (g7:∀x y,0≤ mu x y)
  (k7:∀x y,lam x y=lam y x) (f8:∀x y,mu x y=mu y x)
  (g3:∀x y,dist x y≠1→ lam x y=0) (k3:∀x y,dist x y≠diam X→ mu x y=0)
  (b9:∀x∈X,∑y∈X,lam x y•(x-y)=∑y∈X,mu x y•(x-y))
  (z:Plane→ Plane):
  ∑x∈X,∑y∈X,mu x y*‖z x-z y‖^2≤∑x∈X,∑y∈X,lam x y*‖z x-z y‖^2:=by
 have w6:∀x y:Plane,‖z x-z y‖^2=(z x 0-z y 0)^2+(z x 1-z y 1)^2:=by
  intro x y
  rw[XJ,Zl (Qq λ i _↦ Qe _),
   Fin.sum_univ_two]
  simp[sq_abs]
 have p9:∀k:Fin 2,
   ∑x∈X,∑y∈X,mu x y*(z x k-z y k)^2 ≤
    ∑x∈X,∑y∈X,lam x y*(z x k-z y k)^2:=by
  intro k
  set s:Plane→ℝ:=fun x=> z x k
  by_contra c7
  push_neg at c7
  set M:=∑x∈X,∑y∈X,mu x y
  have hM:0< M:=by
   rcases (Qq λ x _↦ Qq λ y _↦ g7 x y:
     0≤ M).eq_or_lt with h0 | h0
   ·exfalso
    have hz:∀x∈X,∀y∈X,mu x y=0:=by
     intro x hx y hy
     have h1:=(Qs λ x _ ↦
      Qq λ y _↦ g7 x y).1 h0.symm x hx
     exact (Qs λ y _↦ g7 x y).1 h1 y hy
    have:∑x∈X,∑y∈X,mu x y*(s x-s y)^2=0:=
     QJ λ x hx↦ QJ λ y hy↦ by rw [hz x hx y hy];ring
    have hl:0≤∑x∈X,∑y∈X,lam x y*(s x-s y)^2:=
     Qq         λ   x _↦ Qq         λ   y _ ↦
      Qd (g4 x y) (Qe _)
    simp only[s] at this hl
    linarith
   ·exact h0
  apply liFNN2 c5 f1 lam mu g4 g7 k7 f8 g3 k3 b9
   (λ _↦ 1) (λ _↦ 1) s (λ x↦ -s x)
  intro a b a6
  rw[liFOA X lam mu f8 s a b]
  rcases a6 with ha | hb
  ·by_cases hb:b=0
   ·subst hb
    have:0< a^2:=by positivity
    nlinarith
   ·have:0< b^2:=by positivity
    have:0≤ a^2:=Qe a
    nlinarith
  ·have:0< b^2:=by positivity
   have:0≤ a^2:=Qe a
   nlinarith
 have h0:=p9 0
 have h1:=p9 1
 simp only[w6,mul_add,sum_add_distrib]
 linarith
end
end StressSign
section FirstOrderLocking
open scoped BigOperators Real
noncomputable section
open Classical
open Locking
def HasSecondOrderExtension (X:Finset Plane) (v:Plane→ Plane):Prop:=
 ∃M δ:ℝ,0<δ∧∀t∈Set.Ioo 0 δ,∃z:Plane→ Plane,
  (∀x∈X,‖z x-t•v x‖≤ M*t^2) ∧
  (∀x∈X,∀y∈X,dist x y=1→1≤ dist (x+z x) (y+z y)) ∧
  (∀x∈X,∀y∈X,dist x y=diam X→ dist (x+z x) (y+z y)≤ diam X)
namespace Locking
section ActiveRows
variable {X:Finset Plane}
def roL (c:ℝ) (x y:X):(X→ Plane) →ₗ[ℝ] ℝ where
 toFun u:=c*inner ℝ ((x:Plane)-y) (u x-u y)
 map_add' u u':=by simp only [Pi.add_apply];rw [add_sub_add_comm,ipAddR];ring
 map_smul' r u:=by
  simp only[Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
  rw[←Xd,ipSmR];ring
lemma roLA (c:ℝ) (x y:X) (u:X→ Plane):
  roL c x y u=c*inner ℝ ((x:Plane)-y) (u x-u y):=rfl
def roB (c:ℝ) (x y:X):(X→ Plane) →L[ℝ] (X→ Plane) →L[ℝ] ℝ:=
 c•(innerSL ℝ (E:=Plane)).bilinearComp
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:X=>Plane) x -
   ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:X=>Plane) y)
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:X=>Plane) x -
   ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:X=>Plane) y)
lemma roBA (c:ℝ) (x y:X) (u u':X→ Plane):
  roB c x y u u'=c*inner ℝ (u x-u y) (u' x-u' y):=by
 simp[roB,ipSubL]
def actA (X:Finset Plane):(X×X) ⊕ (X×X)→(X→ Plane) →ₗ[ℝ] ℝ
 | Sum.inl p=>roL (if dist (p.1:Plane) p.2=1 then 2 else 0) p.1 p.2
 | Sum.inr p=>roL (if dist (p.1:Plane) p.2=diam X then -2 else 0) p.1 p.2
def actB (X:Finset Plane):(X×X) ⊕ (X×X)→(X→ Plane) →L[ℝ] (X→ Plane) →L[ℝ] ℝ
 | Sum.inl p=>roB (if dist (p.1:Plane) p.2=1 then 1 else 0) p.1 p.2
 | Sum.inr p=>roB (if dist (p.1:Plane) p.2=diam X then -1 else 0) p.1 p.2
lemma diSE (x y a b:Plane):
  dist (x+a) (y+b)^2=dist x y^2+2*inner ℝ (x-y) (a-b)+‖a-b‖^2:=by
 rw[distN,distN,show x+a-(y+b)=(x-y)+(a-b) by abel,
  norm_add_sq_real]
lemma acAAA (p:X×X) (u:X→ Plane):
  actA X (Sum.inl p) u+actB X (Sum.inl p) u u =
   (if dist (p.1:Plane) p.2=1 then 1 else 0) *
    (dist ((p.1:Plane)+u p.1) (p.2+u p.2)^2-dist (p.1:Plane) p.2^2):=by
 simp only[actA,actB,roLA,roBA,diSE,ipSelf]
 split_ifs<;>ring
lemma acAAA2 (p:X×X) (u:X→ Plane):
  actA X (Sum.inr p) u+actB X (Sum.inr p) u u =
   (if dist (p.1:Plane) p.2=diam X then 1 else 0) *
    (dist (p.1:Plane) p.2^2-dist ((p.1:Plane)+u p.1) (p.2+u p.2)^2):=by
 simp only[actA,actB,roLA,roBA,diSE,ipSelf]
 split_ifs<;>ring
def ext2 (f:X×X→ℝ):Plane→ Plane→ℝ:=
 λ p q↦ if h:p∈X∧q∈X then f (⟨p,h.1⟩,⟨q,h.2⟩) else 0
lemma ex2C (f:X×X→ℝ) (i:X×X):ext2 f i.1 i.2=f i:=by
 simp[ext2]
lemma suP {M:Type*} [AddCommMonoid M] (H:Plane→ Plane→ M):
  ∑i:X×X,H i.1 i.2=∑p∈X,∑q∈X,H p q:=by
 rw[Fintype.sum_prod_type,←ZG X]
 exact Qa rfl λ p _↦ ZG X (H p)
lemma suPI (c:Plane→ Plane→ℝ) {x0:Plane} (g2:x0∈X) (w:Plane):
  ∑p∈X,∑q∈X,c p q*inner ℝ (p-q) ((if p=x0 then w else 0)-if q=x0 then w else 0)
   = inner ℝ (∑q∈X,(c x0 q+c q x0)•(x0-q)) w:=by
 simp only[ipSubR,mul_sub,sum_sub_distrib]
 have h1:∑p∈X,∑q∈X,c p q*inner ℝ (p-q) (if p=x0 then w else 0) =
   ∑q∈X,c x0 q*inner ℝ (x0-q) w:=by
  rw[QK x0 (λ p _ hp↦ by simp [hp]) (λ h↦ absurd g2 h)]
  simp
 have h2:∑p∈X,∑q∈X,c p q*inner ℝ (p-q) (if q=x0 then w else 0) =
   ∑q∈X,c q x0*inner ℝ (q-x0) w:=by
  refine Qa rfl λ p _↦ ?_
  rw[QK x0 (λ q _ hq↦ by simp [hq]) (λ h↦ absurd g2 h)]
  simp
 rw[h1,h2,sum_inner,←sum_sub_distrib]
 refine Qa rfl λ q _↦ ?_
 rw[inner_smul_left,show q-x0=-(x0-q) by abel,inner_neg_left]
 simp;ring
end ActiveRows
lemma acS {X:Finset Plane} (c5:IsSeparated X) (f1:¬Collinear ℝ (X:Set Plane))
  (η:(X×X) ⊕ (X×X)→ℝ) (hη:∀i,0≤η i) (h0:∑i,η i•actA X i=0)
  (z:X→ Plane):0≤∑i,η i*actB X i z z:=by
 set c1:Plane→ Plane→ℝ:=fun p q =>
  if dist p q=1 then ext2 (λ i:X×X↦ η (Sum.inl i)) p q else 0
 set c2:Plane→ Plane→ℝ:=fun p q =>
  if dist p q=diam X then ext2 (λ i:X×X↦ η (Sum.inr i)) p q else 0
 have k4:∀i:X×X,c1 i.1 i.2 =
   if dist (i.1:Plane) i.2=1 then η (Sum.inl i) else 0:=fun i=>by
  simp only[c1,ex2C]
 have kv:∀i:X×X,c2 i.1 i.2 =
   if dist (i.1:Plane) i.2=diam X then η (Sum.inr i) else 0:=fun i=>by
  simp only[c2,ex2C]
 have wi:∀p q,0≤ c1 p q:=fun p q=>by
  simp only[c1,ext2];split_ifs<;>simp [hη]
 have wg:∀p q,0≤ c2 p q:=fun p q=>by
  simp only[c2,ext2];split_ifs<;>simp [hη]
 set lam:Plane→ Plane→ℝ:=fun p q=>c1 p q+c1 q p
 set mu:Plane→ Plane→ℝ:=fun p q=>c2 p q+c2 q p
 have b9:∀x∈X,∑y∈X,lam  x y•(x-y)=∑y∈X,mu x y•(x-y):=by
  intro x0 g2
  refine ext_inner_right ℝ λ w↦ ?_
  set u:X→ Plane:=fun x=>if (x:Plane)=x0 then w else 0
  have hu:∑i,η i*actA X i u=0:=by
   have:=congrArg (λ f:(X→ Plane) →ₗ[ℝ] ℝ↦ f u) h0
   simpa[LinearMap.sum_apply] using this
  rw[ZQ] at hu
  simp only[actA,roLA] at hu
  have k1:∑i:X×X,η (Sum.inl i)*((if dist (i.1:Plane) i.2=1 then 2 else 0) *
    inner ℝ ((i.1:Plane)-i.2) (u i.1-u i.2)) =
    2*inner ℝ (∑y∈X,lam x0 y•(x0-y)) w:=by
   have hp:=suP (X:=X) (λ p q↦ (2*c1 p q) *
      inner ℝ (p-q) ((if p=x0 then w else 0)-if q=x0 then w else 0))
   beta_reduce at hp
   calc
    _=∑i:X×X,(2*c1 i.1 i.2) *
      inner ℝ ((i.1:Plane)-i.2)
       ((if (i.1:Plane)=x0 then w else 0)-if (i.2:Plane)=x0 then w else 0):=by
      refine Qa rfl λ i _↦ ?_
      simp only[k4,u];split_ifs<;>ring
    _=_:=by
      rw[hp,suPI _ g2,←ipSmL,QE]
      congr 1
      refine Qa rfl λ q _↦ ?_
      rw[smul_smul];congr 1;simp only [lam];ring
  have k2:∑i:X×X,η (Sum.inr i) *
    ((if dist (i.1:Plane) i.2=diam X then -2 else 0) *
    inner ℝ ((i.1:Plane)-i.2) (u i.1-u i.2)) =
    -2*inner ℝ (∑y∈X,mu x0 y•(x0-y)) w:=by
   have hp:=suP (X:=X) (λ p q↦ (-2*c2 p q) *
      inner ℝ (p-q) ((if p=x0 then w else 0)-if q=x0 then w else 0))
   beta_reduce at hp
   calc
    _=∑i:X×X,(-2*c2 i.1 i.2) *
      inner ℝ ((i.1:Plane)-i.2)
       ((if (i.1:Plane)=x0 then w else 0)-if (i.2:Plane)=x0 then w else 0):=by
      refine Qa rfl λ i _↦ ?_
      simp only[kv,u];split_ifs<;>ring
    _=_:=by
      rw[hp,suPI _ g2,←ipSmL,QE]
      congr 1
      refine Qa rfl λ q _↦ ?_
      rw[smul_smul];congr 1;simp only [mu];ring
  rw[k1,k2] at hu
  linarith
 set z':=extV X z
 have j9:∀i:X,z' i=z i:=fun i=>exVM X z i.2
 have hS:=stress_sign c5 f1 lam mu (λ p q↦ Xa (wi p q) (wi q p))
  (λ p q↦ Xa (wg p q) (wg q p)) (λ p q↦ add_comm _ _)
  (λ p q↦ add_comm _ _)
  (λ p q h↦ by simp only [lam,c1,dist_comm q p,Qw h,add_zero])
  (λ p q h↦ by simp only [mu,c2,dist_comm q p,Qw h,add_zero]) b9 z'
 set N:Plane→ Plane→ℝ:=fun p q=>‖z' p-z' q‖^2
 have hNs:∀p q,N p q=N q p:=fun p q=>by simp only [N];rw [norm_sub_rev]
 have ch:∀c:Plane→ Plane→ℝ,∑p∈X,∑q∈X,(c p q+c q p)*N p q =
   2*∑p∈X,∑q∈X,c p q*N p q:=by
  intro c
  simp only[add_mul,sum_add_distrib]
  rw[Xk (f:=fun p q=> c q p*N p q)]
  simp only[hNs];ring
 have hB:∑i,η i*actB X i z z =
   ∑p∈X,∑q∈X,c1 p q*N p q-∑p∈X,∑q∈X,c2 p q*N p q:=by
  simp only[ZQ,actB,roBA,ipSelf]
  rw[Xw,←suP (λ p q↦ c1 p q*N p q),
   ←suP (λ p q↦ c2 p q*N p q),←sum_neg_distrib]
  congr 1
  ·refine Qa rfl λ i _↦ ?_
   simp only[k4,N,j9];split_ifs<;>ring
  ·refine Qa rfl λ i _↦ ?_
   simp only[kv,N,j9];split_ifs<;>ring
 have h1:=ch c1
 have h2:=ch c2
 simp only[lam,mu] at hS
 rw[hB]
 change ∑p∈X,∑q∈X,(c2 p q+c2 q p)*N p q ≤
  ∑p∈X,∑q∈X,(c1 p q+c1 q p)*N p q at hS
 linarith
end Locking
theorem secondOrder_extension {X:Finset Plane} (c5:IsSeparated X)
  (f1:¬Collinear ℝ (X:Set Plane)) (v:Plane→ Plane)
  (hU:∀x∈X,∀y∈X,dist x y=1→0≤ inner ℝ (x-y) (v x-v y))
  (hT:∀x∈X,∀y∈X,dist x y=diam X→ inner ℝ (x-y) (v x-v y)≤0):
  HasSecondOrderExtension X v:=by
 set v':X→ Plane:=fun x=> v x
 have hv:∀i,0≤ actA X i v':=by
  rintro (⟨x,y⟩ | ⟨x,y⟩)
  ·simp only [actA,roLA,v']
   split_ifs with h
   ·have:=hU x x.2 y y.2 h;linarith
   ·simp
  ·simp only [actA,roLA,v']
   split_ifs with h
   ·have:=hT x x.2 y y.2 h;linarith
   ·simp
 obtain ⟨M,δ,hδ,b13⟩:=exSOS (actA X) (actB X)
  (λ η hη h0 z↦ acS c5 f1 η hη h0 z) v' hv
 refine ⟨M,δ,hδ,λ t ht↦ ?_⟩
 obtain ⟨z,hz,z9⟩:=b13 t ht
 refine ⟨extV X z,λ x hx↦ ?_,λ x hx y hy a7↦ ?_,λ x hx y hy a7↦ ?_⟩
 ·rw [exVM X z hx]
  calc
   ‖z ⟨x,hx⟩-t•v x‖=‖(z-t•v') ⟨x,hx⟩‖:=rfl
   _≤‖z-t•v'‖:=norm_le_pi_norm _ _
   _≤ M*t^2:=hz
 ·have h:=z9 (Sum.inl (⟨x,hx⟩,⟨y,hy⟩))
  rw[acAAA] at h
  simp only[a7,if_true,one_mul,one_pow] at h
  rw[exVM X z hx,exVM X z hy]
  nlinarith[Zk (x:=x+z ⟨x,hx⟩) (y:=y+z ⟨y,hy⟩)]
 ·have h:=z9 (Sum.inr (⟨x,hx⟩,⟨y,hy⟩))
  rw[acAAA2] at h
  simp only[a7,if_true,one_mul] at h
  rw[exVM X z hx,exVM X z hy]
  have hD:0≤ diam X:=by rw [←a7];exact Zk
  nlinarith[Zk (x:=x+z ⟨x,hx⟩) (y:=y+z ⟨y,hy⟩)]
end
end FirstOrderLocking
end E99.SecondOrder
end
section
/-
# Erdős Problem 99: H8 for the skeleton of a contact-minimal minimizer from a strict stress

Written by the agent of experiment E-27 of the Erdős 99 workstream,
29 Nov 2026. Report: the project log E-27.

What this file does. SkeletonEHyp.lean derives the row count H8 for the skeleton of a
contact-minimal minimizer `A` from three named hypotheses: `HasPointwiseStress A`,
`StressSign A` and `SecondOrderExtension A`. This file removes the second and the third. They
are the conclusions of N. Stewart's theorems `stress_sign` and `secondOrder_extension` (copied
in SkeletonSecondOrderA.lean and SkeletonSecondOrderB.lean, namespace `E99.SecondOrder`) for
the set `A`, and his theorems apply to every separated set that is not contained in a line. A
contact-minimal minimizer with `3 ≤ n` is such a set. What remains as a hypothesis is an
equilibrium stress in pointwise form that is positive on the unit pairs
(`HasUnitPositiveStress A`, which follows from `HasPointwiseStress A`). This file does not
derive it.
-/
namespace E99.SkeletonGlue
open Set Metric EuclideanGeometry
open scoped InnerProductSpace
open E99.ContactMinimal E99.Skeleton
def HaUPS (A:Finset ℝ²):Prop:=
 ∃lam mu:ℝ²→ℝ²→ℝ,
  (∀x y,0≤ lam x y)∧(∀x y,0≤ mu x y) ∧
  (∀x y,lam x y=lam y x)∧(∀x y,mu x y=mu y x) ∧
  (∀x y,dist x y≠1→ lam x y=0) ∧
  (∀x y,dist x y≠diam (A:Set ℝ²)→ mu x y=0) ∧
  (∀x∈A,∀y∈A,dist x y=1→0< lam x y) ∧
  ∀x∈A,∑y∈A,lam x y•(x-y)=∑y∈A,mu x y•(x-y)
theorem haU1 {A:Finset ℝ²}
  (h:HasPointwiseStress A):HaUPS A:=by
 obtain ⟨lam,mu,g4,g7,k7,f8,g3,k3,ki,-,b9⟩:=h
 exact ⟨lam,mu,g4,g7,k7,f8,g3,k3,ki,b9⟩
/-- **The stress sign for a separated set that is not contained in a line**: Stewart's theorem
`stress_sign`. -/
theorem stSOS {A:Finset ℝ²}
  (c5:∀x∈A,∀y∈A,x≠y→1≤ dist x y) (f1:¬Collinear ℝ (A:Set ℝ²)):
  StressSign A:=fun lam mu g4 g7 k7 f8 g3 k3 b9 z =>
 E99.SecondOrder.stress_sign (X:=A) c5 f1 lam mu g4 g7 k7 f8 g3 k3 b9 z
/-- **The second-order extension for a separated set that is not contained in a line**:
Stewart's theorem `secondOrder_extension`. -/
theorem seOEO {A:Finset ℝ²}
  (c5:∀x∈A,∀y∈A,x≠y→1≤ dist x y) (f1:¬Collinear ℝ (A:Set ℝ²)):
  SecondOrderExtension A:=fun v hU hT =>
 E99.SecondOrder.secondOrder_extension (X:=A) c5 f1 v hU hT
theorem separated {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A):
  ∀x∈A,∀y∈A,x≠y→1≤ dist x y:=fun x hx y hy a7=>hA.1.2.1.1 x hx y hy a7
theorem noC {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A) (hn:3≤ n):
  ¬Collinear ℝ (A:Set ℝ²):=fun h =>
 skNC hA hn (h.subset (Wt.2 (skS A)))
theorem stS {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A) (hn:3≤ n):
  StressSign A:=stSOS (separated hA) (noC hA hn)
theorem seOE {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A) (hn:3≤ n):
  SecondOrderExtension A:=
 seOEO (separated hA) (noC hA hn)
theorem skRCO {n:ℕ} {A:Finset ℝ²}
  (hA:IsContactMinimal n A) (hn:3≤ n) (es:HaUPS A):
  2*(skeleton A).card ≤
   (Erdos99.unitEdges (skeleton A)).card+(Erdos99.diamPairs (skeleton A)).card+2:=by
 obtain ⟨lam,mu,g4,g7,k7,f8,g3,k3,ki,b9⟩:=es
 exact skRCO3 hA (stS hA hn) (seOE hA hn)
  lam mu g4 g7 k7 f8 g3 k3 ki b9
theorem skRCO2 {n:ℕ} {A:Finset ℝ²}
  (hA:IsContactMinimal n A) (hn:3≤ n) (es:HasPointwiseStress A):
  2*(skeleton A).card ≤
   (Erdos99.unitEdges (skeleton A)).card+(Erdos99.diamPairs (skeleton A)).card+2:=
 skRCO hA hn
  (haU1 es)
end E99.SkeletonGlue
end
section
/-
# Erdős Problem 99: the pointwise strict stress of a contact-minimal minimizer

Written by the agent of experiment E-39 of the Erdős 99 workstream,
29 Nov 2026. Report: the project log E-39.

This file uses `Interface.lean` (experiment E-26), `ContactMinimal.lean`
(E-12), `StrictStress.lean` (E-19), `SkeletonRelease.lean` and
`SkeletonEHyp.lean` (E-27) and does not compile alone. Check:
  oma_local_check.py assemble Joined.lean Interface.lean ContactMinimal.lean \
      StrictStress.lean SkeletonRelease.lean SkeletonEHyp.lean PointwiseStress.lean
  oma_local_check.py lemmas Joined.lean
The result of this check is recorded in the project note README-pointwise-stress and the project log E-39.

The definitions `HasPointwiseStress`, `StressSign`, `SecondOrderExtension`, `IsFlex` are those
of `SkeletonEHyp.lean` (namespace `E99.Skeleton`), unchanged.
-/
namespace E99.PointwiseStress
open Set Metric EuclideanGeometry Filter
open scoped InnerProductSpace Topology
open E99.ContactMinimal E99.StrictStress E99.Skeleton
lemma abILO {p q zp zq vp vq:ℝ²} {t M N:ℝ} (b4:0< t) (d7:t<1)
  (w8:dist (p+zp) (q+zq)=dist p q)
  (hp:‖zp-t•vp‖≤ M*t^2) (hq:‖zq-t•vq‖≤ M*t^2)
  (jr:‖vp‖≤ N) (hvq:‖vq‖≤ N):
  |⟪p-q,vp-vq⟫_ℝ| ≤(2*|M| *dist p q+2*(|M|+N)^2)*t:=by
 have hd:dist p q=‖p-q‖:=distN p q
 have hζ:zp-zq=t•(vp-vq)+((zp-t•vp)-(zq-t•vq)):=by
  rw[Xd]
  abel
 have j1:‖(p-q)+(zp-zq)‖^2=‖p-q‖^2:=by
  have h2:(p-q)+(zp-zq)=(p+zp)-(q+zq):=by abel
  rw[h2,←distN,←distN,w8]
 rw[norm_add_sq_real] at j1
 have hin:⟪p-q,zp-zq⟫_ℝ =
   t*⟪p-q,vp-vq⟫_ℝ+⟪p-q,(zp-t•vp)-(zq-t•vq)⟫_ℝ:=by
  have h:=congrArg (λ u:ℝ²↦ ⟪p-q,u⟫_ℝ) hζ
  simp only[ipAddR,real_inner_smul_right] at h
  exact h
 have key:2*(t*⟪p-q,vp-vq⟫_ℝ) =
   -(2*⟪p-q,(zp-t•vp)-(zq-t•vq)⟫_ℝ)-‖zp-zq‖^2:=by
  rw[hin] at j1
  linarith
 have o5:t^2≤ t:=by nlinarith
 have hM:M*t^2≤ |M| *t^2:=
  mulLeR (QH M) (Qe t)
 have hr:‖(zp-t•vp)-(zq-t•vq)‖≤2*(|M| *t^2):=by
  have h:=ZM (zp-t•vp) (zq-t•vq)
  linarith
 have hdr:|⟪p-q,(zp-t•vp)-(zq-t•vq)⟫_ℝ| ≤‖p-q‖*(2*(|M| *t^2)):=
  (ZK _ _).trans (mulLeL hr (normNN _))
 have hz:∀{z v:ℝ²},‖z-t•v‖≤ M*t^2→‖v‖≤ N→‖z‖≤ t*(|M|+N):=by
  intro z v cu hv
  have h1:‖z‖≤‖z-t•v‖+‖t•v‖:=by
   have h:=ZN (z-t•v) (t•v)
   rw[Xx] at h
   exact h
  have h2:‖t•v‖=t*‖v‖:=by
   rw[norm_smul,Qu b4.le]
  have h3:|M| *t^2≤ |M| *t:=mulLeL o5 (Qj M)
  have h4:t*‖v‖≤ t*N:=mulLeL hv b4.le
  rw[h2] at h1
  linarith
 have hζn:‖zp-zq‖≤2*(t*(|M|+N)):=by
  have h:=ZM zp zq
  linarith[hz hp jr,hz hq hvq]
 have hζ2:‖zp-zq‖^2≤(2*(t*(|M|+N)))^2:=
  pow_le_pow_left₀ (normNN _) hζn 2
 have hζ0:0≤‖zp-zq‖^2:=Qe _
 have hC:t*((2*|M| *dist p q+2*(|M|+N)^2)*t) =
   ‖p-q‖*(2*(|M| *t^2))+(2*(t*(|M|+N)))^2/2:=by
  rw[hd]
  ring
 obtain ⟨e72,e71⟩:=XF.mp hdr
 rw[XF]
 constructor
 ·refine Zq ?_ b4
  rw[mul_neg,hC]
  linarith
 ·refine Zq ?_ b4
  rw[hC]
  linarith
theorem isFOA {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A)
  (p8:SecondOrderExtension A) {v:ℝ²→ℝ²}
  (hU:∀x∈A,∀y∈A,dist x y=1→0≤⟪x-y,v x-v y⟫_ℝ)
  (hT:∀x∈A,∀y∈A,dist x y=diam (A:Set ℝ²)→⟪x-y,v x-v y⟫_ℝ≤0):
  IsF A v:=by
 obtain ⟨M,δ₁,qx,hz⟩:=p8 v hU hT
 obtain ⟨δ,hδ⟩:=exIG hA.1.2.1.1
 obtain ⟨N,hN⟩:∃N:ℝ,N=∑x∈A,‖v x‖:=⟨_,rfl⟩
 have qf:0≤ N:=by
  rw[hN]
  exact Qq λ x _↦ normNN _
 have se:∀x∈A,‖v x‖≤ N:=by
  intro x hx
  rw[hN]
  exact QB (f:=fun x=>‖v x‖) (λ y _↦ normNN _) hx
 have hD:0< diam (A:Set ℝ²):=Qt one_pos (onLD hA.1.2.1)
 have hc:0< |M|+N+1:=by linarith [Qj M]
 have qw:0< min δ₁ (min 1 (δ/(4*(|M|+N+1)))):=
  Z6 qx (Z6 one_pos (Q8 hδ.1 (mulPos XN hc)))
 have o1:∀p∈A,∀q∈A,dist p q=1∨dist p q=diam (A:Set ℝ²) →
   ∀t:ℝ,0< t→ t< min δ₁ (min 1 (δ/(4*(|M|+N+1)))) →
    |⟪p-q,v p-v q⟫_ℝ| ≤(2*|M| *dist p q+2*(|M|+N)^2)*t:=by
  intro p hp q hq a8 t b4 ht
  have d7:t<δ₁:=Qt ht (QA _ _)
  have o5:t<1:=Qt ht ((Qz _ _).trans (QA _ _))
  have jw:t<δ/(4*(|M|+N+1)):=
   Qt ht ((Qz _ _).trans (Qz _ _))
  obtain ⟨z,cu,rc,rd⟩:=hz t ⟨b4,d7⟩
  have p6:∀x∈A,‖z x‖<δ/4:=by
   intro x hx
   have h1:‖z x‖≤‖z x-t•v x‖+‖t•v x‖:=by
    have h:=ZN (z x-t•v x) (t•v x)
    rw[Xx] at h
    exact h
   have h2:‖t•v x‖=t*‖v x‖:=by
    rw[norm_smul,Qu b4.le]
   have h4:M*t^2≤ |M| *t:=by
    have h5:t^2≤ t:=by nlinarith
    exact (mulLeR (QH M) (Qe t)).trans
     (mulLeL h5 (Qj M))
   have h6:t*‖v x‖≤ t*N:=mulLeL (se x hx) b4.le
   have h7:t*(4*(|M|+N+1))<δ:=(lt_div_iff₀ (mulPos XN hc)).mp jw
   have h8:=cu x hx
   rw[h2] at h1
   linarith
  have hf:∀x∈A,dist (x+z x) x<δ/4:=by
   intro x hx
   rw[distN,add_sub_cancel_left]
   exact p6 x hx
  have fg:=(locking hA hδ (λ x↦ x+z x) hf).mp
   ⟨λ   x hx y hy a5↦ by
     by_cases h1:dist x y=1
     ·exact rc x hx y hy h1
     ·exact (hδ.onLD3 (f:=fun x=> x+z x) hf hx hy a5 h1).le,
    λ   x hx y hy↦ by
     by_cases a5:x=y
     ·rw [a5,Q3]
      exact hD.le
     ·by_cases h1:dist x y=diam (A:Set ℝ²)
      ·exact rd x hx y hy h1
      ·exact (hδ.diLD (f:=fun x=> x+z x) hf hx hy a5 h1).le⟩
  have w8:dist (p+z p) (q+z q)=dist p q:=by
   rcases a8 with h1 | h1
   ·rw [h1]
    exact fg.1 p hp q hq h1
   ·rw [h1]
    exact fg.2 p hp q hq h1
  exact abILO b4 o5 w8 (cu p hp) (cu q hq) (se p hp) (se q hq)
 have k6:∀p∈A,∀q∈A,dist p q=1∨dist p q=diam (A:Set ℝ²) →
   ⟪p-q,v p-v q⟫_ℝ=0:=by
  intro p hp q hq a8
  exact abs_eq_zero.mp (Q0 (leZOF qw (o1 p hp q hq a8))
   (Qj _))
 exact ⟨λ p hp q hq h↦ k6 p hp q hq (Or.inl h),
  λ p hp q hq h↦ k6 p hp q hq (Or.inr h)⟩
noncomputable def cuW (D:ℝ) (μ:ℝ²×ℝ²→ℝ) (x y:ℝ²):ℝ:=
 if dist x y=D then |μ (x,y)| else 0
lemma cuWOE {D:ℝ} {μ:ℝ²×ℝ²→ℝ} {x y:ℝ²} (h:dist x y=D):
  cuW D μ x y=|μ (x,y)|:=Q5 h
lemma cuWON {D:ℝ} {μ:ℝ²×ℝ²→ℝ} {x y:ℝ²} (h:dist x y≠D):
  cuW D μ x y=0:=Qw h
lemma cuWN (D:ℝ) (μ:ℝ²×ℝ²→ℝ) (x y:ℝ²):0≤ cuW D μ x y:=by
 by_cases h:dist x y=D
 ·rw [cuWOE h]
  exact Qj _
 ·exact (cuWON h).ge
noncomputable def syW (D:ℝ) (μ:ℝ²×ℝ²→ℝ) (x y:ℝ²):ℝ:=
 cuW D μ x y+cuW D μ y x
lemma syWN (D:ℝ) (μ:ℝ²×ℝ²→ℝ) (x y:ℝ²):0≤ syW D μ x y:=
 Xa (cuWN D μ x y) (cuWN D μ y x)
lemma syWC (D:ℝ) (μ:ℝ²×ℝ²→ℝ) (x y:ℝ²):
  syW D μ x y=syW D μ y x:=add_comm _ _
lemma syWON {D:ℝ} {μ:ℝ²×ℝ²→ℝ} {x y:ℝ²} (h:dist x y≠D):
  syW D μ x y=0:=by
 have h':dist y x≠D:=by
  rw[dist_comm]
  exact h
 unfold syW
 rw[cuWON h,cuWON h',add_zero]
lemma syWP {D:ℝ} {μ:ℝ²×ℝ²→ℝ} {x y:ℝ²} (h:dist x y=D)
  (b6:0<μ (x,y)):0< syW D μ x y:=by
 unfold syW
 rw[cuWOE h]
 exact add_pos_of_pos_of_nonneg (Wn.mpr b6.ne') (cuWN D μ y x)
lemma suPI (A:Finset ℝ²) (c:ℝ²→ℝ²→ℝ) (v:ℝ²→ℝ²):
  ∑x∈A,∑y∈A,c x y*⟪x-y,v x-v y⟫_ℝ =
   ∑x∈A,⟪∑y∈A,(c x y+c y x)•(x-y),v x⟫_ℝ:=by
 have h1:∀x∈A,⟪∑y∈A,(c x y+c y x)•(x-y),v x⟫_ℝ =
   ∑y∈A,c x y*⟪x-y,v x⟫_ℝ+∑y∈A,c y x*⟪x-y,v x⟫_ℝ:=by
  intro x _
  rw[sum_inner,←sum_add_distrib]
  refine Qa rfl λ y _↦ ?_
  rw[ipSmL,add_mul]
 have h2:∑x∈A,∑y∈A,c x y*⟪x-y,v y⟫_ℝ =
   -∑x∈A,∑y∈A,c y x*⟪x-y,v x⟫_ℝ:=by
  rw[Xk,←sum_neg_distrib]
  refine Qa rfl λ x _↦ ?_
  rw[←sum_neg_distrib]
  refine Qa rfl λ y _↦ ?_
  rw[←neg_sub x y,inner_neg_left,mul_neg]
 have h3:∑x∈A,∑y∈A,c x y*⟪x-y,v x-v y⟫_ℝ =
   ∑x∈A,∑y∈A,c x y*⟪x-y,v x⟫_ℝ -
    ∑x∈A,∑y∈A,c x y*⟪x-y,v y⟫_ℝ:=by
  rw[←sum_sub_distrib]
  refine Qa rfl λ x _↦ ?_
  rw[←sum_sub_distrib]
  refine Qa rfl λ y _↦ ?_
  rw[ipSubR,mul_sub]
 rw[h3,h2,sub_neg_eq_add,Qa rfl h1,sum_add_distrib]
lemma suFES (A:Finset ℝ²) (D:ℝ) (μ:ℝ²×ℝ²→ℝ)
  (hμ:∀z∈(A ×ˢ A).filter (λ z↦ dist z.1 z.2=D),0<μ z) (v:ℝ²→ℝ²):
  ∑z∈(A ×ˢ A).filter (λ z↦ dist z.1 z.2=D),μ z*⟪z.1-z.2,v z.1-v z.2⟫_ℝ =
   ∑x∈A,⟪∑y∈A,syW D μ x y•(x-y),v x⟫_ℝ:=by
 have h1:∑z∈(A ×ˢ A).filter (λ z↦ dist z.1 z.2=D),
    μ z*⟪z.1-z.2,v z.1-v z.2⟫_ℝ =
   ∑x∈A,∑y∈A,cuW D μ x y*⟪x-y,v x-v y⟫_ℝ:=by
  rw[Finset.sum_filter,sum_product]
  refine Qa rfl λ x hx↦ Qa rfl λ y hy↦ ?_
  by_cases h:dist x y=D
  ·have b6:=hμ (x,y) (Qv.mpr ⟨Qr.mpr ⟨hx,hy⟩,h⟩)
   rw[cuWOE h,ZB b6]
   exact Q5 h
  ·rw [cuWON h,zero_mul]
   exact Qw h
 rw[h1]
 exact suPI A (cuW D μ) v
noncomputable def row:(ℝ²×ℝ²) ⊕ (ℝ²×ℝ²)→(ℝ²→ℝ²) →ₗ[ℝ] ℝ:=
 Sum.elim (λ z↦ edF z.1 z.2) (λ z↦ -edF z.1 z.2)
lemma roI (z:ℝ²×ℝ²) (v:ℝ²→ℝ²):
  row (Sum.inl z) v=⟪z.1-z.2,v z.1-v z.2⟫_ℝ:=rfl
lemma roI2 (z:ℝ²×ℝ²) (v:ℝ²→ℝ²):
  row (Sum.inr z) v=-⟪z.1-z.2,v z.1-v z.2⟫_ℝ:=rfl
theorem hpS2 {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A)
  (p8:SecondOrderExtension A):HasPointwiseStress A:=by
 have un:∀z:ℝ²×ℝ²,z∈(A ×ˢ A).filter (λ z↦ dist z.1 z.2=1) ↔
   z.1∈A∧z.2∈A∧dist z.1 z.2=1:=by
  intro z
  rw[mem_filter,mem_product,Wy]
 have uo:∀z:ℝ²×ℝ²,
   z∈(A ×ˢ A).filter (λ z↦ dist z.1 z.2=diam (A:Set ℝ²)) ↔
    z.1∈A∧z.2∈A∧dist z.1 z.2=diam (A:Set ℝ²):=by
  intro z
  rw[mem_filter,mem_product,Wy]
 obtain ⟨μ₀,ny,c6⟩:=stP
  (((A ×ˢ A).filter (λ z↦ dist z.1 z.2=1)).disjSum
   ((A ×ˢ A).filter (λ z↦ dist z.1 z.2=diam (A:Set ℝ²)))) row (by
   intro v hv
   have iz:IsF A v:=isFOA hA p8
    (λ x hx y hy a7 ↦
     hv (Sum.inl (x,y)) (Finset.inl_mem_disjSum.mpr ((un _).mpr ⟨hx,hy,a7⟩)))
    (λ   x hx y hy a7↦ by
     have h0:=hv (Sum.inr (x,y))
      (Finset.inr_mem_disjSum.mpr ((uo _).mpr ⟨hx,hy,a7⟩))
     rw[roI2] at h0
     exact neg_nonneg.mp h0)
   intro e he
   rcases Finset.mem_disjSum.mp he with ⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩
   ·obtain ⟨h1,h2,h3⟩:=(un z).mp hz
    rw[roI]
    exact iz.1 z.1 h1 z.2 h2 h3
   ·obtain ⟨h1,h2,h3⟩:=(uo z).mp hz
    rw[roI2,iz.2 z.1 h1 z.2 h2 h3,neg_zero])
 have b59:∀v:ℝ²→ℝ²,
   ∑x∈A,⟪∑y∈A,syW 1 (λ z↦ μ₀ (Sum.inl z)) x y•(x-y),v x⟫_ℝ =
    ∑x∈A,⟪∑y∈A,
     syW (diam (A:Set ℝ²)) (λ z↦ μ₀ (Sum.inr z)) x y•(x-y),v x⟫_ℝ:=by
  intro v
  have h1:=c6 v
  rw[sum_disjSum] at h1
  have hU:∑z∈(A ×ˢ A).filter (λ z↦ dist z.1 z.2=1),
     μ₀ (Sum.inl z)*row (Sum.inl z) v =
    ∑x∈A,⟪∑y∈A,syW 1 (λ z↦ μ₀ (Sum.inl z)) x y•(x-y),v x⟫_ℝ:=
   suFES A 1 (λ z↦ μ₀ (Sum.inl z))
    (λ z hz↦ ny _ (Finset.inl_mem_disjSum.mpr hz)) v
  have hT:∑z∈(A ×ˢ A).filter (λ z↦ dist z.1 z.2=diam (A:Set ℝ²)),
     μ₀ (Sum.inr z)*row (Sum.inr z) v =
    -∑x∈A,⟪∑y∈A,
     syW (diam (A:Set ℝ²)) (λ z↦ μ₀ (Sum.inr z)) x y•(x-y),v x⟫_ℝ:=by
   rw[←suFES A (diam (A:Set ℝ²)) (λ z↦ μ₀ (Sum.inr z))
    (λ z hz↦ ny _ (Finset.inr_mem_disjSum.mpr hz)) v,←sum_neg_distrib]
   refine Qa rfl λ z _↦ ?_
   rw[roI2,mul_neg]
  rw[hU,hT] at h1
  exact add_neg_eq_zero.mp h1
 have b9:∀x∈A,∑y∈A,syW  1 (λ z↦ μ₀ (Sum.inl z)) x y•(x-y) =
   ∑y∈A,syW (diam (A:Set ℝ²)) (λ z↦ μ₀ (Sum.inr z)) x y•(x-y):=by
  obtain ⟨F,hF⟩:∃F:ℝ²→ℝ²,∀x,F x =
    ∑y∈A,syW 1 (λ z↦ μ₀ (Sum.inl z)) x y•(x-y) -
     ∑y∈A,syW (diam (A:Set ℝ²)) (λ z↦ μ₀ (Sum.inr z)) x y•(x-y):=
   ⟨_,λ _↦ rfl⟩
  have h0:∑x∈A,⟪F x,F x⟫_ℝ=0:=by
   have h1:∀x∈A,⟪F x,F x⟫_ℝ =
     ⟪∑y∈A,syW 1 (λ z↦ μ₀ (Sum.inl z)) x y•(x-y),F x⟫_ℝ -
      ⟪∑y∈A,syW (diam (A:Set ℝ²)) (λ z↦ μ₀ (Sum.inr z)) x y•(x-y),
       F x⟫_ℝ:=by
    intro x _
    rw[←ipSubL,←hF x]
   rw[Qa rfl h1,sum_sub_distrib,b59 F,sub_self]
  intro x hx
  have h2:=(Qs (λ x _↦ XC)).mp h0 x hx
  have h3:F x=0:=Wa.mp h2
  rw[hF x] at h3
  exact Qh.mp h3
 exact ⟨syW 1 (λ z↦ μ₀ (Sum.inl z)),
  syW (diam (A:Set ℝ²)) (λ z↦ μ₀ (Sum.inr z)),
  λ x y↦ syWN _ _ x y,λ x y↦ syWN _ _ x y,
  λ x y↦ syWC _ _ x y,λ x y↦ syWC _ _ x y,
  λ x y h↦ syWON h,λ x y h↦ syWON h,
  λ   x hx y hy h↦ syWP h
   (ny _ (Finset.inl_mem_disjSum.mpr ((un _).mpr ⟨hx,hy,h⟩))),
  λ   x hx y hy h↦ syWP h
   (ny _ (Finset.inr_mem_disjSum.mpr ((uo _).mpr ⟨hx,hy,h⟩))),
  b9⟩
end E99.PointwiseStress
end
section
/-
# Erdős Problem 99: the skeleton of a contact-minimal minimizer has the hypotheses of Theorem E

Written by the agent of experiment E-27 of the Erdős 99 workstream,
29 Nov 2026. Report: the project log E-27.

What this file does. It joins three results and states the outcome with no hypothesis on
stresses or on rigidity.
1. SkeletonEHyp.lean (E-27): the row count H8 for the skeleton of a contact-minimal minimizer
   `A` from the three named hypotheses `HasPointwiseStress A`, `StressSign A` and
   `SecondOrderExtension A`, and every other field of `Erdos99.EHyp (skeleton A)` except
   `density`.
2. SkeletonGlue.lean (E-27): `StressSign A` and `SecondOrderExtension A` for `3 ≤ n`, from
   N. Stewart's theorems `stress_sign` and `secondOrder_extension` (copied in
   SkeletonSecondOrderA.lean and SkeletonSecondOrderB.lean).
3. PointwiseStress.lean (experiment E-39): `HasPointwiseStress A` from
   `SecondOrderExtension A`.
-/
namespace E99.SkeletonMain
open Set Metric EuclideanGeometry
open scoped InnerProductSpace
open E99.ContactMinimal E99.Skeleton
theorem haP1 {n:ℕ} {A:Finset ℝ²}
  (hA:IsContactMinimal n A) (hn:3≤ n):HasPointwiseStress A:=
 E99.PointwiseStress.hpS2 hA (E99.SkeletonGlue.seOE hA hn)
theorem skeleton_rowCount {n:ℕ} {A:Finset ℝ²} (hA:IsContactMinimal n A) (hn:3≤ n):
  2*(skeleton A).card ≤
   (Erdos99.unitEdges (skeleton A)).card+(Erdos99.diamPairs (skeleton A)).card+2:=
 E99.SkeletonGlue.skRCO2 hA hn
  (haP1 hA hn)
end E99.SkeletonMain
end
section
open Finset Filter Metric Relation
open E99.ContactMinimal E99.Skeleton
namespace E99.MatchingNormalization
private abbrev Plane:=EuclideanSpace ℝ (Fin 2)
structure CoC2 (A S:Finset Plane):Prop where
 separated:Erdos99.IsSeparated S
 triangleFree:¬Erdos99.HasUnitTriangle S
 matching:MatchingDiameter S
 connected:(Erdos99.contactGraph S).Connected
 sameDiameter:diam (S:Set Plane)=diam (A:Set Plane)
 rows:2*S.card≤(Erdos99.unitEdges S).card+(Erdos99.diamPairs S).card+2
theorem exists_core {n:ℕ} {A:Finset Plane} (hn:3≤ n)
  (hA:TrFM n A) (dh:MatchingDiameter A):
  ∃S:Finset Plane,CoC2 A S:=by
 obtain ⟨P,hP⟩:=exICM ⟨A,hA,dh⟩
 have f4:diam (P:Set Plane)=diam (A:Set Plane):=
  Q0          (isMinOn_iff.mp hP.1.2.2.1 A ⟨hA.1,hA.2.1⟩)
   (isMinOn_iff.mp hA.2.2.1 P ⟨hP.1.1,hP.1.2.1⟩)
 let S:=skeleton P
 have xh:diam (S:Set Plane)=diam (P:Set Plane):=diS hP
 have b47:MatchingDiameter S:=by
  rintro ⟨p,hp,q,hq,r,hr,a5,a8,n8⟩
  exact hP.2.1 ⟨p,skS P hp,q,skS P hq,r,
   skS P hr,a5,a8.trans xh,n8.trans xh⟩
 refine ⟨S,⟨skIS hP.1,skNUT hP.1,b47,
  skeleton_connected hP,xh.trans f4,E99.SkeletonMain.skeleton_rowCount hP hn⟩⟩
private theorem unitRows_eq (S:Finset Plane):(Erdos99.unitEdges S).card =
  (by
   classical
   exact (((S ×ˢ S).filter λ z↦ z.1≠z.2∧dist z.1 z.2=1).image
    (λ z↦ Sym2.mk z.1 z.2)).card:ℕ):=by
 classical
 have b21:Erdos99.unitEdges S =
   (((S ×ˢ S).filter λ z↦ z.1≠z.2∧dist z.1 z.2=1).image
    (λ z↦ Sym2.mk z.1 z.2)):=by
  unfold Erdos99.unitEdges
  congr 1
  ext z
  simp only[mem_filter]
  exact and_congr_right λ _↦ ⟨λ hd↦ ⟨λ h↦ by simp [h] at hd,hd⟩,And.right⟩
 exact congrArg Finset.card b21
theorem normalization:OMA.R_Erdos99_erdos_99_R3_H2_R2_H2_R1_H1_R1.H1:=by
 classical
 unfold OMA.R_Erdos99_erdos_99_R3_H2_R2_H2_R1_H1_R1.H1
 filter_upwards [Filter.eventually_ge_atTop (3:ℕ)] with n hn
 intro A m8 c5 f9 ju dh j2
 have hA:TrFM n A:=
  ⟨m8,⟨c5,f9⟩,isMinOn_iff.mpr (λ B hB↦ j2 B hB.1 hB.2.1),ju⟩
 obtain ⟨S,hS⟩:=exists_core hn hA dh
 have b82:∀p∈S,∀q∈S,
   ReflTransGen (λ x y↦ x∈S∧y∈S∧dist x y=1) p q:=by
  intro p hp q hq
  have hr3:=hS.connected.preconnected ⟨p,hp⟩ ⟨q,hq⟩
  rw[SimpleGraph.reachable_eq_reflTransGen] at hr3
  exact ReflTransGen.lift (Subtype.val:S→ Plane)
   (λ x y h↦ ⟨x.prop,y.prop,h⟩) _ _ hr3
 refine ⟨S,hS.separated,hS.triangleFree,hS.matching,b82,hS.sameDiameter,?_⟩
 have hr9:=hS.rows
 rw[unitRows_eq] at hr9
 exact hr9
end E99.MatchingNormalization
end
theorem OMA.solution : OMA.R_Erdos99_erdos_99_R3_H2_R2_H2_R1_H1_R1.H1 :=
  E99.MatchingNormalization.normalization
