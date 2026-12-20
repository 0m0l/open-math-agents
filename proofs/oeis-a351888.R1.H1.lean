import OMAReductions.R_oeis_a351888_R1

-- Credit: @para1lel


section
/-
The general matrix-tree theorem below is adapted for this Mathlib revision from
https://github.com/karlesmarin/formalizations/tree/b22d35c505ef75fcf17920dd47b30eebb4fee450
Copyright 2026 Carles Marín. Released under the Apache License, Version 2.0.

This file extracts the general theorem and its spanning-tree count corollary from
the merged Open Math Agents proof of MO 100816. The import and corollary names
have been changed so the theorem can be used independently.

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

section
open Equiv Finset

namespace Matrix

variable {R : Type*} [CommRing R] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]


theorem det_mul_eq_sum_det_submatrix_mul_prod (A : Matrix m n R) (B : Matrix n m R) :
    (A * B).det = ∑ g : m → n, (A.submatrix id g).det * ∏ i, B (g i) i := by
  conv_lhs => rw [det_apply']
  simp_rw [mul_apply, Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [det_apply', Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [submatrix_apply, id_eq, Finset.prod_mul_distrib]
  ring

omit [Fintype n] in

private theorem fiberSum (A : Matrix m n R) (B : Matrix n m R)
    (φ : Fin (Fintype.card m) → n) :
    ∑ π : Equiv.Perm (Fin (Fintype.card m)),
        (A.submatrix id fun j => φ (π (Fintype.equivFin m j))).det
          * ∏ i, B (φ (π (Fintype.equivFin m i))) i
      = (A.submatrix (Fintype.equivFin m).symm φ).det
          * (B.submatrix φ (Fintype.equivFin m).symm).det := by
  set e := Fintype.equivFin m
  have hA : ∀ π : Equiv.Perm (Fin (Fintype.card m)),
      (A.submatrix id fun j => φ (π (e j))).det
        = ((Equiv.Perm.sign π : ℤ) : R) * (A.submatrix e.symm φ).det := by
    intro π
    have e1 : (A.submatrix id fun j => φ (π (e j)))
        = ((A.submatrix e.symm φ).submatrix id ⇑π).submatrix ⇑e ⇑e := by
      ext i j; simp [submatrix_apply]
    rw [e1, Matrix.det_submatrix_equiv_self e, det_permute']
  have hB : ∀ π : Equiv.Perm (Fin (Fintype.card m)),
      (∏ i, B (φ (π (e i))) i) = ∏ a, B (φ (π a)) (e.symm a) :=
    fun π => Fintype.prod_equiv e _ _ fun i => by simp
  simp_rw [hA, hB]
  rw [det_apply' (B.submatrix φ e.symm), Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [submatrix_apply]
  ring

section Regroup

variable [LinearOrder n]

omit [DecidableEq m] [Fintype n] in
private theorem card_image_univ {g : m → n} (hg : Function.Injective g) :
    (Finset.image g Finset.univ).card = Fintype.card m := by
  rw [Finset.card_image_of_injective _ hg, Finset.card_univ]


private noncomputable def cbPerm {g : m → n} (hg : Function.Injective g) :
    Equiv.Perm (Fin (Fintype.card m)) :=
  Equiv.ofBijective
    (fun a => ((Finset.image g Finset.univ).orderIsoOfFin (card_image_univ hg)).symm
      ⟨g ((Fintype.equivFin m).symm a), Finset.mem_image_of_mem g (Finset.mem_univ _)⟩)
    (Function.Injective.bijective_of_finite (by
      intro a b hab
      have h3 := ((Finset.image g Finset.univ).orderIsoOfFin
        (card_image_univ hg)).symm.injective hab
      exact (Fintype.equivFin m).symm.injective (hg (Subtype.ext_iff.mp h3))))

omit [DecidableEq m] [Fintype n] in
private theorem cbPerm_spec {g : m → n} (hg : Function.Injective g) (j : m) :
    (Finset.image g Finset.univ).orderEmbOfFin (card_image_univ hg)
      (cbPerm hg (Fintype.equivFin m j)) = g j := by
  rw [← Finset.coe_orderIsoOfFin_apply]
  simp only [cbPerm, Equiv.ofBijective_apply, Equiv.symm_apply_apply,
    OrderIso.apply_symm_apply]

omit [DecidableEq m] [Fintype n] in
private theorem image_comp_orderEmbOfFin (S : Finset n) (hS : S.card = Fintype.card m)
    (π : Equiv.Perm (Fin (Fintype.card m))) :
    Finset.image (fun j => S.orderEmbOfFin hS (π (Fintype.equivFin m j))) Finset.univ = S := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩; exact S.orderEmbOfFin_mem hS _
  · intro hx
    have hx' : x ∈ Finset.image (S.orderEmbOfFin hS) Finset.univ := by
      rw [Finset.image_orderEmbOfFin_univ]; exact hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx'
    obtain ⟨a, ha⟩ := hx'
    exact ⟨(Fintype.equivFin m).symm (π.symm a), by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact ha⟩


theorem det_mul_cauchyBinet (A : Matrix m n R) (B : Matrix n m R) :
    (A * B).det =
      ∑ S : {s : Finset n // s.card = Fintype.card m},
        (A.submatrix (Fintype.equivFin m).symm (S.1.orderEmbOfFin S.2)).det *
        (B.submatrix (S.1.orderEmbOfFin S.2) (Fintype.equivFin m).symm).det := by
  classical
  rw [det_mul_eq_sum_det_submatrix_mul_prod]
  simp_rw [← fiberSum A B]
  rw [Finset.sum_sigma']
  have hvanish : ∀ g : m → n, ¬ Function.Injective g →
      (A.submatrix id g).det * ∏ i, B (g i) i = 0 := by
    intro g hg
    rw [Function.not_injective_iff] at hg
    obtain ⟨a, b, hgab, hab⟩ := hg
    rw [det_zero_of_column_eq hab fun x => by simp [submatrix_apply, hgab], zero_mul]
  rw [← Finset.sum_subset (Finset.filter_subset (fun g => Function.Injective g) Finset.univ)
    (fun g _ hgf => hvanish g fun hinj => hgf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj⟩))]
  symm
  refine Finset.sum_bij
    (fun p _ => fun j => p.1.1.orderEmbOfFin p.1.2 (p.2 (Fintype.equivFin m j)))
    ?hi ?inj ?surj ?h
  case hi =>
    intro p _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun a b hab => ?_⟩
    exact (Fintype.equivFin m).injective
      (p.2.injective ((p.1.1.orderEmbOfFin p.1.2).injective hab))
  case inj =>
    rintro ⟨⟨S1, hS1⟩, π1⟩ _ ⟨⟨S2, hS2⟩, π2⟩ _ heq
    dsimp only at heq
    have hSeq : S1 = S2 := by
      rw [← image_comp_orderEmbOfFin S1 hS1 π1, ← image_comp_orderEmbOfFin S2 hS2 π2, heq]
    subst hSeq
    have hπ : π1 = π2 := by
      refine Equiv.ext fun a => ?_
      have h3 := congrFun heq ((Fintype.equivFin m).symm a)
      simp only [Equiv.apply_symm_apply] at h3
      exact (S1.orderEmbOfFin hS1).injective h3
    rw [hπ]
  case surj =>
    intro g hg
    rw [Finset.mem_filter] at hg
    refine ⟨⟨⟨Finset.image g Finset.univ, card_image_univ hg.2⟩, cbPerm hg.2⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
    funext j
    exact cbPerm_spec hg.2 j
  case h =>
    intro p _
    rfl

end Regroup

end Matrix
end

section
open Finset Matrix Sym2

namespace SimpleGraph

variable (R : Type*) {α : Type*} (G : SimpleGraph α)


def orientedIncMatrix [Zero R] [One R] [Neg R] [LinearOrder α] [DecidableRel G.Adj] :
    Matrix α (Sym2 α) R :=
  .of fun v e => if e ∈ G.incidenceSet v then (if v = e.sup then 1 else -1) else 0

variable {R}

section Ring

variable [Ring R] [LinearOrder α] [DecidableRel G.Adj] {u v w : α} {e : Sym2 α}

theorem orientedIncMatrix_apply :
    G.orientedIncMatrix R v e
      = if e ∈ G.incidenceSet v then (if v = e.sup then 1 else -1) else 0 := rfl

theorem orientedIncMatrix_of_notMem_incidenceSet (h : e ∉ G.incidenceSet v) :
    G.orientedIncMatrix R v e = 0 := by
  rw [orientedIncMatrix_apply, if_neg h]


theorem orientedIncMatrix_mul_self :
    G.orientedIncMatrix R v e * G.orientedIncMatrix R v e = G.incMatrix R v e := by
  rw [orientedIncMatrix_apply, incMatrix_apply']
  by_cases h : e ∈ G.incidenceSet v
  · rw [if_pos h, if_pos h]
    by_cases hs : v = e.sup <;> simp [hs]
  · simp [h]


theorem orientedIncMatrix_apply_mul_apply_of_adj (hadj : G.Adj u w) :
    G.orientedIncMatrix R u s(u, w) * G.orientedIncMatrix R w s(u, w) = -1 := by
  have hne : u ≠ w := hadj.ne
  have hu : s(u, w) ∈ G.incidenceSet u := G.mk'_mem_incidenceSet_left_iff.2 hadj
  have hw : s(u, w) ∈ G.incidenceSet w := G.mk'_mem_incidenceSet_right_iff.2 hadj
  rw [orientedIncMatrix_apply, orientedIncMatrix_apply, if_pos hu, if_pos hw, sup_mk]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs : u ⊔ w = w := sup_eq_right.2 hlt.le
    rw [if_neg (fun h => hlt.ne (h.trans hs)), if_pos hs.symm]
    simp
  · have hs : u ⊔ w = u := sup_eq_left.2 hgt.le
    rw [if_pos hs.symm, if_neg (fun h => hgt.ne (h.trans hs))]
    simp


theorem orientedIncMatrix_apply_add_apply_of_adj (hadj : G.Adj u w) :
    G.orientedIncMatrix R u s(u, w) + G.orientedIncMatrix R w s(u, w) = 0 := by
  have hne : u ≠ w := hadj.ne
  have hu : s(u, w) ∈ G.incidenceSet u := G.mk'_mem_incidenceSet_left_iff.2 hadj
  have hw : s(u, w) ∈ G.incidenceSet w := G.mk'_mem_incidenceSet_right_iff.2 hadj
  rw [orientedIncMatrix_apply, orientedIncMatrix_apply, if_pos hu, if_pos hw, sup_mk]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs : u ⊔ w = w := sup_eq_right.2 hlt.le
    rw [if_neg (fun h => hlt.ne (h.trans hs)), if_pos hs.symm]
    simp
  · have hs : u ⊔ w = u := sup_eq_left.2 hgt.le
    rw [if_pos hs.symm, if_neg (fun h => hgt.ne (h.trans hs))]
    simp


theorem orientedIncMatrix_apply_mul_apply_of_ne (hne : u ≠ w) (he : e ≠ s(u, w)) :
    G.orientedIncMatrix R u e * G.orientedIncMatrix R w e = 0 := by
  by_cases hu : e ∈ G.incidenceSet u
  · by_cases hw : e ∈ G.incidenceSet w
    · exact absurd (G.incidenceSet_inter_incidenceSet_subset hne ⟨hu, hw⟩) he
    · rw [G.orientedIncMatrix_of_notMem_incidenceSet hw, mul_zero]
  · rw [G.orientedIncMatrix_of_notMem_incidenceSet hu, zero_mul]

end Ring

section Lap

variable [Ring R] [Fintype α] [LinearOrder α] [DecidableRel G.Adj]


theorem orientedIncMatrix_mul_transpose :
    G.orientedIncMatrix R * (G.orientedIncMatrix R)ᵀ = G.lapMatrix R := by
  ext u w
  rw [mul_apply]
  simp_rw [transpose_apply]
  by_cases huw : u = w
  · subst huw
    simp_rw [G.orientedIncMatrix_mul_self]
    rw [sum_incMatrix_apply, lapMatrix, Matrix.sub_apply, degMatrix, diagonal_apply_eq,
      adjMatrix_apply, if_neg (G.irrefl), sub_zero]
  · rw [lapMatrix, Matrix.sub_apply, degMatrix, diagonal_apply_ne _ huw, adjMatrix_apply, zero_sub]
    by_cases hadj : G.Adj u w
    · rw [if_pos hadj, Finset.sum_eq_single s(u, w)
        (fun e _ he => G.orientedIncMatrix_apply_mul_apply_of_ne huw he)
        (fun he => absurd (mem_univ _) he)]
      exact G.orientedIncMatrix_apply_mul_apply_of_adj hadj
    · rw [if_neg hadj, neg_zero]
      refine Finset.sum_eq_zero fun e _ => ?_
      rcases eq_or_ne e s(u, w) with rfl | he
      · rw [G.orientedIncMatrix_of_notMem_incidenceSet
          (fun hmem => hadj (G.mk'_mem_incidenceSet_left_iff.1 hmem)), zero_mul]
      · exact G.orientedIncMatrix_apply_mul_apply_of_ne huw he

end Lap

end SimpleGraph
end

section
open Finset Matrix Sym2

namespace SimpleGraph


scoped instance sym2LinearOrder {V : Type*} [LinearOrder V] : LinearOrder (Sym2 V) :=
  LinearOrder.lift' (fun e => toLex (e.inf, e.sup)) fun e₁ e₂ h =>
    Sym2.inf_eq_inf_and_sup_eq_sup.1 (by
      have := toLex.injective h
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩)

variable (R : Type*) {V : Type*} (G : SimpleGraph V)
variable [Fintype V] [LinearOrder V] [DecidableRel G.Adj] (v₀ : V)


def reducedIncMatrix [Zero R] [One R] [Neg R] : Matrix {v // v ≠ v₀} (Sym2 V) R :=
  (G.orientedIncMatrix R).submatrix Subtype.val id


def reducedLapMatrix [AddGroupWithOne R] : Matrix {v // v ≠ v₀} {v // v ≠ v₀} R :=
  (G.lapMatrix R).submatrix Subtype.val Subtype.val

variable {R}


theorem reducedLapMatrix_eq_mul_transpose [Ring R] :
    G.reducedLapMatrix R v₀ = G.reducedIncMatrix R v₀ * (G.reducedIncMatrix R v₀)ᵀ := by
  rw [reducedLapMatrix, ← orientedIncMatrix_mul_transpose,
    submatrix_mul _ _ _ id _ Function.bijective_id, reducedIncMatrix, transpose_submatrix]


theorem det_reducedLapMatrix_eq_sum_sq [CommRing R] :
    (G.reducedLapMatrix R v₀).det
      = ∑ S : {s : Finset (Sym2 V) // s.card = Fintype.card {v // v ≠ v₀}},
          ((G.reducedIncMatrix R v₀).submatrix
            (Fintype.equivFin {v // v ≠ v₀}).symm (S.1.orderEmbOfFin S.2)).det ^ 2 := by
  rw [reducedLapMatrix_eq_mul_transpose, Matrix.det_mul_cauchyBinet]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [sq]
  congr 1
  rw [← Matrix.det_transpose, transpose_submatrix, Matrix.transpose_transpose]

end SimpleGraph
end

section
open Finset Matrix Sym2

namespace SimpleGraph

variable {V : Type*} {H : SimpleGraph V} {v₀ : V}


theorem Connected.exists_adj_dist_succ (hconn : H.Connected) {u : V} (hu : u ≠ v₀) :
    ∃ w, H.Adj u w ∧ H.dist w v₀ + 1 = H.dist u v₀ := by
  obtain ⟨p, hp⟩ := (hconn u v₀).exists_walk_length_eq_dist
  cases p with
  | nil => exact absurd rfl hu
  | @cons _ w _ h q =>
    refine ⟨w, h, le_antisymm ?_ ?_⟩
    · -- dist w v₀ + 1 ≤ dist u v₀ : the tail of a geodesic bounds dist w v₀
      have hq : H.dist w v₀ ≤ q.length := dist_le q
      have : q.length + 1 = H.dist u v₀ := by simpa using hp
      omega
    · -- dist u v₀ ≤ dist w v₀ + 1 : prepend the edge to a geodesic from w
      obtain ⟨r, hr⟩ := (hconn w v₀).exists_walk_length_eq_dist
      have := dist_le (Walk.cons h r)
      simpa [hr] using this

variable (hconn : H.Connected) (v₀)


noncomputable def treeParent (u : {v : V // v ≠ v₀}) : V :=
  (hconn.exists_adj_dist_succ u.2).choose

theorem treeParent_adj (u : {v : V // v ≠ v₀}) : H.Adj ↑u (treeParent v₀ hconn u) :=
  (hconn.exists_adj_dist_succ u.2).choose_spec.1

theorem treeParent_dist (u : {v : V // v ≠ v₀}) :
    H.dist (treeParent v₀ hconn u) v₀ + 1 = H.dist ↑u v₀ :=
  (hconn.exists_adj_dist_succ u.2).choose_spec.2


noncomputable def parentEdge (u : {v : V // v ≠ v₀}) : Sym2 V :=
  s(↑u, treeParent v₀ hconn u)

theorem parentEdge_mem_edgeSet (u : {v : V // v ≠ v₀}) :
    parentEdge v₀ hconn u ∈ H.edgeSet := (treeParent_adj v₀ hconn u)


theorem parentEdge_injective : Function.Injective (parentEdge v₀ hconn) := by
  intro u u' h
  rw [parentEdge, parentEdge, Sym2.eq_iff] at h
  rcases h with ⟨h₁, _⟩ | ⟨h₁, h₂⟩
  · exact Subtype.ext h₁
  · -- u = parent u' and parent u = u' force dist u = dist u + 2
    have d₁ := treeParent_dist v₀ hconn u
    have d₂ := treeParent_dist v₀ hconn u'
    rw [← h₁] at d₂
    rw [h₂] at d₁
    omega


theorem eq_or_dist_lt_of_mem_parentEdge {x : V} {w : {v : V // v ≠ v₀}}
    (hx : x ∈ parentEdge v₀ hconn w) :
    x = ↑w ∨ H.dist x v₀ < H.dist ↑w v₀ := by
  rw [parentEdge, Sym2.mem_iff] at hx
  rcases hx with rfl | rfl
  · exact Or.inl rfl
  · right
    have := treeParent_dist v₀ hconn w
    omega



section PartB

variable {R : Type*} {V : Type*} {G : SimpleGraph V}
variable [Fintype V] [LinearOrder V] [DecidableRel G.Adj] {v₀ : V}

variable (R G v₀)


theorem det_minor_eq_zero_of_not_subset_edgeSet [CommRing R]
    (S : Finset (Sym2 V)) (hS : S.card = Fintype.card {v // v ≠ v₀})
    (hx : ¬ ↑S ⊆ G.edgeSet) :
    ((G.reducedIncMatrix R v₀).submatrix
      (Fintype.equivFin {v // v ≠ v₀}).symm (S.orderEmbOfFin hS)).det = 0 := by
  obtain ⟨x, hxS, hxE⟩ := Set.not_subset.1 hx
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, S.orderEmbOfFin hS j₀ = x := by
    have hx' : x ∈ Set.range (S.orderEmbOfFin hS) := (S.range_orderEmbOfFin hS).symm ▸ hxS
    exact hx'
  refine det_eq_zero_of_column_eq_zero j₀ fun i => ?_
  rw [submatrix_apply, hj₀, reducedIncMatrix, submatrix_apply]
  exact G.orientedIncMatrix_of_notMem_incidenceSet fun hmem =>
    hxE (G.incidenceSet_subset _ hmem)


theorem det_minor_eq_zero_of_not_connected [CommRing R] [IsDomain R]
    (S : Finset (Sym2 V)) (hS : S.card = Fintype.card {v // v ≠ v₀})
    (hsub : ↑S ⊆ G.edgeSet) (hdis : ¬ (fromEdgeSet (↑S : Set (Sym2 V))).Connected) :
    ((G.reducedIncMatrix R v₀).submatrix
      (Fintype.equivFin {v // v ≠ v₀}).symm (S.orderEmbOfFin hS)).det = 0 := by
  classical
  set H : SimpleGraph V := fromEdgeSet (↑S : Set (Sym2 V)) with hH
  -- a vertex unreachable from the root
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, ¬ H.Reachable v₀ u₀ := by
    by_contra hall
    push Not at hall
    have : Nonempty V := ⟨v₀⟩
    exact hdis ⟨fun u v => (hall u).symm.trans (hall v)⟩
  have hu₀v₀ : u₀ ≠ v₀ := by rintro rfl; exact hu₀ (Reachable.refl u₀)
  -- the component indicator, on all of V
  set wt : V → R := fun v => if H.Reachable v u₀ then 1 else 0 with hwt
  have hwt_v₀ : wt v₀ = 0 := if_neg fun h => hu₀ h
  -- the full-vertex-sum of any S-edge column against wt vanishes
  have hcol : ∀ x ∈ S, ∑ v, wt v * G.orientedIncMatrix R v x = 0 := by
    intro x hxS
    induction x with | _ a b =>
    have hGadj : G.Adj a b := G.mem_edgeSet.1 (hsub hxS)
    have hHadj : H.Adj a b := by
      rw [hH, fromEdgeSet_adj]; exact ⟨hxS, hGadj.ne⟩
    have hsupp : ∀ v ∈ (Finset.univ : Finset V), v ∉ ({a, b} : Finset V) →
        wt v * G.orientedIncMatrix R v s(a, b) = 0 := by
      intro v _ hv
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      rw [G.orientedIncMatrix_of_notMem_incidenceSet, mul_zero]
      intro hmem
      rcases (Sym2.mem_iff).1 hmem.2 with rfl | rfl
      · exact hv.1 rfl
      · exact hv.2 rfl
    rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset V)) hsupp,
      Finset.sum_pair hGadj.ne]
    have hreach : wt a = wt b := by
      simp only [hwt]
      by_cases h : H.Reachable a u₀
      · rw [if_pos h, if_pos (hHadj.symm.reachable.trans h)]
      · rw [if_neg h, if_neg fun h' => h (hHadj.reachable.trans h')]
    rw [hreach, ← mul_add, orientedIncMatrix_apply_add_apply_of_adj _ hGadj, mul_zero]
  -- transport to a vecMul kernel vector of the minor
  rw [← Matrix.exists_vecMul_eq_zero_iff]
  set e := Fintype.equivFin {v : V // v ≠ v₀} with he
  refine ⟨fun i => wt ↑(e.symm i), ?_, ?_⟩
  · intro hzero
    have h1 : wt ↑(e.symm (e ⟨u₀, hu₀v₀⟩)) = (0 : R) := congrFun hzero (e ⟨u₀, hu₀v₀⟩)
    rw [Equiv.symm_apply_apply] at h1
    have : wt u₀ = 1 := if_pos (Reachable.refl u₀)
    rw [this] at h1
    exact one_ne_zero h1
  · funext j
    have hxS : S.orderEmbOfFin hS j ∈ S := S.orderEmbOfFin_mem hS j
    have hsum := hcol _ hxS
    rw [Matrix.vecMul, Pi.zero_apply]
    simp only [dotProduct, submatrix_apply, reducedIncMatrix]
    -- sum over the subtype = sum over V minus the (vanishing) root term
    calc ∑ i, wt ↑(e.symm i)
          * G.orientedIncMatrix R ↑(e.symm i) (S.orderEmbOfFin hS j)
        = ∑ u : {v : V // v ≠ v₀}, wt ↑u
          * G.orientedIncMatrix R ↑u (S.orderEmbOfFin hS j) :=
          Fintype.sum_equiv e.symm _ _ fun i => rfl
      _ = ∑ v ∈ Finset.univ.erase v₀, wt v
          * G.orientedIncMatrix R v (S.orderEmbOfFin hS j) := by
          exact (Finset.sum_subtype (Finset.univ.erase v₀)
            (fun x => by simp [Finset.mem_erase])
            (fun v => wt v * G.orientedIncMatrix R v (S.orderEmbOfFin hS j))).symm
      _ = 0 := by
          have h2 : (∑ v ∈ Finset.univ.erase v₀,
                wt v * G.orientedIncMatrix R v (S.orderEmbOfFin hS j))
              + wt v₀ * G.orientedIncMatrix R v₀ (S.orderEmbOfFin hS j)
              = ∑ v, wt v * G.orientedIncMatrix R v (S.orderEmbOfFin hS j) :=
            Finset.sum_erase_add Finset.univ _ (Finset.mem_univ v₀)
          rw [hwt_v₀, zero_mul, add_zero] at h2
          rw [h2]
          exact hsum

end PartB



section PartC

variable {R : Type*} {V : Type*} {G : SimpleGraph V}
variable [Fintype V] [LinearOrder V] [DecidableRel G.Adj] {v₀ : V}

variable (R G v₀)


theorem sq_det_minor_eq_one_of_connected [CommRing R]
    (S : Finset (Sym2 V)) (hS : S.card = Fintype.card {v // v ≠ v₀})
    (hsub : ↑S ⊆ G.edgeSet) (hconn : (fromEdgeSet (↑S : Set (Sym2 V))).Connected) :
    ((G.reducedIncMatrix R v₀).submatrix
      (Fintype.equivFin {v // v ≠ v₀}).symm (S.orderEmbOfFin hS)).det ^ 2 = 1 := by
  classical
  set k := Fintype.card {v : V // v ≠ v₀} with hk
  set e := Fintype.equivFin {v : V // v ≠ v₀} with he
  set M := (G.reducedIncMatrix R v₀).submatrix e.symm (S.orderEmbOfFin hS) with hM
  -- parent edges live in S
  have hpe_mem : ∀ u : {v : V // v ≠ v₀}, parentEdge v₀ hconn u ∈ S := by
    intro u
    have h1 : (fromEdgeSet (↑S : Set (Sym2 V))).Adj ↑u (treeParent v₀ hconn u) :=
      treeParent_adj v₀ hconn u
    rw [fromEdgeSet_adj] at h1
    rw [parentEdge]
    exact Finset.mem_coe.1 h1.1
  -- parent edges are G-edges, incident to their vertex
  have hpe_inc : ∀ u : {v : V // v ≠ v₀}, parentEdge v₀ hconn u ∈ G.incidenceSet ↑u := by
    intro u
    exact ⟨hsub (hpe_mem u), by rw [parentEdge]; exact Sym2.mem_mk_left _ _⟩
  -- the sorting key
  set key : {v : V // v ≠ v₀} → ℕ ×ₗ V :=
    fun u => toLex ((fromEdgeSet (↑S : Set (Sym2 V))).dist ↑u v₀, ↑u) with hkey
  have hkey_inj : Function.Injective key := by
    intro u u' h
    have h2 := congrArg (Prod.snd ∘ ofLex) h
    exact Subtype.ext h2
  -- entry analysis: a nonzero entry against a parent edge forces equality or a key drop
  have hentry : ∀ u w : {v : V // v ≠ v₀},
      G.orientedIncMatrix R ↑u (parentEdge v₀ hconn w) ≠ 0 → u = w ∨ key u < key w := by
    intro u w hne
    have hmem : ↑u ∈ parentEdge v₀ hconn w := by
      by_contra hmem
      exact hne (G.orientedIncMatrix_of_notMem_incidenceSet fun hinc => hmem hinc.2)
    rcases eq_or_dist_lt_of_mem_parentEdge v₀ hconn hmem with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Prod.Lex.toLex_lt_toLex.2 (Or.inl h))
  -- squared diagonal entries are 1
  have hdiag : ∀ u : {v : V // v ≠ v₀},
      G.orientedIncMatrix R ↑u (parentEdge v₀ hconn u) ^ 2 = 1 := by
    intro u
    rw [sq, G.orientedIncMatrix_mul_self, G.incMatrix_of_mem_incidenceSet (hpe_inc u)]
  -- the parent-edge bijection onto S, as an equiv to Fin k
  have hbij : Function.Bijective
      (fun u : {v : V // v ≠ v₀} => (⟨parentEdge v₀ hconn u, hpe_mem u⟩ : {x // x ∈ S})) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun u u' h => parentEdge_injective v₀ hconn (Subtype.ext_iff.1 h), ?_⟩
    rw [Fintype.card_coe, hS]
  set ce : {v : V // v ≠ v₀} ≃ Fin k :=
    (Equiv.ofBijective _ hbij).trans (S.orderIsoOfFin hS).toEquiv.symm with hce
  have hce_apply : ∀ u, S.orderEmbOfFin hS (ce u) = parentEdge v₀ hconn u := by
    intro u
    rw [← Finset.coe_orderIsoOfFin_apply]
    simp [hce]
  -- the recolumned matrix is M reindexed by (e, ce)
  set T : Matrix {v : V // v ≠ v₀} {v : V // v ≠ v₀} R :=
    Matrix.of fun u w => G.orientedIncMatrix R ↑u (parentEdge v₀ hconn w) with hT
  have hTM : T = M.submatrix e ce := by
    ext u w
    rw [hT, hM]
    simp only [Matrix.of_apply, submatrix_apply, Equiv.symm_apply_apply,
      reducedIncMatrix, hce_apply]
    rfl
  -- det T = ± det M, so the squares agree
  have hdet_sq : T.det ^ 2 = M.det ^ 2 := by
    have hsplit : T = (M.submatrix e e).submatrix id ⇑(ce.trans e.symm) := by
      rw [hTM]; ext u w
      simp only [Matrix.submatrix_apply, id_eq, Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [hsplit, det_permute', Matrix.det_submatrix_equiv_self, mul_pow]
    have hsgn : ((Equiv.Perm.sign (ce.trans e.symm) : ℤ) : R) ^ 2 = 1 := by
      rw [← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, Int.cast_one]
    rw [hsgn, one_mul]
  -- sort the index by the key: an equiv Fin k ≃ {v ≠ v₀} along which the key is strictly mono
  have hkeycard : (Finset.univ.image key).card = k := by
    rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ]
  have hbij2 : Function.Bijective
      (fun u : {v : V // v ≠ v₀} =>
        (⟨key u, Finset.mem_image_of_mem key (Finset.mem_univ u)⟩ :
          {x // x ∈ Finset.univ.image key})) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun u u' h => hkey_inj (Subtype.ext_iff.1 h), ?_⟩
    rw [Fintype.card_coe, hkeycard]
  set σ : Fin k ≃ {v : V // v ≠ v₀} :=
    ((Finset.univ.image key).orderIsoOfFin hkeycard).toEquiv.trans
      (Equiv.ofBijective _ hbij2).symm with hσ
  have hσ_key : ∀ i, key (σ i) = (Finset.univ.image key).orderEmbOfFin hkeycard i := by
    intro i
    rw [← Finset.coe_orderIsoOfFin_apply]
    have h3 : (⟨key (σ i), Finset.mem_image_of_mem key (Finset.mem_univ _)⟩ :
        {x // x ∈ Finset.univ.image key})
        = (Finset.univ.image key).orderIsoOfFin hkeycard i := by
      rw [hσ]
      exact (Equiv.ofBijective _ hbij2).apply_symm_apply _
    exact Subtype.ext_iff.1 h3
  have hσ_mono : StrictMono fun i => key (σ i) := by
    intro i j hij
    show key (σ i) < key (σ j)
    rw [hσ_key, hσ_key]
    exact ((Finset.univ.image key).orderEmbOfFin hkeycard).strictMono hij
  -- triangularity of the sorted matrix
  have htri : (T.submatrix σ σ).BlockTriangular id := by
    intro i j hji
    by_contra hne
    rcases hentry (σ i) (σ j) hne with h | h
    · exact absurd (σ.injective h) (fun h' => absurd (h' ▸ hji) (lt_irrefl _))
    · exact absurd (hσ_mono.lt_iff_lt.1 h) (not_lt.2 hji.le)
  -- assemble
  have hdet' : (T.submatrix σ σ).det = T.det := Matrix.det_submatrix_equiv_self σ T
  rw [← hdet_sq, ← hdet', Matrix.det_of_isUpperTriangular htri, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [submatrix_apply]
  exact hdiag (σ i)

end PartC



section Dichotomy

variable (R : Type*) {V : Type*} (G : SimpleGraph V)
variable [Fintype V] [LinearOrder V] [DecidableRel G.Adj] (v₀ : V)

open scoped Classical in

theorem sq_det_minor_eq_ite [CommRing R] [IsDomain R]
    (S : Finset (Sym2 V)) (hS : S.card = Fintype.card {v // v ≠ v₀}) :
    ((G.reducedIncMatrix R v₀).submatrix
      (Fintype.equivFin {v // v ≠ v₀}).symm (S.orderEmbOfFin hS)).det ^ 2
      = if ↑S ⊆ G.edgeSet ∧ (fromEdgeSet (↑S : Set (Sym2 V))).Connected then 1 else 0 := by
  classical
  by_cases hsub : (↑S : Set (Sym2 V)) ⊆ G.edgeSet
  · by_cases hconn : (fromEdgeSet (↑S : Set (Sym2 V))).Connected
    · rw [if_pos ⟨hsub, hconn⟩]
      exact sq_det_minor_eq_one_of_connected R G v₀ S hS hsub hconn
    · rw [if_neg fun h => hconn h.2,
        det_minor_eq_zero_of_not_connected R G v₀ S hS hsub hconn]
      ring
  · rw [if_neg fun h => hsub h.1,
      det_minor_eq_zero_of_not_subset_edgeSet R G v₀ S hS hsub]
    ring

end Dichotomy

end SimpleGraph
end

section
open Finset Matrix Sym2

namespace SimpleGraph

variable (R : Type*) {V : Type*} (G : SimpleGraph V)
variable [Fintype V] [LinearOrder V] [DecidableRel G.Adj] (v₀ : V)


theorem card_ne_root_add_one : Fintype.card {v : V // v ≠ v₀} + 1 = Fintype.card V := by
  classical
  have h1 : Fintype.card {v : V // v ≠ v₀}
      = Fintype.card V - Fintype.card {v : V // v = v₀} :=
    Fintype.card_subtype_compl _
  rw [Fintype.card_subtype_eq] at h1
  have h2 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨v₀⟩
  omega

omit [DecidableRel G.Adj] in

theorem connected_fromEdgeSet_iff_isTree (S : Finset (Sym2 V))
    (hS : S.card = Fintype.card {v : V // v ≠ v₀}) (hsub : ↑S ⊆ G.edgeSet) :
    (fromEdgeSet (↑S : Set (Sym2 V))).Connected ↔ (fromEdgeSet (↑S : Set (Sym2 V))).IsTree := by
  constructor
  · intro hconn
    rw [isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    have hno_diag : (↑S : Set (Sym2 V)) \ Sym2.diagSet = ↑S :=
      sdiff_eq_left.mpr (Set.disjoint_left.mpr fun e heS hediag =>
        G.not_isDiag_of_mem_edgeSet (hsub heS) hediag)
    have hcard_edge : Nat.card (fromEdgeSet (↑S : Set (Sym2 V))).edgeSet = S.card := by
      rw [edgeSet_fromEdgeSet, hno_diag, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rw [hcard_edge, hS, Nat.card_eq_fintype_card]
    exact card_ne_root_add_one v₀
  · exact fun h => h.connected

open scoped Classical in

theorem det_reducedLapMatrix_eq_card_spanningTrees [CommRing R] [IsDomain R] :
    (G.reducedLapMatrix R v₀).det
      = ((Finset.univ.filter
          (fun S : {s : Finset (Sym2 V) // s.card = Fintype.card {v : V // v ≠ v₀}} =>
            ↑S.1 ⊆ G.edgeSet ∧ (fromEdgeSet (↑S.1 : Set (Sym2 V))).IsTree)).card : R) := by
  rw [det_reducedLapMatrix_eq_sum_sq]
  calc ∑ S : {s : Finset (Sym2 V) // s.card = Fintype.card {v : V // v ≠ v₀}},
        ((G.reducedIncMatrix R v₀).submatrix
          (Fintype.equivFin {v : V // v ≠ v₀}).symm (S.1.orderEmbOfFin S.2)).det ^ 2
      = ∑ S : {s : Finset (Sym2 V) // s.card = Fintype.card {v : V // v ≠ v₀}},
          if ↑S.1 ⊆ G.edgeSet ∧ (fromEdgeSet (↑S.1 : Set (Sym2 V))).IsTree
            then (1 : R) else 0 := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [sq_det_minor_eq_ite R G v₀ S.1 S.2]
        refine if_congr (and_congr_right fun hsub => ?_) rfl rfl
        exact connected_fromEdgeSet_iff_isTree G v₀ S.1 S.2 hsub
    _ = _ := by
        rw [Finset.sum_boole]

end SimpleGraph
end

open SimpleGraph Matrix Finset

private abbrev Trees {V:Type*} (G:SimpleGraph V) := {H:SimpleGraph V // H≤G ∧ H.IsTree}
private theorem edgeCard {V:Type*} [Fintype V] [DecidableEq V] (v:V) (H:SimpleGraph V) (ht:H.IsTree)
    [Fintype H.edgeSet] : H.edgeFinset.card=Fintype.card {u:V // u≠v} := by
  have hh := (SimpleGraph.isTree_iff_connected_and_card.mp ht).2
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,←H.edgeFinset_card] at hh
  rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
  omega

theorem SimpleGraph.det_reducedLapMatrix_eq_natCard_spanningTrees {V:Type*} [Fintype V] [LinearOrder V] (G:SimpleGraph V)
    [DecidableRel G.Adj] (v:V) : (G.reducedLapMatrix ℤ v).det=(Nat.card {H : SimpleGraph V // H ≤ G ∧ H.IsTree} : ℤ) := by
  classical
  rw [G.det_reducedLapMatrix_eq_card_spanningTrees]
  congr 1
  let k := Fintype.card {u:V // u≠v}
  let good := Finset.univ.filter (fun S:{s:Finset (Sym2 V)//s.card=k} =>
    (S.1:Set (Sym2 V))⊆G.edgeSet ∧ (fromEdgeSet (S.1:Set (Sym2 V))).IsTree)
  change good.card=Nat.card (Trees G)
  have ok (S:good) : (S.val.val:Set (Sym2 V))⊆G.edgeSet ∧ (fromEdgeSet (S.val.val:Set (Sym2 V))).IsTree :=
    (Finset.mem_filter.mp S.property).2
  have ed (S:good) : (fromEdgeSet (S.val.val:Set (Sym2 V))).edgeSet=S.val.val := by
    rw [edgeSet_fromEdgeSet]; exact sdiff_eq_left.mpr (Set.disjoint_left.mpr fun x hx hd => G.not_isDiag_of_mem_edgeSet ((ok S).1 hx) hd)
  let e : good ≃ Trees G := {
    toFun := fun S => ⟨fromEdgeSet (S.val.val:Set (Sym2 V)),edgeSet_subset_edgeSet.mp (by rw [ed]; exact (ok S).1),(ok S).2⟩
    invFun := fun H => ⟨⟨H.val.edgeFinset,edgeCard v H.val H.property.2⟩,by
      apply Finset.mem_filter.mpr; exact ⟨Finset.mem_univ _,by simpa using edgeSet_mono H.property.1,by simpa using H.property.2⟩⟩
    left_inv := fun S => by apply Subtype.ext; apply Subtype.ext; apply Finset.coe_injective; simp [ed]
    right_inv := fun H => by apply Subtype.ext; simp }
  rw [←Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]
end

section
namespace TriangleTreeMinor
open Matrix OMA.S_oeis_a351888

abbrev Nonroot (n : ℕ) := {v : V n // v.1.val ≠ 0}

def height {n : ℕ} (v : V n) := 2 * v.1.val + if v.2.val = 0 then 1 else v.2.val - 1

def parent {n : ℕ} (v : Nonroot n) : V n :=
  if v.val.2.val = 0 then ⟨v.val.1, ⟨1, by have := v.property; omega⟩⟩
  else if v.val.2.val = 1 then
    ⟨⟨v.val.1.val - 1, by have := v.val.1.isLt; omega⟩, ⟨0, by omega⟩⟩
  else ⟨v.val.1, ⟨v.val.2.val - 1, by have := v.val.2.isLt; omega⟩⟩

theorem height_parent {n : ℕ} (v : Nonroot n) : height (parent v) < height v.val := by
  have := v.property
  unfold parent
  split <;> rename_i h
  · simp [height, h]
  · split <;> rename_i h'
    · simp [height, h']; omega
    · have he : v.val.2.val - 1 ≠ 0 := by omega
      simp only [height, if_neg h, if_neg he]; omega

theorem adjacent_parent {n : ℕ} (v : Nonroot n) : (G n).Adj v.val (parent v) := by
  refine ⟨fun e => (height_parent v).ne (congrArg height e.symm), ?_⟩
  have := v.property
  by_cases h : v.val.2.val = 0
  · rw [parent, if_pos h]
    exact Or.inl (Or.inl ⟨rfl, by simp [h]⟩)
  · rw [parent, if_neg h]
    split <;> rename_i h'
    · exact Or.inr (Or.inr ⟨by dsimp; omega, by simp [h'], by simp [h']⟩)
    · exact Or.inr (Or.inl ⟨rfl, by dsimp; omega⟩)

/-- Column v is the signed edge from its parent to v, with the root row removed. -/
def treeMinor (n : ℕ) : Matrix (Nonroot n) (Nonroot n) ℤ := fun u v =>
  if u = v then 1 else if u.val = parent v then -1 else 0

theorem treeMinor_det (n : ℕ) : (treeMinor n).det = 1 := by
  classical
  let h : Nonroot n → ℕ := fun x => height x.val
  have lower {i j : Nonroot n} (hne : i ≠ j) (hle : h j ≤ h i) : treeMinor n i j = 0 := by
    have hx : i.val ≠ parent j := by
      intro e
      have hh := height_parent j
      rw [← e] at hh
      exact (not_lt_of_ge hle) hh
    simp [treeMinor, hne, hx]
  have htri : (treeMinor n).BlockTriangular h := by
    intro i j hlt
    exact lower (fun e => (ne_of_gt hlt) (congrArg h e)) hlt.le
  rw [htri.det]
  refine Finset.prod_eq_one fun k _ => ?_
  have he : (treeMinor n).toSquareBlock h k = 1 := by
    ext i j
    change treeMinor n i.val j.val = _
    by_cases hij : i = j
    · subst j; simp [treeMinor]
    · have hv : i.val ≠ j.val := fun e => hij (Subtype.ext e)
      rw [lower hv (le_of_eq (j.property.trans i.property.symm)), Matrix.one_apply_ne hij]
  rw [he, Matrix.det_one]

end TriangleTreeMinor
end

section
namespace TriangleCotree
open Matrix OMA.S_oeis_a351888

abbrev Site (n : ℕ) := {z : Fin n × Fin n // 0 < z.1.val ∧ 0 < z.2.val ∧ z.1.val + z.2.val < n}

def upperCell {n : ℕ} (s : Site n) : V n :=
  ⟨⟨n - s.val.2.val - 1, by have := s.val.2.isLt; omega⟩,
   ⟨2 * s.val.1.val, by have := s.property.2.2; dsimp; omega⟩⟩

def lowerCell {n : ℕ} (s : Site n) : V n :=
  ⟨⟨n - s.val.2.val, by have := s.property.2.1; omega⟩,
   ⟨2 * s.val.1.val + 1, by have := s.property.2.2; dsimp; omega⟩⟩

theorem link_rel {n : ℕ} (s : Site n) : R n (upperCell s) (lowerCell s) := by
  right
  have := s.property.2.2
  refine ⟨?_, ?_, rfl⟩
  · change n - s.val.2.val - 1 + 1 = n - s.val.2.val
    omega
  · change (2 * s.val.1.val + 1) % 2 = 1
    omega

theorem link_adj {n : ℕ} (s : Site n) : (G n).Adj (upperCell s) (lowerCell s) := by
  refine ⟨fun h => ?_, Or.inl (link_rel s)⟩
  have hh := congrArg (fun v : V n => v.2.val) h
  dsimp [upperCell, lowerCell] at hh
  omega

theorem vertex_ext {n : ℕ} {v w : V n} (hr : v.1.val = w.1.val) (hc : v.2.val = w.2.val) : v = w :=
  Sigma.ext (Fin.ext hr) ((Fin.heq_ext_iff (congrArg (fun i => 2 * i + 1) hr)).2 hc)

/-- Every upward link except the first in its row is indexed by exactly one interior face. -/
theorem unique_link {n : ℕ} {v w : V n} (hr : v.1.val + 1 = w.1.val)
    (ho : w.2.val % 2 = 1) (hc : v.2.val + 1 = w.2.val) (hfirst : 1 < w.2.val) :
    ∃! s : Site n, upperCell s = v ∧ lowerCell s = w := by
  have hv := v.2.isLt
  have hw := w.1.isLt
  let s : Site n := ⟨(⟨v.2.val / 2, by omega⟩, ⟨n - w.1.val, by omega⟩), by dsimp; omega⟩
  refine ⟨s, ⟨vertex_ext (by dsimp [upperCell, s]; omega) (by dsimp [upperCell, s]; omega),
    vertex_ext (by dsimp [lowerCell, s]; omega) (by dsimp [lowerCell, s]; omega)⟩, ?_⟩
  rintro u ⟨_, hl⟩
  have h₁ := congrArg (fun a : V n => a.1.val) hl
  have h₂ := congrArg (fun a : V n => a.2.val) hl
  have hu := u.val.2.isLt
  dsimp [lowerCell] at h₁ h₂
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext <;> dsimp [s] <;> omega

/-- The face boundary minor evaluates signed incidence at the mesh side (x,y) → (x+1,y). -/
def minor (n : ℕ) : Matrix (Site n) (Site n) ℤ := fun e s =>
  (if e = s then 1 else 0) -
    (if e.val.1.val + 1 = s.val.1.val ∧ e.val.2 = s.val.2 then 1 else 0)

theorem minor_det (n : ℕ) : (minor n).det = 1 := by
  classical
  let x : Site n → ℕ := fun s => s.val.1.val
  have lower {i j : Site n} (hne : i ≠ j) (hle : x j ≤ x i) : minor n i j = 0 := by
    have hx : i.val.1.val + 1 ≠ j.val.1.val := by change j.val.1.val ≤ i.val.1.val at hle; omega
    simp [minor, hne, hx]
  have htri : (minor n).BlockTriangular x := fun _ _ hlt =>
    lower (fun e => (ne_of_gt hlt) (congrArg x e)) hlt.le
  rw [htri.det]
  refine Finset.prod_eq_one fun k _ => ?_
  have he : (minor n).toSquareBlock x k = 1 := by
    ext i j
    change minor n i.val j.val = _
    by_cases hij : i = j
    · subst j; simp [minor]
    · rw [lower (fun e => hij (Subtype.ext e)) (le_of_eq (j.property.trans i.property.symm)),
        Matrix.one_apply_ne hij]
  rw [he, Matrix.det_one]

end TriangleCotree
end

section
open Matrix
namespace TriangleCycleGram

/-- A reduced incidence matrix and a face-boundary matrix give equal Gram determinants
when their complementary tree minors are unimodular. -/
theorem complementary_gram {t c : Type*} [Fintype t] [Fintype c] [DecidableEq t] [DecidableEq c]
    (T : Matrix t t ℤ) (C : Matrix t c ℤ) (A : Matrix t c ℤ) (F : Matrix c c ℤ)
    (hT : IsUnit T.det) (hF : IsUnit F.det) (hboundary : T * A + C * F = 0) :
    let D := fromCols T C
    let Z := fromRows A F
    (D * Dᵀ).det = (Zᵀ * Z).det := by
  let X := T⁻¹ * C
  have hC : T * X = C := by simp [X, ← Matrix.mul_assoc, T.mul_nonsing_inv hT]
  have hA : A = -(X * F) := by
    have he := congrArg (T⁻¹ * ·) (eq_neg_of_add_eq_zero_left hboundary)
    simpa [X, ← Matrix.mul_assoc, T.nonsing_inv_mul hT] using he
  have hD : fromCols T C = T * fromCols 1 X := by rw [mul_fromCols, Matrix.mul_one, hC]
  have hZ : fromRows A F = fromRows (-X) 1 * F := by rw [fromRows_mul, Matrix.one_mul, Matrix.neg_mul, hA]
  have hunit (k : ℤ) (hk : IsUnit k) : k * k = 1 := by
    rcases Int.isUnit_iff.mp hk with h | h <;> norm_num [h]
  dsimp only
  rw [hD, hZ, transpose_mul, transpose_mul]
  let P := fromCols (1 : Matrix t t ℤ) X
  let Q := fromRows (-X) (1 : Matrix c c ℤ)
  have hleft : (T * P) * (Pᵀ * Tᵀ) = T * (P * Pᵀ) * Tᵀ := by simp [Matrix.mul_assoc]
  have hright : (Fᵀ * Qᵀ) * (Q * F) = Fᵀ * (Qᵀ * Q) * F := by simp [Matrix.mul_assoc]
  rw [hleft, hright]
  dsimp only [P, Q]
  simp only [det_mul, det_transpose, transpose_fromCols, transpose_fromRows,
    transpose_one, transpose_neg, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg]
  rw [mul_right_comm, hunit _ hT, one_mul, mul_right_comm, hunit _ hF, one_mul,
    det_one_add_mul_comm, add_comm]

end TriangleCycleGram
end

section
namespace OMA.TriangleFaceIncidence

open scoped BigOperators

abbrev Site (n : ℕ) :=
  {z : Fin n × Fin n // 0 < z.1.val ∧ 0 < z.2.val ∧ z.1.val + z.2.val < n}

abbrev Point := ℤ × ℤ

def sitePoint {n : ℕ} (z : Site n) : Point := (z.val.1.val, z.val.2.val)

theorem sitePoint_injective (n : ℕ) : Function.Injective (@sitePoint n) := by
  intro p q h
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext
  · have h' := congrArg Prod.fst h
    dsimp [sitePoint] at h'
    exact_mod_cast h'
  · have h' := congrArg Prod.snd h
    dsimp [sitePoint] at h'
    exact_mod_cast h'

inductive Direction
  | horizontal | vertical | diagonal
  deriving DecidableEq

open Direction

instance : Fintype Direction where
  elems := {horizontal, vertical, diagonal}
  complete d := by cases d <;> simp

/-- An oriented mesh side is specified by its source and direction. -/
abbrev Side := Point × Direction

def offset : Direction → Point
  | horizontal => (1, 0)
  | vertical => (0, 1)
  | diagonal => (1, -1)

def advance (p : Point) (d : Direction) : Point :=
  (p.1 + (offset d).1, p.2 + (offset d).2)

def retreat (p : Point) (d : Direction) : Point :=
  (p.1 - (offset d).1, p.2 - (offset d).2)

@[simp] theorem advance_retreat (p : Point) (d : Direction) :
    advance (retreat p d) d = p := by cases p; simp [advance, retreat]

@[simp] theorem retreat_advance (p : Point) (d : Direction) :
    retreat (advance p d) d = p := by cases p; simp [advance, retreat]

/-- Lower-left lattice coordinate of a downward cell. -/
abbrev Down (n : ℕ) := {z : Fin n × Fin n // z.1.val + z.2.val + 1 < n}

abbrev Crossing (n : ℕ) := Down n × Direction

def downPoint {n : ℕ} (z : Down n) : Point := (z.val.1.val, z.val.2.val)

private theorem downPoint_injective (n : ℕ) : Function.Injective (@downPoint n) := by
  intro p q h
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext
  · have h' := congrArg Prod.fst h
    dsimp [downPoint] at h'
    exact_mod_cast h'
  · have h' := congrArg Prod.snd h
    dsimp [downPoint] at h'
    exact_mod_cast h'

/-- The horizontal and diagonal sides start above the base coordinate of the
    downward cell, and the vertical side starts to its right. -/
def source (p : Point) : Direction → Point
  | horizontal | diagonal => (p.1, p.2 + 1)
  | vertical => (p.1 + 1, p.2)

def sourceBase (p : Point) : Direction → Point
  | horizontal | diagonal => (p.1, p.2 - 1)
  | vertical => (p.1 - 1, p.2)

@[simp] theorem source_sourceBase (p : Point) (d : Direction) :
    source (sourceBase p d) d = p := by cases p; cases d <;> simp [source, sourceBase]

@[simp] theorem sourceBase_source (p : Point) (d : Direction) :
    sourceBase (source p d) d = p := by cases p; cases d <;> simp [source, sourceBase]

/-- The actual mesh side crossed by this primal edge. -/
def crossedSide {n : ℕ} (c : Crossing n) : Side := (source (downPoint c.1) c.2, c.2)

theorem crossedSide_injective (n : ℕ) : Function.Injective (@crossedSide n) := by
  rintro ⟨a, d⟩ ⟨b, e⟩ h
  have he : d = e := congrArg Prod.snd h
  subst e
  have hs : source (downPoint a) d = source (downPoint b) d := congrArg Prod.fst h
  have hab := downPoint_injective n <| by simpa using congrArg (fun p => sourceBase p d) hs
  subst b
  rfl

def InClosedTriangle (n : ℕ) (p : Point) : Prop :=
  0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ n

theorem crossedSide_closed {n : ℕ} (c : Crossing n) :
    InClosedTriangle n (crossedSide c).1 ∧
      InClosedTriangle n (advance (crossedSide c).1 c.2) := by
  obtain ⟨a, d⟩ := c
  have h := a.property
  cases d <;> simp [InClosedTriangle, crossedSide, downPoint, source, advance, offset] <;> omega

private theorem downPoint_exists {n : ℕ} (p : Point) (hx : 0 ≤ p.1) (hy : 0 ≤ p.2)
    (hs : p.1 + p.2 + 1 < n) : ∃ z : Down n, downPoint z = p := by
  let x : Fin n := ⟨p.1.toNat, by omega⟩
  let y : Fin n := ⟨p.2.toNat, by omega⟩
  refine ⟨⟨(x, y), ?_⟩, Prod.ext ?_ ?_⟩
  · dsimp [x, y]; omega
  · dsimp [downPoint, x]; omega
  · dsimp [downPoint, y]; omega

private theorem incidentSource_exists {n : ℕ} (p : Site n) (d : Direction) :
    ∃ z : Down n, source (downPoint z) d = sitePoint p := by
  have ⟨hx, hy, hs⟩ := p.property
  obtain ⟨z, hz⟩ := downPoint_exists (n := n) (sourceBase (sitePoint p) d)
    (by cases d <;> (simp [sourceBase, sitePoint] <;> omega))
    (by cases d <;> simp [sourceBase, sitePoint] <;> omega)
    (by cases d <;> simp [sourceBase, sitePoint] <;> omega)
  exact ⟨z, by rw [hz, source_sourceBase]⟩

private theorem incidentTarget_exists {n : ℕ} (p : Site n) (d : Direction) :
    ∃ z : Down n, source (downPoint z) d = retreat (sitePoint p) d := by
  have ⟨hx, hy, hs⟩ := p.property
  obtain ⟨z, hz⟩ := downPoint_exists (n := n) (sourceBase (retreat (sitePoint p) d) d)
    (by cases d <;> simp [sourceBase, retreat, offset, sitePoint] <;> omega)
    (by cases d <;> simp [sourceBase, retreat, offset, sitePoint] <;> omega)
    (by cases d <;> simp [sourceBase, retreat, offset, sitePoint] <;> omega)
  exact ⟨z, by rw [hz, source_sourceBase]⟩

/-- Every ambient mesh side incident to a strict interior site crosses a primal edge. -/
theorem crossedSide_exists_of_incident {n : ℕ} (p : Site n) (s : Side)
    (h : s.1 = sitePoint p ∨ advance s.1 s.2 = sitePoint p) :
    ∃ c : Crossing n, crossedSide c = s := by
  obtain ⟨q, d⟩ := s
  rcases h with h | h
  · obtain ⟨z, hz⟩ := incidentSource_exists p d
    exact ⟨(z, d), Prod.ext (hz.trans h.symm) rfl⟩
  · obtain ⟨z, hz⟩ := incidentTarget_exists p d
    have hq : q = retreat (sitePoint p) d := by
      simpa using congrArg (fun r => retreat r d) h
    exact ⟨(z, d), Prod.ext (hz.trans hq.symm) rfl⟩

/-- Every boundary vertex of a crossed side is wired to the single vertex `none`. -/
def wiredFace (n : ℕ) (p : Point) : Option (Site n) :=
  if h : 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < n then
    some ⟨(⟨p.1.toNat, by omega⟩, ⟨p.2.toNat, by omega⟩), by dsimp; omega⟩
  else none

theorem wiredFace_eq_some_iff {n : ℕ} {p : Point} {z : Site n} :
    wiredFace n p = some z ↔ p = sitePoint z := by
  unfold wiredFace
  split_ifs with h
  · obtain ⟨hx, hy, hs⟩ := h
    simp only [Option.some.injEq]
    constructor
    · intro he
      rw [← he]
      exact Prod.ext (by dsimp [sitePoint]; omega) (by dsimp [sitePoint]; omega)
    · intro he
      apply sitePoint_injective n
      rw [← he]
      exact Prod.ext (by dsimp [sitePoint]; omega) (by dsimp [sitePoint]; omega)
  · simp only [false_iff]
    rintro rfl
    have ⟨hx, hy, hs⟩ := z.property
    exact h (by dsimp [sitePoint]; omega)

theorem wiredFace_eq_none_iff {n : ℕ} {p : Point} (hp : InClosedTriangle n p) :
    wiredFace n p = none ↔ p.1 = 0 ∨ p.2 = 0 ∨ p.1 + p.2 = n := by
  have ⟨hx, hy, hsum⟩ := hp
  unfold wiredFace
  split_ifs with h
  · have ⟨hx', hy', hsum'⟩ := h
    simp only [false_iff]
    omega
  · simp only [true_iff]
    omega

private def mark (p q : Point) : ℤ := if p = q then 1 else 0

/-- A bounded face has positive incidence at a side's source and negative incidence
    at its target. The exterior contributes no row. -/
def signedIncidence (p : Point) (s : Side) : ℤ :=
  mark s.1 p - mark (advance s.1 s.2) p

def faceBoundary (n : ℕ) : Matrix (Site n) (Crossing n) ℤ :=
  fun z c => signedIncidence (sitePoint z) (crossedSide c)

theorem faceBoundary_apply {n : ℕ} (z : Site n) (c : Crossing n) :
    faceBoundary n z c =
      (if (crossedSide c).1 = sitePoint z then 1 else 0) -
      (if advance (crossedSide c).1 c.2 = sitePoint z then 1 else 0) := rfl

theorem faceBoundary_apply_wired {n : ℕ} (z : Site n) (c : Crossing n) :
    faceBoundary n z c =
      (if wiredFace n (crossedSide c).1 = some z then 1 else 0) -
      (if wiredFace n (advance (crossedSide c).1 c.2) = some z then 1 else 0) := by
  simp only [wiredFace_eq_some_iff, faceBoundary_apply]

private theorem sum_direction (f : Direction → ℤ) :
    (∑ d, f d) = f horizontal + f vertical + f diagonal := by
  have h : (Finset.univ : Finset Direction) = {horizontal, vertical, diagonal} := by
    ext d
    cases d <;> simp
  simp [h, add_comm, add_left_comm]

private theorem source_injective {n : ℕ} (d : Direction) :
    Function.Injective (fun z : Down n => source (downPoint z) d) := by
  intro a b h
  apply downPoint_injective n
  simpa using congrArg (fun p => sourceBase p d) h

private theorem sum_mark_source {n : ℕ} (d : Direction) (p : Point) (f : Point → ℤ)
    (h : ∃ z : Down n, source (downPoint z) d = p) :
    (∑ z : Down n, mark (source (downPoint z) d) p * f (source (downPoint z) d)) = f p := by
  obtain ⟨z, hz⟩ := h
  rw [Finset.sum_eq_single z]
  · simp [mark, hz]
  · intro w _ hw
    have hwp : source (downPoint w) d ≠ p := fun he => hw (source_injective d (he.trans hz.symm))
    simp [mark, hwp]
  · simp

private theorem mark_advance (p q : Point) (d : Direction) :
    mark (advance p d) q = mark p (retreat q d) := by
  have h : advance p d = q ↔ p = retreat q d := by
    constructor
    · intro he
      simpa using congrArg (fun z => retreat z d) he
    · intro he
      rw [he, advance_retreat]
  simp [mark, h]

private theorem gram_direction {n : ℕ} (p q : Site n) (d : Direction) :
    (∑ z : Down n, faceBoundary n p (z, d) * faceBoundary n q (z, d)) =
      2 * mark (sitePoint p) (sitePoint q) - mark (advance (sitePoint p) d) (sitePoint q) -
        mark (retreat (sitePoint p) d) (sitePoint q) := by
  let f (a : Point) := signedIncidence (sitePoint q) (a, d)
  change (∑ z : Down n, (mark (source (downPoint z) d) (sitePoint p) -
      mark (advance (source (downPoint z) d) d) (sitePoint p)) * f (source (downPoint z) d)) = _
  simp only [sub_mul, Finset.sum_sub_distrib, mark_advance _ (sitePoint p) d]
  rw [sum_mark_source d _ f (incidentSource_exists p d),
      sum_mark_source d _ f (incidentTarget_exists p d)]
  simp only [f, signedIncidence, advance_retreat]
  ring

private theorem quadratic_bounds {a b : ℤ} (h : a ^ 2 + a * b + b ^ 2 = 1) :
    (-1 ≤ a ∧ a ≤ 1) ∧ (-1 ≤ b ∧ b ≤ 1) := by
  have ha : 3 * a ^ 2 ≤ 4 := by nlinarith [sq_nonneg (a + 2 * b)]
  have hb : 3 * b ^ 2 ≤ 4 := by nlinarith [sq_nonneg (2 * a + b)]
  have bound (t : ℤ) (ht : 3 * t ^ 2 ≤ 4) : -1 ≤ t ∧ t ≤ 1 := by
    constructor <;> by_contra! he
    · have ht' : t ≤ -2 := by omega
      nlinarith [mul_nonneg (show 0 ≤ -t - 2 by omega) (show 0 ≤ -t + 2 by omega)]
    · have ht' : 2 ≤ t := by omega
      nlinarith [mul_nonneg (show 0 ≤ t - 2 by omega) (show 0 ≤ t + 2 by omega)]
  exact ⟨bound a ha, bound b hb⟩

/-- The six oriented displacements around a point are precisely the quadratic neighbors. -/
theorem neighbor_iff_steps (p q : Point) :
    (p.1 - q.1) ^ 2 + (p.1 - q.1) * (p.2 - q.2) + (p.2 - q.2) ^ 2 = 1 ↔
      ∃ d, advance p d = q ∨ retreat p d = q := by
  constructor
  · intro h
    have ⟨⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩⟩ := quadratic_bounds h
    interval_cases ha : (p.1 - q.1) <;> interval_cases hb : (p.2 - q.2) <;> norm_num at h
    all_goals
      first
      | exact ⟨horizontal, Or.inl (Prod.ext (by simp [advance, offset]; omega) (by simp [advance, offset]; omega))⟩
      | exact ⟨horizontal, Or.inr (Prod.ext (by simp [retreat, offset]; omega) (by simp [retreat, offset]; omega))⟩
      | exact ⟨vertical, Or.inl (Prod.ext (by simp [advance, offset]; omega) (by simp [advance, offset]; omega))⟩
      | exact ⟨vertical, Or.inr (Prod.ext (by simp [retreat, offset]; omega) (by simp [retreat, offset]; omega))⟩
      | exact ⟨diagonal, Or.inl (Prod.ext (by simp [advance, offset]; omega) (by simp [advance, offset]; omega))⟩
      | exact ⟨diagonal, Or.inr (Prod.ext (by simp [retreat, offset]; omega) (by simp [retreat, offset]; omega))⟩
  · rintro ⟨d, h | h⟩ <;> rw [← h] <;> cases d <;> simp [advance, retreat, offset]

private def step (p : Point) (e : Direction × Bool) : Point :=
  if e.2 then advance p e.1 else retreat p e.1

private theorem step_injective (p : Point) : Function.Injective (step p) := by
  rintro ⟨d, a⟩ ⟨e, b⟩ h
  cases d <;> cases e <;> cases a <;> cases b <;>
    simp [step, advance, retreat, offset, Prod.mk.injEq] at h ⊢ <;> omega

private theorem sum_steps (p q : Point) :
    (∑ e : Direction × Bool, mark (step p e) q) =
      if (p.1 - q.1) ^ 2 + (p.1 - q.1) * (p.2 - q.2) + (p.2 - q.2) ^ 2 = 1
        then 1 else 0 := by
  simp only [neighbor_iff_steps p q]
  split_ifs with h
  · obtain ⟨d, hd | hd⟩ := h
    all_goals
      have hs : ∃ e : Direction × Bool, step p e = q := by
        first | exact ⟨(d, true), hd⟩ | exact ⟨(d, false), hd⟩
      obtain ⟨e, he⟩ := hs
      rw [Finset.sum_eq_single e]
      · simp [mark, he]
      · intro w _ hw
        have hne : step p w ≠ q := fun hq => hw (step_injective p (hq.trans he.symm))
        simp [mark, hne]
      · simp
  · apply Finset.sum_eq_zero
    rintro ⟨d, b⟩ _
    have hne : step p (d, b) ≠ q := by
      intro he
      apply h
      cases b
      · exact ⟨d, Or.inr he⟩
      · exact ⟨d, Or.inl he⟩
    simp [mark, hne]

/-- The integer Dirichlet matrix on the strict triangular sites. -/
def dirichlet (n : ℕ) : Matrix (Site n) (Site n) ℤ := fun x y =>
  let a := (x.val.1.val : ℤ) - y.val.1.val
  let b := (x.val.2.val : ℤ) - y.val.2.val
  if x = y then 6 else if a ^ 2 + a * b + b ^ 2 = 1 then -1 else 0

/-- The signed bounded-face Gram matrix is the integer Dirichlet matrix, for every `n`. -/
theorem faceBoundary_gram (n : ℕ) :
    faceBoundary n * (faceBoundary n).transpose = dirichlet n := by
  ext p q
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  rw [Fintype.sum_prod_type_right]
  simp only [gram_direction, Finset.sum_sub_distrib]
  have hsteps := sum_steps (sitePoint p) (sitePoint q)
  rw [Fintype.sum_prod_type] at hsteps
  simp only [Fintype.sum_bool, step, Bool.false_eq_true, if_false, if_true, Finset.sum_add_distrib]
    at hsteps
  rw [sum_direction (fun _ => 2 * mark (sitePoint p) (sitePoint q))]
  have hdiag : sitePoint p = sitePoint q ↔ p = q := (sitePoint_injective n).eq_iff
  change (∑ d, mark (advance (sitePoint p) d) (sitePoint q)) +
    (∑ d, mark (retreat (sitePoint p) d) (sitePoint q)) =
      (if ((p.val.1.val : ℤ) - q.val.1.val) ^ 2 +
        ((p.val.1.val : ℤ) - q.val.1.val) * ((p.val.2.val : ℤ) - q.val.2.val) +
        ((p.val.2.val : ℤ) - q.val.2.val) ^ 2 = 1 then 1 else 0) at hsteps
  unfold dirichlet
  dsimp only
  by_cases hpq : p = q
  · subst q
    norm_num at hsteps
    rw [show mark (sitePoint p) (sitePoint p) = 1 by simp [mark], if_pos rfl]
    omega
  · rw [show mark (sitePoint p) (sitePoint q) = 0 from if_neg (hdiag.not.mpr hpq), if_neg hpq]
    split_ifs with h <;> simp only [h, if_true, if_false] at hsteps <;> omega

end OMA.TriangleFaceIncidence
end

section
namespace OMA.TriangleFaceIncidence

open OMA.S_oeis_a351888 (V R G)
open Direction
open scoped BigOperators

private theorem cell_ext {n : ℕ} {a b : V n}
    (hi : a.1.val = b.1.val) (hj : a.2.val = b.2.val) : a = b := by
  obtain ⟨i, j⟩ := a
  obtain ⟨i', j'⟩ := b
  have he : i = i' := Fin.ext hi
  subst i'
  have he' : j = j' := Fin.ext hj
  subst j'
  rfl

/-- `D_(x,y)` has row `n-1-y` and column `2*x+1`. -/
def downCell {n : ℕ} (z : Down n) : V n :=
  let r : Fin n := ⟨n - 1 - z.val.2.val, by have h := z.property; omega⟩
  ⟨r, ⟨2 * z.val.1.val + 1, by dsimp [r]; have h := z.property; omega⟩⟩

/-- The three up cells across the sides of `D_(x,y)` are `U_(x,y+1)`,
    `U_(x+1,y)` and `U_(x,y)`, respectively. -/
def upCell {n : ℕ} (c : Crossing n) : V n :=
  let z := c.1
  let r : Fin n := ⟨n - 1 - z.val.2.val - (if c.2 = horizontal then 1 else 0),
    by have h := z.property; omega⟩
  ⟨r, ⟨2 * (z.val.1.val + if c.2 = vertical then 1 else 0), by
    have h := z.property
    obtain ⟨z, d⟩ := c
    cases d <;> simp [r, z] <;> omega⟩⟩

private theorem downCell_injective (n : ℕ) : Function.Injective (@downCell n) := by
  intro a b h
  have hi := congrArg (fun v : V n => v.1.val) h
  have hj := congrArg (fun v : V n => v.2.val) h
  have ha := a.property
  have hb := b.property
  dsimp [downCell] at hi hj
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext <;> omega

private theorem downCell_mod {n : ℕ} (z : Down n) : (downCell z).2.val % 2 = 1 := by
  dsimp [downCell]
  omega

private theorem upCell_mod {n : ℕ} (c : Crossing n) : (upCell c).2.val % 2 = 0 := by
  dsimp [upCell]
  omega

/-- The primal edge going through the specified mesh side. -/
def primalPair {n : ℕ} (c : Crossing n) : Sym2 (V n) := s(downCell c.1, upCell c)

theorem primalPair_mem {n : ℕ} (c : Crossing n) : primalPair c ∈ (G n).edgeSet := by
  obtain ⟨z, d⟩ := c
  rw [primalPair, SimpleGraph.mem_edgeSet, G, SimpleGraph.fromRel_adj]
  refine ⟨fun he => ?_, ?_⟩
  · have h := congrArg (fun v : V n => v.2.val % 2) he
    rw [downCell_mod, upCell_mod] at h
    contradiction
  · have h := z.property
    cases d
    · right
      right
      simp [downCell, upCell]
      omega
    · left
      left
      simp [downCell, upCell]
      omega
    · right
      left
      simp [downCell, upCell]

private theorem primalPair_injective (n : ℕ) : Function.Injective (@primalPair n) := by
  rintro ⟨a, d⟩ ⟨b, e⟩ h
  change s(downCell a, upCell (a, d)) = s(downCell b, upCell (b, e)) at h
  rcases Sym2.eq_iff.mp h with ⟨hd, hu⟩ | ⟨hd, _⟩
  · have h := downCell_injective n hd
    subst b
    have hr := congrArg (fun v : V n => v.1.val) hu
    have hc := congrArg (fun v : V n => v.2.val) hu
    have ha := a.property
    cases d <;> cases e <;> first
    | rfl
    | exfalso
      simp [upCell] at hr hc <;> omega
  · exfalso
    have h := congrArg (fun v : V n => v.2.val % 2) hd
    rw [downCell_mod, upCell_mod] at h
    contradiction

private def downOf {n : ℕ} (v : V n) (hv : v.2.val % 2 = 1) : Down n :=
  ⟨(⟨v.2.val / 2, by have := v.2.isLt; have := v.1.isLt; omega⟩,
    ⟨n - 1 - v.1.val, by have := v.1.isLt; omega⟩), by
      dsimp
      have := v.2.isLt
      have := v.1.isLt
      omega⟩

private theorem downCell_downOf {n : ℕ} (v : V n) (hv : v.2.val % 2 = 1) :
    downCell (downOf v hv) = v := by
  have := v.1.isLt
  apply cell_ext <;> dsimp [downCell, downOf] <;> omega

private theorem primalPair_of_rel {n : ℕ} {a b : V n} (h : R n a b) :
    ∃ c : Crossing n, primalPair c = s(a, b) := by
  have hai := a.1.isLt
  have hbi := b.1.isLt
  rcases h with ⟨hi, hj⟩ | ⟨hi, hb, hj⟩
  · by_cases hb : b.2.val % 2 = 1
    · refine ⟨(downOf b hb, diagonal), Sym2.eq_iff.mpr (Or.inr ⟨downCell_downOf b hb, ?_⟩)⟩
      apply cell_ext <;> simp [upCell, downOf] <;> omega
    · have ha : a.2.val % 2 = 1 := by omega
      refine ⟨(downOf a ha, vertical), Sym2.eq_iff.mpr (Or.inl ⟨downCell_downOf a ha, ?_⟩)⟩
      apply cell_ext <;> simp [upCell, downOf] <;> omega
  · refine ⟨(downOf b hb, horizontal), Sym2.eq_iff.mpr (Or.inr ⟨downCell_downOf b hb, ?_⟩)⟩
    apply cell_ext <;> simp [upCell, downOf] <;> omega

def primalEdge {n : ℕ} (c : Crossing n) : (G n).edgeSet := ⟨primalPair c, primalPair_mem c⟩

/-- The side labels enumerate precisely the undirected edges of the given cell graph. -/
noncomputable def primalEdgeEquiv (n : ℕ) : Crossing n ≃ (G n).edgeSet :=
  Equiv.ofBijective (@primalEdge n) (by
    constructor
    · intro c d h
      exact primalPair_injective n (congrArg Subtype.val h)
    · rintro ⟨e, he⟩
      induction e using Sym2.inductionOn with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet, G, SimpleGraph.fromRel_adj] at he
        rcases he.2 with h | h
        · obtain ⟨c, hc⟩ := primalPair_of_rel h
          exact ⟨c, Subtype.ext hc⟩
        · obtain ⟨c, hc⟩ := primalPair_of_rel h
          exact ⟨c, Subtype.ext (hc.trans (Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)))⟩)

@[simp] theorem primalEdgeEquiv_apply {n : ℕ} (c : Crossing n) :
    primalEdgeEquiv n c = primalEdge c := rfl

/-- Direct the primal edge so the source of its crossed side is on the left. -/
def primalTail {n : ℕ} (c : Crossing n) : V n :=
  if c.2 = horizontal then downCell c.1 else upCell c

def primalHead {n : ℕ} (c : Crossing n) : V n :=
  if c.2 = horizontal then upCell c else downCell c.1

theorem primalPair_eq_tail_head {n : ℕ} (c : Crossing n) :
    primalPair c = s(primalTail c, primalHead c) := by
  by_cases h : c.2 = horizontal <;> simp [primalPair, primalTail, primalHead, h]

/-- The signed face boundary, with columns indexed by the actual primal edge set. -/
noncomputable def primalFaceBoundary (n : ℕ) : Matrix (Site n) ((G n).edgeSet) ℤ :=
  fun z e => faceBoundary n z ((primalEdgeEquiv n).symm e)

theorem primalFaceBoundary_apply_equiv {n : ℕ} (z : Site n) (c : Crossing n) :
    primalFaceBoundary n z (primalEdgeEquiv n c) = faceBoundary n z c := by
  unfold primalFaceBoundary
  rw [Equiv.symm_apply_apply]

theorem primalFaceBoundary_gram (n : ℕ) [Fintype (G n).edgeSet] :
    primalFaceBoundary n * (primalFaceBoundary n).transpose = dirichlet n := by
  ext p q
  have h := congrArg (fun m : Matrix (Site n) (Site n) ℤ => m p q) (faceBoundary_gram n)
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at h ⊢
  rw [← h]
  exact (Fintype.sum_equiv (primalEdgeEquiv n) _ _ (fun c => by
    rw [primalFaceBoundary_apply_equiv, primalFaceBoundary_apply_equiv])).symm

end OMA.TriangleFaceIncidence
end

section
namespace OMA.TriangleFaceIncidence

open OMA.S_oeis_a351888 (V G)
open Direction
open scoped BigOperators

/-- The oriented vertex-edge incidence, positive at the head and negative at the tail. -/
def primalIncidence (n : ℕ) : Matrix (V n) (Crossing n) ℤ := fun v c =>
  (if primalHead c = v then 1 else 0) - (if primalTail c = v then 1 else 0)

private def cellCode {n : ℕ} (v : V n) : Point := (v.1.val, v.2.val)

private theorem cellCode_injective (n : ℕ) : Function.Injective (@cellCode n) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  have hi := congrArg Prod.fst h
  have hj := congrArg Prod.snd h
  dsimp [cellCode] at hi hj
  have he : i = i' := Fin.ext (by exact_mod_cast hi)
  subst i'
  have he' : j = j' := Fin.ext (by exact_mod_cast hj)
  subst j'
  rfl

private def tailCode (n : ℕ) (p : Point) : Direction → Point
  | horizontal => (n - p.2, 2 * p.1 + 1)
  | vertical => (n - 1 - p.2, 2 * p.1)
  | diagonal => (n - p.2, 2 * p.1)

private def headCode (n : ℕ) (p : Point) : Direction → Point
  | horizontal => (n - 1 - p.2, 2 * p.1)
  | vertical => (n - 1 - p.2, 2 * p.1 - 1)
  | diagonal => (n - p.2, 2 * p.1 + 1)

private theorem primalTail_code {n : ℕ} (c : Crossing n) :
    cellCode (primalTail c) = tailCode n (crossedSide c).1 (crossedSide c).2 := by
  obtain ⟨z, d⟩ := c
  have hz := z.property
  cases d <;> simp [cellCode, primalTail, tailCode, crossedSide, source, downPoint,
    downCell, upCell, Prod.mk.injEq] <;> omega

private theorem primalHead_code {n : ℕ} (c : Crossing n) :
    cellCode (primalHead c) = headCode n (crossedSide c).1 (crossedSide c).2 := by
  obtain ⟨z, d⟩ := c
  have hz := z.property
  cases d <;> simp [cellCode, primalHead, headCode, crossedSide, source, downPoint,
    downCell, upCell, Prod.mk.injEq] <;> omega

private def incidentSource (p : Point) (d : Direction) (outgoing : Bool) : Point :=
  if outgoing then p else retreat p d

private theorem incidentCrossing_exists {n : ℕ} (p : Site n) (d : Direction) (b : Bool) :
    ∃ c : Crossing n, crossedSide c = (incidentSource (sitePoint p) d b, d) := by
  apply crossedSide_exists_of_incident p
  cases b
  · exact Or.inr (advance_retreat _ _)
  · exact Or.inl rfl

private noncomputable def incidentCrossing {n : ℕ} (p : Site n) (d : Direction)
    (b : Bool) : Crossing n := (incidentCrossing_exists p d b).choose

private theorem incidentCrossing_spec {n : ℕ} (p : Site n) (d : Direction) (b : Bool) :
    crossedSide (incidentCrossing p d b) = (incidentSource (sitePoint p) d b, d) :=
  (incidentCrossing_exists p d b).choose_spec

private theorem incidentCrossing_dir {n : ℕ} (p : Site n) (d : Direction) (b : Bool) :
    (incidentCrossing p d b).2 = d := congrArg Prod.snd (incidentCrossing_spec p d b)

private theorem source_eq_iff_target_eq (a p : Point) (d : Direction) :
    advance a d = p ↔ a = retreat p d := by
  constructor
  · intro h
    simpa using congrArg (fun q => retreat q d) h
  · intro h
    rw [h, advance_retreat]

private theorem sum_endpoint {n : ℕ} (p : Site n) (d : Direction) (b : Bool)
    (f : Crossing n → ℤ) :
    (∑ z : Down n, (if (crossedSide (z, d)).1 = incidentSource (sitePoint p) d b
      then f (z, d) else 0)) = f (incidentCrossing p d b) := by
  let c := incidentCrossing p d b
  have hd : c.2 = d := incidentCrossing_dir p d b
  have hc : (c.1, d) = c := Prod.ext rfl hd.symm
  have hs := congrArg Prod.fst (incidentCrossing_spec p d b)
  rw [Finset.sum_eq_single c.1]
  · rw [hc, if_pos hs]
  · intro z _ hz
    apply if_neg
    intro he
    have hside : crossedSide (z, d) = crossedSide c :=
      Prod.ext (he.trans hs.symm) hd.symm
    exact hz (congrArg Prod.fst (crossedSide_injective n hside))
  · simp

private theorem incidence_sum_direction {n : ℕ} (v : V n) (p : Site n) (d : Direction) :
    (∑ z : Down n, primalIncidence n v (z, d) * faceBoundary n p (z, d)) =
      primalIncidence n v (incidentCrossing p d true) -
        primalIncidence n v (incidentCrossing p d false) := by
  simp only [faceBoundary_apply, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
    source_eq_iff_target_eq _ (sitePoint p) d]
  exact congrArg₂ (· - ·)
    (sum_endpoint p d true (primalIncidence n v))
    (sum_endpoint p d false (primalIncidence n v))

private theorem boundary_sum_direction (f : Direction → ℤ) :
    (∑ d, f d) = f horizontal + f vertical + f diagonal := by
  have h : (Finset.univ : Finset Direction) = {horizontal, vertical, diagonal} := by
    ext d
    cases d <;> simp
  simp [h, add_comm, add_left_comm]

/-- The six primal edges around each bounded face form a signed cycle. -/
theorem primalIncidence_mul_faceBoundary_transpose (n : ℕ) :
    primalIncidence n * (faceBoundary n).transpose = 0 := by
  ext v p
  rw [Matrix.mul_apply, Matrix.zero_apply, Fintype.sum_prod_type_right]
  simp only [Matrix.transpose_apply, incidence_sum_direction]
  rw [boundary_sum_direction]
  have heq : ∀ a b : V n, a = b ↔ cellCode a = cellCode b :=
    fun _ _ => (cellCode_injective n).eq_iff.symm
  simp only [primalIncidence, heq, primalTail_code, primalHead_code, incidentCrossing_spec,
    incidentSource, Bool.false_eq_true, if_false, if_true, tailCode, headCode, retreat, offset]
  ring_nf

private theorem primalHead_adj_primalTail {n : ℕ} (c : Crossing n) :
    (G n).Adj (primalHead c) (primalTail c) := by
  have h := primalPair_mem c
  rw [primalPair_eq_tail_head, SimpleGraph.mem_edgeSet] at h
  exact h.symm

private theorem signed_incidence_product {n : ℕ} (c : Crossing n) (u v : V n)
    [DecidableRel (G n).Adj] :
    primalIncidence n u c * primalIncidence n v c =
      (if u = v then 1 else -1) *
        ((G n).incMatrix ℤ u (primalPair c) * (G n).incMatrix ℤ v (primalPair c)) := by
  have hadj := primalHead_adj_primalTail c
  have hne := hadj.ne
  simp only [primalIncidence, SimpleGraph.incMatrix_apply', primalPair_eq_tail_head,
    SimpleGraph.mk'_mem_incidenceSet_iff, hadj.symm, true_and]
  by_cases huv : u = v
  · subst v
    by_cases hh : primalHead c = u <;> by_cases ht : primalTail c = u <;>
      simp_all [eq_comm]
  · by_cases hu₁ : primalHead c = u <;> by_cases hu₂ : primalTail c = u <;>
      by_cases hv₁ : primalHead c = v <;> by_cases hv₂ : primalTail c = v <;>
      simp_all [eq_comm]

private theorem unsigned_incidence_sum {n : ℕ} (u v : V n) [DecidableRel (G n).Adj] :
    (∑ c : Crossing n, (G n).incMatrix ℤ u (primalPair c) *
        (G n).incMatrix ℤ v (primalPair c)) =
      ((G n).incMatrix ℤ * ((G n).incMatrix ℤ).transpose) u v := by
  let f (e : Sym2 (V n)) := (G n).incMatrix ℤ u e * (G n).incMatrix ℤ v e
  change (∑ c : Crossing n, f (primalPair c)) = _
  rw [Matrix.mul_apply]
  change (∑ c : Crossing n, f (primalPair c)) = ∑ e, f e
  calc
    _ = ∑ e : (G n).edgeSet, f e.val := Fintype.sum_equiv (primalEdgeEquiv n) _ _ (fun _ => rfl)
    _ = ∑ e ∈ Finset.univ.filter (· ∈ (G n).edgeSet), f e := by
      simpa only [Finset.subtype_univ] using
        (Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := (· ∈ (G n).edgeSet)) f)
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      split_ifs with he
      · rfl
      · simp [f, (G n).incMatrix_of_notMem_incidenceSet (a := u) (R := ℤ)
          (fun h => he h.1)]

/-- The oriented primal incidence has the usual unweighted graph Laplacian as its Gram matrix. -/
theorem primalIncidence_gram (n : ℕ) [DecidableRel (G n).Adj] :
    primalIncidence n * (primalIncidence n).transpose = (G n).lapMatrix ℤ := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.transpose_apply, signed_incidence_product,
    ← Finset.mul_sum]
  rw [unsigned_incidence_sum, (G n).incMatrix_mul_transpose, Matrix.of_apply]
  simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply]
  by_cases h : u = v
  · subst v
    simp
  · by_cases ha : (G n).Adj u v <;> simp [h, ha]



end OMA.TriangleFaceIncidence
end

section
namespace TriangleSplit
open OMA.S_oeis_a351888 OMA.TriangleFaceIncidence
open Direction TriangleTreeMinor

def treeCross {n : ℕ} (v : Nonroot n) : Crossing n :=
  let j := v.val.2.val
  let k := if j = 0 then 0 else (j-1)/2
  let d := if j = 0 then diagonal else if j = 1 then horizontal else if j % 2 = 0 then vertical else diagonal
  have hr := v.property
  have hn := v.val.1.isLt
  have hj := v.val.2.isLt
  (⟨(⟨k, by dsimp [k,j]; split <;> omega⟩, ⟨n-1-v.val.1.val, by omega⟩), by
    dsimp [k,j]; split <;> omega⟩, d)

def cotreeCross {n : ℕ} (s : Site n) : Crossing n :=
  (⟨(s.val.1, ⟨s.val.2.val - 1, by have := s.val.2.isLt; omega⟩), by
    dsimp; have := s.property; omega⟩, horizontal)

def classify {n : ℕ} (c : Crossing n) : Nonroot n ⊕ Site n :=
  let z := c.1
  let row := n-1-z.val.2.val
  have hz := z.property
  have hr : row < n := by dsimp [row]; omega
  have hpos : row ≠ 0 := by dsimp [row]; omega
  match c.2 with
  | horizontal => if h : z.val.1.val = 0 then
      Sum.inl ⟨⟨⟨row, hr⟩, ⟨1, by dsimp; omega⟩⟩, hpos⟩
    else Sum.inr ⟨(z.val.1, ⟨z.val.2.val + 1, by omega⟩), by dsimp; omega⟩
  | vertical => Sum.inl ⟨⟨⟨row, hr⟩, ⟨2*z.val.1.val+2, by dsimp [row]; omega⟩⟩, hpos⟩
  | diagonal => Sum.inl ⟨⟨⟨row, hr⟩, ⟨if z.val.1.val = 0 then 0 else 2*z.val.1.val+1, by
      dsimp [row]; split <;> omega⟩⟩, hpos⟩

private theorem crossing_ext {n : ℕ} {a b : Crossing n} (hx : a.1.val.1.val = b.1.val.1.val)
    (hy : a.1.val.2.val = b.1.val.2.val) (hd : a.2 = b.2) : a = b :=
  Prod.ext (Subtype.ext (Prod.ext (Fin.ext hx) (Fin.ext hy))) hd

private theorem classify_tree {n : ℕ} (v : Nonroot n) : classify (treeCross v) = Sum.inl v := by
  have hi := v.val.1.isLt
  have hj := v.val.2.isLt
  by_cases hz : v.val.2.val = 0
  · simp [treeCross, classify, hz]
    apply Subtype.ext; apply TriangleCotree.vertex_ext <;> dsimp <;> omega
  by_cases ho : v.val.2.val = 1
  · simp [treeCross, classify, ho]
    apply Subtype.ext; apply TriangleCotree.vertex_ext <;> dsimp <;> omega
  by_cases he : v.val.2.val % 2 = 0
  · simp only [treeCross, hz, ho, he, if_false, if_true, classify, Sum.inl.injEq]
    apply Subtype.ext; apply TriangleCotree.vertex_ext <;> dsimp <;> omega
  · have hk : (v.val.2.val - 1) / 2 ≠ 0 := by omega
    simp only [treeCross, hz, ho, he, if_false, classify, hk, Sum.inl.injEq]
    apply Subtype.ext; apply TriangleCotree.vertex_ext <;> dsimp <;> omega

private theorem classify_cotree {n : ℕ} (s : Site n) : classify (cotreeCross s) = Sum.inr s := by
  have hs := s.property
  have hx : s.val.1.val ≠ 0 := by omega
  simp only [cotreeCross, classify, hx, ↓reduceDIte, Sum.inr.injEq]
  apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
  · rfl
  · dsimp; omega

private theorem rebuild {n : ℕ} (c : Crossing n) : Sum.elim treeCross cotreeCross (classify c) = c := by
  obtain ⟨z,d⟩ := c
  have hz := z.property
  cases d with
  | horizontal =>
    by_cases hx : z.val.1.val = 0
    · apply crossing_ext <;> simp [classify, hx, treeCross]; omega
    · simp [classify, hx, Sum.elim, cotreeCross]
  | vertical =>
    have h₁ : 2*z.val.1.val+2 ≠ 1 := by omega
    have he : (2*z.val.1.val+2)%2 = 0 := by omega
    apply crossing_ext <;> simp [classify, treeCross, h₁, he] <;> omega
  | diagonal =>
    apply crossing_ext <;> by_cases hx : z.val.1.val = 0 <;> simp [classify, treeCross, hx] <;> omega

def crossingEquiv (n : ℕ) : Nonroot n ⊕ Site n ≃ Crossing n where
  toFun := Sum.elim treeCross cotreeCross
  invFun := classify
  left_inv := fun x => by cases x with | inl v => exact classify_tree v | inr s => exact classify_cotree s
  right_inv := rebuild

theorem cotree_side {n : ℕ} (s : Site n) : crossedSide (cotreeCross s) = (sitePoint s, horizontal) := by
  refine Prod.ext (Prod.ext rfl ?_) rfl
  have hs := s.property
  dsimp [crossedSide, cotreeCross, source, downPoint, sitePoint]
  omega

theorem cotree_boundary {n : ℕ} (e s : Site n) :
    faceBoundary n s (cotreeCross e) = TriangleCotree.minor n e s := by
  rw [faceBoundary_apply, cotree_side]
  have hh : advance (sitePoint e) horizontal = sitePoint s ↔
      e.val.1.val + 1 = s.val.1.val ∧ e.val.2 = s.val.2 := by
    simp [advance, sitePoint, offset, Prod.ext_iff, Fin.ext_iff]
    omega
  have hd : (cotreeCross e).2 = horizontal := rfl
  simp only [TriangleCotree.minor, (sitePoint_injective n).eq_iff, hd, hh]

end TriangleSplit
end

section
namespace TriangleSplit
open OMA.S_oeis_a351888 OMA.TriangleFaceIncidence TriangleTreeMinor

private theorem endpoints {n : ℕ} (v : Nonroot n) :
    s(primalHead (treeCross v), primalTail (treeCross v)) = s(v.val, parent v) := by
  have hr := v.val.1.isLt
  have hj := v.val.2.isLt
  have hp := v.property
  apply Sym2.eq_iff.mpr
  by_cases hz : v.val.2.val = 0
  · simp only [treeCross, parent, if_pos hz]
    right; constructor <;> apply TriangleCotree.vertex_ext <;>
      simp [primalHead, primalTail, downCell, upCell] <;> omega
  by_cases ho : v.val.2.val = 1
  · simp only [treeCross, parent, if_neg hz, if_pos ho]
    right; constructor <;> apply TriangleCotree.vertex_ext <;>
      simp [primalHead, primalTail, downCell, upCell] <;> omega
  by_cases he : v.val.2.val % 2 = 0
  · simp only [treeCross, parent, if_neg hz, if_neg ho, if_pos he]
    right; constructor <;> apply TriangleCotree.vertex_ext <;>
      simp [primalHead, primalTail, downCell, upCell] <;> omega
  · simp only [treeCross, parent, if_neg hz, if_neg ho, if_neg he]
    left; constructor <;> apply TriangleCotree.vertex_ext <;>
      simp [primalHead, primalTail, downCell, upCell] <;> omega

def orientation {n : ℕ} (v : Nonroot n) : ℤ := if primalHead (treeCross v) = v.val then 1 else -1

theorem tree_incidence {n : ℕ} (i j : Nonroot n) :
    primalIncidence n i.val (treeCross j) = treeMinor n i j * orientation j := by
  have hn : parent j ≠ j.val := fun e => (height_parent j).ne (congrArg height e)
  unfold primalIncidence orientation treeMinor
  rcases Sym2.eq_iff.mp (endpoints j) with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [h₁,h₂] <;>
    by_cases hij : i = j
  all_goals split_ifs <;> grind [Subtype.ext_iff]

theorem tree_unit (n : ℕ) : IsUnit (((primalIncidence n).submatrix Subtype.val (@treeCross n)).det) := by
  have he : (primalIncidence n).submatrix Subtype.val (@treeCross n) =
      treeMinor n * Matrix.diagonal orientation := by
    ext i j
    rw [Matrix.mul_diagonal]
    exact tree_incidence i j
  rw [he, Matrix.det_mul, treeMinor_det, one_mul, Matrix.det_diagonal]
  apply IsUnit.prod_univ_iff.mpr
  intro i
  unfold orientation
  split <;> simp

end TriangleSplit
end

section
namespace OMA.TriangleFaceIncidence

open OMA.S_oeis_a351888 (V G a)
open TriangleTreeMinor (Nonroot)

private def topCell {n : ℕ} (hn : 0 < n) : V n :=
  ⟨⟨0, hn⟩, ⟨0, by change 0 < 1; omega⟩⟩

private theorem row_ne_zero_iff {n : ℕ} (hn : 0 < n) (v : V n) :
    v.1.val ≠ 0 ↔ v ≠ topCell hn := by
  apply not_congr
  constructor
  · rintro h
    obtain ⟨i, j⟩ := v
    have hi : i = (topCell hn).1 := Fin.ext h
    cases hi
    have hj : j = (topCell hn).2 := Fin.ext (by have := j.isLt; dsimp [topCell] at *; omega)
    cases hj
    rfl
  · intro h
    exact congrArg (fun z : V n => z.1.val) h

/-- The oriented primal incidence with the unique row-zero cell deleted. -/
def reducedPrimalIncidence (n : ℕ) : Matrix (Nonroot n) (Crossing n) ℤ :=
  (primalIncidence n).submatrix Subtype.val id

/-- The determinant of the reduced primal Gram matrix counts spanning trees. -/
theorem reducedPrimalIncidence_gram_det (n : ℕ) (hn : 0 < n) :
    (reducedPrimalIncidence n * (reducedPrimalIncidence n).transpose).det = (a n : ℤ) := by
  let base := LinearOrder.lift' (Fintype.equivFin (V n)) (Fintype.equivFin (V n)).injective
  let order : LinearOrder (V n) :=
    { base with
      toDecidableEq := inferInstance
      compare_eq_compareOfLessAndEq := by
        intro x y
        rw [@LinearOrder.compare_eq_compareOfLessAndEq _ base]
        exact congrArg (fun d => @compareOfLessAndEq _ x y base.toLT
          (base.toDecidableLT x y) d) (Subsingleton.elim _ _) }
  classical
  let e : Nonroot n ≃ {v : V n // v ≠ topCell hn} :=
    Equiv.subtypeEquivRight (row_ne_zero_iff hn)
  have he : (reducedPrimalIncidence n * (reducedPrimalIncidence n).transpose) =
      ((G n).reducedLapMatrix ℤ (topCell hn)).submatrix e e := by
    rw [reducedPrimalIncidence, Matrix.transpose_submatrix, ← Matrix.submatrix_mul _ _ _ id _
      Function.bijective_id, primalIncidence_gram]
    rfl
  rw [he, Matrix.det_submatrix_equiv_self]
  exact (G n).det_reducedLapMatrix_eq_natCard_spanningTrees (topCell hn)

/-- The sequence counts trees by the reduced oriented primal incidence Gram determinant. -/
theorem a_eq_reducedPrimalIncidence_gram_natAbs (n : ℕ) (hn : 0 < n) :
    let D : Matrix (Nonroot n) (Crossing n) ℤ := (primalIncidence n).submatrix Subtype.val id
    a n = (D * D.transpose).det.natAbs := by
  change a n = (reducedPrimalIncidence n * (reducedPrimalIncidence n).transpose).det.natAbs
  rw [reducedPrimalIncidence_gram_det n hn, Int.natAbs_natCast]

end OMA.TriangleFaceIncidence
end

section
namespace TriangleDuality
open Matrix OMA.S_oeis_a351888 OMA.TriangleFaceIncidence TriangleTreeMinor TriangleSplit

theorem tree_count (n : ℕ) (hn : 0 < n) : a n = (dirichlet n).det.natAbs := by
  let D : Matrix (Nonroot n) (Crossing n) ℤ := (primalIncidence n).submatrix Subtype.val id
  let Z := (faceBoundary n)ᵀ
  let e := crossingEquiv n
  let T := D.submatrix id treeCross
  let C := D.submatrix id cotreeCross
  let A := Z.submatrix treeCross id
  let F := Z.submatrix cotreeCross id
  have hD : fromCols T C = D.submatrix id e := by
    ext i j; cases j <;> rfl
  have hZ : fromRows A F = Z.submatrix e id := by
    ext i j; cases i <;> rfl
  have hF : F = TriangleCotree.minor n := by
    ext i j; exact cotree_boundary i j
  have hz : D * Z = 0 := by
    ext i j
    exact congrArg (fun M : Matrix (V n) (Site n) ℤ => M i.val j) (primalIncidence_mul_faceBoundary_transpose n)
  have hprod : T * A + C * F = 0 := by
    rw [← fromCols_mul_fromRows, hD, hZ, submatrix_mul_equiv, hz]; rfl
  have hu : IsUnit F.det := by rw [hF, TriangleCotree.minor_det]; exact isUnit_one
  have he := TriangleCycleGram.complementary_gram T C A F (tree_unit n) hu hprod
  dsimp only at he
  rw [hD, hZ] at he
  change (D.submatrix id e * Dᵀ.submatrix e id).det =
    (Zᵀ.submatrix id e * Z.submatrix e id).det at he
  rw [submatrix_mul_equiv D Dᵀ id e id, submatrix_mul_equiv Zᵀ Z id e id,
    submatrix_id_id, submatrix_id_id] at he
  rw [a_eq_reducedPrimalIncidence_gram_natAbs n hn]
  change (D * Dᵀ).det.natAbs = (dirichlet n).det.natAbs
  rw [he]
  change (faceBoundary n * (faceBoundary n)ᵀ).det.natAbs = _
  rw [faceBoundary_gram]

end TriangleDuality
end

section
namespace OMA.TriangleMode

noncomputable section

/-- The character at `x e₁ - y e₃` for a triple whose first and third entries are `a, c`. -/
def character (a c : ℂ) (x y : ℤ) : ℂ := a ^ x * c ^ (-y)

/-- The signed sum of the six permutations of a triangular lattice character. -/
def mode (a b c : ℂ) : ℤ → ℤ → ℂ :=
  character a c + character b a + character c b - character a b - character b c - character c a

/-- The Laplacian eigenvalue of a character and of its alternating sum. -/
def eigenvalue (a b c : ℂ) : ℂ := 6 - (a + a⁻¹ + b + b⁻¹ + c + c⁻¹)

/-- The Laplacian on the full triangular lattice with six neighbors at each site. -/
def stencil (f : ℤ → ℤ → ℂ) (x y : ℤ) : ℂ :=
  6 * f x y - (f (x + 1) y + f (x - 1) y + f x (y + 1) + f x (y - 1) +
    f (x + 1) (y - 1) + f (x - 1) (y + 1))

private theorem product_eq_inv {a b c : ℂ} (hb : b ≠ 0) (h : a * b * c = 1) :
    a * c = b⁻¹ := by
  rw [← one_div, eq_div_iff hb]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h

private theorem stencil_add (f g : ℤ → ℤ → ℂ) (x y : ℤ) :
    stencil (f + g) x y = stencil f x y + stencil g x y := by
  unfold stencil
  simp only [Pi.add_apply]
  ring

private theorem stencil_sub (f g : ℤ → ℤ → ℂ) (x y : ℤ) :
    stencil (f - g) x y = stencil f x y - stencil g x y := by
  unfold stencil
  simp only [Pi.sub_apply]
  ring

/-- Each character is a six-step eigenfunction. -/
theorem stencil_character {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hprod : a * b * c = 1) (x y : ℤ) :
    stencil (character a c) x y = eigenvalue a b c * character a c x y := by
  have hac := product_eq_inv hb hprod
  have hinv : a⁻¹ * c⁻¹ = b := by rw [← mul_inv, hac, inv_inv]
  simp only [stencil, eigenvalue, character, sub_eq_add_neg, neg_add_rev, zpow_add₀ ha,
    zpow_add₀ hc, zpow_one, zpow_neg_one, neg_neg]
  calc
    _ = (6 - (a + a⁻¹ + a * c + a⁻¹ * c⁻¹ + c + c⁻¹)) * (a ^ x * c ^ (-y)) := by
      ring
    _ = _ := by rw [hac, hinv]; ring

/-- The alternating mode satisfies the same eigenvalue equation on the full lattice. -/
theorem stencil_mode {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hprod : a * b * c = 1) (x y : ℤ) :
    stencil (mode a b c) x y = eigenvalue a b c * mode a b c x y := by
  have hperm (u v w : ℂ) (h : u * v * w = a * b * c) : u * v * w = 1 := h.trans hprod
  simp only [mode, stencil_add, stencil_sub,
    stencil_character ha hb hc hprod,
    stencil_character hb hc ha (hperm b c a (by ring)),
    stencil_character hc ha hb (hperm c a b (by ring)),
    stencil_character ha hc hb (hperm a c b (by ring)),
    stencil_character hb ha hc (hperm b a c (by ring)),
    stencil_character hc hb ha (hperm c b a (by ring)), eigenvalue, Pi.add_apply, Pi.sub_apply]
  ring

@[simp] theorem mode_zero_left (a b c : ℂ) (y : ℤ) : mode a b c 0 y = 0 := by
  simp only [mode, Pi.add_apply, Pi.sub_apply, character, zpow_zero, one_mul]
  ring

@[simp] theorem mode_zero_right (a b c : ℂ) (x : ℤ) : mode a b c x 0 = 0 := by
  simp only [mode, Pi.add_apply, Pi.sub_apply, character, neg_zero, zpow_zero, mul_one]
  ring

/-- When the three roots have the same `n`th power, the mode vanishes on `x + y = n`. -/
theorem mode_zero_sum {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    {n : ℕ} (hab : a ^ n = b ^ n) (hbc : b ^ n = c ^ n) {x y : ℤ}
    (hxy : x + y = n) : mode a b c x y = 0 := by
  have hy : -y = x + -(n : ℤ) := by omega
  simp only [mode, Pi.add_apply, Pi.sub_apply, character, hy, zpow_add₀ ha, zpow_add₀ hb,
    zpow_add₀ hc, zpow_neg, zpow_natCast, hab, hbc]
  ring

/-- Swapping the coordinates negates the mode for the inverted triple. -/
theorem mode_swap (a b c : ℂ) (x y : ℤ) :
    mode a b c y x = -mode a⁻¹ b⁻¹ c⁻¹ x y := by
  simp only [mode, Pi.add_apply, Pi.sub_apply, character, inv_zpow, ← zpow_neg, neg_neg]
  ring

/-- Exchanging the first and third roots changes the sign of the mode. -/
theorem mode_reverse (a b c : ℂ) (x y : ℤ) :
    mode c b a x y = -mode a b c x y := by
  simp only [mode, Pi.add_apply, Pi.sub_apply]
  ring

/-- The alternating mode evaluated at the first interior lattice point is a Vandermonde. -/
theorem mode_one_one {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hprod : a * b * c = 1) : mode a b c 1 1 = (a - b) * (a - c) * (b - c) := by
  have ha' := product_eq_inv ha (show b * a * c = 1 by simpa [mul_comm b a] using hprod)
  have hb' := product_eq_inv hb hprod
  have hc' := product_eq_inv hc (show a * c * b = 1 by simpa [mul_right_comm a c b] using hprod)
  simp only [mode, Pi.add_apply, Pi.sub_apply, character, zpow_one, zpow_neg_one,
    ← ha', ← hb', ← hc']
  ring

open scoped BigOperators

/-- Strict interior sites of the triangle, with the indexing of the dual Laplacian. -/
abbrev Site (n : ℕ) := {p : Fin n × Fin n //
  0 < p.1.val ∧ 0 < p.2.val ∧ p.1.val + p.2.val < n}

/-- Integer coordinates of an interior site. -/
def coord {n : ℕ} (p : Site n) : ℤ × ℤ := (p.val.1.val, p.val.2.val)

private theorem coord_injective {n : ℕ} : Function.Injective (@coord n) := by
  intro p q h
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext
  · have h₁ := congrArg Prod.fst h
    change (p.val.1.val : ℤ) = q.val.1.val at h₁
    exact_mod_cast h₁
  · have h₂ := congrArg Prod.snd h
    change (p.val.2.val : ℤ) = q.val.2.val at h₂
    exact_mod_cast h₂

/-- Strict interior inequalities in integer coordinates. -/
def Interior (n : ℕ) (p : ℤ × ℤ) : Prop := 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < n

theorem coord_interior {n : ℕ} (p : Site n) : Interior n (coord p) := by
  have ⟨hx, hy, hsum⟩ := p.property
  unfold Interior coord
  push_cast
  exact_mod_cast And.intro hx (And.intro hy hsum)

private def siteOf {n : ℕ} (p : ℤ × ℤ) (hp : Interior n p) : Site n := by
  rcases hp with ⟨hx, hy, hsum⟩
  refine ⟨(⟨p.1.toNat, by omega⟩, ⟨p.2.toNat, by omega⟩), ?_, ?_, ?_⟩ <;> dsimp <;> omega

private theorem coord_siteOf {n : ℕ} (p : ℤ × ℤ) (hp : Interior n p) :
    coord (siteOf p hp) = p := by
  have ⟨hx, hy, _⟩ := hp
  apply Prod.ext <;> change (Int.toNat _ : ℤ) = _ <;> omega

/-- The finite Laplacian with a fixed diagonal of six and Dirichlet boundary. -/
def dirichletMatrix (R : Type*) [Ring R] (n : ℕ) : Matrix (Site n) (Site n) R := fun p q =>
  let a := (p.val.1.val : ℤ) - q.val.1.val
  let b := (p.val.2.val : ℤ) - q.val.2.val
  if p = q then 6 else if a ^ 2 + a * b + b ^ 2 = 1 then -1 else 0

theorem dirichletMatrix_cast (n : ℕ) :
    (dirichletMatrix ℤ n).map (Int.castRingHom ℂ) = dirichletMatrix ℂ n := by
  ext p q
  simp only [Matrix.map_apply, dirichletMatrix]
  split_ifs <;> norm_num

private def step : Fin 6 → ℤ × ℤ := ![(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)]

private def stepPoint (p : ℤ × ℤ) (k : Fin 6) : ℤ × ℤ :=
  (p.1 + (step k).1, p.2 + (step k).2)

private theorem norm_bounds {a b : ℤ} (h : a ^ 2 + a * b + b ^ 2 = 1) :
    (-1 ≤ a ∧ a ≤ 1) ∧ (-1 ≤ b ∧ b ≤ 1) := by
  have ha : a ^ 2 ≤ (1 : ℤ) ^ 2 := by nlinarith [sq_nonneg (a + 2 * b)]
  have hb : b ^ 2 ≤ (1 : ℤ) ^ 2 := by nlinarith [sq_nonneg (2 * a + b)]
  exact ⟨abs_le.mp (by simpa using sq_le_sq.mp ha), abs_le.mp (by simpa using sq_le_sq.mp hb)⟩

private theorem entry_steps (a b : ℤ) :
    (if a = 0 ∧ b = 0 then 6 else if a ^ 2 + a * b + b ^ 2 = 1 then -1 else 0 : ℂ) =
      (if a = 0 ∧ b = 0 then 6 else 0) - ∑ k : Fin 6, if (a, b) = step k then 1 else 0 := by
  rw [Fin.sum_univ_six]
  by_cases ha : -1 ≤ a ∧ a ≤ 1
  · by_cases hb : -1 ≤ b ∧ b ≤ 1
    · obtain ⟨hal, hau⟩ := ha
      obtain ⟨hbl, hbu⟩ := hb
      interval_cases a <;> interval_cases b <;> simp [step]
    · have hnorm : a ^ 2 + a * b + b ^ 2 ≠ 1 := fun h => hb (norm_bounds h).2
      have hb' : b ≠ -1 ∧ b ≠ 0 ∧ b ≠ 1 := by omega
      simp [step, hnorm, hb'.1, hb'.2.1, hb'.2.2]
  · have hnorm : a ^ 2 + a * b + b ^ 2 ≠ 1 := fun h => ha (norm_bounds h).1
    have ha' : a ≠ -1 ∧ a ≠ 0 ∧ a ≠ 1 := by omega
    simp [step, hnorm, ha'.1, ha'.2.1, ha'.2.2]

private theorem dirichletMatrix_apply_steps {n : ℕ} (p q : Site n) :
    dirichletMatrix ℂ n p q =
      (if p = q then 6 else 0) - ∑ k : Fin 6, if coord q = stepPoint (coord p) k then 1 else 0 := by
  let a := (coord q).1 - (coord p).1
  let b := (coord q).2 - (coord p).2
  have hdiag : p = q ↔ a = 0 ∧ b = 0 := by
    rw [← coord_injective.eq_iff, Prod.ext_iff]
    dsimp [a, b]
    omega
  have hstep (k : Fin 6) : coord q = stepPoint (coord p) k ↔ (a, b) = step k := by
    simp only [Prod.ext_iff, stepPoint]
    dsimp [a, b]
    omega
  have hnorm : ((coord p).1 - (coord q).1)^2 + ((coord p).1 - (coord q).1) *
      ((coord p).2 - (coord q).2) + ((coord p).2 - (coord q).2)^2 = a^2 + a * b + b^2 := by
    dsimp [a, b]
    ring
  change (if p = q then 6 else if _ = 1 then -1 else 0) = _
  unfold coord at hnorm
  rw [hnorm]
  simpa only [hdiag, hstep] using entry_steps a b

/-- Extend a function on the interior by zero to every other lattice point. -/
def zeroExtend {n : ℕ} (f : Site n → ℂ) (p : ℤ × ℤ) : ℂ :=
  haveI : Decidable (Interior n p) := by unfold Interior; infer_instance
  if hp : Interior n p then f (siteOf p hp) else 0

private theorem sum_site_at {n : ℕ} (f : Site n → ℂ) (z : ℤ × ℤ) :
    (∑ p : Site n, (if coord p = z then (1 : ℂ) else 0) * f p) = zeroExtend f z := by
  classical
  by_cases hz : Interior n z
  · rw [zeroExtend, dif_pos hz]
    rw [Finset.sum_eq_single (siteOf z hz)]
    · simp [coord_siteOf]
    · intro q _ hq
      have h : coord q ≠ z := fun he => hq (coord_injective (he.trans (coord_siteOf z hz).symm))
      simp [h]
    · simp
  · rw [zeroExtend, dif_neg hz]
    apply Finset.sum_eq_zero
    intro q _
    have h : coord q ≠ z := fun he => hz (he ▸ coord_interior q)
    simp [h]

theorem dirichletMatrix_mulVec_eq_stencil {n : ℕ} (f : Site n → ℂ) (p : Site n) :
    (dirichletMatrix ℂ n).mulVec f p =
      stencil (fun x y => zeroExtend f (x, y)) (coord p).1 (coord p).2 := by
  unfold Matrix.mulVec dotProduct
  simp only [dirichletMatrix_apply_steps, sub_mul, Finset.sum_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp only [sum_site_at]
  have hdiag : (∑ q : Site n, (if p = q then (6 : ℂ) else 0) * f q) = 6 * f p := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hq
      simp [Ne.symm hq]
    · simp
  rw [hdiag, Fin.sum_univ_six]
  have hp : zeroExtend f (coord p) = f p := by
    rw [zeroExtend, dif_pos (coord_interior p), coord_injective (coord_siteOf _ _)]
  unfold stencil
  simp [stepPoint, step, hp, sub_eq_add_neg]

/-- The restriction of a mode to the strict interior of the triangle. -/
def interiorMode (n : ℕ) (a b c : ℂ) (p : Site n) : ℂ :=
  mode a b c (coord p).1 (coord p).2

private theorem zeroExtend_interiorMode {n : ℕ} {a b c : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ^ n = b ^ n) (hbc : b ^ n = c ^ n)
    (p : ℤ × ℤ) (hx : 0 ≤ p.1) (hy : 0 ≤ p.2) (hs : p.1 + p.2 ≤ n) :
    zeroExtend (interiorMode n a b c) p = mode a b c p.1 p.2 := by
  by_cases hp : Interior n p
  · rw [zeroExtend, dif_pos hp, interiorMode, coord_siteOf]
  · rw [zeroExtend, dif_neg hp]
    have h : p.1 = 0 ∨ p.2 = 0 ∨ p.1 + p.2 = n := by unfold Interior at hp; omega
    rcases h with h | h | h
    · rw [h, mode_zero_left]
    · rw [h, mode_zero_right]
    · rw [mode_zero_sum ha hb hc hab hbc h]

/-- The restricted mode satisfies the eigenvalue equation for the finite Dirichlet matrix. -/
theorem dirichletMatrix_mulVec_interiorMode {n : ℕ} {a b c : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hprod : a * b * c = 1)
    (hab : a ^ n = b ^ n) (hbc : b ^ n = c ^ n) :
    (dirichletMatrix ℂ n).mulVec (interiorMode n a b c) = eigenvalue a b c • interiorMode n a b c := by
  funext p
  rw [dirichletMatrix_mulVec_eq_stencil]
  have ⟨hx, hy, hs⟩ := coord_interior p
  simp only [stencil, interiorMode, Pi.smul_apply, smul_eq_mul]
  repeat rw [zeroExtend_interiorMode ha hb hc hab hbc _ (by dsimp; omega)
    (by dsimp; omega) (by dsimp; omega)]
  exact stencil_mode ha hb hc hprod _ _

/-- Distinct roots give a genuine, nonzero eigenvector on every nonempty triangle. -/
theorem interiorMode_ne_zero {n : ℕ} (hn : 2 < n) {a b c : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hprod : a * b * c = 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : interiorMode n a b c ≠ 0 := by
  let p : Site n := siteOf (1, 1) (by unfold Interior; dsimp; omega)
  intro hzero
  have h := congrFun hzero p
  have hp : coord p = (1, 1) := coord_siteOf _ _
  rw [interiorMode, hp, mode_one_one ha hb hc hprod, Pi.zero_apply] at h
  exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac))
    (sub_ne_zero.mpr hbc)) h

/-- Reflection across the median exchanging the two coordinate axes. -/
def reflectSite {n : ℕ} (p : Site n) : Site n :=
  ⟨p.val.swap, p.property.2.1, p.property.1, by simpa [Nat.add_comm] using p.property.2.2⟩

/-- Reflection of a restricted mode acts by inversion and reversal of the roots. -/
theorem interiorMode_reflect {n : ℕ} (a b c : ℂ) (p : Site n) :
    interiorMode n a b c (reflectSite p) = interiorMode n c⁻¹ b⁻¹ a⁻¹ p := by
  change mode a b c (coord p).2 (coord p).1 = mode c⁻¹ b⁻¹ a⁻¹ (coord p).1 (coord p).2
  rw [mode_swap, mode_reverse, neg_neg]

theorem eigenvalue_reverse_inv (a b c : ℂ) : eigenvalue c⁻¹ b⁻¹ a⁻¹ = eigenvalue a b c := by
  simp only [eigenvalue, inv_inv]
  ring

/-- Distinct roots with a common `n`th power give an eigenvector of the Dirichlet matrix. -/
theorem dirichletMatrix_hasEigenvector_interiorMode {n : ℕ} (hn : 2 < n) {a b c : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hprod : a * b * c = 1)
    (hab : a ^ n = b ^ n) (hbc : b ^ n = c ^ n)
    (hab' : a ≠ b) (hac' : a ≠ c) (hbc' : b ≠ c) :
    Module.End.HasEigenvector (dirichletMatrix ℂ n).mulVecLin
      (eigenvalue a b c) (interiorMode n a b c) := by
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, interiorMode_ne_zero hn ha hb hc hprod hab' hac' hbc'⟩
  exact dirichletMatrix_mulVec_interiorMode ha hb hc hprod hab hbc

/-- The root triple attached to the positive labels `u, v` for a primitive `3n`th root. -/
def labelRoots (ζ : ℂ) (u v : ℤ) : ℂ × ℂ × ℂ :=
  (ζ ^ (2 * u + v), ζ ^ (v - u), ζ ^ (-u - 2 * v))

private theorem primitive_zpow_eq_iff {ζ : ℂ} {m : ℕ} (hζ : IsPrimitiveRoot ζ m)
    (hζ₀ : ζ ≠ 0) (i j : ℤ) : ζ ^ i = ζ ^ j ↔ (m : ℤ) ∣ i - j := by
  rw [← hζ.zpow_eq_one_iff_dvd, zpow_sub₀ hζ₀, div_eq_iff (zpow_ne_zero _ hζ₀), one_mul]

/-- The labeled roots are distinct and nonzero, have product one, and have equal `n`th powers. -/
theorem labelRoots_properties {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (3 * n))
    {u v : ℤ} (hu : 0 < u) (hv : 0 < v) (huv : u + v < n) :
    let (a, b, c) := labelRoots ζ u v
    a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a * b * c = 1 ∧ a ^ n = b ^ n ∧ b ^ n = c ^ n ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have hζ₀ := hζ.ne_zero (by omega)
  let A := 2 * u + v
  let B := v - u
  let C := -u - 2 * v
  change ζ ^ A ≠ 0 ∧ ζ ^ B ≠ 0 ∧ ζ ^ C ≠ 0 ∧ ζ ^ A * ζ ^ B * ζ ^ C = 1 ∧
    (ζ ^ A) ^ n = (ζ ^ B) ^ n ∧ (ζ ^ B) ^ n = (ζ ^ C) ^ n ∧
    ζ ^ A ≠ ζ ^ B ∧ ζ ^ A ≠ ζ ^ C ∧ ζ ^ B ≠ ζ ^ C
  have hsum : A + B + C = 0 := by dsimp [A, B, C]; omega
  have hprod : ζ ^ A * ζ ^ B * ζ ^ C = 1 := by
    rw [← zpow_add₀ hζ₀, ← zpow_add₀ hζ₀, hsum, zpow_zero]
  have pow_eq (i j k : ℤ) (hk : i - j = 3 * k) : (ζ ^ i) ^ n = (ζ ^ j) ^ n := by
    rw [← zpow_natCast (ζ ^ i) n, ← zpow_natCast (ζ ^ j) n, ← zpow_mul, ← zpow_mul,
      primitive_zpow_eq_iff hζ hζ₀]
    use k
    push_cast
    linear_combination (n : ℤ) * hk
  have pow_ne (i j : ℤ) (hpos : 0 < i - j) (hlt : i - j < (↑(3 * n) : ℤ)) : ζ ^ i ≠ ζ ^ j := by
    intro h
    exact (not_lt_of_ge (Int.le_of_dvd hpos ((primitive_zpow_eq_iff hζ hζ₀ i j).mp h))) hlt
  refine ⟨zpow_ne_zero _ hζ₀, zpow_ne_zero _ hζ₀, zpow_ne_zero _ hζ₀, hprod,
    pow_eq A B u (by dsimp [A, B]; omega), pow_eq B C v (by dsimp [B, C]; omega),
    pow_ne A B ?_ ?_, pow_ne A C ?_ ?_, pow_ne B C ?_ ?_⟩ <;>
    dsimp [A, B, C] <;> omega

/-- The restricted alternating mode for the labels `u, v`. -/
def labeledMode (n : ℕ) (ζ : ℂ) (u v : ℤ) : Site n → ℂ :=
  let (a, b, c) := labelRoots ζ u v
  interiorMode n a b c

/-- The six-step eigenvalue for the labels `u, v`. -/
def labeledEigenvalue (ζ : ℂ) (u v : ℤ) : ℂ :=
  let (a, b, c) := labelRoots ζ u v
  eigenvalue a b c

theorem dirichletMatrix_hasEigenvector_labeledMode {n : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (3 * n)) {u v : ℤ} (hu : 0 < u) (hv : 0 < v) (huv : u + v < n) :
    Module.End.HasEigenvector (dirichletMatrix ℂ n).mulVecLin
      (labeledEigenvalue ζ u v) (labeledMode n ζ u v) := by
  obtain ⟨ha, hb, hc, hprod, hab, hbc, hab', hac', hbc'⟩ := labelRoots_properties hζ hu hv huv
  exact dirichletMatrix_hasEigenvector_interiorMode (by omega) ha hb hc hprod hab hbc hab' hac' hbc'

theorem labelRoots_swap (ζ : ℂ) (u v : ℤ) :
    labelRoots ζ v u = ((labelRoots ζ u v).2.2⁻¹, (labelRoots ζ u v).2.1⁻¹, (labelRoots ζ u v).1⁻¹) := by
  simp only [labelRoots, ← zpow_neg, Prod.mk.injEq]
  exact ⟨congrArg (ζ ^ ·) (by omega), congrArg (ζ ^ ·) (by omega), congrArg (ζ ^ ·) (by omega)⟩

/-- Reflection interchanges the spectral labels. -/
theorem labeledMode_reflect {n : ℕ} (ζ : ℂ) (u v : ℤ) (p : Site n) :
    labeledMode n ζ u v (reflectSite p) = labeledMode n ζ v u p := by
  unfold labeledMode
  rw [labelRoots_swap ζ u v]
  exact interiorMode_reflect _ _ _ p

theorem labeledEigenvalue_swap (ζ : ℂ) (u v : ℤ) :
    labeledEigenvalue ζ v u = labeledEigenvalue ζ u v := by
  unfold labeledEigenvalue
  rw [labelRoots_swap ζ u v]
  exact eigenvalue_reverse_inv _ _ _

/-- The diagonal eigenvalue equals the factor used in the fixed-mode product. -/
theorem labeledEigenvalue_diag {ζ : ℂ} (hζ : ζ ≠ 0) (j : ℤ) :
    labeledEigenvalue ζ j j = 2 * (1 - (ζ ^ (3 : ℕ)) ^ j) * (1 - (ζ ^ (3 : ℕ)) ^ (-j)) := by
  have hA : 2 * j + j = (3 : ℤ) * j := by omega
  have hC : -j - 2 * j = (3 : ℤ) * -j := by omega
  simp only [labeledEigenvalue, labelRoots, hA, hC, sub_self, zpow_mul, zpow_ofNat,
    eigenvalue, ← zpow_neg, neg_neg]
  have hprod : (ζ ^ (3 : ℕ)) ^ j * (ζ ^ (3 : ℕ)) ^ (-j) = 1 := by
    rw [← zpow_add₀ (pow_ne_zero _ hζ), add_neg_cancel, zpow_zero]
  linear_combination -2 * hprod

end

end OMA.TriangleMode
end

section
namespace OMA.TriangleMode

private theorem character_reflect_left {a b c : ℂ} (ha : a ≠ 0) (hc : c ≠ 0)
    (habc : a * b * c = 1) (x y : ℤ) :
    character a c (-x) (x + y) = character b c x y := by
  have h : a⁻¹ * c⁻¹ = b := by
    symm
    rw [← mul_inv, ← one_div, eq_div_iff (mul_ne_zero ha hc)]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using habc
  simp only [character, neg_add, zpow_add₀ hc, zpow_neg, ← inv_zpow]
  rw [← mul_assoc, ← mul_zpow, h]

private theorem character_reflect_right {a b c : ℂ} (ha : a ≠ 0)
    (habc : a * b * c = 1) (x y : ℤ) :
    character a c (x + y) (-y) = character a b x y := by
  have h : a * c = b⁻¹ := by
    have hb : b ≠ 0 := by intro hb; simp [hb] at habc
    rw [← one_div, eq_div_iff hb]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using habc
  simp only [character, neg_neg, zpow_add₀ ha]
  rw [mul_assoc, ← mul_zpow, h, inv_zpow, zpow_neg]

private theorem character_reflect_sum {n : ℕ} {a c : ℂ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hac : a ^ n = c ^ n) (x y : ℤ) :
    character a c (n - y) (n - x) = character c a x y := by
  simp only [character, sub_eq_add_neg, neg_add, neg_neg, zpow_add₀ ha, zpow_add₀ hc,
    zpow_neg, zpow_natCast]
  rw [hac]
  calc
    _ = (c ^ n * (c ^ n)⁻¹) * (c ^ x * (a ^ y)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ hc), one_mul]

private theorem mode_reflect_left {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (habc : a * b * c = 1) (x y : ℤ) : mode a b c (-x) (x + y) = -mode a b c x y := by
  have perm (p q r : ℂ) (h : p * q * r = a * b * c) := h.trans habc
  simp only [mode, Pi.add_apply, Pi.sub_apply, character_reflect_left ha hc habc,
    character_reflect_left hb ha (perm b c a (by ring)),
    character_reflect_left hc hb (perm c a b (by ring)),
    character_reflect_left ha hb (perm a c b (by ring)),
    character_reflect_left hb hc (perm b a c (by ring)),
    character_reflect_left hc ha (perm c b a (by ring))]
  ring

private theorem mode_reflect_right {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (habc : a * b * c = 1) (x y : ℤ) : mode a b c (x + y) (-y) = -mode a b c x y := by
  have perm (p q r : ℂ) (h : p * q * r = a * b * c) := h.trans habc
  simp only [mode, Pi.add_apply, Pi.sub_apply, character_reflect_right ha habc,
    character_reflect_right hb (perm b c a (by ring)),
    character_reflect_right hc (perm c a b (by ring)),
    character_reflect_right ha (perm a c b (by ring)),
    character_reflect_right hb (perm b a c (by ring)),
    character_reflect_right hc (perm c b a (by ring))]
  ring

private theorem mode_reflect_sum {n : ℕ} {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ^ n = b ^ n) (hbc : b ^ n = c ^ n) (x y : ℤ) :
    mode a b c (n - y) (n - x) = -mode a b c x y := by
  simp only [mode, Pi.add_apply, Pi.sub_apply, character_reflect_sum ha hc (hab.trans hbc),
    character_reflect_sum hb ha hab.symm, character_reflect_sum hc hb hbc.symm,
    character_reflect_sum ha hb hab, character_reflect_sum hb hc hbc,
    character_reflect_sum hc ha (hab.trans hbc).symm]
  ring

private def energy (n x y : ℤ) : ℕ := (x ^ 2 + y ^ 2 + (n - x - y) ^ 2).toNat

private theorem energy_decreases {n x y x' y' t : ℤ} (hn : 0 < n) (ht : t < 0)
    (h : x' ^ 2 + y' ^ 2 + (n - x' - y') ^ 2 = x ^ 2 + y ^ 2 + (n - x - y) ^ 2 + 2 * (n * t)) :
    energy n x' y' < energy n x y := by
  have hneg := mul_neg_of_pos_of_neg hn ht
  have hnonneg : 0 ≤ x' ^ 2 + y' ^ 2 + (n - x' - y') ^ 2 := by positivity
  unfold energy
  omega

/-- A function that is odd across the three walls is determined by its strict interior values. -/
theorem eq_zero_of_reflects_and_interior {n : ℕ} (hn : 0 < n) (f : ℤ → ℤ → ℂ)
    (hleft : ∀ x y, f (-x) (x + y) = -f x y)
    (hright : ∀ x y, f (x + y) (-y) = -f x y)
    (hsum : ∀ x y, f (n - y) (n - x) = -f x y)
    (hinterior : ∀ p : Site n, f (coord p).1 (coord p).2 = 0) : ∀ x y, f x y = 0 := by
  have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
  have h (m : ℕ) : ∀ x y : ℤ, energy n x y = m → f x y = 0 := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro x y hm
      by_cases hx : x < 0
      · have hlt := energy_decreases (x := x) (y := y) (x' := -x) (y' := x + y) hn' hx (by ring)
        rw [hm] at hlt
        have hz := ih _ hlt (-x) (x + y) rfl
        simpa [hleft] using hz
      by_cases hy : y < 0
      · have hlt := energy_decreases (x := x) (y := y) (x' := x + y) (y' := -y) hn' hy (by ring)
        rw [hm] at hlt
        have hz := ih _ hlt (x + y) (-y) rfl
        simpa [hright] using hz
      by_cases hs : (n : ℤ) - x - y < 0
      · have hlt := energy_decreases (x := x) (y := y) (x' := (n : ℤ) - y) (y' := (n : ℤ) - x)
          hn' hs (by ring)
        rw [hm] at hlt
        have hz := ih _ hlt ((n : ℤ) - y) ((n : ℤ) - x) rfl
        simpa [hsum] using hz
      by_cases hxs : x = 0
      · subst x
        have hwall : f 0 y = -f 0 y := by simpa using hleft 0 y
        linear_combination (1 / 2 : ℂ) * hwall
      by_cases hys : y = 0
      · subst y
        have hwall : f x 0 = -f x 0 := by simpa using hright x 0
        linear_combination (1 / 2 : ℂ) * hwall
      by_cases hss : x + y = (n : ℤ)
      · have hwall := hsum x y
        rw [show (n : ℤ) - y = x by omega, show (n : ℤ) - x = y by omega] at hwall
        linear_combination (1 / 2 : ℂ) * hwall
      let p : Site n := ⟨(⟨x.toNat, by omega⟩, ⟨y.toNat, by omega⟩), by dsimp; omega,
        by dsimp; omega, by dsimp; omega⟩
      have hxp : (coord p).1 = x := by change (x.toNat : ℤ) = x; omega
      have hyp : (coord p).2 = y := by change (y.toNat : ℤ) = y; omega
      simpa only [hxp, hyp] using hinterior p
  exact fun x y => h (energy n x y) x y rfl

/-- The labeled alternating mode on the integer lattice before interior restriction. -/
noncomputable def latticeMode (ζ : ℂ) {n : ℕ} (p : Site n) (x y : ℤ) : ℂ :=
  let (a, b, c) := labelRoots ζ (coord p).1 (coord p).2
  mode a b c x y

/-- A labeled mode inherits oddness across all three sides of the triangle. -/
theorem latticeMode_reflects {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (3 * n)) (p : Site n) :
    (∀ x y, latticeMode ζ p (-x) (x + y) = -latticeMode ζ p x y) ∧
    (∀ x y, latticeMode ζ p (x + y) (-y) = -latticeMode ζ p x y) ∧
    (∀ x y, latticeMode ζ p (n - y) (n - x) = -latticeMode ζ p x y) := by
  obtain ⟨hx, hy, hs⟩ := coord_interior p
  obtain ⟨ha, hb, hc, habc, hab, hbc, _, _, _⟩ := labelRoots_properties hζ hx hy hs
  exact ⟨mode_reflect_left ha hb hc habc, mode_reflect_right ha hb hc habc,
    mode_reflect_sum ha hb hc hab hbc⟩

end OMA.TriangleMode
end

section
namespace OMA.TriangleMode

open scoped BigOperators
noncomputable section

/-- The three decreasing integer exponents of a positive label. -/
def exponent {n : ℕ} (p : Site n) : Fin 3 → ℤ :=
  let (u, v) := coord p
  ![2 * u + v, v - u, -u - 2 * v]

private theorem exponent_strictAnti {n : ℕ} (p : Site n) : StrictAnti (exponent p) := by
  have ⟨hu, hv, _⟩ := coord_interior p
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [exponent] at * <;> omega

private theorem exponent_sum {n : ℕ} (p : Site n) : ∑ i, exponent p i = 0 := by
  rw [Fin.sum_univ_three]
  simp [exponent]
  ring

private theorem exponent_width {n : ℕ} (p : Site n) (i j : Fin 3) :
    exponent p i - exponent p j < (3 : ℤ) * n := by
  have ⟨hu, hv, huv⟩ := coord_interior p
  fin_cases i <;> fin_cases j <;> simp [exponent] <;> omega

private theorem equal_exponents {m : ℤ} (hm : 0 < m) (a b : Fin 3 → ℤ)
    (ha : ∀ i j, a i - a j < m) (hb : ∀ i j, b i - b j < m)
    (has : ∑ i, a i = 0) (hbs : ∑ i, b i = 0) (hmod : ∀ i, m ∣ a i - b i) : a = b := by
  choose k hk using hmod
  have hsum : k 0 + k 1 + k 2 = 0 := by
    rw [Fin.sum_univ_three] at has hbs
    have hmul : m * (k 0 + k 1 + k 2) = 0 := by
      linear_combination has - hbs - hk 0 - hk 1 - hk 2
    exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hm)
  have hdiff (i j) : k i ≤ k j + 1 := by
    by_contra! h
    have hl : m * (k j + 2) ≤ m * k i :=
      mul_le_mul_of_nonneg_left (by omega) hm.le
    linarith [ha i j, hb j i, hk i, hk j, show m * (k j + 2) = m * k j + 2 * m by ring]
  have hz : k 0 = 0 ∧ k 1 = 0 ∧ k 2 = 0 := by
    have h01 := hdiff 0 1
    have h02 := hdiff 0 2
    have h10 := hdiff 1 0
    have h12 := hdiff 1 2
    have h20 := hdiff 2 0
    have h21 := hdiff 2 1
    omega
  funext i
  have hki : k i = 0 := by
    fin_cases i
    · exact hz.1
    · exact hz.2.1
    · exact hz.2.2
  exact sub_eq_zero.mp (by simpa [hki] using hk i)

/-- The six permutations, with the even permutations first. -/
def modePerm : Fin 6 → Equiv.Perm (Fin 3) :=
  ![Equiv.refl _, (Equiv.swap 0 1).trans (Equiv.swap 0 2), (Equiv.swap 0 2).trans (Equiv.swap 0 1),
    Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 0 2]

private theorem modePerm_injective : Function.Injective modePerm := by decide

/-- The roots of a label, in a chosen permutation. -/
def permRoot (ζ : ℂ) {n : ℕ} (p : Site n) (k : Fin 6) (i : Fin 3) : ℂ :=
  ζ ^ exponent p (modePerm k i)

private theorem permRoot_ne_zero {ζ : ℂ} (hζ : ζ ≠ 0) {n : ℕ} (p : Site n) (k : Fin 6) (i : Fin 3) :
    permRoot ζ p k i ≠ 0 := zpow_ne_zero _ hζ

private theorem perm_exponent_sum {n : ℕ} (p : Site n) (k : Fin 6) :
    (∑ i, exponent p (modePerm k i)) = 0 := (Equiv.sum_comp (modePerm k) _).trans (exponent_sum p)

private theorem permRoot_prod {ζ : ℂ} (hζ : ζ ≠ 0) {n : ℕ} (p : Site n) (k : Fin 6) :
    permRoot ζ p k 0 * permRoot ζ p k 1 * permRoot ζ p k 2 = 1 := by
  have h := perm_exponent_sum p k
  rw [Fin.sum_univ_three] at h
  simp only [permRoot, ← zpow_add₀ hζ, h, zpow_zero]

private theorem site_eq_of_exponent_eq {n : ℕ} {p q : Site n} (h : exponent p = exponent q) : p = q := by
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  simp [exponent] at h₀ h₁
  have hx : (coord p).1 = (coord q).1 := by omega
  have hy : (coord p).2 = (coord q).2 := by omega
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext
  · change (p.val.1.val : ℤ) = q.val.1.val at hx
    exact_mod_cast hx
  · change (p.val.2.val : ℤ) = q.val.2.val at hy
    exact_mod_cast hy

/-- Two distinct labels have disjoint character orbits. Within one orbit the six
ordered first and third root pairs are distinct. -/
theorem permRoot_pair_injective {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (3 * n)) :
    Function.Injective (fun i : Site n × Fin 6 => (permRoot ζ i.1 i.2 0, permRoot ζ i.1 i.2 2)) := by
  rintro ⟨p, k⟩ ⟨q, l⟩ h
  obtain ⟨h₀, h₂⟩ := Prod.ext_iff.mp h
  change permRoot ζ p k 0 = permRoot ζ q l 0 at h₀
  change permRoot ζ p k 2 = permRoot ζ q l 2 at h₂
  have ⟨hu, hv, hs⟩ := coord_interior p
  have hn : 0 < n := by omega
  have hm : 0 < (3 : ℤ) * n := by omega
  have hζ₀ := hζ.ne_zero (by omega)
  have hpk := permRoot_prod hζ₀ p k
  have hql := permRoot_prod hζ₀ q l
  have h₁ : permRoot ζ p k 1 = permRoot ζ q l 1 := by
    rw [h₀, h₂, ← hql] at hpk
    have h' := mul_right_cancel₀ (permRoot_ne_zero hζ₀ q l 2) hpk
    exact mul_left_cancel₀ (permRoot_ne_zero hζ₀ q l 0) h'
  have hroots (i : Fin 3) : permRoot ζ p k i = permRoot ζ q l i := by
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  have hmod (i : Fin 3) : (3 : ℤ) * n ∣ exponent p (modePerm k i) - exponent q (modePerm l i) := by
    have he := hroots i
    unfold permRoot at he
    have hpow : ζ ^ (exponent p (modePerm k i) - exponent q (modePerm l i)) = 1 := by
      rw [zpow_sub₀ hζ₀, he, div_self (zpow_ne_zero _ hζ₀)]
    have hd := (hζ.zpow_eq_one_iff_dvd _).mp hpow
    exact_mod_cast hd
  have he := equal_exponents hm (fun i => exponent p (modePerm k i)) (fun i => exponent q (modePerm l i))
    (fun _ _ => exponent_width p _ _) (fun _ _ => exponent_width q _ _)
    (perm_exponent_sum p k) (perm_exponent_sum q l) hmod
  let e := (modePerm k).symm.trans (modePerm l)
  have he' (i : Fin 3) : exponent p i = exponent q (e i) := by
    simpa [e] using congrFun he ((modePerm k).symm i)
  have hmono : StrictMono e := by
    intro i j hij
    by_contra! hc
    have hp := exponent_strictAnti p hij
    have hq := (exponent_strictAnti q).antitone hc
    rw [← he' i, ← he' j] at hq
    omega
  have hmono' : StrictMono e.symm := by
    intro i j hij
    by_contra! hc
    have hec := hmono.monotone hc
    simp at hec
    omega
  have heid (i : Fin 3) : e i = i := by
    have hle := hmono'.id_le (e i)
    simpa using le_antisymm (by simpa using hle : e i ≤ i) (hmono.id_le i)
  have hpq : p = q := site_eq_of_exponent_eq (funext fun i => by simpa only [heid] using he' i)
  have hkl : k = l := by
    apply modePerm_injective
    apply Equiv.ext
    intro i
    have h := heid (modePerm k i)
    simpa [e] using h.symm
  exact Prod.ext hpq hkl

/-- The permuted monomial as a multiplicative character of the additive integer lattice. -/
def characterHom {n : ℕ} {ζ : ℂ} (hζ : ζ ≠ 0) (i : Site n × Fin 6) :
    Multiplicative (ℤ × ℤ) →* ℂ where
  toFun p := character (permRoot ζ i.1 i.2 0) (permRoot ζ i.1 i.2 2) p.toAdd.1 p.toAdd.2
  map_one' := by simp [character]
  map_mul' p q := by
    change character _ _ (p.toAdd.1 + q.toAdd.1) (p.toAdd.2 + q.toAdd.2) = _
    simp only [character, neg_add, zpow_add₀ (permRoot_ne_zero hζ _ _ _)]
    ring

theorem characterHom_injective {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (3 * n))
    (hζ₀ : ζ ≠ 0) : Function.Injective (characterHom hζ₀ (n := n)) := by
  intro i j h
  apply permRoot_pair_injective hζ
  apply Prod.ext
  · have he := congrArg (fun f : Multiplicative (ℤ × ℤ) →* ℂ => f (.ofAdd (1, 0))) h
    simpa [characterHom, character] using he
  · have he := congrArg (fun f : Multiplicative (ℤ × ℤ) →* ℂ => f (.ofAdd (0, -1))) h
    simpa [characterHom, character] using he

end

end OMA.TriangleMode
end

section
namespace OMA.TriangleMode

open scoped BigOperators
noncomputable section

/-- The positive labels have the same indexing type as the interior sites. -/
def siteMode {n : ℕ} (ζ : ℂ) (p : Site n) : Site n → ℂ :=
  labeledMode n ζ (coord p).1 (coord p).2

/-- The eigenvalue associated to an interior label. -/
def siteEigenvalue {n : ℕ} (ζ : ℂ) (p : Site n) : ℂ :=
  labeledEigenvalue ζ (coord p).1 (coord p).2

private def permutationSign (k : Fin 6) : ℂ := if k.val < 3 then 1 else -1

private theorem latticeMode_eq_sum {n : ℕ} {ζ : ℂ} (hζ₀ : ζ ≠ 0) (p : Site n) (x y : ℤ) :
    latticeMode ζ p x y = ∑ k : Fin 6, permutationSign k * characterHom hζ₀ (p, k) (.ofAdd (x, y)) := by
  rw [Fin.sum_univ_six]
  simp [latticeMode, labelRoots, permutationSign, characterHom, permRoot, exponent, modePerm,
    mode, Equiv.swap_apply_def]
  ring

/-- All positive-label modes are linearly independent after restriction to the triangle. -/
theorem linearIndependent_siteMode {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (3 * n)) :
    LinearIndependent ℂ (siteMode (n := n) ζ) := by
  apply Fintype.linearIndependent_iff.mpr
  intro w hw p
  have ⟨hp₁, hp₂, hp₃⟩ := coord_interior p
  have hn : 0 < n := by omega
  have hζ₀ := hζ.ne_zero (by omega)
  let f (x y : ℤ) := ∑ i : Site n, w i * latticeMode ζ i x y
  have h₁ (x y : ℤ) : f (-x) (x + y) = -f x y := by
    simp only [f, fun i : Site n => (latticeMode_reflects hζ i).1 x y, mul_neg, Finset.sum_neg_distrib]
  have h₂ (x y : ℤ) : f (x + y) (-y) = -f x y := by
    simp only [f, fun i : Site n => (latticeMode_reflects hζ i).2.1 x y, mul_neg, Finset.sum_neg_distrib]
  have h₃ (x y : ℤ) : f (n - y) (n - x) = -f x y := by
    simp only [f, fun i : Site n => (latticeMode_reflects hζ i).2.2 x y, mul_neg, Finset.sum_neg_distrib]
  have hsite (q : Site n) : f (coord q).1 (coord q).2 = 0 := by
    have h := congrFun hw q
    change (∑ i : Site n, w i * siteMode ζ i q) = 0
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h
  have hlattice := eq_zero_of_reflects_and_interior hn f h₁ h₂ h₃ hsite
  have hind : LinearIndependent ℂ (fun i : Site n × Fin 6 => ⇑(characterHom hζ₀ i)) :=
    (linearIndependent_monoidHom (Multiplicative (ℤ × ℤ)) ℂ).comp _ (characterHom_injective hζ hζ₀)
  have hc : ∑ i : Site n × Fin 6, (w i.1 * permutationSign i.2) • ⇑(characterHom hζ₀ i) = 0 := by
    funext z
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_assoc, ← Finset.mul_sum]
    have hcoord : Multiplicative.ofAdd (z.toAdd.1, z.toAdd.2) = z :=
      congrArg Multiplicative.ofAdd (Prod.mk.eta (p := z.toAdd))
    simpa only [f, latticeMode_eq_sum hζ₀, hcoord] using hlattice z.toAdd.1 z.toAdd.2
  have hz := Fintype.linearIndependent_iff.mp hind _ hc (p, 0)
  simpa [permutationSign] using hz

/-- A basis of triangular Dirichlet eigenvectors indexed by the positive labels. -/
def modeBasis {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (3 * n)) :
    Module.Basis (Site n) ℂ (Site n → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank' (siteMode ζ) (linearIndependent_siteMode hζ)
    (Module.finrank_fintype_fun_eq_card ℂ).symm

@[simp] theorem modeBasis_apply {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (3 * n)) (p : Site n) :
    modeBasis hζ p = siteMode ζ p :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _) p

/-- The Dirichlet Laplacian acts diagonally on the explicit basis. -/
theorem dirichletMatrix_mulVec_modeBasis {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (3 * n)) (p : Site n) :
    (dirichletMatrix ℂ n).mulVec (modeBasis hζ p) = siteEigenvalue ζ p • modeBasis hζ p := by
  rw [modeBasis_apply]
  have ⟨hu, hv, huv⟩ := coord_interior p
  exact Module.End.mem_eigenspace_iff.mp
    (Module.End.hasEigenvector_iff.mp (dirichletMatrix_hasEigenvector_labeledMode hζ hu hv huv)).1

/-- Reflection exchanges the two coordinates of the label on the eigenbasis. -/
theorem modeBasis_reflect {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (3 * n)) (p q : Site n) :
    modeBasis hζ p (reflectSite q) = modeBasis hζ (reflectSite p) q := by
  simp only [modeBasis_apply, siteMode]
  exact labeledMode_reflect ζ (coord p).1 (coord p).2 q

theorem siteEigenvalue_reflect {n : ℕ} (ζ : ℂ) (p : Site n) :
    siteEigenvalue ζ (reflectSite p) = siteEigenvalue ζ p :=
  labeledEigenvalue_swap ζ (coord p).1 (coord p).2

end

end OMA.TriangleMode
end

section
namespace OMA.TriangleMode

open Finset
open scoped BigOperators

abbrev Half (n : ℕ) := {p : Site n // p.val.1 < p.val.2}

abbrev Diag (n : ℕ) := {j : ℕ // j ∈ Icc 1 ((n - 1) / 2)}

@[simp] theorem reflectSite_reflectSite {n : ℕ} (p : Site n) : reflectSite (reflectSite p) = p := by
  rfl

@[simp] theorem reflectSite_lt {n : ℕ} (p : Site n) :
    (reflectSite p).val.1 < (reflectSite p).val.2 ↔ p.val.2 < p.val.1 := Iff.rfl

/-- The site with both coordinates equal to the given diagonal index. -/
def diagSite {n : ℕ} (j : Diag n) : Site n :=
  let h : j.val < n := by have := mem_Icc.mp j.property; omega
  ⟨(⟨j.val, h⟩, ⟨j.val, h⟩), (mem_Icc.mp j.property).1, (mem_Icc.mp j.property).1, by
    have := mem_Icc.mp j.property
    dsimp
    omega⟩

@[simp] theorem reflectSite_diagSite {n : ℕ} (j : Diag n) : reflectSite (diagSite j) = diagSite j := rfl

/-- Partition sites into one representative and its reflection from every two-element
orbit, together with a diagonal site for every fixed point. -/
def splitSite (n : ℕ) : Half n ⊕ (Half n ⊕ Diag n) ≃ Site n where
  toFun := Sum.elim Subtype.val (Sum.elim (fun p => reflectSite p.val) diagSite)
  invFun p := if h : p.val.1 < p.val.2 then .inl ⟨p, h⟩ else
    if h' : p.val.2 < p.val.1 then .inr (.inl ⟨reflectSite p, (reflectSite_lt p).mpr h'⟩) else
      .inr (.inr ⟨p.val.1.val, by
        have hval : p.val.1.val = p.val.2.val := congrArg Fin.val (le_antisymm (le_of_not_gt h') (le_of_not_gt h))
        have hp := p.property.1
        have hsum := p.property.2.2
        apply mem_Icc.mpr
        omega⟩)
  left_inv := by
    rintro (p | p | j)
    · exact dif_pos p.property
    · have hn : ¬ (reflectSite p.val).val.1 < (reflectSite p.val).val.2 := by
        rw [reflectSite_lt]
        exact not_lt_of_ge p.property.le
      have hp : (reflectSite p.val).val.2 < (reflectSite p.val).val.1 := p.property
      simp [hn, hp]
    · simp [diagSite]
  right_inv := by
    intro p
    dsimp only
    split
    · rfl
    split
    · exact reflectSite_reflectSite p
    rename_i h h'
    have heq : p.val.1 = p.val.2 := le_antisymm (le_of_not_gt h') (le_of_not_gt h)
    apply Subtype.ext
    exact Prod.ext (Fin.ext rfl) (Fin.ext (congrArg Fin.val heq))

private theorem sum_splitSite {n : ℕ} {R : Type*} [AddCommMonoid R] (f : Site n → R) :
    ∑ p, f p = (∑ p : Half n, f p.val) + (∑ p : Half n, f (reflectSite p.val)) +
      ∑ j : Diag n, f (diagSite j) := by
  rw [← (splitSite n).sum_comp f, Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]
  rfl

theorem prod_splitSite {n : ℕ} {R : Type*} [CommMonoid R] (f : Site n → R) :
    ∏ p, f p = (∏ p : Half n, f p.val) * (∏ p : Half n, f (reflectSite p.val)) *
      ∏ j : Diag n, f (diagSite j) := by
  rw [← (splitSite n).prod_comp f, Fintype.prod_sum_type, Fintype.prod_sum_type, mul_assoc]
  rfl

/-- A function that changes sign upon reflection vanishes on the diagonal over ℂ. -/
theorem odd_eq_zero_diag {n : ℕ} {f : Site n → ℂ} (hf : ∀ p, f (reflectSite p) = -f p)
    (j : Diag n) : f (diagSite j) = 0 := by
  have h := hf (diagSite j)
  rw [reflectSite_diagSite] at h
  linear_combination h / 2

/-- The lower half determines a function which is odd under site reflection. -/
theorem odd_eq_zero_of_half {n : ℕ} {f : Site n → ℂ} (hf : ∀ p, f (reflectSite p) = -f p)
    (h : ∀ p : Half n, f p.val = 0) : f = 0 := by
  ext p
  obtain ⟨p, rfl⟩ := (splitSite n).surjective p
  rcases p with (p | p | j)
  · exact h p
  · change f (reflectSite p.val) = 0
    rw [hf, h, neg_zero]
  · exact odd_eq_zero_diag hf j

/-- In half-site coordinates, the restriction of the Laplacian to odd functions. -/
def skewMatrix (R : Type*) [Ring R] (n : ℕ) : Matrix (Half n) (Half n) R :=
  fun p q => dirichletMatrix R n p.val q.val - dirichletMatrix R n p.val (reflectSite q.val)

theorem skewMatrix_cast (n : ℕ) : (skewMatrix ℤ n).map (Int.castRingHom ℂ) = skewMatrix ℂ n := by
  ext p q
  change (Int.castRingHom ℂ) (_ - _) = _ - _
  rw [map_sub]
  have h (x y : Site n) := congrFun (congrFun (dirichletMatrix_cast n) x) y
  exact congrArg₂ (· - ·) (h p.val q.val) (h p.val (reflectSite q.val))

/-- The half matrix acts on the half-site values by multiplying the full odd function. -/
theorem skewMatrix_mulVec_of_odd {n : ℕ} {f : Site n → ℂ} (hf : ∀ p, f (reflectSite p) = -f p)
    (p : Half n) : (skewMatrix ℂ n).mulVec (fun q => f q.val) p =
      (dirichletMatrix ℂ n).mulVec f p.val := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_splitSite (fun q => dirichletMatrix ℂ n p.val q * f q)]
  simp only [skewMatrix, sub_mul, Finset.sum_sub_distrib]
  simp only [hf, mul_neg, Finset.sum_neg_distrib, odd_eq_zero_diag hf, mul_zero,
    Finset.sum_const_zero, add_zero, sub_eq_add_neg]

end OMA.TriangleMode
end

section
namespace OMA.TriangleMode

open Finset
open scoped BigOperators
noncomputable section

private theorem det_eq_prod_of_eigenbasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (b : Module.Basis ι ℂ (ι → ℂ)) (ev : ι → ℂ)
    (h : ∀ p, M.mulVec (b p) = ev p • b p) : M.det = ∏ p, ev p := by
  have hdiag : LinearMap.toMatrix b b M.toLin' = Matrix.diagonal ev := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply, h j, map_smul, b.repr_self]
    by_cases heq : i = j
    · subst j
      simp
    · simp [heq]
  rw [← LinearMap.det_toLin', ← LinearMap.det_toMatrix b, hdiag, Matrix.det_diagonal]

/-- The full Laplacian determinant is the product over all positive labels. -/
theorem dirichletMatrix_det_eq_prod {n : ℕ} {η : ℂ} (hη : IsPrimitiveRoot η (3 * n)) :
    (dirichletMatrix ℂ n).det = ∏ p : Site n, siteEigenvalue η p :=
  det_eq_prod_of_eigenbasis _ (modeBasis hη) _ (dirichletMatrix_mulVec_modeBasis hη)

private def oddMode {n : ℕ} {η : ℂ} (hη : IsPrimitiveRoot η (3 * n)) (p : Half n) : Site n → ℂ :=
  modeBasis hη p.val - modeBasis hη (reflectSite p.val)

private theorem oddMode_reflect {n : ℕ} {η : ℂ} (hη : IsPrimitiveRoot η (3 * n))
    (p : Half n) (q : Site n) : oddMode hη p (reflectSite q) = -oddMode hη p q := by
  simp only [oddMode, Pi.sub_apply, modeBasis_reflect, reflectSite_reflectSite, neg_sub]

private theorem reflectSite_ne_half {n : ℕ} (p q : Half n) : reflectSite p.val ≠ q.val := by
  intro he
  have hq := q.property
  rw [← he, reflectSite_lt] at hq
  exact (not_lt_of_ge p.property.le) hq

private theorem linearIndependent_halfMode {n : ℕ} {η : ℂ} (hη : IsPrimitiveRoot η (3 * n)) :
    LinearIndependent ℂ (fun p q : Half n => oddMode hη p q.val) := by
  apply Fintype.linearIndependent_iff.mpr
  intro w hw p
  let f := ∑ q : Half n, w q • oddMode hη q
  have hf (s : Site n) : f (reflectSite s) = -f s := by
    simp only [f, Finset.sum_apply, Pi.smul_apply, smul_neg, oddMode_reflect, Finset.sum_neg_distrib]
  have hzero : f = 0 := odd_eq_zero_of_half hf (fun q => by
    have h := congrFun hw q
    simpa only [f, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using h)
  have hrepr := congrArg (fun g => ((modeBasis hη).repr g) p.val) hzero
  have hcoeff (q : Half n) : ((modeBasis hη).repr (oddMode hη q)) p.val = if q = p then 1 else 0 := by
    simp only [oddMode, map_sub, Module.Basis.repr_self, Finsupp.sub_apply, Finsupp.single_apply,
      reflectSite_ne_half q p, if_false, sub_zero, Subtype.ext_iff]
  simpa only [f, map_sum, map_smul, Finsupp.smul_apply, Finsupp.finsetSum_apply, map_zero,
    Finsupp.zero_apply, hcoeff, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] using hrepr

private def oddModeBasis {n : ℕ} {η : ℂ} (hη : IsPrimitiveRoot η (3 * n)) :
    Module.Basis (Half n) ℂ (Half n → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank' _ (linearIndependent_halfMode hη)
    (Module.finrank_fintype_fun_eq_card ℂ).symm

private theorem oddModeBasis_apply {n : ℕ} {η : ℂ} (hη : IsPrimitiveRoot η (3 * n)) (p : Half n) :
    oddModeBasis hη p = fun q => oddMode hη p q.val :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _) p

private theorem dirichletMatrix_mulVec_oddMode {n : ℕ} {η : ℂ} (hη : IsPrimitiveRoot η (3 * n))
    (p : Half n) : (dirichletMatrix ℂ n).mulVec (oddMode hη p) = siteEigenvalue η p.val • oddMode hη p := by
  rw [oddMode, ← Matrix.toLin'_apply, map_sub]
  simp only [Matrix.toLin'_apply, dirichletMatrix_mulVec_modeBasis, siteEigenvalue_reflect, smul_sub]

/-- The skew determinant has one eigenvalue for each non-diagonal reflection pair. -/
theorem skewMatrix_det_eq_prod {n : ℕ} {η : ℂ} (hη : IsPrimitiveRoot η (3 * n)) :
    (skewMatrix ℂ n).det = ∏ p : Half n, siteEigenvalue η p.val := by
  apply det_eq_prod_of_eigenbasis _ (oddModeBasis hη)
  intro p
  rw [oddModeBasis_apply]
  ext q
  rw [skewMatrix_mulVec_of_odd (oddMode_reflect hη p), dirichletMatrix_mulVec_oddMode hη p]
  rfl

private theorem siteEigenvalue_diagSite {n : ℕ} {η : ℂ} (hη₀ : η ≠ 0) (j : Diag n) :
    siteEigenvalue η (diagSite j) = 2 * (1 - (η ^ (3 : ℕ)) ^ j.val) *
      (1 - (η ^ (3 : ℕ)) ^ (-(j.val : ℤ))) := by
  change labeledEigenvalue η (j.val : ℤ) (j.val : ℤ) = _
  simpa only [zpow_natCast] using labeledEigenvalue_diag hη₀ (j.val : ℤ)

/-- The full determinant is the square of the skew determinant times the
diagonal-label eigenvalues. This identity also covers empty matrices. -/
theorem dirichletMatrix_det_factor {n : ℕ} (hn : 0 < n) :
    ∃ ζ : ℂ, IsPrimitiveRoot ζ n ∧ (↑(dirichletMatrix ℤ n).det : ℂ) =
      (↑(skewMatrix ℤ n).det : ℂ) ^ 2 *
        ∏ j ∈ Icc 1 ((n - 1) / 2), 2 * (1 - ζ ^ j) * (1 - ζ ^ (-(↑j : ℤ))) := by
  let η := Complex.exp (2 * Real.pi * Complex.I / ↑(3 * n))
  have hp : 0 < 3 * n := by omega
  have hη : IsPrimitiveRoot η (3 * n) := Complex.isPrimitiveRoot_exp _ hp.ne'
  refine ⟨η ^ (3 : ℕ), hη.pow hp rfl, ?_⟩
  change (Int.castRingHom ℂ) (dirichletMatrix ℤ n).det =
    (Int.castRingHom ℂ) (skewMatrix ℤ n).det ^ 2 * _
  rw [RingHom.map_det, RingHom.map_det]
  change ((dirichletMatrix ℤ n).map (Int.castRingHom ℂ)).det =
    ((skewMatrix ℤ n).map (Int.castRingHom ℂ)).det ^ 2 * _
  rw [dirichletMatrix_cast, skewMatrix_cast, dirichletMatrix_det_eq_prod hη,
    skewMatrix_det_eq_prod hη, prod_splitSite]
  simp only [siteEigenvalue_reflect, siteEigenvalue_diagSite (hη.ne_zero hp.ne'), pow_two]
  rw [Finset.prod_subtype (Icc 1 ((n - 1) / 2)) (fun _ => Iff.rfl)]

end

end OMA.TriangleMode
end

section
namespace OMA.TriangleMode

open Finset
open scoped BigOperators

/-- The spectral determinant identity with the definitions used in the reduction. -/
theorem spectralDet : ∀ n : ℕ, 0 < n →
  let Site := {z : Fin n × Fin n // 0 < z.1.val ∧ 0 < z.2.val ∧ z.1.val + z.2.val < n}
  let L : Matrix Site Site ℤ := fun x y =>
    let a := (x.val.1.val : ℤ) - y.val.1.val
    let b := (x.val.2.val : ℤ) - y.val.2.val
    if x = y then 6 else if a^2 + a*b + b^2 = 1 then -1 else 0
  let Half := {x : Site // x.val.1 < x.val.2}
  let reflect (z : Site) : Site :=
    ⟨z.val.swap, z.property.2.1, z.property.1, by simpa [Nat.add_comm] using z.property.2.2⟩
  let skew : Matrix Half Half ℤ := fun x y => L x.val y.val - L x.val (reflect y.val)
  ∃ ζ : ℂ, IsPrimitiveRoot ζ n ∧ (L.det : ℂ) = (skew.det : ℂ) ^ 2 *
    ∏ j ∈ Icc 1 ((n - 1) / 2), 2 * (1 - ζ ^ j) * (1 - ζ ^ (-(↑j : ℤ))) :=
  fun _ hn => dirichletMatrix_det_factor hn

end OMA.TriangleMode
end


-- Reduction oeis-a351888.R1.H1.R1 of step oeis-a351888.R1.H1
-- Credit: @para1lel

namespace OMA.R_oeis_a351888_R1_H1_R1

open Finset
open scoped BigOperators

private theorem triangle_reflected_root_product {ζ : ℂ} {N m : ℕ}
    (hζ : IsPrimitiveRoot ζ (N + 1)) (hm : m ≤ N) :
    (∏ k ∈ range m, (1 - ζ ^ (-(↑(k + 1) : ℤ)))) =
      ∏ k ∈ Ico (N - m) N, (1 - ζ ^ (k + 1)) := by
  refine prod_bij' (fun k _ ↦ N - 1 - k) (fun k _ ↦ N - 1 - k) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_range, mem_Ico] at hk ⊢
    omega
  · intro k hk
    simp only [mem_range, mem_Ico] at hk ⊢
    omega
  · intro k hk
    simp only [mem_range] at hk
    omega
  · intro k hk
    simp only [mem_Ico] at hk
    omega
  · intro k hk
    simp only [mem_range] at hk
    have he : N - 1 - k + 1 + (k + 1) = N + 1 := by omega
    have hpow : ζ ^ (N - 1 - k + 1) * ζ ^ (k + 1) = 1 := by
      rw [← pow_add, he, hζ.pow_eq_one]
    have hne : ζ ^ (k + 1) ≠ 0 := pow_ne_zero _ (hζ.ne_zero (by omega))
    have hinv : 1 / ζ ^ (k + 1) = ζ ^ (N - 1 - k + 1) := (div_eq_iff hne).2 hpow.symm
    rw [zpow_neg, zpow_natCast, ← one_div, hinv]

private theorem triangle_fixed_mode_product_range {n : ℕ} (hn : 0 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    (∏ k ∈ range ((n - 1) / 2),
      2 * (1 - ζ ^ (k + 1)) * (1 - ζ ^ (-(↑(k + 1) : ℤ)))) =
      (2 : ℂ) ^ ((n - 1) / 2) * ↑(if n % 2 = 0 then n / 2 else n) := by
  let N := n - 1
  let m := N / 2
  have hn' : N + 1 = n := by dsimp [N]; omega
  have hm : m ≤ N := by dsimp [m]; omega
  have hζ' : IsPrimitiveRoot ζ (N + 1) := hn' ▸ hζ
  have hfull : (∏ k ∈ range N, (1 - ζ ^ (k + 1))) = (n : ℂ) := by
    calc
      _ = (N : ℂ) + 1 := hζ'.prod_one_sub_pow_eq_order
      _ = (n : ℂ) := by exact_mod_cast hn'
  change (∏ k ∈ range m, 2 * (1 - ζ ^ (k + 1)) * (1 - ζ ^ (-(↑(k + 1) : ℤ)))) =
    (2 : ℂ) ^ m * ↑(if n % 2 = 0 then n / 2 else n)
  simp only [prod_mul_distrib, prod_const, card_range, mul_assoc]
  congr 1
  rw [triangle_reflected_root_product hζ' hm]
  have hsplit := prod_range_mul_prod_Ico (fun k ↦ 1 - ζ ^ (k + 1))
    (m := N - m) (n := N) (by omega)
  rw [hfull] at hsplit
  split_ifs with heven
  · have hmid : N - m = m + 1 := by dsimp [m, N]; omega
    have hnHalf : n / 2 = m + 1 := by dsimp [m, N]; omega
    have htwice : (m + 1) * 2 = n := by omega
    have hsign : ζ ^ (m + 1) = -1 := by
      have hsq : (ζ ^ (m + 1)) ^ 2 = 1 := by rw [← pow_mul, htwice, hζ.pow_eq_one]
      rcases sq_eq_one_iff.mp hsq with h | h
      · have hdvd := (hζ.pow_eq_one_iff_dvd (m + 1)).mp h
        have hle := Nat.le_of_dvd (by omega : 0 < m + 1) hdvd
        omega
      · exact h
    rw [hmid, prod_range_succ, hsign, sub_neg_eq_add] at hsplit
    rw [hmid, hnHalf]
    push_cast
    have hnCast : (n : ℂ) = ((m : ℂ) + 1) * (1 + 1) := by exact_mod_cast htwice.symm
    linear_combination (hsplit.trans hnCast) * (1 / 2 : ℂ)
  · have hmid : N - m = m := by dsimp [m, N]; omega
    simpa only [hmid] using hsplit

/-- The product over positive `j` with `2 * j < n` of the fixed mode eigenvalues. -/
theorem triangle_fixed_mode_product {n : ℕ} (hn : 0 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    (∏ j ∈ Icc 1 ((n - 1) / 2), 2 * (1 - ζ ^ j) * (1 - ζ ^ (-(↑j : ℤ)))) =
      (2 : ℂ) ^ ((n - 1) / 2) * ↑(if n % 2 = 0 then n / 2 else n) := by
  rw [← triangle_fixed_mode_product_range hn hζ]
  refine prod_bij' (fun j _ ↦ j - 1) (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_Icc, mem_range] at hj ⊢
    omega
  · intro k hk
    simp only [mem_Icc, mem_range] at hk ⊢
    omega
  · intro j hj
    simp only [mem_Icc] at hj
    omega
  · intro k _
    omega
  · intro j hj
    simp only [mem_Icc] at hj
    rw [show j - 1 + 1 = j by omega]

private theorem even_count {n p z : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hnp : n < p) :
    Even ((z ^ 2 * (2 ^ ((n - 1) / 2) * (if n % 2 = 0 then n / 2 else n))).factorization p) := by
  let c := if n % 2 = 0 then n / 2 else n
  change Even ((z ^ 2 * (2 ^ ((n - 1) / 2) * c)).factorization p)
  by_cases hz : z = 0
  · simp [hz]
  by_cases hc : c = 0
  · simp [hc]
  have hcp : c < p := by dsimp [c]; split <;> omega
  have hnd : ¬p ∣ c := fun h => Nat.not_le_of_lt hcp (Nat.le_of_dvd (Nat.pos_of_ne_zero hc) h)
  have h2 : ¬p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hpow : ¬p ∣ 2 ^ ((n - 1) / 2) := fun h => h2 (hp.dvd_of_dvd_pow h)
  have hrest : ¬p ∣ 2 ^ ((n - 1) / 2) * c := fun h => (hp.dvd_mul.mp h).elim hpow hnd
  rw [Nat.factorization_mul (pow_ne_zero _ hz) (mul_ne_zero (by positivity) hc),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hrest, add_zero,
      Nat.factorization_pow, Finsupp.smul_apply]
  exact ⟨z.factorization p, by simp [two_mul]⟩

private theorem even_det {n p : ℕ} {D B : ℤ} (hp : p.Prime) (hp3 : 3 < p) (hnp : n < p)
    (hL : (D : ℂ) = (B : ℂ)^2 * (2^((n-1)/2) * ↑(if n % 2 = 0 then n / 2 else n))) :
    Even (D.natAbs.factorization p) := by
  have hZ : D = B^2 * (2^((n-1)/2) * ((if n % 2 = 0 then n / 2 else n : ℕ) : ℤ)) := by
    apply Int.cast_injective (α := ℂ)
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast] using hL
  rw [hZ, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
  exact even_count hp hp3 hnp

/-- Planar duality and the matrix-tree theorem, deleting the exterior face. -/
def H1 : Prop := ∀ n : ℕ, 0 < n →
  let Site := {z : Fin n × Fin n // 0 < z.1.val ∧ 0 < z.2.val ∧ z.1.val + z.2.val < n}
  let L : Matrix Site Site ℤ := fun x y =>
    let a := (x.val.1.val : ℤ) - y.val.1.val
    let b := (x.val.2.val : ℤ) - y.val.2.val
    if x = y then 6 else if a^2 + a*b + b^2 = 1 then -1 else 0
  OMA.S_oeis_a351888.a n = L.det.natAbs

/-- Reflection pairs the two modes of each non-diagonal label. The diagonal modes are
    the single modes of Práger, Applications of Mathematics 46 (2001), pp. 237–238. -/
def H2 : Prop := ∀ n : ℕ, 0 < n →
  let Site := {z : Fin n × Fin n // 0 < z.1.val ∧ 0 < z.2.val ∧ z.1.val + z.2.val < n}
  let L : Matrix Site Site ℤ := fun x y =>
    let a := (x.val.1.val : ℤ) - y.val.1.val
    let b := (x.val.2.val : ℤ) - y.val.2.val
    if x = y then 6 else if a^2 + a*b + b^2 = 1 then -1 else 0
  let Half := {x : Site // x.val.1 < x.val.2}
  let reflect (z : Site) : Site :=
    ⟨z.val.swap, z.property.2.1, z.property.1, by simpa [Nat.add_comm] using z.property.2.2⟩
  let skew : Matrix Half Half ℤ := fun x y => L x.val y.val - L x.val (reflect y.val)
  ∃ ζ : ℂ, IsPrimitiveRoot ζ n ∧ (L.det : ℂ) = (skew.det : ℂ) ^ 2 *
    ∏ j ∈ Icc 1 ((n - 1) / 2), 2 * (1 - ζ ^ j) * (1 - ζ ^ (-(↑j : ℤ)))

theorem main : H1 → H2 → OMA.R_oeis_a351888_R1.H1 := by
  intro htree hspec n p hp hp3 hnp
  by_cases hn : n = 0
  · subst n
    have hcard : OMA.S_oeis_a351888.a 0 ≤ 1 := by
      unfold OMA.S_oeis_a351888.a
      apply Finite.card_le_one_iff_subsingleton.mpr
      refine ⟨fun x y => Subtype.ext ?_⟩
      ext v
      exact Fin.elim0 v.1
    interval_cases h : OMA.S_oeis_a351888.a 0 <;> simp
  have hn' := Nat.pos_of_ne_zero hn
  obtain ⟨ζ, hζ, hL⟩ := hspec n hn'
  rw [triangle_fixed_mode_product hn' hζ] at hL
  rw [htree n hn']
  exact even_det hp hp3 hnp hL

end OMA.R_oeis_a351888_R1_H1_R1


theorem OMA.solution : OMA.R_oeis_a351888_R1.H1 :=
  OMA.R_oeis_a351888_R1_H1_R1.main TriangleDuality.tree_count OMA.TriangleMode.spectralDet
