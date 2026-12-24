import OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/

/-! Positive-degree lifts factor through a finite quotient when three prime norms add there. The Frobenius power-sum formula computes their difference, and inertia descent puts its trace in the relative norm subgroup. -/
namespace OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
open scoped Classical

def H1 : Prop :=
  ∀ (G : ProfiniteGrp.{0}) (A : Rep.{0} ℤ G),
  let S := ClosedSubgroup G
  let U := fun H : S => H.toSubgroup
  let T : S := ⟨⊤,isClosed_univ⟩
  let M := fun H J : S => (U J).subgroupOf (U H)
  letI : Module ℤ A.V := A.hV2
  let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let tr := fun (H J : S) (b : A.V) => ∑ᶠ q : U H ⧸ M H J, A.ρ q.out.val b
  let Z := (Int.castRingHom (∀ n : ℕ+, ZMod (n : ℕ))).range.topologicalClosure
  ∀ (d : G →* Multiplicative Z) (v : B T →+ Z), let e := fun H : S => ((U H).map d).index
  Continuous d → Function.Surjective d → (∀ m : ℤ, (m : Z) ∈ v.range) →
  (∀ (n : ℕ+) (x : B T), (v x).val n = 0 → ∃ y : B T, (n : ℕ) • v y = v x) →
  (∀ (H : S) [(U H).FiniteIndex] (z : Z),
    (∃ (a : B T) (b : B H), tr T H b.val = a.val ∧ v a = z) ↔ ∃ a, e H • v a = z) →
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)],
  let Q := U H ⧸ M H J
  let l := QuotientGroup.mk' (M H J ⊓ (d.comp (U H).subtype).ker)
  let R (t : U H) (x : A.V) := ∃ (n : ℕ+) (F : S) (b : B F) (a : B T),
    (d t.val).toAdd = e H • ((n : ℕ) : Z) ∧
    U F = (((Subgroup.zpowers (l t)).topologicalClosure.comap l).map (U H).subtype) ∧
    tr T F b.val = a.val ∧ v a = (e F : Z) ∧ tr H F b.val = x
  ∀ W : AddSubgroup (B H), (∀ x, x ∈ W ↔ ∃ b : B J, tr H J b.val = x.val) →
  (∀ (s t : U H) (x y z : B H), R s x.val → R t y.val → R (s*t) z.val →
    z - x - y ∈ W) →
  ∃ r : Additive Q →+ B H ⧸ W, ∀ (s : U H) (x : B H), R s x.val → r (Additive.ofMul (s : Q)) = x

def H2 : Prop :=
  ∀ (G : ProfiniteGrp.{0}) (A : Rep.{0} ℤ G),
  let S := ClosedSubgroup G
  let U := fun H : S => H.toSubgroup
  let T : S := ⟨⊤,isClosed_univ⟩
  let M := fun H J : S => (U J).subgroupOf (U H)
  letI : Module ℤ A.V := A.hV2
  let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let tr := fun (H J : S) (b : A.V) => ∑ᶠ q : U H ⧸ M H J, A.ρ q.out.val b
  let Z := (Int.castRingHom (∀ n : ℕ+, ZMod (n : ℕ))).range.topologicalClosure
  ∀ (d : G →* Multiplicative Z) (v : B T →+ Z), let e := fun H : S => ((U H).map d).index
  Continuous d → Function.Surjective d → (∀ m : ℤ, (m : Z) ∈ v.range) →
  (∀ (n : ℕ+) (x : B T), (v x).val n = 0 → ∃ y : B T, (n : ℕ) • v y = v x) →
  (∀ (H : S) [(U H).FiniteIndex] (z : Z),
    (∃ (a : B T) (b : B H), tr T H b.val = a.val ∧ v a = z) ↔ ∃ a, e H • v a = z) →
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)],
  let Q := U H ⧸ M H J
  let l := QuotientGroup.mk' (M H J ⊓ (d.comp (U H).subtype).ker)
  let R (t : U H) (x : A.V) := ∃ (n : ℕ+) (F : S) (b : B F) (a : B T),
    (d t.val).toAdd = e H • ((n : ℕ) : Z) ∧
    U F = (((Subgroup.zpowers (l t)).topologicalClosure.comap l).map (U H).subtype) ∧
    tr T F b.val = a.val ∧ v a = (e F : Z) ∧ tr H F b.val = x
  ∀ I L : S, U I = U H ⊓ d.ker → U L = U J ⊓ d.ker →
  let unit (x : A.V) := ∃ F : S, L ≤ F ∧ F ≤ H ∧ (U F).FiniteIndex ∧
    ∃ (w : B F) (a : B T), w.val = x ∧ tr T F x = a.val ∧ v a = 0
  ∀ (s t : U H) (a b c : A.V), R s a → R t b → R (s*t) c →
  ∃ (f : U H) (g : Fin 3 → U H) (x : A.V) (y : Fin 3 → A.V), (d f.val).toAdd = (e H : Z) ∧
    (∀ i, d (g i).val = 1) ∧ unit x ∧ (∀ i, unit (y i)) ∧
    A.ρ f.val x - x = ∑ i, (A.ρ (g i).val (y i) - y i) ∧ tr I L x = a+b-c

def H3 : Prop :=
  ∀ (G : ProfiniteGrp) (A : Rep ℤ G),
  let S := ClosedSubgroup G
  let U := fun H : S => H.toSubgroup
  let T : S := ⟨⊤, isClosed_univ⟩
  let M := fun H J : S => (U J).subgroupOf (U H)
  letI : Module ℤ A.V := A.hV2
  let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let tr := fun (H J : S) (b : A.V) => ∑ᶠ q : U H ⧸ M H J, A.ρ q.out.val b
  let Z := (Int.castRingHom (∀ n : ℕ+, ZMod (n : ℕ))).range.topologicalClosure
  ∀ (d : G →* Multiplicative Z) (v : B T →+ Z), let e := fun H : S => ((U H).map d).index
  Continuous d → Function.Surjective d → (∀ m : ℤ, (m : Z) ∈ v.range) →
  (∀ (n : ℕ+) (x : B T), (v x).val n = 0 → ∃ y : B T, (n : ℕ) • v y = v x) →
  (∀ (H : S) [(U H).FiniteIndex] (z : Z), (∃ (a : B T) (b : B H), tr T H b.val = a.val ∧ v a = z) ↔ ∃ a, e H • v a = z) →
  (∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsCyclic (U H ⧸ M H J)], let P := (Rep.res (U H).subtype A).quotientToInvariants (M H J)
    Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ M H J) ∧ Subsingleton (tateCohomology P (-1))) →
  ∀ (H J I L : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Finite (U H ⧸ M H J)],
  U I = U H ⊓ d.ker → U L = U J ⊓ d.ker →
  let unit := fun x : A.V => ∃ F : S, L ≤ F ∧ F ≤ H ∧ (U F).FiniteIndex ∧
    ∃ (w : B F) (a : B T), w.val = x ∧ tr T F x = a.val ∧ v a = 0
  ∀ (f : U H) (g : Fin 3 → U H) (x : A.V) (y : Fin 3 → A.V),
  (d f.val).toAdd = (e H : Z) → (∀ i, d (g i).val = 1) → unit x → (∀ i, unit (y i)) →
  A.ρ f.val x - x = ∑ i, (A.ρ (g i).val (y i) - y i) →
  ∃ b : B J, tr H J b.val = tr I L x

theorem main : H1 → H2 → H3 → OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro lift correction descent
  intro G A
  dsimp only
  intro d v hd ds vi vd vr cf H J fi hj normal fin W hW
  let K : ClosedSubgroup G := ⟨d.ker,isClosed_singleton.preimage hd⟩
  let I := H ⊓ K
  let L := J ⊓ K
  obtain ⟨r,hr⟩ := lift G A d v hd ds vi vd vr H J hj W hW (by
    intro s t x y z hx hy hz
    obtain ⟨f,g,u,w,df,dg,uu,uw,star,eq⟩ :=
      correction G A d v hd ds vi vd vr H J hj I L rfl rfl s t x.val y.val z.val hx hy hz
    obtain ⟨b,hb⟩ := descent G A d v hd ds vi vd vr cf H J I L hj rfl rfl f g u w df dg uu uw star
    have hxyz : x+y-z ∈ W := (hW _).mpr ⟨b,hb.trans eq⟩
    simpa only [neg_sub,sub_add_eq_sub_sub] using W.neg_mem hxyz)
  refine ⟨r,?_⟩
  intro s n F b a x de sh tb va th
  exact hr s x ⟨n,F,b,a,de,sh,tb,va,th⟩

end OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1


/-! Finite norm quotients in a profinite class formation. Adapted in part from ClassFieldTheory at commit 2e6280f9d2579705a0cc6c76ec68c2b60f9c601a, https://github.com/n-yamaguchi-0729/ClassFieldTheory. -/
/-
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

/- GaloisCohomology.Cyclic.IntegralRepUniverse -/
section
 
abbrev IntegralRepGroupType := Type 0
end

/- GaloisCohomology.Cyclic.NormKernelVanishing -/
section
namespace CyclicCohomology
noncomputable section
open CategoryTheory
universe u

abbrev extensionSubgroup {G : Type u} [Group G] [TopologicalSpace G]
    (K L : ClosedSubgroup G) (_hLK : L.toSubgroup ≤ K.toSubgroup) :
    Subgroup K.toSubgroup :=
  L.toSubgroup.subgroupOf K.toSubgroup
end
end CyclicCohomology
end

/- GaloisCohomology.GroupTheory.QuotientTower -/
section
noncomputable section
universe u
namespace Subgroup
variable {G : Type u} [Group G]

def quotientSubgroupOfEquiv {H K M : Subgroup G} (hHK : H ≤ K) :
    (↑(H.subgroupOf K) ⧸ (M.subgroupOf K).subgroupOf (H.subgroupOf K)) ≃
      (↑H ⧸ M.subgroupOf H) where
  toFun := Quotient.map' (subgroupOfEquivOfLe hHK) (by
    intro x y hxy
    rw [QuotientGroup.leftRel_apply] at hxy ⊢
    exact hxy)
  invFun := Quotient.map' (subgroupOfEquivOfLe hHK).symm (by
    intro x y hxy
    rw [QuotientGroup.leftRel_apply] at hxy ⊢
    exact hxy)
  left_inv q := by
    refine Quotient.inductionOn' q ?_
    intro x
    change Quotient.map' _ _ (Quotient.map' _ _ (Quotient.mk'' x)) = Quotient.mk'' x
    simpa only [Quotient.map'_mk''] using
      congrArg Quotient.mk'' ((subgroupOfEquivOfLe hHK).symm_apply_apply x)
  right_inv q := by
    refine Quotient.inductionOn' q ?_
    intro x
    change Quotient.map' _ _ (Quotient.map' _ _ (Quotient.mk'' x)) = Quotient.mk'' x
    simpa only [Quotient.map'_mk''] using
      congrArg Quotient.mk'' ((subgroupOfEquivOfLe hHK).apply_symm_apply x)

def quotientTowerEquiv {M L K : Subgroup G} (hML : M ≤ L) (hLK : L ≤ K) :
    (K ⧸ M.subgroupOf K) ≃
      (K ⧸ L.subgroupOf K) × (L ⧸ M.subgroupOf L) :=
  (quotientEquivProdOfLE (subgroupOf_mono K hML)).trans
    (Equiv.prodCongr (Equiv.refl _) (quotientSubgroupOfEquiv hLK))
end Subgroup
end

/- ClassFieldTheory.AbstractClassFieldTheory.Degree.Indices -/
section
namespace ClassFormation
open scoped Pointwise
universe u v
variable {G : Type u} {D : Type v} [Group G] [Group D]
private def kernelToSaturation (d : G →* D) (L K : Subgroup G) :
    ↑(K ⊓ d.ker) →* ↑(K ⊓ (L ⊔ d.ker)) :=
  Subgroup.inclusion (inf_le_inf le_rfl le_sup_right)
private theorem kernelToSaturation_rel_iff (d : G →* D) (L K : Subgroup G)
    (x y : ↑(K ⊓ d.ker)) :
    QuotientGroup.leftRel ((L ⊓ d.ker).subgroupOf (K ⊓ d.ker)) x y ↔
      QuotientGroup.leftRel (L.subgroupOf (K ⊓ (L ⊔ d.ker)))
        (kernelToSaturation d L K x) (kernelToSaturation d L K y) := by
  simp only [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf, Subgroup.mem_inf]
  constructor
  · exact fun h ↦ h.1
  · intro h
    exact ⟨h, d.ker.mul_mem (d.ker.inv_mem x.property.2) y.property.2⟩
private noncomputable def kernelCosetToSaturationCoset (d : G →* D) (L K : Subgroup G) :
    (↑(K ⊓ d.ker) ⧸ (L ⊓ d.ker).subgroupOf (K ⊓ d.ker)) →
      (↑(K ⊓ (L ⊔ d.ker)) ⧸ L.subgroupOf (K ⊓ (L ⊔ d.ker))) :=
  Quotient.map' (kernelToSaturation d L K) fun x y h ↦
    (kernelToSaturation_rel_iff d L K x y).mp h
private theorem kernelCosetToSaturationCoset_injective (d : G →* D) (L K : Subgroup G) :
    Function.Injective (kernelCosetToSaturationCoset d L K) := by
  intro q₁ q₂
  refine Quotient.inductionOn₂ q₁ q₂ ?_
  intro x y h
  apply Quotient.eq''.mpr
  apply (kernelToSaturation_rel_iff d L K x y).mpr
  apply Quotient.eq''.mp
  simpa only [kernelCosetToSaturationCoset, Quotient.map'_mk''] using h
private theorem kernelCosetToSaturationCoset_surjective (d : G →* D) {L K : Subgroup G}
    (hLK : L ≤ K) : Function.Surjective (kernelCosetToSaturationCoset d L K) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro z
  have hzSup : (z : G) ∈ d.ker ⊔ L := by
    rw [sup_comm]
    exact z.property.2
  obtain ⟨n, hnKer, l, hlL, hnl⟩ :=
    (Subgroup.mem_sup_of_normal_left (s := d.ker) (t := L)).mp hzSup
  have hnK : n ∈ K := by
    rw [show n = (z : G) * l⁻¹ by rw [← hnl]; simp]
    exact K.mul_mem z.property.1 (K.inv_mem (hLK hlL))
  let n' : ↑(K ⊓ d.ker) := ⟨n, hnK, hnKer⟩
  refine ⟨Quotient.mk'' n', ?_⟩
  simp only [kernelCosetToSaturationCoset, Quotient.map'_mk'']
  apply Quotient.eq''.mpr
  rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf]
  change n⁻¹ * (z : G) ∈ L
  rw [← hnl]
  simpa using hlL

noncomputable def kernelCosetEquivSaturation (d : G →* D) {L K : Subgroup G} (hLK : L ≤ K) :
    (↑(K ⊓ d.ker) ⧸ (L ⊓ d.ker).subgroupOf (K ⊓ d.ker)) ≃
      (↑(K ⊓ (L ⊔ d.ker)) ⧸ L.subgroupOf (K ⊓ (L ⊔ d.ker))) :=
  Equiv.ofBijective (kernelCosetToSaturationCoset d L K)
    ⟨kernelCosetToSaturationCoset_injective d L K,
      kernelCosetToSaturationCoset_surjective d hLK⟩

theorem relIndex_saturation_eq_inf_ker_relIndex (d : G →* D)
    {L K : Subgroup G} (hLK : L ≤ K) :
    L.relIndex (K ⊓ (L ⊔ d.ker)) =
      (L ⊓ d.ker).relIndex (K ⊓ d.ker) := by
  unfold Subgroup.relIndex
  exact Nat.card_congr (kernelCosetEquivSaturation d hLK).symm

theorem map_relIndex_eq_saturation_relIndex (d : G →* D)
    (L K : Subgroup G) :
    (L.map d).relIndex (K.map d) =
      (K ⊓ (L ⊔ d.ker)).relIndex K := by
  rw [← Subgroup.relIndex_comap, Subgroup.comap_map_eq, ← Subgroup.inf_relIndex_right,
    inf_comm]

theorem relIndex_eq_map_relIndex_mul_inf_ker_relIndex (d : G →* D) {L K : Subgroup G}
    (hLK : L ≤ K) :
    L.relIndex K =
      (L.map d).relIndex (K.map d) * (L ⊓ d.ker).relIndex (K ⊓ d.ker) := by
  rw [map_relIndex_eq_saturation_relIndex,
    ← relIndex_saturation_eq_inf_ker_relIndex d hLK, mul_comm]
  exact (Subgroup.relIndex_mul_relIndex L (K ⊓ (L ⊔ d.ker)) K
    (fun x hx ↦ ⟨hLK hx, (show L ≤ L ⊔ d.ker from le_sup_left) hx⟩) inf_le_left).symm

noncomputable def intersectionIndexCardinal (L K : Subgroup G) : Cardinal :=
  Cardinal.mk (K ⧸ L.subgroupOf K)
 
noncomputable def relativeIndexCardinal {L K : Subgroup G} (_ : L ≤ K) : Cardinal :=
  intersectionIndexCardinal L K
 
theorem relativeIndexCardinal_mul {M L K : Subgroup G}
    (hML : M ≤ L) (hLK : L ≤ K) :
    relativeIndexCardinal hML * relativeIndexCardinal hLK =
      relativeIndexCardinal (hML.trans hLK) := by
  rw [mul_comm, relativeIndexCardinal, relativeIndexCardinal,
    relativeIndexCardinal, intersectionIndexCardinal, intersectionIndexCardinal,
    intersectionIndexCardinal, Cardinal.mul_def]
  exact Cardinal.mk_congr (Subgroup.quotientTowerEquiv hML hLK).symm
private def subgroupMapRestriction (d : G →* D) (K : Subgroup G) :
    K →* K.map d where
  toFun x := ⟨d x.1, ⟨x.1, x.2, rfl⟩⟩
  map_one' := Subtype.ext (map_one d)
  map_mul' x y := Subtype.ext (map_mul d x.1 y.1)
private theorem subgroupMapRestriction_surjective (d : G →* D) (K : Subgroup G) :
    Function.Surjective (subgroupMapRestriction d K) := by
  rintro ⟨_, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩
private theorem subgroupMapRestriction_rel_iff (d : G →* D)
    (H : Subgroup D) (K : Subgroup G) (x y : K) :
    QuotientGroup.leftRel ((H.comap d).subgroupOf K) x y ↔
      QuotientGroup.leftRel (H.subgroupOf (K.map d))
        (subgroupMapRestriction d K x) (subgroupMapRestriction d K y) := by
  simp only [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf,
    Subgroup.mem_comap]
  change d (x.1⁻¹ * y.1) ∈ H ↔ (d x.1)⁻¹ * d y.1 ∈ H
  rw [map_mul, map_inv]
private noncomputable def relativeCosetComapMap (d : G →* D)
    (H : Subgroup D) (K : Subgroup G) :
    (K ⧸ (H.comap d).subgroupOf K) →
      (K.map d ⧸ H.subgroupOf (K.map d)) :=
  Quotient.map' (subgroupMapRestriction d K) fun x y h ↦
    (subgroupMapRestriction_rel_iff d H K x y).mp h
private theorem relativeCosetComapMap_injective (d : G →* D)
    (H : Subgroup D) (K : Subgroup G) :
    Function.Injective (relativeCosetComapMap d H K) := by
  intro q₁ q₂
  refine Quotient.inductionOn₂ q₁ q₂ ?_
  intro x y h
  apply Quotient.eq''.mpr
  apply (subgroupMapRestriction_rel_iff d H K x y).mpr
  apply Quotient.eq''.mp
  simpa only [relativeCosetComapMap, Quotient.map'_mk''] using h
private theorem relativeCosetComapMap_surjective (d : G →* D)
    (H : Subgroup D) (K : Subgroup G) :
    Function.Surjective (relativeCosetComapMap d H K) := by
  intro q
  refine Quotient.inductionOn' q ?_
  intro z
  obtain ⟨x, rfl⟩ := subgroupMapRestriction_surjective d K z
  exact ⟨Quotient.mk'' x, by
    simp only [relativeCosetComapMap, Quotient.map'_mk'']⟩
private noncomputable def relativeCosetComapEquiv (d : G →* D)
    (H : Subgroup D) (K : Subgroup G) :
    (K ⧸ (H.comap d).subgroupOf K) ≃
      (K.map d ⧸ H.subgroupOf (K.map d)) :=
  Equiv.ofBijective (relativeCosetComapMap d H K)
    ⟨relativeCosetComapMap_injective d H K,
      relativeCosetComapMap_surjective d H K⟩
private noncomputable def imageCosetEquivSaturation (d : G →* D)
    (L K : Subgroup G) :
    (K ⧸ (K ⊓ (L ⊔ d.ker)).subgroupOf K) ≃
      (K.map d ⧸ (L.map d).subgroupOf (K.map d)) := by
  have hsub :
      ((L.map d).comap d).subgroupOf K =
        (K ⊓ (L ⊔ d.ker)).subgroupOf K := by
    ext x
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_inf]
    rw [Subgroup.comap_map_eq]
    exact (and_iff_right x.2).symm
  exact (Subgroup.quotientEquivOfEq hsub.symm).trans
    (relativeCosetComapEquiv d (L.map d) K)

theorem intersectionIndexCardinal_image_eq_saturation (d : G →* D)
    (L K : Subgroup G) :
    Cardinal.lift.{u} (intersectionIndexCardinal (L.map d) (K.map d)) =
      Cardinal.lift.{v}
        (intersectionIndexCardinal (K ⊓ (L ⊔ d.ker)) K) := by
  exact (imageCosetEquivSaturation d L K).lift_cardinal_eq.symm

theorem relativeIndexCardinal_kernel_eq_saturation (d : G →* D)
    {L K : Subgroup G} (hLK : L ≤ K) :
    relativeIndexCardinal
      (show L ⊓ d.ker ≤ K ⊓ d.ker from inf_le_inf hLK le_rfl) =
      relativeIndexCardinal
        (show L ≤ K ⊓ (L ⊔ d.ker) from fun _ hx ↦
          ⟨hLK hx, (show L ≤ L ⊔ d.ker from le_sup_left) hx⟩) := by
  exact Cardinal.mk_congr (kernelCosetEquivSaturation d hLK)

theorem relativeIndexCardinal_eq_map_mul_inf_ker (d : G →* D)
    {L K : Subgroup G} (hLK : L ≤ K) :
    Cardinal.lift.{v} (relativeIndexCardinal hLK) =
      Cardinal.lift.{u}
          (relativeIndexCardinal (Subgroup.map_mono (f := d) hLK)) *
        Cardinal.lift.{v}
          (relativeIndexCardinal
            (show L ⊓ d.ker ≤ K ⊓ d.ker from inf_le_inf hLK le_rfl)) := by
  have hLS : L ≤ K ⊓ (L ⊔ d.ker) := fun _ hx ↦
    ⟨hLK hx, (show L ≤ L ⊔ d.ker from le_sup_left) hx⟩
  have hSK : K ⊓ (L ⊔ d.ker) ≤ K := inf_le_left
  calc
    Cardinal.lift.{v} (relativeIndexCardinal hLK) =
        Cardinal.lift.{v}
            (relativeIndexCardinal hLS) *
          Cardinal.lift.{v}
            (relativeIndexCardinal hSK) := by
      rw [← Cardinal.lift_mul, relativeIndexCardinal_mul hLS hSK]
    _ = Cardinal.lift.{v}
            (relativeIndexCardinal
              (show L ⊓ d.ker ≤ K ⊓ d.ker from inf_le_inf hLK le_rfl)) *
          Cardinal.lift.{u}
            (relativeIndexCardinal (Subgroup.map_mono (f := d) hLK)) := by
      have hkernel :
          intersectionIndexCardinal (L ⊓ d.ker) (K ⊓ d.ker) =
            intersectionIndexCardinal L (K ⊓ (L ⊔ d.ker)) := by
        simpa only [relativeIndexCardinal] using
          relativeIndexCardinal_kernel_eq_saturation d hLK
      change
        Cardinal.lift.{v}
            (intersectionIndexCardinal L (K ⊓ (L ⊔ d.ker))) *
          Cardinal.lift.{v}
            (intersectionIndexCardinal (K ⊓ (L ⊔ d.ker)) K) =
          Cardinal.lift.{v}
            (intersectionIndexCardinal (L ⊓ d.ker) (K ⊓ d.ker)) *
          Cardinal.lift.{u}
            (intersectionIndexCardinal (L.map d) (K.map d))
      rw [hkernel, intersectionIndexCardinal_image_eq_saturation d L K]
    _ = Cardinal.lift.{u}
            (relativeIndexCardinal (Subgroup.map_mono (f := d) hLK)) *
          Cardinal.lift.{v}
            (relativeIndexCardinal
              (show L ⊓ d.ker ≤ K ⊓ d.ker from inf_le_inf hLK le_rfl)) := mul_comm _ _
end ClassFormation
end

/- GaloisCohomology.ProfiniteIntegers.TopologicalGeneration -/
section
namespace ClassFormation
open Set
open scoped Topology Pointwise
universe u v
section
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def TopologicallyGenerates (X : Set G) : Prop :=
  (Subgroup.closure X).topologicalClosure = ⊤

theorem topologicallyGenerates_iff_dense {X : Set G} :
    TopologicallyGenerates (G := G) X ↔
      Dense ((Subgroup.closure X : Subgroup G) : Set G) := by
  rw [TopologicallyGenerates, SetLike.ext'_iff, Subgroup.topologicalClosure_coe,
    Subgroup.coe_top, dense_iff_closure_eq]
 
def closedSubgroupGenerated (X : Set G) : ClosedSubgroup G where
  toSubgroup := (Subgroup.closure X).topologicalClosure
  isClosed' := Subgroup.isClosed_topologicalClosure _
 
def closedSubgroupGeneratedMap {A : Type v} (φ : A → G) :
    A → (closedSubgroupGenerated (G := G) (Set.range φ) : Subgroup G) :=
  fun a =>
    ⟨φ a, Subgroup.le_topologicalClosure _
      (Subgroup.subset_closure ⟨a, rfl⟩)⟩

theorem closedSubgroupGeneratedMap_topologicallyGenerates {A : Type v}
    (φ : A → G) :
    TopologicallyGenerates
      (G := (closedSubgroupGenerated (G := G) (Set.range φ) : Subgroup G))
      (Set.range (closedSubgroupGeneratedMap (G := G) φ)) := by
  let K : ClosedSubgroup G := closedSubgroupGenerated (G := G) (Set.range φ)
  let φK : A → (K : Subgroup G) := closedSubgroupGeneratedMap (G := G) φ
  let L : Subgroup (K : Subgroup G) := Subgroup.closure (Set.range φK)
  have hmap :
      Subgroup.map (K : Subgroup G).subtype L =
        Subgroup.closure (Set.range φ) := by
    refine le_antisymm ?_ ?_
    · rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
      rintro y ⟨a, rfl⟩
      exact Subgroup.subset_closure ⟨a, rfl⟩
    · rw [Subgroup.closure_le]
      rintro y ⟨a, rfl⟩
      change φ a ∈ Subgroup.map (K : Subgroup G).subtype L
      exact ⟨φK a, Subgroup.subset_closure ⟨a, rfl⟩, rfl⟩
  have himage :
      ((Subtype.val : ↥(K : Subgroup G) → G) ''
          ((L : Subgroup ↥(K : Subgroup G)) : Set ↥(K : Subgroup G))) =
        ((Subgroup.map (K : Subgroup G).subtype L : Subgroup G) : Set G) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, hzy⟩
      exact ⟨z, hz, hzy⟩
  rw [topologicallyGenerates_iff_dense, dense_iff_closure_eq]
  ext y
  constructor
  · intro _
    simp only [mem_univ]
  · intro _
    change y ∈ closure ((L : Subgroup K) : Set K)
    rw [closure_subtype]
    change (y : G) ∈
      closure
        (((Subtype.val : ↥(K : Subgroup G) → G) ''
          ((L : Subgroup ↥(K : Subgroup G)) : Set ↥(K : Subgroup G))))
    rw [himage, hmap]
    change (y : G) ∈
      ((Subgroup.closure (Set.range φ)).topologicalClosure : Set G)
    exact y.2

theorem map_mem_closedSubgroupGenerated_image
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (φ : G →ₜ* H) {X : Set G} {y : G}
    (hy : y ∈ (closedSubgroupGenerated (G := G) X : Subgroup G)) :
    φ y ∈ (closedSubgroupGenerated (G := H) (φ '' X) : Subgroup H) := by
  let K : Subgroup G :=
    (closedSubgroupGenerated (G := H) (φ '' X) : Subgroup H).comap
      (φ : G →* H)
  have hX : X ⊆ K := by
    intro x hx
    exact Subgroup.le_topologicalClosure _
      (Subgroup.subset_closure ⟨x, hx, rfl⟩)
  have hKclosed : IsClosed (K : Set G) := by
    change IsClosed {x : G | φ x ∈
      (closedSubgroupGenerated (G := H) (φ '' X) : Subgroup H)}
    exact (closedSubgroupGenerated (G := H) (φ '' X)).isClosed'.preimage
      φ.continuous
  exact
    (Subgroup.topologicalClosure_minimal _
      ((Subgroup.closure_le (K := K)).2 hX) hKclosed) hy
 
theorem map_mem_closedSubgroupGenerated_singleton
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (φ : G →ₜ* H) (x : G) {y : G}
    (hy : y ∈
      (closedSubgroupGenerated (G := G) ({x} : Set G) : Subgroup G)) :
    φ y ∈
      (closedSubgroupGenerated (G := H) ({φ x} : Set H) : Subgroup H) := by
  simpa using
    (map_mem_closedSubgroupGenerated_image (G := G) (H := H) φ
      (X := ({x} : Set G)) hy)

theorem topologicallyGenerates_singleton_of_denseRange_mint
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (f : Multiplicative ℤ →* H) (hf : DenseRange f) :
    TopologicallyGenerates
      (G := H) ({f (Multiplicative.ofAdd 1)} : Set H) := by
  let g : H := f (Multiplicative.ofAdd 1)
  have hsubset :
      Set.range f ⊆
        (((Subgroup.closure ({g} : Set H)).topologicalClosure : Subgroup H) :
          Set H) := by
    intro y hy
    rcases hy with ⟨n, rfl⟩
    have hz : f n ∈ Subgroup.zpowers g := by
      have hEq : f n = g ^ n.toAdd := by
        simpa [g] using (MonoidHom.apply_mint (f := f) (n := n))
      rw [hEq]
      exact (Subgroup.zpowers g).zpow_mem (Subgroup.mem_zpowers g) n.toAdd
    exact Subgroup.le_topologicalClosure _
      (by simpa [g, Subgroup.zpowers_eq_closure] using hz)
  have hclosure :
      closure (Set.range f) ⊆
        (((Subgroup.closure ({g} : Set H)).topologicalClosure : Subgroup H) :
          Set H) :=
    closure_minimal hsubset (Subgroup.isClosed_topologicalClosure _)
  rw [TopologicallyGenerates]
  apply top_unique
  intro x _hx
  have hx' : x ∈ closure (Set.range f) := by
    rw [hf.closure_range]
    simp only [mem_univ]
  exact hclosure hx'
end
end ClassFormation
end

/- GaloisCohomology.ProfiniteIntegers.ProfiniteIntegerCore -/
section
namespace ClassFormation
open scoped Topology
private structure ZHatIndex where
  modulus : ℕ
  positive : 0 < modulus
private instance (i : ZHatIndex) : NeZero i.modulus :=
  ⟨Nat.ne_of_gt i.positive⟩
private def zHatIndex (n : ℕ) (hn : 0 < n) : ZHatIndex :=
  ⟨n, hn⟩
private abbrev ZHatAmbient : Type 0 :=
  ∀ i : ZHatIndex, ZMod i.modulus
private def zHatDiagonal : ℤ →+* ZHatAmbient where
  toFun a i := (a : ZMod i.modulus)
  map_zero' := by
    funext i
    exact Int.cast_zero
  map_one' := by
    funext i
    exact Int.cast_one
  map_add' a b := by
    funext i
    exact Int.cast_add a b
  map_mul' a b := by
    funext i
    exact Int.cast_mul a b
private def zHatIntegerSubring : Subring ZHatAmbient :=
  zHatDiagonal.range
private abbrev ZHatClosureModel : Type 0 :=
  zHatIntegerSubring.topologicalClosure

def ZHat : Type 0 :=
  ZHatClosureModel
 
instance : CommRing ZHat := by
  change CommRing ZHatClosureModel
  infer_instance
 
instance : TopologicalSpace ZHat := by
  change TopologicalSpace ZHatClosureModel
  infer_instance
 
instance : IsTopologicalRing ZHat := by
  change IsTopologicalRing ZHatClosureModel
  infer_instance
 
instance : T2Space ZHat := by
  change T2Space ZHatClosureModel
  infer_instance
 
instance : CompactSpace ZHat :=
  Topology.IsClosedEmbedding.compactSpace
    (Subring.isClosed_topologicalClosure zHatIntegerSubring).isClosedEmbedding_subtypeVal
 
def zHatReduction (n : ℕ) (hn : 0 < n) :
    ContinuousAddMonoidHom ZHat (ZMod n) where
  toFun x := (show ZHatClosureModel from x).1 (zHatIndex n hn)
  map_zero' := rfl
  map_add' _ _ := rfl
  continuous_toFun := by
    change Continuous
      (fun x : ZHatClosureModel => x.1 (zHatIndex n hn))
    exact (continuous_apply (zHatIndex n hn)).comp continuous_subtype_val

@[simp] theorem zHatReduction_intCast (n : ℕ) (hn : 0 < n) (a : ℤ) :
    zHatReduction n hn (a : ZHat) = (a : ZMod n) :=
  rfl
namespace ZHat
 
theorem ext {x y : ZHat}
    (h : ∀ n (hn : 0 < n), zHatReduction n hn x = zHatReduction n hn y) :
    x = y := by
  apply Subtype.ext
  funext i
  rcases i with ⟨n, hn⟩
  exact h n hn
end ZHat
 
theorem zHatReduction_transition {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hmn : m ∣ n) (x : ZHat) :
    ZMod.castHom hmn (ZMod m) (zHatReduction n hn x) =
      zHatReduction m hm x := by
  let f : ZHatAmbient → ZMod m :=
    fun z => ZMod.castHom hmn (ZMod m) (z (zHatIndex n hn))
  let g : ZHatAmbient → ZMod m :=
    fun z => z (zHatIndex m hm)
  have hfg : Set.EqOn f g (zHatIntegerSubring : Set ZHatAmbient) := by
    rintro _ ⟨a, rfl⟩
    exact map_intCast (ZMod.castHom hmn (ZMod m)) a
  have hf : Continuous f :=
    continuous_of_discreteTopology.comp (continuous_apply (zHatIndex n hn))
  have hg : Continuous g :=
    continuous_apply (zHatIndex m hm)
  exact hfg.closure hf hg x.property
 
theorem denseRange_intCast_zHat :
    DenseRange (Int.castRingHom ZHat) := by
  have hinclusion : DenseRange
      (Set.inclusion (Subring.le_topologicalClosure zHatIntegerSubring)) := by
    apply (denseRange_inclusion_iff
      (Subring.le_topologicalClosure zHatIntegerSubring)).2
    change closure (zHatIntegerSubring : Set ZHatAmbient) ⊆
      closure (zHatIntegerSubring : Set ZHatAmbient)
    exact Set.Subset.rfl
  have hdiagonal : DenseRange zHatDiagonal.rangeRestrict :=
    zHatDiagonal.rangeRestrict_surjective.denseRange
  have hcomp : DenseRange
      (Set.inclusion (Subring.le_topologicalClosure zHatIntegerSubring) ∘
        zHatDiagonal.rangeRestrict) :=
    hinclusion.comp hdiagonal
      (continuous_inclusion
        (Subring.le_topologicalClosure zHatIntegerSubring))
  have heq :
      Set.inclusion (Subring.le_topologicalClosure zHatIntegerSubring) ∘
          zHatDiagonal.rangeRestrict =
        (fun a : ℤ => Int.castRingHom ZHat a) := by
    funext a
    apply Subtype.ext
    funext i
    rfl
  rw [heq] at hcomp
  exact hcomp

theorem zHatOne_topologicallyGenerates :
    TopologicallyGenerates
      (G := Multiplicative ZHat)
      ({Multiplicative.ofAdd (1 : ZHat)} : Set (Multiplicative ZHat)) := by
  let f : Multiplicative ℤ →* Multiplicative ZHat :=
    AddMonoidHom.toMultiplicative (Int.castRingHom ZHat).toAddMonoidHom
  have hf : DenseRange f := by
    have hOfAdd :
        DenseRange (Multiplicative.ofAdd : ZHat → Multiplicative ZHat) :=
      (show Function.Surjective
          (Multiplicative.ofAdd : ZHat → Multiplicative ZHat) from
        fun x => ⟨Multiplicative.toAdd x, rfl⟩).denseRange
    have hCast :
        DenseRange
          (Multiplicative.ofAdd ∘ fun a : ℤ => (a : ZHat)) :=
      hOfAdd.comp denseRange_intCast_zHat continuous_id
    have hToAdd :
        DenseRange (Multiplicative.toAdd : Multiplicative ℤ → ℤ) :=
      (show Function.Surjective
          (Multiplicative.toAdd : Multiplicative ℤ → ℤ) from
        fun a => ⟨Multiplicative.ofAdd a, rfl⟩).denseRange
    simpa [f, Function.comp_def] using
      hCast.comp hToAdd continuous_of_discreteTopology
  simpa [f] using
    (topologicallyGenerates_singleton_of_denseRange_mint f hf)
end ClassFormation
end

/- GaloisCohomology.ProfiniteIntegers.ProfiniteInteger -/
section
namespace ClassFormation
noncomputable section
 
def zHatMulNat (n : ℕ) : ContinuousAddMonoidHom ZHat ZHat where
  toFun := fun x => n • x
  map_zero' := nsmul_zero n
  map_add' := fun x y => nsmul_add x y n
  continuous_toFun := continuous_nsmul n
 
@[simp]
theorem zHatMulNat_apply (n : ℕ) (x : ZHat) :
    zHatMulNat n x = n • x :=
  rfl
private theorem zmod_cast_eq_of_nsmul_eq
    {n m : ℕ} (hn : 0 < n) {a b : ZMod (n * m)}
    (h : n • a = n • b) :
    ZMod.castHom (show m ∣ n * m from ⟨n, by simp [Nat.mul_comm]⟩) (ZMod m) a =
      ZMod.castHom (show m ∣ n * m from ⟨n, by simp [Nat.mul_comm]⟩) (ZMod m) b := by
  rcases ZMod.intCast_surjective a with ⟨a, rfl⟩
  rcases ZMod.intCast_surjective b with ⟨b, rfl⟩
  rw [ZMod.castHom_apply, ZMod.castHom_apply]
  rw [ZMod.cast_intCast
      (R := ZMod m) (n := n * m) (m := m)
      (show m ∣ n * m from ⟨n, by simp [Nat.mul_comm]⟩) a,
    ZMod.cast_intCast
      (R := ZMod m) (n := n * m) (m := m)
      (show m ∣ n * m from ⟨n, by simp [Nat.mul_comm]⟩) b]
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hzero : (n • ((a - b : ℤ) : ZMod (n * m))) = 0 := by
    rw [Int.cast_sub, nsmul_sub, h, sub_self]
  have hdiv : ((n * m : ℕ) : ℤ) ∣ (n : ℤ) * (a - b) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [nsmul_eq_mul, Int.cast_natCast, Int.cast_mul] using hzero
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  apply (mul_dvd_mul_iff_left hn0).mp
  simpa [Nat.cast_mul] using hdiv
 
theorem zHatMulNat_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (zHatMulNat n) := by
  intro x y hxy
  apply ZHat.ext
  intro m hm
  have hnm : 0 < n * m := Nat.mul_pos hn hm
  have hdiv : m ∣ n * m := ⟨n, by simp [Nat.mul_comm]⟩
  have hj : n • zHatReduction (n * m) hnm x =
      n • zHatReduction (n * m) hnm y := by
    simpa only [zHatMulNat_apply, map_nsmul] using
      congrArg (fun z : ZHat => zHatReduction (n * m) hnm z) hxy
  rw [← zHatReduction_transition hm hnm hdiv x,
    ← zHatReduction_transition hm hnm hdiv y]
  exact zmod_cast_eq_of_nsmul_eq hn hj
 
theorem isClosed_zHatMulNat_range (n : ℕ) :
    IsClosed ((zHatMulNat n).toAddMonoidHom.range : Set ZHat) := by
  rw [AddMonoidHom.coe_range]
  exact (isCompact_range (map_continuous (zHatMulNat n))).isClosed
 
theorem zHatReduction_surjective (n : ℕ) (hn : 0 < n) :
    Function.Surjective (zHatReduction n hn) := by
  intro a
  rcases ZMod.intCast_surjective a with ⟨a, rfl⟩
  exact ⟨(Int.castRingHom ZHat) a, rfl⟩

@[simp]
theorem zHatMulNat_int (n : ℕ) (a : ℤ) :
    zHatMulNat n ((Int.castRingHom ZHat) a) =
      (Int.castRingHom ZHat) ((n : ℤ) * a) := by
  apply ZHat.ext
  intro m hm
  change n • (a : ZMod m) = (((n : ℤ) * a : ℤ) : ZMod m)
  simp [nsmul_eq_mul]
 
theorem zHatMulNat_range_eq_ker_reduction (n : ℕ) (hn : 0 < n) :
    (zHatMulNat n).toAddMonoidHom.range =
      (zHatReduction n hn).toAddMonoidHom.ker := by
  apply AddSubgroup.ext
  intro y
  constructor
  · rintro ⟨x, rfl⟩
    change zHatReduction n hn (zHatMulNat n x) = 0
    change n • zHatReduction n hn x = 0
    simp [nsmul_eq_mul]
  · intro hy
    let K : Set ZHat :=
      ((zHatReduction n hn).toAddMonoidHom.ker : Set ZHat)
    let D : Set ZHat :=
      Set.range (Int.castRingHom ZHat)
    have hKopen : IsOpen K := by
      change IsOpen ((zHatReduction n hn) ⁻¹' ({0} : Set (ZMod n)))
      have hzeroOpen : IsOpen ({0} : Set (ZMod n)) := isOpen_discrete _
      exact hzeroOpen.preimage (map_continuous (zHatReduction n hn))
    have hDdense : Dense D := by
      exact denseRange_intCast_zHat
    have hKD : K ∩ D ⊆
        ((zHatMulNat n).toAddMonoidHom.range : Set ZHat) := by
      rintro _ ⟨hzK, a, rfl⟩
      have ha0 : (a : ZMod n) = 0 := by
        simpa [K] using hzK
      have hna : (n : ℤ) ∣ a :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd a n).mp ha0
      rcases hna with ⟨b, rfl⟩
      refine ⟨(Int.castRingHom ZHat) b, ?_⟩
      exact zHatMulNat_int n b
    have hyClosure : y ∈ closure (K ∩ D) :=
      (hDdense.open_subset_closure_inter hKopen) hy
    exact (closure_minimal hKD (isClosed_zHatMulNat_range n)) hyClosure
 
theorem zHatMulNat_range_index (n : ℕ) (hn : 0 < n) :
    (zHatMulNat n).toAddMonoidHom.range.index = n := by
  let : NeZero n := ⟨hn.ne'⟩
  rw [zHatMulNat_range_eq_ker_reduction n hn,
    AddSubgroup.index_ker]
  rw [AddMonoidHom.range_eq_top_of_surjective
    (zHatReduction n hn).toAddMonoidHom (zHatReduction_surjective n hn)]
  calc
    Nat.card (↑(⊤ : AddSubgroup (ZMod n))) = Nat.card (ZMod n) :=
      Nat.card_congr
        { toFun := fun x => x.1
          invFun := fun x => ⟨x, AddSubgroup.mem_top x⟩
          left_inv := fun x => Subtype.ext rfl
          right_inv := fun _ => rfl }
    _ = n := Nat.card_zmod n

theorem zHatAddSubgroup_eq_mulNat_range_of_index_ne_zero
    (H : AddSubgroup ZHat) (hH : H.index ≠ 0) :
    H = (zHatMulNat H.index).toAddMonoidHom.range := by
  have hle : (zHatMulNat H.index).toAddMonoidHom.range ≤ H := by
    rintro y ⟨x, rfl⟩
    exact H.nsmul_index_mem x
  have hrangeIndex :
      (zHatMulNat H.index).toAddMonoidHom.range.index = H.index :=
    zHatMulNat_range_index H.index (Nat.pos_of_ne_zero hH)
  have hrel :
      (zHatMulNat H.index).toAddMonoidHom.range.relIndex H = 1 := by
    have heq :
        (zHatMulNat H.index).toAddMonoidHom.range.relIndex H * H.index =
          H.index :=
      (AddSubgroup.relIndex_mul_index hle).trans hrangeIndex
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hH)
    simpa only [one_mul] using heq
  exact le_antisymm (AddSubgroup.relIndex_eq_one.mp hrel) hle

theorem zHatAddSubgroup_eq_mulNat_range_of_index_eq
    (H : AddSubgroup ZHat) {n : ℕ} (hn : 0 < n) (hindex : H.index = n) :
    H = (zHatMulNat n).toAddMonoidHom.range := by
  subst n
  exact zHatAddSubgroup_eq_mulNat_range_of_index_ne_zero H
    (Nat.ne_of_gt hn)
 
noncomputable def zHatMulNatRangeEquiv (n : ℕ) (hn : 0 < n) :
    ZHat ≃ₜ+ (zHatMulNat n).toAddMonoidHom.range := by
  let e : ZHat ≃+ (zHatMulNat n).toAddMonoidHom.range :=
    AddMonoidHom.ofInjective (zHatMulNat_injective hn)
  have he : Continuous e := by
    change Continuous fun x : ZHat =>
      (⟨zHatMulNat n x, ⟨x, rfl⟩⟩ : (zHatMulNat n).toAddMonoidHom.range)
    exact Continuous.subtype_mk (map_continuous (zHatMulNat n)) fun x => ⟨x, rfl⟩
  let h : ZHat ≃ₜ (zHatMulNat n).toAddMonoidHom.range :=
    he.homeoOfEquivCompactToT2
  exact
    { e with
      continuous_toFun := h.continuous
      continuous_invFun := h.symm.continuous }
 
noncomputable def zHatDivide (n : ℕ) (hn : 0 < n) :
    ContinuousAddMonoidHom ((zHatMulNat n).toAddMonoidHom.range) ZHat :=
  (zHatMulNatRangeEquiv n hn).symm
 
@[simp]
theorem zHatMulNat_zHatDivide (n : ℕ) (hn : 0 < n)
    (y : (zHatMulNat n).toAddMonoidHom.range) :
    zHatMulNat n (zHatDivide n hn y) = y.1 := by
  change ((zHatMulNatRangeEquiv n hn)
    ((zHatMulNatRangeEquiv n hn).symm y)).1 = y.1
  exact congrArg Subtype.val ((zHatMulNatRangeEquiv n hn).apply_symm_apply y)
 
@[simp]
theorem zHatDivide_zHatMulNat (n : ℕ) (hn : 0 < n) (x : ZHat) :
    zHatDivide n hn
      ⟨zHatMulNat n x, ⟨x, rfl⟩⟩ = x := by
  change (zHatMulNatRangeEquiv n hn).symm
    ((zHatMulNatRangeEquiv n hn) x) = x
  exact (zHatMulNatRangeEquiv n hn).symm_apply_apply x
end
end ClassFormation
end

/- ClassFieldTheory.AbstractClassFieldTheory.Degree.Fields -/
section
namespace ClassFormation
open CyclicCohomology
noncomputable section
universe u

abbrev ZHatMul : Type 0 := Multiplicative ZHat

structure DegreeData (G : Type*) [Group G] [TopologicalSpace G] where
   
  degree : G →ₜ* ZHatMul
   
  degree_surjective : Function.Surjective degree
variable {G : Type u} [Group G] [TopologicalSpace G]

def baseField (G : Type u) [Group G] [TopologicalSpace G] : ClosedSubgroup G where
  toSubgroup := ⊤
  isClosed' := isClosed_univ
 
@[simp]
theorem baseField_toSubgroup (G : Type u) [Group G] [TopologicalSpace G] :
    (baseField G).toSubgroup = ⊤ :=
  rfl
 
theorem le_baseField (K : ClosedSubgroup G) :
    K.toSubgroup ≤ (baseField G).toSubgroup :=
  le_top
namespace DegreeData
 
def restrictedDegree (D : DegreeData G) (K : ClosedSubgroup G) :
    K.toSubgroup →ₜ* ZHatMul where
  toMonoidHom := D.degree.toMonoidHom.comp K.toSubgroup.subtype
  continuous_toFun := D.degree.continuous_toFun.comp continuous_subtype_val
 
def fieldImage (D : DegreeData G) (K : ClosedSubgroup G) : Subgroup ZHatMul :=
  (D.restrictedDegree K).toMonoidHom.range
 
theorem fieldImage_eq_map (D : DegreeData G) (K : ClosedSubgroup G) :
    D.fieldImage K = K.toSubgroup.map D.degree.toMonoidHom := by
  ext z
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k.1, k.2, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨⟨g, hg⟩, rfl⟩
 
def fieldInertiaWithin (D : DegreeData G) (K : ClosedSubgroup G) :
    Subgroup K.toSubgroup :=
  (D.restrictedDegree K).toMonoidHom.ker
 
instance fieldInertiaWithin_normal (D : DegreeData G) (K : ClosedSubgroup G) :
    (D.fieldInertiaWithin K).Normal := by
  rw [fieldInertiaWithin]
  infer_instance
 
def residueQuotient (D : DegreeData G) (K : ClosedSubgroup G) : Type :=
  (⊤ : Subgroup ZHatMul) ⧸ (D.fieldImage K).subgroupOf ⊤

structure FiniteResidueAbstractField (D : DegreeData G) where
   
  field : ClosedSubgroup G
   
  finiteResidueQuotient : Finite (D.residueQuotient field)
namespace FiniteResidueAbstractField
variable {D : DegreeData G}
 
instance (K : FiniteResidueAbstractField D) :
    Finite (D.residueQuotient K.field) :=
  K.finiteResidueQuotient
 
noncomputable def residueDegree (K : FiniteResidueAbstractField D) : ℕ+ := by
  letI : Nonempty (D.residueQuotient K.field) := ⟨QuotientGroup.mk 1⟩
  exact ⟨Nat.card (D.residueQuotient K.field), Nat.card_pos⟩
 
@[simp] theorem residueDegree_coe (K : FiniteResidueAbstractField D) :
    (K.residueDegree : ℕ) = Nat.card (D.residueQuotient K.field) :=
  rfl
end FiniteResidueAbstractField
end DegreeData
namespace DegreeData

structure AbstractExtension (G : Type*) [Group G] [TopologicalSpace G] where
   
  field : ClosedSubgroup G
   
  base : ClosedSubgroup G
   
  below : field.toSubgroup ≤ base.toSubgroup
namespace AbstractExtension

def subgroup (E : AbstractExtension G) : Subgroup E.base.toSubgroup :=
  extensionSubgroup E.base E.field E.below
 
def quotient (E : AbstractExtension G) : Type u :=
  E.base.toSubgroup ⧸ E.subgroup

noncomputable def degreeCardinal (E : AbstractExtension G) : Cardinal :=
  relativeIndexCardinal E.below

noncomputable def relativeResidueDegreeCardinal
    (E : AbstractExtension G) (D : DegreeData G) : Cardinal :=
  relativeIndexCardinal (Subgroup.map_mono (f := D.degree.toMonoidHom) E.below)

noncomputable def relativeRamificationIndexCardinal
    (E : AbstractExtension G) (D : DegreeData G) : Cardinal :=
  relativeIndexCardinal
    (show E.field.toSubgroup ⊓ D.degree.toMonoidHom.ker ≤
      E.base.toSubgroup ⊓ D.degree.toMonoidHom.ker from
        inf_le_inf E.below le_rfl)

theorem degreeCardinal_eq_relativeResidueDegreeCardinal_mul_relativeRamificationIndexCardinal
    (E : AbstractExtension G) (D : DegreeData G) :
    E.degreeCardinal =
      Cardinal.lift.{u} (E.relativeResidueDegreeCardinal D) *
        E.relativeRamificationIndexCardinal D := by
  simpa [degreeCardinal, relativeResidueDegreeCardinal,
    relativeRamificationIndexCardinal] using
    (relativeIndexCardinal_eq_map_mul_inf_ker
      D.degree.toMonoidHom E.below)

structure Tower (G : Type*) [Group G] [TopologicalSpace G] where
   
  top : ClosedSubgroup G
   
  middle : ClosedSubgroup G
   
  base : ClosedSubgroup G
   
  top_le_middle : top.toSubgroup ≤ middle.toSubgroup
   
  middle_le_base : middle.toSubgroup ≤ base.toSubgroup
namespace Tower
variable (T : Tower G)
 
def topExtension : AbstractExtension G where
  field := T.top
  base := T.middle
  below := T.top_le_middle
 
def baseExtension : AbstractExtension G where
  field := T.middle
  base := T.base
  below := T.middle_le_base
 
def totalExtension : AbstractExtension G where
  field := T.top
  base := T.base
  below := T.top_le_middle.trans T.middle_le_base
end Tower
end AbstractExtension
namespace GaloisSubextension
variable {K : ClosedSubgroup G}
end GaloisSubextension

structure FiniteAbstractExtension (G : Type*) [Group G] [TopologicalSpace G]
    extends AbstractExtension G where
   
  finiteQuotient :
    Finite
      (toAbstractExtension.base.toSubgroup ⧸
        extensionSubgroup toAbstractExtension.base toAbstractExtension.field
          toAbstractExtension.below)
namespace FiniteAbstractExtension
variable (E : FiniteAbstractExtension G)

instance representedQuotientFinite :
    Finite
      (E.base.toSubgroup ⧸
        extensionSubgroup E.base E.field E.below) :=
  E.finiteQuotient
private theorem degreeCardinal_lt_aleph0 :
    E.toAbstractExtension.degreeCardinal < Cardinal.aleph0 := by
  change Cardinal.mk
      (E.base.toSubgroup ⧸ extensionSubgroup E.base E.field E.below) <
    Cardinal.aleph0
  exact Cardinal.lt_aleph0_of_finite _
private theorem relativeDegreeCardinals_lt_aleph0 (D : DegreeData G) :
    Cardinal.lift.{u}
          (E.toAbstractExtension.relativeResidueDegreeCardinal D) <
        Cardinal.aleph0 ∧
      E.toAbstractExtension.relativeRamificationIndexCardinal D <
        Cardinal.aleph0 := by
  have hresidueUnlifted :
      E.toAbstractExtension.relativeResidueDegreeCardinal D ≠ 0 := by
    rw [AbstractExtension.relativeResidueDegreeCardinal,
      relativeIndexCardinal, intersectionIndexCardinal]
    exact Cardinal.mk_ne_zero _
  have hresidue :
      Cardinal.lift.{u}
          (E.toAbstractExtension.relativeResidueDegreeCardinal D) ≠ 0 := by
    intro hzero
    exact hresidueUnlifted (Cardinal.lift_eq_zero.mp hzero)
  have hramification :
      E.toAbstractExtension.relativeRamificationIndexCardinal D ≠ 0 := by
    rw [AbstractExtension.relativeRamificationIndexCardinal,
      relativeIndexCardinal, intersectionIndexCardinal]
    exact Cardinal.mk_ne_zero _
  apply (Cardinal.mul_lt_aleph0_iff_of_ne_zero
    hresidue hramification).mp
  rw [← E.toAbstractExtension.degreeCardinal_eq_relativeResidueDegreeCardinal_mul_relativeRamificationIndexCardinal D]
  exact E.degreeCardinal_lt_aleph0
private theorem relativeResidueDegreeCardinal_lt_aleph0
    (D : DegreeData G) :
    E.toAbstractExtension.relativeResidueDegreeCardinal D <
      Cardinal.aleph0 :=
  Cardinal.lift_lt_aleph0.mp (E.relativeDegreeCardinals_lt_aleph0 D).1
end FiniteAbstractExtension

structure FiniteTower (G : Type*) [Group G] [TopologicalSpace G]
    extends AbstractExtension.Tower G where
   
  finiteTopQuotient : Finite toTower.topExtension.quotient
   
  finiteBaseQuotient : Finite toTower.baseExtension.quotient
namespace FiniteTower
variable (T : FiniteTower G)
 
instance topQuotientFinite :
    Finite (T.middle.toSubgroup ⧸
      extensionSubgroup T.middle T.top T.top_le_middle) :=
  T.finiteTopQuotient
 
instance baseQuotientFinite :
    Finite (T.base.toSubgroup ⧸
      extensionSubgroup T.base T.middle T.middle_le_base) :=
  T.finiteBaseQuotient
end FiniteTower
namespace FiniteResidueAbstractField
variable {D : DegreeData G}
end FiniteResidueAbstractField
namespace FiniteResidueAbstractExtension
variable {D : DegreeData G}
end FiniteResidueAbstractExtension
end DegreeData
 
structure FiniteAbstractField (G : Type u) [Group G] [TopologicalSpace G] where
   
  field : ClosedSubgroup G
   
  finite : Finite ((baseField G).toSubgroup ⧸
    extensionSubgroup (baseField G) field (le_baseField field))
namespace FiniteAbstractField

def toFiniteAbstractExtension (K : FiniteAbstractField G) :
    DegreeData.FiniteAbstractExtension G where
  field := K.field
  base := baseField G
  below := le_baseField K.field
  finiteQuotient := K.finite
 
instance (K : FiniteAbstractField G) :
    Finite ((baseField G).toSubgroup ⧸
      extensionSubgroup (baseField G) K.field (le_baseField K.field)) :=
  K.finite

noncomputable abbrev toFiniteResidueAbstractField
    (K : FiniteAbstractField G) (D : DegreeData G) :
    DegreeData.FiniteResidueAbstractField D where
  field := K.field
  finiteResidueQuotient := by
    apply Cardinal.lt_aleph0_iff_finite.mp
    change
      intersectionIndexCardinal (D.fieldImage K.field)
        (⊤ : Subgroup ZHatMul) < Cardinal.aleph0
    rw [D.fieldImage_eq_map]
    have htop :
        (baseField G).toSubgroup.map D.degree.toMonoidHom = ⊤ := by
      rw [baseField_toSubgroup]
      exact Subgroup.map_top_of_surjective _ D.degree_surjective
    rw [← htop]
    simpa only [FiniteAbstractField.toFiniteAbstractExtension,
      DegreeData.AbstractExtension.relativeResidueDegreeCardinal, relativeIndexCardinal] using
      K.toFiniteAbstractExtension.relativeResidueDegreeCardinal_lt_aleph0 D

noncomputable def residueDegree (K : FiniteAbstractField G)
    (D : DegreeData G) : ℕ+ :=
  (K.toFiniteResidueAbstractField D).residueDegree
end FiniteAbstractField
namespace FiniteAbstractFieldExtension
end FiniteAbstractFieldExtension
end
end ClassFormation
end

/- ClassFieldTheory.AbstractClassFieldTheory.Degree.Frobenius -/
section
namespace ClassFormation
noncomputable section
variable {G : Type*} [Group G] [TopologicalSpace G]
namespace DegreeData
 
def fieldImageAdd (D : DegreeData G) (K : ClosedSubgroup G) : AddSubgroup ZHat :=
  Subgroup.toAddSubgroup' (D.fieldImage K)
 
@[simp]
theorem fieldImageAdd_index (D : DegreeData G)
    (K : FiniteResidueAbstractField D) :
    (D.fieldImageAdd K.field).index = (K.residueDegree : ℕ) := by
  change (D.fieldImage K.field).index = (K.residueDegree : ℕ)
  rw [← Subgroup.relIndex_top_right]
  change Nat.card (D.residueQuotient K.field) = (K.residueDegree : ℕ)
  exact K.residueDegree_coe.symm
 
theorem fieldImageAdd_eq_mulNat_range (D : DegreeData G)
    (K : FiniteResidueAbstractField D) :
    D.fieldImageAdd K.field =
      (zHatMulNat (K.residueDegree : ℕ)).toAddMonoidHom.range := by
  apply zHatAddSubgroup_eq_mulNat_range_of_index_eq
  · exact K.residueDegree.property
  · exact D.fieldImageAdd_index K
 
def restrictedDegreeInMulNatRange (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (k : K.field.toSubgroup) :
    (zHatMulNat (K.residueDegree : ℕ)).toAddMonoidHom.range := by
  refine ⟨(D.degree k.1).toAdd, ?_⟩
  rw [← D.fieldImageAdd_eq_mulNat_range K]
  change D.degree k.1 ∈ D.fieldImage K.field
  exact ⟨k, rfl⟩
 
def normalizedDegree (D : DegreeData G) (K : FiniteResidueAbstractField D) :
    K.field.toSubgroup →ₜ* ZHatMul where
  toFun k := Multiplicative.ofAdd
    (zHatDivide (K.residueDegree : ℕ) K.residueDegree.property
      (D.restrictedDegreeInMulNatRange K k))
  map_one' := by
    apply Multiplicative.ext
    change zHatDivide (K.residueDegree : ℕ) K.residueDegree.property
      (D.restrictedDegreeInMulNatRange K 1) = 0
    rw [show D.restrictedDegreeInMulNatRange K 1 = 0 by
      apply Subtype.ext
      exact congrArg Multiplicative.toAdd (map_one D.degree)]
    exact map_zero (zHatDivide (K.residueDegree : ℕ) K.residueDegree.property)
  map_mul' x y := by
    apply Multiplicative.ext
    change zHatDivide (K.residueDegree : ℕ) K.residueDegree.property
        (D.restrictedDegreeInMulNatRange K (x * y)) =
      zHatDivide (K.residueDegree : ℕ) K.residueDegree.property
          (D.restrictedDegreeInMulNatRange K x) +
        zHatDivide (K.residueDegree : ℕ) K.residueDegree.property
          (D.restrictedDegreeInMulNatRange K y)
    rw [show D.restrictedDegreeInMulNatRange K (x * y) =
        D.restrictedDegreeInMulNatRange K x +
          D.restrictedDegreeInMulNatRange K y by
      apply Subtype.ext
      exact congrArg Multiplicative.toAdd
        (map_mul D.degree x.1 y.1)]
    exact map_add (zHatDivide (K.residueDegree : ℕ) K.residueDegree.property) _ _
  continuous_toFun := by
    apply (map_continuous
      (zHatDivide (K.residueDegree : ℕ) K.residueDegree.property)).comp
    exact Continuous.subtype_mk
      (D.restrictedDegree K.field).continuous_toFun
      (fun k => (D.restrictedDegreeInMulNatRange K k).2)
 
theorem residueDegree_nsmul_normalizedDegree (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (k : K.field.toSubgroup) :
    (K.residueDegree : ℕ) • (D.normalizedDegree K k).toAdd =
      (D.degree k.1).toAdd := by
  exact zHatMulNat_zHatDivide (K.residueDegree : ℕ) K.residueDegree.property
    (D.restrictedDegreeInMulNatRange K k)
 
theorem normalizedDegree_surjective (D : DegreeData G)
    (K : FiniteResidueAbstractField D) :
    Function.Surjective (D.normalizedDegree K) := by
  intro z
  have hzImageAdd : (K.residueDegree : ℕ) • z.toAdd ∈
      D.fieldImageAdd K.field := by
    rw [D.fieldImageAdd_eq_mulNat_range K]
    exact ⟨z.toAdd, rfl⟩
  have hzImage : Multiplicative.ofAdd ((K.residueDegree : ℕ) • z.toAdd) ∈
      D.fieldImage K.field := hzImageAdd
  obtain ⟨k, hk⟩ := hzImage
  refine ⟨k, ?_⟩
  apply Multiplicative.ext
  apply zHatMulNat_injective K.residueDegree.property
  change (K.residueDegree : ℕ) • (D.normalizedDegree K k).toAdd =
    (K.residueDegree : ℕ) • z.toAdd
  rw [D.residueDegree_nsmul_normalizedDegree K k]
  exact congrArg Multiplicative.toAdd hk
 
theorem normalizedDegree_ker (D : DegreeData G)
    (K : FiniteResidueAbstractField D) :
    (D.normalizedDegree K).toMonoidHom.ker = D.fieldInertiaWithin K.field := by
  ext k
  constructor
  · intro hk
    change D.degree k.1 = 1
    apply Multiplicative.ext
    rw [← D.residueDegree_nsmul_normalizedDegree K k]
    change (K.residueDegree : ℕ) • (D.normalizedDegree K k).toAdd = 0
    rw [show D.normalizedDegree K k = 1 from hk]
    simp
  · intro hk
    apply Multiplicative.ext
    apply zHatMulNat_injective K.residueDegree.property
    change (K.residueDegree : ℕ) • (D.normalizedDegree K k).toAdd =
      (K.residueDegree : ℕ) • (1 : ZHatMul).toAdd
    rw [D.residueDegree_nsmul_normalizedDegree K k]
    rw [show D.degree k.1 = 1 from hk]
    simp
end DegreeData
end
end ClassFormation
end

/- ClassFieldTheory.AbstractClassFieldTheory.Degree.FrobeniusLift -/
section
namespace ClassFormation
open CyclicCohomology
noncomputable section
universe u
variable {G : Type u} [Group G] [TopologicalSpace G]

theorem exists_positive_nsmul_one_sub_mem_of_index_ne_zero
    (H : AddSubgroup ZHat) (hH : H.index ≠ 0) (z : ZHat) :
    ∃ n : ℕ, 0 < n ∧ z - n • (1 : ZHat) ∈ H := by
  let m := H.index
  have hm : 0 < m := Nat.pos_of_ne_zero hH
  let r : ZMod m := zHatReduction m hm z
  let n : ℕ := r.val + m
  refine ⟨n, Nat.add_pos_right r.val hm, ?_⟩
  rw [zHatAddSubgroup_eq_mulNat_range_of_index_ne_zero H hH,
    zHatMulNat_range_eq_ker_reduction m hm]
  change zHatReduction m hm (z - n • (1 : ZHat)) = 0
  rw [map_sub, map_nsmul]
  have hredOne : zHatReduction m hm (1 : ZHat) = 1 :=
    rfl
  rw [hredOne]
  change zHatReduction m hm z - n • (1 : ZMod m) = 0
  rw [nsmul_eq_mul, mul_one]
  change r - (n : ZMod m) = 0
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hn : (n : ZMod m) = r := by
    change ((r.val + m : ℕ) : ZMod m) = r
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
  rw [hn, sub_self]
namespace DegreeData
 
def extensionInertiaWithin (D : DegreeData G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup) : Subgroup K.toSubgroup :=
  extensionSubgroup K L hLK ⊓ D.fieldInertiaWithin K

instance extensionInertiaWithin_normal (D : DegreeData G)
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hLnormal : (extensionSubgroup K L hLK).Normal] :
    (D.extensionInertiaWithin K L hLK).Normal := by
  rw [extensionInertiaWithin]
  infer_instance
private theorem extensionInertiaWithin_le_normalizedDegree_ker
    (D : DegreeData G) (K : FiniteResidueAbstractField D)
    (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup) :
    D.extensionInertiaWithin K.field L hLK ≤
      (D.normalizedDegree K).toMonoidHom.ker := by
  intro x hx
  rw [D.normalizedDegree_ker K]
  exact hx.2
 
def extensionNormalizedDegree (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal] :
    (K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK) →* ZHatMul :=
  QuotientGroup.lift (D.extensionInertiaWithin K.field L hLK)
    (D.normalizedDegree K).toMonoidHom
    (D.extensionInertiaWithin_le_normalizedDegree_ker K L hLK)

@[simp]
theorem extensionNormalizedDegree_mk (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (k : K.field.toSubgroup) :
    D.extensionNormalizedDegree K L hLK (QuotientGroup.mk k) =
      D.normalizedDegree K k :=
  rfl
 
def extensionRestriction (D : DegreeData G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hLnormal : (extensionSubgroup K L hLK).Normal] :
    (K.toSubgroup ⧸ D.extensionInertiaWithin K L hLK) →*
      (K.toSubgroup ⧸ extensionSubgroup K L hLK) :=
  QuotientGroup.map (D.extensionInertiaWithin K L hLK)
    (extensionSubgroup K L hLK) (MonoidHom.id K.toSubgroup) inf_le_left

@[simp]
theorem extensionRestriction_mk (D : DegreeData G)
    (K L : ClosedSubgroup G) (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hLnormal : (extensionSubgroup K L hLK).Normal]
    (k : K.toSubgroup) :
    D.extensionRestriction K L hLK (QuotientGroup.mk k) =
      QuotientGroup.mk k :=
  rfl

def FrobeniusElements (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal] : Type u :=
  {σ : K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK //
    ∃ n : ℕ, 0 < n ∧
      D.extensionNormalizedDegree K L hLK σ =
        (Multiplicative.ofAdd (1 : ZHat)) ^ n}
 
def frobeniusRestriction (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal] :
    D.FrobeniusElements K L hLK →
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK) :=
  fun σ => D.extensionRestriction K.field L hLK σ.1
private def normalizedExtensionImageAdd (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup) : AddSubgroup ZHat :=
  Subgroup.toAddSubgroup'
    ((extensionSubgroup K.field L hLK).map
      (D.normalizedDegree K).toMonoidHom)
private theorem normalizedExtensionImageAdd_index_ne_zero
    (D : DegreeData G) (K : FiniteResidueAbstractField D)
    (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)] :
    (D.normalizedExtensionImageAdd K L hLK).index ≠ 0 := by
  let E := extensionSubgroup K.field L hLK
  let dK := (D.normalizedDegree K).toMonoidHom
  let H := E.map dK
  have hE : E ≤ H.comap dK := Subgroup.le_comap_map dK E
  have hdvd : (H.comap dK).index ∣ E.index :=
    Subgroup.index_dvd_of_le hE
  have hcomap : (H.comap dK).index = H.index :=
    Subgroup.index_comap_of_surjective H (D.normalizedDegree_surjective K)
  have hHdvd : H.index ∣ E.index := hcomap ▸ hdvd
  have hE0 : E.index ≠ 0 := E.index_ne_zero_of_finite
  have hH0 : H.index ≠ 0 := by
    intro hzero
    rw [hzero] at hHdvd
    exact hE0 (zero_dvd_iff.mp hHdvd)
  exact hH0

theorem frobeniusRestriction_surjective (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)] :
    Function.Surjective (D.frobeniusRestriction K L hLK) := by
  intro σ
  refine Quotient.inductionOn' σ ?_
  intro s
  let H := D.normalizedExtensionImageAdd K L hLK
  have hH0 : H.index ≠ 0 :=
    D.normalizedExtensionImageAdd_index_ne_zero K L hLK
  obtain ⟨n, hn, hmem⟩ :=
    exists_positive_nsmul_one_sub_mem_of_index_ne_zero H hH0
      (D.normalizedDegree K s).toAdd
  have hneg : n • (1 : ZHat) - (D.normalizedDegree K s).toAdd ∈ H := by
    simpa [sub_eq_add_neg, add_comm] using H.neg_mem hmem
  change Multiplicative.ofAdd
      (n • (1 : ZHat) - (D.normalizedDegree K s).toAdd) ∈
    (extensionSubgroup K.field L hLK).map
      (D.normalizedDegree K).toMonoidHom at hneg
  obtain ⟨l, hlE, hdl⟩ := hneg
  let t : K.field.toSubgroup := s * l
  let q : K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK :=
    QuotientGroup.mk t
  have hdq : D.extensionNormalizedDegree K L hLK q =
      (Multiplicative.ofAdd (1 : ZHat)) ^ n := by
    apply Multiplicative.ext
    change (D.normalizedDegree K (s * l)).toAdd =
      n • (1 : ZHat)
    rw [map_mul]
    change (D.normalizedDegree K s).toAdd +
        (D.normalizedDegree K l).toAdd = n • (1 : ZHat)
    have hdl' := congrArg Multiplicative.toAdd hdl
    change (D.normalizedDegree K l).toAdd =
      n • (1 : ZHat) - (D.normalizedDegree K s).toAdd at hdl'
    rw [hdl']
    abel
  let qF : D.FrobeniusElements K L hLK := ⟨q, n, hn, hdq⟩
  refine ⟨qF, ?_⟩
  change QuotientGroup.mk (s * l) = QuotientGroup.mk s
  apply QuotientGroup.eq.mpr
  change (s * l)⁻¹ * s ∈ extensionSubgroup K.field L hLK
  simpa [mul_inv_rev, mul_assoc] using
    (extensionSubgroup K.field L hLK).inv_mem hlE
end DegreeData
end
end ClassFormation
end

/- ClassFieldTheory.AbstractClassFieldTheory.Degree.FrobeniusFixedField -/
section
namespace ClassFormation
open CyclicCohomology
noncomputable section
universe u
variable {G : Type u} [Group G] [TopologicalSpace G]

private def continuousQuotientLift
    {A : Type*} {B : Type*} [Group A] [TopologicalSpace A]
    [Group B] [TopologicalSpace B]
    (N : Subgroup A) [N.Normal] (f : A →ₜ* B)
    (hN : N ≤ f.toMonoidHom.ker) : A ⧸ N →ₜ* B := by
  let φ : A ⧸ N →* B := QuotientGroup.lift N f.toMonoidHom hN
  have hcomp : Continuous (fun x : A => φ (QuotientGroup.mk' N x)) := by
    simpa [φ, QuotientGroup.lift_mk'] using f.continuous_toFun
  exact
    { toMonoidHom := φ
      continuous_toFun :=
        (QuotientGroup.isQuotientMap_mk (G := A) (N := N)).continuous_iff.2 hcomp }
 
private def continuousSubgroupSubtype
    {A : Type*} [Group A] [TopologicalSpace A]
    (H : Subgroup A) : H →ₜ* A where
  toMonoidHom := H.subtype
  continuous_toFun := continuous_subtype_val
 
def zHatPowNat (n : ℕ) : ZHatMul →ₜ* ZHatMul where
  toFun z := Multiplicative.ofAdd (zHatMulNat n z.toAdd)
  map_one' := by
    apply Multiplicative.ext
    simp [zHatMulNat]
  map_mul' x y := by
    apply Multiplicative.ext
    exact nsmul_add x.toAdd y.toAdd n
  continuous_toFun := map_continuous (zHatMulNat n)
 
@[simp]
theorem zHatPowNat_one (n : ℕ) :
    zHatPowNat n
        (Multiplicative.ofAdd (1 : ZHat)) =
      (Multiplicative.ofAdd (1 : ZHat)) ^ n := by
  apply Multiplicative.ext
  rfl
namespace DegreeData
 
def frobeniusExponent (D : DegreeData G) (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) : ℕ :=
  Exists.choose σ.2
 
theorem frobeniusExponent_pos (D : DegreeData G) (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    0 < D.frobeniusExponent K L hLK σ :=
  (Exists.choose_spec σ.2).1
 
theorem extensionNormalizedDegree_frobenius_eq_pow (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    D.extensionNormalizedDegree K L hLK σ.1 =
      (Multiplicative.ofAdd (1 : ZHat)) ^
          D.frobeniusExponent K L hLK σ :=
  (Exists.choose_spec σ.2).2
 
def extensionNormalizedDegreeContinuous (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal] :
    (K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK) →ₜ* ZHatMul :=
  { toMonoidHom := D.extensionNormalizedDegree K L hLK
    continuous_toFun :=
      (continuousQuotientLift (D.extensionInertiaWithin K.field L hLK)
        (D.normalizedDegree K)
        (by
          intro x hx
          rw [D.normalizedDegree_ker K]
          exact hx.2)).continuous_toFun }
 
@[simp]
theorem extensionNormalizedDegreeContinuous_apply (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (x : K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK) :
    D.extensionNormalizedDegreeContinuous K L hLK x =
      D.extensionNormalizedDegree K L hLK x :=
  rfl
 
theorem extensionNormalizedDegreeContinuous_surjective (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal] :
    Function.Surjective
      (D.extensionNormalizedDegreeContinuous K L hLK) := by
  intro z
  obtain ⟨k, hk⟩ := D.normalizedDegree_surjective K z
  refine ⟨QuotientGroup.mk k, ?_⟩
  simpa using hk

def extensionDegreeKernelRestriction (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal] :
    (D.extensionNormalizedDegreeContinuous K L hLK).toMonoidHom.ker →*
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK) :=
  (D.extensionRestriction K.field L hLK).comp
    (D.extensionNormalizedDegreeContinuous K L hLK).toMonoidHom.ker.subtype
 
theorem extensionDegreeKernelRestriction_injective (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal] :
    Function.Injective
      (D.extensionDegreeKernelRestriction K L hLK) := by
  intro a b hab
  let c := (a.1 : K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK)⁻¹ * b.1
  have hcRestriction : D.extensionRestriction K.field L hLK c = 1 := by
    dsimp [c]
    rw [map_mul, map_inv]
    change (D.extensionDegreeKernelRestriction K L hLK a)⁻¹ *
        D.extensionDegreeKernelRestriction K L hLK b = 1
    rw [hab, inv_mul_cancel]
  have hcDegree :
      D.extensionNormalizedDegreeContinuous K L hLK c = 1 := by
    dsimp [c]
    rw [map_mul, map_inv]
    change (D.extensionNormalizedDegreeContinuous K L hLK a.1)⁻¹ *
        D.extensionNormalizedDegreeContinuous K L hLK b.1 = 1
    have ha : D.extensionNormalizedDegreeContinuous K L hLK a.1 = 1 := a.2
    have hb : D.extensionNormalizedDegreeContinuous K L hLK b.1 = 1 := b.2
    rw [ha, hb, inv_one, one_mul]
  obtain ⟨k, hk⟩ := QuotientGroup.mk'_surjective
    (D.extensionInertiaWithin K.field L hLK) c
  have hkE : k ∈ extensionSubgroup K.field L hLK := by
    apply (QuotientGroup.eq_one_iff k).mp
    rw [← hk] at hcRestriction
    simpa using hcRestriction
  have hkI : k ∈ D.fieldInertiaWithin K.field := by
    rw [← D.normalizedDegree_ker K]
    change D.normalizedDegree K k = 1
    rw [← hk] at hcDegree
    simpa using hcDegree
  have hkc : k ∈ D.extensionInertiaWithin K.field L hLK :=
    ⟨hkE, hkI⟩
  have hcOne : c = 1 := by
    rw [← hk]
    exact (QuotientGroup.eq_one_iff k).mpr hkc
  apply Subtype.ext
  exact inv_mul_eq_one.mp hcOne
 
theorem extensionInertiaWithin_isClosed (D : DegreeData G)
    [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup) :
    IsClosed (D.extensionInertiaWithin K.field L hLK : Set K.field.toSubgroup) := by
  have hE : IsClosed (extensionSubgroup K.field L hLK : Set K.field.toSubgroup) := by
    change IsClosed ((fun x : K.field.toSubgroup => (x : G)) ⁻¹' (L : Set G))
    exact L.isClosed'.preimage continuous_subtype_val
  have hI : IsClosed (D.fieldInertiaWithin K.field : Set K.field.toSubgroup) := by
    let : T2Space ZHatMul := by
      change T2Space ZHat
      infer_instance
    change IsClosed {x : K.field.toSubgroup | D.degree x.1 = 1}
    exact isClosed_eq
      (D.restrictedDegree K.field).continuous_toFun continuous_const
  change IsClosed
    ((extensionSubgroup K.field L hLK ⊓ D.fieldInertiaWithin K.field) : Set K.field.toSubgroup)
  exact hE.inter hI

def frobeniusClosure (D : DegreeData G) [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    ClosedSubgroup
      (K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK) :=
  closedSubgroupGenerated
    (Set.range (fun _ : Unit => σ.1))
 
def frobeniusInClosure (D : DegreeData G) [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    D.frobeniusClosure K L hLK σ :=
  closedSubgroupGeneratedMap (fun _ : Unit => σ.1) ()
 
instance frobeniusClosure_isTopologicalGroup
    (D : DegreeData G) [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    IsTopologicalGroup (D.frobeniusClosure K L hLK σ) := by
  change IsTopologicalGroup
    ↑((D.frobeniusClosure K L hLK σ).toSubgroup)
  infer_instance
 
theorem frobeniusInClosure_topologicallyGenerates
    (D : DegreeData G) [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    TopologicallyGenerates
      ({D.frobeniusInClosure K L hLK σ} : Set
        (D.frobeniusClosure K L hLK σ)) := by
  let φ : Unit →
      (K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK) :=
    fun _ => σ.1
  have hgen := closedSubgroupGeneratedMap_topologicallyGenerates φ
  have hrange : Set.range (closedSubgroupGeneratedMap φ) =
      ({closedSubgroupGeneratedMap φ ()} : Set
        (closedSubgroupGenerated (Set.range φ))) := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, rfl⟩
      cases u
      rfl
    · intro hx
      exact ⟨(), hx.symm⟩
  rw [hrange] at hgen
  change TopologicallyGenerates
    ({closedSubgroupGeneratedMap φ ()} : Set
      (closedSubgroupGenerated (Set.range φ) : Subgroup _))
  exact hgen
 
def frobeniusClosureDegree (D : DegreeData G) [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    D.frobeniusClosure K L hLK σ →ₜ* ZHatMul :=
  (D.extensionNormalizedDegreeContinuous K L hLK).comp
    (continuousSubgroupSubtype
      (D.frobeniusClosure K L hLK σ).toSubgroup)
 
@[simp]
theorem frobeniusClosureDegree_generator (D : DegreeData G)
    [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    D.frobeniusClosureDegree K L hLK σ
        (D.frobeniusInClosure K L hLK σ) =
      (Multiplicative.ofAdd (1 : ZHat)) ^
          D.frobeniusExponent K L hLK σ := by
  change D.extensionNormalizedDegree K L hLK
      (D.frobeniusInClosure K L hLK σ).1 =
    (Multiplicative.ofAdd (1 : ZHat)) ^
      D.frobeniusExponent K L hLK σ
  have hval :
      (D.frobeniusInClosure K L hLK σ).1 = σ.1 := rfl
  rw [hval]
  exact D.extensionNormalizedDegree_frobenius_eq_pow K L hLK σ

theorem frobeniusClosureDegree_range (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    (D.frobeniusClosureDegree K L hLK σ).toMonoidHom.range =
      AddSubgroup.toSubgroup
        ((zHatMulNat (D.frobeniusExponent K L hLK σ)).toAddMonoidHom.range) := by
  let : CompactSpace K.field.toSubgroup := by
    change CompactSpace K.field
    infer_instance
  let Γ := D.frobeniusClosure K L hLK σ
  let x : Γ := D.frobeniusInClosure K L hLK σ
  let f : Γ →ₜ* ZHatMul :=
    D.frobeniusClosureDegree K L hLK σ
  let n := D.frobeniusExponent K L hLK σ
  let R : Subgroup ZHatMul :=
    AddSubgroup.toSubgroup ((zHatMulNat n).toAddMonoidHom.range)
  have hn : 0 < n := D.frobeniusExponent_pos K L hLK σ
  have hxgen : TopologicallyGenerates ({x} : Set Γ) := by
    simpa [Γ, x] using
      D.frobeniusInClosure_topologicallyGenerates K L hLK σ
  have hfx : f x =
      (Multiplicative.ofAdd (1 : ZHat)) ^ n := by
    change D.frobeniusClosureDegree K L hLK σ
        (D.frobeniusInClosure K L hLK σ) =
      (Multiplicative.ofAdd (1 : ZHat)) ^
          D.frobeniusExponent K L hLK σ
    exact D.frobeniusClosureDegree_generator K L hLK σ
  have hRclosed : IsClosed (R : Set ZHatMul) := by
    exact isClosed_zHatMulNat_range n
  have hclosed_le_R :
      (closedSubgroupGenerated ({f x} : Set ZHatMul) : Subgroup ZHatMul) ≤ R := by
    apply Subgroup.topologicalClosure_minimal
    · rw [Subgroup.closure_le]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst y
      rw [hfx]
      change n • (1 : ZHat) ∈
        (zHatMulNat n).toAddMonoidHom.range
      exact ⟨(1 : ZHat), rfl⟩
    · exact hRclosed
  apply le_antisymm
  · rintro y ⟨a, rfl⟩
    have ha : a ∈
        (closedSubgroupGenerated ({x} : Set Γ) : Subgroup Γ) := by
      rw [show (closedSubgroupGenerated ({x} : Set Γ) : Subgroup Γ) = ⊤ by
        simpa [TopologicallyGenerates, closedSubgroupGenerated] using hxgen]
      trivial
    exact hclosed_le_R
      (map_mem_closedSubgroupGenerated_singleton f x ha)
  · intro y hy
    change y.toAdd ∈ (zHatMulNat n).toAddMonoidHom.range at hy
    obtain ⟨z, hz⟩ := hy
    have hzgen : z ∈
        (closedSubgroupGenerated
          ({Multiplicative.ofAdd (1 : ZHat)} : Set ZHatMul) :
          Subgroup ZHatMul) := by
      rw [show (closedSubgroupGenerated
          ({Multiplicative.ofAdd (1 : ZHat)} : Set ZHatMul) :
          Subgroup ZHatMul) = ⊤ by
        simpa [TopologicallyGenerates, closedSubgroupGenerated] using
          zHatOne_topologicallyGenerates]
      trivial
    have hmap := map_mem_closedSubgroupGenerated_singleton
      (zHatPowNat n)
      (Multiplicative.ofAdd (1 : ZHat)) hzgen
    have hclosed_le_range :
        (closedSubgroupGenerated
          ({(Multiplicative.ofAdd (1 : ZHat)) ^ n} : Set ZHatMul) :
          Subgroup ZHatMul) ≤ f.toMonoidHom.range := by
      apply Subgroup.topologicalClosure_minimal
      · rw [Subgroup.closure_le]
        intro w hw
        rw [Set.mem_singleton_iff] at hw
        subst w
        exact ⟨x, hfx⟩
      · have hcompact : IsCompact (Set.range f) :=
          isCompact_range f.continuous_toFun
        have hrange : Set.range f = (f.toMonoidHom.range : Set ZHatMul) := by
          ext w
          constructor <;> rintro ⟨a, rfl⟩ <;> exact ⟨a, rfl⟩
        let : T2Space ZHatMul := by
          change T2Space ZHat
          infer_instance
        exact (hrange ▸ hcompact).isClosed
    have hzmap : zHatPowNat n z ∈ f.toMonoidHom.range := by
      apply hclosed_le_range
      simpa using hmap
    have hzy : zHatPowNat n z = y := by
      apply Multiplicative.ext
      exact hz
    exact hzy ▸ hzmap

theorem frobeniusFixedField_finiteIndex (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (σ : D.FrobeniusElements K L hLK) :
    Finite
      ((K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK) ⧸
        (D.frobeniusClosure K L hLK σ).toSubgroup) := by
  let Q := K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK
  let Γ : Subgroup Q :=
    (D.frobeniusClosure K L hLK σ).toSubgroup
  let dQ : Q →ₜ* ZHatMul :=
    D.extensionNormalizedDegreeContinuous K L hLK
  have hΓmap : Γ.map dQ.toMonoidHom =
      (D.frobeniusClosureDegree K L hLK σ).toMonoidHom.range := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, hq⟩, rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨q.1, q.2, rfl⟩
  have htopmap : (Subgroup.map dQ.toMonoidHom (⊤ : Subgroup Q)) = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨q, rfl⟩ :=
      D.extensionNormalizedDegreeContinuous_surjective K L hLK z
    exact ⟨q, trivial, rfl⟩
  have himage : (Γ.map dQ.toMonoidHom).relIndex
      ((⊤ : Subgroup Q).map dQ.toMonoidHom) ≠ 0 := by
    rw [hΓmap, htopmap, Subgroup.relIndex_top_right,
      D.frobeniusClosureDegree_range K L hLK σ,
      AddSubgroup.index_toSubgroup,
      zHatMulNat_range_index _
        (D.frobeniusExponent_pos K L hLK σ)]
    exact (D.frobeniusExponent_pos K L hLK σ).ne'
  let j := D.extensionDegreeKernelRestriction K L hLK
  let : Finite dQ.toMonoidHom.ker :=
    Finite.of_injective j
      (D.extensionDegreeKernelRestriction_injective K L hLK)
  let T : Subgroup Q := (⊤ : Subgroup Q) ⊓ dQ.toMonoidHom.ker
  let toKer : T → dQ.toMonoidHom.ker :=
    fun t => ⟨t.1, t.2.2⟩
  let : Finite T := Finite.of_injective toKer (by
    intro a b hab
    apply Subtype.ext
    exact congrArg (fun x : dQ.toMonoidHom.ker => x.1) hab)
  have hkernel : (Γ ⊓ dQ.toMonoidHom.ker).relIndex
      ((⊤ : Subgroup Q) ⊓ dQ.toMonoidHom.ker) ≠ 0 := by
    rw [Subgroup.relIndex]
    change ((Γ ⊓ dQ.toMonoidHom.ker).subgroupOf T).index ≠ 0
    exact Subgroup.index_ne_zero_of_finite
  have hrel : Γ.relIndex (⊤ : Subgroup Q) ≠ 0 := by
    rw [relIndex_eq_map_relIndex_mul_inf_ker_relIndex
      dQ.toMonoidHom le_top]
    exact Nat.mul_ne_zero himage hkernel
  apply (Subgroup.index_ne_zero_iff_finite).mp
  simpa [Γ, Q, Subgroup.relIndex_top_right] using hrel
end DegreeData
end
end ClassFormation
end

/- GaloisCohomology.Kummer.Abstract.KummerDelta -/
section
namespace KummerTheory
open CyclicCohomology
noncomputable section
variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

def ambientFixedAddSubgroup (A : Rep ℤ G) (H : ClosedSubgroup G) :
    AddSubgroup A.V := by
  exact
    { carrier := {a | ∀ h : H.toSubgroup, A.ρ h.1 a = a}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb h
        rw [map_add, ha h, hb h]
      neg_mem' := by
        intro a ha h
        rw [map_neg, ha h] }
end
end KummerTheory
end

/- ClassFieldTheory.AbstractClassFieldTheory.Degree.Norm -/
section
namespace ClassFormation
open KummerTheory
open CyclicCohomology
noncomputable section
open scoped BigOperators
variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

def relativeCosetAction
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (a : ambientFixedAddSubgroup A L)
    (q : K.toSubgroup ⧸ extensionSubgroup K L hLK) : A.V :=
  Quotient.liftOn' q (fun k : K.toSubgroup => A.ρ k.1 a.1) (by
    intro x y hxy
    have hmem : x⁻¹ * y ∈ extensionSubgroup K L hLK :=
      QuotientGroup.leftRel_apply.mp hxy
    let l : L.toSubgroup := ⟨(x⁻¹ * y).1, hmem⟩
    have hy : y = x * ⟨l.1, hLK l.2⟩ := by
      apply Subtype.ext
      simp [l]
    rw [hy]
    change A.ρ x.1 a.1 = A.ρ (x.1 * l.1) a.1
    rw [map_mul]
    change A.ρ x.1 a.1 = A.ρ x.1 (A.ρ l.1 a.1)
    rw [a.2 l])
 
@[simp]
theorem relativeCosetAction_mk
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (a : ambientFixedAddSubgroup A L) (k : K.toSubgroup) :
    relativeCosetAction A K L hLK a (QuotientGroup.mk k) = A.ρ k.1 a.1 :=
  rfl
 
def leftMulCosetEquiv {G : Type*} [Group G]
    (H : Subgroup G) (g : G) : (G ⧸ H) ≃ (G ⧸ H) where
  toFun q := g • q
  invFun q := g⁻¹ • q
  left_inv q := by simp
  right_inv q := by simp
 
@[simp] theorem leftMulCosetEquiv_mk {G : Type*} [Group G]
    (H : Subgroup G) (g x : G) :
    leftMulCosetEquiv H g (QuotientGroup.mk x) = QuotientGroup.mk (g * x) :=
  rfl
 
def relativeNormValue
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (a : ambientFixedAddSubgroup A L) : A.V := by
  letI := Fintype.ofFinite (K.toSubgroup ⧸ extensionSubgroup K L hLK)
  exact ∑ q, relativeCosetAction A K L hLK a q
 
theorem relativeCosetAction_add
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (a b : ambientFixedAddSubgroup A L)
    (q : K.toSubgroup ⧸ extensionSubgroup K L hLK) :
    relativeCosetAction A K L hLK (a + b) q =
      relativeCosetAction A K L hLK a q +
        relativeCosetAction A K L hLK b q := by
  refine Quotient.inductionOn' q ?_
  intro k
  simp only [relativeCosetAction_mk]
  exact map_add (A.ρ k.1) a.1 b.1
 
@[simp]
theorem relativeCosetAction_zero
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (q : K.toSubgroup ⧸ extensionSubgroup K L hLK) :
    relativeCosetAction A K L hLK 0 q = 0 := by
  refine Quotient.inductionOn' q ?_
  intro k
  simp only [relativeCosetAction_mk]
  exact map_zero (A.ρ k.1)
 
theorem relativeNormValue_fixed
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (a : ambientFixedAddSubgroup A L) (k : K.toSubgroup) :
    A.ρ k.1 (relativeNormValue A K L hLK a) =
      relativeNormValue A K L hLK a := by
  let := Fintype.ofFinite (K.toSubgroup ⧸ extensionSubgroup K L hLK)
  have hterm : ∀ q : K.toSubgroup ⧸ extensionSubgroup K L hLK,
      A.ρ k.1 (relativeCosetAction A K L hLK a q) =
        relativeCosetAction A K L hLK a
          (leftMulCosetEquiv (extensionSubgroup K L hLK) k q) := by
    intro q
    refine Quotient.inductionOn' q ?_
    intro x
    simp only [relativeCosetAction_mk, leftMulCosetEquiv_mk]
    change A.ρ k.1 (A.ρ x.1 a.1) = A.ρ (k.1 * x.1) a.1
    rw [map_mul]
    rfl
  rw [relativeNormValue]
  simp_rw [map_sum, hterm]
  exact (leftMulCosetEquiv (extensionSubgroup K L hLK) k).sum_comp
    (relativeCosetAction A K L hLK a)

def relativeNorm
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)] :
    ambientFixedAddSubgroup A L →+ ambientFixedAddSubgroup A K where
  toFun a := ⟨relativeNormValue A K L hLK a,
    relativeNormValue_fixed A K L hLK a⟩
  map_zero' := by
    apply Subtype.ext
    let := Fintype.ofFinite (K.toSubgroup ⧸ extensionSubgroup K L hLK)
    simp [relativeNormValue]
  map_add' a b := by
    apply Subtype.ext
    let := Fintype.ofFinite (K.toSubgroup ⧸ extensionSubgroup K L hLK)
    simp only [AddSubgroup.coe_add, relativeNormValue]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    exact relativeCosetAction_add A K L hLK a b q
 
@[simp]
theorem relativeNorm_apply_coe
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (a : ambientFixedAddSubgroup A L) :
    ((relativeNorm A K L hLK a : ambientFixedAddSubgroup A K) : A.V) =
      relativeNormValue A K L hLK a :=
  rfl
end
end ClassFormation
end

/- ClassFieldTheory.AbstractClassFieldTheory.Degree.Valuation -/
section
namespace ClassFormation
open KummerTheory
open CyclicCohomology
noncomputable section
universe u
variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
 
def normToBase (A : Rep ℤ G) (K : ClosedSubgroup G)
    [Finite ((baseField G).toSubgroup ⧸
      extensionSubgroup (baseField G) K (le_baseField K))] :
    ambientFixedAddSubgroup A K →+
      ambientFixedAddSubgroup A (baseField G) :=
  relativeNorm A (baseField G) K (le_baseField K)
 
def nsmulOnAddSubgroup (Z : AddSubgroup ZHat) (n : ℕ) : Z →+ Z where
  toFun z := ⟨n • z.1, Z.nsmul_mem z.2 n⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp
 
def nsmulWithin (Z : AddSubgroup ZHat) (n : ℕ) : AddSubgroup Z :=
  (nsmulOnAddSubgroup Z n).range
 
def nsmulImage (Z : AddSubgroup ZHat) (n : ℕ) : AddSubgroup ZHat :=
  Z.map
    { toFun := fun z : ZHat => n • z
      map_zero' := nsmul_zero n
      map_add' := fun x y => nsmul_add x y n }
 
def valueGroupReduction (Z : AddSubgroup ZHat) (n : ℕ) (hn : 0 < n) :
    Z →+ ZMod n :=
  (zHatReduction n hn).toAddMonoidHom.comp Z.subtype

def canonicalValueQuotientMap (Z : AddSubgroup ZHat)
    (n : ℕ) (hn : 0 < n) : (Z ⧸ nsmulWithin Z n) →+ ZMod n :=
  QuotientAddGroup.lift (nsmulWithin Z n) (valueGroupReduction Z n hn) (by
    rintro _ ⟨z, rfl⟩
    change zHatReduction n hn (n • (z : ZHat)) = 0
    rw [map_nsmul]
    simp [nsmul_eq_mul])

structure ValuationData (D : DegreeData G) (A : Rep ℤ G) where
   
  toAddMonoidHom : ambientFixedAddSubgroup A (baseField G) →+ ZHat
   
  integers_mem : ∀ m : ℤ,
    (Int.castRingHom ZHat) m ∈
      toAddMonoidHom.range
   
  canonical_value_quotient_bijective : ∀ (n : ℕ) (hn : 0 < n),
    Function.Bijective
      (canonicalValueQuotientMap toAddMonoidHom.range n hn)
   
  norm_range : ∀ K : FiniteAbstractField G,
    (toAddMonoidHom.comp (normToBase A K.field)).range =
      nsmulImage toAddMonoidHom.range (K.residueDegree D : ℕ)
namespace ValuationData
variable {D : DegreeData G} {A : Rep ℤ G}
 
def valueGroup (v : ValuationData D A) : AddSubgroup ZHat :=
  v.toAddMonoidHom.range
 
def normCompositeAt (v : ValuationData D A) (K : FiniteAbstractField G) :
    ambientFixedAddSubgroup A K.field →+ ZHat :=
  v.toAddMonoidHom.comp (normToBase A K.field)
 
theorem normCompositeAt_range (v : ValuationData D A) (K : FiniteAbstractField G) :
    (v.normCompositeAt K).range =
      nsmulImage v.valueGroup (K.residueDegree D : ℕ) :=
  v.norm_range K
 
def normCompositeAtInResidueImage (v : ValuationData D A)
    (K : FiniteAbstractField G) :
    ambientFixedAddSubgroup A K.field →+
      (zHatMulNat (K.residueDegree D : ℕ)).toAddMonoidHom.range where
  toFun a := ⟨v.normCompositeAt K a, by
    have ha : v.normCompositeAt K a ∈ (v.normCompositeAt K).range := ⟨a, rfl⟩
    rw [v.normCompositeAt_range K] at ha
    obtain ⟨z, _hz, hz⟩ := ha
    exact ⟨z, hz⟩⟩
  map_zero' := by ext; simp [normCompositeAt]
  map_add' x y := by
    apply Subtype.ext
    exact map_add (v.normCompositeAt K) x y
 
def dividedAt (v : ValuationData D A) (K : FiniteAbstractField G) :
    ambientFixedAddSubgroup A K.field →+ ZHat :=
  (zHatDivide (K.residueDegree D : ℕ)
    (K.residueDegree D).property).toAddMonoidHom.comp
      (v.normCompositeAtInResidueImage K)

theorem residueDegree_nsmul_dividedAt (v : ValuationData D A)
    (K : FiniteAbstractField G)
    (a : ambientFixedAddSubgroup A K.field) :
    (K.residueDegree D : ℕ) • v.dividedAt K a = v.normCompositeAt K a := by
  exact zHatMulNat_zHatDivide (K.residueDegree D : ℕ)
    (K.residueDegree D).property
    (v.normCompositeAtInResidueImage K a)
 
theorem dividedAt_mem_valueGroup (v : ValuationData D A)
    (K : FiniteAbstractField G)
    (a : ambientFixedAddSubgroup A K.field) :
    v.dividedAt K a ∈ v.valueGroup := by
  have ha : v.normCompositeAt K a ∈ (v.normCompositeAt K).range := ⟨a, rfl⟩
  rw [v.normCompositeAt_range K] at ha
  obtain ⟨z, hzZ, hz⟩ := ha
  have hzSubtype : v.normCompositeAtInResidueImage K a =
      ⟨zHatMulNat (K.residueDegree D : ℕ) z, ⟨z, rfl⟩⟩ := by
    apply Subtype.ext
    change v.normCompositeAt K a =
      zHatMulNat (K.residueDegree D : ℕ) z
    exact hz.symm
  change zHatDivide (K.residueDegree D : ℕ)
      (K.residueDegree D).property
        (v.normCompositeAtInResidueImage K a) ∈ v.valueGroup
  rw [hzSubtype]
  exact (zHatDivide_zHatMulNat (K.residueDegree D : ℕ)
    (K.residueDegree D).property z).symm ▸ hzZ

def valuationAt (v : ValuationData D A) (K : FiniteAbstractField G) :
    ambientFixedAddSubgroup A K.field →+ v.valueGroup :=
  (v.dividedAt K).codRestrict v.valueGroup (fun a => v.dividedAt_mem_valueGroup K a)

theorem normalizedValuation_surjective (v : ValuationData D A)
    (K : FiniteAbstractField G) :
    Function.Surjective (v.valuationAt K) := by
  intro z
  have hzImage : (K.residueDegree D : ℕ) • z.1 ∈
      nsmulImage v.valueGroup (K.residueDegree D : ℕ) :=
    ⟨z.1, z.2, rfl⟩
  rw [← v.normCompositeAt_range K] at hzImage
  obtain ⟨a, ha⟩ := hzImage
  refine ⟨a, ?_⟩
  apply Subtype.ext
  change zHatDivide (K.residueDegree D : ℕ)
      (K.residueDegree D).property
        (v.normCompositeAtInResidueImage K a) = z.1
  have hsub : v.normCompositeAtInResidueImage K a =
      ⟨zHatMulNat (K.residueDegree D : ℕ) z.1, ⟨z.1, rfl⟩⟩ := by
    apply Subtype.ext
    change v.normCompositeAt K a =
      zHatMulNat (K.residueDegree D : ℕ) z.1
    exact ha
  rw [hsub]
  exact zHatDivide_zHatMulNat (K.residueDegree D : ℕ)
    (K.residueDegree D).property z.1
end ValuationData
end
end ClassFormation
end

/- ClassFieldTheory.AbstractClassFieldTheory.Degree.NormLaws -/
section
namespace ClassFormation
open KummerTheory
open CyclicCohomology
noncomputable section
open scoped BigOperators Pointwise
variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
 
theorem relativeTowerQuotientFinite
    {G : Type*} [Group G] [TopologicalSpace G]
    (K L M : ClosedSubgroup G)
    (hML : M.toSubgroup ≤ L.toSubgroup)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    [Finite (L.toSubgroup ⧸ extensionSubgroup L M hML)] :
    Finite
      (K.toSubgroup ⧸ extensionSubgroup K M (hML.trans hLK)) :=
  Finite.of_equiv
    ((K.toSubgroup ⧸ extensionSubgroup K L hLK) ×
      (L.toSubgroup ⧸ extensionSubgroup L M hML))
    (Subgroup.quotientTowerEquiv hML hLK).symm
namespace DegreeData.FiniteTower
variable (T : DegreeData.FiniteTower G)
 
noncomputable def totalExtension : DegreeData.FiniteAbstractExtension G where
  toAbstractExtension := T.toTower.totalExtension
  finiteQuotient := relativeTowerQuotientFinite
    T.base T.middle T.top T.top_le_middle T.middle_le_base
 
instance totalQuotientFinite :
    Finite (T.base.toSubgroup ⧸
      extensionSubgroup T.base T.top
        (T.top_le_middle.trans T.middle_le_base)) :=
  T.totalExtension.finiteQuotient
end DegreeData.FiniteTower
private theorem relativeCosetAction_towerProductEquiv
    (A : Rep ℤ G) (K L M : ClosedSubgroup G)
    (hML : M.toSubgroup ≤ L.toSubgroup)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (a : ambientFixedAddSubgroup A M)
    (q : K.toSubgroup ⧸ extensionSubgroup K L hLK)
    (r : L.toSubgroup ⧸ extensionSubgroup L M hML) :
    relativeCosetAction A K M (hML.trans hLK) a
        ((Subgroup.quotientTowerEquiv hML hLK).symm (q, r)) =
      A.ρ (Quotient.out q).1 (relativeCosetAction A L M hML a r) := by
  refine Quotient.inductionOn' r ?_
  intro x
  have he : (Subgroup.quotientTowerEquiv hML hLK).symm
      (q, QuotientGroup.mk x) =
      QuotientGroup.mk (Quotient.out q * Subgroup.inclusion hLK x) := rfl
  rw [he, relativeCosetAction_mk, relativeCosetAction_mk]
  change A.ρ ((Quotient.out q).1 * x.1) a.1 =
    A.ρ (Quotient.out q).1 (A.ρ x.1 a.1)
  rw [map_mul]
  rfl
private theorem finiteTowerNormTransApplyAux
    (A : Rep ℤ G) (K L M : ClosedSubgroup G)
    (hML : M.toSubgroup ≤ L.toSubgroup)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    [Finite (L.toSubgroup ⧸ extensionSubgroup L M hML)]
    (a : ambientFixedAddSubgroup A M) :
    letI : Finite (K.toSubgroup ⧸ extensionSubgroup K M (hML.trans hLK)) :=
      relativeTowerQuotientFinite K L M hML hLK
    relativeNorm A K L hLK (relativeNorm A L M hML a) =
      relativeNorm A K M (hML.trans hLK) a := by
  apply Subtype.ext
  let := Fintype.ofFinite (K.toSubgroup ⧸ extensionSubgroup K L hLK)
  let := Fintype.ofFinite (L.toSubgroup ⧸ extensionSubgroup L M hML)
  let totalFintype : Fintype
      (K.toSubgroup ⧸ extensionSubgroup K M (hML.trans hLK)) :=
    Fintype.ofEquiv
      ((K.toSubgroup ⧸ extensionSubgroup K L hLK) ×
        (L.toSubgroup ⧸ extensionSubgroup L M hML))
      (Subgroup.quotientTowerEquiv hML hLK).symm
  have htotalFintype : Fintype.ofFinite
      (K.toSubgroup ⧸ extensionSubgroup K M (hML.trans hLK)) = totalFintype :=
    Subsingleton.elim _ _
  have houter : ∀ q : K.toSubgroup ⧸ extensionSubgroup K L hLK,
      relativeCosetAction A K L hLK (relativeNorm A L M hML a) q =
        A.ρ (Quotient.out q).1 (relativeNormValue A L M hML a) := by
    intro q
    calc
      relativeCosetAction A K L hLK (relativeNorm A L M hML a) q =
          relativeCosetAction A K L hLK (relativeNorm A L M hML a)
            (QuotientGroup.mk (Quotient.out q)) := by
              exact congrArg
                (relativeCosetAction A K L hLK (relativeNorm A L M hML a))
                (Quotient.out_eq' q).symm
      _ = A.ρ (Quotient.out q).1
          ((relativeNorm A L M hML a : ambientFixedAddSubgroup A L) : A.V) :=
        relativeCosetAction_mk A K L hLK (relativeNorm A L M hML a)
          (Quotient.out q)
      _ = A.ρ (Quotient.out q).1 (relativeNormValue A L M hML a) := by
        rw [relativeNorm_apply_coe]
  simp only [relativeNorm_apply_coe, relativeNormValue]
  rw [htotalFintype]
  rw [Finset.sum_congr rfl (fun q _ ↦ houter q)]
  simp only [relativeNormValue]
  simp_rw [map_sum]
  rw [← Fintype.sum_prod_type (f := fun p :
    (K.toSubgroup ⧸ extensionSubgroup K L hLK) ×
      (L.toSubgroup ⧸ extensionSubgroup L M hML) ↦
        A.ρ (Quotient.out p.1).1
          (relativeCosetAction A L M hML a p.2))]
  calc
    ∑ p : (K.toSubgroup ⧸ extensionSubgroup K L hLK) ×
        (L.toSubgroup ⧸ extensionSubgroup L M hML),
        A.ρ (Quotient.out p.1).1 (relativeCosetAction A L M hML a p.2) =
      ∑ p, relativeCosetAction A K M (hML.trans hLK) a
        ((Subgroup.quotientTowerEquiv hML hLK).symm p) := by
          apply Fintype.sum_congr
          intro p
          exact (relativeCosetAction_towerProductEquiv A K L M hML hLK a p.1 p.2).symm
    _ = ∑ q, relativeCosetAction A K M (hML.trans hLK) a q :=
      (Subgroup.quotientTowerEquiv hML hLK).symm.sum_comp
        (relativeCosetAction A K M (hML.trans hLK) a)
namespace DegreeData.FiniteTower
variable (T : DegreeData.FiniteTower G)

theorem norm_trans_apply (A : Rep ℤ G)
    (a : ambientFixedAddSubgroup A T.top) :
    relativeNorm A T.base T.middle T.middle_le_base
        (relativeNorm A T.middle T.top T.top_le_middle a) =
      relativeNorm A T.base T.top
        (T.top_le_middle.trans T.middle_le_base) a := by
  exact finiteTowerNormTransApplyAux A T.base T.middle T.top
    T.top_le_middle T.middle_le_base a
end DegreeData.FiniteTower
end
end ClassFormation
end

/- ClassFieldTheory.AbstractClassFieldTheory.Degree.PrimeElements -/
section
namespace ClassFormation
open KummerTheory
open CyclicCohomology
noncomputable section
variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
variable {D : DegreeData G} {A : Rep ℤ G}
namespace ValuationData
 
def oneValue (v : ValuationData D A) : v.valueGroup :=
  ⟨1, by
    obtain ⟨a, ha⟩ := v.integers_mem 1
    exact ⟨a, by simpa using ha⟩⟩
 
def IsPrimeElement (v : ValuationData D A) (K : FiniteAbstractField G)
    (π : ambientFixedAddSubgroup A K.field) : Prop :=
  v.valuationAt K π = v.oneValue
end ValuationData
end
end ClassFormation
end

/- ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.FrobeniusField -/
section
namespace ClassFormation
open CyclicCohomology
noncomputable section
variable {G : Type*} [Group G] [TopologicalSpace G]
namespace DegreeData

def frobeniusFixedSubgroupWithin (D : DegreeData G) [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) : Subgroup K.field.toSubgroup :=
  (D.frobeniusClosure K L hLK σ).toSubgroup.comap
    (QuotientGroup.mk' (D.extensionInertiaWithin K.field L hLK))

@[simp]
theorem mem_frobeniusFixedSubgroupWithin_iff (D : DegreeData G)
    [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) (k : K.field.toSubgroup) :
    k ∈ D.frobeniusFixedSubgroupWithin K L hLK σ ↔
      QuotientGroup.mk k ∈
        (D.frobeniusClosure K L hLK σ).toSubgroup :=
  Iff.rfl
 
theorem frobeniusFixedSubgroupWithin_isClosed (D : DegreeData G)
    [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    IsClosed
      (D.frobeniusFixedSubgroupWithin K L hLK σ : Set K.field.toSubgroup) := by
  change IsClosed
    ((QuotientGroup.mk' (D.extensionInertiaWithin K.field L hLK)) ⁻¹'
      ((D.frobeniusClosure K L hLK σ).toSubgroup : Set
        (K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK)))
  exact (D.frobeniusClosure K L hLK σ).isClosed'.preimage
    continuous_quotient_mk'

def frobeniusFixedField (D : DegreeData G) [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) : ClosedSubgroup G where
  toSubgroup :=
    (D.frobeniusFixedSubgroupWithin K L hLK σ).map
      K.field.toSubgroup.subtype
  isClosed' := by
    change IsClosed
      (Subtype.val ''
        (D.frobeniusFixedSubgroupWithin K L hLK σ : Set K.field.toSubgroup))
    exact K.field.isClosed'.isClosedEmbedding_subtypeVal.isClosedMap _
      (D.frobeniusFixedSubgroupWithin_isClosed K L hLK σ)
 
@[simp]
theorem mem_frobeniusFixedField_iff (D : DegreeData G)
    [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) (g : G) :
    g ∈ D.frobeniusFixedField K L hLK σ ↔
      ∃ k : K.field.toSubgroup,
        k ∈ D.frobeniusFixedSubgroupWithin K L hLK σ ∧ k.1 = g := by
  rfl
 
theorem frobeniusFixedField_le (D : DegreeData G) [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    (D.frobeniusFixedField K L hLK σ).toSubgroup ≤ K.field.toSubgroup := by
  rintro g ⟨k, _, rfl⟩
  exact k.2

theorem extensionSubgroup_frobeniusFixedField (D : DegreeData G)
    [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK) :
    extensionSubgroup K.field (D.frobeniusFixedField K L hLK σ)
        (D.frobeniusFixedField_le K L hLK σ) =
      D.frobeniusFixedSubgroupWithin K L hLK σ := by
  ext k
  change
    (k.1 ∈ D.frobeniusFixedField K L hLK σ) ↔
      k ∈ D.frobeniusFixedSubgroupWithin K L hLK σ
  rw [D.mem_frobeniusFixedField_iff K L hLK σ]
  constructor
  · rintro ⟨t, ht, htk⟩
    have : t = k := by
      apply Subtype.ext
      exact htk
    simpa [this] using ht
  · intro hk
    exact ⟨k, hk, rfl⟩
 
theorem frobeniusFixedField_finite (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (σ : D.FrobeniusElements K L hLK) :
    Finite
      (K.field.toSubgroup ⧸
        extensionSubgroup K.field (D.frobeniusFixedField K L hLK σ)
          (D.frobeniusFixedField_le K L hLK σ)) := by
  let N := D.extensionInertiaWithin K.field L hLK
  let Q := K.field.toSubgroup ⧸ N
  let Γ : Subgroup Q :=
    (D.frobeniusClosure K L hLK σ).toSubgroup
  let S : Subgroup K.field.toSubgroup :=
    D.frobeniusFixedSubgroupWithin K L hLK σ
  let : Finite (Q ⧸ Γ) := by
    simpa [Q, Γ, N] using
      D.frobeniusFixedField_finiteIndex K L hLK σ
  have hΓ : Γ.index ≠ 0 := Γ.index_ne_zero_of_finite
  have hS : S.index ≠ 0 := by
    rw [show S = Γ.comap (QuotientGroup.mk' N) by rfl]
    rw [Subgroup.index_comap_of_surjective Γ
      (QuotientGroup.mk'_surjective N)]
    exact hΓ
  apply Nat.finite_of_card_ne_zero
  change
    (extensionSubgroup K.field (D.frobeniusFixedField K L hLK σ)
      (D.frobeniusFixedField_le K L hLK σ)).index ≠ 0
  rw [D.extensionSubgroup_frobeniusFixedField K L hLK σ]
  exact hS
end DegreeData
end
end ClassFormation
end

/- ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.PrimeChoice -/
section
namespace ClassFormation
open KummerTheory
open CyclicCohomology
noncomputable section
namespace ValuationData
variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
variable {D : DegreeData G} {A : Rep ℤ G}

def chosenPrimeElement (v : ValuationData D A) (K : FiniteAbstractField G) :
    ambientFixedAddSubgroup A K.field :=
  Classical.choose (v.normalizedValuation_surjective K v.oneValue)
 
@[simp]
theorem valuationAt_chosenPrimeElement (v : ValuationData D A)
    (K : FiniteAbstractField G) :
    v.valuationAt K (v.chosenPrimeElement K) = v.oneValue :=
  Classical.choose_spec (v.normalizedValuation_surjective K v.oneValue)
 
theorem chosenPrimeElement_isPrime (v : ValuationData D A)
    (K : FiniteAbstractField G) :
    v.IsPrimeElement K (v.chosenPrimeElement K) :=
  v.valuationAt_chosenPrimeElement K
end ValuationData
end
end ClassFormation
end

/- ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.ReciprocityDefinition -/
section
universe u
namespace ClassFormation
open KummerTheory
open CyclicCohomology
noncomputable section
section frobeniusFixedFields
variable {G : Type u} [Group G] [TopologicalSpace G]
namespace DegreeData
 
theorem frobeniusFixedField_absoluteFinite (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (σ : D.FrobeniusElements (K.toFiniteResidueAbstractField D) L hLK
      (hLnormal := by
        simpa only [FiniteAbstractField.toFiniteResidueAbstractField] using hLnormal)) :
    Finite ((baseField G).toSubgroup ⧸
      extensionSubgroup (baseField G)
        (D.frobeniusFixedField (K.toFiniteResidueAbstractField D) L hLK
          (hLnormal := by
            simpa only [FiniteAbstractField.toFiniteResidueAbstractField] using hLnormal) σ)
        (le_baseField
          (D.frobeniusFixedField (K.toFiniteResidueAbstractField D) L hLK
            (hLnormal := by
              simpa only [FiniteAbstractField.toFiniteResidueAbstractField] using hLnormal) σ))) := by
  let KR := K.toFiniteResidueAbstractField D
  let hLnormalKR : (extensionSubgroup KR.field L hLK).Normal := by
    simpa only [KR, FiniteAbstractField.toFiniteResidueAbstractField] using hLnormal
  let hLfiniteKR : Finite
      (KR.field.toSubgroup ⧸ extensionSubgroup KR.field L hLK) := by
    simpa only [KR, FiniteAbstractField.toFiniteResidueAbstractField] using hLfinite
  let : Finite (K.field.toSubgroup ⧸
      extensionSubgroup K.field (D.frobeniusFixedField KR L hLK σ)
        (D.frobeniusFixedField_le KR L hLK σ)) :=
    D.frobeniusFixedField_finite KR L hLK σ
  exact relativeTowerQuotientFinite (baseField G) K.field
    (D.frobeniusFixedField KR L hLK σ)
    (D.frobeniusFixedField_le KR L hLK σ) (le_baseField K.field)
end DegreeData
end frobeniusFixedFields
section reciprocityValues
variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
variable {D : DegreeData G} {A : Rep ℤ G}
namespace DegreeData
end DegreeData
end reciprocityValues
end
end ClassFormation
end

/- ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.ReciprocityIndependence -/
section
universe u
namespace ClassFormation
open KummerTheory
open CyclicCohomology
noncomputable section
section groupTheoreticRefinements
variable {G : Type u} [Group G] [TopologicalSpace G]
namespace FiniteIntermediateField

theorem finite_extension_of_le
    {P M K : ClosedSubgroup G}
    (hPK : P.toSubgroup ≤ K.toSubgroup)
    (hMK : M.toSubgroup ≤ K.toSubgroup)
    (hPM : P.toSubgroup ≤ M.toSubgroup)
    [hPfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K P hPK)] :
    Finite (M.toSubgroup ⧸ extensionSubgroup M P hPM) := by
  have hPKindex : P.toSubgroup.relIndex K.toSubgroup ≠ 0 := by
    rw [Subgroup.relIndex]
    exact @Subgroup.index_ne_zero_of_finite K.toSubgroup _
      (extensionSubgroup K P hPK) hPfinite
  have hPMindex : P.toSubgroup.relIndex M.toSubgroup ≠ 0 := by
    intro hzero
    have hmul := Subgroup.relIndex_mul_relIndex
      P.toSubgroup M.toSubgroup K.toSubgroup hPM hMK
    rw [hzero, zero_mul] at hmul
    exact hPKindex hmul.symm
  apply Nat.finite_of_card_ne_zero
  change (extensionSubgroup M P hPM).index ≠ 0
  simpa [Subgroup.relIndex] using hPMindex
end FiniteIntermediateField
namespace DegreeData
end DegreeData
end groupTheoreticRefinements
section reciprocityIndependence
variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
namespace DegreeData
end DegreeData
end reciprocityIndependence
end
end ClassFormation
end

/- ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.FiniteGaloisSubextension -/
section
namespace ClassFormation
open KummerTheory
open CyclicCohomology
noncomputable section
universe u
section GroupOnly
variable {G : Type u} [Group G] [TopologicalSpace G]
 
structure FiniteGaloisSubextension (K : ClosedSubgroup G) where
   
  field : ClosedSubgroup G
   
  below : field.toSubgroup ≤ K.toSubgroup
   
  normal : (extensionSubgroup K field below).Normal
   
  finite : Finite (K.toSubgroup ⧸ extensionSubgroup K field below)
namespace FiniteGaloisSubextension
variable {K : ClosedSubgroup G}
end FiniteGaloisSubextension
end GroupOnly
section Representation
variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
namespace FiniteGaloisSubextension
variable {K : ClosedSubgroup G}
end FiniteGaloisSubextension
end Representation
end
end ClassFormation
end

/- ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.FiniteFieldUnitMaps -/
section
universe u v
namespace ClassFormation
open KummerTheory
open CyclicCohomology
noncomputable section
open CategoryTheory
open scoped BigOperators
variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
namespace FiniteAbstractField
 
instance toFiniteResidueAbstractField_extensionNormal
    (K : FiniteAbstractField G) (D : DegreeData G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hnormal : (extensionSubgroup K.field L hLK).Normal] :
    (extensionSubgroup (K.toFiniteResidueAbstractField D).field L hLK).Normal := by
  change (extensionSubgroup K.field L hLK).Normal
  exact hnormal
 
instance toFiniteResidueAbstractField_extensionFinite
    (K : FiniteAbstractField G) (D : DegreeData G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)] :
    Finite ((K.toFiniteResidueAbstractField D).field.toSubgroup ⧸
      extensionSubgroup (K.toFiniteResidueAbstractField D).field L hLK) := by
  change Finite
    (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)
  exact hfinite
end FiniteAbstractField
namespace ValuationData
variable {D : DegreeData G} {A : Rep ℤ G}
end ValuationData
end
end ClassFormation
end

/- ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.FrobeniusDescent -/
section
namespace ClassFormation
open CyclicCohomology
noncomputable section
variable {G : Type*} [Group G] [TopologicalSpace G]
namespace DegreeData
 
def extensionImageInInertiaQuotient (D : DegreeData G)
    (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hLnormal : (extensionSubgroup K L hLK).Normal] :
    Subgroup (K.toSubgroup ⧸ D.extensionInertiaWithin K L hLK) :=
  (extensionSubgroup K L hLK).map
    (QuotientGroup.mk' (D.extensionInertiaWithin K L hLK))

theorem extensionImageInInertiaQuotient_isClosed
    (D : DegreeData G) [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)] :
    IsClosed (D.extensionImageInInertiaQuotient K.field L hLK : Set
      (K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK)) := by
  let : IsClosed
      (D.extensionInertiaWithin K.field L hLK : Set K.field.toSubgroup) :=
    D.extensionInertiaWithin_isClosed K L hLK
  let E := extensionSubgroup K.field L hLK
  have hEclosed : IsClosed (E : Set K.field.toSubgroup) := by
    have hcarrier : (E : Set K.field.toSubgroup) =
        ((fun x : K.field.toSubgroup => (x : G)) ⁻¹' (L : Set G)) := by
      rfl
    rw [hcarrier]
    exact L.isClosed'.preimage continuous_subtype_val
  let : E.FiniteIndex :=
    @Subgroup.finiteIndex_of_finite_quotient K.field.toSubgroup _ E hLfinite
  have hEopen : IsOpen (E : Set K.field.toSubgroup) :=
    E.isOpen_of_isClosed_of_finiteIndex hEclosed
  change IsClosed
    ((QuotientGroup.mk' (D.extensionInertiaWithin K.field L hLK)) ''
      (E : Set K.field.toSubgroup))
  exact (D.extensionImageInInertiaQuotient K.field L hLK).isClosed_of_isOpen
    (QuotientGroup.isOpenMap_coe
      (N := D.extensionInertiaWithin K.field L hLK)
      (E : Set K.field.toSubgroup) hEopen)

theorem frobeniusFixedField_le_of_restriction_eq_one
    (D : DegreeData G) [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (σ : D.FrobeniusElements K L hLK)
    (hσ : D.frobeniusRestriction K L hLK σ = 1) :
    (D.frobeniusFixedField K L hLK σ).toSubgroup ≤
      L.toSubgroup := by
  let H := D.extensionInertiaWithin K.field L hLK
  let E := extensionSubgroup K.field L hLK
  let Q := K.field.toSubgroup ⧸ H
  let J : Subgroup Q := D.extensionImageInInertiaQuotient K.field L hLK
  have hσJ : σ.1 ∈ J := by
    let k : K.field.toSubgroup := Quotient.out σ.1
    have hkq : QuotientGroup.mk k = σ.1 := Quotient.out_eq' σ.1
    have hkE : k ∈ E := by
      have hq : (QuotientGroup.mk k :
          K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK) = 1 := by
        change D.extensionRestriction K.field L hLK
          (QuotientGroup.mk k : K.field.toSubgroup ⧸ H) = 1
        rw [hkq]
        exact hσ
      simpa using QuotientGroup.eq.mp hq.symm
    exact ⟨k, hkE, hkq⟩
  have hClosureJ :
      (D.frobeniusClosure K L hLK σ).toSubgroup ≤ J := by
    change (Subgroup.closure (Set.range (fun _ : Unit => σ.1))).topologicalClosure ≤ J
    apply Subgroup.topologicalClosure_minimal
    · rw [Subgroup.closure_le]
      rintro q ⟨u, rfl⟩
      exact hσJ
    · exact D.extensionImageInInertiaQuotient_isClosed K L hLK
  rintro g ⟨k, hkClosure, rfl⟩
  have hkJ : (QuotientGroup.mk k : Q) ∈ J := hClosureJ hkClosure
  rcases hkJ with ⟨e, heE, heq⟩
  have hdiff : e⁻¹ * k ∈ H := QuotientGroup.eq.mp heq
  have hdiffE : e⁻¹ * k ∈ E := hdiff.1
  have hkE : k ∈ E := by
    have := E.mul_mem heE hdiffE
    simpa [mul_assoc] using this
  change (k : G) ∈ L
  exact hkE
end DegreeData
end
end ClassFormation
end

/- TunnellProfiniteCoordinate -/
section
namespace TunnellProfiniteCoordinate
open ClassFormation Topology Set
open scoped Classical
noncomputable section
abbrev R := ∀ n:ℕ+,ZMod (n:ℕ)
abbrev Z := (Int.castRingHom R).range.topologicalClosure
def evalHom : ZHat →+ R := AddMonoidHom.pi (fun n:ℕ+ => (zHatReduction n n.property).toAddMonoidHom)
theorem eval_cont : Continuous evalHom :=
  continuous_pi (fun n => (zHatReduction n n.property).continuous)
theorem eval_int (z:ℤ) : evalHom (z:ZHat) = (Int.castRingHom R) z := by ext n; exact zHatReduction_intCast n n.property z
theorem inRange (x:ZHat) : evalHom x ∈ Z := by
  have dense : DenseRange (Int.cast : ℤ → ZHat) := denseRange_intCast_zHat
  have h : Continuous fun y:ZHat=>evalHom y := eval_cont
  have closed : IsClosed ((evalHom : ZHat → R) ⁻¹' (Z : Set R)) := (isClosed_closure (s:=((Int.castRingHom R).range : Set R))).preimage h
  exact dense.induction_on x closed (fun z => eval_int z ▸ Subring.le_topologicalClosure _ ⟨z,rfl⟩)
def coords : ZHat →+ Z.toAddSubgroup := evalHom.codRestrict Z.toAddSubgroup inRange
theorem bijective : Function.Bijective coords := by
  constructor
  · intro a b h
    apply ZHat.ext
    intro n hn
    exact congrFun (congrArg Subtype.val h) ⟨n,hn⟩
  · intro x
    have closed : IsClosed (Set.range evalHom) := isCompact_range eval_cont |>.isClosed
    have contains : ((Int.castRingHom R).range : Set R) ⊆ Set.range evalHom := by
      rintro _ ⟨z,rfl⟩
      exact ⟨_,eval_int z⟩
    obtain ⟨y,hy⟩ := closure_minimal contains closed x.property
    exact ⟨y,Subtype.ext hy⟩
def equiv : ZHat ≃+ Z := AddEquiv.ofBijective coords bijective
theorem continuous_equiv : Continuous equiv := eval_cont.subtype_mk _
theorem continuous_inv : Continuous equiv.symm :=
  (Continuous.homeoOfEquivCompactToT2 continuous_equiv).symm.continuous
end
end TunnellProfiniteCoordinate
end

/- TunnellAbstractNormCoordinates -/
section
namespace TunnellAbstractNormCoordinates
open ClassFormation CyclicCohomology KummerTheory
open scoped Classical IsMulCommutative
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G]
abbrev U (H : ClosedSubgroup G) := H.toSubgroup
abbrev M (H J : ClosedSubgroup G) := (U J).subgroupOf (U H)
abbrev B (A : Rep ℤ G) (H : ClosedSubgroup G) :=
  letI : Module ℤ A.V := A.hV2
  (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
abbrev N (A : Rep ℤ G) (H J : ClosedSubgroup G) (a : A.V) :=
  ∃ b : B A J, ∑ᶠ q : U H ⧸ M H J, A.ρ q.out.val b.val = a
theorem native_norm (A : Rep ℤ G) (H J : ClosedSubgroup G) (h : J ≤ H)
    [Finite (U H ⧸ M H J)] (a : ambientFixedAddSubgroup A H) :
    N A H J a.val ↔ a ∈ (relativeNorm A H J h).range := by
  letI : Fintype (U H ⧸ M H J) := Fintype.ofFinite _
  have sum (b : ambientFixedAddSubgroup A J) :
      ∑ᶠ q : U H ⧸ M H J, A.ρ q.out.val b.val = (relativeNorm A H J h b).val := by
    rw [finsum_eq_sum_of_fintype]
    apply Finset.sum_congr rfl
    intro q _
    exact congrArg (relativeCosetAction A H J h b) (Quotient.out_eq' q)
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b, Subtype.ext ((sum b).symm.trans hb)⟩
  · rintro ⟨b,rfl⟩
    exact ⟨b,sum b⟩
theorem finite_index (H : FiniteAbstractField G) : (U H.field).FiniteIndex := by
  letI := H.finite
  constructor
  rw [← Subgroup.relIndex_top_right]
  exact Subgroup.index_ne_zero_of_finite (H := extensionSubgroup (baseField G) H.field (le_baseField _))
def finiteField (H : ClosedSubgroup G) [(U H).FiniteIndex] : FiniteAbstractField G :=
  ⟨H, by
    apply Nat.finite_of_card_ne_zero
    change H.toSubgroup.relIndex ⊤ ≠ 0
    rw [Subgroup.relIndex_top_right]
    exact Subgroup.FiniteIndex.index_ne_zero⟩
end
end TunnellAbstractNormCoordinates
end

/- TunnellAbstractValueCoordinates -/
section
namespace TunnellAbstractValueCoordinates
open ClassFormation KummerTheory TunnellAbstractNormCoordinates
open scoped Classical
noncomputable section
private abbrev I := TunnellProfiniteCoordinate.equiv
private abbrev Z := TunnellProfiniteCoordinate.Z
theorem int_coord (m : ℤ) : I (m : ZHat) = (m : Z) :=
  Subtype.ext (TunnellProfiniteCoordinate.eval_int m)
set_option maxHeartbeats 1600000 in
theorem divides_iff {P : Type} [AddCommGroup P] (v : P →+ ZHat)
    (integers : ∀ m : ℤ, (m : ZHat) ∈ v.range) (n : ℕ+) :
    Function.Bijective (canonicalValueQuotientMap v.range n n.property) ↔
      ∀ x : P, zHatReduction n n.property (v x) = 0 → ∃ y : P, (n : ℕ) • v y = v x := by
  let q := QuotientAddGroup.mk' (nsmulWithin v.range n)
  let c := canonicalValueQuotientMap v.range n n.property
  constructor
  · intro hc x hx
    let a : v.range := ⟨v x,⟨x,rfl⟩⟩
    have eq : q a = 0 := hc.injective ((show c (q a) = 0 from hx).trans (map_zero c).symm)
    obtain ⟨b,hb⟩ := (QuotientAddGroup.eq_zero_iff a).mp eq
    obtain ⟨y,hy⟩ := b.property
    have hb' : (n : ℕ) • (b : ZHat) = v x := congrArg Subtype.val hb
    exact ⟨y, (congrArg ((n : ℕ) • ·) hy).trans hb'⟩
  · intro hdiv
    constructor
    · intro a b
      obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
      obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective _ b
      intro h
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      obtain ⟨x,hx⟩ := (a - b).property
      have h0 : zHatReduction n n.property (v x) = 0 := by
        rw [hx]
        change zHatReduction n n.property (a.val - b.val) = 0
        rw [map_sub]
        exact sub_eq_zero.mpr h
      obtain ⟨y,hy⟩ := hdiv x h0
      exact ⟨(⟨v y,⟨y,rfl⟩⟩ : v.range), Subtype.ext (hy.trans hx)⟩
    · intro z
      let a : v.range := ⟨((z.val : ℤ) : ZHat), integers z.val⟩
      refine ⟨q a, ?_⟩
      change zHatReduction n n.property ((z.val : ℤ) : ZHat) = z
      exact (zHatReduction_intCast n n.property (z.val : ℤ)).trans (by simp)
variable {G : Type} [Group G] [TopologicalSpace G]
theorem index_degree (D : DegreeData G) (H : FiniteAbstractField G) :
    ((U H.field).map D.degree.toMonoidHom).index = (H.residueDegree D : ℕ) := by
  rw [← D.fieldImage_eq_map]
  exact D.fieldImageAdd_index (H.toFiniteResidueAbstractField D)
abbrev e := I.toMultiplicative
theorem index_equiv {X Y : Type*} [Group X] [Group Y] (f : G →* X) (i : X ≃* Y)
    (H : Subgroup G) : (H.map (i.toMonoidHom.comp f)).index = (H.map f).index := by
  rw [← Subgroup.map_map]
  exact Subgroup.index_map_equiv _ _
theorem index_coord (d : G →* Multiplicative ZHat) (H : ClosedSubgroup G) :
    ((U H).map (e.toMonoidHom.comp d)).index = ((U H).map d).index :=
  index_equiv d e (U H)
set_option maxHeartbeats 1600000 in
theorem value_norm_iff (A : Rep ℤ G) (D : DegreeData G)
    (v : ambientFixedAddSubgroup A (baseField G) →+ ZHat)
    (H : FiniteAbstractField G) :
    (v.comp (normToBase A H.field)).range = nsmulImage v.range (H.residueDegree D : ℕ) ↔
      ∀ z : Z, (∃ x : B A (baseField G), N A (baseField G) H.field x.val ∧ I (v x) = z) ↔
        ∃ x, ((U H.field).map (e.toMonoidHom.comp D.degree.toMonoidHom)).index • I (v x) = z := by
  rw [index_coord, index_degree]
  constructor
  · intro hr z
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨b,hb⟩ := (native_norm A _ _ (le_baseField H.field) a).mp ha
      obtain ⟨_,⟨x,rfl⟩,hx⟩ := hr.le (show v a ∈ (v.comp (normToBase A H.field)).range from
        ⟨b,congrArg v hb⟩)
      exact ⟨x, (map_nsmul I _ _).symm.trans (congrArg I hx)⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨b,hb⟩ := hr.ge (show (H.residueDegree D : ℕ) • v x ∈ nsmulImage v.range _ from
        ⟨_,⟨x,rfl⟩,rfl⟩)
      refine ⟨_,(native_norm A _ _ (le_baseField H.field) _).mpr ⟨b,rfl⟩,?_⟩
      exact (congrArg I hb).trans (map_nsmul I _ _)
  · intro h
    ext z
    constructor
    · rintro ⟨b,rfl⟩
      obtain ⟨x,hx⟩ := (h _).mp ⟨_,(native_norm A _ _ (le_baseField H.field) _).mpr ⟨b,rfl⟩,rfl⟩
      exact ⟨_,⟨x,rfl⟩, I.injective ((map_nsmul I _ _).trans hx)⟩
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      obtain ⟨a,ha,hv⟩ := (h _).mpr ⟨x,rfl⟩
      obtain ⟨b,hb⟩ := (native_norm A _ _ (le_baseField H.field) a).mp ha
      exact ⟨b,(congrArg v hb).trans (I.injective (hv.trans (map_nsmul I _ _).symm))⟩
end
end TunnellAbstractValueCoordinates
end

/- TunnellFrobeniusCoordinates -/
section
namespace TunnellFrobeniusCoordinates
open ClassFormation CyclicCohomology KummerTheory TunnellAbstractNormCoordinates TunnellAbstractValueCoordinates
open scoped Classical
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
abbrev coordinate (D : DegreeData G) := TunnellAbstractValueCoordinates.e.toMonoidHom.comp D.degree.toMonoidHom
abbrev inertia (d : G →* Multiplicative TunnellProfiniteCoordinate.Z) (H J : ClosedSubgroup G) :=
  M H J ⊓ (d.comp (U H).subtype).ker
instance normal (d : G →* Multiplicative TunnellProfiniteCoordinate.Z) (H J : ClosedSubgroup G)
    [(M H J).Normal] : (inertia d H J).Normal := Subgroup.normal_inf_normal _ _
def shape (H : ClosedSubgroup G) (I : Subgroup (U H)) [I.Normal] (t : U H) : Subgroup G :=
  ((Subgroup.zpowers (QuotientGroup.mk' I t)).topologicalClosure.comap (QuotientGroup.mk' I)).map (U H).subtype
theorem inertia_eq (D : DegreeData G) (H J : ClosedSubgroup G) (h : J ≤ H) :
    inertia (coordinate D) H J = D.extensionInertiaWithin H J h := by
  ext t
  change (_ ∧ TunnellAbstractValueCoordinates.e (D.degree t.val) = 1) ↔ (_ ∧ D.degree t.val = 1)
  rw [TunnellAbstractValueCoordinates.e.map_eq_one_iff]
theorem fixed (D : DegreeData G) (K : FiniteAbstractField G) (J : ClosedSubgroup G) (h : J ≤ K.field)
    [(M K.field J).Normal] (t : U K.field)
    (σ : D.FrobeniusElements (K.toFiniteResidueAbstractField D) J h)
    (ht : σ.val = QuotientGroup.mk t) :
    shape K.field (inertia (coordinate D) K.field J) t = (D.frobeniusFixedField (K.toFiniteResidueAbstractField D) J h σ).toSubgroup := by
  have shape_eq (I L : Subgroup (U K.field)) [I.Normal] [L.Normal] (hIL : I = L) :
      shape K.field I t = shape K.field L t := by subst L; rfl
  rw [shape_eq _ _ (inertia_eq D K.field J h)]
  change (((Subgroup.zpowers (QuotientGroup.mk' _ t)).topologicalClosure.comap _).map _) =
    (((Subgroup.closure (Set.range (fun _ : Unit => σ.val))).topologicalClosure.comap _).map _)
  rw [Set.range_const,← Subgroup.zpowers_eq_closure,ht]
  rfl
theorem degree_iff (D : DegreeData G) (K : FiniteAbstractField G) (t : U K.field) (n : ℕ) :
    ((coordinate D t.val).toAdd = ((U K.field).map (coordinate D)).index • (n : TunnellProfiniteCoordinate.Z)) ↔
      (D.normalizedDegree (K.toFiniteResidueAbstractField D) t).toAdd = (n : ZHat) := by
  let i := TunnellProfiniteCoordinate.equiv
  let KR := K.toFiniteResidueAbstractField D
  have norm := D.residueDegree_nsmul_normalizedDegree KR t
  have cn : i (n : ZHat) = (n : TunnellProfiniteCoordinate.Z) := by
    simpa using int_coord (n : ℤ)
  change i (D.degree t.val).toAdd = ((U K.field).map (coordinate D)).index • _ ↔ _
  rw [index_coord,index_degree,← cn,← map_nsmul,i.injective.eq_iff]
  rw [← norm]
  exact (zHatMulNat_injective KR.residueDegree.property).eq_iff
theorem prime_iff (D : DegreeData G) (A : Rep ℤ G) (V : ValuationData D A)
    (K : FiniteAbstractField G) (b : ambientFixedAddSubgroup A K.field) :
    TunnellProfiniteCoordinate.equiv (V.toAddMonoidHom (normToBase A K.field b)) =
      (((U K.field).map (coordinate D)).index : TunnellProfiniteCoordinate.Z) ↔ V.IsPrimeElement K b := by
  let i := TunnellProfiniteCoordinate.equiv
  rw [index_coord,index_degree]
  have cn : i ((K.residueDegree D : ℕ) : ZHat) = ((K.residueDegree D : ℕ) : TunnellProfiniteCoordinate.Z) := by
    simpa using int_coord ((K.residueDegree D : ℕ) : ℤ)
  rw [← cn,i.injective.eq_iff]
  have h := V.residueDegree_nsmul_dividedAt K b
  change V.toAddMonoidHom (normToBase A K.field b) = _ ↔ _
  constructor
  · intro ha
    apply Subtype.ext
    apply zHatMulNat_injective (K.residueDegree D).property
    change (K.residueDegree D : ℕ) • V.dividedAt K b = (K.residueDegree D : ℕ) • (1 : ZHat)
    simpa using h.trans ha
  · intro hp
    have hv : V.dividedAt K b = 1 := congrArg Subtype.val hp
    change V.normCompositeAt K b = _
    rw [← h,hv,nsmul_one]
end
end TunnellFrobeniusCoordinates
end

/- TunnellFrobeniusNormalization -/
section
namespace TunnellFrobeniusNormalization
open ClassFormation KummerTheory CyclicCohomology TunnellAbstractNormCoordinates TunnellAbstractValueCoordinates
open TunnellFrobeniusCoordinates
open scoped Classical
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G]
abbrev tr (A : Rep ℤ G) (H J : ClosedSubgroup G) (b : A.V) :=
  ∑ᶠ q : U H ⧸ M H J, A.ρ q.out.val b
theorem tr_eq (A : Rep ℤ G) (H J : ClosedSubgroup G) (h : J ≤ H) [Finite (U H ⧸ M H J)]
    (b : B A J) : tr A H J b.val = (relativeNorm A H J h b).val := by
  letI : Fintype (U H ⧸ M H J) := Fintype.ofFinite _
  unfold tr
  rw [finsum_eq_sum_of_fintype]
  apply Finset.sum_congr rfl
  intro q _
  exact congrArg (relativeCosetAction A H J h b) (Quotient.out_eq' q)
variable (D : DegreeData G) (A : Rep ℤ G) (V : ValuationData D A)
    (K : FiniteAbstractField G) (E : FiniteGaloisSubextension K.field)
local instance : (extensionSubgroup K.field E.field E.below).Normal := E.normal
local instance : Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field E.field E.below) := E.finite
end
end TunnellFrobeniusNormalization
end

/- TunnellNativeValuationData -/
section
namespace TunnellNativeValuationData
open ClassFormation KummerTheory CyclicCohomology TunnellAbstractNormCoordinates TunnellAbstractValueCoordinates
open scoped Classical
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
variable (A : Rep.{0} ℤ G)
def degreeOf (d : G →* Multiplicative (TunnellProfiniteCoordinate.Z)) (hd : Continuous d) (ds : Function.Surjective d) : DegreeData G :=
  ⟨⟨e.symm.toMonoidHom.comp d,TunnellProfiniteCoordinate.continuous_inv.comp hd⟩,e.symm.surjective.comp ds⟩
theorem degree_eq (d : G →* Multiplicative (TunnellProfiniteCoordinate.Z)) (hd : Continuous d) (ds : Function.Surjective d) :
    e.toMonoidHom.comp (degreeOf d hd ds).degree.toMonoidHom = d :=
  MonoidHom.ext fun g => e.apply_symm_apply _
def valueOf (d : G →* Multiplicative (TunnellProfiniteCoordinate.Z)) (v : ambientFixedAddSubgroup A (baseField G) →+ (TunnellProfiniteCoordinate.Z))
    (hd : Continuous d) (ds : Function.Surjective d) (ints : ∀ m : ℤ, (m : (TunnellProfiniteCoordinate.Z)) ∈ v.range)
    (divs : ∀ (n : ℕ+) (x : ambientFixedAddSubgroup A (baseField G)), (v x).val n = 0 →
      ∃ y : ambientFixedAddSubgroup A (baseField G), (n : ℕ) • v y = v x)
    (norms : ∀ (H : ClosedSubgroup G) [(U H).FiniteIndex] (z : (TunnellProfiniteCoordinate.Z)),
      (∃ a : B A (baseField G), N A (baseField G) H a.val ∧ v a = z) ↔ ∃ a, ((U H).map d).index • v a = z) : ValuationData (degreeOf d hd ds) A := by
  let D := degreeOf d hd ds
  let i := TunnellProfiniteCoordinate.equiv
  let e := i.toMultiplicative
  have d' : e.toMonoidHom.comp D.degree.toMonoidHom = d := degree_eq d hd ds
  let v0 := i.symm.toAddMonoidHom.comp v
  have hv (a) : i (v0 a) = v a := i.apply_symm_apply _
  have vi (m : ℤ) : (m : ZHat) ∈ v0.range := by
    obtain ⟨x,hx⟩ := ints m
    exact ⟨x,i.injective ((hv x).trans (hx.trans (int_coord m).symm))⟩
  exact {
    toAddMonoidHom := v0
    integers_mem := vi
    canonical_value_quotient_bijective := fun n hn =>
      (divides_iff v0 vi ⟨n,hn⟩).mpr fun x hx => by
        have hz : (v x).val ⟨n,hn⟩ = 0 :=
          (congrArg (fun a : TunnellProfiniteCoordinate.Z => a.val ⟨n,hn⟩) (hv x).symm).trans hx
        obtain ⟨y,hy⟩ := divs ⟨n,hn⟩ x hz
        refine ⟨y, i.injective ?_⟩
        rw [map_nsmul,hv,hv]
        exact hy
    norm_range := fun K => by
      letI := finite_index K
      apply (value_norm_iff A D v0 K).mpr
      change ∀ z, (∃ a : B A (baseField G), N A (baseField G) K.field a.val ∧ i (v0 a) = z) ↔
        ∃ a : B A (baseField G), ((U K.field).map (e.toMonoidHom.comp D.degree.toMonoidHom)).index • i (v0 a) = z
      rw [d']
      intro z
      constructor
      · rintro ⟨a,ha,he⟩
        obtain ⟨b,hb⟩ := (norms K.field z).mp ⟨a,ha,(hv a).symm.trans he⟩
        exact ⟨b,(congrArg (((U K.field).map d).index • ·) (hv b)).trans hb⟩
      · rintro ⟨a,ha⟩
        obtain ⟨b,hb,he⟩ := (norms K.field z).mpr
          ⟨a,(congrArg (((U K.field).map d).index • ·) (hv a).symm).trans ha⟩
        exact ⟨b,hb,(hv b).trans he⟩
  }
set_option maxHeartbeats 1600000 in
theorem realize (d : G →* Multiplicative (TunnellProfiniteCoordinate.Z)) (v : ambientFixedAddSubgroup A (baseField G) →+ (TunnellProfiniteCoordinate.Z))
    (hd : Continuous d) (ds : Function.Surjective d) (ints : ∀ m : ℤ, (m : (TunnellProfiniteCoordinate.Z)) ∈ v.range)
    (divs : ∀ (n : ℕ+) (x : ambientFixedAddSubgroup A (baseField G)), (v x).val n = 0 →
      ∃ y : ambientFixedAddSubgroup A (baseField G), (n : ℕ) • v y = v x)
    (norms : ∀ (H : ClosedSubgroup G) [(U H).FiniteIndex] (z : (TunnellProfiniteCoordinate.Z)),
      (∃ a : B A (baseField G), N A (baseField G) H a.val ∧ v a = z) ↔ ∃ a, ((U H).map d).index • v a = z) :
    ∃ (D : DegreeData G) (V : ValuationData D A),
      TunnellAbstractValueCoordinates.e.toMonoidHom.comp D.degree.toMonoidHom = d ∧
      TunnellProfiniteCoordinate.equiv.toAddMonoidHom.comp V.toAddMonoidHom = v := by
  let D := degreeOf d hd ds
  let V := valueOf A d v hd ds ints divs norms
  refine ⟨D,V,degree_eq d hd ds,?_⟩
  apply AddMonoidHom.ext
  intro x
  exact TunnellProfiniteCoordinate.equiv.apply_symm_apply (v x)
end
end TunnellNativeValuationData
end

/- TunnellPositiveDescent -/
section
namespace TunnellPositiveDescent
open scoped Classical
theorem descend {H Q C : Type*} [Group H] [Group Q] [AddCommGroup C]
    (π : H →* Q) (R : H → C → Prop)
    (cover : ∀ q, ∃ t x, π t = q ∧ R t x)
    (mult : ∀ t u x y, R t x → R u y → ∃ z, R (t*u) z)
    (value : ∀ t u x y z, R t x → R u y → R (t*u) z → z = x+y)
    (common : ∀ t u x y, π t = π u → R t x → R u y →
      ∃ a b : H, R a 0 ∧ R b 0 ∧ t*a=u*b) :
    ∃ r : Additive Q →+ C, ∀ t x, R t x → r (Additive.ofMul (π t)) = x := by
  classical
  have unique (t u : H) (x y : C) (he : π t = π u) (hx : R t x) (hy : R u y) : x = y := by
    obtain ⟨a,b,ha,hb,he'⟩ := common t u x y he hx hy
    obtain ⟨z,hz⟩ := mult t a x 0 hx ha
    have hx' := value t a x 0 z hx ha hz
    have hy' := value u b y 0 z hy hb (he' ▸ hz)
    simpa using hx'.symm.trans hy'
  choose lift res eqn hit using cover
  have eval (t : H) (x : C) (ht : R t x) : res (π t) = x :=
    unique _ _ _ _ (eqn (π t)) (hit (π t)) ht
  have add (g h : Q) : res (g*h) = res g + res h := by
    obtain ⟨z,hz⟩ := mult (lift g) (lift h) _ _ (hit g) (hit h)
    have ez := eval _ z hz
    rw [map_mul,eqn g,eqn h] at ez
    exact ez.trans (value _ _ _ _ _ (hit g) (hit h) hz)
  refine ⟨{ toFun := fun q => res q.toMul, map_add' := fun a b => add a.toMul b.toMul,
            map_zero' := ?_ },eval⟩
  have e := add 1 1
  simpa using e
end TunnellPositiveDescent
end

/- TunnellPositiveGroupLifts -/
section
namespace TunnellPositiveGroupLifts
open scoped Classical
def Positive {H T : Type*} [Group H] [Group T] (d : H →* T) (w : T) (t : H) : Prop :=
  ∃ n : ℕ, 0 < n ∧ d t = w^n
theorem factor {H T Q C : Type*} [Group H] [Group T] [Group Q] [AddCommGroup C]
    (π : H →* Q) (d : H →* T) (w : T) (R : H → C → Prop)
    (cover : ∀ q, ∃ t, π t = q ∧ Positive d w t)
    (pos : ∀ t x, R t x → Positive d w t)
    (val : ∀ t, Positive d w t → ∃ x, R t x)
    (unit : ∀ t, Positive d w t → π t = 1 → R t 0)
    (value : ∀ t u x y z, R t x → R u y → R (t*u) z → z = x+y) :
    ∃ f : Additive Q →+ C, ∀ t x, R t x → f (Additive.ofMul (π t)) = x := by
  apply TunnellPositiveDescent.descend π R
  · intro q
    obtain ⟨t,eq,ht⟩ := cover q
    obtain ⟨x,hx⟩ := val _ ht
    exact ⟨t,x,eq,hx⟩
  · intro t u x y hx hy
    obtain ⟨n,hn,hd⟩ := pos _ _ hx
    obtain ⟨m,hm,he⟩ := pos _ _ hy
    exact val _ ⟨n+m,by omega, by rw [map_mul,hd,he,pow_add]⟩
  · exact value
  · intro t u x y he hx hy
    obtain ⟨v,hv,k,hk,dk⟩ := cover 1
    obtain ⟨n,hn,dn⟩ := pos _ _ hx
    obtain ⟨m,hm,dm⟩ := pos _ _ hy
    let b := v^(n+1)
    have pb : π b = 1 := by simp [b,hv]
    have db : d b = w^(k*(n+1)) := by simp only [b,map_pow,dk,pow_mul]
    have hkn : n < k*(n+1) :=
      (Nat.lt_succ_self n).trans_le (by simpa using Nat.mul_le_mul_right (n+1) hk)
    let a := t⁻¹*(u*b)
    refine ⟨a,b,unit a ?_ (by simp [a,map_mul,he,pb]),unit b ⟨_,by omega,db⟩ pb,by simp [a]⟩
    refine ⟨m+k*(n+1)-n,by omega,?_⟩
    change d (t⁻¹*(u*b)) = _
    rw [map_mul,map_inv,map_mul,dn,dm,db,← pow_add,inv_mul_eq_iff_eq_mul,← pow_add]
    congr 1
    omega
end TunnellPositiveGroupLifts
end

/- TunnellPositivePrimeCoordinates -/
section
namespace TunnellPositivePrimeCoordinates
open ClassFormation KummerTheory CyclicCohomology TunnellAbstractNormCoordinates
open TunnellFrobeniusCoordinates TunnellFrobeniusNormalization
open scoped Classical
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G]
variable (D : DegreeData G) (A : Rep ℤ G) (V : ValuationData D A)
  (K : FiniteAbstractField G) (E : FiniteGaloisSubextension K.field)
local instance : (extensionSubgroup K.field E.field E.below).Normal := E.normal
local instance : Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field E.field E.below) := E.finite
abbrev Pos := D.FrobeniusElements (K.toFiniteResidueAbstractField D) E.field E.below
abbrev fixedField (s : Pos D K E) : FiniteAbstractField G :=
  ⟨D.frobeniusFixedField (K.toFiniteResidueAbstractField D) E.field E.below s,D.frobeniusFixedField_absoluteFinite K E.field E.below s⟩
abbrev primeNorm (s : Pos D K E) (b : B A (fixedField D K E s).field) : B A K.field :=
  letI : Finite (U K.field ⧸ M K.field (fixedField D K E s).field) := D.frobeniusFixedField_finite (K.toFiniteResidueAbstractField D) E.field E.below s
  relativeNorm A K.field (fixedField D K E s).field (D.frobeniusFixedField_le (K.toFiniteResidueAbstractField D) E.field E.below s) b
abbrev PrimeRelation (t : U K.field) (x : A.V) :=
  ∃ (s : Pos D K E) (b : B A (fixedField D K E s).field), s.val = QuotientGroup.mk t ∧
    V.IsPrimeElement (fixedField D K E s) b ∧ (primeNorm D A K E s b).val = x
abbrev NativeRelation (t : U K.field) (x : A.V) :=
  let d := coordinate D
  ∃ (n : ℕ+) (F : ClosedSubgroup G) (b : B A F) (a : B A (baseField G)),
    (d t.val).toAdd = ((U K.field).map d).index • ((n : ℕ) : TunnellProfiniteCoordinate.Z) ∧
    U F = shape K.field (inertia d K.field E.field) t ∧
    tr A (baseField G) F b.val = a.val ∧ TunnellProfiniteCoordinate.equiv (V.toAddMonoidHom a) = (((U F).map d).index : TunnellProfiniteCoordinate.Z) ∧
    tr A K.field F b.val = x
theorem iff_prime (t : U K.field) (x : A.V) :
    NativeRelation D A V K E t x ↔ PrimeRelation D A V K E t x := by
  constructor
  · rintro ⟨n,F,b,a,deg,shp,ha,hb,hx⟩
    let s : Pos D K E := ⟨QuotientGroup.mk t,n,n.property,by
      apply Multiplicative.toAdd.injective
      change (D.normalizedDegree (K.toFiniteResidueAbstractField D) t).toAdd = _
      simpa using (degree_iff D K t n).mp deg⟩
    have f : F = (fixedField D K E s).field :=
      ClosedSubgroup.toSubgroup_injective (shp.trans (fixed D K E.field E.below t s rfl))
    subst F
    let S := fixedField D K E s
    letI := S.finite
    letI : Finite (U K.field ⧸ M K.field S.field) := D.frobeniusFixedField_finite (K.toFiniteResidueAbstractField D) E.field E.below s
    have eq : normToBase A S.field b = a :=
      Subtype.ext ((tr_eq A _ S.field (le_baseField S.field) b).symm.trans ha)
    refine ⟨s,b,rfl,(prime_iff D A V S b).mp (by rw [eq]; exact hb),?_⟩
    exact (tr_eq A K.field S.field _ b).symm.trans hx
  · rintro ⟨s,b,ht,hprime,rfl⟩
    obtain ⟨n,hn,deg⟩ := s.property
    let S := fixedField D K E s
    letI := S.finite
    letI : Finite (U K.field ⧸ M K.field S.field) := D.frobeniusFixedField_finite (K.toFiniteResidueAbstractField D) E.field E.below s
    refine ⟨⟨n,hn⟩,S.field,b,normToBase A S.field b,?_,(fixed D K E.field E.below t s ht).symm,
      tr_eq A _ S.field _ b,(prime_iff D A V S b).mpr hprime,tr_eq A K.field S.field _ b⟩
    apply (degree_iff D K t n).mpr
    rw [ht,D.extensionNormalizedDegree_mk] at deg
    simpa using congrArg Multiplicative.toAdd deg
end
end TunnellPositivePrimeCoordinates
end

/- TunnellPositiveLiftActual -/
section
namespace TunnellPositiveLiftActual
open ClassFormation KummerTheory CyclicCohomology TunnellAbstractNormCoordinates
open TunnellFrobeniusNormalization TunnellPositivePrimeCoordinates TunnellPositiveGroupLifts
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000 in
theorem actual : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro G A
  dsimp only
  intro d v cd sd vi vd vr
  obtain ⟨D,V,ed,ev⟩ := TunnellNativeValuationData.realize A d v cd sd vi vd (by
    intro H _ z
    constructor
    · rintro ⟨a,⟨b,hb⟩,ha⟩
      exact (vr H z).mp ⟨a,b,hb,ha⟩
    · intro hz
      obtain ⟨a,b,hb,ha⟩ := (vr H z).mpr hz
      exact ⟨a,⟨b,hb⟩,ha⟩)
  subst d v
  intro H J fi hj normal fin W hW additive
  let K := finiteField H
  let E : FiniteGaloisSubextension K.field := ⟨J,hj,normal,@Finite.of_fintype _ fin⟩
  let KR := K.toFiniteResidueAbstractField D
  letI : (extensionSubgroup K.field J hj).Normal := normal
  letI : Finite (U K.field ⧸ extensionSubgroup K.field J hj) := @Finite.of_fintype _ fin
  letI : (extensionSubgroup KR.field J hj).Normal := normal
  letI : Finite (U KR.field ⧸ extensionSubgroup KR.field J hj) := @Finite.of_fintype _ fin
  let Q := U H ⧸ M H J
  let π := QuotientGroup.mk' (M H J)
  let l := QuotientGroup.mk' (D.extensionInertiaWithin H J hj)
  let deg := (D.normalizedDegree KR).toMonoidHom
  let o := Multiplicative.ofAdd (1 : ZHat)
  letI nW : W.Normal := ⟨fun n hn z => by rw [add_comm z n,add_assoc,add_neg_cancel,add_zero]; exact hn⟩
  let cls := QuotientAddGroup.mk' W
  let R (t : U H) (x : B A H ⧸ W) := ∃ b : B A H, PrimeRelation D A V K E t b.val ∧ cls b = x
  have pos (t : U H) (s : Pos D K E) (h : s.val = l t) : Positive deg o t := by
    obtain ⟨n,hn,hd⟩ := s.property
    rw [h] at hd
    exact ⟨n,hn,hd⟩
  have chosen (t : U H) (hp : Positive deg o t) : ∃ s : Pos D K E, s.val = l t := by
    obtain ⟨n,hn,he⟩ := hp
    exact ⟨⟨l t,n,hn,he⟩,rfl⟩
  obtain ⟨r,hr⟩ := factor π deg o R (by
    intro q
    obtain ⟨s,hs⟩ := D.frobeniusRestriction_surjective KR J hj q
    let t := s.val.out
    have ht : s.val = l t := (Quotient.out_eq' s.val).symm
    exact ⟨t,(congrArg (D.extensionRestriction H J hj) ht).symm.trans hs,pos t s ht⟩) (by
    rintro t x ⟨b,⟨s,w,ht,_⟩,_⟩
    exact pos t s ht) (by
    intro t hp
    obtain ⟨s,ht⟩ := chosen t hp
    let S := fixedField D K E s
    let w := V.chosenPrimeElement S
    let b := primeNorm D A K E s w
    exact ⟨cls b,b,⟨s,w,ht,V.chosenPrimeElement_isPrime S,rfl⟩,rfl⟩) (by
    intro t hp he
    obtain ⟨s,ht⟩ := chosen t hp
    let S := fixedField D K E s
    let w := V.chosenPrimeElement S
    let b := primeNorm D A K E s w
    refine ⟨b,⟨s,w,ht,V.chosenPrimeElement_isPrime S,rfl⟩,?_⟩
    have hit : D.frobeniusRestriction KR J hj s = 1 :=
      (congrArg (D.extensionRestriction H J hj) ht).trans he
    let hSH := D.frobeniusFixedField_le KR J hj s
    let hSJ := D.frobeniusFixedField_le_of_restriction_eq_one KR J hj s hit
    letI : Finite (U H ⧸ M H S.field) := D.frobeniusFixedField_finite KR J hj s
    letI : Finite (U KR.field ⧸ extensionSubgroup KR.field (D.frobeniusFixedField KR J hj s) hSH) :=
      D.frobeniusFixedField_finite KR J hj s
    let hfin : Finite (U J ⧸ M J S.field) := FiniteIntermediateField.finite_extension_of_le hSH hj hSJ
    letI : Finite (U J ⧸ M J S.field) := hfin
    let T : DegreeData.FiniteTower G := {
      top := S.field, middle := J, base := H, top_le_middle := hSJ, middle_le_base := hj,
      finiteTopQuotient := hfin, finiteBaseQuotient := @Finite.of_fintype _ fin }
    apply (@QuotientAddGroup.eq_zero_iff (B A H) _ W nW b).mpr
    exact (hW b).mpr ((native_norm A H J hj b).mpr
      ⟨relativeNorm A J S.field hSJ w,T.norm_trans_apply A w⟩)) (by
    rintro s t x y z ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ ⟨c,hc,rfl⟩
    have mem := additive s t a b c ((iff_prime D A V K E s a.val).mpr ha)
      ((iff_prime D A V K E t b.val).mpr hb) ((iff_prime D A V K E (s*t) c.val).mpr hc)
    apply sub_eq_zero.mp
    change cls c - (cls a + cls b) = 0
    rw [← map_add,← map_sub]
    apply (@QuotientAddGroup.eq_zero_iff (B A H) _ W nW _).mpr
    simpa [sub_add_eq_sub_sub] using mem)
  exact ⟨r,fun t x h => hr t (cls x) ⟨x,(iff_prime D A V K E t x.val).mp h,rfl⟩⟩
end
end TunnellPositiveLiftActual
end

theorem CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_case1Proof : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := TunnellPositiveLiftActual.actual


open CategoryTheory
open scoped Classical BigOperators Pointwise Topology
noncomputable section
lemma 𝔨 : type_of% @Subgroup.topologicalClosure_minimal := @Subgroup.topologicalClosure_minimal
lemma 𝔩 : type_of% @ClosedSubgroup.toSubgroup_injective := @ClosedSubgroup.toSubgroup_injective
lemma 𝔪 : type_of% @Subgroup.index_ne_zero_of_finite := @Subgroup.index_ne_zero_of_finite
lemma 𝔫 : type_of% @Subgroup.le_topologicalClosure := @Subgroup.le_topologicalClosure
lemma 𝔬 : type_of% @QuotientGroup.mk'_surjective := @QuotientGroup.mk'_surjective
lemma 𝔭 : type_of% @Cardinal.lt_aleph0_of_finite := @Cardinal.lt_aleph0_of_finite
lemma 𝔮 : type_of% @QuotientGroup.leftRel_apply := @QuotientGroup.leftRel_apply
lemma 𝔯 : type_of% @Subgroup.relIndex_top_right := @Subgroup.relIndex_top_right
lemma 𝔰 : type_of% @Subgroup.zpowers_eq_closure := @Subgroup.zpowers_eq_closure
lemma 𝔱 : type_of% @Nat.finite_of_card_ne_zero := @Nat.finite_of_card_ne_zero
lemma 𝔲 : type_of% @QuotientGroup.eq_one_iff := @QuotientGroup.eq_one_iff
lemma 𝔳 : type_of% @Subgroup.mem_subgroupOf := @Subgroup.mem_subgroupOf
lemma 𝔴 : type_of% @Subgroup.subset_closure := @Subgroup.subset_closure
lemma 𝔵 : type_of% @ZMod.intCast_surjective := @ZMod.intCast_surjective
lemma 𝔶 : type_of% @ZMod.val_natCast_of_lt := @ZMod.val_natCast_of_lt
lemma 𝔷 : type_of% @continuous_subtype_val := @continuous_subtype_val
abbrev 𝕬 : type_of% @QuotientGroup.leftRel := @QuotientGroup.leftRel
lemma 𝕭 : type_of% @Set.mem_singleton_iff := @Set.mem_singleton_iff
abbrev 𝕮 : type_of% @Multiplicative.ofAdd := @Multiplicative.ofAdd
abbrev 𝕯 : type_of% @Multiplicative.toAdd := @Multiplicative.toAdd
abbrev 𝕰 : type_of% @Function.Surjective := @Function.Surjective
lemma 𝕱 : type_of% @Subgroup.closure_le := @Subgroup.closure_le
lemma 𝕲 : type_of% @Finite.of_injective := @Finite.of_injective
abbrev 𝕳 : type_of% @Function.Injective := @Function.Injective
abbrev 𝕴 : type_of% @Function.Bijective := @Function.Bijective
abbrev 𝕵 : type_of% @Subgroup.inclusion := @Subgroup.inclusion
lemma 𝕶 : type_of% @Multiplicative.ext := @Multiplicative.ext
lemma 𝕷 : type_of% @Quotient.map'_mk'' := @Quotient.map'_mk''
abbrev 𝕸 : type_of% @QuotientGroup.mk' := @QuotientGroup.mk'
abbrev 𝕹 : type_of% @Equiv.ofBijective := @Equiv.ofBijective
abbrev 𝕺 : type_of% @QuotientGroup.mk := @QuotientGroup.mk
abbrev 𝕻 : type_of% @Fintype.ofFinite := @Fintype.ofFinite
lemma 𝕼 : type_of% @Quotient.out_eq' := @Quotient.out_eq'
lemma 𝕽 : type_of% @Finset.sum_congr := @Finset.sum_congr
abbrev 𝕾 : type_of% @Int.castRingHom := @Int.castRingHom
abbrev 𝕿 : type_of% @Cardinal.aleph0 := @Cardinal.aleph0
abbrev 𝖀 : type_of% @Quotient.map' := @Quotient.map'
abbrev 𝖁 : type_of% @Quotient.out := @Quotient.out
abbrev 𝖂 : type_of% @Subtype.val := @Subtype.val
lemma 𝖃 : type_of% @Subtype.ext := @Subtype.ext
lemma 𝖄 : type_of% @mul_assoc := @mul_assoc
abbrev 𝖅 : type_of% @congrArg := @congrArg
lemma 𝖆 : type_of% @map_mul := @map_mul
lemma 𝖇 : type_of% @map_inv := @map_inv
lemma 𝖈 : type_of% @map_add := @map_add
abbrev 𝖉 : type_of% @ClosedSubgroup := @ClosedSubgroup
abbrev 𝖊 : type_of% @IsTopologicalGroup := @IsTopologicalGroup
abbrev 𝖋 : type_of% @TopologicalSpace := @TopologicalSpace
abbrev 𝖌 : type_of% @TotallyDisconnectedSpace := @TotallyDisconnectedSpace
abbrev 𝖍 : type_of% @CompactSpace := @CompactSpace
abbrev 𝖎 : type_of% @T2Space := @T2Space
abbrev 𝖏 : type_of% @ContinuousMul := @ContinuousMul
abbrev 𝖐 : type_of% @Subgroup := @Subgroup
abbrev 𝖑 : type_of% @AddSubgroup := @AddSubgroup
abbrev 𝖒 : type_of% @Multiplicative := @Multiplicative
abbrev 𝖓 : type_of% @Cardinal := @Cardinal
abbrev 𝖔 : type_of% @Continuous := @Continuous
abbrev 𝖕 : type_of% @IsClosed := @IsClosed
abbrev 𝖖 : type_of% @Finite := @Finite
abbrev 𝖗 : type_of% @ZMod := @ZMod
abbrev 𝖘 : type_of% @Group := @Group
abbrev 𝖙 := Rep ℤ
section
abbrev ď {G : Type} [𝖘 G] [𝖋 G] (K L : 𝖉 G) : 𝖐 K.1 := L.1.subgroupOf K.1
abbrev ñ {G : Type} [𝖘 G] [𝖋 G] (K L : 𝖉 G) : Type := K.1 ⧸ ď K L
abbrev Ö {G : Type} [𝖘 G] [𝖋 G] (K L : 𝖉 G) : Prop := (ď K L).Normal
abbrev ä {G : Type} [𝖘 G] [𝖋 G] (K L : 𝖉 G) : Prop := 𝖖 (ñ K L)
end
section
section
namespace Subgroup
variable {G : Type} [𝖘 G]
def 𝓮 {H K M : 𝖐 G} (b : H ≤ K) :
    (↑(H.subgroupOf K) ⧸ (M.subgroupOf K).subgroupOf (H.subgroupOf K)) ≃
      (↑H ⧸ M.subgroupOf H) where
  toFun := 𝖀 (subgroupOfEquivOfLe b) (by
    intro x y a
    rw [𝔮] at a ⊢
    exact a)
  invFun := 𝖀 (subgroupOfEquivOfLe b).symm (by
    intro x y a
    rw [𝔮] at a ⊢
    exact a)
  left_inv q := by
    refine Quotient.inductionOn' q ?_
    intro x
    simpa only [𝕷] using
      𝖅 Quotient.mk'' ((subgroupOfEquivOfLe b).symm_apply_apply x)
  right_inv q := by
    refine Quotient.inductionOn' q ?_
    intro x
    simpa only [𝕷] using
      𝖅 Quotient.mk'' ((subgroupOfEquivOfLe b).apply_symm_apply x)
def Ľ {M L K : 𝖐 G} (a : M ≤ L) (b : L ≤ K) :
    (K ⧸ M.subgroupOf K) ≃
      (K ⧸ L.subgroupOf K) × (L ⧸ M.subgroupOf L) :=
  (quotientEquivProdOfLE (subgroupOf_mono K a)).trans
    (Equiv.prodCongr (Equiv.refl _) (𝓮 b))
end Subgroup
end
section
variable {G : Type} {D : Type} [𝖘 G] [𝖘 D]
def ϯ (d : G →* D) (L K : 𝖐 G) :
    ↑(K ⊓ d.ker) →* ↑(K ⊓ (L ⊔ d.ker)) :=
  𝕵 (inf_le_inf le_rfl le_sup_right)
lemma ϔ (d : G →* D) (L K : 𝖐 G)
    (x y : ↑(K ⊓ d.ker)) :
    𝕬 ((L ⊓ d.ker).subgroupOf (K ⊓ d.ker)) x y ↔
      𝕬 (L.subgroupOf (K ⊓ (L ⊔ d.ker)))
        (ϯ d L K x) (ϯ d L K y) := by
  simp only [𝔮, 𝔳, Subgroup.mem_inf]
  constructor
  · exact fun h ↦ h.1
  · intro h
    exact ⟨h, d.ker.mul_mem (d.ker.inv_mem x.2.2) y.2.2⟩
def Ĩ (d : G →* D) (L K : 𝖐 G) :
    (↑(K ⊓ d.ker) ⧸ (L ⊓ d.ker).subgroupOf (K ⊓ d.ker)) →
      (↑(K ⊓ (L ⊔ d.ker)) ⧸ L.subgroupOf (K ⊓ (L ⊔ d.ker))) :=
  𝖀 (ϯ d L K) fun x y h ↦
    (ϔ d L K x y).mp h
lemma ϗ (d : G →* D) (L K : 𝖐 G) :
    𝕳 (Ĩ d L K) := by
  intro b a
  refine Quotient.inductionOn₂ b a ?_
  intro x y h
  apply Quotient.eq''.mpr
  apply (ϔ d L K x y).mpr
  apply Quotient.eq''.mp
  simpa [Ĩ, 𝕷] using h
lemma ώ (d : G →* D) {L K : 𝖐 G}
    (g : L ≤ K) : 𝕰 (Ĩ d L K) := by
  intro q
  rcases q with ⟨z⟩
  have a : (z : G) ∈ d.ker ⊔ L := by
    rw [sup_comm]
    exact z.2.2
  obtain ⟨n, b, l, e, c⟩ :=
    (Subgroup.mem_sup_of_normal_left (s := d.ker) (t := L)).mp a
  have f : n ∈ K := by
    rw [show n = (z : G) * l⁻¹ by rw [← c]; simp]
    exact K.mul_mem z.2.1 (K.inv_mem (g e))
  let n' : ↑(K ⊓ d.ker) := ⟨n, f, b⟩
  refine ⟨Quotient.mk'' n', ?_⟩
  simp only [Ĩ, 𝕷]
  apply Quotient.eq''.mpr
  rw [𝔮, 𝔳]
  change n⁻¹ * (z : G) ∈ L
  rw [← c]
  simpa using e
def ϕ (d : G →* D) {L K : 𝖐 G} (a : L ≤ K) :
    (↑(K ⊓ d.ker) ⧸ (L ⊓ d.ker).subgroupOf (K ⊓ d.ker)) ≃
      (↑(K ⊓ (L ⊔ d.ker)) ⧸ L.subgroupOf (K ⊓ (L ⊔ d.ker))) :=
  𝕹 (Ĩ d L K)
    ⟨ϗ d L K,
      ώ d a⟩
lemma ύ (d : G →* D)
    {L K : 𝖐 G} (a : L ≤ K) :
    L.relIndex (K ⊓ (L ⊔ d.ker)) =
      (L ⊓ d.ker).relIndex (K ⊓ d.ker) := by
  unfold Subgroup.relIndex
  exact Nat.card_congr (ϕ d a).symm
lemma 𝒜 (d : G →* D)
    (L K : 𝖐 G) :
    (L.map d).relIndex (K.map d) =
      (K ⊓ (L ⊔ d.ker)).relIndex K := by
  rw [← Subgroup.relIndex_comap, Subgroup.comap_map_eq, ← Subgroup.inf_relIndex_right,
    inf_comm]
lemma Ĥ (d : G →* D) {L K : 𝖐 G}
    (a : L ≤ K) :
    L.relIndex K =
      (L.map d).relIndex (K.map d) * (L ⊓ d.ker).relIndex (K ⊓ d.ker) := by
  rw [𝒜,
    ← ύ d a, mul_comm]
  exact (Subgroup.relIndex_mul_relIndex L (K ⊓ (L ⊔ d.ker)) K
    (fun x hx ↦ ⟨a hx, (show L ≤ L ⊔ d.ker from le_sup_left) hx⟩) inf_le_left).symm
def þ (L K : 𝖐 G) : 𝖓 :=
  Cardinal.mk (K ⧸ L.subgroupOf K)
def ê {L K : 𝖐 G} (_ : L ≤ K) : 𝖓 :=
  þ L K
lemma ų {M L K : 𝖐 G}
    (a : M ≤ L) (b : L ≤ K) :
    ê a * ê b =
      ê (a.trans b) := by
  rw [mul_comm, ê, ê,
    ê, þ, þ,
    þ, Cardinal.mul_def]
  exact Cardinal.mk_congr (Subgroup.Ľ a b).symm
def Ŧ (d : G →* D) (K : 𝖐 G) :
    K →* K.map d where
  toFun x := ⟨d x.1, ⟨x.1, x.2, rfl⟩⟩
  map_one' := 𝖃 (map_one d)
  map_mul' x y := 𝖃 (𝖆 d x.1 y.1)
lemma 𝒮 (d : G →* D) (K : 𝖐 G) :
    𝕰 (Ŧ d K) := by
  rintro ⟨_, x, a, rfl⟩
  exact ⟨⟨x, a⟩, rfl⟩
lemma Ρ (d : G →* D)
    (H : 𝖐 D) (K : 𝖐 G) (x y : K) :
    𝕬 ((H.comap d).subgroupOf K) x y ↔
      𝕬 (H.subgroupOf (K.map d))
        (Ŧ d K x) (Ŧ d K y) := by
  simp only [𝔮, 𝔳,
    Subgroup.mem_comap]
  change d (x.1⁻¹ * y.1) ∈ H ↔ (d x.1)⁻¹ * d y.1 ∈ H
  rw [𝖆, 𝖇]
def ō (d : G →* D)
    (H : 𝖐 D) (K : 𝖐 G) :
    (K ⧸ (H.comap d).subgroupOf K) →
      (K.map d ⧸ H.subgroupOf (K.map d)) :=
  𝖀 (Ŧ d K) fun x y h ↦
    (Ρ d H K x y).mp h
lemma 𝒿 (d : G →* D)
    (H : 𝖐 D) (K : 𝖐 G) :
    𝕳 (ō d H K) := by
  intro b a
  refine Quotient.inductionOn₂ b a ?_
  intro x y h
  apply Quotient.eq''.mpr
  apply (Ρ d H K x y).mpr
  apply Quotient.eq''.mp
  simpa [ō, 𝕷] using h
lemma 𝒶 (d : G →* D)
    (H : 𝖐 D) (K : 𝖐 G) :
    𝕰 (ō d H K) := by
  intro q
  refine Quotient.inductionOn' q ?_
  intro z
  obtain ⟨x, rfl⟩ := 𝒮 d K z
  exact ⟨Quotient.mk'' x, by
    simp only [ō, 𝕷]⟩
def 𝓬 (d : G →* D)
    (H : 𝖐 D) (K : 𝖐 G) :
    (K ⧸ (H.comap d).subgroupOf K) ≃
      (K.map d ⧸ H.subgroupOf (K.map d)) :=
  𝕹 (ō d H K)
    ⟨𝒿 d H K,
      𝒶 d H K⟩
def 𝓞 (d : G →* D)
    (L K : 𝖐 G) :
    (K ⧸ (K ⊓ (L ⊔ d.ker)).subgroupOf K) ≃
      (K.map d ⧸ (L.map d).subgroupOf (K.map d)) := by
  have a :
      ((L.map d).comap d).subgroupOf K =
        (K ⊓ (L ⊔ d.ker)).subgroupOf K := by
    ext x
    simp only [𝔳, Subgroup.mem_inf]
    rw [Subgroup.comap_map_eq]
    exact (and_iff_right x.2).symm
  exact (Subgroup.quotientEquivOfEq a.symm).trans
    (𝓬 d (L.map d) K)
lemma Λ (d : G →* D) (L K : 𝖐 G) :
    þ (L.map d) (K.map d) = þ (K ⊓ (L ⊔ d.ker)) K :=
  Cardinal.mk_congr (𝓞 d L K).symm
lemma θ (d : G →* D)
    {L K : 𝖐 G} (a : L ≤ K) :
    ê
      (show L ⊓ d.ker ≤ K ⊓ d.ker from inf_le_inf a le_rfl) =
      ê
        (show L ≤ K ⊓ (L ⊔ d.ker) from fun _ hx ↦
          ⟨a hx, (show L ≤ L ⊔ d.ker from le_sup_left) hx⟩) := Cardinal.mk_congr (ϕ d a)
lemma ψ (d : G →* D) {L K : 𝖐 G} (a : L ≤ K) :
    ê a =
      ê (Subgroup.map_mono (f := d) a) *
        ê (show L ⊓ d.ker ≤ K ⊓ d.ker from inf_le_inf a le_rfl) := by
  have c : L ≤ K ⊓ (L ⊔ d.ker) := fun _ hx => ⟨a hx, le_sup_left (b := d.ker) hx⟩
  rw [← ų c inf_le_left, mul_comm]
  congr 1
  · exact (Λ d L K).symm
  · exact (θ d a).symm
end
variable {G : Type} [𝖘 G] [𝖋 G]
section
open Set
section
variable {G : Type} [𝖘 G] [𝖋 G] [𝖊 G]
def æ (X : Set G) : Prop :=
  (Subgroup.closure X).topologicalClosure = ⊤
lemma 𝒵 {X : Set G} :
    æ (G := G) X ↔
      Dense ((Subgroup.closure X : 𝖐 G) : Set G) := by
  rw [æ, SetLike.ext'_iff, Subgroup.topologicalClosure_coe,
    Subgroup.coe_top, dense_iff_closure_eq]
def Ú (X : Set G) : 𝖉 G where
  toSubgroup := (Subgroup.closure X).topologicalClosure
  isClosed' := Subgroup.isClosed_topologicalClosure _
def Ĵ {A : Type} (φ : A → G) :
    A → (Ú (G := G) (Set.range φ) : 𝖐 G) :=
  fun a =>
    ⟨φ a, 𝔫 _
      (𝔴 ⟨a, rfl⟩)⟩
lemma ź {A : Type}
    (φ : A → G) :
    æ
      (G := (Ú (G := G) (Set.range φ) : 𝖐 G))
      (Set.range (Ĵ (G := G) φ)) := by
  let K := Ú (G := G) (Set.range φ)
  let φK : A → (K : 𝖐 G) := Ĵ (G := G) φ
  let L : 𝖐 (K : 𝖐 G) := Subgroup.closure (Set.range φK)
  have c :
      Subgroup.map (K : 𝖐 G).subtype L =
        Subgroup.closure (Set.range φ) := by
    refine le_antisymm ?_ ?_
    · rw [Subgroup.map_le_iff_le_comap, 𝕱]
      rintro y ⟨a, rfl⟩
      exact 𝔴 ⟨a, rfl⟩
    · rw [𝕱]
      rintro y ⟨a, rfl⟩
      exact ⟨φK a, 𝔴 ⟨a, rfl⟩, rfl⟩
  have b :
      ((𝖂 : ↥(K : 𝖐 G) → G) ''
          ((L : 𝖐 ↥(K : 𝖐 G)) : Set ↥(K : 𝖐 G))) =
        ((Subgroup.map (K : 𝖐 G).subtype L : 𝖐 G) : Set G) := by
    ext y
    constructor
    · rintro ⟨z, e, rfl⟩
      exact ⟨z, e, rfl⟩
    · rintro ⟨z, e, d⟩
      exact ⟨z, e, d⟩
  rw [𝒵, dense_iff_closure_eq]
  ext y
  constructor
  · intro _
    simp [mem_univ]
  · intro _
    rw [closure_subtype]
    rw [b, c]
    exact y.2
lemma Ϣ
    {H : Type} [𝖘 H] [𝖋 H] [𝖊 H]
    (φ : G →ₜ* H) {X : Set G} {y : G}
    (b : y ∈ (Ú (G := G) X : 𝖐 G)) :
    φ y ∈ (Ú (G := H) (φ '' X) : 𝖐 H) := by
  let K :=
    (Ú (G := H) (φ '' X) : 𝖐 H).comap
      (φ : G →* H)
  have d : X ⊆ K := by
    intro x c
    exact 𝔫 _
      (𝔴 ⟨x, c, rfl⟩)
  have a : 𝖕 (K : Set G) := by
    exact (Ú (G := H) (φ '' X)).isClosed'.preimage
      φ.continuous
  exact
    (𝔨 _
      ((𝕱 (K := K)).2 d) a) b
lemma Ě
    {H : Type} [𝖘 H] [𝖋 H] [𝖊 H]
    (φ : G →ₜ* H) (x : G) {y : G}
    (a : y ∈
      (Ú (G := G) ({x} : Set G) : 𝖐 G)) :
    φ y ∈
      (Ú (G := H) ({φ x} : Set H) : 𝖐 H) := by
  simpa using
    (Ϣ (G := G) (H := H) φ
      (X := ({x} : Set G)) a)
lemma Ů
    {H : Type} [𝖘 H] [𝖋 H] [𝖊 H]
    (f : 𝖒 ℤ →* H) (hf : DenseRange f) :
    æ
      (G := H) ({f (𝕮 1)} : Set H) := by
  let g := f (𝕮 1)
  have b :
      Set.range f ⊆
        (((Subgroup.closure ({g} : Set H)).topologicalClosure : 𝖐 H) :
          Set H) := by
    intro y e
    rcases e with ⟨n, rfl⟩
    have d : f n ∈ Subgroup.zpowers g := by
      have c : f n = g ^ n.toAdd := by
        simpa [g] using (MonoidHom.apply_mint (f := f) (n := n))
      rw [c]
      exact (Subgroup.zpowers g).zpow_mem (Subgroup.mem_zpowers g) n.toAdd
    exact 𝔫 _
      (by simpa [g, 𝔰] using d)
  have a :
      closure (Set.range f) ⊆
        (((Subgroup.closure ({g} : Set H)).topologicalClosure : 𝖐 H) :
          Set H) :=
    closure_minimal b (Subgroup.isClosed_topologicalClosure _)
  rw [æ]
  apply top_unique
  intro x _hx
  have hx' : x ∈ closure (Set.range f) := by
    rw [hf.closure_range]
    simp [mem_univ]
  exact a hx'
lemma Ū
    {H : Type} [𝖘 H] [𝖋 H] [𝖊 H]
    (f : G →* H) (hf : 𝖔 f) (a : 𝕰 f)
    {X : Set G} (d : æ (G := G) X) :
    æ (G := H) (f '' X) := by
  have c :
      (Subgroup.closure X).map f = Subgroup.closure (f '' X) := by
    simpa using MonoidHom.map_closure f X
  have b :
      ((Subgroup.closure X).map f).topologicalClosure = ⊤ := by
    exact DenseRange.topologicalClosure_map_subgroup
      (f := f) (hf := hf) (hf' := a.denseRange)
      (by simpa [æ] using d)
  rw [æ, ← c]
  exact b
lemma ţ
    (N : 𝖐 G) [N.Normal]
    {X : Set G} (a : æ (G := G) X) :
    æ
      (G := G ⧸ N) ((𝕸 N) '' X) :=
  Ū
    (G := G) (H := G ⧸ N) (𝕸 N)
    continuous_quotient_mk' (𝔬 N) a
end
end
abbrev ă : Type := (𝕾 (∀ n : ℕ+, 𝖗 (n : ℕ))).range.topologicalClosure
instance : 𝖍 ă :=
  Topology.IsClosedEmbedding.compactSpace
    (Subring.isClosed_topologicalClosure _).isClosedEmbedding_subtypeVal
def ù (n : ℕ) (a : 0 < n) : ContinuousAddMonoidHom ă (𝖗 n) where
  toFun x := x.1 ⟨n, a⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  continuous_toFun := (continuous_apply (A := fun k : ℕ+ => 𝖗 (k : ℕ)) ⟨n, a⟩).comp 𝔷
@[simp] lemma 𝓱 (n : ℕ) (b : 0 < n) (a : ℤ) :
    ù n b (a : ă) = (a : 𝖗 n) := rfl
@[simp] lemma 𝔣 (n : ℕ) (a : 0 < n) :
    ù n a (1 : ă) = 1 := by
  simpa [Int.cast_one] using 𝓱 n a 1
lemma 𝔟 {x y : ă} (h : ∀ n (a : 0 < n), ù n a x = ù n a y) :
    x = y := 𝖃 <| funext fun ⟨n, a⟩ => h n a
lemma Ϭ {m n : ℕ} (d : 0 < m) (c : 0 < n) (b : m ∣ n) (x : ă) :
    ZMod.castHom b (𝖗 m) (ù n c x) = ù m d x :=
  (show Set.EqOn (fun z : ∀ k : ℕ+, 𝖗 (k : ℕ) => ZMod.castHom b (𝖗 m) (z ⟨n, c⟩))
    (fun z => z ⟨m, d⟩) ((𝕾 (∀ k : ℕ+, 𝖗 (k : ℕ))).range : Set _) by
      rintro _ ⟨a, rfl⟩; exact map_intCast (ZMod.castHom b (𝖗 m)) a).closure
    (continuous_of_discreteTopology.comp (continuous_apply (A := fun k : ℕ+ => 𝖗 (k : ℕ)) ⟨n, c⟩))
    (continuous_apply (A := fun k : ℕ+ => 𝖗 (k : ℕ)) ⟨m, d⟩) x.2
lemma 𝒢 : DenseRange (𝕾 ă) := by
  let R := (𝕾 (∀ n : ℕ+, 𝖗 (n : ℕ))).range
  have a : DenseRange (Set.inclusion (Subring.le_topologicalClosure R)) :=
    (denseRange_inclusion_iff _).2 Set.Subset.rfl
  exact a.comp (𝕾 (∀ n : ℕ+, 𝖗 (n : ℕ))).rangeRestrict_surjective.denseRange
    (continuous_inclusion _)
lemma 𝓅 :
    æ (G := 𝖒 ă) {𝕮 (1 : ă)} := by
  let f :=
    AddMonoidHom.toMultiplicative (𝕾 ă).toAddMonoidHom
  have hf : DenseRange f := by
    have c : DenseRange (𝕮 : ă → 𝖒 ă) :=
      Function.Surjective.denseRange fun x => ⟨𝕯 x, rfl⟩
    have b : DenseRange (𝕯 : 𝖒 ℤ → ℤ) :=
      Function.Surjective.denseRange fun a => ⟨𝕮 a, rfl⟩
    simpa [f, Function.comp_def] using (c.comp 𝒢 continuous_id).comp b continuous_of_discreteTopology
  simpa [f] using Ů f hf
lemma Ň :
    𝕳 (fun n : ℕ =>
      (𝕮 (1 : ă)) ^ n) := by
  intro a b h
  let m := a + b + 1
  have g : 0 < m := by simp [m]
  have j : a < m := by omega
  have i : b < m := by omega
  have e := 𝖅 𝕯 h
  have habAdd' : a • (1 : ă) = b • (1 : ă) := by
    simpa using e
  have c := 𝖅 (fun z : ă => ù m g z) habAdd'
  have d : ù m g (1 : ă) = 1 :=
    rfl
  change ù m g (a • (1 : ă)) =
      ù m g (b • (1 : ă)) at c
  rw [map_nsmul, map_nsmul, d] at c
  have f := 𝖅 ZMod.val c
  simpa [𝔶 j, 𝔶 i] using f
def Ą (n : ℕ) : ContinuousAddMonoidHom ă ă where
  toFun := fun x => n • x
  map_zero' := nsmul_zero n
  map_add' := fun x y => nsmul_add x y n
  continuous_toFun := continuous_nsmul n
@[simp]
lemma 𝔉 (n : ℕ) (x : ă) :
    Ą n x = n • x :=
  rfl
lemma 𝓡
    {n m : ℕ} (f : 0 < n) {a b : 𝖗 (n * m)}
    (h : n • a = n • b) :
    ZMod.castHom (show m ∣ n * m from ⟨n, by simp [Nat.mul_comm]⟩) (𝖗 m) a =
      ZMod.castHom (show m ∣ n * m from ⟨n, by simp [Nat.mul_comm]⟩) (𝖗 m) b := by
  rcases 𝔵 a with ⟨a, rfl⟩
  rcases 𝔵 b with ⟨b, rfl⟩
  rw [ZMod.castHom_apply, ZMod.castHom_apply]
  rw [ZMod.cast_intCast
      (R := 𝖗 m) (n := n * m) (m := m)
      (show m ∣ n * m from ⟨n, by simp [Nat.mul_comm]⟩) a,
    ZMod.cast_intCast
      (R := 𝖗 m) (n := n * m) (m := m)
      (show m ∣ n * m from ⟨n, by simp [Nat.mul_comm]⟩) b]
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have c : (n • ((a - b : ℤ) : 𝖗 (n * m))) = 0 := by
    rw [Int.cast_sub, nsmul_sub, h, sub_self]
  have d : ((n * m : ℕ) : ℤ) ∣ (n : ℤ) * (a - b) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [nsmul_eq_mul, Int.cast_natCast, Int.cast_mul] using c
  have e : (n : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt f
  apply (mul_dvd_mul_iff_left e).mp
  simpa [Nat.cast_mul] using d
lemma ć {n : ℕ} (e : 0 < n) :
    𝕳 (Ą n) := by
  intro x y c
  apply 𝔟
  intro m d
  have a := Nat.mul_pos e d
  have b : m ∣ n * m := ⟨n, by simp [Nat.mul_comm]⟩
  have f : n • ù (n * m) a x =
      n • ù (n * m) a y := by
    simpa only [𝔉, map_nsmul] using
      𝖅 (fun z : ă => ù (n * m) a z) c
  rw [← Ϭ d a b x,
    ← Ϭ d a b y]
  exact 𝓡 e f
lemma ϝ (n : ℕ) :
    𝖕 ((Ą n).1.range : Set ă) := by
  rw [AddMonoidHom.coe_range]
  exact (isCompact_range (map_continuous (Ą n))).isClosed
lemma 𝓢 (n : ℕ) (b : 0 < n) :
    𝕰 (ù n b) := by
  intro a
  rcases 𝔵 a with ⟨a, rfl⟩
  exact ⟨(𝕾 ă) a, rfl⟩
@[simp]
lemma 𝔑 (n : ℕ) (a : ℤ) :
    Ą n ((𝕾 ă) a) =
      (𝕾 ă) ((n : ℤ) * a) := by
  apply 𝔟
  intro m b
  simp [nsmul_eq_mul]
lemma Ŵ (n : ℕ) (g : 0 < n) :
    (Ą n).1.range =
      (ù n g).1.ker := by
  apply AddSubgroup.ext
  intro y
  constructor
  · rintro ⟨x, rfl⟩
    change n • ù n g x = 0
    simp [nsmul_eq_mul]
  · intro hy
    let K :=
      ((ù n g).1.ker : Set ă)
    let D :=
      Set.range (𝕾 ă)
    have f : IsOpen K := by
      have c : IsOpen ({0} : Set (𝖗 n)) := isOpen_discrete _
      exact c.preimage (map_continuous (ù n g))
    have e : Dense D := by
      exact 𝒢
    have j : K ∩ D ⊆
        ((Ą n).1.range : Set ă) := by
      rintro _ ⟨hzK, a, rfl⟩
      have i : (a : 𝖗 n) = 0 := by
        simpa [K] using hzK
      have h : (n : ℤ) ∣ a :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd a n).mp i
      rcases h with ⟨b, rfl⟩
      refine ⟨(𝕾 ă) b, ?_⟩
      exact 𝔑 n b
    have d :=
      (e.open_subset_closure_inter f) hy
    exact (closure_minimal j (ϝ n)) d
lemma Φ (n : ℕ) (a : 0 < n) :
    (Ą n).1.range.index = n := by
  let : NeZero n := ⟨a.ne'⟩
  rw [Ŵ n a,
    AddSubgroup.index_ker]
  rw [AddMonoidHom.range_eq_top_of_surjective
    (ù n a).1 (𝓢 n a)]
  calc
    Nat.card (↑(⊤ : 𝖑 (𝖗 n))) = Nat.card (𝖗 n) :=
      Nat.card_congr
        { toFun := fun x => x.1
          invFun := fun x => ⟨x, AddSubgroup.mem_top x⟩
          left_inv := fun x => 𝖃 rfl
          right_inv := fun _ => rfl }
    _ = n := Nat.card_zmod n
lemma ż
    (H : 𝖑 ă) (e : H.index ≠ 0) :
    H = (Ą H.index).1.range := by
  have c : (Ą H.index).1.range ≤ H := by
    rintro y ⟨x, rfl⟩
    exact H.nsmul_index_mem x
  have a :=
    Φ H.index (Nat.pos_of_ne_zero e)
  have b :
      (Ą H.index).1.range.relIndex H = 1 := by
    have d :=
      (AddSubgroup.relIndex_mul_index c).trans a
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero e)
    simpa [one_mul] using d
  exact le_antisymm (AddSubgroup.relIndex_eq_one.mp b) c
lemma Ψ
    (H : 𝖑 ă) {n : ℕ} (b : 0 < n) (a : H.index = n) :
    H = (Ą n).1.range := by
  subst n
  exact ż H
    (Nat.ne_of_gt b)
def Ż (n : ℕ) (a : 0 < n) :
    ă ≃ₜ+ (Ą n).1.range := by
  let e :=
    AddMonoidHom.ofInjective (ć a)
  have b : 𝖔 e := by
    exact Continuous.subtype_mk (map_continuous (Ą n)) fun x => ⟨x, rfl⟩
  let h :=
    b.homeoOfEquivCompactToT2
  exact
    { e with
      continuous_toFun := h.continuous
      continuous_invFun := h.symm.continuous }
def ŕ (n : ℕ) (a : 0 < n) :
    ContinuousAddMonoidHom ((Ą n).1.range) ă :=
  { toAddMonoidHom := (Ż n a).symm.toAddMonoidHom, continuous_toFun := (Ż n a).symm.continuous }
@[simp]
lemma ς (n : ℕ) (a : 0 < n)
    (y : (Ą n).1.range) :
    Ą n (ŕ n a y) = y.1 :=𝖅 𝖂 ((Ż n a).apply_symm_apply y)
@[simp]
lemma 𝓲 (n : ℕ) (a : 0 < n) (x : ă) :
    ŕ n a
      ⟨Ą n x, ⟨x, rfl⟩⟩ = x :=(Ż n a).symm_apply_apply x
abbrev Ĕ : Type := 𝖒 ă
structure Ë (G : Type) [𝖘 G] [𝖋 G] where
  é : G →ₜ* Ĕ
  𝔈 : 𝕰 é
def ã (G : Type) [𝖘 G] [𝖋 G] : 𝖉 G where
  toSubgroup := ⊤
  isClosed' := isClosed_univ
@[simp]
lemma 𝓻 (G : Type) [𝖘 G] [𝖋 G] :
    (ã G).1 = ⊤ :=
  rfl
lemma ę (K : 𝖉 G) :
    K ≤ (ã G) :=
  fun _ _ => trivial
namespace Ë
section
variable (D : Ë G)
def 𝔧 : 𝖉 G where
  toSubgroup := D.é.1.ker
  isClosed' := by
    exact isClosed_eq D.é.continuous_toFun continuous_const
def ϑ (K : 𝖉 G) :
    K.1 →ₜ* Ĕ where
  toMonoidHom := D.é.1.comp K.1.subtype
  continuous_toFun := D.é.continuous_toFun.comp 𝔷
def Ş (K : 𝖉 G) : 𝖐 Ĕ :=
  (D.ϑ K).1.range
lemma Ś (K : 𝖉 G) :
    D.Ş K = K.1.map D.é.1 := by
  ext z
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k.1, k.2, rfl⟩
  · rintro ⟨g, a, rfl⟩
    exact ⟨⟨g, a⟩, rfl⟩
def Ģ (K : 𝖉 G) : 𝖉 G :=
  K ⊓ D.𝔧
@[simp]
lemma 𝓸 (K : 𝖉 G) (g : G) :
    g ∈ D.Ģ K ↔ g ∈ K ∧ D.é g = 1 :=
  Iff.rfl
def ĝ (K : 𝖉 G) :
    𝖐 K.1 :=
  (D.ϑ K).1.ker
instance 𝔖 (K : 𝖉 G) :
    (D.ĝ K).Normal := by
  rw [ĝ]
  infer_instance
@[simp]
lemma ϓ (K : 𝖉 G)
    (k : K.1) : k ∈ D.ĝ K ↔ D.é k.1 = 1 :=
  Iff.rfl
def Ō
    (K : 𝖉 G) : 𝖓 :=
  ê
    (show D.Ş K ≤ (⊤ : 𝖐 Ĕ) from le_top)
def Į (K : 𝖉 G) : Type :=
  (⊤ : 𝖐 Ĕ) ⧸ (D.Ş K).subgroupOf ⊤
end
structure Â (D : Ë G) where
  À : 𝖉 G
  𝒾 : 𝖖 (D.Į À)
namespace Â
variable {D : Ë G}
instance (K : Â D) :
    𝖖 (D.Į K.À) :=
  K.𝒾
def Î (K : Â D) : ℕ+ := by
  letI : Nonempty (D.Į K.À) := ⟨𝕺 1⟩
  exact ⟨Nat.card (D.Į K.À), Nat.card_pos⟩
@[simp] lemma 𝒪 (K : Â D) :
    (K.Î : ℕ) = Nat.card (D.Į K.À) :=
  rfl
@[simp] lemma κ
    (K : Â D) :
    D.Ō K.À = ((K.Î : ℕ) : 𝖓) := by
  change Cardinal.mk (D.Į K.À) =
    (Nat.card (D.Į K.À) : 𝖓)
  exact Nat.cast_card.symm
end Â
structure ú (G : Type) [𝖘 G] [𝖋 G] where
  À : 𝖉 G
  á : 𝖉 G
  î : À ≤ á
namespace ú
def 𝓿 (E : ú G) : 𝖐 E.á.1 :=
  ď E.á E.À
def 𝒲 (E : ú G) : Type :=
  E.á.1 ⧸ E.𝓿
def Ũ (E : ú G) : 𝖓 :=
  ê E.î
def Ă
    (E : ú G) (D : Ë G) : 𝖓 :=
  ê (Subgroup.map_mono (f := D.é.1) E.î)
def ē
    (E : ú G) (D : Ë G) : 𝖓 :=
  ê
    (show E.À.1 ⊓ D.é.1.ker ≤
      E.á.1 ⊓ D.é.1.ker from
        inf_le_inf E.î le_rfl)
lemma ħ
    (E : ú G) (D : Ë G) :
    E.Ũ =
      E.Ă D *
        E.ē D := by
  simpa [Ũ, Ă,
    ē] using
    (ψ
      D.é.1 E.î)
lemma ť
    (E : ú G) (D : Ë G) :
    E.Ă D * D.Ō E.á =
      D.Ō E.À := by
  change
    þ
        (E.À.1.map D.é.1)
        (E.á.1.map D.é.1) *
      þ (D.Ş E.á) (⊤ : 𝖐 Ĕ) =
        þ (D.Ş E.À) (⊤ : 𝖐 Ĕ)
  rw [D.Ś,
    D.Ś]
  simpa [ê] using
    (ų
      (Subgroup.map_mono (f := D.é.1) E.î)
      (show E.á.1.map D.é.1 ≤
        (⊤ : 𝖐 Ĕ) from le_top))
structure 𝔓 (G : Type) [𝖘 G] [𝖋 G] where
  𝔊 : 𝖉 G
  Ϥ : 𝖉 G
  á : 𝖉 G
  ł : 𝔊 ≤ Ϥ
  ĺ : Ϥ ≤ á
namespace 𝔓
variable (T : 𝔓 G)
def 𝔇 : ú G where
  À := T.𝔊
  á := T.Ϥ
  î := T.ł
def 𝓼 : ú G where
  À := T.Ϥ
  á := T.á
  î := T.ĺ
def χ : ú G where
  À := T.𝔊
  á := T.á
  î := T.ł.trans T.ĺ
lemma 𝔃 :
    T.𝔇.Ũ * T.𝓼.Ũ =
      T.χ.Ũ := ų T.ł T.ĺ
end 𝔓
def Ĺ (E : ú G) (D : Ë G) : Prop :=
  E.á.1 ⊓ D.é.1.ker ≤ E.À.1
end ú
structure ě (G : Type) [𝖘 G] [𝖋 G]
    extends ú G where
  ý :
    ä toú.á toú.À
namespace ě
variable (E : ě G)
def 𝓿 : 𝖐 E.á.1 :=
  ď E.á E.À
def 𝒲 : Type :=
  E.á.1 ⧸ E.𝓿
def Ĺ (D : Ë G) : Prop :=
  E.toú.Ĺ D
instance 𝔦 :
    𝖖 E.𝒲 := by
  simpa [𝒲, 𝓿] using E.ý
instance 𝔔 :
    ä E.á E.À :=
  E.ý
lemma 𝓥 :
    E.toú.Ũ < 𝕿 :=𝔭 _
lemma Ŷ (D : Ë G) :
    E.toú.Ă D < 𝕿 ∧
      E.toú.ē D < 𝕿 := by
  have b : E.toú.Ă D ≠ 0 := Cardinal.mk_ne_zero _
  have a : E.toú.ē D ≠ 0 := Cardinal.mk_ne_zero _
  apply (Cardinal.mul_lt_aleph0_iff_of_ne_zero b a).mp
  rw [← E.toú.ħ D]
  exact E.𝓥
lemma ŗ (D : Ë G) :
    E.toú.Ă D < 𝕿 :=
  (E.Ŷ D).1
lemma Ω (D : Ë G) :
    E.toú.ē D < 𝕿 :=
  (E.Ŷ D).2
instance 𝔜 (D : Ë G) :
    𝖖
      (↥(E.á.1.map D.é.1) ⧸
        (E.À.1.map D.é.1).subgroupOf
          (E.á.1.map D.é.1)) := by
  apply Cardinal.lt_aleph0_iff_finite.mp
  simpa [ú.Ă,
    ê, þ] using
      E.ŗ D
instance 𝔒 (D : Ë G) :
    𝖖
      (↥(E.á.1 ⊓ D.é.1.ker) ⧸
        (E.À.1 ⊓ D.é.1.ker).subgroupOf
          (E.á.1 ⊓ D.é.1.ker)) := by
  apply Cardinal.lt_aleph0_iff_finite.mp
  simpa [ú.ē,
    ê, þ] using
      E.Ω D
def é : ℕ+ :=
  by
    letI : Nonempty E.𝒲 :=
      ⟨𝕺 1⟩
    exact ⟨Nat.card E.𝒲, Nat.card_pos⟩
def Î (D : Ë G) : ℕ+ :=
  ⟨Nat.card
      (↥(E.á.1.map D.é.1) ⧸
        (E.À.1.map D.é.1).subgroupOf
          (E.á.1.map D.é.1)),
    Nat.card_pos⟩
def ο (D : Ë G) : ℕ+ :=
  ⟨Nat.card
      (↥(E.á.1 ⊓ D.é.1.ker) ⧸
        (E.À.1 ⊓ D.é.1.ker).subgroupOf
          (E.á.1 ⊓ D.é.1.ker)),
    Nat.card_pos⟩
@[simp] lemma 𝔏 :
    (E.é : ℕ) = Nat.card E.𝒲 :=
  rfl
@[simp] lemma 𝒪 (D : Ë G) :
    (E.Î D : ℕ) =
      Nat.card
        (↥(E.á.1.map D.é.1) ⧸
          (E.À.1.map D.é.1).subgroupOf
            (E.á.1.map D.é.1)) :=
  rfl
@[simp] lemma 𝓳 (D : Ë G) :
    (E.ο D : ℕ) =
      Nat.card
        (↥(E.á.1 ⊓ D.é.1.ker) ⧸
          (E.À.1 ⊓ D.é.1.ker).subgroupOf
            (E.á.1 ⊓ D.é.1.ker)) :=
  rfl
@[simp] lemma 𝔁 :
    E.À.1.relIndex E.á.1 = (E.é : ℕ) := by
  rw [Subgroup.relIndex, Subgroup.index, E.𝔏]
  rfl
@[simp] lemma 𝒰 :
    (ď E.á E.À).index = (E.é : ℕ) := by
  rw [Subgroup.index, E.𝔏]
  rfl
@[simp] lemma 𝒷 (D : Ë G) :
    (E.À.1.map D.é.1).relIndex
        (E.á.1.map D.é.1) =
      (E.Î D : ℕ) := by
  rw [Subgroup.relIndex, Subgroup.index, E.𝒪]
@[simp] lemma Ť (D : Ë G) :
    (E.À.1 ⊓ D.é.1.ker).relIndex
        (E.á.1 ⊓ D.é.1.ker) =
      (E.ο D : ℕ) := by
  rw [Subgroup.relIndex, Subgroup.index, E.𝓳]
lemma Μ (D : Ë G) :
    (E.é : ℕ) =
      (E.Î D : ℕ) * (E.ο D : ℕ) := by
  rw [← E.𝔁, ← E.𝒷 D,
    ← E.Ť D]
  exact Ĥ
    D.é.1 E.î
lemma ϊ (D : Ë G)
    (b : E.Ĺ D) :
    (E.ο D : ℕ) = 1 := by
  rw [← E.Ť D,
    Subgroup.relIndex_eq_one]
  intro x a
  exact ⟨b a, a.2⟩
lemma ı (D : Ë G)
    (a : E.Ĺ D) :
    (E.Î D : ℕ) = (E.é : ℕ) := by
  rw [E.Μ D,
    E.ϊ D a, mul_one]
@[simp] lemma Ϧ (D : Ë G) :
    E.toú.Ă D =
      ((E.Î D : ℕ) : 𝖓) :=(Nat.cast_card).symm
end ě
structure ŋ (G : Type) [𝖘 G] [𝖋 G]
    extends ú.𝔓 G where
  finiteTopQuotient : 𝖖 to𝔓.𝔇.𝒲
  finiteBaseQuotient : 𝖖 to𝔓.𝓼.𝒲
namespace ŋ
variable (T : ŋ G)
instance 𝔤 :
    ä T.Ϥ T.𝔊 :=
  T.finiteTopQuotient
instance 𝔢 :
    ä T.á T.Ϥ :=
  T.finiteBaseQuotient
end ŋ
namespace Â
variable {D : Ë G}
end Â
structure Ď (D : Ë G) where
  À : Â D
  á : Â D
  î : À.À ≤ á.À
  ý :
    ä á.À À.À
namespace Ď
variable {D : Ë G}
def õ (E : Ď D) :
    ě G where
  À := E.À.À
  á := E.á.À
  î := E.î
  ý := E.ý
def Î (E : Ď D) : ℕ+ :=
  E.õ.Î D
end Ď
end Ë
structure Æ (G : Type) [𝖘 G] [𝖋 G] where
  À : 𝖉 G
  Ļ : ä (ã G) À
namespace Æ
lemma 𝓓 (K L : Æ G)
    (h : K.À = L.À) : K = L := by
  cases K with
  | mk K hK =>
    cases L with
    | mk L hL =>
      cases h
      rfl
def õ (K : Æ G) :
    Ë.ě G where
  À := K.À
  á := ã G
  î := ę K.À
  ý := K.Ļ
instance (K : Æ G) :
    ä (ã G) K.À :=
  K.Ļ
abbrev Ñ
    (K : Æ G) (D : Ë G) :
    Ë.Â D where
  À := K.À
  𝒾 := by
    apply Cardinal.lt_aleph0_iff_finite.mp
    change
      þ (D.Ş K.À)
        (⊤ : 𝖐 Ĕ) < 𝕿
    rw [D.Ś]
    have a :
        (ã G).1.map D.é.1 = ⊤ := by
      rw [𝓻]
      exact Subgroup.map_top_of_surjective _ D.𝔈
    rw [← a]
    simpa [Æ.õ,
      Ë.ú.Ă, ê] using
      K.õ.ŗ D
def Î (K : Æ G)
    (D : Ë G) : ℕ+ :=
  (K.Ñ D).Î
end Æ
structure Ò (G : Type)
    [𝖘 G] [𝖋 G] where
  À : Æ G
  á : Æ G
  î : À.À ≤ á.À
  ý :
    ä á.À À.À
namespace Ò
abbrev 𝓗 (À : 𝖉 G)
    (á : Æ G)
    (î : À ≤ á.À)
    [ý : ä á.À À] :
    Ò G where
  À := {
    À := À
    Ļ := by
      apply Cardinal.lt_aleph0_iff_finite.mp
      let T : Ë.ú.𝔓 G := {
        𝔊 := À
        Ϥ := á.À
        á := ã G
        ł := î
        ĺ := ę á.À }
      change T.χ.Ũ < 𝕿
      rw [← T.𝔃]
      apply Cardinal.mul_lt_aleph0
      · change Cardinal.mk
          (ñ á.À À) < 𝕿
        exact 𝔭 _
      · change Cardinal.mk
          (ñ (ã G) á.À) < 𝕿
        exact 𝔭 _ }
  á := á
  î := î
  ý := ý
abbrev õ (E : Ò G) :
    Ë.ě G where
  À := E.À.À
  á := E.á.À
  î := E.î
  ý := E.ý
abbrev Ĺ (E : Ò G) (D : Ë G) : Prop :=
  E.õ.Ĺ D
def é (E : Ò G) : ℕ+ :=
  E.õ.é
def Î (E : Ò G)
    (D : Ë G) : ℕ+ :=
  E.õ.Î D
lemma ı
    (E : Ò G) (D : Ë G)
    (a : E.Ĺ D) :
    (E.Î D : ℕ) = (E.é : ℕ) :=
  E.õ.ı D a
instance (E : Ò G) :
    ä E.á.À E.À.À :=
  E.ý
def ņ
    (E : Ò G) (D : Ë G) :
    Ë.Ď D where
  À := E.À.Ñ D
  á := E.á.Ñ D
  î := E.î
  ý := E.ý
end Ò
namespace Ë
section
variable (D : Ë G)
def 𝓚 (K : 𝖉 G) : 𝖑 ă :=
  Subgroup.toAddSubgroup' (D.Ş K)
@[simp]
lemma 𝓎
    (K : Â D) :
    (D.𝓚 K.À).index = (K.Î : ℕ) := by
  change (D.Ş K.À).index = (K.Î : ℕ)
  rw [← 𝔯]
  exact K.𝒪.symm
lemma Χ
    (K : Â D) :
    D.𝓚 K.À =
      (Ą (K.Î : ℕ)).1.range := by
  apply Ψ
  · exact K.Î.2
  · exact D.𝓎 K
def Ē
    (K : Â D) (k : K.À.1) :
    (Ą (K.Î : ℕ)).1.range := by
  refine ⟨(D.é k.1).toAdd, ?_⟩
  rw [← D.Χ K]
  exact ⟨k, rfl⟩
def ā (K : Â D) :
    K.À.1 →ₜ* Ĕ where
  toFun k := 𝕮
    (ŕ (K.Î : ℕ) K.Î.2
      (D.Ē K k))
  map_one' := by
    apply 𝕶
    rw [show D.Ē K 1 = 0 by
      apply 𝖃
      exact 𝖅 𝕯 (map_one D.é)]
    exact map_zero (ŕ (K.Î : ℕ) K.Î.2)
  map_mul' x y := by
    apply 𝕶
    rw [show D.Ē K (x * y) =
        D.Ē K x +
          D.Ē K y by
      apply 𝖃
      exact 𝖅 𝕯
        (𝖆 D.é x.1 y.1)]
    exact 𝖈 (ŕ (K.Î : ℕ) K.Î.2) _ _
  continuous_toFun := by
    apply (map_continuous
      (ŕ (K.Î : ℕ) K.Î.2)).comp
    exact Continuous.subtype_mk
      (D.ϑ K.À).continuous_toFun
      (fun k => (D.Ē K k).2)
lemma ĥ
    (K : Â D) (k : K.À.1) :
    (K.Î : ℕ) • (D.ā K k).toAdd =
      (D.é k.1).toAdd :=ς (K.Î : ℕ) K.Î.2
    (D.Ē K k)
lemma 𝓔
    (K : Â D) :
    𝕰 (D.ā K) := by
  intro z
  have a : (K.Î : ℕ) • z.toAdd ∈
      D.𝓚 K.À := by
    rw [D.Χ K]
    exact ⟨z.toAdd, rfl⟩
  have b : 𝕮 ((K.Î : ℕ) • z.toAdd) ∈
      D.Ş K.À := a
  obtain ⟨k, c⟩ := b
  refine ⟨k, ?_⟩
  apply 𝕶
  apply ć K.Î.2
  change (K.Î : ℕ) • (D.ā K k).toAdd =
    (K.Î : ℕ) • z.toAdd
  rw [D.ĥ K k]
  exact 𝖅 𝕯 c
lemma Ł
    (K : Â D) :
    (D.ā K).1.ker = D.ĝ K.À := by
  ext k
  constructor
  · intro hk
    change D.é k.1 = 1
    apply 𝕶
    rw [← D.ĥ K k]
    rw [show D.ā K k = 1 from hk]
    simp
  · intro hk
    apply 𝕶
    apply ć K.Î.2
    change (K.Î : ℕ) • (D.ā K k).toAdd =
      (K.Î : ℕ) • (1 : Ĕ).toAdd
    rw [D.ĥ K k, show D.é k.1 = 1 from hk]
    simp
end
lemma Ď.ό
    (D : Ë G) (E : Ď D) :
    (E.Î : ℕ) * (E.á.Î : ℕ) =
      (E.À.Î : ℕ) := by
  have h :=
    ú.ť
      E.õ.toú D
  rw [E.õ.Ϧ D] at h
  change ((E.Î : ℕ) : 𝖓) *
      D.Ō E.á.À =
    D.Ō E.À.À at h
  rw [E.á.κ,
    E.À.κ] at h
  exact_mod_cast h
section
variable (D : Ë G)
abbrev Þ (K L : 𝖉 G) : 𝖐 K.1 :=
  ď K L ⊓ D.ĝ K
instance 𝔍
    (K L : 𝖉 G) [Ö K L] :
    (D.Þ K L).Normal := inferInstance
abbrev ò (K L : 𝖉 G) : Type := K.1 ⧸ D.Þ K L
end
lemma Θ
    (D : Ë G) (K : Â D)
    (L : 𝖉 G)
    (_ : L ≤ K.À) :
    D.Þ K.À L ≤
      (D.ā K).1.ker := by
  intro x a
  rw [D.Ł K]
  exact a.2
section
variable (D : Ë G)
def ö
    (K : Â D) (L : 𝖉 G)
    (a : L ≤ K.À)
    [Ö K.À L] :
    (D.ò K.À L) →* Ĕ :=
  QuotientGroup.lift (D.Þ K.À L)
    (D.ā K).1
    (D.Θ K L a)
@[simp]
lemma 𝔐
    (K : Â D) (L : 𝖉 G)
    (a : L ≤ K.À)
    [Ö K.À L]
    (k : K.À.1) :
    D.ö K L a (𝕺 k) =
      D.ā K k :=
  rfl
def ϋ (K L : 𝖉 G)
    (_ : L ≤ K)
    [Ö K L] :
    (D.ò K L) →*
      (ñ K L) :=
  QuotientGroup.map (D.Þ K L)
    (ď K L) (MonoidHom.id K.1) inf_le_left
@[simp]
lemma 𝔚
    (K L : 𝖉 G) (a : L ≤ K)
    [Ö K L]
    (k : K.1) :
    D.ϋ K L a (𝕺 k) =
      𝕺 k :=
  rfl
def É
    (K : Â D) (L : 𝖉 G)
    (a : L ≤ K.À)
    [Ö K.À L] : Type :=
  {σ : D.ò K.À L //
    ∃ n : ℕ, 0 < n ∧
      D.ö K L a σ =
        (𝕮 (1 : ă)) ^ n}
end
end Ë
namespace QuotientGroup
lemma ϥ
    {G : Type} [𝖘 G] [𝖋 G] [𝖊 G]
    [𝖍 G] [𝖎 G] [𝖌 G]
    (N : 𝖐 G) [N.Normal] (hN : 𝖕 (N : Set G)) :
    𝖌 (G ⧸ N) := by
  let q := 𝕸 N
  have hsep : Pairwise (fun a b : G ⧸ N =>
      ∃ U : Set (G ⧸ N), IsClopen U ∧ a ∈ U ∧ b ∈ Uᶜ) := by
    intro a b hab
    obtain ⟨x, rfl⟩ := 𝔬 N a
    obtain ⟨y, rfl⟩ := 𝔬 N b
    let g := x⁻¹ * y
    have hgN : g ∉ N := by
      intro hgN
      apply hab
      apply inv_mul_eq_one.mp
      exact (𝔲 g).2 hgN
    let W := {u | g * u⁻¹ ∉ N}
    have hWopen : IsOpen W := by
      exact hN.isOpen_compl.preimage (continuous_const.mul continuous_inv)
    have hWone : (1 : G) ∈ W := by
      simpa [W, Set.mem_ofPred_eq, inv_one, mul_one] using hgN
    obtain ⟨V, hVW⟩ :=
      ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
        (G := G) hWopen hWone
    let K := N ⊔ (V : 𝖐 G)
    have hKopen : IsOpen (K : Set G) :=
      Subgroup.isOpen_of_openSubgroup K
        (show (V : 𝖐 G) ≤ K from le_sup_right)
    have hNK : N ≤ K := le_sup_left
    have hgK : g ∉ K := by
      intro hgK
      rcases (Subgroup.mem_sup_of_normal_right
          (s := N) (t := (V : 𝖐 G))).1 hgK with
        ⟨n, hnN, v, hvV, hnv⟩
      have hvW := hVW hvV
      have hgn : g * v⁻¹ = n := by
        calc
          g * v⁻¹ = (n * v) * v⁻¹ := by rw [hnv]
          _ = n := by simp [𝖄, mul_inv_cancel, mul_one]
      apply hvW
      simpa [hgn] using hnN
    let Kbar := K.map q
    have hKbarOpen : IsOpen (Kbar : Set (G ⧸ N)) := by
      exact QuotientGroup.isOpenMap_coe (K : Set G) hKopen
    have hqgKbar : q g ∉ Kbar := by
      intro hqgKbar
      have hgComap : g ∈ Kbar.comap q := hqgKbar
      have hker : q.ker ≤ K := by
        simpa [q, QuotientGroup.ker_mk'] using hNK
      have hcomap : Kbar.comap q = K := by
        simpa [Kbar] using Subgroup.comap_map_eq_self hker
      rw [hcomap] at hgComap
      exact hgK hgComap
    let U := {z | (q x)⁻¹ * z ∈ Kbar}
    have hUclopen : IsClopen U := by
      have hcont : 𝖔 (fun z : G ⧸ N => (q x)⁻¹ * z) :=
        (continuous_const :
          𝖔 (fun _ : G ⧸ N => (q x)⁻¹)).mul continuous_id
      exact
        ⟨(Subgroup.isClosed_of_isOpen Kbar hKbarOpen).preimage hcont,
          hKbarOpen.preimage hcont⟩
    refine ⟨U, hUclopen, ?_, ?_⟩
    · change (q x)⁻¹ * q x ∈ Kbar
      rw [inv_mul_cancel]
      exact Kbar.one_mem
    · change (q x)⁻¹ * q y ∉ Kbar
      change q (x⁻¹ * y) ∉ Kbar at hqgKbar
      simpa [𝖆, 𝖇] using hqgKbar
  let : TotallySeparatedSpace (G ⧸ N) :=
    totallySeparatedSpace_iff_exists_isClopen.2 hsep
  infer_instance
end QuotientGroup
def 𝓉
    {A : Type} [𝖘 A] [𝖋 A]
    (N : 𝖐 A) [N.Normal] : A →ₜ* A ⧸ N where
  toMonoidHom := 𝕸 N
  continuous_toFun := continuous_quotient_mk'
def 𝒴
    {A : Type} {B : Type} [𝖘 A] [𝖋 A]
    [𝖘 B] [𝖋 B]
    (N : 𝖐 A) [N.Normal] (f : A →ₜ* B)
    (b : N ≤ f.1.ker) : A ⧸ N →ₜ* B := by
  let φ : A ⧸ N →* B := QuotientGroup.lift N f.1 b
  have a : 𝖔 (fun x : A => φ (𝕸 N x)) := by
    simpa [φ, QuotientGroup.lift_mk'] using f.continuous_toFun
  exact
    ⟨φ, (QuotientGroup.isQuotientMap_mk (G := A) (N := N)).continuous_iff.2 a⟩
def 𝓠
    {A : Type} [𝖘 A] [𝖋 A]
    (H : 𝖐 A) : H →ₜ* A where
  toMonoidHom := H.subtype
  continuous_toFun := 𝔷
lemma 𝒱
    {A : Type} [𝖘 A] [𝖋 A] [𝖊 A]
    [𝖍 A] [𝖎 A] [𝖌 A]
    {x : A} (f : x ≠ 1) :
    ∃ U : OpenNormalSubgroup A, x ∉ (U : 𝖐 A) := by
  let W := ({x} : Set A)ᶜ
  have a : IsOpen W := isClosed_singleton.isOpen_compl
  have b : (1 : A) ∈ W := by
    simpa [W] using f.symm
  obtain ⟨U, e⟩ :=
    ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (G := A) a b
  refine ⟨U, ?_⟩
  intro d
  have c := e d
  change x ∉ ({x} : Set A) at c
  exact c (by simp)
def 𝓦 (n : ℕ) : Ĕ →ₜ* Ĕ where
  toFun z := 𝕮 (Ą n z.toAdd)
  map_one' := by
    apply 𝕶
    simp [Ą]
  map_mul' x y := by
    apply 𝕶
    exact nsmul_add x.toAdd y.toAdd n
  continuous_toFun := map_continuous (Ą n)
@[simp]
lemma 𝔥 (n : ℕ) :
    𝓦 n
        (𝕮 (1 : ă)) =
      (𝕮 (1 : ă)) ^ n := by
  apply 𝕶
  rfl
def 𝓨 (n : ℕ) (a : 0 < n) :
    Ĕ →ₜ* 𝖒 (𝖗 n) where
  toFun z := 𝕮 (ù n a z.toAdd)
  map_one' := by
    apply 𝕶
    exact map_zero (ù n a)
  map_mul' x y := by
    apply 𝕶
    exact 𝖈 (ù n a) x.toAdd y.toAdd
  continuous_toFun := map_continuous (ù n a)
lemma Τ
    {A : Type} [CommGroup A] [𝖋 A]
    [𝖊 A] [𝖍 A] [𝖎 A]
    [𝖌 A]
    (f : A →ₜ* Ĕ) (x : A)
    (I : æ ({x} : Set A))
    (η : f x = 𝕮 (1 : ă)) :
    𝕳 f := by
  intro a b Q
  suffices h : a⁻¹ * b = 1 by
    exact inv_mul_eq_one.mp h
  let y := a⁻¹ * b
  have ζ : f y = 1 := by
    dsimp [y]
    rw [𝖆, 𝖇, Q, inv_mul_cancel]
  by_contra hy
  obtain ⟨U, β⟩ := 𝒱 hy
  let : 𝖖 (A ⧸ (U : 𝖐 A)) :=
    Subgroup.quotient_finite_of_isOpen (U : 𝖐 A)
      U.toOpenSubgroup.isOpen'
  let : DiscreteTopology (A ⧸ (U : 𝖐 A)) :=
    QuotientGroup.discreteTopology U.toOpenSubgroup.isOpen'
  let m := Nat.card (A ⧸ (U : 𝖐 A))
  have S : 0 < m := by
    dsimp [m]
    exact Nat.card_pos
  let : NeZero m := ⟨S.ne'⟩
  let q : A →ₜ* (A ⧸ (U : 𝖐 A)) :=
    𝓉 (U : 𝖐 A)
  have X :
      q x = 𝕸 (U : 𝖐 A) x := rfl
  have ε : æ ({q x} : Set
      (A ⧸ (U : 𝖐 A))) := by
    have h := ţ (U : 𝖐 A) I
    simpa [Set.image_singleton, X] using h
  have O : (q x) ^ m = 1 := by
    exact pow_card_eq_one'
  let H :=
    Ú ({x ^ m} : Set A)
  have θ : H.1 ≤ (U : 𝖐 A) := by
    apply 𝔨
    · rw [𝕱]
      intro z α
      rw [𝕭] at α
      subst z
      apply (𝔲 (x ^ m)).mp
      change q (x ^ m) = 1
      rw [map_pow]
      simpa [X] using O
    · exact Subgroup.isClosed_of_isOpen (U : 𝖐 A) U.isOpen'
  let : 𝖕 (H.1 : Set A) := H.isClosed'
  let B := A ⧸ H.1
  let F := 𝓉 H.1
  have Y :
      F x = 𝕸 H.1 x := rfl
  have s : æ ({F x} : Set B) := by
    have h := ţ H.1 I
    simpa [Set.image_singleton, Y] using h
  have p : (F x) ^ m = 1 := by
    rw [← map_pow]
    apply (𝔲 (N := H.1) (x ^ m)).2
    exact 𝔫 _
      (𝔴 (by simp))
  have d : IsOfFinOrder (F x) := by
    rw [← orderOf_pos_iff]
    have Z :=
      orderOf_dvd_of_pow_eq_one p
    exact Nat.pos_of_dvd_of_pos Z S
  have g :
      𝖕 ((Subgroup.zpowers (F x) : 𝖐 B) : Set B) :=
    (finite_zpowers.mpr d).isClosed
  have c :
      (Subgroup.zpowers (F x)).topologicalClosure =
        Subgroup.zpowers (F x) := by
    apply SetLike.ext'
    rw [Subgroup.topologicalClosure_coe, g.closure_eq]
  have e : Subgroup.zpowers (F x) = ⊤ := by
    rw [æ, ← 𝔰,
      c] at s
    exact s
  let : 𝖖 (Subgroup.zpowers (F x)) :=
    (finite_zpowers.mpr d).to_subtype
  let : 𝖖 B :=
    𝕲
      (fun b : B =>
        (⟨b, by rw [e]; trivial⟩ : Subgroup.zpowers (F x)))
      (by
        intro a b Q
        exact 𝖅 𝖂 Q)
  have L :=
    (orderOf_eq_card_of_zpowers_eq_top e).symm
  have w : Nat.card B ≤ m := by
    rw [L]
    exact orderOf_le_of_pow_eq_one S p
  let r :=
    (𝓨 m S).comp f
  have V : r x = 𝕮 (1 : 𝖗 m) := by
    apply 𝕶
    change ù m S (f x).toAdd = 1
    rw [η]
    simp
  have R : H ≤ r.ker := by
    apply 𝔨
    · rw [𝕱]
      intro z α
      rw [𝕭] at α
      subst z
      change r (x ^ m) = 1
      rw [map_pow, V]
      apply 𝕶
      simp
    · change 𝖕 {z : A | r z = 1}
      let : 𝖎 (𝖒 (𝖗 m)) := by
        infer_instance
      exact isClosed_eq r.continuous_toFun continuous_const
  let o :=
    𝒴 H.1 r R
  have i : 𝕰 o := by
    intro z
    obtain ⟨k, ι⟩ := 𝔵 z.toAdd
    refine ⟨(F x) ^ k, ?_⟩
    apply 𝕶
    rw [map_zpow]
    change ((r x) ^ k).toAdd = z.toAdd
    rw [V]
    simpa using ι
  have j : Nat.card (𝖒 (𝖗 m)) = m := by
    calc
      Nat.card (𝖒 (𝖗 m)) =
          Nat.card (𝖗 m) :=
        Nat.card_congr 𝕯
      _ = m := Nat.card_zmod m
  have n : m ≤ Nat.card B := by
    rw [← j]
    exact Nat.card_le_card_of_surjective o i
  have J : Nat.card B =
      Nat.card (𝖒 (𝖗 m)) := by
    rw [j]
    exact le_antisymm w n
  have t : 𝕳 o :=
    (Nat.bijective_iff_surjective_and_card o).mpr
      ⟨i, J⟩ |>.1
  have δ : r y = 1 := by
    change 𝓨 m S (f y) = 1
    rw [ζ, map_one]
  have W : F y = 1 := by
    apply t
    change r y = r 1
    rw [δ, map_one]
  change (𝕸 H.1) y = 1 at W
  have γ : y ∈ H.1 :=
    (𝔲 (N := H.1) y).mp W
  exact β (θ γ)
namespace Ë
section
variable (D : Ë G)
def Å {K : Â D} {L : 𝖉 G} {a : L ≤ K.À}
    [Ö K.À L]
    (σ : D.É K L a) : ℕ :=
  Exists.choose σ.2
lemma ü {K : Â D} {L : 𝖉 G} {a : L ≤ K.À}
    [Ö K.À L]
    (σ : D.É K L a) :
    0 < D.Å σ :=
  (Exists.choose_spec σ.2).1
lemma Û
    {K : Â D} {L : 𝖉 G} {a : L ≤ K.À}
    [Ö K.À L]
    (σ : D.É K L a) :
    D.ö K L a σ.1 =
      (𝕮 (1 : ă)) ^
          D.Å σ :=
  (Exists.choose_spec σ.2).2
def Ô
    (K : Â D) (L : 𝖉 G)
    (a : L ≤ K.À)
    [Ö K.À L] :
    (D.ò K.À L) →ₜ* Ĕ :=
  { toMonoidHom := D.ö K L a
    continuous_toFun :=
      (𝒴 (D.Þ K.À L)
        (D.ā K)
        (by
          intro x b
          rw [D.Ł K]
          exact b.2)).continuous_toFun }
@[simp]
lemma Ŕ
    (K : Â D) (L : 𝖉 G)
    (a : L ≤ K.À)
    [Ö K.À L]
    (x : D.ò K.À L) :
    D.Ô K L a x =
      D.ö K L a x :=
  rfl
lemma Đ
    (K : Â D) (L : 𝖉 G)
    (a : L ≤ K.À)
    [Ö K.À L] :
    𝕰
      (D.Ô K L a) := by
  intro z
  obtain ⟨k, b⟩ := D.𝓔 K z
  refine ⟨𝕺 k, ?_⟩
  simpa using b
def Ğ
    (K : Â D) (L : 𝖉 G)
    (a : L ≤ K.À)
    [Ö K.À L] :
    (D.Ô K L a).1.ker →*
      (ñ K.À L) :=
  (D.ϋ K.À L a).comp
    (D.Ô K L a).1.ker.subtype
lemma Ŋ
    (K : Â D) (L : 𝖉 G)
    (f : L ≤ K.À)
    [Ö K.À L] :
    𝕳
      (D.Ğ K L f) := by
  intro a b n
  let c := (a.1 : D.ò K.À L)⁻¹ * b.1
  have d : D.ϋ K.À L f c = 1 := by
    dsimp [c]
    rw [𝖆, 𝖇]
    change (D.Ğ K L f a)⁻¹ *
        D.Ğ K L f b = 1
    rw [n, inv_mul_cancel]
  have e :
      D.Ô K L f c = 1 := by
    dsimp [c]
    rw [𝖆, 𝖇]
    change (D.Ô K L f a.1)⁻¹ *
        D.Ô K L f b.1 = 1
    have p : D.Ô K L f a.1 = 1 := a.2
    have o : D.Ô K L f b.1 = 1 := b.2
    rw [p, o, inv_one, one_mul]
  obtain ⟨k, m⟩ := 𝔬
    (D.Þ K.À L) c
  have j : k ∈ ď K.À L := by
    apply (𝔲 k).mp
    rw [← m] at d
    simpa using d
  have i : k ∈ D.ĝ K.À := by
    rw [← D.Ł K]
    rw [← m] at e
    simpa using e
  have h : k ∈ D.Þ K.À L :=
    ⟨j, i⟩
  have g : c = 1 := by
    rw [← m]
    exact (𝔲 k).mpr h
  apply 𝖃
  exact inv_mul_eq_one.mp g
lemma Ő
    [𝖊 G]
    (K : Â D) (L : 𝖉 G)
    (_ : L ≤ K.À) :
    𝖕 (D.Þ K.À L : Set K.À.1) := by
  have b : 𝖕 (ď K.À L : Set K.À.1) := by
    exact L.isClosed'.preimage 𝔷
  have a : 𝖕 (D.ĝ K.À : Set K.À.1) := by
    let : 𝖎 Ĕ := by
      infer_instance
    exact isClosed_eq
      (D.ϑ K.À).continuous_toFun continuous_const
  exact b.inter a
def Ý [𝖊 G]
    {K : Â D} {L : 𝖉 G} {a : L ≤ K.À}
    [Ö K.À L]
    (σ : D.É K L a) :
    𝖉
      (D.ò K.À L) :=
  Ú
    (Set.range (fun _ : Unit => σ.1))
def İ [𝖊 G]
    {K : Â D} {L : 𝖉 G} {a : L ≤ K.À}
    [Ö K.À L]
    (σ : D.É K L a) :
    D.Ý σ :=
  Ĵ (fun _ : Unit => σ.1) ()
end
instance 𝔄
    (D : Ë G) [𝖊 G]
    (K : Â D) (L : 𝖉 G)
    (a : L ≤ K.À)
    [Ö K.À L]
    (σ : D.É K L a) :
    𝖊 (D.Ý σ) := by
  change 𝖊
    ↑((D.Ý σ).1)
  infer_instance
abbrev 𝓟
    (D : Ë G) [𝖊 G] [𝖎 G]
    (K : Â D) (L : 𝖉 G)
    (e : L ≤ K.À)
    [Ö K.À L]
    (σ : D.É K L e) :
    CommGroup (D.Ý σ) := by
  letI : 𝖕
      (D.Þ K.À L : Set K.À.1) :=
    D.Ő K L e
  let Q := D.ò K.À L
  let s :=
    Subgroup.closure (Set.range (fun _ : Unit => σ.1))
  let c :=
    Subgroup.commGroupTopologicalClosure s (by
      intro a b
      have d : Set.range (fun _ : Unit => σ.1) = ({σ.1} : Set Q) := by
        ext y
        simp
      have i : (a : Q) ∈ Subgroup.zpowers σ.1 := by
        simpa [s, d, 𝔰] using a.2
      have h : (b : Q) ∈ Subgroup.zpowers σ.1 := by
        simpa [s, d, 𝔰] using b.2
      obtain ⟨m, g⟩ := Subgroup.mem_zpowers_iff.mp i
      obtain ⟨n, f⟩ := Subgroup.mem_zpowers_iff.mp h
      apply 𝖃
      change (a : Q) * (b : Q) = (b : Q) * (a : Q)
      rw [← g, ← f, ← zpow_add, add_comm, zpow_add])
  letI : IsMulCommutative (D.Ý σ) :=
    isMulCommutative_iff.mpr c.mul_comm
  exact open scoped IsMulCommutative in inferInstance
lemma Œ
    (D : Ë G) [𝖊 G]
    {K : Â D} {L : 𝖉 G} {c : L ≤ K.À}
    [Ö K.À L]
    (σ : D.É K L c) :
    æ
      ({D.İ σ} : Set
        (D.Ý σ)) := by
  let φ : Unit →
      (D.ò K.À L) :=
    fun _ => σ.1
  have b := ź φ
  have a : Set.range (Ĵ φ) =
      ({Ĵ φ ()} : Set
        (Ú (Set.range φ))) := by
    ext x
    simp only [Set.mem_range, 𝕭]
    constructor
    · rintro ⟨u, rfl⟩
      cases u
      rfl
    · intro hx
      exact ⟨(), hx.symm⟩
  rw [a] at b
  exact b
section
variable (D : Ë G)
def ç [𝖊 G]
    {K : Â D} {L : 𝖉 G} {a : L ≤ K.À}
    [Ö K.À L]
    (σ : D.É K L a) :
    D.Ý σ →ₜ* Ĕ :=
  (D.Ô K L a).comp
    (𝓠
      (D.Ý σ).1)
@[simp]
lemma ſ
    [𝖊 G]
    (K : Â D) (L : 𝖉 G)
    (b : L ≤ K.À)
    [Ö K.À L]
    (σ : D.É K L b) :
    D.ç σ
        (D.İ σ) =
      (𝕮 (1 : ă)) ^
          D.Å σ := by
  change D.ö K L b
      (D.İ σ).1 =
    (𝕮 (1 : ă)) ^
      D.Å σ
  have a :
      (D.İ σ).1 = σ.1 := rfl
  rw [a]
  exact D.Û σ
lemma ľ
    [𝖊 G] [𝖍 G] [𝖎 G]
    {K : Â D} {L : 𝖉 G} {o : L ≤ K.À}
    [Ö K.À L]
    (σ : D.É K L o) :
    (D.ç σ).1.range =
      AddSubgroup.toSubgroup
        ((Ą (D.Å σ)).1.range) := by
  let : 𝖍 K.À.1 := by
    change 𝖍 K.À
    infer_instance
  let Γ := D.Ý σ
  let x := D.İ σ
  let f :=
    D.ç σ
  let n := D.Å σ
  let R :=
    AddSubgroup.toSubgroup ((Ą n).1.range)
  have B := D.ü σ
  have j : æ ({x} : Set Γ) := by
    simpa [Γ, x] using
      D.Œ σ
  have m : f x =
      (𝕮 (1 : ă)) ^ n := by
    exact D.ſ K L o σ
  have e : 𝖕 (R : Set Ĕ) := by
    exact ϝ n
  have c :
      (Ú ({f x} : Set Ĕ) : 𝖐 Ĕ) ≤ R := by
    apply 𝔨
    · rw [𝕱]
      intro y p
      rw [𝕭] at p
      subst y
      rw [m]
      exact ⟨(1 : ă), rfl⟩
    · exact e
  apply le_antisymm
  · rintro y ⟨a, rfl⟩
    have t : a ∈
        (Ú ({x} : Set Γ) : 𝖐 Γ) := by
      rw [show (Ú ({x} : Set Γ) : 𝖐 Γ) = ⊤ by
        simpa [æ, Ú] using j]
      trivial
    exact c
      (Ě f x t)
  · intro y p
    change y.toAdd ∈ (Ą n).1.range at p
    obtain ⟨z, r⟩ := p
    have i : z ∈
        (Ú
          ({𝕮 (1 : ă)} : Set Ĕ) :
          𝖐 Ĕ) := by
      rw [show (Ú
          ({𝕮 (1 : ă)} : Set Ĕ) :
          𝖐 Ĕ) = ⊤ by
        simpa [æ, Ú] using
          𝓅]
      trivial
    have k := Ě
      (𝓦 n)
      (𝕮 (1 : ă)) i
    have b :
        (Ú
          ({(𝕮 (1 : ă)) ^ n} : Set Ĕ) :
          𝖐 Ĕ) ≤ f.1.range := by
      apply 𝔨
      · rw [𝕱]
        intro w s
        rw [𝕭] at s
        subst w
        exact ⟨x, m⟩
      · have d :=
          isCompact_range f.continuous_toFun
        have g : Set.range f = (f.1.range : Set Ĕ) := by
          ext w
          constructor <;> rintro ⟨a, rfl⟩ <;> exact ⟨a, rfl⟩
        let : 𝖎 Ĕ := by
          infer_instance
        exact (g ▸ d).isClosed
    have h : 𝓦 n z ∈ f.1.range := by
      apply b
      simpa using k
    have q : 𝓦 n z = y := by
      apply 𝕶
      exact r
    exact q ▸ h
def Ć
    [𝖊 G] [𝖍 G] [𝖎 G]
    (K : Â D) (L : 𝖉 G)
    (b : L ≤ K.À)
    [Ö K.À L]
    (σ : D.É K L b)
    (a : D.Ý σ) :
    (Ą (D.Å σ)).1.range := by
  refine ⟨(D.ç σ a).toAdd, ?_⟩
  have c : D.ç σ a ∈
      (D.ç σ).1.range :=
    ⟨a, rfl⟩
  rw [D.ľ σ] at c
  exact c
def Č
    [𝖊 G] [𝖍 G] [𝖎 G]
    {K : Â D} {L : 𝖉 G} {c : L ≤ K.À}
    [Ö K.À L]
    (σ : D.É K L c) :
    D.Ý σ →ₜ* Ĕ where
  toFun a := 𝕮
    (ŕ (D.Å σ)
      (D.ü σ)
      (D.Ć K L c σ a))
  map_one' := by
    apply 𝕶
    rw [show D.Ć K L c σ 1 = 0 by
      apply 𝖃
      exact 𝖅 𝕯
        (map_one (D.ç σ))]
    exact map_zero (ŕ
      (D.Å σ)
      (D.ü σ))
  map_mul' a b := by
    apply 𝕶
    rw [show D.Ć K L c σ (a * b) =
        D.Ć K L c σ a +
          D.Ć K L c σ b by
      apply 𝖃
      exact 𝖅 𝕯
        (𝖆 (D.ç σ) a b)]
    exact 𝖈 (ŕ
      (D.Å σ)
      (D.ü σ)) _ _
  continuous_toFun := by
    apply (map_continuous (ŕ
      (D.Å σ)
      (D.ü σ))).comp
    exact Continuous.subtype_mk
      (D.ç σ).continuous_toFun
      (fun a =>
        (D.Ć K L c σ a).2)
end
lemma Ĝ
    (D : Ë G)
    [𝖊 G] [𝖍 G] [𝖎 G]
    (K : Â D) (L : 𝖉 G)
    (b : L ≤ K.À)
    [Ö K.À L]
    (σ : D.É K L b)
    (a : D.Ý σ) :
    D.Å σ •
        (D.Č σ a).toAdd =
      (D.ç σ a).toAdd :=ς
    (D.Å σ)
    (D.ü σ)
    (D.Ć K L b σ a)
section
variable (D : Ë G)
@[simp]
lemma ϫ
    [𝖊 G] [𝖍 G] [𝖎 G]
    {K : Â D} {L : 𝖉 G} {a : L ≤ K.À}
    [Ö K.À L]
    (σ : D.É K L a) :
    D.Č σ
        (D.İ σ) =
      𝕮 (1 : ă) := by
  apply 𝕶
  apply ć
    (D.ü σ)
  change D.Å σ •
      (D.Č σ
        (D.İ σ)).toAdd =
    D.Å σ •
      (𝕮 (1 : ă)).toAdd
  rw [D.Ĝ]
  rw [D.ſ]
  rfl
lemma υ
    [𝖊 G] [𝖍 G] [𝖎 G]
    [𝖌 G]
    (K : Â D) (L : 𝖉 G)
    (a : L ≤ K.À)
    [Ö K.À L]
    (σ : D.É K L a) :
    𝖌 (D.Ý σ) := by
  let : 𝖍 K.À.1 := by
    change 𝖍 K.À
    infer_instance
  let Q := D.ò K.À L
  let : 𝖌 Q :=
    QuotientGroup.ϥ
      (D.Þ K.À L)
      (D.Ő K L a)
  infer_instance
lemma Η
    [𝖊 G] [𝖍 G] [𝖎 G]
    (K : Â D) (L : 𝖉 G)
    (e : L ≤ K.À)
    [Ö K.À L]
    [ä K.À L]
    (σ : D.É K L e) :
    𝖖
      ((D.ò K.À L) ⧸
        (D.Ý σ).1) := by
  let Q := D.ò K.À L
  let Γ : 𝖐 Q :=
    (D.Ý σ).1
  let f :=
    D.Ô K L e
  have hΓmap : Γ.map f.1 =
      (D.ç σ).1.range := by
    ext z
    constructor
    · rintro ⟨q, n, rfl⟩
      exact ⟨⟨q, n⟩, rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨q.1, q.2, rfl⟩
  have c : (Subgroup.map f.1 (⊤ : 𝖐 Q)) = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨q, rfl⟩ :=
      D.Đ K L e z
    exact ⟨q, trivial, rfl⟩
  have g : (Γ.map f.1).relIndex
      ((⊤ : 𝖐 Q).map f.1) ≠ 0 := by
    rw [hΓmap, c, 𝔯,
      D.ľ σ,
      AddSubgroup.index_toSubgroup,
      Φ _
        (D.ü σ)]
    exact (D.ü σ).ne'
  let j := D.Ğ K L e
  let : 𝖖 f.1.ker :=
    𝕲 j
      (D.Ŋ K L e)
  let T := (⊤ : 𝖐 Q) ⊓ f.1.ker
  let i : T → f.1.ker :=
    fun t => ⟨t.1, t.2.2⟩
  let : 𝖖 T := 𝕲 i (by
    intro a b m
    apply 𝖃
    exact 𝖅 (fun x : f.1.ker => x.1) m)
  have d : (Γ ⊓ f.1.ker).relIndex
      ((⊤ : 𝖐 Q) ⊓ f.1.ker) ≠ 0 := by
    rw [Subgroup.relIndex]
    exact 𝔪
  have k : Γ.relIndex (⊤ : 𝖐 Q) ≠ 0 := by
    rw [Ĥ
      f.1 le_top]
    exact Nat.mul_ne_zero g d
  apply (Subgroup.index_ne_zero_iff_finite).mp
  simpa [Γ, Q, 𝔯] using k
lemma ŀ
    [𝖊 G] [𝖍 G] [𝖎 G]
    [𝖌 G]
    {K : Â D} {L : 𝖉 G} {a : L ≤ K.À}
    [Ö K.À L]
    (σ : D.É K L a) :
    𝕳
      (D.Č σ) := by
  let Γ := D.Ý σ
  let : 𝖍 K.À.1 := by
    change 𝖍 K.À
    infer_instance
  let : 𝖕
      (D.Þ K.À L : Set K.À.1) :=
    D.Ő K L a
  let : 𝖌 Γ :=
    D.υ K L a σ
  let : CommGroup Γ :=
    D.𝓟 K L a σ
  apply Τ
    (D.Č σ)
    (D.İ σ)
  · exact D.Œ σ
  · exact D.ϫ σ
end
end Ë
section ClosedCyclicSubextensions
lemma 𝓙
    {G : Type} [𝖘 G] [𝖋 G]
    (K L : 𝖉 G) (_ : L ≤ K) :
    𝖕 (ď (G := G) K L : Set K.1) :=L.isClosed'.preimage 𝔷
variable [𝖊 G]
end ClosedCyclicSubextensions
@[simp]
lemma ĕ
    {G : Type} [𝖘 G] [𝖋 G]
    (K L : 𝖉 G) (_ : L ≤ K)
    (k : K.1) :
    k ∈ ď (G := G) K L ↔ (k : G) ∈ L :=
  Iff.rfl
def Ã (A : 𝖙 G) (H : 𝖉 G) :
    𝖑 A.V := by
  exact
    { carrier := {a | ∀ h : H.1, A.ρ h.1 a = a}
      zero_mem' := by simp
      add_mem' := by
        intro a b c d h
        rw [𝖈, c h, d h]
      neg_mem' := by
        intro a c h
        rw [map_neg, c h] }
def Ï
    (A : 𝖙 G) (K L : 𝖉 G)
    (d : L ≤ K)
    (a : Ã A L)
    (q : ñ K L) : A.V :=
  Quotient.liftOn' q (fun k : K.1 => A.ρ k.1 a.1) (by
    intro x y c
    have b :=
      QuotientGroup.leftRel_apply.mp c
    let l : L.1 := ⟨(x⁻¹ * y).1, b⟩
    have e : y = x * ⟨l.1, d l.2⟩ := by
      apply 𝖃
      simp [l]
    rw [e]
    change A.ρ x.1 a.1 = A.ρ (x.1 * l.1) a.1
    rw [𝖆]
    change A.ρ x.1 a.1 = A.ρ x.1 (A.ρ l.1 a.1)
    rw [a.2 l])
@[simp]
lemma í
    (A : 𝖙 G) (K L : 𝖉 G)
    (b : L ≤ K)
    (a : Ã A L) (k : K.1) :
    Ï A K L b a (𝕺 k) = A.ρ k.1 a.1 :=
  rfl
def 𝒬 {G : Type} [𝖘 G]
    (H : 𝖐 G) (g : G) : (G ⧸ H) ≃ (G ⧸ H) where
  toFun q := g • q
  invFun q := g⁻¹ • q
  left_inv q := by simp
  right_inv q := by simp
@[simp] lemma 𝓹 {G : Type} [𝖘 G]
    (H : 𝖐 G) (g x : G) :
    𝒬 H g (𝕺 x) = 𝕺 (g * x) :=
  rfl
def Ā
    (A : 𝖙 G) (K L : 𝖉 G)
    (b : L ≤ K)
    [ä K L]
    (a : Ã A L) : A.V := by
  letI := 𝕻 (ñ K L)
  exact ∑ q, Ï A K L b a q
lemma 𝓭
    (A : 𝖙 G) (K L : 𝖉 G)
    (c : L ≤ K)
    (a b : Ã A L)
    (q : ñ K L) :
    Ï A K L c (a + b) q =
      Ï A K L c a q +
        Ï A K L c b q := by
  refine Quotient.inductionOn' q ?_
  intro k
  simp only [í]
  exact 𝖈 (A.ρ k.1) a.1 b.1
@[simp]
lemma 𝔗
    (A : 𝖙 G) (K L : 𝖉 G)
    (a : L ≤ K)
    (q : ñ K L) :
    Ï A K L a 0 q = 0 := by
  refine Quotient.inductionOn' q ?_
  intro k
  simp only [í]
  exact map_zero (A.ρ k.1)
lemma 𝓫
    (A : 𝖙 G) (K L : 𝖉 G)
    (b : L ≤ K)
    [ä K L]
    (a : Ã A L) (k : K.1) :
    A.ρ k.1 (Ā A K L b a) =
      Ā A K L b a := by
  let := 𝕻 (ñ K L)
  have c : ∀ q : ñ K L,
      A.ρ k.1 (Ï A K L b a q) =
        Ï A K L b a
          (𝒬 (ď K L) k q) := by
    intro q
    refine Quotient.inductionOn' q ?_
    intro x
    simp only [í, 𝓹]
    change A.ρ k.1 (A.ρ x.1 a.1) = A.ρ (k.1 * x.1) a.1
    rw [𝖆]
    rfl
  rw [Ā]
  simp_rw [map_sum, c]
  exact (𝒬 (ď K L) k).sum_comp
    (Ï A K L b a)
def Ð
    (A : 𝖙 G) (K L : 𝖉 G)
    (c : L ≤ K)
    [ä K L] :
    Ã A L →+ Ã A K where
  toFun a := ⟨Ā A K L c a,
    𝓫 A K L c a⟩
  map_zero' := by
    apply 𝖃
    let := 𝕻 (ñ K L)
    simp [Ā]
  map_add' a b := by
    apply 𝖃
    let := 𝕻 (ñ K L)
    simp only [AddSubgroup.coe_add, Ā]
    rw [← Finset.sum_add_distrib]
    apply 𝕽 rfl
    intro q _
    exact 𝓭 A K L c a b q
@[simp]
lemma Ę
    (A : 𝖙 G) (K L : 𝖉 G)
    (b : L ≤ K)
    [ä K L]
    (a : Ã A L) :
    ((Ð A K L b a : Ã A K) : A.V) =
      Ā A K L b a :=
  rfl
def į (A : 𝖙 G) (K : 𝖉 G)
    [ä (ã G) K] :
    Ã A K →+
      Ã A (ã G) :=
  Ð A (ã G) K (ę K)
def 𝔎 (Z : 𝖑 ă) (n : ℕ) : 𝖑 ă :=
  Z.map { toFun := fun z : ă => n • z, map_zero' := nsmul_zero n, map_add' := fun x y => nsmul_add x y n }
structure Ü (D : Ë G) (A : 𝖙 G) where
  toAddMonoidHom : Ã A (ã G) →+ ă
  𝔘 : ∀ m : ℤ, (𝕾 ă) m ∈ toAddMonoidHom.range
  𝔠 : ∀ K : Æ G,
    (toAddMonoidHom.comp (į A K.À)).range =
      𝔎 toAddMonoidHom.range (K.Î D : ℕ)
namespace Ü
variable {D : Ë G} {A : 𝖙 G}
def ğ (v : Ü D A) : 𝖑 ă :=
  v.1.range
def đ (v : Ü D A) (K : Æ G) :
    Ã A K.À →+ ă :=
  v.1.comp (į A K.À)
lemma 𝒻 (v : Ü D A) (K : Æ G) :
    (v.đ K).range =
      𝔎 v.ğ (K.Î D : ℕ) :=
  v.𝔠 K
def ļ (v : Ü D A)
    (K : Æ G) :
    Ã A K.À →+
      (Ą (K.Î D : ℕ)).1.range where
  toFun a := ⟨v.đ K a, by
    have b : v.đ K a ∈ (v.đ K).range := ⟨a, rfl⟩
    rw [v.𝒻 K] at b
    obtain ⟨z, _hz, c⟩ := b
    exact ⟨z, c⟩⟩
  map_zero' := by ext; simp [đ]
  map_add' x y := by
    apply 𝖃
    exact 𝖈 (v.đ K) x y
def ř (v : Ü D A) (K : Æ G) :
    Ã A K.À →+ ă :=
  (ŕ (K.Î D : ℕ)
    (K.Î D).2).1.comp
      (v.ļ K)
lemma Ċ (v : Ü D A)
    (K : Æ G)
    (a : Ã A K.À) :
    (K.Î D : ℕ) • v.ř K a = v.đ K a :=ς (K.Î D : ℕ)
    (K.Î D).2
    (v.ļ K a)
lemma 𝓤 (v : Ü D A)
    (K : Æ G)
    (a : Ã A K.À) :
    v.ř K a ∈ v.ğ := by
  have d : v.đ K a ∈ (v.đ K).range := ⟨a, rfl⟩
  rw [v.𝒻 K] at d
  obtain ⟨z, c, e⟩ := d
  have b : v.ļ K a =
      ⟨Ą (K.Î D : ℕ) z, ⟨z, rfl⟩⟩ := by
    apply 𝖃
    exact e.symm
  change ŕ (K.Î D : ℕ)
      (K.Î D).2
        (v.ļ K a) ∈ v.ğ
  rw [b]
  exact (𝓲 (K.Î D : ℕ)
    (K.Î D).2 z).symm ▸ c
def ë (v : Ü D A) (K : Æ G) :
    Ã A K.À →+ v.ğ :=
  (v.ř K).codRestrict v.ğ (fun a => v.𝓤 K a)
end Ü
def Í {G : Type} [𝖘 G] [𝖋 G]
    [𝖏 G]
    (K : 𝖉 G) (σ : G) : 𝖉 G where
  toSubgroup := ConjAct.toConjAct σ⁻¹ • K.1
  isClosed' := by
    convert IsClosed.preimage
      (IsTopologicalGroup.continuous_conj (G := G) σ) K.isClosed' using 1
    ext x
    change x ∈ (ConjAct.toConjAct σ⁻¹ • K.1 : 𝖐 G) ↔
      σ * x * σ⁻¹ ∈ K.1
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    simp [ConjAct.toConjAct_inv, inv_inv, ConjAct.toConjAct_smul]
@[simp]
lemma ÿ {G : Type} [𝖘 G] [𝖋 G]
    [𝖏 G]
    (K : 𝖉 G) (σ x : G) :
    x ∈ Í K σ ↔ σ * x * σ⁻¹ ∈ K := by
  change x ∈ (ConjAct.toConjAct σ⁻¹ • K.1 : 𝖐 G) ↔
    σ * x * σ⁻¹ ∈ K.1
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  simp [ConjAct.toConjAct_inv, inv_inv, ConjAct.toConjAct_smul]
def ì [𝖏 G]
    (A : 𝖙 G) (K : 𝖉 G) (σ : G)
    (a : Ã A K) :
    Ã A (Í K σ) := by
  refine ⟨A.ρ σ⁻¹ a.1, ?_⟩
  intro x
  let k : K.1 := ⟨σ * x.1 * σ⁻¹,
    (ÿ K σ x.1).mp x.2⟩
  calc
    A.ρ x.1 (A.ρ σ⁻¹ a.1) = A.ρ (x.1 * σ⁻¹) a.1 := by
      rw [𝖆]
      rfl
    _ = A.ρ (σ⁻¹ * k.1) a.1 := by simp [k, 𝖄]
    _ = A.ρ σ⁻¹ (A.ρ k.1 a.1) := by
      rw [𝖆]
      rfl
    _ = A.ρ σ⁻¹ a.1 := by rw [a.2 k]
@[simp]
lemma Ŏ [𝖏 G]
    (A : 𝖙 G) (K : 𝖉 G) (σ : G)
    (a : Ã A K) :
    ((ì A K σ a :
      Ã A (Í K σ)) : A.V) =
      A.ρ σ⁻¹ a.1 :=
  rfl
def ϭ {G : Type} [𝖘 G] [𝖋 G]
    (σ : G) :
    (ã G).1 ≃
      (ã G).1 where
  toFun x := ⟨σ * x.1 * σ⁻¹, trivial⟩
  invFun x := ⟨σ⁻¹ * x.1 * σ, trivial⟩
  left_inv x := by
    apply 𝖃
    simp [𝖄]
  right_inv x := by
    apply 𝖃
    simp [𝖄]
lemma 𝒽 {G : Type} [𝖘 G] [𝖋 G]
    (K : 𝖉 G)
    (x : (ã G).1) :
    x ∈ ď (ã G) K ↔ x.1 ∈ K :=
  Iff.rfl
def Ĉ
    {G : Type} [𝖘 G] [𝖋 G] [𝖏 G]
    (K : 𝖉 G) (σ : G) :
    (ñ (ã G) (Í K σ)) ≃
      (ñ (ã G) K) :=
  Quotient.congr (ϭ σ) (by
    intro x y
    rw [𝔮, 𝔮,
      𝒽, 𝒽,
      ÿ]
    change σ * (x.1⁻¹ * y.1) * σ⁻¹ ∈ K.1 ↔
      (σ * x.1 * σ⁻¹)⁻¹ * (σ * y.1 * σ⁻¹) ∈ K.1
    simp [𝖄])
@[simp]
lemma 𝓈
    {G : Type} [𝖘 G] [𝖋 G] [𝖏 G]
    (K : 𝖉 G) (σ : G)
    (x : (ã G).1) :
    Ĉ K σ (𝕺 x) =
      𝕺 (ϭ σ x) :=
  rfl
lemma ϡ [𝖏 G]
    (A : 𝖙 G) (K : 𝖉 G) (σ : G)
    (a : Ã A K)
    (q : ñ (ã G) (Í K σ)) :
    Ï A (ã G)
        (Í K σ)
        (ę (Í K σ))
        (ì A K σ a) q =
      A.ρ σ⁻¹
        (Ï A (ã G) K
          (ę K) a
          (Ĉ K σ q)) := by
  refine Quotient.inductionOn' q ?_
  intro x
  rw [í, 𝓈,
    í, Ŏ]
  calc
    A.ρ x.1 (A.ρ σ⁻¹ a.1) = A.ρ (x.1 * σ⁻¹) a.1 := by
      rw [𝖆]
      rfl
    _ = A.ρ (σ⁻¹ * (σ * x.1 * σ⁻¹)) a.1 := by simp [𝖄]
    _ = A.ρ σ⁻¹ (A.ρ (σ * x.1 * σ⁻¹) a.1) := by
      rw [𝖆]
      rfl
lemma Ϩ [𝖏 G]
    (A : 𝖙 G) (K : 𝖉 G) (σ : G)
    [ä (ã G) K]
    (a : Ã A K) :
    letI : ä (ã G) (Í K σ) :=
      Finite.of_equiv
        (ñ (ã G) K)
        (Ĉ K σ).symm
    ((Ð A (ã G)
        (Í K σ)
        (ę (Í K σ))
        (ì A K σ a) :
      Ã A (ã G)) : A.V) =
      A.ρ σ⁻¹
        ((Ð A (ã G) K
          (ę K) a :
          Ã A (ã G)) : A.V) := by
  let := 𝕻
    (ñ (ã G) K)
  let c :=
    Fintype.ofEquiv
      (ñ (ã G) K)
      (Ĉ K σ).symm
  have b : 𝕻
      (ñ (ã G) (Í K σ)) = c :=
    Subsingleton.elim _ _
  simp only [Ę, Ā]
  rw [b]
  calc
    ∑ q, Ï A (ã G)
        (Í K σ)
        (ę (Í K σ))
        (ì A K σ a) q =
      ∑ q, A.ρ σ⁻¹
        (Ï A (ã G) K
          (ę K) a
          (Ĉ K σ q)) := by
            apply 𝕽 rfl
            intro q _
            exact ϡ A K σ a q
    _ = A.ρ σ⁻¹
        (∑ q, Ï A (ã G) K
          (ę K) a
          (Ĉ K σ q)) := by
            rw [map_sum]
    _ = A.ρ σ⁻¹
        (∑ q, Ï A (ã G) K
          (ę K) a q) := by
            rw [(Ĉ K σ).sum_comp]
def ô
    (A : 𝖙 G) (K L : 𝖉 G)
    (f : L ≤ K)
    (b : Ö K L)
    (k : K.1) (a : Ã A L) :
    Ã A L := by
  refine ⟨A.ρ k.1 a.1, ?_⟩
  intro l
  let d := 𝕵 f l
  have g : k⁻¹ * d * k ∈ ď K L :=
    by simpa using b.conj_mem d l.2 k⁻¹
  let e : L.1 := ⟨(k⁻¹ * d * k).1, g⟩
  have c : (e : G) = (k⁻¹ * d * k : K.1) :=
    rfl
  calc
    A.ρ l.1 (A.ρ k.1 a.1) = A.ρ (l.1 * k.1) a.1 := by rw [𝖆]; rfl
    _ = A.ρ (k.1 * e.1) a.1 := by rw [c]; simp [d, 𝖄]
    _ = A.ρ k.1 (A.ρ e.1 a.1) := by rw [𝖆]; rfl
    _ = A.ρ k.1 a.1 := by rw [a.2 e]
@[simp]
lemma Ϝ
    (A : 𝖙 G) (K L : 𝖉 G)
    (c : L ≤ K)
    (b : Ö K L)
    (k : K.1) (a : Ã A L) :
    ((ô A K L c b k a : Ã A L) : A.V) =
      A.ρ k.1 a.1 :=
  rfl
lemma 𝒥
    (A : 𝖙 G) (K L : 𝖉 G)
    (c : L ≤ K)
    (b : Ö K L)
    [ä K L]
    (k : K.1) (a : Ã A L) :
    Ð A K L c (ô A K L c b k a) =
      Ð A K L c a := by
  apply 𝖃
  let := 𝕻 (ñ K L)
  let e : (ñ K L) ≃
      (ñ K L) :=
    Equiv.mulRight (𝕺 k)
  have d : ∀ q : ñ K L,
      Ï A K L c (ô A K L c b k a) q =
        Ï A K L c a (e q) := by
    intro q
    refine Quotient.inductionOn' q ?_
    intro x
    simp [í, Ϝ]
    have f : e (𝕺 x) = 𝕺 (x * k) := rfl
    rw [f, í]
    change A.ρ x.1 (A.ρ k.1 a.1) = A.ρ (x.1 * k.1) a.1
    rw [𝖆]
    rfl
  simp [Ę, Ā]
  simp_rw [d]
  exact e.sum_comp (Ï A K L c a)
lemma ũ
    {G : Type} [𝖘 G] [𝖋 G]
    (K L M : 𝖉 G)
    (a : M ≤ L)
    (b : L ≤ K)
    [ä K L]
    [ä L M] :
    ä K M :=
  Finite.of_equiv
    ((ñ K L) ×
      (ñ L M))
    (Subgroup.Ľ a b).symm
namespace Ë.ŋ
variable (T : Ë.ŋ G)
def χ : Ë.ě G where
  toú := T.to𝔓.χ
  ý := ũ
    T.á T.Ϥ T.𝔊 T.ł T.ĺ
instance 𝔡 :
    ä T.á T.𝔊 :=
  T.χ.ý
end Ë.ŋ
lemma Ϡ
    (A : 𝖙 G) (K L M : 𝖉 G)
    (b : M ≤ L)
    (c : L ≤ K)
    (a : Ã A M)
    (q : ñ K L)
    (r : ñ L M) :
    Ï A K M (b.trans c) a
        ((Subgroup.Ľ b c).symm (q, r)) =
      A.ρ (𝖁 q).1 (Ï A L M b a r) := by
  refine Quotient.inductionOn' r ?_
  intro x
  have d : (Subgroup.Ľ b c).symm
      (q, 𝕺 x) =
      𝕺 (𝖁 q * 𝕵 c x) := rfl
  rw [d, í, í]
  change A.ρ ((𝖁 q).1 * x.1) a.1 =
    A.ρ (𝖁 q).1 (A.ρ x.1 a.1)
  rw [𝖆]
  rfl
lemma 𝓒
    (A : 𝖙 G) (K L M : 𝖉 G)
    (b : M ≤ L)
    (c : L ≤ K)
    [ä K L]
    [ä L M]
    (a : Ã A M) :
    letI : ä K M :=
      ũ K L M b c
    Ð A K L c (Ð A L M b a) =
      Ð A K M (b.trans c) a := by
  apply 𝖃
  let := 𝕻 (ñ K L)
  let := 𝕻 (ñ L M)
  let e :=
    Fintype.ofEquiv
      ((ñ K L) ×
        (ñ L M))
      (Subgroup.Ľ b c).symm
  have d : 𝕻
      (ñ K M) = e :=
    Subsingleton.elim _ _
  have g : ∀ q : ñ K L,
      Ï A K L c (Ð A L M b a) q =
        A.ρ (𝖁 q).1 (Ā A L M b a) := by
    intro q
    calc
      Ï A K L c (Ð A L M b a) q =
          Ï A K L c (Ð A L M b a)
            (𝕺 (𝖁 q)) := by
              exact 𝖅
                (Ï A K L c (Ð A L M b a))
                (𝕼 q).symm
      _ = A.ρ (𝖁 q).1
          ((Ð A L M b a : Ã A L) : A.V) :=
        í A K L c (Ð A L M b a)
          (𝖁 q)
      _ = A.ρ (𝖁 q).1 (Ā A L M b a) := by
        rw [Ę]
  simp only [Ę, Ā]
  rw [d, 𝕽 rfl (fun q _ ↦ g q)]
  simp only [Ā]
  simp_rw [map_sum]
  rw [← Fintype.sum_prod_type (f := fun p :
    (ñ K L) ×
      (ñ L M) ↦
        A.ρ (𝖁 p.1).1
          (Ï A L M b a p.2))]
  calc
    ∑ p : (ñ K L) ×
        (ñ L M),
        A.ρ (𝖁 p.1).1 (Ï A L M b a p.2) =
      ∑ p, Ï A K M (b.trans c) a
        ((Subgroup.Ľ b c).symm p) := by
          apply Fintype.sum_congr
          intro p
          exact (Ϡ A K L M b c a p.1 p.2).symm
    _ = ∑ q, Ï A K M (b.trans c) a q :=
      (Subgroup.Ľ b c).symm.sum_comp
        (Ï A K M (b.trans c) a)
namespace Ë.ŋ
variable (T : Ë.ŋ G)
lemma 𝒹 (A : 𝖙 G)
    (a : Ã A T.𝔊) :
    Ð A T.á T.Ϥ T.ĺ
        (Ð A T.Ϥ T.𝔊 T.ł a) =
      Ð A T.á T.𝔊
        (T.ł.trans T.ĺ) a :=𝓒 A T.á T.Ϥ T.𝔊
    T.ł T.ĺ a
end Ë.ŋ
lemma Ŀ [𝖏 G]
    {K L : 𝖉 G} (b : L ≤ K)
    (s : G) :
    (Í L s).1 ≤
      (Í K s).1 := by
  intro x a
  change x ∈ Í L s at a
  change x ∈ Í K s
  rw [ÿ] at a ⊢
  exact b a
def ķ [𝖏 G]
    (K : 𝖉 G) (s : G) :
    K.1 ≃* (Í K s).1 where
  toFun k := ⟨s⁻¹ * k.1 * s, by
    change s⁻¹ * k.1 * s ∈ Í K s
    rw [ÿ]
    convert k.2 using 1
    simp [𝖄]⟩
  invFun x := ⟨s * x.1 * s⁻¹,
    (ÿ K s x.1).mp x.2⟩
  left_inv k := by
    apply 𝖃
    simp [𝖄]
  right_inv x := by
    apply 𝖃
    simp [𝖄]
  map_mul' a b := by
    apply 𝖃
    simp [𝖄]
lemma 𝓀 [𝖏 G]
    (K L : 𝖉 G)
    (_ : L ≤ K) (s : G) :
    (ď K L).map
        (ķ K s).toMonoidHom =
      ď (Í K s) (Í L s) := by
  ext x
  constructor
  · rintro ⟨k, a, rfl⟩
    change s⁻¹ * k.1 * s ∈ Í L s
    rw [ÿ]
    simpa [𝖄] using (show k.1 ∈ L from a)
  · intro hx
    refine ⟨(ķ K s).symm x, ?_, ?_⟩
    · change s * x.1 * s⁻¹ ∈ L.1
      exact (ÿ L s x.1).mp hx
    · exact (ķ K s).apply_symm_apply x
def Ń [𝖏 G]
    (K L : 𝖉 G)
    (d : L ≤ K) (s : G) :
    (ñ K L) ≃
      (ñ (Í K s) (Í L s)) :=
  Quotient.congr (ķ K s).toEquiv (by
    intro x y
    rw [𝔮, 𝔮]
    let e := ķ K s
    let H := ď K L
    let g := ď (Í K s) (Í L s)
    have a :=
      𝓀 K L d s
    rw [← a]
    constructor
    · intro hxy
      refine ⟨x⁻¹ * y, hxy, ?_⟩
      simp
    · rintro ⟨z, f, b⟩
      have c : z = x⁻¹ * y := by
        apply e.injective
        simpa using b
      simpa [c] using f)
@[simp]
lemma 𝓇 [𝖏 G]
    (K L : 𝖉 G)
    (a : L ≤ K) (s : G)
    (k : K.1) :
    Ń K L a s (𝕺 k) =
      𝕺 (ķ K s k) :=
  rfl
lemma ϟ [𝖏 G]
    (K L : 𝖉 G)
    (a : L ≤ K) (s : G)
    [ä K L] :
    ä (Í K s) (Í L s) :=
  Finite.of_equiv
    (ñ K L)
    (Ń K L a s)
lemma 𝓊
    [𝖏 G] (A : 𝖙 G)
    (K L : 𝖉 G)
    (b : L ≤ K) (s : G)
    (a : Ã A L)
    (q : ñ K L) :
    Ï A (Í K s)
        (Í L s)
        (Ŀ b s)
        (ì A L s a)
        (Ń K L b s q) =
      A.ρ s⁻¹ (Ï A K L b a q) := by
  refine Quotient.inductionOn' q ?_
  intro k
  rw [𝓇, í,
    í, Ŏ]
  calc
    A.ρ (s⁻¹ * k.1 * s) (A.ρ s⁻¹ a.1) =
        A.ρ ((s⁻¹ * k.1 * s) * s⁻¹) a.1 := by
      have c := 𝖅 (fun φ => φ a.1)
        (𝖆 A.ρ (s⁻¹ * k.1 * s) s⁻¹)
      exact c.symm
    _ = A.ρ (s⁻¹ * k.1) a.1 := by
      congr 2
      simp [𝖄]
    _ = A.ρ s⁻¹ (A.ρ k.1 a.1) := by
      exact 𝖅 (fun φ => φ a.1) (𝖆 A.ρ s⁻¹ k.1)
lemma 𝓐
    [𝖏 G] (A : 𝖙 G)
    (K L : 𝖉 G)
    (d : L ≤ K) (s : G)
    [ä K L]
    (a : Ã A L) :
    letI : ä (Í K s) (Í L s) :=
      ϟ K L d s
    Ð A (Í K s)
        (Í L s)
        (Ŀ d s)
        (ì A L s a) =
      ì A K s (Ð A K L d a) := by
  let f := Ŀ d s
  let := 𝕻
    (ñ K L)
  let e := Ń K L d s
  let c :=
    Fintype.ofEquiv (ñ K L) e
  have b : 𝕻
      (ñ (Í K s) (Í L s)) = c :=
    Subsingleton.elim _ _
  apply 𝖃
  simp only [Ę, Ā,
    Ŏ]
  rw [b]
  calc
    ∑ q, Ï A (Í K s)
        (Í L s) f
        (ì A L s a) q =
      ∑ q, Ï A (Í K s)
        (Í L s) f
        (ì A L s a) (e q) := by
          exact (e.sum_comp fun q =>
            Ï A (Í K s)
              (Í L s) f
              (ì A L s a) q).symm
    _ = ∑ q, A.ρ s⁻¹ (Ï A K L d a q) := by
      apply 𝕽 rfl
      intro q _
      exact 𝓊 A K L d s a q
    _ = A.ρ s⁻¹ (∑ q, Ï A K L d a q) := by
      rw [map_sum]
section
variable {D : Ë G} {A : 𝖙 G}
lemma Ë.𝓺
    {G : Type} [𝖘 G] [𝖋 G] [𝖏 G]
    (D : Ë G) (K : 𝖉 G) (σ : G) :
    D.Ş (Í K σ) = D.Ş K := by
  rw [D.Ś, D.Ś]
  ext z
  constructor
  · rintro ⟨x, a, rfl⟩
    let k : K.1 :=
      ⟨σ * x * σ⁻¹, (ÿ K σ x).mp a⟩
    refine ⟨k.1, k.2, ?_⟩
    simp [k, 𝖆, 𝖄]
  · rintro ⟨k, b, rfl⟩
    let x := σ⁻¹ * k * σ
    have a : x ∈ Í K σ := by
      rw [ÿ]
      change σ * x * σ⁻¹ ∈ K.1
      simpa [x, 𝖄] using b
    refine ⟨x, a, ?_⟩
    simp [x, 𝖆, 𝖄, mul_comm]
def Æ.ξ
    {G : Type} [𝖘 G] [𝖋 G]
    [𝖏 G] (K : Æ G) (σ : G) :
    Æ G where
  À := Í K.À σ
  Ļ := Finite.of_equiv
    (ñ (ã G) K.À)
    (Ĉ K.À σ).symm
lemma Æ.𝓪
    {G : Type} [𝖘 G] [𝖋 G]
    [𝖏 G] (K : Æ G)
    (D : Ë G) (σ : G) :
    (K.ξ σ).Î D = K.Î D := by
  apply PNat.eq
  change Nat.card
      (D.Į (Í K.À σ)) =
    Nat.card (D.Į K.À)
  unfold Ë.Į
  have a := D.𝓺 K.À σ
  apply Nat.card_congr
  exact Subgroup.quotientEquivOfEq
    (𝖅
      (fun H : 𝖐 Ĕ => H.subgroupOf (⊤ : 𝖐 Ĕ))
      a)
namespace Ü
lemma 𝓋 [𝖏 G]
    (v : Ü D A) (K : Æ G) (σ : G)
    (a : Ã A K.À) :
    v.ë (K.ξ σ)
        (ì A K.À σ a) =
      v.ë K a := by
  let : ä (ã G) (Í K.À σ) :=
    (K.ξ σ).Ļ
  apply 𝖃
  apply ć (K.Î D).2
  calc
    (K.Î D : ℕ) •
        v.ř (K.ξ σ)
          (ì A K.À σ a) =
      ((K.ξ σ).Î D : ℕ) •
        v.ř (K.ξ σ)
          (ì A K.À σ a) := by
            rw [K.𝓪 D σ]
    _ = v.đ (K.ξ σ)
        (ì A K.À σ a) :=
      v.Ċ (K.ξ σ) _
    _ = v.đ K a := by
      change v.1
          (į A (Í K.À σ)
            (ì A K.À σ a)) =
        v.1 (į A K.À a)
      congr 1
      apply 𝖃
      calc
        ((į A (Í K.À σ)
            (ì A K.À σ a) :
              Ã A (ã G)) : A.V) =
          A.ρ σ⁻¹
            ((į A K.À a :
              Ã A (ã G)) : A.V) := by
                simpa [į] using
                  (Ϩ A K.À σ a)
        _ = ((į A K.À a :
              Ã A (ã G)) : A.V) := by
                exact (į A K.À a).2 ⟨σ⁻¹, trivial⟩
    _ = (K.Î D : ℕ) • v.ř K a :=
      (v.Ċ K a).symm
lemma ϛ (v : Ü D A)
    (E : Ò G)
    (a : Ã A E.À.À) :
    let b := E.ņ D
    (b.Î : ℕ) •
        ((v.ë E.À a : v.ğ) : ă) =
      ((v.ë E.á
        (Ð A E.á.À E.À.À E.î a) : v.ğ) : ă) := by
  let b := E.ņ D
  apply ć (E.á.Î D).2
  change (b.á.Î : ℕ) •
      ((b.Î : ℕ) • v.ř E.À a) =
    (b.á.Î : ℕ) •
      v.ř E.á
        (Ð A E.á.À E.À.À E.î a)
  rw [smul_smul, Nat.mul_comm (b.á.Î : ℕ),
    b.ό D]
  change (E.À.Î D : ℕ) • v.ř E.À a =
    (E.á.Î D : ℕ) •
      v.ř E.á
        (Ð A E.á.À E.À.À E.î a)
  rw [v.Ċ E.À,
    v.Ċ E.á]
  let T : Ë.ŋ G := {
    𝔊 := E.À.À
    Ϥ := E.á.À
    á := ã G
    ł := E.î
    ĺ := ę E.á.À
    finiteTopQuotient := E.ý
    finiteBaseQuotient := E.á.Ļ }
  exact 𝖅 v.1
    (by simpa [T, į] using (T.𝒹 A a).symm)
end Ü
end
section
variable {D : Ë G} {A : 𝖙 G}
def Ê (A : 𝖙 G) (K L : 𝖉 G)
    (b : L ≤ K) :
    Ã A K →+ Ã A L where
  toFun a := ⟨a.1, fun l => a.2 ⟨l.1, b l.2⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl
@[simp]
lemma 𝒟 (A : 𝖙 G) (K L : 𝖉 G)
    (b : L ≤ K)
    (a : Ã A K) :
    ((Ê A K L b a : Ã A L) : A.V) = a.1 :=
  rfl
lemma ž
    (A : 𝖙 G) (E : Ë.ě G)
    (a : Ã A E.á) :
    Ð A E.á E.À E.î
        (Ê A E.á E.À E.î a) =
      (E.é : ℕ) • a := by
  apply 𝖃
  let := 𝕻
    (ñ E.á E.À)
  have b : ∀ q : ñ E.á E.À,
      Ï A E.á E.À E.î
        (Ê A E.á E.À E.î a) q = a.1 := by
    intro q
    refine Quotient.inductionOn' q ?_
    intro k
    rw [í, 𝒟]
    exact a.2 k
  simp [Ę, Ā]
  simp_rw [b]
  rw [Finset.sum_const, Finset.card_univ]
  change Fintype.card
      (ñ E.á E.À) • a.1 =
    (E.é : ℕ) • a.1
  rw [← E.𝒰,
    Subgroup.index, Nat.card_eq_fintype_card]
namespace Ü
def 𝒳 (v : Ü D A) : v.ğ :=
  ⟨1, by
    obtain ⟨a, b⟩ := v.𝔘 1
    exact ⟨a, by simpa using b⟩⟩
def ð (v : Ü D A) (K : Æ G)
    (π : Ã A K.À) : Prop :=
  v.ë K π = v.𝒳
def ė (v : Ü D A) (K : Æ G) :
    𝖑 (Ã A K.À) :=
  (v.ë K).ker
@[simp]
lemma ŝ (v : Ü D A)
    (K : Æ G)
    (u : Ã A K.À) :
    u ∈ v.ė K ↔ v.ë K u = 0 :=
  Iff.rfl
lemma Κ
    (v : Ü D A)
    (E : Ò G)
    (c : E.Ĺ D)
    (a : Ã A E.á.À) :
    v.ë E.À
        (Ê A E.á.À E.À.À E.î a) =
      v.ë E.á a := by
  let d := E.õ
  have b : (E.Î D : ℕ) = (E.é : ℕ) :=
    E.ı D c
  apply 𝖃
  apply ć (E.Î D).2
  calc
    (E.Î D : ℕ) •
        ((v.ë E.À
          (Ê A E.á.À E.À.À E.î a) :
          v.ğ) : ă) =
      ((v.ë E.á
        (Ð A E.á.À E.À.À E.î
          (Ê A E.á.À E.À.À E.î a)) :
          v.ğ) : ă) :=
        v.ϛ E
          (Ê A E.á.À E.À.À E.î a)
    _ = ((v.ë E.á ((E.é : ℕ) • a) :
          v.ğ) : ă) := by
        rw [show Ð A E.á.À E.À.À E.î
            (Ê A E.á.À E.À.À E.î a) =
              (E.é : ℕ) • a by
          simpa [d, Ò.õ,
              Ò.é] using
                ž A d a]
    _ = (E.é : ℕ) •
        ((v.ë E.á a : v.ğ) : ă) := by
          exact 𝖅 𝖂
            (map_nsmul (v.ë E.á) (E.é : ℕ) a)
    _ = (E.Î D : ℕ) •
        ((v.ë E.á a : v.ğ) : ă) := by
          rw [b]
lemma Ϛ (v : Ü D A)
    (E : Ò G)
    (a : E.Ĺ D)
    (π : Ã A E.á.À)
    (hπ : v.ð E.á π) :
    v.ð E.À
      (Ê A E.á.À E.À.À E.î π) := by
  rw [ð,
    v.Κ E a π]
  exact hπ
end Ü
end
namespace Ë
section
variable (D : Ë G)
def û [𝖊 G]
    {K : Â D} {L : 𝖉 G} {a : L ≤ K.À}
    [Ö K.À L]
    (σ : D.É K L a) : 𝖐 K.À.1 :=
  (D.Ý σ).1.comap
    (𝕸 (D.Þ K.À L))
@[simp]
lemma 𝔀
    [𝖊 G]
    (K : Â D) (L : 𝖉 G)
    (a : L ≤ K.À)
    [Ö K.À L]
    (σ : D.É K L a) (k : K.À.1) :
    k ∈ D.û σ ↔
      𝕺 k ∈
        (D.Ý σ).1 :=
  Iff.rfl
lemma ϣ
    [𝖊 G]
    (K : Â D) (L : 𝖉 G)
    (a : L ≤ K.À)
    [Ö K.À L]
    (σ : D.É K L a) :
    𝖕
      (D.û σ : Set K.À.1) :=(D.Ý σ).isClosed'.preimage
    continuous_quotient_mk'
def Ä [𝖊 G]
    {K : Â D} {L : 𝖉 G} {a : L ≤ K.À}
    [Ö K.À L]
    (σ : D.É K L a) : 𝖉 G where
  toSubgroup :=
    (D.û σ).map
      K.À.1.subtype
  isClosed' := by
    exact K.À.isClosed'.isClosedEmbedding_subtypeVal.isClosedMap _
      (D.ϣ K L a σ)
@[simp]
lemma 𝓕
    [𝖊 G]
    (K : Â D) (L : 𝖉 G)
    (a : L ≤ K.À)
    [Ö K.À L]
    (σ : D.É K L a) (g : G) :
    g ∈ D.Ä σ ↔
      ∃ k : K.À.1,
        k ∈ D.û σ ∧ k.1 = g := by
  rfl
lemma ß [𝖊 G]
    {K : Â D} {L : 𝖉 G} {a : L ≤ K.À}
    [Ö K.À L]
    (σ : D.É K L a) :
    (D.Ä σ).1 ≤ K.À.1 := by
  rintro g ⟨k, _, rfl⟩
  exact k.2
lemma ġ
    [𝖊 G]
    {K : Â D} {L : 𝖉 G} {a : L ≤ K.À}
    [Ö K.À L]
    (σ : D.É K L a) :
    ď K.À (D.Ä σ) =
      D.û σ := by
  ext k
  change
    (k.1 ∈ D.Ä σ) ↔
      k ∈ D.û σ
  rw [D.𝓕 K L a σ]
  constructor
  · rintro ⟨t, c, b⟩
    have : t = k := by
      apply 𝖃
      exact b
    simpa [this] using c
  · intro hk
    exact ⟨k, hk, rfl⟩
end
lemma Ė
    (D : Ë G) [𝖊 G]
    {K : Â D} {L : 𝖉 G} {a : L ≤ K.À}
    [Ö K.À L]
    (σ : D.É K L a) :
    D.Þ K.À L ≤
      D.û σ := by
  intro k b
  change QuotientGroup.mk k ∈
    (D.Ý σ).1
  rw [(𝔲 k).2 b]
  exact Subgroup.one_mem _
section
variable (D : Ë G)
lemma È
    [𝖊 G]
    {K : Â D} {L : 𝖉 G} {a : L ≤ K.À}
    [Ö K.À L]
    (σ : D.É K L a) :
    (D.Ģ L).1 ≤
      (D.Ä σ).1 := by
  intro g d
  let k : K.À.1 := ⟨g, a d.1⟩
  have c := d.1
  have b := d.2
  exact ⟨k,
    D.Ė σ ⟨c, b⟩,
    rfl⟩
lemma à
    [𝖊 G] [𝖍 G] [𝖎 G]
    {K : Â D} {L : 𝖉 G} {a : L ≤ K.À}
    [Ö K.À L]
    [ä K.À L]
    (σ : D.É K L a) :
    ä K.À (D.Ä σ) := by
  let N := D.Þ K.À L
  let Q := K.À.1 ⧸ N
  let Γ : 𝖐 Q :=
    (D.Ý σ).1
  let S :=
    D.û σ
  let : 𝖖 (Q ⧸ Γ) := by
    simpa [Q, Γ, N] using
      D.Η K L a σ
  have hΓ := Γ.index_ne_zero_of_finite
  have b : S.index ≠ 0 := by
    rw [show S = Γ.comap (𝕸 N) by rfl]
    rw [Subgroup.index_comap_of_surjective Γ
      (𝔬 N)]
    exact hΓ
  apply 𝔱
  change
    (ď K.À (D.Ä σ)).index ≠ 0
  rw [D.ġ σ]
  exact b
end
lemma ű
    (D : Ë G)
    [𝖊 G] [𝖍 G] [𝖎 G]
    [𝖌 G]
    {K : Â D} {L : 𝖉 G} {d : L ≤ K.À}
    [Ö K.À L]
    (σ : D.É K L d) :
    D.û σ ⊓
        D.ĝ K.À =
      D.Þ K.À L := by
  apply le_antisymm
  · intro k hk
    let a : D.Ý σ :=
      ⟨𝕺 k, hk.1⟩
    have c : D.Č σ a = 1 := by
      apply 𝕶
      apply ć
        (D.ü σ)
      change D.Å σ •
          (D.Č σ a).toAdd =
        D.Å σ • (1 : Ĕ).toAdd
      rw [D.Ĝ]
      change (D.ā K k).toAdd =
        D.Å σ • (1 : Ĕ).toAdd
      have b : D.ā K k = 1 := by
        change k ∈ (D.ā K).1.ker
        rw [D.Ł K]
        exact hk.2
      rw [b]
      simp
    have e : a = 1 := by
      apply D.ŀ σ
      simpa using c
    apply (𝔲 k).mp
    exact 𝖅 𝖂 e
  · intro k hk
    exact
      ⟨D.Ė σ hk,
        hk.2⟩
section
variable (D : Ë G)
lemma ň
    [𝖊 G] [𝖍 G] [𝖎 G]
    [𝖌 G]
    (K : Â D) (L : 𝖉 G)
    (e : L ≤ K.À)
    [Ö K.À L]
    (σ : D.É K L e) :
    D.Ģ (D.Ä σ) =
      D.Ģ L := by
  ext g
  constructor
  · intro hg
    obtain ⟨k, b, d⟩ := hg.1
    have a := hg.2
    have c : k ∈ D.ĝ K.À := by
      exact (𝖅 D.é d).trans a
    have f : k ∈ D.Þ K.À L := by
      rw [← D.ű σ]
      exact ⟨b, c⟩
    exact ⟨d ▸ f.1, hg.2⟩
  · intro hg
    let k : K.À.1 := ⟨g, e hg.1⟩
    have a := hg.2
    have h := hg.1
    have c := a
    have b : k ∈ D.û σ :=
      D.Ė σ ⟨h, c⟩
    exact ⟨⟨k, b, rfl⟩, hg.2⟩
def 𝔙 (K : Â D)
    (L : 𝖉 G) (a : L ≤ K.À)
    [(ď (G := G) K.À L).Normal]
    (σ τ : D.É K L a) :
    D.É K L a := by
  let m := D.Å σ
  let n := D.Å τ
  refine ⟨σ.1 * τ.1, m + n,
    Nat.add_pos_left (D.ü σ) n, ?_⟩
  rw [𝖆,
    D.Û σ,
    D.Û τ,
    pow_add]
instance 𝔞
    (K : Â D) (L : 𝖉 G)
    (a : L ≤ K.À)
    [(ď (G := G) K.À L).Normal] :
    Mul (D.É K L a) :=
  ⟨D.𝔙 K L a⟩
@[simp]
lemma 𝓩
    (K : Â D) (L : 𝖉 G)
    (a : L ≤ K.À)
    [(ď (G := G) K.À L).Normal]
    (σ τ : D.É K L a) :
    (σ * τ).1 = σ.1 * τ.1 :=
  rfl
end
end Ë
structure Õ (E K : 𝖉 G) where
  À : 𝖉 G
  𝒩 : E ≤ À
  î : À ≤ K
  Ļ : ä K À
namespace Õ
def á (E K : 𝖉 G) (b : E ≤ K) :
    Õ E K where
  À := K
  𝒩 := b
  î := le_rfl
  Ļ := by
    have a : ď K K = ⊤ := by
      ext x
      constructor
      · intro _
        trivial
      · intro _
        exact x.2
    dsimp [ä, ñ]
    rw [a]
    infer_instance
end Õ
namespace Ë
section
variable (D : Ë G)
def Á (L : 𝖉 G) :
    𝖉 G :=
  D.Ģ L
abbrev Ϯ (K L : 𝖉 G) : Type := ñ (D.Á K) (D.Á L)
abbrev 𝔅 (K L : 𝖉 G) : Prop := ä (D.Á K) (D.Á L)
abbrev è (A : 𝖙 G) (L : 𝖉 G) := Ã A (D.Á L)
end
lemma Ŝ
    (D : Ë G) (L : 𝖉 G) :
    D.Á L = D.Ģ L := by
  rfl
@[simp]
lemma ĸ
    (D : Ë G) (L : 𝖉 G) (g : G) :
    g ∈ D.Á L ↔ g ∈ L ∧ D.é g = 1 := by
  rw [D.Ŝ]
  exact D.𝓸 L g
section
variable (D : Ë G)
lemma 𝓜 (L : 𝖉 G) :
    (D.Á L).1 ≤ L.1 := by
  rw [D.Ŝ]
  exact inf_le_left
lemma å
    {L K : 𝖉 G} (a : L ≤ K) :
    (D.Á L).1 ≤ K.1 :=
  (D.𝓜 L).trans a
lemma Ì
    {K L : 𝖉 G} (c : L ≤ K) :
    (D.Á L).1 ≤
      (D.Á K).1 := by
  intro g d
  have hg' : g ∈ D.Á L := d
  obtain ⟨b, a⟩ := (D.ĸ L g).1 hg'
  exact (D.ĸ K g).2 ⟨c b, a⟩
lemma Ĭ
    (K L : 𝖉 G) (b : L ≤ K) :
    ď K (D.Á L) =
      D.Þ K L := by
  ext k
  constructor
  · intro hk
    have c :=
      (ĕ K (D.Á L)
        (D.å b) k).1 hk
    have a := (D.ĸ L k.1).1 c
    exact ⟨(ĕ K L b k).2 a.1,
      (D.ϓ K k).2 a.2⟩
  · intro hk
    apply (ĕ K (D.Á L)
      (D.å b) k).2
    apply (D.ĸ L k.1).2
    exact ⟨(ĕ K L b k).1 hk.1,
      (D.ϓ K k).1 hk.2⟩
lemma ï
    (K L : 𝖉 G) (a : L ≤ K)
    [Ö K L] :
    Ö K (D.Á L) := by
  dsimp [Ö]
  rw [D.Ĭ K L a]
  infer_instance
end
end Ë
namespace Ü
variable {D : Ë G} {A : 𝖙 G}
lemma Ž
    (v : Ü D A) (K : Æ G)
    {π π' : Ã A K.À}
    (hπ : v.ð K π) (hπ' : v.ð K π') :
    π' - π ∈ v.ė K := by
  rw [v.ŝ, map_sub, hπ, hπ']
  exact sub_self _
end Ü
namespace Ë
section
variable (D : Ë G)
def ŏ
    [𝖊 G] [𝖍 G] [𝖎 G]
    (K : Â D) (L : 𝖉 G)
    (a : L ≤ K.À)
    [Ö K.À L]
    [ä K.À L]
    (σ : D.É K L a) :
    Õ (D.Á L) K.À where
  À := D.Ä σ
  𝒩 := D.È σ
  î := D.ß σ
  Ļ := D.à σ
lemma Ù
    [𝖊 G] [𝖍 G] [𝖎 G]
    (K : Æ G) (L : 𝖉 G) (a : L ≤ K.À)
    [Ö K.À L] [ä K.À L]
    (σ : D.É (K.Ñ D) L a) :
    ä (ã G) (D.Ä σ) := by
  have : ä K.À (D.Ä σ) :=
    D.à σ
  exact ũ (ã G) K.À
    (D.Ä σ)
    (D.ß σ) (ę K.À)
end
end Ë
section reciprocityValues
variable {D : Ë G} {A : 𝖙 G}
end reciprocityValues
section
namespace FiniteCyclicSubextension
variable {K : Æ G}
end FiniteCyclicSubextension
variable {D : Ë G} {A : 𝖙 G}
namespace FiniteUnramifiedCyclicExtension
variable {K : Æ G}
end FiniteUnramifiedCyclicExtension
namespace FiniteCyclicSubextension
variable {K : Æ G}
end FiniteCyclicSubextension
namespace Ü
lemma ŵ
    (v : Ü D A) (E : Ò G)
    (b : Ö E.á.À E.À.À)
    (k : E.á.À.1)
    (a : Ã A E.À.À) :
    v.ë E.À
        (ô A E.á.À E.À.À E.î
          b k a) =
      v.ë E.À a := by
  apply 𝖃
  apply ć (E.À.Î D).2
  calc
    (E.À.Î D : ℕ) •
        ((v.ë E.À
          (ô A E.á.À E.À.À E.î
            b k a) : v.ğ) : ă) =
      v.đ E.À
        (ô A E.á.À E.À.À E.î
          b k a) :=
        v.Ċ E.À _
    _ = v.đ E.À a := by
      change v.1
          (į A E.À.À
            (ô A E.á.À E.À.À E.î
              b k a)) =
        v.1 (į A E.À.À a)
      congr 1
      let T : Ë.ŋ G := {
        𝔊 := E.À.À
        Ϥ := E.á.À
        á := ã G
        ł := E.î
        ĺ := ę E.á.À
        finiteTopQuotient := E.ý
        finiteBaseQuotient := E.á.Ļ }
      calc
        Ð A (ã G) E.À.À
            (E.î.trans (ę E.á.À))
            (ô A E.á.À E.À.À E.î
              b k a) =
          Ð A (ã G) E.á.À
            (ę E.á.À)
            (Ð A E.á.À E.À.À E.î
              (ô A E.á.À E.À.À E.î
                b k a)) :=
          (T.𝒹 A _).symm
        _ = Ð A (ã G) E.á.À
            (ę E.á.À)
            (Ð A E.á.À E.À.À E.î a) := by
          rw [𝒥 A E.á.À E.À.À
            E.î b k a]
        _ = Ð A (ã G) E.À.À
            (E.î.trans (ę E.á.À)) a :=
          T.𝒹 A a
    _ = (E.À.Î D : ℕ) •
        ((v.ë E.À a : v.ğ) : ă) :=
      (v.Ċ E.À a).symm
def 𝓽
    (v : Ü D A) (E : Ò G)
    (a : Ö E.á.À E.À.À)
    (k : E.á.À.1) :
    v.ė E.À →ₗ[ℤ] v.ė E.À where
  toFun u := ⟨ô A E.á.À E.À.À E.î
      a k u.1, by
    rw [ŝ,
      v.ŵ E a k u.1]
    exact u.2⟩
  map_add' u w := by
    apply 𝖃
    apply 𝖃
    exact 𝖈 (A.ρ k.1) _ _
  map_smul' n u := by
    apply 𝖃
    apply 𝖃
    exact map_zsmul (A.ρ k.1) n u.1.1
end Ü
namespace FiniteUnramifiedCyclicExtension
variable {K : Æ G}
end FiniteUnramifiedCyclicExtension
end
namespace Õ
def Υ [𝖊 G]
    {E K : 𝖉 G} (M : Õ E K) :
    𝖉 G where
  toSubgroup :=
    (ď K M.À).normalCore.map
      K.1.subtype
  isClosed' := by
    exact K.isClosed'.isClosedEmbedding_subtypeVal.isClosedMap _
      ((ď K M.À).normalCore_isClosed
        (𝓙 K M.À M.î))
lemma 𝔂 [𝖊 G]
    {E K : 𝖉 G} (M : Õ E K) :
    (M.Υ).1 ≤ K.1 := by
  rintro g ⟨k, _, rfl⟩
  exact k.2
lemma 𝓣 [𝖊 G]
    {E K : 𝖉 G} (M : Õ E K) :
    (M.Υ).1 ≤ M.À.1 := by
  rintro g ⟨k, hk, rfl⟩
  exact (ĕ K M.À M.î k).1
    ((ď K M.À).normalCore_le hk)
lemma Ÿ [𝖊 G]
    {E K : 𝖉 G} (M : Õ E K) :
    ď K M.Υ =
      (ď K M.À).normalCore := by
  ext k
  constructor
  · intro hk
    obtain ⟨d, c, b⟩ := hk
    have a : d = k := by
      apply 𝖃
      exact b
    simpa [a] using c
  · intro hk
    exact ⟨k, hk, rfl⟩
def ϒ [𝖊 G]
    {E K : 𝖉 G} (M : Õ E K)
    [Ö K E] :
    Õ E K where
  À := M.Υ
  𝒩 := by
    intro e d
    let f : K.1 := ⟨e, M.î (M.𝒩 d)⟩
    have c :=
      (ĕ K E (M.𝒩.trans M.î) f).2 d
    have b : ď K E ≤
        ď K M.À := by
      intro x g
      apply (ĕ K M.À M.î x).2
      exact M.𝒩
        ((ĕ K E (M.𝒩.trans M.î) x).1 g)
    have a :=
      (Subgroup.normal_le_normalCore.mpr b) c
    exact ⟨f, a, rfl⟩
  î := M.𝔂
  Ļ := by
    let H := ď K M.À
    let : H.FiniteIndex :=
      @Subgroup.finiteIndex_of_finite_quotient K.1 _ H M.Ļ
    let : H.normalCore.FiniteIndex := inferInstance
    dsimp [ä, ñ]
    rw [M.Ÿ]
    infer_instance
lemma Ϟ [𝖊 G]
    {E K : 𝖉 G} (M : Õ E K)
    [Ö K E] :
    (M.ϒ).À ≤ M.À :=
  M.𝓣
instance 𝓯 [𝖊 G]
    {E K : 𝖉 G} (M : Õ E K)
    [Ö K E] :
    Ö K (M.ϒ).À := by
  change (ď K M.Υ).Normal
  rw [M.Ÿ]
  infer_instance
def 𝒦
    {E K : 𝖉 G} (M : Õ E K)
    (S : 𝖉 G) : 𝖉 G :=
  M.À ⊓ S
lemma 𝔛
    {E K : 𝖉 G} (M : Õ E K)
    (S : 𝖉 G) :
    (M.𝒦 S).1 ≤ S.1 :=
  inf_le_right
lemma 𝓃
    {E K : 𝖉 G} (M : Õ E K)
    (S : 𝖉 G) (_ : S ≤ K)
    [a : ä K S] :
    ä K (M.𝒦 S) := by
  have c : M.À.1.relIndex K.1 ≠ 0 := by
    rw [Subgroup.relIndex]
    exact @𝔪 K.1 _
      (ď K M.À) M.Ļ
  have b : S.1.relIndex K.1 ≠ 0 := by
    rw [Subgroup.relIndex]
    exact @𝔪 K.1 _
      (ď K S) a
  apply 𝔱
  change (ď K (M.𝒦 S)).index ≠ 0
  have d : ď K (M.𝒦 S) =
      (M.À.1 ⊓ S.1).subgroupOf K.1 := rfl
  rw [d]
  simpa [Subgroup.relIndex] using
    Subgroup.relIndex_inf_ne_zero c b
lemma Ķ
    {P M K : 𝖉 G}
    (_ : P ≤ K)
    (g : M ≤ K)
    (f : P ≤ M)
    [a : ä K P] :
    ä M P := by
  have c : P.1.relIndex K.1 ≠ 0 := by
    rw [Subgroup.relIndex]
    exact @𝔪 K.1 _
      (ď K P) a
  have b : P.1.relIndex M.1 ≠ 0 := by
    intro e
    have d := Subgroup.relIndex_mul_relIndex
      P.1 M.1 K.1 f g
    rw [e, zero_mul] at d
    exact c d.symm
  apply 𝔱
  change (ď M P).index ≠ 0
  simpa [Subgroup.relIndex] using b
def 𝓧 {E K : 𝖉 G}
    (M N : Õ E K) :
    Õ E K where
  À := M.À ⊓ N.À
  𝒩 := fun x hx => ⟨M.𝒩 hx, N.𝒩 hx⟩
  î := (inf_le_left :
    (M.À ⊓ N.À).1 ≤ M.À.1).trans M.î
  Ļ := by
    let : ä K N.À := N.Ļ
    exact M.𝓃 N.À N.î
lemma 𝓖 {E K : 𝖉 G}
    (M N : Õ E K) :
    (M.𝓧 N).À ≤ M.À :=
  inf_le_left
lemma 𝓏 {E K : 𝖉 G}
    (M N : Õ E K) :
    (M.𝓧 N).À ≤ N.À :=
  inf_le_right
end Õ
namespace Ë
section
variable (D : Ë G)
def ν
    (K L : 𝖉 G) (_ : L ≤ K) :
    (D.Ϯ K L) →
      (ñ K L) :=
  𝖀
    (fun x : (D.Á K).1 =>
      (⟨x.1, x.2.1⟩ : K.1))
    (by
      intro x y a
      rw [𝔮] at a ⊢
      exact a.1)
lemma Ϙ
    (K L : 𝖉 G) (f : L ≤ K) :
    𝕳 (D.ν K L f) := by
  intro x y d
  refine Quotient.inductionOn₂' x y ?_ d
  intro a b e
  apply Quotient.sound'
  rw [𝔮]
  have c :
      (⟨a.1, a.2.1⟩ : K.1)⁻¹ * ⟨b.1, b.2.1⟩ ∈
        ď K L := by
    exact QuotientGroup.leftRel_apply.mp (Quotient.exact' e)
  refine ⟨c, ?_⟩
  change D.é (a.1⁻¹ * b.1) = 1
  rw [𝖆, 𝖇]
  rw [show D.é a.1 = 1 from a.2.2,
    show D.é b.1 = 1 from b.2.2]
  simp
lemma ø
    (K L : 𝖉 G) (a : L ≤ K)
    [ä K L] :
    D.𝔅 K L :=
  𝕲 (D.ν K L a)
    (D.Ϙ K L a)
def ĳ
    (K : Â D) (L : 𝖉 G)
    (b : L ≤ K.À)
    [Ö K.À L] :
    (D.Ϯ K.À L) →
      (D.Ô K L b).1.ker :=
  fun r => Quotient.liftOn' r
    (fun x : (D.Á K.À).1 => by
      let k : K.À.1 := ⟨x.1, x.2.1⟩
      refine ⟨𝕺 k, ?_⟩
      change k ∈ (D.ā K).1.ker
      rw [D.Ł K]
      exact x.2.2)
    (by
      intro x y a
      apply 𝖃
      apply QuotientGroup.eq.mpr
      rw [← D.Ĭ K.À L b]
      rw [𝔮] at a
      exact a)
lemma ϩ
    (K : Â D) (L : 𝖉 G)
    (d : L ≤ K.À)
    [Ö K.À L] :
    𝕴 (D.ĳ K L d) := by
  constructor
  · intro x y hxy
    refine Quotient.inductionOn₂' x y ?_ hxy
    intro a b g
    apply Quotient.sound'
    rw [𝔮]
    have i : 𝕺 (⟨a.1, a.2.1⟩ : K.À.1) =
        𝕺 (⟨b.1, b.2.1⟩ : K.À.1) :=
      𝖅 𝖂 g
    have e :
        (⟨a.1, a.2.1⟩ : K.À.1)⁻¹ * ⟨b.1, b.2.1⟩ ∈
          D.Þ K.À L :=
      QuotientGroup.eq.mp i
    refine ⟨e.1, ?_⟩
    change D.é (a.1⁻¹ * b.1) = 1
    rw [𝖆, 𝖇]
    rw [show D.é a.1 = 1 from a.2.2,
      show D.é b.1 = 1 from b.2.2]
    simp
  · intro z
    obtain ⟨k, h⟩ := 𝔬
      (D.Þ K.À L) z.1
    have c : D.ā K k = 1 := by
      exact (𝖅
        (D.Ô K L d) h).trans z.2
    have f : k ∈ D.ĝ K.À := by
      rw [← D.Ł K]
      exact c
    let x : (D.Á K.À).1 :=
      ⟨k.1, ⟨k.2, f⟩⟩
    refine ⟨𝕺 x, ?_⟩
    apply 𝖃
    exact h
def ĭ
    (K : Â D) (L : 𝖉 G)
    (a : L ≤ K.À)
    [Ö K.À L] :
    (D.Ϯ K.À L) ≃
      (D.Ô K L a).1.ker :=
  𝕹 (D.ĳ K L a)
    (D.ϩ K L a)
def Ç {A : 𝖙 G}
    (K L : 𝖉 G) (b : L ≤ K)
    [Ö K L]
    (q : D.ò K L)
    (a : D.è A L) :
    D.è A L :=
  Quotient.liftOn' q
    (fun k : K.1 =>
      ô A K (D.Á L)
        (D.å b)
        (D.ï K L b) k a)
    (by
      intro x y c
      rw [𝔮] at c
      rw [← D.Ĭ K L b] at c
      let l : (D.Á L).1 :=
        ⟨x.1⁻¹ * y.1, c⟩
      have d : y = x * 𝕵
          (D.å b) l := by
        apply 𝖃
        simp [l]
      apply 𝖃
      rw [d]
      change A.ρ x.1 a.1 = A.ρ (x.1 * l.1) a.1
      rw [𝖆]
      change A.ρ x.1 a.1 = A.ρ x.1 (A.ρ l.1 a.1)
      rw [a.2 l])
@[simp]
lemma 𝓘 (A : 𝖙 G)
    (K L : 𝖉 G) (b : L ≤ K)
    [Ö K L]
    (k : K.1)
    (a : D.è A L) :
    D.Ç K L b (𝕺 k) a =
      ô A K (D.Á L)
        (D.å b)
        (D.ï K L b) k a :=
  rfl
def 𝒞 (K : 𝖉 G)
    (k : K.1) :
    (D.Á K).1 ≃
      (D.Á K).1 where
  toFun x := ⟨k.1⁻¹ * x.1 * k.1, ⟨by
    exact K.1.mul_mem
      (K.1.mul_mem (K.1.inv_mem k.2) x.2.1) k.2, by
    change D.é (k.1⁻¹ * x.1 * k.1) = 1
    have a : D.é x.1 = 1 := x.2.2
    rw [𝖆, 𝖆, 𝖇, a]
    simp⟩⟩
  invFun x := ⟨k.1 * x.1 * k.1⁻¹, ⟨by
    exact K.1.mul_mem
      (K.1.mul_mem k.2 x.2.1) (K.1.inv_mem k.2), by
    change D.é (k.1 * x.1 * k.1⁻¹) = 1
    have a : D.é x.1 = 1 := x.2.2
    rw [𝖆, 𝖆, 𝖇, a]
    simp⟩⟩
  left_inv x := by
    apply 𝖃
    simp [𝖄]
  right_inv x := by
    apply 𝖃
    simp [𝖄]
lemma ŧ
    (K L : 𝖉 G) (e : L ≤ K)
    [b : Ö K L]
    (k : K.1) (l : (D.Á L).1) :
    k.1⁻¹ * l.1 * k.1 ∈ (D.Á L).1 := by
  let c : K.1 := ⟨l.1, e l.2.1⟩
  have d : k⁻¹ * c * k ∈ ď K L := by
    simpa [c] using b.conj_mem c l.2.1 k⁻¹
  refine ⟨?_, ?_⟩
  · exact d
  · change D.é (k.1⁻¹ * l.1 * k.1) = 1
    have a : D.é l.1 = 1 := l.2.2
    rw [𝖆, 𝖆, 𝖇, a]
    simp
def Š
    (K L : 𝖉 G) (a : L ≤ K)
    [Ö K L]
    (k : K.1) :
    (D.Ϯ K L) ≃
      (D.Ϯ K L) :=
  Quotient.congr (D.𝒞 K k) (by
    intro x y
    rw [𝔮, 𝔮]
    constructor
    · intro hxy
      let l : (D.Á L).1 :=
        ⟨x.1⁻¹ * y.1, hxy⟩
      have b := D.ŧ K L a k l
      change (k.1⁻¹ * x.1 * k.1)⁻¹ * (k.1⁻¹ * y.1 * k.1) ∈
        (D.Á L).1
      simpa [l, 𝖄] using b
    · intro hxy
      let l : (D.Á L).1 :=
        ⟨(k.1⁻¹ * x.1 * k.1)⁻¹ * (k.1⁻¹ * y.1 * k.1), hxy⟩
      have b := D.ŧ K L a k⁻¹ l
      change x.1⁻¹ * y.1 ∈ (D.Á L).1
      simpa [l, 𝖄] using b)
@[simp]
lemma 𝓁
    (K L : 𝖉 G) (a : L ≤ K)
    [Ö K L]
    (k : K.1) (x : (D.Á K).1) :
    D.Š K L a k (𝕺 x) =
      𝕺 (D.𝒞 K k x) :=
  rfl
lemma ϖ
    (A : 𝖙 G)
    (K L : 𝖉 G) (b : L ≤ K)
    [Ö K L]
    (k : K.1)
    (a : D.è A L)
    (r : D.Ϯ K L) :
    Ï A (D.Á K)
        (D.Á L) (D.Ì b)
        (ô A K (D.Á L)
          (D.å b)
          (D.ï K L b) k a) r =
      A.ρ k.1
        (Ï A (D.Á K)
          (D.Á L) (D.Ì b)
          a (D.Š K L b k r)) := by
  refine Quotient.inductionOn' r ?_
  intro x
  rw [í, D.𝓁,
    í, Ϝ]
  calc
    A.ρ x.1 (A.ρ k.1 a.1) = A.ρ (x.1 * k.1) a.1 := by
      rw [𝖆]
      rfl
    _ = A.ρ (k.1 * (k.1⁻¹ * x.1 * k.1)) a.1 := by
      simp [𝖄]
    _ = A.ρ k.1 (A.ρ (k.1⁻¹ * x.1 * k.1) a.1) := by
      rw [𝖆]
      rfl
lemma 𝓆 (A : 𝖙 G)
    (K L : 𝖉 G) (b : L ≤ K)
    [Ö K L]
    [D.𝔅 K L]
    (k : K.1)
    (a : D.è A L) :
    ((Ð A (D.Á K)
      (D.Á L) (D.Ì b)
      (ô A K (D.Á L)
        (D.å b)
        (D.ï K L b) k a) :
      D.è A K) : A.V) =
      A.ρ k.1
        ((Ð A (D.Á K)
          (D.Á L) (D.Ì b) a :
          D.è A K) : A.V) := by
  let R := D.Ϯ K L
  let e := D.Š K L b k
  let := 𝕻 R
  simp only [Ę, Ā]
  calc
    ∑ r : R, Ï A (D.Á K)
        (D.Á L) (D.Ì b)
        (ô A K (D.Á L)
          (D.å b)
          (D.ï K L b) k a) r =
      ∑ r : R, A.ρ k.1
        (Ï A (D.Á K)
          (D.Á L) (D.Ì b)
          a (e r)) := by
      apply 𝕽 rfl
      intro r _
      exact D.ϖ A K L b k a r
    _ = A.ρ k.1
        (∑ r : R, Ï A (D.Á K)
          (D.Á L) (D.Ì b)
          a (e r)) := by
      rw [map_sum]
    _ = A.ρ k.1
        (∑ r : R, Ï A (D.Á K)
          (D.Á L) (D.Ì b)
          a r) := by
      rw [e.sum_comp]
lemma ϧ
    (A : 𝖙 G)
    (K L : 𝖉 G) (b : L ≤ K)
    [Ö K L]
    [D.𝔅 K L]
    (q : D.ò K L)
    (a : D.è A L) :
    ((Ð A (D.Á K)
      (D.Á L) (D.Ì b)
      (D.Ç K L b q a) :
      D.è A K) : A.V) =
      ((D.Ç K L b q
        (Ê A (D.Á K)
          (D.Á L) (D.Ì b)
          (Ð A (D.Á K)
            (D.Á L) (D.Ì b)
            a)) : D.è A L) :
        A.V) := by
  let k := 𝖁 q
  have c := (𝕼 q).symm
  rw [c]
  exact D.𝓆 A K L b k a
def Ó {A : 𝖙 G}
    (K L : 𝖉 G) (b : L ≤ K)
    [Ö K L]
    (φ : D.ò K L)
    (n : ℕ)
    (a : D.è A L) :
    D.è A L :=
  ∑ i : Fin n, D.Ç K L b (φ ^ i.1) a
@[simp]
lemma 𝓵 (A : 𝖙 G)
    (K L : 𝖉 G) (b : L ≤ K)
    [Ö K L]
    (φ : D.ò K L)
    (n : ℕ)
    (a : D.è A L) :
    ((D.Ó K L b φ n a :
      D.è A L) : A.V) =
      ∑ i : Fin n,
        (D.Ç K L b (φ ^ i.1) a : A.V) :=
  by
    change (D.è A L).subtype
      (∑ i : Fin n,
        D.Ç K L b (φ ^ i.1) a) = _
    rw [map_sum]
    apply 𝕽 rfl
    intro i _
    rfl
end
def ń
    (D : Ë G) [𝖊 G]
    (K : Â D) (L : 𝖉 G)
    (b : L ≤ K.À)
    [Ö K.À L]
    (σ : D.É K L b) :
    (ñ K.À (D.Ä σ)) →
      ((D.ò K.À L) ⧸
        (D.Ý σ).1) :=
  𝖀
    (𝕸 (D.Þ K.À L))
    (by
      intro x y a
      rw [𝔮] at a ⊢
      rw [D.ġ σ] at a
      exact a)
lemma ζ
    (D : Ë G) [𝖊 G]
    (K : Â D) (L : 𝖉 G)
    (d : L ≤ K.À)
    [Ö K.À L]
    (σ : D.É K L d) :
    𝕴
      (D.ń K L d σ) := by
  constructor
  · intro x y hxy
    refine Quotient.inductionOn₂' x y ?_ hxy
    intro a b e
    apply Quotient.sound'
    rw [𝔮, D.ġ σ]
    have c := QuotientGroup.leftRel_apply.mp (Quotient.exact' e)
    exact c
  · intro z
    rcases z with ⟨q⟩
    obtain ⟨k, f⟩ := 𝔬
      (D.Þ K.À L) q
    refine ⟨𝕺 k, ?_⟩
    change 𝕺
        ((𝕸 (D.Þ K.À L)) k) =
      𝕺 q
    rw [f]
def 𝓂
    (D : Ë G) [𝖊 G]
    (K : Â D) (L : 𝖉 G)
    (a : L ≤ K.À)
    [Ö K.À L]
    (σ : D.É K L a) :
    (ñ K.À (D.Ä σ)) ≃
      ((D.ò K.À L) ⧸
        (D.Ý σ).1) :=
  𝕹
    (D.ń K L a σ)
    (D.ζ K L a σ)
section
variable (D : Ë G)
lemma ŷ
    [𝖊 G] [𝖍 G] [𝖎 G]
    [𝖌 G]
    (K : Â D) (L : 𝖉 G)
    (d : L ≤ K.À)
    [Ö K.À L]
    (σ : D.É K L d) :
    (D.Ý σ).1 ⊓
        (D.Ô K L d).1.ker =
      ⊥ := by
  ext q
  constructor
  · intro hq
    let a : D.Ý σ := ⟨q, hq.1⟩
    have b : D.ç σ a = 1 := hq.2
    have c : D.Č σ a = 1 := by
      apply 𝕶
      apply ć
        (D.ü σ)
      change D.Å σ •
          (D.Č σ a).toAdd =
        D.Å σ • (1 : Ĕ).toAdd
      rw [D.Ĝ, b]
      simp
    have e : a = 1 :=
      D.ŀ σ (by
        simpa using c)
    exact 𝖅 𝖂 e
  · intro hq
    have : q = 1 := hq
    subst q
    exact ⟨Subgroup.one_mem _, Subgroup.one_mem _⟩
def ş [𝖊 G]
    (K : Â D) (L : 𝖉 G)
    (a : L ≤ K.À)
    [Ö K.À L]
    (φ σ : D.É K L a) :
    (D.Ô K L a).1.ker ×
        Fin (D.Å σ) →
      ((D.ò K.À L) ⧸
        (D.Ý σ).1) :=
  fun p => 𝕺 (φ.1 ^ p.2.1 * p.1.1)
lemma 𝓌
    [𝖊 G] [𝖍 G] [𝖎 G]
    [𝖌 G]
    (K : Â D) (L : 𝖉 G)
    (k : L ≤ K.À)
    [Ö K.À L]
    (φ σ : D.É K L k)
    (hφ : D.Å φ = 1) :
    𝕳 (D.ş K L k φ σ) := by
  rintro ⟨h, i⟩ ⟨h', j⟩ hij
  let n := D.Å σ
  let r := D.Ô K L k
  have y := D.ü σ
  have hdφ : r φ.1 =
      𝕮 (1 : ă) := by
    change D.ö K L k φ.1 = _
    rw [D.Û φ, hφ]
    simp
  have p :=
    QuotientGroup.leftRel_apply.mp (Quotient.exact' hij)
  let γ : D.Ý σ :=
    ⟨(φ.1 ^ i.1 * h.1)⁻¹ * (φ.1 ^ j.1 * h'.1), p⟩
  have a :
      (D.ç σ γ).toAdd ∈
        (Ą n).1.range := by
    have q : D.ç σ γ ∈
        (D.ç σ).1.range :=
      ⟨γ, rfl⟩
    rw [D.ľ σ] at q
    exact q
  have d : ù n y
      (D.ç σ γ).toAdd = 0 := by
    have x :
        (D.ç σ γ).toAdd ∈
          (ù n y).ker := by
      rw [← Ŵ n y]
      exact a
    exact x
  have c : ù n y (1 : ă) = 1 := rfl
  have w : (j.1 : 𝖗 n) - (i.1 : 𝖗 n) = 0 := by
    have s : r h.1 = 1 := h.2
    have hdh' : r h'.1 = 1 := h'.2
    have g :
        r ((φ.1 ^ i.1 * h.1)⁻¹ * (φ.1 ^ j.1 * h'.1)) =
          (𝕮 (1 : ă) ^ i.1)⁻¹ *
            𝕮 (1 : ă) ^ j.1 := by
      rw [𝖆, 𝖇, 𝖆, 𝖆, map_pow, map_pow,
        hdφ, s, hdh', mul_one, mul_one]
    have b := 𝖅 𝕯 g
    change (D.ç σ γ).toAdd =
      -(i.1 • (1 : ă)) + j.1 • (1 : ă) at b
    rw [b] at d
    rw [𝖈, map_neg, map_nsmul, map_nsmul, c] at d
    simpa [sub_eq_add_neg, add_comm] using d
  have f : (i.1 : 𝖗 n) = (j.1 : 𝖗 n) := by
    exact (sub_eq_zero.mp w).symm
  have m : i.1 = j.1 := by
    have B := 𝖅 ZMod.val f
    simpa [𝔶 i.2, 𝔶 j.2] using B
  have z := Fin.ext m
  subst j
  have e : h.1⁻¹ * h'.1 ∈ r.1.ker := by
    have s : r h.1 = 1 := h.2
    have hdh' : r h'.1 = 1 := h'.2
    change r (h.1⁻¹ * h'.1) = 1
    rw [𝖆, 𝖇, s, hdh', inv_one, one_mul]
  have o : h.1⁻¹ * h'.1 ∈
      (D.Ý σ).1 := by
    simpa [𝖄] using p
  have t : h.1⁻¹ * h'.1 = 1 := by
    have F : h.1⁻¹ * h'.1 ∈ (⊥ : 𝖐
        (D.ò K.À L)) := by
      rw [← D.ŷ K L k σ]
      exact ⟨o, e⟩
    exact F
  have H : h = h' := by
    apply 𝖃
    exact inv_mul_eq_one.mp t
  subst h'
  rfl
lemma 𝓍
    [𝖊 G] [𝖍 G] [𝖎 G]
    [𝖌 G]
    (K : Â D) (L : 𝖉 G)
    (a : L ≤ K.À)
    [Ö K.À L]
    [i : ä K.À L]
    (φ σ : D.É K L a)
    (hφ : D.Å φ = 1) :
    𝕴 (D.ş K L a φ σ) := by
  let Q := D.ò K.À L
  let d := D.Ô K L a
  let H := d.1.ker
  let Γ : 𝖐 Q := (D.Ý σ).1
  let n := D.Å σ
  let j := D.Ğ K L a
  let : 𝖖 H :=
    𝕲 j
      (D.Ŋ K L a)
  let : 𝖖 (Q ⧸ Γ) := by
    simpa [Q, Γ] using D.Η K L a σ
  have hΓmap : Γ.map d.1 =
      (D.ç σ).1.range := by
    ext z
    constructor
    · rintro ⟨q, m, rfl⟩
      exact ⟨⟨q, m⟩, rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨q.1, q.2, rfl⟩
  have b : (⊤ : 𝖐 Q).map d.1 = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨q, m⟩ :=
      D.Đ K L a z
    exact ⟨q, trivial, m⟩
  have f : (Γ.map d.1).relIndex
      ((⊤ : 𝖐 Q).map d.1) = n := by
    rw [hΓmap, b, 𝔯,
      D.ľ σ,
      AddSubgroup.index_toSubgroup,
      Φ _
        (D.ü σ)]
  have c : (Γ ⊓ d.1.ker).relIndex
      ((⊤ : 𝖐 Q) ⊓ d.1.ker) = Nat.card H := by
    rw [show Γ ⊓ d.1.ker = ⊥ by
      simpa [Γ, d, Q] using
        D.ŷ K L a σ]
    rw [top_inf_eq]
    rw [Subgroup.relIndex_bot_left]
  have e : Γ.index = n * Nat.card H := by
    rw [← 𝔯]
    rw [Ĥ d.1 le_top,
      f, c]
  have g :
      Nat.card (H × Fin n) = Nat.card (Q ⧸ Γ) := by
    calc
      Nat.card (H × Fin n) =
          Nat.card H * Nat.card (Fin n) := Nat.card_prod _ _
      _ = Nat.card H * n := by
        have k : Nat.card (Fin n) = n := by
          calc
            Nat.card (Fin n) = Fintype.card (Fin n) :=
              Nat.card_eq_fintype_card
            _ = n := Fintype.card_fin n
        rw [k]
      _ = n * Nat.card H := Nat.mul_comm _ _
      _ = Γ.index := e.symm
      _ = Nat.card (Q ⧸ Γ) := Subgroup.index_eq_card Γ
  apply (Nat.bijective_iff_injective_and_card
    (D.ş K L a φ σ)).2
  exact ⟨D.𝓌 K L a φ σ hφ,
    by simpa [H, n, Q, Γ, d] using g⟩
def 𝓴
    [𝖊 G] [𝖍 G] [𝖎 G]
    [𝖌 G]
    (K : Â D) (L : 𝖉 G)
    (a : L ≤ K.À)
    [Ö K.À L]
    [b : ä K.À L]
    (φ σ : D.É K L a)
    (hφ : D.Å φ = 1) :
    (D.Ô K L a).1.ker ×
        Fin (D.Å σ) ≃
      ((D.ò K.À L) ⧸
        (D.Ý σ).1) :=
  𝕹 (D.ş K L a φ σ)
    (D.𝓍 K L a φ σ hφ)
def ċ
    [𝖊 G]
    (K : Â D) (L : 𝖉 G)
    (a : L ≤ K.À)
    [Ö K.À L]
    (φ σ : D.É K L a) :
    (D.Ϯ K.À L) ×
        Fin (D.Å σ) →
      (ñ K.À (D.Ä σ)) :=
  fun p =>
    let kφ := 𝖁 (φ.1 ^ p.2.1)
    let b := 𝖁 p.1
    𝕺 (kφ * (⟨b.1, b.2.1⟩ : K.À.1))
lemma ĵ
    [𝖊 G]
    (K : Â D) (L : 𝖉 G)
    (a : L ≤ K.À)
    [Ö K.À L]
    (φ σ : D.É K L a)
    (p : (D.Ϯ K.À L) ×
      Fin (D.Å σ)) :
    D.ń K L a σ
        (D.ċ K L a φ σ p) =
      D.ş K L a φ σ
        (D.ĭ K L a p.1, p.2) := by
  let kφ : K.À.1 := 𝖁 (φ.1 ^ p.2.1)
  let c : (D.Á K.À).1 := 𝖁 p.1
  let b : K.À.1 := ⟨c.1, c.2.1⟩
  have hkφ : (𝕸
      (D.Þ K.À L)) kφ = φ.1 ^ p.2.1 :=
    𝕼 (φ.1 ^ p.2.1)
  have d :
      (D.ĭ K L a p.1).1 =
        (𝕸 (D.Þ K.À L)) b := by
    calc
      (D.ĳ K L a p.1).1 =
          (D.ĳ K L a
            (𝕺 c)).1 := by
        exact 𝖅
          (fun r => (D.ĳ K L a r).1)
          (𝕼 p.1).symm
      _ = _ := rfl
  change 𝕺
      ((𝕸 (D.Þ K.À L))
        (kφ * b)) =
    𝕺
      (φ.1 ^ p.2.1 *
        (D.ĭ K L a p.1).1)
  rw [𝖆, hkφ, d]
lemma Ϗ
    [𝖊 G] [𝖍 G] [𝖎 G]
    [𝖌 G]
    (K : Â D) (L : 𝖉 G)
    (b : L ≤ K.À)
    [Ö K.À L]
    [e : ä K.À L]
    (φ σ : D.É K L b)
    (hφ : D.Å φ = 1) :
    𝕴 (D.ċ K L b φ σ) := by
  let g := D.ĭ K L b
  let d := D.𝓴 K L b φ σ hφ
  let a := D.𝓂 K L b σ
  have f : 𝕳 (D.ċ K L b φ σ) := by
    intro p q i
    apply (Equiv.prodCongr g (Equiv.refl _)).injective
    apply d.injective
    calc
      d (g p.1, p.2) =
          a (D.ċ K L b φ σ p) :=
        (D.ĵ K L b φ σ p).symm
      _ = a (D.ċ K L b φ σ q) :=
        𝖅 a i
      _ = d (g q.1, q.2) :=
        D.ĵ K L b φ σ q
  have c : 𝕰 (D.ċ K L b φ σ) := by
    intro q
    obtain ⟨p, k⟩ := d.surjective (a q)
    obtain ⟨r, j⟩ := (Equiv.prodCongr g (Equiv.refl _)).surjective p
    refine ⟨r, ?_⟩
    apply a.injective
    calc
      a (D.ċ K L b φ σ r) =
          d (g r.1, r.2) :=
        D.ĵ K L b φ σ r
      _ = d p := by
        apply 𝖅 d
        exact j
      _ = a q := k
  exact ⟨f, c⟩
def Ε
    [𝖊 G] [𝖍 G] [𝖎 G]
    [𝖌 G]
    (K : Â D) (L : 𝖉 G)
    (a : L ≤ K.À)
    [Ö K.À L]
    [b : ä K.À L]
    (φ σ : D.É K L a)
    (hφ : D.Å φ = 1) :
    (D.Ϯ K.À L) ×
        Fin (D.Å σ) ≃
      (ñ K.À (D.Ä σ)) :=
  𝕹 (D.ċ K L a φ σ)
    (D.Ϗ K L a φ σ hφ)
end
lemma ů
    (D : Ë G) (A : 𝖙 G)
    [𝖊 G] [𝖍 G] [𝖎 G]
    [𝖌 G]
    (K : Â D) (L : 𝖉 G)
    (b : L ≤ K.À)
    [Ö K.À L]
    [ä K.À L]
    (φ σ : D.É K L b)
    (hφ : D.Å φ = 1)
    (a : Ã A
      (D.Ä σ))
    (r : D.Ϯ K.À L)
    (i : Fin (D.Å σ)) :
    Ï A K.À (D.Ä σ)
        (D.ß σ) a
        (D.Ε K L b φ σ hφ (r, i)) =
      A.ρ (𝖁 (φ.1 ^ i.1)).1
        (Ï A (D.Á K.À)
          (D.Á L)
          (D.Ì b)
          (Ê A
            (D.Ä σ)
            (D.Á L)
            (D.È σ) a) r) := by
  let kφ := 𝖁 (φ.1 ^ i.1)
  let c := 𝖁 r
  let d : K.À.1 := ⟨c.1, c.2.1⟩
  change Ï A K.À
      (D.Ä σ)
      (D.ß σ) a
      (𝕺 (kφ * d)) = _
  rw [í]
  have e := (𝕼 r).symm
  rw [e, í]
  change A.ρ (kφ.1 * c.1) a.1 = A.ρ kφ.1 (A.ρ c.1 a.1)
  rw [𝖆]
  rfl
section
variable (D : Ë G)
lemma Ϫ
    (A : 𝖙 G)
    (K : Â D) (L : 𝖉 G)
    (c : L ≤ K.À)
    [Ö K.À L]
    [d : Fintype
      (D.Ϯ K.À L)]
    (φ : D.É K L c)
    (a : D.è A L)
    (i : ℕ) :
    ((D.Ç K.À L c (φ.1 ^ i)
      (Ê A (D.Á K.À)
        (D.Á L)
        (D.Ì c)
        (Ð A (D.Á K.À)
          (D.Á L)
          (D.Ì c) a)) :
        D.è A L) : A.V) =
      (@Finset.univ
        (D.Ϯ K.À L)
        (𝕻 _)).sum (fun r =>
          A.ρ (𝖁 (φ.1 ^ i)).1
            (Ï A (D.Á K.À)
              (D.Á L)
              (D.Ì c) a r)) := by
  let kφ := 𝖁 (φ.1 ^ i)
  have hkφ :=
    (𝕼 (φ.1 ^ i)).symm
  let b := Ê A (D.Á K.À)
    (D.Á L) (D.Ì c)
    (Ð A (D.Á K.À)
      (D.Á L) (D.Ì c) a)
  calc
    ((D.Ç K.À L c (φ.1 ^ i) b :
        D.è A L) : A.V) =
      (D.Ç K.À L c
        (𝕺 kφ) b : A.V) := by
          exact 𝖅
            (fun q => (D.Ç K.À L c q b : A.V)) hkφ
    _ = A.ρ kφ.1 b.1 := rfl
    _ = A.ρ kφ.1
        ((Ð A (D.Á K.À)
          (D.Á L)
          (D.Ì c) a :
            D.è A K.À) : A.V) := by
          rw [𝒟]
    _ = A.ρ kφ.1
        (Ā A (D.Á K.À)
          (D.Á L)
          (D.Ì c) a) := by
          rw [Ę]
    _ = A.ρ kφ.1
        ((@Finset.univ
          (D.Ϯ K.À L)
          (𝕻 _)).sum (fun r =>
            Ï A (D.Á K.À)
              (D.Á L)
              (D.Ì c) a r)) := by
          rfl
    _ = (@Finset.univ
        (D.Ϯ K.À L)
        (𝕻 _)).sum (fun r => A.ρ kφ.1
          (Ï A (D.Á K.À)
            (D.Á L)
            (D.Ì c) a r)) := by
          rw [map_sum]
lemma ε (A : 𝖙 G)
    [𝖊 G] [𝖍 G] [𝖎 G]
    [𝖌 G]
    (K : Â D) (L : 𝖉 G)
    (c : L ≤ K.À)
    [Ö K.À L]
    [ä K.À L]
    (φ σ : D.É K L c)
    (hφ : D.Å φ = 1)
    (a : Ã A
      (D.Ä σ)) :
    letI : ä K.À (D.Ä σ) :=
      D.à σ
    letI : D.𝔅 K.À L :=
      D.ø K.À L c
    ((Ð A K.À (D.Ä σ)
      (D.ß σ) a :
        Ã A K.À) : A.V) =
      ((D.Ó K.À L c φ.1
        (D.Å σ)
        (Ê A (D.Á K.À)
          (D.Á L)
          (D.Ì c)
          (Ð A (D.Á K.À)
            (D.Á L)
            (D.Ì c)
            (Ê A
              (D.Ä σ)
              (D.Á L)
              (D.È σ) a))) :
          D.è A L) : A.V) := by
  let : ä K.À (D.Ä σ) :=
    D.à σ
  let : D.𝔅 K.À L :=
    D.ø K.À L c
  let R := D.Ϯ K.À L
  let n := D.Å σ
  let e := D.Ε K L c φ σ hφ
  let d := Ê A
    (D.Ä σ)
    (D.Á L)
    (D.È σ) a
  let b := Ê A (D.Á K.À)
    (D.Á L) (D.Ì c)
    (Ð A (D.Á K.À)
      (D.Á L) (D.Ì c) d)
  let := 𝕻 R
  let := 𝕻
    (ñ K.À (D.Ä σ))
  rw [Ę, Ā,
    D.𝓵]
  calc
    ∑ q, Ï A K.À
        (D.Ä σ)
        (D.ß σ) a q =
      ∑ p : R × Fin n,
        Ï A K.À
          (D.Ä σ)
          (D.ß σ) a (e p) :=
      (e.sum_comp _).symm
    _ = ∑ p : R × Fin n,
        A.ρ (𝖁 (φ.1 ^ p.2.1)).1
          (Ï A (D.Á K.À)
            (D.Á L) (D.Ì c)
            d p.1) := by
      apply 𝕽 rfl
      intro p _
      exact D.ů
        A K L c φ σ hφ a p.1 p.2
    _ = ∑ i : Fin n, ∑ r : R,
        A.ρ (𝖁 (φ.1 ^ i.1)).1
          (Ï A (D.Á K.À)
            (D.Á L) (D.Ì c)
            d r) := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_comm
    _ = ∑ i : Fin n,
        (D.Ç K.À L c (φ.1 ^ i.1) b : A.V) := by
      apply 𝕽 rfl
      intro i _
      exact (D.Ϫ
        A K L c φ d i.1).symm
lemma ū
    (A : 𝖙 G)
    (K L : 𝖉 G) (b : L ≤ K)
    [Ö K L]
    [ä K L]
    (φ : D.ò K L)
    (n : ℕ)
    (a : D.è A L) :
    letI : D.𝔅 K L :=
      D.ø K L b
    ((Ð A (D.Á K)
      (D.Á L) (D.Ì b)
      (D.Ó K L b φ n a) :
        D.è A K) : A.V) =
      ((D.Ó K L b φ n
        (Ê A (D.Á K)
          (D.Á L) (D.Ì b)
          (Ð A (D.Á K)
            (D.Á L) (D.Ì b)
            a)) : D.è A L) :
        A.V) := by
  let : D.𝔅 K L :=
    D.ø K L b
  change
    ((Ð A (D.Á K)
      (D.Á L) (D.Ì b))
      (∑ i : Fin n, D.Ç K L b (φ ^ i.1) a)).1 =
      (∑ i : Fin n, D.Ç K L b (φ ^ i.1)
        (Ê A (D.Á K)
          (D.Á L) (D.Ì b)
          (Ð A (D.Á K)
            (D.Á L) (D.Ì b)
            a))).1
  simp only [map_sum]
  change (D.è A K).subtype
      (∑ i : Fin n, Ð A (D.Á K)
        (D.Á L) (D.Ì b)
        (D.Ç K L b (φ ^ i.1) a)) =
    (D.è A L).subtype
      (∑ i : Fin n, D.Ç K L b (φ ^ i.1)
        (Ê A (D.Á K)
          (D.Á L) (D.Ì b)
          (Ð A (D.Á K)
            (D.Á L) (D.Ì b)
            a)))
  rw [map_sum, map_sum]
  apply 𝕽 rfl
  intro i _
  exact D.ϧ A K L b (φ ^ i.1) a
lemma Ι (A : 𝖙 G)
    [𝖊 G] [𝖍 G] [𝖎 G]
    [𝖌 G]
    (K : Â D) (L : 𝖉 G)
    (c : L ≤ K.À)
    [Ö K.À L]
    [ä K.À L]
    (φ σ : D.É K L c)
    (hφ : D.Å φ = 1)
    (a : Ã A
      (D.Ä σ)) :
    letI : ä K.À (D.Ä σ) :=
      D.à σ
    letI : D.𝔅 K.À L :=
      D.ø K.À L c
    let n := D.Å σ
    let f := Ê A
      (D.Ä σ)
      (D.Á L)
      (D.È σ) a
    let b := Ê A (D.Á K.À)
      (D.Á L) (D.Ì c)
      (Ð A (D.Á K.À)
        (D.Á L) (D.Ì c) f)
    let φnAI := D.Ó K.À L c φ.1 n f
    (((Ð A K.À (D.Ä σ)
      (D.ß σ) a :
        Ã A K.À) : A.V) =
      ((Ð A (D.Á K.À)
        (D.Á L) (D.Ì c)
        φnAI : D.è A K.À) : A.V)) ∧
    (((Ð A (D.Á K.À)
      (D.Á L) (D.Ì c)
      φnAI : D.è A K.À) : A.V) =
      ((D.Ó K.À L c φ.1 n b :
        D.è A L) : A.V)) := by
  let : ä K.À (D.Ä σ) :=
    D.à σ
  let : D.𝔅 K.À L :=
    D.ø K.À L c
  let n := D.Å σ
  let f := Ê A
    (D.Ä σ)
    (D.Á L)
    (D.È σ) a
  let b := Ê A (D.Á K.À)
    (D.Á L) (D.Ì c)
    (Ð A (D.Á K.À)
      (D.Á L) (D.Ì c) f)
  let φnAI := D.Ó K.À L c φ.1 n f
  have e :
      ((Ð A K.À (D.Ä σ)
        (D.ß σ) a :
          Ã A K.À) : A.V) =
        ((D.Ó K.À L c φ.1 n b :
          D.è A L) : A.V) := by
    simpa [n, f, b] using
      D.ε A K L c φ σ hφ a
  have d :
      ((Ð A (D.Á K.À)
        (D.Á L) (D.Ì c)
        φnAI : D.è A K.À) : A.V) =
        ((D.Ó K.À L c φ.1 n b :
          D.è A L) : A.V) := by
    simpa [n, f, b, φnAI] using
      D.ū
        A K.À L c φ.1 n f
  exact ⟨e.trans d.symm, d⟩
end
end Ë
namespace FiniteGaloisSubextension
variable {K : 𝖉 G}
end FiniteGaloisSubextension
lemma Ų {R : Type} [𝖘 R]
    (B : 𝖙 R) (g : R) (n : ℕ) (x : B.V) :
    B.ρ (g ^ n) x = ((B.ρ g)^[n]) x := by
  let : Module ℤ B.V := B.hV2
  rw [map_pow, Module.End.coe_pow]
namespace Ü
variable {D : Ë G} {A : 𝖙 G}
lemma ϐ
    (v : Ü D A) (E : Ò G)
    (u : v.ė E.á) :
    Ê A E.á.À E.À.À E.î u.1 ∈
      v.ė E.À := by
  rw [v.ŝ]
  apply 𝖃
  let b := E.ņ D
  apply ć b.Î.2
  change (b.Î : ℕ) •
      ((v.ë E.À
        (Ê A E.á.À E.À.À E.î u.1) :
        v.ğ) : ă) =
    (b.Î : ℕ) • ((0 : v.ğ) : ă)
  have a :=
    v.ϛ E
      (Ê A E.á.À E.À.À E.î u.1)
  have htower' :
      (b.Î : ℕ) •
          ((v.ë E.À
            (Ê A E.á.À E.À.À E.î u.1) :
            v.ğ) : ă) =
        ((v.ë E.á
          (Ð A E.á.À E.À.À E.î
            (Ê A E.á.À E.À.À E.î u.1)) :
              v.ğ) : ă) := by
    simpa [b] using a
  rw [htower']
  rw [show Ð A E.á.À E.À.À E.î
      (Ê A E.á.À E.À.À E.î u.1) =
        (E.é : ℕ) • u.1 by
    exact ž A E.õ u.1]
  rw [map_nsmul]
  have c : v.ë E.á u.1 = 0 := u.2
  simp [c]
def Β
    (v : Ü D A) (E : Ò G) :
    v.ė E.á →+ v.ė E.À where
  toFun u := ⟨Ê A E.á.À E.À.À E.î u.1,
    v.ϐ E u⟩
  map_zero' := by apply 𝖃; rfl
  map_add' _ _ := by apply 𝖃; rfl
lemma Ņ
    (v : Ü D A) (E : Ò G)
    (F : Æ G) (h : E.À = F)
    (u : v.ė E.á) :
    (((h ▸ v.Β E u : v.ė F).1 :
        Ã A F.À) : A.V) = u.1.1 := by
  cases h
  rfl
end Ü
namespace Ë
section
variable (D : Ë G)
def ą
    (A : 𝖙 G) (K L : 𝖉 G)
    (c : L ≤ K)
    [Ö K L]
    (q : D.ò K L) :
    D.è A L →ₗ[ℤ]
      D.è A L where
  toFun := D.Ç K L c q
  map_add' a b := by
    rcases q with ⟨k⟩
    apply 𝖃
    exact 𝖈 (A.ρ k.1) _ _
  map_smul' n a := by
    rcases q with ⟨k⟩
    apply 𝖃
    exact map_zsmul (A.ρ k.1) n a.1
def č
    (A : 𝖙 G) (K L : 𝖉 G)
    (b : L ≤ K)
    [Ö K L] :
    𝖙 (D.ò K L) :=
  Rep.of
    { toFun := D.ą A K L b
      map_one' := by
        ext a
        change A.ρ (1 : G) a.1 = a.1
        simp
      map_mul' := by
        intro q r
        refine Quotient.inductionOn₂' q r ?_
        intro k l
        ext a
        change A.ρ (k.1 * l.1) a.1 = A.ρ k.1 (A.ρ l.1 a.1)
        rw [𝖆]
        rfl }
@[simp]
lemma 𝓾
    (A : 𝖙 G) (K L : 𝖉 G)
    (b : L ≤ K)
    [Ö K L]
    (q : D.ò K L)
    (a : D.è A L) :
    (D.č A K L b).ρ q a =
      D.Ç K L b q a :=
  rfl
lemma Α
    (A : 𝖙 G)
    (K L : 𝖉 G) (b : L ≤ K)
    [Ö K L]
    (φ : D.ò K L) (n : ℕ)
    (a : D.è A L) :
    birkhoffSum
        ((D.č A K L b).ρ φ) id n a =
      D.Ó K L b φ n a := by
  unfold birkhoffSum Ó
  rw [Finset.sum_fin_eq_sum_range]
  apply 𝕽 rfl
  intro i c
  simp only [id_eq, Finset.mem_range.mp c, dite_true]
  exact (Ų
    (D.č A K L b) φ i a).symm
lemma 𝓶 (A : 𝖙 G)
    (K L : 𝖉 G) (c : L ≤ K)
    [Ö K L]
    (φ : D.ò K L)
    (n m : ℕ)
    (x : D.è A L) :
    D.Ó K L c φ (n + m) x =
      D.Ó K L c φ n x +
        D.Ó K L c φ m
          (D.Ç K L c (φ ^ n) x) := by
  let B := D.č A K L c
  have e (r : ℕ)
      (a : D.è A L) :
      birkhoffSum (B.ρ φ) id r a =
        D.Ó K L c φ r a :=
    D.Α A K L c φ r a
  have d :=
    (Ų B φ n x).symm
  exact ((e (n + m) x).symm.trans
    (birkhoffSum_add (B.ρ φ) id n m x)).trans
      (congrArg₂
        (fun a b : D.è A L => a + b)
        (e n x)
        ((e m (((B.ρ φ)^[n]) x)).trans
          (𝖅 (D.Ó K L c φ m) d)))
lemma š
    (A : 𝖙 G)
    (K L : 𝖉 G) (b : L ≤ K)
    [Ö K L]
    (φ : D.ò K L) (n : ℕ)
    (a : D.è A L) :
    D.Ç K L b φ
        (D.Ó K L b φ n a) -
        D.Ó K L b φ n a =
      D.Ç K L b (φ ^ n) a - a := by
  let B := D.č A K L b
  have h := birkhoffSum_apply_sub_birkhoffSum (B.ρ φ) id n a
  have c :
      B.ρ φ (birkhoffSum (B.ρ φ) id n a) =
        birkhoffSum (B.ρ φ) id n (B.ρ φ a) := by
    calc
      B.ρ φ (birkhoffSum (B.ρ φ) id n a) =
          birkhoffSum (B.ρ φ) (B.ρ φ ∘ id) n a :=
        map_birkhoffSum (B.ρ φ) (B.ρ φ) id n a
      _ = birkhoffSum (B.ρ φ) id n (B.ρ φ a) := by
        unfold birkhoffSum
        apply 𝕽 rfl
        intro i _
        simp [Function.comp_apply, id_eq]
        exact (Function.Commute.self_iterate (B.ρ φ) i).eq a
  rw [← c] at h
  simp [id_eq] at h
  rw [D.Α A K L b,
    ← Ų B φ n a] at h
  change
    D.Ç K L b φ
          (D.Ó K L b φ n a) -
        D.Ó K L b φ n a =
      D.Ç K L b (φ ^ n) a - a at h
  exact h
lemma ŉ (A : 𝖙 G)
    (K L : 𝖉 G) (a : L ≤ K)
    [Ö K L]
    (φ : D.ò K L)
    (n : ℕ)
    (x y : D.è A L) :
    D.Ó K L a φ n (x - y) =
      D.Ó K L a φ n x -
        D.Ó K L a φ n y := by
  unfold Ë.Ó
  change
    (∑ i : Fin n,
      D.ą A K L a (φ ^ i.1) (x - y)) =
      (∑ i : Fin n,
        D.ą A K L a (φ ^ i.1) x) -
      ∑ i : Fin n,
        D.ą A K L a (φ ^ i.1) y
  simp [map_sub, Finset.sum_sub_distrib]
end
end Ë
namespace Õ
def Ο
    {E : 𝖉 G} (K : Æ G)
    (M : Õ E K.À) :
    Ò G := by
  letI : ä K.À M.À :=
    M.Ļ
  exact Ò.𝓗 M.À K M.î
def ó
    {E : 𝖉 G} (K : Æ G)
    (M : Õ E K.À) : Æ G :=
  (M.Ο K).À
end Õ
namespace Ü
variable {D : Ë G} {A : 𝖙 G}
def 𝓛
    (v : Ü D A) (E : 𝖉 G)
    (K : Æ G)
    (a : Ã A E) : Prop :=
  ∃ M : Õ E K.À,
    ∃ u : v.ė (M.ó K),
      Ê A M.À E M.𝒩 u.1 = a
def ģ
    (v : Ü D A) (E : 𝖉 G)
    (K : Æ G)
    (r : E ≤ K.À) :
    𝖑 (Ã A E) where
  carrier := {a | v.𝓛 E K a}
  zero_mem' := by
    let M := Õ.á E K.À r
    refine ⟨M, 0, ?_⟩
    rfl
  add_mem' := by
    intro a b q y
    rcases q with ⟨M, u, hu⟩
    rcases y with ⟨N, w, hw⟩
    let P := M.𝓧 N
    let k :=
      P.Ļ
    let n := M.𝓖 N
    let m := M.𝓏 N
    let f :=
      Õ.Ķ
        P.î M.î n
    let e :=
      Õ.Ķ
        P.î N.î m
    let : ä (M.ó K).À P.À := by
      exact f
    let : ä (N.ó K).À P.À := by
      exact e
    let j :=
      Ò.𝓗
        P.À (M.ó K) n
    let i :=
      Ò.𝓗
        P.À (N.ó K) m
    let d : j.À = P.ó K :=
      Æ.𝓓 _ _ rfl
    let c : i.À = P.ó K :=
      Æ.𝓓 _ _ rfl
    let t :=
      d ▸ v.Β j u
    let s :=
      c ▸ v.Β i w
    refine ⟨P, t + s, ?_⟩
    apply 𝖃
    have h : u.1.1 = a.1 :=
      𝖅 (fun x : Ã A E => x.1) hu
    have g : w.1.1 = b.1 :=
      𝖅 (fun x : Ã A E => x.1) hw
    change t.1.1 + s.1.1 = a.1 + b.1
    have p :=
      v.Ņ j
        (P.ó K) d u
    have o :=
      v.Ņ i
        (P.ó K) c w
    rw [p, o, h, g]
  neg_mem' := by
    intro a q
    rcases q with ⟨M, u, hu⟩
    refine ⟨M, -u, ?_⟩
    apply 𝖃
    exact 𝖅 Neg.neg (𝖅 𝖂 hu)
abbrev ϙ (v : Ü D A) (K : Æ G) (L : 𝖉 G) (a : L ≤ K.À) :=
  v.ģ (D.Á L) K (D.å a)
@[simp]
lemma Δ
    (v : Ü D A) (E : 𝖉 G)
    (K : Æ G)
    (b : E ≤ K.À)
    (a : Ã A E) :
    a ∈ v.ģ E K b ↔
      v.𝓛 E K a :=
  Iff.rfl
lemma Ű
    (v : Ü D A) [𝖊 G]
    (K : Æ G) (L : 𝖉 G)
    (d : L ≤ K.À)
    [Ö K.À L]
    (q : D.ò K.À L)
    (a : D.è A L)
    (o : a ∈ v.ϙ K L d) :
    D.Ç K.À L d q a ∈
      v.ϙ K L d := by
  let E := D.Á L
  let p := D.å d
  let h :=
    D.ï K.À L d
  rcases o with ⟨M, u, hu⟩
  let R := M.ϒ
  have i :=
    M.Ϟ
  let g :=
    R.Ļ
  let c :=
    Õ.Ķ R.î M.î i
  let : ä (M.ó K).À R.À := by
    exact c
  let k := 𝖁 q
  have m :
      (𝕺 k :
        D.ò K.À L) = q :=
    𝕼 q
  let f :=
    Ò.𝓗
      R.À (M.ó K) i
  let r := R.Ο K
  let b : f.À = R.ó K :=
    Æ.𝓓 _ _ rfl
  let n :=
    b ▸ v.Β f u
  let uR' : v.ė (R.ó K) :=
    v.𝓽 r
      (inferInstance : Ö K.À R.À) k n
  refine ⟨R, uR', ?_⟩
  rw [← m]
  apply 𝖃
  have e : u.1.1 = a.1 :=
    𝖅 (fun z : Ã A E => z.1) hu
  change A.ρ k.1 n.1.1 = A.ρ k.1 a.1
  have j :=
    v.Ņ f
      (R.ó K) b u
  rw [j, e]
lemma ĩ
    (v : Ü D A) [𝖊 G]
    (K : Æ G) (L : 𝖉 G)
    (a : L ≤ K.À)
    [Ö K.À L]
    (φ : D.ò K.À L)
    (n : ℕ)
    (x : D.è A L)
    (b : x ∈ v.ϙ K L a) :
    D.Ó K.À L a φ n x ∈
      v.ϙ K L a := by
  unfold Ë.Ó
  apply AddSubgroup.sum_mem
  intro i _
  exact v.Ű
    K L a (φ ^ i.1) x b
end Ü
namespace Ë
section
variable (D : Ë G)
def Ġ
    (K : Â D) (L : 𝖉 G)
    (b : L ≤ K.À)
    [Ö K.À L] :
    D.É K L b := by
  let a := D.Đ K L b
    (𝕮 (1 : ă))
  refine ⟨Classical.choose a, 1, Nat.one_pos, ?_⟩
  rw [pow_one, ← D.Ŕ]
  exact Classical.choose_spec a
@[simp]
lemma Ź
    (K : Â D) (L : 𝖉 G)
    (a : L ≤ K.À)
    [Ö K.À L] :
    D.Å
        (D.Ġ K L a) = 1 := by
  apply Ň
  calc
    (𝕮 (1 : ă)) ^
        D.Å
          (D.Ġ K L a) =
      D.ö K L a
        (D.Ġ K L a).1 :=
      (D.Û
        (D.Ġ K L a)).symm
    _ = 𝕮 (1 : ă) := by
      rw [← D.Ŕ]
      exact Classical.choose_spec
        (D.Đ K L a
          (𝕮 (1 : ă)))
    _ = (𝕮 (1 : ă)) ^ (1 : ℕ) := by simp
end
end Ë
section
open MulAction
lemma ő
    {Q : Type} [𝖘 Q] [𝖋 Q] [𝖊 Q]
    (q x c : Q) :
    c ∈ (Ú ({x} : Set Q)).1 ↔
      q * c * q⁻¹ ∈
        (Ú ({q * x * q⁻¹} : Set Q)).1 := by
  let a (g : Q) : Q →ₜ* Q :=
    ⟨(MulAut.conj g).toMonoidHom, IsTopologicalGroup.continuous_conj g⟩
  constructor
  · intro hc
    exact Ě
      (a q) x hc
  · intro hc
    have h := Ě
      (a q⁻¹) (q * x * q⁻¹) hc
    change q⁻¹ * (q * c * q⁻¹) * (q⁻¹)⁻¹ ∈
      (Ú
        ({q⁻¹ * (q * x * q⁻¹) * (q⁻¹)⁻¹} : Set Q)).1 at h
    simpa [𝖄] using h
end
namespace Ë
section
variable (D : Ë G)
@[simp]
lemma 𝓷
    (K : Â D) (L : 𝖉 G)
    (a : L ≤ K.À)
    [Ö K.À L]
    (σ₁ σ₂ : D.É K L a) :
    D.Å (σ₁ * σ₂) =
      D.Å σ₁ +
      D.Å σ₂ := by
  apply Ň
  calc
    (𝕮 (1 : ă)) ^
        D.Å (σ₁ * σ₂) =
      D.ö K L a (σ₁ * σ₂).1 :=
        (D.Û
          (σ₁ * σ₂)).symm
    _ = D.ö K L a σ₁.1 *
        D.ö K L a σ₂.1 := by
      rw [𝓩, 𝖆]
    _ = (𝕮 (1 : ă)) ^
            D.Å σ₁ *
        (𝕮 (1 : ă)) ^
            D.Å σ₂ := by
      rw [D.Û,
        D.Û]
    _ = (𝕮 (1 : ă)) ^
            (D.Å σ₁ +
              D.Å σ₂) := by
      rw [pow_add]
lemma δ
    (A : 𝖙 G) [𝖊 G]
    (K : Â D) (L : 𝖉 G)
    (e : L ≤ K.À)
    [Ö K.À L]
    (σ : D.É K L e)
    (a : Ã A
      (D.Ä σ)) :
    D.Ç K.À L e σ.1
        (Ê A (D.Ä σ)
          (D.Á L)
          (D.È σ) a) =
      Ê A (D.Ä σ)
        (D.Á L)
        (D.È σ) a := by
  let k := 𝖁 σ.1
  have hσk : σ.1 = 𝕺 k := (𝕼 σ.1).symm
  have hσClosure : σ.1 ∈
      (D.Ý σ).1 := by
    exact 𝔫 _
      (𝔴 (by simp))
  have b : k ∈ D.û σ := by
    change 𝕺 k ∈
      (D.Ý σ).1
    rw [← hσk]
    exact hσClosure
  rw [← D.ġ σ] at b
  obtain ⟨s, f⟩ := b
  rw [hσk]
  apply 𝖃
  change A.ρ k.1 a.1 = a.1
  let c : (D.Ä σ).1 :=
    ⟨s.1, ⟨s, f.1, rfl⟩⟩
  have d : c.1 = k.1 := f.2
  rw [← d]
  exact a.2 c
def â
    {K : Â D} {L : 𝖉 G} {a : L ≤ K.À}
    [Ö K.À L]
    (φ σ : D.É K L a) :
    D.ò K.À L :=
  φ.1 ^ D.Å σ * σ.1⁻¹
lemma œ
    (K : Â D) (L : 𝖉 G)
    (a : L ≤ K.À)
    [Ö K.À L]
    (φ σ : D.É K L a)
    (hφ : D.Å φ = 1) :
    D.â φ σ ∈
      (D.Ô K L a).1.ker := by
  change D.ö K L a
      (φ.1 ^ D.Å σ * σ.1⁻¹) = 1
  rw [𝖆, map_pow, 𝖇,
    D.Û σ,
    D.Û φ, hφ]
  simp
def Ø
    {K : Â D} {L : 𝖉 G} {a : L ≤ K.À}
    [Ö K.À L]
    (φ σ : D.É K L a) (m : ℕ) :
    D.É K L a := by
  let n := D.Å σ
  refine ⟨φ.1 ^ m * σ.1 * φ.1⁻¹ ^ m, n,
    D.ü σ, ?_⟩
  rw [𝖆, 𝖆, map_pow, map_pow, 𝖇,
    D.Û σ]
  simp [n, 𝖄]
@[simp]
lemma Ţ
    (K : Â D) (L : 𝖉 G)
    (a : L ≤ K.À)
    [Ö K.À L]
    (φ σ : D.É K L a) (m : ℕ) :
    (D.Ø φ σ m).1 =
      φ.1 ^ m * σ.1 * φ.1⁻¹ ^ m := by
  simp [Ø]
@[simp]
lemma 𝒯
    (K : Â D) (L : 𝖉 G)
    (a : L ≤ K.À)
    [Ö K.À L]
    (φ σ : D.É K L a) (m : ℕ) :
    D.Å
        (D.Ø φ σ m) =
      D.Å σ := by
  apply Ň
  calc
    (𝕮 (1 : ă)) ^
        D.Å
          (D.Ø φ σ m) =
      D.ö K L a
        (D.Ø φ σ m).1 :=
          (D.Û
            (D.Ø φ σ m)).symm
    _ = (𝕮 (1 : ă)) ^
          D.Å σ := by
      rw [Ţ, 𝖆, 𝖆, map_pow, map_pow,
        𝖇,
        D.Û σ]
      simp [𝖄]
end
lemma Ξ
    (D : Ë G) [𝖊 G]
    (K : Â D) (L : 𝖉 G)
    (r : L ≤ K.À)
    [Ö K.À L]
    (φ σ : D.É K L r) (m : ℕ) :
    let q := φ.1 ^ m
    let k := 𝖁 q
    Í
        (D.Ä σ) k.1⁻¹ =
      D.Ä
        (D.Ø φ σ m) := by
  let q := φ.1 ^ m
  let k := 𝖁 q
  let σ' := D.Ø φ σ m
  have j :
      (𝕺 k :
        D.ò K.À L) = q :=
    𝕼 q
  have hσ' : σ'.1 = q * σ.1 * q⁻¹ := by
    simp [σ', q, Ţ]
  ext x
  change x ∈ Í
      (D.Ä σ) k.1⁻¹ ↔
    x ∈ D.Ä σ'
  rw [ÿ]
  constructor
  · intro hx
    obtain ⟨t, a, d⟩ := hx
    let n : K.À.1 := ⟨x, by
      have g := t.2
      have b : t.1 = k.1⁻¹ * x * k.1 := by simpa using d
      have f : x = k.1 * t.1 * k.1⁻¹ := by
        calc
          x = k.1 * (k.1⁻¹ * x * k.1) * k.1⁻¹ := by
            simp [𝖄]
          _ = k.1 * t.1 * k.1⁻¹ := by rw [b]
      rw [f]
      exact K.À.1.mul_mem
        (K.À.1.mul_mem k.2 g) (K.À.1.inv_mem k.2)⟩
    have htClosure' : 𝕺 t ∈
        (Ú ({σ.1} : Set
          (D.ò K.À L))).1 := by
      simpa [Ë.Ý] using a
    have hxClosure' : q * 𝕺 t * q⁻¹ ∈
        (Ú ({σ'.1} : Set
          (D.ò K.À L))).1 := by
      rw [hσ']
      exact (ő
        q σ.1 (𝕺 t)).mp htClosure'
    have c : 𝕺 n ∈
        (D.Ý σ').1 := by
      have p : n = k * t * k⁻¹ := by
        apply 𝖃
        dsimp [n]
        have b : t.1 = k.1⁻¹ * x * k.1 := by simpa using d
        calc
          x = k.1 * (k.1⁻¹ * x * k.1) * k.1⁻¹ := by
            simp [𝖄]
          _ = k.1 * t.1 * k.1⁻¹ := by rw [b]
      rw [p]
      change (𝕺 k :
          D.ò K.À L) *
          𝕺 t * (𝕺 k)⁻¹ ∈ _
      rw [j]
      simpa [Ë.Ý] using hxClosure'
    exact ⟨n, c, rfl⟩
  · intro hx
    obtain ⟨t, a, d⟩ := hx
    let e : K.À.1 := ⟨k.1⁻¹ * x * k.1, by
      have g := t.2
      rw [← d]
      exact K.À.1.mul_mem
        (K.À.1.mul_mem (K.À.1.inv_mem k.2) g) k.2⟩
    have htClosure' : 𝕺 t ∈
        (Ú ({σ'.1} : Set
          (D.ò K.À L))).1 := by
      simpa [Ë.Ý] using a
    have hyClosure' : 𝕺 e ∈
        (Ú ({σ.1} : Set
          (D.ò K.À L))).1 := by
      apply (ő
        q σ.1 (𝕺 e)).mpr
      have o : k * e * k⁻¹ = t := by
        apply 𝖃
        dsimp [e]
        simpa [𝖄] using d.symm
      have i : q * 𝕺 e * q⁻¹ =
          (𝕺 t :
            D.ò K.À L) := by
        rw [← j]
        simpa using 𝖅
          (fun z : K.À.1 =>
            (𝕺 z :
              D.ò K.À L)) o
      rw [i, ← hσ']
      exact htClosure'
    exact ⟨e, by simpa [Ë.Ý] using hyClosure', by simp [e]⟩
section
variable (D : Ë G)
lemma 𝓑
    (K : Â D) (L : 𝖉 G)
    (a : L ≤ K.À)
    [Ö K.À L]
    (φ σ₁ σ₂ : D.É K L a) :
    D.â φ (σ₁ * σ₂) =
      D.â φ
          (D.Ø φ σ₂
            (D.Å σ₁)) *
        D.â φ σ₁ := by
  simp [â, 𝓷,
    Ţ, 𝒯,
    𝓩, pow_add, 𝖄]
  have b : φ.1 ^ D.Å σ₁ *
      φ.1 ^ D.Å σ₂ =
      φ.1 ^ D.Å σ₂ *
        φ.1 ^ D.Å σ₁ := by
    rw [← pow_add, ← pow_add, Nat.add_comm]
  calc
    φ.1 ^ D.Å σ₁ *
          (φ.1 ^ D.Å σ₂ *
            (σ₂.1⁻¹ * σ₁.1⁻¹)) =
        (φ.1 ^ D.Å σ₁ *
          φ.1 ^ D.Å σ₂) *
            (σ₂.1⁻¹ * σ₁.1⁻¹) := by rw [𝖄]
    _ = (φ.1 ^ D.Å σ₂ *
          φ.1 ^ D.Å σ₁) *
            (σ₂.1⁻¹ * σ₁.1⁻¹) := by rw [b]
    _ = φ.1 ^ D.Å σ₂ *
          (φ.1 ^ D.Å σ₁ *
            (σ₂.1⁻¹ * σ₁.1⁻¹)) := by rw [𝖄]
lemma ī
    (A : 𝖙 G) [𝖊 G]
    (K : Â D) (L : 𝖉 G)
    (d : L ≤ K.À)
    [Ö K.À L]
    (φ σ : D.É K L d)
    (a : Ã A
      (D.Ä σ)) :
    D.Ç K.À L d
        (D.â φ σ)
        (Ê A (D.Ä σ)
          (D.Á L)
          (D.È σ) a) =
      D.Ç K.À L d
        (φ.1 ^ D.Å σ)
        (Ê A (D.Ä σ)
          (D.Á L)
          (D.È σ) a) := by
  let c := Ê A
    (D.Ä σ)
    (D.Á L)
    (D.È σ) a
  let B := D.č A K.À L d
  have f : B.ρ σ.1 c = c := by
    exact D.δ A K L d σ a
  have e : B.ρ σ.1⁻¹ c = c := by
    have b : B.ρ (σ.1⁻¹ * σ.1) c = c := by
      rw [inv_mul_cancel, map_one]
      rfl
    rw [𝖆] at b
    change B.ρ σ.1⁻¹ (B.ρ σ.1 c) = c at b
    rw [f] at b
    exact b
  change B.ρ
      (φ.1 ^ D.Å σ * σ.1⁻¹) c =
    B.ρ (φ.1 ^ D.Å σ) c
  rw [𝖆]
  change B.ρ (φ.1 ^ D.Å σ) (B.ρ σ.1⁻¹ c) =
    B.ρ (φ.1 ^ D.Å σ) c
  rw [e]
end
lemma ŭ
    (D : Ë G) (A : 𝖙 G) (v : Ü D A)
    [𝖊 G] [𝖍 G] [𝖎 G]
    (K : Æ G) (L : 𝖉 G)
    (p : L ≤ K.À)
    [n : Ö K.À L]
    [o : ä K.À L]
    (φ σ : D.É
      (K.Ñ D) L p) (m : ℕ)
    (π : Ã A
      (D.Ä σ))
    (hπ :
      let d :=
        ⟨D.Ä σ,
          D.Ù K L p σ⟩
      v.ð d π) :
    let σ' := D.Ø φ σ m
    let S := D.Ä σ
    let S' := D.Ä σ'
    let e := D.ß σ
    let j := D.ß σ'
    letI : ä K.À S :=
      D.à σ
    letI : ä K.À S' :=
      D.à σ'
    let Sigma' : Æ G :=
      ⟨S', D.Ù K L p σ'⟩
    ∃ π' : Ã A S',
      v.ð Sigma' π' ∧
        Ð A K.À S' j π' =
          Ð A K.À S e π := by
  let X := K.Ñ D
  let t : Ö X.À L := by
    simpa [X, Æ.Ñ] using n
  let w : ä X.À L := by
    simpa [X, Æ.Ñ] using o
  let σ' := D.Ø φ σ m
  let S := D.Ä σ
  let S' := D.Ä σ'
  let e := D.ß σ
  let j := D.ß σ'
  let N :=
    D.à σ
  let H : ä K.À S' :=
    D.à σ'
  let i :=
    D.Ù K L p σ
  let g : ä (ã G) S' :=
    D.Ù K L p σ'
  let d : Æ G := ⟨S, i⟩
  let Sigma' : Æ G := ⟨S', g⟩
  let q := φ.1 ^ m
  let k := 𝖁 q
  let s := k.1⁻¹
  let C := Í S s
  let z := Í K.À s
  let J := Ŀ e s
  have γ : C = S' := by
    simpa [C, S, S', σ', q, k, s] using
      D.Ξ X L p φ σ m
  have β : z = K.À := by
    ext x
    change x ∈ Í K.À s ↔ x ∈ K.À
    rw [ÿ]
    constructor
    · intro hx
      change x ∈ K.À.1
      simpa [s, 𝖄] using K.À.1.mul_mem
        (K.À.1.mul_mem k.2 hx) (K.À.1.inv_mem k.2)
    · intro hx
      change s * x * s⁻¹ ∈ K.À.1
      simpa [s] using K.À.1.mul_mem
        (K.À.1.mul_mem (K.À.1.inv_mem k.2) hx) k.2
  let y : ä (ã G) C :=
    Finite.of_equiv
      (ñ (ã G) S)
      (by
        simpa [C, ã] using
          (Ĉ S s).symm)
  let b : Æ G := d.ξ s
  let πC : Ã A C :=
    ì A S s π
  let π' : Ã A S' :=
    ⟨πC.1, by rw [← γ]; exact πC.2⟩
  have hπC : v.ð b πC := by
    change v.ë d π = v.𝒳 at hπ
    change v.ë b πC = v.𝒳
    have F : v.ë b πC = v.ë d π := by
      simpa [C, b, d, πC] using
        v.𝓋 d s π
    exact F.trans hπ
  have hπ' : v.ð Sigma' π' := by
    change v.ë b πC = v.𝒳 at hπC
    change v.ë Sigma' π' = v.𝒳
    have c
        (Y O : Æ G)
        (h : Y.À = O.À)
        (ζ : Ã A Y.À)
        (ε : Ã A O.À)
        (α : ζ.1 = ε.1) :
        v.ë O ε = v.ë Y ζ := by
      cases Y with
      | mk Y hC₀ =>
          cases O with
          | mk O hS₀ =>
              dsimp only at h
              subst O
              congr 1
              exact 𝖃 α.symm
    have f : b.À = Sigma'.À := by
      change C = S'
      exact γ
    have ι :=
      c b Sigma' f πC π' rfl
    exact ι.trans hπC
  refine ⟨π', hπ', ?_⟩
  let I : ä z C :=
    ϟ K.À S e s
  have r := 𝓐 A K.À S e s π
  apply 𝖃
  have a
      (W R U Q : 𝖉 G)
      (θ : U.1 ≤ W.1)
      (η : Q.1 ≤ R.1)
      [ä W U]
      [ä R Q]
      (τ : W = R) (ν : U = Q)
      (δ : Ã A U)
      (Z : Ã A Q)
      (α : δ.1 = Z.1) :
      ((Ð A W U θ δ :
        Ã A W) : A.V) =
      ((Ð A R Q η Z :
        Ã A R) : A.V) := by
    subst R
    subst Q
    have ha' : δ = Z := 𝖃 α
    subst Z
    rfl
  have B :
      ((Ð A K.À S' j π' :
        Ã A K.À) : A.V) =
      ((Ð A z C J πC :
        Ã A z) : A.V) := by
    exact (a z K.À C S' J j
      β γ πC π' rfl).symm
  calc
    ((Ð A K.À S' j π' :
        Ã A K.À) : A.V) =
        ((Ð A z C J πC :
          Ã A z) : A.V) := B
    _ = ((ì A K.À s
        (Ð A K.À S e π) :
          Ã A z) : A.V) :=
      𝖅 𝖂 r
    _ = ((Ð A K.À S e π :
        Ã A K.À) : A.V) := by
      rw [Ŏ]
      have κ : s⁻¹ = k.1 := by simp [s]
      rw [κ]
      change A.ρ k.1 (Ð A K.À S e π).1 =
        (Ð A K.À S e π).1
      exact (Ð A K.À S e π).2 k
end Ë
def Ĳ
    {R : Type} [𝖘 R]
    (B : 𝖙 R) (τ₁ : R) (c a b : B.V) : Fin 3 → B.V :=
  ![b - a, c - a, a - B.ρ τ₁ a]
def Ī {R : Type} [𝖘 R]
    (τ₁ τ₄ : R) : Fin 3 → R :=
  ![τ₄, τ₁, τ₄]
namespace Ë
lemma Ř
    (D : Ë G)
    (K : Â D) (L : 𝖉 G)
    (a : L ≤ K.À)
    [Ö K.À L]
    (φ σ₁ σ₂ : D.É K L a)
    (hφ : D.Å φ = 1) :
    let σ₄ := D.Ø φ σ₂
      (D.Å σ₁)
    let τ₁ := D.â φ σ₁
    let τ₄ := D.â φ σ₄
    ∀ i : Fin 3,
      Ī τ₁ τ₄ i ∈
        (D.Ô K L a).1.ker := by
  dsimp only
  let σ₄ := D.Ø φ σ₂
    (D.Å σ₁)
  let τ₁ := D.â φ σ₁
  let τ₄ := D.â φ σ₄
  have hτ₁ := D.œ
    K L a φ σ₁ hφ
  have hτ₄ := D.œ
    K L a φ σ₄ hφ
  intro i
  fin_cases i
  · exact hτ₄
  · exact hτ₁
  · exact hτ₄
end Ë
lemma Ŗ
    {R : Type} [𝖘 R] (B : 𝖙 R)
    (τ₁ τ₄ : R) (d a c : B.V) :
    (B.ρ τ₄ c - c) + (B.ρ τ₁ d - d) +
        (a - B.ρ (τ₄ * τ₁) a) =
      ∑ i : Fin 3,
        (B.ρ (Ī τ₁ τ₄ i)
          (Ĳ B τ₁ d a c i) -
          Ĳ B τ₁ d a c i) := by
  have b : B.ρ (τ₄ * τ₁) a = B.ρ τ₄ (B.ρ τ₁ a) := by
    rw [𝖆]
    rfl
  rw [b]
  simp [Ī,
    Ĳ, Fin.sum_univ_succ, map_sub]
  abel
namespace Ë
lemma ĉ
    (D : Ë G) (A : 𝖙 G) (v : Ü D A)
    [𝖊 G] [𝖍 G] [𝖎 G]
    [𝖌 G]
    (K : Æ G) (L : 𝖉 G)
    (c : L ≤ K.À)
    [j : Ö K.À L]
    [k : ä K.À L]
    (σ τ : D.É
      (K.Ñ D) L c)
    (πσ : Ã A
      (D.Ä σ))
    (πτ : Ã A
      (D.Ä τ))
    (hπσ :
      let i :=
        ⟨D.Ä σ,
          D.Ù K L c σ⟩
      v.ð i πσ)
    (hπτ :
      let s :=
        ⟨D.Ä τ,
          D.Ù K L c τ⟩
      v.ð s πτ) :
    let E := D.Á L
    let pσ := Ê A
      (D.Ä σ) E
      (D.È σ) πσ
    let pτ := Ê A
      (D.Ä τ) E
      (D.È τ) πτ
    pσ - pτ ∈ v.ģ E K
      (D.å c) := by
  let o := K.Ñ D
  let m : Ö o.À L := by
    simpa [o, Æ.Ñ] using j
  let n : ä o.À L := by
    simpa [o, Æ.Ñ] using k
  let E := D.Á L
  let S := D.Ä σ
  let T := D.Ä τ
  let F :=
    D.ß σ
  let z :=
    D.ß τ
  let M := D.ŏ o L c σ
  let N := D.ŏ o L c τ
  let P := M.𝓧 N
  let r :=
    M.𝓖 N
  let q :=
    M.𝓏 N
  let e :=
    D.Ù K L c σ
  let d :=
    D.Ù K L c τ
  let i : Æ G := ⟨S, e⟩
  let s : Æ G := ⟨T, d⟩
  let t := P.Ļ
  let w := P.ó K
  let g :=
    Õ.Ķ P.î F r
  let f : ä T P.À :=
    Õ.Ķ P.î z q
  let y : Ò G :=
    { À := w
      á := i
      î := r
      ý := g }
  let x : Ò G :=
    { À := w
      á := s
      î := q
      ý := f }
  have b :
      y.Ĺ D := by
    change D.Ģ S ≤ P.À.1
    have H : D.Ģ S = D.Ģ L := by
      simpa [S] using
        D.ň o L c σ
    rw [H]
    exact P.𝒩
  have a :
      x.Ĺ D := by
    change D.Ģ T ≤ P.À.1
    have B : D.Ģ T = D.Ģ L := by
      simpa [T] using
        D.ň o L c τ
    rw [B]
    exact P.𝒩
  let πσP := Ê A S P.À r πσ
  let πτP := Ê A T P.À q πτ
  have hπσP : v.ð w πσP := by
    exact v.Ϛ y b πσ hπσ
  have hπτP : v.ð w πτP := by
    exact v.Ϛ x a πτ hπτ
  let I : v.ė w :=
    ⟨πσP - πτP,
      v.Ž w hπτP hπσP⟩
  rw [v.Δ]
  refine ⟨P, I, ?_⟩
  apply 𝖃
  rfl
lemma Ħ
    (D : Ë G) (A : 𝖙 G) (v : Ü D A)
    [𝖊 G] [𝖍 G] [𝖎 G]
    [𝖌 G]
    (K : Æ G) (L : 𝖉 G)
    (e : L ≤ K.À)
    [j : Ö K.À L]
    [m : ä K.À L]
    (σ : D.É (K.Ñ D) L e)
    (π : Ã A
      (D.Ä σ))
    (hπ :
      let g :=
        ⟨D.Ä σ,
          D.Ù K L e σ⟩
      v.ð g π)
    (q : D.ò K.À L) :
    let E := D.Á L
    let p := Ê A
      (D.Ä σ) E
      (D.È σ) π
    p - D.Ç K.À L e q p ∈
      v.ģ E K
        (D.å e) := by
  let w := K.Ñ D
  let o : Ö w.À L := by
    simpa [w, Æ.Ñ] using j
  let r : ä w.À L := by
    simpa [w, Æ.Ñ] using m
  let E := D.Á L
  let S := D.Ä σ
  let z :=
    D.ß σ
  let M := D.ŏ w L e σ
  let t :=
    D.ï K.À L e
  let P := M.ϒ
  let s :=
    M.Ϟ
  let d :=
    D.Ù K L e σ
  let g : Æ G := ⟨S, d⟩
  let i := P.Ļ
  let n := P.ó K
  let f :=
    Õ.Ķ P.î z s
  let a : Ö K.À P.À := by
    exact Õ.𝓯 M
  let x : Ò G :=
    { À := n
      á := g
      î := s
      ý := f }
  let F : Ò G :=
    { À := n
      á := K
      î := P.î
      ý := i }
  have c :
      x.Ĺ D := by
    change D.Ģ S ≤ P.À.1
    have B : D.Ģ S = D.Ģ L := by
      simpa [S] using
        D.ň w L e σ
    rw [B]
    exact P.𝒩
  let πP := Ê A S P.À s π
  have hπP : v.ð n πP := by
    exact v.Ϛ x c π hπ
  let k : K.À.1 := 𝖁 q
  let πqP := ô A K.À P.À P.î a k πP
  have hπqP : v.ð n πqP := by
    change v.ë n πP = v.𝒳 at hπP
    change v.ë n πqP = v.𝒳
    calc
      v.ë n πqP = v.ë n πP := by
        have b :=
          v.ŵ F a k πP
        change v.ë n
            (ô A K.À P.À P.î a k πP) =
          v.ë n πP at b
        exact b
      _ = v.𝒳 := hπP
  let H : v.ė n :=
    ⟨πP - πqP,
      v.Ž n hπqP hπP⟩
  rw [v.Δ]
  refine ⟨P, H, ?_⟩
  have y : (𝕺 k :
      D.ò K.À L) = q :=
    𝕼 q
  rw [← y, D.𝓘]
  apply 𝖃
  rfl
lemma ś
    (D : Ë G) (A : 𝖙 G) (v : Ü D A)
    [𝖊 G] [𝖍 G] [𝖎 G]
    [𝖌 G]
    (K : Æ G) (L : 𝖉 G)
    (a : L ≤ K.À)
    [e : Ö K.À L]
    [f : ä K.À L]
    (φ σ₁ σ₂ : D.É
      (K.Ñ D) L a)
    (π₁ : Ã A
      (D.Ä σ₁))
    (π₃ : Ã A
      (D.Ä
        (σ₁ * σ₂)))
    (π₄ : Ã A
      (D.Ä
        (D.Ø φ σ₂
          (D.Å σ₁))))
    (hπ₁ :
      let o :=
        ⟨D.Ä σ₁,
          D.Ù K L a σ₁⟩
      v.ð o π₁)
    (hπ₃ :
      let n :=
        ⟨D.Ä (σ₁ * σ₂),
          D.Ù K L a (σ₁ * σ₂)⟩
      v.ð n π₃)
    (hπ₄ :
      let σ₄ := D.Ø φ σ₂
        (D.Å σ₁)
      let m : Æ G :=
        ⟨D.Ä σ₄,
          D.Ù K L a σ₄⟩
      v.ð m π₄) :
    let b := K.Ñ D
    let σ₃ := σ₁ * σ₂
    let σ₄ := D.Ø φ σ₂
      (D.Å σ₁)
    let j := Ê A
      (D.Ä σ₁)
      (D.Á L)
      (D.È σ₁) π₁
    let c := Ê A
      (D.Ä σ₃)
      (D.Á L)
      (D.È σ₃) π₃
    let r := Ê A
      (D.Ä σ₄)
      (D.Á L)
      (D.È σ₄) π₄
    let u := D.Ó b.À L a φ.1
        (D.Å σ₄) r +
      D.Ó b.À L a φ.1
        (D.Å σ₁) j -
      D.Ó b.À L a φ.1
        (D.Å σ₃) c
    u ∈ v.ϙ K L a := by
  dsimp only
  let b := K.Ñ D
  let p : Ö b.À L := by
    simpa [b, Æ.Ñ] using e
  let q : ä b.À L := by
    simpa [b, Æ.Ñ] using f
  let σ₃ := σ₁ * σ₂
  let σ₄ := D.Ø φ σ₂
    (D.Å σ₁)
  let j := Ê A
    (D.Ä σ₁)
    (D.Á L)
    (D.È σ₁) π₁
  let c := Ê A
    (D.Ä σ₃)
    (D.Á L)
    (D.È σ₃) π₃
  let r := Ê A
    (D.Ä σ₄)
    (D.Á L)
    (D.È σ₄) π₄
  let t := D.Å σ₁
  let x := D.Å σ₃
  let g := D.Å σ₄
  let U := v.ϙ K L a
  have y : r - c ∈ U := by
    exact D.ĉ
      A v K L a σ₄ σ₃ π₄ π₃ hπ₄ hπ₃
  have z : j - c ∈ U := by
    exact D.ĉ
      A v K L a σ₁ σ₃ π₁ π₃ hπ₁ hπ₃
  have d : c - D.Ç b.À L a
      (φ.1 ^ g) c ∈ U := by
    exact D.Ħ
      A v K L a σ₃ π₃ hπ₃ (φ.1 ^ g)
  have i : j - D.Ç b.À L a
      (φ.1 ^ g) c ∈ U := by
    have F : j - D.Ç b.À L a
        (φ.1 ^ g) c = (j - c) +
          (c - D.Ç b.À L a
            (φ.1 ^ g) c) := by
      abel
    rw [F]
    exact U.add_mem z d
  have B : x = g + t := by
    simp [t, x, g, σ₃, σ₄, Nat.add_comm]
  let u := D.Ó b.À L a φ.1 g r +
    D.Ó b.À L a φ.1 t j -
    D.Ó b.À L a φ.1 x c
  have w : u =
      D.Ó b.À L a φ.1 g (r - c) +
      D.Ó b.À L a φ.1 t
        (j - D.Ç b.À L a
          (φ.1 ^ g) c) := by
    dsimp [u]
    rw [D.ŉ,
      D.ŉ, B,
      D.𝓶]
    abel
  have k :=
    v.ĩ
      K L a φ.1 g (r - c) y
  have s :=
    v.ĩ
      K L a φ.1 t _ i
  rw [show D.Ó b.À L a φ.1 g r +
      D.Ó b.À L a φ.1 t j -
      D.Ó b.À L a φ.1 x c = u from rfl,
    w]
  exact U.add_mem k s
lemma Ŭ
    (D : Ë G) (A : 𝖙 G) (v : Ü D A)
    [𝖊 G] [𝖍 G] [𝖎 G]
    [𝖌 G]
    (K : Æ G) (L : 𝖉 G)
    (a : L ≤ K.À)
    [c : Ö K.À L]
    [d : ä K.À L]
    (φ σ₁ σ₂ : D.É
      (K.Ñ D) L a)
    (π₁ : Ã A
      (D.Ä σ₁))
    (π₃ : Ã A
      (D.Ä
        (σ₁ * σ₂)))
    (π₄ : Ã A
      (D.Ä
        (D.Ø φ σ₂
          (D.Å σ₁))))
    (hπ₁ :
      let j : Æ G :=
        ⟨D.Ä σ₁,
          D.Ù K L a σ₁⟩
      v.ð j π₁)
    (hπ₃ :
      let g : Æ G :=
        ⟨D.Ä (σ₁ * σ₂),
          D.Ù K L a (σ₁ * σ₂)⟩
      v.ð g π₃)
    (hπ₄ :
      let σ₄ := D.Ø φ σ₂
        (D.Å σ₁)
      let f :=
        ⟨D.Ä σ₄,
          D.Ù K L a σ₄⟩
      v.ð f π₄) :
    let n := K.Ñ D
    let σ₃ := σ₁ * σ₂
    let σ₄ := D.Ø φ σ₂
      (D.Å σ₁)
    let p := Ê A
      (D.Ä σ₁)
      (D.Á L)
      (D.È σ₁) π₁
    let e := Ê A
      (D.Ä σ₃)
      (D.Á L)
      (D.È σ₃) π₃
    let o := Ê A
      (D.Ä σ₄)
      (D.Á L)
      (D.È σ₄) π₄
    let τ₁ := D.â φ σ₁
    ∀ i : Fin 3,
      (![o - e, p - e,
          e - D.Ç n.À L a τ₁ e] :
        Fin 3 → D.è A L) i ∈
        v.ϙ K L a := by
  dsimp only
  let n := K.Ñ D
  let k : Ö n.À L := by
    simpa [n, Æ.Ñ] using c
  let m : ä n.À L := by
    simpa [n, Æ.Ñ] using d
  let σ₃ := σ₁ * σ₂
  let σ₄ := D.Ø φ σ₂
    (D.Å σ₁)
  let p := Ê A
    (D.Ä σ₁)
    (D.Á L)
    (D.È σ₁) π₁
  let e := Ê A
    (D.Ä σ₃)
    (D.Á L)
    (D.È σ₃) π₃
  let o := Ê A
    (D.Ä σ₄)
    (D.Á L)
    (D.È σ₄) π₄
  let τ₁ := D.â φ σ₁
  have q := D.ĉ
    A v K L a σ₄ σ₃ π₄ π₃ hπ₄ hπ₃
  have r := D.ĉ
    A v K L a σ₁ σ₃ π₁ π₃ hπ₁ hπ₃
  have b :=
    D.Ħ
      A v K L a σ₃ π₃ hπ₃ τ₁
  intro i
  fin_cases i
  · change o - e ∈ _
    exact q
  · change p - e ∈ _
    exact r
  · change e - D.Ç n.À L a τ₁ e ∈ _
    exact b
section
variable (D : Ë G)
lemma 𝒸 (A : 𝖙 G)
    [𝖊 G]
    (K : Â D) (L : 𝖉 G)
    (a : L ≤ K.À)
    [Ö K.À L]
    (φ σ₁ σ₂ : D.É K L a)
    (π₁ : Ã A
      (D.Ä σ₁))
    (π₃ : Ã A
      (D.Ä (σ₁ * σ₂)))
    (π₄ : Ã A
      (D.Ä
        (D.Ø φ σ₂
          (D.Å σ₁)))) :
    let σ₃ := σ₁ * σ₂
    let σ₄ := D.Ø φ σ₂
      (D.Å σ₁)
    let d := Ê A
      (D.Ä σ₁)
      (D.Á L)
      (D.È σ₁) π₁
    let c := Ê A
      (D.Ä σ₃)
      (D.Á L)
      (D.È σ₃) π₃
    let b := Ê A
      (D.Ä σ₄)
      (D.Á L)
      (D.È σ₄) π₄
    let τ₁ := D.â φ σ₁
    let τ₄ := D.â φ σ₄
    let u := D.Ó K.À L a φ.1
        (D.Å σ₄) b +
      D.Ó K.À L a φ.1
        (D.Å σ₁) d -
      D.Ó K.À L a φ.1
        (D.Å σ₃) c
    D.Ç K.À L a φ.1 u - u =
      (D.Ç K.À L a τ₄ b - b) +
      (D.Ç K.À L a τ₁ d - d) +
      (c - D.Ç K.À L a (τ₄ * τ₁) c) := by
  let σ₃ := σ₁ * σ₂
  let σ₄ := D.Ø φ σ₂
    (D.Å σ₁)
  let d := Ê A
    (D.Ä σ₁)
    (D.Á L)
    (D.È σ₁) π₁
  let c := Ê A
    (D.Ä σ₃)
    (D.Á L)
    (D.È σ₃) π₃
  let b := Ê A
    (D.Ä σ₄)
    (D.Á L)
    (D.È σ₄) π₄
  let g := D.Ó K.À L a φ.1
    (D.Å σ₁) d
  let f := D.Ó K.À L a φ.1
    (D.Å σ₃) c
  let e := D.Ó K.À L a φ.1
    (D.Å σ₄) b
  let τ₁ := D.â φ σ₁
  let τ₃ := D.â φ σ₃
  let τ₄ := D.â φ σ₄
  have m :
      D.Ç K.À L a τ₁ d =
        D.Ç K.À L a
          (φ.1 ^ D.Å σ₁) d := by
    exact D.ī
      A K L a φ σ₁ π₁
  have k :
      D.Ç K.À L a τ₃ c =
        D.Ç K.À L a
          (φ.1 ^ D.Å σ₃) c := by
    exact D.ī
      A K L a φ σ₃ π₃
  have j :
      D.Ç K.À L a τ₄ b =
        D.Ç K.À L a
          (φ.1 ^ D.Å σ₄) b := by
    exact D.ī
      A K L a φ σ₄ π₄
  have hτ : τ₃ = τ₄ * τ₁ := by
    exact D.𝓑 K L a φ σ₁ σ₂
  change
    D.Ç K.À L a φ.1
          (e + g - f) - (e + g - f) =
      (D.Ç K.À L a τ₄ b - b) +
        (D.Ç K.À L a τ₁ d - d) +
        (c -
          D.Ç K.À L a (τ₄ * τ₁) c)
  have i :
      D.Ç K.À L a φ.1 (e + g - f) =
        D.Ç K.À L a φ.1 e +
          D.Ç K.À L a φ.1 g -
          D.Ç K.À L a φ.1 f := by
    change
      D.ą A K.À L a φ.1
          (e + g - f) =
        D.ą A K.À L a φ.1 e +
          D.ą A K.À L a φ.1 g -
          D.ą A K.À L a φ.1 f
    rw [map_sub, 𝖈]
  rw [i]
  calc
    _ =
        (D.Ç K.À L a φ.1 e - e) +
          (D.Ç K.À L a φ.1 g - g) -
          (D.Ç K.À L a φ.1 f - f) := by
      abel
    _ =
        (D.Ç K.À L a
            (φ.1 ^ D.Å σ₄) b - b) +
          (D.Ç K.À L a
            (φ.1 ^ D.Å σ₁) d - d) -
          (D.Ç K.À L a
            (φ.1 ^ D.Å σ₃) c - c) := by
      dsimp [g, f, e]
      rw [D.š,
        D.š,
        D.š]
    _ =
        (D.Ç K.À L a τ₄ b - b) +
          (D.Ç K.À L a τ₁ d - d) +
          (c -
            D.Ç K.À L a (τ₄ * τ₁) c) := by
      rw [← j, ← m, ← k, hτ]
      abel
end
lemma η
    (D : Ë G) (A : 𝖙 G)
    [𝖊 G] [𝖍 G] [𝖎 G]
    [𝖌 G]
    (K : Â D) (L : 𝖉 G)
    (a : L ≤ K.À)
    [Ö K.À L]
    [ä K.À L]
    (φ σ₁ σ₂ : D.É K L a)
    (hφ : D.Å φ = 1)
    (π₁ : Ã A
      (D.Ä σ₁))
    (π₃ : Ã A
      (D.Ä (σ₁ * σ₂)))
    (π₄ : Ã A
      (D.Ä
        (D.Ø φ σ₂
          (D.Å σ₁)))) :
    let σ₃ := σ₁ * σ₂
    let σ₄ := D.Ø φ σ₂
      (D.Å σ₁)
    let i := D.Ä σ₁
    let g := D.Ä σ₃
    let f := D.Ä σ₄
    let d := D.ß σ₁
    let c := D.ß σ₃
    let b := D.ß σ₄
    let p := Ê A i (D.Á L)
      (D.È σ₁) π₁
    let o := Ê A g (D.Á L)
      (D.È σ₃) π₃
    let n := Ê A f (D.Á L)
      (D.È σ₄) π₄
    let u := D.Ó K.À L a φ.1
        (D.Å σ₄) n +
      D.Ó K.À L a φ.1
        (D.Å σ₁) p -
      D.Ó K.À L a φ.1
        (D.Å σ₃) o
    letI : ä K.À i :=
      D.à σ₁
    letI : ä K.À g :=
      D.à σ₃
    letI : ä K.À f :=
      D.à σ₄
    letI : D.𝔅 K.À L :=
      D.ø K.À L a
    ((Ð A (D.Á K.À)
      (D.Á L) (D.Ì a) u :
        D.è A K.À) : A.V) =
      ((Ð A K.À f b π₄ +
        Ð A K.À i d π₁ -
        Ð A K.À g c π₃ :
          Ã A K.À) : A.V) := by
  let σ₃ := σ₁ * σ₂
  let σ₄ := D.Ø φ σ₂
    (D.Å σ₁)
  let i := D.Ä σ₁
  let g := D.Ä σ₃
  let f := D.Ä σ₄
  let d := D.ß σ₁
  let c := D.ß σ₃
  let b := D.ß σ₄
  let p := Ê A i (D.Á L)
    (D.È σ₁) π₁
  let o := Ê A g (D.Á L)
    (D.È σ₃) π₃
  let n := Ê A f (D.Á L)
    (D.È σ₄) π₄
  let m := D.Ó K.À L a φ.1
    (D.Å σ₁) p
  let k := D.Ó K.À L a φ.1
    (D.Å σ₃) o
  let j := D.Ó K.À L a φ.1
    (D.Å σ₄) n
  let u := j + m - k
  let hS₁Ļ :=
    D.à σ₁
  let hS₃Ļ :=
    D.à σ₃
  let hS₄Ļ :=
    D.à σ₄
  let e :=
    D.ø K.À L a
  have s := (D.Ι A K L a φ σ₁ hφ π₁).1
  have r := (D.Ι A K L a φ σ₃ hφ π₃).1
  have q := (D.Ι A K L a φ σ₄ hφ π₄).1
  let N := Ð A (D.Á K.À)
    (D.Á L) (D.Ì a)
  change ((N (j + m - k) :
      D.è A K.À) : A.V) = _
  rw [map_sub, 𝖈]
  change (N j).1 + (N m).1 - (N k).1 = _
  rw [← q, ← s, ← r]
  rfl
lemma 𝓰
    (D : Ë G) (A : 𝖙 G) (v : Ü D A)
    [𝖊 G] [𝖍 G] [𝖎 G] [𝖌 G]
    (K : Æ G) (L : 𝖉 G) (a : L ≤ K.À)
    [Ö K.À L] [ä K.À L]
    (σ₁ σ₂ : D.É (K.Ñ D) L a) :
    let c := K.Ñ D
    let S (s : D.É c L a) := D.Ä s
    let F (s : D.É c L a) : Æ G :=
      ⟨S s, D.Ù K L a s⟩
    let X := D.Á L
    let Y := D.Á K.À
    let H := D.å a
    letI := D.ø K.À L a
    let d (s : D.É c L a) (b : Ã A (S s)) :=
      letI : ä K.À (S s) := D.à s
      Ð A K.À (S s) (D.ß s) b
    ∀ (π₁ : Ã A (S σ₁)) (π₂ : Ã A (S σ₂))
      (π₃ : Ã A (S (σ₁ * σ₂))),
      v.ð (F σ₁) π₁ → v.ð (F σ₂) π₂ → v.ð (F (σ₁ * σ₂)) π₃ →
      ∃ (φ : D.É c L a) (τ : Fin 3 → (D.Ô c L a).1.ker)
        (u : v.ģ X K H) (w : Fin 3 → v.ģ X K H),
        D.Å φ = 1 ∧
        D.Ç K.À L a φ.1 u.1 - u.1 =
          ∑ i, (D.Ç K.À L a (τ i).1 (w i).1 - (w i).1) ∧
        (Ð A Y X (D.Ì a) u.1).1 =
          (d σ₁ π₁ + d σ₂ π₂ - d (σ₁ * σ₂) π₃).1 := by
  dsimp only
  intro π₁ π₂ π₃ hπ₁ hπ₂ hπ₃
  let c := K.Ñ D
  let φ := D.Ġ c L a
  have hφ := D.Ź c L a
  let m := D.Å σ₁
  let σ₄ := D.Ø φ σ₂ m
  obtain ⟨π₄, hπ₄, f⟩ := D.ŭ A v K L a φ σ₂ m π₂ hπ₂
  let E := D.Á L
  let k := Ê A _ E (D.È σ₁) π₁
  let j := Ê A _ E (D.È (σ₁ * σ₂)) π₃
  let g := Ê A _ E (D.È σ₄) π₄
  let τ₁ := D.â φ σ₁
  let τ₄ := D.â φ σ₄
  let e := D.Ŭ A v K L a φ σ₁ σ₂ π₁ π₃ π₄ hπ₁ hπ₃ hπ₄
  let n := D.ś A v K L a φ σ₁ σ₂ π₁ π₃ π₄ hπ₁ hπ₃ hπ₄
  let o := D.Ř c L a φ σ₁ σ₂ hφ
  refine ⟨φ, fun i => ⟨_, o i⟩, ⟨_, n⟩, fun i => ⟨_, e i⟩, hφ, ?_, ?_⟩
  · exact (D.𝒸 A c L a φ σ₁ σ₂ π₁ π₃ π₄).trans
      (Ŗ
        (D.č A c.À L a) τ₁ τ₄ k j g)
  · refine (D.η A c L a φ σ₁ σ₂ hφ π₁ π₃ π₄).trans ?_
    exact 𝖅 𝖂 (by change _ + _ - _ = _ + _ - _; rw [f, add_comm])
end Ë
section
section
theorem OMA_TUNNELL_P3.sol :
  ∀ (G : ProfiniteGrp.{0}) (A : Rep.{0} ℤ G),
  let S := ClosedSubgroup G
  let U := fun H : S => H.toSubgroup
  let T : S := ⟨⊤,isClosed_univ⟩
  let M := fun H J : S => (U J).subgroupOf (U H)
  letI : Module ℤ A.V := A.hV2
  let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let tr := fun (H J : S) (b : A.V) => ∑ᶠ q : U H ⧸ M H J, A.ρ q.out.val b
  let Z := (Int.castRingHom (∀ n : ℕ+, ZMod (n : ℕ))).range.topologicalClosure
  ∀ (d : G →* Multiplicative Z) (v : B T →+ Z), let e := fun H : S => ((U H).map d).index
  Continuous d → Function.Surjective d → (∀ m : ℤ, (m : Z) ∈ v.range) →
  (∀ (n : ℕ+) (x : B T), (v x).val n = 0 → ∃ y : B T, (n : ℕ) • v y = v x) →
  (∀ (H : S) [(U H).FiniteIndex] (z : Z),
    (∃ (a : B T) (b : B H), tr T H b.val = a.val ∧ v a = z) ↔ ∃ a, e H • v a = z) →
  ∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)],
  let _Q := U H ⧸ M H J
  let l := QuotientGroup.mk' (M H J ⊓ (d.comp (U H).subtype).ker)
  let R (t : U H) (x : A.V) := ∃ (n : ℕ+) (F : S) (b : B F) (a : B T),
    (d t.val).toAdd = e H • ((n : ℕ) : Z) ∧
    U F = (((Subgroup.zpowers (l t)).topologicalClosure.comap l).map (U H).subtype) ∧
    tr T F b.val = a.val ∧ v a = (e F : Z) ∧ tr H F b.val = x
  ∀ I L : S, U I = U H ⊓ d.ker → U L = U J ⊓ d.ker →
  let unit (x : A.V) := ∃ F : S, L ≤ F ∧ F ≤ H ∧ (U F).FiniteIndex ∧
    ∃ (w : B F) (a : B T), w.val = x ∧ tr T F x = a.val ∧ v a = 0
  ∀ (s t : U H) (a b c : A.V), R s a → R t b → R (s*t) c →
  ∃ (f : U H) (g : Fin 3 → U H) (x : A.V) (y : Fin 3 → A.V), (d f.val).toAdd = (e H : Z) ∧
    (∀ i, d (g i).val = 1) ∧ unit x ∧ (∀ i, unit (y i)) ∧
    A.ρ f.val x - x = ∑ i, (A.ρ (g i).val (y i) - y i) ∧ tr I L x = a+b-c := by
  intro G A S U T M B tr Z d v e hd ds vi _ vr H J fi O δ fin _Q l R I L hI hL ι s t a b c ω ψ hc
  let D : Ë G := ⟨⟨d, hd⟩, ds⟩
  have m : ∀ (P Q : S) (h : Q ≤ P) [𝖖 (U P ⧸ M P Q)] (x : B Q),
      tr P Q x.1 = (Ð A P Q h x).1 := fun P Q h _ x => by
    let _ : Fintype (U P ⧸ M P Q) := 𝕻 _
    rw [show tr P Q x.1 = ∑ᶠ q : U P ⧸ M P Q, A.ρ q.out.1 x.1 from rfl, finsum_eq_sum_of_fintype]
    exact 𝕽 rfl fun q _ => 𝖅 (Ï A P Q h x) (𝕼 q)
  have ν : ∀ K : Æ G, (U K.À).FiniteIndex := fun K => by
    have := K.Ļ
    exact ⟨by rw [← 𝔯]; exact 𝔪 (H := ď (ã G) K.À)⟩
  let χ : ∀ (K : S) [(U K).FiniteIndex], Æ G := fun K _ =>
    ⟨K, 𝔱 (by change (U K).relIndex ⊤ ≠ 0; rw [𝔯]; exact Subgroup.FiniteIndex.index_ne_zero)⟩
  have k : ∀ K : Æ G, e K.À = (K.Î D : ℕ) := fun K => by
    rw [show e K.À = ((U K.À).map d).index from rfl, ← D.Ś]
    exact D.𝓎 (K.Ñ D)
  let V : Ü D A := ⟨v, vi, fun K => by
    have := ν K; have := K.Ļ; ext z; constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := (vr K.À _).mp ⟨į A K.À x, x, m T K.À _ x, rfl⟩
      exact ⟨v y, ⟨y, rfl⟩, by rw [← k K]; exact hy⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      obtain ⟨x, w, π, κ⟩ := (vr K.À _).mpr ⟨y, by rw [k K]⟩
      exact ⟨w, (𝖅 v (𝖃 ((m T K.À _ w).symm.trans π))).trans κ⟩⟩
  let K := χ H; let η := K.Ñ D
  have : Ö H J := δ; have : ä H J := @Finite.of_fintype _ fin
  let X := D.Á J; let Y := D.Á H
  have : I = Y := 𝔩 hI
  have : L = X := 𝔩 hL
  subst I L
  have j : ∀ (u : U H) (n : ℕ), (d u.1).toAdd = e H • (n : Z) ↔ (D.ā η u).toAdd = (n : Z) := fun u n => by
    change (D.é u.1).toAdd = e K.À • (n : Z) ↔ _
    rw [k K, ← D.ĥ η u]
    exact (ć η.Î.2).eq_iff
  have ε : ∀ (F : Æ G) (x : B F.À),
      v (į A F.À x) = (e F.À : Z) ↔ V.ð F x := fun F x => by
    rw [k F]; have h := V.Ċ F x; constructor
    · intro h1
      apply 𝖃; apply ć (F.Î D).2
      change (F.Î D : ℕ) • V.ř F x = (F.Î D : ℕ) • (1 : ă)
      simpa using h.trans h1
    · intro h1; have υ : V.ř F x = 1 := 𝖅 𝖂 h1
      change V.đ F x = _; rw [← h, υ, nsmul_one]
  have N : ∀ (u : U H) (x : A.V), R u x →
      ∃ (σ : D.É η J O) (b : B (D.Ä σ)),
        σ.1 = 𝕺 u ∧
        V.ð ⟨D.Ä σ, D.Ù K J O σ⟩ b ∧
        have := D.à σ
        (Ð A H (D.Ä σ) (D.ß σ) b).1 = x := by
    rintro u x ⟨n, F, b, a, deg, shp, ω, ψ, κ⟩
    let σ : D.É η J O := ⟨𝕺 u, n, n.2, Multiplicative.toAdd.injective (by simpa using (j u n).mp deg)⟩
    have : F = D.Ä σ := 𝔩 (by
      change U F = _; rw [shp]; change ((Subgroup.zpowers (l u)).topologicalClosure.comap l).map _ =
        ((Subgroup.closure (Set.range (fun _ : Unit => σ.1))).topologicalClosure.comap l).map _
      rw [Set.range_const, ← 𝔰]; rfl)
    subst F
    let F' : Æ G := ⟨D.Ä σ, D.Ù K J O σ⟩
    have := F'.Ļ; have := D.à σ
    have eq : į A F'.À b = a := 𝖃 ((m T F'.À _ b).symm.trans ω)
    exact ⟨σ, b, rfl, (ε F' b).mp (eq.symm ▸ ψ), (m H F'.À _ b).symm.trans κ⟩
  obtain ⟨α, p, hα, hp, rfl⟩ := N s a ω
  obtain ⟨β, q, hβ, hq, rfl⟩ := N t b ψ
  obtain ⟨γ, r, hγ, hr, rfl⟩ := N (s * t) c hc
  have : γ = α * β := 𝖃 (by change γ.1 = α.1 * β.1; rw [hγ, hα, hβ]; rfl)
  subst γ
  obtain ⟨φ, τ, u, w, ξ, eq, κ⟩ := D.𝓰 A V K J O α β p q r hp hq hr
  let f := φ.1.out; have eφ : l f = φ.1 := 𝕼 _
  let g (i : Fin 3) := (τ i).1.out; have eτ (i : Fin 3) : l (g i) = (τ i).1 := 𝕼 _
  have : 𝖖 (U Y ⧸ M Y X) := D.ø H J O
  have o : ∀ z : V.ģ X K (D.å O), ι z.1.1 := by
    rintro ⟨b, θ, W, π⟩
    let F := θ.ó K; have : ä (ã G) θ.À := F.Ļ
    have ζ : W.1.1 = b.1 := 𝖅 𝖂 π
    refine ⟨θ.À, θ.𝒩, θ.î, ν F, W.1, į A θ.À W.1, ζ, ζ ▸ m (ã G) θ.À _ W.1, ?_⟩
    have υ : V.ř F W.1 = 0 := 𝖅 𝖂 ((V.ŝ F W.1).mp W.2)
    change V.đ F W.1 = 0
    rw [← V.Ċ F W.1, υ, nsmul_zero]
  refine ⟨f, g, u.1.1, fun i => (w i).1.1, ?_, ?_, o u, fun i => o (w i), ?_, (m Y X _ u.1).trans κ⟩
  · have h := D.Û φ
    rw [ξ, pow_one, ← eφ] at h
    simpa [Nat.cast_one, nsmul_eq_mul, mul_one] using (j f 1).mpr (by rw [show D.ā η f = 𝕮 (1 : Z) from h]; simp)
  · intro i
    have h : D.ā η (g i) = 1 := by have h' : D.ö η J O (τ i).1 = 1 := (τ i).2; rwa [← eτ i] at h'
    exact Multiplicative.toAdd.injective (by simpa using (j (g i) 0).mpr (by rw [h]; simp))
  · have af : (D.Ç K.À J O (l f) u.1).1 = A.ρ f.1 u.1.1 := rfl
    have ag (i : Fin 3) : (D.Ç K.À J O (l (g i)) (w i).1).1 = A.ρ (g i).1 (w i).1.1 := rfl
    simpa [← eφ, ← eτ, AddSubgroup.coe_sub, AddSubmonoidClass.coe_finsetSum, af, ag] using 𝖅 𝖂 eq
end
end

theorem CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_case2Proof : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 :=
  OMA_TUNNELL_P3.sol


open CategoryTheory

namespace OMA_TUNNELL_P2

section Impl

open Subgroup QuotientGroup Finset

abbrev ZH := (Int.castRingHom (∀ n : ℕ+, ZMod (n : ℕ))).range.topologicalClosure
abbrev CS (G : ProfiniteGrp.{0}) := ClosedSubgroup G

lemma zc (z : ZH) {k n : ℕ+} (h : (k : ℕ) ∣ n) : ZMod.castHom h (ZMod k) (z.1 n) = z.1 k :=
  ((isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply n))
    (continuous_apply k)).closure_subset_iff.mpr (by
      rintro _ ⟨a, rfl⟩; exact map_intCast _ a)) z.2

lemma za (z : ZH) (N : ℕ+) : ∃ a : ℤ, (a : ZMod (N : ℕ)) = z.1 N := by
  have hopen : IsOpen ((fun x : ∀ n : ℕ+, ZMod (n : ℕ) => x N) ⁻¹' {z.1 N}) :=
    (isOpen_discrete _).preimage (continuous_apply N)
  obtain ⟨_, hy, ⟨a, rfl⟩⟩ := mem_closure_iff.mp z.2 _ hopen rfl
  exact ⟨a, hy⟩

lemma zm (m : ℕ+) (z : ZH) : z.1 m = 0 ↔ ∃ w : ZH, (m : ℕ) • w = z := by
  constructor
  · intro hz
    have : CompactSpace ZH := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
    have hc : IsCompact (Set.range fun w : ZH => (m : ℕ) • w) := isCompact_range (continuous_id.nsmul m)
    suffices z ∈ closure (Set.range fun w : ZH => (m : ℕ) • w) by rwa [hc.isClosed.closure_eq] at this
    rw [mem_closure_iff_nhds]
    intro U hU
    rw [nhds_induced, Filter.mem_comap] at hU
    rcases hU with ⟨V, hV, hVU⟩
    rw [nhds_pi, Filter.mem_pi'] at hV
    rcases hV with ⟨I, t, ht, htV⟩
    let N : ℕ+ := m * ∏ k ∈ I, k
    obtain ⟨a, ha⟩ := za z N
    have hma : (a : ZMod m) = 0 := by
      have h := zc z (k := m) (n := N) (by simp [N])
      rw [← ha, map_intCast] at h; exact h.trans hz
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd a m).mp hma with ⟨b, hb⟩
    refine ⟨(m : ℕ) • (b : ZH), hVU (htV fun k hk => ?_), ⟨b, rfl⟩⟩
    have hprod : ((∏ x ∈ I, x : ℕ+) : ℕ) = ∏ x ∈ I, (x : ℕ) := map_prod PNat.coeMonoidHom _ _
    have hkN : (k : ℕ) ∣ (N : ℕ) := by
      have h1 : (k : ℕ) ∣ ∏ x ∈ I, (x : ℕ) := dvd_prod_of_mem (fun x : ℕ+ => (x : ℕ)) hk
      rw [← hprod] at h1; exact dvd_trans h1 (dvd_mul_left _ _)
    have heq : (((m : ℕ) • (b : ZH) : ZH).1 k) = z.1 k := by
      have h := zc z hkN
      rw [← ha, map_intCast] at h
      rw [nsmul_eq_mul, Subring.coe_mul, Pi.mul_apply, SubringClass.coe_natCast,
        SubringClass.coe_intCast, Pi.natCast_apply, Pi.intCast_apply, ← h, hb]
      push_cast; rfl
    exact heq ▸ mem_of_mem_nhds (ht k)
  · rintro ⟨w, rfl⟩; simp [nsmul_eq_mul]

lemma zdvd {a : ℤ} {n k : ℕ+} (h : ((a * (k : ℤ) : ℤ) : ZMod ((n * k : ℕ+) : ℕ)) = 0) : (n : ℤ) ∣ a := by
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h with ⟨c, hc⟩
  refine ⟨c, mul_right_cancel₀ (show ((k : ℕ) : ℤ) ≠ 0 by exact_mod_cast k.ne_zero) ?_⟩
  have hnk : ((n * k : ℕ+) : ℤ) = (n : ℤ) * (k : ℤ) := by simp
  rw [hnk] at hc; linarith

lemma zi (m : ℕ+) : Function.Injective fun w : ZH => (m : ℕ) • w := by
  suffices ∀ w : ZH, (m : ℕ) • w = 0 → w = 0 from
    fun a b h => sub_eq_zero.mp (this (a - b) (by rw [smul_sub, sub_eq_zero]; exact h))
  intro w hw
  ext k
  obtain ⟨a, ha⟩ := za w (k * m)
  have h0 : ((m : ℕ) • w).1 (k * m) = 0 := by rw [hw]; rfl
  rw [nsmul_eq_mul, Subring.coe_mul, Pi.mul_apply, SubringClass.coe_natCast, Pi.natCast_apply, ← ha] at h0
  have hka : (k : ℤ) ∣ a := zdvd (n := k) (k := m) (by
    rw [mul_comm a, Int.cast_mul, Int.cast_natCast]; exact h0)
  have h1 := zc w (k := k) (n := k * m) (by simp)
  rw [← ha, map_intCast, (ZMod.intCast_zmod_eq_zero_iff_dvd a k).mpr hka] at h1
  exact h1.symm

lemma zdecomp (n : ℕ+) (w : ZH) : ∃ (k : Fin (n : ℕ)) (u : ZH), w = (k.1 : ZH) + (n : ℕ) • u := by
  have : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let k : Fin (n : ℕ) := ⟨(w.1 n).val, ZMod.val_lt _⟩
  obtain ⟨u, hu⟩ := (zm n (w - (k.1 : ZH))).mp (by
    change w.1 n - ((k.1 : ℕ) : ZMod (n : ℕ)) = 0; rw [ZMod.natCast_zmod_val, sub_self])
  exact ⟨k, u, by rw [hu]; abel⟩

def zM (m : ℕ+) : ZH →+ ZMod (m : ℕ) where
  toFun z := z.1 m
  map_zero' := rfl
  map_add' _ _ := rfl

lemma zMs (m : ℕ+) : Function.Surjective (zM m) := fun r =>
  ⟨(r.val : ZH), by change ((r.val : ℕ) : ZMod (m : ℕ)) = r; exact ZMod.natCast_zmod_val r⟩

lemma zK (K : Subgroup (Multiplicative ZH)) [K.FiniteIndex] :
    ∃ m : ℕ+, (m : ℕ) = K.index ∧ ∀ z : ZH, Multiplicative.ofAdd z ∈ K ↔ z.1 m = 0 := by
  have : Finite (Multiplicative ZH ⧸ K) := finite_quotient_of_finiteIndex
  let KA : AddSubgroup ZH :=
    { carrier := Multiplicative.ofAdd ⁻¹' (K : Set (Multiplicative ZH))
      zero_mem' := K.one_mem, add_mem' := K.mul_mem, neg_mem' := K.inv_mem }
  let e : ZH ⧸ KA ≃ Multiplicative ZH ⧸ K :=
    { toFun := Quotient.lift (fun z : ZH => QuotientGroup.mk (s := K) (Multiplicative.ofAdd z))
        fun _ _ h => QuotientGroup.eq.mpr (by have : _ ∈ KA := QuotientAddGroup.leftRel_apply.mp h; exact this)
      invFun := Quotient.lift (fun z : Multiplicative ZH => QuotientAddGroup.mk (s := KA) z.toAdd)
        fun _ _ h => QuotientAddGroup.eq.mpr (by have : _ ∈ K := QuotientGroup.leftRel_apply.mp h; exact this)
      left_inv := fun q => Quotient.inductionOn' q fun _ => rfl
      right_inv := fun q => Quotient.inductionOn' q fun _ => rfl }
  have : Finite (ZH ⧸ KA) := Finite.of_equiv _ e.symm
  have : KA.FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
  have hm : 0 < KA.index := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  let m : ℕ+ := ⟨KA.index, hm⟩
  have hle : (zM m).ker ≤ KA := fun z hz => by
    obtain ⟨w, rfl⟩ := (zm m z).mp hz
    have := Fintype.ofFinite (ZH ⧸ KA)
    have hdiv := addOrderOf_dvd_card (x := (w : ZH ⧸ KA))
    rw [← Nat.card_eq_fintype_card, ← AddSubgroup.index_eq_card] at hdiv
    have hq : (m : ℕ) • (w : ZH ⧸ KA) = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp hdiv
    exact (QuotientAddGroup.eq_zero_iff _).mp (by simpa using hq)
  have hind : (zM m).ker.index = KA.index := by
    rw [AddSubgroup.index_eq_card, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective (zM m) (zMs m)).toEquiv,
      Nat.card_eq_fintype_card, ZMod.card]; rfl
  have hKA : KA = (zM m).ker := le_antisymm
    (AddSubgroup.relIndex_eq_one.mp (Nat.eq_of_mul_eq_mul_right hm (by simpa [hind] using AddSubgroup.relIndex_mul_index hle))) hle
  exact ⟨m, by rw [show (m : ℕ) = KA.index from rfl, AddSubgroup.index_eq_card, index_eq_card, Nat.card_congr e],
    fun z => by change z ∈ KA ↔ z ∈ (zM m).ker; rw [hKA]⟩

section TatePoly

lemma tate0 {R Q : Type 0} [CommRing R] [Group Q] [Fintype Q] (P : Rep R Q) :
    ∃ (I : AddSubgroup P.V) (_ : ∀ x, x ∈ I ↔ ∀ q, P.ρ q x = x)
      (N : AddSubgroup I) (_ : ∀ y, y ∈ N ↔ ∃ x : P.V, P.norm.hom x = y.1),
      Nat.card (I ⧸ N) = Nat.card (tateCohomology P 0) := by
  let S : ShortComplex (ModuleCat R) :=
    .mk P.norm.toModuleCatHom (groupCohomology.d₀₁ P) (Rep.norm_comp_d_eq_zero P)
  let eS : (tateComplex P).sc 0 ≅ S :=
    (tateComplex P).isoSc' (-1) 0 1 (by simp) (by simp) ≪≫
      ShortComplex.isoMk (by exact groupHomology.chainsIso₀ P) (groupCohomology.cochainsIso₀ P)
        (groupCohomology.cochainsIso₁ P) (by
          change CategoryStruct.comp (groupHomology.chainsIso₀ P).hom P.norm.toModuleCatHom =
            CategoryStruct.comp P.tateNorm (groupCohomology.cochainsIso₀ P).hom
          rw [Rep.tateNorm]; simp)
        (groupCohomology.comp_d₀₁_eq P)
  exact ⟨S.g.hom.ker.toAddSubgroup, fun x => by
      change x ∈ S.g.hom.ker ↔ _; rw [groupCohomology.d₀₁_ker_eq_invariants P]; rfl,
    S.moduleCatToCycles.range.toAddSubgroup,
    fun y => ⟨fun ⟨x, hx⟩ => ⟨x, congrArg Subtype.val hx⟩, fun ⟨x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩,
    (Nat.card_congr (ShortComplex.homologyMapIso eS ≪≫ S.moduleCatHomologyIso).toLinearEquiv.toEquiv).symm⟩

lemma tate1 {R Q : Type 0} [CommRing R] [Group Q] [Fintype Q] (P : Rep R Q)
    (g : Q) (hg : ∀ q : Q, q ∈ zpowers g) (hsub : Subsingleton (tateCohomology P (-1))) :
    ∀ u : P.V, P.norm.hom u = 0 → ∃ b : P.V, P.ρ g b - b = u := by
  let S : ShortComplex (ModuleCat R) :=
    .mk (groupHomology.d₁₀ P) P.norm.toModuleCatHom (Rep.comp_eq_zero P)
  let eS : (tateComplex P).sc (-1) ≅ S :=
    (tateComplex P).isoSc' (-2) (-1) 0 (by simp) (by simp) ≪≫
      ShortComplex.isoMk (groupHomology.chainsIso₁ P) (groupHomology.chainsIso₀ P)
        (groupCohomology.cochainsIso₀ P) (groupHomology.comp_d₁₀_eq P)
        (by simp [S, tateComplex, Rep.tateNorm]; rfl)
  have : Subsingleton ((tateComplex P).sc (-1)).homology := hsub
  have hH : Subsingleton S.moduleCatLeftHomologyData.H :=
    (ShortComplex.homologyMapIso eS ≪≫ S.moduleCatHomologyIso).toLinearEquiv.toEquiv.symm.injective.subsingleton
  intro u hu
  have hz : Submodule.Quotient.mk (⟨u, hu⟩ : S.g.hom.ker) = (0 : S.g.hom.ker ⧸ S.moduleCatToCycles.range) := hH.elim _ _
  rw [Submodule.Quotient.mk_eq_zero] at hz
  rcases hz with ⟨z, hz⟩
  have hm : u ∈ (groupHomology.d₁₀ P).hom.range := ⟨z, congrArg Subtype.val hz⟩
  rw [groupHomology.range_d₁₀_eq_coinvariantsKer,
    Representation.FiniteCyclicGroup.coinvariantsKer_eq_range P.ρ g hg] at hm
  exact hm

end TatePoly

section NormAndTate
variable {G : ProfiniteGrp.{0}} (A : Rep.{0} ℤ G)

abbrev U (H : CS G) := H.toSubgroup
abbrev M (H J : CS G) := (U J).subgroupOf (U H)
abbrev TG (G : ProfiniteGrp.{0}) : CS G := ⟨⊤, isClosed_univ⟩

noncomputable def B (H : CS G) : AddSubgroup A.V :=
  letI : Module ℤ A.V := A.hV2
  (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup

noncomputable def tr (H J : CS G) (b : A.V) : A.V := ∑ᶠ q : U H ⧸ M H J, A.ρ q.out.1 b

lemma tS (H J : CS G) [Fintype (U H ⧸ M H J)] (b : A.V) :
    tr A H J b = ∑ q : U H ⧸ M H J, A.ρ q.out.1 b := finsum_eq_sum_of_fintype _

lemma tAdd (H J : CS G) [Finite (U H ⧸ M H J)] (x y : A.V) :
    tr A H J (x + y) = tr A H J x + tr A H J y := by
  have := Fintype.ofFinite (U H ⧸ M H J); simp [tS, map_add, sum_add_distrib]

lemma tSub (H J : CS G) [Finite (U H ⧸ M H J)] (x y : A.V) :
    tr A H J (x - y) = tr A H J x - tr A H J y := by
  have := Fintype.ofFinite (U H ⧸ M H J); simp [tS, map_sub, sum_sub_distrib]

lemma tSum {ι : Type*} (s : Finset ι) (H J : CS G) [Finite (U H ⧸ M H J)] (f : ι → A.V) :
    tr A H J (∑ i ∈ s, f i) = ∑ i ∈ s, tr A H J (f i) := by
  have := Fintype.ofFinite (U H ⧸ M H J); simp_rw [tS, map_sum]; exact sum_comm

lemma aM (g h : G) (x : A.V) : A.ρ g (A.ρ h x) = A.ρ (g * h) x := by
  let : Module ℤ A.V := A.hV2; rw [map_mul, Module.End.mul_apply]

lemma aCos {H J : CS G} {b : A.V} (hb : b ∈ B A J) {x y : U H}
    (hxy : (x : U H ⧸ M H J) = y) : A.ρ x.1 b = A.ρ y.1 b := by
  have hm : x⁻¹ * y ∈ M H J := QuotientGroup.eq.mp hxy
  have h : A.ρ (x⁻¹ * y).1 b = b := hb ⟨_, hm⟩
  calc A.ρ x.1 b = A.ρ x.1 (A.ρ (x⁻¹ * y).1 b) := by rw [h]
    _ = A.ρ y.1 b := by rw [aM]; simp

lemma tB {H J : CS G} [Finite (U H ⧸ M H J)] {b : A.V} (hb : b ∈ B A J) : tr A H J b ∈ B A H := by
  have := Fintype.ofFinite (U H ⧸ M H J)
  intro h; rw [tS, map_sum]
  exact (sum_congr rfl fun q _ => (aM A _ _ _).trans (aCos A hb (x := h * q.out) (y := (h • q).out) (by
    have hq : ((h * q.out : U H) : U H ⧸ M H J) = h • q := by
      conv_rhs => rw [← out_eq' q]
      rfl
    rw [out_eq', hq]))).trans
    (Equiv.sum_comp (MulAction.toPerm h) fun q : U H ⧸ M H J => A.ρ q.out.1 b)

lemma tOfB {H J : CS G} [Finite (U H ⧸ M H J)] {b : A.V} (hb : b ∈ B A H) :
    tr A H J b = Nat.card (U H ⧸ M H J) • b := by
  have := Fintype.ofFinite (U H ⧸ M H J)
  rw [tS]; simp_rw [show ∀ q : U H ⧸ M H J, A.ρ q.out.1 b = b from fun q => hb q.out]
  simp [Nat.card_eq_fintype_card]

noncomputable def trH (H J : CS G) [Finite (U H ⧸ M H J)] : B A J →+ B A H where
  toFun b := ⟨tr A H J b.1, tB A b.2⟩
  map_zero' := Subtype.ext (by have := Fintype.ofFinite (U H ⧸ M H J); simp [tS])
  map_add' x y := Subtype.ext (tAdd A H J x.1 y.1)

noncomputable def wH (v : B A (TG G) →+ ZH) (H : CS G) [Finite (U (TG G) ⧸ M (TG G) H)] :
    B A H →+ ZH := v.comp (trH A (TG G) H)

lemma tC {H J : CS G} [Finite (U H ⧸ M H J)] {g : G}
    (hH : ∀ x, x ∈ U H ↔ g * x * g⁻¹ ∈ U H) (hJ : ∀ x, x ∈ U J ↔ g * x * g⁻¹ ∈ U J)
    {b : A.V} (hb : b ∈ B A J) : A.ρ g b ∈ B A J ∧ A.ρ g (tr A H J b) = tr A H J (A.ρ g b) := by
  have hb' : A.ρ g b ∈ B A J := fun j => by
    have hj' : g⁻¹ * j.1 * g ∈ U J := (hJ _).mpr (by
      rw [show g * (g⁻¹ * j.1 * g) * g⁻¹ = j.1 by group]; exact j.2)
    have hfix : A.ρ (g⁻¹ * j.1 * g) b = b := hb ⟨_, hj'⟩
    calc A.ρ j.1 (A.ρ g b) = A.ρ (g * (g⁻¹ * j.1 * g)) b := by rw [aM]; congr 1; group
      _ = A.ρ g (A.ρ (g⁻¹ * j.1 * g) b) := (aM A g _ b).symm
      _ = A.ρ g b := by rw [hfix]
  refine ⟨hb', ?_⟩
  have := Fintype.ofFinite (U H ⧸ M H J)
  let c : U H →* U H :=
    { toFun := fun x => ⟨g * x.1 * g⁻¹, (hH x.1).mp x.2⟩
      map_one' := Subtype.ext (by simp), map_mul' := fun _ _ => Subtype.ext (by simp [mul_assoc]) }
  let ci : U H →* U H :=
    { toFun := fun x => ⟨g⁻¹ * x.1 * g, (hH _).mpr (by
        rw [show g * (g⁻¹ * x.1 * g) * g⁻¹ = x.1 by group]; exact x.2)⟩
      map_one' := Subtype.ext (by simp), map_mul' := fun _ _ => Subtype.ext (by simp [mul_assoc]) }
  let e : U H ⧸ M H J ≃ U H ⧸ M H J :=
    { toFun := Quotient.lift (fun x => (c x : U H ⧸ M H J)) fun _ _ h =>
        QuotientGroup.eq.mpr (by
          rw [← map_inv, ← map_mul]; have hh : _ ∈ M H J := leftRel_apply.mp h; exact (hJ _).mp hh)
      invFun := Quotient.lift (fun x => (ci x : U H ⧸ M H J)) fun x y h =>
        QuotientGroup.eq.mpr (by
          rw [← map_inv, ← map_mul]
          have hh : x⁻¹ * y ∈ M H J := leftRel_apply.mp h
          have hc : c (ci (x⁻¹ * y)) = x⁻¹ * y := Subtype.ext (by simp [c, ci, mul_assoc])
          exact (hJ _).mpr (by change (c (ci (x⁻¹ * y))).1 ∈ U J; rw [hc]; exact hh))
      left_inv := fun q => Quotient.inductionOn' q fun _ => congrArg _ (Subtype.ext (by simp [c, ci, mul_assoc]))
      right_inv := fun q => Quotient.inductionOn' q fun _ => congrArg _ (Subtype.ext (by simp [c, ci, mul_assoc])) }
  rw [tS, tS, map_sum]
  exact (sum_congr rfl fun q _ => (by
      rw [aM, aM]; congr 1; simp [c, mul_assoc] : A.ρ g (A.ρ q.out.1 b) = A.ρ (c q.out).1 (A.ρ g b)).trans
    (aCos A hb' (x := c q.out) (y := (e q).out) (by
      have hq : e q = (c q.out : U H ⧸ M H J) := by
        conv_lhs => rw [← out_eq' q]
        rfl
      rw [out_eq', hq]))).trans
    (e.sum_comp fun q : U H ⧸ M H J => A.ρ q.out.1 (A.ρ g b))

lemma tT {H J K : CS G} (hKJ : K ≤ J) (hJH : J ≤ H)
    [Finite (U H ⧸ M H J)] [Finite (U J ⧸ M J K)] [Finite (U H ⧸ M H K)]
    {b : A.V} (hb : b ∈ B A K) : tr A H J (tr A J K b) = tr A H K b := by
  have := Fintype.ofFinite (U H ⧸ M H J)
  have := Fintype.ofFinite (U J ⧸ M J K)
  have := Fintype.ofFinite (U H ⧸ M H K)
  let φ : (U H ⧸ M H J) × (U J ⧸ M J K) → U H ⧸ M H K := fun p =>
    ((p.1.out * ⟨p.2.out.1, hJH p.2.out.2⟩ : U H) : U H ⧸ M H K)
  have hbij : Function.Bijective φ := ⟨by
    rintro ⟨q₁, r₁⟩ ⟨q₂, r₂⟩ h
    have hK : r₁.out.1⁻¹ * (q₁.out.1⁻¹ * (q₂.out.1 * r₂.out.1)) ∈ U K := by
      simpa [M, mem_subgroupOf, mul_assoc] using QuotientGroup.eq.mp h
    have hq : q₁ = q₂ := by
      rw [← out_eq' q₁, ← out_eq' q₂]
      exact QuotientGroup.eq.mpr (show q₁.out.1⁻¹ * q₂.out.1 ∈ U J by
        simpa [mul_assoc] using (U J).mul_mem ((U J).mul_mem r₁.out.2 (hKJ hK)) ((U J).inv_mem r₂.out.2))
    subst hq
    refine Prod.ext rfl ?_
    rw [← out_eq' r₁, ← out_eq' r₂]
    exact QuotientGroup.eq.mpr (show r₁.out.1⁻¹ * r₂.out.1 ∈ U K by simpa [mul_assoc] using hK),
  fun x => by
    let q : U H ⧸ M H J := x.out
    have hj : (q.out : U H)⁻¹ * x.out ∈ M H J := QuotientGroup.eq.mp (out_eq' q)
    let y : U J := ⟨q.out.1⁻¹ * x.out.1, hj⟩
    let r : U J ⧸ M J K := QuotientGroup.mk y
    refine ⟨(q, r), ?_⟩
    rw [← out_eq' x]
    have hr : (r.out : U J)⁻¹ * y ∈ M J K := QuotientGroup.eq.mp (out_eq' r)
    exact QuotientGroup.eq.mpr (show (q.out.1 * r.out.1)⁻¹ * x.out.1 ∈ U K by
      simpa [y, M, mem_subgroupOf, mul_assoc] using hr)⟩
  let e := Equiv.ofBijective φ hbij
  rw [tS, tS]; simp_rw [tS, map_sum, aM]; rw [← sum_product']
  exact (sum_congr rfl fun p _ => aCos A hb (by
    show ((p.1.out * ⟨p.2.out.1, hJH p.2.out.2⟩ : U H) : U H ⧸ M H K) = (e p).out
    rw [out_eq']; rfl)).trans (e.sum_comp fun q : U H ⧸ M H K => A.ρ q.out.1 b)

lemma tCyc {H J : CS G} [(M H J).Normal] [Fintype (U H ⧸ M H J)] (s : U H)
    (hs : ∀ q : U H ⧸ M H J, q ∈ zpowers (s : U H ⧸ M H J)) {b : A.V} (hb : b ∈ B A J) :
    tr A H J b = ∑ i : Fin (Nat.card (U H ⧸ M H J)), A.ρ (s.1 ^ i.1) b := by
  classical
  let q₀ : U H ⧸ M H J := s
  let n := Nat.card (U H ⧸ M H J)
  have ho : orderOf q₀ = n := orderOf_eq_card_of_forall_mem_zpowers hs
  let e : Fin n ≃ U H ⧸ M H J := Equiv.ofBijective (fun i => q₀ ^ i.1)
    ⟨fun i j h => Fin.ext ((ho ▸ pow_eq_pow_iff_modEq.mp h).eq_of_lt_of_lt i.2 j.2),
     fun q => by
       have him : image (fun i => q₀ ^ i) (range n) = univ := ho ▸ IsCyclic.image_range_orderOf hs
       obtain ⟨i, hi, rfl⟩ := mem_image.mp (him ▸ mem_univ q)
       exact ⟨⟨i, mem_range.mp hi⟩, rfl⟩⟩
  rw [tS, ← e.sum_comp]
  exact sum_congr rfl fun i _ => aCos A hb (by
    show ((e i).out : U H ⧸ M H J) = ((s ^ i.1 : U H) : U H ⧸ M H J)
    rw [out_eq']; change q₀ ^ i.1 = _; simp [q₀])

lemma t0Card {H J : CS G} (hJH : J ≤ H) [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    (hc : Nat.card (tateCohomology ((Rep.res (U H).subtype A).quotientToInvariants (M H J)) 0) =
      Nat.card (U H ⧸ M H J)) :
    Nat.card (B A H ⧸ (trH A H J).range) = Nat.card (U H ⧸ M H J) := by
  let P := (Rep.res (U H).subtype A).quotientToInvariants (M H J)
  obtain ⟨I, hI, N, hN, h1⟩ := tate0 P
  rw [hc] at h1
  let eJ : B A J ≃+ P.V :=
    { toFun := fun x => ⟨x.1, fun ⟨m, hm⟩ => x.2 ⟨m.1, hm⟩⟩
      invFun := fun x => ⟨x.1, fun j => x.2 ⟨⟨j.1, hJH j.2⟩, j.2⟩⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_add' := fun _ _ => rfl }
  have heJ : ∀ x : B A J, (P.norm.hom (eJ x)).1 = tr A H J x.1 := fun x => by
    rw [tS]
    let sub : P.V →+ A.V := ⟨⟨Subtype.val, rfl⟩, fun _ _ => rfl⟩
    change sub (P.norm.hom (eJ x)) = _
    rw [show P.norm.hom (eJ x) = ∑ q : U H ⧸ M H J, P.ρ q (eJ x) by simp [Rep.norm, Representation.norm], map_sum]
    exact sum_congr rfl fun q _ => by
      have : P.ρ q (eJ x) = P.ρ (q.out : U H ⧸ M H J) (eJ x) := by rw [out_eq']
      rw [this]; rfl
  let eH : I ≃+ B A H :=
    { toFun := fun x => ⟨x.1.1, fun h => congrArg Subtype.val ((hI x.1).mp x.2 h)⟩
      invFun := fun x => ⟨⟨x.1, fun m => x.2 m.1⟩, (hI _).mpr fun q =>
        Quotient.inductionOn' q fun h => Subtype.ext (x.2 h)⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_add' := fun _ _ => rfl }
  have hr : N.map eH.toAddMonoidHom = (trH A H J).range := by
    ext a
    exact ⟨fun ⟨y, hy, hya⟩ => by
        obtain ⟨p, hp⟩ := (hN y).mp hy
        exact ⟨eJ.symm p, hya ▸ Subtype.ext (by
          change tr A H J (eJ.symm p).1 = y.1.1; rw [← hp, ← heJ, eJ.apply_symm_apply])⟩,
      fun ⟨b, hb⟩ => ⟨eH.symm (trH A H J b), (hN _).mpr ⟨eJ b, Subtype.ext (heJ b)⟩,
        (eH.apply_symm_apply _).trans hb⟩⟩
  rw [← Nat.card_congr (QuotientAddGroup.congr N (trH A H J).range eH hr).toEquiv]; exact h1

lemma t1Van {H J : CS G} (hJH : J ≤ H) [(M H J).Normal] [Fintype (U H ⧸ M H J)] (s : U H)
    (hs : ∀ q : U H ⧸ M H J, q ∈ zpowers (s : U H ⧸ M H J))
    (hsub : Subsingleton (tateCohomology ((Rep.res (U H).subtype A).quotientToInvariants (M H J)) (-1))) :
    ∀ u : B A J, tr A H J u.1 = 0 → ∃ b : B A J, A.ρ s.1 b.1 - b.1 = u.1 := by
  let P := (Rep.res (U H).subtype A).quotientToInvariants (M H J)
  intro u hu
  let uP : P.V := ⟨u.1, fun ⟨m, hm⟩ => u.2 ⟨m.1, hm⟩⟩
  have hn : P.norm.hom uP = 0 := Subtype.ext (by
    let sub : P.V →+ A.V := ⟨⟨Subtype.val, rfl⟩, fun _ _ => rfl⟩
    change sub (P.norm.hom uP) = 0
    rw [show P.norm.hom uP = ∑ q : U H ⧸ M H J, P.ρ q uP by simp [Rep.norm, Representation.norm],
      map_sum, ← hu, tS]
    exact sum_congr rfl fun q _ => by
      have : P.ρ q uP = P.ρ (q.out : U H ⧸ M H J) uP := by rw [out_eq']
      rw [this]; rfl)
  obtain ⟨bP, hbP⟩ := tate1 P s hs hsub uP hn
  exact ⟨⟨bP.1, fun j => bP.2 ⟨⟨j.1, hJH j.2⟩, j.2⟩⟩, congrArg Subtype.val hbP⟩

lemma finRel {H J : CS G} [(U J).FiniteIndex] : Finite (U H ⧸ M H J) := by
  have : Finite (G ⧸ U J) := finite_quotient_of_finiteIndex
  exact Finite.of_injective
    (Quotient.lift (fun x : U H => (x.1 : G ⧸ U J)) fun _ _ h =>
      QuotientGroup.eq.mpr (by have : _ ∈ M H J := leftRel_apply.mp h; exact this))
    fun q₁ q₂ => Quotient.inductionOn₂' q₁ q₂ fun _ _ h =>
      QuotientGroup.eq.mpr (by have : _ ∈ U J := QuotientGroup.eq.mp h; exact this)

lemma finT (H : CS G) [(U H).FiniteIndex] : Finite (U (TG G) ⧸ M (TG G) H) := finRel

lemma fiRel {H J : CS G} (hJH : J ≤ H) [(U H).FiniteIndex] [Finite (U H ⧸ M H J)] :
    (U J).FiniteIndex := by
  have : (M H J).FiniteIndex := finiteIndex_of_finite_quotient
  exact ⟨(relIndex_mul_index hJH).symm ▸ mul_ne_zero (show (M H J).index ≠ 0 from index_ne_zero_of_finite)
    index_ne_zero_of_finite⟩

lemma fiInf (H K : CS G) [(U H).FiniteIndex] [(U K).FiniteIndex] : (U H ⊓ U K).FiniteIndex := by
  have : Finite (G ⧸ U H) := finite_quotient_of_finiteIndex
  have : Finite (G ⧸ U K) := finite_quotient_of_finiteIndex
  have : Finite (G ⧸ (U H ⊓ U K)) := Finite.of_injective
    (Quotient.lift (fun x : G => ((x : G ⧸ U H), (x : G ⧸ U K))) fun _ _ h =>
      Prod.ext (QuotientGroup.eq.mpr (leftRel_apply.mp h).1) (QuotientGroup.eq.mpr (leftRel_apply.mp h).2))
    fun q₁ q₂ => Quotient.inductionOn₂' q₁ q₂ fun _ _ h =>
      QuotientGroup.eq.mpr ⟨QuotientGroup.eq.mp (congrArg Prod.fst h), QuotientGroup.eq.mp (congrArg Prod.snd h)⟩
  exact finiteIndex_of_finite_quotient

lemma finEq {n : ℕ} {i j : Fin n} (h : (n : ℤ) ∣ (j.1 : ℤ) - (i.1 : ℤ)) : i = j := by
  rcases h with ⟨c, hc⟩
  have : (i.1 : ℤ) < n := by exact_mod_cast i.2
  have : (j.1 : ℤ) < n := by exact_mod_cast j.2
  have hc0 : c = 0 := by nlinarith
  subst hc0; exact Fin.ext (by omega)

lemma unramUnit (d : G →* Multiplicative ZH) (v : B A (TG G) →+ ZH)
    (vi : ∀ m : ℤ, (m : ZH) ∈ v.range)
    (vr : ∀ (H : CS G) [(U H).FiniteIndex] (z : ZH),
      (∃ (a : B A (TG G)) (b : B A H), tr A (TG G) H b.1 = a.1 ∧ v a = z) ↔ ∃ a, ((U H).map d).index • v a = z)
    {S₁ T₁ : CS G} [(U S₁).FiniteIndex] [(U T₁).FiniteIndex]
    (hTS : T₁ ≤ S₁) [(M S₁ T₁).Normal] [Fintype (U S₁ ⧸ M S₁ T₁)]
    (s : U S₁) (hs : ∀ q : U S₁ ⧸ M S₁ T₁, q ∈ zpowers (s : U S₁ ⧸ M S₁ T₁))
    (heS : 0 < ((U S₁).map d).index)
    (hunram : ((U T₁).map d).index = Nat.card (U S₁ ⧸ M S₁ T₁) * ((U S₁).map d).index)
    (hcf0 : Nat.card (tateCohomology ((Rep.res (U S₁).subtype A).quotientToInvariants (M S₁ T₁)) 0) =
      Nat.card (U S₁ ⧸ M S₁ T₁))
    (hcf1 : Subsingleton (tateCohomology ((Rep.res (U S₁).subtype A).quotientToInvariants (M S₁ T₁)) (-1))) :
    letI : Finite (U (TG G) ⧸ M (TG G) S₁) := finT S₁
    letI : Finite (U (TG G) ⧸ M (TG G) T₁) := finT T₁
    (∀ a : B A S₁, wH A v S₁ a = 0 → ∃ b : B A T₁, tr A S₁ T₁ b.1 = a.1 ∧ wH A v T₁ b = 0) ∧
    (∀ u : B A T₁, wH A v T₁ u = 0 → tr A S₁ T₁ u.1 = 0 →
      ∃ b : B A T₁, wH A v T₁ b = 0 ∧ A.ρ s.1 b.1 - b.1 = u.1) := by
  have : Finite (U (TG G) ⧸ M (TG G) S₁) := finT S₁
  have : Finite (U (TG G) ⧸ M (TG G) T₁) := finT T₁
  let eS := ((U S₁).map d).index
  let eT := ((U T₁).map d).index
  let n := Nat.card (U S₁ ⧸ M S₁ T₁)
  have hn : 0 < n := Nat.card_pos
  let nP : ℕ+ := ⟨n, hn⟩
  let eSP : ℕ+ := ⟨eS, heS⟩
  let wS := wH A v S₁
  let wT := wH A v T₁
  let tH := trH A S₁ T₁
  have hwT : ∀ b : B A T₁, wT b = wS (tH b) := fun b =>
    congrArg v (Subtype.ext (tT A (H := TG G) hTS (fun _ _ => mem_top _) b.2).symm)
  have hRg : ∀ (K : CS G) [(U K).FiniteIndex] [Finite (U (TG G) ⧸ M (TG G) K)] (z : ZH),
      z ∈ (wH A v K).range ↔ ∃ a : B A (TG G), ((U K).map d).index • v a = z := fun K _ _ z => by
    rw [← vr K z]
    exact ⟨fun ⟨b, hb⟩ => ⟨trH A (TG G) K b, b, rfl, hb⟩,
      fun ⟨a, b, hab, hv⟩ => ⟨b, by rw [← hv]; exact congrArg v (Subtype.ext hab)⟩⟩
  constructor
  · have hQ : Nat.card (B A S₁ ⧸ tH.range) = n := t0Card A hTS hcf0
    have hdiv : ∀ b : B A S₁, ∃ a : B A (TG G), eS • v a = wS b := fun b => (hRg S₁ _).mp ⟨b, rfl⟩
    let φf : B A S₁ → ZMod n := fun b => (v (hdiv b).choose).1 nP
    have hφs : ∀ (b : B A S₁) (a : B A (TG G)), eS • v a = wS b → φf b = (v a).1 nP := fun b a ha =>
      congrArg (fun z : ZH => z.1 nP) (zi eSP ((hdiv b).choose_spec.trans ha.symm))
    let φ : B A S₁ →+ ZMod n :=
      { toFun := φf
        map_zero' := by rw [hφs 0 0 (by simp), map_zero]; rfl
        map_add' := fun x y => by
          rw [hφs (x + y) ((hdiv x).choose + (hdiv y).choose)
            (by rw [map_add, smul_add, (hdiv x).choose_spec, (hdiv y).choose_spec, map_add]), map_add]; rfl }
    have hφsurj : Function.Surjective φ := fun r => by
      obtain ⟨a, ha⟩ := vi (r.val : ℤ)
      obtain ⟨b, hb⟩ := (hRg S₁ (eS • v a)).mpr ⟨a, rfl⟩
      refine ⟨b, ?_⟩
      change φf b = r; rw [hφs b a hb.symm, ha]
      change ((r.val : ℤ) : ZMod n) = r; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hle : tH.range ≤ φ.ker := by
      rintro _ ⟨b, rfl⟩
      obtain ⟨a, ha⟩ := (hRg T₁ (wT b)).mp ⟨b, rfl⟩
      obtain ⟨a', ha'⟩ := (hRg S₁ (wS (tH b))).mp ⟨tH b, rfl⟩
      have heq : v a' = n • v a := zi eSP (by
        change eS • v a' = eS • (n • v a)
        rw [ha', ← hwT b, ← ha]; dsimp only [eT, eS, n]; rw [hunram, mul_comm, mul_smul])
      change φf (tH b) = 0; rw [hφs (tH b) a' ha', heq]
      exact (zm nP (n • v a)).mpr ⟨v a, rfl⟩
    let ψ : B A S₁ ⧸ tH.range →+ ZMod n := QuotientAddGroup.lift tH.range φ hle
    have : Finite (B A S₁ ⧸ tH.range) := Nat.finite_of_card_ne_zero (hQ ▸ hn.ne')
    have : Fintype (B A S₁ ⧸ tH.range) := Fintype.ofFinite _
    have : NeZero n := ⟨hn.ne'⟩
    have hψ : Function.Bijective ψ := (Fintype.bijective_iff_surjective_and_card ψ).mpr
      ⟨fun r => let ⟨b, hb⟩ := hφsurj r; ⟨b, hb⟩, by rw [← Nat.card_eq_fintype_card, hQ, ZMod.card]⟩
    intro a ha
    have h0 : ψ a = 0 := by change φf a = 0; rw [hφs a 0 (by simpa [wS] using ha.symm), map_zero]; rfl
    obtain ⟨b, hb⟩ := (QuotientAddGroup.eq_zero_iff a).mp (hψ.1 (h0.trans (map_zero ψ).symm))
    exact ⟨b, congrArg Subtype.val hb, by rw [hwT b, hb]; exact ha⟩
  · intro u _ hnorm
    obtain ⟨b, hb⟩ := t1Van A hTS s hs hcf1 u hnorm
    obtain ⟨a₀, ha₀⟩ := (hRg T₁ (wT b)).mp ⟨b, rfl⟩
    obtain ⟨c, hc⟩ := (hRg S₁ (eS • v a₀)).mpr ⟨a₀, rfl⟩
    let cT : B A T₁ := ⟨c.1, fun t => c.2 ⟨t.1, hTS t.2⟩⟩
    have hwc : wT cT = wT b := by
      rw [hwT cT, show tH cT = n • c from Subtype.ext (tOfB A c.2), map_nsmul, hc, ← ha₀]
      dsimp only [eT, eS, n]; rw [hunram, mul_smul]
    have hcs : A.ρ s.1 c.1 = c.1 := c.2 s
    exact ⟨b - cT, by rw [map_sub, hwc, sub_self], by
      change A.ρ s.1 (b.1 - c.1) - (b.1 - c.1) = u.1; rw [map_sub, hcs]; simpa using hb⟩

end NormAndTate

section FrobSubgroups
variable {G : ProfiniteGrp.{0}}

def frobSub (H L : CS G) [(M H L).Normal] (f : U H) (k : ℕ+) : CS G :=
  let π := mk' (M H L)
  ⟨(((zpowers (π (f ^ (k : ℕ)))).topologicalClosure.comap π).map (U H).subtype),
    H.isClosed'.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_closure.preimage continuous_quot_mk)⟩

lemma frobProps {d : G →* Multiplicative ZH} (hd : Continuous d)
    {H L P : CS G} (hLP : L ≤ P) (hPH : P ≤ H) [(M H L).Normal] (hPk : U P ⊓ d.ker = U L)
    {mH : ℕ+} (hmH : (mH : ℕ) = ((U H).map d).index)
    {f : U H} (df : (d f.1).toAdd = (((U H).map d).index : ZH))
    (k : ℕ+) (hk : f ^ (k : ℕ) ∈ M H P) :
    let C := frobSub H L f k
    L ≤ C ∧ C ≤ P ∧ U C ⊓ d.ker = U L ∧ (f ^ (k : ℕ)).1 ∈ U C ∧
    (∀ z : ZH, Multiplicative.ofAdd z ∈ (U C).map d ↔ z.1 (k * mH) = 0) ∧
    ((U C).map d).index = (k : ℕ) * ((U H).map d).index ∧
    (∀ q : U H, q * f ^ (k : ℕ) * q⁻¹ * (f ^ (k : ℕ))⁻¹ ∈ M H L →
      ∀ z : G, z ∈ U C ↔ q.1 * z * q.1⁻¹ ∈ U C) := by
  intro C
  let π := mk' (M H L)
  have hLH : L ≤ H := hLP.trans hPH
  have hLC : L ≤ C := fun z hz => ⟨⟨z, hLH hz⟩, by
    have h1 : π ⟨z, hLH hz⟩ = 1 := (eq_one_iff (N := M H L) _).mpr hz
    show π ⟨z, hLH hz⟩ ∈ (zpowers (π (f ^ (k : ℕ)))).topologicalClosure
    rw [h1]; exact one_mem _, rfl⟩
  have hCP : C ≤ P := by
    have hPcl : IsClosed (((M H P).map π : Subgroup (U H ⧸ M H L)) : Set (U H ⧸ M H L)) := by
      rw [← (isQuotientMap_mk (M H L)).isClosed_preimage]
      have hpre : ((QuotientGroup.mk : U H → U H ⧸ M H L) ⁻¹' (((M H P).map π : Subgroup _) : Set _)) =
          (M H P : Set (U H)) := by
        ext z; simp only [Set.mem_preimage, SetLike.mem_coe, Subgroup.mem_map]
        exact ⟨fun ⟨w, hw, hwz⟩ => by simpa using (M H P).mul_mem hw (hLP (QuotientGroup.eq.mp hwz)),
          fun hz => ⟨z, hz, rfl⟩⟩
      exact hpre ▸ P.isClosed'.preimage continuous_subtype_val
    have hsub : (zpowers (π (f ^ (k : ℕ)))).topologicalClosure ≤ (M H P).map π :=
      topologicalClosure_minimal _ (zpowers_le.mpr ⟨f ^ (k : ℕ), hk, rfl⟩) hPcl
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hwz⟩ := hsub hz
    have hzp : z ∈ M H P := by simpa using (M H P).mul_mem hw (hLP (QuotientGroup.eq.mp hwz))
    exact hzp
  have hCk : U C ⊓ d.ker = U L :=
    le_antisymm (fun _ ⟨h1, h2⟩ => hPk ▸ ⟨hCP h1, h2⟩) (fun _ h => ⟨hLC h, (hPk ▸ h).2⟩)
  have hfkC : (f ^ (k : ℕ)).1 ∈ U C := ⟨f ^ (k : ℕ), subset_closure (mem_zpowers _), rfl⟩
  have hCd : ∀ z : ZH, Multiplicative.ofAdd z ∈ (U C).map d ↔ z.1 (k * mH) = 0 := fun z => ⟨by
    rintro ⟨_, ⟨y, hy, rfl⟩, hdx⟩
    let dbar := QuotientGroup.lift (M H L) (d.comp (U H).subtype) fun l hl => by
      have : l.1 ∈ U P ⊓ d.ker := hPk.symm ▸ hl; exact this.2
    let W : Subgroup (Multiplicative ZH) := ((zM (k * mH)).ker).toSubgroup
    have hsub : (zpowers (π (f ^ (k : ℕ)))).topologicalClosure ≤ W.comap dbar :=
      topologicalClosure_minimal _ (zpowers_le.mpr (by
        change (d (f ^ (k : ℕ)).1).toAdd.1 (k * mH) = 0
        rw [Subgroup.coe_pow, map_pow, toAdd_pow, df, ← hmH]
        exact (zm (k * mH) _).mpr ⟨1, by simp [nsmul_eq_mul]⟩))
        ((isClosed_singleton.preimage ((continuous_apply (k * mH)).comp continuous_subtype_val)).preimage
          ((isQuotientMap_mk (M H L)).continuous_iff.mpr (hd.comp continuous_subtype_val)))
    have hyW : (d y.1).toAdd.1 (k * mH) = 0 := hsub hy
    change d y.1 = Multiplicative.ofAdd z at hdx
    rwa [hdx] at hyW,
  fun hz => by
    obtain ⟨w, rfl⟩ := (zm (k * mH) z).mp hz
    let Img : AddSubgroup ZH := ((U C).map d).toAddSubgroup
    have hIcl : IsClosed (Img : Set ZH) := (C.isClosed'.isCompact.image hd).isClosed
    have hgen : ((k * mH : ℕ+) : ℕ) • (1 : ZH) ∈ Img := by
      change Multiplicative.ofAdd (((k * mH : ℕ+) : ℕ) • (1 : ZH)) ∈ (U C).map d
      exact ⟨(f ^ (k : ℕ)).1, hfkC,
        Multiplicative.toAdd.injective (by rw [Subgroup.coe_pow, map_pow, toAdd_pow, df, ← hmH]; simp [nsmul_eq_mul])⟩
    have hpre := isClosed_closure.isClosedEmbedding_subtypeVal.isClosedMap _
      (hIcl.preimage (continuous_id.nsmul ((k * mH : ℕ+) : ℕ)))
    obtain ⟨w', hw', hww'⟩ := (hpre.closure_subset_iff.mpr (by
      rintro _ ⟨a, rfl⟩
      refine ⟨(a : ZH), ?_, rfl⟩
      have h1 := Img.zsmul_mem hgen a
      rwa [show a • (((k * mH : ℕ+) : ℕ) • (1 : ZH)) = ((k * mH : ℕ+) : ℕ) • (a : ZH) by
        simp [nsmul_eq_mul, zsmul_eq_mul, mul_comm]] at h1)) w.2
    exact Subtype.ext hww' ▸ hw'⟩
  have hCind : ((U C).map d).index = (k : ℕ) * ((U H).map d).index := by
    let φm := AddMonoidHom.toMultiplicative (zM (k * mH))
    rw [show (U C).map d = φm.ker from Subgroup.ext fun z => hCd z.toAdd, index_eq_card,
      Nat.card_congr (quotientKerEquivOfSurjective φm (zMs (k * mH))).toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card, ← hmH]; rfl
  have hLN : (M H L).Normal := inferInstance
  have hpres : ∀ q : U H, q * f ^ (k : ℕ) * q⁻¹ * (f ^ (k : ℕ))⁻¹ ∈ M H L →
      ∀ z : G, z ∈ U C → q.1 * z * q.1⁻¹ ∈ U C := fun q hq => by
    let cH : U H ≃ₜ U H :=
      { toFun := fun x => q * x * q⁻¹, invFun := fun x => q⁻¹ * x * q
        left_inv := fun _ => by group, right_inv := fun _ => by group
        continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
        continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }
    let cQ : (U H ⧸ M H L) →* (U H ⧸ M H L) :=
      { toFun := Quotient.lift (fun x => π (cH x)) fun x y h => QuotientGroup.eq.mpr (by
          rw [show (cH x)⁻¹ * cH y = cH (x⁻¹ * y) by dsimp [cH]; group]
          exact hLN.conj_mem _ (leftRel_apply.mp h) q)
        map_one' := by change π (cH 1) = 1; simp [cH]
        map_mul' := fun a b => Quotient.inductionOn₂' a b fun x y => by
          change π (cH (x * y)) = π (cH x) * π (cH y); rw [← map_mul]; congr 1; dsimp [cH]; group }
    have hcQ : Continuous cQ := (isQuotientMap_mk (M H L)).continuous_iff.mpr (continuous_quot_mk.comp cH.continuous)
    have hfix : cQ (π (f ^ (k : ℕ))) = π (f ^ (k : ℕ)) := by
      change π (q * f ^ (k : ℕ) * q⁻¹) = π (f ^ (k : ℕ))
      apply QuotientGroup.eq.mpr
      rw [show (q * f ^ (k : ℕ) * q⁻¹)⁻¹ * f ^ (k : ℕ) =
        (f ^ (k : ℕ))⁻¹ * (q * f ^ (k : ℕ) * q⁻¹ * (f ^ (k : ℕ))⁻¹)⁻¹ * ((f ^ (k : ℕ))⁻¹)⁻¹ by group]
      exact hLN.conj_mem _ ((M H L).inv_mem hq) _
    have hsub : (zpowers (π (f ^ (k : ℕ)))).topologicalClosure ≤
        (zpowers (π (f ^ (k : ℕ)))).topologicalClosure.comap cQ :=
      topologicalClosure_minimal _ (zpowers_le.mpr (by
        rw [mem_comap, hfix]; exact subset_closure (mem_zpowers _))) (isClosed_closure.preimage hcQ)
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨cH w, hsub hw, rfl⟩
  refine ⟨hLC, hCP, hCk, hfkC, hCd, hCind, fun q hq z => ⟨hpres q hq z, fun hz => ?_⟩⟩
  have hqi : q⁻¹ * f ^ (k : ℕ) * q⁻¹⁻¹ * (f ^ (k : ℕ))⁻¹ ∈ M H L := by
    rw [show q⁻¹ * f ^ (k : ℕ) * q⁻¹⁻¹ * (f ^ (k : ℕ))⁻¹ =
      q⁻¹ * (q * f ^ (k : ℕ) * q⁻¹ * (f ^ (k : ℕ))⁻¹)⁻¹ * q⁻¹⁻¹ by group]
    exact hLN.conj_mem _ ((M H L).inv_mem hq) q⁻¹
  simpa [mul_assoc] using hpres q⁻¹ hqi (q.1 * z * q.1⁻¹) hz

lemma frobBij {d : G →* Multiplicative ZH} {H I L S₁ T₁ : CS G}
    (hIH : I ≤ H) (hLH : L ≤ H) (hLS₁ : L ≤ S₁) (hLT₁ : L ≤ T₁) (hTS : T₁ ≤ S₁) (hS₁H : S₁ ≤ H)
    [(M H L).Normal] (hIm : ∀ z, z ∈ U I ↔ z ∈ U H ∧ d z = 1) (hS₁k : U S₁ ⊓ d.ker = U L)
    {mH nP : ℕ+} (hmH : (mH : ℕ) = ((U H).map d).index)
    (hdH : ∀ z : ZH, Multiplicative.ofAdd z ∈ (U H).map d ↔ z.1 mH = 0)
    {f : U H} (df : (d f.1).toAdd = (((U H).map d).index : ZH)) (hfnS : (f ^ (nP : ℕ)).1 ∈ U S₁)
    (hS₁d : ∀ z : ZH, Multiplicative.ofAdd z ∈ (U S₁).map d ↔ z.1 (nP * mH) = 0)
    (hT₁d : ∀ z : ZH, Multiplicative.ofAdd z ∈ (U T₁).map d ↔ z.1 (nP * nP * mH) = 0) :
    Function.Bijective (fun p : (U I ⧸ M I L) × Fin (nP : ℕ) =>
      ((⟨p.1.out.1, hIH p.1.out.2⟩ * f ^ p.2.1 : U H) : U H ⧸ M H S₁)) ∧
    (M S₁ T₁).Normal ∧
    Function.Bijective (fun i : Fin (nP : ℕ) =>
      (((⟨(f ^ (nP : ℕ)).1, hfnS⟩ : U S₁) ^ i.1 : U S₁) : U S₁ ⧸ M S₁ T₁)) := by
  have hLN : (M H L).Normal := inferInstance
  let fnS : U S₁ := ⟨(f ^ (nP : ℕ)).1, hfnS⟩
  have hHS : Function.Bijective (fun p : (U I ⧸ M I L) × Fin (nP : ℕ) =>
      ((⟨p.1.out.1, hIH p.1.out.2⟩ * f ^ p.2.1 : U H) : U H ⧸ M H S₁)) := ⟨by
    rintro ⟨q₁, k₁⟩ ⟨q₂, k₂⟩ h
    have hmem := QuotientGroup.eq.mp h
    have hq₁ : d q₁.out.1 = 1 := ((hIm _).mp q₁.out.2).2
    have hq₂ : d q₂.out.1 = 1 := ((hIm _).mp q₂.out.2).2
    have hdz : (d ((⟨q₁.out.1, hIH q₁.out.2⟩ * f ^ k₁.1)⁻¹ * (⟨q₂.out.1, hIH q₂.out.2⟩ * f ^ k₂.1)).1).toAdd =
        ((((k₂.1 : ℤ) - (k₁.1 : ℤ)) * (mH : ℤ) : ℤ) : ZH) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow, map_mul, map_inv, map_pow, toAdd_mul, toAdd_inv,
        toAdd_pow, hq₁, hq₂, df, ← hmH, toAdd_one, zero_add, nsmul_eq_mul]; push_cast; ring
    have hdin : d ((⟨q₁.out.1, hIH q₁.out.2⟩ * f ^ k₁.1)⁻¹ * (⟨q₂.out.1, hIH q₂.out.2⟩ * f ^ k₂.1)).1 ∈ (U S₁).map d :=
      ⟨_, hmem, rfl⟩
    have hk : k₁ = k₂ := finEq (zdvd (n := nP) (k := mH) ((hS₁d _).mp (hdz ▸ hdin)))
    subst hk
    refine Prod.ext ?_ rfl
    rw [← out_eq' q₁, ← out_eq' q₂]
    apply QuotientGroup.eq.mpr; change q₁.out.1⁻¹ * q₂.out.1 ∈ U L
    have h1a : (f.1 ^ k₁.1)⁻¹ * (q₁.out.1⁻¹ * q₂.out.1) * f.1 ^ k₁.1 ∈ U S₁ :=
      (show ((⟨q₁.out.1, hIH q₁.out.2⟩ * f ^ k₁.1)⁻¹ * (⟨q₂.out.1, hIH q₂.out.2⟩ * f ^ k₁.1)).1 =
        (f.1 ^ k₁.1)⁻¹ * (q₁.out.1⁻¹ * q₂.out.1) * f.1 ^ k₁.1 by simp [mul_assoc]) ▸ hmem
    have h1 : (f.1 ^ k₁.1)⁻¹ * (q₁.out.1⁻¹ * q₂.out.1) * f.1 ^ k₁.1 ∈ U L :=
      hS₁k ▸ ⟨h1a, by simp [hq₁, hq₂]⟩
    exact (show (f ^ k₁.1 * ⟨_, hLH h1⟩ * (f ^ k₁.1)⁻¹ : U H).1 = q₁.out.1⁻¹ * q₂.out.1 by simp [mul_assoc]) ▸
      hLN.conj_mem ⟨_, hLH h1⟩ h1 (f ^ k₁.1),
  fun r => by
    obtain ⟨w, hw⟩ := (zm mH (d r.out.1).toAdd).mp ((hdH _).mp ⟨r.out.1, r.out.2, rfl⟩)
    obtain ⟨k, u, hu⟩ := zdecomp nP w
    obtain ⟨s, hsS, hds⟩ := (hS₁d (((nP * mH : ℕ+) : ℕ) • u)).mpr ((zm (nP * mH) _).mpr ⟨u, rfl⟩)
    have hqI : r.out.1 * s⁻¹ * (f.1 ^ k.1)⁻¹ ∈ U I := (hIm _).mpr
      ⟨(U H).mul_mem ((U H).mul_mem r.out.2 ((U H).inv_mem (hS₁H hsS))) ((U H).inv_mem ((U H).pow_mem f.2 _)),
       Multiplicative.toAdd.injective (by
         simp only [map_mul, map_inv, map_pow, toAdd_mul, toAdd_inv, toAdd_pow, toAdd_one,
           df, ← hmH, hds, ← hw, toAdd_ofAdd, hu, nsmul_eq_mul, PNat.mul_coe, Nat.cast_mul]; ring)⟩
    let yI : U I := ⟨r.out.1 * s⁻¹ * (f.1 ^ k.1)⁻¹, hqI⟩
    let q : U I ⧸ M I L := QuotientGroup.mk yI
    refine ⟨(q, k), ?_⟩
    rw [← out_eq' r]
    apply QuotientGroup.eq.mpr
    have hql : (q.out : U I)⁻¹ * yI ∈ M I L := QuotientGroup.eq.mp (out_eq' q)
    have hql' : (f.1 ^ k.1)⁻¹ * (q.out.1⁻¹ * yI.1) * f.1 ^ k.1 ∈ U L :=
      (show ((f ^ k.1)⁻¹ * ⟨_, hLH hql⟩ * ((f ^ k.1)⁻¹)⁻¹ : U H).1 =
        (f.1 ^ k.1)⁻¹ * (q.out.1⁻¹ * yI.1) * f.1 ^ k.1 by simp [mul_assoc]) ▸
        hLN.conj_mem ⟨_, hLH hql⟩ hql (f ^ k.1)⁻¹
    change (q.out.1 * f.1 ^ k.1)⁻¹ * r.out.1 ∈ U S₁
    rw [show (q.out.1 * f.1 ^ k.1)⁻¹ * r.out.1 = ((f.1 ^ k.1)⁻¹ * (q.out.1⁻¹ * yI.1) * f.1 ^ k.1) * s by
      dsimp [yI]; group]
    exact (U S₁).mul_mem (hLS₁ hql') hsS⟩
  have hTmem : ∀ x : U S₁, x ∈ M S₁ T₁ ↔ (d x.1).toAdd.1 (nP * nP * mH) = 0 := fun x =>
    ⟨fun hx => (hT₁d _).mp ⟨x.1, hx, rfl⟩, fun hx => by
      obtain ⟨t, ht, hdt⟩ := (hT₁d _).mpr hx
      have hxt : x.1 * t⁻¹ ∈ U L := hS₁k ▸ ⟨(U S₁).mul_mem x.2 ((U S₁).inv_mem (hTS ht)), by simp [hdt]⟩
      change x.1 ∈ U T₁; rw [show x.1 = (x.1 * t⁻¹) * t by group]; exact (U T₁).mul_mem (hLT₁ hxt) ht⟩
  have hTN : (M S₁ T₁).Normal := ⟨fun t ht s => by rw [hTmem] at ht ⊢; simpa [map_mul, map_inv] using ht⟩
  refine ⟨hHS, hTN, fun i j h => ?_, fun q => ?_⟩
  · have hmem := (hTmem _).mp (QuotientGroup.eq.mp h)
    have hdz : (d ((fnS ^ i.1)⁻¹ * fnS ^ j.1).1).toAdd =
        ((((j.1 : ℤ) - (i.1 : ℤ)) * ((nP * mH : ℕ+) : ℤ) : ℤ) : ZH) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow, fnS, map_mul, map_inv, map_pow, toAdd_mul,
        toAdd_inv, toAdd_pow, df, ← hmH, nsmul_eq_mul, PNat.mul_coe, Nat.cast_mul]; push_cast; ring
    have hcast : ((((j.1 : ℤ) - (i.1 : ℤ)) * ((nP * mH : ℕ+) : ℤ) : ℤ) :
        ZMod ((nP * (nP * mH) : ℕ+) : ℕ)) = 0 := by
      rw [show nP * (nP * mH) = nP * nP * mH from PNat.eq (by simp [mul_assoc])]
      exact (congrArg (fun z : ZH => z.1 (nP * nP * mH)) hdz).symm.trans hmem
    exact finEq (zdvd hcast)
  · obtain ⟨w, hw⟩ := (zm (nP * mH) (d q.out.1).toAdd).mp ((hS₁d _).mp ⟨q.out.1, q.out.2, rfl⟩)
    obtain ⟨i, u, hu⟩ := zdecomp nP w
    refine ⟨i, ?_⟩
    rw [← out_eq' q]; apply QuotientGroup.eq.mpr; rw [hTmem]
    have hcalc : (d ((fnS ^ i.1)⁻¹ * q.out).1).toAdd = ((nP * nP * mH : ℕ+) : ℕ) • u := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow, fnS, map_mul, map_inv, map_pow, toAdd_mul,
        toAdd_inv, toAdd_pow, df, ← hmH, ← hw, hu, nsmul_eq_mul, PNat.mul_coe, Nat.cast_mul]; ring
    rw [hcalc]; exact (zm (nP * nP * mH) _).mpr ⟨u, rfl⟩

lemma descentCore (A : Rep.{0} ℤ G) (d : G →* Multiplicative ZH) (v : B A (TG G) →+ ZH)
    {H J I L P S₁ T₁ : CS G}
    [(U H).FiniteIndex] [(U P).FiniteIndex] [(U S₁).FiniteIndex] [(U T₁).FiniteIndex]
    (hPJ : P ≤ J) (hJH : J ≤ H) (hIH : I ≤ H) (hLH : L ≤ H) (hLT₁ : L ≤ T₁) (hTS : T₁ ≤ S₁) (hS₁P : S₁ ≤ P)
    [(M H I).Normal] [(M H L).Normal] [(M S₁ T₁).Normal]
    [Finite (U H ⧸ M H J)] [Finite (U H ⧸ M H P)] [Finite (U I ⧸ M I L)]
    [Finite (U H ⧸ M H S₁)] [Fintype (U S₁ ⧸ M S₁ T₁)]
    (hIm : ∀ z, z ∈ U I ↔ z ∈ U H ∧ d z = 1)
    (hcomm : ∀ p : U H, p ∈ M H P → ∀ q : U H, q ∈ M H I → q * p * q⁻¹ * p⁻¹ ∈ M H L)
    {mH nP : ℕ+} (hmH : (mH : ℕ) = ((U H).map d).index)
    (hn : (nP : ℕ) = Nat.card (U H ⧸ M H P)) (hSTc : Nat.card (U S₁ ⧸ M S₁ T₁) = nP)
    (hdH : ∀ z : ZH, Multiplicative.ofAdd z ∈ (U H).map d ↔ z.1 mH = 0)
    (hT₁d : ∀ z : ZH, Multiplicative.ofAdd z ∈ (U T₁).map d ↔ z.1 (nP * nP * mH) = 0)
    {f : U H} (df : (d f.1).toAdd = (((U H).map d).index : ZH)) (hfnS : (f ^ (nP : ℕ)).1 ∈ U S₁)
    (hHS : Function.Bijective (fun p : (U I ⧸ M I L) × Fin (nP : ℕ) =>
      ((⟨p.1.out.1, hIH p.1.out.2⟩ * f ^ p.2.1 : U H) : U H ⧸ M H S₁)))
    (hSTg : ∀ q : U S₁ ⧸ M S₁ T₁, q ∈ zpowers ((⟨(f ^ (nP : ℕ)).1, hfnS⟩ : U S₁) : U S₁ ⧸ M S₁ T₁))
    (hfS : ∀ z : G, z ∈ U S₁ ↔ f.1 * z * f.1⁻¹ ∈ U S₁) (hfT : ∀ z : G, z ∈ U T₁ ↔ f.1 * z * f.1⁻¹ ∈ U T₁)
    (g : Fin 3 → U H) (hgI : ∀ i, g i ∈ M H I)
    (hgS : ∀ i z, z ∈ U S₁ ↔ (g i).1 * z * (g i).1⁻¹ ∈ U S₁)
    (hgT : ∀ i z, z ∈ U T₁ ↔ (g i).1 * z * (g i).1⁻¹ ∈ U T₁)
    (xS : B A S₁) (yS : Fin 3 → B A S₁)
    (hsurj : letI := finT S₁; letI := finT T₁
      ∀ a : B A S₁, wH A v S₁ a = 0 → ∃ b : B A T₁, tr A S₁ T₁ b.1 = a.1 ∧ wH A v T₁ b = 0)
    (hh1 : letI := finT T₁
      ∀ u : B A T₁, wH A v T₁ u = 0 → tr A S₁ T₁ u.1 = 0 →
        ∃ b : B A T₁, wH A v T₁ b = 0 ∧ A.ρ (f ^ (nP : ℕ)).1 b.1 - b.1 = u.1)
    (hxU : letI := finT S₁; wH A v S₁ xS = 0) (hyU : letI := finT S₁; ∀ i, wH A v S₁ (yS i) = 0)
    (star : A.ρ f.1 xS.1 - xS.1 = ∑ i, (A.ρ (g i).1 (yS i).1 - (yS i).1)) :
    ∃ b : B A J, tr A H J b.1 = tr A I L xS.1 := by
  have := finT S₁; have := finT T₁
  have hPH : P ≤ H := hPJ.trans hJH
  have hTH : T₁ ≤ H := (hTS.trans hS₁P).trans hPH
  let fnS : U S₁ := ⟨(f ^ (nP : ℕ)).1, hfnS⟩
  obtain ⟨xb, hxbN, hxbU⟩ := hsurj xS hxU
  choose yb hybN hybU using fun i => hsurj (yS i) (hyU i)
  have hact : ∀ (q : G) (hq : ∀ z, z ∈ U T₁ ↔ q * z * q⁻¹ ∈ U T₁) (u : B A T₁),
      wH A v T₁ u = 0 → ∃ u' : B A T₁, u'.1 = A.ρ q u.1 ∧ wH A v T₁ u' = 0 := fun q hq u hu => by
    obtain ⟨hm, hc⟩ := tC A (H := TG G) (J := T₁) (fun _ => Iff.rfl) hq u.2
    refine ⟨⟨A.ρ q u.1, hm⟩, rfl, ?_⟩
    have : trH A (TG G) T₁ ⟨A.ρ q u.1, hm⟩ = trH A (TG G) T₁ u := Subtype.ext (by
      change tr A (TG G) T₁ (A.ρ q u.1) = _; rw [← hc]; exact (tB A u.2) ⟨q, mem_top _⟩)
    change v (trH A (TG G) T₁ _) = 0; rw [this]; exact hu
  obtain ⟨fxb, hfxb, hfxbU⟩ := hact f.1 hfT xb hxbU
  choose gyb hgyb hgybU using fun i => hact (g i).1 (hgT i) (yb i) (hybU i)
  let zT : B A T₁ := (fxb - xb) - ∑ i, (gyb i - yb i)
  have hzV : zT.1 = (A.ρ f.1 xb.1 - xb.1) - ∑ i, (A.ρ (g i).1 (yb i).1 - (yb i).1) := by
    change (fxb.1 - xb.1) - (B A T₁).subtype (∑ i, (gyb i - yb i)) = _
    rw [hfxb, map_sum]; congr 1; exact sum_congr rfl fun i _ => congrArg (· - (yb i).1) (hgyb i)
  have hzU : wH A v T₁ zT = 0 := by
    simp only [zT, map_sub, map_sum, hfxbU, hxbU, hgybU, hybU, sub_self, sum_const_zero]
  have hzN : tr A S₁ T₁ zT.1 = 0 := by
    rw [hzV, tSub, tSub, tSum, ← (tC A hfS hfT xb.2).2, hxbN]
    have hs : ∑ i, tr A S₁ T₁ (A.ρ (g i).1 (yb i).1 - (yb i).1) = ∑ i, (A.ρ (g i).1 (yS i).1 - (yS i).1) :=
      sum_congr rfl fun i _ => by rw [tSub, ← (tC A (hgS i) (hgT i) (yb i).2).2, hybN i]
    rw [hs, star, sub_self]
  obtain ⟨wb, _, hwb⟩ := hh1 zT hzU hzN
  have hpc : ∀ {K : CS G}, (∀ z, z ∈ U K ↔ f.1 * z * f.1⁻¹ ∈ U K) →
      ∀ k z, z ∈ U K ↔ f.1 ^ k * z * (f.1 ^ k)⁻¹ ∈ U K := fun hK k => by
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z; rw [pow_succ', mul_inv_rev, show f.1 * f.1 ^ k * z * ((f.1 ^ k)⁻¹ * f.1⁻¹) =
        f.1 * (f.1 ^ k * z * (f.1 ^ k)⁻¹) * f.1⁻¹ by group, ← hK, ← ih]
  let pS : A.V := ∑ k : Fin (nP : ℕ), A.ρ (f.1 ^ k.1) wb.1
  have hpB : pS ∈ B A T₁ := (B A T₁).sum_mem fun k _ => (tC A (hpc hfS k.1) (hpc hfT k.1) wb.2).1
  let w : A.V := xb.1 - pS
  have hwB : w ∈ B A T₁ := (B A T₁).sub_mem xb.2 hpB
  have htel : A.ρ f.1 pS - pS = A.ρ (f.1 ^ (nP : ℕ)) wb.1 - wb.1 := by
    simp only [pS, map_sum, aM]
    rw [show ∑ k : Fin (nP : ℕ), A.ρ (f.1 * f.1 ^ k.1) wb.1 = ∑ k ∈ range nP, A.ρ (f.1 ^ (k + 1)) wb.1 by
        rw [← Fin.sum_univ_eq_sum_range]; exact sum_congr rfl fun k _ => by rw [pow_succ'],
      Fin.sum_univ_eq_sum_range (fun k => A.ρ (f.1 ^ k) wb.1), ← sum_sub_distrib,
      sum_range_sub (fun k => A.ρ (f.1 ^ k) wb.1)]; simp
  have hwStar : A.ρ f.1 w - w = ∑ i, (A.ρ (g i).1 (yb i).1 - (yb i).1) := by
    rw [show A.ρ f.1 w - w = (A.ρ f.1 xb.1 - xb.1) - (A.ρ f.1 pS - pS) by simp only [w, map_sub]; abel,
      htel, show A.ρ (f.1 ^ (nP : ℕ)) wb.1 - wb.1 = zT.1 by simpa using hwb, hzV]; abel
  let c : A.V := tr A I L w
  have hcI : c ∈ B A I := tB A (fun l => hwB ⟨l.1, hLT₁ l.2⟩)
  have hcn : ∀ {K : CS G}, K ≤ H → (M H K).Normal → ∀ (q : U H) z, z ∈ U K ↔ q.1 * z * q.1⁻¹ ∈ U K :=
    fun hKH hKN q z => ⟨fun hz => hKN.conj_mem ⟨z, hKH hz⟩ hz q, fun hz =>
      (show q⁻¹.1 * (q.1 * z * q.1⁻¹) * q⁻¹⁻¹.1 = z by simp; group) ▸ hKN.conj_mem ⟨_, hKH hz⟩ hz q⁻¹⟩
  have hfI := hcn hIH inferInstance f
  have hfL := hcn hLH inferInstance f
  have hcf : A.ρ f.1 c = c := by
    rw [← sub_eq_zero, (tC A hfI hfL (fun l => hwB ⟨l.1, hLT₁ l.2⟩)).2, ← tSub, hwStar, tSum]
    refine sum_eq_zero fun i _ => ?_
    have hfix : A.ρ (g i).1 (tr A I L (yb i).1) = tr A I L (yb i).1 :=
      (tB A (fun l => (yb i).2 ⟨l.1, hLT₁ l.2⟩)) ⟨(g i).1, hgI i⟩
    rw [tSub, ← (tC A (hcn hIH inferInstance (g i)) (hcn hLH inferInstance (g i))
      (fun l => (yb i).2 ⟨l.1, hLT₁ l.2⟩)).2, hfix, sub_self]
  have hcT : c ∈ B A T₁ := fun t => by
    have := Fintype.ofFinite (U I ⧸ M I L)
    simp only [c, tS, map_sum]
    refine sum_congr rfl fun q _ => ?_
    have hLN : (M H L).Normal := inferInstance
    have h3 : t.1⁻¹ * (q.out.1⁻¹ * t.1 * q.out.1) ∈ U L := by
      have hi := hcomm ⟨t.1, hTH t.2⟩ (hS₁P (hTS t.2)) ⟨q.out.1⁻¹, (U H).inv_mem (hIH q.out.2)⟩ ((U I).inv_mem q.out.2)
      exact (show (⟨t.1⁻¹, (U H).inv_mem (hTH t.2)⟩ * ⟨_, hLH hi⟩ *
        ⟨t.1⁻¹, (U H).inv_mem (hTH t.2)⟩⁻¹ : U H).1 = t.1⁻¹ * (q.out.1⁻¹ * t.1 * q.out.1) by simp [mul_assoc]) ▸
        hLN.conj_mem ⟨_, hLH hi⟩ hi ⟨t.1⁻¹, (U H).inv_mem (hTH t.2)⟩
    have hqt : q.out.1⁻¹ * t.1 * q.out.1 ∈ U T₁ := by
      rw [show q.out.1⁻¹ * t.1 * q.out.1 = t.1 * (t.1⁻¹ * (q.out.1⁻¹ * t.1 * q.out.1)) by group]
      exact (U T₁).mul_mem t.2 (hLT₁ h3)
    have hwfix : A.ρ (q.out.1⁻¹ * t.1 * q.out.1) w = w := hwB ⟨_, hqt⟩
    calc A.ρ t.1 (A.ρ q.out.1 w) = A.ρ q.out.1 (A.ρ (q.out.1⁻¹ * t.1 * q.out.1) w) := by rw [aM, aM]; congr 1; group
      _ = A.ρ q.out.1 w := by rw [hwfix]
  have hcH : c ∈ B A H := fun h => by
    obtain ⟨u, hu⟩ := (zm mH (d h.1).toAdd).mp ((hdH _).mp ⟨h.1, h.2, rfl⟩)
    obtain ⟨k, v₀, hv₀⟩ := zdecomp (nP * nP) u
    obtain ⟨t, htT, hdt⟩ := (hT₁d (((nP * nP * mH : ℕ+) : ℕ) • v₀)).mpr ((zm (nP * nP * mH) _).mpr ⟨v₀, rfl⟩)
    have hqI : h.1 * (f.1 ^ k.1)⁻¹ * t⁻¹ ∈ U I := (hIm _).mpr
      ⟨(U H).mul_mem ((U H).mul_mem h.2 ((U H).inv_mem ((U H).pow_mem f.2 k.1))) ((U H).inv_mem (hTH htT)),
       Multiplicative.toAdd.injective (by
         simp only [map_mul, map_inv, map_pow, toAdd_mul, toAdd_inv, toAdd_pow, toAdd_one,
           df, ← hmH, hdt, ← hu, toAdd_ofAdd, hv₀, nsmul_eq_mul, PNat.mul_coe, Nat.cast_mul]; ring)⟩
    have hfk : ∀ m : ℕ, A.ρ (f.1 ^ m) c = c := fun m => by
      induction m with | zero => simp | succ m ih => rw [pow_succ', ← aM, ih, hcf]
    have ht_c : A.ρ t c = c := hcT ⟨t, htT⟩
    have hq_c : A.ρ (h.1 * (f.1 ^ k.1)⁻¹ * t⁻¹) c = c := hcI ⟨_, hqI⟩
    change A.ρ h.1 c = c
    calc A.ρ h.1 c = A.ρ ((h.1 * (f.1 ^ k.1)⁻¹ * t⁻¹) * (t * f.1 ^ k.1)) c := by congr 1; group
      _ = A.ρ (h.1 * (f.1 ^ k.1)⁻¹ * t⁻¹) (A.ρ t (A.ρ (f.1 ^ k.1) c)) := by rw [aM, aM]; congr 1; group
      _ = c := by rw [hfk, ht_c, hq_c]
  let yS₀ : A.V := tr A S₁ T₁ wb.1
  have hyB : yS₀ ∈ B A S₁ := tB A wb.2
  have htrw : tr A S₁ T₁ w = xS.1 - ∑ k : Fin (nP : ℕ), A.ρ (f.1 ^ k.1) yS₀ := by
    rw [show w = xb.1 - pS from rfl, tSub, hxbN, tSum]
    congr 1; exact sum_congr rfl fun k _ => (tC A (hpc hfS k.1) (hpc hfT k.1) wb.2).2.symm
  have hLHS : tr A I L (tr A S₁ T₁ w) = (nP : ℕ) • c := by
    rw [tCyc A fnS hSTg hwB, hSTc, tSum]
    simp_rw [show ∀ i : Fin (nP : ℕ), tr A I L (A.ρ (fnS.1 ^ i.1) w) = c from fun i => by
      rw [show fnS.1 ^ i.1 = f.1 ^ ((nP : ℕ) * i.1) by simp [fnS, pow_mul],
        ← (tC A (hpc hfI _) (hpc hfL _) (fun l => hwB ⟨l.1, hLT₁ l.2⟩)).2]
      exact hcH ⟨_, (U H).pow_mem f.2 _⟩]
    simp
  have hRHS : tr A I L (∑ k : Fin (nP : ℕ), A.ρ (f.1 ^ k.1) yS₀) = tr A H S₁ yS₀ := by
    have := Fintype.ofFinite (U I ⧸ M I L); have := Fintype.ofFinite (U H ⧸ M H S₁)
    let e := Equiv.ofBijective _ hHS
    rw [tS, tS]; simp_rw [map_sum, aM]; rw [← sum_product']
    exact (sum_congr rfl fun p _ => aCos A hyB (x := ⟨p.1.out.1, hIH p.1.out.2⟩ * f ^ p.2.1) (y := (e p).out)
      (by rw [out_eq']; rfl)).trans (e.sum_comp fun r : U H ⧸ M H S₁ => A.ρ r.out.1 yS₀)
  have hkey : tr A I L xS.1 = tr A H S₁ yS₀ + (nP : ℕ) • c := by
    have : (nP : ℕ) • c = tr A I L xS.1 - tr A H S₁ yS₀ := by rw [← hLHS, ← hRHS, htrw, tSub]
    rw [this]; abel
  have : Finite (U P ⧸ M P S₁) := finRel
  have : Finite (U J ⧸ M J P) := finRel
  let yP : A.V := tr A P S₁ yS₀ + c
  have hyPB : yP ∈ B A P := (B A P).add_mem (tB A hyB) (fun p => hcH ⟨p.1, hPH p.2⟩)
  exact ⟨⟨tr A J P yP, tB A hyPB⟩, by
    rw [tT A hPJ hJH hyPB, tAdd, tT A hS₁P hPH hyB, tOfB A hcH, ← hn, ← hkey]⟩

lemma normCore (H K₀ : CS G) [(U H).FiniteIndex] [(U K₀).FiniteIndex] :
    ∃ P : CS G, P ≤ K₀ ∧ P ≤ H ∧ (M H P).Normal ∧ Finite (U H ⧸ M H P) ∧ (U P).FiniteIndex ∧
      ∀ L : CS G, L ≤ K₀ → L ≤ H → (M H L).Normal → L ≤ P := by
  have : Finite (U H ⧸ M H K₀) := finRel
  have : (M H K₀).FiniteIndex := finiteIndex_of_finite_quotient
  let P₀ := (M H K₀).normalCore
  have hcl : IsClosed (P₀ : Set (U H)) := by
    have heq : (P₀ : Set (U H)) = ⋂ h : U H, (fun z : U H => h⁻¹ * z * h) ⁻¹' (M H K₀ : Set (U H)) := by
      ext z
      simp only [Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe, P₀, normalCore_eq_ker,
        MonoidHom.mem_ker, Equiv.ext_iff, MulAction.toPermHom_apply, MulAction.toPerm_apply]
      exact ⟨fun hz h => by
          rw [show h⁻¹ * z * h = ((z * h)⁻¹ * h)⁻¹ by group]
          exact (M H K₀).inv_mem (QuotientGroup.eq.mp (hz h)),
        fun hz q => Quotient.inductionOn' q fun h => by
          change ((z * h : U H) : U H ⧸ M H K₀) = h
          apply QuotientGroup.eq.mpr
          rw [show (z * h)⁻¹ * h = (h⁻¹ * z * h)⁻¹ by group]; exact (M H K₀).inv_mem (hz h)⟩
    exact heq ▸ isClosed_iInter fun _ => (K₀.isClosed'.preimage continuous_subtype_val).preimage
      ((continuous_const.mul continuous_id).mul continuous_const)
  let P : CS G := ⟨P₀.map (U H).subtype, H.isClosed'.isClosedEmbedding_subtypeVal.isClosedMap _ hcl⟩
  have hPH : P ≤ H := by rintro _ ⟨z, _, rfl⟩; exact z.2
  have hMP : M H P = P₀ := by ext z; change z.1 ∈ P₀.map (U H).subtype ↔ z ∈ P₀; simp
  have : (M H P).FiniteIndex := hMP.symm ▸ inferInstance
  have hPf : Finite (U H ⧸ M H P) := finite_quotient_of_finiteIndex
  exact ⟨P, by rintro _ ⟨z, hz, rfl⟩; exact (M H K₀).normalCore_le hz, hPH,
    hMP.symm ▸ (M H K₀).normalCore_normal, hPf, fiRel hPH,
    fun L hLK hLH hLN z hz => ⟨⟨z, hLH hz⟩, (normal_le_normalCore (H := M H K₀) (N := M H L)).mpr
      (fun _ hw => hLK hw) hz, rfl⟩⟩

lemma frobPair {d : G →* Multiplicative ZH} (hd : Continuous d)
    {H L P : CS G} (hLP : L ≤ P) (hPH : P ≤ H) [(M H L).Normal] (hPk : U P ⊓ d.ker = U L)
    {mH : ℕ+} (hmH : (mH : ℕ) = ((U H).map d).index)
    {f : U H} (df : (d f.1).toAdd = (((U H).map d).index : ZH))
    (nP : ℕ+) (hfnP : f ^ (nP : ℕ) ∈ M H P) :
    ∃ S₁ T₁ : CS G, L ≤ S₁ ∧ S₁ ≤ P ∧ U S₁ ⊓ d.ker = U L ∧ (f ^ (nP : ℕ)).1 ∈ U S₁ ∧
      (∀ z : ZH, Multiplicative.ofAdd z ∈ (U S₁).map d ↔ z.1 (nP * mH) = 0) ∧
      ((U S₁).map d).index = (nP : ℕ) * ((U H).map d).index ∧
      (∀ q : U H, q * f ^ (nP : ℕ) * q⁻¹ * (f ^ (nP : ℕ))⁻¹ ∈ M H L →
        ∀ z : G, z ∈ U S₁ ↔ q.1 * z * q.1⁻¹ ∈ U S₁) ∧
      L ≤ T₁ ∧ T₁ ≤ S₁ ∧
      (∀ z : ZH, Multiplicative.ofAdd z ∈ (U T₁).map d ↔ z.1 (nP * nP * mH) = 0) ∧
      ((U T₁).map d).index = ((nP * nP : ℕ+) : ℕ) * ((U H).map d).index ∧
      (∀ q : U H, q * f ^ ((nP * nP : ℕ+) : ℕ) * q⁻¹ * (f ^ ((nP * nP : ℕ+) : ℕ))⁻¹ ∈ M H L →
        ∀ z : G, z ∈ U T₁ ↔ q.1 * z * q.1⁻¹ ∈ U T₁) := by
  have hfn2 : f ^ ((nP * nP : ℕ+) : ℕ) ∈ M H P :=
    (show (f ^ (nP : ℕ)) ^ (nP : ℕ) = _ by rw [← pow_mul]) ▸ (M H P).pow_mem hfnP nP
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := frobProps hd hLP hPH hPk hmH df nP hfnP
  obtain ⟨h8, _, _, _, h9, h10, h11⟩ := frobProps hd hLP hPH hPk hmH df (nP * nP) hfn2
  have hTS : frobSub H L f (nP * nP) ≤ frobSub H L f nP := by
    rintro _ ⟨z, hz, rfl⟩
    let π := mk' (M H L)
    have hsub : (zpowers (π (f ^ ((nP * nP : ℕ+) : ℕ)))).topologicalClosure ≤
        (zpowers (π (f ^ (nP : ℕ)))).topologicalClosure :=
      topologicalClosure_minimal _ (zpowers_le.mpr (by
        rw [show π (f ^ ((nP * nP : ℕ+) : ℕ)) = (π (f ^ (nP : ℕ))) ^ (nP : ℕ) by rw [← map_pow, ← pow_mul]; rfl]
        exact subset_closure ((zpowers _).pow_mem (mem_zpowers _) nP))) isClosed_closure
    exact ⟨z, hsub hz, rfl⟩
  exact ⟨frobSub H L f nP, frobSub H L f (nP * nP), h1, h2, h3, h4, h5, h6, h7, h8, hTS, h9, h10, h11⟩

lemma solAux (A : Rep.{0} ℤ G) (d : G →* Multiplicative ZH) (v : B A (TG G) →+ ZH)
    (hd : Continuous d) (ds : Function.Surjective d) (vi : ∀ m : ℤ, (m : ZH) ∈ v.range)
    (vr : ∀ (H : CS G) [(U H).FiniteIndex] (z : ZH),
      (∃ (a : B A (TG G)) (b : B A H), tr A (TG G) H b.1 = a.1 ∧ v a = z) ↔ ∃ a, ((U H).map d).index • v a = z)
    (cf : ∀ (H J : CS G) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
      [IsCyclic (U H ⧸ M H J)], let P := (Rep.res (U H).subtype A).quotientToInvariants (M H J)
      Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ M H J) ∧ Subsingleton (tateCohomology P (-1)))
    (H J I L : CS G) [(U H).FiniteIndex] (hJH : J ≤ H) [(M H J).Normal] [Finite (U H ⧸ M H J)]
    (hI : U I = U H ⊓ d.ker) (hL : U L = U J ⊓ d.ker)
    (f : U H) (g : Fin 3 → U H) (x : A.V) (y : Fin 3 → A.V)
    (df : (d f.1).toAdd = (((U H).map d).index : ZH)) (dg : ∀ i, d (g i).1 = 1)
    (ux : ∃ F : CS G, L ≤ F ∧ F ≤ H ∧ (U F).FiniteIndex ∧
      ∃ (w : B A F) (a : B A (TG G)), w.1 = x ∧ tr A (TG G) F x = a.1 ∧ v a = 0)
    (uy : ∀ i, ∃ F : CS G, L ≤ F ∧ F ≤ H ∧ (U F).FiniteIndex ∧
      ∃ (w : B A F) (a : B A (TG G)), w.1 = y i ∧ tr A (TG G) F (y i) = a.1 ∧ v a = 0)
    (star : A.ρ f.1 x - x = ∑ i, (A.ρ (g i).1 (y i) - y i)) :
    ∃ b : B A J, tr A H J b.1 = tr A I L x := by
  have hJN : (M H J).Normal := inferInstance
  have : (U J).FiniteIndex := fiRel hJH
  rcases ux with ⟨Fx, hLFx, _, hFxfi, wx, ax, rfl, htrFx, hvax⟩
  choose Fy hLFy _ hFyfi wy ay hwy htrFy hvay using uy
  let K1 : CS G := ⟨U J ⊓ U Fx, J.isClosed'.inter Fx.isClosed'⟩
  let K2 : CS G := ⟨U K1 ⊓ U (Fy 0), K1.isClosed'.inter (Fy 0).isClosed'⟩
  let K3 : CS G := ⟨U K2 ⊓ U (Fy 1), K2.isClosed'.inter (Fy 1).isClosed'⟩
  let K₀ : CS G := ⟨U K3 ⊓ U (Fy 2), K3.isClosed'.inter (Fy 2).isClosed'⟩
  have : (U K1).FiniteIndex := fiInf J Fx
  have : (U K2).FiniteIndex := fiInf K1 (Fy 0)
  have : (U K3).FiniteIndex := fiInf K2 (Fy 1)
  have : (U K₀).FiniteIndex := fiInf K3 (Fy 2)
  obtain ⟨P, hPK, hPH, hPN, hPf, hPfi, hPm⟩ := normCore H K₀
  have hPJ : P ≤ J := fun _ h => (hPK h).1.1.1.1
  have hPFx : P ≤ Fx := fun _ h => (hPK h).1.1.1.2
  have hPFy : ∀ i : Fin 3, P ≤ Fy i := fun i _ h => by
    fin_cases i; exact (hPK h).1.1.2; exact (hPK h).1.2; exact (hPK h).2
  have hLH : L ≤ H := fun _ hz => hJH (hL.le hz).1
  have hIm : ∀ z, z ∈ U I ↔ z ∈ U H ∧ d z = 1 := fun z => by rw [hI]; rfl
  have hLm : ∀ z, z ∈ U L ↔ z ∈ U J ∧ d z = 1 := fun z => by rw [hL]; rfl
  have hLN : (M H L).Normal := ⟨fun l hl h => by
    change (h * l * h⁻¹).1 ∈ U L; rw [hLm]
    have := (hLm l.1).mp hl; exact ⟨hJN.conj_mem l this.1 h, by simp [this.2]⟩⟩
  have hLP : L ≤ P := hPm L (fun _ hz => ⟨⟨⟨⟨(hL.le hz).1, hLFx hz⟩, hLFy 0 hz⟩, hLFy 1 hz⟩, hLFy 2 hz⟩) hLH hLN
  have hIH : I ≤ H := fun _ hz => ((hIm _).mp hz).1
  have hIN : (M H I).Normal := ⟨fun a ha h => (hIm _).mpr ⟨(h * a * h⁻¹).2, by simp [((hIm a.1).mp ha).2]⟩⟩
  have hPk : U P ⊓ d.ker = U L :=
    le_antisymm (fun _ ⟨h1, h2⟩ => (hLm _).mpr ⟨hPJ h1, h2⟩) (fun _ h => ⟨hLP h, ((hLm _).mp h).2⟩)
  have hcomm : ∀ p : U H, p ∈ M H P → ∀ q : U H, q ∈ M H I → q * p * q⁻¹ * p⁻¹ ∈ M H L := fun p hp q _ => by
    change (q * p * q⁻¹ * p⁻¹).1 ∈ U L; rw [← hPk]
    exact ⟨(M H P).mul_mem (hPN.conj_mem p hp q) ((M H P).inv_mem hp), by simp⟩
  have : ((U H).map d).FiniteIndex := by
    have : Finite (G ⧸ U H) := finite_quotient_of_finiteIndex
    let ψ : G ⧸ U H → Multiplicative ZH ⧸ (U H).map d :=
      Quotient.lift (fun x => (d x : Multiplicative ZH ⧸ (U H).map d)) fun x y h =>
        QuotientGroup.eq.mpr (by rw [← map_inv, ← map_mul]; exact ⟨x⁻¹ * y, leftRel_apply.mp h, rfl⟩)
    have : Finite (Multiplicative ZH ⧸ (U H).map d) :=
      Finite.of_surjective ψ fun q => Quotient.inductionOn' q fun y => by obtain ⟨x, rfl⟩ := ds y; exact ⟨x, rfl⟩
    exact finiteIndex_of_finite_quotient
  obtain ⟨mH, hmH, hdH⟩ := zK ((U H).map d)
  obtain ⟨nP, hn⟩ : ∃ nP : ℕ+, (nP : ℕ) = Nat.card (U H ⧸ M H P) := ⟨⟨_, Nat.card_pos⟩, rfl⟩
  have hfnP : f ^ (nP : ℕ) ∈ M H P := by
    have := Fintype.ofFinite (U H ⧸ M H P)
    have h1 : (f : U H ⧸ M H P) ^ (nP : ℕ) = 1 := by rw [hn, Nat.card_eq_fintype_card, pow_card_eq_one]
    exact (eq_one_iff _).mp (by simpa [map_pow] using h1)
  have hfn2 : f ^ ((nP * nP : ℕ+) : ℕ) ∈ M H P :=
    (show (f ^ (nP : ℕ)) ^ (nP : ℕ) = _ by rw [← pow_mul]) ▸ (M H P).pow_mem hfnP nP
  obtain ⟨S₁, T₁, hLS, hSP, hSk, hfnS, hSd, hSi, hSc, hLT, hTS, hTd, hTi, hTc⟩ :=
    frobPair hd hLP hPH hPk hmH df nP hfnP
  have hSH : S₁ ≤ H := hSP.trans hPH
  have : Finite (U I ⧸ M I L) := by
    let ι : U I ⧸ M I L → U H ⧸ M H J :=
      Quotient.lift (fun a : U I => (⟨a.1, hIH a.2⟩ : U H)) fun a b h => by
        apply QuotientGroup.eq.mpr
        have hh : a⁻¹ * b ∈ M I L := leftRel_apply.mp h
        exact ((hLm _).mp hh).1
    exact Finite.of_injective ι fun q₁ q₂ => Quotient.inductionOn₂' q₁ q₂ fun a b h => by
      apply QuotientGroup.eq.mpr; change a.1⁻¹ * b.1 ∈ U L; rw [hLm]
      have hh : (⟨a.1, hIH a.2⟩ : U H)⁻¹ * ⟨b.1, hIH b.2⟩ ∈ M H J := QuotientGroup.eq.mp h
      exact ⟨hh, by simp [((hIm a.1).mp a.2).2, ((hIm b.1).mp b.2).2]⟩
  obtain ⟨hHS, hTN, hST⟩ := frobBij hIH hLH hLS hLT hTS hSH hIm hSk hmH hdH df hfnS hSd hTd
  let fnS : U S₁ := ⟨(f ^ (nP : ℕ)).1, hfnS⟩
  have : Finite (U H ⧸ M H S₁) := Finite.of_equiv _ (Equiv.ofBijective _ hHS)
  have : (U S₁).FiniteIndex := fiRel hSH
  obtain ⟨_⟩ : Nonempty (Fintype (U S₁ ⧸ M S₁ T₁)) := ⟨Fintype.ofEquiv _ (Equiv.ofBijective _ hST)⟩
  have : (U T₁).FiniteIndex := fiRel hTS
  have hSTc : Nat.card (U S₁ ⧸ M S₁ T₁) = nP := by
    rw [← Nat.card_congr (Equiv.ofBijective _ hST), Nat.card_eq_fintype_card, Fintype.card_fin]
  have hSTg : ∀ q : U S₁ ⧸ M S₁ T₁, q ∈ zpowers (fnS : U S₁ ⧸ M S₁ T₁) := fun q => by
    obtain ⟨i, rfl⟩ := hST.2 q
    exact ⟨(i.1 : ℤ), by
      change (fnS : U S₁ ⧸ M S₁ T₁) ^ (i.1 : ℤ) = ((fnS ^ i.1 : U S₁) : U S₁ ⧸ M S₁ T₁)
      rw [zpow_natCast, mk_pow]⟩
  have : IsCyclic (U S₁ ⧸ M S₁ T₁) := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨fnS, eq_top_iff.mpr fun q _ => hSTg q⟩
  obtain ⟨hcf0, hcf1⟩ := cf S₁ T₁ hTS
  obtain ⟨hsurj, hh1⟩ := unramUnit A d v vi vr hTS fnS hSTg
    (by rw [hSi, ← hmH]; exact mul_pos nP.pos mH.pos) (by rw [hTi, hSi, hSTc]; simp [mul_assoc]) hcf0 hcf1
  have hfc : ∀ k : ℕ, f * f ^ k * f⁻¹ * (f ^ k)⁻¹ ∈ M H L := fun k => by
    rw [← pow_succ', pow_succ, mul_inv_cancel_right, mul_inv_cancel]; exact (M H L).one_mem
  have hgI : ∀ i, g i ∈ M H I := fun i => (hIm (g i).1).mpr ⟨(g i).2, dg i⟩
  have := finT S₁
  have uDesc : ∀ {F : CS G} [(U F).FiniteIndex], S₁ ≤ F → ∀ (wF : B A F) (aF : B A (TG G)),
      tr A (TG G) F wF.1 = aF.1 → v aF = 0 →
      ∃ wS : B A S₁, wS.1 = wF.1 ∧ wH A v S₁ wS = 0 := fun {F} _ hSF wF aF htr hva => by
    have := finT F; have : Finite (U F ⧸ M F S₁) := finRel
    refine ⟨⟨wF.1, fun s => wF.2 ⟨s.1, hSF s.2⟩⟩, rfl, ?_⟩
    have h1 : tr A (TG G) S₁ wF.1 = Nat.card (U F ⧸ M F S₁) • aF.1 := by
      rw [← tT A (H := TG G) hSF (fun _ _ => mem_top _) (fun s => wF.2 ⟨s.1, hSF s.2⟩), tOfB A wF.2, ← htr]
      have := Fintype.ofFinite (U (TG G) ⧸ M (TG G) F); simp [tS, map_nsmul, smul_sum]
    change v (trH A (TG G) S₁ _) = 0
    rw [show trH A (TG G) S₁ ⟨wF.1, fun s => wF.2 ⟨s.1, hSF s.2⟩⟩ = Nat.card (U F ⧸ M F S₁) • aF from Subtype.ext h1,
      map_nsmul, hva, smul_zero]
  obtain ⟨xS, hxS, hxU⟩ := uDesc (hSP.trans hPFx) wx ax htrFx hvax
  have hyS_ex : ∀ i : Fin 3, ∃ yS : B A S₁, yS.1 = y i ∧ wH A v S₁ yS = 0 := fun i => by
    have := hFyfi i
    obtain ⟨yS, h1, h2⟩ := uDesc (hSP.trans (hPFy i)) (wy i) (ay i) (hwy i ▸ htrFy i) (hvay i)
    exact ⟨yS, h1.trans (hwy i), h2⟩
  choose yS hyS hyU using hyS_ex
  obtain ⟨b, hb⟩ := descentCore A d v hPJ hJH hIH hLH hLT hTS hSP hIm hcomm hmH hn hSTc hdH hTd
    df hfnS hHS hSTg (hSc f (hfc _)) (hTc f (hfc _)) g hgI
    (fun i => hSc (g i) (hcomm _ hfnP _ (hgI i))) (fun i => hTc (g i) (hcomm _ hfn2 _ (hgI i)))
    xS yS hsurj hh1 hxU hyU (by simpa [hxS, hyS] using star)
  exact ⟨b, hb.trans (congrArg (tr A I L) hxS)⟩

end FrobSubgroups
end Impl

theorem sol :
  ∀ (G : ProfiniteGrp) (A : Rep ℤ G),
  let S := ClosedSubgroup G
  let U := fun H : S => H.toSubgroup
  let T : S := ⟨⊤, isClosed_univ⟩
  let M := fun H J : S => (U J).subgroupOf (U H)
  letI : Module ℤ A.V := A.hV2
  let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let tr := fun (H J : S) (b : A.V) => ∑ᶠ q : U H ⧸ M H J, A.ρ q.out.val b
  let Z := (Int.castRingHom (∀ n : ℕ+, ZMod (n : ℕ))).range.topologicalClosure
  ∀ (d : G →* Multiplicative Z) (v : B T →+ Z), let e := fun H : S => ((U H).map d).index
  Continuous d → Function.Surjective d → (∀ m : ℤ, (m : Z) ∈ v.range) →
  (∀ (n : ℕ+) (x : B T), (v x).val n = 0 → ∃ y : B T, (n : ℕ) • v y = v x) →
  (∀ (H : S) [(U H).FiniteIndex] (z : Z), (∃ (a : B T) (b : B H), tr T H b.val = a.val ∧ v a = z) ↔ ∃ a, e H • v a = z) →
  (∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsCyclic (U H ⧸ M H J)], let P := (Rep.res (U H).subtype A).quotientToInvariants (M H J)
    Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ M H J) ∧ Subsingleton (tateCohomology P (-1))) →
  ∀ (H J I L : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Finite (U H ⧸ M H J)],
  U I = U H ⊓ d.ker → U L = U J ⊓ d.ker →
  let unit := fun x : A.V => ∃ F : S, L ≤ F ∧ F ≤ H ∧ (U F).FiniteIndex ∧
    ∃ (w : B F) (a : B T), w.val = x ∧ tr T F x = a.val ∧ v a = 0
  ∀ (f : U H) (g : Fin 3 → U H) (x : A.V) (y : Fin 3 → A.V),
  (d f.val).toAdd = (e H : Z) → (∀ i, d (g i).val = 1) → unit x → (∀ i, unit (y i)) →
  A.ρ f.val x - x = ∑ i, (A.ρ (g i).val (y i) - y i) →
  ∃ b : B J, tr H J b.val = tr I L x :=
  fun _ A d v hd ds vi _ vr cf H J I L _ hJH _ _ hI hL f g x y df dg ux uy star =>
    solAux A d v hd ds vi vr cf H J I L hJH hI hL f g x y df dg ux uy star

end OMA_TUNNELL_P2

theorem CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_case3Proof : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 :=
  OMA_TUNNELL_P2.sol


theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 :=
  OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.main CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_case1Proof CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_case2Proof CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_case3Proof
