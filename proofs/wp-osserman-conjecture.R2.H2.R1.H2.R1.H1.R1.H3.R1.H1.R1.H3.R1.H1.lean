import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
import Mathlib

/-
A continuous even rank-two tangent projection field on the unit sphere of R^8 has two continuous
odd orthonormal sections.

* Borsuk-Ulam (ported, see the notice below) and the seven octonionic linear fields exclude an even
  unit tangent field: the products of an even field with these fields form an odd map to R^7.
* A frame over the closed upper hemisphere comes from the contraction to the pole, by projection
  and Gram-Schmidt at each small step.
* On the equator the transition matrix is orthogonal with constant determinant. Its angle lifts to
  a real function (lift on a closed half of the equator, then reflection). A rotation by half the
  angle makes the frame even, odd, or of mixed parity. Only the odd case is possible.
-/
-- Credit: @bigdegenenergy
-- Borsuk-Ulam: Mario Ullrich, Lean-ContMeasurements (Apache 2.0), as adapted in the merged proof
-- of Erdos1087.erdos_1087.R2.H1.

/- Adapted for Lean 4.33.1 from Mario Ullrich, Lean-ContMeasurements, revision
 79a7bed5c4335dcef05ed8c2b5da0b7285e37c9c. Source modules GridSimplex, Tucker,
 and BorsukUlam (through borsukUlam_pi).
 https://github.com/mario-ullrich/Lean-ContMeasurements/tree/79a7bed5c4335dcef05ed8c2b5da0b7285e37c9c
 The Apache 2.0 license follows.
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      ''License'' shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      ''Licensor'' shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      ''Legal Entity'' shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      ''control'' means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      ''You'' (or ''Your'') shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      ''Source'' form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      ''Object'' form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      ''Work'' shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      ''Derivative Works'' shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      ''Contribution'' shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, ''submitted''
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as ''Not a Contribution.''

      ''Contributor'' shall mean Licensor and any individual or Legal Entity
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

      (d) If the Work includes a ''NOTICE'' text file as part of its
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
      Contributor provides its Contributions) on an ''AS IS'' BASIS,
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
      boilerplate notice, with the fields enclosed by brackets ''{}''
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same ''printed page'' as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

   Licensed under the Apache License, Version 2.0 (the ''License'');
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an ''AS IS'' BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

noncomputable section
/-
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Ullrich
-/

/-
# Simplices of the Kuhn triangulation of an integer grid

The cube `[-N, N]ⁿ` carries a standard triangulation, due to Kuhn and Freudenthal, whose
vertices are the integer points and whose simplices are described purely by the order
relation: a set of integer points spans a simplex exactly when it is a **chain** for the
coordinatewise order and any two of its points differ by at most one in every coordinate.
This file sets up that description and the elementary facts a combinatorial argument on
the triangulation needs.

Two quantities are attached to a simplex `s`.  A label `(i, true)` is a **sign** of `s`
when some vertex has positive `i`-th coordinate, and `(i, false)` when some vertex has
negative `i`-th coordinate; the **directions** of `s` are the coordinates occurring in its
signs.  Since all vertices of a simplex differ by at most one in each coordinate, a
simplex never carries both signs in the same coordinate, so it has as many signs as
directions.

A simplex therefore has at most one more vertex than it has directions, and the
counting argument below runs over the ways of adding one vertex without adding a sign
outside a prescribed set of labels.  There are two, except at the boundary of the cube,
where one of them leaves the grid.

## Main results

* `IsSimplex.not_mem_signs_negLabel` — a simplex lies in one closed orthant: its signs
  contain no pair of opposite labels.
* `IsSimplex.card_le_card_directions_succ` — a simplex has at most one more vertex than it
  has directions.  This is what makes the counting argument finite.
* `card_extensions_eq_one` — with one more vertex than directions, a simplex extends in
  exactly one way when one further label is allowed.
* `extensions_eq_empty` — with one more vertex than directions, a simplex does not extend
  at all when no further label is allowed.
* `card_extensions_eq_two`, `card_extensions_eq_one_of_isExtremal` — with as many vertices
  as directions, a simplex extends in exactly two ways, or in one when a coordinate sits
  at the boundary of the cube.
* `IsSimplex.neg`, `mem_signs_neg` — reflection in the origin maps simplices to simplices
  and reverses every sign.
-/

open Finset
open scoped Pointwise

namespace GridSimplex

variable {n N : ℕ} {s : Finset (Fin n → ℤ)}

/- ### The grid -/

/-- The integer points of the cube `[-N, N]ⁿ`. -/
def grid (n N : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N

/-- Membership in the grid, coordinatewise. -/
@[simp]
theorem mem_grid {v : Fin n → ℤ} :
    v ∈ grid n N ↔ ∀ i, -(N : ℤ) ≤ v i ∧ v i ≤ (N : ℤ) := by
  simp only [grid, Fintype.mem_piFinset, Finset.mem_Icc]

/-- The grid is symmetric under reflection in the origin. -/
theorem neg_mem_grid {v : Fin n → ℤ} (hv : v ∈ grid n N) : -v ∈ grid n N := by
  rw [mem_grid] at hv ⊢
  intro i
  have := hv i
  simp only [Pi.neg_apply]
  omega

/-- The origin belongs to the grid. -/
theorem zero_mem_grid : (0 : Fin n → ℤ) ∈ grid n N := by simp

/-- A grid point lies on the boundary of the cube when one of its coordinates is
extremal. -/
def IsBoundary (N : ℕ) (v : Fin n → ℤ) : Prop := ∃ i, v i = (N : ℤ) ∨ v i = -(N : ℤ)

abbrev Label (n : ℕ) := Fin n × Bool

/-- The opposite label. -/
def negLabel (p : Label n) : Label n := (p.1, !p.2)

/-- Reversing a label twice does nothing. -/
@[simp]
theorem negLabel_negLabel (p : Label n) : negLabel (negLabel p) = p := by
  simp [negLabel]

/-- Reversing a label keeps its coordinate. -/
@[simp]
theorem negLabel_fst (p : Label n) : (negLabel p).1 = p.1 := rfl

theorem mem_image_negLabel {t : Finset (Label n)} {p : Label n} :
    p ∈ t.image negLabel ↔ negLabel p ∈ t := by
  constructor
  · intro h
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
    rwa [negLabel_negLabel]
  · intro h
    exact Finset.mem_image.2 ⟨negLabel p, h, negLabel_negLabel p⟩

/- ### Simplices -/

/-- A simplex of the Kuhn triangulation of the grid: a nonempty set of grid points that is
a chain for the coordinatewise order and whose points differ by at most one in every
coordinate.

These are exactly the faces of the triangulation; a top-dimensional one is a chain
`v < v + e_{i₁} < v + e_{i₁} + e_{i₂} < …`. -/
structure IsSimplex (N : ℕ) (s : Finset (Fin n → ℤ)) : Prop where
  /-- A simplex has a vertex. -/
  nonempty : s.Nonempty
  /-- Its vertices are grid points. -/
  subset_grid : s ⊆ grid n N
  /-- Its vertices are comparable. -/
  chain : IsChain (· ≤ ·) (s : Set (Fin n → ℤ))
  /-- Its vertices differ by at most one in every coordinate. -/
  sub_le_one : ∀ x ∈ s, ∀ y ∈ s, ∀ i, y i - x i ≤ 1

/-- A simplex lies in one closed orthant: no coordinate is positive at one vertex and
negative at another. -/
theorem IsSimplex.not_lt_zero_of_pos (hs : IsSimplex N s) {x y : Fin n → ℤ} (hx : x ∈ s)
    (hy : y ∈ s) {i : Fin n} (hxi : 0 < x i) : ¬ y i < 0 := by
  intro hyi
  have h := hs.sub_le_one y hy x hx i
  omega

/-- A nonempty subset of a simplex is a simplex. -/
theorem IsSimplex.subset {t : Finset (Fin n → ℤ)} (hs : IsSimplex N s) (hts : t ⊆ s)
    (ht : t.Nonempty) : IsSimplex N t where
  nonempty := ht
  subset_grid := hts.trans hs.subset_grid
  chain := hs.chain.mono (by exact_mod_cast hts)
  sub_le_one x hx y hy i := hs.sub_le_one x (hts hx) y (hts hy) i

/-- A single grid point is a simplex. -/
theorem isSimplex_singleton {v : Fin n → ℤ} (hv : v ∈ grid n N) :
    IsSimplex N ({v} : Finset (Fin n → ℤ)) where
  nonempty := Finset.singleton_nonempty v
  subset_grid := Finset.singleton_subset_iff.2 hv
  chain := by
    rintro x hx y hy hne
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
    exact absurd (hx.trans hy.symm) hne
  sub_le_one := by
    intro x hx y hy i
    rw [Finset.mem_singleton] at hx hy
    subst hx
    subst hy
    omega


/- ### Signs and directions -/

/-- The signs of `s`: the label `(i, true)` occurs when some vertex has positive `i`-th
coordinate, and `(i, false)` when some vertex has negative `i`-th coordinate. -/
def signs (s : Finset (Fin n → ℤ)) : Finset (Label n) :=
  Finset.univ.filter fun p => ∃ x ∈ s, if p.2 then 0 < x p.1 else x p.1 < 0

/-- The positive sign in a coordinate occurs when some vertex is positive there. -/
@[simp]
theorem mem_signs_true {i : Fin n} : (i, true) ∈ signs s ↔ ∃ x ∈ s, 0 < x i := by
  simp [signs]

/-- The negative sign in a coordinate occurs when some vertex is negative there. -/
@[simp]
theorem mem_signs_false {i : Fin n} : (i, false) ∈ signs s ↔ ∃ x ∈ s, x i < 0 := by
  simp [signs]

/-- The directions of `s`: the coordinates occurring in its signs. -/
def directions (s : Finset (Fin n → ℤ)) : Finset (Fin n) := (signs s).image Prod.fst

/-- A coordinate is a direction exactly when some vertex is nonzero there. -/
@[simp]
theorem mem_directions {i : Fin n} : i ∈ directions s ↔ ∃ x ∈ s, x i ≠ 0 := by
  constructor
  · intro hi
    obtain ⟨p, hp, hpi⟩ := Finset.mem_image.1 hi
    obtain ⟨j, b⟩ := p
    simp only at hpi
    subst hpi
    cases b
    · obtain ⟨x, hx, hxj⟩ := mem_signs_false.1 hp
      exact ⟨x, hx, by omega⟩
    · obtain ⟨x, hx, hxj⟩ := mem_signs_true.1 hp
      exact ⟨x, hx, by omega⟩
  · rintro ⟨x, hx, hxi⟩
    rcases lt_or_gt_of_ne hxi with h | h
    · exact Finset.mem_image.2 ⟨(i, false), mem_signs_false.2 ⟨x, hx, h⟩, rfl⟩
    · exact Finset.mem_image.2 ⟨(i, true), mem_signs_true.2 ⟨x, hx, h⟩, rfl⟩

/-- Signs of a subset are signs. -/
theorem signs_subset {t : Finset (Fin n → ℤ)} (hts : t ⊆ s) : signs t ⊆ signs s := by
  rintro ⟨i, b⟩ hp
  cases b
  · obtain ⟨x, hx, hxi⟩ := mem_signs_false.1 hp
    exact mem_signs_false.2 ⟨x, hts hx, hxi⟩
  · obtain ⟨x, hx, hxi⟩ := mem_signs_true.1 hp
    exact mem_signs_true.2 ⟨x, hts hx, hxi⟩

theorem IsSimplex.not_mem_signs_negLabel (hs : IsSimplex N s) {p : Label n}
    (hp : p ∈ signs s) : negLabel p ∉ signs s := by
  obtain ⟨i, b⟩ := p
  cases b
  · intro hq
    obtain ⟨x, hx, hxi⟩ := mem_signs_false.1 hp
    obtain ⟨y, hy, hyi⟩ := mem_signs_true.1 hq
    exact hs.not_lt_zero_of_pos hy hx hyi hxi
  · intro hq
    obtain ⟨x, hx, hxi⟩ := mem_signs_true.1 hp
    obtain ⟨y, hy, hyi⟩ := mem_signs_false.1 hq
    exact hs.not_lt_zero_of_pos hx hy hxi hyi

/-- On the signs of a simplex the coordinate determines the label, so a simplex has as many
signs as directions. -/
theorem IsSimplex.card_signs (hs : IsSimplex N s) :
    (signs s).card = (directions s).card := by
  refine (Finset.card_image_of_injOn ?_).symm
  rintro ⟨i, b⟩ hp ⟨j, c⟩ hq hij
  simp only at hij
  subst hij
  cases b <;> cases c
  · rfl
  · exact absurd hq (hs.not_mem_signs_negLabel hp)
  · exact absurd hq (hs.not_mem_signs_negLabel hp)
  · rfl

/-- The origin alone carries no sign. -/
@[simp]
theorem signs_singleton_zero : signs ({0} : Finset (Fin n → ℤ)) = ∅ := by
  ext p
  obtain ⟨i, c⟩ := p
  cases c
  · simp [mem_signs_false]
  · simp [mem_signs_true]

/-- The origin alone has no direction. -/
@[simp]
theorem directions_singleton_zero : directions ({0} : Finset (Fin n → ℤ)) = ∅ := by
  rw [directions, signs_singleton_zero, Finset.image_empty]

/-- A simplex with no direction and a single vertex is the origin alone. -/
theorem eq_singleton_zero (hs : IsSimplex N s) (h1 : s.card = 1)
    (hd : (directions s).card = 0) : s = {0} := by
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h1
  have hzero : ∀ i, x i = 0 := by
    intro i
    by_contra hcon
    have hmem : i ∈ directions ({x} : Finset (Fin n → ℤ)) :=
      mem_directions.2 ⟨x, Finset.mem_singleton_self x, hcon⟩
    rw [Finset.card_eq_zero.1 hd] at hmem
    exact absurd hmem (Finset.notMem_empty i)
  have : x = 0 := by
    ext i
    exact hzero i
  rw [this]


/- ### The least vertex -/

/-- A nonempty finite chain of integer vectors has a least element: the one of smallest
coordinate sum. -/
theorem exists_isLeast_of_isChain {t : Finset (Fin n → ℤ)} (ht : t.Nonempty)
    (hc : IsChain (· ≤ ·) (t : Set (Fin n → ℤ))) : ∃ a ∈ t, ∀ x ∈ t, a ≤ x := by
  obtain ⟨a, ha, hmin⟩ := t.exists_min_image (fun x => ∑ i, x i) ht
  refine ⟨a, ha, fun x hx => ?_⟩
  rcases eq_or_ne a x with rfl | hne
  · exact le_rfl
  · rcases hc ha hx hne with h | h
    · exact h
    · exfalso
      obtain ⟨j, hj⟩ := Function.ne_iff.1 (Ne.symm hne)
      have hlt : ∑ i, x i < ∑ i, a i :=
        Finset.sum_lt_sum (fun i _ => h i) ⟨j, Finset.mem_univ j, lt_of_le_of_ne (h j) hj⟩
      exact absurd (hmin x hx) (not_le.2 hlt)

/-- A nonempty finite chain of integer vectors has a greatest element. -/
theorem exists_isGreatest_of_isChain {t : Finset (Fin n → ℤ)} (ht : t.Nonempty)
    (hc : IsChain (· ≤ ·) (t : Set (Fin n → ℤ))) : ∃ b ∈ t, ∀ x ∈ t, x ≤ b := by
  obtain ⟨b, hb, hmax⟩ := t.exists_max_image (fun x => ∑ i, x i) ht
  refine ⟨b, hb, fun x hx => ?_⟩
  rcases eq_or_ne b x with rfl | hne
  · exact le_rfl
  · rcases hc hb hx hne with h | h
    · exfalso
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
      have hlt : ∑ i, b i < ∑ i, x i :=
        Finset.sum_lt_sum (fun i _ => h i) ⟨j, Finset.mem_univ j, lt_of_le_of_ne (h j) hj⟩
      exact absurd (hmax x hx) (not_le.2 hlt)
    · exact h

/-- A simplex has a least vertex. -/
theorem IsSimplex.exists_bot (hs : IsSimplex N s) : ∃ a ∈ s, ∀ x ∈ s, a ≤ x :=
  exists_isLeast_of_isChain hs.nonempty hs.chain

/-- A simplex has a greatest vertex. -/
theorem IsSimplex.exists_top (hs : IsSimplex N s) : ∃ b ∈ s, ∀ x ∈ s, x ≤ b :=
  exists_isGreatest_of_isChain hs.nonempty hs.chain

/-- The grid is an order interval: a point between two grid points is a grid point. -/
theorem mem_grid_of_le_of_le {u w v : Fin n → ℤ} (hu : u ∈ grid n N) (hv : v ∈ grid n N)
    (huw : u ≤ w) (hwv : w ≤ v) : w ∈ grid n N := by
  rw [mem_grid] at hu hv ⊢
  intro i
  have h1 := hu i
  have h2 := hv i
  have h3 : u i ≤ w i := Pi.le_def.1 huw i
  have h4 : w i ≤ v i := Pi.le_def.1 hwv i
  omega

/-- Measured from the least vertex, every coordinate of every vertex is either the base
value or one more. -/
theorem IsSimplex.eq_or_eq_add_one (hs : IsSimplex N s) {a x : Fin n → ℤ} (ha : a ∈ s)
    (hbot : ∀ y ∈ s, a ≤ y) (hx : x ∈ s) (i : Fin n) : x i = a i ∨ x i = a i + 1 := by
  have h1 : a i ≤ x i := hbot x hx i
  have h2 : x i - a i ≤ 1 := hs.sub_le_one a ha x hx i
  omega

/-- The coordinates in which `x` exceeds the base point `a`. -/
def step (a x : Fin n → ℤ) : Finset (Fin n) := Finset.univ.filter fun i => a i < x i

/-- Membership in the step set, unfolded. -/
@[simp]
theorem mem_step {a x : Fin n → ℤ} {i : Fin n} : i ∈ step a x ↔ a i < x i := by
  simp [step]

/-- Along the chain the step set can only grow. -/
theorem step_subset_step {a x y : Fin n → ℤ} (hxy : x ≤ y) : step a x ⊆ step a y := by
  intro i hi
  rw [mem_step] at hi ⊢
  exact lt_of_lt_of_le hi (hxy i)

/-- Lowering the base point can only enlarge the step set. -/
theorem step_subset_step_base {a w x : Fin n → ℤ} (hwa : w ≤ a) : step a x ⊆ step w x := by
  intro i hi
  rw [mem_step] at hi ⊢
  exact lt_of_le_of_lt (Pi.le_def.1 hwa i) hi

/-- Strictly along the chain the step set grows strictly: a coordinate where `x` and `y`
differ is at its base value in `x`. -/
theorem IsSimplex.step_ssubset (hs : IsSimplex N s) {a x y : Fin n → ℤ} (ha : a ∈ s)
    (hbot : ∀ z ∈ s, a ≤ z) (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≤ y) (hne : x ≠ y) :
    step a x ⊂ step a y := by
  refine ⟨step_subset_step hxy, fun hsub => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := Function.ne_iff.1 hne
  have hlt : x j < y j := lt_of_le_of_ne (hxy j) hj
  have hax : a j ≤ x j := hbot x hx j
  have hxj : x j = a j := by
    rcases hs.eq_or_eq_add_one ha hbot hy j with h | h <;> omega
  have h1 : j ∉ step a x := by simp [hxj]
  have h2 : j ∈ step a y := by rw [mem_step, ← hxj]; exact hlt
  exact h1 (hsub h2)

/-- Every step set consists of directions: a coordinate that grows along the simplex is
nonzero at one of its ends. -/
theorem step_subset_directions {a x : Fin n → ℤ} (ha : a ∈ s) (hx : x ∈ s) :
    step a x ⊆ directions s := by
  intro i hi
  rw [mem_step] at hi
  rw [mem_directions]
  rcases lt_trichotomy (a i) 0 with h | h | h
  · exact ⟨a, ha, by omega⟩
  · exact ⟨x, hx, by omega⟩
  · exact ⟨a, ha, by omega⟩

/-- Every vertex is the least vertex raised by one in the coordinates of its step set. -/
theorem IsSimplex.eq_add_ite (hs : IsSimplex N s) {a x : Fin n → ℤ} (ha : a ∈ s)
    (hbot : ∀ y ∈ s, a ≤ y) (hx : x ∈ s) (j : Fin n) :
    x j = a j + (if j ∈ step a x then 1 else 0) := by
  rcases hs.eq_or_eq_add_one ha hbot hx j with h | h
  · rw [if_neg (by simp [h]), h, add_zero]
  · rw [if_pos (by simp [h]), h]

/- ### Ranks -/

/-- The rank of a vertex relative to a base point: the number of coordinates in which it is
larger.  Measured from the least vertex of a simplex, the rank increases strictly along
that simplex, so it numbers the vertices. -/
def rank (a x : Fin n → ℤ) : ℕ := (step a x).card

/-- The rank increases strictly along a simplex. -/
theorem IsSimplex.rank_lt_rank (hs : IsSimplex N s) {a x y : Fin n → ℤ} (ha : a ∈ s)
    (hbot : ∀ z ∈ s, a ≤ z) (hx : x ∈ s) (hy : y ∈ s) (hxy : x < y) :
    rank a x < rank a y :=
  Finset.card_lt_card (hs.step_ssubset ha hbot hx hy hxy.le hxy.ne)

/-- The rank is injective on a simplex. -/
theorem IsSimplex.injOn_rank (hs : IsSimplex N s) {a : Fin n → ℤ} (ha : a ∈ s)
    (hbot : ∀ z ∈ s, a ≤ z) : Set.InjOn (rank a) s := by
  intro x hx y hy hxy
  by_contra hne
  rcases hs.chain hx hy hne with h | h
  · exact absurd hxy (hs.rank_lt_rank ha hbot hx hy (lt_of_le_of_ne h hne)).ne
  · exact absurd hxy.symm
      (hs.rank_lt_rank ha hbot hy hx (lt_of_le_of_ne h (Ne.symm hne))).ne

/-- The rank reflects the order: a vertex of smaller rank is smaller. -/
theorem IsSimplex.lt_of_rank_lt (hs : IsSimplex N s) {a x y : Fin n → ℤ} (ha : a ∈ s)
    (hbot : ∀ z ∈ s, a ≤ z) (hx : x ∈ s) (hy : y ∈ s) (h : rank a x < rank a y) :
    x < y := by
  rcases eq_or_ne x y with rfl | hne
  · exact absurd h (lt_irrefl _)
  rcases hs.chain hx hy hne with hle | hle
  · exact lt_of_le_of_ne hle hne
  · exact absurd (hs.rank_lt_rank ha hbot hy hx (lt_of_le_of_ne hle (Ne.symm hne)))
      (by omega)

/-- **A simplex has at most one more vertex than its total step set has coordinates.**

The rank is injective on the simplex and takes values between `0` and the number of
coordinates in which the greatest vertex exceeds the least one. -/
theorem IsSimplex.card_le_card_step_succ (hs : IsSimplex N s) {a b : Fin n → ℤ}
    (ha : a ∈ s) (hbot : ∀ z ∈ s, a ≤ z) (htop : ∀ z ∈ s, z ≤ b) :
    s.card ≤ (step a b).card + 1 := by
  have himg : s.image (rank a) ⊆ Finset.range ((step a b).card + 1) := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
    exact Finset.mem_range.2
      (Nat.lt_succ_of_le (Finset.card_le_card (step_subset_step (htop x hx))))
  calc s.card = (s.image (rank a)).card :=
        (Finset.card_image_of_injOn (hs.injOn_rank ha hbot)).symm
    _ ≤ (Finset.range ((step a b).card + 1)).card := Finset.card_le_card himg
    _ = (step a b).card + 1 := Finset.card_range _

/-- **A simplex has at most one more vertex than it has directions.**

Every coordinate in which the greatest vertex exceeds the least one is a direction. -/
theorem IsSimplex.card_le_card_directions_succ (hs : IsSimplex N s) :
    s.card ≤ (directions s).card + 1 := by
  obtain ⟨a, ha, hbot⟩ := hs.exists_bot
  obtain ⟨b, hb, htop⟩ := hs.exists_top
  exact (hs.card_le_card_step_succ ha hbot htop).trans
    (Nat.succ_le_succ (Finset.card_le_card (step_subset_directions ha hb)))

/- ### Saturated simplices

A simplex with one more vertex than its total step set has coordinates is as long as it
can be: its ranks then run through every value from `0` upwards, so consecutive vertices
differ by a single unit step.  This is what pins down the ways of extending it by one
vertex. -/

/-- A simplex with one more vertex than it has directions is saturated: every direction is
already a coordinate in which the greatest vertex exceeds the least one. -/
theorem IsSimplex.card_eq_card_step_succ (hs : IsSimplex N s) {a b : Fin n → ℤ}
    (ha : a ∈ s) (hbot : ∀ z ∈ s, a ≤ z) (hb : b ∈ s) (htop : ∀ z ∈ s, z ≤ b)
    (hcard : s.card = (directions s).card + 1) : s.card = (step a b).card + 1 := by
  have h1 := hs.card_le_card_step_succ ha hbot htop
  have h2 : (step a b).card ≤ (directions s).card :=
    Finset.card_le_card (step_subset_directions ha hb)
  omega

/-- A saturated simplex realises every rank up to the size of its total step set. -/
theorem IsSimplex.image_rank (hs : IsSimplex N s) {a b : Fin n → ℤ} (ha : a ∈ s)
    (hbot : ∀ z ∈ s, a ≤ z) (htop : ∀ z ∈ s, z ≤ b)
    (hcard : s.card = (step a b).card + 1) :
    s.image (rank a) = Finset.range ((step a b).card + 1) := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
    exact Finset.mem_range.2
      (Nat.lt_succ_of_le (Finset.card_le_card (step_subset_step (htop x hx))))
  · rw [Finset.card_range, Finset.card_image_of_injOn (hs.injOn_rank ha hbot), hcard]

/-- Hence every rank below the size of the total step set occurs at a vertex. -/
theorem IsSimplex.exists_rank_eq (hs : IsSimplex N s) {a b : Fin n → ℤ} (ha : a ∈ s)
    (hbot : ∀ z ∈ s, a ≤ z) (htop : ∀ z ∈ s, z ≤ b)
    (hcard : s.card = (step a b).card + 1) {r : ℕ} (hr : r ≤ (step a b).card) :
    ∃ z ∈ s, rank a z = r := by
  have hmem : r ∈ s.image (rank a) := by
    rw [hs.image_rank ha hbot htop hcard]
    exact Finset.mem_range.2 (Nat.lt_succ_of_le hr)
  obtain ⟨z, hz, hzr⟩ := Finset.mem_image.1 hmem
  exact ⟨z, hz, hzr⟩

/-- In a saturated simplex, consecutive vertices have consecutive ranks. -/
theorem IsSimplex.rank_eq_succ (hs : IsSimplex N s) {a b x y : Fin n → ℤ} (ha : a ∈ s)
    (hbot : ∀ z ∈ s, a ≤ z) (htop : ∀ z ∈ s, z ≤ b)
    (hcard : s.card = (step a b).card + 1) (hx : x ∈ s) (hy : y ∈ s) (hxy : x < y)
    (hcons : ∀ z ∈ s, ¬(x < z ∧ z < y)) : rank a y = rank a x + 1 := by
  have hlt : rank a x < rank a y := hs.rank_lt_rank ha hbot hx hy hxy
  by_contra hne
  have hle : rank a x + 1 ≤ (step a b).card := by
    have hy' : rank a y ≤ (step a b).card :=
      Finset.card_le_card (step_subset_step (htop y hy))
    omega
  obtain ⟨z, hz, hzr⟩ := hs.exists_rank_eq ha hbot htop hcard hle
  exact hcons z hz ⟨hs.lt_of_rank_lt ha hbot hx hz (by omega),
    hs.lt_of_rank_lt ha hbot hz hy (by omega)⟩

/-- In a saturated simplex, the step set of the successor of a vertex adds exactly one
coordinate. -/
theorem IsSimplex.exists_step_eq_insert (hs : IsSimplex N s) {a b x y : Fin n → ℤ}
    (ha : a ∈ s) (hbot : ∀ z ∈ s, a ≤ z) (htop : ∀ z ∈ s, z ≤ b)
    (hcard : s.card = (step a b).card + 1) (hx : x ∈ s) (hy : y ∈ s) (hxy : x < y)
    (hcons : ∀ z ∈ s, ¬(x < z ∧ z < y)) :
    ∃ i ∉ step a x, step a y = insert i (step a x) := by
  have hsub : step a x ⊆ step a y := step_subset_step hxy.le
  have hcards : (step a x).card + 1 = (step a y).card :=
    (hs.rank_eq_succ ha hbot htop hcard hx hy hxy hcons).symm
  obtain ⟨i, hi, hins⟩ := Finset.exists_eq_insert_iff.2 ⟨hsub, hcards⟩
  exact ⟨i, hi, hins.symm⟩

/-- **Consecutive vertices of a saturated simplex differ by one unit step.** -/
theorem IsSimplex.exists_eq_add_single (hs : IsSimplex N s) {a b x y : Fin n → ℤ}
    (ha : a ∈ s) (hbot : ∀ z ∈ s, a ≤ z) (htop : ∀ z ∈ s, z ≤ b)
    (hcard : s.card = (step a b).card + 1) (hx : x ∈ s) (hy : y ∈ s) (hxy : x < y)
    (hcons : ∀ z ∈ s, ¬(x < z ∧ z < y)) :
    ∃ i, x i + 1 = y i ∧ ∀ j, j ≠ i → x j = y j := by
  obtain ⟨i, hi, hstep⟩ := hs.exists_step_eq_insert ha hbot htop hcard hx hy hxy hcons
  refine ⟨i, ?_, ?_⟩
  · rw [hs.eq_add_ite ha hbot hx i, hs.eq_add_ite ha hbot hy i, hstep]
    simp [hi]
  · intro j hj
    rw [hs.eq_add_ite ha hbot hx j, hs.eq_add_ite ha hbot hy j, hstep]
    simp [Finset.mem_insert, hj]

/- ### Extending a simplex by one vertex

A vertex added to a simplex sits below all of it, above all of it, or strictly between two
consecutive vertices.  In each position the added vertex is adjacent in the chain to a
vertex of the original simplex, so in a saturated simplex it differs from that vertex by a
single unit step. -/

/-- Inserting a vertex that is comparable with every vertex of a simplex and differs from
each by at most one in every coordinate again gives a simplex. -/
theorem IsSimplex.insert_vertex (hs : IsSimplex N s) {w : Fin n → ℤ} (hw : w ∈ grid n N)
    (hcomp : ∀ z ∈ s, w ≤ z ∨ z ≤ w)
    (hspan : ∀ z ∈ s, ∀ i, z i - w i ≤ 1 ∧ w i - z i ≤ 1) :
    IsSimplex N (insert w s) where
  nonempty := Finset.insert_nonempty _ _
  subset_grid := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hxs
    · exact hw
    · exact hs.subset_grid hxs
  chain := by
    rintro x hx y hy hne
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with rfl | hxs
    · rcases hy with rfl | hys
      · exact absurd rfl hne
      · exact hcomp y hys
    · rcases hy with rfl | hys
      · exact (hcomp x hxs).symm
      · exact hs.chain hxs hys hne
  sub_le_one := by
    intro x hx y hy i
    rcases Finset.mem_insert.1 hx with rfl | hxs
    · rcases Finset.mem_insert.1 hy with rfl | hys
      · omega
      · exact (hspan y hys i).1
    · rcases Finset.mem_insert.1 hy with rfl | hys
      · exact (hspan x hxs i).2
      · exact hs.sub_le_one x hxs y hys i

/-- A new vertex that is neither below some vertex nor above another lies strictly between
two consecutive vertices.  Applied to the least and the greatest vertex, this is the
trichotomy for the position of a new vertex in the chain. -/
theorem exists_between_of_insert {w a b : Fin n → ℤ}
    (hchain : IsChain (· ≤ ·) ((insert w s : Finset (Fin n → ℤ)) : Set (Fin n → ℤ)))
    (hws : w ∉ s) (ha : a ∈ s) (hb : b ∈ s) (h1 : ¬ w < a) (h2 : ¬ b < w) :
    ∃ x ∈ s, ∃ y ∈ s, x < w ∧ w < y ∧ ∀ z ∈ s, ¬(x < z ∧ z < y) := by
  classical
  have hsub : (s : Set (Fin n → ℤ)) ⊆ ((insert w s : Finset (Fin n → ℤ)) : Set _) := by
    intro z hz
    exact_mod_cast Finset.mem_insert_of_mem (by exact_mod_cast hz)
  have hchain' : IsChain (· ≤ ·) (s : Set (Fin n → ℤ)) := hchain.mono hsub
  have hmemw : w ∈ (insert w s : Finset (Fin n → ℤ)) := Finset.mem_insert_self _ _
  have hcomp : ∀ z ∈ s, z < w ∨ w < z := by
    intro z hz
    have hzw : z ≠ w := fun h => hws (h ▸ hz)
    rcases hchain (hsub (by exact_mod_cast hz)) (by exact_mod_cast hmemw) hzw with h | h
    · exact Or.inl (lt_of_le_of_ne h hzw)
    · exact Or.inr (lt_of_le_of_ne h (Ne.symm hzw))
  -- `w` is above the least vertex and below the greatest one.
  have haw : a < w := by
    rcases hcomp a ha with h | h
    · exact h
    · exact absurd h h1
  have hwb : w < b := by
    rcases hcomp b hb with h | h
    · exact absurd h h2
    · exact h
  -- The largest vertex below `w` and the smallest one above it.
  set L : Finset (Fin n → ℤ) := s.filter (fun z => z < w) with hL
  set R : Finset (Fin n → ℤ) := s.filter (fun z => w < z) with hR
  have hLs : L ⊆ s := Finset.filter_subset _ _
  have hRs : R ⊆ s := Finset.filter_subset _ _
  have hLne : L.Nonempty := ⟨a, Finset.mem_filter.2 ⟨ha, haw⟩⟩
  have hRne : R.Nonempty := ⟨b, Finset.mem_filter.2 ⟨hb, hwb⟩⟩
  obtain ⟨x, hxL, hxmax⟩ :=
    exists_isGreatest_of_isChain hLne (hchain'.mono (by exact_mod_cast hLs))
  obtain ⟨y, hyR, hymin⟩ :=
    exists_isLeast_of_isChain hRne (hchain'.mono (by exact_mod_cast hRs))
  obtain ⟨hxs, hxw⟩ := Finset.mem_filter.1 hxL
  obtain ⟨hys, hwy⟩ := Finset.mem_filter.1 hyR
  refine ⟨x, hxs, y, hys, hxw, hwy, ?_⟩
  rintro z hz ⟨hxz, hzy⟩
  rcases hcomp z hz with h | h
  · exact absurd (lt_of_lt_of_le hxz (hxmax z (Finset.mem_filter.2 ⟨hz, h⟩))) (lt_irrefl x)
  · exact absurd (lt_of_lt_of_le hzy (hymin z (Finset.mem_filter.2 ⟨hz, h⟩))) (lt_irrefl z)

/-- A vertex above the whole simplex is one unit step above its greatest vertex. -/
theorem IsSimplex.exists_eq_top_add_single {w a b : Fin n → ℤ}
    (ht : IsSimplex N (insert w s)) (ha : a ∈ s) (hbot : ∀ z ∈ s, a ≤ z) (hb : b ∈ s)
    (htop : ∀ z ∈ s, z ≤ b) (hbw : b < w)
    (hcard : (insert w s).card = (step a w).card + 1) :
    ∃ i, b i + 1 = w i ∧ ∀ j, j ≠ i → b j = w j := by
  have hbot' : ∀ z ∈ insert w s, a ≤ z := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hzs
    · exact le_trans (hbot b hb) hbw.le
    · exact hbot z hzs
  have htop' : ∀ z ∈ insert w s, z ≤ w := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hzs
    · exact le_rfl
    · exact le_trans (htop z hzs) hbw.le
  refine ht.exists_eq_add_single (Finset.mem_insert_of_mem ha) hbot' htop' hcard
    (Finset.mem_insert_of_mem hb) (Finset.mem_insert_self _ _) hbw ?_
  rintro z hz ⟨hbz, hzw⟩
  rcases Finset.mem_insert.1 hz with rfl | hzs
  · exact absurd hzw (lt_irrefl _)
  · exact absurd (lt_of_lt_of_le hbz (htop z hzs)) (lt_irrefl b)

/-- A vertex below the whole simplex is one unit step below its least vertex. -/
theorem IsSimplex.exists_eq_add_single_bot {w a b : Fin n → ℤ}
    (ht : IsSimplex N (insert w s)) (ha : a ∈ s) (hbot : ∀ z ∈ s, a ≤ z)
    (htop : ∀ z ∈ s, z ≤ b) (hwa : w < a)
    (hcard : (insert w s).card = (step w b).card + 1) :
    ∃ i, w i + 1 = a i ∧ ∀ j, j ≠ i → w j = a j := by
  have hbot' : ∀ z ∈ insert w s, w ≤ z := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hzs
    · exact le_rfl
    · exact le_of_lt (lt_of_lt_of_le hwa (hbot z hzs))
  have htop' : ∀ z ∈ insert w s, z ≤ b := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hzs
    · exact le_trans hwa.le (htop a ha)
    · exact htop z hzs
  refine ht.exists_eq_add_single (Finset.mem_insert_self _ _) hbot' htop' hcard
    (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem ha) hwa ?_
  rintro z hz ⟨hwz, hza⟩
  rcases Finset.mem_insert.1 hz with rfl | hzs
  · exact absurd hwz (lt_irrefl _)
  · exact absurd (lt_of_lt_of_le hza (hbot z hzs)) (lt_irrefl z)

/-- A vertex added below a simplex lowers a coordinate that is constant on it. -/
theorem IsSimplex.const_of_insert_bot {w a : Fin n → ℤ} {p : Fin n}
    (ht : IsSimplex N (insert w s)) (hbot : ∀ z ∈ s, a ≤ z)
    (hwp : w p + 1 = a p) : ∀ z ∈ s, z p = a p := by
  intro z hz
  have h1 : z p - w p ≤ 1 :=
    ht.sub_le_one w (Finset.mem_insert_self _ _) z (Finset.mem_insert_of_mem hz) p
  have h2 : a p ≤ z p := Pi.le_def.1 (hbot z hz) p
  omega

/-- A vertex added above a simplex raises a coordinate that is constant on it. -/
theorem IsSimplex.const_of_insert_top {w b : Fin n → ℤ} {p : Fin n}
    (ht : IsSimplex N (insert w s)) (htop : ∀ z ∈ s, z ≤ b)
    (hwp : b p + 1 = w p) : ∀ z ∈ s, z p = b p := by
  intro z hz
  have h1 : w p - z p ≤ 1 :=
    ht.sub_le_one z (Finset.mem_insert_of_mem hz) w (Finset.mem_insert_self _ _) p
  have h2 : z p ≤ b p := Pi.le_def.1 (htop z hz) p
  omega

/- ### Raising and lowering a coordinate

The vertices that extend a simplex differ from one of its vertices in a single coordinate,
by one. -/

/-- The point obtained from `x` by raising the coordinate `p` by one. -/
def raise (x : Fin n → ℤ) (p : Fin n) : Fin n → ℤ := Function.update x p (x p + 1)

/-- The point obtained from `x` by lowering the coordinate `p` by one. -/
def lower (x : Fin n → ℤ) (p : Fin n) : Fin n → ℤ := Function.update x p (x p - 1)

/-- Raising changes the chosen coordinate. -/
@[simp]
theorem raise_apply_self (x : Fin n → ℤ) (p : Fin n) : raise x p p = x p + 1 := by
  simp [raise]

/-- Raising leaves the other coordinates alone. -/
@[simp]
theorem raise_apply_of_ne (x : Fin n → ℤ) {p j : Fin n} (h : j ≠ p) : raise x p j = x j := by
  simp [raise, h]

/-- Lowering changes the chosen coordinate. -/
@[simp]
theorem lower_apply_self (x : Fin n → ℤ) (p : Fin n) : lower x p p = x p - 1 := by
  simp [lower]

/-- Lowering leaves the other coordinates alone. -/
@[simp]
theorem lower_apply_of_ne (x : Fin n → ℤ) {p j : Fin n} (h : j ≠ p) : lower x p j = x j := by
  simp [lower, h]

/-- Raising a coordinate increases the point. -/
theorem le_raise (x : Fin n → ℤ) (p : Fin n) : x ≤ raise x p := by
  refine Pi.le_def.2 fun j => ?_
  rcases eq_or_ne j p with rfl | h
  · simp
  · simp [h]

theorem raise_ne_raise {x : Fin n → ℤ} {p q : Fin n} (h : p ≠ q) : raise x p ≠ raise x q :=
  fun hcon => by simpa [h, raise_apply_of_ne x h] using congrFun hcon p

/- ### Extremal faces

A simplex on which one coordinate takes the same extreme value `N` or `-N` at every vertex
lies in a face of the cube.  These are the simplices the parity argument pairs up by
reflection. -/

/-- One coordinate is constantly `N`, or constantly `-N`, on `s`. -/
def IsExtremal (N : ℕ) (s : Finset (Fin n → ℤ)) : Prop :=
  ∃ c, (∀ z ∈ s, z c = (N : ℤ)) ∨ ∀ z ∈ s, z c = -(N : ℤ)

/-- Reflection preserves extremality. -/
theorem IsExtremal.neg (h : IsExtremal N s) : IsExtremal N (-s) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  rcases hc with hc | hc
  · refine Or.inr fun z hz => ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_neg.1 hz
    simp [hc y hy]
  · refine Or.inl fun z hz => ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_neg.1 hz
    simp [hc y hy]

/-- **Reflection has no fixed extremal face.**  An extremal face and its reflection differ,
because the extreme coordinate would have to take both values `N` and `-N`. -/
theorem IsExtremal.neg_ne (h : IsExtremal N s) (hs : s.Nonempty) (hN : 0 < N) : -s ≠ s := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨z, hz⟩ := hs
  intro hcon
  have hmem : -z ∈ s := hcon ▸ Finset.mem_neg.2 ⟨z, hz, rfl⟩
  have hN' : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  rcases hc with hc | hc
  · have h1 := hc z hz
    have h2 := hc (-z) hmem
    simp only [Pi.neg_apply] at h2
    omega
  · have h1 := hc z hz
    have h2 := hc (-z) hmem
    simp only [Pi.neg_apply] at h2
    omega

/- ### Inserting a vertex

Three ways of extending a simplex by one vertex: between two consecutive vertices, one
unit step below the least, and one unit step above the greatest.  In each case the
resulting set is again a simplex, and under the stated conditions it carries no new
sign. -/

/-- Inserting a vertex between two consecutive vertices gives a simplex. -/
theorem IsSimplex.insert_between (hs : IsSimplex N s) {x y w : Fin n → ℤ} (hx : x ∈ s)
    (hy : y ∈ s) (hxw : x ≤ w) (hwy : w ≤ y) (hcons : ∀ z ∈ s, ¬(x < z ∧ z < y)) :
    IsSimplex N (insert w s) := by
  refine hs.insert_vertex
    (mem_grid_of_le_of_le (hs.subset_grid hx) (hs.subset_grid hy) hxw hwy) ?_ ?_
  · intro z hz
    rcases eq_or_ne z x with rfl | hzx
    · exact Or.inr hxw
    rcases hs.chain hz hx hzx with h | h
    · exact Or.inr (h.trans hxw)
    · have hxz : x < z := lt_of_le_of_ne h (Ne.symm hzx)
      rcases eq_or_ne z y with rfl | hzy
      · exact Or.inl hwy
      rcases hs.chain hz hy hzy with h' | h'
      · exact absurd ⟨hxz, lt_of_le_of_ne h' hzy⟩ (hcons z hz)
      · exact Or.inl (hwy.trans h')
  · intro z hz i
    refine ⟨?_, ?_⟩
    · have h1 : x i ≤ w i := Pi.le_def.1 hxw i
      have h2 : z i - x i ≤ 1 := hs.sub_le_one x hx z hz i
      omega
    · have h1 : w i ≤ y i := Pi.le_def.1 hwy i
      have h2 : y i - z i ≤ 1 := hs.sub_le_one z hz y hy i
      omega

/-- Inserting the least vertex with one constant coordinate lowered gives a simplex. -/
theorem IsSimplex.insert_lower (hs : IsSimplex N s) {a : Fin n → ℤ} {p : Fin n} (ha : a ∈ s)
    (hbot : ∀ z ∈ s, a ≤ z) (hconst : ∀ z ∈ s, z p = a p) (hgrid : -(N : ℤ) ≤ a p - 1) :
    IsSimplex N (insert (lower a p) s) := by
  refine hs.insert_vertex ?_ ?_ ?_
  · rw [mem_grid]
    intro i
    have hai := mem_grid.1 (hs.subset_grid ha) i
    rcases eq_or_ne i p with rfl | hne
    · rw [lower_apply_self]; omega
    · rw [lower_apply_of_ne _ hne]; omega
  · intro z hz
    refine Or.inl (Pi.le_def.2 fun i => ?_)
    have h1 : a i ≤ z i := Pi.le_def.1 (hbot z hz) i
    rcases eq_or_ne i p with rfl | hne
    · rw [lower_apply_self]; omega
    · rw [lower_apply_of_ne _ hne]; omega
  · intro z hz i
    have h1 : a i ≤ z i := Pi.le_def.1 (hbot z hz) i
    have h2 : z i - a i ≤ 1 := hs.sub_le_one a ha z hz i
    rcases eq_or_ne i p with rfl | hne
    · have h3 := hconst z hz
      rw [lower_apply_self]; omega
    · rw [lower_apply_of_ne _ hne]; omega

/-- Inserting the greatest vertex with one constant coordinate raised gives a simplex. -/
theorem IsSimplex.insert_raise (hs : IsSimplex N s) {b : Fin n → ℤ} {p : Fin n} (hb : b ∈ s)
    (htop : ∀ z ∈ s, z ≤ b) (hconst : ∀ z ∈ s, z p = b p) (hgrid : b p + 1 ≤ (N : ℤ)) :
    IsSimplex N (insert (raise b p) s) := by
  refine hs.insert_vertex ?_ ?_ ?_
  · rw [mem_grid]
    intro i
    have hbi := mem_grid.1 (hs.subset_grid hb) i
    rcases eq_or_ne i p with rfl | hne
    · rw [raise_apply_self]; omega
    · rw [raise_apply_of_ne _ hne]; omega
  · intro z hz
    refine Or.inr (Pi.le_def.2 fun i => ?_)
    have h1 : z i ≤ b i := Pi.le_def.1 (htop z hz) i
    rcases eq_or_ne i p with rfl | hne
    · rw [raise_apply_self]; omega
    · rw [raise_apply_of_ne _ hne]; omega
  · intro z hz i
    have h1 : z i ≤ b i := Pi.le_def.1 (htop z hz) i
    have h2 : b i - z i ≤ 1 := hs.sub_le_one z hz b hb i
    rcases eq_or_ne i p with rfl | hne
    · have h3 := hconst z hz
      rw [raise_apply_self]; omega
    · rw [raise_apply_of_ne _ hne]; omega

/-- Inserting a vertex that is positive only where the simplex already is, and negative
only where it already is, adds no sign. -/
theorem signs_insert_subset {w : Fin n → ℤ}
    (h : ∀ i, (0 < w i → ∃ z ∈ s, 0 < z i) ∧ (w i < 0 → ∃ z ∈ s, z i < 0)) :
    signs (insert w s) ⊆ signs s := by
  rintro ⟨i, c⟩ hp
  cases c
  · obtain ⟨x, hx, hxi⟩ := mem_signs_false.1 hp
    rcases Finset.mem_insert.1 hx with rfl | hxs
    · exact mem_signs_false.2 ((h i).2 hxi)
    · exact mem_signs_false.2 ⟨x, hxs, hxi⟩
  · obtain ⟨x, hx, hxi⟩ := mem_signs_true.1 hp
    rcases Finset.mem_insert.1 hx with rfl | hxs
    · exact mem_signs_true.2 ((h i).1 hxi)
    · exact mem_signs_true.2 ⟨x, hxs, hxi⟩

/-- A vertex inserted between two vertices of the simplex adds no sign. -/
theorem signs_insert_subset_of_between {x y w : Fin n → ℤ} (hx : x ∈ s) (hy : y ∈ s)
    (hxw : x ≤ w) (hwy : w ≤ y) : signs (insert w s) ⊆ signs s :=
  signs_insert_subset fun i =>
    ⟨fun hpos => ⟨y, hy, lt_of_lt_of_le hpos (Pi.le_def.1 hwy i)⟩,
      fun hneg => ⟨x, hx, lt_of_le_of_lt (Pi.le_def.1 hxw i) hneg⟩⟩

/-- Lowering a constant nonzero coordinate of the least vertex adds no sign. -/
theorem signs_insert_lower_subset {a : Fin n → ℤ} {p : Fin n} (ha : a ∈ s)
    (hconst : ∀ z ∈ s, z p = a p) (hne : a p ≠ 0) :
    signs (insert (lower a p) s) ⊆ signs s := by
  refine signs_insert_subset fun i => ?_
  rcases eq_or_ne i p with rfl | hne'
  · rw [lower_apply_self]
    exact ⟨fun h => ⟨a, ha, by omega⟩, fun h => ⟨a, ha, by omega⟩⟩
  · rw [lower_apply_of_ne _ hne']
    exact ⟨fun h => ⟨a, ha, h⟩, fun h => ⟨a, ha, h⟩⟩

/-- Raising a constant nonzero coordinate of the greatest vertex adds no sign. -/
theorem signs_insert_raise_subset {b : Fin n → ℤ} {p : Fin n} (hb : b ∈ s)
    (hconst : ∀ z ∈ s, z p = b p) (hne : b p ≠ 0) :
    signs (insert (raise b p) s) ⊆ signs s := by
  refine signs_insert_subset fun i => ?_
  rcases eq_or_ne i p with rfl | hne'
  · rw [raise_apply_self]
    exact ⟨fun h => ⟨b, hb, by omega⟩, fun h => ⟨b, hb, by omega⟩⟩
  · rw [raise_apply_of_ne _ hne']
    exact ⟨fun h => ⟨b, hb, h⟩, fun h => ⟨b, hb, h⟩⟩

/- ### Excluding positions for a new vertex

Which of the three positions a new vertex can take is decided by the size of the total
step set, compared with the number of directions the enlarged simplex is allowed. -/

/-- A coordinate in which the greatest vertex does not exceed the least one is constant. -/
theorem const_of_not_mem_step {a b : Fin n → ℤ} (hbot : ∀ z ∈ s, a ≤ z)
    (htop : ∀ z ∈ s, z ≤ b) {p : Fin n} (hp : p ∉ step a b) : ∀ z ∈ s, z p = a p := by
  intro z hz
  have h1 : a p ≤ z p := Pi.le_def.1 (hbot z hz) p
  have h2 : z p ≤ b p := Pi.le_def.1 (htop z hz) p
  have h3 : ¬ a p < b p := by simpa [mem_step] using hp
  omega

/-- If the enlarged simplex has no more directions than the total step set has
coordinates, no vertex can be added below the least one. -/
theorem IsSimplex.not_lt_of_insert {w a b : Fin n → ℤ} (ht : IsSimplex N (insert w s))
    (ha : a ∈ s) (hb : b ∈ s) (htop : ∀ z ∈ s, z ≤ b)
    (hcard : (directions (insert w s)).card ≤ (step a b).card) : ¬ w < a := by
  intro hwa
  obtain ⟨p, hp⟩ : ∃ p, w p < a p := by
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hwa.ne
    exact ⟨p, lt_of_le_of_ne (Pi.le_def.1 hwa.le p) hp⟩
  have hab : a p ≤ b p := Pi.le_def.1 (htop a ha) p
  by_cases hmem : p ∈ step a b
  · rw [mem_step] at hmem
    have := ht.sub_le_one w (Finset.mem_insert_self _ _) b (Finset.mem_insert_of_mem hb) p
    omega
  · have hsub : step a b ⊆ step w b := step_subset_step_base hwa.le
    have hpw : p ∈ step w b := mem_step.2 (by omega)
    have h1 : (step w b).card ≤ (directions (insert w s)).card :=
      Finset.card_le_card (step_subset_directions (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem hb))
    have h2 := Finset.card_lt_card (ssubset_iff_of_subset hsub |>.2 ⟨p, hpw, hmem⟩)
    omega

/-- If the enlarged simplex has no more directions than the total step set has
coordinates, no vertex can be added above the greatest one. -/
theorem IsSimplex.not_gt_of_insert {w a b : Fin n → ℤ} (ht : IsSimplex N (insert w s))
    (ha : a ∈ s) (hb : b ∈ s) (hbot : ∀ z ∈ s, a ≤ z)
    (hcard : (directions (insert w s)).card ≤ (step a b).card) : ¬ b < w := by
  intro hbw
  obtain ⟨p, hp⟩ : ∃ p, b p < w p := by
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hbw.ne
    exact ⟨p, lt_of_le_of_ne (Pi.le_def.1 hbw.le p) hp⟩
  have hab : a p ≤ b p := Pi.le_def.1 (hbot b hb) p
  by_cases hmem : p ∈ step a b
  · rw [mem_step] at hmem
    have := ht.sub_le_one a (Finset.mem_insert_of_mem ha) w (Finset.mem_insert_self _ _) p
    omega
  · have hsub : step a b ⊆ step a w := step_subset_step hbw.le
    have hpw : p ∈ step a w := mem_step.2 (by omega)
    have h1 : (step a w).card ≤ (directions (insert w s)).card :=
      Finset.card_le_card (step_subset_directions (Finset.mem_insert_of_mem ha)
        (Finset.mem_insert_self _ _))
    have h2 := Finset.card_lt_card (ssubset_iff_of_subset hsub |>.2 ⟨p, hpw, hmem⟩)
    omega

/-- A saturated simplex admits no new vertex between its least and its greatest. -/
theorem IsSimplex.not_between_of_saturated {w a b : Fin n → ℤ}
    (ht : IsSimplex N (insert w s)) (ha : a ∈ s) (hbot : ∀ z ∈ s, a ≤ z)
    (htop : ∀ z ∈ s, z ≤ b) (hws : w ∉ s) (haw : a ≤ w) (hwb : w ≤ b)
    (hcard : s.card = (step a b).card + 1) : False := by
  have hbot' : ∀ z ∈ insert w s, a ≤ z := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hzs
    · exact haw
    · exact hbot z hzs
  have htop' : ∀ z ∈ insert w s, z ≤ b := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hzs
    · exact hwb
    · exact htop z hzs
  have h := ht.card_le_card_step_succ (Finset.mem_insert_of_mem ha) hbot' htop'
  rw [Finset.card_insert_of_notMem hws] at h
  omega

/- ### Counting the extensions

How many vertices extend a simplex to a larger simplex whose signs stay inside a
prescribed set of labels.  The three counts below are the three shapes a simplex can have
relative to its number of directions. -/

open scoped Classical in
/-- The vertices extending `s` to a larger simplex all of whose signs lie in `t`. -/
noncomputable def extensions (N : ℕ) (s : Finset (Fin n → ℤ)) (t : Finset (Label n)) :
    Finset (Fin n → ℤ) :=
  (grid n N).filter fun w => w ∉ s ∧ IsSimplex N (insert w s) ∧ signs (insert w s) ⊆ t

/-- Membership in `extensions`, unfolded.  The grid condition is automatic. -/
theorem mem_extensions {t : Finset (Label n)} {w : Fin n → ℤ} :
    w ∈ extensions N s t ↔ w ∉ s ∧ IsSimplex N (insert w s) ∧ signs (insert w s) ⊆ t := by
  classical
  rw [extensions, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.2.1.subset_grid (Finset.mem_insert_self _ _), h⟩⟩

/-- An extension has no more directions than the allowed labels. -/
theorem card_directions_insert_le {t : Finset (Label n)} {w : Fin n → ℤ}
    (hw : w ∈ extensions N s t) : (directions (insert w s)).card ≤ t.card := by
  obtain ⟨-, ht, hsub⟩ := mem_extensions.1 hw
  rw [← ht.card_signs]
  exact Finset.card_le_card hsub

/-- **A simplex with one more vertex than it has directions has no extension keeping its
signs.**  This is the shape of a happy simplex with a repeated label. -/
theorem extensions_eq_empty (hs : IsSimplex N s)
    (hcard : s.card = (directions s).card + 1) : extensions N s (signs s) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro w hw
  obtain ⟨hws, ht, -⟩ := mem_extensions.1 hw
  have h1 : (directions (insert w s)).card ≤ (signs s).card := card_directions_insert_le hw
  rw [hs.card_signs] at h1
  have h2 := ht.card_le_card_directions_succ
  rw [Finset.card_insert_of_notMem hws] at h2
  omega

/-- A coordinate carrying neither sign vanishes on the simplex. -/
theorem eq_zero_of_not_mem_signs {j : Fin n} (hpos : ((j, true) : Label n) ∉ signs s)
    (hneg : ((j, false) : Label n) ∉ signs s) : ∀ z ∈ s, z j = 0 := by
  intro z hz
  rcases lt_trichotomy (z j) 0 with h | h | h
  · exact absurd (mem_signs_false.2 ⟨z, hz, h⟩) hneg
  · exact h
  · exact absurd (mem_signs_true.2 ⟨z, hz, h⟩) hpos

/-- **Allowing one new positive label, a simplex with one more vertex than it has
directions extends only by raising that coordinate above its greatest vertex.** -/
theorem extensions_eq_singleton_raise (hs : IsSimplex N s) (hN : 0 < N)
    (hcard : s.card = (directions s).card + 1) {b : Fin n → ℤ} (hb : b ∈ s)
    (htop : ∀ z ∈ s, z ≤ b) {j : Fin n} (hpos : ((j, true) : Label n) ∉ signs s)
    (hneg : ((j, false) : Label n) ∉ signs s) :
    extensions N s (insert (j, true) (signs s)) = {raise b j} := by
  have hzero := eq_zero_of_not_mem_signs hpos hneg
  obtain ⟨a, ha, hbot⟩ := hs.exists_bot
  have hbj : b j = 0 := hzero b hb
  have hN' : (1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
  have hmem : raise b j ∈ extensions N s (insert (j, true) (signs s)) := by
    refine mem_extensions.2 ⟨?_, ?_, ?_⟩
    · intro hcon
      have h := hzero _ hcon
      rw [raise_apply_self] at h
      omega
    · refine hs.insert_raise hb htop (fun z hz => by rw [hzero z hz, hbj]) ?_
      omega
    · rintro ⟨i, d⟩ hq
      by_cases hij : i = j
      · subst hij
        cases d
        · exfalso
          obtain ⟨z, hz, hzi⟩ := mem_signs_false.1 hq
          rcases Finset.mem_insert.1 hz with rfl | hzs
          · rw [raise_apply_self] at hzi; omega
          · rw [hzero z hzs] at hzi; omega
        · exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem ?_
        cases d
        · obtain ⟨z, hz, hzi⟩ := mem_signs_false.1 hq
          rcases Finset.mem_insert.1 hz with rfl | hzs
          · exact mem_signs_false.2 ⟨b, hb, by rwa [raise_apply_of_ne _ hij] at hzi⟩
          · exact mem_signs_false.2 ⟨z, hzs, hzi⟩
        · obtain ⟨z, hz, hzi⟩ := mem_signs_true.1 hq
          rcases Finset.mem_insert.1 hz with rfl | hzs
          · exact mem_signs_true.2 ⟨b, hb, by rwa [raise_apply_of_ne _ hij] at hzi⟩
          · exact mem_signs_true.2 ⟨z, hzs, hzi⟩
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨hmem, fun w hw => ?_⟩
  obtain ⟨hws, ht, hsub⟩ := mem_extensions.1 hw
  have hcardins : (insert w s).card = s.card + 1 := Finset.card_insert_of_notMem hws
  have hdle : (directions (insert w s)).card ≤ (directions s).card + 1 := by
    rw [← ht.card_signs]
    calc (signs (insert w s)).card ≤ (insert ((j, true) : Label n) (signs s)).card :=
          Finset.card_le_card hsub
      _ ≤ (signs s).card + 1 := Finset.card_insert_le _ _
      _ = (directions s).card + 1 := by rw [hs.card_signs]
  have hdge := ht.card_le_card_directions_succ
  have hdeq : (directions (insert w s)).card = (directions s).card + 1 := by omega
  have hwj : 0 < w j := by
    rcases lt_trichotomy (w j) 0 with h | h | h
    · exfalso
      have hq : ((j, false) : Label n) ∈ signs (insert w s) :=
        mem_signs_false.2 ⟨w, Finset.mem_insert_self _ _, h⟩
      rcases Finset.mem_insert.1 (hsub hq) with heq | hq'
      · exact absurd heq (by simp)
      · exact hneg hq'
    · exfalso
      have hsub' : signs (insert w s) ⊆ signs s := by
        intro q hq
        rcases Finset.mem_insert.1 (hsub hq) with heq | hq'
        · exfalso
          subst heq
          obtain ⟨z, hz, hzi⟩ := mem_signs_true.1 hq
          rcases Finset.mem_insert.1 hz with rfl | hzs
          · omega
          · rw [hzero z hzs] at hzi; omega
        · exact hq'
      have hdsub : directions (insert w s) ⊆ directions s :=
        Finset.image_subset_image hsub'
      have := Finset.card_le_card hdsub
      omega
    · exact h
  have hbw : b < w := by
    have hne : b ≠ w := by
      intro hcon
      rw [← hcon] at hwj
      omega
    rcases ht.chain (Finset.mem_insert_of_mem hb) (Finset.mem_insert_self _ _) hne with h | h
    · exact lt_of_le_of_ne h hne
    · exact absurd (Pi.le_def.1 h j) (by omega)
  have hbot' : ∀ z ∈ insert w s, a ≤ z := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hzs
    · exact le_trans (hbot b hb) hbw.le
    · exact hbot z hzs
  have htop' : ∀ z ∈ insert w s, z ≤ w := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hzs
    · exact le_rfl
    · exact le_trans (htop z hzs) hbw.le
  have hstep : (insert w s).card = (step a w).card + 1 :=
    ht.card_eq_card_step_succ (Finset.mem_insert_of_mem ha) hbot'
      (Finset.mem_insert_self _ _) htop' (by omega)
  obtain ⟨i, hi1, hi2⟩ := ht.exists_eq_top_add_single ha hbot hb htop hbw hstep
  have hij : i = j := by
    by_contra hcon
    have h := hi2 j fun hjj => hcon hjj.symm
    omega
  subst hij
  refine funext fun j' => ?_
  rcases eq_or_ne j' i with rfl | hne
  · rw [raise_apply_self]; omega
  · rw [raise_apply_of_ne _ hne]; exact (hi2 j' hne).symm

/-- **Allowing one new negative label, a simplex with one more vertex than it has
directions extends only by lowering that coordinate below its least vertex.** -/
theorem extensions_eq_singleton_lower (hs : IsSimplex N s) (hN : 0 < N)
    (hcard : s.card = (directions s).card + 1) {a : Fin n → ℤ} (ha : a ∈ s)
    (hbot : ∀ z ∈ s, a ≤ z) {j : Fin n} (hpos : ((j, true) : Label n) ∉ signs s)
    (hneg : ((j, false) : Label n) ∉ signs s) :
    extensions N s (insert (j, false) (signs s)) = {lower a j} := by
  have hzero := eq_zero_of_not_mem_signs hpos hneg
  obtain ⟨b, hb, htop⟩ := hs.exists_top
  have haj : a j = 0 := hzero a ha
  have hN' : (1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
  have hmem : lower a j ∈ extensions N s (insert (j, false) (signs s)) := by
    refine mem_extensions.2 ⟨?_, ?_, ?_⟩
    · intro hcon
      have h := hzero _ hcon
      rw [lower_apply_self] at h
      omega
    · refine hs.insert_lower ha hbot (fun z hz => by rw [hzero z hz, haj]) ?_
      omega
    · rintro ⟨i, d⟩ hq
      by_cases hij : i = j
      · subst hij
        cases d
        · exact Finset.mem_insert_self _ _
        · exfalso
          obtain ⟨z, hz, hzi⟩ := mem_signs_true.1 hq
          rcases Finset.mem_insert.1 hz with rfl | hzs
          · rw [lower_apply_self] at hzi; omega
          · rw [hzero z hzs] at hzi; omega
      · refine Finset.mem_insert_of_mem ?_
        cases d
        · obtain ⟨z, hz, hzi⟩ := mem_signs_false.1 hq
          rcases Finset.mem_insert.1 hz with rfl | hzs
          · exact mem_signs_false.2 ⟨a, ha, by rwa [lower_apply_of_ne _ hij] at hzi⟩
          · exact mem_signs_false.2 ⟨z, hzs, hzi⟩
        · obtain ⟨z, hz, hzi⟩ := mem_signs_true.1 hq
          rcases Finset.mem_insert.1 hz with rfl | hzs
          · exact mem_signs_true.2 ⟨a, ha, by rwa [lower_apply_of_ne _ hij] at hzi⟩
          · exact mem_signs_true.2 ⟨z, hzs, hzi⟩
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨hmem, fun w hw => ?_⟩
  obtain ⟨hws, ht, hsub⟩ := mem_extensions.1 hw
  have hcardins : (insert w s).card = s.card + 1 := Finset.card_insert_of_notMem hws
  have hdle : (directions (insert w s)).card ≤ (directions s).card + 1 := by
    rw [← ht.card_signs]
    calc (signs (insert w s)).card ≤ (insert ((j, false) : Label n) (signs s)).card :=
          Finset.card_le_card hsub
      _ ≤ (signs s).card + 1 := Finset.card_insert_le _ _
      _ = (directions s).card + 1 := by rw [hs.card_signs]
  have hdge := ht.card_le_card_directions_succ
  have hdeq : (directions (insert w s)).card = (directions s).card + 1 := by omega
  have hwj : w j < 0 := by
    rcases lt_trichotomy (w j) 0 with h | h | h
    · exact h
    · exfalso
      have hsub' : signs (insert w s) ⊆ signs s := by
        intro q hq
        rcases Finset.mem_insert.1 (hsub hq) with heq | hq'
        · exfalso
          subst heq
          obtain ⟨z, hz, hzi⟩ := mem_signs_false.1 hq
          rcases Finset.mem_insert.1 hz with rfl | hzs
          · omega
          · rw [hzero z hzs] at hzi; omega
        · exact hq'
      have hdsub : directions (insert w s) ⊆ directions s :=
        Finset.image_subset_image hsub'
      have := Finset.card_le_card hdsub
      omega
    · exfalso
      have hq : ((j, true) : Label n) ∈ signs (insert w s) :=
        mem_signs_true.2 ⟨w, Finset.mem_insert_self _ _, h⟩
      rcases Finset.mem_insert.1 (hsub hq) with heq | hq'
      · exact absurd heq (by simp)
      · exact hpos hq'
  have hwa : w < a := by
    have hne : w ≠ a := by
      intro hcon
      rw [hcon] at hwj
      omega
    rcases ht.chain (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem ha) hne with h | h
    · exact lt_of_le_of_ne h hne
    · exact absurd (Pi.le_def.1 h j) (by omega)
  have hbot' : ∀ z ∈ insert w s, w ≤ z := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hzs
    · exact le_rfl
    · exact le_trans hwa.le (hbot z hzs)
  have htop' : ∀ z ∈ insert w s, z ≤ b := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hzs
    · exact le_trans hwa.le (htop a ha)
    · exact htop z hzs
  have hstep : (insert w s).card = (step w b).card + 1 :=
    ht.card_eq_card_step_succ (Finset.mem_insert_self _ _) hbot'
      (Finset.mem_insert_of_mem hb) htop' (by omega)
  obtain ⟨i, hi1, hi2⟩ := ht.exists_eq_add_single_bot ha hbot htop hwa hstep
  have hij : i = j := by
    by_contra hcon
    have h := hi2 j fun hjj => hcon hjj.symm
    omega
  subst hij
  refine funext fun j' => ?_
  rcases eq_or_ne j' i with rfl | hne
  · rw [lower_apply_self]; omega
  · rw [lower_apply_of_ne _ hne]; exact hi2 j' hne

/-- **A simplex with one more vertex than it has directions extends in exactly one way when
one further label is allowed.**

This is the shape of a happy simplex whose labels are distinct: it has one label beyond
its signs, and that label decides which end of the chain grows. -/
theorem card_extensions_eq_one (hs : IsSimplex N s) (hN : 0 < N)
    (hcard : s.card = (directions s).card + 1) {l : Label n} (hl : l ∉ signs s)
    (hl' : negLabel l ∉ signs s) : (extensions N s (insert l (signs s))).card = 1 := by
  obtain ⟨j, d⟩ := l
  have hpos : ((j, true) : Label n) ∉ signs s := by
    cases d
    · simpa [negLabel] using hl'
    · exact hl
  have hneg : ((j, false) : Label n) ∉ signs s := by
    cases d
    · exact hl
    · simpa [negLabel] using hl'
  cases d
  · obtain ⟨a, ha, hbot⟩ := hs.exists_bot
    rw [extensions_eq_singleton_lower hs hN hcard ha hbot hpos hneg, Finset.card_singleton]
  · obtain ⟨b, hb, htop⟩ := hs.exists_top
    rw [extensions_eq_singleton_raise hs hN hcard hb htop hpos hneg, Finset.card_singleton]

/- ### Simplices with as many vertices as directions

The remaining shape.  Such a simplex is one vertex short of filling its chain, and the
missing vertex can be supplied in exactly two ways, unless one coordinate sits at the
boundary of the cube, which blocks one of them. -/

/-- A point has rank zero relative to itself. -/
@[simp]
theorem rank_self (a : Fin n → ℤ) : rank a a = 0 := by
  simp [rank, step]

/-- **A simplex whose total step set spans all of its directions has exactly two extensions
keeping its signs.**

Its ranks miss a single value; the two vertices on either side of the gap differ by two
unit steps, and the new vertex takes one of the two intermediate positions. -/
theorem card_extensions_eq_two_of_full (hs : IsSimplex N s) {a b : Fin n → ℤ} (ha : a ∈ s)
    (hbot : ∀ z ∈ s, a ≤ z) (hb : b ∈ s) (htop : ∀ z ∈ s, z ≤ b)
    (hcard : s.card = (directions s).card) (hfull : (step a b).card = s.card) :
    (extensions N s (signs s)).card = 2 := by
  classical
  -- the ranks of `s` miss exactly one value below `s.card`
  have hrsub : s.image (rank a) ⊆ Finset.range (s.card + 1) := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
    refine Finset.mem_range.2 (Nat.lt_succ_of_le ?_)
    rw [← hfull]
    exact Finset.card_le_card (step_subset_step (htop x hx))
  have hrcard : (s.image (rank a)).card = s.card :=
    Finset.card_image_of_injOn (hs.injOn_rank ha hbot)
  have hmiss : (Finset.range (s.card + 1) \ s.image (rank a)).card = 1 := by
    rw [Finset.card_sdiff_of_subset hrsub, Finset.card_range, hrcard]
    omega
  obtain ⟨r, hr⟩ := Finset.card_eq_one.1 hmiss
  have hrmem : r ∈ Finset.range (s.card + 1) ∧ r ∉ s.image (rank a) :=
    Finset.mem_sdiff.1 (by rw [hr]; exact Finset.mem_singleton_self r)
  have hrothers : ∀ c, c ≤ s.card → c ≠ r → ∃ z ∈ s, rank a z = c := by
    intro c hc hcr
    have hcimg : c ∈ s.image (rank a) := by
      by_contra hcon
      have hmem : c ∈ Finset.range (s.card + 1) \ s.image (rank a) :=
        Finset.mem_sdiff.2 ⟨Finset.mem_range.2 (by omega), hcon⟩
      rw [hr] at hmem
      exact hcr (Finset.mem_singleton.1 hmem)
    obtain ⟨z, hz, hzc⟩ := Finset.mem_image.1 hcimg
    exact ⟨z, hz, hzc⟩
  have hr0 : r ≠ 0 := by
    intro h
    exact hrmem.2 (Finset.mem_image.2 ⟨a, ha, by rw [rank_self, h]⟩)
  have hrk : r ≠ s.card := by
    intro h
    exact hrmem.2 (Finset.mem_image.2 ⟨b, hb, by rw [h]; exact hfull⟩)
  have hrlt : r < s.card := by
    have := Finset.mem_range.1 hrmem.1
    omega
  -- the two vertices on either side of the gap
  obtain ⟨x, hx, hxr⟩ := hrothers (r - 1) (by omega) (by omega)
  obtain ⟨y, hy, hyr⟩ := hrothers (r + 1) (by omega) (by omega)
  have hxy : x < y := hs.lt_of_rank_lt ha hbot hx hy (by omega)
  have hcons : ∀ z ∈ s, ¬(x < z ∧ z < y) := by
    rintro z hz ⟨h1, h2⟩
    have h3 := hs.rank_lt_rank ha hbot hx hz h1
    have h4 := hs.rank_lt_rank ha hbot hz hy h2
    exact hrmem.2 (Finset.mem_image.2 ⟨z, hz, by omega⟩)
  -- they differ by two unit steps
  have hstepsub : step a x ⊆ step a y := step_subset_step hxy.le
  have hxc : (step a x).card = r - 1 := hxr
  have hyc : (step a y).card = r + 1 := hyr
  have hdiff : (step a y \ step a x).card = 2 := by
    rw [Finset.card_sdiff_of_subset hstepsub]
    omega
  obtain ⟨p, q, hpq, hpq2⟩ := Finset.card_eq_two.1 hdiff
  have hpmem : p ∈ step a y ∧ p ∉ step a x :=
    Finset.mem_sdiff.1 (by rw [hpq2]; exact Finset.mem_insert_self _ _)
  have hqmem : q ∈ step a y ∧ q ∉ step a x :=
    Finset.mem_sdiff.1 (by rw [hpq2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
  -- each of the two intermediate positions is an extension
  have hcand : ∀ p', p' ∈ step a y → p' ∉ step a x →
      raise x p' ∈ extensions N s (signs s) ∧ step a (raise x p') = insert p' (step a x) := by
    intro p' hp1 hp2
    have hxp : x p' = a p' := by
      have h := hs.eq_add_ite ha hbot hx p'
      rw [if_neg hp2] at h
      omega
    have hyp : y p' = a p' + 1 := by
      have h := hs.eq_add_ite ha hbot hy p'
      rw [if_pos hp1] at h
      omega
    have hle1 : x ≤ raise x p' := le_raise x p'
    have hle2 : raise x p' ≤ y := by
      refine Pi.le_def.2 fun j => ?_
      rcases eq_or_ne j p' with rfl | hne
      · rw [raise_apply_self]; omega
      · rw [raise_apply_of_ne _ hne]; exact Pi.le_def.1 hxy.le j
    have hstep' : step a (raise x p') = insert p' (step a x) := by
      ext j
      rcases eq_or_ne j p' with rfl | hne
      · refine ⟨fun _ => Finset.mem_insert_self _ _, fun _ => ?_⟩
        rw [mem_step, raise_apply_self]
        omega
      · rw [mem_step, raise_apply_of_ne _ hne, Finset.mem_insert]
        simp only [hne, false_or, mem_step]
    refine ⟨mem_extensions.2 ⟨?_, hs.insert_between hx hy hle1 hle2 hcons,
      signs_insert_subset_of_between hx hy hle1 hle2⟩, hstep'⟩
    intro hcon
    have hrank : rank a (raise x p') = r := by
      show (step a (raise x p')).card = r
      rw [hstep', Finset.card_insert_of_notMem hp2]
      omega
    exact hrmem.2 (Finset.mem_image.2 ⟨_, hcon, hrank⟩)
  obtain ⟨hpext, -⟩ := hcand p hpmem.1 hpmem.2
  obtain ⟨hqext, -⟩ := hcand q hqmem.1 hqmem.2
  -- and there are no others
  have hsetf : extensions N s (signs s) = {raise x p, raise x q} := by
    refine Finset.Subset.antisymm (fun w hw => ?_) (fun w hw => ?_)
    · obtain ⟨hws, ht, hsubs⟩ := mem_extensions.1 hw
      have hdle : (directions (insert w s)).card ≤ (step a b).card := by
        rw [← ht.card_signs]
        calc (signs (insert w s)).card ≤ (signs s).card := Finset.card_le_card hsubs
          _ = (directions s).card := hs.card_signs
          _ = (step a b).card := by omega
      obtain ⟨x', hx', y', hy', hx'w, hwy', hcons'⟩ :=
        exists_between_of_insert ht.chain hws ha hb (ht.not_lt_of_insert ha hb htop hdle)
          (ht.not_gt_of_insert ha hb hbot hdle)
      have hbot' : ∀ z ∈ insert w s, a ≤ z := by
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hzs
        · exact le_trans (hbot x' hx') hx'w.le
        · exact hbot z hzs
      have htop' : ∀ z ∈ insert w s, z ≤ b := by
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hzs
        · exact le_trans hwy'.le (htop y' hy')
        · exact htop z hzs
      -- the rank of the new vertex is the missing one
      have hrw : rank a w = r := by
        have hwle : rank a w ≤ s.card := by
          rw [← hfull]
          exact Finset.card_le_card (step_subset_step (htop' w (Finset.mem_insert_self _ _)))
        by_contra hcon
        obtain ⟨z, hz, hzr⟩ := hrothers (rank a w) hwle hcon
        have hwz : w = z := ht.injOn_rank (Finset.mem_insert_of_mem ha) hbot'
          (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hz) hzr.symm
        exact hws (by rw [hwz]; exact hz)
      have h3 : r < rank a y' := by
        rw [← hrw]
        exact ht.rank_lt_rank (Finset.mem_insert_of_mem ha) hbot'
          (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hy') hwy'
      have h1 : rank a x' < r := by
        rw [← hrw]
        exact ht.rank_lt_rank (Finset.mem_insert_of_mem ha) hbot'
          (Finset.mem_insert_of_mem hx') (Finset.mem_insert_self _ _) hx'w
      -- so the two neighbours are the two vertices on either side of the gap
      have hxx : x' = x := by
        by_contra hcon
        have h2 : rank a x' ≠ r - 1 := fun h =>
          hcon (hs.injOn_rank ha hbot hx' hx (by omega))
        obtain ⟨z, hz, hzr⟩ := hrothers (r - 1) (by omega) (by omega)
        exact hcons' z hz ⟨hs.lt_of_rank_lt ha hbot hx' hz (by omega),
          hs.lt_of_rank_lt ha hbot hz hy' (by omega)⟩
      have hyy : y' = y := by
        by_contra hcon
        have h2 : rank a y' ≠ r + 1 := fun h =>
          hcon (hs.injOn_rank ha hbot hy' hy (by omega))
        obtain ⟨z, hz, hzr⟩ := hrothers (r + 1) (by omega) (by omega)
        exact hcons' z hz ⟨hs.lt_of_rank_lt ha hbot hx' hz (by omega),
          hs.lt_of_rank_lt ha hbot hz hy' (by omega)⟩
      subst hxx
      subst hyy
      -- the new vertex adds exactly one of the two coordinates
      have hsub1 : step a x' ⊆ step a w := step_subset_step hx'w.le
      have hsub2 : step a w ⊆ step a y' := step_subset_step hwy'.le
      obtain ⟨i, hi1, hi2⟩ := Finset.exists_eq_insert_iff.2
        ⟨hsub1, show (step a x').card + 1 = (step a w).card by
          have : (step a w).card = r := hrw
          omega⟩
      have hiw : i ∈ step a w := by rw [← hi2]; exact Finset.mem_insert_self _ _
      have hi3 : i ∈ step a y' \ step a x' := Finset.mem_sdiff.2 ⟨hsub2 hiw, hi1⟩
      rw [hpq2] at hi3
      have hweq : w = raise x' i := by
        refine funext fun j => ?_
        have hwj := ht.eq_add_ite (Finset.mem_insert_of_mem ha) hbot'
          (Finset.mem_insert_self _ _) j
        have hxj := hs.eq_add_ite ha hbot hx' j
        rcases eq_or_ne j i with rfl | hne
        · rw [raise_apply_self, hwj, hxj, if_pos hiw, if_neg hi1]
          omega
        · rw [raise_apply_of_ne _ hne, hwj, hxj]
          have hiff : j ∈ step a w ↔ j ∈ step a x' := by
            rw [← hi2]
            simp only [Finset.mem_insert, hne, false_or]
          by_cases hj : j ∈ step a x'
          · rw [if_pos (hiff.2 hj), if_pos hj]
          · rw [if_neg fun h => hj (hiff.1 h), if_neg hj]
      rcases Finset.mem_insert.1 hi3 with rfl | hi4
      · rw [hweq]; exact Finset.mem_insert_self _ _
      · rw [Finset.mem_singleton] at hi4
        subst hi4
        rw [hweq]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · rcases Finset.mem_insert.1 hw with rfl | hw'
      · exact hpext
      · rw [Finset.mem_singleton] at hw'
        subst hw'
        exact hqext
  rw [hsetf, Finset.card_insert_of_notMem (by simpa using raise_ne_raise hpq),
    Finset.card_singleton]

/-- A saturated simplex with as many vertices as directions has exactly one constant
direction, and it is nonzero there. -/
theorem exists_const_direction {a b : Fin n → ℤ}
    (hbot : ∀ z ∈ s, a ≤ z) (htop : ∀ z ∈ s, z ≤ b)
    (hcard : s.card = (directions s).card) (hsat : s.card = (step a b).card + 1)
    (hsub : step a b ⊆ directions s) :
    ∃ c, (∀ i, i ∈ directions s → i ∉ step a b → i = c) ∧ (∀ z ∈ s, z c = a c) ∧
      a c ≠ 0 := by
  have hcs : (directions s \ step a b).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hcs
  obtain ⟨hcd, hcstep⟩ : c ∈ directions s ∧ c ∉ step a b :=
    Finset.mem_sdiff.1 (by rw [hc]; exact Finset.mem_singleton_self c)
  refine ⟨c, ?_, const_of_not_mem_step hbot htop hcstep, ?_⟩
  · intro i hi1 hi2
    have hmem : i ∈ directions s \ step a b := Finset.mem_sdiff.2 ⟨hi1, hi2⟩
    rw [hc] at hmem
    exact Finset.mem_singleton.1 hmem
  · obtain ⟨z, hz, hzc⟩ := mem_directions.1 hcd
    rwa [const_of_not_mem_step hbot htop hcstep z hz] at hzc

/-- Lowering the constant direction below the least vertex is an extension. -/
theorem lower_mem_extensions (hs : IsSimplex N s) {a : Fin n → ℤ} {c : Fin n} (ha : a ∈ s)
    (hbot : ∀ z ∈ s, a ≤ z) (hconst : ∀ z ∈ s, z c = a c) (hne : a c ≠ 0)
    (hgrid : -(N : ℤ) ≤ a c - 1) : lower a c ∈ extensions N s (signs s) := by
  refine mem_extensions.2 ⟨?_, hs.insert_lower ha hbot hconst hgrid,
    signs_insert_lower_subset ha hconst hne⟩
  intro hcon
  have h := hconst _ hcon
  rw [lower_apply_self] at h
  omega

/-- Raising the constant direction above the greatest vertex is an extension. -/
theorem raise_mem_extensions (hs : IsSimplex N s) {b : Fin n → ℤ} {c : Fin n} (hb : b ∈ s)
    (htop : ∀ z ∈ s, z ≤ b) (hconst : ∀ z ∈ s, z c = b c) (hne : b c ≠ 0)
    (hgrid : b c + 1 ≤ (N : ℤ)) : raise b c ∈ extensions N s (signs s) := by
  refine mem_extensions.2 ⟨?_, hs.insert_raise hb htop hconst hgrid,
    signs_insert_raise_subset hb hconst hne⟩
  intro hcon
  have h := hconst _ hcon
  rw [raise_apply_self] at h
  omega

/-- **A saturated simplex with as many vertices as directions extends only at the two ends
of its chain, in its one constant direction.** -/
theorem extensions_subset_of_saturated (hs : IsSimplex N s) {a b : Fin n → ℤ} (ha : a ∈ s)
    (hbot : ∀ z ∈ s, a ≤ z) (hb : b ∈ s) (htop : ∀ z ∈ s, z ≤ b)
    (hcard : s.card = (directions s).card) (hsat : s.card = (step a b).card + 1)
    {c : Fin n} (huniq : ∀ i, i ∈ directions s → i ∉ step a b → i = c) :
    extensions N s (signs s) ⊆ {lower a c, raise b c} := by
  intro w hw
  obtain ⟨hws, ht, hsubs⟩ := mem_extensions.1 hw
  have hdle : (directions (insert w s)).card ≤ (step a b).card + 1 := by
    rw [← ht.card_signs]
    calc (signs (insert w s)).card ≤ (signs s).card := Finset.card_le_card hsubs
      _ = (directions s).card := hs.card_signs
      _ = (step a b).card + 1 := by omega
  have hcardins : (insert w s).card = s.card + 1 := Finset.card_insert_of_notMem hws
  -- the new vertex lies below the least or above the greatest one
  have hpos : w < a ∨ b < w := by
    by_cases h1 : w < a
    · exact Or.inl h1
    by_cases h2 : b < w
    · exact Or.inr h2
    exfalso
    obtain ⟨x, hx, y, hy, hxw, hwy, -⟩ :=
      exists_between_of_insert ht.chain hws ha hb h1 h2
    exact ht.not_between_of_saturated ha hbot htop hws
      (le_trans (hbot x hx) hxw.le) (le_trans hwy.le (htop y hy)) hsat
  rcases hpos with hwa | hbw
  · have hbot' : ∀ z ∈ insert w s, w ≤ z := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hzs
      · exact le_rfl
      · exact le_of_lt (lt_of_lt_of_le hwa (hbot z hzs))
    have htop' : ∀ z ∈ insert w s, z ≤ b := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hzs
      · exact le_trans hwa.le (htop a ha)
      · exact htop z hzs
    have hstepw : (insert w s).card = (step w b).card + 1 := by
      have h1 : step a b ⊆ step w b := step_subset_step_base hwa.le
      have h2 : (step w b).card ≤ (directions (insert w s)).card :=
        Finset.card_le_card (step_subset_directions (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem hb))
      have h3 := ht.card_le_card_step_succ (Finset.mem_insert_self _ _) hbot' htop'
      have h4 := Finset.card_le_card h1
      omega
    obtain ⟨i, hi1, hi2⟩ := ht.exists_eq_add_single_bot ha hbot htop hwa hstepw
    have hconsti : ∀ z ∈ s, z i = a i := ht.const_of_insert_bot hbot hi1
    have hai : a i ≠ 0 := by
      intro h0
      have hmem : ((i, false) : Label n) ∈ signs (insert w s) :=
        mem_signs_false.2 ⟨w, Finset.mem_insert_self _ _, by omega⟩
      obtain ⟨z, hz, hzi⟩ := mem_signs_false.1 (hsubs hmem)
      rw [hconsti z hz] at hzi
      omega
    have hic : i = c := by
      refine huniq i (mem_directions.2 ⟨a, ha, hai⟩) ?_
      simp only [mem_step]
      have := hconsti b hb
      omega
    subst hic
    have hweq : w = lower a i := by
      refine funext fun j => ?_
      rcases eq_or_ne j i with rfl | hne
      · rw [lower_apply_self]; omega
      · rw [lower_apply_of_ne _ hne]; exact hi2 j hne
    rw [hweq]
    exact Finset.mem_insert_self _ _
  · have hbot' : ∀ z ∈ insert w s, a ≤ z := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hzs
      · exact le_trans (hbot b hb) hbw.le
      · exact hbot z hzs
    have htop' : ∀ z ∈ insert w s, z ≤ w := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hzs
      · exact le_rfl
      · exact le_trans (htop z hzs) hbw.le
    have hstepw : (insert w s).card = (step a w).card + 1 := by
      have h1 : step a b ⊆ step a w := step_subset_step hbw.le
      have h2 : (step a w).card ≤ (directions (insert w s)).card :=
        Finset.card_le_card (step_subset_directions (Finset.mem_insert_of_mem ha)
          (Finset.mem_insert_self _ _))
      have h3 := ht.card_le_card_step_succ (Finset.mem_insert_of_mem ha) hbot' htop'
      have h4 := Finset.card_le_card h1
      omega
    obtain ⟨i, hi1, hi2⟩ := ht.exists_eq_top_add_single ha hbot hb htop hbw hstepw
    have hconsti : ∀ z ∈ s, z i = b i := ht.const_of_insert_top htop hi1
    have hbi : b i ≠ 0 := by
      intro h0
      have hmem : ((i, true) : Label n) ∈ signs (insert w s) :=
        mem_signs_true.2 ⟨w, Finset.mem_insert_self _ _, by omega⟩
      obtain ⟨z, hz, hzi⟩ := mem_signs_true.1 (hsubs hmem)
      rw [hconsti z hz] at hzi
      omega
    have hic : i = c := by
      refine huniq i (mem_directions.2 ⟨b, hb, hbi⟩) ?_
      simp only [mem_step]
      have := hconsti a ha
      omega
    subst hic
    have hweq : w = raise b i := by
      refine funext fun j => ?_
      rcases eq_or_ne j i with rfl | hne
      · rw [raise_apply_self]; omega
      · rw [raise_apply_of_ne _ hne]; exact (hi2 j hne).symm
    rw [hweq]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- **A simplex with as many vertices as directions and no extremal coordinate has exactly
two extensions keeping its signs.** -/
theorem card_extensions_eq_two (hs : IsSimplex N s)
    (hcard : s.card = (directions s).card) (hext : ¬ IsExtremal N s) :
    (extensions N s (signs s)).card = 2 := by
  obtain ⟨a, ha, hbot⟩ := hs.exists_bot
  obtain ⟨b, hb, htop⟩ := hs.exists_top
  have hsub : step a b ⊆ directions s := step_subset_directions ha hb
  have hle : s.card ≤ (step a b).card + 1 := hs.card_le_card_step_succ ha hbot htop
  have hle2 : (step a b).card ≤ (directions s).card := Finset.card_le_card hsub
  rcases eq_or_lt_of_le hle2 with heq | hlt
  · exact card_extensions_eq_two_of_full hs ha hbot hb htop hcard (by omega)
  · have hsat : s.card = (step a b).card + 1 := by omega
    obtain ⟨c, huniq, hconst, hne⟩ :=
      exists_const_direction hbot htop hcard hsat hsub
    have hgrid := mem_grid.1 (hs.subset_grid ha) c
    have hbc : b c = a c := hconst b hb
    have hcN : a c ≠ (N : ℤ) := fun h =>
      hext ⟨c, Or.inl fun z hz => by rw [hconst z hz, h]⟩
    have hcN' : a c ≠ -(N : ℤ) := fun h =>
      hext ⟨c, Or.inr fun z hz => by rw [hconst z hz, h]⟩
    have h1 : lower a c ∈ extensions N s (signs s) :=
      lower_mem_extensions hs ha hbot hconst hne (by omega)
    have h2 : raise b c ∈ extensions N s (signs s) :=
      raise_mem_extensions hs hb htop (fun z hz => by rw [hconst z hz, hbc]) (by omega)
        (by omega)
    have hset : extensions N s (signs s) = {lower a c, raise b c} :=
      Finset.Subset.antisymm
        (extensions_subset_of_saturated hs ha hbot hb htop hcard hsat huniq) (by
          intro w hw
          rcases Finset.mem_insert.1 hw with rfl | hw'
          · exact h1
          · rw [Finset.mem_singleton] at hw'
            subst hw'
            exact h2)
    have hne2 : lower a c ∉ ({raise b c} : Finset (Fin n → ℤ)) := by
      simp only [Finset.mem_singleton]
      intro hcon
      have h := congrFun hcon c
      rw [lower_apply_self, raise_apply_self, hbc] at h
      omega
    rw [hset, Finset.card_insert_of_notMem hne2, Finset.card_singleton]

/-- **A simplex with as many vertices as directions and one extremal coordinate has exactly
one extension keeping its signs.**  The cube blocks the other one. -/
theorem card_extensions_eq_one_of_isExtremal (hs : IsSimplex N s) (hN : 0 < N)
    (hcard : s.card = (directions s).card) (hext : IsExtremal N s) :
    (extensions N s (signs s)).card = 1 := by
  obtain ⟨a, ha, hbot⟩ := hs.exists_bot
  obtain ⟨b, hb, htop⟩ := hs.exists_top
  obtain ⟨d, hd⟩ := hext
  have hN' : (1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
  have hsub : step a b ⊆ directions s := step_subset_directions ha hb
  have hle : s.card ≤ (step a b).card + 1 := hs.card_le_card_step_succ ha hbot htop
  have hle2 : (step a b).card ≤ (directions s).card := Finset.card_le_card hsub
  have hda : a d = (N : ℤ) ∨ a d = -(N : ℤ) := by
    rcases hd with h | h
    · exact Or.inl (h a ha)
    · exact Or.inr (h a ha)
  have hdb : b d = a d := by
    rcases hd with h | h
    · rw [h a ha, h b hb]
    · rw [h a ha, h b hb]
  have hdd : d ∈ directions s := mem_directions.2 ⟨a, ha, by omega⟩
  have hds : d ∉ step a b := by
    simp only [mem_step]
    omega
  have hlt : (step a b).card < (directions s).card :=
    lt_of_le_of_ne hle2 fun hcon => hds (by
      rw [Finset.eq_of_subset_of_card_le hsub (le_of_eq hcon.symm)]
      exact hdd)
  have hsat : s.card = (step a b).card + 1 := by omega
  obtain ⟨c, huniq, hconst, hne⟩ := exists_const_direction hbot htop hcard hsat hsub
  have hdc : d = c := huniq d hdd hds
  subst hdc
  have hgrid := mem_grid.1 (hs.subset_grid ha) d
  have hsubset := extensions_subset_of_saturated hs ha hbot hb htop hcard hsat huniq
  rcases hda with hac | hac
  · -- the coordinate sits at `N`, so only lowering it is possible
    have h1 : lower a d ∈ extensions N s (signs s) :=
      lower_mem_extensions hs ha hbot hconst hne (by omega)
    have h2 : raise b d ∉ extensions N s (signs s) := by
      intro hcon
      obtain ⟨-, ht, -⟩ := mem_extensions.1 hcon
      have h := mem_grid.1 (ht.subset_grid (Finset.mem_insert_self _ _)) d
      rw [raise_apply_self] at h
      omega
    refine Finset.card_eq_one.2 ⟨lower a d, Finset.Subset.antisymm (fun w hw => ?_)
      (fun w hw => ?_)⟩
    · rcases Finset.mem_insert.1 (hsubset hw) with heq | heq
      · rw [heq]
        exact Finset.mem_singleton_self _
      · rw [Finset.mem_singleton] at heq
        subst heq
        exact absurd hw h2
    · rw [Finset.mem_singleton] at hw
      subst hw
      exact h1
  · -- the coordinate sits at `-N`, so only raising it is possible
    have h1 : raise b d ∈ extensions N s (signs s) :=
      raise_mem_extensions hs hb htop (fun z hz => by rw [hconst z hz, hdb]) (by omega)
        (by omega)
    have h2 : lower a d ∉ extensions N s (signs s) := by
      intro hcon
      obtain ⟨-, ht, -⟩ := mem_extensions.1 hcon
      have h := mem_grid.1 (ht.subset_grid (Finset.mem_insert_self _ _)) d
      rw [lower_apply_self] at h
      omega
    refine Finset.card_eq_one.2 ⟨raise b d, Finset.Subset.antisymm (fun w hw => ?_)
      (fun w hw => ?_)⟩
    · rcases Finset.mem_insert.1 (hsubset hw) with heq | heq
      · subst heq
        exact absurd hw h2
      · rw [Finset.mem_singleton] at heq
        rw [heq]
        exact Finset.mem_singleton_self _
    · rw [Finset.mem_singleton] at hw
      subst hw
      exact h1

/- ### Reflection -/

/-- The reflection of a simplex in the origin is a simplex. -/
theorem IsSimplex.neg (hs : IsSimplex N s) : IsSimplex N (-s) where
  nonempty := hs.nonempty.neg
  subset_grid := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_neg.1 hx
    exact neg_mem_grid (hs.subset_grid hy)
  chain := by
    rintro x hx y hy hne
    obtain ⟨x', hx', rfl⟩ := Finset.mem_neg.1 hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_neg.1 hy
    have hne' : x' ≠ y' := fun h => hne (by rw [h])
    rcases hs.chain hx' hy' hne' with h | h
    · refine Or.inr (Pi.le_def.2 fun i => ?_)
      have := Pi.le_def.1 h i
      simp only [Pi.neg_apply]
      omega
    · refine Or.inl (Pi.le_def.2 fun i => ?_)
      have := Pi.le_def.1 h i
      simp only [Pi.neg_apply]
      omega
  sub_le_one := by
    intro x hx y hy i
    obtain ⟨x', hx', rfl⟩ := Finset.mem_neg.1 hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_neg.1 hy
    have h1 := hs.sub_le_one x' hx' y' hy' i
    have h2 := hs.sub_le_one y' hy' x' hx' i
    simp only [Pi.neg_apply]
    omega

/-- Reflection reverses every sign. -/
theorem mem_signs_neg {p : Label n} : p ∈ signs (-s) ↔ negLabel p ∈ signs s := by
  obtain ⟨i, b⟩ := p
  cases b
  · rw [mem_signs_false]
    show (∃ x ∈ -s, x i < 0) ↔ (i, true) ∈ signs s
    rw [mem_signs_true]
    constructor
    · rintro ⟨x, hx, hxi⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_neg.1 hx
      exact ⟨y, hy, by simpa using hxi⟩
    · rintro ⟨y, hy, hyi⟩
      exact ⟨-y, Finset.mem_neg.2 ⟨y, hy, rfl⟩, by simpa using hyi⟩
  · rw [mem_signs_true]
    show (∃ x ∈ -s, 0 < x i) ↔ (i, false) ∈ signs s
    rw [mem_signs_false]
    constructor
    · rintro ⟨x, hx, hxi⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_neg.1 hx
      exact ⟨y, hy, by simpa using hxi⟩
    · rintro ⟨y, hy, hyi⟩
      exact ⟨-y, Finset.mem_neg.2 ⟨y, hy, rfl⟩, by simpa using hyi⟩

/-- Reflection reverses the set of signs. -/
theorem signs_neg (s : Finset (Fin n → ℤ)) : signs (-s) = (signs s).image negLabel := by
  ext p
  rw [mem_signs_neg, mem_image_negLabel]

/-- Reflection preserves the directions, since reversing a label keeps its coordinate. -/
theorem directions_neg (s : Finset (Fin n → ℤ)) : directions (-s) = directions s := by
  rw [directions, directions, signs_neg, Finset.image_image]
  exact Finset.image_congr fun p _ => negLabel_fst p

end GridSimplex
end

noncomputable section
/-
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Ullrich
-/

/-
# Tucker's lemma

Tucker's lemma is the combinatorial form of the Borsuk–Ulam theorem.  Label every point of
the integer cube `[-N, N]ⁿ` by a coordinate together with a sign, so that antipodal
boundary points receive opposite labels.  Then some simplex of the Kuhn triangulation
carries two opposite labels.

The proof is a parity argument.  Call a simplex **happy** when every sign it carries also
occurs as a label on it, and call a happy simplex a **door** of a larger one when it is
that one with a vertex deleted and already carries all of its signs.  Counting the doors
from their two ends makes the total number of doors at a happy simplex even, so an even
number of happy simplices have an odd number of them.

Assuming no simplex carries two opposite labels, a happy simplex comes in one of three
shapes, according to whether it has as many vertices as directions or one more, and
whether its labels are distinct.  Each shape has exactly two doors, with two exceptions:
the origin alone, and the simplices with one coordinate at the boundary of the cube.
Reflection in the origin pairs the latter up, so an odd number of happy simplices have an
odd number of doors.  That is the contradiction.

## Main results

* `GridSimplex.IsHappy` — a simplex all of whose signs occur as labels on it.
* `GridSimplex.odd_deg_iff` — the happy simplices with an odd number of doors are the
  origin alone and those with a coordinate at the boundary of the cube.
* `GridSimplex.tucker` — Tucker's lemma.
-/

namespace Finset

/-- **A finite set carrying a fixed-point-free involution has even cardinality.**  Its
elements fall into pairs. -/
theorem even_card_of_involutive {α : Type*} [DecidableEq α] {B : Finset α} {f : α → α}
    (hmaps : ∀ x ∈ B, f x ∈ B) (hinv : ∀ x ∈ B, f (f x) = x) (hne : ∀ x ∈ B, f x ≠ x) :
    Even B.card := by
  suffices h : ∀ m : ℕ, ∀ C : Finset α, C.card ≤ m → (∀ x ∈ C, f x ∈ C) →
      (∀ x ∈ C, f (f x) = x) → (∀ x ∈ C, f x ≠ x) → Even C.card from
    h B.card B le_rfl hmaps hinv hne
  intro m
  induction m with
  | zero =>
    intro C hC _ _ _
    rw [Nat.le_zero.1 hC]
    exact ⟨0, rfl⟩
  | succ m ih =>
    intro C hC hmapsC hinvC hneC
    rcases C.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hfx : f x ∈ C := hmapsC x hx
      have hxfx : x ≠ f x := fun h => hneC x hx h.symm
      have hfxe : f x ∈ C.erase x := Finset.mem_erase.2 ⟨fun h => hxfx h.symm, hfx⟩
      have hpair : ({x, f x} : Finset α) ⊆ C := by
        intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy'
        · exact hx
        · rw [Finset.mem_singleton] at hy'
          subst hy'
          exact hfx
      have h2 : 2 ≤ C.card := by
        have h := Finset.card_le_card hpair
        rwa [Finset.card_insert_of_notMem (by simpa using hxfx), Finset.card_singleton] at h
      have hcard : C.card = ((C.erase x).erase (f x)).card + 2 := by
        rw [Finset.card_erase_of_mem hfxe, Finset.card_erase_of_mem hx]
        omega
      have hmapsD : ∀ y ∈ (C.erase x).erase (f x), f y ∈ (C.erase x).erase (f x) := by
        intro y hy
        rw [Finset.mem_erase, Finset.mem_erase] at hy ⊢
        obtain ⟨hy1, hy2, hy3⟩ := hy
        refine ⟨fun h => hy2 ?_, fun h => hy1 ?_, hmapsC y hy3⟩
        · rw [← hinvC y hy3, h, hinvC x hx]
        · rw [← hinvC y hy3, h]
      have hsubD : (C.erase x).erase (f x) ⊆ C :=
        (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have := ih ((C.erase x).erase (f x)) (by omega) hmapsD
        (fun y hy => hinvC y (hsubD hy)) (fun y hy => hneC y (hsubD hy))
      rw [hcard]
      exact this.add even_two

end Finset


open Finset
open scoped Pointwise

namespace GridSimplex

variable {n N : ℕ} {lam : (Fin n → ℤ) → Label n} {s : Finset (Fin n → ℤ)}

/- ### Labels on a simplex -/

/-- The labels occurring on a set of grid points. -/
def labels (lam : (Fin n → ℤ) → Label n) (s : Finset (Fin n → ℤ)) : Finset (Label n) :=
  s.image lam

/-- A label occurs on a set exactly when some point carries it. -/
@[simp]
theorem mem_labels {p : Label n} : p ∈ labels lam s ↔ ∃ x ∈ s, lam x = p :=
  Finset.mem_image

/-- A set carries at most as many labels as it has points. -/
theorem card_labels_le : (labels lam s).card ≤ s.card := Finset.card_image_le

/-- Labels of a subset are labels. -/
theorem labels_subset {t : Finset (Fin n → ℤ)} (hts : t ⊆ s) :
    labels lam t ⊆ labels lam s :=
  Finset.image_subset_image hts

/-- Reflecting a set of points reverses its labels, provided the labelling is antipodal
there. -/
theorem labels_neg_of_antipodal
    (h : ∀ x ∈ s, lam (-x) = negLabel (lam x)) :
    labels lam (-s) = (labels lam s).image negLabel := by
  ext p
  simp only [mem_labels, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_neg.1 hx
    exact ⟨lam y, ⟨y, hy, rfl⟩, (h y hy).symm ▸ rfl⟩
  · rintro ⟨q, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨-y, Finset.mem_neg.2 ⟨y, hy, rfl⟩, h y hy⟩

/- ### Happy simplices -/

/-- A simplex is **happy** for a labelling when every sign it carries occurs as a label on
it.  The parity argument runs over the happy simplices. -/
structure IsHappy (N : ℕ) (lam : (Fin n → ℤ) → Label n) (s : Finset (Fin n → ℤ)) :
    Prop where
  /-- A happy simplex is a simplex. -/
  isSimplex : IsSimplex N s
  /-- Every sign it carries occurs as a label. -/
  signs_subset : signs s ⊆ labels lam s

/-- A happy simplex has at least as many labels as directions. -/
theorem IsHappy.card_directions_le (h : IsHappy N lam s) :
    (directions s).card ≤ (labels lam s).card := by
  rw [← h.isSimplex.card_signs]
  exact Finset.card_le_card h.signs_subset

/-- **The three shapes of a happy simplex.**

Writing `k` for the number of directions, a happy simplex has either `k + 1` vertices and
`k + 1` labels, or `k + 1` vertices and `k` labels, or `k` vertices and `k` labels. -/
theorem IsHappy.shape (h : IsHappy N lam s) :
    (s.card = (directions s).card + 1 ∧ (labels lam s).card = (directions s).card + 1) ∨
      (s.card = (directions s).card + 1 ∧ (labels lam s).card = (directions s).card) ∨
      (s.card = (directions s).card ∧ (labels lam s).card = (directions s).card) := by
  have h1 : (directions s).card ≤ (labels lam s).card := h.card_directions_le
  have h2 : (labels lam s).card ≤ s.card := card_labels_le
  have h3 : s.card ≤ (directions s).card + 1 := h.isSimplex.card_le_card_directions_succ
  omega

/- ### Doors

Two happy simplices are joined when one is obtained from the other by deleting a vertex
and already carries all of its signs.  The parity argument counts these incidences twice,
once from each end. -/

/-- `σ` is a **door** of `τ`: it is `τ` with one vertex deleted, still nonempty, and it
already carries every sign of `τ`. -/
structure IsDoor (N : ℕ) (lam : (Fin n → ℤ) → Label n) (σ τ : Finset (Fin n → ℤ)) :
    Prop where
  /-- The larger set is a simplex. -/
  isSimplex : IsSimplex N τ
  /-- The smaller one is contained in it. -/
  subset : σ ⊆ τ
  /-- with one vertex fewer. -/
  card_succ : σ.card + 1 = τ.card
  /-- The smaller one is not empty. -/
  nonempty : σ.Nonempty
  /-- Every sign of the larger one already occurs as a label on the smaller one. -/
  signs_subset : signs τ ⊆ labels lam σ

/-- The smaller end of a door is happy. -/
theorem IsDoor.happy_left {σ τ : Finset (Fin n → ℤ)} (h : IsDoor N lam σ τ) :
    IsHappy N lam σ where
  isSimplex := h.isSimplex.subset h.subset h.nonempty
  signs_subset := (_root_.GridSimplex.signs_subset h.subset).trans h.signs_subset

/-- The larger end of a door is happy. -/
theorem IsDoor.happy_right {σ τ : Finset (Fin n → ℤ)} (h : IsDoor N lam σ τ) :
    IsHappy N lam τ where
  isSimplex := h.isSimplex
  signs_subset := h.signs_subset.trans (_root_.GridSimplex.labels_subset h.subset)

/- ### Counting incidences -/

open scoped Classical in
/-- The happy simplices of the grid, as a finite set. -/
noncomputable def happySet (N : ℕ) (lam : (Fin n → ℤ) → Label n) :
    Finset (Finset (Fin n → ℤ)) :=
  (grid n N).powerset.filter (IsHappy N lam)

/-- A happy simplex belongs to `happySet`. -/
theorem mem_happySet {N : ℕ} : s ∈ happySet N lam ↔ IsHappy N lam s := by
  classical
  rw [happySet, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.isSimplex.subset_grid, h⟩⟩

open scoped Classical in
/-- The number of doors above a happy simplex. -/
noncomputable def upDeg (N : ℕ) (lam : (Fin n → ℤ) → Label n)
    (σ : Finset (Fin n → ℤ)) : ℕ :=
  ((happySet N lam).filter (IsDoor N lam σ)).card

open scoped Classical in
/-- The number of doors below a happy simplex. -/
noncomputable def downDeg (N : ℕ) (lam : (Fin n → ℤ) → Label n)
    (τ : Finset (Fin n → ℤ)) : ℕ :=
  ((happySet N lam).filter fun σ => IsDoor N lam σ τ).card

/-- The degree of a happy simplex in the incidence graph. -/
noncomputable def deg (N : ℕ) (lam : (Fin n → ℤ) → Label n)
    (σ : Finset (Fin n → ℤ)) : ℕ :=
  upDeg N lam σ + downDeg N lam σ

/-- **Every door is counted once from each end**, so the two degree sums agree.  Both are
the number of doors, summed in the two possible orders. -/
theorem sum_upDeg_eq_sum_downDeg (N : ℕ) (lam : (Fin n → ℤ) → Label n) :
    ∑ σ ∈ happySet N lam, upDeg N lam σ = ∑ τ ∈ happySet N lam, downDeg N lam τ := by
  classical
  simp only [upDeg, downDeg, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

/-- The total degree is even, because it counts every door twice. -/
theorem even_sum_deg (N : ℕ) (lam : (Fin n → ℤ) → Label n) :
    Even (∑ σ ∈ happySet N lam, deg N lam σ) := by
  have hsplit : ∑ σ ∈ happySet N lam, deg N lam σ =
      (∑ σ ∈ happySet N lam, upDeg N lam σ) +
        ∑ σ ∈ happySet N lam, downDeg N lam σ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ => rfl
  rw [hsplit, ← sum_upDeg_eq_sum_downDeg]
  exact ⟨_, rfl⟩

/-- **The number of happy simplices of odd degree is even.** -/
theorem even_card_odd_deg (N : ℕ) (lam : (Fin n → ℤ) → Label n) :
    Even ((happySet N lam).filter fun σ => Odd (deg N lam σ)).card := by
  classical
  exact (Finset.even_sum_iff_even_card_odd _).1 (even_sum_deg N lam)

/-- In the two shapes with as many labels as vertices, the labelling is injective on the
simplex. -/
theorem injOn_lam_of_card (hcard : (labels lam s).card = s.card) : Set.InjOn lam s := by
  refine Finset.injOn_of_card_image_eq ?_
  rw [← labels]
  exact hcard

/-- Deleting a vertex from a simplex on which the labelling is injective removes exactly
its label. -/
theorem labels_erase_of_injOn (hinj : Set.InjOn lam s) {w : Fin n → ℤ} (hw : w ∈ s) :
    labels lam (s.erase w) = (labels lam s).erase (lam w) := by
  ext p
  constructor
  · intro hp
    obtain ⟨x, hx, rfl⟩ := mem_labels.1 hp
    obtain ⟨hxw, hxs⟩ := Finset.mem_erase.1 hx
    exact Finset.mem_erase.2
      ⟨fun hcon => hxw (hinj hxs hw hcon), mem_labels.2 ⟨x, hxs, rfl⟩⟩
  · intro hp
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 hp
    obtain ⟨x, hx, rfl⟩ := mem_labels.1 hmem
    exact mem_labels.2 ⟨x, Finset.mem_erase.2 ⟨fun hcon => hne (by rw [hcon]), hx⟩, rfl⟩

/- ### Doors as insertions and deletions

The doors above a happy simplex are its extensions by one vertex, and the doors below it
are its deletions of one vertex.  This turns both degrees into counts of vertices. -/

open scoped Classical in
/-- The doors above a happy simplex are the vertices extending it without adding a label
it does not already carry. -/
theorem upDeg_eq_card_extensions (h : IsHappy N lam s) :
    upDeg N lam s = (extensions N s (labels lam s)).card := by
  classical
  have hdoor : ∀ w ∈ extensions N s (labels lam s), IsDoor N lam s (insert w s) := by
    intro w hw
    obtain ⟨hws, ht, hsub⟩ := mem_extensions.1 hw
    exact { isSimplex := ht
            subset := Finset.subset_insert _ _
            card_succ := (Finset.card_insert_of_notMem hws).symm
            nonempty := h.isSimplex.nonempty
            signs_subset := hsub }
  refine (Finset.card_nbij (fun w => insert w s) (fun w hw => ?_) (fun w₁ h₁ w₂ h₂ heq => ?_)
    (fun τ hτ => ?_)).symm
  · rw [Finset.mem_coe] at hw
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨mem_happySet.2 (hdoor w hw).happy_right, hdoor w hw⟩
  · rw [Finset.mem_coe, mem_extensions] at h₁
    have heq' : insert w₁ s = insert w₂ s := heq
    have hmem : w₁ ∈ insert w₂ s := by
      rw [← heq']
      exact Finset.mem_insert_self w₁ s
    rcases Finset.mem_insert.1 hmem with hcase | hcase
    · exact hcase
    · exact absurd hcase h₁.1
  · rw [Finset.mem_coe, Finset.mem_filter] at hτ
    obtain ⟨w, hws, hins⟩ := Finset.exists_eq_insert_iff.2 ⟨hτ.2.subset, hτ.2.card_succ⟩
    refine ⟨w, ?_, hins⟩
    rw [Finset.mem_coe, mem_extensions]
    refine ⟨hws, by rw [hins]; exact hτ.2.isSimplex, by rw [hins]; exact hτ.2.signs_subset⟩

open scoped Classical in
/-- The doors below a happy simplex are the vertices whose deletion leaves a nonempty set
still carrying all of its signs. -/
theorem downDeg_eq_card_filter (hs : IsSimplex N s) :
    downDeg N lam s =
      (s.filter fun w => (s.erase w).Nonempty ∧ signs s ⊆ labels lam (s.erase w)).card := by
  classical
  refine (Finset.card_nbij (fun w => s.erase w) (fun w hw => ?_) (fun w₁ h₁ w₂ h₂ heq => ?_)
    (fun σ hσ => ?_)).symm
  · rw [Finset.mem_coe, Finset.mem_filter] at hw
    obtain ⟨hws, hne, hsub⟩ := hw
    have hpos : 0 < s.card := Finset.card_pos.2 ⟨w, hws⟩
    have hd : IsDoor N lam (s.erase w) s :=
      { isSimplex := hs
        subset := Finset.erase_subset _ _
        card_succ := by rw [Finset.card_erase_of_mem hws]; omega
        nonempty := hne
        signs_subset := hsub }
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨mem_happySet.2 hd.happy_left, hd⟩
  · rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    exact Finset.erase_injOn s h₁.1 h₂.1 heq
  · rw [Finset.mem_coe, Finset.mem_filter] at hσ
    obtain ⟨w, hws, hins⟩ := Finset.exists_eq_insert_iff.2 ⟨hσ.2.subset, hσ.2.card_succ⟩
    have hwmem : w ∈ s := by
      rw [← hins]
      exact Finset.mem_insert_self w σ
    have herase : s.erase w = σ := by rw [← hins, Finset.erase_insert hws]
    refine ⟨w, ?_, herase⟩
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨hwmem, by rw [herase]; exact hσ.2.nonempty, by rw [herase]; exact hσ.2.signs_subset⟩

/- ### Labellings without a complementary edge

Tucker's lemma is proved by contradiction, so the whole degree computation runs under the
assumption that no simplex carries a pair of opposite labels. -/

/-- A labelling **separates** when no simplex of the grid carries a pair of opposite
labels.  Tucker's lemma says that a labelling antipodal on the boundary never does. -/
def Separates (N : ℕ) (lam : (Fin n → ℤ) → Label n) : Prop :=
  ∀ t : Finset (Fin n → ℤ), IsSimplex N t → ∀ x ∈ t, ∀ y ∈ t, lam x ≠ negLabel (lam y)

/-- Under a separating labelling a simplex carries no pair of opposite labels. -/
theorem Separates.negLabel_not_mem_labels (hsep : Separates N lam) (hs : IsSimplex N s)
    {l : Label n} (hl : l ∈ labels lam s) : negLabel l ∉ labels lam s := by
  intro hcon
  obtain ⟨x, hx, rfl⟩ := mem_labels.1 hl
  obtain ⟨y, hy, hy'⟩ := mem_labels.1 hcon
  exact hsep s hs y hy x hx hy'

/- ### The shape of a happy simplex, in detail -/

/-- A happy simplex with as many labels as directions carries exactly its signs. -/
theorem IsHappy.labels_eq_signs (h : IsHappy N lam s)
    (hl : (labels lam s).card = (directions s).card) : labels lam s = signs s :=
  (Finset.eq_of_subset_of_card_le h.signs_subset
    (by rw [hl, h.isSimplex.card_signs])).symm

/-- A happy simplex with one more label than directions carries exactly one label beyond
its signs. -/
theorem IsHappy.exists_extra_label (h : IsHappy N lam s)
    (hl : (labels lam s).card = (directions s).card + 1) :
    ∃ l, l ∉ signs s ∧ labels lam s = insert l (signs s) := by
  classical
  have hsigns : (signs s).card = (directions s).card := h.isSimplex.card_signs
  have hcs : (labels lam s \ signs s).card = 1 := by
    rw [Finset.card_sdiff_of_subset h.signs_subset]
    omega
  obtain ⟨l, hlset⟩ := Finset.card_eq_one.1 hcs
  obtain ⟨hlmem, hlnot⟩ : l ∈ labels lam s ∧ l ∉ signs s :=
    Finset.mem_sdiff.1 (by rw [hlset]; exact Finset.mem_singleton_self l)
  refine ⟨l, hlnot, (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hlmem h.signs_subset) ?_).symm⟩
  rw [Finset.card_insert_of_notMem hlnot]
  omega

/-- Deleting a vertex keeps all the signs exactly when its label is not a sign. -/
theorem subset_labels_erase_iff (hinj : Set.InjOn lam s) (hsub : signs s ⊆ labels lam s)
    {w : Fin n → ℤ} (hw : w ∈ s) :
    signs s ⊆ labels lam (s.erase w) ↔ lam w ∉ signs s := by
  classical
  rw [labels_erase_of_injOn hinj hw]
  constructor
  · intro h hcon
    exact (Finset.mem_erase.1 (h hcon)).1 rfl
  · intro h q hq
    exact Finset.mem_erase.2 ⟨fun hcon => h (hcon ▸ hq), hsub hq⟩

/-- Exactly one vertex carries a given label when the labelling is injective. -/
theorem card_filter_lam_eq {l : Label n} [DecidablePred fun w : Fin n → ℤ => lam w = l]
    (hinj : Set.InjOn lam s) (hl : l ∈ labels lam s) :
    (s.filter fun w => lam w = l).card = 1 := by
  obtain ⟨x, hx, hxl⟩ := mem_labels.1 hl
  refine Finset.card_eq_one.2 ⟨x, ?_⟩
  ext y
  simp only [Finset.mem_filter, Finset.mem_singleton]
  exact ⟨fun hy => hinj hy.1 hx (by rw [hy.2, hxl]), fun hy => ⟨hy ▸ hx, hy ▸ hxl⟩⟩

/- ### The degree of a happy simplex

A happy simplex has degree two, except for the origin alone and for those with one
coordinate at the boundary of the cube, which have degree one. -/

/-- A happy simplex with one more vertex and one more label than it has directions has
exactly one door above it. -/
theorem upDeg_eq_one_of_card_eq_succ (hsep : Separates N lam) (hN : 0 < N)
    (h : IsHappy N lam s) (hv : s.card = (directions s).card + 1)
    (hl : (labels lam s).card = (directions s).card + 1) : upDeg N lam s = 1 := by
  obtain ⟨l, hlnot, hlabels⟩ := h.exists_extra_label hl
  rw [upDeg_eq_card_extensions h, hlabels]
  refine card_extensions_eq_one h.isSimplex hN hv hlnot fun hcon => ?_
  have h1 : l ∈ labels lam s := by
    rw [hlabels]
    exact Finset.mem_insert_self _ _
  exact hsep.negLabel_not_mem_labels h.isSimplex h1 (h.signs_subset hcon)

open scoped Classical in
/-- A happy simplex with one more vertex and one more label than it has directions, and
with more than one vertex, has exactly one door below it. -/
theorem downDeg_eq_one_of_card_eq_succ (h : IsHappy N lam s)
    (hv : s.card = (directions s).card + 1)
    (hl : (labels lam s).card = (directions s).card + 1) (h2 : 2 ≤ s.card) :
    downDeg N lam s = 1 := by
  classical
  obtain ⟨l, hlnot, hlabels⟩ := h.exists_extra_label hl
  have hinj : Set.InjOn lam s := injOn_lam_of_card (by omega)
  rw [downDeg_eq_card_filter h.isSimplex]
  have hfilter : (s.filter fun w => (s.erase w).Nonempty ∧ signs s ⊆ labels lam (s.erase w))
      = s.filter fun w => lam w = l := by
    refine Finset.filter_congr fun w hw => ?_
    have hne : (s.erase w).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hw]
      omega
    rw [subset_labels_erase_iff hinj h.signs_subset hw]
    constructor
    · rintro ⟨-, hns⟩
      have hmem : lam w ∈ labels lam s := mem_labels.2 ⟨w, hw, rfl⟩
      rw [hlabels, Finset.mem_insert] at hmem
      rcases hmem with hcase | hcase
      · exact hcase
      · exact absurd hcase hns
    · intro heq
      exact ⟨hne, by rw [heq]; exact hlnot⟩
  rw [hfilter]
  exact card_filter_lam_eq hinj (by rw [hlabels]; exact Finset.mem_insert_self _ _)

open scoped Classical in
/-- A single vertex has no door below it. -/
theorem downDeg_eq_zero_of_card_eq_one (hs : IsSimplex N s) (h1 : s.card = 1) :
    downDeg N lam s = 0 := by
  classical
  rw [downDeg_eq_card_filter hs, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw hcon
  have hpos := Finset.card_pos.2 hcon.1
  rw [Finset.card_erase_of_mem hw, h1] at hpos
  omega

/-- A happy simplex with one more vertex than labels has no door above it. -/
theorem upDeg_eq_zero_of_card_labels_eq (h : IsHappy N lam s)
    (hv : s.card = (directions s).card + 1)
    (hl : (labels lam s).card = (directions s).card) : upDeg N lam s = 0 := by
  rw [upDeg_eq_card_extensions h, h.labels_eq_signs hl, extensions_eq_empty h.isSimplex hv,
    Finset.card_empty]

open scoped Classical in
/-- A happy simplex with one more vertex than labels has exactly two doors below it: the
two vertices sharing a label. -/
theorem downDeg_eq_two_of_card_labels_eq (h : IsHappy N lam s)
    (hv : s.card = (directions s).card + 1)
    (hl : (labels lam s).card = (directions s).card) : downDeg N lam s = 2 := by
  classical
  have hls : labels lam s = signs s := h.labels_eq_signs hl
  have hlt : (labels lam s).card < s.card := by omega
  obtain ⟨u, hu, v, hv', huv, huvl⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
      (fun x hx => mem_labels.2 ⟨x, hx, rfl⟩)
  have hvu : v ∈ s.erase u := Finset.mem_erase.2 ⟨fun hc => huv hc.symm, hv'⟩
  have huv' : u ∈ s.erase v := Finset.mem_erase.2 ⟨huv, hu⟩
  -- deleting either of the two leaves all the labels
  have hlabels : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → lam x = lam y →
      labels lam (s.erase x) = labels lam s := by
    intro x hx y hy hxy hxyl
    refine Finset.Subset.antisymm (labels_subset (Finset.erase_subset _ _)) fun q hq => ?_
    obtain ⟨z, hz, rfl⟩ := mem_labels.1 hq
    rcases eq_or_ne z x with rfl | hzx
    · exact mem_labels.2 ⟨y, Finset.mem_erase.2 ⟨fun hc => hxy hc.symm, hy⟩, hxyl.symm⟩
    · exact mem_labels.2 ⟨z, Finset.mem_erase.2 ⟨hzx, hz⟩, rfl⟩
  have hlu : labels lam (s.erase u) = labels lam s := hlabels u hu v hv' huv huvl
  have hlv : labels lam (s.erase v) = labels lam s :=
    hlabels v hv' u hu (fun hc => huv hc.symm) huvl.symm
  -- outside the two, the labelling is injective
  have hinj : Set.InjOn lam (s.erase u) := by
    refine injOn_lam_of_card ?_
    rw [hlu, Finset.card_erase_of_mem hu]
    omega
  rw [downDeg_eq_card_filter h.isSimplex]
  have hfilter : (s.filter fun w => (s.erase w).Nonempty ∧ signs s ⊆ labels lam (s.erase w))
      = {u, v} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hw, -, hsub⟩
      -- the label of `w` survives the deletion, so some other vertex carries it
      have hmem : lam w ∈ labels lam (s.erase w) := by
        rw [← hls] at hsub
        exact hsub (mem_labels.2 ⟨w, hw, rfl⟩)
      obtain ⟨z, hz, hzl⟩ := mem_labels.1 hmem
      obtain ⟨hzw, hzs⟩ := Finset.mem_erase.1 hz
      by_contra hcon
      have hwu : w ≠ u := fun hc => hcon (Or.inl hc)
      have hwv : w ≠ v := fun hc => hcon (Or.inr hc)
      rcases eq_or_ne z u with rfl | hzu
      · exact hwv (hinj (Finset.mem_erase.2 ⟨hwu, hw⟩) hvu (by rw [← hzl, huvl]))
      · exact hzw (hinj (Finset.mem_erase.2 ⟨hzu, hzs⟩) (Finset.mem_erase.2 ⟨hwu, hw⟩) hzl)
    · rintro (rfl | rfl)
      · exact ⟨hu, ⟨v, hvu⟩, by rw [hlu, hls]⟩
      · exact ⟨hv', ⟨u, huv'⟩, by rw [hlv, hls]⟩
  rw [hfilter, Finset.card_insert_of_notMem (by simpa using huv), Finset.card_singleton]

open scoped Classical in
/-- A happy simplex with as many vertices as directions has no door below it. -/
theorem downDeg_eq_zero_of_card_eq (h : IsHappy N lam s)
    (hv : s.card = (directions s).card)
    (hl : (labels lam s).card = (directions s).card) : downDeg N lam s = 0 := by
  classical
  have hls : labels lam s = signs s := h.labels_eq_signs hl
  have hinj : Set.InjOn lam s := injOn_lam_of_card (by omega)
  rw [downDeg_eq_card_filter h.isSimplex, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw hcon
  refine (subset_labels_erase_iff hinj h.signs_subset hw).1 hcon.2 ?_
  rw [← hls]
  exact mem_labels.2 ⟨w, hw, rfl⟩

/-- A happy simplex with as many vertices as directions and no extremal coordinate has
exactly two doors above it. -/
theorem upDeg_eq_two_of_card_eq (h : IsHappy N lam s) (hv : s.card = (directions s).card)
    (hl : (labels lam s).card = (directions s).card) (hext : ¬ IsExtremal N s) :
    upDeg N lam s = 2 := by
  rw [upDeg_eq_card_extensions h, h.labels_eq_signs hl]
  exact card_extensions_eq_two h.isSimplex hv hext

/-- A happy simplex with as many vertices as directions and one extremal coordinate has
exactly one door above it: the cube blocks the other. -/
theorem upDeg_eq_one_of_card_eq (hN : 0 < N) (h : IsHappy N lam s)
    (hv : s.card = (directions s).card)
    (hl : (labels lam s).card = (directions s).card) (hext : IsExtremal N s) :
    upDeg N lam s = 1 := by
  rw [upDeg_eq_card_extensions h, h.labels_eq_signs hl]
  exact card_extensions_eq_one_of_isExtremal h.isSimplex hN hv hext

/-- **A happy simplex has odd degree exactly when it is the origin alone or has one
coordinate at the boundary of the cube.**

Every other happy simplex has degree two: it is joined to exactly two others. -/
theorem odd_deg_iff (hsep : Separates N lam) (hN : 0 < N) (h : IsHappy N lam s) :
    Odd (deg N lam s) ↔
      s = {0} ∨ (s.card = (directions s).card ∧ IsExtremal N s) := by
  by_cases hb : s.card = (directions s).card
  · -- as many vertices as directions
    have hl : (labels lam s).card = (directions s).card := by
      rcases h.shape with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h2⟩
      · omega
      · omega
      · exact h2
    have hzero : s ≠ {0} := by
      intro hc
      rw [hc, Finset.card_singleton, directions_singleton_zero, Finset.card_empty] at hb
      omega
    by_cases hext : IsExtremal N s
    · simp only [deg, upDeg_eq_one_of_card_eq hN h hb hl hext,
        downDeg_eq_zero_of_card_eq h hb hl]
      exact ⟨fun _ => Or.inr ⟨hb, hext⟩, fun _ => by decide⟩
    · simp only [deg, upDeg_eq_two_of_card_eq h hb hl hext, downDeg_eq_zero_of_card_eq h hb hl]
      constructor
      · intro hodd
        exact absurd hodd (by decide)
      · rintro (hc | ⟨-, hc⟩)
        · exact absurd hc hzero
        · exact absurd hc hext
  · -- one more vertex than directions
    have hv : s.card = (directions s).card + 1 := by
      rcases h.shape with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
    have hnotb : ¬(s.card = (directions s).card ∧ IsExtremal N s) := fun hc => hb hc.1
    rcases h.shape with ⟨-, hl⟩ | ⟨-, hl⟩ | ⟨h1, -⟩
    · -- distinct labels
      by_cases h2 : 2 ≤ s.card
      · have hzero : s ≠ {0} := by
          intro hc
          rw [hc, Finset.card_singleton] at h2
          omega
        simp only [deg, upDeg_eq_one_of_card_eq_succ hsep hN h hv hl,
          downDeg_eq_one_of_card_eq_succ h hv hl h2]
        constructor
        · intro hodd
          exact absurd hodd (by decide)
        · rintro (hc | hc)
          · exact absurd hc hzero
          · exact absurd hc hnotb
      · have h1 : s.card = 1 := by omega
        have hzero : s = {0} := eq_singleton_zero h.isSimplex h1 (by omega)
        simp only [deg, upDeg_eq_one_of_card_eq_succ hsep hN h hv hl,
          downDeg_eq_zero_of_card_eq_one h.isSimplex h1]
        exact ⟨fun _ => Or.inl hzero, fun _ => by decide⟩
    · -- one repeated label
      have hzero : s ≠ {0} := by
        intro hc
        have hpos : 0 < (labels lam s).card :=
          Finset.card_pos.2 (Finset.Nonempty.image h.isSimplex.nonempty lam)
        have hd : (directions s).card = 0 := by
          rw [hc, directions_singleton_zero, Finset.card_empty]
        omega
      simp only [deg, upDeg_eq_zero_of_card_labels_eq h hv hl,
        downDeg_eq_two_of_card_labels_eq h hv hl]
      constructor
      · intro hodd
        exact absurd hodd (by decide)
      · rintro (hc | hc)
        · exact absurd hc hzero
        · exact absurd hc hnotb
    · omega

/- ### Tucker's lemma -/

/-- **Tucker's lemma.**

Label every point of the integer cube `[-N, N]ⁿ` by a coordinate together with a sign, so
that antipodal boundary points get opposite labels.  Then two points of one simplex of the
Kuhn triangulation carry opposite labels.

The proof counts the doors between happy simplices in two ways.  All but two kinds of
happy simplex have exactly two doors; the exceptions are the origin alone and the
simplices with one coordinate at the boundary of the cube, and reflection in the origin
pairs the latter up.  So the number of happy simplices of odd degree is odd, while
counting the doors from both ends makes it even. -/
theorem tucker (hN : 0 < N) (lam : (Fin n → ℤ) → Label n)
    (hlam : ∀ v ∈ grid n N, IsBoundary N v → lam (-v) = negLabel (lam v)) :
    ∃ u ∈ grid n N, ∃ w ∈ grid n N, u ≤ w ∧ (∀ i, w i - u i ≤ 1) ∧
      lam u = negLabel (lam w) := by
  classical
  by_contra hcon
  -- without such a pair, no simplex carries opposite labels
  have hsep : Separates N lam := by
    intro t ht x hx y hy heq
    refine hcon ?_
    rcases eq_or_ne x y with rfl | hne
    · exact ⟨x, ht.subset_grid hx, x, ht.subset_grid hx, le_rfl, fun i => by omega, heq⟩
    rcases ht.chain hx hy hne with hxy | hxy
    · exact ⟨x, ht.subset_grid hx, y, ht.subset_grid hy, hxy,
        fun i => ht.sub_le_one x hx y hy i, heq⟩
    · refine ⟨y, ht.subset_grid hy, x, ht.subset_grid hx, hxy,
        fun i => ht.sub_le_one y hy x hx i, ?_⟩
      rw [heq, negLabel_negLabel]
  -- the origin alone is happy
  have hzerohappy : IsHappy N lam ({0} : Finset (Fin n → ℤ)) :=
    { isSimplex := isSimplex_singleton zero_mem_grid
      signs_subset := by
        rw [signs_singleton_zero]
        exact Finset.empty_subset _ }
  have hzeromem : ({0} : Finset (Fin n → ℤ)) ∈ happySet N lam := mem_happySet.2 hzerohappy
  -- the happy simplices of odd degree are the origin and the extremal faces
  have hoddset : ((happySet N lam).filter fun t => Odd (deg N lam t)) =
      insert ({0} : Finset (Fin n → ℤ))
        ((happySet N lam).filter fun t => t.card = (directions t).card ∧ IsExtremal N t) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨ht, hodd⟩
      rcases (odd_deg_iff hsep hN (mem_happySet.1 ht)).1 hodd with hc | hc
      · exact Or.inl hc
      · exact Or.inr ⟨ht, hc⟩
    · rintro (rfl | ⟨ht, hc⟩)
      · exact ⟨hzeromem, (odd_deg_iff hsep hN hzerohappy).2 (Or.inl rfl)⟩
      · exact ⟨ht, (odd_deg_iff hsep hN (mem_happySet.1 ht)).2 (Or.inr hc)⟩
  have hzeronot : ({0} : Finset (Fin n → ℤ)) ∉
      (happySet N lam).filter fun t => t.card = (directions t).card ∧ IsExtremal N t := by
    intro hmem
    have h := (Finset.mem_filter.1 hmem).2.1
    rw [Finset.card_singleton, directions_singleton_zero, Finset.card_empty] at h
    omega
  -- reflection pairs the extremal faces up
  have hBeven : Even ((happySet N lam).filter
      fun t => t.card = (directions t).card ∧ IsExtremal N t).card := by
    refine Finset.even_card_of_involutive (f := fun t => -t) (fun t ht => ?_)
      (fun t _ => neg_neg t) (fun t ht => ?_)
    · rw [Finset.mem_filter] at ht ⊢
      obtain ⟨ht1, ht2, ht3⟩ := ht
      have hh : IsHappy N lam t := mem_happySet.1 ht1
      have hbd : ∀ z ∈ t, lam (-z) = negLabel (lam z) := by
        intro z hz
        obtain ⟨c, hc⟩ := ht3
        refine hlam z (hh.isSimplex.subset_grid hz) ⟨c, ?_⟩
        rcases hc with hc | hc
        · exact Or.inl (hc z hz)
        · exact Or.inr (hc z hz)
      refine ⟨mem_happySet.2 ⟨hh.isSimplex.neg, ?_⟩, ?_, ht3.neg⟩
      · rw [labels_neg_of_antipodal hbd, signs_neg]
        exact Finset.image_subset_image hh.signs_subset
      · rw [Finset.card_neg, directions_neg]
        exact ht2
    · rw [Finset.mem_filter] at ht
      exact ht.2.2.neg_ne (mem_happySet.1 ht.1).isSimplex.nonempty hN
  have heven := even_card_odd_deg N lam
  rw [hoddset, Finset.card_insert_of_notMem hzeronot] at heven
  obtain ⟨m, hm⟩ := heven
  obtain ⟨m', hm'⟩ := hBeven
  omega


end GridSimplex
end

noncomputable section
/-
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Ullrich
-/

/-
# The Borsuk–Ulam theorem

The odd-map form of the Borsuk–Ulam theorem states that a continuous odd map from the
sphere `S^{m-1}` into `ℝᵏ` with `k < m` must vanish somewhere.  Equivalently, a
continuous map `S^{m-1} → ℝᵏ` with `k < m` takes the same value at some antipodal
pair.

Mathlib has neither this theorem nor Brouwer's fixed point theorem nor Sperner's lemma,
so it is proved here, combinatorially.  Tucker's lemma (`GridSimplex.tucker`) gives the
cube form `borsukUlam_cube`: a map of the cube into `ℝⁿ`, continuous on the cube and odd
on its boundary, vanishes somewhere.  Lifting the cube onto the unit sphere of the sup
norm and projecting that radially onto the Euclidean sphere gives the statement above.

## Main statements

* `borsukUlam_cube` — Borsuk's antipodal theorem for the cube, from Tucker's lemma by
  uniform continuity.
* `borsukUlam_pi` — the odd-map form on the unit sphere of `Fin m → ℝ` with the sup
  norm, which is the boundary of a cube one dimension lower.
* `borsukUlam` — the theorem itself, on the unit sphere of `EuclideanSpace ℝ (Fin m)`.
* `Function.Odd.exists_norm_eq_and_eq_zero_of_lt_finrank` — the form actually used: on
  *any* finite-dimensional real normed space `E` of dimension `m`, and on the sphere
  of *any* radius `R > 0`, a continuous odd map `E → ℝᵏ` with `k < m` has a zero.
  This is proved from the Euclidean case by transporting along a linear
  homeomorphism and rescaling radially, and it is what makes the lower bound valid
  for an arbitrary norm.
-/

open Metric

/- ### Labelling a point by its largest coordinate

Tucker's lemma is applied to the labelling that sends a point of the cube to the
coordinate in which its image is largest, together with the sign there.  Taking the
**least** such coordinate is what makes the labelling antipodal: reflecting a point
reverses every coordinate of its image without moving the set of largest ones. -/

namespace CubeLabel

variable {n : ℕ}

open scoped Classical in
/-- The coordinates in which `y` attains its sup norm. -/
noncomputable def maxCoords (y : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => ‖y‖ ≤ |y i|

/-- Membership in `maxCoords`, unfolded. -/
theorem mem_maxCoords {y : Fin n → ℝ} {i : Fin n} : i ∈ maxCoords y ↔ ‖y‖ ≤ |y i| := by
  classical
  simp [maxCoords]

/-- At a largest coordinate the absolute value is the sup norm. -/
theorem abs_eq_norm_of_mem {y : Fin n → ℝ} {i : Fin n} (hi : i ∈ maxCoords y) :
    |y i| = ‖y‖ :=
  le_antisymm (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i) (mem_maxCoords.1 hi)

/-- Some coordinate attains the sup norm. -/
theorem maxCoords_nonempty (hn : 0 < n) (y : Fin n → ℝ) : (maxCoords y).Nonempty := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun i => |y i|)
      Finset.univ_nonempty
  refine ⟨j, mem_maxCoords.2 ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_)⟩
  simpa [Real.norm_eq_abs] using hj i (Finset.mem_univ i)

/-- Reflection does not move the largest coordinates. -/
theorem maxCoords_neg (y : Fin n → ℝ) : maxCoords (-y) = maxCoords y := by
  classical
  ext i
  simp [mem_maxCoords]

open scoped Classical in
/-- The least coordinate in which `y` attains its sup norm. -/
noncomputable def maxIdx (hn : 0 < n) (y : Fin n → ℝ) : Fin n :=
  (maxCoords y).min' (maxCoords_nonempty hn y)

/-- The chosen coordinate is a largest one. -/
theorem maxIdx_mem (hn : 0 < n) (y : Fin n → ℝ) : maxIdx hn y ∈ maxCoords y :=
  Finset.min'_mem _ _

/-- At the chosen coordinate the absolute value is the sup norm. -/
theorem abs_maxIdx (hn : 0 < n) (y : Fin n → ℝ) : |y (maxIdx hn y)| = ‖y‖ :=
  abs_eq_norm_of_mem (maxIdx_mem hn y)

/-- Reflection does not move the chosen coordinate. -/
theorem maxIdx_neg (hn : 0 < n) (y : Fin n → ℝ) : maxIdx hn (-y) = maxIdx hn y :=
  le_antisymm
    (Finset.min'_le _ _ (by rw [maxCoords_neg]; exact maxIdx_mem hn y))
    (Finset.min'_le _ _ (by rw [← maxCoords_neg]; exact maxIdx_mem hn (-y)))

/-- The label of a point: the least coordinate of largest absolute value, together with
its sign. -/
noncomputable def label (hn : 0 < n) (y : Fin n → ℝ) : GridSimplex.Label n :=
  (maxIdx hn y, if 0 < y (maxIdx hn y) then true else false)

/-- A positively labelled point attains its sup norm there with a positive sign. -/
theorem norm_le_of_label_true (hn : 0 < n) {y : Fin n → ℝ} {i : Fin n}
    (h : label hn y = (i, true)) : ‖y‖ ≤ y i := by
  have hi : maxIdx hn y = i := congrArg Prod.fst h
  have hs : (if 0 < y (maxIdx hn y) then true else false) = true := congrArg Prod.snd h
  have hpos : 0 < y (maxIdx hn y) := by
    by_contra hcon
    rw [if_neg hcon] at hs
    exact Bool.noConfusion hs
  rw [← hi, ← abs_maxIdx hn y, abs_of_pos hpos]

/-- A negatively labelled point attains its sup norm there with a negative sign. -/
theorem le_neg_norm_of_label_false (hn : 0 < n) {y : Fin n → ℝ} {i : Fin n}
    (h : label hn y = (i, false)) : y i ≤ -‖y‖ := by
  have hi : maxIdx hn y = i := congrArg Prod.fst h
  have hs : (if 0 < y (maxIdx hn y) then true else false) = false := congrArg Prod.snd h
  have hnpos : ¬ 0 < y (maxIdx hn y) := by
    intro hcon
    rw [if_pos hcon] at hs
    exact Bool.noConfusion hs
  have habs := abs_maxIdx hn y
  rw [abs_of_nonpos (not_lt.1 hnpos)] at habs
  rw [← hi]
  linarith

/-- **Reflection reverses the label**, away from the origin. -/
theorem label_neg (hn : 0 < n) {y : Fin n → ℝ} (hy : y ≠ 0) :
    label hn (-y) = GridSimplex.negLabel (label hn y) := by
  have hi := maxIdx_neg hn y
  have habs := abs_maxIdx hn y
  have hnorm : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hne : y (maxIdx hn y) ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at habs
    linarith
  simp only [label, GridSimplex.negLabel, hi]
  congr 1
  simp only [Pi.neg_apply]
  by_cases hpos : 0 < y (maxIdx hn y)
  · rw [if_pos hpos, if_neg (by linarith), Bool.not_true]
  · have hneg : y (maxIdx hn y) < 0 := lt_of_le_of_ne (not_lt.1 hpos) hne
    rw [if_neg hpos, if_pos (by linarith), Bool.not_false]

end CubeLabel

/- ### Borsuk's antipodal theorem for the cube -/

open GridSimplex in
/-- **Borsuk's antipodal theorem, cube form.**

A map of the cube `[-1, 1]ⁿ` into `ℝⁿ` that is continuous on the cube and odd on its
boundary vanishes somewhere in the cube.  Here `Fin n → ℝ` carries the sup norm, so the
closed unit ball is the cube and the unit sphere is its boundary.

The proof is Tucker's lemma plus uniform continuity.  If the map never vanished, its norm
would have a positive minimum `ε` on the compact cube.  Choose a mesh `1 / N` below the
modulus of continuity for `2 * ε` and label each grid point of `[-N, N]ⁿ` by the
coordinate in which its image is largest, together with the sign there.  Oddness on the
boundary makes this labelling antipodal, so Tucker's lemma gives two neighbouring grid
points whose labels are opposite.  Their images then differ by at least `2 * ε` in one
coordinate, although the points are closer than the mesh. -/
theorem borsukUlam_cube {n : ℕ} (hn : 0 < n) (g : (Fin n → ℝ) → (Fin n → ℝ))
    (hg : ContinuousOn g (closedBall 0 1))
    (hodd : ∀ x : Fin n → ℝ, ‖x‖ = 1 → g (-x) = -g x) :
    ∃ x ∈ closedBall (0 : Fin n → ℝ) 1, g x = 0 := by
  by_contra hcon
  have hzero : ∀ x ∈ closedBall (0 : Fin n → ℝ) 1, g x ≠ 0 :=
    fun x hx h0 => hcon ⟨x, hx, h0⟩
  -- the image is bounded away from the origin on the cube
  have hK : IsCompact (closedBall (0 : Fin n → ℝ) 1) := isCompact_closedBall 0 1
  have hKne : (closedBall (0 : Fin n → ℝ) 1).Nonempty :=
    ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hKne (continuous_norm.comp_continuousOn hg)
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = ‖g x₀‖ := ⟨_, rfl⟩
  have hεpos : 0 < ε := by
    rw [hε]
    exact norm_pos_iff.2 (hzero x₀ hx₀)
  have hlow : ∀ x ∈ closedBall (0 : Fin n → ℝ) 1, ε ≤ ‖g x‖ := by
    intro x hx
    rw [hε]
    exact isMinOn_iff.1 hmin x hx
  -- a mesh finer than the modulus of continuity for `2 * ε`
  obtain ⟨δ, hδpos, hδ⟩ :=
    Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hg) (2 * ε)
      (by linarith)
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = max M 1 := ⟨_, rfl⟩
  have hNpos : 0 < N := by
    rw [hNdef]
    exact lt_of_lt_of_le Nat.one_pos (le_max_right M 1)
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hmesh : 1 / (N : ℝ) < δ := by
    have hMN : M ≤ N := by
      rw [hNdef]
      exact le_max_left M 1
    have h1 : (1 : ℝ) / δ < N := lt_of_lt_of_le hM (by exact_mod_cast hMN)
    rw [div_lt_iff₀ hδpos] at h1
    rw [div_lt_iff₀ hNreal, mul_comm]
    exact h1
  -- the grid points, rescaled into the cube
  obtain ⟨pt, hpt⟩ : ∃ pt : (Fin n → ℤ) → (Fin n → ℝ), ∀ v i, pt v i = (v i : ℝ) / N :=
    ⟨_, fun _ _ => rfl⟩
  have hptmem : ∀ v ∈ grid n N, pt v ∈ closedBall (0 : Fin n → ℝ) 1 := by
    intro v hv
    rw [mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    rw [Real.norm_eq_abs, hpt, abs_div, abs_of_pos hNreal, div_le_one hNreal, abs_le]
    have h := (mem_grid.1 hv) i
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  -- the boundary of the grid lands on the unit sphere of the sup norm
  have hnorm_one : ∀ v ∈ grid n N, IsBoundary N v → ‖pt v‖ = 1 := by
    intro v hv hb
    obtain ⟨c, hc⟩ := hb
    refine le_antisymm ?_ ?_
    · have h := hptmem v hv
      rwa [mem_closedBall, dist_zero_right] at h
    · have hvc : |((v c : ℤ) : ℝ)| = (N : ℝ) := by
        rcases hc with h | h <;> rw [h] <;> push_cast
        · exact abs_of_pos hNreal
        · rw [abs_neg]
          exact abs_of_pos hNreal
      have h1 : |pt v c| = 1 := by
        rw [hpt, abs_div, hvc, abs_of_pos hNreal, div_self (ne_of_gt hNreal)]
      calc (1 : ℝ) = |pt v c| := h1.symm
        _ ≤ ‖pt v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (pt v) c
  -- the labelling, antipodal on the boundary
  obtain ⟨lam, hlamdef⟩ :
      ∃ lam : (Fin n → ℤ) → Label n, ∀ v, lam v = CubeLabel.label hn (g (pt v)) :=
    ⟨_, fun _ => rfl⟩
  have hantip : ∀ v ∈ grid n N, IsBoundary N v → lam (-v) = negLabel (lam v) := by
    intro v hv hb
    have hptneg : pt (-v) = -(pt v) := by
      funext i
      simp only [hpt, Pi.neg_apply]
      push_cast
      ring
    have hgneg : g (pt (-v)) = -(g (pt v)) := by
      rw [hptneg]
      exact hodd _ (hnorm_one v hv hb)
    rw [hlamdef, hlamdef, hgneg]
    exact CubeLabel.label_neg hn (hzero _ (hptmem v hv))
  -- Tucker's lemma produces two neighbouring points with opposite labels
  obtain ⟨u, hu, w, hw, huw, hspan, hlab⟩ := tucker hNpos lam hantip
  obtain ⟨i, hidef⟩ : ∃ i, i = (lam w).1 := ⟨_, rfl⟩
  have hlw : lam w = (i, (lam w).2) := by rw [hidef]
  have hlu : lam u = (i, !(lam w).2) := by rw [hlab, negLabel, hidef]
  have hεu : ε ≤ ‖g (pt u)‖ := hlow _ (hptmem u hu)
  have hεw : ε ≤ ‖g (pt w)‖ := hlow _ (hptmem w hw)
  -- at that coordinate the two images differ by at least `2 * ε`
  have hkey : 2 * ε ≤ |g (pt u) i - g (pt w) i| := by
    cases hb : (lam w).2
    · have hw' : CubeLabel.label hn (g (pt w)) = (i, false) := by
        rw [← hlamdef w, hlw, hb]
      have hu' : CubeLabel.label hn (g (pt u)) = (i, true) := by
        rw [← hlamdef u, hlu, hb, Bool.not_false]
      have h1 : g (pt w) i ≤ -‖g (pt w)‖ := CubeLabel.le_neg_norm_of_label_false hn hw'
      have h2 : ‖g (pt u)‖ ≤ g (pt u) i := CubeLabel.norm_le_of_label_true hn hu'
      linarith [le_abs_self (g (pt u) i - g (pt w) i)]
    · have hw' : CubeLabel.label hn (g (pt w)) = (i, true) := by
        rw [← hlamdef w, hlw, hb]
      have hu' : CubeLabel.label hn (g (pt u)) = (i, false) := by
        rw [← hlamdef u, hlu, hb, Bool.not_true]
      have h1 : ‖g (pt w)‖ ≤ g (pt w) i := CubeLabel.norm_le_of_label_true hn hw'
      have h2 : g (pt u) i ≤ -‖g (pt u)‖ := CubeLabel.le_neg_norm_of_label_false hn hu'
      linarith [neg_abs_le (g (pt u) i - g (pt w) i)]
  -- but the two points are closer than the modulus of continuity allows
  have hdistpt : dist (pt u) (pt w) < δ := by
    have hle : dist (pt u) (pt w) ≤ 1 / (N : ℝ) := by
      refine (dist_pi_le_iff (by positivity)).2 fun j => ?_
      have h1 : u j ≤ w j := Pi.le_def.1 huw j
      have h2 : w j - u j ≤ 1 := hspan j
      have hr : |(u j : ℝ) - (w j : ℝ)| ≤ 1 := by
        rw [abs_le]
        constructor
        · have h3 : (w j : ℝ) - (u j : ℝ) ≤ 1 := by exact_mod_cast h2
          linarith
        · have h3 : (u j : ℝ) ≤ (w j : ℝ) := by exact_mod_cast h1
          linarith
      rw [Real.dist_eq, hpt, hpt, div_sub_div_same, abs_div, abs_of_pos hNreal]
      gcongr
    linarith
  have hdistlt : dist (g (pt u)) (g (pt w)) < 2 * ε :=
    hδ (pt u) (hptmem u hu) (pt w) (hptmem w hw) hdistpt
  have hdistge : 2 * ε ≤ dist (g (pt u)) (g (pt w)) := by
    refine le_trans hkey ?_
    rw [← Real.dist_eq]
    exact dist_le_pi_dist _ _ i
  linarith


/- ### From the cube to the sphere

The cube `[-1, 1]ⁿ` maps onto the unit sphere of `ℝ^{n+1}` by lifting a point to the
height left over by its sup norm and then projecting radially.  On the boundary of the
cube the slack vanishes, so there the map is odd. -/

namespace CubeSphere

variable {n : ℕ}

/-- The lift of a point of `ℝⁿ` to `ℝ^{n+1}`: its own coordinates, with the slack of its
sup norm as the last one. -/
noncomputable def lift (x : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.snoc x (1 - ‖x‖)

/-- The lift keeps the original coordinates. -/
@[simp]
theorem lift_castSucc (x : Fin n → ℝ) (j : Fin n) : lift x j.castSucc = x j := by
  simp [lift]

/-- The last coordinate of the lift is the slack of the sup norm. -/
@[simp]
theorem lift_last (x : Fin n → ℝ) : lift x (Fin.last n) = 1 - ‖x‖ := by
  simp [lift]

/-- Lifting does not decrease the sup norm. -/
theorem norm_le_norm_lift (x : Fin n → ℝ) : ‖x‖ ≤ ‖lift x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
  have h := norm_le_pi_norm (lift x) j.castSucc
  rwa [lift_castSucc] at h

/-- The slack is bounded by the norm of the lift. -/
theorem abs_one_sub_norm_le (x : Fin n → ℝ) : |1 - ‖x‖| ≤ ‖lift x‖ := by
  have h := norm_le_pi_norm (lift x) (Fin.last n)
  rwa [lift_last, Real.norm_eq_abs] at h

/-- **The lift never comes near the origin.**  Either the point itself is large, or its
slack is. -/
theorem half_le_norm_lift (x : Fin n → ℝ) : (1 : ℝ) / 2 ≤ ‖lift x‖ := by
  rcases le_total (1 / 2 : ℝ) ‖x‖ with h | h
  · exact le_trans h (norm_le_norm_lift x)
  · refine le_trans ?_ (abs_one_sub_norm_le x)
    rw [abs_of_nonneg (by linarith [norm_nonneg x])]
    linarith

/-- The lift is never the origin. -/
theorem norm_lift_pos (x : Fin n → ℝ) : 0 < ‖lift x‖ :=
  lt_of_lt_of_le (by norm_num) (half_le_norm_lift x)

/-- On the boundary of the cube the slack vanishes, so the lift is odd there. -/
theorem lift_neg_of_norm_eq_one {x : Fin n → ℝ} (hx : ‖x‖ = 1) : lift (-x) = -(lift x) := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [hx]
  | cast j => simp

/-- The lift is continuous. -/
theorem continuous_lift : Continuous (lift : (Fin n → ℝ) → Fin (n + 1) → ℝ) := by
  refine continuous_pi fun i => ?_
  induction i using Fin.lastCases with
  | last =>
    simp only [lift_last]
    exact continuous_const.sub continuous_norm
  | cast j =>
    simp only [lift_castSucc]
    exact continuous_apply j

/-- The radial projection of the lift onto the unit sphere of `ℝ^{n+1}`. -/
noncomputable def proj (x : Fin n → ℝ) : Fin (n + 1) → ℝ := ‖lift x‖⁻¹ • lift x

/-- The projection lands on the unit sphere. -/
theorem norm_proj (x : Fin n → ℝ) : ‖proj x‖ = 1 := by
  rw [proj, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt (norm_lift_pos x))]

/-- On the boundary of the cube the projection is odd. -/
theorem proj_neg_of_norm_eq_one {x : Fin n → ℝ} (hx : ‖x‖ = 1) : proj (-x) = -(proj x) := by
  rw [proj, proj, lift_neg_of_norm_eq_one hx, norm_neg, smul_neg]

/-- The projection is continuous, because the lift stays away from the origin. -/
theorem continuous_proj : Continuous (proj : (Fin n → ℝ) → Fin (n + 1) → ℝ) := by
  have h1 : Continuous fun x : Fin n → ℝ => ‖lift x‖ := continuous_norm.comp continuous_lift
  have h2 : Continuous fun x : Fin n → ℝ => (‖lift x‖)⁻¹ :=
    h1.inv₀ fun x => ne_of_gt (norm_lift_pos x)
  exact h2.smul continuous_lift

end CubeSphere

/-- **Borsuk–Ulam theorem for the sup norm.**

A map into `ℝᵏ` with `k < m` that is odd and continuous on the unit sphere of
`Fin m → ℝ`, taken with the sup norm, vanishes at some point of that sphere.

The unit sphere of the sup norm is the boundary of the cube one dimension lower, reached
by `CubeSphere.proj`; padding the values with zeros to `m - 1` coordinates turns the
statement into `borsukUlam_cube`. -/
theorem borsukUlam_pi {m k : ℕ} (hk : k < m) (f : (Fin m → ℝ) → (Fin k → ℝ))
    (hf : ContinuousOn f (sphere 0 1)) (hodd : Function.Odd f) :
    ∃ x ∈ sphere (0 : Fin m → ℝ) 1, f x = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · -- with no functional, any point of the sphere will do
    have hmpos : 0 < m := hk
    refine ⟨fun _ => 1, ?_, funext fun i => absurd i.2 (by omega)⟩
    rw [mem_sphere_zero_iff_norm]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp) ?_
    simpa using norm_le_pi_norm (fun _ : Fin m => (1 : ℝ)) ⟨0, hmpos⟩
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hn : 0 < n := by omega
    have hkn : k ≤ n := by omega
    -- pad the values with zeros to `n` coordinates
    obtain ⟨pad, hpad⟩ : ∃ pad : (Fin k → ℝ) → (Fin n → ℝ),
        ∀ z j, pad z j = if h : (j : ℕ) < k then z ⟨j, h⟩ else 0 := ⟨_, fun _ _ => rfl⟩
    have hpadcont : Continuous pad := by
      refine continuous_pi fun j => ?_
      by_cases h : (j : ℕ) < k
      · simp only [hpad, dif_pos h]
        exact continuous_apply _
      · simp only [hpad, dif_neg h]
        exact continuous_const
    have hpadodd : ∀ z : Fin k → ℝ, pad (-z) = -(pad z) := by
      intro z
      funext j
      rw [Pi.neg_apply, hpad, hpad]
      by_cases h : (j : ℕ) < k
      · rw [dif_pos h, dif_pos h, Pi.neg_apply]
      · rw [dif_neg h, dif_neg h, neg_zero]
    have hpadzero : ∀ z : Fin k → ℝ, pad z = 0 → z = 0 := by
      intro z hz
      funext i
      have hi : (i : ℕ) < n := lt_of_lt_of_le i.2 hkn
      have h := congrFun hz ⟨i, hi⟩
      rw [hpad, dif_pos i.2] at h
      simpa using h
    -- the map on the cube
    obtain ⟨g, hgdef⟩ : ∃ g : (Fin n → ℝ) → (Fin n → ℝ),
        ∀ x, g x = pad (f (CubeSphere.proj x)) := ⟨_, fun _ => rfl⟩
    have hprojmem : ∀ x : Fin n → ℝ, CubeSphere.proj x ∈ sphere (0 : Fin (n + 1) → ℝ) 1 := by
      intro x
      rw [mem_sphere_zero_iff_norm]
      exact CubeSphere.norm_proj x
    have hgcont : Continuous g := by
      have h1 : Continuous fun x : Fin n → ℝ => f (CubeSphere.proj x) :=
        hf.comp_continuous CubeSphere.continuous_proj hprojmem
      have h2 : g = fun x => pad (f (CubeSphere.proj x)) := funext hgdef
      rw [h2]
      exact hpadcont.comp h1
    have hgodd : ∀ x : Fin n → ℝ, ‖x‖ = 1 → g (-x) = -g x := by
      intro x hx
      rw [hgdef, hgdef, CubeSphere.proj_neg_of_norm_eq_one hx, hodd, hpadodd]
    obtain ⟨x, -, hgx⟩ := borsukUlam_cube hn g hgcont.continuousOn hgodd
    refine ⟨CubeSphere.proj x, hprojmem x, hpadzero _ ?_⟩
    rwa [hgdef] at hgx


end

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1

open Set Matrix

abbrev V := Fin 8 → ℝ

def S : Set V := {u | u ⬝ᵥ u = 1}

lemma mem_S {u : V} : u ∈ S ↔ u ⬝ᵥ u = 1 := Iff.rfl

lemma neg_S {u : V} (h : u ∈ S) : -u ∈ S := by
  rw [mem_S] at *; simpa using h

lemma cont_dot : Continuous fun p : V × V => p.1 ⬝ᵥ p.2 := by
  unfold dotProduct; fun_prop

lemma con_dot {X : Type*} [TopologicalSpace X] {s : Set X} {f g : X → V} (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) : ContinuousOn (fun x => f x ⬝ᵥ g x) s :=
  cont_dot.comp_continuousOn (hf.prodMk hg)

lemma closed_S : IsClosed S :=
  isClosed_eq (cont_dot.comp (continuous_id.prodMk continuous_id)) continuous_const

lemma compact_S : IsCompact S := by
  refine Metric.isCompact_of_isClosed_isBounded closed_S ?_
  refine (Metric.isBounded_closedBall (x := (0 : V)) (r := 1)).subset fun u hu => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h : u i * u i ≤ ∑ j, u j * u j :=
    Finset.single_le_sum (f := fun j => u j * u j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  have h1 : ∑ j, u j * u j = 1 := hu
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith

/-- radial normalization -/
noncomputable def nz (x : V) : V := (√(x ⬝ᵥ x))⁻¹ • x

lemma dot_self_pos {x : V} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  have h : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  exact lt_of_le_of_ne h fun h0 => hx (dotProduct_self_eq_zero.1 h0.symm)

lemma nz_mem {x : V} (hx : 0 < x ⬝ᵥ x) : nz x ∈ S := by
  rw [mem_S, nz, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← mul_inv, Real.mul_self_sqrt hx.le, inv_mul_cancel₀ hx.ne']

lemma nz_neg (x : V) : nz (-x) = -nz x := by
  simp [nz]

lemma nz_of_mem {x : V} (hx : x ∈ S) : nz x = x := by
  rw [mem_S] at hx
  simp [nz, hx]

lemma con_nz {X : Type*} [TopologicalSpace X] {s : Set X} {f : X → V} (hf : ContinuousOn f s)
    (h0 : ∀ x ∈ s, 0 < f x ⬝ᵥ f x) : ContinuousOn (fun x => nz (f x)) s := by
  have h1 : ContinuousOn (fun x => √(f x ⬝ᵥ f x)) s :=
    Real.continuous_sqrt.comp_continuousOn (con_dot hf hf)
  have h2 : ContinuousOn (fun x => (√(f x ⬝ᵥ f x))⁻¹) s :=
    h1.inv₀ fun x hx => (Real.sqrt_pos.2 (h0 x hx)).ne'
  exact h2.smul hf

/-- Borsuk-Ulam on the Euclidean unit sphere of R^8. -/
lemma bu8 (g : V → Fin 7 → ℝ) (hg : ContinuousOn g S) (ho : ∀ u ∈ S, g (-u) = -g u) :
    ∃ u ∈ S, g u = 0 := by
  classical
  let f : V → Fin 7 → ℝ := fun x => if x = 0 then 0 else g (nz x)
  have hne : ∀ x ∈ Metric.sphere (0 : V) 1, x ≠ 0 := by
    rintro x hx rfl
    simp at hx
  have hfc : ContinuousOn f (Metric.sphere 0 1) := by
    have h1 : ContinuousOn (fun x => g (nz x)) (Metric.sphere (0 : V) 1) :=
      hg.comp (con_nz continuousOn_id fun x hx => dot_self_pos (hne x hx))
        fun x hx => nz_mem (dot_self_pos (hne x hx))
    refine h1.congr fun x hx => ?_
    simp [f, hne x hx]
  have hfo : Function.Odd f := by
    intro x
    by_cases hx : x = 0
    · simp [f, hx]
    · have : g (nz (-x)) = -g (nz x) := by
        rw [nz_neg]; exact ho _ (nz_mem (dot_self_pos hx))
      simp [f, hx, this]
  obtain ⟨x, hx, h⟩ := borsukUlam_pi (by norm_num : 7 < 8) f hfc hfo
  refine ⟨nz x, nz_mem (dot_self_pos (hne x hx)), ?_⟩
  simpa [f, hne x hx] using h

/-- The seven octonionic products. -/
def octo (t u : V) : Fin 7 → ℝ := ![
  t 1 * u 0 - t 0 * u 1 - t 3 * u 2 + t 2 * u 3 - t 5 * u 4 + t 4 * u 5 + t 7 * u 6 - t 6 * u 7,
  t 2 * u 0 + t 3 * u 1 - t 0 * u 2 - t 1 * u 3 - t 6 * u 4 - t 7 * u 5 + t 4 * u 6 + t 5 * u 7,
  t 3 * u 0 - t 2 * u 1 + t 1 * u 2 - t 0 * u 3 - t 7 * u 4 + t 6 * u 5 - t 5 * u 6 + t 4 * u 7,
  t 4 * u 0 + t 5 * u 1 + t 6 * u 2 + t 7 * u 3 - t 0 * u 4 - t 1 * u 5 - t 2 * u 6 - t 3 * u 7,
  t 5 * u 0 - t 4 * u 1 + t 7 * u 2 - t 6 * u 3 + t 1 * u 4 - t 0 * u 5 + t 3 * u 6 - t 2 * u 7,
  t 6 * u 0 - t 7 * u 1 - t 4 * u 2 + t 5 * u 3 + t 2 * u 4 - t 3 * u 5 - t 0 * u 6 + t 1 * u 7,
  t 7 * u 0 + t 6 * u 1 - t 5 * u 2 - t 4 * u 3 + t 3 * u 4 + t 2 * u 5 - t 1 * u 6 - t 0 * u 7]

lemma octo_id (t u : V) :
    ∑ i, octo t u i * octo t u i + (t ⬝ᵥ u) * (t ⬝ᵥ u) = (t ⬝ᵥ t) * (u ⬝ᵥ u) := by
  simp only [octo, dotProduct, Fin.sum_univ_eight, Fin.sum_univ_seven, Matrix.cons_val]
  ring

lemma octo_cont : Continuous fun p : V × V => octo p.1 p.2 := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [octo, Matrix.cons_val, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> fun_prop

lemma octo_neg (t u : V) : octo t (-u) = -octo t u := by
  funext i
  fin_cases i <;> simp only [octo, Matrix.cons_val, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue, Pi.neg_apply] <;> ring

lemma exists_octo : ∃ O : V → V → Fin 7 → ℝ, (Continuous fun p : V × V => O p.1 p.2) ∧
    (∀ t u, O t (-u) = -O t u) ∧
    ∀ t u, O t u = 0 → (t ⬝ᵥ u) * (t ⬝ᵥ u) = (t ⬝ᵥ t) * (u ⬝ᵥ u) := by
  refine ⟨octo, octo_cont, octo_neg, fun t u h => ?_⟩
  rw [← octo_id t u, h]
  simp

/-- There is no even unit tangent field on the 7-sphere. -/
lemma no_even (t : V → V) (ht : ContinuousOn t S) (he : ∀ u ∈ S, t (-u) = t u)
    (h1 : ∀ u ∈ S, t u ⬝ᵥ t u = 1) (h0 : ∀ u ∈ S, t u ⬝ᵥ u = 0) : False := by
  obtain ⟨O, hO, hneg, hid⟩ := exists_octo
  have hp : ContinuousOn (fun u : V => ((t u, u) : V × V)) S := ht.prodMk continuousOn_id
  obtain ⟨u, hu, h⟩ := bu8 (fun u => O (t u) u) (hO.comp_continuousOn hp)
    (fun u hu => by rw [he u hu, hneg])
  have := hid (t u) u h
  rw [h1 u hu, h0 u hu, mem_S.1 hu] at this
  norm_num at this

/-- A function continuous on a closed half of a symmetric set glues with its reflection. -/
lemma glue {Y : Type*} [TopologicalSpace Y] {A : Set V} (hA : ∀ u ∈ A, -u ∈ A) (i : Fin 8)
    (τ : Y → Y) (hτ : Continuous τ) (hττ : ∀ y, τ (τ y) = y) (f : V → Y)
    (hf : ContinuousOn f (A ∩ {u | 0 ≤ u i})) (h : ∀ u ∈ A, u i = 0 → f (-u) = τ (f u)) :
    ∃ σ : V → Y, ContinuousOn σ A ∧ (∀ u ∈ A, σ (-u) = τ (σ u)) ∧
      ∀ u, 0 ≤ u i → σ u = f u := by
  classical
  let σ : V → Y := fun u => if 0 ≤ u i then f u else τ (f (-u))
  have h1 : ∀ u, 0 ≤ u i → σ u = f u := fun u hu => by simp [σ, hu]
  have h2 : ∀ u ∈ A, u i ≤ 0 → σ u = τ (f (-u)) := by
    intro u hu hi
    by_cases h0 : u i = 0
    · rw [h1 u h0.ge, h u hu h0, hττ]
    · have : ¬ 0 ≤ u i := fun h' => h0 (le_antisymm hi h')
      simp [σ, this]
  have hci : Continuous fun u : V => u i := continuous_apply i
  refine ⟨σ, ?_, ?_, h1⟩
  · have hU : A = (A ∩ {u | 0 ≤ u i}) ∪ (A ∩ {u | u i ≤ 0}) := by
      ext u; constructor
      · intro hu
        rcases le_total 0 (u i) with h | h
        · exact Or.inl ⟨hu, h⟩
        · exact Or.inr ⟨hu, h⟩
      · rintro (h | h) <;> exact h.1
    have c1 : ContinuousOn σ (A ∩ {u | 0 ≤ u i}) := hf.congr fun u hu => h1 u hu.2
    have c2 : ContinuousOn σ (A ∩ {u | u i ≤ 0}) := by
      refine (hτ.comp_continuousOn (hf.comp continuous_neg.continuousOn ?_)).congr
        fun u hu => h2 u hu.1 hu.2
      intro u hu
      exact ⟨hA u hu.1, by simpa using hu.2⟩
    intro u hu
    have e1 : ContinuousWithinAt σ (A ∩ {u | 0 ≤ u i}) u := by
      by_cases hi : 0 ≤ u i
      · exact c1 u ⟨hu, hi⟩
      · refine continuousWithinAt_of_notMem_closure fun hc => hi ?_
        exact (closure_minimal inter_subset_right (isClosed_le continuous_const hci)) hc
    have e2 : ContinuousWithinAt σ (A ∩ {u | u i ≤ 0}) u := by
      by_cases hi : u i ≤ 0
      · exact c2 u ⟨hu, hi⟩
      · refine continuousWithinAt_of_notMem_closure fun hc => hi ?_
        exact (closure_minimal inter_subset_right (isClosed_le hci continuous_const)) hc
    rw [hU]
    exact e1.union e2
  · intro u hu
    rcases le_total 0 (u i) with hi | hi
    · rw [h1 u hi, h2 (-u) (hA u hu) (by simpa using hi), neg_neg]
    · rw [h1 (-u) (by simpa using hi), h2 u hu hi, hττ]

/-- Clopen continuation along the unit interval. -/
lemma march {X M : Type*} [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace M]
    (Φ : unitInterval × X → M) (hΦ : Continuous Φ) {ε : ℝ} (hε : 0 < ε) (T : unitInterval → Prop)
    (h0 : T 0) (step : ∀ t t', (∀ x, dist (Φ (t, x)) (Φ (t', x)) < ε) → T t → T t') : T 1 := by
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hΦ) ε hε
  have key : ∀ t t', dist t t' < δ → T t → T t' := by
    intro t t' h
    refine step t t' fun x => hd ?_
    rw [Prod.dist_eq, dist_self]; exact max_lt h hδ
  have ho : IsOpen {t | T t} := Metric.isOpen_iff.2 fun t ht => ⟨δ, hδ, fun s hs =>
    key t s (by rw [dist_comm]; exact hs) ht⟩
  have hc : IsClosed {t | T t} := by
    rw [← isOpen_compl_iff]
    exact Metric.isOpen_iff.2 fun t ht => ⟨δ, hδ, fun s hs h' => ht (key s t hs h')⟩
  have := IsClopen.eq_univ ⟨hc, ho⟩ ⟨0, h0⟩
  have h1 : (1 : unitInterval) ∈ {t | T t} := by rw [this]; trivial
  exact h1

lemma ext_on {Y : Type*} [TopologicalSpace Y] [Inhabited Y] {K : Set V} (s : ↥K → Y)
    (hs : Continuous s) : ∃ f : V → Y, ContinuousOn f K ∧ ∀ (u) (h : u ∈ K), f u = s ⟨u, h⟩ := by
  classical
  refine ⟨fun u => if h : u ∈ K then s ⟨u, h⟩ else default, ?_, fun u h => by simp [h]⟩
  rw [continuousOn_iff_continuous_domRestrict]
  convert hs using 1
  funext u
  simp [Set.domRestrict]

/-- The straight contraction to a pole. -/
def ct (i : Fin 8) (t : ℝ) (u : V) : V := (1 - t) • Pi.single i 1 + t • u

lemma ct_pos {i : Fin 8} {t : ℝ} {u : V} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hu : u ∈ S) (hi : 0 ≤ u i) :
    0 < ct i t u ⬝ᵥ ct i t u := by
  have e : ct i t u ⬝ᵥ ct i t u = (1 - t) ^ 2 + 2 * (t * (1 - t) * u i) + t ^ 2 := by
    rw [mem_S] at hu
    simp only [ct, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hu,
      single_one_dotProduct, dotProduct_single_one, smul_eq_mul, Pi.add_apply, Pi.smul_apply,
      Pi.single_eq_same]
    ring
  rw [e]
  have := mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) hi
  nlinarith [sq_nonneg (1 - 2 * t)]

lemma ct_one (i : Fin 8) (u : V) : ct i 1 u = u := by simp [ct]
lemma ct_zero (i : Fin 8) (u : V) : ct i 0 u = Pi.single i 1 := by simp [ct]

lemma single_S (i : Fin 8) : (Pi.single i 1 : V) ∈ S := by simp [mem_S]

/-- Homotopy data: a map on a subset of the sphere, pulled back along the contraction. -/
lemma ct_map {M : Type*} [TopologicalSpace M] {A K : Set V} (i : Fin 8) (f : V → M)
    (hf : ContinuousOn f A) (hK : K ⊆ S) (hKi : ∀ u ∈ K, 0 ≤ u i)
    (hKA : ∀ u ∈ K, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → nz (ct i t u) ∈ A) :
    Continuous fun p : unitInterval × ↥K => f (nz (ct i p.1 p.2)) := by
  rw [← continuousOn_univ]
  refine hf.comp (con_nz ?_ ?_) ?_
  · unfold ct; fun_prop
  · intro p _
    exact ct_pos p.1.2.1 p.1.2.2 (hK p.2.2) (hKi _ p.2.2)
  · intro p _
    exact hKA _ p.2.2 _ p.1.2.1 p.1.2.2

lemma int_const {E : Set V} (hE : IsPreconnected E) (f : V → ℝ) (hf : ContinuousOn f E)
    (h : ∀ u ∈ E, ∃ k : ℤ, f u = k) : ∃ k : ℤ, ∀ u ∈ E, f u = k := by
  classical
  rcases E.eq_empty_or_nonempty with rfl | ⟨u₀, h0⟩
  · exact ⟨0, by simp⟩
  choose! k hk using h
  refine ⟨k u₀, fun u hu => ?_⟩
  have hc : ContinuousOn k E := by
    rw [Int.isClosedEmbedding_coe_real.isInducing.continuousOn_iff]
    exact hf.congr fun u hu => (hk u hu).symm
  rw [hk u hu, hE.constant hc hu h0]

/-- Lifting a homotopy of unit complex functions through the exponential. -/
lemma lift_march {X : Type*} [PseudoMetricSpace X] [CompactSpace X] (G : unitInterval × X → ℂ)
    (hG : Continuous G) (h1 : ∀ p, ‖G p‖ = 1) (c : ℂ) (h0 : ∀ x, G (0, x) = c) :
    ∃ θ : X → ℝ, Continuous θ ∧ ∀ x, G (1, x) = Complex.exp (θ x * Complex.I) := by
  refine march G hG one_pos
    (fun t => ∃ θ : X → ℝ, Continuous θ ∧ ∀ x, G (t, x) = Complex.exp (θ x * Complex.I)) ?_ ?_
  · refine ⟨fun _ => c.arg, continuous_const, fun x => ?_⟩
    have h := Complex.norm_mul_exp_arg_mul_I (G (0, x))
    rw [h1, Complex.ofReal_one, one_mul] at h
    rw [← h0 x, h]
  · rintro t t' hd ⟨θ, hθ, he⟩
    have hs : ∀ s : unitInterval, Continuous fun x : X => G (s, x) := fun s =>
      hG.comp (continuous_const.prodMk continuous_id)
    have hn0 : ∀ x, G (t, x) ≠ 0 := fun x h => by
      have := h1 (t, x); rw [h, norm_zero] at this; exact zero_ne_one this
    have hw : Continuous fun x => G (t', x) / G (t, x) := (hs t').div (hs t) hn0
    have hslit : ∀ x, G (t', x) / G (t, x) ∈ Complex.slitPlane := by
      intro x
      have hx := hd x
      rw [dist_eq_norm] at hx
      have h2 : ‖G (t', x) / G (t, x) - 1‖ < 1 := by
        rw [div_sub_one (hn0 x), norm_div, h1, div_one, norm_sub_rev]
        exact hx
      have h3 := (Complex.abs_re_le_norm _).trans_lt h2
      rw [Complex.sub_re, Complex.one_re, abs_lt] at h3
      exact Or.inl (by linarith [h3.1])
    refine ⟨fun x => θ x + (G (t', x) / G (t, x)).arg,
      hθ.add (continuous_iff_continuousAt.2 fun x =>
        ContinuousAt.comp (f := fun x => G (t', x) / G (t, x))
          (Complex.continuousAt_arg (hslit x)) hw.continuousAt), fun x => ?_⟩
    have h := Complex.norm_mul_exp_arg_mul_I (G (t', x) / G (t, x))
    rw [norm_div, h1, h1, div_one, Complex.ofReal_one, one_mul] at h
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, ← he x, h, mul_div_cancel₀ _ (hn0 x)]

/-- Lifting a unit complex function on a closed half of a set through the exponential. -/
lemma lift_half {E : Set V} (hE : E ⊆ S) (hEc : IsClosed E) (i : Fin 8)
    (hct : ∀ u ∈ E, 0 ≤ u i → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → nz (ct i t u) ∈ E)
    (g : V → ℂ) (hg : ContinuousOn g E) (h1 : ∀ u ∈ E, ‖g u‖ = 1) :
    ∃ θ : V → ℝ, ContinuousOn θ (E ∩ {u | 0 ≤ u i}) ∧
      ∀ u ∈ E ∩ {u | 0 ≤ u i}, g u = Complex.exp (θ u * Complex.I) := by
  have hKc : IsCompact (E ∩ {u | 0 ≤ u i}) := compact_S.of_isClosed_subset
    (hEc.inter (isClosed_le continuous_const (continuous_apply i))) fun u hu => hE hu.1
  have : CompactSpace ↥(E ∩ {u | 0 ≤ u i}) := isCompact_iff_compactSpace.1 hKc
  have hΦ := ct_map (K := E ∩ {u | 0 ≤ u i}) i g hg (fun u hu => hE hu.1) (fun u hu => hu.2)
    (fun u hu t h0 h1 => hct u hu.1 hu.2 t h0 h1)
  obtain ⟨θ, hθ, he⟩ := lift_march _ hΦ
    (fun p => h1 _ (hct _ p.2.2.1 p.2.2.2 _ p.1.2.1 p.1.2.2)) (g (nz (Pi.single i 1)))
    (fun x => by
      show g (nz (ct i 0 x)) = _
      rw [ct_zero])
  obtain ⟨f, hf, hfe⟩ := ext_on θ hθ
  refine ⟨f, hf, fun u hu => ?_⟩
  have h2 : g (nz (ct i 1 u)) = Complex.exp (θ ⟨u, hu⟩ * Complex.I) := he ⟨u, hu⟩
  rw [ct_one, nz_of_mem (hE hu.1)] at h2
  rw [h2, hfe u hu]

/-- An orthogonal projection of rank two, as entry conditions. -/
def Proj2 (P : Matrix (Fin 8) (Fin 8) ℝ) : Prop :=
  P.transpose = P ∧ P * P = P ∧ P.trace = 2

/-- An orthonormal pair in the range of P. -/
def Fr (P : Matrix (Fin 8) (Fin 8) ℝ) (a b : V) : Prop :=
  a ⬝ᵥ a = 1 ∧ b ⬝ᵥ b = 1 ∧ a ⬝ᵥ b = 0 ∧ P.mulVec a = a ∧ P.mulVec b = b

lemma symm_zero {R : Matrix (Fin 8) (Fin 8) ℝ} (h1 : R.transpose = R) (h2 : R * R = R)
    (h3 : R.trace = 0) : R = 0 := by
  have h : (R.transpose * R).trace = 0 := by rw [h1, h2, h3]
  have := (Matrix.trace_conjTranspose_mul_self_eq_zero_iff (A := R)).1
    (by rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact h)
  exact this

lemma vmv_tr (a b : V) : (vecMulVec a b).trace = a ⬝ᵥ b := by
  simp [Matrix.trace, Matrix.diag, vecMulVec_apply, dotProduct]

lemma mulV {P : Matrix (Fin 8) (Fin 8) ℝ} {a : V} (b : V) (h : P.mulVec a = a) :
    P * vecMulVec a b = vecMulVec a b := by
  rw [Matrix.mul_vecMulVec, h]

lemma vMul {P : Matrix (Fin 8) (Fin 8) ℝ} (hP : P.transpose = P) {a : V} (b : V)
    (h : P.mulVec a = a) : vecMulVec b a * P = vecMulVec b a := by
  rw [Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, hP, h]

lemma vv (a b c d : V) : vecMulVec a b * vecMulVec c d = (b ⬝ᵥ c) • vecMulVec a d := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The range of a rank-two projection is spanned by an orthonormal pair. -/
lemma Fr.span {P : Matrix (Fin 8) (Fin 8) ℝ} (hP : Proj2 P) {a b : V} (h : Fr P a b) {v : V}
    (hv : P.mulVec v = v) : v = (v ⬝ᵥ a) • a + (v ⬝ᵥ b) • b := by
  obtain ⟨h1, h2, h3⟩ := hP
  obtain ⟨ha, hb, hab, hPa, hPb⟩ := h
  have hba : b ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact hab
  have hR := symm_zero (R := P - vecMulVec a a - vecMulVec b b)
    (by simp only [Matrix.transpose_sub, Matrix.transpose_vecMulVec, h1])
    (by
      simp only [Matrix.sub_mul, Matrix.mul_sub, h2, mulV _ hPa, mulV _ hPb, vMul h1 _ hPa,
        vMul h1 _ hPb, vv, ha, hb, hab, hba, one_smul, zero_smul]
      abel)
    (by rw [Matrix.trace_sub, Matrix.trace_sub, vmv_tr, vmv_tr, h3, ha, hb]; norm_num)
  have := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℝ => M.mulVec v) hR
  simp only [Matrix.sub_mulVec, hv, Matrix.zero_mulVec] at this
  funext i
  have hi := congrFun this i
  have e : ∀ c : V, (vecMulVec c c).mulVec v i = (v ⬝ᵥ c) * c i := fun c => by
    simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [Pi.sub_apply, e, Pi.zero_apply] at hi
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith

lemma nz_dot (x y : V) : nz x ⬝ᵥ y = (√(x ⬝ᵥ x))⁻¹ * (x ⬝ᵥ y) := by
  rw [nz, smul_dotProduct, smul_eq_mul]

/-- Every rank-two projection has an orthonormal pair in its range. -/
lemma Proj2.frame {P : Matrix (Fin 8) (Fin 8) ℝ} (hP : Proj2 P) : ∃ a b : V, Fr P a b := by
  obtain ⟨h1, h2, h3⟩ := hP
  have ex : ∀ M : Matrix (Fin 8) (Fin 8) ℝ, M.trace ≠ 0 → ∃ j, M.col j ≠ 0 := by
    intro M hM
    by_contra hc
    push Not at hc
    exact hM (Finset.sum_eq_zero fun j _ => congrFun (hc j) j)
  have hc : ∀ M : Matrix (Fin 8) (Fin 8) ℝ, P * M = M → ∀ j, P.mulVec (M.col j) = M.col j := by
    intro M hM j
    funext i
    exact congrFun (congrFun hM i) j
  obtain ⟨j, hj⟩ := ex P (by rw [h3]; norm_num)
  set a := nz (P.col j)
  have ha : a ⬝ᵥ a = 1 := nz_mem (dot_self_pos hj)
  have hPa : P.mulVec a = a := by
    simp only [a, nz, Matrix.mulVec_smul, hc P h2 j]
  obtain ⟨k, hk⟩ := ex (P - vecMulVec a a) (by rw [Matrix.trace_sub, vmv_tr, h3, ha]; norm_num)
  have hPk := hc (P - vecMulVec a a) (by rw [Matrix.mul_sub, h2, mulV _ hPa]) k
  have hak : (P - vecMulVec a a).col k ⬝ᵥ a = 0 := by
    have e : a ᵥ* (P - vecMulVec a a) = 0 := by
      rw [Matrix.vecMul_sub, ← Matrix.mulVec_transpose, h1, hPa, Matrix.vecMul_vecMulVec, ha,
        one_smul, sub_self]
    have := congrFun e k
    rw [dotProduct_comm]
    exact this
  refine ⟨a, nz ((P - vecMulVec a a).col k), ha, nz_mem (dot_self_pos hk), ?_, hPa, ?_⟩
  · rw [dotProduct_comm, nz_dot, hak, mul_zero]
  · simp only [nz, Matrix.mulVec_smul, hPk]

lemma abs_le_one {a : V} (h : a ⬝ᵥ a = 1) (i : Fin 8) : |a i| ≤ 1 := by
  have h2 : a i * a i ≤ ∑ j, a j * a j :=
    Finset.single_le_sum (f := fun j => a j * a j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  have h1 : ∑ j, a j * a j = 1 := h
  rw [abs_le]
  constructor <;> nlinarith

lemma small_dot {P P' : Matrix (Fin 8) (Fin 8) ℝ} (hd : ∀ i j, |P' i j - P i j| ≤ 1 / 1000)
    {a b : V} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hPa : P.mulVec a = a) :
    |P'.mulVec a ⬝ᵥ b - a ⬝ᵥ b| ≤ 1 / 10 := by
  have e : P'.mulVec a ⬝ᵥ b - a ⬝ᵥ b = ∑ i, ∑ j, (P' i j - P i j) * a j * b i := by
    conv_lhs => rw [← hPa]
    rw [hPa]
    nth_rewrite 2 [← hPa]
    simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  have hb1 : ∀ i j, |(P' i j - P i j) * a j * b i| ≤ 1 / 1000 := by
    intro i j
    rw [abs_mul, abs_mul]
    have h1 := hd i j
    have h2 := abs_le_one ha j
    have h3 := abs_le_one hb i
    calc |P' i j - P i j| * |a j| * |b i| ≤ 1 / 1000 * 1 * 1 := by gcongr
      _ = 1 / 1000 := by norm_num
  calc _ ≤ ∑ i : Fin 8, |∑ j, (P' i j - P i j) * a j * b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 8, ∑ j : Fin 8, (1 / 1000 : ℝ) :=
      Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ => hb1 i j)
    _ ≤ 1 / 10 := by simp; norm_num

/-- Transport of a frame to a nearby projection by projection and Gram-Schmidt. -/
lemma fr_step {P P' : Matrix (Fin 8) (Fin 8) ℝ} (hP' : P' * P' = P')
    (hd : ∀ i j, |P' i j - P i j| ≤ 1 / 1000) {a b : V} (h : Fr P a b) :
    0 < P'.mulVec a ⬝ᵥ P'.mulVec a ∧
    0 < (P'.mulVec b - (P'.mulVec b ⬝ᵥ nz (P'.mulVec a)) • nz (P'.mulVec a)) ⬝ᵥ
      (P'.mulVec b - (P'.mulVec b ⬝ᵥ nz (P'.mulVec a)) • nz (P'.mulVec a)) ∧
    Fr P' (nz (P'.mulVec a))
      (nz (P'.mulVec b - (P'.mulVec b ⬝ᵥ nz (P'.mulVec a)) • nz (P'.mulVec a))) := by
  obtain ⟨ha, hb, hab, hPa, hPb⟩ := h
  have hba : b ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact hab
  have aa := small_dot hd ha ha hPa
  have ab := small_dot hd ha hb hPa
  have ba := small_dot hd hb ha hPb
  have bb := small_dot hd hb hb hPb
  rw [ha, abs_le] at aa
  rw [hb, abs_le] at bb
  rw [hab, sub_zero, abs_le] at ab
  rw [hba, sub_zero, abs_le] at ba
  have hPP : ∀ v : V, P'.mulVec (P'.mulVec v) = P'.mulVec v := fun v => by
    rw [Matrix.mulVec_mulVec, hP']
  set p := P'.mulVec a with hp
  set q := P'.mulVec b with hq
  have hp0 : p ≠ 0 := by
    intro h; rw [h, zero_dotProduct] at aa; linarith [aa.1]
  have hpp := dot_self_pos hp0
  have hw : q - (q ⬝ᵥ nz p) • nz p ≠ 0 := by
    intro h
    obtain ⟨c, hc⟩ : ∃ c : ℝ, q = c • p := by
      refine ⟨(q ⬝ᵥ nz p) * (√(p ⬝ᵥ p))⁻¹, ?_⟩
      have := sub_eq_zero.1 h
      conv_lhs => rw [this]
      conv_lhs => rw [nz]
      rw [smul_smul, nz]
    rw [hc, smul_dotProduct, smul_eq_mul] at ba bb
    have hc1 : |c| ≤ 1 / 5 := by
      rw [abs_le]
      constructor
      · by_contra hh
        push Not at hh
        nlinarith [aa.1, ba.1]
      · by_contra hh
        push Not at hh
        nlinarith [aa.1, ba.2]
    have h4 : |c * (p ⬝ᵥ b)| ≤ 1 / 5 * (1 / 10) := by
      rw [abs_mul]
      have := abs_le.2 ab
      gcongr
    have := abs_le.1 h4
    linarith [bb.1, this.2]
  have hnn : nz p ⬝ᵥ nz p = 1 := nz_mem hpp
  have hPn : P'.mulVec (nz p) = nz p := by simp only [nz, Matrix.mulVec_smul, hp, hPP]
  refine ⟨hpp, dot_self_pos hw, hnn, nz_mem (dot_self_pos hw), ?_, hPn, ?_⟩
  · have h0 : (q - (q ⬝ᵥ nz p) • nz p) ⬝ᵥ nz p = 0 := by
      rw [sub_dotProduct, smul_dotProduct, hnn, smul_eq_mul, mul_one, sub_self]
    rw [dotProduct_comm, nz_dot, h0, mul_zero]
  · rw [nz, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, hPn, hq, hPP]

/-- Frames move along a homotopy of rank-two projections. -/
lemma fr_march {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (G : unitInterval × X → Fin 8 → Fin 8 → ℝ) (hG : Continuous G)
    (h1 : ∀ p, Proj2 (Matrix.of (G p))) (a₀ b₀ : V) (h0 : ∀ x, Fr (Matrix.of (G (0, x))) a₀ b₀) :
    ∃ a b : X → V, Continuous a ∧ Continuous b ∧ ∀ x, Fr (Matrix.of (G (1, x))) (a x) (b x) := by
  refine march G hG (by norm_num : (0 : ℝ) < 1 / 1000)
    (fun t => ∃ a b : X → V, Continuous a ∧ Continuous b ∧
      ∀ x, Fr (Matrix.of (G (t, x))) (a x) (b x)) ?_ ?_
  · exact ⟨fun _ => a₀, fun _ => b₀, continuous_const, continuous_const, h0⟩
  · rintro t t' hd ⟨a, b, ha, hb, hf⟩
    have hs : Continuous fun x : X => G (t', x) :=
      hG.comp (continuous_const.prodMk continuous_id)
    have hmv : ∀ c : X → V, Continuous c →
        Continuous fun x => (Matrix.of (G (t', x))).mulVec (c x) := by
      intro c hc
      refine continuous_pi fun i => ?_
      have : ∀ j, Continuous fun x => G (t', x) i j := fun j =>
        (continuous_apply j).comp ((continuous_apply i).comp hs)
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
      exact continuous_finset_sum _ fun j _ => (this j).mul ((continuous_apply j).comp hc)
    have hst := fun x => fr_step (P := Matrix.of (G (t, x))) (P' := Matrix.of (G (t', x)))
      (h1 (t', x)).2.1 (fun i j => by
        have h2 := hd x
        rw [dist_comm] at h2
        have h3 := (dist_le_pi_dist (G (t', x) i) (G (t, x) i) j).trans
          ((dist_le_pi_dist (G (t', x)) (G (t, x)) i).trans h2.le)
        rw [Real.dist_eq] at h3
        exact h3) (hf x)
    have cn : ∀ c : X → V, Continuous c → (∀ x, 0 < c x ⬝ᵥ c x) →
        Continuous fun x => nz (c x) := by
      intro c hc h
      rw [← continuousOn_univ]
      exact con_nz hc.continuousOn fun x _ => h x
    have cp := cn _ (hmv a ha) fun x => (hst x).1
    have cd : ∀ c d : X → V, Continuous c → Continuous d → Continuous fun x => c x ⬝ᵥ d x :=
      fun c d hc hd => cont_dot.comp (hc.prodMk hd)
    have cw := cn _ ((hmv b hb).sub ((cd _ _ (hmv b hb) cp).smul cp)) fun x => (hst x).2.1
    exact ⟨_, _, cp, cw, fun x => (hst x).2.2⟩

/-- A frame over the closed upper hemisphere. -/
lemma frame_half (Q : V → Matrix (Fin 8) (Fin 8) ℝ) (hQ : ContinuousOn Q S)
    (hP : ∀ u ∈ S, Proj2 (Q u)) (i : Fin 8) :
    ∃ a b : V → V, ContinuousOn a (S ∩ {u | 0 ≤ u i}) ∧ ContinuousOn b (S ∩ {u | 0 ≤ u i}) ∧
      ∀ u ∈ S ∩ {u | 0 ≤ u i}, Fr (Q u) (a u) (b u) := by
  have hKc : IsCompact (S ∩ {u : V | 0 ≤ u i}) := compact_S.of_isClosed_subset
    (closed_S.inter (isClosed_le continuous_const (continuous_apply i))) fun u hu => hu.1
  have : CompactSpace ↥(S ∩ {u : V | 0 ≤ u i}) := isCompact_iff_compactSpace.1 hKc
  have hq : ContinuousOn (fun u => (fun k l => Q u k l : Fin 8 → Fin 8 → ℝ)) S := by
    refine continuousOn_pi.2 fun k => continuousOn_pi.2 fun l => ?_
    exact (continuous_id.matrix_elem k l).comp_continuousOn hQ
  have hm : ∀ u ∈ S ∩ {u : V | 0 ≤ u i}, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → nz (ct i t u) ∈ S :=
    fun u hu t h0 h1 => nz_mem (ct_pos h0 h1 hu.1 hu.2)
  have hΦ := ct_map (K := S ∩ {u : V | 0 ≤ u i}) i _ hq (fun u hu => hu.1) (fun u hu => hu.2) hm
  obtain ⟨a₀, b₀, h00⟩ := (hP _ (nz_mem (by rw [mem_S.1 (single_S i)]; exact one_pos :
    0 < (Pi.single i 1 : V) ⬝ᵥ Pi.single i 1))).frame
  obtain ⟨a, b, ha, hb, hf⟩ := fr_march _ hΦ
    (fun p => hP _ (hm _ p.2.2 _ p.1.2.1 p.1.2.2)) a₀ b₀
    (fun x => by
      show Fr (Q (nz (ct i 0 x))) a₀ b₀
      rw [ct_zero]; exact h00)
  obtain ⟨a', ha', hae⟩ := ext_on a ha
  obtain ⟨b', hb', hbe⟩ := ext_on b hb
  refine ⟨a', b', ha', hb', fun u hu => ?_⟩
  have h2 : Fr (Q (nz (ct i 1 u))) (a ⟨u, hu⟩) (b ⟨u, hu⟩) := hf ⟨u, hu⟩
  rw [ct_one, nz_of_mem hu.1] at h2
  rw [hae u hu, hbe u hu]
  exact h2

/-- The equator. -/
def Eq0 : Set V := S ∩ {u | u 0 = 0}

lemma neg_E {u : V} (h : u ∈ Eq0) : -u ∈ Eq0 := ⟨neg_S h.1, by
  have : u 0 = 0 := h.2
  simp [this]⟩

lemma pre_sphere (m : ℕ) (hm : 2 ≤ m) :
    IsPreconnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) := by
  refine isPreconnected_sphere ?_ 0 1
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
  exact_mod_cast hm

lemma pre_E : IsPreconnected Eq0 := by
  have h := (pre_sphere 7 (by norm_num)).image
    (fun y => (Fin.cons 0 (fun j => y j) : V)) (by
      refine Continuous.continuousOn (continuous_pi fun j => ?_)
      refine Fin.cases ?_ (fun k => ?_) j
      · simp only [Fin.cons_zero]; exact continuous_const
      · simp only [Fin.cons_succ]; fun_prop)
  rw [EuclideanSpace.sphere_zero_eq _ zero_le_one] at h
  convert h using 1
  ext u
  constructor
  · rintro ⟨h1, h2⟩
    have h2 : u 0 = 0 := h2
    refine ⟨WithLp.toLp 2 (fun j => u j.succ), ?_, ?_⟩
    · have h1 : ∑ i, u i * u i = 1 := h1
      rw [Fin.sum_univ_succ, h2] at h1
      simp only [mem_setOf_eq, pow_two]
      linarith
    · funext j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp [h2]
      · simp
  · rintro ⟨y, hy, rfl⟩
    simp only [mem_setOf_eq, pow_two] at hy
    refine ⟨?_, by simp⟩
    show ∑ i, _ = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    linarith

lemma pre_F : IsPreconnected (Eq0 ∩ {u | u 1 = 0}) := by
  have h := (pre_sphere 6 (by norm_num)).image
    (fun y => (Fin.cons 0 (Fin.cons 0 (fun j => y j) : Fin 7 → ℝ) : V)) (by
      refine Continuous.continuousOn (continuous_pi fun j => ?_)
      refine Fin.cases ?_ (fun k => ?_) j
      · simp only [Fin.cons_zero]; exact continuous_const
      · simp only [Fin.cons_succ]
        refine Fin.cases ?_ (fun l => ?_) k
        · simp only [Fin.cons_zero]; exact continuous_const
        · simp only [Fin.cons_succ]; fun_prop)
  rw [EuclideanSpace.sphere_zero_eq _ zero_le_one] at h
  convert h using 1
  ext u
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h2 : u 0 = 0 := h2
    have h3 : u (Fin.succ 0) = 0 := h3
    refine ⟨WithLp.toLp 2 (fun j => u j.succ.succ), ?_, ?_⟩
    · have h1 : ∑ i, u i * u i = 1 := h1
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, h2, h3] at h1
      simp only [mem_setOf_eq, pow_two]
      linarith
    · funext j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp [h2]
      · refine Fin.cases ?_ (fun l => ?_) k
        · simp only [Fin.cons_succ, Fin.cons_zero, h3]
        · simp
  · rintro ⟨y, hy, rfl⟩
    simp only [mem_setOf_eq, pow_two] at hy
    refine ⟨⟨?_, by simp⟩, ?_⟩
    · show ∑ i, _ = _
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      linarith
    · show (Fin.cons 0 (Fin.cons 0 (fun j => y j) : Fin 7 → ℝ) : V) (Fin.succ 0) = 0
      simp only [Fin.cons_succ, Fin.cons_zero]

lemma closed_E : IsClosed Eq0 :=
  closed_S.inter (isClosed_eq (continuous_apply 0) continuous_const)

lemma ct_E : ∀ u ∈ Eq0, 0 ≤ u 1 → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → nz (ct 1 t u) ∈ Eq0 := by
  intro u hu h1 t h0 ht
  refine ⟨nz_mem (ct_pos h0 ht hu.1 h1), ?_⟩
  have h2 : u 0 = 0 := hu.2
  have h3 : (Pi.single 1 1 : V) 0 = 0 := Pi.single_eq_of_ne (by decide) _
  simp [nz, ct, h2, h3]

/-- The transition angle of a frame along the equator. -/
lemma angle (a b : V → V) (ha : ContinuousOn a Eq0) (hb : ContinuousOn b Eq0)
    (Q : V → Matrix (Fin 8) (Fin 8) ℝ) (hP : ∀ u ∈ S, Proj2 (Q u)) (he : ∀ u ∈ S, Q (-u) = Q u)
    (hf : ∀ u ∈ Eq0, Fr (Q u) (a u) (b u)) :
    ∃ θ : V → ℝ, ContinuousOn θ Eq0 ∧
      ((∃ k : ℤ, ∀ u ∈ Eq0, θ (-u) = 2 * Real.pi * k - θ u ∧
          a (-u) = Real.cos (θ u) • a u + Real.sin (θ u) • b u ∧
          b (-u) = -Real.sin (θ u) • a u + Real.cos (θ u) • b u) ∨
        (∀ u ∈ Eq0, θ (-u) = θ u ∧
          a (-u) = Real.cos (θ u) • a u + Real.sin (θ u) • b u ∧
          b (-u) = Real.sin (θ u) • a u + -Real.cos (θ u) • b u)) := by
  have hcn : ∀ c : V → V, ContinuousOn c Eq0 → ContinuousOn (fun u => c (-u)) Eq0 := fun c hc =>
    hc.comp continuous_neg.continuousOn fun u hu => neg_E hu
  obtain ⟨p, hp⟩ : ∃ p : V → ℝ, ∀ u, p u = a (-u) ⬝ᵥ a u := ⟨_, fun _ => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : V → ℝ, ∀ u, q u = a (-u) ⬝ᵥ b u := ⟨_, fun _ => rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : V → ℝ, ∀ u, r u = b (-u) ⬝ᵥ a u := ⟨_, fun _ => rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : V → ℝ, ∀ u, s u = b (-u) ⬝ᵥ b u := ⟨_, fun _ => rfl⟩
  have cp : ContinuousOn p Eq0 := (con_dot (hcn a ha) ha).congr fun u _ => hp u
  have cq : ContinuousOn q Eq0 := (con_dot (hcn a ha) hb).congr fun u _ => hq u
  have cr : ContinuousOn r Eq0 := (con_dot (hcn b hb) ha).congr fun u _ => hr u
  have cs : ContinuousOn s Eq0 := (con_dot (hcn b hb) hb).congr fun u _ => hs u
  have pn : ∀ u, p (-u) = p u := fun u => by rw [hp, hp, neg_neg, dotProduct_comm]
  have qn : ∀ u, q (-u) = r u := fun u => by rw [hq, hr, neg_neg, dotProduct_comm]
  have sa : ∀ u ∈ Eq0, a (-u) = p u • a u + q u • b u := fun u hu => by
    rw [hp, hq]
    exact (hf u hu).span (hP u hu.1) (by rw [← he u hu.1]; exact (hf _ (neg_E hu)).2.2.2.1)
  have sb : ∀ u ∈ Eq0, b (-u) = r u • a u + s u • b u := fun u hu => by
    rw [hr, hs]
    exact (hf u hu).span (hP u hu.1) (by rw [← he u hu.1]; exact (hf _ (neg_E hu)).2.2.2.2)
  have dd : ∀ u ∈ Eq0, ∀ x y z w : ℝ,
      (x • a u + y • b u) ⬝ᵥ (z • a u + w • b u) = x * z + y * w := by
    intro u hu x y z w
    obtain ⟨h1, h2, h3, -, -⟩ := hf u hu
    have h4 : b u ⬝ᵥ a u = 0 := by rw [dotProduct_comm]; exact h3
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, h1, h2, h3, h4,
      smul_eq_mul]
    ring
  have e1 : ∀ u ∈ Eq0, p u * p u + q u * q u = 1 := fun u hu => by
    rw [← dd u hu, ← sa u hu]; exact (hf _ (neg_E hu)).1
  have e2 : ∀ u ∈ Eq0, r u * r u + s u * s u = 1 := fun u hu => by
    rw [← dd u hu, ← sb u hu]; exact (hf _ (neg_E hu)).2.1
  have e3 : ∀ u ∈ Eq0, p u * r u + q u * s u = 0 := fun u hu => by
    rw [← dd u hu, ← sa u hu, ← sb u hu]; exact (hf _ (neg_E hu)).2.2.1
  -- the determinant has a constant sign
  have hD : ∀ u ∈ Eq0, p u * s u - q u * r u = 1 ∨ p u * s u - q u * r u = -1 := fun u hu => by
    have : (p u * s u - q u * r u) ^ 2 = 1 := by
      linear_combination (r u * r u + s u * s u) * e1 u hu + e2 u hu
        - (p u * r u + q u * s u) * e3 u hu
    have h2 : (p u * s u - q u * r u - 1) * (p u * s u - q u * r u + 1) = 0 := by
      linear_combination this
    rcases mul_eq_zero.1 h2 with h | h
    · left; linarith
    · right; linarith
  have hDc : (∀ u ∈ Eq0, p u * s u - q u * r u = 1) ∨
      (∀ u ∈ Eq0, p u * s u - q u * r u = -1) := by
    obtain ⟨k, hk⟩ := int_const pre_E (fun u => p u * s u - q u * r u)
      ((cp.mul cs).sub (cq.mul cr)) (fun u hu => by
        rcases hD u hu with h | h
        · exact ⟨1, by rw [h]; norm_num⟩
        · exact ⟨-1, by rw [h]; norm_num⟩)
    rcases Eq0.eq_empty_or_nonempty with h | ⟨u₀, h0⟩
    · left; rw [h]; simp
    · rcases hD u₀ h0 with h | h
      · left; intro u hu; rw [hk u hu, ← hk u₀ h0]; exact h
      · right; intro u hu; rw [hk u hu, ← hk u₀ h0]; exact h
  -- the angle on the closed half of the equator
  obtain ⟨φ, hφ, hφe⟩ := lift_half (E := Eq0) (fun u hu => hu.1) closed_E 1 ct_E
    (fun u => (p u : ℂ) + (q u : ℂ) * Complex.I)
    ((Complex.continuous_ofReal.comp_continuousOn cp).add
      ((Complex.continuous_ofReal.comp_continuousOn cq).mul continuousOn_const))
    (fun u hu => by
      rw [Complex.norm_add_mul_I, pow_two, pow_two, e1 u hu, Real.sqrt_one])
  have hc : ∀ u ∈ Eq0, 0 ≤ u 1 → p u = Real.cos (φ u) := fun u hu h1 => by
    have := congrArg Complex.re (hφe u ⟨hu, h1⟩)
    rw [Complex.exp_ofReal_mul_I_re] at this
    simpa using this
  have hsn : ∀ u ∈ Eq0, 0 ≤ u 1 → q u = Real.sin (φ u) := fun u hu h1 => by
    have := congrArg Complex.im (hφe u ⟨hu, h1⟩)
    rw [Complex.exp_ofReal_mul_I_im] at this
    simpa using this
  have hEn : ∀ u ∈ Eq0, -u ∈ Eq0 := fun u hu => neg_E hu
  have hFn : ∀ u ∈ Eq0 ∩ {u : V | u 1 = 0}, -u ∈ Eq0 ∩ {u : V | u 1 = 0} := fun u hu =>
    ⟨neg_E hu.1, by have : u 1 = 0 := hu.2; simp [this]⟩
  have hFs : ∀ u ∈ Eq0 ∩ {u : V | u 1 = 0}, 0 ≤ u 1 := fun u hu => (hu.2 : u 1 = 0).ge
  have cF : ContinuousOn φ (Eq0 ∩ {u : V | u 1 = 0}) := hφ.mono fun u hu => ⟨hu.1, hFs u hu⟩
  have cFn : ContinuousOn (fun u => φ (-u)) (Eq0 ∩ {u : V | u 1 = 0}) :=
    cF.comp continuous_neg.continuousOn hFn
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  rcases hDc with hD1 | hD1
  · have hsp : ∀ u ∈ Eq0, s u = p u := fun u hu => by
      linear_combination -s u * e1 u hu + p u * hD1 u hu + q u * e3 u hu
    have hrq : ∀ u ∈ Eq0, r u = -q u := fun u hu => by
      linear_combination -r u * e1 u hu + p u * e3 u hu - q u * hD1 u hu
    obtain ⟨k, hk⟩ := int_const pre_F (fun u => (φ u + φ (-u)) / (2 * Real.pi))
      ((cF.add cFn).div_const _) (fun u hu => by
        have h1 : Real.cos (φ u + φ (-u)) = 1 := by
          rw [Real.cos_add, ← hc u hu.1 (hFs u hu), ← hc _ (hFn u hu).1 (hFs _ (hFn u hu)),
            ← hsn u hu.1 (hFs u hu), ← hsn _ (hFn u hu).1 (hFs _ (hFn u hu)), pn, qn,
            hrq u hu.1]
          linear_combination e1 u hu.1
        obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h1
        exact ⟨n, by rw [← hn, mul_div_cancel_right₀ _ hpi]⟩)
    obtain ⟨θ, hθ, hθn, hθe⟩ := glue hEn 1 (fun x : ℝ => 2 * Real.pi * k - x) (by fun_prop)
      (fun y => by ring) φ hφ (fun u hu h1 => by
        have := hk u ⟨hu, h1⟩
        rw [div_eq_iff hpi] at this
        linarith)
    have hcs : ∀ u ∈ Eq0, p u = Real.cos (θ u) ∧ q u = Real.sin (θ u) := by
      intro u hu
      rcases le_total 0 (u 1) with h | h
      · rw [hθe u h]; exact ⟨hc u hu h, hsn u hu h⟩
      · have h' : 0 ≤ (-u) 1 := by simpa using h
        have t1 := hθn (-u) (neg_E hu)
        rw [neg_neg, hθe _ h'] at t1
        have t2 : θ u = k * (2 * Real.pi) - φ (-u) := by rw [t1]; ring
        rw [t2, Real.cos_int_mul_two_pi_sub, Real.sin_int_mul_two_pi_sub, ← hc _ (neg_E hu) h',
          ← hsn _ (neg_E hu) h', pn, qn, hrq u hu]
        simp
    refine ⟨θ, hθ, Or.inl ⟨k, fun u hu => ⟨hθn u hu, ?_, ?_⟩⟩⟩
    · rw [← (hcs u hu).1, ← (hcs u hu).2]; exact sa u hu
    · rw [← (hcs u hu).1, ← (hcs u hu).2, ← hrq u hu]
      conv_rhs => rw [← hsp u hu]
      exact sb u hu
  · have hsp : ∀ u ∈ Eq0, s u = -p u := fun u hu => by
      linear_combination -s u * e1 u hu + p u * hD1 u hu + q u * e3 u hu
    have hrq : ∀ u ∈ Eq0, r u = q u := fun u hu => by
      linear_combination -r u * e1 u hu + p u * e3 u hu - q u * hD1 u hu
    obtain ⟨k, hk⟩ := int_const pre_F (fun u => (φ u - φ (-u)) / (2 * Real.pi))
      ((cF.sub cFn).div_const _) (fun u hu => by
        have h1 : Real.cos (φ u - φ (-u)) = 1 := by
          rw [Real.cos_sub, ← hc u hu.1 (hFs u hu), ← hc _ (hFn u hu).1 (hFs _ (hFn u hu)),
            ← hsn u hu.1 (hFs u hu), ← hsn _ (hFn u hu).1 (hFs _ (hFn u hu)), pn, qn,
            hrq u hu.1]
          linear_combination e1 u hu.1
        obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h1
        exact ⟨n, by rw [← hn, mul_div_cancel_right₀ _ hpi]⟩)
    obtain ⟨θ, hθ, hθn, hθe⟩ := glue hEn 1 (fun x : ℝ => x) continuous_id
      (fun y => rfl) φ hφ (fun u hu h1 => by
        have t1 := hk u ⟨hu, h1⟩
        have t2 := hk (-u) (hFn u ⟨hu, h1⟩)
        simp only [neg_neg] at t1 t2
        have t3 : (φ u - φ (-u)) / (2 * Real.pi) = 0 := by
          have : (φ (-u) - φ u) / (2 * Real.pi) = -((φ u - φ (-u)) / (2 * Real.pi)) := by ring
          linarith
        rw [div_eq_zero_iff, or_iff_left hpi] at t3
        linarith)
    have hcs : ∀ u ∈ Eq0, p u = Real.cos (θ u) ∧ q u = Real.sin (θ u) := by
      intro u hu
      rcases le_total 0 (u 1) with h | h
      · rw [hθe u h]; exact ⟨hc u hu h, hsn u hu h⟩
      · have h' : 0 ≤ (-u) 1 := by simpa using h
        have t1 := hθn (-u) (neg_E hu)
        rw [neg_neg, hθe _ h'] at t1
        rw [t1, ← hc _ (neg_E hu) h', ← hsn _ (neg_E hu) h', pn, qn, hrq u hu]
        exact ⟨rfl, rfl⟩
    refine ⟨θ, hθ, Or.inr fun u hu => ⟨hθn u hu, ?_, ?_⟩⟩
    · rw [← (hcs u hu).1, ← (hcs u hu).2]; exact sa u hu
    · rw [← (hcs u hu).1, ← (hcs u hu).2, ← hsp u hu]
      conv_rhs => rw [← hrq u hu]
      exact sb u hu

/-- An even unit section over the closed hemisphere is impossible. -/
lemma even_bad (Q : V → Matrix (Fin 8) (Fin 8) ℝ) (hP : ∀ u ∈ S, Proj2 (Q u))
    (he : ∀ u ∈ S, Q (-u) = Q u) (h0 : ∀ u ∈ S, (Q u).mulVec u = 0) (t : V → V)
    (ht : ContinuousOn t (S ∩ {u | 0 ≤ u 0})) (h1 : ∀ u ∈ S ∩ {u | 0 ≤ u 0}, t u ⬝ᵥ t u = 1)
    (h2 : ∀ u ∈ S ∩ {u | 0 ≤ u 0}, (Q u).mulVec (t u) = t u)
    (h3 : ∀ u ∈ Eq0, t (-u) = t u) : False := by
  obtain ⟨σ, hσ, hσn, hσe⟩ := glue (fun u hu => neg_S hu) 0 (fun x : V => x) continuous_id
    (fun _ => rfl) t ht (fun u hu h => h3 u ⟨hu, h⟩)
  have key : ∀ u ∈ S, σ u ⬝ᵥ σ u = 1 ∧ (Q u).mulVec (σ u) = σ u := by
    intro u hu
    rcases le_total 0 (u 0) with h | h
    · rw [hσe u h]; exact ⟨h1 u ⟨hu, h⟩, h2 u ⟨hu, h⟩⟩
    · have h' : 0 ≤ (-u) 0 := by simpa using h
      rw [← hσn u hu, hσe _ h', ← he u hu]
      exact ⟨h1 _ ⟨neg_S hu, h'⟩, h2 _ ⟨neg_S hu, h'⟩⟩
  refine no_even σ hσ hσn (fun u hu => (key u hu).1) fun u hu => ?_
  rw [← (key u hu).2, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    (hP u hu).1, h0 u hu, zero_dotProduct]

lemma Fr.rot {P : Matrix (Fin 8) (Fin 8) ℝ} {a b : V} (h : Fr P a b) (x : ℝ) :
    Fr P (Real.cos x • a + Real.sin x • b) (-Real.sin x • a + Real.cos x • b) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have h6 : b ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact h3
  have := Real.sin_sq_add_cos_sq x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, h1, h2, h3, h6,
      smul_eq_mul]
    linear_combination this
  · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, h1, h2, h3, h6,
      smul_eq_mul]
    linear_combination this
  · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, h1, h2, h3, h6,
      smul_eq_mul]
    ring
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h4, h5]
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h4, h5]

theorem split (Q : V → Matrix (Fin 8) (Fin 8) ℝ) (hQ : ContinuousOn Q S)
    (he : ∀ u ∈ S, Q (-u) = Q u) (hP : ∀ u ∈ S, Proj2 (Q u))
    (h0 : ∀ u ∈ S, (Q u).mulVec u = 0) :
    ∃ s₁ s₂ : V → V, ContinuousOn s₁ S ∧ ContinuousOn s₂ S ∧
      (∀ u ∈ S, s₁ (-u) = -s₁ u ∧ s₂ (-u) = -s₂ u) ∧ ∀ u ∈ S, Fr (Q u) (s₁ u) (s₂ u) := by
  obtain ⟨a, b, ha, hb, hf⟩ := frame_half Q hQ hP 0
  have hEH : Eq0 ⊆ S ∩ {u : V | 0 ≤ u 0} := fun u hu => ⟨hu.1, (hu.2 : u 0 = 0).ge⟩
  obtain ⟨θ, hθ, hcase⟩ := angle a b (ha.mono hEH) (hb.mono hEH) Q hP he fun u hu => hf u (hEH hu)
  obtain ⟨α, hα⟩ := ContinuousMap.exists_restrict_eq closed_E
    (⟨Eq0.restrict fun u => θ u / 2, by
      exact continuousOn_iff_continuous_restrict.1 (hθ.div_const 2)⟩ : C(↥Eq0, ℝ))
  have hαe : ∀ u ∈ Eq0, α u = θ u / 2 := fun u hu => congrArg (fun f => f ⟨u, hu⟩) hα
  have cα : ContinuousOn (fun u => α u) (S ∩ {u : V | 0 ≤ u 0}) := α.continuous.continuousOn
  have cc := Real.continuous_cos.comp_continuousOn cα
  have cs := Real.continuous_sin.comp_continuousOn cα
  obtain ⟨t₁, ht1⟩ : ∃ t : V → V, ∀ u, t u = Real.cos (α u) • a u + Real.sin (α u) • b u :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨t₂, ht2⟩ : ∃ t : V → V, ∀ u, t u = -Real.sin (α u) • a u + Real.cos (α u) • b u :=
    ⟨_, fun _ => rfl⟩
  have c1 : ContinuousOn t₁ (S ∩ {u : V | 0 ≤ u 0}) :=
    ((cc.smul ha).add (cs.smul hb)).congr fun u _ => ht1 u
  have c2 : ContinuousOn t₂ (S ∩ {u : V | 0 ≤ u 0}) :=
    ((cs.neg.smul ha).add (cc.smul hb)).congr fun u _ => ht2 u
  have hF : ∀ u ∈ S ∩ {u : V | 0 ≤ u 0}, Fr (Q u) (t₁ u) (t₂ u) := fun u hu => by
    rw [ht1, ht2]; exact (hf u hu).rot _
  rcases hcase with ⟨k, hk⟩ | hk
  · have hA : ∀ u ∈ Eq0, ∀ ε : ℝ, Real.cos (Real.pi * k + θ u / 2) = ε * Real.cos (θ u / 2) →
        Real.sin (Real.pi * k + θ u / 2) = ε * Real.sin (θ u / 2) →
        t₁ (-u) = ε • t₁ u ∧ t₂ (-u) = ε • t₂ u := by
      intro u hu ε e1 e2
      obtain ⟨k1, k2, k3⟩ := hk u hu
      have h1 : Real.pi * k + θ u / 2 = α (-u) + θ u := by
        rw [hαe _ (neg_E hu), k1]; ring
      rw [h1, Real.cos_add] at e1
      rw [h1, Real.sin_add] at e2
      constructor
      · rw [ht1, ht1, k2, k3, hαe u hu]
        funext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination a u j * e1 + b u j * e2
      · rw [ht2, ht2, k2, k3, hαe u hu]
        funext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination b u j * e1 - a u j * e2
    rcases Int.even_or_odd' k with ⟨m, hm | hm⟩
    · exfalso
      refine even_bad Q hP he h0 t₁ c1 (fun u hu => (hF u hu).1) (fun u hu => (hF u hu).2.2.2.1)
        fun u hu => ?_
      have e : Real.pi * k + θ u / 2 = θ u / 2 + m * (2 * Real.pi) := by
        rw [hm]; push_cast; ring
      have := (hA u hu 1 (by rw [e, Real.cos_add_int_mul_two_pi, one_mul])
        (by rw [e, Real.sin_add_int_mul_two_pi, one_mul])).1
      rw [this, one_smul]
    · have hodd : ∀ u ∈ Eq0, t₁ (-u) = -t₁ u ∧ t₂ (-u) = -t₂ u := by
        intro u hu
        have e : Real.pi * k + θ u / 2 = θ u / 2 + Real.pi + m * (2 * Real.pi) := by
          rw [hm]; push_cast; ring
        have := hA u hu (-1) (by rw [e, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]; ring)
          (by rw [e, Real.sin_add_int_mul_two_pi, Real.sin_add_pi]; ring)
        simpa using this
      obtain ⟨σ₁, hs1, hn1, hh1⟩ := glue (fun u hu => neg_S hu) 0 (fun x : V => -x) continuous_neg
        (fun _ => neg_neg _) t₁ c1 (fun u hu h => (hodd u ⟨hu, h⟩).1)
      obtain ⟨σ₂, hs2, hn2, hh2⟩ := glue (fun u hu => neg_S hu) 0 (fun x : V => -x) continuous_neg
        (fun _ => neg_neg _) t₂ c2 (fun u hu h => (hodd u ⟨hu, h⟩).2)
      refine ⟨σ₁, σ₂, hs1, hs2, fun u hu => ⟨hn1 u hu, hn2 u hu⟩, fun u hu => ?_⟩
      rcases le_total 0 (u 0) with h | h
      · rw [hh1 u h, hh2 u h]; exact hF u ⟨hu, h⟩
      · have h' : 0 ≤ (-u) 0 := by simpa using h
        have g1 := hn1 (-u) (neg_S hu)
        have g2 := hn2 (-u) (neg_S hu)
        rw [neg_neg, hh1 _ h'] at g1
        rw [neg_neg, hh2 _ h'] at g2
        have hh := hF (-u) ⟨neg_S hu, h'⟩
        rw [he u hu] at hh
        obtain ⟨f1, f2, f3, f4, f5⟩ := hh
        rw [g1, g2]
        exact ⟨by simpa using f1, by simpa using f2, by simpa using f3,
          by rw [Matrix.mulVec_neg, f4], by rw [Matrix.mulVec_neg, f5]⟩
  · exfalso
    refine even_bad Q hP he h0 t₁ c1 (fun u hu => (hF u hu).1) (fun u hu => (hF u hu).2.2.2.1)
      fun u hu => ?_
    obtain ⟨k1, k2, k3⟩ := hk u hu
    have h1 : α (-u) = θ u / 2 := by rw [hαe _ (neg_E hu), k1]
    have h2 : θ u / 2 = θ u - θ u / 2 := by ring
    have e1 : Real.cos (θ u / 2) = Real.cos (θ u) * Real.cos (θ u / 2) +
        Real.sin (θ u) * Real.sin (θ u / 2) := by rw [← Real.cos_sub, ← h2]
    have e2 : Real.sin (θ u / 2) = Real.sin (θ u) * Real.cos (θ u / 2) -
        Real.cos (θ u) * Real.sin (θ u / 2) := by rw [← Real.sin_sub, ← h2]
    rw [ht1, ht1, k2, k3, hαe u hu, h1]
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -a u j * e1 - b u j * e2

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro Q hQ he hs hi ht htr
  obtain ⟨s₁, s₂, h1, h2, h3, h4⟩ :=
    OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1.split Q hQ he
      (fun u hu => ⟨hs u hu, hi u hu, htr u hu⟩) ht
  exact ⟨s₁, s₂, h1, h2, h3, h4⟩
