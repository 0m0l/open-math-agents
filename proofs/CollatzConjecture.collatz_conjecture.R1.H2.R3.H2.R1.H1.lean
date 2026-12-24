import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R1

-- Credit: @ilpoli
/-!
This file excludes the one-climb equation from Steiner's theorem for
every positive p, q and h with 2^p h > 2. The logarithm estimate comes
from @ilpoli, PR 244774, commit 2b91ec65596738f36eec7848b16f7e4605d2efeb.
The smallness of the simultaneous Padé errors gives a lower bound for
N log 2 - K log 3. The sections on Padé algebra, integrals and the
bad-case identity are adapted from CollatzMCycles.Diophantine by Hamed
Sadeghi and collaborators, revision 7938ce2ba880e376d163e0a984bb865c38af2d3a:
https://github.com/hamsade-google/collatz-mcycles-lean
Used under the Apache License, Version 2.0, reproduced below.
This file combines the source modules and removes estimates superseded by
the central-binomial denominator bound. That bound, the revised choice of
Padé index and the final implication give the uniform exponent 16.
-/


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

-- Adapted from Lcm.lean
namespace CollatzMCycles.Diophantine

open Nat

/-- `D n = lcm (1, …, n)`. -/
abbrev D (n : ℕ) : ℕ := Nat.lcmUpto n

theorem D_pos (n : ℕ) : 0 < D n := Nat.lcmUpto_pos n

theorem D_ne_zero (n : ℕ) : D n ≠ 0 := Nat.lcmUpto_ne_zero n

theorem dvd_D {j n : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ n) : j ∣ D n :=
  Finset.dvd_lcm (f := id) (by simp [h1, h2])

end CollatzMCycles.Diophantine


-- Adapted from PadeAlgebra.lean
namespace CollatzMCycles.Diophantine

open Polynomial Finset

noncomputable section

/-- `N₁(X) = (X−28)(X−30)(X−35)²(X−40)(X−42)`. -/
def N1 : ℤ[X] := (X - C 28) * (X - C 30) * (X - C 35) ^ 2 * (X - C 40) * (X - C 42)

/-- `B₁(w)` with `N₁(420 w) = 864360000 · B₁(w)`. -/
def B1 : ℤ[X] :=
  (1 - C 15 * X) * (1 - C 14 * X) * (1 - C 12 * X) ^ 2 * (2 - C 21 * X) * (1 - C 10 * X)

theorem N1_comp_scale : N1.comp (C 420 * X) = C 864360000 * B1 := by
  apply Polynomial.funext
  intro r
  simp [N1, B1]
  ring

theorem N1_comp_refl : N1.comp (C 70 - X) = N1 := by
  apply Polynomial.funext
  intro r
  simp [N1]
  ring

theorem comp_refl_refl (f : ℤ[X]) : (f.comp (C 70 - X)).comp (C 70 - X) = f := by
  rw [comp_assoc]
  simp

/-- `S_k = Σ_{j ≤ 2k} (6X)^j`. -/
def S (k : ℕ) : ℤ[X] := ∑ j ∈ range (2 * k + 1), (C 6 * X) ^ j

theorem S_mul : S k * (1 - C 6 * X) = 1 - (C 6 * X) ^ (2 * k + 1) := geom_sum_mul_neg _ _

/-- `Û_k = B₁^k S_k^{2k+1} mod X^{2k+1}`. -/
def Uhat (k : ℕ) : ℤ[X] := (B1 ^ k * S k ^ (2 * k + 1)) %ₘ X ^ (2 * k + 1)

theorem Uhat_coeff_eq_zero {k n : ℕ} (hn : 2 * k < n) : (Uhat k).coeff n = 0 := by
  apply coeff_eq_zero_of_degree_lt
  calc (Uhat k).degree < (X ^ (2 * k + 1) : ℤ[X]).degree := degree_modByMonic_lt _ (monic_X_pow _)
    _ = (2 * k + 1 : ℕ) := degree_X_pow _
    _ ≤ n := by exact_mod_cast hn

theorem Uhat_natDegree_le (k : ℕ) : (Uhat k).natDegree ≤ 2 * k :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hn => Uhat_coeff_eq_zero hn

theorem X_pow_dvd_B1_sub (k : ℕ) :
    X ^ (2 * k + 1) ∣ B1 ^ k - Uhat k * (1 - C 6 * X) ^ (2 * k + 1) := by
  set m := 2 * k + 1
  set q := (B1 ^ k * S k ^ m) /ₘ X ^ m
  have hmod : Uhat k + X ^ m * q = B1 ^ k * S k ^ m := modByMonic_add_div _ (X ^ m)
  have hS : S k * (1 - C 6 * X) = 1 - (C 6 * X) ^ m := S_mul
  have key : B1 ^ k - Uhat k * (1 - C 6 * X) ^ m =
      B1 ^ k * (1 - (1 - (C 6 * X) ^ m) ^ m) + X ^ m * (q * (1 - C 6 * X) ^ m) := by
    rw [← hS, mul_pow]
    linear_combination (-(1 - C 6 * X) ^ m) * hmod
  rw [key]
  apply dvd_add
  · apply Dvd.dvd.mul_left
    have h1 : (1 : ℤ[X]) - (1 - (C 6 * X) ^ m) ∣ 1 ^ m - (1 - (C 6 * X) ^ m) ^ m :=
      sub_dvd_pow_sub_pow _ _ _
    rw [one_pow] at h1
    refine dvd_trans ?_ h1
    rw [sub_sub_cancel, mul_pow]
    exact Dvd.intro_left _ rfl
  · exact Dvd.intro _ rfl

/-- `Ũ_k = 70 · U_k = Σ_j 420^{2k−j} û_j X^j`. -/
def Ut (k : ℕ) : ℤ[X] := ∑ j ∈ range (2 * k + 1), C (420 ^ (2 * k - j) * (Uhat k).coeff j) * X ^ j

theorem Ut_coeff (k n : ℕ) :
    (Ut k).coeff n = if n ≤ 2 * k then 420 ^ (2 * k - n) * (Uhat k).coeff n else 0 := by
  simp only [Ut, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

theorem Ut_coeff_of_le {k n : ℕ} (hn : n ≤ 2 * k) :
    (Ut k).coeff n = 420 ^ (2 * k - n) * (Uhat k).coeff n := by
  rw [Ut_coeff, ite_eq_left_iff.mpr fun h => absurd hn h]

theorem Ut_natDegree_le (k : ℕ) : (Ut k).natDegree ≤ 2 * k :=
  natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by
    rw [Ut_coeff, ite_eq_right_iff.mpr fun h => absurd h (by omega)]

theorem Ut_comp_scale (k : ℕ) : (Ut k).comp (C 420 * X) = C (420 ^ (2 * k)) * Uhat k := by
  ext n
  rw [comp_C_mul_X_coeff, coeff_C_mul, Ut_coeff]
  split_ifs with h
  · rw [mul_comm, ← mul_assoc, ← pow_add, Nat.add_sub_of_le h]
  · rw [Uhat_coeff_eq_zero (by omega), mul_zero, zero_mul]

theorem scale_const (k : ℕ) : (420 : ℤ) ^ (2 * k) * 70 ^ (2 * k + 1) = 70 * 864360000 ^ k := by
  rw [show (864360000 : ℤ) = 420 ^ 2 * 70 ^ 2 by norm_num, mul_pow, ← pow_mul, ← pow_mul]
  ring

/-- The main congruence `X^{2k+1} ∣ 70 N₁^k − Ũ (70 − X)^{2k+1}`. -/
theorem X_pow_dvd_main (k : ℕ) :
    X ^ (2 * k + 1) ∣ C 70 * N1 ^ k - Ut k * (C 70 - X) ^ (2 * k + 1) := by
  set m := 2 * k + 1
  set f := C 70 * N1 ^ k - Ut k * (C 70 - X) ^ m with hf
  have hcomp : f.comp (C 420 * X) =
      C (70 * 864360000 ^ k) * (B1 ^ k - Uhat k * (1 - C 6 * X) ^ m) := by
    have h70 : (C 70 - X : ℤ[X]).comp (C 420 * X) = C 70 * (1 - C 6 * X) := by
      simp only [sub_comp, C_comp, X_comp]
      rw [show (C 420 : ℤ[X]) = C 70 * C 6 by rw [← C_mul]; norm_num]
      ring
    rw [hf, sub_comp, mul_comp, mul_comp, pow_comp, pow_comp, C_comp, N1_comp_scale,
      Ut_comp_scale, h70, mul_pow, mul_pow, ← C_pow, ← C_pow]
    have hsc : (C 70 : ℤ[X]) * C (864360000 ^ k) = C (70 * 864360000 ^ k) := by rw [← C_mul]
    have : (C (420 ^ (2 * k)) : ℤ[X]) * C (70 ^ m) = C (70 * 864360000 ^ k) := by
      rw [← C_mul, scale_const]
    linear_combination (B1 ^ k) * hsc - (Uhat k * (1 - C 6 * X) ^ m) * this
  have hdvd := X_pow_dvd_B1_sub k
  rw [X_pow_dvd_iff] at hdvd ⊢
  intro d hd
  have h1 := congrArg (fun p => p.coeff d) hcomp
  rw [comp_C_mul_X_coeff, coeff_C_mul, hdvd d hd, mul_zero] at h1
  rcases mul_eq_zero.mp h1 with h | h
  · exact h
  · exact absurd h (pow_ne_zero _ (by norm_num))

/-- Numerator `Num_k = 70 N₁^k − Ũ(X)(70−X)^{2k+1} − Ũ(70−X) X^{2k+1}`. -/
def Num (k : ℕ) : ℤ[X] :=
  C 70 * N1 ^ k - Ut k * (C 70 - X) ^ (2 * k + 1) - (Ut k).comp (C 70 - X) * X ^ (2 * k + 1)

theorem X_pow_dvd_Num (k : ℕ) : X ^ (2 * k + 1) ∣ Num k :=
  dvd_sub (X_pow_dvd_main k) (dvd_mul_left _ _)

theorem Num_comp_refl (k : ℕ) : (Num k).comp (C 70 - X) = Num k := by
  simp only [Num, sub_comp, mul_comp, pow_comp, C_comp, X_comp, N1_comp_refl, comp_refl_refl,
    sub_sub_cancel]
  ring

theorem seventy_sub_pow_dvd_Num (k : ℕ) : (C 70 - X) ^ (2 * k + 1) ∣ Num k := by
  rcases X_pow_dvd_Num k with ⟨q, hq⟩
  refine ⟨q.comp (C 70 - X), ?_⟩
  have h := congrArg (fun p => p.comp (C 70 - X)) hq
  rw [Num_comp_refl, mul_comp, pow_comp, X_comp] at h
  exact h

/-- The monic denominator `d_k = (X (X − 70))^{2k+1}`. -/
def dmon (k : ℕ) : ℤ[X] := (X * (X - C 70)) ^ (2 * k + 1)

theorem dmon_monic (k : ℕ) : (dmon k).Monic := (monic_X.mul (monic_X_sub_C 70)).pow _

theorem dmon_natDegree (k : ℕ) : (dmon k).natDegree = 2 * (2 * k + 1) := by
  rw [dmon, (monic_X.mul (monic_X_sub_C (70 : ℤ))).natDegree_pow, monic_X.natDegree_mul
    (monic_X_sub_C 70), natDegree_X, natDegree_X_sub_C]
  ring

theorem neg_dmon (k : ℕ) : -dmon k = (X * (C 70 - X)) ^ (2 * k + 1) := by
  rw [dmon, show (X * (C 70 - X) : ℤ[X]) = -(X * (X - C 70)) by ring, Odd.neg_pow ⟨k, rfl⟩]

theorem isCoprime_X_seventy : IsCoprime (X : ℚ[X]) (70 - X) :=
  ⟨C (1 / 70), C (1 / 70), by
    have h : C (1 / 70 : ℚ) * (70 : ℚ[X]) = 1 := by
      rw [show (70 : ℚ[X]) = C 70 by rfl, ← C_mul]; norm_num
    linear_combination h⟩

theorem mul_pow_dvd_of_dvd {m : ℕ} {p : ℚ[X]}
    (h1 : X ^ m ∣ p) (h2 : (70 - X) ^ m ∣ p) : (X * (70 - X)) ^ m ∣ p := by
  rw [mul_pow]
  exact (isCoprime_X_seventy.pow (m := m) (n := m)).mul_dvd h1 h2

theorem dmon_dvd_Num (k : ℕ) : dmon k ∣ Num k := by
  have hQ : (dmon k).map (Int.castRingHom ℚ) ∣ (Num k).map (Int.castRingHom ℚ) := by
    have h1 := map_dvd (Polynomial.mapRingHom (Int.castRingHom ℚ)) (X_pow_dvd_Num k)
    have h2 := map_dvd (Polynomial.mapRingHom (Int.castRingHom ℚ)) (seventy_sub_pow_dvd_Num k)
    have hC70 : Polynomial.map (Int.castRingHom ℚ) (C 70) = 70 := by simp
    simp only [coe_mapRingHom, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sub, hC70]
      at h1 h2
    have h3 := mul_pow_dvd_of_dvd h1 h2
    have h4 : -(dmon k).map (Int.castRingHom ℚ) = (X * (70 - X)) ^ (2 * k + 1) := by
      have := congrArg (Polynomial.map (Int.castRingHom ℚ)) (neg_dmon k)
      simpa using this
    rw [← neg_dvd, h4]
    exact h3
  have hmonic := dmon_monic k
  rw [← modByMonic_eq_zero_iff_dvd hmonic]
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [Polynomial.map_modByMonic _ hmonic, Polynomial.map_zero,
    modByMonic_eq_zero_iff_dvd (hmonic.map _)]
  exact hQ

/-- `P̃_k = 70 · P_k`, the polynomial part. -/
def Pt (k : ℕ) : ℤ[X] := -(Num k /ₘ dmon k)

theorem Num_eq (k : ℕ) : Num k = (X * (C 70 - X)) ^ (2 * k + 1) * Pt k := by
  have h := modByMonic_add_div (Num k) (dmon k)
  rw [(modByMonic_eq_zero_iff_dvd (dmon_monic k)).mpr (dmon_dvd_Num k), zero_add] at h
  rw [Pt, ← neg_dmon, neg_mul_neg, h]

theorem N1_natDegree_le : N1.natDegree ≤ 6 := by
  unfold N1
  compute_degree!

theorem Num_natDegree_le (k : ℕ) : (Num k).natDegree ≤ 6 * k + 1 := by
  unfold Num
  refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
  · refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_pow_le).trans ?_
    have := N1_natDegree_le
    nlinarith
  · refine (natDegree_mul_le).trans ?_
    have h1 := Ut_natDegree_le k
    have h2 : ((C 70 - X : ℤ[X]) ^ (2 * k + 1)).natDegree ≤ 2 * k + 1 := by
      refine natDegree_pow_le.trans ?_
      have : (C 70 - X : ℤ[X]).natDegree ≤ 1 := by compute_degree!
      nlinarith
    omega
  · refine (natDegree_mul_le).trans ?_
    have h1 : ((Ut k).comp (C 70 - X)).natDegree ≤ 2 * k := by
      refine natDegree_comp_le.trans ?_
      have : (C 70 - X : ℤ[X]).natDegree ≤ 1 := by compute_degree!
      have := Ut_natDegree_le k
      nlinarith
    rw [natDegree_X_pow]
    omega

theorem Pt_natDegree_le (k : ℕ) : (Pt k).natDegree ≤ 2 * k - 1 := by
  rw [Pt, natDegree_neg, natDegree_divByMonic (Num k) (dmon_monic k), dmon_natDegree]
  have := Num_natDegree_le k
  omega

theorem Pt_coeff_eq_zero {k n : ℕ} (hn : 2 * k ≤ n) : (Pt k).coeff n = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hnum : (Num 0).natDegree < (dmon 0).natDegree := by
      rw [dmon_natDegree]
      have := Num_natDegree_le 0
      omega
    have hdiv : Num 0 /ₘ dmon 0 = 0 := divByMonic_eq_zero_iff (dmon_monic 0) |>.mpr
      (degree_lt_degree hnum)
    simp [Pt, hdiv]
  · apply coeff_eq_zero_of_natDegree_lt
    have := Pt_natDegree_le k
    omega

/-! ### Truncated weighted-ℓ¹ norm and coefficient bound on `Uhat k` -/

/-- Truncated weighted-ℓ¹ norm `∑_{i < N} |p_i| (1/32)^i` in `ℚ`. -/
def tnorm (N : ℕ) (p : ℤ[X]) : ℚ :=
  ∑ i ∈ range N, |(p.coeff i : ℚ)| * (1 / 32 : ℚ) ^ i

theorem tnorm_nonneg (N : ℕ) (p : ℤ[X]) : 0 ≤ tnorm N p :=
  sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (by positivity)

theorem tnorm_mono {M N : ℕ} (h : M ≤ N) (p : ℤ[X]) : tnorm M p ≤ tnorm N p :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => mul_nonneg (abs_nonneg _) (by positivity)

theorem coeff_le_tnorm {N n : ℕ} (hn : n < N) (p : ℤ[X]) :
    |(p.coeff n : ℚ)| * (1 / 32 : ℚ) ^ n ≤ tnorm N p := by
  rw [tnorm]
  exact single_le_sum (f := fun i => |(p.coeff i : ℚ)| * (1 / 32 : ℚ) ^ i)
    (fun _ _ => mul_nonneg (abs_nonneg _) (by positivity)) (mem_range.mpr hn)

theorem tnorm_add_le (N : ℕ) (p q : ℤ[X]) : tnorm N (p + q) ≤ tnorm N p + tnorm N q := by
  rw [tnorm, tnorm, tnorm, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [coeff_add, Int.cast_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)

theorem tnorm_sub_le (N : ℕ) (p q : ℤ[X]) : tnorm N (p - q) ≤ tnorm N p + tnorm N q := by
  rw [tnorm, tnorm, tnorm, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [coeff_sub, Int.cast_sub, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)

theorem tnorm_C_mul (N : ℕ) (a : ℤ) (p : ℤ[X]) :
    tnorm N (C a * p) = |(a : ℚ)| * tnorm N p := by
  simp only [tnorm, mul_sum, coeff_C_mul, Int.cast_mul, abs_mul, mul_assoc]

theorem tnorm_X_mul_le (N : ℕ) (p : ℤ[X]) :
    tnorm N (X * p) ≤ (1 / 32 : ℚ) * tnorm N p := by
  rcases N with _ | M
  · simp [tnorm]
  · rw [tnorm, sum_range_succ', coeff_X_mul_zero, Int.cast_zero, abs_zero, zero_mul, add_zero]
    have h1 : (∑ k ∈ range M, |((X * p).coeff (k + 1) : ℚ)| * (1 / 32 : ℚ) ^ (k + 1)) =
        (1 / 32 : ℚ) * tnorm M p := by
      rw [tnorm, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [coeff_X_mul, pow_succ]
      ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left (tnorm_mono (Nat.le_succ M) p) (by positivity)

theorem tnorm_linear_mul_le (N : ℕ) {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : ℤ[X]) :
    tnorm N ((C a - C b * X) * p) ≤ ((a : ℚ) + (b : ℚ) / 32) * tnorm N p := by
  have heq : (C a - C b * X) * p = C a * p - C b * (X * p) := by ring
  rw [heq]
  have h1 := tnorm_sub_le N (C a * p) (C b * (X * p))
  have ha' : (0 : ℚ) ≤ a := by positivity
  have hb' : (0 : ℚ) ≤ b := by positivity
  rw [tnorm_C_mul, tnorm_C_mul, abs_of_nonneg ha', abs_of_nonneg hb'] at h1
  have h2 := mul_le_mul_of_nonneg_left (tnorm_X_mul_le N p) hb'
  linarith

theorem tnorm_linear_chain {N : ℕ} {a b : ℤ} {M : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {q p : ℤ[X]} (hq : tnorm N q ≤ M * tnorm N p) :
    tnorm N ((C a - C b * X) * q) ≤ (((a : ℚ) + (b : ℚ) / 32) * M) * tnorm N p := by
  have h1 := tnorm_linear_mul_le N ha hb q
  have h2 : 0 ≤ (a : ℚ) + (b : ℚ) / 32 := by
    have : (0 : ℚ) ≤ a := by positivity
    have : (0 : ℚ) ≤ b := by positivity
    linarith
  calc tnorm N ((C a - C b * X) * q) ≤ ((a : ℚ) + (b : ℚ) / 32) * tnorm N q := h1
    _ ≤ ((a : ℚ) + (b : ℚ) / 32) * (M * tnorm N p) := mul_le_mul_of_nonneg_left hq h2
    _ = (((a : ℚ) + (b : ℚ) / 32) * M) * tnorm N p := by ring

theorem tnorm_B1_mul_le (N : ℕ) (p : ℤ[X]) : tnorm N (B1 * p) ≤ 14 * tnorm N p := by
  have heq : B1 * p =
      (C 1 - C 15 * X) * ((C 1 - C 14 * X) * ((C 1 - C 12 * X) *
        ((C 1 - C 12 * X) * ((C 2 - C 21 * X) * ((C 1 - C 10 * X) * p))))) := by
    unfold B1
    simp only [map_one, map_ofNat]
    ring
  rw [heq]
  have h0 : tnorm N p ≤ 1 * tnorm N p := by ring_nf; rfl
  have h1 := tnorm_linear_chain (a := 1) (b := 10) (by norm_num) (by norm_num) h0
  have h2 := tnorm_linear_chain (a := 2) (b := 21) (by norm_num) (by norm_num) h1
  have h3 := tnorm_linear_chain (a := 1) (b := 12) (by norm_num) (by norm_num) h2
  have h4 := tnorm_linear_chain (a := 1) (b := 12) (by norm_num) (by norm_num) h3
  have h5 := tnorm_linear_chain (a := 1) (b := 14) (by norm_num) (by norm_num) h4
  have h6 := tnorm_linear_chain (a := 1) (b := 15) (by norm_num) (by norm_num) h5
  refine h6.trans (mul_le_mul_of_nonneg_right (by norm_num) (tnorm_nonneg N p))

theorem tnorm_B1_pow_mul_le (N k : ℕ) (p : ℤ[X]) :
    tnorm N (B1 ^ k * p) ≤ 14 ^ k * tnorm N p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    calc tnorm N (B1 * (B1 ^ k * p)) ≤ 14 * tnorm N (B1 ^ k * p) := tnorm_B1_mul_le N _
      _ ≤ 14 * (14 ^ k * tnorm N p) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = 14 ^ (k + 1) * tnorm N p := by rw [pow_succ', mul_assoc]

def S_aux (m : ℕ) : ℤ[X] := ∑ j ∈ range m, (C 6 * X) ^ j

theorem S_aux_succ (m : ℕ) : S_aux (m + 1) = 1 + C 6 * X * S_aux m := by
  rw [S_aux, sum_range_succ', pow_zero, add_comm]
  congr 1
  rw [S_aux, mul_sum]
  refine sum_congr rfl fun j _ => by rw [pow_succ']

theorem tnorm_S_aux_mul_le (N m : ℕ) (p : ℤ[X]) :
    tnorm N (S_aux m * p) ≤ (16 / 13 : ℚ) * tnorm N p := by
  induction m with
  | zero =>
    simp only [S_aux, range_zero, sum_empty, zero_mul, tnorm, coeff_zero, Int.cast_zero,
      abs_zero, zero_mul, sum_const_zero]
    exact mul_nonneg (by norm_num) (tnorm_nonneg N p)
  | succ m ih =>
    have heq : S_aux (m + 1) * p = p + C 6 * (X * (S_aux m * p)) := by
      rw [S_aux_succ]; ring
    rw [heq]
    have h1 := tnorm_add_le N p (C 6 * (X * (S_aux m * p)))
    rw [tnorm_C_mul] at h1
    have h2 := tnorm_X_mul_le N (S_aux m * p)
    have h3 : |((6 : ℤ) : ℚ)| = 6 := by norm_num
    rw [h3] at h1
    linarith

theorem tnorm_S_pow_mul_le (N k m : ℕ) (p : ℤ[X]) :
    tnorm N (S k ^ m * p) ≤ (16 / 13 : ℚ) ^ m * tnorm N p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc]
    have hS : S k = S_aux (2 * k + 1) := rfl
    calc tnorm N (S k * (S k ^ m * p)) ≤ (16 / 13 : ℚ) * tnorm N (S k ^ m * p) := by
          rw [hS]; exact tnorm_S_aux_mul_le N (2 * k + 1) _
      _ ≤ (16 / 13 : ℚ) * ((16 / 13 : ℚ) ^ m * tnorm N p) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (16 / 13 : ℚ) ^ (m + 1) * tnorm N p := by rw [pow_succ', mul_assoc]

theorem tnorm_one_le (N : ℕ) : tnorm N 1 ≤ 1 := by
  rcases N with _ | M
  · simp [tnorm]
  · rw [tnorm, sum_range_succ', coeff_one_zero, Int.cast_one, abs_one, pow_zero, mul_one]
    have h0 : (∑ k ∈ range M, |((1 : ℤ[X]).coeff (k + 1) : ℚ)| * (1 / 32 : ℚ) ^ (k + 1)) = 0 := by
      refine sum_eq_zero fun i _ => ?_
      rw [ (show (1 : ℤ[X]).coeff (i + 1) = 0 by simp [coeff_one]), Int.cast_zero, abs_zero,
        zero_mul]
    linarith

theorem Uhat_coeff_two_mul_eq (k : ℕ) :
    (Uhat k).coeff (2 * k) = (B1 ^ k * S k ^ (2 * k + 1)).coeff (2 * k) := by
  set m := 2 * k + 1
  have hmod := modByMonic_add_div (B1 ^ k * S k ^ m) (X ^ m)
  have h1 := congrArg (fun p => p.coeff (2 * k)) hmod
  have hdvd : X ^ m ∣ X ^ m * ((B1 ^ k * S k ^ m) /ₘ X ^ m) := dvd_mul_right _ _
  have hzero : (X ^ m * ((B1 ^ k * S k ^ m) /ₘ X ^ m)).coeff (2 * k) = 0 :=
    (X_pow_dvd_iff.mp hdvd) (2 * k) (by omega)
  simp only [coeff_add, hzero, add_zero] at h1
  exact h1

theorem Uhat_top_coeff_abs_le (k : ℕ) :
    |(Uhat k).coeff (2 * k)| ≤ 2 * 21720 ^ k := by
  have hle : |((Uhat k).coeff (2 * k) : ℚ)| * (1 / 32 : ℚ) ^ (2 * k) ≤
      14 ^ k * (16 / 13 : ℚ) ^ (2 * k + 1) := by
    rw [Uhat_coeff_two_mul_eq]
    calc |((B1 ^ k * S k ^ (2 * k + 1)).coeff (2 * k) : ℚ)| * (1 / 32 : ℚ) ^ (2 * k)
        ≤ tnorm (2 * k + 1) (B1 ^ k * S k ^ (2 * k + 1)) :=
          coeff_le_tnorm (by omega) _
      _ = tnorm (2 * k + 1) (B1 ^ k * (S k ^ (2 * k + 1) * 1)) := by rw [mul_one]
      _ ≤ 14 ^ k * tnorm (2 * k + 1) (S k ^ (2 * k + 1) * 1) := tnorm_B1_pow_mul_le _ _ _
      _ ≤ 14 ^ k * ((16 / 13 : ℚ) ^ (2 * k + 1) * tnorm (2 * k + 1) 1) :=
          mul_le_mul_of_nonneg_left (tnorm_S_pow_mul_le _ _ _ _) (by positivity)
      _ ≤ 14 ^ k * ((16 / 13 : ℚ) ^ (2 * k + 1) * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (tnorm_one_le _) (by positivity)) (by positivity)
      _ = 14 ^ k * (16 / 13 : ℚ) ^ (2 * k + 1) := by ring
  have hmul : |((Uhat k).coeff (2 * k) : ℚ)| ≤
      (16 / 13 : ℚ) * (14 * 32 ^ 2 * (16 / 13 : ℚ) ^ 2) ^ k := by
    have h32 : (0 : ℚ) < 32 ^ (2 * k) := by positivity
    have h2 := mul_le_mul_of_nonneg_right hle h32.le
    have hcancel : (1 / 32 : ℚ) ^ (2 * k) * 32 ^ (2 * k) = 1 := by
      rw [← mul_pow]; norm_num
    rw [mul_assoc, hcancel, mul_one] at h2
    refine h2.trans (le_of_eq ?_)
    rw [pow_succ, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    ring
  have hbound : |((Uhat k).coeff (2 * k) : ℚ)| ≤ 2 * (21720 : ℚ) ^ k := by
    refine hmul.trans ?_
    have hbase : (14 * 32 ^ 2 * (16 / 13 : ℚ) ^ 2) ≤ 21720 := by norm_num
    have hpow : (14 * 32 ^ 2 * (16 / 13 : ℚ) ^ 2) ^ k ≤ (21720 : ℚ) ^ k :=
      pow_le_pow_left₀ (by positivity) hbase k
    have h16 : (16 / 13 : ℚ) ≤ 2 := by norm_num
    calc (16 / 13 : ℚ) * (14 * 32 ^ 2 * (16 / 13 : ℚ) ^ 2) ^ k
        ≤ 2 * (14 * 32 ^ 2 * (16 / 13 : ℚ) ^ 2) ^ k :=
          mul_le_mul_of_nonneg_right h16 (by positivity)
      _ ≤ 2 * (21720 : ℚ) ^ k := mul_le_mul_of_nonneg_left hpow (by positivity)
  exact_mod_cast hbound

end

end CollatzMCycles.Diophantine


-- Adapted from PadeIntegrals.lean
namespace CollatzMCycles.Diophantine

open Polynomial Finset intervalIntegral

noncomputable section

/-! ### Part 1: Real kernel and polynomial evaluation -/

def N1_real (x : ℝ) : ℝ := (x - 28) * (x - 30) * (x - 35) ^ 2 * (x - 40) * (x - 42)

def F (k : ℕ) (x : ℝ) : ℝ := N1_real x ^ k / (x * (70 - x)) ^ (2 * k + 1)

theorem Pt_eq_sum (k : ℕ) : Pt k = ∑ j ∈ range (2 * k), C ((Pt k).coeff j) * X ^ j := by
  ext n
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [mem_range] at h
    exact Pt_coeff_eq_zero (by omega)

theorem Ut_eq_sum (k : ℕ) : Ut k = ∑ j ∈ range (2 * k + 1), C ((Ut k).coeff j) * X ^ j := by
  ext n
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [mem_range] at h
    rw [Ut_coeff, ite_eq_right_iff.mpr fun hle => absurd hle (by omega)]

theorem eval_N1 (x : ℝ) : (N1.map (Int.castRingHom ℝ)).eval x = N1_real x := by
  simp [N1, N1_real]

theorem eval_Pt (k : ℕ) (x : ℝ) :
    ((Pt k).map (Int.castRingHom ℝ)).eval x =
      ∑ j ∈ range (2 * k), ((Pt k).coeff j : ℝ) * x ^ j := by
  conv_lhs => rw [Pt_eq_sum k]
  simp [Polynomial.map_sum, Polynomial.eval_finsetSum]

theorem eval_Ut (k : ℕ) (x : ℝ) :
    ((Ut k).map (Int.castRingHom ℝ)).eval x =
      ∑ j ∈ range (2 * k + 1), ((Ut k).coeff j : ℝ) * x ^ j := by
  conv_lhs => rw [Ut_eq_sum k]
  simp [Polynomial.map_sum, Polynomial.eval_finsetSum]

theorem eval_Ut_comp_refl (k : ℕ) (x : ℝ) :
    (((Ut k).comp (C 70 - X)).map (Int.castRingHom ℝ)).eval x =
      ∑ j ∈ range (2 * k + 1), ((Ut k).coeff j : ℝ) * (70 - x) ^ j := by
  rw [Polynomial.map_comp, Polynomial.eval_comp]
  have h70 : ((C 70 - X : ℤ[X]).map (Int.castRingHom ℝ)).eval x = 70 - x := by simp
  rw [h70, eval_Ut]

/-- Real evaluation of `Num_eq`:
`70 * N1_real x ^ k = (x*(70-x))^{2k+1} * Pt(x) + Ut(x)*(70-x)^{2k+1} + Ut(70-x)*x^{2k+1}`. -/
theorem seventy_mul_N1_pow_eq (k : ℕ) (x : ℝ) :
    70 * N1_real x ^ k =
      (x * (70 - x)) ^ (2 * k + 1) * (∑ j ∈ range (2 * k), ((Pt k).coeff j : ℝ) * x ^ j) +
      (∑ j ∈ range (2 * k + 1), ((Ut k).coeff j : ℝ) * x ^ j) * (70 - x) ^ (2 * k + 1) +
      (∑ j ∈ range (2 * k + 1), ((Ut k).coeff j : ℝ) * (70 - x) ^ j) * x ^ (2 * k + 1) := by
  have h := congrArg (fun p : ℤ[X] => (p.map (Int.castRingHom ℝ)).eval x) (Num_eq k)
  unfold Num at h
  have hC70 : ((C 70 : ℤ[X]).map (Int.castRingHom ℝ)).eval x = 70 := by simp
  have hcomp := eval_Ut_comp_refl k x
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, eval_N1, eval_Pt, eval_Ut, hC70, hcomp] at h
  linarith

/-! ### Part 2: Explicit antiderivative `Phi k` and FTC on `[35, C]` -/

def Phi (k : ℕ) (x : ℝ) : ℝ :=
  ((Uhat k).coeff (2 * k) : ℝ) * (Real.log x - Real.log (70 - x)) +
  (∑ j ∈ range (2 * k), ((Pt k).coeff j : ℝ) * (x ^ (j + 1) / (j + 1 : ℝ))) +
  (∑ j ∈ range (2 * k), (((Ut k).coeff j : ℝ) / (2 * k - j : ℕ)) *
    (((70 - x) ^ (2 * k - j))⁻¹ - (x ^ (2 * k - j))⁻¹))

def rho_scaled (k : ℕ) (C : ℝ) : ℝ :=
  (∑ j ∈ range (2 * k), ((Pt k).coeff j : ℝ) * ((C ^ (j + 1) - 35 ^ (j + 1)) / (j + 1 : ℝ))) +
  (∑ j ∈ range (2 * k), (((Ut k).coeff j : ℝ) / (2 * k - j : ℕ)) *
    (((70 - C) ^ (2 * k - j))⁻¹ - (C ^ (2 * k - j))⁻¹))

theorem Phi_sub_thirty_five (k : ℕ) (C : ℝ) :
    Phi k C - Phi k 35 =
      ((Uhat k).coeff (2 * k) : ℝ) * (Real.log C - Real.log (70 - C)) + rho_scaled k C := by
  unfold Phi rho_scaled
  have hlog : Real.log (35 : ℝ) - Real.log (70 - 35) = 0 := by norm_num
  have hpol : ∀ j ∈ range (2 * k),
      (((Ut k).coeff j : ℝ) / (2 * k - j : ℕ)) *
        (((70 - (35 : ℝ)) ^ (2 * k - j))⁻¹ - ((35 : ℝ) ^ (2 * k - j))⁻¹) = 0 := by
    intro j _
    norm_num
  rw [hlog, mul_zero, zero_add, sum_eq_zero hpol, add_zero]
  have hpt : (∑ j ∈ range (2 * k), ((Pt k).coeff j : ℝ) * (C ^ (j + 1) / (j + 1 : ℝ))) -
      (∑ j ∈ range (2 * k), ((Pt k).coeff j : ℝ) * ((35 : ℝ) ^ (j + 1) / (j + 1 : ℝ))) =
      ∑ j ∈ range (2 * k), ((Pt k).coeff j : ℝ) * ((C ^ (j + 1) - 35 ^ (j + 1)) / (j + 1 : ℝ)) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => by ring
  linarith

theorem hasDerivAt_inv_pow {x : ℝ} (hx : x ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    HasDerivAt (fun t : ℝ => (t ^ m)⁻¹) (-(m : ℝ) * (x ^ (m + 1))⁻¹) x := by
  have h1 := (hasDerivAt_pow m x).inv (pow_ne_zero m hx)
  refine h1.congr_deriv ?_
  have hxm : x ^ m = x ^ (m - 1) * x := by
    rw [← pow_succ, show m - 1 + 1 = m by omega]
  have hx1 : x ^ (m + 1) = x ^ (m - 1) * x ^ 2 := by
    rw [← pow_add, show m - 1 + 2 = m + 1 by omega]
  rw [hxm, hx1]
  have hy : x ^ (m - 1) ≠ 0 := pow_ne_zero (m - 1) hx
  generalize x ^ (m - 1) = y at hy ⊢
  field_simp [hx, hy]

theorem hasDerivAt_inv_seventy_sub_pow {x : ℝ} (hx : 70 - x ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    HasDerivAt (fun t : ℝ => ((70 - t) ^ m)⁻¹) ((m : ℝ) * ((70 - x) ^ (m + 1))⁻¹) x := by
  have hsub : HasDerivAt (fun t : ℝ => 70 - t) (-1) x := by
    have h := (hasDerivAt_const x (70 : ℝ)).sub (hasDerivAt_id x)
    exact h.congr_deriv (by ring)
  have h1 : HasDerivAt (fun t : ℝ => ((70 - t) ^ m)⁻¹)
      (-(↑m * (70 - x) ^ (m - 1) * -1) / ((70 - x) ^ m) ^ 2) x :=
    (hsub.pow m).inv (pow_ne_zero m hx)
  refine h1.congr_deriv ?_
  have hxm : (70 - x) ^ m = (70 - x) ^ (m - 1) * (70 - x) := by
    rw [← pow_succ, show m - 1 + 1 = m by omega]
  have hx1 : (70 - x) ^ (m + 1) = (70 - x) ^ (m - 1) * (70 - x) ^ 2 := by
    rw [← pow_add, show m - 1 + 2 = m + 1 by omega]
  rw [hxm, hx1]
  have hy : (70 - x) ^ (m - 1) ≠ 0 := pow_ne_zero (m - 1) hx
  generalize (70 - x) ^ (m - 1) = y at hy ⊢
  field_simp [hx, hy]

theorem hasDerivAt_Phi (k : ℕ) {x : ℝ} (hx0 : 0 < x) (hx70 : x < 70) :
    HasDerivAt (Phi k) (70 * F k x) x := by
  have hne0 : x ≠ 0 := hx0.ne'
  have hne70 : 70 - x ≠ 0 := by linarith
  have hlog1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hne0
  have hlog2 : HasDerivAt (fun t : ℝ => Real.log (70 - t)) (-(70 - x)⁻¹) x := by
    have hsub : HasDerivAt (fun t : ℝ => 70 - t) (-1) x := by
      have h := (hasDerivAt_const x (70 : ℝ)).sub (hasDerivAt_id x)
      exact h.congr_deriv (by ring)
    have h := hsub.log hne70
    refine h.congr_deriv (by ring)
  have hA : HasDerivAt
      (fun t : ℝ => ((Uhat k).coeff (2 * k) : ℝ) * (Real.log t - Real.log (70 - t)))
      (((Uhat k).coeff (2 * k) : ℝ) * (x⁻¹ + (70 - x)⁻¹)) x := by
    have h := (hlog1.sub hlog2).const_mul ((Uhat k).coeff (2 * k) : ℝ)
    refine h.congr_deriv (by ring)
  have hB : HasDerivAt
      (fun t : ℝ => ∑ j ∈ range (2 * k), ((Pt k).coeff j : ℝ) * (t ^ (j + 1) / (j + 1 : ℝ)))
      (∑ j ∈ range (2 * k), ((Pt k).coeff j : ℝ) * x ^ j) x := by
    have h := HasDerivAt.fun_sum fun j (_ : j ∈ range (2 * k)) =>
      ((hasDerivAt_pow (j + 1) x).div_const (j + 1 : ℝ)).const_mul ((Pt k).coeff j : ℝ)
    refine h.congr_deriv ?_
    refine sum_congr rfl fun j _ => ?_
    have hj : (j + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hj]
  have hC : HasDerivAt
      (fun t : ℝ => ∑ j ∈ range (2 * k), (((Ut k).coeff j : ℝ) / (2 * k - j : ℕ)) *
        (((70 - t) ^ (2 * k - j))⁻¹ - (t ^ (2 * k - j))⁻¹))
      (∑ j ∈ range (2 * k), ((Ut k).coeff j : ℝ) *
        (((70 - x) ^ (2 * k - j + 1))⁻¹ + (x ^ (2 * k - j + 1))⁻¹)) x := by
    have h := HasDerivAt.fun_sum fun j (hj : j ∈ range (2 * k)) => by
      have hm : 1 ≤ 2 * k - j := by rw [mem_range] at hj; omega
      exact ((hasDerivAt_inv_seventy_sub_pow hne70 (2 * k - j) hm).sub
        (hasDerivAt_inv_pow hne0 (2 * k - j) hm)).const_mul (((Ut k).coeff j : ℝ) / (2 * k - j : ℕ))
    refine h.congr_deriv ?_
    refine sum_congr rfl fun j hj => ?_
    have hm : (2 * k - j : ℕ) ≠ 0 := by rw [mem_range] at hj; omega
    have hmR : ((2 * k - j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    field_simp [hmR]
    ring
  have hsum : HasDerivAt (Phi k)
      (((Uhat k).coeff (2 * k) : ℝ) * (x⁻¹ + (70 - x)⁻¹) +
        (∑ j ∈ range (2 * k), ((Pt k).coeff j : ℝ) * x ^ j) +
        (∑ j ∈ range (2 * k), ((Ut k).coeff j : ℝ) *
          (((70 - x) ^ (2 * k - j + 1))⁻¹ + (x ^ (2 * k - j + 1))⁻¹))) x :=
    (hA.add hB).add hC
  refine hsum.congr_deriv ?_
  have hprod_ne : (x * (70 - x)) ^ (2 * k + 1) ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero hne0 hne70)
  apply mul_right_cancel₀ hprod_ne
  unfold F
  rw [mul_assoc, div_mul_cancel₀ _ hprod_ne, seventy_mul_N1_pow_eq]
  have hUt_top : ((Ut k).coeff (2 * k) : ℝ) = ((Uhat k).coeff (2 * k) : ℝ) := by
    rw [Ut_coeff_of_le (le_rfl), Nat.sub_self, pow_zero, one_mul]
  rw [sum_range_succ (n := 2 * k), sum_range_succ (n := 2 * k), hUt_top]
  have hterm1 : (∑ j ∈ range (2 * k), ((Ut k).coeff j : ℝ) *
      (((70 - x) ^ (2 * k - j + 1))⁻¹ + (x ^ (2 * k - j + 1))⁻¹)) * (x * (70 - x)) ^ (2 * k + 1) =
      (∑ j ∈ range (2 * k), ((Ut k).coeff j : ℝ) * x ^ j) * (70 - x) ^ (2 * k + 1) +
      (∑ j ∈ range (2 * k), ((Ut k).coeff j : ℝ) * (70 - x) ^ j) * x ^ (2 * k + 1) := by
    rw [sum_mul, sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    have hj_eq : j + (2 * k - j + 1) = 2 * k + 1 := by omega
    have hx_split : x ^ (2 * k + 1) = x ^ j * x ^ (2 * k - j + 1) := by rw [← pow_add, hj_eq]
    have h70_split : (70 - x) ^ (2 * k + 1) = (70 - x) ^ j * (70 - x) ^ (2 * k - j + 1) := by
      rw [← pow_add, hj_eq]
    rw [mul_pow]
    have h1 : (x ^ (2 * k - j + 1))⁻¹ * (x ^ (2 * k + 1) * (70 - x) ^ (2 * k + 1)) =
        x ^ j * (70 - x) ^ (2 * k + 1) := by
      rw [hx_split]
      have ha : x ^ (2 * k - j + 1) ≠ 0 := pow_ne_zero _ hne0
      generalize x ^ (2 * k - j + 1) = a at ha ⊢
      field_simp [ha]
    have h2 : ((70 - x) ^ (2 * k - j + 1))⁻¹ * (x ^ (2 * k + 1) * (70 - x) ^ (2 * k + 1)) =
        (70 - x) ^ j * x ^ (2 * k + 1) := by
      rw [h70_split]
      have ha : (70 - x) ^ (2 * k - j + 1) ≠ 0 := pow_ne_zero _ hne70
      generalize (70 - x) ^ (2 * k - j + 1) = a at ha ⊢
      field_simp [ha]
    linear_combination ((Ut k).coeff j : ℝ) * h1 + ((Ut k).coeff j : ℝ) * h2
  have htop : (((Uhat k).coeff (2 * k) : ℝ) * (x⁻¹ + (70 - x)⁻¹)) * (x * (70 - x)) ^ (2 * k + 1) =
      ((Uhat k).coeff (2 * k) : ℝ) * x ^ (2 * k) * (70 - x) ^ (2 * k + 1) +
      ((Uhat k).coeff (2 * k) : ℝ) * (70 - x) ^ (2 * k) * x ^ (2 * k + 1) := by
    rw [mul_pow]
    have hx1 : x⁻¹ * (x ^ (2 * k + 1) * (70 - x) ^ (2 * k + 1)) =
        x ^ (2 * k) * (70 - x) ^ (2 * k + 1) := by
      rw [pow_succ' x (2 * k), mul_assoc, inv_mul_cancel_left₀ hne0]
    have h701 : (70 - x)⁻¹ * (x ^ (2 * k + 1) * (70 - x) ^ (2 * k + 1)) =
        (70 - x) ^ (2 * k) * x ^ (2 * k + 1) := by
      rw [pow_succ' (70 - x) (2 * k), mul_left_comm (x ^ (2 * k + 1)), ← mul_assoc,
        inv_mul_cancel₀ hne70, one_mul, mul_comm]
    linear_combination ((Uhat k).coeff (2 * k) : ℝ) * hx1 + ((Uhat k).coeff (2 * k) : ℝ) * h701
  rw [add_mul, add_mul, htop, hterm1]
  ring

theorem continuousOn_F (k : ℕ) {a b : ℝ} (ha : 0 < a) (hb : b < 70) (hab : a ≤ b) :
    ContinuousOn (F k) (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab]
  unfold F N1_real
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  intro x hx
  rcases hx with ⟨hxa, hxb⟩
  exact pow_ne_zero _ (mul_ne_zero (by linarith) (by linarith))

theorem integral_seventy_mul_F (k : ℕ) {C : ℝ} (hC1 : 35 ≤ C) (hC2 : C ≤ 42) :
    ∫ x in (35 : ℝ)..C, 70 * F k x =
      ((Uhat k).coeff (2 * k) : ℝ) * Real.log (C / (70 - C)) + rho_scaled k C := by
  have hderiv : ∀ x ∈ Set.uIcc (35 : ℝ) C, HasDerivAt (Phi k) (70 * F k x) x := by
    intro x hx
    rw [Set.uIcc_of_le hC1] at hx
    exact hasDerivAt_Phi k (by linarith [hx.1]) (by linarith [hx.2])
  have hint : IntervalIntegrable (fun x => 70 * F k x) MeasureTheory.volume 35 C :=
    ((continuousOn_const.mul (continuousOn_F k (by norm_num) (by linarith) hC1))).intervalIntegrable
  rw [integral_eq_sub_of_hasDerivAt hderiv hint, Phi_sub_thirty_five,
    Real.log_div (by linarith) (by linarith)]

/-! ### Part 3: Denominator clearing for `C = 40` and `C = 42` -/

def D_quot (k m : ℕ) : ℕ := D (2 * k) / m

theorem D_quot_cast_eq {k m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 2 * k) :
    (D_quot k m : ℝ) = (D (2 * k) : ℝ) / (m : ℝ) := by
  unfold D_quot
  exact Nat.cast_div (dvd_D hm1 hm2) (Nat.cast_ne_zero.mpr (by omega))

def P1_int (k : ℕ) : ℤ :=
  -(∑ j ∈ range (2 * k), 4 ^ k * (Pt k).coeff j * (D_quot k (j + 1) : ℤ) *
      (40 ^ (j + 1) - 35 ^ (j + 1)) +
    ∑ j ∈ range (2 * k), (Uhat k).coeff j * (D_quot k (2 * k - j) : ℤ) *
      (4 ^ k * 14 ^ (2 * k - j) - 2 ^ j * 21 ^ (2 * k - j)))

def P2_int (k : ℕ) : ℤ :=
  -(∑ j ∈ range (2 * k), 4 ^ k * (Pt k).coeff j * (D_quot k (j + 1) : ℤ) *
      (42 ^ (j + 1) - 35 ^ (j + 1)) +
    ∑ j ∈ range (2 * k), (Uhat k).coeff j * (D_quot k (2 * k - j) : ℤ) *
      4 ^ k * (15 ^ (2 * k - j) - 10 ^ (2 * k - j)))

theorem P1_int_eq (k : ℕ) :
    -(P1_int k : ℝ) = 4 ^ k * (D (2 * k) : ℝ) * rho_scaled k 40 := by
  unfold P1_int rho_scaled
  push_cast
  rw [neg_neg, mul_add]
  congr 1
  · rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [D_quot_cast_eq (by omega) (by omega)]
    push_cast
    ring
  · rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [D_quot_cast_eq (by omega) (by omega), Ut_coeff_of_le (by omega)]
    push_cast
    set m := 2 * k - j
    have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ j * (2 : ℝ) ^ m := by
      have : 2 * k = j + m := by omega
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, this, pow_add]
    rw [show (70 - 40 : ℝ) = 30 by norm_num, ← inv_pow, ← inv_pow,
      show (14 : ℝ) = 420 * 30⁻¹ by norm_num, show (21 : ℝ) = 2 * (420 * 40⁻¹) by norm_num,
      mul_pow, mul_pow, mul_pow, h4]
    ring

theorem P2_int_eq (k : ℕ) :
    -(P2_int k : ℝ) = 4 ^ k * (D (2 * k) : ℝ) * rho_scaled k 42 := by
  unfold P2_int rho_scaled
  push_cast
  rw [neg_neg, mul_add]
  congr 1
  · rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [D_quot_cast_eq (by omega) (by omega)]
    push_cast
    ring
  · rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [D_quot_cast_eq (by omega) (by omega), Ut_coeff_of_le (by omega)]
    push_cast
    set m := 2 * k - j
    rw [show (70 - 42 : ℝ) = 28 by norm_num, ← inv_pow, ← inv_pow,
      show (15 : ℝ) = 420 * 28⁻¹ by norm_num, show (10 : ℝ) = 420 * 42⁻¹ by norm_num,
      mul_pow, mul_pow]
    ring

/-! ### Part 4: Pointwise and integral bounds on `J1 k` and `J2 k` -/

def J1 (k : ℕ) : ℝ := ∫ x in (35 : ℝ)..40, F k x
def J2 (k : ℕ) : ℝ := ∫ x in (35 : ℝ)..42, F k x

theorem N1_real_eq_y (x : ℝ) :
    N1_real x = (x - 35) ^ 2 * ((x - 35) ^ 2 - 25) * ((x - 35) ^ 2 - 49) := by
  unfold N1_real; ring

theorem denom_eq_y (x : ℝ) : x * (70 - x) = 1225 - (x - 35) ^ 2 := by ring

theorem N1_real_nonneg {x : ℝ} (hx1 : 35 ≤ x) (hx2 : x ≤ 40) : 0 ≤ N1_real x := by
  rw [N1_real_eq_y]
  set y := (x - 35) ^ 2
  have hy0 : 0 ≤ y := sq_nonneg _
  have hy25 : y ≤ 25 := by nlinarith
  have : (y - 25) * (y - 49) = (25 - y) * (49 - y) := by ring
  rw [mul_assoc, this]
  exact mul_nonneg hy0 (mul_nonneg (by linarith) (by linarith))

theorem N1_real_upper_35_40 {x : ℝ} (hx1 : 35 ≤ x) (hx2 : x ≤ 40) :
    N1_real x ≤ (1 / 200 : ℝ) * (x * (70 - x)) ^ 2 := by
  rw [N1_real_eq_y, denom_eq_y]
  set y := (x - 35) ^ 2
  have hy0 : 0 ≤ y := sq_nonneg _
  have hy25 : y ≤ 25 := by nlinarith
  have h1 : 0 ≤ (10529 - 200 * y) * (3 * y - 32) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have h2 : 0 ≤ (y - 8) ^ 2 := sq_nonneg _
  have hid : 9 * ((1225 - y) ^ 2 - 200 * (y * (y - 25) * (y - 49))) =
      (10529 - 200 * y) * (3 * y - 32) ^ 2 + 48 * (y - 8) ^ 2 + 86 * y + 2720857 := by ring
  linarith

theorem N1_real_lower_37_39 {x : ℝ} (hx1 : 37 ≤ x) (hx2 : x ≤ 39) :
    (1 / 500 : ℝ) * (x * (70 - x)) ^ 2 ≤ N1_real x := by
  rw [N1_real_eq_y, denom_eq_y]
  set y := (x - 35) ^ 2
  have hy4 : 4 ≤ y := by nlinarith
  have hy16 : y ≤ 16 := by nlinarith
  have h1 : 0 ≤ (27001 - 500 * y) * (y - 4) * (16 - y) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hid : 500 * (y * (y - 25) * (y - 49)) - (1225 - y) ^ 2 =
      (27001 - 500 * y) * (y - 4) * (16 - y) + 42930 * y + 227439 := by ring
  linarith

theorem N1_real_nonpos_40_42 {x : ℝ} (hx1 : 40 ≤ x) (hx2 : x ≤ 42) : N1_real x ≤ 0 := by
  rw [N1_real_eq_y]
  set y := (x - 35) ^ 2
  have hy25 : 25 ≤ y := by nlinarith
  have hy49 : y ≤ 49 := by nlinarith
  have : y * (y - 25) * (y - 49) = -(y * (y - 25) * (49 - y)) := by ring
  rw [this, neg_nonpos]
  exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

theorem neg_N1_real_upper_40_42 {x : ℝ} (_hx1 : 40 ≤ x) (_hx2 : x ≤ 42) :
    -N1_real x ≤ (1 / 200 : ℝ) * (x * (70 - x)) ^ 2 := by
  rw [N1_real_eq_y, denom_eq_y]
  set y := (x - 35) ^ 2
  have hy0 : 0 ≤ y := sq_nonneg _
  have h1 : 0 ≤ (200 * y + 801) * (y - 39) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have hid : (1225 - y) ^ 2 - 200 * (-(y * (y - 25) * (y - 49))) =
      (200 * y + 801) * (y - 39) ^ 2 + 828 * y + 282304 := by ring
  linarith

theorem F_nonneg_35_40 (k : ℕ) {x : ℝ} (hx1 : 35 ≤ x) (hx2 : x ≤ 40) : 0 ≤ F k x := by
  unfold F
  have h1 := N1_real_nonneg hx1 hx2
  have h2 : 0 < x * (70 - x) := mul_pos (by linarith) (by linarith)
  positivity

theorem F_upper_35_40 (k : ℕ) {x : ℝ} (hx1 : 35 ≤ x) (hx2 : x ≤ 40) :
    F k x ≤ (1 / 1200 : ℝ) * (1 / 200 : ℝ) ^ k := by
  unfold F
  have hd : 1200 ≤ x * (70 - x) := by
    rw [denom_eq_y]
    have : (x - 35) ^ 2 ≤ 25 := by nlinarith
    linarith
  have hd_pos : 0 < x * (70 - x) := by linarith
  have hnum : N1_real x ^ k ≤ (1 / 200 : ℝ) ^ k * (x * (70 - x)) ^ (2 * k) := by
    calc N1_real x ^ k ≤ ((1 / 200 : ℝ) * (x * (70 - x)) ^ 2) ^ k :=
          pow_le_pow_left₀ (N1_real_nonneg hx1 hx2) (N1_real_upper_35_40 hx1 hx2) k
      _ = (1 / 200 : ℝ) ^ k * (x * (70 - x)) ^ (2 * k) := by
          rw [mul_pow (1 / 200 : ℝ), ← pow_mul]
  rw [pow_succ (x * (70 - x)) (2 * k), ← div_div]
  have hdiv : N1_real x ^ k / (x * (70 - x)) ^ (2 * k) ≤ (1 / 200 : ℝ) ^ k :=
    (div_le_iff₀ (by positivity)).mpr hnum
  calc N1_real x ^ k / (x * (70 - x)) ^ (2 * k) / (x * (70 - x))
      ≤ (1 / 200 : ℝ) ^ k / (x * (70 - x)) := div_le_div_of_nonneg_right hdiv hd_pos.le
    _ ≤ (1 / 200 : ℝ) ^ k / 1200 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hd
    _ = (1 / 1200 : ℝ) * (1 / 200 : ℝ) ^ k := by ring

theorem F_lower_37_39 (k : ℕ) {x : ℝ} (hx1 : 37 ≤ x) (hx2 : x ≤ 39) :
    (1 / 1225 : ℝ) * (1 / 500 : ℝ) ^ k ≤ F k x := by
  unfold F
  have hd_le : x * (70 - x) ≤ 1225 := by
    rw [denom_eq_y]
    have : 0 ≤ (x - 35) ^ 2 := sq_nonneg _
    linarith
  have hd_pos : 0 < x * (70 - x) := mul_pos (by linarith) (by linarith)
  have hnum : (1 / 500 : ℝ) ^ k * (x * (70 - x)) ^ (2 * k) ≤ N1_real x ^ k := by
    calc (1 / 500 : ℝ) ^ k * (x * (70 - x)) ^ (2 * k)
        = ((1 / 500 : ℝ) * (x * (70 - x)) ^ 2) ^ k := by
          rw [mul_pow (1 / 500 : ℝ), ← pow_mul]
      _ ≤ N1_real x ^ k := pow_le_pow_left₀ (by positivity) (N1_real_lower_37_39 hx1 hx2) k
  rw [pow_succ (x * (70 - x)) (2 * k), ← div_div]
  have hdiv : (1 / 500 : ℝ) ^ k ≤ N1_real x ^ k / (x * (70 - x)) ^ (2 * k) :=
    (le_div_iff₀ (by positivity)).mpr hnum
  calc (1 / 1225 : ℝ) * (1 / 500 : ℝ) ^ k
      = (1 / 500 : ℝ) ^ k / 1225 := by ring
    _ ≤ (1 / 500 : ℝ) ^ k / (x * (70 - x)) :=
        div_le_div_of_nonneg_left (by positivity) hd_pos hd_le
    _ ≤ N1_real x ^ k / (x * (70 - x)) ^ (2 * k) / (x * (70 - x)) :=
        div_le_div_of_nonneg_right hdiv hd_pos.le

theorem F_nonpos_40_42 {k : ℕ} (hk : Odd k) {x : ℝ} (hx1 : 40 ≤ x) (hx2 : x ≤ 42) :
    F k x ≤ 0 := by
  unfold F
  have h1 : N1_real x ^ k ≤ 0 := Odd.pow_nonpos hk (N1_real_nonpos_40_42 hx1 hx2)
  have h2 : 0 < (x * (70 - x)) ^ (2 * k + 1) := by
    have : 0 < x * (70 - x) := mul_pos (by linarith) (by linarith)
    positivity
  exact div_nonpos_of_nonpos_of_nonneg h1 h2.le

theorem neg_F_upper_40_42 {k : ℕ} (hk : Odd k) {x : ℝ} (hx1 : 40 ≤ x) (hx2 : x ≤ 42) :
    -F k x ≤ (1 / 1176 : ℝ) * (1 / 200 : ℝ) ^ k := by
  unfold F
  rw [← neg_div, ← hk.neg_pow]
  have hd : 1176 ≤ x * (70 - x) := by
    rw [denom_eq_y]
    have : (x - 35) ^ 2 ≤ 49 := by nlinarith
    linarith
  have hd_pos : 0 < x * (70 - x) := by linarith
  have hneg_nonneg : 0 ≤ -N1_real x := neg_nonneg.mpr (N1_real_nonpos_40_42 hx1 hx2)
  have hnum : (-N1_real x) ^ k ≤ (1 / 200 : ℝ) ^ k * (x * (70 - x)) ^ (2 * k) := by
    calc (-N1_real x) ^ k ≤ ((1 / 200 : ℝ) * (x * (70 - x)) ^ 2) ^ k :=
          pow_le_pow_left₀ hneg_nonneg (neg_N1_real_upper_40_42 hx1 hx2) k
      _ = (1 / 200 : ℝ) ^ k * (x * (70 - x)) ^ (2 * k) := by
          rw [mul_pow (1 / 200 : ℝ), ← pow_mul]
  rw [pow_succ (x * (70 - x)) (2 * k), ← div_div]
  have hdiv : (-N1_real x) ^ k / (x * (70 - x)) ^ (2 * k) ≤ (1 / 200 : ℝ) ^ k :=
    (div_le_iff₀ (by positivity)).mpr hnum
  calc (-N1_real x) ^ k / (x * (70 - x)) ^ (2 * k) / (x * (70 - x))
      ≤ (1 / 200 : ℝ) ^ k / (x * (70 - x)) := div_le_div_of_nonneg_right hdiv hd_pos.le
    _ ≤ (1 / 200 : ℝ) ^ k / 1176 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hd
    _ = (1 / 1176 : ℝ) * (1 / 200 : ℝ) ^ k := by ring

theorem J1_upper (k : ℕ) : J1 k ≤ (1 / 240 : ℝ) * (1 / 200 : ℝ) ^ k := by
  unfold J1
  have hint : IntervalIntegrable (F k) MeasureTheory.volume 35 40 :=
    (continuousOn_F k (a := 35) (b := 40) (by norm_num) (by norm_num)
      (by norm_num)).intervalIntegrable
  have hle := integral_mono_on (a := 35) (b := 40) (by norm_num) hint intervalIntegrable_const
    fun x hx => F_upper_35_40 k hx.1 hx.2
  rw [integral_const, smul_eq_mul] at hle
  linarith

theorem J1_lower (k : ℕ) : (2 / 1225 : ℝ) * (1 / 500 : ℝ) ^ k ≤ J1 k := by
  unfold J1
  have hcont := continuousOn_F k (a := 35) (b := 40) (by norm_num) (by norm_num) (by norm_num)
  rw [Set.uIcc_of_le (by norm_num)] at hcont
  have hint1 : IntervalIntegrable (F k) MeasureTheory.volume 35 37 :=
    (hcont.mono (Set.uIcc_subset_Icc (by norm_num) (by norm_num))).intervalIntegrable
  have hint2 : IntervalIntegrable (F k) MeasureTheory.volume 37 39 :=
    (hcont.mono (Set.uIcc_subset_Icc (by norm_num) (by norm_num))).intervalIntegrable
  have hint3 : IntervalIntegrable (F k) MeasureTheory.volume 39 40 :=
    (hcont.mono (Set.uIcc_subset_Icc (by norm_num) (by norm_num))).intervalIntegrable
  have hsplit1 := integral_add_adjacent_intervals hint1 (hint2.trans hint3)
  have hsplit2 := integral_add_adjacent_intervals hint2 hint3
  have hpos1 : 0 ≤ ∫ x in (35 : ℝ)..37, F k x :=
    integral_nonneg (by norm_num) fun x hx => F_nonneg_35_40 k hx.1 (by linarith [hx.2])
  have hpos3 : 0 ≤ ∫ x in (39 : ℝ)..40, F k x :=
    integral_nonneg (by norm_num) fun x hx => F_nonneg_35_40 k (by linarith [hx.1]) hx.2
  have hmid := integral_mono_on (a := 37) (b := 39) (by norm_num) intervalIntegrable_const hint2
    fun x hx => F_lower_37_39 k hx.1 hx.2
  rw [integral_const, smul_eq_mul] at hmid
  linarith

theorem J1_pos (k : ℕ) : 0 < J1 k :=
  lt_of_lt_of_le (by positivity) (J1_lower k)

theorem J1_sub_J2_bounds {k : ℕ} (hk : Odd k) :
    0 ≤ J1 k - J2 k ∧ J1 k - J2 k ≤ (1 / 588 : ℝ) * (1 / 200 : ℝ) ^ k := by
  unfold J1 J2
  have hcont := continuousOn_F k (a := 35) (b := 42) (by norm_num) (by norm_num) (by norm_num)
  rw [Set.uIcc_of_le (by norm_num)] at hcont
  have hint1 : IntervalIntegrable (F k) MeasureTheory.volume 35 40 :=
    (hcont.mono (Set.uIcc_subset_Icc (by norm_num) (by norm_num))).intervalIntegrable
  have hint2 : IntervalIntegrable (F k) MeasureTheory.volume 40 42 :=
    (hcont.mono (Set.uIcc_subset_Icc (by norm_num) (by norm_num))).intervalIntegrable
  have hsplit := integral_add_adjacent_intervals hint1 hint2
  have hsub : (∫ x in (35 : ℝ)..40, F k x) - (∫ x in (35 : ℝ)..42, F k x) =
      ∫ x in (40 : ℝ)..42, -F k x := by
    rw [integral_neg]
    linarith
  rw [hsub]
  refine ⟨?_, ?_⟩
  · exact integral_nonneg (by norm_num) fun x hx => neg_nonneg.mpr (F_nonpos_40_42 hk hx.1 hx.2)
  · have hint2_neg : IntervalIntegrable (fun x => -F k x) MeasureTheory.volume 40 42 := hint2.neg
    have hle := integral_mono_on (a := 40) (b := 42) (by norm_num)
      hint2_neg intervalIntegrable_const fun x hx => neg_F_upper_40_42 hk hx.1 hx.2
    rw [integral_const, smul_eq_mul] at hle
    linarith

end

end CollatzMCycles.Diophantine


-- Adapted from Measure.lean
namespace CollatzMCycles.Diophantine

noncomputable section

def l1 : ℝ := Real.log (4 / 3)
def l2 : ℝ := Real.log (3 / 2)

theorem lambda_eq (K L : ℕ) :
    ((K : ℝ) + L) * Real.log 2 - K * Real.log 3 =
      (L : ℝ) * l1 - ((K : ℝ) - L) * l2 := by
  unfold l1 l2
  have h43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have h32 : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  rw [h43, h32]
  ring

theorem one_sub_inv_le_log {x : ℝ} (hx : 0 < x) : 1 - x⁻¹ ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  linarith

theorem l1_ge : (1 / 4 : ℝ) ≤ l1 := by
  unfold l1
  have := one_sub_inv_le_log (x := 4 / 3) (by norm_num)
  linarith

theorem l2_le : l2 ≤ 1 / 2 := by
  unfold l2
  have := Real.log_le_sub_one_of_pos (x := 3 / 2) (by norm_num)
  linarith

theorem l2_nonneg : 0 ≤ l2 := by
  unfold l2
  exact Real.log_nonneg (by norm_num)

theorem l2_sub_l1_ge : (1 / 9 : ℝ) ≤ l2 - l1 := by
  unfold l1 l2
  have h : Real.log (3 / 2 : ℝ) - Real.log (4 / 3) = Real.log (9 / 8) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have h1 := one_sub_inv_le_log (x := 9 / 8) (by norm_num)
  linarith

theorem L_pos_and_lt_K {K L : ℕ}
    (h0 : 0 < ((K : ℝ) + L) * Real.log 2 - K * Real.log 3)
    (h1 : ((K : ℝ) + L) * Real.log 2 - K * Real.log 3 < (K : ℝ) / 4) :
    1 ≤ L ∧ L < K := by
  rw [lambda_eq] at h0 h1
  have hl1 := l1_ge
  have hl2 := l2_nonneg
  refine ⟨?_, ?_⟩
  · by_contra hL
    have hL0 : L = 0 := by omega
    subst hL0
    simp only [Nat.cast_zero, zero_mul, sub_zero, zero_sub] at h0
    have : 0 ≤ (K : ℝ) * l2 := mul_nonneg (Nat.cast_nonneg K) hl2
    linarith
  · by_contra hKL
    have hKL' : (K : ℝ) ≤ L := by exact_mod_cast (by omega : K ≤ L)
    have hsub : ((K : ℝ) - L) * l2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hl2
    have hL_ge : (K : ℝ) / 4 ≤ (L : ℝ) * l1 := by
      calc (K : ℝ) / 4 ≤ (L : ℝ) * (1 / 4) := by linarith
        _ ≤ (L : ℝ) * l1 := mul_le_mul_of_nonneg_left hl1 (Nat.cast_nonneg L)
    linarith

/-- The elementary Bad-Case / Good-Case Diophantine lower bound. -/
theorem bad_case_bound {K L : ℕ} (hL1 : 1 ≤ L) (hLK : L < K)
    {r P1 P2 : ℤ} {J1_val J2_val D_val : ℝ}
    (hD : 0 < D_val) (hJ1 : 0 < J1_val) (hJ2 : J2_val ≤ J1_val)
    (he1 : (r : ℝ) * l1 - P1 = D_val * J1_val)
    (he2 : (r : ℝ) * l2 - P2 = D_val * J2_val)
    (hLam : 0 < (L : ℝ) * l1 - ((K : ℝ) - L) * l2)
    (hsmall : (K : ℝ) * (|((r : ℝ) * l1 - P1)| + |((r : ℝ) * l2 - P2)|) ≤ 1 / 2) :
    (2 / 9 : ℝ) * D_val * J1_val / (|(r : ℝ)| + 1) ≤
      (L : ℝ) * l1 - ((K : ℝ) - L) * l2 := by
  set Lam := (L : ℝ) * l1 - ((K : ℝ) - L) * l2
  set eps1 := (r : ℝ) * l1 - P1
  set eps2 := (r : ℝ) * l2 - P2
  rw [div_le_iff₀ (by positivity)]
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have hL_ge : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hKL_nonneg : 0 ≤ (K : ℝ) - L := by
    have : (L : ℝ) ≤ K := by exact_mod_cast hLK.le
    linarith
  have heps_nonneg : 0 ≤ |eps1| + |eps2| := by positivity
  have heps_sum : |eps1| + |eps2| ≤ 1 / 2 := by nlinarith
  have heps1 : |eps1| ≤ 1 / 2 := by linarith [abs_nonneg eps2]
  have heps2 : |eps2| ≤ 1 / 2 := by linarith [abs_nonneg eps1]
  have hcomb : |(L : ℝ) * eps1 - ((K : ℝ) - L) * eps2| ≤ 1 / 2 := by
    have htri : |(L : ℝ) * eps1 - ((K : ℝ) - L) * eps2| ≤
        (L : ℝ) * |eps1| + ((K : ℝ) - L) * |eps2| := by
      calc |(L : ℝ) * eps1 - ((K : ℝ) - L) * eps2|
          ≤ |(L : ℝ) * eps1| + |((K : ℝ) - L) * eps2| := abs_sub _ _
        _ = (L : ℝ) * |eps1| + ((K : ℝ) - L) * |eps2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hKL_nonneg]
    have hleK : (L : ℝ) * |eps1| + ((K : ℝ) - L) * |eps2| ≤ (K : ℝ) * (|eps1| + |eps2|) := by
      have hid : (K : ℝ) * (|eps1| + |eps2|) - ((L : ℝ) * |eps1| + ((K : ℝ) - L) * |eps2|) =
          ((K : ℝ) - L) * |eps1| + (L : ℝ) * |eps2| := by ring
      have hpos : 0 ≤ ((K : ℝ) - L) * |eps1| + (L : ℝ) * |eps2| := by positivity
      linarith
    linarith
  set N : ℤ := (L : ℤ) * P1 - ((K : ℤ) - L) * P2
  rcases eq_or_ne N 0 with hN | hN
  · have hN_real : (L : ℝ) * (P1 : ℝ) - ((K : ℝ) - L) * (P2 : ℝ) = 0 := by
      have := congrArg (Int.cast : ℤ → ℝ) hN
      simpa [N] using this
    have hid : (P2 : ℝ) * Lam =
        (L : ℝ) * (l2 * eps1 - l1 * eps2) + l2 * ((L : ℝ) * (P1 : ℝ) - ((K : ℝ) - L) * (P2 : ℝ)) := by
      unfold Lam eps1 eps2
      ring
    rw [hN_real, mul_zero, add_zero] at hid
    have hW : (1 / 9 : ℝ) * D_val * J1_val ≤ l2 * eps1 - l1 * eps2 := by
      rw [he1, he2]
      have hl1 := l1_ge
      have hl21 := l2_sub_l1_ge
      have h1 : l1 * J2_val ≤ l1 * J1_val := mul_le_mul_of_nonneg_left hJ2 (by linarith)
      have h2 : (1 / 9 : ℝ) * J1_val ≤ (l2 - l1) * J1_val :=
        mul_le_mul_of_nonneg_right hl21 hJ1.le
      nlinarith
    have hW_pos : 0 < (1 / 9 : ℝ) * D_val * J1_val := by positivity
    have hP2Lam : (1 / 9 : ℝ) * D_val * J1_val ≤ (P2 : ℝ) * Lam := by nlinarith
    have hr_l2 : (r : ℝ) * l2 ≤ |(r : ℝ)| * (1 / 2) := by
      calc (r : ℝ) * l2 ≤ |(r : ℝ) * l2| := le_abs_self _
        _ = |(r : ℝ)| * l2 := by rw [abs_mul, abs_of_nonneg l2_nonneg]
        _ ≤ |(r : ℝ)| * (1 / 2) := mul_le_mul_of_nonneg_left l2_le (abs_nonneg _)
    have hneg_eps2 : -eps2 ≤ |eps2| := neg_le_abs _
    have hP2_eq : (P2 : ℝ) = (r : ℝ) * l2 - eps2 := by unfold eps2; ring
    have hP2_le : (P2 : ℝ) ≤ (|(r : ℝ)| + 1) / 2 := by linarith
    have hLam_mul : (P2 : ℝ) * Lam ≤ ((|(r : ℝ)| + 1) / 2) * Lam :=
      mul_le_mul_of_nonneg_right hP2_le hLam.le
    linarith
  · have hN1 : (1 : ℝ) ≤ |(N : ℝ)| := by exact_mod_cast Int.one_le_abs hN
    have hid : (N : ℝ) = (r : ℝ) * Lam + (-((L : ℝ) * eps1 - ((K : ℝ) - L) * eps2)) := by
      unfold Lam eps1 eps2 N
      push_cast
      ring
    have htri2 := abs_add_le ((r : ℝ) * Lam) (-((L : ℝ) * eps1 - ((K : ℝ) - L) * eps2))
    rw [← hid, abs_neg, abs_mul, abs_of_pos hLam] at htri2
    have hrLam : (1 / 2 : ℝ) ≤ |(r : ℝ)| * Lam := by linarith
    have hDJ1 : D_val * J1_val ≤ 1 / 2 := by
      rw [← he1]
      exact (le_abs_self eps1).trans heps1
    nlinarith

/-! ### Concrete instantiation at `k = 2 * m + 1` -/

def r_int (k : ℕ) : ℤ := 4 ^ k * (D (2 * k) : ℤ) * (Uhat k).coeff (2 * k)
def D_scale (k : ℕ) : ℝ := 70 * 4 ^ k * (D (2 * k) : ℝ)
def e1 (k : ℕ) : ℝ := (r_int k : ℝ) * l1 - P1_int k
def e2 (k : ℕ) : ℝ := (r_int k : ℝ) * l2 - P2_int k

theorem D_scale_pos (k : ℕ) : 0 < D_scale k := by
  unfold D_scale
  have : 0 < D (2 * k) := D_pos (2 * k)
  positivity

theorem e1_eq (k : ℕ) : e1 k = D_scale k * J1 k := by
  unfold e1 r_int l1 D_scale J1
  have hint := integral_seventy_mul_F k (C := 40) (by norm_num) (by norm_num)
  rw [intervalIntegral.integral_const_mul] at hint
  have hlog : (40 : ℝ) / (70 - 40) = 4 / 3 := by norm_num
  rw [hlog] at hint
  have hP1 := P1_int_eq k
  push_cast
  linear_combination (4 : ℝ) ^ k * (D (2 * k) : ℝ) * hint.symm + hP1

theorem e2_eq (k : ℕ) : e2 k = D_scale k * J2 k := by
  unfold e2 r_int l2 D_scale J2
  have hint := integral_seventy_mul_F k (C := 42) (by norm_num) (by norm_num)
  rw [intervalIntegral.integral_const_mul] at hint
  have hlog : (42 : ℝ) / (70 - 42) = 3 / 2 := by norm_num
  rw [hlog] at hint
  have hP2 := P2_int_eq k
  push_cast
  linear_combination (4 : ℝ) ^ k * (D (2 * k) : ℝ) * hint.symm + hP2

theorem measure_step_bound (m : ℕ) :
    (1 / 2 : ℝ) ^ (24 * (2 * m + 1) + 7) ≤
      (2 / 9 : ℝ) * D_scale (2 * m + 1) * J1 (2 * m + 1) / (|(r_int (2 * m + 1) : ℝ)| + 1) := by
  set k := 2 * m + 1
  have hD_pos : (1 : ℝ) ≤ D (2 * k) := by exact_mod_cast D_pos (2 * k)
  have h4D_pos : (1 : ℝ) ≤ 4 ^ k * (D (2 * k) : ℝ) := by
    have : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  have h21720_pos : (1 : ℝ) ≤ (21720 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hr_abs : |(r_int k : ℝ)| + 1 ≤ 3 * (4 ^ k * (D (2 * k) : ℝ)) * (21720 : ℝ) ^ k := by
    unfold r_int
    push_cast
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ k * (D (2 * k) : ℝ))]
    have hcoeff : |((Uhat k).coeff (2 * k) : ℝ)| ≤ 2 * (21720 : ℝ) ^ k := by
      exact_mod_cast Uhat_top_coeff_abs_le k
    have h1 : (1 : ℝ) ≤ (4 ^ k * (D (2 * k) : ℝ)) * (21720 : ℝ) ^ k :=
      one_le_mul_of_one_le_of_one_le h4D_pos h21720_pos
    nlinarith
  have hnum : (8 / 315 : ℝ) * (4 ^ k * (D (2 * k) : ℝ)) * (1 / 500 : ℝ) ^ k ≤
      (2 / 9 : ℝ) * D_scale k * J1 k := by
    unfold D_scale
    have hJ1 := J1_lower k
    have : (0 : ℝ) ≤ 4 ^ k * (D (2 * k) : ℝ) := by positivity
    nlinarith
  rw [le_div_iff₀ (by positivity)]
  calc (1 / 2 : ℝ) ^ (24 * k + 7) * (|(r_int k : ℝ)| + 1)
      ≤ (1 / 2 : ℝ) ^ (24 * k + 7) * (3 * (4 ^ k * (D (2 * k) : ℝ)) * (21720 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left hr_abs (by positivity)
    _ = 3 * (1 / 2 : ℝ) ^ 7 * (4 ^ k * (D (2 * k) : ℝ)) *
          ((1 / 2 : ℝ) ^ 24 * 21720) ^ k := by
        rw [pow_add, pow_mul, mul_pow]
        ring
    _ ≤ (8 / 315 : ℝ) * (4 ^ k * (D (2 * k) : ℝ)) * (1 / 500 : ℝ) ^ k := by
        have hconst : 3 * (1 / 2 : ℝ) ^ 7 ≤ 8 / 315 := by norm_num
        have hpow : ((1 / 2 : ℝ) ^ 24 * 21720) ^ k ≤ (1 / 500 : ℝ) ^ k :=
          pow_le_pow_left₀ (by positivity) (by norm_num) k
        refine mul_le_mul ?_ hpow (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hconst (by positivity)
    _ ≤ (2 / 9 : ℝ) * D_scale k * J1 k := hnum

end
end CollatzMCycles.Diophantine


/-! A central-binomial bound for the denominator used in the Collatz Padé argument.
Compare Chan and Norrish, "Bounding Least Common Multiples with Triangles". -/
namespace CycleLogBound
open Nat Finset

private theorem lcmUpto_step {n : ℕ} (hn : 2 ≤ n) :
    lcmUpto n ∣ n.choose (n/2) * lcmUpto (n-n/2) := by
  let a := n/2
  let b := n-a
  have ha : a≤n := by dsimp [a];omega
  have hab : a≤b := by dsimp [a,b];omega
  have split : a+b=n := by dsimp [b];omega
  have bpos : b≠0 := by omega
  have nz : n≠0 := by omega
  have ch : n.choose a ≠ 0 := (choose_pos ha).ne'
  apply (factorization_prime_le_iff_dvd (lcmUpto_ne_zero _) (mul_ne_zero ch (lcmUpto_ne_zero _))).mp
  intro p hp
  change (lcmUpto n).factorization p ≤ (n.choose a*lcmUpto b).factorization p
  rw [factorization_lcmUpto _ hp,Nat.factorization_mul ch (lcmUpto_ne_zero _),Finsupp.add_apply,
      factorization_lcmUpto _ hp]
  by_cases same : log p n ≤ log p b
  · omega
  have rise : log p b < log p n := by omega
  have hlarge : b<p^(log p n) := (log_lt_iff_lt_pow hp.one_lt bpos).mp rise
  have hsmall := pow_log_le_self p nz
  have occurs : 0 < (n.choose a).factorization p := by
    rw [factorization_choose hp ha (Nat.lt_succ_self _),card_pos]
    refine ⟨log p n,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩⟩
    change p^log p n ≤ a%p^(log p n)+b%p^(log p n)
    rw [mod_eq_of_lt (by omega),mod_eq_of_lt hlarge,split]
    exact hsmall
  have next : log p n ≤ log p b + 1 := by
    obtain ⟨t,ht⟩ : ∃ t, log p n=t+1 := ⟨log p n-1,by omega⟩
    rw [ht,pow_succ] at hsmall
    have mul_le : p^t*2≤p^t*p := Nat.mul_le_mul_left _ hp.two_le
    have : p^t≤b := by omega
    have hlog := (le_log_iff_pow_le hp.one_lt bpos).mpr this
    omega
  omega

theorem lcmUpto_le_four_pow (n : ℕ) : lcmUpto n ≤ 4^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<2
    · interval_cases n <;> decide
    let a := n/2
    let b := n-a
    have hb : b<n := by dsimp [b,a];omega
    have split : (n-1)+2*b≤2*n := by dsimp [b,a];omega
    have hc : n.choose a ≤ 2^(n-1) := by
      have h := choose_succ_le_two_pow (n-1) a
      rwa [show n-1+1=n by omega] at h
    calc
      _ ≤ n.choose a * lcmUpto b :=
        Nat.le_of_dvd (Nat.mul_pos (choose_pos (by dsimp [a];omega)) (lcmUpto_pos _))
          (lcmUpto_step (by omega))
      _ ≤ 2^(n-1)*4^b := Nat.mul_le_mul hc (ih b hb)
      _ = 2^((n-1)+2*b) := by rw [pow_add,pow_mul];norm_num
      _ ≤ 2^(2*n) := Nat.pow_le_pow_right (by decide) split
      _ = 4^n := by rw [pow_mul];norm_num

end CycleLogBound


/-! Strengthen the Padé estimate of Sadeghi et al. using the central-binomial
bound on the least common multiple of the denominators. -/
namespace CycleLogBound
open CollatzMCycles.Diophantine
private theorem sharp_smallness (m : ℕ) :
    |e1 (2 * m + 1)| + |e2 (2 * m + 1)| ≤ (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ m := by
  set k := 2 * m + 1
  have hk : Odd k := ⟨m, rfl⟩
  rw [e1_eq, e2_eq, abs_mul, abs_mul, abs_of_pos (D_scale_pos k), ← mul_add]
  have hJ1_pos := J1_pos k
  have hJ1_up := J1_upper k
  have hJ12 := J1_sub_J2_bounds hk
  have hJ1_abs : |J1 k| = J1 k := abs_of_pos hJ1_pos
  have hJ2_abs : |J2 k| ≤ J1 k + (J1 k - J2 k) := by
    have : J2 k = J1 k - (J1 k - J2 k) := by ring
    conv_lhs => rw [this]
    calc |J1 k - (J1 k - J2 k)| ≤ |J1 k| + |J1 k - J2 k| := abs_sub _ _
      _ = J1 k + (J1 k - J2 k) := by rw [hJ1_abs, abs_of_nonneg hJ12.1]
  have hJ_sum : |J1 k| + |J2 k| ≤ (1 / 70 : ℝ) * (1 / 200 : ℝ) ^ k := by
    have : (2 / 240 + 1 / 588 : ℝ) ≤ 1 / 70 := by norm_num
    have : (0 : ℝ) ≤ (1 / 200 : ℝ) ^ k := by positivity
    nlinarith
  have hD : D (2*k)≤16^k := by
    simpa [pow_mul] using lcmUpto_le_four_pow (2*k)
  have hD' : (D (2*k) : ℝ) ≤ 16^k := by exact_mod_cast hD
  calc
    D_scale k * (|J1 k| + |J2 k|) ≤ 70 * 4^k * 16^k * ((1/70:ℝ)*(1/200:ℝ)^k) := by
      unfold D_scale
      exact mul_le_mul (mul_le_mul_of_nonneg_left hD' (by positivity)) hJ_sum (by positivity) (by positivity)
    _ = (8/25:ℝ)^k := by
      rw [show (8/25:ℝ)=4*16*(1/200) by norm_num,mul_pow,mul_pow]
      ring
    _ ≤ (1/2:ℝ) * (1/8:ℝ)^m := by
      dsimp [k];rw [pow_succ,pow_mul,mul_comm (1/2:ℝ)]
      exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) m)
        (by norm_num) (by norm_num) (by positivity)

private theorem positive_gap {K L : ℕ} (hK : 2≤K)
    (h0 : 0 < ((K:ℝ)+L)*Real.log 2-K*Real.log 3)
    (h1 : ((K:ℝ)+L)*Real.log 2-K*Real.log 3 < (K:ℝ)/4) :
    1 / ((2:ℝ)^79*(K:ℝ)^16) ≤ ((K:ℝ)+L)*Real.log 2-K*Real.log 3 := by
  let b := Nat.log 8 K
  let m := b+1
  let k := 2*m+1
  have cap : (K:ℝ) ≤ (8:ℝ)^m := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<8) K).le
  have sm : (K:ℝ)*(|e1 k|+|e2 k|) ≤ 1/2 := by
    calc
      _ ≤ ((8:ℝ)^m)*((1/2:ℝ)*(1/8:ℝ)^m) := mul_le_mul cap (sharp_smallness m) (by positivity) (by positivity)
      _ = 1/2 := by rw [show (1/8:ℝ)^m=((8:ℝ)^m)⁻¹ by rw [one_div,inv_pow]];field_simp
  have hlow : (1/2:ℝ)^(24*k+7) ≤ ((K:ℝ)+L)*Real.log 2-K*Real.log 3 := by
    obtain ⟨hl,hu⟩ := L_pos_and_lt_K h0 h1
    rw [lambda_eq] at h0 ⊢
    have hk : Odd k := ⟨m,rfl⟩
    exact (measure_step_bound m).trans (bad_case_bound hl hu (D_scale_pos k) (J1_pos k)
      (by linarith [(J1_sub_J2_bounds hk).1]) (e1_eq k) (e2_eq k) h0 sm)
  have low : (8:ℝ)^b≤K := by exact_mod_cast Nat.pow_log_le_self 8 (by omega : K≠0)
  have power : (2:ℝ)^(24*k+7)≤(2:ℝ)^79*K^16 := by
    rw [show 24*k+7=79+(3*b)*16 by dsimp [k,m];omega,pow_add,pow_mul,
        pow_mul (2:ℝ) 3 b,show (2:ℝ)^3=8 by norm_num]
    gcongr
  calc
    _ ≤ 1/(2:ℝ)^(24*k+7) := one_div_le_one_div_of_le (by positivity) power
    _ = (1/2:ℝ)^(24*k+7) := by rw [one_div_pow]
    _ ≤ _ := hlow

theorem log_gap (K N : ℕ) (hK : 2≤K) (h : 3^K<2^N) :
    1/((2:ℝ)^79*(K:ℝ)^16) ≤ (N:ℝ)*Real.log 2-K*Real.log 3 := by
  have atLeast : K≤N := by
    by_contra! hlt
    have a := Nat.pow_le_pow_right (by decide : 0<2) hlt.le
    have c := Nat.pow_le_pow_left (by decide : 2≤3) K
    omega
  have hNat : (3:ℝ)^K < (2:ℝ)^N := by exact_mod_cast h
  have hp := Real.log_lt_log (by positivity) hNat
  rw [Real.log_pow,Real.log_pow] at hp
  have h0 : 0 < (N:ℝ)*Real.log 2-K*Real.log 3 := by linarith
  by_cases near : (N:ℝ)*Real.log 2-K*Real.log 3 < (K:ℝ)/4
  · set L := N-K
    have eq : (N:ℝ)=(K:ℝ)+L := by exact_mod_cast (show N=K+L by dsimp [L];omega)
    rw [eq] at near h0 ⊢
    exact positive_gap hK h0 near
  · have K2 : (2:ℝ)≤K := by exact_mod_cast hK
    have one : (1:ℝ)≤(K:ℝ)^16 := one_le_pow₀ (by linarith)
    have den : (2:ℝ)≤(2:ℝ)^79*(K:ℝ)^16 := by nlinarith
    have small := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) den
    linarith

end CycleLogBound


/-! A one-climb orbit would require a power gap smaller than 2^q.
For p >= 256 the polynomial separation already rules this out. For p below
256 the least allowed total exponent suffices for the comparison. -/

namespace OneClimb

private theorem scale (b : ℕ) (hb : 8 ≤ b) : 79 + (b+1)*16 < 2^b := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    rw [pow_succ]
    linarith only [ih,hb]

private theorem denominator {p : ℕ} (hp : 256 ≤ p) : 2^79*p^16 < 2^p := by
  let b := Nat.log 2 p
  have hb : 8 ≤ b := Nat.le_log_of_pow_le (by decide) hp
  have lim : 2^b ≤ p := Nat.pow_log_le_self 2 (by omega)
  have cone : p ≤ 2^(b+1) := (Nat.lt_pow_succ_log_self (by decide : 1<2) p).le
  calc
    _ ≤ 2^79 * (2^(b+1))^16 := by gcongr
    _ = 2^(79 + (b+1)*16) := by rw [← pow_mul, ← pow_add]
    _ < 2^p := Nat.pow_lt_pow_right (by decide) ((scale b hb).trans_le lim)

private def nextPower (p : ℕ) := 2^(Nat.log 2 (3^p)+1)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem small :
    (List.range 256).all (fun p => decide
      (p < 2 ∨ 3^p * 2^p ≤ nextPower p * (2^p-1))) = true := by decide

private theorem small_gap {p k : ℕ} (hp : 2 ≤ p) (lt : p < 256) (h : 3^p < 2^k) :
    2^k ≤ (2^k - 3^p)*2^p := by
  have cert := of_decide_eq_true (List.all_eq_true.mp small p (List.mem_range.mpr lt))
  have exp : Nat.log 2 (3^p) < k := (Nat.log_lt_iff_lt_pow (by decide) (by positivity)).mpr h
  have le : nextPower p ≤ 2^k := Nat.pow_le_pow_right (by decide) exp
  have c := (cert.resolve_left (by omega)).trans (Nat.mul_le_mul_right _ le)
  rw [Nat.mul_sub, mul_one] at c
  rw [Nat.sub_mul]
  have pos : 0 < 3^p * 2^p := by positivity
  omega

/-- For large p, compare the logarithmic lower bound with log x <= x-1.
This is the same gap principle as in @Hiphex's Erdős 1135 step (PR 216122),
here applied directly with the exponent-16 estimate. -/
private theorem large_gap {p k : ℕ} (hp : 256 ≤ p) (h : 3^p < 2^k) :
    2^k ≤ (2^k - 3^p)*2^p := by
  let D := 2^79*p^16
  have pos : 0 < D := by unfold D; positivity
  have loglow : 1 / (D : ℝ) ≤ Real.log ((2 : ℝ)^k / 3^p) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    unfold D
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact CycleLogBound.log_gap p k (by omega) h
  have upper := loglow.trans (Real.log_le_sub_one_of_pos (by positivity))
  have frac : 1 / (D : ℝ) ≤ (((2^k - 3^p : ℕ) : ℝ)) / 3^p := by
    rw [Nat.cast_sub h.le, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
        sub_div, div_self (by positivity)]
    exact upper
  have mul := (div_le_div_iff₀ (by positivity) (by positivity)).mp frac
  rw [one_mul] at mul
  have nat : 3^p ≤ (2^k - 3^p)*D := by exact_mod_cast mul
  calc
    _ = (2^k - 3^p) + 3^p := (Nat.sub_add_cancel h.le).symm
    _ ≤ (2^k - 3^p) + (2^k - 3^p)*D := Nat.add_le_add_left nat _
    _ = (2^k - 3^p)*(D+1) := by rw [Nat.mul_succ, Nat.add_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (denominator hp)

theorem power_gap (p q : ℕ) (hp : 2 ≤ p) (h : 3^p < 2^(p+q)) :
    2^q ≤ 2^(p+q) - 3^p := by
  have bound : 2^(p+q) ≤ (2^(p+q) - 3^p)*2^p := by
    rcases lt_or_ge p 256 with small | big
    · exact small_gap hp small h
    · exact large_gap big h
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^p by positivity)
  exact (show 2^q * 2^p = 2^(p+q) by rw [mul_comm, pow_add]).le.trans bound

end OneClimb

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R1.H1 := by
  intro p q h hp hq hh hn gap eq
  have qpos : 1 < (2:ℕ)^q := one_lt_pow₀ (by decide) (by omega)
  rcases eq_or_lt_of_le hp with one | many
  · subst p
    rw [pow_one] at hn
    rw [pow_add, pow_one, pow_one] at gap eq
    have big := Nat.mul_le_mul_left (2 * 2^q - 3) (by omega : 2 ≤ h)
    omega
  · have large := (OneClimb.power_gap p q many gap).trans (Nat.le_mul_of_pos_right _ hh)
    omega
