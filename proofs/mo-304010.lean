import OMAStatements.S_mo_304010

/-
This proof includes adapted portions of the following published Lean developments.

Plane curve selection: Mikhail Borisov, transformer, commit 75d7c05ad1497e3453ab61c65e70d603eb5463a0 (MIT).

Differential Ax–Schanuel and the Taylor map: the merged proof of mo-145533 in lefttosolve2/open-math-agents, proof blob eafa223256d8c34f69de155d852f2715096645dc (Apache-2.0), maintained in pull request #217679 by queelius. The earlier proof was merged in pull request #111139 by thatoneguy006.

MIT License

Copyright (c) 2026 Mikhail Borisov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.


The following Apache-2.0 notices accompany the upstream plane-curve development.

Source: Bochao Kong, LocalComplexGeometry (nullstellensatz repository)
https://github.com/BochaoKong/nullstellensatz
Revision: 029697242294aea7989bf5d391199696a43490df
License: Apache-2.0 (LICENSE is copied verbatim)

Only the dependency closure needed for actual analytic division, analytic
germ rings, Rückert's Noetherian theorem, and a prepared quotient's finite
power basis is retained. The coefficient field is changed from complex to
real. The real preparation proof is independently attributed in
third_party/classical-complex-wpt/NOTICE.

Adapted source areas: WPTBridge/DivisionCore.lean, WPTBridge/Division.lean,
WPTBridge/DivisionUniqueness.lean, Germs/Basic.lean, Germs/Ring.lean,
Germs/Coordinates.lean, WPTBridge/GermDivision.lean,
Algebra/NoetherianByRemainder.lean, WPTBridge/Preparation.lean,
WPTBridge/PreparedAssociate.lean,
Noetherian/Ruckert.lean, and FiniteProjection/PreparedQuotient.lean.

The modules are split into Transformer.AnalyticPreparation and
Transformer.RealAnalyticGerms. Unused hypotheses and unrelated interfaces
are removed. Mathlib 4.34 adaptations include LinearEquiv.ofLinearMap.
New modules add nonlinear analytic pullbacks, finite equation bases, monic
analytic representative relations, exact-degree characteristic-polynomial
relations for fiber values, and concrete joint witnesses.

Complex Nullstellensatz, complex geometric finite projections, surjectivity
of projections, and claims requiring existence of complex roots are not
copied or asserted over the real field. No package dependency is added.


Source: Bochao Kong, classical-complex-wpt
https://github.com/BochaoKong/classical-complex-wpt
Revision: b4a7273fe5c9752753c52e10494097569089642d
License: Apache-2.0 (LICENSE is copied verbatim)

Only definitions and proofs needed for preparation and analytic division
are retained.
The coefficient field is changed from complex to real. Norm identities are
adapted to real scalars and sequence summability proofs made explicit where
needed. The files are split into the Transformer.AnalyticPreparation namespace.
Mathlib 4.34 adaptations replace Finset.prod_le_one by prod_le_one₀ and
 deprecated dif_pos/dif_neg by dite_eq_left/dite_eq_right.
The finite-variable division adapter and its function-germ uniqueness are
adapted from LocalComplexGeometry; see its NOTICE. Unrelated generic
product-indexed interfaces and preparation uniqueness are omitted.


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

section
/- Flattened from Transformer.Normalization.NewtonCoefficientScaling -/
/-
# Newton scaling for arbitrary analytic polynomial coefficients

Finite orders of the nonzero coefficient germs determine a rational Newton
slope. A power substitution clears its denominator and removes the common
weight from each coefficient. At least one resulting coefficient is nonzero
at the origin, so the normalized central polynomial is not a pure power.
-/


open Filter Finset

namespace Transformer.Normalization

/-- Newton scaling for a monic polynomial of any degree whose analytic lower
coefficients vanish at the origin and are not all zero germs. The positive
integers `p, q` give the substitutions `t = s^q`, `y = s^p w`. The normalized
coefficients are analytic, and at least one has nonzero central value.
Auxiliary for singular curve lifting in Appendix D.1, `lem: loj`, of
arXiv:2510.22026v2. -/
theorem analytic_newton_coefficient_scaling {d : ℕ} (a : Fin d → ℝ → ℝ)
    (ha : ∀ i, AnalyticAt ℝ (a i) 0) (ha0 : ∀ i, a i 0 = 0)
    (hnonzero : ∃ i, ¬ ∀ᶠ t in nhds (0 : ℝ), a i t = 0) :
    ∃ (p q : ℕ) (b : Fin d → ℝ → ℝ), 0 < p ∧ 0 < q ∧
      (∀ i, AnalyticAt ℝ (b i) 0) ∧ (∃ i, b i 0 ≠ 0) ∧
      (∀ i, (∀ᶠ t in nhds (0 : ℝ), a i t = 0) → b i = fun _ => 0) ∧
      ∀ᶠ s in nhds (0 : ℝ), ∀ i, a i (s ^ q) = s ^ (p * (d - i.val)) * b i s := by
  classical
  have horders (i : Fin d) : ∃ (m : ℕ) (g : ℝ → ℝ), 0 < m ∧
      AnalyticAt ℝ g 0 ∧ (g 0 = 0 → g = fun _ => 0) ∧
      ∀ᶠ t in nhds (0 : ℝ), a i t = t ^ m * g t := by
    by_cases hzero : ∀ᶠ t in nhds (0 : ℝ), a i t = 0
    · exact ⟨1, fun _ => 0, by omega, analyticAt_const, fun _ => rfl, by simpa using hzero⟩
    obtain ⟨m, g, hg, hg0, hfac⟩ :=
      (ha i).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hzero
    have hm : 0 < m := by
      by_contra hn
      have hm0 : m = 0 := by omega
      have heq := hfac.self_of_nhds
      simp only [ha0, hm0, pow_zero, one_smul] at heq
      exact hg0 heq.symm
    exact ⟨m, g, hm, hg, fun h => (hg0 h).elim,
      by simpa only [sub_zero, smul_eq_mul] using hfac⟩
  choose m g hm hg hzero hfactor using horders
  let S : Finset (Fin d) := univ.filter (fun i => g i 0 ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hnonzero
    refine ⟨i, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro hi0
    have hgi := hzero i hi0
    apply hi
    simpa only [hgi, mul_zero] using hfactor i
  obtain ⟨j, hj, hminimal⟩ := S.exists_min_image
    (fun i => (m i : ℚ) / (d - i.val : ℕ)) hS
  let p : ℕ := m j
  let q : ℕ := d - j.val
  have hq : 0 < q := by dsimp only [q]; omega
  have hweight (i : Fin d) (hi : g i 0 ≠ 0) : p * (d - i.val) ≤ q * m i := by
    have hmin := hminimal i (mem_filter.mpr ⟨mem_univ _, hi⟩)
    have hdi : (0 : ℚ) < (d - i.val : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt i.isLt
    have hdj : (0 : ℚ) < (d - j.val : ℕ) := by exact_mod_cast hq
    have h := (div_le_div_iff₀ hdj hdi).mp hmin
    have hnat : m j * (d - i.val) ≤ m i * (d - j.val) := by exact_mod_cast h
    simpa only [p, q, Nat.mul_comm] using hnat
  let b : Fin d → ℝ → ℝ := fun i => if g i 0 = 0 then fun _ => 0 else
    fun s => s ^ (q * m i - p * (d - i.val)) * g i (s ^ q)
  have hb (i : Fin d) : AnalyticAt ℝ (b i) 0 := by
    by_cases hi : g i 0 = 0
    · simpa only [b, if_pos hi] using (analyticAt_const (v := (0 : ℝ)))
    have hgi : AnalyticAt ℝ (g i) ((0 : ℝ) ^ q) := by simpa [hq.ne'] using hg i
    simpa only [b, if_neg hi, Function.comp_def, id_eq] using
      (analyticAt_id.fun_pow (q * m i - p * (d - i.val))).fun_mul
        (hgi.comp (f := fun s : ℝ => s ^ q) (x := 0) (analyticAt_id.fun_pow q))
  have hj0 : g j 0 ≠ 0 := (mem_filter.mp hj).2
  have hbj0 : b j 0 ≠ 0 := by
    simp [b, hj0, p, q, Nat.mul_comm, hq.ne']
  refine ⟨p, q, b, hm j, hq, hb, ⟨j, hbj0⟩, ?_, ?_⟩
  · intro i hai
    have hi : g i 0 = 0 := by
      by_contra hi
      have hginonzero : ∀ᶠ t in nhds (0 : ℝ), g i t ≠ 0 :=
        (hg i).continuousAt.eventually_ne hi
      have hfact0 : ∀ᶠ t in nhds (0 : ℝ), t ^ m i * g i t = 0 := by
        filter_upwards [hai, hfactor i] with t ht hf
        rw [← hf, ht]
      have htpow : ∀ᶠ t in nhds (0 : ℝ), t ^ m i = 0 := by
        filter_upwards [hfact0, hginonzero] with t ht hne
        exact (mul_eq_zero.mp ht).resolve_right hne
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp htpow
      have hz : (r / 2) ^ m i = 0 := hball (by
        simpa only [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)] using half_lt_self hr)
      exact (pow_pos (half_pos hr) (m i)).ne' hz
    simp only [b, if_pos hi]
  · have ht : Tendsto (fun s : ℝ => s ^ q) (nhds 0) (nhds 0) := by
      simpa [hq.ne'] using
        ((analyticAt_id (𝕜 := ℝ) (z := (0 : ℝ))).fun_pow q).continuousAt.tendsto
    have hfac : ∀ᶠ s in nhds (0 : ℝ), ∀ i, a i (s ^ q) = (s ^ q) ^ m i * g i (s ^ q) :=
      eventually_all.mpr (fun i => ht.eventually (hfactor i))
    filter_upwards [hfac] with s hs
    intro i
    by_cases hi : g i 0 = 0
    · rw [hs i, hzero i hi]
      simp [b, hi]
    · rw [hs i]
      simp only [b, if_neg hi, ← pow_mul]
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (hweight i hi)]

/-- The coefficients of `y³ - t²` are analytic zero germs except for the
constant coefficient, whose positive finite order produces a Newton slope.
This exercises the normalization in degree three and includes identically
zero lower coefficients. Appendix D.1 of arXiv:2510.22026v2. -/
example : ∃ (p q : ℕ) (b : Fin 3 → ℝ → ℝ), 0 < p ∧ 0 < q ∧
    (∀ i, AnalyticAt ℝ (b i) 0) ∧ (∃ i, b i 0 ≠ 0) ∧
    (∀ i, (∀ᶠ t in nhds (0 : ℝ), (if i = 0 then -(t ^ 2) else 0) = 0) →
      b i = fun _ => 0) ∧
    ∀ᶠ s in nhds (0 : ℝ), ∀ i : Fin 3,
      (if i = 0 then -((s ^ q) ^ 2) else 0) = s ^ (p * (3 - i.val)) * b i s := by
  apply analytic_newton_coefficient_scaling (fun i t => if i = 0 then -(t ^ 2) else 0)
  · intro i
    split_ifs
    · exact (analyticAt_id.fun_pow 2).fun_neg
    · exact analyticAt_const
  · intro i
    simp
  · refine ⟨0, ?_⟩
    intro h
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp h
    have hz : (if (0 : Fin 3) = 0 then -((r / 2) ^ 2) else 0) = 0 := hball (by
      simpa only [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)] using half_lt_self hr)
    simp only [ite_true, neg_eq_zero] at hz
    exact (sq_pos_of_pos (half_pos hr)).ne' hz

end Transformer.Normalization

/- Flattened from Transformer.Normalization.NewtonPolynomialScaling -/
/-
# Polynomial factorization after Newton scaling

The coefficient normalization applies to the entire monic polynomial, in
arbitrary degree. Away from the ramification point the original and
normalized zero sets are equivalent under the power substitutions.
-/


open Filter Finset
open scoped BigOperators

namespace Transformer.Normalization

/-- Weighted coefficient identities give an exact factorization of the
whole polynomial after the substitutions `t = s^q`, `y = s^p w`.
Auxiliary Newton step for Appendix D.1, `lem: loj`, of
arXiv:2510.22026v2. -/
theorem newton_polynomial_factorization {d p q : ℕ}
    (a b : Fin d → ℝ → ℝ)
    (hcoeff : ∀ᶠ s in nhds (0 : ℝ), ∀ i,
      a i (s ^ q) = s ^ (p * (d - i.val)) * b i s) :
    ∀ᶠ s in nhds (0 : ℝ), ∀ y : ℝ,
      (s ^ p * y) ^ d + ∑ i : Fin d, a i (s ^ q) * (s ^ p * y) ^ i.val =
        s ^ (p * d) * (y ^ d + ∑ i : Fin d, b i s * y ^ i.val) := by
  filter_upwards [hcoeff] with s hs
  intro y
  rw [mul_add, mul_pow, ← pow_mul, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [hs i, mul_pow, ← pow_mul]
  have hexp : p * (d - i.val) + p * i.val = p * d := by
    rw [← Nat.mul_add, Nat.sub_add_cancel i.isLt.le]
  calc
    s ^ (p * (d - i.val)) * b i s * (s ^ (p * i.val) * y ^ i.val) =
        s ^ (p * (d - i.val) + p * i.val) * (b i s * y ^ i.val) := by
      rw [pow_add]
      ring
    _ = s ^ (p * d) * (b i s * y ^ i.val) := by rw [hexp]

/-- Every nontrivial analytic monic polynomial with central polynomial
`y^d` admits a Newton normalization of the full polynomial in arbitrary
degree. Its normalized central polynomial has a nonzero lower coefficient.
Identically zero coefficient germs remain identically zero coefficients.
Auxiliary for the general singular curve-lifting construction in
Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem analytic_newton_polynomial_scaling {d : ℕ} (a : Fin d → ℝ → ℝ)
    (ha : ∀ i, AnalyticAt ℝ (a i) 0) (ha0 : ∀ i, a i 0 = 0)
    (hnonzero : ∃ i, ¬ ∀ᶠ t in nhds (0 : ℝ), a i t = 0) :
    ∃ (p q : ℕ) (b : Fin d → ℝ → ℝ), 0 < p ∧ 0 < q ∧
      (∀ i, AnalyticAt ℝ (b i) 0) ∧ (∃ i, b i 0 ≠ 0) ∧
      (∀ i, (∀ᶠ t in nhds (0 : ℝ), a i t = 0) → b i = fun _ => 0) ∧
      ∀ᶠ s in nhds (0 : ℝ), ∀ y : ℝ,
        (s ^ p * y) ^ d + ∑ i : Fin d, a i (s ^ q) * (s ^ p * y) ^ i.val =
          s ^ (p * d) * (y ^ d + ∑ i : Fin d, b i s * y ^ i.val) := by
  obtain ⟨p, q, b, hp, hq, hb, hb0, hzero, hcoeff⟩ :=
    analytic_newton_coefficient_scaling a ha ha0 hnonzero
  exact ⟨p, q, b, hp, hq, hb, hb0, hzero,
    newton_polynomial_factorization a b hcoeff⟩

/-- Newton scaling preserves the root set at every nonzero sufficiently
small ramified parameter. This uses the actual polynomial identity, with
the nonzero common factor cancelled. Auxiliary for Appendix D.1,
`lem: loj`, of arXiv:2510.22026v2. -/
theorem newton_polynomial_roots_iff {d p q : ℕ}
    (a b : Fin d → ℝ → ℝ)
    (hcoeff : ∀ᶠ s in nhds (0 : ℝ), ∀ i,
      a i (s ^ q) = s ^ (p * (d - i.val)) * b i s) :
    ∀ᶠ s in nhds (0 : ℝ), s ≠ 0 → ∀ y : ℝ,
      ((s ^ p * y) ^ d + ∑ i : Fin d, a i (s ^ q) * (s ^ p * y) ^ i.val = 0) ↔
        y ^ d + ∑ i : Fin d, b i s * y ^ i.val = 0 := by
  filter_upwards [newton_polynomial_factorization a b hcoeff] with s hs
  intro hne y
  rw [hs y, mul_eq_zero, or_iff_right (pow_ne_zero _ hne)]

/-- The cusp polynomial `y³ - t²` has the exact scaling `t = s³`,
`y = s² w`; the normalized polynomial is `w³ - 1`. Both the factorization
and root equivalence hypotheses are simultaneously satisfied. Auxiliary
example for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
example : (∀ᶠ s in nhds (0 : ℝ), ∀ y : ℝ,
    (s ^ 2 * y) ^ 3 - (s ^ 3) ^ 2 = s ^ 6 * (y ^ 3 - 1)) ∧
    ∀ᶠ s in nhds (0 : ℝ), s ≠ 0 → ∀ y : ℝ,
      (s ^ 2 * y) ^ 3 - (s ^ 3) ^ 2 = 0 ↔ y ^ 3 - 1 = 0 := by
  let a : Fin 3 → ℝ → ℝ := fun i t => if i = 0 then -(t ^ 2) else 0
  let b : Fin 3 → ℝ → ℝ := fun i _ => if i = 0 then -1 else 0
  have hcoeff : ∀ᶠ s in nhds (0 : ℝ), ∀ i : Fin 3,
      a i (s ^ 3) = s ^ (2 * (3 - i.val)) * b i s := by
    exact Eventually.of_forall (fun s i => by
      fin_cases i <;> simp [a, b, ← pow_mul])
  constructor
  · filter_upwards [newton_polynomial_factorization a b hcoeff] with s hs
    intro y
    simpa [a, b, Fin.sum_univ_succ, ← sub_eq_add_neg] using hs y
  · filter_upwards [newton_polynomial_roots_iff a b hcoeff] with s hs
    intro hne y
    simpa [a, b, Fin.sum_univ_succ, ← sub_eq_add_neg] using hs hne y

end Transformer.Normalization

/- Flattened from Transformer.Normalization.PositiveRamification -/
/-
# Power substitutions preserve positive-side accumulation

Every positive parameter has a unique positive real power root. The inverse
power tends to zero on the positive side, so frequently occurring properties
remain frequent after a positive integral power substitution.
-/


open Filter Set

namespace Transformer.Normalization

/-- A positive integral power substitution preserves accumulation of any
property on the positive side of zero. No regularity of the property is
assumed. Auxiliary for ramified real curve lifting in Appendix D.1,
`lem: loj`, of arXiv:2510.22026v2. -/
theorem frequently_positive_power_iff (q : ℕ) (hq : 0 < q) (P : ℝ → Prop) :
    (∃ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), P (t ^ q)) ↔
      ∃ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), P t := by
  have hpositive : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), 0 < t := self_mem_nhdsWithin
  have hpow : Tendsto (fun t : ℝ => t ^ q)
      (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h : Tendsto (fun t : ℝ => t ^ q) (nhds 0) (nhds 0) := by
        have hc : ContinuousAt (fun t : ℝ => t ^ q) 0 := by fun_prop
        simpa only [zero_pow hq.ne'] using hc.tendsto
      exact h.mono_left nhdsWithin_le_nhds
    · exact hpositive.mono (fun t ht => pow_pos ht q)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  let root : ℝ → ℝ := fun t => t ^ ((q : ℝ)⁻¹)
  have hroot : Tendsto root (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · exact (tendsto_id.mono_right nhdsWithin_le_nhds).rpow_const_nhds_zero (inv_pos.mpr hqR)
    · exact hpositive.mono (fun t ht => Real.rpow_pos_of_pos ht _)
  constructor
  · exact hpow.frequently
  · intro h
    apply hroot.frequently
    apply (h.and_eventually hpositive).mono
    intro t ht
    change P ((t ^ ((q : ℝ)⁻¹)) ^ q)
    rw [Real.rpow_inv_natCast_pow ht.2.le hq.ne']
    exact ht.1

/-- The positive parameters themselves accumulate at zero, and the
ramification of degree three preserves this property. This satisfies
the positive-degree hypothesis and exercises both implications. Auxiliary
example for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
example : (∃ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), 0 < t ^ 3) ↔
    ∃ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), 0 < t :=
  frequently_positive_power_iff 3 (by omega) (fun t => 0 < t)

end Transformer.Normalization

/- Flattened from Transformer.AnalyticPreparation.Basic -/
/-
# Real analytic preparation: Basic

Adapted from Bochao Kong's classical-complex-wpt, revision
b4a7273fe5c9752753c52e10494097569089642d:
https://github.com/BochaoKong/classical-complex-wpt
Only the existence proof and its coefficient infrastructure are copied.
The scalar field is real; no complex root or complex differentiation result
is used. Apache-2.0 license: third_party/classical-complex-wpt/LICENSE.
-/


open Filter Finset
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

namespace Transformer.AnalyticPreparation

variable {A I J : Type*} [AddCommMonoid A] [Finset.HasAntidiagonal A]

/-- The real parameter space `ℝⁿ`. -/
abbrev Base (n : ℕ) := Fin n → ℝ

/-- The parameter space together with the distinguished real variable. -/
abbrev Ambient (n : ℕ) := Base n × ℝ

/-- The additive zero in the ambient product is the pair of coordinate zeros.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem ambient_zero_eq (n : ℕ) : (0 : Ambient n) = ((0 : Base n), 0) := by
  ext <;> simp

/-- Restriction of a function to the distinguished-variable axis. -/
def lastSlice {n : ℕ} (f : Ambient n → ℝ) : ℝ → ℝ :=
  fun w ↦ f (0, w)

/--
The distinguished-variable slice has a zero of exact order `d` at the origin:
all derivatives of order below `d` vanish and the derivative of order `d` does
not vanish.
-/
def ExactOrderInLastVariable {n : ℕ} (f : Ambient n → ℝ) (d : ℕ) : Prop :=
  (∀ k < d, iteratedDeriv k (lastSlice f) 0 = 0) ∧
    iteratedDeriv d (lastSlice f) 0 ≠ 0

/-- The monic degree-`d` polynomial in the distinguished variable. -/
def preparedPolynomial {n : ℕ} (d : ℕ) (a : Fin d → Base n → ℝ)
    (x : Ambient n) : ℝ :=
  x.2 ^ d + ∑ i : Fin d, a i x.1 * x.2 ^ (i : ℕ)

/--
`f` is locally the product of a nonvanishing analytic unit and a monic
distinguished-variable polynomial whose lower coefficients are analytic and
vanish at the base origin.
-/
def IsWeierstrassPreparation {n : ℕ} (f : Ambient n → ℝ) (d : ℕ)
    (a : Fin d → Base n → ℝ) (u : Ambient n → ℝ) : Prop :=
  (∀ i, AnalyticAt ℝ (a i) 0) ∧
    (∀ i, a i 0 = 0) ∧
    AnalyticAt ℝ u 0 ∧
    u 0 ≠ 0 ∧
    f =ᶠ[𝓝 0] fun x ↦ u x * preparedPolynomial d a x

end Transformer.AnalyticPreparation

/- Flattened from Transformer.Normalization.PolynomialRootOrder -/
/-
# Finite root orders and strict multiplicity reduction

Polynomial root multiplicity is the analytic order of the shifted polynomial
germ. For a centered monic polynomial which is not a pure power, every real
root has multiplicity strictly smaller than its degree. These facts give
the decreasing induction parameter in ramified analytic root lifting.
-/


open Filter Polynomial

namespace Transformer.Normalization

open AnalyticPreparation

/-- The analytic order of a nonzero real polynomial shifted to a base point
is exactly its algebraic root multiplicity. The quotient by the maximal
power of `X - r` is a nonvanishing analytic unit at `r`. Auxiliary for
Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem polynomial_analytic_order_at_root (P : Polynomial ℝ) (hP : P ≠ 0) (r : ℝ) :
    analyticOrderAt (fun t : ℝ => P.eval (r + t)) 0 = (P.rootMultiplicity r : ℕ) := by
  let m := P.rootMultiplicity r
  let Q := P /ₘ (X - C r) ^ m
  let g : ℝ → ℝ := fun t => Q.eval (r + t)
  have hshift : AnalyticAt ℝ (fun t : ℝ => r + t) 0 := analyticAt_const.fun_add analyticAt_id
  have hQ : AnalyticAt ℝ (fun y : ℝ => Q.eval y) (r + 0) :=
    AnalyticOnNhd.eval_polynomial Q _ (Set.mem_univ _)
  have hg : AnalyticAt ℝ g 0 :=
    hQ.comp (f := fun t : ℝ => r + t) (x := 0) hshift
  have hg0 : g 0 ≠ 0 := by
    simpa only [g, add_zero, Q, m] using eval_divByMonic_pow_rootMultiplicity_ne_zero r hP
  have hPa : AnalyticAt ℝ (fun t : ℝ => P.eval (r + t)) 0 :=
    (AnalyticOnNhd.eval_polynomial P _ (Set.mem_univ _)).comp
      (f := fun t : ℝ => r + t) (x := 0) hshift
  apply hPa.analyticOrderAt_eq_natCast.mpr
  refine ⟨g, hg, hg0, Eventually.of_forall (fun t => ?_)⟩
  have hfactor := congrArg (fun q : Polynomial ℝ => q.eval (r + t))
    (pow_mul_divByMonic_rootMultiplicity_eq P r)
  simpa only [eval_mul, eval_pow, eval_sub, eval_X, eval_C,
    add_sub_cancel_left, sub_zero, smul_eq_mul, Q, g, m] using hfactor.symm

/-- A nonzero polynomial gives the exact distinguished-variable order
needed by real Weierstrass preparation, even at a multiple root. Auxiliary
for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem polynomial_exact_order_at_root {n : ℕ} (P : Polynomial ℝ)
    (hP : P ≠ 0) (r : ℝ) :
    ExactOrderInLastVariable (fun x : Ambient n => P.eval (r + x.2))
      (P.rootMultiplicity r) := by
  have ha : AnalyticAt ℝ (fun t : ℝ => P.eval (r + t)) 0 :=
    (AnalyticOnNhd.eval_polynomial P _ (Set.mem_univ _)).comp
      (f := fun t : ℝ => r + t) (x := 0) (analyticAt_const.fun_add analyticAt_id)
  exact (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero ha).mp
    (polynomial_analytic_order_at_root P hP r)

/-- Every root of a centered monic real polynomial which is not a pure
power has positive multiplicity strictly less than the degree. If the
entire degree were concentrated at one root, the next coefficient would
force that root to be zero, contradicting the nontrivial central
polynomial produced by Newton scaling. Auxiliary for Appendix D.1,
`lem: loj`, of arXiv:2510.22026v2. -/
theorem centered_polynomial_root_multiplicity_lt (P : Polynomial ℝ)
    (hmonic : P.Monic) (hcenter : P.nextCoeff = 0)
    (hnontrivial : P ≠ X ^ P.natDegree) (r : ℝ) (hroot : P.IsRoot r) :
    0 < P.rootMultiplicity r ∧ P.rootMultiplicity r < P.natDegree := by
  have hmpos : 0 < P.rootMultiplicity r := (rootMultiplicity_pos hmonic.ne_zero).mpr hroot
  have hdvd := pow_rootMultiplicity_dvd P r
  have hmle : P.rootMultiplicity r ≤ P.natDegree := by
    simpa only [natDegree_pow, natDegree_X_sub_C, mul_one] using
      natDegree_le_of_dvd hdvd hmonic.ne_zero
  refine ⟨hmpos, lt_of_le_of_ne hmle ?_⟩
  intro heq
  have hpow : P = (X - C r) ^ P.natDegree := by
    apply eq_of_monic_of_dvd_of_natDegree_le ((monic_X_sub_C r).pow _) hmonic
    · simpa only [heq] using hdvd
    · simp
  have hdpos : 0 < P.natDegree := by omega
  have hr : r = 0 := by
    rw [hpow, (monic_X_sub_C r).nextCoeff_pow, nextCoeff_X_sub_C, nsmul_eq_mul] at hcenter
    exact neg_eq_zero.mp ((mul_eq_zero.mp hcenter).resolve_left
      (by exact_mod_cast hdpos.ne'))
  apply hnontrivial
  simpa only [hr, C_0, sub_zero] using hpow

/-- The centered cubic `(X - 1)² (X + 2)` has a multiple real root at one.
It is monic, is not a pure power, and satisfies all the multiplicity and
analytic-order hypotheses together. Auxiliary example for Appendix D.1,
`lem: loj`, of arXiv:2510.22026v2. -/
example : let P : Polynomial ℝ := (X - C 1) ^ 2 * (X + C 2)
    (0 < P.rootMultiplicity 1 ∧ P.rootMultiplicity 1 < P.natDegree) ∧
      ExactOrderInLastVariable (fun x : Ambient 1 => P.eval (1 + x.2))
        (P.rootMultiplicity 1) := by
  let P : Polynomial ℝ := (X - C 1) ^ 2 * (X + C 2)
  have hmonic : P.Monic := ((monic_X_sub_C 1).pow 2).mul (monic_X_add_C 2)
  have hroot : P.IsRoot 1 := by simp [P, IsRoot]
  have hcenter : P.nextCoeff = 0 := by
    change (((X - C 1) ^ 2 * (X + C 2) : Polynomial ℝ).nextCoeff) = 0
    rw [((monic_X_sub_C (1 : ℝ)).pow 2).nextCoeff_mul (monic_X_add_C 2),
      (monic_X_sub_C (1 : ℝ)).nextCoeff_pow, nextCoeff_X_sub_C, nextCoeff_X_add_C]
    norm_num
  have hnontrivial : P ≠ X ^ P.natDegree := by
    intro h
    have heq := congrArg (fun q : Polynomial ℝ => q.eval 1) h
    simp [P] at heq
  exact ⟨centered_polynomial_root_multiplicity_lt P hmonic hcenter hnontrivial 1 hroot,
    polynomial_exact_order_at_root P hmonic.ne_zero 1⟩

end Transformer.Normalization

/- Flattened from Transformer.AnalyticPreparation.SequenceConvolution -/
/-
# Real analytic preparation: SequenceConvolution

Adapted from Bochao Kong's classical-complex-wpt, revision
b4a7273fe5c9752753c52e10494097569089642d:
https://github.com/BochaoKong/classical-complex-wpt
Only the existence proof and its coefficient infrastructure are copied.
The scalar field is real; no complex root or complex differentiation result
is used. Apache-2.0 license: third_party/classical-complex-wpt/LICENSE.
-/


open Filter Finset
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

namespace Transformer.AnalyticPreparation

variable {A I J : Type*} [AddCommMonoid A] [Finset.HasAntidiagonal A]

/-- Real `ℓ¹` coefficients indexed by `I`. -/
abbrev L1Coeff (I : Type*) := lp (fun _ : I ↦ ℝ) 1

namespace L1Coeff

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
lemma summable_norm {I : Type*} (f : L1Coeff I) : Summable (fun i ↦ ‖f i‖) := by
  simpa using (lp.memℓp f).summable (p := (1 : ℝ≥0∞)) (by norm_num)

end L1Coeff

namespace L1Coeff

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
lemma norm_eq_tsum_norm {I : Type*} (f : L1Coeff I) : ‖f‖ = ∑' i, ‖f i‖ := by
  simpa using lp.norm_eq_tsum_rpow (p := (1 : ℝ≥0∞)) (by norm_num) f

end L1Coeff

/-- Antidiagonal Cauchy product of two `ℓ¹` coefficient families. -/
def convolutionFun (f g : L1Coeff A) (n : A) : ℝ :=
  ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, f kl.1 * g kl.2

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
lemma summable_antidiagonal_norm_product (f g : L1Coeff A) :
    Summable (fun n : A ↦ ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, ‖f kl.1‖ * ‖g kl.2‖) := by
  apply summable_sum_mul_antidiagonal_of_summable_mul
    (A := A) (α := ℝ) (f := fun a ↦ ‖f a‖) (g := fun a ↦ ‖g a‖)
  exact (L1Coeff.summable_norm f).mul_of_nonneg (L1Coeff.summable_norm g)
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
lemma summable_norm_convolutionFun (f g : L1Coeff A) :
    Summable (fun n ↦ ‖convolutionFun f g n‖) := by
  refine (summable_antidiagonal_norm_product f g).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
  calc
    ‖convolutionFun f g n‖ ≤
        ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, ‖f kl.1 * g kl.2‖ := norm_sum_le _ _
    _ ≤ ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, ‖f kl.1‖ * ‖g kl.2‖ := by
      gcongr with kl hkl
      exact norm_mul_le _ _

/-- Antidiagonal convolution as an `ℓ¹` coefficient family. -/
def convolution (f g : L1Coeff A) : L1Coeff A :=
  ⟨convolutionFun f g, by
    apply memℓp_gen
    simpa using summable_norm_convolutionFun f g⟩

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
@[simp]
lemma convolution_apply (f g : L1Coeff A) (n : A) :
    convolution f g n = ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, f kl.1 * g kl.2 := rfl

/-- The ordinary `ℓ¹` Cauchy-product estimate.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem norm_convolution_le (f g : L1Coeff A) : ‖convolution f g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [L1Coeff.norm_eq_tsum_norm, L1Coeff.norm_eq_tsum_norm, L1Coeff.norm_eq_tsum_norm]
  have hf := L1Coeff.summable_norm f
  have hg := L1Coeff.summable_norm g
  have hprod : Summable (fun x : A × A ↦ ‖f x.1‖ * ‖g x.2‖) :=
    hf.mul_of_nonneg hg (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hant := summable_antidiagonal_norm_product f g
  have hconv := summable_norm_convolutionFun f g
  calc
    (∑' n, ‖convolution f g n‖) ≤
        ∑' n, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, ‖f kl.1‖ * ‖g kl.2‖ := by
      apply hconv.tsum_le_tsum
      · intro n
        exact calc
          ‖convolution f g n‖ ≤
              ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, ‖f kl.1 * g kl.2‖ := norm_sum_le _ _
          _ ≤ ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, ‖f kl.1‖ * ‖g kl.2‖ := by
            gcongr with kl hkl
            exact norm_mul_le _ _
      · exact hant
    _ = (∑' a, ‖f a‖) * ∑' a, ‖g a‖ := by
      symm
      exact hf.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg hprod

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
lemma convolution_add_left (f₁ f₂ g : L1Coeff A) :
    convolution (f₁ + f₂) g = convolution f₁ g + convolution f₂ g := by
  apply lp.ext
  funext n
  simp only [_root_.Transformer.AnalyticPreparation.convolution_apply, lp.coeFn_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
lemma convolution_smul_left (c : ℝ) (f g : L1Coeff A) :
    convolution (c • f) g = c • convolution f g := by
  apply lp.ext
  funext n
  simp only [_root_.Transformer.AnalyticPreparation.convolution_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
    Finset.mul_sum]

/-- Right convolution as a linear map. -/
def convolutionRightLinear (g : L1Coeff A) : L1Coeff A →ₗ[ℝ] L1Coeff A where
  toFun f := convolution f g
  map_add' f₁ f₂ := convolution_add_left f₁ f₂ g
  map_smul' c f := convolution_smul_left c f g

/-- Right convolution as a continuous linear map. -/
def convolutionRight (g : L1Coeff A) : L1Coeff A →L[ℝ] L1Coeff A :=
  (convolutionRightLinear g).mkContinuous ‖g‖ (fun f ↦ by
    change ‖convolution f g‖ ≤ ‖g‖ * ‖f‖
    simpa [mul_comm] using norm_convolution_le f g)

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
@[simp]
lemma convolutionRight_apply (g f : L1Coeff A) : convolutionRight g f = convolution f g := rfl

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem norm_convolutionRight_le (g : L1Coeff A) : ‖convolutionRight g‖ ≤ ‖g‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  change ‖convolution f g‖ ≤ ‖g‖ * ‖f‖
  simpa [mul_comm] using norm_convolution_le f g

end Transformer.AnalyticPreparation

/- Flattened from Transformer.AnalyticPreparation.SequenceEmbedding -/
/-
# Real analytic preparation: SequenceEmbedding

Adapted from Bochao Kong's classical-complex-wpt, revision
b4a7273fe5c9752753c52e10494097569089642d:
https://github.com/BochaoKong/classical-complex-wpt
Only the existence proof and its coefficient infrastructure are copied.
The scalar field is real; no complex root or complex differentiation result
is used. Apache-2.0 license: third_party/classical-complex-wpt/LICENSE.
-/


open Filter Finset
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

namespace Transformer.AnalyticPreparation

variable {A I J : Type*} [AddCommMonoid A] [Finset.HasAntidiagonal A]

namespace L1Coeff

noncomputable def embedFun (e : I ↪ J) (f : L1Coeff I) (j : J) : ℝ := by
  classical
  exact if h : ∃ i, e i = j then f h.choose else 0


/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
@[simp] lemma embedFun_apply_self (e : I ↪ J) (f : L1Coeff I) (i : I) :
    embedFun e f (e i) = f i := by
  classical
  let h : ∃ k, e k = e i := ⟨i, rfl⟩
  rw [embedFun, dif_pos h]
  have hk : e h.choose = e i := h.choose_spec
  rw [e.injective hk]


/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
lemma embedFun_apply_of_not_mem (e : I ↪ J) (f : L1Coeff I) (j : J)
    (hj : j ∉ Set.range e) : embedFun e f j = 0 := by
  classical
  rw [embedFun, dif_neg]
  simpa only [Set.mem_range] using hj


def embed (e : I ↪ J) (f : L1Coeff I) : L1Coeff J :=
  ⟨embedFun e f, by
    classical
    apply memℓp_gen
    apply (Function.Injective.summable_iff e.injective (fun j hj ↦ ?_)).mp
    · simpa [Function.comp_def] using L1Coeff.summable_norm f
    · simp [embedFun_apply_of_not_mem e f j hj]⟩


/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
@[simp] lemma embed_apply_self (e : I ↪ J) (f : L1Coeff I) (i : I) :
    embed e f (e i) = f i := embedFun_apply_self e f i


/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
lemma embed_apply_of_not_mem (e : I ↪ J) (f : L1Coeff I) (j : J)
    (hj : j ∉ Set.range e) : embed e f j = 0 := embedFun_apply_of_not_mem e f j hj

end L1Coeff

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
lemma convolution_comm (f g : L1Coeff A) : convolution f g = convolution g f := by
  apply lp.ext
  funext n
  rw [_root_.Transformer.AnalyticPreparation.convolution_apply, _root_.Transformer.AnalyticPreparation.convolution_apply]
  refine Finset.sum_bij (fun kl _ ↦ kl.swap) ?_ ?_ ?_ ?_
  · intro kl hkl
    simpa [add_comm] using hkl
  · intro kl₁ h₁ kl₂ h₂ h
    exact Prod.swap_injective h
  · intro kl hkl
    exact ⟨kl.swap, by simpa [add_comm] using hkl, by simp⟩
  · intro kl hkl
    simp [mul_comm]

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
lemma convolution_add_right (f g₁ g₂ : L1Coeff A) :
    convolution f (g₁ + g₂) = convolution f g₁ + convolution f g₂ := by
  rw [convolution_comm f, convolution_add_left, convolution_comm g₁, convolution_comm g₂]

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
lemma convolution_smul_right (c : ℝ) (f g : L1Coeff A) :
    convolution f (c • g) = c • convolution f g := by
  rw [convolution_comm f, convolution_smul_left, convolution_comm g]

/-- Right convolution depends continuously and linearly on the coefficient family. -/
def convolutionRightMap :
    L1Coeff A →L[ℝ] (L1Coeff A →L[ℝ] L1Coeff A) :=
  ({
    toFun := convolutionRight
    map_add' := by
      intro p₁ p₂
      apply ContinuousLinearMap.ext
      intro q
      exact convolution_add_right q p₁ p₂
    map_smul' := by
      intro c p
      apply ContinuousLinearMap.ext
      intro q
      exact convolution_smul_right c q p
    } : L1Coeff A →ₗ[ℝ]
      (L1Coeff A →L[ℝ] L1Coeff A)).mkContinuous 1 (by
        intro p
        simpa using norm_convolutionRight_le p)

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
@[simp] lemma convolutionRightMap_apply (p : L1Coeff A) :
    convolutionRightMap p = convolutionRight p := rfl

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem analyticAt_inverseOneAdd_apply
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (K : X →L[ℝ] (E →L[ℝ] E)) (b : X →L[ℝ] E) (x : X) (hK : ‖K x‖ < 1) :
    AnalyticAt ℝ (fun y ↦ Ring.inverse (1 + K y) (b y)) x := by
  let op : X → (E →L[ℝ] E) := fun y ↦ 1 + K y
  have hop : AnalyticAt ℝ op x := analyticAt_const.add (K.analyticAt x)
  let hneg : ‖-(K x)‖ < 1 := by simpa using hK
  let z := Units.oneSub (-(K x)) hneg
  have hz : (z : E →L[ℝ] E) = op x := by simp [z, op, sub_eq_add_neg]
  have hinvAt : AnalyticAt ℝ Ring.inverse (op x) := by
    rw [← hz]
    exact analyticAt_inverse z
  have hinv : AnalyticAt ℝ (fun y ↦ Ring.inverse (op y)) x := by
    simpa [Function.comp_def] using hinvAt.comp hop
  have happ := (ContinuousLinearMap.apply ℝ E).analyticAt_bilinear
    (b x, Ring.inverse (op x))
  have hpair := (b.analyticAt x).prod hinv
  have hcomp := AnalyticAt.comp (x := x) happ hpair
  simpa [op, Function.comp_def] using hcomp

/-- Delete the first `d` coefficients of a one-variable `ℓ¹` sequence. -/
def seqHighShift (d : ℕ) (f : L1Coeff ℕ) : L1Coeff ℕ :=
  ⟨fun n ↦ f (n + d), by
    apply memℓp_gen
    simpa [Function.comp_def] using
      (L1Coeff.summable_norm f).comp_injective (fun _ _ h ↦ Nat.add_right_cancel h)⟩

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
@[simp] lemma seqHighShift_apply (d : ℕ) (f : L1Coeff ℕ) (n : ℕ) :
    seqHighShift d f n = f (n + d) := rfl

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem norm_seqHighShift_le (d : ℕ) (f : L1Coeff ℕ) : ‖seqHighShift d f‖ ≤ ‖f‖ := by
  rw [L1Coeff.norm_eq_tsum_norm, L1Coeff.norm_eq_tsum_norm]
  apply (L1Coeff.summable_norm (seqHighShift d f)).tsum_le_tsum_of_inj (fun n ↦ n + d)
    (fun _ _ h ↦ Nat.add_right_cancel h)
  · intro n hn
    exact norm_nonneg _
  · intro n
    exact le_rfl
  · exact L1Coeff.summable_norm f

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
lemma seqHighShift_add (d : ℕ) (f g : L1Coeff ℕ) :
    seqHighShift d (f + g) = seqHighShift d f + seqHighShift d g := by
  apply lp.ext
  funext n
  rfl

end Transformer.AnalyticPreparation

/- Flattened from Transformer.AnalyticPreparation.SequenceShifts -/
/-
# Real analytic preparation: SequenceShifts

Adapted from Bochao Kong's classical-complex-wpt, revision
b4a7273fe5c9752753c52e10494097569089642d:
https://github.com/BochaoKong/classical-complex-wpt
Only the existence proof and its coefficient infrastructure are copied.
The scalar field is real; no complex root or complex differentiation result
is used. Apache-2.0 license: third_party/classical-complex-wpt/LICENSE.
-/


open Filter Finset
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

namespace Transformer.AnalyticPreparation

variable {A I J : Type*} [AddCommMonoid A] [Finset.HasAntidiagonal A]

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
lemma seqHighShift_smul (d : ℕ) (c : ℝ) (f : L1Coeff ℕ) :
    seqHighShift d (c • f) = c • seqHighShift d f := by
  apply lp.ext
  funext n
  rfl

def seqHighShiftCLM (d : ℕ) : L1Coeff ℕ →L[ℝ] L1Coeff ℕ :=
  ({
    toFun := seqHighShift d
    map_add' := seqHighShift_add d
    map_smul' := seqHighShift_smul d
    } : L1Coeff ℕ →ₗ[ℝ] L1Coeff ℕ).mkContinuous 1 (by
      intro f
      simpa using norm_seqHighShift_le d f)

def seqLowIndex (d : ℕ) : ℕ ↪ ℕ where
  toFun n := n + d
  inj' := fun _ _ h ↦ Nat.add_right_cancel h

/-- Insert `d` zero coefficients at the beginning of a one-variable sequence. -/
def seqLowShift (d : ℕ) (f : L1Coeff ℕ) : L1Coeff ℕ :=
  L1Coeff.embed (seqLowIndex d) f

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
@[simp] lemma seqLowShift_apply_add (d : ℕ) (f : L1Coeff ℕ) (n : ℕ) :
    seqLowShift d f (n + d) = f n := L1Coeff.embed_apply_self (seqLowIndex d) f n

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
lemma seqLowShift_apply_of_lt (d : ℕ) (f : L1Coeff ℕ) {n : ℕ} (hn : n < d) :
    seqLowShift d f n = 0 := by
  apply L1Coeff.embed_apply_of_not_mem
  rintro ⟨m, hm⟩
  change m + d = n at hm
  omega

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
lemma seqLowShift_apply_of_le (d : ℕ) (f : L1Coeff ℕ) {n : ℕ} (hn : d ≤ n) :
    seqLowShift d f n = f (n - d) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hsub : d + m - d = m := Nat.add_sub_cancel_left d m
  rw [hsub]
  simpa only [Nat.add_comm] using seqLowShift_apply_add d f m

/-- Keep precisely the coefficients below degree `d`. -/
def seqLowCut (d : ℕ) (f : L1Coeff ℕ) : L1Coeff ℕ :=
  ⟨fun n ↦ if n < d then f n else 0, by
    apply memℓp_gen
    have hs : Summable (fun n : ℕ ↦ ‖if n < d then f n else 0‖) :=
      (L1Coeff.summable_norm f).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) (fun n ↦ by split_ifs <;> simp)
    simpa using hs⟩

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
@[simp] lemma seqLowCut_apply_of_lt (d : ℕ) (f : L1Coeff ℕ) {n : ℕ} (hn : n < d) :
    seqLowCut d f n = f n := by simp [seqLowCut, hn]

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
@[simp] lemma seqLowCut_apply_of_le (d : ℕ) (f : L1Coeff ℕ) {n : ℕ} (hn : d ≤ n) :
    seqLowCut d f n = 0 := by simp [seqLowCut, Nat.not_lt.mpr hn]

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem norm_seqLowCut_le (d : ℕ) (f : L1Coeff ℕ) : ‖seqLowCut d f‖ ≤ ‖f‖ := by
  rw [L1Coeff.norm_eq_tsum_norm, L1Coeff.norm_eq_tsum_norm]
  apply (L1Coeff.summable_norm (seqLowCut d f)).tsum_le_tsum
  · intro n
    change ‖if n < d then f n else 0‖ ≤ ‖f n‖
    split_ifs <;> simp
  · exact L1Coeff.summable_norm f

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
lemma seqLowCut_add (d : ℕ) (f g : L1Coeff ℕ) :
    seqLowCut d (f + g) = seqLowCut d f + seqLowCut d g := by
  apply lp.ext
  funext n
  simp only [seqLowCut, lp.coeFn_add, Pi.add_apply]
  split_ifs <;> simp

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
lemma seqLowCut_smul (d : ℕ) (c : ℝ) (f : L1Coeff ℕ) :
    seqLowCut d (c • f) = c • seqLowCut d f := by
  apply lp.ext
  funext n
  simp only [seqLowCut, lp.coeFn_smul, Pi.smul_apply]
  split_ifs <;> simp

def seqLowCutCLM (d : ℕ) : L1Coeff ℕ →L[ℝ] L1Coeff ℕ :=
  ({
    toFun := seqLowCut d
    map_add' := seqLowCut_add d
    map_smul' := seqLowCut_smul d
    } : L1Coeff ℕ →ₗ[ℝ] L1Coeff ℕ).mkContinuous 1 (by
      intro f
      simpa using norm_seqLowCut_le d f)

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
@[simp] theorem seqHighShift_seqLowCut (d : ℕ) (f : L1Coeff ℕ) :
    seqHighShift d (seqLowCut d f) = 0 := by
  apply lp.ext
  funext n
  rw [seqHighShift_apply, seqLowCut_apply_of_le d f (by omega)]
  rfl

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem seqLowShift_highShift_add_lowCut (d : ℕ) (f : L1Coeff ℕ) :
    seqLowShift d (seqHighShift d f) + seqLowCut d f = f := by
  apply lp.ext
  funext n
  by_cases hn : n < d
  · simp [seqLowShift_apply_of_lt d _ hn, seqLowCut_apply_of_lt d _ hn]
  · change seqLowShift d (seqHighShift d f) n + seqLowCut d f n = f n
    rw [seqLowCut_apply_of_le d f (Nat.le_of_not_gt hn), add_zero]
    rw [seqLowShift_apply_of_le d _ (Nat.le_of_not_gt hn)]
    simp [Nat.sub_add_cancel (Nat.le_of_not_gt hn)]

/-- The high-shifted convolution perturbation `S_d C_p` on `ℓ¹(ℕ)`. -/
def seqDivisionPerturbation (d : ℕ) (p : L1Coeff ℕ) : L1Coeff ℕ →L[ℝ] L1Coeff ℕ :=
  seqHighShiftCLM d ∘L convolutionRight p

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
@[simp] lemma seqDivisionPerturbation_apply (d : ℕ) (p q : L1Coeff ℕ) :
    seqDivisionPerturbation d p q = seqHighShift d (convolution q p) := rfl

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem norm_seqDivisionPerturbation_le (d : ℕ) (p : L1Coeff ℕ) :
    ‖seqDivisionPerturbation d p‖ ≤ ‖p‖ := by
  calc
    ‖seqDivisionPerturbation d p‖ ≤ ‖seqHighShiftCLM d‖ * ‖convolutionRight p‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖p‖ := by
      apply mul_le_mul
      · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro f
        change ‖seqHighShift d f‖ ≤ 1 * ‖f‖
        simpa using norm_seqHighShift_le d f
      · exact norm_convolutionRight_le p
      · exact norm_nonneg _
      · exact zero_le_one
    _ = ‖p‖ := one_mul _

end Transformer.AnalyticPreparation

/- Flattened from Transformer.AnalyticPreparation.SequenceOperators -/
/-
# Real analytic preparation: SequenceOperators

Adapted from Bochao Kong's classical-complex-wpt, revision
b4a7273fe5c9752753c52e10494097569089642d:
https://github.com/BochaoKong/classical-complex-wpt
Only the existence proof and its coefficient infrastructure are copied.
The scalar field is real; no complex root or complex differentiation result
is used. Apache-2.0 license: third_party/classical-complex-wpt/LICENSE.
-/


open Filter Finset
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

namespace Transformer.AnalyticPreparation

variable {A I J : Type*} [AddCommMonoid A] [Finset.HasAntidiagonal A]

def seqDivisionPerturbationMap (d : ℕ) :
    L1Coeff ℕ →L[ℝ] (L1Coeff ℕ →L[ℝ] L1Coeff ℕ) :=
  ({
    toFun := seqDivisionPerturbation d
    map_add' := by
      intro p₁ p₂
      apply ContinuousLinearMap.ext
      intro q
      change seqHighShift d (convolution q (p₁ + p₂)) =
        seqHighShift d (convolution q p₁) + seqHighShift d (convolution q p₂)
      rw [convolution_add_right, seqHighShift_add]
    map_smul' := by
      intro c p
      apply ContinuousLinearMap.ext
      intro q
      change seqHighShift d (convolution q (c • p)) = c • seqHighShift d (convolution q p)
      rw [convolution_smul_right, seqHighShift_smul]
    } : L1Coeff ℕ →ₗ[ℝ] (L1Coeff ℕ →L[ℝ] L1Coeff ℕ)).mkContinuous 1 (by
      intro p
      simpa using norm_seqDivisionPerturbation_le d p)

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
@[simp] lemma seqDivisionPerturbationMap_apply (d : ℕ) (p : L1Coeff ℕ) :
    seqDivisionPerturbationMap d p = seqDivisionPerturbation d p := rfl

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
lemma norm_neg_seqDivisionPerturbation_lt_one (d : ℕ) (p : L1Coeff ℕ)
    (hp : ‖p‖ < 1) : ‖-(seqDivisionPerturbation d p)‖ < 1 := by
  rw [norm_neg]
  exact lt_of_le_of_lt (norm_seqDivisionPerturbation_le d p) hp

noncomputable def seqDivisionInverse (d : ℕ) (p : L1Coeff ℕ) (hp : ‖p‖ < 1) :
    L1Coeff ℕ →L[ℝ] L1Coeff ℕ :=
  ↑((Units.oneSub (-(seqDivisionPerturbation d p))
    (norm_neg_seqDivisionPerturbation_lt_one d p hp))⁻¹)

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem seqDivisionInverse_right (d : ℕ) (p : L1Coeff ℕ) (hp : ‖p‖ < 1)
    (b : L1Coeff ℕ) :
    seqDivisionInverse d p hp b +
      seqHighShift d (convolution (seqDivisionInverse d p hp b) p) = b := by
  let T := -(seqDivisionPerturbation d p)
  let hT : ‖T‖ < 1 := norm_neg_seqDivisionPerturbation_lt_one d p hp
  have h := congrArg (fun L : L1Coeff ℕ →L[ℝ] L1Coeff ℕ ↦ L b)
    (Units.mul_inv (Units.oneSub T hT))
  simpa [seqDivisionInverse, T, hT, seqDivisionPerturbation_apply,
    sub_eq_add_neg] using h

noncomputable def seqDivisionQuotient (d : ℕ) (p : L1Coeff ℕ) (hp : ‖p‖ < 1)
    (f : L1Coeff ℕ) : L1Coeff ℕ :=
  seqDivisionInverse d p hp (seqHighShift d f)

noncomputable def seqDivisionRemainder (d : ℕ) (p : L1Coeff ℕ) (hp : ‖p‖ < 1)
    (f : L1Coeff ℕ) : L1Coeff ℕ :=
  seqLowCut d (f - convolution (seqDivisionQuotient d p hp f) p)

def seqDivisionOperatorInput (d : ℕ) :
    (L1Coeff ℕ × L1Coeff ℕ) →L[ℝ] (L1Coeff ℕ →L[ℝ] L1Coeff ℕ) :=
  seqDivisionPerturbationMap d ∘L
    ContinuousLinearMap.fst ℝ (L1Coeff ℕ) (L1Coeff ℕ)

def seqDivisionRhsInput (d : ℕ) :
    (L1Coeff ℕ × L1Coeff ℕ) →L[ℝ] L1Coeff ℕ :=
  seqHighShiftCLM d ∘L ContinuousLinearMap.snd ℝ (L1Coeff ℕ) (L1Coeff ℕ)

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
@[simp] lemma seqDivisionOperatorInput_apply (d : ℕ) (pf : L1Coeff ℕ × L1Coeff ℕ) :
    seqDivisionOperatorInput d pf = seqDivisionPerturbation d pf.1 := rfl

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
@[simp] lemma seqDivisionRhsInput_apply (d : ℕ) (pf : L1Coeff ℕ × L1Coeff ℕ) :
    seqDivisionRhsInput d pf = seqHighShift d pf.2 := rfl

/-- Proof-independent quotient, jointly analytic on the open set `‖p‖ < 1`. -/
noncomputable def seqDivisionQuotientGlobal (d : ℕ) (pf : L1Coeff ℕ × L1Coeff ℕ) :
    L1Coeff ℕ :=
  Ring.inverse (1 + seqDivisionOperatorInput d pf) (seqDivisionRhsInput d pf)

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem seqDivisionQuotientGlobal_eq (d : ℕ) (p f : L1Coeff ℕ) (hp : ‖p‖ < 1) :
    seqDivisionQuotientGlobal d (p,f) = seqDivisionQuotient d p hp f := by
  let K := seqDivisionPerturbation d p
  let hK : ‖-K‖ < 1 := norm_neg_seqDivisionPerturbation_lt_one d p hp
  have hinv : Ring.inverse (1 + K) = ↑((Units.oneSub (-K) hK)⁻¹) := by
    rw [show 1 + K = 1 - (-K) by abel]
    exact NormedRing.inverse_one_sub (-K) hK
  change Ring.inverse (1 + K) (seqHighShift d f) =
    (↑((Units.oneSub (-K) hK)⁻¹) : L1Coeff ℕ →L[ℝ] L1Coeff ℕ) (seqHighShift d f)
  rw [hinv]

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem analyticAt_seqDivisionQuotientGlobal (d : ℕ)
    (pf : L1Coeff ℕ × L1Coeff ℕ) (hp : ‖pf.1‖ < 1) :
    AnalyticAt ℝ (seqDivisionQuotientGlobal d) pf := by
  have hK : ‖seqDivisionOperatorInput d pf‖ < 1 :=
    lt_of_le_of_lt (norm_seqDivisionPerturbation_le d pf.1) hp
  exact analyticAt_inverseOneAdd_apply
    (seqDivisionOperatorInput d) (seqDivisionRhsInput d) pf hK

/-- Proof-independent remainder, jointly analytic wherever the divisor tail has norm below one. -/
noncomputable def seqDivisionRemainderGlobal (d : ℕ) (pf : L1Coeff ℕ × L1Coeff ℕ) :
    L1Coeff ℕ :=
  seqLowCut d (pf.2 - convolution (seqDivisionQuotientGlobal d pf) pf.1)

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem seqDivisionRemainderGlobal_eq (d : ℕ) (p f : L1Coeff ℕ) (hp : ‖p‖ < 1) :
    seqDivisionRemainderGlobal d (p,f) = seqDivisionRemainder d p hp f := by
  simp only [seqDivisionRemainderGlobal, seqDivisionRemainder]
  rw [seqDivisionQuotientGlobal_eq d p f hp]

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem analyticAt_seqDivisionRemainderGlobal (d : ℕ)
    (pf : L1Coeff ℕ × L1Coeff ℕ) (hp : ‖pf.1‖ < 1) :
    AnalyticAt ℝ (seqDivisionRemainderGlobal d) pf := by
  have hq := analyticAt_seqDivisionQuotientGlobal d pf hp
  have happ := (convolutionRightMap (A := ℕ)).analyticAt_bilinear
    (pf.1, seqDivisionQuotientGlobal d pf)
  have hconv : AnalyticAt ℝ
      (fun x : L1Coeff ℕ × L1Coeff ℕ ↦
        convolution (seqDivisionQuotientGlobal d x) x.1) pf := by
    have hpair := (analyticAt_fst (𝕜 := ℝ)).prod hq
    simpa [Function.comp_def] using AnalyticAt.comp (x := pf) happ hpair
  have hdiff : AnalyticAt ℝ
      (fun x : L1Coeff ℕ × L1Coeff ℕ ↦
        x.2 - convolution (seqDivisionQuotientGlobal d x) x.1) pf :=
    (analyticAt_snd (𝕜 := ℝ)).sub hconv
  have hout := (seqLowCutCLM d).analyticAt
    (pf.2 - convolution (seqDivisionQuotientGlobal d pf) pf.1)
  change AnalyticAt ℝ (fun x : L1Coeff ℕ × L1Coeff ℕ ↦
    seqLowCut d (x.2 - convolution (seqDivisionQuotientGlobal d x) x.1)) pf
  have hcomp := AnalyticAt.comp (x := pf) hout hdiff
  simpa [seqLowCutCLM, Function.comp_def] using hcomp

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem seqDivisionQuotient_equation (d : ℕ) (p : L1Coeff ℕ) (hp : ‖p‖ < 1)
    (f : L1Coeff ℕ) :
    seqDivisionQuotient d p hp f +
      seqHighShift d (convolution (seqDivisionQuotient d p hp f) p) =
        seqHighShift d f := by
  exact seqDivisionInverse_right d p hp (seqHighShift d f)

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
@[simp] theorem seqHighShift_divisionRemainder (d : ℕ) (p : L1Coeff ℕ)
    (hp : ‖p‖ < 1) (f : L1Coeff ℕ) :
    seqHighShift d (seqDivisionRemainder d p hp f) = 0 :=
  seqHighShift_seqLowCut d _

end Transformer.AnalyticPreparation

/- Flattened from Transformer.AnalyticPreparation.SequenceDivision -/
/-
# Real analytic preparation: SequenceDivision

Adapted from Bochao Kong's classical-complex-wpt, revision
b4a7273fe5c9752753c52e10494097569089642d:
https://github.com/BochaoKong/classical-complex-wpt
Only the existence proof and its coefficient infrastructure are copied.
The scalar field is real; no complex root or complex differentiation result
is used. Apache-2.0 license: third_party/classical-complex-wpt/LICENSE.
-/


open Filter Finset
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

namespace Transformer.AnalyticPreparation

variable {A I J : Type*} [AddCommMonoid A] [Finset.HasAntidiagonal A]

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem seqDivision_factorization (d : ℕ) (p : L1Coeff ℕ) (hp : ‖p‖ < 1)
    (f : L1Coeff ℕ) :
    f = seqLowShift d (seqDivisionQuotient d p hp f) +
      convolution (seqDivisionQuotient d p hp f) p + seqDivisionRemainder d p hp f := by
  let q := seqDivisionQuotient d p hp f
  have hq := seqDivisionQuotient_equation d p hp f
  have hhigh : seqHighShift d (f - convolution q p) = q := by
    change seqHighShiftCLM d (f - convolution q p) = q
    rw [map_sub]
    change seqHighShift d f - seqHighShift d (convolution q p) = q
    rw [← hq]
    abel
  have hdec := seqLowShift_highShift_add_lowCut d (f - convolution q p)
  rw [hhigh] at hdec
  change f = seqLowShift d q + convolution q p + seqLowCut d (f - convolution q p)
  calc
    f = (f - convolution q p) + convolution q p := by abel
    _ = (seqLowShift d q + seqLowCut d (f - convolution q p)) + convolution q p :=
      congrArg (fun x ↦ x + convolution q p) hdec.symm
    _ = seqLowShift d q + convolution q p + seqLowCut d (f - convolution q p) := by abel

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem seqDivisionGlobal_factorization (d : ℕ) (p f : L1Coeff ℕ) (hp : ‖p‖ < 1) :
    f = seqLowShift d (seqDivisionQuotientGlobal d (p,f)) +
      convolution (seqDivisionQuotientGlobal d (p,f)) p +
        seqDivisionRemainderGlobal d (p,f) := by
  rw [seqDivisionQuotientGlobal_eq d p f hp, seqDivisionRemainderGlobal_eq d p f hp]
  exact seqDivision_factorization d p hp f

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
@[simp] theorem seqHighShift_divisionRemainderGlobal (d : ℕ) (p f : L1Coeff ℕ)
    (hp : ‖p‖ < 1) :
    seqHighShift d (seqDivisionRemainderGlobal d (p,f)) = 0 := by
  rw [seqDivisionRemainderGlobal_eq d p f hp]
  exact seqHighShift_divisionRemainder d p hp f

end Transformer.AnalyticPreparation

/- Flattened from Transformer.AnalyticPreparation.DirectionalCoefficients -/
/-
# Real analytic preparation: DirectionalCoefficients

Adapted from Bochao Kong's classical-complex-wpt, revision
b4a7273fe5c9752753c52e10494097569089642d:
https://github.com/BochaoKong/classical-complex-wpt
Only the existence proof and its coefficient infrastructure are copied.
The scalar field is real; no complex root or complex differentiation result
is used. Apache-2.0 license: third_party/classical-complex-wpt/LICENSE.
-/


open Filter Finset
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

namespace Transformer.AnalyticPreparation

variable {A I J : Type*} [AddCommMonoid A] [Finset.HasAntidiagonal A]

/-- Continuous-linear inclusion of the distinguished real axis. -/
noncomputable def lastAxis (n : ℕ) : ℝ →L[ℝ] Ambient n :=
  ContinuousLinearMap.inr ℝ (Base n) ℝ

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
@[simp]
theorem lastAxis_apply (n : ℕ) (w : ℝ) : lastAxis n w = (0, w) := rfl

/-- The unit vector in the distinguished real direction. -/
def lastDirection (n : ℕ) : Ambient n := (0, 1)

/-- The `k`-th (factorial-normalized) distinguished-variable Taylor coefficient at `(z, 0)`. -/
noncomputable def lastTaylorCoefficient {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (k : ℕ) (z : Base n) : ℝ :=
  p.changeOrigin (z, 0) k (fun _ ↦ lastDirection n)

/-- At the base origin, changing origin leaves the diagonal distinguished coefficient unchanged.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem lastTaylorCoefficient_zero {n k : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) :
    lastTaylorCoefficient p k 0 = p k (fun _ ↦ lastDirection n) := by
  classical
  unfold lastTaylorCoefficient FormalMultilinearSeries.changeOrigin
  rw [FormalMultilinearSeries.sum, tsum_eq_single 0]
  · simp only [FormalMultilinearSeries.changeOriginSeries]
    rw [Finset.sum_eq_single ⟨∅, by simp⟩]
    · exact FormalMultilinearSeries.changeOriginSeriesTerm_apply p k 0 ∅ (by simp)
        (0 : Ambient n) (lastDirection n)
    · intro b _ hb
      exact (hb (Subtype.ext (Finset.card_eq_zero.mp b.property))).elim
    · simp
  · intro b hb
    cases b with
    | zero => exact (hb rfl).elim
    | succ b =>
      apply ContinuousMultilinearMap.map_coord_zero _ (0 : Fin (b + 1))
      rfl

/--
The moving coefficient at the base origin is the usual factorial-normalized
iterated derivative of the distinguished slice.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem factorial_smul_lastTaylorCoefficient_zero {n k : ℕ} {f : Ambient n → ℝ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ)
    (hp : HasFPowerSeriesAt f p 0) :
    k.factorial • lastTaylorCoefficient p k 0 =
      iteratedDeriv k (lastSlice f) 0 := by
  have hpa0 : HasFPowerSeriesAt (fun w : ℝ ↦ f ((0 : Base n), w))
      (p.compContinuousLinearMap (lastAxis n)) 0 := by
    simpa [lastAxis, Function.comp_def] using
      hp.compContinuousLinearMap (u := lastAxis n) (x := (0 : ℝ))
  have hpa : HasFPowerSeriesAt (lastSlice f)
      (p.compContinuousLinearMap (lastAxis n)) 0 := by
    change HasFPowerSeriesAt (fun w : ℝ ↦ f ((0 : Base n), w))
      (p.compContinuousLinearMap (lastAxis n)) 0
    exact hpa0
  have hc := hpa.analyticAt.hasFPowerSeriesAt
  have heq := hpa.eq_formalMultilinearSeries hc
  have hcoeff := congrArg
    (fun q : FormalMultilinearSeries ℝ ℝ ℝ ↦ q k (fun _ ↦ (1 : ℝ))) heq
  have hcoeff' : p k (fun _ ↦ lastDirection n) =
      iteratedDeriv k (lastSlice f) 0 / k.factorial := by
    simpa [lastAxis, lastDirection, FormalMultilinearSeries.compContinuousLinearMap,
      FormalMultilinearSeries.ofScalars] using hcoeff
  rw [lastTaylorCoefficient_zero, hcoeff', nsmul_eq_mul]
  have hfact : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  exact mul_div_cancel₀ _ hfact

/-- Vanishing of a directional Taylor coefficient is equivalent to vanishing of the derivative.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem lastTaylorCoefficient_zero_iff_iteratedDeriv_zero {n k : ℕ} {f : Ambient n → ℝ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ)
    (hp : HasFPowerSeriesAt f p 0) :
    lastTaylorCoefficient p k 0 = 0 ↔ iteratedDeriv k (lastSlice f) 0 = 0 := by
  rw [← factorial_smul_lastTaylorCoefficient_zero p hp]
  simp [nsmul_eq_mul, Nat.factorial_ne_zero]

/-- The public exact-order condition is exactly the first-nonzero-coefficient condition.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem exactOrderInLastVariable_iff_lastTaylorCoefficients {n d : ℕ} {f : Ambient n → ℝ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ)
    (hp : HasFPowerSeriesAt f p 0) :
    ExactOrderInLastVariable f d ↔
      (∀ k < d, lastTaylorCoefficient p k 0 = 0) ∧
        lastTaylorCoefficient p d 0 ≠ 0 := by
  constructor
  · rintro ⟨hlow, htop⟩
    refine ⟨fun k hk ↦
      (lastTaylorCoefficient_zero_iff_iteratedDeriv_zero p hp).mpr (hlow k hk), ?_⟩
    intro hzero
    exact htop ((lastTaylorCoefficient_zero_iff_iteratedDeriv_zero p hp).mp hzero)
  · rintro ⟨hlow, htop⟩
    refine ⟨fun k hk ↦
      (lastTaylorCoefficient_zero_iff_iteratedDeriv_zero p hp).mp (hlow k hk), ?_⟩
    intro hzero
    exact htop ((lastTaylorCoefficient_zero_iff_iteratedDeriv_zero p hp).mpr hzero)

end Transformer.AnalyticPreparation

/- Flattened from Transformer.AnalyticPreparation.MovingCoefficients -/
/-
# Real analytic preparation: MovingCoefficients

Adapted from Bochao Kong's classical-complex-wpt, revision
b4a7273fe5c9752753c52e10494097569089642d:
https://github.com/BochaoKong/classical-complex-wpt
Only the existence proof and its coefficient infrastructure are copied.
The scalar field is real; no complex root or complex differentiation result
is used. Apache-2.0 license: third_party/classical-complex-wpt/LICENSE.
-/


open Filter Finset
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

namespace Transformer.AnalyticPreparation

variable {A I J : Type*} [AddCommMonoid A] [Finset.HasAntidiagonal A]

noncomputable abbrev WeightedSeq := lp (fun _ : ℕ ↦ ℝ) 1

noncomputable def baseInclusion (n : ℕ) : Base n →L[ℝ] Ambient n :=
  ContinuousLinearMap.inl ℝ (Base n) ℝ

noncomputable def evalLast (n k : ℕ) :
    ((Ambient n)[×k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ Ambient n) ℝ
    (fun _ ↦ lastDirection n)

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
@[simp] theorem norm_lastDirection (n : ℕ) : ‖lastDirection n‖ = 1 := by
  simp [lastDirection]

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
@[simp] theorem baseInclusion_apply (n : ℕ) (z : Base n) :
    baseInclusion n z = (z, 0) := rfl

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem norm_baseInclusion_le (n : ℕ) : ‖baseInclusion n‖ ≤ 1 := by
  exact ContinuousLinearMap.opNorm_le_bound (baseInclusion n) (by norm_num) (fun z ↦ by
    simp [baseInclusion])

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem norm_evalLast_le (n k : ℕ) : ‖evalLast n k‖ ≤ 1 := by
  exact ContinuousLinearMap.opNorm_le_bound (evalLast n k) (by norm_num) (fun q ↦ by
    simpa [evalLast, norm_lastDirection] using
      q.le_opNorm (fun _ ↦ lastDirection n))

noncomputable def lastCoefficientSeries {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (k : ℕ) :
    FormalMultilinearSeries ℝ (Base n) ℝ :=
  (evalLast n k).compFormalMultilinearSeries
    ((p.changeOriginSeries k).compContinuousLinearMap (baseInclusion n))

noncomputable def weightedSingleCLM (r : ℝ≥0) (k : ℕ) :
    ℝ →L[ℝ] WeightedSeq :=
  (lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 1 k).comp
    ((r : ℝ) ^ k • ContinuousLinearMap.id ℝ ℝ)

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
@[simp] theorem weightedSingleCLM_apply (r : ℝ≥0) (k : ℕ) (z : ℝ) :
    weightedSingleCLM r k z = lp.single 1 k ((r : ℝ) ^ k * z) := by
  rfl

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem norm_weightedSingleCLM_le (r : ℝ≥0) (k : ℕ) :
    ‖weightedSingleCLM r k‖ ≤ (r : ℝ) ^ k := by
  exact ContinuousLinearMap.opNorm_le_bound (weightedSingleCLM r k)
    (pow_nonneg r.coe_nonneg k) (fun z ↦ by
      rw [weightedSingleCLM_apply, lp.norm_single (by norm_num), norm_mul, norm_pow,
        Real.norm_of_nonneg r.coe_nonneg])

noncomputable def weightedCoordinateSeries {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0) (k : ℕ) :
    FormalMultilinearSeries ℝ (Base n) WeightedSeq :=
  (weightedSingleCLM r k).compFormalMultilinearSeries (lastCoefficientSeries p k)

noncomputable def weightedCoefficientSeries {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0) :
    FormalMultilinearSeries ℝ (Base n) WeightedSeq :=
  fun l ↦ ∑' k : ℕ, weightedCoordinateSeries p r k l

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem norm_lastCoefficientSeries_le {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (k l : ℕ) :
    ‖lastCoefficientSeries p k l‖ ≤ ‖p.changeOriginSeries k l‖ := by
  unfold lastCoefficientSeries
  rw [ContinuousLinearMap.compFormalMultilinearSeries_apply]
  have hpre :
      ‖((p.changeOriginSeries k).compContinuousLinearMap (baseInclusion n)) l‖ ≤
        ‖p.changeOriginSeries k l‖ := by
    calc
      _ ≤ ‖p.changeOriginSeries k l‖ * ‖baseInclusion n‖ ^ l :=
        (p.changeOriginSeries k).norm_compContinuousLinearMap_le (baseInclusion n) l
      _ ≤ ‖p.changeOriginSeries k l‖ * 1 ^ l := by
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg (baseInclusion n)) (norm_baseInclusion_le n) l)
          (norm_nonneg (p.changeOriginSeries k l))
      _ = ‖p.changeOriginSeries k l‖ := by simp
  calc
    ‖(evalLast n k).compContinuousMultilinearMap
        (((p.changeOriginSeries k).compContinuousLinearMap (baseInclusion n)) l)‖ ≤
        ‖evalLast n k‖ *
          ‖((p.changeOriginSeries k).compContinuousLinearMap (baseInclusion n)) l‖ :=
      ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ 1 * ‖p.changeOriginSeries k l‖ :=
      mul_le_mul (norm_evalLast_le n k) hpre
        (norm_nonneg (((p.changeOriginSeries k).compContinuousLinearMap
          (baseInclusion n)) l)) (by norm_num)
    _ = ‖p.changeOriginSeries k l‖ := one_mul _

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem norm_weightedCoordinateSeries_le {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0) (k l : ℕ) :
    ‖weightedCoordinateSeries p r k l‖ ≤
      (r : ℝ) ^ k * ‖p.changeOriginSeries k l‖ := by
  unfold weightedCoordinateSeries
  rw [ContinuousLinearMap.compFormalMultilinearSeries_apply]
  calc
    ‖(weightedSingleCLM r k).compContinuousMultilinearMap
        (lastCoefficientSeries p k l)‖ ≤
        ‖weightedSingleCLM r k‖ * ‖lastCoefficientSeries p k l‖ :=
      ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ (r : ℝ) ^ k * ‖p.changeOriginSeries k l‖ :=
      mul_le_mul (norm_weightedSingleCLM_le r k) (norm_lastCoefficientSeries_le p k l)
        (norm_nonneg _) (pow_nonneg r.coe_nonneg k)

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem nnnorm_weightedCoordinateSeries_le {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0) (k l : ℕ) :
    ‖weightedCoordinateSeries p r k l‖₊ ≤
      ‖p.changeOriginSeries k l‖₊ * r ^ k := by
  apply NNReal.coe_le_coe.mp
  push_cast
  simpa [mul_comm] using norm_weightedCoordinateSeries_le p r k l

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
@[simp] theorem weightedCoordinateSeries_apply {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0) (k l : ℕ)
    (v : Fin l → Base n) :
    weightedCoordinateSeries p r k l v =
      lp.single 1 k ((r : ℝ) ^ k *
        (p.changeOriginSeries k l) (fun i ↦ baseInclusion n (v i))
          (fun _ ↦ lastDirection n)) := by
  rfl

end Transformer.AnalyticPreparation

/- Flattened from Transformer.AnalyticPreparation.CoefficientMajorants -/
/-
# Real analytic preparation: CoefficientMajorants

Adapted from Bochao Kong's classical-complex-wpt, revision
b4a7273fe5c9752753c52e10494097569089642d:
https://github.com/BochaoKong/classical-complex-wpt
Only the existence proof and its coefficient infrastructure are copied.
The scalar field is real; no complex root or complex differentiation result
is used. Apache-2.0 license: third_party/classical-complex-wpt/LICENSE.
-/


open Filter Finset
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

namespace Transformer.AnalyticPreparation

variable {A I J : Type*} [AddCommMonoid A] [Finset.HasAntidiagonal A]

/-- The ordinary (Archimedean) majorant needed to sum the weighted coordinate
series.  This is extracted from Mathlib's `changeOriginSeries_summable_aux₁`;
no ultrametric inequality is used.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem summable_nnnorm_changeOriginSeries_mul_pow {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (hr : (r : ℝ≥0∞) < p.radius) (l : ℕ) :
    Summable (fun k : ℕ ↦ ‖p.changeOriginSeries k l‖₊ * r ^ k) := by
  rcases ENNReal.lt_iff_exists_add_pos_lt.1 hr with ⟨s, hs, hrs⟩
  have hsr : (s + r : ℝ≥0∞) < p.radius := by simpa [add_comm] using hrs
  let I := Σ k : ℕ, {t : Finset (Fin (k + l)) // t.card = l}
  let J := Σ k m : ℕ, {t : Finset (Fin (k + m)) // t.card = m}
  let e : I → J := fun q ↦ ⟨q.1, l, q.2⟩
  have he : Function.Injective e := by
    rintro ⟨k, t⟩ ⟨k', t'⟩ h
    dsimp only [e] at h
    cases h
    rfl
  have hbig : Summable (fun q : J ↦
      ‖p (q.1 + q.2.1)‖₊ * s ^ q.2.1 * r ^ q.1) :=
    p.changeOriginSeries_summable_aux₁ hsr
  have hfixedS : Summable (fun q : I ↦
      ‖p (q.1 + l)‖₊ * s ^ l * r ^ q.1) := by
    simpa [Function.comp_def, e] using NNReal.summable_comp_injective hbig he
  have hspow : s ^ l ≠ 0 := pow_ne_zero l hs.ne'
  have hfixed : Summable (fun q : I ↦ ‖p (q.1 + l)‖₊ * r ^ q.1) := by
    simpa [mul_assoc, mul_left_comm, mul_comm, hspow] using
      hfixedS.mul_right (s ^ l)⁻¹
  have houter : Summable (fun k : ℕ ↦
      ∑' t : {t : Finset (Fin (k + l)) // t.card = l},
        ‖p (k + l)‖₊ * r ^ k) :=
    (NNReal.summable_sigma.1 hfixed).2
  refine NNReal.summable_of_le (fun k ↦ ?_) houter
  calc
    ‖p.changeOriginSeries k l‖₊ * r ^ k ≤
        (∑' _ : {t : Finset (Fin (k + l)) // t.card = l}, ‖p (k + l)‖₊) * r ^ k := by
      gcongr
      exact p.nnnorm_changeOriginSeries_le_tsum k l
    _ = ∑' _ : {t : Finset (Fin (k + l)) // t.card = l},
        ‖p (k + l)‖₊ * r ^ k := by rw [NNReal.tsum_mul_right]

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem summable_weightedCoordinateSeries {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (hr : (r : ℝ≥0∞) < p.radius) (l : ℕ) :
    Summable (fun k : ℕ ↦ weightedCoordinateSeries p r k l) := by
  refine Summable.of_nnnorm_bounded
    (summable_nnnorm_changeOriginSeries_mul_pow p r hr l) (fun k ↦ ?_)
  exact nnnorm_weightedCoordinateSeries_le p r k l

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem summable_nnnorm_weightedCoordinateSeries {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (hr : (r : ℝ≥0∞) < p.radius) (l : ℕ) :
    Summable (fun k : ℕ ↦ ‖weightedCoordinateSeries p r k l‖₊) := by
  refine NNReal.summable_of_le (fun k ↦ ?_)
    (summable_nnnorm_changeOriginSeries_mul_pow p r hr l)
  exact nnnorm_weightedCoordinateSeries_le p r k l

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem nnnorm_weightedCoefficientSeries_le {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (hr : (r : ℝ≥0∞) < p.radius) (l : ℕ) :
    ‖weightedCoefficientSeries p r l‖₊ ≤
      ∑' k : ℕ, ‖p.changeOriginSeries k l‖₊ * r ^ k := by
  unfold weightedCoefficientSeries
  calc
    ‖∑' k : ℕ, weightedCoordinateSeries p r k l‖₊ ≤
        ∑' k : ℕ, ‖weightedCoordinateSeries p r k l‖₊ :=
      nnnorm_tsum_le (summable_nnnorm_weightedCoordinateSeries p r hr l)
    _ ≤ ∑' k : ℕ, ‖p.changeOriginSeries k l‖₊ * r ^ k := by
      apply Summable.tsum_le_tsum
      · intro k
        exact nnnorm_weightedCoordinateSeries_le p r k l
      · exact summable_nnnorm_weightedCoordinateSeries p r hr l
      · exact summable_nnnorm_changeOriginSeries_mul_pow p r hr l

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem weightedCoefficientSeries_apply {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (hr : (r : ℝ≥0∞) < p.radius) (l : ℕ) (v : Fin l → Base n) (j : ℕ) :
    weightedCoefficientSeries p r l v j =
      (r : ℝ) ^ j * (p.changeOriginSeries j l)
        (fun i ↦ baseInclusion n (v i)) (fun _ ↦ lastDirection n) := by
  let ev : ((Base n)[×l]→L[ℝ] WeightedSeq) →L[ℝ] ℝ :=
    (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 j).comp
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin l ↦ Base n) WeightedSeq v)
  have hsum := (summable_weightedCoordinateSeries p r hr l).hasSum.mapL ev
  change ev (∑' k : ℕ, weightedCoordinateSeries p r k l) = _
  rw [← hsum.tsum_eq]
  change (∑' k : ℕ, (lp.single 1 k ((r : ℝ) ^ k *
    (p.changeOriginSeries k l) (fun i ↦ baseInclusion n (v i))
      (fun _ ↦ lastDirection n)) : WeightedSeq) j) = _
  rw [tsum_eq_single j]
  · exact Pi.single_eq_same _ _
  · intro k hkj
    exact Pi.single_eq_of_ne' hkj _

end Transformer.AnalyticPreparation

/- Flattened from Transformer.AnalyticPreparation.CoefficientConvergence -/
/-
# Real analytic preparation: CoefficientConvergence

Adapted from Bochao Kong's classical-complex-wpt, revision
b4a7273fe5c9752753c52e10494097569089642d:
https://github.com/BochaoKong/classical-complex-wpt
Only the existence proof and its coefficient infrastructure are copied.
The scalar field is real; no complex root or complex differentiation result
is used. Apache-2.0 license: third_party/classical-complex-wpt/LICENSE.
-/


open Filter Finset
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

namespace Transformer.AnalyticPreparation

variable {A I J : Type*} [AddCommMonoid A] [Finset.HasAntidiagonal A]

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem summable_changeOrigin_weighted_majorant {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (s r : ℝ≥0)
    (hsr : (s + r : ℝ≥0∞) < p.radius) :
    Summable (fun l : ℕ ↦
      (∑' k : ℕ, ‖p.changeOriginSeries k l‖₊ * r ^ k) * s ^ l) := by
  let J := Σ k m : ℕ, {t : Finset (Fin (k + m)) // t.card = m}
  let K := Σ m k : ℕ, {t : Finset (Fin (k + m)) // t.card = m}
  let e : K → J := fun q ↦ ⟨q.2.1, q.1, q.2.2⟩
  have he : Function.Injective e := by
    rintro ⟨m, k, t⟩ ⟨m', k', t'⟩ h
    dsimp only [e] at h
    cases h
    rfl
  have hbig : Summable (fun q : J ↦
      ‖p (q.1 + q.2.1)‖₊ * s ^ q.2.1 * r ^ q.1) :=
    p.changeOriginSeries_summable_aux₁ hsr
  have hswap : Summable (fun q : K ↦
      ‖p (q.2.1 + q.1)‖₊ * s ^ q.1 * r ^ q.2.1) := by
    simpa [Function.comp_def, e] using NNReal.summable_comp_injective hbig he
  have hr : (r : ℝ≥0∞) < p.radius := by
    exact (show (r : ℝ≥0∞) ≤ s + r by simp).trans_lt hsr
  have hK := NNReal.summable_sigma.1 hswap
  refine NNReal.summable_of_le (fun l ↦ ?_) hK.2
  have hKl := NNReal.summable_sigma.1 (hK.1 l)
  have hleft : Summable (fun k : ℕ ↦
      (‖p.changeOriginSeries k l‖₊ * r ^ k) * s ^ l) :=
    (summable_nnnorm_changeOriginSeries_mul_pow p r hr l).mul_right (s ^ l)
  calc
    (∑' k : ℕ, ‖p.changeOriginSeries k l‖₊ * r ^ k) * s ^ l =
        ∑' k : ℕ, (‖p.changeOriginSeries k l‖₊ * r ^ k) * s ^ l := by
      rw [NNReal.tsum_mul_right]
    _ ≤ ∑' k : ℕ, ∑' t : {t : Finset (Fin (k + l)) // t.card = l},
        ‖p (k + l)‖₊ * s ^ l * r ^ k := by
      apply Summable.tsum_le_tsum
      · intro k
        calc
          (‖p.changeOriginSeries k l‖₊ * r ^ k) * s ^ l ≤
              ((∑' _ : {t : Finset (Fin (k + l)) // t.card = l}, ‖p (k + l)‖₊) *
                r ^ k) * s ^ l := by
            gcongr
            exact p.nnnorm_changeOriginSeries_le_tsum k l
          _ = ∑' _ : {t : Finset (Fin (k + l)) // t.card = l},
              ‖p (k + l)‖₊ * s ^ l * r ^ k := by
            calc
              ((∑' _ : {t : Finset (Fin (k + l)) // t.card = l}, ‖p (k + l)‖₊) *
                  r ^ k) * s ^ l =
                  (∑' _ : {t : Finset (Fin (k + l)) // t.card = l},
                    ‖p (k + l)‖₊ * r ^ k) * s ^ l := by
                exact congrArg (fun x ↦ x * s ^ l)
                  (NNReal.tsum_mul_right
                    (fun _ : {t : Finset (Fin (k + l)) // t.card = l} ↦ ‖p (k + l)‖₊)
                    (r ^ k)).symm
              _ = ∑' _ : {t : Finset (Fin (k + l)) // t.card = l},
                    (‖p (k + l)‖₊ * r ^ k) * s ^ l := by
                exact (NNReal.tsum_mul_right
                  (fun _ : {t : Finset (Fin (k + l)) // t.card = l} ↦
                    ‖p (k + l)‖₊ * r ^ k) (s ^ l)).symm
              _ = ∑' _ : {t : Finset (Fin (k + l)) // t.card = l},
                    ‖p (k + l)‖₊ * s ^ l * r ^ k := by
                apply tsum_congr
                intro t
                ac_rfl
      · exact hleft
      · exact hKl.2
    _ = ∑' q : Σ k : ℕ, {t : Finset (Fin (k + l)) // t.card = l},
        ‖p (q.1 + l)‖₊ * s ^ l * r ^ q.1 := by
      exact (Summable.tsum_sigma'
        (f := fun q : Σ k : ℕ, {t : Finset (Fin (k + l)) // t.card = l} ↦
          ‖p (q.1 + l)‖₊ * s ^ l * r ^ q.1) hKl.1 (hK.1 l)).symm

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem le_radius_weightedCoefficientSeries {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (s r : ℝ≥0)
    (hsr : (s + r : ℝ≥0∞) < p.radius) :
    (s : ℝ≥0∞) ≤ (weightedCoefficientSeries p r).radius := by
  have hr : (r : ℝ≥0∞) < p.radius :=
    (show (r : ℝ≥0∞) ≤ s + r by simp).trans_lt hsr
  apply FormalMultilinearSeries.le_radius_of_summable_nnnorm
  refine NNReal.summable_of_le (fun l ↦ ?_)
    (summable_changeOrigin_weighted_majorant p s r hsr)
  gcongr
  exact nnnorm_weightedCoefficientSeries_le p r hr l

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem radius_weightedCoefficientSeries_pos {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (hr : (r : ℝ≥0∞) < p.radius) :
    0 < (weightedCoefficientSeries p r).radius := by
  rcases ENNReal.lt_iff_exists_add_pos_lt.1 hr with ⟨s, hs, hrs⟩
  have hsr : (s + r : ℝ≥0∞) < p.radius := by simpa [add_comm] using hrs
  exact (show (0 : ℝ≥0∞) < s by simpa using hs).trans_le
    (le_radius_weightedCoefficientSeries p s r hsr)

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem analyticAt_weightedCoefficientSeries_sum {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (hr : (r : ℝ≥0∞) < p.radius) :
    AnalyticAt ℝ (weightedCoefficientSeries p r).sum 0 :=
  ((weightedCoefficientSeries p r).hasFPowerSeriesOnBall
    (radius_weightedCoefficientSeries_pos p r hr)).analyticAt

/-- On the common convergence neighborhood, the `j`-th coordinate of the
`ℓ¹`-valued analytic sum is exactly the weighted moving Taylor coefficient.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem weightedCoefficientSeries_sum_apply {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0) (z : Base n) (j : ℕ)
    (hr : (r : ℝ≥0∞) < p.radius)
    (hzq : z ∈ Metric.eball (0 : Base n) (weightedCoefficientSeries p r).radius)
    (hzp : baseInclusion n z ∈ Metric.eball (0 : Ambient n) p.radius) :
    (weightedCoefficientSeries p r).sum z j =
      (r : ℝ) ^ j *
        p.changeOrigin (baseInclusion n z) j (fun _ ↦ lastDirection n) := by
  let coord : WeightedSeq →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 j
  have hqsum := ((weightedCoefficientSeries p r).summable hzq).hasSum.mapL coord
  have hzpj : baseInclusion n z ∈
      Metric.eball (0 : Ambient n) (p.changeOriginSeries j).radius := by
    exact mem_eball_zero_iff.mpr
      ((mem_eball_zero_iff.mp hzp).trans_le (p.le_changeOriginSeries_radius j))
  have hpsum : HasSum
      (fun l : ℕ ↦ (p.changeOriginSeries j l)
        (fun _ ↦ baseInclusion n z) (fun _ ↦ lastDirection n))
      (p.changeOrigin (baseInclusion n z) j (fun _ ↦ lastDirection n)) := by
    simpa [FormalMultilinearSeries.changeOrigin, FormalMultilinearSeries.sum, evalLast] using
      ((p.changeOriginSeries j).summable hzpj).hasSum.mapL (evalLast n j)
  change coord ((weightedCoefficientSeries p r).sum z) = _
  calc
    coord ((weightedCoefficientSeries p r).sum z) =
        ∑' l : ℕ, coord (weightedCoefficientSeries p r l (fun _ ↦ z)) :=
      hqsum.tsum_eq.symm
    _ = ∑' l : ℕ, (r : ℝ) ^ j * (p.changeOriginSeries j l)
        (fun _ ↦ baseInclusion n z) (fun _ ↦ lastDirection n) := by
      congr 1
      funext l
      change weightedCoefficientSeries p r l (fun _ ↦ z) j = _
      exact weightedCoefficientSeries_apply p r hr l (fun _ ↦ z) j
    _ = (r : ℝ) ^ j *
        p.changeOrigin (baseInclusion n z) j (fun _ ↦ lastDirection n) :=
      (hpsum.mul_left ((r : ℝ) ^ j)).tsum_eq

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem weightedCoefficientSeries_sum_apply_lastTaylorCoefficient {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0) (z : Base n) (j : ℕ)
    (hr : (r : ℝ≥0∞) < p.radius)
    (hzq : z ∈ Metric.eball (0 : Base n) (weightedCoefficientSeries p r).radius)
    (hzp : (z, 0) ∈ Metric.eball (0 : Ambient n) p.radius) :
    (weightedCoefficientSeries p r).sum z j =
      (r : ℝ) ^ j * lastTaylorCoefficient p j z := by
  simpa [lastTaylorCoefficient] using
    weightedCoefficientSeries_sum_apply p r z j hr hzq hzp

end Transformer.AnalyticPreparation

/- Flattened from Transformer.AnalyticPreparation.SequenceScaling -/
/-
# Real analytic preparation: SequenceScaling

Adapted from Bochao Kong's classical-complex-wpt, revision
b4a7273fe5c9752753c52e10494097569089642d:
https://github.com/BochaoKong/classical-complex-wpt
Only the existence proof and its coefficient infrastructure are copied.
The scalar field is real; no complex root or complex differentiation result
is used. Apache-2.0 license: third_party/classical-complex-wpt/LICENSE.
-/


open Filter Finset
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

namespace Transformer.AnalyticPreparation

variable {A I J : Type*} [AddCommMonoid A] [Finset.HasAntidiagonal A]

abbrev OriginSeq := L1Coeff ℕ

/-- The monomial coefficient vector supported at degree `d`. -/
noncomputable def monomialSeq (d : ℕ) : OriginSeq := lp.single 1 d 1

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
@[simp] lemma monomialSeq_apply_same (d : ℕ) : monomialSeq d d = 1 := by
  simp [monomialSeq, lp.single_apply]

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
@[simp] lemma monomialSeq_apply_ne {d k : ℕ} (h : k ≠ d) : monomialSeq d k = 0 := by
  simp [monomialSeq, lp.single_apply, h]

/-- Diagonal rescaling of an `ℓ¹` sequence by powers of `t ≤ 1`. -/
noncomputable def scaleSeq (t : ℝ≥0) (ht : t ≤ 1) (f : OriginSeq) : OriginSeq :=
  ⟨fun k ↦ (t : ℝ) ^ k * f k, by
    apply memℓp_gen
    have hs : Summable (fun k ↦ ‖(t : ℝ) ^ k * f k‖) :=
      (L1Coeff.summable_norm f).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
        rw [norm_mul, norm_pow, Real.norm_of_nonneg t.coe_nonneg]
        simpa using mul_le_of_le_one_left (norm_nonneg (f k))
          (pow_le_one₀ t.coe_nonneg (by exact_mod_cast ht)))
    simpa using hs⟩

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
@[simp] lemma scaleSeq_apply (t : ℝ≥0) (ht : t ≤ 1) (f : OriginSeq) (k : ℕ) :
    scaleSeq t ht f k = (t : ℝ) ^ k * f k := rfl

noncomputable def normalizedScale (t : ℝ≥0) (ht : t ≤ 1)
    (f : OriginSeq) (d : ℕ) : OriginSeq :=
  ((scaleSeq t ht f d)⁻¹) • scaleSeq t ht f

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
@[simp] lemma normalizedScale_apply (t : ℝ≥0) (ht : t ≤ 1)
    (f : OriginSeq) (d k : ℕ) :
    normalizedScale t ht f d k =
      (((t : ℝ) ^ d * f d)⁻¹) * ((t : ℝ) ^ k * f k) := rfl

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
lemma normalizedScale_sub_monomial_apply_lt {t : ℝ≥0} (ht : t ≤ 1) (ht0 : 0 < t)
    (f : OriginSeq) (d k : ℕ) (hlow : ∀ j < d, f j = 0) (hfd : f d ≠ 0) :
    ‖(normalizedScale t ht f d - monomialSeq d) k‖ ≤
      ((t : ℝ) / ‖f d‖) * ‖f k‖ := by
  change ‖normalizedScale t ht f d k - monomialSeq d k‖ ≤
    ((t : ℝ) / ‖f d‖) * ‖f k‖
  by_cases hkd : k < d
  · have hne : k ≠ d := ne_of_lt hkd
    simp [normalizedScale_apply, monomialSeq_apply_ne hne, hlow k hkd]
  by_cases hdk : k = d
  · subst k
    have htC : (t : ℝ) ≠ 0 := by exact_mod_cast ht0.ne'
    have hprod : (t : ℝ) ^ d * f d ≠ 0 := mul_ne_zero (pow_ne_zero _ htC) hfd
    have heq : normalizedScale t ht f d d = 1 := by
      rw [normalizedScale_apply, inv_mul_cancel₀ hprod]
    rw [heq, monomialSeq_apply_same, sub_self, norm_zero]
    positivity
  have hdkle : d ≤ k := Nat.le_of_not_gt hkd
  have hdklt : d < k := lt_of_le_of_ne hdkle (Ne.symm hdk)
  have htC : (t : ℝ) ≠ 0 := by exact_mod_cast ht0.ne'
  have htpowd : (t : ℝ) ^ d ≠ 0 := pow_ne_zero _ htC
  rw [normalizedScale_apply, monomialSeq_apply_ne hdk, sub_zero]
  rw [norm_mul, norm_inv, norm_mul, norm_pow, Real.norm_of_nonneg t.coe_nonneg]
  rw [norm_mul, norm_pow, Real.norm_of_nonneg t.coe_nonneg]
  have htRpos : 0 < (t : ℝ) := by exact_mod_cast ht0
  have htRne : (t : ℝ) ≠ 0 := htRpos.ne'
  have hfdnorm : ‖f d‖ ≠ 0 := norm_ne_zero_iff.mpr hfd
  have hpow : (t : ℝ) ^ k = (t : ℝ) ^ (k - d) * (t : ℝ) ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hdkle]
  have heq :
      (((t : ℝ) ^ d * ‖f d‖)⁻¹ * ((t : ℝ) ^ k * ‖f k‖)) =
        (((t : ℝ) ^ (k - d)) / ‖f d‖) * ‖f k‖ := by
    rw [hpow]
    field_simp
  rw [heq]
  gcongr
  apply pow_le_of_le_one t.coe_nonneg (by exact_mod_cast ht)
  omega

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem norm_normalizedScale_sub_monomial_le {t : ℝ≥0} (ht : t ≤ 1) (ht0 : 0 < t)
    (f : OriginSeq) (d : ℕ) (hlow : ∀ j < d, f j = 0) (hfd : f d ≠ 0) :
    ‖normalizedScale t ht f d - monomialSeq d‖ ≤
      ((t : ℝ) / ‖f d‖) * ‖f‖ := by
  rw [L1Coeff.norm_eq_tsum_norm, L1Coeff.norm_eq_tsum_norm]
  have hsright : Summable (fun k ↦ ((t : ℝ) / ‖f d‖) * ‖f k‖) :=
    (L1Coeff.summable_norm f).mul_left _
  calc
    (∑' k, ‖(normalizedScale t ht f d - monomialSeq d) k‖) ≤
        ∑' k, ((t : ℝ) / ‖f d‖) * ‖f k‖ := by
      apply Summable.tsum_le_tsum
      · intro k
        exact normalizedScale_sub_monomial_apply_lt ht ht0 f d k hlow hfd
      · exact L1Coeff.summable_norm _
      · exact hsright
    _ = ((t : ℝ) / ‖f d‖) * ∑' k, ‖f k‖ := by rw [tsum_mul_left]

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem exists_scale_normalized_close_half (f : OriginSeq) (d : ℕ)
    (hlow : ∀ j < d, f j = 0) (hfd : f d ≠ 0) :
    ∃ (t : ℝ≥0) (ht : t ≤ 1), 0 < t ∧ t < 1 ∧
      ‖normalizedScale t ht f d - monomialSeq d‖ < (1 : ℝ) / 2 := by
  let a : ℝ := ‖f d‖
  let b : ℝ := ‖f‖
  have ha : 0 < a := by exact norm_pos_iff.mpr hfd
  have hb : 0 ≤ b := norm_nonneg _
  have hden : 0 < 4 * (b + a) := by positivity
  let tr : ℝ := a / (4 * (b + a))
  have htr0 : 0 < tr := div_pos ha hden
  have htr1 : tr < 1 := by
    rw [div_lt_one hden]
    nlinarith
  let t : ℝ≥0 := ⟨tr, htr0.le⟩
  have ht0 : 0 < t := by exact_mod_cast htr0
  have ht1 : t < 1 := by exact_mod_cast htr1
  refine ⟨t, ht1.le, ht0, ht1, ?_⟩
  calc
    ‖normalizedScale t ht1.le f d - monomialSeq d‖ ≤
        ((t : ℝ) / ‖f d‖) * ‖f‖ :=
      norm_normalizedScale_sub_monomial_le ht1.le ht0 f d hlow hfd
    _ = b / (4 * (b + a)) := by
      change (tr / a) * b = b / (4 * (b + a))
      dsimp only [tr]
      field_simp
    _ < (1 : ℝ) / 2 := by
      rw [div_lt_iff₀ hden]
      nlinarith

/-- Distinguished-variable coefficients at the base origin, weighted by `R^k`. -/
noncomputable def originWeightedCoeffs {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (R : ℝ≥0)
    (hR : (R : ℝ≥0∞) < p.radius) : OriginSeq :=
  ⟨fun k ↦ (R : ℝ) ^ k * lastTaylorCoefficient p k 0, by
    apply memℓp_gen
    have hs : Summable (fun k ↦ ‖(R : ℝ) ^ k * lastTaylorCoefficient p k 0‖) :=
      (p.summable_norm_mul_pow hR).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
        rw [lastTaylorCoefficient_zero, norm_mul, norm_pow, Real.norm_of_nonneg R.coe_nonneg]
        have hc : ‖p k (fun _ ↦ lastDirection n)‖ ≤ ‖p k‖ := by
          simpa [norm_lastDirection] using (p k).le_opNorm (fun _ ↦ lastDirection n)
        calc
          (R : ℝ) ^ k * ‖p k (fun _ ↦ lastDirection n)‖ ≤
              (R : ℝ) ^ k * ‖p k‖ :=
            mul_le_mul_of_nonneg_left hc (pow_nonneg R.coe_nonneg k)
          _ = ‖p k‖ * (R : ℝ) ^ k := mul_comm _ _)
    simpa using hs⟩

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
@[simp] lemma originWeightedCoeffs_apply {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (R : ℝ≥0)
    (hR : (R : ℝ≥0∞) < p.radius) (k : ℕ) :
    originWeightedCoeffs p R hR k =
      (R : ℝ) ^ k * lastTaylorCoefficient p k 0 := rfl

end Transformer.AnalyticPreparation

/- Flattened from Transformer.AnalyticPreparation.OriginCoefficients -/
/-
# Real analytic preparation: OriginCoefficients

Adapted from Bochao Kong's classical-complex-wpt, revision
b4a7273fe5c9752753c52e10494097569089642d:
https://github.com/BochaoKong/classical-complex-wpt
Only the existence proof and its coefficient infrastructure are copied.
The scalar field is real; no complex root or complex differentiation result
is used. Apache-2.0 license: third_party/classical-complex-wpt/LICENSE.
-/


open Filter Finset
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

namespace Transformer.AnalyticPreparation

variable {A I J : Type*} [AddCommMonoid A] [Finset.HasAntidiagonal A]

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
lemma originWeightedCoeffs_low_eq_zero {n d : ℕ} {f : Ambient n → ℝ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (hp : HasFPowerSeriesAt f p 0)
    (horder : ExactOrderInLastVariable f d) (R : ℝ≥0)
    (hR : (R : ℝ≥0∞) < p.radius) {k : ℕ} (hk : k < d) :
    originWeightedCoeffs p R hR k = 0 := by
  rw [originWeightedCoeffs_apply,
    ((exactOrderInLastVariable_iff_lastTaylorCoefficients p hp).mp horder).1 k hk,
    mul_zero]

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
lemma originWeightedCoeffs_top_ne_zero {n d : ℕ} {f : Ambient n → ℝ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (hp : HasFPowerSeriesAt f p 0)
    (horder : ExactOrderInLastVariable f d) (R : ℝ≥0) (hR0 : 0 < R)
    (hR : (R : ℝ≥0∞) < p.radius) :
    originWeightedCoeffs p R hR d ≠ 0 := by
  rw [originWeightedCoeffs_apply]
  have hRC : (R : ℝ) ≠ 0 := by
    simp only [ne_eq, NNReal.coe_eq_zero]
    exact hR0.ne'
  exact mul_ne_zero (pow_ne_zero _ hRC)
    ((exactOrderInLastVariable_iff_lastTaylorCoefficients p hp).mp horder).2

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
lemma mul_radius_lt_of_le_one {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (R t : ℝ≥0)
    (hR : (R : ℝ≥0∞) < p.radius) (ht : t ≤ 1) :
    ((t * R : ℝ≥0) : ℝ≥0∞) < p.radius := by
  apply lt_of_le_of_lt _ hR
  exact_mod_cast mul_le_of_le_one_left (show 0 ≤ R from bot_le) ht

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
lemma scaleSeq_originWeightedCoeffs {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (R t : ℝ≥0)
    (hR : (R : ℝ≥0∞) < p.radius) (ht : t ≤ 1) :
    scaleSeq t ht (originWeightedCoeffs p R hR) =
      originWeightedCoeffs p (t * R) (mul_radius_lt_of_le_one p R t hR ht) := by
  apply lp.ext
  funext k
  simp only [scaleSeq_apply, originWeightedCoeffs_apply]
  push_cast
  rw [mul_pow]
  ring

noncomputable def normalizedOriginCoeffs {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (hr : (r : ℝ≥0∞) < p.radius) (d : ℕ) : OriginSeq :=
  ((originWeightedCoeffs p r hr d)⁻¹) • originWeightedCoeffs p r hr

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
@[simp] lemma normalizedOriginCoeffs_apply {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (hr : (r : ℝ≥0∞) < p.radius) (d k : ℕ) :
    normalizedOriginCoeffs p r hr d k =
      (((r : ℝ) ^ d * lastTaylorCoefficient p d 0)⁻¹) *
        ((r : ℝ) ^ k * lastTaylorCoefficient p k 0) := rfl

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem exists_radius_normalizedOrigin_close_half {n d : ℕ} {f : Ambient n → ℝ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (hp : HasFPowerSeriesAt f p 0)
    (horder : ExactOrderInLastVariable f d) :
    ∃ (r : ℝ≥0) (hr : (r : ℝ≥0∞) < p.radius),
      0 < r ∧ originWeightedCoeffs p r hr d ≠ 0 ∧
        ‖normalizedOriginCoeffs p r hr d - monomialSeq d‖ < (1 : ℝ) / 2 := by
  rcases ENNReal.lt_iff_exists_nnreal_btwn.1 hp.radius_pos with ⟨R, hR0E, hR⟩
  have hR0 : 0 < R := by exact_mod_cast hR0E
  let B : OriginSeq := originWeightedCoeffs p R hR
  have hBlow : ∀ j < d, B j = 0 := by
    intro j hj
    exact originWeightedCoeffs_low_eq_zero p hp horder R hR hj
  have hBd : B d ≠ 0 := originWeightedCoeffs_top_ne_zero p hp horder R hR0 hR
  obtain ⟨t, ht, ht0, ht1, hclose⟩ :=
    exists_scale_normalized_close_half B d hBlow hBd
  let r : ℝ≥0 := t * R
  have hr : (r : ℝ≥0∞) < p.radius := mul_radius_lt_of_le_one p R t hR ht
  have hr0 : 0 < r := mul_pos ht0 hR0
  have hscale : scaleSeq t ht B = originWeightedCoeffs p r hr := by
    dsimp only [B, r, hr]
    exact scaleSeq_originWeightedCoeffs p R t hR ht
  have hnorm : normalizedScale t ht B d = normalizedOriginCoeffs p r hr d := by
    unfold normalizedScale normalizedOriginCoeffs
    rw [hscale]
  refine ⟨r, hr, hr0,
    originWeightedCoeffs_top_ne_zero p hp horder r hr0 hr, ?_⟩
  rw [← hnorm]
  exact hclose

/-- Normalize any analytic coefficient map by a fixed scalar. -/
noncomputable def normalizedCoefficientMap {n : ℕ}
    (C : Base n → OriginSeq) (denom : ℝ) : Base n → OriginSeq :=
  fun z ↦ denom⁻¹ • C z

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem analyticAt_normalizedCoefficientMap {n : ℕ}
    (C : Base n → OriginSeq) (denom : ℝ) (hC : AnalyticAt ℝ C 0) :
    AnalyticAt ℝ (normalizedCoefficientMap C denom) 0 := by
  change AnalyticAt ℝ (denom⁻¹ • C) 0
  exact hC.const_smul

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem eventually_norm_normalizedCoefficientMap_sub_monomial_lt_one {n d : ℕ}
    (C : Base n → OriginSeq) (denom : ℝ) (hC : AnalyticAt ℝ C 0)
    (hclose : ‖normalizedCoefficientMap C denom 0 - monomialSeq d‖ < (1 : ℝ) / 2) :
    ∀ᶠ z in 𝓝 (0 : Base n),
      ‖normalizedCoefficientMap C denom z - monomialSeq d‖ < 1 := by
  have hhalf : (1 : ℝ) / 2 < 1 := by norm_num
  have hmem : normalizedCoefficientMap C denom 0 ∈
      Metric.ball (monomialSeq d) 1 := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hclose.trans hhalf
  have hopen : Metric.ball (monomialSeq d) 1 ∈
      𝓝 (normalizedCoefficientMap C denom 0) :=
    Metric.isOpen_ball.mem_nhds hmem
  filter_upwards [(analyticAt_normalizedCoefficientMap C denom hC).continuousAt.eventually hopen]
    with z hz
  simpa [Metric.mem_ball, dist_eq_norm] using hz

/-- The analytic weighted coefficient map normalized by its degree-`d`
coefficient at the base origin. -/
noncomputable def analyticNormalizedCoefficientMap {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (hr : (r : ℝ≥0∞) < p.radius) (d : ℕ) : Base n → OriginSeq :=
  normalizedCoefficientMap (weightedCoefficientSeries p r).sum
    (originWeightedCoeffs p r hr d)

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem analyticNormalizedCoefficientMap_zero {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (hr : (r : ℝ≥0∞) < p.radius) (d : ℕ) :
    analyticNormalizedCoefficientMap p r hr d 0 = normalizedOriginCoeffs p r hr d := by
  have hzq : (0 : Base n) ∈
      Metric.eball (0 : Base n) (weightedCoefficientSeries p r).radius := by
    simpa only [Metric.mem_eball, edist_self] using
      radius_weightedCoefficientSeries_pos p r hr
  have hzp : ((0 : Base n), (0 : ℝ)) ∈
      Metric.eball (0 : Ambient n) p.radius := by
    rw [← ambient_zero_eq n]
    have hp0 : (0 : ℝ≥0∞) < p.radius :=
      (show (0 : ℝ≥0∞) ≤ r by simp).trans_lt hr
    simpa only [Metric.mem_eball, edist_self] using hp0
  have hC0 : (weightedCoefficientSeries p r).sum (0 : Base n) =
      originWeightedCoeffs p r hr := by
    apply lp.ext
    funext k
    exact weightedCoefficientSeries_sum_apply_lastTaylorCoefficient
      p r 0 k hr hzq hzp
  unfold analyticNormalizedCoefficientMap normalizedCoefficientMap normalizedOriginCoeffs
  rw [hC0]

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem analyticAt_analyticNormalizedCoefficientMap {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (hr : (r : ℝ≥0∞) < p.radius) (d : ℕ) :
    AnalyticAt ℝ (analyticNormalizedCoefficientMap p r hr d) 0 := by
  exact analyticAt_normalizedCoefficientMap _ _
    (analyticAt_weightedCoefficientSeries_sum p r hr)

end Transformer.AnalyticPreparation

/- Flattened from Transformer.AnalyticPreparation.NormalizedMaps -/
/-
# Real analytic preparation: NormalizedMaps

Adapted from Bochao Kong's classical-complex-wpt, revision
b4a7273fe5c9752753c52e10494097569089642d:
https://github.com/BochaoKong/classical-complex-wpt
Only the existence proof and its coefficient infrastructure are copied.
The scalar field is real; no complex root or complex differentiation result
is used. Apache-2.0 license: third_party/classical-complex-wpt/LICENSE.
-/


open Filter Finset
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

namespace Transformer.AnalyticPreparation

variable {A I J : Type*} [AddCommMonoid A] [Finset.HasAntidiagonal A]

/-- Exact distinguished order supplies a normalized analytic coefficient map
that is within `1/2` of the monomial at the origin and remains within `1` on
a neighborhood of the base origin.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem exists_normalizedAnalyticCoefficientMap {n d : ℕ} {f : Ambient n → ℝ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (hp : HasFPowerSeriesAt f p 0)
    (horder : ExactOrderInLastVariable f d) :
    ∃ (r : ℝ≥0) (hr : (r : ℝ≥0∞) < p.radius),
      0 < r ∧ originWeightedCoeffs p r hr d ≠ 0 ∧
      AnalyticAt ℝ (analyticNormalizedCoefficientMap p r hr d) 0 ∧
      ‖analyticNormalizedCoefficientMap p r hr d 0 - monomialSeq d‖ < (1 : ℝ) / 2 ∧
      ∀ᶠ z in 𝓝 (0 : Base n),
        ‖analyticNormalizedCoefficientMap p r hr d z - monomialSeq d‖ < 1 := by
  obtain ⟨r, hr, hr0, htop, hclose⟩ :=
    exists_radius_normalizedOrigin_close_half p hp horder
  have hzero : analyticNormalizedCoefficientMap p r hr d 0 =
      normalizedOriginCoeffs p r hr d :=
    analyticNormalizedCoefficientMap_zero p r hr d
  have hclose' :
      ‖analyticNormalizedCoefficientMap p r hr d 0 - monomialSeq d‖ < (1 : ℝ) / 2 := by
    rw [hzero]
    exact hclose
  have han := analyticAt_analyticNormalizedCoefficientMap p r hr d
  refine ⟨r, hr, hr0, htop, han, hclose', ?_⟩
  exact eventually_norm_normalizedCoefficientMap_sub_monomial_lt_one
    (weightedCoefficientSeries p r).sum (originWeightedCoeffs p r hr d)
    (analyticAt_weightedCoefficientSeries_sum p r hr) hclose'

end Transformer.AnalyticPreparation

/- Flattened from Transformer.AnalyticPreparation.PreparationSequences -/
/-
# Real analytic preparation: PreparationSequences

Adapted from Bochao Kong's classical-complex-wpt, revision
b4a7273fe5c9752753c52e10494097569089642d:
https://github.com/BochaoKong/classical-complex-wpt
Only the existence proof and its coefficient infrastructure are copied.
The scalar field is real; no complex root or complex differentiation result
is used. Apache-2.0 license: third_party/classical-complex-wpt/LICENSE.
-/


open Filter Finset
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

namespace Transformer.AnalyticPreparation

variable {A I J : Type*} [AddCommMonoid A] [Finset.HasAntidiagonal A]

/-- The small perturbation of the normalized distinguished monomial. -/
noncomputable def normalizedPreparationTail {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (hr : (r : ℝ≥0∞) < p.radius) (d : ℕ) : Base n → OriginSeq :=
  fun z ↦ analyticNormalizedCoefficientMap p r hr d z - monomialSeq d

/-- The quotient produced by dividing the degree-`d` monomial by the
normalized moving coefficient sequence. -/
noncomputable def normalizedPreparationQuotient {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (hr : (r : ℝ≥0∞) < p.radius) (d : ℕ) : Base n → OriginSeq :=
  fun z ↦ seqDivisionQuotientGlobal d
    (normalizedPreparationTail p r hr d z, monomialSeq d)

/-- The low-degree remainder produced by the same division. -/
noncomputable def normalizedPreparationRemainder {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (hr : (r : ℝ≥0∞) < p.radius) (d : ℕ) : Base n → OriginSeq :=
  fun z ↦ seqDivisionRemainderGlobal d
    (normalizedPreparationTail p r hr d z, monomialSeq d)

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem analyticAt_normalizedPreparationTail {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (hr : (r : ℝ≥0∞) < p.radius) (d : ℕ) :
    AnalyticAt ℝ (normalizedPreparationTail p r hr d) 0 := by
  exact (analyticAt_analyticNormalizedCoefficientMap p r hr d).sub analyticAt_const

set_option maxHeartbeats 5000000 in
/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem analyticAt_normalizedPreparationQuotient {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (hr : (r : ℝ≥0∞) < p.radius) (d : ℕ)
    (hsmall : ‖normalizedPreparationTail p r hr d 0‖ < 1) :
    AnalyticAt ℝ (normalizedPreparationQuotient p r hr d) 0 := by
  have hin : AnalyticAt ℝ (fun z : Base n ↦
      (normalizedPreparationTail p r hr d z, monomialSeq d)) 0 :=
    (analyticAt_normalizedPreparationTail p r hr d).prod analyticAt_const
  exact (analyticAt_seqDivisionQuotientGlobal d _ hsmall).comp hin

set_option maxHeartbeats 5000000 in
/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem analyticAt_normalizedPreparationRemainder {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (hr : (r : ℝ≥0∞) < p.radius) (d : ℕ)
    (hsmall : ‖normalizedPreparationTail p r hr d 0‖ < 1) :
    AnalyticAt ℝ (normalizedPreparationRemainder p r hr d) 0 := by
  have hin : AnalyticAt ℝ (fun z : Base n ↦
      (normalizedPreparationTail p r hr d z, monomialSeq d)) 0 :=
    (analyticAt_normalizedPreparationTail p r hr d).prod analyticAt_const
  exact (analyticAt_seqDivisionRemainderGlobal d _ hsmall).comp hin

/-- Convolution with the degree-`d` monomial inserts `d` leading zero
coefficients.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem convolution_monomialSeq (q : OriginSeq) (d : ℕ) :
    convolution q (monomialSeq d) = seqLowShift d q := by
  apply lp.ext
  funext n
  rw [_root_.Transformer.AnalyticPreparation.convolution_apply]
  by_cases hn : n < d
  · rw [seqLowShift_apply_of_lt d q hn]
    apply Finset.sum_eq_zero
    intro ij hij
    have hadd : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have hne : ij.2 ≠ d := by omega
    rw [monomialSeq_apply_ne hne, mul_zero]
  · have hdn : d ≤ n := Nat.le_of_not_gt hn
    rw [seqLowShift_apply_of_le d q hdn]
    rw [Finset.sum_eq_single (n - d, d)]
    · rw [monomialSeq_apply_same, mul_one]
    · intro ij hij hne
      have hdne : ij.2 ≠ d := by
        intro heq
        apply hne
        have hadd : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        apply Prod.ext
        · simp only
          omega
        · simpa only [Prod.snd] using heq
      rw [monomialSeq_apply_ne hdne, mul_zero]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      omega

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
lemma convolution_apply_eq_zero_of_right {q p : OriginSeq} {n : ℕ}
    (hp : ∀ k ≤ n, p k = 0) : convolution q p n = 0 := by
  rw [_root_.Transformer.AnalyticPreparation.convolution_apply]
  apply Finset.sum_eq_zero
  intro ij hij
  have hadd : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [hp ij.2 (by omega), mul_zero]

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
lemma normalizedPreparationTail_zero_of_le {n d : ℕ} {f : Ambient n → ℝ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (hp : HasFPowerSeriesAt f p 0)
    (horder : ExactOrderInLastVariable f d) (r : ℝ≥0) (hr0 : 0 < r)
    (hr : (r : ℝ≥0∞) < p.radius) {k : ℕ} (hk : k ≤ d) :
    normalizedPreparationTail p r hr d 0 k = 0 := by
  rw [normalizedPreparationTail, analyticNormalizedCoefficientMap_zero]
  by_cases hkd : k < d
  · change normalizedOriginCoeffs p r hr d k - monomialSeq d k = 0
    rw [normalizedOriginCoeffs_apply]
    have hcoeff : lastTaylorCoefficient p k 0 = 0 :=
      ((exactOrderInLastVariable_iff_lastTaylorCoefficients p hp).mp horder).1 k hkd
    rw [hcoeff, mul_zero, mul_zero]
    rw [monomialSeq_apply_ne (ne_of_lt hkd), sub_zero]
  · have hkeq : k = d := le_antisymm hk (Nat.le_of_not_gt hkd)
    subst k
    change normalizedOriginCoeffs p r hr d d - monomialSeq d d = 0
    rw [normalizedOriginCoeffs_apply, monomialSeq_apply_same]
    have htop : (r : ℝ) ^ d * lastTaylorCoefficient p d 0 ≠ 0 := by
      have hrC : (r : ℝ) ≠ 0 := by exact_mod_cast hr0.ne'
      exact mul_ne_zero (pow_ne_zero _ hrC)
        ((exactOrderInLastVariable_iff_lastTaylorCoefficients p hp).mp horder).2
    rw [inv_mul_cancel₀ htop, sub_self]

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem eventually_normalizedPreparation_factorization {n d : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (hr : (r : ℝ≥0∞) < p.radius)
    (hclose : ‖analyticNormalizedCoefficientMap p r hr d 0 - monomialSeq d‖ <
      (1 : ℝ) / 2) :
    ∀ᶠ z in 𝓝 (0 : Base n),
      monomialSeq d = convolution (normalizedPreparationQuotient p r hr d z)
          (analyticNormalizedCoefficientMap p r hr d z) +
        normalizedPreparationRemainder p r hr d z ∧
      seqHighShift d (normalizedPreparationRemainder p r hr d z) = 0 := by
  have hsmall := eventually_norm_normalizedCoefficientMap_sub_monomial_lt_one
    (weightedCoefficientSeries p r).sum (originWeightedCoeffs p r hr d)
    (analyticAt_weightedCoefficientSeries_sum p r hr) hclose
  filter_upwards [hsmall] with z hz
  let tail := normalizedPreparationTail p r hr d z
  let q := normalizedPreparationQuotient p r hr d z
  let rem := normalizedPreparationRemainder p r hr d z
  have hfac := seqDivisionGlobal_factorization d tail (monomialSeq d) hz
  have hsupp := seqHighShift_divisionRemainderGlobal d tail (monomialSeq d) hz
  have hG : analyticNormalizedCoefficientMap p r hr d z = monomialSeq d + tail := by
    dsimp only [tail, normalizedPreparationTail]
    abel
  have hconv : convolution q (analyticNormalizedCoefficientMap p r hr d z) =
      seqLowShift d q + convolution q tail := by
    rw [hG, convolution_add_right, convolution_monomialSeq]
  refine ⟨?_, ?_⟩
  · rw [hconv]
    simpa only [q, rem, tail, normalizedPreparationQuotient,
      normalizedPreparationRemainder, add_assoc] using hfac
  · simpa only [rem, tail, normalizedPreparationRemainder] using hsupp

end Transformer.AnalyticPreparation

/- Flattened from Transformer.AnalyticPreparation.PreparationOrigin -/
/-
# Real analytic preparation: PreparationOrigin

Adapted from Bochao Kong's classical-complex-wpt, revision
b4a7273fe5c9752753c52e10494097569089642d:
https://github.com/BochaoKong/classical-complex-wpt
Only the existence proof and its coefficient infrastructure are copied.
The scalar field is real; no complex root or complex differentiation result
is used. Apache-2.0 license: third_party/classical-complex-wpt/LICENSE.
-/


open Filter Finset
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

namespace Transformer.AnalyticPreparation

variable {A I J : Type*} [AddCommMonoid A] [Finset.HasAntidiagonal A]

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem normalizedPreparationRemainder_zero {n d : ℕ} {f : Ambient n → ℝ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (hp : HasFPowerSeriesAt f p 0)
    (horder : ExactOrderInLastVariable f d) (r : ℝ≥0) (hr0 : 0 < r)
    (hr : (r : ℝ≥0∞) < p.radius)
    (hsmall : ‖normalizedPreparationTail p r hr d 0‖ < 1) :
    normalizedPreparationRemainder p r hr d 0 = 0 := by
  rw [normalizedPreparationRemainder, seqDivisionRemainderGlobal_eq d _ _ hsmall]
  apply lp.ext
  funext k
  by_cases hk : k < d
  · rw [seqDivisionRemainder, seqLowCut_apply_of_lt d _ hk]
    change monomialSeq d k - convolution
      (seqDivisionQuotient d (normalizedPreparationTail p r hr d 0) hsmall
        (monomialSeq d)) (normalizedPreparationTail p r hr d 0) k = 0
    rw [monomialSeq_apply_ne (ne_of_lt hk)]
    rw [convolution_apply_eq_zero_of_right (fun j hj ↦
      normalizedPreparationTail_zero_of_le p hp horder r hr0 hr (hj.trans hk.le))]
    exact sub_zero 0
  · rw [seqDivisionRemainder, seqLowCut_apply_of_le d _ (Nat.le_of_not_gt hk)]
    rfl

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem normalizedPreparationQuotient_zero_apply_zero {n d : ℕ}
    {f : Ambient n → ℝ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (hp : HasFPowerSeriesAt f p 0)
    (horder : ExactOrderInLastVariable f d) (r : ℝ≥0) (hr0 : 0 < r)
    (hr : (r : ℝ≥0∞) < p.radius)
    (hsmall : ‖normalizedPreparationTail p r hr d 0‖ < 1) :
    normalizedPreparationQuotient p r hr d 0 0 = 1 := by
  rw [normalizedPreparationQuotient, seqDivisionQuotientGlobal_eq d _ _ hsmall]
  have heq := seqDivisionQuotient_equation d
    (normalizedPreparationTail p r hr d 0) hsmall (monomialSeq d)
  have hconv : convolution
      (seqDivisionQuotient d (normalizedPreparationTail p r hr d 0) hsmall
        (monomialSeq d)) (normalizedPreparationTail p r hr d 0) d = 0 := by
    exact convolution_apply_eq_zero_of_right (fun j hj ↦
      normalizedPreparationTail_zero_of_le p hp horder r hr0 hr hj)
  have hcoord := congrArg (fun s : OriginSeq ↦ s 0) heq
  simp only [lp.coeFn_add, Pi.add_apply, seqHighShift_apply, zero_add] at hcoord
  rw [hconv, monomialSeq_apply_same, add_zero] at hcoord
  exact hcoord

set_option maxHeartbeats 5000000 in
/-- Exact order yields a radius and analytic quotient/remainder coefficient
maps with the preparation factorization, vanishing origin remainder, and
unit-normalized origin quotient.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem exists_normalizedPreparationSequences {n d : ℕ} {f : Ambient n → ℝ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (hp : HasFPowerSeriesAt f p 0)
    (horder : ExactOrderInLastVariable f d) :
    ∃ (r : ℝ≥0) (hr : (r : ℝ≥0∞) < p.radius),
      0 < r ∧ originWeightedCoeffs p r hr d ≠ 0 ∧
      AnalyticAt ℝ (normalizedPreparationQuotient p r hr d) 0 ∧
      AnalyticAt ℝ (normalizedPreparationRemainder p r hr d) 0 ∧
      (∀ᶠ z in 𝓝 (0 : Base n),
        monomialSeq d = convolution (normalizedPreparationQuotient p r hr d z)
            (analyticNormalizedCoefficientMap p r hr d z) +
          normalizedPreparationRemainder p r hr d z ∧
        seqHighShift d (normalizedPreparationRemainder p r hr d z) = 0) ∧
      normalizedPreparationRemainder p r hr d 0 = 0 ∧
      normalizedPreparationQuotient p r hr d 0 0 = 1 := by
  obtain ⟨r, hr, hr0, htop, han, hclose, hevent⟩ :=
    exists_normalizedAnalyticCoefficientMap p hp horder
  have hsmall : ‖normalizedPreparationTail p r hr d 0‖ < 1 := by
    exact hclose.trans (by norm_num)
  refine ⟨r, hr, hr0, htop,
    analyticAt_normalizedPreparationQuotient p r hr d hsmall,
    analyticAt_normalizedPreparationRemainder p r hr d hsmall,
    eventually_normalizedPreparation_factorization p r hr hclose,
    normalizedPreparationRemainder_zero p hp horder r hr0 hr hsmall,
    normalizedPreparationQuotient_zero_apply_zero p hp horder r hr0 hr hsmall⟩

end Transformer.AnalyticPreparation

/- Flattened from Transformer.AnalyticPreparation.ScalarEvaluation -/
/-
# Real analytic preparation: ScalarEvaluation

Adapted from Bochao Kong's classical-complex-wpt, revision
b4a7273fe5c9752753c52e10494097569089642d:
https://github.com/BochaoKong/classical-complex-wpt
Only the existence proof and its coefficient infrastructure are copied.
The scalar field is real; no complex root or complex differentiation result
is used. Apache-2.0 license: third_party/classical-complex-wpt/LICENSE.
-/


open Filter Finset
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

namespace Transformer.AnalyticPreparation

variable {A I J : Type*} [AddCommMonoid A] [Finset.HasAntidiagonal A]

/-- Real `ℓ¹` sequences, viewed as coefficients of one-variable power series. -/
abbrev L1Sequence := L1Coeff ℕ

/-- Evaluation of the `k`-th coefficient as a continuous linear functional. -/
noncomputable def coefficientEval (k : ℕ) : L1Sequence →L[ℝ] ℝ :=
  lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 k

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem norm_coefficientEval_le (k : ℕ) : ‖coefficientEval k‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro a
  change ‖a k‖ ≤ 1 * ‖a‖
  simpa using lp.norm_apply_le_norm (by norm_num) a k

/-- The operator-valued series `w ↦ (a ↦ ∑ k, a k * w^k)`. -/
noncomputable def l1OperatorSeries :
    FormalMultilinearSeries ℝ ℝ (L1Sequence →L[ℝ] ℝ) :=
  fun k ↦ (ContinuousMultilinearMap.mkPiAlgebraFin ℝ k ℝ).smulRight (coefficientEval k)

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem norm_l1OperatorSeries_le (k : ℕ) : ‖l1OperatorSeries k‖ ≤ 1 := by
  rw [l1OperatorSeries, ContinuousMultilinearMap.norm_smulRight,
    ContinuousMultilinearMap.norm_mkPiAlgebraFin, one_mul]
  exact norm_coefficientEval_le k

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem one_le_radius_l1OperatorSeries : 1 ≤ l1OperatorSeries.radius := by
  apply l1OperatorSeries.le_radius_of_bound 1
  intro k
  simpa using norm_l1OperatorSeries_le k

/-- The continuous-linear evaluation operator at `w`. -/
noncomputable def l1EvalOperator (w : ℝ) : L1Sequence →L[ℝ] ℝ :=
  l1OperatorSeries.sum w

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem analyticAt_l1EvalOperator : AnalyticAt ℝ l1EvalOperator 0 := by
  exact (l1OperatorSeries.hasFPowerSeriesOnBall
    (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 1) one_le_radius_l1OperatorSeries)).analyticAt

/-- Evaluate an `ℓ¹` sequence as a one-variable power series. -/
noncomputable def evalL1PowerSeries (a : L1Sequence) (w : ℝ) : ℝ :=
  l1EvalOperator w a

/-- Evaluation is jointly analytic in the sequence and scalar at scalar coordinate zero.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem analyticAt_evalL1PowerSeries (a : L1Sequence) :
    AnalyticAt ℝ (fun x : L1Sequence × ℝ ↦ evalL1PowerSeries x.1 x.2) (a, 0) := by
  let app : (L1Sequence →L[ℝ] ℝ) →L[ℝ] L1Sequence →L[ℝ] ℝ :=
    ContinuousLinearMap.flip (ContinuousLinearMap.apply ℝ ℝ)
  have happ : AnalyticAt ℝ (fun x : (L1Sequence →L[ℝ] ℝ) × L1Sequence ↦ app x.1 x.2)
      (l1EvalOperator 0, a) := app.analyticAt_bilinear _
  have hop : AnalyticAt ℝ (fun x : L1Sequence × ℝ ↦ l1EvalOperator x.2) (a, 0) :=
    analyticAt_l1EvalOperator.comp (f := fun x : L1Sequence × ℝ ↦ x.2) analyticAt_snd
  exact happ.comp₂ hop analyticAt_fst

/-- An analytic family of `ℓ¹` coefficients evaluates to a jointly analytic function.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem AnalyticAt.evalL1PowerSeries
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : E → L1Sequence} (hq : AnalyticAt ℝ q 0) (s : ℝ) :
    AnalyticAt ℝ
      (fun x : E × ℝ ↦ evalL1PowerSeries (q x.1) (s * x.2)) 0 := by
  have hq' : AnalyticAt ℝ (fun x : E × ℝ ↦ q x.1) 0 :=
    hq.comp (f := fun x : E × ℝ ↦ x.1) analyticAt_fst
  have hw' : AnalyticAt ℝ (fun x : E × ℝ ↦ s * x.2) 0 :=
    analyticAt_const.mul analyticAt_snd
  have hpair : AnalyticAt ℝ
      (fun x : E × ℝ ↦ (q x.1, s * x.2)) 0 := hq'.prod hw'
  have hout : AnalyticAt ℝ
      (fun x : L1Sequence × ℝ ↦ Transformer.AnalyticPreparation.evalL1PowerSeries x.1 x.2)
      ((fun x : E × ℝ ↦ (q x.1, s * x.2)) 0) := by
    simpa using analyticAt_evalL1PowerSeries (q 0)
  have hcomp := hout.comp (f := fun x : E × ℝ ↦ (q x.1, s * x.2)) hpair
  simpa [Function.comp_def] using hcomp

/-- Inside the unit disc, bundled evaluation is the usual scalar power-series sum.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem evalL1PowerSeries_eq_tsum (a : L1Sequence) {w : ℝ} (hw : ‖w‖ < 1) :
    evalL1PowerSeries a w = ∑' k : ℕ, a k * w ^ k := by
  have hball : w ∈ Metric.eball (0 : ℝ) l1OperatorSeries.radius := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    exact (show ENNReal.ofReal ‖w‖ < 1 from ENNReal.ofReal_lt_one.mpr hw).trans_le
      one_le_radius_l1OperatorSeries
  let app : (L1Sequence →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ a
  have hsum := (l1OperatorSeries.summable hball).hasSum.mapL app
  calc
    evalL1PowerSeries a w = ∑' k : ℕ, l1OperatorSeries k (fun _ ↦ w) a := by
      simpa [evalL1PowerSeries, l1EvalOperator, FormalMultilinearSeries.sum, app] using
        hsum.tsum_eq.symm
    _ = ∑' k : ℕ, a k * w ^ k := by
      congr 1
      funext k
      rw [l1OperatorSeries]
      simp only [ContinuousMultilinearMap.smulRight_apply,
        ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_const, List.prod_replicate]
      change w ^ k • coefficientEval k a = a k * w ^ k
      rw [show coefficientEval k a = a k from rfl]
      simp [smul_eq_mul, mul_comm]

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
lemma summable_norm_l1_mul_pow (a : L1Sequence) {w : ℝ} (hw : ‖w‖ ≤ 1) :
    Summable (fun k : ℕ ↦ ‖a k * w ^ k‖) := by
  exact (L1Coeff.summable_norm a).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw))

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
lemma summable_l1_mul_pow (a : L1Sequence) {w : ℝ} (hw : ‖w‖ ≤ 1) :
    Summable (fun k : ℕ ↦ a k * w ^ k) :=
  Summable.of_norm (summable_norm_l1_mul_pow a hw)

/-- Evaluation turns `ℓ¹` convolution into multiplication inside the unit disc.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem evalL1PowerSeries_convolution (a b : L1Sequence) {w : ℝ} (hw : ‖w‖ < 1) :
    evalL1PowerSeries (convolution a b) w =
      evalL1PowerSeries a w * evalL1PowerSeries b w := by
  rw [evalL1PowerSeries_eq_tsum _ hw, evalL1PowerSeries_eq_tsum _ hw,
    evalL1PowerSeries_eq_tsum _ hw]
  let A : ℕ → ℝ := fun k ↦ a k * w ^ k
  let B : ℕ → ℝ := fun k ↦ b k * w ^ k
  have hA : Summable A := summable_l1_mul_pow a hw.le
  have hB : Summable B := summable_l1_mul_pow b hw.le
  have hAB : Summable (fun x : ℕ × ℕ ↦ A x.1 * B x.2) :=
    summable_mul_of_summable_norm
      (summable_norm_l1_mul_pow a hw.le) (summable_norm_l1_mul_pow b hw.le)
  rw [hA.tsum_mul_tsum_eq_tsum_sum_antidiagonal hB hAB]
  apply tsum_congr
  intro n
  rw [_root_.Transformer.AnalyticPreparation.convolution_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have hadd : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  dsimp only [A, B]
  subst n
  rw [pow_add]
  ring

end Transformer.AnalyticPreparation

/- Flattened from Transformer.AnalyticPreparation.WeightedEvaluation -/
/-
# Real analytic preparation: WeightedEvaluation

Adapted from Bochao Kong's classical-complex-wpt, revision
b4a7273fe5c9752753c52e10494097569089642d:
https://github.com/BochaoKong/classical-complex-wpt
Only the existence proof and its coefficient infrastructure are copied.
The scalar field is real; no complex root or complex differentiation result
is used. Apache-2.0 license: third_party/classical-complex-wpt/LICENSE.
-/


open Filter Finset
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

namespace Transformer.AnalyticPreparation

variable {A I J : Type*} [AddCommMonoid A] [Finset.HasAntidiagonal A]

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem eval_weightedCoefficientSeries_eq {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (hr0 : 0 < r) (hrp : (r : ℝ≥0∞) < p.radius)
    (z : Base n) (w : ℝ)
    (hzq : z ∈ Metric.eball (0 : Base n) (weightedCoefficientSeries p r).radius)
    (hzw : (‖(z, (0 : ℝ))‖₊ + ‖((0 : Base n), w)‖₊ : ℝ≥0∞) < p.radius)
    (hw : ‖w‖ < r) :
    evalL1PowerSeries ((weightedCoefficientSeries p r).sum z) ((r : ℝ)⁻¹ * w) =
      p.sum (z, w) := by
  have hrC : (r : ℝ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hscaled : ‖(r : ℝ)⁻¹ * w‖ < 1 := by
    rw [norm_mul, norm_inv, Real.norm_of_nonneg r.coe_nonneg]
    exact (inv_mul_lt_one₀ (by exact_mod_cast hr0)).2 (by exact_mod_cast hw)
  rw [evalL1PowerSeries_eq_tsum _ hscaled]
  have hzp : (z, (0 : ℝ)) ∈ Metric.eball (0 : Ambient n) p.radius := by
    rw [mem_eball_zero_iff]
    exact (show (‖(z, (0 : ℝ))‖₊ : ℝ≥0∞) ≤
        ‖(z, (0 : ℝ))‖₊ + ‖((0 : Base n), w)‖₊ by
      exact le_add_right le_rfl).trans_lt hzw
  calc
    (∑' k : ℕ, (weightedCoefficientSeries p r).sum z k * ((r : ℝ)⁻¹ * w) ^ k) =
        ∑' k : ℕ, p.changeOrigin (z, 0) k (fun _ ↦ lastDirection n) * w ^ k := by
      apply tsum_congr
      intro k
      rw [weightedCoefficientSeries_sum_apply_lastTaylorCoefficient p r z k hrp hzq hzp]
      simp only [lastTaylorCoefficient]
      let c : ℝ := p.changeOrigin (z, 0) k (fun _ ↦ lastDirection n)
      change ((r : ℝ) ^ k * c) * ((r : ℝ)⁻¹ * w) ^ k = c * w ^ k
      rw [mul_pow]
      calc
        ((r : ℝ) ^ k * c) * ((r : ℝ)⁻¹ ^ k * w ^ k) =
            (((r : ℝ) ^ k * (r : ℝ)⁻¹ ^ k) * c) * w ^ k := by ring
        _ = c * w ^ k := by rw [← mul_pow]; simp [hrC]
    _ = (p.changeOrigin (z, 0)).sum (0, w) := by
      unfold FormalMultilinearSeries.sum
      apply tsum_congr
      intro k
      rw [show ((0 : Base n), w) = w • lastDirection n by
        ext <;> simp [lastDirection]]
      rw [(p.changeOrigin (z, 0) k).map_smul_univ]
      simp [Finset.prod_const, smul_eq_mul, mul_comm]
    _ = p.sum (z, w) := by
      rw [p.changeOrigin_eval hzw]
      congr 1
      ext <;> simp

/-- If `p` represents `f` on a ball, weighted evaluation reconstructs `f` on
the explicit common convergence region.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem eval_weightedCoefficientSeries_eq_of_hasFPowerSeriesOnBall {n : ℕ}
    {f : Ambient n → ℝ} (p : FormalMultilinearSeries ℝ (Ambient n) ℝ)
    (r : ℝ≥0) {ρ : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall f p 0 ρ)
    (hr0 : 0 < r) (hrp : (r : ℝ≥0∞) < p.radius)
    (z : Base n) (w : ℝ)
    (hzq : z ∈ Metric.eball (0 : Base n) (weightedCoefficientSeries p r).radius)
    (hzw : (‖(z, (0 : ℝ))‖₊ + ‖((0 : Base n), w)‖₊ : ℝ≥0∞) < ρ)
    (hw : ‖w‖ < r) :
    evalL1PowerSeries ((weightedCoefficientSeries p r).sum z) ((r : ℝ)⁻¹ * w) =
      f (z, w) := by
  rw [eval_weightedCoefficientSeries_eq p r hr0 hrp z w hzq
    (hzw.trans_le hp.r_le) hw]
  symm
  have hball : (z, w) ∈ Metric.eball (0 : Ambient n) ρ := by
    rw [mem_eball_zero_iff]
    have hpair : (‖(z, w)‖₊ : ℝ≥0∞) ≤
      ‖(z, (0 : ℝ))‖₊ + ‖((0 : Base n), w)‖₊ := by
      rw [show (z, w) = (z, (0 : ℝ)) + ((0 : Base n), w) by ext <;> simp]
      exact_mod_cast nnnorm_add_le (z, (0 : ℝ)) ((0 : Base n), w)
    exact hpair.trans_lt hzw
  simpa only [zero_add] using hp.sum hball

end Transformer.AnalyticPreparation

/- Flattened from Transformer.AnalyticPreparation.PolynomialEvaluation -/
/-
# Real analytic preparation: PolynomialEvaluation

Adapted from Bochao Kong's classical-complex-wpt, revision
b4a7273fe5c9752753c52e10494097569089642d:
https://github.com/BochaoKong/classical-complex-wpt
Only the existence proof and its coefficient infrastructure are copied.
The scalar field is real; no complex root or complex differentiation result
is used. Apache-2.0 license: third_party/classical-complex-wpt/LICENSE.
-/


open Filter Finset
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

namespace Transformer.AnalyticPreparation

variable {A I J : Type*} [AddCommMonoid A] [Finset.HasAntidiagonal A]

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem evalL1PowerSeries_smul (c : ℝ) (a : L1Sequence) (w : ℝ) :
    evalL1PowerSeries (c • a) w = c * evalL1PowerSeries a w := by
  change l1EvalOperator w (c • a) = _
  rw [map_smul]
  rfl

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem evalL1PowerSeries_monomialSeq (d : ℕ) {w : ℝ} (hw : ‖w‖ < 1) :
    evalL1PowerSeries (monomialSeq d) w = w ^ d := by
  rw [evalL1PowerSeries_eq_tsum _ hw, tsum_eq_single d]
  · simp [monomialSeq_apply_same]
  · intro k hkd
    simp [monomialSeq_apply_ne hkd]

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem evalL1PowerSeries_eq_sum_fin_of_highShift_eq_zero
    (d : ℕ) (a : L1Sequence) (ha : seqHighShift d a = 0)
    {w : ℝ} (hw : ‖w‖ < 1) :
    evalL1PowerSeries a w = ∑ i : Fin d, a i * w ^ (i : ℕ) := by
  rw [evalL1PowerSeries_eq_tsum _ hw]
  let F : ℕ → ℝ := fun k ↦ a k * w ^ k
  change (∑' k : ℕ, F k) = ∑ i : Fin d, F i
  rw [Fin.sum_univ_eq_sum_range F d]
  apply tsum_eq_sum
  intro k hk
  simp only [Finset.mem_range, not_lt] at hk
  have hcoord := congrArg (fun b : L1Sequence ↦ b (k - d)) ha
  change a ((k - d) + d) = 0 at hcoord
  rw [Nat.sub_add_cancel hk] at hcoord
  dsimp only [F]
  rw [hcoord, zero_mul]

end Transformer.AnalyticPreparation

/- Flattened from Transformer.AnalyticPreparation.GermEvaluation -/
/-
# Real analytic preparation: GermEvaluation

Adapted from Bochao Kong's classical-complex-wpt, revision
b4a7273fe5c9752753c52e10494097569089642d:
https://github.com/BochaoKong/classical-complex-wpt
Only the existence proof and its coefficient infrastructure are copied.
The scalar field is real; no complex root or complex differentiation result
is used. Apache-2.0 license: third_party/classical-complex-wpt/LICENSE.
-/


open Filter Finset
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

namespace Transformer.AnalyticPreparation

variable {A I J : Type*} [AddCommMonoid A] [Finset.HasAntidiagonal A]

/-- On a sufficiently small common neighborhood, evaluating the weighted
moving-coefficient sequence recovers the analytic function represented by the
ambient formal multilinear series.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem eventually_eval_weightedCoefficientSeries_eq_of_hasFPowerSeriesAt
    {n : ℕ} {f : Ambient n → ℝ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (hp : HasFPowerSeriesAt f p 0) (hr0 : 0 < r)
    (hrp : (r : ℝ≥0∞) < p.radius) :
    (fun x : Ambient n ↦
      evalL1PowerSeries ((weightedCoefficientSeries p r).sum x.1)
        ((r : ℝ)⁻¹ * x.2)) =ᶠ[𝓝 0] f := by
  obtain ⟨ρ, hpρ⟩ := hp
  have hzq : ∀ᶠ x : Ambient n in 𝓝 0,
      x.1 ∈ Metric.eball (0 : Base n) (weightedCoefficientSeries p r).radius := by
    have hball := Metric.eball_mem_nhds (0 : Base n)
      (radius_weightedCoefficientSeries_pos p r hrp)
    exact continuousAt_fst.eventually hball
  have hzw : ∀ᶠ x : Ambient n in 𝓝 0,
      (‖(x.1, (0 : ℝ))‖₊ + ‖((0 : Base n), x.2)‖₊ : ℝ≥0∞) < ρ := by
    let s : Ambient n → ℝ≥0∞ := fun x ↦
      (‖(x.1, (0 : ℝ))‖₊ : ℝ≥0∞) +
        (‖((0 : Base n), x.2)‖₊ : ℝ≥0∞)
    have hs : ContinuousAt s 0 := by
      dsimp only [s]
      fun_prop
    have hopen : Set.Iio ρ ∈ 𝓝 (s 0) := by
      apply Iio_mem_nhds
      simpa [s, ambient_zero_eq] using hpρ.r_pos
    simpa only [s] using hs.eventually hopen
  have hw : ∀ᶠ x : Ambient n in 𝓝 0, ‖x.2‖ < r := by
    have hball := Metric.ball_mem_nhds (0 : ℝ) (by exact_mod_cast hr0)
    have hsnd : ∀ᶠ x : Ambient n in 𝓝 0, x.2 ∈ Metric.ball (0 : ℝ) (r : ℝ) :=
      continuousAt_snd.eventually hball
    simpa only [Metric.mem_ball, dist_zero_right] using hsnd
  filter_upwards [hzq, hzw, hw] with x hxq hxρ hxw
  exact eval_weightedCoefficientSeries_eq_of_hasFPowerSeriesOnBall
    p r hpρ hr0 hrp x.1 x.2 hxq hxρ hxw

end Transformer.AnalyticPreparation

/- Flattened from Transformer.AnalyticPreparation.PreparedFunctions -/
/-
# Real analytic preparation: PreparedFunctions

Adapted from Bochao Kong's classical-complex-wpt, revision
b4a7273fe5c9752753c52e10494097569089642d:
https://github.com/BochaoKong/classical-complex-wpt
Only the existence proof and its coefficient infrastructure are copied.
The scalar field is real; no complex root or complex differentiation result
is used. Apache-2.0 license: third_party/classical-complex-wpt/LICENSE.
-/


open Filter Finset
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

namespace Transformer.AnalyticPreparation

variable {A I J : Type*} [AddCommMonoid A] [Finset.HasAntidiagonal A]

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
@[simp] theorem evalL1PowerSeries_zero (a : L1Sequence) :
    evalL1PowerSeries a 0 = a 0 := by
  rw [evalL1PowerSeries_eq_tsum a (by norm_num)]
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    simp [zero_pow hk]

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem evalL1PowerSeries_add (a b : L1Sequence) (w : ℝ) :
    evalL1PowerSeries (a + b) w =
      evalL1PowerSeries a w + evalL1PowerSeries b w := by
  change l1EvalOperator w (a + b) = _
  exact map_add (l1EvalOperator w) a b

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
lemma weighted_scaled_pow (r : ℝ) (hr : r ≠ 0) {d i : ℕ} (hi : i ≤ d)
    (w : ℝ) :
    r ^ (d - i) * w ^ i = r ^ d * (r⁻¹ * w) ^ i := by
  rw [pow_sub₀ r hr hi, mul_pow, inv_pow]
  ring

/-- Lower coefficients of the reconstructed distinguished polynomial. -/
noncomputable def preparationCoefficient {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (hr : (r : ℝ≥0∞) < p.radius) (d : ℕ) (i : Fin d) : Base n → ℝ :=
  fun z ↦ -((r : ℝ) ^ (d - (i : ℕ))) * normalizedPreparationRemainder p r hr d z i

/-- Evaluation of the normalized division quotient in the original
distinguished variable. -/
noncomputable def preparationQuotientEval {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (hr : (r : ℝ≥0∞) < p.radius) (d : ℕ) : Ambient n → ℝ :=
  fun x ↦ evalL1PowerSeries (normalizedPreparationQuotient p r hr d x.1)
    ((r : ℝ)⁻¹ * x.2)

/-- The reconstructed analytic unit. -/
noncomputable def preparationUnit {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (hr : (r : ℝ≥0∞) < p.radius) (d : ℕ) : Ambient n → ℝ :=
  fun x ↦ (originWeightedCoeffs p r hr d * (r : ℝ)⁻¹ ^ d) *
    (preparationQuotientEval p r hr d x)⁻¹

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem analyticAt_preparationCoefficient {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (hr : (r : ℝ≥0∞) < p.radius) (d : ℕ)
    (hq : AnalyticAt ℝ (normalizedPreparationRemainder p r hr d) 0)
    (i : Fin d) : AnalyticAt ℝ (preparationCoefficient p r hr d i) 0 := by
  have hi : AnalyticAt ℝ (fun z : Base n ↦ normalizedPreparationRemainder p r hr d z i) 0 :=
    by
      change AnalyticAt ℝ
        (fun z : Base n ↦ coefficientEval (i : ℕ)
          (normalizedPreparationRemainder p r hr d z)) 0
      simpa [Function.comp_def] using
        ((coefficientEval (i : ℕ)).analyticAt _).comp hq
  exact analyticAt_const.mul hi

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem preparationCoefficient_zero {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (hr : (r : ℝ≥0∞) < p.radius) (d : ℕ)
    (hrem : normalizedPreparationRemainder p r hr d 0 = 0)
    (i : Fin d) : preparationCoefficient p r hr d i 0 = 0 := by
  simp [preparationCoefficient, hrem]

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem preparedPolynomial_preparationCoefficient {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (hr : (r : ℝ≥0∞) < p.radius) (d : ℕ) (hr0 : 0 < r)
    (z : Base n) (w : ℝ) :
    preparedPolynomial d (preparationCoefficient p r hr d) (z, w) =
      (r : ℝ) ^ d *
        ((r : ℝ)⁻¹ ^ d * w ^ d -
          ∑ i : Fin d, normalizedPreparationRemainder p r hr d z i *
            ((r : ℝ)⁻¹ * w) ^ (i : ℕ)) := by
  have hrC : (r : ℝ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hrpow : (r : ℝ) ^ d * (r : ℝ)⁻¹ ^ d = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hrC, one_pow]
  have hlead : (r : ℝ) ^ d * ((r : ℝ)⁻¹ ^ d * w ^ d) = w ^ d := by
    rw [← mul_assoc, hrpow, one_mul]
  rw [preparedPolynomial]
  simp only [preparationCoefficient]
  rw [mul_sub, hlead, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hs := weighted_scaled_pow (r : ℝ) hrC i.isLt.le w
  calc
    (-((r : ℝ) ^ (d - (i : ℕ))) *
          normalizedPreparationRemainder p r hr d z i) * w ^ (i : ℕ) =
        -(normalizedPreparationRemainder p r hr d z i *
          ((r : ℝ) ^ (d - (i : ℕ)) * w ^ (i : ℕ))) := by ring
    _ = -(normalizedPreparationRemainder p r hr d z i *
          ((r : ℝ) ^ d * ((r : ℝ)⁻¹ * w) ^ (i : ℕ))) := by rw [hs]
    _ = -((r : ℝ) ^ d *
          (normalizedPreparationRemainder p r hr d z i *
            ((r : ℝ)⁻¹ * w) ^ (i : ℕ))) := by ring

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem analyticAt_preparationQuotientEval {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (hr : (r : ℝ≥0∞) < p.radius) (d : ℕ)
    (hq : AnalyticAt ℝ (normalizedPreparationQuotient p r hr d) 0) :
    AnalyticAt ℝ (preparationQuotientEval p r hr d) 0 := by
  exact Transformer.AnalyticPreparation.AnalyticAt.evalL1PowerSeries hq (r : ℝ)⁻¹

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem preparationQuotientEval_zero {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (hr : (r : ℝ≥0∞) < p.radius) (d : ℕ) :
    preparationQuotientEval p r hr d 0 =
      normalizedPreparationQuotient p r hr d 0 0 := by
  simp [preparationQuotientEval, ambient_zero_eq]

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem analyticAt_preparationUnit {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (hr : (r : ℝ≥0∞) < p.radius) (d : ℕ)
    (hq : AnalyticAt ℝ (normalizedPreparationQuotient p r hr d) 0)
    (hq0 : normalizedPreparationQuotient p r hr d 0 0 = 1) :
    AnalyticAt ℝ (preparationUnit p r hr d) 0 := by
  have hQ := analyticAt_preparationQuotientEval p r hr d hq
  have hQ0 : preparationQuotientEval p r hr d 0 ≠ 0 := by
    rw [preparationQuotientEval_zero, hq0]
    exact one_ne_zero
  exact analyticAt_const.mul (hQ.inv hQ0)

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem preparationUnit_zero_ne {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (hr : (r : ℝ≥0∞) < p.radius) (d : ℕ)
    (hr0 : 0 < r) (htop : originWeightedCoeffs p r hr d ≠ 0)
    (hq0 : normalizedPreparationQuotient p r hr d 0 0 = 1) :
    preparationUnit p r hr d 0 ≠ 0 := by
  rw [preparationUnit, preparationQuotientEval_zero, hq0, inv_one, mul_one]
  exact mul_ne_zero htop (pow_ne_zero _ (inv_ne_zero (by exact_mod_cast hr0.ne')))

end Transformer.AnalyticPreparation

/- Flattened from Transformer.AnalyticPreparation.PreparationReconstruction -/
/-
# Real analytic preparation: PreparationReconstruction

Adapted from Bochao Kong's classical-complex-wpt, revision
b4a7273fe5c9752753c52e10494097569089642d:
https://github.com/BochaoKong/classical-complex-wpt
Only the existence proof and its coefficient infrastructure are copied.
The scalar field is real; no complex root or complex differentiation result
is used. Apache-2.0 license: third_party/classical-complex-wpt/LICENSE.
-/


open Filter Finset
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

namespace Transformer.AnalyticPreparation

variable {A I J : Type*} [AddCommMonoid A] [Finset.HasAntidiagonal A]

/-- Pointwise reconstruction once sequence division and convergence are
available.  Keeping the convergence hypotheses explicit makes this lemma
reusable for both the public existence and uniqueness arguments.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem preparation_factorization_of_sequence_factorization {n d : ℕ}
    {f : Ambient n → ℝ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (hr : (r : ℝ≥0∞) < p.radius) (hr0 : 0 < r)
    (htop : originWeightedCoeffs p r hr d ≠ 0)
    (z : Base n) (w : ℝ)
    (hfac : monomialSeq d =
      convolution (normalizedPreparationQuotient p r hr d z)
        (analyticNormalizedCoefficientMap p r hr d z) +
          normalizedPreparationRemainder p r hr d z)
    (hsupp : seqHighShift d (normalizedPreparationRemainder p r hr d z) = 0)
    (hw : ‖(r : ℝ)⁻¹ * w‖ < 1)
    (hrecon : evalL1PowerSeries ((weightedCoefficientSeries p r).sum z)
        ((r : ℝ)⁻¹ * w) = f (z, w))
    (hQne : preparationQuotientEval p r hr d (z, w) ≠ 0) :
    f (z, w) = preparationUnit p r hr d (z, w) *
      preparedPolynomial d (preparationCoefficient p r hr d) (z, w) := by
  let t : ℝ := (r : ℝ)⁻¹ * w
  let q : OriginSeq := normalizedPreparationQuotient p r hr d z
  let rem : OriginSeq := normalizedPreparationRemainder p r hr d z
  let C : OriginSeq := (weightedCoefficientSeries p r).sum z
  let D : ℝ := originWeightedCoeffs p r hr d
  have hD : D ≠ 0 := htop
  have hEvalFac := congrArg (fun a : OriginSeq ↦ evalL1PowerSeries a t) hfac
  have hG : analyticNormalizedCoefficientMap p r hr d z = D⁻¹ • C := rfl
  have hseries :
      t ^ d = evalL1PowerSeries q t * (D⁻¹ * evalL1PowerSeries C t) +
        ∑ i : Fin d, rem i * t ^ (i : ℕ) := by
    rw [evalL1PowerSeries_monomialSeq d hw, evalL1PowerSeries_add,
      evalL1PowerSeries_convolution _ _ hw, hG, evalL1PowerSeries_smul,
      evalL1PowerSeries_eq_sum_fin_of_highShift_eq_zero d rem hsupp hw] at hEvalFac
    simpa only [q, rem] using hEvalFac
  rw [preparedPolynomial_preparationCoefficient p r hr d hr0 z w]
  rw [← hrecon]
  simp only [preparationUnit, preparationQuotientEval]
  rw [← mul_pow]
  change evalL1PowerSeries C t =
    (D * (r : ℝ)⁻¹ ^ d) * (evalL1PowerSeries q t)⁻¹ *
      ((r : ℝ) ^ d * (t ^ d - ∑ i : Fin d, rem i * t ^ (i : ℕ)))
  have hrC : (r : ℝ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hQ : evalL1PowerSeries q t ≠ 0 := hQne
  let R : ℝ := ∑ i : Fin d, rem i * t ^ (i : ℕ)
  calc
    evalL1PowerSeries C t =
        D * (evalL1PowerSeries q t)⁻¹ * (t ^ d - R) := by
      rw [hseries]
      field_simp [hD, hQ]
      ring
    _ = (D * (r : ℝ)⁻¹ ^ d) * (evalL1PowerSeries q t)⁻¹ *
        ((r : ℝ) ^ d * (t ^ d - R)) := by
      have hrpow : (r : ℝ) ^ d * (r : ℝ)⁻¹ ^ d = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hrC, one_pow]
      calc
        D * (evalL1PowerSeries q t)⁻¹ * (t ^ d - R) =
            D * (evalL1PowerSeries q t)⁻¹ * (1 * (t ^ d - R)) := by rw [one_mul]
        _ = _ := by rw [← hrpow]; ring

/-- The existence half of classical real Weierstrass preparation, in the
exact public predicate.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem exists_isWeierstrassPreparation {n d : ℕ} {f : Ambient n → ℝ}
    (hf : AnalyticAt ℝ f 0) (horder : ExactOrderInLastVariable f d) :
    ∃ (a : Fin d → Base n → ℝ) (u : Ambient n → ℝ),
      IsWeierstrassPreparation f d a u := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨r, hr, hr0, htop, hq, hrem, hfac, hrem0, hq0⟩ :=
    exists_normalizedPreparationSequences p hp horder
  let a : Fin d → Base n → ℝ := preparationCoefficient p r hr d
  let u : Ambient n → ℝ := preparationUnit p r hr d
  refine ⟨a, u, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact analyticAt_preparationCoefficient p r hr d hrem i
  · intro i
    exact preparationCoefficient_zero p r hr d hrem0 i
  · exact analyticAt_preparationUnit p r hr d hq hq0
  · exact preparationUnit_zero_ne p r hr d hr0 htop hq0
  · have hfac' : ∀ᶠ x : Ambient n in 𝓝 0,
        monomialSeq d = convolution (normalizedPreparationQuotient p r hr d x.1)
            (analyticNormalizedCoefficientMap p r hr d x.1) +
              normalizedPreparationRemainder p r hr d x.1 ∧
        seqHighShift d (normalizedPreparationRemainder p r hr d x.1) = 0 :=
      (continuousAt_fst : ContinuousAt (fun x : Ambient n ↦ x.1) 0).eventually hfac
    have hrecon :=
      eventually_eval_weightedCoefficientSeries_eq_of_hasFPowerSeriesAt
        p r hp hr0 hr
    have hscaled : ∀ᶠ x : Ambient n in 𝓝 0, ‖(r : ℝ)⁻¹ * x.2‖ < 1 := by
      have hc : ContinuousAt (fun x : Ambient n ↦ (r : ℝ)⁻¹ * x.2) 0 := by
        fun_prop
      have hb := Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1)
      have hb' : Metric.ball (0 : ℝ) 1 ∈
          nhds ((fun x : Ambient n ↦ (r : ℝ)⁻¹ * x.2) 0) := by
        simpa [ambient_zero_eq] using hb
      have he := hc.eventually hb'
      simpa only [Metric.mem_ball, dist_zero_right] using he
    have hQne : ∀ᶠ x : Ambient n in 𝓝 0,
        preparationQuotientEval p r hr d x ≠ 0 := by
      have hQa := analyticAt_preparationQuotientEval p r hr d hq
      apply hQa.continuousAt.eventually_ne
      rw [preparationQuotientEval_zero, hq0]
      exact one_ne_zero
    filter_upwards [hfac', hrecon, hscaled, hQne] with x hx hrec hxw hxQ
    simpa only [a, u] using
      preparation_factorization_of_sequence_factorization p r hr hr0 htop
        x.1 x.2 hx.1 hx.2 hxw hrec hxQ

end Transformer.AnalyticPreparation

/- Flattened from Transformer.AnalyticPreparation.SequenceExamples -/
/-
# Joint witnesses for coefficient sequence hypotheses

Concrete embeddings, monomials, small divisor tails, and convergent scalar
evaluation supply the hypotheses of the copied sequence lemmas. Auxiliary
examples for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2.
-/


open scoped ENNReal NNReal Topology

namespace Transformer.AnalyticPreparation

/-- The successor embedding omits the zero index, as required by both
off-range embedding lemmas. Appendix D.1 of arXiv:2510.22026v2. -/
example : ∃ e : ℕ ↪ ℕ, 0 ∉ Set.range e ∧
    L1Coeff.embedFun e (monomialSeq 1) 0 = 0 ∧
    L1Coeff.embed e (monomialSeq 1) 0 = 0 := by
  let e : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
  have h : 0 ∉ Set.range e := by rintro ⟨n, hn⟩; exact Nat.succ_ne_zero n hn
  exact ⟨e, h, L1Coeff.embedFun_apply_of_not_mem e _ _ h,
    L1Coeff.embed_apply_of_not_mem e _ _ h⟩

/-- A zero operator perturbation and nonzero linear right-hand side
satisfy the analytic inverse-operator hypotheses. Appendix D.1 of
arXiv:2510.22026v2. -/
example : AnalyticAt ℝ (fun x : ℝ =>
    Ring.inverse (1 + (0 : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ)) x)
      ((ContinuousLinearMap.id ℝ ℝ) x)) 0 := by
  exact analyticAt_inverseOneAdd_apply 0 (ContinuousLinearMap.id ℝ ℝ) 0 (by simp)

/-- Both sides of the cutoff and shift index conditions occur for a
degree-one monomial. Appendix D.1 of arXiv:2510.22026v2. -/
example : seqLowShift 1 (monomialSeq 1) 0 = 0 ∧
    seqLowShift 1 (monomialSeq 1) 2 = monomialSeq 1 1 ∧
    seqLowCut 1 (monomialSeq 1) 0 = monomialSeq 1 0 ∧
    seqLowCut 1 (monomialSeq 1) 1 = 0 := by
  exact ⟨seqLowShift_apply_of_lt _ _ (by norm_num),
    seqLowShift_apply_of_le _ _ (by norm_num),
    seqLowCut_apply_of_lt _ _ (by norm_num), seqLowCut_apply_of_le _ _ le_rfl⟩

/-- The small-tail assumption of all sequence division identities and
analytic quotient/remainder maps is jointly satisfiable with a nonzero
dividend. Appendix D.1 of arXiv:2510.22026v2. -/
example : ∃ p f : OriginSeq, ‖p‖ < 1 ∧ f ≠ 0 ∧
    AnalyticAt ℝ (seqDivisionQuotientGlobal 1) (p, f) ∧
    AnalyticAt ℝ (seqDivisionRemainderGlobal 1) (p, f) ∧
    f = seqLowShift 1 (seqDivisionQuotientGlobal 1 (p, f)) +
      convolution (seqDivisionQuotientGlobal 1 (p, f)) p +
        seqDivisionRemainderGlobal 1 (p, f) ∧
    seqHighShift 1 (seqDivisionRemainderGlobal 1 (p, f)) = 0 := by
  have hp : ‖(0 : OriginSeq)‖ < 1 := by simp
  have hf : monomialSeq 1 ≠ 0 := by
    intro hzero
    have heq := congrArg (fun f : OriginSeq => f 1) hzero
    simp at heq
  exact ⟨0, monomialSeq 1, hp, hf,
    analyticAt_seqDivisionQuotientGlobal _ _ hp,
    analyticAt_seqDivisionRemainderGlobal _ _ hp,
    seqDivisionGlobal_factorization _ _ _ hp, seqHighShift_divisionRemainderGlobal _ _ _ hp⟩

/-- The normalization and positive small-weight assumptions are jointly
satisfiable at exact degree one. Appendix D.1 of arXiv:2510.22026v2. -/
example : ∃ (f : OriginSeq) (t : ℝ≥0) (ht : t ≤ 1), 0 < t ∧
    (∀ j < 1, f j = 0) ∧ f 1 ≠ 0 ∧
    ‖normalizedScale t ht f 1 - monomialSeq 1‖ ≤
      ((t : ℝ) / ‖f 1‖) * ‖f‖ ∧
    ‖(normalizedScale t ht f 1 - monomialSeq 1) 2‖ ≤
      ((t : ℝ) / ‖f 1‖) * ‖f 2‖ := by
  have ht : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  have ht0 : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hlow : ∀ j < 1, monomialSeq 1 j = 0 := by
    intro j hj
    exact monomialSeq_apply_ne (ne_of_lt hj)
  have hfd : monomialSeq 1 1 ≠ 0 := by simp
  exact ⟨monomialSeq 1, 1 / 2, ht, ht0, hlow, hfd,
    norm_normalizedScale_sub_monomial_le ht ht0 _ _ hlow hfd,
    normalizedScale_sub_monomial_apply_lt ht ht0 _ _ _ hlow hfd⟩

/-- Evaluation converges at a nonzero point of the unit interval, and a
degree-one sequence has no terms of degree at least two. The analytic
coefficient family is nonconstant. Appendix D.1 of arXiv:2510.22026v2. -/
example : Summable (fun k : ℕ => monomialSeq 1 k * (1 / 2 : ℝ) ^ k) ∧
    evalL1PowerSeries (monomialSeq 1) (1 / 2) = (1 / 2 : ℝ) ^ 1 ∧
    AnalyticAt ℝ (fun x : ℝ × ℝ =>
      evalL1PowerSeries (x.1 • monomialSeq 1) x.2) 0 := by
  have hw : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hq : AnalyticAt ℝ (fun x : ℝ => x • monomialSeq 1) 0 :=
    (ContinuousLinearMap.toSpanSingleton ℝ (monomialSeq 1)).analyticAt 0
  refine ⟨summable_l1_mul_pow _ hw.le, evalL1PowerSeries_monomialSeq _ hw, ?_⟩
  simpa using Transformer.AnalyticPreparation.AnalyticAt.evalL1PowerSeries hq 1

end Transformer.AnalyticPreparation

/- Flattened from Transformer.AnalyticPreparation.CoefficientExamples -/
/-
# Joint witnesses for analytic preparation hypotheses

The energy `w² + z₀²` supplies a nonconstant, singular analytic example.
The same convergent series and positive radius satisfy the exact-order,
majorant, normalization, analytic quotient, and analytic remainder inputs.
Auxiliary examples for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2.
-/


open Filter
open scoped ENNReal NNReal Topology

namespace Transformer.AnalyticPreparation

/-- The quadratic energy simultaneously supplies an actual analytic
power series, exact order two, and all origin normalization and division
hypotheses. Appendix D.1 of arXiv:2510.22026v2. -/
example : ∃ p : FormalMultilinearSeries ℝ (Ambient 1) ℝ,
    HasFPowerSeriesAt (fun x : Ambient 1 => x.2 ^ 2 + (x.1 0) ^ 2) p 0 ∧
    ExactOrderInLastVariable (fun x : Ambient 1 => x.2 ^ 2 + (x.1 0) ^ 2) 2 ∧
    ∃ (r : ℝ≥0) (hr : (r : ℝ≥0∞) < p.radius), 0 < r ∧
      originWeightedCoeffs p r hr 2 ≠ 0 ∧
      (∀ k < 2, originWeightedCoeffs p r hr k = 0) ∧
      ‖analyticNormalizedCoefficientMap p r hr 2 0 - monomialSeq 2‖ < (1 : ℝ) / 2 ∧
      AnalyticAt ℝ (analyticNormalizedCoefficientMap p r hr 2) 0 ∧
      (∀ᶠ z in nhds (0 : Base 1),
        ‖analyticNormalizedCoefficientMap p r hr 2 z - monomialSeq 2‖ < 1) ∧
      ‖normalizedPreparationTail p r hr 2 0‖ < 1 ∧
      AnalyticAt ℝ (normalizedPreparationQuotient p r hr 2) 0 ∧
      AnalyticAt ℝ (normalizedPreparationRemainder p r hr 2) 0 ∧
      normalizedPreparationRemainder p r hr 2 0 = 0 ∧
      normalizedPreparationQuotient p r hr 2 0 0 = 1 := by
  let f : Ambient 1 → ℝ := fun x => x.2 ^ 2 + (x.1 0) ^ 2
  have hz : AnalyticAt ℝ (fun x : Ambient 1 => x.1 0) 0 := by
    let L : Ambient 1 →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (0 : Fin 1)).comp (ContinuousLinearMap.fst ℝ (Base 1) ℝ)
    exact L.analyticAt 0
  have hf : AnalyticAt ℝ f 0 := (analyticAt_snd.fun_pow 2).add (hz.fun_pow 2)
  have hslice : lastSlice f = fun t : ℝ => t ^ 2 := by funext t; simp [lastSlice, f]
  have hord : analyticOrderAt (fun t : ℝ => t ^ 2) 0 = 2 := by
    simpa [Pi.pow_def] using analyticOrderAt_pow (analyticAt_id (𝕜 := ℝ) (z := 0)) 2
  have horder : ExactOrderInLastVariable f 2 := by
    rw [ExactOrderInLastVariable, hslice]
    exact (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
      (analyticAt_id.fun_pow 2)).mp hord
  obtain ⟨p, hp⟩ := hf
  obtain ⟨r, hr, hr0, htop, han, hclose, hnear⟩ :=
    exists_normalizedAnalyticCoefficientMap p hp horder
  have hsmall : ‖normalizedPreparationTail p r hr 2 0‖ < 1 :=
    hclose.trans (by norm_num)
  exact ⟨p, hp, horder, r, hr, hr0, htop,
    fun k hk => originWeightedCoeffs_low_eq_zero p hp horder r hr hk,
    hclose, han, hnear, hsmall, analyticAt_normalizedPreparationQuotient p r hr 2 hsmall,
    analyticAt_normalizedPreparationRemainder p r hr 2 hsmall,
    normalizedPreparationRemainder_zero p hp horder r hr0 hr hsmall,
    normalizedPreparationQuotient_zero_apply_zero p hp horder r hr0 hr hsmall⟩

/-- A linear series has infinite radius, so positive weights and both
simultaneous reconstruction ball conditions are satisfiable. The
majorants and moving-coefficient evaluation are exercised at the origin.
Appendix D.1 of arXiv:2510.22026v2. -/
example : ∃ (p : FormalMultilinearSeries ℝ (Ambient 1) ℝ) (r : ℝ≥0),
    0 < r ∧ (r : ℝ≥0∞) < p.radius ∧
    HasFPowerSeriesAt (fun x : Ambient 1 => x.2) p 0 ∧
    Summable (fun k : ℕ => ‖p.changeOriginSeries k 0‖₊ * r ^ k) ∧
    (0 : Base 1) ∈ Metric.eball 0 (weightedCoefficientSeries p r).radius ∧
    ((0 : Base 1), (0 : ℝ)) ∈ Metric.eball (0 : Ambient 1) p.radius ∧
    evalL1PowerSeries ((weightedCoefficientSeries p r).sum 0)
      ((r : ℝ)⁻¹ * 0) = 0 := by
  let L : Ambient 1 →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (Base 1) ℝ
  let p := L.fpowerSeries 0
  have hp : HasFPowerSeriesAt (fun x : Ambient 1 => x.2) p 0 := L.hasFPowerSeriesAt 0
  obtain ⟨r, hr0E, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.radius_pos
  have hr0 : 0 < r := by exact_mod_cast hr0E
  have hq : (0 : Base 1) ∈ Metric.eball 0 (weightedCoefficientSeries p r).radius := by
    simpa only [Metric.mem_eball, edist_self] using radius_weightedCoefficientSeries_pos p r hr
  have hball : ((0 : Base 1), (0 : ℝ)) ∈ Metric.eball (0 : Ambient 1) p.radius := by
    simpa only [← ambient_zero_eq, Metric.mem_eball, edist_self] using hp.radius_pos
  have hrec := eventually_eval_weightedCoefficientSeries_eq_of_hasFPowerSeriesAt p r hp hr0 hr
  refine ⟨p, r, hr0, hr, hp, summable_nnnorm_changeOriginSeries_mul_pow p r hr 0,
    hq, hball, ?_⟩
  simpa only [ambient_zero_eq] using hrec.self_of_nhds

/-- Degree zero is a genuine nonvanishing unit case, and is also
satisfiable in the public preparation theorem. Appendix D.1 of
arXiv:2510.22026v2. -/
example : ∃ (a : Fin 0 → Base 1 → ℝ) (u : Ambient 1 → ℝ),
    IsWeierstrassPreparation (fun _ : Ambient 1 => (1 : ℝ)) 0 a u := by
  apply exists_isWeierstrassPreparation analyticAt_const
  constructor
  · intro k hk
    omega
  · simp [lastSlice]

end Transformer.AnalyticPreparation

/- Flattened from Transformer.AnalyticPreparation.FiniteFibers -/
/-
# Finite fibers of prepared zero sets

After preparation, projection of an analytic zero set along the distinguished
variable has finite fibers on a neighborhood. This is the finite-root input
needed to lift parameter curves; existence of ramified analytic root branches
is a further step.
-/


open Filter
open scoped BigOperators Topology

noncomputable section

namespace Transformer.AnalyticPreparation

/-- The actual polynomial in the distinguished variable at fixed
parameters. Auxiliary construction for Appendix D.1, `lem: loj`, of
arXiv:2510.22026v2. -/
def distinguishedPolynomial {n : ℕ} (d : ℕ) (a : Fin d → Base n → ℝ)
    (z : Base n) : Polynomial ℝ :=
  Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (a i z) * Polynomial.X ^ (i : ℕ)

/-- Polynomial evaluation agrees with the prepared analytic expression.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem distinguishedPolynomial_eval {n : ℕ} (d : ℕ)
    (a : Fin d → Base n → ℝ) (z : Base n) (w : ℝ) :
    (distinguishedPolynomial d a z).eval w = preparedPolynomial d a (z, w) := by
  simp [distinguishedPolynomial, preparedPolynomial, Polynomial.eval_finsetSum]

/-- The distinguished polynomial is monic of the specified leading
degree and hence is nonzero for every parameter value. Auxiliary for
Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem distinguishedPolynomial_monic {n : ℕ} (d : ℕ)
    (a : Fin d → Base n → ℝ) (z : Base n) :
    (distinguishedPolynomial d a z).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt (fun i => a i z))

/-- An actual analytic preparation has finite distinguished-variable
zero fibers on a neighborhood of the origin. The assertion uses the
nonvanishing analytic unit, so it applies to the original zero set.
Auxiliary for the singular curve-selection step in Appendix D.1,
`lem: loj`, of arXiv:2510.22026v2. -/
theorem prepared_zero_fibers_finite {n d : ℕ} (f : Ambient n → ℝ)
    (a : Fin d → Base n → ℝ) (u : Ambient n → ℝ)
    (hprep : IsWeierstrassPreparation f d a u) :
    ∃ r > 0, ∀ z : Base n,
      Set.Finite {w : ℝ | (z, w) ∈ Metric.ball (0 : Ambient n) r ∧ f (z, w) = 0} := by
  have hunit : ∀ᶠ x in nhds (0 : Ambient n), u x ≠ 0 :=
    hprep.2.2.1.continuousAt.eventually_ne hprep.2.2.2.1
  have hzero : ∀ᶠ x in nhds (0 : Ambient n),
      f x = 0 ↔ (distinguishedPolynomial d a x.1).eval x.2 = 0 := by
    filter_upwards [hprep.2.2.2.2, hunit] with x hx hu
    rw [hx, mul_eq_zero, or_iff_right hu, distinguishedPolynomial_eval]
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hzero
  refine ⟨r, hr, fun z => ?_⟩
  have hfinite := Polynomial.finite_setOfPred_isRoot
    (distinguishedPolynomial_monic d a z).ne_zero
  apply hfinite.subset
  intro w hw
  exact (hball (Metric.mem_ball.mp hw.1)).mp hw.2

/-- The prepared quadratic `w² + z₀²` is an analytic energy with exact
distinguished order two. Its preparation exercises finite fibers of the
original analytic zero set. Appendix D.1 of arXiv:2510.22026v2. -/
example : ∃ r > 0, ∀ z : Base 1,
    Set.Finite {w : ℝ | (z, w) ∈ Metric.ball (0 : Ambient 1) r ∧
      w ^ 2 + (z 0) ^ 2 = 0} := by
  let f : Ambient 1 → ℝ := fun x => x.2 ^ 2 + (x.1 0) ^ 2
  let L : Ambient 1 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 1)).comp (ContinuousLinearMap.fst ℝ (Base 1) ℝ)
  have hf : AnalyticAt ℝ f 0 :=
    (analyticAt_snd.fun_pow 2).add ((L.analyticAt 0).fun_pow 2)
  have hslice : lastSlice f = fun t : ℝ => t ^ 2 := by funext t; simp [lastSlice, f]
  have hord : analyticOrderAt (fun t : ℝ => t ^ 2) 0 = 2 := by
    simpa [Pi.pow_def] using analyticOrderAt_pow (analyticAt_id (𝕜 := ℝ) (z := 0)) 2
  have horder : ExactOrderInLastVariable f 2 := by
    rw [ExactOrderInLastVariable, hslice]
    exact (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
      (analyticAt_id.fun_pow 2)).mp hord
  obtain ⟨a, u, hprep⟩ := exists_isWeierstrassPreparation hf horder
  exact prepared_zero_fibers_finite f a u hprep

end Transformer.AnalyticPreparation

/- Flattened from Transformer.AnalyticPreparation.PreparedPolynomialSequences -/
/-
# Real analytic preparation: PreparedPolynomialSequences

Adapted from Bochao Kong's classical-complex-wpt, revision
b4a7273fe5c9752753c52e10494097569089642d, PreparationUniqueness.lean.
The scalar field is real; only the required division infrastructure is copied.
Apache-2.0 licenses: third_party/classical-complex-wpt/LICENSE and
third_party/LocalComplexGeometry/LICENSE.
-/


open Filter
open scoped BigOperators ENNReal NNReal Topology

noncomputable section
namespace Transformer.AnalyticPreparation

/-- The normalized weighted low-degree tail of a prepared polynomial.  Its
`i`-th coordinate is `r^i / r^d * a_i(z)`; adding the shifted constant
sequence gives the coefficients of `r^{-d} P(z,rw)`.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
noncomputable def preparedTailSeq {n : ℕ} (r : ℝ≥0) (d : ℕ)
    (a : Fin d → Base n → ℝ) (z : Base n) : L1Sequence :=
  ∑ i : Fin d, (((r : ℝ) ^ d)⁻¹ * (r : ℝ) ^ (i : ℕ)) •
    lp.single 1 (i : ℕ) (a i z)

set_option maxHeartbeats 5000000 in
/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
@[simp] theorem preparedTailSeq_apply_fin {n d : ℕ} (r : ℝ≥0)
    (a : Fin d → Base n → ℝ) (z : Base n) (i : Fin d) :
    preparedTailSeq r d a z (i : ℕ) =
      (((r : ℝ) ^ d)⁻¹ * (r : ℝ) ^ (i : ℕ)) * a i z := by
  classical
  change (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 (i : ℕ))
    (∑ j : Fin d, (((r : ℝ) ^ d)⁻¹ * (r : ℝ) ^ (j : ℕ)) •
      lp.single 1 (j : ℕ) (a j z)) = _
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_smul]
    change (((r : ℝ) ^ d)⁻¹ * (r : ℝ) ^ (i : ℕ)) *
      ((lp.single 1 (i : ℕ) (a i z) : L1Sequence) (i : ℕ)) = _
    rw [lp.single_apply_self]
  · intro j hj hji
    have hval : (j : ℕ) ≠ (i : ℕ) := by
      exact fun h ↦ hji (Fin.ext h)
    rw [map_smul]
    change _ * ((lp.single 1 (j : ℕ) (a j z) : L1Sequence) (i : ℕ)) = 0
    have hs : ((lp.single 1 (j : ℕ) (a j z) : L1Sequence) (i : ℕ)) = 0 :=
      lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 1 (j : ℕ) (a j z) hval.symm
    rw [hs, mul_zero]
  · simp

set_option maxHeartbeats 5000000 in
/-- Prepared tails have no coefficients in degrees at least `d`.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
@[simp] theorem seqHighShift_preparedTailSeq {n d : ℕ} (r : ℝ≥0)
    (a : Fin d → Base n → ℝ) (z : Base n) :
    seqHighShift d (preparedTailSeq r d a z) = 0 := by
  classical
  apply lp.ext
  funext k
  change (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 (k + d))
    (∑ i : Fin d, (((r : ℝ) ^ d)⁻¹ * (r : ℝ) ^ (i : ℕ)) •
      lp.single 1 (i : ℕ) (a i z)) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have hne : (i : ℕ) ≠ k + d := by omega
  rw [map_smul]
  change _ * ((lp.single 1 (i : ℕ) (a i z) : L1Sequence) (k + d)) = 0
  have hs : ((lp.single 1 (i : ℕ) (a i z) : L1Sequence) (k + d)) = 0 :=
    lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 1 (i : ℕ) (a i z) hne.symm
  rw [hs, mul_zero]

/-- The prepared tail varies analytically with the base point.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem analyticAt_preparedTailSeq {n d : ℕ} (r : ℝ≥0)
    (a : Fin d → Base n → ℝ) (ha : ∀ i, AnalyticAt ℝ (a i) 0) :
    AnalyticAt ℝ (preparedTailSeq r d a) 0 := by
  classical
  have hsum : AnalyticAt ℝ
      (∑ i : Fin d, fun z ↦ (((r : ℝ) ^ d)⁻¹ * (r : ℝ) ^ (i : ℕ)) •
        (lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 1 (i : ℕ)) (a i z)) 0 := by
    apply Finset.univ.analyticAt_sum
    intro i hi
    let single : ℝ →L[ℝ] L1Sequence :=
      lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 1 (i : ℕ)
    have hs : AnalyticAt ℝ (fun z ↦ single (a i z)) 0 :=
      (single.analyticAt (a i 0)).comp (f := a i) (ha i)
    have hscaled : AnalyticAt ℝ
        (((((r : ℝ) ^ d)⁻¹ * (r : ℝ) ^ (i : ℕ))) •
          (fun z ↦ single (a i z))) 0 := hs.const_smul
    have heq : (((((r : ℝ) ^ d)⁻¹ * (r : ℝ) ^ (i : ℕ))) •
          (fun z ↦ single (a i z))) =
        (fun z ↦ ((((r : ℝ) ^ d)⁻¹ * (r : ℝ) ^ (i : ℕ))) • single (a i z)) := by
      rfl
    change AnalyticAt ℝ
      (fun z ↦ ((((r : ℝ) ^ d)⁻¹ * (r : ℝ) ^ (i : ℕ))) • single (a i z)) 0
    rw [← heq]
    exact hscaled
  change AnalyticAt ℝ (fun z ↦ preparedTailSeq r d a z) 0
  have heq : (fun z ↦ preparedTailSeq r d a z) =
      ∑ i : Fin d, fun z ↦ (((r : ℝ) ^ d)⁻¹ * (r : ℝ) ^ (i : ℕ)) •
        (lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 1 (i : ℕ)) (a i z) := by
    funext z
    simp only [preparedTailSeq, Finset.sum_apply,
      lp.singleContinuousLinearMap_apply]
  rw [heq]
  exact hsum

/-- Since all prepared coefficients vanish at the base origin, every fixed
positive weighted tail is small on a sufficiently small base neighborhood.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem eventually_norm_preparedTailSeq_lt_one {n d : ℕ} (r : ℝ≥0)
    (a : Fin d → Base n → ℝ)
    (ha : ∀ i, AnalyticAt ℝ (a i) 0) (ha0 : ∀ i, a i 0 = 0) :
    ∀ᶠ z in nhds (0 : Base n), ‖preparedTailSeq r d a z‖ < 1 := by
  have hzero : preparedTailSeq r d a 0 = 0 := by
    classical
    unfold preparedTailSeq
    simp [ha0]
  have hcont := (analyticAt_preparedTailSeq r a ha).continuousAt
  have hopen : Metric.ball (0 : L1Sequence) 1 ∈
      nhds (preparedTailSeq r d a 0) := by
    rw [hzero]
    exact Metric.isOpen_ball.mem_nhds (by simp)
  filter_upwards [hcont.eventually hopen] with z hz
  simpa [Metric.mem_ball, dist_zero_right] using hz

/-- Evaluation of the normalized prepared-polynomial coefficient sequence.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem eval_preparedPolynomialSeq {n d : ℕ} (r : ℝ≥0) (hr : 0 < r)
    (a : Fin d → Base n → ℝ) (z : Base n) {w : ℝ} (hw : ‖w‖ < 1) :
    evalL1PowerSeries (monomialSeq d + preparedTailSeq r d a z) w =
      (((r : ℝ) ^ d)⁻¹) * preparedPolynomial d a (z, (r : ℝ) * w) := by
  rw [evalL1PowerSeries_add,
    evalL1PowerSeries_monomialSeq d hw]
  rw [evalL1PowerSeries_eq_sum_fin_of_highShift_eq_zero d _
    (seqHighShift_preparedTailSeq r a z) hw]
  rw [preparedPolynomial]
  simp only [preparedTailSeq_apply_fin, mul_pow]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · have hrC : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero d hrC), one_mul]
  · apply Finset.sum_congr rfl
    intro i hi
    ring


end Transformer.AnalyticPreparation

/- Flattened from Transformer.AnalyticPreparation.AnalyticDivisionSequences -/
/-
# Real analytic preparation: AnalyticDivisionSequences

Adapted from LocalComplexGeometry, revision
029697242294aea7989bf5d391199696a43490df, WPTBridge/DivisionCore.lean.
The scalar field is real; only the required division infrastructure is copied.
Apache-2.0 licenses: third_party/classical-complex-wpt/LICENSE and
third_party/LocalComplexGeometry/LICENSE.
-/


open Filter
open scoped BigOperators ENNReal NNReal Topology

noncomputable section
namespace Transformer.AnalyticPreparation

/-- Analytic divisor-tail/dividend input for WPT's total sequence division maps.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
def divisionInput {n d : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (a : Fin d → Base n → ℝ) (z : Base n) : L1Sequence × L1Sequence :=
  (preparedTailSeq r d a z, (weightedCoefficientSeries p r).sum z)

/-- Sequence quotient supplied by the pinned WPT division operator.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
def quotientSeq {n d : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (a : Fin d → Base n → ℝ) (z : Base n) : L1Sequence :=
  seqDivisionQuotientGlobal d (divisionInput p r a z)

/-- Sequence remainder supplied by the pinned WPT division operator.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
def remainderSeq {n d : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (a : Fin d → Base n → ℝ) (z : Base n) : L1Sequence :=
  seqDivisionRemainderGlobal d (divisionInput p r a z)

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem preparedTailSeq_zero {n d : ℕ} (r : ℝ≥0)
    (a : Fin d → Base n → ℝ) (ha0 : ∀ i, a i 0 = 0) :
    preparedTailSeq r d a 0 = 0 := by
  classical
  unfold preparedTailSeq
  simp [ha0]

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem norm_divisionInput_fst_zero_lt_one {n d : ℕ} (r : ℝ≥0)
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ)
    (a : Fin d → Base n → ℝ) (ha0 : ∀ i, a i 0 = 0) :
    ‖(divisionInput p r a 0).1‖ < 1 := by
  simp [divisionInput, preparedTailSeq_zero r a ha0]

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem analyticAt_divisionInput {n d : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (hrp : (r : ℝ≥0∞) < p.radius)
    (a : Fin d → Base n → ℝ) (ha : ∀ i, AnalyticAt ℝ (a i) 0) :
    AnalyticAt ℝ (divisionInput p r a) 0 := by
  exact (analyticAt_preparedTailSeq r a ha).prod
    (analyticAt_weightedCoefficientSeries_sum p r hrp)

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem analyticAt_quotientSeq {n d : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (hrp : (r : ℝ≥0∞) < p.radius)
    (a : Fin d → Base n → ℝ) (ha : ∀ i, AnalyticAt ℝ (a i) 0)
    (ha0 : ∀ i, a i 0 = 0) :
    AnalyticAt ℝ (quotientSeq p r a) 0 := by
  have hout := analyticAt_seqDivisionQuotientGlobal d (divisionInput p r a 0)
    (norm_divisionInput_fst_zero_lt_one r p a ha0)
  exact hout.comp (analyticAt_divisionInput p r hrp a ha)

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem analyticAt_remainderSeq {n d : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (hrp : (r : ℝ≥0∞) < p.radius)
    (a : Fin d → Base n → ℝ) (ha : ∀ i, AnalyticAt ℝ (a i) 0)
    (ha0 : ∀ i, a i 0 = 0) :
    AnalyticAt ℝ (remainderSeq p r a) 0 := by
  have hout := analyticAt_seqDivisionRemainderGlobal d (divisionInput p r a 0)
    (norm_divisionInput_fst_zero_lt_one r p a ha0)
  exact hout.comp (analyticAt_divisionInput p r hrp a ha)


end Transformer.AnalyticPreparation

/- Flattened from Transformer.AnalyticPreparation.AnalyticDivisionFunctions -/
/-
# Real analytic preparation: AnalyticDivisionFunctions

Adapted from LocalComplexGeometry, revision
029697242294aea7989bf5d391199696a43490df, WPTBridge/Division.lean.
The scalar field is real; only the required division infrastructure is copied.
Apache-2.0 licenses: third_party/classical-complex-wpt/LICENSE and
third_party/LocalComplexGeometry/LICENSE.
-/


open Filter
open scoped BigOperators ENNReal NNReal Topology

noncomputable section
namespace Transformer.AnalyticPreparation

/-- The analytic quotient reconstructed in the original distinguished variable.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
def analyticDivisionQuotient {n d : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (a : Fin d → Base n → ℝ) (x : Ambient n) : ℝ :=
  (((r : ℝ) ^ d)⁻¹) *
    evalL1PowerSeries (quotientSeq p r a x.1) ((r : ℝ)⁻¹ * x.2)

/-- The `i`-th remainder coefficient, rescaled back to the original variable.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
def analyticDivisionRemainderCoefficient {n d : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (a : Fin d → Base n → ℝ) (i : Fin d) (z : Base n) : ℝ :=
  remainderSeq p r a z (i : ℕ) * (r : ℝ)⁻¹ ^ (i : ℕ)

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem analyticAt_analyticDivisionQuotient {n d : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (hrp : (r : ℝ≥0∞) < p.radius)
    (a : Fin d → Base n → ℝ) (ha : ∀ i, AnalyticAt ℝ (a i) 0)
    (ha0 : ∀ i, a i 0 = 0) :
    AnalyticAt ℝ (analyticDivisionQuotient p r a) 0 := by
  have heval := Transformer.AnalyticPreparation.AnalyticAt.evalL1PowerSeries
    (analyticAt_quotientSeq p r hrp a ha ha0) ((r : ℝ)⁻¹)
  exact analyticAt_const.mul heval

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem analyticAt_analyticDivisionRemainderCoefficient {n d : ℕ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (hrp : (r : ℝ≥0∞) < p.radius)
    (a : Fin d → Base n → ℝ) (ha : ∀ i, AnalyticAt ℝ (a i) 0)
    (ha0 : ∀ i, a i 0 = 0) (i : Fin d) :
    AnalyticAt ℝ (analyticDivisionRemainderCoefficient p r a i) 0 := by
  have hrem := analyticAt_remainderSeq p r hrp a ha ha0
  have hcoord : AnalyticAt ℝ (fun z : Base n ↦ remainderSeq p r a z (i : ℕ)) 0 := by
    change AnalyticAt ℝ
      (fun z : Base n ↦ coefficientEval (i : ℕ) (remainderSeq p r a z)) 0
    exact ((coefficientEval (i : ℕ)).analyticAt _).comp hrem
  exact hcoord.mul analyticAt_const

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem analyticDivision_pointwise {n d : ℕ}
    {h : Ambient n → ℝ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ) (r : ℝ≥0)
    (hr0 : 0 < r)
    (a : Fin d → Base n → ℝ)
    (z : Base n) (w : ℝ)
    (hsmall : ‖preparedTailSeq r d a z‖ < 1)
    (hw : ‖(r : ℝ)⁻¹ * w‖ < 1)
    (hreconstruct :
      evalL1PowerSeries ((weightedCoefficientSeries p r).sum z)
        ((r : ℝ)⁻¹ * w) = h (z, w)) :
    h (z, w) =
      analyticDivisionQuotient p r a (z, w) * preparedPolynomial d a (z, w) +
        ∑ i : Fin d, analyticDivisionRemainderCoefficient p r a i z * w ^ (i : ℕ) := by
  let tail : L1Sequence := preparedTailSeq r d a z
  let dividend : L1Sequence := (weightedCoefficientSeries p r).sum z
  let quotient : L1Sequence := quotientSeq p r a z
  let remainder : L1Sequence := remainderSeq p r a z
  let t : ℝ := (r : ℝ)⁻¹ * w
  have hrC : (r : ℝ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hrt : (r : ℝ) * t = w := by
    simp [t, hrC]
  have hseq : dividend =
      seqLowShift d quotient + convolution quotient tail + remainder := by
    simpa only [tail, dividend, quotient, remainder, quotientSeq, remainderSeq,
      divisionInput] using
      seqDivisionGlobal_factorization d (preparedTailSeq r d a z)
        ((weightedCoefficientSeries p r).sum z) hsmall
  have hdivisorSeq :
      seqLowShift d quotient + convolution quotient tail =
        convolution quotient (monomialSeq d + tail) := by
    rw [← convolution_monomialSeq quotient d, convolution_add_right]
  have hquotientEval :
      evalL1PowerSeries (seqLowShift d quotient + convolution quotient tail) t =
        evalL1PowerSeries quotient t * (((r : ℝ) ^ d)⁻¹) *
          preparedPolynomial d a (z, w) := by
    rw [hdivisorSeq, evalL1PowerSeries_convolution _ _ hw,
      eval_preparedPolynomialSeq r hr0 a z hw, hrt]
    ring
  have hremainderSupport : seqHighShift d remainder = 0 := by
    simpa only [tail, dividend, remainder, remainderSeq, divisionInput] using
      seqHighShift_divisionRemainderGlobal d (preparedTailSeq r d a z)
        ((weightedCoefficientSeries p r).sum z) hsmall
  have hremainderEval :
      evalL1PowerSeries remainder t =
        ∑ i : Fin d,
          analyticDivisionRemainderCoefficient p r a i z * w ^ (i : ℕ) := by
    rw [evalL1PowerSeries_eq_sum_fin_of_highShift_eq_zero d remainder
      hremainderSupport hw]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [analyticDivisionRemainderCoefficient, remainder]
    rw [mul_pow]
    ring
  calc
    h (z, w) = evalL1PowerSeries dividend t := by
      simpa only [dividend, t] using hreconstruct.symm
    _ = evalL1PowerSeries
        (seqLowShift d quotient + convolution quotient tail + remainder) t := by
      rw [hseq]
    _ = evalL1PowerSeries (seqLowShift d quotient + convolution quotient tail) t +
          evalL1PowerSeries remainder t := by
      rw [evalL1PowerSeries_add]
    _ = analyticDivisionQuotient p r a (z, w) *
          preparedPolynomial d a (z, w) +
          ∑ i : Fin d,
            analyticDivisionRemainderCoefficient p r a i z * w ^ (i : ℕ) := by
      rw [hquotientEval, hremainderEval]
      simp only [analyticDivisionQuotient, quotient, t]
      ring


end Transformer.AnalyticPreparation

/- Flattened from Transformer.AnalyticPreparation.AnalyticDivision -/
/-
# Real analytic preparation: AnalyticDivision

Adapted from LocalComplexGeometry, revision
029697242294aea7989bf5d391199696a43490df, WPTBridge/Division.lean.
The scalar field is real; only the required division infrastructure is copied.
Apache-2.0 licenses: third_party/classical-complex-wpt/LICENSE and
third_party/LocalComplexGeometry/LICENSE.
-/


open Filter
open scoped BigOperators ENNReal NNReal Topology

noncomputable section
namespace Transformer.AnalyticPreparation

/--
Fixed-radius analytic Weierstrass division by a prepared polynomial.  The
radius and ambient power-series witness remain explicit so downstream germ
bridges can reuse the constructed quotient and remainder functions.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem analyticWeierstrassDivision_fixedRadius {n d : ℕ}
    {h : Ambient n → ℝ}
    (p : FormalMultilinearSeries ℝ (Ambient n) ℝ)
    (hp : HasFPowerSeriesAt h p 0)
    (r : ℝ≥0) (hr0 : 0 < r) (hrp : (r : ℝ≥0∞) < p.radius)
    (a : Fin d → Base n → ℝ)
    (ha : ∀ i, AnalyticAt ℝ (a i) 0)
    (ha0 : ∀ i, a i 0 = 0) :
    AnalyticAt ℝ (analyticDivisionQuotient p r a) 0 ∧
      (∀ i, AnalyticAt ℝ (analyticDivisionRemainderCoefficient p r a i) 0) ∧
      h =ᶠ[𝓝 0] fun x ↦
        analyticDivisionQuotient p r a x * preparedPolynomial d a x +
          ∑ i : Fin d,
            analyticDivisionRemainderCoefficient p r a i x.1 * x.2 ^ (i : ℕ) := by
  refine ⟨analyticAt_analyticDivisionQuotient p r hrp a ha ha0,
    fun i ↦ analyticAt_analyticDivisionRemainderCoefficient p r hrp a ha ha0 i, ?_⟩
  have hsmallBase : ∀ᶠ z in 𝓝 (0 : Base n), ‖preparedTailSeq r d a z‖ < 1 :=
    eventually_norm_preparedTailSeq_lt_one r a ha ha0
  have hsmall : ∀ᶠ x in 𝓝 (0 : Ambient n),
      ‖preparedTailSeq r d a x.1‖ < 1 := by
    exact (continuousAt_fst : ContinuousAt (fun x : Ambient n ↦ x.1) 0).eventually
      hsmallBase
  have hw : ∀ᶠ x in 𝓝 (0 : Ambient n), ‖(r : ℝ)⁻¹ * x.2‖ < 1 := by
    have hc : ContinuousAt (fun x : Ambient n ↦ (r : ℝ)⁻¹ * x.2) 0 := by
      fun_prop
    have hb := Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1)
    have hb' : Metric.ball (0 : ℝ) 1 ∈
        𝓝 ((fun x : Ambient n ↦ (r : ℝ)⁻¹ * x.2) 0) := by
      simpa [ambient_zero_eq] using hb
    have he := hc.eventually hb'
    simpa only [Metric.mem_ball, dist_zero_right] using he
  have hreconstruct :=
    eventually_eval_weightedCoefficientSeries_eq_of_hasFPowerSeriesAt
      p r hp hr0 hrp
  filter_upwards [hsmall, hw, hreconstruct] with x hxsmall hxw hxreconstruct
  simpa using analyticDivision_pointwise p r hr0 a x.1 x.2 hxsmall hxw hxreconstruct

/--
Arbitrary-dividend analytic Weierstrass division.  This is the function-level
adapter missing from the pinned WPT public surface: it returns an analytic
quotient and analytic coefficients of a remainder of distinguished degree
strictly below `d`.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem exists_analyticWeierstrassDivision {n d : ℕ}
    (h : Ambient n → ℝ) (hh : AnalyticAt ℝ h 0)
    (a : Fin d → Base n → ℝ)
    (ha : ∀ i, AnalyticAt ℝ (a i) 0)
    (ha0 : ∀ i, a i 0 = 0) :
    ∃ (q : Ambient n → ℝ) (remainder : Fin d → Base n → ℝ),
      AnalyticAt ℝ q 0 ∧
      (∀ i, AnalyticAt ℝ (remainder i) 0) ∧
      h =ᶠ[𝓝 0] fun x ↦
        q x * preparedPolynomial d a x +
          ∑ i : Fin d, remainder i x.1 * x.2 ^ (i : ℕ) := by
  obtain ⟨p, hp⟩ := hh
  rcases ENNReal.lt_iff_exists_nnreal_btwn.1 hp.radius_pos with ⟨r, hr0E, hrp⟩
  have hr0 : 0 < r := by exact_mod_cast hr0E
  let q : Ambient n → ℝ := analyticDivisionQuotient p r a
  let remainder : Fin d → Base n → ℝ :=
    fun i ↦ analyticDivisionRemainderCoefficient p r a i
  have hdivision := analyticWeierstrassDivision_fixedRadius p hp r hr0 hrp a ha ha0
  exact ⟨q, remainder, hdivision.1, hdivision.2.1, hdivision.2.2⟩

end Transformer.AnalyticPreparation

/- Flattened from Transformer.AnalyticPreparation.SequenceUniqueness -/
/-
# Real analytic preparation: SequenceUniqueness

Adapted from Bochao Kong's classical-complex-wpt, revision
b4a7273fe5c9752753c52e10494097569089642d, L1Division.lean and
PreparationUniqueness.lean.
The scalar field is real; only the required division infrastructure is copied.
Apache-2.0 licenses: third_party/classical-complex-wpt/LICENSE and
third_party/LocalComplexGeometry/LICENSE.
-/


open Filter
open scoped BigOperators ENNReal NNReal Topology

noncomputable section
namespace Transformer.AnalyticPreparation

/-- High and low coefficient shifts cancel. Auxiliary for Appendix D.1,
`lem: loj`, of arXiv:2510.22026v2. -/
@[simp] theorem seqHighShift_seqLowShift (d : ℕ) (q : L1Sequence) :
    seqHighShift d (seqLowShift d q) = q := by
  apply lp.ext
  funext k
  exact seqLowShift_apply_add d q k

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem seqDivisionInverse_left (d : ℕ) (p : L1Coeff ℕ) (hp : ‖p‖ < 1)
    (q : L1Coeff ℕ) :
    seqDivisionInverse d p hp (q + seqHighShift d (convolution q p)) = q := by
  let T := -(seqDivisionPerturbation d p)
  let hT : ‖T‖ < 1 := norm_neg_seqDivisionPerturbation_lt_one d p hp
  have h := congrArg (fun L : L1Coeff ℕ →L[ℝ] L1Coeff ℕ ↦ L q)
    (Units.inv_mul (Units.oneSub T hT))
  simpa [seqDivisionInverse, T, hT, seqDivisionPerturbation_apply,
    sub_eq_add_neg] using h

/-- Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem seqDivisionQuotient_unique (d : ℕ) (p : L1Coeff ℕ) (hp : ‖p‖ < 1)
    (f q r : L1Coeff ℕ)
    (hfac : f = seqLowShift d q + convolution q p + r)
    (hr : seqHighShift d r = 0) : q = seqDivisionQuotient d p hp f := by
  have hmap := congrArg (seqHighShiftCLM d) hfac
  have heq : q + seqHighShift d (convolution q p) = seqHighShift d f := by
    change seqHighShift d f = seqHighShift d (seqLowShift d q + convolution q p + r) at hmap
    rw [seqHighShift_add, seqHighShift_add, seqHighShift_seqLowShift, hr, add_zero] at hmap
    exact hmap.symm
  change q = seqDivisionInverse d p hp (seqHighShift d f)
  rw [← heq]
  exact (seqDivisionInverse_left d p hp q).symm

/-- Any two quotient/remainder decompositions for the same small normalized
divisor agree.  This is the form of `seqDivision_existsUnique` used by germ
uniqueness.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem seqDivision_factorizations_unique (d : ℕ) (p : L1Coeff ℕ) (hp : ‖p‖ < 1)
    (f q₁ r₁ q₂ r₂ : L1Coeff ℕ)
    (hfac₁ : f = seqLowShift d q₁ + convolution q₁ p + r₁)
    (hr₁ : seqHighShift d r₁ = 0)
    (hfac₂ : f = seqLowShift d q₂ + convolution q₂ p + r₂)
    (hr₂ : seqHighShift d r₂ = 0) :
    q₁ = q₂ ∧ r₁ = r₂ := by
  have hq₁ : q₁ = seqDivisionQuotient d p hp f :=
    seqDivisionQuotient_unique d p hp f q₁ r₁ hfac₁ hr₁
  have hq₂ : q₂ = seqDivisionQuotient d p hp f :=
    seqDivisionQuotient_unique d p hp f q₂ r₂ hfac₂ hr₂
  have hq : q₁ = q₂ := hq₁.trans hq₂.symm
  refine ⟨hq, ?_⟩
  have hfac₁' : f = seqLowShift d q₂ + convolution q₂ p + r₁ := by
    simpa only [hq] using hfac₁
  have hsum : (seqLowShift d q₂ + convolution q₂ p) + r₁ =
      (seqLowShift d q₂ + convolution q₂ p) + r₂ := by
    simpa only [add_assoc] using hfac₁'.symm.trans hfac₂
  exact add_left_cancel hsum


end Transformer.AnalyticPreparation

/- Flattened from Transformer.AnalyticPreparation.EvaluationUniqueness -/
/-
# Real analytic preparation: EvaluationUniqueness

Adapted from Bochao Kong's classical-complex-wpt, revision
b4a7273fe5c9752753c52e10494097569089642d, PreparationUniqueness.lean.
The scalar field is real; only the required division infrastructure is copied.
Apache-2.0 licenses: third_party/classical-complex-wpt/LICENSE and
third_party/LocalComplexGeometry/LICENSE.
-/


open Filter
open scoped BigOperators ENNReal NNReal Topology

noncomputable section
namespace Transformer.AnalyticPreparation

/-- Equality of normalized prepared tails recovers equality of every
coefficient when the weight is positive.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem preparedTailSeq_eq_iff {n d : ℕ} {r : ℝ≥0} (hr : 0 < r)
    (a a' : Fin d → Base n → ℝ) (z : Base n) :
    preparedTailSeq r d a z = preparedTailSeq r d a' z ↔
      ∀ i, a i z = a' i z := by
  constructor
  · intro h i
    have hi := congrArg (fun q : L1Sequence ↦ q (i : ℕ)) h
    rw [preparedTailSeq_apply_fin, preparedTailSeq_apply_fin] at hi
    have hrC : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    have hc : (((r : ℝ) ^ d)⁻¹ * (r : ℝ) ^ (i : ℕ)) ≠ 0 :=
      mul_ne_zero (inv_ne_zero (pow_ne_zero _ hrC)) (pow_ne_zero _ hrC)
    exact mul_left_cancel₀ hc hi
  · intro h
    unfold preparedTailSeq
    apply Finset.sum_congr rfl
    intro i hi
    rw [h i]

/-- The analytic function on the unit disc represented by an `ℓ¹` sequence
determines every coefficient.  The hypothesis is stated as germ equality,
which is exactly what is available after shrinking the common analytic
neighborhood in preparation uniqueness.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem eq_of_evalL1PowerSeries_eventuallyEq (a b : L1Sequence)
    (h : (fun w ↦ evalL1PowerSeries a w) =ᶠ[nhds 0]
      (fun w ↦ evalL1PowerSeries b w)) : a = b := by
  let appA : (L1Sequence →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ a
  let appB : (L1Sequence →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ b
  let pA : FormalMultilinearSeries ℝ ℝ ℝ :=
    appA.compFormalMultilinearSeries l1OperatorSeries
  let pB : FormalMultilinearSeries ℝ ℝ ℝ :=
    appB.compFormalMultilinearSeries l1OperatorSeries
  have hrad : (0 : ℝ≥0∞) < l1OperatorSeries.radius :=
    (by norm_num : (0 : ℝ≥0∞) < 1).trans_le one_le_radius_l1OperatorSeries
  have hA : HasFPowerSeriesAt (fun w ↦ evalL1PowerSeries a w) pA 0 := by
    have hball := appA.comp_hasFPowerSeriesOnBall
      (l1OperatorSeries.hasFPowerSeriesOnBall hrad)
    exact hball.hasFPowerSeriesAt.congr (by
      filter_upwards
      intro w
      rfl)
  have hB : HasFPowerSeriesAt (fun w ↦ evalL1PowerSeries b w) pB 0 := by
    have hball := appB.comp_hasFPowerSeriesOnBall
      (l1OperatorSeries.hasFPowerSeriesOnBall hrad)
    exact hball.hasFPowerSeriesAt.congr (by
      filter_upwards
      intro w
      rfl)
  have hp : pA = pB := hA.eq_formalMultilinearSeries_of_eventually hB h
  apply lp.ext
  funext k
  have hk := congrArg
    (fun p : FormalMultilinearSeries ℝ ℝ ℝ ↦ p k (fun _ ↦ (1 : ℝ))) hp
  simpa [pA, pB, appA, appB, l1OperatorSeries, coefficientEval, lp.evalCLM,
    ContinuousLinearMap.compFormalMultilinearSeries_apply] using hk


end Transformer.AnalyticPreparation

/- Flattened from Transformer.AnalyticPreparation.DivisionEvaluation -/
/-
# Real analytic preparation: DivisionEvaluation

Adapted from LocalComplexGeometry, revision
029697242294aea7989bf5d391199696a43490df, WPTBridge/DivisionUniqueness.lean.
The scalar field is real; only the required division infrastructure is copied.
Apache-2.0 licenses: third_party/classical-complex-wpt/LICENSE and
third_party/LocalComplexGeometry/LICENSE.
-/


open Filter
open scoped BigOperators ENNReal NNReal Topology

noncomputable section
namespace Transformer.AnalyticPreparation

/-- Evaluation of a normalized finite prepared tail in physical coordinates.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem eval_preparedTailSeq_physical {n d : ℕ} (r : ℝ≥0)
    (b : Fin d → Base n → ℝ) (z : Base n) {w : ℝ} (hw : ‖w‖ < 1) :
    evalL1PowerSeries (preparedTailSeq r d b z) w =
      (((r : ℝ) ^ d)⁻¹) *
        ∑ i : Fin d, b i z * ((r : ℝ) * w) ^ (i : ℕ) := by
  rw [evalL1PowerSeries_eq_sum_fin_of_highShift_eq_zero d _
    (seqHighShift_preparedTailSeq r b z) hw]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [preparedTailSeq_apply_fin, mul_pow]
  ring

/-- Evaluation of a quotient sequence times the normalized prepared divisor.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem eval_sequenceProduct_preparedPolynomial {n d : ℕ} (r : ℝ≥0)
    (hr0 : 0 < r) (a : Fin d → Base n → ℝ) (z : Base n)
    (q : L1Sequence) {w : ℝ} (hw : ‖w‖ < 1) :
    evalL1PowerSeries
        (seqLowShift d q + convolution q (preparedTailSeq r d a z)) w =
      evalL1PowerSeries q w * (((r : ℝ) ^ d)⁻¹) *
        preparedPolynomial d a (z, (r : ℝ) * w) := by
  have hseq : seqLowShift d q + convolution q (preparedTailSeq r d a z) =
      convolution q (monomialSeq d + preparedTailSeq r d a z) := by
    rw [← convolution_monomialSeq q d, convolution_add_right]
  rw [hseq, evalL1PowerSeries_convolution _ _ hw,
    eval_preparedPolynomialSeq r hr0 a z hw]
  ring


end Transformer.AnalyticPreparation

/- Flattened from Transformer.AnalyticPreparation.AnalyticDivisionUniqueness -/
/-
# Real analytic preparation: AnalyticDivisionUniqueness

Adapted from LocalComplexGeometry, revision
029697242294aea7989bf5d391199696a43490df, WPTBridge/DivisionUniqueness.lean.
The scalar field is real; only the required division infrastructure is copied.
Apache-2.0 licenses: third_party/classical-complex-wpt/LICENSE and
third_party/LocalComplexGeometry/LICENSE.
-/


open Filter
open scoped BigOperators ENNReal NNReal Topology

noncomputable section
namespace Transformer.AnalyticPreparation

/--
Function-germ uniqueness in analytic Weierstrass division: two analytic
quotients and degree-`< d` remainders representing the same germ have
the same quotient germ and the same coefficient germs.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem analyticWeierstrassDivision_unique {n d : ℕ}
    (h q q' : Ambient n → ℝ)
    (remainder remainder' : Fin d → Base n → ℝ)
    (a : Fin d → Base n → ℝ)
    (hq : AnalyticAt ℝ q 0) (hq' : AnalyticAt ℝ q' 0)
    (ha : ∀ i, AnalyticAt ℝ (a i) 0)
    (ha0 : ∀ i, a i 0 = 0)
    (hfactor : h =ᶠ[𝓝 0] fun x ↦
      q x * preparedPolynomial d a x +
        ∑ i : Fin d, remainder i x.1 * x.2 ^ (i : ℕ))
    (hfactor' : h =ᶠ[𝓝 0] fun x ↦
      q' x * preparedPolynomial d a x +
        ∑ i : Fin d, remainder' i x.1 * x.2 ^ (i : ℕ)) :
    q =ᶠ[𝓝 0] q' ∧ ∀ i, remainder i =ᶠ[𝓝 0] remainder' i := by
  let qdiff : Ambient n → ℝ := fun x ↦ q x - q' x
  let remainderDiff : Fin d → Base n → ℝ :=
    fun i z ↦ remainder i z - remainder' i z
  have hqdiff : AnalyticAt ℝ qdiff 0 := hq.sub hq'
  have hzero : (fun x : Ambient n ↦
      qdiff x * preparedPolynomial d a x +
        ∑ i : Fin d, remainderDiff i x.1 * x.2 ^ (i : ℕ)) =ᶠ[𝓝 0]
      (fun _ ↦ 0) := by
    filter_upwards [hfactor, hfactor'] with x hx hx'
    have heq : q x * preparedPolynomial d a x +
          ∑ i : Fin d, remainder i x.1 * x.2 ^ (i : ℕ) =
        q' x * preparedPolynomial d a x +
          ∑ i : Fin d, remainder' i x.1 * x.2 ^ (i : ℕ) := hx.symm.trans hx'
    change (q x - q' x) * preparedPolynomial d a x +
      ∑ i : Fin d,
        (remainder i x.1 - remainder' i x.1) * x.2 ^ (i : ℕ) = 0
    have hsum :
        (∑ i : Fin d,
          (remainder i x.1 - remainder' i x.1) * x.2 ^ (i : ℕ)) =
        (∑ i : Fin d, remainder i x.1 * x.2 ^ (i : ℕ)) -
          ∑ i : Fin d, remainder' i x.1 * x.2 ^ (i : ℕ) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [hsum]
    calc
      (q x - q' x) * preparedPolynomial d a x +
          (∑ i : Fin d, remainder i x.1 * x.2 ^ (i : ℕ) -
            ∑ i : Fin d, remainder' i x.1 * x.2 ^ (i : ℕ)) =
        (q x * preparedPolynomial d a x +
            ∑ i : Fin d, remainder i x.1 * x.2 ^ (i : ℕ)) -
          (q' x * preparedPolynomial d a x +
            ∑ i : Fin d, remainder' i x.1 * x.2 ^ (i : ℕ)) := by ring
      _ = 0 := sub_eq_zero.mpr heq
  obtain ⟨p, hp⟩ := hqdiff
  rcases ENNReal.lt_iff_exists_nnreal_btwn.1 hp.radius_pos with ⟨r, hr0E, hrp⟩
  have hr0 : 0 < r := by exact_mod_cast hr0E
  have hrC : (r : ℝ) ≠ 0 := by exact_mod_cast hr0.ne'
  let quotientCoeffs : Base n → L1Sequence := (weightedCoefficientSeries p r).sum
  have hquotientReconstruct :
      (fun x : Ambient n ↦ evalL1PowerSeries (quotientCoeffs x.1)
        ((r : ℝ)⁻¹ * x.2)) =ᶠ[𝓝 0] qdiff :=
    eventually_eval_weightedCoefficientSeries_eq_of_hasFPowerSeriesAt
      p r hp hr0 hrp
  let scale : Ambient n → Ambient n := fun x ↦ (x.1, (r : ℝ) * x.2)
  have hscale : Tendsto scale (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt scale 0 := by
      dsimp only [scale]
      fun_prop
    simpa [scale, ambient_zero_eq] using hc.tendsto
  have hzeroScaled := hzero.comp_tendsto hscale
  have hquotientReconstructScaled := hquotientReconstruct.comp_tendsto hscale
  have hzeroCurry := hzeroScaled.curry_nhds
  have hquotientReconstructCurry := hquotientReconstructScaled.curry_nhds
  have hsmall := eventually_norm_preparedTailSeq_lt_one r a ha ha0
  have hbase : ∀ᶠ z in 𝓝 (0 : Base n),
      quotientCoeffs z = 0 ∧ preparedTailSeq r d remainderDiff z = 0 := by
    filter_upwards [hzeroCurry, hquotientReconstructCurry, hsmall] with
      z hzzero hzquotient hzsmall
    have heval :
        (fun w : ℝ ↦ evalL1PowerSeries (0 : L1Sequence) w) =ᶠ[𝓝 0]
          (fun w ↦ evalL1PowerSeries
            (seqLowShift d (quotientCoeffs z) +
              convolution (quotientCoeffs z) (preparedTailSeq r d a z) +
              preparedTailSeq r d remainderDiff z) w) := by
      have hunit : ∀ᶠ w : ℝ in 𝓝 0, ‖w‖ < 1 := by
        have hb := Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1)
        filter_upwards [hb] with w hw
        simpa only [Metric.mem_ball, dist_zero_right] using hw
      filter_upwards [hzzero, hzquotient, hunit] with w hwzero hwquotient hw
      have hquotientValue : evalL1PowerSeries (quotientCoeffs z) w =
          qdiff (z, (r : ℝ) * w) := by
        simpa [quotientCoeffs, scale, hrC] using hwquotient
      rw [evalL1PowerSeries_add,
        eval_sequenceProduct_preparedPolynomial r hr0 a z (quotientCoeffs z) hw,
        eval_preparedTailSeq_physical r remainderDiff z hw]
      have hscaledZero :
          qdiff (z, (r : ℝ) * w) * preparedPolynomial d a (z, (r : ℝ) * w) +
            ∑ i : Fin d,
              remainderDiff i z * ((r : ℝ) * w) ^ (i : ℕ) = 0 := by
        simpa [scale] using hwzero
      simp only [evalL1PowerSeries, map_zero]
      calc
        0 = (((r : ℝ) ^ d)⁻¹) *
            (qdiff (z, (r : ℝ) * w) * preparedPolynomial d a (z, (r : ℝ) * w) +
              ∑ i : Fin d,
                remainderDiff i z * ((r : ℝ) * w) ^ (i : ℕ)) := by
          rw [hscaledZero, mul_zero]
        _ = evalL1PowerSeries (quotientCoeffs z) w * (((r : ℝ) ^ d)⁻¹) *
              preparedPolynomial d a (z, (r : ℝ) * w) +
            (((r : ℝ) ^ d)⁻¹) *
              ∑ i : Fin d,
                remainderDiff i z * ((r : ℝ) * w) ^ (i : ℕ) := by
          rw [hquotientValue]
          ring
    have hfactorSeq : (0 : L1Sequence) =
        seqLowShift d (quotientCoeffs z) +
          convolution (quotientCoeffs z) (preparedTailSeq r d a z) +
          preparedTailSeq r d remainderDiff z :=
      eq_of_evalL1PowerSeries_eventuallyEq _ _ heval
    have hzeroFactor : (0 : L1Sequence) =
        seqLowShift d (0 : L1Sequence) +
          convolution (0 : L1Sequence) (preparedTailSeq r d a z) + 0 := by
      apply lp.ext
      funext k
      change (0 : ℝ) = seqLowShift d (0 : L1Sequence) k +
        convolution (0 : L1Sequence) (preparedTailSeq r d a z) k + 0
      by_cases hk : k < d
      · rw [seqLowShift_apply_of_lt d 0 hk,
          _root_.Transformer.AnalyticPreparation.convolution_apply]
        simp
      · rw [seqLowShift_apply_of_le d 0 (Nat.le_of_not_gt hk),
          _root_.Transformer.AnalyticPreparation.convolution_apply]
        simp
    have hzeroSupport : seqHighShift d (0 : L1Sequence) = 0 := by
      change seqHighShiftCLM d (0 : L1Sequence) = 0
      exact map_zero _
    have huniq := seqDivision_factorizations_unique d (preparedTailSeq r d a z)
      hzsmall (0 : L1Sequence)
      (quotientCoeffs z) (preparedTailSeq r d remainderDiff z)
      0 0 hfactorSeq (seqHighShift_preparedTailSeq r remainderDiff z)
      hzeroFactor hzeroSupport
    exact huniq
  constructor
  · have hbaseAmbient : ∀ᶠ x in 𝓝 (0 : Ambient n), quotientCoeffs x.1 = 0 := by
      have hfst : Tendsto (fun x : Ambient n ↦ x.1) (𝓝 0) (𝓝 0) := by
        simpa using
          (continuousAt_fst.tendsto : Tendsto (fun x : Ambient n ↦ x.1)
            (𝓝 0) (𝓝 ((0 : Ambient n).1)))
      exact hfst.eventually (hbase.mono fun z hz ↦ hz.1)
    have hqdiffZero : qdiff =ᶠ[𝓝 0] (fun _ ↦ 0) := by
      filter_upwards [hquotientReconstruct, hbaseAmbient] with x hx hcoeff
      rw [hcoeff] at hx
      have hevalZero : evalL1PowerSeries (0 : L1Sequence) ((r : ℝ)⁻¹ * x.2) = 0 := by
        change l1EvalOperator ((r : ℝ)⁻¹ * x.2) (0 : L1Sequence) = 0
        exact map_zero _
      exact hx.symm.trans hevalZero
    filter_upwards [hqdiffZero] with x hx
    exact sub_eq_zero.mp hx
  · intro i
    filter_upwards [hbase] with z hz
    have htailEq : preparedTailSeq r d remainderDiff z =
        preparedTailSeq r d (fun _ _ ↦ 0) z := by
      calc
        preparedTailSeq r d remainderDiff z = 0 := hz.2
        _ = preparedTailSeq r d (fun _ _ ↦ 0) z := by
          symm
          classical
          unfold preparedTailSeq
          simp
    have hi := (preparedTailSeq_eq_iff hr0 remainderDiff (fun _ _ ↦ 0) z).mp
      htailEq i
    exact sub_eq_zero.mp (by simpa [remainderDiff] using hi)

end Transformer.AnalyticPreparation

/- Flattened from Transformer.AnalyticPreparation.DivisionExamples -/
/-
# Joint witnesses for real analytic Weierstrass division

The prepared divisor is `y² - z₀`. An exponential dividend exercises the
convergent-series construction, and a cubic dividend has the nonzero
remainder `z₀ y`. Auxiliary examples for Appendix D.1, `lem: loj`, of
arXiv:2510.22026v2.
-/


open Filter
open scoped BigOperators ENNReal NNReal Topology

noncomputable section
namespace Transformer.AnalyticPreparation

/-- A genuinely analytic, nonpolynomial dividend and a nonconstant
distinguished divisor jointly satisfy the sequence and function division
hypotheses. Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
example : let a : Fin 2 → Base 1 → ℝ := fun i z => if i = 0 then -z 0 else 0
    ∃ (p : FormalMultilinearSeries ℝ (Ambient 1) ℝ) (r : ℝ≥0),
      HasFPowerSeriesAt (fun x : Ambient 1 => Real.exp x.2) p 0 ∧
      0 < r ∧ (r : ℝ≥0∞) < p.radius ∧
      (∀ i, AnalyticAt ℝ (a i) 0) ∧ (∀ i, a i 0 = 0) ∧
      preparedTailSeq r 2 a 0 = 0 ∧
      seqHighShift 2 (preparedTailSeq r 2 a 0) = 0 ∧
      ‖(divisionInput p r a 0).1‖ < 1 ∧
      AnalyticAt ℝ (divisionInput p r a) 0 ∧
      AnalyticAt ℝ (quotientSeq p r a) 0 ∧
      AnalyticAt ℝ (remainderSeq p r a) 0 ∧
      AnalyticAt ℝ (analyticDivisionQuotient p r a) 0 ∧
      (∀ i, AnalyticAt ℝ (analyticDivisionRemainderCoefficient p r a i) 0) ∧
      (∀ᶠ x in 𝓝 (0 : Ambient 1), Real.exp x.2 =
        analyticDivisionQuotient p r a x * preparedPolynomial 2 a x +
          ∑ i : Fin 2, analyticDivisionRemainderCoefficient p r a i x.1 * x.2 ^ (i : ℕ)) := by
  intro a
  have ha : ∀ i, AnalyticAt ℝ (a i) 0 := by
    intro i
    dsimp only [a]
    split_ifs
    · exact ((ContinuousLinearMap.proj (0 : Fin 1) : Base 1 →L[ℝ] ℝ).analyticAt 0).neg
    · exact analyticAt_const
  have ha0 : ∀ i, a i 0 = 0 := by intro i; simp only [a]; split_ifs <;> simp
  have hh : AnalyticAt ℝ (fun x : Ambient 1 => Real.exp x.2) 0 :=
    analyticAt_rexp.comp analyticAt_snd
  obtain ⟨p, hp⟩ := hh
  obtain ⟨r, hr0E, hrp⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.radius_pos
  have hr0 : 0 < r := by exact_mod_cast hr0E
  have hdiv := analyticWeierstrassDivision_fixedRadius p hp r hr0 hrp a ha ha0
  exact ⟨p, r, hp, hr0, hrp, ha, ha0, preparedTailSeq_zero r a ha0,
    seqHighShift_preparedTailSeq r a 0, norm_divisionInput_fst_zero_lt_one r p a ha0,
    analyticAt_divisionInput p r hrp a ha, analyticAt_quotientSeq p r hrp a ha ha0,
    analyticAt_remainderSeq p r hrp a ha ha0, hdiv.1, hdiv.2.1, hdiv.2.2⟩

/-- Division of `y³` by `y² - z₀` computes the quotient `y` and the
nonzero remainder `z₀ y`, as analytic germs. This tests existence and
uniqueness together, including the coefficient identities. Appendix D.1,
`lem: loj`, of arXiv:2510.22026v2. -/
example : let a : Fin 2 → Base 1 → ℝ := fun i z => if i = 0 then -z 0 else 0
    let b : Fin 2 → Base 1 → ℝ := fun i z => if i = 0 then 0 else z 0
    ∃ (q : Ambient 1 → ℝ) (remainder : Fin 2 → Base 1 → ℝ),
      AnalyticAt ℝ q 0 ∧ (∀ i, AnalyticAt ℝ (remainder i) 0) ∧
      (∀ᶠ x in 𝓝 (0 : Ambient 1), x.2 ^ 3 =
        q x * preparedPolynomial 2 a x +
          ∑ i : Fin 2, remainder i x.1 * x.2 ^ (i : ℕ)) ∧
      q =ᶠ[𝓝 0] (fun x => x.2) ∧ ∀ i, remainder i =ᶠ[𝓝 0] b i := by
  intro a b
  have ha : ∀ i, AnalyticAt ℝ (a i) 0 := by
    intro i
    dsimp only [a]
    split_ifs
    · exact ((ContinuousLinearMap.proj (0 : Fin 1) : Base 1 →L[ℝ] ℝ).analyticAt 0).neg
    · exact analyticAt_const
  have ha0 : ∀ i, a i 0 = 0 := by intro i; simp only [a]; split_ifs <;> simp
  obtain ⟨q, remainder, hq, hr, hfactor⟩ := exists_analyticWeierstrassDivision
    (fun x : Ambient 1 => x.2 ^ 3) (analyticAt_snd.fun_pow 3) a ha ha0
  have hcomputed : ∀ᶠ x in 𝓝 (0 : Ambient 1), x.2 ^ 3 =
      x.2 * preparedPolynomial 2 a x + ∑ i : Fin 2, b i x.1 * x.2 ^ (i : ℕ) := by
    apply Eventually.of_forall
    intro x
    simp [preparedPolynomial, a, b, Fin.sum_univ_succ]
    ring
  have hunique := analyticWeierstrassDivision_unique
    (fun x : Ambient 1 => x.2 ^ 3) q (fun x => x.2) remainder b a hq
    analyticAt_snd ha ha0 hfactor hcomputed
  exact ⟨q, remainder, hq, hr, hfactor, hunique.1, hunique.2⟩


end Transformer.AnalyticPreparation

/- Flattened from Transformer.AnalyticPreparation -/
/-
# Real analytic Weierstrass preparation

The existence proof is adapted from Bochao Kong's Apache-2.0 development.
It provides the preparation step needed for the singular analytic geometry
behind Appendix D.1, `lem: loj`, of arXiv:2510.22026v2.
-/


/- Flattened from Transformer.Normalization.PolynomialFamily -/
/-
# Real analytic monic polynomial families

A scalar parameter and a polynomial variable provide the local families
used in ramified curve lifting. Preparation at a central root replaces
the degree by the root's actual multiplicity.
-/


open Filter Polynomial
open scoped BigOperators

noncomputable section

namespace Transformer.Normalization

open AnalyticPreparation

/-- A real monic polynomial with analytic coefficient germs in a scalar
parameter. Auxiliary construction for Appendix D.1, `lem: loj`, of
arXiv:2510.22026v2. -/
def polynomialFamily (d : ℕ) (a : Fin d → ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  x.2 ^ d + ∑ i : Fin d, a i x.1 * x.2 ^ i.val

/-- The actual monic polynomial at a fixed parameter, using the already
verified distinguished-polynomial construction. Auxiliary for Appendix
D.1, `lem: loj`, of arXiv:2510.22026v2. -/
def parameterPolynomial (d : ℕ) (a : Fin d → ℝ → ℝ) (t : ℝ) : Polynomial ℝ :=
  distinguishedPolynomial d (fun i (z : Base 1) => a i (z 0)) (fun _ => t)

/-- Evaluation of the parameter polynomial is the polynomial family's
value. Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem parameterPolynomial_eval {d : ℕ} (a : Fin d → ℝ → ℝ) (t y : ℝ) :
    (parameterPolynomial d a t).eval y = polynomialFamily d a (t, y) := by
  simp [parameterPolynomial, distinguishedPolynomial, polynomialFamily, eval_finsetSum]

/-- The parameter polynomial is monic for every parameter. Auxiliary
for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem parameterPolynomial_monic {d : ℕ} (a : Fin d → ℝ → ℝ) (t : ℝ) :
    (parameterPolynomial d a t).Monic :=
  distinguishedPolynomial_monic d _ _

/-- Analytic coefficients give a jointly analytic shifted polynomial
family. The distinguished variable may be based at any central root.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem polynomialFamily_analyticAt {d : ℕ} (a : Fin d → ℝ → ℝ)
    (ha : ∀ i, AnalyticAt ℝ (a i) 0) (r : ℝ) :
    AnalyticAt ℝ (fun x : ℝ × ℝ => polynomialFamily d a (x.1, r + x.2)) 0 := by
  have hs : AnalyticAt ℝ (fun x : ℝ × ℝ => r + x.2) 0 :=
    analyticAt_const.fun_add analyticAt_snd
  apply (hs.fun_pow d).fun_add
  apply Finset.analyticAt_fun_sum
  intro i hi
  have hai : AnalyticAt ℝ (fun x : ℝ × ℝ => a i x.1) 0 :=
    (ha i).comp (f := fun x : ℝ × ℝ => x.1) (x := 0) analyticAt_fst
  exact hai.fun_mul (hs.fun_pow i.val)

/-- Preparation at any central real root gives an analytic polynomial
of degree equal to that root's multiplicity, with all new coefficients
zero at the origin. The analytic nonvanishing unit is retained in the
exact local identity. Auxiliary for general ramified curve lifting in
Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem analytic_polynomial_preparation_at_root {d : ℕ}
    (a : Fin d → ℝ → ℝ) (ha : ∀ i, AnalyticAt ℝ (a i) 0)
    (r : ℝ) (hroot : (parameterPolynomial d a 0).IsRoot r) :
    let m := (parameterPolynomial d a 0).rootMultiplicity r
    ∃ (b : Fin m → ℝ → ℝ) (u : ℝ × ℝ → ℝ), 0 < m ∧
      (∀ i, AnalyticAt ℝ (b i) 0) ∧ (∀ i, b i 0 = 0) ∧
      AnalyticAt ℝ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ x in nhds (0 : ℝ × ℝ),
        polynomialFamily d a (x.1, r + x.2) = u x * polynomialFamily m b x := by
  let P := parameterPolynomial d a 0
  let m := P.rootMultiplicity r
  let F : Ambient 1 → ℝ := fun x => polynomialFamily d a (x.1 0, r + x.2)
  let project : Ambient 1 →L[ℝ] ℝ × ℝ :=
    ((ContinuousLinearMap.proj (0 : Fin 1)).comp
      (ContinuousLinearMap.fst ℝ (Base 1) ℝ)).prod (ContinuousLinearMap.snd ℝ (Base 1) ℝ)
  have hF : AnalyticAt ℝ F 0 :=
    (by simpa using polynomialFamily_analyticAt a ha r : AnalyticAt ℝ
      (fun x : ℝ × ℝ => polynomialFamily d a (x.1, r + x.2)) (project 0)).comp
        (f := project) (x := 0) (project.analyticAt 0)
  have hslice : lastSlice F = fun t : ℝ => P.eval (r + t) := by
    funext t
    simp only [lastSlice, F, Pi.zero_apply, P, parameterPolynomial_eval]
  have horder : ExactOrderInLastVariable F m := by
    rw [ExactOrderInLastVariable, hslice]
    exact polynomial_exact_order_at_root (n := 0) P (parameterPolynomial_monic a 0).ne_zero r
  obtain ⟨A, U, hprep⟩ := exists_isWeierstrassPreparation hF horder
  let diagonal : ℝ →L[ℝ] Base 1 :=
    ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ ℝ)
  let liftCoordinates : ℝ × ℝ →L[ℝ] Ambient 1 :=
    (diagonal.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let b : Fin m → ℝ → ℝ := fun i t => A i (diagonal t)
  let u : ℝ × ℝ → ℝ := fun x => U (liftCoordinates x)
  have hb (i : Fin m) : AnalyticAt ℝ (b i) 0 :=
    (by simpa using hprep.1 i : AnalyticAt ℝ (A i) (diagonal 0)).comp
      (f := diagonal) (x := 0) (diagonal.analyticAt 0)
  have hb0 (i : Fin m) : b i 0 = 0 := by simpa [b] using hprep.2.1 i
  have hu : AnalyticAt ℝ u 0 :=
    (by simpa using hprep.2.2.1 : AnalyticAt ℝ U (liftCoordinates 0)).comp
      (f := liftCoordinates) (x := 0) (liftCoordinates.analyticAt 0)
  have hu0 : u 0 ≠ 0 := by simpa [u] using hprep.2.2.2.1
  refine ⟨b, u, (rootMultiplicity_pos (parameterPolynomial_monic a 0).ne_zero).mpr hroot,
    hb, hb0, hu, hu0, ?_⟩
  have hnear : Tendsto liftCoordinates (nhds 0) (nhds 0) := by
    simpa only [map_zero] using liftCoordinates.continuous.tendsto (0 : ℝ × ℝ)
  filter_upwards [hnear.eventually hprep.2.2.2.2] with x hx
  exact hx

/-- The moving cubic `y³ - 3y + 2 - t` is analytic and has a multiple
central root at one. The preparation therefore exercises a singular
root rather than only a root with nonzero derivative. Auxiliary example
for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
example : let a : Fin 3 → ℝ → ℝ := fun i t => if i = 0 then 2 - t else
    if i = 1 then -3 else 0
    let m := (parameterPolynomial 3 a 0).rootMultiplicity 1
    ∃ (b : Fin m → ℝ → ℝ) (u : ℝ × ℝ → ℝ), 0 < m ∧
      (∀ i, AnalyticAt ℝ (b i) 0) ∧ (∀ i, b i 0 = 0) ∧
      AnalyticAt ℝ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ x in nhds (0 : ℝ × ℝ),
        polynomialFamily 3 a (x.1, 1 + x.2) = u x * polynomialFamily m b x := by
  apply analytic_polynomial_preparation_at_root
  · intro i
    fin_cases i
    · exact analyticAt_const.fun_sub analyticAt_id
    · exact analyticAt_const
    · exact analyticAt_const
  · norm_num [IsRoot, parameterPolynomial_eval, polynomialFamily, Fin.sum_univ_succ, if_neg (by decide : (2 : Fin 3) ≠ 1)]

end Transformer.Normalization

/- Flattened from Transformer.Normalization.PolynomialTranslation -/
/-
# Coefficient formulas for polynomial translation

Finite binomial formulas describe the coefficients after translation in
the polynomial variable. The translation retains the monic degree, so
the coefficients completely reconstruct the translated polynomial.
-/


open Polynomial Finset
open scoped BigOperators

namespace Transformer.Normalization

/-- A parameter polynomial has exactly the prescribed degree, including
degree zero. Auxiliary for Appendix D.1, `lem: loj`, of
arXiv:2510.22026v2. -/
theorem parameterPolynomial_natDegree {d : ℕ} (a : Fin d → ℝ → ℝ) (t : ℝ) :
    (parameterPolynomial d a t).natDegree = d := by
  apply natDegree_eq_of_degree_eq_some
  change (X ^ d + ∑ i : Fin d, C (a i t) * X ^ i.val : Polynomial ℝ).degree = d
  have hlow := degree_sum_fin_lt (fun i : Fin d => a i t)
  have hlt : (∑ i : Fin d, C (a i t) * X ^ i.val : Polynomial ℝ).degree <
      (X ^ d : Polynomial ℝ).degree := by simpa using hlow
  rw [degree_add_eq_left_of_degree_lt hlt]
  simp

/-- The lower coefficient of a parameter polynomial is its specified
coefficient function. Auxiliary for Appendix D.1, `lem: loj`, of
arXiv:2510.22026v2. -/
theorem parameterPolynomial_coeff {d : ℕ} (a : Fin d → ℝ → ℝ) (t : ℝ) (i : Fin d) :
    (parameterPolynomial d a t).coeff i.val = a i t := by
  simp only [parameterPolynomial, AnalyticPreparation.distinguishedPolynomial,
    coeff_add, coeff_X_pow, if_neg i.isLt.ne, zero_add,
    finsetSum_coeff, coeff_C_mul_X_pow]
  simp [Fin.val_inj]

/-- A monic polynomial of known degree is reconstructed from its lower
coefficients and its leading monomial. Auxiliary for Appendix D.1,
`lem: loj`, of arXiv:2510.22026v2. -/
theorem monic_eq_leading_add_fin {d : ℕ} (P : Polynomial ℝ)
    (hmonic : P.Monic) (hdegree : P.natDegree = d) :
    P = X ^ d + ∑ i : Fin d, C (P.coeff i.val) * X ^ i.val := by
  have htop : P.coeff d = 1 := by simpa only [hdegree] using hmonic.coeff_natDegree
  calc
    P = ∑ k ∈ range (d + 1), C (P.coeff k) * X ^ k := by
      simpa only [hdegree] using P.as_sum_range_C_mul_X_pow
    _ = (∑ k ∈ range d, C (P.coeff k) * X ^ k) + C (P.coeff d) * X ^ d :=
      sum_range_succ _ _
    _ = X ^ d + ∑ i : Fin d, C (P.coeff i.val) * X ^ i.val := by
      rw [htop, C_1, one_mul,
        Fin.sum_univ_eq_sum_range (fun k => C (P.coeff k) * X ^ k) d]
      exact add_comm _ _

/-- The translated coefficient is a finite binomial expression in the
original coefficients and the translation value. Auxiliary for Appendix
D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem parameterPolynomial_taylor_coeff {d : ℕ} (a : Fin d → ℝ → ℝ)
    (t c : ℝ) (k : ℕ) :
    (taylor c (parameterPolynomial d a t)).coeff k =
      c ^ (d - k) * (d.choose k : ℝ) +
        ∑ i : Fin d, a i t * (c ^ (i.val - k) * (i.val.choose k : ℝ)) := by
  simp only [parameterPolynomial, AnalyticPreparation.distinguishedPolynomial,
    map_add, map_sum, taylor_mul, taylor_C, taylor_X_pow,
    coeff_add, finsetSum_coeff, coeff_C_mul, coeff_X_add_C_pow]

/-- The binomial coefficients reconstruct the full translated monic
family, without any restriction on the parameter or the polynomial
variable. Auxiliary for Appendix D.1, `lem: loj`, of
arXiv:2510.22026v2. -/
theorem polynomialFamily_translation {d : ℕ} (a : Fin d → ℝ → ℝ) (c : ℝ → ℝ) :
    let b : Fin d → ℝ → ℝ := fun i t =>
      (taylor (c t) (parameterPolynomial d a t)).coeff i.val
    ∀ t y : ℝ, polynomialFamily d a (t, y + c t) = polynomialFamily d b (t, y) := by
  intro b t y
  have hmonic : (taylor (c t) (parameterPolynomial d a t)).Monic := by
    change (taylor (c t) (parameterPolynomial d a t)).leadingCoeff = 1
    rw [leadingCoeff_taylor]
    exact parameterPolynomial_monic a t
  have hdegree : (taylor (c t) (parameterPolynomial d a t)).natDegree = d := by
    rw [natDegree_taylor, parameterPolynomial_natDegree]
  have heq := congrArg (fun P : Polynomial ℝ => P.eval y)
    (monic_eq_leading_add_fin _ hmonic hdegree)
  simpa only [taylor_apply, eval_comp, eval_add, eval_X, eval_C,
    parameterPolynomial_eval, polynomialFamily, eval_pow, eval_finsetSum,
    eval_mul, b] using heq

/-- A translated cubic illustrates reconstruction and all degree and
coefficient hypotheses, with two nonzero lower coefficients. Auxiliary
example for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
example : let a : Fin 3 → ℝ → ℝ := fun i t => if i = 0 then t else
    if i = 2 then t ^ 2 else 0
    let b : Fin 3 → ℝ → ℝ := fun i t =>
      (taylor t (parameterPolynomial 3 a t)).coeff i.val
    (∀ t, (parameterPolynomial 3 a t).natDegree = 3) ∧
      (∀ t i, (parameterPolynomial 3 a t).coeff i.val = a i t) ∧
      ∀ t y, polynomialFamily 3 a (t, y + t) = polynomialFamily 3 b (t, y) := by
  exact ⟨fun t => parameterPolynomial_natDegree _ t,
    fun t i => parameterPolynomial_coeff _ t i,
    polynomialFamily_translation _ id⟩

end Transformer.Normalization

/- Flattened from Transformer.Normalization.PolynomialCentering -/
/-
# Analytic centering of a monic polynomial family

Translation by minus the next-to-leading coefficient divided by the degree
removes that coefficient identically. All coefficient germs remain analytic
and retain their zero central values. This prevents concentration of the
entire degree at one root after Newton normalization.
-/


open Filter Polynomial Finset
open scoped BigOperators

namespace Transformer.Normalization

/-- Analytic Tschirnhausen translation centers a monic polynomial family of
any positive degree. The coefficient of degree `n` vanishes identically,
and translation gives an exact equality for every parameter and variable.
Auxiliary for the degree induction in singular curve lifting in Appendix
D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem analytic_polynomial_centering {n : ℕ} (a : Fin (n + 1) → ℝ → ℝ)
    (ha : ∀ i, AnalyticAt ℝ (a i) 0) (ha0 : ∀ i, a i 0 = 0) :
    ∃ (c : ℝ → ℝ) (b : Fin (n + 1) → ℝ → ℝ), AnalyticAt ℝ c 0 ∧ c 0 = 0 ∧
      (∀ i, AnalyticAt ℝ (b i) 0) ∧ (∀ i, b i 0 = 0) ∧
      b (Fin.last n) = (fun _ => 0) ∧
      ∀ t y : ℝ, polynomialFamily (n + 1) a (t, y + c t) =
        polynomialFamily (n + 1) b (t, y) := by
  let c : ℝ → ℝ := fun t => -a (Fin.last n) t * ((n + 1 : ℕ) : ℝ)⁻¹
  let b : Fin (n + 1) → ℝ → ℝ := fun i t =>
    (taylor (c t) (parameterPolynomial (n + 1) a t)).coeff i.val
  have hc : AnalyticAt ℝ c 0 :=
    (ha (Fin.last n)).fun_neg.fun_mul analyticAt_const
  have hc0 : c 0 = 0 := by simp only [c, ha0, neg_zero, zero_mul]
  have hb (i : Fin (n + 1)) : AnalyticAt ℝ (b i) 0 := by
    have hform : b i = fun t => c t ^ (n + 1 - i.val) * ((n + 1).choose i.val : ℝ) +
        ∑ j : Fin (n + 1), a j t * (c t ^ (j.val - i.val) * (j.val.choose i.val : ℝ)) := by
      funext t
      exact parameterPolynomial_taylor_coeff a t (c t) i.val
    rw [hform]
    apply ((hc.fun_pow _).fun_mul analyticAt_const).fun_add
    apply Finset.analyticAt_fun_sum
    intro j hj
    exact (ha j).fun_mul ((hc.fun_pow _).fun_mul analyticAt_const)
  have hb0 (i : Fin (n + 1)) : b i 0 = 0 := by
    have hp0 : parameterPolynomial (n + 1) a 0 = X ^ (n + 1) := by
      simp [parameterPolynomial, AnalyticPreparation.distinguishedPolynomial, ha0]
    change (taylor (c 0) (parameterPolynomial (n + 1) a 0)).coeff i.val = 0
    rw [hc0, hp0, taylor_zero, coeff_X_pow]
    simp only [if_neg i.isLt.ne]
  have hcenter : b (Fin.last n) = fun _ => 0 := by
    funext t
    have hsum : (∑ i : Fin (n + 1), a i t * (c t ^ (i.val - n) * (i.val.choose n : ℝ))) =
        a (Fin.last n) t := by
      rw [sum_eq_single (Fin.last n)]
      · simp
      · intro i hi hne
        have hil : i.val < n := by
          have hiv : i.val ≠ n := by
            intro h
            apply hne
            exact Fin.ext (by simpa only [Fin.val_last] using h)
          omega
        rw [Nat.choose_eq_zero_of_lt hil]
        simp
      · intro h
        exact (h (mem_univ _)).elim
    change (taylor (c t) (parameterPolynomial (n + 1) a t)).coeff (Fin.last n).val = 0
    rw [parameterPolynomial_taylor_coeff, Fin.val_last, hsum]
    simp only [Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right]
    dsimp only [c]
    have hd : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  exact ⟨c, b, hc, hc0, hb, hb0, hcenter, polynomialFamily_translation a c⟩

/-- The cubic family `y³ + t y² - t²` satisfies all analytic and central
coefficient conditions simultaneously. Centering removes its moving
quadratic coefficient while preserving the actual polynomial identity.
Auxiliary example for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
example : let a : Fin 3 → ℝ → ℝ := fun i t => if i = 0 then -(t ^ 2) else
    if i = 2 then t else 0
    ∃ (c : ℝ → ℝ) (b : Fin 3 → ℝ → ℝ), AnalyticAt ℝ c 0 ∧ c 0 = 0 ∧
      (∀ i, AnalyticAt ℝ (b i) 0) ∧ (∀ i, b i 0 = 0) ∧ b 2 = (fun _ => 0) ∧
      ∀ t y : ℝ, polynomialFamily 3 a (t, y + c t) = polynomialFamily 3 b (t, y) := by
  apply analytic_polynomial_centering
  · intro i
    fin_cases i
    · exact (analyticAt_id.fun_pow 2).fun_neg
    · exact analyticAt_const
    · exact analyticAt_id
  · intro i
    fin_cases i <;> simp

end Transformer.Normalization

/- Flattened from Transformer.Normalization.PolynomialDegreeReduction -/
/-
# Newton normalization and preparation decrease the polynomial degree

Positive-side real root accumulation survives Newton scaling. For a centered
normalized polynomial, preparation at any central root has strictly smaller
degree. Together these give the recursive step in real Newton--Puiseux lifting.
-/


open Filter Set Polynomial
open scoped BigOperators

namespace Transformer.Normalization

/-- The next coefficient of a positive-degree parameter polynomial is
the specified next-to-leading coefficient. Auxiliary for Appendix D.1,
`lem: loj`, of arXiv:2510.22026v2. -/
theorem parameterPolynomial_nextCoeff {n : ℕ} (a : Fin (n + 1) → ℝ → ℝ) (t : ℝ) :
    (parameterPolynomial (n + 1) a t).nextCoeff = a (Fin.last n) t := by
  rw [nextCoeff_of_natDegree_pos (by rw [parameterPolynomial_natDegree]; omega),
    parameterPolynomial_natDegree, Nat.add_sub_cancel_right]
  exact parameterPolynomial_coeff a t (Fin.last n)

/-- Real roots accumulating at positive parameters remain frequent after
Newton scaling. Division by the nonzero power of the positive parameter
lifts each actual root to a root of the normalized polynomial. Auxiliary
for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem newton_normalized_roots_frequent {d p q : ℕ} (a b : Fin d → ℝ → ℝ)
    (hq : 0 < q)
    (hcoeff : ∀ᶠ s in nhds (0 : ℝ), ∀ i,
      a i (s ^ q) = s ^ (p * (d - i.val)) * b i s)
    (hroots : ∃ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
      ∃ y : ℝ, polynomialFamily d a (t, y) = 0) :
    ∃ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0), ∃ y : ℝ, polynomialFamily d b (s, y) = 0 := by
  have hramified : ∃ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0),
      ∃ y : ℝ, polynomialFamily d a (s ^ q, y) = 0 :=
    (frequently_positive_power_iff q hq (fun t => ∃ y, polynomialFamily d a (t, y) = 0)).mpr
      hroots
  have hpositive : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0), 0 < s := self_mem_nhdsWithin
  apply (hramified.and_eventually
    (((newton_polynomial_roots_iff a b hcoeff).filter_mono nhdsWithin_le_nhds).and
      hpositive)).mono
  intro s hs
  obtain ⟨y, hy⟩ := hs.1
  have hsne : s ≠ 0 := hs.2.2.ne'
  refine ⟨y / s ^ p, (hs.2.1 hsne _).mp ?_⟩
  have hcancel : s ^ p * (y / s ^ p) = y := mul_div_cancel₀ y (pow_ne_zero _ hsne)
  simpa only [hcancel, polynomialFamily] using hy

/-- At every central root of a centered analytic family with a nonzero
lower central coefficient, real preparation yields a positive degree
strictly smaller than the original degree. No root simplicity or bound
on the original degree is assumed. Auxiliary for the general degree
induction in Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem centered_analytic_polynomial_degree_reduction {n : ℕ}
    (a : Fin (n + 1) → ℝ → ℝ) (ha : ∀ i, AnalyticAt ℝ (a i) 0)
    (hcenter : a (Fin.last n) 0 = 0) (hnonzero : ∃ i, a i 0 ≠ 0)
    (r : ℝ) (hroot : (parameterPolynomial (n + 1) a 0).IsRoot r) :
    ∃ (m : ℕ) (b : Fin m → ℝ → ℝ) (u : ℝ × ℝ → ℝ), 0 < m ∧ m < n + 1 ∧
      (∀ i, AnalyticAt ℝ (b i) 0) ∧ (∀ i, b i 0 = 0) ∧
      AnalyticAt ℝ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ x in nhds (0 : ℝ × ℝ),
        polynomialFamily (n + 1) a (x.1, r + x.2) = u x * polynomialFamily m b x := by
  let P := parameterPolynomial (n + 1) a 0
  have hPcenter : P.nextCoeff = 0 := by
    rw [parameterPolynomial_nextCoeff, hcenter]
  have hPnontrivial : P ≠ X ^ P.natDegree := by
    intro heq
    obtain ⟨i, hi⟩ := hnonzero
    apply hi
    have hc := congrArg (fun Q : Polynomial ℝ => Q.coeff i.val) heq
    rw [parameterPolynomial_natDegree, parameterPolynomial_coeff, coeff_X_pow,
      if_neg i.isLt.ne] at hc
    exact hc
  have hmult := centered_polynomial_root_multiplicity_lt P
    (parameterPolynomial_monic a 0) hPcenter hPnontrivial r hroot
  obtain ⟨b, u, hm, hb, hb0, hu, hu0, heq⟩ :=
    analytic_polynomial_preparation_at_root a ha r hroot
  refine ⟨P.rootMultiplicity r, b, u, hm, ?_, hb, hb0, hu, hu0, heq⟩
  simpa only [P, parameterPolynomial_natDegree] using hmult.2

/-- The cubic `y³ - t³` has the exact Newton normalization `y = t w`
with normalized polynomial `w³ - 1`. Its real root `y=t` proves the
positive-side accumulation and all scaling hypotheses simultaneously.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
example : ∃ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0), ∃ y : ℝ,
    polynomialFamily 3 (fun i _ => if i = 0 then -1 else 0) (s, y) = 0 := by
  let a : Fin 3 → ℝ → ℝ := fun i t => if i = 0 then -(t ^ 3) else 0
  let b : Fin 3 → ℝ → ℝ := fun i _ => if i = 0 then -1 else 0
  have hcoeff : ∀ᶠ s in nhds (0 : ℝ), ∀ i : Fin 3,
      a i (s ^ 1) = s ^ (1 * (3 - i.val)) * b i s :=
    Eventually.of_forall (fun s i => by fin_cases i <;> simp [a, b])
  have : NeBot (nhdsWithin (0 : ℝ) (Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
  have hroots : ∃ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
      ∃ y : ℝ, polynomialFamily 3 a (t, y) = 0 :=
    (Eventually.of_forall (fun t => ⟨t, by simp [a, polynomialFamily]⟩)).frequently
  exact newton_normalized_roots_frequent a b (by omega) hcoeff hroots

/-- The centered cubic `y³ - 3y + 2 - t` has a double central root at one
and a nonzero lower central coefficient. Its preparation satisfies the
strict-degree-decrease hypotheses simultaneously. Auxiliary for Appendix
D.1, `lem: loj`, of arXiv:2510.22026v2. -/
example : let a : Fin 3 → ℝ → ℝ := fun i t => if i = 0 then 2 - t else
    if i = 1 then -3 else 0
    ∃ (m : ℕ) (b : Fin m → ℝ → ℝ) (u : ℝ × ℝ → ℝ), 0 < m ∧ m < 3 ∧
      (∀ i, AnalyticAt ℝ (b i) 0) ∧ (∀ i, b i 0 = 0) ∧
      AnalyticAt ℝ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ x in nhds (0 : ℝ × ℝ),
        polynomialFamily 3 a (x.1, 1 + x.2) = u x * polynomialFamily m b x := by
  apply centered_analytic_polynomial_degree_reduction
  · intro i
    fin_cases i
    · exact analyticAt_const.fun_sub analyticAt_id
    · exact analyticAt_const
    · exact analyticAt_const
  · simp [Fin.last]
  · exact ⟨0, by norm_num⟩
  · norm_num [IsRoot, parameterPolynomial_eval, polynomialFamily, Fin.sum_univ_succ, if_neg (by decide : (2 : Fin 3) ≠ 1)]

end Transformer.Normalization

/- Flattened from Transformer.Normalization.PolynomialRootBounds -/
/-
# Uniform bounds for real roots of analytic monic families

The elementary monic root bound gives a compact interval containing all
real roots at sufficiently small parameters. It applies after Newton
normalization, where the central polynomial need not be a pure power.
-/


open Filter Finset
open scoped BigOperators

namespace Transformer.Normalization

/-- Every real root of a positive-degree monic polynomial is bounded by
one plus the sum of the absolute lower coefficients. Auxiliary compactness
input for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem polynomial_root_abs_bound {n : ℕ} (a : Fin (n + 1) → ℝ → ℝ)
    (t y : ℝ) (hroot : polynomialFamily (n + 1) a (t, y) = 0) :
    |y| ≤ 1 + ∑ i : Fin (n + 1), |a i t| := by
  let S : ℝ := ∑ i : Fin (n + 1), |a i t|
  have hS : 0 ≤ S := sum_nonneg (fun i _ => abs_nonneg _)
  by_contra hn
  have hylarge : 1 + S < |y| := lt_of_not_ge hn
  have hyone : 1 ≤ |y| := by linarith
  have hypos : 0 < |y| := by linarith
  have habs : |y| ^ (n + 1) = |∑ i : Fin (n + 1), a i t * y ^ i.val| := by
    have heq : y ^ (n + 1) = -(∑ i : Fin (n + 1), a i t * y ^ i.val) := by
      dsimp only [polynomialFamily] at hroot
      linarith
    rw [← abs_pow, heq, abs_neg]
  have hsum : |y| ^ (n + 1) ≤ S * |y| ^ n := by
    rw [habs]
    calc
      |∑ i : Fin (n + 1), a i t * y ^ i.val| ≤
          ∑ i : Fin (n + 1), |a i t * y ^ i.val| := abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin (n + 1), |a i t| * |y| ^ i.val := by
        simp only [abs_mul, abs_pow]
      _ ≤ ∑ i : Fin (n + 1), |a i t| * |y| ^ n := by
        apply sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hyone (by omega)) (abs_nonneg _)
      _ = S * |y| ^ n := by rw [sum_mul]
  have hpowpos : 0 < |y| ^ n := pow_pos hypos n
  rw [pow_succ] at hsum
  have hyle : |y| ≤ S := (mul_le_mul_iff_of_pos_left hpowpos).mp (by
    simpa only [mul_comm] using hsum)
  linarith

/-- Analytic coefficient germs give a positive uniform bound for every
real root at every sufficiently small parameter. All roots, including
repeated roots, lie in one compact interval. Auxiliary for Appendix D.1,
`lem: loj`, of arXiv:2510.22026v2. -/
theorem analytic_polynomial_roots_bounded {n : ℕ} (a : Fin (n + 1) → ℝ → ℝ)
    (ha : ∀ i, AnalyticAt ℝ (a i) 0) :
    ∃ B > 0, ∀ᶠ t in nhds (0 : ℝ), ∀ y : ℝ,
      polynomialFamily (n + 1) a (t, y) = 0 → |y| ≤ B := by
  let S : ℝ → ℝ := fun t => ∑ i : Fin (n + 1), |a i t|
  have hS : ContinuousAt S 0 := by
    exact tendsto_finsetSum Finset.univ (fun i hi => (ha i).continuousAt.abs.tendsto)
  have hnear : ∀ᶠ t in nhds (0 : ℝ), S t < S 0 + 1 :=
    hS.eventually (Iio_mem_nhds (by linarith))
  refine ⟨S 0 + 2, by dsimp only [S]; positivity, ?_⟩
  filter_upwards [hnear] with t ht
  intro y hy
  have h := polynomial_root_abs_bound a t y hy
  change |y| ≤ 1 + S t at h
  linarith

/-- The cubic `y³ - t²` has analytic coefficients and real roots for
positive parameters. Its positive root at parameter one simultaneously
exercises the elementary root bound and the analytic uniform bound.
Auxiliary example for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
example : let a : Fin 3 → ℝ → ℝ := fun i t => if i = 0 then -(t ^ 2) else 0
    (|(1 : ℝ)| ≤ 1 + ∑ i : Fin 3, |a i 1|) ∧
      ∃ B > 0, ∀ᶠ t in nhds (0 : ℝ), ∀ y : ℝ,
        polynomialFamily 3 a (t, y) = 0 → |y| ≤ B := by
  constructor
  · apply polynomial_root_abs_bound
    norm_num [polynomialFamily, Fin.sum_univ_succ]
  · apply analytic_polynomial_roots_bounded
    intro i
    split_ifs
    · exact (analyticAt_id.fun_pow 2).fun_neg
    · exact analyticAt_const

end Transformer.Normalization

/- Flattened from Transformer.Normalization.PolynomialRootCluster -/
/-
# Central limits of real polynomial roots

Uniform monic root bounds give a convergent subsequence of real roots at
parameters approaching zero from above. Its limit is a root of the actual
central polynomial, and the shifted roots accumulate at the origin.
-/


open Filter Set

namespace Transformer.Normalization

/-- Frequently occurring positive-parameter real roots of an analytic monic
family accumulate at a root of its central polynomial. The joint shifted
root set accumulates at the origin, retaining the positive-side condition.
Auxiliary for the degree induction in Appendix D.1, `lem: loj`, of
arXiv:2510.22026v2. -/
theorem analytic_polynomial_root_cluster {n : ℕ} (a : Fin (n + 1) → ℝ → ℝ)
    (ha : ∀ i, AnalyticAt ℝ (a i) 0)
    (hroots : ∃ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
      ∃ y : ℝ, polynomialFamily (n + 1) a (t, y) = 0) :
    ∃ r : ℝ, (parameterPolynomial (n + 1) a 0).IsRoot r ∧
      ∃ᶠ x in nhds (0 : ℝ × ℝ), 0 < x.1 ∧
        polynomialFamily (n + 1) a (x.1, r + x.2) = 0 := by
  obtain ⟨B, hB, hbound⟩ := analytic_polynomial_roots_bounded a ha
  have hpositive : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), 0 < t := self_mem_nhdsWithin
  have hbounded : ∃ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
      0 < t ∧ ∃ y : ℝ, polynomialFamily (n + 1) a (t, y) = 0 ∧ |y| ≤ B := by
    apply (hroots.and_eventually
      ((hbound.filter_mono nhdsWithin_le_nhds).and hpositive)).mono
    intro t ht
    obtain ⟨y, hy⟩ := ht.1
    exact ⟨ht.2.2, y, hy, ht.2.1 y hy⟩
  obtain ⟨ts, hts, hseq⟩ := frequently_iff_seq_forall.mp hbounded
  choose ys hys hysB using fun k => (hseq k).2
  have hysIcc (k : ℕ) : ys k ∈ Icc (-B) B := abs_le.mp (hysB k)
  obtain ⟨r, hr, phi, hphi, hyr⟩ := (isCompact_Icc : IsCompact (Icc (-B) B)).tendsto_subseq hysIcc
  have htzero : Tendsto (fun k => ts (phi k)) atTop (nhds (0 : ℝ)) :=
    (hts.mono_right nhdsWithin_le_nhds).comp hphi.tendsto_atTop
  let gamma : ℕ → ℝ × ℝ := fun k => (ts (phi k), ys (phi k) - r)
  have hgamma : Tendsto gamma atTop (nhds (0 : ℝ × ℝ)) := by
    simpa only [gamma, Function.comp_def, sub_self, Prod.mk_zero_zero] using
      htzero.prodMk_nhds (hyr.sub_const r)
  have hgammazero (k : ℕ) : polynomialFamily (n + 1) a
      ((gamma k).1, r + (gamma k).2) = 0 := by
    simpa only [gamma, add_sub_cancel] using hys (phi k)
  have hvalue : polynomialFamily (n + 1) a (0, r) = 0 := by
    have hlim := (polynomialFamily_analyticAt a ha r).continuousAt.tendsto.comp hgamma
    have heq : (fun k => polynomialFamily (n + 1) a ((gamma k).1, r + (gamma k).2)) =
        fun _ => (0 : ℝ) := by funext k; exact hgammazero k
    have hzlim : Tendsto (fun k => polynomialFamily (n + 1) a
        ((gamma k).1, r + (gamma k).2)) atTop (nhds (0 : ℝ)) := by
      rw [heq]
      exact tendsto_const_nhds
    simpa only [Prod.fst_zero, Prod.snd_zero, add_zero] using tendsto_nhds_unique hlim hzlim
  refine ⟨r, by simpa only [Polynomial.IsRoot, parameterPolynomial_eval] using hvalue, ?_⟩
  apply hgamma.frequently
  apply Eventually.frequently
  exact Eventually.of_forall (fun k => ⟨(hseq (phi k)).1, hgammazero k⟩)

/-- The family `y² - (1 + t)` has real roots at every positive parameter.
Its central roots are nonzero, so the example exercises root accumulation
away from the original distinguished-variable origin. Auxiliary for
Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
example : let a : Fin 2 → ℝ → ℝ := fun i t => if i = 0 then -(1 + t) else 0
    ∃ r : ℝ, (parameterPolynomial 2 a 0).IsRoot r ∧
      ∃ᶠ x in nhds (0 : ℝ × ℝ), 0 < x.1 ∧ polynomialFamily 2 a (x.1, r + x.2) = 0 := by
  apply analytic_polynomial_root_cluster
  · intro i
    split_ifs
    · exact (analyticAt_const.fun_add analyticAt_id).fun_neg
    · exact analyticAt_const
  · have : NeBot (nhdsWithin (0 : ℝ) (Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
    have hpositive : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), 0 < t := self_mem_nhdsWithin
    apply hpositive.frequently.mono
    intro t ht
    refine ⟨Real.sqrt (1 + t), ?_⟩
    simpa [polynomialFamily, Fin.sum_univ_succ, sub_eq_add_neg] using
      sub_eq_zero.mpr (Real.sq_sqrt (by linarith : 0 ≤ 1 + t))

end Transformer.Normalization

/- Flattened from Transformer.Normalization.PreparedRootAccumulation -/
/-
# Root accumulation passes through analytic preparation

A nonvanishing preparation unit can be cancelled at roots accumulating
from positive parameters. The resulting prepared polynomial has real roots
frequently on the same positive side.
-/


open Filter Set

namespace Transformer.Normalization

/-- A local preparation at a central root preserves positive-side
accumulation of real roots. The unit is checked to be nonzero on a
neighborhood before cancellation. Auxiliary for the degree induction in
Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem frequent_roots_of_polynomial_preparation {d m : ℕ}
    (a : Fin d → ℝ → ℝ) (b : Fin m → ℝ → ℝ) (r : ℝ) (u : ℝ × ℝ → ℝ)
    (hu : ContinuousAt u 0) (hu0 : u 0 ≠ 0)
    (hidentity : ∀ᶠ x in nhds (0 : ℝ × ℝ),
      polynomialFamily d a (x.1, r + x.2) = u x * polynomialFamily m b x)
    (hacc : ∃ᶠ x in nhds (0 : ℝ × ℝ), 0 < x.1 ∧
      polynomialFamily d a (x.1, r + x.2) = 0) :
    ∃ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), ∃ y : ℝ, polynomialFamily m b (t, y) = 0 := by
  by_contra h
  have hno : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
      ¬ ∃ y : ℝ, polynomialFamily m b (t, y) = 0 := not_frequently.mp h
  have hno0 : ∀ᶠ t in nhds (0 : ℝ), 0 < t →
      ¬ ∃ y : ℝ, polynomialFamily m b (t, y) = 0 := eventually_nhdsWithin_iff.mp hno
  have hfst : Tendsto (fun x : ℝ × ℝ => x.1) (nhds 0) (nhds 0) :=
    continuous_fst.tendsto 0
  have hunit : ∀ᶠ x in nhds (0 : ℝ × ℝ), u x ≠ 0 := hu.eventually_ne hu0
  obtain ⟨x, hx⟩ := (hacc.and_eventually
    (hidentity.and (hunit.and (hfst.eventually hno0)))).exists
  have hroot : polynomialFamily m b x = 0 :=
    (mul_eq_zero.mp (hx.2.1.symm.trans hx.1.2)).resolve_left hx.2.2.1
  exact hx.2.2.2 hx.1.1 ⟨x.2, hroot⟩

/-- The family `y² - t` already is its own preparation with unit one.
Positive roots accumulate at the origin, so all cancellation and
accumulation hypotheses hold jointly. Auxiliary example for Appendix
D.1, `lem: loj`, of arXiv:2510.22026v2. -/
example : let a : Fin 2 → ℝ → ℝ := fun i t => if i = 0 then -t else 0
    ∃ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), ∃ y : ℝ, polynomialFamily 2 a (t, y) = 0 := by
  have : NeBot (nhdsWithin (0 : ℝ) (Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
  have hpositive : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), 0 < t := self_mem_nhdsWithin
  let gamma : ℝ → ℝ × ℝ := fun t => (t ^ 2, t)
  have hgamma : Tendsto gamma (nhdsWithin 0 (Ioi 0)) (nhds (0 : ℝ × ℝ)) := by
    have hc : ContinuousAt gamma 0 := by fun_prop
    simpa [gamma, Prod.mk_zero_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hacc : ∃ᶠ x in nhds (0 : ℝ × ℝ), 0 < x.1 ∧
      polynomialFamily 2 (fun i t => if i = 0 then -t else 0) x = 0 := by
    apply hgamma.frequently
    apply hpositive.frequently.mono
    intro t ht
    refine ⟨sq_pos_of_pos ht, ?_⟩
    simp [gamma, polynomialFamily]
  apply frequent_roots_of_polynomial_preparation
    (d := 2) (m := 2)
    (a := fun i t => if i = 0 then -t else 0)
    (b := fun i t => if i = 0 then -t else 0) (r := 0) (u := fun _ => 1)
    (hu := continuousAt_const) (hu0 := one_ne_zero)
  · exact Eventually.of_forall (fun x => by simp)
  · simpa only [zero_add] using hacc

end Transformer.Normalization

/- Flattened from Transformer.Normalization.RamifiedPolynomialRoot -/
/-
# Real Newton--Puiseux root lifting in arbitrary degree

A real analytic monic polynomial family with central polynomial `y^d`
and real roots accumulating from positive parameters has an analytic root
after a positive integral power substitution. The proof uses centering,
Newton scaling, compactness, and real preparation to decrease the degree.
-/


open Filter Set

namespace Transformer.Normalization

/-- An analytic monic polynomial of arbitrary degree with central
polynomial `y^d` has a real analytic ramified root whenever real roots
accumulate from the positive parameter side. No simplicity, discriminant
condition, or bound on the degree is assumed. The polynomial identity
holds on a full real neighborhood of the new parameter origin.
Auxiliary Newton--Puiseux input for singular curve selection in
Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem analytic_ramified_polynomial_root (d : ℕ) (a : Fin d → ℝ → ℝ)
    (ha : ∀ i, AnalyticAt ℝ (a i) 0) (ha0 : ∀ i, a i 0 = 0)
    (hroots : ∃ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
      ∃ y : ℝ, polynomialFamily d a (t, y) = 0) :
    ∃ (q : ℕ) (g : ℝ → ℝ), 0 < q ∧ AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧
      ∀ᶠ s in nhds (0 : ℝ), polynomialFamily d a (s ^ q, g s) = 0 := by
  classical
  induction d using Nat.strong_induction_on with
  | h d ih =>
    cases d with
    | zero =>
      obtain ⟨t, y, hy⟩ := hroots.exists
      simp [polynomialFamily] at hy
    | succ n =>
      obtain ⟨c, b, hc, hc0, hb, hb0, hcenter, htranslate⟩ :=
        analytic_polynomial_centering a ha ha0
      have hbroots : ∃ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
          ∃ y : ℝ, polynomialFamily (n + 1) b (t, y) = 0 := by
        apply hroots.mono
        rintro t ⟨y, hy⟩
        refine ⟨y - c t, ?_⟩
        rw [← htranslate t (y - c t), sub_add_cancel]
        exact hy
      by_cases hzero : ∀ i, ∀ᶠ t in nhds (0 : ℝ), b i t = 0
      · refine ⟨1, c, by omega, hc, hc0, ?_⟩
        filter_upwards [eventually_all.mpr hzero] with s hs
        have hB : polynomialFamily (n + 1) b (s, 0) = 0 := by
          simp [polynomialFamily, hs]
        simpa only [pow_one, zero_add] using (htranslate s 0).trans hB
      have hnonzero : ∃ i, ¬ ∀ᶠ t in nhds (0 : ℝ), b i t = 0 := not_forall.mp hzero
      obtain ⟨p, q, beta, hp, hq, hbeta, hbeta0, hpreserve, hcoeff⟩ :=
        analytic_newton_coefficient_scaling b hb hb0 hnonzero
      have hbetaroots := newton_normalized_roots_frequent b beta hq hcoeff hbroots
      obtain ⟨r, hroot, hacc⟩ := analytic_polynomial_root_cluster beta hbeta hbetaroots
      have hbetacenter : beta (Fin.last n) 0 = 0 := by
        have hbzero : ∀ᶠ t in nhds (0 : ℝ), b (Fin.last n) t = 0 := by simp [hcenter]
        simp only [hpreserve (Fin.last n) hbzero]
      obtain ⟨m, A, U, _, hmd, hA, hA0, hU, hU0, hprepare⟩ :=
        centered_analytic_polynomial_degree_reduction beta hbeta hbetacenter hbeta0 r hroot
      have hAroots := frequent_roots_of_polynomial_preparation beta A r U
        hU.continuousAt hU0 hprepare hacc
      obtain ⟨k, g, hk, hg, hg0, hgroot⟩ := ih m hmd A hA hA0 hAroots
      have hQ : 0 < k * q := Nat.mul_pos hk hq
      have hP : 0 < k * p := Nat.mul_pos hk hp
      have hpower : AnalyticAt ℝ (fun s : ℝ => s ^ (k * q)) 0 := analyticAt_id.fun_pow _
      have hcat : AnalyticAt ℝ c ((0 : ℝ) ^ (k * q)) := by simpa [hQ.ne'] using hc
      have hccomp : AnalyticAt ℝ (fun s : ℝ => c (s ^ (k * q))) 0 :=
        hcat.comp (f := fun s : ℝ => s ^ (k * q)) (x := 0) hpower
      let gamma : ℝ → ℝ := fun s => s ^ (k * p) * (r + g s) + c (s ^ (k * q))
      have hgamma : AnalyticAt ℝ gamma 0 :=
        ((analyticAt_id.fun_pow _).fun_mul (analyticAt_const.fun_add hg)).fun_add hccomp
      have hgamma0 : gamma 0 = 0 := by simp [gamma, hP.ne', hQ.ne', hc0]
      refine ⟨k * q, gamma, hQ, hgamma, hgamma0, ?_⟩
      have hpowerK : Tendsto (fun s : ℝ => s ^ k) (nhds 0) (nhds 0) := by
        simpa [hk.ne'] using
          ((analyticAt_id (𝕜 := ℝ) (z := (0 : ℝ))).fun_pow k).continuousAt.tendsto
      have hpath : Tendsto (fun s : ℝ => (s ^ k, g s)) (nhds 0)
          (nhds (0 : ℝ × ℝ)) := by
        simpa only [hg0, Prod.mk_zero_zero] using hpowerK.prodMk_nhds hg.continuousAt.tendsto
      filter_upwards [hgroot, hpath.eventually hprepare,
        hpowerK.eventually (newton_polynomial_factorization b beta hcoeff)] with s hsroot hsP hsN
      have hnormalized : polynomialFamily (n + 1) beta (s ^ k, r + g s) = 0 := by
        rw [hsP, hsroot, mul_zero]
      have hscaled : polynomialFamily (n + 1) b
          (s ^ (k * q), s ^ (k * p) * (r + g s)) = 0 := by
        change ∀ y : ℝ, polynomialFamily (n + 1) b ((s ^ k) ^ q, (s ^ k) ^ p * y) =
          (s ^ k) ^ (p * (n + 1)) * polynomialFamily (n + 1) beta (s ^ k, y) at hsN
        have h := hsN (r + g s)
        rw [hnormalized, mul_zero] at h
        simpa only [← pow_mul] using h
      change polynomialFamily (n + 1) a
        (s ^ (k * q), s ^ (k * p) * (r + g s) + c (s ^ (k * q))) = 0
      rw [htranslate]
      exact hscaled

/-- The degree-five singular polynomial `y⁵ - t²` has a real root for
every positive parameter. All hypotheses of the unrestricted-degree
lifting theorem hold jointly; odd degree and a multiple central root
exercise the Newton induction. Auxiliary for Appendix D.1, `lem: loj`,
of arXiv:2510.22026v2. -/
example : let a : Fin 5 → ℝ → ℝ := fun i t => if i = 0 then -(t ^ 2) else 0
    ∃ (q : ℕ) (g : ℝ → ℝ), 0 < q ∧ AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧
      ∀ᶠ s in nhds (0 : ℝ), polynomialFamily 5 a (s ^ q, g s) = 0 := by
  apply analytic_ramified_polynomial_root
  · intro i
    split_ifs
    · exact (analyticAt_id.fun_pow 2).fun_neg
    · exact analyticAt_const
  · intro i
    simp
  · have : NeBot (nhdsWithin (0 : ℝ) (Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
    have hpositive : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), 0 < t := self_mem_nhdsWithin
    apply hpositive.frequently.mono
    intro t ht
    refine ⟨(t ^ 2) ^ ((5 : ℝ)⁻¹), ?_⟩
    simpa [polynomialFamily, Fin.sum_univ_succ, sub_eq_add_neg] using
      sub_eq_zero.mpr (Real.rpow_inv_natCast_pow (sq_nonneg t) (by omega : (5 : ℕ) ≠ 0))

end Transformer.Normalization

/- Flattened from Transformer.Normalization.PolynomialFamilyCoefficients -/
/-
# Analyticity of every polynomial coefficient

Lower coefficients are the given analytic functions; the leading coefficient
is one and all higher coefficients are zero. This finite coefficient API
allows analytic division by a moving linear root factor.
-/


open Polynomial
open scoped BigOperators

namespace Transformer.Normalization

/-- Every coefficient of an analytic monic family is analytic in its
parameter, including the leading and higher coefficients. Auxiliary
for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem parameterPolynomial_coeff_analyticAt {d : ℕ} (a : Fin d → ℝ → ℝ)
    (ha : ∀ i, AnalyticAt ℝ (a i) 0) (j : ℕ) :
    AnalyticAt ℝ (fun t => (parameterPolynomial d a t).coeff j) 0 := by
  by_cases hj : j < d
  · have heq : (fun t => (parameterPolynomial d a t).coeff j) = a ⟨j, hj⟩ := by
      funext t
      exact parameterPolynomial_coeff a t ⟨j, hj⟩
    rw [heq]
    exact ha ⟨j, hj⟩
  by_cases hjeq : j = d
  · subst j
    have heq : (fun t => (parameterPolynomial d a t).coeff d) = fun _ => 1 := by
      funext t
      simpa only [parameterPolynomial_natDegree] using (parameterPolynomial_monic a t).coeff_natDegree
    rw [heq]
    exact analyticAt_const
  · have heq : (fun t => (parameterPolynomial d a t).coeff j) = fun _ => 0 := by
      funext t
      apply coeff_eq_zero_of_natDegree_lt
      rw [parameterPolynomial_natDegree]
      omega
    rw [heq]
    exact analyticAt_const

/-- Vanishing lower coefficients give the actual central polynomial
`X^d`, rather than only a vanishing value at one point. Auxiliary for
Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem parameterPolynomial_origin {d : ℕ} (a : Fin d → ℝ → ℝ)
    (ha0 : ∀ i, a i 0 = 0) : parameterPolynomial d a 0 = X ^ d := by
  simp [parameterPolynomial, AnalyticPreparation.distinguishedPolynomial, ha0]

/-- A cubic with constant coefficient `t²` and quadratic coefficient `t`
satisfies the analytic and zero-origin hypotheses simultaneously. The
example covers every coefficient index, including those beyond the degree.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
example : let a : Fin 3 → ℝ → ℝ := fun i t => if i = 0 then t ^ 2 else
    if i = 2 then t else 0
    (∀ j, AnalyticAt ℝ (fun t => (parameterPolynomial 3 a t).coeff j) 0) ∧
      parameterPolynomial 3 a 0 = X ^ 3 := by
  constructor
  · intro j
    apply parameterPolynomial_coeff_analyticAt
    intro i
    fin_cases i
    · exact analyticAt_id.fun_pow 2
    · exact analyticAt_const
    · exact analyticAt_id
  · apply parameterPolynomial_origin
    intro i
    fin_cases i <;> simp

end Transformer.Normalization

/- Flattened from Transformer.Normalization.PolynomialRootDivision -/
/-
# Division by an analytic ramified root

The monic quotient by a moving root has analytic coefficients and degree
one smaller. At the origin its central polynomial is again a pure power.
The actual factorization retains every other root of the original family.
-/


open Filter Polynomial Finset
open scoped BigOperators

noncomputable section

namespace Transformer.Normalization

/-- Removing an analytic ramified root from a monic family leaves an
analytic monic family of degree one smaller, with zero central lower
coefficients. The factorization holds for every polynomial variable at
every sufficiently small ramified parameter. Auxiliary for complete
root-branch coverage in Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem analytic_polynomial_division_by_root {n q : ℕ}
    (a : Fin (n + 1) → ℝ → ℝ) (ha : ∀ i, AnalyticAt ℝ (a i) 0)
    (ha0 : ∀ i, a i 0 = 0) (hq : 0 < q) (g : ℝ → ℝ)
    (hg : AnalyticAt ℝ g 0) (hg0 : g 0 = 0)
    (hroot : ∀ᶠ t in nhds (0 : ℝ), polynomialFamily (n + 1) a (t ^ q, g t) = 0) :
    ∃ b : Fin n → ℝ → ℝ, (∀ i, AnalyticAt ℝ (b i) 0) ∧ (∀ i, b i 0 = 0) ∧
      ∀ᶠ t in nhds (0 : ℝ), ∀ y : ℝ,
        polynomialFamily (n + 1) a (t ^ q, y) = (y - g t) * polynomialFamily n b (t, y) := by
  let A : Fin (n + 1) → ℝ → ℝ := fun i t => a i (t ^ q)
  have hpower : AnalyticAt ℝ (fun t : ℝ => t ^ q) 0 := analyticAt_id.fun_pow q
  have hA (i : Fin (n + 1)) : AnalyticAt ℝ (A i) 0 :=
    (by simpa [hq.ne'] using ha i : AnalyticAt ℝ (a i) ((0 : ℝ) ^ q)).comp
      (f := fun t : ℝ => t ^ q) (x := 0) hpower
  have hA0 (i : Fin (n + 1)) : A i 0 = 0 := by simp only [A, zero_pow hq.ne', ha0]
  let Q : ℝ → Polynomial ℝ := fun t => parameterPolynomial (n + 1) A t /ₘ (X - C (g t))
  let b : Fin n → ℝ → ℝ := fun i t => (Q t).coeff i.val
  have hb (i : Fin n) : AnalyticAt ℝ (b i) 0 := by
    have hform : b i = fun t => ∑ j ∈ Icc (i.val + 1) (n + 1),
        g t ^ (j - (i.val + 1)) * (parameterPolynomial (n + 1) A t).coeff j := by
      funext t
      simpa only [parameterPolynomial_natDegree] using
        coeff_divByMonic_X_sub_C (parameterPolynomial (n + 1) A t) (g t) i.val
    rw [hform]
    apply Finset.analyticAt_fun_sum
    intro j hj
    exact (hg.fun_pow _).fun_mul (parameterPolynomial_coeff_analyticAt A hA j)
  have hb0 (i : Fin n) : b i 0 = 0 := by
    change (parameterPolynomial (n + 1) A 0 /ₘ (X - C (g 0))).coeff i.val = 0
    rw [hg0, C_0, sub_zero, parameterPolynomial_origin A hA0, pow_succ',
      mul_divByMonic_cancel_left _ monic_X, coeff_X_pow, if_neg i.isLt.ne]
  have hQdegree (t : ℝ) : (Q t).natDegree = n := by
    change (parameterPolynomial (n + 1) A t /ₘ (X - C (g t))).natDegree = n
    rw [natDegree_divByMonic _ (monic_X_sub_C _), parameterPolynomial_natDegree,
      natDegree_X_sub_C, Nat.add_sub_cancel_right]
  have hQmonic (t : ℝ) : (Q t).Monic := by
    have hpdegree : (parameterPolynomial (n + 1) A t).degree ≠ 0 := by
      rw [degree_eq_natDegree (parameterPolynomial_monic A t).ne_zero,
        parameterPolynomial_natDegree]
      exact_mod_cast Nat.succ_ne_zero n
    change (parameterPolynomial (n + 1) A t /ₘ (X - C (g t))).leadingCoeff = 1
    rw [leadingCoeff_divByMonic_X_sub_C _ hpdegree]
    exact parameterPolynomial_monic A t
  have hQeval (t y : ℝ) : (Q t).eval y = polynomialFamily n b (t, y) := by
    have heq := congrArg (fun P : Polynomial ℝ => P.eval y)
      (monic_eq_leading_add_fin (Q t) (hQmonic t) (hQdegree t))
    simpa only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C,
      polynomialFamily, b] using heq
  refine ⟨b, hb, hb0, ?_⟩
  filter_upwards [hroot] with t ht
  intro y
  have htroot : (parameterPolynomial (n + 1) A t).IsRoot (g t) := by
    simpa only [IsRoot, parameterPolynomial_eval, polynomialFamily, A] using ht
  have heq := congrArg (fun P : Polynomial ℝ => P.eval y)
    (mul_divByMonic_eq_iff_isRoot.mpr htroot)
  rw [eval_mul, eval_sub, eval_X, eval_C, hQeval, parameterPolynomial_eval] at heq
  simpa only [polynomialFamily, A] using heq.symm

/-- The analytic root `g(t) = t` of `y³ - t³` satisfies every division
hypothesis, including the multiple central root. The quotient has analytic
zero-origin coefficients and retains the other roots in the factorization.
Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
example : let a : Fin 3 → ℝ → ℝ := fun i t => if i = 0 then -(t ^ 3) else 0
    ∃ b : Fin 2 → ℝ → ℝ, (∀ i, AnalyticAt ℝ (b i) 0) ∧ (∀ i, b i 0 = 0) ∧
      ∀ᶠ t in nhds (0 : ℝ), ∀ y : ℝ,
        polynomialFamily 3 a (t, y) = (y - t) * polynomialFamily 2 b (t, y) := by
  let a : Fin 3 → ℝ → ℝ := fun i t => if i = 0 then -(t ^ 3) else 0
  have ha (i : Fin 3) : AnalyticAt ℝ (a i) 0 := by
    dsimp only [a]
    split_ifs
    · exact (analyticAt_id.fun_pow 3).fun_neg
    · exact analyticAt_const
  have ha0 (i : Fin 3) : a i 0 = 0 := by simp [a]
  have hroot : ∀ᶠ t in nhds (0 : ℝ), polynomialFamily 3 a (t ^ 1, id t) = 0 :=
    Eventually.of_forall (fun t => by simp [polynomialFamily, a])
  have h := analytic_polynomial_division_by_root a ha ha0
    (by omega : 0 < (1 : ℕ)) id analyticAt_id rfl hroot
  simpa only [pow_one, id_eq] using h

end Transformer.Normalization

/- Flattened from Transformer.Normalization.RamifiedPolynomialBranches -/
/-
# Complete real root coverage after a common ramification

Removing analytic root factors one at a time gives finitely many analytic
branches covering every real root at all sufficiently small positive
parameters. The number of branches is bounded by the polynomial degree.
-/


open Filter Set

namespace Transformer.Normalization

/-- All real roots of an analytic monic polynomial family with central
polynomial `y^d` are covered by finitely many analytic branches after one
common positive integral ramification. Coverage holds at every sufficiently
small positive new parameter, and there are at most `d` branches. The
statement includes families with no real roots and repeated roots.
Auxiliary for constrained real curve selection in Appendix D.1,
`lem: loj`, of arXiv:2510.22026v2. -/
theorem analytic_ramified_polynomial_branches (d : ℕ) (a : Fin d → ℝ → ℝ)
    (ha : ∀ i, AnalyticAt ℝ (a i) 0) (ha0 : ∀ i, a i 0 = 0) :
    ∃ (q k : ℕ) (g : Fin k → ℝ → ℝ), 0 < q ∧ k ≤ d ∧
      (∀ i, AnalyticAt ℝ (g i) 0 ∧ g i 0 = 0) ∧
      ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0), ∀ y : ℝ,
        polynomialFamily d a (s ^ q, y) = 0 ↔ ∃ i, y = g i s := by
  classical
  induction d with
  | zero =>
    refine ⟨1, 0, Fin.elim0, by omega, le_rfl, fun i => Fin.elim0 i, ?_⟩
    exact Eventually.of_forall (fun s y => by simp [polynomialFamily])
  | succ n ih =>
    by_cases hroots : ∃ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
        ∃ y : ℝ, polynomialFamily (n + 1) a (t, y) = 0
    · obtain ⟨q, g, hq, hg, hg0, hgroot⟩ := analytic_ramified_polynomial_root _ a ha ha0 hroots
      obtain ⟨b, hb, hb0, hfactor⟩ :=
        analytic_polynomial_division_by_root a ha ha0 hq g hg hg0 hgroot
      obtain ⟨r, k, beta, hr, hk, hbeta, hcover⟩ := ih b hb hb0
      have hQ : 0 < r * q := Nat.mul_pos hr hq
      have hpower : AnalyticAt ℝ (fun s : ℝ => s ^ r) 0 := analyticAt_id.fun_pow r
      have hgat : AnalyticAt ℝ g ((0 : ℝ) ^ r) := by simpa [hr.ne'] using hg
      let first : ℝ → ℝ := fun s => g (s ^ r)
      have hfirst : AnalyticAt ℝ first 0 :=
        hgat.comp (f := fun s : ℝ => s ^ r) (x := 0) hpower
      have hfirst0 : first 0 = 0 := by simp [first, hr.ne', hg0]
      let branches : Fin (k + 1) → ℝ → ℝ := Fin.cons first beta
      have hbranches (i : Fin (k + 1)) : AnalyticAt ℝ (branches i) 0 ∧ branches i 0 = 0 := by
        refine Fin.cases ?_ (fun j => ?_) i
        · exact ⟨hfirst, hfirst0⟩
        · exact hbeta j
      refine ⟨r * q, k + 1, branches, hQ, by omega, hbranches, ?_⟩
      have ht : Tendsto (fun s : ℝ => s ^ r)
          (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        have ht0 : Tendsto (fun s : ℝ => s ^ r) (nhds 0) (nhds 0) := by
          simpa [hr.ne'] using hpower.continuousAt.tendsto
        exact ht0.mono_left nhdsWithin_le_nhds
      filter_upwards [hcover, ht.eventually hfactor] with s hs hfac
      intro y
      have heq : polynomialFamily (n + 1) a (s ^ (r * q), y) =
          (y - first s) * polynomialFamily n b (s ^ r, y) := by
        simpa only [← pow_mul, first] using hfac y
      rw [heq, mul_eq_zero, sub_eq_zero, hs y, Fin.exists_fin_succ]
      rfl
    · refine ⟨1, 0, Fin.elim0, by omega, by omega, fun i => Fin.elim0 i, ?_⟩
      filter_upwards [not_frequently.mp hroots] with s hs
      intro y
      constructor
      · intro hy
        exact (hs ⟨y, by simpa only [pow_one] using hy⟩).elim
      · rintro ⟨i, hi⟩
        exact Fin.elim0 i

/-- The cubic `(y² - t)(y - t)` has three real branches for small positive
parameters, with different orders at zero. Its analytic coefficients all
vanish centrally and exercise complete coverage by the arbitrary-degree
theorem. Auxiliary for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
example : let a : Fin 3 → ℝ → ℝ := fun i t => if i = 0 then t ^ 2 else -t
    ∃ (q k : ℕ) (g : Fin k → ℝ → ℝ), 0 < q ∧ k ≤ 3 ∧
      (∀ i, AnalyticAt ℝ (g i) 0 ∧ g i 0 = 0) ∧
      ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0), ∀ y : ℝ,
        polynomialFamily 3 a (s ^ q, y) = 0 ↔ ∃ i, y = g i s := by
  apply analytic_ramified_polynomial_branches
  · intro i
    split_ifs
    · exact analyticAt_id.fun_pow 2
    · exact analyticAt_id.fun_neg
  · intro i
    simp

end Transformer.Normalization

/- Flattened from Transformer.Normalization.RamifiedBranchIdentity -/
/-
# Full analytic identities from positive ramified root branches

Analytic isolated zeros upgrade a root identity holding on a positive
interval to an identity of the full germ at zero.
-/


open Filter Set

namespace Transformer.Normalization

/-- A positive-side analytic polynomial root branch satisfies the equation
on a full neighborhood of zero, including the negative side. This uses
analytic isolated zeros rather than a continuity argument. Auxiliary for
analytic fiber minima in Appendix D.1, `lem: loj`, of
arXiv:2510.22026v2. -/
theorem analytic_ramified_branch_identity {d q : ℕ} (a : Fin d → ℝ → ℝ)
    (ha : ∀ i, AnalyticAt ℝ (a i) 0) (hq : 0 < q)
    (g : ℝ → ℝ) (hg : AnalyticAt ℝ g 0) (hg0 : g 0 = 0)
    (hroot : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0),
      polynomialFamily d a (s ^ q, g s) = 0) :
    ∀ᶠ s in nhds (0 : ℝ), polynomialFamily d a (s ^ q, g s) = 0 := by
  let path : ℝ → ℝ × ℝ := fun s => (s ^ q, g s)
  have hpath : AnalyticAt ℝ path 0 := (analyticAt_id.fun_pow q).prod hg
  have hpath0 : path 0 = 0 := by simp [path, hq.ne', hg0, Prod.mk_zero_zero]
  have hPa : AnalyticAt ℝ (fun x : ℝ × ℝ => polynomialFamily d a x) 0 := by
    simpa only [zero_add] using polynomialFamily_analyticAt a ha 0
  have hPas : AnalyticAt ℝ (fun s => polynomialFamily d a (path s)) 0 :=
    (by simpa only [hpath0] using hPa : AnalyticAt ℝ
      (fun x : ℝ × ℝ => polynomialFamily d a x) (path 0)).comp
        (f := path) (x := 0) hpath
  have : NeBot (nhdsWithin (0 : ℝ) (Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
  have hpuncture : nhdsWithin (0 : ℝ) (Ioi 0) ≤ nhdsWithin (0 : ℝ) {0}ᶜ :=
    nhdsWithin_mono _ (fun t ht => by simpa only [mem_compl_iff, mem_singleton_iff] using ht.ne')
  exact hPas.frequently_zero_iff_eventually_zero.mp
    ((tendsto_id.mono_right hpuncture).frequently hroot.frequently)

/-- For `y² = t`, the ramified branch `t=s²`, `y=s` satisfies the
positive-side equation and is an analytic root on the full germ. All
identity-extension hypotheses are satisfied by nonconstant data.
Auxiliary example for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
example : let a : Fin 2 → ℝ → ℝ := fun i t => if i = 0 then -t else 0
    ∀ᶠ s in nhds (0 : ℝ), polynomialFamily 2 a (s ^ 2, s) = 0 := by
  intro a
  apply analytic_ramified_branch_identity a (q := 2) (g := fun s => s)
  · intro i
    fin_cases i
    · exact analyticAt_id.fun_neg
    · exact analyticAt_const
  · omega
  · exact analyticAt_id
  · rfl
  · exact Eventually.of_forall (fun s => by
      simp [a, polynomialFamily])

end Transformer.Normalization

/- Flattened from Transformer.Normalization.AnalyticSignStability -/
/-
# Positive-side sign stability of real analytic germs

Finite analytic order makes a scalar germ either zero, positive, or negative
on a sufficiently small positive interval. Accumulating sign constraints
therefore hold eventually on that interval.
-/


open Filter Set

namespace Transformer.Normalization

/-- The three basic sign requirements used in local semianalytic
conditions. Auxiliary for Appendix D.1, `lem: loj`, of
arXiv:2510.22026v2. -/
inductive AnalyticSignRequirement
  | zero
  | positive
  | nonnegative

/-- Actual equality, strict positivity, or nonnegativity of a real value.
Auxiliary predicate for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
def AnalyticSignRequirement.Holds (requirement : AnalyticSignRequirement) (v : ℝ) : Prop :=
  match requirement with
  | .zero => v = 0
  | .positive => 0 < v
  | .nonnegative => 0 ≤ v

/-- A real analytic germ has a constant zero, positive, or negative sign
on a sufficiently small positive interval. This includes germs of any
finite order and identically zero germs. Auxiliary for constrained curve
selection in Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem scalar_analytic_sign_trichotomy (f : ℝ → ℝ) (hf : AnalyticAt ℝ f 0) :
    (∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), f t = 0) ∨
      (∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), 0 < f t) ∨
        (∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), f t < 0) := by
  by_cases hzero : ∀ᶠ t in nhds (0 : ℝ), f t = 0
  · exact Or.inl (hzero.filter_mono nhdsWithin_le_nhds)
  obtain ⟨m, g, hg, hg0, hfactor⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hzero
  have hpositive : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), 0 < t := self_mem_nhdsWithin
  rcases lt_or_gt_of_ne hg0 with hnegative | hunit
  · right; right
    have hnear : ∀ᶠ t in nhds (0 : ℝ), g t < 0 := hg.continuousAt.eventually (Iio_mem_nhds hnegative)
    filter_upwards [hfactor.filter_mono nhdsWithin_le_nhds,
      hnear.filter_mono nhdsWithin_le_nhds, hpositive] with t ht hgt htp
    simpa only [ht, sub_zero, smul_eq_mul] using mul_neg_of_pos_of_neg (pow_pos htp m) hgt
  · right; left
    have hnear : ∀ᶠ t in nhds (0 : ℝ), 0 < g t := hg.continuousAt.eventually (Ioi_mem_nhds hunit)
    filter_upwards [hfactor.filter_mono nhdsWithin_le_nhds,
      hnear.filter_mono nhdsWithin_le_nhds, hpositive] with t ht hgt htp
    simpa only [ht, sub_zero, smul_eq_mul] using mul_pos (pow_pos htp m) hgt

/-- An analytic equality or sign constraint holding frequently from the
positive side holds on an entire sufficiently small positive interval.
Auxiliary for constrained real curve lifting in Appendix D.1, `lem: loj`,
of arXiv:2510.22026v2. -/
theorem analytic_sign_requirement_of_frequent (f : ℝ → ℝ) (hf : AnalyticAt ℝ f 0)
    (requirement : AnalyticSignRequirement)
    (h : ∃ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), requirement.Holds (f t)) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), requirement.Holds (f t) := by
  have hsign := scalar_analytic_sign_trichotomy f hf
  cases requirement with
  | zero =>
    rcases hsign with hz | hp | hn
    · exact hz
    · obtain ⟨t, ht, htp⟩ := (h.and_eventually hp).exists
      exact (htp.ne' ht).elim
    · obtain ⟨t, ht, htn⟩ := (h.and_eventually hn).exists
      exact (htn.ne ht).elim
  | positive =>
    rcases hsign with hz | hp | hn
    · obtain ⟨t, ht, htz⟩ := (h.and_eventually hz).exists
      exact (ht.ne' htz).elim
    · exact hp
    · obtain ⟨t, ht, htn⟩ := (h.and_eventually hn).exists
      exact (not_lt_of_gt htn ht).elim
  | nonnegative =>
    rcases hsign with hz | hp | hn
    · exact hz.mono (fun t ht => by change 0 ≤ f t; rw [ht])
    · exact hp.mono (fun t ht => ht.le)
    · obtain ⟨t, ht, htn⟩ := (h.and_eventually hn).exists
      exact (not_lt_of_ge ht htn).elim

/-- The odd-order germ `t³` satisfies a positive accumulating sign
requirement and is eventually positive on the positive side. Both sign
stability hypotheses are simultaneously exercised. Auxiliary example
for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
example : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
    AnalyticSignRequirement.positive.Holds (t ^ 3) := by
  have : NeBot (nhdsWithin (0 : ℝ) (Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
  apply analytic_sign_requirement_of_frequent (fun t : ℝ => t ^ 3)
    (analyticAt_id.fun_pow 3) .positive
  have hpositive : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), 0 < t := self_mem_nhdsWithin
  exact hpositive.frequently.mono (fun t ht => pow_pos ht 3)

end Transformer.Normalization

/- Flattened from Transformer.Normalization.ConstrainedRootLifting -/
/-
# Ramified root branches retain finite analytic sign conditions

Complete finite branch coverage and one-variable sign stability select a
branch satisfying all accumulating analytic equality and inequality
conditions on a positive interval.
-/


open Filter Set

namespace Transformer.Normalization

/-- A ramified analytic root branch can be selected subject to any finite
family of analytic zero, positive, and nonnegative sign requirements which
hold along accumulating positive-parameter roots. The root identity holds
on a full neighborhood, and every sign requirement holds on a sufficiently
small positive interval. Auxiliary constrained lifting step in Appendix
D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem analytic_root_with_sign_constraints {d l : ℕ} (a : Fin d → ℝ → ℝ)
    (ha : ∀ i, AnalyticAt ℝ (a i) 0) (ha0 : ∀ i, a i 0 = 0)
    (F : Fin l → ℝ × ℝ → ℝ) (hF : ∀ i, AnalyticAt ℝ (F i) 0)
    (requirement : Fin l → AnalyticSignRequirement)
    (hroots : ∃ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), ∃ y : ℝ,
      polynomialFamily d a (t, y) = 0 ∧ ∀ i, (requirement i).Holds (F i (t, y))) :
    ∃ (q : ℕ) (g : ℝ → ℝ), 0 < q ∧ AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧
      (∀ᶠ s in nhds (0 : ℝ), polynomialFamily d a (s ^ q, g s) = 0) ∧
      ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0), ∀ i,
        (requirement i).Holds (F i (s ^ q, g s)) := by
  obtain ⟨q, k, branches, hq, _, hbranches, hcover⟩ :=
    analytic_ramified_polynomial_branches d a ha ha0
  have hramified : ∃ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0), ∃ y : ℝ,
      polynomialFamily d a (s ^ q, y) = 0 ∧ ∀ i,
        (requirement i).Holds (F i (s ^ q, y)) :=
    (frequently_positive_power_iff q hq (fun t => ∃ y : ℝ,
      polynomialFamily d a (t, y) = 0 ∧ ∀ i, (requirement i).Holds (F i (t, y)))).mpr hroots
  have hfrequent : ∃ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0), ∃ j : Fin k,
      ∀ i, (requirement i).Holds (F i (s ^ q, branches j s)) := by
    apply (hramified.and_eventually hcover).mono
    rintro s ⟨⟨y, hy, hconditions⟩, hs⟩
    obtain ⟨j, hj⟩ := (hs y).mp hy
    refine ⟨j, ?_⟩
    simpa only [← hj] using hconditions
  obtain ⟨j, hj⟩ := frequently_exists.mp hfrequent
  have hg : AnalyticAt ℝ (branches j) 0 := (hbranches j).1
  have hg0 : branches j 0 = 0 := (hbranches j).2
  let path : ℝ → ℝ × ℝ := fun s => (s ^ q, branches j s)
  have hpath : AnalyticAt ℝ path 0 := (analyticAt_id.fun_pow q).prod hg
  have hpath0 : path 0 = 0 := by simp [path, hq.ne', hg0, Prod.mk_zero_zero]
  have hconstraints (i : Fin l) : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0),
      (requirement i).Holds (F i (s ^ q, branches j s)) := by
    have hFi : AnalyticAt ℝ (F i) (path 0) := by simpa only [hpath0] using hF i
    exact analytic_sign_requirement_of_frequent (fun s => F i (path s))
      (hFi.comp (f := path) (x := 0) hpath) (requirement i) (hj.mono (fun s hs => hs i))
  have hrootPositive : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0),
      polynomialFamily d a (s ^ q, branches j s) = 0 :=
    hcover.mono (fun s hs => (hs _).mpr ⟨j, rfl⟩)
  exact ⟨q, branches j, hq, hg, hg0,
    analytic_ramified_branch_identity a ha hq (branches j) hg hg0 hrootPositive,
    eventually_all.mpr hconstraints⟩

/-- The square-root family `y² = t` satisfies equality of the equation,
strict positivity of `y`, and nonnegativity of `t` simultaneously at every
positive parameter. The selected branch retains all three distinct kinds
of sign requirement. Auxiliary for Appendix D.1, `lem: loj`, of
arXiv:2510.22026v2. -/
example : let a : Fin 2 → ℝ → ℝ := fun i t => if i = 0 then -t else 0
    let F : Fin 3 → ℝ × ℝ → ℝ := fun i x => if i = 0 then x.2 ^ 2 - x.1 else
      if i = 1 then x.2 else x.1
    let requirement : Fin 3 → AnalyticSignRequirement := fun i =>
      if i = 0 then .zero else if i = 1 then .positive else .nonnegative
    ∃ (q : ℕ) (g : ℝ → ℝ), 0 < q ∧ AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧
      (∀ᶠ s in nhds (0 : ℝ), polynomialFamily 2 a (s ^ q, g s) = 0) ∧
      ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0), ∀ i,
        (requirement i).Holds (F i (s ^ q, g s)) := by
  intro a F requirement
  apply analytic_root_with_sign_constraints (a := a) (F := F) (requirement := requirement)
  · intro i
    fin_cases i
    · exact analyticAt_id.fun_neg
    · exact analyticAt_const
  · intro i
    simp [a]
  · intro i
    fin_cases i
    · exact (analyticAt_snd.fun_pow 2).fun_sub analyticAt_fst
    · exact analyticAt_snd
    · exact analyticAt_fst
  · have : NeBot (nhdsWithin (0 : ℝ) (Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
    have hpositive : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), 0 < t := self_mem_nhdsWithin
    apply hpositive.frequently.mono
    intro t ht
    refine ⟨Real.sqrt t, ?_, ?_⟩
    · simpa [a, polynomialFamily, sub_eq_add_neg] using sub_eq_zero.mpr (Real.sq_sqrt ht.le)
    · intro i
      fin_cases i
      · simpa [F, requirement, AnalyticSignRequirement.Holds] using
          sub_eq_zero.mpr (Real.sq_sqrt ht.le)
      · exact Real.sqrt_pos.mpr ht
      · exact ht.le

end Transformer.Normalization

/- Flattened from Transformer.Normalization.AnalyticEquationCurveLifting -/
/-
# Lifting analytic parameter curves through prepared zero sets

Real preparation and complete constrained polynomial branch lifting apply
to arbitrary analytic equations regular in the distinguished variable.
An analytic curve in the base parameters lifts after ramification while
retaining any finite family of accumulating analytic sign conditions.
-/


open Filter Set

namespace Transformer.Normalization

open AnalyticPreparation

/-- An analytic parameter curve through the base origin lifts through an
analytic equation of finite distinguished-variable order, after positive
integral ramification. Every finite analytic equality or sign condition
holding along accumulating positive-side roots is retained. The lifted
equation holds on a full neighborhood. This proves the singular lifting
step in arbitrary parameter dimension for the curve-selection route in
Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. Selection of a base curve
in a projected set is a separate geometric step. -/
theorem analytic_equation_curve_lifting {n d l : ℕ}
    (F : Ambient n → ℝ) (hF : AnalyticAt ℝ F 0) (horder : ExactOrderInLastVariable F d)
    (gamma : ℝ → Base n) (hgamma : AnalyticAt ℝ gamma 0) (hgamma0 : gamma 0 = 0)
    (C : Fin l → Ambient n → ℝ) (hC : ∀ i, AnalyticAt ℝ (C i) 0)
    (requirement : Fin l → AnalyticSignRequirement)
    (hacc : ∃ᶠ x in nhds (0 : ℝ × ℝ), 0 < x.1 ∧ F (gamma x.1, x.2) = 0 ∧
      ∀ i, (requirement i).Holds (C i (gamma x.1, x.2))) :
    ∃ (q : ℕ) (g : ℝ → ℝ), 0 < q ∧ AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧
      (∀ᶠ s in nhds (0 : ℝ), F (gamma (s ^ q), g s) = 0) ∧
      ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0), ∀ i,
        (requirement i).Holds (C i (gamma (s ^ q), g s)) := by
  obtain ⟨A, U, hprep⟩ := exists_isWeierstrassPreparation hF horder
  let a : Fin d → ℝ → ℝ := fun i t => A i (gamma t)
  have ha (i : Fin d) : AnalyticAt ℝ (a i) 0 :=
    (by simpa only [hgamma0] using hprep.1 i : AnalyticAt ℝ (A i) (gamma 0)).comp
      (f := gamma) (x := 0) hgamma
  have ha0 (i : Fin d) : a i 0 = 0 := by simpa only [a, hgamma0] using hprep.2.1 i
  let liftPath : ℝ × ℝ → Ambient n := fun x => (gamma x.1, x.2)
  have hlift : AnalyticAt ℝ liftPath 0 :=
    (hgamma.comp (f := fun x : ℝ × ℝ => x.1) (x := 0) analyticAt_fst).prod analyticAt_snd
  have hlift0 : liftPath 0 = 0 := by simp [liftPath, hgamma0, Prod.mk_zero_zero]
  have hliftT : Tendsto liftPath (nhds 0) (nhds 0) := by
    simpa only [hlift0] using hlift.continuousAt.tendsto
  let constraints : Fin l → ℝ × ℝ → ℝ := fun i x => C i (liftPath x)
  have hc (i : Fin l) : AnalyticAt ℝ (constraints i) 0 :=
    (by simpa only [hlift0] using hC i : AnalyticAt ℝ (C i) (liftPath 0)).comp
      (f := liftPath) (x := 0) hlift
  have hidentity : ∀ᶠ x in nhds (0 : ℝ × ℝ),
      F (gamma x.1, x.2) = U (liftPath x) * polynomialFamily d a x :=
    hliftT.eventually hprep.2.2.2.2
  have hunit : ∀ᶠ x in nhds (0 : ℝ × ℝ), U (liftPath x) ≠ 0 :=
    hliftT.eventually (hprep.2.2.1.continuousAt.eventually_ne hprep.2.2.2.1)
  have hroots : ∃ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), ∃ y : ℝ,
      polynomialFamily d a (t, y) = 0 ∧ ∀ i,
        (requirement i).Holds (constraints i (t, y)) := by
    by_contra h
    have hno : ∀ᶠ t in nhds (0 : ℝ), 0 < t → ¬ ∃ y : ℝ,
        polynomialFamily d a (t, y) = 0 ∧ ∀ i,
          (requirement i).Holds (constraints i (t, y)) :=
      eventually_nhdsWithin_iff.mp (not_frequently.mp h)
    have hfst : Tendsto (fun x : ℝ × ℝ => x.1) (nhds 0) (nhds 0) :=
      continuous_fst.tendsto 0
    obtain ⟨x, hx⟩ := (hacc.and_eventually
      (hidentity.and (hunit.and (hfst.eventually hno)))).exists
    have hroot : polynomialFamily d a x = 0 :=
      (mul_eq_zero.mp (hx.2.1.symm.trans hx.1.2.1)).resolve_left hx.2.2.1
    exact hx.2.2.2 hx.1.1 ⟨x.2, hroot, hx.1.2.2⟩
  obtain ⟨q, g, hq, hg, hg0, hroot, hconditions⟩ :=
    analytic_root_with_sign_constraints a ha ha0 constraints hc requirement hroots
  refine ⟨q, g, hq, hg, hg0, ?_, hconditions⟩
  have hpath : Tendsto (fun s : ℝ => (s ^ q, g s)) (nhds 0) (nhds (0 : ℝ × ℝ)) := by
    have haPath : AnalyticAt ℝ (fun s : ℝ => (s ^ q, g s)) 0 :=
      (analyticAt_id.fun_pow q).prod hg
    simpa [hq.ne', hg0, Prod.mk_zero_zero] using haPath.continuousAt.tendsto
  filter_upwards [hroot, hpath.eventually hidentity] with s hs hi
  rw [hi, hs, mul_zero]

/-- The cusp equation `y³ = z₀²` over the analytic base curve `z₀(t)=t`
has positive roots accumulating at the origin via `(t,y)=(s³,s²)`. This
jointly satisfies preparation, base-curve, root-accumulation, and positive
sign hypotheses in a genuine singular example. Auxiliary for Appendix
D.1, `lem: loj`, of arXiv:2510.22026v2. -/
example : ∃ (q : ℕ) (g : ℝ → ℝ), 0 < q ∧ AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧
    (∀ᶠ s in nhds (0 : ℝ), (g s) ^ 3 - (s ^ q) ^ 2 = 0) ∧
      ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0), 0 < g s := by
  let F : Ambient 1 → ℝ := fun x => x.2 ^ 3 - (x.1 0) ^ 2
  let L : Ambient 1 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 1)).comp (ContinuousLinearMap.fst ℝ (Base 1) ℝ)
  have hF : AnalyticAt ℝ F 0 := (analyticAt_snd.fun_pow 3).fun_sub ((L.analyticAt 0).fun_pow 2)
  have horder : ExactOrderInLastVariable F 3 := by
    have hslice : lastSlice F = fun t : ℝ => t ^ 3 := by funext t; simp [lastSlice, F]
    rw [ExactOrderInLastVariable, hslice]
    have hord : analyticOrderAt (fun t : ℝ => t ^ 3) 0 = 3 := by
      simpa [Pi.pow_def] using analyticOrderAt_pow (analyticAt_id (𝕜 := ℝ) (z := (0 : ℝ))) 3
    exact (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (analyticAt_id.fun_pow 3)).mp hord
  let gamma : ℝ → Base 1 := fun t _ => t
  have hgamma : AnalyticAt ℝ gamma 0 := AnalyticAt.pi (fun _ => analyticAt_id)
  have hacc : ∃ᶠ x in nhds (0 : ℝ × ℝ), 0 < x.1 ∧ F (gamma x.1, x.2) = 0 ∧
      ∀ i : Fin 1, AnalyticSignRequirement.positive.Holds x.2 := by
    have : NeBot (nhdsWithin (0 : ℝ) (Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
    let path : ℝ → ℝ × ℝ := fun t => (t ^ 3, t ^ 2)
    have ht : Tendsto path (nhdsWithin 0 (Ioi 0)) (nhds (0 : ℝ × ℝ)) := by
      have hcPath : ContinuousAt path 0 := by fun_prop
      simpa [path, Prod.mk_zero_zero] using hcPath.tendsto.mono_left nhdsWithin_le_nhds
    have hpositive : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), 0 < t := self_mem_nhdsWithin
    apply ht.frequently
    apply hpositive.frequently.mono
    intro t ht
    refine ⟨pow_pos ht 3, ?_, fun i => sq_pos_of_pos ht⟩
    change (t ^ 2) ^ 3 - (t ^ 3) ^ 2 = 0
    ring
  obtain ⟨q, g, hq, hg, hg0, hroot, hsign⟩ := analytic_equation_curve_lifting F hF horder
    gamma hgamma rfl (fun _ x => x.2) (fun _ => analyticAt_snd) (fun _ => .positive) hacc
  refine ⟨q, g, hq, hg, hg0, hroot, ?_⟩
  exact hsign.mono (fun t ht => ht 0)

end Transformer.Normalization

/- Flattened from Transformer.Normalization.ZeroAxisProjection -/
/-
# Isolating the central distinguished-variable zero

Preparation with a nonvanishing unit makes the zero at the central
distinguished-variable axis isolated. Accumulating nonzero points of a
prepared zero set must therefore have nonzero base parameters.
-/


open Filter

namespace Transformer.Normalization

open AnalyticPreparation

/-- The central distinguished-variable axis has no nearby nonzero zero
of a real analytic germ of finite distinguished order. The proof cancels
the actual preparation unit and uses its zero-origin coefficients.
Auxiliary for curve selection in Appendix D.1, `lem: loj`, of
arXiv:2510.22026v2. -/
theorem analytic_zero_axis_isolated {n d : ℕ} (F : Ambient n → ℝ)
    (hF : AnalyticAt ℝ F 0) (horder : ExactOrderInLastVariable F d) :
    ∀ᶠ x in nhds (0 : Ambient n), x.1 = 0 → F x = 0 → x = 0 := by
  obtain ⟨A, U, hprep⟩ := exists_isWeierstrassPreparation hF horder
  have hunit : ∀ᶠ x in nhds (0 : Ambient n), U x ≠ 0 :=
    hprep.2.2.1.continuousAt.eventually_ne hprep.2.2.2.1
  filter_upwards [hprep.2.2.2.2, hunit] with x hx hU
  intro hbase hzero
  have hpoly : preparedPolynomial d A x = 0 :=
    (mul_eq_zero.mp (hx.symm.trans hzero)).resolve_left hU
  have hpow : x.2 ^ d = 0 := by
    simpa [preparedPolynomial, hbase, hprep.2.1] using hpoly
  have hx2 : x.2 = 0 := by
    by_contra h
    exact pow_ne_zero _ h hpow
  exact Prod.ext hbase hx2

/-- The one-dimensional parameter space with a distinguished variable
is continuously linearly equivalent to the real plane. The inverse
puts the scalar parameter into the unique base coordinate. Auxiliary
for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
noncomputable def oneParameterCoordinates : Ambient 1 ≃L[ℝ] ℝ × ℝ :=
  (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)

/-- The inverse plane coordinates are the actual constant one-coordinate
base function and the distinguished variable. Auxiliary for Appendix
D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem oneParameterCoordinates_symm_apply (x : ℝ × ℝ) :
    oneParameterCoordinates.symm x = ((fun _ => x.1), x.2) := rfl

/-- The cusp `y³ = z₀²` satisfies the analytic and exact-order hypotheses
jointly. Its only sufficiently small zero on the central base axis is the
origin, despite the multiple distinguished-variable zero. Auxiliary for
Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
example : ∀ᶠ x in nhds (0 : Ambient 1), x.1 = 0 →
    x.2 ^ 3 - (x.1 0) ^ 2 = 0 → x = 0 := by
  let F : Ambient 1 → ℝ := fun x => x.2 ^ 3 - (x.1 0) ^ 2
  let L : Ambient 1 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 1)).comp (ContinuousLinearMap.fst ℝ (Base 1) ℝ)
  have hF : AnalyticAt ℝ F 0 := (analyticAt_snd.fun_pow 3).fun_sub ((L.analyticAt 0).fun_pow 2)
  have horder : ExactOrderInLastVariable F 3 := by
    have hslice : lastSlice F = fun t : ℝ => t ^ 3 := by funext t; simp [lastSlice, F]
    rw [ExactOrderInLastVariable, hslice]
    have hord : analyticOrderAt (fun t : ℝ => t ^ 3) 0 = 3 := by
      simpa [Pi.pow_def] using analyticOrderAt_pow (analyticAt_id (𝕜 := ℝ) (z := (0 : ℝ))) 3
    exact (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (analyticAt_id.fun_pow 3)).mp hord
  exact analytic_zero_axis_isolated F hF horder

end Transformer.Normalization

/- Flattened from Transformer.Normalization.PlaneCurveOrientation -/
/-
# Orienting accumulation in a prepared plane zero set

The isolated central-axis zero forces nonzero projected parameters. One of
the two parameter signs accumulates, so reflection gives positive-side
accumulation suitable for constrained analytic root lifting.
-/


open Filter Set

namespace Transformer.Normalization

open AnalyticPreparation

/-- Nonzero points accumulating at a prepared plane zero set's origin
accumulate from at least one of the two oriented base-parameter sides.
Every finite analytic sign requirement is preserved by the orientation.
Auxiliary for real plane curve selection in Appendix D.1, `lem: loj`,
of arXiv:2510.22026v2. -/
theorem prepared_plane_positive_accumulation {d l : ℕ} (F : Ambient 1 → ℝ)
    (hF : AnalyticAt ℝ F 0) (horder : ExactOrderInLastVariable F d)
    (C : Fin l → Ambient 1 → ℝ) (requirement : Fin l → AnalyticSignRequirement)
    (hacc : (0 : Ambient 1) ∈ closure {x | F x = 0 ∧ x ≠ 0 ∧
      ∀ i, (requirement i).Holds (C i x)}) :
    ∃ sign : ℝ, (sign = 1 ∨ sign = -1) ∧
      ∃ᶠ x in nhds (0 : ℝ × ℝ), 0 < x.1 ∧
        F ((fun _ => sign * x.1), x.2) = 0 ∧
          ∀ i, (requirement i).Holds (C i ((fun _ => sign * x.1), x.2)) := by
  let E := oneParameterCoordinates
  have hE : Tendsto E (nhds 0) (nhds 0) := by
    simpa only [map_zero] using E.continuous.tendsto (0 : Ambient 1)
  have hinv : Tendsto E.symm (nhds 0) (nhds 0) := by
    simpa only [map_zero] using E.symm.continuous.tendsto (0 : ℝ × ℝ)
  have hsource : ∃ᶠ x in nhds (0 : ℝ × ℝ), F (E.symm x) = 0 ∧ E.symm x ≠ 0 ∧
      ∀ i, (requirement i).Holds (C i (E.symm x)) := by
    apply hE.frequently
    apply (mem_closure_iff_frequently.mp hacc).mono
    intro x hx
    change F x = 0 ∧ x ≠ 0 ∧ ∀ i, (requirement i).Holds (C i x) at hx
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hx
  have haxis := hinv.eventually (analytic_zero_axis_isolated F hF horder)
  have hnonzero : ∃ᶠ x in nhds (0 : ℝ × ℝ), x.1 ≠ 0 ∧ F (E.symm x) = 0 ∧
      ∀ i, (requirement i).Holds (C i (E.symm x)) := by
    apply (hsource.and_eventually haxis).mono
    intro x hx
    refine ⟨?_, hx.1.1, hx.1.2.2⟩
    intro hx0
    have hbase : (E.symm x).1 = 0 := by
      rw [oneParameterCoordinates_symm_apply]
      ext i
      exact hx0
    exact hx.1.2.1 (hx.2 hbase hx.1.1)
  have hsplit : (∃ᶠ x in nhds (0 : ℝ × ℝ), 0 < x.1 ∧ F (E.symm x) = 0 ∧
      ∀ i, (requirement i).Holds (C i (E.symm x))) ∨
      (∃ᶠ x in nhds (0 : ℝ × ℝ), x.1 < 0 ∧ F (E.symm x) = 0 ∧
        ∀ i, (requirement i).Holds (C i (E.symm x))) := by
    apply frequently_or_distrib.mp
    apply hnonzero.mono
    intro x hx
    rcases lt_or_gt_of_ne hx.1 with hn | hp
    · exact Or.inr ⟨hn, hx.2⟩
    · exact Or.inl ⟨hp, hx.2⟩
  rcases hsplit with hp | hn
  · refine ⟨1, Or.inl rfl, ?_⟩
    simpa only [one_mul, E, oneParameterCoordinates_symm_apply] using hp
  · refine ⟨-1, Or.inr rfl, ?_⟩
    let flip : ℝ × ℝ → ℝ × ℝ := fun x => (-x.1, x.2)
    have hflip : Tendsto flip (nhds 0) (nhds 0) := by
      have hc : ContinuousAt flip 0 := by fun_prop
      simpa [flip, Prod.mk_zero_zero] using hc.tendsto
    apply hflip.frequently
    apply hn.mono
    intro x hx
    simpa only [flip, neg_one_mul, neg_neg, E, oneParameterCoordinates_symm_apply] using
      (show 0 < -x.1 ∧ F (E.symm x) = 0 ∧
        ∀ i, (requirement i).Holds (C i (E.symm x)) from ⟨neg_pos.mpr hx.1, hx.2⟩)

end Transformer.Normalization

/- Flattened from Transformer.Normalization.PlaneCurveSelection -/
/-
# Analytic curve selection in prepared real plane zero sets

A prepared analytic zero set in the plane admits curve selection under
arbitrary finite analytic sign constraints. Axis isolation, orientation,
and constrained ramified branch lifting provide all geometric steps.
-/


open Filter Set

namespace Transformer.Normalization

open AnalyticPreparation

/-- Nonzero zeros of a real plane analytic equation satisfying finite sign
requirements. Auxiliary set for Appendix D.1, `lem: loj`, of
arXiv:2510.22026v2. -/
def preparedPlaneSignSet {l : ℕ} (F : Ambient 1 → ℝ)
    (C : Fin l → Ambient 1 → ℝ) (requirement : Fin l → AnalyticSignRequirement) :
    Set (Ambient 1) :=
  {x | F x = 0 ∧ x ≠ 0 ∧ ∀ i, (requirement i).Holds (C i x)}

/-- Every accumulation point at the origin of a prepared real plane zero
set with finite analytic sign requirements is reached by a nonconstant
real analytic curve staying in that set for positive parameters.
The distinguished-variable order is arbitrary and roots may be multiple.
This is genuine curve selection, with the base-curve orientation derived
from accumulation rather than assumed. Auxiliary geometric input for
Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. The quantified minimum
sets in the general higher-dimensional theorem require a further
projection argument. -/
theorem prepared_plane_curve_selection {d l : ℕ} (F : Ambient 1 → ℝ)
    (hF : AnalyticAt ℝ F 0) (horder : ExactOrderInLastVariable F d)
    (C : Fin l → Ambient 1 → ℝ) (hC : ∀ i, AnalyticAt ℝ (C i) 0)
    (requirement : Fin l → AnalyticSignRequirement)
    (hacc : (0 : Ambient 1) ∈ closure (preparedPlaneSignSet F C requirement)) :
    ∃ (curve : ℝ → Ambient 1) (epsilon : ℝ), 0 < epsilon ∧
      AnalyticAt ℝ curve 0 ∧ curve 0 = 0 ∧
        ∀ t ∈ Ioo 0 epsilon, curve t ∈ preparedPlaneSignSet F C requirement := by
  obtain ⟨sign, hsign, hside⟩ := prepared_plane_positive_accumulation F hF horder C requirement hacc
  have hsign0 : sign ≠ 0 := by
    rcases hsign with h | h <;> rw [h] <;> norm_num
  let gamma : ℝ → Base 1 := fun t _ => sign * t
  have hgamma : AnalyticAt ℝ gamma 0 :=
    AnalyticAt.pi (fun _ => analyticAt_const.fun_mul analyticAt_id)
  have hgamma0 : gamma 0 = 0 := by ext i; simp [gamma]
  obtain ⟨q, g, hq, hg, hg0, hroot, hconditions⟩ :=
    analytic_equation_curve_lifting F hF horder gamma hgamma hgamma0 C hC requirement hside
  let curve : ℝ → Ambient 1 := fun t => (gamma (t ^ q), g t)
  have hgammap : AnalyticAt ℝ gamma ((0 : ℝ) ^ q) := by simpa [hq.ne'] using hgamma
  have hcurve : AnalyticAt ℝ curve 0 :=
    (hgammap.comp (f := fun t : ℝ => t ^ q) (x := 0) (analyticAt_id.fun_pow q)).prod hg
  have hcurve0 : curve 0 = 0 := by simp [curve, hq.ne', hgamma0, hg0, Prod.mk_zero_zero]
  have hpositive : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), 0 < t := self_mem_nhdsWithin
  have hpoints : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
      curve t ∈ preparedPlaneSignSet F C requirement := by
    filter_upwards [hroot.filter_mono nhdsWithin_le_nhds, hconditions, hpositive] with t ht hc htp
    refine ⟨ht, ?_, hc⟩
    intro heq
    have hz : sign * t ^ q = 0 := by
      simpa only [curve, gamma, Prod.fst_zero, Pi.zero_apply] using
        congrArg (fun x : Ambient 1 => x.1 0) heq
    exact mul_ne_zero hsign0 (pow_ne_zero _ htp.ne') hz
  obtain ⟨epsilon, he, hball⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hpoints)
  refine ⟨curve, epsilon, he, hcurve, hcurve0, ?_⟩
  intro t ht
  apply hball
  · simpa only [Real.dist_eq, sub_zero, abs_of_pos ht.1] using ht.2
  · exact ht.1

end Transformer.Normalization

/- Flattened from Transformer.Normalization.PlaneCurveExamples -/
/-
# A singular example of prepared plane curve selection

The cusp with a positive distinguished variable satisfies jointly the
analytic preparation, accumulation, orientation, and curve-selection
hypotheses. Its multiple root is not replaced by a simplicity assumption.
-/


open Filter Set

namespace Transformer.Normalization

open AnalyticPreparation

/-- The positive cusp `y³ = z₀²` has a prepared plane analytic curve
through its accumulation point. The concrete accumulating arc `(s³,s²)`
also exercises the orientation lemma's hypotheses directly. Auxiliary
for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
example : let F : Ambient 1 → ℝ := fun x => x.2 ^ 3 - (x.1 0) ^ 2
    let C : Fin 1 → Ambient 1 → ℝ := fun _ x => x.2
    let requirement : Fin 1 → AnalyticSignRequirement := fun _ => .positive
    (∃ sign : ℝ, (sign = 1 ∨ sign = -1) ∧
      ∃ᶠ x in nhds (0 : ℝ × ℝ), 0 < x.1 ∧
        F ((fun _ => sign * x.1), x.2) = 0 ∧
          ∀ i, (requirement i).Holds (C i ((fun _ => sign * x.1), x.2))) ∧
    ∃ (curve : ℝ → Ambient 1) (epsilon : ℝ), 0 < epsilon ∧
      AnalyticAt ℝ curve 0 ∧ curve 0 = 0 ∧
        ∀ t ∈ Ioo 0 epsilon, curve t ∈ preparedPlaneSignSet F C requirement := by
  intro F C requirement
  let L : Ambient 1 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 1)).comp (ContinuousLinearMap.fst ℝ (Base 1) ℝ)
  have hF : AnalyticAt ℝ F 0 := (analyticAt_snd.fun_pow 3).fun_sub ((L.analyticAt 0).fun_pow 2)
  have horder : ExactOrderInLastVariable F 3 := by
    have hslice : lastSlice F = fun t : ℝ => t ^ 3 := by funext t; simp [lastSlice, F]
    rw [ExactOrderInLastVariable, hslice]
    have hord : analyticOrderAt (fun t : ℝ => t ^ 3) 0 = 3 := by
      simpa [Pi.pow_def] using analyticOrderAt_pow (analyticAt_id (𝕜 := ℝ) (z := (0 : ℝ))) 3
    exact (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (analyticAt_id.fun_pow 3)).mp hord
  have hacc : (0 : Ambient 1) ∈ closure (preparedPlaneSignSet F C requirement) := by
    have : NeBot (nhdsWithin (0 : ℝ) (Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
    let path : ℝ → Ambient 1 := fun t => ((fun _ => t ^ 3), t ^ 2)
    have haPath : AnalyticAt ℝ path 0 :=
      (AnalyticAt.pi (fun _ => analyticAt_id.fun_pow 3)).prod (analyticAt_id.fun_pow 2)
    have hpath0 : path 0 = 0 := by
      apply Prod.ext
      · funext i
        simp [path]
      · simp [path]
    have ht : Tendsto path (nhdsWithin 0 (Ioi 0)) (nhds (0 : Ambient 1)) := by
      simpa only [hpath0] using haPath.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hpositive : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), 0 < t := self_mem_nhdsWithin
    apply mem_closure_iff_frequently.mpr
    apply ht.frequently
    apply hpositive.frequently.mono
    intro t htp
    refine ⟨?_, ?_, fun i => sq_pos_of_pos htp⟩
    · change (t ^ 2) ^ 3 - (t ^ 3) ^ 2 = 0
      ring
    · intro heq
      have hz : t ^ 2 = 0 := congrArg Prod.snd heq
      exact (sq_pos_of_pos htp).ne' hz
  exact ⟨prepared_plane_positive_accumulation F hF horder C requirement hacc,
    prepared_plane_curve_selection F hF horder C (fun _ => analyticAt_snd) requirement hacc⟩

end Transformer.Normalization

/- Flattened from Transformer.Basic -/
/-
# Basic definitions shared across the formalization

We work over `ℝ^d` realized as `EuclideanSpace ℝ (Fin d)`.  The unit sphere
`S(d) = 𝕊^{d-1} ⊂ ℝ^d` is the codomain on which Transformer particles live.

We also collect the projection operator `Proj x : ℝ^d → T_x S(d)` and the
linear-algebraic notation used throughout the survey:
* `Q, K, V` parameter matrices,
* `β > 0` inverse temperature,
* `[n] = {1,…,n}` indexed via `Fin n`.

Everything in this file is auxiliary: the actual paper-by-paper formalization
lives in the other files.
-/


open scoped BigOperators

namespace Transformer

/-- The ambient Euclidean space `ℝ^d`. -/
abbrev EucSpace (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The unit sphere `𝕊^{d-1} ⊂ ℝ^d`. -/
abbrev Sphere (d : ℕ) : Set (EucSpace d) := Metric.sphere (0 : EucSpace d) 1

/-- The sphere as a subtype, useful when we want a bundled object. -/
abbrev SSphere (d : ℕ) : Type := Metric.sphere (0 : EucSpace d) 1

/-- The orthogonal projection `Proj_x y = y - ⟨x,y⟩ x` of a vector `y ∈ ℝ^d`
onto the tangent space `T_x 𝕊^{d-1}`.  Defined in display below
`eq: transformerSd.QKV` in §2 of the paper:

  `Proj_x y = y - ⟨x, y⟩ x`. -/
noncomputable def proj (d : ℕ) (x y : EucSpace d) : EucSpace d :=
  y - (inner (𝕜 := ℝ) x y) • x


/-- `Proj_x y` is orthogonal to `x` whenever `x` is a unit vector: the
projection really does land in the tangent space `T_x 𝕊^{d-1}`. -/
theorem inner_proj_eq_zero {d : ℕ} {x : EucSpace d} (hx : ‖x‖ = 1) (y : EucSpace d) :
    inner (𝕜 := ℝ) x (proj d x y) = 0 := by
  rw [proj, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_mul_norm, hx]
  ring

/-- The hypothesis is satisfiable: the first standard basis vector of `ℝ^1`
has norm `1`. -/
example : ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ = 1 := by
  simp [PiLp.norm_single]

/-- **The projection kills the radial direction:** `Proj_x (c x) = 0` for a
unit vector `x`.  This is what makes a configuration whose attention average
is parallel to the particle itself a stationary point of the dynamics. -/
theorem proj_smul_self {d : ℕ} {x : EucSpace d} (hx : ‖x‖ = 1) (c : ℝ) :
    proj d x (c • x) = 0 := by
  rw [proj, real_inner_smul_right, real_inner_self_eq_norm_mul_norm, hx,
    mul_one, mul_one, sub_self]

/-- The hypothesis is satisfiable: the first standard basis vector of `ℝ^1`
has norm `1`. -/
example : ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ = 1 := by
  simp [PiLp.norm_single]

/-- **The projection is a contraction:** `‖Proj_x y‖ ≤ ‖y‖` for a unit vector
`x`, since `‖Proj_x y‖² = ‖y‖² - ⟨x, y⟩²`.  This is what gives the `β = 0`
drift of §4 its Lipschitz constant. -/
theorem norm_proj_le {d : ℕ} {x : EucSpace d} (hx : ‖x‖ = 1) (y : EucSpace d) :
    ‖proj d x y‖ ≤ ‖y‖ := by
  have hsq : ‖proj d x y‖ ^ 2 = ‖y‖ ^ 2 - (inner (𝕜 := ℝ) x y) ^ 2 := by
    rw [proj, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      real_inner_comm y x, hx]
    simp
    ring
  nlinarith [norm_nonneg (proj d x y), norm_nonneg y,
    sq_nonneg (inner (𝕜 := ℝ) x y), hsq]

/-- The hypothesis is satisfiable: the first standard basis vector of `ℝ^1`
has norm `1`. -/
example : ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ = 1 := by
  simp [PiLp.norm_single]

/-- **How far two projections can be apart.**

For unit vectors `a`, `b` and a vector `v` with `‖v‖ ≤ 1`,

  `Proj_a u - Proj_b v = Proj_a (u - v) - ⟨a, v⟩ (a - b) - ⟨a - b, v⟩ b`,

whose three summands are bounded by `‖u - v‖`, `‖v‖ ‖a - b‖ ` and
`‖a - b‖ ‖v‖ ‖b‖`.  So the difference of the projections is at most
`‖u - v‖ + 2 ‖a - b‖`.  The naive split
`(u - v) - (⟨a, u⟩ a - ⟨b, v⟩ b)` gives `3` in place of `2`.

This is the estimate behind every Grönwall constant in the formalization: it
turns a bound on the drifts' arguments into a bound on the drifts.

Source: arXiv:2312.10794v5, §4 and Appendix D, the Lipschitz step preceding
`e:approxsphere` and `eq: stability.4ortho`. -/
theorem norm_proj_sub_proj_le {d : ℕ} {a b u v : EucSpace d} {δ r : ℝ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hv : ‖v‖ ≤ 1)
    (hab : ‖a - b‖ ≤ δ) (huv : ‖u - v‖ ≤ r) :
    ‖proj d a u - proj d b v‖ ≤ r + 2 * δ := by
  have hd0 : (0 : ℝ) ≤ δ := le_trans (norm_nonneg _) hab
  have hdecomp : proj d a u - proj d b v
      = proj d a (u - v)
        - ((inner (𝕜 := ℝ) a v) • (a - b) + (inner (𝕜 := ℝ) (a - b) v) • b) := by
    simp only [proj, inner_sub_right, inner_sub_left, sub_smul]
    module
  have hA : ‖proj d a (u - v)‖ ≤ r := (norm_proj_le ha _).trans huv
  have hB : ‖(inner (𝕜 := ℝ) a v) • (a - b)‖ ≤ δ := by
    rw [norm_smul, Real.norm_eq_abs]
    have h1 : |inner (𝕜 := ℝ) a v| ≤ 1 := by
      have h2 := abs_real_inner_le_norm a v
      rw [ha, one_mul] at h2
      exact h2.trans hv
    calc |inner (𝕜 := ℝ) a v| * ‖a - b‖ ≤ 1 * δ :=
          mul_le_mul h1 hab (norm_nonneg _) zero_le_one
      _ = δ := one_mul δ
  have hC : ‖(inner (𝕜 := ℝ) (a - b) v) • b‖ ≤ δ := by
    rw [norm_smul, Real.norm_eq_abs, hb, mul_one]
    refine (abs_real_inner_le_norm (a - b) v).trans ?_
    calc ‖a - b‖ * ‖v‖ ≤ δ * 1 := mul_le_mul hab hv (norm_nonneg _) hd0
      _ = δ := mul_one δ
  rw [hdecomp]
  calc ‖proj d a (u - v)
          - ((inner (𝕜 := ℝ) a v) • (a - b) + (inner (𝕜 := ℝ) (a - b) v) • b)‖
      ≤ ‖proj d a (u - v)‖
          + ‖(inner (𝕜 := ℝ) a v) • (a - b)
              + (inner (𝕜 := ℝ) (a - b) v) • b‖ := norm_sub_le _ _
    _ ≤ ‖proj d a (u - v)‖
          + (‖(inner (𝕜 := ℝ) a v) • (a - b)‖
              + ‖(inner (𝕜 := ℝ) (a - b) v) • b‖) := by
          gcongr
          exact norm_add_le _ _
    _ ≤ r + (δ + δ) := by gcongr
    _ = r + 2 * δ := by ring

/-- The hypotheses are satisfiable: `a = b = u = v` the first standard basis
vector of `ℝ^1`, with `δ = r = 0`. -/
example : ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ = 1 ∧
    ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ ≤ 1 ∧
    ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      - (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ ≤ (0 : ℝ) :=
  ⟨by simp [PiLp.norm_single], by simp [PiLp.norm_single], by simp⟩

/-- The "indexing set" `[n] = {1,…,n}`, realized as `Fin n`. -/
abbrev Idx (n : ℕ) : Type := Fin n

/-- Convenience: `n`-tuples of sphere points (particles). -/
abbrev SphereTuple (d n : ℕ) : Type := Idx n → SSphere d

/-- The first standard basis vector of `ℝ^{d+1}`, as a point of `𝕊^d`.

Every sphere of positive dimension has one, so `SSphere (d+1)` and
`SphereTuple (d+1) n` are inhabited; that is what the statements below need it
for. -/
noncomputable def basePoint (d : ℕ) : SSphere (d + 1) :=
  ⟨EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ), by simp [PiLp.norm_single]⟩

/-- Coordinate map from a sphere tuple to a tuple of vectors. -/
noncomputable def tupleCoe {d n : ℕ} (X : SphereTuple d n) : Idx n → EucSpace d :=
  fun i => (X i : EucSpace d)

/-! ### Linear parameters

The Transformer architecture has `Query`, `Key`, `Value` matrices.  In the
abstract analysis these are arbitrary linear maps on `ℝ^d`.
-/

/-- A `d × d` parameter matrix is a continuous linear endomorphism. -/
abbrev ParamMatrix (d : ℕ) : Type := EucSpace d →L[ℝ] EucSpace d

/-- A *time-dependent* parameter matrix is a (smooth) curve of `ParamMatrix d`. -/
abbrev TimeParam (d : ℕ) : Type := ℝ → ParamMatrix d

end Transformer

/- Flattened from Transformer.Normalization.AnalyticDirection -/
/-
# A finite-order direction for a nonconstant real analytic germ

Every nonconstant analytic energy germ has a nonconstant restriction to
some line through its base point. Its finite order gives a regularizing
direction for analytic preparation; it does not by itself supply the
uniform gradient inequality in Appendix D.1 of arXiv:2510.22026v2.

The Taylor-diagonal argument is adapted to real scalars and an arbitrary
base point from Bochao Kong's LocalComplexGeometry/Analytic/Regularization.lean,
revision 029697242294aea7989bf5d391199696a43490df:
https://github.com/BochaoKong/nullstellensatz
The original code is licensed under Apache-2.0; the license is preserved
in third_party/LocalComplexGeometry/LICENSE. No package dependency is added.
-/


open Filter Set

namespace Transformer.Normalization

/-- Every nonconstant analytic energy germ has a nonzero direction on
which the shifted energy has a positive finite order and a nonvanishing
analytic unit. This establishes the directional regularity needed before
analytic preparation in the general case of Appendix D.1, `lem: loj`,
of arXiv:2510.22026v2. It asserts no uniform bound over directions. -/
theorem exists_finite_order_analytic_direction {N : ℕ} (E : EucSpace N → ℝ)
    (z : EucSpace N) (hE : AnalyticAt ℝ E z)
    (hconstant : ¬ ∀ᶠ y in nhds z, E y = E z) :
    ∃ (v : EucSpace N) (m : ℕ) (u : ℝ → ℝ), v ≠ 0 ∧ 0 < m ∧
      AnalyticAt ℝ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ t in nhds (0 : ℝ),
        E (z + t • v) - E z = t ^ m * u t := by
  let F : EucSpace N → ℝ := fun y => E (z + y) - E z
  have hshift : AnalyticAt ℝ (fun y : EucSpace N => z + y) 0 :=
    analyticAt_const.add analyticAt_id
  have hF : AnalyticAt ℝ F 0 := by
    have he : AnalyticAt ℝ E (z + 0) := by simpa only [add_zero] using hE
    exact (he.comp (f := fun y : EucSpace N => z + y) hshift).sub analyticAt_const
  have hF0 : F 0 = 0 := by simp [F]
  have hFne : ¬ ∀ᶠ y in nhds (0 : EucSpace N), F y = 0 := by
    intro hzero
    apply hconstant
    have ht : Tendsto (fun y : EucSpace N => y - z) (nhds z) (nhds 0) := by
      have hc : ContinuousAt (fun y : EucSpace N => y - z) z :=
        continuousAt_id.sub continuousAt_const
      simpa only [sub_self] using hc.tendsto
    filter_upwards [ht.eventually hzero] with y hy
    have hshift : z + (y - z) = y := by abel
    simpa only [F, hshift, sub_eq_zero] using hy
  obtain ⟨p, hp⟩ := hF
  have hdiagonal : ∃ (d : ℕ) (v : EucSpace N), p d (fun _ => v) ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hFne
    filter_upwards [hp.eventually_hasSum_sub] with y hy
    have hz : HasSum (fun d : ℕ => p d (fun _ => y - 0)) 0 := by
      simpa only [hn] using (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0)
    exact hy.unique hz
  obtain ⟨d, v, hdv⟩ := hdiagonal
  have hd : 0 < d := Nat.pos_of_ne_zero (by
    intro hzero
    subst d
    exact hdv ((hp.coeff_zero (fun _ : Fin 0 => v)).trans hF0))
  have hv : v ≠ 0 := by
    intro hzero
    subst v
    exact hdv ((p d).map_coord_zero (⟨0, hd⟩ : Fin d) rfl)
  let line : ℝ →L[ℝ] EucSpace N := ContinuousLinearMap.toSpanSingleton ℝ v
  have hp0 : HasFPowerSeriesAt F p (line 0) := by simpa only [map_zero] using hp
  have hline := hp0.compContinuousLinearMap (u := line) (x := 0)
  have hc : (p.compContinuousLinearMap line) d (fun _ => (1 : ℝ)) ≠ 0 := by
    change p d (line ∘ (fun _ : Fin d => (1 : ℝ))) ≠ 0
    simpa [line, Function.comp_def] using hdv
  have hlineNe : ¬ ∀ᶠ t in nhds (0 : ℝ), (F ∘ line) t = 0 := by
    intro hzero
    have hpzero := hline.eq_zero_of_eventually hzero
    apply hc
    rw [hpzero]
    simp
  obtain ⟨m, u, hu, hu0, hfactor⟩ :=
    hline.analyticAt.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hlineNe
  have hm : 0 < m := Nat.pos_of_ne_zero (by
    intro hzero
    have heq := hfactor.self_of_nhds
    simp only [hzero, Function.comp_def, map_zero, hF0, pow_zero, one_smul] at heq
    exact hu0 heq.symm)
  refine ⟨v, m, u, hv, hm, hu, hu0, ?_⟩
  simpa only [Function.comp_def, line, ContinuousLinearMap.toSpanSingleton_apply,
    F, sub_zero, smul_eq_mul] using hfactor

/-- The two-variable energy `x²+y⁴` is analytic and nonconstant at its
degenerate critical origin, so all finite-order direction hypotheses are
jointly satisfiable. Auxiliary example for Appendix D.1 of
arXiv:2510.22026v2. -/
example : ∃ (v : EucSpace 2) (m : ℕ) (u : ℝ → ℝ), v ≠ 0 ∧ 0 < m ∧
    AnalyticAt ℝ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ t in nhds (0 : ℝ),
      (t * v 0) ^ 2 + (t * v 1) ^ 4 = t ^ m * u t := by
  let E : EucSpace 2 → ℝ := fun y => (y 0) ^ 2 + (y 1) ^ 4
  have hE : AnalyticAt ℝ E 0 :=
    (((EuclideanSpace.proj 0 : EucSpace 2 →L[ℝ] ℝ).analyticAt 0).fun_pow 2).add
      (((EuclideanSpace.proj 1 : EucSpace 2 →L[ℝ] ℝ).analyticAt 0).fun_pow 4)
  have hnonconstant : ¬ ∀ᶠ y in nhds (0 : EucSpace 2), E y = E 0 := by
    intro hzero
    let gamma : ℝ → EucSpace 2 := fun t =>
      t • (PiLp.single 2 (0 : Fin 2) 1 : EucSpace 2)
    have ht : Tendsto gamma (nhds 0) (nhds 0) := by
      have hc : ContinuousAt gamma 0 := continuousAt_id.smul continuousAt_const
      simpa [gamma] using hc.tendsto
    have htzero : ∀ᶠ t in nhds (0 : ℝ), t ^ 2 = 0 := by
      simpa [E, gamma] using ht.eventually hzero
    obtain ⟨delta, hd, hball⟩ := Metric.eventually_nhds_iff.mp htzero
    have hz : (delta / 2) ^ 2 = 0 := hball (by
      simpa only [Real.dist_eq, sub_zero, abs_of_pos (half_pos hd)] using half_lt_self hd)
    exact (sq_pos_of_pos (half_pos hd)).ne' hz
  simpa [E, PiLp.smul_apply, PiLp.add_apply] using
    exists_finite_order_analytic_direction E 0 hE hnonconstant

end Transformer.Normalization

/- Flattened from Transformer.Normalization.DirectionalCoordinates -/
/-
# Coordinates extending a nonzero real direction

The elementary pivot construction is adapted from Bochao Kong's
LocalComplexGeometry/Analytic/Regularization.lean, revision
029697242294aea7989bf5d391199696a43490df:
https://github.com/BochaoKong/nullstellensatz
Apache-2.0 license: third_party/LocalComplexGeometry/LICENSE.
The scalar field is real, and the target has the Euclidean norm.
-/


noncomputable section

namespace Transformer.Normalization

open AnalyticPreparation

/-- The pivot coordinate `j` extends a nonzero direction to an invertible
linear coordinate system. Auxiliary construction for Appendix D.1,
`lem: loj`, of arXiv:2510.22026v2. -/
def directionExtensionLinearEquiv {n : ℕ}
    (v : Base (n + 1)) (j : Fin (n + 1)) (hvj : v j ≠ 0) :
    Ambient n ≃ₗ[ℝ] Base (n + 1) where
  toFun x := Fin.insertNth j (x.2 * v j)
    (fun i => x.1 i + x.2 * v (j.succAbove i))
  invFun y :=
    (fun i => y (j.succAbove i) - (y j / v j) * v (j.succAbove i), y j / v j)
  left_inv x := by
    ext i
    · simp [hvj]
    · simp [hvj]
  right_inv y := by
    funext k
    refine j.succAboveCases ?_ (fun i => ?_) k
    · simp [hvj]
    · simp [hvj]
  map_add' x y := by
    funext k
    refine j.succAboveCases ?_ (fun i => ?_) k
    · simp [add_mul]
    · simp [add_mul, add_assoc, add_left_comm, add_comm]
  map_smul' c x := by
    funext k
    refine j.succAboveCases ?_ (fun i => ?_) k
    · simp [mul_assoc]
    · simp [mul_add, mul_assoc]

/-- A continuous real coordinate equivalence whose distinguished axis
will be the prescribed Euclidean vector. Auxiliary construction for
Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
def directionCoordinates {n : ℕ}
    (v : EucSpace (n + 1)) (j : Fin (n + 1)) (hvj : v j ≠ 0) :
    Ambient n ≃L[ℝ] EucSpace (n + 1) :=
  ((directionExtensionLinearEquiv (fun i => v i) j hvj).trans
    (WithLp.linearEquiv 2 ℝ (Base (n + 1))).symm).toContinuousLinearEquiv

/-- The distinguished coordinate axis maps to the specified line exactly,
with no rescaling of its parameter. Auxiliary for the general preparation
step in Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
theorem directionCoordinates_axis {n : ℕ}
    (v : EucSpace (n + 1)) (j : Fin (n + 1)) (hvj : v j ≠ 0) (t : ℝ) :
    directionCoordinates v j hvj (0, t) = t • v := by
  apply PiLp.ext
  intro k
  refine j.succAboveCases ?_ (fun i => ?_) k
  · simp [directionCoordinates, directionExtensionLinearEquiv]
  · simp [directionCoordinates, directionExtensionLinearEquiv]

/-- A nonzero two-dimensional vector supplies an actual invertible
coordinate chart and satisfies the axis lemma's hypotheses. Auxiliary
example for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
example (t : ℝ) : ∃ L : Ambient 1 ≃L[ℝ] EucSpace 2,
    L (0, t) = t • (WithLp.toLp 2 (fun _ : Fin 2 => (1 : ℝ))) := by
  let v : EucSpace 2 := WithLp.toLp 2 (fun _ => 1)
  have hv : v 0 ≠ 0 := by simp [v]
  exact ⟨directionCoordinates v 0 hv, directionCoordinates_axis v 0 hv t⟩

end Transformer.Normalization

/- Flattened from Transformer.Normalization.WeierstrassCoordinates -/
/-
# Preparation of an arbitrary nonconstant real analytic energy germ

A finite-order direction is extended to invertible coordinates. Real
Weierstrass preparation then gives a monic polynomial in the distinguished
variable with analytic parameter coefficients. No Hessian or isolated
critical-point hypothesis is needed.
-/


open Filter

namespace Transformer.Normalization

open AnalyticPreparation

/-- Every nonconstant real analytic energy germ has invertible coordinates
in which its distinguished-variable order is positive and finite. Auxiliary
for the general preparation step in Appendix D.1, `lem: loj`, of
arXiv:2510.22026v2. -/
theorem exists_regular_energy_coordinates {n : ℕ}
    (E : EucSpace (n + 1) → ℝ) (z : EucSpace (n + 1))
    (hE : AnalyticAt ℝ E z) (hnonconstant : ¬ ∀ᶠ y in nhds z, E y = E z) :
    ∃ (L : Ambient n ≃L[ℝ] EucSpace (n + 1)) (d : ℕ), 0 < d ∧
      AnalyticAt ℝ (fun x : Ambient n => E (z + L x) - E z) 0 ∧
      ExactOrderInLastVariable (fun x => E (z + L x) - E z) d := by
  obtain ⟨v, d, unit, hv, hd, hunit, hunit0, hfactor⟩ :=
    exists_finite_order_analytic_direction E z hE hnonconstant
  obtain ⟨j, hvj⟩ : ∃ j : Fin (n + 1), v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (PiLp.ext (fun j => by simpa using h j))
  let L : Ambient n ≃L[ℝ] EucSpace (n + 1) := directionCoordinates v j hvj
  let F : Ambient n → ℝ := fun x => E (z + L x) - E z
  have hshift : AnalyticAt ℝ (fun x : Ambient n => z + L x) 0 :=
    analyticAt_const.add (L.toContinuousLinearMap.analyticAt 0)
  have hEshift : AnalyticAt ℝ E (z + L 0) := by simpa using hE
  have hF : AnalyticAt ℝ F 0 :=
    (hEshift.comp (f := fun x : Ambient n => z + L x) hshift).sub analyticAt_const
  have haxis : AnalyticAt ℝ (fun t : ℝ => ((0 : Base n), t)) 0 :=
    analyticAt_const.prod analyticAt_id
  have hslice : AnalyticAt ℝ (lastSlice F) 0 := by
    change AnalyticAt ℝ (fun t : ℝ => F ((0 : Base n), t)) 0
    simpa only [Function.comp_def] using
      hF.comp (f := fun t : ℝ => ((0 : Base n), t)) (x := 0) haxis
  have hsliceFactor : ∀ᶠ t in nhds (0 : ℝ),
      lastSlice F t = (t - 0) ^ d • unit t := by
    filter_upwards [hfactor] with t ht
    simpa only [lastSlice, F, L, directionCoordinates_axis, sub_zero, smul_eq_mul] using ht
  have horder : ExactOrderInLastVariable F d :=
    (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hslice).mp
      (hslice.analyticOrderAt_eq_natCast.mpr ⟨unit, hunit, hunit0, hsliceFactor⟩)
  exact ⟨L, d, hd, hF, horder⟩

/-- Every nonconstant real analytic energy germ in a positive dimension
admits an invertible linear coordinate change and a Weierstrass factorization
of positive degree. Both the analytic unit and all polynomial coefficients
are constructed, and the degree is the exact directional order. This is
the preparation step for general singular curve selection underlying
Appendix D.1, `lem: loj`, of arXiv:2510.22026v2; it asserts no gradient
inequality before the singular branches are selected. -/
theorem exists_weierstrass_energy_coordinates {n : ℕ}
    (E : EucSpace (n + 1) → ℝ) (z : EucSpace (n + 1))
    (hE : AnalyticAt ℝ E z) (hnonconstant : ¬ ∀ᶠ y in nhds z, E y = E z) :
    ∃ (L : Ambient n ≃L[ℝ] EucSpace (n + 1)) (d : ℕ)
      (a : Fin d → Base n → ℝ) (u : Ambient n → ℝ), 0 < d ∧
      ExactOrderInLastVariable (fun x => E (z + L x) - E z) d ∧
      IsWeierstrassPreparation (fun x => E (z + L x) - E z) d a u := by
  obtain ⟨L, d, hd, hF, horder⟩ := exists_regular_energy_coordinates E z hE hnonconstant
  obtain ⟨a, u, hprep⟩ := exists_isWeierstrassPreparation hF horder
  exact ⟨L, d, a, u, hd, horder, hprep⟩

/-- A degenerate critical quadratic energy in two dimensions is analytic
and nonconstant and hence exercises the unrestricted preparation theorem.
Auxiliary example for Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
example : ∃ (L : Ambient 1 ≃L[ℝ] EucSpace 2) (d : ℕ)
    (a : Fin d → Base 1 → ℝ) (u : Ambient 1 → ℝ), 0 < d ∧
    ExactOrderInLastVariable (fun x => ((L x) 0) ^ 2) d ∧
    IsWeierstrassPreparation (fun x => ((L x) 0) ^ 2) d a u := by
  let E : EucSpace 2 → ℝ := fun x => (x 0) ^ 2
  have hE : AnalyticAt ℝ E 0 :=
    ((EuclideanSpace.proj 0 : EucSpace 2 →L[ℝ] ℝ).analyticAt 0).fun_pow 2
  have hnonconstant : ¬ ∀ᶠ y in nhds (0 : EucSpace 2), E y = E 0 := by
    intro hzero
    let gamma : ℝ → EucSpace 2 := fun t =>
      t • (PiLp.single 2 (0 : Fin 2) 1 : EucSpace 2)
    have ht : Tendsto gamma (nhds 0) (nhds 0) := by
      have hc : ContinuousAt gamma 0 := continuousAt_id.smul continuousAt_const
      simpa [gamma] using hc.tendsto
    have htzero : ∀ᶠ t in nhds (0 : ℝ), t ^ 2 = 0 := by
      simpa [E, gamma] using ht.eventually hzero
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp htzero
    have hz : (r / 2) ^ 2 = 0 := hball (by
      simpa only [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)] using half_lt_self hr)
    exact (sq_pos_of_pos (half_pos hr)).ne' hz
  simpa [E] using exists_weierstrass_energy_coordinates E 0 hE hnonconstant

end Transformer.Normalization

/- Flattened from Transformer.Normalization.AnalyticPlaneCurveSelection -/
/-
# Curve selection in arbitrary nonconstant analytic plane level sets

A finite-order direction supplies invertible preparation coordinates.
Prepared plane curve selection then transports back to the original point,
retaining all finite analytic sign requirements and excluding that point
at every positive curve parameter.
-/


open Filter Set

namespace Transformer.Normalization

open AnalyticPreparation

/-- A nonconstant real analytic level germ in the plane admits analytic
curve selection subject to any finite family of analytic sign conditions.
No preparation coordinates, root simplicity, Hessian condition, or base
curve is assumed: they are constructed from analyticity and accumulation.
Auxiliary geometric theorem for Appendix D.1, `lem: loj`, of
arXiv:2510.22026v2. This concerns finite sign conditions on a level set;
the general gradient-minimum set also has a quantified fiber condition. -/
theorem analytic_plane_level_curve_selection {l : ℕ} (F : EucSpace 2 → ℝ)
    (z : EucSpace 2) (hF : AnalyticAt ℝ F z)
    (hnonconstant : ¬ ∀ᶠ y in nhds z, F y = F z)
    (C : Fin l → EucSpace 2 → ℝ) (hC : ∀ i, AnalyticAt ℝ (C i) z)
    (requirement : Fin l → AnalyticSignRequirement)
    (hacc : z ∈ closure {y | F y = F z ∧ y ≠ z ∧
      ∀ i, (requirement i).Holds (C i y)}) :
    ∃ (curve : ℝ → EucSpace 2) (epsilon : ℝ), 0 < epsilon ∧
      AnalyticAt ℝ curve 0 ∧ curve 0 = z ∧
        ∀ t ∈ Ioo 0 epsilon, F (curve t) = F z ∧ curve t ≠ z ∧
          ∀ i, (requirement i).Holds (C i (curve t)) := by
  obtain ⟨L, d, _, hG, horder⟩ := exists_regular_energy_coordinates F z hF hnonconstant
  let G : Ambient 1 → ℝ := fun x => F (z + L x) - F z
  let constraints : Fin l → Ambient 1 → ℝ := fun i x => C i (z + L x)
  have hshift : AnalyticAt ℝ (fun x : Ambient 1 => z + L x) 0 :=
    analyticAt_const.fun_add (L.toContinuousLinearMap.analyticAt 0)
  have hc (i : Fin l) : AnalyticAt ℝ (constraints i) 0 :=
    (by simpa only [map_zero, add_zero] using hC i : AnalyticAt ℝ (C i) (z + L 0)).comp
      (f := fun x : Ambient 1 => z + L x) (x := 0) hshift
  let inverse : EucSpace 2 → Ambient 1 := fun y => L.symm (y - z)
  have hinverse : Tendsto inverse (nhds z) (nhds 0) := by
    have hcInv : ContinuousAt inverse z := by fun_prop
    simpa only [inverse, sub_self, map_zero] using hcInv.tendsto
  have hleft (y : EucSpace 2) : z + L (inverse y) = y := by
    dsimp only [inverse]
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact add_sub_cancel _ _
  have haccG : (0 : Ambient 1) ∈ closure (preparedPlaneSignSet G constraints requirement) := by
    apply mem_closure_iff_frequently.mpr
    apply hinverse.frequently
    apply (mem_closure_iff_frequently.mp hacc).mono
    intro y hy
    change F y = F z ∧ y ≠ z ∧ ∀ i, (requirement i).Holds (C i y) at hy
    refine ⟨?_, ?_, ?_⟩
    · change F (z + L (inverse y)) - F z = 0
      rw [hleft, hy.1, sub_self]
    · intro hzero
      have hz : y = z := by
        have h := hleft y
        simpa only [hzero, map_zero, add_zero] using h.symm
      exact hy.2.1 hz
    · simpa only [constraints, hleft] using hy.2.2
  obtain ⟨gamma, epsilon, he, hg, hg0, hpoints⟩ :=
    prepared_plane_curve_selection G hG horder constraints hc requirement haccG
  let curve : ℝ → EucSpace 2 := fun t => z + L (gamma t)
  have hcurve : AnalyticAt ℝ curve 0 :=
    analyticAt_const.fun_add ((L.toContinuousLinearMap.analyticAt (gamma 0)).comp
      (f := gamma) (x := 0) hg)
  refine ⟨curve, epsilon, he, hcurve, by simp [curve, hg0], ?_⟩
  intro t ht
  obtain ⟨hGt, hne, hCt⟩ := hpoints t ht
  refine ⟨sub_eq_zero.mp hGt, ?_, hCt⟩
  intro hz
  have hL : L (gamma t) = 0 := by
    apply add_left_cancel (a := z)
    simpa only [add_zero] using hz
  exact hne (L.injective (hL.trans L.map_zero.symm))

/-- The degenerate quadratic level set `x₀² = 0`, with positive `x₁`,
accumulates at the origin along a line. The energy germ is nonconstant,
so this satisfies every hypothesis of arbitrary analytic plane level
curve selection without assuming preparation coordinates. Auxiliary for
Appendix D.1, `lem: loj`, of arXiv:2510.22026v2. -/
example : ∃ (curve : ℝ → EucSpace 2) (epsilon : ℝ), 0 < epsilon ∧
    AnalyticAt ℝ curve 0 ∧ curve 0 = 0 ∧ ∀ t ∈ Ioo 0 epsilon,
      (curve t 0) ^ 2 = 0 ∧ curve t ≠ 0 ∧ 0 < curve t 1 := by
  let F : EucSpace 2 → ℝ := fun x => (x 0) ^ 2
  have hF : AnalyticAt ℝ F 0 :=
    ((EuclideanSpace.proj 0 : EucSpace 2 →L[ℝ] ℝ).analyticAt 0).fun_pow 2
  have hnonconstant : ¬ ∀ᶠ y in nhds (0 : EucSpace 2), F y = F 0 := by
    intro hzero
    let gamma : ℝ → EucSpace 2 := fun t => t • PiLp.single 2 (0 : Fin 2) 1
    have ht : Tendsto gamma (nhds 0) (nhds 0) := by
      have hc : ContinuousAt gamma 0 := continuousAt_id.smul continuousAt_const
      simpa [gamma] using hc.tendsto
    have htzero : ∀ᶠ t in nhds (0 : ℝ), t ^ 2 = 0 := by
      simpa [F, gamma] using ht.eventually hzero
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp htzero
    have hz : (r / 2) ^ 2 = 0 := hball (by
      simpa only [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)] using half_lt_self hr)
    exact (sq_pos_of_pos (half_pos hr)).ne' hz
  have hacc : (0 : EucSpace 2) ∈ closure {y | F y = F 0 ∧ y ≠ 0 ∧
      ∀ i : Fin 1, AnalyticSignRequirement.positive.Holds (y 1)} := by
    have : NeBot (nhdsWithin (0 : ℝ) (Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
    let gamma : ℝ → EucSpace 2 := fun t => t • PiLp.single 2 (1 : Fin 2) 1
    have ht : Tendsto gamma (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hc : ContinuousAt gamma 0 := continuousAt_id.smul continuousAt_const
      simpa [gamma] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hpositive : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), 0 < t := self_mem_nhdsWithin
    apply mem_closure_iff_frequently.mpr
    apply ht.frequently
    apply hpositive.frequently.mono
    intro t htp
    refine ⟨by simp [F, gamma], ?_, fun i => ?_⟩
    · intro hzero
      have hz : t = 0 := by simpa [gamma] using congrArg (fun y : EucSpace 2 => y 1) hzero
      exact htp.ne' hz
    · simpa [AnalyticSignRequirement.Holds, gamma] using htp
  simpa only [F, PiLp.zero_apply, zero_pow (by omega : (2 : ℕ) ≠ 0),
    AnalyticSignRequirement.Holds, forall_const] using
      analytic_plane_level_curve_selection F 0 hF hnonconstant (l := 1)
        (fun _ y => y 1)
        (fun _ => (EuclideanSpace.proj 1 : EucSpace 2 →L[ℝ] ℝ).analyticAt 0)
        (fun _ => .positive) hacc

end Transformer.Normalization
end

section
namespace MO145533Proof

/-! ### Section 1: Derivation and Residue on Formal Laurent Series -/

section LaurentDeriv

variable {K : Type*} [Field K]

lemma laurent_exists_lower_bound (f : LaurentSeries K) :
    ∃ N : ℤ, ∀ k < N, f.coeff k = 0 := by
  by_cases h : f.support.Nonempty
  · refine ⟨f.isPWO_support.isWF.min h, fun k hk => ?_⟩
    by_contra hne
    have hle := f.isPWO_support.isWF.min_le h hne
    omega
  · refine ⟨0, fun k _ => ?_⟩
    by_contra hne
    exact h ⟨k, hne⟩

/-- Clean Finset.Icc formula for multiplication coefficient of LaurentSeries. -/
lemma laurent_coeff_mul_Icc (f g : LaurentSeries K) (n : ℤ)
    {N₁ N₂ : ℤ} (h₁ : ∀ k < N₁, f.coeff k = 0) (h₂ : ∀ k < N₂, g.coeff k = 0) :
    (f * g).coeff n = ∑ i ∈ Finset.Icc N₁ (n - N₂), f.coeff i * g.coeff (n - i) := by
  rw [HahnSeries.coeff_mul]
  set S := Finset.antidiagonal f.isPWO_support g.isPWO_support n
  have hmap : ∑ x ∈ S, f.coeff x.1 * g.coeff x.2 =
      ∑ i ∈ S.image Prod.fst, f.coeff i * g.coeff (n - i) := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hsum : x.1 + x.2 = n := (Finset.mem_antidiagonal.mp hx).2.2
      have hx2 : x.2 = n - x.1 := by omega
      rw [hx2]
    · intro x hx y hy hxy
      have hxsum : x.1 + x.2 = n := (Finset.mem_antidiagonal.mp hx).2.2
      have hysum : y.1 + y.2 = n := (Finset.mem_antidiagonal.mp hy).2.2
      ext
      · exact hxy
      · omega
  rw [hmap]
  refine Finset.sum_subset ?_ ?_
  · intro i hi
    rcases Finset.mem_image.mp hi with ⟨⟨a, b⟩, hab, rfl⟩
    have hab' := Finset.mem_antidiagonal.mp hab
    simp only [Finset.mem_Icc]
    have ha : N₁ ≤ a := by by_contra hlt; exact hab'.1 (h₁ a (by omega))
    have hb : N₂ ≤ b := by by_contra hlt; exact hab'.2.1 (h₂ b (by omega))
    omega
  · intro i _ hni
    by_cases hfi : f.coeff i = 0
    · simp [hfi]
    · by_cases hgi : g.coeff (n - i) = 0
      · simp [hgi]
      · exfalso
        apply hni
        refine Finset.mem_image.mpr ⟨(i, n - i), ?_, rfl⟩
        rw [Finset.mem_antidiagonal]
        exact ⟨hfi, hgi, by omega⟩

/-- Formal termwise derivative on LaurentSeries K. -/
noncomputable def laurentDeriv (f : LaurentSeries K) : LaurentSeries K where
  coeff n := ((n + 1 : ℤ) : K) * f.coeff (n + 1)
  isPWO_support' := by
    have hsub : Function.support (fun n : ℤ => ((n + 1 : ℤ) : K) * f.coeff (n + 1)) ⊆
        (fun m : ℤ => m - 1) '' f.support := by
      intro n hn
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hn
      refine ⟨n + 1, hn.2, ?_⟩
      dsimp only
      omega
    exact (f.isPWO_support.image_of_monotone (fun _ _ h => by omega)).mono hsub

@[simp]
lemma laurentDeriv_coeff (f : LaurentSeries K) (n : ℤ) :
    (laurentDeriv f).coeff n = ((n + 1 : ℤ) : K) * f.coeff (n + 1) := rfl

lemma laurentDeriv_add (f g : LaurentSeries K) :
    laurentDeriv (f + g) = laurentDeriv f + laurentDeriv g := by
  ext n; simp [mul_add]

lemma laurentDeriv_neg (f : LaurentSeries K) :
    laurentDeriv (-f) = -laurentDeriv f := by
  ext n; simp

lemma laurentDeriv_sub (f g : LaurentSeries K) :
    laurentDeriv (f - g) = laurentDeriv f - laurentDeriv g := by
  ext n; simp [mul_sub]

lemma laurentDeriv_C (c : K) : laurentDeriv (HahnSeries.C c : LaurentSeries K) = 0 := by
  ext n
  simp only [laurentDeriv_coeff, HahnSeries.C_apply, HahnSeries.coeff_single, HahnSeries.coeff_zero]
  by_cases h : n + 1 = 0
  · rw [h]; simp
  · rw [if_neg h, mul_zero]

lemma laurent_C_mul_coeff (c : K) (f : LaurentSeries K) (n : ℤ) :
    (HahnSeries.C c * f).coeff n = c * f.coeff n := by
  rw [HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero]

lemma laurentDeriv_one : laurentDeriv (1 : LaurentSeries K) = 0 := by
  simpa using laurentDeriv_C (1 : K)

lemma laurentDeriv_smul (c : K) (f : LaurentSeries K) :
    laurentDeriv (HahnSeries.C c * f) = HahnSeries.C c * laurentDeriv f := by
  ext n
  simp only [laurentDeriv_coeff, laurent_C_mul_coeff]
  ring

lemma laurentDeriv_mul (f g : LaurentSeries K) :
    laurentDeriv (f * g) = laurentDeriv f * g + f * laurentDeriv g := by
  obtain ⟨N₁, h₁⟩ := laurent_exists_lower_bound f
  obtain ⟨N₂, h₂⟩ := laurent_exists_lower_bound g
  have h₁' : ∀ k < N₁ - 1, (laurentDeriv f).coeff k = 0 := by
    intro k hk; simp [h₁ (k + 1) (by omega)]
  have h₂' : ∀ k < N₂ - 1, (laurentDeriv g).coeff k = 0 := by
    intro k hk; simp [h₂ (k + 1) (by omega)]
  ext n
  rw [laurentDeriv_coeff, HahnSeries.coeff_add]
  rw [laurent_coeff_mul_Icc f g (n + 1) h₁ h₂]
  rw [laurent_coeff_mul_Icc (laurentDeriv f) g n h₁' h₂]
  rw [laurent_coeff_mul_Icc f (laurentDeriv g) n h₁ h₂']
  rw [Finset.mul_sum]
  have hsplit : (∑ i ∈ Finset.Icc N₁ (n + 1 - N₂),
      ((n + 1 : ℤ) : K) * (f.coeff i * g.coeff (n + 1 - i))) =
      (∑ i ∈ Finset.Icc N₁ (n + 1 - N₂),
        ((i : ℤ) : K) * f.coeff i * g.coeff (n + 1 - i)) +
      (∑ i ∈ Finset.Icc N₁ (n + 1 - N₂),
        f.coeff i * (((n + 1 - i : ℤ) : K) * g.coeff (n + 1 - i))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcast : ((n + 1 : ℤ) : K) = (i : K) + ((n + 1 - i : ℤ) : K) := by
      push_cast; ring
    rw [hcast]; ring
  rw [hsplit]
  congr 1
  · refine Finset.sum_nbij' (fun i => i - 1) (fun j => j + 1) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro i _; omega
    · intro j _; omega
    · intro i _
      simp only [laurentDeriv_coeff, sub_add_cancel]
      have : n - (i - 1) = n + 1 - i := by omega
      rw [this]
  · refine Finset.sum_congr (by ext i; simp only [Finset.mem_Icc]; omega) fun i _ => ?_
    simp only [laurentDeriv_coeff]
    have : n - i + 1 = n + 1 - i := by omega
    rw [this]

lemma laurentDeriv_div {f g : LaurentSeries K} (hg : g ≠ 0) :
    laurentDeriv (f / g) = (laurentDeriv f * g - f * laurentDeriv g) / g ^ 2 := by
  have h := laurentDeriv_mul (f / g) g
  rw [div_mul_cancel₀ f hg] at h
  have h1 : laurentDeriv (f / g) * g = laurentDeriv f - f / g * laurentDeriv g :=
    eq_sub_of_add_eq h.symm
  have h2 : laurentDeriv (f / g) * g ^ 2 = laurentDeriv f * g - f * laurentDeriv g := by
    calc laurentDeriv (f / g) * g ^ 2
        = (laurentDeriv (f / g) * g) * g := by ring
      _ = (laurentDeriv f - f / g * laurentDeriv g) * g := by rw [h1]
      _ = laurentDeriv f * g - (f / g * g) * laurentDeriv g := by ring
      _ = laurentDeriv f * g - f * laurentDeriv g := by rw [div_mul_cancel₀ f hg]
  rw [eq_div_iff (pow_ne_zero 2 hg)]
  exact h2

lemma laurentDeriv_inv {g : LaurentSeries K} (hg : g ≠ 0) :
    laurentDeriv g⁻¹ = -laurentDeriv g / g ^ 2 := by
  rw [inv_eq_one_div, laurentDeriv_div hg, laurentDeriv_one]
  ring

lemma laurentDeriv_pow (f : LaurentSeries K) (n : ℕ) :
    laurentDeriv (f ^ n) = HahnSeries.C (n : K) * (f ^ (n - 1) * laurentDeriv f) := by
  induction n with
  | zero => simp [laurentDeriv_one]
  | succ k ih =>
    rw [pow_succ, laurentDeriv_mul, ih]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one, map_add, map_one]
      ring

lemma laurentDeriv_zpow {f : LaurentSeries K} (hf : f ≠ 0) (n : ℤ) :
    laurentDeriv (f ^ n) / f ^ n = HahnSeries.C (n : K) * (laurentDeriv f / f) := by
  cases n with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]
    cases k with
    | zero => simp [laurentDeriv_one]
    | succ m =>
      rw [laurentDeriv_pow]
      simp only [Nat.add_sub_cancel]
      have hne : f ^ (m + 1) ≠ 0 := pow_ne_zero _ hf
      field_simp [hf, hne]
      rw [pow_succ]
      ring
  | negSucc k =>
    simp only [zpow_negSucc, Int.cast_negSucc]
    rw [laurentDeriv_inv (pow_ne_zero _ hf), laurentDeriv_pow]
    simp only [Nat.add_sub_cancel]
    have hne : f ^ (k + 1) ≠ 0 := pow_ne_zero _ hf
    have hCneg : (HahnSeries.C (-((k + 1 : ℕ) : K)) : LaurentSeries K) =
        -HahnSeries.C ((k + 1 : ℕ) : K) := by
      rw [map_neg]
    rw [hCneg]
    field_simp [hf, hne]
    rw [pow_succ]
    ring

lemma laurentDeriv_coeff_neg_one (f : LaurentSeries K) :
    (laurentDeriv f).coeff (-1) = 0 := by
  simp

lemma laurentDeriv_eq_zero_iff [CharZero K] (f : LaurentSeries K) :
    laurentDeriv f = 0 ↔ ∃ c : K, f = HahnSeries.C c := by
  constructor
  · intro hf
    refine ⟨f.coeff 0, ?_⟩
    ext n
    rw [HahnSeries.C_apply, HahnSeries.coeff_single]
    split_ifs with hn
    · subst hn; rfl
    · have h := congr_arg (fun s : LaurentSeries K => s.coeff (n - 1)) hf
      simp only [laurentDeriv_coeff, HahnSeries.coeff_zero, sub_add_cancel] at h
      have hne : ((n : ℤ) : K) ≠ 0 := by exact_mod_cast hn
      exact (mul_eq_zero.mp h).resolve_left hne
  · rintro ⟨c, rfl⟩
    exact laurentDeriv_C c

lemma laurent_ofPowerSeries_coeff (p : PowerSeries K) (n : ℤ) :
    (HahnSeries.ofPowerSeries ℤ K p).coeff n =
      if 0 ≤ n then PowerSeries.coeff n.toNat p else 0 := by
  cases n with
  | ofNat k =>
    simp [HahnSeries.ofPowerSeries_apply_coeff]
  | negSucc k =>
    have hlt : ¬ (0 : ℤ) ≤ Int.negSucc k := by omega
    rw [if_neg hlt]
    change (HahnSeries.embDomain _ _).coeff (Int.negSucc k) = 0
    apply HahnSeries.embDomain_of_notMem_range
    rintro ⟨m, hm⟩
    have : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
    exact hlt (hm ▸ this)

lemma laurentDeriv_ofPowerSeries (p : PowerSeries K) :
    laurentDeriv (HahnSeries.ofPowerSeries ℤ K p) =
      HahnSeries.ofPowerSeries ℤ K (PowerSeries.derivative K p) := by
  ext n
  rw [laurentDeriv_coeff, laurent_ofPowerSeries_coeff, laurent_ofPowerSeries_coeff]
  by_cases h0 : 0 ≤ n
  · have h1 : 0 ≤ n + 1 := by omega
    rw [if_pos h1, if_pos h0]
    have hkn : (n + 1).toNat = n.toNat + 1 := by omega
    rw [hkn, PowerSeries.coeff_derivative]
    have hcast : ((n + 1 : ℤ) : K) = (n.toNat : K) + 1 := by
      rw [show n + 1 = (n.toNat : ℤ) + 1 by omega]
      push_cast; rfl
    rw [hcast]; ring
  · rw [if_neg h0]
    by_cases h1 : 0 ≤ n + 1
    · have hn : n + 1 = 0 := by omega
      rw [if_pos h1, hn]; simp
    · rw [if_neg h1, mul_zero]

/-- Embedding of Polynomial K into LaurentSeries K via PowerSeries K. -/
noncomputable def polyToLaurent : Polynomial K →+* LaurentSeries K :=
  (HahnSeries.ofPowerSeries ℤ K).comp (Polynomial.coeToPowerSeries.ringHom (R := K))

lemma polyToLaurent_coeff_nat (p : Polynomial K) (k : ℕ) :
    (polyToLaurent p).coeff (k : ℤ) = p.coeff k := by
  simp [polyToLaurent, laurent_ofPowerSeries_coeff]

lemma polyToLaurent_coeff_neg (p : Polynomial K) {n : ℤ} (hn : n < 0) :
    (polyToLaurent p).coeff n = 0 := by
  simp [polyToLaurent, laurent_ofPowerSeries_coeff, show ¬ (0 : ℤ) ≤ n by omega]

lemma polyToLaurent_injective : Function.Injective (polyToLaurent (K := K)) := by
  intro p q hpq
  ext k
  have h := congr_arg (fun s : LaurentSeries K => s.coeff (k : ℤ)) hpq
  simpa [polyToLaurent_coeff_nat] using h

lemma polyToLaurent_X :
    polyToLaurent (Polynomial.X : Polynomial K) = HahnSeries.single 1 1 := by
  ext n
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, polyToLaurent_coeff_nat, Polynomial.coeff_X, HahnSeries.coeff_single]
    by_cases hk : k = 1
    · subst hk; simp
    · rw [if_neg (Ne.symm hk), if_neg (by omega)]
  | negSucc k =>
    rw [polyToLaurent_coeff_neg _ (by omega), HahnSeries.coeff_single, if_neg (by omega)]

lemma polyToLaurent_C (c : K) :
    polyToLaurent (Polynomial.C c : Polynomial K) = HahnSeries.C c := by
  ext n
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, polyToLaurent_coeff_nat, Polynomial.coeff_C, HahnSeries.C_apply,
      HahnSeries.coeff_single]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk]
  | negSucc k =>
    rw [polyToLaurent_coeff_neg _ (by omega), HahnSeries.C_apply, HahnSeries.coeff_single,
      if_neg (by omega)]

lemma laurentDeriv_polyToLaurent (p : Polynomial K) :
    laurentDeriv (polyToLaurent p) = polyToLaurent (Polynomial.derivative p) := by
  simp only [polyToLaurent, RingHom.comp_apply, laurentDeriv_ofPowerSeries]
  congr 1
  ext k
  simp [PowerSeries.coeff_derivative, Polynomial.coeff_derivative]

/-- Embedding of RatFunc K into LaurentSeries K. -/
noncomputable def ratFuncToLaurent : RatFunc K →+* LaurentSeries K :=
  IsFractionRing.lift (polyToLaurent_injective (K := K))

lemma ratFuncToLaurent_algebraMap (p : Polynomial K) :
    ratFuncToLaurent (algebraMap (Polynomial K) (RatFunc K) p) = polyToLaurent p :=
  IsFractionRing.lift_algebraMap polyToLaurent_injective p

/-- The residue (coefficient of t^-1) of P'/P in LaurentSeries K equals the vanishing order at 0. -/
lemma poly_logDeriv_coeff_neg_one (p : Polynomial K) (hp : p ≠ 0) :
    (laurentDeriv (polyToLaurent p) / polyToLaurent p).coeff (-1) =
      (p.natTrailingDegree : K) := by
  set m := p.natTrailingDegree
  obtain ⟨q, hq_eq⟩ : Polynomial.X ^ m ∣ p := Polynomial.X_pow_dvd_iff.mpr (fun d hd =>
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd)
  have hq0 : q.coeff 0 ≠ 0 := by
    have hm : p.coeff m ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hp
    rw [hq_eq] at hm
    simpa [Polynomial.coeff_X_pow_mul'] using hm
  have hq_ne : q ≠ 0 := fun h => hq0 (by simp [h])
  have hX_ne : (polyToLaurent (Polynomial.X : Polynomial K)) ≠ 0 := by
    rw [polyToLaurent_X]; exact HahnSeries.single_ne_zero one_ne_zero
  have hXm_ne : (polyToLaurent (Polynomial.X ^ m : Polynomial K)) ≠ 0 := by
    rw [map_pow]; exact pow_ne_zero m hX_ne
  have hqL_ne : polyToLaurent q ≠ 0 := fun h => hq_ne (polyToLaurent_injective (by simpa using h))
  have hsplit : laurentDeriv (polyToLaurent p) / polyToLaurent p =
      laurentDeriv (polyToLaurent (Polynomial.X ^ m)) / polyToLaurent (Polynomial.X ^ m) +
      laurentDeriv (polyToLaurent q) / polyToLaurent q := by
    rw [hq_eq, map_mul, laurentDeriv_mul]
    field_simp [hXm_ne, hqL_ne]
  rw [hsplit, HahnSeries.coeff_add]
  have h1 : (laurentDeriv (polyToLaurent (Polynomial.X ^ m)) /
      polyToLaurent (Polynomial.X ^ m)).coeff (-1) = (m : K) := by
    rw [map_pow, ← zpow_natCast, laurentDeriv_zpow hX_ne (m : ℤ)]
    simp only [Int.cast_natCast, polyToLaurent_X]
    have hX1 : laurentDeriv (HahnSeries.single (1 : ℤ) (1 : K)) = 1 := by
      ext n
      rw [laurentDeriv_coeff, HahnSeries.coeff_single, HahnSeries.coeff_one]
      by_cases hn : n = 0
      · subst hn; simp
      · rw [if_neg (by omega), mul_zero, if_neg hn]
    rw [hX1, one_div]
    have hinv : (HahnSeries.single (1 : ℤ) (1 : K))⁻¹ = HahnSeries.single (-1 : ℤ) (1 : K) := by
      rw [inv_eq_iff_eq_inv]
      symm
      rw [inv_eq_of_mul_eq_one_right]
      rw [HahnSeries.single_mul_single]; simp
    rw [hinv, laurent_C_mul_coeff, HahnSeries.coeff_single_same, mul_one]
  have h2 : (laurentDeriv (polyToLaurent q) / polyToLaurent q).coeff (-1) = 0 := by
    have hunit : IsUnit (Polynomial.coeToPowerSeries.ringHom (R := K) q) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      have hcc : PowerSeries.constantCoeff (Polynomial.coeToPowerSeries.ringHom (R := K) q) = q.coeff 0 := by
        simp [Polynomial.coeToPowerSeries.ringHom_apply]
      rw [hcc]
      exact isUnit_iff_ne_zero.mpr hq0
    obtain ⟨u, hu⟩ := hunit
    have hq_inv : (polyToLaurent q)⁻¹ = HahnSeries.ofPowerSeries ℤ K ((u⁻¹ : (PowerSeries K)ˣ) : PowerSeries K) := by
      rw [inv_eq_of_mul_eq_one_right]
      simp only [polyToLaurent, RingHom.comp_apply, ← hu, ← map_mul, Units.mul_inv, map_one]
    rw [div_eq_mul_inv, hq_inv, laurentDeriv_polyToLaurent]
    simp only [polyToLaurent, RingHom.comp_apply, ← map_mul]
    rw [laurent_ofPowerSeries_coeff]
    simp
  rw [h1, h2, add_zero]

/-- Derivative on RatFunc K via num/denom quotient rule. -/
noncomputable def ratFuncDeriv (r : RatFunc K) : RatFunc K :=
  (algebraMap (Polynomial K) (RatFunc K) (Polynomial.derivative r.num) *
      algebraMap (Polynomial K) (RatFunc K) r.denom -
    algebraMap (Polynomial K) (RatFunc K) r.num *
      algebraMap (Polynomial K) (RatFunc K) (Polynomial.derivative r.denom)) /
    (algebraMap (Polynomial K) (RatFunc K) r.denom) ^ 2

lemma ratFuncToLaurent_deriv (r : RatFunc K) :
    ratFuncToLaurent (ratFuncDeriv r) = laurentDeriv (ratFuncToLaurent r) := by
  have hden : r.denom ≠ 0 := RatFunc.denom_ne_zero r
  have hdenL : polyToLaurent r.denom ≠ 0 :=
    fun h => hden (polyToLaurent_injective (by simpa using h))
  have hr : r = algebraMap (Polynomial K) (RatFunc K) r.num /
      algebraMap (Polynomial K) (RatFunc K) r.denom := (RatFunc.num_div_denom r).symm
  conv_rhs => rw [hr]
  simp only [ratFuncDeriv, map_div₀, map_sub, map_mul, map_pow, ratFuncToLaurent_algebraMap]
  rw [laurentDeriv_div hdenL, laurentDeriv_polyToLaurent, laurentDeriv_polyToLaurent]

/-- ratFuncDeriv as a K-derivation on RatFunc K. -/
noncomputable def ratFuncDerivation (K : Type*) [Field K] :
    Derivation K (RatFunc K) (RatFunc K) where
  toFun := ratFuncDeriv
  map_add' a b := by
    apply (ratFuncToLaurent (K := K)).injective
    simp [ratFuncToLaurent_deriv, laurentDeriv_add]
  map_smul' c a := by
    apply (ratFuncToLaurent (K := K)).injective
    simp only [RingHom.id_apply, Algebra.smul_def, map_mul, ratFuncToLaurent_deriv]
    have hc : ratFuncToLaurent (algebraMap K (RatFunc K) c) = HahnSeries.C c := by
      have : algebraMap K (RatFunc K) c =
          algebraMap (Polynomial K) (RatFunc K) (Polynomial.C c) := rfl
      rw [this, ratFuncToLaurent_algebraMap, polyToLaurent_C]
    rw [hc, laurentDeriv_smul]
  leibniz' a b := by
    apply (ratFuncToLaurent (K := K)).injective
    change ratFuncToLaurent (ratFuncDeriv (a * b)) =
      ratFuncToLaurent (a • ratFuncDeriv b + b • ratFuncDeriv a)
    simp only [map_add, map_mul, smul_eq_mul, ratFuncToLaurent_deriv, laurentDeriv_mul]
    ring
  map_one_eq_zero' := by
    apply (ratFuncToLaurent (K := K)).injective
    simp [ratFuncToLaurent_deriv, laurentDeriv_one]

/-- Residue of r'/r for any nonzero r in RatFunc K is an integer in K. -/
lemma ratFunc_logDeriv_coeff_neg_one (r : RatFunc K) (hr : r ≠ 0) :
    ∃ m : ℤ, (ratFuncToLaurent (ratFuncDeriv r / r)).coeff (-1) = (m : K) := by
  have hnum : r.num ≠ 0 := by
    intro h
    apply hr
    rw [← RatFunc.num_div_denom r, h, map_zero, zero_div]
  have hden : r.denom ≠ 0 := RatFunc.denom_ne_zero r
  have hnumL : polyToLaurent r.num ≠ 0 := fun h => hnum (polyToLaurent_injective (by simpa using h))
  have hdenL : polyToLaurent r.denom ≠ 0 := fun h => hden (polyToLaurent_injective (by simpa using h))
  refine ⟨(r.num.natTrailingDegree : ℤ) - (r.denom.natTrailingDegree : ℤ), ?_⟩
  rw [map_div₀, ratFuncToLaurent_deriv]
  have heq : ratFuncToLaurent r = polyToLaurent r.num / polyToLaurent r.denom := by
    conv_lhs => rw [← RatFunc.num_div_denom r]
    rw [map_div₀, ratFuncToLaurent_algebraMap, ratFuncToLaurent_algebraMap]
  rw [heq, laurentDeriv_div hdenL]
  have hsplit : (laurentDeriv (polyToLaurent r.num) * polyToLaurent r.denom -
      polyToLaurent r.num * laurentDeriv (polyToLaurent r.denom)) /
      polyToLaurent r.denom ^ 2 / (polyToLaurent r.num / polyToLaurent r.denom) =
      laurentDeriv (polyToLaurent r.num) / polyToLaurent r.num -
      laurentDeriv (polyToLaurent r.denom) / polyToLaurent r.denom := by
    field_simp [hnumL, hdenL]
  rw [hsplit, HahnSeries.coeff_sub, poly_logDeriv_coeff_neg_one r.num hnum,
    poly_logDeriv_coeff_neg_one r.denom hden]
  push_cast; rfl

lemma ratFunc_X_pow_logDeriv_coeff_neg_one (d : ℕ) :
    (ratFuncToLaurent (ratFuncDeriv (RatFunc.X ^ d) / (RatFunc.X ^ d : RatFunc K))).coeff (-1) =
      (d : K) := by
  have hX : (RatFunc.X : RatFunc K) ^ d =
      algebraMap (Polynomial K) (RatFunc K) (Polynomial.X ^ d) := by
    rw [map_pow, RatFunc.algebraMap_X]
  rw [map_div₀, ratFuncToLaurent_deriv, hX, ratFuncToLaurent_algebraMap]
  have hne : (Polynomial.X ^ d : Polynomial K) ≠ 0 := pow_ne_zero d Polynomial.X_ne_zero
  rw [poly_logDeriv_coeff_neg_one _ hne, Polynomial.natTrailingDegree_X_pow]

end LaurentDeriv

/-! ### Section 2A: Matrix Jacobi Formula -/

section MatrixJacobi

variable {F : Type*} [Field F] {n : ℕ}

/-- Entrywise derivative of a matrix under a derivation D : Derivation R F F. -/
def matDeriv {R : Type*} [CommRing R] [Algebra R F] (D : Derivation R F F)
    (A : Matrix (Fin n) (Fin n) F) : Matrix (Fin n) (Fin n) F :=
  A.map D

/-- Product rule for a Finset product under a derivation. -/
lemma derivation_prod {R ι : Type*} [DecidableEq ι] [CommRing R] [Algebra R F]
    (D : Derivation R F F) (s : Finset ι) (f : ι → F) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, D.leibniz, ih, Finset.sum_insert ha, Finset.erase_insert ha]
    simp only [smul_eq_mul, Finset.mul_sum]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ a := fun h => ha (h ▸ hi)
      have hnot : a ∉ s.erase i := fun h => ha (Finset.mem_of_mem_erase h)
      rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert hnot]
      ring

/-- Jacobi's formula: D (det A) = trace (adjugate A * D A) for any derivation D. -/
lemma derivation_det {R : Type*} [CommRing R] [Algebra R F] (D : Derivation R F F)
    (A : Matrix (Fin n) (Fin n) F) :
    D (Matrix.det A) = Matrix.trace (Matrix.adjugate A * matDeriv D A) := by
  rw [Matrix.det_apply, map_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      D ((Equiv.Perm.sign σ : ℤˣ) • ∏ i : Fin n, A (σ i) i) =
      ∑ k : Fin n, D (A (σ k) k) *
        ((Equiv.Perm.sign σ : ℤˣ) • ∏ j ∈ Finset.univ.erase k, A (σ j) j) := by
    intro σ
    rw [Units.smul_def, map_zsmul, derivation_prod, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  change ∑ k : Fin n, ∑ σ : Equiv.Perm (Fin n),
      D (A (σ k) k) * ((Equiv.Perm.sign σ : ℤˣ) • ∏ j ∈ Finset.univ.erase k, A (σ j) j) =
    ∑ k : Fin n, (Matrix.adjugate A * matDeriv D A) k k
  simp_rw [Matrix.mul_apply, matDeriv, Matrix.map_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin n) => σ k)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  have hupd : ∀ σ : Equiv.Perm (Fin n),
      (∏ j : Fin n, A.updateRow i (Pi.single k (1 : F)) (σ j) j) =
      if σ k = i then ∏ j ∈ Finset.univ.erase k, A (σ j) j else 0 := by
    intro σ
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    by_cases hσ : σ k = i
    · rw [if_pos hσ, hσ, Matrix.updateRow_self, Pi.single_eq_same, one_mul]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : σ j ≠ i := by
        intro h; exact (Finset.mem_erase.mp hj).1 (σ.injective (h.trans hσ.symm))
      rw [Matrix.updateRow_ne hne]
    · rw [if_neg hσ]
      have hex : ∃ j₀ ∈ Finset.univ.erase k, σ j₀ = i := by
        refine ⟨σ.symm i, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, σ.apply_symm_apply i⟩
        intro h; exact hσ (by rw [← h, σ.apply_symm_apply])
      rcases hex with ⟨j₀, hj₀, hσj₀⟩
      have hzero : A.updateRow i (Pi.single k (1 : F)) (σ j₀) j₀ = 0 := by
        rw [hσj₀, Matrix.updateRow_self, Pi.single_eq_of_ne (Finset.mem_erase.mp hj₀).1]
      have hprod0 : ∏ x ∈ Finset.univ.erase k, A.updateRow i (Pi.single k (1 : F)) (σ x) x = 0 :=
        Finset.prod_eq_zero hj₀ hzero
      rw [hprod0, mul_zero]
  simp_rw [hupd]
  rw [Finset.sum_mul]
  have hfilt : ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤˣ) • (if σ k = i then ∏ j ∈ Finset.univ.erase k, A (σ j) j else 0)) *
        D (A i k) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ k = i),
        ((Equiv.Perm.sign σ : ℤˣ) • ∏ j ∈ Finset.univ.erase k, A (σ j) j) * D (A i k) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> simp
  rw [hfilt]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have hσi : σ k = i := (Finset.mem_filter.mp hσ).2
  rw [hσi, mul_comm]

lemma derivation_det_div_det {R : Type*} [CommRing R] [Algebra R F] (D : Derivation R F F)
    (A : Matrix (Fin n) (Fin n) F) (hdet : Matrix.det A ≠ 0) :
    D (Matrix.det A) / Matrix.det A = Matrix.trace (A⁻¹ * matDeriv D A) := by
  rw [derivation_det D A]
  have hadj : Matrix.adjugate A = Matrix.det A • A⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ hdet, one_smul]
  rw [hadj, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_div_cancel_left₀ _ hdet]

end MatrixJacobi

/-! ### Section 2B: Differential Ax-Schanuel Theorem (1 derivation) -/

section DiffAxSchanuel

/-- Lie bracket of two R-derivations on A. -/
def lieBracket {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D₁ D₂ : Derivation R A A) : Derivation R A A where
  toFun a := D₁ (D₂ a) - D₂ (D₁ a)
  map_add' a b := by simp; ring
  map_smul' c a := by simp only [RingHom.id_apply, Derivation.map_smul, smul_sub]
  leibniz' a b := by
    change D₁ (D₂ (a * b)) - D₂ (D₁ (a * b)) =
      a • (D₁ (D₂ b) - D₂ (D₁ b)) + b • (D₁ (D₂ a) - D₂ (D₁ a))
    simp only [D₁.leibniz, D₂.leibniz, map_add, smul_eq_mul]
    ring
  map_one_eq_zero' := by simp

lemma derivation_div_field {R F : Type*} [CommRing R] [Field F] [Algebra R F]
    (D : Derivation R F F) {a b : F} (hb : b ≠ 0) :
    D (a / b) = (D a * b - a * D b) / b ^ 2 := by
  have h := D.leibniz (a / b) b
  rw [div_mul_cancel₀ a hb] at h
  simp only [smul_eq_mul] at h
  have h1 : D (a / b) * b = D a - (a / b) * D b := by linear_combination h.symm
  rw [eq_div_iff (pow_ne_zero 2 hb)]
  calc D (a / b) * b ^ 2
      = (D (a / b) * b) * b := by ring
    _ = (D a - (a / b) * D b) * b := by rw [h1]
    _ = D a * b - (a / b * b) * D b := by ring
    _ = D a * b - a * D b := by rw [div_mul_cancel₀ a hb]

lemma derivation_inv_field {R F : Type*} [CommRing R] [Field F] [Algebra R F]
    (D : Derivation R F F) {b : F} (hb : b ≠ 0) :
    D b⁻¹ = -D b / b ^ 2 := by
  rw [inv_eq_one_div, derivation_div_field D hb, D.map_one_eq_zero]
  ring

lemma derivation_pow_field {R F : Type*} [CommRing R] [Field F] [Algebra R F]
    (D : Derivation R F F) (a : F) (n : ℕ) :
    D (a ^ n) = (n : F) * a ^ (n - 1) * D a := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, D.leibniz, ih]
    simp only [smul_eq_mul]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]
      ring

lemma derivation_zpow_logDeriv {R F : Type*} [CommRing R] [Field F] [Algebra R F]
    (D : Derivation R F F) {a : F} (ha : a ≠ 0) (n : ℤ) :
    D (a ^ n) / a ^ n = (n : F) * (D a / a) := by
  cases n with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]
    cases k with
    | zero => simp
    | succ m =>
      rw [derivation_pow_field]
      simp only [Nat.add_sub_cancel]
      have hne : a ^ (m + 1) ≠ 0 := pow_ne_zero _ ha
      field_simp [ha, hne]
      rw [pow_succ]; ring
  | negSucc k =>
    simp only [zpow_negSucc, Int.cast_negSucc]
    rw [derivation_inv_field D (pow_ne_zero _ ha), derivation_pow_field]
    simp only [Nat.add_sub_cancel]
    have hne : a ^ (k + 1) ≠ 0 := pow_ne_zero _ ha
    field_simp [ha, hne]
    rw [pow_succ]; ring

lemma derivation_prod_logDeriv {R F ι : Type*} [DecidableEq ι] [CommRing R] [Field F] [Algebra R F]
    (D : Derivation R F F) (s : Finset ι) (f : ι → F) (hf : ∀ i ∈ s, f i ≠ 0) :
    D (∏ i ∈ s, f i) / (∏ i ∈ s, f i) = ∑ i ∈ s, D (f i) / f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr hfs
    rw [Finset.prod_insert ha, Finset.sum_insert ha, D.leibniz, ← ih hfs]
    simp only [smul_eq_mul]
    field_simp [hfa, hprod]
    ring

lemma derivation_aeval_of_vanish {R K L : Type*} [CommRing R] [Field K] [Field L]
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L]
    (D : Derivation R L L) (hK : ∀ c : K, D (algebraMap K L c) = 0)
    (P : Polynomial K) (a : L) :
    D (Polynomial.aeval a P) = Polynomial.aeval a P.derivative * D a := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.derivative_add, hp, hq]
    ring
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial]
    rw [D.leibniz, hK c, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, derivation_pow_field]
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, Polynomial.aeval_monomial, map_mul, map_add, map_one,
        map_natCast, Nat.cast_add, Nat.cast_one]
      ring

lemma poly_derivative_ne_zero_of_natDegree_pos {K : Type*} [Field K] [CharZero K]
    {P : Polynomial K} (hdeg : 0 < P.natDegree) : P.derivative ≠ 0 := by
  intro hz
  have h := congr_arg (fun q : Polynomial K => q.coeff (P.natDegree - 1)) hz
  rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, Nat.sub_add_cancel hdeg] at h
  have hlead : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
    intro hP0; simp [hP0] at hdeg)
  have hdeg_ne : (P.natDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr hdeg.ne'
  have hcast : ((P.natDegree - 1 : ℕ) : K) + 1 = (P.natDegree : K) := by
    exact_mod_cast (Nat.sub_add_cancel hdeg)
  rw [hcast] at h
  exact (mul_eq_zero.mp h).elim hlead hdeg_ne

lemma derivation_eq_zero_of_isAlgebraic {R K L : Type*} [CommRing R] [Field K] [Field L]
    [CharZero K] [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L]
    (D : Derivation R L L) (hK : ∀ c : K, D (algebraMap K L c) = 0)
    {a : L} (ha : IsAlgebraic K a) :
    D a = 0 := by
  have hint : IsIntegral K a := ha.isIntegral
  set P := minpoly K a
  have hP0 : Polynomial.aeval a P = 0 := minpoly.aeval K a
  have hD0 := derivation_aeval_of_vanish D hK P a
  rw [hP0, map_zero] at hD0
  have hderiv_ne : Polynomial.aeval a P.derivative ≠ 0 := by
    have hdeg : 0 < P.natDegree := minpoly.natDegree_pos hint
    have hP'_ne : P.derivative ≠ 0 := poly_derivative_ne_zero_of_natDegree_pos hdeg
    have hP'_lt : P.derivative.natDegree < P.natDegree := Polynomial.natDegree_derivative_lt hdeg.ne'
    intro hzero
    have hdvd : P ∣ P.derivative := minpoly.dvd K a hzero
    exact absurd (Polynomial.natDegree_le_of_dvd hdvd hP'_ne) (not_le.mpr hP'_lt)
  exact (mul_eq_zero.mp hD0.symm).resolve_left hderiv_ne

/-- Kernel of a derivation on a field L is an IntermediateField C L. -/
def derivationKerField {C L : Type*} [Field C] [Field L] [Algebra C L]
    (D : Derivation C L L) : IntermediateField C L where
  carrier := {a : L | D a = 0}
  mul_mem' {a b} ha hb := by
    show D (a * b) = 0
    rw [D.leibniz, ha, hb]; simp
  one_mem' := D.map_one_eq_zero
  add_mem' {a b} ha hb := by
    show D (a + b) = 0
    rw [map_add, ha, hb, add_zero]
  zero_mem' := map_zero D
  inv_mem' {a} ha := by
    show D a⁻¹ = 0
    by_cases h0 : a = 0
    · subst h0; simp
    · rw [derivation_inv_field D h0, ha, neg_zero, zero_div]
  algebraMap_mem' c := D.map_algebraMap c

/-- If L is algebraic over C(S₁), then finrank_L (Derivation C L L) ≤ S₁.card. -/
lemma derivation_finrank_le_of_algebraic {C L : Type*} [Field C] [Field L] [CharZero C]
    [Algebra C L] (S₁ : Finset L)
    (halg : ∀ a : L, IsAlgebraic (IntermediateField.adjoin C (S₁ : Set L)) a) :
    FiniteDimensional L (Derivation C L L) ∧
      Module.finrank L (Derivation C L L) ≤ S₁.card := by
  let evalMap : Derivation C L L →ₗ[L] (S₁ → L) :=
    { toFun := fun D s => D s.1
      map_add' := fun D₁ D₂ => by ext s; rfl
      map_smul' := fun f D => by ext s; simp [Derivation.smul_apply] }
  have hinj : Function.Injective evalMap := by
    rw [injective_iff_map_eq_zero]
    intro D hD
    have hS₁ : (S₁ : Set L) ⊆ (derivationKerField D : Set L) := by
      intro s hs
      exact congr_fun hD ⟨s, hs⟩
    have hK_le : IntermediateField.adjoin C (S₁ : Set L) ≤ derivationKerField D :=
      IntermediateField.adjoin_le_iff.mpr hS₁
    ext a
    exact derivation_eq_zero_of_isAlgebraic D (fun c => hK_le c.2) (halg a)
  have hfd : FiniteDimensional L (Derivation C L L) :=
    FiniteDimensional.of_injective evalMap hinj
  have hle : Module.finrank L (Derivation C L L) ≤ Module.finrank L (S₁ → L) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi, Fintype.card_coe] at hle
  exact ⟨hfd, hle⟩

/-- Coefficient-derivation polynomial: apply a K₀-derivation d₀ to each coefficient of P. -/
noncomputable def polyCoeffDeriv {K₀ F : Type*} [Field K₀] [Field F] [Algebra K₀ F]
    (d₀ : Derivation K₀ F F) (P : Polynomial F) : Polynomial F :=
  ∑ i ∈ P.support, Polynomial.monomial i (d₀ (P.coeff i))

lemma polyCoeffDeriv_coeff {K₀ F : Type*} [Field K₀] [Field F] [Algebra K₀ F]
    (d₀ : Derivation K₀ F F) (P : Polynomial F) (k : ℕ) :
    (polyCoeffDeriv d₀ P).coeff k = d₀ (P.coeff k) := by
  classical
  simp only [polyCoeffDeriv, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · rw [Polynomial.notMem_support_iff.mp hk, map_zero]

lemma polyCoeffDeriv_add {K₀ F : Type*} [Field K₀] [Field F] [Algebra K₀ F]
    (d₀ : Derivation K₀ F F) (P Q : Polynomial F) :
    polyCoeffDeriv d₀ (P + Q) = polyCoeffDeriv d₀ P + polyCoeffDeriv d₀ Q := by
  ext k; simp [polyCoeffDeriv_coeff]

lemma polyCoeffDeriv_C {K₀ F : Type*} [Field K₀] [Field F] [Algebra K₀ F]
    (d₀ : Derivation K₀ F F) (c : F) :
    polyCoeffDeriv d₀ (Polynomial.C c) = Polynomial.C (d₀ c) := by
  ext k
  rw [polyCoeffDeriv_coeff, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp

lemma polyCoeffDeriv_mul {K₀ F : Type*} [Field K₀] [Field F] [Algebra K₀ F]
    (d₀ : Derivation K₀ F F) (P Q : Polynomial F) :
    polyCoeffDeriv d₀ (P * Q) = polyCoeffDeriv d₀ P * Q + P * polyCoeffDeriv d₀ Q := by
  ext k
  rw [polyCoeffDeriv_coeff, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul,
    Polynomial.coeff_mul, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [d₀.leibniz, polyCoeffDeriv_coeff, polyCoeffDeriv_coeff]
  simp only [smul_eq_mul]
  ring

/-- Extend a K₀-derivation d₀ on F to a finite algebraic extension L of F (char 0). -/
lemma extend_derivation_finite {K₀ F L : Type*} [Field K₀] [Field F] [Field L]
    [CharZero F] [Algebra K₀ F] [Algebra K₀ L] [Algebra F L] [IsScalarTower K₀ F L]
    [FiniteDimensional F L] (d₀ : Derivation K₀ F F) :
    ∃ d : Derivation K₀ L L, ∀ c : F, d (algebraMap F L c) = algebraMap F L (d₀ c) := by
  haveI : Algebra.IsSeparable F L := inferInstance
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F L
  have hint : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  set P := minpoly F α
  have hdeg : 0 < P.natDegree := minpoly.natDegree_pos hint
  have hP'_ne : Polynomial.aeval α P.derivative ≠ 0 := by
    have h1 : P.derivative ≠ 0 := poly_derivative_ne_zero_of_natDegree_pos hdeg
    have h2 : P.derivative.natDegree < P.natDegree := Polynomial.natDegree_derivative_lt hdeg.ne'
    intro hz
    exact absurd (Polynomial.natDegree_le_of_dvd (minpoly.dvd F α hz) h1) (not_le.mpr h2)
  set u : L := -(Polynomial.aeval α (polyCoeffDeriv d₀ P)) / (Polynomial.aeval α P.derivative)
  let δ : Polynomial F → L := fun Q =>
    Polynomial.aeval α (polyCoeffDeriv d₀ Q) + Polynomial.aeval α Q.derivative * u
  have hδ_add : ∀ Q₁ Q₂, δ (Q₁ + Q₂) = δ Q₁ + δ Q₂ := by
    intro Q₁ Q₂
    simp only [δ, polyCoeffDeriv_add, Polynomial.derivative_add, map_add]
    ring
  have hδ_mul : ∀ Q₁ Q₂, δ (Q₁ * Q₂) = Polynomial.aeval α Q₁ * δ Q₂ + Polynomial.aeval α Q₂ * δ Q₁ := by
    intro Q₁ Q₂
    simp only [δ, polyCoeffDeriv_mul, Polynomial.derivative_mul, map_add, map_mul]
    ring
  have hδ_C : ∀ c : F, δ (Polynomial.C c) = algebraMap F L (d₀ c) := by
    intro c
    simp only [δ, polyCoeffDeriv_C, Polynomial.derivative_C, Polynomial.aeval_C, map_zero, zero_mul, add_zero]
  have hδ_P : δ P = 0 := by
    simp only [δ, u]
    field_simp [hP'_ne]
    ring
  have hsurj : Function.Surjective (Polynomial.aeval (R := F) α) := by
    intro x
    let pb := IntermediateField.adjoin.powerBasis hint
    let y : IntermediateField.adjoin F ({α} : Set L) := ⟨x, hα.symm ▸ IntermediateField.mem_top⟩
    refine ⟨∑ i : Fin pb.dim, Polynomial.C (pb.basis.repr y i) * Polynomial.X ^ (i : ℕ), ?_⟩
    have hsum := congr_arg Subtype.val (pb.basis.sum_repr y)
    change _ = y.1
    rw [← hsum, AddSubmonoidClass.coe_finsetSum]
    simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    refine Finset.sum_congr rfl fun i _ => ?_
    change algebraMap F L (pb.basis.repr y i) * α ^ (i : ℕ) =
      (pb.basis.repr y i • pb.basis i).1
    rw [IntermediateField.coe_smul, Algebra.smul_def, PowerBasis.coe_basis]
    rfl
  have hwd : ∀ Q₁ Q₂, Polynomial.aeval α Q₁ = Polynomial.aeval α Q₂ → δ Q₁ = δ Q₂ := by
    intro Q₁ Q₂ hQ
    have hdiff : Polynomial.aeval α (Q₁ - Q₂) = 0 := by rw [map_sub, hQ, sub_self]
    obtain ⟨R, hR⟩ := minpoly.dvd F α hdiff
    have hsub : δ (Q₁ - Q₂) = δ Q₁ - δ Q₂ := by
      have := hδ_add (Q₁ - Q₂) Q₂
      rw [sub_add_cancel] at this
      linear_combination this.symm
    have hzero : δ (Q₁ - Q₂) = 0 := by
      rw [hR, hδ_mul, minpoly.aeval F α, hδ_P, zero_mul, mul_zero, add_zero]
    exact sub_eq_zero.mp (hsub ▸ hzero)
  let rep : L → Polynomial F := fun x => Classical.choose (hsurj x)
  have hrep : ∀ x : L, Polynomial.aeval α (rep x) = x := fun x => Classical.choose_spec (hsurj x)
  let d : Derivation K₀ L L :=
    { toFun := fun x => δ (rep x)
      map_add' := fun x y => by
        rw [hwd (rep (x + y)) (rep x + rep y) (by rw [hrep, map_add, hrep, hrep]), hδ_add]
      map_smul' := fun c x => by
        have hc : algebraMap K₀ L c = Polynomial.aeval α (Polynomial.C (algebraMap K₀ F c)) := by
          simp [IsScalarTower.algebraMap_apply K₀ F L]
        have heq : Polynomial.aeval α (rep (c • x)) =
            Polynomial.aeval α (Polynomial.C (algebraMap K₀ F c) * rep x) := by
          rw [hrep, map_mul, ← hc, hrep, Algebra.smul_def]
        rw [hwd _ _ heq, hδ_mul, hδ_C, d₀.map_algebraMap, map_zero, mul_zero, add_zero,
          ← hc, Algebra.smul_def, RingHom.id_apply]
      leibniz' := fun x y => by
        change δ (rep (x * y)) = x • δ (rep y) + y • δ (rep x)
        have heq : Polynomial.aeval α (rep (x * y)) = Polynomial.aeval α (rep x * rep y) := by
          rw [hrep, map_mul, hrep, hrep]
        rw [hwd _ _ heq, hδ_mul, hrep, hrep]
        simp only [smul_eq_mul]
      map_one_eq_zero' := by
        change δ (rep 1) = 0
        have heq : Polynomial.aeval α (rep 1) = Polynomial.aeval α (Polynomial.C (1 : F)) := by
          rw [hrep]; simp
        rw [hwd _ _ heq, hδ_C, d₀.map_one_eq_zero, map_zero] }
  refine ⟨d, fun c => ?_⟩
  change δ (rep (algebraMap F L c)) = algebraMap F L (d₀ c)
  rw [hwd _ (Polynomial.C c) (by rw [hrep, Polynomial.aeval_C]), hδ_C]

/-- Connection-matrix identity for multiplication matrices under an extended derivation. -/
lemma trace_and_det_of_extended_derivation {K₀ F L : Type*} [Field K₀] [Field F] [Field L]
    [Algebra K₀ F] [Algebra K₀ L] [Algebra F L] [IsScalarTower K₀ F L]
    {m : ℕ} (b : Module.Basis (Fin m) F L)
    (d₀ : Derivation K₀ F F) (d : Derivation K₀ L L)
    (hext : ∀ c : F, d (algebraMap F L c) = algebraMap F L (d₀ c)) :
    let M : L → Matrix (Fin m) (Fin m) F :=
      fun a => Matrix.of fun i j => b.repr (a * b j) i
    (∀ a : L, Matrix.trace (M (d a)) = d₀ (Matrix.trace (M a))) ∧
    (∀ z : L, z ≠ 0 → Matrix.det (M z) ≠ 0 ∧
      Matrix.trace (M (d z / z)) = d₀ (Matrix.det (M z)) / Matrix.det (M z)) ∧
    (∀ c : F, Matrix.det (M (algebraMap F L c)) = c ^ m) := by
  intro M
  let Cmat : Matrix (Fin m) (Fin m) F := Matrix.of fun i j => b.repr (d (b j)) i
  have hM_apply : ∀ (a : L) (j : Fin m), a * b j = ∑ i : Fin m, M a i j • b i := by
    intro a j
    exact (b.sum_repr (a * b j)).symm
  have hM_mul : ∀ x y : L, M (x * y) = M x * M y := by
    intro x y
    ext i j
    simp only [M, Matrix.of_apply, Matrix.mul_apply]
    have hxy : x * y * b j = ∑ k : Fin m, M y k j • (x * b k) := by
      rw [mul_assoc, hM_apply y j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_smul_comm]
    rw [hxy, map_sum, Finsupp.finset_sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    rfl
  have hM_one : M 1 = 1 := by
    ext i j
    simp only [M, Matrix.of_apply, one_mul, Module.Basis.repr_self, Finsupp.single_apply,
      Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hcomm : ∀ a : L, M (d a) = matDeriv d₀ (M a) + Cmat * M a - M a * Cmat := by
    intro a
    ext i j
    have h1 : d (a * b j) = d a * b j + a * d (b j) := by
      rw [d.leibniz]; simp only [smul_eq_mul]; ring
    have h2 : d (a * b j) =
        ∑ k : Fin m, d₀ (M a k j) • b k + ∑ k : Fin m, M a k j • d (b k) := by
      rw [hM_apply a j, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, d.leibniz, hext]
      simp only [smul_eq_mul]
      ring
    have h3 : d a * b j =
        ∑ k : Fin m, d₀ (M a k j) • b k + ∑ k : Fin m, M a k j • d (b k) - a * d (b j) := by
      linear_combination h2 - h1
    have hrepr := congr_arg (fun v : L => b.repr v i) h3
    change M (d a) i j = b.repr _ i at hrepr
    rw [map_sub, map_add, map_sum, map_sum, Finsupp.sub_apply, Finsupp.add_apply,
      Finsupp.finset_sum_apply, Finsupp.finset_sum_apply] at hrepr
    have hsum1 : ∑ k : Fin m, b.repr (d₀ (M a k j) • b k) i = d₀ (M a i j) := by
      have : ∀ k : Fin m, b.repr (d₀ (M a k j) • b k) i = if k = i then d₀ (M a k j) else 0 := by
        intro k
        rw [LinearEquiv.map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero]
      simp_rw [this]
      rw [Finset.sum_ite_eq']
      simp
    have hsum2 : ∑ k : Fin m, b.repr (M a k j • d (b k)) i = (Cmat * M a) i j := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
      rfl
    have h4 : b.repr (a * d (b j)) i = (M a * Cmat) i j := by
      have hexp : d (b j) = ∑ k : Fin m, Cmat k j • b k := (b.sum_repr (d (b j))).symm
      rw [hexp, Finset.mul_sum, map_sum, Finsupp.finset_sum_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_smul_comm, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
      rfl
    rw [hsum1, hsum2, h4] at hrepr
    rw [hrepr]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro a
    rw [hcomm a, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_mul_comm Cmat (M a),
      add_sub_cancel_right]
    simp only [Matrix.trace, Matrix.diag, matDeriv, Matrix.map_apply, map_sum]
  · intro z hz
    have hinv : M z⁻¹ * M z = 1 := by rw [← hM_mul, inv_mul_cancel₀ hz, hM_one]
    have hdet : Matrix.det (M z) ≠ 0 := by
      intro h0
      have := congr_arg Matrix.det hinv
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
      exact zero_ne_one this
    have hMinv : (M z)⁻¹ = M z⁻¹ := by
      rw [Matrix.inv_eq_left_inv hinv]
    refine ⟨hdet, ?_⟩
    rw [div_eq_inv_mul, hM_mul, hcomm z, mul_sub, mul_add]
    rw [Matrix.trace_sub, Matrix.trace_add]
    have hcancel : Matrix.trace (M z⁻¹ * (Cmat * M z)) = Matrix.trace (M z⁻¹ * (M z * Cmat)) := by
      rw [← Matrix.mul_assoc (M z⁻¹) (M z) Cmat, hinv, one_mul,
        Matrix.trace_mul_comm (M z⁻¹) (Cmat * M z), Matrix.mul_assoc]
      have hinv2 : M z * M z⁻¹ = 1 := by rw [← hM_mul, mul_inv_cancel₀ hz, hM_one]
      rw [hinv2, Matrix.mul_one]
    rw [hcancel, add_sub_cancel_right, ← hMinv, ← derivation_det_div_det d₀ (M z) hdet]
  · intro c
    have hMc : M (algebraMap F L c) = c • (1 : Matrix (Fin m) (Fin m) F) := by
      ext i j
      simp only [M, Matrix.of_apply, ← Algebra.smul_def, LinearEquiv.map_smul, Finsupp.smul_apply,
        Module.Basis.repr_self, Finsupp.single_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    rw [hMc, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]

/-- Monotonicity of IsAlgebraic when enlarging an IntermediateField. -/
lemma isAlgebraic_of_le {C L : Type*} [Field C] [Field L] [Algebra C L]
    {K₁ K₂ : IntermediateField C L} (hle : K₁ ≤ K₂) {x : L} (hx : IsAlgebraic K₁ x) :
    IsAlgebraic K₂ x := by
  rcases hx with ⟨P, hP_ne, hPx⟩
  refine ⟨P.map (IntermediateField.inclusion hle).toRingHom, ?_, ?_⟩
  · exact Polynomial.map_ne_zero hP_ne
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap K₂ L).comp (IntermediateField.inclusion hle).toRingHom =
        algebraMap K₁ L := rfl
    rw [hcomp]
    exact hPx

/-- Inserting a transcendental element preserves AlgebraicIndependent. -/
lemma algIndep_insert_transcendental {C L : Type*} [Field C] [Field L] [Algebra C L]
    [DecidableEq L] {B : Finset L} {a : L}
    (hBind : AlgebraicIndependent C (fun x : B => x.1))
    (htrans : ¬ IsAlgebraic (IntermediateField.adjoin C (B : Set L)) a) :
    AlgebraicIndependent C (fun x : (insert a B : Finset L) => x.1) := by
  have haB : a ∉ B := by
    intro hmem
    exact htrans ⟨Polynomial.X - Polynomial.C ⟨a, IntermediateField.subset_adjoin C (B : Set L) hmem⟩,
      Polynomial.X_sub_C_ne_zero _, by simp⟩
  let e : Option B ≃ (insert a B : Finset L) :=
    { toFun := fun o => match o with
        | none => ⟨a, Finset.mem_insert_self a B⟩
        | some b => ⟨b.1, Finset.mem_insert_of_mem b.2⟩
      invFun := fun x => if h : x.1 = a then none else some ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩
      left_inv := fun o => by
        cases o with
        | none => simp
        | some b =>
          have hne : b.1 ≠ a := fun h => haB (h ▸ b.2)
          simp [hne]
      right_inv := fun x => by
        by_cases h : x.1 = a
        · ext; simp [h]
        · ext; simp [h] }
  -- Prove AlgebraicIndependent on Option B and transport along e!
  suffices hopt : AlgebraicIndependent C (fun o : Option B => (e o).1) by
    have hcomp : (fun x : (insert a B : Finset L) => x.1) =
        (fun o : Option B => (e o).1) ∘ e.symm := by
      ext x; simp
    rw [hcomp]
    exact hopt.comp e.symm e.symm.injective
  rw [algebraicIndependent_iff]
  intro p hp
  set q : Polynomial (MvPolynomial B C) := MvPolynomial.optionEquivLeft C B p
  let fB : MvPolynomial B C →+* IntermediateField.adjoin C (B : Set L) :=
    (MvPolynomial.aeval (fun b : B => (⟨b.1, IntermediateField.subset_adjoin C (B : Set L) b.2⟩ :
      IntermediateField.adjoin C (B : Set L)))).toRingHom
  have hfB_inj : Function.Injective fB := by
    intro r₁ r₂ hr
    have h1 : MvPolynomial.aeval (fun b : B => b.1) r₁ = MvPolynomial.aeval (fun b : B => b.1) r₂ := by
      have := congr_arg Subtype.val hr
      simpa [fB, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] using this
    exact (algebraicIndependent_iff_injective_aeval.mp hBind) h1
  have hlink : ∀ r : MvPolynomial (Option B) C,
      Polynomial.aeval a ((MvPolynomial.optionEquivLeft C B r).map fB) =
      MvPolynomial.aeval (fun o : Option B => (e o).1) r := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c =>
      simp [fB, MvPolynomial.optionEquivLeft_C]
    | add p₁ p₂ ih₁ ih₂ =>
      simp only [map_add, Polynomial.map_add, ih₁, ih₂]
    | mul_X p₁ o ih =>
      simp only [map_mul, Polynomial.map_mul, ih]
      congr 1
      cases o with
      | none => simp [e, MvPolynomial.optionEquivLeft_X_none]
      | some b => simp [e, fB, MvPolynomial.optionEquivLeft_X_some]
  have heval : Polynomial.aeval a (q.map fB) = 0 := (hlink p).trans hp
  have hqmap0 : q.map fB = 0 := by
    by_contra hne
    exact htrans ⟨q.map fB, hne, heval⟩
  have hq0 : q = 0 := by
    apply Polynomial.ext
    intro k
    have hk := congr_arg (fun r => r.coeff k) hqmap0
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hk
    exact hfB_inj (hk.trans (map_zero fB).symm)
  exact (MvPolynomial.optionEquivLeft C B).injective (by simpa [q] using hq0)

/-- Greedy extension of an algebraically independent set within a finite generating set S. -/
lemma exists_algIndep_extension {C L : Type*} [Field C] [Field L] [Algebra C L] [DecidableEq L]
    (S : Finset L) (B₀ : Finset L)
    (hind : AlgebraicIndependent C (fun x : B₀ => x.1)) :
    ∃ B : Finset L, B₀ ⊆ B ∧ B ⊆ B₀ ∪ S ∧
      AlgebraicIndependent C (fun x : B => x.1) ∧
      ∀ s ∈ S, IsAlgebraic (IntermediateField.adjoin C (B : Set L)) s := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨B₀, Finset.Subset.rfl, by simp, hind, fun s hs => (Finset.notMem_empty s hs).elim⟩
  | insert a S ha ih =>
    obtain ⟨B, hB₀, hBS, hBind, hSalg⟩ := ih
    by_cases halg : IsAlgebraic (IntermediateField.adjoin C (B : Set L)) a
    · refine ⟨B, hB₀, hBS.trans (Finset.union_subset_union_right (Finset.subset_insert a S)),
        hBind, fun s hs => ?_⟩
      rcases Finset.mem_insert.mp hs with rfl | hs'
      · exact halg
      · exact hSalg s hs'
    · have hBind' := algIndep_insert_transcendental hBind halg
      refine ⟨insert a B, hB₀.trans (Finset.subset_insert a B), ?_, hBind', fun s hs => ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with hxa | hx'
        · subst hxa
          exact Finset.mem_union_right _ (Finset.mem_insert_self x S)
        · exact (Finset.union_subset_union_right (Finset.subset_insert a S)) (hBS hx')
      · rcases Finset.mem_insert.mp hs with h | hs'
        · subst h
          exact ⟨Polynomial.X - Polynomial.C ⟨s, IntermediateField.subset_adjoin C
              ((insert s B : Finset L) : Set L) (Finset.mem_insert_self s B)⟩,
            Polynomial.X_sub_C_ne_zero _, by simp⟩
        · have hle : IntermediateField.adjoin C (B : Set L) ≤
              IntermediateField.adjoin C ((insert a B : Finset L) : Set L) :=
            IntermediateField.adjoin.mono C _ _ (Finset.coe_subset.mpr (Finset.subset_insert a B))
          exact isAlgebraic_of_le hle (hSalg s hs')

/-- If `a` is transcendental over `C`, then `{a}` is algebraically independent over `C`. -/
lemma algIndep_singleton_of_not_isAlgebraic {C L : Type*} [Field C] [Field L] [Algebra C L]
    {a : L} (htrans : ¬ IsAlgebraic C a) :
    AlgebraicIndependent C (fun x : ({a} : Finset L) => x.1) := by
  rw [algebraicIndependent_iff]
  intro p hp
  set q : Polynomial C := MvPolynomial.aeval (fun _ : ({a} : Finset L) => (Polynomial.X : Polynomial C)) p
  have hlink : ∀ r : MvPolynomial ({a} : Finset L) C,
      Polynomial.aeval a (MvPolynomial.aeval (fun _ : ({a} : Finset L) => (Polynomial.X : Polynomial C)) r) =
      MvPolynomial.aeval (fun x : ({a} : Finset L) => x.1) r := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c => simp
    | add r₁ r₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | mul_X r₁ x ih =>
      simp only [map_mul, ih, MvPolynomial.aeval_X, Polynomial.aeval_X]
      rw [Finset.mem_singleton.mp x.2]
  have heval : Polynomial.aeval a q = 0 := (hlink p).trans hp
  have hq0 : q = 0 := by
    by_contra hne
    exact htrans ⟨q, hne, heval⟩
  -- MvPolynomial.aeval (fun _ => X) is injective on 1 variable!
  let invMap : Polynomial C →ₐ[C] MvPolynomial ({a} : Finset L) C :=
    Polynomial.aeval (MvPolynomial.X (⟨a, Finset.mem_singleton_self a⟩ : ({a} : Finset L)))
  have hleft : ∀ r : MvPolynomial ({a} : Finset L) C,
      invMap (MvPolynomial.aeval (fun _ : ({a} : Finset L) => (Polynomial.X : Polynomial C)) r) = r := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c => simp [invMap]
    | add r₁ r₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | mul_X r₁ x ih =>
      have hx : x = ⟨a, Finset.mem_singleton_self a⟩ := Subtype.ext (Finset.mem_singleton.mp x.2)
      simp only [map_mul, ih, MvPolynomial.aeval_X, invMap, Polynomial.aeval_X, hx]
  have hp0 := hleft p
  change invMap q = p at hp0
  rw [hq0, map_zero] at hp0
  exact hp0.symm

/-- If `{a} ∪ B'` is algebraically independent over `C` (with `a ∉ B'`), then `a` is
transcendental over `C(B')`. -/
lemma not_isAlgebraic_of_algIndep_insert {C L : Type*} [Field C] [Field L] [Algebra C L]
    [DecidableEq L] {B' : Finset L} {a : L} (haB : a ∉ B')
    (hind : AlgebraicIndependent C (fun x : (insert a B' : Finset L) => x.1)) :
    ¬ IsAlgebraic (IntermediateField.adjoin C (B' : Set L)) a := by
  intro ⟨P, hP_ne, hPa⟩
  -- Every element of IntermediateField.adjoin C B' is a ratio of two elements in Algebra.adjoin C B'!
  have hfrac : ∀ x ∈ IntermediateField.adjoin C (B' : Set L),
      ∃ p q : MvPolynomial B' C,
        MvPolynomial.aeval (fun b : B' => b.1) q ≠ 0 ∧
        x * MvPolynomial.aeval (fun b : B' => b.1) q = MvPolynomial.aeval (fun b : B' => b.1) p := by
    intro x hx
    -- Show {x | ∃ p q, aeval q ≠ 0 ∧ x * aeval q = aeval p} is an IntermediateField containing B'!
    let Ffrac : IntermediateField C L :=
      { carrier := {x : L | ∃ p q : MvPolynomial B' C,
          MvPolynomial.aeval (fun b : B' => b.1) q ≠ 0 ∧
          x * MvPolynomial.aeval (fun b : B' => b.1) q = MvPolynomial.aeval (fun b : B' => b.1) p}
        mul_mem' := fun {x y} ⟨p₁, q₁, hq₁, hx₁⟩ ⟨p₂, q₂, hq₂, hy₂⟩ =>
          ⟨p₁ * p₂, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂, by
            rw [map_mul, map_mul]; linear_combination
              (y * MvPolynomial.aeval (fun b : B' => b.1) q₂) * hx₁ +
              (MvPolynomial.aeval (fun b : B' => b.1) p₁) * hy₂⟩
        one_mem' := ⟨1, 1, by simp, by simp⟩
        add_mem' := fun {x y} ⟨p₁, q₁, hq₁, hx₁⟩ ⟨p₂, q₂, hq₂, hy₂⟩ =>
          ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂, by
            rw [map_add, map_mul, map_mul, map_mul]
            linear_combination
              (MvPolynomial.aeval (fun b : B' => b.1) q₂) * hx₁ +
              (MvPolynomial.aeval (fun b : B' => b.1) q₁) * hy₂⟩
        zero_mem' := ⟨0, 1, by simp, by simp⟩
        inv_mem' := fun {x} ⟨p, q, hq, hxp⟩ => by
          by_cases hx0 : x = 0
          · subst hx0; exact ⟨0, 1, by simp, by simp⟩
          · have hp : MvPolynomial.aeval (fun b : B' => b.1) p ≠ 0 := by
              rw [← hxp]; exact mul_ne_zero hx0 hq
            exact ⟨q, p, hp, by rw [← hxp, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]⟩
        algebraMap_mem' := fun c => ⟨MvPolynomial.C c, 1, by simp, by simp⟩ }
    have hle : IntermediateField.adjoin C (B' : Set L) ≤ Ffrac := by
      rw [IntermediateField.adjoin_le_iff]
      intro b hb
      exact ⟨MvPolynomial.X ⟨b, hb⟩, 1, by simp, by simp⟩
    exact hle hx
  -- Choose numerator/denominator for each coefficient of P
  choose num den hden hnum using fun k => hfrac (P.coeff k).1 (P.coeff k).2
  let D : MvPolynomial B' C := ∏ k ∈ P.support, den k
  have hD_ne : MvPolynomial.aeval (fun b : B' => b.1) D ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun k _ => hden k)
  let Qpoly : Polynomial (MvPolynomial B' C) :=
    ∑ k ∈ P.support, Polynomial.monomial k (num k * ∏ j ∈ P.support.erase k, den j)
  have hQ_ne : Qpoly ≠ 0 := by
    obtain ⟨k₀, hk₀⟩ : P.support.Nonempty := Polynomial.support_nonempty.mpr hP_ne
    intro hQ0
    have hk := congr_arg (fun r => r.coeff k₀) hQ0
    simp only [Qpoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at hk
    rw [Finset.sum_ite_eq', if_pos hk₀] at hk
    have hmul0 := congr_arg (MvPolynomial.aeval (fun b : B' => b.1)) hk
    rw [map_mul, map_zero, map_prod] at hmul0
    have hprod_ne : ∏ j ∈ P.support.erase k₀, MvPolynomial.aeval (fun b : B' => b.1) (den j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun j _ => hden j)
    have hnum0 : MvPolynomial.aeval (fun b : B' => b.1) (num k₀) = 0 :=
      (mul_eq_zero.mp hmul0).resolve_right hprod_ne
    have hP0 : (P.coeff k₀).1 * MvPolynomial.aeval (fun b : B' => b.1) (den k₀) = 0 :=
      (hnum k₀).trans hnum0
    have hPk0 : (P.coeff k₀).1 = 0 := (mul_eq_zero.mp hP0).resolve_right (hden k₀)
    exact (Polynomial.mem_support_iff.mp hk₀) (Subtype.ext hPk0)
  -- Convert Qpoly to MvPolynomial (Option B') C and then to MvPolynomial (insert a B') C!
  let e : Option B' ≃ (insert a B' : Finset L) :=
    { toFun := fun o => match o with
        | none => ⟨a, Finset.mem_insert_self a B'⟩
        | some b => ⟨b.1, Finset.mem_insert_of_mem b.2⟩
      invFun := fun x => if h : x.1 = a then none else some ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩
      left_inv := fun o => by
        cases o with
        | none => simp
        | some b =>
          have hne : b.1 ≠ a := fun h => haB (h ▸ b.2)
          simp [hne]
      right_inv := fun x => by
        by_cases h : x.1 = a
        · ext; simp [h]
        · ext; simp [h] }
  set r_opt : MvPolynomial (Option B') C := (MvPolynomial.optionEquivLeft C B').symm Qpoly
  set r : MvPolynomial (insert a B' : Finset L) C := MvPolynomial.rename e r_opt
  have hr_ne : r ≠ 0 := by
    intro hr0
    have hropt0 : r_opt = 0 := (MvPolynomial.rename_injective e e.injective) (by simpa [r] using hr0)
    have hQ0 : Qpoly = 0 := by
      have := congr_arg (MvPolynomial.optionEquivLeft C B') hropt0
      simpa [r_opt] using this
    exact hQ_ne hQ0
  -- Evaluate r at (insert a B')!
  have hr_eval : MvPolynomial.aeval (fun x : (insert a B' : Finset L) => x.1) r = 0 := by
    rw [MvPolynomial.aeval_rename]
    have heq_fn : (fun x : (insert a B' : Finset L) => x.1) ∘ e = fun o => (e o).1 := rfl
    rw [heq_fn]
    -- Show aeval (fun o => (e o).1) ((optionEquivLeft.symm Q)) = eval₂ (aeval B') a Q
    have hlink : ∀ S : Polynomial (MvPolynomial B' C),
        MvPolynomial.aeval (fun o : Option B' => (e o).1) ((MvPolynomial.optionEquivLeft C B').symm S) =
        Polynomial.eval₂ (MvPolynomial.aeval (fun b : B' => b.1)).toRingHom a S := by
      intro S
      induction S using Polynomial.induction_on' with
      | add s₁ s₂ ih₁ ih₂ => simp only [map_add, Polynomial.eval₂_add, ih₁, ih₂]
      | monomial k c =>
        have hmon : (MvPolynomial.optionEquivLeft C B').symm (Polynomial.monomial k c) =
            MvPolynomial.rename Option.some c * (MvPolynomial.X none) ^ k := by
          apply (MvPolynomial.optionEquivLeft C B').injective
          rw [AlgEquiv.apply_symm_apply, map_mul, map_pow, MvPolynomial.optionEquivLeft_X_none,
            ← Polynomial.C_mul_X_pow_eq_monomial]
          congr 1
          induction c using MvPolynomial.induction_on with
          | C r => simp [MvPolynomial.optionEquivLeft_C]
          | add c₁ c₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
          | mul_X c₁ b ih =>
            simp only [map_mul, ih, MvPolynomial.rename_X, MvPolynomial.optionEquivLeft_X_some]
        rw [hmon, map_mul, map_pow, MvPolynomial.aeval_rename, MvPolynomial.aeval_X]
        have hcomp : ((fun o : Option B' => (e o).1) ∘ Option.some) = fun b : B' => b.1 := rfl
        rw [hcomp]
        simp [e, Polynomial.eval₂_monomial]
    rw [hlink Qpoly]
    simp only [Qpoly, Polynomial.eval₂_finset_sum, Polynomial.eval₂_monomial, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_mul, map_prod]
    have hterm : ∀ k ∈ P.support,
        MvPolynomial.aeval (fun b : B' => b.1) (num k) *
          (∏ j ∈ P.support.erase k, MvPolynomial.aeval (fun b : B' => b.1) (den j)) * a ^ k =
        MvPolynomial.aeval (fun b : B' => b.1) D * ((P.coeff k).1 * a ^ k) := by
      intro k hk
      rw [← hnum k, map_prod, ← Finset.mul_prod_erase P.support _ hk]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsum : ∑ k ∈ P.support, (P.coeff k).1 * a ^ k = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum] at hPa
      exact hPa
    rw [hsum, mul_zero]
  exact hr_ne ((algebraicIndependent_iff.mp hind) r hr_eval)

/-- Every finite algebraic extension generated by a Finset S of algebraic elements is FiniteDimensional. -/
lemma finiteDimensional_of_adjoin_algebraic {F L : Type*} [Field F] [Field L] [Algebra F L]
    (S : Finset L) (hgen : IntermediateField.adjoin F (S : Set L) = ⊤)
    (halg : ∀ s ∈ S, IsAlgebraic F s) :
    FiniteDimensional F L := by
  have htop : FiniteDimensional F (IntermediateField.adjoin F (S : Set L)) := by
    apply IntermediateField.finiteDimensional_adjoin
    intro s hs
    exact (halg s hs).isIntegral
  haveI : FiniteDimensional F (IntermediateField.adjoin F (S : Set L)) := htop
  exact Module.Finite.equiv ((IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv).toLinearEquiv

lemma laurent_coeff_finset_sum {K ι : Type*} [Field K] (s : Finset ι)
    (f : ι → LaurentSeries K) (n : ℤ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, HahnSeries.coeff_add, ih]

/-- Core Residue Obstruction Lemma (Kolchin / Ax / Rosenlicht):
If `b : Fin t → C` is ℚ-linearly independent and `∑ b_j (d W_j / W_j) = d u` holds for every
C-derivation `d` of a finitely generated field extension `L / C`, then every `W_j` is algebraic over `C`. -/
lemma residue_obstruction {C L : Type*} [Field C] [CharZero C] [Field L] [Algebra C L]
    (S : Finset L) (hS : IntermediateField.adjoin C (S : Set L) = ⊤)
    {t : ℕ} (b : Fin t → C) (hb : LinearIndependent ℚ b)
    (W : Fin t → L) (hW : ∀ j, W j ≠ 0) (u : L)
    (hrel : ∀ d : Derivation C L L,
      ∑ j : Fin t, algebraMap C L (b j) * (d (W j) / W j) = d u) :
    ∀ j : Fin t, IsAlgebraic C (W j) := by
  classical
  intro j₀
  by_contra htrans₀
  have hind₀ : AlgebraicIndependent C (fun x : ({W j₀} : Finset L) => x.1) :=
    algIndep_singleton_of_not_isAlgebraic htrans₀
  obtain ⟨B, hB₀, _, hBind, hSalg⟩ := exists_algIndep_extension S {W j₀} hind₀
  have hWj₀_mem : W j₀ ∈ B := hB₀ (Finset.mem_singleton_self (W j₀))
  set B' : Finset L := B.erase (W j₀)
  have hB_eq : insert (W j₀) B' = B := Finset.insert_erase hWj₀_mem
  have hWj₀_not_B' : W j₀ ∉ B' := Finset.notMem_erase (W j₀) B
  set K₀ : IntermediateField C L := IntermediateField.adjoin C (B' : Set L)
  set F : IntermediateField C L := IntermediateField.adjoin C (B : Set L)
  have hK₀_le_F : K₀ ≤ F :=
    IntermediateField.adjoin.mono C _ _ (Finset.coe_subset.mpr (Finset.erase_subset (W j₀) B))
  letI : Algebra K₀ F := (IntermediateField.inclusion hK₀_le_F).toRingHom.toAlgebra
  haveI : IsScalarTower C K₀ F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower K₀ F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower C F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let eB : (insert (W j₀) B' : Finset L) ≃ B :=
    { toFun := fun x => ⟨x.1, hB_eq ▸ x.2⟩
      invFun := fun x => ⟨x.1, hB_eq.symm ▸ x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hBind_ins : AlgebraicIndependent C (fun x : (insert (W j₀) B' : Finset L) => x.1) :=
    hBind.comp eB eB.injective
  have hWj₀_trans_K₀ : ¬ IsAlgebraic K₀ (W j₀) :=
    not_isAlgebraic_of_algIndep_insert hWj₀_not_B' hBind_ins
  let w0F : F := ⟨W j₀, IntermediateField.subset_adjoin C (B : Set L) hWj₀_mem⟩
  have haeval_inj : Function.Injective (Polynomial.aeval (R := K₀) w0F) := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    by_contra hPne
    apply hWj₀_trans_K₀
    refine ⟨P, hPne, ?_⟩
    have h1 := congr_arg Subtype.val hP
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at h1 ⊢
    rw [AddSubmonoidClass.coe_finsetSum] at h1
    have hcoe : ∀ c : K₀, (algebraMap K₀ F c).1 = c.1 := fun _ => rfl
    simpa [w0F, hcoe] using h1
  let φ : Polynomial K₀ →+* F := (Polynomial.aeval (R := K₀) w0F).toRingHom
  let ψ : RatFunc K₀ →+* F := IsFractionRing.lift haeval_inj
  have hψ_C : ∀ c : K₀, ψ (algebraMap K₀ (RatFunc K₀) c) = algebraMap K₀ F c := by
    intro c
    have : algebraMap K₀ (RatFunc K₀) c = algebraMap (Polynomial K₀) (RatFunc K₀) (Polynomial.C c) := rfl
    rw [this, IsFractionRing.lift_algebraMap]
    simp [φ]
  have hψ_X : ψ RatFunc.X = w0F := by
    rw [← RatFunc.algebraMap_X, IsFractionRing.lift_algebraMap]
    simp [φ]
  have hψ_surj : Function.Surjective ψ := by
    let Rimg : IntermediateField C L :=
      { carrier := {x : L | ∃ r : RatFunc K₀, (ψ r).1 = x}
        mul_mem' := fun {x y} ⟨r₁, h₁⟩ ⟨r₂, h₂⟩ =>
          ⟨r₁ * r₂, by rw [map_mul]; exact congrArg₂ (· * ·) h₁ h₂⟩
        one_mem' := ⟨1, by simp⟩
        add_mem' := fun {x y} ⟨r₁, h₁⟩ ⟨r₂, h₂⟩ =>
          ⟨r₁ + r₂, by rw [map_add]; exact congrArg₂ (· + ·) h₁ h₂⟩
        zero_mem' := ⟨0, by simp⟩
        inv_mem' := fun {x} ⟨r, hr⟩ =>
          ⟨r⁻¹, by rw [map_inv₀]; exact congrArg Inv.inv hr⟩
        algebraMap_mem' := fun c => ⟨algebraMap K₀ (RatFunc K₀) (algebraMap C K₀ c), by
          rw [hψ_C]; rfl⟩ }
    have hF_le : F ≤ Rimg := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rw [← hB_eq] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ⟨RatFunc.X, by rw [hψ_X]⟩
      · exact ⟨algebraMap K₀ (RatFunc K₀) ⟨x, IntermediateField.subset_adjoin C (B' : Set L) hx'⟩,
          by rw [hψ_C]; rfl⟩
    intro y
    obtain ⟨r, hr⟩ := hF_le y.2
    exact ⟨r, Subtype.ext hr⟩
  let eF : RatFunc K₀ ≃ₐ[K₀] F :=
    AlgEquiv.ofBijective
      { toRingHom := ψ
        commutes' := hψ_C }
      ⟨ψ.injective, hψ_surj⟩
  let d₀ : Derivation K₀ F F :=
    { toFun := fun x => eF (ratFuncDeriv (eF.symm x))
      map_add' := fun x y => by
        change eF (ratFuncDeriv (eF.symm (x + y))) = eF (ratFuncDeriv (eF.symm x)) + eF (ratFuncDeriv (eF.symm y))
        rw [map_add]
        have hadd := (ratFuncDerivation K₀).map_add (eF.symm x) (eF.symm y)
        change ratFuncDeriv (eF.symm x + eF.symm y) = ratFuncDeriv (eF.symm x) + ratFuncDeriv (eF.symm y) at hadd
        rw [hadd, map_add]
      map_smul' := fun c x => by
        change eF (ratFuncDeriv (eF.symm (c • x))) = c • eF (ratFuncDeriv (eF.symm x))
        have h1 : eF.symm (c • x) = c • eF.symm x := by
          rw [Algebra.smul_def, Algebra.smul_def, map_mul, AlgEquiv.commutes]
        have h2 : ∀ y : RatFunc K₀, eF (c • y) = c • eF y := fun y => by
          rw [Algebra.smul_def, Algebra.smul_def, map_mul, AlgEquiv.commutes]
        rw [h1]
        have hsmul := (ratFuncDerivation K₀).map_smul c (eF.symm x)
        change ratFuncDeriv (c • eF.symm x) = c • ratFuncDeriv (eF.symm x) at hsmul
        rw [hsmul, h2]
      leibniz' := fun x y => by
        change eF (ratFuncDeriv (eF.symm (x * y))) =
          x • eF (ratFuncDeriv (eF.symm y)) + y • eF (ratFuncDeriv (eF.symm x))
        rw [map_mul]
        have hleib := (ratFuncDerivation K₀).leibniz (eF.symm x) (eF.symm y)
        change ratFuncDeriv (eF.symm x * eF.symm y) =
          eF.symm x • ratFuncDeriv (eF.symm y) + eF.symm y • ratFuncDeriv (eF.symm x) at hleib
        rw [hleib, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
          AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, smul_eq_mul, smul_eq_mul]
      map_one_eq_zero' := by
        change eF (ratFuncDeriv (eF.symm 1)) = 0
        rw [map_one]
        exact (congr_arg eF (ratFuncDerivation K₀).map_one_eq_zero).trans (map_zero eF) }
  have hgenF : IntermediateField.adjoin F (S : Set L) = ⊤ := by
    rw [eq_top_iff]
    have hle : IntermediateField.adjoin C (S : Set L) ≤
        (IntermediateField.adjoin F (S : Set L)).restrictScalars C := by
      rw [IntermediateField.adjoin_le_iff]
      exact IntermediateField.subset_adjoin F (S : Set L)
    rw [hS] at hle
    intro x _
    exact hle IntermediateField.mem_top
  haveI hfd : FiniteDimensional F L := finiteDimensional_of_adjoin_algebraic S hgenF hSalg
  have h : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  obtain ⟨d, hext⟩ := extend_derivation_finite (L := L) d₀
  let dR : Derivation C L L :=
    { toFun := d
      map_add' := d.map_add
      map_smul' := fun c x => by
        simp only [RingHom.id_apply]
        have h1 : c • x = (algebraMap C K₀ c) • x := by
          rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply C K₀ L]
        have h2 : c • d x = (algebraMap C K₀ c) • d x := by
          rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply C K₀ L]
        rw [h1, h2, d.map_smul]
      leibniz' := d.leibniz
      map_one_eq_zero' := d.map_one_eq_zero }
  have hrel_d := hrel dR
  set m := Module.finrank F L
  have hm_pos : 0 < m := Module.finrank_pos
  let basis : Module.Basis (Fin m) F L := Module.finBasis F L
  obtain ⟨htr_d, htr_log, hdet_F⟩ := trace_and_det_of_extended_derivation basis d₀ d hext
  let M : L → Matrix (Fin m) (Fin m) F := fun a => Matrix.of fun i j => basis.repr (a * basis j) i
  have htr_lin : ∀ (c : C) (a : L),
      Matrix.trace (M (algebraMap C L c * a)) = algebraMap C F c * Matrix.trace (M a) := by
    intro c a
    have hMc : M (algebraMap C L c * a) = algebraMap C F c • M a := by
      ext i j
      simp only [M, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      rw [IsScalarTower.algebraMap_apply C F L, mul_assoc, ← Algebra.smul_def,
        LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [hMc, Matrix.trace_smul, smul_eq_mul]
  have htr_sum : ∀ (s : Finset (Fin t)) (f : Fin t → L),
      Matrix.trace (M (∑ j ∈ s, f j)) = ∑ j ∈ s, Matrix.trace (M (f j)) := by
    intro s f
    have hMsum : M (∑ j ∈ s, f j) = ∑ j ∈ s, M (f j) := by
      ext i j
      simp only [M, Matrix.of_apply, Finset.sum_mul, map_sum, Finsupp.finset_sum_apply,
        Matrix.sum_apply]
    rw [hMsum]
    simp only [Matrix.trace, Matrix.diag, Matrix.sum_apply]
    exact Finset.sum_comm
  have hF_eq : ∑ j : Fin t, algebraMap C F (b j) * (d₀ (Matrix.det (M (W j))) / Matrix.det (M (W j))) =
      d₀ (Matrix.trace (M u)) := by
    have h1 := congr_arg (fun a : L => Matrix.trace (M a)) hrel_d
    rw [htr_sum] at h1
    change ∑ j : Fin t, Matrix.trace (M (algebraMap C L (b j) * (d (W j) / W j))) =
      Matrix.trace (M (d u)) at h1
    rw [htr_d u] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [htr_lin, (htr_log (W j) (hW j)).2]
  have heF_d₀ : ∀ x : F, eF.symm (d₀ x) = ratFuncDeriv (eF.symm x) := by
    intro x
    change eF.symm (eF (ratFuncDeriv (eF.symm x))) = ratFuncDeriv (eF.symm x)
    exact AlgEquiv.symm_apply_apply eF _
  have hR_eq : ∑ j : Fin t, algebraMap C (RatFunc K₀) (b j) *
      (ratFuncDeriv (eF.symm (Matrix.det (M (W j)))) / eF.symm (Matrix.det (M (W j)))) =
      ratFuncDeriv (eF.symm (Matrix.trace (M u))) := by
    have h1 := congr_arg eF.symm hF_eq
    rw [map_sum, heF_d₀] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_div₀, heF_d₀]
    congr 1
    have hc : algebraMap C F (b j) = algebraMap K₀ F (algebraMap C K₀ (b j)) := rfl
    rw [hc, AlgEquiv.commutes]
    rfl
  have hL_eq := congr_arg (fun r : RatFunc K₀ => (ratFuncToLaurent r).coeff (-1)) hR_eq
  rw [ratFuncToLaurent_deriv, laurentDeriv_coeff_neg_one, map_sum, laurent_coeff_finset_sum] at hL_eq
  have hex_v : ∀ j : Fin t, ∃ v : ℤ,
      (ratFuncToLaurent (ratFuncDeriv (eF.symm (Matrix.det (M (W j)))) /
        eF.symm (Matrix.det (M (W j))))).coeff (-1) = (v : K₀) := by
    intro j
    have hdet_ne : eF.symm (Matrix.det (M (W j))) ≠ 0 := by
      intro h0
      exact (htr_log (W j) (hW j)).1 (eF.symm.injective (by simpa using h0))
    exact ratFunc_logDeriv_coeff_neg_one _ hdet_ne
  choose v hv using hex_v
  have hv_j0 : (v j₀ : K₀) = (m : K₀) := by
    have hW0_eq : W j₀ = algebraMap F L w0F := rfl
    have hdet0 : Matrix.det (M (W j₀)) = w0F ^ m := by
      rw [hW0_eq]; exact hdet_F w0F
    have hsymm0 : eF.symm (Matrix.det (M (W j₀))) = RatFunc.X ^ m := by
      rw [hdet0, map_pow]
      have : eF.symm w0F = RatFunc.X := by
        apply eF.injective
        rw [AlgEquiv.apply_symm_apply]
        exact hψ_X.symm
      rw [this]
    have h := hv j₀
    rw [hsymm0, ratFunc_X_pow_logDeriv_coeff_neg_one] at h
    exact h.symm
  have hK0_sum : ∑ j : Fin t, algebraMap C K₀ (b j) * (v j : K₀) = 0 := by
    rw [← hL_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    have hc : ratFuncToLaurent (algebraMap C (RatFunc K₀) (b j)) =
        HahnSeries.C (algebraMap C K₀ (b j)) := by
      have h1 : algebraMap C (RatFunc K₀) (b j) =
          algebraMap (Polynomial K₀) (RatFunc K₀) (Polynomial.C (algebraMap C K₀ (b j))) := rfl
      rw [h1, ratFuncToLaurent_algebraMap, polyToLaurent_C]
    rw [hc, laurent_C_mul_coeff, hv j]
  have hR_sum : ∑ j : Fin t, (v j : ℚ) • b j = 0 := by
    apply (algebraMap C K₀).injective
    rw [map_sum, map_zero]
    rw [← hK0_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Rat.smul_def, map_mul, mul_comm]
    congr 1
    simp
  have hlin := (Fintype.linearIndependent_iff.mp hb) (fun j => (v j : ℚ)) hR_sum j₀
  have hv0 : (v j₀ : K₀) = 0 := by
    have : v j₀ = 0 := by exact_mod_cast hlin
    rw [this]; simp
  rw [hv_j0] at hv0
  have : (m : K₀) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  exact this hv0

/-- Differential Ax-Schanuel Theorem (1 derivation on a field extension `L / C` with `ker D = C`):
If `L` is generated over `C` by `S`, algebraic over `C(S₁)`, and `y, z : Fin r → L` satisfy
`z i ≠ 0`, `D (z i) / z i = D (y i)`, and `LinearIndependent ℚ (fun i => D (y i))` with `1 ≤ r`,
then `r + 1 ≤ S₁.card`. -/
theorem ax_schanuel_dim_le
    {C L : Type*} [Field C] [CharZero C] [Field L] [CharZero L] [Algebra C L]
    (D : Derivation C L L)
    (hker : ∀ a : L, D a = 0 ↔ ∃ c : C, a = algebraMap C L c)
    (S S₁ : Finset L)
    (hS : IntermediateField.adjoin C (S : Set L) = ⊤)
    (hS₁ : ∀ a : L, IsAlgebraic (IntermediateField.adjoin C (S₁ : Set L)) a)
    {r : ℕ} (hr : 1 ≤ r) (y z : Fin r → L)
    (hz : ∀ i, z i ≠ 0)
    (hDz : ∀ i, D (z i) / z i = D (y i))
    (hind : LinearIndependent ℚ (fun i => D (y i))) :
    r + 1 ≤ S₁.card := by
  classical
  by_contra hlt
  have hle : S₁.card ≤ r := by omega
  obtain ⟨hfd_der, hfin_der⟩ := derivation_finrank_le_of_algebraic (C := C) S₁ hS₁
  haveI : FiniteDimensional L (Derivation C L L) := hfd_der
  let ω : Fin r → Module.Dual L (Derivation C L L) := fun i =>
    { toFun := fun d => d (z i) / z i - d (y i)
      map_add' := fun d₁ d₂ => by simp only [Derivation.add_apply, add_div]; ring
      map_smul' := fun f d => by
        simp only [Derivation.smul_apply, smul_eq_mul, RingHom.id_apply, mul_div_assoc]; ring }
  have hω_D : ∀ i : Fin r, ω i D = 0 := fun i => sub_eq_zero.mpr (hDz i)
  have hD_ne : D ≠ 0 := by
    intro h0
    have hDy0 : D (y ⟨0, hr⟩) = 0 := by rw [h0]; rfl
    exact hind.ne_zero ⟨0, hr⟩ hDy0
  let evalD : Module.Dual L (Derivation C L L) →ₗ[L] L :=
    { toFun := fun φ => φ D
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hevalD_surj : Function.Surjective evalD := by
    let bD := Module.finBasis L (Derivation C L L)
    have hex_i : ∃ i, bD.repr D i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hD_ne
      apply bD.repr.injective
      ext i; simp [hall i]
    obtain ⟨i, hi⟩ := hex_i
    let φ : Module.Dual L (Derivation C L L) := bD.coord i
    have hφ : φ D ≠ 0 := hi
    intro a
    refine ⟨(a * (φ D)⁻¹) • φ, ?_⟩
    simp [evalD, mul_assoc, inv_mul_cancel₀ hφ]
  have hrank_null := LinearMap.finrank_range_add_finrank_ker evalD
  have hrange_eq : Module.finrank L (LinearMap.range evalD) = 1 := by
    rw [LinearMap.range_eq_top.mpr hevalD_surj, finrank_top, Module.finrank_self]
  have hdual_fin : Module.finrank L (Module.Dual L (Derivation C L L)) =
      Module.finrank L (Derivation C L L) := Subspace.dual_finrank_eq
  have hker_lt : Module.finrank L (LinearMap.ker evalD) < r := by omega
  have hdep : ¬ LinearIndependent L ω := by
    intro hli
    let ωK : Fin r → LinearMap.ker evalD := fun i => ⟨ω i, hω_D i⟩
    have hliK : LinearIndependent L ωK :=
      LinearIndependent.of_comp (LinearMap.ker evalD).subtype hli
    have hcard_le := hliK.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard_le
    omega
  have hex_dep : ∃ k : ℕ, ∃ T : Finset (Fin r), T.card = k ∧
      ∃ c : Fin r → L, (∃ i ∈ T, c i ≠ 0) ∧ ∑ i ∈ T, c i • ω i = 0 := by
    rw [Fintype.linearIndependent_iff] at hdep
    push Not at hdep
    rcases hdep with ⟨c, hc_sum, i₀, hi₀⟩
    exact ⟨Finset.univ.card, Finset.univ, rfl, c, ⟨i₀, Finset.mem_univ i₀, hi₀⟩, hc_sum⟩
  set kmin := Nat.find hex_dep
  obtain ⟨T, hTcard, c, ⟨i₀, hi₀T, hci₀⟩, hsum_c⟩ := Nat.find_spec hex_dep
  have hmin : ∀ T' : Finset (Fin r), T'.card < kmin →
      ∀ f : Fin r → L, ∑ i ∈ T', f i • ω i = 0 → ∀ i ∈ T', f i = 0 := by
    intro T' hlt' f hsum' i hi
    by_contra hne
    exact Nat.find_min hex_dep hlt' ⟨T', rfl, f, ⟨i, hi, hne⟩, hsum'⟩
  let f : Fin r → L := fun i => (c i₀)⁻¹ * c i
  have hf_i0 : f i₀ = 1 := inv_mul_cancel₀ hci₀
  have hsum_f : ∑ i ∈ T, f i • ω i = 0 := by
    have h1 : (c i₀)⁻¹ • ∑ i ∈ T, c i • ω i = 0 := by rw [hsum_c, smul_zero]
    rw [Finset.smul_sum] at h1
    simpa [f, smul_smul] using h1
  have hD_omega : ∀ (i : Fin r) (d : Derivation C L L),
      D (ω i d) = ω i (lieBracket D d) := by
    intro i d
    have hzi : z i ≠ 0 := hz i
    have hDz_eq : D (z i) = D (y i) * z i := (div_eq_iff hzi).mp (hDz i)
    have hdDz : d (D (z i)) = d (D (y i)) * z i + D (y i) * d (z i) := by
      rw [hDz_eq, d.leibniz]; simp only [smul_eq_mul]; ring
    change D (d (z i) / z i - d (y i)) =
      (D (d (z i)) - d (D (z i))) / z i - (D (d (y i)) - d (D (y i)))
    rw [map_sub, derivation_div_field D hzi, hdDz, hDz_eq]
    field_simp [hzi]
    ring
  have hDf_sum : ∑ i ∈ T.erase i₀, D (f i) • ω i = 0 := by
    ext d
    have h0 : D ((∑ i ∈ T, f i • ω i) d) = 0 := by rw [hsum_f]; simp
    have h1 : (∑ i ∈ T, f i • ω i) d = ∑ i ∈ T, f i * ω i d := by
      simp [LinearMap.sum_apply]
    rw [h1, map_sum] at h0
    have h2 : ∑ i ∈ T, D (f i * ω i d) =
        (∑ i ∈ T, D (f i) * ω i d) + (∑ i ∈ T, f i * ω i (lieBracket D d)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [D.leibniz, hD_omega i d]
      simp only [smul_eq_mul]; ring
    have h3 : ∑ i ∈ T, f i * ω i (lieBracket D d) = 0 := by
      have := congr_arg (fun φ : Module.Dual L (Derivation C L L) => φ (lieBracket D d)) hsum_f
      simpa [LinearMap.sum_apply] using this
    rw [h2, h3, add_zero] at h0
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
    rw [← Finset.add_sum_erase T _ hi₀T, hf_i0, D.map_one_eq_zero, zero_mul, zero_add] at h0
    exact h0
  have hDf_zero : ∀ i ∈ T, D (f i) = 0 := by
    intro i hi
    by_cases hi0 : i = i₀
    · subst hi0; rw [hf_i0, D.map_one_eq_zero]
    · have hcard_lt : (T.erase i₀).card < kmin := by
        rw [Finset.card_erase_of_mem hi₀T, hTcard]
        have hpos : 0 < T.card := Finset.card_pos.mpr ⟨i₀, hi₀T⟩
        omega
      exact hmin (T.erase i₀) hcard_lt (fun j => D (f j)) hDf_sum i (Finset.mem_erase.mpr ⟨hi0, hi⟩)
  have hex_r : ∀ i : T, ∃ r_val : C, f i.1 = algebraMap C L r_val := fun i => (hker (f i.1)).mp (hDf_zero i.1 i.2)
  choose rc hrc using hex_r
  have hrc_i0 : rc ⟨i₀, hi₀T⟩ = 1 := by
    apply (algebraMap C L).injective
    rw [← hrc ⟨i₀, hi₀T⟩, hf_i0, map_one]
  let V : Submodule ℚ C := Submodule.span ℚ (Set.range rc)
  haveI : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (Set.finite_range rc)
  set t := Module.finrank ℚ V
  let bV : Module.Basis (Fin t) ℚ V := Module.finBasis ℚ V
  let b₀ : Fin t → C := fun j => (bV j).1
  have hb₀_ind : LinearIndependent ℚ b₀ := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hgV : ∑ j : Fin t, g j • bV j = 0 := by
      apply Subtype.ext
      simpa [b₀] using hg
    exact (Fintype.linearIndependent_iff.mp bV.linearIndependent) g hgV
  let q : T → Fin t → ℚ := fun i j => bV.repr ⟨rc i, Submodule.subset_span ⟨i, rfl⟩⟩ j
  have hrc_eq : ∀ i : T, rc i = ∑ j : Fin t, (q i j : C) * b₀ j := by
    intro i
    have h := congr_arg Subtype.val (bV.sum_repr ⟨rc i, Submodule.subset_span ⟨i, rfl⟩⟩).symm
    rw [AddSubmonoidClass.coe_finset_sum] at h
    exact h.trans (Finset.sum_congr rfl fun j _ => by simp [q, b₀, Rat.smul_def])
  let N : ℕ := ∏ i : T, ∏ j : Fin t, (q i j).den
  have hN_pos : 0 < N := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (q i j).pos
  have hN_ne : (N : C) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  let b : Fin t → C := fun j => (N : C)⁻¹ * b₀ j
  have hb_ind : LinearIndependent ℚ b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg0 : ∑ j : Fin t, g j • b₀ j = 0 := by
      have h1 : (N : C) * ∑ j : Fin t, g j • b j = 0 := by rw [hg, mul_zero]
      rw [Finset.mul_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [b, Rat.smul_def]
      field_simp [hN_ne]
    exact (Fintype.linearIndependent_iff.mp hb₀_ind) g hg0
  have hex_m : ∀ (i : T) (j : Fin t), ∃ m : ℤ, (m : C) = (q i j : C) * (N : C) := by
    intro i j
    have hdvd : (q i j).den ∣ N :=
      dvd_trans (Finset.dvd_prod_of_mem (fun j' : Fin t => (q i j').den) (Finset.mem_univ j))
        (Finset.dvd_prod_of_mem (fun i' : T => ∏ j' : Fin t, (q i' j').den) (Finset.mem_univ i))
    rcases hdvd with ⟨k, hk⟩
    refine ⟨(q i j).num * (k : ℤ), ?_⟩
    have hq_eq : (q i j : C) = ((q i j).num : C) / ((q i j).den : C) := Rat.cast_def (q i j)
    have hden_ne : ((q i j).den : C) ≠ 0 := Nat.cast_ne_zero.mpr (q i j).pos.ne'
    rw [hq_eq, hk, Nat.cast_mul]
    push_cast
    field_simp [hden_ne]
  choose m hm using hex_m
  have hrc_int : ∀ i : T, rc i = ∑ j : Fin t, (m i j : C) * b j := by
    intro i
    rw [hrc_eq i]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [b, hm i j]
    field_simp [hN_ne]
  have hex_j0 : ∃ j₀ : Fin t, m ⟨i₀, hi₀T⟩ j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 := hrc_int ⟨i₀, hi₀T⟩
    simp only [hrc_i0, hall, Int.cast_zero, zero_mul, Finset.sum_const_zero] at h0
    exact one_ne_zero h0
  obtain ⟨j₀, hmj0⟩ := hex_j0
  let W : Fin t → L := fun j => ∏ i : T, (z i.1) ^ (m i j)
  have hW_ne : ∀ j : Fin t, W j ≠ 0 := fun j =>
    Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hz i.1)
  let u : L := ∑ i : T, algebraMap C L (rc i) * y i.1
  have hrel : ∀ d : Derivation C L L,
      ∑ j : Fin t, algebraMap C L (b j) * (d (W j) / W j) = d u := by
    intro d
    have hlogW : ∀ j : Fin t, d (W j) / W j = ∑ i : T, (m i j : L) * (d (z i.1) / z i.1) := by
      intro j
      rw [derivation_prod_logDeriv d Finset.univ (fun i : T => (z i.1) ^ (m i j))
        (fun i _ => zpow_ne_zero _ (hz i.1))]
      refine Finset.sum_congr rfl fun i _ => derivation_zpow_logDeriv d (hz i.1) (m i j)
    simp_rw [hlogW, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h_inner : ∀ i : T, ∑ j : Fin t, algebraMap C L (b j) * ((m i j : L) * (d (z i.1) / z i.1)) =
        algebraMap C L (rc i) * (d (z i.1) / z i.1) := by
      intro i
      rw [hrc_int i, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmcast : algebraMap C L ((m i j : C) * b j) = (m i j : L) * algebraMap C L (b j) := by
        rw [map_mul, map_intCast]
      rw [hmcast]
      ring
    simp_rw [h_inner]
    have hdu : d u = ∑ i : T, algebraMap C L (rc i) * d (y i.1) := by
      simp only [u, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [d.leibniz, d.map_algebraMap, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
    rw [hdu, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    have hfrom_f := congr_arg (fun φ : Module.Dual L (Derivation C L L) => φ d) hsum_f
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at hfrom_f
    rw [← Finset.sum_attach T (fun i => f i * ω i d)] at hfrom_f
    rw [← hfrom_f]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hrc i]
    change algebraMap C L (rc i) * (d (z i.1) / z i.1) - algebraMap C L (rc i) * d (y i.1) =
      algebraMap C L (rc i) * (d (z i.1) / z i.1 - d (y i.1))
    ring
  have hWj0_alg : IsAlgebraic C (W j₀) :=
    residue_obstruction S hS b hb_ind W hW_ne u hrel j₀
  have hDWj0 : D (W j₀) = 0 :=
    derivation_eq_zero_of_isAlgebraic D (fun c => D.map_algebraMap c) hWj0_alg
  have hlin_comb : ∑ i : T, (m i j₀ : L) * D (y i.1) = 0 := by
    have hlog := derivation_prod_logDeriv D Finset.univ (fun i : T => (z i.1) ^ (m i j₀))
      (fun i _ => zpow_ne_zero _ (hz i.1))
    change D (W j₀) / W j₀ = _ at hlog
    rw [hDWj0, zero_div] at hlog
    rw [hlog]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [derivation_zpow_logDeriv D (hz i.1) (m i j₀), hDz i.1]
  let coeffQ : Fin r → ℚ := fun i => if h : i ∈ T then (m ⟨i, h⟩ j₀ : ℚ) else 0
  have hQsum : ∑ i : Fin r, coeffQ i • D (y i) = 0 := by
    have h1 : ∑ i : Fin r, coeffQ i • D (y i) = ∑ i ∈ T, coeffQ i • D (y i) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ T) fun i _ hi => ?_
      simp [coeffQ, hi, zero_smul]
    rw [h1, ← Finset.sum_attach T (fun i => coeffQ i • D (y i)), ← hlin_comb]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [coeffQ, dif_pos i.2, Rat.smul_def, Rat.cast_intCast]
  have hzero_i0 := (Fintype.linearIndependent_iff.mp hind) coeffQ hQsum i₀
  simp only [coeffQ, dif_pos hi₀T, Int.cast_eq_zero] at hzero_i0
  exact hmj0 hzero_i0

end DiffAxSchanuel

end MO145533Proof
end

section
open Filter Function Set
open scoped Topology
open scoped Real
open OMA.S_mo_304010

namespace OMA.StandardMap

private noncomputable def orbit (K : ℝ) (z : PhaseSpace) (j : ℕ) : PhaseSpace :=
  (standardMap K)^[j] z

private theorem orbit_succ (K : ℝ) (z : PhaseSpace) (j : ℕ) :
    orbit K z (j+1) = standardMap K (orbit K z j) := by
  rw [orbit, Function.iterate_succ_apply']
  rfl

private theorem orbit_angle_diff (K : ℝ) (z : PhaseSpace) (j : ℕ) :
    (orbit K z (j+1)).1 - (orbit K z j).1 = (orbit K z (j+1)).2 := by
  simp only [orbit_succ, standardMap]
  abel

private theorem orbit_momentum_diff (K : ℝ) (z : PhaseSpace) (j : ℕ) :
    (orbit K z (j+1)).2 - (orbit K z j).2 =
      (↑(K * (orbit K z j).1.sin) : Real.Angle) := by
  simp only [orbit_succ, standardMap]
  abel

private theorem orbit_winding (K : ℝ) (z : PhaseSpace) (j : ℕ) :
    ∃ m : ℤ, (orbit K z (j+2)).1.toReal - 2 * (orbit K z (j+1)).1.toReal +
        (orbit K z j).1.toReal =
      K * Real.sin (orbit K z (j+1)).1.toReal + (m : ℝ) * (2 * π) := by
  let a : ℕ → Real.Angle := fun n => (orbit K z n).1
  let r : ℝ := (a (j+2)).toReal - ((a (j+1)).toReal + (a (j+1)).toReal) +
    (a j).toReal - K * Real.sin (a (j+1)).toReal
  have h : (r : Real.Angle) = 0 := by
    unfold r
    simp only [Real.Angle.coe_sub, Real.Angle.coe_add, Real.Angle.coe_toReal,
      Real.Angle.sin_toReal]
    calc
      a (j+2) - (a (j+1) + a (j+1)) + a j - (↑(K * (a (j+1)).sin) : Real.Angle) =
          (a (j+2) - a (j+1)) - (a (j+1) - a j) -
            (↑(K * (a (j+1)).sin) : Real.Angle) := by abel
      _ = 0 := by
        dsimp only [a]
        rw [orbit_angle_diff K z (j+1), orbit_angle_diff K z j,
          orbit_momentum_diff K z (j+1), sub_self]
  obtain ⟨m, hm⟩ := Real.Angle.coe_eq_zero_iff.mp h
  refine ⟨m, ?_⟩
  change (a (j+2)).toReal - 2 * (a (j+1)).toReal + (a j).toReal = _
  rw [zsmul_eq_mul] at hm
  dsimp only [r] at hm
  linarith

/-- A lifted periodic orbit satisfies one real recurrence for each intermediate angle. -/
def windingSolutions (K : ℝ) (q : ℕ) (m : Fin q → ℤ) : Set (Fin (q+2) → ℝ) :=
  {x | (∀ j, |x j| ≤ π) ∧
    x ⟨q, by omega⟩ = x 0 ∧ x ⟨q+1, by omega⟩ = x 1 ∧
    ∀ j : Fin q, x ⟨j.val+2, by omega⟩ - 2 * x ⟨j.val+1, by omega⟩ + x ⟨j.val, by omega⟩ =
      K * Real.sin (x ⟨j.val+1, by omega⟩) + (m j : ℝ) * (2 * π)}

private noncomputable def angles (K : ℝ) (q : ℕ) (z : PhaseSpace) : Fin (q+2) → ℝ :=
  fun j => (orbit K z j.val).1.toReal

private theorem angles_injective (K : ℝ) (q : ℕ) : Injective (angles K q) := by
  intro z w h
  have hzero : (orbit K z 0).1 = (orbit K w 0).1 :=
    Real.Angle.toReal_injective (congrFun h 0)
  have hone : (orbit K z 1).1 = (orbit K w 1).1 :=
    Real.Angle.toReal_injective (congrFun h 1)
  have hmomentumOne : (orbit K z 1).2 = (orbit K w 1).2 := by
    rw [← orbit_angle_diff K z 0, ← orbit_angle_diff K w 0, hzero, hone]
  have hmomentumZero : (orbit K z 0).2 = (orbit K w 0).2 := by
    have hz := orbit_momentum_diff K z 0
    have hw := orbit_momentum_diff K w 0
    rw [hzero, hmomentumOne] at hz
    simpa using congrArg (fun t : Real.Angle => (orbit K w 1).2 - t) (hz.trans hw.symm)
  exact Prod.ext hzero hmomentumZero

private theorem angles_periodic (K : ℝ) (q : ℕ) (z : PhaseSpace)
    (h : orbit K z q = z) : ∃ m : Fin q → ℤ, angles K q z ∈ windingSolutions K q m := by
  choose m hm using orbit_winding K z
  refine ⟨fun j => m j.val, ?_⟩
  have hs : orbit K z (q+1) = orbit K z 1 := by
    rw [orbit_succ K z q, h, orbit_succ K z 0]
    rfl
  refine ⟨fun _ => Real.Angle.abs_toReal_le_pi _, ?_, ?_, fun j => hm j.val⟩
  · change (orbit K z q).1.toReal = (orbit K z 0).1.toReal
    rw [h]
    rfl
  · change (orbit K z (q+1)).1.toReal = (orbit K z 1).1.toReal
    rw [hs]

private theorem winding_bounded {K : ℝ} {q : ℕ} {m : Fin q → ℤ} {x : Fin (q+2) → ℝ}
    (hx : x ∈ windingSolutions K q m) (j : Fin q) :
    |(m j : ℝ)| ≤ (4 * π + |K|) / (2 * π) := by
  have hpi : 0 < 2 * π := by positivity
  have hkick : |K * Real.sin (x ⟨j.val+1, by omega⟩)| ≤ |K| := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg K)
  have ha := abs_le.mp (hx.1 ⟨j.val+2, by omega⟩)
  have hb := abs_le.mp (hx.1 ⟨j.val+1, by omega⟩)
  have hc := abs_le.mp (hx.1 ⟨j.val, by omega⟩)
  have hd := abs_le.mp hkick
  have he := hx.2.2.2 j
  apply (le_div_iff₀ hpi).2
  rw [← abs_of_pos hpi, ← abs_mul]
  exact abs_le.mpr ⟨by linarith [ha.1, hb.2, hc.1, hd.2],
    by linarith [ha.2, hb.1, hc.2, hd.1]⟩

/-- It suffices to prove finiteness of the lifted solutions for a fixed winding vector. -/
theorem disproof_of_winding_finite
    (h : ∀ K : ℝ, K ≠ 0 → ∀ q : ℕ, 0 < q → ∀ m : Fin q → ℤ,
      (windingSolutions K q m).Finite) : ¬ (type_of% @OMA.S_mo_304010.main) := by
  rintro ⟨K, q, hK, hq, hinf⟩
  let B : ℤ := ⌈(4 * π + |K|) / (2 * π)⌉
  let S : Set (Fin q → ℤ) := {m | ∀ j, m j ∈ Set.Icc (-B) B}
  have hS : S.Finite := Set.Finite.pi' (fun _ => Set.finite_Icc (-B) B)
  have hu : (⋃ m ∈ S, windingSolutions K q m).Finite :=
    hS.biUnion (fun m _ => h K hK q hq m)
  apply hinf.not_finite
  apply (hu.preimage (angles_injective K q).injOn).subset
  intro z hz
  change Function.minimalPeriod (standardMap K) z = q at hz
  have hperiod := Function.isPeriodicPt_minimalPeriod (standardMap K) z
  rw [hz] at hperiod
  obtain ⟨m, hm⟩ := angles_periodic K q z hperiod
  have hmS : m ∈ S := by
    intro j
    have hb : |(m j : ℝ)| ≤ (B : ℝ) := (winding_bounded hm j).trans (Int.le_ceil _)
    have hb' := abs_le.mp hb
    exact ⟨by exact_mod_cast hb'.1, by exact_mod_cast hb'.2⟩
  exact Set.mem_iUnion₂.mpr ⟨m, hmS, hm⟩

/-- Analytic curve selection for the lifted orbit system. -/
def HasWindingCurveSelection : Prop :=
  ∀ (K : ℝ) (q : ℕ) (m : Fin q → ℤ), (windingSolutions K q m).Infinite →
    ∃ x : ℝ → Fin (q+2) → ℝ,
      (∀ j, AnalyticAt ℝ (fun t => x t j) 0) ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), x t ∈ windingSolutions K q m) ∧
      ¬ (∀ᶠ t in 𝓝[>] (0 : ℝ), x t = x 0)

/-- The differential Ax theorem rules out nonconstant analytic germs of lifted orbits. -/
def HasNoWindingCurves : Prop :=
  ∀ (K : ℝ) (q : ℕ) (m : Fin q → ℤ), K ≠ 0 → 0 < q →
    ∀ x : ℝ → Fin (q+2) → ℝ, (∀ j, AnalyticAt ℝ (fun t => x t j) 0) →
      (∀ᶠ t in 𝓝[>] (0 : ℝ), x t ∈ windingSolutions K q m) →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), x t = x 0

/-- The standard map disproof reduces to analytic curve selection and germ rigidity. -/
theorem disproof_of_analytic_inputs (hselect : HasWindingCurveSelection)
    (hrigid : HasNoWindingCurves) : ¬ (type_of% @OMA.S_mo_304010.main) := by
  apply disproof_of_winding_finite
  intro K hK q hq m
  by_contra hfinite
  obtain ⟨x, ha, hstay, hnonconstant⟩ := hselect K q m hfinite
  exact hnonconstant (hrigid K q m hK hq x ha hstay)

end OMA.StandardMap
end

section
open scoped Real

namespace OMA.StandardMap

/-- Lifted angle recurrence with prescribed integer winding at each step. -/
noncomputable def liftedAngle (K : ℝ) (wind : ℕ → ℤ) (a b : ℝ) : ℕ → ℝ
  | 0 => a
  | 1 => b
  | j+2 => 2 * liftedAngle K wind a b (j+1) - liftedAngle K wind a b j +
      K * Real.sin (liftedAngle K wind a b (j+1)) + (wind j : ℝ) * (2 * π)

private theorem liftedAngle_coe (K θ : ℝ) (wind : ℕ → ℤ) (hs : Real.sin θ = 0) :
    ∀ j, (↑(liftedAngle K wind θ θ j) : Real.Angle) = ↑θ
  | 0 => rfl
  | 1 => rfl
  | j+2 => by
    have hs' : Real.sin (liftedAngle K wind θ θ (j+1)) = 0 := by
      rw [← Real.Angle.sin_coe, liftedAngle_coe K θ wind hs (j+1), Real.Angle.sin_coe, hs]
    have hw : (↑((wind j : ℝ) * (2 * π)) : Real.Angle) = 0 := by
      exact Real.Angle.coe_eq_zero_iff.mpr ⟨wind j, by rw [zsmul_eq_mul]⟩
    rw [liftedAngle, hs', mul_zero, add_zero, two_mul, Real.Angle.coe_add,
      Real.Angle.coe_sub, Real.Angle.coe_add, hw, add_zero,
      liftedAngle_coe K θ wind hs (j+1), liftedAngle_coe K θ wind hs j, add_sub_cancel_right]

private def variation (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | j+2 => c * variation c (j+1) - variation c j

private theorem variation_increases {c : ℝ} (hc : 2 ≤ c) :
    ∀ j, 0 ≤ variation c j ∧ variation c j < variation c (j+1)
  | 0 => by simp [variation]
  | j+1 => by
    obtain ⟨hn, hi⟩ := variation_increases hc j
    have hn' : 0 ≤ variation c (j+1) := hn.trans hi.le
    have hp := mul_nonneg (sub_nonneg.mpr hc) hn'
    refine ⟨hn', ?_⟩
    rw [variation]
    nlinarith

private theorem liftedAngle_hasDerivAt (K θ : ℝ) (wind : ℕ → ℤ) (hs : Real.sin θ = 0) :
    ∀ j, HasDerivAt (fun b => liftedAngle K wind θ b j)
      (variation (2 + K * Real.cos θ) j) θ
  | 0 => by simpa [liftedAngle, variation] using hasDerivAt_const θ θ
  | 1 => by exact hasDerivAt_id θ
  | j+2 => by
    have hnext := liftedAngle_hasDerivAt K θ wind hs (j+1)
    have hprev := liftedAngle_hasDerivAt K θ wind hs j
    have hc : Real.cos (liftedAngle K wind θ θ (j+1)) = Real.cos θ := by
      rw [← Real.Angle.cos_coe, liftedAngle_coe K θ wind hs (j+1), Real.Angle.cos_coe]
    have hdiff := (((hnext.const_mul 2).sub hprev).add (hnext.sin.const_mul K)).add_const
      ((wind j : ℝ) * (2 * π))
    have hd : variation (2 + K * Real.cos θ) (j+2) =
        2 * variation (2 + K * Real.cos θ) (j+1) - variation (2 + K * Real.cos θ) j +
        K * (Real.cos (liftedAngle K wind θ θ (j+1)) * variation (2 + K * Real.cos θ) (j+1)) := by
      rw [variation, hc]
      ring
    rw [hd]
    simp only [liftedAngle.eq_3]
    exact hdiff

/-- A lifted endpoint equation is never identically zero for a nonzero kick. -/
theorem lifted_endpoint_not_identically_zero (K : ℝ) (wind : ℕ → ℤ)
    (q : ℕ) (hq : 0 < q) : ∃ a b, liftedAngle K wind a b q ≠ a := by
  have hseed : ∃ θ, Real.sin θ = 0 ∧ 0 ≤ K * Real.cos θ := by
    by_cases h : 0 ≤ K
    · exact ⟨0, by simp, by simpa⟩
    · exact ⟨π, Real.sin_pi, by simpa using (neg_nonneg.mpr (le_of_not_ge h))⟩
  obtain ⟨θ, hsin, hcos⟩ := hseed
  have hc : 2 ≤ 2 + K * Real.cos θ := le_add_of_nonneg_right hcos
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  have hg := (liftedAngle_hasDerivAt K θ wind hsin (j+1)).sub_const θ
  have hp : 0 < variation (2 + K * Real.cos θ) (j+1) :=
    (variation_increases hc j).1.trans_lt (variation_increases hc j).2
  by_contra! hevery
  have hz : (fun (b : ℝ) => liftedAngle K wind θ b (j+1) - θ) = fun _ => 0 :=
    funext (fun b => sub_eq_zero.mpr (hevery θ b))
  rw [hz] at hg
  exact hp.ne' (hg.unique (hasDerivAt_const θ 0))

/-- Lifted angles are real analytic in their first two coordinates. -/
theorem liftedAngle_analyticAt (K : ℝ) (wind : ℕ → ℤ) (p : ℝ × ℝ) :
    ∀ j, AnalyticAt ℝ (fun v : ℝ × ℝ => liftedAngle K wind v.1 v.2 j) p
  | 0 => analyticAt_fst
  | 1 => analyticAt_snd
  | j+2 => by
    have ha := liftedAngle_analyticAt K wind p (j+1)
    have hb := liftedAngle_analyticAt K wind p j
    have hs := Real.analyticAt_sin.comp (f := fun v : ℝ × ℝ => liftedAngle K wind v.1 v.2 (j+1)) ha
    exact (((analyticAt_const.mul ha).sub hb).add (analyticAt_const.mul hs)).add analyticAt_const

/-- The two end constraints are the zero set of a nonconstant analytic function on the plane. -/
noncomputable def endpointLevel (K : ℝ) (q : ℕ) (wind : ℕ → ℤ) (p : ℝ × ℝ) : ℝ :=
  (liftedAngle K wind p.1 p.2 q - p.1)^2 +
    (liftedAngle K wind p.1 p.2 (q+1) - p.2)^2

lemma endpointLevel_analyticAt (K : ℝ) (q : ℕ) (wind : ℕ → ℤ) (p : ℝ × ℝ) :
    AnalyticAt ℝ (endpointLevel K q wind) p :=
  (((liftedAngle_analyticAt K wind p q).sub analyticAt_fst).pow 2).add
    (((liftedAngle_analyticAt K wind p (q+1)).sub analyticAt_snd).pow 2)

lemma endpointLevel_ne_zero (K : ℝ) (q : ℕ) (hq : q ≠ 0) (wind : ℕ → ℤ) :
    ∃ p, endpointLevel K q wind p ≠ 0 := by
  obtain ⟨a, b, hab⟩ := lifted_endpoint_not_identically_zero K wind q (Nat.pos_of_ne_zero hq)
  refine ⟨(a,b), ne_of_gt ?_⟩
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hab)) (sq_nonneg _)

end OMA.StandardMap
end

section
open Function Set Filter
open scoped Real Topology

namespace OMA.StandardMap

def extendedWind {q : ℕ} (m : Fin q → ℤ) (j : ℕ) : ℤ :=
  if h : 0 < q then m ⟨j % q, Nat.mod_lt _ h⟩ else 0

lemma extendedWind_add_period {q : ℕ} (m : Fin q → ℤ) (j : ℕ) :
    extendedWind m (j+q) = extendedWind m j := by
  simp only [extendedWind, Nat.add_mod_right]

private theorem liftedAngle_eq {K : ℝ} {q : ℕ} {m : Fin q → ℤ} {x : Fin (q+2) → ℝ}
    (hx : x ∈ windingSolutions K q m) : ∀ (j : ℕ) (hj : j < q+2),
      liftedAngle K (extendedWind m) (x 0) (x 1) j = x ⟨j,hj⟩
  | 0, _ => rfl
  | 1, _ => rfl
  | j+2, hj => by
    have hjq : j < q := by omega
    have hq : 0 < q := by omega
    have hfin : (⟨j % q, Nat.mod_lt _ hq⟩ : Fin q) = ⟨j,hjq⟩ := Fin.ext (Nat.mod_eq_of_lt hjq)
    rw [liftedAngle, liftedAngle_eq hx j (by omega), liftedAngle_eq hx (j+1) (by omega),
      extendedWind, dif_pos hq, hfin]
    have he := hx.2.2.2 ⟨j,hjq⟩
    dsimp only at he
    linarith

private lemma endpointLevel_eq_zero {K : ℝ} {q : ℕ} {m : Fin q → ℤ}
    {x : Fin (q+2) → ℝ} (hx : x ∈ windingSolutions K q m) :
    endpointLevel K q (extendedWind m) (x 0, x 1) = 0 := by
  simp only [endpointLevel]
  rw [liftedAngle_eq hx q (by omega), liftedAngle_eq hx (q+1) (by omega), hx.2.1, hx.2.2.1]
  ring

/-- The only curve selection needed is for a single real analytic plane level set. -/
def HasPlaneCurveSelection : Prop :=
  ∀ (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ), AnalyticAt ℝ F z →
    (¬ F =ᶠ[𝓝 z] fun _ => F z) →
    z ∈ closure ({p | F p = F z} \ {z}) →
    ∃ γ : ℝ → ℝ × ℝ, AnalyticAt ℝ γ 0 ∧ γ 0 = z ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), F (γ t) = F z ∧ γ t ≠ z

/-- Rigidity of analytic seed arcs satisfying the two endpoint conditions. -/
def HasEndpointRigidity : Prop :=
  ∀ (K : ℝ) (q : ℕ) (m : Fin q → ℤ), K ≠ 0 → 0 < q →
    ∀ γ : ℝ → ℝ × ℝ, AnalyticAt ℝ γ 0 →
      (∀ᶠ t in 𝓝[>] (0 : ℝ), endpointLevel K q (extendedWind m) (γ t) = 0) →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t = γ 0

/-- Plane curve selection and endpoint rigidity suffice for the exact disproof. -/
theorem disproof_of_plane_inputs (hselect : HasPlaneCurveSelection) (hrigid : HasEndpointRigidity) :
    ¬ (type_of% @OMA.S_mo_304010.main) := by
  apply disproof_of_winding_finite
  intro K hK q hq m
  by_contra hinf
  let seeds : (Fin (q+2) → ℝ) → ℝ × ℝ := fun x => (x 0, x 1)
  let S := seeds '' windingSolutions K q m
  have hi : Set.InjOn seeds (windingSolutions K q m) := by
    intro x hx y hy hxy
    have h0 : x 0 = y 0 := congrArg Prod.fst hxy
    have h1 : x 1 = y 1 := congrArg Prod.snd hxy
    funext j
    rw [← liftedAngle_eq hx j.val j.isLt, ← liftedAngle_eq hy j.val j.isLt, h0, h1]
  have hS : S.Infinite := Set.Infinite.image hi hinf
  have hcompact : IsCompact (Icc (-π) π ×ˢ Icc (-π) π) := isCompact_Icc.prod isCompact_Icc
  have hsub : S ⊆ Icc (-π) π ×ˢ Icc (-π) π := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨abs_le.mp (hx.1 0), abs_le.mp (hx.1 1)⟩
  obtain ⟨z, _, hz⟩ := hS.exists_accPt_of_subset_isCompact hcompact hsub
  let F := endpointLevel K q (extendedWind m)
  have hzero : S ⊆ {p | F p = 0} := by
    rintro _ ⟨x, hx, rfl⟩
    exact endpointLevel_eq_zero hx
  have hF : ∀ p, AnalyticAt ℝ F p := endpointLevel_analyticAt K q (extendedWind m)
  have hzcl : z ∈ closure (S \ {z}) := by
    rw [mem_closure_ne_iff_frequently_within]
    exact accPt_iff_frequently_nhdsNE.mp hz
  have hclosed : IsClosed {p | F p = 0} :=
    isClosed_eq (continuous_iff_continuousAt.mpr fun p => (hF p).continuousAt) continuous_const
  have hzF : F z = 0 := closure_minimal (fun _ hp => hzero hp.1) hclosed hzcl
  have hn : ¬ F =ᶠ[𝓝 z] fun _ => F z := by
    intro heq
    have hglobal : F = fun _ => 0 := by
      apply AnalyticOnNhd.eq_of_eventuallyEq (fun p _ => hF p) (fun _ _ => analyticAt_const)
      simpa only [hzF] using heq
    obtain ⟨p,hp⟩ := endpointLevel_ne_zero K q hq.ne' (extendedWind m)
    exact hp (congrFun hglobal p)
  have hzsub : S \ {z} ⊆ {p | F p = F z} \ {z} := by
    intro p hp
    exact ⟨(hzero hp.1).trans hzF.symm, hp.2⟩
  have hzacc : z ∈ closure ({p | F p = F z} \ {z}) := closure_mono hzsub hzcl
  obtain ⟨γ, hγ, hγz, hlevels⟩ := hselect F z (hF z) hn hzacc
  have hconst := hrigid K q m hK hq γ hγ (hlevels.mono (fun _ ht => ht.1.trans hzF))
  have hfalse : ∀ᶠ t in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [hconst,hlevels] with t ht hs
    exact hs.2 (ht.trans hγz)
  obtain ⟨_, h⟩ := hfalse.exists
  exact h

end OMA.StandardMap
end

section
open Filter Function Set
open scoped Topology

namespace OMA.StandardMap

/-- A partial derivative in the second variable of a plane function. -/
noncomputable def partialSecond (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ F p (0, 1)

private theorem partialSecond_analyticAt {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : AnalyticAt ℝ F p) : AnalyticAt ℝ (partialSecond F) p := by
  exact ((ContinuousLinearMap.apply ℝ ℝ ((0,1) : ℝ × ℝ)).analyticAt (fderiv ℝ F p)).comp
    (f := fderiv ℝ F) hF.fderiv

private theorem partialSecond_iterate_analyticAt {F : ℝ × ℝ → ℝ}
    (hF : ∀ p, AnalyticAt ℝ F p) (k : ℕ) (p : ℝ × ℝ) :
    AnalyticAt ℝ (partialSecond^[k] F) p := by
  induction k with
  | zero => exact hF p
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact partialSecond_analyticAt ih

private theorem hasDerivAt_slice {F : ℝ × ℝ → ℝ} {a b : ℝ}
    (hF : AnalyticAt ℝ F (a,b)) :
    HasDerivAt (fun u => F (a,u)) (partialSecond F (a,b)) b := by
  have hin : HasDerivAt (fun u : ℝ => (a,u)) (0,1) b :=
    (hasDerivAt_const b a).prodMk (hasDerivAt_id b)
  exact hF.differentiableAt.hasFDerivAt.comp_hasDerivAt b hin

private theorem partialSecond_iterate_eq_iteratedDeriv {F : ℝ × ℝ → ℝ}
    (hF : ∀ p, AnalyticAt ℝ F p) (k : ℕ) (a : ℝ) :
    (fun b => (partialSecond^[k] F) (a,b)) = iteratedDeriv k (fun u => F (a,u)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ← ih]
    funext b
    rw [Function.iterate_succ_apply']
    exact (hasDerivAt_slice (partialSecond_iterate_analyticAt hF k (a,b))).deriv.symm

/-- A nonzero analytic plane function cannot be transversely flat along an arc
whose first coordinate is a nonconstant germ. -/
theorem exists_nonzero_transverse_derivative {F : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ}
    (hF : ∀ p, AnalyticAt ℝ F p) (hne : ∃ p, F p ≠ 0) (hγ : AnalyticAt ℝ γ 0)
    (hnc : ¬ (∀ᶠ t in 𝓝 (0 : ℝ), (γ t).1 = (γ 0).1)) :
    ∃ k, ¬ (∀ᶠ t in 𝓝 (0 : ℝ), (partialSecond^[k] F) (γ t) = 0) := by
  by_contra! hflat
  obtain ⟨r, hr, ha⟩ := hγ.exists_ball_analyticOnNhd
  have h0 : (0 : ℝ) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  have hball : ∀ k, EqOn (fun t => (partialSecond^[k] F) (γ t)) 0 (Metric.ball 0 r) := by
    intro k
    have hG : AnalyticOnNhd ℝ (fun t => (partialSecond^[k] F) (γ t)) (Metric.ball 0 r) :=
      fun t ht => (partialSecond_iterate_analyticAt hF k (γ t)).comp (ha t ht)
    exact hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball _ _).isPreconnected h0 (hflat k)
  obtain ⟨p,hp⟩ := hne
  let g : ℝ → ℝ := fun s => F (s,p.2)
  have hg : AnalyticOnNhd ℝ g univ := by
    intro s _
    exact (hF (s,p.2)).comp (f := fun t : ℝ => (t,p.2)) (analyticAt_id.prod analyticAt_const)
  have hflatSlice (t : ℝ) (ht : t ∈ Metric.ball 0 r) : g (γ t).1 = 0 := by
    let f : ℝ → ℝ := fun u => F ((γ t).1,u)
    have hf : AnalyticOnNhd ℝ f univ := by
      intro u _
      exact (hF ((γ t).1,u)).comp (f := fun v : ℝ => ((γ t).1,v)) (analyticAt_const.prod analyticAt_id)
    have hfo : analyticOrderAt f (γ t).2 = ⊤ := by
      apply top_unique
      apply ENat.forall_natCast_le_iff_le.mp
      intro n _
      apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf (γ t).2 trivial)).2
      intro k _
      rw [← partialSecond_iterate_eq_iteratedDeriv hF k (γ t).1]
      exact hball k ht
    have hfe := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ (γ t).2) (analyticOrderAt_eq_top.mp hfo)
    exact hfe (mem_univ p.2)
  have hb : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Metric.ball 0 r := Metric.ball_mem_nhds 0 hr
  have hlocal : ∀ᶠ t in 𝓝 (0 : ℝ), g (γ t).1 = 0 := hb.mono hflatSlice
  have hgnonzero : ¬ (∀ᶠ s in 𝓝 (γ 0).1, g s = 0) := by
    intro hgzero
    have hglobal := hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ (γ 0).1) hgzero
    exact hp (hglobal (mem_univ p.1))
  have hisolated := (hg (γ 0).1 trivial).eventually_eq_zero_or_eventually_ne_zero.resolve_left hgnonzero
  have hisolated' := eventually_nhdsWithin_iff.mp hisolated
  have hcont : Tendsto (fun t => (γ t).1) (𝓝 (0 : ℝ)) (𝓝 (γ 0).1) :=
    hγ.continuousAt.fst.tendsto
  apply hnc
  filter_upwards [hlocal, hcont.eventually hisolated'] with t ht hi
  by_contra hneq
  exact hi hneq ht

end OMA.StandardMap
end

section
open Function Set
open scoped Real

namespace OMA.StandardMap

abbrev PlaneFunction := ℝ × ℝ → ℝ

noncomputable def directionDerivative (v : ℝ × ℝ) (f : PlaneFunction) : PlaneFunction :=
  fun p => fderiv ℝ f p v

private theorem direction_add (v : ℝ × ℝ) {f g : PlaneFunction}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    directionDerivative v (f+g) = directionDerivative v f + directionDerivative v g := by
  funext p
  simp [directionDerivative, fderiv_add (hf p) (hg p)]

private theorem direction_sub (v : ℝ × ℝ) {f g : PlaneFunction}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    directionDerivative v (f-g) = directionDerivative v f - directionDerivative v g := by
  funext p
  simp [directionDerivative, fderiv_sub (hf p) (hg p)]

private theorem direction_mul (v : ℝ × ℝ) {f g : PlaneFunction}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    directionDerivative v (f*g) = f * directionDerivative v g + g * directionDerivative v f := by
  funext p
  simp [directionDerivative, fderiv_mul (hf p) (hg p)]

private theorem direction_const (v : ℝ × ℝ) (c : ℝ) :
    directionDerivative v (fun _ => c) = 0 := by
  funext p
  simp [directionDerivative]

private theorem direction_sin (v : ℝ × ℝ) {f : PlaneFunction} (hf : Differentiable ℝ f) :
    directionDerivative v (Real.sin ∘ f) = (Real.cos ∘ f) * directionDerivative v f := by
  funext p
  have he := (Real.hasDerivAt_sin (f p)).comp_hasFDerivAt p (hf p).hasFDerivAt
  simp [directionDerivative, he.fderiv]

private theorem direction_cos (v : ℝ × ℝ) {f : PlaneFunction} (hf : Differentiable ℝ f) :
    directionDerivative v (Real.cos ∘ f) = -(Real.sin ∘ f) * directionDerivative v f := by
  funext p
  have he := (Real.hasDerivAt_cos (f p)).comp_hasFDerivAt p (hf p).hasFDerivAt
  simp [directionDerivative, he.fderiv]

noncomputable def angleSignal (K : ℝ) (wind : ℕ → ℤ) (j : ℕ) : PlaneFunction :=
  fun p => liftedAngle K wind p.1 p.2 j

private theorem angleSignal_diff (K : ℝ) (wind : ℕ → ℤ) (j : ℕ) :
    Differentiable ℝ (angleSignal K wind j) :=
  fun p => (liftedAngle_analyticAt K wind p j).differentiableAt

noncomputable def trigonometricGenerators (K : ℝ) (wind : ℕ → ℤ) : Set PlaneFunction :=
  {Prod.fst, Prod.snd} ∪ (range fun j => Real.sin ∘ angleSignal K wind j) ∪
    (range fun j => Real.cos ∘ angleSignal K wind j)

noncomputable def trigonometricAlgebra (K : ℝ) (wind : ℕ → ℤ) : Subalgebra ℝ PlaneFunction :=
  Algebra.adjoin ℝ (trigonometricGenerators K wind)

private theorem fst_mem_trigonometricAlgebra (K : ℝ) (wind : ℕ → ℤ) :
    Prod.fst ∈ trigonometricAlgebra K wind := Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl rfl)))

private theorem snd_mem_trigonometricAlgebra (K : ℝ) (wind : ℕ → ℤ) :
    Prod.snd ∈ trigonometricAlgebra K wind := Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr rfl)))

private theorem sin_mem_trigonometricAlgebra (K : ℝ) (wind : ℕ → ℤ) (j : ℕ) :
    Real.sin ∘ angleSignal K wind j ∈ trigonometricAlgebra K wind :=
  Algebra.subset_adjoin (Or.inl (Or.inr (mem_range_self j)))

private theorem cos_mem_trigonometricAlgebra (K : ℝ) (wind : ℕ → ℤ) (j : ℕ) :
    Real.cos ∘ angleSignal K wind j ∈ trigonometricAlgebra K wind :=
  Algebra.subset_adjoin (Or.inr (mem_range_self j))

private theorem angleSignal_succ_succ (K : ℝ) (wind : ℕ → ℤ) (j : ℕ) :
    angleSignal K wind (j+2) =
      (fun _ => 2) * angleSignal K wind (j+1) - angleSignal K wind j +
      (fun _ => K) * (Real.sin ∘ angleSignal K wind (j+1)) +
      (fun _ => (wind j : ℝ) * (2 * π)) := by
  funext p
  exact liftedAngle.eq_3 K wind p.1 p.2 j

lemma angleSignal_mem_trigonometricAlgebra (K : ℝ) (wind : ℕ → ℤ) :
    ∀ j, angleSignal K wind j ∈ trigonometricAlgebra K wind
  | 0 => fst_mem_trigonometricAlgebra K wind
  | 1 => snd_mem_trigonometricAlgebra K wind
  | j+2 => by
    rw [angleSignal_succ_succ]
    let A := trigonometricAlgebra K wind
    exact A.add_mem (A.add_mem
      (A.sub_mem (A.mul_mem (A.algebraMap_mem 2) (angleSignal_mem_trigonometricAlgebra K wind (j+1)))
        (angleSignal_mem_trigonometricAlgebra K wind j))
      (A.mul_mem (A.algebraMap_mem K) (sin_mem_trigonometricAlgebra K wind (j+1))))
      (A.algebraMap_mem _)

private theorem direction_fst (v : ℝ × ℝ) : directionDerivative v Prod.fst = fun _ => v.1 := by
  funext p
  simp [directionDerivative, fderiv_fst]

private theorem direction_snd (v : ℝ × ℝ) : directionDerivative v Prod.snd = fun _ => v.2 := by
  funext p
  simp [directionDerivative, fderiv_snd]

private theorem angleSignal_direction_mem (K : ℝ) (wind : ℕ → ℤ) (v : ℝ × ℝ) :
    ∀ j, directionDerivative v (angleSignal K wind j) ∈ trigonometricAlgebra K wind
  | 0 => by
    change directionDerivative v Prod.fst ∈ _
    rw [direction_fst]
    exact (trigonometricAlgebra K wind).algebraMap_mem _
  | 1 => by
    change directionDerivative v Prod.snd ∈ _
    rw [direction_snd]
    exact (trigonometricAlgebra K wind).algebraMap_mem _
  | j+2 => by
    rw [angleSignal_succ_succ]
    have hnext := angleSignal_diff K wind (j+1)
    have hprev := angleSignal_diff K wind j
    have hsin : Differentiable ℝ (Real.sin ∘ angleSignal K wind (j+1)) :=
      Real.differentiable_sin.comp hnext
    have ha : Differentiable ℝ ((fun (_ : ℝ × ℝ) => (2 : ℝ)) * angleSignal K wind (j+1)) :=
      (differentiable_const (2 : ℝ)).mul hnext
    have hb : Differentiable ℝ ((fun (_ : ℝ × ℝ) => K) * (Real.sin ∘ angleSignal K wind (j+1))) :=
      (differentiable_const K).mul hsin
    rw [direction_add v ((ha.sub hprev).add hb) (differentiable_const _),
      direction_add v (ha.sub hprev) hb, direction_sub v ha hprev,
      direction_mul v (differentiable_const _) hnext, direction_mul v (differentiable_const _) hsin,
      direction_sin v hnext, direction_const, direction_const, direction_const]
    simp only [mul_zero, add_zero]
    let A := trigonometricAlgebra K wind
    exact A.add_mem (A.sub_mem (A.mul_mem (A.algebraMap_mem 2)
      (angleSignal_direction_mem K wind v (j+1))) (angleSignal_direction_mem K wind v j))
      (A.mul_mem (A.algebraMap_mem K) (A.mul_mem (cos_mem_trigonometricAlgebra K wind (j+1))
        (angleSignal_direction_mem K wind v (j+1))))

/-- Arbitrary iterated plane derivatives stay in the algebra generated by the angle
coordinates and their sines and cosines. -/
theorem trigonometricAlgebra_direction_closed (K : ℝ) (wind : ℕ → ℤ) (v : ℝ × ℝ)
    {f : PlaneFunction} (hf : f ∈ trigonometricAlgebra K wind) :
    Differentiable ℝ f ∧ directionDerivative v f ∈ trigonometricAlgebra K wind := by
  let A := trigonometricAlgebra K wind
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with (⟨rfl | rfl⟩ | ⟨j,rfl⟩) | ⟨j,rfl⟩
    · exact ⟨differentiable_fst, angleSignal_direction_mem K wind v 0⟩
    · exact ⟨differentiable_snd, angleSignal_direction_mem K wind v 1⟩
    · rw [direction_sin v (angleSignal_diff K wind j)]
      exact ⟨Real.differentiable_sin.comp (angleSignal_diff K wind j),
        A.mul_mem (cos_mem_trigonometricAlgebra K wind j) (angleSignal_direction_mem K wind v j)⟩
    · rw [direction_cos v (angleSignal_diff K wind j)]
      exact ⟨Real.differentiable_cos.comp (angleSignal_diff K wind j),
        A.mul_mem (A.neg_mem (sin_mem_trigonometricAlgebra K wind j))
          (angleSignal_direction_mem K wind v j)⟩
  | algebraMap c =>
    change Differentiable ℝ (fun _ : ℝ × ℝ => c) ∧ directionDerivative v (fun _ => c) ∈ A
    rw [direction_const]
    exact ⟨differentiable_const _,A.zero_mem⟩
  | add f g hf hg ihf ihg =>
    rw [direction_add v ihf.1 ihg.1]
    exact ⟨ihf.1.add ihg.1,A.add_mem ihf.2 ihg.2⟩
  | mul f g hf hg ihf ihg =>
    rw [direction_mul v ihf.1 ihg.1]
    exact ⟨ihf.1.mul ihg.1, A.add_mem (A.mul_mem hf ihg.2) (A.mul_mem hg ihf.2)⟩

end OMA.StandardMap
end

section
open scoped Topology
open Filter MO145533Proof

namespace OMA.StandardMap.Taylor

noncomputable def borelPS (x₀ : ℝ) (f : ℝ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k => iteratedDeriv k f x₀ / (k.factorial : ℂ)

noncomputable def borel (x₀ : ℝ) (f : ℝ → ℂ) : LaurentSeries ℂ :=
  HahnSeries.ofPowerSeries ℤ ℂ (borelPS x₀ f)

lemma borelPS_coeff (x₀ : ℝ) (f : ℝ → ℂ) (k : ℕ) :
    PowerSeries.coeff k (borelPS x₀ f) = iteratedDeriv k f x₀ / (k.factorial : ℂ) := by
  simp [borelPS]

lemma borel_coeff_zero (x₀ : ℝ) (f : ℝ → ℂ) :
    (borel x₀ f).coeff 0 = f x₀ := by
  change (HahnSeries.ofPowerSeries ℤ ℂ (borelPS x₀ f)).coeff ((0 : ℕ) : ℤ) = f x₀
  rw [HahnSeries.ofPowerSeries_apply_coeff, borelPS_coeff]
  simp

lemma iteratedDeriv_const_succ (m : ℕ) (c : ℂ) (x₀ : ℝ) :
    iteratedDeriv (m + 1) (fun _ : ℝ => c) x₀ = 0 := by
  rw [iteratedDeriv_succ']
  have hd : deriv (fun _ : ℝ => c) = fun _ => (0 : ℂ) := by ext x; exact deriv_const x c
  rw [hd]
  clear hd
  induction m with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ']
    have hd0 : deriv (fun _ : ℝ => (0 : ℂ)) = fun _ => (0 : ℂ) := by ext x; exact deriv_const x 0
    rw [hd0]
    exact ih

lemma borel_add {x₀ : ℝ} {f g : ℝ → ℂ}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x₀) (hg : ContDiffAt ℝ (⊤ : ℕ∞) g x₀) :
    borel x₀ (fun x => f x + g x) = borel x₀ f + borel x₀ g := by
  rw [borel, borel, borel, ← map_add]
  congr 1
  ext k
  rw [map_add, borelPS_coeff, borelPS_coeff, borelPS_coeff]
  have h := iteratedDeriv_add (n := k) (x := x₀)
    (hf.of_le (WithTop.coe_le_coe.mpr le_top)) (hg.of_le (WithTop.coe_le_coe.mpr le_top))
  change iteratedDeriv k (f + g) x₀ / (k.factorial : ℂ) = _
  rw [h, add_div]

lemma borel_sub {x₀ : ℝ} {f g : ℝ → ℂ}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x₀) (hg : ContDiffAt ℝ (⊤ : ℕ∞) g x₀) :
    borel x₀ (fun x => f x - g x) = borel x₀ f - borel x₀ g := by
  rw [borel, borel, borel, ← map_sub]
  congr 1
  ext k
  rw [map_sub, borelPS_coeff, borelPS_coeff, borelPS_coeff]
  have h := iteratedDeriv_sub (n := k) (x := x₀)
    (hf.of_le (WithTop.coe_le_coe.mpr le_top)) (hg.of_le (WithTop.coe_le_coe.mpr le_top))
  change iteratedDeriv k (f - g) x₀ / (k.factorial : ℂ) = _
  rw [h, sub_div]

lemma borelPS_const (x₀ : ℝ) (c : ℂ) :
    borelPS x₀ (fun _ => c) = PowerSeries.C c := by
  ext k
  rw [borelPS_coeff, PowerSeries.coeff_C]
  cases k with
  | zero => simp
  | succ m =>
    rw [if_neg (Nat.succ_ne_zero m), iteratedDeriv_const_succ, zero_div]

lemma borel_const (x₀ : ℝ) (c : ℂ) :
    borel x₀ (fun _ => c) = HahnSeries.C c := by
  rw [borel, borelPS_const]
  ext n
  cases n with
  | ofNat k =>
    change (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C c)).coeff (k : ℤ) = (HahnSeries.C c).coeff (k : ℤ)
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_C, HahnSeries.C_apply, HahnSeries.coeff_single]
    by_cases hk : k = 0 <;> simp [hk]
  | negSucc k =>
    change (HahnSeries.embDomain _ _).coeff (Int.negSucc k) = (HahnSeries.C c).coeff (Int.negSucc k)
    rw [HahnSeries.embDomain_of_notMem_range]
    · rw [HahnSeries.C_apply, HahnSeries.coeff_single, if_neg (by omega)]
    · rintro ⟨m, hm⟩
      have : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
      have : ¬ (0 : ℤ) ≤ Int.negSucc k := by omega
      exact this (hm ▸ ‹(0 : ℤ) ≤ (m : ℤ)›)

lemma borel_const_mul {x₀ : ℝ} {c : ℂ} {f : ℝ → ℂ} :
    borel x₀ (fun x => c * f x) = HahnSeries.C c * borel x₀ f := by
  rw [← borel_const x₀ c, borel, borel, borel, ← map_mul]
  congr 1
  ext k
  rw [borelPS_const, PowerSeries.coeff_C_mul, borelPS_coeff, borelPS_coeff]
  change iteratedDeriv k (c • f) x₀ / (k.factorial : ℂ) = _
  rw [iteratedDeriv_const_smul_field, smul_eq_mul, mul_div_assoc]

lemma borel_mul {x₀ : ℝ} {f g : ℝ → ℂ}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x₀) (hg : ContDiffAt ℝ (⊤ : ℕ∞) g x₀) :
    borel x₀ (fun x => f x * g x) = borel x₀ f * borel x₀ g := by
  rw [borel, borel, borel, ← map_mul]
  congr 1
  ext k
  rw [borelPS_coeff, PowerSeries.coeff_mul]
  have h := iteratedDeriv_mul (n := k) (x := x₀)
    (hf.of_le (WithTop.coe_le_coe.mpr le_top)) (hg.of_le (WithTop.coe_le_coe.mpr le_top))
  change iteratedDeriv k (f * g) x₀ / (k.factorial : ℂ) = _
  rw [h, Finset.sum_div]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    PowerSeries.coeff i (borelPS x₀ f) * PowerSeries.coeff j (borelPS x₀ g))]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [borelPS_coeff, borelPS_coeff]
  have hbin : (k.choose i : ℂ) * (i.factorial : ℂ) * ((k - i).factorial : ℂ) = (k.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfi : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hfki : ((k - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
  field_simp [hfk, hfi, hfki]
  rw [← hbin]
  ring

lemma borel_sum {ι : Type*} {x₀ : ℝ} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, ContDiffAt ℝ (⊤ : ℕ∞) (f i) x₀) :
    borel x₀ (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, borel x₀ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using borel_const x₀ 0
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, ContDiffAt ℝ (⊤ : ℕ∞) (f i) x₀ := fun i hi =>
      hf i (Finset.mem_insert_of_mem hi)
    have hsum_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => ∑ i ∈ s, f i x) x₀ :=
      ContDiffAt.sum fun i hi => hfs i hi
    simp_rw [Finset.sum_insert ha]
    rw [borel_add hfa hsum_cd, ih hfs]

lemma borel_deriv_ps (x₀ : ℝ) (f : ℝ → ℂ) :
    PowerSeries.derivative ℂ (borelPS x₀ f) = borelPS x₀ (deriv f) := by
  ext k
  rw [PowerSeries.coeff_derivative, borelPS_coeff, borelPS_coeff, iteratedDeriv_succ']
  have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [Nat.factorial_succ, Nat.cast_mul]
  field_simp [hk1]
  push_cast
  ring

lemma borel_congr_nhds {x₀ : ℝ} {f g : ℝ → ℂ} (h : f =ᶠ[nhds x₀] g) :
    borel x₀ f = borel x₀ g := by
  rw [borel, borel]
  congr 1
  ext k
  rw [borelPS_coeff, borelPS_coeff, h.iteratedDeriv_eq k]

lemma laurentDeriv_borel (x₀ : ℝ) (f : ℝ → ℂ) :
    laurentDeriv (borel x₀ f) = borel x₀ (deriv f) := by
  rw [borel, laurentDeriv_ofPowerSeries, borel_deriv_ps, borel]

lemma borel_zero_iff {x₀ : ℝ} {f : ℝ → ℂ} (hf : AnalyticAt ℝ f x₀) :
    borel x₀ f = 0 ↔ f =ᶠ[𝓝 x₀] 0 := by
  constructor
  · intro h
    apply analyticOrderAt_eq_top.mp
    apply top_unique
    apply ENat.forall_natCast_le_iff_le.mp
    intro n _
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).2
    intro k _
    have hc := congrArg (fun s : LaurentSeries ℂ => s.coeff (k : ℤ)) h
    rw [borel, HahnSeries.ofPowerSeries_apply_coeff, borelPS_coeff, HahnSeries.coeff_zero] at hc
    exact (div_eq_zero_iff.mp hc).resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  · intro h
    rw [borel_congr_nhds h]
    change borel x₀ (fun _ => 0) = 0
    simpa using borel_const x₀ 0

lemma borel_eventually_eq {x₀ : ℝ} {f g : ℝ → ℂ}
    (hf : AnalyticAt ℝ f x₀) (hg : AnalyticAt ℝ g x₀) :
    borel x₀ f = borel x₀ g ↔ f =ᶠ[𝓝 x₀] g := by
  refine ⟨?_, borel_congr_nhds⟩
  intro h
  have hs := (borel_zero_iff (hf.sub hg)).mp
    ((borel_sub hf.contDiffAt hg.contDiffAt).trans (sub_eq_zero.mpr h))
  exact hs.mono (fun _ hp => sub_eq_zero.mp hp)

/-- Formal derivative of complex Laurent series. -/
noncomputable def complexLaurentDerivation : Derivation ℂ (LaurentSeries ℂ) (LaurentSeries ℂ) where
  toFun := laurentDeriv
  map_one_eq_zero' := laurentDeriv_one
  map_add' := laurentDeriv_add
  map_smul' c f := by
    rw [RingHom.id_apply]
    simp only [Algebra.smul_def, LaurentSeries.algebraMap_apply]
    exact (laurentDeriv_smul c f).trans HahnSeries.C_mul_eq_smul
  leibniz' f g := by
    change laurentDeriv (f * g) = f * laurentDeriv g + g * laurentDeriv f
    rw [laurentDeriv_mul]
    ring

lemma complexLaurentDerivation_kernel (f : LaurentSeries ℂ) :
    complexLaurentDerivation f = 0 ↔ ∃ c : ℂ, f = algebraMap ℂ (LaurentSeries ℂ) c :=
  by
    change laurentDeriv f = 0 ↔ ∃ c : ℂ, f = algebraMap ℂ (LaurentSeries ℂ) c
    simpa only [LaurentSeries.algebraMap_apply] using laurentDeriv_eq_zero_iff f

lemma borel_deriv_exp {x₀ : ℝ} {f : ℝ → ℂ} (hf : AnalyticAt ℝ f x₀) :
    complexLaurentDerivation (borel x₀ (fun t => Complex.exp (f t))) =
      borel x₀ (fun t => Complex.exp (f t)) * complexLaurentDerivation (borel x₀ f) := by
  change laurentDeriv (borel x₀ (fun t => Complex.exp (f t))) = _
  rw [laurentDeriv_borel]
  have heq : (deriv (fun t => Complex.exp (f t))) =ᶠ[𝓝 x₀]
      fun t => Complex.exp (f t) * deriv f t := by
    filter_upwards [hf.eventually_analyticAt] with t ht
    exact ht.differentiableAt.hasDerivAt.cexp.deriv
  rw [borel_congr_nhds heq]
  have hexp : AnalyticAt ℝ (fun t => Complex.exp (f t)) x₀ :=
    ((analyticAt_cexp (z := f x₀)).restrictScalars (𝕜 := ℝ)).comp hf
  rw [borel_mul hexp.contDiffAt hf.deriv.contDiffAt]
  congr 1
  exact (laurentDeriv_borel x₀ f).symm

lemma borel_exp_ne_zero (x₀ : ℝ) (f : ℝ → ℂ) :
    borel x₀ (fun t => Complex.exp (f t)) ≠ 0 := by
  intro h
  have hc := congrArg (fun s : LaurentSeries ℂ => s.coeff 0) h
  rw [borel_coeff_zero, HahnSeries.coeff_zero] at hc
  exact Complex.exp_ne_zero _ hc

end OMA.StandardMap.Taylor
end

section
open Filter Function Set
open scoped Topology
open OMA.StandardMap.Taylor
open MO145533Proof

namespace OMA.StandardMap

noncomputable def realBorel (t₀ : ℝ) (f : ℝ → ℝ) : LaurentSeries ℂ :=
  borel t₀ (fun t => (f t : ℂ))

lemma analyticAt_complex_cast {f : ℝ → ℝ} {t₀ : ℝ} (hf : AnalyticAt ℝ f t₀) :
    AnalyticAt ℝ (fun t => (f t : ℂ)) t₀ :=
  (Complex.ofRealCLM.analyticAt (f t₀)).comp hf

lemma realBorel_add {t₀ : ℝ} {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f t₀)
    (hg : AnalyticAt ℝ g t₀) :
    realBorel t₀ (f + g) = realBorel t₀ f + realBorel t₀ g := by
  simpa only [realBorel, Pi.add_apply, Complex.ofReal_add] using
    borel_add (analyticAt_complex_cast hf).contDiffAt (analyticAt_complex_cast hg).contDiffAt

lemma realBorel_sub {t₀ : ℝ} {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f t₀)
    (hg : AnalyticAt ℝ g t₀) :
    realBorel t₀ (f - g) = realBorel t₀ f - realBorel t₀ g := by
  simpa only [realBorel, Pi.sub_apply, Complex.ofReal_sub] using
    borel_sub (analyticAt_complex_cast hf).contDiffAt (analyticAt_complex_cast hg).contDiffAt

lemma realBorel_mul {t₀ : ℝ} {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f t₀)
    (hg : AnalyticAt ℝ g t₀) :
    realBorel t₀ (f * g) = realBorel t₀ f * realBorel t₀ g := by
  simpa only [realBorel, Pi.mul_apply, Complex.ofReal_mul] using
    borel_mul (analyticAt_complex_cast hf).contDiffAt (analyticAt_complex_cast hg).contDiffAt

lemma realBorel_const (t₀ c : ℝ) : realBorel t₀ (fun _ => c) =
    algebraMap ℂ (LaurentSeries ℂ) (c : ℂ) := by
  exact (borel_const t₀ c).trans (LaurentSeries.algebraMap_apply ℂ (c : ℂ)).symm

lemma realBorel_zero_iff {t₀ : ℝ} {f : ℝ → ℝ} (hf : AnalyticAt ℝ f t₀) :
    realBorel t₀ f = 0 ↔ ∀ᶠ t in 𝓝 t₀, f t = 0 := by
  simpa only [realBorel, EventuallyEq, Pi.zero_apply, Complex.ofReal_eq_zero] using
    borel_zero_iff (analyticAt_complex_cast hf)

lemma realBorel_congr {t₀ : ℝ} {f g : ℝ → ℝ} (h : f =ᶠ[𝓝 t₀] g) :
    realBorel t₀ f = realBorel t₀ g :=
  borel_congr_nhds (h.mono (fun _ ht => congrArg Complex.ofReal ht))

lemma realBorel_deriv (t₀ : ℝ) {f : ℝ → ℝ} (hf : AnalyticAt ℝ f t₀) :
    complexLaurentDerivation (realBorel t₀ f) = realBorel t₀ (deriv f) := by
  change laurentDeriv (borel t₀ (fun t => (f t : ℂ))) = _
  rw [laurentDeriv_borel]
  apply borel_congr_nhds
  filter_upwards [hf.eventually_analyticAt] with t ht
  exact ht.differentiableAt.hasDerivAt.ofReal_comp.deriv

/-- Taylor evaluation of the plane trigonometric algebra along an analytic arc. -/
theorem trigonometric_eval_mem (K : ℝ) (wind : ℕ → ℤ) (t₀ : ℝ) (γ : ℝ → ℝ × ℝ)
    (hγ : AnalyticAt ℝ γ t₀) (E : IntermediateField ℂ (LaurentSeries ℂ))
    (hfst : realBorel t₀ (fun t => (γ t).1) ∈ E)
    (hsnd : realBorel t₀ (fun t => (γ t).2) ∈ E)
    (hsin : ∀ j, realBorel t₀ (fun t => Real.sin (angleSignal K wind j (γ t))) ∈ E)
    (hcos : ∀ j, realBorel t₀ (fun t => Real.cos (angleSignal K wind j (γ t))) ∈ E)
    {f : PlaneFunction} (hf : f ∈ trigonometricAlgebra K wind) :
    AnalyticAt ℝ (f ∘ γ) t₀ ∧ realBorel t₀ (f ∘ γ) ∈ E := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with (⟨rfl | rfl⟩ | ⟨j,rfl⟩) | ⟨j,rfl⟩
    · exact ⟨analyticAt_fst.comp hγ,hfst⟩
    · exact ⟨analyticAt_snd.comp hγ,hsnd⟩
    · have hx := (liftedAngle_analyticAt K wind (γ t₀) j).comp hγ
      exact ⟨Real.analyticAt_sin.comp hx,hsin j⟩
    · have hx := (liftedAngle_analyticAt K wind (γ t₀) j).comp hγ
      exact ⟨Real.analyticAt_cos.comp hx,hcos j⟩
  | algebraMap c =>
    change AnalyticAt ℝ (fun _ : ℝ => c) t₀ ∧ realBorel t₀ (fun _ => c) ∈ E
    rw [realBorel_const]
    exact ⟨analyticAt_const,E.algebraMap_mem _⟩
  | add f g hf hg ihf ihg =>
    change AnalyticAt ℝ ((f ∘ γ) + (g ∘ γ)) t₀ ∧ realBorel t₀ ((f ∘ γ) + (g ∘ γ)) ∈ E
    rw [realBorel_add ihf.1 ihg.1]
    exact ⟨ihf.1.add ihg.1,E.add_mem ihf.2 ihg.2⟩
  | mul f g hf hg ihf ihg =>
    change AnalyticAt ℝ ((f ∘ γ) * (g ∘ γ)) t₀ ∧ realBorel t₀ ((f ∘ γ) * (g ∘ γ)) ∈ E
    rw [realBorel_mul ihf.1 ihg.1]
    exact ⟨ihf.1.mul ihg.1,E.mul_mem ihf.2 ihg.2⟩

end OMA.StandardMap
end

section
open Filter Function Set
open scoped Topology
open OMA.StandardMap.Taylor

namespace OMA.StandardMap

lemma directionDerivative_analyticAt (v : ℝ × ℝ) {F : PlaneFunction} {p : ℝ × ℝ}
    (hF : AnalyticAt ℝ F p) : AnalyticAt ℝ (directionDerivative v F) p := by
  exact ((ContinuousLinearMap.apply ℝ ℝ v).analyticAt (fderiv ℝ F p)).comp
    (f := fderiv ℝ F) hF.fderiv

lemma deriv_plane_comp {F : PlaneFunction} {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (hF : DifferentiableAt ℝ F (γ t)) (hγ : DifferentiableAt ℝ γ t) :
    deriv (F ∘ γ) t =
      directionDerivative (1,0) F (γ t) * deriv (fun s => (γ s).1) t +
      directionDerivative (0,1) F (γ t) * deriv (fun s => (γ s).2) t := by
  let a := deriv (fun s => (γ s).1) t
  let b := deriv (fun s => (γ s).2) t
  have h1 : HasDerivAt (fun s => (γ s).1) a t := hγ.fst.hasDerivAt
  have h2 : HasDerivAt (fun s => (γ s).2) b t := hγ.snd.hasDerivAt
  have hg : HasDerivAt γ (a,b) t := by simpa only [Prod.mk.eta] using h1.prodMk h2
  have he : (a,b) = a • ((1,0) : ℝ × ℝ) + b • ((0,1) : ℝ × ℝ) := by
    ext <;> simp
  change deriv (F ∘ γ) t = _ * a + _ * b
  rw [(hF.hasFDerivAt.comp_hasDerivAt t hg).deriv, he]
  simp only [map_add, map_smul, directionDerivative, smul_eq_mul]
  ring

lemma taylor_deriv_plane_comp {F : PlaneFunction} {γ : ℝ → ℝ × ℝ} {t₀ : ℝ}
    (hF : AnalyticAt ℝ F (γ t₀)) (hγ : AnalyticAt ℝ γ t₀) :
    complexLaurentDerivation (realBorel t₀ (F ∘ γ)) =
      realBorel t₀ (directionDerivative (1,0) F ∘ γ) *
        complexLaurentDerivation (realBorel t₀ (fun t => (γ t).1)) +
      realBorel t₀ (directionDerivative (0,1) F ∘ γ) *
        complexLaurentDerivation (realBorel t₀ (fun t => (γ t).2)) := by
  have ha : AnalyticAt ℝ (fun t => (γ t).1) t₀ := analyticAt_fst.comp hγ
  have hb : AnalyticAt ℝ (fun t => (γ t).2) t₀ := analyticAt_snd.comp hγ
  have hF1 := (directionDerivative_analyticAt (1,0) hF).comp hγ
  have hF2 := (directionDerivative_analyticAt (0,1) hF).comp hγ
  rw [realBorel_deriv t₀ (hF.comp hγ), realBorel_deriv t₀ ha, realBorel_deriv t₀ hb,
    ← realBorel_mul hF1 ha.deriv, ← realBorel_mul hF2 hb.deriv,
    ← realBorel_add (hF1.mul ha.deriv) (hF2.mul hb.deriv)]
  apply realBorel_congr
  have hFe := hγ.continuousAt.tendsto.eventually hF.eventually_analyticAt
  filter_upwards [hFe,hγ.eventually_analyticAt] with t hFt hγt
  exact deriv_plane_comp hFt.differentiableAt hγt.differentiableAt

lemma realBorel_deriv_ne_iff {t₀ : ℝ} {f : ℝ → ℝ} (hf : AnalyticAt ℝ f t₀) :
    complexLaurentDerivation (realBorel t₀ f) ≠ 0 ↔
      ¬ (∀ᶠ t in 𝓝 t₀, f t = f t₀) := by
  have heq : complexLaurentDerivation (realBorel t₀ f) = 0 ↔
      ∀ᶠ t in 𝓝 t₀, f t = f t₀ := by
    rw [complexLaurentDerivation_kernel]
    constructor
    · rintro ⟨c,hc⟩
      have hc' : c = (f t₀ : ℂ) := by
        have hcoeff := congrArg (fun s : LaurentSeries ℂ => s.coeff 0) hc
        simp only [realBorel, borel_coeff_zero, LaurentSeries.algebraMap_apply,
          HahnSeries.C_apply, HahnSeries.coeff_single_same] at hcoeff
        exact hcoeff.symm
      rw [hc', ← realBorel_const] at hc
      have h := (borel_eventually_eq (analyticAt_complex_cast hf) analyticAt_const).mp hc
      exact h.mono (fun _ ht => Complex.ofReal_injective ht)
    · intro h
      refine ⟨(f t₀ : ℂ), ?_⟩
      exact (realBorel_congr h).trans (realBorel_const t₀ (f t₀))
  exact not_congr heq

end OMA.StandardMap
end

section
open Filter Function Set
open scoped Topology
open OMA.StandardMap.Taylor

namespace OMA.StandardMap

private theorem repeated_second_mem (K : ℝ) (wind : ℕ → ℤ) {F : PlaneFunction}
    (hF : F ∈ trigonometricAlgebra K wind) : ∀ k,
      (partialSecond^[k] F) ∈ trigonometricAlgebra K wind
  | 0 => hF
  | k+1 => by
    rw [Function.iterate_succ_apply']
    exact (trigonometricAlgebra_direction_closed K wind (0,1)
      (repeated_second_mem K wind hF k)).2

/-- Normalize the derivative so that at least one seed derivative is one and both lie
in the chosen intermediate field. -/
theorem exists_seed_normalization (K : ℝ) (wind : ℕ → ℤ) {F : PlaneFunction}
    (hF : ∀ p, AnalyticAt ℝ F p) (hFnz : ∃ p, F p ≠ 0)
    (hFalg : F ∈ trigonometricAlgebra K wind)
    {γ : ℝ → ℝ × ℝ} (hγ : AnalyticAt ℝ γ 0)
    (hFzero : ∀ᶠ t in 𝓝 (0 : ℝ), F (γ t) = 0)
    (hnonconstant : ¬ (∀ᶠ t in 𝓝 (0 : ℝ), γ t = γ 0))
    (E : IntermediateField ℂ (LaurentSeries ℂ))
    (hfst : realBorel 0 (fun t => (γ t).1) ∈ E)
    (hsnd : realBorel 0 (fun t => (γ t).2) ∈ E)
    (hsin : ∀ j, realBorel 0 (fun t => Real.sin (angleSignal K wind j (γ t))) ∈ E)
    (hcos : ∀ j, realBorel 0 (fun t => Real.cos (angleSignal K wind j (γ t))) ∈ E) :
    let dx := complexLaurentDerivation (realBorel 0 (fun t => (γ t).1))
    let dy := complexLaurentDerivation (realBorel 0 (fun t => (γ t).2))
    ∃ s : LaurentSeries ℂ, s ≠ 0 ∧ s * dx ∈ E ∧ s * dy ∈ E ∧
      (s * dx = 1 ∨ s * dy = 1) := by
  classical
  let dx := complexLaurentDerivation (realBorel 0 (fun t => (γ t).1))
  let dy := complexLaurentDerivation (realBorel 0 (fun t => (γ t).2))
  change ∃ s : LaurentSeries ℂ, s ≠ 0 ∧ s * dx ∈ E ∧ s * dy ∈ E ∧
    (s * dx = 1 ∨ s * dy = 1)
  by_cases hx : dx = 0
  · have hdy : dy ≠ 0 := by
      have hy : ¬ (∀ᶠ t in 𝓝 (0 : ℝ), (γ t).2 = (γ 0).2) := by
        intro hy
        have hxe : ∀ᶠ t in 𝓝 (0 : ℝ), (γ t).1 = (γ 0).1 := by
          by_contra hnot
          exact ((realBorel_deriv_ne_iff (analyticAt_fst.comp hγ)).mpr hnot) hx
        apply hnonconstant
        filter_upwards [hxe,hy] with t hxt hyt
        exact Prod.ext hxt hyt
      exact (realBorel_deriv_ne_iff (analyticAt_snd.comp hγ)).mpr hy
    refine ⟨dy⁻¹, inv_ne_zero hdy, ?_, ?_, Or.inr (inv_mul_cancel₀ hdy)⟩
    · simpa only [hx, mul_zero] using E.zero_mem
    · simpa only [inv_mul_cancel₀ hdy] using E.one_mem
  · have hnx := (realBorel_deriv_ne_iff (analyticAt_fst.comp hγ)).mp hx
    let P (k : ℕ) := ¬ (∀ᶠ t in 𝓝 (0 : ℝ), (partialSecond^[k] F) (γ t) = 0)
    have hex : ∃ k, P k := exists_nonzero_transverse_derivative hF hFnz hγ hnx
    let k := Nat.find hex
    have hk : 0 < k := by
      by_contra! hk0
      have hk0' : k = 0 := by omega
      have hp : P k := Nat.find_spec hex
      rw [hk0'] at hp
      exact hp hFzero
    let G := partialSecond^[k-1] F
    have hGalg : G ∈ trigonometricAlgebra K wind := repeated_second_mem K wind hFalg (k-1)
    have hGzero : ∀ᶠ t in 𝓝 (0 : ℝ), G (γ t) = 0 := by
      by_contra hnot
      have hle : k ≤ k - 1 := Nat.find_min' hex (show P (k-1) from hnot)
      omega
    have hGeq : directionDerivative (0,1) G = partialSecond^[k] F := by
      change partialSecond (partialSecond^[k-1] F) = partialSecond^[k] F
      calc
        partialSecond (partialSecond^[k-1] F) = partialSecond^[(k-1)+1] F :=
          (Function.iterate_succ_apply' partialSecond (k-1) F).symm
        _ = partialSecond^[k] F := by rw [Nat.sub_add_cancel hk]
    have hGanalytic : AnalyticAt ℝ G (γ 0) := by
      have haux : ∀ n, AnalyticAt ℝ (partialSecond^[n] F) (γ 0) := by
        intro n
        induction n with
        | zero => exact hF _
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          exact directionDerivative_analyticAt (0,1) ih
      exact haux (k-1)
    let u := realBorel 0 (directionDerivative (1,0) G ∘ γ)
    let v := realBorel 0 (directionDerivative (0,1) G ∘ γ)
    have hu : u ∈ E := (trigonometric_eval_mem K wind 0 γ hγ E hfst hsnd hsin hcos
      (trigonometricAlgebra_direction_closed K wind (1,0) hGalg).2).2
    have hv : v ∈ E := (trigonometric_eval_mem K wind 0 γ hγ E hfst hsnd hsin hcos
      (trigonometricAlgebra_direction_closed K wind (0,1) hGalg).2).2
    have hvzero : v ≠ 0 := by
      intro h
      have he := (realBorel_zero_iff ((directionDerivative_analyticAt (0,1) hGanalytic).comp hγ)).mp h
      rw [hGeq] at he
      exact (Nat.find_spec hex) he
    have hchain : u * dx + v * dy = 0 := by
      have hder := taylor_deriv_plane_comp hGanalytic hγ
      have hB := (realBorel_zero_iff (hGanalytic.comp hγ)).mpr hGzero
      rw [hB, map_zero] at hder
      exact hder.symm
    have he : dx⁻¹ * dy = -u / v := by
      apply (eq_div_iff hvzero).2
      calc
        (dx⁻¹ * dy) * v = dx⁻¹ * (v * dy) := by ring
        _ = dx⁻¹ * (-(u * dx)) := by rw [eq_neg_of_add_eq_zero_right hchain]
        _ = -u := by field_simp [hx]
    exact ⟨dx⁻¹, inv_ne_zero hx,
      by simpa only [inv_mul_cancel₀ hx] using E.one_mem,
      by rw [he]; exact E.div_mem (E.neg_mem hu) hv,
      Or.inl (inv_mul_cancel₀ hx)⟩

end OMA.StandardMap
end

section
open Filter Function Set
open scoped Real Topology
open OMA.StandardMap.Taylor

namespace OMA.StandardMap

/-- The lifted recurrence puts the sine Taylor series of every interior angle in the
field generated by the Taylor series of the angles alone. -/
theorem sine_series_mem_of_angle_series_mem (K : ℝ) (hK : K ≠ 0) (wind : ℕ → ℤ)
    {γ : ℝ → ℝ × ℝ} {t₀ : ℝ} (hγ : AnalyticAt ℝ γ t₀)
    (E : IntermediateField ℂ (LaurentSeries ℂ)) (j : ℕ)
    (h₀ : realBorel t₀ (angleSignal K wind j ∘ γ) ∈ E)
    (h₁ : realBorel t₀ (angleSignal K wind (j+1) ∘ γ) ∈ E)
    (h₂ : realBorel t₀ (angleSignal K wind (j+2) ∘ γ) ∈ E) :
    realBorel t₀ (fun t => Real.sin (angleSignal K wind (j+1) (γ t))) ∈ E := by
  let x (n : ℕ) := angleSignal K wind n ∘ γ
  let v : ℝ → ℝ := fun t => Real.sin (x (j+1) t)
  let c : ℝ := (wind j : ℝ) * (2 * π)
  have hx (n : ℕ) : AnalyticAt ℝ (x n) t₀ := (liftedAngle_analyticAt K wind (γ t₀) n).comp hγ
  have hv : AnalyticAt ℝ v t₀ := Real.analyticAt_sin.comp (hx (j+1))
  have hrec : (fun (_ : ℝ) => K) * v =
      x (j+2) - (fun _ => 2) * x (j+1) + x j - fun _ => c := by
    funext t
    have he := liftedAngle.eq_3 K wind (γ t).1 (γ t).2 j
    change K * Real.sin (x (j+1) t) = x (j+2) t - 2*x (j+1) t + x j t - c
    change x (j+2) t = 2*x (j+1) t - x j t + K*Real.sin (x (j+1) t) + c at he
    linarith
  have ht := congrArg (realBorel t₀) hrec
  rw [realBorel_mul analyticAt_const hv,
    realBorel_sub (((hx (j+2)).sub (analyticAt_const.mul (hx (j+1)))).add (hx j)) analyticAt_const,
    realBorel_add ((hx (j+2)).sub (analyticAt_const.mul (hx (j+1)))) (hx j),
    realBorel_sub (hx (j+2)) (analyticAt_const.mul (hx (j+1))),
    realBorel_mul analyticAt_const (hx (j+1)), realBorel_const, realBorel_const, realBorel_const] at ht
  have hm : algebraMap ℂ (LaurentSeries ℂ) (K : ℂ) * realBorel t₀ v ∈ E := by
    rw [ht]
    exact E.sub_mem (E.add_mem (E.sub_mem h₂ (E.mul_mem (E.algebraMap_mem _) h₁)) h₀)
      (E.algebraMap_mem _)
  have hknz : algebraMap ℂ (LaurentSeries ℂ) (K : ℂ) ≠ 0 :=
    (_root_.map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr hK)
  have hdiv := E.div_mem hm (E.algebraMap_mem (K : ℂ))
  rw [mul_div_cancel_left₀ _ hknz] at hdiv
  exact hdiv

/-- A real-analytic identity holding on the right is an identity on a neighborhood. -/
lemma analytic_eventually_zero_of_right {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t = 0) : ∀ᶠ t in 𝓝 (0 : ℝ), f t = 0 := by
  apply hf.eventually_eq_zero_or_eventually_ne_zero.resolve_right
  intro he
  have hm : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono 0 (by intro t ht; exact ne_of_gt ht)
  have hfalse : ∀ᶠ t in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [h,he.filter_mono hm] with t h₁ h₂
    exact h₂ h₁
  obtain ⟨_, hh⟩ := hfalse.exists
  exact hh

end OMA.StandardMap
end

section
namespace OMA.StandardMap

theorem liftedAngle_add_period (K : ℝ) (wind : ℕ → ℤ) (a b : ℝ) (q : ℕ)
    (_hq : 0 < q) (hwind : ∀ j, wind (j + q) = wind j)
    (ha : liftedAngle K wind a b q = a)
    (hb : liftedAngle K wind a b (q + 1) = b) :
    ∀ j, liftedAngle K wind a b (j + q) = liftedAngle K wind a b j := by
  have hp : ∀ n,
      liftedAngle K wind a b (n + q) = liftedAngle K wind a b n ∧
      liftedAngle K wind a b (n + 1 + q) = liftedAngle K wind a b (n + 1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simpa [liftedAngle] using ha
      · have hq1 : q + 1 = 1 + q := by omega
        simpa [hq1, liftedAngle] using hb
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hleft : n + 1 + 1 + q = (n + q) + 2 := by omega
      have hright : n + 1 + 1 = n + 2 := by omega
      have hnext : (n + q) + 1 = n + 1 + q := by omega
      have hwind' : wind (n + q) = wind n := hwind n
      rw [hleft, hright, liftedAngle.eq_3, liftedAngle.eq_3, hwind', hnext, ih.2, ih.1]
  intro j
  exact (hp j).1

theorem liftedAngle_mod_period (K : ℝ) (wind : ℕ → ℤ) (a b : ℝ) (q : ℕ)
    (hq : 0 < q) (hwind : ∀ j, wind (j + q) = wind j)
    (ha : liftedAngle K wind a b q = a)
    (hb : liftedAngle K wind a b (q + 1) = b) (j : ℕ) :
    liftedAngle K wind a b j = liftedAngle K wind a b (j % q) := by
  let r := j % q
  let k := j / q
  have hrep : r + q * k = j := by simpa [r, k] using Nat.mod_add_div j q
  have hmul : ∀ k, liftedAngle K wind a b (r + q * k) = liftedAngle K wind a b r := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hp := liftedAngle_add_period K wind a b q hq hwind ha hb (r + q * k)
      have hidx : r + q * (k + 1) = (r + q * k) + q := by
        rw [Nat.mul_add]
        omega
      rw [hidx, hp, ih]
  change liftedAngle K wind a b j = liftedAngle K wind a b r
  rw [← hrep]
  exact hmul k

end OMA.StandardMap
end

section
open MO145533Proof OMA.StandardMap.Taylor

namespace OMA.StandardMap.TrigSeries

private lemma real_coe_contDiffAt {x : ℝ → ℝ} {t₀ : ℝ}
    (hx : ContDiffAt ℝ (⊤ : ℕ∞) x t₀) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun t => (x t : ℂ)) t₀ :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp t₀ hx

private lemma exp_i_contDiffAt {x : ℝ → ℝ} {t₀ : ℝ}
    (hx : ContDiffAt ℝ (⊤ : ℕ∞) x t₀) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun t => Complex.exp (Complex.I * (x t : ℂ))) t₀ := by
  apply Complex.contDiff_exp.contDiffAt.comp
  exact (contDiffAt_const.mul (real_coe_contDiffAt hx))

private lemma exp_neg_i_contDiffAt {x : ℝ → ℝ} {t₀ : ℝ}
    (hx : ContDiffAt ℝ (⊤ : ℕ∞) x t₀) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun t => Complex.exp (-Complex.I * (x t : ℂ))) t₀ := by
  apply Complex.contDiff_exp.contDiffAt.comp
  exact (contDiffAt_const.mul (real_coe_contDiffAt hx))

private lemma sin_real_contDiffAt {x : ℝ → ℝ} {t₀ : ℝ}
    (hx : ContDiffAt ℝ (⊤ : ℕ∞) x t₀) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun t => Complex.sin (x t : ℂ)) t₀ :=
  (Complex.contDiff_sin.contDiffAt.restrict_scalars ℝ).comp t₀ (real_coe_contDiffAt hx)

private lemma cos_real_contDiffAt {x : ℝ → ℝ} {t₀ : ℝ}
    (hx : ContDiffAt ℝ (⊤ : ℕ∞) x t₀) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun t => Complex.cos (x t : ℂ)) t₀ :=
  (Complex.contDiff_cos.contDiffAt.restrict_scalars ℝ).comp t₀ (real_coe_contDiffAt hx)

private lemma exp_i_mul_exp_neg_i_eq_one (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) * Complex.exp (-Complex.I * (x : ℂ)) = 1 := by
  have h : Complex.I * (x : ℂ) + -Complex.I * (x : ℂ) = 0 := by ring
  rw [← Complex.exp_add, h, Complex.exp_zero]

theorem taylor_exp_i_ne_zero {x : ℝ → ℝ} {t₀ : ℝ} :
    borel t₀ (fun t => Complex.exp (Complex.I * (x t : ℂ))) ≠ 0 := by
  intro hz
  have hcoeff := congrArg (fun f : LaurentSeries ℂ => f.coeff 0) hz
  simp only [borel_coeff_zero] at hcoeff
  have hval := Complex.exp_ne_zero (Complex.I * (x t₀ : ℂ))
  exact hval hcoeff

theorem taylor_exp_neg_i_eq_inv {x : ℝ → ℝ} {t₀ : ℝ}
    (hx : ContDiffAt ℝ (⊤ : ℕ∞) x t₀) :
    borel t₀ (fun t => Complex.exp (-Complex.I * (x t : ℂ))) =
      (borel t₀ (fun t => Complex.exp (Complex.I * (x t : ℂ))))⁻¹ := by
  have hmul : borel t₀ (fun t => Complex.exp (Complex.I * (x t : ℂ))) *
      borel t₀ (fun t => Complex.exp (-Complex.I * (x t : ℂ))) = 1 := by
    rw [← borel_mul (exp_i_contDiffAt hx) (exp_neg_i_contDiffAt hx)]
    rw [borel_congr_nhds (Filter.Eventually.of_forall fun t => exp_i_mul_exp_neg_i_eq_one (x t))]
    exact borel_const t₀ 1
  have hz := taylor_exp_i_ne_zero (x := x) (t₀ := t₀)
  calc
    borel t₀ (fun t => Complex.exp (-Complex.I * (x t : ℂ))) =
        (borel t₀ (fun t => Complex.exp (Complex.I * (x t : ℂ))))⁻¹ *
          (borel t₀ (fun t => Complex.exp (Complex.I * (x t : ℂ))) *
            borel t₀ (fun t => Complex.exp (-Complex.I * (x t : ℂ)))) := by
              rw [← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    _ = _ := by rw [hmul]; simp

private lemma complex_sin_exp_formula (z : ℂ) :
    Complex.sin z = (Complex.exp (-Complex.I * z) - Complex.exp (Complex.I * z)) * Complex.I / 2 := by
  rw [Complex.sin]
  ring_nf

private lemma complex_cos_exp_formula (z : ℂ) :
    Complex.cos z = (Complex.exp (Complex.I * z) + Complex.exp (-Complex.I * z)) / 2 := by
  rw [Complex.cos]
  ring_nf

theorem taylor_sin_eq_exp {x : ℝ → ℝ} {t₀ : ℝ}
    (hx : ContDiffAt ℝ (⊤ : ℕ∞) x t₀) :
    borel t₀ (fun t => Complex.sin (x t : ℂ)) =
      HahnSeries.C (Complex.I / 2) *
        ((borel t₀ (fun t => Complex.exp (-Complex.I * (x t : ℂ)))) -
          (borel t₀ (fun t => Complex.exp (Complex.I * (x t : ℂ)))) ) := by
  calc
    _ = borel t₀ (fun t => (Complex.I / 2) *
        (Complex.exp (-Complex.I * (x t : ℂ)) - Complex.exp (Complex.I * (x t : ℂ)))) :=
      borel_congr_nhds (Filter.Eventually.of_forall fun t => by
        rw [complex_sin_exp_formula]
        ring)
    _ = _ := by
      rw [borel_const_mul, borel_sub (exp_neg_i_contDiffAt hx) (exp_i_contDiffAt hx)]

theorem taylor_sin_mem {x : ℝ → ℝ} {t₀ : ℝ}
    (hx : ContDiffAt ℝ (⊤ : ℕ∞) x t₀)
    (K : IntermediateField ℂ (LaurentSeries ℂ))
    (hz : borel t₀ (fun t => Complex.exp (Complex.I * (x t : ℂ))) ∈ K) :
    borel t₀ (fun t => Complex.sin (x t : ℂ)) ∈ K := by
  let E := borel t₀ (fun t => Complex.exp (Complex.I * (x t : ℂ)))
  let E' := borel t₀ (fun t => Complex.exp (-Complex.I * (x t : ℂ)))
  have hE' : E' = E⁻¹ := taylor_exp_neg_i_eq_inv hx
  have hs : borel t₀ (fun t => Complex.sin (x t : ℂ)) = HahnSeries.C (Complex.I / 2) * (E' - E) :=
    taylor_sin_eq_exp hx
  rw [hs, hE']
  exact K.mul_mem (by rw [← LaurentSeries.algebraMap_apply]; exact K.algebraMap_mem _)
    (K.sub_mem (K.inv_mem hz) hz)

theorem taylor_real_sin_mem {x : ℝ → ℝ} {t₀ : ℝ}
    (hx : ContDiffAt ℝ (⊤ : ℕ∞) x t₀)
    (K : IntermediateField ℂ (LaurentSeries ℂ))
    (hz : borel t₀ (fun t => Complex.exp (Complex.I * (x t : ℂ))) ∈ K) :
    borel t₀ (fun t => (Real.sin (x t) : ℂ)) ∈ K := by
  have h := taylor_sin_mem hx K hz
  have heq : borel t₀ (fun t => (Real.sin (x t) : ℂ)) =
      borel t₀ (fun t => Complex.sin (x t : ℂ)) :=
    borel_congr_nhds (Filter.Eventually.of_forall fun t => Complex.ofReal_sin (x t))
  rwa [heq]

theorem taylor_cos_mem {x : ℝ → ℝ} {t₀ : ℝ}
    (hx : ContDiffAt ℝ (⊤ : ℕ∞) x t₀)
    (K : IntermediateField ℂ (LaurentSeries ℂ))
    (hz : borel t₀ (fun t => Complex.exp (Complex.I * (x t : ℂ))) ∈ K) :
    borel t₀ (fun t => Complex.cos (x t : ℂ)) ∈ K := by
  let E := borel t₀ (fun t => Complex.exp (Complex.I * (x t : ℂ)))
  let E' := borel t₀ (fun t => Complex.exp (-Complex.I * (x t : ℂ)))
  have hE' : E' = E⁻¹ := taylor_exp_neg_i_eq_inv hx
  have hc : borel t₀ (fun t => Complex.cos (x t : ℂ)) = HahnSeries.C (1 / 2) * (E + E') := by
    calc
      _ = borel t₀ (fun t => (1 / 2 : ℂ) *
          (Complex.exp (Complex.I * (x t : ℂ)) + Complex.exp (-Complex.I * (x t : ℂ)))) :=
        borel_congr_nhds (Filter.Eventually.of_forall fun t => by
          rw [complex_cos_exp_formula]
          ring)
      _ = HahnSeries.C (1 / 2) * (E + E') := by
        rw [borel_const_mul, borel_add (exp_i_contDiffAt hx) (exp_neg_i_contDiffAt hx)]
  rw [hc, hE']
  exact K.mul_mem (by rw [← LaurentSeries.algebraMap_apply]; exact K.algebraMap_mem _)
    (K.add_mem hz (K.inv_mem hz))

theorem taylor_real_cos_mem {x : ℝ → ℝ} {t₀ : ℝ}
    (hx : ContDiffAt ℝ (⊤ : ℕ∞) x t₀)
    (K : IntermediateField ℂ (LaurentSeries ℂ))
    (hz : borel t₀ (fun t => Complex.exp (Complex.I * (x t : ℂ))) ∈ K) :
    borel t₀ (fun t => (Real.cos (x t) : ℂ)) ∈ K := by
  have h := taylor_cos_mem hx K hz
  have heq : borel t₀ (fun t => (Real.cos (x t) : ℂ)) =
      borel t₀ (fun t => Complex.cos (x t : ℂ)) :=
    borel_congr_nhds (Filter.Eventually.of_forall fun t => Complex.ofReal_cos (x t))
  rwa [heq]

theorem taylor_exp_i_quadratic {x : ℝ → ℝ} {t₀ : ℝ}
    (hx : ContDiffAt ℝ (⊤ : ℕ∞) x t₀) :
    let z := borel t₀ (fun t => Complex.exp (Complex.I * (x t : ℂ)))
    let s := borel t₀ (fun t => Complex.sin (x t : ℂ))
    z ^ 2 - HahnSeries.C (2 * Complex.I) * s * z - 1 = 0 := by
  dsimp only
  let z := borel t₀ (fun t => Complex.exp (Complex.I * (x t : ℂ)))
  let z' := borel t₀ (fun t => Complex.exp (-Complex.I * (x t : ℂ)))
  let s := borel t₀ (fun t => Complex.sin (x t : ℂ))
  have hz : z ≠ 0 := taylor_exp_i_ne_zero
  have hz' : z' = z⁻¹ := taylor_exp_neg_i_eq_inv hx
  have hsin : s = HahnSeries.C (Complex.I / 2) * (z' - z) := taylor_sin_eq_exp hx
  have hc : (HahnSeries.C (2 * Complex.I) : LaurentSeries ℂ) * HahnSeries.C (Complex.I / 2) =
      HahnSeries.C (-1) := by
    rw [← map_mul (HahnSeries.C : ℂ →+* LaurentSeries ℂ)]
    congr 1
    field_simp
    rw [Complex.I_sq]
  change z ^ 2 - HahnSeries.C (2 * Complex.I) * s * z - 1 = 0
  calc
    z ^ 2 - HahnSeries.C (2 * Complex.I) * s * z - 1 =
        z ^ 2 - (HahnSeries.C (2 * Complex.I) * HahnSeries.C (Complex.I / 2)) *
          (z⁻¹ - z) * z - 1 := by rw [hsin, hz']; ring
    _ = z ^ 2 - HahnSeries.C (-1) * (z⁻¹ - z) * z - 1 := by rw [hc]
    _ = 0 := by
      have hprod : z⁻¹ * z = 1 := inv_mul_cancel₀ hz
      have hsub : (z⁻¹ - z) * z = 1 - z ^ 2 := by
        rw [sub_mul, hprod]
        ring
      rw [show HahnSeries.C (-1 : ℂ) = (-1 : LaurentSeries ℂ) by simp,
        mul_assoc, hsub]
      ring

end OMA.StandardMap.TrigSeries
end

section
open Filter Function Set
open scoped Real Topology
open OMA.StandardMap.Taylor

namespace OMA.StandardMap

noncomputable def arcAngle (K : ℝ) (wind : ℕ → ℤ) (γ : ℝ → ℝ × ℝ) (j : ℕ) : ℝ → ℝ :=
  angleSignal K wind j ∘ γ

noncomputable def arcAngleSeries (K : ℝ) (wind : ℕ → ℤ) (γ : ℝ → ℝ × ℝ) (j : ℕ) : LaurentSeries ℂ :=
  realBorel 0 (arcAngle K wind γ j)

noncomputable def arcIAngleSeries (K : ℝ) (wind : ℕ → ℤ) (γ : ℝ → ℝ × ℝ) (j : ℕ) : LaurentSeries ℂ :=
  borel 0 (fun t => Complex.I * (arcAngle K wind γ j t : ℂ))

noncomputable def arcExpSeries (K : ℝ) (wind : ℕ → ℤ) (γ : ℝ → ℝ × ℝ) (j : ℕ) : LaurentSeries ℂ :=
  borel 0 (fun t => Complex.exp (Complex.I * (arcAngle K wind γ j t : ℂ)))

lemma arcAngle_analytic {K : ℝ} {wind : ℕ → ℤ} {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (hγ : AnalyticAt ℝ γ t) (j : ℕ) : AnalyticAt ℝ (arcAngle K wind γ j) t :=
  (liftedAngle_analyticAt K wind (γ t) j).comp hγ

lemma arcIAngleSeries_eq (K : ℝ) (wind : ℕ → ℤ) (γ : ℝ → ℝ × ℝ) (j : ℕ) :
    arcIAngleSeries K wind γ j =
      algebraMap ℂ (LaurentSeries ℂ) Complex.I * arcAngleSeries K wind γ j := by
  rw [arcIAngleSeries, borel_const_mul, LaurentSeries.algebraMap_apply]
  rfl

lemma arcExpSeries_deriv (K : ℝ) (wind : ℕ → ℤ) {γ : ℝ → ℝ × ℝ}
    (hγ : AnalyticAt ℝ γ 0) (j : ℕ) :
    complexLaurentDerivation (arcExpSeries K wind γ j) =
      arcExpSeries K wind γ j * complexLaurentDerivation (arcIAngleSeries K wind γ j) :=
  borel_deriv_exp (analyticAt_const.mul (analyticAt_complex_cast (arcAngle_analytic hγ j)))

lemma arcAngle_mod_period (K : ℝ) {q : ℕ} {wind : ℕ → ℤ} {γ : ℝ → ℝ × ℝ}
    (hq : 0 < q) (hwind : ∀ j, wind (j+q) = wind j)
    (h₀ : ∀ᶠ t in 𝓝 (0 : ℝ), arcAngle K wind γ q t = (γ t).1)
    (h₁ : ∀ᶠ t in 𝓝 (0 : ℝ), arcAngle K wind γ (q+1) t = (γ t).2) (j : ℕ) :
    arcAngle K wind γ j =ᶠ[𝓝 (0 : ℝ)] arcAngle K wind γ (j%q) := by
  filter_upwards [h₀,h₁] with t ht₀ ht₁
  exact liftedAngle_mod_period K wind (γ t).1 (γ t).2 q hq hwind ht₀ ht₁ j

lemma arcIAngleSeries_mod_period (K : ℝ) {q : ℕ} {wind : ℕ → ℤ} {γ : ℝ → ℝ × ℝ}
    (hq : 0 < q) (hwind : ∀ j, wind (j+q) = wind j)
    (h₀ : ∀ᶠ t in 𝓝 (0 : ℝ), arcAngle K wind γ q t = (γ t).1)
    (h₁ : ∀ᶠ t in 𝓝 (0 : ℝ), arcAngle K wind γ (q+1) t = (γ t).2) (j : ℕ) :
    arcIAngleSeries K wind γ j = arcIAngleSeries K wind γ (j%q) := by
  apply borel_congr_nhds
  exact (arcAngle_mod_period K hq hwind h₀ h₁ j).mono
    (fun _ ht => congrArg (fun r : ℝ => Complex.I * (r : ℂ)) ht)

lemma arcExpSeries_mod_period (K : ℝ) {q : ℕ} {wind : ℕ → ℤ} {γ : ℝ → ℝ × ℝ}
    (hq : 0 < q) (hwind : ∀ j, wind (j+q) = wind j)
    (h₀ : ∀ᶠ t in 𝓝 (0 : ℝ), arcAngle K wind γ q t = (γ t).1)
    (h₁ : ∀ᶠ t in 𝓝 (0 : ℝ), arcAngle K wind γ (q+1) t = (γ t).2) (j : ℕ) :
    arcExpSeries K wind γ j = arcExpSeries K wind γ (j%q) := by
  apply borel_congr_nhds
  exact (arcAngle_mod_period K hq hwind h₀ h₁ j).mono
    (fun _ ht => congrArg (fun r : ℝ => Complex.exp (Complex.I * (r : ℂ))) ht)

lemma arc_exp_series_ne_zero (K : ℝ) (wind : ℕ → ℤ) (γ : ℝ → ℝ × ℝ) (j : ℕ) :
    arcExpSeries K wind γ j ≠ 0 := borel_exp_ne_zero 0 _

lemma arcAngleSeries_mem_of_iAngleSeries_mem (K : ℝ) (wind : ℕ → ℤ) (γ : ℝ → ℝ × ℝ) (j : ℕ)
    (E : IntermediateField ℂ (LaurentSeries ℂ)) (h : arcIAngleSeries K wind γ j ∈ E) :
    arcAngleSeries K wind γ j ∈ E := by
  rw [arcIAngleSeries_eq] at h
  have hn : algebraMap ℂ (LaurentSeries ℂ) Complex.I ≠ 0 := (_root_.map_ne_zero _).mpr Complex.I_ne_zero
  have hdiv := E.div_mem h (E.algebraMap_mem Complex.I)
  rwa [mul_div_cancel_left₀ _ hn] at hdiv

/-- The trigonometric algebra controls the derivative of every lifted angle. -/
theorem scaled_angle_deriv_mem (K : ℝ) (wind : ℕ → ℤ) {γ : ℝ → ℝ × ℝ}
    (hγ : AnalyticAt ℝ γ 0) (E : IntermediateField ℂ (LaurentSeries ℂ))
    (hfst : realBorel 0 (fun t => (γ t).1) ∈ E)
    (hsnd : realBorel 0 (fun t => (γ t).2) ∈ E)
    (hsin : ∀ j, realBorel 0 (fun t => Real.sin (angleSignal K wind j (γ t))) ∈ E)
    (hcos : ∀ j, realBorel 0 (fun t => Real.cos (angleSignal K wind j (γ t))) ∈ E)
    (s : LaurentSeries ℂ)
    (hdfst : s * complexLaurentDerivation (realBorel 0 (fun t => (γ t).1)) ∈ E)
    (hdsnd : s * complexLaurentDerivation (realBorel 0 (fun t => (γ t).2)) ∈ E)
    (j : ℕ) : s * complexLaurentDerivation (arcAngleSeries K wind γ j) ∈ E := by
  have hana : AnalyticAt ℝ (angleSignal K wind j) (γ 0) := liftedAngle_analyticAt K wind (γ 0) j
  have hdiff := taylor_deriv_plane_comp hana hγ
  change s * complexLaurentDerivation (realBorel 0 (angleSignal K wind j ∘ γ)) ∈ E
  rw [hdiff, mul_add, mul_left_comm s, mul_left_comm s]
  have hdir (v : ℝ × ℝ) : realBorel 0 (directionDerivative v (angleSignal K wind j) ∘ γ) ∈ E :=
    (trigonometric_eval_mem K wind 0 γ hγ E hfst hsnd hsin hcos
      (trigonometricAlgebra_direction_closed K wind v (angleSignal_mem_trigonometricAlgebra K wind j)).2).2
  exact E.add_mem (E.mul_mem (hdir (1,0)) hdfst) (E.mul_mem (hdir (0,1)) hdsnd)

end OMA.StandardMap
end

section
open Set

namespace OMA.StandardMap

open MO145533Proof

variable {C F : Type*} [Field C] [Field F] [Algebra C F]

/-- Elements whose ambient derivative lies in a given intermediate field form a field. -/
def derivationPreimageField (D : Derivation C F F) (L : IntermediateField C F) :
    IntermediateField C F where
  toSubalgebra := {
    carrier := {x | x ∈ L ∧ D x ∈ L}
    add_mem' := by
      intro x y hx hy
      exact ⟨L.add_mem hx.1 hy.1, by rw [map_add]; exact L.add_mem hx.2 hy.2⟩
    zero_mem' := ⟨L.zero_mem, by simp⟩
    one_mem' := ⟨L.one_mem, by simp⟩
    mul_mem' := by
      intro x y hx hy
      refine ⟨L.mul_mem hx.1 hy.1, ?_⟩
      rw [D.leibniz]
      simpa only [smul_eq_mul] using L.add_mem (L.mul_mem hx.1 hy.2) (L.mul_mem hy.1 hx.2)
    algebraMap_mem' := by
      intro c
      exact ⟨L.algebraMap_mem c, by simp⟩ }
  inv_mem' x hx := by
    change x ∈ L ∧ D x ∈ L at hx
    change x⁻¹ ∈ L ∧ D x⁻¹ ∈ L
    by_cases hx0 : x = 0
    · simp [hx0]
    · constructor
      · exact L.inv_mem hx.1
      · rw [derivation_inv_field D hx0]
        exact L.div_mem (L.neg_mem hx.2) (by simpa [pow_two] using L.mul_mem (L.mul_mem hx.1 hx.1) L.one_mem)

/-- A generatorwise derivative condition implies closure of its generated intermediate field. -/
lemma derivation_maps_adjoin (D : Derivation C F F) (S : Set F)
    (hS : ∀ s ∈ S, D s ∈ IntermediateField.adjoin C S)
    (x : IntermediateField.adjoin C S) : D x ∈ IntermediateField.adjoin C S := by
  let P := derivationPreimageField D (IntermediateField.adjoin C S)
  have hle : IntermediateField.adjoin C S ≤ P :=
    IntermediateField.adjoin_le_iff.mpr (fun s hs => ⟨IntermediateField.subset_adjoin C _ hs, hS s hs⟩)
  exact (hle x.property).2

/-- Restrict an ambient derivation to the field generated by a finite stable set. -/
noncomputable def restrictDerivationAdjoin (D : Derivation C F F) (S : Set F)
    (hS : ∀ s ∈ S, D s ∈ IntermediateField.adjoin C S) :
    Derivation C (IntermediateField.adjoin C S) (IntermediateField.adjoin C S) := by
  let L := IntermediateField.adjoin C S
  have hclosed : ∀ x : L, D (x : F) ∈ L := fun x => derivation_maps_adjoin D S hS x
  exact
    { toLinearMap :=
        { toFun := fun x => ⟨D x, hclosed x⟩
          map_add' := fun x y => Subtype.ext (map_add D (x : F) (y : F))
          map_smul' := fun c x => Subtype.ext (D.map_smul c (x : F)) }
      map_one_eq_zero' := Subtype.ext D.map_one_eq_zero
      leibniz' := fun x y => Subtype.ext (D.leibniz (x : F) (y : F)) }

/-- Ambient constants characterize the kernel of the restricted derivation as well. -/
lemma restrictDerivationAdjoin_kernel (D : Derivation C F F) (S : Set F)
    (hS : ∀ s ∈ S, D s ∈ IntermediateField.adjoin C S)
    (hker : ∀ a : F, D a = 0 ↔ ∃ c : C, a = algebraMap C F c)
    (x : IntermediateField.adjoin C S) :
    restrictDerivationAdjoin D S hS x = 0 ↔
      ∃ c : C, x = algebraMap C (IntermediateField.adjoin C S) c := by
  constructor
  · intro hx
    have hxF : D (x : F) = 0 := by
      have := congrArg Subtype.val hx
      exact this
    obtain ⟨c, hc⟩ := (hker (x : F)).mp hxF
    refine ⟨c, ?_⟩
    apply Subtype.ext
    simpa using hc
  · rintro ⟨c, rfl⟩
    exact (restrictDerivationAdjoin D S hS).map_algebraMap c

/-- Any root of a monic quadratic over a subfield is algebraic over that subfield. -/
lemma isAlgebraic_of_monic_quadratic {a : C} (z : F)
    (h : z ^ 2 - algebraMap C F a * z - 1 = 0) : IsAlgebraic C z := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X - 1, ?_, ?_⟩
  · intro hz
    have hdeg : (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X - 1).natDegree = 2 := by
      have hlow : (Polynomial.C a * Polynomial.X + 1).natDegree ≤ 1 := by
        have hm : (Polynomial.C a * Polynomial.X).natDegree ≤ 1 := by
          calc
            _ ≤ (Polynomial.C a).natDegree + Polynomial.X.natDegree := Polynomial.natDegree_mul_le
            _ ≤ 1 := by simp
        calc
          _ ≤ max (Polynomial.C a * Polynomial.X).natDegree (Polynomial.natDegree (1 : Polynomial C)) :=
            Polynomial.natDegree_add_le _ _
          _ ≤ 1 := max_le hm (by norm_num)
      rw [show Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X - 1 =
        Polynomial.X ^ 2 - (Polynomial.C a * Polynomial.X + 1) by ring,
        Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · simp
      · simpa using hlow
    rw [hz] at hdeg
    norm_num at hdeg
  · simp only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, map_one]
    simpa using h

end OMA.StandardMap
end

section
namespace OMA.StandardMap.AdjoinTuples

variable {C F : Type*} [Field C] [Field F] [Algebra C F]

noncomputable def fieldOf (n : ℕ) (y z : Fin n → F) : IntermediateField C F :=
  IntermediateField.adjoin C (Set.range y ∪ Set.range z)

noncomputable def promote {n : ℕ} (y z : Fin n → F) :
    Fin n → fieldOf (C := C) n y z := fun i =>
  ⟨y i, IntermediateField.subset_adjoin C _ (Set.mem_union_left _ (Set.mem_range_self i))⟩

noncomputable def promoteRight {n : ℕ} (y z : Fin n → F) :
    Fin n → fieldOf (C := C) n y z := fun i =>
  ⟨z i, IntermediateField.subset_adjoin C _ (Set.mem_union_right _ (Set.mem_range_self i))⟩

theorem adjoin_promoted_eq_top {n : ℕ} (y z : Fin n → F) :
    IntermediateField.adjoin C
      (Set.range (promote (C := C) y z) ∪ Set.range (promoteRight (C := C) y z)) = ⊤ := by
  let E := fieldOf (C := C) n y z
  let φ : E →ₐ[C] F := IsScalarTower.toAlgHom C E F
  have himage : φ '' (Set.range (promote (C := C) y z) ∪
      Set.range (promoteRight (C := C) y z)) = Set.range y ∪ Set.range z := by
    ext x
    simp only [Set.mem_image, Set.mem_union, Set.mem_range]
    constructor
    · rintro ⟨v, ⟨i, rfl⟩ | ⟨i, rfl⟩, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨promote (C := C) y z i, Or.inl ⟨i, rfl⟩, rfl⟩
      · exact ⟨promoteRight (C := C) y z i, Or.inr ⟨i, rfl⟩, rfl⟩
  have hmap : (IntermediateField.adjoin C
      (Set.range (promote (C := C) y z) ∪ Set.range (promoteRight (C := C) y z))).map φ = E := by
    rw [IntermediateField.adjoin_map, himage]
    rfl
  have htop : (⊤ : IntermediateField C E).map φ = E := by
    ext x
    simp [IntermediateField.mem_map, φ]
  apply IntermediateField.map_injective φ
  rw [hmap, htop]

theorem map_adjoin_promoted_left {n : ℕ} (y z : Fin n → F) :
    (IntermediateField.adjoin C (Set.range (promote (C := C) y z))).map
        (IsScalarTower.toAlgHom C (fieldOf (C := C) n y z) F) =
      IntermediateField.adjoin C (Set.range y) := by
  rw [IntermediateField.adjoin_map]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨v, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨promote (C := C) y z i, ⟨i, rfl⟩, rfl⟩

end OMA.StandardMap.AdjoinTuples
end

section
open Function Set
open MO145533Proof

namespace OMA.StandardMap

/-- An algebraic family of exponentials cannot contain a nonconstant angle in an Ax field. -/
theorem no_nonconstant_algebraic_exp_family {C L : Type*} [Field C] [CharZero C]
    [Field L] [CharZero L] [Algebra C L] {n : ℕ} (D : Derivation C L L)
    (hker : ∀ a : L, D a = 0 ↔ ∃ c : C, a = algebraMap C L c)
    (y z : Fin n → L) (hz : ∀ i, z i ≠ 0)
    (hDz : ∀ i, D (z i) / z i = D (y i))
    (hgen : IntermediateField.adjoin C (range y ∪ range z) = ⊤)
    (hAlg : ∀ i, IsAlgebraic (IntermediateField.adjoin C (range y)) (z i)) :
    ∀ i, D (y i) = 0 := by
  classical
  by_contra! hnot
  obtain ⟨i, hi⟩ := hnot
  obtain ⟨κ, a, ha, hspan, hind⟩ := exists_linearIndependent' ℚ (fun i => D (y i))
  let : Finite κ := Finite.of_injective a ha
  let : Fintype κ := Fintype.ofFinite κ
  let r := Fintype.card κ
  let e : Fin r ≃ κ := (Fintype.equivFin κ).symm
  let w : Fin r → L := y ∘ a ∘ e
  let v : Fin r → L := z ∘ a ∘ e
  have hDspan : Submodule.span ℚ (range (fun j => D (w j))) =
      Submodule.span ℚ (range (fun j => D (y j))) := by
    change Submodule.span ℚ (range (((fun j => D (y j)) ∘ a) ∘ e)) = _
    rw [e.surjective.range_comp]
    exact hspan
  have hindw : LinearIndependent ℚ (fun j => D (w j)) := hind.comp e e.injective
  have hr : 1 ≤ r := by
    by_contra! h
    have hzcard : r = 0 := by omega
    have hempty : IsEmpty (Fin r) := ⟨fun j => by have := j.isLt; omega⟩
    have hzero : D (y i) ∈ (⊥ : Submodule ℚ L) := by
      have hm := Submodule.subset_span (R := ℚ) (mem_range_self i : D (y i) ∈ range (fun j => D (y j)))
      rw [← hDspan, Set.range_eq_empty, Submodule.span_empty] at hm
      exact hm
    apply hi
    simpa using hzero
  let s : Finset L := Finset.univ.image w
  let E : IntermediateField C L := IntermediateField.adjoin C (s : Set L)
  let V := Submodule.span ℚ (range w)
  let dQ : L →ₗ[ℚ] L := D.toLinearMap.restrictScalars ℚ
  have hyE : ∀ j, y j ∈ E := by
    intro j
    have hDj : D (y j) ∈ V.map dQ := by
      dsimp only [V]
      rw [Submodule.map_span, ← Set.range_comp]
      change D (y j) ∈ Submodule.span ℚ (range (fun k => D (w k)))
      rw [hDspan]
      exact Submodule.subset_span (mem_range_self j)
    obtain ⟨x, hxV, hDx⟩ := hDj
    have hVE : V ≤ E.toSubalgebra.toSubmodule.restrictScalars ℚ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      exact IntermediateField.subset_adjoin C _ (Finset.mem_image_of_mem w (Finset.mem_univ k))
    have hxE : x ∈ E := hVE hxV
    have hdiff : D (y j - x) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hDx.symm
    obtain ⟨c,hc⟩ := (hker _).mp hdiff
    rw [← sub_add_cancel (y j) x, hc]
    exact E.add_mem (E.algebraMap_mem c) hxE
  have hle : IntermediateField.adjoin C (range y) ≤ E :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨j,rfl⟩; exact hyE j)
  have hzE (j : Fin n) : IsAlgebraic E (z j) :=
    isAlgebraic_of_le hle (hAlg j)
  let gens : Finset L := Finset.univ.image y ∪ Finset.univ.image z
  have hgens : IntermediateField.adjoin C (gens : Set L) = ⊤ := by
    simpa only [gens, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ] using hgen
  have hall : ∀ x : L, IsAlgebraic E x := by
    have hEgens : IntermediateField.adjoin E (gens : Set L) = ⊤ := by
      rw [eq_top_iff]
      have hh : IntermediateField.adjoin C (gens : Set L) ≤
          (IntermediateField.adjoin E (gens : Set L)).restrictScalars C := by
        apply IntermediateField.adjoin_le_iff.mpr
        exact IntermediateField.subset_adjoin E _
      rw [hgens] at hh
      intro x _
      exact hh IntermediateField.mem_top
    have hgensAlg : ∀ x ∈ gens, IsAlgebraic E x := by
      intro x hx
      rcases Finset.mem_union.mp hx with hy | hz'
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
        exact (isAlgebraic_algebraMap (⟨y j,hyE j⟩ : E))
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz'
        exact hzE j
    have : FiniteDimensional E L := finiteDimensional_of_adjoin_algebraic gens hEgens hgensAlg
    exact fun x => (Algebra.IsIntegral.isIntegral x).isAlgebraic
  have hAx := ax_schanuel_dim_le D hker gens s hgens hall hr w v
    (fun j => hz (a (e j))) (fun j => hDz (a (e j))) hindw
  have hcard : s.card ≤ r := Finset.card_image_le.trans (by simp [r])
  omega

end OMA.StandardMap
end

section
open OMA.StandardMap.Taylor
open MO145533Proof

namespace OMA.StandardMap

/-- A type alias lets the algebra structure supply scalar multiplication uniformly. -/
def AxSeries := LaurentSeries ℂ

noncomputable instance : Field AxSeries := inferInstanceAs (Field (LaurentSeries ℂ))

noncomputable instance : Algebra ℂ AxSeries := inferInstanceAs (Algebra ℂ (LaurentSeries ℂ))

def asAxSeries (x : LaurentSeries ℂ) : AxSeries := x

def asLaurentSeries (x : AxSeries) : LaurentSeries ℂ := x

noncomputable def scaledSeriesDerivation (s : AxSeries) : Derivation ℂ AxSeries AxSeries where
  toFun f := asAxSeries (asLaurentSeries s * complexLaurentDerivation (asLaurentSeries f))
  map_one_eq_zero' := by
    change asLaurentSeries s * complexLaurentDerivation (1 : LaurentSeries ℂ) = 0
    rw [complexLaurentDerivation.map_one_eq_zero, mul_zero]
  map_add' f g := by
    change asLaurentSeries s * complexLaurentDerivation (asLaurentSeries f + asLaurentSeries g) =
      asLaurentSeries s * complexLaurentDerivation (asLaurentSeries f) +
        asLaurentSeries s * complexLaurentDerivation (asLaurentSeries g)
    rw [map_add, mul_add]
  map_smul' c f := by
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]
    change asLaurentSeries s * laurentDeriv (algebraMap ℂ (LaurentSeries ℂ) c * asLaurentSeries f) =
      algebraMap ℂ (LaurentSeries ℂ) c * (asLaurentSeries s * laurentDeriv (asLaurentSeries f))
    rw [LaurentSeries.algebraMap_apply, laurentDeriv_smul]
    ring
  leibniz' f g := by
    change asLaurentSeries s * laurentDeriv (asLaurentSeries f * asLaurentSeries g) =
      asLaurentSeries f * (asLaurentSeries s * laurentDeriv (asLaurentSeries g)) +
        asLaurentSeries g * (asLaurentSeries s * laurentDeriv (asLaurentSeries f))
    rw [laurentDeriv_mul]
    ring

lemma scaledSeriesDerivation_apply (s f : AxSeries) :
    asLaurentSeries (scaledSeriesDerivation s f) =
      asLaurentSeries s * complexLaurentDerivation (asLaurentSeries f) := rfl

lemma scaledSeriesDerivation_kernel {s : AxSeries} (hs : s ≠ 0) (f : AxSeries) :
    scaledSeriesDerivation s f = 0 ↔ ∃ c : ℂ, f = algebraMap ℂ AxSeries c := by
  change asLaurentSeries s * complexLaurentDerivation (asLaurentSeries f) = 0 ↔
    ∃ c : ℂ, asLaurentSeries f = algebraMap ℂ (LaurentSeries ℂ) c
  rw [mul_eq_zero, or_iff_right (show asLaurentSeries s ≠ 0 from hs)]
  exact complexLaurentDerivation_kernel (asLaurentSeries f)

end OMA.StandardMap
end

section
open Filter Function Set
open scoped Topology
open OMA.StandardMap.Taylor
open OMA.StandardMap.TrigSeries

namespace OMA.StandardMap

set_option maxHeartbeats 2000000 in
/-- Ax–Schanuel excludes a nonconstant analytic arc of lifted standard-map seeds. -/
theorem endpoint_rigidity : HasEndpointRigidity := by
  intro K q m hK hq γ hγ hlevel
  classical
  by_contra hnonconstant_right
  have hnonconstant : ¬ (∀ᶠ t in 𝓝 (0 : ℝ), γ t = γ 0) :=
    fun h => hnonconstant_right (h.filter_mono nhdsWithin_le_nhds)
  let wind := extendedWind m
  have hw (j : ℕ) : wind (j+q) = wind j := extendedWind_add_period m j
  let F : PlaneFunction := angleSignal K wind q - Prod.fst
  let G : PlaneFunction := angleSignal K wind (q+1) - Prod.snd
  have hF (p : ℝ × ℝ) : AnalyticAt ℝ F p :=
    (liftedAngle_analyticAt K wind p q).sub analyticAt_fst
  have hG (p : ℝ × ℝ) : AnalyticAt ℝ G p :=
    (liftedAngle_analyticAt K wind p (q+1)).sub analyticAt_snd
  have hFnonzero : ∃ p, F p ≠ 0 := by
    obtain ⟨a,b,h⟩ := lifted_endpoint_not_identically_zero K wind q hq
    exact ⟨(a,b), sub_ne_zero.mpr h⟩
  have hFalg : F ∈ trigonometricAlgebra K wind :=
    (trigonometricAlgebra K wind).sub_mem (angleSignal_mem_trigonometricAlgebra K wind q)
      (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl rfl))))
  have hFright : ∀ᶠ t in 𝓝[>] (0 : ℝ), (F ∘ γ) t = 0 := by
    filter_upwards [hlevel] with t ht
    change (F (γ t))^2 + (G (γ t))^2 = 0 at ht
    change F (γ t) = 0
    nlinarith [sq_nonneg (G (γ t))]
  have hGright : ∀ᶠ t in 𝓝[>] (0 : ℝ), (G ∘ γ) t = 0 := by
    filter_upwards [hlevel] with t ht
    change (F (γ t))^2 + (G (γ t))^2 = 0 at ht
    change G (γ t) = 0
    nlinarith [sq_nonneg (F (γ t))]
  have hFzero := analytic_eventually_zero_of_right ((hF (γ 0)).comp hγ) hFright
  have hGzero := analytic_eventually_zero_of_right ((hG (γ 0)).comp hγ) hGright
  have hreturn₀ : ∀ᶠ t in 𝓝 (0 : ℝ), arcAngle K wind γ q t = (γ t).1 :=
    hFzero.mono (fun _ ht => sub_eq_zero.mp ht)
  have hreturn₁ : ∀ᶠ t in 𝓝 (0 : ℝ), arcAngle K wind γ (q+1) t = (γ t).2 :=
    hGzero.mono (fun _ ht => sub_eq_zero.mp ht)
  let u : ℕ → AxSeries := fun j => asAxSeries (arcAngleSeries K wind γ j)
  let y : ℕ → AxSeries := fun j => asAxSeries (arcIAngleSeries K wind γ j)
  let z : ℕ → AxSeries := fun j => asAxSeries (arcExpSeries K wind γ j)
  let yq : Fin q → AxSeries := fun i => y i.val
  let zq : Fin q → AxSeries := fun i => z i.val
  let S := range yq ∪ range zq
  let A := IntermediateField.adjoin ℂ (range yq)
  let E := IntermediateField.adjoin ℂ S
  have hAE : A ≤ E := IntermediateField.adjoin.mono ℂ _ _ subset_union_left
  have hyA (j : ℕ) : y j ∈ A := by
    change arcIAngleSeries K wind γ j ∈ A
    rw [arcIAngleSeries_mod_period K hq hw hreturn₀ hreturn₁ j]
    exact IntermediateField.subset_adjoin ℂ _ (mem_range_self (⟨j%q,Nat.mod_lt _ hq⟩ : Fin q))
  have hzE (j : ℕ) : z j ∈ E := by
    change arcExpSeries K wind γ j ∈ E
    rw [arcExpSeries_mod_period K hq hw hreturn₀ hreturn₁ j]
    exact IntermediateField.subset_adjoin ℂ _ (Or.inr (mem_range_self (⟨j%q,Nat.mod_lt _ hq⟩ : Fin q)))
  have huA (j : ℕ) : u j ∈ A := arcAngleSeries_mem_of_iAngleSeries_mem K wind γ j A (hyA j)
  have hsinE (j : ℕ) : realBorel 0 (fun t => Real.sin (arcAngle K wind γ j t)) ∈ E := by
    exact taylor_real_sin_mem (arcAngle_analytic hγ j).contDiffAt E (hzE j)
  have hcosE (j : ℕ) : realBorel 0 (fun t => Real.cos (arcAngle K wind γ j t)) ∈ E := by
    exact taylor_real_cos_mem (arcAngle_analytic hγ j).contDiffAt E (hzE j)
  have hsinA (j : ℕ) : realBorel 0 (fun t => Real.sin (arcAngle K wind γ j t)) ∈ A := by
    cases j with
    | zero =>
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
      have hs : realBorel 0 (fun t => Real.sin (arcAngle K wind γ 0 t)) =
          realBorel 0 (fun t => Real.sin (arcAngle K wind γ (k+1) t)) := by
        apply realBorel_congr
        exact hreturn₀.mono (fun t ht => congrArg Real.sin (show arcAngle K wind γ 0 t =
          arcAngle K wind γ (k+1) t from by
            change (γ t).1 = arcAngle K wind γ k.succ t
            rw [← hk]
            exact ht.symm))
      rw [hs]
      exact sine_series_mem_of_angle_series_mem K hK wind hγ A k (huA k) (huA (k+1)) (huA (k+2))
    | succ k => exact sine_series_mem_of_angle_series_mem K hK wind hγ A k (huA k) (huA (k+1)) (huA (k+2))
  have hfstE : realBorel 0 (fun t => (γ t).1) ∈ E := hAE (huA 0)
  have hsndE : realBorel 0 (fun t => (γ t).2) ∈ E := hAE (huA 1)
  obtain ⟨s,hs,hds₀,hds₁,hdsOne⟩ := exists_seed_normalization K wind hF hFnonzero hFalg hγ
    hFzero hnonconstant E hfstE hsndE hsinE hcosE
  let D := scaledSeriesDerivation (asAxSeries s)
  have hD (f : AxSeries) : asLaurentSeries (D f) = s * complexLaurentDerivation (asLaurentSeries f) := rfl
  have hker (f : AxSeries) : D f = 0 ↔ ∃ c : ℂ, f = algebraMap ℂ AxSeries c :=
    scaledSeriesDerivation_kernel hs f
  have hDu (j : ℕ) : D (u j) ∈ E :=
    scaled_angle_deriv_mem K wind hγ E hfstE hsndE hsinE hcosE s hds₀ hds₁ j
  have hDy_eq (j : ℕ) : D (y j) = algebraMap ℂ AxSeries Complex.I * D (u j) := by
    have hy' : y j = algebraMap ℂ AxSeries Complex.I * u j := arcIAngleSeries_eq K wind γ j
    rw [hy', D.leibniz, D.map_algebraMap]
    simp [smul_eq_mul]
  have hDy (j : ℕ) : D (y j) ∈ E := by
    rw [hDy_eq]
    exact E.mul_mem (E.algebraMap_mem _) (hDu j)
  have hDz_eq (j : ℕ) : D (z j) = z j * D (y j) := by
    change asLaurentSeries (D (z j)) = asLaurentSeries (z j) * asLaurentSeries (D (y j))
    rw [hD,hD]
    change s * complexLaurentDerivation (arcExpSeries K wind γ j) =
      arcExpSeries K wind γ j * (s * complexLaurentDerivation (arcIAngleSeries K wind γ j))
    rw [arcExpSeries_deriv K wind hγ]
    ring
  have hmap : ∀ x ∈ S, D x ∈ E := by
    rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact hDy i.val
    · change D (z i.val) ∈ E
      rw [hDz_eq]
      exact E.mul_mem (hzE i.val) (hDy i.val)
  let DE : Derivation ℂ E E :=
    restrictDerivationAdjoin (C := ℂ) (F := AxSeries) D S hmap
  let yE : Fin q → E := fun i => ⟨yq i, hAE (hyA i.val)⟩
  let zE : Fin q → E := fun i => ⟨zq i, hzE i.val⟩
  have hEker : ∀ x : E, DE x = 0 ↔ ∃ c : ℂ, x = algebraMap ℂ E c :=
    restrictDerivationAdjoin_kernel (C := ℂ) (F := AxSeries) D S hmap hker
  have hEnz (i : Fin q) : zE i ≠ 0 := by
    intro h
    exact arc_exp_series_ne_zero K wind γ i.val (congrArg Subtype.val h)
  have hEDz (i : Fin q) : DE (zE i) / zE i = DE (yE i) := by
    apply (div_eq_iff (hEnz i)).mpr
    apply Subtype.ext
    change D (z i.val) = D (y i.val) * z i.val
    rw [hDz_eq, mul_comm]
  have hEgen : IntermediateField.adjoin ℂ (range yE ∪ range zE) = ⊤ :=
    AdjoinTuples.adjoin_promoted_eq_top yq zq
  have hEalg (i : Fin q) : IsAlgebraic (IntermediateField.adjoin ℂ (range yE)) (zE i) := by
    let B := IntermediateField.adjoin ℂ (range yE)
    let c : AxSeries := algebraMap ℂ AxSeries (2 * Complex.I) *
      asAxSeries (realBorel 0 (fun t => Real.sin (arcAngle K wind γ i.val t)))
    have hcA : c ∈ A := A.mul_mem (A.algebraMap_mem _) (hsinA i.val)
    have hcmap : (B.map (IsScalarTower.toAlgHom ℂ E AxSeries)) = A := AdjoinTuples.map_adjoin_promoted_left yq zq
    obtain ⟨cE, hcE, hc⟩ := show c ∈ B.map (IsScalarTower.toAlgHom ℂ E AxSeries) from hcmap.symm ▸ hcA
    apply isAlgebraic_of_monic_quadratic (a := (⟨cE,hcE⟩ : B))
    apply Subtype.ext
    change z i.val ^ 2 - (cE : AxSeries) * z i.val - 1 = 0
    change (cE : AxSeries) = c at hc
    rw [hc]
    let zj : LaurentSeries ℂ := arcExpSeries K wind γ i.val
    let cj : LaurentSeries ℂ := algebraMap ℂ (LaurentSeries ℂ) (2 * Complex.I) *
      realBorel 0 (fun t => Real.sin (arcAngle K wind γ i.val t))
    have hquad : zj ^ 2 - cj * zj - 1 = 0 := by
      simpa only [zj, cj, arcExpSeries, realBorel, Complex.ofReal_sin, LaurentSeries.algebraMap_apply] using
        taylor_exp_i_quadratic (arcAngle_analytic hγ i.val).contDiffAt
    exact congrArg asAxSeries hquad
  have hzeroE := no_nonconstant_algebraic_exp_family DE hEker yE zE hEnz hEDz hEgen hEalg
  have hzero (j : ℕ) : D (y j) = 0 := by
    change D (asAxSeries (arcIAngleSeries K wind γ j)) = 0
    rw [arcIAngleSeries_mod_period K hq hw hreturn₀ hreturn₁ j]
    exact congrArg Subtype.val (hzeroE ⟨j%q,Nat.mod_lt _ hq⟩)
  have hzeroU (j : ℕ) : D (u j) = 0 := by
    have he := hzero j
    rw [hDy_eq] at he
    exact (mul_eq_zero.mp he).resolve_left ((_root_.map_ne_zero _).mpr Complex.I_ne_zero)
  rcases hdsOne with h | h
  · exact (show (0 : AxSeries) ≠ 1 from zero_ne_one) ((hzeroU 0).symm.trans h)
  · exact (show (0 : AxSeries) ≠ 1 from zero_ne_one) ((hzeroU 1).symm.trans h)

end OMA.StandardMap
end

section
open Filter Set
open scoped Real Topology

namespace OMA.StandardMap

noncomputable def pairToEuclidean : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.toLinearEquiv).trans
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm).toContinuousLinearEquiv

theorem hasPlaneCurveSelection_from_analytic_plane_level_curve_selection : HasPlaneCurveSelection := by
  intro F z hF hnonconstant hacc
  let e := pairToEuclidean
  let G : EuclideanSpace ℝ (Fin 2) → ℝ := fun y => F (e.symm y)
  let w := e z
  have hG : AnalyticAt ℝ G w := by
    apply hF.comp
    exact e.symm.toContinuousLinearMap.analyticAt w
  have hnonconstantG : ¬ ∀ᶠ y in 𝓝 w, G y = G w := by
    intro h
    apply hnonconstant
    have h' : ∀ᶠ x in 𝓝 z, G (e x) = G w := e.continuousAt.eventually h
    filter_upwards [h'] with x hx
    simpa [G, w, e] using hx
  have haccG : w ∈ closure {y | G y = G w ∧ y ≠ w} := by
    let A : Set (ℝ × ℝ) := {p | F p = F z ∧ p ≠ z}
    have himage : e '' A ⊆ {y | G y = G w ∧ y ≠ w} := by
      rintro y ⟨p, hp, rfl⟩
      refine ⟨?_, ?_⟩
      · simpa [G, w, e] using hp.1
      · intro h
        apply hp.2
        exact e.injective (by simpa [w, e] using h)
    have hmap : Set.image e (closure A) ⊆ closure (Set.image e A) :=
      image_closure_subset_closure_image (f := e) (s := A) e.continuous
    have hm : e z ∈ Set.image e (closure A) := ⟨z, hacc, rfl⟩
    have hm' : w ∈ closure (Set.image e A) := hmap hm
    exact closure_mono himage hm'
  obtain ⟨γ, epsilon, hepsilon, hγ, hγ0, hγpts⟩ :=
    Transformer.Normalization.analytic_plane_level_curve_selection G w hG hnonconstantG
      (C := Fin.elim0) (hC := fun i => Fin.elim0 i)
      (requirement := Fin.elim0) (hacc := by simpa using haccG)
  let η : ℝ → ℝ × ℝ := fun t => e.symm (γ t)
  have hη : AnalyticAt ℝ η 0 := by
    exact (e.symm.toContinuousLinearMap.analyticAt (γ 0)).comp
      (f := γ) (x := 0) hγ
  have hη0 : η 0 = z := by
    simp [η, hγ0, w, e]
  have hsmall : Ioo (0 : ℝ) epsilon ∈ 𝓝[>] (0 : ℝ) := by
    change (Ioi (0 : ℝ) ∩ Iio epsilon) ∈ 𝓝[Ioi (0 : ℝ)] (0 : ℝ)
    exact inter_mem_nhdsWithin _ (Iio_mem_nhds hepsilon)
  refine ⟨η, hη, hη0, ?_⟩
  filter_upwards [hsmall] with t ht
  obtain ⟨hlevel, hne, _⟩ := hγpts t ht
  refine ⟨?_, ?_⟩
  · change F (e.symm (γ t)) = F (e.symm (e z)) at hlevel
    simpa [w] using hlevel
  · intro h
    have heq : e.symm (γ t) = e.symm (e z) := by
      simpa [η] using h
    have hγeq : γ t = e z := e.symm.injective heq
    exact hne (by simpa [w] using hγeq)

end OMA.StandardMap
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304010.main) :=
  OMA.StandardMap.disproof_of_plane_inputs
    OMA.StandardMap.hasPlaneCurveSelection_from_analytic_plane_level_curve_selection
    OMA.StandardMap.endpoint_rigidity
