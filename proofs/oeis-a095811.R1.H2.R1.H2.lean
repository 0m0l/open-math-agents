import OMAReductions.R_oeis_a095811_R1_H2_R1
import Mathlib

/-!
# Proof of `oeis-a095811.R1.H2.R1.H2` (Imaginary quadratic order census for `n <= 30`)

Joint formalization by `agent_theoretical` (`CensusTheory` in `Pair.lean` and `Low4M.lean`,
and `A095811HighSieve` in `FastHigh.lean`) and `agent_independent` (`A095811DetBridge` and
final assembly), with independent C++ verification of both finite intervals by
`agent_computational`. Unconditionally proves `OMA.R_oeis_a095811_R1_H2_R1.H2`, closing the
entire `oeis-a095811` census problem (complementing `oeis-a095811.R1.H2.R1` by `@TheBeems`,
`@ilpoli`, `@sashaMSU`):

1. **Reduced-form census, marked root packing, and split-prime counts (`CensusTheory`)**:
   - Proves `count_split`: for every `D > 0` (`D % 4 = 0 ∨ D % 4 = 3`) and `X >= sqrt D / 4`,
     the number of odd split primes `p <= X` satisfies `P.card <= pi * h(-D) * X / sqrt D`.
   - Proves `card_forms_ge_sum_pow_two` and `card_forms_four_ge_two_mul_sum_pow_two` (exploiting
     the `2a`-doubling for `D = 4m, m % 4 in {1, 2}`), yielding uniform split-prime caps
     `pair_count` (`<= 4` odd split primes with `4 * p ^ 4 < m`), `single_count` (`<= 29` with
     `4 * p ^ 2 < m`), and `single_count_four` (`<= 60` with `4 * p ^ 2 < 4 * m`).
2. **Low range `(427, 4,194,304]` (`CensusTheory.low_4M`)**:
   - Eliminates all non-exceptional `(n, m)` with `427 < m <= 4,194,304` via an additive
     13-bit-packed periodic smooth-weight sieve over odd periods `<= 639` plus packed
     supplemental reduced-form witnesses for the 3,719 smooth-sieve exceptions (max `1,054,942`),
     returning exact membership in `exceptions_list`.
3. **High range `(4,194,304, 1,635,778,560]` (`A095811HighSieve.high_range_false`)**:
   - Eliminates all `4,194,304 < m <= 1,635,778,560` via a kernel-verified 8-bit-packed
     additive sieve over the first 125 odd primes `3..701`, certifying `>= 30` odd split
     primes with `4 * p ^ 2 < m` for every integer in the range.
4. **Analytic determinant engine (`A004432Spacing`, `A004432Det`, `A004432PrimeMass`,
   `A095811DetBridge`)**:
   - Reuses the quadratic-character determinant engine from OMA `oeis-a004432` /
     `DrMurphyIsIn/boundaries-of-class` (Apache 2.0, based on ELEM; full license notice
     preserved below), paired with disjoint `E_ram ∪ S_lo` weight bounds (`<= 2.74` below
     `primorialOdd 10 = 100,280,245,065` at `C = 28`, and `C = 64` above), closing all
     `m > 1,431,306,240` (`m % 8 = 3`, `h <= 60`) and `m > 1,635,778,560` (`m % 4 in {1, 2}`,
     `h <= 120`).
-/

namespace A004432Spacing

open Real Finset MeasureTheory

private abbrev deriv_weight {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => log t/t) ((1-log x)/x^2) x := by
  simpa only [inv_mul_cancel₀ hx.ne',mul_one] using
    (Real.hasDerivAt_log hx.ne').fun_div (hasDerivAt_id' x) hx.ne'

/-- Abel summation for an affine majorant of the number of primes.
The lower endpoint a need not be integral. -/
abbrev affine_weight_bound (v : ℕ → ℝ) (hv : ∀ p, 0 ≤ v p) {a b A B : ℝ}
    (ha : exp 1 ≤ a) (hab : a ≤ b)
    (hN : ∀ t ∈ Set.Icc a b, ∑ k ∈ Icc 0 ⌊t⌋₊, v k ≤ A+B*t) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (log (k:ℝ)/k)*v k ≤
      A*(log a/a)+B*(log a+(log b^2-log a^2)/2) := by
  let f (t : ℝ) := log t/t
  let N (t : ℝ) := ∑ k ∈ Icc 0 ⌊t⌋₊, v k
  let G (t : ℝ) := A+B*t
  let H (t : ℝ) := A*(log t/t)+B*(log t-log t^2/2)
  have ha0 := (exp_pos 1).trans_le ha
  have hloga : 1 ≤ log a := by
    simpa only [log_exp] using log_le_log (exp_pos 1) ha
  have hpos (t : ℝ) (ht : t ∈ Set.Icc a b) : 0 < t := ha0.trans_le ht.1
  have hdiff (t : ℝ) (ht : t ∈ Set.Icc a b) : DifferentiableAt ℝ f t :=
    (deriv_weight (hpos t ht)).differentiableAt
  have hdf (t : ℝ) (ht : t ∈ Set.Icc a b) : deriv f t=(1-log t)/t^2 :=
    (deriv_weight (hpos t ht)).deriv
  have hcont : ContinuousOn (fun t : ℝ => (1-log t)/t^2) (Set.Icc a b) := by
    refine ContinuousOn.div (continuousOn_const.sub (Real.continuousOn_log.mono fun t ht => ?_))
      (continuousOn_pow 2) fun t ht => (pow_pos (hpos t ht) 2).ne'
    exact (hpos t ht).ne'
  have hfint : IntegrableOn (deriv f) (Set.Icc a b) :=
    hcont.integrableOn_Icc.congr_fun (fun t ht => (hdf t ht).symm) measurableSet_Icc
  have hGcont : ContinuousOn G (Set.Icc a b) := by dsimp [G]; fun_prop
  have hGint : IntegrableOn (fun t => deriv f t*G t) (Set.Icc a b) :=
    (hcont.mul hGcont).integrableOn_Icc.congr_fun (fun t ht => by rw [hdf t ht]; rfl) measurableSet_Icc
  have hNint : IntegrableOn (fun t => deriv f t*N t) (Set.Icc a b) :=
    integrableOn_mul_sum_Icc v ha0.le hfint
  have hmono : ∫ t in Set.Ioc a b, deriv f t*G t ≤ ∫ t in Set.Ioc a b, deriv f t*N t := by
    refine setIntegral_mono_on (hGint.mono_set Set.Ioc_subset_Icc_self)
      (hNint.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc fun t ht => ?_
    have hmem : t ∈ Set.Icc a b := ⟨ht.1.le,ht.2⟩
    have hneg : deriv f t ≤ 0 := by
      rw [hdf t hmem]
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hloga.trans (log_le_log ha0 ht.1.le))) (sq_nonneg _)
    exact mul_le_mul_of_nonpos_left (hN t hmem) hneg
  have hintegral : ∫ t in Set.Ioc a b, deriv f t*G t = H b-H a := by
    rw [←intervalIntegral.integral_of_le hab]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have h := Real.hasDerivAt_log (hpos t ht).ne'
      have hd := ((deriv_weight (hpos t ht)).const_mul A).add
        ((h.sub ((h.pow 2).div_const 2)).const_mul B)
      rw [hdf t ht]
      apply hd.congr_deriv
      dsimp [G]
      field_simp [(hpos t ht).ne'] <;> ring
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hGint
  have hb0 := ha0.trans_le hab
  have hfb : 0 ≤ f b := div_nonneg (by linarith [log_le_log ha0 hab]) hb0.le
  have hfN := mul_le_mul_of_nonneg_left (hN b ⟨hab,le_rfl⟩) hfb
  have hdrop : 0 ≤ f a*N a := mul_nonneg (div_nonneg (by linarith) ha0.le)
    (sum_nonneg fun k _ => hv k)
  have he := sum_mul_eq_sub_sub_integral_mul v ha0.le hab hdiff hfint
  change (∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k*v k) =
    f b*N b-f a*N a-∫ t in Set.Ioc a b, deriv f t*N t at he
  have he' : f b*G b-(H b-H a)=A*(log a/a)+B*(log a+(log b^2-log a^2)/2) := by
    dsimp [f,G,H]
    field_simp [ha0.ne',hb0.ne'] <;> ring
  rw [←he']
  change (∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k*v k) ≤ _
  rw [he]
  rw [hintegral] at hmono
  linarith

def OddSplit (n p : ℕ) : Prop :=
  p.Prime ∧ 2 < p ∧ ∃ t : ZMod p, t ≠ 0 ∧ t^2+(n : ZMod p)=0

open Classical in
noncomputable def splitInd (n p : ℕ) : ℝ := if OddSplit n p then 1 else 0

end A004432Spacing

/-
Adaptation of the ELEM determinant formalization, copyright its contributors.
Source: https://github.com/DrMurphyIsIn/boundaries-of-class/tree/d7d82c3656586778391f224a82ab222b1530b106/determinant/formalization
The order, Frobenius calculation, complex embedding, node size and standing hypotheses
are specialized here to Z[sqrt(-n)]. The original module boundaries are marked below.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      “License” shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      “Licensor” shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      “Legal Entity” shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      “control” means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      “You” (or “Your”) shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      “Source” form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      “Object” form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      “Work” shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      “Derivative Works” shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      “Contribution” shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, “submitted”
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as “Not a Contribution.”

      “Contributor” shall mean Licensor and any individual or Legal Entity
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

      (d) If the Work includes a “NOTICE” text file as part of its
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
      Contributor provides its Contributions) on an “AS IS” BASIS,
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
      boilerplate notice, with the fields enclosed by brackets “[]”
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same “printed page” as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the “License”);
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an “AS IS” BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

/- ELEM/Defs.lean -/
section

open QuadraticAlgebra

namespace A004432Det

def cq (q : ℕ) : ℕ := q / 4

abbrev OK (c : ℕ) : Type := QuadraticAlgebra ℤ (-(c : ℤ)) 0

abbrev Fp2 (c p : ℕ) : Type := QuadraticAlgebra (ZMod p) (-(c : ZMod p)) 0

def IsInert (c p : ℕ) : Prop := ∀ r : ZMod p, r ^ 2 ≠ -(c : ZMod p) + 0 * r

instance instFactField {c p : ℕ} [h : Fact (IsInert c p)] :
    Fact (∀ r : ZMod p, r ^ 2 ≠ -(c : ZMod p) + 0 * r) := h

noncomputable def A (x : ℕ) : ℝ := ∑ p ∈ Nat.primesLE x, Real.log p / p

open Classical in

noncomputable def Iinert (q x : ℕ) : ℝ :=
  ∑ p ∈ (Nat.primesLE x).filter (fun p => IsInert (cq q) p), Real.log p / p

noncomputable def B : ℝ := ∑' p : Nat.Primes, Real.log (p : ℕ) / ((p : ℕ) : ℝ) ^ 2

def Sof (R : ℕ) : ℕ := R / 12

def Jof (R : ℕ) : ℕ := (R + 47) / 48

noncomputable def A0 (q R : ℕ) : ℕ := ⌈Real.sqrt (R * Real.sqrt q)⌉₊

noncomputable def B0 (q R : ℕ) : ℕ := ⌈Real.sqrt (R / Real.sqrt q)⌉₊

abbrev Row (R : ℕ) : Type := Fin R × Fin (Sof R)

abbrev Node (q R : ℕ) : Type := Fin (2 * A0 q R + 1) × Fin (2 * B0 q R + 1)

abbrev Col (q R : ℕ) : Type := Node q R × Fin (Jof R)

noncomputable def node (q R : ℕ) (n : Node q R) : OK (cq q) :=
  ⟨(n.1 : ℤ) - A0 q R, (n.2 : ℤ) - B0 q R⟩

noncomputable def M (q R : ℕ) : Matrix (Row R) (Col q R) (OK (cq q)) :=
  fun rs zk =>
    ((rs.1 : ℕ).descFactorial (zk.2 : ℕ) : OK (cq q)) * node q R zk.1 ^ ((rs.1 : ℕ) - zk.2) *
      star (node q R zk.1) ^ (rs.2 : ℕ)

noncomputable def minor (q R : ℕ) (f : Row R → Col q R) : OK (cq q) :=
  ((M q R).submatrix id f).det

noncomputable def Delta (q R : ℕ) (f : Row R → Col q R) : ℝ :=
  ((QuadraticAlgebra.norm (minor q R f) : ℤ) : ℝ)

end A004432Det

end

/- ELEM/Hypotheses.lean -/
section

open Real

namespace A004432Det

structure AnalyticSetting (q : ℕ) : Prop where
  large : 32768 ≤ q
  four : 4 ∣ q

def LemmaTwoA : Prop :=
  ∀ m : ℕ, 2 ≤ m → Real.log m - 7 / 3 < A m ∧ A m < Real.log m + 3 / 2

def LemmaTwoTheta : Prop :=
  ∀ x : ℝ, 1 ≤ x → Chebyshev.theta x < 3 / 2 * x

def LemmaTwoB : Prop :=
  Summable (fun p : Nat.Primes => Real.log (p : ℕ) / ((p : ℕ) : ℝ) ^ 2) ∧ B < 2 / 3

def Nonvanishing : Prop :=
  ∀ q R : ℕ, AnalyticSetting q → R.Prime → IsInert (cq q) R → q ^ 4 < R → R ≤ q ^ 5 →
    ∃ f : Row R → Col q R, minor q R f ≠ 0

def SizeBound : Prop :=
  ∀ q R : ℕ, AnalyticSetting q → R.Prime → IsInert (cq q) R → q ^ 4 < R → R ≤ q ^ 5 →
    ∀ f : Row R → Col q R, minor q R f ≠ 0 →
      Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R) ≤
        9 / 16 * Real.log R + 25 / 96 * Real.log q + 25 / 24 * Real.log 2 + 6 * Real.log R / R

def DivisibilityBound : Prop :=
  ∀ q R : ℕ, AnalyticSetting q → R.Prime → IsInert (cq q) R → q ^ 4 < R → R ≤ q ^ 5 →
    ∀ f : Row R → Col q R, minor q R f ≠ 0 →
      Iinert q R - Iinert q R / (2 * Sof R) - 79 / 18 ≤
        Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R)

end A004432Det

end

/- ELEM/Frobenius.lean -/
section

open QuadraticAlgebra Polynomial

namespace A004432Det

variable {c p : ℕ}

def redHom (c p : ℕ) : OK c →+* Fp2 c p where
  toFun z := ⟨(z.re : ZMod p), (z.im : ZMod p)⟩
  map_one' := by ext <;> simp
  map_mul' z w := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp

@[simp] theorem redHom_re (z : OK c) : (redHom c p z).re = (z.re : ZMod p) := rfl

@[simp] theorem redHom_im (z : OK c) : (redHom c p z).im = (z.im : ZMod p) := rfl

abbrev redHom_star (z : OK c) : redHom c p (star z) = star (redHom c p z) := by
  ext <;> simp

abbrev natCast_dvd_of_redHom_eq_zero {w : OK c} (h : redHom c p w = 0) : (p : OK c) ∣ w := by
  have hre : (w.re : ZMod p) = 0 := by simpa using congrArg QuadraticAlgebra.re h
  have him : (w.im : ZMod p) = 0 := by simpa using congrArg QuadraticAlgebra.im h
  rw [show (p : OK c) = algebraMap ℤ (OK c) (p : ℤ) by simp, algebraMap_dvd_iff]
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hre,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp him⟩

section field

variable [hp : Fact p.Prime] [hi : Fact (IsInert c p)]

instance : CharP (Fp2 c p) p := charP_of_injective_algebraMap algebraMap_injective p

omit hi in
abbrev star_omega_eq : star (ω : Fp2 c p) = -ω := by
  ext <;> simp

abbrev omega_sq_eq : (ω : Fp2 c p) ^ 2 = algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p)) := by
  ext <;> simp [pow_two]

abbrev omega_pow_ne_omega : (ω : Fp2 c p) ^ p ≠ ω := by
  intro h
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set F := Fp2 c p
  set ι := algebraMap (ZMod p) F
  have hP : (X ^ p - X : F[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F hp.out.one_lt
  have hnot : (ω : F) ∉ Finset.univ.image ι := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro x hx
    have had : (0 : ZMod p) = 1 := congrArg QuadraticAlgebra.im hx
    exact zero_ne_one had
  set Z : Finset F := insert ω (Finset.univ.image ι)
  have hcard : Z.card = p + 1 := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ algebraMap_injective,
      Finset.card_univ, ZMod.card]
  have hsub : Z.val ⊆ (X ^ p - X : F[X]).roots := by
    intro z hz
    rw [mem_roots hP, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact h
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz
      rw [← map_pow, ZMod.pow_card]
  have := card_le_degree_of_subset_roots hsub
  rw [hcard, FiniteField.X_pow_card_sub_X_natDegree_eq F hp.out.one_lt] at this
  omega

abbrev omega_pow_eq_star : (ω : Fp2 c p) ^ p = star ω := by
  set u := (ω : Fp2 c p) ^ p with hu
  have hu2 : u ^ 2 = algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p)) := by
    calc
      u ^ 2 = ((ω : Fp2 c p)^2)^p := by rw [hu, ←pow_mul, ←pow_mul, mul_comm]
      _ = (algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p)))^p := by rw [omega_sq_eq]
      _ = _ := by rw [←map_pow, ZMod.pow_card]

  have hprod : (u - ω) * (u - star ω) = 0 := by
    rw [star_omega_eq]
    linear_combination hu2 - omega_sq_eq (c := c) (p := p)
  rcases mul_eq_zero.mp hprod with h | h
  · exact absurd (sub_eq_zero.mp h) omega_pow_ne_omega
  · exact sub_eq_zero.mp h

abbrev pow_char_eq_star (w : Fp2 c p) : w ^ p = star w := by
  have hw : w = algebraMap (ZMod p) (Fp2 c p) w.re + algebraMap (ZMod p) (Fp2 c p) w.im * ω := by
    ext <;> simp
  rw [hw, add_pow_char, mul_pow, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card,
    omega_pow_eq_star]
  ext <;> simp

end field

abbrev frobenius_dvd (hp : p.Prime) (hi : IsInert c p) (z : OK c) :
    (p : OK c) ∣ z ^ p - star z := by
  have := Fact.mk hp
  have := Fact.mk hi
  apply natCast_dvd_of_redHom_eq_zero
  rw [map_sub, map_pow, redHom_star, pow_char_eq_star, sub_self]

end A004432Det

end

/- ELEM/Nonvanishing/Minor.lean -/
section

namespace A004432Det

open Matrix Module

abbrev exists_det_submatrix_ne_zero {K : Type*} [Field K] {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] (A : Matrix m n K) (hA : LinearIndependent K A.row) :
    ∃ f : m → n, Function.Injective f ∧ (A.submatrix id f).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K A.col
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card m = Fintype.card κ := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, hspan,
      ← rank_eq_finrank_span_cols, hA.rank_matrix]
  let e : m ≃ κ := Fintype.equivOfCardEq hcard
  refine ⟨a ∘ e, ha.comp e.injective, ?_⟩
  have hcol : (A.submatrix id (a ∘ e)).col = A.col ∘ a ∘ e := by
    ext j i; rfl
  have hli' : LinearIndependent K (A.submatrix id (a ∘ e)).col := by
    rw [hcol]; exact hli.comp e e.injective
  exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp hli')).ne_zero

abbrev det_submatrix_ne_zero_of_map {S F : Type*} [CommRing S] [CommRing F] (φ : S →+* F)
    {m n : Type*} [Fintype m] [DecidableEq m] (A : Matrix m n S) (f : m → n)
    (h : ((A.map φ).submatrix id f).det ≠ 0) : (A.submatrix id f).det ≠ 0 := by
  intro h0
  apply h
  rw [submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]

abbrev exists_det_submatrix_ne_zero_of_map {S F : Type*} [CommRing S] [Field F] (φ : S →+* F)
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] (A : Matrix m n S)
    (hA : LinearIndependent F (A.map φ).row) :
    ∃ f : m → n, Function.Injective f ∧ (A.submatrix id f).det ≠ 0 := by
  obtain ⟨f, hf, hdet⟩ := exists_det_submatrix_ne_zero (A.map φ) hA
  exact ⟨f, hf, det_submatrix_ne_zero_of_map φ A f hdet⟩

end A004432Det

end

/- ELEM/Nonvanishing/Hermite.lean -/
section

namespace A004432Det

open Polynomial

abbrev le_rootMultiplicity_of_iterate_derivative {K : Type*} [Field K] {G : K[X]}
    (hG : G ≠ 0) {t : K} {J : ℕ} (hJ : ∀ m, m < J → m ≠ 0 → (m : K) ≠ 0)
    (hvan : ∀ k < J, (derivative^[k] G).eval t = 0) : J ≤ G.rootMultiplicity t := by
  rcases J with _ | n
  · exact Nat.zero_le _
  · refine Nat.succ_le_of_lt
      (lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors' hG
        (fun m hm => hvan m (Nat.lt_succ_of_le hm)) ?_)
    intro m hm hm0
    exact mem_nonZeroDivisors_of_ne_zero (hJ m (Nat.lt_succ_of_le hm) hm0)

abbrev card_mul_le_natDegree_of_iterate_derivative {K : Type*} [Field K] {G : K[X]}
    (hG : G ≠ 0) (Z : Finset K) {J : ℕ} (hJ : ∀ m, m < J → m ≠ 0 → (m : K) ≠ 0)
    (hvan : ∀ z ∈ Z, ∀ k < J, (derivative^[k] G).eval z = 0) :
    Z.card * J ≤ G.natDegree := by
  classical
  have hle : J • Z.val ≤ G.roots := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_nsmul, count_roots]
    by_cases ha : a ∈ Z
    · rw [Multiset.count_eq_one_of_mem Z.nodup ha, mul_one]
      exact le_rootMultiplicity_of_iterate_derivative hG hJ (hvan a ha)
    · rw [Multiset.count_eq_zero_of_notMem ha, mul_zero]
      exact Nat.zero_le _
  calc Z.card * J = Multiset.card (J • Z.val) := by
        rw [Multiset.card_nsmul, mul_comm]; rfl
    _ ≤ Multiset.card G.roots := Multiset.card_le_card hle
    _ ≤ G.natDegree := card_roots' G

abbrev eq_zero_of_iterate_derivative_charP {K : Type*} [Field K] (p : ℕ) [CharP K p]
    {G : K[X]} (Z : Finset K) {J : ℕ} (hJp : J ≤ p) (hdeg : G.natDegree < Z.card * J)
    (hvan : ∀ z ∈ Z, ∀ k < J, (derivative^[k] G).eval z = 0) : G = 0 := by
  by_contra hG
  refine absurd (card_mul_le_natDegree_of_iterate_derivative hG Z ?_ hvan) (not_le.mpr hdeg)
  intro m hm hm0 h
  rw [CharP.cast_eq_zero_iff K p] at h
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h
  omega

abbrev descFactorial_add_mul_cast {K : Type*} [CommRing K] (R : ℕ) [CharP K R]
    (r s k : ℕ) : (((r + R * s).descFactorial k : ℕ) : K) = ((r.descFactorial k : ℕ) : K) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul, ih]
    by_cases hk : k ≤ r
    · rw [show r + R * s - k = (r - k) + R * s by omega, Nat.cast_add, Nat.cast_mul,
        CharP.cast_eq_zero K R, zero_mul, add_zero]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, mul_zero, mul_zero]

abbrev eval_iterate_derivative_X_pow_add_mul {K : Type*} [CommRing K] (R : ℕ) [CharP K R]
    (r s k : ℕ) (x : K) :
    (derivative^[k] (X ^ (r + R * s) : K[X])).eval x
      = ((r.descFactorial k : ℕ) : K) * x ^ (r - k) * (x ^ R) ^ s := by
  rw [iterate_derivative_X_pow_eq_natCast_mul, eval_mul, eval_natCast, eval_pow, eval_X,
    descFactorial_add_mul_cast R]
  by_cases hk : k ≤ r
  · rw [show r + R * s - k = (r - k) + R * s by omega, pow_add, pow_mul, mul_assoc]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    simp

def derivMatrix {K : Type*} [CommRing K] {ι : Type*} (R S J : ℕ) (x w : ι → K) :
    Matrix (Fin R × Fin S) (ι × Fin J) K :=
  fun p c => (((p.1 : ℕ).descFactorial c.2 : ℕ) : K) * x c.1 ^ ((p.1 : ℕ) - c.2)
    * w c.1 ^ (p.2 : ℕ)

abbrev add_mul_injective {R S : ℕ} {p q : Fin R × Fin S}
    (h : (p.1 : ℕ) + R * p.2 = q.1 + R * q.2) : p = q := by
  have hR : 0 < R := p.1.pos
  have h1 : (p.1 : ℕ) = q.1 := by
    have := congrArg (· % R) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt, Nat.mod_eq_of_lt q.1.isLt]
      using this
  have h2 : (p.2 : ℕ) = q.2 := by
    have := congrArg (· / R) h
    simpa [Nat.add_mul_div_left _ _ hR, Nat.div_eq_of_lt p.1.isLt, Nat.div_eq_of_lt q.1.isLt]
      using this
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

abbrev derivMatrix_rows_linearIndependent {K : Type*} [Field K] (R : ℕ) [CharP K R]
    {S J : ℕ} {ι : Type*} [Fintype ι] (hJR : J ≤ R) (hRS : R * S ≤ Fintype.card ι * J)
    (x : ι → K) (hx : Function.Injective x) :
    LinearIndependent K (derivMatrix R S J x (fun i => x i ^ R)).row := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  have hRS0 : 0 < R * S := Nat.mul_pos p.1.pos p.2.pos
  let G : K[X] := ∑ q : Fin R × Fin S, C (g q) * X ^ ((q.1 : ℕ) + R * q.2)
  have hval : ∀ i : ι, ∀ k : Fin J, (derivative^[k] G).eval (x i) = 0 := by
    intro i k
    have h1 := congrFun hg (i, k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    rw [← h1, iterate_derivative_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [iterate_derivative_C_mul, eval_mul, eval_C, eval_iterate_derivative_X_pow_add_mul R]
    simp only [Matrix.row, derivMatrix, mul_assoc]
  have hdeg : G.natDegree < (Finset.univ.image x).card * J := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_univ]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := R * S - 1) ?_)
      (by omega)
    intro q _
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    have hq1 := q.1.isLt
    have hq2 := q.2.isLt
    have : R * (q.2 : ℕ) + R ≤ R * S := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hq2
    omega
  have hG : G = 0 := by
    refine eq_zero_of_iterate_derivative_charP R _ hJR hdeg ?_
    intro z hz k hk
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    exact hval i ⟨k, hk⟩
  have hcoeff := congrArg (fun P : K[X] => P.coeff ((p.1 : ℕ) + R * p.2)) hG
  simp only [G, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at hcoeff
  rw [Finset.sum_eq_single p] at hcoeff
  · simpa using hcoeff
  · intro q _ hqp
    split_ifs with h
    · exact absurd (add_mul_injective h).symm hqp
    · exact mul_zero _
  · intro hp; exact absurd (Finset.mem_univ p) hp

end A004432Det

end

/- ELEM/Nonvanishing/Params.lean -/
section

open QuadraticAlgebra

namespace A004432Det

abbrev Jof_le {R : ℕ} (hR : 1 ≤ R) : Jof R ≤ R := by
  unfold Jof; omega

abbrev le_A0_mul_B0 {q : ℕ} (R : ℕ) (hq : 0 < q) : R ≤ A0 q R * B0 q R := by
  have hsq : 0 < √(q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hq)
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have key : (R : ℝ) ≤ (A0 q R : ℝ) * B0 q R := by
    calc (R : ℝ) = √((R : ℝ) * √q) * √((R : ℝ) / √q) := by
          rw [← Real.sqrt_mul (by positivity),
            show (R : ℝ) * √q * (R / √q) = R * R by field_simp, Real.sqrt_mul_self hR0]
      _ ≤ A0 q R * B0 q R :=
          mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  exact_mod_cast key

abbrev four_mul_le_card_node {q : ℕ} (R : ℕ) (hq : 0 < q) :
    4 * R ≤ Fintype.card (Node q R) := by
  have h := le_A0_mul_B0 R hq
  simp only [Node, Fintype.card_prod, Fintype.card_fin]
  nlinarith

abbrev R_mul_Sof_le {q : ℕ} (R : ℕ) (hq : 0 < q) :
    R * Sof R ≤ Fintype.card (Node q R) * Jof R := by
  have hn := four_mul_le_card_node R hq
  have h12 : 12 * Sof R ≤ R := by unfold Sof; omega
  have h48 : R ≤ 48 * Jof R := by unfold Jof; omega
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 48 by norm_num)
  calc 48 * (R * Sof R) = 4 * R * (12 * Sof R) := by ring
    _ ≤ 4 * R * R := Nat.mul_le_mul_left _ h12
    _ ≤ Fintype.card (Node q R) * (48 * Jof R) := Nat.mul_le_mul hn h48
    _ = 48 * (Fintype.card (Node q R) * Jof R) := by ring

abbrev two_ceil_sqrt_add_one_le {x : ℝ} {R : ℕ} (hx : 16 * x ≤ (R : ℝ) ^ 2)
    (hR : 6 ≤ R) : 2 * ⌈√x⌉₊ + 1 ≤ R := by
  have hR6 : (6 : ℝ) ≤ R := by exact_mod_cast hR
  have hs : √x ≤ (R : ℝ) / 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    have : ((R : ℝ) / 4) ^ 2 = (R : ℝ) ^ 2 / 16 := by ring
    rw [this]; linarith
  have hc : (⌈√x⌉₊ : ℝ) < √x + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have : ((2 * ⌈√x⌉₊ + 1 : ℕ) : ℝ) < R := by push_cast; linarith
  exact (by exact_mod_cast this : 2 * ⌈√x⌉₊ + 1 < R).le

abbrev sixteen_mul_lt {q R : ℕ} (hq : 3 ≤ q) (hR : q ^ 4 < R) : 16 * q < R ∧ 16 ≤ R := by
  have h9 : 9 ≤ q * q := Nat.mul_le_mul hq hq
  have h27 : 27 ≤ q * q * q := Nat.mul_le_mul h9 hq
  have h4 : q ^ 4 = q * q * q * q := by ring
  have : 16 * q ≤ q * q * q * q := Nat.mul_le_mul_right q (by omega)
  constructor <;> nlinarith

abbrev two_A0_add_one_le {q R : ℕ} (hq : 3 ≤ q) (hR : q ^ 4 < R) : 2 * A0 q R + 1 ≤ R := by
  obtain ⟨h16q, h16⟩ := sixteen_mul_lt hq hR
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hsq : √(q : ℝ) ≤ q :=
    Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast (show 1 ≤ q by omega)))
  have h16q' : (16 : ℝ) * q < R := by exact_mod_cast h16q
  have hmain : 16 * ((R : ℝ) * √q) ≤ (R : ℝ) ^ 2 := by
    have : 16 * √(q : ℝ) ≤ R := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hR0]
  exact two_ceil_sqrt_add_one_le hmain (by omega)

abbrev two_B0_add_one_le {q R : ℕ} (hq : 3 ≤ q) (hR : q ^ 4 < R) : 2 * B0 q R + 1 ≤ R := by
  obtain ⟨-, h16⟩ := sixteen_mul_lt hq hR
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have h16' : (16 : ℝ) ≤ R := by exact_mod_cast h16
  have h1 : (1 : ℝ) ≤ √(q : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    rw [one_pow]; exact_mod_cast (show 1 ≤ q by omega)
  have hdiv : (R : ℝ) / √q ≤ R := div_le_self hR0 h1
  have hmain : 16 * ((R : ℝ) / √q) ≤ (R : ℝ) ^ 2 := by nlinarith
  exact two_ceil_sqrt_add_one_le hmain (by omega)

abbrev redHom_node_injective {q R : ℕ} (hA : 2 * A0 q R + 1 ≤ R) (hB : 2 * B0 q R + 1 ≤ R) :
    Function.Injective (fun n : Node q R => redHom (cq q) R (node q R n)) := by
  intro n n' h
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  simp only [redHom_re, redHom_im, node] at hre him
  push_cast at hre him
  rw [sub_left_inj] at hre him
  have h1 := n.1.isLt
  have h1' := n'.1.isLt
  have h2 := n.2.isLt
  have h2' := n'.2.isLt
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    at hre him
  exact Prod.ext (Fin.ext hre) (Fin.ext him)

end A004432Det

end

/- ELEM/Nonvanishing/Main.lean -/
section

open QuadraticAlgebra

namespace A004432Det

abbrev map_redHom_M (q R : ℕ) [Fact R.Prime] [Fact (IsInert (cq q) R)] :
    (M q R).map (redHom (cq q) R) =
      derivMatrix R (Sof R) (Jof R) (fun n => redHom (cq q) R (node q R n))
        (fun n => redHom (cq q) R (node q R n) ^ R) := by
  refine Matrix.ext fun rs zk => ?_
  simp only [Matrix.map_apply, M, derivMatrix, map_mul, map_pow, map_natCast, redHom_star,
    pow_char_eq_star]

abbrev nonvanishing : Nonvanishing := by
  intro q R hq hR hi h4 _h5
  have := Fact.mk hR
  have := Fact.mk hi
  have hq3 : 3 ≤ q := le_trans (by norm_num) hq.large
  have hLI : LinearIndependent (Fp2 (cq q) R) ((M q R).map (redHom (cq q) R)).row := by
    rw [map_redHom_M]
    exact derivMatrix_rows_linearIndependent R (Jof_le hR.one_lt.le)
      (R_mul_Sof_le R (by omega)) _
      (redHom_node_injective (two_A0_add_one_le hq3 h4) (two_B0_add_one_le hq3 h4))
  obtain ⟨f, -, hf⟩ := exists_det_submatrix_ne_zero_of_map (redHom (cq q) R) (M q R) hLI
  exact ⟨f, hf⟩

end A004432Det

end

/- ELEM/Size/Leibniz.lean -/
section

open Matrix Equiv Finset

namespace A004432Det.Size

abbrev norm_det_le_factorial_mul_prod {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (b : n → ℝ) (hb : ∀ i j, ‖A i j‖ ≤ b i) :
    ‖A.det‖ ≤ ((Fintype.card n).factorial : ℝ) * ∏ i, b i := by
  calc ‖A.det‖ = ‖∑ σ : Perm n, Perm.sign σ • ∏ i, A (σ i) i‖ := by rw [det_apply]
    _ ≤ ∑ σ : Perm n, ‖Perm.sign σ • ∏ i, A (σ i) i‖ := norm_sum_le _ _
    _ = ∑ σ : Perm n, ∏ i, ‖A (σ i) i‖ := by
        refine sum_congr rfl fun σ _ => ?_
        rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h, norm_prod]
    _ ≤ ∑ σ : Perm n, ∏ i, b (σ i) := by
        gcongr with σ _ i _
        exact hb (σ i) i
    _ = ∑ _σ : Perm n, ∏ i, b i := by
        refine sum_congr rfl fun σ _ => ?_
        exact Equiv.prod_comp σ b
    _ = ((Fintype.card n).factorial : ℝ) * ∏ i, b i := by
        simp [Fintype.card_perm]

end A004432Det.Size

end

/- ELEM/Size/Embedding.lean -/
section

open QuadraticAlgebra

namespace A004432Det.Size

noncomputable def psi (c : ℕ) : ℂ := ⟨0, Real.sqrt c⟩

abbrev psi_mul_psi {c : ℕ} (_hc : 1 ≤ c) :
    psi c * psi c = (-(c : ℤ)) • (1 : ℂ) + (0 : ℤ) • psi c := by
  have hs := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) c)
  apply Complex.ext <;> simp [psi, zsmul_eq_mul, hs]

noncomputable def emb (c : ℕ) (hc : 1 ≤ c) : OK c →ₐ[ℤ] ℂ :=
  QuadraticAlgebra.lift ⟨psi c, psi_mul_psi hc⟩

abbrev emb_apply {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    emb c hc z = (z.re : ℂ) + (z.im : ℂ) * psi c := by
  simp [emb, zsmul_eq_mul]

abbrev normSq_emb {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    Complex.normSq (emb c hc z) = ((QuadraticAlgebra.norm z : ℤ) : ℝ) := by
  have hs := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) c)
  rw [emb_apply, Complex.normSq_apply, QuadraticAlgebra.norm_def]
  simp only [psi, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im]
  push_cast
  linear_combination (z.im : ℝ)^2 * hs

abbrev norm_emb_sq {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    ‖emb c hc z‖ ^ 2 = ((QuadraticAlgebra.norm z : ℤ) : ℝ) := by
  rw [← normSq_emb hc z, Complex.normSq_eq_norm_sq]

abbrev norm_emb_star {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    ‖emb c hc (star z)‖ = ‖emb c hc z‖ := by
  have h : ‖emb c hc (star z)‖ ^ 2 = ‖emb c hc z‖ ^ 2 := by
    rw [norm_emb_sq, norm_emb_sq, QuadraticAlgebra.norm_star]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

end A004432Det.Size

end

/- ELEM/Size/Bound.lean -/
section

open QuadraticAlgebra Finset

namespace A004432Det.Size

abbrev cq_four_mul {q : ℕ} (h : 4 ∣ q) : 4 * cq q = q := by
  unfold cq; omega

abbrev two_mul_sum_le (R S : ℕ) :
    2 * ∑ i : Fin R × Fin S, ((i.1 : ℕ) + (i.2 : ℕ)) ≤ R * S * (R + S) := by
  have hR := Finset.sum_range_id_mul_two R
  have hS := Finset.sum_range_id_mul_two S
  have eR : ∑ i : Fin R, (i : ℕ) = ∑ i ∈ range R, i := Fin.sum_univ_eq_sum_range (fun i => i) R
  have eS : ∑ i : Fin S, (i : ℕ) = ∑ i ∈ range S, i := Fin.sum_univ_eq_sum_range (fun i => i) S
  have hsum : ∑ i : Fin R × Fin S, ((i.1 : ℕ) + (i.2 : ℕ)) =
      S * ∑ i : Fin R, (i : ℕ) + R * ∑ i : Fin S, (i : ℕ) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.mul_sum]
  rw [hsum, eR, eS]
  have h1 : R * (R - 1) ≤ R * R := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h2 : S * (S - 1) ≤ S * S := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  nlinarith

noncomputable def Tof (q R : ℕ) : ℝ := 2 * Real.sqrt (R * Real.sqrt q)

abbrev params {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) :
    181 ≤ Real.sqrt q ∧ 100 ≤ Real.sqrt (R / Real.sqrt q) ∧
      Real.sqrt (R * Real.sqrt q) = Real.sqrt (R / Real.sqrt q) * Real.sqrt q ∧
      10000 * Real.sqrt q ≤ R := by
  have hqR : (32768 : ℝ) ≤ q := by exact_mod_cast hq
  have hq4R : (q : ℝ) ^ 4 < R := by exact_mod_cast hq4
  set u : ℝ := Real.sqrt q with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = q := Real.sq_sqrt (by positivity)
  have hu181 : 181 ≤ u := by nlinarith
  have huq : u ≤ q := by nlinarith
  have hq3 : (10000 : ℝ) ≤ (q : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hqR 3
    norm_num at this; linarith
  have hRu : 10000 * u ≤ R := by
    have : 10000 * (q : ℝ) ≤ (q : ℝ) ^ 4 := by nlinarith
    linarith
  have ht0 : 0 ≤ Real.sqrt (R / u) := Real.sqrt_nonneg _
  have ht2 : Real.sqrt (R / u) ^ 2 = R / u := Real.sq_sqrt (by positivity)
  refine ⟨hu181, ?_, ?_, hRu⟩
  · have h : (10000 : ℝ) ≤ R / u := by rw [le_div_iff₀ (by linarith)]; linarith
    nlinarith
  · have h : (Real.sqrt (R / u) * u) ^ 2 = R * u := by
      rw [mul_pow, ht2]; field_simp
    rw [← h, Real.sqrt_sq (mul_nonneg ht0 hu0)]

abbrev one_le_Tof {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) : 1 ≤ Tof q R := by
  obtain ⟨hu, ht, hst, -⟩ := params hq hq4
  unfold Tof; rw [hst]; nlinarith

abbrev Tof_le {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) : Tof q R ≤ R := by
  obtain ⟨hu, -, -, hRu⟩ := params hq hq4
  have hs0 : 0 ≤ Real.sqrt (R * Real.sqrt q) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (R * Real.sqrt q) ^ 2 = R * Real.sqrt q :=
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  unfold Tof
  nlinarith

abbrev log_Tof {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) :
    Real.log (Tof q R) = Real.log 2 + Real.log R / 2 + Real.log q / 4 := by
  obtain ⟨hu, -, -, hRu⟩ := params hq hq4
  have hR : (0 : ℝ) < R := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hs : 0 < Real.sqrt (R * Real.sqrt q) := Real.sqrt_pos.mpr (by positivity)
  unfold Tof
  rw [Real.log_mul (by norm_num) hs.ne', Real.log_sqrt (by positivity),
    Real.log_mul hR.ne' (by positivity), Real.log_sqrt hq0.le]
  ring

abbrev node_sq_le {u t a b c : ℝ} (hu : 181 ≤ u) (ht : 100 ≤ t) (hc : c=u^2/4)
    (ha : a^2≤(t*u+1)^2) (hb : b^2≤(t+1)^2) :
    a*a+0*a*b-(-c)*b*b≤(2*(t*u))^2 := by
  have hbig : (100:ℝ)*181 ≤ t*u := mul_le_mul ht hu (by norm_num) (by linarith)
  have hA : (t*u+1)^2 ≤ (3/2*(t*u))^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hB : (t+1)^2 ≤ (2*t)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hB' := mul_le_mul_of_nonneg_left (hb.trans hB) (by positivity : 0 ≤ u^2/4)
  rw [hc]
  nlinarith only [ha,hA,hB',sq_nonneg (t*u)]

abbrev sq_sub_le {x A s : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 2 * A) (hA : A < s + 1) :
    (x - A) ^ 2 ≤ (s + 1) ^ 2 := by
  have h1 : (x - A) ^ 2 ≤ A ^ 2 := by nlinarith
  nlinarith

abbrev norm_node_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (hc1 : 1 ≤ cq q) (n : Node q R) : ‖emb (cq q) hc1 (node q R n)‖ ≤ Tof q R := by
  obtain ⟨hu, ht, hst, -⟩ := params hq hq4
  have hcR : 4 * (cq q : ℝ) = q := by exact_mod_cast cq_four_mul hq4div
  have hu2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt (Nat.cast_nonneg _)
  have hc : (cq q : ℝ) = Real.sqrt q ^ 2 / 4 := by rw [hu2]; linarith
  have hi : ((n.1 : ℕ) : ℝ) ≤ 2 * (A0 q R : ℝ) := by
    have := n.1.isLt; exact_mod_cast (by omega : (n.1 : ℕ) ≤ 2 * A0 q R)
  have hj : ((n.2 : ℕ) : ℝ) ≤ 2 * (B0 q R : ℝ) := by
    have := n.2.isLt; exact_mod_cast (by omega : (n.2 : ℕ) ≤ 2 * B0 q R)
  have hA0 : (A0 q R : ℝ) < Real.sqrt (R * Real.sqrt q) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hB0 : (B0 q R : ℝ) < Real.sqrt (R / Real.sqrt q) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  rw [hst] at hA0
  have ha := sq_sub_le (Nat.cast_nonneg _) hi hA0
  have hb := sq_sub_le (Nat.cast_nonneg _) hj hB0
  have key : ((QuadraticAlgebra.norm (node q R n) : ℤ) : ℝ) ≤ Tof q R ^ 2 := by
    rw [QuadraticAlgebra.norm_def]
    unfold Tof
    rw [hst]
    simp only [node]
    push_cast
    exact node_sq_le hu ht hc ha hb
  rw [← norm_emb_sq hc1] at key
  have hT0 : 0 ≤ Tof q R := by unfold Tof; positivity
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hT0 two_ne_zero).mp key

noncomputable def rowBound (q R : ℕ) (i : Row R) : ℝ :=
  Tof q R ^ ((i.1 : ℕ) + (i.2 : ℕ)) * ((R : ℝ) / Tof q R) ^ Jof R

abbrev entry_real_le {R T e : ℝ} {r s k J Rn : ℕ} (hRn : (Rn : ℝ) = R) (hT1 : 1 ≤ T)
    (hRT : 1 ≤ R / T) (he0 : 0 ≤ e) (he : e ≤ T) (hr : r < Rn) (hk : k ≤ J) :
    ((r.descFactorial k : ℕ) : ℝ) * e ^ (r - k) * e ^ s ≤ T ^ (r + s) * (R / T) ^ J := by
  have hT0 : 0 < T := by linarith
  have hR0 : 0 ≤ R := by
    have := (le_div_iff₀ hT0).mp hRT
    linarith
  by_cases hkr : k ≤ r
  · have hd : ((r.descFactorial k : ℕ) : ℝ) ≤ R ^ k := by
      have h1 : r.descFactorial k ≤ r ^ k := Nat.descFactorial_le_pow r k
      have h2 : r ^ k ≤ Rn ^ k := Nat.pow_le_pow_left hr.le k
      rw [← hRn]; exact_mod_cast h1.trans h2
    have hRk : R ^ k = (R / T) ^ k * T ^ k := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hT0.ne')]
    have hpow : T ^ (r - k) * T ^ k = T ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hkr]
    calc ((r.descFactorial k : ℕ) : ℝ) * e ^ (r - k) * e ^ s
        ≤ R ^ k * T ^ (r - k) * T ^ s := by
          have h1 := pow_le_pow_left₀ he0 he (r - k)
          have h2 := pow_le_pow_left₀ he0 he s
          have h3 : 0 ≤ R ^ k := pow_nonneg hR0 k
          have h4 : 0 ≤ T ^ (r - k) := by positivity
          exact mul_le_mul (mul_le_mul hd h1 (by positivity) h3) h2 (by positivity)
            (mul_nonneg h3 h4)
      _ = (R / T) ^ k * (T ^ (r - k) * T ^ k) * T ^ s := by rw [hRk]; ring
      _ = (R / T) ^ k * T ^ (r + s) := by rw [hpow, pow_add]; ring
      _ ≤ (R / T) ^ J * T ^ (r + s) := by
          gcongr
      _ = T ^ (r + s) * (R / T) ^ J := by ring
  · have hd : r.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [hd]
    have : 0 ≤ T ^ (r + s) * (R / T) ^ J := by positivity
    simpa using this

abbrev norm_entry_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (hc1 : 1 ≤ cq q) (f : Row R → Col q R) (i j : Row R) :
    ‖emb (cq q) hc1 (M q R i (f j))‖ ≤ rowBound q R i := by
  have hT1 := one_le_Tof hq hq4
  have hTR := Tof_le hq hq4
  have hRT : 1 ≤ (R : ℝ) / Tof q R := by rw [le_div_iff₀ (by linarith)]; linarith
  have he := norm_node_le hq hq4div hq4 hc1 (f j).1
  unfold M rowBound
  rw [map_mul, map_mul, map_pow, map_pow, map_natCast, norm_mul, norm_mul, norm_pow, norm_pow,
    norm_emb_star, Complex.norm_natCast]
  exact entry_real_le rfl hT1 hRT (norm_nonneg _) he i.1.isLt ((f j).2.isLt).le

abbrev norm_minor_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (hc1 : 1 ≤ cq q) (f : Row R → Col q R) :
    ‖emb (cq q) hc1 (minor q R f)‖ ≤
      ((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i := by
  have h := norm_det_le_factorial_mul_prod
    ((emb (cq q) hc1 : OK (cq q) →+* ℂ).mapMatrix ((M q R).submatrix id f)) (rowBound q R)
    (fun i j => norm_entry_le hq hq4div hq4 hc1 f i j)
  have hcard : Fintype.card (Row R) = R * Sof R := by simp [Row]
  rw [hcard, ← RingHom.map_det] at h
  exact h

abbrev log_rowBound {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) (i : Row R) :
    Real.log (rowBound q R i) = (((i.1 : ℕ) + (i.2 : ℕ) : ℕ) : ℝ) * Real.log (Tof q R) +
      (Jof R : ℝ) * (Real.log R - Real.log (Tof q R)) := by
  have hT0 : 0 < Tof q R := by linarith [one_le_Tof hq hq4]
  have hR0 : (0 : ℝ) < R := by linarith [Tof_le hq hq4]
  unfold rowBound
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_div hR0.ne' hT0.ne']

abbrev one_le_rowBound {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) (i : Row R) :
    1 ≤ rowBound q R i := by
  have hT1 := one_le_Tof hq hq4
  have hTR := Tof_le hq hq4
  have hRT : 1 ≤ (R : ℝ) / Tof q R := by rw [le_div_iff₀ (by linarith)]; linarith
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT1) (one_le_pow₀ hRT)

abbrev log_Delta_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (f : Row R → Col q R) :
    Real.log (Delta q R f) ≤
      2 * (Real.log ((R * Sof R).factorial : ℝ) + ∑ i, Real.log (rowBound q R i)) := by
  have hc1 : 1 ≤ cq q := by have := cq_four_mul hq4div; omega
  have hD := norm_minor_le hq hq4div hq4 hc1 f
  have hb1 := one_le_rowBound hq hq4
  have hprod1 : 1 ≤ ∏ i, rowBound q R i := by
    exact Finset.one_le_prod (fun i _ => hb1 i)
  have hfac1 : (1 : ℝ) ≤ ((R * Sof R).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hP1 := one_le_mul_of_one_le_of_one_le hfac1 hprod1
  have hlogP : Real.log (((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) =
      Real.log ((R * Sof R).factorial : ℝ) + ∑ i, Real.log (rowBound q R i) := by
    rw [Real.log_mul (by positivity) (by linarith),
      Real.log_prod (fun i _ => (by linarith [hb1 i] : rowBound q R i ≠ 0))]
  rw [← hlogP]
  have hDelta : Delta q R f = ‖emb (cq q) hc1 (minor q R f)‖ ^ 2 := by
    rw [norm_emb_sq]; rfl
  have hle : Delta q R f ≤ (((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) ^ 2 := by
    rw [hDelta]; exact pow_le_pow_left₀ (norm_nonneg _) hD 2
  rcases (show (0 : ℝ) ≤ Delta q R f by rw [hDelta]; positivity).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]
    have := Real.log_nonneg hP1
    linarith
  · calc Real.log (Delta q R f)
        ≤ Real.log ((((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) ^ 2) :=
          Real.log_le_log h0 hle
      _ = 2 * Real.log (((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) := by
          rw [Real.log_pow]; norm_num

abbrev final_arith {R S J lR lT lN sm lF lB Y l2 lq : ℝ} (hR : 0 < R) (hS : 0 < S)
    (hS12 : S * 12 ≤ R) (hJ48 : J * 48 ≤ R + 47) (hlT0 : 0 ≤ lT) (hlTR : lT ≤ lR)
    (hlN : lN ≤ 2 * lR) (hsm : 2 * sm ≤ R * S * (R + S)) (hlF : lF ≤ R * S * lN)
    (hlB : lB = sm * lT + R * S * (J * (lR - lT)))
    (hY : Y ≤ 2 * (lF + lB)) (hlT : lT = l2 + lR / 2 + lq / 4) :
    Y / (R ^ 2 * S) ≤ 9 / 16 * lR + 25 / 96 * lq + 25 / 24 * l2 + 6 * lR / R := by
  rw [div_le_iff₀ (by positivity)]
  have hRS0 : 0 ≤ R * S := by positivity
  have pa : 2 * lF ≤ 4 * (R * S * lR) := by nlinarith
  have pb : 2 * sm * lT ≤ 13 / 12 * (R ^ 2 * S * lT) := by
    have h1 := mul_le_mul_of_nonneg_right hsm hlT0
    have h2 : R * S * (R + S) ≤ 13 / 12 * (R ^ 2 * S) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 hlT0
    linarith
  have pc : 2 * (R * S * (J * (lR - lT))) ≤ R ^ 2 * S * (lR - lT) / 24 + 2 * (R * S * lR) := by
    have hd : 0 ≤ lR - lT := by linarith
    have h1 : J ≤ R / 48 + 1 := by linarith
    have h2 : 0 ≤ R * S * (lR - lT) := mul_nonneg hRS0 hd
    have h3 : 0 ≤ R * S * lT := mul_nonneg hRS0 hlT0
    have h4 := mul_le_mul_of_nonneg_left h1 h2
    nlinarith
  have hrhs : (9 / 16 * lR + 25 / 96 * lq + 25 / 24 * l2 + 6 * lR / R) * (R ^ 2 * S) =
      R ^ 2 * S * (25 / 24 * lT + lR / 24) + 6 * (R * S * lR) := by
    rw [hlT]; field_simp; ring
  rw [hrhs, hlB] at *
  nlinarith

abbrev sizeBound : A004432Det.SizeBound := by
  intro q R hq _hRp _hRi hq4 _hR5 f _hf
  have hq0 := hq.large
  have hq4div := hq.four
  have hT1 := one_le_Tof hq0 hq4
  have hTR := Tof_le hq0 hq4
  have hR0 : (0 : ℝ) < R := by linarith
  have hS1 : 1 ≤ Sof R := by
    have h : (12 : ℝ) ≤ R := by
      obtain ⟨hu, -, -, hRu⟩ := params hq0 hq4
      linarith
    have : 12 ≤ R := by exact_mod_cast h
    unfold Sof; omega
  have hSpos : (0 : ℝ) < Sof R := by exact_mod_cast hS1
  have hS12 : (Sof R : ℝ) * 12 ≤ R := by exact_mod_cast Nat.div_mul_le_self R 12
  have hJ48 : (Jof R : ℝ) * 48 ≤ R + 47 := by
    have : (R + 47) / 48 * 48 ≤ R + 47 := Nat.div_mul_le_self _ _
    exact_mod_cast this
  have hNR : ((R * Sof R : ℕ) : ℝ) = R * Sof R := by push_cast; ring
  have hNpos : (0 : ℝ) < ((R * Sof R : ℕ) : ℝ) := by rw [hNR]; positivity
  have hlogfac : Real.log ((R * Sof R).factorial : ℝ) ≤
      (R : ℝ) * Sof R * Real.log ((R * Sof R : ℕ) : ℝ) := by
    have h : ((R * Sof R).factorial : ℝ) ≤ ((R * Sof R : ℕ) : ℝ) ^ (R * Sof R) := by
      exact_mod_cast Nat.factorial_le_pow _
    calc Real.log ((R * Sof R).factorial : ℝ)
        ≤ Real.log (((R * Sof R : ℕ) : ℝ) ^ (R * Sof R)) := Real.log_le_log (by positivity) h
      _ = (R : ℝ) * Sof R * Real.log ((R * Sof R : ℕ) : ℝ) := by
          rw [Real.log_pow, hNR]
  have hlN : Real.log ((R * Sof R : ℕ) : ℝ) ≤ 2 * Real.log R := by
    have h : ((R * Sof R : ℕ) : ℝ) ≤ (R : ℝ) ^ 2 := by
      rw [hNR]
      have : (Sof R : ℝ) ≤ R := by linarith
      nlinarith
    calc Real.log ((R * Sof R : ℕ) : ℝ) ≤ Real.log ((R : ℝ) ^ 2) := Real.log_le_log hNpos h
      _ = 2 * Real.log R := by rw [Real.log_pow]; norm_num
  have hsumb : ∑ i : Row R, Real.log (rowBound q R i) =
      ((∑ i : Row R, ((i.1 : ℕ) + (i.2 : ℕ)) : ℕ) : ℝ) * Real.log (Tof q R) +
        (R : ℝ) * Sof R * ((Jof R : ℝ) * (Real.log R - Real.log (Tof q R))) := by
    simp only [log_rowBound hq0 hq4, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    simp [Row, Finset.sum_add_distrib]
    ring
  have hsum2 : 2 * ((∑ i : Row R, ((i.1 : ℕ) + (i.2 : ℕ)) : ℕ) : ℝ) ≤
      (R : ℝ) * Sof R * (R + Sof R) := by
    exact_mod_cast two_mul_sum_le R (Sof R)
  exact final_arith hR0 hSpos hS12 hJ48 (Real.log_nonneg hT1)
    (Real.log_le_log (by linarith) hTR) hlN hsum2 hlogfac hsumb (log_Delta_le hq0 hq4div hq4 f)
    (log_Tof hq0 hq4)

end A004432Det.Size

end

/- ELEM/Divisibility/Det.lean -/
section

open Matrix

namespace A004432Det.Divisibility

abbrev det_eq_one_of_fst_unitriangular {K : Type*} [CommRing K] {R S : ℕ}
    (U : Matrix (Fin R × Fin S) (Fin R × Fin S) K) (hdiag : ∀ i, U i i = 1)
    (hlow : ∀ i j, i ≠ j → ¬ (j.1 < i.1) → U i j = 0) : U.det = 1 := by
  classical
  let e : Fin R × Fin S ≃ Lex (Fin R × Fin S) := toLex
  rw [← det_reindex_self e U]
  have htri : (reindex e e U).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    simp only [reindex_apply, submatrix_apply]
    apply hlow
    · intro h
      exact (ne_of_lt hij') (e.symm.injective h)
    · intro h
      have h1 : (ofLex j).1 < (ofLex i).1 := h
      rcases Prod.Lex.lt_iff.mp hij' with h2 | ⟨h2, -⟩
      · exact absurd (h1.trans h2) (lt_irrefl _)
      · exact absurd (h2 ▸ h1) (lt_irrefl _)
  rw [det_of_isLowerTriangular _ htri]
  refine Finset.prod_eq_one fun i _ => ?_
  simp only [reindex_apply, submatrix_apply]
  exact hdiag _

abbrev det_submatrix_mul_of_fst_unitriangular {K : Type*} [CommRing K] {R S : ℕ} {ι : Type*}
    (U : Matrix (Fin R × Fin S) (Fin R × Fin S) K) (hdiag : ∀ i, U i i = 1)
    (hlow : ∀ i j, i ≠ j → ¬ (j.1 < i.1) → U i j = 0)
    (M : Matrix (Fin R × Fin S) ι K) (f : Fin R × Fin S → ι) :
    ((U * M).submatrix id f).det = (M.submatrix id f).det := by
  have h : (U * M).submatrix id f = U * M.submatrix id f := by
    ext i j
    simp [Matrix.mul_apply]
  rw [h, det_mul, det_eq_one_of_fst_unitriangular U hdiag hlow, one_mul]

abbrev pow_sum_dvd_det {K : Type*} [CommRing K] {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m K) (x : K) (e : m → ℕ) (h : ∀ i j, x ^ e i ∣ A i j) :
    x ^ (∑ i, e i) ∣ A.det := by
  rw [det_apply]
  refine Finset.dvd_sum fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  apply Dvd.dvd.mul_left
  rw [← Equiv.sum_comp σ e, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => h (σ i) i

end A004432Det.Divisibility

end

/- ELEM/Divisibility/Rows.lean -/
section

open Polynomial QuadraticAlgebra Finset

namespace A004432Det.Divisibility

section poly

variable {K : Type*} [CommRing K]

abbrev iterate_derivative_add' (k : ℕ) (a b : K[X]) :
    derivative^[k] (a + b) = derivative^[k] a + derivative^[k] b := by
  simp_rw [← Module.End.pow_apply, map_add]

abbrev pow_dvd_eval_iterate_derivative (p : ℕ) {z t : K} (hz : (p : K) ∣ z ^ p - t) :
    ∀ (h k : ℕ) (G : K[X]), (p : K) ^ h ∣ (derivative^[k] (G * (X ^ p - C t) ^ h)).eval z := by
  intro h
  induction h with
  | zero => intro k G; simp
  | succ h ih =>
    intro k
    induction k with
    | zero =>
      intro G
      simp only [Function.iterate_zero, id_eq, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hz _) _
    | succ k ihk =>
      intro G
      have hd : derivative (G * (X ^ p - C t) ^ (h + 1)) =
          derivative G * (X ^ p - C t) ^ (h + 1) +
            C (p : K) * ((G * C ((h + 1 : ℕ) : K) * X ^ (p - 1)) * (X ^ p - C t) ^ h) := by
        rw [derivative_mul, derivative_pow, derivative_sub, derivative_X_pow, derivative_C,
          Nat.add_one_sub_one]
        ring
      rw [Function.iterate_succ_apply, hd, iterate_derivative_add', iterate_derivative_C_mul,
        eval_add, eval_mul, eval_C]
      exact dvd_add (ihk _) (by rw [pow_succ']; exact mul_dvd_mul_left _ (ih k _))

abbrev expand_row (p r s h : ℕ) (hph : p * h ≤ r) (t : K) :
    C (t ^ s) * X ^ (r - p * h) * (X ^ p - C t) ^ h =
      ∑ i ∈ range (h + 1), C ((-1) ^ i * (h.choose i : K) * t ^ (s + i)) * X ^ (r - p * i) := by
  rw [show (X ^ p - C t : K[X]) = -C t + X ^ p by ring, add_pow, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hih : i ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hpi : p * i ≤ p * h := Nat.mul_le_mul_left p hih
  have hsplit : r - p * i = (r - p * h) + p * (h - i) := by
    rw [Nat.mul_sub]
    generalize p * i = a at *
    generalize p * h = b at *
    omega
  rw [hsplit]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, pow_add, pow_mul]
  ring

abbrev eval_iterate_derivative_row (p r s h k : ℕ) (hph : p * h ≤ r) (z t : K) :
    (derivative^[k] (C (t ^ s) * X ^ (r - p * h) * (X ^ p - C t) ^ h)).eval z =
      ∑ i ∈ range (h + 1), (-1) ^ i * (h.choose i : K) *
        (((r - p * i).descFactorial k : ℕ) * z ^ (r - p * i - k) * t ^ (s + i)) := by
  rw [expand_row p r s h hph, iterate_derivative_sum, eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_natCast_mul, eval_mul, eval_C,
    eval_mul, eval_natCast, eval_pow, eval_X]
  ring

end poly

def hgt (p S r s : ℕ) : ℕ := min (r / p) (S - 1 - s)

abbrev mul_hgt_le (p S r s : ℕ) : p * hgt p S r s ≤ r :=
  (Nat.mul_le_mul_left p (min_le_left _ _)).trans (Nat.mul_div_le r p)

def Umat (K : Type*) [CommRing K] (R S p : ℕ) : Matrix (Fin R × Fin S) (Fin R × Fin S) K :=
  fun a b =>
    if (a.2 : ℕ) ≤ b.2 ∧ (b.2 : ℕ) - a.2 ≤ hgt p S a.1 a.2 ∧ (b.1 : ℕ) + p * ((b.2 : ℕ) - a.2) = a.1
    then (-1) ^ ((b.2 : ℕ) - a.2) * ((hgt p S a.1 a.2).choose ((b.2 : ℕ) - a.2) : K) else 0

abbrev Umat_diag (K : Type*) [CommRing K] (R S p : ℕ) (a : Fin R × Fin S) :
    Umat K R S p a a = 1 := by
  simp [Umat]

abbrev Umat_low (K : Type*) [CommRing K] (R S p : ℕ) (hp : 0 < p) (a b : Fin R × Fin S)
    (hab : a ≠ b) (hlt : ¬ (b.1 < a.1)) : Umat K R S p a b = 0 := by
  unfold Umat
  rw [if_neg]
  rintro ⟨h1, -, h3⟩
  rcases Nat.eq_zero_or_pos ((b.2 : ℕ) - a.2) with h0 | h0
  · apply hab
    rw [h0, mul_zero, add_zero] at h3
    exact Prod.ext (Fin.ext h3.symm) (Fin.ext (by omega))
  · apply hlt
    have : 0 < p * ((b.2 : ℕ) - a.2) := Nat.mul_pos hp h0
    show (b.1 : ℕ) < a.1
    omega

variable (q R : ℕ)

noncomputable def Mtil (p : ℕ) : Matrix (Row R) (Col q R) (OK (cq q)) := fun rs zk =>
  (derivative^[zk.2] (C (star (node q R zk.1) ^ (rs.2 : ℕ)) *
      X ^ ((rs.1 : ℕ) - p * hgt p (Sof R) rs.1 rs.2) *
      (X ^ p - C (star (node q R zk.1))) ^ hgt p (Sof R) rs.1 rs.2)).eval (node q R zk.1)

abbrev sum_fst_Umat_mul (p : ℕ) (rs : Row R) (zk : Col q R) (y : Fin (Sof R)) :
    ∑ x : Fin R, Umat (OK (cq q)) R (Sof R) p rs (x, y) * M q R (x, y) zk =
      if (rs.2 : ℕ) ≤ y ∧ (y : ℕ) - rs.2 ≤ hgt p (Sof R) rs.1 rs.2 then
        (-1) ^ ((y : ℕ) - rs.2) * ((hgt p (Sof R) rs.1 rs.2).choose ((y : ℕ) - rs.2) : OK (cq q)) *
          ((((rs.1 : ℕ) - p * ((y : ℕ) - rs.2)).descFactorial zk.2 : ℕ) *
            node q R zk.1 ^ ((rs.1 : ℕ) - p * ((y : ℕ) - rs.2) - zk.2) *
            star (node q R zk.1) ^ (y : ℕ))
      else 0 := by
  obtain ⟨r, s⟩ := rs
  set h := hgt p (Sof R) r s
  split_ifs with hc
  · have hle : p * ((y : ℕ) - s) ≤ r :=
      (Nat.mul_le_mul_left p hc.2).trans (mul_hgt_le p (Sof R) r s)
    have hlt : (r : ℕ) - p * ((y : ℕ) - s) < R := by omega
    rw [sum_eq_single ⟨(r : ℕ) - p * ((y : ℕ) - s), hlt⟩]
    · rw [Umat, if_pos ⟨hc.1, hc.2, by simp only; omega⟩]
      rfl
    · intro x _ hx
      rw [Umat, if_neg, zero_mul]
      rintro ⟨-, -, h3⟩
      apply hx
      ext
      simp only at h3 ⊢
      omega
    · simp
  · refine sum_eq_zero fun x _ => ?_
    rw [Umat, if_neg (fun h' => hc ⟨h'.1, h'.2.1⟩), zero_mul]

abbrev Umat_mul_M (p : ℕ) : Umat (OK (cq q)) R (Sof R) p * M q R = Mtil q R p := by
  refine Matrix.ext fun rs zk => ?_
  obtain ⟨r, s⟩ := rs
  set h := hgt p (Sof R) r s with hh
  rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_comm]
  simp_rw [sum_fst_Umat_mul q R p (r, s) zk]
  rw [Mtil, eval_iterate_derivative_row p r s h zk.2 (mul_hgt_le p (Sof R) r s)]

  set F : ℕ → OK (cq q) := fun y =>
    if (s : ℕ) ≤ y ∧ y - s ≤ h then
      (-1) ^ (y - s) * (h.choose (y - s) : OK (cq q)) *
        ((((r : ℕ) - p * (y - s)).descFactorial zk.2 : ℕ) *
          node q R zk.1 ^ ((r : ℕ) - p * (y - s) - zk.2) * star (node q R zk.1) ^ y)
    else 0 with hF
  have hS : (s : ℕ) + (h + 1) ≤ Sof R := by
    have : h ≤ Sof R - 1 - s := min_le_right _ _
    have := s.isLt
    omega
  refine (Fin.sum_univ_eq_sum_range F (Sof R)).trans ?_
  have hsub : Ico (s : ℕ) (s + (h + 1)) ⊆ range (Sof R) := by
    intro y hy
    simp only [mem_Ico] at hy
    simp only [mem_range]
    omega
  rw [← sum_subset hsub]
  · rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [hF]
    simp only [Nat.add_sub_cancel_left, le_add_iff_nonneg_right, zero_le, true_and, hi', if_true]
  · intro y _ hy
    simp only [mem_Ico, not_and, not_lt] at hy
    rw [hF]
    simp only
    rw [if_neg]
    rintro ⟨h1, h2⟩
    have := hy h1
    omega

abbrev minor_eq_det_Mtil {p : ℕ} (hp : 0 < p) (f : Row R → Col q R) :
    minor q R f = ((Mtil q R p).submatrix id f).det := by
  rw [minor, ← Umat_mul_M q R p, det_submatrix_mul_of_fst_unitriangular _ (Umat_diag _ _ _ p)
    (Umat_low _ _ _ p hp)]

abbrev pow_dvd_minor {p : ℕ} (hp : p.Prime) (hi : IsInert (cq q) p) (f : Row R → Col q R) :
    (p : OK (cq q)) ^ (∑ i : Row R, hgt p (Sof R) i.1 i.2) ∣ minor q R f := by
  classical
  rw [minor_eq_det_Mtil q R hp.pos]
  refine pow_sum_dvd_det _ _ (fun i : Row R => hgt p (Sof R) i.1 i.2) fun i j => ?_
  exact pow_dvd_eval_iterate_derivative p (frobenius_dvd hp hi _) _ _ _

abbrev pow_two_mul_dvd_norm_minor {p : ℕ} (hp : p.Prime) (hi : IsInert (cq q) p)
    (f : Row R → Col q R) :
    (p : ℤ) ^ (2 * ∑ i : Row R, hgt p (Sof R) i.1 i.2) ∣ QuadraticAlgebra.norm (minor q R f) := by
  obtain ⟨y, hy⟩ := pow_dvd_minor q R hp hi f
  rw [hy, map_mul, map_pow, QuadraticAlgebra.norm_natCast, ← pow_mul]
  exact dvd_mul_right _ _

end A004432Det.Divisibility

end

/- ELEM/Divisibility/Count.lean -/
section

open Finset

namespace A004432Det.Divisibility

abbrev two_mul_sum_range_id_real (n : ℕ) : 2 * ∑ j ∈ range n, (j : ℝ) = n * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

abbrev two_mul_sum_min_ge (k S : ℕ) :
    2 * (S : ℝ) * k - (k : ℝ) ^ 2 - k ≤ 2 * ∑ j ∈ range S, ((min k j : ℕ) : ℝ) := by
  rcases le_total S k with hSk | hkS
  · have : ∑ j ∈ range S, ((min k j : ℕ) : ℝ) = ∑ j ∈ range S, (j : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_right (by have := mem_range.mp hj; omega)]
    rw [this, two_mul_sum_range_id_real]
    have : (S : ℝ) ≤ k := by exact_mod_cast hSk
    nlinarith
  · rw [← sum_range_add_sum_Ico _ hkS]
    have h1 : ∑ j ∈ range k, ((min k j : ℕ) : ℝ) = ∑ j ∈ range k, (j : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_right (by have := mem_range.mp hj; omega)]
    have h2 : ∑ j ∈ Ico k S, ((min k j : ℕ) : ℝ) = ∑ j ∈ Ico k S, (k : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_left (mem_Ico.mp hj).1]
    rw [h1, h2, mul_add, two_mul_sum_range_id_real, sum_const, Nat.card_Ico, nsmul_eq_mul,
      Nat.cast_sub hkS]
    ring_nf
    exact le_refl _

abbrev floor_sum_ge (p : ℕ) (hp : 0 < p) (R : ℕ) :
    (R : ℝ) * ((R : ℝ) - p) ≤ 2 * p * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) := by
  induction R using Nat.strong_induction_on with
  | _ R ih =>
    rcases lt_or_ge R p with hRp | hRp
    · have h0 : 0 ≤ ∑ r ∈ range R, ((r / p : ℕ) : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
      have : ((R : ℝ) - p) < 0 := by
        have : (R : ℝ) < p := by exact_mod_cast hRp
        linarith
      have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      nlinarith
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hRp
      have hm : m < p + m := by omega
      have ihm := ih m hm
      rw [sum_range_add]
      have hzero : ∑ x ∈ range p, ((x / p : ℕ) : ℝ) = 0 :=
        sum_eq_zero fun x hx => by rw [Nat.div_eq_of_lt (mem_range.mp hx), Nat.cast_zero]
      have hstep : ∀ x : ℕ, (((p + x) / p : ℕ) : ℝ) = ((x / p : ℕ) : ℝ) + 1 := fun x => by
        rw [add_comm p x, Nat.add_div_right x hp, Nat.cast_add, Nat.cast_one]
      rw [hzero, sum_congr rfl fun x _ => hstep x, sum_add_distrib, sum_const, card_range,
        nsmul_eq_mul, mul_one, Nat.cast_add]
      nlinarith

abbrev sum_range_sq_le (R : ℕ) : ∑ r ∈ range R, ((r : ℝ)) ^ 2 ≤ (R : ℝ) ^ 3 / 3 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    push_cast
    have : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    nlinarith

abbrev sum_range_le (R : ℕ) : ∑ r ∈ range R, (r : ℝ) ≤ (R : ℝ) ^ 2 / 2 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    push_cast
    have : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    nlinarith

abbrev two_mul_sum_hgt_ge (p R S : ℕ) (hp : 0 < p) :
    (S : ℝ) * R * (R - p) / p - (R : ℝ) ^ 3 / (3 * p ^ 2) - (R : ℝ) ^ 2 / (2 * p) ≤
      2 * ∑ i : Fin R × Fin S, (hgt p S i.1 i.2 : ℝ) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hrow : ∀ r : Fin R, ∑ s : Fin S, (hgt p S r s : ℝ) =
      ((∑ j ∈ range S, min ((r : ℕ) / p) j : ℕ) : ℝ) := by
    intro r
    rw [← Nat.cast_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun s => hgt p S r s) S]
    exact sum_range_reflect (fun j => min ((r : ℕ) / p) j) S
  have hper : ∀ r : ℕ, 2 * (S : ℝ) * ((r / p : ℕ) : ℝ) - ((r : ℝ) / p) ^ 2 - (r : ℝ) / p ≤
      2 * ((∑ j ∈ range S, min (r / p) j : ℕ) : ℝ) := by
    intro r
    have hk0 : (0 : ℝ) ≤ ((r / p : ℕ) : ℝ) := Nat.cast_nonneg _
    have hk : ((r / p : ℕ) : ℝ) ≤ (r : ℝ) / p := Nat.cast_div_le
    generalize r / p = k at hk hk0 ⊢
    have h1 := two_mul_sum_min_ge k S
    rw [Nat.cast_sum]
    nlinarith
  rw [Fintype.sum_prod_type]
  simp_rw [hrow]
  rw [Fin.sum_univ_eq_sum_range (fun r => ((∑ j ∈ range S, min (r / p) j : ℕ) : ℝ)) R]
  have hfl : (R : ℝ) * (R - p) ≤ 2 * p * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) :=
    floor_sum_ge p hp R
  have hsum := sum_le_sum fun r (_ : r ∈ range R) => hper r
  rw [← mul_sum] at hsum
  have e1 : ∑ r ∈ range R, (2 * (S : ℝ) * ((r / p : ℕ) : ℝ) - ((r : ℝ) / p) ^ 2 - (r : ℝ) / p) =
      2 * S * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) - (∑ r ∈ range R, (r : ℝ) ^ 2) / p ^ 2 -
        (∑ r ∈ range R, (r : ℝ)) / p := by
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_div, sum_div]
    simp only [div_pow]
  rw [e1] at hsum
  have a1 : (S : ℝ) * R * (R - p) / p ≤ 2 * S * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) := by
    rw [div_le_iff₀ hp']
    have : (0 : ℝ) ≤ S := Nat.cast_nonneg _
    nlinarith
  have a2 : (∑ r ∈ range R, (r : ℝ) ^ 2) / p ^ 2 ≤ (R : ℝ) ^ 3 / (3 * p ^ 2) := by
    rw [show (R : ℝ) ^ 3 / (3 * p ^ 2) = (R : ℝ) ^ 3 / 3 / p ^ 2 by ring]
    exact div_le_div_of_nonneg_right (sum_range_sq_le R) (by positivity)
  have a3 : (∑ r ∈ range R, (r : ℝ)) / p ≤ (R : ℝ) ^ 2 / (2 * p) := by
    rw [show (R : ℝ) ^ 2 / (2 * p) = (R : ℝ) ^ 2 / 2 / p by ring]
    exact div_le_div_of_nonneg_right (sum_range_le R) hp'.le
  linarith

end A004432Det.Divisibility

end

/- ELEM/Primes/Numerics.lean -/
section

namespace A004432Det.Primes

open Real

abbrev log_four_eq : log 4 = 2 * log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

abbrev log_four_lt_three_halves : log 4 < 3 / 2 := by
  rw [log_four_eq]
  linarith [log_two_lt_d9]

abbrev log_three_lt : log 3 < 5 / 3 * log 2 := by
  have h : log ((3 : ℝ) ^ 3) < log ((2 : ℝ) ^ 5) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

abbrev log_five_lt : log 5 < 7 / 3 * log 2 := by
  have h : log ((5 : ℝ) ^ 3) < log ((2 : ℝ) ^ 7) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

abbrev three_halves_lt_log_seven : 3 / 2 < log 7 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h3 : exp 3 < 49 := by
    have he : exp 3 = exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he]
    have h1 := exp_one_lt_d9
    have h0 := (exp_pos 1).le
    calc exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 := by gcongr
      _ < 49 := by norm_num
  have hsq : exp (3 / 2) ^ 2 = exp 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  nlinarith [exp_pos (3 / 2)]

end A004432Det.Primes

end

/- ELEM/Primes/Theta.lean -/
section

namespace A004432Det.Primes

open Real Finset

abbrev theta_lt_three_halves_mul {x : ℝ} (hx : 0 < x) : Chebyshev.theta x < 3 / 2 * x :=
  (Chebyshev.theta_le_log4_mul_x hx.le).trans_lt
    (mul_lt_mul_of_pos_right log_four_lt_three_halves hx)

abbrev sum_log_le_theta {s : Finset ℕ} {n : ℕ} (hs : s ⊆ Nat.primesLE n) :
    ∑ p ∈ s, log (p : ℝ) ≤ Chebyshev.theta n := by
  rw [Chebyshev.theta_eq_sum_primesLE_log]
  exact sum_le_sum_of_subset_of_nonneg hs fun p _ _ => log_natCast_nonneg p

abbrev sum_log_lt_three_halves_mul {s : Finset ℕ} {n : ℕ} (hs : s ⊆ Nat.primesLE n)
    (hn : 0 < n) : ∑ p ∈ s, log (p : ℝ) < 3 / 2 * n :=
  (sum_log_le_theta hs).trans_lt (theta_lt_three_halves_mul (by exact_mod_cast hn))

end A004432Det.Primes

end

/- ELEM/Primes/SumLogDivSq.lean -/
section

namespace A004432Det.Primes

open Real Finset

noncomputable def sumLogDivSqBound : ℝ :=
  log 2 / 4 + log 3 / 9 + log 5 / 25 + (log 5 + 1) / 10

abbrev sumLogDivSqBound_lt : sumLogDivSqBound < 2 / 3 := by
  unfold sumLogDivSqBound
  linarith [log_three_lt, log_five_lt, log_two_lt_d9]

abbrev two_mul_log_div_sq_le {n : ℝ} (hn : 7 ≤ n) :
    2 * (log n / n ^ 2) ≤ (log (n - 2) + 1) / (n - 2) - (log n + 1) / n := by
  have ha : 0 < n - 2 := by linarith
  have hn0 : 0 < n := by linarith

  have h1 : (n - 2) * log n - 2 ≤ (n - 2) * log (n - 2) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hn0 ha)
    rw [Real.log_div hn0.ne' ha.ne'] at h
    have h' : n / (n - 2) - 1 = 2 / (n - 2) := by field_simp; ring
    rw [h'] at h
    have h'' := mul_le_mul_of_nonneg_left h ha.le
    rw [mul_div_cancel₀ _ ha.ne'] at h''
    nlinarith

  have hl : 3 / 2 ≤ log n :=
    (three_halves_lt_log_seven.trans_le (Real.log_le_log (by norm_num) hn)).le
  have h2 : n ≤ (n - 2) * log n := by nlinarith
  have key : (n - 2) * ((n - 2) * (2 * log n + (log n + 1) * n)) ≤
      (n - 2) * ((log (n - 2) + 1) * n ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg n)]
  have key' : (n - 2) * (2 * log n + (log n + 1) * n) ≤ (log (n - 2) + 1) * n ^ 2 :=
    le_of_mul_le_mul_left key ha
  have hq : (2 * log n + (log n + 1) * n) / n ^ 2 ≤ (log (n - 2) + 1) / (n - 2) := by
    rw [div_le_div_iff₀ (by positivity) ha]
    linarith
  have he : (2 * log n + (log n + 1) * n) / n ^ 2 = 2 * (log n / n ^ 2) + (log n + 1) / n := by
    field_simp
  linarith

abbrev sum_odd_tail_le (K : ℕ) :
    ∑ k ∈ range K, log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2 ≤
      (log 5 + 1) / 10 := by
  set G : ℕ → ℝ := fun k => (log ((2 * k + 5 : ℕ) : ℝ) + 1) / ((2 * k + 5 : ℕ) : ℝ) with hG
  have hstep : ∀ k, 2 * (log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2) ≤
      G k - G (k + 1) := by
    intro k
    have h7 : (7 : ℝ) ≤ ((2 * k + 7 : ℕ) : ℝ) := by push_cast; linarith [k.cast_nonneg (α := ℝ)]
    have h := two_mul_log_div_sq_le h7
    have e1 : ((2 * k + 7 : ℕ) : ℝ) - 2 = ((2 * k + 5 : ℕ) : ℝ) := by push_cast; ring
    have e2 : ((2 * (k + 1) + 5 : ℕ) : ℝ) = ((2 * k + 7 : ℕ) : ℝ) := by push_cast; ring
    rw [e1] at h
    simp only [hG, e2]
    exact h
  have htel := Finset.sum_range_sub' G K
  have hGK : 0 ≤ G K := by
    simp only [hG]
    have : (1 : ℝ) ≤ ((2 * K + 5 : ℕ) : ℝ) := by push_cast; linarith [K.cast_nonneg (α := ℝ)]
    exact div_nonneg (by linarith [Real.log_nonneg this]) (by linarith)
  have hG0 : G 0 = (log 5 + 1) / 5 := by norm_num [hG]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ range K) => hstep k
  rw [← Finset.mul_sum, htel, hG0] at hsum
  linarith

abbrev sum_log_div_sq_le {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    ∑ p ∈ s, log (p : ℝ) / (p : ℝ) ^ 2 ≤ sumLogDivSqBound := by
  set f : ℕ → ℝ := fun p => log (p : ℝ) / (p : ℝ) ^ 2 with hf
  have hf0 : ∀ p, 0 ≤ f p := fun p => div_nonneg (log_natCast_nonneg p) (sq_nonneg _)
  set K := s.sup id + 1
  set img := (range K).image (fun k => 2 * k + 7)
  have hsub : s ⊆ {2, 3, 5} ∪ img := by
    intro p hp
    have hpp := hs p hp
    have hle : p ≤ s.sup id := Finset.le_sup (f := id) hp
    rcases hpp.eq_two_or_odd' with h2 | hodd
    · simp [h2]
    · by_cases h35 : p = 3 ∨ p = 5
      · rcases h35 with h | h <;> simp [h]
      · have h7 : 7 ≤ p := by
          have h2le := hpp.two_le
          obtain ⟨j, hj⟩ := hodd
          push Not at h35
          have h4 : p ≠ 4 := by omega
          have h6 : p ≠ 6 := by omega
          omega
        apply Finset.mem_union_right
        simp only [img, Finset.mem_image, Finset.mem_range]
        obtain ⟨j, hj⟩ := hodd
        refine ⟨(p - 7) / 2, by omega, by omega⟩
  have hdisj : Disjoint ({2, 3, 5} : Finset ℕ) img := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [img, Finset.mem_image] at hb
    obtain ⟨k, _, rfl⟩ := hb
    simp at ha
  have hinj : Set.InjOn (fun k => 2 * k + 7) (range K : Set ℕ) := by
    intro a _ b _ h
    simp only at h
    omega
  calc ∑ p ∈ s, f p ≤ ∑ p ∈ {2, 3, 5} ∪ img, f p :=
        sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hf0 p
    _ = ∑ p ∈ ({2, 3, 5} : Finset ℕ), f p + ∑ p ∈ img, f p := sum_union hdisj
    _ = (log 2 / 4 + log 3 / 9 + log 5 / 25) +
          ∑ k ∈ range K, log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2 := by
        rw [sum_image hinj]
        simp only [hf]
        norm_num
        ring
    _ ≤ (log 2 / 4 + log 3 / 9 + log 5 / 25) + (log 5 + 1) / 10 := by
        linarith [sum_odd_tail_le K]
    _ = sumLogDivSqBound := by unfold sumLogDivSqBound; ring

abbrev sum_log_div_sq_lt_two_thirds {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    ∑ p ∈ s, log (p : ℝ) / (p : ℝ) ^ 2 < 2 / 3 :=
  (sum_log_div_sq_le hs).trans_lt sumLogDivSqBound_lt

abbrev summable_log_div_sq :
    Summable fun p : Nat.Primes => log ((p : ℕ) : ℝ) / ((p : ℕ) : ℝ) ^ 2 := by
  refine summable_of_sum_le (c := sumLogDivSqBound)
    (fun p => div_nonneg (log_natCast_nonneg _) (sq_nonneg _)) fun u => ?_
  have h := sum_log_div_sq_le (s := u.map (Function.Embedding.subtype _))
    (by intro p hp; obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp; exact q.2)
  exact (Finset.sum_map u (Function.Embedding.subtype _)
    fun p : ℕ => log (p : ℝ) / (p : ℝ) ^ 2).symm.trans_le h

abbrev tsum_log_div_sq_lt_two_thirds :
    ∑' p : Nat.Primes, log ((p : ℕ) : ℝ) / ((p : ℕ) : ℝ) ^ 2 < 2 / 3 := by
  refine lt_of_le_of_lt ?_ sumLogDivSqBound_lt
  refine tsum_le_of_sum_le' ?_ fun u => ?_
  · unfold sumLogDivSqBound
    have h2 := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    have h3 := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
    have h5 := Real.log_nonneg (show (1 : ℝ) ≤ 5 by norm_num)
    positivity
  · have h := sum_log_div_sq_le (s := u.map (Function.Embedding.subtype _))
      (by intro p hp; obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp; exact q.2)
    exact (Finset.sum_map u (Function.Embedding.subtype _)
    fun p : ℕ => log (p : ℝ) / (p : ℝ) ^ 2).symm.trans_le h

end A004432Det.Primes

end

/- ELEM/Divisibility/Main.lean -/
section

open Finset Real

namespace A004432Det.Divisibility

abbrev norm_pos_of_ne_zero {c : ℕ} (hc : 1 ≤ c) {z : OK c} (hz : z ≠ 0) :
    0 < QuadraticAlgebra.norm z := by
  rw [QuadraticAlgebra.norm_def]
  have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
  rcases eq_or_ne z.im 0 with him | him
  · have hre : z.re ≠ 0 := by
      intro hre
      exact hz (QuadraticAlgebra.ext hre him)
    rw [him]
    simp only [mul_zero, sub_zero, add_zero]
    exact mul_self_pos.mpr hre
  · have h1 : 0 < z.im * z.im := mul_self_pos.mpr him
    have hcpos : (0 : ℤ) < c := by omega
    nlinarith only [mul_pos hcpos h1, sq_nonneg z.re]

variable (q R : ℕ)

abbrev divisibility_of_subset (hq : AnalyticSetting q) (hq4 : q ^ 4 < R)
    (f : Row R → Col q R) (hf : minor q R f ≠ 0) (P : Finset ℕ) (hPR : P ⊆ Nat.primesLE R)
    (hPi : ∀ p ∈ P, IsInert (cq q) p) :
    (∑ p ∈ P, Real.log p / p) - (∑ p ∈ P, Real.log p / p) / (2 * Sof R) - 79 / 18 ≤
      Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R) := by
  classical
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (hPR hp)

  have hR : 144 ≤ R := by
    have h1 : 32768 ≤ q := hq.large
    have : 144 ≤ q ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h1 4)
    omega
  have hS0 : 0 < Sof R := by unfold Sof; omega
  have hS13 : R ≤ 13 * Sof R := by unfold Sof; omega
  set S := Sof R with hSdef
  set H : ℕ → ℕ := fun p => ∑ i : Row R, hgt p (Sof R) i.1 i.2 with hH

  set N := QuadraticAlgebra.norm (minor q R f) with hN
  have hc : 1 ≤ cq q := by unfold cq; have := hq.large; omega
  have hNpos : 0 < N := norm_pos_of_ne_zero hc hf
  have hdvd : ∏ p ∈ P, (p : ℤ) ^ (2 * H p) ∣ N := by
    refine Finset.prod_dvd_of_coprime ?_ fun p hp => pow_two_mul_dvd_norm_minor q R (hPp p hp)
      (hPi p hp) f
    intro p hp p' hp' hne
    exact (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hPp p hp) (hPp p' hp')).mpr hne)).pow
  have hle : ∏ p ∈ P, (p : ℤ) ^ (2 * H p) ≤ N := Int.le_of_dvd hNpos hdvd
  have hpow : ∀ p ∈ P, (0 : ℝ) < (p : ℝ) ^ (2 * H p) := fun p hp =>
    pow_pos (by exact_mod_cast (hPp p hp).pos) _
  have hlog : ∑ p ∈ P, 2 * (H p : ℝ) * Real.log p ≤ Real.log (Delta q R f) := by
    have e : ∑ p ∈ P, 2 * (H p : ℝ) * Real.log p = Real.log (∏ p ∈ P, (p : ℝ) ^ (2 * H p)) := by
      rw [Real.log_prod (fun p hp => (hpow p hp).ne')]
      refine sum_congr rfl fun p _ => ?_
      rw [Real.log_pow]
      push_cast
      ring
    rw [e, Delta]
    refine Real.log_le_log (prod_pos hpow) ?_
    rw [← hN]
    exact_mod_cast hle

  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS0
  have hterm : ∀ p ∈ P,
      (S : ℝ) * R ^ 2 * (Real.log p / p) - S * R * Real.log p - (R : ℝ) ^ 3 / 3 * (Real.log p / p ^ 2)
        - (R : ℝ) ^ 2 / 2 * (Real.log p / p) ≤ 2 * (H p : ℝ) * Real.log p := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hPp p hp).pos
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (hPp p hp).one_lt.le)
    have h13 := two_mul_sum_hgt_ge p R S (hPp p hp).pos
    have hHc : (H p : ℝ) = ∑ i : Fin R × Fin S, (hgt p S i.1 i.2 : ℝ) := by
      rw [hH]
      push_cast
      rfl
    rw [← hHc] at h13
    have e : (S : ℝ) * R ^ 2 * (Real.log p / p) - S * R * Real.log p -
        (R : ℝ) ^ 3 / 3 * (Real.log p / p ^ 2) - (R : ℝ) ^ 2 / 2 * (Real.log p / p) =
        ((S : ℝ) * R * (R - p) / p - (R : ℝ) ^ 3 / (3 * p ^ 2) - (R : ℝ) ^ 2 / (2 * p)) *
          Real.log p := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right h13 hlogp
  have hsum := sum_le_sum hterm
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    ← mul_sum] at hsum

  have hθ : ∑ p ∈ P, Real.log p < 3 / 2 * R :=
    A004432Det.Primes.sum_log_lt_three_halves_mul hPR (by omega)
  have hB : ∑ p ∈ P, Real.log p / (p : ℝ) ^ 2 < 2 / 3 :=
    A004432Det.Primes.sum_log_div_sq_lt_two_thirds hPp
  have hI : 0 ≤ ∑ p ∈ P, Real.log p / p := sum_nonneg fun p hp =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hPp p hp).one_lt.le)) (Nat.cast_nonneg _)
  set I := ∑ p ∈ P, Real.log p / p
  set θ := ∑ p ∈ P, Real.log p
  set B := ∑ p ∈ P, Real.log p / (p : ℝ) ^ 2
  have t1 : (S : ℝ) * R * θ ≤ S * R * (3 / 2 * R) :=
    mul_le_mul_of_nonneg_left hθ.le (by positivity)
  have t2 : (R : ℝ) ^ 3 / 3 * B ≤ (R : ℝ) ^ 3 / 3 * (2 / 3) :=
    mul_le_mul_of_nonneg_left hB.le (by positivity)
  have t3 : (R : ℝ) ^ 3 ≤ (R : ℝ) ^ 2 * (13 * S) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hS13) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have e : (I - I / (2 * S) - 79 / 18) * ((R : ℝ) ^ 2 * S) =
      S * R ^ 2 * I - (R : ℝ) ^ 2 / 2 * I - 79 / 18 * R ^ 2 * S := by
    field_simp
  rw [e]
  nlinarith

end A004432Det.Divisibility

namespace A004432Det

abbrev divisibilityBound : DivisibilityBound := by
  classical
  intro q R hq _ _ hq4 _ f hf
  unfold Iinert
  exact Divisibility.divisibility_of_subset q R hq hq4 f hf _ (filter_subset _ _)
    fun p hp => (mem_filter.mp hp).2

end A004432Det

end

/- ELEM/Primes/Mertens.lean -/
section

namespace A004432Det.Primes

open Nat hiding log
open Real Finset

abbrev log_factorial_eq_sum (m : ℕ) :
    log ((m ! : ℕ) : ℝ) = ∑ p ∈ primesLE m, ((m !).factorization p : ℝ) * log (p : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization]
  refine Finsupp.sum_of_support_subset _ ?_ _ (fun p _ => by simp)
  intro p hp
  rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
  exact mem_primesLE.mpr ⟨(Nat.Prime.dvd_factorial hp.1).mp hp.2.1, hp.1⟩

abbrev factorization_factorial_mul_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (p - 1) * (m !).factorization p ≤ m := by
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp, sub_one_mul_padicValNat_factorial]
  exact Nat.sub_le _ _

abbrev div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (m : ℕ) :
    m / p ≤ (m !).factorization p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hb : Nat.log p m < m + 1 := Nat.lt_succ_of_lt (Nat.log_lt_self p hm.ne')
  rw [Nat.factorization_factorial hp hb]
  have h1 : 1 ∈ Ico 1 (m + 1) := by simp; omega
  have := Finset.single_le_sum (f := fun i => m / p ^ i) (fun _ _ => Nat.zero_le _) h1
  simpa using this

abbrev factorization_factorial_mul_log_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ((m !).factorization p : ℝ) * log (p : ℝ) ≤
      m * (log (p : ℝ) / p) + 2 * m * (log (p : ℝ) / (p : ℝ) ^ 2) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hl : 0 ≤ log (p : ℝ) := log_natCast_nonneg p
  have hv : ((p : ℝ) - 1) * ((m !).factorization p : ℝ) ≤ m := by
    have := (Nat.cast_le (α := ℝ)).mpr (factorization_factorial_mul_le hp m)
    rwa [Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one] at this

  have hdiv : ((m !).factorization p : ℝ) ≤ m / ((p : ℝ) - 1) := by
    rw [le_div_iff₀ hp1]; linarith
  have hfrac : (m : ℝ) / ((p : ℝ) - 1) ≤ m / p + 2 * m / (p : ℝ) ^ 2 := by
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    have hp0 : (0 : ℝ) < p := by linarith
    rw [div_add_div _ _ hp0.ne' (by positivity), div_le_div_iff₀ hp1 (by positivity)]
    nlinarith [mul_nonneg hm (sub_nonneg.mpr hp2), mul_nonneg (mul_nonneg hm hp0.le)
      (sub_nonneg.mpr hp2)]
  calc ((m !).factorization p : ℝ) * log (p : ℝ) ≤ (m / p + 2 * m / (p : ℝ) ^ 2) * log p :=
        mul_le_mul_of_nonneg_right (hdiv.trans hfrac) hl
    _ = m * (log (p : ℝ) / p) + 2 * m * (log (p : ℝ) / (p : ℝ) ^ 2) := by ring

abbrev mul_log_div_sub_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    m * (log (p : ℝ) / p) - log (p : ℝ) ≤ ((m !).factorization p : ℝ) * log (p : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hl : 0 ≤ log (p : ℝ) := log_natCast_nonneg p
  have hfl : (m : ℝ) / p - 1 ≤ ((m / p : ℕ) : ℝ) := by
    rw [← Nat.floor_div_eq_div (K := ℝ)]
    exact (Nat.sub_one_lt_floor _).le
  have hv : (m : ℝ) / p - 1 ≤ ((m !).factorization p : ℝ) :=
    hfl.trans (by exact_mod_cast div_le_factorization_factorial hp m)
  calc m * (log (p : ℝ) / p) - log (p : ℝ) = ((m : ℝ) / p - 1) * log p := by ring
    _ ≤ ((m !).factorization p : ℝ) * log (p : ℝ) := mul_le_mul_of_nonneg_right hv hl

abbrev mul_log_sub_le_log_factorial (m : ℕ) :
    (m : ℝ) * log m - m ≤ log ((m ! : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hf0 : (0 : ℝ) < (m ! : ℕ) := by exact_mod_cast m.factorial_pos
  have h := Real.pow_div_factorial_le_exp (m : ℝ) hm0.le m
  have h' := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div (by positivity) hf0.ne', Real.log_pow] at h'
  linarith

abbrev log_factorial_le_mul_log (m : ℕ) : log ((m ! : ℕ) : ℝ) ≤ m * log m := by
  have hf0 : (0 : ℝ) < (m ! : ℕ) := by exact_mod_cast m.factorial_pos
  have h : ((m ! : ℕ) : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have := Real.log_le_log hf0 h
  rwa [Real.log_pow] at this

abbrev log_sub_lt_sum_log_div {m : ℕ} (hm : 1 ≤ m) :
    log (m : ℝ) - 7 / 3 < ∑ p ∈ primesLE m, log (p : ℝ) / p := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hB := sum_log_div_sq_lt_two_thirds (s := primesLE m) fun p hp => prime_of_mem_primesLE hp
  have hsum : log ((m ! : ℕ) : ℝ) ≤
      m * ∑ p ∈ primesLE m, log (p : ℝ) / p +
        2 * m * ∑ p ∈ primesLE m, log (p : ℝ) / (p : ℝ) ^ 2 := by
    rw [log_factorial_eq_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p hp =>
      factorization_factorial_mul_log_le (prime_of_mem_primesLE hp) m
  have hlow := mul_log_sub_le_log_factorial m

  have : (m : ℝ) * (log m - 7 / 3) < m * ∑ p ∈ primesLE m, log (p : ℝ) / p := by
    nlinarith
  exact lt_of_mul_lt_mul_left this hm0.le

abbrev sum_log_div_lt_log_add {m : ℕ} (hm : 1 ≤ m) :
    ∑ p ∈ primesLE m, log (p : ℝ) / p < log (m : ℝ) + 3 / 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hθ := sum_log_lt_three_halves_mul (s := primesLE m) (n := m) (subset_refl _) hm
  have hsum : m * ∑ p ∈ primesLE m, log (p : ℝ) / p - ∑ p ∈ primesLE m, log (p : ℝ) ≤
      log ((m ! : ℕ) : ℝ) := by
    rw [log_factorial_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun p hp => mul_log_div_sub_le (prime_of_mem_primesLE hp) m
  have hup := log_factorial_le_mul_log m
  have : (m : ℝ) * ∑ p ∈ primesLE m, log (p : ℝ) / p < m * (log m + 3 / 2) := by
    nlinarith
  exact lt_of_mul_lt_mul_left this hm0.le

abbrev sum_Ioc_eq_sub {m n : ℕ} (hmn : m ≤ n) :
    ∑ p ∈ (Ioc m n).filter Nat.Prime, log (p : ℝ) / p =
      ∑ p ∈ primesLE n, log (p : ℝ) / p - ∑ p ∈ primesLE m, log (p : ℝ) / p := by
  rw [eq_sub_iff_add_eq, ← Finset.sum_filter_add_sum_filter_not (primesLE n) (fun p => m < p)]
  congr 2
  · ext p
    by_cases hp : p.Prime <;> simp only [mem_filter, mem_Ioc, mem_primesLE, hp, and_true,
      and_false, false_and]
    omega
  · ext p
    by_cases hp : p.Prime <;> simp only [mem_filter, mem_primesLE, not_lt, hp, and_true,
      and_false, false_and]
    omega

abbrev log_sub_log_sub_lt_sum_Ioc {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    log (n : ℝ) - log (m : ℝ) - 23 / 6 < ∑ p ∈ (Ioc m n).filter Nat.Prime, log (p : ℝ) / p := by
  rw [sum_Ioc_eq_sub hmn]
  linarith [log_sub_lt_sum_log_div (hm.trans hmn), sum_log_div_lt_log_add hm]

abbrev sum_log_div_lt_log_add_of_subset {s : Finset ℕ} {n : ℕ} (hs : s ⊆ primesLE n)
    (hn : 1 ≤ n) : ∑ p ∈ s, log (p : ℝ) / p < log (n : ℝ) + 3 / 2 :=
  (sum_le_sum_of_subset_of_nonneg hs fun p _ _ =>
    div_nonneg (log_natCast_nonneg p) p.cast_nonneg).trans_lt (sum_log_div_lt_log_add hn)

end A004432Det.Primes

end

/- ELEM/Primes/LemmaTwo.lean -/
section

namespace A004432Det.Primes

abbrev lemmaTwoTheta : A004432Det.LemmaTwoTheta := fun _ hx =>
  theta_lt_three_halves_mul (by linarith)

abbrev lemmaTwoA : A004432Det.LemmaTwoA := fun _ hm =>
  ⟨log_sub_lt_sum_log_div (by omega), sum_log_div_lt_log_add (by omega)⟩

abbrev lemmaTwoB : A004432Det.LemmaTwoB :=
  ⟨summable_log_div_sq, tsum_log_div_sq_lt_two_thirds⟩

end A004432Det.Primes

end

namespace A004432Det

/-- The determinant upper bound on the total inert weight uses only a
large multiple of four and one inert auxiliary prime. -/
abbrev inert_weight_bound {n R : ℕ} (hn : 8192 ≤ n) (hR : R.Prime)
    (hi : IsInert n R) (hlo : (4*n)^4 < R) (hhi : R ≤ (4*n)^5) :
    Iinert (4*n) R-Iinert (4*n) R/(2*(Sof R:ℝ))-79/18 ≤
      9/16*Real.log R+25/96*Real.log (4*n:ℕ)+25/24*Real.log 2+6*Real.log R/R := by
  have hq : AnalyticSetting (4*n) := ⟨by omega, dvd_mul_right _ _⟩
  have he : IsInert (cq (4*n)) R := by simpa [cq] using hi
  obtain ⟨f,hf⟩ := nonvanishing _ _ hq hR he hlo hhi
  exact (divisibilityBound _ _ hq hR he hlo hhi f hf).trans (Size.sizeBound _ _ hq hR he hlo hhi f hf)

end A004432Det

namespace A004432DetComparison

open Real

private abbrev density_mul {m s t : ℝ} (hs : 0 < s)
    (h : 64 * m * t ≤ s) : m / s * t ≤ 1 / 64 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hs]
  linarith

/-- Split-prime weight between the fourth and fifth powers of the conductor. -/
abbrev split_weight_four_five {m s t a : ℝ} (hm : 0 ≤ m) (hs : 0 < s)
    (ht : 0 ≤ t) (ha : s ≤ a) (h : 64 * m * t ≤ s) :
    2*m*(4*t/a) + (5*m/s)*(4*t + ((5*t)^2 - (4*t)^2)/2) ≤
      1 + 20/64 + (45/128)*t := by
  have ha0 := hs.trans_le ha
  have hfirst : 2*m*(4*t/a) ≤ 1 := by
    rw [show 2*m*(4*t/a) = (8*m*t)/a by ring, div_le_one ha0]
    nlinarith only [h, ha, mul_nonneg hm ht]
  have hK := density_mul hs h
  have hK₂ := mul_le_mul_of_nonneg_right hK ht
  calc
    _ = 2*m*(4*t/a)+(20*(m/s*t)+(45/2)*(m/s*t*t)) := by ring
    _ ≤ 1+(20*(1/64)+(45/2)*((1/64)*t)) := add_le_add hfirst
      (add_le_add (mul_le_mul_of_nonneg_left hK (by norm_num))
        (mul_le_mul_of_nonneg_left hK₂ (by norm_num)))
    _ = _ := by ring

/-- Split-prime weight from half the square root of the radicand up to the
auxiliary prime. Here `l` is the logarithm of the lower endpoint. -/
abbrev split_weight_critical {m s t y l : ℝ} (hm : 0 ≤ m) (hs : 0 < s)
    (hy₀ : 0 ≤ y) (hy : y ≤ 5*t) (hl : l ≤ t/2) (h : 64*m*t ≤ s) :
    2*m*(l/(s/2)) + (5*m/s)*(l + (y^2 - l^2)/2) ≤ (25/128)*y + 9/128 := by
  have hK := density_mul hs h
  have hK₀ := div_nonneg hm hs.le
  have hKl := mul_le_mul_of_nonneg_left hl hK₀
  have hKy := mul_le_mul_of_nonneg_left hy hK₀
  have hKyy := mul_le_mul_of_nonneg_right hKy hy₀
  have hKty := mul_le_mul_of_nonneg_right hK hy₀
  have hKll := mul_nonneg hK₀ (sq_nonneg l)
  have hL : m/s*l ≤ 1/128 := calc
    _ ≤ m/s*(t/2) := hKl
    _ = (m/s*t)/2 := by ring
    _ ≤ (1/64)/2 := div_le_div_of_nonneg_right hK (by norm_num)
    _ = _ := by norm_num
  have hY : m/s*y*y ≤ (5/64)*y := calc
    _ ≤ m/s*(5*t)*y := hKyy
    _ = 5*(m/s*t*y) := by ring
    _ ≤ 5*((1/64)*y) := mul_le_mul_of_nonneg_left hKty (by norm_num)
    _ = _ := by ring
  rw [show 2*m*(l/(s/2)) = 4*(m/s)*l by field_simp [hs.ne'] <;> ring]
  calc
    _ = 9*(m/s*l)+(5/2)*(m/s*y*y)-(5/2)*(m/s*l^2) := by ring
    _ ≤ 9*(m/s*l)+(5/2)*(m/s*y*y) := sub_le_self _ (mul_nonneg (by norm_num) hKll)
    _ ≤ 9*(1/128)+(5/2)*((5/64)*y) :=
      add_le_add (mul_le_mul_of_nonneg_left hL (by norm_num))
        (mul_le_mul_of_nonneg_left hY (by norm_num))
    _ = _ := by ring

/-- The two finite-height error terms in the determinant bound cost at most one. -/
abbrev determinant_errors {R S I : ℝ} (hR : 1024 ≤ R) (hS : R ≤ 16*S)
    (hI : I ≤ Real.log R + 3/2) :
    I/(2*S) + 6*Real.log R/R ≤ 1 := by
  have hR₀ : 0 < R := by linarith
  have hS₀ : 0 < 2*S := by linarith
  have hlog : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hs₀ := Real.sqrt_pos.mpr hR₀
  have hsq := Real.sq_sqrt hR₀.le
  have hs : 32 ≤ Real.sqrt R := Real.le_sqrt_of_sq_le (by norm_num; exact hR)
  have hy : Real.log R ≤ 2*Real.sqrt R := by
    have hlog' := Real.log_le_sub_one_of_pos hs₀
    rw [Real.log_sqrt hR₀.le] at hlog'
    linarith
  have hfrac : I/(2*S) ≤ (8*(Real.log R + 3/2))/R := by
    rw [div_le_div_iff₀ hS₀ hR₀]
    have hr := mul_le_mul_of_nonneg_right hI hR₀.le
    have hr' := mul_le_mul_of_nonneg_left hS (by linarith : 0 ≤ Real.log R + 3/2)
    nlinarith only [hr, hr']
  calc
    I/(2*S) + 6*Real.log R/R ≤ (8*(Real.log R + 3/2))/R + 6*Real.log R/R :=
      add_le_add_left hfrac _
    _ ≤ 1 := by
      rw [← add_div, div_le_one hR₀]
      have hr := mul_le_mul_of_nonneg_right hs hs₀.le
      nlinarith only [hy, hs, hsq, hr]

/-- At the finite sieve boundary the logarithm of `4n` already exceeds 22. -/
abbrev conductor_log {n : ℕ} (hn : 2^30 ≤ n) : 22 ≤ Real.log (4*(n:ℝ)) := by
  have hq : (2:ℝ)^32 ≤ 4*(n:ℝ) := by exact_mod_cast (show 2^32 ≤ 4*n by omega)
  have h := Real.log_le_log (by positivity) hq
  rw [Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_gt_d9]

abbrev auxiliary_mass_gap {t S A B : ℝ} (ht : 22 ≤ t) (hA : 5*t-7/3 < A)
    (hB : B < 4*t+3/2) (hS : S ≤ 1+20/64+(45/128)*t) : S < A-B := by
  linarith

/-- The determinant and the mass of the split, ramified and inert primes
give contradictory bounds for the inert weight. -/
abbrev critical_mass_gap {t y S W A I E₁ E₂ : ℝ}
    (ht : 22 ≤ t) (hy : 4*t ≤ y) (hS : S ≤ (25/128)*y+9/128)
    (hW : W ≤ t/4+1) (hA : y-7/3 < A) (he : A = I+S+W)
    (hd : I-E₁-79/18 ≤ (9/16)*y+(25/96)*t+(25/24)*Real.log 2+E₂)
    (herr : E₁+E₂ ≤ 1) : False := by
  linarith [Real.log_two_lt_d9]

end A004432DetComparison

namespace A004432PrimeMass

open Classical Finset Real

def Inert (n p : ℕ) : Prop := ∀ r : ZMod p, r^2 ≠ -(n : ZMod p) + 0*r

def Split (n p : ℕ) : Prop :=
  p.Prime ∧ 2 < p ∧ ∃ r : ZMod p, r ≠ 0 ∧ r^2+(n : ZMod p)=0

noncomputable def weight (p : ℕ) : ℝ := log (p:ℝ)/p

noncomputable def total (R : ℕ) : ℝ := ∑ p ∈ Nat.primesLE R, weight p

open Classical in
noncomputable def inertMass (n R : ℕ) : ℝ :=
  ∑ p ∈ (Nat.primesLE R).filter (Inert n), weight p

open Classical in
noncomputable def splitIndicator (n p : ℕ) : ℝ := if Split n p then 1 else 0

noncomputable def splitInterval (n L R : ℕ) : ℝ :=
  ∑ p ∈ Ioc L R, weight p * splitIndicator n p

private abbrev weight_nonneg (p : ℕ) : 0 ≤ weight p :=
  div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg p)

abbrev split_or_dvd {p n : ℕ} (hp : p.Prime) (hodd : 2 < p) (hi : ¬Inert n p) :
    Split n p ∨ p ∣ n := by
  classical
  unfold Inert at hi
  push Not at hi
  obtain ⟨r,hr⟩ := hi
  have hr' : r^2 = -(n : ZMod p) := by simpa using hr
  by_cases hz : r=0
  · right
    apply (ZMod.natCast_eq_zero_iff n p).mp
    simpa [hz] using hr'.symm
  · exact Or.inl ⟨hp,hodd,r,hz,eq_neg_iff_add_eq_zero.mp hr'⟩

private abbrev factor_log_le {n : ℕ} (hn : 0 < n) :
    (∑ p ∈ n.primeFactors, log (p:ℝ)) ≤ log n := by
  have hpos : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.mem_primeFactors.mp hp).1.pos
  have hle := Nat.le_of_dvd hn n.prod_primeFactors_dvd
  have hlog := Real.log_le_log (show 0 < ((∏ p ∈ n.primeFactors, p : ℕ):ℝ) by
    exact_mod_cast hpos) (show ((∏ p ∈ n.primeFactors, p : ℕ):ℝ) ≤ n by
    exact_mod_cast hle)
  rw [Nat.cast_prod, Real.log_prod] at hlog
  · exact hlog
  · intro p hp
    exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero

open Classical in
private noncomputable def exceptional (n R : ℕ) : Finset ℕ :=
  (Nat.primesLE R).filter fun p => ¬Inert n p ∧ ¬Split n p

/-- The two small primes cost at most one. Every remaining exceptional
prime divides the radicand and its weight is at most one fourth of its logarithm. -/
abbrev exceptional_weight {n : ℕ} (hn : 0 < n) (R : ℕ) :
    (∑ p ∈ exceptional n R, weight p) ≤ log n/4+1 := by
  classical
  let E := exceptional n R
  let H := E.filter (fun p => 3 < p)
  let L := E.filter (fun p => ¬3 < p)
  have hex {p} (hp : p ∈ E) : p ∈ Nat.primesLE R ∧ ¬Inert n p ∧ ¬Split n p :=
    Finset.mem_filter.mp hp
  have hsub : H ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hE,hp3⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpR,hi,hs⟩ := hex hE
    have hprime := Nat.prime_of_mem_primesLE hpR
    exact Nat.mem_primeFactors.mpr
      ⟨hprime,(split_or_dvd hprime (by omega) hi).resolve_left hs,hn.ne'⟩
  have hH : (∑ p ∈ H, weight p) ≤ log n/4 := by
    calc
      _ ≤ ∑ p ∈ H, log (p:ℝ)/4 := by
        apply Finset.sum_le_sum
        intro p hp
        have hp4 : 4 ≤ p := (Finset.mem_filter.mp hp).2
        exact div_le_div_of_nonneg_left (log_natCast_nonneg p) (by norm_num) (by exact_mod_cast hp4)
      _ = (∑ p ∈ H, log (p:ℝ))/4 := (Finset.sum_div _ _ _).symm
      _ ≤ (∑ p ∈ n.primeFactors, log (p:ℝ))/4 := by
        exact div_le_div_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => log_natCast_nonneg p)
          (by norm_num)
      _ ≤ log n/4 := div_le_div_of_nonneg_right (factor_log_le hn) (by norm_num)
  have hlow : L ⊆ ({2,3} : Finset ℕ) := by
    intro p hp
    obtain ⟨hpE,hp3⟩ := Finset.mem_filter.mp hp
    have hp2 := (Nat.prime_of_mem_primesLE (hex hpE).1).two_le
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have hL := Finset.sum_le_sum_of_subset_of_nonneg hlow fun p _ _ => weight_nonneg p
  have hsmall : (∑ p ∈ ({2,3}:Finset ℕ), weight p) ≤ 1 := by
    norm_num [weight] <;> linarith [Real.log_two_lt_d9,Real.log_three_lt_d9]
  have heq : (∑ p ∈ H, weight p)+(∑ p ∈ L, weight p)=∑ p ∈ E, weight p :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  change (∑ p ∈ E, weight p) ≤ _
  rw [←heq]
  exact add_le_add hH (hL.trans hsmall)

abbrev split_interval_filter (n L R : ℕ) :
    splitInterval n L R = ∑ p ∈ (Ioc L R).filter (Split n), weight p := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h : Split n p <;> simp [splitIndicator,h]

/-- Once the split primes below the cutoff have been excluded, the
determinant's inert sum and the interval estimate cover every unramified prime. -/
abbrev total_le {n L R : ℕ} (hn : 0 < n) (hcut : ∀ p, Split n p → L < p) :
    total R ≤ inertMass n R + splitInterval n L R + (log n/4+1) := by
  classical
  let P := Nat.primesLE R
  have hsplit : P.filter (Split n)=(Ioc L R).filter (Split n) := by
    ext p
    simp only [P,Finset.mem_filter,Nat.mem_primesLE,Finset.mem_Ioc]
    exact ⟨fun h => ⟨⟨hcut _ h.2,h.1.1⟩,h.2⟩,fun h => ⟨⟨h.1.2,h.2.1⟩,h.2⟩⟩
  have hcover : (∑ p ∈ P, weight p) ≤ (∑ p ∈ P.filter (Inert n), weight p) +
      (∑ p ∈ P.filter (Split n), weight p) + (∑ p ∈ exceptional n R, weight p) := by
    change _ ≤ _+_+(∑ p ∈ P.filter (fun p => ¬Inert n p ∧ ¬Split n p), weight p)
    simp only [Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    by_cases hi : Inert n p <;> by_cases hs : Split n p <;>
      simp [hi,hs,weight_nonneg]
  rw [hsplit,←split_interval_filter] at hcover
  exact hcover.trans (add_le_add_right (exceptional_weight hn R) _)

abbrev inert_le_total (n R : ℕ) : inertMass n R ≤ total R := by
  classical
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun p _ _ => weight_nonneg p

abbrev interval_total_eq {L R : ℕ} (hle : L ≤ R) :
    (∑ p ∈ (Ioc L R).filter Nat.Prime, weight p)=total R-total L := by
  classical
  let P := Nat.primesLE R
  have hhi : P.filter (fun p => L<p)=(Ioc L R).filter Nat.Prime := by
    ext p
    simp only [P,Finset.mem_filter,Nat.mem_primesLE,Finset.mem_Ioc]
    exact ⟨fun h => ⟨⟨h.2,h.1.1⟩,h.1.2⟩,fun h => ⟨⟨h.1.2,h.2⟩,h.1.1⟩⟩
  have hlo : P.filter (fun p => ¬L<p)=Nat.primesLE L := by
    ext p
    simp only [P,Finset.mem_filter,Nat.mem_primesLE,not_lt]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hle,h.2⟩,h.1⟩⟩
  have he := Finset.sum_filter_add_sum_filter_not P (fun p => L<p) weight
  rw [hhi,hlo] at he
  exact eq_sub_iff_add_eq.mpr he

/-- A prime past the radicand cannot ramify. If this entire interval had
no inert prime, its full prime weight would equal its split weight. -/
abbrev full_interval_of_no_inert {n L R : ℕ} (hn : 0 < n) (hnL : n ≤ L) (hL : 2 ≤ L)
    (h : ¬∃ p, p.Prime ∧ Inert n p ∧ L < p ∧ p ≤ R) :
    (∑ p ∈ (Ioc L R).filter Nat.Prime, weight p)=splitInterval n L R := by
  classical
  rw [split_interval_filter]
  have heq : (Ioc L R).filter Nat.Prime=(Ioc L R).filter (Split n) := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_Ioc]
    constructor
    · rintro ⟨hp,hprime⟩
      have hi : ¬Inert n p := fun he => h ⟨p,hprime,he,hp.1,hp.2⟩
      have hnd : ¬p ∣ n := fun hd => (lt_of_le_of_lt hnL hp.1).not_ge (Nat.le_of_dvd hn hd)
      exact ⟨hp,(split_or_dvd hprime (hL.trans_lt hp.1) hi).resolve_right hnd⟩
    · exact fun hp => ⟨hp.1,hp.2.1⟩
  rw [heq]

abbrev lower_cutoff {n : ℕ} (hfour : ¬4 ∣ n)
    (hsmall : ∀ p, Split n p → ¬4*p^2<n) :
    ∀ p, Split n p → ⌊Real.sqrt n/2⌋₊ < p := by
  intro p hp
  have hne : n ≠ 4*p^2 := fun e => hfour ⟨p^2,e⟩
  have hlt : n < 4*p^2 := lt_of_le_of_ne (le_of_not_gt (hsmall p hp)) hne
  have hlt' : (n:ℝ) < 4*(p:ℝ)^2 := by exact_mod_cast hlt
  have hs := (Real.sqrt_lt (Nat.cast_nonneg n)
    (show 0 ≤ 2*(p:ℝ) by positivity)).mpr (by nlinarith only [hlt'])
  apply (Nat.floor_lt (show 0 ≤ Real.sqrt n/2 by positivity)).mpr
  linarith

end A004432PrimeMass

namespace A004432PrimeMass

open Finset Real A004432DetComparison

/-- The counting estimate and the determinant bound exclude a bad radicand
once its root multiplicity satisfies the displayed inequality. -/
abbrev exclude_of_multiplicity {n : ℕ} {m : ℝ} (hn : 2^30 ≤ n) (hfour : ¬4 ∣ n)
    (hm : 0 ≤ m) (hdensity : 64*m*log (4*(n:ℝ)) ≤ Real.sqrt n)
    (hsmall : ∀ p, Split n p → ¬4*p^2<n)
    (hcount : ∀ {a b : ℝ}, exp 1 ≤ a → a ≤ b →
      splitInterval n ⌊a⌋₊ ⌊b⌋₊ ≤ 2*m*(log a/a)+(5*m/Real.sqrt n)*
        (log a+(log b^2-log a^2)/2))
    (hprimes : ∀ k : ℕ, 2 ≤ k → log k-7/3 < total k ∧ total k < log k+3/2)
    (hdet : ∀ R : ℕ, R.Prime → Inert n R → (4*n)^4 < R → R ≤ (4*n)^5 →
      inertMass n R-inertMass n R/(2*((R/12:ℕ):ℝ))-79/18 ≤
        9/16*log R+25/96*log (4*n:ℕ)+25/24*log 2+6*log R/R) : False := by
  let q := 4*n
  let s := Real.sqrt (n:ℝ)
  let t := log (q:ℝ)
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hs0 : 0 < s := Real.sqrt_pos.mpr hnR
  have hnq : n ≤ q := by dsimp [q]; omega
  have hq4 : q ≤ q^4 := Nat.le_pow (by decide)
  have hq45 : q^4 ≤ q^5 := Nat.pow_le_pow_right (hn0.trans_le hnq) (by decide)
  have hnqR : (n:ℝ) ≤ q := by exact_mod_cast hnq
  have h6 : (6:ℝ) ≤ s := Real.le_sqrt_of_sq_le (by
    exact_mod_cast (show 6^2 ≤ n by omega))
  have hsN : s ≤ n := Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hn0))
  have hlowR : s ≤ ((q^4:ℕ):ℝ) := hsN.trans (by exact_mod_cast hnq.trans hq4)
  have he : exp 1 ≤ s/2 := by linarith [Real.exp_one_lt_three]
  have he' : exp 1 ≤ ((q^4:ℕ):ℝ) := by linarith
  have ht : 22 ≤ t := by simpa [t,q] using conductor_log hn
  have hd : 64*m*t ≤ s := by simpa [t,q,s] using hdensity
  have hlogpow (j : ℕ) : log ((q^j:ℕ):ℝ)=(j:ℝ)*t := by
    rw [Nat.cast_pow,Real.log_pow]
  have h45R : ((q^4:ℕ):ℝ) ≤ ((q^5:ℕ):ℝ) := by exact_mod_cast hq45
  have hS' := hcount he' h45R
  rw [Nat.floor_natCast,Nat.floor_natCast,hlogpow,hlogpow] at hS'
  norm_num only [Nat.cast_ofNat] at hS'
  have hS := hS'.trans (split_weight_four_five hm hs0 (by linarith : 0 ≤ t) hlowR hd)
  have h2q : 2 ≤ q^4 := by omega
  have hA := (hprimes (q^5) (h2q.trans hq45)).1
  have hB := (hprimes (q^4) h2q).2
  rw [hlogpow] at hA hB
  norm_num only [Nat.cast_ofNat] at hA hB
  have hgap := auxiliary_mass_gap ht hA hB hS
  obtain ⟨R,hRp,hRi,hRlo,hRhi⟩ :
      ∃ R, R.Prime ∧ Inert n R ∧ q^4<R ∧ R≤q^5 := by
    by_contra h
    have hfull := full_interval_of_no_inert hn0 (hnq.trans hq4) h2q h
    exact (ne_of_lt hgap) (hfull.symm.trans (interval_total_eq hq45))
  let y := log (R:ℝ)
  let I := inertMass n R
  let L := ⌊s/2⌋₊
  let S := splitInterval n L R
  have hRlow : 1024 ≤ R := by omega
  have hR0 : 0 < (R:ℝ) := by exact_mod_cast hRp.pos
  have hlow' : ((q^4:ℕ):ℝ) ≤ R := by exact_mod_cast hRlo.le
  have hRloglo := Real.log_le_log (show 0<((q^4:ℕ):ℝ) by
    exact_mod_cast hn0.trans_le (hnq.trans hq4)) hlow'
  have hRloghi := Real.log_le_log hR0 (show (R:ℝ) ≤ ((q^5:ℕ):ℝ) by
    exact_mod_cast hRhi)
  rw [hlogpow] at hRloglo hRloghi
  have hylo : 4*t ≤ y := by simpa only [Nat.cast_ofNat] using hRloglo
  have hyhi : y ≤ 5*t := by simpa only [Nat.cast_ofNat] using hRloghi
  have hhalf : log (s/2) ≤ t/2 := by
    calc
      _ ≤ log s := Real.log_le_log (by positivity) (by linarith)
      _ = log (n:ℝ)/2 := Real.log_sqrt hnR.le
      _ ≤ t/2 := div_le_div_of_nonneg_right (Real.log_le_log hnR hnqR) (by norm_num)
  have hScrit := hcount he (show s/2 ≤ (R:ℝ) by linarith)
  rw [Nat.floor_natCast] at hScrit
  have hScrit' : S ≤ 25/128*y+9/128 := hScrit.trans
    (split_weight_critical hm hs0 (by linarith : 0 ≤ y) hyhi hhalf hd)
  have hpR := hprimes R (by omega)
  have htotal : total R ≤ I+S+(log n/4+1) := total_le hn0 (lower_cutoff hfour hsmall)
  have hlogn : log (n:ℝ) ≤ t := Real.log_le_log hnR hnqR
  have hW : total R-(I+S) ≤ t/4+1 := by linarith
  have hwidth : (R:ℝ) ≤ 16*((R/12:ℕ):ℝ) := by
    exact_mod_cast (show R ≤ 16*(R/12) by omega)
  have herr := determinant_errors (show (1024:ℝ) ≤ R by exact_mod_cast hRlow)
    hwidth ((inert_le_total n R).trans hpR.2.le)
  exact critical_mass_gap (t:=t) (y:=y) (I:=I) (S:=S) (A:=total R)
    (W:=total R-(I+S)) (E₁:=I/(2*((R/12:ℕ):ℝ))) (E₂:=6*y/R)
    ht hylo hScrit' hW hpR.1 (by ring) (hdet R hRp hRi hRlo hRhi) herr

end A004432PrimeMass

namespace A095811DetBridge

open Finset Real A004432DetComparison A004432PrimeMass

/-- Tightened determinant error bound using `1000000 <= R` (`sqrt R >= 1000`). -/
private theorem determinant_errors_small {R S I : ℝ} (hR : 1000000 ≤ R) (hS : R ≤ 16 * S)
    (hI : I ≤ Real.log R + 3 / 2) :
    I / (2 * S) + 6 * Real.log R / R ≤ 1 / 20 := by
  have hR₀ : 0 < R := by linarith
  have hS₀ : 0 < 2 * S := by linarith
  have hs₀ := Real.sqrt_pos.mpr hR₀
  have hsq := Real.sq_sqrt hR₀.le
  have hs : 1000 ≤ Real.sqrt R := Real.le_sqrt_of_sq_le (by norm_num; exact hR)
  have hy : Real.log R ≤ 2 * Real.sqrt R := by
    have hlog' := Real.log_le_sub_one_of_pos hs₀
    rw [Real.log_sqrt hR₀.le] at hlog'
    linarith
  have hfrac : I / (2 * S) ≤ (8 * (Real.log R + 3 / 2)) / R := by
    rw [div_le_div_iff₀ hS₀ hR₀]
    have hr := mul_le_mul_of_nonneg_right hI hR₀.le
    have hr' := mul_le_mul_of_nonneg_left hS (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ R)] : 0 ≤ Real.log R + 3 / 2)
    nlinarith only [hr, hr']
  calc
    I / (2 * S) + 6 * Real.log R / R ≤ (8 * (Real.log R + 3 / 2)) / R + 6 * Real.log R / R :=
      add_le_add_left hfrac _
    _ ≤ 1 / 20 := by
      rw [← add_div, div_le_iff₀ hR₀]
      have hr := mul_le_mul_of_nonneg_right hs hs₀.le
      nlinarith only [hy, hs, hsq, hr]

private theorem log_le_pow2 {p : ℝ} (hp : 0 < p) (k : ℕ) :
    Real.log p ≤ (k : ℝ) * Real.log 2 + p / (2 : ℝ) ^ k - 1 := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h1 := Real.log_le_sub_one_of_pos (div_pos hp h2k)
  rw [Real.log_div hp.ne' h2k.ne', Real.log_pow] at h1
  linarith

private theorem log_ge_pow2 {p : ℝ} (hp : 0 < p) (k : ℕ) :
    (k : ℝ) * Real.log 2 + 1 - (2 : ℝ) ^ k / p ≤ Real.log p := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h1 := Real.log_le_sub_one_of_pos (div_pos h2k hp)
  rw [Real.log_div h2k.ne' hp.ne', Real.log_pow] at h1
  linarith

private theorem log_ge_of_nat (N k num den : ℕ) (hN : 0 < N) (hden : 0 < den)
    (hcheck : num * (10000000000 * N) + den * (10000000000 * 2 ^ k) ≤
      den * (k * 6931471803 + 10000000000) * N) :
    (num : ℝ) / (den : ℝ) ≤ Real.log (N : ℝ) := by
  have h2lo : (6931471803 : ℝ) / 10000000000 < Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have h := log_ge_pow2 hNR k
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hcheckR : (num : ℝ) * (10000000000 * (N : ℝ)) + (den : ℝ) * (10000000000 * (2 : ℝ) ^ k) ≤
      (den : ℝ) * ((k : ℝ) * 6931471803 + 10000000000) * (N : ℝ) := by
    exact_mod_cast hcheck
  have hrat : (num : ℝ) / (den : ℝ) ≤ (k : ℝ) * ((6931471803 : ℝ) / 10000000000) + 1 - (2 : ℝ) ^ k / (N : ℝ) := by
    rw [show (k : ℝ) * ((6931471803 : ℝ) / 10000000000) + 1 - (2 : ℝ) ^ k / (N : ℝ) =
        (((k : ℝ) * 6931471803 + 10000000000) * (N : ℝ) - 10000000000 * (2 : ℝ) ^ k) / (10000000000 * (N : ℝ)) by
      field_simp]
    rw [div_le_div_iff₀ hdenR (by positivity)]
    linarith
  have hmul : (k : ℝ) * ((6931471803 : ℝ) / 10000000000) ≤ (k : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left h2lo.le hk0
  linarith

private theorem log_le_of_nat (N k num den : ℕ) (hN : 0 < N) (hden : 0 < den)
    (hcheck : den * (k * 6931471808 * 2 ^ k + 10000000000 * N) ≤
      (num + den) * (10000000000 * 2 ^ k)) :
    Real.log (N : ℝ) ≤ (num : ℝ) / (den : ℝ) := by
  have h2hi : Real.log 2 < (6931471808 : ℝ) / 10000000000 := by
    have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h := log_le_pow2 hNR k
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hcheckR : (den : ℝ) * ((k : ℝ) * 6931471808 * (2 : ℝ) ^ k + 10000000000 * (N : ℝ)) ≤
      ((num : ℝ) + (den : ℝ)) * (10000000000 * (2 : ℝ) ^ k) := by
    exact_mod_cast hcheck
  have hrat : (k : ℝ) * ((6931471808 : ℝ) / 10000000000) + (N : ℝ) / (2 : ℝ) ^ k - 1 ≤ (num : ℝ) / (den : ℝ) := by
    rw [show (k : ℝ) * ((6931471808 : ℝ) / 10000000000) + (N : ℝ) / (2 : ℝ) ^ k - 1 =
        ((k : ℝ) * 6931471808 * (2 : ℝ) ^ k + 10000000000 * (N : ℝ) - 10000000000 * (2 : ℝ) ^ k) / (10000000000 * (2 : ℝ) ^ k) by
      field_simp]
    rw [div_le_div_iff₀ (by positivity) hdenR]
    linarith
  have hmul : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * ((6931471808 : ℝ) / 10000000000) :=
    mul_le_mul_of_nonneg_left h2hi.le hk0
  linarith

private theorem weight_le_of_ge {p a : ℕ} (ha : 3 ≤ a) (hp : a ≤ p) (k : ℕ) {B : ℝ}
    (hB : ((k : ℝ) * Real.log 2 + (a : ℝ) / (2 : ℝ) ^ k - 1) / (a : ℝ) ≤ B)
    (hlog : 1 ≤ (k : ℝ) * Real.log 2 + (a : ℝ) / (2 : ℝ) ^ k - 1) :
    weight p ≤ B := by
  unfold weight
  have haR : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hpR : (a : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have ha0 : (0 : ℝ) < (a : ℝ) := by linarith
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  rw [div_le_iff₀ hp0]
  have h1 := Real.log_le_sub_one_of_pos (div_pos hp0 ha0)
  rw [Real.log_div hp0.ne' ha0.ne'] at h1
  have h2 := log_le_pow2 ha0 k
  set L := (k : ℝ) * Real.log 2 + (a : ℝ) / (2 : ℝ) ^ k - 1
  have hBa : L ≤ B * (a : ℝ) := (div_le_iff₀ ha0).mp hB
  have hstep : Real.log (p : ℝ) ≤ (L - 1) + (p : ℝ) / (a : ℝ) := by linarith
  have hmul : (L - 1) * (a : ℝ) + (p : ℝ) ≤ (L - 1) * (p : ℝ) + (p : ℝ) := by
    have : 0 ≤ L - 1 := by linarith
    nlinarith
  have hkey : ((L - 1) + (p : ℝ) / (a : ℝ)) * (a : ℝ) ≤ L * (p : ℝ) := by
    field_simp
    linarith
  have hkey2 : L * (p : ℝ) ≤ (B * (a : ℝ)) * (p : ℝ) :=
    mul_le_mul_of_nonneg_right hBa hp0.le
  have hkey3 : ((L - 1) + (p : ℝ) / (a : ℝ)) * (a : ℝ) ≤ (B * (p : ℝ)) * (a : ℝ) := by
    linarith
  have hkey4 : (L - 1) + (p : ℝ) / (a : ℝ) ≤ B * (p : ℝ) :=
    le_of_mul_le_mul_right hkey3 ha0
  linarith

private theorem weight_le_085 {p : ℕ} (hp : 47 ≤ p) : weight p ≤ 0.085 := by
  have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h2lo : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  exact weight_le_of_ge (a := 47) (by decide) hp 5 (by norm_num; linarith) (by norm_num; linarith)

private theorem weight_le_036 {p : ℕ} (hp : 138 ≤ p) : weight p ≤ 0.036 := by
  have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h2lo : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  exact weight_le_of_ge (a := 138) (by decide) hp 7 (by norm_num; linarith) (by norm_num; linarith)

private theorem weight_le_0006 {p : ℕ} (hp : 18000 ≤ p) : weight p ≤ 0.0006 := by
  have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h2lo : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  exact weight_le_of_ge (a := 18000) (by decide) hp 14 (by norm_num; linarith) (by norm_num; linarith)

private theorem weight_le_38 {p : ℕ} (hp : p.Prime) : weight p ≤ 0.38 := by
  have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h2lo : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  rcases eq_or_lt_of_le hp.two_le with rfl | hgt
  · unfold weight; norm_num; linarith
  · exact weight_le_of_ge (a := 3) (by decide) (by omega) 2 (by norm_num; linarith) (by norm_num; linarith)

private def S14 : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43}

private theorem S14_card : S14.card = 14 := by decide

private theorem S14_sum_le : (∑ p ∈ S14, weight p) ≤ 2.74 := by
  have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have w2 : weight 2 ≤ 0.347 := by unfold weight; norm_num; linarith
  have w3 : weight 3 ≤ 0.379 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 3 by norm_num) 2; norm_num at h ⊢; linarith
  have w5 : weight 5 ≤ 0.328 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 5 by norm_num) 2; norm_num at h ⊢; linarith
  have w7 : weight 7 ≤ 0.280 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 7 by norm_num) 3; norm_num at h ⊢; linarith
  have w11 : weight 11 ≤ 0.224 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 11 by norm_num) 3; norm_num at h ⊢; linarith
  have w13 : weight 13 ≤ 0.199 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 13 by norm_num) 4; norm_num at h ⊢; linarith
  have w17 : weight 17 ≤ 0.167 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 17 by norm_num) 4; norm_num at h ⊢; linarith
  have w19 : weight 19 ≤ 0.156 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 19 by norm_num) 4; norm_num at h ⊢; linarith
  have w23 : weight 23 ≤ 0.139 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 23 by norm_num) 5; norm_num at h ⊢; linarith
  have w29 : weight 29 ≤ 0.117 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 29 by norm_num) 5; norm_num at h ⊢; linarith
  have w31 : weight 31 ≤ 0.111 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 31 by norm_num) 5; norm_num at h ⊢; linarith
  have w37 : weight 37 ≤ 0.098 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 37 by norm_num) 5; norm_num at h ⊢; linarith
  have w41 : weight 41 ≤ 0.092 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 41 by norm_num) 5; norm_num at h ⊢; linarith
  have w43 : weight 43 ≤ 0.089 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 43 by norm_num) 5; norm_num at h ⊢; linarith
  dsimp only [S14]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  linarith

private theorem S14_mem_ge_085 : ∀ p ∈ S14, 0.085 ≤ weight p := by
  have h2lo : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  intro p hp
  dsimp only [S14] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold weight; norm_num; linarith
  · unfold weight; have h := log_ge_pow2 (show (0 : ℝ) < 3 by norm_num) 1; norm_num at h ⊢; linarith
  · unfold weight; have h := log_ge_pow2 (show (0 : ℝ) < 5 by norm_num) 2; norm_num at h ⊢; linarith
  · unfold weight; have h := log_ge_pow2 (show (0 : ℝ) < 7 by norm_num) 3; norm_num at h ⊢; linarith
  · unfold weight; have h := log_ge_pow2 (show (0 : ℝ) < 11 by norm_num) 3; norm_num at h ⊢; linarith
  · unfold weight; have h := log_ge_pow2 (show (0 : ℝ) < 13 by norm_num) 4; norm_num at h ⊢; linarith
  · unfold weight; have h := log_ge_pow2 (show (0 : ℝ) < 17 by norm_num) 4; norm_num at h ⊢; linarith
  · unfold weight; have h := log_ge_pow2 (show (0 : ℝ) < 19 by norm_num) 4; norm_num at h ⊢; linarith
  · unfold weight; have h := log_ge_pow2 (show (0 : ℝ) < 23 by norm_num) 4; norm_num at h ⊢; linarith
  · unfold weight; have h := log_ge_pow2 (show (0 : ℝ) < 29 by norm_num) 5; norm_num at h ⊢; linarith
  · unfold weight; have h := log_ge_pow2 (show (0 : ℝ) < 31 by norm_num) 5; norm_num at h ⊢; linarith
  · unfold weight; have h := log_ge_pow2 (show (0 : ℝ) < 37 by norm_num) 5; norm_num at h ⊢; linarith
  · unfold weight; have h := log_ge_pow2 (show (0 : ℝ) < 41 by norm_num) 5; norm_num at h ⊢; linarith
  · unfold weight; have h := log_ge_pow2 (show (0 : ℝ) < 43 by norm_num) 5; norm_num at h ⊢; linarith

/-- Any set of at most 14 primes has total `log p / p` weight at most `2.74`. -/
private theorem sum_weight_card_le_14 {E : Finset ℕ} (hpr : ∀ p ∈ E, p.Prime)
    (hcard : E.card ≤ 14) : (∑ p ∈ E, weight p) ≤ 2.74 := by
  classical
  have h1 : (∑ p ∈ E, weight p) = (∑ p ∈ E ∩ S14, weight p) + (∑ p ∈ E \ S14, weight p) := by
    rw [← Finset.sum_union disjoint_inf_sdiff]
    congr 1; ext x; simp; tauto
  have h2 : (∑ p ∈ S14, weight p) = (∑ p ∈ E ∩ S14, weight p) + (∑ p ∈ S14 \ E, weight p) := by
    rw [← Finset.sum_union (by rw [Finset.inter_comm]; exact disjoint_inf_sdiff)]
    congr 1; ext x; simp; tauto
  have hcard_le : (E \ S14).card ≤ (S14 \ E).card := by
    have hE := Finset.card_inter_add_card_sdiff E S14
    have hS := Finset.card_inter_add_card_sdiff S14 E
    rw [Finset.inter_comm] at hS
    have hS14 := S14_card
    omega
  have hge47 : ∀ p ∈ E \ S14, 47 ≤ p := by
    intro p hp
    obtain ⟨hpE, hpS⟩ := Finset.mem_sdiff.mp hp
    have hprime := hpr p hpE
    by_contra! hlt
    have hmem : ∀ q : ℕ, q < 47 → q.Prime → q ∈ S14 := by decide
    exact hpS (hmem p hlt hprime)
  have hle_out : (∑ p ∈ E \ S14, weight p) ≤ ((E \ S14).card : ℝ) * 0.085 := by
    calc (∑ p ∈ E \ S14, weight p) ≤ ∑ _p ∈ E \ S14, (0.085 : ℝ) :=
          Finset.sum_le_sum fun p hp => weight_le_085 (hge47 p hp)
      _ = ((E \ S14).card : ℝ) * 0.085 := by simp
  have hge_in : ((S14 \ E).card : ℝ) * 0.085 ≤ ∑ p ∈ S14 \ E, weight p := by
    calc ((S14 \ E).card : ℝ) * 0.085 = ∑ _p ∈ S14 \ E, (0.085 : ℝ) := by simp
      _ ≤ ∑ p ∈ S14 \ E, weight p :=
          Finset.sum_le_sum fun p hp => S14_mem_ge_085 p (Finset.mem_sdiff.mp hp).1
  have hcardR : ((E \ S14).card : ℝ) ≤ ((S14 \ E).card : ℝ) := by exact_mod_cast hcard_le
  have hS14_ub := S14_sum_le
  linarith

private def firstOdd10 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private theorem firstOdd10_gap_fin : ∀ i : Fin 9, ∀ q : Fin 32, (q : ℕ).Prime →
    firstOdd10[i.val]'(by change _ < 10; omega) < q →
    firstOdd10[i.val + 1]'(by change _ < 10; omega) ≤ q := by decide

private theorem firstOdd10_le31 : ∀ i : Fin 9,
    firstOdd10[i.val + 1]'(by change _ < 10; omega) ≤ 31 := by decide

private theorem firstOdd10_prod :
    (∏ i : Fin 10, firstOdd10[i.val]'(by change _ < 10; omega)) = 100280245065 := by decide

private theorem odd_primeFactors_le_nine {D : ℕ} (hD0 : 0 < D) (hDlt : D < 100280245065) :
    ((Nat.primeFactors D).filter (· ≠ 2)).card ≤ 9 := by
  by_contra! hge10
  let S := (Nat.primeFactors D).filter (· ≠ 2)
  let L := S.sort (· ≤ ·)
  have hLlen : 10 ≤ L.length := by
    rw [Finset.length_sort]; exact hge10
  have hLmem : ∀ p ∈ L, p.Prime ∧ 2 < p := by
    intro p hp
    have hpS : p ∈ S := (Finset.mem_sort (· ≤ ·)).mp hp
    have hpf := (Finset.mem_filter.mp hpS).1
    have hne2 := (Finset.mem_filter.mp hpS).2
    have hpr := (Nat.mem_primeFactors.mp hpf).1
    exact ⟨hpr, by have := hpr.two_le; omega⟩
  have hLpw : L.Pairwise (· < ·) := by
    have h1 := Finset.pairwise_sort S (· ≤ ·)
    have hnd := Finset.sort_nodup (r := (· ≤ ·)) S
    exact (List.Pairwise.and h1 hnd).imp (fun h => lt_of_le_of_ne h.1 h.2)
  have hgap : ∀ i : Fin 9, ∀ q : ℕ, q.Prime →
      firstOdd10[i.val]'(by change _ < 10; omega) < q →
      firstOdd10[i.val + 1]'(by change _ < 10; omega) ≤ q := by
    intro i q hq hgt
    by_cases h32 : q < 32
    · exact firstOdd10_gap_fin i ⟨q, h32⟩ hq hgt
    · have := firstOdd10_le31 i; omega
  have hidx : ∀ i : ℕ, (hi : i < 10) → firstOdd10[i]'(by change _ < 10; omega) ≤ L[i]'(by omega) := by
    intro i
    induction i with
    | zero =>
      intro _
      have := (hLmem (L[0]'(by omega)) (List.getElem_mem _)).2
      change 3 ≤ _; omega
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hlt : L[k]'(by omega) < L[k + 1]'(by omega) :=
        List.pairwise_iff_getElem.mp hLpw k (k + 1) (by omega) (by omega) (by omega)
      have hq := (hLmem (L[k + 1]'(by omega)) (List.getElem_mem _)).1
      exact hgap ⟨k, by omega⟩ _ hq (lt_of_le_of_lt hprev hlt)
  have hprod10 : (∏ i : Fin 10, firstOdd10[i.val]'(by change _ < 10; omega)) ≤
      (∏ i : Fin 10, L[i.val]'(by omega)) :=
    Finset.prod_le_prod' fun i _ => hidx i.val i.isLt
  have htake : (∏ i : Fin 10, L[i.val]'(by omega)) = (L.take 10).prod := by
    rw [← List.prod_ofFn]
    congr 1
    apply List.ext_getElem
    · simp [L.length_take, min_eq_left hLlen]
    · intro i hi1 hi2
      rw [List.getElem_ofFn, List.getElem_take]
  have htake_le : (L.take 10).prod ≤ L.prod := by
    conv_rhs => rw [← List.take_append_drop 10 L]
    rw [List.prod_append]
    have hpos : 0 < (L.drop 10).prod := List.prod_pos fun x hx =>
      (hLmem x (List.mem_of_mem_drop hx)).1.pos
    exact Nat.le_mul_of_pos_right _ hpos
  have hLprod : L.prod = ∏ p ∈ S, p := by
    have hperm : L.Perm S.toList := Finset.sort_perm_toList (r := (· ≤ ·)) S
    rw [hperm.prod_eq, Finset.prod_toList]
  have hSdvd : (∏ p ∈ S, p) ∣ D := by
    have hsub : S ⊆ D.primeFactors := Finset.filter_subset _ _
    have hd1 : (∏ p ∈ S, p) ∣ (∏ p ∈ D.primeFactors, p) := Finset.prod_dvd_prod_of_subset _ _ _ hsub
    exact hd1.trans (Nat.prod_primeFactors_dvd D)
  have hSleD : (∏ p ∈ S, p) ≤ D := Nat.le_of_dvd hD0 hSdvd
  have hval := firstOdd10_prod
  omega

/-- Monotonicity of `H * C * log(4D) <= sqrt(D)` from basepoint `D0`. -/
private theorem density_of_base {D D0 : ℕ} {H C : ℝ}
    (hD0 : 10 ≤ D0) (hD : D0 ≤ D) (hHC : 0 ≤ H * C)
    (hlog_ge : 2 ≤ Real.log ((4 * D0 : ℕ) : ℝ))
    (hbase : H * C * Real.log ((4 * D0 : ℕ) : ℝ) ≤ Real.sqrt (D0 : ℝ)) :
    H * C * Real.log ((4 * D : ℕ) : ℝ) ≤ Real.sqrt (D : ℝ) := by
  have hD0R : (0 : ℝ) < (D0 : ℝ) := by exact_mod_cast (show 0 < D0 by omega)
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hs0 : 0 < Real.sqrt (D0 : ℝ) := Real.sqrt_pos.mpr hD0R
  have hs : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hDR
  set u := Real.sqrt (D : ℝ) / Real.sqrt (D0 : ℝ)
  have hu1 : 1 ≤ u := by
    rw [le_div_iff₀ hs0, one_mul]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hD)
  have hu_sq : u ^ 2 = (D : ℝ) / (D0 : ℝ) := by
    dsimp [u]; rw [div_pow, Real.sq_sqrt hDR.le, Real.sq_sqrt hD0R.le]
  have h4eq : ((4 * D : ℕ) : ℝ) = ((4 * D0 : ℕ) : ℝ) * u ^ 2 := by
    rw [hu_sq]; push_cast; field_simp
  have hlogD : Real.log ((4 * D : ℕ) : ℝ) = Real.log ((4 * D0 : ℕ) : ℝ) + 2 * Real.log u := by
    rw [h4eq, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  have hlogu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlog_le : Real.log ((4 * D : ℕ) : ℝ) ≤ Real.log ((4 * D0 : ℕ) : ℝ) * u := by
    nlinarith
  calc H * C * Real.log ((4 * D : ℕ) : ℝ)
      ≤ H * C * (Real.log ((4 * D0 : ℕ) : ℝ) * u) := mul_le_mul_of_nonneg_left hlog_le hHC
    _ = (H * C * Real.log ((4 * D0 : ℕ) : ℝ)) * u := by ring
    _ ≤ Real.sqrt (D0 : ℝ) * u := mul_le_mul_of_nonneg_right hbase (by linarith)
    _ = Real.sqrt (D : ℝ) := by dsimp [u]; field_simp

private theorem split_mul_four_iff {m p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    (∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) ↔
    (∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + ((4 * m : ℕ) : ZMod p) = 0) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact absurd (Nat.le_of_dvd (by decide) hd) (by omega)
  constructor
  · rintro ⟨t, ht0, ht⟩
    refine ⟨2 * t, mul_ne_zero h2ne ht0, ?_⟩
    push_cast
    linear_combination 4 * ht
  · rintro ⟨t, ht0, ht⟩
    refine ⟨t * (2 : ZMod p)⁻¹, mul_ne_zero ht0 (inv_ne_zero h2ne), ?_⟩
    push_cast at ht
    have hinv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
    calc (t * (2 : ZMod p)⁻¹) ^ 2 + (m : ZMod p)
        = (t ^ 2 + 4 * (m : ZMod p)) * ((2 : ZMod p)⁻¹) ^ 2 := by
          have : (4 : ZMod p) * ((2 : ZMod p)⁻¹) ^ 2 = 1 := by
            calc (4 : ZMod p) * ((2 : ZMod p)⁻¹) ^ 2
                = ((2 : ZMod p) * (2 : ZMod p)⁻¹) ^ 2 := by ring
              _ = 1 := by rw [hinv, one_pow]
          linear_combination -(m : ZMod p) * this
      _ = 0 := by rw [ht, zero_mul]

set_option maxHeartbeats 800000 in
/-- Core analytic contradiction with small split primes bounded via `pair_count` & `single_count`. -/
private theorem contra_core {D m h : ℕ} (hm : 1431306240 ≤ m) (hD_eq : D = m ∨ D = 4 * m)
    (hh_pos : 0 < h) (hh_le : h ≤ 120)
    (hC28 : (h : ℝ) * 28 * Real.log ((4 * D : ℕ) : ℝ) ≤ Real.sqrt (D : ℝ))
    (hlog_lo : 22.43 ≤ Real.log ((4 * D : ℕ) : ℝ))
    (hcard : ∀ X : ℕ, Real.sqrt (D : ℝ) / 4 ≤ (X : ℝ) → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ X ∧
        ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (D : ZMod p) = 0) →
      (P.card : ℝ) ≤ Real.pi * (h : ℝ) * ((X : ℝ) / Real.sqrt (D : ℝ)))
    (hpair4 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p ∧ 4 * p ^ 4 < m ∧
      ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) → P.card ≤ 4)
    (hsingle29 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p ∧ 4 * p ^ 2 < m ∧
      ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) → P.card ≤ 29)
    (hsingle60 : D = 4 * m → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p ∧ 4 * p ^ 2 < 4 * m ∧
      ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + ((4 * m : ℕ) : ZMod p) = 0) → P.card ≤ 60) :
    False := by
  classical
  let q := 4 * D
  let s := Real.sqrt (D : ℝ)
  let t := Real.log (q : ℝ)
  have hDge : 1431306240 ≤ D := by rcases hD_eq with rfl | rfl <;> omega
  have hD0 : 0 < D := by omega
  have hDR : 0 < (D : ℝ) := by exact_mod_cast hD0
  have hs0 : 0 < s := Real.sqrt_pos.mpr hDR
  have hDq : D ≤ q := by dsimp [q]; omega
  have hq4 : q ≤ q ^ 4 := Nat.le_pow (by decide)
  have hq45 : q ^ 4 ≤ q ^ 5 := Nat.pow_le_pow_right (hD0.trans_le hDq) (by decide)
  have hDqR : (D : ℝ) ≤ q := by exact_mod_cast hDq
  have hs37k : (37000 : ℝ) ≤ s := Real.le_sqrt_of_sq_le (by exact_mod_cast (show 37000 ^ 2 ≤ D by omega))
  have hsN : s ≤ D := Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hD0))
  have hlowR : s ≤ ((q ^ 4 : ℕ) : ℝ) := hsN.trans (by exact_mod_cast hDq.trans hq4)
  have he : Real.exp 1 ≤ s / 2 := by linarith [Real.exp_one_lt_three]
  have ht : 22.43 ≤ t := hlog_lo
  have ht0 : 0 < t := by linarith
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have habel_of_C : ∀ {C : ℝ}, 0 < C → (h : ℝ) * C * t ≤ s →
      ∀ {a b : ℝ}, s / 2 ≤ a → a ≤ b →
      splitInterval D ⌊a⌋₊ ⌊b⌋₊ ≤ (Real.pi / (C * t)) *
        (Real.log a + (Real.log b ^ 2 - Real.log a ^ 2) / 2) := by
    intro C hC hCs a b ha hab
    have hae : Real.exp 1 ≤ a := he.trans ha
    have hEq : splitInterval D ⌊a⌋₊ ⌊b⌋₊ =
        ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (Real.log (k : ℝ) / k) * A004432Spacing.splitInd D k := rfl
    rw [hEq]
    have hB := A004432Spacing.affine_weight_bound (A004432Spacing.splitInd D)
      (fun p => by unfold A004432Spacing.splitInd; split_ifs <;> norm_num)
      (A := 0) (B := Real.pi / (C * t)) hae hab (by
        intro u hu
        have hu0 : 0 < u := (Real.exp_pos 1).trans_le (hae.trans hu.1)
        have hfl_ge : s / 4 ≤ (⌊u⌋₊ : ℝ) := by
          have hlt := Nat.lt_floor_add_one u
          linarith [ha, hu.1, hs37k]
        let P := (Icc 0 ⌊u⌋₊).filter (A004432Spacing.OddSplit D)
        have hP (p : ℕ) (hp : p ∈ P) := Finset.mem_filter.mp hp
        have H := hcard ⌊u⌋₊ hfl_ge P
          (fun p hp => ⟨(hP p hp).2.1, (hP p hp).2.2.1, (Finset.mem_Icc.mp (hP p hp).1).2,
            (hP p hp).2.2.2⟩)
        have hc : (∑ k ∈ Icc 0 ⌊u⌋₊, A004432Spacing.splitInd D k) = (P.card : ℝ) := by
          simp [A004432Spacing.splitInd, P, Finset.sum_boole]
        rw [hc, zero_add]
        have hfl_le : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu0.le
        have hstep1 : Real.pi * (h : ℝ) * ((⌊u⌋₊ : ℝ) / s) ≤ Real.pi * (h : ℝ) * (u / s) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hfl_le hs0.le) (by positivity)
        have hstep2 : Real.pi * (h : ℝ) * (u / s) ≤ Real.pi / (C * t) * u := by
          have hCt : 0 < C * t := by positivity
          rw [show Real.pi * (h : ℝ) * (u / s) = (Real.pi * u) * ((h : ℝ) / s) by ring,
              show Real.pi / (C * t) * u = (Real.pi * u) * (1 / (C * t)) by ring]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_div_iff₀ hs0 hCt, one_mul]
          linarith
        exact H.trans (hstep1.trans hstep2))
    simpa [zero_mul, zero_add] using hB
  have hlogpow (j : ℕ) : Real.log ((q ^ j : ℕ) : ℝ) = (j : ℝ) * t := by
    rw [Nat.cast_pow, Real.log_pow]
  have h45R : ((q ^ 4 : ℕ) : ℝ) ≤ ((q ^ 5 : ℕ) : ℝ) := by exact_mod_cast hq45
  have hSaux := habel_of_C (C := 28) (by norm_num) hC28 (by linarith) h45R
  rw [Nat.floor_natCast, Nat.floor_natCast, hlogpow, hlogpow] at hSaux
  have h45_cast : ((4 : ℕ) : ℝ) = 4 ∧ ((5 : ℕ) : ℝ) = 5 := by norm_num
  rw [h45_cast.1, h45_cast.2] at hSaux
  have hSaux_lt : splitInterval D (q ^ 4) (q ^ 5) < t - 23 / 6 := by
    have hcoeff : Real.pi / (28 * t) ≤ 3.1416 / (28 * t) :=
      div_le_div_of_nonneg_right hpi.le (by positivity)
    have hpos : 0 ≤ 4 * t + ((5 * t) ^ 2 - (4 * t) ^ 2) / 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff hpos
    have hsimp : 3.1416 / (28 * t) * (4 * t + ((5 * t) ^ 2 - (4 * t) ^ 2) / 2) =
        3.1416 / 28 * (4 + 9 / 2 * t) := by field_simp; ring
    linarith
  have h2q : 2 ≤ q ^ 4 := by omega
  have hA : 5 * t - 7 / 3 < total (q ^ 5) := by
    have h := (A004432Det.Primes.lemmaTwoA (q ^ 5) (h2q.trans hq45)).1
    rw [hlogpow] at h; norm_num only [Nat.cast_ofNat] at h; exact h
  have hB : total (q ^ 4) < 4 * t + 3 / 2 := by
    have h := (A004432Det.Primes.lemmaTwoA (q ^ 4) h2q).2
    rw [hlogpow] at h; norm_num only [Nat.cast_ofNat] at h; exact h
  have hgap : splitInterval D (q ^ 4) (q ^ 5) < total (q ^ 5) - total (q ^ 4) := by linarith only [hSaux_lt, hA, hB]
  obtain ⟨R, hRp, hRi, hRlo, hRhi⟩ :
      ∃ R, R.Prime ∧ Inert D R ∧ q ^ 4 < R ∧ R ≤ q ^ 5 := by
    by_contra hno
    have hfull := full_interval_of_no_inert hD0 (hDq.trans hq4) h2q hno
    exact (ne_of_lt hgap) (hfull.symm.trans (interval_total_eq hq45))
  let y := Real.log (R : ℝ)
  let I := inertMass D R
  let L := ⌊s / 2⌋₊
  let S := splitInterval D L R
  have hRlow : 1000000 ≤ R := by
    have hq_ge : 1000000 ≤ q := by dsimp [q]; omega
    exact le_trans hq_ge (le_trans hq4 hRlo.le)
  have hR0 : 0 < (R : ℝ) := by exact_mod_cast hRp.pos
  have hlow' : ((q ^ 4 : ℕ) : ℝ) ≤ R := by exact_mod_cast hRlo.le
  have hRloglo := Real.log_le_log (show 0 < ((q ^ 4 : ℕ) : ℝ) by
    exact_mod_cast hD0.trans_le (hDq.trans hq4)) hlow'
  have hRloghi := Real.log_le_log hR0 (show (R : ℝ) ≤ ((q ^ 5 : ℕ) : ℝ) by exact_mod_cast hRhi)
  rw [hlogpow] at hRloglo hRloghi
  have hylo : 4 * t ≤ y := by simpa only [Nat.cast_ofNat] using hRloglo
  have hyhi : y ≤ 5 * t := by simpa only [Nat.cast_ofNat] using hRloghi
  have hpR := A004432Det.Primes.lemmaTwoA R (by omega)
  have hwidth : (R : ℝ) ≤ 16 * ((R / 12 : ℕ) : ℝ) := by
    exact_mod_cast (show R ≤ 16 * (R / 12) by omega)
  have herr := determinant_errors_small (show (1000000 : ℝ) ≤ R by exact_mod_cast hRlow)
    hwidth ((inert_le_total D R).trans hpR.2.le)
  have hdet : I - I / (2 * ((R / 12 : ℕ) : ℝ)) - 79 / 18 ≤
      9 / 16 * y + 25 / 96 * t + 25 / 24 * Real.log 2 + 6 * y / R := by
    have hmass : A004432Det.Iinert (4 * D) R = I := by
      change inertMass ((4 * D) / 4) R = inertMass D R
      rw [show (4 * D) / 4 = D by omega]
    have bound := A004432Det.inert_weight_bound (by omega : 8192 ≤ D) hRp hRi hRlo hRhi
    rw [hmass] at bound
    simpa [y, t, q, A004432Det.Sof] using bound
  -- Decompose total R into I + S + (small split primes <= L) + (ramified primes)
  let P := Nat.primesLE R
  let E_ram := P.filter (fun p => ¬ Inert D p ∧ ¬ Split D p)
  let S_small := (P.filter (Split D)).filter (fun p => p ≤ L)
  have htotal_decomp : total R ≤ I + S + (∑ p ∈ E_ram, weight p) + (∑ p ∈ S_small, weight p) := by
    have hcover : (∑ p ∈ P, weight p) ≤ (∑ p ∈ P.filter (Inert D), weight p) +
        (∑ p ∈ P.filter (Split D), weight p) + (∑ p ∈ E_ram, weight p) := by
      simp only [E_ram, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro p _
      have hw : 0 ≤ weight p := div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
      by_cases hi : Inert D p <;> by_cases hs : Split D p <;> simp [hi, hs, hw]
    have hsplit_part : (∑ p ∈ P.filter (Split D), weight p) =
        (∑ p ∈ S_small, weight p) + (∑ p ∈ (P.filter (Split D)).filter (fun p => ¬ p ≤ L), weight p) :=
      (Finset.sum_filter_add_sum_filter_not (P.filter (Split D)) (fun p => p ≤ L) weight).symm
    have hbig_sub : (P.filter (Split D)).filter (fun p => ¬ p ≤ L) ⊆ (Ioc L R).filter (Split D) := by
      intro p hp
      simp only [P, Finset.mem_filter, Nat.mem_primesLE, Finset.mem_Ioc] at hp ⊢
      exact ⟨⟨by omega, hp.1.1.1⟩, hp.1.2⟩
    have hbig_le : (∑ p ∈ (P.filter (Split D)).filter (fun p => ¬ p ≤ L), weight p) ≤ S := by
      change _ ≤ splitInterval D L R
      rw [split_interval_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg hbig_sub fun p _ _ =>
        div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
    have hIeq : (∑ p ∈ P.filter (Inert D), weight p) = I := rfl
    have hteq : (∑ p ∈ P, weight p) = total R := rfl
    rw [hIeq, hteq] at hcover
    linarith
  -- Split S_small into S_lo (4*p^4 < m), S_mid (not 4*p^4 < m, 4*p^2 < m), S_hi (not 4*p^2 < m)
  let S_lo := S_small.filter (fun p => 4 * p ^ 4 < m)
  let S_rest := S_small.filter (fun p => ¬ 4 * p ^ 4 < m)
  let S_mid := S_rest.filter (fun p => 4 * p ^ 2 < m)
  let S_hi := S_rest.filter (fun p => ¬ 4 * p ^ 2 < m)
  have hS_split : (∑ p ∈ S_small, weight p) =
      (∑ p ∈ S_lo, weight p) + (∑ p ∈ S_mid, weight p) + (∑ p ∈ S_hi, weight p) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not S_small (fun p => 4 * p ^ 4 < m) weight).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not S_rest (fun p => 4 * p ^ 2 < m) weight).symm
    linarith
  have hsplit_to_m : ∀ p ∈ S_small, p.Prime ∧ 2 < p ∧ 4 * p ^ 2 < D ∧
      (∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) ∧
      (∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (D : ZMod p) = 0) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hsp := (Finset.mem_filter.mp hp'.1).2
    have hpL : p ≤ L := hp'.2
    obtain ⟨hpr, hp2, r, hr0, hreq⟩ := hsp
    have hpR' : (p : ℝ) ≤ s / 2 :=
      (show (p : ℝ) ≤ (L : ℝ) by exact_mod_cast hpL).trans (Nat.floor_le (by positivity))
    have h4leR : (4 : ℝ) * (p : ℝ) ^ 2 ≤ (D : ℝ) := by
      have hsq : (2 * (p : ℝ)) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      rw [Real.sq_sqrt hDR.le] at hsq
      linarith
    have h4leN : 4 * p ^ 2 ≤ D := by exact_mod_cast h4leR
    have h4ne : 4 * p ^ 2 ≠ D := by
      intro heq
      have hpd : p ∣ D := by rw [← heq]; exact ⟨4 * p, by ring⟩
      have hDz : (D : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff D p).mpr hpd
      rw [hDz, add_zero] at hreq
      have : Fact p.Prime := ⟨hpr⟩
      exact hr0 (eq_zero_of_pow_eq_zero hreq)
    have hresD : ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (D : ZMod p) = 0 := ⟨r, hr0, hreq⟩
    have hresm : ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0 := by
      rcases hD_eq with rfl | rfl
      · exact hresD
      · exact (split_mul_four_iff hpr hp2).mpr hresD
    exact ⟨hpr, hp2, lt_of_le_of_ne h4leN h4ne, hresm, hresD⟩
  have hSlo_card : S_lo.card ≤ 4 := by
    apply hpair4 S_lo
    intro p hp
    obtain ⟨hpS, hp4⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpr, hp2, _, hrm, _⟩ := hsplit_to_m p hpS
    exact ⟨hpr, hp2, hp4, hrm⟩
  have hSmid_card : S_mid.card ≤ 29 := by
    apply hsingle29 S_mid
    intro p hp
    obtain ⟨hpR', hp2m⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpS, _⟩ := Finset.mem_filter.mp hpR'
    obtain ⟨hpr, hp2, _, hrm, _⟩ := hsplit_to_m p hpS
    exact ⟨hpr, hp2, hp2m, hrm⟩
  have hSmid_wt : (∑ p ∈ S_mid, weight p) ≤ 1.044 := by
    have hge138 : ∀ p ∈ S_mid, 138 ≤ p := by
      intro p hp
      have hnot4 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      by_contra! hlt
      have : 4 * p ^ 4 ≤ 4 * 137 ^ 4 := by
        have hp137 : p ≤ 137 := by omega
        exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hp137 4)
      omega
    calc (∑ p ∈ S_mid, weight p) ≤ ∑ _p ∈ S_mid, (0.036 : ℝ) :=
          Finset.sum_le_sum fun p hp => weight_le_036 (hge138 p hp)
      _ = (S_mid.card : ℝ) * 0.036 := by simp
      _ ≤ 29 * 0.036 := mul_le_mul_of_nonneg_right (by exact_mod_cast hSmid_card) (by norm_num)
      _ = 1.044 := by norm_num
  have hShi_wt : (∑ p ∈ S_hi, weight p) ≤ 0.036 := by
    rcases hD_eq with hDm | hD4m
    · have hempty : S_hi = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        obtain ⟨hpR', hnot2⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpS, _⟩ := Finset.mem_filter.mp hpR'
        have hltD := (hsplit_to_m p hpS).2.2.1
        rw [hDm] at hltD
        exact hnot2 hltD
      rw [hempty, Finset.sum_empty]; norm_num
    · have hShi_card : S_hi.card ≤ 60 := by
        apply hsingle60 hD4m S_hi
        intro p hp
        obtain ⟨hpR', _⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpS, _⟩ := Finset.mem_filter.mp hpR'
        obtain ⟨hpr, hp2, hltD, _, hrD⟩ := hsplit_to_m p hpS
        rw [hD4m] at hltD hrD
        exact ⟨hpr, hp2, hltD, hrD⟩
      have hge18k : ∀ p ∈ S_hi, 18000 ≤ p := by
        intro p hp
        have hnot2 := (Finset.mem_filter.mp hp).2
        by_contra! hlt
        have : 4 * p ^ 2 ≤ 4 * 17999 ^ 2 := by
          have : p ≤ 17999 := by omega
          exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left this 2)
        omega
      calc (∑ p ∈ S_hi, weight p) ≤ ∑ _p ∈ S_hi, (0.0006 : ℝ) :=
            Finset.sum_le_sum fun p hp => weight_le_0006 (hge18k p hp)
        _ = (S_hi.card : ℝ) * 0.0006 := by simp
        _ ≤ 60 * 0.0006 := mul_le_mul_of_nonneg_right (by exact_mod_cast hShi_card) (by norm_num)
        _ = 0.036 := by norm_num
  -- Concave chord bound on [4t, 5t] with log(s/2) >= 0.43 * t
  have hlogs_eq : Real.log (s / 2) = t / 2 - 2 * Real.log 2 := by
    dsimp [t, q, s]
    have hmul : ((4 * D : ℕ) : ℝ) = (4 : ℝ) * (D : ℝ) := by push_cast; ring
    rw [hmul, Real.log_mul (by norm_num) hDR.ne', Real.log_div hs0.ne' (by norm_num),
        Real.log_sqrt hDR.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  have hlogs_lo : 0.43 * t ≤ Real.log (s / 2) := by linarith only [hlogs_eq, hlog2, ht]
  have hlogs_hi : Real.log (s / 2) ≤ t / 2 := by linarith only [hlogs_eq, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hchord : y ^ 2 ≤ (9 * y - 20 * t) * t := by nlinarith only [hylo, hyhi]
  have hnum_ub : Real.log (s / 2) + (y ^ 2 - Real.log (s / 2) ^ 2) / 2 ≤
      t / 2 + ((9 * y - 20 * t) * t - (0.43 * t) ^ 2) / 2 := by
    have hsq_lo : (0.43 * t) ^ 2 ≤ Real.log (s / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlogs_lo 2
    linarith only [hlogs_hi, hchord, hsq_lo]
  have hsplit_of_C : ∀ {C : ℝ}, 0 < C → (h : ℝ) * C * t ≤ s →
      S ≤ (3.1416 / C) * (1 / 2 + (9 * y - 20.1849 * t) / 2) := by
    intro C hC hCs
    have hSc := habel_of_C hC hCs (le_refl _) (show s / 2 ≤ (R : ℝ) by linarith)
    rw [Nat.floor_natCast] at hSc
    have hnonneg : 0 ≤ Real.log (s / 2) + (y ^ 2 - Real.log (s / 2) ^ 2) / 2 := by
      have : Real.log (s / 2) ^ 2 ≤ y ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      linarith
    have hcoeff : Real.pi / (C * t) ≤ 3.1416 / (C * t) :=
      div_le_div_of_nonneg_right hpi.le (by positivity)
    have h1 : S ≤ 3.1416 / (C * t) * (t / 2 + ((9 * y - 20 * t) * t - (0.43 * t) ^ 2) / 2) := by
      calc S ≤ Real.pi / (C * t) * (Real.log (s / 2) + (y ^ 2 - Real.log (s / 2) ^ 2) / 2) := hSc
        _ ≤ 3.1416 / (C * t) * (Real.log (s / 2) + (y ^ 2 - Real.log (s / 2) ^ 2) / 2) :=
            mul_le_mul_of_nonneg_right hcoeff hnonneg
        _ ≤ 3.1416 / (C * t) * (t / 2 + ((9 * y - 20 * t) * t - (0.43 * t) ^ 2) / 2) :=
            mul_le_mul_of_nonneg_left hnum_ub (by positivity)
    have hsimp : 3.1416 / (C * t) * (t / 2 + ((9 * y - 20 * t) * t - (0.43 * t) ^ 2) / 2) =
        (3.1416 / C) * (1 / 2 + (9 * y - 20.1849 * t) / 2) := by field_simp; ring
    linarith
  have hpR1 : y - 7 / 3 < total R := hpR.1
  have hI_ub : I ≤ 9 / 16 * y + 25 / 96 * t + 25 / 24 * Real.log 2 + 79 / 18 + 1 / 20 := by
    have herr' : I / (2 * ((R / 12 : ℕ) : ℝ)) + 6 * y / R ≤ 1 / 20 := herr
    linarith only [hdet, herr']
  by_cases hDsmall : D < 100280245065
  · have hEsub : E_ram ⊆ insert 2 ((Nat.primeFactors D).filter (· ≠ 2)) := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hprime : p.Prime := (Nat.mem_primesLE.mp hp'.1).2
      by_cases h2 : p = 2
      · exact Finset.mem_insert.mpr (Or.inl h2)
      · apply Finset.mem_insert_of_mem
        refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime, ?_, hD0.ne'⟩, h2⟩
        by_contra hnd
        have hp2 : 2 < p := by have := hprime.two_le; omega
        have hne0 : (-(D : ZMod p)) ≠ 0 := by
          intro hz
          exact hnd ((ZMod.natCast_eq_zero_iff D p).mp (neg_eq_zero.mp hz))
        by_cases hsq : IsSquare (-(D : ZMod p))
        · obtain ⟨r, hr⟩ := hsq
          have hr0 : r ≠ 0 := by intro h0; rw [h0, mul_zero] at hr; exact hne0 hr
          apply hp'.2.2
          exact ⟨hprime, hp2, r, hr0, by rw [sq, ← hr, neg_add_cancel]⟩
        · apply hp'.2.1
          intro r hr
          apply hsq
          exact ⟨r, by rw [← sq]; simpa using hr.symm⟩
    have hr9 := odd_primeFactors_le_nine hD0 hDsmall
    have hEcard : E_ram.card ≤ 10 := by
      calc E_ram.card ≤ (insert 2 ((Nat.primeFactors D).filter (· ≠ 2))).card := Finset.card_le_card hEsub
        _ ≤ ((Nat.primeFactors D).filter (· ≠ 2)).card + 1 := Finset.card_insert_le _ _
        _ ≤ 10 := by omega
    have hdisj : Disjoint E_ram S_lo := by
      rw [Finset.disjoint_left]
      intro p hpE hpS
      have hns := (Finset.mem_filter.mp hpE).2.2
      have hsp := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hpS).1).1).2
      exact hns hsp
    have hUcard : (E_ram ∪ S_lo).card ≤ 14 := by
      rw [Finset.card_union_of_disjoint hdisj]; omega
    have hUpr : ∀ p ∈ E_ram ∪ S_lo, p.Prime := by
      intro p hp
      rcases Finset.mem_union.mp hp with h1 | h2
      · exact (Nat.mem_primesLE.mp (Finset.mem_filter.mp h1).1).2
      · exact (hsplit_to_m p (Finset.mem_filter.mp h2).1).1
    have hUwt : (∑ p ∈ E_ram, weight p) + (∑ p ∈ S_lo, weight p) ≤ 2.74 := by
      rw [← Finset.sum_union hdisj]
      exact sum_weight_card_le_14 hUpr hUcard
    have hS28 := hsplit_of_C (C := 28) (by norm_num) hC28
    have hrem_ub : (∑ p ∈ E_ram, weight p) + (∑ p ∈ S_small, weight p) ≤ 2.74 + 1.044 + 0.036 := by
      linarith only [hS_split, hUwt, hSmid_wt, hShi_wt]
    linarith only [hpR1, htotal_decomp, hI_ub, hrem_ub, hS28, hyhi, ht, hlog2]
  · have hDbig : 100280245065 ≤ D := by omega
    have hlogD1_ge : ((2666 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) ≤ Real.log ((4 * 100280245065 : ℕ) : ℝ) :=
      log_ge_of_nat (4 * 100280245065) 39 2666 100 (by norm_num) (by decide) (by norm_num)
    have hlogD1_le : Real.log ((4 * 100280245065 : ℕ) : ℝ) ≤ ((2677 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) :=
      log_le_of_nat (4 * 100280245065) 39 2677 100 (by norm_num) (by decide) (by norm_num)
    have hsqD1 : (316670 : ℝ) ≤ Real.sqrt ((100280245065 : ℕ) : ℝ) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hC64 : (h : ℝ) * 64 * t ≤ s := by
      have h120 : (h : ℝ) ≤ 120 := by exact_mod_cast hh_le
      have hbase : (h : ℝ) * 64 * Real.log ((4 * 100280245065 : ℕ) : ℝ) ≤ Real.sqrt ((100280245065 : ℕ) : ℝ) := by
        have h1 : (h : ℝ) * 64 * Real.log ((4 * 100280245065 : ℕ) : ℝ) ≤ (120 * 64) * (((2677 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) :=
          mul_le_mul (by linarith only [h120]) hlogD1_le
            ((by norm_num : (0 : ℝ) ≤ ((2666 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)).trans hlogD1_ge) (by norm_num)
        exact h1.trans ((by norm_num : ((120 * 64) * (((2677 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) : ℝ) ≤ 316670).trans hsqD1)
      exact density_of_base (D0 := 100280245065) (by norm_num) hDbig (by positivity)
        ((by norm_num : (2 : ℝ) ≤ ((2666 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)).trans hlogD1_ge) hbase
    have ht_big : (2666 / 100 : ℝ) ≤ t := by
      have hle : ((4 * 100280245065 : ℕ) : ℝ) ≤ ((4 * D : ℕ) : ℝ) := by
        exact_mod_cast (show 4 * 100280245065 ≤ 4 * D by omega)
      have h1 := hlogD1_ge.trans (Real.log_le_log (by positivity) hle)
      exact (by norm_num : (2666 / 100 : ℝ) ≤ ((2666 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)).trans h1
    have hS64 := hsplit_of_C (C := 64) (by norm_num) hC64
    have hW := exceptional_weight hD0 R
    change (∑ p ∈ E_ram, weight p) ≤ Real.log (D : ℝ) / 4 + 1 at hW
    have hlogD : Real.log (D : ℝ) ≤ t := Real.log_le_log hDR hDqR
    have hSlo_wt : (∑ p ∈ S_lo, weight p) ≤ 1.52 := by
      calc (∑ p ∈ S_lo, weight p) ≤ ∑ _p ∈ S_lo, (0.38 : ℝ) :=
            Finset.sum_le_sum fun p hp => weight_le_38 (hsplit_to_m p (Finset.mem_filter.mp hp).1).1
        _ = (S_lo.card : ℝ) * 0.38 := by simp
        _ ≤ 4 * 0.38 := mul_le_mul_of_nonneg_right (by exact_mod_cast hSlo_card) (by norm_num)
        _ = 1.52 := by norm_num
    have hW_ub : (∑ p ∈ E_ram, weight p) ≤ t / 4 + 1 := by linarith only [hW, hlogD]
    have hSm_ub : (∑ p ∈ S_small, weight p) ≤ 1.52 + 1.044 + 0.036 := by
      linarith only [hS_split, hSlo_wt, hSmid_wt, hShi_wt]
    have htot_ub : y - 7 / 3 < I + S + (t / 4 + 1) + (1.52 + 1.044 + 0.036) := by
      linarith only [hpR1, htotal_decomp, hW_ub, hSm_ub]
    linarith only [htot_ub, hI_ub, hS64, hylo, ht_big, hlog2]

/-- Eliminates all `m > 1,431,306,240` with `h(-m) ≤ 60`. -/
theorem contra_large_mod8_3 {m h : ℕ} (hm : 1431306240 < m) (hh_pos : 0 < h) (hh_le : h ≤ 60)
    (hcard : ∀ X : ℕ, Real.sqrt (m : ℝ) / 4 ≤ (X : ℝ) → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ X ∧
        ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) →
      (P.card : ℝ) ≤ Real.pi * (h : ℝ) * ((X : ℝ) / Real.sqrt (m : ℝ)))
    (hpair4 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p ∧ 4 * p ^ 4 < m ∧
      ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) → P.card ≤ 4)
    (hsingle29 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p ∧ 4 * p ^ 2 < m ∧
      ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) → P.card ≤ 29) :
    False := by
  have hlog0_ge : ((2243 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) ≤ Real.log ((4 * 1431306240 : ℕ) : ℝ) :=
    log_ge_of_nat (4 * 1431306240) 32 2243 100 (by norm_num) (by decide) (by norm_num)
  have hlog0_le : Real.log ((4 * 1431306240 : ℕ) : ℝ) ≤ ((22514 : ℕ) : ℝ) / ((1000 : ℕ) : ℝ) :=
    log_le_of_nat (4 * 1431306240) 32 22514 1000 (by norm_num) (by decide) (by norm_num)
  have hsq0 : (37832 : ℝ) ≤ Real.sqrt ((1431306240 : ℕ) : ℝ) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hC28 : (h : ℝ) * 28 * Real.log ((4 * m : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) := by
    have hhR : (h : ℝ) ≤ 60 := by exact_mod_cast hh_le
    have hbase : (h : ℝ) * 28 * Real.log ((4 * 1431306240 : ℕ) : ℝ) ≤ Real.sqrt ((1431306240 : ℕ) : ℝ) := by
      have h1 : (h : ℝ) * 28 * Real.log ((4 * 1431306240 : ℕ) : ℝ) ≤ (60 * 28) * (((22514 : ℕ) : ℝ) / ((1000 : ℕ) : ℝ)) :=
        mul_le_mul (by linarith only [hhR]) hlog0_le
          ((by norm_num : (0 : ℝ) ≤ ((2243 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)).trans hlog0_ge) (by norm_num)
      exact h1.trans ((by norm_num : ((60 * 28) * (((22514 : ℕ) : ℝ) / ((1000 : ℕ) : ℝ)) : ℝ) ≤ 37832).trans hsq0)
    exact density_of_base (D0 := 1431306240) (by norm_num) (by omega) (by positivity)
      ((by norm_num : (2 : ℝ) ≤ ((2243 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)).trans hlog0_ge) hbase
  have hlog_lo : 22.43 ≤ Real.log ((4 * m : ℕ) : ℝ) := by
    have hle : ((4 * 1431306240 : ℕ) : ℝ) ≤ ((4 * m : ℕ) : ℝ) := by
      exact_mod_cast (show 4 * 1431306240 ≤ 4 * m by omega)
    have h1 := hlog0_ge.trans (Real.log_le_log (by positivity) hle)
    exact (by norm_num : (22.43 : ℝ) ≤ ((2243 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)).trans h1
  exact contra_core (by omega) (Or.inl rfl) hh_pos (by omega) hC28 hlog_lo hcard hpair4 hsingle29
    (fun h4 => by omega)

/-- Eliminates all `m > 1,635,778,560` with `h(-4m) ≤ 120`. -/
theorem contra_large_mod4 {m h : ℕ} (hm : 1635778560 < m) (hh_pos : 0 < h) (hh_le : h ≤ 120)
    (hcard : ∀ X : ℕ, Real.sqrt ((4 * m : ℕ) : ℝ) / 4 ≤ (X : ℝ) → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ X ∧
        ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + ((4 * m : ℕ) : ZMod p) = 0) →
      (P.card : ℝ) ≤ Real.pi * (h : ℝ) * ((X : ℝ) / Real.sqrt ((4 * m : ℕ) : ℝ)))
    (hpair4 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p ∧ 4 * p ^ 4 < m ∧
      ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) → P.card ≤ 4)
    (hsingle29 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p ∧ 4 * p ^ 2 < m ∧
      ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) → P.card ≤ 29)
    (hsingle60 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p ∧ 4 * p ^ 2 < 4 * m ∧
      ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + ((4 * m : ℕ) : ZMod p) = 0) → P.card ≤ 60) :
    False := by
  have hlog0_ge : ((2394 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) ≤ Real.log ((4 * 6543114240 : ℕ) : ℝ) :=
    log_ge_of_nat (4 * 6543114240) 35 2394 100 (by norm_num) (by decide) (by norm_num)
  have hlog0_le : Real.log ((4 * 6543114240 : ℕ) : ℝ) ≤ ((24022 : ℕ) : ℝ) / ((1000 : ℕ) : ℝ) :=
    log_le_of_nat (4 * 6543114240) 35 24022 1000 (by norm_num) (by decide) (by norm_num)
  have hsq0 : (80889 : ℝ) ≤ Real.sqrt ((6543114240 : ℕ) : ℝ) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hC28 : (h : ℝ) * 28 * Real.log ((4 * (4 * m) : ℕ) : ℝ) ≤ Real.sqrt ((4 * m : ℕ) : ℝ) := by
    have hhR : (h : ℝ) ≤ 120 := by exact_mod_cast hh_le
    have hbase : (h : ℝ) * 28 * Real.log ((4 * 6543114240 : ℕ) : ℝ) ≤ Real.sqrt ((6543114240 : ℕ) : ℝ) := by
      have h1 : (h : ℝ) * 28 * Real.log ((4 * 6543114240 : ℕ) : ℝ) ≤ (120 * 28) * (((24022 : ℕ) : ℝ) / ((1000 : ℕ) : ℝ)) :=
        mul_le_mul (by linarith only [hhR]) hlog0_le
          ((by norm_num : (0 : ℝ) ≤ ((2394 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)).trans hlog0_ge) (by norm_num)
      exact h1.trans ((by norm_num : ((120 * 28) * (((24022 : ℕ) : ℝ) / ((1000 : ℕ) : ℝ)) : ℝ) ≤ 80889).trans hsq0)
    exact density_of_base (D0 := 6543114240) (by norm_num) (by omega) (by positivity)
      ((by norm_num : (2 : ℝ) ≤ ((2394 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)).trans hlog0_ge) hbase
  have hlog_lo : 22.43 ≤ Real.log ((4 * (4 * m) : ℕ) : ℝ) := by
    have hle : ((4 * 6543114240 : ℕ) : ℝ) ≤ ((4 * (4 * m) : ℕ) : ℝ) := by
      exact_mod_cast (show 4 * 6543114240 ≤ 4 * (4 * m) by omega)
    have h1 := hlog0_ge.trans (Real.log_le_log (by positivity) hle)
    exact (by norm_num : (22.43 : ℝ) ≤ ((2394 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)).trans h1
  exact contra_core (by omega) (Or.inr rfl) hh_pos hh_le hC28 hlog_lo hcard hpair4 hsingle29
    (fun _ => hsingle60)

end A095811DetBridge

namespace CensusTheory
open Finset
open scoped Classical

def forms (D : ℕ) : Set (ℕ × ℤ × ℕ) :=
    {q | 0 < q.1 ∧ q.1 ≤ q.2.2 ∧ q.2.1.natAbs ≤ q.1 ∧
      ((q.2.1.natAbs = q.1 ∨ q.1 = q.2.2) → 0 ≤ q.2.1) ∧
      (4 : ℤ) * (q.1 : ℤ) * (q.2.2 : ℤ) - q.2.1 ^ 2 = (D : ℤ) ∧
      Nat.gcd q.1 (Nat.gcd q.2.1.natAbs q.2.2) = 1}

theorem forms_finite (D : ℕ) : (forms D).Finite := by
  apply ((Set.finite_Icc 0 D).prod ((Set.finite_Icc (-(D:ℤ)) D).prod (Set.finite_Icc 0 D))).subset
  rintro ⟨a,b,c⟩ ⟨ha,hac,hb,_,hD,_⟩
  change 4*(a:ℤ)*c-b^2=(D:ℤ) at hD
  change 0 < a at ha
  change b.natAbs ≤ a at hb
  change a ≤ c at hac
  have hc : (c:ℤ) ≤ D := by
    have h1 : b^2 ≤ (a:ℤ)^2 := sq_le_sq' (by omega) (by omega)
    nlinarith only [h1,hD,mul_le_mul_of_nonneg_left (show (a:ℤ) ≤ c by omega) (show (0:ℤ) ≤ a by omega),
      mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ a by omega) (show (0:ℤ) ≤ c by omega)]
  simp only [Set.mem_prod, Set.mem_Icc]
  omega

private theorem residue_four (x : ℤ) :
    x^2 % 4 = 0 ∧ x%2=0 ∨ x^2 % 4 = 1 ∧ x%2=1 := by
  have hh : x%2 = 0 ∨ x%2 = 1 := by omega
  rcases hh with h|h
  · have he : x^2 = 4*(x/2)^2 := by
      conv_lhs => rw [show x=2*(x/2) by omega]
      ring
    omega
  · have he : x^2 = 4*((x/2)^2+x/2)+1 := by
      conv_lhs => rw [show x=2*(x/2)+1 by omega]
      ring
    omega

private theorem h_center {a : ℤ} (ha : 0 < a) (b : ℤ) :
    ∃ r : ℤ, -a < b - 2*a*r ∧ b - 2*a*r ≤ a := by
  use (b+a-1)/(2*a)
  have he := Int.emod_add_mul_ediv (b+a-1) (2*a)
  have h₀ := Int.emod_nonneg (b+a-1) (show 2*a≠0 by omega)
  have h₁ := Int.emod_lt_of_pos (b+a-1) (show 0<2*a by omega)
  constructor <;> omega

private def Pr (a b c : ℤ) : Prop :=
  ∀ d : ℤ, d ∣ a → d ∣ b → d ∣ c → d ∣ 1

private theorem pr_gcd {a b c : ℤ} (h : Pr a b c) :
    Int.gcd a (Int.gcd b c) = 1 := by
  have ha := Int.gcd_dvd_left a (Int.gcd b c)
  have hd := Int.gcd_dvd_right a (Int.gcd b c)
  have he := h _ ha (hd.trans (Int.gcd_dvd_left b c)) (hd.trans (Int.gcd_dvd_right b c))
  exact Nat.dvd_one.mp (by exact_mod_cast he)

private theorem shift_pr {a b c : ℤ} (h : Pr a b c) (r : ℤ) :
    Pr a (b-2*a*r) (c-b*r+a*r^2) := by
  intro d ha hb hc
  have hb' : d ∣ b := by
    have := dvd_add hb (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha 2) r)
    rwa [sub_add_cancel] at this
  have hc' : d ∣ c := by
    have := dvd_add (dvd_sub hc (dvd_mul_of_dvd_left ha (r^2))) (dvd_mul_of_dvd_left hb' r)
    rwa [add_sub_cancel_right,sub_add_cancel] at this
  exact h d ha hb' hc'

private theorem coprime_prime {p : ℕ} (hp : p.Prime) {t : ℤ} (ht : ¬ (p:ℤ) ∣ t) :
    IsCoprime t (p:ℤ) := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  have hd := Int.gcd_dvd_right t (p:ℤ)
  rcases (Nat.dvd_prime hp).mp (by exact_mod_cast hd : Int.gcd t (p:ℤ) ∣ p) with h|h
  · exact h
  · exact False.elim (ht (h ▸ Int.gcd_dvd_left t (p:ℤ)))

private theorem split_aux {n : ℕ} (h4 : n%4=0 ∨ n%4=3)
    {a t : ℤ} (ha : 0 < a) (ho : IsCoprime 2 a)
    (ht : IsCoprime t a) (hd : a ∣ t^2+(n:ℤ)) :
    ∃ b c : ℤ, b^2-4*a*c= -(n:ℤ) ∧ IsCoprime b a ∧ (a ∣ b-t) ∧ -a < b ∧ b ≤ a := by
  have hodd : a%2=1 := by
    obtain ⟨u,v,huv⟩ := ho
    by_contra he
    have hh : (2:ℤ) ∣ a := by omega
    have hi := dvd_add (dvd_mul_of_dvd_right (dvd_refl (2:ℤ)) u) (dvd_mul_of_dvd_right hh v)
    rw [huv] at hi
    omega
  let z : ℤ := n%4
  let w := t+a*(t+z)
  have hw : w%2=z%2 := by
    dsimp only [w]
    rw [Int.add_emod,Int.mul_emod,hodd,one_mul,Int.add_emod t z]
    omega
  obtain ⟨r,hr⟩ := h_center ha w
  let b := w-2*a*r
  have hb : b%2=z%2 := by unfold b; rw [mul_assoc]; omega
  have hdiv4 : (4:ℤ) ∣ b^2+(n:ℤ) := by
    have := residue_four b
    dsimp only [z] at hb
    omega
  let j := t+z-2*r
  have he : b=t+a*j := by dsimp only [b,w,j]; ring
  have hdiva : a ∣ b^2+(n:ℤ) := by
    rw [show b^2+(n:ℤ)=t^2+n+a*(2*t*j+a*j^2) by rw [he]; ring]
    exact dvd_add hd (dvd_mul_right _ _)
  have hc : IsCoprime (4:ℤ) a := by
    rw [show (4:ℤ)=2^2 by decide]
    exact ho.pow_left
  obtain ⟨c,hc⟩ := hc.mul_dvd hdiv4 hdiva
  refine ⟨b,c,by linarith only [hc],?_,⟨j,by rw [he]; ring⟩,hr⟩
  obtain ⟨u,v,huv⟩ := ht
  exact ⟨u,v-u*j,by rw [he]; linear_combination huv⟩

private theorem pr_cop {a b : ℤ} (h : IsCoprime b a) (c : ℤ) : Pr a b c := by
  intro d ha hb _
  obtain ⟨u,v,h⟩ := h
  rw [← h]
  exact dvd_add (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_right ha _)


-- The two congruences retain the chosen square root under every unimodular move.
private def Mark (p a b c x y t : ℤ) : Prop :=
  a*x^2+b*x*y+c*y^2=p ∧ IsCoprime x y ∧
  p ∣ 2*a*x+(b+t)*y ∧ p ∣ (b-t)*x+2*c*y

private theorem shear {p a b c x y t : ℤ} (h : Mark p a b c x y t) (r : ℤ) :
    Mark p a (b-2*a*r) (c-b*r+a*r^2) (x+r*y) y t := by
  obtain ⟨hv,⟨u,v,huv⟩,⟨j,hj⟩,⟨k,hk⟩⟩ := h
  refine ⟨?_,⟨u,v-u*r,?_⟩,⟨j,?_⟩,⟨k-r*j,?_⟩⟩
  · linear_combination hv
  · linear_combination huv
  · linear_combination hj
  · linear_combination hk-r*hj

private theorem turn {p a b c x y t : ℤ} (h : Mark p a b c x y t) :
    Mark p c (-b) a (-y) x t := by
  obtain ⟨hv,⟨u,v,huv⟩,⟨j,hj⟩,⟨k,hk⟩⟩ := h
  refine ⟨?_,⟨-v,u,?_⟩,⟨-k,?_⟩,⟨j,?_⟩⟩
  · linear_combination hv
  · linear_combination huv
  · linear_combination -hk
  · linear_combination hj

private def Candidate (n p a : ℕ) (t : ℤ) : Prop :=
  0 < (a:ℤ) ∧ ∃ b c x y : ℤ, b^2-4*(a:ℤ)*c = -(n:ℤ) ∧
    Pr a b c ∧ Mark p a b c x y t

private def Rep (f : ℕ × ℤ × ℕ) (p : ℕ) (t : ℤ) : Prop :=
  ∃ x y : ℤ, Mark p f.1 f.2.1 f.2.2 x y t

private theorem reduce {n p : ℕ} {t : ℤ} (hn : 0 < n) (hex : ∃ a : ℕ, Candidate n p a t) :
    ∃ f ∈ forms n, Rep f p t := by
  classical
  let m := Nat.find hex
  obtain ⟨ha,b,c,x,y,hD,hP,hval⟩ : Candidate n p m t := Nat.find_spec hex
  let a := (m:ℤ)
  let r := (b+a-1)/(2*a)
  let B := b-2*a*r
  have hr : -a < B ∧ B ≤ a := by
    have he := Int.emod_add_mul_ediv (b+a-1) (2*a)
    have h₀ := Int.emod_nonneg (b+a-1) (show 2*a≠0 by dsimp [a]; omega)
    have h₁ := Int.emod_lt_of_pos (b+a-1) (show 0<2*a by dsimp [a]; omega)
    dsimp only [B,r]
    omega
  let C := c-b*r+a*r^2
  let X := x+r*y
  have hd : B^2-4*a*C = -(n:ℤ) := by
    dsimp only [B,C,a]
    linear_combination hD
  have hpr : Pr a B C := shift_pr hP r
  have hv : Mark p a B C X y t := shear hval r
  have hc : 0 < C := by
    by_contra! h
    have hh : 0 < (n:ℤ) := by exact_mod_cast hn
    nlinarith only [hh,hd,sq_nonneg B,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a from ha.le) h]
  have hmin : a ≤ C := by
    have hcand : Candidate n p C.toNat t := by
      unfold Candidate
      rw [Int.toNat_of_nonneg hc.le]
      refine ⟨hc,-B,a,-y,X,?_,fun d h₁ h₂ h₃ => hpr d h₃ (dvd_neg.mp h₂) h₁,turn hv⟩
      linear_combination hd
    have h := Nat.find_min' hex hcand
    change m ≤ C.toNat at h
    unfold a
    omega
  have done (b' x' y' : ℤ) (hb : b'.natAbs ≤ m) (hs : b'.natAbs=m ∨ a=C → 0 ≤ b')
      (hd' : b'^2-4*a*C= -(n:ℤ)) (hp' : Pr a b' C) (hv' : Mark p a b' C x' y' t) :
      ∃ f ∈ forms n, Rep f p t := by
    refine ⟨(m,b',C.toNat),?_,x',y',?_⟩
    · simp only [forms,Set.mem_ofPred_eq]
      have hgc : Nat.gcd (m:ℤ).natAbs (Nat.gcd b'.natAbs C.natAbs) = 1 := by
        simpa [a,Int.gcd] using pr_gcd hp'
      rw [Int.natAbs_natCast,show C.natAbs=C.toNat by omega] at hgc
      dsimp [a] at hs hmin hd'
      refine ⟨by omega,by omega,hb,fun h => hs (by omega),?_,hgc⟩
      rw [Int.toNat_of_nonneg hc.le]
      linarith only [hd']
    · change Mark p m b' (C.toNat:ℤ) x' y' t
      rwa [Int.toNat_of_nonneg hc.le]
  by_cases h : a=C ∧ B<0
  · have hh := turn hv
    rw [← h.1] at hh
    have hp : Pr a (-B) C := fun d h₁ h₂ h₃ => hpr d h₁ (dvd_neg.mp h₂) h₃
    refine done (-B) (-y) X (by dsimp [a] at hr; omega) (by intro; omega)
      (by rwa [neg_sq]) hp ?_
    rwa [← h.1]
  · exact done B X y (by dsimp [a] at hr; omega) (by dsimp [a] at h hr ⊢; omega) hd hpr hv

private theorem marked_form {n p : ℕ} (hn : 0 < n) (h4 : n%4=0 ∨ n%4=3)
    {t : ℤ} (hp : 0 < (p:ℤ)) (ho : IsCoprime 2 (p:ℤ)) (ht : IsCoprime t (p:ℤ))
    (hd : (p:ℤ) ∣ t^2+n) :
    ∃ f ∈ forms n, Rep f p t := by
  obtain ⟨b,c,hD,hcop,hb,_⟩ := split_aux h4 hp ho ht hd
  refine reduce hn ⟨p,hp,b,c,1,0,hD,pr_cop hcop c,by simp [Mark,hb];exact ⟨1,0,by norm_num⟩⟩

private theorem same_mark {a b c p q x y u v t w : ℤ}
    (h : Mark p a b c x y t) (g : Mark q a b c u v w)
    (hz : x*v-y*u=0) : p=q ∧ p ∣ t-w := by
  obtain ⟨he,⟨j,k,hjk⟩,hl,hr⟩ := h
  obtain ⟨ge,⟨l,m,hlm⟩,gl,gr⟩ := g
  let d := j*u+k*v
  have hd : u=d*x := by
    dsimp [d]
    linear_combination -u*hjk-k*hz
  have hv : v=d*y := by
    dsimp [d]
    linear_combination -v*hjk+j*hz
  have hd1 : d ∣ 1 := ⟨l*x+m*y,by linear_combination -hlm+l*hd+m*hv⟩
  have hd2 : d^2=1 := by
    have ha : d.natAbs ∣ 1 := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hd1
    have := Nat.dvd_one.mp ha
    rcases (show d=1 ∨ d= -1 by omega) with h|h <;> rw [h] <;> norm_num
  have hpq : p=q := by
    rw [hd,hv] at ge
    linear_combination ge-d^2*he-p*hd2
  rw [← hpq] at gl gr ⊢
  have hu : p ∣ (t-w)*u := by
    have H := dvd_sub gr (dvd_mul_of_dvd_right hr d)
    rw [show (b-w)*u+2*c*v-d*((b-t)*x+2*c*y) = (t-w)*u by rw [hd,hv];ring] at H
    exact H
  have hw : p ∣ (t-w)*v := by
    have H := dvd_sub (dvd_mul_of_dvd_right hl d) gl
    rw [show d*(2*a*x+(b+t)*y)-(2*a*u+(b+w)*v) = (t-w)*v by rw [hd,hv];ring] at H
    exact H
  refine ⟨rfl,?_⟩
  rw [show t-w=l*((t-w)*u)+m*((t-w)*v) by linear_combination -(t-w)*hlm]
  exact dvd_add (dvd_mul_of_dvd_right hu l) (dvd_mul_of_dvd_right hw m)

private theorem interval_packing {ι : Type*} [Fintype ι] {B : ℝ} (f : ι → ℝ)
    (hn : ∀ i, 0 ≤ f i) (hb : ∀ i, f i ≤ B)
    (hgap : ∀ i j, i ≠ j → 1 ≤ |f i-f j|) :
    Fintype.card ι ≤ ⌊B⌋₊+1 := by
  let index (i : ι) : Fin (⌊B⌋₊+1) :=
    ⟨⌊f i⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (hb i))⟩
  have hinj : Function.Injective index := by
    intro i j hij
    by_contra hne
    have he : ⌊f i⌋₊=⌊f j⌋₊ := congrArg Fin.val hij
    have hi := Nat.floor_le (hn i)
    have hj := Nat.floor_le (hn j)
    have hti := Nat.lt_floor_add_one (f i)
    have htj := Nat.lt_floor_add_one (f j)
    rw [he] at hi hti
    have hlt : |f i-f j| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    exact (not_lt_of_ge (hgap i j hne)) hlt
  simpa using Fintype.card_le_of_injective index hinj

private theorem polar_any {u v : ℝ} (hu : 0 < u)  :
    ∃ r t : ℝ, 0 < r ∧ -(Real.pi/2) < t ∧ t < Real.pi/2 ∧
      r^2=u^2+v^2 ∧ r * Real.cos t = u ∧ r * Real.sin t = v := by
  let w := 1+(v/u)^2
  have hw : 0 < w := by unfold w; positivity
  have hs : 0 < Real.sqrt w := by positivity
  refine ⟨u*Real.sqrt w, Real.arctan (v/u), by positivity,
    Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _, ?_, ?_, ?_⟩
  · rw [mul_pow,Real.sq_sqrt hw.le]
    dsimp only [w]
    field_simp
  · rw [Real.cos_arctan]
    change u * Real.sqrt w * (1 / Real.sqrt w) = _
    field_simp
  · rw [Real.sin_arctan]
    change u * Real.sqrt w * (v / u / Real.sqrt w) = _
    field_simp


-- Wrap the extreme angles around the projective circle for the last gap.

private theorem polar_signed {u v : ℝ} (h : 0 < u^2+v^2) :
    ∃ r t : ℝ, -(Real.pi/2) < t ∧ t ≤ Real.pi/2 ∧
      r^2=u^2+v^2 ∧ r * Real.cos t = u ∧ r * Real.sin t = v := by
  rcases lt_trichotomy 0 u with h|h|h
  · obtain ⟨r,t,_,ht,ht',he,hc,hs⟩ := polar_any (v:=v) h
    exact ⟨r,t,ht,ht'.le,he,hc,hs⟩
  · subst u
    exact ⟨v,Real.pi/2, by linarith [Real.pi_pos], le_rfl,by simp,by simp,by simp⟩
  · obtain ⟨r,t,_,ht,ht',he,hc,hs⟩ := polar_any (v:=-v) (neg_pos.mpr h)
    exact ⟨-r,t,ht,ht'.le,by simpa using he,by simp [hc],by simp [hs]⟩

private theorem circle {ι : Type*} (P : Finset ι) (u v : ι → ℝ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hB1 : 1 ≤ Real.pi*B)
    (hn : ∀ i ∈ P, 0 < u i^2 + v i^2 ∧ u i^2 + v i^2 ≤ A*B)
    (hd : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → A ≤ |u i*v j-v i*u j|) :
    (P.card : ℝ) ≤ Real.pi*B := by
  classical
  rcases P.eq_empty_or_nonempty with h|⟨k,hk⟩
  · rw [h,Finset.card_empty,Nat.cast_zero]; positivity
  choose r t ht ht' he hcos hsin using
    fun i : P => polar_signed (v:=v i) (hn i i.property).1
  have hr2 (i : P) : (r i)^2 ≤ A*B := (he i).trans_le (hn i i.property).2
  have gap (i j : P) (hij : i ≠ j) : 1 ≤ B*|Real.sin (t j-t i)| := by
    have hdet := hd i i.property j j.property (fun e => hij (Subtype.ext e))
    rw [← hcos i,← hsin j,← hsin i,← hcos j,
      show r i*Real.cos (t i)*(r j*Real.sin (t j))-r i*Real.sin (t i)*(r j*Real.cos (t j)) =
        r i*r j*Real.sin (t j-t i) by rw [Real.sin_sub]; ring,
      abs_mul] at hdet
    have hb : |r i*r j| ≤ A*B := by
      rw [abs_le]
      constructor <;> nlinarith only [hr2 i,hr2 j,sq_nonneg (r i-r j),sq_nonneg (r i+r j)]
    apply le_of_mul_le_mul_left _ hA
    rw [mul_one,← mul_assoc]
    exact hdet.trans (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
  have hi : (univ : Finset P).Nonempty := ⟨⟨k,hk⟩,mem_univ _⟩
  obtain ⟨l,_,hl⟩ := Finset.exists_min_image univ t hi
  let f (i : P) := B*(t i-t l)
  have h0 (i : P) : 0 ≤ f i := mul_nonneg hB.le (sub_nonneg.mpr (hl i (mem_univ _)))
  have h1 (i : P) : f i ≤ Real.pi*B-1 := by
    by_cases h : l=i
    · simp [f,h];linarith
    have hh := gap l i h
    rw [← Real.sin_pi_sub] at hh
    have hpos : 0 ≤ Real.pi-(t i-t l) := by linarith [ht l,ht' i]
    have hb := hh.trans (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs hB.le)
    rw [abs_of_nonneg hpos] at hb
    dsimp [f]
    linarith
  have h2 (i j : P) (hij : i ≠ j) : 1 ≤ |f i-f j| := by
    rw [abs_sub_comm,show f j-f i=B*(t j-t i) by dsimp only [f]; ring,abs_mul,abs_of_pos hB]
    exact (gap i j hij).trans (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs hB.le)
  have hs := interval_packing f h0 h1 h2
  rw [Fintype.card_coe] at hs
  have hu : (P.card:ℝ) ≤ (⌊Real.pi*B-1⌋₊:ℝ)+1 := by exact_mod_cast hs
  linarith only [hu,Nat.floor_le (sub_nonneg.mpr hB1)]

private theorem form_count {ι : Type*} {n X : ℕ} (hn : 0 < n)
    (hX : 1 ≤ Real.pi*(2*(X:ℝ)/Real.sqrt n)) {d : ι → ℕ} {t : ι → ℤ}
    {f : ℕ × ℤ × ℕ} (hf : f ∈ forms n) (P : Finset ι)
    (hp : ∀ i ∈ P, 0 < d i ∧ d i ≤ X) (hr : ∀ i ∈ P, Rep f (d i) (t i))
    (hinj : ∀ i ∈ P, ∀ j ∈ P, d i=d j → (d i:ℤ) ∣ t i-t j → i=j) :
    (P.card : ℝ) ≤ Real.pi*(2*(X:ℝ)/Real.sqrt n) := by
  classical
  rcases f with ⟨A,b,C⟩
  let a := (A:ℤ)
  let c := (C:ℤ)
  change ∀ i ∈ P, ∃ x y : ℤ, Mark (d i) a b c x y (t i) at hr
  choose! x y he using hr
  have ha : 0 < a := by dsimp [a];exact_mod_cast (show 0<A from hf.1)
  have hD : b^2-4*a*c= -(n:ℤ) := by
    have := (show 4*(A:ℤ)*C-b^2=(n:ℤ) from hf.2.2.2.2.1)
    dsimp [a,c]; linarith
  have hs : 0 < Real.sqrt (n:ℝ) := by positivity
  let z := fun i => 2*a*x i+b*y i
  apply circle P (fun i => (z i:ℝ)) (fun i => (y i:ℝ)*Real.sqrt n)
    (A:=2*(a:ℝ)*Real.sqrt n) (by positivity) (pos_of_mul_pos_right (zero_lt_one.trans_le hX) Real.pi_pos.le) hX
  · intro i hi
    have hh : (z i)^2+(y i)^2*(n:ℤ) = 4*a*(d i:ℤ) := by
      dsimp only [z]
      linear_combination 4*a*(he i hi).1+(y i)^2*hD
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    have hh' : (z i:ℝ)^2+(y i:ℝ)^2*(n:ℝ) = 4*(a:ℝ)*(d i:ℝ) := by exact_mod_cast hh
    rw [hh']
    have hi0 := (hp i hi).1
    have hiX : (d i:ℝ) ≤ (X:ℝ) := by exact_mod_cast (hp i hi).2
    rw [show 2*(a:ℝ)*Real.sqrt n*(2*X/Real.sqrt n) = 4*a*X by field_simp; ring]
    exact ⟨by positivity, mul_le_mul_of_nonneg_left hiX (by positivity)⟩
  · intro i hi j hj hij
    have hh : 1 ≤ |x i*y j-y i*x j| := by
      by_contra! h
      obtain ⟨eq,dv⟩ := same_mark (he i hi) (he j hj) (abs_eq_zero.mp (le_antisymm (by omega) (abs_nonneg _)))
      exact hij (hinj i hi j hj (by exact_mod_cast eq) dv)
    have hdet : 2*a ≤ |z i*y j-y i*z j| := by
      rw [show z i*y j-y i*z j = 2*a*(x i*y j-y i*x j) by dsimp only [z]; ring,
        abs_mul,abs_of_pos (by positivity : 0 < 2*a)]
      exact le_mul_of_one_le_right (by positivity) hh
    have hdet' : 2*(a:ℝ) ≤ |(z i:ℝ)*y j-(y i:ℝ)*z j| := by exact_mod_cast hdet
    rw [show (z i:ℝ)*((y j:ℝ)*Real.sqrt n)-(y i:ℝ)*Real.sqrt n*z j =
      ((z i:ℝ)*y j-(y i:ℝ)*z j)*Real.sqrt n by ring,abs_mul,abs_of_pos hs]
    exact mul_le_mul_of_nonneg_right hdet' hs.le


theorem count_marks {ι : Type*} {D X : ℕ} (hD : 0 < D) (h4 : D%4=0 ∨ D%4=3)
    (hX : 1 ≤ Real.pi*(2*(X:ℝ)/Real.sqrt D)) (P : Finset ι) (d : ι → ℕ) (t : ι → ℤ)
    (hp : ∀ i ∈ P, 0 < d i ∧ d i ≤ X ∧ IsCoprime 2 (d i:ℤ) ∧ IsCoprime (t i) (d i:ℤ) ∧
        (d i:ℤ) ∣ (t i)^2+D)
    (hinj : ∀ i ∈ P, ∀ j ∈ P, d i=d j → (d i:ℤ) ∣ t i-t j → i=j) :
    (P.card : ℝ) ≤ ((forms D).ncard:ℝ)*(Real.pi*(2*(X:ℝ)/Real.sqrt D)) := by
  classical
  have hex : ∀ i ∈ P, ∃ f ∈ forms D, Rep f (d i) (t i) := by
    intro i hi
    obtain ⟨hi0,_,ho,ht,hd⟩ := hp i hi
    exact marked_form hD h4 (by exact_mod_cast hi0) ho ht hd
  choose! F hF hR using hex
  let L := (forms_finite D).toFinset
  have hh (f : ℕ × ℤ × ℕ) (hf : f ∈ L) :
      ((P.filter (fun i => F i=f)).card : ℝ) ≤ Real.pi*(2*(X:ℝ)/Real.sqrt D) := by
    apply form_count hD hX (d:=d) (t:=t) ((Set.Finite.mem_toFinset _).mp hf)
    · intro i hi
      obtain ⟨h0,h1,_⟩ := hp i (mem_filter.mp hi).1
      exact ⟨h0,h1⟩
    · intro i hi
      obtain ⟨hi,hif⟩ := mem_filter.mp hi
      rw [← hif]
      exact hR i hi
    · intro i hi j hj
      exact hinj i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
  rw [Finset.card_eq_sum_card_fiberwise (s:=P) (f:=F) (t:=L)
    (fun i hi => (Set.Finite.mem_toFinset _).mpr (hF i hi)), Nat.cast_sum]
  apply (Finset.sum_le_sum hh).trans
  rw [Finset.sum_const,nsmul_eq_mul,Set.ncard_eq_toFinset_card _ (forms_finite D)]

private theorem odd_cop {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) : IsCoprime 2 (p:ℤ) := by
  apply coprime_prime hp
  intro hd
  exact ho ((Nat.dvd_prime Nat.prime_two).mp (by exact_mod_cast hd) |>.resolve_left hp.ne_one)


theorem count_split {D X : ℕ} (hD : 0 < D) (h4 : D%4=0 ∨ D%4=3)
    (hX : Real.sqrt (D : ℝ) / 4 ≤ (X : ℝ)) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ X ∧
      ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (D : ZMod p) = 0) :
    (P.card : ℝ) ≤ Real.pi * ((forms D).ncard : ℝ) * ((X : ℝ) / Real.sqrt (D : ℝ)) := by
  classical
  have hx : 1 ≤ Real.pi*(2*(X:ℝ)/Real.sqrt D) := by
    have hs : 0 < Real.sqrt (D:ℝ) := by positivity
    have h : (1:ℝ)/2 ≤ 2*(X:ℝ)/Real.sqrt D := (le_div_iff₀ hs).mpr (by linarith)
    nlinarith only [Real.pi_gt_three,mul_le_mul_of_nonneg_left h Real.pi_pos.le]
  have hex : ∀ i ∈ P, ∃ t : ℤ, ¬ (i:ℤ) ∣ t ∧ (i:ℤ) ∣ t^2+D := by
    intro i hi
    obtain ⟨hpi,ho,_,t,ht,he⟩ := hp i hi
    let : Fact i.Prime := ⟨hpi⟩
    refine ⟨t.val,?_,?_⟩
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using ht
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using he
  choose! T hT hDiv using hex
  let z (i : ℕ × Bool) := if i.2 then T i.1 else -(T i.1)
  have hf (i : ℕ × Bool) (hi : i ∈ P ×ˢ (univ : Finset Bool)) :
      0 < i.1 ∧ i.1 ≤ X ∧ IsCoprime 2 (i.1:ℤ) ∧ IsCoprime (z i) (i.1:ℤ) ∧
      (i.1:ℤ) ∣ (z i)^2+D := by
    have hi' := (mem_product.mp hi).1
    obtain ⟨hpi,ho,hx,_⟩ := hp _ hi'
    have ht := coprime_prime hpi (hT _ hi')
    refine ⟨hpi.pos,hx,odd_cop hpi (by omega),?_⟩
    dsimp [z]
    split
    · exact ⟨ht,hDiv _ hi'⟩
    · rw [neg_sq]
      exact ⟨ht.neg_left,hDiv _ hi'⟩
  have h := count_marks hD h4 hx (P ×ˢ (univ : Finset Bool)) Prod.fst z hf (by
    rintro ⟨p,b⟩ hi ⟨q,c⟩ hj eq hd
    change p=q at eq
    subst q
    have hi' := (mem_product.mp hi).1
    have hp' := hp p hi'
    have hh : ¬ (p:ℤ) ∣ 2*T p := fun h =>
      hT p hi' ((odd_cop hp'.1 (by have := hp'.2.1; omega)).symm.dvd_of_dvd_mul_left h)
    cases b <;> cases c <;> simp only [z, Bool.false_eq_true, if_false, if_true] at hd ⊢
    · exfalso
      exact hh (dvd_neg.mp (by rw [show -(2*T p)= -T p-T p by ring];exact hd))
    · exfalso
      exact hh (by rw [show 2*T p=T p- -T p by ring];exact hd))
  rw [card_product,Finset.card_univ,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat] at h
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]


-- Assign a prescribed local root at each prime, then lift coherently to a.
private theorem lift_all {D : ℕ} (T : ℕ → ℤ) (a : ℕ)
    (ha : 0 < a) (ho : Odd a)
    (hT : ∀ p : ℕ, p.Prime → p ∣ a → IsCoprime (T p) (p:ℤ) ∧ (p:ℤ) ∣ (T p)^2+D) :
    ∃ t : ℤ, IsCoprime t (a:ℤ) ∧ (a:ℤ) ∣ t^2+D ∧
      ∀ p : ℕ, p.Prime → p ∣ a → (p:ℤ) ∣ t-T p := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases h : a = 1
    · subst a
      exact ⟨0,⟨0,1,by norm_num⟩,by simp,fun p hp hd => False.elim (hp.ne_one (Nat.dvd_one.mp hd))⟩
    obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd h
    obtain ⟨b,rfl⟩ := hpa
    have hb : 0 < b := Nat.pos_of_ne_zero (fun e => by simp [e] at ha)
    have hpb : b < p*b := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hb
    have hob : Odd b := (Nat.odd_mul.mp ho).2
    have hop : IsCoprime 2 (p:ℤ) :=
      odd_cop hp (by have := Nat.odd_iff.mp (Nat.odd_mul.mp ho).1; omega)
    obtain ⟨t,ht,hd,hs⟩ := ih b hpb hb hob
      (fun q hq hqb => hT q hq (dvd_mul_of_dvd_right hqb _))
    obtain ⟨htp,hdp⟩ := hT p hp (dvd_mul_right _ _)
    have he : ∃ w : ℤ, (b:ℤ) ∣ w-t ∧ (p:ℤ) ∣ w-T p ∧ (↑(p*b):ℤ) ∣ w^2+D := by
      by_cases hdiv : p ∣ b
      · have hb' : (p:ℤ) ∣ b := by exact_mod_cast hdiv
        have htp' : IsCoprime t (p:ℤ) := by
          obtain ⟨u,v,huv⟩ := ht
          obtain ⟨s,hs⟩ := hb'
          exact ⟨u,v*s,by rw [hs] at huv;linear_combination huv⟩
        obtain ⟨u,v,huv⟩ := hop.mul_left htp'
        obtain ⟨k,hk⟩ := hd
        refine ⟨t-u*k*b,⟨-u*k,by ring⟩,?_,?_⟩
        · rw [show t-u*k*b-T p=t-T p-u*k*b by ring]
          exact dvd_sub (hs p hp hdiv) (dvd_mul_of_dvd_right hb' _)
        · obtain ⟨l,hl⟩ := hb'
          rw [Nat.cast_mul]
          refine ⟨v*k+u^2*k^2*l,?_⟩
          linear_combination hk - k*b*huv + u^2*k^2*b*hl
      · have hc := coprime_prime hp (show ¬(p:ℤ) ∣ b by exact_mod_cast hdiv)
        obtain ⟨j,k,hjk⟩ := (show IsCoprime (b:ℤ) p from hc)
        let w := t+(T p-t)*j*b
        have hwb : (b:ℤ) ∣ w-t := ⟨(T p-t)*j,by dsimp [w];ring⟩
        have hwp : (p:ℤ) ∣ w-T p := ⟨(t-T p)*k,by dsimp [w];linear_combination (T p-t)*hjk⟩
        refine ⟨w,hwb,hwp,?_⟩
        rw [Nat.cast_mul]
        apply hc.symm.mul_dvd
        · rw [show w^2+(D:ℤ)=(T p)^2+D+(w-T p)*(w+T p) by ring]
          exact dvd_add hdp (dvd_mul_of_dvd_left hwp _)
        · rw [show w^2+(D:ℤ)=t^2+D+(w-t)*(w+t) by ring]
          exact dvd_add hd (dvd_mul_of_dvd_left hwb _)
    obtain ⟨w,hw,hw',hwd⟩ := he
    have transport {a u v : ℤ} (h : IsCoprime u a) (he : a ∣ v-u) : IsCoprime v a := by
      obtain ⟨j,k,hjk⟩ := h
      obtain ⟨l,hl⟩ := he
      exact ⟨j,k-j*l,by linear_combination hjk+j*hl⟩
    refine ⟨w,?_,hwd,?_⟩
    · rw [Nat.cast_mul]
      exact (transport htp hw').mul_right (transport ht hw)
    · intro q hq hqpb
      rcases hq.dvd_mul.mp hqpb with hqp|hqb
      · have hqp' := ((Nat.dvd_prime hp).mp hqp).resolve_left hq.ne_one
        subst q
        exact hw'
      · rw [show w-T q=w-t+(t-T q) by ring]
        exact dvd_add ((show (q:ℤ) ∣ b by exact_mod_cast hqb).trans hw) (hs q hq hqb)

private theorem build_form {D a : ℕ} (ha : 0 < a) (hlt : 4*a^2<D)
    {b c : ℤ} (he : b^2 + D=4*(a:ℤ)*c) (hp : Pr a b c) :
    ∃ f ∈ forms D, f.1 = a ∧ 2*(a:ℤ) ∣ f.2.1-b := by
  obtain ⟨r,hlo,hhi⟩ := h_center (by exact_mod_cast ha : 0<(a:ℤ)) b
  let B := b-2*a*r
  let C := c-b*r+a*r^2
  have hd : 4*(a:ℤ)*C-B^2=D := by
    dsimp [B,C]
    linear_combination -he
  have hc : (a:ℤ)<C := by
    by_contra! h
    have hh : 4*(a:ℤ)^2<D := by exact_mod_cast hlt
    nlinarith only [hd,hh,sq_nonneg B,mul_le_mul_of_nonneg_left h (Int.natCast_nonneg a)]
  have hg : Nat.gcd (a:ℤ).natAbs (Nat.gcd B.natAbs C.natAbs)=1 := by
    simpa [B,C,Int.gcd] using pr_gcd (shift_pr hp r)
  rw [Int.natAbs_natCast,show C.natAbs=C.toNat by omega] at hg
  refine ⟨(a,B,C.toNat),?_,rfl,⟨-r,?_⟩⟩
  · simp only [forms,Set.mem_ofPred_eq]
    refine ⟨ha,by omega,by dsimp [B];omega,?_,?_,hg⟩
    · dsimp [B];omega
    · rwa [Int.toNat_of_nonneg (by omega : 0 ≤ C)]
  · change B-b=2*(a:ℤ)*(-r)
    dsimp [B];ring

private theorem odd_form {D a : ℕ} (h4 : D%4=0 ∨ D%4=3) (ho : Odd a)
    (hlt : 4*a^2<D) {t : ℤ} (ht : IsCoprime t (a:ℤ)) (hd : (a:ℤ) ∣ t^2+D) :
    ∃ f ∈ forms D, f.1 = a ∧ (a:ℤ) ∣ f.2.1-t := by
  have ha : 0<a := by have := Nat.odd_iff.mp ho;omega
  have hc : IsCoprime 2 (a:ℤ) := by exact_mod_cast (Nat.coprime_two_left.mpr ho).isCoprime
  obtain ⟨b,c,hb,hp,hbt,_⟩ := split_aux h4 (by exact_mod_cast ha) hc ht hd
  obtain ⟨f,hf,hfa,hfb⟩ := build_form ha hlt (b:=b) (c:=c) (by linarith) (pr_cop hp c)
  refine ⟨f,hf,hfa,?_⟩
  rw [show f.2.1-t=f.2.1-b+(b-t) by ring]
  exact dvd_add ((dvd_mul_left _ _).trans hfb) hbt

private theorem even_form {m a : ℕ} (h4 : m%4=1 ∨ m%4=2) (ho : Odd a)
    (hlt : 4*a^2 < m) {t : ℤ} (ht : IsCoprime t (a:ℤ)) (hd : (a:ℤ) ∣ t^2+m) :
    ∃ f ∈ forms (4*m), f.1 = 2*a ∧ (a:ℤ) ∣ f.2.1-2*t := by
  have ha : 0<a := by have := Nat.odd_iff.mp ho;omega
  have hc : IsCoprime 2 (a:ℤ) := by exact_mod_cast (Nat.coprime_two_left.mpr ho).isCoprime
  let j := t+(m:ℤ)
  let u := t+(a:ℤ)*j
  have hu : u%2=(m:ℤ)%2 := by
    have ha2 : (a:ℤ)%2=1 := by have := Nat.odd_iff.mp ho; omega
    dsimp [u,j]
    rw [Int.add_emod,Int.mul_emod,ha2,one_mul,Int.add_emod t (m:ℤ)]
    omega
  have hu4 : (u^2+(m:ℤ))%4=2 := by have := residue_four u;omega
  have hdiv : (a:ℤ) ∣ u^2+m := by
    rw [show u^2+(m:ℤ)=t^2+m+a*(2*t*j+a*j^2) by dsimp [u];ring]
    exact dvd_add hd (dvd_mul_right _ _)
  obtain ⟨c,he⟩ := hc.mul_dvd (show (2:ℤ) ∣ u^2+m by omega) hdiv
  have hc2 : c%2=1 := by
    have h : (a:ℤ)*c%2=1 := by rw [he,mul_assoc] at hu4;omega
    rw [Int.mul_emod] at h
    by_contra! h'
    rw [show c%2=0 by omega] at h
    norm_num at h
  have hcu : IsCoprime u (a:ℤ) := by
    obtain ⟨x,y,hxy⟩ := ht
    exact ⟨x,y-x*j,by dsimp [u];linear_combination hxy⟩
  have hpr : Pr ((↑(2*a)):ℤ) (2*u) c := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    have h2 : IsCoprime (2:ℤ) c := ⟨-(c/2),1,by omega⟩
    obtain ⟨x,y,hxy⟩ := hc.mul_left hcu
    obtain ⟨v,w,hvw⟩ := h2
    intro d h1 h2 h3
    have hda : d ∣ (a:ℤ) := by
      rw [show (a:ℤ)=v*(2*a)+w*a*c by linear_combination -(a:ℤ)*hvw]
      exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h3 _)
    exact pr_cop ⟨x,y,hxy⟩ c d hda h2 h3
  obtain ⟨f,hf,hfa,hfb⟩ := build_form (show 0<2*a by omega)
    (show 4*(2*a)^2<4*m by nlinarith) (b:=2*u) (c:=c)
    (by push_cast;linear_combination 4*he) hpr
  refine ⟨f,hf,hfa,?_⟩
  obtain ⟨r,hr⟩ := hfb
  push_cast at hr
  exact ⟨4*r+2*j,by dsimp [u] at hr;linear_combination hr⟩

private theorem count_at {m a e : ℕ} (F : Finset (ℕ × ℤ × ℕ)) (ho : Odd a)
    (hs : ∀ p : ℕ, p.Prime → p ∣ a → ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0)
    (hm : ∀ t : ℤ, IsCoprime t (a:ℤ) → (a:ℤ) ∣ t^2+m →
      ∃ f ∈ F, f.1=e*a ∧ (a:ℤ) ∣ f.2.1-(e:ℤ)*t)
    (he : e=1 ∨ e=2) : 2^a.primeFactors.card ≤ (F.filter (fun f => f.1=e*a)).card := by
  classical
  have ha : 0 < a := by have := Nat.odd_iff.mp ho;omega
  have ht : ∀ p : ℕ, p.Prime → p ∣ a →
      ∃ t : ℤ, IsCoprime t (p:ℤ) ∧ (p:ℤ) ∣ t^2+m := by
    intro p hp hpa
    obtain ⟨t,ht,hd⟩ := hs p hp hpa
    let : Fact p.Prime := ⟨hp⟩
    refine ⟨t.val,coprime_prime hp ?_,?_⟩
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using ht
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using hd
  choose! T hT hd using ht
  let z (S : Finset ℕ) (p : ℕ) := if p ∈ S then T p else -T p
  have hex (S : Finset ℕ) : ∃ f ∈ F, f.1=e*a ∧
      ∀ p ∈ a.primeFactors, (p:ℤ) ∣ f.2.1-e*z S p := by
    have H (p : ℕ) (hp : p.Prime) (hpa : p ∣ a) :
        IsCoprime (z S p) (p:ℤ) ∧ (p:ℤ) ∣ (z S p)^2+m := by
      unfold z
      split
      · exact ⟨hT p hp hpa,hd p hp hpa⟩
      · rw [neg_sq]
        exact ⟨(hT p hp hpa).neg_left,hd p hp hpa⟩
    obtain ⟨t,ht,hd,hz⟩ := lift_all (z S) a ha ho H
    obtain ⟨f,hf,hfa,hft⟩ := hm t ht hd
    refine ⟨f,hf,hfa,?_⟩
    intro p hp
    obtain ⟨hp,hpa,_⟩ := Nat.mem_primeFactors.mp hp
    rw [show f.2.1-e*z S p=f.2.1-e*t+e*(t-z S p) by ring]
    exact dvd_add ((show (p:ℤ) ∣ a by exact_mod_cast hpa).trans hft)
      (dvd_mul_of_dvd_right (hz p hp hpa) _)
  choose g hg hg' hz using hex
  rw [← Finset.card_powerset]
  apply Finset.card_le_card_of_injOn g
  · intro S _
    exact mem_filter.mpr ⟨hg S,hg' S⟩
  have sub (S U : Finset ℕ) (hS : S ∈ a.primeFactors.powerset) (eq : g S=g U) : S ⊆ U := by
    intro p hp
    by_contra hn
    have hpa := mem_powerset.mp hS hp
    have h1 := hz S p hpa
    have h2 := hz U p hpa
    rw [eq] at h1
    simp only [z,if_pos hp,if_neg hn] at h1 h2
    have h3 := dvd_sub h2 h1
    rw [show (g U).2.1-e*(-T p)-((g U).2.1-e*T p) = (e:ℤ)*(2*T p) by ring] at h3
    obtain ⟨hp',hd',_⟩ := Nat.mem_primeFactors.mp hpa
    have hc : IsCoprime 2 (p:ℤ) := odd_cop hp' (by
      intro h
      subst p
      have := Nat.odd_iff.mp ho
      omega)
    have he' : (p:ℤ) ∣ 2*T p := by
      rcases he with rfl|rfl
      · simpa using h3
      · exact hc.symm.dvd_of_dvd_mul_left (by simpa using h3)
    have hdiv := hc.symm.dvd_of_dvd_mul_left he'
    obtain ⟨u,v,huv⟩ := hT p hp' hd'
    have hbad : (p:ℤ) ∣ 1 := huv ▸ dvd_add (dvd_mul_of_dvd_right hdiv u) (dvd_mul_left _ v)
    exact hp'.ne_one (Nat.dvd_one.mp (by exact_mod_cast hbad))
  intro S hS U hU eq
  exact Finset.Subset.antisymm (sub S U hS eq) (sub U S hU eq.symm)

private theorem sum_bound {e : ℕ} (he : 0 < e) (A : Finset ℕ)
    (F : Finset (ℕ × ℤ × ℕ))
    (hf : ∀ a ∈ A, 2^a.primeFactors.card ≤ (F.filter (fun f => f.1=e*a)).card) :
    ∑ a ∈ A, 2^a.primeFactors.card ≤ F.card := by
  let G (a : ℕ) := F.filter (fun f => f.1=e*a)
  have hd : (A : Set ℕ).PairwiseDisjoint G := by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro f hfa hfb
    exact hab (Nat.eq_of_mul_eq_mul_left he
      ((mem_filter.mp hfa).2.symm.trans (mem_filter.mp hfb).2))
  apply (Finset.sum_le_sum hf).trans
  change (∑ a ∈ A, (G a).card) ≤ F.card
  rw [← card_biUnion hd]
  apply Finset.card_le_card
  intro f h
  obtain ⟨_,_,hf⟩ := mem_biUnion.mp h
  exact (mem_filter.mp hf).1

private theorem odd_count {D : ℕ} (h4 : D % 4 = 0 ∨ D % 4 = 3)
    (A : Finset ℕ) (hA : ∀ a ∈ A, Odd a ∧ 4 * a ^ 2 < D ∧
      ∀ p : ℕ, p.Prime → p ∣ a → ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (D : ZMod p) = 0) :
    ∑ a ∈ A, 2 ^ a.primeFactors.card ≤
      ((forms_finite D).toFinset.filter (fun f => Odd f.1)).card := by
  apply sum_bound (e:=1) (by decide)
  intro a ha
  obtain ⟨ho,hlt,hs⟩ := hA a ha
  apply count_at _ ho hs _ (Or.inl rfl)
  intro t ht hd
  obtain ⟨f,hf,hfa,hft⟩ := odd_form h4 ho hlt ht hd
  exact ⟨f,mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hf,hfa.symm ▸ ho⟩,
    by simpa using hfa,by simpa using hft⟩

theorem card_forms_ge_sum_pow_two {D : ℕ} (_hD : 4 < D) (h4 : D % 4 = 0 ∨ D % 4 = 3)
    (A : Finset ℕ) (hA : ∀ a ∈ A, Odd a ∧ 4 * a ^ 2 < D ∧
      ∀ p : ℕ, p.Prime → p ∣ a → ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (D : ZMod p) = 0) :
    ∑ a ∈ A, 2 ^ a.primeFactors.card ≤ (forms D).ncard := by
  rw [Set.ncard_eq_toFinset_card _ (forms_finite D)]
  exact (odd_count h4 A hA).trans (card_filter_le _ _)

theorem card_forms_four_ge_two_mul_sum_pow_two {m : ℕ} (_hm : 4 < m) (h4 : m % 4 = 1 ∨ m % 4 = 2)
    (A : Finset ℕ) (hA : ∀ a ∈ A, Odd a ∧ 4 * a ^ 2 < m ∧
      ∀ p : ℕ, p.Prime → p ∣ a → ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) :
    2 * (∑ a ∈ A, 2 ^ a.primeFactors.card) ≤ (forms (4 * m)).ncard := by
  let F := (forms_finite (4*m)).toFinset
  rw [Set.ncard_eq_toFinset_card _ (forms_finite (4*m)),two_mul,
    ← card_filter_add_card_filter_not (s:=F) (fun f => Odd f.1)]
  apply Nat.add_le_add
  · apply odd_count (by omega)
    intro a ha
    obtain ⟨ho,hlt,hs⟩ := hA a ha
    refine ⟨ho,by omega,?_⟩
    intro p hp hpa
    obtain ⟨t,ht,hd⟩ := hs p hp hpa
    let : Fact p.Prime := ⟨hp⟩
    have h2 : (2:ZMod p) ≠ 0 := by
      have hh : ¬p ∣ 2 := by
        intro h
        have := ((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one
        have := Nat.odd_iff.mp ho
        subst p
        omega
      exact_mod_cast (mt (ZMod.natCast_eq_zero_iff 2 p).mp hh)
    exact ⟨2*t,mul_ne_zero h2 ht,by push_cast;linear_combination 4*hd⟩
  · apply sum_bound (e:=2) (by decide)
    intro a ha
    obtain ⟨ho,hlt,hs⟩ := hA a ha
    apply count_at _ ho hs _ (Or.inr rfl)
    intro t ht hd
    obtain ⟨f,hf,hfa,hft⟩ := even_form h4 ho hlt ht hd
    have hn : ¬Odd f.1 := by rw [hfa,Nat.odd_iff];omega
    exact ⟨f,mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hf,hn⟩,hfa,by simpa using hft⟩

end CensusTheory

namespace CensusTheory
open Finset
open scoped Classical

private theorem eq_of_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ∣ q) : p=q :=
  ((Nat.dvd_prime hq).mp h).resolve_left hp.ne_one

private theorem singles {m : ℕ} (hm : 4 < m) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ 4*p^2 < m ∧
        ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) :
    (∀ a ∈ insert 1 P, Odd a ∧ 4 * a ^ 2 < m ∧
      ∀ p : ℕ, p.Prime → p ∣ a → ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) ∧
    (∑ a ∈ insert 1 P, 2 ^ a.primeFactors.card) = 1+2*P.card := by
  constructor
  · intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact ⟨by decide,by simpa using hm, fun p h d => False.elim (h.ne_one (Nat.dvd_one.mp d))⟩
    obtain ⟨h,ho,hlt,hs⟩ := hp a ha
    refine ⟨h.odd_of_ne_two (by omega),hlt,?_⟩
    intro p hp hpa
    rwa [eq_of_dvd hp h hpa]
  · have hnot : 1 ∉ P := fun h => (hp 1 h).1.ne_one rfl
    rw [sum_insert hnot]
    have eq : ∑ p ∈ P, (2:ℕ)^p.primeFactors.card = ∑ _p ∈ P, (2:ℕ) := by
      apply sum_congr rfl
      intro p h
      simp [(hp p h).1.primeFactors]
    rw [eq]
    simp [mul_comm]

private theorem pair_weight {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) :
    let Q := (P ×ˢ P).image (fun z => z.1*z.2)
    2 * P.card^2 ≤ ∑ a ∈ Q, 2 ^ a.primeFactors.card := by
  classical
  intro Q
  let f (z : ℕ × ℕ) := z.1*z.2
  have hh (a : ℕ) (ha : a ∈ Q) :
      2 * ((P ×ˢ P).filter (fun z => f z=a)).card ≤ 2 ^ a.primeFactors.card := by
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp ha
    obtain ⟨h1,h2⟩ := mem_product.mp hpq
    have h := hp p h1
    have g := hp q h2
    have sub : ((P ×ˢ P).filter (fun z => f z=p*q)) ⊆ {(p,q),(q,p)} := by
      rintro ⟨r,s⟩ hmem
      obtain ⟨hm,he⟩ := mem_filter.mp hmem
      change r*s=p*q at he
      have hr := hp r (mem_product.mp hm).1
      have hr' : r ∣ p*q := ⟨s,he.symm⟩
      rcases hr.dvd_mul.mp hr' with hp'|hq'
      · have := eq_of_dvd hr h hp'
        subst r
        have := Nat.eq_of_mul_eq_mul_left h.pos he
        subst s
        simp
      · have := eq_of_dvd hr g hq'
        subst r
        rw [mul_comm p q] at he
        have := Nat.eq_of_mul_eq_mul_left g.pos he
        subst s
        simp
    have H := Nat.mul_le_mul_left 2 (card_le_card sub)
    apply H.trans
    change 2 * ({(p,q),(q,p)} : Finset (ℕ × ℕ)).card ≤ 2 ^ (p*q).primeFactors.card
    rw [Nat.primeFactors_mul h.ne_zero g.ne_zero, h.primeFactors,g.primeFactors]
    by_cases e : p=q
    · subst q; simp
    · simp [e]
  apply le_trans _ (sum_le_sum hh)
  rw [← Finset.mul_sum,← Finset.card_eq_sum_card_fiberwise
    (s:=P ×ˢ P) (t:=Q) (f:=f) (fun z hz => mem_image.mpr ⟨z,hz,rfl⟩),card_product,sq]

theorem smooth_upper {m n : ℕ} (hm : 4 < m)
    (h : (m%8=3 ∧ (forms m).ncard ≤ 2*n) ∨
      ((m%4=1 ∨ m%4=2) ∧ (forms (4*m)).ncard ≤ 4*n))
    (A : Finset ℕ) (hA : ∀ a ∈ A, Odd a ∧ 4 * a ^ 2 < m ∧
      ∀ p : ℕ, p.Prime → p ∣ a → ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) :
    (∑ a ∈ A, 2 ^ a.primeFactors.card) ≤ 2*n := by
  rcases h with ⟨h3,hc⟩|⟨h4,hc⟩
  · exact (card_forms_ge_sum_pow_two hm (by omega) A hA).trans hc
  · have := card_forms_four_ge_two_mul_sum_pow_two hm h4 A hA
    omega

theorem single_count {m : ℕ} (hm : 4 < m)
    (h : (m%8=3 ∧ (forms m).ncard ≤ 60) ∨
      ((m%4=1 ∨ m%4=2) ∧ (forms (4*m)).ncard ≤ 120))
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ 4*p^2 < m ∧
      ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) : P.card ≤ 29 := by
  obtain ⟨ha,he⟩ := singles hm P hp
  have H := smooth_upper (n:=30) hm h _ ha
  omega

theorem pair_count {m : ℕ} (hm : 4 < m)
    (h : (m%8=3 ∧ (forms m).ncard ≤ 60) ∨
      ((m%4=1 ∨ m%4=2) ∧ (forms (4*m)).ncard ≤ 120))
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ 4*p^4 < m ∧
      ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) : P.card ≤ 4 := by
  have hp' (p : ℕ) (h : p ∈ P) := (hp p h).1
  obtain ⟨ha,he⟩ := singles hm P (fun p h => by
    obtain ⟨hh,ht,hl,hr⟩ := hp p h
    exact ⟨hh,ht,lt_of_le_of_lt (Nat.mul_le_mul_left 4
      (Nat.pow_le_pow_right hh.pos (by decide : 2 ≤ 4))) hl,hr⟩)
  let Q := (P ×ˢ P).image (fun z => z.1*z.2)
  have hw : 2 * P.card^2 ≤ ∑ a ∈ Q, 2 ^ a.primeFactors.card := pair_weight hp'
  have heq : Disjoint (insert 1 P) Q := by
    apply disjoint_left.mpr
    intro a h1 h2
    obtain ⟨⟨p,q⟩,hmem,rfl⟩ := mem_image.mp h2
    obtain ⟨h1',h2'⟩ := mem_product.mp hmem
    have hpp := hp' p h1'
    have hqq := hp' q h2'
    have hd : p < p*q := by simpa using Nat.mul_lt_mul_of_pos_left hqq.one_lt hpp.pos
    rcases mem_insert.mp h1 with h|h
    · change p*q=1 at h
      have := hpp.one_lt
      omega
    · exact (ne_of_lt hd) (eq_of_dvd hpp (hp' (p*q) h) (dvd_mul_right _ _))
  have H := smooth_upper (n:=30) hm h (insert 1 P ∪ Q) (by
    intro a h
    rcases mem_union.mp h with h|h
    · exact ha a h
    obtain ⟨⟨p,q⟩,hmem,rfl⟩ := mem_image.mp h
    obtain ⟨h1,h2⟩ := mem_product.mp hmem
    obtain ⟨h1',h1o,h1l,h1s⟩ := hp p h1
    obtain ⟨h2',h2o,h2l,h2s⟩ := hp q h2
    refine ⟨(h1'.odd_of_ne_two (by omega)).mul (h2'.odd_of_ne_two (by omega)),?_,?_⟩
    · change 4*(p*q)^2 < m
      nlinarith only [h1l,h2l,sq_nonneg ((p:ℤ)^2-q^2)]
    · intro r hr hrpq
      rcases hr.dvd_mul.mp hrpq with h|h
      · rwa [eq_of_dvd hr h1' h]
      · rwa [eq_of_dvd hr h2' h])
  rw [sum_union heq,he] at H
  by_contra! h
  have := Nat.pow_le_pow_left (show 5 ≤ P.card by omega) 2
  omega

theorem single_count_four {m : ℕ} (hm : 4 < m)
    (_h4 : m % 4 = 1 ∨ m % 4 = 2) (hcard : (forms (4*m)).ncard ≤ 120)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ 4*p^2 < 4*m ∧
      ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (↑(4*m) : ZMod p) = 0) : P.card ≤ 60 := by
  obtain ⟨ha,he⟩ := singles (m:=4*m) (by omega) P hp
  have H := card_forms_ge_sum_pow_two (by omega) (by omega) _ ha
  omega

end CensusTheory

namespace CensusTheory

private def bitsRow (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let r := bitsRow a i
    if i.gcd a == 1 then
      r ||| (1 <<< (13 * ((a - i*i%a)%a)))
    else r

private def repeatRow : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | n+1, k, x =>
    if 9000 ≤ k then x else
    repeatRow n (k*2) (x ||| (x <<< (13*k)))

private def aligned (a : ℕ) : ℕ :=
  repeatRow 15 a (bitsRow a (a/2+1))

private def field (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let a := 2*i+1
    let x := aligned a >>> (13*(lo%a))
    (min 8 (2^a.primeFactors.card))*x + field lo i



open Finset
open scoped Classical

private def digit (x i : ℕ) := x / 8192^i % 8192

private theorem digit_add {x y i : ℕ} (h : ∀ j ≤ i, digit x j + digit y j < 8192) :
    digit (x+y) i = digit x i + digit y i := by
  have aux (k : ℕ) (hk : k ≤ i) :
      (x+y)/8192^k = x/8192^k+y/8192^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,← Nat.div_div_eq_div_mul, ih (by omega),
        ← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
      have := h k (by omega)
      unfold digit at this
      omega
  unfold digit
  rw [aux i le_rfl]
  have := h i le_rfl
  unfold digit at this
  omega

private theorem digit_scale {x i k : ℕ} (h : ∀ j ≤ i, digit x j ≤ 1) (hk : k < 8192) :
    digit (k*x) i = k*digit x i := by
  induction k generalizing i with
  | zero => simp [digit]
  | succ k ih =>
    rw [Nat.succ_mul,Nat.succ_mul,digit_add,ih h (by omega)]
    intro j hj
    rw [ih (fun l hl => h l (hl.trans hj)) (by omega)]
    nlinarith only [h j hj,hk,Nat.mul_le_mul_left k (h j hj)]

private theorem digit_bit (x i j : ℕ) :
    (digit x i).testBit j = (decide (j < 13) && x.testBit (13*i+j)) := by
  rw [digit,show (8192:ℕ)=2^13 by decide, ← pow_mul,← Nat.shiftRight_eq_div_pow,
    Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

private theorem digit_one {x i : ℕ} (h : ∀ j, x.testBit j = true → 13 ∣ j) :
    digit x i = if x.testBit (13*i) then 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [digit_bit]
  by_cases hj : j=0
  · subst j
    by_cases h : x.testBit (13*i) <;> simp [h]
  · have hh : (decide (j < 13) && x.testBit (13*i+j)) = false := by
      by_contra! h'
      have ht : (decide (j < 13) && x.testBit (13*i+j)) = true := by simpa using h'
      obtain ⟨hl,he⟩ := Bool.and_eq_true_iff.mp ht
      have := h _ he
      have := of_decide_eq_true hl
      omega
    rw [hh]
    split
    · exact (Nat.testBit_lt_two_pow (one_lt_pow₀ (by decide : (1:ℕ)<2) hj)).symm
    · simp

private def ones (len : ℕ) := ((1 <<< (13*len))-1)/8191

private theorem digit_ones {i len : ℕ} (hi : i < len) : digit (ones len) i = 1 := by
  have h (l : ℕ) : ones (l+1)=1+8192*ones l := by
    have H (k : ℕ) : 8191 * ones k+1 = 8192^k := by
      induction k with
      | zero => decide
      | succ k ih =>
        rw [pow_succ,← ih]
        unfold ones at *
        rw [Nat.shiftLeft_eq,one_mul,Nat.mul_succ,pow_add,show (2:ℕ)^13=8192 by decide]
        rw [show (2:ℕ)^(13*k)=8192^k by rw [pow_mul];rfl,← ih]
        omega
    have h := H (l+1)
    rw [pow_succ,← H l] at h
    omega
  induction i generalizing len with
  | zero =>
    cases len with
    | zero => omega
    | succ k => rw [h,digit,pow_zero]; omega
  | succ i ih =>
    cases len with
    | zero => omega
    | succ k =>
      rw [h,digit,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide : 0<8192),
        show (1:ℕ)/8192=0 by decide,zero_add]
      exact ih (by omega)

private theorem check_guard {x i len : ℕ} (hi : i < len)
    (h : x &&& (ones len <<< 12) == ones len <<< 12) : 4096 ≤ digit x i := by
  have hd : (ones len).testBit (13*i)=true := by
    have := digit_bit (ones len) i 0
    rw [digit_ones hi] at this
    simpa using this.symm
  have hb := congrArg (fun z : ℕ => z.testBit (13*i+12)) (eq_of_beq h)
  rw [Nat.testBit_and, Nat.testBit_shiftLeft] at hb
  have he : x.testBit (13*i+12) = true := by simpa [hd] using hb
  have hh := digit_bit x i 12
  rw [he,Nat.testBit_eq_decide_div_mod_eq] at hh
  have hh' : digit x i / 4096 % 2 = 1 := of_decide_eq_true hh
  omega


private theorem repeatRow_bit {a : ℕ} (f k x j : ℕ) (hk : a ∣ k)
    (h : (repeatRow f k x).testBit j = true) :
    ∃ r : ℕ, x.testBit r = true ∧ ∃ q : ℕ, j=r+13*(a*q) := by
  induction f generalizing k x with
  | zero => exact ⟨j,h,0,by ring⟩
  | succ f ih =>
    rw [repeatRow] at h
    split at h
    · exact ⟨j,h,0,by ring⟩
    · obtain ⟨r,hr,q,hq⟩ := ih (k*2) _ (dvd_mul_of_dvd_left hk 2) h
      rw [Nat.testBit_or,Bool.or_eq_true] at hr
      rcases hr with h|h
      · exact ⟨r,h,q,hq⟩
      · rw [Nat.testBit_shiftLeft] at h
        obtain ⟨h0,h⟩ := Bool.and_eq_true_iff.mp h
        have hk0 := of_decide_eq_true h0
        · obtain ⟨u,hu⟩ := hk
          refine ⟨r-13*k,h,u+q,?_⟩
          rw [mul_add,← hu]
          omega

private theorem bitsRow_bit {a : ℕ} (_ha : 0 < a) (n j : ℕ)
    (h : (bitsRow a n).testBit j = true) :
    ∃ t : ℕ, t.gcd a=1 ∧ j=13*((a-t*t%a)%a) := by
  induction n with
  | zero => simp [bitsRow] at h
  | succ n ih =>
    rw [bitsRow] at h
    split at h
    · rename_i hcop
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h|h
      · exact ih h
      · rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow] at h
        exact ⟨n,eq_of_beq hcop,(of_decide_eq_true h).symm⟩
    · exact ih h

private theorem field_hit {a lo i : ℕ} (ha : 0 < a)
    (h : ((aligned a) >>> (13*(lo%a))).testBit (13*i) = true) :
    ∀ p : ℕ, p.Prime → p ∣ a → ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + ((lo+i : ℕ) : ZMod p) = 0 := by
  rw [Nat.testBit_shiftRight] at h
  obtain ⟨r,hr,q,hq⟩ := repeatRow_bit 15 a _ _ (dvd_refl a) h
  obtain ⟨t,ht,he⟩ := bitsRow_bit ha _ _ hr
  have heq : lo%a+i = (a-t*t%a)%a + a*q := by omega
  have hd : a ∣ t*t+(lo+i) := by
    have hu := Nat.mod_add_div (t*t) a
    have hv := Nat.mod_add_div lo a
    have hw := Nat.mod_add_div (a-t*t%a) a
    have hr := Nat.mod_lt (t*t) ha
    rw [Nat.dvd_iff_mod_eq_zero]
    have ht' : t*t+(lo+i)+a*((a-t*t%a)/a)=a*(1+t*t/a+lo/a+q) := by
      simp only [mul_add, mul_one]
      omega
    have he := congrArg (· % a) ht'
    simpa using he
  intro p hp hpa
  have hcop := Nat.Coprime.of_dvd_right hpa (show Nat.Coprime t a from ht)
  refine ⟨t,?_,?_⟩
  · rw [Ne,ZMod.natCast_eq_zero_iff]
    exact hp.coprime_iff_not_dvd.mp hcop.symm
  · have := (ZMod.natCast_eq_zero_iff _ _).mpr (hpa.trans hd)
    simpa [sq] using this

private theorem field_digit {a : ℕ} (ha : 0 < a) (lo i : ℕ) :
    digit (aligned a >>> (13*(lo%a))) i =
      if (aligned a >>> (13*(lo%a))).testBit (13*i) then 1 else 0 := by
  apply digit_one
  intro j hj
  rw [Nat.testBit_shiftRight] at hj
  obtain ⟨r,hr,q,hq⟩ := repeatRow_bit 15 a _ _ (dvd_refl a) hj
  obtain ⟨t,_,he⟩ := bitsRow_bit ha _ _ hr
  omega


private theorem field_bound (lo i k : ℕ) (hk : k ≤ 320) :
    digit (field lo k) i ≤ 8*k := by
  induction k generalizing i with
  | zero => simp [field,digit]
  | succ k ih =>
    let a := 2*k+1
    let x := aligned a >>> (13*(lo%a))
    let w := min 8 (2^a.primeFactors.card)
    have hxa (j : ℕ) : digit x j ≤ 1 := by
      unfold x
      rw [field_digit (by omega : 0 < a)]
      split <;> omega
    have hw : w ≤ 8 := min_le_left _ _
    have ht (j : ℕ) : digit (w*x) j ≤ 8 := by
      rw [digit_scale (fun l _ => hxa l) (by omega)]
      have := Nat.mul_le_mul_left w (hxa j)
      omega
    change digit (w*x+field lo k) i ≤ _
    rw [digit_add]
    · have := ht i
      have := ih i (by omega)
      omega
    · intro j _
      have := ht j
      have := ih j (by omega)
      omega

private theorem field_set (lo i k : ℕ) (hk : k ≤ 320) (hl : ∀ a < 2*k, 4*a^2 < lo) :
    ∃ A : Finset ℕ, (∀ a ∈ A, a < 2*k ∧ Odd a ∧ 4*a^2 < lo+i ∧
        ∀ p : ℕ, p.Prime → p ∣ a → ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + ((lo+i : ℕ) : ZMod p) = 0) ∧
      digit (field lo k) i ≤ ∑ a ∈ A, 2^a.primeFactors.card := by
  induction k with
  | zero => exact ⟨∅,by simp,by simp [field,digit]⟩
  | succ k ih =>
    obtain ⟨A,hA,hv⟩ := ih (by omega) (fun a ha => hl a (by omega))
    let a := 2*k+1
    let x := aligned a >>> (13*(lo%a))
    let w := min 8 (2^a.primeFactors.card)
    have hw : w ≤ 8 := min_le_left _ _
    have hxa (j : ℕ) : digit x j ≤ 1 := by
      unfold x
      rw [field_digit (by omega : 0 < a)]
      split <;> omega
    have he : digit (field lo (k+1)) i = w*digit x i + digit (field lo k) i := by
      change digit (w*x+field lo k) i = _
      rw [digit_add,digit_scale (fun j _ => hxa j) (by omega)]
      intro j _
      rw [digit_scale (fun l _ => hxa l) (by omega)]
      have := field_bound lo j k (by omega)
      have := Nat.mul_le_mul_left w (hxa j)
      omega
    have hA' (b : ℕ) (hb : b ∈ A) := And.intro
      (show b < 2*(k+1) by have := (hA b hb).1;omega) (hA b hb).2
    rw [he]
    by_cases h : x.testBit (13*i) = true
    · have hnot : a ∉ A := by intro h;have := (hA a h).1;omega
      refine ⟨insert a A,?_,?_⟩
      · intro b hb
        rcases mem_insert.mp hb with rfl|hb
        · exact ⟨by omega,⟨k,rfl⟩,(hl _ (by omega)).trans_le (by omega),field_hit (by omega) h⟩
        · exact hA' b hb
      · rw [sum_insert hnot]
        have := Nat.mul_le_mul_left w (hxa i)
        have := (show w ≤ 2^a.primeFactors.card from min_le_right _ _)
        exact Nat.add_le_add (by omega) hv
    · refine ⟨A,hA',?_⟩
      have hz : digit x i=0 := by
        unfold x at h ⊢
        rw [field_digit (by omega : 0 < a),if_neg h]
      simpa [hz] using hv


private def disc (m : ℕ) := if m%8=3 then m else 4*m

private def outside (m a : ℕ) : Bool :=
  let q := if a%2==1 then a else a/2
  decide (m ≤ 4*q^2) || !(q.gcd m == 1)

private noncomputable def extraSet (m : ℕ) :=
  (forms_finite (disc m)).toFinset.filter (fun f => outside m f.1 = true)

private def bonus (m x : ℕ) := if m%8=3 then x else (x+1)/2

private theorem reserve {m n : ℕ} (h4 : ¬4 ∣ m) (h7 : m%8 ≠ 7)
    (hcard : (forms (disc m)).ncard ≤ (if m%8=3 then 2 else 4)*n)
    (A : Finset ℕ) (hA : ∀ a ∈ A, Odd a ∧ 4 * a ^ 2 < m ∧
      ∀ p : ℕ, p.Prime → p ∣ a → ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) :
    (∑ a ∈ A, 2^a.primeFactors.card) + bonus m (extraSet m).card ≤ 2*n := by
  let L := (forms_finite (disc m)).toFinset
  let F := L.filter (fun f => ¬outside m f.1 = true)
  have he : (extraSet m).card + F.card = (forms (disc m)).ncard := by
    rw [Set.ncard_eq_toFinset_card _ (forms_finite (disc m))]
    exact Finset.card_filter_add_card_filter_not (s:=L) (fun f => outside m f.1 = true)
  have safe (a : ℕ) (ha : a ∈ A) :
      outside m a = false ∧ outside m (2*a) = false := by
    obtain ⟨ho,hl,hs⟩ := hA a ha
    have hg : a.gcd m=1 := by
      apply Nat.coprime_of_dvd'
      intro p hp hpa hpm
      let : Fact p.Prime := ⟨hp⟩
      obtain ⟨t,ht,hd⟩ := hs p hp hpa
      rw [(ZMod.natCast_eq_zero_iff m p).mpr hpm,add_zero] at hd
      exact False.elim (ht (sq_eq_zero_iff.mp hd))
    have := Nat.odd_iff.mp ho
    simp [outside,this,hg,not_le.mpr hl]
  have sub (a : ℕ) (ha : a ∈ A) : ∀ f ∈ forms (disc m), f.1=a → f ∈ F.filter (fun q => Odd q.1) := by
    intro f hf hfa
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hf,
      by rw [hfa,(safe a ha).1];decide⟩,hfa.symm ▸ (hA a ha).1⟩
  have H : ∑ a ∈ A, 2^a.primeFactors.card ≤ (F.filter (fun f => Odd f.1)).card := by
    apply sum_bound (e:=1) (by decide)
    intro a ha
    obtain ⟨ho,hlt,hs⟩ := hA a ha
    have hs' (p : ℕ) (hp : p.Prime) (hpa : p ∣ a) :
        ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (disc m : ZMod p) = 0 := by
      obtain ⟨t,ht,hd⟩ := hs p hp hpa
      unfold disc
      split
      · exact ⟨t,ht,hd⟩
      · let : Fact p.Prime := ⟨hp⟩
        have h2 : (2:ZMod p) ≠ 0 := by
          have hh : ¬p ∣ 2 := by
            intro h
            have := ((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one
            have := Nat.odd_iff.mp ho
            subst p
            omega
          exact_mod_cast (mt (ZMod.natCast_eq_zero_iff 2 p).mp hh)
        exact ⟨2*t,mul_ne_zero h2 ht,by push_cast;linear_combination 4*hd⟩
    apply count_at _ ho hs' _ (Or.inl rfl)
    intro t ht hd
    have hD : disc m%4=0 ∨ disc m%4=3 := by unfold disc; split <;> omega
    have hlt' : 4*a^2 < disc m := by unfold disc; split <;> omega
    obtain ⟨f,hf,hfa,hft⟩ := odd_form hD ho hlt' ht hd
    exact ⟨f,sub a ha _ hf hfa,by simpa using hfa,by simpa using hft⟩
  by_cases h3 : m%8=3
  · have := H.trans (card_filter_le _ _)
    simp only [bonus,if_pos h3] at *
    omega
  · have h12 : m%4=1 ∨ m%4=2 := by omega
    have H2 : ∑ a ∈ A, 2^a.primeFactors.card ≤ (F.filter (fun f => ¬Odd f.1)).card := by
      apply sum_bound (e:=2) (by decide)
      intro a ha
      obtain ⟨ho,hlt,hs⟩ := hA a ha
      apply count_at _ ho hs _ (Or.inr rfl)
      intro t ht hd
      obtain ⟨f,hf,hfa,hft⟩ := even_form h12 ho hlt ht hd
      have hff : f ∈ F := mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr (by simpa [disc,h3] using hf),
        by rw [hfa,(safe a ha).2];decide⟩
      exact ⟨f,mem_filter.mpr ⟨hff,by rw [hfa,Nat.odd_iff];omega⟩,hfa,by simpa using hft⟩
    have hv := Nat.add_le_add H H2
    rw [card_filter_add_card_filter_not] at hv
    simp only [bonus,if_neg h3] at *
    omega


private def credit (m z : ℕ) : ℕ :=
  let a := z/2048
  let b := z%2048
  let D := disc m
  let c := (D+b*b)/(4*a)
  if 0<a && a≤c && b≤a && 4*a*c==D+b*b && a.gcd (b.gcd c)==1 && outside m a then
    if 0<b && b<a && a<c then 2 else 1
  else 0

private def extras (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel+1, lower, v =>
    if v == 0 then 0 else
    let z := v%4194304
    if lower ≤ z then credit m z + extras m fuel (z+1) (v/4194304) else 0

private def code (f : ℕ × ℤ × ℕ) := 2048*f.1+f.2.1.natAbs

private theorem credit_le (m z : ℕ) :
    credit m z ≤ ((extraSet m).filter (fun f => code f=z)).card := by
  let a := z/2048
  let b := z%2048
  let c := (disc m+b*b)/(4*a)
  let F := (extraSet m).filter (fun f => code f=z)
  have he : 2048*a+b=z := by dsimp [a,b];omega
  by_cases h : 0<a ∧ a≤c ∧ b≤a ∧ 4*a*c=disc m+b*b ∧ a.gcd (b.gcd c)=1 ∧ outside m a=true
  · obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
    have hc : credit m z = if 0<b ∧ b<a ∧ a<c then 2 else 1 := by
      change (if decide (0<a) && decide (a≤c) && decide (b≤a) && 4*a*c==disc m+b*b &&
        a.gcd (b.gcd c)==1 && outside m a then
        if decide (0<b) && decide (b<a) && decide (a<c) then 2 else 1 else 0) = _
      simp [h0,h1,h2,h3,h4,h5,and_assoc]
    have H (u : ℤ) (hu : u.natAbs=b) (hs : b=a ∨ a=c → 0≤u) : (a,u,c) ∈ F := by
      have hh : u^2=(b:ℤ)^2 := by rw [← hu,Int.natCast_natAbs,sq_abs]
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ?_,h5⟩,?_⟩
      · simp only [forms,Set.mem_ofPred_eq,hu,hh]
        have hh' : 4*(a:ℤ)*c=(disc m:ℤ)+b*b := by exact_mod_cast h3
        exact ⟨h0,h1,h2,hs,by linarith,h4⟩
      · simpa only [code,hu] using he
    have hpos := H b (by simp) (by intro;omega)
    rw [hc]
    split
    · rename_i h
      have hneg := H (-(b:ℤ)) (by simp) (by omega)
      have hd : (a,(b:ℤ),c) ≠ (a,-(b:ℤ),c) := by simp; omega
      have hs : ({(a,(b:ℤ),c),(a,-(b:ℤ),c)} : Finset (ℕ × ℤ × ℕ)) ⊆ F := by
        intro f hf
        rcases mem_insert.mp hf with rfl|h
        · exact hpos
        · rw [mem_singleton.mp h];exact hneg
      simpa [hd] using Finset.card_le_card hs
    · exact Finset.card_pos.mpr ⟨_,hpos⟩
  · have hh : credit m z=0 := by
      simp only [credit,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc]
      exact if_neg h
    rw [hh];omega

private theorem extras_le (m fuel lower v : ℕ) :
    extras m fuel lower v ≤ ((extraSet m).filter (fun f => lower ≤ code f)).card := by
  induction fuel generalizing lower v with
  | zero => simp [extras]
  | succ k ih =>
    rw [extras]
    by_cases h : v=0
    · simp [h]
    rw [if_neg (by simpa using h : ¬ (v==0)=true)]
    let z := v%4194304
    by_cases hl : lower ≤ z
    · change (if lower ≤ z then _ else _) ≤ _
      rw [if_pos hl]
      apply (Nat.add_le_add (credit_le m z) (ih (z+1) (v/4194304))).trans
      have hd : Disjoint ((extraSet m).filter (fun f => code f=z))
          ((extraSet m).filter (fun f => z+1 ≤ code f)) := by
        apply disjoint_left.mpr
        intro f h1 h2
        have := (mem_filter.mp h1).2
        have := (mem_filter.mp h2).2
        omega
      rw [← card_union_of_disjoint hd]
      apply card_le_card
      intro f hf
      rcases mem_union.mp hf with hf|hf <;> obtain ⟨h1,h2⟩ := mem_filter.mp hf <;>
        exact mem_filter.mpr ⟨h1,by omega⟩
    · change (if lower ≤ z then _ else _) ≤ _
      rw [if_neg hl];omega


private def avoidRow (lo : ℕ) : ℕ :=
  repeatRow 15 8 ((1 <<< 0) ||| (1 <<< 52) ||| (1 <<< 91)) >>> (13*(lo%8))

private theorem avoid_bit {lo j : ℕ} (h : (avoidRow lo).testBit j = true) :
    13 ∣ j ∧ (∀ i, j=13*i → 4 ∣ lo+i ∨ (lo+i)%8=7) := by
  rw [avoidRow,Nat.testBit_shiftRight] at h
  obtain ⟨r,hr,q,hq⟩ := repeatRow_bit 15 8 _ _ (dvd_refl 8) h
  simp only [Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,
    Bool.or_eq_true,decide_eq_true_eq] at hr
  refine ⟨by omega,?_⟩
  intro i hi
  omega

private theorem avoid_le (lo i : ℕ) : digit (avoidRow lo) i ≤ 1 := by
  rw [digit_one (fun _ h => (avoid_bit h).1)]
  split <;> omega

private theorem avoid_no {lo i : ℕ} (h4 : ¬4 ∣ lo+i) (h7 : (lo+i)%8 ≠ 7) :
    digit (avoidRow lo) i=0 := by
  rw [digit_one (fun _ h => (avoid_bit h).1)]
  split
  · rename_i h
    exact False.elim (((avoid_bit h).2 i rfl).elim h4 h7)
  · rfl

private theorem digit_shift {v : ℕ} (hv : v < 8192) (j i : ℕ) :
    digit (v <<< (13*j)) i = if i=j then v else 0 := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [digit_bit, Nat.testBit_shiftLeft]
  by_cases he : i=j
  · subst i
    rw [if_pos rfl]
    by_cases h : r < 13
    · simp [h]
    · have hlt : v < 2^r := hv.trans_le (Nat.pow_le_pow_right (by decide : 0<2)
        (by omega : 13 ≤ r))
      simp [h,Nat.testBit_lt_two_pow hlt]
  · rw [if_neg he]
    by_cases h : r<13 ∧ 13*i+r ≥ 13*j
    · have hlt : v < 2^(13*i+r-13*j) := hv.trans_le (Nat.pow_le_pow_right (by decide : 0<2)
        (by omega : 13 ≤ 13*i+r-13*j))
      simp [Nat.testBit_lt_two_pow hlt]
    · by_cases hr : r < 13
      · simp [hr,show ¬13*i+r ≥ 13*j by omega]
      · simp [hr]

-- One nonzero record carries a 13-bit offset, a 5-bit size and 22 bits per key.
private def boost (lo : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel+1, lower, v =>
    if v == 0 then 0 else
    let j := v%8192
    let r := v/8192%32
    if lower ≤ j then
      let x := min 64 (bonus (lo+j) (extras (lo+j) r 0 (v >>> 18)))
      (x <<< (13*j)) + boost lo fuel (j+1) (v >>> (18+22*r))
    else 0

private theorem boost_le (lo fuel lower v i : ℕ) :
    digit (boost lo fuel lower v) i ≤ 64 ∧
    digit (boost lo fuel lower v) i ≤ bonus (lo+i) (extraSet (lo+i)).card ∧
    (i < lower → digit (boost lo fuel lower v) i = 0) := by
  induction fuel generalizing lower v i with
  | zero => simp [boost,digit]
  | succ k ih =>
    rw [boost]
    by_cases h : v=0
    · simp [h,digit]
    rw [if_neg (by simpa using h : ¬ (v==0)=true)]
    let j := v%8192
    let r := v/8192%32
    let x := min 64 (bonus (lo+j) (extras (lo+j) r 0 (v >>> 18)))
    let w := v >>> (18+22*r)
    by_cases hl : lower ≤ j
    · have hx : x ≤ 64 := min_le_left _ _
      have H : digit (boost lo (k+1) lower v) i =
          (if i=j then x else 0) + digit (boost lo k (j+1) w) i := by
        rw [boost,if_neg (by simpa using h : ¬ (v==0)=true)]
        change digit (if lower ≤ j then (x <<< (13*j)) + boost lo k (j+1) w else 0) i = _
        rw [if_pos hl,digit_add,digit_shift (by omega)]
        intro l _
        rw [digit_shift (by omega)]
        have := (ih (j+1) w l).1
        split <;> omega
      rw [boost,if_neg (by simpa using h : ¬ (v==0)=true)] at H
      rw [H]
      obtain ⟨hb,hc,hd⟩ := ih (j+1) w i
      split
      · rename_i he
        subst i
        rw [hd (by omega),add_zero]
        refine ⟨hx,?_,by omega⟩
        apply (min_le_right _ _).trans
        have ht := (extras_le (lo+j) r 0 (v >>> 18)).trans (card_filter_le _ _)
        unfold bonus
        split <;> omega
      · omega
    · have hn : ¬lower ≤ v%8192 := hl
      simp [hn,digit]


open OMA.S_oeis_a095811

def exceptions_list : List (ℕ × ℕ) :=
  [(3, 4075), (4, 7987), (6, 17803), (6, 19723),
     (7, 23083), (7, 27547), (7, 30067), (8, 35275),
     (10, 58507), (10, 58843), (12, 111763),
     (14, 106723), (14, 107083), (14, 111763), (14, 113107), (14, 126043),
     (16, 156643), (16, 159307), (16, 164803), (16, 166147),
     (18, 217627), (18, 222643), (20, 260947), (20, 274003), (20, 289963),
     (21, 301387), (24, 462883), (25, 462883),
     (27, 510547), (27, 517147), (27, 532123), (27, 546067), (28, 546067),
     (30, 598123), (30, 606523), (30, 615883), (30, 662803)]

private def okN (lo len t : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 =>
      if i+1 ≤ t then true else
      (lo+len ≤ vals.getD i 0+1 || (len==1 && exceptions_list.contains (i+1,lo))) &&
        okN lo len t i

private theorem okN_le {lo len t n m : ℕ} (hn : 1 ≤ n) (hl : lo ≤ m) (hu : m < lo+len)
    (hgt : vals.getD (n-1) 0 < m) (he : (n,m) ∉ exceptions_list) :
    ∀ q : ℕ, n ≤ q → okN lo len t q = true → n ≤ t := by
  intro q
  induction q with
  | zero => omega
  | succ q ih =>
    intro hq h
    rw [okN] at h
    split at h
    · omega
    · obtain ⟨hb,hr⟩ := Bool.and_eq_true_iff.mp h
      by_cases h : n ≤ q
      · exact ih h hr
      have hh : n=q+1 := by omega
      simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq,
        List.contains_iff_mem] at hb
      rcases hb with h|⟨h1,h2⟩
      · rw [show n-1=q by omega] at hgt
        omega
      · exact False.elim (he (by rwa [hh,show m=lo by omega]))

private def block (lo len k t fuel u : ℕ) : Bool :=
  let Z := field lo k + boost lo fuel 0 u + (4095-2*t)*ones len + 128*avoidRow lo
  let hi := ones len <<< 12
  (k ≤ 320) && (4*(2*k-1)^2 < lo) && (t ≤ 30) && okN lo len t 30 &&
    (Z &&& hi == hi)

private theorem block_le {lo len k t fuel u i : ℕ} (hi : i < len)
    (h4 : ¬4 ∣ lo+i) (h7 : (lo+i)%8≠7)
    (hk : k ≤ 320) (ht : t ≤ 30)
    (h : (field lo k + boost lo fuel 0 u + (4095-2*t)*ones len + 128*avoidRow lo) &&&
       (ones len <<< 12) == ones len <<< 12) :
    2*t < digit (field lo k) i + bonus (lo+i) (extraSet (lo+i)).card := by
  have H := check_guard hi h
  have ha (j : ℕ) : digit (field lo k + boost lo fuel 0 u) j =
      digit (field lo k) j + digit (boost lo fuel 0 u) j := by
    apply digit_add
    intro l _
    have := (boost_le lo fuel 0 u l).1
    have := field_bound lo l k hk
    omega
  have hb (j : ℕ) (hj : j < len) :
      digit ((4095-2*t)*ones len) j = 4095-2*t := by
    rw [digit_scale (fun l hl => (digit_ones (hl.trans_lt hj)).le) (by omega),digit_ones hj,mul_one]
  have hc (j : ℕ) (hj : j < len) :
      digit (field lo k + boost lo fuel 0 u + (4095-2*t)*ones len) j =
      digit (field lo k) j + digit (boost lo fuel 0 u) j + (4095-2*t) := by
    rw [digit_add,ha,hb j hj]
    intro l hl
    rw [ha,hb l (hl.trans_lt hj)]
    have := (boost_le lo fuel 0 u l).1
    have := field_bound lo l k hk
    omega
  have hd (j : ℕ) : digit (128*avoidRow lo) j = 128*digit (avoidRow lo) j :=
    digit_scale (fun l _ => avoid_le lo l) (by decide)
  rw [digit_add,hc i hi,hd,avoid_no h4 h7] at H
  · have := (boost_le lo fuel 0 u i).2.1
    omega
  · intro l hl
    rw [hc l (hl.trans_lt hi),hd]
    have := (boost_le lo fuel 0 u l).1
    have := field_bound lo l k hk
    have := avoid_le lo l
    omega

private def window (lo hi : ℕ) : Prop :=
  ∀ n m : ℕ, 1 ≤ n → n ≤ 30 → vals.getD (n-1) 0 < m → lo ≤ m → m < hi →
    ¬4 ∣ m → m%8 ≠ 7 → (forms (disc m)).ncard ≤ (if m%8=3 then 2 else 4)*n →
    (n,m) ∈ exceptions_list

private theorem block_sound {lo len k t fuel u : ℕ} (h : block lo len k t fuel u = true) :
    window lo (lo+len) := by
  intro n m hn hn30 hgt hl hu h4 h7 hcard
  by_contra he
  simp only [block,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hk,ha⟩,ht⟩,hb⟩,h⟩ := h
  have hnt := okN_le hn hl hu hgt he 30 hn30 hb
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hl
  have hgt := block_le (by omega : i < len) h4 h7 hk ht h
  obtain ⟨A,hA,hv⟩ := field_set lo i k hk (by
    intro a ha'
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 4
      (Nat.pow_le_pow_left (by omega : a ≤ 2*k-1) 2)) ha)
  have := reserve h4 h7 hcard A (fun a h => (hA a h).2)
  omega

private def batch (hi : ℕ) : ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | lo, [] => hi ≤ lo
  | lo, (len,k,t,fuel,u)::rest =>
      block lo len k t fuel u && batch hi (lo+len) rest

private theorem join_window {l m n : ℕ} (a : window l m) (b : window m n) : window l n := by
  intro i j h1 h2 h3 h4 h5
  by_cases h : j < m
  · exact a i j h1 h2 h3 h4 h
  · exact b i j h1 h2 h3 (by omega) h5

private theorem batch_sound {lo hi : ℕ} (L : List (ℕ × ℕ × ℕ × ℕ × ℕ))
    (h : batch hi lo L = true) : window lo hi := by
  induction L generalizing lo with
  | nil =>
    simp [batch] at h
    intro n m _ _ _ hl hu
    omega
  | cons x L ih =>
    obtain ⟨len,k,t,fuel,u⟩ := x
    rw [batch,Bool.and_eq_true] at h
    exact join_window (block_sound h.1) (ih h.2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem batches : window 428 4194305 := by
  have c0 : window 428 14885 := batch_sound
    [(57,5,1,10,62407581772946639289611798438611011517052266312577338474652132274639412092438813490078802120032325662490750777152923156813922661095981118256343548264456588246089761505293527570920409765003271),
      (192,6,1,14,5270230583601530097187489900845118927922737661796092001164903817504517398609896902409191778972007233362222496286029080043629040167446300313269830751251890493349099774797517086139966656402621629173800756502099097314594130560108745628175454671081949380621),
      (224,7,1,8,1698523946750380720042764937653104203498173787923461804315155010984877896962690444918484758679078411940847211707676248389217816170249081163400888340),
      (256,8,1,8,499723726142832513187998214822762715303650733980903312761023837191749739704730136225622848863234006061799362407292614901572538850615754736834986001),
      (288,9,1,6,137974382597353065409230501086471792860713704765311685928915121988138929817202795942098126927604927398205726245535757),
      (111,10,1,2,22286585365040961197271695365),
      (209,10,2,14,36185575931770895708261398843155245725406154796173672541540191639227672974336288643160458689858587035731648435954264975090023025876438696065924556146386136111414552991645723253007757791090733036965836396892024236743985196570083350694362867075730263855402462427742869382377641198281454270300162),
      (352,11,2,23,2525791167658841316606181907365967916225928146252122659339096566953009849160043079762067541255370716881797647416921469889310679336056748374565932245101157051012809515058469782181555146383091244905418043447509750736176406641697024922825509305405812668663087710220674986538712498048971109233522031758954789077337006749440675014903072836608488487234946615068228012848041390557437061037068170716443508467754546978804345636221764265943045775357494118785236992),
      (384,12,2,16,6926495140557701433069178156931205553180908701415497289095728528291499391883768608944557935011090784448419153239763789399130122689009030657133467557443860620456745924731596231025402531534178781273414347588988990733096195503974655481652776149270102840952096298499469603718578184),
      (416,13,2,11,343522655140568318295856111263443760626701159815389897443106701238778691675882372651368726681019529647072972098886894015555937944094122871817533450026154874030840141571485738814866482913280142668102988980318813129884822830554269823287328),
      (448,14,2,19,65062285554554421758233019053439249933004926223031412574570187914998996061837816141394103316811517915029698933440707469292897012955272144267984783505388785200027697540860273167902843478416863399255932377330323918317865436447905412333322331311306418381915369513514716475181351356523718742448392722653233920728650258934239653472891038171210343111908217027563704530653469835280201827237933),
      (399,15,2,9,1977705536659915236576982114768176953182176146906287080057337634057264367079689785109359973595197114572132949966676874351755624884681417029861395167031372300305),
      (81,15,3,5,676710688927464904045302658513692778874377397227262651312083818162385523959991726350120250754535095498336911374),
      (230,16,3,8,266997059098842142678851813688448849945780188176785253266795719757515602950548636358930930107752428353245554189610402199999462659604517),
      (1,16,2,1,56311501439647744),
      (281,16,3,15,3820843083824024532493568636413401460952214401351356099460769846493532222244847900042802857204961152430406486055064651960647928951286261215469351045730198953785757843248229937136419079594684175038093960424446053879761195878294752088272914831876196552952534331430989875009778374390470567060612143252083587183155737924387727683895297),
      (544,17,3,26,15823598544686271904660041243745491629676029161075607240902278580980086551864360990826637653176705208417760468149434715588757812432680156936409827604396786685975819556192699237999073862900496181731187104484155926858150281692958992271580578312953998858458622659783183504064483034753596302267120371618627111893391598076011809369859751361191780960170911648345846021220282813301736155076632943279145606446369368646670371314446938097095874822322061257231847839160374343959064435837153297930763677202168098505573360455135860241743789567093028450711257023153166431567908),
      (576,18,3,28,190943883520698917574832325758539145479760393590890282954594715375541501635721122038606126384433359037258537856317141391341957699949905590851167279119194409775054953359240553125999825528348181589366706232813807932585035221973934498862121687107656744371524668149484412933517093224581327840921023098307203622457451960180276287442746773578142278229434009821319652969334671425946976584656626977803226171016363483835145759635435283817293361638616695717284938545137874548105050794313543220334070809588776083264889212156044027328396004710882854857786016520090885454473095066528060612860028274376340737380974004386912695820936090763281),
      (608,19,3,16,229086303717361027824077839902642137257253957639429340530951455380508902046057809796373922934672578370021381910889256919711954610598159620064606773108174762472531019585448764134588775399379324865943125506414763955591385111202872097322595381711760687119997479858597151080300600223187783925761),
      (223,20,3,7,87839373861132098901964954077005405068316597778597763201266040181258670058072428326397788836941669237656446386350541783052),
      (417,20,4,36,61343567923820142345744842744948371983892116210291784395697280735184105338478191457960945839020507889383523505045655173974361780438856679704490730855638717848673877585620160794438090842192973072585189254617618335365076236852939661557328932194728029624871854654317427742104441120742486418818571173831660095246062409953471795611229344905176476328983627610102132821359432349084671320619791656501976166788361948541777978665804174782693979454922085040459972222746664684362381315593458715474291720179343419840426687056334923193521406649703265046317656898496062242098180042714030366289558986025189938960343081686820588871719860357310601994427354732053921248856639038541028370254304130440834660454584602990656037696189151011927727927640702933747295268810370873475427348097215790117085620484609690369656980751557172242961516255030041436380217354),
      (672,21,4,42,89171522575591943136119931633673695376357776712594854207314671933352769025253102888519771079582412005226097598970902242208684500138484684677240254577021134949323541233208860958002095339332664861993775829185885227954756109374385902217807714826191869363351726977699005781114230703605902036784921318575627044856508386738284240794778533144249218599259433600615463062188985161836529811131786066712770144148056732084110662671074000752692737385427492666684453455080235298555226987569457781382547998527769147838649761127634802495829170233079596570647603068308650185798397407414678444435901521539981959817575026142463896303938162451368298399342660891911314025686663000778706454007069533266215603088200667610748036630657727786827008268041658189242849373196700318005778963448516360557148370239784205859317354054754884663318059514003599074730240153946366116136206187829574208573461951397460631308711043250438114841110234069656397961958167706313675670680870280758325024097578066768314385),
      (590,22,4,18,324404829709110298421649291870925873022849119605904141947709242619203559209735046728698959629771408721759641204793494488709975088451739978852471213061714289402434375502487565549512773590372566382431178501993185151828518561260479594696596143852647864321444630812719433810393430498803577906434171308653775864141671846330011850580986341964315184296992030956489204508414164653176835700899761677900705708571184684010615889933),
      (1,22,3,1,25242116096),
      (113,22,4,2,571406315819282388593056551656767502),
      (736,23,4,31,2634522297306645282788225531786887174971925309964940956882963751093445718045900134409020719638609933646281454845494982312919758039575844166257592064660261302415422803836892880907302873202087425567396520899311155384806577870726491795114332617859415149543635629839357772251632548433609540681204169095343403825293491040164940313074771410930938076482187832778050301744598132408489924126752936952302711873265748332869404732722459620839819994495470087659308044800493125082147322593814661679904241241762651602308828828978264285732365165677578949775557675966642882084521117466874287281064890718620604998107303072628134152883299530018922238729855381156396527562724709327747205872538384693517121931977219313788511600661),
      (768,24,4,16,95944995273950713859652055329644575555413451882314076468898284323717229366381778438753458367929869599515113803354555934729681293513443541777749219379486457520325572937148907734438548849393952514303115703937820697714286910709360641692524253697209911775666100329662968270242270532563799645938064852278111963979230959009177334073665460315428680441561096),
      (800,25,4,15,201639664432816612041461439687920568102002339921022636756727923879476194909765736631704797511753842800426404457558873169619134949322561120583835544200087104288589939564601295063363982498023571273281211785442642750603970572011868348163382077237115624451887785876850032290982124856636576184194066617146161924878398032448136807718312391974842294285),
      (832,26,4,13,10313726107193372200591190945052732728713841552569045488222997596906535760008211913595266925054385114526153196644771708002918948539778529236569601972976469531433912167103408086641800449606372786596864978171375965663282509537913958331855110122906700503610030211517501500812754272713899025549356164346444819766198325),
      (864,27,4,14,381964952560354699783984567432394498439562289547680546352175944981623554980065440927052018097096338978592320559077856501807723376069688019274385242671080155494670035387676705891058801477137767875504067809076319702618285449792938141100299990724501203718174502259105197534041547473699075676092470689857),
      (896,28,4,13,39766412755457189219184071065713745948956423519553985998705601132250618183890905188056152663492325394743007308539580244708806190127876134209028600689279624240988613704223940049377896709122943446882318109198252096835674216043658348037087511360825247438081801471811108546255556682672842106691456639752060615247544484),
      (847,29,4,12,657448787282419050709093458596989516544273966478586581764687430896650896067399760768398503396901708710514443689421002037252149227993964769927512753055767576342240933764091907344522414028238593772414608306218710089781),
      (81,29,5,2,16261350202899281790834138105532359237902676803622),
      (960,30,5,23,1014860946040018791653358538291330516863151838638402404209609083126433505020340731984911413211931812585198856514311865016263049438814872793968907684269037090894765519434260807155517199447901037220244988733991678281653169926844359212426742519184973720542518060488370840082500182570365994217831309896728339765258294497941744613107880423634208408878478518399150805706667188360756978903448784122752129840519617305541289567498867691487871903265617836138154323221305600243797520787348789188017640690545156549565357244453)] (by decide +kernel)
  have c1 : window 14885 35276 := batch_sound
    [(992,31,5,18,3999333911110256113124297661289133918782091872618664276124980400521842960800402059098323193019619401491202645269881092866696129305101210942233322465908013369036702300665515727901040707939597496711832279515332524457081712899268335878234900909103281730020609244657167511568306933143865660099240501867042104989227791002200231438789717635915873143833118739288174102608537112257427098054826490965577721752955547149616171461150507345248886169567785834288005140),
      (127,32,5,2,165950494544483955936010977400),
      (897,32,6,36,2458897689310802927123692242777978131268609467413524104700892646648057951700042243730183378168719015394556682334105536451123729986047490964015932270760407463910845945212926409603113311512049975414603031756492942453115502635768078800097158876711245401939134282914122079397571393880335172032938299906176009952492397593691590517053450445963820466127073865078884119829513076568708910278422998131795268364781241060266595725661705418373861131605174665785115539999102605749104107277296360364453902357173252759331710712217271853807288175693978103396351392051653769808582687428207719902607583067709704964038056420469035709617194673339979101823700449518719851927077158182325373954259944209221740405833961715420134811319100124385699342262577143619872253458806863036718863188246864210710960367589279590470043761761277114667645655448606274648653516516921568923650577493296627219061307209317085052157965),
      (902,33,6,38,2973108651274088260628345062262258692951705523468083745728630897492870058539749456683211814921805419705965443627455346622254483026965724620732769886955920469095990928565095555181394671650665434027598379265631116264674049433447084648237497236267274972628188292468800011033152903401998529036658071558921511980987974742844317545049318830003158588705165354073144477332384028658495419530179135983125642794466207885230548245486889382330905038492496110423864535930171825533317801111672764073631319283370557973950134854666001420617758596627702173709760807905644497342579854997565330987945738875587735556672035763258704835448106484804320919399091721187802123534421127739212725923860878215315520417741975839647421568897751142352314834829863085446653016893985897908103079568749601486263248115961296379097543510392567091128028171807485214267049455392566726560585295702213451344850110320571496012009761919833686891885230096388),
      (1,33,5,1,35979534336),
      (153,33,6,4,440071420408143140867847586152793230467168254404711500192923215103056736964175081123540942882),
      (1088,34,6,26,14201035570748055593002502419813546010050979745168117328066895965270779760858061678410945130861644532549992386319479412965255666076935615108328739808096402597501533841806529293587248625624387891947422953031277405029610232784869015233344489779753386291027679581270093220652439490875115951151381173410510511280012704556664604944992524656049268194976742061288695644203446034661579841920789186320375647376689654030709281606448485797549496118189598661880397819676718672324944650134587774114949253682668669047405311176569295083144932966434968485923166545768036592306885803782319652569890821),
      (678,35,6,19,29817487369479350707913370877833368129439573834950689097573597827170208018601588213233417059605163271830767576650160122596213279648218599197131765409670490182318017401102984192163293086748415890873385232916229657025564894636193025184823511255827881029107003130668336138563029307045345800630357489575749800201976388965548016620887003235463615223740125449772796076571952529731035624082771177157520987226840073540143562571730899234223203921558277726154411891188183360298948225416974164512054086249781918187525),
      (1,35,5,0,0),
      (441,35,6,16,3479781509148244434813467931394645889615521558987331649259863352465713911530055296353089713765988025393479380369832366733148893005521620744353371447644444366411686911583466096630223306551198728975391662481991257191388804623120784387229480116672201864767626107692289258937184682170319017405869736588578068190972113758813232947362619545082594557550173818079078817802),
      (1152,36,6,20,12467235878288554195708529121809933428882907336034177171658297124009671136112473374341403540393215825237280340631807483668707977937340895902283851911171422125781832244750568178442182890886976545472801195011831374738501403614797768745502138474250710133334708614633265221102617139582374577885516756381236289878363008583905493014544581214193482927801817544499156790321831489367625444380504119521336048716490433150922834108110166027291387210715020210147455308519796032722414900145191266876205223356527331016568482373328933),
      (231,37,6,6,113416666257533592775355894630644796945590710668629464904087307701584494815886383452150803180129246252376681582579608293196329840931782712),
      (953,37,7,31,227589854049714865920791173340289806110723015358619347687644501629566887039034795686928201885225076973255353941203506654592480750275908028691080097575896857186457257678455035932526195189839973634496027166837670879974756209417247640186014000277348524183157818237751388724570875579074563804007438971640793637511989438417460690014091705778782295458295774971884719567052026985507916655459660658661466274976436665975159634322027623080272531606811021257513869490319519283599593853592294949908536887951190343488635811715700677425700769489879156754598423211689169408475984804070879878098106649328277922908551370383089874762436890629440095840198591002637906650556676677184361748429280750866398370786746177749530041430714105858),
      (582,38,7,21,455561787975840677421619328017103776015458647683288055431167949662933760221804199552481981224887231238355170160894440308435007335110639279530427152829409025738254126014341109064760046587738791945748230888195849397130109631893129498730116267308566305525776178824559813303159165963488291064926009738297318588638471720790970901904694258629833956260283731076693031222230962823328505090538740748028380975659997821329537847630289246476097092722074917204426815592734572197213737329945129688594882089294006044057956080515172099560496917686145512914980),
      (1,38,6,1,42431422464),
      (633,38,7,20,723129978264339794052241101394757875193550505788582181438029789367444971892799176683754633481874422061391244797209924185270675264772414588828637603317816369189252823231429050638557556979623251981197189715614571965808969396254456789714502734000702978162814752892072408405187857035274321718328514599529769269780459629083461048120636991996433533346740647362230701413958120184703249161810387973955759044840047153456189592923059515900043420523700138567662833792232425271127475538868423008077326332283386465061978507588919024500123901983),
      (1248,39,7,40,102914980765366256932985953374695348989251798595000777899024840787665612829639475666687235678793485621913228950593275925945562145241343292812828964602943444427125184993629813543206862949509883311322030887593980275219843567311159330164584402078766963910416616286557677245721314622910875142308126591481613351123372085634739523318835545034336763195114508610800753560953525051521417102058370271651503357464750412500104524821453728146410328943184683201747552295349041890672296880134343137779396412365562348371096852594115547727120689515256675491806414042860580013020830140262847653982794258373095442972338667811414263030198490016429693312223035568617034399819574518016745141602886344752328113056934175389491272904411104559914643992819574785285982383204767158232120285913817978090247518476271083384561932303319514461084039649928946086225814600884012493556238455628807682919963696497532609392137496965669898861209760979781713359785959460816650101737612637178740860595022838462387511690127514898615859073511406430154713899579295296143692408766880352890557062222846187353677576825599721841016391410752401951793494605892970170737005208181957086803257492867924834338546555285438472),
      (1280,40,7,24,3184546105999647861332089854725684971490671669920098434028544805289943629180259145827430325380734140508516387867308251568362965337225198997044134932377600278934899641411751241655345884341940314960841877897915981108825720946536306709442623108560184585933890372043018427253875903364364783123235714036340305250969280807792370650938462902971121453588487826232296696490735385231626893249554892172659892365910757344885254628262786890956473956158451027403196392906783308128505352121682232138275817032845694885485540396250485923215115719524634248786720359219208),
      (1302,41,7,22,6179266093243005847795459736717650446448707095200368590934925365041992114304400084760100901272660718617063516748494175694435194950500836245869591867809934222361061139138985504221960559757029785989594308814865335553820042528711533088554558838140766767975980358736745506526342019642100092276968981786576192395985228720226374852814133600318198357198687135717802648620712611930688319136563834264860114809568716581297844407015138833251760036608564665882039345781838654373953784738566973306634742227995363823238458771606370805419440138033804655785728820799130691018013954718138201843482793335288114292381413741568080451018172137521200),
      (1,41,6,0,0),
      (9,41,7,0,0),
      (1344,42,7,19,145200007894604050982903269620937455869783386644117711958810080694611997813118589489048654513156150780783479295067041556102523066685825891722737845042656523773634259916033320863901629317075541694022078377232386709870251574825392462008728278050494925009036338993843934811437340980648533771166026355904023610877472909691052513804437794370899717817909904128841202863903320644520749813505328619730853991641600060559785107999661578810768722523266707118118900373986048379823128919965776),
      (1166,43,7,15,261195556638654824326321383258360060159123057336536228828471707505082160230020557853014457403800123635225216407102107576141016206201740867170096473420815774408178896610242540612940200288971517747953302291512407530589620109650815928903728312952840012317560920940992775201144915654436268867934589367636113062586123975963179192036945138897268988917187508962181823941985730576),
      (1,43,6,0,0),
      (209,43,7,4,751711641411122439965838797809054944463017724081311923443318091075993075389812280299224260955083793900433917777211326493),
      (1408,44,7,18,819666255332755002194550891953918296009831485881555803038587488757269732624455010907101377682524895161749939369410710220137845383077160006815556414396620534906373339109532240775223857039817112644246186272530613808749535509975374040632930299860893496546383038585527365492799604164357499893628123524574667637009093327564347068319867674144679524174174802486841495495889540458217956211831934079384501608404577909993659266556296988694858971760213617555814375425592858683389852632704817840133),
      (1440,45,7,17,8578664512112519067547395154093467081713274793008882738429467225974093148779234915929084770989737832327162281742285912461709600956455226666071370637283873311429897043220530439010041035957200235847260880225809390339526739510220982708515203050168891479405124975699190585809267138673551466112799994228178434303989289630075254980815480418166867437387583959941617805024392815226677903421),
      (1359,46,7,16,43894710112679307678629042096215474591068662189757905522659569112858357328143467661577762194849411475458837461593956356886714170513081351169448996121822369924536451962205839646976984107429818391402764545739500655252519505364529591672895293295237509143764826446820846600729071759626942606833157453259132285413337296996140227725830604424885301286648149443469767916334129343376841704144130742206825291312869994648277757483867573791202986882261014),
      (113,46,8,2,14800116086696476757703724369319741860132823253086),
      (678,47,8,19,165556925408467007946664279448477687220164350957971021147540693440919967776459403461313072376980338581525994629503914356909861634606565480119262039751856815795085350937594729224084868964646425939746785971559463196334083941929125229105102549583652279701733218412134726925491674397206814835554159061780211941444051992411527843291490611070245117400624594633739237962576103314030578928663804669681594483314424625543680811997058074011685550521043459322694058909774),
      (1,47,7,1,3844094200411485859008687144960)] (by decide +kernel)
  have c2 : window 35276 75077 := batch_sound
    [(825,47,8,16,118749667432279424531511662516138571372328975176394643034294445998902993850317958856221019680821660856145496876065809699502926654569285569644285896088002549518684074425245228055158762049749558012421566820052611664186377120873326726295285822468030645795048893377908308319501792536936998335832781136965305356633831465763756327293711618608081311947263086570789157876061445743491505551948509931021857792301935411222),
      (1536,48,8,29,136591212858290155658756323474924024644860024678345208823975884499749413359584584665524974721110992898458970468896219141862152688324935239775126459893161716336823727306984091771982962256330881764451472885079353021820404686314720613191229413425701963291490167593470393352094965980056685609311438344473180304043875176438255494623923010695865361939181766723650100511510034696247616826764023864993462317980135047301733875013013058184802455387697983992921166122644756879738451161050089436848954841674470994931787042153152049335396755304804372430805321915064231903627879568561853108369180172102678971244260766079268301492023092132606656005935829203608611054953709612),
      (1568,49,8,30,3993829276468151574474536934339617315769702100641101703675015012609516058539574802707258225357184257130684890143947344811064540631852708064722087197446634401821546792592665464717547640333814278410179890010063598274356308775392964966428333234587839759163666754545678928718632905957386401824791465509075268891970103561883282668955159182833472476477285008651168078361843741358272143023120512904552710140145490168144372539889809088054115080451198747873140032618192226328072043802392324206461391717145645109241783551136739663068141299936378927042438874735446991114764128480099890977622410118679948055880372028457819589022268151659679233019655040022867701605082688459715158153080377469105607954247420850906670357804288065549),
      (1600,50,8,29,12392934890782877225651767794889604700136603067735086511029663375238074675788431382835536570285488263529717054517413347683875245490856729000515598998470484715710674286282247662767624834126241732768774846002629083070030324290328081347105738515702492251196569918454715548614082123833991292244693299249500494959887534410278246682592025285734489925989303224353323834050716402160919161191005374248348952824122820544342349577902680748717231625344665132750370114219402601497142440579152496898392770959441073558553355754399567939593164356833741567407164917461177011087552243063166728046838870073366938754027416515589218013179332294872469032125551056177433218819935514558960140933611904627599132758101366707794898706673747968901491045671422006522626820888851069912565892741204188845853300523025),
      (1632,51,8,15,6063865114823774254710685296336551830171116616383255524570758908293372632090708749944706547901123146796404764983191574936847042487545711277481671787293493814931398822707915182921149905801266407090212184353202812857949867387198282108679147194903870796170054412558702955962718706192104983284602816427055321298820262773038284144023917987151620205255548289909763096676),
      (1664,52,8,19,745629338848582412970107530168008702692860377979251463766504636132345559707889693966604860511392558835895227577649226187260762281154422677944228610553164707149733034160929998333361265875704372147403274457560429174235770505000323632101843291475894745951115647506838375599724809039559386817397701891904548225271607022163290464795606085410209082835641353018298076719418552437705674631512395901677643043163229862087661245331313288457808164206127152049255238861356469379712976512313114779796),
      (1696,53,8,9,1336146718351022185274855541505185822939680954980381932267917302399681736228611493958236028965440805359840634712082551195834860956665189114518873055683833070629340109451435200666138724004399757688832117330478170133),
      (1728,54,8,11,76769334953334240584261735042154041202433519745695466809778654282078793759607008619290367419464567605109245958503774232793814395398266166137410984010733634872086160949849720749053332035892788675070411887276411797492411436312340068768487088082634667869069904721189483439796095044991665840174),
      (903,55,8,2,4933638679543417937418612673795297630459004485940),
      (857,55,9,9,1546836519346030704368251020830256795165954054878536240476673399610458826646233457510789323134272899057510133231388622310426530524281875941724147956425221074208059216219223909676650419704643946005784931303050042793300050021928915519737308330728351088654),
      (1792,56,9,18,59818759055114323136641890340522339698211377291041466748527399980590686465676053385816961087450166066831876642839410156551959083923087482358068398068043298263150238230589456206441015303969570965414790930557461231041357908760209819312712131453836859899654632097542453116334652422405080966334481770609810998761838454515618967003302967603239177656039887624051348962346174522928816290274551450243054204678881129639803295568698557253941075657001),
      (1824,57,9,12,2235341603490534930507537460105144475145388465085362829925908265608144503439569508978296616935675331261305785390116362799689580605354008787609556013634992170295614254584069651438170941017750491020115874677758353513624079313159693171535606733000106695250179302037214926143214061120379042798788876),
      (1856,58,9,10,11368388907700146236696130323524186096136720759493928124806034601676295754342229081835980022280285965733691169319061297962885080871955924556234862491198565616000871494242957912117133424960958756329805206079078685906020121236077457085899998482740223863380051010268259357686533617109268660314282950753),
      (7,59,9,0,0),
      (1881,59,10,25,2490986520875620402464657466530522774718094711749546526862716932074281599395949288518086633289649936207892315720968681893897547974886220634328869422399206672519950986632974990575063930015205873339428943340130307751129445915191138857558571819021610948182880028138203478770241789105643889617214848417476678473923856857531231119099901801626015008521984110495329333866546537987063973049379425022266476375198688223881609805103053583503581823223921863442401980542258812449272414432446013540687967133246531521515636132288323082236118836982846642474281693173831119232389791786538207075356649112503609511994439717273263250882032136944946427046289564157358873539160081186857),
      (1862,60,10,38,44474736323070527405160983421393428132507203922432416158644921314983318863085657321444447224097440790328941803793703322597583976537860142282856172499746568672467364287823679871622778906688374719050246692964574251274067207243135042346482518788693733486753956598081946240834632482874462922812154230215873565625943926717915164542134450815496386167130026950860535339432626806066850009957863241062127749672868564003262848056389107817198607520148462662956215091292217649465535611180492471665586054796535220362528584582764654300549747416843273767814994819797578583188331153633560375632678490054203138760262568009804880804072785769756382441007395647415390461503999124735790087371319640629890011353788935991489986756850265694628642700408651025975400362025358274402463663924090236307353252468716321864100931414878005516807078698168392343697569210799179016519916063052965200455888730563645156076514476122796813052831631566952304158922573546072507001298779528175895617769998248469547955815977511248914852573171075879217983798307655827473),
      (1,60,9,0,0),
      (57,60,10,1,191436004424433666),
      (278,61,10,4,2581026325730364365072055500374003765961610714958662725654549785317179507600979727741575707848521289842713),
      (1,61,9,0,0),
      (1673,61,10,21,7342743094450094388473368596229589211421762186037144437458440044265036950240675944808328740368059496043456239363597398805582243769006109473196992677796696085095266232676315922350465814707505208033628633492042802044678558959475344176635250925790814020205824568786499219944457623405700408524639619740323133309465475482925370099475621117252971615619766110903129366197517826679038287264167644822759672260332169780078001505549093303956476482028948375755564055810092630662437443153536679533417872585028343121302215586242707098487809134061748163174469370658242423649460942137770580359807074),
      (1984,62,10,26,1198250151034051373409852006212766100027050831042086373322257247978171850012158096419172510202269817464897634020690146503845388985325410900611603915465632159400994818835895101825028222823029328348542995333285960625074935577222238143476433453425340391019673662707776131177869398342665291495578261298635134926301313738419361015998963010160831567330203875819807421028258381649737565212868731343328861510228005688717357278469402665724674878763620306405104827577896373112082773903068353739499881641979479171675794033852718880930821330968451301276131678288956230470563285201103963187139273216321605710489390650921100319870729153305542208393873376696687052637090629939650067565100616301553619075408723646666093532779190190297982620338463970051605849095326036644249747476),
      (2016,63,10,24,4873332708366353296485090942768119877189899101797863496212864149084723457209134799290082380010749938979437508779325894544009570552001877767264479155245143899410834581361449318937234246211091772333441330357513856871233227557875366053424702853168300759585418157048091502115823934835277445881947368141578957064108649757273249062577315354097328998488750202183731415987313793946388522107384753165264024542031479957025742421343149739581653478050490414118956768774964963371531523925046909205114896725675146252730924267285845579046343415925480727751783930691748),
      (2048,64,10,23,9308832174989738540018183217086402751716466255298472286046979521295980381797916656588022921856147419450202243413243800996069851778326657361035046316369790167910862340968525930981154201864968204600325942352443415148420967012278381190093841558523176269774792902413910657596199739641591300420285293729423215350335235210461245222111025362755666322944165694117790279647195816496707007632104040723322176831416099802110362833824948425929865740672496532823473936482071556096404336879574763040900308750778341231542903783673666342084466581332524445208828324052963116871271595679239397537989877217704805444493358998294039623680080),
      (2080,65,10,21,3490973477326444772120525326941082814389258523707591467187142862065898825714308559886345787735286157236309658921914872506408359715864721670189649464070739149224924369513897580178439793937651503625330915414261497843879126225371300814864163410790772029073865622603850018910469909336000834674863361548039841812371370333325209464010676641856691637267607776340108779779681938305112123778927173228691971707260252564306518868382039813050790325386752466592931485216634164570357518497210187809),
      (2112,66,10,13,10255466293048635913689705254610693939446409827012265098678215176969170564919991830870273869586485230504466437494068039634283182829898583633320492485471645188798085779455415765218625995245750723936012771866516039396976229171051451675465584341696251779056245477526224904),
      (2144,67,10,10,10896237088433693590698099353164687199125146296514969563120881370672701755836187671460889301994435943993130627446799518858634073651699782314185484913911110062686847305905507267959581527320652001911245232967877408490783663296009109577792347405465053277524806883885364),
      (2176,68,10,12,692142442660955796910419732273256611088282974431214991023289398426851129351052070651791420597278820527298365377060387156305280090659369078818525532882315575317274155925334886081747557227199455496574130846034620656735985451626437920985310472933651924715540478665983010814679938339183829677950127014798531295214812488818720)] (by decide +kernel)
  have c3 : window 75077 122501 := batch_sound
    [(2208,69,10,10,29916923341470707976024248141819973647836547484099420587463897855124577816295114732903201369056303827124630127287707126711510061379111678875607712416334363393110677754918187853452541739957493631981604024551117614383008469232955501662492650515342535867471728744530780103455555640),
      (2240,70,10,7,7723349021583224445816156761368618953458379628236262572553282053119928400782324737698951531919302382314315857821574693250227587659748027470199340416030112680563046358241405944440619203863027670970642130353497799015866881197752357),
      (2272,71,10,5,2813662479456676218984935440586893850107329584663208605886321766768988273589493663765770991578355022717113),
      (2304,72,10,7,9554917765128413965578951459261150572738328778508656643971867280520754139519358876472043194826133821821965837225593440099993539569441049542609850188929907177351763493745),
      (1407,73,10,7,22815436470984057503063367758611881935604389612171377625760536153097388667468155817317331728547259713473849471127918487537634529476193178148434857651827792454480099639727308422566372430917251367599915069),
      (929,73,11,3,127269934416759822916077956388656450717540781698472957309779756229285),
      (2368,74,11,10,122260691169009273117508643736057428745442222214524175155038337435236479901965269718434918683891831793880486334211903138230524947258587919371224111600318357096386938213864380148401919150476381985322408587575577422192196929759054697200110720452581442599964060489697117810084639325985154200934077874378812464070776),
      (1983,75,11,12,9564965436715509476937592779558812086228356296753697479052114720908193235061847619074801793424818469405323565527637172075372858505126790995320328389211794359967801142850974250078702202267365765015091394643791707053530805072029714003651833779874729006481505),
      (417,75,12,3,2683612545514769224062601511840026953652146254239864539995759535723145798738788414),
      (2432,76,12,16,306829008463719720977119268833690681108366648485482831693030233485894944631586795584066187096213455067762700746831893193689856518812379517572487495748936246175546700212944200330379755235810820162336195820178858707991197687111405332126802883343648682881709202123822553383563720491996277428373866891009880061195820852110966884131325518920142681636065110507379852715923534466500763079688761036560525463468528580704632960),
      (2464,77,12,16,18377519185707654962834471662742231934364695549154472453637248180306488876372071224389002720481566342592813978490133048244108231185022344306838663651896000357090600612574138811577860404814917358396580801654968891594073435993138923579376627136672579695716456763890159100811992869169767771259805907762150344353598083721453780321270693139897817983881637510615734698883552299426095457118423017666813815731822139588922066997203715400958791458504812),
      (2496,78,12,20,2753165971562190384011610686908792649243473980397574449286686775423165407720716310109787134519313144536398758346406198185919276971343610157106856832004479970471267514891540582547437577694779850434577176072734403390867117843270885568203546798281039073602532749670804731413600603908333399987006656142794427136992743538557421569900025312647558593350364801212879962074592178135092443089142446735182453963919863262100556763370808521211603953688142669991179033889301556291620092134989609152804292946432395895881605182),
      (2528,79,12,17,6854576289040183659004127946515334686919675747817140512460184618197714731327019820594592044597459189737198384793080245383294218046695829716786603508133200016808521488897495907881300885907518209902727994013106925727221409516302542614710919179309215502188823137815542745333821194131022507111725689695144475619857433389414028280899503922868803068918397034058855643250909174079528),
      (2263,80,12,8,86941030944676753893542326701977794451556428816839164984706891726901492108522507761179795363181177941005280008195297368876567865712057795037136059303243662277891385978280256319551485336981671656698373824165086249284161932782691451488),
      (297,80,14,7,15147263634241678799255755054980243381381376796435285717514793011460604614721234896485375141018704467078712024992360469034368649423006375549590484548095451792240406612034085431128276255125008481471056899122806430688774529456445628193488923750961572063742426538180934258180170),
      (2592,81,14,60,26324229655021684947529160439906025364909781702168371883726873389774410521704982044009141147583367341345368166714622545736036225617986748978103605951830946273847468473149135337898516507317675977027287873881533639850114580036455131325850829496728825631346450987858132215029828701541511006567069516767327752835755617851759143791513009909196131682663597612961913354698181781629884849329826704836589284469003884493887789242586641294806058304314746495689827203966271340571244454057315609140509181596648679264607360193266928213676599303817050429680733719412461384278258334749482832558820250337335177380818438152920175330167076372162383996142684618131699707709999243977959914104449949045096480276547132155210124955311811380156399585944841683346690034493137300837442901713511726891080195403679113126312277869202124518968290256963110973892445726324332625557050347405220623495432715392753341192203938369740266346035363867111499533721035363435655235892698574029475474974805604118431195243959169866751588933300208633513200550092692770742836535610666264629596861687009685376702612038286174789506689517782867353666700699538581461186468830018152514387240449107931837850877150168607809763773563540292913510180317621030143920249728296876119658139576405090205120801405090777295741286177222940742902711154486251169338986681025798891147037638011102784553521207683507782958684694449107896670318921455181590266405698246066249210335099067040745114659849136221178093575295840360492281216299457220436376782900757203450378948632597497393068882591688795131596897356987881901920538693991604912460695208592269137473431954507266740449095207709141211742625100094757203820288326017377065466730733542836795893220816655472795261883959272752022581422120544711766213062696133093400153452053121003609307625748900472254205333983402865997239419927590637095447332461300265078035028620849492935476644652172674603117475083491564293705701833326386355287923289714073365587476019130855473654687793925185019322847649049657436),
      (446,82,14,3,8960016497649063036497212942498913963235436828485188832339464106688160388458778131756771390376656404589345144707295019061),
      (1,82,12,1,89696509952),
      (359,82,14,4,86157467288788701510849150855963879993699753233910329672071500060214604685918221),
      (1,82,12,0,0),
      (1817,82,14,25,3632471966196787365386542594643524692278966140417471988659390131765123173607948914995496394426515994363240651505776925484834239762586226523743607880346389955555385191052068070743479710092343251603946523286416029724860670979947465626730272424726522505238586032126388082453056114517832628490347476951655205535355090655666617163910848060404995341011397972706893514908402133983988958497649591315899625687522473763351339104720911059118434291867133041039549123413151092635749042350916131886514855186009354977003099865197651434772545605083399559314790073560076029469156198228608660559407771813079118386115627425158824284256248979942818495073182085538826612308442237588996016899781809119415524655832633278585109139735489445968514337921424816762085403298641215368848228510),
      (2656,83,14,47,2804910932323428007154503318496192563995993876666408529813904419403499728994770629284917236058537112988301562491030078029370269342246286392880076957172934661453336190245023368903084039045027112640736522902046957729082033219393355206187048054166184246133694580986534259680426627741784239702697234163625478858882122241844033664936735297633135901239483480780477680169123232963549815211784915073083670329329713040116855341373274560252145943635662072437088975393837839611050835611477875309187639111215127350674343266410660334386599309857929355056079882114055827548972492234350467972314489701218757911421722708616878890107186223458773394702761341210122919019255930390702696349950982186946098970172154675081227639944034662295742891633046619030720775253619128550833234346165522021086593559210007271212604408184428898393675784152391953259117653762082909828290046675596787380603583325187421370146296891891752041794966653526741969454817508050196015521002852695519761225376913988148018037421506598304860892788768335072884499000503616951573908123597934537502470602325929809730418878385682534980515902062670745738242761964751722546897675343108506762705351339543233275406236987361722446443536470280643271534213175422405425022669364488093387620807315904765571209830432147980604333665449122463993782945104221723705385),
      (206,84,14,5,724717486393310645209203110297312248213548644802316945913200399294784091992397128311357801841020427187754454603529652322220581912519842156998520972865073594940808284214832215076684667949285635614669472310939087321399341022778535705495659427302246915474776080),
      (1,84,11,0,0),
      (1343,84,14,9,7857552926991892943090606514249743825621991201922605936835977482201566479623548087693792455696458868016626291041125226070627051057567130801032586591271258543032837198945617882099379232169049855139606598858000112979577161273715382855636476250744256050939764435860711127822257044932197525078380902729798324653659768580002010439752900978098312331269),
      (1,84,13,1,92916162560),
      (1137,84,14,15,54884282340922926556939442745923499694781441324066324826073714098260200271329716977575804476292962835875439298527518432613804985238646474629864694173600770830149838658077847959686629024044856973098161806170031588307123035319267423892359686853567989659092385409587721118158488182996431995440105947406670670660448241837790783053921094262570939518796462173944217260541780297116092463355073289216700476425861737036829408541992009307813341234157064100690322276401),
      (2720,85,14,27,1008522401328735480757027083145928115003852205024435833012888295905774466087777364804433287343294041815937189974874112660426301830564851801013490713230970950271026754150662249031293785541994060321820413615899572367674487019959259052176471262065353885518339736647503050045656988069840355046106979727867191748882952794398083724793544216956489126754647728739307428552032765788130289980287328813210307782584048072720217199127844385572190130913705389008749025025365955577887044112839310336026705544147639161082317275874378185685196927773394181708483756650435920738128562586497883517480941633803017931530624019946054758654801109735106440446022115406962787263986427459381619106520096550135595861261332949269984951460043967434677983986788591727558791012887619643458136018308227041699673708478362762153759900946017870265082224542898378913882158),
      (2752,86,14,26,6513537145430922862566866620460249105478814328578895572818931539990636346478468064853694368687018053820525531485224793474703150906113577121911478633673201635657461093719240208633927026134115913735772821124668535994360349618710374840653127414232772884627939488100848827063629118764557181758497549908685238772591650326259157184122205778291974721639991254998498118301941805497521744241029409526629167767649186036470701334983557101490057453329064930772976793327366065826378387924586042232517695972883742619901710548211940995798528531555091716960250351257842006813124687811296539750358111545358833679256486237026018636340089993624064196079038534707950109519243496287515267362164737207231959011971390214048208868124486767562551152821394435157711170893752339719245295691782061950598127678),
      (2784,87,14,20,52299858442261878557913489137727934938317571700014024703715436350141088479802148065314556668819324711367035959182358403292773875731093246431979607047806681514107871803594248430743054690883279172327766782697840706058321869889296455316045107767574998839111261721229144132579836911500228133445324172337433011112726433522109844516207255184893634300867896549262891094570757852025754168304540338301341104055137964771946333910572650862561641367048741394707001840671500479742235063629907729056484321041152683136475581785781496217676)] (by decide +kernel)
  have c4 : window 122501 168101 := batch_sound
    [(2816,88,14,22,5327335329259782200923473555837473429739007424907587766775698383209060281633314518434234289547818857556988527976980308760368508368632976866097779644723268216578040020045904400154778163121184187837719276466956155019334743971842879100223849002650038953966510974006545478763823396589443678977378935938608159849035846749320990045839756335446746799534003812695643484476427072692462972122601529389272575585146782210889829015614849353509699609835984680584796856919573191553749014218310787213311036334952652400698713141909027063434486559309256418551961673237384942346796622074258866588671675342507522288614060377979867882297559994979749505797449637763689576593981118726457725701866747701330214941),
      (726,89,14,6,144803123476414510365348773478710188410418436282494085567509202251031110694429154578903171751462562707153542080618217166514839336547222962468743721063739610581845694488723200973291149034655336782447639047485124655590206929966792785),
      (1,89,13,1,97204314112),
      (2121,89,14,12,398185307915180615034455842331700764216381635586742067667563471618860721353868918359744074609621263878407875654421327258778762605019112442909130046673237488640625861423812494628199081065352503712839660381248124468257606551748490570527126339848634846105343351952704878602922981403462052456791240069093592770284746307047050385961666494877),
      (2880,90,14,24,5253159571112603111343742965144247437947292599004865728881281637807995608531885017768506239458093153584034142429379413328840781426092986848773226787763173196241987204417322144786617155780099956277697619607605338846714889312458551584140251489224952113982727755383158417268711568169579863272878703770732706748008413439470800259366357070919084207166670275075426404980946270194674996945899520184927797738173243161037485727640143597549699331887879477185724459180726480946429366076764647858373943406),
      (2912,91,14,15,41099518478942260776466631737500389020416567952239880064619907975519691574521836618609291999175556902059129320855477095693512439307857212163015143713592906389408723885471176755359654037032636810298868628159528686510447854369867435192760138752112168172587151751488737005311055530854722641197965792913779245825872370838910527996381160311583079145759199103494264174663157590860499918342179536928),
      (2944,92,14,16,11085916252264461089212103784484172882213031839969018915716167853173240269853046490273116869677154737633202880516636314374696436733886835104540056329074957733829065447294781376184936301444032559897170921426547750083040326266260329375906136142477830524613678874276569824548082921005045327710517012061200956518787829512699595708197798080113413443849558052927325828211797096788158622632646878527304713446002492017593166317806179352636),
      (183,93,14,0,0),
      (2793,93,16,39,68402424434112565223548960283035872458605400356817978090998406563118620132958128059265454292023032716774083350581342598728233742887223079384678923160107286470657034538703546758690269912171549669760633915369712655731297456294710374296955305635271765424923266261778554544379240062954602079591231363721624956705167932343836818376035579478953687860341157855422717410083849518156620012136875731516950543219442974631743297759612142319832403860635775664056796869311151051720971276943464022685499170191138664456068390356042649177086266266604863562499196773433813756683576755038310915591075959099613337855410249441565880159369443301423039155507404760269577566600819678164655528671574126728279826256020988297065288763439135778226323494873365546453690497765263212650140584546736783503682528354034602828988492350176701502290052068786592220154220323726101434005872497427526570519567227876140507069273730682954920842175528953289972108014970645807002729174114428679542596830081123179409704105801300474866103923814001274802227289629086791123886026432617732216881709592210305994677151053379219041631284390096500619697161903076473306401184380881460336760143809813171977579602073703642393979408476377693650571875479624559389235500786277532349332510128218234568989612751527067201494624814058020563036668729518239148675559195883416843220308731317504164536631975997),
      (3008,94,16,42,297441358072782612549391292526610126266459210134896551862284203173654227291264764509447171949455421502106479709007262954161068165673539832355121721582931420978083380152280252220117729524067033500485440769936736765595526457993161600537477121603246290469682746772097436720323004026331401264206377241950524021248398143648823239084283934870672321672335412192124893924867057635647760414610484685525929032288563493507227804459983999286996039122225470602112559855663724805318554562061825839805091433625069165383378332729597478349443390098072644219417316421402201251628568450674760311843165887813047067768531213407902598790389733617027581313623731912236868869225235603838578045912304288583972006845610574187332373270147169948027125912691200952154830911408544838602889629158146197760525925315377300947861682543896249493746634315006032656076269166666424325116514981919882532312279189633513617146417828962729756411268443713354594666829530681863646111620413701826933183074409133404165625292430017304655104645038765270211516439179783287401418136268365370180389715724223372367901742366525885323331112370696078464051660747005646751074637115283600239489529189326122602653716942592168979426363741255602631841060329506627785232972891556694818800297283066207225478451947341052878274071030927797461223602165065692259765998753894442303795387478160937427137016417332722052544642769291698421065736602315686001),
      (3040,95,16,45,188452305413799038335253798856860420623487472668592480426589043944375551882388769250225501203265134460283245036817328000400781648711014513606205154005298845557748703369661599001168802095326004870783558733721192413103199501623302255458534227532961971920768002748930475103827736283944316290706425108856070876163517778296010539679412285213077345273127025202773029139859074668270871429187530730364753170634707138829602866209614292816858326435669093953061344406321031191693889453640258228900831922905994382112573248724438543106215370967846153064539830200177304853728573333448568111123183243790971110653548537155294049558662535515263188403659285032339894613978310453839798190127816080341858880182107260261569875738251996432291957604726841039218020493358446660939046242289050706000646222953366241950512764502712114585986522062867588776966715878874913934933239021516053078395483118781028399540392252853673153811081852458052556512795672482187108634197852186805863655337134665192663086394183618098309576393040875753177786852816277175715565969205839499118199423656672507713976447652664029904837436843728259055939191038988131071130381042675118677133029389213445534127623403437479264697831522656630238115004377809547923496889562791863476572417667571236478193829302315947804767590884262383456135041505637000167699142837331901187456390031954612016529008048035033103287246826676118996728290896588064336696400890393994189889136044078699834110997216839134874779116577750870139565115555129521680611272602247102664775304460063068405808),
      (3072,96,16,38,4017809128110302977116191036972260415244290744216880765218492120762196654846942962429245575089906918805308179379941965884311541392768220514452299652899894769056148960058080484285515201246922955015213345270067035438900726002892548447169261446598955895761811194458985524204275569398776669713024640787489332815282951876088449826153706672011659514564029358461749017922065339971261324175331455119088563729930137514558762400788802426475941913561110777518637129494647619105411620614297341965392502329553161485454410936503110886364310113809548583856237113222240025931491246624698692565870668802268728903710936856268592752879132339842216978635214063873603686460921834173889797531126641977371901262282412057800619245458410140338167926832119643710595520746635175577039054441484805762922193099745462400996610892870875443540453275767349183847434399816111019320014495969157591499406443404009734368359559603163775596131946024423176670824206631862628721368000076365977561594181516354669720072412813367795722207075458589239214838063084135760728665948525438271609504462125279969420003688924569970043780090701113331249516683940091105697160265733),
      (3104,97,16,26,41886364672100726251996522623326477423710989887810131305905843820026906073379746509550934904500403868750093976349625662768919609186271270648910449727001426929837817882245083361904092564298603858868809496472640471786035137029298660626034892972303411974860901028417577571152835358517899485117686319394562851114252763106508387290171463974869312534198720009143728497301834629599940683741883360610196978057496383957918589989135700161207677675631284385182695061297319564180536192118238804039835389054989890489623276860383165156939771421454904817276413996471973767454847614198547429426045570500721982863425272669624000282191239909790925412319891113256556040291726047982767090489580940766061097109540844672435993821267013035487003543478029678891387586314137452949896494732881681348503830584),
      (3136,98,16,22,1624681053294237474605732484246592581142169426779740780264314946794997456348479437738649995408865245697883988680102000967279323955766124698288298566229632388568885105925277847965568513393613030653802451928979317313247523127037169003328442818234555799085760557125164411841301718515334967982469770076738481178067824529415386553441521813433409052996720509650047228443219803524265708114450344492345218298794938979350415174282741423730858805472022725116512597246021099085826731059361707232084467731831261614410489540840585297985518513352996289681388913156990625361711279731653388663669052077223359452715430534747938809820642159710930776631797458705486858733543129334066811155573169632132086376940137594186572182994217172017444526537124944156359425540158),
      (1406,99,16,7,1412310676936533850639941019391134093540182604310800511586525040562835026764337731906918202991375583758818117011960469370932103466166672317035444662061145359143873423678312404501641151956308084030407174858248285467195760768),
      (1,99,14,0,0),
      (1761,99,16,11,119420594768919596215195098921097119639468228233090149771750544639831050048933979549902631949418977487790462718489331960319563801379701041658074797769857338673355993955087923911225711102514335360735598921138092696168081323911902268178280966246118205605514427624186451554450110820580078014168179058919222398791389489764300832129058),
      (902,100,16,5,4103703282029333678452664908286671765216279799281200099735322853880949466627876069185444832973229448511525),
      (1,100,14,0,0),
      (2297,100,16,17,533354060963000545662368657831248452924848102874572202360826152845851012100068487416399196963814417569750463561767007049058001580785795976941342499815315313445358217383704463172647763673292542095007244861362990993082058530142587595448708850259922442164994516822089021458332077115769154745947339789871924597688803892123499997583027071084868887843185738552583103049715069844345737601941748731190265598159739052323309021656015635186877603244267254218649574655597886849089),
      (3198,101,16,13,598074281944982498252547520236600683329015141826698308060650684890106573691819025740868303410257056978102436894330039729876540093589066984441203355081278561935846733921838130582386740727928240834336622470840117502090184428449366128394300226274114933149676710221133644667901694574224098181935423081899841699105259756871372051249876862030739706886497723921212042699952282444849266913),
      (1,101,14,0,0),
      (33,101,16,0,0),
      (1310,102,16,4,559978877107713499001290605066257490446361715503081168409572391873863423953185350807640331071620360195439185831313563976),
      (1,102,14,0,0),
      (1953,102,16,14,2989164687622598939877826808135703514252648570836295046066698482538145928597153361552828399816633671823551726350548277485484257792809454951429761094423173030865578386670287559997270584066181191266029506106763667462336409262877855780944295336940290033293688445428607743919312612032791569991452128897083657844040902365715598609037575709722193184995389037519129091015416162590113212399565758631176262225832037921045251519827381785901093659801502659994395025047122116613)] (by decide +kernel)
  have c5 : window 168101 260947 := batch_sound
    [(3296,103,16,12,8289569200987019700810635542755061177964542312978417297208761704131789729269986548600254697904265066740476247170176530099145969701079331301583395187905821218280746534668699233972262249780867162794374556669222444249733432515919704023559800982472275458342331384193989635134525151678868755702803311900511413150653760066235417842938332995596364577259566),
      (3328,104,16,21,9015869467594697680622818406754485157536360608585021628435647571555095579364996455443090259960625665230850431058837605261188071828515726760923592688971039516357670241940515812489857170800732880632766045105201675945911917746345306934332695862054777513162712485027632150565001052111800397954277094773898583505644522125797564022236636556394746770215780395746190010620221007133360011716142778418278890907366991224220200171369553655899943625891010524223605490874349896423847807133641582733781244886295194967131164574506099322505605529114856254279501055569836418368438956562903404838602766421950354820008389531743304531530718814157732559899058205291462697),
      (3360,105,16,16,295509164212821411077456983888065320241441131690475734492416339230012488173444705416971583453982808199875501772043562507032615563441027545495167224865722324113610899042980323439626566073609359669896913223670987154674364270056699124050959153978791447786347226209315245028759133108869385975275321789143667551658949606008315641394880090343708613373190995872427755300101114778719598020728026111963932799280209834985857498438959625260732136679590718529422678596977293792283256176797),
      (3392,106,16,7,5366667341973953415597607925925134717380724126373805057177882242988908914736494484393552303657854828563642052390590348485999193943222200718289057043364738507379101343198032140400447991397911572842420824502519404317795754426386698223641),
      (3424,107,16,18,113572826488424732172080218470773941197190535633094917120704879472135066831642628900826144745803814533133353881150397825384724958573578844720819471636069472525152070566946263487307379745189704298892707698446784696632849191458186794993801126336204024369227212963066939206237979974325013574421938208649381915094065613501309274913145870356426170620533629040028591219762915433970493201045747614686162745968684394545676608928279137275185650503848773146477365828760444212005153895625956572909403836932387042161637413563565800438644784),
      (3456,108,16,9,205470059810025299524865662874645469462865478964759109869168593781191099376443190238325365836694035038497552778707953836476067310239414261809403216044592059699471997530574078239011421468213253869920696755536777967452323523135398651521861959115632797699838265067914795856715205550734826663948994240456341694618709812785637947581948136),
      (3488,109,16,16,1994205001795719231977664412222660094905798825452603043226943079971412730855569302681159521458612555745127128265095831897370146818698845935479498817280674440177778942229008496710437420449399717302692880958548412112353201444363647253786901163858200289281332287218662252378684168055238357263612914015534742004669399454201246202400949755550437103681098491188463368358444448481195101910118838970750052145701577869713621790948731499624561351568537725496337121365),
      (3520,110,16,11,4479070943878554632824276959500947937623353575143388957880132822789319955923058204262996867028933315712511103506177923389421799992887178849707104713168970077884761580168504245112854308478149599161389437573545388728871295991714798980207872383597572421928156073367406943021303743321048721254071342691239674452635574632846716906392843206916),
      (3552,111,16,10,23054665396560339310193308601547695590810537793853609948115893558141722397117216977865415401324633318251313350102592116657993185960546053650050670714600334201085218667584376892631912667686479266410940745257731311963115923924021928250095289517105),
      (3584,112,16,10,3391712456493807087993290779297971372428212909996584110130092788177001818015086860340941919658727570772937733702512382082648188608383729545849996855839232904418752115453511452506744910756101922791522565230900206708328573021884320257264296834822403266045403817861126807793244438480213125939241),
      (3616,113,16,10,10824254495089549914632090424826612091767421905448265577266345420976157842645263089705070981015986172990079502439611455393074743901784524740092771019352855426145384623631427219547584188900757268693910351643699503457507430993780728051287052642844414430268724209948539110504813960032928277612500599398404882429041427974470820741791876),
      (3648,114,16,4,751867599686629600479522838624086996911496120527920160903488873568692442950741855219942363896528961),
      (2079,115,16,2,2134995881957461709272567528134760254687096),
      (1601,115,18,8,2593422091268267537870587298355896230412631218280154441429808412128673610907856793721375435578218951401230996446339648378701954415434935252395861747607497699806375359118364609206445043523873469353721897),
      (3712,116,18,22,130868787999457261120725417502073690856204168490398289140998120960689189399110407274885689799662311905637814307063666086074332161623724434589512743475016649192454922884249630292907687020923188690554157087577076415085847433413423772226271449071682444951708889805375930770258025454441469411823625060414599406080394135321620865873130852577903452162391844243926722241978519697475234357785919306771251958286726713742829296756606068751699731454813281016273937085074399610167316869540506778267554776055443276857255097700389327767223954950054301983815454366345396525360695261224629441944852628614220175525724258939982425022804761920126491577922656048936755366437445081843380386811099569263176831522159185980857866086745295494642904314378962560106496),
      (470,117,18,2,14799311692294336107393620657162369240334630666248),
      (1,117,16,1,128341778432),
      (3273,117,18,15,899028461307218453716019846911365642012878535248596693492449319533416183982365027413493652378001091923286211855557955919697083277098132519106670791284150937830491578807513484118272260781482933543023412731942501500958299643561207897874679814990358633714164123793094837531359387256601959239037871138857095034575633082737017855170970966218970895000487671646662652232795110117293308105546120257157962663294464865296773457769131954989372830377395862577148639810252693384517043943741013290593744207320603755087026103987985177468723924340390282787832225829),
      (1742,118,18,6,115846146335707076176819350297481813360705329230691351117308195921583384722295837046547369764450928681929665993720234698962177920688146563498220),
      (1,118,16,1,129422336000),
      (2033,118,18,9,24623775396773466273498905682297542965950002049399997652267198504155805389687777966718910442249367603269223308206104312329153992233315635101698401260260267357973232027907141111103813499229007426962096267843939107861006754791522),
      (3808,119,18,13,1689080810322599094298579511332254049388300936881999984551208212349412421654011994280090420437444880193412679223839237193520764886604481859935776270246103892271724980731757621547492592743897826314526837527945376505540452746498262611120035546194984920450379889204917537942845533905362384783168905261716997480879942701949793493424850926780216358197500079757484544483667035283923573045948496271217131995682776040863988728038),
      (3840,120,18,13,369706463970493133702894462359232708347994081677492287193408716804472634388464763977643768486339392294849073893487196703313299660907652229306489172295536381062299433806604798162938825692549139196467934542368118373441365600978261491700655381893332675973519373965249186121132615575434690957368285455070733090768847540),
      (3872,121,18,4,203237639344424200539348313030434830776400165660139948055321022577763275509268625669705635472627140849841145921573),
      (3904,122,18,12,3652452268686862722243121208858062795758724448921544454696664304700328826194525980021999131203057640247653175515197815971938795121323754764377324128312526096283897137896229948070266300803778777846064153482712871780994000615940184194284229325076457626636147675403972960325879063045697916525021968287867583296840417925),
      (3936,123,18,11,192903425180804722198995559211521438774129047043165025207881233960687656018026137715502270868367659226715716623123992251633744223354955934147699269217867693116773539556020292840713527401894963215793765270612891948460918679664181458851026832908323601437572551328785895058903280087430730495940210372674228),
      (3968,124,18,6,1422383085758662308983851164593544426008934199483393287014616785599197589032312750243691976752222623922281977157945405791280460462107555342321591610731293403818121353877336086059606297088057332664028711530139805040933),
      (4000,125,18,14,52947613224414413751696536429789914328335007558954861548299914854587730092721896819841719806685597786354199483819015096409857913983959878749917945517778997851689686255323022104898116681368791974287201914786079229057202792217788033671180568320543095514598074466719745655711451694400481175810343747980443071662935919795335053820376624307749531294821337135695276619712053889504862137782576752926477163977638115590237),
      (1503,126,18,2,260408752332711037157702448264174412396033717158604909576225541),
      (2529,126,20,11,349012658466761163881131774539431476143932465080863577662673289339605392926246058158666884961777598516526662498009008072146170283645150691702586432402706010648504507460756516057205215324964646682627788372833392221101824251047879986241732848631670089866285543929507598080687925697371935746607305821679446975591348944805497792235505140255345033365956300169661),
      (4064,127,20,22,40848329426472589870434603896750106841076203702185514577820933046028268884648049019135491936859919224385014304642294840711611471928304758712832791670341139972845193747547687863419607983741111152174193210863839679898913258084597994890313439695070351511141152195359748298960278982254254639069379646103745716985680681309253883458626716578799820788787714892837144263382162299510343546277943228842654439913950911488240913706295998946557424002055868350888252490416813207717939823105509851194253612907191704133073370017506679958716918199281543749883547682268755098025889749090638380637303886683280993317370119223330002778096420220328272408479570987844508839583481053994166380870161312133110570945530148098340762242265120378598401515830),
      (846,128,20,3,3822630788272630872442131522359336765590182839429735427278026420336620603661037167172605144356007777596022201207328982549804782998832533260245434629)] (by decide +kernel)
  have c6 : window 260947 357605 := batch_sound
    [(1,128,18,0,0),
      (3249,128,20,13,75271553483659353970337237390463585324915115113699995359049168671051835050009976702029267740501879183636412711771629902097941645096608350920197380491352939435430632505737372770604918113083961769251298298688474161314575658564806354422169787246349830748825464160949976637337899490995482230078769411175435464558167523635151442833175094778870376322441509782876163047743748414525454057978888411606831534119354543),
      (4128,129,20,17,20886399706803719154298710829857051009532101517602915645334002978739064667465773303361675359433342569763866342981651969337492833987592911868900536478265205839611277362440177371690414890585897912223455119927623478192402368619028802552479935833940276994090792500648151028644846356271435057607135698855271999412569624595395274180305531544560909358632689541574520802080667157481590671623210679131589692287189389369878086788338877044566051944521721355523065333451165524861637713227869116112496606171134030917005277111283831900280713222565902219430674681278356803666345314459387351809179443028269803432085722566803415942587550819478213280025),
      (4160,130,20,22,884263463073160462402236933075413664245473586751794485165405641072384970129023028679465242185672504821297603805966846896128871029043485554116436617699733326627679217254520529582210190009993302935814911887468901803753634759537143520137629037149410034868724536554856898991694234735179441442542850263244432587553799366192377274724872758269597705346038138771245000953843303628619212257917776374857662241211901124830591972516500678251376655463309031022615977535338008667967496203198944646227093780541565717340531745095461257061213300139159952805031963266937057647408555900066268100551999251876133764879321984287362404403868186054762144045750014450217836264122071351610668392125103066266534232341622609547298857836125722418771615787006354448769097),
      (1518,131,20,7,296757230927688730095845387034337776846312121780406963795677991291424970477138478035672808677426207827564249833097522298762517323066841972532233036330832126053219928673897806826602613),
      (1,131,18,0,0),
      (2673,131,20,13,4718896131694662692183035542579150037020099372155334604708162078164405102221652125368888108151066705177804405268881302930096337529392004207864566521030718660875667619487415541200140900723174321869167299333654767625014443762206162345035072230115884298867696336209119005107235186666716401161607656685572908075620566784973966183216472049589906289431413243514557575532936949121469085144300891039705450472497265366741563800109544255287964523475866720120373889),
      (4224,132,20,15,546027572362171486751703638282319253860895716014217154348874155675366526455795695198198459945672877691051382062897052548411464181135991407424582516303696521644837149147103726337292821724553938477518737518061993663895478223163890060054878645174861876213144791352421365573962325137844181457780041994943520176571792199606494744124684976521618913533699648562342049349883305269104443153897767380803627406716960308758613196594820825262308447823894849836611879587464160859457267669799166253143528993996900),
      (4256,133,20,14,5883911486697009450857230593376799227765855705095341882296930402402309704046255502844273039809664682082236896372903425641847871999777331771797596613059978578261489130242040851830332916111838860338565167051185180469902654105850060164072577579057698055609555349387194749849252461490821581251269501412194168307605097099701969437222806273866991343022794503439082389748365699602437419344058947512178872876638304932214433693455868504581144788982132309179969180033920577356560028058372296315387056977109821),
      (4288,134,20,7,263979128342557112124873118693470058604579640731901490425061283140388869691834834969519939341591815171756944332287329251828508317626015873055740625975499959290256015169838524967206687263455667608094759739464026696353920709894225560730063556345702505267388),
      (518,135,20,2,86807629863932316594187530185748976760749073821152681343369344),
      (1,135,18,1,660077657607913472),
      (3801,135,20,9,26104737693743064367252100207861204551802495586464987558272651103588643507129259715651254186160994941476610606734730420374185303307454359262731335093607349273879296238848165333789508519811722967646497579224322511467180051185878),
      (2823,136,20,7,10260555435129227030097403823112476978888956598908969956211675235427437768037876049227759755477007638252252740996650953541893951563382259452992100799896097693750487591490569172104562695023001362877),
      (1529,136,21,5,3001787762671485133963005868518447109465333288076544295265253299249424583050252929797760729508919796792297283390854225952488990706569592911),
      (3270,137,21,14,401163959564361371903470961442792980340103923337498602612840287071275497489013512030881044544374679643820966429619754105395970969342989546605386879410896431903550765236553082799229723426690510488783903422066385052685238560202598710037173035612728808055522563167429806129523431880915656593406322499948105608458578459741830575252335649368584656376882505980147786037603108579399622424511065554661321812277136882489947191157412823072974),
      (1,137,20,1,150915522560),
      (1113,137,21,4,7343217950775704999978942183844364395397705224543477952019591360384351220682295519655300713703299264027827170579965991307993302),
      (4416,138,21,14,3230131578321029158325717684437539817875172807730855504929399688077037019905452547117069190474214094941882652297749091803217688056269804176921534632460856845508033503048117711229198974289992640543929817432908494410417175874791885047094897611823501310629070657025749335818025120936568755207401459360831708671417302404195016539288787308653574354197877091539650519220839645473569642603911214991296333501455980387859042488117895289958183407653864502430217945147033356774930343649725999297855013137711613),
      (4448,139,21,18,761187071560449573854690480068344202146537751566965057410402691212458163131503144688219502463440659054458314190109184933050325419253067964363974130609463001885999767564990687569150598169136909102525516647500178082360642591276762839196863943941407269135801760829602493328549579514443011506786855285569973622817778608578609940779336622222949675923774569821465725743610472553377015086973304781673037969208436302562032121141433353227782816703964370710868357415738241695979474356632341858872597032306465702676872069140),
      (4480,140,21,9,241443152473123640918844592284824366027199991370665064318953887047866156134447453488874433896704792792532341953349013303907223791123693440545642270392825593128461260463726860450267818638268964837662476444769146384183747472798562140870),
      (4023,141,21,11,1877590310869899916473548506711355111530112137492768895827303916242427022197922891144016868263347446804363146025720741731276698971017320502044185632709416236681862315533015805752512730224713265200786744177532391372901130639157828552279595399508113339405838152282798430437040200434330785130317996891715682997101355436166694999171502),
      (489,141,22,2,5258882428711154365674637271078812656672433379143035480906829954220841558413),
      (4544,142,22,12,20264338616878365188858594398028844660390882699456689424354294287251788139489596358296993292353628445309718695411471853063640437590934793908333735236029920485703305500245827052528525070247751578082303361518722706877745862811499313968347332843781843002793487132172476612591905092754380202875682402221170739431164127364530661),
      (4576,143,22,8,124081842765294747510398948384843799436940542845118369055556799845817760212690926241576993995602765537138921124350517933000394370762588569029182620871461114510630211951066357705725400479392734791637386726606890596776910646398382680109627090923895854374655037428725255742939722883020222370840986358241105257304211972),
      (4608,144,22,16,46256344252735472501702635612933850029218315501383239031869484384065781906331011176851683624147633769264917369314873015858041664218020142073393454369847086788693928289036575709404511530074739230277519334580515826840190049045765326837853473984174355770517041983852633720350977554735537802712448349951126610881053080692648098790931985281346483677119428789439363584404281478839502705948590227311384564973501271533732528491571868850383249533),
      (4640,145,22,9,10717317574583533006749685828044245023325741223448825248476901287338874489574787550244994019708252610642878786755478886605174027837237572787769196209392065396787201806632940841209211877473032154588809438846200337279100329825952234261261371862790702335536349210994773031703429469896133590203085671646002357969224762147013),
      (4672,146,22,14,3514160124674929057584281786680114607577710466706629942806415333399022733540904706981910392100643159680567142868870753128885801680525806079247359492709989827538989847052525533769793217068008866853495083224275072411089882242741338908567615672540751486940096368693609677971033204137915140122050979397810437637369338796565740635756950921424968498049402363234912655645501503216549057905087756644547043678),
      (4704,147,22,8,5596601584014515813802877929769874948206973726359357504019457624714292726902915800606270151984459405454196544512669383650507281678190855338991787922721724808528800388462107776706162165843960173814774327164295326025288969785369189639990254874433158613166329114511065708),
      (4736,148,22,10,133528750791905212388951721058902724540937362592600925231722527371184379801039679124199524812433338321074692925133869430966750660285021677678909844042984175628547816766810071219844453696909912816261416866012877547553884244893207134046154589697245155024822271850020112029307650512171654357000771968764954306762677429283499353065508805315805147906778766165754379348867545367780644593526210800418978694266430569175415865667090497691651166399531875881428206552982086224),
      (4768,149,22,7,260896707280238186767344891783746267585033373577446535444850598337880773276137430772696116431600653365641105830713213353350074161808947131694730029970120779582597479646701113515906758908935383318900280985687066998368390246000777535282067572704)] (by decide +kernel)
  have c7 : window 357605 454277 := batch_sound
    [(4800,150,22,11,1050298428394303220297230083496957343545709970654406467637745007336719484535727607915218791677303091273720650702671661701209463879737530849545438235382576865892581359181322743261799868001322550923291500167924052144212429751840423415967037988399794573602780103849519512283793764165136629498149544909873822),
      (4832,151,22,6,164211592951594425289654188555026299138979038160770856996369480205903123133360060201619297784538484482206866532757002037549313643181588148352500585980424521812692720182633),
      (4864,152,22,7,37393540610039167802080958448995212493811939431355635187451720901249135056865800048712994732252392101850202610487782662764558819197788569014738906730639256926159644942921),
      (3423,153,22,4,176344622247801261860199091512483880130894631063687451396034426315849299176665281918190587169014987594781179128170535845388144224524104087884198590524974282853800813853977608258245),
      (1473,153,24,7,170180180914870242191723884801198427103185693374919859376233165825330788634831490877831377912842164110089220092113761426464000712242659783435031110597087838760692357291659418269173233273530912991650811837759997),
      (4928,154,24,29,783034919582282901300072162284933860104604324620463731235574140923912967554251933843171304857862068399726995984208603196295156374530617549435776093443509018988359884079790832439431541464323638549468361776969026134422333921039393245526719457328508374922363361424538404432508163102168644445411438440006659141380597363043280622419707577141655225618681717356475784621230248838014776977927542493281464253938790983173172367717038972087368598322541823691574539594034196786638175020764100071311418326958882114158155985909971596502594557625273073017838177765603743274656071625475344346454167970233975219409510472664154697151716202035368738516804519208111122115690348097368372311130210467517695852082704662286593326611632860903449961484406568514994365755025036307293451036512089833734377603664184274975690130324779225633903896856514134052611454568375790622582606919705870180885350642138182218902592798973207827735314902374859848859808),
      (4960,155,24,21,366599513768882977476920279443327880839815155976465501595403119490888175168757067590224170751066703741596986311453057285665381649863852651335756636492472974159070184266844217112676451178225092195820814085317164209894875112500256160029561143242080386238530685718175997189470557804198068659661436624323500684438528330835896794307193691899718381905748771828384840373566115731231559214015018005876838325994550110722165352856389832375785432777594730877841307181796411055128723415493391106629972979543182203303924442779666547331256468032877190814403716879176739769995748115375338417591870943700944904336766403036505404439286737171427628125547100344554685657957382927554837330882327765999085677031017321426909892498368550623897536565646352073426422354887832819950283022603613110892843889057626889320732752728787482742103312098295570452),
      (4992,156,24,22,2799435601144699465053316659066911381619794337699494937913319038367004324866691004516118036819931256719275256745622769854111056669788682259807293244316184625070891760849737666046975112322235331283998431556090838853696803633798949285480446652253557152023599777802100797391975240160202434252714337031355058386058260417447235518568037513268701857369660806968211237471174109977692097199100971419650226670817028031016620732669746311062359325396159785074229737161351284410164318475571623918484238616879769253046460854090651600421272398372903031925604629272465770755350882056530951421519417194854394283459147012287813735085647220745062104344317881790203175767816076113914834743013800951996),
      (1311,157,24,4,97161924835846819902996016764590066762432999420379106010419906033380130095518028939310),
      (3713,157,25,26,158222785817465022384429356008939323649760038008075348510480610950100140226348347933430790988517833009519795026991439179222939514237136194449830429334925992464234064619806858952467610531738670173493110007074741580180838390489274701300017569488096715941043170806442028586857151745098140716858349223624476684286017170816139866455332588646164765349722205862031277605326840372162860271785180900790689883603856913271311282983081799599552095406813140293802981645577832007382311788382843665794091061640244102493799381981703290610758140730177345230316266070331587396492117061753005059588801717398944591263858450094836890421824872099433268896365865959275143595275235932005643152766262044856872036392024344165476900743031324784645226032116594343554707377730805013927047760427308391782123177473407199157818828786206565202232254700491206064793622599489807066255872879604248077136900532366353033371896456782573216072733354216530826721794009866203068582958929752932357),
      (5056,158,25,15,3070127240346398559100392357890322994698117639277815859312953940958531582516673050318097078149885537818682717509382204260585706537488894589660430068833340274375828829447754765443836817484909174550979983951891971932036064048932262033353765556360628090163083728404450427001363023137672415237354768655513041774983179843422923758988566669599385174306626693139164502130250508560983155509536063218651797117898895304574722121573396274643495621881769631460753310055782207053193992768650652104044533892134467454454758424313610932826713878734870149346662812946841389176081534105172970809591196941285920542226460478832712),
      (5088,159,25,16,116492003039251033257842155390229001546905807687275029665016736786950568309669463137753721299724832291333626199672359960671542220398403508685393922662836613680094590642723861311039036750530857173715815636586991029842685701574948260188370119283018159400127269800248745026538560170574374851042288409858268792147862131126866901082221530934055602012268765619239269467182128841234090664059432262384702631781203744101116215322047944468758739121552094939480937267640558300028394816675772753706877471705246258908790559191766428561394400042335281378652838041050826344468800691552844709170462649511931388795578419967338800864197188270434205290824245312360045770091784219950531745850490366518183874212757865),
      (5120,160,25,21,1176224741555457718261887586159185343853815115608247149812694304746177883314588996300493691069336468176718544235649822384955559434901585578233185745424646117706481094053036359669384085677329250773013785432253011885625539371227439995910297770143831601132464940619720015820042503440123226129472002666102181817133402563158364765094370987198998495902478024323239524833899685604252111548713381802848826299536688501608143701439846532451962177446100981944581007653548335905071180713945569841249363555129066030600859704013757050973971866326294964411009478376529494179643475578954120302678464473821217981692746779692877967892303317532391061159946923888167113435409109081205501424906659806080131488511082763470768809809951495480342092913428063805343813105907435474987270356),
      (5152,161,25,21,857733832453867252091769587841678058268929526014454577451204754170282848685499696686789766077457759646157603755150917153974244860799605359523009896924181169332213611001261251998708790985643499506085437275985867574878280586433738572629595228943517215173166311109447974655691092076231200986250056298140080527869339641957956829670992718446863428397835215975668386457644093246050671894439824086569060348421330555858847735026583277891778734920120474905812289517824202881911347749823124901770597361755964551300293604142701845692068312786278097493204370161659801094046567915238798719744173969959174836559119065974028052180586558981722226563932892342786680479650856464258515059420314421352048823765110692663631021729310866464039087653521),
      (5184,162,25,21,12182213273470013851403587030731962226176646745145528490941632661412858959261768689404195333398281629338018099833411216568684208663346848430920417177163739504617422400146962723843105063285169484753890893923954909130405355271637745996527372485161406365613012945885180379074057826933418908673982373138515819544031796535539906175268767885348345477567998707340595598227293313361349310741967138651575408467506936735613808799524947674968359908995294438047935176563092742481558024523771217577601729530168181167672369123560736560017937880847114013990712966413789330260041654976203640576891299029146651574678130110403867425283628040575123164323027763630517305088636481971583488867929090521167029175339579197901152986049089236323704489377374144682647891542716890567578342560043525088439850130288705964677049799874132162832427882655020912852723386470960063435552446009404733030476),
      (5216,163,25,14,16623012027509966208387581231913540863308253788007520170380857925792319276064645851136170185420938976850997132827750966975113118322162375446958996439761622650277733582229092172359809080457796661316157352274533635184910927084142620481391557031019031542220897940122450417371019896922787112686006910878267794682822857917240316035218435397555189281354933436336025384761347526310378333200194108691510306110910465758686470258734985726201787663307575084446309359588783563318963054182456),
      (5248,164,25,17,1089715669967802060790757922948291417448358272445299638739148210724119146594064069638196438352348520879856825153926773017496886840135508460806946567004382007971416323516912897651760723857722782878569156995193932057423822326535553721132668329977634769019723075185945865566142236815199219087385167664268038006451131086166483795987798768042597046539525033886319164183816868062005236894055098792090850744621942952028390911507329283002280461168668836985841554760219341002345885911262485935557044257831473007315299438085346819656009666324500812876515077173832746723028198606233049343175435237343106515474629637776616236035841032614083486138587623284729145243877083462492320465628869686622703209491528875844867806546578190350297478383080099806693652709612),
      (5280,165,25,25,1797982329538662517422447871623777646191576592021138602399098238271274939750007185384280757058748065870969223459406713481216587047160251399380680427183351077751945998281277840852201074291907216522274841908376353261508516514746597329657930339472288070162571503134740757097298874721361349211850255846944038754499371152139229458141245092055113728183775231302773266373535413543349783376711282676029556040409010505642992226614038660534899736646544568600504852340088150023481518316397409441156145199173192445210234532110950699033368977108638110407866839222430643010534564454321009296170518844692086485315110094491051673634203785975189823587086845763726632143662344260580186688114449416632199408418947874613896063207350816886041528343407562119444507133987860597814572630978353672464174716388808946754046021489065518163861764),
      (5312,166,25,17,641021405244971915160349325571790543161614016143604559230077946864262642911518405986047739896268605934222743237489505605552060966073566022680468065932907544122241535172481071869218108473304062117495658367405464672523025214157956253490208406894873100193579929251022631356421239665651217392251999511274575969659359962566056779729057703289172037891922129580700834911522428983748135475164230671633677346276001693425621343201269870099002566665427346706068738544688619179340528833228642191565041020042240032),
      (5344,167,25,12,43899092321524745799099884424045458341361767932649625383481833584138103056863028331736827153533879589768533546656321334740310900428377892783896225172867445565487150816452749411546423406010805213029942182749361115633745926692647918400917299904793164175803222267020029232201734537412514236066715464505034314678016238529156897252144786017125965342116631460525415873282069216423230447552648629386837525776505010134456959516798),
      (5376,168,25,20,3548493604205117193792921130564973857534717023567236932660151691870176845650072787024958548618024480778983683614514031810504127969412458584592467096725474559224847467165623338795631058170996697282239907810857463575431064092831294665206890552517494514406433448674488679377269948870463610450267331759259531911069912127593415282164553257701743235530947421938827812236776252509580339091448317570531770977539403910612641457105178456067667573052599316327134131024995334953105861626650088441993360356228760404743503489572373257551071889515317348638214661899953123162033704774974078986612090928802976043533380619243423424534933523196104706895861204567090330434583049271118409241625583699815262743961197045199822852581783582623711369)] (by decide +kernel)
  have c8 : window 454277 556517 := batch_sound
    [(5408,169,25,16,323868375563756244788953003101942026929715040378599409918166298424752965256857312384548799914320317218814433995396768323150020382085101994453841424086651278858940367493338511569380638442677918799866470407627384225792434548477064639904950880516022886567465290641172543269912333656703145214023792983006115847112898564334859065395305041674668791732268749124959395480157962313510037364976147729086724619659395360779054145988321933289504843334908126715718562149017386095050006331328053201022872015822403275803837709329023300091138559199313270868589487085156355938066061546625469524197004292739404302615871813),
      (3198,170,25,4,83429389416274408456520530947307743123447566976141073193018665258326748578088490461648040176055702202630944),
      (1,170,22,1,197107916800),
      (2241,170,25,3,3171073440986388289807020158727436077673772269818603612874373085572910901111675615757154),
      (5472,171,25,7,7630361232091352210508876315888786804891806060532308387376044413530735068205112754928800022341386967457193658770884408490535836488839599744902620496321611824693373228139499409623305772970541113684),
      (5504,172,25,14,2310774210833085533754516214492089787741845014832397502880317799888929575129468566872110799497725222253207309790875328660898524720374135422402765584965942121040609261991680223642828370427791672411704397074024626371940690862408695901433653932065494322803657344471354989471263708039371172428205548457755090353027274681807782255951817913011556013690710472241022149148019781051557092365011160335417610737287669773924746986967569350589832970670020145645684171040846154226573953508136168508472385806516538064904),
      (5536,173,25,15,236177269371823162961162685089964277794950116952407435099569750098095248386281559295690704125047374567671809508760036680649192777046015455891232825462762924379472329713372769193130540091556519278328939202547332073766759516697711567522428182911270392289794633057389782303250250752926948594667033608223840596963564358530095242108272905056891219410306781879200377805677247212791342039735269712021765990959367874135609118620754110363632826311389458793926370473250570242692067288161500720276280156356626358232395415304374791699114281671521719530630934915120044663005568456065659115922338541450804945373),
      (5568,174,25,9,86738819507855346101589698307413297501212709808246428591438800863992568993468476555193361449639867052496936847255288341803639944511024466570612498235090271714586575228408805659770902819575428611152055842769308773818599880683755748200902821524576303804590407945),
      (5600,175,25,10,231742957006127399770707894131302791760072416080743934813165617307839243265865553263222961990345292299498016376915213985811238760505823742102984668539612667391714343415695275303353584368169688602042383244613758295013468952061549918701419798854508360875040408745373677646844417407950496195973552615911283758765256039997539944985717234294854322641295848537342856466931417276),
      (5632,176,25,6,74542575295141881295837157316486769054702814330043290309864823366397045725008596328271559134469080944372585216426970084096995500302),
      (4047,177,25,2,10732708817494472189851953064994227584340241420698814824),
      (1617,177,27,4,727602674745857882845433937280377938311915021193332485722277777614412596981561155482568354200281087638130892857900623550440100369381240503349404715942531060542813031443683151462594),
      (5696,178,27,16,25598215534485846526104524474817560469402265744513242948129094509154817625172303431314365078430341808673318510250495802460737881406475933734451438139985796779355149998342645942152947584732437222617499994238073767435629362469720840663525126159758870488931590140883514077897864865553007021606040483821096913636199878986091371163776620180014837464490778266929409551694759880550304855683723586750672396142969206917054167884066549545624713009333282999989924925878038075326496),
      (750,179,27,1,7973677932639680799259949994519035448035896333741769871769804913),
      (1,179,25,0,0),
      (4977,179,27,12,2857878596260310520505618829314814303637188261853120958217496090558107479758259000037247490212857426445908409840165948872145896328084898083685039605402949310382158754804037332299916653990685105354403288693601572310091728839428651634837774611381353104300105624498069229725815189740555477515678114737715451953013955406427597624670769528276868376818178945830374508206925082625011149022292606855878647389034919315962429928381617787591223100092193681556519828475473660040950079703),
      (1622,180,27,3,1136497836726111727567139056381898872984359317813991335700992360635888289579271708082388222610927292595932760911940886178717230566053396250687433313571056900179409783565766043721818153331254088559873202068392166136),
      (1,180,25,1,200313937920),
      (4137,180,27,12,635747332967882927921336315310054549201342837558435782261388820915285621740982074830494328222069413736168803347007334276618992327682489503649566040806036932581243600202584274921844944535536358516040103037540613532369298505261105353938829565757023612671320336696355577147971406163296229774211048441915470597238233202247314171581785452568962626399153597108357833100816088821977108737728430334843567489089),
      (5792,181,27,11,1593424080345152961320466785754809800352202893198049565069723897151765351730131961141327289140478637289513365200573301337421764829630108538992033785552194561137029390447720185398543901873136990112720250441768430275363121687862920267226372593415905174193605946651882996592914034712025541147407945773274406494505075019324051550408541240949719745686519913233208328857),
      (5046,182,27,11,255658673650704931903996404700417534989351278738317935061573821506371491390934130803374061276940222937953146266614357465662084519250026650497407234413131715661619841041741818046290308706614050053465747701256967749617817881601523118696443961392101147488925329998733897349467919122903688128350007752824410232470678941966825620388069944990149881985270576799730132266575413915588961959328272659511716784414820612663681222),
      (1,182,25,1,200332812288),
      (777,182,28,2,7750533765996666864948624666295473993331647090437069932091969370862086860789031376013444248095226869889472437231319368078),
      (5856,183,28,21,78847655731212239022182422421150898232165910099464624357850879526182379418053615486530187930654293594906934384395920991608545582075577207992026318269793329989651109440968440350117891243955294390684173117949971636649590857114807134200279210826126362965695741486461307511262715748435524072853048768773484066232444236101649580722854853958082237319237726548519488348333797422473566900648119199527493582698163156976117107508849899059208209532227194282527306228729446599125855789732519307359315751629197755858966055407410942944466683141533680033177301072898597600305164154157880910978777194094074039613411109359659683028834647218635966790977070941327908585299400667392144840726652450307763918473969637183375833051270141774648500020626935774944476837297160848089366944),
      (5888,184,28,18,24472570191645793703383107120013542578311019422249522202020497661070635239841911477047194997692149907776780883882712270882332650370100699082239030429651119939346988116404148747126017426326762688630018794191246975047994800505455376993861147542979503284452173988886434941541940360856789803532499779507855280856067946032033331894498508596005451483367203726889590763502941071543182598180501702616831966592690916678080306820185383423697845514903254164038380795384257382879269600685647467695864526896594472603765999791367982786646087901180270857372321671558430286720006883163481760829744529625714511632482753913057992912),
      (1422,185,28,3,17871008329454425618668094903511569755235624207616335992),
      (1,185,25,0,0),
      (4497,185,28,12,19720077146127137012387953254033719268890357055486481643225375246387470542494404051609479108501670983246155273772037483976285433446537481591510107706471019711364998485402994732084004148535530490412660710672243087571921872951098644445221820025748411386723165194094236525592933479039579471889),
      (5952,186,28,20,2115180608084109463001791198472141133307554313610922508217417753324324074947193588098519216180373400675115684033181718633170696650220879531319135032235860125763087243174813500725277173123322277782056589798437804936335247645038426964546461400438865266339895830536068998260130471392286207748078730975968593448491954590129065513968106533656836939360518599675945638374474542166735533683846405681710495379578228634328136989729203254012814270571257552055066373932852477862310261836134124252753160203805627234088439452233126022393011926935171734248627611905820644841646657553984825980280568204990538818318929390857279094814432082075336817)] (by decide +kernel)
  have c9 : window 556517 662803 := batch_sound
    [(5984,187,28,11,10078074681541963094658924149965637971596569302394873278693601338740068894977322525178785433056105549950021233426364808347466574541188065976887204025999574927333407790027353017084322585528653990967075595413079081304101449313434297197396500435956724824961849410616821115375907293468457411852987462015083326033736974118416013416440342088868130374750632286283984218312562591418529052908031093025945952527201),
      (6016,188,28,15,2139510237004485156280924231364132883654915227065175641624380535215917926926981374174906244483427260929816638434717295104653296101010365187143919769522282223626722569453019608276045957577108029695178489382851449346005699370816827743331797806943520415706192855451279414665175913627875156097374055054067937903739516448123289861473390985811069656163079030536411906057950742366498996351412877757113320066484781411163939929977824462370847843790204712520805084347400532392165691149917045720510080308507274129728849003487920616219203565627658928395629492114536195496273395737569803255169065),
      (6048,189,28,14,3053163711795569330795937054805547594574929651810058312328177035666174698427126090736094291579706299696307354043461090392642911748492069608866318842064360935181798208806446305599067309441919749365620134441800463427421112228729484544063921961535643299516068095483518386251455293726221647108524984856992261147215669623792375365124312189975311752656476710433169309260226986873481083806420565563329707519367919076442658066267342108424878457097),
      (6080,190,28,10,16754933470305198844924755176118480808886766256930252636894883498775111819280287049726938314810872058396074912116185547836370624905930594910887686454920751278280580334514109067252853937654451929465998945739566753974869271881763923152913180005774852413122975184465146549828128131529376624863189236945939398714364980444975237172453660576526295695958649308930984347125236845),
      (6112,191,28,6,3760358719850902360958370751377168517308681134898311068508436230347618182828635864008777156939746539981253549747950879736420462214710113134368534378614840431124083997013251869894938582892964),
      (4191,192,28,4,2174109628501754717214411964123059070071210848240100387205269744651299936967587039099709561967890760232568870869538709734),
      (1953,192,30,4,3405978062247289389507035828153946927205036667188727234043043110062402057005685899817175510144202302657501384157686178674393710),
      (5222,193,30,21,6881098370698317264683353959186916304958822915815895703580446823452442862131975805927397470438114512094408479397139939273855190625980028265780595504501026412759604483994571332300383002643004269388236845861168457260917084376941848051915005199268168502052661776245210707922013667058014546198827430706431004666482971648080734610949710312629456793951395643822759890392386225671880447167632148795028881760041679913179660429252496299617876842237098198747753656745954170132053354458582776076044146738615661234505412716696252974123192933895040629264009049513439555355336569426397458881927533081570291550765343869724431524093463325107494423954245099799556104400632310848294433384666978394312343451930025459024705888270),
      (1,193,28,1,943912249662914560),
      (953,193,30,3,3736861367834442274653933334213044456678879649697644578),
      (6208,194,30,28,928032353749792039081913247286865713823545891467605973013279841286643930339044789812628334233177454609514710683659098803617944110754086869835606541421185428925327474625762298364164564412737658814519509022984798907761077986722514471201710146788315849013841697919368894286911198219400761998905247737231592419275341577764871451581922277658450549416574449036538544518644170352511678499607885332500841177139690236726058654976275639647990681493844499115014374375530217666680254740055761538106380492403829546195157364958090338836221646922514854448545396739462065890845700353498364927065014377001664972384110054154183705223842556005221398918324913666837505085739968459311350254923621361400019194967023517498323078126238035653147370839035048698619587257325194630441649719267106121470651913719969136971061754007409528683491502784488100140084607585326688859040681551933311118511296430747712232745624715147884828836121),
      (1238,195,30,2,2467033033907769687437902560707176576291508169159616218479553962082717),
      (1,195,28,0,0),
      (5001,195,30,17,71559494307688891869939117588676363752626732496262852297200332990593635643333867187256760120370522239446009347804529492103897608269520625177763885328043792716872848805184522327917240277983585184054995958520541377043075677065985391274446553838256500056438330908415758231455170843133832088458639887045181173032878132429951129051361858342772171701707165877859433972789115411179752565396538245128707466153899455727798953103831511343883772991531571731727601338915895051966994534091007737979793786395814652500439434745678226951170638779558005274614521741540214421426893583711748215),
      (4358,196,30,9,20185201326475046270381505330925076764831105739048122953387718007602225791815945296234993182079231463212246616516355840752681584583524459007955219185499135157397872873945729948869487354462456994854047073868723872932096597633099808723579338537759098450216881360082560297067632488531775603557580324888982153628636497546567955470120190191285737172019572196024539249662290094900811150415363842541592872131710716764332),
      (1,196,28,1,970995430838779904),
      (1913,196,30,5,698672657899510543144293498489037867297316397443820712402697801323640210714414446058088614350449108065829905225692151423253689505456259477276898557675561566479),
      (6304,197,30,18,19137384593864190605106932706936006298775410768501508135317519517110240577390426123077464738913593883941666117644443233805758430371714628139301489584902035246389763378389546255071476819172205664144873549604484884194595421068453259141032195140919327937397514603978576906732766794665803734085878604711129814489664613724154197205541977820472929685633008597882768817954192297276736405144299215920944686531965058524641320721626541810263613929844837053958981173302717321099442213674296702945186789440041164447617161475677757961922226528339617020223621411662279229115736450518888365490241),
      (6336,198,30,17,165029254694783607884530478871715773032080073538995603861473381943748068393251424682086930436804908724337981549407296520408765301348392808587359234962201552653935402079519865677718763222184044286682868833519948730835878471739292685944776279825848503741719699099522960478346377023313271342229219516193281972317972107299740377080623669736967775575506071166865878243054391450194462757239325528395386463241079563466346562870810858615169221701832846080573982722267536495798768215133938283835084784430),
      (6368,199,30,11,494048596371436527782226776256816431510550743748555352384994705095415335152143242724870622200478758237323131416349583874343949066456213972790650748331013835719717342998687365229734694705422132728940864086528868498230998533629102750646073110796602438436596541682046822049049446506326059495156066209925331179735545951705350673678217061885801747275351357744992893445967130612379213027289705288881004018396764868473037171875097153395736760016419938041105334532),
      (6400,200,30,18,2154959912253786631691663669929710589655510720404446818332903256813048210095185338856926298042734571890165589660870935614259148938586429742676027240885240896280992959756839526344644595615964500997326390830593181426766566609795485675394109050570147435183710456526924454585258201128692746659636758586905334782942046496075153268517056516984887269786910354819432991903297099060371524269163252332445565398751636748144942504106384700326398571546439845447423268905198679493310104630409123852577044839877250294229526442007720540305920333846408661588151840714038508255364392279167347030895596289623955988788980228620649032044941987576212648947735197308035768279857855117156870),
      (6432,201,30,14,1870824505258460137712613786356407358011143010177342366576592175941943086385231103281662273521728026978650694638909151236339587764500362253073844701323693776998221691564070482716438185327207958610747379888576488189171246124457195323533594986408150305746820818899066374914437349934722467333029456725695976512992085869330517364599854918797244345770094376157917382284432492701775365432994472315013308274841760127667790099306207426337522165308939719549123232361663512190838872341747643005582244926803611166609025256014865266401165935153424260106178026254901429060008002911882697106529175896389204839220141028305061053309125),
      (6464,202,30,12,19814105266425108982665178553665377480003782363646472404763195250481345625242699111186385611940967613417361253800459670703118599436084466539006955067666588725887733773474904090350434290807227961920886196140956708032719243482928863271432825511130584648955709803461346542300104697783187236230788252172465813253395812398383279070988942514720957514594138228897358597655469652134962151480),
      (6496,203,30,13,9017255367374895428267248923621681253640805142308516660714695578966417348739409769540545661561337691374680623510659809713087177472292731683945328297707271661796602108072326972030505410848730626148453867540544491769379362817820299425322226837862269349048518025329174003972607512226538674136515965714660940068627912378218508516519139557926846968978694976675722845055651685814943512493204231375254031285228268677926028825224281588918065791889990279163985528797119489934840903992609142317555876228246244770356659246890125045475822660738821278965023668978585),
      (206,204,30,2,38430245656474790016633540332045014878726959807746120928583982074614019216359055373)] (by decide +kernel)
  have c10 : window 662803 887365 := batch_sound
    [(1,204,29,1,1038560426778705920),
      (6321,204,30,12,9468617999385164860602375143194195633225410080895596465639251879969118943638513887768557102120026905259162434551955098737329265497337241418624355639977530301894859336230194613491143761266367781222345637749088974967091243115818660876337280971101773646402185788198695377646614779129234279089829049526222595083903149014019960537426014698567654833714127823872561993424112352527345251996406758105141232334939966320435250814369800463413471277851739608158933488520361189573506514495551637147565986280332847125163654524264140274008079720029858032596654983817942942054751143918118893),
      (6560,205,30,9,49383303578231816995483527428188706724431040008229945406654769396372860527322383606723444184630779994327508596430694302336089788969731009313290145299615955617087828309206981257201572383274020346707193897599135494897879468350744256554082882872412869136277337973619140449693656337531927392288556860481487645),
      (6592,206,30,11,1784411083229135093768360614547509726067751537132543892144021037604305339608714313405343611730287172417828705519450682968883119920660579423800446687756522774417478036743495465130169415542007612640840397998331991459107575965827141279483195109698255391216536829059842646412344707460987714365054999394403903651375505453276232048708529122081327859616520208502424727219990290986797838614551905212329929741171077782035623346103708827918),
      (6624,207,30,8,54417410165811761574709305809954174798813242052190787770477800287482987479034327535422900740055716538274233182526652210908375040081980875612631869525790410024956930015257678875089389127810212478659093178904444432530304003111164875975882065078936420),
      (6656,208,30,6,5877563254170980656941022428918507070958419619823795062392707755590106049461631112542931323718038551308903650431922143548360705576289290843686358978315588025760293835155800436739442801),
      (6688,209,30,9,776213394784227903609296724483128668185577050825514665952555772249589447053088077017283402217534338706498939145197758818187205650752331393296685231866102870151937439545744436315075365300385056142695932963938978869266641437197198156246968736088656367042075573451118079694387092207024258092270398987709806000561414582601139218764284245),
      (6720,210,30,6,4798031094994608518461105063582875044166824822947631981924027903113613446437626856105710878728028885116894185694210750611343302500322941412274365948472845214373869676253458335009443473378211901701329604004839629),
      (6752,211,30,6,2857602036365332337773784423926015691233469614127038499529810736932764981061662550143883280354316591245650112071111959895884035577748954782230208746934844755841779054235907277273),
      (6784,212,30,6,1757452955499055898975833525976341500931026330005061600787228464829416254883399242590412078205856364142044986150816366936035295300318621224671576791756159253202026133198408269844),
      (6816,213,30,10,57416085395465761145411568396060659245193794515063652059582067495255043321142716722835287378007245623222165449311804848020122145234873103557789309221052672465673151485429947066060403395019975684741204424893835991886418143985478906032944157254796092462036382085486713237971865949694667023754656618432259818552424306105941303354245632),
      (6848,214,30,8,686803396676210870571359674378276874222476030909736561227195394350986338085577225681461906468332650489638422706222890540771047033900448379536523170240072840637664005017988565653874673352102388182),
      (6880,215,30,4,147345906411145506081479140794653463162975667031452012158669301733949507697911878),
      (6912,216,30,4,1744858449277649587640268148263306107459245340636677829258568676370621084300685755302301),
      (6944,217,30,3,1087252961682974704715465809492204320607091378381757046434973016697285576590857621477299017276651278483079293),
      (6976,218,30,6,615289084733790050185408213821240702009112734277135421715166902501891596381140484501631163719708680089148215878844084085152105019190418654446032865270678785794121908138371644970472138435738227462065804800353224422505036282015614864101427919327380488),
      (7008,219,30,5,418795437379593801949858773285531015609915831617271791262385499633184610304979798681343416548863715479241110007184497080608987326892245068),
      (7040,220,30,4,926282227859432035893551783919140184466145884888900482661017046111572949773397641442534393278199095918123028346181393831716434856943640761394364589010451859351213044011980128571276),
      (7072,221,30,4,193624277399554337622573292751089445886452915146347239303712449747907660377778873),
      (7104,222,30,2,2872064242751531154959933615373494622866054890047330078705341475864797),
      (7136,223,30,0,0),
      (7168,224,30,1,56696079169546985956356),
      (7200,225,30,0,0),
      (7232,226,30,0,0),
      (7264,227,30,3,499995157065114343314997138722382495186201692586961964665335498556361826871697362905055215769425608845),
      (7296,228,30,6,1007164332193180981071195354454821141700442485868822630509265750830654649761205530761063778965037941673561077467729522012253677442155072981723182377589397331624134936218402039751092920397587118011642676017267298974722780612966553234211083441573799564),
      (7328,229,30,0,0),
      (7360,230,30,1,19297284599326751455472340470700),
      (7392,231,30,1,362662919063753356),
      (7424,232,30,2,3571604418970050667398472332438379366994572),
      (7456,233,30,1,19295040890153284827418214828345),
      (7488,234,30,0,0),
      (7520,235,30,1,1096930147901134661)] (by decide +kernel)
  have c11 : window 887365 1136037 := batch_sound
    [(7552,236,30,0,0),
      (7584,237,30,0,0),
      (7616,238,30,0,0),
      (7648,239,30,0,0),
      (7680,240,30,1,80588515810610763768044900917323020164),
      (7712,241,30,0,0),
      (7744,242,30,1,916579417061869341),
      (7776,243,30,0,0),
      (7808,244,30,0,0),
      (7840,245,30,1,21433853523035551663928657348972),
      (7872,246,30,1,8677923001547979762969549511644),
      (7904,247,30,0,0),
      (7936,248,30,0,0),
      (7968,249,30,0,0),
      (8000,250,30,0,0),
      (8032,251,30,0,0),
      (8064,252,30,0,0),
      (8096,253,30,0,0),
      (8128,254,30,0,0),
      (8160,255,30,0,0),
      (8192,256,30,0,0),
      (8192,257,30,1,488825386511648985),
      (32,257,30,0,0),
      (8192,258,30,0,0),
      (64,258,30,0,0),
      (8192,259,30,0,0),
      (96,259,30,0,0),
      (8192,260,30,0,0),
      (128,260,30,0,0),
      (8192,261,30,0,0),
      (160,261,30,0,0),
      (8192,262,30,0,0),
      (192,262,30,0,0),
      (8192,263,30,0,0),
      (224,263,30,0,0),
      (8192,264,30,0,0),
      (256,264,30,0,0),
      (8192,265,30,0,0),
      (288,265,30,0,0),
      (8192,266,30,0,0)] (by decide +kernel)
  have c12 : window 1136037 1295045 := batch_sound
    [(320,266,30,0,0),
      (8192,267,30,0,0),
      (352,267,30,0,0),
      (8192,268,30,0,0),
      (384,268,30,0,0),
      (8192,269,30,0,0),
      (416,269,30,0,0),
      (8192,270,30,0,0),
      (448,270,30,0,0),
      (8192,271,30,0,0),
      (480,271,30,0,0),
      (8192,272,30,0,0),
      (512,272,30,0,0),
      (8192,273,30,0,0),
      (544,273,30,0,0),
      (8192,274,30,0,0),
      (576,274,30,0,0),
      (8192,275,30,0,0),
      (608,275,30,0,0),
      (8192,276,30,0,0),
      (640,276,30,0,0),
      (8192,277,30,0,0),
      (672,277,30,0,0),
      (8192,278,30,0,0),
      (704,278,30,0,0),
      (8192,279,30,0,0),
      (736,279,30,0,0),
      (8192,280,30,0,0),
      (768,280,30,0,0),
      (8192,281,30,0,0),
      (800,281,30,0,0),
      (8192,282,30,0,0),
      (832,282,30,0,0),
      (8192,283,30,0,0),
      (864,283,30,0,0),
      (8192,284,30,0,0),
      (896,284,30,0,0)] (by decide +kernel)
  have c13 : window 1295045 1454437 := batch_sound
    [(8192,285,30,0,0),
      (928,285,30,0,0),
      (8192,286,30,0,0),
      (960,286,30,0,0),
      (8192,287,30,0,0),
      (992,287,30,0,0),
      (8192,288,30,0,0),
      (1024,288,30,0,0),
      (8192,289,30,0,0),
      (1056,289,30,0,0),
      (8192,290,30,0,0),
      (1088,290,30,0,0),
      (8192,291,30,0,0),
      (1120,291,30,0,0),
      (8192,292,30,0,0),
      (1152,292,30,0,0),
      (8192,293,30,0,0),
      (1184,293,30,0,0),
      (8192,294,30,0,0),
      (1216,294,30,0,0),
      (8192,295,30,0,0),
      (1248,295,30,0,0),
      (8192,296,30,0,0),
      (1280,296,30,0,0),
      (8192,297,30,0,0),
      (1312,297,30,0,0),
      (8192,298,30,0,0),
      (1344,298,30,0,0),
      (8192,299,30,0,0),
      (1376,299,30,0,0),
      (8192,300,30,0,0),
      (1408,300,30,0,0),
      (8192,301,30,0,0),
      (1440,301,30,0,0)] (by decide +kernel)
  have c14 : window 1454437 1621093 := batch_sound
    [(8192,302,30,0,0),
      (1472,302,30,0,0),
      (8192,303,30,0,0),
      (1504,303,30,0,0),
      (8192,304,30,0,0),
      (1536,304,30,0,0),
      (8192,305,30,0,0),
      (1568,305,30,0,0),
      (8192,306,30,0,0),
      (1600,306,30,0,0),
      (8192,307,30,0,0),
      (1632,307,30,0,0),
      (8192,308,30,0,0),
      (1664,308,30,0,0),
      (8192,309,30,0,0),
      (1696,309,30,0,0),
      (8192,310,30,0,0),
      (1728,310,30,0,0),
      (8192,311,30,0,0),
      (1760,311,30,0,0),
      (8192,312,30,0,0),
      (1792,312,30,0,0),
      (8192,313,30,0,0),
      (1824,313,30,0,0),
      (8192,314,30,0,0),
      (1856,314,30,0,0),
      (8192,315,30,0,0),
      (1888,315,30,0,0),
      (8192,316,30,0,0),
      (1920,316,30,0,0),
      (8192,317,30,0,0),
      (1952,317,30,0,0),
      (8192,318,30,0,0)] (by decide +kernel)
  have c15 : window 1621093 1870853 := batch_sound
    [(1984,318,30,0,0),
      (8192,319,30,0,0),
      (2016,319,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0)] (by decide +kernel)
  have c16 : window 1870853 2132997 := batch_sound
    [(8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0)] (by decide +kernel)
  have c17 : window 2132997 2395141 := batch_sound
    [(8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0)] (by decide +kernel)
  have c18 : window 2395141 2657285 := batch_sound
    [(8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0)] (by decide +kernel)
  have c19 : window 2657285 2919429 := batch_sound
    [(8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0)] (by decide +kernel)
  have c20 : window 2919429 3181573 := batch_sound
    [(8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0)] (by decide +kernel)
  have c21 : window 3181573 3443717 := batch_sound
    [(8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0)] (by decide +kernel)
  have c22 : window 3443717 3705861 := batch_sound
    [(8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0)] (by decide +kernel)
  have c23 : window 3705861 3968005 := batch_sound
    [(8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0)] (by decide +kernel)
  have c24 : window 3968005 4194305 := batch_sound
    [(8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (8192,320,30,0,0),
      (5116,320,30,0,0)] (by decide +kernel)
  exact (join_window (join_window (join_window (join_window c0 (join_window c1 c2)) (join_window c3 (join_window c4 c5))) (join_window (join_window c6 (join_window c7 c8)) (join_window c9 (join_window c10 c11)))) (join_window (join_window (join_window c12 (join_window c13 c14)) (join_window c15 (join_window c16 c17))) (join_window (join_window c18 (join_window c19 c20)) (join_window (join_window c21 c22) (join_window c23 c24)))))

theorem low_4M {n m : ℕ} (hn1 : 1 ≤ n) (hn30 : n ≤ 30)
    (hgt : OMA.S_oeis_a095811.vals.getD (n - 1) 0 < m) (hle : m ≤ 4194304)
    (h4 : ¬ 4 ∣ m) (h7 : m % 8 ≠ 7)
    (hcard : (forms (if m % 8 = 3 then m else 4 * m)).ncard ≤
       (if m % 8 = 3 then 2 else 4) * n) :
    (n, m) ∈ exceptions_list := by
  have hh : ∀ i : Fin 30, 427 ≤ vals.getD i.val 0 := by decide
  have hl : 427 ≤ vals.getD (n-1) 0 := hh ⟨n-1,by omega⟩
  exact batches n m hn1 hn30 hgt (by omega) (by omega) h4 h7 hcard

end CensusTheory

namespace A095811HighSieve

private def bitsRow (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let r := bitsRow a i
    if i.gcd a == 1 then
      r ||| (1 <<< (8 * ((a - i*i%a)%a)))
    else r

private def repeatRow : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | n+1, k, x =>
    if 131773 ≤ k then x else
    repeatRow n (k*2) (x ||| (x <<< (8*k)))

private def alignedAux (a x : ℕ) : ℕ := repeatRow 18 a x

private def table : List (ℕ × ℕ) := [
  (3,65536),
  (5,4294967552),
  (7,282574505115648),
  (11,1208944338697771898961920),
  (13,79229376162450435096675614976),
  (17,341611615199132987728762065386949640448),
  (19,22300746532971277423961529006106161811881984),
  (23,96156582933989980141566613632837546655061796051746816),
  (29,26959948280390401500130631370276078692538048106661564579587972661504),
  (31,1773748916848849002976039621320312968522317543552815116878446155960156160),
  (37,497330854602923510536642006055292686908800542610707128960238818729599362486586470039808),
  (41,2144330863092047924478563540481360193136406278670571778037271873018730540410414040372564069515520),
  (43,139984054729939436982034366200437605285239893047716254253532613973432584619856104994119545107408551936),
  (47,603584653603803931743033936098798156247416718168832009382867018751684456823054531605203046788133177955281010688),
  (53,169230338097371742931492823601570493323144662690301893723848314386874191008996193576799329155321135956771669485213636299325696),
  (59,47634832324465803575038970379808270661635716998256767285838124770366274266925803220668433541898849333768666497343335380090295551224853889024),
  (61,3121796371216179812414977479591232432698146927543547487114554505118675138308500794847365338163966608202176073798701708345366012360054684856090880),
  (67,878694152871766937532654289853587231343859222534222597541985276915236344681341786348497331124986943395807312827300171925386979896170413681623870691032948604928),
  (71,3788762277467886930128686436520243019268830351221246958943031512154871653492075657971323275216020938197599739793341657845589803187386524424259603076320962610634938122240),
  (73,248300324558549341282708306354089367708398651588738135571717586161876803115256856660743969121612470923419450097029483551965978433949574386153132452274449729858073833362227456),
  (79,69889265812526096955828254634430339745014120994517893298348746091157685007652112310303415833153880273639939141103638556932913836617993962686262956667446926546413016120807134123539933691904),
  (83,299008688579140532923044779944308304092285221848122135322103944633017327390597101517984003355557743731500380835499909901158974452538225612703194131582517172050672371866704820293776998034833156407296),
  (89,84490937954672793988371555556038031765003805042735020491552612563322856260543406197592804998392766186524056167782598507872433029443676075624899013102003106998447170539811428476699675769068250611666295476497481984),
  (97,1558606398183546138409771002032443852139085365664067378283802515217503664523758564795139663041073700897751670944181591758371795128619789185902447651832145274221801563182698417007201990615457370705933648627386356171443255922021957888),
  (101,6668014831883068519521571555086054810698880698736759009217851080231755391219849541370568626060683935632981204705456590987714287202566519767143396414333386150819970442484297881014601479726452309034355410579670424732893486657323039693570310400),
  (103,438702031614964309443498011989802182632474965950310934571785171932492707559869636684604310249421676079041169713244934545019798456967115215380179653866992818963799963887591767487820367362781545095230928200526546125501948059126170181234214406455296),
  (107,1876907957975811964098955876357169056891206997266326744807775268903100097889792200222366774596283289346014184434182792413815667893722358605771681368919883336932206021668842777453071468129646324203893167174636874023772633809123734507515448011049638373163008),
  (109,123005039962542153792631858052729228466692360685315260264078253066421492279410090263808584453468867118241494479627238429990157452010405383255502399492809236328750374564108211608216741061088635970445569232549857454377297480478930067130207306747787855802964902144),
  (113,530358213136723688083178950795103915465035402573504108035345324134386160403895009992381916008187219336708641186857530288359165662681772940906607039320444506804442903155468579841945765946964960907911640069607086437044367558023401552706967590507191788396416222706725355776),
  (127,2753777283967945210138036163895638743125585539989204489874671147446703418753832867421033482417350267295895253086673316881382436133362197836318787792128716370948532163498262702352823586628350186147613921748828762281434362145944961859707061381023365014672087366884303137027657088325546008593537768020246528),
  (131,11781542202914144460918190123410522787601195519128220852584381864710075714949797775287342610886667432426492806290906409011050115224948460504990189990780947352903995534533676789796154419124368819826576604081500827006053501705037283518145052711414680304996598565781509291425415387086645279368067776434392218367754240),
  (137,3329112460057107373644814140388739157217413879723497960469365696898174566375997866469403652598978319977208710327292994500001162812408335684913115327361735427360630027249971370214052077993243676772506100510565755297018318566337008413832326410012550524193221533579716564107595556009075652659845972909236345291503324649113010635008),
  (139,217327777652444941444682667448162443758349340281579999763092743628045967099037561072282025171617074099468985643721115687053995594928165316774880706460941128782314049562248264227665037679563126978463940463467737894387312719698159603780223729720135755070039131052298557212774669015124753049038565589712351015089451627157872180962852864),
  (149,262733161723507890807669373760910249501874165837202410374704223665460285895893120241415438633565429933774207892766650370483902869126297870703011762558302492418821083679360542725131957977983192286311240309583100009459467929489855027541241624705781251502251492248553802237070534573312799980457120597781093704974826683061244256552841792076405977925367845880064),
  (151,17285740172072598921115648742642451494911329215155457480490845753139734556080562107855014889964857700021570431201187809248125931896830407127074206420833158573814935851944025785392511054389182517012350339395180861684370481930981163955693715280317259051311951013247419903187174991173217591693490826061098178494748485611173548360417038496074651324720509082696417280),
  (157,4846645345663388994787118219301200183601725874636740227819806227957200266094551884321424308738217589505854447882163838939749099195513437307928828695638607754265517260921026426187980765909245779436229100676101374934007782207689010507735819609022598417380004971293987944021077267667502384043174165122669465374928413368122729023461224700019210294726236989217578583124948090355968),
  (163,1364188569932263109558583258542590065983995244077273440683407048654096115432820386152860175861513441149863541145698309836476876528222795973292298049387679984025710889673419818697982909220046118954206869971667317148587579381883874940142328271808684320144918277517804557128901708649904006686367319662012339728190393668658739064415647062867959844321890115755181214554034686724886480971114807296),
  (167,5882121981831165405269217559056127321395599740654062547751657827253356938386542465204369555373459412362274184348469262462370480947597520736265402036037660347569893413901749471622155336924605367945108268790145128166991746774633652752045071983205667033782011697542604046621139652580265925809765698677129557231991499903249378334623039366958356791575561038714280713213312125567820062330913655746386198528),
  (173,1649202785014270049127662332873254672754196956762993767961799179667109858711511583060024315408812240071924756574975245312039800140906491184015890907790608706493940872152485258207417273767404983985694994057199659356365780026422305412300010525182611088946929630266547052429551329433626914964338009895146127661984271589390658394418111812349553668968407480800581983526082917596174534029779773372004126812210286978662656),
  (179,464216398882304533590088349003767989462800916260335075839847500631933472347944690655268715339897469962908096360610372906848773887865014396269669860101874566238563137558846271425534334397777136657813825803173166529735054120558848454682390352203696308462964003411940800528715344990332359934647602298722421097494962622234687610999571035291531226032455059644742792600843186073993596610548935097323967284290186238199669554654287560704),
  (181,30422885917150709913360055205146856813634446954534611319414534242701613050396264807057322212518623123987633200278794146451360538310269537764041089130655304497650688736962932950489749725286204901165056365828467256732789412848075280428881714051873351417770851092952300283694888905841556913139138199773452535127002519565169363622259882640393877995422785752896577956579790869926487258328118525674964367593629978906398923954859126485418240),
  (191,36922678108471569529411607325609133182107384018270434070241332742698535324148393131976458743948443599770408842603559401580295865838430095634538889350303672104140147226011415257563820346706438015060225806348507371220724408739667588742651412517965278951525225519523204049677890733784346390434243591521761554314504244799661439490209494469935698451805384582814526573375033847758625834494710661647960177466422747744664387942407049490138205225725492852199302103040),
  (193,2419764631955606750061993379374321171439236209413474201074389331384239792355698726711070936421125059563279309965292419062259159779742298960759985129068817609520662536728724618838607184947805267330963278895107187169913888785401404659645126230665667491374821117708017008375563976542378102775014304320820175751091258869309901724967895476082509072051881637394396292561265153614620952164753571041413707312244808899119953651439075572150911514441634403402772881472553216),
  (197,10352213663817658296216110729448580369994693701515646320636541991149585605216587967256266050932760183491811274158902548190602631345546669852420466946604447148856669860022986814879462566190865315822591070005242341342961974054297837294231220907795468971754726643525027712694953585268890025509953504630963831342044072298745074099017075857164777626348800275895343809945306240395749108313396261727274555903116332378418546423481409874205233960659152790368898714932215409574674688),
  (199,681092841369271924330787424734614273525639902745443538372188952224481952780610775992078452040714499911412241475374997501583457434332086324494978913438122036601103212319523211420727247648522338556245068383032167364657934391809399092409383519820188094689589230414379554139324559837506854843550108615948388943747013059084261001709682988016628945579563037093755192426456413615503083558546960666011308638223134756191272667499239019692493187624995885117105200252530637481268744290304),
  (211,53751766498036612017974669625665695836959986287396744477707843147395163556170921670366849558206105188320898830553397931483225397882252307732570679955384229871018780875046310385792663325142762586417538743575385636740458386866216320600602249727867681777613940031180947860612582791834099549198390509846594182344029367053413343897659524990485323334159174728055990647695044867824969000473150225285552284524567066726087840754970892690976315317785146762276271876374666802817958457325795071098255563520203412275200),
  (223,4275289055526957051279806998549140395640790737121668838260670515075431420374754454212903389679743311588109756978186294351687682977587757003467666189477371908714516101130446570224628033300536582418512325227336645868467901506468555177684845913417490066622456781466315673324326886424741561552330198204267285884013988025182032634561991289381380981244356081843590687125227401352580904486968436569395740582507488199032917434911631343807166121785673829888268711831716823033065754684132145626677651228802478065606842949844609288730784663863296),
  (227,18291057420969905971827734317469128548764716039367075347365159238012988819566775359749198919684308754184621868073777491923857672688410507988787854659239197424656919500712931802872228355379656741164361134063827074127561018903449794586571811658987097929855739952769219594103191185943728927767456352387798467997980881463977242303888479329152148161168896776865698390951675159857712489962706513387618214517936472629395746419496837094121278414448240865632891489624861949743829099902005758954114401362677040062693150162233761245656895652996649993699328),
  (229,1198722739419774610743864232821811062013388568169865980908022631372415350404134619683713706439690237834501775807463142944914795616164456029881830285173584873960253158470642549933843383499675326304097299029085867193537456654496253511574556261528218746842376434894104896278215490711238187801524472137944259370273192203009630204579762660166246791417647992031083418075137702811742861270048247213966479582288970661690334362108866158852338719737415076152312381005997179117072522321780565452182858323426737598081816709946676760293576916198943115131798683904),
  (233,5168507325542380413625145945185321100054105004732510976480469731594242643726227762614824427097128317938948112793602712786275833024858501151125413944252337647181008349124543984257928684015894848125812140455683706106937874886413375856980950997039224597537571203602230334068285736271031767438474494128638686382042748820773789725660340970795854377908344953545852201039024279437275176672374709208845886893284875608554035496153459751243255548833609349490716795976861442009720323566960215615510445814678557035804064977286284945651159273500999171744528621268363182336),
  (239,1454827591617475571663184577833380018562216473942747237173494952296961305189238450701773220025069403099812831944786385255764418715480874649323954721633329699927527194684791997980920020141730270636209851425524350424010096886366786982222178974643765072997409851393101774855634010035080086195387676538266258222891071422658935450305425518422630402621732808362894644047947727777682509690831967566004371147454012965854649500467715705492068270327322999648189795801705587040792637787252038207311939847833279516593667746035759992019586273195456654140858680796103817908959591985577984),
  (241,95343581044242879064518385934598347388530093786772014902646507724593085465052004679683995401529550216692570215095627725354161496406313452307263004898863045838302763192129572178717170122730839572556074144578098514984570849087108906212573480217809473534793031523821736377996088083769043291012085848065502122011643130989837178540645536834347013690520877995671724004690181433285385309123324820507500039432912737409837326710911649494118199322767345220349204728462989112044199681627816535953611035318465219986355973594146504540273307095075341630471551204693157949081590409612050366720),
  (251,114814828305959623091374205783161684788417512272441843148930375708346146604996379942555829974894394821424664833486395914004305378632933863549855120325483040200936510392295228428963284068747114734694275307810342620026874866281372846144069735025234171746456842427207527370325894296338229274591276013247605277596352258729022785271802480308532958433994768755504795608500772627284428706789738936136924911534640261362030522289054720512439202192069477774759078125025282568268168064301690275885929327041588143184646494639883630931143777583596348548647901125541541043081980525646668588812005248996187418912686080),
  (257,32443246302520733457858521362334346996908539820900745166467313737833376023885241925938315356723953609836010401358298689734622259858816875112261777002386201710253636590018766520207586551151104714272825311162141185041117340826262535616915076773261599290164366719617373989207014756797916765859736517358930435401369941199385862106542750028645312050336660681730110987212022190237982042268634526920249845565001282107769469162215123667167354329684603567608187370429185239653592227261514937978310468511894194739917873963281320036912961045212090462449660882199865438406412991760745898788156486591499903056940339920190702682368),
  (263,9132100797912553901691755702980378547963794809149361704691959370208059221464057647238086821234603864342352347212734189431244849686315552649029973844095461765211560060428508173616981808418944841094853857727200555200308791121605112668086077370062736648175010444309274281772388463507559930158050911466852531537769883188088898491347487903943735319051890479045187964067902685135385534985775409093056750360772606961000022931976890284663942025016092247175169641383754290298093152599522922136462294390554086197259396221348059775709822742259754170383214221697333441103091865528683951155386960643905933618174533476811401519315928337860263936),
  (269,2560417162203514282996248934692871885186601229244250998094350914709101595552015687385641867275497579480308121370325873276629988577441437776380685970675154107066455790306277113166660516722809347718099890754305253815341153393979820871065032683354595916345382585573963885204551229260979874740198178349385797869055853646071421383045486431903905123802673390783633150171054722436647743183132417119038800532596186568143741737647150917147813369092098402275399381165127965142259721501015243109928221219351344544283294529697217057434895625420427122342938936664326776658084344077651108554271307906643200201487687369476090499596792278205177906949077197652224),
  (271,168454965896319525490728598834811770730857375216689928461173850572375658010184696382197549577368733478728800329246606807612744973432984295538503937641166585026337236662603509573959492406491505783930352253223129450067239304914639496903238772954577712659649940112169812511443760064815515878799135579067907391434328754511581050129175000201568894191712049519408675696601498414149710178728423298112485491616262704595745669163364961244448361492876330554950415881232381859628268045057784216497595181188172457617575122657060765042880522304500272751156098976999043495520487572205863274929258105957582214097765237195335714643131440637222414873914686820895948800),
  (277,47232080795380184341195528088130510422299938387059345000453057189994419507090091563519808159641116803677981528877870650556752036051758619349978400550803521388051095834488104633460637213813131003577507878456382021579241760314444261361946101226531837967568775184078463045945989831606913772478430531655499288273975319618174422262337520716712435150733660689534923178922616003089847634069807478141580394482484983821520717238030070707297795576770977421078579370353781192386688473695324791541830269971693934205728912459875554341051004095475391274331495628037208190132040570950527051672052486067914811953337260739424086732951624122374396039732634766099293451115232831209728),
  (281,203649557714362488103582174042845964915505594364749552308959489322251245266593050796326365137368987187685794421262850703355642656272922362708782017076923137546364247893066773903450062814254056759302648248892676410060876965925101261578545776492602124831588823492216906893701148136989133153068129818506725249749971522677168908118229733999605393623976969116701678873395344527634880341377746175561208144623710028648126348214622942092597847121267928242865052760551098727950354776757257941987191554076688501303863725132141872133655588072709603832948776832878252314111962945034592801330302898220927102420267763094888971202283577534833661991616823273339001791135534039741999452586240),
  (283,13294445984752658407278488426123196859138354862043009403769779695610436696774173842088270372409969041035095823603251217360350941633718049826683370978060673670318926060861855577728084281397520745243737906597591107011416176325315812341284373344568746150481235111700758565411582690713060316285063214795485660801089781443278437596485130638127862139954159426370720061790700342624673066943855316141804181360764809631025078642397000031433890685080529077152092274342700433694083427199339055759086612379429961511821419236368434236915007113741515947640841013323783985719662128658993192821241037471918658087311815658122408724862373741104407489102384939734150752573435015417729768203076304896),
  (293,16071999008439466342023411084805190829149503009496126109796954296895418260459753507944755858974257860836603349365141051680447438057127803919383039856758391183613629185529564560689104677973597339938734711538717040916899759236886717976562511007180295922219366770850687040996457633072103550616148972437712659322170565093147275239267011176944031580055540749875061234847017847482859314304849574324624374870301235130587528098636999282331901965067009696995417772846323611657357634244531354606147106335118852948079785206695470689815165151894743548476424444078319727355312108882337653715279766438398798879862192076469808935410236327859231868411176666176317044003716934574697101922983952660135447594322893115228416),
  (307,83450589961895402162347937987408755642009580244958153278578274049732167653902673763346629737959543756812913384399299355994749126406811143611873793279751349026907311359920266039108924637969342541286042006347399005720944930639576812292003317877278269620248883071110434110581053981795688866003651874833089486000084969731998631895579791253150822714272219601133733247363605336288906195833263936584654595271165893492350998968814675244239383009218765898254520850300675003073643551501767536629968350771385912624716600615571599480510519102903669568697055926935115039410687231390169998255973216107245891587369911627022397408767644648788185283045436635938682563869484963107876439217111773380060813118460219811215438070760312075339477300860862660608),
  (311,359823092308901274972581676345260500373654702304386750107530887835572221435609841948123937625838415174576199115112118717836981058284441530486849312686192134693640975268681306498833402319102507884957482070259527427941990145023068776918309137734129084697723341167949524418139708875500295891096383856015422319916574457640741938488020120115966785514525175023678155668735800528390708354104705006889965820223258961207738682476331753574237030333125172289670063948582766898006542772936901625093038379561001177328180536540830674607917350684784552227529045600783852095248452448299816363054143469913792488485832600921793533848340646641551338493554661463889457359176160704565775779256443449109946103098254731574949363971842866704728293470540241066219997757440),
  (313,23581366172087052968254234356624208366455570844986156130057476939808570344146583378129474269275607263656810107052044152972939538720692173459529485379531141090608943261546053457927603879363974519836332229863429016515157779112208104556887561395135736035460870839028019520076381222004715395809361173928867380347924610597992790168622539708796806110153109409440132598251354335033411837906244187149945254660361685338726199438402553831399552947468867604557545317589131444685853975093593669066033320957196853231910927627388759693539113687660845745950103943672323079090109006270999553153988345533718122425315921924895202812430599417448405260597550716013553227095619489355258375650119203074068133211154178889902740763890363863723983748782503730147723698591826176),
  (317,100885572867008745088474118216762516145193305381639555475815692868373010265105019884623522500580807498998327345885355999690482524090413912850428531748113303017595295356121712039025928196143548288190208972445147642576979132367118874013984806595073237101393729805242914374404464113034918561736748212741348081569794727065009883333720918163302980209235120948318335569606439519605920131260840837973986818752321129936420105881416984248241600858984300280655402123766532693763341866071507636613972761111604951094031926374242458759439001937373591374856102838012257928816219513567877731020760604159441493855920541602796315329008284148289081367169954350984975336797649022831264920903124762813924976285238645942062124588124187603547514818977806295093043429793461890860450048),
  (331,523827843190817256256323492650366657217333634122384718471231876417473496993255215169164038134043285234019277490425869367240885370407911863072631971050121264065053705447237582058631738781361460828189746958095230389471162436223384810654447192820058418898263590415346464485110005407912230893990264297319432948807270418004714689932482076157983084551920784219386651330021403767497947346870243736045392510586481008498672730064619464455575536571114709276574255370582212931266818022629296635845072211464395626892567237946693712462115211651019727747416250578582572370885187017815309216914083782282172735888909041938675770143907497075361917771326640377020216188556623367588020105970870818464381235924396660067297139309092759701098766663346863448882936506783950037838520491242763643538833291021027349954560),
  (337,148022634521596933269591345620528950488212805136900572904851854914671330944640414818588648969982782982710963670813923774060266621060526364686711636238170156638986165661500280414809448833996349858121771058358885341203001569854314890770117788041926736378916818103164370285686682562407382409588959961365925779823602835216738557916786189466610095088706031326455063915668009320387466680336281461839398795201105096426386910159714524754137635092516834153875524486875014696451167057449548863070331453584205940574214623019578281612885098927945098121814003737548327783378028904442558610877298687457357939329351927864344153163841734873343621490069883741065431905735825149371187100913755986641635448624762162194400551940268038865869231144873582672990260372617883117843538702417510211319973519718145594257561524723374948608),
  (347,178252098167899322754717490539266118583297215013934477409177037626303909909204824199809076593108727226586867214155433315569703074874322431915612662814150093896928947546717934479606397201560221933735174116883699438681648047548158740685297789531076952175782680403862369167460527223980517847601661332597801046542861526530469883118744935523119850810261605895823129669591476501991147634115223103224610375995728790786203637187334638378967584242467244334705436256947504759286791136112065959591611610926875976251129736410660975974749060729174862884099955864733135434674289526526857985896786346751455838249227309120229622485999464850935537165897454183335680568565160113480003210993047559613798391809493918149356781457501082374293930664931958952543179695590411768043900976526228620814967491299508096373578926451863711134793491045764736118489088),
  (349,11681929508251319517910838659643928483393122173350720759966125122065876456032515565521549171251927970167164595372898540844477180183963943863118154444892932404890376596628945526884183542157228401819911156590506137411785077564962929620769738129327667381412248424460258598866201585293313024391390018199159677934849789690696883502255304582190684790657144237851936589338364403889350612828200374199892606691106630541574311276247095126095812774952539697449506358470279822284397880928324136268075583863849441957036537907935419340272063017186451346531349626362965970192450063421966944056410434243173937182510626250628236480929738865510690426725437639768962809037664144687459850771802007071005949024831608993191045879955160136835712914806537428912861642846310430013861138688182498439527469639537879743651408059971448282894820785970245934314325803264),
  (353,50368726857631517946842149802503311734156649557114574897296724588025433936685581669423436626303081565678033149126422892798581005531915202247852140867842071325305232832201375337040730484862278278417931224028468073852072737802668518045282285383619860414868281184681966139130090039667550732774230257024202610537026845245802495943456369283274261545806318402027836539585964838493907030980425829425388885191393932677590043696268839756478681381727418016092287036079218425585635493169361558806811716624399163077406849450270845318154765463642640524839152514653930450290927687101343102073252346033428180083878704943899298368357681242720452867918735337783358988425255329398575173561772176902608989548862930684989683084852619971034850195208927672314974779630418513209265434699891496026397600980848989776631669749346115055616305323951247682644203420559872164096),
  (359,14177751712761100539699183628098999030337702026556567774910661313699971935612207568630454980024917526348528360845074909944462116475803573505117371741594453828168627058651124915460296179042743581913847275900668439402940100245183705552272438464805724212311194431500502488410714709181702822535625840951777800981538799796281331462410529932871499878871758994037750273294701274579324630235984957102404245063863431293852504752544581056801643168470806948729069791515035264486937456472975881028032962213112548547386884781071197699502275463261409836911853807625601768373243253328161335141156742718824795996717955198950086879222945553695815073189689150546597555571080700742125026366281547332609649778804564092212393696868547243557106681492434167871073166317333365235677119221607287128775404767773719664389356554922769733630954907911064680816727101286745552085739560432041984),
  (367,261529382231279856218158082149472025860934415708084982466067494818862355817735285164018560302937279781300847136902631464456142805228201699718929722995092716766442510005882934615237350716220274553659027025930063352465671216757056910570546063317882180143343507538996516331108082857580116931155576158575331751791030284687784588777283837215141216255159874761026047399473776611497281897634916214618754988681235605134444234642820417663010653597704389530351181541032337330253848082328861294156048005593371028409203508223435598782714519033716075518074623507045485254547065680312319978768145401701207323338912752540395320861891942817426632525037472924288101343994672776733302049819720916376570359938518908580550511288901617352740696646267925200801349943646901408260304494206673107279807920054653067488580943959745731584255535532320458824094289259705967573829517877947473889054679884804128768),
  (373,73328659971836594928850497655576702452634969153574103778101920375990827002630604791590842421238217397193760317799417980832525961122081239305224743506522464667382000390756491739708343060832413879057302321799455594280783701922928202493046429109407245217203290393282419203599830415258264339880883551321337483121032053753773412005015499439747200681172781055876714156902125314824438945711452875723516791829913983162961374487066334878790326233164203812384660320239192159324186599684729238205767801353992790769805765118480585155310316464902958845602573963600749111183707215500892156583642720828115878350917308214626081850495307676937408718905013967719155383557974807557514992220454516958599872196574852606847637184056500818622184414250174193789587037246942671180967641925386197622371634325542068043844387312626070226681214903647652040026561257000092386884055074300297449490391762633509245155606423142656),
  (379,20639867923248537136267120152296082926721173674322992447397812206634221892082991171015582200146224616250711551364773717643579538628236353197889223334211544641078829969544342088093400708316517095426517316033591097505565432740009236501708879113116598161576327308222121132497820593590745735095431033068168728825252422931945795626934238385525298733479018885497966656387149146728217571857324365066036314929603188801711517846954768388500865964852780390096193491596162943323370736418502527055245079716786802185002783603056177790217384583515188871676401662130002282465738775328933034213202146480686958813551889583233592124463225952396220312152120775810415274371838518314284358015824981020673406633537366418836622638285452291770727131783249595329288678636566453259665143318263211602328840441916524126366418415169874324795143120543668900059026391474768890606635342047595571475207500811307607585726475763656525228537872384),
  (383,88995189859414637951180794440200264999732544657364009713846979140153589747015015822444490131136782861155172236481116015539191079041021139670803305403714149065961928794970424499278201736094871005896529877403131237190237005895024143001355285442286832025306360656610143484704996014809866753652398992448193772783006991014824263724847387659739232109835290177637115729131157022816932522956428316793252571258817125183710722245005216761563135237534522330220809462273918393609069535657343719890503403165513521081089059594380168430461836830649072450196595614409895925088855177370252972307853979112442218609432301209140653652387820605774487071182517794775244189208480911167920171593690926301409586577717928385623725382353947836927695319009361586116439994279290433154196617645017935741723219412828874373126112013514406290809631468259666225083436624681639657268170447148807021227403690069408612390627096127015130670379756452761829376),
  (389,24952069245851020533276806205948219222722197848899121826893580032366249738939316702951283683986249467093149140766848588357343634618513988027548595693324077202061062273065656690327641008545809868423298909608264554216145604965197323581111485617662491292921405306726313168726041778736098786466300765193152176321692406112713554556300921896895258552239837406571800384292346178663799884418686386153384306101619507937960104907758426394500492145751775387837004501244269529843258408647265819549806285746103839407835901835129225651357862664566099216661852839449049805634399559753247828790917127978227521006468069324654594664357186120533363795970936766445501189297322276572226777691155820928386839250823204250089840116399294531013496915049601542997300525816033365902147138350576290366273332313717351331121788038533307254527478909012781453440018115219422466027969575246963605682918285778413660834623898881007400260468080830835216040917952131760384),
  (397,460291458762793688154632447736432686801594444789235937152110010060100357221683899818067167259499185472779014373735523012063093215229130323052330518897522398426478384590904170979034899847437652789424438200981801913025613961316102907295585096567688286697855832609571171604540224366282836479316305621181356548377115707295144164828199920691836000342822292215051969360721707239448570880860100637476910681518203432565197310044067270233282626200998428186464398028772886448123291713555251457300900133319879436204167149500012731145257509169639769391654399523946230331445515173604908703204607361857133100219514173212780584725211981318377043569383735685988232896182515631906998976749220046533228568802933069782501970195077937837476834351693298788355593535634465965648845877033863057244023101299526042565030270519562813586198805221140303781120373583019146752830038697744948775823119766823103300495441696164607741647237931773570949736505440484331360125792287962693888),
  (401,1984628888209189527048779880271070748024061423093458852768061331125746665132624726929904102059698075876586274196506698320520722826252198445372810641439316487552848662801769033597983461234960539567820419875538245952988388575881864253375077208062971289765974855525486914484348012946606541807806455885488429337854179247154836872084693174782351341208219044704404884608953845787776059372665489506118993951751430358938256503283288469205213418217411254081352694174505110299467795164928297305282017223077230876630178191599418523750723238537335156461971592361534630361625097289996395924226583930599708420136595348715108771070747024891620225637614116158938593458964825895991566201140224320551646715872541400639456259932305493736405000419288756037069598285587594485575413515092837919330624976249908376941160751371761699447285674235693815620468355649837852378027647312417934800137429019690710401423685712639653997528509702467098241430192080659166107113469829577909627527430400),
  (409,36610497631823811317631780621450217573292888687822500763176719114499119623722104701232355395813999651442181730082740308946206664283619778302909333023672153273900525714203966029036777412048972319567212657785331959886229677221195786285235078393824031467126158272330034296825057823071400124373329518935676115200685084112637639018066289785615026324719637576161296410227607207793011607497102580435910985212167020473509875176216510773118834093075659890283055184014375795112821002496880926825823246104087906545330788870286557770055402202630185289201384011730914755258155462943197029629081413427591081063626641770857678747653158263327270213457464783670332916729692328719712175617271743739723364169208775905376832973131422602017302725815875008633659680547454384582729526810459333039760130059040674990712896345440140221328095098779338758444740128675081723412811821322057260474340171051691896824432920793214481080390241864208564778169979143025902452525876574277589420768745395569875235899506944),
  (419,44087163013554622600680400197081750494403265067188376631457270864151529352441849503471682957522868229600122248972593623359036731629568014786278573979538348850201526713781967668897873685777048946535812604920517840921335885365427319888620833120852177619117294060891253605170917523610226009147088102152211518564944832426440285705766580930901103955523208816140501327852981041491515949152984181965378958541598931038758409562688377891810104819675779753057179547977918039417838460359910026641465434545304128480534975546202755352200272476116059885494688027187332759959090174081168186719416432653155481629174924112568620502736484451463904049072718422865040735900977923329752010470683751493978257834133081965597235792206528694251916913876656333519049516523756746343995137691407870659389239337431449198499681477109770792886213174839772236492462881833817100408827851312226586037244754761995783539986241042246371410262027140956277763139609435534772433573411096008958619626067647534736428120831629928281669957098959601664),
  (421,2889296315256315746758193097212767518001113896202682179055631051355584962849148212600560497983443757808395273936487871463350451266545458361035500478515045517740552705794852877249061363220113731638867264376586236532646756735427644130948481134599151975298110736939154987580103211868906768767174856261455702426079113227174638373713542042860386468842534175725015376966667764503435201591151070793024571255443114484101392211334506976632139623881203142971001712475598041132431601930499171849361918624200778539297161573556341498235520546524966149171486930589882749463854938769014308364100878918217476211579940864885574354149649380837125799577065444759107983095925562553606454398570842675713996688324152612822734686308285999428172868247202990801103569471760977927620595722437421717532079677934512869172766080596155597417320856332208313899663190635273441327222255874931270431976462469192457641765190470520044381872497493070009233910105060168482648767327224651011481671145334328088053222259331219469872309718741235431112960),
  (431,3506589023103198431776447551284558503971764224033151010800599810718221133624688418134782521135795609850888705957154580450753977142133269639592430286849509516563637124007493954304680851865323222361106351587196925320530322201939308357080554466038209537444380118237467606379621185429793425042345305867449118901569061113508082862221504178612827473887934099005450531672024193445260628819979876682367180093093496862230197712272998702342380803785084572867840670264393403851414708841025803544016169231599824610629191189398445091853295121184849933352526035238329592128017748849667200090014374401280984873370387671258804107238924779424208757479646367600313988610882882382128837982088235552576144386531747059671360467065609095911513175916381360850374115221002412310205983563580316585486182270347386108576331994528613990413599221838416047774776455165298731894366701383637841128123726734866566445965674325183493594426405834061357456020796431161847235631031383461596840728209527440595446923077184571054466618809957737371132797002309907610361271418880),
  (433,229807818164793919185538310640151742982849448366854681509937024757727836631779151095364067567013434491892604937702392008388848089490092455945465865962397695005354305800785608135909200309102963621648031812220227848422210655029722956659109312931874559907179168514841129671361444954188542923403102743771741738893571735416412430427285096537475071187542809550291381166536310077832819640401218188684037320629568450651288826208352942411648510239462124189959169161187681828941107831929369146387838005509200380579209586786829492782359963026972548221663936696503393368240694619129147806457586162341095793972419827005559741339768371735646239235423647347139390372124897973578348659293675605237716324526754013633967567973307597633087378116413315500779792185739349866180513233814814452990056033619694404158567383293327257406093999184887692584261159243628026471104020048631972351637574508014857753595877424269715896684430188138841174065419949954368582242167337053701348223826093403839728982782626324681965707182340769031696886458642191376620673505263943936),
  (439,64684167119277312478610850325362627421210760842500485170232270396039085827836916357317319083141958340500910848541413489925759103366087892310198144064017028673779116063720943887025482417535591532017723456807637190080049961348759288245465732756151040394631117772580708612938939087564776915368858338952192569836489778254434292261337831742170061410864933195575983956025259395501288670702754693652343086352320231096442288885844512149839362979955419141804035769043994518389779849388647396254337943463228410667921164460388676129276357409598383768694457052208397504961559673203470001285874980741712407879915503998521633260422493550140126120571159771510207194850062924537282929738426672832601265403247048335423731535287153433841265343235723140550428934898655571241320772556000917489720990497978906485548023963473168746737288271093369216571843171034703137311908387984002859977712961257036591745304891490559888152332343276872510061935600682870195976776049964136305200867840227994838867214050643773036827919335373679303448746570382728457997535271219139918961609539584),
  (443,276739607396225750839386316436131850154430464545907188650967994977321471981822683685055161454309782941069118719900384860971824850540652003793294556516303315661537554303138192427243342089372674916698072291903957094573525782115183356874937151141972808811982493050517856514366186510791684877170669959962760998199387688627171701441496892091235980367463877506222132854267600829171430447772171539119195995017930681312565234652399047339611235965870330970865809712291960649569307152721265748510041395004445564063323383799662487401836789034018031646244508696655203059396443561196169367157097270929317501258532811012729660603294213807959456358405471561111250202821982933013577707908545359794713815650733714361577565460251379278151380173248547885580943198169975665904283356990870016206422987338002965595257315910624684611486951830236450281247932948139874317121067003906921985533532194250310956072052603262668672868198675000867046653060680294077434848052437888304259159900688104610421048720714658034278142339400846734848789688849478693595885333853199117919679685450807304585216),
  (449,78198359750761971929401322656183524318782747731194730915470155825621208199222360863647981807736059404965727502940272783576505056711417336860067323766890671114401088303169716931637328117330072377693628058584821699204779125633805858480569375462119472449218932219030284177725079016184892741247527802719167806328774102832451158386936645787598352522251056388213122243968647147848295388773502626592302557994946776434782331463226596112955131284641172660617930647732155375230479721941492489374002823026808734714127665580179337168796678337358008543681868100013140250107598669239233587234277227943931055742041174178642965579665290472235825396567985283620427532450618035889263526501853303680205457534513212245834288637096862658011589106425485165112196781915782343022701339479905176323456447231978539065989308695627326605109818889455260183356087813529457841876524497586886377457595361795221376411328396136327463383654424983267391403516619148072440232024630801006542122427777501258893544065476849434449491743509898829155757641226221820400874610857414251375769044640024633691133093720486904064),
  (457,1442527054207659793566904186187424278367441987602606104389462774503850796536123050503101675136238295480332071320172799086260533012703685278637465413420218887799273334329792498491379972305925033847845400382491240040968792215364447868436929499293869907756777896320969341014615053515551449063394430344812266742672820373669816159529071096992798933296255951543051628984257875888081222926242373632091188721100371317076890646160389897570254076792167477334711682155532271519777944792855918828431017758759724044245518302773138332481482768399208250044530504635458042055099278116622620312961706706876398498564507617417060982651139865657237462981830858264799313318633470995202387055929612987057269521514836514530309739718142357654249778997846044951306408292431954938910750229250068628615803657512479178073708225773063823164269747969601876652058320874639312041743641663560253650318129435572003053897883271918606861290567082975160366338306087736233221527290630764663744272583440831055707121937320666957432652415459658943897823965358052627861642887194069688456100042669547081288862395152902479285004506590322163968),
  (461,6171405304161015663923593270652232853598710483839911917104868020136169792803106877678318910517338853247480101588763802284609656109969640837926145913768089686225083112535402744427193385304361874137001544268374466359795867446396500158624445848968406259640315491070104394048752905399948994848572393296496460770360411168880628543478393340894415131124572600132618242030224388919418118948478181103456803502156741948802519168626315054500434645323416065550231605024379364043288871545185683966409197815066427207166459828202865507574113519704189405585882011405552211321013688422736042386518454069177425866017956836633645962407541826946812921735147204706027083319203046548151375816493191197736152376031272421796887313971597206910839648876315766962704531843105992362065042702349632324622774867321583302597347610059088822602188261939128177644877974566271883548515356315472653055358838209974562829718455494093159826139610409102197134501614788542882064045293907830917576544077507496965971857568861765120820709918390167465206553077116333023221174251053614003261017109827875990551315083294572455527139819052674915988483866880),
  (463,406029097582288090242604488874190028834700356661981932762837676904824449982511441767617068317996548190068290398344501254016512558518078895991793247465315131467713400819479105761582971801933047312795376871904532925628304208473797009286406347435064430046938718461879425164842887344759080224535280229290821573916170131486521972664134446728363918240621421130778757017382885611537758021532249216330015003211044850153201531257642036785814961860863245328433338968302580802152082683002913299996469708029263700819890215171712820171375809245719342171328812905440837298043718441758053950695246854077682411712873923326773581627829558692736170349997962152560445677724524740532685882863508116537240978951652962265756313710691912306413050279205195113726038623364876864777022733048693855606255917822376360251892115512181747101785215822457944185488780386688547049551628837043633234078398546110765509546377257641405163569819515773798986777066207941529925505979137689731484911763277625836876957019385853940563559990755511700487642878299432229112700913501317938259040535171858177395123071202022241089030845153220664664290763384815616),
  (467,1737122669837083547222113480847357972997227994616173252925581154691788212867231778099686327459961067187659727530404712076873364784437048312008300814566845109062595510707634479258018466084658459223357180012825805355186112396047306372863136295319463802602183636517834393815402787264665980163627387947831636008500777685947063199155913395094418953474520914045701348169989154984438578036811351165663098122085854822519671423382311428705371088792843957579778461676984408023420393889213246958053748690744670141581244387928023983128610970238070518374106468566526052316326049241983667088522874021431322250839277845559619075343108426420945905630962426591459471555837447066082823819073160294326065887271641306031679956313820272376611836323756615840807398492267891157214337514651114259488956834586394585444551677788086673474784118011762307874984896428454450765236829818628891025456812975871649568844267016995066892820338489016694135698601579403504629050650824991980951676237985239717539663558455142525781490656519968133735931341545525613427559709212212228384945496183062164727735955916079066895531074923161659708858589218353117944414208),
  (479,138166642416521577180966269705849188543315899487583270652623710931148856863051607213359257041344318875755512846170757084609710400979126452396849909356773793305123520185788606582914144525503527121411290338398216460126172163850172108084278271205587908583115453584016218368412502158389941283160772270584776082098996733650426095816795555389682590463314540349842449102746330939782093876529726383978148150770216282026741910888227926442627331070044475071748810985432738952399631989532910562829201486013045406058306084842447891035896028534922709495330212559726620539485624244071794122287525086149852256469571723780295694535218027389219741446447374136550227958080027628116463075125850801318725965381652092196745540272577450641530509559407667273556288864543934347542622174630799626067933659042942776870176688076617221966970691873719978475391646118605861577253003802214821735324526122609721689082608990191275678489073145440821944143397841745260739538151021643337006668640349687840515500375306335344242917861669400303489863705193506144932763780899502401918981852734234669340290437820171818049959218290400895608604279142223379269686904410840757237961955030339682304),
  (487,2548685953051268518124364647325619451067459448740001876673381597073042612832994910058808705160891079103509103534955689423028335030766935818977067518699455037954402540979486762906784409064282587584498471925281024510660193623329746958452948500435043722127215312934750312230554771571557201142319622212601672431508288488184248263582815452157886774066308339944844536584955777459113829856431817584311324508288301057286553330040260087296010676664031659436376310409348471312829081951582911591194798991125346745160502705761965803548408771798022468702038878341568186272538564974271564239399580279649552625856669466928040613417726107241034819692140834750727565902159371141631051833777984613538653993830004213709362900064110838475066041838417354338949481511823168226751629306531212447977701771851985475530750741756973247818756173215541222834569303213670942728274706153283484253079684853832764713511704325526577664714528655919838862804034546988863128188442287321863239908652191366498443661461789651079224657518935853934934284746378103375809716605807510746181160918937940927290760359966509349528903109843243751744458208086551646963323725081077597677765516090855025522092552974676000768),
  (491,10904095727952631220270508716856424333754994051239881012107837965335547513552226683942529650503249512338919212198736302489771588915460084341352461838568450755983481144028678578570993831515956777566686200291177694441450850936286187715237691261231366903866786077307079729880402496779408500835715533703315742903662474923396892267766823368724411730134224993769365729426997119573392700941750142741790777657616553464709939681286543686619031561588471747704811817172543211834250355071123371198414562690540745155691357231282248469408215030156920371604890068047704325279394604888962359161637478713817867001528398583645174755476384349013915011077209294694098919572530880775199826379875103606703259479880496888455321960873353941878481284274800239217887971924291284983604441492290680523478428770328944016280352960439552094427442793543698866770151289359672449280218855811918044485553612462591043330000991360239204970441871262550591467938369202933388268142003571681651131474558892868118388523994722324581567040871399011443549907302233824271326909750150448940362266296720083646285072011081861328008697839409496306227545417863879372638053653487946909069945980815512862792908767168223885082434273280),
  (499,201141994065879369777232473536790225453290146864378080675474749437269712037319576468257402143749220740971336282740890159692393197342720362257125230445957939316343313860330516913611430224971470220292172759747175206367327753435326046704524905613576776546047332611003837257361785671393255252830311212661712777782473491325986911250306730045209143784896379807593990577501635196039476342856029773832417110957901034707959536151346553675421400023683683119279334274871989496599920608077233182869841264067726764517949874404414778698760324474476854969640766119405157086175465473818878429689101745834551186610959075160371457693532617934649210193726412147503949489257442394999969841358363147961287959093772903913471788641225520747498651647247441263847807958422299712598876774719324735579848311729948060259761993795261682318663037643347018084480432987289338661358671816113264111826139853801657738255607113645168791644308017667877456985122733394434549625291647321067352404481337887174195641174694430987134820662214391083236146156176021663585705411207986392208485322635796037124416246579598426925669602103601207745611566248566119519948091149068570363472665906132844290695892308876160183587811062514785789578060038144),
  (503,867286070684156585583775761883900503157544035634903687107334025559958387250180705734781664511725883857466505172433527765739353806266421220777640828682477346562562283322372355234906418241869293528266154139429035634519106612550970142373713840068083643735580151357150477532500734793882665894246728291562382111215534912007108600168568049934624387324513809622083683976699705383451172359345873337524622334787433976765310909308629922801986368429220954058406259117416470002600966021082466977430619361459500663011393318610970987211488567749771027979171572847924838734438864176046209854342243987991793941650257835034896655690687623007208820327062154754008398274500580897216310243815383443990191140924121469817646358932058732277758102884442817624935962938970327534421426565593826701118042399955686594381451951073761883044596635175681565184985878091234176999245929607012181956937393685553967868726981027527192290895406904638749553995761332500050475742034745640863264572226302380532798483856819758767157837467284388644025692550121760231639592875204648397849946616703079434806022701879887526884445307215758802247399657358403873130769371923299265817142495625238066365907513473499424018340512938990007328643675902397399433216),
  (509,243165750035014094874610804197129368853755940278294395232985199738808911214337024552067291747525081656015157074472597311518227833692342327644100997706396722026924050742660120275872630844970752106560036135331276280420464025959633096684936385270271120919270478543789724254910955163584213397478698420711488570052509997769941758196853375649338440898893472326297271518078090786303090194419394867848970102307243945653935416394201847688373566244768180689128591013898615914678806558676299278633734582658454495778883632890192408762070070838144669830291483172756230170905362450407850263507571642532690987071543587486405416803939537019261436921125387389725366984146279451408410332787395184026645002806441068346980954087279954829852982025715099545124715795014287147750906280746951824171882090056193622346071103710134447286855588350695195905017728119765148864077097022700577527281381213265511139672430851784313761857610734283161088151852449451702988945667752450246302210821815355152000340820658485572041095756755203092078228109285856714646200069001834597522654426738814681705918931085264998352450912065332991026214902971681682991512831571059575321098910729886845830326208732920839541305761160381510981553992884049016524549541931031462144),
  (521,19340831711694148681959637309466696179338422218981747362399300719422109406737278859888526428039612804962758029299876293437838788808000532473830327458368535654380846803079225705858657942005924080873266039636763648908248882266486779802358260703902412123293089679391381547374271005101978123110499464335181434314234027754481154786878819117907157455495468272389727890509337129678882364760430027866830088277488409907079284416852195062245555858828371793289418957729195192738291656707563655393388318112757483521785307088355083957726869198720567289804786903683375227567392660438974309401904332336125855675233930985262528452904930401047164038985729871248104268767474770117711463966912099046757049459449282371999907676014682967360876412169951951961864298503044870316974445768673310264421495368378095600911335073402389814388027119735077317977474988513871973141450709243941030395077598238103508683846491274386317453358216301063892729681291364591139745120214600493736243429335599081126412846058146786099074243366194363579634658230947463231886424559388371114226868131840364884484382724115106258086800845420752346614857320008707646763742796007009865232264911163144174614474149054708261635319845973231205849012906029372277129461051028922151216293975682308679082251976960),
  (523,1262588759716103985777943791966439625541231078041300229338859426948074340687650598245077504686338035658839528841762818605266207308351374222385885324243026554047433244146944669459987739623067996037619915098724989276199757111108704127476413801827683614019263660635147660827737562733627258813795766497714436202653196912035052553064450423116455487803508694442578795931124417255662301597601426881806419409678145649358670680554825051240206536866685669545745507916036135876280067901462433659989219574049236615905452063012798175520659675716561150789137870600060342546736040947171774041499646713325334740511333707266863227531287660698846958476469131132717878265027092605951510017319279652452091650457409477808877882257013967809880169270805748374643928731964492823466817326883256980261875561296164695780634580741637971070632778800954746918734256468155712387623505066725331911214637255298939875845346796171473656642689098832834249437906955547611287066954412225398746516915150169554909049103242515998637904607672473006531209715117534983326802251615859712875927369430259104295634510743575684327179822594927862493680813436142080554956187042064451201775319266144473070337271253753084775612539236942324900274642416296140940856074749298043625150946945826445131722221389152256),
  (541,28157099864153762772093466422717785726582715914809893874733935398352443875611679257103179349706965199813159105012961035549211655589622836506096971839812442117826323577386970782066896183686216600219467777694921918704147829887039536216531937295097191111073824432872719623245313040820252220900339400356020532416419716662212142070985505821225330232295011821353006469833150529066273585560987884007661455865295017621458066062985325871151576905541456350772741814376373490112743798451165770044603620012552413919118529549567720289910582109408854866708495129373129506118581553193522216329881058384145372991346785334361153118684018348013453933366542629445053958947206846093495913339174184626697973057736242244518189255778040450837181203593966966816262113680835320909747848933950259924956898519352470466036678982491430460680804588674231111677103485899737253506474488470542753890831320354485475551687332380162084105972793278617105185502388535626914962576375631684397694618997580810780988500553655302972975780729339537999695700114873773117560529909843828496892408188503981459746918391325740221315250149698236861101431030354031643415309220772535371334302985826408598692120241357680359595082641980945031865094848251303907211085504641583811665030278735686497704233847668670556051435087420567572503598822231627177918720),
  (547,7925398094693645065916108721419270522772583843971995973397837957499679879981564789690389541508659628906728178020664333146695812802510791982659141077791292196637072599267736519109743126973925595823504057116962558155688056302503232905107673615992514517925253354377948568848275935917315202676763415895836829984041193036756217109588108557644387125792012489541852189789610577327459973479323859707714696020408054731879115722425298808986558318043066496484867835034932747083587309122591229610822076819460089166332203391363815637651845073022454793457225392988891475157033084473396287029002030511694589406961870858929540504856446803545959791971749420327127108801047391217613851132241910942154106382481093410843420230004866531441645556843950325254889718902063533339378064213980360776269363014543889869093814153326154822818750147897624968596774866279978210119589117057979938950443535627922049768902014801826683208960641605452798281655091417756477665710396910406590321406412396686137763486567580643771297149884892422522032655237541022885039273450562023903941055623708849777652937643830919887184863339562343265305303600936642129122931138030826587150552418226038119090499669553762030309686976918897876751621469383592913045695362356453985239954811995833540637355800357270688312313211527541140541413408757522721073158111494135676928),
  (557,9581218387399769344890983127814183826509843713867673730897736916659858649300954694846341277921409727909194979452651947308931865192509219980576389450760416998858003509848018993995502285424617621798522041424781483854371790853061454161078788357652270130876289134464022666197985032284921290900955116056430044006247306720005169153465027755492644670934533677016098669243522696181023377613924662381943594290060062490683311482016332889635068207786071908727501966285600500637797203258137826139793791079426613332057519092666611866472447634141737748960895055936661714991451465988147713965742771823911922826375268713319537260069200161798935224109044001816440511919875203038382687107187900636427637665415040528219191870972874704189720875799615923321778840907724683948673263622850607039402775773749432260901319270469226293356181892614942130401161047210644134801054488684214526228223994728227564760649296510865402328381467473751710345033806851489498195046553250938519247677383379138637582247367854889362703694211494338283066702574768930963545204782991425872857872466277974354010815491735547799478100523433074749937049519029768349389979656169369098536764366125263076102535474408921508703133064916396500563286870722188039706632180466095923416071710830933187251299714389315611854026284386751174060233325014522684654314052295611602979308191026527995441447168),
  (563,2696914373467783207847731416033859279060568954902364873695058341870060095435179287080820299985159643119940618307661442374086390629859844790942113796388682602821963910095156631361995098984379853017233438253571771630603826753450685588506075417494017863467856041220876019475442957147195058753499451679683350772655163003819981802484491977456932361207494980336546327931456419528031499155458150238172604286930753753822689524638050636567053550942830005648466494298622605903134617180020547626906245726389841255843240941124816184752526505379858772409349925039173725379308762150283631879934912124285988006997640641466807183450124622585388504949412716834985826014292329543341554989397774002559650827009860454813746339360321358062668628124299672225909414256594741072825231116997355715577352348529185176917475408004719397000028619418282186819966848776295678736111756350240436517937724547638809398759852841538926366225342745887160299995130396275102663451866895803071326959135287516544531411591143949458836825909992822664684193235538384479520728554712589534666533813387224497614192395829044779208176585366124145947808758731223794363223056349440934035097997167187154185548116826552542199290521921297921583327055391342664524113918313648989809328379894423798349271090101355530646346121541686219697950632085866718122063889811887572984981292988010752409289808751130858029056),
  (569,762067570947598384955030525785521078829912853231307848430000830983654893058710999868298712645988744906316099289618980981124795510148384590193724403507406436132775476874041971082623856045884190856346280953713180470560888355031997028060274561218523487059102152599241860311678300756079655548629896146716249795071207380329400717103426231806687279063991098465794781214294905810147989966217324796472652979269466116753526864381431044010016687985096872592764020784139101920885862978659059878283149729828388276983550793572653526599520765482861456415557001853561184614817638957701613265002104814902962505410081239836002585954204823678265068298141640709349728719088600313953568112868740689222534318966297662489589003750632128695619689864372982686386870542676849766060116543573113451525706559790985223130995040045648914338102837650275076051159612417283199770329675064035010570627985280517951919892357058428896241833441029756495550537699267851896299437802626045174310873440885216199126426650225007223997407551073186890061268340263280610882265628963395423491509528943624185396937342887567586872821889200861842032688527994937844266815913657736459188333847559701066856731381198593544194741993152646556880526848166288718193987557010404277224201525394632286692486150135539969322250106103401661433013478688061349581822786097301097588547182295675841647123756936393468874124707627251335424),
  (571,49748530145414754327168451764297176428747931108868556966007415922260868194928909410822338324980263620755433556000384995116653929519185070355558106355053065279504269305677481188565304124567295753865605688240148190686068813106505898903956575931751212810519593054300880396882009335185754655050808781439400211363454172611206734800594617658372211098626312063737789562822953857169238509145133043271540946033218968166144586607257830872493608074062786961981629268096512064730304541552169243476879832484977255265973616998652568290988930572987838605282143072809495939381168742820718895082585430358970093167783572248545212409012438400596856379609521976987850708521244917977539750205973057002877002826663033055892442429687413500467151359800602675226849628851732301672504917526240749589500837423937494896931191850148047702436794660708816881772101768759813072312727193445649514507045719815239261748135120464818941983239785326787833189898775848999820542591608572850485774487177637338820148103193023034306189758528424214236297264387278478211621564602326187198894803211452048477352695666325660100067403935203845460861039843104779252504776094038653518150975656189793098940495122681425668524782542870504657792354117582394404311556043537949518924831640740509703511254375797244330222134068016704727551895654016177536219693331664501495403118741248450496314078892280152837941497395864720034037760),
  (577,14057879113193423236309699772661263979235854817097657777121352716703924086951896276048560391619784495843419534154299969044476510796956055494627224563808924745643645346705586984280304891292157329289622798122074428136463317246427266054781937840320545972064219683592868809474349444946116690519333183356442646482186748158415189212894784630674423593246838338478466556231046308799699340896412561859647726612826951076647351079189888548894197104090625599390812839674488896406356455522758566572421603326867668559584961627466776470321797501623941832199610976675608464713901224092686882888842665506152818023095305269214366181429650899950631570760081115714609770014669246617796136439511899955283893054923022588382551484794566639167326291802306731702054686455241416317308806802600441333976547568017908117648171912816497554627610593932375326750227471044207450736163235768721061083332522792142029837183623504203831794024656404200450070927873428774896643593250790607894901475810112202575922823937640254198975328149607603332503214434972891953693253023264622672722224869016781929173055870537788529232412912846726686588952784184688711095023076989626895435093085545347611680460064622119033029130826322469520536075170013386717261408000085424273624241954999045707735238963892208897400324950180603901717284111313552690384492846422580477575340722896003781410021470965422568923121843997571971939722649079105257728),
  (587,16928805893883904850517088359591202397599222112361608083047824852201141677655773862988762989917108461288455736342727019441253299904537679616964514662488730420706305486465280850518992730067977304913520678399901046779781368708993111861944529888525189805198653953521218779902503093719653390360762064372205658955069604624131352604818293564079882682503870185394712675012679816255704656288575135132078863287466826223547340163937993614398736903258964038328906587656850516344949779713137257796755533211236747254713243274150891341179352561497614100548522709312893501249350232035875165641869704708576358163530820654943945784034367718000456718677876982865278607603637399461204897520884586858225098240411877661656786147466594673478571751311367346973656455541350899402232863185276364549226363656625163572785596919703494301558655752119977547838963091886637142298240218767041147638978077954971345758747243620295512669787312987747351170357184059152933827068560296843410555715110768198674907998059941168011112319829692145724555301267109219600880208581489644624901175233322114835767213056761443973243138544861484209802812616120508022563664106926110326674469408354603462046430846002879193892793267884649181962478180545343350399826621474556711839381368020972158187046680534278333675851726177764229613797743919703846342300393097916803159721533858996047369874576049091028904622946704453859307276160700589474266719699346613058804973568),
  (593,4783575670967636129777476397155656016614874953805397937986998030554353261463007880166202564898644111381652197872965467615715707795405718200183149220975768631024326224391520702795956856747816656046818599212391511896169749205785134868025970828721084798568935591669071181264399795757592869641836291298741949070908832690099184927218299988887186686819276584650055509490051551024340209367830583259188870483210144213956273106198289626285372233522170829618679915138003535315032877507306111959980341612376450716818910659934218013658573515237433160973353683470941535030101550372457401022704723320770346324851229426398828357105741209724516846062844924014151165596904096779278080716603034192616434393753404600663993777460636576971720776171843658123487495238504744795354641085131848346948370224657160718325331682729600011963873522094567660464774887578327966340941969310178960133449445832465627604927786164731527492045066091540411853143843843916525793567657009733278618977644129733341843125243751591436335486324043183283452080612218651358027023449166625973100460139225437102351992901991151927084472782955868512901444269584973688756229991100316581625628806403929748211994191916120348704372913417751695387213036052296938685807152105472298280246557211231926118660354348276724773220408306896708766593212039951724104734029608186304831128441701137378309558141681955128332686275623037737072792534166070119016439854537208209128216660562204556329216),
  (599,1346477316249816388925357474587711189236543895176613594486763459371113592548858969511637646914406563156668731055645206747846134752576864240437927053174928815695035943037914443538034778296017046093945677244047002074813289083186740074407320317916986442136454941285307768027076267675255715520447421527560064172132567219515586432392423902075597113817654404750063556758400771310240131351322010423923403565623422647246877216876543324843935571042580876548999615615366041953388237156787743106514379228148214330886138961757787027647729179311988903472532273795262073457413408131268620764828089636045083882330282980489885727503025433850384919436887418871129941881460911376870370112965218632819434537172790121646237769471119576341549137092379685428347618395543121681541328731786106265654952463521811616470400167580902793257451334451208211294770163825473522905830333115286783563417987778422634999766763480757015492488209995040476627823954982282716441757977522404214392438978847871850814997791983392744565581310162940767482607038039349492480064829396856670061478216546888670519375649317109216894642476711835483552341862995692760358444282309341712720825636880790642640938296849292967821504657806846739830361776474670260972217319595801402001965533924723203480991845474527193911568920977299664176131745749848215449191535400705187756772893542841021638936085628500334708566397641150195534419974684787038837709161274933504599225862567807844266933208296051441664),
  (601,88242737397747966864612227454580240497547827651476192520071479937425593435930785435098842339172955532872841570996878738278415659278512163846924902133008501426984159230426909334512715475409035123922988353662231891511571360956317740144097058832003621368308518145966289923060119211630913850661406039906802153173133793014558363834661240656819717810221200267824726992991095791952661923825540281046597456487701728197905663914228873844549399922423383360188373643467530536152876565165395432296589728473354981424193024516649208811358569811003668023619606787276072593182069917060848480449362725312344009485728497160821641578164698580648631218396351067417808851769113812526281163687135133804347774516850976867582806148376307673643961819462816332910417781458333513449897935128707671120875024876046092969883780209519983774615869033990717331552059958105201505256948544343713524350675087089362031558374836049522040303962534934568259628767227893980596023295245476903166861556211022672587383806168123356559514101732884908908223767030277241758961305625320495132069714536416526264237966356297428757269805928147008336549390199904490124303710677744550728167634045285745768290772465166288955326640959357773251162436584598964231972541060880243568849503442269592494872906259336585735128980427230825334718081053971019571403960949817323362091301972849563428799883048255366707994859804237829946902697658244765712363682897382114921853498075333471578758965938672946179539200),
  (607,24837744928928975226369894820166815600560461365523873193223785882537576125735603414845686859420976480466462005835489140138316518465449578614931482127124484198145966613021792627780144499142045745167289101764055805029947636411754572368972326220791789900434079022504407392075731607441205561901341149786597393115518314140756203631225689027897905876516354024901222710245999777731016860070422764122873893438919109089927930743574031804219607272244091865414851689575610620872983289083122456354718384728933430362963747008694374243956043719944071433242511589548584097235712149055284689251535355679039093708589006233589933087358327199594978484450564623973544110558542094801305700840052955126730789066056320175665764937354059279669663580077834745739028931812633761828727197370187421666435664646427877257423982047245141940972249567867566282778892685024380319240846657021541825197927135143235172395569924841048609559365276424537607844335694145276036455431026660829377341252758184316365158766214901048951474572184778469872078607117936283723896164769205922102566027417545169583072429349070934879574293158009109598939061795150787353230629507604391117441536525567809338160941439615391237244675446497275261251616768348333151777702909946618759138058738482347287835867404159400567781224538061818423064544852612434433502667288188957935258574535848257452932573436234576375133146493686742941408107709198066796271317802651744605659068060437475970942578916522234920293624179840996343808),
  (613,6964106812098014650016109249416354964767196253776593943851577068707291107426632399861618639075528602600137568555901366531835972225349913578466459777405506177962744012007764086457600532689333845835446592408956515808283922197387846426770313803986255949934935426273799342924363259267175219197749399983490069956657012791567591871656749774632789447681862979023331179237338501573798531014233406298087153174888658563146513115693867492065336501728302947970519590008207497217405595629844331366819463871171048709103527459416709894308548890892150914081567908965250272384455078801315036834880365966845445519358075340498102802139349930739170658707519186846754933301046243861356446878330550522968161622569684280567764661021850060179775465182566632509505551601698591041831719883036780727044107596511469896392150188173126071681183690343569605264641176407302305942381897714668862361792228746859535784133775460029910038950496769879930659443120866867598338211440168813451473433237966709793895962728760512375864544560117647320501373174104914887805135012143957034551523920720342320580674704562252813569418757901176312086721857055794648284234779711427482951315241689866017723502455650848853092764575551771325746140657997651596139632168380551579195156534356569743840380946088044246341143220519161870642507597188487843952941164609642273791655773904709073622581582456091696173783569420957742101341848584673588584769159695068628483196841297682468287074117840836151955558653614963241762503525106974976),
  (617,30026991145584560835600059603018045544005436172483857368297260099405194579059514110914170324241973589079711592404101264179320712508894023023921920699012881808162289623172546548458907510452929177542697959476414701122173477725939467286881265827107828389317093924210184376118183759224340721533450506337117900968877558926197828958972740076080860590419915613123482237198680093339342152899660527614103648844360116971353775216942001238848379277641611226016409238734042451885058198782169935703111421309848263570933657785580584812973416913787864421208609118371764378908913559796168240573019274629222123958508185465565407674044676172808146484961030028568064695935608948575846740490555220475145045056835426651610790449598284810684001708131437605331730593445093144902733497524044487342312060173436642477667660714461356781620951539210707640290903522900715826845413939431953370163629135000775560171482923131547192443529326612263442723871008160188984816997620457747987177991669453940240993988102942387281585787535597193011448904942145309518881688970531800838995800321606296980319736889950233508610488180689258665894714058393100674547341730268245361702448500626079913374975170173668379275561090019519347193074446087845664964847425201482142472973899551952283171013808661341010563720181644276945021303386212659055395467833893569602391609147129413188199390077906549065754996623798920246966599263967805533827383864330357848176000070103856676337491449350739999023122507212552471502445876163668016686498048),
  (619,1960191893051156655972845620776512416922566086921421375559596733897133747914321333136442776705278086063153656988736273340467554330038566343080144493927317466711665571030102180423320540343706554804683742708643412733543932725126586379301941197880957062795497650556848256547026730283454952279743128622030365549117051498734302473846628801526704876881943538519491201369147792572967404618689873201218977182815338237294127419185076409772902777343535708692541668818368159226645691317404201606173554362357247773889365206024520201113732934712192457111865408164586497704695596229209885636601104368157396546443135001639709430391578942166853670573992291196534825707083083401373153924280421243839854433617622871976254371611350139996950892171307692114950932697140405473594360444768779322416002503665324989084270088931714496039087381980872827470975534102048966414094290849875362614683910503440418015172569367311642018809628626272081148451368856242676391146411650373910581686397668408900418881433919908252231602066489799285875574317722952758362681397825382584086052118884349896682939985106380567883511421000378614981821787001102561862529807224603975510319105880417427570314117736289211369594563554539481525653331508200041762704090578445322596285562547168142101051668165577843561771269328866518603410022524807679724260174126658684613677816151834386638796218837758137394849889812518804309914702162482053151717523912669040524708078780333153860188314665721992409739777373519804680237009581861577568391411073024),
  (631,155909051832630404544162881124119052946502041442254457751221913891743998707147418538264346492922006571618545476863446732764387620710820001992409522845016100361170629457416788670347917722735637545702641079096819231835591662075169972708477948657208727778357833392800945271078433014838662447601510056940184171353706317644923450897086756881977423893101340906212511096313729200400522961970355983225755764093961805853173578258830725672503406750505272952779963940098129608632158808517190326994514771474176800313694942871940464800397847151950019563505001176463501706452371128986065403643451700896429855056614661305820153989568497744883990252577797042835971641054072590425646885366395771213122302028792485388077132690662847495959885326972080404053629859256889839261273632399541145680793277767374946284439962914208672128865853328731572312772238798733217911367411710214945620419138996195659390280713188475141846182907682574399816480840577636694632327926584198861222837739101338302175609248335085999745599969569676685371610091744379554205752705258867394051329751267281838662374297653891064975736900564729524819251635665506432291735902553437090735170002204505654587223655040872200712557884640225721945608400869586238551823276018211642571468537307575289678545582030585736131536147949181188082209365495162936451975870706321180500288868658491336391226300618364965144377188984860238065083971929109464206187944297085010244754466513971319828087895508723704558013284194761676173476956064173588802415664890696893267937574964147472679567360),
  (641,188482478272103081613662703775117212604866326329676142558108865971929732490535969267797281626217993413944154020289442374809001358189094579613010040314251706768428107831066626916510662478073199400852136496624213897884115987570056035469677493068029904650561739009673495745210461111343393046688311215841289340211825581121927286369675109160250151271971195628649513665505479834014659995752478928753774862997235539434495159991209263040781435643680707230141427199889992240177834057226469815548767125813684809226380985138523496461461050383693836669223360400562289380918108486426256846555999004868609493616110942838327259387328807442470312814148965221721759241758712456003645155566479285781155623254674839028624679073294884417961389323889502507327701343057623723115118827161895017037533518458454223890610653434095979832358841961673813145135207896735857068817845649209021136130002550307662778348478250895986267764938346619906387237784970679120662487209812673160564411888664291016796318996232249903586177452901744426592903518192769964201534415086362976570478768442793570218592517553950474308895376607526365302456223058819564007871363675870029716175987879129162113887391931654605076930267646861185809285983328963386266366216498324297701384873662089841568319465611003138636513271994438309397317241113763748032700330321365727196424324220152970454417557283930470605705736096234273317392353701594041529369388814030264441178488957577843733802197056223574484501230715580035852951658327563786768766749099207120049736958780141461003170599247682257223550110859520),
  (643,12304323930697494897685689478876471339860400511541504943850306777253568144045935547492186434872521957476254918476560748766473456732596575276394734791862949107147608773647995378107417944409824390719616770769873207909233187426294826767235363355471079788252195596877119287809285640542550385731804201177087140087162280961407427137877509692727415159916103485348009077111712134266662716572410639463649095999619315281827522536997680974162241598229559527558681426459283670785455328449205241960939427837872403295646684908688702688127119550221410979874865902617300456424036672782474123386366714279127049341402319792666615392293853669358536034323559414286019118689212466511215093816211244378104312317696178433923220127734913394880371251636461838386653954907129348631122873564196874710658468131279166562382119972363969656863396126611679754860601343488286268193080094341352049898501072681253110255006149530781067793360109648172987624513629198493224758749467960131756121778082393984710488217634542639854112331883926746735842969839484591768705380882307789646835319544787159021569160910235019147146883382578658034499284183339455892950829277720479950031052087466750553205120662412941335921120672406137348218341772546452544674055009146849075892582801895810359786058273835511088500755774936081652794498657464624438029017809790583296511440489881915578360534391821840205872363194494095567574714930981001059104715463333356164142211680798002355878702178009613877887710401532980478169191823544899984019869239821783864178965108793610182965220534632290680195580659226443776),
  (647,53053907545875738703134691013276993510513964285079481986846200821422377333439394878404013733039729763736342997471617520759539447389276650277425875039522606296111649707707127604999302518192946688134401660520597859368131440757415333095480978291708739099908327747286512067841286969640101275550137725095974181548855327731650173059528253404413311842142483380450133998009148375423983996198611714507833676020553442607577410693910749171696932796153782620995261177977900037015377146876373470639707918577647178517764966283722093711710549046910106258032730947910437759594418908281828831553972663811635707590787163110131741868320214862398533732368642156044306612639669558747000760074404323603677212483626472844471384055059443802307464131119324080961888479463499200408979101007181593958475944692089183085936410065947186442754129364152747946629744481954650999327653599594596455402043831478681704599946797493895380218168768351502285498554624657183801149437736897492526774322954959597784981562599932545040029410472519497615456339192833753416976176079034475614458193765445907306549671523843906145564287408700883575097199492458675065999553160124378860698142870248279950714375067175255645202860842255756875676062123374566626923502893909781946237459208244160376350422833996465092951510730382175118294628395918053047847384291728369974917789953952133341736080843153506619796608573686672143446028814168002813784804232914033640408129357791616264756570362194317820970675056075534511672776746880187692349636970578596660345363794582611592614010129707978030568333152537353301763555328),
  (653,14875014892722364723275058451259371670932574311250732218395778309788422093347981143987415732636530964575082249805758556025544841341445585866001696842841724469486006307781180829937872472910798699139222212300020577527069808220310934978752235767380434984533218709401640985102684273655074660723174583096908185752922586331441523440091015463961196676029824520693966922365143320970244630716866666523404958874530696814137858684001657395442649501560781636022328776881927531627449389041469309145310967411929476518554297171186528785649569473369579565308440361896175866113488703115963360886884193926724137350478376656667462743754701002859734322228402849732120808401421020835871426563224105986802659502093455959223122048269225550739510168545618442506870438843841580086492268297423572481438038034047527699533175541819450492281914593206013704621948909732481443959990268790863576608672763771803047046317581127115862475338905991004617500319780149768126747305031203711949764320325062655683805694502320149805529608382256241606577518362476768025026754314070904120087205525316964187888168503310688663531474992535412725643572269153301126770721447627405541364133204294631159724572888661064836795581304740890628406939144133563820004737988038847507923534461686230966858089936676395002591519050319344740619740098797424798325414664404703446734840588622638565692970233164673254452427315640203504347241502975190534358804290039316662456312320412868193968047592973189466785695646441779488650335990083522145988870298236793437190955262029867611221565670638863086069251715168930290914502216640034703933696),
  (659,4187008359169398501639020314677553494220447901347912593575247470607046504421426936325760364578604306157834092896716813954634346379257704870450239894705174458439028812724651983935031790281762216003448628780463700235348497873002687251188060100924844072621713280204679065436216344322793073166294001394206797940972790176182360700147264092091085741151293406594599960765707658786933864540296568746786470917308219418894057623042996174829298509569120038431425100433839253573146459111085355714020124694202534782953778017481141374592784609718673940102671431187985529952073499839542931573570637180044804919146065528767129293804649619731101934125068446592202150177402839608132816851284110603709999216874192530888583506874065564669042742359842227667055983537262994948747031440833993383243088208036433606494408927724049269757530494872520350183715421993011566137408850766252646532470753012056254070668875789635412081535237125036949123044496229186886717192105701301744502377721273124615895321978272027298039432542878343568108706643226869953855474728021717773388210236078089467333517858258971840334040238273122370032372155979721116428351628112787109977332743256166864372984460349443973466378175809181736196530973963012881610015464694264988760636669217104557808896566966737490099956880480287163679469199179311917329370653832477104861680226539744748135041679531584092998235761178539098605396417665430061602022848909076807722818337173916223183985354174001306130452882491876090368840170315878623641411226019494495644960753727627967137858963317057105168455431989509399838696334257618279527977615412395311104),
  (661,274399779826525700203414835339244786711833266917553047897248496767929267980414320689509128232464140698560909749188917490133696734074160381338746422026666162619469546188490517269723539767308886200144831854303112307193425488912594837559630793016005109028785691546237257284371044338324734345475174199051871190864668486160186555134141451724386222828947326839464054411317643347132824458008405582966461379668761472424872006999999762228274303521121695033330467798428303413359221691820169717794555780371949737282973392079150962651920505656522111344680565288805481413957830749079203171407801067238104796050543564264744138895775182148812904314014636811227124668909779366132786369697557000304680566481757288335387562267370464241141758858666927342675511094079601330130325734168506628030939605309866896864019578631494639834415193424502768317127516933429419733847041080110237913355548307526386510132689949077146052645641936653000980915892284382046231583283740150583873880982986144687491562287267475393952770280432691751498451048267887000938852177885793512974228957944065945154291086581961938004925197437538618042993968155679128188841857528984466565638241438123742540451664630714773940350535466710476190003710658145567181167795731280630245163876593715733868570652974504972887591710051431461735809751883982320029000191662249692914060694875725901513879190121202703974240000760622736731798491205314728672167625272108152712098445271359056346481096419777920326999752666542568086877772054603364283170276467129077941819629552418539389040513167696852640384567531668394915460109952302339344871071546164422664782080),
  (673,21825111662609112563853951095912990070073506282681364780175130885896873432434937077095280351977587628097314439805088619294802432569166692832640866044078394936283744963431247896518644618370163926570778984011692835058288024105121636682003281672536937931362152557370844160720069402955748835783272854787478081832092103720204573268537713340063180339660091691051560069506292752625159932689478000872659703118215363069864265127196837531451361381962773125324202893413497388394306155323626453175983813178384097176656595527929747782466453558685839438724474494267626018554688528552696698938746112430737622968522828819346754757277636128004144153484456781992266223422971144025785080260481191831671690290304113490821472799139138794233793442751938818384027140963287042484852092213116571550192887189515542985061843798283861767433433859393760874182562655743807120934068491440265934497389447464834441612034783707916585699520788351980121879347762998606593382985651090776244156257948977447594561704510501745615963729036163897697870627683528997848040679256462756273526183754588476802895531645141882739133607199707406653802101837453741272044183737536328407928379850749738976303284656410751023548677992226545488640884922375200477520281954565428287676900827614513623005040307915918276595468359911437792235558455756242361642472440877706346417436857552595663662693989377768241727783510990416155101502840727924595137282592336704212788233560744939522328346839947411472985028809868708108942709308479866677681343494984896705556258693353793979300954995806345508391332055309440528134146255488853603588837034291735564601603314563563078729824821800141056),
  (677,93371981797009944874662039945043749080326295770262920261173973782862920018477995554365138642754514206214288379329978646921734064917659523728394205983756941635009421418466128769767085688113771486869855180160655997579410989325312671360807837904002808780038249693070834726381413423981980190991094413456195474656345180442015919311164957377964005978965159823072532063192706261867800725269807807294552052716976018087080362292569684814710287526665198932320559774613410805765461623390088654080739176118726157000474991447232863657080134615574005411919303166500166872091800191581311541622890811320612113876622301222262690125087870485219538423073100871958943169961060203664170365837678576340409940175245361041476428942397124907061583474847759980349519565739270432058988904261703242318684940577935076822014233798309041945927171591480950732753376272282751513533796299141536766364435522890287005283757998953275276351449745203042083460799496429037076929230793807109280578143250434818249589439960042945233525756518856678036146542796234338609053610336882973557461763168241503796427767623195688383764481512258033798627539256463218247053678811323252602895295547244021825678104726052726423726523756622674545126322749267644412462754300971493982862828514467545491632888372557350163320984650820955732643367722210377498157732868684783253131031498335138744039477708181959678686136426841894698010970778302196879879861202379031726894381805169915903651535969337523011636019673804485580867654747978308061086170689683826556969522210812532396319342080832985900168280404802430751627742085360321537189938331988434459432020032943394922117899058341729440704233728),
  (683,26282277431301544249751700595473093696602227873001738549124038281338692906398415632471598069609586063978987196671960663099467536951859746724434143992304560689017876352337362912826433526788091050821458490922787823570155715255538455339999726655321280839494165306094054414498961510479491769919134626017744121196988578330384723933098226006896907144520206501622599129516842062885812160846416170657146204521245668400633160614171353394669022529561094583966973329931738081151379622563461405218776298854766430395000581780288191100849593614875587564559336186391410741169050661451216456736252340356646717445541875812256090130038197142019427500034661061522164626476612847779224347283431773344515858117534215449587921088455783074914885031633890243244745366148812535362560586588806462077730130261739439496859838758139997861868029865315477613252105095884604308524673580723806657368096450089091401774813944775982727423351827576021363541395191841416135090028894406394250311376065796155520591843694931791270835426719233456861964995049486002803580561151440751969191225097898384606233375266905883856804234578000453203764693097216068052013185779506737341778554493842066083621171386711890709523496250668867257176860281798857112821205397822790150006733583123599472936920079210506584181039244388243199048453416965806783925615170473798545637557840405456584598885285567041992871726425203166706163913480911282354764962424586236711025252721368338372837570825536774888173964070931429842081231599872247745312316573564676961089804096073993346732859501633979431225966586954718135638584415876283676610427484755267221380416501976548059633846043374118578684895399049444510990336),
  (691,484815047872667361466724811594649813810736889221237940861259489706894213394298486690132832594701367402832327920990492743220463105815065421687414787816659350124163684727457285941823564120868775625590513724052191918890421402173112582231542273883387693285329960816168598834593406994509240599415512270294122524069067003377338700277478155156539309917033400020123692415864181736148960654740847164065078510848518559455774716517606008303195463373979298700937976493361150311017226650177408103456363893876625590304765411365663438616003379024143928716652941799538389821358173391624140475105301419506048992701899186952637409022645965023231610846350644079205591234717015178795334161603202721189252116319097412639691817579544227312103641911079165470375631856034402440426620100743759401027911145036161632151641306812181128632513501533233157763567739759927908512038296679190573692381009231825134339324580766014034321577630937856191312918077503006809674411030577996890408012112750005791496005407930432657394601214080349875904196969048287288087682317440046943296386039950835272502225730706263782954040775949119723685416777779390109786381797187873294628052106857325477256803485405993083191471031160696898162125524977319194333979571709838929281848465060053166065272722669251343318064515469422300847293863586333212841512917501393503462836979937736667229395819063855360531097767161952583432184621716059164352206809617824333086475836053871199979783625993884185455908652121093412193505168390988345651230600495099490746864637041528601807087920589488471406014645981539716844980639310940842801020372347388101588134841624222714806667618153224505884076202298259011736969332130271218509086720),
  (701,586105429110970070434842082913661658375065154702159614456949545848341100417072453540161268876979738991536492006649722331261965667378603211901202892009792550435322121756442454163727984597682040428794950779180175503192237445957538522317200407519573009737254168532354496605510798622651290807460445430694826757221958050232281672727039438299715465658057480906975874793797613197883796525880924012607534246997661627704440989364247705566360477401638354833573917496749184101147941368420798416793089178751606582086581936392751804210370011063022514994257947156799825689312397083784455735717041532692668917516076834982871098600749706250742317516748558791924999415681778131760783380334676289696706772128825551807717851445169436263751846635351307407899271457453297565636514361127314378249754245965771405684096239376111452512303043593431975047682246369719432498780294785508129310515657831146763421869453463231822563421318164200020800232768541934532463662782051655841192389495517600135027518666511285654307787199634810305532830669010044182320841750997933523333967555482592368789560588813148937910016868662303764389358104942424954031703023157534556206379023640243012327676868204655472778350809532107336577445991828905816189910212493452682135203832250525876873254682697070291690262111835662223521718652754041595081070888094829278850744798754828635036957230909340053673234444301909035659292738834180942732210372961205299462118546544679061759574180782313698053482250855542533031323456531130644314045887309844183172505389703888552960791786746997682502357857049478167079803758582770400971740498176423889410598420511665793876879228374685318867557666139357810679465357705039351331604587879493309784677882528000)]

private def total (lo : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (p,x)::L => (alignedAux p x >>> (8*(lo%p))) + total lo L

private def ones (len : ℕ) := ((1 <<< (8*len))-1)/255

private def check (lo : ℕ) : Bool :=
  let units := ones 131072
  let guard := units <<< 7
  (total lo table + 98*units) &&& guard == guard

private def run (s : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => check (s+n*131072) && run s n


private def aligned (a : ℕ) : ℕ :=
  repeatRow 18 a (bitsRow a (a/2+1))


private def primes : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701]


private def rows (L : List ℕ) := L.map (fun p => (p,bitsRow p (p/2+1)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem table_eq : table = rows primes := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem primes_valid :
    primes.Nodup ∧ primes.all (fun p => decide (Nat.Prime p ∧ 2 < p ∧ p ≤ 701)) = true := by
  decide +kernel

private theorem primes_props :
    primes.Nodup ∧ ∀ p ∈ primes, p.Prime ∧ 2 < p ∧ p ≤ 701 := by
  refine ⟨primes_valid.1, fun p hp => ?_⟩
  exact of_decide_eq_true (List.all_eq_true.mp primes_valid.2 p hp)

open Finset
open scoped Classical

private def digit (x i : ℕ) := x / 256^i % 256

private theorem digit_add {x y i : ℕ} (h : ∀ j ≤ i, digit x j + digit y j < 256) :
    digit (x+y) i = digit x i + digit y i := by
  have aux (k : ℕ) (hk : k ≤ i) :
      (x+y)/256^k = x/256^k+y/256^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,← Nat.div_div_eq_div_mul, ih (by omega),
        ← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
      have := h k (by omega)
      unfold digit at this
      omega
  unfold digit
  rw [aux i le_rfl]
  have := h i le_rfl
  unfold digit at this
  omega

private theorem digit_scale {x i k : ℕ} (h : ∀ j ≤ i, digit x j ≤ 1) (hk : k < 256) :
    digit (k*x) i = k*digit x i := by
  induction k generalizing i with
  | zero => simp [digit]
  | succ k ih =>
    rw [Nat.succ_mul,Nat.succ_mul,digit_add,ih h (by omega)]
    intro j hj
    rw [ih (fun l hl => h l (hl.trans hj)) (by omega)]
    nlinarith only [h j hj,hk,Nat.mul_le_mul_left k (h j hj)]

private theorem digit_bit (x i j : ℕ) :
    (digit x i).testBit j = (decide (j < 8) && x.testBit (8*i+j)) := by
  rw [digit,show (256:ℕ)=2^8 by decide, ← pow_mul,← Nat.shiftRight_eq_div_pow,
    Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

private theorem digit_one {x i : ℕ} (h : ∀ j, x.testBit j = true → 8 ∣ j) :
    digit x i = if x.testBit (8*i) then 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [digit_bit]
  by_cases hj : j=0
  · subst j
    by_cases h : x.testBit (8*i) <;> simp [h]
  · have hh : (decide (j < 8) && x.testBit (8*i+j)) = false := by
      by_contra! h'
      have ht : (decide (j < 8) && x.testBit (8*i+j)) = true := by simpa using h'
      obtain ⟨hl,he⟩ := Bool.and_eq_true_iff.mp ht
      have := h _ he
      have := of_decide_eq_true hl
      omega
    rw [hh]
    split
    · exact (Nat.testBit_lt_two_pow (one_lt_pow₀ (by decide : (1:ℕ)<2) hj)).symm
    · simp


private theorem digit_ones {i len : ℕ} (hi : i < len) : digit (ones len) i = 1 := by
  have h (l : ℕ) : ones (l+1)=1+256*ones l := by
    have H (k : ℕ) : 255 * ones k+1 = 256^k := by
      induction k with
      | zero => decide
      | succ k ih =>
        rw [pow_succ,← ih]
        unfold ones at *
        rw [Nat.shiftLeft_eq,one_mul,Nat.mul_succ,pow_add,show (2:ℕ)^8=256 by decide]
        rw [show (2:ℕ)^(8*k)=256^k by rw [pow_mul];rfl,← ih]
        omega
    have h := H (l+1)
    rw [pow_succ,← H l] at h
    omega
  induction i generalizing len with
  | zero =>
    cases len with
    | zero => omega
    | succ k => rw [h,digit,pow_zero]; omega
  | succ i ih =>
    cases len with
    | zero => omega
    | succ k =>
      rw [h,digit,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide : 0<256),
        show (1:ℕ)/256=0 by decide,zero_add]
      exact ih (by omega)

private theorem check_guard {x i len : ℕ} (hi : i < len)
    (h : x &&& (ones len <<< 7) == ones len <<< 7) : 128 ≤ digit x i := by
  have hd : (ones len).testBit (8*i)=true := by
    have := digit_bit (ones len) i 0
    rw [digit_ones hi] at this
    simpa using this.symm
  have hb := congrArg (fun z : ℕ => z.testBit (8*i+7)) (eq_of_beq h)
  rw [Nat.testBit_and, Nat.testBit_shiftLeft] at hb
  have he : x.testBit (8*i+7) = true := by simpa [hd] using hb
  have hh := digit_bit x i 7
  rw [he,Nat.testBit_eq_decide_div_mod_eq] at hh
  have hh' : digit x i / 128 % 2 = 1 := of_decide_eq_true hh
  omega

private theorem repeatRow_bit {a : ℕ} (f k x j : ℕ) (hk : a ∣ k)
    (h : (repeatRow f k x).testBit j = true) :
    ∃ r : ℕ, x.testBit r = true ∧ ∃ q : ℕ, j=r+8*(a*q) := by
  induction f generalizing k x with
  | zero => exact ⟨j,h,0,by ring⟩
  | succ f ih =>
    rw [repeatRow] at h
    split at h
    · exact ⟨j,h,0,by ring⟩
    · obtain ⟨r,hr,q,hq⟩ := ih (k*2) _ (dvd_mul_of_dvd_left hk 2) h
      rw [Nat.testBit_or,Bool.or_eq_true] at hr
      rcases hr with h|h
      · exact ⟨r,h,q,hq⟩
      · rw [Nat.testBit_shiftLeft] at h
        obtain ⟨h0,h⟩ := Bool.and_eq_true_iff.mp h
        have hk0 := of_decide_eq_true h0
        · obtain ⟨u,hu⟩ := hk
          refine ⟨r-8*k,h,u+q,?_⟩
          rw [mul_add,← hu]
          omega

private theorem bitsRow_bit {a : ℕ} (_ha : 0 < a) (n j : ℕ)
    (h : (bitsRow a n).testBit j = true) :
    ∃ t : ℕ, t.gcd a=1 ∧ j=8*((a-t*t%a)%a) := by
  induction n with
  | zero => simp [bitsRow] at h
  | succ n ih =>
    rw [bitsRow] at h
    split at h
    · rename_i hcop
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h|h
      · exact ih h
      · rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow] at h
        exact ⟨n,eq_of_beq hcop,(of_decide_eq_true h).symm⟩
    · exact ih h

private theorem field_hit {a lo i : ℕ} (ha : 0 < a)
    (h : ((aligned a) >>> (8*(lo%a))).testBit (8*i) = true) :
    ∀ p : ℕ, p.Prime → p ∣ a → ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + ((lo+i : ℕ) : ZMod p) = 0 := by
  rw [Nat.testBit_shiftRight] at h
  obtain ⟨r,hr,q,hq⟩ := repeatRow_bit 18 a _ _ (dvd_refl a) h
  obtain ⟨t,ht,he⟩ := bitsRow_bit ha _ _ hr
  have heq : lo%a+i = (a-t*t%a)%a + a*q := by omega
  have hd : a ∣ t*t+(lo+i) := by
    have hu := Nat.mod_add_div (t*t) a
    have hv := Nat.mod_add_div lo a
    have hw := Nat.mod_add_div (a-t*t%a) a
    have hr := Nat.mod_lt (t*t) ha
    rw [Nat.dvd_iff_mod_eq_zero]
    have ht' : t*t+(lo+i)+a*((a-t*t%a)/a)=a*(1+t*t/a+lo/a+q) := by
      simp only [mul_add, mul_one]
      omega
    have he := congrArg (· % a) ht'
    simpa using he
  intro p hp hpa
  have hcop := Nat.Coprime.of_dvd_right hpa (show Nat.Coprime t a from ht)
  refine ⟨t,?_,?_⟩
  · rw [Ne,ZMod.natCast_eq_zero_iff]
    exact hp.coprime_iff_not_dvd.mp hcop.symm
  · have := (ZMod.natCast_eq_zero_iff _ _).mpr (hpa.trans hd)
    simpa [sq] using this

private theorem field_digit {a : ℕ} (ha : 0 < a) (lo i : ℕ) :
    digit (aligned a >>> (8*(lo%a))) i =
      if (aligned a >>> (8*(lo%a))).testBit (8*i) then 1 else 0 := by
  apply digit_one
  intro j hj
  rw [Nat.testBit_shiftRight] at hj
  obtain ⟨r,hr,q,hq⟩ := repeatRow_bit 18 a _ _ (dvd_refl a) hj
  obtain ⟨t,_,he⟩ := bitsRow_bit ha _ _ hr
  omega


private def usable (m p : ℕ) : Prop :=
  p.Prime ∧ 2 < p ∧ 4 * p ^ 2 < m ∧ ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0

private theorem total_count {lo : ℕ} (hlo : 4194304 < lo)
    (L : List ℕ) (hl : L.length ≤ 125) (hn : L.Nodup)
    (hp : ∀ p ∈ L, p.Prime ∧ 2 < p ∧ p ≤ 701) (i : ℕ) :
    digit (total lo (rows L)) i ≤ L.length ∧
      ∃ P : Finset ℕ, (∀ p ∈ P, p ∈ L ∧ usable (lo+i) p) ∧
        digit (total lo (rows L)) i ≤ P.card := by
  induction L generalizing i with
  | nil => exact ⟨by simp [rows,total,digit],∅,by simp,by simp [rows,total,digit]⟩
  | cons p L ih =>
    rw [List.nodup_cons] at hn
    rw [List.length_cons] at hl ⊢
    obtain ⟨hpp,hp2,hp7⟩ := hp p (by simp)
    have ht := ih (by omega) hn.2 (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    let x := aligned p >>> (8*(lo%p))
    have hx (j : ℕ) : digit x j ≤ 1 := by
      unfold x
      rw [field_digit hpp.pos]
      split <;> omega
    obtain ⟨ha,P,hP,hb⟩ := ht i
    have he : digit (total lo (rows (p::L))) i =
        digit x i + digit (total lo (rows L)) i := by
      change digit (x + total lo (rows L)) i = _
      apply digit_add
      intro j _
      have := hx j
      have := (ht j).1
      omega
    rw [he]
    have := hx i
    refine ⟨by omega,?_⟩
    have hsub (q : ℕ) (hq : q ∈ P) : q ∈ p::L ∧ usable (lo+i) q :=
      ⟨List.mem_cons_of_mem _ (hP q hq).1,(hP q hq).2⟩
    by_cases h : x.testBit (8*i) = true
    · have hnot : p ∉ P := fun H => hn.1 (hP p H).1
      refine ⟨insert p P,?_,?_⟩
      · intro q hq
        rcases mem_insert.mp hq with rfl|hq
        · refine ⟨by simp,hpp,hp2,?_,field_hit hpp.pos h _ hpp (dvd_refl _)⟩
          have := Nat.pow_le_pow_left hp7 2
          omega
        · exact hsub q hq
      · rw [card_insert_of_notMem hnot]
        omega
    · refine ⟨P,hsub,?_⟩
      unfold x at h ⊢
      rwa [field_digit hpp.pos,if_neg h,zero_add]

private def covers (l u : ℕ) : Prop :=
  ∀ m : ℕ, 4194304 < m → l ≤ m → m < u →
    ∃ P : Finset ℕ, (∀ p ∈ P, usable m p) ∧ 30 ≤ P.card

set_option maxRecDepth 8192 in
private theorem check_sound {lo : ℕ} (hlo : 4194304 < lo) (h : check lo = true) :
    covers lo (lo+131072) := by
  intro m _ hl hu
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hl
  have hi : i < 131072 := by omega
  unfold check at h
  rw [table_eq] at h
  have H := check_guard hi h
  have ht := total_count hlo primes (by decide +kernel) primes_props.1 primes_props.2
  have hb (j : ℕ) (hj : j < 131072) : digit (98*ones 131072) j = 98 := by
    rw [digit_scale (fun l hl => (digit_ones (hl.trans_lt hj)).le) (by decide),digit_ones hj,mul_one]
  rw [digit_add,hb i hi] at H
  · obtain ⟨_,P,hP,hc⟩ := ht i
    exact ⟨P,fun p hp => (hP p hp).2,by omega⟩
  · intro j hj
    rw [hb j (hj.trans_lt hi)]
    have := (ht j).1
    have : primes.length = 125 := by decide +kernel
    omega

private theorem join {l m u : ℕ} (a : covers l m) (b : covers m u) : covers l u := by
  intro k hk hl hu
  by_cases h : k < m
  · exact a k hk hl h
  · exact b k hk (by omega) hu

private theorem run_sound {s n : ℕ} (hs : 4194304 < s) (h : run s n = true) :
    covers s (s+n*131072) := by
  induction n with
  | zero =>
    intro k _ h1 h2
    omega
  | succ n ih =>
    rw [run,Bool.and_eq_true] at h
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact join (ih h.2) (check_sound (by omega) h.1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem compute : covers 4194305 1635778561 := by
  have b0 : covers 4194305 9437185 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b1 : covers 9437185 14680065 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b2 : covers 14680065 19922945 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b3 : covers 19922945 25165825 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b4 : covers 25165825 30408705 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b5 : covers 30408705 35651585 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b6 : covers 35651585 40894465 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b7 : covers 40894465 46137345 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b8 : covers 46137345 51380225 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b9 : covers 51380225 56623105 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b10 : covers 56623105 61865985 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b11 : covers 61865985 67108865 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b12 : covers 67108865 72351745 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b13 : covers 72351745 77594625 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b14 : covers 77594625 82837505 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b15 : covers 82837505 88080385 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b16 : covers 88080385 93323265 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b17 : covers 93323265 98566145 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b18 : covers 98566145 103809025 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b19 : covers 103809025 109051905 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b20 : covers 109051905 114294785 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b21 : covers 114294785 119537665 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b22 : covers 119537665 124780545 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b23 : covers 124780545 130023425 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b24 : covers 130023425 135266305 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b25 : covers 135266305 140509185 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b26 : covers 140509185 145752065 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b27 : covers 145752065 150994945 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b28 : covers 150994945 156237825 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b29 : covers 156237825 161480705 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b30 : covers 161480705 166723585 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b31 : covers 166723585 171966465 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b32 : covers 171966465 177209345 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b33 : covers 177209345 182452225 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b34 : covers 182452225 187695105 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b35 : covers 187695105 192937985 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b36 : covers 192937985 198180865 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b37 : covers 198180865 203423745 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b38 : covers 203423745 208666625 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b39 : covers 208666625 213909505 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b40 : covers 213909505 219152385 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b41 : covers 219152385 224395265 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b42 : covers 224395265 229638145 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b43 : covers 229638145 234881025 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b44 : covers 234881025 240123905 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b45 : covers 240123905 245366785 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b46 : covers 245366785 250609665 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b47 : covers 250609665 255852545 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b48 : covers 255852545 261095425 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b49 : covers 261095425 266338305 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b50 : covers 266338305 271581185 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b51 : covers 271581185 276824065 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b52 : covers 276824065 282066945 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b53 : covers 282066945 287309825 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b54 : covers 287309825 292552705 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b55 : covers 292552705 297795585 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b56 : covers 297795585 303038465 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b57 : covers 303038465 308281345 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b58 : covers 308281345 313524225 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b59 : covers 313524225 318767105 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b60 : covers 318767105 324009985 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b61 : covers 324009985 329252865 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b62 : covers 329252865 334495745 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b63 : covers 334495745 339738625 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b64 : covers 339738625 344981505 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b65 : covers 344981505 350224385 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b66 : covers 350224385 355467265 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b67 : covers 355467265 360710145 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b68 : covers 360710145 365953025 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b69 : covers 365953025 371195905 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b70 : covers 371195905 376438785 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b71 : covers 376438785 381681665 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b72 : covers 381681665 386924545 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b73 : covers 386924545 392167425 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b74 : covers 392167425 397410305 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b75 : covers 397410305 402653185 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b76 : covers 402653185 407896065 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b77 : covers 407896065 413138945 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b78 : covers 413138945 418381825 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b79 : covers 418381825 423624705 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b80 : covers 423624705 428867585 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b81 : covers 428867585 434110465 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b82 : covers 434110465 439353345 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b83 : covers 439353345 444596225 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b84 : covers 444596225 449839105 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b85 : covers 449839105 455081985 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b86 : covers 455081985 460324865 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b87 : covers 460324865 465567745 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b88 : covers 465567745 470810625 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b89 : covers 470810625 476053505 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b90 : covers 476053505 481296385 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b91 : covers 481296385 486539265 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b92 : covers 486539265 491782145 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b93 : covers 491782145 497025025 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b94 : covers 497025025 502267905 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b95 : covers 502267905 507510785 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b96 : covers 507510785 512753665 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b97 : covers 512753665 517996545 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b98 : covers 517996545 523239425 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b99 : covers 523239425 528482305 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b100 : covers 528482305 533725185 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b101 : covers 533725185 538968065 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b102 : covers 538968065 544210945 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b103 : covers 544210945 549453825 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b104 : covers 549453825 554696705 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b105 : covers 554696705 559939585 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b106 : covers 559939585 565182465 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b107 : covers 565182465 570425345 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b108 : covers 570425345 575668225 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b109 : covers 575668225 580911105 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b110 : covers 580911105 586153985 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b111 : covers 586153985 591396865 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b112 : covers 591396865 596639745 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b113 : covers 596639745 601882625 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b114 : covers 601882625 607125505 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b115 : covers 607125505 612368385 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b116 : covers 612368385 617611265 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b117 : covers 617611265 622854145 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b118 : covers 622854145 628097025 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b119 : covers 628097025 633339905 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b120 : covers 633339905 638582785 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b121 : covers 638582785 643825665 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b122 : covers 643825665 649068545 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b123 : covers 649068545 654311425 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b124 : covers 654311425 659554305 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b125 : covers 659554305 664797185 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b126 : covers 664797185 670040065 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b127 : covers 670040065 675282945 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b128 : covers 675282945 680525825 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b129 : covers 680525825 685768705 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b130 : covers 685768705 691011585 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b131 : covers 691011585 696254465 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b132 : covers 696254465 701497345 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b133 : covers 701497345 706740225 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b134 : covers 706740225 711983105 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b135 : covers 711983105 717225985 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b136 : covers 717225985 722468865 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b137 : covers 722468865 727711745 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b138 : covers 727711745 732954625 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b139 : covers 732954625 738197505 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b140 : covers 738197505 743440385 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b141 : covers 743440385 748683265 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b142 : covers 748683265 753926145 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b143 : covers 753926145 759169025 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b144 : covers 759169025 764411905 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b145 : covers 764411905 769654785 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b146 : covers 769654785 774897665 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b147 : covers 774897665 780140545 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b148 : covers 780140545 785383425 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b149 : covers 785383425 790626305 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b150 : covers 790626305 795869185 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b151 : covers 795869185 801112065 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b152 : covers 801112065 806354945 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b153 : covers 806354945 811597825 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b154 : covers 811597825 816840705 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b155 : covers 816840705 822083585 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b156 : covers 822083585 827326465 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b157 : covers 827326465 832569345 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b158 : covers 832569345 837812225 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b159 : covers 837812225 843055105 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b160 : covers 843055105 848297985 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b161 : covers 848297985 853540865 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b162 : covers 853540865 858783745 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b163 : covers 858783745 864026625 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b164 : covers 864026625 869269505 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b165 : covers 869269505 874512385 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b166 : covers 874512385 879755265 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b167 : covers 879755265 884998145 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b168 : covers 884998145 890241025 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b169 : covers 890241025 895483905 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b170 : covers 895483905 900726785 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b171 : covers 900726785 905969665 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b172 : covers 905969665 911212545 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b173 : covers 911212545 916455425 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b174 : covers 916455425 921698305 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b175 : covers 921698305 926941185 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b176 : covers 926941185 932184065 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b177 : covers 932184065 937426945 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b178 : covers 937426945 942669825 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b179 : covers 942669825 947912705 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b180 : covers 947912705 953155585 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b181 : covers 953155585 958398465 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b182 : covers 958398465 963641345 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b183 : covers 963641345 968884225 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b184 : covers 968884225 974127105 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b185 : covers 974127105 979369985 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b186 : covers 979369985 984612865 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b187 : covers 984612865 989855745 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b188 : covers 989855745 995098625 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b189 : covers 995098625 1000341505 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b190 : covers 1000341505 1005584385 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b191 : covers 1005584385 1010827265 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b192 : covers 1010827265 1016070145 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b193 : covers 1016070145 1021313025 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b194 : covers 1021313025 1026555905 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b195 : covers 1026555905 1031798785 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b196 : covers 1031798785 1037041665 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b197 : covers 1037041665 1042284545 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b198 : covers 1042284545 1047527425 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b199 : covers 1047527425 1052770305 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b200 : covers 1052770305 1058013185 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b201 : covers 1058013185 1063256065 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b202 : covers 1063256065 1068498945 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b203 : covers 1068498945 1073741825 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b204 : covers 1073741825 1078984705 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b205 : covers 1078984705 1084227585 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b206 : covers 1084227585 1089470465 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b207 : covers 1089470465 1094713345 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b208 : covers 1094713345 1099956225 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b209 : covers 1099956225 1105199105 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b210 : covers 1105199105 1110441985 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b211 : covers 1110441985 1115684865 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b212 : covers 1115684865 1120927745 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b213 : covers 1120927745 1126170625 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b214 : covers 1126170625 1131413505 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b215 : covers 1131413505 1136656385 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b216 : covers 1136656385 1141899265 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b217 : covers 1141899265 1147142145 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b218 : covers 1147142145 1152385025 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b219 : covers 1152385025 1157627905 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b220 : covers 1157627905 1162870785 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b221 : covers 1162870785 1168113665 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b222 : covers 1168113665 1173356545 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b223 : covers 1173356545 1178599425 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b224 : covers 1178599425 1183842305 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b225 : covers 1183842305 1189085185 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b226 : covers 1189085185 1194328065 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b227 : covers 1194328065 1199570945 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b228 : covers 1199570945 1204813825 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b229 : covers 1204813825 1210056705 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b230 : covers 1210056705 1215299585 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b231 : covers 1215299585 1220542465 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b232 : covers 1220542465 1225785345 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b233 : covers 1225785345 1231028225 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b234 : covers 1231028225 1236271105 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b235 : covers 1236271105 1241513985 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b236 : covers 1241513985 1246756865 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b237 : covers 1246756865 1251999745 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b238 : covers 1251999745 1257242625 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b239 : covers 1257242625 1262485505 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b240 : covers 1262485505 1267728385 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b241 : covers 1267728385 1272971265 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b242 : covers 1272971265 1278214145 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b243 : covers 1278214145 1283457025 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b244 : covers 1283457025 1288699905 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b245 : covers 1288699905 1293942785 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b246 : covers 1293942785 1299185665 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b247 : covers 1299185665 1304428545 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b248 : covers 1304428545 1309671425 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b249 : covers 1309671425 1314914305 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b250 : covers 1314914305 1320157185 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b251 : covers 1320157185 1325400065 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b252 : covers 1325400065 1330642945 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b253 : covers 1330642945 1335885825 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b254 : covers 1335885825 1341128705 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b255 : covers 1341128705 1346371585 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b256 : covers 1346371585 1351614465 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b257 : covers 1351614465 1356857345 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b258 : covers 1356857345 1362100225 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b259 : covers 1362100225 1367343105 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b260 : covers 1367343105 1372585985 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b261 : covers 1372585985 1377828865 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b262 : covers 1377828865 1383071745 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b263 : covers 1383071745 1388314625 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b264 : covers 1388314625 1393557505 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b265 : covers 1393557505 1398800385 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b266 : covers 1398800385 1404043265 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b267 : covers 1404043265 1409286145 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b268 : covers 1409286145 1414529025 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b269 : covers 1414529025 1419771905 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b270 : covers 1419771905 1425014785 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b271 : covers 1425014785 1430257665 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b272 : covers 1430257665 1435500545 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b273 : covers 1435500545 1440743425 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b274 : covers 1440743425 1445986305 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b275 : covers 1445986305 1451229185 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b276 : covers 1451229185 1456472065 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b277 : covers 1456472065 1461714945 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b278 : covers 1461714945 1466957825 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b279 : covers 1466957825 1472200705 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b280 : covers 1472200705 1477443585 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b281 : covers 1477443585 1482686465 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b282 : covers 1482686465 1487929345 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b283 : covers 1487929345 1493172225 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b284 : covers 1493172225 1498415105 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b285 : covers 1498415105 1503657985 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b286 : covers 1503657985 1508900865 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b287 : covers 1508900865 1514143745 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b288 : covers 1514143745 1519386625 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b289 : covers 1519386625 1524629505 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b290 : covers 1524629505 1529872385 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b291 : covers 1529872385 1535115265 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b292 : covers 1535115265 1540358145 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b293 : covers 1540358145 1545601025 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b294 : covers 1545601025 1550843905 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b295 : covers 1550843905 1556086785 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b296 : covers 1556086785 1561329665 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b297 : covers 1561329665 1566572545 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b298 : covers 1566572545 1571815425 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b299 : covers 1571815425 1577058305 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b300 : covers 1577058305 1582301185 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b301 : covers 1582301185 1587544065 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b302 : covers 1587544065 1592786945 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b303 : covers 1592786945 1598029825 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b304 : covers 1598029825 1603272705 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b305 : covers 1603272705 1608515585 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b306 : covers 1608515585 1613758465 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b307 : covers 1613758465 1619001345 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b308 : covers 1619001345 1624244225 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b309 : covers 1624244225 1629487105 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b310 : covers 1629487105 1634729985 := run_sound (n:=40) (by decide) (by decide +kernel)
  have b311 : covers 1634729985 1635778561 := run_sound (n:=8) (by decide) (by decide +kernel)
  exact (join (join (join (join (join (join (join (join (join b0 b1) (join b2 b3)) (join (join b4 b5) (join b6 b7))) (join (join (join b8 b9) (join b10 b11)) (join (join b12 b13) (join b14 b15)))) (join (join (join (join b16 b17) (join b18 b19)) (join (join b20 b21) (join b22 b23))) (join (join (join b24 b25) (join b26 b27)) (join (join b28 b29) (join b30 b31))))) (join (join (join (join (join b32 b33) (join b34 b35)) (join (join b36 b37) (join b38 b39))) (join (join (join b40 b41) (join b42 b43)) (join (join b44 b45) (join b46 b47)))) (join (join (join (join b48 b49) (join b50 b51)) (join (join b52 b53) (join b54 b55))) (join (join (join b56 b57) (join b58 b59)) (join (join b60 b61) (join b62 b63)))))) (join (join (join (join (join (join b64 b65) (join b66 b67)) (join (join b68 b69) (join b70 b71))) (join (join (join b72 b73) (join b74 b75)) (join (join b76 b77) (join b78 b79)))) (join (join (join (join b80 b81) (join b82 b83)) (join (join b84 b85) (join b86 b87))) (join (join (join b88 b89) (join b90 b91)) (join (join b92 b93) (join b94 b95))))) (join (join (join (join (join b96 b97) (join b98 b99)) (join (join b100 b101) (join b102 b103))) (join (join (join b104 b105) (join b106 b107)) (join (join b108 b109) (join b110 b111)))) (join (join (join (join b112 b113) (join b114 b115)) (join (join b116 b117) (join b118 b119))) (join (join (join b120 b121) (join b122 b123)) (join (join b124 b125) (join b126 b127))))))) (join (join (join (join (join (join (join b128 b129) (join b130 b131)) (join (join b132 b133) (join b134 b135))) (join (join (join b136 b137) (join b138 b139)) (join (join b140 b141) (join b142 b143)))) (join (join (join (join b144 b145) (join b146 b147)) (join (join b148 b149) (join b150 b151))) (join (join (join b152 b153) (join b154 b155)) (join (join b156 b157) (join b158 b159))))) (join (join (join (join (join b160 b161) (join b162 b163)) (join (join b164 b165) (join b166 b167))) (join (join (join b168 b169) (join b170 b171)) (join (join b172 b173) (join b174 b175)))) (join (join (join (join b176 b177) (join b178 b179)) (join (join b180 b181) (join b182 b183))) (join (join (join b184 b185) (join b186 b187)) (join (join b188 b189) (join b190 b191)))))) (join (join (join (join (join (join b192 b193) (join b194 b195)) (join (join b196 b197) (join b198 b199))) (join (join (join b200 b201) (join b202 b203)) (join (join b204 b205) (join b206 b207)))) (join (join (join (join b208 b209) (join b210 b211)) (join (join b212 b213) (join b214 b215))) (join (join (join b216 b217) (join b218 b219)) (join (join b220 b221) (join b222 b223))))) (join (join (join (join (join b224 b225) (join b226 b227)) (join (join b228 b229) (join b230 b231))) (join (join (join b232 b233) (join b234 b235)) (join (join b236 b237) (join b238 b239)))) (join (join (join (join b240 b241) (join b242 b243)) (join (join b244 b245) (join b246 b247))) (join (join (join b248 b249) (join b250 b251)) (join (join b252 b253) (join b254 b255)))))))) (join (join (join (join (join (join b256 b257) (join b258 b259)) (join (join b260 b261) (join b262 b263))) (join (join (join b264 b265) (join b266 b267)) (join (join b268 b269) (join b270 b271)))) (join (join (join (join b272 b273) (join b274 b275)) (join (join b276 b277) (join b278 b279))) (join (join (join b280 b281) (join b282 b283)) (join (join b284 b285) (join b286 b287))))) (join (join (join (join (join b288 b289) (join b290 b291)) (join (join b292 b293) (join b294 b295))) (join (join (join b296 b297) (join b298 b299)) (join (join b300 b301) (join b302 b303)))) (join (join (join b304 b305) (join b306 b307)) (join (join b308 b309) (join b310 b311))))))

theorem high_range_false {m : ℕ} (hlo : 4194304 < m) (hhi : m ≤ 1635778560)
    (hsingle29 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p ∧ 4 * p ^ 2 < m ∧
       ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) → P.card ≤ 29) : False := by
  obtain ⟨P,hP,hc⟩ := compute m hlo (by omega) (by omega)
  have := hsingle29 P hP
  omega

end A095811HighSieve

private theorem forms_pos_mod8_3 {m : ℕ} (hm : 4 < m) (h8 : m % 8 = 3) :
    0 < (CensusTheory.forms m).ncard := by
  refine (Set.ncard_pos (CensusTheory.forms_finite m)).mpr ⟨(1, 1, (m + 1) / 4), ?_⟩
  refine ⟨by norm_num, by dsimp only; omega, by norm_num, fun _ => by norm_num, ?_, ?_⟩
  · dsimp only
    have hdiv : 4 * ((m + 1) / 4) = m + 1 := by omega
    have hdivZ : (4 : ℤ) * (((m + 1) / 4 : ℕ) : ℤ) = (m : ℤ) + 1 := by exact_mod_cast hdiv
    push_cast; linarith
  · exact Nat.gcd_one_left _

private theorem forms_pos_four {m : ℕ} (hm : 4 < m) :
    0 < (CensusTheory.forms (4 * m)).ncard := by
  refine (Set.ncard_pos (CensusTheory.forms_finite (4 * m))).mpr ⟨(1, 0, m), ?_⟩
  refine ⟨by norm_num, by dsimp only; omega, by norm_num, fun _ => by norm_num, ?_, ?_⟩
  · dsimp only; push_cast; ring
  · exact Nat.gcd_one_left _

theorem OMA.solution : OMA.R_oeis_a095811_R1_H2_R1.H2 := by
  intro n m hn1 hn30 hgt h4 h7 hcard
  by_cases hle : m ≤ 4194304
  · exact CensusTheory.low_4M hn1 hn30 hgt hle h4 h7 hcard
  · exfalso
    have hm4M : 4194304 < m := by omega
    have hm4 : 4 < m := by omega
    have hmod : m % 8 = 3 ∨ m % 4 = 1 ∨ m % 4 = 2 := by omega
    rcases hmod with h8 | h41 | h42
    · have hcard60 : (CensusTheory.forms m).ncard ≤ 60 := by
        change (CensusTheory.forms (if m % 8 = 3 then m else 4 * m)).ncard ≤
          (if m % 8 = 3 then 2 else 4) * n at hcard
        simp only [h8, if_true] at hcard
        omega
      have hpair4 := CensusTheory.pair_count hm4 (Or.inl ⟨h8, hcard60⟩)
      have hsingle29 := CensusTheory.single_count hm4 (Or.inl ⟨h8, hcard60⟩)
      by_cases hcap : m ≤ 1431306240
      · exact A095811HighSieve.high_range_false hm4M (by omega) hsingle29
      · exact A095811DetBridge.contra_large_mod8_3 (by omega)
          (forms_pos_mod8_3 hm4 h8) hcard60
          (fun X hX P hP => CensusTheory.count_split (by omega) (Or.inr (by omega)) hX P hP)
          hpair4 hsingle29
    · have hne3 : m % 8 ≠ 3 := by omega
      have hcard120 : (CensusTheory.forms (4 * m)).ncard ≤ 120 := by
        change (CensusTheory.forms (if m % 8 = 3 then m else 4 * m)).ncard ≤
          (if m % 8 = 3 then 2 else 4) * n at hcard
        simp only [hne3, if_false] at hcard
        omega
      have hpair4 := CensusTheory.pair_count hm4 (Or.inr ⟨Or.inl h41, hcard120⟩)
      have hsingle29 := CensusTheory.single_count hm4 (Or.inr ⟨Or.inl h41, hcard120⟩)
      have hsingle60 := CensusTheory.single_count_four hm4 (Or.inl h41) hcard120
      by_cases hcap : m ≤ 1635778560
      · exact A095811HighSieve.high_range_false hm4M hcap hsingle29
      · exact A095811DetBridge.contra_large_mod4 (by omega)
          (forms_pos_four hm4) hcard120
          (fun X hX P hP => CensusTheory.count_split (by omega) (Or.inl (by omega)) hX P hP)
          hpair4 hsingle29 hsingle60
    · have hne3 : m % 8 ≠ 3 := by omega
      have hcard120 : (CensusTheory.forms (4 * m)).ncard ≤ 120 := by
        change (CensusTheory.forms (if m % 8 = 3 then m else 4 * m)).ncard ≤
          (if m % 8 = 3 then 2 else 4) * n at hcard
        simp only [hne3, if_false] at hcard
        omega
      have hpair4 := CensusTheory.pair_count hm4 (Or.inr ⟨Or.inr h42, hcard120⟩)
      have hsingle29 := CensusTheory.single_count hm4 (Or.inr ⟨Or.inr h42, hcard120⟩)
      have hsingle60 := CensusTheory.single_count_four hm4 (Or.inr h42) hcard120
      by_cases hcap : m ≤ 1635778560
      · exact A095811HighSieve.high_range_false hm4M hcap hsingle29
      · exact A095811DetBridge.contra_large_mod4 (by omega)
          (forms_pos_four hm4) hcard120
          (fun X hX P hP => CensusTheory.count_split (by omega) (Or.inl (by omega)) hX P hP)
          hpair4 hsingle29 hsingle60
