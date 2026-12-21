import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1
import Mathlib

/-! The finite, rounded dimension-one sieve at the fixed prime-box level. -/
-- Credit: @ZJU-LAPUTA

section
/- Elementary estimates and identities used in the linear-sieve argument. -/
-- Credit: @ZJU-LAPUTA
-- Adapted Apache-2.0 Lean material from subfish-zhou/goldbach-lean, revision 9d4c3a4.

namespace MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility
end MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne.Section13QhatMajorantClosure
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne.Section13QhatMajorantClosure
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne.SourceClaim146AssemblyNext
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne.SourceClaim146AssemblyNext
namespace Section10CanonicalXi
end Section10CanonicalXi
namespace Section10Equation1053
end Section10Equation1053
namespace Section10Equation1053KernelExpansion
end Section10Equation1053KernelExpansion
namespace Section10Equation1053MinusFirstCrossing
end Section10Equation1053MinusFirstCrossing
namespace Section10Equation1053NonCircular
end Section10Equation1053NonCircular
namespace Section10Equation1055UniformStationary
end Section10Equation1055UniformStationary
namespace Section10Equation1056ScalarAbsorption
end Section10Equation1056ScalarAbsorption
namespace Section10Lemma1017Comparison
end Section10Lemma1017Comparison
namespace Section10Lemma1028
end Section10Lemma1028
namespace Section10Lemma1028FirstCrossing
end Section10Lemma1028FirstCrossing
namespace Section10Lemma1028PlusAssembly
end Section10Lemma1028PlusAssembly
namespace Section10MinusFirstCrossingProducer
end Section10MinusFirstCrossingProducer
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
end MathlibNt.SieveTheory.LiLiuPrereqWF
end

section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
end MathlibNt.SieveTheory.LiLiuPrereqWF
end

section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
end MathlibNt.SieveTheory.LiLiuPrereqWF
end

section
open MeasureTheory Set
open scoped Interval
namespace MathlibNt.SieveTheory.SuzukiMainTermNormalization
theorem hasDerivAt_log_div_log {D x : ℝ} (hx : x ≠ 0) (hlogx : Real.log x ≠ 0) :
    HasDerivAt (fun y : ℝ => Real.log D / Real.log y)
      (- Real.log D / (x * (Real.log x) ^ 2)) x := by
  convert ((hasDerivAt_const x (Real.log D)).div
    (Real.hasDerivAt_log hx) hlogx) using 1 <;> try rfl
  ring
theorem stieltjesMainTerm_changeOfVariables
    {D w z s σ : ℝ} {H : ℝ → ℝ}
    (hD : 1 < D) (hs : 0 < s) (hsσ : s ≤ σ)
    (hz : z = D ^ (1 / s)) (hw : w = D ^ (1 / σ))
    (hH : Continuous H) :
    (∫ x in w..z,
      H (Real.log D / Real.log x) *
        (Real.log z / (x * (Real.log x) ^ 2))) =
      (1 / s) * ∫ t in s..σ, H t := by
  have hσ : 0 < σ := hs.trans_le hsσ
  have hD0 : 0 < D := lt_trans (by norm_num) hD
  have hlogD : Real.log D ≠ 0 := ne_of_gt (Real.log_pos hD)
  have hzpos : 0 < z := by rw [hz]; positivity
  have hwpos : 0 < w := by rw [hw]; positivity
  have hlogz : Real.log z = Real.log D / s := by
    rw [hz, Real.log_rpow hD0]
    ring
  have hlogw : Real.log w = Real.log D / σ := by
    rw [hw, Real.log_rpow hD0]
    ring
  have hz1 : 1 < z := by
    rw [hz]
    exact Real.one_lt_rpow hD (by positivity)
  have hw1 : 1 < w := by
    rw [hw]
    exact Real.one_lt_rpow hD (by positivity)
  have hwz : w ≤ z := by
    rw [hw, hz]
    exact Real.rpow_le_rpow_of_exponent_le hD.le
      (one_div_le_one_div_of_le hs hsσ)
  let f : ℝ → ℝ := fun x => Real.log D / Real.log x
  let f' : ℝ → ℝ := fun x => - Real.log D / (x * (Real.log x) ^ 2)
  have hf : ∀ x ∈ [[w, z]], HasDerivAt f (f' x) x := by
    intro x hx
    have hxIcc : x ∈ Icc w z := by simpa [uIcc_of_le hwz] using hx
    have hx1 : 1 < x := hw1.trans_le hxIcc.1
    exact hasDerivAt_log_div_log (ne_of_gt (lt_trans (by norm_num) hx1))
      (ne_of_gt (Real.log_pos hx1))
  have hf' : ContinuousOn f' [[w, z]] := by
    intro x hx
    have hxIcc : x ∈ Icc w z := by simpa [uIcc_of_le hwz] using hx
    have hx1 : 1 < x := hw1.trans_le hxIcc.1
    have hx0 : x ≠ 0 := ne_of_gt (lt_trans (by norm_num) hx1)
    have hlogx : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx1)
    apply ContinuousAt.continuousWithinAt
    dsimp [f']
    exact continuousAt_const.div
      (continuousAt_id.mul ((Real.continuousAt_log hx0).pow 2))
      (mul_ne_zero hx0 (pow_ne_zero 2 hlogx))
  have hsubst := intervalIntegral.integral_comp_mul_deriv hf hf' hH
  have hfw : f w = σ := by
    dsimp [f]
    rw [hlogw]
    field_simp
  have hfz : f z = s := by
    dsimp [f]
    rw [hlogz]
    field_simp
  rw [hfw, hfz] at hsubst
  calc
    (∫ x in w..z,
        H (Real.log D / Real.log x) *
          (Real.log z / (x * (Real.log x) ^ 2))) =
        (-1 / s) * ∫ x in w..z, (H ∘ f) x * f' x := by
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro x hx
          dsimp [f, f']
          rw [hlogz]
          field_simp
    _ = (-1 / s) * ∫ t in σ..s, H t := by rw [hsubst]
    _ = (1 / s) * ∫ t in s..σ, H t := by
      rw [intervalIntegral.integral_symm]
      ring
end MathlibNt.SieveTheory.SuzukiMainTermNormalization
end

section
open Set
namespace MathlibNt.SieveTheory.SuzukiPowerCoordinates
theorem log_upper_endpoint
    {D s z : ℝ} (hD : 1 < D) (_hs : 0 < s)
    (hz : z = D ^ (1 / s)) :
    Real.log z = Real.log D / s := by
  have hD0 : 0 < D := zero_lt_one.trans hD
  rw [hz, Real.log_rpow hD0]
  ring
theorem log_lower_endpoint
    {D σ w : ℝ} (hD : 1 < D) (_hσ : 0 < σ)
    (hw : w = D ^ (1 / σ)) :
    Real.log w = Real.log D / σ := by
  exact log_upper_endpoint hD _hσ hw
theorem endpoints_order
    {D s σ w z : ℝ} (hD : 1 < D) (hs : 0 < s) (hsσ : s ≤ σ)
    (hz : z = D ^ (1 / s)) (hw : w = D ^ (1 / σ)) :
    1 < w ∧ w ≤ z := by
  have hσ : 0 < σ := hs.trans_le hsσ
  constructor
  · rw [hw]
    exact Real.one_lt_rpow hD (by positivity)
  · rw [hw, hz]
    exact Real.rpow_le_rpow_of_exponent_le hD.le
      (one_div_le_one_div_of_le hs hsσ)
theorem log_div_log_mem_Icc
    {D s σ w z x : ℝ} (hD : 1 < D) (hs : 0 < s) (hsσ : s ≤ σ)
    (hz : z = D ^ (1 / s)) (hw : w = D ^ (1 / σ))
    (hx : x ∈ Set.Icc w z) :
    Real.log D / Real.log x ∈ Set.Icc s σ := by
  have hσ : 0 < σ := hs.trans_le hsσ
  have hord := endpoints_order hD hs hsσ hz hw
  have hx1 : 1 < x := hord.1.trans_le hx.1
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hlogw : Real.log w = Real.log D / σ :=
    log_lower_endpoint hD hσ hw
  have hlogz : Real.log z = Real.log D / s :=
    log_upper_endpoint hD hs hz
  have hlogwx : Real.log w ≤ Real.log x :=
    Real.strictMonoOn_log.monotoneOn
      (zero_lt_one.trans hord.1) (zero_lt_one.trans hx1) hx.1
  have hlogxz : Real.log x ≤ Real.log z :=
    Real.strictMonoOn_log.monotoneOn
      (zero_lt_one.trans hx1)
      (zero_lt_one.trans (lt_of_lt_of_le hord.1 hord.2)) hx.2
  constructor
  · rw [le_div_iff₀ hlogx]
    rw [hlogz] at hlogxz
    simpa [mul_comm] using (le_div_iff₀ hs).mp hlogxz
  · rw [div_le_iff₀ hlogx]
    rw [hlogw] at hlogwx
    simpa [mul_comm] using (div_le_iff₀ hσ).mp hlogwx
theorem coordinate_at_upper
    {D s z : ℝ} (hD : 1 < D) (hs : 0 < s)
    (hz : z = D ^ (1 / s)) :
    Real.log D / Real.log z = s := by
  rw [log_upper_endpoint hD hs hz]
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hlogD0 : Real.log D ≠ 0 := ne_of_gt (Real.log_pos hD)
  field_simp
theorem coordinate_at_lower
    {D σ w : ℝ} (hD : 1 < D) (hσ : 0 < σ)
    (hw : w = D ^ (1 / σ)) :
    Real.log D / Real.log w = σ := by
  exact coordinate_at_upper hD hσ hw
end MathlibNt.SieveTheory.SuzukiPowerCoordinates
end

section
namespace MathlibNt.SieveTheory.LinearSieve
open Real BoundingSieve
open scoped Classical
theorem Internal.sum_divisors_eq_sum_primeFactors_powerset {n : ℕ}
    (hn : Squarefree n) (f : ℕ → ℝ) :
    ∑ d ∈ n.divisors, f d =
      ∑ s ∈ n.primeFactors.powerset, f (s.prod id) := by
  simpa only [Nat.divisors_filter_squarefree_of_squarefree hn, Nat.factors_eq,
    List.toFinset_coe, Nat.toFinset_factors, Finset.prod_val] using
    (Nat.sum_divisors_filter_squarefree (f := f) hn.ne_zero)
end MathlibNt.SieveTheory.LinearSieve
end

section
namespace MathlibNt.SieveTheory.LinearSieve
open Real BoundingSieve
open scoped Classical
theorem sorted_prefix_toFinset_eq_filter_ge (s : Finset ℕ) (i : ℕ)
    (hi : i < (s.sort (· ≥ ·)).length) :
    ((s.sort (· ≥ ·)).take (i + 1)).toFinset =
      s.filter (fun q => (s.sort (· ≥ ·))[i] ≤ q) := by
  symm
  ext q
  simp only [Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨hq, hle⟩
    obtain ⟨j, hj, rfl⟩ :=
      List.mem_iff_getElem.mp ((Finset.mem_sort (· ≥ ·)).mpr hq)
    have hji := (s.sortedGT_sort.getElem_le_getElem_iff).mp hle
    exact List.mem_take_iff_getElem.mpr ⟨j, by omega, rfl⟩
  · intro hq
    obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hq
    refine ⟨(Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem (by omega)), ?_⟩
    exact s.sortedGT_sort.getElem_le_getElem_iff.mpr (by omega)
theorem sorted_prefix_card_eq_filter_ge (s : Finset ℕ) (i : ℕ)
    (hi : i < (s.sort (· ≥ ·)).length) :
    (s.filter (fun q => (s.sort (· ≥ ·))[i] ≤ q)).card = i + 1 := by
  rw [← sorted_prefix_toFinset_eq_filter_ge s i hi,
    List.toFinset_card_of_nodup (Finset.sort_nodup s (· ≥ ·)).take,
    List.length_take]
  exact Nat.min_eq_left (by omega)
end MathlibNt.SieveTheory.LinearSieve
end

section
namespace MathlibNt.SieveTheory.LinearSieve
open Real BoundingSieve
open scoped Classical
theorem factorial_mul_sum_powersetCard_prod_le_pow_sum
    {α : Type*} [DecidableEq α] (P : Finset α) (w : α → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) (ell : ℕ) :
    (ell.factorial : ℝ) * (∑ u ∈ P.powersetCard ell, ∏ p ∈ u, w p) ≤
     (∑ p ∈ P, w p) ^ ell := by
  induction P using Finset.induction generalizing ell with
  | empty =>
     cases ell with
     | zero => simp
     | succ n => rw [Finset.powersetCard_eq_empty.mpr (by simp)]; simp
  | @insert a P ha ih =>
     have hwa : 0 ≤ w a := hw a (by simp)
     have hwP : ∀ p ∈ P, 0 ≤ w p := fun p hp => hw p (by simp [hp])
     cases ell with
     | zero => simp
     | succ n =>
         rw [Finset.powersetCard_succ_insert ha]
         have hdisj : Disjoint (P.powersetCard n.succ)
             ((P.powersetCard n).image (insert a)) := by
           rw [Finset.disjoint_left]
           intro u hu hu'
           obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu'
           have hva : a ∈ insert a v := Finset.mem_insert_self a v
           exact ha ((Finset.mem_powersetCard.mp hu).1 hva)
         rw [Finset.sum_union hdisj]
         have himage :
             ∑ u ∈ (P.powersetCard n).image (insert a), ∏ p ∈ u, w p =
               w a * ∑ u ∈ P.powersetCard n, ∏ p ∈ u, w p := by
           rw [Finset.sum_image]
           · rw [Finset.mul_sum]
             apply Finset.sum_congr rfl
             intro u hu
             have hau : a ∉ u :=
               fun hau => ha ((Finset.mem_powersetCard.mp hu).1 hau)
             rw [Finset.prod_insert hau]
           · intro u hu v hv huv
             have hau : a ∉ u :=
               fun hau => ha ((Finset.mem_powersetCard.mp hu).1 hau)
             have hav : a ∉ v :=
               fun hav => ha ((Finset.mem_powersetCard.mp hv).1 hav)
             have h := congrArg (fun t => t.erase a) huv
             simpa [hau, hav] using h
         rw [himage]
         have ih_succ := ih hwP n.succ
         have ih_n := ih hwP n
         have hsum_nonneg : 0 ≤ ∑ p ∈ P, w p := Finset.sum_nonneg hwP
         calc
           (n.succ.factorial : ℝ) *
               ((∑ u ∈ P.powersetCard n.succ, ∏ p ∈ u, w p) +
                 w a * ∑ u ∈ P.powersetCard n, ∏ p ∈ u, w p)
               = (n.succ.factorial : ℝ) *
                   (∑ u ∈ P.powersetCard n.succ, ∏ p ∈ u, w p) +
                 (n.succ : ℝ) * w a *
                   ((n.factorial : ℝ) *
                     ∑ u ∈ P.powersetCard n, ∏ p ∈ u, w p) := by
                   rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
                   ring
           _ ≤ (∑ p ∈ P, w p) ^ n.succ +
                 (n.succ : ℝ) * w a * (∑ p ∈ P, w p) ^ n :=
                   add_le_add ih_succ
                     (mul_le_mul_of_nonneg_left ih_n
                       (mul_nonneg (Nat.cast_nonneg _) hwa))
           _ ≤ ((∑ p ∈ P, w p) + w a) ^ n.succ := by
                   have hpow := pow_add_mul_le_add_pow hsum_nonneg
                     (add_nonneg (mul_nonneg (by norm_num) hsum_nonneg) hwa) n.succ
                   rw [Nat.succ_sub_one] at hpow
                   simpa [mul_assoc, mul_left_comm, mul_comm] using hpow
           _ = (∑ p ∈ insert a P, w p) ^ n.succ := by
                   rw [Finset.sum_insert ha, add_comm]
end MathlibNt.SieveTheory.LinearSieve
end

section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open ArithmeticFunction Finset LiLiuPrereqWFAdmissibility
open scoped Classical
end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
end

section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open LiLiuPrereqWFAdmissibility
end MathlibNt.SieveTheory.LiLiuPrereqWF
end

section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction
open scoped Classical
end MathlibNt.SieveTheory.LiLiuPrereqWF
end

section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open ArithmeticFunction Finset
open scoped Classical
end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
end

section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open ArithmeticFunction Finset
open scoped Classical
end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
end

section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open Finset
open scoped Classical
end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
end

section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
end
end

section
open scoped ArithmeticFunction.Moebius
open scoped ArithmeticFunction.zeta
namespace MathlibNt.SieveTheory.SwitchingPrinciple
open Real Finset
open MeasureTheory intervalIntegral
open scoped Classical
open scoped Asymptotics
namespace Internal
end Internal
open Internal
theorem transformedH_monotoneOn
    {D w z s σ : ℝ} {H : ℝ → ℝ}
    (hD : 1 < D) (hw : 1 < w) (_hwz : w ≤ z)
    (hcoord : ∀ x ∈ Set.Icc w z, Real.log D / Real.log x ∈ Set.Icc s σ)
    (hH : ∀ t ∈ Set.Icc s σ, 0 ≤ H t)
    (hHt : AntitoneOn (fun t => H t * t) (Set.Icc s σ)) :
    MonotoneOn (fun x => H (Real.log D / Real.log x)) (Set.Icc w z) := by
  intro x hx y hy hxy
  have hx1 : 1 < x := lt_of_lt_of_le hw hx.1
  have hy1 : 1 < y := lt_of_lt_of_le hx1 hxy
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hlogy : 0 < Real.log y := Real.log_pos hy1
  have hlogxy : Real.log x ≤ Real.log y :=
    Real.strictMonoOn_log.monotoneOn (by exact hx1.trans' zero_lt_one)
      (by exact hy1.trans' zero_lt_one) hxy
  let tx := Real.log D / Real.log x
  let ty := Real.log D / Real.log y
  have htx : tx ∈ Set.Icc s σ := hcoord x hx
  have hty : ty ∈ Set.Icc s σ := hcoord y hy
  have htypos : 0 < ty := div_pos hlogD hlogy
  have htyle : ty ≤ tx := by
    dsimp [tx, ty]
    apply (div_le_div_iff₀ hlogy hlogx).2
    nlinarith
  have hprod : H tx * tx ≤ H ty * ty := hHt hty htx htyle
  have hHx : 0 ≤ H tx := hH tx htx
  have haux : H tx * ty ≤ H tx * tx := mul_le_mul_of_nonneg_left htyle hHx
  have := le_trans haux hprod
  nlinarith
theorem pairwise_imp_of_mem {α : Type*} {R T : α → α → Prop} {l : List α}
    (hR : l.Pairwise R)
    (hT : ∀ x ∈ l, ∀ y ∈ l, R x y → T x y) : l.Pairwise T := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.pairwise_cons] at hR ⊢
      refine ⟨?_, ih hR.2 ?_⟩
      · intro b hb
        exact hT a (by simp) b (by simp [hb]) (hR.1 b hb)
      · intro x hx y hy hxy
        exact hT x (by simp [hx]) y (by simp [hy]) hxy
end MathlibNt.SieveTheory.SwitchingPrinciple
end

section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
end MathlibNt.SieveTheory
end

section
namespace MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.KappaOneModel
open MeasureTheory intervalIntegral
open scoped Interval
noncomputable section
lemma continuousOn_integral_to_const {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    ContinuousOn (fun x => ∫ t in x..b, f t) (Set.Icc a b) := by
  have hInt : IntegrableOn f (Set.uIcc a b) := by
    simpa only [Set.uIcc_of_le hab] using hf.integrableOn_Icc
  simpa only [Set.uIcc_of_le hab] using
    intervalIntegral.continuousOn_primitive_interval_left hInt
end
end MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.KappaOneModel
namespace MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
end MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
end

section
open scoped Classical BigOperators
open MeasureTheory Set
namespace MathlibNt.SieveTheory.SwitchingPrinciple
end MathlibNt.SieveTheory.SwitchingPrinciple
end

section
open scoped Classical BigOperators
open Set
namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144KappaOne
namespace ErrorSign
end ErrorSign
lemma h2Sieve_errorBase_pos {D d s : ℝ} (hD : 1 < D) (hs : 0 ≤ s) :
    0 < 1 + s ^ d / Real.log D :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (div_nonneg (Real.rpow_nonneg hs _) (Real.log_pos hD).le)
end SuzukiLemma144KappaOne
end MathlibNt.SieveTheory.SwitchingPrinciple
end

section
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
theorem AntitoneOn.mul_nonneg_on {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : AntitoneOn f S) (hg : AntitoneOn g S)
    (hf0 : ∀ x ∈ S, 0 ≤ f x) (hg0 : ∀ x ∈ S, 0 ≤ g x) :
    AntitoneOn (fun x => f x * g x) S := by
  intro x hx y hy hxy
  exact mul_le_mul (hf hx hy hxy) (hg hx hy hxy) (hg0 y hy) (hf0 x hx)
theorem ratio_rpow_antitoneOn_Ioi {Δ : ℝ} (hΔ : -1 ≤ Δ) :
    AntitoneOn (fun t : ℝ => (t / (t - 1)) ^ (1 + Δ)) (Ioi 1) := by
  intro x hx y hy hxy
  have hxm : 0 < x - 1 := sub_pos.mpr hx
  have hym : 0 < y - 1 := sub_pos.mpr hy
  have hratio : y / (y - 1) ≤ x / (x - 1) := by
    rw [div_le_div_iff₀ hym hxm]
    nlinarith
  exact Real.rpow_le_rpow
    (div_nonneg (zero_lt_one.trans hy).le (sub_nonneg.mpr hy.le)) hratio (by linarith)
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end

section
open Set Filter Topology
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
lemma h2Sieve_rpow_deriv_factor {B F t : ℝ} (hB : 0 < B) :
    F * t * B ^ (t - 1) + B ^ t * Real.log B =
      B ^ t * (Real.log B + t * F / B) := by
  rw [Real.rpow_sub hB, Real.rpow_one]
  field_simp [ne_of_gt hB]
  ring
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end

section
open Set Filter Topology
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
lemma h2Sieve_hasDerivAt_ratio_rpow
    {Δ t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun x : ℝ => (x / (x - 1)) ^ (1 + Δ))
      (-((1 + Δ) * (t / (t - 1)) ^ (1 + Δ) / (t * (t - 1)))) t := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have htm0 : 0 < t - 1 := sub_pos.mpr ht
  have hr : 0 < t / (t - 1) := div_pos ht0 htm0
  have hq : HasDerivAt (fun x : ℝ => x / (x - 1)) (-1 / (t - 1) ^ 2) t := by
    have h' : HasDerivAt (fun x : ℝ => x / (x - 1))
        ((1 * (t - 1) - t * 1) / (t - 1) ^ 2) t :=
      (hasDerivAt_id t).div ((hasDerivAt_id t).sub_const 1) (ne_of_gt htm0)
    apply h'.congr_deriv
    ring
  have hp := hq.rpow_const (p := 1 + Δ) (Or.inl (ne_of_gt hr))
  convert hp using 1
  rw [Real.rpow_sub_one (ne_of_gt hr)]
  field_simp [ne_of_gt ht0, ne_of_gt htm0, ne_of_gt hr]
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end

section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144Equation1410
open SuzukiFiniteContinuousLayers
open SuzukiLemma144KappaOne
lemma ceilDiv_mul_bounds {D p : ℕ} (hp : 0 < p) :
    D ≤ (D ⌈/⌉ p) * p ∧ (D ⌈/⌉ p) * p ≤ D + p - 1 := by
  rw [Nat.ceilDiv_eq_add_pred_div]
  constructor
  · have hmod := Nat.mod_lt (D + p - 1) hp
    have hdecomp := Nat.div_add_mod (D + p - 1) p
    have hcomm : p * ((D + p - 1) / p) = ((D + p - 1) / p) * p := Nat.mul_comm _ _
    omega
  · exact Nat.div_mul_le_self _ _
theorem ceilDiv_log_rpow_neg_le_div_log_rpow_neg
    {D p : ℕ} {Δ : ℝ} (hp : 2 ≤ p) (hDp : 2 * p ≤ D) (hΔ : 0 ≤ Δ) :
    (Real.log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ) ≤
      (Real.log ((D : ℝ) / (p : ℝ))) ^ (-Δ) := by
  have hp0 : 0 < p := by omega
  have hpR : (0 : ℝ) < (p : ℝ) := by positivity
  have hdiv2 : (2 : ℝ) ≤ (D : ℝ) / (p : ℝ) := by
    rw [le_div_iff₀ hpR]
    exact_mod_cast hDp
  have hdivpos : (0 : ℝ) < (D : ℝ) / (p : ℝ) := zero_lt_two.trans_le hdiv2
  have hceilLower : (D : ℝ) / (p : ℝ) ≤ ((D ⌈/⌉ p : ℕ) : ℝ) := by
    rw [div_le_iff₀ hpR]
    exact_mod_cast (ceilDiv_mul_bounds (D := D) (p := p) hp0).1
  have hceilpos : (0 : ℝ) < ((D ⌈/⌉ p : ℕ) : ℝ) := hdivpos.trans_le hceilLower
  have hlogdiv : 0 < Real.log ((D : ℝ) / (p : ℝ)) :=
    Real.log_pos (lt_of_lt_of_le (by norm_num) hdiv2)
  have hlogceil : Real.log ((D : ℝ) / (p : ℝ)) ≤
      Real.log ((D ⌈/⌉ p : ℕ) : ℝ) :=
    Real.strictMonoOn_log.monotoneOn hdivpos hceilpos hceilLower
  exact Real.rpow_le_rpow_of_nonpos hlogdiv hlogceil (neg_nonpos.mpr hΔ)
end SuzukiLemma144Equation1410
end MathlibNt.SieveTheory.SwitchingPrinciple
end

section
open scoped Classical BigOperators Interval
open Finset MeasureTheory Set
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem nat_lt_of_eq_ceil_iff {x : ℝ} {z p : ℕ} (hz : z = ⌈x⌉₊) :
    p < z ↔ (p : ℝ) < x := by
  rw [hz, Nat.lt_ceil]
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
theorem nat_lt_natCeil_iff_lt_real
    {x : ℝ} {z p : ℕ} (_hx : 0 < x) (hz : z = ⌈x⌉₊) :
    p < z ↔ (p : ℝ) < x := by
  rw [hz, Nat.lt_ceil]
theorem suzukiSuffixCarrier_natCeil_eq_power
    (S : BoundingSieve) (p : ℕ) {x : ℝ} {z : ℕ}
    (hx : 0 < x) (hz : z = ⌈x⌉₊) :
    S.prodPrimes.primeFactors.filter
        (fun q : ℕ => p ≤ q ∧ (q : ℝ) < (z : ℝ)) =
      S.prodPrimes.primeFactors.filter
        (fun q : ℕ => p ≤ q ∧ (q : ℝ) < x) := by
  ext q
  simp only [mem_filter]
  rw [Nat.cast_lt, nat_lt_natCeil_iff_lt_real hx hz]
theorem natCast_rpow_one_div_pos {D : ℕ} (hD : 0 < D) (s : ℝ) :
    0 < (D : ℝ) ^ (1 / s) := by
  exact Real.rpow_pos_of_pos (by exact_mod_cast hD) _
theorem rpow_one_div_mono_of_le
    {D s t : ℝ} (hD : 1 ≤ D) (hs : 0 < s) (hst : s ≤ t) :
    D ^ (1 / t) ≤ D ^ (1 / s) := by
  apply Real.rpow_le_rpow_of_exponent_le hD
  exact one_div_le_one_div_of_le hs hst
theorem natCeil_rpow_one_div_mono_of_le
    {D s t : ℝ} (hD : 1 ≤ D) (hs : 0 < s) (hst : s ≤ t) :
    ⌈D ^ (1 / t)⌉₊ ≤ ⌈D ^ (1 / s)⌉₊ :=
  Nat.ceil_mono (rpow_one_div_mono_of_le hD hs hst)
theorem natCeil_cuberoot_le_natCeil_power
    {D s : ℝ} (hD : 1 ≤ D) (hs : 0 < s) (hs3 : s ≤ 3) :
    ⌈D ^ (1 / 3 : ℝ)⌉₊ ≤ ⌈D ^ (1 / s)⌉₊ := by
  exact natCeil_rpow_one_div_mono_of_le hD hs hs3
theorem caseII_hyz_of_natCeil_powerCutoffs
    {D : ℕ} {s : ℝ} {y z : ℕ} (hD : 1 ≤ D)
    (hs : 0 < s) (hs3 : s ≤ 3)
    (hy : y = ⌈(D : ℝ) ^ (1 / 3 : ℝ)⌉₊)
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊) :
    y ≤ z := by
  rw [hy, hz]
  apply natCeil_cuberoot_le_natCeil_power
  · exact_mod_cast hD
  · exact hs
  · exact hs3
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
theorem cube_lt_of_lt_natCeil_rpow
    {D z p : ℕ} {s : ℝ} (hD : 0 < D) (hs : 3 ≤ s)
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊) (hpz : p < z) :
    p ^ 3 < D := by
  have hs0 : 0 < s := by linarith
  have hx0 : 0 < (D : ℝ) ^ (1 / s) := natCast_rpow_one_div_pos hD s
  have hpRoot : (p : ℝ) < (D : ℝ) ^ (1 / s) :=
    (nat_lt_natCeil_iff_lt_real hx0 hz).1 hpz
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hroot_le : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) ^ (1 / (3 : ℝ)) :=
    rpow_one_div_mono_of_le hD1 (by norm_num) hs
  have hpCubeRoot : (p : ℝ) < (D : ℝ) ^ (1 / (3 : ℝ)) :=
    hpRoot.trans_le hroot_le
  have hr := Real.lt_rpow_inv_iff_of_pos
    (x := (p : ℝ)) (y := (D : ℝ)) (z := (3 : ℝ))
    (by positivity) (by positivity) (by norm_num)
  norm_num [one_div] at hr
  have hcubeR : (p : ℝ) ^ (3 : ℕ) < (D : ℝ) := hr.mp hpCubeRoot
  exact_mod_cast hcubeR
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
theorem h2Sieve_nu_nonneg_of_mem_primeFactors (S : BoundingSieve) {p : ℕ}
    (hp : p ∈ S.prodPrimes.primeFactors) : 0 ≤ S.nu p := by
  exact (S.nu_pos_of_prime p (Nat.prime_of_mem_primeFactors hp)
    (Nat.mem_primeFactors.mp hp).2.1).le
end MathlibNt.SieveTheory
end

section
open scoped BigOperators
namespace MathlibNt.SieveTheory
theorem suzuki_lemma14_2_infinite_tail
    (x : ℝ) (M : ℕ) (hx : 0 ≤ x) :
    x ^ M / M.factorial ≤
        (∑' n : ℕ, if M ≤ n then x ^ n / n.factorial else 0) ∧
      (∑' n : ℕ, if M ≤ n then x ^ n / n.factorial else 0) ≤
        x ^ M / M.factorial * Real.exp x := by
  let term : ℕ → ℝ := fun n => x ^ n / n.factorial
  let s : Set ℕ := {n | M ≤ n}
  let e : ℕ ≃ s :=
    { toFun := fun k => ⟨M + k, Nat.le_add_right M k⟩
      invFun := fun n => n.1 - M
      left_inv := by
        intro k
        simp
      right_inv := by
        intro n
        apply Subtype.ext
        exact Nat.add_sub_of_le n.2 }
  have htail :
      (∑' n : ℕ, if M ≤ n then term n else 0) =
        ∑' k : ℕ, term (M + k) := by
    calc
      (∑' n : ℕ, if M ≤ n then term n else 0) =
          ∑' n : ℕ, s.indicator term n := by
            congr 1
            funext n
            classical
            by_cases h : M ≤ n <;> simp [s, h]
      _ = ∑' n : s, term n := (tsum_subtype s term).symm
      _ = ∑' k : ℕ, term (e k) :=
        (e.tsum_eq (fun n : s => term n.1)).symm
      _ = ∑' k : ℕ, term (M + k) := by
        congr 1
  have hterm : Summable term := Real.summable_pow_div_factorial x
  have hshift : Summable (fun k : ℕ => term (M + k)) :=
    hterm.comp_injective (fun _ _ h => Nat.add_left_cancel h)
  have hfactorial (k : ℕ) :
      (M.factorial : ℝ) * k.factorial ≤ (M + k).factorial := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos (M + k))
      (Nat.factorial_mul_factorial_dvd_factorial_add M k)
  have hpoint (k : ℕ) :
      term (M + k) ≤ (x ^ M / M.factorial) * (x ^ k / k.factorial) := by
    change x ^ (M + k) / (M + k).factorial ≤
      (x ^ M / M.factorial) * (x ^ k / k.factorial)
    rw [pow_add, div_mul_div_comm]
    apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < (M + k).factorial)
      (by positivity : (0 : ℝ) < M.factorial * k.factorial)).2
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left (hfactorial k)
        (mul_nonneg (pow_nonneg hx M) (pow_nonneg hx k))
  have hexp : HasSum (fun k : ℕ => x ^ k / k.factorial) (Real.exp x) := by
    simpa [Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp x)
  have hscaled :
      HasSum (fun k : ℕ => (x ^ M / M.factorial) * (x ^ k / k.factorial))
        (x ^ M / M.factorial * Real.exp x) :=
    hexp.mul_left (x ^ M / M.factorial)
  constructor
  · rw [show (∑' n : ℕ, if M ≤ n then x ^ n / n.factorial else 0) =
        ∑' k : ℕ, term (M + k) by simpa [term] using htail]
    simpa [term] using
      hshift.le_tsum 0 (fun k hk => by positivity)
  · rw [show (∑' n : ℕ, if M ≤ n then x ^ n / n.factorial else 0) =
        ∑' k : ℕ, term (M + k) by simpa [term] using htail]
    calc
      (∑' k : ℕ, term (M + k)) ≤
          ∑' k : ℕ, (x ^ M / M.factorial) * (x ^ k / k.factorial) :=
        hshift.tsum_le_tsum hpoint hscaled.summable
      _ = x ^ M / M.factorial * Real.exp x := hscaled.tsum_eq
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Finset Set
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
theorem h2Sieve_nat_pow_lt_of_lt_rpow_one_div
    {p D m : ℕ} {s : ℝ} (hD : 1 < D) (hs : 0 < s)
    (hp : (p : ℝ) < (D : ℝ) ^ (1 / s)) (hp1 : 1 ≤ p)
    (hm : (m : ℝ) ≤ s) :
    p ^ m < D := by
  have hbase : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  have hmono : (p : ℝ) ^ (m : ℝ) ≤ (p : ℝ) ^ s :=
    Real.rpow_le_rpow_of_exponent_le hbase hm
  have hstrict :
      (p : ℝ) ^ s < ((D : ℝ) ^ (1 / s)) ^ s :=
    Real.rpow_lt_rpow (by positivity) hp hs
  have hD0 : (0 : ℝ) ≤ D := by positivity
  rw [← Real.rpow_mul hD0] at hstrict
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hone : (1 / s) * s = (1 : ℝ) := by field_simp
  rw [hone, Real.rpow_one] at hstrict
  have hcast : ((p ^ m : ℕ) : ℝ) < (D : ℝ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    exact hmono.trans_lt hstrict
  exact_mod_cast hcast
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
namespace MathlibNt.SieveTheory
theorem exp_nat_mul_log_sub_nat_le_factorial
    (m : ℕ) (hm : 0 < m) :
    Real.exp ((m : ℝ) * Real.log (m : ℝ) - (m : ℝ)) ≤
      (m.factorial : ℝ) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
  have hlog2pi : 0 ≤ Real.log (2 * Real.pi) := by
    apply Real.log_nonneg
    have hpi := Real.two_le_pi
    linarith
  have hmain :
      (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) ≤
        Real.log (m.factorial : ℝ) := by
    calc
      (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) ≤
          (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) +
            Real.log (m : ℝ) / 2 + Real.log (2 * Real.pi) / 2 := by
        linarith
      _ ≤ Real.log (m.factorial : ℝ) :=
        Stirling.le_log_factorial_stirling (Nat.ne_of_gt hm)
  rw [← Real.exp_log (show (0 : ℝ) < (m.factorial : ℝ) by positivity)]
  exact Real.exp_le_exp.mpr hmain
theorem pow_div_factorial_mul_exp_le_logExponent
    {L T : ℝ} {M : ℕ} (hL : 0 < L) (hM : 0 < M)
    (hT : T ≤ L ^ M / (M.factorial : ℝ) * Real.exp L) :
    T ≤ Real.exp
      (L + (M : ℝ) * (1 + Real.log L - Real.log (M : ℝ))) := by
  have hfac := exp_nat_mul_log_sub_nat_le_factorial M hM
  have hpow0 : 0 ≤ L ^ M := pow_nonneg hL.le M
  have hquot :
      L ^ M / (M.factorial : ℝ) ≤
        L ^ M /
          Real.exp ((M : ℝ) * Real.log (M : ℝ) - (M : ℝ)) :=
    div_le_div_of_nonneg_left hpow0 (Real.exp_pos _) hfac
  have hmul := mul_le_mul_of_nonneg_right hquot (Real.exp_pos L).le
  calc
    T ≤ L ^ M / (M.factorial : ℝ) * Real.exp L := hT
    _ ≤ L ^ M /
          Real.exp ((M : ℝ) * Real.log (M : ℝ) - (M : ℝ)) *
        Real.exp L := hmul
    _ = Real.exp
          (L + (M : ℝ) * (1 + Real.log L - Real.log (M : ℝ))) := by
      have hpowexp : L ^ M = Real.exp ((M : ℝ) * Real.log L) := by
        calc
          L ^ M = Real.exp (Real.log L) ^ M := by rw [Real.exp_log hL]
          _ = Real.exp ((M : ℝ) * Real.log L) :=
            (Real.exp_nat_mul (Real.log L) M).symm
      rw [hpowexp, ← Real.exp_sub, ← Real.exp_add]
      congr 1
      ring
theorem floorTail_le_claim145_logExponent
    {s L T : ℝ} (hL : 0 < L)
    (hlarge : Real.exp 1 * L ≤ s - 2)
    (hT : T ≤
      L ^ (⌊s - 2⌋₊ + 1) /
          (((⌊s - 2⌋₊ + 1).factorial : ℕ) : ℝ) * Real.exp L) :
    T ≤ Real.exp
      (L + (s - 2) * (1 + Real.log L - Real.log (s - 2))) := by
  let M : ℕ := ⌊s - 2⌋₊ + 1
  have hM : 0 < M := by simp [M]
  have hbasePos : 0 < Real.exp 1 * L := mul_pos (Real.exp_pos _) hL
  have hx : 0 < s - 2 := hbasePos.trans_le hlarge
  have hfloorNonneg : 0 ≤ s - 2 := hx.le
  have hxM : s - 2 < (M : ℝ) := by
    simpa [M, Nat.cast_add, Nat.cast_one] using
      (Nat.lt_floor_add_one (s - 2))
  have hMreal : 0 < (M : ℝ) := by exact_mod_cast hM
  have hlogxM : Real.log (s - 2) ≤ Real.log (M : ℝ) := by
    exact (Real.strictMonoOn_log hx hMreal hxM).le
  have hprodPos : 0 < Real.exp 1 * L := hbasePos
  have hlogLarge :
      Real.log (Real.exp 1 * L) ≤ Real.log (s - 2) :=
    Real.strictMonoOn_log.monotoneOn hprodPos hx hlarge
  have hlogProd :
      Real.log (Real.exp 1 * L) = 1 + Real.log L := by
    rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hL), Real.log_exp]
  have hcoef : 1 + Real.log L - Real.log (s - 2) ≤ 0 := by
    rw [hlogProd] at hlogLarge
    linarith
  have hMlog :
      (M : ℝ) * (1 + Real.log L - Real.log (M : ℝ)) ≤
        (M : ℝ) * (1 + Real.log L - Real.log (s - 2)) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left hlogxM _) hMreal.le
  have hfloorError :
      (M : ℝ) * (1 + Real.log L - Real.log (s - 2)) ≤
        (s - 2) * (1 + Real.log L - Real.log (s - 2)) :=
    mul_le_mul_of_nonpos_right hxM.le hcoef
  have hexact :
      T ≤ Real.exp
        (L + (M : ℝ) * (1 + Real.log L - Real.log (M : ℝ))) := by
    apply pow_div_factorial_mul_exp_le_logExponent hL hM
    simpa [M] using hT
  exact hexact.trans (Real.exp_le_exp.mpr
    (add_le_add le_rfl (hMlog.trans hfloorError)))
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Finset MeasureTheory Set
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem caseII_log_ratio_of_power_identities
    {D y z s : ℝ} (hD : Real.exp 1 ≤ D) (hs : 0 < s)
    (hy : y = D ^ (1 / 3 : ℝ)) (hz : z = D ^ (1 / s)) :
    Real.log z / Real.log y = 3 / s := by
  have hDpos : 0 < D := (Real.exp_pos 1).trans_le hD
  have hDgt1 : 1 < D := by
    have hexp : Real.exp 0 < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
    simpa using hexp.trans_le hD
  have hlogD : 0 < Real.log D := Real.log_pos hDgt1
  have hlogy : Real.log y = (1 / 3 : ℝ) * Real.log D := by
    rw [hy, Real.log_rpow hDpos]
  have hlogz : Real.log z = (1 / s) * Real.log D := by
    rw [hz, Real.log_rpow hDpos]
  rw [hlogz, hlogy]
  field_simp
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
lemma tendsto_source_weight (gap : ℝ) :
    Tendsto (fun σ : ℝ => (1 - 1 / σ) ^ gap) atTop (𝓝 1) := by
  have hinv : Tendsto (fun σ : ℝ => 1 / σ) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero
  have hbase : Tendsto (fun σ : ℝ => 1 - 1 / σ) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hinv
  simpa using hbase.rpow_const (Or.inl one_ne_zero)
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end

section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
lemma h2Sieve_log_e_mul_ge_one {M : ℝ} (hM : 4 ≤ M) :
    1 ≤ Real.log (Real.exp 1 * M) := by
  have hM1 : 1 ≤ M := by linarith
  have hMne : M ≠ 0 := by linarith
  rw [Real.log_mul (Real.exp_ne_zero 1) hMne, Real.log_exp]
  linarith [Real.log_nonneg hM1]
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end

section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
theorem h2Sieve_movingWindow_hasDerivAt
    {f : ℝ → ℝ} (hf : Continuous f) (s : ℝ) :
    HasDerivAt (fun u => ∫ t in u - 1..u, f t) (f s - f (s - 1)) s := by
  have hi₁ : IntervalIntegrable f volume (s - 1) s := hf.intervalIntegrable _ _
  have hi₂ : IntervalIntegrable f volume s s := hf.intervalIntegrable _ _
  have hl0 := intervalIntegral.integral_hasDerivAt_left hi₁
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hl := hl0.comp s ((hasDerivAt_id s).sub_const 1)
  have hr := intervalIntegral.integral_hasDerivAt_right hi₂
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hsum := hl.add hr
  have heq : (fun u => (∫ t in u - 1..s, f t) + ∫ t in s..u, f t) =
      (fun u => ∫ t in u - 1..u, f t) := by
    funext u
    exact intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  have hev :
      (((fun u => ∫ t in u..s, f t) ∘ fun x => id x - 1) +
          fun u => ∫ t in s..u, f t) =ᶠ[𝓝 s]
        (fun u => ∫ t in u - 1..u, f t) := by
    filter_upwards [] with u
    simp only [Pi.add_apply, Function.comp_apply, id_eq]
    exact congrFun heq u
  have hsum' := hsum.congr_of_eventuallyEq hev.symm
  apply hsum'.congr_deriv
  ring
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end

section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem claim145_natCeil_rpow_le
    {D : ℕ} {s : ℝ} (hD : 2 ≤ D) (hs : 2 ≤ s) :
    ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤ D := by
  have hDR : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have hs0 : 0 < s := by linarith
  have hexp : 1 / s ≤ (1 : ℝ) := by
    have : 1 ≤ s := by linarith
    simpa using (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) this)
  have hrpow : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hDR hexp
  have hrpowD : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) := by
    simpa using hrpow
  exact Nat.ceil_le.mpr hrpowD
theorem claim145_caseB_scalar_exponent_comparison
    {x q L s b C Q : ℝ}
    (hx : 0 < x) (_hq : 0 < q) (hL : 1 ≤ L) (hs : 4 ≤ s)
    (hQ : 0 < Q) (hqlog : q = Real.log x)
    (habsorb : L + 2 * Real.log s + 3 * q + |Real.log Q| ≤ s)
    (hgap : Real.log L + Real.log (Real.log (3 * s)) + C + 2 + Real.log 2 ≤
      Real.log b) :
    Real.exp
        (L + (s - 2) * (1 + Real.log L - Real.log (s - 2))) ≤
      Q / x ^ 3 *
        Real.exp (s * Real.log b - s * Real.log s -
          s * Real.log (Real.log (3 * s)) - C * s) := by
  have hs0 : 0 < s := by linarith
  have hsHalf : s / 2 ≤ s - 2 := by linarith
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hlogHalf : Real.log s - Real.log 2 ≤ Real.log (s - 2) := by
    rw [← Real.log_div (ne_of_gt hs0) (by norm_num : (2 : ℝ) ≠ 0)]
    exact Real.log_le_log (by positivity) hsHalf
  have hleft :
      L + (s - 2) * (1 + Real.log L - Real.log (s - 2)) ≤
        L + s * (1 + Real.log L - Real.log s + Real.log 2) +
          2 * Real.log s := by
    have hmul := mul_le_mul_of_nonneg_left
      (sub_le_sub_left hlogHalf (1 + Real.log L))
      (sub_nonneg.mpr (by linarith : 2 ≤ s))
    nlinarith
  have hmain :
      L + s * (1 + Real.log L - Real.log s + Real.log 2) +
          2 * Real.log s + 3 * q - Real.log Q ≤
        s * Real.log b - s * Real.log s -
          s * Real.log (Real.log (3 * s)) - C * s := by
    have hgap' := mul_le_mul_of_nonneg_left hgap (show 0 ≤ s by linarith)
    have hlogQ : -Real.log Q ≤ |Real.log Q| := neg_le_abs _
    nlinarith
  have hexp :
      Real.exp
          (L + (s - 2) * (1 + Real.log L - Real.log (s - 2))) ≤
        Real.exp
          (s * Real.log b - s * Real.log s -
            s * Real.log (Real.log (3 * s)) - C * s - 3 * q + Real.log Q) := by
    apply Real.exp_le_exp.mpr
    linarith
  calc
    _ ≤ Real.exp (s * Real.log b - s * Real.log s -
          s * Real.log (Real.log (3 * s)) - C * s - 3 * q + Real.log Q) := hexp
    _ = Q / x ^ 3 *
        Real.exp (s * Real.log b - s * Real.log s -
          s * Real.log (Real.log (3 * s)) - C * s) := by
      rw [Real.exp_add, Real.exp_log hQ]
      rw [show s * Real.log b - s * Real.log s -
          s * Real.log (Real.log (3 * s)) - C * s - 3 * q =
          -3 * q + (s * Real.log b - s * Real.log s -
            s * Real.log (Real.log (3 * s)) - C * s) by ring]
      rw [Real.exp_add, hqlog]
      rw [show -3 * Real.log x = -Real.log x + (-Real.log x + -Real.log x) by ring,
        Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hx]
      field_simp
end MathlibNt.SieveTheory
end

section
open Set Filter Topology
namespace Section10CanonicalXi
lemma h2Sieve_one_lt_of_exp_two_le {s : ℝ} (hs : Real.exp 2 ≤ s) : 1 < s :=
  (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)).trans_le hs
lemma two_le_log {s : ℝ} (hs : Real.exp 2 ≤ s) : 2 ≤ Real.log s := by
  have hspos : 0 < s := lt_of_lt_of_le (Real.exp_pos 2) hs
  rw [← Real.exp_log hspos] at hs
  exact Real.exp_le_exp.mp hs
end Section10CanonicalXi
end

section
open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval
namespace Section10Lemma1022
open Section10CanonicalXi
lemma least_downward_crossing
    {g : ℝ → ℝ} {S L : ℝ}
    (hcont : ContinuousOn g (Ici (S - 1)))
    (hinit : ∀ t ∈ Icc (S - 1) S, L ≤ g t)
    (hboost : ∀ s, S ≤ s →
      (∀ t ∈ Icc (s - 1) s, L ≤ g t) → L < g s) :
    ∀ s, S ≤ s → L < g s := by
  intro x hx
  by_contra hnot
  have hxL : g x ≤ L := le_of_not_gt hnot
  have hGS : L < g S := hboost S le_rfl hinit
  have hcont_Icc (y : ℝ) : ContinuousOn g (Icc S y) :=
    hcont.mono (fun u hu => (sub_le_self S zero_le_one).trans hu.1)
  have hcross : ∃ z ∈ Icc S x, g z = L := by
    have himage := intermediate_value_Icc' hx (hcont_Icc x)
    have hLI : L ∈ Icc (g x) (g S) := ⟨hxL, hGS.le⟩
    rcases himage hLI with ⟨z, hz, hzeq⟩
    exact ⟨z, hz, hzeq⟩
  let B : Set ℝ := Icc S x ∩ g ⁻¹' {L}
  have hBne : B.Nonempty := by
    rcases hcross with ⟨z, hz, hzeq⟩
    exact ⟨z, hz, hzeq⟩
  have hBclosed : IsClosed B :=
    (hcont_Icc x).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hBcompact : IsCompact B :=
    isCompact_Icc.of_isClosed_subset hBclosed inter_subset_left
  obtain ⟨z, hzleast⟩ := hBcompact.exists_isLeast hBne
  have hzB := hzleast.1
  have hzS : S ≤ z := hzB.1.1
  have hzg : g z = L := hzB.2
  have hwindow : ∀ t ∈ Icc (z - 1) z, L ≤ g t := by
    intro t ht
    by_cases htS : t < S
    · exact hinit t ⟨by linarith [ht.1, hzS], le_of_lt htS⟩
    · have htS' : S ≤ t := le_of_not_gt htS
      by_cases htz : t = z
      · subst t
        exact hzg.ge
      · have htz' : t < z := lt_of_le_of_ne ht.2 htz
        by_contra htbad
        have htbad' : g t < L := lt_of_not_ge htbad
        have himage := intermediate_value_Icc' htS' (hcont_Icc t)
        have hLI : L ∈ Icc (g t) (g S) := ⟨htbad'.le, hGS.le⟩
        rcases himage hLI with ⟨y, hy, hyeq⟩
        have hyB : y ∈ B :=
          ⟨⟨hy.1, hy.2.trans (ht.2.trans hzB.1.2)⟩, hyeq⟩
        have hzy := hzleast.2 hyB
        linarith [hy.2]
  exact (not_lt_of_ge hzg.le) (hboost z hzS hwindow)
end Section10Lemma1022
end

section
open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval
namespace Section10Lemma1022
open Section10CanonicalXi
lemma log_sub_log_ge_endpoint_slope {t s : ℝ}
    (ht : 0 < t + Real.exp 1) (hts : t ≤ s) :
    (s - t) / (s + Real.exp 1) ≤
      Real.log (s + Real.exp 1) - Real.log (t + Real.exp 1) := by
  have hs : 0 < s + Real.exp 1 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos ht hs)
  rw [Real.log_div (ne_of_gt ht) (ne_of_gt hs)] at h
  have hratio :
      (t + Real.exp 1) / (s + Real.exp 1) - 1 =
        -((s - t) / (s + Real.exp 1)) := by
    field_simp [ne_of_gt hs]
    ring
  rw [hratio] at h
  linarith
lemma integral_exp_endpoint (A s : ℝ) (hA : A ≠ 0) :
    (∫ t in s - 1..s, Real.exp (A * (s - t))) =
      (Real.exp A - 1) / A := by
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ => Real.exp (A * u)) s]
  have hderiv : ∀ u ∈ uIcc (s - s) (s - (s - 1)),
      HasDerivAt (fun v : ℝ => Real.exp (A * v) / A)
        (Real.exp (A * u)) u := by
    intro u _
    apply (((hasDerivAt_const u A).mul (hasDerivAt_id u)).exp.div_const A).congr_deriv
    simp only [Pi.mul_apply, id_eq, zero_mul, zero_add]
    field_simp [hA]
  have hint : IntervalIntegrable (fun u : ℝ => Real.exp (A * u)) volume
      (s - s) (s - (s - 1)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num
  field_simp [hA]
end Section10Lemma1022
end

section
open Set MeasureTheory intervalIntegral
open scoped Interval
namespace Section10Lemma1017Comparison
theorem compact_eta_extraction
    {P Q : ℝ → ℝ} (hP : Continuous P) (hQ : Continuous Q)
    {a b : ℝ} (hab : a ≤ b) (hQpos : ∀ s ∈ Icc a b, 0 < Q s)
    (hpoint : ∀ s ∈ Icc a b, |P s| < Q s) :
    ∃ η : ℝ, 0 ≤ η ∧ η < 1 ∧
      ∀ s ∈ Icc a b, |P s| ≤ η * Q s := by
  let r : ℝ → ℝ := fun s => |P s| / Q s
  have hrcont : ContinuousOn r (Icc a b) := by
    apply ContinuousOn.div hP.abs.continuousOn hQ.continuousOn
    intro s hs
    exact ne_of_gt (hQpos s hs)
  have hne : (Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
  obtain ⟨x, hx, hxmax⟩ := isCompact_Icc.exists_isMaxOn hne hrcont
  refine ⟨r x, ?_, ?_, ?_⟩
  · exact div_nonneg (abs_nonneg _) (hQpos x hx).le
  · exact (div_lt_one (hQpos x hx)).mpr (hpoint x hx)
  · intro s hs
    have hrs : r s ≤ r x := hxmax hs
    exact (div_le_iff₀ (hQpos s hs)).mp hrs
end Section10Lemma1017Comparison
end

section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
namespace BridgeAssembly
open Section10Lemma1017Comparison
lemma movingWindow_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun s => ∫ t in s - 1..s, f t) := by
  let A : ℝ → ℝ := fun s => ∫ t in 0..s, f t
  have hA : Continuous A :=
    intervalIntegral.continuous_primitive (μ := volume)
      (fun a b => hf.intervalIntegrable a b) 0
  have heq : (fun s => ∫ t in s - 1..s, f t) =
      fun s => A s - A (s - 1) := by
    funext s
    have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.intervalIntegrable 0 (s - 1)) (hf.intervalIntegrable (s - 1) s)
    dsimp [A]
    linarith
  rw [heq]
  exact hA.sub (hA.comp (continuous_id.sub continuous_const))
lemma continuous_zero_at_three {F : ℝ → ℝ} (hF : Continuous F)
    (hz : ∀ s, 3 < s → F s = 0) : F 3 = 0 := by
  have hlimF : Tendsto F (𝓝[Ioi (3 : ℝ)] 3) (𝓝 (F 3)) :=
    hF.continuousAt.mono_left inf_le_left
  have hlim0 : Tendsto F (𝓝[Ioi (3 : ℝ)] 3) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hz s hs).symm
  exact tendsto_nhds_unique hlimF hlim0
end BridgeAssembly
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end

section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open BridgeAssembly
namespace CutoffCorrectedRatio
lemma h2Sieve_log_e_mul_pos {s : ℝ} (hs : 3 ≤ s) :
    0 < Real.log (Real.exp 1 * s) := by
  have hs1 : 1 ≤ s := by linarith
  have hsne : s ≠ 0 := by linarith
  rw [Real.log_mul (Real.exp_ne_zero 1) hsne, Real.log_exp]
  linarith [Real.log_nonneg hs1]
end CutoffCorrectedRatio
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end

section
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
theorem cubeRoot_le_of_nat_cubic_upper {D y : ℕ} (hyUpper : D ≤ y ^ 3) :
    (D : ℝ) ^ (1 / 3 : ℝ) ≤ (y : ℝ) := by
  have hcast : (D : ℝ) ≤ (y : ℝ) ^ (3 : ℕ) := by exact_mod_cast hyUpper
  have hnonneg : 0 ≤ (D : ℝ) := Nat.cast_nonneg D
  have hy0 : 0 ≤ (y : ℝ) := Nat.cast_nonneg y
  have := Real.rpow_le_rpow hnonneg hcast (by norm_num : (0 : ℝ) ≤ 1 / 3)
  calc
    (D : ℝ) ^ (1 / 3 : ℝ) ≤ ((y : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := this
    _ = (y : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy0]
      norm_num
theorem nat_pred_lt_cubeRoot_of_cubic_lower {D y : ℕ} (hyLower : (y - 1) ^ 3 < D) :
    ((y - 1 : ℕ) : ℝ) < (D : ℝ) ^ (1 / 3 : ℝ) := by
  have hcast : (((y - 1 : ℕ) : ℝ) ^ (3 : ℕ)) < (D : ℝ) := by exact_mod_cast hyLower
  have hbase0 : 0 ≤ (((y - 1 : ℕ) : ℝ)) := Nat.cast_nonneg _
  have hD0 : 0 ≤ (D : ℝ) := Nat.cast_nonneg D
  have hcub0 : 0 ≤ (((y - 1 : ℕ) : ℝ) ^ (3 : ℕ)) := by positivity
  have h := Real.rpow_lt_rpow hcub0 hcast (by norm_num : (0 : ℝ) < 1 / 3)
  calc
    ((y - 1 : ℕ) : ℝ) = ((((y - 1 : ℕ) : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase0]
      norm_num
    _ < (D : ℝ) ^ (1 / 3 : ℝ) := h
theorem two_le_nat_cutoff_of_cubic_upper {D y : ℕ}
    (hD8 : 8 ≤ D) (hyUpper : D ≤ y ^ 3) : 2 ≤ y := by
  by_contra h
  have hy : y ≤ 1 := by omega
  interval_cases y <;> norm_num at hyUpper <;> omega
theorem nat_cutoff_le_half_of_cubic_lower {D y : ℕ}
    (hD8 : 8 ≤ D) (hyLower : (y - 1) ^ 3 < D)
    (hyUpper : D ≤ y ^ 3) :
    (y : ℝ) ≤ (D : ℝ) / 2 := by
  have hy2 : 2 ≤ y := two_le_nat_cutoff_of_cubic_upper hD8 hyUpper
  by_cases hy : y = 2
  · subst y
    have hD8R : (8 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD8
    norm_num
    linarith
  have hy3 : 3 ≤ y := by omega
  have hcubic : (y - 1) ^ 3 + 1 ≤ D := by omega
  have halg : 2 * y ≤ (y - 1) ^ 3 + 1 := by
    let t : ℝ := ((y - 1 : ℕ) : ℝ)
    have ht2 : 2 ≤ t := by
      dsimp [t]
      exact_mod_cast (show 2 ≤ y - 1 by omega)
    have hpoly : 2 * (t + 1) ≤ t ^ 3 + 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ht2) (sq_nonneg (t + 1))]
    have hyt : (y : ℝ) = t + 1 := by
      dsimp [t]
      rw [Nat.cast_sub (by omega : 1 ≤ y)]
      norm_num
    have halgR : 2 * (y : ℝ) ≤ ((y - 1 : ℕ) : ℝ) ^ 3 + 1 := by
      calc
        2 * (y : ℝ) = 2 * (t + 1) := by rw [hyt]
        _ ≤ t ^ 3 + 1 := hpoly
        _ = ((y - 1 : ℕ) : ℝ) ^ 3 + 1 := by rfl
    exact_mod_cast halgR
  have h2y : 2 * y ≤ D := halg.trans hcubic
  have h2yR : (2 : ℝ) * (y : ℝ) ≤ (D : ℝ) := by exact_mod_cast h2y
  linarith
theorem nat_cubic_cutoff_real_geometry {D y : ℕ}
    (hD8 : 8 ≤ D) (hyLower : (y - 1) ^ 3 < D) (hyUpper : D ≤ y ^ 3) :
    ((y - 1 : ℕ) : ℝ) < (D : ℝ) ^ (1 / 3 : ℝ) ∧
    (D : ℝ) ^ (1 / 3 : ℝ) ≤ (y : ℝ) ∧
    2 ≤ (y : ℝ) ∧ (y : ℝ) ≤ (D : ℝ) / 2 := by
  refine ⟨nat_pred_lt_cubeRoot_of_cubic_lower hyLower,
    cubeRoot_le_of_nat_cubic_upper hyUpper, ?_,
    nat_cutoff_le_half_of_cubic_lower hD8 hyLower hyUpper⟩
  exact_mod_cast two_le_nat_cutoff_of_cubic_upper hD8 hyUpper
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end

section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
lemma moving_below_cutoff_z_le_one
    {D d t : ℝ} (hlog : 0 < Real.log D) (hd : 0 < d) (ht : 0 < t)
    (hcut : t ≤ (Real.log D) ^ (1 / d)) :
    t ^ d / Real.log D ≤ 1 := by
  have hp := Real.rpow_le_rpow ht.le hcut hd.le
  have hc : ((Real.log D) ^ (1 / d)) ^ d = Real.log D := by
    simpa only [one_div] using Real.rpow_inv_rpow hlog.le hd.ne'
  rw [hc] at hp
  exact (div_le_one hlog).2 hp
lemma moving_above_cutoff_one_lt_z
    {D d t : ℝ} (hlog : 0 < Real.log D) (hd : 0 < d)
    (hcut : (Real.log D) ^ (1 / d) < t) :
    1 < t ^ d / Real.log D := by
  have hp := Real.rpow_lt_rpow (Real.rpow_nonneg hlog.le _) hcut hd
  have hc : ((Real.log D) ^ (1 / d)) ^ d = Real.log D := by
    simpa only [one_div] using Real.rpow_inv_rpow hlog.le hd.ne'
  rw [hc] at hp
  exact (one_lt_div hlog).2 hp
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end

section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne.SourceClaim146AssemblyNext
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
lemma h2Sieve_below_cutoff_z_le_one
    {D d t : ℝ} (hlog : 0 < Real.log D) (hd : 0 < d) (ht : 0 < t)
    (hcut : t ≤ (Real.log D) ^ (1 / d)) :
    t ^ d / Real.log D ≤ 1 := by
  exact moving_below_cutoff_z_le_one hlog hd ht hcut
lemma h2Sieve_above_cutoff_one_lt_z
    {D d t : ℝ} (hlog : 0 < Real.log D) (hd : 0 < d)
    (hcut : (Real.log D) ^ (1 / d) < t) :
    1 < t ^ d / Real.log D := by
  exact moving_above_cutoff_one_lt_z hlog hd hcut
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end

section
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
lemma fixedGap_rpow_margin
    {gap M : ℝ} (hgap0 : 0 < gap) (hgap1 : gap < 1) (hM : 4 ≤ M) :
    (1 - 1 / (M + 2)) ^ (gap / 2) < 1 - gap / (4 * M) := by
  let base : ℝ := 1 - 1 / (M + 2)
  let exponent : ℝ := gap / 2
  have hMpos : 0 < M := by linarith
  have hMp2 : 0 < M + 2 := by linarith
  have hbase0 : 0 < base := by
    dsimp [base]
    exact sub_pos.mpr ((div_lt_one hMp2).mpr (by linarith))
  have hexponent0 : 0 ≤ exponent := by dsimp [exponent]; positivity
  have hexponent1 : exponent ≤ 1 := by dsimp [exponent]; linarith
  have hamgm := Real.geom_mean_le_arith_mean2_weighted
    hexponent0 (sub_nonneg.mpr hexponent1) hbase0.le (by norm_num : (0 : ℝ) ≤ 1)
    (show exponent + (1 - exponent) = 1 by ring)
  have hlinear : base ^ exponent ≤ 1 - gap / (2 * (M + 2)) := by
    simp only [Real.one_rpow, mul_one] at hamgm
    dsimp [base, exponent] at hamgm ⊢
    convert hamgm using 1; field_simp [ne_of_gt hMp2]; ring
  have hstrict : 1 - gap / (2 * (M + 2)) < 1 - gap / (4 * M) := by
    rw [sub_lt_sub_iff_left]
    rw [div_lt_div_iff₀ (mul_pos (by norm_num) hMpos) (mul_pos (by norm_num) hMp2)]
    nlinarith
  simpa [base, exponent] using hlinear.trans_lt hstrict
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end

section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
lemma h2Sieve_fixed_gap_rpow_margin
    {gap M : ℝ} (hgap0 : 0 < gap) (hgap1 : gap < 1) (hM : 4 ≤ M) :
    (1 - 1 / (M + 2)) ^ (gap / 2) < 1 - gap / (4 * M) := by
  exact fixedGap_rpow_margin hgap0 hgap1 hM
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end

section
open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval
namespace Section10Equation1056UniformStationary
open Section10Lemma1028
open Section10Lemma1028FirstCrossing
open Section10Equation1053
open Section10Equation1053NonCircular
open Section10Equation1053MinusFirstCrossing
open Section10Equation1053KernelExpansion
open Section10Equation1056ScalarAbsorption
open Section10MinusFirstCrossingProducer
open Section10CanonicalXi
lemma exp_parameter_dominates (c : ℝ) (hc : 1152 ≤ c) :
    20 * c + 40 < Real.exp c := by
  have hc0 : 0 < c / 2 := by linarith
  have he := Real.add_one_lt_exp (ne_of_gt hc0)
  have hb0 : 0 < 1 + c / 2 := by linarith
  have hexp0 : 0 < Real.exp (c / 2) := Real.exp_pos _
  calc
    20 * c + 40 < (1 + c / 2) ^ 2 := by nlinarith
    _ < (Real.exp (c / 2)) ^ 2 := by nlinarith
    _ = Real.exp c := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
end Section10Equation1056UniformStationary
end

section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open BridgeAssembly CutoffCorrectedRatio SourceClaim146AssemblyNext
lemma h2Sieve_shifted_log_le_two_max
    {D d t : ℝ} (hlog : 0 < Real.log D) (hd : 0 < d)
    (ht : 0 < t) (hdt : d ≤ t) :
    Real.log (1 + (t + 1) ^ d / Real.log D) ≤
      2 * max 1 (Real.log (1 + t ^ d / Real.log D)) := by
  let z : ℝ := t ^ d / Real.log D
  let r : ℝ := (t + 1) / t
  have hz0 : 0 ≤ z := div_nonneg (Real.rpow_nonneg ht.le _) hlog.le
  have hrpos : 0 < r := div_pos (by linarith) ht
  have hrone : 1 ≤ r := by
    dsimp [r]
    apply (le_div_iff₀ ht).2
    linarith
  have hrform : r = 1 + 1 / t := by
    dsimp [r]
    field_simp [ne_of_gt ht]
  have hlogr : Real.log r ≤ 1 / t := by
    rw [hrform]
    have hp : 0 < 1 + 1 / t := by positivity
    linarith [Real.log_le_sub_one_of_pos hp]
  have hdtdiv : d / t ≤ 1 := (div_le_one ht).2 hdt
  have hdlog : d * Real.log r ≤ 1 := by
    have hd0 : 0 ≤ d := hd.le
    calc
      d * Real.log r ≤ d * (1 / t) := mul_le_mul_of_nonneg_left hlogr hd0
      _ = d / t := by ring
      _ ≤ 1 := hdtdiv
  have hrpow : r ^ d ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hrpos]
    exact Real.exp_le_exp.mpr (by simpa [mul_comm] using hdlog)
  have hpoweq : (t + 1) ^ d = t ^ d * r ^ d := by
    have htr : t * r = t + 1 := by
      dsimp [r]
      field_simp [ne_of_gt ht]
    rw [← Real.mul_rpow ht.le hrpos.le, htr]
  have hu : (t + 1) ^ d / Real.log D ≤ Real.exp 1 * z := by
    rw [hpoweq]
    dsimp [z]
    have htd0 : 0 ≤ t ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg ht.le _) hlog.le
    calc
      (t ^ d * r ^ d) / Real.log D = (t ^ d / Real.log D) * r ^ d := by ring
      _ ≤ (t ^ d / Real.log D) * Real.exp 1 :=
        mul_le_mul_of_nonneg_left hrpow htd0
      _ = Real.exp 1 * (t ^ d / Real.log D) := by ring
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hbase :
      1 + (t + 1) ^ d / Real.log D ≤ Real.exp 1 * (1 + z) := by
    calc
      1 + (t + 1) ^ d / Real.log D ≤ 1 + Real.exp 1 * z := by linarith
      _ ≤ Real.exp 1 + Real.exp 1 * z := by linarith
      _ = Real.exp 1 * (1 + z) := by ring
  have hleftpos : 0 < 1 + (t + 1) ^ d / Real.log D := by
    have : 0 ≤ (t + 1) ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ t + 1) _) hlog.le
    linarith
  have hlogcmp : Real.log (1 + (t + 1) ^ d / Real.log D) ≤
      1 + Real.log (1 + z) := by
    have hm := Real.strictMonoOn_log.monotoneOn hleftpos
      (mul_pos (Real.exp_pos 1) (by linarith : 0 < 1 + z)) hbase
    rw [Real.log_mul (Real.exp_ne_zero 1) (by linarith : 1 + z ≠ 0), Real.log_exp] at hm
    exact hm
  have hmax1 : 1 ≤ max 1 (Real.log (1 + z)) := le_max_left _ _
  have hmaxlog : Real.log (1 + z) ≤ max 1 (Real.log (1 + z)) := le_max_right _ _
  calc
    Real.log (1 + (t + 1) ^ d / Real.log D) ≤ 1 + Real.log (1 + z) := hlogcmp
    _ ≤ 2 * max 1 (Real.log (1 + z)) := by linarith
    _ = 2 * max 1 (Real.log (1 + t ^ d / Real.log D)) := by rfl
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end

section
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
theorem rpow_contraction_gap
    {Δ σ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hσ : 1 < σ) :
    (1 - Δ) / σ ≤ 1 - (1 - 1 / σ) ^ (1 - Δ) := by
  have hσ0 : 0 < σ := zero_lt_one.trans hσ
  have hbase0 : 0 ≤ 1 - 1 / σ := by
    rw [sub_nonneg, div_le_one hσ0]
    exact hσ.le
  have hamgm := Real.geom_mean_le_arith_mean2_weighted
    (show 0 ≤ 1 - Δ by linarith) hΔ0.le hbase0 (show 0 ≤ (1 : ℝ) by norm_num)
    (show (1 - Δ) + Δ = 1 by ring)
  rw [Real.one_rpow, mul_one] at hamgm
  calc
    (1 - Δ) / σ = 1 - ((1 - Δ) * (1 - 1 / σ) + Δ * 1) := by
      field_simp [ne_of_gt hσ0]
      ring
    _ ≤ 1 - (1 - 1 / σ) ^ (1 - Δ) := sub_le_sub_left hamgm 1
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end

section
open scoped Classical BigOperators Interval
open Finset MeasureTheory Set
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem natCeil_cuberoot_cubeBracket (D : ℕ) (hD : 0 < D) :
    let y := ⌈(D : ℝ) ^ (1 / (3 : ℝ))⌉₊
    (y - 1) ^ 3 < D ∧ D ≤ y ^ 3 := by
  let r : ℝ := (D : ℝ) ^ (1 / (3 : ℝ))
  let y : ℕ := ⌈r⌉₊
  have hDR : 0 < (D : ℝ) := by exact_mod_cast hD
  have hr : 0 < r := Real.rpow_pos_of_pos hDR _
  have hypos : 0 < y := by
    dsimp [y]
    exact Nat.ceil_pos.mpr hr
  have hpred : (((y - 1 : ℕ) : ℝ)) < r := by
    have hceil : (y : ℝ) < r + 1 := by
      simpa [y] using Nat.ceil_lt_add_one hr.le
    rw [Nat.cast_sub (by omega : 1 ≤ y)]
    norm_num
    linarith
  have hrootle : r ≤ (y : ℝ) := by
    dsimp [y]
    exact Nat.le_ceil r
  have hlowerR : (((y - 1 : ℕ) : ℝ) ^ (3 : ℕ)) < (D : ℝ) := by
    have hiff := Real.lt_rpow_inv_iff_of_pos
      (x := ((y - 1 : ℕ) : ℝ)) (y := (D : ℝ)) (z := (3 : ℝ))
      (by positivity) hDR.le (by norm_num)
    norm_num [one_div, r] at hiff hpred ⊢
    exact hiff.mp hpred
  have hupperR : (D : ℝ) ≤ (y : ℝ) ^ (3 : ℕ) := by
    have hiff := Real.rpow_inv_le_iff_of_pos
      (x := (D : ℝ)) (y := (y : ℝ)) (z := (3 : ℝ))
      hDR.le (by positivity) (by norm_num)
    norm_num [one_div, r] at hiff hrootle ⊢
    exact hiff.mp hrootle
  exact ⟨by exact_mod_cast hlowerR, by exact_mod_cast hupperR⟩
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Set
namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144KappaOne
theorem carrier_logRatio_range {D p : ℕ} (hp : 2 ≤ p) (hDp : 2 * p ≤ D) :
    1 < Real.log (D : ℝ) / Real.log (p : ℝ) ∧
      Real.log (D : ℝ) / Real.log (p : ℝ) ≤
        Real.log (D : ℝ) / Real.log 2 := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hp0 : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  have hDp' : (p : ℝ) < (D : ℝ) := by
    exact_mod_cast (show p < D by omega)
  have hD1 : 1 < (D : ℝ) := hp1.trans hDp'
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hlogD : 0 < Real.log (D : ℝ) := Real.log_pos hD1
  have hlogpD : Real.log (p : ℝ) < Real.log (D : ℝ) :=
    Real.strictMonoOn_log (show (p : ℝ) ∈ Ioi 0 from hp0)
      (show (D : ℝ) ∈ Ioi 0 from zero_lt_one.trans hD1) hDp'
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2p : Real.log 2 ≤ Real.log (p : ℝ) :=
    Real.strictMonoOn_log.monotoneOn (show (2 : ℝ) ∈ Ioi 0 by norm_num)
      (show (p : ℝ) ∈ Ioi 0 from hp0)
      (by exact_mod_cast hp)
  constructor
  · exact (one_lt_div hlogp).2 hlogpD
  · exact div_le_div_of_nonneg_left hlogD.le hlog2 hlog2p
end SuzukiLemma144KappaOne
end MathlibNt.SieveTheory.SwitchingPrinciple
end

section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem caseI_rpow_contraction_gap
    {Δ σ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hσ : 1 < σ) :
    (1 - Δ) / σ ≤ 1 - (1 - 1 / σ) ^ (1 - Δ) := by
  exact MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne.rpow_contraction_gap
    hΔ0 hΔ1 hσ
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Finset MeasureTheory Set Filter Topology
open Asymptotics
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem claim145_caseA_highS_log_relation_eventually :
    ∀ᶠ K : ℝ in atTop, 1 < K ∧ ∀ s : ℝ,
      Real.sqrt K / Real.log K ≤ s → Real.log K ≤ 4 * Real.log s := by
  have hlo := Real.isLittleO_log_id_atTop.bound
    (show (0 : ℝ) < 1 / 4 by norm_num)
  have hcomp : ∀ᶠ K : ℝ in atTop,
      |Real.log (Real.log K)| ≤ (1 / 4 : ℝ) * |Real.log K| :=
    Real.tendsto_log_atTop.eventually hlo
  filter_upwards [eventually_gt_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1, hcomp] with K hK hlogK1 hll
  refine ⟨hK, ?_⟩
  intro s hs
  have hlogK : 0 < Real.log K := Real.log_pos hK
  have hsqrt : 0 < Real.sqrt K := Real.sqrt_pos.2 (by linarith)
  have hs0 : 0 < s := (div_pos hsqrt hlogK).trans_le hs
  have hsqrtle : Real.sqrt K ≤ s * Real.log K :=
    (div_le_iff₀ hlogK).mp hs
  have hlogineq := Real.log_le_log hsqrt hsqrtle
  rw [Real.log_sqrt (by linarith),
    Real.log_mul (ne_of_gt hs0) (ne_of_gt hlogK)] at hlogineq
  rw [abs_of_nonneg (Real.log_nonneg hlogK1),
    abs_of_nonneg hlogK.le] at hll
  nlinarith
theorem claim145_caseA_highS_power_chain
    {D K s C1 Θ : ℝ}
    (hK : 1 < K) (hs : Real.sqrt K / Real.log K ≤ s)
    (hlogs : Real.log K ≤ 4 * Real.log s)
    (hC1 : 0 ≤ C1) (hΘ : 0 ≤ Θ)
    (hsmall : Real.log D ≤ C1 * K ^ Θ) :
    Real.log D ≤ C1 * (16 : ℝ) ^ Θ * s ^ (2 * Θ) * (Real.log s) ^ (2 * Θ) := by
  have hlogK : 0 < Real.log K := Real.log_pos hK
  have hsqrt : 0 < Real.sqrt K := Real.sqrt_pos.2 (by linarith)
  have hs0 : 0 < s := (div_pos hsqrt hlogK).trans_le hs
  have hlogs0 : 0 < Real.log s := by nlinarith [hlogs]
  have hsqrt_le : Real.sqrt K ≤ s * Real.log K := by
    exact (div_le_iff₀ hlogK).mp hs
  have hsqrt_le' : Real.sqrt K ≤ 4 * s * Real.log s := by
    calc
      Real.sqrt K ≤ s * Real.log K := hsqrt_le
      _ ≤ s * (4 * Real.log s) := mul_le_mul_of_nonneg_left hlogs hs0.le
      _ = 4 * s * Real.log s := by ring
  have hKnonneg : 0 ≤ K := by linarith
  have hKbound : K ≤ 16 * s ^ 2 * (Real.log s) ^ 2 := by
    have hrhs0 : 0 ≤ 4 * s * Real.log s := by positivity
    have hsquare : (Real.sqrt K) ^ 2 ≤ (4 * s * Real.log s) ^ 2 :=
      (sq_le_sq₀ hsqrt.le hrhs0).2 hsqrt_le'
    rw [Real.sq_sqrt hKnonneg] at hsquare
    nlinarith
  have hrpow := Real.rpow_le_rpow hKnonneg hKbound hΘ
  have hfactor : (16 * s ^ 2 * (Real.log s) ^ 2) ^ Θ =
      (16 : ℝ) ^ Θ * s ^ (2 * Θ) * (Real.log s) ^ (2 * Θ) := by
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 16 * s ^ 2) (sq_nonneg _),
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) (sq_nonneg s)]
    have hs2 : s ^ (2 : ℕ) = s ^ (2 : ℝ) := by norm_num [Real.rpow_two]
    have hls2 : (Real.log s) ^ (2 : ℕ) = (Real.log s) ^ (2 : ℝ) := by
      norm_num [Real.rpow_two]
    rw [hs2, hls2, ← Real.rpow_mul hs0.le, ← Real.rpow_mul hlogs0.le]
  rw [hfactor] at hrpow
  calc
    Real.log D ≤ C1 * K ^ Θ := hsmall
    _ ≤ C1 * ((16 : ℝ) ^ Θ * s ^ (2 * Θ) * (Real.log s) ^ (2 * Θ)) :=
      mul_le_mul_of_nonneg_left hrpow hC1
    _ = _ := by ring
end MathlibNt.SieveTheory
end

section
open Filter
namespace MathlibNt.Analysis
theorem eventually_const_mul_log_rpow_le_rpow (C b : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, C * Real.log x ^ b ≤ x ^ a := by
  filter_upwards [((isLittleO_log_rpow_rpow_atTop b ha).const_mul_left C).eventuallyLE,
    eventually_ge_atTop (0 : ℝ)] with x h hx
  exact (le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx a)] using h)
end MathlibNt.Analysis
end

section
open scoped Classical BigOperators
open Filter Finset Topology
open Asymptotics Real
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
lemma log_two_pos : 0 < log 2 := log_pos (by norm_num)
lemma bound_K (K : ℝ) (hK : 2 ≤ K) : 1 + K / log 2 ≤ K * (1 + 1 / log 2) := by
  have h1 : (1 : ℝ) ≤ K := by linarith
  have h2 : K * (1 + 1 / log 2) = K + K / log 2 := by ring
  rw [h2]
  linarith
lemma log_bound (K : ℝ) (hK : 2 ≤ K) : log (1 + K / log 2) ≤ log K + log (1 + 1 / log 2) := by
  have h_pos1 : 0 < K := by linarith
  have h_pos2 : 0 < 1 + 1 / log 2 := by
    have : 0 < log 2 := log_pos (by norm_num)
    positivity
  have h_le : 1 + K / log 2 ≤ K * (1 + 1 / log 2) := bound_K K hK
  have h_pos3 : 0 < 1 + K / log 2 := by
    have : 0 < log 2 := log_pos (by norm_num)
    positivity
  have h_log_le := log_le_log h_pos3 h_le
  rw [log_mul (ne_of_gt h_pos1) (ne_of_gt h_pos2)] at h_log_le
  exact h_log_le
lemma log_bound_lower (K : ℝ) (hK : 2 ≤ K) : log K - log (log 2) ≤ log (1 + K / log 2) := by
  have h_pos1 : 0 < K := by linarith
  have h_pos2 : 0 < log 2 := log_pos (by norm_num)
  have h_le : K / log 2 ≤ 1 + K / log 2 := by linarith
  have h_pos3 : 0 < K / log 2 := div_pos h_pos1 h_pos2
  have h_log_le := log_le_log h_pos3 h_le
  rw [log_div (ne_of_gt h_pos1) (ne_of_gt h_pos2)] at h_log_le
  exact h_log_le
lemma abs_B_bound (K : ℝ) (hK : 2 ≤ K) :
  let B := -log (log 2) + log (1 + K / log 2)
  |B| ≤ log K + |log (1 + 1 / log 2)| + 2 * |log (log 2)| := by
  intro B
  have h_logK_nonneg : 0 ≤ log K := log_nonneg (by linarith)
  have h_upper : B ≤ log K + |log (1 + 1 / log 2)| + 2 * |log (log 2)| := by
    dsimp [B]
    have h1 := log_bound K hK
    have h2 : log (1 + 1 / log 2) ≤ |log (1 + 1 / log 2)| := le_abs_self _
    have h3 : -log (log 2) ≤ |log (log 2)| := neg_le_abs _
    have h4 : |log (log 2)| ≤ 2 * |log (log 2)| := by linarith [abs_nonneg (log (log 2))]
    linarith
  have h_lower : -(log K + |log (1 + 1 / log 2)| + 2 * |log (log 2)|) ≤ B := by
    dsimp [B]
    have h1 := log_bound_lower K hK
    have h3 : -log (log 2) ≤ |log (log 2)| := neg_le_abs _
    have h4 : log (log 2) ≤ |log (log 2)| := le_abs_self _
    have h5 : 0 ≤ |log (1 + 1 / log 2)| := abs_nonneg _
    linarith
  exact abs_le.mpr ⟨h_lower, h_upper⟩
lemma abs_logQ_bound (K : ℝ) (hK : 2 ≤ K) :
  let Q := log 2 / (1 + K / log 2)
  |log Q| ≤ log K + |log (1 + 1 / log 2)| + 2 * |log (log 2)| := by
  intro Q
  have hlog2 : 0 < log 2 := log_two_pos
  have hden : 0 < 1 + K / log 2 := by positivity
  have hQ : log Q = -(-log (log 2) + log (1 + K / log 2)) := by
    dsimp [Q]
    rw [log_div hlog2.ne' hden.ne']
    ring
  rw [hQ, abs_neg]
  exact abs_B_bound K hK
lemma q0_bound (K : ℝ) (hK : 2 ≤ K) (Θ : ℝ) (hΘ : 1 ≤ Θ) (hB : |-log (log 2) + log (1 + K / log 2)| ≤ log K + (|log (1 + 1 / log 2)| + 2 * |log (log 2)|)) (hQ_pos : |log (1 / ((1 / log 2) * (1 + K / log 2)))| ≤ log K + (|log (1 + 1 / log 2)| + 2 * |log (log 2)|)) :
  let C := |log (1 + 1 / log 2)| + 2 * |log (log 2)|
  let C_q0 := max 6 (max (C + 2) (max (C + 9) (exp 1 + 2)))
  let B := -log (log 2) + log (1 + K / log 2)
  let Q := 1 / ((1 / log 2) * (1 + K / log 2))
  let q0 := max 6 (max (|B| + 2) (max (9 + |log Q|) (exp 1 + 2)))
  q0 ≤ Θ * log K + C_q0 := by
  intro C C_q0 B Q q0
  have h_logK_nonneg : 0 ≤ log K := log_nonneg (by linarith)
  have h_logK_le_Θ : log K ≤ Θ * log K :=
    le_mul_of_one_le_left h_logK_nonneg hΘ
  have h_pos : 0 ≤ Θ * log K := by positivity
  have hmax : 6 ≤ C_q0 ∧ C + 2 ≤ C_q0 ∧ C + 9 ≤ C_q0 ∧ exp 1 + 2 ≤ C_q0 := by
    dsimp [C_q0]
    exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  dsimp [q0]
  simp only [max_le_iff]
  dsimp [B, Q, C] at *
  rcases hmax with ⟨h6, h2, h9, he⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Filter Topology Asymptotics
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem h2Sieve_pow_div_factorial_exp_le
    {L : ℝ} {m : ℕ} (hL : 0 < L) (hm : 0 < m) :
    L ^ m / (m.factorial : ℝ) * Real.exp L ≤
      Real.exp (L + (m : ℝ) * (1 + Real.log L - Real.log (m : ℝ))) := by
  exact pow_div_factorial_mul_exp_le_logExponent hL hm le_rfl
theorem h2Sieve_lowS_exponent_comparison
    {L m s q r B : ℝ}
    (hL : 1 ≤ L) (hm : 0 < m) (hs : 2 ≤ s)
    (hms : m ≤ s) (hsm : s - 2 < m)
    (hB : 1 ≤ B) (hq : 1 ≤ q) (hr : 0 ≤ r)
    (hLB : L ≤ B * q) (hqr : q ≤ r + 2) :
    L + m * (1 + Real.log L - Real.log m) ≤
      -s * Real.log s + s * Real.log q +
        (B + Real.log B + 10) * (r + s) := by
  have hs0 : 0 < s := by linarith
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL
  have hlogB0 : 0 ≤ Real.log B := Real.log_nonneg hB
  have hlogq0 : 0 ≤ Real.log q := Real.log_nonneg hq
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hBlogq : 0 < B * q := mul_pos hB0 hq0
  have hlogL : Real.log L ≤ Real.log B + Real.log q := by
    calc
      Real.log L ≤ Real.log (B * q) := Real.log_le_log (by linarith) hLB
      _ = Real.log B + Real.log q := Real.log_mul (ne_of_gt hB0) (ne_of_gt hq0)
  have hcoef : 0 ≤ 1 + Real.log L := by linarith
  have hpositivePart : m * (1 + Real.log L) ≤
      s * (1 + Real.log B + Real.log q) := by
    calc
      m * (1 + Real.log L) ≤ s * (1 + Real.log L) :=
        mul_le_mul_of_nonneg_right hms hcoef
      _ ≤ s * (1 + Real.log B + Real.log q) := by
        apply mul_le_mul_of_nonneg_left _ hs0.le
        linarith [hlogL]
  have hlogs0 : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
  have hgap0 : 0 ≤ s - m := sub_nonneg.mpr hms
  have hgap2 : s - m < 2 := by linarith
  have hlogdiff : Real.log s - Real.log m ≤ s / m - 1 := by
    rw [← Real.log_div (ne_of_gt hs0) (ne_of_gt hm)]
    exact Real.log_le_sub_one_of_pos (div_pos hs0 hm)
  have hloggap : m * (Real.log s - Real.log m) ≤ s - m := by
    have := mul_le_mul_of_nonneg_left hlogdiff hm.le
    calc
      m * (Real.log s - Real.log m) ≤ m * (s / m - 1) := this
      _ = s - m := by
        simp only [mul_sub, div_eq_mul_inv, mul_left_comm m s,
          mul_inv_cancel₀ hm.ne', mul_one]
  have hfirstGap : (s - m) * Real.log s ≤ 2 * s := by
    have hlogs : Real.log s ≤ s :=
      (Real.log_le_sub_one_of_pos hs0).trans (by linarith)
    have hgaple : s - m ≤ 2 := le_of_lt hgap2
    calc
      (s - m) * Real.log s ≤ 2 * Real.log s :=
        mul_le_mul_of_nonneg_right hgaple hlogs0
      _ ≤ 2 * s := by linarith
  have hfactorialGap : s * Real.log s - m * Real.log m ≤ 3 * s := by
    have hdecomp : s * Real.log s - m * Real.log m =
        (s - m) * Real.log s + m * (Real.log s - Real.log m) := by ring
    rw [hdecomp]
    linarith
  have hLcoarse : L ≤ B * (r + s) :=
    hLB.trans (mul_le_mul_of_nonneg_left
      (hqr.trans (add_le_add le_rfl hs)) hB0.le)
  have hA : 0 ≤ B + Real.log B + 10 := by linarith
  have habsorb : L + s * (1 + Real.log B) + 3 * s ≤
      (B + Real.log B + 10) * (r + s) := by
    have hrs : 0 ≤ r + s := add_nonneg hr hs0.le
    have hrest : s * (1 + Real.log B) + 3 * s ≤
        (Real.log B + 4) * (r + s) := by
      calc
        _ = (Real.log B + 4) * s := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hr)
          (add_nonneg hlogB0 (by norm_num))
    have hsum := add_le_add hLcoarse hrest
    calc
      _ = L + (s * (1 + Real.log B) + 3 * s) := by rw [add_assoc]
      _ ≤ B * (r + s) + (Real.log B + 4) * (r + s) := hsum
      _ = (B + Real.log B + 4) * (r + s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only) hrs
  calc
    L + m * (1 + Real.log L - Real.log m) =
        L + m * (1 + Real.log L) - m * Real.log m := by ring
    _ ≤ L + s * (1 + Real.log B + Real.log q) - m * Real.log m := by
      linarith
    _ ≤ -s * Real.log s + s * Real.log q +
        (L + s * (1 + Real.log B) + 3 * s) := by
      linarith
    _ ≤ _ := by linarith
theorem claim145_caseA_lowS_exponent_comparison_eventually
    {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ K : ℝ in atTop, 2 ≤ K ∧ ∀ s : ℝ, 2 ≤ s →
      s ≤ Real.sqrt K / Real.log K →
      Real.exp
          (-s * Real.log s + s * Real.log (Real.log (3 * K)) +
            A * (Real.log K + s)) ≤
        Real.exp
          (-s * Real.log s - s * Real.log (Real.log (3 * s)) +
            Real.sqrt K / 2) := by
  have hll := Real.isLittleO_log_id_atTop.bound
    (show (0 : ℝ) < 1 / 32 by norm_num)
  have hsqrt := (isLittleO_log_rpow_rpow_atTop 1
      (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show (0 : ℝ) < 1 / (16 * (A + 1)) by positivity)
  filter_upwards [eventually_ge_atTop (3 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (16 * A)),
      (Real.tendsto_log_atTop.comp
        (tendsto_id.const_mul_atTop (show (0 : ℝ) < 3 by norm_num))).eventually hll,
      hsqrt] with K hK hlogKlarge hllK hsqrtK
  have hK0 : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hlogK1 : 1 ≤ Real.log K := (le_max_left _ _).trans hlogKlarge
  have hlogK : 0 < Real.log K := lt_of_lt_of_le zero_lt_one hlogK1
  have hsqrt0 : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
  have hsqrtleK : Real.sqrt K ≤ K := by
    nlinarith [Real.sq_sqrt hK0.le]
  have hlog3K : Real.log (3 * K) ≤ 2 * Real.log K := by
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (ne_of_gt hK0)]
    have : Real.log 3 ≤ Real.log K :=
      Real.strictMonoOn_log.monotoneOn (by norm_num) hK0 hK
    linarith
  have hlog3Kpos : 0 < Real.log (3 * K) := Real.log_pos (by nlinarith)
  have hloglog3K_nonneg : 0 ≤ Real.log (Real.log (3 * K)) := by
    apply Real.log_nonneg
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (ne_of_gt hK0)]
    nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)]
  have hloglog3K : Real.log (Real.log (3 * K)) ≤ Real.log K / 16 := by
    change |Real.log (Real.log (3 * K))| ≤
      (1 / 32 : ℝ) * |Real.log (3 * K)| at hllK
    rw [abs_of_nonneg hloglog3K_nonneg,
      abs_of_nonneg hlog3Kpos.le] at hllK
    nlinarith
  have hAover : A / Real.log K ≤ 1 / 16 := by
    apply (div_le_iff₀ hlogK).2
    have hAlog : 16 * A ≤ Real.log K :=
      (le_max_right 1 (16 * A)).trans hlogKlarge
    nlinarith
  have hAlogSqrt : A * Real.log K ≤ Real.sqrt K / 16 := by
    change |Real.log K ^ (1 : ℝ)| ≤
      1 / (16 * (A + 1)) * |K ^ (1 / 2 : ℝ)| at hsqrtK
    rw [Real.rpow_one, abs_of_nonneg hlogK.le,
      abs_of_nonneg (Real.rpow_nonneg hK0.le _)] at hsqrtK
    have hfrac : A / (A + 1) ≤ 1 := by
      exact (div_le_one (by linarith : 0 < A + 1)).2 (by linarith)
    rw [← Real.sqrt_eq_rpow] at hsqrtK
    have hmul := mul_le_mul_of_nonneg_left hsqrtK hA
    calc
      A * Real.log K ≤ A * (1 / (16 * (A + 1)) * Real.sqrt K) := hmul
      _ = (A / (A + 1)) * (Real.sqrt K / 16) := by field_simp
      _ ≤ 1 * (Real.sqrt K / 16) := by
        exact mul_le_mul_of_nonneg_right hfrac (by positivity)
      _ = _ := one_mul _
  refine ⟨by linarith, ?_⟩
  intro s hs hsupper
  have hs0 : 0 < s := by linarith
  have hsleK : s ≤ K := by
    calc
      s ≤ Real.sqrt K / Real.log K := hsupper
      _ ≤ Real.sqrt K := (div_le_self hsqrt0 hlogK1)
      _ ≤ K := hsqrtleK
  have hlog3spos : 0 < Real.log (3 * s) := Real.log_pos (by nlinarith)
  have hlls : Real.log (Real.log (3 * s)) ≤
      Real.log (Real.log (3 * K)) := by
    apply Real.log_le_log hlog3spos
    exact Real.strictMonoOn_log.monotoneOn
      (mul_pos (by norm_num) hs0) (mul_pos (by norm_num) hK0)
      (by nlinarith)
  have hslog :
      s * (Real.log (Real.log (3 * K)) + Real.log (Real.log (3 * s))) ≤
        Real.sqrt K / 8 := by
    have hsum : Real.log (Real.log (3 * K)) + Real.log (Real.log (3 * s)) ≤
        Real.log K / 8 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum hs0.le
    have hslogK : s * Real.log K ≤ Real.sqrt K :=
      (le_div_iff₀ hlogK).mp hsupper
    nlinarith
  have hAs : A * s ≤ Real.sqrt K / 16 := by
    have hmul := mul_le_mul_of_nonneg_left hsupper hA
    calc
      A * s ≤ A * (Real.sqrt K / Real.log K) := hmul
      _ = (A / Real.log K) * Real.sqrt K := by field_simp
      _ ≤ (1 / 16 : ℝ) * Real.sqrt K := by
        exact mul_le_mul_of_nonneg_right hAover hsqrt0
      _ = Real.sqrt K / 16 := by ring
  apply Real.exp_le_exp.mpr
  nlinarith
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Filter Topology Asymptotics
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem claim145_caseA_highS_log_gain_of_growth_with_constant
    {D K s d C1 Θ A : ℝ}
    (hD : 1 < D) (hK : 1 < K) (hs : 1 < s)
    (_hC1 : 0 < C1)
    (hchain : Real.log D ≤ C1 * (16 : ℝ) ^ Θ * s ^ (2 * Θ) *
      (Real.log s) ^ (2 * Θ))
    (hgrowth :
      (Real.exp A * C1 * (16 : ℝ) ^ Θ) * (Real.log s) ^ (2 * Θ) *
          (Real.log (3 * K) * (Real.log (3 * s)) ^ 2) ≤
        s ^ (d - 2 * Θ)) :
    s * (Real.log (Real.log (3 * K)) +
        2 * Real.log (Real.log (3 * s)) + A) ≤
      s * Real.log (1 + s ^ d / Real.log D) := by
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hlogK3 : 0 < Real.log (3 * K) := Real.log_pos (by nlinarith)
  have hlogs3 : 0 < Real.log (3 * s) := Real.log_pos (by nlinarith)
  have hs0 : 0 < s := by linarith
  have hlogs : 0 < Real.log s := Real.log_pos hs
  let B : ℝ := Real.exp A * (Real.log (3 * K) * (Real.log (3 * s)) ^ 2)
  have hB : 0 < B := by
    dsimp [B]
    positivity
  have hdenBound : Real.log D * B ≤ s ^ d := by
    have hchain' := mul_le_mul_of_nonneg_right hchain hB.le
    have hpowid : s ^ d = s ^ (d - 2 * Θ) * s ^ (2 * Θ) := by
      rw [← Real.rpow_add hs0]
      congr 1
      ring
    rw [hpowid]
    dsimp [B] at hchain' ⊢
    have hsPow : 0 ≤ s ^ (2 * Θ) := Real.rpow_nonneg hs0.le _
    calc
      Real.log D *
          (Real.exp A * (Real.log (3 * K) * Real.log (3 * s) ^ 2)) ≤
          (C1 * 16 ^ Θ * s ^ (2 * Θ) * Real.log s ^ (2 * Θ)) *
            (Real.exp A * (Real.log (3 * K) * Real.log (3 * s) ^ 2)) := hchain'
      _ = ((Real.exp A * C1 * 16 ^ Θ) * Real.log s ^ (2 * Θ) *
            (Real.log (3 * K) * Real.log (3 * s) ^ 2)) * s ^ (2 * Θ) := by ring
      _ ≤ s ^ (d - 2 * Θ) * s ^ (2 * Θ) :=
        mul_le_mul_of_nonneg_right hgrowth hsPow
  have hratio : B ≤ s ^ d / Real.log D := by
    exact (le_div_iff₀ hlogD).2 (by simpa [mul_comm] using hdenBound)
  have hBone : B ≤ 1 + s ^ d / Real.log D :=
    hratio.trans (le_add_of_nonneg_left (by norm_num))
  have hbase : 0 < 1 + s ^ d / Real.log D := by positivity
  have hlog := Real.log_le_log hB hBone
  have hlogB : Real.log B = A + Real.log (Real.log (3 * K)) +
      2 * Real.log (Real.log (3 * s)) := by
    dsimp [B]
    rw [Real.log_mul (Real.exp_ne_zero A)
      (ne_of_gt (mul_pos hlogK3 (sq_pos_of_pos hlogs3))),
      Real.log_exp, Real.log_mul (ne_of_gt hlogK3)
        (ne_of_gt (sq_pos_of_pos hlogs3)), Real.log_pow]
    ring
  rw [hlogB] at hlog
  apply mul_le_mul_of_nonneg_left _ hs0.le
  linarith
theorem claim145_caseA_highS_log_gain_with_constant_eventually
    {d C1 Θ A : ℝ}
    (hC1 : 0 < C1) (hΘ : 0 ≤ Θ) (hgap : 0 < d - 2 * Θ) :
    ∀ᶠ K : ℝ in atTop, 2 ≤ K ∧ ∀ D s : ℝ, 2 ≤ D → 4 ≤ s →
      Real.sqrt K / Real.log K ≤ s →
      Real.log K ≤ 4 * Real.log s →
      Real.log D ≤ C1 * K ^ Θ →
      s * (Real.log (Real.log (3 * K)) +
          2 * Real.log (Real.log (3 * s)) + A) ≤
        s * Real.log (1 + s ^ d / Real.log D) := by
  let B : ℝ := 32 * Real.exp A * C1 * (16 : ℝ) ^ Θ
  have hBpos : 0 < B := by
    dsimp [B]
    positivity
  have hS : ∀ᶠ t : ℝ in atTop,
      B * (Real.log t) ^ (2 * Θ + 3) ≤ t ^ (d - 2 * Θ) :=
    MathlibNt.Analysis.eventually_const_mul_log_rpow_le_rpow B (2 * Θ + 3) hgap
  rcases eventually_atTop.1 hS with ⟨S0, hS0⟩
  have hsqrtS : ∀ᶠ K : ℝ in atTop, S0 ≤ Real.sqrt K / Real.log K := by
    filter_upwards [MathlibNt.Analysis.eventually_const_mul_log_rpow_le_rpow S0 1
      (by norm_num : (0 : ℝ) < 1 / 2),
      Real.tendsto_log_atTop.eventually_gt_atTop 0] with K hlarge hlogK
    rw [Real.rpow_one, ← Real.sqrt_eq_rpow] at hlarge
    exact (le_div_iff₀ hlogK).2 hlarge
  filter_upwards [eventually_ge_atTop (3 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1,
      claim145_caseA_highS_log_relation_eventually, hsqrtS]
      with K hK3 hlogK1 hrel hsqrtSK
  have hK1 : 1 < K := lt_of_lt_of_le (by norm_num) hK3
  refine ⟨(show (2 : ℝ) ≤ K by linarith), ?_⟩
  intro D s hD hs hsqrt hlogrel hsmall
  have hD1 : 1 < D := by linarith
  have hs1 : 1 < s := by linarith
  have hlog3s : Real.log (3 * s) ≤ 2 * Real.log s := by
    have hs0 : 0 < s := by linarith
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (ne_of_gt hs0)]
    have hlog3le : Real.log 3 ≤ Real.log s :=
      Real.strictMonoOn_log.monotoneOn (by norm_num) hs0 (by linarith : (3 : ℝ) ≤ s)
    linarith
  have hlog3s0 : 0 ≤ Real.log (3 * s) := (Real.log_pos (by nlinarith)).le
  have hlog3K : Real.log (3 * K) ≤ 2 * Real.log K := by
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0)
      (ne_of_gt (by linarith : 0 < K))]
    have hlog3le : Real.log 3 ≤ Real.log K :=
      Real.strictMonoOn_log.monotoneOn (by norm_num) (by linarith : 0 < K)
        (by linarith : (3 : ℝ) ≤ K)
    linarith
  have hBbound :
      Real.log (3 * K) * (Real.log (3 * s)) ^ 2 ≤ 32 * (Real.log s) ^ 3 := by
    have hsq : (Real.log (3 * s)) ^ 2 ≤ 4 * (Real.log s) ^ 2 := by
      have hlogs0 : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
      have hh := (sq_le_sq₀ hlog3s0 (by positivity : 0 ≤ 2 * Real.log s)).2 hlog3s
      nlinarith
    calc
      Real.log (3 * K) * (Real.log (3 * s)) ^ 2 ≤
          (2 * Real.log K) * (4 * (Real.log s) ^ 2) := by
        gcongr
      _ ≤ (8 * Real.log s) * (4 * (Real.log s) ^ 2) := by
        have hsq0 : 0 ≤ 4 * (Real.log s) ^ 2 := by positivity
        nlinarith
      _ = 32 * (Real.log s) ^ 3 := by ring
  have hchain := claim145_caseA_highS_power_chain hK1 hsqrt hlogrel hC1.le hΘ hsmall
  have hgrowth :
      (Real.exp A * C1 * (16 : ℝ) ^ Θ) * (Real.log s) ^ (2 * Θ) *
          (Real.log (3 * K) * (Real.log (3 * s)) ^ 2) ≤
        s ^ (d - 2 * Θ) := by
    have hfront : 0 ≤ Real.exp A * C1 * (16 : ℝ) ^ Θ * (Real.log s) ^ (2 * Θ) := by
      exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos A).le hC1.le)
        (Real.rpow_nonneg (by norm_num) _))
        (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
    have hsGrow :
        B * (Real.log s) ^ (2 * Θ + 3) ≤ s ^ (d - 2 * Θ) :=
      hS0 s (hsqrtSK.trans hsqrt)
    have hpowSplit :
        (Real.log s) ^ (2 * Θ) * (32 * (Real.log s) ^ 3) =
          32 * (Real.log s) ^ (2 * Θ + 3) := by
      calc
        _ = 32 * ((Real.log s) ^ (2 * Θ) * (Real.log s) ^ 3) := by ring
        _ = _ := by
          rw [← Real.rpow_natCast (Real.log s) 3,
            ← Real.rpow_add (Real.log_pos (by linarith : 1 < s))]
          norm_num
    calc
      (Real.exp A * C1 * 16 ^ Θ) * Real.log s ^ (2 * Θ) *
          (Real.log (3 * K) * Real.log (3 * s) ^ 2) ≤
        (Real.exp A * C1 * 16 ^ Θ) * Real.log s ^ (2 * Θ) *
          (32 * (Real.log s) ^ 3) := by
            exact mul_le_mul_of_nonneg_left hBbound hfront
      _ = B * (Real.log s) ^ (2 * Θ + 3) := by
        dsimp [B]
        calc
          _ = (Real.exp A * C1 * 16 ^ Θ) *
              (Real.log s ^ (2 * Θ) * (32 * Real.log s ^ 3)) := by ring
          _ = _ := by rw [hpowSplit]; ring
      _ ≤ s ^ (d - 2 * Θ) := hsGrow
  exact claim145_caseA_highS_log_gain_of_growth_with_constant
    hD1 hK1 hs1 hC1 hchain hgrowth
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Filter Topology Asymptotics
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem claim145_sqrt_div_log_eventually_ge (M : ℝ) :
    ∀ᶠ K : ℝ in atTop, max M 4 ≤ Real.sqrt K / Real.log K := by
  let A : ℝ := max M 4
  have hA : 0 ≤ A := by dsimp [A]; exact le_trans (by norm_num) (le_max_right M 4)
  have hlo :=
    (isLittleO_log_rpow_rpow_atTop 1 (show (0 : ℝ) < 1 / 2 by norm_num)).bound
      (show (0 : ℝ) < 1 / (A + 1) by positivity)
  filter_upwards [hlo, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (0 : ℝ)] with K hloK hlogK1 hK0
  have hlogK : 0 < Real.log K := zero_lt_one.trans_le hlogK1
  change |Real.log K ^ (1 : ℝ)| ≤
    1 / (A + 1) * |K ^ (1 / 2 : ℝ)| at hloK
  rw [Real.rpow_one, abs_of_nonneg hlogK.le,
    abs_of_nonneg (Real.rpow_nonneg hK0.le _), ← Real.sqrt_eq_rpow] at hloK
  have hscaled := mul_le_mul_of_nonneg_left hloK hA
  have hfrac : A * (1 / (A + 1)) ≤ 1 := by
    rw [div_eq_mul_inv, ← mul_assoc]
    exact (div_le_one (by positivity : 0 < A + 1)).2 (by linarith)
  have hmain : A * Real.log K ≤ Real.sqrt K := by
    calc
      A * Real.log K ≤ (A * (1 / (A + 1))) * Real.sqrt K := by
        nlinarith
      _ ≤ 1 * Real.sqrt K :=
        mul_le_mul_of_nonneg_right hfrac (Real.sqrt_nonneg K)
      _ = Real.sqrt K := one_mul _
  exact (le_div_iff₀ hlogK).2 hmain
end MathlibNt.SieveTheory
end

section
open Filter Topology Asymptotics
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem h2Sieve_oddLowStrip_eventually_two_mul_localRatio_le_exp_half
    {C1 Θ : ℝ} (hC1 : 0 ≤ C1) (hΘ : 0 ≤ Θ) :
    ∀ᶠ K : ℝ in atTop, 2 ≤ K ∧ ∀ D : ℝ, 2 ≤ D →
      Real.log D ≤ C1 * K ^ Θ →
      2 * ((Real.log D / Real.log 2) * (1 + K / Real.log 2)) ≤
        Real.exp (Real.sqrt K / 2) := by
  let p : ℝ := Θ + 1
  have hp : 0 < p := by dsimp [p]; linarith
  let B0 : ℝ := 2 * C1 / Real.log 2 * (1 + 1 / Real.log 2)
  let B : ℝ := max 1 B0
  have hB : 1 ≤ B := le_max_left _ _
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hsmall := (isLittleO_log_rpow_rpow_atTop 1
    (show (0 : ℝ) < 1 / 2 by norm_num)).bound
      (show (0 : ℝ) < 1 / (4 * p) by positivity)
  filter_upwards [eventually_ge_atTop (2 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1,
      Real.tendsto_sqrt_atTop.eventually_ge_atTop (4 * Real.log B),
      hsmall] with K hK2 hlogK hrootB hsmallK
  have hK0 : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hlogK0 : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hsqrt0 : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
  have hpLog : p * Real.log K ≤ Real.sqrt K / 4 := by
    change |Real.log K ^ (1 : ℝ)| ≤
      1 / (4 * p) * |K ^ (1 / 2 : ℝ)| at hsmallK
    rw [Real.rpow_one, abs_of_nonneg hlogK0,
      abs_of_nonneg (Real.rpow_nonneg hK0.le _), ← Real.sqrt_eq_rpow] at hsmallK
    calc
      p * Real.log K ≤ p * (1 / (4 * p) * Real.sqrt K) :=
        mul_le_mul_of_nonneg_left hsmallK hp.le
      _ = Real.sqrt K / 4 := by field_simp
  have hlogB : Real.log B ≤ Real.sqrt K / 4 := by nlinarith
  refine ⟨hK2, ?_⟩
  intro D hD hsource
  have hD1 : 1 < D := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos hD1
  have hpowK : 0 < K ^ Θ := Real.rpow_pos_of_pos hK0 Θ
  have hlin : 1 + K / Real.log 2 ≤ K * (1 + 1 / Real.log 2) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    field_simp
    nlinarith
  have hraw :
      2 * ((Real.log D / Real.log 2) * (1 + K / Real.log 2)) ≤
        B * K ^ p := by
    have hnonneg : 0 ≤ 1 + K / Real.log 2 := by positivity
    calc
      2 * ((Real.log D / Real.log 2) * (1 + K / Real.log 2)) ≤
          2 * ((C1 * K ^ Θ / Real.log 2) * (1 + K / Real.log 2)) := by
            gcongr
      _ ≤ 2 * ((C1 * K ^ Θ / Real.log 2) *
          (K * (1 + 1 / Real.log 2))) := by gcongr
      _ = B0 * K ^ p := by
        dsimp [B0, p]
        rw [Real.rpow_add hK0, Real.rpow_one]
        ring
      _ ≤ B * K ^ p := by
        gcongr
        exact le_max_right _ _
  have hexp : B * K ^ p ≤ Real.exp (Real.sqrt K / 2) := by
    rw [Real.rpow_def_of_pos hK0]
    calc
      B * Real.exp (Real.log K * p) =
          Real.exp (Real.log B + p * Real.log K) := by
            rw [Real.exp_add, Real.exp_log hBpos]
            ring
      _ ≤ Real.exp (Real.sqrt K / 2) := by
        apply Real.exp_le_exp.mpr
        linarith
  exact hraw.trans hexp
theorem h2Sieve_oddLowStrip_eventually_two_le_sqrt_div_log :
    ∀ᶠ K : ℝ in atTop,
      2 ≤ K ∧ 2 ≤ Real.sqrt K / Real.log K := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop 1
    (show (0 : ℝ) < 1 / 2 by norm_num)).bound
      (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [eventually_ge_atTop (2 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1, hsmall]
      with K hK2 hlogK hsmallK
  have hK0 : 0 < K := by linarith
  have hlogK0 : 0 < Real.log K := zero_lt_one.trans_le hlogK
  have hsqrt0 : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
  have hlogle : Real.log K ≤ Real.sqrt K / 2 := by
    change |Real.log K ^ (1 : ℝ)| ≤
      (1 / 2 : ℝ) * |K ^ (1 / 2 : ℝ)| at hsmallK
    rw [Real.rpow_one, abs_of_nonneg hlogK0.le,
      abs_of_nonneg (Real.rpow_nonneg hK0.le _), ← Real.sqrt_eq_rpow] at hsmallK
    linarith
  refine ⟨hK2, ?_⟩
  apply (le_div_iff₀ hlogK0).2
  linarith
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
open SwitchingPrinciple.SuzukiLemma144KappaOne.Section13QhatMajorantClosure
theorem caseISigmaZero_ratio_le_commonScale
    {A C C145 : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hscale : A * C145 ≤ C) :
    C145 / C ≤ 1 / A := by
  rw [div_le_div_iff₀ hC hA]
  nlinarith
theorem caseI_endpointCoefficient_le_commonScale
    {A C C145 K L R : ℝ}
    (hA : 0 < A) (hC3 : 3 ≤ C) (hscale : A * C145 ≤ C)
    (hL : 0 ≤ L) (hR : 0 ≤ R) :
    C145 / C + 6 * L * R / (C * Real.exp (Real.sqrt K)) + 12 * R ≤
      1 / A + 2 * L * R + 12 * R := by
  have hC : 0 < C := by linarith
  have hzero := caseISigmaZero_ratio_le_commonScale hA hC hscale
  have hexp : 1 ≤ Real.exp (Real.sqrt K) := Real.one_le_exp (Real.sqrt_nonneg K)
  have hden : 0 < C * Real.exp (Real.sqrt K) := mul_pos hC (Real.exp_pos _)
  have hden3 : 3 ≤ C * Real.exp (Real.sqrt K) := by nlinarith
  have hmid : 6 * L * R / (C * Real.exp (Real.sqrt K)) ≤ 2 * L * R := by
    rw [div_le_iff₀ hden]
    nlinarith [mul_nonneg hL hR]
  linarith
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
namespace MathlibNt.SieveTheory
theorem exists_sourceLargeLog_fixedThreshold
    {Θ : ℝ} (hΘ : 0 < Θ) (D0 : ℝ) (hD0 : 0 < D0) :
    ∃ C1min : ℝ, 1 ≤ C1min ∧
      ∀ (C1 K D : ℝ), C1min ≤ C1 → 2 ≤ K → 0 < D →
        C1 * K ^ Θ < Real.log D → D0 < D := by
  let C1min : ℝ := max 1 (Real.log D0)
  refine ⟨C1min, le_max_left _ _, ?_⟩
  intro C1 K D hC1 hK hD hlarge
  have hC10 : 0 ≤ C1 := by
    exact (show (0 : ℝ) ≤ 1 by norm_num).trans ((le_max_left _ _).trans hC1)
  have hKpow : 1 ≤ K ^ Θ :=
    Real.one_le_rpow (by linarith) hΘ.le
  have hlog : Real.log D0 < Real.log D := by
    calc
      Real.log D0 ≤ C1min := le_max_right _ _
      _ ≤ C1 := hC1
      _ = C1 * 1 := by ring
      _ ≤ C1 * K ^ Θ := mul_le_mul_of_nonneg_left hKpow hC10
      _ < Real.log D := hlarge
  have hexp := Real.exp_lt_exp.mpr hlog
  rw [Real.exp_log hD0, Real.exp_log hD] at hexp
  exact hexp
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open SuzukiFiniteContinuousLayers
lemma compact_tail_integral
    {f : ℝ → ℝ} {x B : ℝ}
    (hcont : ContinuousOn f (Icc x B))
    (hzero : ∀ t, B ≤ t → f t = 0) :
    IntegrableOn f (Ioi x) ∧
      (∫ t in Ioi x, f t) = ∫ t in min x B..B, f t := by
  by_cases hxb : x ≤ B
  · have hIcc : IntegrableOn f (Icc x B) := hcont.integrableOn_Icc
    have hIoc : IntegrableOn f (Ioc x B) :=
      hIcc.mono_set Ioc_subset_Icc_self
    have heq : (Ioi x).indicator f = (Ioc x B).indicator f := by
      funext t
      by_cases hxt : x < t
      · by_cases htB : t ≤ B
        · simp [Set.indicator, hxt, htB]
        · have hz : f t = 0 := hzero t (le_of_not_ge htB)
          simp [Set.indicator, hxt, htB, hz]
      · simp [Set.indicator, hxt]
    have hInd : Integrable ((Ioi x).indicator f) :=
      (hIoc.integrable_indicator measurableSet_Ioc).congr
        (Filter.Eventually.of_forall fun t => congrFun heq.symm t)
    refine ⟨(integrable_indicator_iff measurableSet_Ioi).mp hInd, ?_⟩
    rw [min_eq_left hxb, intervalIntegral.integral_of_le hxb,
      ← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioc, heq]
  · have hBx : B ≤ x := le_of_not_ge hxb
    have hzIoi : EqOn f 0 (Ioi x) := by
      intro t ht
      exact hzero t (hBx.trans ht.le)
    have hInt : IntegrableOn f (Ioi x) :=
      (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioi x)).congr_fun
        (fun t ht => (hzIoi ht).symm) measurableSet_Ioi
    refine ⟨hInt, ?_⟩
    rw [min_eq_right hBx, intervalIntegral.integral_same]
    exact integral_eq_zero_of_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hzIoi ht)
end MathlibNt.SieveTheory
end

section
open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval
namespace Section10Equation1055SourceExpansion
open Section10Lemma1028
open Section10Lemma1028FirstCrossing
open Section10Equation1053NonCircular
open Section10Equation1053KernelExpansion
open Section10CanonicalXi
open Section10Lemma1028PlusAssembly
open Section10Equation1055UniformStationary
open Section10Equation1056ScalarAbsorption
lemma plus_expansion_integral
    {A s : ℝ} (hA : A ≠ 0) (hs : s ≠ 0) :
    (∫ t in s - 1..s,
      Real.exp (-A * (t - (s - 1))) *
        (1 + (t - (s - 1)) / (2 * s))) =
      (1 - Real.exp (-A)) / A +
        (1 - (A + 1) * Real.exp (-A)) / (2 * s * A ^ 2) := by
  let F : ℝ → ℝ := fun t =>
    -Real.exp (-A * (t - (s - 1))) / A -
      Real.exp (-A * (t - (s - 1))) *
        (A * (t - (s - 1)) + 1) / (2 * s * A ^ 2)
  have hder : ∀ t ∈ uIcc (s - 1) s,
      HasDerivAt F
        (Real.exp (-A * (t - (s - 1))) *
          (1 + (t - (s - 1)) / (2 * s))) t := by
    intro t _
    dsimp [F]
    have he := (((hasDerivAt_id t).sub_const (s - 1)).const_mul (-A)).exp
    have hd := (he.neg.div_const A).sub
      ((he.mul (((hasDerivAt_id t).sub_const (s - 1)).const_mul A |>.add_const 1)).div_const
        (2 * s * A ^ 2))
    apply hd.congr_deriv
    simp only [id_eq]
    field_simp [hA, hs]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder]
  · dsimp [F]
    rw [show s - (s - 1) = 1 by ring]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    field_simp [hA, hs]
    ring
  · exact ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).mul
        (continuous_const.add
          ((continuous_id.sub continuous_const).div_const (2 * s)))).intervalIntegrable _ _
end Section10Equation1055SourceExpansion
end

section
namespace MathlibNt.SieveTheory
lemma caseI_endpoint_sigma11_normalization
    (K σ logσ logD logLog Δ : ℝ)
    (hlog : 0 < logD) (hll : 0 < logLog) (hσ : 0 < σ)
    (hscalar : K ^ 2 * σ ^ 3 * logσ * logLog ≤ logD ^ (1 - Δ))
    (hpowe : logD ^ (-Δ) * logD = logD ^ (1 - Δ)) :
    K ^ 2 * σ ^ 2 * logσ / logD ≤
      logD ^ (-Δ) / (logLog * σ) := by
  apply (div_le_div_iff₀ hlog (mul_pos hll hσ)).2
  calc
    K ^ 2 * σ ^ 2 * logσ * (logLog * σ) =
      K ^ 2 * σ ^ 3 * logσ * logLog := by ring
    _ ≤ logD ^ (1 - Δ) := hscalar
    _ = logD ^ (-Δ) * logD := hpowe.symm
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open SuzukiFiniteContinuousLayers SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
lemma h2Sieve_endpoint_sigma11_front_rearrange
    (V K F logD σ : ℝ) (hlogD : 0 < logD) (hσ : 0 < σ) :
    V * (6 * K ^ 2 * F / (logD / σ)) =
      6 * V * (K ^ 2 * σ / logD) * F := by
  field_simp [ne_of_gt hlogD, ne_of_gt hσ]
lemma h2Sieve_endpoint_sigma11_collect
    (V K L R σ logσ E0 logD : ℝ) :
    6 * V * (K ^ 2 * σ / logD) *
        (L * R * (σ * logσ) * E0) =
      6 * L * R * V * E0 * (K ^ 2 * σ ^ 2 * logσ / logD) := by
  ring
lemma h2Sieve_endpoint_sigma11_budget_identity
    (L R C E V E0 logPow logLog σ : ℝ)
    (hC : 0 < C) (hE : 0 < E) (hLogLog : 0 < logLog)
    (hσ : 0 < σ) :
    6 * L * R * V * E0 * (logPow / (logLog * σ)) =
      (6 * L * R / (C * E)) *
        (C * E * V * logPow * E0 / (logLog * σ)) := by
  field_simp [ne_of_gt hC, ne_of_gt hE, ne_of_gt hLogLog, ne_of_gt hσ]
lemma h2Sieve_endpoint_sigma11_normalization
    (K σ logσ logD logLog Δ : ℝ)
    (hlog : 0 < logD) (hll : 0 < logLog) (hσ : 0 < σ)
    (hscalar : K ^ 2 * σ ^ 3 * logσ * logLog ≤ logD ^ (1 - Δ))
    (hpowe : logD ^ (-Δ) * logD = logD ^ (1 - Δ)) :
    K ^ 2 * σ ^ 2 * logσ / logD ≤
      logD ^ (-Δ) / (logLog * σ) := by
  exact MathlibNt.SieveTheory.caseI_endpoint_sigma11_normalization
    K σ logσ logD logLog Δ hlog hll hσ hscalar hpowe
lemma endpoint_sigma11_core
    (V K F logD σ L R logσ E0 logPow logLog C E : ℝ)
    (hlog : 0 < logD) (hσ : 0 < σ) (hC : 0 < C)
    (hE : 0 < E) (hll : 0 < logLog)
    (hV : 0 ≤ V) (hL : 0 ≤ L) (hR : 0 ≤ R) (hE0 : 0 ≤ E0)
    (htransport : F ≤ L * R * (σ * logσ) * E0)
    (hnorm : K ^ 2 * σ ^ 2 * logσ / logD ≤
      logPow / (logLog * σ)) :
    V * (6 * K ^ 2 * F / (logD / σ)) ≤
      (6 * L * R / (C * E)) *
        (C * E * V * logPow * E0 / (logLog * σ)) := by
  calc
    V * (6 * K ^ 2 * F / (logD / σ)) =
      6 * V * (K ^ 2 * σ / logD) * F :=
        h2Sieve_endpoint_sigma11_front_rearrange _ _ _ _ _ hlog hσ
    _ ≤ 6 * V * (K ^ 2 * σ / logD) *
        (L * R * (σ * logσ) * E0) := by gcongr
    _ = 6 * L * R * V * E0 *
        (K ^ 2 * σ ^ 2 * logσ / logD) :=
          h2Sieve_endpoint_sigma11_collect _ _ _ _ _ _ _ _
    _ ≤ 6 * L * R * V * E0 * (logPow / (logLog * σ)) := by gcongr
    _ = (6 * L * R / (C * E)) *
        (C * E * V * logPow * E0 / (logLog * σ)) :=
          h2Sieve_endpoint_sigma11_budget_identity _ _ _ _ _ _ _ _ _ hC hE hll hσ
lemma caseI1423_endpoint_sigma12_final_algebra
    (q V K R σ logσ E0 logLog logD : ℝ)
    (hR : 0 ≤ R) (hσ : 0 < σ) (hE0 : 0 ≤ E0)
    (hV : 0 ≤ V) (hLogLog : 0 ≤ logLog)
    (hfront : V * q ≤ V * 2 * R * σ * logσ * E0)
    (hscalar : K ^ 2 * σ ^ 3 * logσ * logLog ≤ logD) :
    q * σ * V * 6 * K ^ 2 * logLog ≤
      R * E0 * V * logD * 12 / σ := by
  have hfactor : 0 ≤ 6 * K ^ 2 * logLog * σ := by positivity
  have hbudgetFactor : 0 ≤ 12 * R * E0 * V / σ := by positivity
  calc
    q * σ * V * 6 * K ^ 2 * logLog =
        (6 * K ^ 2 * logLog * σ) * (V * q) := by ring
    _ ≤ (6 * K ^ 2 * logLog * σ) *
        (V * 2 * R * σ * logσ * E0) :=
          mul_le_mul_of_nonneg_left hfront hfactor
    _ = (12 * R * E0 * V / σ) *
        (K ^ 2 * σ ^ 3 * logσ * logLog) := by
          field_simp [ne_of_gt hσ]
          ring
    _ ≤ (12 * R * E0 * V / σ) * logD :=
      mul_le_mul_of_nonneg_left hscalar hbudgetFactor
    _ = R * E0 * V * logD * 12 / σ := by ring
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Finset MeasureTheory Set
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
theorem lemma144_correctedBranch_le_two
    {D : ℕ} (hD : 4 ≤ D) :
    (1 - Real.log 2 / Real.log (D : ℝ))⁻¹ ≤ (2 : ℝ) := by
  have hD1 : (1 : ℝ) < D := by exact_mod_cast (show 1 < D by omega)
  have hlogD : 0 < Real.log (D : ℝ) := Real.log_pos hD1
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hmono : Real.log (4 : ℝ) ≤ Real.log (D : ℝ) := by
    exact Real.strictMonoOn_log.monotoneOn
      (by norm_num : (4 : ℝ) ∈ Set.Ioi 0)
      (by
        change (0 : ℝ) < D
        exact_mod_cast (show 0 < D by omega))
      (by exact_mod_cast hD)
  have hratio : Real.log 2 / Real.log (D : ℝ) ≤ (1 / 2 : ℝ) := by
    rw [div_le_iff₀ hlogD]
    rw [hlog4] at hmono
    nlinarith
  have hden : (1 / 2 : ℝ) ≤ 1 - Real.log 2 / Real.log (D : ℝ) := by
    linarith
  have hden0 : 0 < 1 - Real.log 2 / Real.log (D : ℝ) := by
    linarith
  have hinv0 : 0 ≤ (1 - Real.log 2 / Real.log (D : ℝ))⁻¹ :=
    inv_nonneg.mpr hden0.le
  have hmul := mul_le_mul_of_nonneg_right hden hinv0
  have hcancel :
      (1 - Real.log 2 / Real.log (D : ℝ)) *
          (1 - Real.log 2 / Real.log (D : ℝ))⁻¹ = 1 := by
    exact mul_inv_cancel₀ (ne_of_gt hden0)
  rw [hcancel] at hmul
  linarith
theorem lemma144_nat_lt_z_iff_lt_root
    {D z p : ℕ} {s : ℝ} (hD : 4 ≤ D)
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊) :
    p < z ↔ (p : ℝ) < (D : ℝ) ^ (1 / s) := by
  apply nat_lt_natCeil_iff_lt_real
  · exact natCast_rpow_one_div_pos (by omega) s
  · exact hz
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Finset Set
namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144Equation1410
open SuzukiFiniteContinuousLayers
open SuzukiFiniteContinuousLayers.KappaOneModel
theorem ceilDiv_ge_threshold_of_scale
    {D p Dmin : ℕ} (hp : 0 < p) (hscale : Dmin * p ≤ D) :
    Dmin ≤ D ⌈/⌉ p := by
  have hfloor : Dmin ≤ D / p := by
    rw [Nat.le_div_iff_mul_le hp]
    simpa [Nat.mul_comm] using hscale
  have hdivceil : D / p ≤ D ⌈/⌉ p := by
    rw [Nat.ceilDiv_eq_add_pred_div]
    apply Nat.div_le_div_right
    omega
  exact hfloor.trans hdivceil
end SuzukiLemma144Equation1410
end MathlibNt.SieveTheory.SwitchingPrinciple
end

section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem caseII_sameC_of_relative_and_endpoint_gap
    {sourceSum V B₀ finiteLayer scale bracket : ℝ}
    (hB₀ : B₀ ≤ V * (scale * (1 - bracket)))
    (hrelative : sourceSum ≤ B₀ + V * (finiteLayer + scale * bracket)) :
    sourceSum ≤ V * (finiteLayer + scale) := by
  calc
    sourceSum ≤ B₀ + V * (finiteLayer + scale * bracket) := hrelative
    _ ≤ V * (scale * (1 - bracket)) +
          V * (finiteLayer + scale * bracket) := add_le_add_left hB₀ _
    _ = V * (finiteLayer + scale) := by ring
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Finset MeasureTheory Set
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem claim145_endpoint_absorbed_by_caseII_gap
    {VD Vz expK Eσ Es L logD σ C C145 Δ gap : ℝ}
    (hVD : 0 ≤ VD) (hV : VD ≤ Vz)
    (hexp : 0 ≤ expK) (hEσ : 0 ≤ Eσ) (hE : Eσ ≤ Es)
    (hL : 0 ≤ L) (hlog : 0 < logD) (hσ : 0 < σ)
    (hΔ1 : Δ ≤ 1) (hC145 : 0 ≤ C145) (hC : 0 ≤ C)
    (hgap : 27 * (1 - Δ) / (32 * σ) ≤ gap)
    (hconstant : C145 ≤ 27 * C * (1 - Δ) * logD / 32) :
    C145 * (VD * (expK / (logD * σ)) * Eσ * L) ≤
      Vz * (C * expK * Es * L) * gap := by
  have hVz : 0 ≤ Vz := hVD.trans hV
  have hEs : 0 ≤ Es := hEσ.trans hE
  have hβ : 0 ≤ 1 - Δ := sub_nonneg.mpr hΔ1
  calc
    C145 * (VD * (expK / (logD * σ)) * Eσ * L) ≤
        C145 * (Vz * (expK / (logD * σ)) * Es * L) := by gcongr
    _ ≤ (27 * C * (1 - Δ) * logD / 32) *
        (Vz * (expK / (logD * σ)) * Es * L) := by gcongr
    _ = Vz * (C * expK * Es * L) *
        (27 * (1 - Δ) / (32 * σ)) := by
          field_simp [ne_of_gt hlog, ne_of_gt hσ]
    _ ≤ Vz * (C * expK * Es * L) * gap := by gcongr
theorem exists_claim145_gap_constant_threshold
    {C C145 Δ : ℝ} (hC : 0 < C) (hΔ1 : Δ < 1) :
    ∃ D0 : ℝ, 1 < D0 ∧ ∀ D : ℝ, D0 ≤ D →
      C145 ≤ 27 * C * (1 - Δ) * Real.log D / 32 := by
  let a : ℝ := 32 * C145 / (27 * C * (1 - Δ))
  let X : ℝ := max 1 a
  refine ⟨Real.exp X, Real.one_lt_exp_iff.mpr (zero_lt_one.trans_le (le_max_left _ _)), ?_⟩
  intro D hD
  have hDpos : 0 < D := (Real.exp_pos X).trans_le hD
  have hlog : X ≤ Real.log D := (Real.le_log_iff_exp_le hDpos).2 hD
  have ha : a ≤ Real.log D := (le_max_right 1 a).trans hlog
  have hcoef : 0 < 27 * C * (1 - Δ) := by positivity
  apply (le_div_iff₀ (show (0 : ℝ) < 32 by norm_num)).2
  have hmul : 32 * C145 ≤ Real.log D * (27 * C * (1 - Δ)) :=
    (div_le_iff₀ hcoef).mp (by simpa [a] using ha)
  nlinarith [hmul]
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
lemma h2Sieve_endpoint_sigma12_final_algebra_pointwise
    (q V K R σ logσ E0 logLog logD : ℝ)
    (hR : 0 ≤ R) (hσ : 0 < σ) (hE0 : 0 ≤ E0)
    (hV : 0 ≤ V) (hLogLog : 0 ≤ logLog)
    (hfront : V * q ≤ V * 2 * R * σ * logσ * E0)
    (hscalar : K ^ 2 * σ ^ 3 * logσ * logLog ≤ logD) :
    q * σ * V * 6 * K ^ 2 * logLog ≤
      R * E0 * V * logD * 12 / σ := by
  exact MathlibNt.SieveTheory.caseI1423_endpoint_sigma12_final_algebra
    q V K R σ logσ E0 logLog logD hR hσ hE0 hV hLogLog hfront hscalar
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
lemma h2Sieve_evenEndpoint_sigma11_front
    (V K F logD σ : ℝ) (hlogD : 0 < logD) (hσ : 0 < σ) :
    V * (6 * K ^ 2 * F / (logD / σ)) =
      6 * V * (K ^ 2 * σ / logD) * F := by
  field_simp [ne_of_gt hlogD, ne_of_gt hσ]
lemma h2Sieve_evenEndpoint_sigma11_budget
    (L R C E V E0 logPow logLog σ : ℝ)
    (hC : 0 < C) (hE : 0 < E) (hll : 0 < logLog) (hσ : 0 < σ) :
    6 * L * R * V * E0 * (logPow / (logLog * σ)) =
      (6 * L * R / (C * E)) *
        (C * E * V * logPow * E0 / (logLog * σ)) := by
  field_simp [ne_of_gt hC, ne_of_gt hE, ne_of_gt hll, ne_of_gt hσ]
lemma h2Sieve_evenEndpoint_sigma11_normalization
    (K σ logσ logD logLog Δ : ℝ)
    (hlog : 0 < logD) (hll : 0 < logLog) (hσ : 0 < σ)
    (hscalar : K ^ 2 * σ ^ 3 * logσ * logLog ≤ logD ^ (1 - Δ))
    (hpowe : logD ^ (-Δ) * logD = logD ^ (1 - Δ)) :
    K ^ 2 * σ ^ 2 * logσ / logD ≤ logD ^ (-Δ) / (logLog * σ) := by
  exact MathlibNt.SieveTheory.caseI_endpoint_sigma11_normalization
    K σ logσ logD logLog Δ hlog hll hσ hscalar hpowe
lemma h2Sieve_evenEndpoint_sigma12_algebra
    (q V K R σ logσ E0 logLog logD : ℝ)
    (hR : 0 ≤ R) (hσ : 0 < σ) (hE0 : 0 ≤ E0)
    (hV : 0 ≤ V) (hLogLog : 0 ≤ logLog)
    (hfront : V * q ≤ V * 2 * R * σ * logσ * E0)
    (hscalar : K ^ 2 * σ ^ 3 * logσ * logLog ≤ logD) :
    q * σ ^ 2 * V * 6 * K ^ 2 * logLog ≤ R * E0 * V * logD * 12 := by
  have hfactor : 0 ≤ 6 * K ^ 2 * logLog * σ ^ 2 := by positivity
  have hbudgetFactor : 0 ≤ 12 * R * E0 * V := by positivity
  calc
    q * σ ^ 2 * V * 6 * K ^ 2 * logLog =
        (6 * K ^ 2 * logLog * σ ^ 2) * (V * q) := by ring
    _ ≤ (6 * K ^ 2 * logLog * σ ^ 2) *
        (V * 2 * R * σ * logσ * E0) :=
      mul_le_mul_of_nonneg_left hfront hfactor
    _ = (12 * R * E0 * V) *
        (K ^ 2 * σ ^ 3 * logσ * logLog) := by ring
    _ ≤ (12 * R * E0 * V) * logD :=
      mul_le_mul_of_nonneg_left hscalar hbudgetFactor
    _ = R * E0 * V * logD * 12 := by ring
end MathlibNt.SieveTheory
end

section
namespace MathlibNt.SieveTheory
open Filter Topology MeasureTheory intervalIntegral Set
open scoped Interval BigOperators
open SuzukiFiniteContinuousLayers
noncomputable section
end
end MathlibNt.SieveTheory
end

section
namespace MathlibNt.SieveTheory
open Filter Topology MeasureTheory Set
noncomputable section
end
end MathlibNt.SieveTheory
end

section
noncomputable section
open Set Filter
open scoped Topology
namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open SwitchingPrinciple.SuzukiLemma144KappaOne
end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
end
end

section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
end MathlibNt.SieveTheory
end

section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction SmallRosser
open scoped Classical
end MathlibNt.SieveTheory.LiLiuPrereqWF
end

section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction SmallRosser
open scoped Classical
end MathlibNt.SieveTheory.LiLiuPrereqWF
end

section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.CoarseDensity
open ArithmeticFunction Finset SmallRosser SwitchingPrinciple
open SuzukiFiniteContinuousLayers SwitchingPrinciple.SuzukiLemma144KappaOne
open JurkatRichert1965ChenGammaOneQOne
open scoped Classical
end MathlibNt.SieveTheory.LiLiuPrereqWF.CoarseDensity
end

section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.CoarseDensity
open ArithmeticFunction Finset SmallRosser
open JurkatRichert1965ChenGammaOneQOne
open scoped Classical
end MathlibNt.SieveTheory.LiLiuPrereqWF.CoarseDensity
end

section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
end MathlibNt.SieveTheory.LiLiuPrereqWF
end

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

   Copyright 2026 UyNewNas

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
open scoped Classical BigOperators Interval
open Finset
namespace MathlibNt.SieveTheory
namespace SwitchingPrinciple
open SuzukiFiniteContinuousLayers
theorem suzukiVProduct_pos :
    let suzukiVProduct (S : BoundingSieve) (z : ℝ) := ∏ p ∈ S.prodPrimes.primeFactors.filter (fun p : ℕ => (p:ℝ)<z), (1-S.nu p)
    ∀ (S : BoundingSieve) (z : ℝ),
    0 < suzukiVProduct S z := by
  intro suzukiVProduct S z
  unfold suzukiVProduct
  apply Finset.prod_pos
  intro p hp
  have hpS : p ∈ S.prodPrimes.primeFactors := (Finset.mem_filter.mp hp).1
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpS
  have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hpS).2.1
  exact sub_pos.mpr (S.nu_lt_one_of_prime p hpprime hpdiv)
end SwitchingPrinciple
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
theorem SwitchingPrinciple.suzukiVProduct_natCeil_eq :
    let suzukiVProduct (S : BoundingSieve) (z : ℝ) := ∏ p ∈ S.prodPrimes.primeFactors.filter (fun p : ℕ => (p:ℝ)<z), (1-S.nu p)
    ∀ (S : BoundingSieve) {x : ℝ} {z : ℕ} (hz : z = ⌈x⌉₊),
    suzukiVProduct S (z : ℝ) = suzukiVProduct S x := by
  intro suzukiVProduct S x z hz
  classical
  unfold suzukiVProduct
  congr 1
  ext p
  simp only [Finset.mem_filter]
  rw [Nat.cast_lt, hz, Nat.lt_ceil]
 theorem cube_carrier_bridge (Dnat p : ℕ) :
    Dnat ≤ p ^ 3 ↔ (Dnat : ℝ) ^ (1 / 3 : ℝ) ≤ (p : ℝ) := by
  have hcast : (Dnat : ℝ) ≤ (p : ℝ) ^ 3 ↔ Dnat ≤ p ^ 3 := by
    norm_cast
  have hr := Real.rpow_inv_le_iff_of_pos
    (x := (Dnat : ℝ)) (y := (p : ℝ)) (z := (3 : ℝ))
    (by positivity) (by positivity) (by norm_num)
  norm_num [one_div] at hr ⊢
  exact hcast.symm.trans hr.symm
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Finset MeasureTheory Set
namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144KappaOne
open SuzukiLemma144Equation1410
theorem suzukiVProduct_div_eq_suffix :
    let suzukiVProduct (S : BoundingSieve) (z : ℝ) := ∏ p ∈ S.prodPrimes.primeFactors.filter (fun p : ℕ => (p:ℝ)<z), (1-S.nu p)
    ∀ (S : BoundingSieve) {p : ℕ} {z : ℝ} (hpz : (p : ℝ) < z),
    suzukiVProduct S (p : ℝ) / suzukiVProduct S z =
      ∏ q ∈ S.prodPrimes.primeFactors.filter
        (fun q : ℕ => p ≤ q ∧ (q : ℝ) < z), (1 - S.nu q)⁻¹ := by
  intro suzukiVProduct S p z hpz
  classical
  let B := S.prodPrimes.primeFactors.filter (fun q : ℕ => (q : ℝ) < z)
  let A := S.prodPrimes.primeFactors.filter (fun q : ℕ => (q : ℝ) < (p : ℝ))
  let C := S.prodPrimes.primeFactors.filter
    (fun q : ℕ => p ≤ q ∧ (q : ℝ) < z)
  have hA : B.filter (fun q : ℕ => (q : ℝ) < (p : ℝ)) = A := by
    ext q
    simp only [B, A, Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · rintro ⟨hq, hqp⟩
      exact ⟨⟨hq, hqp.trans hpz⟩, hqp⟩
  have hC : B.filter (fun q : ℕ => ¬ (q : ℝ) < (p : ℝ)) = C := by
    ext q
    simp only [B, C, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hq, hqz⟩, hnqp⟩
      exact ⟨hq, (by exact_mod_cast (le_of_not_gt hnqp) : p ≤ q), hqz⟩
    · rintro ⟨hq, hpq, hqz⟩
      exact ⟨⟨hq, hqz⟩, not_lt_of_ge (by exact_mod_cast hpq : (p : ℝ) ≤ (q : ℝ))⟩
  have hpartition :
      (∏ q ∈ B, (1 - S.nu q)) =
        (∏ q ∈ A, (1 - S.nu q)) * (∏ q ∈ C, (1 - S.nu q)) := by
    rw [← hA, ← hC]
    exact (Finset.prod_filter_mul_prod_filter_not B (fun q : ℕ => (q : ℝ) < (p : ℝ))
      (fun q => 1 - S.nu q)).symm
  have hAne : (∏ q ∈ A, (1 - S.nu q)) ≠ 0 :=
    (suzukiVProduct_pos S (p : ℝ)).ne'
  unfold suzukiVProduct
  change (∏ q ∈ A, (1 - S.nu q)) / (∏ q ∈ B, (1 - S.nu q)) =
    ∏ q ∈ C, (1 - S.nu q)⁻¹
  rw [Finset.prod_inv_distrib, hpartition, div_mul_eq_div_div, div_self hAne, one_div]
end SuzukiLemma144KappaOne
end MathlibNt.SieveTheory.SwitchingPrinciple
end

section
open scoped Classical BigOperators Interval
open Finset MeasureTheory Set
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem suzukiVProduct_natCeil_eq :
    let suzukiVProduct (S : BoundingSieve) (z : ℝ) := ∏ p ∈ S.prodPrimes.primeFactors.filter (fun p : ℕ => (p:ℝ)<z), (1-S.nu p)
    ∀ (S : BoundingSieve) {x : ℝ} {z : ℕ} (hz : z = ⌈x⌉₊),
    suzukiVProduct S (z : ℝ) = suzukiVProduct S x := by
  intro suzukiVProduct S x z hz
  exact SwitchingPrinciple.suzukiVProduct_natCeil_eq S hz
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
theorem suzukiVProduct_natCeil_eq_power :
    let suzukiVProduct (S : BoundingSieve) (z : ℝ) := ∏ p ∈ S.prodPrimes.primeFactors.filter (fun p : ℕ => (p:ℝ)<z), (1-S.nu p)
    ∀ (S : BoundingSieve) {x : ℝ} {z : ℕ} (hx : 0 < x) (hz : z = ⌈x⌉₊),
    suzukiVProduct S (z : ℝ) = suzukiVProduct S x := by
  intro suzukiVProduct S x z hx hz
  classical
  unfold suzukiVProduct
  congr 1
  ext p
  simp only [mem_filter]
  rw [Nat.cast_lt, nat_lt_natCeil_iff_lt_real hx hz]
end MathlibNt.SieveTheory
end

section
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
theorem sourceSigma_rpow_le_cubeRoot :
    let sourceSigma (D d : ℝ) := (Real.log D)^(1/d)*Real.log (Real.log (27*D))
    ∀ {D d : ℝ} (hD : 1 ≤ D) (hσ : 3 ≤ sourceSigma D d),
    D ^ (1 / sourceSigma D d) ≤ D ^ (1 / 3 : ℝ) := by
  intro sourceSigma D d hD hσ
  have hσpos : 0 < sourceSigma D d := lt_of_lt_of_le (by norm_num) hσ
  have hexp : 1 / sourceSigma D d ≤ 1 / (3 : ℝ) := by
    exact one_div_le_one_div_of_le (by norm_num) hσ
  exact Real.rpow_le_rpow_of_exponent_le hD hexp
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end

section
open scoped Classical BigOperators Interval
open Finset MeasureTheory Set
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem suzukiVProduct_natCeil_real_eq :
    let suzukiVProduct (S : BoundingSieve) (z : ℝ) := ∏ p ∈ S.prodPrimes.primeFactors.filter (fun p : ℕ => (p:ℝ)<z), (1-S.nu p)
    ∀ (S : BoundingSieve) {x : ℝ} {z : ℕ} (hz : z = ⌈x⌉₊),
    suzukiVProduct S (z : ℝ) = suzukiVProduct S x := by
  intro suzukiVProduct S x z hz
  exact suzukiVProduct_natCeil_eq S hz
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
open SuzukiFiniteContinuousLayers
theorem roundedBaseOne_V_natCeil_eq_real :
    let suzukiVProduct (S : BoundingSieve) (z : ℝ) := ∏ p ∈ S.prodPrimes.primeFactors.filter (fun p : ℕ => (p:ℝ)<z), (1-S.nu p)
    ∀ (S : BoundingSieve) {x : ℝ} {z : ℕ} (hz : z = ⌈x⌉₊),
    suzukiVProduct S (z : ℝ) = suzukiVProduct S x := by
  intro suzukiVProduct S x z hz
  exact SwitchingPrinciple.suzukiVProduct_natCeil_eq S hz
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem suzukiVProduct_mono_antitone :
    let suzukiVProduct (S : BoundingSieve) (z : ℝ) := ∏ p ∈ S.prodPrimes.primeFactors.filter (fun p : ℕ => (p:ℝ)<z), (1-S.nu p)
    ∀ (S : BoundingSieve) {x y : ℝ} (hxy : x ≤ y),
    suzukiVProduct S y ≤ suzukiVProduct S x := by
  intro suzukiVProduct S x y hxy
  classical
  unfold suzukiVProduct
  simp only [Finset.prod_filter]
  apply Finset.prod_le_prod
  · intro p hp
    split_ifs
    · have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hp).2.1
      exact sub_nonneg.mpr (S.nu_lt_one_of_prime p hpprime hpdiv).le
    · norm_num
  · intro p hp
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hp).2.1
    by_cases hpy : (p : ℝ) < y
    · by_cases hpx : (p : ℝ) < x
      · simp [hpy, hpx]
      · simp [hpy, hpx]
        exact (S.nu_pos_of_prime p hpprime hpdiv).le
    · have hnpx : ¬ (p : ℝ) < x := fun hpx => hpy (hpx.trans_le hxy)
      simp [hpy, hnpx]
theorem log_rpow_one_div_sourceSigma :
    let sourceSigma (D d : ℝ) := (Real.log D)^(1/d)*Real.log (Real.log (27*D))
    ∀ {D d : ℝ} (hD : 0 < D),
    Real.log (D ^ (1 / sourceSigma D d)) =
      Real.log D / sourceSigma D d := by
  intro sourceSigma D d hD
  rw [Real.log_rpow hD]
  ring
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem caseI_inheritedCoordinate_gt :
    let inheritedCoordinate (D p : ℕ) := Real.log (D:ℝ)/Real.log (p:ℝ)-1
    ∀ {D p : ℕ} {s : ℝ} (hp : 2 ≤ p) (hD : 1 < D) (hs : 0 < s) (hupper : (p : ℝ) < (D : ℝ) ^ (1 / s)),
    s - 1 < inheritedCoordinate D p := by
  intro inheritedCoordinate D p s hp hD hs hupper
  have hpR : (0 : ℝ) < (p : ℝ) := by positivity
  have hDR : (0 : ℝ) < (D : ℝ) := by positivity
  have hlogp : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have hloglt := Real.strictMonoOn_log (show (p : ℝ) ∈ Set.Ioi 0 by exact hpR)
    (show (D : ℝ) ^ (1 / s) ∈ Set.Ioi 0 by exact Real.rpow_pos_of_pos hDR _)
    hupper
  rw [Real.log_rpow hDR] at hloglt
  unfold inheritedCoordinate
  have hsne : s ≠ 0 := ne_of_gt hs
  have : s < Real.log (D : ℝ) / Real.log (p : ℝ) := by
    rw [lt_div_iff₀ hlogp]
    field_simp [hsne] at hloglt ⊢
    nlinarith
  linarith
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem caseII_raw_inherited_gt_two :
    let inheritedCoordinate (D p : ℕ) := Real.log (D:ℝ)/Real.log (p:ℝ)-1
    ∀ {D p : ℕ} (hp : 2 ≤ p) (hD : 1 < D) (hupper : (p : ℝ) < (D : ℝ) ^ (1 / (3 : ℝ))),
    2 < inheritedCoordinate D p := by
  intro inheritedCoordinate D p hp hD hupper
  have hpR : (0 : ℝ) < (p : ℝ) := by positivity
  have hDR : (0 : ℝ) < (D : ℝ) := by positivity
  have hlogp : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have hloglt := Real.strictMonoOn_log (show (p : ℝ) ∈ Set.Ioi 0 by exact hpR)
    (show (D : ℝ) ^ (1 / (3 : ℝ)) ∈ Set.Ioi 0 by
      exact Real.rpow_pos_of_pos hDR _)
    hupper
  rw [Real.log_rpow hDR] at hloglt
  unfold inheritedCoordinate
  rw [lt_sub_iff_add_lt, lt_div_iff₀ hlogp]
  norm_num [one_div] at hloglt ⊢
  nlinarith
end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem suzukiVProduct_nonneg :
    let suzukiVProduct (S : BoundingSieve) (z : ℝ) := ∏ p ∈ S.prodPrimes.primeFactors.filter (fun p : ℕ => (p:ℝ)<z), (1-S.nu p)
    ∀ (S : BoundingSieve) (x : ℝ),
    0 ≤ suzukiVProduct S x := by
  intro suzukiVProduct S x
  exact (suzukiVProduct_pos S x).le
end MathlibNt.SieveTheory
end
end

section
open Filter Finset Real
open scoped BigOperators Classical Topology

set_option maxHeartbeats 12000000 in
theorem OMA.H2SieveRowComparisonPackaged
    (truncateRows :
      let one (Q : ℝ) (w : ArithmeticFunction ℂ) := (∀ n : ℕ,Q<n→w n=0) ∧ ∀ n,‖w n‖≤1
      let wf Q w := one Q w ∧ ∀ A B : ℝ,1≤A→1≤B→Q=A*B→∃ f g,one A f ∧ one B g ∧ w=f*g
      ∀ (P H D : ℕ) (Q E A B : ℝ) (s : Finset ℕ) (Δ : ℕ→ℂ),
        Squarefree P→0<H→H≤D→0≤A→0≤B→(∀ d∈s,0<d ∧ d≤D)→
        (∀ w,wf Q w→‖∑ d∈s,w d*Δ d‖≤E)→(∀ n : ℕ,1≤n→n≤D→‖Δ n‖≤A/(n:ℝ)+B)→
        ∀ w,wf Q w→‖∑ d∈s,(w d*Δ d)*(if d∣P then (1:ℂ) else 0)‖≤
          (∑ b∈Icc 1 H,if Squarefree b then (3:ℝ)^b.primeFactors.card else 0)*E+
          (A*(1+log (D:ℝ))+B*(D:ℝ))/(H:ℝ)) :
  let primes (x : ℝ) := (Icc 1 ⌊2*x⌋₊).filter (fun p : ℕ => x<(p:ℝ) ∧ p.Prime)
  let B (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
  let f (t : ℕ × ℕ × ℕ) := t.1*t.2.1*t.2.2
  let ps (z : ℝ) := (range (⌊z⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ 2<p ∧ (p:ℝ)<z)
  let P (z : ℝ) := ∏ p ∈ ps z, p
  let mods (Q : ℝ) := (Icc 1 ⌊Q⌋₊).filter (fun d : ℕ => d.Coprime 2)
  let one (Q : ℝ) (w : ArithmeticFunction ℂ) := (∀ n : ℕ, Q<n → w n=0) ∧ ∀ n : ℕ, ‖w n‖≤1
  let wf (Q : ℝ) (w : ArithmeticFunction ℂ) := one Q w ∧ ∀ A D : ℝ, 1≤A → 1≤D → Q=A*D →
    ∃ g h : ArithmeticFunction ℂ, one A g ∧ one D h ∧ w=g*h
  let row (Y a b c Q : ℝ) (u : ArithmeticFunction ℂ) := ∑ d ∈ mods Q,
    (if d ∣ P (sqrt Q) then (u d).re else 0) *
    ((((B Y a b c).filter (fun t => f t%d=2%d)).card:ℝ) - ((B Y a b c).card:ℝ)/d.totient)
  let angles (a b c : ℝ) := 9/100≤a ∧ a≤21/100 ∧ 39/100≤b ∧ 39/100≤c ∧ a+b+c=1
  let e (Y a b c : ℝ) (d : ℕ) : ℂ :=
    (((B Y a b c).filter (fun t => f t%d=2%d)).card:ℂ) -
    (((B Y a b c).filter (fun t => (f t).Coprime d)).card:ℂ)/(d.totient:ℂ)
  ∀ C : ℝ, 0≤C → ∃ A : ℝ, 0≤A ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, angles a b c →
    let Q := Y^(541/1000:ℝ)
    (∀ v : ArithmeticFunction ℂ, wf Q v → ‖∑ d ∈ mods Q, v d*e Y a b c d‖ ≤ C*Y/(log Y)^30) →
    ∀ v : ArithmeticFunction ℂ, wf Q v → row Y a b c Q v ≤ A*Y/(log Y)^6 := by
  let OrderOneAt (Q : ℝ) (weight : ArithmeticFunction ℂ) : Prop :=
    (∀ n : ℕ, Q < n → weight n = 0) ∧ (∀ n : ℕ, ‖weight n‖ ≤ 1)
  let WellFactorableOne (Q : ℝ) (weight : ArithmeticFunction ℂ) : Prop :=
    OrderOneAt Q weight ∧ ∀ A B : ℝ, 1 ≤ A → 1 ≤ B → Q = A*B →
      ∃ f g : ArithmeticFunction ℂ, OrderOneAt A f ∧ OrderOneAt B g ∧ weight = f*g
  have squarefree_loss_bound (H : ℕ) :
      (∑ b ∈ Icc 1 H, (if Squarefree b then (3:ℝ)^b.primeFactors.card else 0)) ≤ (H:ℝ)^3 := by
    have hpoint (b : ℕ) (hb : b ∈ Icc 1 H) :
        (if Squarefree b then (3:ℝ)^b.primeFactors.card else 0) ≤ (H:ℝ)^2 := by
      have hpow : (2:ℕ)^b.primeFactors.card ≤ H := by
        calc
          _ = ∏ _p ∈ b.primeFactors, (2:ℕ) := by simp
          _ ≤ ∏ p ∈ b.primeFactors, p :=
            Finset.prod_le_prod' (fun _ hp => (Nat.mem_primeFactors.mp hp).1.two_le)
          _ ≤ b := Nat.le_of_dvd (mem_Icc.mp hb).1 (Nat.prod_primeFactors_dvd b)
          _ ≤ H := (mem_Icc.mp hb).2
      split_ifs
      · calc
          _ ≤ ((2:ℝ)^2)^b.primeFactors.card := pow_le_pow_left₀ (by norm_num) (by norm_num) _
          _ = ((2:ℝ)^b.primeFactors.card)^2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
          _ ≤ _ := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hpow) _
      · positivity
    calc
      _ ≤ ∑ _b ∈ Icc 1 H, (H:ℝ)^2 := Finset.sum_le_sum hpoint
      _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul]; ring
  let boxPrimes (u : ℝ) : Finset ℕ :=
    (Icc 1 ⌊2*u⌋₊).filter (fun p => u < (p:ℝ) ∧ p.Prime)
  let boxTriples (Y a b c : ℝ) : Finset (ℕ × ℕ × ℕ) :=
    (boxPrimes (Y^a)).product ((boxPrimes (Y^b)).product (boxPrimes (Y^c)))
  let tripleProduct (t : ℕ × ℕ × ℕ) : ℕ := t.1*t.2.1*t.2.2
  let primeBoxDiscrepancy (Y a b c : ℝ) (d : ℕ) : ℂ := by
    classical
    let triples := boxTriples Y a b c
    exact ((triples.filter (fun t => tripleProduct t % d = 2 % d)).card : ℂ) -
      ((triples.filter (fun t => (tripleProduct t).Coprime d)).card : ℂ)/(d.totient : ℂ)
  let tripleList (t : ℕ × ℕ × ℕ) : List ℕ := [t.1,t.2.1,t.2.2]
  have tripleList_injective : Function.Injective tripleList := by
    rintro ⟨a,b,c⟩ ⟨u,v,w⟩ h
    simpa [tripleList] using h
  have triple_fibre_card_le_six (s : Finset (ℕ × ℕ × ℕ))
      (hprime : ∀ t ∈ s, t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime) (m : ℕ) :
      (s.filter (fun t => tripleProduct t = m)).card ≤ 6 := by
    classical
    let u := s.filter (fun t => tripleProduct t = m)
    change u.card ≤ 6
    have hperm (t : ℕ × ℕ × ℕ) (ht : t ∈ u) : (tripleList t).Perm m.primeFactorsList := by
      obtain ⟨hs,hm⟩ := mem_filter.mp ht
      obtain ⟨ha,hb,hc⟩ := hprime t hs
      apply Nat.primeFactorsList_unique
      · simpa [tripleList,tripleProduct,mul_assoc] using hm
      · intro p hp
        simp only [tripleList,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl | rfl <;> assumption
    by_cases hu : u.Nonempty
    · obtain ⟨t,ht⟩ := hu
      have hlen : m.primeFactorsList.length = 3 := by simpa [tripleList] using (hperm t ht).length_eq.symm
      calc
        _ ≤ m.primeFactorsList.permutations.toFinset.card :=
          Finset.card_le_card_of_injOn tripleList
            (fun v hv => List.mem_toFinset.mpr (List.mem_permutations.mpr (hperm v hv)))
            tripleList_injective.injOn
        _ ≤ m.primeFactorsList.permutations.length := List.toFinset_card_le _
        _ = 6 := by rw [List.length_permutations, hlen]; decide
    · simp [Finset.not_nonempty_iff_eq_empty.mp hu]
  have triple_residue_card_le (s : Finset (ℕ × ℕ × ℕ))
      (hprime : ∀ t ∈ s, t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime)
      {L : ℕ} (hL : ∀ t ∈ s, tripleProduct t ≤ L) (d r : ℕ) :
      (s.filter (fun t => tripleProduct t % d = r % d)).card ≤ (L/d+1)*6 := by
    classical
    let u := s.filter (fun t => tripleProduct t % d = r % d)
    let f (t : ℕ × ℕ × ℕ) := tripleProduct t / d
    change u.card ≤ _
    have hmap : ∀ t ∈ u, f t ∈ range (L/d+1) := fun t ht =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hL t (mem_filter.mp ht).1)))
    by_contra! h
    have hn : (range (L/d+1)).card * 6 < u.card := by simpa using h
    obtain ⟨k,_,hk⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmap hn
    have hsub : u.filter (fun t => f t = k) ⊆ s.filter (fun t => tripleProduct t = r % d + d*k) := by
      intro t ht
      obtain ⟨htu,hk'⟩ := mem_filter.mp ht
      obtain ⟨hts,hmod⟩ := mem_filter.mp htu
      refine mem_filter.mpr ⟨hts, ?_⟩
      calc
        tripleProduct t = tripleProduct t % d + d*f t := (Nat.mod_add_div _ _).symm
        _ = _ := by rw [hmod,hk']
    exact (not_lt_of_ge ((Finset.card_le_card hsub).trans (triple_fibre_card_le_six s hprime _))) hk
  have primeBoxDiscrepancy_trivial (Y a b c : ℝ) {L : ℕ}
      (hL : ∀ t ∈ boxTriples Y a b c, tripleProduct t ≤ L) (d : ℕ) :
      ‖primeBoxDiscrepancy Y a b c d‖ ≤ (((L/d+1)*6 : ℕ):ℝ) +
        ((boxTriples Y a b c).card:ℝ)/(d.totient:ℝ) := by
    classical
    let s := boxTriples Y a b c
    have hprime (t : ℕ × ℕ × ℕ) (ht : t ∈ s) : t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime := by
      obtain ⟨h1,h23⟩ := Finset.mem_product.mp ht
      obtain ⟨h2,h3⟩ := Finset.mem_product.mp h23
      exact ⟨(mem_filter.mp h1).2.2,(mem_filter.mp h2).2.2,(mem_filter.mp h3).2.2⟩
    have hcount := triple_residue_card_le s hprime hL d 2
    have hcop := Finset.card_filter_le s (fun t => (tripleProduct t).Coprime d)
    unfold primeBoxDiscrepancy
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_div, Complex.norm_natCast]
    exact add_le_add (by exact_mod_cast hcount)
      (div_le_div_of_nonneg_right (by exact_mod_cast hcop) (Nat.cast_nonneg _))
  have boxTripleProduct_le {Y a b c : ℝ} (hY : 0 < Y) (hsum : a+b+c = 1)
      (t : ℕ × ℕ × ℕ) (ht : t ∈ boxTriples Y a b c) : (tripleProduct t : ℝ) ≤ 8*Y := by
    have hbnd {u : ℝ} (hu : 0 ≤ u) {p : ℕ} (hp : p ∈ boxPrimes u) : (p:ℝ) ≤ 2*u := by
      have hi := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      exact (by exact_mod_cast hi : (p:ℝ) ≤ (⌊2*u⌋₊:ℝ)).trans (Nat.floor_le (by positivity))
    obtain ⟨h1,h23⟩ := Finset.mem_product.mp ht
    obtain ⟨h2,h3⟩ := Finset.mem_product.mp h23
    have ha' := hbnd (Real.rpow_nonneg hY.le a) h1
    have hb' := hbnd (Real.rpow_nonneg hY.le b) h2
    have hc' := hbnd (Real.rpow_nonneg hY.le c) h3
    have he : Y^a*Y^b*Y^c = Y := by rw [← Real.rpow_add hY, ← Real.rpow_add hY, hsum, Real.rpow_one]
    unfold tripleProduct
    push_cast
    calc
      _ ≤ (2*Y^a)*(2*Y^b)*(2*Y^c) := by gcongr
      _ = 8*(Y^a*Y^b*Y^c) := by ring
      _ = _ := by rw [he]
  have primeBoxDiscrepancy_at_scale {Y a b c : ℝ} (hY : 0 < Y) (hsum : a+b+c = 1)
      {d : ℕ} (hd : 0 < d) :
      ‖primeBoxDiscrepancy Y a b c d‖ ≤ 6*(8*Y/(d:ℝ)+1) +
        ((boxTriples Y a b c).card:ℝ)/(d.totient:ℝ) := by
    let L := ⌊8*Y⌋₊
    have hL (t : ℕ × ℕ × ℕ) (ht : t ∈ boxTriples Y a b c) : tripleProduct t ≤ L :=
      Nat.le_floor (boxTripleProduct_le hY hsum t ht)
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    have hcast : ((L/d : ℕ):ℝ) ≤ 8*Y/(d:ℝ) := by
      apply (le_div_iff₀ hd').mpr
      calc
        _ ≤ (L:ℝ) := by exact_mod_cast Nat.div_mul_le_self L d
        _ ≤ _ := Nat.floor_le (by positivity)
    refine (primeBoxDiscrepancy_trivial Y a b c hL d).trans (add_le_add ?_ le_rfl)
    push_cast
    linarith
  have prime_product_ratio_bound (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
      (∏ p ∈ s, p) ≤ (s.card+1) * ∏ p ∈ s, (p-1) := by
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert p s hmax ih =>
      have hp : p ∉ s := fun h => (lt_irrefl p) (hmax p h)
      have hp2 := hs p (mem_insert_self p s)
      have hs' (q : ℕ) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
      have hcard : s.card ≤ p-2 := by
        calc
          _ ≤ (Ico 2 p).card := Finset.card_le_card (fun q h => mem_Ico.mpr ⟨hs' q h, hmax q h⟩)
          _ = _ := Nat.card_Ico 2 p
      have hfactor : p*(s.card+1) ≤ (s.card+2)*(p-1) := by
        have hpred : p-1+1 = p := by omega
        calc
          _ = (p-1)*(s.card+1)+(s.card+1) := by nth_rw 1 [← hpred]; ring
          _ ≤ (p-1)*(s.card+1)+(p-1) := Nat.add_le_add_left (by omega) _
          _ = _ := by ring
      rw [Finset.prod_insert hp, Finset.prod_insert hp, Finset.card_insert_of_notMem hp]
      calc
        _ ≤ p*((s.card+1)*∏ q ∈ s, (q-1)) := Nat.mul_le_mul_left p (ih hs')
        _ = (p*(s.card+1))*∏ q ∈ s, (q-1) := by ring
        _ ≤ ((s.card+2)*(p-1))*∏ q ∈ s, (q-1) := Nat.mul_le_mul_right _ hfactor
        _ = _ := by ring
  have le_log_mul_totient {d D : ℕ} (hd : 0 < d) (hD : d ≤ D) :
      d ≤ (Nat.log 2 D + 1)*d.totient := by
    let s := d.primeFactors
    have hp (p : ℕ) (h : p ∈ s) : 2 ≤ p := (Nat.mem_primeFactors.mp h).1.two_le
    have hpos : 0 < ∏ p ∈ s, (p-1) := Finset.prod_pos (fun p h => by have := hp p h; omega)
    have hd' : d ≤ (s.card+1)*d.totient := by
      refine Nat.le_of_mul_le_mul_right ?_ hpos
      calc
        _ = d.totient * ∏ p ∈ s, p := (Nat.totient_mul_prod_primeFactors d).symm
        _ ≤ d.totient * ((s.card+1)*∏ p ∈ s, (p-1)) := Nat.mul_le_mul_left _ (prime_product_ratio_bound s hp)
        _ = _ := by ring
    have hpow : 2^s.card ≤ D := by
      calc
        _ = ∏ _p ∈ s, 2 := by simp
        _ ≤ ∏ p ∈ s, p := Finset.prod_le_prod' hp
        _ ≤ d := Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)
        _ ≤ _ := hD
    have hk := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : D ≠ 0)).mpr hpow
    exact hd'.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hk 1))
  have primeBoxDiscrepancy_majorant {Y a b c : ℝ} (hY : 0 < Y) (hsum : a+b+c = 1)
      {d D : ℕ} (hd : 0 < d) (hD : d ≤ D) :
      ‖primeBoxDiscrepancy Y a b c d‖ ≤
        (48*Y+((boxTriples Y a b c).card:ℝ)*((Nat.log 2 D:ℝ)+1))/(d:ℝ)+6 := by
    let M : ℝ := (boxTriples Y a b c).card
    let K : ℝ := (Nat.log 2 D:ℝ)+1
    have hdn : 0 < (d:ℝ) := by exact_mod_cast hd
    have hphi : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
    have hratio : (d:ℝ) ≤ K*(d.totient:ℝ) := by dsimp only [K]; exact_mod_cast le_log_mul_totient hd hD
    have hM : 0 ≤ M := Nat.cast_nonneg _
    have hdiv : M/(d.totient:ℝ) ≤ (M*K)/(d:ℝ) := by
      apply (div_le_div_iff₀ hphi hdn).mpr
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hratio hM
    calc
      _ ≤ 6*(8*Y/(d:ℝ)+1) + M/(d.totient:ℝ) := primeBoxDiscrepancy_at_scale hY hsum hd
      _ ≤ 6*(8*Y/(d:ℝ)+1) + (M*K)/(d:ℝ) := add_le_add le_rfl hdiv
      _ = _ := by dsimp only [M,K]; ring
  have boxPrimes_card_le_twice {u : ℝ} (hu : 0 ≤ u) :
      ((boxPrimes u).card : ℝ) ≤ 2*u := by
    calc
      _ ≤ ((Finset.Icc 1 ⌊2*u⌋₊).card : ℝ) := by
        exact_mod_cast (Finset.card_filter_le (Finset.Icc 1 ⌊2*u⌋₊) _)
      _ = (⌊2*u⌋₊ : ℝ) := by simp [Nat.card_Icc]
      _ ≤ _ := Nat.floor_le (by positivity)
  have boxTriples_card_le_eight {Y a b c : ℝ} (hY : 0 < Y) (hs : a+b+c=1) :
      ((boxTriples Y a b c).card : ℝ) ≤ 8*Y := by
    have hcard₁ := Finset.card_product (boxPrimes (Y^a)) ((boxPrimes (Y^b)).product (boxPrimes (Y^c)))
    have hcard₂ := Finset.card_product (boxPrimes (Y^b)) (boxPrimes (Y^c))
    change (boxTriples Y a b c).card = _ at hcard₁
    change ((boxPrimes (Y^b)).product (boxPrimes (Y^c))).card = _ at hcard₂
    rw [hcard₂] at hcard₁
    rw [hcard₁, Nat.cast_mul, Nat.cast_mul]
    calc
      _ ≤ (2*Y^a)*((2*Y^b)*(2*Y^c)) := by
        gcongr
        · exact boxPrimes_card_le_twice (Real.rpow_nonneg hY.le _)
        · exact boxPrimes_card_le_twice (Real.rpow_nonneg hY.le _)
        · exact boxPrimes_card_le_twice (Real.rpow_nonneg hY.le _)
      _ = 8*Y := by
        calc
          _ = 8*(Y^a*Y^b*Y^c) := by ring
          _ = _ := by rw [← Real.rpow_add hY,← Real.rpow_add hY,hs,Real.rpow_one]
  have logarithmic_cutoff_bounds {t : ℝ} (ht : 2 ≤ t) :
      0 < ⌊t^8⌋₊ ∧ (⌊t^8⌋₊ : ℝ) ≤ t^8 ∧ t^8/2 ≤ (⌊t^8⌋₊ : ℝ) := by
    have ht0 : 0 < t := by linarith
    have hpow : (2:ℝ) ≤ t^8 := by
      calc (2:ℝ) ≤ 2^8 := by norm_num
           _ ≤ t^8 := pow_le_pow_left₀ (by norm_num) ht _
    have hlo := Nat.lt_floor_add_one (t^8)
    have hh : t^8/2 ≤ (⌊t^8⌋₊ : ℝ) := by linarith
    refine ⟨?_,Nat.floor_le (pow_nonneg ht0.le _),hh⟩
    have hp : (0:ℝ) < (⌊t^8⌋₊ : ℝ) := (by positivity : 0 < t^8/2).trans_le hh
    exact_mod_cast hp
  have logarithmic_cutoff_le_level {θ : ℝ} (hθ : 0 < θ) :
      ∀ᶠ Y : ℝ in atTop, ⌊(log Y)^8⌋₊ ≤ ⌊Y^θ⌋₊ := by
    have h := (isLittleO_log_rpow_rpow_atTop ((8:ℕ):ℝ) hθ).bound (by norm_num : (0:ℝ)<1)
    filter_upwards [h,eventually_ge_atTop (1:ℝ)] with Y hh hY
    apply Nat.floor_mono
    have hh' : |(log Y)^8| ≤ Y^θ := by
      simpa only [Real.rpow_natCast,Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Y) θ),one_mul] using hh
    exact (le_abs_self _).trans hh'
  have square_error_log_budget {Y B M C : ℝ} {D : ℕ}
      (hY : 1 ≤ Y) (ht : 2 ≤ log Y) (hB : 0 ≤ B) (hM : 0 ≤ M) (hC : 0 ≤ C)
      (hMB : M ≤ B*Y) (hD1 : 1 ≤ D) (hDY : (D:ℝ) ≤ Y) :
      let H := ⌊(log Y)^8⌋₊
      (∑ k ∈ Icc 1 H, (if Squarefree k then (3:ℝ)^k.primeFactors.card else 0)) *
          (C*Y/(log Y)^30) +
        ((48*Y+M*((Nat.log 2 D:ℝ)+1))*(1+log (D:ℝ))+6*(D:ℝ))/(H:ℝ)
        ≤ (C+204+4*B*(1/log 2+1))*Y/(log Y)^6 := by
    let t := log Y
    let k : ℝ := 1/log 2+1
    let H := ⌊t^8⌋₊
    have ht2 : 2 ≤ t := ht
    have ht0 : 0 < t := by linarith
    have ht1 : 1 ≤ t := by linarith
    have hY0 : 0 < Y := by linarith
    have hL : 0 < log (2:ℝ) := Real.log_pos (by norm_num)
    have hk : 0 < k := by dsimp [k]; positivity
    obtain ⟨hH,hHup,hHlo⟩ := logarithmic_cutoff_bounds ht2
    change 0 < H at hH
    change (H:ℝ) ≤ t^8 at hHup
    change t^8/2 ≤ (H:ℝ) at hHlo
    have hH0 : (0:ℝ) < H := by exact_mod_cast hH
    have hD0 : (0:ℝ) < D := by exact_mod_cast hD1
    have hlogD : log (D:ℝ) ≤ t := Real.log_le_log hD0 hDY
    have hlogD0 : 0 ≤ log (D:ℝ) := Real.log_nonneg (by exact_mod_cast hD1)
    have hnatlog : (Nat.log 2 D:ℝ)+1 ≤ k*t := by
      have hn := Real.natLog_le_logb D 2
      rw [Real.logb] at hn
      have hd := div_le_div_of_nonneg_right hlogD hL.le
      calc
        _ ≤ t/log 2+1 := by linarith [hn.trans hd]
        _ ≤ t/log 2+t := by linarith
        _ = _ := by dsimp [k]; ring
    have hlogplus : 1+log (D:ℝ) ≤ 2*t := by linarith
    have hsum : (∑ k ∈ Icc 1 H, (if Squarefree k then (3:ℝ)^k.primeFactors.card else 0))
        ≤ t^24 := by
      calc
        _ ≤ (H:ℝ)^3 := squarefree_loss_bound H
        _ ≤ (t^8)^3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hHup _
        _ = _ := by ring
    have hsmall :
        (∑ k ∈ Icc 1 H, (if Squarefree k then (3:ℝ)^k.primeFactors.card else 0)) *
          (C*Y/t^30) ≤ C*Y/t^6 := by
      calc
        _ ≤ t^24*(C*Y/t^30) := mul_le_mul_of_nonneg_right hsum (by positivity)
        _ = _ := by field_simp [ht0.ne'] <;> ring
    have hnum :
        (48*Y+M*((Nat.log 2 D:ℝ)+1))*(1+log (D:ℝ))+6*(D:ℝ)
        ≤ (102+2*B*k)*Y*t^2 := by
      calc
        _ ≤ (48*Y+B*Y*(k*t))*(2*t)+6*Y := by gcongr
        _ = 96*Y*t + 2*B*k*Y*t^2 + 6*Y := by ring
        _ ≤ 96*Y*t^2 + 2*B*k*Y*t^2 + 6*Y*t^2 := by
          have h1 : t ≤ t^2 := by
            simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right ht1 ht0.le
          have h2 : (1:ℝ) ≤ t^2 := ht1.trans h1
          exact add_le_add
            (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 96*Y)) le_rfl)
            (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 6*Y))
        _ = _ := by ring
    have htail :
        ((48*Y+M*((Nat.log 2 D:ℝ)+1))*(1+log (D:ℝ))+6*(D:ℝ))/(H:ℝ)
        ≤ (204+4*B*k)*Y/t^6 := by
      calc
        _ ≤ ((102+2*B*k)*Y*t^2)/(H:ℝ) := div_le_div_of_nonneg_right hnum hH0.le
        _ ≤ ((102+2*B*k)*Y*t^2)/(t^8/2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hHlo
        _ = _ := by field_simp [ht0.ne'] <;> ring
    change _ ≤ (C+204+4*B*k)*Y/t^6
    calc
      _ ≤ C*Y/t^6 + (204+4*B*k)*Y/t^6 := add_le_add hsmall htail
      _ = _ := by ring
  have reciprocal_multiples_bound (s : Finset ℕ) {D q : ℕ} (hq : 0 < q)
      (hs : ∀ d ∈ s, 0 < d ∧ d ≤ D) :
      (∑ d ∈ s, if q ∣ d then (d : ℝ)⁻¹ else 0) ≤ (1 + log (D : ℝ)) / q := by
    classical
    let I := Icc 1 D
    let T := I.image (q * ·)
    have hsub : s.filter (q ∣ ·) ⊆ T := by
      intro d hd
      obtain ⟨hds, m, rfl⟩ := mem_filter.mp hd
      have hm : 0 < m := by
        have hh := (hs (q*m) hds).1
        exact Nat.pos_of_ne_zero (by rintro rfl; simp at hh)
      have hmle : m ≤ q*m := by
        simpa only [one_mul] using Nat.mul_le_mul_right m (show 1 ≤ q from hq)
      exact mem_image.mpr ⟨m, mem_Icc.mpr ⟨hm, hmle.trans (hs _ hds).2⟩, rfl⟩
    have hharm : (∑ m ∈ I, (m : ℝ)⁻¹) ≤ 1 + log (D : ℝ) := by
      simpa only [I, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        using harmonic_le_one_add_log D
    rw [← Finset.sum_filter]
    calc
      _ ≤ ∑ d ∈ T, (d : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
      _ = ∑ m ∈ I, ((q*m : ℕ) : ℝ)⁻¹ :=
        Finset.sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hq he)
      _ = (∑ m ∈ I, (m : ℝ)⁻¹) / q := by
        simp only [Nat.cast_mul, mul_inv_rev, div_eq_mul_inv, Finset.sum_mul]
      _ ≤ _ := div_le_div_of_nonneg_right hharm (Nat.cast_nonneg q)
  have reciprocal_totient_multiples_bound (s : Finset ℕ) {D q : ℕ} (hq : 0 < q)
      (hs : ∀ d ∈ s, 0 < d ∧ d ≤ D) :
      (∑ d ∈ s, if q ∣ d then ((d.totient : ℝ)⁻¹) else 0) ≤
        ((Nat.log 2 D : ℝ) + 1) * (1 + log (D : ℝ)) / q := by
    let K : ℝ := (Nat.log 2 D : ℝ) + 1
    have hK : 0 ≤ K := by dsimp [K]; positivity
    calc
      _ ≤ ∑ d ∈ s, K * (if q ∣ d then (d : ℝ)⁻¹ else 0) := by
        apply Finset.sum_le_sum
        intro d hd
        split_ifs with hqd
        · have hpriv := le_log_mul_totient (hs d hd).1 (hs d hd).2
          have hden : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (hs d hd).1
          have hd' : 0 < (d : ℝ) := by exact_mod_cast (hs d hd).1
          have hratio : (d : ℝ) ≤ K * d.totient := by dsimp [K]; exact_mod_cast hpriv
          rw [← div_eq_mul_inv, le_div_iff₀ hd', inv_mul_eq_div, div_le_iff₀ hden]
          exact hratio
        · simp
      _ = K * ∑ d ∈ s, (if q ∣ d then (d : ℝ)⁻¹ else 0) := (Finset.mul_sum ..).symm
      _ ≤ K * ((1 + log (D : ℝ)) / q) :=
        mul_le_mul_of_nonneg_left (reciprocal_multiples_bound s hq hs) hK
      _ = _ := by ring
  have triple_coprime_loss (s : Finset ℕ) {D : ℕ}
      (hs : ∀ d ∈ s, 0 < d ∧ d ≤ D) (t : ℕ × ℕ × ℕ)
      (hp : t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime) :
      (∑ d ∈ s, if (tripleProduct t).Coprime d then 0 else ((d.totient : ℝ)⁻¹)) ≤
        ((Nat.log 2 D : ℝ) + 1) * (1 + log (D : ℝ)) *
          ((t.1 : ℝ)⁻¹ + (t.2.1 : ℝ)⁻¹ + (t.2.2 : ℝ)⁻¹) := by
    have h (d : ℕ) : (tripleProduct t).Coprime d ↔
        ¬ t.1 ∣ d ∧ ¬ t.2.1 ∣ d ∧ ¬ t.2.2 ∣ d := by
      simp only [tripleProduct, Nat.coprime_mul_iff_left, hp.1.coprime_iff_not_dvd,
        hp.2.1.coprime_iff_not_dvd, hp.2.2.coprime_iff_not_dvd, and_assoc]
    let f (q d : ℕ) : ℝ := if q ∣ d then (d.totient : ℝ)⁻¹ else 0
    calc
      _ ≤ ∑ d ∈ s, (f t.1 d + f t.2.1 d + f t.2.2 d) := by
        apply Finset.sum_le_sum
        intro d _
        have hd : 0 ≤ (d.totient : ℝ)⁻¹ := by positivity
        simp only [h, f]
        by_cases h₁ : t.1 ∣ d <;> by_cases h₂ : t.2.1 ∣ d <;> by_cases h₃ : t.2.2 ∣ d <;>
          simp [h₁, h₂, h₃]
      _ = (∑ d ∈ s, f t.1 d) + (∑ d ∈ s, f t.2.1 d) + (∑ d ∈ s, f t.2.2 d) := by
        simp only [Finset.sum_add_distrib]
      _ ≤ _ := by
        have h₁ := reciprocal_totient_multiples_bound s hp.1.pos hs
        have h₂ := reciprocal_totient_multiples_bound s hp.2.1.pos hs
        have h₃ := reciprocal_totient_multiples_bound s hp.2.2.pos hs
        change _ + _ + _ ≤ _
        convert add_le_add (add_le_add h₁ h₂) h₃ using 1 <;> try rfl
        ring
  let maskedSieveWeight (P : ℕ) (w : ArithmeticFunction ℂ) (d : ℕ) : ℝ :=
    if d ∣ P then (w d).re else 0
  let residueBoxCount (Y a b c : ℝ) (d : ℕ) : ℝ :=
    ((boxTriples Y a b c).filter (fun t => tripleProduct t % d = 2 % d)).card
  let coprimeBoxCount (Y a b c : ℝ) (d : ℕ) : ℝ :=
    ((boxTriples Y a b c).filter (fun t => (tripleProduct t).Coprime d)).card
  have signed_box_row (Y a b c : ℝ) (s : Finset ℕ) (P : ℕ) (w : ArithmeticFunction ℂ) :
      (∑ d ∈ s, (w d * primeBoxDiscrepancy Y a b c d) * (if d ∣ P then (1:ℂ) else 0)).re =
        ∑ d ∈ s, maskedSieveWeight P w d *
          (residueBoxCount Y a b c d - coprimeBoxCount Y a b c d / d.totient) := by
    classical
    have he (d : ℕ) : primeBoxDiscrepancy Y a b c d =
        ((residueBoxCount Y a b c d - coprimeBoxCount Y a b c d / d.totient : ℝ) : ℂ) := by
      simp [primeBoxDiscrepancy, residueBoxCount, coprimeBoxCount]
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hd : d ∣ P <;> simp [maskedSieveWeight, hd, he]
  have box_coprime_loss (Y a b c U : ℝ) {D : ℕ} (s : Finset ℕ) (hD : 0 < D)
      (hs : ∀ d ∈ s, 0 < d ∧ d ≤ D) (hU : 0 < U)
      (ha : U ≤ Y^a) (hb : U ≤ Y^b) (hc : U ≤ Y^c) :
      (∑ d ∈ s, (((boxTriples Y a b c).card : ℝ) - coprimeBoxCount Y a b c d) / d.totient) ≤
        ((boxTriples Y a b c).card : ℝ) *
          (((Nat.log 2 D : ℝ) + 1) * (1 + log (D : ℝ)) * (3 / U)) := by
    classical
    let B := boxTriples Y a b c
    let K : ℝ := ((Nat.log 2 D : ℝ) + 1) * (1 + log (D : ℝ))
    have hlog : 0 ≤ log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD)
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hdiff (d : ℕ) : (B.card : ℝ) - coprimeBoxCount Y a b c d =
        ∑ t ∈ B, (if (tripleProduct t).Coprime d then (0 : ℝ) else 1) := by
      rw [sub_eq_iff_eq_add]
      change _ = _ + (((B.filter (fun t => (tripleProduct t).Coprime d)).card : ℕ) : ℝ)
      have hid : (((B.filter (fun t => (tripleProduct t).Coprime d)).card : ℕ) : ℝ) =
          ∑ t ∈ B, (if (tripleProduct t).Coprime d then (1:ℝ) else 0) :=
        (Finset.sum_boole _ _).symm
      rw [hid, ← Finset.sum_add_distrib]
      calc
        _ = ∑ _t ∈ B, (1:ℝ) := by simp
        _ = _ := by
          apply Finset.sum_congr rfl
          intro t _
          change (1 : ℝ) = (if (tripleProduct t).Coprime d then 0 else 1) +
            (if (tripleProduct t).Coprime d then 1 else 0)
          split_ifs <;> norm_num
    change (∑ d ∈ s, ((B.card : ℝ) - coprimeBoxCount Y a b c d) / d.totient) ≤
      (B.card : ℝ) * (K * (3 / U))
    calc
      _ = ∑ t ∈ B, ∑ d ∈ s,
        (if (tripleProduct t).Coprime d then 0 else (d.totient : ℝ)⁻¹) := by
          simp_rw [hdiff, div_eq_mul_inv, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro t _
          apply Finset.sum_congr rfl
          intro d _
          by_cases h : (tripleProduct t).Coprime d <;> simp [h]
      _ ≤ ∑ _t ∈ B, K * (3 / U) := by
        apply Finset.sum_le_sum
        intro t ht
        obtain ⟨h1, h23⟩ := Finset.mem_product.mp ht
        obtain ⟨h2, h3⟩ := Finset.mem_product.mp h23
        have ht1 := (Finset.mem_filter.mp h1).2
        have ht2 := (Finset.mem_filter.mp h2).2
        have ht3 := (Finset.mem_filter.mp h3).2
        refine (triple_coprime_loss s hs t ⟨ht1.2, ht2.2, ht3.2⟩).trans ?_
        apply mul_le_mul_of_nonneg_left _ hK
        have e1 := one_div_le_one_div_of_le hU (ha.trans ht1.1.le)
        have e2 := one_div_le_one_div_of_le hU (hb.trans ht2.1.le)
        have e3 := one_div_le_one_div_of_le hU (hc.trans ht3.1.le)
        simp only [one_div] at e1 e2 e3
        rw [div_eq_mul_inv]
        linarith
      _ = _ := by simp [nsmul_eq_mul]
  have total_box_row_le (Y a b c : ℝ) (s : Finset ℕ) (P : ℕ) (w : ArithmeticFunction ℂ)
      (hw : ∀ d, ‖w d‖ ≤ 1) :
      (∑ d ∈ s, maskedSieveWeight P w d *
        (residueBoxCount Y a b c d - ((boxTriples Y a b c).card : ℝ) / d.totient)) ≤
      ‖∑ d ∈ s, (w d * primeBoxDiscrepancy Y a b c d) * (if d ∣ P then (1:ℂ) else 0)‖ +
      ∑ d ∈ s, (((boxTriples Y a b c).card : ℝ) - coprimeBoxCount Y a b c d) / d.totient := by
    let M : ℝ := (boxTriples Y a b c).card
    let Z := ∑ d ∈ s, (w d * primeBoxDiscrepancy Y a b c d) * (if d ∣ P then (1:ℂ) else 0)
    calc
      _ = Z.re + ∑ d ∈ s, (-maskedSieveWeight P w d) *
          ((M - coprimeBoxCount Y a b c d) / d.totient) := by
        dsimp only [Z]
        rw [signed_box_row, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro d _
        dsimp only [M]
        ring
      _ ≤ _ := by
        apply add_le_add (Complex.re_le_norm Z)
        apply Finset.sum_le_sum
        intro d _
        have hmass : coprimeBoxCount Y a b c d ≤ M := by
          dsimp [coprimeBoxCount, M]
          exact_mod_cast Finset.card_filter_le (boxTriples Y a b c) (fun t => (tripleProduct t).Coprime d)
        have hden : 0 ≤ (M - coprimeBoxCount Y a b c d) / d.totient :=
          div_nonneg (sub_nonneg.mpr hmass) (Nat.cast_nonneg _)
        have hcoeff : -maskedSieveWeight P w d ≤ 1 := by
          by_cases hd : d ∣ P
          · simpa [maskedSieveWeight, hd] using
              (Complex.re_le_norm (-(w d))).trans (by simpa using hw d)
          · simp [maskedSieveWeight, hd]
        exact mul_le_of_le_one_left hden hcoeff
  let squareSieveRowError (D H : ℕ) (Y M E : ℝ) : ℝ :=
    (∑ k ∈ Icc 1 H, (if Squarefree k then (3:ℝ)^k.primeFactors.card else 0)) * E +
    ((48*Y+M*((Nat.log 2 D : ℝ)+1))*(1+log (D:ℝ))+6*(D:ℝ))/(H:ℝ)
  let oddSievePrimes (z : ℝ) : Finset ℕ :=
    (Finset.range (⌊z⌋₊ + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ (p:ℝ) < z)
  have mem_oddSievePrimes {z : ℝ} {p : ℕ} :
      p ∈ oddSievePrimes z ↔ p.Prime ∧ 2 < p ∧ (p:ℝ) < z := by
    constructor
    · exact fun hp => (Finset.mem_filter.mp hp).2
    · intro hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hp.2.2.le)), hp⟩
  let oddSieveProduct (z : ℝ) : ℕ := ∏ p ∈ oddSievePrimes z, p
  have odd_sieve_product_properties (z : ℝ) :
      Squarefree (oddSieveProduct z) ∧ (oddSieveProduct z).Coprime 2 ∧
        (oddSieveProduct z).primeFactors = oddSievePrimes z := by
    have hprime (p : ℕ) (hp : p ∈ oddSievePrimes z) := (mem_oddSievePrimes.mp hp).1
    constructor
    · refine Finset.squarefree_prod_of_pairwise_isCoprime (fun _ hp _ hq hpq => ?_)
        (fun p hp => (hprime p hp).squarefree)
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hprime _ hp) (hprime _ hq)).mpr hpq)
    · constructor
      · apply Nat.coprime_prod_left_iff.mpr
        intro p hp
        have hmeta := mem_oddSievePrimes.mp hp
        exact (Nat.coprime_primes hmeta.1 Nat.prime_two).mpr (ne_of_gt hmeta.2.1)
      · exact Nat.primeFactors_prod hprime
  have coprime_loss_log_saving {η θ ε : ℝ} (hη : 0 < η) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
      (hε : 0 < ε) (A : ℕ) :
      ∀ᶠ Y : ℝ in atTop,
        let D := ⌊Y^θ⌋₊
        ((Nat.log 2 D : ℝ) + 1) * (1 + log (D:ℝ)) * (3 / Y^η) ≤ ε / (log Y)^A := by
    let K : ℝ := 1/log 2 + 1
    have hL2 : 0 < log (2:ℝ) := Real.log_pos (by norm_num)
    have hK : 0 < K := by dsimp [K]; positivity
    have hδ : 0 < ε/(6*K) := by positivity
    have hs := (isLittleO_log_rpow_rpow_atTop ((A+2:ℕ):ℝ) hη).bound hδ
    filter_upwards [hs, Real.tendsto_log_atTop.eventually_ge_atTop 1,
      eventually_ge_atTop (1:ℝ)] with Y hsmall hlog hY1
    dsimp only
    let D := ⌊Y^θ⌋₊
    have hY0 := zero_lt_one.trans_le hY1
    have hYη := Real.rpow_pos_of_pos hY0 η
    have hD1 : 1 ≤ D := Nat.le_floor (by simpa using Real.one_le_rpow hY1 hθ)
    have hDle : (D:ℝ) ≤ Y := (Nat.floor_le (Real.rpow_nonneg hY0.le θ)).trans
      (by simpa using Real.rpow_le_rpow_of_exponent_le hY1 hθ')
    have hlogD := Real.log_le_log (by exact_mod_cast hD1 : 0 < (D:ℝ)) hDle
    have hKbound : (Nat.log 2 D : ℝ) + 1 ≤ K * log Y := by
      have hn := Real.natLog_le_logb D 2
      rw [Real.logb] at hn
      have hd := div_le_div_of_nonneg_right hlogD hL2.le
      calc
        _ ≤ log Y / log 2 + 1 := by linarith [hn.trans hd]
        _ ≤ log Y / log 2 + log Y := by linarith
        _ = _ := by dsimp [K]; ring
    have h1 : 0 ≤ 1 + log (D:ℝ) := by positivity
    have hlog0 : 0 < log Y := zero_lt_one.trans_le hlog
    have hlog' : 1 + log (D:ℝ) ≤ 2 * log Y := by linarith
    have hs' : (log Y)^(A+2) ≤ ε/(6*K)*Y^η := by
      simpa only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlog0.le _),
        abs_of_nonneg hYη.le] using hsmall
    calc
      _ ≤ (K*log Y)*(2*log Y)*(3/Y^η) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hKbound hlog' h1 (mul_nonneg hK.le hlog0.le)) (by positivity)
      _ ≤ _ := by
        apply (le_div_iff₀ (pow_pos hlog0 A)).mpr
        calc
          _ = (6*K*(log Y)^(A+2))/Y^η := by rw [pow_add, pow_two]; ring
          _ ≤ ε := by
            apply (div_le_iff₀ hYη).mpr
            calc
              _ ≤ 6*K*(ε/(6*K)*Y^η) := mul_le_mul_of_nonneg_left hs' (by positivity)
              _ = _ := by field_simp
  have box_row_error_log_six {η θ C : ℝ} (hη : 0 < η) (hθ : 0 < θ)
      (hθ1 : θ ≤ 1) (hC : 0 ≤ C) :
      ∀ᶠ Y : ℝ in atTop,
        let D := ⌊Y^θ⌋₊
        let H := ⌊(log Y)^8⌋₊
        0 < H ∧ H ≤ D ∧ ∀ a b c : ℝ, a+b+c=1 →
          let M : ℝ := (boxTriples Y a b c).card
          squareSieveRowError D H Y M (C*Y/(log Y)^30) +
            M * (((Nat.log 2 D:ℝ)+1)*(1+log (D:ℝ))*(3/Y^η))
          ≤ (C+212+32*(1/log 2+1))*Y/(log Y)^6 := by
    have hc := coprime_loss_log_saving hη hθ.le hθ1 (by norm_num : (0:ℝ)<1) 6
    filter_upwards [hc, logarithmic_cutoff_le_level hθ,
      Real.tendsto_log_atTop.eventually_ge_atTop 2,
      eventually_ge_atTop (1:ℝ)] with Y hcY hHD ht hY
    let D := ⌊Y^θ⌋₊
    let H := ⌊(log Y)^8⌋₊
    have hY0 : 0 < Y := by linarith
    have hD1 : 1 ≤ D := Nat.le_floor (by simpa using Real.one_le_rpow hY hθ.le)
    have hDY : (D:ℝ) ≤ Y := (Nat.floor_le (Real.rpow_nonneg hY0.le θ)).trans
      (by simpa using Real.rpow_le_rpow_of_exponent_le hY hθ1)
    refine ⟨(logarithmic_cutoff_bounds ht).1,hHD,?_⟩
    intro a b c hsum
    let M : ℝ := (boxTriples Y a b c).card
    have hM : 0 ≤ M := Nat.cast_nonneg _
    have hMB : M ≤ 8*Y := boxTriples_card_le_eight hY0 hsum
    have hs := square_error_log_budget hY ht (by norm_num : (0:ℝ)≤8) hM hC hMB hD1 hDY
    have hs' : squareSieveRowError D H Y M (C*Y/(log Y)^30)
        ≤ (C+204+32*(1/log 2+1))*Y/(log Y)^6 := by
      simpa only [squareSieveRowError,show (4:ℝ)*8=32 by norm_num] using hs
    have ht0 : 0 < log Y := by linarith
    have hcp : M * (((Nat.log 2 D:ℝ)+1)*(1+log (D:ℝ))*(3/Y^η))
        ≤ 8*Y/(log Y)^6 := by
      calc
        _ ≤ M*(1/(log Y)^6) := mul_le_mul_of_nonneg_left hcY hM
        _ ≤ 8*Y*(1/(log Y)^6) := mul_le_mul_of_nonneg_right hMB (by positivity)
        _ = _ := by ring
    calc
      _ ≤ (C+204+32*(1/log 2+1))*Y/(log Y)^6 + 8*Y/(log Y)^6 := add_le_add hs' hcp
      _ = _ := by ring
  dsimp only
  intro C hC
  let θ : ℝ := 541/1000
  let η : ℝ := 1/20
  have ht : 0<θ := by norm_num [θ]
  have ht' : θ≤1 := by norm_num [θ]
  let A := C+212+32*(1/log 2+1)
  have hlog : 0<log (2:ℝ) := Real.log_pos (by norm_num)
  have hA : 0≤A := by dsimp [A]; positivity
  refine ⟨A,hA,?_⟩
  have hbudget := box_row_error_log_six (show 0<η by norm_num [η]) ht ht' hC
  filter_upwards [hbudget,eventually_ge_atTop (4:ℝ)] with Y hb hY
  intro a b c angles
  intro estimate w hw
  let Q := Y^θ
  let boxModuli (x : ℝ) := (Icc 1 ⌊x⌋₊).filter (fun d : ℕ => d.Coprime 2)
  let D := ⌊Q⌋₊
  let H := ⌊(log Y)^8⌋₊
  let P := oddSieveProduct (sqrt Q)
  have hy : 1≤Y := by linarith
  have h0 : 0<Y := by linarith
  have ha : η≤a := by dsimp [η]; linarith [angles.1]
  have hbb : η≤b := by dsimp [η]; linarith [angles.2.2.1]
  have hc : η≤c := by dsimp [η]; linarith [angles.2.2.2.1]
  have hsum : a+b+c=1 := angles.2.2.2.2
  have hp : Squarefree P := (odd_sieve_product_properties _).1
  have hm (d : ℕ) (hd : d ∈ boxModuli Q) : 0<d ∧ d≤D :=
    mem_Icc.mp (mem_filter.mp hd).1
  have hmass := box_coprime_loss Y a b c (Y^η) (boxModuli Q)
    (hb.1.trans_le hb.2.1) hm (Real.rpow_pos_of_pos h0 η)
    (Real.rpow_le_rpow_of_exponent_le hy ha) (Real.rpow_le_rpow_of_exponent_le hy hbb)
    (Real.rpow_le_rpow_of_exponent_le hy hc)
  apply (le_trans (total_box_row_le Y a b c (boxModuli Q) P w hw.1.2) (add_le_add ?_ hmass)).trans (hb.2.2 a b c hsum)
  exact truncateRows P H D Q _ _ _ (boxModuli Q) _ hp hb.1 hb.2.1 (by positivity) (by norm_num)
    hm estimate (fun _ hd hd' => primeBoxDiscrepancy_majorant h0 hsum hd hd') w hw

set_option maxHeartbeats 12000000 in
theorem OMA.H2SievedBoxPrimesPackaged :
  let primes (x : ℝ) := (Icc 1 ⌊2*x⌋₊).filter (fun p : ℕ => x<(p:ℝ) ∧ p.Prime)
  let B (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
  let f (t : ℕ × ℕ × ℕ) := t.1*t.2.1*t.2.2
  let ps (z : ℝ) := (range (⌊z⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ 2<p ∧ (p:ℝ)<z)
  let P (z : ℝ) := ∏ p ∈ ps z, p
  ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, a+b+c=1 →
    let Q := Y^(541/1000:ℝ)
    (((B Y a b c).filter (fun t => (f t-2).Prime)).card:ℝ) ≤ (((B Y a b c).filter (fun t => (f t-2).Coprime (P (sqrt Q)))).card:ℝ) := by
  let boxPrimes (u : ℝ) : Finset ℕ :=
    (Icc 1 ⌊2*u⌋₊).filter (fun p => u < (p:ℝ) ∧ p.Prime)
  let boxTriples (Y a b c : ℝ) : Finset (ℕ × ℕ × ℕ) :=
    (boxPrimes (Y^a)).product ((boxPrimes (Y^b)).product (boxPrimes (Y^c)))
  let tripleProduct (t : ℕ × ℕ × ℕ) : ℕ := t.1*t.2.1*t.2.2
  let siftedBoxCount (Y a b c : ℝ) (P : ℕ) : ℝ :=
    ((boxTriples Y a b c).filter (fun t => (tripleProduct t - 2).Coprime P)).card
  let primeShiftBoxCount (Y a b c z : ℝ) : ℝ :=
    ((boxTriples Y a b c).filter (fun t =>
      (tripleProduct t - 2).Prime ∧ z ≤ ((tripleProduct t - 2 : ℕ) : ℝ))).card
  have prime_shift_box_le_sifted (Y a b c z : ℝ) {P : ℕ} (hP : P ≠ 0)
      (hz : ∀ q ∈ P.primeFactors, (q : ℝ) < z) :
      primeShiftBoxCount Y a b c z ≤ siftedBoxCount Y a b c P := by
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro t ht
    obtain ⟨hB, hp, hz'⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨hB, hp.coprime_iff_not_dvd.mpr ?_⟩
    intro hdiv
    exact (not_lt_of_ge hz') (hz _ (Nat.mem_primeFactors.mpr ⟨hp, hdiv, hP⟩))
  have two_le_box_product (Y a b c : ℝ) {t : ℕ × ℕ × ℕ}
      (ht : t ∈ boxTriples Y a b c) : 2 ≤ tripleProduct t := by
    obtain ⟨h1,h23⟩ := Finset.mem_product.mp ht
    obtain ⟨h2,h3⟩ := Finset.mem_product.mp h23
    have hu := (Finset.mem_filter.mp h1).2.2.two_le
    have hv := (Finset.mem_filter.mp h2).2.2.two_le
    have hw := (Finset.mem_filter.mp h3).2.2.two_le
    exact (by decide : 2 ≤ 2*2*2).trans (Nat.mul_le_mul (Nat.mul_le_mul hu hv) hw)
  have prime_box_at_sqrt_level {Y a b c θ : ℝ} (hY : 4 ≤ Y) (hsum : a+b+c = 1) (hθ : θ ≤ 1) :
      (((boxTriples Y a b c).filter (fun t => (tripleProduct t - 2).Prime)).card : ℝ) =
        primeShiftBoxCount Y a b c (Real.sqrt (Y^θ)) := by
    classical
    have hY1 : 1 ≤ Y := by linarith
    have hY0 : 0 < Y := zero_lt_one.trans_le hY1
    have hQ : Y^θ ≤ Y := by simpa using Real.rpow_le_rpow_of_exponent_le hY1 hθ
    have hroot : Real.sqrt (Y^θ) ≤ Y-2 := by
      apply (Real.sqrt_le_sqrt hQ).trans
      apply Real.sqrt_le_iff.mpr
      refine ⟨by linarith, ?_⟩
      nlinarith [mul_nonneg (sub_nonneg.mpr hY) (sub_nonneg.mpr hY1)]
    apply congrArg (fun s : Finset (ℕ × ℕ × ℕ) => (s.card : ℝ))
    ext t
    constructor
    · intro ht
      obtain ⟨hB, hp⟩ := Finset.mem_filter.mp ht
      refine Finset.mem_filter.mpr ⟨hB,hp,?_⟩
      obtain ⟨h1,h23⟩ := Finset.mem_product.mp hB
      obtain ⟨h2,h3⟩ := Finset.mem_product.mp h23
      have hbnd (v : ℝ) (p : ℕ) (hv : p ∈ boxPrimes v) : v ≤ (p:ℝ) :=
        (Finset.mem_filter.mp hv).2.1.le
      have hm : Y ≤ (tripleProduct t : ℝ) := by
        have hprod : Y^a*Y^b*Y^c = Y := by
          rw [← Real.rpow_add hY0, ← Real.rpow_add hY0, hsum, Real.rpow_one]
        rw [← hprod]
        unfold tripleProduct
        push_cast
        exact mul_le_mul (mul_le_mul (hbnd _ _ h1) (hbnd _ _ h2)
          (Real.rpow_nonneg hY0.le _) (Nat.cast_nonneg _)) (hbnd _ _ h3)
          (Real.rpow_nonneg hY0.le _) (by positivity)
      rw [Nat.cast_sub (two_le_box_product Y a b c hB), Nat.cast_ofNat]
      linarith
    · intro ht
      obtain ⟨hB,hp,_⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨hB,hp⟩
  let oddSievePrimes (z : ℝ) : Finset ℕ :=
    (Finset.range (⌊z⌋₊ + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ (p:ℝ) < z)
  have mem_oddSievePrimes {z : ℝ} {p : ℕ} :
      p ∈ oddSievePrimes z ↔ p.Prime ∧ 2 < p ∧ (p:ℝ) < z := by
    constructor
    · exact fun hp => (Finset.mem_filter.mp hp).2
    · intro hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hp.2.2.le)), hp⟩
  let oddSieveProduct (z : ℝ) : ℕ := ∏ p ∈ oddSievePrimes z, p
  have odd_sieve_product_properties (z : ℝ) :
      Squarefree (oddSieveProduct z) ∧ (oddSieveProduct z).Coprime 2 ∧
        (oddSieveProduct z).primeFactors = oddSievePrimes z := by
    have hprime (p : ℕ) (hp : p ∈ oddSievePrimes z) := (mem_oddSievePrimes.mp hp).1
    constructor
    · refine Finset.squarefree_prod_of_pairwise_isCoprime (fun _ hp _ hq hpq => ?_)
        (fun p hp => (hprime p hp).squarefree)
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hprime _ hp) (hprime _ hq)).mpr hpq)
    · constructor
      · apply Nat.coprime_prod_left_iff.mpr
        intro p hp
        have hmeta := mem_oddSievePrimes.mp hp
        exact (Nat.coprime_primes hmeta.1 Nat.prime_two).mpr (ne_of_gt hmeta.2.1)
      · exact Nat.primeFactors_prod hprime
  dsimp only
  filter_upwards [eventually_ge_atTop (4:ℝ)] with Y hY
  intro a b c hsum
  let Q := Y^(541/1000:ℝ)
  have hP := odd_sieve_product_properties (sqrt Q)
  have hz : ∀ q ∈ (oddSieveProduct (sqrt Q)).primeFactors, (q:ℝ)<sqrt Q := by
    intro q hq
    rw [hP.2.2] at hq
    exact (mem_oddSievePrimes.mp hq).2.2
  exact (prime_box_at_sqrt_level hY hsum (θ:=541/1000) (by norm_num)).le.trans
    (prime_shift_box_le_sifted Y a b c (sqrt Q) hP.1.ne_zero hz)

set_option maxHeartbeats 12000000 in
theorem OMA.H2SieveDivisorRowsPackaged :
  let mods (Q : ℝ) := (Icc 1 ⌊Q⌋₊).filter (fun d : ℕ => d.Coprime 2)
  ∀ (I : Finset (ℕ × ℕ × ℕ)) (f : (ℕ × ℕ × ℕ) → ℕ), (∀ t ∈ I, 2≤f t) →
    ∀ (P : ℕ) (Q : ℝ), 0<P → P.Coprime 2 → ∀ w : ArithmeticFunction ℂ, (∀ d : ℕ, Q<d → w d=0) →
      (∑ d ∈ P.divisors, (w d).re*((((I.filter (fun t => d ∣ f t-2)).card):ℝ)-(I.card:ℝ)/d.totient)) =
        ∑ d ∈ mods Q, (if d ∣ P then (w d).re else 0)*
          ((((I.filter (fun t => f t%d=2%d)).card):ℝ)-(I.card:ℝ)/d.totient) := by
  let boxModuli (Q : ℝ) : Finset ℕ :=
    (Icc 1 ⌊Q⌋₊).filter (fun d : ℕ => d.Coprime 2)
  have supported_divisor_sum {Q : ℝ} {n : ℕ} {v : ℕ → ℝ} (hn0 : 0 < n)
      (hodd : n.Coprime 2) (hsupp : ∀ d : ℕ, d ∣ n → Q < (d:ℝ) → v d = 0) :
      (∑ d ∈ n.divisors, v d) = ∑ d ∈ boxModuli Q, if d ∣ n then v d else 0 := by
    classical
    let u : Finset ℕ := n.divisors.filter (fun d : ℕ => (d:ℝ) ≤ Q)
    have he : u = (boxModuli Q).filter (· ∣ n) := by
      ext d
      constructor
      · intro hd
        obtain ⟨hdivs,hQ⟩ := Finset.mem_filter.mp hd
        have hdvd := (Nat.mem_divisors.mp hdivs).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨Nat.pos_of_mem_divisors hdivs, Nat.le_floor hQ⟩,
            Nat.Coprime.coprime_dvd_left hdvd hodd⟩, hdvd⟩
      · intro hd
        obtain ⟨hbox,hdiv⟩ := Finset.mem_filter.mp hd
        have hd' := Finset.mem_Icc.mp (Finset.mem_filter.mp hbox).1
        have hQ : 0 ≤ Q := by
          by_contra! hnQ
          rw [Nat.floor_of_nonpos hnQ.le] at hd'
          omega
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv, hn0.ne'⟩,
          (by exact_mod_cast hd'.2 : (d:ℝ) ≤ (⌊Q⌋₊ : ℕ)).trans (Nat.floor_le hQ)⟩
    calc
      _ = ∑ d ∈ u, v d := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro d hd hu'
        have hnq : Q < (d:ℝ) := by
          by_contra! hle
          exact hu' (Finset.mem_filter.mpr ⟨hd,hle⟩)
        exact hsupp d (Nat.mem_divisors.mp hd).1 hnq
      _ = _ := by rw [he, Finset.sum_filter]
  dsimp only
  intro I f hmin P Q hP hodd w hsupport
  have hv (d : ℕ) : I.filter (fun t => d ∣ f t-2) = I.filter (fun t => f t%d=2%d) := by
    ext t
    simp only [mem_filter]
    constructor
    · rintro ⟨ht,hd⟩
      exact ⟨ht,((Nat.modEq_iff_dvd' (hmin t ht)).mpr hd).symm⟩
    · rintro ⟨ht,hd⟩
      exact ⟨ht,(Nat.modEq_iff_dvd' (hmin t ht)).mp hd.symm⟩
  simp_rw [hv]
  let E (d : ℕ) := (((I.filter (fun t => f t%d=2%d)).card):ℝ)-(I.card:ℝ)/d.totient
  rw [supported_divisor_sum (v:=fun d => (w d).re*E d) hP hodd (fun d _ hd => by simp [hsupport d hd])]
  apply sum_congr rfl
  intro d _
  by_cases h : d ∣ P <;> simp [h,E]
end

section
/- Factor the canonical sieve mean over the small and rough prime sets. -/
-- Credit: @ZJU-LAPUTA

open Finset Filter Real
open scoped BigOperators Classical Interval Topology

private theorem h2Weight_squarefreeProduct (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (S.prod id) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_) fun p hp => (hS p hp).squarefree
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq)

/- Uniform small-prime cutoff estimates for the signed sieve mean. -/
-- Credit: @ZJU-LAPUTA

private theorem h2Weight_smallCoordinates {e K : ℝ} (he : 0<e) (he8 : e<1/8) :
    ∀ᶠ D : ℝ in atTop, 1<D ∧
      let z := D^(e^2)
      let L := D^e
      let r := (⌈L⌉₊:ℝ)
      let s := Real.log r/Real.log z
      1<z ∧ z≤L ∧ 2≤ s ∧ s^13≤Real.log r ∧ Real.exp 1≤Real.log r ∧
        Real.exp (-s)≤Real.exp (-(1/e)) ∧ Real.exp (sqrt K)*(Real.log r)^(-(1/3:ℝ))≤1 := by
  let M := max (max (Real.log 2) ((2/e)^13)) (max (Real.exp 1) (Real.exp (3*sqrt K)))
  filter_upwards [eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (M/e)] with D hD hLarge
  have hD0 := zero_lt_one.trans hD
  have hDe : M≤e*Real.log D := by simpa only [mul_comm] using (div_le_iff₀ he).mp hLarge
  let z := D^(e^2)
  let L := D^e
  let r := (⌈L⌉₊:ℝ)
  let s := Real.log r/Real.log z
  have hz : 1<z := Real.one_lt_rpow hD (sq_pos_of_pos he)
  have he2 : e^2≤e := by
    simpa only [pow_two] using mul_le_of_le_one_right he.le (by linarith : e≤1)
  have hzL : z≤L := Real.rpow_le_rpow_of_exponent_le hD.le he2
  have hLogL : Real.log L=e*Real.log D := Real.log_rpow hD0 e
  have hLogz : Real.log z=e^2*Real.log D := Real.log_rpow hD0 (e^2)
  have hL0 : 0<L := Real.rpow_pos_of_pos hD0 _
  have hL2 : 2≤L := by
    apply (Real.log_le_log_iff (by norm_num) hL0).mp
    rw [hLogL]
    exact (le_max_left _ _).trans ((le_max_left _ _).trans hDe)
  have hr : L≤r := Nat.le_ceil _
  have hr0 := hL0.trans_le hr
  have hr2 : r≤L^2 := by
    have hCeil : r < L+1 := Nat.ceil_lt_add_one hL0.le
    nlinarith [sq_nonneg (L-2)]
  have hLogr : e*Real.log D≤Real.log r := hLogL ▸ Real.log_le_log hL0 hr
  have hLogr' : Real.log r≤2*(e*Real.log D) := by
    calc
      Real.log r≤Real.log (L^2) := Real.log_le_log hr0 hr2
      _=2*(e*Real.log D) := by rw [Real.log_pow,hLogL]; norm_num
  have hzlog : 0<Real.log z := Real.log_pos hz
  have hsLower : 1/e≤ s := by
    apply (le_div_iff₀ hzlog).mpr
    calc
      1/e*Real.log z=e*Real.log D := by rw [hLogz]; field_simp [he.ne']
      _≤Real.log r := hLogr
  have hsUpper : s≤2/e := by
    apply (div_le_iff₀ hzlog).mpr
    calc
      Real.log r≤2*(e*Real.log D) := hLogr'
      _=2/e*Real.log z := by rw [hLogz]; field_simp [he.ne']
  have hs2 : 2≤ s := ((le_div_iff₀ he).mpr (by linarith : 2*e≤1)).trans hsLower
  have hsPower : s^13≤Real.log r := by
    exact (pow_le_pow_left₀ (by linarith) hsUpper 13).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans (hDe.trans hLogr)))
  have hrExp : Real.exp 1≤Real.log r := (le_max_left _ _).trans ((le_max_right _ _).trans (hDe.trans hLogr))
  have hDecay : Real.exp (-s)≤Real.exp (-(1/e)) := Real.exp_le_exp.mpr (neg_le_neg hsLower)
  have hrK : Real.exp (3*sqrt K)≤Real.log r :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (hDe.trans hLogr))
  have hPower := Real.rpow_le_rpow_of_nonpos (Real.exp_pos (3*sqrt K)) hrK
    (by norm_num : (-(1/3:ℝ))≤0)
  have hEq : (Real.exp (3*sqrt K))^(-(1/3:ℝ))=Real.exp (-sqrt K) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
    congr 1
    ring
  rw [hEq] at hPower
  exact ⟨hD,hz,hzL,hs2,hsPower,hrExp,hDecay,by
    exact (mul_le_mul_of_nonneg_left hPower (Real.exp_pos _).le).trans_eq (by
      rw [← Real.exp_add,add_neg_cancel,Real.exp_zero])⟩

private theorem h2Weight_primeDensityBounds {p : ℕ} (hp : 2<p) :
    0<(1:ℝ)/((p:ℝ)-1) ∧ (1:ℝ)/((p:ℝ)-1)<1 := by
  have hp' : (2:ℝ)<(p:ℝ) := by exact_mod_cast hp
  have hp1 : (0:ℝ)<(p:ℝ)-1 := by linarith
  exact ⟨div_pos zero_lt_one hp1,(div_lt_one hp1).mpr (by linarith)⟩

private theorem h2Weight_boundingSieve (B : Finset ℕ)
    (hB : ∀ p ∈ B, p.Prime ∧ 2<p) :
    ∃ S : BoundingSieve, S.prodPrimes.primeFactors=B ∧ ∀ p∈B, S.nu p=(1:ℝ)/((p:ℝ)-1) := by
  let ν : ArithmeticFunction ℝ := ⟨fun d => (d.totient:ℝ)⁻¹,by simp⟩
  have hνMult : ν.IsMultiplicative := by
    constructor
    · simp [ν]
    · intro a b h
      change ((a*b).totient:ℝ)⁻¹ = (a.totient:ℝ)⁻¹*(b.totient:ℝ)⁻¹
      rw [Nat.totient_mul h,Nat.cast_mul,mul_inv]
  have hνPrime (p : ℕ) (hp : p.Prime) : ν p=(1:ℝ)/((p:ℝ)-1) := by
    change (p.totient:ℝ)⁻¹=(1:ℝ)/((p:ℝ)-1)
    rw [Nat.totient_prime hp,Nat.cast_sub hp.one_lt.le,Nat.cast_one,one_div]
  have hPrimes : ∀ p∈B,p.Prime := fun p hp => (hB p hp).1
  have hSf := h2Weight_squarefreeProduct B hPrimes
  have hFactors : (B.prod id).primeFactors=B := Nat.primeFactors_prod hPrimes
  have hMember p (hp : p.Prime) (hd : p∣B.prod id) : p∈B :=
    hFactors ▸ Nat.mem_primeFactors.mpr ⟨hp,hd,hSf.ne_zero⟩
  let S : BoundingSieve := ⟨∅,B.prod id,hSf,fun _ => 0,fun _ => le_rfl,0,ν,hνMult,
    fun p hp hd => (hνPrime p hp).symm ▸ (h2Weight_primeDensityBounds (hB p (hMember p hp hd)).2).1,
    fun p hp hd => (hνPrime p hp).symm ▸ (h2Weight_primeDensityBounds (hB p (hMember p hp hd)).2).2⟩
  exact ⟨S,hFactors,fun p hp => hνPrime p (hB p hp).1⟩


private theorem h2Weight_localProduct {B : Finset ℕ} {S : BoundingSieve} {K : ℝ}
    (hCarrier : S.prodPrimes.primeFactors=B)
    (hν : ∀ p∈B,S.nu p=(1:ℝ)/((p:ℝ)-1))
    (hBpr : ∀ p∈B,p.Prime) (hK : 0≤K)
    (hDim : ∀ x z : ℝ, 2≤x → x<z →
      (∏ p ∈ B.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<z), (1-1/((p:ℝ)-1))⁻¹)≤
        Real.log z/Real.log x*(1+K/Real.log x)) :
    ∀ x y : ℝ, 2≤x → x≤y →
      (∏ p∈S.prodPrimes.primeFactors.filter (fun p : ℕ => x≤(p:ℝ) ∧ (p:ℝ)<y), (1-S.nu p)⁻¹) ≤
        log y/log x*(1+max K 2/log x) := by
  intro x y hx hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · have hEmpty : S.prodPrimes.primeFactors.filter (fun p : ℕ => x≤(p:ℝ) ∧ (p:ℝ)<x)=∅ := by
      ext p
      simp only [mem_filter,notMem_empty,iff_false]
      exact fun hp => (not_lt_of_ge hp.2.1) hp.2.2
    have hxlog := Real.log_pos (by linarith : 1<x)
    rw [hEmpty,prod_empty,div_self hxlog.ne',one_mul]
    exact le_add_of_nonneg_right (div_nonneg (hK.trans (le_max_left _ _)) hxlog.le)
  · have hYpos := Real.log_pos (by linarith : 1<y)
    have hXpos := Real.log_pos (by linarith : 1<x)
    have heq : S.prodPrimes.primeFactors.filter (fun p : ℕ => x≤(p:ℝ) ∧ (p:ℝ)<y) =
        B.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<y) := by
      rw [hCarrier]
      ext p
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1,hBpr p h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
    rw [heq]
    have hνProd :
      (∏ p∈B.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<y),(1-S.nu p)⁻¹) =
        ∏ p∈B.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<y),(1-1/((p:ℝ)-1))⁻¹ :=
      prod_congr rfl (fun p hp => by rw [hν p (mem_filter.mp hp).1])
    rw [hνProd]
    exact (hDim x y hx hlt).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (div_le_div_of_nonneg_right (le_max_left _ _) hXpos.le) _)
      (div_nonneg hYpos.le hXpos.le))

private theorem h2Weight_terminalVolume {B : Finset ℕ} {S : BoundingSieve} {z : ℝ}
    (hCarrier : S.prodPrimes.primeFactors=B) (hCut : ∀ p∈B,(p:ℝ)<z)
    (hν : ∀ p∈B,S.nu p=(1:ℝ)/((p:ℝ)-1)) :
    (∏ p∈S.prodPrimes.primeFactors.filter (fun p : ℕ => (p:ℝ)<z),(1-S.nu p)) =
      ∏ p∈B,(1-1/((p:ℝ)-1)) := by
  rw [hCarrier,filter_true_of_mem hCut]
  exact prod_congr rfl (fun p hp => by rw [hν p hp])

private theorem h2Weight_smallFromTerminal
    (hTerminal :
      let P (S : BoundingSieve) := S.prodPrimes.primeFactors
      let V S (s : ℝ) := ∏ p ∈ (P S).filter (fun p : ℕ => (p:ℝ)<s), (1-S.nu p)
      let v (S : BoundingSieve) : ℕ → ℕ → ℕ → ℝ := Nat.rec (fun _ _ => 0) (fun n f D z =>
        ∑ p ∈ ((P S).filter (·<z)).filter (fun p => if n=0 then D≤p^3 else
          D≤p^(n+3) ∧ (Odd (n+1) → p^3<D)), S.nu p*(if n=0 then V S p else f (D ⌈/⌉ p) p))
      let T S N D z :=
        ∑ n∈(range (N+1)).filter (fun n => 1≤n ∧ n%2=N%2), v S n D z
      let dim S K := ∀ x y : ℝ, 2≤x → x≤y →
        (∏ p ∈ (P S).filter (fun p : ℕ => x≤(p:ℝ) ∧ (p:ℝ)<y), (1-S.nu p)⁻¹)≤log y/log x*(1+K/log x)
      let L : ℕ → ℝ → ℝ := Nat.rec (fun _ => 0) (fun n f s =>
        if n=0 then s⁻¹*(3-min s 3) else s⁻¹*∫ t in
        min (max s (2+(((n+1)%2:ℕ):ℝ))) (2+((n+1:ℕ):ℝ))..(2+((n+1:ℕ):ℝ)), f (t-1))
      let J N s := ∑ n∈Icc 1 N, if n%2=N%2 then L n s else 0
      let R (b : Bool) (S : BoundingSieve) (D : ℝ) := ∑ t∈(P S).powerset,
        (if ((t.prod id:ℕ):ℝ)<D ∧ (∀ p∈t, let U:=t.filter (p≤·);
          U.card%2=(if b then 1 else 0) → ((U.prod id:ℕ):ℝ)*(p:ℝ)^2<D)
          then (-1:ℝ)^t.card else 0)*∏ p∈t,S.nu p
      ∃ C>0, ∀ S K, 2≤K → dim S K → ∀ D z : ℝ, 1<D → 1<z → z≤D →
        (∀ p∈P S,(p:ℝ)<z) → let r := (⌈D⌉₊:ℝ); let s:=log r/log z;
        2≤ s → s^13≤log r → exp 1≤log r → ∀ b,
        let N:=2*(P S).card+(if b then 1 else 2)
        let E:=exp (sqrt K)*(log r)^(-(1/3:ℝ))
        |R b S D-V S z|≤V S z*min (J N s+C*exp (-s)*E) (C*exp (-s)*(1+E))) :
    let g (p : ℕ) := (1:ℝ)/((p:ℝ)-1)
    let V (S : Finset ℕ) := ∏ p∈S,(1-g p)
    let R (b : Bool) (S : Finset ℕ) (D : ℝ) := ∑ t∈S.powerset,
      (if ((t.prod id:ℕ):ℝ)<D ∧ (∀ p∈t, let U:=t.filter (p≤·);
        U.card%2=(if b then 1 else 0) → ((U.prod id:ℕ):ℝ)*(p:ℝ)^2<D)
        then (-1:ℝ)^t.card else 0)*∏ p∈t,g p
    let dim (S : Finset ℕ) (K : ℝ) := ∀ x z : ℝ, 2≤x → x<z →
      (∏ p ∈ S.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<z), (1-g p)⁻¹)≤
        log z/log x*(1+K/log x)
    ∃ C>0, ∀ K : ℝ, 0≤K → ∀ e : ℝ, 0<e → e<1/8 → ∀ᶠ D : ℝ in atTop,
      ∀ B : Finset ℕ, (∀ p∈B,p.Prime ∧ 2<p ∧ (p:ℝ)<D^(e^2)) → dim B K →
        ∀ b : Bool, |R b B (D^e)-V B|≤V B*(C*exp (-(1/e))) := by
  dsimp only at hTerminal ⊢
  obtain ⟨C,hC,hResult⟩ := hTerminal
  refine ⟨2*C,by positivity,?_⟩
  intro K hK e he he8
  let K' := max K 2
  filter_upwards [h2Weight_smallCoordinates (K:=K') he he8] with D hCoordinates
  obtain ⟨hD,hz,hzL,hs,hBudget,hR,hExp,hCost⟩ := hCoordinates
  intro B hB hDim b
  let g (p : ℕ) := (1:ℝ)/((p:ℝ)-1)
  let z := D^(e^2)
  let L := D^e
  let r := (⌈L⌉₊:ℝ)
  let s := log r/log z
  have hBpr := fun p hp => (hB p hp).1
  obtain ⟨S,hCarrier,hν⟩ := h2Weight_boundingSieve B (fun p hp => ⟨hBpr p hp,(hB p hp).2.1⟩)
  have hLocal := h2Weight_localProduct hCarrier hν hBpr hK hDim
  have hCut (p : ℕ) (hp : p∈S.prodPrimes.primeFactors) : (p:ℝ)<z := (hB p (hCarrier ▸ hp)).2.2
  have hBound := hResult S K' (le_max_right _ _) hLocal L z (Real.one_lt_rpow hD he) hz hzL hCut hs hBudget hR b
  have hVolume := h2Weight_terminalVolume hCarrier (fun p hp => (hB p hp).2.2) hν
  have hV0 : 0≤∏ p∈B,(1-g p) := prod_nonneg fun p hp =>
    sub_nonneg.mpr (h2Weight_primeDensityBounds (hB p hp).2.1).2.le
  let R (b : Bool) (S : Finset ℕ) (D : ℝ) := ∑ t∈S.powerset,
    (if ((t.prod id:ℕ):ℝ)<D ∧ (∀ p∈t, let U:=t.filter (p≤·);
      U.card%2=(if b then 1 else 0) → ((U.prod id:ℕ):ℝ)*(p:ℝ)^2<D)
      then (-1:ℝ)^t.card else 0)*∏ p∈t,g p
  have hRosser : (∑ t∈S.prodPrimes.primeFactors.powerset,
      (if ((t.prod id:ℕ):ℝ)<L ∧ (∀ p∈t, let U:=t.filter (p≤·);
        U.card%2=(if b then 1 else 0) → ((U.prod id:ℕ):ℝ)*(p:ℝ)^2<L)
        then (-1:ℝ)^t.card else 0)*∏ p∈t,S.nu p) = R b B L := by
    dsimp [R]
    rw [hCarrier]
    apply sum_congr rfl
    intro t ht
    have hProd : (∏ p∈t,S.nu p)=∏ p∈t,g p :=
      prod_congr rfl fun p hp => hν p (mem_powerset.mp ht hp)
    rw [hProd]
  have hPrice0 : 0≤exp (sqrt K')*(log r)^(-(1/3:ℝ)) :=
    mul_nonneg (exp_pos _).le (Real.rpow_nonneg ((exp_pos 1).le.trans hR) _)
  have hNumber : C*exp (-s)*(1+exp (sqrt K')*(log r)^(-(1/3:ℝ)))≤2*C*exp (-(1/e)) := by
    calc
      _≤(C*exp (-(1/e)))*(1+1) := mul_le_mul (mul_le_mul_of_nonneg_left hExp hC.le)
        (add_le_add_right hCost 1) (add_nonneg zero_le_one hPrice0) (mul_nonneg hC.le (exp_pos _).le)
      _=_ := by ring
  rw [hVolume,hRosser] at hBound
  exact hBound.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hV0).trans
    (mul_le_mul_of_nonneg_left hNumber hV0))

/- At the square-root cutoff the odd-layer term remains in the ordinary upper bound. -/
-- Credit: @ZJU-LAPUTA

theorem OMA.h2SieveOrdinaryDiscrete
    (hTerminal :
      let P (S : BoundingSieve) := S.prodPrimes.primeFactors
      let V S (s : ℝ) := ∏ p ∈ (P S).filter (fun p : ℕ => (p:ℝ)<s), (1-S.nu p)
      let v (S : BoundingSieve) : ℕ → ℕ → ℕ → ℝ := Nat.rec (fun _ _ => 0) (fun n f D z =>
        ∑ p ∈ ((P S).filter (·<z)).filter (fun p => if n=0 then D≤p^3 else
          D≤p^(n+3) ∧ (Odd (n+1) → p^3<D)), S.nu p*(if n=0 then V S p else f (D ⌈/⌉ p) p))
      let T S N D z :=
        ∑ n∈(range (N+1)).filter (fun n => 1≤n ∧ n%2=N%2), v S n D z
      let dim S K := ∀ x y : ℝ, 2≤x → x≤y →
        (∏ p ∈ (P S).filter (fun p : ℕ => x≤(p:ℝ) ∧ (p:ℝ)<y), (1-S.nu p)⁻¹)≤log y/log x*(1+K/log x)
      let L : ℕ → ℝ → ℝ := Nat.rec (fun _ => 0) (fun n f s =>
        if n=0 then s⁻¹*(3-min s 3) else s⁻¹*∫ t in
        min (max s (2+(((n+1)%2:ℕ):ℝ))) (2+((n+1:ℕ):ℝ))..(2+((n+1:ℕ):ℝ)), f (t-1))
      let J N s := ∑ n∈Icc 1 N, if n%2=N%2 then L n s else 0
      let R (b : Bool) (S : BoundingSieve) (D : ℝ) := ∑ t∈(P S).powerset,
        (if ((t.prod id:ℕ):ℝ)<D ∧ (∀ p∈t, let U:=t.filter (p≤·);
          U.card%2=(if b then 1 else 0) → ((U.prod id:ℕ):ℝ)*(p:ℝ)^2<D)
          then (-1:ℝ)^t.card else 0)*∏ p∈t,S.nu p
      ∃ C>0, ∀ S K, 2≤K → dim S K → ∀ D z : ℝ, 1<D → 1<z → z≤D →
        (∀ p∈P S,(p:ℝ)<z) → let r := (⌈D⌉₊:ℝ); let s:=log r/log z;
        2≤ s → s^13≤log r → exp 1≤log r → ∀ b,
        let N:=2*(P S).card+(if b then 1 else 2)
        let E:=exp (sqrt K)*(log r)^(-(1/3:ℝ))
        |R b S D-V S z|≤V S z*min (J N s+C*exp (-s)*E) (C*exp (-s)*(1+E))) :
    let L : ℕ → ℝ → ℝ := Nat.rec (motive := fun _ => ℝ → ℝ) (fun _ => 0) (fun n f s =>
      if n=0 then s⁻¹*(3-min s 3) else s⁻¹*∫ x in
        min (max s (2+(((n+1)%2:ℕ):ℝ))) (2+((n+1:ℕ):ℝ))..(2+((n+1:ℕ):ℝ)), f (x-1))
    let J (m : ℕ) (s : ℝ) := ∑ n ∈ Finset.Icc 1 (2*m+1), if n%2=1 then L n s else 0
    let V (S : Finset ℕ) := ∏ p ∈ S, (1-1/((p:ℝ)-1))
    let R (D : ℝ) (S : Finset ℕ) := ∑ t ∈ S.powerset,
      (if ((t.prod id : ℕ):ℝ)<D ∧ (∀ p ∈ t, let J := t.filter (p≤·)
          ¬Even J.card → ((J.prod id : ℕ):ℝ)*(p:ℝ)^2<D)
        then (if Even t.card then (1:ℝ) else -1) else 0) * ∏ p ∈ t, (1/((p:ℝ)-1))
    let interval (S : Finset ℕ) (K : ℝ) := ∀ x z : ℝ, 2≤x → x<z →
      (∏ p ∈ S.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<z), (1-1/((p:ℝ)-1))⁻¹) ≤
        log z/log x*(1+K/log x)
    ∀ K : ℝ, 0≤K → ∀ t : ℝ, 0<t → ∀ᶠ D : ℝ in atTop,
      ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2<p ∧ (p:ℝ)<sqrt D) → interval S K →
        ∃ m : ℕ, R D S ≤ V S*(1+J m (log (⌈D⌉₊:ℝ)/log (sqrt D))+t) := by
  dsimp only at hTerminal ⊢
  obtain ⟨C,hC,hResult⟩ := hTerminal
  intro K hK t ht
  let K' := max K 2
  have hCost : Tendsto (fun D : ℝ => C*exp (sqrt K')*(log D)^(-(1/3:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : 0<(1/3:ℝ))).comp
        Real.tendsto_log_atTop).const_mul (C*exp (sqrt K'))
  filter_upwards [eventually_ge_atTop (4:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop ((4:ℝ)^13),
    Real.tendsto_log_atTop.eventually_ge_atTop (exp 1),hCost.eventually_lt_const ht] with D hD hLg hLexp htCost
  intro B hB hDim
  let z := sqrt D
  let r := (⌈D⌉₊:ℝ)
  let s := log r/log z
  have hD1 : 1<D := by linarith
  have hD0 : 0<D := zero_lt_one.trans hD1
  have hZ0 : 0≤z := sqrt_nonneg D
  have hZsq : z^2=D := sq_sqrt hD0.le
  have hZ1 : 1<z := by
    by_contra! hn
    nlinarith [mul_le_mul_of_nonneg_left hn hZ0]
  have hZD : z≤D := by nlinarith [mul_le_mul_of_nonneg_left hZ1.le hZ0]
  have hZlog : 0<log z := log_pos hZ1
  have hR : D≤r := Nat.le_ceil D
  have hR2 : r≤D^2 := by
    have hCeil : r < D+1 := Nat.ceil_lt_add_one hD0.le
    nlinarith [sq_nonneg (D-2)]
  have hRealLog : log D≤log r := log_le_log hD0 hR
  have hRealLogUpper : log r≤2*log D := by
    calc
      log r≤ log (D^2) := log_le_log (hD0.trans_le hR) hR2
      _=_ := by rw [Real.log_pow]; norm_num
  have hLogz : log z=log D/2 := Real.log_sqrt hD0.le
  have hsLo : 2≤ s := (le_div_iff₀ hZlog).mpr (by linarith)
  have hsHi : s≤4 := (div_le_iff₀ hZlog).mpr (by linarith)
  have hPowBudget : s^13≤log r := (pow_le_pow_left₀ (by linarith) hsHi 13).trans (hLg.trans hRealLog)
  have hPrimes : ∀ p ∈ B,p.Prime := fun p hp => (hB p hp).1
  obtain ⟨S,hCarrier,hν⟩ := h2Weight_boundingSieve B (fun p hp => ⟨(hB p hp).1,(hB p hp).2.1⟩)
  have hCut (p : ℕ) (hp : p∈S.prodPrimes.primeFactors) : (p:ℝ)<z := (hB p (hCarrier ▸ hp)).2.2
  have hBound := hResult S K' (le_max_right _ _) (h2Weight_localProduct hCarrier hν hPrimes hK hDim)
    D z hD1 hZ1 hZD hCut hsLo hPowBudget (hLexp.trans hRealLog) true
  have hVeq := h2Weight_terminalVolume hCarrier (fun p hp => (hB p hp).2.2) hν
  have hV : 0≤∏ p∈B,(1-1/((p:ℝ)-1)) := prod_nonneg fun p hp =>
    sub_nonneg.mpr (h2Weight_primeDensityBounds (hB p hp).2.1).2.le
  have hRoseq :
      (∑ T∈S.prodPrimes.primeFactors.powerset,
        (if ((T.prod id:ℕ):ℝ)<D ∧ (∀ p∈T, let U:=T.filter (p≤·);
          U.card%2=1 → ((U.prod id:ℕ):ℝ)*(p:ℝ)^2<D)
          then (-1:ℝ)^T.card else 0)*∏ p∈T,S.nu p) =
        ∑ T∈B.powerset,(if ((T.prod id:ℕ):ℝ)<D ∧ (∀ p∈T, let U:=T.filter (p≤·);
          ¬Even U.card → ((U.prod id:ℕ):ℝ)*(p:ℝ)^2<D) then (if Even T.card then (1:ℝ) else -1) else 0) *
          ∏ p∈T, (1/((p:ℝ)-1)) := by
    rw [hCarrier]
    have hParity (n : ℕ) : n%2=1 ↔ ¬ Even n := by rw [Nat.even_iff]; omega
    apply sum_congr rfl
    intro T hT
    rw [neg_one_pow_eq_ite]
    simp only [hParity]
    exact congrArg (_ * ·) (prod_congr rfl (fun p hp => hν p (mem_powerset.mp hT hp)))
  have hExp : exp (-s)≤1 := by
    rw [← exp_zero]
    exact exp_le_exp.mpr (by linarith)
  have hNegativePower : (log r)^(-(1/3:ℝ))≤(log D)^(-(1/3:ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (log_pos hD1) hRealLog (by norm_num)
  have hPrice0 : 0≤exp (sqrt K')*(log r)^(-(1/3:ℝ)) :=
    mul_nonneg (exp_pos _).le (Real.rpow_nonneg ((log_pos hD1).le.trans hRealLog) _)
  have htUniform : C*exp (-s)*(exp (sqrt K')*(log r)^(-(1/3:ℝ)))≤t := calc
    _≤(C*1)*(exp (sqrt K')*(log D)^(-(1/3:ℝ))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hExp hC.le)
        (mul_le_mul_of_nonneg_left hNegativePower (exp_pos _).le) hPrice0 (by positivity)
    _=C*exp (sqrt K')*(log D)^(-(1/3:ℝ)) := by ring
    _≤t := htCost.le
  simp only [if_true] at hBound
  rw [hVeq,hRoseq,hCarrier] at hBound
  have hOdd : (2*B.card+1)%2=1 := by omega
  simp only [hOdd] at hBound
  let L : ℕ → ℝ → ℝ := Nat.rec (motive := fun _ => ℝ → ℝ) (fun _ => 0) (fun n f s =>
    if n=0 then s⁻¹*(3-min s 3) else s⁻¹*∫ x in
      min (max s (2+(((n+1)%2:ℕ):ℝ))) (2+((n+1:ℕ):ℝ))..(2+((n+1:ℕ):ℝ)), f (x-1))
  let J (m : ℕ) (s : ℝ) := ∑ n ∈ Finset.Icc 1 (2*m+1), if n%2=1 then L n s else 0
  let V (S : Finset ℕ) := ∏ p ∈ S, (1-1/((p:ℝ)-1))
  let R (D : ℝ) (S : Finset ℕ) := ∑ t ∈ S.powerset,
    (if ((t.prod id : ℕ):ℝ)<D ∧ (∀ p ∈ t, let J := t.filter (p≤·)
        ¬Even J.card → ((J.prod id : ℕ):ℝ)*(p:ℝ)^2<D)
      then (if Even t.card then (1:ℝ) else -1) else 0) * ∏ p ∈ t, (1/((p:ℝ)-1))
  refine ⟨B.card,?_⟩
  change R D B ≤ V B*(1+J B.card s+t)
  have hNonAbs : R D B - V B ≤ V B*(J B.card s+t) :=
    (le_abs_self _).trans (hBound.trans
    ((mul_le_mul_of_nonneg_left (min_le_left _ _) hV).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right htUniform _) hV)))
  calc
    _ ≤ V B*(J B.card s+t)+V B := sub_le_iff_le_add.mp hNonAbs
    _ = _ := by
      generalize V B = v
      generalize J B.card s = j
      ring
end

section
/- Compare the two equivalent parity recursions and restrict to the rounded cutoff. -/
-- Credit: @ZJU-LAPUTA
-- The moving-range implication uses the power budget from goldbach-lean (Apache-2.0, 9d4c3a4).

open Filter Finset Real
open Set (Ioi Ioc)
open scoped BigOperators Classical Interval Topology

section

private theorem sieveVolumeRatio (S : BoundingSieve) {x y : ℝ} (hxy : x ≤ y) :
    let P := S.prodPrimes.primeFactors
    let V (z : ℝ) := ∏ p ∈ P.filter (fun p : ℕ => (p:ℝ)<z), (1-S.nu p)
    V x / V y = ∏ p ∈ P.filter (fun p : ℕ => x≤(p:ℝ) ∧ (p:ℝ)<y), (1-S.nu p)⁻¹ := by
  dsimp only
  let A := S.prodPrimes.primeFactors.filter (fun p : ℕ => (p:ℝ)<x)
  let B := S.prodPrimes.primeFactors.filter (fun p : ℕ => x≤(p:ℝ) ∧ (p:ℝ)<y)
  let Y := S.prodPrimes.primeFactors.filter (fun p : ℕ => (p:ℝ)<y)
  have hDis : Disjoint A B := Finset.disjoint_left.mpr (fun p hp hq =>
    (not_lt_of_ge (mem_filter.mp hq).2.1) (mem_filter.mp hp).2)
  have hPart : Y=A∪B := by
    ext p
    simp only [Y,A,B,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro ⟨hp,hpy⟩
      exact if hpx : (p:ℝ)<x then Or.inl ⟨hp,hpx⟩ else Or.inr ⟨hp,le_of_not_gt hpx,hpy⟩
    · rintro (⟨hp,hpx⟩|⟨hp,_,hpy⟩)
      · exact ⟨hp,hpx.trans_le hxy⟩
      · exact ⟨hp,hpy⟩
  have hA : (∏ p ∈ A, (1-S.nu p)) ≠ 0 := by
    apply ne_of_gt
    apply Finset.prod_pos
    intro p hp
    have hm := Nat.mem_primeFactors.mp (mem_filter.mp hp).1
    exact sub_pos.mpr (S.nu_lt_one_of_prime p hm.1 hm.2.1)
  change (∏ p ∈ A, (1-S.nu p)) / (∏ p ∈ Y, (1-S.nu p)) = _
  rw [hPart,Finset.prod_union hDis,div_mul_eq_div_div,div_self hA,one_div,Finset.prod_inv_distrib]

private theorem sieveAtRoundedCutoff {D s : ℝ} (hD : 0<D) (hs : 1≤ s)
    (hBudget : s^13≤log D) (hLog : exp 1≤log D) :
    s≤(log D)^(1/12:ℝ)*log (log (27*D)) := by
  have hs0 : 0≤ s := by linarith
  have hPow : s^12≤ s^13 := by
    simpa only [mul_one,←pow_succ] using mul_le_mul_of_nonneg_left hs (pow_nonneg hs0 12)
  have hRoot := Real.rpow_le_rpow (pow_nonneg hs0 12) (hPow.trans hBudget)
    (by norm_num : 0≤(1/12:ℝ))
  rw [←Real.rpow_natCast_mul hs0 12 (1/12)] at hRoot
  norm_num at hRoot
  have hLog' : log D≤log (27*D) := Real.log_le_log hD (by linarith)
  have hLogLog : 1≤log (log (27*D)) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (hLog.trans hLog')
  exact hRoot.trans (by simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hLogLog (Real.rpow_nonneg (lt_of_lt_of_le (exp_pos 1) hLog).le _))

private theorem sieveCutoffFactor {u s : ℝ} (hs : 0<s) (hu : s^13≤u) :
    (1+s^12/u)^s≤exp 1 := by
  have hu0 : 0<u := (pow_pos hs 13).trans_le hu
  have hRatio : s^12/u≤1/s := by
    apply (div_le_div_iff₀ hu0 hs).mpr
    simpa only [one_mul,←pow_succ] using hu
  have hBase : 1+s^12/u≤exp (1/s) :=
    (add_le_add le_rfl hRatio).trans (by simpa only [add_comm] using Real.add_one_le_exp (1/s))
  apply (Real.rpow_le_rpow (by positivity) hBase hs.le).trans_eq
  rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  congr 1
  field_simp

private theorem sieveParityCarrier (n : ℕ) :
    (Finset.Icc 1 n).filter (fun i : ℕ => i%2=n%2) =
      (Finset.range (n+1)).filter (fun i : ℕ => 1 ≤ i ∧ i%2=n%2) := by
  ext i
  simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_range]
  omega

private theorem sieveDiscreteLayerEq (S : BoundingSieve) (n : ℕ) :
    let P (S : BoundingSieve) := S.prodPrimes.primeFactors
    let V S (s : ℝ) := ∏ p ∈ (P S).filter (fun p : ℕ => (p:ℝ) < s), (1-S.nu p)
    let left : ℕ → ℕ → ℕ → ℝ := Nat.rec (fun _ _ => 0) (fun n f D z => 
      ∑ p ∈ ((P S).filter (· < z)).filter (fun p => if n=0 then D ≤ p^3 else
        D ≤ p^(n+3) ∧ (Odd (n+1) → p^3 < D)), S.nu p*(if n=0 then V S p else f (D ⌈/⌉ p) p))
    let right : ℕ → ℕ → ℕ → ℝ := Nat.rec (fun _ _=> 0) (fun m f D z=> ∑ p∈P S with p < z ∧ D ≤ p^(m+3) ∧ (0 < m → Odd (m+1) → p^3 < D),
        S.nu p*(if m=0 then V S p else f (D ⌈/⌉ p) p))
    ∀ D z, left n D z = right n D z := by
  dsimp only
  induction n with
  | zero => intro D z; rfl
  | succ n ih =>
    intro D z
    change (∑ p ∈ _ , _ ) = ∑ p ∈ _, _
    apply sum_congr
    · ext p
      simp only [mem_filter]
      by_cases hn : n=0
      · subst n; simp [and_assoc]
      · simp only [hn,if_false,Nat.pos_of_ne_zero hn,true_implies]
        tauto
    · intro p hp
      by_cases hn : n=0
      · subst n; rfl
      · simp only [hn,if_false]
        exact congrArg (S.nu p * ·) (ih (D ⌈/⌉ p) p)

private theorem sieveContinuousLayerEq (n : ℕ) :
    let left : ℕ → ℝ → ℝ := Nat.rec (fun _ => 0) (fun n f s => 
      if n=0 then s⁻¹*(3-min s 3) else s⁻¹*∫ t in
      min (max s (2+(((n+1)%2:ℕ):ℝ))) (2+((n+1:ℕ):ℝ))..(2+((n+1:ℕ):ℝ)), f (t-1))
    let right : ℕ → ℝ → ℝ := Nat.rec (fun _=> 0) (fun m f x=> if m=0 then (3-min x 3)/x else
        let a : ℝ := (m:ℝ)+3
        x⁻¹*∫ t in min (max x (2+(((m+1)%2:ℕ):ℝ))) a..a,f (t-1))
    ∀ s, left n s = right n s := by
  dsimp only
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    by_cases hn : n=0
    · subst n
      dsimp
      rw [div_eq_mul_inv,mul_comm]
    · have hh : 2+((n+1:ℕ):ℝ)=(n:ℝ)+3 := by push_cast; ring
      simp only [hn,if_false,hh]
      congr 1
      exact intervalIntegral.integral_congr (fun t _ => ih (t-1))

private theorem sieveReduceMovingRange
    (moving :
      let e (b : Bool) : ℝ := if b then 1 else 0
      let W (F : Bool → ℝ → ℝ) b s := s^2*F b s
      let R F := ∀ b, ContinuousOn (F b) (Ioi 0) ∧ (∀ s > 0,0 < F b s) ∧ 
        (∀ s∈Ioc 0 (2+e b),W F b s=2-e b) ∧ 
        (∀ s > 2+e b,HasDerivAt (W F b) (-s*F (!b) (s-1)) s) ∧ 
        Tendsto (W F b) atTop (𝓝 0) ∧ ∃ C ≥ 0,∀ᶠ s in atTop,|F b s| ≤ C*exp (-s)
      let P (S : BoundingSieve) := S.prodPrimes.primeFactors
      let V S (z : ℝ) := ∏ p ∈ (P S).filter (fun p : ℕ => (p:ℝ) < z), (1-S.nu p)
      let T S n D z := ∑ i∈Icc 1 n with i%2=n%2,
        Nat.rec (fun _ _=> 0) (fun m f D z=> ∑ p∈P S with p < z ∧ D ≤ p^(m+3) ∧ (0 < m → Odd (m+1) → p^3 < D),
          S.nu p*(if m=0 then V S p else f (D ⌈/⌉ p) p)) i D z
      let dim S K := ∀ x y : ℝ,2 ≤ x → x ≤ y → V S x/V S y ≤ log y/log x*(1+K/log x)
      let σ (D d : ℝ) := (log D)^(1/d)*log (log (27*D))
      let U (D d s : ℝ) := 1+s^d/log D
      let z (D : ℕ) (s : ℝ) := ⌈(D:ℝ)^(1/s)⌉₊
      let J n s := ∑ i∈Icc 1 n with i%2=n%2,
        Nat.rec (fun _=> 0) (fun m f x=> if m=0 then (3-min x 3)/x else
          let a : ℝ := (m:ℝ)+3
          x⁻¹*∫ t in min (max x (2+(((m+1)%2:ℕ):ℝ))) a..a,f (t-1)) i s
      ∀ F,R F → ∃ C ≥ 3,∀ S K,2 ≤ K → dim S K → ∀ (N D : ℕ) s,1 ≤ N → 2 ≤ D → 2 ≤ s → s ≤ σ D 12 → 2 ≤ z D s → 
        T S N D (z D s) ≤ V S (z D s)*(J N s+C*exp (sqrt K)*(U D 12 s)^s*s*F (decide (Odd N)) s*(log D)^(-(1/3:ℝ)))) :
    let P (S : BoundingSieve) := S.prodPrimes.primeFactors
    let V S (s : ℝ) := ∏ p ∈ (P S).filter (fun p : ℕ => (p:ℝ) < s), (1-S.nu p)
    let v (S : BoundingSieve) : ℕ → ℕ → ℕ → ℝ := Nat.rec (fun _ _ => 0) (fun n f D z => 
      ∑ p ∈ ((P S).filter (· < z)).filter (fun p => if n=0 then D ≤ p^3 else
        D ≤ p^(n+3) ∧ (Odd (n+1) → p^3 < D)), S.nu p*(if n=0 then V S p else f (D ⌈/⌉ p) p))
    let T S N D z :=
      ∑ n∈(range (N+1)).filter (fun n => 1 ≤ n ∧ n%2=N%2), v S n D z
    let dim S K := ∀ x y : ℝ, 2 ≤ x → x ≤ y → 
      (∏ p ∈ (P S).filter (fun p : ℕ => x ≤ (p:ℝ) ∧ (p:ℝ) < y), (1-S.nu p)⁻¹) ≤ log y/log x*(1+K/log x)
    let L : ℕ → ℝ → ℝ := Nat.rec (fun _ => 0) (fun n f s => 
      if n=0 then s⁻¹*(3-min s 3) else s⁻¹*∫ t in
      min (max s (2+(((n+1)%2:ℕ):ℝ))) (2+((n+1:ℕ):ℝ))..(2+((n+1:ℕ):ℝ)), f (t-1))
    let J N s := ∑ n∈Icc 1 N, if n%2=N%2 then L n s else 0
    let a (b : Bool) : ℝ := if b then 1 else 0
    let W (F : Bool → ℝ → ℝ) b s := s^2*F b s
    let reg F := ∀ b, ContinuousOn (F b) (Ioi 0) ∧ (∀ s > 0,0 < F b s) ∧ 
      (∀ s∈Ioc 0 (2+a b), W F b s=2-a b) ∧ 
      (∀ s > 2+a b, HasDerivAt (W F b) (-s*F (!b) (s-1)) s) ∧ 
      Tendsto (W F b) atTop (𝓝 0) ∧ (∃ C ≥ 0, ∀ᶠ s in atTop, |F b s| ≤ C*exp (-s))
    ∀ F, reg F → ∃ C > 0, ∀ S K, 2 ≤ K → dim S K → ∀ N D : ℕ, 1 ≤ N → 2 ≤ D → ∀ s : ℝ,
      2 ≤ s → s^13 ≤ log D → exp 1 ≤ log D → let z := ⌈(D:ℝ)^(1/s)⌉₊; 2 ≤ z → 
      T S N D z ≤ V S z*(J N s+C*exp (sqrt K)*s*F (decide (Odd N)) s*(log D)^(-(1/3:ℝ))) := by
  dsimp only
  intro F hF
  obtain ⟨C,hC,h⟩ := moving F hF
  refine ⟨C*exp 1,by positivity,?_⟩
  intro S K hK hDim N D hN hD s hs hBudget hLog
  intro hz
  let z := ⌈(D:ℝ)^(1/s)⌉₊
  have hDim' (x y : ℝ) (hx : 2≤x) (hxy : x≤y) :
      (∏ p∈S.prodPrimes.primeFactors.filter (fun p : ℕ => (p:ℝ)<x), (1-S.nu p)) /
        (∏ p∈S.prodPrimes.primeFactors.filter (fun p : ℕ => (p:ℝ)<y), (1-S.nu p)) ≤
          log y/log x*(1+K/log x) := by
    rw [sieveVolumeRatio S hxy]
    exact hDim x y hx hxy
  have hD0 : 0<(D:ℝ) := by exact_mod_cast (by omega : 0<D)
  have hRaw := h S K hK hDim' N D s hN hD hs
    (sieveAtRoundedCutoff hD0 (by linarith) hBudget hLog) hz
  have hVolume : 0≤∏ p∈S.prodPrimes.primeFactors.filter (fun p : ℕ => (p:ℝ)<z), (1-S.nu p) := by
    apply Finset.prod_nonneg
    intro p hp
    have hPrime := Nat.mem_primeFactors.mp (mem_filter.mp hp).1
    exact sub_nonneg.mpr (S.nu_lt_one_of_prime p hPrime.1 hPrime.2.1).le
  have hF0 : 0≤F (decide (Odd N)) s := ((hF _).2.1 s (by linarith)).le
  have hFactor := sieveCutoffFactor (show 0<s by linarith) hBudget
  have hTerm :
      C*exp (sqrt K)*(1+s^(12:ℝ)/log D)^s*s*F (decide (Odd N)) s*(log D)^(-(1/3:ℝ)) ≤
        C*exp 1*exp (sqrt K)*s*F (decide (Odd N)) s*(log D)^(-(1/3:ℝ)) := by
    have hExponent : (12:ℝ) = ((12:ℕ):ℝ) := by norm_num
    rw [hExponent,Real.rpow_natCast]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using
      mul_le_mul_of_nonneg_left hFactor
        (show 0≤C*exp (sqrt K)*s*F (decide (Odd N)) s*(log D)^(-(1/3:ℝ)) by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl hTerm) hVolume)
  rw [←sieveParityCarrier, ←Finset.sum_filter]
  simp_rw [sieveDiscreteLayerEq, sieveContinuousLayerEq]
  exact hRaw

end
end

section
open Filter Finset MeasureTheory Real Set intervalIntegral
open scoped BigOperators Classical Interval Topology Asymptotics ArithmeticFunction.Moebius ArithmeticFunction.zeta

/- The dimension-one prime-sum comparison by summation by parts. -/
-- Credit: @ZJU-LAPUTA
-- Adapted Apache-2.0 Lean material from subfish-zhou/goldbach-lean, revision 9d4c3a4.

set_option maxHeartbeats 18000000 in
theorem OMA.sievePrimeSum
    {S : BoundingSieve} {D z v w s τ σ K : ℝ} {H : ℝ → ℝ}
    (hD : 1 < D) (hz2 : 2 ≤ z) (hv2 : 2 ≤ v) (hw2 : 2 ≤ w)
    (hwv : w ≤ v) (hvz : v ≤ z)
    (hz : z = D ^ (1 / s)) (hv : v = D ^ (1 / τ))
    (hw : w = D ^ (1 / σ))
    (hHcont : Continuous H)
    (hH0 : ∀ t ∈ Set.Icc τ σ, 0 ≤ H t)
    (hHt : AntitoneOn (fun t => H t * t) (Set.Icc τ σ))
    (hK : 2 ≤ K) (hlocal : (∀ a b : ℝ, 2≤a → a≤b →
      (∏ p ∈ S.prodPrimes.primeFactors.filter (fun p : ℕ => a≤(p:ℝ) ∧ (p:ℝ)<b), (1-S.nu p)⁻¹) ≤
        Real.log b/Real.log a*(1+K/Real.log a))) :
    (∑ p ∈ S.prodPrimes.primeFactors.filter (fun p : ℕ => w≤(p:ℝ) ∧ (p:ℝ)<v),
      S.nu p * (∏ q ∈ S.prodPrimes.primeFactors.filter (fun q : ℕ => p≤q ∧ (q:ℝ)<z),
        (1-S.nu q)⁻¹) * H (Real.log D/Real.log p)) ≤
      (1 / s) * (∫ t in τ..σ, H t) +
        (6 * K ^ 2 * H τ / Real.log w) * (τ / s) := by
  let adjacentSum (term : ℝ → ℝ → ℝ) : List ℝ → ℝ :=
    List.rec (motive := fun _ => ℝ) 0 (fun x xs tail =>
      match xs with | [] => 0 | y :: _ => term x y + tail)
  have hasDerivAt_log_div_log {D x : ℝ} (hx : x ≠ 0) (hlogx : Real.log x ≠ 0) :
      HasDerivAt (fun y : ℝ => Real.log D / Real.log y)
        (- Real.log D / (x * (Real.log x) ^ 2)) x := by
    convert ((hasDerivAt_const x (Real.log D)).div
      (Real.hasDerivAt_log hx) hlogx) using 1 <;> try rfl
    ring
  have stieltjesMainTerm_changeOfVariables
      {D w z s σ : ℝ} {H : ℝ → ℝ}
      (hD : 1 < D) (hs : 0 < s) (hsσ : s ≤ σ)
      (hz : z = D ^ (1 / s)) (hw : w = D ^ (1 / σ))
      (hH : Continuous H) :
      (∫ x in w..z,
        H (Real.log D / Real.log x) *
          (Real.log z / (x * (Real.log x) ^ 2))) =
        (1 / s) * ∫ t in s..σ, H t := by
    have hσ : 0 < σ := hs.trans_le hsσ
    have hD0 : 0 < D := lt_trans (by norm_num) hD
    have hlogD : Real.log D ≠ 0 := ne_of_gt (Real.log_pos hD)
    have hzpos : 0 < z := by rw [hz]; positivity
    have hwpos : 0 < w := by rw [hw]; positivity
    have hlogz : Real.log z = Real.log D / s := by
      rw [hz, Real.log_rpow hD0]
      ring
    have hlogw : Real.log w = Real.log D / σ := by
      rw [hw, Real.log_rpow hD0]
      ring
    have hz1 : 1 < z := by
      rw [hz]
      exact Real.one_lt_rpow hD (by positivity)
    have hw1 : 1 < w := by
      rw [hw]
      exact Real.one_lt_rpow hD (by positivity)
    have hwz : w ≤ z := by
      rw [hw, hz]
      exact Real.rpow_le_rpow_of_exponent_le hD.le
        (one_div_le_one_div_of_le hs hsσ)
    let f : ℝ → ℝ := fun x => Real.log D / Real.log x
    let f' : ℝ → ℝ := fun x => - Real.log D / (x * (Real.log x) ^ 2)
    have hf : ∀ x ∈ [[w, z]], HasDerivAt f (f' x) x := by
      intro x hx
      have hxIcc : x ∈ Icc w z := by simpa [uIcc_of_le hwz] using hx
      have hx1 : 1 < x := hw1.trans_le hxIcc.1
      exact hasDerivAt_log_div_log (ne_of_gt (lt_trans (by norm_num) hx1))
        (ne_of_gt (Real.log_pos hx1))
    have hf' : ContinuousOn f' [[w, z]] := by
      intro x hx
      have hxIcc : x ∈ Icc w z := by simpa [uIcc_of_le hwz] using hx
      have hx1 : 1 < x := hw1.trans_le hxIcc.1
      have hx0 : x ≠ 0 := ne_of_gt (lt_trans (by norm_num) hx1)
      have hlogx : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx1)
      apply ContinuousAt.continuousWithinAt
      dsimp [f']
      exact continuousAt_const.div
        (continuousAt_id.mul ((Real.continuousAt_log hx0).pow 2))
        (mul_ne_zero hx0 (pow_ne_zero 2 hlogx))
    have hsubst := intervalIntegral.integral_comp_mul_deriv hf hf' hH
    have hfw : f w = σ := by
      dsimp [f]
      rw [hlogw]
      field_simp
    have hfz : f z = s := by
      dsimp [f]
      rw [hlogz]
      field_simp
    rw [hfw, hfz] at hsubst
    calc
      (∫ x in w..z,
          H (Real.log D / Real.log x) *
            (Real.log z / (x * (Real.log x) ^ 2))) =
          (-1 / s) * ∫ x in w..z, (H ∘ f) x * f' x := by
            rw [← intervalIntegral.integral_const_mul]
            apply intervalIntegral.integral_congr
            intro x hx
            dsimp [f, f']
            rw [hlogz]
            field_simp
      _ = (-1 / s) * ∫ t in σ..s, H t := by rw [hsubst]
      _ = (1 / s) * ∫ t in s..σ, H t := by
        rw [intervalIntegral.integral_symm]
        ring
  let finiteNodeAtomSum (R g : ℝ → ℝ) := adjacentSum (fun x y => (R x-R y)*g x)
  have finiteNodeAtomSum_cons (R g : ℝ → ℝ) (x y : ℝ) (xs : List ℝ) :
      finiteNodeAtomSum R g (x :: y :: xs) = (R x-R y)*g x + finiteNodeAtomSum R g (y :: xs) := rfl
  let finiteNodeVariationSum (E g : ℝ → ℝ) := adjacentSum (fun x y => E y*(g y-g x))
  have finiteNodeVariationSum_cons (E g : ℝ → ℝ) (x y : ℝ) (xs : List ℝ) :
      finiteNodeVariationSum E g (x :: y :: xs) = E y*(g y-g x) + finiteNodeVariationSum E g (y :: xs) := rfl
  have finiteNodeAbel 
      (R g : ℝ → ℝ) (w z : ℝ) (interior : List ℝ) :
      finiteNodeAtomSum R g (w :: interior ++ [z]) =
        R w * g w - R z * g z +
          finiteNodeVariationSum R g (w :: interior ++ [z]) := by
    induction interior generalizing w with
    | nil =>
        simp [finiteNodeAtomSum, finiteNodeVariationSum, adjacentSum]
        ring
    | cons x xs ih =>
        simp only [List.cons_append]
        rw [finiteNodeAtomSum_cons, finiteNodeVariationSum_cons]
        have htail := ih x
        simp only [List.cons_append] at htail
        rw [htail]
        ring
  let finiteNodeStieltjesSum (R g : ℝ → ℝ) := adjacentSum (fun x y => g x*(R x-R y))
  have finiteNodeStieltjesSum_cons (R g : ℝ → ℝ) (x y : ℝ) (xs : List ℝ) :
      finiteNodeStieltjesSum R g (x :: y :: xs) = g x*(R x-R y) + finiteNodeStieltjesSum R g (y :: xs) := rfl
  have finiteNodeStieltjesSum_eq_atomSum 
      (F g : ℝ → ℝ) (nodes : List ℝ) :
      finiteNodeStieltjesSum F g nodes = finiteNodeAtomSum F g nodes := by
    induction nodes with
    | nil => rfl
    | cons x xs ih =>
        cases xs with
        | nil => rfl
        | cons y ys =>
            rw [finiteNodeStieltjesSum_cons, finiteNodeAtomSum_cons, ih]
            ring
  have finiteNodeVariationSum_add 
      (F E g : ℝ → ℝ) (nodes : List ℝ) :
      finiteNodeVariationSum (fun x => F x + E x) g nodes =
        finiteNodeVariationSum F g nodes + finiteNodeVariationSum E g nodes := by
    induction nodes with
    | nil => simp [finiteNodeVariationSum, adjacentSum]
    | cons x xs ih =>
        cases xs with
        | nil => simp [finiteNodeVariationSum, adjacentSum]
        | cons y ys =>
            simp only [finiteNodeVariationSum_cons, ih]
            ring
  let finiteNodeLogRatio (z x : ℝ) : ℝ :=
    Real.log z / Real.log x
  let finiteNodeMainRatioSum
      (z : ℝ) (g : ℝ → ℝ) (nodes : List ℝ) : ℝ :=
    finiteNodeStieltjesSum (finiteNodeLogRatio z) g nodes
  have finiteNodeMainRatio_boundary_variation
      (w u z : ℝ) (interior : List ℝ) (g : ℝ → ℝ) :
      finiteNodeLogRatio z w * g w - finiteNodeLogRatio z u * g u +
          finiteNodeVariationSum (finiteNodeLogRatio z) g
            (w :: interior ++ [u]) =
        finiteNodeMainRatioSum z g (w :: interior ++ [u]) := by
    dsimp only [finiteNodeMainRatioSum]
    rw [finiteNodeStieltjesSum_eq_atomSum, finiteNodeAbel]
  have finiteNodeAbel_mainRatio_errorVariation
      (R E g : ℝ → ℝ) (w u z : ℝ) (interior : List ℝ)
      (hR : ∀ x, R x = finiteNodeLogRatio z x + E x) :
      finiteNodeAtomSum R g (w :: interior ++ [u]) =
        finiteNodeMainRatioSum z g (w :: interior ++ [u]) +
          (E w * g w - E u * g u +
            finiteNodeVariationSum E g (w :: interior ++ [u])) := by
    let M : ℝ → ℝ := finiteNodeLogRatio z
    have hfun : R = fun x => M x + E x := by
      funext x
      exact hR x
    calc
      finiteNodeAtomSum R g (w :: interior ++ [u]) =
          R w * g w - R u * g u +
            finiteNodeVariationSum R g (w :: interior ++ [u]) :=
        finiteNodeAbel R g w u interior
      _ = (M w * g w - M u * g u +
            finiteNodeVariationSum M g (w :: interior ++ [u])) +
          (E w * g w - E u * g u +
            finiteNodeVariationSum E g (w :: interior ++ [u])) := by
        rw [hfun, finiteNodeVariationSum_add]
        ring
      _ = finiteNodeMainRatioSum z g (w :: interior ++ [u]) +
          (E w * g w - E u * g u +
            finiteNodeVariationSum E g (w :: interior ++ [u])) := by
        rw [finiteNodeMainRatio_boundary_variation]
  have finiteNodeVariationSum_mono_of_pairwise
       (E B g : ℝ → ℝ) (nodes : List ℝ)
      (h : nodes.Pairwise (fun x y => E y * (g y - g x) ≤ B y * (g y - g x))) :
      finiteNodeVariationSum E g nodes ≤ finiteNodeVariationSum B g nodes := by
    induction nodes with
    | nil => rfl
    | cons x xs ih =>
        cases xs with
        | nil => rfl
        | cons y ys =>
            rw [finiteNodeVariationSum_cons, finiteNodeVariationSum_cons]
            exact add_le_add ((List.pairwise_cons.mp h).1 y (by simp))
              (ih (List.pairwise_cons.mp h).2)
  have finiteNodeVariationSum_smul_left
       (C : ℝ) (B g : ℝ → ℝ) (nodes : List ℝ) :
      finiteNodeVariationSum (fun x => C * B x) g nodes =
        C * finiteNodeVariationSum B g nodes := by
    induction nodes with
    | nil => simp [finiteNodeVariationSum, adjacentSum]
    | cons x xs ih =>
        cases xs with
        | nil => simp [finiteNodeVariationSum, adjacentSum]
        | cons y ys =>
            simp only [finiteNodeVariationSum_cons, ih]
            ring
  have finiteNodeAtomSum_le_telescope
       (R g t : ℝ → ℝ) (C : ℝ) (w z : ℝ) (interior : List ℝ)
      (h : (w :: interior ++ [z]).Pairwise
        (fun x y => (R x - R y) * g x ≤ C * (t x - t y))) :
      finiteNodeAtomSum R g (w :: interior ++ [z]) ≤ C * (t w - t z) := by
    induction interior generalizing w with
    | nil => simpa [finiteNodeAtomSum, adjacentSum] using h
    | cons x xs ih =>
        simp only [List.cons_append] at h ⊢
        have hfirst := (List.pairwise_cons.mp h).1 x (by simp)
        have htail := ih x (List.pairwise_cons.mp h).2
        change (R w - R x) * g w + finiteNodeAtomSum R g (x :: xs ++ [z]) ≤
          C * (t w - t z)
        calc
          (R w - R x) * g w + finiteNodeAtomSum R g (x :: xs ++ [z]) ≤
              C * (t w - t x) + C * (t x - t z) := add_le_add hfirst htail
          _ = C * (t w - t z) := by ring
  let M (z x : ℝ) := Real.log z / Real.log x
  let dens (z x : ℝ) := Real.log z / (x * (Real.log x)^2)
  have deriv_M {z x : ℝ} (hx : 1 < x) :
      HasDerivAt (M z) (- dens z x) x := by
    have hx0 : x ≠ 0 := ne_of_gt (zero_lt_one.trans hx)
    have hl : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx)
    have h := (Real.hasDerivAt_log hx0).inv hl |>.const_mul (Real.log z)
    have hd : Real.log z * (-x⁻¹ / Real.log x ^ 2) =
        -(Real.log z / (x * Real.log x ^ 2)) := by
      field_simp
    exact_mod_cast h.congr_deriv hd
  have dens_continuousOn {z x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
      ContinuousOn (dens z) (uIcc x y) := by
    rw [uIcc_of_le hxy]
    intro t ht
    have ht1 : 1 < t := hx.trans_le ht.1
    have ht0 : t ≠ 0 := ne_of_gt (zero_lt_one.trans ht1)
    have hlt : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht1)
    apply ContinuousAt.continuousWithinAt
    exact continuousAt_const.div
      (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2))
      (mul_ne_zero ht0 (pow_ne_zero 2 hlt))
  have M_sub_M_eq_integral {z x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
      M z x - M z y = ∫ t in x..y, dens z t := by
    have hderiv : ∀ t ∈ uIcc x y, HasDerivAt (M z) (- dens z t) t := by
      intro t ht
      rw [uIcc_of_le hxy] at ht
      exact deriv_M (hx.trans_le ht.1)
    have hint : IntervalIntegrable (fun t => - dens z t) volume x y :=
      (dens_continuousOn hx hxy).neg.intervalIntegrable
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [intervalIntegral.integral_neg] at h
    linarith
  have integrand_intervalIntegrable {z x y : ℝ} {g : ℝ → ℝ}
      (hx : 1 < x) (hxy : x ≤ y) (hg : MonotoneOn g (Icc x y)) :
      IntervalIntegrable (fun t => g t * dens z t) volume x y := by
    apply (show IntervalIntegrable g volume x y by
      apply MonotoneOn.intervalIntegrable
      simpa [uIcc_of_le hxy] using hg).mul_continuousOn
    exact dens_continuousOn hx hxy
  have local_mainRatio_le_integral {z x y : ℝ} {g : ℝ → ℝ}
      (hx : 1 < x) (hxy : x ≤ y) (hz : 1 < z)
      (hg : MonotoneOn g (Icc x y)) :
      g x * (M z x - M z y) ≤ ∫ t in x..y, g t * dens z t := by
    rw [M_sub_M_eq_integral hx hxy, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hxy
    · exact (dens_continuousOn hx hxy).const_mul (g x) |>.intervalIntegrable
    · exact integrand_intervalIntegrable hx hxy hg
    · intro t ht
      apply mul_le_mul_of_nonneg_right (hg (left_mem_Icc.mpr hxy) ht ht.1)
      exact div_nonneg (Real.log_pos hz).le
        (mul_nonneg (by linarith [hx, ht.1]) (sq_nonneg (Real.log t)))
  have finiteNodeMainRatioSum_le_integral
      {w z : ℝ} (g : ℝ → ℝ) (interior : List ℝ)
      (hw : 1 < w) (hwz : w ≤ z)
      (hnodes : (w :: interior ++ [z]).Pairwise (· ≤ ·))
      (hg : MonotoneOn g (Icc w z)) :
      finiteNodeMainRatioSum z g (w :: interior ++ [z]) ≤
        ∫ x in w..z, g x * (Real.log z / (x * (Real.log x) ^ 2)) := by
    change finiteNodeStieltjesSum (M z) g (w :: interior ++ [z]) ≤
      ∫ x in w..z, g x * dens z x
    have hz : 1 < z := hw.trans_le hwz
    induction interior generalizing w with
    | nil =>
        simpa [finiteNodeStieltjesSum, adjacentSum] using
          local_mainRatio_le_integral hw hwz hz hg
    | cons x xs ih =>
        have hnodes' := hnodes
        change (w :: (x :: (xs ++ [z]))).Pairwise (· ≤ ·) at hnodes'
        rw [List.pairwise_cons] at hnodes'
        have hwx : w ≤ x := hnodes'.1 x (by simp)
        have htail : (x :: xs ++ [z]).Pairwise (· ≤ ·) := hnodes'.2
        have htail' := htail
        change (x :: (xs ++ [z])).Pairwise (· ≤ ·) at htail'
        rw [List.pairwise_cons] at htail'
        have hxz : x ≤ z := htail'.1 z (by simp)
        have hx : 1 < x := hw.trans_le hwx
        have hgwx : MonotoneOn g (Icc w x) := by
          intro a ha b hb hab
          exact hg ⟨ha.1, ha.2.trans hxz⟩ ⟨hb.1, hb.2.trans hxz⟩ hab
        have hgxz : MonotoneOn g (Icc x z) := by
          intro a ha b hb hab
          exact hg ⟨hwx.trans ha.1, ha.2⟩ ⟨hwx.trans hb.1, hb.2⟩ hab
        calc
          finiteNodeStieltjesSum (M z) g (w :: x :: xs ++ [z]) =
              g w * (M z w - M z x) +
                finiteNodeStieltjesSum (M z) g (x :: xs ++ [z]) := rfl
          _ ≤ (∫ t in w..x, g t * dens z t) +
                (∫ t in x..z, g t * dens z t) :=
            add_le_add (local_mainRatio_le_integral hw hwx hz hgwx)
              (ih hx hxz htail hgxz)
          _ = ∫ t in w..z, g t * dens z t :=
            intervalIntegral.integral_add_adjacent_intervals
              (integrand_intervalIntegrable hw hwx hgwx)
              (integrand_intervalIntegrable hx hxz hgxz)
  have log_upper_endpoint
      {D s z : ℝ} (hD : 1 < D) (_hs : 0 < s)
      (hz : z = D ^ (1 / s)) :
      Real.log z = Real.log D / s := by
    have hD0 : 0 < D := zero_lt_one.trans hD
    rw [hz, Real.log_rpow hD0]
    ring
  have log_lower_endpoint
      {D σ w : ℝ} (hD : 1 < D) (_hσ : 0 < σ)
      (hw : w = D ^ (1 / σ)) :
      Real.log w = Real.log D / σ := by
    exact log_upper_endpoint hD _hσ hw
  have endpoints_order
      {D s σ w z : ℝ} (hD : 1 < D) (hs : 0 < s) (hsσ : s ≤ σ)
      (hz : z = D ^ (1 / s)) (hw : w = D ^ (1 / σ)) :
      1 < w ∧ w ≤ z := by
    have hσ : 0 < σ := hs.trans_le hsσ
    constructor
    · rw [hw]
      exact Real.one_lt_rpow hD (by positivity)
    · rw [hw, hz]
      exact Real.rpow_le_rpow_of_exponent_le hD.le
        (one_div_le_one_div_of_le hs hsσ)
  have log_div_log_mem_Icc
      {D s σ w z x : ℝ} (hD : 1 < D) (hs : 0 < s) (hsσ : s ≤ σ)
      (hz : z = D ^ (1 / s)) (hw : w = D ^ (1 / σ))
      (hx : x ∈ Set.Icc w z) :
      Real.log D / Real.log x ∈ Set.Icc s σ := by
    have hσ : 0 < σ := hs.trans_le hsσ
    have hord := endpoints_order hD hs hsσ hz hw
    have hx1 : 1 < x := hord.1.trans_le hx.1
    have hlogx : 0 < Real.log x := Real.log_pos hx1
    have hlogD : 0 < Real.log D := Real.log_pos hD
    have hlogw : Real.log w = Real.log D / σ :=
      log_lower_endpoint hD hσ hw
    have hlogz : Real.log z = Real.log D / s :=
      log_upper_endpoint hD hs hz
    have hlogwx : Real.log w ≤ Real.log x :=
      Real.strictMonoOn_log.monotoneOn
        (zero_lt_one.trans hord.1) (zero_lt_one.trans hx1) hx.1
    have hlogxz : Real.log x ≤ Real.log z :=
      Real.strictMonoOn_log.monotoneOn
        (zero_lt_one.trans hx1)
        (zero_lt_one.trans (lt_of_lt_of_le hord.1 hord.2)) hx.2
    constructor
    · rw [le_div_iff₀ hlogx]
      rw [hlogz] at hlogxz
      simpa [mul_comm] using (le_div_iff₀ hs).mp hlogxz
    · rw [div_le_iff₀ hlogx]
      rw [hlogw] at hlogwx
      simpa [mul_comm] using (div_le_iff₀ hσ).mp hlogwx
  have coordinate_at_upper
      {D s z : ℝ} (hD : 1 < D) (hs : 0 < s)
      (hz : z = D ^ (1 / s)) :
      Real.log D / Real.log z = s := by
    rw [log_upper_endpoint hD hs hz]
    have hs0 : s ≠ 0 := ne_of_gt hs
    have hlogD0 : Real.log D ≠ 0 := ne_of_gt (Real.log_pos hD)
    field_simp
  have coordinate_at_lower
      {D σ w : ℝ} (hD : 1 < D) (hσ : 0 < σ)
      (hw : w = D ^ (1 / σ)) :
      Real.log D / Real.log w = σ := by
    exact coordinate_at_upper hD hσ hw
  let HasDimensionOneLocalProductBound (S : BoundingSieve) (K : ℝ) : Prop :=
    ∀ z₁ z₂ : ℝ, 2 ≤ z₁ → z₁ ≤ z₂ →
      ∏ p ∈ S.prodPrimes.primeFactors.filter
          (fun p : ℕ => z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂),
          (1 - S.nu p)⁻¹ ≤
        Real.log z₂ / Real.log z₁ * (1 + K / Real.log z₁)
  let suzukiLocalRatio
      (S : BoundingSieve) (w z : ℝ) : ℝ :=
    ∏ p ∈ S.prodPrimes.primeFactors.filter
        (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z),
      (1 - S.nu p)⁻¹
  let suzukiDimensionOneError
      (S : BoundingSieve) (w z : ℝ) : ℝ :=
    suzukiLocalRatio S w z - Real.log z / Real.log w
  have suzukiDimensionOneError_le
      {S : BoundingSieve} {K w z : ℝ}
      (hlocal : HasDimensionOneLocalProductBound S K)
      (hw : 2 ≤ w) (hwz : w ≤ z) :
      suzukiDimensionOneError S w z ≤
        K / Real.log w * (Real.log z / Real.log w) := by
    have h := hlocal w z hw hwz
    unfold suzukiDimensionOneError suzukiLocalRatio
    calc
      (∏ p ∈ S.prodPrimes.primeFactors.filter
            (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z),
          (1 - S.nu p)⁻¹) - Real.log z / Real.log w ≤
        (Real.log z / Real.log w * (1 + K / Real.log w)) -
          Real.log z / Real.log w := sub_le_sub_right h _
      _ = K / Real.log w * (Real.log z / Real.log w) := by ring
  let suzukiLemmaEightSixPrimeSum
      (S : BoundingSieve) (D w z : ℝ) (H : ℝ → ℝ) : ℝ :=
    ∑ p ∈ S.prodPrimes.primeFactors.filter
        (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z),
      S.nu p *
        (∏ q ∈ S.prodPrimes.primeFactors.filter
          (fun q : ℕ => p ≤ q ∧ (q : ℝ) < z), (1 - S.nu q)⁻¹) *
        H (Real.log D / Real.log p)
  let suzukiSupportedPrimeNodes
      (S : BoundingSieve) (w z : ℝ) : List ℝ :=
    ((S.prodPrimes.primeFactors.filter
        (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z)).sort (· ≤ ·)).map
      (fun p : ℕ => (p : ℝ))
  let suzukiFiniteNodes
      (S : BoundingSieve) (w z : ℝ) : List ℝ :=
    w :: suzukiSupportedPrimeNodes S w z ++ [z]
  let suzukiFiniteNodeAtom
      (S : BoundingSieve) (z x y : ℝ) : ℝ :=
    suzukiLocalRatio S x z - suzukiLocalRatio S y z
  let suzukiFinitePrimeAtom
      (S : BoundingSieve) (z : ℝ) (p : ℕ) : ℝ :=
    S.nu p * suzukiLocalRatio S p z
  have suzukiFiniteNodeAtom_eq_primeAtom
      (S : BoundingSieve) (z y : ℝ) (p : ℕ)
      (hp : p ∈ S.prodPrimes.primeFactors) (hpz : (p : ℝ) < z)
      (hpy : (p : ℝ) < y)
      (hgap : ∀ q ∈ S.prodPrimes.primeFactors,
        p < q → (q : ℝ) < y → False) :
      suzukiFiniteNodeAtom S z p y = suzukiFinitePrimeAtom S z p := by
    classical
    let tail := S.prodPrimes.primeFactors.filter
      (fun q : ℕ => y ≤ (q : ℝ) ∧ (q : ℝ) < z)
    have hfilter :
        S.prodPrimes.primeFactors.filter
            (fun q : ℕ => (p : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) < z) =
          insert p tail := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_insert, tail]
      constructor
      · rintro ⟨hq, hpq, hqz⟩
        by_cases hqp : q = p
        · exact Or.inl hqp
        · right
          refine ⟨hq, ?_, hqz⟩
          have hpqNat : p ≤ q := by exact_mod_cast hpq
          have hpq' : p < q := lt_of_le_of_ne hpqNat (Ne.symm hqp)
          by_contra hqy
          exact hgap q hq hpq' (lt_of_not_ge hqy)
      · rintro (rfl | ⟨hq, hyq, hqz⟩)
        · exact ⟨hp, le_rfl, hpz⟩
        · exact ⟨hq, hpy.le.trans hyq, hqz⟩
    have hpnot : p ∉ tail := by
      simp [tail, not_le.mpr hpy]
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hp).2.1
    have hden : 1 - S.nu p ≠ 0 :=
      ne_of_gt (sub_pos.mpr (S.nu_lt_one_of_prime p hprime hpdiv))
    dsimp only [suzukiFiniteNodeAtom, suzukiFinitePrimeAtom, suzukiLocalRatio]
    rw [hfilter, Finset.prod_insert hpnot]
    field_simp
    ring
  have suzukiLocalRatio_self
      (S : BoundingSieve) (z : ℝ) :
      suzukiLocalRatio S z z = 1 := by
    have hempty :
        S.prodPrimes.primeFactors.filter
          (fun p : ℕ => z ≤ (p : ℝ) ∧ (p : ℝ) < z) = ∅ := by
      ext p
      simp
    dsimp only [suzukiLocalRatio]
    rw [hempty]
    simp
  let suzukiFiniteNodeAtomSum (S : BoundingSieve) (z : ℝ) (g : ℝ → ℝ) := adjacentSum (fun x y => suzukiFiniteNodeAtom S z x y*g x)
  have suzukiFiniteNodeAtomSum_cons (S : BoundingSieve) (z : ℝ) (g : ℝ → ℝ) (x y : ℝ) (xs : List ℝ) :
      suzukiFiniteNodeAtomSum S z g (x :: y :: xs) = suzukiFiniteNodeAtom S z x y*g x + suzukiFiniteNodeAtomSum S z g (y :: xs) := rfl
  have suzukiFiniteNodeAtomSum_eq
      (S : BoundingSieve) (z : ℝ) (g : ℝ → ℝ) (nodes : List ℝ) :
      suzukiFiniteNodeAtomSum S z g nodes =
        finiteNodeAtomSum (fun x => suzukiLocalRatio S x z) g nodes := rfl
  have suzukiFiniteNodeAtomSum_tail_eq_primeSum
      (S : BoundingSieve) (z : ℝ) (g : ℝ → ℝ) (x : ℕ)
      (hx : x ∈ S.prodPrimes.primeFactors) (hxz : (x : ℝ) < z) :
      ∀ s : Finset ℕ,
        s = S.prodPrimes.primeFactors.filter
          (fun q : ℕ => (x : ℝ) < (q : ℝ) ∧ (q : ℝ) < z) →
        suzukiFiniteNodeAtomSum S z g
            ((x : ℝ) :: (s.sort (· ≤ ·)).map (fun q : ℕ => (q : ℝ)) ++ [z]) =
          suzukiFinitePrimeAtom S z x * g x +
            ∑ q ∈ s, suzukiFinitePrimeAtom S z q * g q := by
    classical
    intro s
    revert x
    refine Finset.strongInductionOn s ?_
    intro s ih x hx hxz hs
    by_cases hne : s.Nonempty
    · let y : ℕ := s.min' hne
      have hy_mem : y ∈ s := Finset.min'_mem s hne
      have hy_data : y ∈ S.prodPrimes.primeFactors ∧
          (x : ℝ) < (y : ℝ) ∧ (y : ℝ) < z := by
        rw [hs] at hy_mem
        exact Finset.mem_filter.mp hy_mem
      have hxy_nat : x < y := by exact_mod_cast hy_data.2.1
      have hy_min : ∀ q ∈ s, y ≤ q := by
        intro q hq
        exact Finset.min'_le s q hq
      have hy_not : y ∉ s.erase y := by simp
      have hcons : Finset.cons y (s.erase y) hy_not = s := by
        ext q
        simp [hy_mem]
      have hsort : s.sort (· ≤ ·) = y :: (s.erase y).sort (· ≤ ·) := by
        calc
          s.sort (· ≤ ·) = (Finset.cons y (s.erase y) hy_not).sort (· ≤ ·) :=
            congrArg (fun t : Finset ℕ => t.sort (· ≤ ·)) hcons.symm
          _ = y :: (s.erase y).sort (· ≤ ·) :=
            Finset.sort_cons (· ≤ ·)
              (fun q hq => hy_min q (Finset.mem_of_mem_erase hq)) hy_not
      have hedge : suzukiFiniteNodeAtom S z x y = suzukiFinitePrimeAtom S z x := by
        apply suzukiFiniteNodeAtom_eq_primeAtom S z y x hx hxz hy_data.2.1
        intro q hq hxq hqy
        have hqs : q ∈ s := by
          rw [hs]
          exact Finset.mem_filter.mpr ⟨hq, by exact_mod_cast hxq, lt_trans (by exact_mod_cast hqy) hy_data.2.2⟩
        have hyq : y ≤ q := hy_min q hqs
        exact (not_lt_of_ge (by exact_mod_cast hyq : (y : ℝ) ≤ (q : ℝ))) hqy
      have herase : s.erase y = S.prodPrimes.primeFactors.filter
          (fun q : ℕ => (y : ℝ) < (q : ℝ) ∧ (q : ℝ) < z) := by
        ext q
        constructor
        · intro hq
          have hqs : q ∈ s := Finset.mem_of_mem_erase hq
          have hqne : q ≠ y := (Finset.mem_erase.mp hq).1
          have hyq : y < q := lt_of_le_of_ne (hy_min q hqs) (Ne.symm hqne)
          rw [hs] at hqs
          have hqd := Finset.mem_filter.mp hqs
          exact Finset.mem_filter.mpr ⟨hqd.1, by exact_mod_cast hyq, hqd.2.2⟩
        · intro hq
          have hqd := Finset.mem_filter.mp hq
          have hxy : (x : ℝ) < (y : ℝ) := hy_data.2.1
          have hqs : q ∈ s := by
            rw [hs]
            exact Finset.mem_filter.mpr ⟨hqd.1, lt_trans hxy hqd.2.1, hqd.2.2⟩
          exact Finset.mem_erase.mpr ⟨by
            intro hqy
            subst q
            exact (lt_irrefl (y : ℝ)) hqd.2.1, hqs⟩
      have herase_ssubset : s.erase y ⊂ s := Finset.erase_ssubset hy_mem
      have htail := ih (s.erase y) herase_ssubset y
        hy_data.1 hy_data.2.2 herase
      have htail' : suzukiFiniteNodeAtomSum S z g
            (↑y :: (((s.erase y).sort (· ≤ ·)).map
              (fun q : ℕ => (q : ℝ)) ++ [z])) =
          suzukiFinitePrimeAtom S z y * g y +
            ∑ q ∈ s.erase y, suzukiFinitePrimeAtom S z q * g q := by
        simpa only [List.cons_append] using htail
      rw [hsort]
      simp only [List.map_cons, List.cons_append]
      rw [suzukiFiniteNodeAtomSum_cons, hedge, htail']
      congr 1
      rw [add_comm, Finset.sum_erase_add s
        (fun q => suzukiFinitePrimeAtom S z q * g q) hy_mem]
    · have hs_empty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hgap : ∀ q ∈ S.prodPrimes.primeFactors,
          x < q → (q : ℝ) < z → False := by
        intro q hq hxq hqz
        have hqs : q ∈ s := by
          rw [hs]
          exact Finset.mem_filter.mpr ⟨hq, by exact_mod_cast hxq, hqz⟩
        simp [hs_empty] at hqs
      have hedge := suzukiFiniteNodeAtom_eq_primeAtom S z z x hx hxz hxz hgap
      simp [hs_empty, suzukiFiniteNodeAtomSum, hedge, adjacentSum]
  have suzukiFiniteNodeAtomSum_eq_lemmaEightSixPrimeSum
      (S : BoundingSieve) (D w z : ℝ) (H : ℝ → ℝ) (_hwz : w ≤ z) :
      suzukiFiniteNodeAtomSum S z (fun x => H (Real.log D / Real.log x))
          (suzukiFiniteNodes S w z) =
        suzukiLemmaEightSixPrimeSum S D w z H := by
    classical
    let carrier : Finset ℕ := S.prodPrimes.primeFactors.filter
      (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z)
    let g : ℝ → ℝ := fun x => H (Real.log D / Real.log x)
    change suzukiFiniteNodeAtomSum S z g
        (w :: (carrier.sort (· ≤ ·)).map (fun p : ℕ => (p : ℝ)) ++ [z]) = _
    by_cases hne : carrier.Nonempty
    · let p : ℕ := carrier.min' hne
      have hp_mem : p ∈ carrier := Finset.min'_mem carrier hne
      have hp_data : p ∈ S.prodPrimes.primeFactors ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z := by
        dsimp [carrier] at hp_mem
        exact Finset.mem_filter.mp hp_mem
      have hp_min : ∀ q ∈ carrier, p ≤ q := by
        intro q hq
        exact Finset.min'_le carrier q hq
      have hp_not : p ∉ carrier.erase p := by simp
      have hcons : Finset.cons p (carrier.erase p) hp_not = carrier := by
        ext q
        simp [hp_mem]
      have hsort : carrier.sort (· ≤ ·) = p :: (carrier.erase p).sort (· ≤ ·) := by
        calc
          carrier.sort (· ≤ ·) =
              (Finset.cons p (carrier.erase p) hp_not).sort (· ≤ ·) :=
            congrArg (fun t : Finset ℕ => t.sort (· ≤ ·)) hcons.symm
          _ = p :: (carrier.erase p).sort (· ≤ ·) :=
            Finset.sort_cons (· ≤ ·)
              (fun q hq => hp_min q (Finset.mem_of_mem_erase hq)) hp_not
      have hfilter :
          S.prodPrimes.primeFactors.filter
              (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < z) =
            S.prodPrimes.primeFactors.filter
              (fun q : ℕ => (p : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) < z) := by
        ext q
        constructor
        · intro hq
          have hqc : q ∈ carrier := by simpa [carrier] using hq
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1,
            by exact_mod_cast hp_min q hqc, (Finset.mem_filter.mp hq).2.2⟩
        · intro hq
          have hqd := Finset.mem_filter.mp hq
          exact Finset.mem_filter.mpr ⟨hqd.1, hp_data.2.1.trans hqd.2.1, hqd.2.2⟩
      have hfirst : suzukiFiniteNodeAtom S z w p = 0 := by
        unfold suzukiFiniteNodeAtom suzukiLocalRatio
        rw [hfilter]
        ring
      have herase : carrier.erase p = S.prodPrimes.primeFactors.filter
          (fun q : ℕ => (p : ℝ) < (q : ℝ) ∧ (q : ℝ) < z) := by
        ext q
        constructor
        · intro hq
          have hqc : q ∈ carrier := Finset.mem_of_mem_erase hq
          have hqne : q ≠ p := (Finset.mem_erase.mp hq).1
          have hpq : p < q := lt_of_le_of_ne (hp_min q hqc) (Ne.symm hqne)
          have hqd : q ∈ S.prodPrimes.primeFactors ∧ w ≤ (q : ℝ) ∧ (q : ℝ) < z := by
            simpa [carrier] using hqc
          exact Finset.mem_filter.mpr ⟨hqd.1, by exact_mod_cast hpq, hqd.2.2⟩
        · intro hq
          have hqd := Finset.mem_filter.mp hq
          have hqc : q ∈ carrier := by
            dsimp [carrier]
            exact Finset.mem_filter.mpr ⟨hqd.1,
              hp_data.2.1.trans (le_of_lt hqd.2.1), hqd.2.2⟩
          exact Finset.mem_erase.mpr ⟨by
            intro hqp
            subst q
            exact (lt_irrefl (p : ℝ)) hqd.2.1, hqc⟩
      have htail := suzukiFiniteNodeAtomSum_tail_eq_primeSum S z g p
        hp_data.1 hp_data.2.2 (carrier.erase p) herase
      rw [hsort]
      simp only [List.map_cons, List.cons_append]
      rw [suzukiFiniteNodeAtomSum_cons, hfirst, zero_mul, zero_add]
      have htail' : suzukiFiniteNodeAtomSum S z g
            (↑p :: (((carrier.erase p).sort (· ≤ ·)).map
              (fun q : ℕ => (q : ℝ)) ++ [z])) =
          suzukiFinitePrimeAtom S z p * g p +
            ∑ q ∈ carrier.erase p, suzukiFinitePrimeAtom S z q * g q := by
        simpa only [List.cons_append] using htail
      rw [htail']
      rw [add_comm, Finset.sum_erase_add carrier
        (fun q => suzukiFinitePrimeAtom S z q * g q) hp_mem]
      unfold suzukiFinitePrimeAtom suzukiLocalRatio
      unfold suzukiLemmaEightSixPrimeSum
      simp [carrier, g, Nat.cast_le, mul_assoc]
    · have hc_empty : carrier = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hw_filter : S.prodPrimes.primeFactors.filter
          (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z) = ∅ := by
        simpa [carrier] using hc_empty
      have hz_filter : S.prodPrimes.primeFactors.filter
          (fun p : ℕ => z ≤ (p : ℝ) ∧ (p : ℝ) < z) = ∅ := by
        ext p
        simp
      have hedge : suzukiFiniteNodeAtom S z w z = 0 := by
        unfold suzukiFiniteNodeAtom suzukiLocalRatio
        rw [hw_filter, hz_filter]
        simp
      simp [hc_empty, carrier, suzukiFiniteNodeAtomSum, hedge, suzukiLemmaEightSixPrimeSum, adjacentSum]
  have transformedH_monotoneOn
      {D w z s σ : ℝ} {H : ℝ → ℝ}
      (hD : 1 < D) (hw : 1 < w) (_hwz : w ≤ z)
      (hcoord : ∀ x ∈ Set.Icc w z, Real.log D / Real.log x ∈ Set.Icc s σ)
      (hH : ∀ t ∈ Set.Icc s σ, 0 ≤ H t)
      (hHt : AntitoneOn (fun t => H t * t) (Set.Icc s σ)) :
      MonotoneOn (fun x => H (Real.log D / Real.log x)) (Set.Icc w z) := by
    intro x hx y hy hxy
    have hx1 : 1 < x := lt_of_lt_of_le hw hx.1
    have hy1 : 1 < y := lt_of_lt_of_le hx1 hxy
    have hlogD : 0 < Real.log D := Real.log_pos hD
    have hlogx : 0 < Real.log x := Real.log_pos hx1
    have hlogy : 0 < Real.log y := Real.log_pos hy1
    have hlogxy : Real.log x ≤ Real.log y :=
      Real.strictMonoOn_log.monotoneOn (by exact hx1.trans' zero_lt_one)
        (by exact hy1.trans' zero_lt_one) hxy
    let tx := Real.log D / Real.log x
    let ty := Real.log D / Real.log y
    have htx : tx ∈ Set.Icc s σ := hcoord x hx
    have hty : ty ∈ Set.Icc s σ := hcoord y hy
    have htypos : 0 < ty := div_pos hlogD hlogy
    have htyle : ty ≤ tx := by
      dsimp [tx, ty]
      apply (div_le_div_iff₀ hlogy hlogx).2
      nlinarith
    have hprod : H tx * tx ≤ H ty * ty := hHt hty htx htyle
    have hHx : 0 ≤ H tx := hH tx htx
    have haux : H tx * ty ≤ H tx * tx := mul_le_mul_of_nonneg_left htyle hHx
    have := le_trans haux hprod
    nlinarith
  have suzukiSupportedPrimeNodes_pairwise
      (S : BoundingSieve) (w z : ℝ) :
      (suzukiSupportedPrimeNodes S w z).Pairwise (· ≤ ·) := by
    classical
    dsimp only [suzukiSupportedPrimeNodes]
    rw [List.pairwise_map]
    apply (Multiset.pairwise_sort _ (· ≤ ·)).imp
    intro a b hab
    exact_mod_cast hab
  have mem_suzukiSupportedPrimeNodes
      {S : BoundingSieve} {w z x : ℝ}
      (hx : x ∈ suzukiSupportedPrimeNodes S w z) : w ≤ x ∧ x < z := by
    classical
    dsimp only [suzukiSupportedPrimeNodes] at hx
    rw [List.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    rw [Finset.mem_sort, Finset.mem_filter] at hp
    exact hp.2
  have suzukiFiniteNodes_pairwise
      (S : BoundingSieve) {w z : ℝ} (hwz : w ≤ z) :
      (suzukiFiniteNodes S w z).Pairwise (· ≤ ·) := by
    classical
    unfold suzukiFiniteNodes
    apply List.pairwise_cons.mpr
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases (List.mem_append.mp hx) with hx | hx
      · exact (mem_suzukiSupportedPrimeNodes hx).1
      · have : x = z := by simpa using hx
        subst x
        exact hwz
    apply List.pairwise_append.mpr
    refine ⟨suzukiSupportedPrimeNodes_pairwise S w z, ?_, ?_⟩
    · simp
    · intro x hx y hy
      simp only [List.mem_singleton] at hy
      subst y
      exact (mem_suzukiSupportedPrimeNodes hx).2.le
  have mem_suzukiFiniteNodes_Icc
      {S : BoundingSieve} {w z x : ℝ} (hwz : w ≤ z)
      (hx : x ∈ suzukiFiniteNodes S w z) : x ∈ Set.Icc w z := by
    unfold suzukiFiniteNodes at hx
    simp only [List.mem_cons, List.mem_append] at hx
    rcases hx with hxpre | hxz
    · rcases hxpre with rfl | hx
      · exact ⟨le_rfl, hwz⟩
      · exact ⟨(mem_suzukiSupportedPrimeNodes hx).1,
          (mem_suzukiSupportedPrimeNodes hx).2.le⟩
    · have : x = z := by simpa using hxz
      subst x
      exact ⟨hwz, le_rfl⟩
  have pairwise_imp_of_mem {R T : ℝ → ℝ → Prop} {l : List ℝ}
      (hR : l.Pairwise R)
      (hT : ∀ x ∈ l, ∀ y ∈ l, R x y → T x y) : l.Pairwise T := by
    induction l with
    | nil => simp
    | cons a l ih =>
        rw [List.pairwise_cons] at hR ⊢
        refine ⟨?_, ih hR.2 ?_⟩
        · intro b hb
          exact hT a (by simp) b (by simp [hb]) (hR.1 b hb)
        · intro x hx y hy hxy
          exact hT x (by simp [hx]) y (by simp [hy]) hxy
  have suzukiDimensionOneError_self
      (S : BoundingSieve) {z : ℝ} (hz : Real.log z ≠ 0) :
      suzukiDimensionOneError S z z = 0 := by
    simp [suzukiDimensionOneError, suzukiLocalRatio_self, hz]
  have suzukiFiniteNodeAbel_mainRatio_errorVariation
      (S : BoundingSieve) (w z : ℝ) (g : ℝ → ℝ) :
      finiteNodeAtomSum (fun x => suzukiLocalRatio S x z) g
          (suzukiFiniteNodes S w z) =
        finiteNodeMainRatioSum z g (suzukiFiniteNodes S w z) +
          (suzukiDimensionOneError S w z * g w -
            suzukiDimensionOneError S z z * g z +
            finiteNodeVariationSum
              (fun x => suzukiDimensionOneError S x z) g
              (suzukiFiniteNodes S w z)) := by
    unfold suzukiFiniteNodes
    apply finiteNodeAbel_mainRatio_errorVariation (fun x => suzukiLocalRatio S x z)
      (fun x => suzukiDimensionOneError S x z) g w z z (suzukiSupportedPrimeNodes S w z)
    intro x
    simp only [suzukiDimensionOneError, finiteNodeLogRatio]
    ring
  have suzukiLemmaEightSixPrimeSum_mainErrorSplit
      (S : BoundingSieve) (D w z : ℝ) (H : ℝ → ℝ)
      (hwz : w ≤ z) (hz : Real.log z ≠ 0) :
      suzukiLemmaEightSixPrimeSum S D w z H =
        finiteNodeMainRatioSum z
          (fun x => H (Real.log D / Real.log x)) (suzukiFiniteNodes S w z) +
        (suzukiDimensionOneError S w z * H (Real.log D / Real.log w) +
          finiteNodeVariationSum
            (fun x => suzukiDimensionOneError S x z)
            (fun x => H (Real.log D / Real.log x))
            (suzukiFiniteNodes S w z)) := by
    rw [← suzukiFiniteNodeAtomSum_eq_lemmaEightSixPrimeSum S D w z H hwz,
      suzukiFiniteNodeAtomSum_eq,
      suzukiFiniteNodeAbel_mainRatio_errorVariation,
      suzukiDimensionOneError_self S hz, zero_mul, sub_zero]
  let suzukiFiniteErrorVariation
      (S : BoundingSieve) (D w z : ℝ) (H : ℝ → ℝ) : ℝ :=
    let E := fun x => suzukiDimensionOneError S x z
    let g := fun x => H (Real.log D / Real.log x)
    E w * g w + finiteNodeVariationSum E g (suzukiFiniteNodes S w z)
  have suzukiFiniteErrorVariation_le
      {S : BoundingSieve} {D w z s σ K : ℝ} {H : ℝ → ℝ}
      (hD : 1 < D) (hw2 : 2 ≤ w) (hwz : w ≤ z)
      (hs : 0 < s) (hsσ : s ≤ σ)
      (hz : z = D ^ (1 / s)) (hw : w = D ^ (1 / σ))
      (hH0 : ∀ t ∈ Set.Icc s σ, 0 ≤ H t)
      (hHt : AntitoneOn (fun t => H t * t) (Set.Icc s σ))
      (hK : 0 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
      suzukiFiniteErrorVariation S D w z H ≤ 2 * K * H s / Real.log w := by
    let t : ℝ → ℝ := fun x => Real.log D / Real.log x
    let g : ℝ → ℝ := fun x => H (t x)
    let E : ℝ → ℝ := fun x => suzukiDimensionOneError S x z
    have hσ : 0 < σ := hs.trans_le hsσ
    have hlogD : 0 < Real.log D := Real.log_pos hD
    have hw1 : 1 < w := lt_of_lt_of_le (by norm_num) hw2
    have hz1 : 1 < z := hw1.trans_le hwz
    have hlogw : 0 < Real.log w := Real.log_pos hw1
    have hlogz : 0 < Real.log z := Real.log_pos hz1
    have hend : t w = σ ∧ t z = s := ⟨
      coordinate_at_lower hD (hs.trans_le hsσ) hw,
      coordinate_at_upper hD hs hz⟩
    have htw : t w = σ := hend.1
    have htz : t z = s := hend.2
    have hcoord : ∀ x ∈ Set.Icc w z, t x ∈ Set.Icc s σ := by
      intro x hx
      exact log_div_log_mem_Icc hD hs hsσ hz hw hx
    have hnodes : ∀ x ∈ suzukiFiniteNodes S w z, x ∈ Set.Icc w z := by
      intro x hx
      exact mem_suzukiFiniteNodes_Icc hwz hx
    have hpair : (suzukiFiniteNodes S w z).Pairwise (· ≤ ·) :=
      suzukiFiniteNodes_pairwise S hwz
    let C : ℝ := K / (s * Real.log D)
    let B : ℝ → ℝ := fun x => C * (t x)^2
    have hC0 : 0 ≤ C := div_nonneg hK (mul_nonneg hs.le hlogD.le)
    have hlogz_formula : Real.log z = Real.log D / s := by
      have hD0 : 0 < D := lt_trans (by norm_num) hD
      rw [hz, Real.log_rpow hD0]
      ring
    have hEmono : (suzukiFiniteNodes S w z).Pairwise
        (fun x y => E y * (g y - g x) ≤ B y * (g y - g x)) := by
      apply pairwise_imp_of_mem hpair
      intro x hx y hy hxy
      have hxi := hnodes x hx
      have hyi := hnodes y hy
      have hy1 : 1 < y := hw1.trans_le hyi.1
      have hinc : 0 ≤ g y - g x :=
        sub_nonneg.mpr
          (transformedH_monotoneOn hD hw1 hwz hcoord hH0 hHt hxi hyi hxy)
      have hy2 : 2 ≤ y := hw2.trans hyi.1
      have hEraw := suzukiDimensionOneError_le hlocal hy2 hyi.2
      have hE : E y ≤ B y := by
        dsimp [E, B, C, t]
        calc
          suzukiDimensionOneError S y z ≤ K / Real.log y * (Real.log z / Real.log y) := hEraw
          _ = K / (s * Real.log D) * (Real.log D / Real.log y)^2 := by
            rw [hlogz_formula]
            field_simp
      exact mul_le_mul_of_nonneg_right hE hinc
    have hvarmono := finiteNodeVariationSum_mono_of_pairwise E B g
      (suzukiFiniteNodes S w z) hEmono
    have hquadEdge : (suzukiFiniteNodes S w z).Pairwise
        (fun x y => ((t x)^2 - (t y)^2) * g x ≤
          (2 * (s * H s)) * (t x - t y)) := by
      apply pairwise_imp_of_mem hpair
      intro x hx y hy hxy
      have hxi := hnodes x hx
      have hyi := hnodes y hy
      have htxi := hcoord x hxi
      have htyi := hcoord y hyi
      have hx1 : 1 < x := hw1.trans_le hxi.1
      have hy1 : 1 < y := hw1.trans_le hyi.1
      have hx0 : 0 < x := lt_trans zero_lt_one hx1
      have hy0 : 0 < y := lt_trans zero_lt_one hy1
      have hlogxy : Real.log x ≤ Real.log y :=
        Real.strictMonoOn_log.monotoneOn hx0 hy0 hxy
      have htytx : t y ≤ t x := by
        dsimp [t]
        apply (div_le_div_iff₀ (Real.log_pos hy1) (Real.log_pos hx1)).2
        nlinarith
      have htx0 : 0 ≤ t x := hs.le.trans htxi.1
      have hdiff0 : 0 ≤ t x - t y := sub_nonneg.mpr htytx
      have hHx0 : 0 ≤ H (t x) := hH0 _ htxi
      have hprod_xs : t x * H (t x) ≤ s * H s := by
        have hp := hHt (show s ∈ Set.Icc s σ from ⟨le_rfl, hsσ⟩) htxi htxi.1
        nlinarith
      have hsum : (t x + t y) * H (t x) ≤ 2 * (s * H s) := by
        have hsum0 : t x + t y ≤ 2 * t x := by linarith
        have hh := mul_le_mul_of_nonneg_right hsum0 hHx0
        nlinarith
      calc
        ((t x)^2 - (t y)^2) * g x =
            (t x - t y) * ((t x + t y) * H (t x)) := by
          dsimp [g]
          ring
        _ ≤ (t x - t y) * (2 * (s * H s)) :=
          mul_le_mul_of_nonneg_left hsum hdiff0
        _ = (2 * (s * H s)) * (t x - t y) := by ring
    have hatom := finiteNodeAtomSum_le_telescope (fun x => (t x)^2) g t
      (2 * (s * H s)) w z (suzukiSupportedPrimeNodes S w z) hquadEdge
    rw [htw, htz] at hatom
    have hquad : σ^2 * H σ + finiteNodeVariationSum (fun x => (t x)^2) g
        (suzukiFiniteNodes S w z) ≤ 2 * s * σ * H s := by
      have habel := finiteNodeAbel (fun x => (t x)^2) g w z
        (suzukiSupportedPrimeNodes S w z)
      change finiteNodeAtomSum (fun x => (t x)^2) g (suzukiFiniteNodes S w z) =
        (t w)^2 * g w - (t z)^2 * g z +
          finiteNodeVariationSum (fun x => (t x)^2) g
            (suzukiFiniteNodes S w z) at habel
      simp only [htw, htz] at habel
      have hgw : g w = H σ := by dsimp [g]; rw [htw]
      have hgz : g z = H s := by dsimp [g]; rw [htz]
      rw [hgw, hgz] at habel
      calc
        σ^2 * H σ + finiteNodeVariationSum (fun x => (t x)^2) g
            (suzukiFiniteNodes S w z) =
            finiteNodeAtomSum (fun x => (t x)^2) g (suzukiFiniteNodes S w z) +
              s^2 * H s := by
            rw [habel]
            ring
        _ ≤ (2 * (s * H s)) * (σ - s) + s^2 * H s := by
          simpa [suzukiFiniteNodes] using add_le_add_right hatom (s^2 * H s)
        _ ≤ 2 * s * σ * H s := by
          have hHs0 : 0 ≤ H s := hH0 s ⟨le_rfl, hsσ⟩
          nlinarith [mul_nonneg hs.le hHs0]
    have hHs0 : 0 ≤ H s := hH0 s ⟨le_rfl, hsσ⟩
    have hHw0 : 0 ≤ g w := by
      dsimp [g]
      rw [htw]
      exact hH0 σ ⟨hsσ, le_rfl⟩
    have hEw_raw := suzukiDimensionOneError_le hlocal hw2 hwz
    have hEw : E w ≤ B w := by
      dsimp [E, B, C, t]
      calc
        suzukiDimensionOneError S w z ≤ K / Real.log w * (Real.log z / Real.log w) := hEw_raw
        _ = K / (s * Real.log D) * (Real.log D / Real.log w)^2 := by
          rw [hlogz_formula]
          field_simp
    have hboundary : E w * g w ≤ B w * g w :=
      mul_le_mul_of_nonneg_right hEw hHw0
    unfold suzukiFiniteErrorVariation
    dsimp only
    change E w * g w + finiteNodeVariationSum E g (suzukiFiniteNodes S w z) ≤ _
    calc
      E w * g w + finiteNodeVariationSum E g (suzukiFiniteNodes S w z) ≤
          B w * g w + finiteNodeVariationSum B g (suzukiFiniteNodes S w z) :=
        add_le_add hboundary hvarmono
      _ = C * (σ^2 * H σ + finiteNodeVariationSum (fun x => (t x)^2) g
            (suzukiFiniteNodes S w z)) := by
        dsimp [B, g]
        rw [htw]
        have hscale := finiteNodeVariationSum_smul_left C (fun x => (t x)^2) g
          (suzukiFiniteNodes S w z)
        rw [hscale]
        ring
      _ ≤ C * (2 * s * σ * H s) := mul_le_mul_of_nonneg_left hquad hC0
      _ = 2 * K * H s / Real.log w := by
        have hlogw_formula : Real.log w = Real.log D / σ := by
          have hD0 : 0 < D := lt_trans (by norm_num) hD
          rw [hw, Real.log_rpow hD0]
          ring
        dsimp [C]
        rw [hlogw_formula]
        field_simp
  have suzukiLemmaEightSixDimensionOne
      {S : BoundingSieve} {D w z s σ K : ℝ} {H : ℝ → ℝ}
      (hD : 1 < D) (hw2 : 2 ≤ w)
      (hs : 0 < s) (hsσ : s ≤ σ)
      (hz : z = D ^ (1 / s)) (hw : w = D ^ (1 / σ))
      (hHcont : Continuous H)
      (hH0 : ∀ t ∈ Set.Icc s σ, 0 ≤ H t)
      (hHt : AntitoneOn (fun t => H t * t) (Set.Icc s σ))
      (hK : 0 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
      suzukiLemmaEightSixPrimeSum S D w z H ≤
        (1 / s) * (∫ t in s..σ, H t) + 2 * K * H s / Real.log w := by
    have hord := endpoints_order hD hs hsσ hz hw
    have hw1 : 1 < w := hord.1
    have hwz : w ≤ z := hord.2
    have hz1 : 1 < z := hw1.trans_le hwz
    have hlogz : Real.log z ≠ 0 := ne_of_gt (Real.log_pos hz1)
    have hcoord : ∀ x ∈ Set.Icc w z,
        Real.log D / Real.log x ∈ Set.Icc s σ := by
      intro x hx
      exact log_div_log_mem_Icc hD hs hsσ hz hw hx
    let g : ℝ → ℝ := fun x => H (Real.log D / Real.log x)
    have hg : MonotoneOn g (Set.Icc w z) := by
      exact transformedH_monotoneOn hD hw1 hwz hcoord hH0 hHt
    have hmain0 := finiteNodeMainRatioSum_le_integral g
      (suzukiSupportedPrimeNodes S w z) hw1 hwz
      (suzukiFiniteNodes_pairwise S hwz) hg
    have hmain : finiteNodeMainRatioSum z g
        (suzukiFiniteNodes S w z) ≤
        ∫ x in w..z, g x * (Real.log z / (x * (Real.log x) ^ 2)) := by
      simpa only [suzukiFiniteNodes] using hmain0
    have hmainNorm :=
      stieltjesMainTerm_changeOfVariables
        (D := D) (w := w) (z := z) (s := s) (σ := σ) (H := H)
        hD hs hsσ hz hw hHcont
    have herr := suzukiFiniteErrorVariation_le
      (S := S) (D := D) (w := w) (z := z) (s := s) (σ := σ) (K := K) (H := H)
      hD hw2 hwz hs hsσ hz hw hH0 hHt hK hlocal
    have hsplit := suzukiLemmaEightSixPrimeSum_mainErrorSplit S D w z H hwz hlogz
    change suzukiLemmaEightSixPrimeSum S D w z H =
        finiteNodeMainRatioSum z g (suzukiFiniteNodes S w z) +
          suzukiFiniteErrorVariation S D w z H at hsplit
    calc
      suzukiLemmaEightSixPrimeSum S D w z H =
          finiteNodeMainRatioSum z g (suzukiFiniteNodes S w z) +
            suzukiFiniteErrorVariation S D w z H := hsplit
      _ ≤ (∫ x in w..z, g x *
            (Real.log z / (x * (Real.log x) ^ 2))) +
            2 * K * H s / Real.log w := add_le_add hmain herr
      _ = (1 / s) * (∫ t in s..σ, H t) + 2 * K * H s / Real.log w := by
        have hn : (∫ x in w..z, g x *
            (Real.log z / (x * (Real.log x) ^ 2))) =
            (1 / s) * ∫ t in s..σ, H t := by
          simpa only [g] using hmainNorm
        exact congrArg (fun r : ℝ => r + 2 * K * H s / Real.log w) hn
  let suzukiLemmaEightSevenPrimeSum
      (S : BoundingSieve) (D w v z : ℝ) (H : ℝ → ℝ) : ℝ :=
    ∑ p ∈ S.prodPrimes.primeFactors.filter
        (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < v),
      S.nu p *
        (∏ q ∈ S.prodPrimes.primeFactors.filter
          (fun q : ℕ => p ≤ q ∧ (q : ℝ) < z), (1 - S.nu q)⁻¹) *
        H (Real.log D / Real.log p)
  have suzuki_suffix_product_split
      (S : BoundingSieve) {p : ℕ} {v z : ℝ}
      (hpv : (p : ℝ) < v) (hvz : v ≤ z) :
      (∏ q ∈ S.prodPrimes.primeFactors.filter
          (fun q : ℕ => p ≤ q ∧ (q : ℝ) < z), (1 - S.nu q)⁻¹) =
        (∏ q ∈ S.prodPrimes.primeFactors.filter
          (fun q : ℕ => p ≤ q ∧ (q : ℝ) < v), (1 - S.nu q)⁻¹) *
        suzukiLocalRatio S v z := by
    classical
    let A := S.prodPrimes.primeFactors.filter
      (fun q : ℕ => p ≤ q ∧ (q : ℝ) < v)
    let B := S.prodPrimes.primeFactors.filter
      (fun q : ℕ => v ≤ (q : ℝ) ∧ (q : ℝ) < z)
    let C := S.prodPrimes.primeFactors.filter
      (fun q : ℕ => p ≤ q ∧ (q : ℝ) < z)
    have hdis : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro q hqA hqB
      have hA := Finset.mem_filter.mp hqA
      have hB := Finset.mem_filter.mp hqB
      exact (not_lt_of_ge hB.2.1) hA.2.2
    have hcup : A ∪ B = C := by
      ext q
      simp only [A, B, C, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hq, hpq, hqv⟩ | ⟨hq, hvq, hqz⟩)
        · exact ⟨hq, hpq, hqv.trans_le hvz⟩
        · exact ⟨hq, by exact_mod_cast (le_trans (le_of_lt hpv) hvq), hqz⟩
      · rintro ⟨hq, hpq, hqz⟩
        by_cases hqv : (q : ℝ) < v
        · exact Or.inl ⟨hq, hpq, hqv⟩
        · exact Or.inr ⟨hq, le_of_not_gt hqv, hqz⟩
    unfold suzukiLocalRatio
    change (∏ q ∈ C, (1 - S.nu q)⁻¹) =
      (∏ q ∈ A, (1 - S.nu q)⁻¹) * (∏ q ∈ B, (1 - S.nu q)⁻¹)
    rw [← hcup, Finset.prod_union hdis]
  have suzukiLemmaEightSevenPrimeSum_eq_localRatio_mul
      (S : BoundingSieve) (D w v z : ℝ) (H : ℝ → ℝ) (hvz : v ≤ z) :
      suzukiLemmaEightSevenPrimeSum S D w v z H =
        suzukiLocalRatio S v z * suzukiLemmaEightSixPrimeSum S D w v H := by
    classical
    unfold suzukiLemmaEightSevenPrimeSum suzukiLemmaEightSixPrimeSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hpv := (Finset.mem_filter.mp hp).2.2
    rw [suzuki_suffix_product_split S hpv hvz]
    ring
  have suzukiLocalRatio_nonneg
      (S : BoundingSieve) (v z : ℝ) : 0 ≤ suzukiLocalRatio S v z := by
    classical
    unfold suzukiLocalRatio
    apply Finset.prod_nonneg
    intro p hp
    have hpS := (Finset.mem_filter.mp hp).1
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpS
    have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hpS).2.1
    exact inv_nonneg.mpr (sub_nonneg.mpr (S.nu_lt_one_of_prime p hpprime hpdiv).le)
  have exponent_pos_of_two_le_rpow
      {D x a : ℝ} (hD : 1 < D) (hx : 2 ≤ x) (ha : x = D ^ (1 / a)) :
      0 < a := by
    have hD0 : 0 < D := zero_lt_one.trans hD
    have hlogD : 0 < Real.log D := Real.log_pos hD
    have hx1 : 1 < x := lt_of_lt_of_le (by norm_num) hx
    have hlogx : 0 < Real.log x := Real.log_pos hx1
    have halog : Real.log x = Real.log D / a := by
      rw [ha, Real.log_rpow hD0]
      ring
    have hdiv : 0 < Real.log D / a := halog ▸ hlogx
    rcases (div_pos_iff.mp hdiv) with h | h
    · exact h.2
    · exact False.elim ((not_lt_of_ge hlogD.le) h.1)
  have coordinate_orders
      {D z v w s τ σ : ℝ}
      (hD : 1 < D) (hz2 : 2 ≤ z) (hv2 : 2 ≤ v) (hw2 : 2 ≤ w)
      (hwv : w ≤ v) (hvz : v ≤ z)
      (hz : z = D ^ (1 / s)) (hv : v = D ^ (1 / τ))
      (hw : w = D ^ (1 / σ)) :
      0 < s ∧ 0 < τ ∧ 0 < σ ∧ s ≤ τ ∧ τ ≤ σ := by
    have hs := exponent_pos_of_two_le_rpow hD hz2 hz
    have hτ := exponent_pos_of_two_le_rpow hD hv2 hv
    have hσ := exponent_pos_of_two_le_rpow hD hw2 hw
    have hD0 : 0 < D := zero_lt_one.trans hD
    have hlogD : 0 < Real.log D := Real.log_pos hD
    have hlogs : Real.log z = Real.log D / s := by
      rw [hz, Real.log_rpow hD0]
      ring
    have hlogτ : Real.log v = Real.log D / τ := by
      rw [hv, Real.log_rpow hD0]
      ring
    have hlogσ : Real.log w = Real.log D / σ := by
      rw [hw, Real.log_rpow hD0]
      ring
    have hw0 : 0 < w := lt_of_lt_of_le (by norm_num) hw2
    have hv0 : 0 < v := lt_of_lt_of_le (by norm_num) hv2
    have hz0 : 0 < z := lt_of_lt_of_le (by norm_num) hz2
    have hlog_wv : Real.log w ≤ Real.log v :=
      Real.strictMonoOn_log.monotoneOn hw0 hv0 hwv
    have hlog_vz : Real.log v ≤ Real.log z :=
      Real.strictMonoOn_log.monotoneOn hv0 hz0 hvz
    have hsτ : s ≤ τ := by
      rw [hlogτ, hlogs] at hlog_vz
      have hmul := (div_le_div_iff₀ hτ hs).mp hlog_vz
      nlinarith
    have hτσ : τ ≤ σ := by
      rw [hlogσ, hlogτ] at hlog_wv
      have hmul := (div_le_div_iff₀ hσ hτ).mp hlog_wv
      nlinarith
    exact ⟨hs, hτ, hσ, hsτ, hτσ⟩
  have hord := coordinate_orders hD hz2 hv2 hw2 hwv hvz hz hv hw
  rcases hord with ⟨hs, hτ, hσ, hsτ, hτσ⟩
  have h86 := suzukiLemmaEightSixDimensionOne hD hw2 hτ hτσ hv hw
    hHcont hH0 hHt (show 0 ≤ K by linarith) hlocal
  have hratio0 := suzukiLocalRatio_nonneg S v z
  have hfac := suzukiLemmaEightSevenPrimeSum_eq_localRatio_mul S D w v z H hvz
  change suzukiLemmaEightSevenPrimeSum S D w v z H ≤ _
  rw [hfac]
  calc
    suzukiLocalRatio S v z * suzukiLemmaEightSixPrimeSum S D w v H ≤
        suzukiLocalRatio S v z *
          ((1 / τ) * (∫ t in τ..σ, H t) + 2 * K * H τ / Real.log w) :=
      mul_le_mul_of_nonneg_left h86 hratio0
    _ ≤ (1 / s) * (∫ t in τ..σ, H t) +
        (6 * K ^ 2 * H τ / Real.log w) * (τ / s) := by
      let I : ℝ := ∫ t in τ..σ, H t
      have hw1 : 1 < w := lt_of_lt_of_le (by norm_num) hw2
      have hv1 : 1 < v := lt_of_lt_of_le (by norm_num) hv2
      have hlogw : 0 < Real.log w := Real.log_pos hw1
      have hlogv : 0 < Real.log v := Real.log_pos hv1
      have hHτ0 : 0 ≤ H τ := hH0 τ ⟨le_rfl, hτσ⟩
      have hI0 : 0 ≤ I := by
        dsimp [I]
        exact intervalIntegral.integral_nonneg hτσ hH0
      have hHle : ∀ t ∈ Set.Icc τ σ, H t ≤ H τ := by
        intro t ht
        have ht0 : 0 < t := hτ.trans_le ht.1
        have hHt0 : 0 ≤ H t := hH0 t ht
        have hprod := hHt (show τ ∈ Set.Icc τ σ from ⟨le_rfl, hτσ⟩) ht ht.1
        have hscale : H t * τ ≤ H t * t :=
          mul_le_mul_of_nonneg_left ht.1 hHt0
        have : H t * τ ≤ H τ * τ := by nlinarith
        nlinarith
      have hIle : I ≤ H τ * (σ - τ) := by
        have hmono := intervalIntegral.integral_mono_on hτσ
          (hHcont.intervalIntegrable τ σ)
          (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => H τ) volume τ σ)
          hHle
        simpa [I, mul_comm] using hmono
      have hratio : suzukiLocalRatio S v z ≤
          (τ / s) * (1 + K / Real.log v) := by
        have hloc := hlocal v z hv2 hvz
        unfold suzukiLocalRatio
        calc
          (∏ p ∈ S.prodPrimes.primeFactors.filter
              (fun p : ℕ => v ≤ (p : ℝ) ∧ (p : ℝ) < z),
              (1 - S.nu p)⁻¹) ≤
              Real.log z / Real.log v * (1 + K / Real.log v) := hloc
          _ = (τ / s) * (1 + K / Real.log v) := by
            have hD0 : 0 < D := zero_lt_one.trans hD
            have hlogs : Real.log z = Real.log D / s := by
              rw [hz, Real.log_rpow hD0]
              ring
            have hlogτ : Real.log v = Real.log D / τ := by
              rw [hv, Real.log_rpow hD0]
              ring
            rw [hlogs, hlogτ]
            field_simp [ne_of_gt (Real.log_pos hD)]
      have hB0 : 0 ≤ (1 / τ) * I + 2 * K * H τ / Real.log w := by
        positivity
      have hmul := mul_le_mul_of_nonneg_right hratio hB0
      have hlogv_formula : Real.log v = Real.log D / τ := by
        have hD0 : 0 < D := zero_lt_one.trans hD
        rw [hv, Real.log_rpow hD0]
        ring
      have hlogw_formula : Real.log w = Real.log D / σ := by
        have hD0 : 0 < D := zero_lt_one.trans hD
        rw [hw, Real.log_rpow hD0]
        ring
      have hcross : K / Real.log v * (I / s) ≤
          (K * H τ / Real.log w) * (τ / s) := by
        have hK0 : 0 ≤ K := by linarith
        have hστ : σ - τ ≤ σ := by linarith
        have hIσ : I ≤ H τ * σ :=
          hIle.trans (mul_le_mul_of_nonneg_left hστ hHτ0)
        let C : ℝ := K * τ / (Real.log D * s)
        have hC0 : 0 ≤ C := by
          dsimp [C]
          exact div_nonneg (mul_nonneg hK0 hτ.le)
            (mul_nonneg (Real.log_pos hD).le hs.le)
        have hmulI := mul_le_mul_of_nonneg_left hIσ hC0
        rw [hlogv_formula, hlogw_formula]
        have hs0 : s ≠ 0 := ne_of_gt hs
        have hτ0 : τ ≠ 0 := ne_of_gt hτ
        have hσ0' : σ ≠ 0 := ne_of_gt hσ
        have hlogD0 : Real.log D ≠ 0 := ne_of_gt (Real.log_pos hD)
        calc
          K / (Real.log D / τ) * (I / s) = C * I := by
            dsimp [C]
            field_simp
          _ ≤ C * (H τ * σ) := hmulI
          _ = (K * H τ / (Real.log D / σ)) * (τ / s) := by
            dsimp [C]
            field_simp
      have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by
        have h := Real.log_two_gt_d9
        norm_num at h ⊢
        linarith
      have hlog2v : Real.log 2 ≤ Real.log v := by
        exact Real.strictMonoOn_log.monotoneOn (by norm_num)
          (zero_lt_one.trans hv1) hv2
      have hlogv23 : (2 / 3 : ℝ) < Real.log v := hlog2.trans_le hlog2v
      have honeK : 1 + K / Real.log v ≤ 2 * K := by
        have hdiv : K / Real.log v ≤ (3 / 2 : ℝ) * K := by
          rw [div_le_iff₀ hlogv]
          have hK0 : 0 ≤ K := by linarith
          nlinarith
        linarith
      have hA0 : 0 ≤ τ / s := div_nonneg hτ.le hs.le
      have herr0 : 0 ≤ 2 * K * H τ / Real.log w := by positivity
      have herrScale :
          (τ / s) * (1 + K / Real.log v) *
              (2 * K * H τ / Real.log w) ≤
            (4 * K^2 * H τ / Real.log w) * (τ / s) := by
        have hm := mul_le_mul_of_nonneg_left honeK hA0
        have hm' := mul_le_mul_of_nonneg_right hm herr0
        calc
          (τ / s) * (1 + K / Real.log v) *
              (2 * K * H τ / Real.log w) ≤
              ((τ / s) * (2 * K)) * (2 * K * H τ / Real.log w) := hm'
          _ = (4 * K^2 * H τ / Real.log w) * (τ / s) := by ring
      have hcoarse :
          (K * H τ / Real.log w) * (τ / s) +
              (4 * K^2 * H τ / Real.log w) * (τ / s) ≤
            (6 * K^2 * H τ / Real.log w) * (τ / s) := by
        have hunit : 0 ≤ (H τ / Real.log w) * (τ / s) := by positivity
        have hK0 : 0 ≤ K := by linarith
        calc
          (K * H τ / Real.log w) * (τ / s) +
              (4 * K^2 * H τ / Real.log w) * (τ / s) =
              (K + 4 * K^2) * ((H τ / Real.log w) * (τ / s)) := by ring
          _ ≤ (6 * K^2) * ((H τ / Real.log w) * (τ / s)) := by
            apply mul_le_mul_of_nonneg_right _ hunit
            nlinarith
          _ = (6 * K^2 * H τ / Real.log w) * (τ / s) := by ring
      calc
        suzukiLocalRatio S v z *
            ((1 / τ) * I + 2 * K * H τ / Real.log w) ≤
            (τ / s) * (1 + K / Real.log v) *
              ((1 / τ) * I + 2 * K * H τ / Real.log w) := hmul
        _ = (1 / s) * I + K / Real.log v * (I / s) +
              (τ / s) * (1 + K / Real.log v) *
                (2 * K * H τ / Real.log w) := by
              field_simp
        _ ≤ (1 / s) * I +
              (K * H τ / Real.log w) * (τ / s) +
              (4 * K^2 * H τ / Real.log w) * (τ / s) := by
            nlinarith
        _ ≤ (1 / s) * I +
              (6 * K^2 * H τ / Real.log w) * (τ / s) := by
            linarith
        _ = _ := rfl
end

open Filter Finset Real
open scoped BigOperators Classical Topology

open scoped Interval

private theorem ordinaryFromMass
    (discrete :
      let L : ℕ → ℝ → ℝ := Nat.rec (motive := fun _ => ℝ → ℝ) (fun _ => 0) (fun n f s =>
        if n=0 then s⁻¹*(3-min s 3) else s⁻¹*∫ x in
          min (max s (2+(((n+1)%2:ℕ):ℝ))) (2+((n+1:ℕ):ℝ))..(2+((n+1:ℕ):ℝ)), f (x-1))
      let J (m : ℕ) (s : ℝ) := ∑ n ∈ Finset.Icc 1 (2*m+1), if n%2=1 then L n s else 0
      let V (S : Finset ℕ) := ∏ p ∈ S, (1-1/((p:ℝ)-1))
      let R (D : ℝ) (S : Finset ℕ) := ∑ t ∈ S.powerset,
        (if ((t.prod id : ℕ):ℝ)<D ∧ (∀ p ∈ t, let J := t.filter (p≤·)
            ¬Even J.card → ((J.prod id : ℕ):ℝ)*(p:ℝ)^2<D)
          then (if Even t.card then (1:ℝ) else -1) else 0) * ∏ p ∈ t, (1/((p:ℝ)-1))
      let interval (S : Finset ℕ) (K : ℝ) := ∀ x z : ℝ, 2≤x → x<z →
        (∏ p ∈ S.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<z), (1-1/((p:ℝ)-1))⁻¹) ≤
          log z/log x*(1+K/log x)
      ∀ K : ℝ, 0≤K → ∀ t : ℝ, 0<t → ∀ᶠ D : ℝ in atTop,
        ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2<p ∧ (p:ℝ)<sqrt D) → interval S K →
          ∃ m : ℕ, R D S ≤ V S*(1+J m (log (⌈D⌉₊:ℝ)/log (sqrt D))+t))
    (continuous :
      let L : ℕ → ℝ → ℝ := Nat.rec (motive := fun _ => ℝ → ℝ) (fun _ => 0) (fun n f s =>
        if n=0 then s⁻¹*(3-min s 3) else s⁻¹*∫ x in
          min (max s (2+(((n+1)%2:ℕ):ℝ))) (2+((n+1:ℕ):ℝ))..(2+((n+1:ℕ):ℝ)), f (x-1))
      let J (m : ℕ) (s : ℝ) := ∑ n ∈ Finset.Icc 1 (2*m+1), if n%2=1 then L n s else 0
      ∀ (m : ℕ) (s : ℝ), 2 ≤ s → J m s ≤ exp eulerMascheroniConstant-1)
    :
      let D (e Q : ℝ) := Q^(1+e+e^9)⁻¹
      let A (e Q : ℝ) (S : Finset ℕ) := S.filter (fun p : ℕ => (p:ℝ)<sqrt (D e Q))
      let B (e Q : ℝ) (S : Finset ℕ) := (A e Q S).filter (fun p : ℕ => p.Prime ∧ (p:ℝ)<(D e Q)^(e^2))
      let V (S : Finset ℕ) := ∏ p ∈ S, (1-1/((p:ℝ)-1))
      let R (D : ℝ) (S : Finset ℕ) := ∑ t ∈ S.powerset,
        (if ((t.prod id : ℕ):ℝ)<D ∧ (∀ p ∈ t, let J := t.filter (p≤·)
            ¬Even J.card → ((J.prod id : ℕ):ℝ)*(p:ℝ)^2<D)
          then (if Even t.card then (1:ℝ) else -1) else 0) * ∏ p ∈ t, (1/((p:ℝ)-1))
      ∀ K : ℝ, 0≤K → ∀ t : ℝ, 0<t → ∃ η : ℝ, 0<η ∧ ∀ e : ℝ, 0<e → e<η → e<1/8 →
        ∀ᶠ Q : ℝ in atTop, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2<p ∧ (p:ℝ)<sqrt Q) → (∀ x z : ℝ, 2≤x → x<z → (∏ p ∈ S.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<z), (1-1/((p:ℝ)-1))⁻¹) ≤ log z/log x*(1+K/log x)) →
          V (B e Q S)*R (D e Q) (A e Q S \ B e Q S) ≤ V (A e Q S)*(exp eulerMascheroniConstant+t) := by
  dsimp only
  intro K hK t ht
  refine ⟨1,zero_lt_one,?_⟩
  intro e he _ he8
  let c := 1+e+e^9
  have hc : 0<c := by dsimp [c]; positivity
  have hlevel := tendsto_rpow_atTop (inv_pos.mpr hc)
  filter_upwards [hlevel.eventually (discrete K hK t ht),
    hlevel.eventually (eventually_ge_atTop (4:ℝ))] with Q hd hQ
  intro S hS hi
  let D := Q^c⁻¹
  let A := S.filter (fun p : ℕ => (p:ℝ)<sqrt D)
  let B := A.filter (fun p : ℕ => p.Prime ∧ (p:ℝ)<D^(e^2))
  let U := A\B
  let V (S : Finset ℕ) := ∏ p ∈ S, (1-1/((p:ℝ)-1))
  let R (D : ℝ) (S : Finset ℕ) := ∑ t ∈ S.powerset,
    (if ((t.prod id : ℕ):ℝ)<D ∧ (∀ p ∈ t, let J := t.filter (p≤·)
        ¬Even J.card → ((J.prod id : ℕ):ℝ)*(p:ℝ)^2<D)
      then (if Even t.card then (1:ℝ) else -1) else 0) * ∏ p ∈ t, (1/((p:ℝ)-1))
  let L : ℕ → ℝ → ℝ := Nat.rec (motive := fun _ => ℝ → ℝ) (fun _ => 0) (fun n f s =>
    if n=0 then s⁻¹*(3-min s 3) else s⁻¹*∫ x in
      min (max s (2+(((n+1)%2:ℕ):ℝ))) (2+((n+1:ℕ):ℝ))..(2+((n+1:ℕ):ℝ)), f (x-1))
  let J (m : ℕ) (s : ℝ) := ∑ n ∈ Finset.Icc 1 (2*m+1), if n%2=1 then L n s else 0
  have hAS : A⊆S := filter_subset _ _
  have hBA : B⊆A := filter_subset _ _
  have hUA : U⊆A := sdiff_subset
  have hU (p : ℕ) (hp : p∈U) : p.Prime ∧ 2<p ∧ (p:ℝ)<sqrt D := by
    obtain ⟨hq,ho,_⟩ := hS p (hAS (hUA hp))
    exact ⟨hq,ho,(mem_filter.mp (show p∈S.filter (fun q : ℕ => (q:ℝ)<sqrt D) from hUA hp)).2⟩
  have hden (p : ℕ) (hp : p∈S) : 0≤1/((p:ℝ)-1) ∧ 1/((p:ℝ)-1)<1 := by
    have hodd : (2:ℝ)<p := by exact_mod_cast (hS p hp).2.1
    exact ⟨div_nonneg zero_le_one (by linarith),(div_lt_one (by linarith : 0<(p:ℝ)-1)).mpr (by linarith)⟩
  have hV {T : Finset ℕ} (hs : T⊆S) : 0≤V T :=
    prod_nonneg (fun p hp => sub_nonneg.mpr (hden p (hs hp)).2.le)
  have hdim (x z : ℝ) (hx : 2≤x) (hxz : x<z) :
      (∏ p ∈ U.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<z), (1-1/((p:ℝ)-1))⁻¹) ≤
        log z/log x*(1+K/log x) := by
    apply le_trans _ (hi x z hx hxz)
    apply prod_le_prod_of_subset_of_one_le (filter_subset_filter _ (hUA.trans hAS))
    · intro p hp
      exact inv_nonneg.mpr (sub_nonneg.mpr ((hden p (hAS (hUA (mem_filter.mp hp).1)))).2.le)
    · intro p hp _
      have h := hden p (mem_filter.mp hp).1
      apply (one_le_inv₀ (sub_pos.mpr h.2)).mpr
      linarith [h.1]
  let s := log (⌈D⌉₊:ℝ)/log (sqrt D)
  have hD4 : 4≤D := hQ
  have hD0 : 0<D := by linarith
  have hlog := Real.log_pos (by linarith : 1<D)
  have hs : 2 ≤ s := by
    dsimp only [s]
    rw [Real.log_sqrt hD0.le]
    apply (le_div_iff₀ (half_pos hlog)).mpr
    linarith only [Real.log_le_log hD0 (Nat.le_ceil D)]
  obtain ⟨m,hm⟩ := hd U hU hdim
  have hcJ : J m s≤exp eulerMascheroniConstant-1 := continuous m s hs
  have hm' : R D U ≤ V U*(1+J m s+t) := hm
  have hpart : V B*V U=V A := by
    dsimp only [V,U]
    rw [mul_comm,←prod_union sdiff_disjoint,sdiff_union_of_subset hBA]
  change V B*R D U ≤ V A*(exp eulerMascheroniConstant+t)
  calc
    _ ≤ V B*(V U*(exp eulerMascheroniConstant+t)) :=
      mul_le_mul_of_nonneg_left (hm'.trans (mul_le_mul_of_nonneg_left (by linarith only [hcJ]) (hV (hUA.trans hAS)))) (hV (hBA.trans hAS))
    _ = _ := by rw [←mul_assoc,hpart]

theorem OMA.h2SieveRosserUpperIdentity (S : Finset ℕ) (D : ℝ) :
    (let g (p : ℕ) := (1:ℝ)/((p:ℝ)-1)
     let R (b : Bool) (S : Finset ℕ) (D : ℝ) := ∑ t∈S.powerset,
       (if ((t.prod id:ℕ):ℝ)<D ∧ (∀ p∈t, let U:=t.filter (p≤·);
         U.card%2=(if b then 1 else 0) → ((U.prod id:ℕ):ℝ)*(p:ℝ)^2<D)
         then (-1:ℝ)^t.card else 0)*∏ p∈t,g p
     R true S D) =
    (let R (D : ℝ) (S : Finset ℕ) := ∑ t ∈ S.powerset,
       (if ((t.prod id : ℕ):ℝ)<D ∧ (∀ p ∈ t, let J := t.filter (p≤·)
           ¬Even J.card → ((J.prod id : ℕ):ℝ)*(p:ℝ)^2<D)
         then (if Even t.card then (1:ℝ) else -1) else 0) * ∏ p ∈ t, (1/((p:ℝ)-1))
     R D S) := by
  dsimp only
  apply Finset.sum_congr rfl
  intro t _
  have hParity (n : ℕ) : n%2=1 ↔ ¬Even n := by
    rw [Nat.even_iff]
    omega
  simp only [if_true,hParity,neg_one_pow_eq_ite]

private theorem sieveFamilyFromRoughCount
    (rough :
      let g (p : ℕ) := (1:ℝ)/((p:ℝ)-1)
      let V (S : Finset ℕ) := ∏ p∈S,(1-g p)
      let R (b : Bool) (S : Finset ℕ) (D : ℝ) := ∑ t∈S.powerset,
        (if ((t.prod id:ℕ):ℝ)<D ∧ (∀ p∈t, let U:=t.filter (p≤·);
          U.card%2=(if b then 1 else 0) → ((U.prod id:ℕ):ℝ)*(p:ℝ)^2<D)
          then (-1:ℝ)^t.card else 0)*∏ p∈t,g p
      let dim (S : Finset ℕ) (K : ℝ) := ∀ x z : ℝ, 2≤x → x<z →
        (∏ p ∈ S.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<z), (1-g p)⁻¹)≤
          log z/log x*(1+K/log x)
      let D (e Q : ℝ) := Q^(1+e+e^9)⁻¹
      let A e Q (S : Finset ℕ) := S.filter (fun p : ℕ => (p:ℝ)<sqrt (D e Q))
      let B e Q S := (A e Q S).filter (fun p : ℕ => p.Prime ∧ (p:ℝ)<(D e Q)^(e^2))
      let one (Q : ℝ) (w : ArithmeticFunction ℂ) := (∀ n : ℕ, Q<n → w n=0) ∧ ∀ n : ℕ, ‖w n‖≤1
      let wf (Q : ℝ) (w : ArithmeticFunction ℂ) := one Q w ∧ ∀ A D : ℝ, 1≤A → 1≤D → Q=A*D →
        ∃ g h : ArithmeticFunction ℂ, one A g ∧ one D h ∧ w=g*h
      ∀ K≥(0:ℝ), ∀ t>(0:ℝ), ∃ η>0, ∀ e : ℝ, 0<e → e<η → e<1/8 →
        ∃ L≥(0:ℝ), ∀ᶠ Q : ℝ in atTop, ∀ S : Finset ℕ,
        (∀ p∈S,p.Prime ∧ 2<p ∧ (p:ℝ)<sqrt Q) → dim S K →
        let P := S.prod id
        ∃ (s : Finset (List ℕ)) (w : List ℕ → ArithmeticFunction ℂ),
          (s.card:ℝ)≤L ∧ (∀ i∈s,wf Q (w i)) ∧ V (A e Q S)≤V S*(1+t) ∧
          ∀ (I : Finset (ℕ × ℕ × ℕ)) (a : (ℕ × ℕ × ℕ)→ℕ),
            ((I.filter (fun u => (a u).Coprime P)).card:ℝ) ≤
              (I.card:ℝ)*(V (B e Q S)*R true (A e Q S \ B e Q S) (D e Q)+V (A e Q S)*t)+
              ∑ i∈s,∑ d∈P.divisors,((w i) d).re*(((I.filter (fun u => d∣a u)).card:ℝ)-(I.card:ℝ)/d.totient))
    (ordinary :
      let D (e Q : ℝ) := Q^(1+e+e^9)⁻¹
      let A (e Q : ℝ) (S : Finset ℕ) := S.filter (fun p : ℕ => (p:ℝ)<sqrt (D e Q))
      let B (e Q : ℝ) (S : Finset ℕ) := (A e Q S).filter (fun p : ℕ => p.Prime ∧ (p:ℝ)<(D e Q)^(e^2))
      let V (S : Finset ℕ) := ∏ p ∈ S, (1-1/((p:ℝ)-1))
      let R (D : ℝ) (S : Finset ℕ) := ∑ t ∈ S.powerset,
        (if ((t.prod id : ℕ):ℝ)<D ∧ (∀ p ∈ t, let J := t.filter (p≤·)
            ¬Even J.card → ((J.prod id : ℕ):ℝ)*(p:ℝ)^2<D)
          then (if Even t.card then (1:ℝ) else -1) else 0) * ∏ p ∈ t, (1/((p:ℝ)-1))
      ∀ K : ℝ, 0≤K → ∀ t : ℝ, 0<t → ∃ η : ℝ, 0<η ∧ ∀ e : ℝ, 0<e → e<η → e<1/8 →
        ∀ᶠ Q : ℝ in atTop, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2<p ∧ (p:ℝ)<sqrt Q) → (∀ x z : ℝ, 2≤x → x<z → (∏ p ∈ S.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<z), (1-1/((p:ℝ)-1))⁻¹) ≤ log z/log x*(1+K/log x)) →
          V (B e Q S)*R (D e Q) (A e Q S \ B e Q S) ≤ V (A e Q S)*(exp eulerMascheroniConstant+t)) :
    let interval (S : Finset ℕ) (K : ℝ) := ∀ x z : ℝ, 2≤x → x<z →
      (∏ p ∈ S.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<z), (1-1/((p:ℝ)-1))⁻¹) ≤
        log z/log x*(1+K/log x)
    let one (Q : ℝ) (w : ArithmeticFunction ℂ) := (∀ n : ℕ, Q<n → w n=0) ∧ ∀ n : ℕ, ‖w n‖≤1
    let wf (Q : ℝ) (w : ArithmeticFunction ℂ) := one Q w ∧ ∀ A D : ℝ, 1≤A → 1≤D → Q=A*D →
      ∃ g h : ArithmeticFunction ℂ, one A g ∧ one D h ∧ w=g*h
    ∀ K : ℝ, 0≤K → ∀ τ : ℝ, 0<τ → ∃ L : ℝ, 0≤L ∧ ∀ᶠ Q : ℝ in atTop,
      ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2<p ∧ (p:ℝ)<sqrt Q) → interval S K →
      ∃ (s : Finset (List ℕ)) (w : List ℕ → ArithmeticFunction ℂ),
        (s.card:ℝ)≤L ∧ (∀ i ∈ s, wf Q (w i)) ∧ ∀ (I : Finset (ℕ × ℕ × ℕ)) (A : (ℕ × ℕ × ℕ) → ℕ),
          (((I.filter (fun t => (A t).Coprime (S.prod id))).card):ℝ) ≤
            (I.card:ℝ)*(∏ p ∈ S, (1-1/((p:ℝ)-1)))*(exp eulerMascheroniConstant+τ)+
              ∑ i ∈ s, ∑ d ∈ (S.prod id).divisors, ((w i) d).re*
                ((((I.filter (fun t => d ∣ A t)).card):ℝ)-(I.card:ℝ)/d.totient) := by
  dsimp only at rough ordinary ⊢
  intro K hK τ hτ
  let E := exp eulerMascheroniConstant
  let f (t : ℝ) := (1+t)*(E+2*t)
  have hf : ContinuousAt f 0 := by dsimp [f]; fun_prop
  have hevent := hf.eventually (gt_mem_nhds (lt_add_of_pos_right (f 0) hτ))
  obtain ⟨t,ht,_,hsmall⟩ := ((eventually_lt_nhds (by norm_num : (0:ℝ)<1)).and hevent).exists_gt
  have hPrice : (1+t)*(E+2*t) ≤ E+τ := by simpa only [f,mul_zero,add_zero,one_mul] using hsmall.le
  obtain ⟨ηc,hηc,hCertified⟩ := rough K hK t ht
  obtain ⟨ηo,hηo,hOrdinary⟩ := ordinary K hK t ht
  let η := min (1/8:ℝ) (min ηc ηo)
  have hη : 0<η := lt_min (by norm_num) (lt_min hηc hηo)
  let e := η/2
  have he : 0<e := half_pos hη
  have heη : e<η := half_lt_self hη
  have he8 : e<1/8 := heη.trans_le (min_le_left _ _)
  have hec : e<ηc := heη.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have heo : e<ηo := heη.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨L,hL,hCount⟩ := hCertified e he hec he8
  refine ⟨L,hL,?_⟩
  filter_upwards [hCount,hOrdinary e he heo he8] with Q hCount hOrdinary
  intro S hS hDim
  obtain ⟨s,w,hs,hWF,hEdge,hCount⟩ := hCount S hS hDim
  refine ⟨s,w,hs,hWF,?_⟩
  intro I a
  let D := Q^(1+e+e^9)⁻¹
  let A := S.filter (fun p : ℕ => (p:ℝ)<sqrt D)
  let B := A.filter (fun p : ℕ => p.Prime ∧ (p:ℝ)<D^(e^2))
  let V (U : Finset ℕ) := ∏ p∈U, (1-1/((p:ℝ)-1))
  have hCertified := hCount I a
  have hR := OMA.h2SieveRosserUpperIdentity (A\B) D
  dsimp only [D,A,B] at hR
  rw [hR] at hCertified
  refine hCertified.trans ?_
  rw [mul_assoc]
  have hI : 0≤(I.card:ℝ) := Nat.cast_nonneg _
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ hI) le_rfl
  have hV : 0≤V S := by
    apply Finset.prod_nonneg
    intro p hp
    have hp2 : (2:ℝ)<p := by exact_mod_cast (hS p hp).2.1
    exact sub_nonneg.mpr ((div_le_iff₀ (by linarith : 0<(p:ℝ)-1)).mpr (by linarith))
  have hEt : 0≤E+2*t := by dsimp [E]; positivity
  calc
    _ ≤ V A*(E+t)+V A*t := add_le_add (hOrdinary S hS hDim) le_rfl
    _ = V A*(E+2*t) := by ring
    _ ≤ (V S*(1+t))*(E+2*t) := mul_le_mul_of_nonneg_right hEdge hEt
    _ = V S*((1+t)*(E+2*t)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hPrice hV

private theorem siftedBoxFamily
    (dimension :
      let interval (S : Finset ℕ) (K : ℝ) := ∀ x z : ℝ, 2≤x → x<z →
        (∏ p ∈ S.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<z), (1-1/((p:ℝ)-1))⁻¹) ≤
          log z/log x*(1+K/log x)
      ∃ K : ℝ, 0≤K ∧ ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2<p) → interval S K)
    (sieve :
      let interval (S : Finset ℕ) (K : ℝ) := ∀ x z : ℝ, 2≤x → x<z →
        (∏ p ∈ S.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<z), (1-1/((p:ℝ)-1))⁻¹) ≤
          log z/log x*(1+K/log x)
      let one (Q : ℝ) (w : ArithmeticFunction ℂ) := (∀ n : ℕ, Q<n → w n=0) ∧ ∀ n : ℕ, ‖w n‖≤1
      let wf (Q : ℝ) (w : ArithmeticFunction ℂ) := one Q w ∧ ∀ A D : ℝ, 1≤A → 1≤D → Q=A*D →
        ∃ g h : ArithmeticFunction ℂ, one A g ∧ one D h ∧ w=g*h
      ∀ K : ℝ, 0≤K → ∀ τ : ℝ, 0<τ → ∃ L : ℝ, 0≤L ∧ ∀ᶠ Q : ℝ in atTop,
        ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2<p ∧ (p:ℝ)<sqrt Q) → interval S K →
        ∃ (s : Finset (List ℕ)) (w : List ℕ → ArithmeticFunction ℂ),
          (s.card:ℝ)≤L ∧ (∀ i ∈ s, wf Q (w i)) ∧ ∀ (I : Finset (ℕ × ℕ × ℕ)) (A : (ℕ × ℕ × ℕ) → ℕ),
            (((I.filter (fun t => (A t).Coprime (S.prod id))).card):ℝ) ≤
              (I.card:ℝ)*(∏ p ∈ S, (1-1/((p:ℝ)-1)))*(exp eulerMascheroniConstant+τ)+
                ∑ i ∈ s, ∑ d ∈ (S.prod id).divisors, ((w i) d).re*
                  ((((I.filter (fun t => d ∣ A t)).card):ℝ)-(I.card:ℝ)/d.totient))
    (divisorRows :
      let mods (Q : ℝ) := (Icc 1 ⌊Q⌋₊).filter (fun d : ℕ => d.Coprime 2)
      ∀ (I : Finset (ℕ × ℕ × ℕ)) (f : (ℕ × ℕ × ℕ) → ℕ), (∀ t ∈ I, 2≤f t) →
        ∀ (P : ℕ) (Q : ℝ), 0<P → P.Coprime 2 → ∀ w : ArithmeticFunction ℂ, (∀ d : ℕ, Q<d → w d=0) →
          (∑ d ∈ P.divisors, (w d).re*((((I.filter (fun t => d ∣ f t-2)).card):ℝ)-(I.card:ℝ)/d.totient)) =
            ∑ d ∈ mods Q, (if d ∣ P then (w d).re else 0)*
              ((((I.filter (fun t => f t%d=2%d)).card):ℝ)-(I.card:ℝ)/d.totient))
    :
      let primes (x : ℝ) := (Icc 1 ⌊2*x⌋₊).filter (fun p : ℕ => x<(p:ℝ) ∧ p.Prime)
      let B (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
      let f (t : ℕ × ℕ × ℕ) := t.1*t.2.1*t.2.2
      let ps (z : ℝ) := (range (⌊z⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ 2<p ∧ (p:ℝ)<z)
      let P (z : ℝ) := ∏ p ∈ ps z, p
      let V (z : ℝ) := ∏ p ∈ ps z, (1-1/((p:ℝ)-1))
      let mods (Q : ℝ) := (Icc 1 ⌊Q⌋₊).filter (fun d : ℕ => d.Coprime 2)
      let one (Q : ℝ) (w : ArithmeticFunction ℂ) := (∀ n : ℕ, Q<n → w n=0) ∧ ∀ n : ℕ, ‖w n‖≤1
      let wf (Q : ℝ) (w : ArithmeticFunction ℂ) := one Q w ∧ ∀ A D : ℝ, 1≤A → 1≤D → Q=A*D →
        ∃ g h : ArithmeticFunction ℂ, one A g ∧ one D h ∧ w=g*h
      let row (Y a b c Q : ℝ) (u : ArithmeticFunction ℂ) := ∑ d ∈ mods Q,
        (if d ∣ P (sqrt Q) then (u d).re else 0) *
        ((((B Y a b c).filter (fun t => f t%d=2%d)).card:ℝ) - ((B Y a b c).card:ℝ)/d.totient)
      ∀ τ : ℝ, 0<τ → ∃ L : ℝ, 0≤L ∧ ∀ᶠ Y : ℝ in atTop,
        let Q := Y^(541/1000:ℝ)
        ∃ (s : Finset (List ℕ)) (w : List ℕ → ArithmeticFunction ℂ),
          (s.card:ℝ)≤L ∧ (∀ i ∈ s, wf Q (w i)) ∧ ∀ a b c : ℝ,
            (((B Y a b c).filter (fun t => (f t-2).Coprime (P (sqrt Q)))).card:ℝ) ≤
              ((B Y a b c).card:ℝ)*V (sqrt Q)*(exp eulerMascheroniConstant+τ)+
                ∑ i ∈ s, row Y a b c Q (w i) := by
  dsimp only
  intro τ hτ
  obtain ⟨K,hK,hinterval⟩ := dimension
  obtain ⟨L,hL,hfamily⟩ := sieve K hK τ hτ
  refine ⟨L,hL,?_⟩
  filter_upwards [(tendsto_rpow_atTop (show (0:ℝ)<541/1000 by norm_num)).eventually hfamily] with Y hY
  let Q := Y^(541/1000:ℝ)
  let S := (range (⌊sqrt Q⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ 2<p ∧ (p:ℝ)<sqrt Q)
  let P := S.prod id
  have hS (p : ℕ) (hp : p∈S) : p.Prime ∧ 2<p ∧ (p:ℝ)<sqrt Q := (mem_filter.mp hp).2
  have hP : 0<P := prod_pos (fun p hp => (hS p hp).1.pos)
  have hodd : P.Coprime 2 := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    exact (Nat.coprime_primes (hS p hp).1 Nat.prime_two).mpr (ne_of_gt (hS p hp).2.1)
  obtain ⟨s,w,hs,hw,hcover⟩ := hY S hS (hinterval S (fun p hp => ⟨(hS p hp).1,(hS p hp).2.1⟩))
  refine ⟨s,w,hs,hw,?_⟩
  intro a b c
  let primes (x : ℝ) := (Icc 1 ⌊2*x⌋₊).filter (fun p : ℕ => x<(p:ℝ) ∧ p.Prime)
  let B (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
  let f (t : ℕ × ℕ × ℕ) := t.1*t.2.1*t.2.2
  let I := B Y a b c
  have hmin (t : ℕ × ℕ × ℕ) (ht : t∈I) : 2≤f t := by
    obtain ⟨h1,h23⟩ := mem_product.mp ht
    obtain ⟨h2,h3⟩ := mem_product.mp h23
    have k1 := (mem_filter.mp h1).2.2.two_le
    have k2 := (mem_filter.mp h2).2.2.two_le
    have k3 := (mem_filter.mp h3).2.2.two_le
    exact (by decide : 2 ≤ 2*2*2).trans (Nat.mul_le_mul (Nat.mul_le_mul k1 k2) k3)
  have hc := hcover I (fun t => f t-2)
  refine hc.trans_eq (congrArg (fun v : ℝ =>
    (I.card:ℝ)*(∏ p ∈ S, (1-1/((p:ℝ)-1)))*(exp eulerMascheroniConstant+τ)+v) ?_)
  exact sum_congr rfl (fun i hi => divisorRows I f hmin P Q hP hodd (w i) (hw i hi).1.1)

private theorem primeShiftBound
    (family :
      let primes (x : ℝ) := (Icc 1 ⌊2*x⌋₊).filter (fun p : ℕ => x<(p:ℝ) ∧ p.Prime)
      let B (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
      let f (t : ℕ × ℕ × ℕ) := t.1*t.2.1*t.2.2
      let ps (z : ℝ) := (range (⌊z⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ 2<p ∧ (p:ℝ)<z)
      let P (z : ℝ) := ∏ p ∈ ps z, p
      let V (z : ℝ) := ∏ p ∈ ps z, (1-1/((p:ℝ)-1))
      let mods (Q : ℝ) := (Icc 1 ⌊Q⌋₊).filter (fun d : ℕ => d.Coprime 2)
      let one (Q : ℝ) (w : ArithmeticFunction ℂ) := (∀ n : ℕ, Q<n → w n=0) ∧ ∀ n : ℕ, ‖w n‖≤1
      let wf (Q : ℝ) (w : ArithmeticFunction ℂ) := one Q w ∧ ∀ A D : ℝ, 1≤A → 1≤D → Q=A*D →
        ∃ g h : ArithmeticFunction ℂ, one A g ∧ one D h ∧ w=g*h
      let row (Y a b c Q : ℝ) (u : ArithmeticFunction ℂ) := ∑ d ∈ mods Q,
        (if d ∣ P (sqrt Q) then (u d).re else 0) *
        ((((B Y a b c).filter (fun t => f t%d=2%d)).card:ℝ) - ((B Y a b c).card:ℝ)/d.totient)
      ∀ τ : ℝ, 0<τ → ∃ L : ℝ, 0≤L ∧ ∀ᶠ Y : ℝ in atTop,
        let Q := Y^(541/1000:ℝ)
        ∃ (s : Finset (List ℕ)) (w : List ℕ → ArithmeticFunction ℂ),
          (s.card:ℝ)≤L ∧ (∀ i ∈ s, wf Q (w i)) ∧ ∀ a b c : ℝ,
            (((B Y a b c).filter (fun t => (f t-2).Coprime (P (sqrt Q)))).card:ℝ) ≤
              ((B Y a b c).card:ℝ)*V (sqrt Q)*(exp eulerMascheroniConstant+τ)+
                ∑ i ∈ s, row Y a b c Q (w i))
    (density :
      let ps (z : ℝ) := (range (⌊z⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ 2<p ∧ (p:ℝ)<z)
      let V (z : ℝ) := ∏ p ∈ ps z, (1-1/((p:ℝ)-1))
      ∃ τ : ℝ, 0<τ ∧ ∀ᶠ Y : ℝ in atTop,
        V (sqrt (Y^(541/1000:ℝ)))*(exp eulerMascheroniConstant+τ) ≤
          (4*(6603/10000:ℝ)/(541/1000)+1/10000)/log Y)
    (rows :
      let primes (x : ℝ) := (Icc 1 ⌊2*x⌋₊).filter (fun p : ℕ => x<(p:ℝ) ∧ p.Prime)
      let B (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
      let f (t : ℕ × ℕ × ℕ) := t.1*t.2.1*t.2.2
      let ps (z : ℝ) := (range (⌊z⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ 2<p ∧ (p:ℝ)<z)
      let P (z : ℝ) := ∏ p ∈ ps z, p
      let mods (Q : ℝ) := (Icc 1 ⌊Q⌋₊).filter (fun d : ℕ => d.Coprime 2)
      let one (Q : ℝ) (w : ArithmeticFunction ℂ) := (∀ n : ℕ, Q<n → w n=0) ∧ ∀ n : ℕ, ‖w n‖≤1
      let wf (Q : ℝ) (w : ArithmeticFunction ℂ) := one Q w ∧ ∀ A D : ℝ, 1≤A → 1≤D → Q=A*D →
        ∃ g h : ArithmeticFunction ℂ, one A g ∧ one D h ∧ w=g*h
      let row (Y a b c Q : ℝ) (u : ArithmeticFunction ℂ) := ∑ d ∈ mods Q,
        (if d ∣ P (sqrt Q) then (u d).re else 0) *
        ((((B Y a b c).filter (fun t => f t%d=2%d)).card:ℝ) - ((B Y a b c).card:ℝ)/d.totient)
      let angles (a b c : ℝ) := 9/100≤a ∧ a≤21/100 ∧ 39/100≤b ∧ 39/100≤c ∧ a+b+c=1
      let e (Y a b c : ℝ) (d : ℕ) : ℂ :=
        (((B Y a b c).filter (fun t => f t%d=2%d)).card:ℂ) -
        (((B Y a b c).filter (fun t => (f t).Coprime d)).card:ℂ)/(d.totient:ℂ)
      ∀ C : ℝ, 0≤C → ∃ A : ℝ, 0≤A ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, angles a b c →
        let Q := Y^(541/1000:ℝ)
        (∀ v : ArithmeticFunction ℂ, wf Q v → ‖∑ d ∈ mods Q, v d*e Y a b c d‖ ≤ C*Y/(log Y)^30) →
        ∀ v : ArithmeticFunction ℂ, wf Q v → row Y a b c Q v ≤ A*Y/(log Y)^6)
    (passes :
      let primes (x : ℝ) := (Icc 1 ⌊2*x⌋₊).filter (fun p : ℕ => x<(p:ℝ) ∧ p.Prime)
      let B (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
      let f (t : ℕ × ℕ × ℕ) := t.1*t.2.1*t.2.2
      let ps (z : ℝ) := (range (⌊z⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ 2<p ∧ (p:ℝ)<z)
      let P (z : ℝ) := ∏ p ∈ ps z, p
      ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, a+b+c=1 →
        let Q := Y^(541/1000:ℝ)
        (((B Y a b c).filter (fun t => (f t-2).Prime)).card:ℝ) ≤ (((B Y a b c).filter (fun t => (f t-2).Coprime (P (sqrt Q)))).card:ℝ))
    :
      let primes (v : ℝ) := (Icc 1 ⌊2*v⌋₊).filter (fun p : ℕ => v<(p:ℝ) ∧ p.Prime)
      let box (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
      let angles (a b c : ℝ) := 9/100≤a ∧ a≤21/100 ∧ 39/100≤b ∧ 39/100≤c ∧ a+b+c=1
      let prod (t : ℕ × ℕ × ℕ) := t.1*t.2.1*t.2.2
      let mods (Q : ℝ) := (Icc 1 ⌊Q⌋₊).filter (fun d : ℕ => d.Coprime 2)
      let err (Y a b c : ℝ) (d : ℕ) : ℂ :=
        (((box Y a b c).filter (fun t => prod t % d = 2 % d)).card : ℂ) -
        (((box Y a b c).filter (fun t => (prod t).Coprime d)).card : ℂ)/(d.totient : ℂ)
      let one (Q : ℝ) (w : ArithmeticFunction ℂ) :=
        (∀ n : ℕ, Q<n → w n=0) ∧ (∀ n : ℕ, ‖w n‖≤1)
      let factorable (Q : ℝ) (w : ArithmeticFunction ℂ) :=
        one Q w ∧ ∀ A B : ℝ, 1≤A → 1≤B → Q=A*B →
          ∃ f g : ArithmeticFunction ℂ, one A f ∧ one B g ∧ w=f*g
      let K := 4*(6603/10000:ℝ)/(541/1000)
      (∃ C : ℝ, 0≤C ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, angles a b c →
        let Q := Y^(541/1000:ℝ)
        ∀ w : ArithmeticFunction ℂ, factorable Q w →
          ‖∑ d ∈ mods Q, w d * err Y a b c d‖ ≤ C*Y/(log Y)^30) →
      ∃ R : ℝ, 0≤R ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, angles a b c →
        (((box Y a b c).filter (fun t => (prod t-2).Prime)).card : ℝ) ≤
          ((box Y a b c).card:ℝ)*((K+1/10000)/log Y)+R*Y/(log Y)^6 := by
  dsimp only
  intro distribution
  obtain ⟨C,hC,hd⟩ := distribution
  obtain ⟨τ,hτ,he⟩ := density
  obtain ⟨L,hL,hf⟩ := family τ hτ
  obtain ⟨A,hA,hr⟩ := rows C hC
  refine ⟨L*A,mul_nonneg hL hA,?_⟩
  filter_upwards [hd,he,hf,hr,passes,eventually_ge_atTop (1:ℝ)] with Y hdY heY hfY hrY hpY hY
  intro a b c h
  let primes (x : ℝ) := (Icc 1 ⌊2*x⌋₊).filter (fun p : ℕ => x<(p:ℝ) ∧ p.Prime)
  let B (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
  let f (t : ℕ × ℕ × ℕ) := t.1*t.2.1*t.2.2
  let ps (z : ℝ) := (range (⌊z⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ 2<p ∧ (p:ℝ)<z)
  let P (z : ℝ) := ∏ p ∈ ps z, p
  let V (z : ℝ) := ∏ p ∈ ps z, (1-1/((p:ℝ)-1))
  let mods (Q : ℝ) := (Icc 1 ⌊Q⌋₊).filter (fun d : ℕ => d.Coprime 2)
  let row (Y a b c Q : ℝ) (u : ArithmeticFunction ℂ) := ∑ d ∈ mods Q,
    (if d ∣ P (sqrt Q) then (u d).re else 0) *
    ((((B Y a b c).filter (fun t => f t%d=2%d)).card:ℝ) - ((B Y a b c).card:ℝ)/d.totient)
  let Q := Y^(541/1000:ℝ)
  let M : ℝ := (B Y a b c).card
  have hM : 0≤M := Nat.cast_nonneg _
  let k : ℝ := (4*(6603/10000:ℝ)/(541/1000)+1/10000)/log Y
  change V (sqrt Q)*(exp eulerMascheroniConstant+τ) ≤ k at heY
  obtain ⟨s,w,hs,hw,hcover⟩ := hfY
  have hprime := hpY a b c h.2.2.2.2
  have hcover' := hcover a b c
  have hsum : (∑ i ∈ s, row Y a b c Q (w i)) ≤ (s.card:ℝ)*(A*Y/(log Y)^6) := by
    calc
      _ ≤ ∑ _i ∈ s, (A*Y/(log Y)^6) := sum_le_sum (fun i hi => hrY a b c h (hdY a b c h) (w i) (hw i hi))
      _ = _ := by simp [nsmul_eq_mul]
  have hy : 0≤Y := (by norm_num : (0:ℝ)≤1).trans hY
  have hn : 0≤A*Y/(log Y)^6 := div_nonneg (mul_nonneg hA hy) (by positivity)
  have herr : (∑ i ∈ s, row Y a b c Q (w i)) ≤ (L*A)*Y/(log Y)^6 := by
    calc
      _ ≤ (s.card:ℝ)*(A*Y/(log Y)^6) := hsum
      _ ≤ L*(A*Y/(log Y)^6) := mul_le_mul_of_nonneg_right hs hn
      _ = _ := by ring
  have hmain : M*V (sqrt Q)*(exp eulerMascheroniConstant+τ) ≤ M*k := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left heY hM
  exact (hprime.trans hcover').trans (add_le_add hmain herr)

namespace OMA.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1_H2_R1

open Set (Ioi Ioc)

def H1 : Prop :=
  let g (p : ℕ) : ℝ := 1/((p:ℝ)-1)
  let V (S : Finset ℕ) := ∏ p∈S,(1-g p)
  let R (b : Bool) (S : Finset ℕ) (D : ℝ) := ∑ t∈S.powerset,
    (if ((t.prod id:ℕ):ℝ)<D ∧ ∀ p∈t,let U:=t.filter (p≤·)
        U.card%2=(if b then 1 else 0)→((U.prod id:ℕ):ℝ)*(p:ℝ)^2<D
      then (-1:ℝ)^t.card else 0)*∏ p∈t,g p
  let dim (S : Finset ℕ) (K : ℝ) := ∀ x z : ℝ,2≤x→x<z→
    (∏ p∈S.filter (fun p : ℕ=>p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<z),(1-g p)⁻¹)≤log z/log x*(1+K/log x)
  let valid (S : Finset ℕ) (z : ℝ) := ∀ p∈S,p.Prime ∧ 2<p ∧ (p:ℝ)<z
  let D (e Q : ℝ) := Q^(1+e+e^9)⁻¹
  let A e Q (S : Finset ℕ) := S.filter (fun p : ℕ=>(p:ℝ)<sqrt (D e Q))
  let B e Q S := (A e Q S).filter (fun p : ℕ=>p.Prime ∧ (p:ℝ)<(D e Q)^(e^2))
  let one (Q : ℝ) (w : ArithmeticFunction ℂ) := (∀ n : ℕ,Q<n→w n=0) ∧ ∀ n,‖w n‖≤1
  let wf Q w := one Q w ∧ ∀ A B : ℝ,1≤A→1≤B→Q=A*B→∃ f g,one A f ∧ one B g ∧ w=f*g
  let X := ℕ×ℕ×ℕ
  let card (I : Finset X) (q : X→Prop) [DecidablePred q] : ℝ := (I.filter q).card
  ((∃ C>0,∀ K≥0,∀ e : ℝ,0<e→e<1/8→∀ᶠ D : ℝ in atTop,∀ B,
      valid B (D^(e^2))→dim B K→∀ b,|R b B (D^e)-V B|≤V B*(C*exp (-(1/e)))) →
    (∃ K≥0,∀ S,(∀ p∈S,p.Prime ∧ 2<p)→dim S K) ∧
    ∀ K≥0,∀ t>0,∃ η>0,∀ e : ℝ,0<e→e<η→e<1/8→∃ L≥0,∀ᶠ Q : ℝ in atTop,∀ S,
      valid S (sqrt Q)→dim S K→let P:=S.prod id
      ∃ (s : Finset (List ℕ)) (w : List ℕ→ArithmeticFunction ℂ),
        (s.card:ℝ)≤L ∧ (∀ i∈s,wf Q (w i)) ∧ V (A e Q S)≤V S*(1+t) ∧
        ∀ I (a : X→ℕ),card I (fun u=>(a u).Coprime P)≤
          (I.card:ℝ)*(V (B e Q S)*R true (A e Q S \ B e Q S) (D e Q)+V (A e Q S)*t)+
          ∑ i∈s,∑ d∈P.divisors,((w i) d).re*(card I (fun u=>d∣a u)-(I.card:ℝ)/d.totient)) ∧
  (∀ (P H D : ℕ) (Q E A B : ℝ) (s : Finset ℕ) (Δ : ℕ→ℂ),
    Squarefree P→0<H→H≤D→0≤A→0≤B→(∀ d∈s,0<d ∧ d≤D)→
    (∀ w,wf Q w→‖∑ d∈s,w d*Δ d‖≤E)→(∀ n : ℕ,1≤n→n≤D→‖Δ n‖≤A/(n:ℝ)+B)→
    ∀ w,wf Q w→‖∑ d∈s,(w d*Δ d)*(if d∣P then (1:ℂ) else 0)‖≤
      (∑ b∈Icc 1 H,if Squarefree b then (3:ℝ)^b.primeFactors.card else 0)*E+
      (A*(1+log (D:ℝ))+B*(D:ℝ))/(H:ℝ))

def H2 : Prop :=
  let e (b: Bool) : ℝ:=if b then 1 else 0
  let W (F: Bool→ℝ→ℝ) b s:=s^2*F b s
  let R F:=∀ b, ContinuousOn (F b) (Ioi 0) ∧ (∀ s>0,0<F b s) ∧
    (∀ s∈Ioc 0 (2+e b),W F b s=2-e b) ∧
    (∀ s>2+e b,HasDerivAt (W F b) (-s*F (!b) (s-1)) s) ∧
    Tendsto (W F b) atTop (𝓝 0) ∧ ∃ C≥0,∀ᶠ s in atTop,|F b s|≤C*exp (-s)
  let P (S: BoundingSieve):=S.prodPrimes.primeFactors
  let V S (z: ℝ):=∏ p ∈ (P S).filter (fun p: ℕ => (p:ℝ)<z), (1-S.nu p)
  let T S n D z:=∑ i∈Icc 1 n with i%2=n%2,
    Nat.rec (fun _ _=>0) (fun m f D z=>∑ p∈P S with p<z ∧ D≤p^(m+3) ∧ (0 < m→Odd (m+1)→p^3<D),
      S.nu p*(if m=0 then V S p else f (D ⌈/⌉ p) p)) i D z
  let dim S K:=∀ x y: ℝ,2≤x→x≤y→V S x/V S y≤log y/log x*(1+K/log x)
  let σ (D d: ℝ):=(log D)^(1/d)*log (log (27*D))
  let U (D d s: ℝ):=1+s^d/log D
  let q (F: Bool→ℝ→ℝ) b (D d Δ s: ℝ):=(U D d s)^(s-1)*(s-1)*F (!b) (s-1)*(s/(s-1))^Δ
  let L F b (D d a s: ℝ):=(U D d (s+a))^s*W F b s
  let z (D: ℕ) (s: ℝ):=⌈(D:ℝ)^(1/s)⌉₊
  let G F:=∀ d Δ: ℝ,1<d→0<Δ→Δ<1→∃ A>1,∀ D≥A,∀ b,
    (∀ a,a=0∨a=1→AntitoneOn (L F b D d a) (Set.Icc (2+e b) (σ D d))) ∧
    AntitoneOn (fun s=>q F b D d Δ s*s) (Ioc (2+e b) (σ D d)) ∧
    ∀ s∈Set.Icc (2+e b) (σ D d), (∫ x in s..σ D d,q F b D d Δ x)<(1-1/σ D d)^(1-Δ)*L F b D d 0 s
  let B F:=∀ d Δ θ: ℝ,0<Δ→Δ<1→7/(1-Δ)<d→0<θ→2/d<1/θ→2/θ+3/d<1-Δ→
    ∃ a>0,∀ A≥a,∃ C>0,∀ S K,2≤K→dim S K→∀ (N D: ℕ) s,2≤D→1<s→(2≤ s∨Odd N)→
    (log D≤A*K^θ∨2≤ s∧σ D d≤ s)→T S N D (z D s)≤C*V S D*
      (exp (sqrt K)/(log D*σ D d))*(U D d s)^s*s*F (decide (Odd N)) s*(log D)^(-Δ)
  let A F:=∃ C≥1,∀ b s t,2≤ s→s≤t→F (!b) (s-1)/F b s≤C*(t*log (exp 1*t))
  ∀ F,R F→G F ∧ B F ∧ A F

def H3 : Prop :=
  let e (b: Bool) : ℝ:=if b then 1 else 0
  let W (F: Bool→ℝ→ℝ) b s:=s^2*F b s
  let R F:=∀ b, ContinuousOn (F b) (Ioi 0) ∧ (∀ s>0,0<F b s) ∧
    (∀ s∈Ioc 0 (2+e b),W F b s=2-e b) ∧
    (∀ s>2+e b,HasDerivAt (W F b) (-s*F (!b) (s-1)) s) ∧
    Tendsto (W F b) atTop (𝓝 0) ∧ ∃ C≥0,∀ᶠ s in atTop,|F b s|≤C*exp (-s)
  let P (S: BoundingSieve):=S.prodPrimes.primeFactors
  let V S (z: ℝ):=∏ p ∈ (P S).filter (fun p: ℕ => (p:ℝ)<z), (1-S.nu p)
  let T S n D z:=∑ i∈Icc 1 n with i%2=n%2,
    Nat.rec (fun _ _=>0) (fun m f D z=>∑ p∈P S with p<z ∧ D≤p^(m+3) ∧ (0 < m→Odd (m+1)→p^3<D),
      S.nu p*(if m=0 then V S p else f (D ⌈/⌉ p) p)) i D z
  let dim S K:=∀ x y: ℝ,2≤x→x≤y→V S x/V S y≤log y/log x*(1+K/log x)
  let σ (D d: ℝ):=(log D)^(1/d)*log (log (27*D))
  let U (D d s: ℝ):=1+s^d/log D
  let q (F: Bool→ℝ→ℝ) b (D d Δ s: ℝ):=(U D d s)^(s-1)*(s-1)*F (!b) (s-1)*(s/(s-1))^Δ
  let L F b (D d a s: ℝ):=(U D d (s+a))^s*W F b s
  let z (D: ℕ) (s: ℝ):=⌈(D:ℝ)^(1/s)⌉₊
  let G F:=∀ d Δ: ℝ,1<d→0<Δ→Δ<1→∃ A>1,∀ D≥A,∀ b,
    (∀ a,a=0∨a=1→AntitoneOn (L F b D d a) (Set.Icc (2+e b) (σ D d))) ∧
    AntitoneOn (fun s=>q F b D d Δ s*s) (Ioc (2+e b) (σ D d)) ∧
    ∀ s∈Set.Icc (2+e b) (σ D d), (∫ x in s..σ D d,q F b D d Δ x)<(1-1/σ D d)^(1-Δ)*L F b D d 0 s
  let B F:=∀ d Δ θ: ℝ,0<Δ→Δ<1→7/(1-Δ)<d→0<θ→2/d<1/θ→2/θ+3/d<1-Δ→
    ∃ a>0,∀ A≥a,∃ C>0,∀ S K,2≤K→dim S K→∀ (N D: ℕ) s,2≤D→1<s→(2≤ s∨Odd N)→
    (log D≤A*K^θ∨2≤ s∧σ D d≤ s)→T S N D (z D s)≤C*V S D*
      (exp (sqrt K)/(log D*σ D d))*(U D d s)^s*s*F (decide (Odd N)) s*(log D)^(-Δ)
  let A F:=∃ C≥1,∀ b s t,2≤ s→s≤t→F (!b) (s-1)/F b s≤C*(t*log (exp 1*t))
  let J n s:=∑ i∈Icc 1 n with i%2=n%2,
    Nat.rec (fun _=>0) (fun m f x=>if m=0 then (3-min x 3)/x else
      let a: ℝ:=(m:ℝ)+3
      x⁻¹*∫ t in min (max x (2+(((m+1)%2:ℕ):ℝ))) a..a,f (t-1)) i s
  (∀ F,R F→G F ∧ B F ∧ A F)→∀ F,R F→∃ C≥3,∀ S K,2≤K→dim S K→∀ (N D : ℕ) s,1≤N→2≤D→2≤ s→s≤σ D 12→2≤z D s→
    T S N D (z D s)≤V S (z D s)*(J N s+C*exp (sqrt K)*(U D 12 s)^s*s*F (decide (Odd N)) s*(log D)^(-(1/3:ℝ)))

def H4 : Prop :=
  let P (S : BoundingSieve) := S.prodPrimes.primeFactors
  let V S (s : ℝ) := ∏ p ∈ (P S).filter (fun p : ℕ => (p:ℝ)<s), (1-S.nu p)
  let v (S : BoundingSieve) : ℕ → ℕ → ℕ → ℝ := Nat.rec (fun _ _ => 0) (fun n f D z =>
    ∑ p ∈ ((P S).filter (·<z)).filter (fun p => if n=0 then D≤p^3 else
      D≤p^(n+3) ∧ (Odd (n+1) → p^3<D)), S.nu p*(if n=0 then V S p else f (D ⌈/⌉ p) p))
  let T S N D z :=
    ∑ n∈(range (N+1)).filter (fun n => 1≤n ∧ n%2=N%2), v S n D z
  let dim S K := ∀ x y : ℝ, 2≤x → x≤y →
    (∏ p ∈ (P S).filter (fun p : ℕ => x≤(p:ℝ) ∧ (p:ℝ)<y), (1-S.nu p)⁻¹)≤log y/log x*(1+K/log x)
  let L : ℕ → ℝ → ℝ := Nat.rec (fun _ => 0) (fun n f s =>
    if n=0 then s⁻¹*(3-min s 3) else s⁻¹*∫ t in
    min (max s (2+(((n+1)%2:ℕ):ℝ))) (2+((n+1:ℕ):ℝ))..(2+((n+1:ℕ):ℝ)), f (t-1))
  let J N s := ∑ n∈Icc 1 N, if n%2=N%2 then L n s else 0
  let a (b : Bool) : ℝ := if b then 1 else 0
  let W (F : Bool→ℝ→ℝ) b s := s^2*F b s
  let reg F := ∀ b, ContinuousOn (F b) (Ioi 0) ∧ (∀ s>0,0<F b s) ∧
    (∀ s∈Ioc 0 (2+a b), W F b s=2-a b) ∧
    (∀ s>2+a b, HasDerivAt (W F b) (-s*F (!b) (s-1)) s) ∧
    Tendsto (W F b) atTop (𝓝 0) ∧ (∃ C≥0, ∀ᶠ s in atTop, |F b s|≤C*exp (-s))
  let R (b : Bool) (S : BoundingSieve) (D : ℝ) := ∑ t∈(P S).powerset,
    (if ((t.prod id:ℕ):ℝ)<D ∧ (∀ p∈t, let U:=t.filter (p≤·);
      U.card%2=(if b then 1 else 0) → ((U.prod id:ℕ):ℝ)*(p:ℝ)^2<D)
      then (-1:ℝ)^t.card else 0)*∏ p∈t,S.nu p
  (∀ F, reg F → ∃ C>0, ∀ S K, 2≤K → dim S K → ∀ N D : ℕ, 1≤N → 2≤D → ∀ s : ℝ,
    2≤ s → s^13≤log D → exp 1≤log D → let z := ⌈(D:ℝ)^(1/s)⌉₊; 2≤z →
    T S N D z≤V S z*(J N s+C*exp (sqrt K)*s*F (decide (Odd N)) s*(log D)^(-(1/3:ℝ)))) →
  ∃ C>0, ∀ S K, 2≤K → dim S K → ∀ D z : ℝ, 1<D → 1<z → z≤D →
    (∀ p∈P S,(p:ℝ)<z) → let r := (⌈D⌉₊:ℝ); let s:=log r/log z;
    2≤ s → s^13≤log r → exp 1≤log r → ∀ b,
    let N:=2*(P S).card+(if b then 1 else 2)
    let E:=exp (sqrt K)*(log r)^(-(1/3:ℝ))
    |R b S D-V S z|≤V S z*min (J N s+C*exp (-s)*E) (C*exp (-s)*(1+E))

theorem main : H1 → H2 → H3 → H4 → OMA.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1.H2 := by
  intro hCert hIngredients hDepth hRosser hMass hEuler
  obtain ⟨hCount,hTruncate⟩ := hCert
  have hBothSigns := hRosser (sieveReduceMovingRange (hDepth hIngredients))
  obtain ⟨hDimension,hRough⟩ := hCount (h2Weight_smallFromTerminal hBothSigns)
  have hOrdinary := ordinaryFromMass (_root_.OMA.h2SieveOrdinaryDiscrete hBothSigns) hMass
  exact primeShiftBound
    (siftedBoxFamily hDimension (sieveFamilyFromRoughCount hRough hOrdinary)
      _root_.OMA.H2SieveDivisorRowsPackaged)
    hEuler (_root_.OMA.H2SieveRowComparisonPackaged hTruncate) _root_.OMA.H2SievedBoxPrimesPackaged


end OMA.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1_H2_R1
