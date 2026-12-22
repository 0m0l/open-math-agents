import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1_H2_R1
import Mathlib

-- Adapted Apache-2.0 material from subfish-zhou/goldbach-lean, revision 9d4c3a4.
section
section
section
namespace MathlibNt.SieveTheory.LinearSieve
open Real BoundingSieve
open scoped Classical
theorem h2Sieve_mem_foldr_insert_iff {x : ℕ} {P : Finset ℕ} :
    ∀ qs : List ℕ, x ∈ qs.foldr insert P ↔ x ∈ P ∨ x ∈ qs
  | [] => by simp
  | q :: qs => by
      rw [List.foldr_cons]
      simp only [Finset.mem_insert, h2Sieve_mem_foldr_insert_iff qs, List.mem_cons]
      aesop
end MathlibNt.SieveTheory.LinearSieve
end
end
end

section
section
section
namespace MathlibNt.SieveTheory.LinearSieve
open Real BoundingSieve
open scoped Classical
theorem sorted_prefix_prod_eq_filter_ge (s : Finset ℕ) (i : ℕ)
    (hi : i < (s.sort (· ≥ ·)).length) :
    (s.filter (fun q => (s.sort (· ≥ ·))[i] ≤ q)).prod id =
      ((s.sort (· ≥ ·)).take i).prod * (s.sort (· ≥ ·))[i] := by
  rw [← sorted_prefix_toFinset_eq_filter_ge s i hi]
  rw [List.prod_toFinset id (Finset.sort_nodup s (· ≥ ·)).take]
  simp only [List.map_id_fun, id_eq]
  rw [← List.take_concat_get hi, List.prod_concat]
end MathlibNt.SieveTheory.LinearSieve
end
end
end

section
section
section
namespace MathlibNt.SieveTheory.LinearSieve
open Real BoundingSieve
open scoped Classical
theorem h2Sieve_lt_ceilDiv_iff_mul_lt_nat
    {D c n : ℕ} (hc : 0 < c) :
    n < D ⌈/⌉ c ↔ c * n < D := by
  rw [← not_le, ceilDiv_le_iff_le_mul hc]
  omega
end MathlibNt.SieveTheory.LinearSieve
end
end
end

section
section
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
theorem h2Sieve_exists_first_zero_on {H : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn H (Icc a b)) (ha : 0 < H a) (hb : H b ≤ 0) :
    ∃ c ∈ Ioc a b, H c = 0 ∧ ∀ x ∈ Ico a c, 0 < H x := by
  have hex : ∃ x ∈ Icc a b, H x = 0 :=
    intermediate_value_Icc' hab hc ⟨hb, ha.le⟩
  let S := Icc a b ∩ H ⁻¹' ({0} : Set ℝ)
  have hclosed : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hcompact : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  have hne : S.Nonempty := by
    rcases hex with ⟨x, hx, hz⟩
    exact ⟨x, hx, hz⟩
  obtain ⟨c, hcS, hmin⟩ := hcompact.exists_isMinOn hne continuous_id.continuousOn
  have hcz : H c = 0 := hcS.2
  have hac : a < c := lt_of_le_of_ne hcS.1.1 (by
    intro h
    rw [← h] at hcz
    linarith)
  refine ⟨c, ⟨hac, hcS.1.2⟩, hcz, ?_⟩
  intro x hx
  by_contra hpos
  have hxnonpos : H x ≤ 0 := le_of_not_gt hpos
  obtain ⟨y, hy, hyz⟩ := intermediate_value_Icc' hx.1
    (hc.mono (Icc_subset_Icc le_rfl (hx.2.le.trans hcS.1.2))) ⟨hxnonpos, ha.le⟩
  have hcy : c ≤ y := hmin ⟨⟨hy.1, hy.2.trans (hx.2.le.trans hcS.1.2)⟩, hyz⟩
  linarith [hy.2, hx.2]
end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
end
end
end
end

section
section
section
open scoped ArithmeticFunction.Moebius
open scoped ArithmeticFunction.zeta
namespace MathlibNt.SieveTheory.SwitchingPrinciple
open Real Finset
open MeasureTheory intervalIntegral
open scoped Classical
open scoped Asymptotics
open Internal
theorem suzuki_supportedPrimes_real_eq_inter_Ico
    (S : BoundingSieve) {w z : ℝ} (_hw : 0 ≤ w) (_hz : 0 ≤ z) :
    S.prodPrimes.primeFactors.filter
        (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z) =
      S.prodPrimes.primeFactors ∩ Finset.Ico ⌈w⌉₊ ⌈z⌉₊ := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_Ico]
  rw [Nat.ceil_le, Nat.lt_ceil]
end MathlibNt.SieveTheory.SwitchingPrinciple
end
end
end

section
section
section
open scoped ArithmeticFunction.Moebius
open scoped ArithmeticFunction.zeta
namespace MathlibNt.SieveTheory.SwitchingPrinciple
open Real Finset
open MeasureTheory intervalIntegral
open scoped Classical
open scoped Asymptotics
open Internal
theorem suzuki_supportedPrimes_real_eq_ceil
    (S : BoundingSieve) {w z : ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z) :
    S.prodPrimes.primeFactors.filter
        (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z) =
      S.prodPrimes.primeFactors.filter
        (fun p : ℕ => ⌈w⌉₊ ≤ p ∧ p < ⌈z⌉₊) := by
  rw [suzuki_supportedPrimes_real_eq_inter_Ico S hw hz]
  ext p
  simp
end MathlibNt.SieveTheory.SwitchingPrinciple
end
end
end

section
section
section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
theorem h2Sieve_foldr_insert_empty_eq_toFinset : ∀ qs : List ℕ,
    qs.foldr insert ∅ = qs.toFinset
  | [] => by simp
  | q :: qs => by simp [h2Sieve_foldr_insert_empty_eq_toFinset qs]
end MathlibNt.SieveTheory
end
end
end

section
section
section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
theorem ceilDiv_ceilDiv_eq {D a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (D ⌈/⌉ a) ⌈/⌉ b = D ⌈/⌉ (a * b) := by
  apply Nat.le_antisymm
  · apply (ceilDiv_le_iff_le_mul hb).2
    apply (ceilDiv_le_iff_le_mul ha).2
    rw [← mul_assoc]
    exact (ceilDiv_le_iff_le_mul (Nat.mul_pos ha hb)).1 le_rfl
  · apply (ceilDiv_le_iff_le_mul (Nat.mul_pos ha hb)).2
    rw [mul_assoc]
    exact (ceilDiv_le_iff_le_mul ha).1
      ((ceilDiv_le_iff_le_mul hb).1 le_rfl)
end MathlibNt.SieveTheory
end
end
end

section
section
section
namespace MathlibNt.SieveTheory
open Filter Topology MeasureTheory intervalIntegral Set
open scoped Interval BigOperators
open SuzukiFiniteContinuousLayers
noncomputable section
theorem integral_upperAdjoint_shift_div_eq_sub
    {p : ℝ → ℝ}
    (hp : ∀ t ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt p (-p (t + 1) / t) t)
    (hint : IntervalIntegrable (fun t => p (t + 1) / t) volume 1 2) :
    (∫ t in (1 : ℝ)..2, p (t + 1) / t) = p 1 - p 2 := by
  have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt (-p) (p (t + 1) / t) t := by
    intro t ht
    simpa only [neg_div, neg_neg] using (hp t ht).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · change -p 2 - -p 1 = p 1 - p 2
    ring
  · exact hint
end
end MathlibNt.SieveTheory
end
end
end

section
section
section
namespace MathlibNt.SieveTheory
open Filter Topology MeasureTheory Set
noncomputable section
theorem h2Sieve_integrableOn_mul_exp_neg {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => x * Real.exp (-(s * x))) (Ioi 0) := by
  have hgamma : IntegrableOn (fun u : ℝ => Real.exp (-u) * u) (Ioi 0) := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using
      (Real.GammaIntegral_convergent (s := (2 : ℝ)) (by norm_num))
  have hscaled : IntegrableOn (fun x : ℝ => Real.exp (-(s * x)) * (s * x)) (Ioi 0) := by
    exact (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ => Real.exp (-u) * u) 0 hs).mpr (by simpa using hgamma)
  have h := hscaled.const_mul s⁻¹
  refine h.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  field_simp [hs.ne']
end
end MathlibNt.SieveTheory
end
end
end

section
section
section
noncomputable section
open Set Filter
open scoped Topology
namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem h2Sieve_continuousOn_hat_piecewise {b c : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici b)) (he : c / b ^ 2 = g b) :
    ContinuousOn (fun s : ℝ => if s ≤ b then c / s ^ 2 else g s) (Ioi 0) := by
  apply ContinuousOn.if
  · intro x hx
    have hxb : x = b := by
      have : x ∈ frontier (Iic b) := hx.2
      simpa only [frontier_Iic, mem_singleton_iff] using this
    simpa [hxb] using he
  · exact (continuousOn_const.div (continuousOn_id.pow 2)
      (fun x hx => pow_ne_zero 2 (ne_of_gt hx))).mono inter_subset_left
  · apply hg.mono
    intro x hx
    have : x ∈ closure (Ioi b) := by
      convert hx.2 using 2
      ext a
      simp
    simpa only [closure_Ioi, mem_Ici] using this
end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
end
end
end
end

section
section
section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
theorem h2Sieve_upper_ceilDiv_ceilDiv_eq
    {D a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (D ⌈/⌉ a) ⌈/⌉ b = D ⌈/⌉ (a * b) := by
  exact MathlibNt.SieveTheory.ceilDiv_ceilDiv_eq ha hb
end MathlibNt.SieveTheory
end
end
end

section
section
section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
theorem h2Sieve_upper_euler_factor_ne_zero
    (S : BoundingSieve) {p : ℕ} (hp : p ∈ S.prodPrimes.primeFactors) :
    1 - S.nu p ≠ 0 := by
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpdiv : p ∣ S.prodPrimes :=
    (Nat.mem_primeFactors_of_ne_zero S.prodPrimes_ne_zero).mp hp |>.2
  exact ne_of_gt (sub_pos.mpr (S.nu_lt_one_of_prime p hpprime hpdiv))
end MathlibNt.SieveTheory
end
end
end

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144Equation1410
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144Equation1410
section
namespace MathlibNt.SieveTheory.LinearSieve
open Real BoundingSieve
open scoped Classical
def LowerRosserAdmissibleSet (D : ℕ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, Even ((s.filter (fun q => p ≤ q)).card) →
    (s.filter (fun q => p ≤ q)).prod id * p ^ 2 < D
noncomputable def lowerRosserSetWeight (D : ℕ) (s : Finset ℕ) : ℝ :=
  if s.prod id < D ∧ LowerRosserAdmissibleSet D s then
    if Even s.card then 1 else -1
  else 0
private theorem lowerRosserAdmissibleSet_insert_min_of_even
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p) (hs : LowerRosserAdmissibleSet D s)
    (heven : Even s.card) :
    LowerRosserAdmissibleSet D (insert q s) := by
  intro p hp hcard
  obtain hp_eq | hp_s := Finset.mem_insert.mp hp
  · subst p
    have hfilter : (insert q s).filter (fun r ↦ q ≤ r) = insert q s :=
      Finset.filter_eq_self.mpr fun r hr ↦ by
        obtain rfl | hr_s := Finset.mem_insert.mp hr
        · exact le_rfl
        · exact hqmin r hr_s
    rw [hfilter, Finset.card_insert_of_notMem hqs, Nat.even_add_one] at hcard
    exact (hcard heven).elim
  · have hpq : ¬p ≤ q := by
      rw [not_le]
      exact lt_of_le_of_ne (hqmin p hp_s) (Ne.symm fun h ↦ hqs (h ▸ hp_s))
    have hfilter : (insert q s).filter (fun r ↦ p ≤ r) =
        s.filter (fun r ↦ p ≤ r) := by
      simp [Finset.filter_insert, hpq]
    rw [hfilter] at hcard ⊢
    exact hs p hp_s hcard
private theorem lowerRosserAdmissibleSet_of_insert_min
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : LowerRosserAdmissibleSet D (insert q s)) :
    LowerRosserAdmissibleSet D s := by
  intro p hp hcard
  have hpq : ¬p ≤ q := by
    rw [not_le]
    exact lt_of_le_of_ne (hqmin p hp) (Ne.symm fun h ↦ hqs (h ▸ hp))
  have hfilter : (insert q s).filter (fun r ↦ p ≤ r) =
      s.filter (fun r ↦ p ≤ r) := by
    simp [Finset.filter_insert, hpq]
  rw [← hfilter] at hcard ⊢
  exact hs p (Finset.mem_insert_of_mem hp) hcard
private theorem prod_insert_min_lt_of_lowerRosserAdmissibleSet_even
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqD : q < D) (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : LowerRosserAdmissibleSet D s) (heven : Even s.card) :
    (insert q s).prod id < D := by
  by_cases hs0 : s = ∅
  · subst s
    simpa using hqD
  · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs0
    let p := s.min' hsne
    have hp : p ∈ s := Finset.min'_mem s hsne
    have hpmin : ∀ r ∈ s, p ≤ r := fun r hr ↦ Finset.min'_le s r hr
    have hfilter : s.filter (fun r ↦ p ≤ r) = s :=
      Finset.filter_eq_self.mpr hpmin
    have htest := hs p hp (by simpa [hfilter] using heven)
    rw [hfilter] at htest
    have hqp2 : q ≤ p ^ 2 := by
      calc
        q ≤ p := hqmin p hp
        _ ≤ p * p := Nat.le_mul_of_pos_right p
          (lt_of_lt_of_le hqprime.pos (hqmin p hp))
        _ = p ^ 2 := by ring
    rw [Finset.prod_insert hqs]
    exact lt_of_le_of_lt (by
      simpa [mul_comm] using Nat.mul_le_mul_right (s.prod id) hqp2) htest
theorem lowerRosser_insert_min_active_iff_cube_lt
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqmin : ∀ p ∈ s, q ≤ p) (hodd : ¬Even s.card)
    (hs : s.prod id < D ∧ LowerRosserAdmissibleSet D s) :
    (insert q s).prod id < D ∧
        LowerRosserAdmissibleSet D (insert q s) ↔
      s.prod id * q ^ 3 < D := by
  have hfilterq :
      (insert q s).filter (fun r ↦ q ≤ r) = insert q s :=
    Finset.filter_eq_self.mpr fun r hr ↦ by
      obtain rfl | hr_s := Finset.mem_insert.mp hr
      · exact le_rfl
      · exact hqmin r hr_s
  have hinsEven : Even (insert q s).card := by
    rw [Finset.card_insert_of_notMem hqs, Nat.even_add_one]
    exact hodd
  constructor
  · intro hins
    have htest := hins.2 q (Finset.mem_insert_self q s) (by
      simpa [hfilterq] using hinsEven)
    rw [hfilterq, Finset.prod_insert hqs] at htest
    simpa only [id_eq, pow_succ, mul_assoc, mul_comm, mul_left_comm] using htest
  · intro hcube
    constructor
    · rw [Finset.prod_insert hqs]
      have hqle : q ≤ q ^ 3 := by
        exact Nat.le_pow (by norm_num)
      exact lt_of_le_of_lt
        (by simpa [mul_comm] using Nat.mul_le_mul_left (s.prod id) hqle)
        (by simpa [mul_comm] using hcube)
    · intro p hp hcard
      obtain rfl | hp_s := Finset.mem_insert.mp hp
      · rw [hfilterq, Finset.prod_insert hqs]
        simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hcube
      · have hpq : ¬p ≤ q := by
          rw [not_le]
          exact lt_of_le_of_ne (hqmin p hp_s)
            (Ne.symm fun h ↦ hqs (h ▸ hp_s))
        have hfilter :
            (insert q s).filter (fun r ↦ p ≤ r) =
              s.filter (fun r ↦ p ≤ r) := by
          simp [Finset.filter_insert, hpq]
        rw [hfilter] at hcard ⊢
        exact hs.2 p hp_s hcard
def LowerRosserBoundarySet (D q : ℕ) (s : Finset ℕ) : Prop :=
  ¬Even s.card ∧
    s.prod id < D ∧ LowerRosserAdmissibleSet D s ∧
    ¬((insert q s).prod id < D ∧
      LowerRosserAdmissibleSet D (insert q s))
theorem lowerRosserBoundarySet_iff_cube_le
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqmin : ∀ p ∈ s, q ≤ p) :
    LowerRosserBoundarySet D q s ↔
      ¬Even s.card ∧
        s.prod id < D ∧ LowerRosserAdmissibleSet D s ∧
        D ≤ s.prod id * q ^ 3 := by
  constructor
  · rintro ⟨hodd, hsD, hsAdmissible, hins⟩
    refine ⟨hodd, hsD, hsAdmissible, ?_⟩
    rw [← not_lt]
    exact fun hcube ↦ hins
      ((lowerRosser_insert_min_active_iff_cube_lt hqs hqprime hqmin hodd
        ⟨hsD, hsAdmissible⟩).mpr hcube)
  · rintro ⟨hodd, hsD, hsAdmissible, hcube⟩
    refine ⟨hodd, hsD, hsAdmissible, ?_⟩
    intro hins
    have hlt :=
      (lowerRosser_insert_min_active_iff_cube_lt hqs hqprime hqmin hodd
        ⟨hsD, hsAdmissible⟩).mp hins
    omega
theorem lowerRosserSetWeight_insert_min_pair
    (nu : ℕ → ℝ) {D q : ℕ} {s : Finset ℕ}
    (hqs : q ∉ s) (hqprime : q.Prime) (hqmin : ∀ p ∈ s, q ≤ p)
    (hodd : ¬Even s.card)
    (hs : s.prod id < D ∧ LowerRosserAdmissibleSet D s) :
    lowerRosserSetWeight D s +
        nu q * lowerRosserSetWeight D (insert q s) =
      (1 - nu q) * lowerRosserSetWeight D s -
        if LowerRosserBoundarySet D q s then nu q else 0 := by
  have hactive := lowerRosser_insert_min_active_iff_cube_lt
    hqs hqprime hqmin hodd hs
  have hinseven : Even (insert q s).card := by
    rw [Finset.card_insert_of_notMem hqs, Nat.even_add_one]
    exact hodd
  by_cases hcube : s.prod id * q ^ 3 < D
  · have hins := hactive.mpr hcube
    have hboundary : ¬LowerRosserBoundarySet D q s := by
      intro hb
      exact hb.2.2.2 hins
    have hsprod : ∏ x ∈ s, x < D := by simpa using hs.1
    have hinsprod : ∏ x ∈ insert q s, x < D := by simpa using hins.1
    simp [lowerRosserSetWeight, hsprod, hs.2, hinsprod, hodd, hinseven,
      hins.2, hboundary]
    ring
  · have hins : ¬((insert q s).prod id < D ∧
        LowerRosserAdmissibleSet D (insert q s)) := by
      exact fun ha ↦ hcube (hactive.mp ha)
    have hboundary : LowerRosserBoundarySet D q s :=
      ⟨hodd, hs.1, hs.2, hins⟩
    have hsprod : ∏ x ∈ s, x < D := by simpa using hs.1
    have hins' : ¬((∏ x ∈ insert q s, x) < D ∧
        LowerRosserAdmissibleSet D (insert q s)) := by simpa using hins
    simp [lowerRosserSetWeight, hsprod, hs.2, hodd, hins', hboundary]
noncomputable def lowerRosserSetDensitySum
    (nu : ℕ → ℝ) (D : ℕ) (P : Finset ℕ) : ℝ :=
  ∑ s ∈ P.powerset, lowerRosserSetWeight D s * ∏ p ∈ s, nu p
theorem lowerRosserSetWeight_insert_min_pair_all
    (nu : ℕ → ℝ) {D q : ℕ} {s : Finset ℕ}
    (hqs : q ∉ s) (hqprime : q.Prime) (hqD : q < D)
    (hqmin : ∀ p ∈ s, q ≤ p) :
    lowerRosserSetWeight D s +
        nu q * lowerRosserSetWeight D (insert q s) =
      (1 - nu q) * lowerRosserSetWeight D s -
        if LowerRosserBoundarySet D q s then nu q else 0 := by
  by_cases hactive : s.prod id < D ∧ LowerRosserAdmissibleSet D s
  · by_cases heven : Even s.card
    · have hins : (insert q s).prod id < D ∧
          LowerRosserAdmissibleSet D (insert q s) :=
        ⟨prod_insert_min_lt_of_lowerRosserAdmissibleSet_even
            hqs hqprime hqD hqmin hactive.2 heven,
          lowerRosserAdmissibleSet_insert_min_of_even
            hqs hqmin hactive.2 heven⟩
      have hodd : ¬Even (insert q s).card := by
        rw [Finset.card_insert_of_notMem hqs, Nat.even_add_one]
        exact not_not_intro heven
      have hboundary : ¬LowerRosserBoundarySet D q s :=
        fun hb ↦ hb.1 heven
      have hsprod : ∏ x ∈ s, x < D := by simpa using hactive.1
      have hinsprod : ∏ x ∈ insert q s, x < D := by simpa using hins.1
      simp [lowerRosserSetWeight, hsprod, hinsprod, hactive.2, hins.2,
        heven, hodd, hboundary]
      ring
    · exact lowerRosserSetWeight_insert_min_pair
        nu hqs hqprime hqmin heven hactive
  · have hins : ¬((insert q s).prod id < D ∧
          LowerRosserAdmissibleSet D (insert q s)) := by
      intro ha
      apply hactive
      refine ⟨?_, lowerRosserAdmissibleSet_of_insert_min hqs hqmin ha.2⟩
      exact lt_of_le_of_lt (by
        rw [Finset.prod_insert hqs]
        exact Nat.le_mul_of_pos_left (s.prod id) hqprime.pos) ha.1
    have hboundary : ¬LowerRosserBoundarySet D q s :=
      fun hb ↦ hactive ⟨hb.2.1, hb.2.2.1⟩
    have hactive' : ¬((∏ x ∈ s, x) < D ∧
        LowerRosserAdmissibleSet D s) := by simpa using hactive
    have hins' : ¬((∏ x ∈ insert q s, x) < D ∧
        LowerRosserAdmissibleSet D (insert q s)) := by simpa using hins
    simp [lowerRosserSetWeight, hactive', hins', hboundary]
theorem lowerRosserSetDensitySum_insert_min
    (nu : ℕ → ℝ) {D q : ℕ} {P : Finset ℕ}
    (hqP : q ∉ P) (hqprime : q.Prime) (hqD : q < D)
    (hqmin : ∀ p ∈ P, q ≤ p) :
    lowerRosserSetDensitySum nu D (insert q P) =
      (1 - nu q) * lowerRosserSetDensitySum nu D P -
        nu q * ∑ s ∈ P.powerset.filter (LowerRosserBoundarySet D q),
          ∏ p ∈ s, nu p := by
  unfold lowerRosserSetDensitySum
  rw [Finset.sum_powerset_insert hqP, ← Finset.sum_add_distrib]
  calc
    _ = ∑ s ∈ P.powerset,
        (((1 - nu q) * lowerRosserSetWeight D s -
          if LowerRosserBoundarySet D q s then nu q else 0) *
          ∏ p ∈ s, nu p) := by
      apply Finset.sum_congr rfl
      intro s hs
      have hsub : s ⊆ P := Finset.mem_powerset.mp hs
      have hqs : q ∉ s := fun h ↦ hqP (hsub h)
      rw [Finset.prod_insert hqs]
      calc
        _ = (lowerRosserSetWeight D s +
              nu q * lowerRosserSetWeight D (insert q s)) *
              ∏ p ∈ s, nu p := by ring
        _ = _ := by
          rw [lowerRosserSetWeight_insert_min_pair_all nu hqs hqprime hqD
            (fun p hp ↦ hqmin p (hsub hp))]
    _ = (1 - nu q) *
          ∑ s ∈ P.powerset,
            lowerRosserSetWeight D s * ∏ p ∈ s, nu p -
        nu q * ∑ s ∈ P.powerset.filter (LowerRosserBoundarySet D q),
          ∏ p ∈ s, nu p := by
      rw [Finset.mul_sum]
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib]
      congr 1
      · apply Finset.sum_congr rfl
        intro s hs
        ring
      · rw [Finset.sum_filter, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s hs
        split <;> simp_all
noncomputable def lowerRosserSetRelativeDensity
    (nu : ℕ → ℝ) (D : ℕ) (P : Finset ℕ) : ℝ :=
  lowerRosserSetDensitySum nu D P / ∏ p ∈ P, (1 - nu p)
theorem lowerRosserSetRelativeDensity_empty
    (nu : ℕ → ℝ) {D : ℕ} (hD : 1 < D) :
    lowerRosserSetRelativeDensity nu D ∅ = 1 := by
  simp [lowerRosserSetRelativeDensity, lowerRosserSetDensitySum,
    lowerRosserSetWeight, LowerRosserAdmissibleSet, hD]
theorem lowerRosserSetDensitySum_insert_min_cube
    (nu : ℕ → ℝ) {D q : ℕ} {P : Finset ℕ}
    (hqP : q ∉ P) (hqprime : q.Prime) (hqD : q < D)
    (hqmin : ∀ p ∈ P, q ≤ p) :
    lowerRosserSetDensitySum nu D (insert q P) =
      (1 - nu q) * lowerRosserSetDensitySum nu D P -
        nu q * ∑ s ∈ P.powerset.filter (fun s ↦
          ¬Even s.card ∧ s.prod id < D ∧
            LowerRosserAdmissibleSet D s ∧ D ≤ s.prod id * q ^ 3),
          ∏ p ∈ s, nu p := by
  rw [lowerRosserSetDensitySum_insert_min nu hqP hqprime hqD hqmin]
  have hfilter :
      P.powerset.filter (LowerRosserBoundarySet D q) =
        P.powerset.filter (fun s ↦
          ¬Even s.card ∧ s.prod id < D ∧
            LowerRosserAdmissibleSet D s ∧ D ≤ s.prod id * q ^ 3) := by
    apply Finset.filter_congr
    intro s hs
    have hsub : s ⊆ P := Finset.mem_powerset.mp hs
    exact lowerRosserBoundarySet_iff_cube_le
      (fun h ↦ hqP (hsub h)) hqprime (fun p hp ↦ hqmin p (hsub hp))
  rw [hfilter]
noncomputable def lowerRosserBoundaryMass
    (nu : ℕ → ℝ) (D q : ℕ) (P : Finset ℕ) : ℝ :=
  ∑ s ∈ P.powerset.filter (fun s ↦
      ¬Even s.card ∧ s.prod id < D ∧
        LowerRosserAdmissibleSet D s ∧ D ≤ s.prod id * q ^ 3),
    ∏ p ∈ s, nu p
noncomputable def lowerRosserBoundaryAccum
    (nu : ℕ → ℝ) (D : ℕ) (P : Finset ℕ) : List ℕ → ℝ
  | [] => 0
  | q :: qs =>
      (1 - nu q) * lowerRosserBoundaryAccum nu D P qs +
        nu q * lowerRosserBoundaryMass nu D q (qs.foldr insert P)
theorem lowerRosserSetDensitySum_foldr_insert
    (nu : ℕ → ℝ) (D : ℕ) (P : Finset ℕ) (qs : List ℕ)
    (hprime : ∀ q ∈ qs, q.Prime)
    (hD : ∀ q ∈ qs, q < D)
    (hordered : qs.Pairwise (· < ·))
    (hdisjoint : ∀ q ∈ qs, q ∉ P)
    (hbase : ∀ q ∈ qs, ∀ p ∈ P, q ≤ p) :
    lowerRosserSetDensitySum nu D (qs.foldr insert P) =
      (qs.map (fun q ↦ 1 - nu q)).prod * lowerRosserSetDensitySum nu D P -
        lowerRosserBoundaryAccum nu D P qs := by
  induction qs with
  | nil => simp [lowerRosserBoundaryAccum]
  | cons q qs ih =>
      have hord := List.pairwise_cons.mp hordered
      have hqnot : q ∉ qs.foldr insert P := by
        rw [h2Sieve_mem_foldr_insert_iff]
        rintro (hqP | hq)
        · exact hdisjoint q (by simp) hqP
        · exact (Nat.lt_irrefl q) (hord.1 q hq)
      have hqmin : ∀ p ∈ qs.foldr insert P, q ≤ p := by
        intro p hp
        rw [h2Sieve_mem_foldr_insert_iff] at hp
        rcases hp with hp | hp
        · exact hbase q (by simp) p hp
        · exact (hord.1 p hp).le
      have ih' := ih
        (fun r hr ↦ hprime r (by simp [hr]))
        (fun r hr ↦ hD r (by simp [hr]))
        hord.2
        (fun r hr ↦ hdisjoint r (by simp [hr]))
        (fun r hr p hp ↦ hbase r (by simp [hr]) p hp)
      rw [List.foldr_cons,
        lowerRosserSetDensitySum_insert_min_cube nu hqnot
          (hprime q (by simp)) (hD q (by simp)) hqmin,
        ih']
      simp only [List.map_cons, List.prod_cons, lowerRosserBoundaryAccum,
        lowerRosserBoundaryMass]
      ring
end MathlibNt.SieveTheory.LinearSieve
end
section
namespace MathlibNt.SieveTheory.LinearSieve
open Real BoundingSieve
open scoped Classical
def UpperRosserAdmissibleSet (D : ℕ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, ¬Even ((s.filter (fun q => p ≤ q)).card) →
    (s.filter (fun q => p ≤ q)).prod id * p ^ 2 < D
def UpperRosserAdmissible (D d : ℕ) : Prop :=
  UpperRosserAdmissibleSet D d.primeFactors
noncomputable def upperRosserSetWeight (D : ℕ) (s : Finset ℕ) : ℝ :=
  if s.prod id < D ∧ UpperRosserAdmissibleSet D s then
    if Even s.card then 1 else -1
  else 0
def UpperRosserBoundarySet (D q : ℕ) (s : Finset ℕ) : Prop :=
  Even s.card ∧
    s.prod id < D ∧ UpperRosserAdmissibleSet D s ∧
    ¬((insert q s).prod id < D ∧
      UpperRosserAdmissibleSet D (insert q s))
theorem upperRosserAdmissibleSet_iff_sorted_prefix_cube_lt
    {D : ℕ} {s : Finset ℕ} :
    UpperRosserAdmissibleSet D s ↔
      ∀ i (hi : i < (s.sort (· ≥ ·)).length), Even i →
        ((s.sort (· ≥ ·)).take i).prod *
          (s.sort (· ≥ ·))[i] ^ 3 < D := by
  constructor
  · intro hs i hi heven
    let p := (s.sort (· ≥ ·))[i]
    have hp : p ∈ s :=
      (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi)
    have hcard : (s.filter (fun q => p ≤ q)).card = i + 1 :=
      sorted_prefix_card_eq_filter_ge s i hi
    have hodd : ¬Even (s.filter (fun q => p ≤ q)).card := by
      rw [hcard]
      intro h
      exact (Nat.even_add_one.mp h) heven
    have htest := hs p hp hodd
    rw [sorted_prefix_prod_eq_filter_ge s i hi] at htest
    simpa [p, pow_succ, mul_assoc, mul_comm, mul_left_comm] using htest
  · intro hs p hp hodd
    have hpl : p ∈ s.sort (· ≥ ·) := (Finset.mem_sort (· ≥ ·)).mpr hp
    obtain ⟨i, hi, hip⟩ := List.mem_iff_getElem.mp hpl
    have hcard : (s.filter (fun q => p ≤ q)).card = i + 1 := by
      rw [← hip]
      exact sorted_prefix_card_eq_filter_ge s i hi
    have heven : Even i := by
      by_contra hiOdd
      apply hodd
      rw [hcard, Nat.even_add_one]
      exact hiOdd
    have htest := hs i hi heven
    subst p
    rw [sorted_prefix_prod_eq_filter_ge s i hi]
    simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using htest
theorem lowerRosserAdmissibleSet_iff_sorted_prefix_cube_lt
    {D : ℕ} {s : Finset ℕ} :
    LowerRosserAdmissibleSet D s ↔
      ∀ i (hi : i < (s.sort (· ≥ ·)).length), ¬Even i →
        ((s.sort (· ≥ ·)).take i).prod *
          (s.sort (· ≥ ·))[i] ^ 3 < D := by
  constructor
  · intro hs i hi hodd
    let p := (s.sort (· ≥ ·))[i]
    have hp : p ∈ s :=
      (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi)
    have hcard : (s.filter (fun q => p ≤ q)).card = i + 1 :=
      sorted_prefix_card_eq_filter_ge s i hi
    have heven : Even (s.filter (fun q => p ≤ q)).card := by
      rw [hcard, Nat.even_add_one]
      exact hodd
    have htest := hs p hp heven
    rw [sorted_prefix_prod_eq_filter_ge s i hi] at htest
    simpa [p, pow_succ, mul_assoc, mul_comm, mul_left_comm] using htest
  · intro hs p hp heven
    have hpl : p ∈ s.sort (· ≥ ·) := (Finset.mem_sort (· ≥ ·)).mpr hp
    obtain ⟨i, hi, hip⟩ := List.mem_iff_getElem.mp hpl
    have hcard : (s.filter (fun q => p ≤ q)).card = i + 1 := by
      rw [← hip]
      exact sorted_prefix_card_eq_filter_ge s i hi
    have hodd : ¬Even i := by
      rw [hcard, Nat.even_add_one] at heven
      exact heven
    have htest := hs i hi hodd
    subst p
    rw [sorted_prefix_prod_eq_filter_ge s i hi]
    simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using htest
def LowerRosserBoundaryChain (D q : ℕ) (l : List ℕ) : Prop :=
  l.SortedGT ∧ ¬Even l.length ∧ l.prod < D ∧
    (∀ i : Fin l.length, ¬Even i.val →
      (l.take i.val).prod * (l.get i) ^ 3 < D) ∧
    D ≤ l.prod * q ^ 3
theorem lowerRosserBoundarySet_iff_sorted_chain
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqmin : ∀ p ∈ s, q ≤ p) :
    LowerRosserBoundarySet D q s ↔
      LowerRosserBoundaryChain D q (s.sort (· ≥ ·)) := by
  rw [lowerRosserBoundarySet_iff_cube_le hqs hqprime hqmin]
  have hprod : (s.sort (· ≥ ·)).prod = s.prod id := by
    simpa using
      (List.prod_toFinset id (Finset.sort_nodup s (· ≥ ·))).symm
  constructor
  · rintro ⟨hodd, hprodD, hadm, hcube⟩
    refine ⟨Finset.sortedGT_sort s, ?_, ?_, ?_, ?_⟩
    · simpa using hodd
    · simpa [hprod] using hprodD
    · intro i hi
      exact lowerRosserAdmissibleSet_iff_sorted_prefix_cube_lt.mp hadm
        i.val i.isLt hi
    · simpa [hprod] using hcube
  · rintro ⟨hsorted, hodd, hprodD, hadm, hcube⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using hodd
    · simpa [hprod] using hprodD
    · apply lowerRosserAdmissibleSet_iff_sorted_prefix_cube_lt.mpr
      intro i hi hiOdd
      exact hadm ⟨i, hi⟩ hiOdd
    · simpa [hprod] using hcube
def UpperRosserBoundaryChain (D q : ℕ) (l : List ℕ) : Prop :=
  l.SortedGT ∧ Even l.length ∧ l.prod < D ∧
    (∀ i : Fin l.length, Even i.val →
      (l.take i.val).prod * (l.get i) ^ 3 < D) ∧
    D ≤ l.prod * q ^ 3
theorem lowerRosserBoundaryChain_singleton_iff {D q p : ℕ} :
    LowerRosserBoundaryChain D q [p] ↔
      p < D ∧ D ≤ p * q ^ 3 := by
  constructor
  · rintro ⟨_, _, hprod, _, hterminal⟩
    simpa using And.intro hprod hterminal
  · rintro ⟨hpD, hterminal⟩
    refine ⟨?_, by simp, by simpa using hpD, ?_, by simpa using hterminal⟩
    · intro i j hij
      fin_cases i; fin_cases j
      simp at hij
    · intro i hiOdd
      fin_cases i
      simp at hiOdd
theorem lowerRosserBoundaryChain_cons_cons_iff
    {D q p₀ p₁ : ℕ} {xs : List ℕ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) :
    LowerRosserBoundaryChain D q (p₀ :: p₁ :: xs) ↔
      p₁ < p₀ ∧ (∀ p ∈ xs, p < p₁) ∧ p₀ * p₁ ^ 3 < D ∧
        LowerRosserBoundaryChain (D ⌈/⌉ (p₀ * p₁)) q xs := by
  have hc : 0 < p₀ * p₁ := Nat.mul_pos hp₀ hp₁
  constructor
  · rintro ⟨hsorted, hodd, hprod, hprefix, hterminal⟩
    have hpw := List.sortedGT_iff_pairwise.mp hsorted
    simp only [List.pairwise_cons] at hpw
    refine ⟨hpw.1 p₁ (by simp), hpw.2.1, ?_, ?_⟩
    · have h := hprefix ⟨1, by simp⟩ (by norm_num)
      simpa using h
    · refine ⟨List.sortedGT_iff_pairwise.mpr hpw.2.2, ?_, ?_, ?_, ?_⟩
      · simpa [Nat.even_add] using hodd
      · apply (h2Sieve_lt_ceilDiv_iff_mul_lt_nat hc).2
        simpa [mul_assoc] using hprod
      · intro i hiOdd
        let j : Fin (p₀ :: p₁ :: xs).length :=
          ⟨i.val + 2, by simp⟩
        have hjOdd : ¬Even j.val := by
          simpa [j, Nat.even_add] using hiOdd
        have h := hprefix j hjOdd
        apply (h2Sieve_lt_ceilDiv_iff_mul_lt_nat hc).2
        simpa [j, mul_assoc] using h
      · apply (ceilDiv_le_iff_le_mul hc).2
        simpa [mul_assoc] using hterminal
  · rintro ⟨h10, hxs1, hhead, hsorted, hodd, hprod, hprefix, hterminal⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [List.sortedGT_iff_pairwise, List.pairwise_cons, List.pairwise_cons,
        ← List.sortedGT_iff_pairwise]
      constructor
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact h10
        · exact (hxs1 p hp).trans h10
      · exact ⟨hxs1, hsorted⟩
    · simpa [Nat.even_add] using hodd
    · have h := (h2Sieve_lt_ceilDiv_iff_mul_lt_nat hc).1 hprod
      simpa [mul_assoc] using h
    · intro i hiOdd
      rcases i with ⟨i, hi⟩
      cases i with
      | zero => simp at hiOdd
      | succ i =>
          cases i with
          | zero => simpa using hhead
          | succ i =>
              let j : Fin xs.length := ⟨i, by simp at hi; omega⟩
              have hjOdd : ¬Even j.val := by
                simpa [j, Nat.even_add] using hiOdd
              have h := (h2Sieve_lt_ceilDiv_iff_mul_lt_nat hc).1 (hprefix j hjOdd)
              simpa [j, mul_assoc] using h
    · have h := (ceilDiv_le_iff_le_mul hc).1 hterminal
      simpa [mul_assoc] using h
noncomputable def lowerRosserBoundaryChains
    (D q : ℕ) (P : Finset ℕ) : Finset (List ℕ) :=
  (P.powerset.filter (LowerRosserBoundarySet D q)).image
    (fun s => s.sort (· ≥ ·))
theorem mem_lowerRosserBoundaryChains_iff
    {D q : ℕ} {P : Finset ℕ} (hqs : q ∉ P) (hqprime : q.Prime)
    (hqmin : ∀ p ∈ P, q ≤ p) {l : List ℕ} :
    l ∈ lowerRosserBoundaryChains D q P ↔
      l.Nodup ∧ l.SortedGT ∧ l.toFinset ⊆ P ∧
        LowerRosserBoundaryChain D q l := by
  constructor
  · intro hl
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hl
    have hup := Finset.mem_filter.mp hu
    refine ⟨Finset.sort_nodup u (· ≥ ·), Finset.sortedGT_sort u, ?_, ?_⟩
    · simpa using Finset.mem_powerset.mp hup.1
    · exact (lowerRosserBoundarySet_iff_sorted_chain
        (fun hqu => hqs (Finset.mem_powerset.mp hup.1 hqu)) hqprime
        (fun p hp => hqmin p (Finset.mem_powerset.mp hup.1 hp))).mp hup.2
  · rintro ⟨hnodup, hsorted, hsub, hchain⟩
    let u := l.toFinset
    have hsort : u.sort (· ≥ ·) = l :=
      (List.toFinset_sort (r := (· ≥ ·)) hnodup).mpr
        hsorted.sortedGE.pairwise
    apply Finset.mem_image.mpr
    refine ⟨u, ?_, hsort⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨hsub, ?_⟩
    apply (lowerRosserBoundarySet_iff_sorted_chain
      (fun hqu => hqs (hsub hqu)) hqprime
      (fun p hp => hqmin p (hsub hp))).mpr
    rw [hsort]
    exact hchain
theorem sum_lowerRosserBoundary_eq_sum_chains
    (D q : ℕ) (P : Finset ℕ) (w : ℕ → ℝ) :
    ∑ u ∈ P.powerset.filter (LowerRosserBoundarySet D q),
        ∏ p ∈ u, w p =
      ∑ l ∈ lowerRosserBoundaryChains D q P, (l.map w).prod := by
  rw [lowerRosserBoundaryChains, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro u hu
    simpa using List.prod_toFinset w (Finset.sort_nodup u (· ≥ ·))
  · intro u hu v hv huv
    have := congrArg List.toFinset huv
    simpa using this
theorem lowerRosserBoundaryChains_exists_unique_depth
    {D q : ℕ} {P : Finset ℕ} {l : List ℕ}
    (hl : l ∈ lowerRosserBoundaryChains D q P) :
    ∃! k : ℕ, l.length = 2 * k + 1 := by
  have hodd : ¬Even l.length := by
    unfold lowerRosserBoundaryChains at hl
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hl
    simpa using (Finset.mem_filter.mp hs).2.1
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hodd
  refine ⟨k, hk, ?_⟩
  intro j hj
  omega
noncomputable def lowerRosserBoundaryChainsFixedPairDepth0Density
    (nu : ℕ → ℝ) (D q : ℕ) (P : Finset ℕ) (k : ℕ) : ℝ :=
  ∑ l ∈ (lowerRosserBoundaryChains D q P).filter
      (fun l => l.length = 2 * k + 1),
    (l.map nu).prod
theorem lowerRosserBoundaryChainsFixedPairDepth0Density_zero
    (nu : ℕ → ℝ) {D q : ℕ} {P : Finset ℕ}
    (hqs : q ∉ P) (hqprime : q.Prime) (hqmin : ∀ p ∈ P, q ≤ p) :
    lowerRosserBoundaryChainsFixedPairDepth0Density nu D q P 0 =
      ∑ p ∈ P.filter (fun p => p < D ∧ D ≤ p * q ^ 3), nu p := by
  classical
  have hcarrier :
      (lowerRosserBoundaryChains D q P).filter
          (fun l => l.length = 2 * 0 + 1) =
        (P.filter (fun p => p < D ∧ D ≤ p * q ^ 3)).image
          (fun p => [p]) := by
    ext l
    constructor
    · intro hl
      have hparts := Finset.mem_filter.mp hl
      have hlen : l.length = 1 := by simpa using hparts.2
      have hshape : ∃ p, l = [p] := by
        cases l with
        | nil => simp at hlen
        | cons p tail =>
            cases tail with
            | nil => exact ⟨p, rfl⟩
            | cons p' tail' => simp at hlen
      obtain ⟨p, rfl⟩ := hshape
      have hmem := (mem_lowerRosserBoundaryChains_iff hqs hqprime hqmin).1 hparts.1
      apply Finset.mem_image.mpr
      refine ⟨p, ?_, rfl⟩
      apply Finset.mem_filter.mpr
      refine ⟨hmem.2.2.1 (by simp), ?_⟩
      exact lowerRosserBoundaryChain_singleton_iff.mp hmem.2.2.2
    · intro hl
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hl
      have hp' := Finset.mem_filter.mp hp
      apply Finset.mem_filter.mpr
      refine ⟨(mem_lowerRosserBoundaryChains_iff hqs hqprime hqmin).2 ?_, by simp⟩
      have hchain := lowerRosserBoundaryChain_singleton_iff.mpr hp'.2
      refine ⟨by simp, hchain.1, ?_, hchain⟩
      simpa using hp'.1
  rw [lowerRosserBoundaryChainsFixedPairDepth0Density, hcarrier,
    Finset.sum_image]
  · simp
  · intro p hp r hr hpr
    simpa using hpr
theorem mem_lowerRosserBoundaryChains_fixedPairDepth0_succ_iff
    {D q : ℕ} {P : Finset ℕ} (hqs : q ∉ P)
    (hqprime : q.Prime) (hprime : ∀ p ∈ P, p.Prime)
    (hqmin : ∀ p ∈ P, q ≤ p) {l : List ℕ} (k : ℕ) :
    l ∈ (lowerRosserBoundaryChains D q P).filter
          (fun l => l.length = 2 * (k + 1) + 1) ↔
      ∃ p₀ ∈ P, ∃ p₁ ∈ P, p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D ∧
        ∃ xs, l = p₀ :: p₁ :: xs ∧
          xs ∈ (lowerRosserBoundaryChains (D ⌈/⌉ (p₀ * p₁)) q
            (P.filter (fun p => p < p₁))).filter
              (fun xs => xs.length = 2 * k + 1) := by
  constructor
  · intro hl
    have hmem := (mem_lowerRosserBoundaryChains_iff hqs hqprime hqmin).1
      (Finset.mem_filter.mp hl).1
    have hlen := (Finset.mem_filter.mp hl).2
    cases l with
    | nil => simp at hlen
    | cons p₀ tail =>
        cases tail with
        | nil =>
            simp only [List.length_cons, List.length_nil] at hlen
            omega
        | cons p₁ xs =>
            have hp₀P : p₀ ∈ P := hmem.2.2.1 (by simp)
            have hp₁P : p₁ ∈ P := hmem.2.2.1 (by simp)
            have hrec := (lowerRosserBoundaryChain_cons_cons_iff
              (hprime p₀ hp₀P).pos (hprime p₁ hp₁P).pos).1 hmem.2.2.2
            refine ⟨p₀, hp₀P, p₁, hp₁P, hrec.1, hrec.2.2.1, xs, rfl, ?_⟩
            apply Finset.mem_filter.mpr
            refine ⟨(mem_lowerRosserBoundaryChains_iff ?_ hqprime ?_).2 ?_, ?_⟩
            · intro hq
              exact hqs (Finset.mem_filter.mp hq).1
            · intro p hp
              exact hqmin p (Finset.mem_filter.mp hp).1
            · refine ⟨hmem.1.of_cons.of_cons, hrec.2.2.2.1, ?_, hrec.2.2.2⟩
              intro p hp
              exact Finset.mem_filter.mpr
                ⟨hmem.2.2.1 (by simp [hp]), hrec.2.1 p (by simpa using hp)⟩
            · simp only [List.length_cons] at hlen
              omega
  · rintro ⟨p₀, hp₀P, p₁, hp₁P, h10, hhead, xs, rfl, hxs⟩
    have hxsMem := (mem_lowerRosserBoundaryChains_iff
      (by
        intro hq
        exact hqs (Finset.mem_filter.mp hq).1)
      hqprime
      (fun p hp => hqmin p (Finset.mem_filter.mp hp).1)).1
        (Finset.mem_filter.mp hxs).1
    have hxslt : ∀ p ∈ xs, p < p₁ := by
      intro p hp
      exact (Finset.mem_filter.mp (hxsMem.2.2.1 (by simpa using hp))).2
    have hchain : LowerRosserBoundaryChain D q (p₀ :: p₁ :: xs) :=
      (lowerRosserBoundaryChain_cons_cons_iff
        (hprime p₀ hp₀P).pos (hprime p₁ hp₁P).pos).2
          ⟨h10, hxslt, hhead, hxsMem.2.2.2⟩
    apply Finset.mem_filter.mpr
    refine ⟨(mem_lowerRosserBoundaryChains_iff hqs hqprime hqmin).2 ?_, ?_⟩
    · refine ⟨?_, hchain.1, ?_, hchain⟩
      · simp only [List.nodup_cons]
        constructor
        · intro hp₀
          simp only [List.mem_cons] at hp₀
          rcases hp₀ with rfl | hp₀
          · exact (Nat.ne_of_gt h10) rfl
          · exact (Nat.ne_of_gt ((hxslt p₀ hp₀).trans h10)) rfl
        · constructor
          · exact fun hp₁ => (Nat.ne_of_gt (hxslt p₁ hp₁)) rfl
          · exact hxsMem.1
      · intro p hp
        simp only [List.mem_toFinset, List.mem_cons] at hp
        rcases hp with rfl | rfl | hp
        · exact hp₀P
        · exact hp₁P
        · exact (Finset.mem_filter.mp (hxsMem.2.2.1 (by simpa using hp))).1
    · have hlen := (Finset.mem_filter.mp hxs).2
      simp only [List.length_cons]
      omega
theorem lowerRosserBoundaryChainsFixedPairDepth0Density_succ
    (nu : ℕ → ℝ) {D q : ℕ} {P : Finset ℕ} (hqs : q ∉ P)
    (hqprime : q.Prime) (hprime : ∀ p ∈ P, p.Prime)
    (hqmin : ∀ p ∈ P, q ≤ p) (k : ℕ) :
    lowerRosserBoundaryChainsFixedPairDepth0Density nu D q P (k + 1) =
      ∑ p₀ ∈ P,
        ∑ p₁ ∈ P.filter (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
          nu p₀ * nu p₁ *
            lowerRosserBoundaryChainsFixedPairDepth0Density nu
              (D ⌈/⌉ (p₀ * p₁)) q (P.filter (fun p => p < p₁)) k := by
  classical
  let A := (lowerRosserBoundaryChains D q P).filter
    (fun l => l.length = 2 * (k + 1) + 1)
  let B : Finset (Σ _p₀ : ℕ, Σ _p₁ : ℕ, List ℕ) :=
    P.sigma fun p₀ =>
      (P.filter (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D)).sigma fun p₁ =>
        (lowerRosserBoundaryChains (D ⌈/⌉ (p₀ * p₁)) q
          (P.filter (fun p => p < p₁))).filter
            (fun xs => xs.length = 2 * k + 1)
  let encode : List ℕ → (Σ _p₀ : ℕ, Σ _p₁ : ℕ, List ℕ) := fun l =>
    match l with
    | p₀ :: p₁ :: xs => ⟨p₀, ⟨p₁, xs⟩⟩
    | _ => ⟨0, ⟨0, []⟩⟩
  let decode : (Σ _p₀ : ℕ, Σ _p₁ : ℕ, List ℕ) → List ℕ := fun b =>
    b.1 :: b.2.1 :: b.2.2
  have hsum :
      ∑ l ∈ A, (l.map nu).prod =
        ∑ b ∈ B, nu b.1 * nu b.2.1 * (b.2.2.map nu).prod := by
    apply Finset.sum_bij' (fun l _ => encode l) (fun b _ => decode b)
    · intro l hl
      have hdecomp := (mem_lowerRosserBoundaryChains_fixedPairDepth0_succ_iff
        hqs hqprime hprime hqmin k).1 (by simpa [A] using hl)
      rcases hdecomp with ⟨p₀, hp₀, p₁, hp₁, h10, hhead, xs, rfl, hxs⟩
      simpa [encode, B, h10, hhead, hp₀, hp₁] using hxs
    · rintro ⟨p₀, p₁, xs⟩ hb
      simp only [B, Finset.mem_sigma, Finset.mem_filter] at hb
      exact (mem_lowerRosserBoundaryChains_fixedPairDepth0_succ_iff
        hqs hqprime hprime hqmin k).2
          ⟨p₀, hb.1, p₁, hb.2.1.1, hb.2.1.2.1, hb.2.1.2.2,
            xs, rfl, Finset.mem_filter.mpr hb.2.2⟩
    · intro l hl
      have hdecomp := (mem_lowerRosserBoundaryChains_fixedPairDepth0_succ_iff
        hqs hqprime hprime hqmin k).1 (by simpa [A] using hl)
      rcases hdecomp with ⟨p₀, hp₀, p₁, hp₁, h10, hhead, xs, rfl, hxs⟩
      rfl
    · rintro ⟨p₀, p₁, xs⟩ hb
      rfl
    · intro l hl
      have hdecomp := (mem_lowerRosserBoundaryChains_fixedPairDepth0_succ_iff
        hqs hqprime hprime hqmin k).1 (by simpa [A] using hl)
      rcases hdecomp with ⟨p₀, hp₀, p₁, hp₁, h10, hhead, xs, rfl, hxs⟩
      simp [encode, mul_assoc]
  rw [lowerRosserBoundaryChainsFixedPairDepth0Density]
  change ∑ l ∈ A, (l.map nu).prod = _
  rw [hsum]
  simp only [B, Finset.sum_sigma]
  simp_rw [lowerRosserBoundaryChainsFixedPairDepth0Density, Finset.mul_sum]
theorem upperRosserBoundaryChain_cons_cons_iff
    {D q p₀ p₁ : ℕ} {xs : List ℕ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) :
    UpperRosserBoundaryChain D q (p₀ :: p₁ :: xs) ↔
      p₁ < p₀ ∧ (∀ p ∈ xs, p < p₁) ∧ p₀ ^ 3 < D ∧
        UpperRosserBoundaryChain (D ⌈/⌉ (p₀ * p₁)) q xs := by
  have hc : 0 < p₀ * p₁ := Nat.mul_pos hp₀ hp₁
  constructor
  · rintro ⟨hsorted, heven, hprod, hprefix, hterminal⟩
    have hpw := List.sortedGT_iff_pairwise.mp hsorted
    simp only [List.pairwise_cons] at hpw
    refine ⟨hpw.1 p₁ (by simp), hpw.2.1, ?_, ?_⟩
    · have h := hprefix ⟨0, by simp⟩ (by simp)
      simpa using h
    · refine ⟨List.sortedGT_iff_pairwise.mpr hpw.2.2, ?_, ?_, ?_, ?_⟩
      · simpa [Nat.even_add] using heven
      · apply (h2Sieve_lt_ceilDiv_iff_mul_lt_nat hc).2
        simpa [mul_assoc] using hprod
      · intro i hiEven
        let j : Fin (p₀ :: p₁ :: xs).length :=
          ⟨i.val + 2, by simp⟩
        have hjEven : Even j.val := hiEven.add (by norm_num)
        have h := hprefix j hjEven
        apply (h2Sieve_lt_ceilDiv_iff_mul_lt_nat hc).2
        simpa [j, mul_assoc] using h
      · apply (ceilDiv_le_iff_le_mul hc).2
        simpa [mul_assoc] using hterminal
  · rintro ⟨h10, hxs1, hhead, hsorted, heven, hprod, hprefix, hterminal⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [List.sortedGT_iff_pairwise, List.pairwise_cons, List.pairwise_cons,
        ← List.sortedGT_iff_pairwise]
      constructor
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact h10
        · exact (hxs1 p hp).trans h10
      · exact ⟨hxs1, hsorted⟩
    · simpa [Nat.even_add] using heven
    · have h := (h2Sieve_lt_ceilDiv_iff_mul_lt_nat hc).1 hprod
      simpa [mul_assoc] using h
    · intro i hiEven
      rcases i with ⟨i, hi⟩
      cases i with
      | zero => simpa using hhead
      | succ i =>
          cases i with
          | zero => simp at hiEven
          | succ i =>
              let j : Fin xs.length := ⟨i, by simp at hi; omega⟩
              have hjEven : Even j.val := by
                simpa [j, Nat.even_add] using hiEven
              have h := (h2Sieve_lt_ceilDiv_iff_mul_lt_nat hc).1 (hprefix j hjEven)
              simpa [j, mul_assoc] using h
    · have h := (ceilDiv_le_iff_le_mul hc).1 hterminal
      simpa [mul_assoc] using h
end MathlibNt.SieveTheory.LinearSieve
end
section
namespace MathlibNt.SieveTheory.LinearSieve
open Real BoundingSieve
open scoped Classical
noncomputable def upperRosserSetDensitySum
    (nu : ℕ → ℝ) (D : ℕ) (P : Finset ℕ) : ℝ :=
  ∑ s ∈ P.powerset, upperRosserSetWeight D s * ∏ p ∈ s, nu p
theorem upperRosserSetDensitySum_empty
    (nu : ℕ → ℝ) {D : ℕ} (hD : 1 < D) :
    upperRosserSetDensitySum nu D ∅ = 1 := by
  simp [upperRosserSetDensitySum, upperRosserSetWeight,
    UpperRosserAdmissibleSet, hD]
theorem upperRosserSetDensitySum_insert
    (nu : ℕ → ℝ) (D q : ℕ) (P : Finset ℕ) (hq : q ∉ P) :
    upperRosserSetDensitySum nu D (insert q P) =
      ∑ s ∈ P.powerset,
        (upperRosserSetWeight D s +
            nu q * upperRosserSetWeight D (insert q s)) *
          ∏ p ∈ s, nu p := by
  have hdis :
      Disjoint P.powerset (P.powerset.image (insert q)) := by
    rw [Finset.disjoint_left]
    intro s hs hsi
    have hqs : q ∉ s :=
      fun h ↦ hq (Finset.mem_powerset.mp hs h)
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hsi
    exact hqs (Finset.mem_insert_self q u)
  have hinj :
      Set.InjOn (insert q) (↑P.powerset : Set (Finset ℕ)) := by
    intro s hs u hu hsu
    have hqs : q ∉ s :=
      fun h ↦ hq (Finset.mem_powerset.mp hs h)
    have hqu : q ∉ u :=
      fun h ↦ hq (Finset.mem_powerset.mp hu h)
    have heq := congrArg (fun v : Finset ℕ ↦ v.erase q) hsu
    simpa [Finset.erase_insert, hqs, hqu] using heq
  unfold upperRosserSetDensitySum
  rw [Finset.powerset_insert, Finset.sum_union hdis,
    Finset.sum_image hinj, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  have hqs : q ∉ s :=
    fun h ↦ hq (Finset.mem_powerset.mp hs h)
  rw [Finset.prod_insert hqs]
  ring
private theorem upperRosserAdmissibleSet_insert_min_of_odd
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p) (hs : UpperRosserAdmissibleSet D s)
    (hodd : ¬Even s.card) :
    UpperRosserAdmissibleSet D (insert q s) := by
  intro p hp hcard
  obtain hp_eq | hp_s := Finset.mem_insert.mp hp
  · subst p
    have hfilter : (insert q s).filter (fun r ↦ q ≤ r) = insert q s :=
      Finset.filter_eq_self.mpr fun r hr ↦ by
        obtain rfl | hr_s := Finset.mem_insert.mp hr
        · exact le_rfl
        · exact hqmin r hr_s
    have hinsEven : Even (insert q s).card := by
      rw [Finset.card_insert_of_notMem hqs, Nat.even_add_one]
      exact hodd
    rw [hfilter] at hcard
    exact (hcard hinsEven).elim
  · have hpq : ¬p ≤ q := by
      rw [not_le]
      exact lt_of_le_of_ne (hqmin p hp_s) (Ne.symm fun h ↦ hqs (h ▸ hp_s))
    have hfilter : (insert q s).filter (fun r ↦ p ≤ r) =
        s.filter (fun r ↦ p ≤ r) := by
      simp [Finset.filter_insert, hpq]
    rw [hfilter] at hcard ⊢
    exact hs p hp_s hcard
private theorem upperRosserAdmissibleSet_of_insert_min
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : UpperRosserAdmissibleSet D (insert q s)) :
    UpperRosserAdmissibleSet D s := by
  intro p hp hcard
  have hpq : ¬p ≤ q := by
    rw [not_le]
    exact lt_of_le_of_ne (hqmin p hp) (Ne.symm fun h ↦ hqs (h ▸ hp))
  have hfilter : (insert q s).filter (fun r ↦ p ≤ r) =
      s.filter (fun r ↦ p ≤ r) := by
    simp [Finset.filter_insert, hpq]
  rw [← hfilter] at hcard ⊢
  exact hs p (Finset.mem_insert_of_mem hp) hcard
private theorem prod_insert_min_lt_of_upperRosserAdmissibleSet_odd
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqD : q < D) (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : UpperRosserAdmissibleSet D s) (hodd : ¬Even s.card) :
    (insert q s).prod id < D := by
  by_cases hs0 : s = ∅
  · subst s
    simpa using hqD
  · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs0
    let p := s.min' hsne
    have hp : p ∈ s := Finset.min'_mem s hsne
    have hpmin : ∀ r ∈ s, p ≤ r := fun r hr ↦ Finset.min'_le s r hr
    have hfilter : s.filter (fun r ↦ p ≤ r) = s :=
      Finset.filter_eq_self.mpr hpmin
    have htest := hs p hp (by simpa [hfilter] using hodd)
    rw [hfilter] at htest
    have hqp2 : q ≤ p ^ 2 := by
      calc
        q ≤ p := hqmin p hp
        _ ≤ p * p := Nat.le_mul_of_pos_right p
          (lt_of_lt_of_le hqprime.pos (hqmin p hp))
        _ = p ^ 2 := by ring
    rw [Finset.prod_insert hqs]
    exact lt_of_le_of_lt (by
      simpa [mul_comm] using Nat.mul_le_mul_right (s.prod id) hqp2) htest
theorem upperRosser_insert_min_active_iff_cube_lt
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqmin : ∀ p ∈ s, q ≤ p) (heven : Even s.card)
    (hs : s.prod id < D ∧ UpperRosserAdmissibleSet D s) :
    (insert q s).prod id < D ∧
        UpperRosserAdmissibleSet D (insert q s) ↔
      s.prod id * q ^ 3 < D := by
  have hfilterq :
      (insert q s).filter (fun r ↦ q ≤ r) = insert q s :=
    Finset.filter_eq_self.mpr fun r hr ↦ by
      obtain rfl | hr_s := Finset.mem_insert.mp hr
      · exact le_rfl
      · exact hqmin r hr_s
  have hodd : ¬Even (insert q s).card := by
    rw [Finset.card_insert_of_notMem hqs, Nat.even_add_one]
    exact not_not_intro heven
  constructor
  · intro hins
    have htest := hins.2 q (Finset.mem_insert_self q s) (by
      simpa [hfilterq] using hodd)
    rw [hfilterq, Finset.prod_insert hqs] at htest
    simpa only [id_eq, pow_succ, mul_assoc, mul_comm, mul_left_comm] using htest
  · intro hcube
    constructor
    · rw [Finset.prod_insert hqs]
      have hqle : q ≤ q ^ 3 := by
        exact Nat.le_pow (by norm_num)
      exact lt_of_le_of_lt
        (by simpa [mul_comm] using Nat.mul_le_mul_left (s.prod id) hqle)
        (by simpa [mul_comm] using hcube)
    · intro p hp hcard
      obtain rfl | hp_s := Finset.mem_insert.mp hp
      · rw [hfilterq, Finset.prod_insert hqs]
        simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hcube
      · have hpq : ¬p ≤ q := by
          rw [not_le]
          exact lt_of_le_of_ne (hqmin p hp_s)
            (Ne.symm fun h ↦ hqs (h ▸ hp_s))
        have hfilter :
            (insert q s).filter (fun r ↦ p ≤ r) =
              s.filter (fun r ↦ p ≤ r) := by
          simp [Finset.filter_insert, hpq]
        rw [hfilter] at hcard ⊢
        exact hs.2 p hp_s hcard
theorem upperRosserBoundarySet_iff_cube_le
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqmin : ∀ p ∈ s, q ≤ p) :
    UpperRosserBoundarySet D q s ↔
      Even s.card ∧
        s.prod id < D ∧ UpperRosserAdmissibleSet D s ∧
        D ≤ s.prod id * q ^ 3 := by
  constructor
  · rintro ⟨heven, hsD, hsAdmissible, hins⟩
    refine ⟨heven, hsD, hsAdmissible, ?_⟩
    rw [← not_lt]
    exact fun hcube ↦ hins
      ((upperRosser_insert_min_active_iff_cube_lt hqs hqprime hqmin heven
        ⟨hsD, hsAdmissible⟩).mpr hcube)
  · rintro ⟨heven, hsD, hsAdmissible, hcube⟩
    refine ⟨heven, hsD, hsAdmissible, ?_⟩
    intro hins
    have hlt :=
      (upperRosser_insert_min_active_iff_cube_lt hqs hqprime hqmin heven
        ⟨hsD, hsAdmissible⟩).mp hins
    omega
theorem upperRosserBoundarySet_iff_sorted_chain
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqmin : ∀ p ∈ s, q ≤ p) :
    UpperRosserBoundarySet D q s ↔
      UpperRosserBoundaryChain D q (s.sort (· ≥ ·)) := by
  rw [upperRosserBoundarySet_iff_cube_le hqs hqprime hqmin]
  have hprod : (s.sort (· ≥ ·)).prod = s.prod id := by
    simpa using
      (List.prod_toFinset id (Finset.sort_nodup s (· ≥ ·))).symm
  constructor
  · rintro ⟨heven, hprodD, hadm, hcube⟩
    refine ⟨Finset.sortedGT_sort s, ?_, ?_, ?_, ?_⟩
    · simpa using heven
    · simpa [hprod] using hprodD
    · intro i hi
      exact upperRosserAdmissibleSet_iff_sorted_prefix_cube_lt.mp hadm
        i.val i.isLt hi
    · simpa [hprod] using hcube
  · rintro ⟨hsorted, heven, hprodD, hadm, hcube⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using heven
    · simpa [hprod] using hprodD
    · apply upperRosserAdmissibleSet_iff_sorted_prefix_cube_lt.mpr
      intro i hi hiEven
      exact hadm ⟨i, hi⟩ hiEven
    · simpa [hprod] using hcube
noncomputable def upperRosserBoundaryChains
    (D q : ℕ) (P : Finset ℕ) : Finset (List ℕ) :=
  (P.powerset.filter (UpperRosserBoundarySet D q)).image
    (fun s => s.sort (· ≥ ·))
theorem mem_upperRosserBoundaryChains_iff
    {D q : ℕ} {P : Finset ℕ} (hqs : q ∉ P) (hqprime : q.Prime)
    (hqmin : ∀ p ∈ P, q ≤ p) {l : List ℕ} :
    l ∈ upperRosserBoundaryChains D q P ↔
      l.Nodup ∧ l.SortedGT ∧ l.toFinset ⊆ P ∧
        UpperRosserBoundaryChain D q l := by
  constructor
  · intro hl
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hl
    have hup := Finset.mem_filter.mp hu
    refine ⟨Finset.sort_nodup u (· ≥ ·), Finset.sortedGT_sort u, ?_, ?_⟩
    · simpa using Finset.mem_powerset.mp hup.1
    · exact (upperRosserBoundarySet_iff_sorted_chain
        (fun hqu => hqs (Finset.mem_powerset.mp hup.1 hqu)) hqprime
        (fun p hp => hqmin p (Finset.mem_powerset.mp hup.1 hp))).mp hup.2
  · rintro ⟨hnodup, hsorted, hsub, hchain⟩
    let u := l.toFinset
    have hsort : u.sort (· ≥ ·) = l :=
      (List.toFinset_sort (r := (· ≥ ·)) hnodup).mpr
        hsorted.sortedGE.pairwise
    apply Finset.mem_image.mpr
    refine ⟨u, ?_, hsort⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨hsub, ?_⟩
    apply (upperRosserBoundarySet_iff_sorted_chain
      (fun hqu => hqs (hsub hqu)) hqprime
      (fun p hp => hqmin p (hsub hp))).mpr
    rw [hsort]
    exact hchain
noncomputable def upperRosserBoundaryChainsFixedDepthDensity
    (nu : ℕ → ℝ) (D q : ℕ) (P : Finset ℕ) (k : ℕ) : ℝ :=
  ∑ l ∈ (upperRosserBoundaryChains D q P).filter
      (fun l => l.length = 2 * k),
    (l.map nu).prod
noncomputable def upperRosserBoundaryChainsFixedDepthRelativeDensity
    (nu : ℕ → ℝ) (D q : ℕ) (P : Finset ℕ) (k : ℕ) : ℝ :=
  upperRosserBoundaryChainsFixedDepthDensity nu D q P k /
    ∏ p ∈ P, (1 - nu p)
theorem mem_upperRosserBoundaryChains_fixedDepth_succ_iff
    {D q : ℕ} {P : Finset ℕ} (hqs : q ∉ P)
    (hqprime : q.Prime) (hprime : ∀ p ∈ P, p.Prime)
    (hqmin : ∀ p ∈ P, q ≤ p) {l : List ℕ} (k : ℕ) :
    l ∈ (upperRosserBoundaryChains D q P).filter
          (fun l => l.length = 2 * (k + 1)) ↔
      ∃ p₀ ∈ P, ∃ p₁ ∈ P, p₁ < p₀ ∧ p₀ ^ 3 < D ∧
        ∃ xs, l = p₀ :: p₁ :: xs ∧
          xs ∈ (upperRosserBoundaryChains (D ⌈/⌉ (p₀ * p₁)) q
            (P.filter (fun p => p < p₁))).filter
              (fun xs => xs.length = 2 * k) := by
  constructor
  · intro hl
    have hmem := (mem_upperRosserBoundaryChains_iff hqs hqprime hqmin).1
      (Finset.mem_filter.mp hl).1
    have hlen := (Finset.mem_filter.mp hl).2
    cases l with
    | nil => simp at hlen
    | cons p₀ tail =>
        cases tail with
        | nil =>
            simp only [List.length_cons, List.length_nil] at hlen
            omega
        | cons p₁ xs =>
            have hp₀P : p₀ ∈ P := hmem.2.2.1 (by simp)
            have hp₁P : p₁ ∈ P := hmem.2.2.1 (by simp)
            have hrec := (upperRosserBoundaryChain_cons_cons_iff
              (hprime p₀ hp₀P).pos (hprime p₁ hp₁P).pos).1 hmem.2.2.2
            refine ⟨p₀, hp₀P, p₁, hp₁P, hrec.1, hrec.2.2.1, xs, rfl, ?_⟩
            apply Finset.mem_filter.mpr
            refine ⟨(mem_upperRosserBoundaryChains_iff ?_ hqprime ?_).2 ?_, ?_⟩
            · intro hq
              exact hqs (Finset.mem_filter.mp hq).1
            · intro p hp
              exact hqmin p (Finset.mem_filter.mp hp).1
            · refine ⟨hmem.1.of_cons.of_cons, hrec.2.2.2.1, ?_, hrec.2.2.2⟩
              intro p hp
              exact Finset.mem_filter.mpr
                ⟨hmem.2.2.1 (by simp [hp]), hrec.2.1 p (by simpa using hp)⟩
            · simp only [List.length_cons] at hlen
              omega
  · rintro ⟨p₀, hp₀P, p₁, hp₁P, h10, hhead, xs, rfl, hxs⟩
    have hxsMem := (mem_upperRosserBoundaryChains_iff
      (by
        intro hq
        exact hqs (Finset.mem_filter.mp hq).1)
      hqprime
      (fun p hp => hqmin p (Finset.mem_filter.mp hp).1)).1
        (Finset.mem_filter.mp hxs).1
    have hxslt : ∀ p ∈ xs, p < p₁ := by
      intro p hp
      exact (Finset.mem_filter.mp (hxsMem.2.2.1 (by simpa using hp))).2
    have hchain : UpperRosserBoundaryChain D q (p₀ :: p₁ :: xs) :=
      (upperRosserBoundaryChain_cons_cons_iff
        (hprime p₀ hp₀P).pos (hprime p₁ hp₁P).pos).2
          ⟨h10, hxslt, hhead, hxsMem.2.2.2⟩
    apply Finset.mem_filter.mpr
    refine ⟨(mem_upperRosserBoundaryChains_iff hqs hqprime hqmin).2 ?_, ?_⟩
    · refine ⟨?_, hchain.1, ?_, hchain⟩
      · simp only [List.nodup_cons]
        constructor
        · intro hp₀
          simp only [List.mem_cons] at hp₀
          rcases hp₀ with rfl | hp₀
          · exact (Nat.ne_of_gt h10) rfl
          · exact (Nat.ne_of_gt ((hxslt p₀ hp₀).trans h10)) rfl
        · constructor
          · exact fun hp₁ => (Nat.ne_of_gt (hxslt p₁ hp₁)) rfl
          · exact hxsMem.1
      · intro p hp
        simp only [List.mem_toFinset, List.mem_cons] at hp
        rcases hp with rfl | rfl | hp
        · exact hp₀P
        · exact hp₁P
        · exact (Finset.mem_filter.mp (hxsMem.2.2.1 (by simpa using hp))).1
    · have hlen := (Finset.mem_filter.mp hxs).2
      simp only [List.length_cons]
      omega
theorem upperRosserBoundaryChainsFixedDepthDensity_succ
    (nu : ℕ → ℝ) {D q : ℕ} {P : Finset ℕ} (hqs : q ∉ P)
    (hqprime : q.Prime) (hprime : ∀ p ∈ P, p.Prime)
    (hqmin : ∀ p ∈ P, q ≤ p) (k : ℕ) :
    upperRosserBoundaryChainsFixedDepthDensity nu D q P (k + 1) =
      ∑ p₀ ∈ P, ∑ p₁ ∈ P.filter (fun p₁ => p₁ < p₀ ∧ p₀ ^ 3 < D),
        nu p₀ * nu p₁ *
          upperRosserBoundaryChainsFixedDepthDensity nu
            (D ⌈/⌉ (p₀ * p₁)) q (P.filter (fun p => p < p₁)) k := by
  classical
  let A := (upperRosserBoundaryChains D q P).filter
    (fun l => l.length = 2 * (k + 1))
  let B : Finset (Σ _p₀ : ℕ, Σ _p₁ : ℕ, List ℕ) :=
    P.sigma fun p₀ =>
      (P.filter (fun p₁ => p₁ < p₀ ∧ p₀ ^ 3 < D)).sigma fun p₁ =>
        (upperRosserBoundaryChains (D ⌈/⌉ (p₀ * p₁)) q
          (P.filter (fun p => p < p₁))).filter
            (fun xs => xs.length = 2 * k)
  let encode : List ℕ → (Σ _p₀ : ℕ, Σ _p₁ : ℕ, List ℕ) := fun l =>
    match l with
    | p₀ :: p₁ :: xs => ⟨p₀, ⟨p₁, xs⟩⟩
    | _ => ⟨0, ⟨0, []⟩⟩
  let decode : (Σ _p₀ : ℕ, Σ _p₁ : ℕ, List ℕ) → List ℕ := fun b =>
    b.1 :: b.2.1 :: b.2.2
  have hsum :
      ∑ l ∈ A, (l.map nu).prod =
        ∑ b ∈ B, nu b.1 * nu b.2.1 * (b.2.2.map nu).prod := by
    apply Finset.sum_bij' (fun l _ => encode l) (fun b _ => decode b)
    · intro l hl
      have hdecomp := (mem_upperRosserBoundaryChains_fixedDepth_succ_iff
        hqs hqprime hprime hqmin k).1 (by simpa [A] using hl)
      rcases hdecomp with ⟨p₀, hp₀, p₁, hp₁, h10, hhead, xs, rfl, hxs⟩
      simpa [encode, B, h10, hhead, hp₀, hp₁] using hxs
    · rintro ⟨p₀, p₁, xs⟩ hb
      simp only [B, Finset.mem_sigma, Finset.mem_filter] at hb
      exact (mem_upperRosserBoundaryChains_fixedDepth_succ_iff
        hqs hqprime hprime hqmin k).2
          ⟨p₀, hb.1, p₁, hb.2.1.1, hb.2.1.2.1, hb.2.1.2.2,
            xs, rfl, Finset.mem_filter.mpr hb.2.2⟩
    · intro l hl
      have hdecomp := (mem_upperRosserBoundaryChains_fixedDepth_succ_iff
        hqs hqprime hprime hqmin k).1 (by simpa [A] using hl)
      rcases hdecomp with ⟨p₀, hp₀, p₁, hp₁, h10, hhead, xs, rfl, hxs⟩
      rfl
    · rintro ⟨p₀, p₁, xs⟩ hb
      rfl
    · intro l hl
      have hdecomp := (mem_upperRosserBoundaryChains_fixedDepth_succ_iff
        hqs hqprime hprime hqmin k).1 (by simpa [A] using hl)
      rcases hdecomp with ⟨p₀, hp₀, p₁, hp₁, h10, hhead, xs, rfl, hxs⟩
      simp [encode, mul_assoc]
  rw [upperRosserBoundaryChainsFixedDepthDensity]
  change ∑ l ∈ A, (l.map nu).prod = _
  rw [hsum]
  simp only [B, Finset.sum_sigma]
  simp_rw [upperRosserBoundaryChainsFixedDepthDensity, Finset.mul_sum]
theorem upperRosserBoundaryChainsFixedDepthDensity_zero
    (nu : ℕ → ℝ) {D q : ℕ} {P : Finset ℕ}
    (hD : 1 < D) (hqs : q ∉ P) (hqprime : q.Prime)
    (hqmin : ∀ p ∈ P, q ≤ p) :
    upperRosserBoundaryChainsFixedDepthDensity nu D q P 0 =
      if D ≤ q ^ 3 then 1 else 0 := by
  have hcarrier :
      (upperRosserBoundaryChains D q P).filter
          (fun l => l.length = 2 * 0) =
        if D ≤ q ^ 3 then {[]} else ∅ := by
    ext l
    rw [Finset.mem_filter]
    by_cases hcube : D ≤ q ^ 3
    · rw [if_pos hcube]
      constructor
      · rintro ⟨hl, hlen⟩
        have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
        subst l
        simp
      · intro hl
        have hl0 : l = [] := by simpa using hl
        subst l
        refine ⟨(mem_upperRosserBoundaryChains_iff hqs hqprime hqmin).2 ?_,
          by simp⟩
        refine ⟨by simp, ?_, by simp, ?_⟩
        · intro i
          exact Fin.elim0 i
        · refine ⟨?_, by simp, by simpa using hD, ?_, by simpa using hcube⟩
          · intro i
            exact Fin.elim0 i
          · intro i
            exact Fin.elim0 i
    · rw [if_neg hcube]
      constructor
      · rintro ⟨hl, hlen⟩
        have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
        subst l
        have hmem :=
          (mem_upperRosserBoundaryChains_iff hqs hqprime hqmin).1 hl
        have hterminal := (hmem.2.2.2).2.2.2.2
        exact (hcube (by simpa using hterminal)).elim
      · simp
  rw [upperRosserBoundaryChainsFixedDepthDensity, hcarrier]
  split_ifs <;> simp
theorem sum_upperRosserBoundary_eq_sum_chains
    (D q : ℕ) (P : Finset ℕ) (w : ℕ → ℝ) :
    ∑ u ∈ P.powerset.filter (UpperRosserBoundarySet D q),
        ∏ p ∈ u, w p =
      ∑ l ∈ upperRosserBoundaryChains D q P, (l.map w).prod := by
  rw [upperRosserBoundaryChains, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro u hu
    simpa using List.prod_toFinset w (Finset.sort_nodup u (· ≥ ·))
  · intro u hu v hv huv
    have := congrArg List.toFinset huv
    simpa using this
theorem upperRosserBoundaryChains_length_le
    {D q : ℕ} {P : Finset ℕ} {l : List ℕ}
    (hl : l ∈ upperRosserBoundaryChains D q P) :
    l.length ≤ P.card := by
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hl
  rw [Finset.length_sort]
  exact Finset.card_le_card
    (Finset.mem_powerset.mp (Finset.mem_filter.mp hu).1)
theorem upperRosserBoundaryChains_length_even
    {D q : ℕ} {P : Finset ℕ} {l : List ℕ}
    (hl : l ∈ upperRosserBoundaryChains D q P) :
    Even l.length := by
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hl
  simpa using (Finset.mem_filter.mp hu).2.1
theorem upperRosserBoundaryChainsFixedDepthDensity_eq_zero_of_card_lt
    (nu : ℕ → ℝ) {D q k : ℕ} {P : Finset ℕ} (hk : P.card < 2 * k) :
    upperRosserBoundaryChainsFixedDepthDensity nu D q P k = 0 := by
  unfold upperRosserBoundaryChainsFixedDepthDensity
  apply Finset.sum_eq_zero
  intro l hl
  have hchain := Finset.mem_filter.mp hl
  have hlen := upperRosserBoundaryChains_length_le hchain.1
  omega
theorem sum_upperRosserBoundaryChains_by_depth
   (D q : ℕ) (P : Finset ℕ) (f : List ℕ → ℝ) :
   ∑ l ∈ upperRosserBoundaryChains D q P, f l =
     ∑ k ∈ Finset.range (P.card + 1),
     ∑ l ∈ (upperRosserBoundaryChains D q P).filter
       (fun l => l.length = 2 * k), f l := by
  calc
   _ = ∑ k ∈ Finset.range (P.card + 1),
       ∑ l ∈ (upperRosserBoundaryChains D q P).filter
         (fun l => l.length / 2 = k), f l := by
     rw [Finset.sum_fiberwise_eq_sum_filter]
     congr 1
     ext l
     simp only [Finset.mem_filter, Finset.mem_range]
     constructor
     · intro hl
       refine ⟨hl, ?_⟩
       have hlen := upperRosserBoundaryChains_length_le hl
       have hdiv : l.length / 2 ≤ l.length := Nat.div_le_self _ _
       omega
     · exact fun hl => hl.1
   _ = _ := by
     apply Finset.sum_congr rfl
     intro k hk
     apply Finset.sum_congr
     · ext l
       simp only [Finset.mem_filter]
       constructor
       · rintro ⟨hl, hdiv⟩
         refine ⟨hl, ?_⟩
         obtain ⟨j, hj⟩ := upperRosserBoundaryChains_length_even hl
         omega
       · rintro ⟨hl, hlen⟩
         exact ⟨hl, by omega⟩
     · intro l hl
       rfl
theorem sum_upperRosserBoundary_eq_sum_fixedDepthDensity
   (nu : ℕ → ℝ) (D q : ℕ) (P : Finset ℕ) :
   ∑ u ∈ P.powerset.filter (UpperRosserBoundarySet D q),
     ∏ p ∈ u, nu p =
     ∑ k ∈ Finset.range (P.card + 1),
     upperRosserBoundaryChainsFixedDepthDensity nu D q P k := by
  rw [sum_upperRosserBoundary_eq_sum_chains,
   sum_upperRosserBoundaryChains_by_depth]
  rfl
theorem upperRosserBoundaryDensity_div_eulerProduct_eq_sum_fixedDepthRelativeDensity
    (nu : ℕ → ℝ) (D q : ℕ) (P : Finset ℕ) :
    (∑ u ∈ P.powerset.filter (UpperRosserBoundarySet D q),
        ∏ p ∈ u, nu p) /
        ∏ p ∈ P, (1 - nu p) =
      ∑ k ∈ Finset.range (P.card + 1),
        upperRosserBoundaryChainsFixedDepthRelativeDensity nu D q P k := by
  rw [sum_upperRosserBoundary_eq_sum_fixedDepthDensity, Finset.sum_div]
  rfl
theorem upperRosserSetWeight_pair_eq_euler_add_boundary
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqD : q < D) (hqmin : ∀ p ∈ s, q ≤ p) (nuq : ℝ) :
    upperRosserSetWeight D s +
        nuq * upperRosserSetWeight D (insert q s) =
      (1 - nuq) * upperRosserSetWeight D s +
        if UpperRosserBoundarySet D q s then nuq else 0 := by
  have hcard : (insert q s).card = s.card + 1 :=
    Finset.card_insert_of_notMem hqs
  by_cases hbase :
      s.prod id < D ∧ UpperRosserAdmissibleSet D s
  · by_cases heven : Even s.card
    · have hodd : ¬Even (insert q s).card := by
        rw [hcard, Nat.even_add_one]
        exact not_not_intro heven
      have hsD : (∏ p ∈ s, p) < D := by
        simpa only [id_eq] using hbase.1
      by_cases hins :
          (insert q s).prod id < D ∧
            UpperRosserAdmissibleSet D (insert q s)
      · have hinsD : (∏ p ∈ insert q s, p) < D := by
          simpa only [id_eq] using hins.1
        simp [upperRosserSetWeight, UpperRosserBoundarySet, hsD, hbase.2,
          heven, hinsD, hins.2, hodd]
        ring
      · have hins' :
            ¬((∏ p ∈ insert q s, p) < D ∧
              UpperRosserAdmissibleSet D (insert q s)) := by
          simpa only [id_eq] using hins
        simp [upperRosserSetWeight, UpperRosserBoundarySet, hsD, hbase.2,
          heven, hins']
    · have hinsEven : Even (insert q s).card := by
        rw [hcard, Nat.even_add_one]
        exact heven
      have hins :
          (insert q s).prod id < D ∧
            UpperRosserAdmissibleSet D (insert q s) :=
        ⟨prod_insert_min_lt_of_upperRosserAdmissibleSet_odd
            hqs hqprime hqD hqmin hbase.2 heven,
          upperRosserAdmissibleSet_insert_min_of_odd
            hqs hqmin hbase.2 heven⟩
      have hsD : (∏ p ∈ s, p) < D := by
        simpa only [id_eq] using hbase.1
      have hinsD : (∏ p ∈ insert q s, p) < D := by
        simpa only [id_eq] using hins.1
      simp [upperRosserSetWeight, UpperRosserBoundarySet, hsD, hbase.2,
        heven, hinsD, hins.2, hinsEven]
      ring
  · have hins :
        ¬((insert q s).prod id < D ∧
          UpperRosserAdmissibleSet D (insert q s)) := by
      intro hins
      apply hbase
      refine ⟨?_, upperRosserAdmissibleSet_of_insert_min hqs hqmin hins.2⟩
      exact lt_of_le_of_lt (by
        rw [Finset.prod_insert hqs]
        exact Nat.le_mul_of_pos_left (s.prod id) hqprime.pos) hins.1
    have hbase' :
        ¬((∏ p ∈ s, p) < D ∧ UpperRosserAdmissibleSet D s) := by
      simpa only [id_eq] using hbase
    have hins' :
        ¬((∏ p ∈ insert q s, p) < D ∧
          UpperRosserAdmissibleSet D (insert q s)) := by
      simpa only [id_eq] using hins
    simp [upperRosserSetWeight, UpperRosserBoundarySet, hbase', hins']
theorem upperRosserSetDensitySum_insert_eq_euler_add_boundary
    (nu : ℕ → ℝ) {D q : ℕ} {P : Finset ℕ} (hq : q ∉ P)
    (hqprime : q.Prime) (hqD : q < D) (hqmin : ∀ p ∈ P, q ≤ p) :
    upperRosserSetDensitySum nu D (insert q P) =
      (1 - nu q) * upperRosserSetDensitySum nu D P +
        nu q * ∑ s ∈ P.powerset.filter (UpperRosserBoundarySet D q),
          ∏ p ∈ s, nu p := by
  rw [upperRosserSetDensitySum_insert nu D q P hq]
  unfold upperRosserSetDensitySum
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  rw [upperRosserSetWeight_pair_eq_euler_add_boundary
    (fun h ↦ hq (Finset.mem_powerset.mp hs h)) hqprime hqD
    (fun p hp ↦ hqmin p (Finset.mem_powerset.mp hs hp)) (nu q)]
  by_cases hboundary : UpperRosserBoundarySet D q s
  · simp [hboundary]
    ring
  · simp [hboundary]
    ring
theorem upperRosserSetDensityRatio_insert
    (nu : ℕ → ℝ) {D q : ℕ} {P : Finset ℕ} (hq : q ∉ P)
    (hqprime : q.Prime) (hqD : q < D) (hqmin : ∀ p ∈ P, q ≤ p)
    (hqFactor : 1 - nu q ≠ 0)
    (hPFactor : (∏ p ∈ P, (1 - nu p)) ≠ 0) :
    upperRosserSetDensitySum nu D (insert q P) /
          ∏ p ∈ insert q P, (1 - nu p) =
      upperRosserSetDensitySum nu D P / ∏ p ∈ P, (1 - nu p) +
        (nu q / (1 - nu q)) *
          ((∑ s ∈ P.powerset.filter (UpperRosserBoundarySet D q),
              ∏ p ∈ s, nu p) /
            ∏ p ∈ P, (1 - nu p)) := by
  rw [upperRosserSetDensitySum_insert_eq_euler_add_boundary nu hq
      hqprime hqD hqmin,
    Finset.prod_insert hq]
  field_simp
theorem upperRosserSetDensityRatio_eq_one_add_sum_boundary
    (nu : ℕ → ℝ) {D : ℕ} (P : Finset ℕ) (hD : 1 < D)
    (hprime : ∀ p ∈ P, p.Prime) (hpD : ∀ p ∈ P, p < D)
    (hfactor : ∀ p ∈ P, 1 - nu p ≠ 0) :
    upperRosserSetDensitySum nu D P / ∏ p ∈ P, (1 - nu p) =
      1 + ∑ q ∈ P,
        (nu q / (1 - nu q)) *
          ((∑ s ∈ (P.filter (fun p => q < p)).powerset.filter
                (UpperRosserBoundarySet D q),
              ∏ p ∈ s, nu p) /
            ∏ p ∈ P.filter (fun p => q < p), (1 - nu p)) := by
  induction P using Finset.induction_on_min with
  | empty => simp [upperRosserSetDensitySum_empty nu hD]
  | @insert q P hqmin ih =>
      have hq : q ∉ P := by
        intro hqP
        have := hqmin q hqP
        omega
      have htail : (insert q P).filter (fun p => q < p) = P := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hp, hlt⟩
          · omega
          · exact hp
        · intro hp
          exact ⟨Or.inr hp, hqmin p hp⟩
      have hfilter (r : ℕ) (hr : r ∈ P) :
          (insert q P).filter (fun p => r < p) =
            P.filter (fun p => r < p) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hp, hlt⟩
          · have := hqmin r hr
            omega
          · exact ⟨hp, hlt⟩
        · rintro ⟨hp, hlt⟩
          exact ⟨Or.inr hp, hlt⟩
      have hrec := upperRosserSetDensityRatio_insert nu hq
        (hprime q (Finset.mem_insert_self q P))
        (hpD q (Finset.mem_insert_self q P))
        (fun p hp => Nat.le_of_lt (hqmin p hp))
        (hfactor q (Finset.mem_insert_self q P))
        (Finset.prod_ne_zero_iff.mpr (fun p hp =>
          hfactor p (Finset.mem_insert_of_mem hp)))
      rw [hrec]
      rw [ih (fun p hp => hprime p (Finset.mem_insert_of_mem hp))
        (fun p hp => hpD p (Finset.mem_insert_of_mem hp))
        (fun p hp => hfactor p (Finset.mem_insert_of_mem hp))]
      rw [Finset.sum_insert hq, htail]
      have hsum :
          (∑ r ∈ P,
            nu r / (1 - nu r) *
              ((∑ s ∈ ((insert q P).filter (fun p => r < p)).powerset.filter
                    (UpperRosserBoundarySet D r),
                  ∏ p ∈ s, nu p) /
                ∏ p ∈ (insert q P).filter (fun p => r < p), (1 - nu p))) =
          ∑ r ∈ P,
            nu r / (1 - nu r) *
              ((∑ s ∈ (P.filter (fun p => r < p)).powerset.filter
                    (UpperRosserBoundarySet D r),
                  ∏ p ∈ s, nu p) /
                ∏ p ∈ P.filter (fun p => r < p), (1 - nu p)) := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [hfilter r hr]
      rw [hsum]
      ring
theorem upperRosserSetDensityRatio_eq_one_add_sum_relativeBoundaryDepths
    (nu : ℕ → ℝ) {D : ℕ} (P : Finset ℕ) (hD : 1 < D)
    (hprime : ∀ p ∈ P, p.Prime) (hpD : ∀ p ∈ P, p < D)
    (hfactor : ∀ p ∈ P, 1 - nu p ≠ 0) :
    upperRosserSetDensitySum nu D P / ∏ p ∈ P, (1 - nu p) =
      1 + ∑ q ∈ P,
        (nu q / (1 - nu q)) *
          ∑ k ∈ Finset.range ((P.filter (fun p => q < p)).card + 1),
            upperRosserBoundaryChainsFixedDepthRelativeDensity nu D q
              (P.filter (fun p => q < p)) k := by
  rw [upperRosserSetDensityRatio_eq_one_add_sum_boundary
    nu P hD hprime hpD hfactor]
  apply congrArg (fun x : ℝ => 1 + x)
  apply Finset.sum_congr rfl
  intro q hq
  congr 1
  exact upperRosserBoundaryDensity_div_eulerProduct_eq_sum_fixedDepthRelativeDensity
    nu D q (P.filter (fun p => q < p))
noncomputable def upperRosserWeight (P D d : ℕ) : ℝ :=
  if d ∈ P.divisors ∧ d < D ∧ UpperRosserAdmissible D d then
    if Even d.primeFactors.card then 1 else -1
  else 0
private theorem upperRosserWeight_prod_eq_setWeight {P D : ℕ}
    (hP : Squarefree P) {s : Finset ℕ} (hsub : s ⊆ P.primeFactors) :
    upperRosserWeight P D (s.prod id) = upperRosserSetWeight D s := by
  have hprime : ∀ p ∈ s, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (hsub hp)
  have hdiv : s.prod id ∈ P.divisors := by
    rw [Nat.mem_divisors]
    refine ⟨?_, hP.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hP]
    simpa only [id_eq] using
      Finset.prod_dvd_prod_of_subset s P.primeFactors id hsub
  have hpf : (s.prod id).primeFactors = s := by
    simpa only [id_eq] using Nat.primeFactors_prod hprime
  unfold upperRosserWeight upperRosserSetWeight UpperRosserAdmissible
  rw [hpf]
  simp only [hdiv, true_and]
theorem mainSum_upperRosserWeight_eq_setDensitySum
    (S : BoundingSieve) (D : ℕ) :
    S.mainSum (upperRosserWeight S.prodPrimes D) =
      upperRosserSetDensitySum S.nu D S.prodPrimes.primeFactors := by
  unfold BoundingSieve.mainSum upperRosserSetDensitySum
  rw [Internal.sum_divisors_eq_sum_primeFactors_powerset S.prodPrimes_squarefree]
  apply Finset.sum_congr rfl
  intro s hs
  have hsub : s ⊆ S.prodPrimes.primeFactors :=
    Finset.mem_powerset.mp hs
  have hprime : ∀ p ∈ s, p.Prime :=
    fun p hp ↦ Nat.prime_of_mem_primeFactors (hsub hp)
  have hdiv : s.prod id ∣ S.prodPrimes := by
    rw [← Nat.prod_primeFactors_of_squarefree S.prodPrimes_squarefree]
    simpa only [id_eq] using
      Finset.prod_dvd_prod_of_subset s S.prodPrimes.primeFactors id hsub
  have hpf : (s.prod id).primeFactors = s := by
    simpa only [id_eq] using Nat.primeFactors_prod hprime
  rw [upperRosserWeight_prod_eq_setWeight S.prodPrimes_squarefree hsub,
    ← S.prod_primeFactors_nu hdiv, hpf]
end MathlibNt.SieveTheory.LinearSieve
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open ArithmeticFunction Finset
open scoped Classical
noncomputable def roundedSieveCoordinate (L u : ℝ) : ℝ :=
  Real.log (⌈L⌉₊ : ℝ) / Real.log u
theorem roundedSieveCoordinate_cutoff {L u : ℝ} (hL : 1 < L) (hu : 1 < u) :
    (⌈L⌉₊ : ℝ) ^ (1 / roundedSieveCoordinate L u) = u := by
  have hR : 0 < (⌈L⌉₊ : ℝ) := lt_trans zero_lt_one (hL.trans_le (Nat.le_ceil L))
  have hlog : Real.log (⌈L⌉₊ : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (hL.trans_le (Nat.le_ceil L)))
  rw [Real.rpow_def_of_pos hR]
  unfold roundedSieveCoordinate
  field_simp
  exact Real.exp_log (by linarith)
end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
def delayInitial (A : ℝ) (b : Bool) : ℝ := if b then 0 else A
def delayStep (A : ℝ) : ℕ → Bool → ℝ → ℝ
  | 0, b, _ => delayInitial A b
  | n + 1, b, u => delayInitial A b +
      ∫ t in (2 : ℝ)..max 2 u, delayStep A n (!b) (t - 1) / max 1 (t - 1)
theorem delayStep_initial (A : ℝ) (n : ℕ) (b : Bool) {u : ℝ} (hu : u ≤ 2) :
    delayStep A n b u = delayInitial A b := by
  cases n <;> simp [delayStep, max_eq_left hu]
theorem continuous_delayStep (A : ℝ) (n : ℕ) (b : Bool) :
    Continuous (delayStep A n b) := by
  induction n generalizing b with
  | zero => exact continuous_const
  | succ n ih =>
    have hc : Continuous (fun t : ℝ =>
        delayStep A n (!b) (t - 1) / max 1 (t - 1)) :=
      ((ih (!b)).comp (continuous_id.sub continuous_const)).div
        (continuous_const.max (continuous_id.sub continuous_const))
        (fun t => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    exact continuous_const.add
      ((intervalIntegral.continuous_primitive (fun a c => hc.intervalIntegrable a c) 2).comp
        (continuous_const.max continuous_id))
theorem delayStep_succ_eq (A : ℝ) (n : ℕ) (b : Bool) {u : ℝ}
    (hu : u ≤ (n : ℝ) + 2) :
    delayStep A (n + 1) b u = delayStep A n b u := by
  induction n generalizing b u with
  | zero =>
    rw [delayStep_initial A 1 b (by simpa using hu), delayStep_initial A 0 b (by simpa using hu)]
  | succ n ih =>
    simp only [delayStep]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ≤ max 2 u := (uIcc_of_le (le_max_left 2 u) ▸ ht).2
    have hb : t - 1 ≤ (n : ℝ) + 2 := by
      have : max 2 u ≤ (n : ℝ) + 3 := max_le (by have := Nat.cast_nonneg (α := ℝ) n; linarith) (by
        push_cast at hu
        linarith)
      linarith
    change delayStep A (n + 1) (!b) (t - 1) / max 1 (t - 1) =
      delayStep A n (!b) (t - 1) / max 1 (t - 1)
    rw [ih (!b) hb]
theorem delayStep_eq_of_le (A : ℝ) {n m : ℕ} (hnm : n ≤ m)
    (b : Bool) {u : ℝ} (hu : u ≤ (n : ℝ) + 2) :
    delayStep A m b u = delayStep A n b u := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    rw [delayStep_succ_eq A m b (le_trans hu (by exact_mod_cast Nat.add_le_add_right hnm 2))]
    exact ih
def delayWeight (A : ℝ) (b : Bool) (u : ℝ) : ℝ :=
  delayStep A ⌈u⌉₊ b u
theorem delayWeight_eq_step (A : ℝ) (n : ℕ) (b : Bool) {u : ℝ}
    (hu : u ≤ (n : ℝ) + 2) :
    delayWeight A b u = delayStep A n b u := by
  unfold delayWeight
  rcases le_total n ⌈u⌉₊ with h | h
  · exact delayStep_eq_of_le A h b hu
  · exact (delayStep_eq_of_le A h b (by linarith [Nat.le_ceil u])).symm
theorem delayWeight_initial (A : ℝ) (b : Bool) {u : ℝ} (hu : u ≤ 2) :
    delayWeight A b u = delayInitial A b := by
  rw [delayWeight_eq_step A 0 b (by simpa using hu)]
  rfl
theorem continuous_delayWeight (A : ℝ) (b : Bool) :
    Continuous (delayWeight A b) := by
  rw [continuous_iff_continuousAt]
  intro u
  apply (continuous_delayStep A ⌈u⌉₊ b).continuousAt.congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds (by linarith [Nat.le_ceil u] :
    u < (⌈u⌉₊ : ℝ) + 2)] with v hv
  exact delayWeight_eq_step A ⌈u⌉₊ b hv.le
def delayIntegrand (A : ℝ) (b : Bool) (t : ℝ) : ℝ :=
  delayWeight A (!b) (t - 1) / max 1 (t - 1)
theorem continuous_delayIntegrand (A : ℝ) (b : Bool) :
    Continuous (delayIntegrand A b) :=
  ((continuous_delayWeight A (!b)).comp (continuous_id.sub continuous_const)).div
    (continuous_const.max (continuous_id.sub continuous_const))
    (fun _t => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
theorem delayWeight_integral (A : ℝ) (b : Bool) {u : ℝ} (hu : 2 ≤ u) :
    delayWeight A b u = delayInitial A b + ∫ t in (2 : ℝ)..u, delayIntegrand A b t := by
  rw [delayWeight_eq_step A (⌈u⌉₊ + 1) b (by
    have := Nat.le_ceil u
    push_cast
    linarith), delayStep, max_eq_right hu]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ≤ u := (uIcc_of_le hu ▸ ht).2
  unfold delayIntegrand
  rw [delayWeight_eq_step A ⌈u⌉₊ (!b) (by linarith [Nat.le_ceil u])]
def delayFunction (A : ℝ) (b : Bool) (u : ℝ) : ℝ := delayWeight A b u / u
theorem mul_delayFunction (A : ℝ) (b : Bool) {u : ℝ} (hu : u ≠ 0) :
    u * delayFunction A b u = delayWeight A b u := by
  unfold delayFunction
  field_simp
theorem delayFunction_initial (A : ℝ) (b : Bool) {u : ℝ} (hu : u ≤ 2) :
    delayFunction A b u = delayInitial A b / u := by
  rw [delayFunction, delayWeight_initial A b hu]
theorem continuousOn_delayFunction (A : ℝ) (b : Bool) :
    ContinuousOn (delayFunction A b) (Ioi 0) :=
  (continuous_delayWeight A b).continuousOn.div continuousOn_id
    (fun _ hu => ne_of_gt hu)
theorem delayIntegrand_eq (A : ℝ) (b : Bool) {t : ℝ} (ht : 2 ≤ t) :
    delayIntegrand A b t = delayFunction A (!b) (t - 1) := by
  simp only [delayIntegrand, delayFunction, max_eq_right (by linarith : 1 ≤ t - 1)]
theorem delayFunction_integral_recurrence (A : ℝ) (b : Bool) {v u : ℝ}
    (hv : 2 ≤ v) (hvu : v ≤ u) :
    u * delayFunction A b u =
      v * delayFunction A b v + ∫ t in v..u, delayFunction A (!b) (t - 1) := by
  have hu : 2 ≤ u := hv.trans hvu
  rw [mul_delayFunction A b (by linarith), mul_delayFunction A b (by linarith),
    delayWeight_integral A b hu, delayWeight_integral A b hv]
  have hc := continuous_delayIntegrand A b
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 2 v) (hc.intervalIntegrable v u)
  have heq : (∫ t in v..u, delayIntegrand A b t) =
      ∫ t in v..u, delayFunction A (!b) (t - 1) := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact delayIntegrand_eq A b (hv.trans (uIcc_of_le hvu ▸ ht).1)
  rw [heq] at hadd
  linarith
theorem hasDerivAt_delayWeight (A : ℝ) (b : Bool) {u : ℝ} (hu : 2 < u) :
    HasDerivAt (delayWeight A b) (delayFunction A (!b) (u - 1)) u := by
  have hd := ((continuous_delayIntegrand A b).integral_hasStrictDerivAt 2 u).hasDerivAt
  rw [delayIntegrand_eq A b hu.le] at hd
  apply (hd.const_add (delayInitial A b)).congr_of_eventuallyEq
  filter_upwards [eventually_ge_nhds hu] with v hv
  exact delayWeight_integral A b hv
theorem hasDerivAt_mul_delayFunction (A : ℝ) (b : Bool) {u : ℝ} (hu : 2 < u) :
    HasDerivAt (fun x => x * delayFunction A b x)
      (delayFunction A (!b) (u - 1)) u := by
  apply (hasDerivAt_delayWeight A b hu).congr_of_eventuallyEq
  filter_upwards [eventually_ge_nhds hu] with v hv
  exact mul_delayFunction A b (by linarith)
theorem delayStep_nonneg {A : ℝ} (hA : 0 ≤ A) (n : ℕ) (b : Bool) (u : ℝ) :
    0 ≤ delayStep A n b u := by
  have hi : ∀ b, 0 ≤ delayInitial A b := by
    intro b
    cases b
    · exact hA
    · exact le_rfl
  induction n generalizing b u with
  | zero => exact hi b
  | succ n ih =>
    apply add_nonneg (hi b)
    apply intervalIntegral.integral_nonneg (le_max_left 2 u)
    intro t _
    exact div_nonneg (ih (!b) (t - 1)) (le_trans zero_le_one (le_max_left _ _))
theorem delayInitial_le_delayWeight {A : ℝ} (hA : 0 ≤ A) (b : Bool) (u : ℝ) :
    delayInitial A b ≤ delayWeight A b u := by
  rw [delayWeight_eq_step A (⌈u⌉₊ + 1) b (by
    push_cast
    linarith [Nat.le_ceil u])]
  change delayInitial A b ≤ delayInitial A b + _
  apply le_add_of_nonneg_right
  apply intervalIntegral.integral_nonneg (le_max_left 2 u)
  intro t _
  exact div_nonneg (delayStep_nonneg hA _ (!b) (t - 1))
    (le_trans zero_le_one (le_max_left _ _))
def jr1965DelayConstant : ℝ := 2 * Real.exp Real.eulerMascheroniConstant
def jr1965F : ℝ → ℝ := delayFunction jr1965DelayConstant false
def jr1965f : ℝ → ℝ := delayFunction jr1965DelayConstant true
theorem jr1965F_initial {u : ℝ} (hu : u ≤ 2) :
    jr1965F u = 2 * Real.exp Real.eulerMascheroniConstant / u := by
  simpa [jr1965F, jr1965DelayConstant, delayInitial] using
    delayFunction_initial jr1965DelayConstant false hu
theorem jr1965f_initial {u : ℝ} (hu : u ≤ 2) : jr1965f u = 0 := by
  simpa [jr1965f, delayInitial] using delayFunction_initial jr1965DelayConstant true hu
theorem continuousOn_jr1965F : ContinuousOn jr1965F (Ioi 0) :=
  continuousOn_delayFunction jr1965DelayConstant false
theorem continuousOn_jr1965f : ContinuousOn jr1965f (Ioi 0) :=
  continuousOn_delayFunction jr1965DelayConstant true
theorem jr1965F_integral_recurrence {v u : ℝ} (hv : 2 ≤ v) (hvu : v ≤ u) :
    u * jr1965F u = v * jr1965F v + ∫ t in v..u, jr1965f (t - 1) :=
  delayFunction_integral_recurrence jr1965DelayConstant false hv hvu
theorem jr1965f_integral_recurrence {v u : ℝ} (hv : 2 ≤ v) (hvu : v ≤ u) :
    u * jr1965f u = v * jr1965f v + ∫ t in v..u, jr1965F (t - 1) :=
  delayFunction_integral_recurrence jr1965DelayConstant true hv hvu
theorem hasDerivAt_mul_jr1965F {u : ℝ} (hu : 2 < u) :
    HasDerivAt (fun x => x * jr1965F x) (jr1965f (u - 1)) u :=
  hasDerivAt_mul_delayFunction jr1965DelayConstant false hu
theorem hasDerivAt_mul_jr1965f {u : ℝ} (hu : 2 < u) :
    HasDerivAt (fun x => x * jr1965f x) (jr1965F (u - 1)) u :=
  hasDerivAt_mul_delayFunction jr1965DelayConstant true hu
theorem jr1965F_pos {u : ℝ} (hu : 0 < u) : 0 < jr1965F u := by
  have hA : 0 < jr1965DelayConstant := by
    unfold jr1965DelayConstant
    positivity
  exact div_pos (lt_of_lt_of_le hA (delayInitial_le_delayWeight hA.le false u)) hu
theorem jr1965f_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ jr1965f u :=
  div_nonneg (delayStep_nonneg (by unfold jr1965DelayConstant; positivity) _ true u) hu.le
theorem jr1965F_eq_of_le_three {u : ℝ} (hu : u ≤ 3) :
    jr1965F u = 2 * Real.exp Real.eulerMascheroniConstant / u := by
  by_cases hsmall : u ≤ 2
  · exact jr1965F_initial hsmall
  have hlarge : 2 ≤ u := le_of_lt (lt_of_not_ge hsmall)
  have h := jr1965F_integral_recurrence le_rfl hlarge
  have hz : (∫ t in (2 : ℝ)..u, jr1965f (t - 1)) = 0 := by
    calc
      _ = ∫ _t in (2 : ℝ)..u, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact jr1965f_initial (by have := (uIcc_of_le hlarge ▸ ht).2; linarith)
      _ = 0 := by simp
  rw [hz, jr1965F_initial le_rfl] at h
  apply (eq_div_iff (by linarith : u ≠ 0)).2
  nlinarith
end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
def delayDifference (A : ℝ) (u : ℝ) : ℝ :=
  delayWeight A false u - delayWeight A true u
theorem continuous_delayDifference (A : ℝ) : Continuous (delayDifference A) :=
  (continuous_delayWeight A false).sub (continuous_delayWeight A true)
theorem delayDifference_initial (A : ℝ) {u : ℝ} (hu : u ≤ 2) :
    delayDifference A u = A := by
  simp [delayDifference, delayWeight_initial A _ hu, delayInitial]
theorem hasDerivAt_delayDifference (A : ℝ) {u : ℝ} (hu : 2 < u) :
    HasDerivAt (delayDifference A) (-delayDifference A (u - 1) / (u - 1)) u := by
  apply ((hasDerivAt_delayWeight A false hu).sub
    (hasDerivAt_delayWeight A true hu)).congr_deriv
  simp only [Bool.not_false, Bool.not_true, delayFunction, delayDifference]
  ring
theorem delayDifference_renewal (A : ℝ) {u : ℝ} (hu : 2 ≤ u) :
    (u - 1) * delayDifference A u = ∫ t in (u - 1)..u, delayDifference A t := by
  let P : ℝ → ℝ := fun x => ∫ t in (1 : ℝ)..x, delayDifference A t
  let R : ℝ → ℝ := fun x => (x - 1) * delayDifference A x - (P x - P (x - 1))
  have hc := continuous_delayDifference A
  have hP : Continuous P := intervalIntegral.continuous_primitive
    (fun a b => hc.intervalIntegrable a b) 1
  have hR : Continuous R := ((continuous_id.sub continuous_const).mul hc).sub
    (hP.sub (hP.comp (continuous_id.sub continuous_const)))
  have hd (x : ℝ) (hx : x ∈ interior (Icc 2 u)) : HasDerivAt R 0 x := by
    rw [interior_Icc] at hx
    have hdx := hasDerivAt_delayDifference A hx.1
    have hp := (hc.integral_hasStrictDerivAt 1 x).hasDerivAt
    have hq := ((hc.integral_hasStrictDerivAt 1 (x - 1)).hasDerivAt).comp x
      ((hasDerivAt_id x).sub_const 1)
    apply ((((hasDerivAt_id x).sub_const 1).mul hdx).sub (hp.sub hq)).congr_deriv
    dsimp
    field_simp [ne_of_gt (show 0 < x - 1 by linarith [hx.1])]
    ring
  have hanti : AntitoneOn R (Icc 2 u) := antitoneOn_of_deriv_nonpos (convex_Icc ..)
    hR.continuousOn (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv.le)
  have hmono : MonotoneOn R (Icc 2 u) := monotoneOn_of_deriv_nonneg (convex_Icc ..)
    hR.continuousOn (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv.ge)
  have heq : R u = R 2 := le_antisymm
    (hanti ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu)
    (hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu)
  have hi : P 2 = A := by
    change (∫ t in (1 : ℝ)..2, delayDifference A t) = A
    calc
      _ = ∫ _t in (1 : ℝ)..2, A := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact delayDifference_initial A (by
          have := (uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2) ▸ ht).2
          exact this)
      _ = A := by norm_num
  have hbase : R 2 = 0 := by
    dsimp [R]
    rw [delayDifference_initial A le_rfl, hi]
    norm_num [P]
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 1 (u - 1)) (hc.intervalIntegrable (u - 1) u)
  rw [hbase] at heq
  dsimp [R, P] at heq
  linarith
theorem delayDifference_pos {A : ℝ} (hA : 0 < A) (u : ℝ) :
    0 < delayDifference A u := by
  by_cases hu : u ≤ 2
  · simpa [delayDifference_initial A hu] using hA
  by_contra hpos
  have hu' : 2 ≤ u := (lt_of_not_ge hu).le
  obtain ⟨c, hc, hzero, hbefore⟩ := h2Sieve_exists_first_zero_on hu'
    (continuous_delayDifference A).continuousOn
    (by simpa [delayDifference_initial A le_rfl] using hA) (le_of_not_gt hpos)
  have hposbefore (t : ℝ) (ht : t < c) : 0 < delayDifference A t := by
    by_cases ht2 : t ≤ 2
    · simpa [delayDifference_initial A ht2] using hA
    · exact hbefore t ⟨(lt_of_not_ge ht2).le, ht⟩
  have hint : 0 < ∫ t in (c - 1)..c, delayDifference A t := by
    apply intervalIntegral.integral_pos (by linarith) (continuous_delayDifference A).continuousOn
    · intro t ht
      rcases ht.2.eq_or_lt with h | h
      · rw [h, hzero]
      · exact (hposbefore t h).le
    · exact ⟨c - 1, ⟨le_rfl, by linarith⟩, hposbefore _ (by linarith)⟩
  have hrenew := delayDifference_renewal A hc.1.le
  rw [hzero, mul_zero] at hrenew
  linarith
theorem delayFunction_lower_lt_upper {A u : ℝ} (hA : 0 < A) (hu : 0 < u) :
    delayFunction A true u < delayFunction A false u := by
  have h := delayDifference_pos hA u
  exact (div_lt_div_iff_of_pos_right hu).2 (sub_pos.mp h)
theorem jr1965f_lt_jr1965F {u : ℝ} (hu : 0 < u) : jr1965f u < jr1965F u :=
  delayFunction_lower_lt_upper (by unfold jr1965DelayConstant; positivity) hu
theorem hasDerivAt_delayFunction (A : ℝ) (b : Bool) {u : ℝ} (hu : 2 < u) :
    HasDerivAt (delayFunction A b)
      ((delayFunction A (!b) (u - 1) - delayFunction A b u) / u) u := by
  apply ((hasDerivAt_delayWeight A b hu).div (hasDerivAt_id u)
    (ne_of_gt (show 0 < u by linarith))).congr_deriv
  dsimp [delayFunction]
  field_simp
theorem hasDerivAt_jr1965F {u : ℝ} (hu : 2 < u) :
    HasDerivAt jr1965F ((jr1965f (u - 1) - jr1965F u) / u) u :=
  hasDerivAt_delayFunction jr1965DelayConstant false hu
theorem hasDerivAt_jr1965f {u : ℝ} (hu : 2 < u) :
    HasDerivAt jr1965f ((jr1965F (u - 1) - jr1965f u) / u) u :=
  hasDerivAt_delayFunction jr1965DelayConstant true hu
private theorem hasDerivAt_jr1965F_initial {u : ℝ} (hu : 0 < u) (hu3 : u < 3) :
    HasDerivAt jr1965F (-jr1965DelayConstant / u ^ 2) u := by
  have hd := (hasDerivAt_const u jr1965DelayConstant).div
    (hasDerivAt_id u) (ne_of_gt hu)
  have hd' : HasDerivAt (fun x : ℝ => jr1965DelayConstant / x)
      (-jr1965DelayConstant / u ^ 2) u := hd.congr_deriv (by simp)
  apply hd'.congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds hu3] with x hx
  exact jr1965F_eq_of_le_three hx.le
private theorem jr1965F_antitoneOn_before {c : ℝ}
    (hbefore : ∀ x ∈ Ico 3 c, jr1965f (x - 1) < jr1965F x) :
    AntitoneOn jr1965F (Ioc 0 c) := by
  have hd (x : ℝ) (hx : x ∈ interior (Ioc 0 c)) :
      DifferentiableAt ℝ jr1965F x ∧ deriv jr1965F x ≤ 0 := by
    rw [interior_Ioc] at hx
    by_cases hx2 : x ≤ 2
    · have h := hasDerivAt_jr1965F_initial hx.1 (by linarith)
      refine ⟨h.differentiableAt, ?_⟩
      rw [h.deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by
        unfold jr1965DelayConstant; positivity))
        (sq_nonneg x)
    · have hx2' : 2 < x := lt_of_not_ge hx2
      have h := hasDerivAt_jr1965F hx2'
      refine ⟨h.differentiableAt, ?_⟩
      rw [h.deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ hx.1.le
      apply sub_nonpos.mpr
      by_cases hx3 : x ≤ 3
      · rw [jr1965f_initial (by linarith)]
        exact (jr1965F_pos hx.1).le
      · exact (hbefore x ⟨(lt_of_not_ge hx3).le, hx.2⟩).le
  exact antitoneOn_of_deriv_nonpos (convex_Ioc ..)
    (continuousOn_jr1965F.mono (fun _ hx => hx.1))
    (fun x hx => (hd x hx).1.differentiableWithinAt) (fun x hx => (hd x hx).2)
private theorem jr1965f_monotoneOn_of_upper_antitone {c : ℝ}
    (hF : AntitoneOn jr1965F (Ioc 0 c)) : MonotoneOn jr1965f (Icc 2 c) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    (continuousOn_jr1965f.mono (fun _ hx => lt_of_lt_of_le (by norm_num) hx.1))
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_jr1965f hx.1).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_jr1965f hx.1).deriv]
    apply div_nonneg _ (by linarith [hx.1])
    apply sub_nonneg.mpr
    exact (jr1965f_lt_jr1965F (by linarith [hx.1])).le.trans
      (hF ⟨by linarith [hx.1], by linarith [hx.2]⟩
        ⟨by linarith [hx.1], hx.2.le⟩ (by linarith))
theorem jr1965f_sub_one_lt_jr1965F {u : ℝ} (hu : 2 ≤ u) :
    jr1965f (u - 1) < jr1965F u := by
  by_cases hu3 : u ≤ 3
  · rw [jr1965f_initial (by linarith)]
    exact jr1965F_pos (by linarith)
  let H : ℝ → ℝ := fun x => jr1965F x - jr1965f (x - 1)
  have hcont : ContinuousOn H (Icc 3 u) := by
    apply (continuousOn_jr1965F.mono (fun _ hx =>
      lt_of_lt_of_le (by norm_num) hx.1)).sub
    exact continuousOn_jr1965f.comp (continuousOn_id.sub continuousOn_const)
      (fun x hx => by change 0 < x - 1; linarith [hx.1])
  have h3 : 0 < H 3 := by
    dsimp [H]
    rw [jr1965f_initial (by norm_num), sub_zero]
    exact jr1965F_pos (by norm_num)
  by_contra h
  have huH : H u ≤ 0 := sub_nonpos.mpr (le_of_not_gt h)
  obtain ⟨c, hc, hzero, hbefore⟩ :=
    h2Sieve_exists_first_zero_on (lt_of_not_ge hu3).le hcont h3 huH
  have hF := jr1965F_antitoneOn_before
    (fun x hx => sub_pos.mp (hbefore x hx))
  have hf := jr1965f_monotoneOn_of_upper_antitone hF
  have hf' : jr1965f (c - 1) ≤ jr1965f c :=
    hf ⟨by linarith [hc.1], by linarith⟩
      ⟨by linarith [hc.1], le_rfl⟩ (by linarith)
  have hgap := jr1965f_lt_jr1965F (show 0 < c by linarith [hc.1])
  dsimp [H] at hzero
  linarith
theorem antitoneOn_jr1965F : AntitoneOn jr1965F (Ioi 0) := by
  intro x hx y hy hxy
  exact jr1965F_antitoneOn_before
    (fun z hz => jr1965f_sub_one_lt_jr1965F (by linarith [hz.1]))
    ⟨hx, hxy⟩ ⟨hy, le_rfl⟩ hxy
theorem monotoneOn_jr1965f : MonotoneOn jr1965f (Ioi 0) := by
  intro x hx y hy hxy
  by_cases hx2 : x ≤ 2
  · rw [jr1965f_initial hx2]
    exact jr1965f_nonneg hy
  · exact jr1965f_monotoneOn_of_upper_antitone
      (antitoneOn_jr1965F.mono (fun _ hz => hz.1))
      ⟨(lt_of_not_ge hx2).le, hxy⟩ ⟨by linarith, le_rfl⟩ hxy
theorem jr1965F_le_delayConstant {u : ℝ} (hu : 1 ≤ u) :
    jr1965F u ≤ jr1965DelayConstant := by
  have h := antitoneOn_jr1965F (show (1 : ℝ) ∈ Ioi 0 by norm_num)
    (show u ∈ Ioi 0 from lt_of_lt_of_le zero_lt_one hu) hu
  simpa [jr1965F_initial (by norm_num : (1 : ℝ) ≤ 2), jr1965DelayConstant] using h
theorem jr1965f_le_delayConstant {u : ℝ} (hu : 1 ≤ u) :
    jr1965f u ≤ jr1965DelayConstant :=
  (jr1965f_lt_jr1965F (lt_of_lt_of_le zero_lt_one hu)).le.trans
    (jr1965F_le_delayConstant hu)
end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
theorem antitone_delayDifference {A : ℝ} (hA : 0 < A) :
    Antitone (delayDifference A) := by
  have hanti : AntitoneOn (delayDifference A) (Ici 2) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 2)
      (continuous_delayDifference A).continuousOn
    · intro u hu
      rw [interior_Ici, mem_Ioi] at hu
      exact (hasDerivAt_delayDifference A hu).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici, mem_Ioi] at hu
      rw [(hasDerivAt_delayDifference A hu).deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (delayDifference_pos hA _).le) (by linarith)
  intro u v huv
  by_cases hu : 2 ≤ u
  · exact hanti hu (hu.trans huv) huv
  · by_cases hv : v ≤ 2
    · rw [delayDifference_initial A hv, delayDifference_initial A (lt_of_not_ge hu).le]
    · have h := hanti (show (2 : ℝ) ∈ Ici 2 by norm_num)
        (show v ∈ Ici 2 from (lt_of_not_ge hv).le) (lt_of_not_ge hv).le
      rw [delayDifference_initial A (lt_of_not_ge hu).le]
      simpa only [delayDifference_initial A le_rfl] using h
theorem mul_delayDifference_le_previous {A u : ℝ} (hA : 0 < A) (hu : 2 ≤ u) :
    (u - 1) * delayDifference A u ≤ delayDifference A (u - 1) := by
  rw [delayDifference_renewal A hu]
  calc
    _ ≤ ∫ _t in (u - 1)..u, delayDifference A (u - 1) := by
      apply intervalIntegral.integral_mono_on (by linarith)
        ((continuous_delayDifference A).intervalIntegrable _ _)
        (intervalIntegrable_const)
      intro t ht
      exact antitone_delayDifference hA ht.1
    _ = delayDifference A (u - 1) := by simp
theorem antitoneOn_exp_mul_delayDifference {A : ℝ} (hA : 0 < A) :
    AntitoneOn (fun u => Real.exp u * delayDifference A u) (Ici 2) := by
  have hd (u : ℝ) (hu : 2 < u) :
      HasDerivAt (fun u => Real.exp u * delayDifference A u)
        (Real.exp u * delayDifference A u +
          Real.exp u * (-delayDifference A (u - 1) / (u - 1))) u :=
    (Real.hasDerivAt_exp u).mul (hasDerivAt_delayDifference A hu)
  apply antitoneOn_of_deriv_nonpos (convex_Ici 2)
    (Real.continuous_exp.mul (continuous_delayDifference A)).continuousOn
  · intro u hu
    rw [interior_Ici, mem_Ioi] at hu
    exact (hd u hu).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Ici, mem_Ioi] at hu
    change deriv (fun u => Real.exp u * delayDifference A u) u ≤ 0
    rw [(hd u hu).deriv]
    have h : delayDifference A u ≤ delayDifference A (u - 1) / (u - 1) :=
      (le_div_iff₀ (show 0 < u - 1 by linarith)).2
      (by simpa [mul_comm] using mul_delayDifference_le_previous hA hu.le)
    have := mul_le_mul_of_nonneg_left h (Real.exp_pos u).le
    rw [neg_div]
    nlinarith
theorem delayDifference_le_exp {A u : ℝ} (hA : 0 < A) :
    delayDifference A u ≤ A * Real.exp 2 * Real.exp (-u) := by
  by_cases hu2 : 2 ≤ u
  · have h := antitoneOn_exp_mul_delayDifference hA
      (show (2 : ℝ) ∈ Ici 2 by norm_num) hu2 hu2
    dsimp only at h
    rw [delayDifference_initial A le_rfl] at h
    have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (-u)).le
    have heq : Real.exp u * delayDifference A u * Real.exp (-u) =
        delayDifference A u := by
      rw [mul_right_comm, ← Real.exp_add]
      simp
    rw [heq] at h'
    simpa only [mul_comm (Real.exp 2) A] using h'
  · rw [delayDifference_initial A (lt_of_not_ge hu2).le, mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_right hA.le
      (Real.one_le_exp_iff.mpr (by linarith))
theorem jr1965F_sub_jr1965f_le_exp {u : ℝ} (hu : 1 ≤ u) :
    jr1965F u - jr1965f u ≤
      jr1965DelayConstant * Real.exp 2 * Real.exp (-u) := by
  have hA : 0 < jr1965DelayConstant := by unfold jr1965DelayConstant; positivity
  have hgap : jr1965F u - jr1965f u = delayDifference jr1965DelayConstant u / u := by
    simp [jr1965F, jr1965f, delayFunction, delayDifference, sub_div]
  rw [hgap]
  exact (div_le_self (delayDifference_pos hA u).le hu).trans
    (delayDifference_le_exp hA)
def jr1965CommonLimit : ℝ := sSup (jr1965f '' Ici 1)
private theorem bddAbove_jr1965f_image : BddAbove (jr1965f '' Ici 1) :=
  ⟨jr1965DelayConstant, by
    rintro _ ⟨u, hu, rfl⟩
    exact jr1965f_le_delayConstant hu⟩
theorem jr1965f_le_commonLimit {u : ℝ} (hu : 1 ≤ u) :
    jr1965f u ≤ jr1965CommonLimit :=
  le_csSup bddAbove_jr1965f_image ⟨u, hu, rfl⟩
theorem commonLimit_le_jr1965F {u : ℝ} (hu : 1 ≤ u) :
    jr1965CommonLimit ≤ jr1965F u := by
  unfold jr1965CommonLimit
  apply csSup_le (s := jr1965f '' Ici 1) ⟨jr1965f 1, 1, by norm_num, rfl⟩
  rintro _ ⟨t, ht, rfl⟩
  change 1 ≤ t at ht
  rcases le_total t u with h | h
  · exact (monotoneOn_jr1965f (by change 0 < t; linarith)
      (by change 0 < u; linarith) h).trans
      (jr1965f_lt_jr1965F (by linarith)).le
  · exact (jr1965f_lt_jr1965F (by linarith : 0 < t)).le.trans
      (antitoneOn_jr1965F (by change 0 < u; linarith)
        (by change 0 < t; linarith) h)
theorem abs_jr1965F_sub_commonLimit_le_exp {u : ℝ} (hu : 1 ≤ u) :
    |jr1965F u - jr1965CommonLimit| ≤
      jr1965DelayConstant * Real.exp 2 * Real.exp (-u) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (commonLimit_le_jr1965F hu))]
  exact (sub_le_sub_left (jr1965f_le_commonLimit hu) _).trans
    (jr1965F_sub_jr1965f_le_exp hu)
theorem abs_jr1965f_sub_commonLimit_le_exp {u : ℝ} (hu : 1 ≤ u) :
    |jr1965f u - jr1965CommonLimit| ≤
      jr1965DelayConstant * Real.exp 2 * Real.exp (-u) := by
  rw [abs_of_nonpos (sub_nonpos.mpr (jr1965f_le_commonLimit hu)), neg_sub]
  exact (sub_le_sub_right (commonLimit_le_jr1965F hu) _).trans
    (jr1965F_sub_jr1965f_le_exp hu)
theorem tendsto_jr1965F_commonLimit :
    Tendsto jr1965F atTop (𝓝 jr1965CommonLimit) := by
  have hbound : Tendsto (fun u : ℝ =>
      jr1965DelayConstant * Real.exp 2 * Real.exp (-u)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
      (jr1965DelayConstant * Real.exp 2)
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ hbound
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  simpa [Real.dist_eq] using abs_jr1965F_sub_commonLimit_le_exp hu
theorem tendsto_jr1965f_commonLimit :
    Tendsto jr1965f atTop (𝓝 jr1965CommonLimit) := by
  have hbound : Tendsto (fun u : ℝ =>
      jr1965DelayConstant * Real.exp 2 * Real.exp (-u)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
      (jr1965DelayConstant * Real.exp 2)
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ hbound
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  simpa [Real.dist_eq] using abs_jr1965f_sub_commonLimit_le_exp hu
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
noncomputable def suzukiLocalRatio
    (S : BoundingSieve) (w z : ℝ) : ℝ :=
  ∏ p ∈ S.prodPrimes.primeFactors.filter
      (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z),
    (1 - S.nu p)⁻¹
noncomputable def suzukiSupportedBelow (S : BoundingSieve) (z : ℕ) : Finset ℕ :=
  S.prodPrimes.primeFactors.filter (fun q => q < z)
noncomputable def suzukiSuffixRatio (S : BoundingSieve) (z n : ℕ) : ℝ :=
  ∏ q ∈ (suzukiSupportedBelow S z).filter (fun q => n ≤ q), (1 - S.nu q)⁻¹
theorem suzukiLocalRatio_eq_suzukiSuffixRatio_ceil
    (S : BoundingSieve) {w z : ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z) :
    suzukiLocalRatio S w z = suzukiSuffixRatio S ⌈z⌉₊ ⌈w⌉₊ := by
  unfold suzukiLocalRatio suzukiSuffixRatio suzukiSupportedBelow
  rw [suzuki_supportedPrimes_real_eq_ceil S hw hz]
  congr 1
  ext p
  simp [and_assoc, and_left_comm, and_comm]
theorem suzukiLocalRatio_nat_right
    (S : BoundingSieve) {w : ℝ} (z : ℕ) (hw : 0 ≤ w) :
    suzukiLocalRatio S w (z : ℝ) = suzukiSuffixRatio S z ⌈w⌉₊ := by
  simpa using suzukiLocalRatio_eq_suzukiSuffixRatio_ceil S hw
    (Nat.cast_nonneg z : (0 : ℝ) ≤ z)
noncomputable def suzukiPrimeSumNat
    (S : BoundingSieve) (w z : ℕ) (F : ℕ → ℝ) : ℝ :=
  ∑ p ∈ (suzukiSupportedBelow S z).filter (fun p => w ≤ p),
    S.nu p * suzukiSuffixRatio S z p * F p
end MathlibNt.SieveTheory.SwitchingPrinciple
end
section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
noncomputable def lowerSuzukiDiscreteKernel
    (S : BoundingSieve) (D z k q : ℕ) : ℝ :=
  lowerRosserBoundaryChainsFixedPairDepth0Density S.nu D q
    ((suzukiSupportedBelow S z).filter (fun p => q < p)) k
noncomputable def lowerSuzukiNormalizedLayer
    (S : BoundingSieve) (D w z k : ℕ) : ℝ :=
  suzukiPrimeSumNat S w z (lowerSuzukiDiscreteKernel S D z k)
theorem lowerSuzukiNormalizedLayer_eq_primeSum
    (S : BoundingSieve) (D w z k : ℕ) :
    lowerSuzukiNormalizedLayer S D w z k =
      ∑ q ∈ (suzukiSupportedBelow S z).filter (fun q => w ≤ q),
        S.nu q * suzukiSuffixRatio S z q *
          lowerSuzukiDiscreteKernel S D z k q := by
  rfl
private theorem lowerSuzuki_residualCarrier
    (S : BoundingSieve) {z q p₁ : ℕ} (hp₁z : p₁ < z) :
    ((suzukiSupportedBelow S z).filter (fun p => q < p)).filter
        (fun p => p < p₁) =
      (suzukiSupportedBelow S p₁).filter (fun p => q < p) := by
  ext p
  simp only [suzukiSupportedBelow, mem_filter]
  constructor
  · rintro ⟨⟨⟨hpS, hpz⟩, hqp⟩, hpp₁⟩
    exact ⟨⟨hpS, hpp₁⟩, hqp⟩
  · rintro ⟨⟨hpS, hpp₁⟩, hqp⟩
    exact ⟨⟨⟨hpS, hpp₁.trans hp₁z⟩, hqp⟩, hpp₁⟩
theorem lowerSuzukiDiscreteKernel_succ
    (S : BoundingSieve) {D z q : ℕ}
    (hq : q ∈ suzukiSupportedBelow S z) (k : ℕ) :
    lowerSuzukiDiscreteKernel S D z (k + 1) q =
      ∑ p₀ ∈ (suzukiSupportedBelow S z).filter (fun p => q < p),
        ∑ p₁ ∈ ((suzukiSupportedBelow S z).filter (fun p => q < p)).filter
            (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
          S.nu p₀ * S.nu p₁ *
            lowerSuzukiDiscreteKernel S (D ⌈/⌉ (p₀ * p₁)) p₁ k q := by
  classical
  let P := (suzukiSupportedBelow S z).filter (fun p => q < p)
  have hqS : q ∈ S.prodPrimes.primeFactors := (mem_filter.mp hq).1
  have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqS
  have hqnot : q ∉ P := by simp [P]
  have hprime : ∀ p ∈ P, p.Prime := by
    intro p hp
    exact Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_filter.mp hp).1).1
  have hqmin : ∀ p ∈ P, q ≤ p := by
    intro p hp
    exact (mem_filter.mp hp).2.le
  rw [lowerSuzukiDiscreteKernel]
  rw [lowerRosserBoundaryChainsFixedPairDepth0Density_succ
    S.nu hqnot hqprime hprime hqmin k]
  apply sum_congr rfl
  intro p₀ hp₀
  apply sum_congr rfl
  intro p₁ hp₁
  have hp₁P : p₁ ∈ P := (mem_filter.mp hp₁).1
  have hp₁z : p₁ < z := (mem_filter.mp (mem_filter.mp hp₁P).1).2
  rw [lowerSuzukiDiscreteKernel, lowerSuzuki_residualCarrier S hp₁z]
end MathlibNt.SieveTheory
end
section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
noncomputable def sourceDiscreteEuler (S : BoundingSieve) (z : ℕ) : ℝ :=
  ∏ p ∈ suzukiSupportedBelow S z, (1 - S.nu p)
end MathlibNt.SieveTheory
end
section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
def suzukiSourceOuterCarrier (n D z : ℕ) (P : Finset ℕ) : Finset ℕ :=
  (P.filter (fun p => p < z)).filter fun p =>
    D ≤ p ^ (n + 2) ∧ (Odd n → p ^ 3 < D)
noncomputable def suzukiSourceV (S : BoundingSieve) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | 1, D, z =>
      ∑ p ∈ (suzukiSupportedBelow S z).filter (fun p => D ≤ p ^ 3),
        S.nu p * sourceDiscreteEuler S p
  | n + 2, D, z =>
      ∑ p ∈ suzukiSourceOuterCarrier (n + 2) D z S.prodPrimes.primeFactors,
        S.nu p * suzukiSourceV S (n + 1) (D ⌈/⌉ p) p
@[simp]
theorem suzukiSourceV_one (S : BoundingSieve) (D z : ℕ) :
    suzukiSourceV S 1 D z =
      ∑ p ∈ (suzukiSupportedBelow S z).filter (fun p => D ≤ p ^ 3),
        S.nu p * sourceDiscreteEuler S p := rfl
theorem suzukiSourceV_succ_of_pos
    (S : BoundingSieve) {n : ℕ} (hn : 0 < n) (D z : ℕ) :
    suzukiSourceV S (n + 1) D z =
      ∑ p ∈ suzukiSourceOuterCarrier (n + 1) D z S.prodPrimes.primeFactors,
        S.nu p * suzukiSourceV S n (D ⌈/⌉ p) p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rfl
end MathlibNt.SieveTheory
end
section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
noncomputable def suzukiActualT (S : BoundingSieve) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | 1, D, z => suzukiSourceV S 1 D z
  | n + 2, D, z => suzukiSourceV S (n + 2) D z + suzukiActualT S n D z
@[simp]
theorem suzukiActualT_one (S : BoundingSieve) (D z : ℕ) :
    suzukiActualT S 1 D z = suzukiSourceV S 1 D z := rfl
@[simp]
theorem suzukiActualT_add_two (S : BoundingSieve) (n D z : ℕ) :
    suzukiActualT S (n + 2) D z =
      suzukiSourceV S (n + 2) D z + suzukiActualT S n D z := rfl
def suzukiActualParityCarrier (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter fun n => 1 ≤ n ∧ n % 2 = N % 2
theorem suzukiActualT_eq_parity_sum (S : BoundingSieve) (N D z : ℕ) :
    suzukiActualT S N D z =
      ∑ n ∈ suzukiActualParityCarrier N, suzukiSourceV S n D z := by
  induction N using Nat.twoStepInduction with
  | zero =>
      symm
      apply Finset.sum_eq_zero
      intro n hn
      simp [suzukiActualParityCarrier] at hn
      omega
  | one =>
      have hc : suzukiActualParityCarrier 1 = {1} := by
        ext n
        simp [suzukiActualParityCarrier]
        omega
      rw [hc]
      simp [suzukiActualT_one]
  | more n ih ih1 =>
      rw [suzukiActualT_add_two, ih]
      simp only [suzukiActualParityCarrier, Finset.sum_filter,
        Finset.sum_range_succ]
      have hsame : (n + 2) % 2 = n % 2 := by omega
      have hflip : (n + 1) % 2 ≠ n % 2 := by omega
      simp [hsame, hflip]
      ring
theorem suzukiSourceV_eq_zero_of_pow_le_allDepth
    (S : BoundingSieve) (n D z : ℕ) (hzD : z ^ (n + 2) ≤ D) :
    suzukiSourceV S n D z = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
      cases n with
      | zero =>
          rw [suzukiSourceV_one]
          apply Finset.sum_eq_zero
          intro p hp
          simp only [Finset.mem_filter] at hp
          rcases hp with ⟨hpSupport, hDp⟩
          have hpSupport' :
              (p ∈ S.prodPrimes.primeFactors) ∧ p < z := by
            simpa [suzukiSupportedBelow] using hpSupport
          have hpz : p < z := hpSupport'.2
          have hpow : p ^ 3 < z ^ 3 := Nat.pow_lt_pow_left hpz (by omega)
          have hzD' : z ^ 3 ≤ D := by simpa using hzD
          exfalso
          exact (not_lt_of_ge hDp) (hpow.trans_le hzD')
      | succ n =>
          rw [suzukiSourceV_succ_of_pos S (by omega : 0 < n + 1)]
          apply Finset.sum_eq_zero
          intro p hp
          simp only [suzukiSourceOuterCarrier, Finset.mem_filter] at hp
          rcases hp with ⟨⟨hpP, hpz⟩, hDp, _⟩
          have hpow : p ^ ((n + 2) + 2) < z ^ ((n + 2) + 2) :=
            Nat.pow_lt_pow_left hpz (by omega)
          have hzD' : z ^ ((n + 2) + 2) ≤ D := by
            convert hzD using 1
          exfalso
          exact (not_lt_of_ge hDp) (hpow.trans_le hzD')
theorem suzukiSourceV_succ_eq_unrestricted
    (S : BoundingSieve) {n D z : ℕ} (hn : 0 < n)
    (hOddBoundary : Odd (n + 1) → z ^ 3 ≤ D) :
    suzukiSourceV S (n + 1) D z =
      ∑ p ∈ suzukiSupportedBelow S z,
        S.nu p * suzukiSourceV S n (D ⌈/⌉ p) p := by
  rw [suzukiSourceV_succ_of_pos S hn]
  apply Finset.sum_subset
  · intro p hp
    simp only [suzukiSourceOuterCarrier, Finset.mem_filter] at hp
    simpa [suzukiSupportedBelow] using hp.1
  · intro p hpSupport hpNotCarrier
    have hpSupport' :
        (p ∈ S.prodPrimes.primeFactors) ∧ p < z := by
      simpa [suzukiSupportedBelow] using hpSupport
    have hpz : p < z := hpSupport'.2
    have hpPrime : Nat.Prime p := by
      apply Nat.prime_of_mem_primeFactors
      exact hpSupport'.1
    have hp2 : 2 ≤ p := hpPrime.two_le
    have hp0 : 0 < p := by omega
    have hUpper : Odd (n + 1) → p ^ 3 < D := by
      intro hodd
      have hpz3 : p ^ 3 < z ^ 3 := Nat.pow_lt_pow_left hpz (by omega)
      exact hpz3.trans_le (hOddBoundary hodd)
    have hLowerFails : ¬ D ≤ p ^ ((n + 1) + 2) := by
      intro hLower
      apply hpNotCarrier
      simp only [suzukiSourceOuterCarrier, Finset.mem_filter]
      exact ⟨⟨hpSupport'.1, hpz⟩,
        hLower, hUpper⟩
    have hpowD : p ^ (n + 3) < D := by
      have := Nat.lt_of_not_ge hLowerFails
      convert this using 1
    have hDceil : D ≤ p * (D ⌈/⌉ p) :=
      (ceilDiv_le_iff_le_mul hp0).1 le_rfl
    have hpowCeil : p ^ (n + 2) ≤ D ⌈/⌉ p := by
      by_contra h
      have hlt : D ⌈/⌉ p < p ^ (n + 2) := Nat.lt_of_not_ge h
      have hmul : p * (D ⌈/⌉ p) < p * p ^ (n + 2) :=
        (Nat.mul_lt_mul_left hp0).2 hlt
      have hpowsucc : p * p ^ (n + 2) = p ^ (n + 3) := by
        calc
          p * p ^ (n + 2) = p ^ (n + 2) * p := Nat.mul_comm _ _
          _ = p ^ ((n + 2) + 1) := (pow_succ _ _).symm
          _ = p ^ (n + 3) := by congr 1
      rw [hpowsucc] at hmul
      omega
    rw [suzukiSourceV_eq_zero_of_pow_le_allDepth S n (D ⌈/⌉ p) p hpowCeil, mul_zero]
end MathlibNt.SieveTheory
end
section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
theorem suzukiSourceV_eq_zero_of_pow_le
    (S : BoundingSieve) {n D z : ℕ} (hn : 1 ≤ n) (hzD : z ^ (n + 2) ≤ D) :
    suzukiSourceV S n D z = 0 := by
  classical
  cases n with
  | zero => omega
  | succ n =>
      cases n with
      | zero =>
          rw [suzukiSourceV_one]
          norm_num at hzD
          apply sum_eq_zero
          intro p hp
          have hmem := mem_filter.mp hp
          have hpz : p < z := (mem_filter.mp hmem.1).2
          have hp3z3 : p ^ 3 < z ^ 3 := Nat.pow_lt_pow_left hpz (by norm_num)
          omega
      | succ n =>
          rw [suzukiSourceV_succ_of_pos S (by omega)]
          apply sum_eq_zero
          intro p hp
          have hcarrier := mem_filter.mp hp
          have hpz : p < z := (mem_filter.mp hcarrier.1).2
          have hDpow : D ≤ p ^ (n + 4) := by
            simpa [Nat.add_assoc] using hcarrier.2.1
          have hzD' : z ^ (n + 4) ≤ D := by
            simpa [Nat.add_assoc] using hzD
          have hpPow : p ^ (n + 4) < z ^ (n + 4) :=
            Nat.pow_lt_pow_left hpz (by omega)
          omega
end MathlibNt.SieveTheory
end
section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
private theorem supportedBelow_pos {S : BoundingSieve} {z p : ℕ}
    (hp : p ∈ suzukiSupportedBelow S z) : 0 < p := by
  have hpP : p ∈ S.prodPrimes.primeFactors :=
    (Finset.mem_filter.mp hp).1
  exact (Nat.prime_of_mem_primeFactors hpP).pos
theorem suzukiSourceV_odd_succ_eq_upper_only
    (S : BoundingSieve) {n D z : ℕ} (hn : 0 < n) (hodd : Odd (n + 1)) :
    suzukiSourceV S (n + 1) D z =
      ∑ p ∈ (suzukiSupportedBelow S z).filter (fun p => p ^ 3 < D),
        S.nu p * suzukiSourceV S n (D ⌈/⌉ p) p := by
  rw [suzukiSourceV_succ_of_pos S hn]
  apply Finset.sum_subset
  · intro p hp
    simp only [suzukiSourceOuterCarrier, Finset.mem_filter] at hp ⊢
    refine ⟨?_, hp.2.2 hodd⟩
    simpa [suzukiSupportedBelow] using hp.1
  · intro p hpUpper hpNotCarrier
    have hpSupport : p ∈ suzukiSupportedBelow S z :=
      (Finset.mem_filter.mp hpUpper).1
    have hpPos := supportedBelow_pos hpSupport
    have hUpper : p ^ 3 < D := (Finset.mem_filter.mp hpUpper).2
    have hLowerFails : ¬ D ≤ p ^ ((n + 1) + 2) := by
      intro hLower
      apply hpNotCarrier
      simp only [suzukiSourceOuterCarrier, Finset.mem_filter]
      exact ⟨Finset.mem_filter.mp hpSupport, hLower, fun _ => hUpper⟩
    have hvanish : p ^ (n + 2) ≤ D ⌈/⌉ p := by
      by_contra h
      have hceil : D ⌈/⌉ p < p ^ (n + 2) := Nat.lt_of_not_ge h
      have hmul : p * (D ⌈/⌉ p) < p * p ^ (n + 2) :=
        (Nat.mul_lt_mul_left hpPos).2 hceil
      have hDceil : D ≤ p * (D ⌈/⌉ p) :=
        (ceilDiv_le_iff_le_mul hpPos).1 le_rfl
      have hpowsucc : p * p ^ (n + 2) = p ^ ((n + 1) + 2) := by
        calc
          p * p ^ (n + 2) = p ^ (n + 2) * p := Nat.mul_comm _ _
          _ = p ^ ((n + 2) + 1) := (pow_succ _ _).symm
          _ = p ^ ((n + 1) + 2) := rfl
      rw [hpowsucc] at hmul
      exact hLowerFails (hDceil.trans hmul.le)
    rw [suzukiSourceV_eq_zero_of_pow_le S hn hvanish, mul_zero]
noncomputable def lowerRosserBoundaryLayerMass (S : BoundingSieve) :
    ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | 1, D, z =>
      ∑ q ∈ (suzukiSupportedBelow S z).filter (fun q => D ≤ q ^ 3),
        S.nu q * sourceDiscreteEuler S q
  | n + 2, D, z =>
      ∑ p ∈ if Odd (n + 2) then
          (suzukiSupportedBelow S z).filter (fun p => p ^ 3 < D)
        else suzukiSupportedBelow S z,
        S.nu p * lowerRosserBoundaryLayerMass S (n + 1) (D ⌈/⌉ p) p
theorem suzukiSourceV_eq_lowerRosserBoundaryLayerMass
    (S : BoundingSieve) (n D z : ℕ) (hn : 0 < n) :
    suzukiSourceV S n D z = lowerRosserBoundaryLayerMass S n D z := by
  induction n using Nat.strong_induction_on generalizing D z with
  | h n ih =>
      cases n with
      | zero => omega
      | succ n =>
          cases n with
          | zero => simp [lowerRosserBoundaryLayerMass, suzukiSourceV_one]
          | succ n =>
              have hstep (prime : ℕ) :
                  suzukiSourceV S (n + 1) (D ⌈/⌉ prime) prime =
                    lowerRosserBoundaryLayerMass S (n + 1) (D ⌈/⌉ prime) prime :=
                ih (n + 1) (by omega) (D ⌈/⌉ prime) prime (by omega)
              by_cases hodd : Odd (n + 2)
              · rw [suzukiSourceV_odd_succ_eq_upper_only S (by omega) hodd]
                simp only [lowerRosserBoundaryLayerMass, if_pos hodd, hstep]
              · rw [suzukiSourceV_succ_eq_unrestricted S (by omega)
                    (fun h => (hodd h).elim)]
                simp only [lowerRosserBoundaryLayerMass, if_neg hodd, hstep]
noncomputable def lowerRosserEvenBoundaryLayerMass
    (S : BoundingSieve) (m D z : ℕ) : ℝ :=
  lowerRosserBoundaryLayerMass S (2 * (m + 1)) D z
theorem suzukiSourceV_even_eq_lowerRosserEvenBoundaryLayerMass
    (S : BoundingSieve) (m D z : ℕ) :
    suzukiSourceV S (2 * (m + 1)) D z =
      lowerRosserEvenBoundaryLayerMass S m D z := by
  unfold lowerRosserEvenBoundaryLayerMass
  exact suzukiSourceV_eq_lowerRosserBoundaryLayerMass S _ D z (by omega)
theorem suzukiActualT_even_eq_sum_lowerRosserEvenBoundaryLayerMass
    (S : BoundingSieve) (m D z : ℕ) :
    suzukiActualT S (2 * m) D z =
      ∑ k ∈ Finset.range m, lowerRosserEvenBoundaryLayerMass S k D z := by
  induction m with
  | zero => simp [suzukiActualT]
  | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 by omega,
        suzukiActualT_add_two,
        show 2 * m + 2 = 2 * (m + 1) by omega,
        suzukiSourceV_even_eq_lowerRosserEvenBoundaryLayerMass,
        ih]
      simp [Finset.sum_range_succ, add_comm]
end MathlibNt.SieveTheory
end
section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
noncomputable def suzukiSupportedBelowList (S : BoundingSieve) (z : ℕ) : List ℕ :=
  (suzukiSupportedBelow S z).sort (· ≤ ·)
@[simp]
theorem suzukiSupportedBelowList_toFinset (S : BoundingSieve) (z : ℕ) :
    (suzukiSupportedBelowList S z).toFinset = suzukiSupportedBelow S z := by
  exact Finset.sort_toFinset _ _
private theorem lowerRosserBoundaryAccum_list_expansion
    (nu : ℕ → ℝ) (D : ℕ) : ∀ qs : List ℕ,
    qs.Nodup → qs.Pairwise (· < ·) →
    lowerRosserBoundaryAccum nu D ∅ qs =
      ∑ q ∈ qs.toFinset,
        nu q * (∏ r ∈ qs.toFinset.filter (fun r => r < q), (1 - nu r)) *
          lowerRosserBoundaryMass nu D q
            (qs.toFinset.filter (fun r => q < r))
  | [], _, _ => by simp [lowerRosserBoundaryAccum]
  | q :: qs, hnodup, hsorted => by
      have hn := List.nodup_cons.mp hnodup
      have hs := List.pairwise_cons.mp hsorted
      rw [lowerRosserBoundaryAccum,
        lowerRosserBoundaryAccum_list_expansion nu D qs hn.2 hs.2]
      have hqnot : q ∉ qs.toFinset := by simpa using hn.1
      simp only [List.toFinset_cons]
      have hlt : ∀ r ∈ qs.toFinset, q < r := by
        intro r hr
        exact hs.1 r (by simpa using hr)
      have hqPrefix : (insert q qs.toFinset).filter (fun r => r < q) = ∅ := by
        ext r
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨rfl | hr, hrq⟩
          · omega
          · exact False.elim ((Nat.not_lt_of_ge (hlt r hr).le) hrq)
        · intro h
          simp at h
      have hqSuffix : (insert q qs.toFinset).filter (fun r => q < r) = qs.toFinset := by
        ext r
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨rfl | hr, hqr⟩
          · omega
          · exact hr
        · intro hr
          exact ⟨Or.inr hr, hlt r hr⟩
      rw [Finset.sum_insert hqnot, hqPrefix, hqSuffix,
        h2Sieve_foldr_insert_empty_eq_toFinset]
      simp only [Finset.prod_empty]
      have htail :
          (∑ r ∈ qs.toFinset,
            nu r * (∏ a ∈ (insert q qs.toFinset).filter (fun a => a < r),
              (1 - nu a)) *
              lowerRosserBoundaryMass nu D r
                ((insert q qs.toFinset).filter (fun a => r < a))) =
          (1 - nu q) *
            ∑ r ∈ qs.toFinset,
              nu r * (∏ a ∈ qs.toFinset.filter (fun a => a < r), (1 - nu a)) *
                lowerRosserBoundaryMass nu D r
                  (qs.toFinset.filter (fun a => r < a)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r hr
        have hqr := hlt r hr
        have hqnotPrefix : q ∉ qs.toFinset.filter (fun a => a < r) := by simp [hn.1]
        have hprefix :
            (insert q qs.toFinset).filter (fun a => a < r) =
              insert q (qs.toFinset.filter (fun a => a < r)) := by
          ext a
          simp only [mem_filter, mem_insert]
          constructor
          · rintro ⟨rfl | ha, har⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨ha, har⟩
          · rintro (rfl | ⟨ha, har⟩)
            · exact ⟨Or.inl rfl, hqr⟩
            · exact ⟨Or.inr ha, har⟩
        have hsuffix :
            (insert q qs.toFinset).filter (fun a => r < a) =
              qs.toFinset.filter (fun a => r < a) := by
          ext a
          simp only [mem_filter, mem_insert]
          constructor
          · rintro ⟨rfl | ha, hra⟩
            · exact False.elim ((Nat.not_lt_of_ge hqr.le) hra)
            · exact ⟨ha, hra⟩
          · rintro ⟨ha, hra⟩
            exact ⟨Or.inr ha, hra⟩
        rw [hprefix, hsuffix, Finset.prod_insert hqnotPrefix]
        ring
      rw [htail]
      ring
private theorem lowerRosserBoundaryMass_eq_sum_chains
    (nu : ℕ → ℝ) {D q : ℕ} {P : Finset ℕ}
    (hqP : q ∉ P) (hqprime : q.Prime) (hqmin : ∀ p ∈ P, q ≤ p) :
    lowerRosserBoundaryMass nu D q P =
      ∑ l ∈ lowerRosserBoundaryChains D q P, (l.map nu).prod := by
  unfold lowerRosserBoundaryMass
  rw [← sum_lowerRosserBoundary_eq_sum_chains D q P nu]
  apply Finset.sum_congr
  · apply Finset.filter_congr
    intro s hs
    have hsub : s ⊆ P := Finset.mem_powerset.mp hs
    exact (lowerRosserBoundarySet_iff_cube_le
      (fun h => hqP (hsub h)) hqprime
      (fun p hp => hqmin p (hsub hp))).symm
  · intro s hs
    rfl
theorem lowerRosserBoundaryMass_eq_sum_fixedPairDepth0Density
    (nu : ℕ → ℝ) {D q : ℕ} {P : Finset ℕ}
    (hqP : q ∉ P) (hqprime : q.Prime) (hqmin : ∀ p ∈ P, q ≤ p) :
    lowerRosserBoundaryMass nu D q P =
      ∑ k ∈ Finset.range (P.card + 1),
        lowerRosserBoundaryChainsFixedPairDepth0Density nu D q P k := by
  rw [lowerRosserBoundaryMass_eq_sum_chains nu hqP hqprime hqmin]
  unfold lowerRosserBoundaryChainsFixedPairDepth0Density
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l hl
  obtain ⟨k, hk, huniq⟩ := lowerRosserBoundaryChains_exists_unique_depth hl
  obtain ⟨hnodup, _, hlsub, _⟩ :=
    (mem_lowerRosserBoundaryChains_iff hqP hqprime hqmin).mp hl
  have hlenle : l.length ≤ P.card := by
    rw [← List.toFinset_card_of_nodup hnodup]
    exact Finset.card_le_card hlsub
  have hkRange : k ∈ Finset.range (P.card + 1) := by
    simp only [Finset.mem_range]
    omega
  rw [Finset.sum_eq_single k]
  · simp [hk]
  · intro j hj hjk
    simp only [ite_eq_right_iff]
    intro hjlen
    exact False.elim (hjk (huniq j hjlen))
  · intro hknot
    exact False.elim (hknot hkRange)
theorem lowerRosserBoundaryAccum_supportedBelow_eq_primeSum
    (S : BoundingSieve) (D z : ℕ) :
    lowerRosserBoundaryAccum S.nu D ∅ (suzukiSupportedBelowList S z) =
      ∑ q ∈ suzukiSupportedBelow S z,
        S.nu q * sourceDiscreteEuler S q *
          lowerRosserBoundaryMass S.nu D q
            ((suzukiSupportedBelow S z).filter (fun r => q < r)) := by
  classical
  rw [lowerRosserBoundaryAccum_list_expansion S.nu D
    (suzukiSupportedBelowList S z)
    (Finset.sort_nodup _ _) (Finset.sortedLT_sort _).pairwise,
    suzukiSupportedBelowList_toFinset]
  apply Finset.sum_congr rfl
  intro q hq
  have hqz : q < z := (Finset.mem_filter.mp hq).2
  apply congrArg (fun x : ℝ => S.nu q * x *
    lowerRosserBoundaryMass S.nu D q
      ((suzukiSupportedBelow S z).filter (fun r => q < r)))
  unfold sourceDiscreteEuler
  apply Finset.prod_congr
  · unfold suzukiSupportedBelow
    ext r
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hrS, hrz⟩, hrq⟩
      exact ⟨hrS, hrq⟩
    · rintro ⟨hrS, hrq⟩
      exact ⟨⟨hrS, hrq.trans hqz⟩, hrq⟩
  · intro r hr
    rfl
noncomputable def lowerSuzukiUnnormalizedLayer
    (S : BoundingSieve) (D z k : ℕ) : ℝ :=
  ∑ q ∈ suzukiSupportedBelow S z,
    S.nu q * sourceDiscreteEuler S q * lowerSuzukiDiscreteKernel S D z k q
private theorem lowerRosserEvenBoundaryLayerMass_succ_pair
    (S : BoundingSieve) (k D z : ℕ) :
    lowerRosserEvenBoundaryLayerMass S (k + 1) D z =
      ∑ p₀ ∈ suzukiSupportedBelow S z,
        S.nu p₀ *
          ∑ p₁ ∈ (suzukiSupportedBelow S p₀).filter
              (fun p₁ => p₁ ^ 3 < D ⌈/⌉ p₀),
            S.nu p₁ * lowerRosserEvenBoundaryLayerMass S k
              ((D ⌈/⌉ p₀) ⌈/⌉ p₁) p₁ := by
  unfold lowerRosserEvenBoundaryLayerMass
  rw [show 2 * (k + 1 + 1) = (2 * k + 2) + 2 by omega,
    lowerRosserBoundaryLayerMass]
  simp only [if_neg (show ¬ Odd (2 * k + 2 + 2) from
    Nat.not_odd_iff_even.mpr
      (show Even (2 * k + 2 + 2) from ⟨k + 2, by omega⟩))]
  apply Finset.sum_congr rfl
  intro p₀ hp₀
  congr 1
  rw [show 2 * k + 2 + 1 = (2 * k + 1) + 2 by omega,
    lowerRosserBoundaryLayerMass]
  simp only [if_pos (show Odd (2 * k + 1 + 2) from ⟨k + 1, by omega⟩)]
  rfl
theorem lowerRosserEvenBoundaryLayerMass_eq_unnormalizedLayer
    (S : BoundingSieve) (D z k : ℕ) (hzD : z ≤ D) :
    lowerRosserEvenBoundaryLayerMass S k D z =
      lowerSuzukiUnnormalizedLayer S D z k := by
  induction k using Nat.strong_induction_on generalizing D z with
  | h k ih =>
      cases k with
      | zero =>
          classical
          unfold lowerRosserEvenBoundaryLayerMass lowerSuzukiUnnormalizedLayer
          simp only [lowerRosserBoundaryLayerMass, if_neg (by norm_num : ¬ Odd 2)]
          simp_rw [Finset.mul_sum]
          have hreindex :
              (∑ p ∈ suzukiSupportedBelow S z,
                ∑ q ∈ (suzukiSupportedBelow S p).filter
                    (fun q => D ⌈/⌉ p ≤ q ^ 3),
                  S.nu p * (S.nu q * sourceDiscreteEuler S q)) =
              ∑ p ∈ suzukiSupportedBelow S z,
                ∑ q ∈ (suzukiSupportedBelow S z).filter
                    (fun q => q < p ∧ D ⌈/⌉ p ≤ q ^ 3),
                  S.nu p * (S.nu q * sourceDiscreteEuler S q) := by
            apply Finset.sum_congr rfl
            intro p hp
            apply Finset.sum_congr
            · ext q
              simp only [suzukiSupportedBelow, Finset.mem_filter]
              constructor
              · rintro ⟨⟨hqS, hqp⟩, hDq⟩
                exact ⟨⟨hqS, hqp.trans (Finset.mem_filter.mp hp).2⟩, hqp, hDq⟩
              · rintro ⟨⟨hqS, hqz⟩, hqp, hDq⟩
                exact ⟨⟨hqS, hqp⟩, hDq⟩
            · intro q hq
              rfl
          rw [hreindex]
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro q hq
          have hqprime : q.Prime :=
            Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
          have hqnot : q ∉ (suzukiSupportedBelow S z).filter (fun p => q < p) := by simp
          have hqmin : ∀ p ∈ (suzukiSupportedBelow S z).filter (fun p => q < p), q ≤ p := by
            intro p hp
            exact (Finset.mem_filter.mp hp).2.le
          rw [lowerSuzukiDiscreteKernel,
            lowerRosserBoundaryChainsFixedPairDepth0Density_zero
              S.nu hqnot hqprime hqmin]
          have hcarrier :
              (suzukiSupportedBelow S z).filter
                  (fun p => q < p ∧ D ⌈/⌉ p ≤ q ^ 3) =
                ((suzukiSupportedBelow S z).filter (fun p => q < p)).filter
                  (fun p => p < D ∧ D ≤ p * q ^ 3) := by
            ext p
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hpSupport, hqp, hceil⟩
              have hp0 : 0 < p := (Nat.prime_of_mem_primeFactors
                (Finset.mem_filter.mp hpSupport).1).pos
              have hpD : p < D :=
                (Finset.mem_filter.mp hpSupport).2.trans_le hzD
              exact ⟨⟨hpSupport, hqp⟩, hpD,
                (ceilDiv_le_iff_le_mul hp0).1 hceil⟩
            · rintro ⟨⟨hpSupport, hqp⟩, hpD, hmul⟩
              have hp0 : 0 < p := (Nat.prime_of_mem_primeFactors
                (Finset.mem_filter.mp hpSupport).1).pos
              exact ⟨hpSupport, hqp, (ceilDiv_le_iff_le_mul hp0).2 hmul⟩
          rw [← Finset.sum_filter, hcarrier, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p hp
          ring
      | succ k =>
          classical
          rw [lowerRosserEvenBoundaryLayerMass_succ_pair]
          have hleft :
              (∑ p₀ ∈ suzukiSupportedBelow S z,
                S.nu p₀ *
                  ∑ p₁ ∈ (suzukiSupportedBelow S p₀).filter
                      (fun p₁ => p₁ ^ 3 < D ⌈/⌉ p₀),
                    S.nu p₁ * lowerRosserEvenBoundaryLayerMass S k
                      ((D ⌈/⌉ p₀) ⌈/⌉ p₁) p₁) =
              ∑ p₀ ∈ suzukiSupportedBelow S z,
                S.nu p₀ *
                  ∑ p₁ ∈ (suzukiSupportedBelow S p₀).filter
                      (fun p₁ => p₁ ^ 3 < D ⌈/⌉ p₀),
                    S.nu p₁ * lowerSuzukiUnnormalizedLayer S
                      (D ⌈/⌉ (p₀ * p₁)) p₁ k := by
            apply Finset.sum_congr rfl
            intro p₀ hp₀
            congr 1
            apply Finset.sum_congr rfl
            intro p₁ hp₁
            have hp₀pos : 0 < p₀ := (Nat.prime_of_mem_primeFactors
              (Finset.mem_filter.mp hp₀).1).pos
            have hp₁prime : p₁.Prime := Nat.prime_of_mem_primeFactors
              (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1
            have hp₁bound : p₁ ≤ (D ⌈/⌉ p₀) ⌈/⌉ p₁ := by
              by_contra hn
              have hceil : (D ⌈/⌉ p₀) ⌈/⌉ p₁ ≤ p₁ :=
                (Nat.lt_of_not_ge hn).le
              have hsmall := (ceilDiv_le_iff_le_mul hp₁prime.pos).1 hceil
              have hlarge := (Finset.mem_filter.mp hp₁).2
              nlinarith [hp₁prime.two_le]
            rw [ih k (Nat.lt_succ_self k) ((D ⌈/⌉ p₀) ⌈/⌉ p₁) p₁ hp₁bound,
              ceilDiv_ceilDiv_eq hp₀pos hp₁prime.pos]
          rw [hleft]
          have hcanonical :
              (∑ p₀ ∈ suzukiSupportedBelow S z,
                S.nu p₀ *
                  ∑ p₁ ∈ (suzukiSupportedBelow S p₀).filter
                      (fun p₁ => p₁ ^ 3 < D ⌈/⌉ p₀),
                    S.nu p₁ * lowerSuzukiUnnormalizedLayer S
                      (D ⌈/⌉ (p₀ * p₁)) p₁ k) =
              ∑ p₀ ∈ suzukiSupportedBelow S z,
                S.nu p₀ *
                  ∑ p₁ ∈ (suzukiSupportedBelow S z).filter
                      (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
                    S.nu p₁ *
                      ∑ q ∈ (suzukiSupportedBelow S z).filter (fun q => q < p₁),
                        S.nu q * sourceDiscreteEuler S q *
                          lowerSuzukiDiscreteKernel S (D ⌈/⌉ (p₀ * p₁)) p₁ k q := by
            apply Finset.sum_congr rfl
            intro p₀ hp₀
            have hp₀z : p₀ < z := (Finset.mem_filter.mp hp₀).2
            have hp₀pos : 0 < p₀ := (Nat.prime_of_mem_primeFactors
              (Finset.mem_filter.mp hp₀).1).pos
            apply congrArg (fun x : ℝ => S.nu p₀ * x)
            apply Finset.sum_congr
            · apply Finset.ext
              intro p₁
              simp only [Finset.mem_filter, suzukiSupportedBelow]
              have hcut : p₁ ^ 3 < D ⌈/⌉ p₀ ↔ p₀ * p₁ ^ 3 < D := by
                rw [← not_le, ceilDiv_le_iff_le_mul hp₀pos]
                omega
              constructor
              · rintro ⟨⟨hp₁S, hp₁p₀⟩, hceil⟩
                exact ⟨⟨hp₁S, hp₁p₀.trans hp₀z⟩, hp₁p₀, hcut.mp hceil⟩
              · rintro ⟨⟨hp₁S, hp₁z⟩, hp₁p₀, hprod⟩
                exact ⟨⟨hp₁S, hp₁p₀⟩, hcut.mpr hprod⟩
            · intro p₁ hp₁
              have hp₁p₀ : p₁ < p₀ := (Finset.mem_filter.mp hp₁).2.1
              have hp₁z : p₁ < z :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
              unfold lowerSuzukiUnnormalizedLayer
              apply congrArg (fun x : ℝ => S.nu p₁ * x)
              apply Finset.sum_congr
              · apply Finset.ext
                intro q
                simp only [Finset.mem_filter, suzukiSupportedBelow]
                constructor
                · intro hq
                  rcases hq with ⟨hqS, hqp₁⟩
                  exact ⟨⟨hqS, hqp₁.trans hp₁z⟩, hqp₁⟩
                · intro hq
                  rcases hq with ⟨⟨hqS, hqz⟩, hqp₁⟩
                  exact ⟨hqS, hqp₁⟩
              · intro q hq
                rfl
          rw [hcanonical]
          unfold lowerSuzukiUnnormalizedLayer
          have hswapInner (p₀ : ℕ) :
              (∑ p₁ ∈ (suzukiSupportedBelow S z).filter
                    (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
                S.nu p₁ *
                  ∑ q ∈ (suzukiSupportedBelow S z).filter (fun q => q < p₁),
                    S.nu q * sourceDiscreteEuler S q *
                      lowerSuzukiDiscreteKernel S (D ⌈/⌉ (p₀ * p₁)) p₁ k q) =
              ∑ q ∈ (suzukiSupportedBelow S z).filter (fun q => q < p₀),
                S.nu q * sourceDiscreteEuler S q *
                  ∑ p₁ ∈ ((suzukiSupportedBelow S z).filter
                      (fun p => q < p)).filter
                      (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
                    S.nu p₁ *
                      lowerSuzukiDiscreteKernel S (D ⌈/⌉ (p₀ * p₁)) p₁ k q := by
            calc
              _ = ∑ p₁ ∈ (suzukiSupportedBelow S z).filter
                      (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
                    ∑ q ∈ (suzukiSupportedBelow S z).filter (fun q => q < p₁),
                      S.nu p₁ * (S.nu q * sourceDiscreteEuler S q *
                        lowerSuzukiDiscreteKernel S (D ⌈/⌉ (p₀ * p₁)) p₁ k q) := by
                  simp_rw [Finset.mul_sum]
              _ = ∑ q ∈ (suzukiSupportedBelow S z).filter (fun q => q < p₀),
                    ∑ p₁ ∈ ((suzukiSupportedBelow S z).filter
                        (fun p => q < p)).filter
                        (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
                      S.nu p₁ * (S.nu q * sourceDiscreteEuler S q *
                        lowerSuzukiDiscreteKernel S (D ⌈/⌉ (p₀ * p₁)) p₁ k q) := by
                  apply Finset.sum_comm'
                  intro p₁ q
                  simp only [Finset.mem_filter]
                  constructor
                  · rintro ⟨⟨hp₁z, hp₁p₀, hcut⟩, hqz, hqp₁⟩
                    exact ⟨⟨⟨hp₁z, hqp₁⟩, hp₁p₀, hcut⟩,
                      hqz, hqp₁.trans hp₁p₀⟩
                  · rintro ⟨⟨⟨hp₁z, hqp₁⟩, hp₁p₀, hcut⟩, hqz, hqp₀⟩
                    exact ⟨⟨hp₁z, hp₁p₀, hcut⟩, hqz, hqp₁⟩
              _ = _ := by
                  apply Finset.sum_congr rfl
                  intro q hq
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro p₁ hp₁
                  ring
          simp_rw [hswapInner]
          have hright :
              (∑ q ∈ suzukiSupportedBelow S z,
                S.nu q * sourceDiscreteEuler S q *
                  lowerSuzukiDiscreteKernel S D z (k + 1) q) =
              ∑ q ∈ suzukiSupportedBelow S z,
                S.nu q * sourceDiscreteEuler S q *
                  ∑ p₀ ∈ (suzukiSupportedBelow S z).filter (fun p => q < p),
                    ∑ p₁ ∈ ((suzukiSupportedBelow S z).filter
                        (fun p => q < p)).filter
                        (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
                      S.nu p₀ * S.nu p₁ *
                        lowerSuzukiDiscreteKernel S (D ⌈/⌉ (p₀ * p₁)) p₁ k q := by
            apply Finset.sum_congr rfl
            intro q hq
            rw [lowerSuzukiDiscreteKernel_succ S hq k]
          rw [hright]
          calc
            _ = ∑ p₀ ∈ suzukiSupportedBelow S z,
                  ∑ q ∈ (suzukiSupportedBelow S z).filter (fun q => q < p₀),
                    S.nu p₀ * (S.nu q * sourceDiscreteEuler S q *
                      ∑ p₁ ∈ ((suzukiSupportedBelow S z).filter
                          (fun p => q < p)).filter
                          (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
                        S.nu p₁ * lowerSuzukiDiscreteKernel S
                          (D ⌈/⌉ (p₀ * p₁)) p₁ k q) := by
                simp_rw [Finset.mul_sum]
            _ = ∑ q ∈ suzukiSupportedBelow S z,
                  ∑ p₀ ∈ (suzukiSupportedBelow S z).filter (fun p => q < p),
                    S.nu p₀ * (S.nu q * sourceDiscreteEuler S q *
                      ∑ p₁ ∈ ((suzukiSupportedBelow S z).filter
                          (fun p => q < p)).filter
                          (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
                        S.nu p₁ * lowerSuzukiDiscreteKernel S
                          (D ⌈/⌉ (p₀ * p₁)) p₁ k q) := by
                apply Finset.sum_comm'
                intro p₀ q
                simp only [Finset.mem_filter]
                tauto
            _ = _ := by
                apply Finset.sum_congr rfl
                intro q hq
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro p₀ hp₀
                simp_rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro p₁ hp₁
                ring
end MathlibNt.SieveTheory
end
section
namespace MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MeasureTheory intervalIntegral
open scoped Interval
def sourceEpsilon (n : ℕ) : ℕ := n % 2
noncomputable def dPowDensity (κ t : ℝ) : ℝ := κ * t ^ (κ - 1)
def baseLower (β s : ℝ) : ℝ := min s (β + 1)
def recursionLower (β s : ℝ) (n : ℕ) : ℝ :=
  min (max s (β + sourceEpsilon n)) (β + n)
noncomputable def suzukiLayer (κ β : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, s => (s ^ κ)⁻¹ *
      ∫ t in baseLower β s..(β + 1), dPowDensity κ t
  | n + 2, s => (s ^ κ)⁻¹ *
      ∫ t in recursionLower β s (n + 2)..(β + (n + 2)),
        suzukiLayer κ β (n + 1) (t - 1) * dPowDensity κ t
noncomputable def suzukiLayerNumerator (κ β : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, s => ∫ t in baseLower β s..(β + 1), dPowDensity κ t
  | n + 2, s =>
      ∫ t in recursionLower β s (n + 2)..(β + (n + 2)),
        suzukiLayer κ β (n + 1) (t - 1) * dPowDensity κ t
noncomputable def finiteSourceLayer (κ β : ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N,
    if n % 2 = N % 2 then suzukiLayer κ β n s else 0
theorem suzukiLayer_one (κ β s : ℝ) :
    suzukiLayer κ β 1 s = (s ^ κ)⁻¹ *
      ∫ t in baseLower β s..(β + 1), dPowDensity κ t := rfl
theorem suzukiLayer_succ_succ (κ β s : ℝ) (n : ℕ) :
    suzukiLayer κ β (n + 2) s = (s ^ κ)⁻¹ *
      ∫ t in recursionLower β s (n + 2)..(β + (n + 2)),
        suzukiLayer κ β (n + 1) (t - 1) * dPowDensity κ t := rfl
theorem suzukiLayerNumerator_one (κ β s : ℝ) :
    suzukiLayerNumerator κ β 1 s =
      ∫ t in baseLower β s..(β + 1), dPowDensity κ t := rfl
theorem suzukiLayerNumerator_succ_succ (κ β s : ℝ) (n : ℕ) :
    suzukiLayerNumerator κ β (n + 2) s =
      ∫ t in recursionLower β s (n + 2)..(β + (n + 2)),
        suzukiLayer κ β (n + 1) (t - 1) * dPowDensity κ t := rfl
theorem suzukiLayer_eq_inv_rpow_mul_numerator (κ β : ℝ) (n : ℕ) (s : ℝ) :
    suzukiLayer κ β n s =
      (s ^ κ)⁻¹ * suzukiLayerNumerator κ β n s := by
  cases n with
  | zero => simp [suzukiLayer, suzukiLayerNumerator]
  | succ n =>
      cases n with
      | zero => rfl
      | succ n => rfl
@[simp]
theorem baseLower_eq_upper {β s : ℝ} (hs : β + 1 ≤ s) :
    baseLower β s = β + 1 := by simp [baseLower, hs]
@[simp]
theorem recursionLower_eq_upper {β s : ℝ} {n : ℕ}
    (hs : β + n ≤ s) : recursionLower β s n = β + n := by
  simp [recursionLower, hs]
theorem suzukiLayerNumerator_eq_zero_of_le (κ β : ℝ) (n : ℕ) {s : ℝ}
    (hs : β + n ≤ s) : suzukiLayerNumerator κ β n s = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
      cases n with
      | zero =>
          have hs' : β + 1 ≤ s := by norm_num at hs ⊢; exact hs
          rw [suzukiLayerNumerator_one, baseLower_eq_upper hs']
          exact intervalIntegral.integral_same
      | succ n =>
          have hlower : recursionLower β s (n + 2) = β + ((n : ℝ) + 2) := by
            simpa only [Nat.cast_add, Nat.cast_ofNat] using
              (recursionLower_eq_upper (β := β) (s := s) (n := n + 2) hs)
          rw [suzukiLayerNumerator_succ_succ, hlower]
          exact intervalIntegral.integral_same
theorem suzukiLayer_eq_zero_of_le (κ β : ℝ) (n : ℕ) {s : ℝ}
    (hs : β + n ≤ s) : suzukiLayer κ β n s = 0 := by
  rw [suzukiLayer_eq_inv_rpow_mul_numerator,
    suzukiLayerNumerator_eq_zero_of_le κ β n hs, mul_zero]
end MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
end
section
namespace MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.KappaOneModel
open MeasureTheory intervalIntegral
open scoped Interval
noncomputable section
def eps (n : ℕ) : ℕ := n % 2
def closedDomain (β : ℝ) (n : ℕ) : Set ℝ := Set.Ici (β - eps n)
def parityDomain (β : ℝ) (n : ℕ) : Set ℝ :=
  if n % 2 = 1 then Set.Ioi (β - 1) else Set.Ici β
def lower (β s : ℝ) (n : ℕ) : ℝ :=
  min (max s (β + eps n)) (β + n)
noncomputable def layer (β : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, s => s⁻¹ * ∫ _t in min s (β + 1)..(β + 1), (1 : ℝ)
  | n + 2, s =>
      s⁻¹ * ∫ t in lower β s (n + 2)..(β + (n + 2)), layer β (n + 1) (t - 1)
lemma eps_succ_add (n : ℕ) : eps (n + 1) + eps n = 1 := by
  unfold eps
  omega
lemma eps_succ_succ_add (n : ℕ) : eps (n + 2) + eps (n + 1) = 1 := by
  simpa [Nat.add_assoc] using eps_succ_add (n + 1)
lemma closedDomain_pos {β : ℝ} (hβ : 1 < β) {n : ℕ} {s : ℝ}
    (hs : s ∈ closedDomain β n) : 0 < s := by
  unfold closedDomain eps at hs
  simp only [Set.mem_Ici] at hs
  have heN : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have he : ((n % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (Nat.le_of_lt_succ heN)
  linarith
lemma lower_mem (β s : ℝ) (n : ℕ) :
    lower β s n ∈ Set.Icc (β + eps n) (β + n) := by
  unfold lower
  constructor
  · apply le_min
    · exact le_max_right _ _
    · have : eps n ≤ n := by
        unfold eps
        omega
      have hcast : (eps n : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      simpa [add_comm] using add_le_add_left hcast β
  · exact min_le_right _ _
lemma lower_mono (β : ℝ) (n : ℕ) : Monotone (fun s => lower β s n) := by
  intro s t hst
  exact min_le_min_right _ (max_le_max_right _ hst)
lemma lower_continuous (β : ℝ) (n : ℕ) : Continuous (fun s => lower β s n) := by
  unfold lower
  exact (continuous_id.max continuous_const).min continuous_const
structure Regular (β : ℝ) (n : ℕ) : Prop where
  continuous : ContinuousOn (layer β n) (closedDomain β n)
  nonneg : ∀ s ∈ closedDomain β n, 0 ≤ layer β n s
  weighted_antitone : AntitoneOn (fun s => s * layer β n s) (closedDomain β n)
lemma shifted_mem_previous {β : ℝ} {n : ℕ} {t : ℝ}
    (ht : β + eps (n + 2) ≤ t) : t - 1 ∈ closedDomain β (n + 1) := by
  unfold closedDomain
  simp only [Set.mem_Ici]
  have he := eps_succ_succ_add n
  have heR : (eps (n + 2) : ℝ) + eps (n + 1) = 1 := by exact_mod_cast he
  linarith
lemma regular_zero (β : ℝ) : Regular β 0 := by
  constructor
  · exact continuousOn_const
  · simp [layer]
  · intro a ha b hb hab
    simp [layer]
lemma regular_one {β : ℝ} (hβ : 1 < β) : Regular β 1 := by
  let a : ℝ := β - 1
  let b : ℝ := β + 1
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hF : ContinuousOn (fun x => ∫ _t in x..b, (1 : ℝ)) (Set.Icc a b) :=
    continuousOn_integral_to_const hab continuousOn_const
  have hmin_cont : ContinuousOn (fun s => min s b) (closedDomain β 1) :=
    (continuous_id.min continuous_const).continuousOn
  have hmin_map : Set.MapsTo (fun s => min s b) (closedDomain β 1) (Set.Icc a b) := by
    intro s hs
    change a ≤ min s b ∧ min s b ≤ b
    constructor
    · apply le_min
      · simpa [closedDomain, eps, a] using hs
      · exact hab
    · exact min_le_right _ _
  have hnum : ContinuousOn (fun s => ∫ _t in min s b..b, (1 : ℝ))
      (closedDomain β 1) := by
    change ContinuousOn ((fun x => ∫ _t in x..b, (1 : ℝ)) ∘ fun s => min s b)
      (closedDomain β 1)
    exact hF.comp hmin_cont hmin_map
  constructor
  · rw [show layer β 1 = (fun s => s⁻¹ * ∫ _t in min s b..b, (1 : ℝ)) by
      funext s; rfl]
    exact (continuousOn_id.inv₀ (fun s hs => ne_of_gt (closedDomain_pos hβ hs))).mul hnum
  · intro s hs
    rw [layer]
    exact mul_nonneg (le_of_lt (inv_pos.mpr (closedDomain_pos hβ hs)))
      (intervalIntegral.integral_nonneg (min_le_right _ _) (by simp))
  · intro s hs t ht hst
    have hspos := closedDomain_pos hβ hs
    have htpos := closedDomain_pos hβ ht
    simp only [layer]
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt htpos), one_mul,
      ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hspos), one_mul]
    apply intervalIntegral.integral_mono_interval
        (min_le_min_right b hst) (min_le_right _ _) le_rfl
    · filter_upwards [] with x
      norm_num
    · exact continuous_const.intervalIntegrable _ _
lemma regular_step {β : ℝ} (hβ : 1 < β) (n : ℕ)
    (ih : Regular β (n + 1)) : Regular β (n + 2) := by
  let a : ℝ := β + eps (n + 2)
  let b : ℝ := β + (n + 2)
  let g : ℝ → ℝ := fun t => layer β (n + 1) (t - 1)
  have hab : a ≤ b := by
    dsimp [a, b]
    have : eps (n + 2) ≤ n + 2 := by unfold eps; omega
    have hcast : (eps (n + 2) : ℝ) ≤ (n + 2 : ℕ) := by exact_mod_cast this
    simpa [add_comm, Nat.cast_add, Nat.cast_ofNat] using add_le_add_left hcast β
  have hg : ContinuousOn g (Set.Icc a b) := by
    apply ih.continuous.comp (continuous_id.sub continuous_const).continuousOn
    intro t ht
    exact shifted_mem_previous ht.1
  have hg_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ g t := by
    intro t ht
    exact ih.nonneg _ (shifted_mem_previous ht.1)
  have hF : ContinuousOn (fun x => ∫ t in x..b, g t) (Set.Icc a b) :=
    continuousOn_integral_to_const hab hg
  have hnum : Continuous (fun s => ∫ t in lower β s (n + 2)..b, g t) := by
    apply hF.comp_continuous (lower_continuous β (n + 2))
    intro s
    simpa [a, b] using lower_mem β s (n + 2)
  constructor
  · have hinv : ContinuousOn (fun s : ℝ => s⁻¹) (closedDomain β (n + 2)) :=
      continuousOn_id.inv₀ (fun s hs => ne_of_gt (closedDomain_pos hβ hs))
    rw [show layer β (n + 2) =
      (fun s => s⁻¹ * ∫ t in lower β s (n + 2)..b, g t) by funext s; rfl]
    exact hinv.mul hnum.continuousOn
  · intro s hs
    rw [layer]
    have hl := lower_mem β s (n + 2)
    have hI : 0 ≤ ∫ t in lower β s (n + 2)..(β + (n + 2 : ℕ)),
        layer β (n + 1) (t - 1) :=
      intervalIntegral.integral_nonneg hl.2 (by
        intro t ht
        apply hg_nonneg t
        constructor
        · exact hl.1.trans ht.1
        · simpa [b, Nat.cast_add, Nat.cast_ofNat] using ht.2)
    exact mul_nonneg (le_of_lt (inv_pos.mpr (closedDomain_pos hβ hs)))
      (by simpa [Nat.cast_add, Nat.cast_ofNat] using hI)
  · intro s hs t ht hst
    have hspos := closedDomain_pos hβ hs
    have htpos := closedDomain_pos hβ ht
    simp only [layer]
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt htpos), one_mul,
      ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hspos), one_mul]
    have hmono :
        (∫ x in lower β t (n + 2)..(β + (n + 2 : ℕ)), layer β (n + 1) (x - 1)) ≤
        ∫ x in lower β s (n + 2)..(β + (n + 2 : ℕ)), layer β (n + 1) (x - 1) := by
      apply intervalIntegral.integral_mono_interval
          (lower_mono β (n + 2) hst) (lower_mem β t (n + 2)).2 le_rfl
      · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with x hx
        apply hg_nonneg x
        constructor
        · exact (lower_mem β s (n + 2)).1.trans hx.1.le
        · simpa [b, Nat.cast_add, Nat.cast_ofNat] using hx.2
      · apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le (lower_mem β s (n + 2)).2]
        apply hg.mono
        intro x hx
        constructor
        · exact (lower_mem β s (n + 2)).1.trans hx.1
        · simpa [b, Nat.cast_add, Nat.cast_ofNat] using hx.2
    simpa [Nat.cast_add, Nat.cast_ofNat] using hmono
theorem regular {β : ℝ} (hβ : 1 < β) (n : ℕ) : Regular β n := by
  induction n using Nat.twoStepInduction with
  | zero => exact regular_zero β
  | one => exact regular_one hβ
  | more n _ ih => exact regular_step hβ n ih
theorem layer_eq_suzukiLayer (β : ℝ) (n : ℕ) (s : ℝ) :
    layer β n s = MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.suzukiLayer 1 β n s := by
  induction n using Nat.twoStepInduction generalizing s with
  | zero => rfl
  | one =>
      simp [layer, MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.suzukiLayer,
        MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.baseLower,
        MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.dPowDensity]
  | more n _ ih =>
      rw [layer, MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.suzukiLayer]
      have hinv : s⁻¹ = (s ^ (1 : ℝ))⁻¹ := by norm_num
      rw [← hinv]
      have hlower : lower β s (n + 2) =
          MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.recursionLower β s (n + 2) := rfl
      rw [hlower]
      congr 1
      apply intervalIntegral.integral_congr
      intro t _
      dsimp
      rw [ih]
      norm_num [MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.dPowDensity]
end
end MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.KappaOneModel
namespace MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
end MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
end
section
namespace MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open KappaOneModel
noncomputable section
theorem suzukiLayerNumerator_eq_sourceRecursion_of_two_le
    (β s : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    suzukiLayerNumerator 1 β n s =
      ∫ t in recursionLower β s n..(β + n),
        suzukiLayer 1 β (n - 1) (t - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simpa [dPowDensity, Nat.cast_add, Nat.cast_ofNat] using
    suzukiLayerNumerator_succ_succ (1 : ℝ) β s k
theorem finiteSourceLayer_eq_zero_of_le (β : ℝ) (N : ℕ) {s : ℝ}
    (hs : β + N ≤ s) : finiteSourceLayer 1 β N s = 0 := by
  classical
  unfold finiteSourceLayer
  apply Finset.sum_eq_zero
  intro n hn
  have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
  have hcast : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
  have hβnN : β + (n : ℝ) ≤ β + (N : ℝ) := by linarith
  have hns : β + n ≤ s := hβnN.trans hs
  rw [suzukiLayer_eq_zero_of_le 1 β n hns]
  split <;> rfl
end
end MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
end
section
open scoped Classical BigOperators Interval
open Finset
namespace MathlibNt.SieveTheory
namespace SwitchingPrinciple
open SuzukiFiniteContinuousLayers
noncomputable def suzukiVProduct (S : BoundingSieve) (z : ℝ) : ℝ :=
  ∏ p ∈ S.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z),
    (1 - S.nu p)
end SwitchingPrinciple
end MathlibNt.SieveTheory
end
section
open scoped Classical BigOperators Interval
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
theorem suzukiVProduct_mul_localRatio_eq_sourceDiscreteEuler
    (S : BoundingSieve) {p : ℕ} {z : ℝ} (hpz : (p : ℝ) < z) :
    suzukiVProduct S z * suzukiLocalRatio S (p : ℝ) z = sourceDiscreteEuler S p := by
  classical
  let B := S.prodPrimes.primeFactors.filter (fun q : ℕ => (q : ℝ) < z)
  let A := S.prodPrimes.primeFactors.filter (fun q : ℕ => q < p)
  let C := S.prodPrimes.primeFactors.filter
    (fun q : ℕ => (p : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) < z)
  have hA : B.filter (fun q => q < p) = A := by
    ext q
    simp only [B, A, Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · rintro ⟨hqP, hqp⟩
      have hqr : (q : ℝ) < (p : ℝ) := by exact_mod_cast hqp
      exact ⟨⟨hqP, hqr.trans hpz⟩, hqp⟩
  have hC : B.filter (fun q => ¬ q < p) = C := by
    ext q
    simp only [B, C, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hqP, hqz⟩, hnqp⟩
      have hpq : p ≤ q := Nat.le_of_not_gt hnqp
      exact ⟨hqP, (by exact_mod_cast hpq), hqz⟩
    · rintro ⟨hqP, hpq, hqz⟩
      have hpq' : p ≤ q := by exact_mod_cast hpq
      exact ⟨⟨hqP, hqz⟩, Nat.not_lt_of_ge hpq'⟩
  have hpartition :
      (∏ q ∈ B, (1 - S.nu q)) =
        (∏ q ∈ A, (1 - S.nu q)) * (∏ q ∈ C, (1 - S.nu q)) := by
    rw [← hA, ← hC]
    exact (Finset.prod_filter_mul_prod_filter_not B (fun q => q < p)
      (fun q => 1 - S.nu q)).symm
  have hCne : (∏ q ∈ C, (1 - S.nu q)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro q hq
    have hqP : q ∈ S.prodPrimes.primeFactors := by
      exact (Finset.mem_filter.mp hq).1
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqP
    have hqdiv : q ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hqP).2.1
    exact ne_of_gt (sub_pos.mpr (S.nu_lt_one_of_prime q hqprime hqdiv))
  unfold suzukiVProduct suzukiLocalRatio sourceDiscreteEuler suzukiSupportedBelow
  change (∏ q ∈ B, (1 - S.nu q)) *
      (∏ q ∈ C, (1 - S.nu q)⁻¹) = ∏ q ∈ A, (1 - S.nu q)
  rw [Finset.prod_inv_distrib, hpartition, mul_assoc, mul_inv_cancel₀ hCne, mul_one]
end MathlibNt.SieveTheory
end
section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
private theorem lowerRosserBoundaryChainsFixedPairDepth0Density_eq_zero_of_card_lt
    (nu : ℕ → ℝ) {D q k : ℕ} {P : Finset ℕ}
    (hqP : q ∉ P) (hqprime : q.Prime) (hqmin : ∀ p ∈ P, q ≤ p)
    (hk : P.card < k) :
    lowerRosserBoundaryChainsFixedPairDepth0Density nu D q P k = 0 := by
  classical
  unfold lowerRosserBoundaryChainsFixedPairDepth0Density
  apply Finset.sum_eq_zero
  intro l hl
  have hl' := Finset.mem_filter.mp hl
  have hnodup : l.Nodup :=
    (mem_lowerRosserBoundaryChains_iff hqP hqprime hqmin).mp hl'.1 |>.1
  have hlsub : l.toFinset ⊆ P := by
    unfold lowerRosserBoundaryChains at hl'
    obtain ⟨s, hs, hsort⟩ := Finset.mem_image.mp hl'.1
    have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
    simpa [← hsort] using hsub
  have hlenle : l.length ≤ P.card := by
    rw [← List.toFinset_card_of_nodup hnodup]
    exact Finset.card_le_card hlsub
  omega
private theorem lowerRosserBoundaryMass_eq_sum_commonPairDepth
    (S : BoundingSieve) {D z q : ℕ} (hq : q ∈ suzukiSupportedBelow S z) :
    lowerRosserBoundaryMass S.nu D q
        ((suzukiSupportedBelow S z).filter (fun p => q < p)) =
      ∑ k ∈ Finset.range ((suzukiSupportedBelow S z).card + 1),
        lowerSuzukiDiscreteKernel S D z k q := by
  classical
  let P := (suzukiSupportedBelow S z).filter (fun p => q < p)
  have hqprime : q.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hqP : q ∉ P := by simp [P]
  have hqmin : ∀ p ∈ P, q ≤ p := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2.le
  rw [lowerRosserBoundaryMass_eq_sum_fixedPairDepth0Density
    S.nu hqP hqprime hqmin]
  have hsub : P ⊆ suzukiSupportedBelow S z := by
    intro p hp
    exact (Finset.mem_filter.mp hp).1
  have hcard : P.card + 1 ≤ (suzukiSupportedBelow S z).card + 1 := by
    exact Nat.succ_le_succ (Finset.card_le_card hsub)
  apply Finset.sum_subset (Finset.range_mono hcard)
  intro k hkGlobal hkLocal
  have hklt : P.card < k := by
    simp only [Finset.mem_range] at hkGlobal hkLocal
    omega
  change lowerSuzukiDiscreteKernel S D z k q = 0
  unfold lowerSuzukiDiscreteKernel
  exact lowerRosserBoundaryChainsFixedPairDepth0Density_eq_zero_of_card_lt
    S.nu hqP hqprime hqmin hklt
theorem lowerRosserBoundaryAccum_supportedBelow_eq_sum_unnormalizedLayers
    (S : BoundingSieve) (D z : ℕ) :
    lowerRosserBoundaryAccum S.nu D ∅ (suzukiSupportedBelowList S z) =
      ∑ k ∈ Finset.range ((suzukiSupportedBelow S z).card + 1),
        lowerSuzukiUnnormalizedLayer S D z k := by
  classical
  rw [lowerRosserBoundaryAccum_supportedBelow_eq_primeSum]
  calc
    (∑ q ∈ suzukiSupportedBelow S z,
        S.nu q * sourceDiscreteEuler S q *
          lowerRosserBoundaryMass S.nu D q
            ((suzukiSupportedBelow S z).filter (fun r => q < r))) =
      ∑ q ∈ suzukiSupportedBelow S z,
        S.nu q * sourceDiscreteEuler S q *
          (∑ k ∈ Finset.range ((suzukiSupportedBelow S z).card + 1),
            lowerSuzukiDiscreteKernel S D z k q) := by
              apply Finset.sum_congr rfl
              intro q hq
              rw [lowerRosserBoundaryMass_eq_sum_commonPairDepth S hq]
    _ = ∑ k ∈ Finset.range ((suzukiSupportedBelow S z).card + 1),
          lowerSuzukiUnnormalizedLayer S D z k := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            unfold lowerSuzukiUnnormalizedLayer
            rfl
theorem sourceDiscreteEuler_mul_suzukiSuffixRatio
    (S : BoundingSieve) {z q : ℕ} (hq : q ∈ suzukiSupportedBelow S z) :
    sourceDiscreteEuler S z * suzukiSuffixRatio S z q =
      sourceDiscreteEuler S q := by
  have hqz : q < z := (Finset.mem_filter.mp hq).2
  have hreal := suzukiVProduct_mul_localRatio_eq_sourceDiscreteEuler S
    (show (q : ℝ) < (z : ℝ) by exact_mod_cast hqz)
  have hVz : suzukiVProduct S (z : ℝ) = sourceDiscreteEuler S z := by
    unfold suzukiVProduct sourceDiscreteEuler suzukiSupportedBelow
    congr 1
    ext p
    simp
  have hratio : suzukiLocalRatio S (q : ℝ) (z : ℝ) =
      suzukiSuffixRatio S z q := by
    rw [suzukiLocalRatio_nat_right S z (by positivity : (0 : ℝ) ≤ (q : ℝ))]
    norm_num
  simpa [hVz, hratio] using hreal
theorem lowerSuzukiUnnormalizedLayer_eq_euler_mul_normalizedLayer
    (S : BoundingSieve) (D z k : ℕ) :
    lowerSuzukiUnnormalizedLayer S D z k =
      sourceDiscreteEuler S z * lowerSuzukiNormalizedLayer S D 0 z k := by
  classical
  rw [lowerSuzukiNormalizedLayer_eq_primeSum]
  simp only [Nat.zero_le, Finset.filter_true]
  rw [Finset.mul_sum]
  unfold lowerSuzukiUnnormalizedLayer
  apply Finset.sum_congr rfl
  intro q hq
  rw [← sourceDiscreteEuler_mul_suzukiSuffixRatio S hq]
  ring
theorem lowerRosserBoundaryAccum_supportedBelow_eq_euler_mul_sum_normalizedLayers
    (S : BoundingSieve) (D z : ℕ) :
    lowerRosserBoundaryAccum S.nu D ∅ (suzukiSupportedBelowList S z) =
      sourceDiscreteEuler S z *
        ∑ k ∈ Finset.range ((suzukiSupportedBelow S z).card + 1),
          lowerSuzukiNormalizedLayer S D 0 z k := by
  rw [lowerRosserBoundaryAccum_supportedBelow_eq_sum_unnormalizedLayers]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [lowerSuzukiUnnormalizedLayer_eq_euler_mul_normalizedLayer]
theorem suzukiActualT_even_eq_euler_mul_sum_normalizedLayers
    (S : BoundingSieve) (D z m : ℕ) (hzD : z ≤ D) :
    suzukiActualT S (2 * m) D z =
      sourceDiscreteEuler S z *
        ∑ k ∈ Finset.range m, lowerSuzukiNormalizedLayer S D 0 z k := by
  rw [suzukiActualT_even_eq_sum_lowerRosserEvenBoundaryLayerMass,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [lowerRosserEvenBoundaryLayerMass_eq_unnormalizedLayer S D z k hzD,
    lowerSuzukiUnnormalizedLayer_eq_euler_mul_normalizedLayer]
theorem suzukiActualT_all_supported_depths_eq_lowerRosserBoundaryAccum
    (S : BoundingSieve) (D z : ℕ) (hzD : z ≤ D) :
    suzukiActualT S (2 * ((suzukiSupportedBelow S z).card + 1)) D z =
      lowerRosserBoundaryAccum S.nu D ∅ (suzukiSupportedBelowList S z) := by
  rw [suzukiActualT_even_eq_euler_mul_sum_normalizedLayers S D z _ hzD,
    lowerRosserBoundaryAccum_supportedBelow_eq_euler_mul_sum_normalizedLayers]
end MathlibNt.SieveTheory
end
section
open scoped Classical BigOperators
open Set
namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144KappaOne
inductive ErrorSign
  | plus
  | minus
  deriving DecidableEq, Repr
namespace ErrorSign
def opposite : ErrorSign → ErrorSign
  | .plus => .minus
  | .minus => .plus
def ofDepth (N : ℕ) : ErrorSign := if Odd N then .plus else .minus
@[simp]
theorem ofDepth_of_odd {N : ℕ} (hN : Odd N) : ofDepth N = .plus := by
  simp [ofDepth, hN]
@[simp]
theorem ofDepth_of_even {N : ℕ} (hN : Even N) : ofDepth N = .minus := by
  have hnodd : ¬ Odd N := Nat.not_odd_iff_even.mpr hN
  simp [ofDepth, hnodd]
def epsilon : ErrorSign → ℝ
  | .plus => 1
  | .minus => 0
theorem ofDepth_pred_eq_opposite {N : ℕ} (hN : 1 ≤ N) :
    ofDepth (N - 1) = (ofDepth N).opposite := by
  rcases Nat.even_or_odd N with hEven | hOdd
  · have hPredOdd : Odd (N - 1) := by
      obtain ⟨k, hk⟩ := hEven
      have hkpos : 0 < k := by omega
      refine ⟨k - 1, ?_⟩
      omega
    simp [ofDepth_of_even hEven, ofDepth_of_odd hPredOdd, opposite]
  · have hPredEven : Even (N - 1) := by
      obtain ⟨k, hk⟩ := hOdd
      refine ⟨k, ?_⟩
      omega
    simp [ofDepth_of_odd hOdd, ofDepth_of_even hPredEven, opposite]
end ErrorSign
structure Section13HatLayers where
  betaHat : ℝ
  Tplus : ℝ → ℝ
  Tminus : ℝ → ℝ
def Section13HatLayers.T (H : Section13HatLayers) : ErrorSign → ℝ → ℝ
  | .plus => H.Tplus
  | .minus => H.Tminus
end SuzukiLemma144KappaOne
end MathlibNt.SieveTheory.SwitchingPrinciple
end
section
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
def weightedHat (H : Section13HatLayers) (sign : ErrorSign) (s : ℝ) : ℝ :=
  s ^ 2 * H.T sign s
structure Section13HatContract (H : Section13HatLayers) (β : ℝ) : Prop where
  betaHat_eq : H.betaHat = β
  beta_gt_one : 1 < β
  continuous : ∀ sign, ContinuousOn (H.T sign) (Ioi 0)
  positive : ∀ sign s, 0 < s → 0 < H.T sign s
  initial_plus : ∀ s, 0 < s → s ≤ β + 1 → weightedHat H .plus s = β - 1
  initial_minus : ∀ s, 0 < s → s ≤ β → weightedHat H .minus s = β
  dde : ∀ sign s, β + sign.epsilon < s →
    HasDerivAt (weightedHat H sign) (-s * H.T sign.opposite (s - 1)) s
  weighted_tendsto_zero : ∀ sign,
    Tendsto (weightedHat H sign) atTop (𝓝 0)
def hatTailIntegrand (H : Section13HatLayers) (sign : ErrorSign) (t : ℝ) : ℝ :=
  t * H.T sign.opposite (t - 1)
theorem integrableOn_hatTailIntegrand_Ioi
    {H : Section13HatLayers} {β a : ℝ} (hH : Section13HatContract H β)
    (sign : ErrorSign) (ha : β + sign.epsilon < a) :
    IntegrableOn (hatTailIntegrand H sign) (Ioi a) := by
  let f : ℝ → ℝ := weightedHat H sign
  let f' : ℝ → ℝ := fun t => -hatTailIntegrand H sign t
  have hcont : ContinuousWithinAt f (Ici a) a :=
    (hH.dde sign a ha).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x := by
    intro x hx
    simpa [f, f', hatTailIntegrand, neg_mul] using hH.dde sign x (ha.trans hx)
  have hnonpos : ∀ x ∈ Ioi a, f' x ≤ 0 := by
    intro x hx
    have hx1 : 1 < x := by
      have hβ : 1 < β := hH.beta_gt_one
      have hax : a < x := hx
      cases sign <;> simp [ErrorSign.epsilon] at ha <;> linarith
    dsimp only [f', hatTailIntegrand]
    exact neg_nonpos.mpr (mul_nonneg (zero_le_one.trans hx1.le)
      (le_of_lt (hH.positive sign.opposite (x - 1) (sub_pos.mpr hx1))))
  have hi : IntegrableOn f' (Ioi a) :=
    integrableOn_Ioi_deriv_of_nonpos hcont hderiv hnonpos
      (by simpa only [f] using hH.weighted_tendsto_zero sign)
  have hineg := hi.neg
  change IntegrableOn (fun t => -f' t) (Ioi a) at hineg
  dsimp only [f'] at hineg
  simpa only [neg_neg] using hineg
theorem integral_Ioi_hatTailIntegrand
    {H : Section13HatLayers} {β a : ℝ} (hH : Section13HatContract H β)
    (sign : ErrorSign) (ha : β + sign.epsilon < a) :
    (∫ t in Ioi a, hatTailIntegrand H sign t) = weightedHat H sign a := by
  let f : ℝ → ℝ := weightedHat H sign
  let f' : ℝ → ℝ := fun t => -hatTailIntegrand H sign t
  have hcont : ContinuousWithinAt f (Ici a) a :=
    (hH.dde sign a ha).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x := by
    intro x hx
    simpa [f, f', hatTailIntegrand, neg_mul] using hH.dde sign x (ha.trans hx)
  have hnonpos : ∀ x ∈ Ioi a, f' x ≤ 0 := by
    intro x hx
    have hx1 : 1 < x := by
      have hβ : 1 < β := hH.beta_gt_one
      have hax : a < x := hx
      cases sign <;> simp [ErrorSign.epsilon] at ha <;> linarith
    dsimp only [f', hatTailIntegrand]
    exact neg_nonpos.mpr (mul_nonneg (zero_le_one.trans hx1.le)
      (le_of_lt (hH.positive sign.opposite (x - 1) (sub_pos.mpr hx1))))
  have h := integral_Ioi_of_hasDerivAt_of_nonpos hcont hderiv hnonpos
    (by simpa only [f] using hH.weighted_tendsto_zero sign)
  simpa only [f', MeasureTheory.integral_neg, zero_sub, neg_inj] using h
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144Equation1410
theorem lowerRosserSetDensitySum_eq_euler_sub_boundaryAccum
    (S : BoundingSieve) {D z : ℕ} (qs : List ℕ)
    (hcarrier : qs.toFinset = suzukiSupportedBelow S z)
    (hprime : ∀ q ∈ qs, q.Prime) (hD : ∀ q ∈ qs, q < D)
    (hordered : qs.Pairwise (· < ·)) (hD1 : 1 < D) :
    lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) =
      sourceDiscreteEuler S z -
        lowerRosserBoundaryAccum S.nu D (∅ : Finset ℕ) qs := by
  have hfoldAll : ∀ ls : List ℕ, ls.foldr insert ∅ = ls.toFinset := by
    intro ls
    induction ls with
    | nil => simp
    | cons q ls ih => simp [ih]
  have hfold := hfoldAll qs
  have hiter := lowerRosserSetDensitySum_foldr_insert
    S.nu D (∅ : Finset ℕ) qs hprime hD hordered (by simp) (by simp)
  rw [hfold, hcarrier] at hiter
  have hbase : lowerRosserSetDensitySum S.nu D ∅ = 1 := by
    have hrel := lowerRosserSetRelativeDensity_empty S.nu hD1
    simpa [lowerRosserSetRelativeDensity] using hrel
  have hprod : (qs.map (fun q => 1 - S.nu q)).prod =
      sourceDiscreteEuler S z := by
    rw [← List.prod_toFinset (fun q => 1 - S.nu q) hordered.nodup,
      hcarrier]
    rfl
  rw [hbase, hprod, mul_one] at hiter
  exact hiter
end MathlibNt.SieveTheory
end
section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
def Section13HatExponentialDecay (H : Section13HatLayers) : Prop :=
  ∀ sign, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in atTop, |H.T sign s| ≤ C * Real.exp (-s)
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
structure Section13HatSourceContract (H : Section13HatLayers) : Prop
    extends Section13HatContract H 2 where
  t5 : Section13HatExponentialDecay H
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
def Section13FiniteLayerHatUniform (H : Section13HatLayers) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ℕ) (x : ℝ),
    1 ≤ M →
    x ∈ KappaOneModel.parityDomain 2 M →
    x * finiteSourceLayer 1 2 M x ≤
      C * x ^ 2 * H.T (ErrorSign.ofDepth M) x
theorem finiteSourceLayer_le_uniform_mul_hat
    {H : Section13HatLayers}
    (hbridge : Section13FiniteLayerHatUniform H) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ℕ) (x : ℝ),
      1 ≤ M →
      0 < x →
      x ∈ KappaOneModel.parityDomain 2 M →
      finiteSourceLayer 1 2 M x ≤
        C * (x * H.T (ErrorSign.ofDepth M) x) := by
  obtain ⟨C, hC, hmajor⟩ := hbridge
  refine ⟨C, hC, ?_⟩
  intro M x hM hx hxdom
  apply le_of_mul_le_mul_left _ hx
  calc
    x * finiteSourceLayer 1 2 M x ≤
        C * x ^ 2 * H.T (ErrorSign.ofDepth M) x := hmajor M x hM hxdom
    _ = x * (C * (x * H.T (ErrorSign.ofDepth M) x)) := by ring
end MathlibNt.SieveTheory
end
section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open SuzukiFiniteContinuousLayers
private def finiteSourceRecursionIndices (N : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N).filter (fun n => n % 2 = N % 2)
private lemma finiteSourceRecursionIntegrand_eq
    (β : ℝ) (N : ℕ) (t : ℝ) :
    (∑ n ∈ finiteSourceRecursionIndices N,
      suzukiLayer 1 β (n - 1) (t - 1)) =
      finiteSourceLayer 1 β (N - 1) (t - 1) := by
  classical
  unfold finiteSourceRecursionIndices finiteSourceLayer
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun m _ => m + 1)
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    constructor <;> omega
  · intro a ha b hb hab
    omega
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨n - 1, by omega, by omega⟩
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    congr 1
private lemma shifted_predecessor_continuousOn
    {n : ℕ} (hn : 2 ≤ n) {x B : ℝ}
    (hx : 2 + ((n % 2 : ℕ) : ℝ) ≤ x) :
    ContinuousOn (fun t => suzukiLayer 1 2 (n - 1) (t - 1)) (Icc x B) := by
  have hc : ContinuousOn (suzukiLayer 1 2 (n - 1))
      (KappaOneModel.closedDomain 2 (n - 1)) := by
    apply (KappaOneModel.regular (by norm_num : (1 : ℝ) < 2) (n - 1)).continuous.congr
    intro s hs
    exact (KappaOneModel.layer_eq_suzukiLayer 2 (n - 1) s).symm
  apply hc.comp (continuous_id.sub continuous_const).continuousOn
  intro t ht
  rcases ht with ⟨hxt, htB⟩
  unfold KappaOneModel.closedDomain KappaOneModel.eps
  simp only [Set.mem_Ici]
  have hmod : (n - 1) % 2 = 1 - n % 2 := by omega
  rw [hmod]
  have hnmod : n % 2 ≤ 1 := by omega
  have hsumNat : n % 2 + (1 - n % 2) = 1 := by omega
  have hsum : ((n % 2 : ℕ) : ℝ) + ((1 - n % 2 : ℕ) : ℝ) = 1 := by
    exact_mod_cast hsumNat
  change 2 - ((1 - n % 2 : ℕ) : ℝ) ≤ t - 1
  linarith
private lemma shifted_predecessor_zero
    {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 2 + (n : ℝ) ≤ t) :
    suzukiLayer 1 2 (n - 1) (t - 1) = 0 := by
  apply suzukiLayer_eq_zero_of_le
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
  rw [hcast]
  linarith
private lemma suzukiLayerNumerator_eq_sourceRecursion_of_two_le
    (β s : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    suzukiLayerNumerator 1 β n s =
      ∫ t in recursionLower β s n..(β + n),
        suzukiLayer 1 β (n - 1) (t - 1) := by
  exact SuzukiFiniteContinuousLayers.suzukiLayerNumerator_eq_sourceRecursion_of_two_le
    β s hn
private lemma suzukiLayer_finite_tail
    {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : 2 + ((n % 2 : ℕ) : ℝ) ≤ x) :
    IntegrableOn (fun t => suzukiLayer 1 2 (n - 1) (t - 1)) (Ioi x) ∧
      x * suzukiLayer 1 2 n x =
        ∫ t in Ioi x, suzukiLayer 1 2 (n - 1) (t - 1) := by
  let B : ℝ := 2 + (n : ℝ)
  have hcompact := compact_tail_integral
    (shifted_predecessor_continuousOn hn (B := B) hx)
    (fun t ht => shifted_predecessor_zero hn ht)
  refine ⟨hcompact.1, ?_⟩
  have hxpos : 0 < x := by
    have : (0 : ℝ) ≤ ((n % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hlower : recursionLower 2 x n = min x B := by
    unfold recursionLower B sourceEpsilon
    have hepsNat : n % 2 ≤ 1 :=
      Nat.le_of_lt_succ (Nat.mod_lt n (by norm_num : 0 < 2))
    have heps : ((n % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hepsNat
    have hmax : max x (2 + (n % 2 : ℕ)) = x := by
      apply max_eq_left
      linarith
    rw [hmax]
  rw [suzukiLayer_eq_inv_rpow_mul_numerator,
    show x ^ (1 : ℝ) = x by norm_num,
    ← mul_assoc, mul_inv_cancel₀ hxpos.ne', one_mul]
  rw [suzukiLayerNumerator_eq_sourceRecursion_of_two_le 2 x hn, hlower]
  exact hcompact.2.symm
private lemma finiteSourceLayer_eq_recursion_sum
    {N : ℕ} {x : ℝ}
    (hx : 2 + ((N % 2 : ℕ) : ℝ) ≤ x) :
    finiteSourceLayer 1 2 N x =
      ∑ n ∈ finiteSourceRecursionIndices N, suzukiLayer 1 2 n x := by
  classical
  unfold finiteSourceLayer finiteSourceRecursionIndices
  symm
  conv_rhs => rw [← Finset.sum_filter]
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩
  · intro n hn hnsmall
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    have hn1 : n = 1 := by
      have : ¬ 2 ≤ n := by
        intro h2
        apply hnsmall
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨h2, hn.1.2⟩, hn.2⟩
      omega
    subst n
    apply suzukiLayer_eq_zero_of_le
    have hNodd : N % 2 = 1 := by omega
    rw [hNodd] at hx
    norm_num at hx
    norm_num
    linarith
theorem Lemma132FiniteTailIdentity_exactRecursionThreshold :
    ∀ (N : ℕ) (x : ℝ), 2 ≤ N →
      2 + ((N % 2 : ℕ) : ℝ) ≤ x →
      IntegrableOn (fun t => finiteSourceLayer 1 2 (N - 1) (t - 1)) (Ioi x) ∧
      x * finiteSourceLayer 1 2 N x =
        ∫ t in Ioi x, finiteSourceLayer 1 2 (N - 1) (t - 1) := by
  intro N x _hN hx
  let S := finiteSourceRecursionIndices N
  have hterm : ∀ n ∈ S,
      IntegrableOn (fun t => suzukiLayer 1 2 (n - 1) (t - 1)) (Ioi x) ∧
        x * suzukiLayer 1 2 n x =
          ∫ t in Ioi x, suzukiLayer 1 2 (n - 1) (t - 1) := by
    intro n hn
    have hmem := Finset.mem_filter.mp hn
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hmem.1).1
    have hnpar : n % 2 = N % 2 := hmem.2
    apply suzukiLayer_finite_tail hn2
    rw [hnpar]
    exact hx
  have hsumInt : IntegrableOn
      (fun t => ∑ n ∈ S, suzukiLayer 1 2 (n - 1) (t - 1)) (Ioi x) :=
    integrable_finsetSum S (fun n hn => (hterm n hn).1)
  have hfun : (fun t => ∑ n ∈ S, suzukiLayer 1 2 (n - 1) (t - 1)) =
      (fun t => finiteSourceLayer 1 2 (N - 1) (t - 1)) := by
    funext t
    exact finiteSourceRecursionIntegrand_eq 2 N t
  have htargetInt : IntegrableOn
      (fun t => finiteSourceLayer 1 2 (N - 1) (t - 1)) (Ioi x) := by
    rwa [← hfun]
  refine ⟨htargetInt, ?_⟩
  rw [finiteSourceLayer_eq_recursion_sum hx, Finset.mul_sum]
  calc
    (∑ n ∈ S, x * suzukiLayer 1 2 n x) =
        ∑ n ∈ S, ∫ t in Ioi x, suzukiLayer 1 2 (n - 1) (t - 1) := by
          apply Finset.sum_congr rfl
          intro n hn
          exact (hterm n hn).2
    _ = ∫ t in Ioi x, ∑ n ∈ S, suzukiLayer 1 2 (n - 1) (t - 1) := by
          symm
          exact integral_finsetSum S (fun n hn => (hterm n hn).1)
    _ = ∫ t in Ioi x, finiteSourceLayer 1 2 (N - 1) (t - 1) := by
          apply integral_congr_ae
          filter_upwards [] with t
          exact finiteSourceRecursionIntegrand_eq 2 N t
end MathlibNt.SieveTheory
end
section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
noncomputable def lemma132HatTailSlack (H : Section13HatLayers) : ℝ :=
  ∫ t in Ioi (3 : ℝ), H.T .minus (t - 1)
theorem integral_Ioi_hatTailIntegrand_plus_three
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    IntegrableOn (hatTailIntegrand H .plus) (Ioi (3 : ℝ)) ∧
      (∫ t in Ioi (3 : ℝ), hatTailIntegrand H .plus t) =
        weightedHat H .plus 3 := by
  let f : ℝ → ℝ := weightedHat H .plus
  let f' : ℝ → ℝ := fun t => -hatTailIntegrand H .plus t
  have hTcont : ContinuousAt (H.T .plus) 3 :=
    (hH.continuous .plus).continuousAt (isOpen_Ioi.mem_nhds (by norm_num))
  have hcont : ContinuousWithinAt f (Ici (3 : ℝ)) 3 := by
    exact ((continuousAt_id.pow 2).mul hTcont).continuousWithinAt
  have hderiv : ∀ x ∈ Ioi (3 : ℝ), HasDerivAt f (f' x) x := by
    intro x hx
    simpa [f, f', hatTailIntegrand, neg_mul] using
      hH.dde .plus x (by
        have hx' : 3 < x := hx
        norm_num [ErrorSign.epsilon]
        exact hx')
  have hnonpos : ∀ x ∈ Ioi (3 : ℝ), f' x ≤ 0 := by
    intro x hx
    have hx' : 3 < x := hx
    dsimp only [f', hatTailIntegrand]
    exact neg_nonpos.mpr (mul_nonneg (by linarith [hx'] : 0 ≤ x)
      (hH.positive .minus (x - 1) (by linarith [hx'])).le)
  have hi : IntegrableOn f' (Ioi (3 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonpos hcont hderiv hnonpos
      (by simpa only [f] using hH.weighted_tendsto_zero .plus)
  have htail : IntegrableOn (hatTailIntegrand H .plus) (Ioi (3 : ℝ)) := by
    have hineg := hi.neg
    change IntegrableOn (fun t => -f' t) (Ioi (3 : ℝ)) at hineg
    exact hineg.congr (ae_of_all _ fun t => by simp [f', hatTailIntegrand])
  refine ⟨htail, ?_⟩
  have h := integral_Ioi_of_hasDerivAt_of_nonpos hcont hderiv hnonpos
    (by simpa only [f] using hH.weighted_tendsto_zero .plus)
  simpa only [f', MeasureTheory.integral_neg, zero_sub, neg_inj] using h
theorem integrableOn_lemma132HatTailSlack
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    IntegrableOn (fun t => H.T .minus (t - 1)) (Ioi (3 : ℝ)) := by
  have htail := (integral_Ioi_hatTailIntegrand_plus_three hH).1
  apply htail.mono'
  · apply ContinuousOn.aestronglyMeasurable
    · apply (hH.continuous .minus).comp
        (continuousOn_id.sub continuousOn_const)
      intro t ht
      have ht' : 3 < t := ht
      change 0 < t - 1
      linarith [ht']
    · exact measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 3 < t := ht
    have hpos : 0 < H.T .minus (t - 1) :=
      hH.positive .minus (t - 1) (by linarith [ht'])
    rw [Real.norm_eq_abs, abs_of_pos hpos]
    dsimp only [hatTailIntegrand, ErrorSign.opposite]
    nlinarith [ht']
theorem lemma132HatTailSlack_pos
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    0 < lemma132HatTailSlack H := by
  let u : ℝ → ℝ := fun t => H.T .minus (t - 1)
  have hu := integrableOn_lemma132HatTailSlack hH
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (3 : ℝ))] u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 3 < t := ht
    exact (hH.positive .minus (t - 1) (by linarith [ht'])).le
  rw [lemma132HatTailSlack]
  apply (integral_pos_iff_support_of_nonneg_ae hnonneg hu).2
  have hsubset : Ioc (3 : ℝ) 4 ⊆ Function.support u := by
    intro t ht
    exact ne_of_gt (hH.positive .minus (t - 1) (by linarith [ht.1]))
  calc
    0 < (volume.restrict (Ioi (3 : ℝ))) (Ioc 3 4) := by
      rw [Measure.restrict_apply measurableSet_Ioc]
      simp only [Ioc_inter_Ioi, max_eq_left (by norm_num : (3 : ℝ) ≤ 3)]
      rw [Real.volume_Ioc]
      norm_num
    _ ≤ (volume.restrict (Ioi (3 : ℝ))) (Function.support u) :=
      measure_mono hsubset
theorem lemma132_weightedHat_plus_three_endpoint_slack
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    IntegrableOn (fun t => (t - 1) * H.T .minus (t - 1)) (Ioi (3 : ℝ)) ∧
      (∫ t in Ioi (3 : ℝ), (t - 1) * H.T .minus (t - 1)) =
        weightedHat H .plus 3 - lemma132HatTailSlack H ∧
      weightedHat H .plus 3 - lemma132HatTailSlack H =
        1 - lemma132HatTailSlack H := by
  let u : ℝ → ℝ := fun t => H.T .minus (t - 1)
  let v : ℝ → ℝ := fun t => (t - 1) * H.T .minus (t - 1)
  have htail := integral_Ioi_hatTailIntegrand_plus_three hH
  have hu : IntegrableOn u (Ioi (3 : ℝ)) := integrableOn_lemma132HatTailSlack hH
  have hv : IntegrableOn v (Ioi (3 : ℝ)) := by
    have hd := htail.1.sub hu
    exact hd.congr (ae_of_all _ fun t => by
      dsimp [v, u, hatTailIntegrand, ErrorSign.opposite]
      ring)
  refine ⟨hv, ?_, ?_⟩
  · have hadd := MeasureTheory.integral_add hv hu
    have hpoint : (fun t => v t + u t) = hatTailIntegrand H .plus := by
      funext t
      dsimp [v, u, hatTailIntegrand, ErrorSign.opposite]
      ring
    rw [hpoint] at hadd
    rw [lemma132HatTailSlack]
    dsimp only [v, u] at hadd ⊢
    linarith [htail.2]
  · have hinit := hH.initial_plus 3 (by norm_num) (by norm_num)
    have hval : weightedHat H .plus 3 = 1 := by
      norm_num at hinit ⊢
      exact hinit
    rw [hval]
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open SuzukiFiniteContinuousLayers
private lemma suzukiLayerNumerator_eq_sourceRecursion_of_two_le_m2
    (β s : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    suzukiLayerNumerator 1 β n s =
      ∫ t in recursionLower β s n..(β + n),
        suzukiLayer 1 β (n - 1) (t - 1) := by
  exact SuzukiFiniteContinuousLayers.suzukiLayerNumerator_eq_sourceRecursion_of_two_le
    β s hn
private lemma weighted_suzukiLayer_odd_lowStrip
    {n : ℕ} (hn : 3 ≤ n) (hodd : n % 2 = 1)
    {x : ℝ} (hx0 : 0 < x) (hx3 : x ≤ 3) :
    x * suzukiLayer 1 2 n x = 3 * suzukiLayer 1 2 n 3 := by
  have hlowerx : recursionLower 2 x n = 3 := by
    unfold recursionLower sourceEpsilon
    rw [hodd]
    norm_num
    rw [max_eq_right hx3]
    apply min_eq_left
    have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlower3 : recursionLower 2 3 n = 3 := by
    unfold recursionLower sourceEpsilon
    rw [hodd]
    norm_num
    have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hnum : suzukiLayerNumerator 1 2 n x =
      suzukiLayerNumerator 1 2 n 3 := by
    rw [suzukiLayerNumerator_eq_sourceRecursion_of_two_le_m2 2 x (by omega),
      suzukiLayerNumerator_eq_sourceRecursion_of_two_le_m2 2 3 (by omega),
      hlowerx, hlower3]
  rw [suzukiLayer_eq_inv_rpow_mul_numerator,
    suzukiLayer_eq_inv_rpow_mul_numerator,
    show x ^ (1 : ℝ) = x by norm_num,
    show (3 : ℝ) ^ (1 : ℝ) = 3 by norm_num,
    ← mul_assoc, mul_inv_cancel₀ hx0.ne', one_mul,
    ← mul_assoc]
  norm_num [hnum]
private lemma weighted_suzukiLayer_one_lowStrip
    {x : ℝ} (hx0 : 0 < x) (hx3 : x ≤ 3) :
    x * suzukiLayer 1 2 1 x = 3 - x := by
  rw [suzukiLayer_one]
  norm_num [baseLower, min_eq_left hx3, dPowDensity]
  field_simp
theorem finiteSourceLayer_odd_lowStrip_exact
    (N : ℕ) (x : ℝ) (hN : 3 ≤ N) (hodd : N % 2 = 1)
    (hx1 : 1 < x) (hx3 : x ≤ 3) :
    x * finiteSourceLayer 1 2 N x =
      (3 - x) + 3 * finiteSourceLayer 1 2 N 3 := by
  classical
  have hx0 : 0 < x := by linarith
  have hbase := weighted_suzukiLayer_one_lowStrip hx0 hx3
  let S : Finset ℕ := Finset.Icc 1 N
  have hmem : 1 ∈ S := by
    simp [S]
    omega
  have hpoint : ∀ n ∈ S,
      x * (if n % 2 = N % 2 then suzukiLayer 1 2 n x else 0) =
        (if n = 1 then 3 - x else 0) +
          3 * (if n % 2 = N % 2 then suzukiLayer 1 2 n 3 else 0) := by
    intro n hn
    by_cases hn1 : n = 1
    · subst n
      have hz : suzukiLayer 1 2 1 3 = 0 := by
        apply suzukiLayer_eq_zero_of_le
        norm_num
      simp only [Nat.one_mod, hodd, if_true, hz, mul_zero, add_zero]
      exact hbase
    · by_cases hnpar : n % 2 = N % 2
      · have hnodd : n % 2 = 1 := by omega
        have hnIcc : n ∈ Finset.Icc 1 N := hn
        have hn3 : 3 ≤ n := by
          have hn_ge_one : 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
          omega
        simp only [hn1, if_false, zero_add, hnpar, if_true]
        exact weighted_suzukiLayer_odd_lowStrip hn3 hnodd hx0 hx3
      · simp [hn1, hnpar]
  have hfirst : (∑ n ∈ S, if n = 1 then (3 - x) else 0) = 3 - x := by
    simp [hmem]
  unfold finiteSourceLayer
  change x * (∑ n ∈ S,
      if n % 2 = N % 2 then suzukiLayer 1 2 n x else 0) =
    (3 - x) + 3 * (∑ n ∈ S,
      if n % 2 = N % 2 then suzukiLayer 1 2 n 3 else 0)
  rw [Finset.mul_sum]
  calc
    (∑ n ∈ S,
        x * (if n % 2 = N % 2 then suzukiLayer 1 2 n x else 0)) =
        ∑ n ∈ S, ((if n = 1 then 3 - x else 0) +
          3 * (if n % 2 = N % 2 then suzukiLayer 1 2 n 3 else 0)) := by
      apply Finset.sum_congr rfl
      exact hpoint
    _ = (∑ n ∈ S, if n = 1 then 3 - x else 0) +
        ∑ n ∈ S, 3 * (if n % 2 = N % 2 then suzukiLayer 1 2 n 3 else 0) := by
      rw [Finset.sum_add_distrib]
    _ = (3 - x) + 3 * (∑ n ∈ S,
        if n % 2 = N % 2 then suzukiLayer 1 2 n 3 else 0) := by
      rw [hfirst, Finset.mul_sum]
end MathlibNt.SieveTheory
end
section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
private lemma finiteSourceLayer_one_eq_suzukiLayer_one (x : ℝ) :
    finiteSourceLayer 1 2 1 x = suzukiLayer 1 2 1 x := by
  simp [finiteSourceLayer]
private lemma weighted_finiteSourceLayer_one_of_le_three
    {x : ℝ} (hx0 : 0 < x) (hx3 : x ≤ 3) :
    x * finiteSourceLayer 1 2 1 x = 3 - x := by
  rw [finiteSourceLayer_one_eq_suzukiLayer_one]
  rw [suzukiLayer_one]
  norm_num [baseLower, min_eq_left hx3, dPowDensity]
  field_simp
theorem lemma132_base_one_direct_two
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∀ x : ℝ, x ∈ KappaOneModel.parityDomain 2 1 →
      x * finiteSourceLayer 1 2 1 x ≤
        2 * x ^ 2 * H.T (ErrorSign.ofDepth 1) x := by
  intro x hxdom
  have hx1 : 1 < x := by
    norm_num [KappaOneModel.parityDomain] at hxdom ⊢
    exact hxdom
  have hx0 : 0 < x := by linarith
  by_cases hx3 : x ≤ 3
  · have hfinite := weighted_finiteSourceLayer_one_of_le_three hx0 hx3
    have hhat : x ^ 2 * H.T (ErrorSign.ofDepth 1) x = 1 := by
      have hi := hH.initial_plus x hx0 (by norm_num; exact hx3)
      norm_num [weightedHat] at hi ⊢
      exact hi
    rw [hfinite]
    calc
      3 - x ≤ 2 * 1 := by linarith
      _ = 2 * (x ^ 2 * H.T (ErrorSign.ofDepth 1) x) :=
        congrArg (fun z : ℝ => 2 * z) hhat.symm
      _ = 2 * x ^ 2 * H.T (ErrorSign.ofDepth 1) x := by ring
  · have h3x : 3 ≤ x := le_of_not_ge hx3
    have hzero : finiteSourceLayer 1 2 1 x = 0 :=
      finiteSourceLayer_eq_zero_of_le 2 1 (by norm_num; exact h3x)
    rw [hzero, mul_zero]
    have hT0 : 0 ≤ H.T (ErrorSign.ofDepth 1) x :=
      (hH.positive _ x hx0).le
    positivity
end MathlibNt.SieveTheory
end
section
open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
private lemma pred_parityDomain_of_exact_threshold
    (N : ℕ) {x t : ℝ}
    (hN : 2 ≤ N) (hx : 2 + ((N % 2 : ℕ) : ℝ) ≤ x) (ht : t ∈ Ioi x) :
    t - 1 ∈ KappaOneModel.parityDomain 2 (N - 1) := by
  change x < t at ht
  have hflip : (N - 1) % 2 = 1 - N % 2 := by omega
  have hmod : N % 2 = 0 ∨ N % 2 = 1 := by omega
  rcases hmod with hmod | hmod
  · rw [hmod] at hx
    norm_num at hx
    unfold KappaOneModel.parityDomain
    rw [hflip, hmod]
    norm_num
    linarith
  · rw [hmod] at hx
    norm_num at hx
    unfold KappaOneModel.parityDomain
    rw [hflip, hmod]
    norm_num
    linarith
private lemma integral_Ioi_hatTailIntegrand_minus_two
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    IntegrableOn (hatTailIntegrand H .minus) (Ioi (2 : ℝ)) ∧
      (∫ t in Ioi (2 : ℝ), hatTailIntegrand H .minus t) =
        weightedHat H .minus 2 := by
  let f : ℝ → ℝ := weightedHat H .minus
  let f' : ℝ → ℝ := fun t => -hatTailIntegrand H .minus t
  have hTcont : ContinuousAt (H.T .minus) 2 :=
    (hH.continuous .minus).continuousAt (isOpen_Ioi.mem_nhds (by norm_num))
  have hcont : ContinuousWithinAt f (Ici (2 : ℝ)) 2 := by
    exact ((continuousAt_id.pow 2).mul hTcont).continuousWithinAt
  have hderiv : ∀ x ∈ Ioi (2 : ℝ), HasDerivAt f (f' x) x := by
    intro x hx
    simpa [f, f', hatTailIntegrand, neg_mul] using
      hH.dde .minus x (by
        have hx' : 2 < x := hx
        norm_num [ErrorSign.epsilon]
        exact hx')
  have hnonpos : ∀ x ∈ Ioi (2 : ℝ), f' x ≤ 0 := by
    intro x hx
    have hx' : 2 < x := hx
    dsimp only [f', hatTailIntegrand]
    exact neg_nonpos.mpr (mul_nonneg (by linarith [hx'] : 0 ≤ x)
      (hH.positive .plus (x - 1) (by linarith [hx'])).le)
  have hi : IntegrableOn f' (Ioi (2 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonpos hcont hderiv hnonpos
      (by simpa only [f] using hH.weighted_tendsto_zero .minus)
  have htail : IntegrableOn (hatTailIntegrand H .minus) (Ioi (2 : ℝ)) := by
    have hineg := hi.neg
    change IntegrableOn (fun t => -f' t) (Ioi (2 : ℝ)) at hineg
    exact hineg.congr (ae_of_all _ fun t => by simp [f', hatTailIntegrand])
  refine ⟨htail, ?_⟩
  have h := integral_Ioi_of_hasDerivAt_of_nonpos hcont hderiv hnonpos
    (by simpa only [f] using hH.weighted_tendsto_zero .minus)
  simpa only [f', MeasureTheory.integral_neg, zero_sub, neg_inj] using h
private lemma shiftedHatTail_le_weightedHat
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    (N : ℕ) (x : ℝ) (_hN : 2 ≤ N)
    (hx : 2 + ((N % 2 : ℕ) : ℝ) ≤ x) :
    IntegrableOn
        (fun t => (t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1))
        (Ioi x) ∧
      (∫ t in Ioi x,
          (t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1)) ≤
        weightedHat H (ErrorSign.ofDepth N) x := by
  have hx2 : 2 ≤ x := by
    have hmod0 : (0 : ℝ) ≤ ((N % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hshift_meas : AEStronglyMeasurable
      (fun t => (t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1))
      (volume.restrict (Ioi x)) := by
    apply ContinuousOn.aestronglyMeasurable
    · apply (continuousOn_id.sub continuousOn_const).mul
      apply (hH.continuous (ErrorSign.ofDepth N).opposite).comp
        (continuousOn_id.sub continuousOn_const)
      intro t ht
      change x < t at ht
      change 0 < t - 1
      linarith
    · exact measurableSet_Ioi
  have norm_bound : ∀ᵐ t ∂(volume.restrict (Ioi x)),
      ‖(t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1)‖ ≤
        hatTailIntegrand H (ErrorSign.ofDepth N) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hxt : x < t := ht
    have hT0 : 0 ≤ H.T (ErrorSign.ofDepth N).opposite (t - 1) :=
      (hH.positive _ _ (by linarith)).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) hT0)]
    dsimp only [hatTailIntegrand]
    exact mul_le_mul_of_nonneg_right (by linarith) hT0
  have point_bound : ∀ᵐ t ∂(volume.restrict (Ioi x)),
      (t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1) ≤
        hatTailIntegrand H (ErrorSign.ofDepth N) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hxt : x < t := ht
    have hT0 : 0 ≤ H.T (ErrorSign.ofDepth N).opposite (t - 1) :=
      (hH.positive _ _ (by linarith)).le
    dsimp only [hatTailIntegrand]
    exact mul_le_mul_of_nonneg_right (by linarith) hT0
  rcases Nat.even_or_odd N with hEven | hOdd
  · have hsign : ErrorSign.ofDepth N = .minus := ErrorSign.ofDepth_of_even hEven
    by_cases hxeq : x = 2
    · subst x
      rw [hsign]
      rcases integral_Ioi_hatTailIntegrand_minus_two hH with ⟨hHatInt, hHatEq⟩
      have hShiftInt : IntegrableOn
          (fun t => (t - 1) * H.T .plus (t - 1)) (Ioi (2 : ℝ)) := by
        apply hHatInt.mono'
        · simpa [hsign, ErrorSign.opposite] using hshift_meas
        · simpa [hsign, ErrorSign.opposite] using norm_bound
      refine ⟨hShiftInt, ?_⟩
      calc
        (∫ t in Ioi (2 : ℝ), (t - 1) * H.T .plus (t - 1)) ≤
            ∫ t in Ioi (2 : ℝ), hatTailIntegrand H .minus t :=
          MeasureTheory.integral_mono_ae hShiftInt hHatInt (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            have hT0 : 0 ≤ H.T .plus (t - 1) :=
              (hH.positive _ _ (by linarith [show (2 : ℝ) < t from ht])).le
            dsimp only [hatTailIntegrand, ErrorSign.opposite]
            exact mul_le_mul_of_nonneg_right
              (by linarith [show (2 : ℝ) < t from ht]) hT0)
        _ = weightedHat H .minus 2 := hHatEq
    · have hxgt : 2 < x := lt_of_le_of_ne hx2 (Ne.symm hxeq)
      have htailCond : 2 + (ErrorSign.ofDepth N).epsilon < x := by
        rw [hsign]
        norm_num [ErrorSign.epsilon]
        exact hxgt
      have hHatInt := integrableOn_hatTailIntegrand_Ioi
        hH.toSection13HatContract (ErrorSign.ofDepth N) htailCond
      have hShiftInt := hHatInt.mono' hshift_meas norm_bound
      refine ⟨hShiftInt, ?_⟩
      calc
        (∫ t in Ioi x,
            (t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1)) ≤
            ∫ t in Ioi x, hatTailIntegrand H (ErrorSign.ofDepth N) t :=
          MeasureTheory.integral_mono_ae hShiftInt hHatInt point_bound
        _ = weightedHat H (ErrorSign.ofDepth N) x :=
          integral_Ioi_hatTailIntegrand hH.toSection13HatContract _ htailCond
  · have hmod : N % 2 = 1 := Nat.odd_iff.mp hOdd
    have hsign : ErrorSign.ofDepth N = .plus := ErrorSign.ofDepth_of_odd hOdd
    rw [hmod] at hx
    norm_num at hx
    by_cases hx3 : x = 3
    · subst x
      rw [hsign]
      rcases lemma132_weightedHat_plus_three_endpoint_slack hH with ⟨hInt, hEq, _⟩
      refine ⟨by simpa only [ErrorSign.opposite] using hInt, ?_⟩
      change (∫ t in Ioi (3 : ℝ), (t - 1) * H.T .minus (t - 1)) ≤
        weightedHat H .plus 3
      rw [hEq]
      exact sub_le_self _ (lemma132HatTailSlack_pos hH).le
    · have hxgt : 3 < x := lt_of_le_of_ne hx (Ne.symm hx3)
      have htailCond : 2 + (ErrorSign.ofDepth N).epsilon < x := by
        rw [hsign]
        norm_num [ErrorSign.epsilon]
        exact hxgt
      have hHatInt := integrableOn_hatTailIntegrand_Ioi
        hH.toSection13HatContract (ErrorSign.ofDepth N) htailCond
      have hShiftInt := hHatInt.mono' hshift_meas norm_bound
      refine ⟨hShiftInt, ?_⟩
      calc
        (∫ t in Ioi x,
            (t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1)) ≤
            ∫ t in Ioi x, hatTailIntegrand H (ErrorSign.ofDepth N) t :=
          MeasureTheory.integral_mono_ae hShiftInt hHatInt point_bound
        _ = weightedHat H (ErrorSign.ofDepth N) x :=
          integral_Ioi_hatTailIntegrand hH.toSection13HatContract _ htailCond
theorem lemma132_finiteLayerHatUniform_slack
    {H : Section13HatLayers}
    (hH : Section13HatSourceContract H) :
    Section13FiniteLayerHatUniform H := by
  let δ : ℝ := lemma132HatTailSlack H
  let C : ℝ := max 2 (2 / δ)
  have hδ : 0 < δ := lemma132HatTailSlack_pos hH
  have hC2 : 2 ≤ C := le_max_left _ _
  have hC1 : 1 ≤ C := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hCδ : 2 ≤ C * δ := by
    calc
      2 = (2 / δ) * δ := by field_simp
      _ ≤ C * δ := mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le
  refine ⟨C, hC1, ?_⟩
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
      intro x hN hxdom
      by_cases hN1 : N = 1
      · subst N
        have hbase := lemma132_base_one_direct_two hH x hxdom
        have hx1 : 1 < x := by
          change 2 - 1 < x at hxdom
          norm_num at hxdom
          exact hxdom
        have hweight0 : 0 ≤ x ^ 2 * H.T (ErrorSign.ofDepth 1) x :=
          mul_nonneg (sq_nonneg x) (hH.positive _ x (by linarith)).le
        calc
          x * finiteSourceLayer 1 2 1 x ≤
              2 * (x ^ 2 * H.T (ErrorSign.ofDepth 1) x) := by
                simpa only [mul_assoc] using hbase
          _ ≤ C * (x ^ 2 * H.T (ErrorSign.ofDepth 1) x) :=
            mul_le_mul_of_nonneg_right hC2 hweight0
          _ = C * x ^ 2 * H.T (ErrorSign.ofDepth 1) x := by ring
      · have hN2 : 2 ≤ N := by omega
        have hpred : 1 ≤ N - 1 := by omega
        have hsignPred : ErrorSign.ofDepth (N - 1) =
            (ErrorSign.ofDepth N).opposite :=
          ErrorSign.ofDepth_pred_eq_opposite (by omega)
        have predecessor_bound (y : ℝ)
            (hy : 2 + ((N % 2 : ℕ) : ℝ) ≤ y) :
            ∀ t ∈ Ioi y,
              finiteSourceLayer 1 2 (N - 1) (t - 1) ≤
                C * ((t - 1) *
                  H.T (ErrorSign.ofDepth N).opposite (t - 1)) := by
          intro t ht
          have htdom := pred_parityDomain_of_exact_threshold N hN2 hy ht
          have hIH := ih (N - 1) (by omega) (t - 1) hpred htdom
          rw [hsignPred] at hIH
          have ht1 : 0 < t - 1 := by
            have hmod0 : (0 : ℝ) ≤ ((N % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
            change y < t at ht
            linarith
          apply le_of_mul_le_mul_left _ ht1
          calc
            (t - 1) * finiteSourceLayer 1 2 (N - 1) (t - 1) ≤
                C * (t - 1) ^ 2 *
                  H.T (ErrorSign.ofDepth N).opposite (t - 1) := hIH
            _ = (t - 1) *
                (C * ((t - 1) *
                  H.T (ErrorSign.ofDepth N).opposite (t - 1))) := by ring
        have high_bound : ∀ y : ℝ,
            2 + ((N % 2 : ℕ) : ℝ) ≤ y →
            y * finiteSourceLayer 1 2 N y ≤
              C * y ^ 2 * H.T (ErrorSign.ofDepth N) y := by
          intro y hy
          rcases Lemma132FiniteTailIdentity_exactRecursionThreshold N y hN2 hy with
            ⟨hFinInt, hFinTail⟩
          rcases shiftedHatTail_le_weightedHat hH N y hN2 hy with
            ⟨hShiftInt, hShiftTail⟩
          have hpoint := predecessor_bound y hy
          have hIntegral :
              (∫ t in Ioi y, finiteSourceLayer 1 2 (N - 1) (t - 1)) ≤
                ∫ t in Ioi y,
                  C * ((t - 1) *
                    H.T (ErrorSign.ofDepth N).opposite (t - 1)) := by
            apply MeasureTheory.integral_mono_ae hFinInt (hShiftInt.const_mul C)
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            exact hpoint t ht
          rw [MeasureTheory.integral_const_mul] at hIntegral
          calc
            y * finiteSourceLayer 1 2 N y =
                ∫ t in Ioi y, finiteSourceLayer 1 2 (N - 1) (t - 1) := hFinTail
            _ ≤ C * (∫ t in Ioi y,
                  (t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1)) := hIntegral
            _ ≤ C * weightedHat H (ErrorSign.ofDepth N) y := by
              exact mul_le_mul_of_nonneg_left hShiftTail hC0
            _ = C * y ^ 2 * H.T (ErrorSign.ofDepth N) y := by
              rw [weightedHat]
              ring
        rcases Nat.even_or_odd N with hEven | hOdd
        · have hmod : N % 2 = 0 := Nat.even_iff.mp hEven
          apply high_bound x
          unfold KappaOneModel.parityDomain at hxdom
          rw [hmod] at hxdom ⊢
          norm_num at hxdom ⊢
          exact hxdom
        · have hmod : N % 2 = 1 := Nat.odd_iff.mp hOdd
          by_cases hx3 : x ≤ 3
          · have hx1 : 1 < x := by
              unfold KappaOneModel.parityDomain at hxdom
              rw [hmod] at hxdom
              norm_num at hxdom
              exact hxdom
            have hsource := finiteSourceLayer_odd_lowStrip_exact
              N x (by omega) hmod hx1 hx3
            rcases Lemma132FiniteTailIdentity_exactRecursionThreshold N 3 hN2
                (by rw [hmod]; norm_num) with ⟨hFinInt3, hFinTail3⟩
            rcases lemma132_weightedHat_plus_three_endpoint_slack hH with
              ⟨hShiftInt3, hShiftEq3, hWeightEq3⟩
            have hpoint3 := predecessor_bound 3 (by rw [hmod]; norm_num)
            have hIntegral3 :
                (∫ t in Ioi (3 : ℝ), finiteSourceLayer 1 2 (N - 1) (t - 1)) ≤
                  ∫ t in Ioi (3 : ℝ),
                    C * ((t - 1) * H.T .minus (t - 1)) := by
              apply MeasureTheory.integral_mono_ae hFinInt3
                (hShiftInt3.const_mul C)
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              simpa [ErrorSign.ofDepth_of_odd hOdd, ErrorSign.opposite] using hpoint3 t ht
            rw [MeasureTheory.integral_const_mul, hShiftEq3, hWeightEq3] at hIntegral3
            have hAtThreeSlack :
                3 * finiteSourceLayer 1 2 N 3 ≤ C * (1 - δ) := by
              rw [hFinTail3]
              simpa [δ] using hIntegral3
            have hsign : ErrorSign.ofDepth N = .plus :=
              ErrorSign.ofDepth_of_odd hOdd
            have hhatx := hH.initial_plus x (by linarith) (by norm_num; exact hx3)
            have hweightedx : x ^ 2 * H.T .plus x = 1 := by
              norm_num [weightedHat] at hhatx ⊢
              exact hhatx
            calc
              x * finiteSourceLayer 1 2 N x =
                  (3 - x) + 3 * finiteSourceLayer 1 2 N 3 := hsource
              _ ≤ (3 - x) + C * (1 - δ) := add_le_add (le_refl _) hAtThreeSlack
              _ ≤ 2 + C * (1 - δ) := by linarith
              _ ≤ C := by nlinarith
              _ = C * (x ^ 2 * H.T .plus x) := by rw [hweightedx, mul_one]
              _ = C * x ^ 2 * H.T (ErrorSign.ofDepth N) x := by rw [hsign]; ring
          · apply high_bound x
            rw [hmod]
            norm_num
            exact le_of_not_ge hx3
end MathlibNt.SieveTheory
end
section
open scoped Classical BigOperators Interval
open Finset MeasureTheory Set
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem lowerRosserSetDensitySum_eq_euler_sub_suzukiActualT_all_supported
    (S : BoundingSieve) {D z : ℕ} (hD1 : 1 < D) (hzD : z ≤ D) :
    lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) =
      sourceDiscreteEuler S z -
        suzukiActualT S (2 * ((suzukiSupportedBelow S z).card + 1)) D z := by
  let qs := suzukiSupportedBelowList S z
  have hcarrier : qs.toFinset = suzukiSupportedBelow S z := by
    exact suzukiSupportedBelowList_toFinset S z
  have hprime : ∀ q ∈ qs, q.Prime := by
    intro q hq
    have hq' : q ∈ suzukiSupportedBelow S z := by
      rw [← hcarrier]
      exact List.mem_toFinset.mpr hq
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq').1
  have hqD : ∀ q ∈ qs, q < D := by
    intro q hq
    have hq' : q ∈ suzukiSupportedBelow S z := by
      rw [← hcarrier]
      exact List.mem_toFinset.mpr hq
    exact (Finset.mem_filter.mp hq').2.trans_le hzD
  have hordered : qs.Pairwise (· < ·) := by
    exact (Finset.sortedLT_sort (suzukiSupportedBelow S z)).pairwise
  rw [lowerRosserSetDensitySum_eq_euler_sub_boundaryAccum S qs hcarrier
    hprime hqD hordered hD1]
  rw [← suzukiActualT_all_supported_depths_eq_lowerRosserBoundaryAccum
    S D z hzD]
end MathlibNt.SieveTheory
end
section
namespace MathlibNt.SieveTheory
open Filter Topology MeasureTheory intervalIntegral Set
open scoped Interval
noncomputable section
noncomputable def suzukiEinKernel : ℝ → ℝ :=
  Function.update (fun x : ℝ => (1 - Real.exp (-x)) / x) 0 1
@[simp]
theorem suzukiEinKernel_zero : suzukiEinKernel 0 = 1 := by
  simp [suzukiEinKernel]
theorem suzukiEinKernel_of_ne {x : ℝ} (hx : x ≠ 0) :
    suzukiEinKernel x = (1 - Real.exp (-x)) / x := by
  simp [suzukiEinKernel, hx]
theorem continuous_suzukiEinKernel : Continuous suzukiEinKernel := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have hderiv : HasDerivAt (fun y : ℝ => 1 - Real.exp (-y)) 1 0 := by
      simpa using ((hasDerivAt_neg' (0 : ℝ)).exp.const_sub 1)
    simpa [suzukiEinKernel] using hderiv.continuousAt_div
  · rw [suzukiEinKernel, continuousAt_update_of_ne hx]
    fun_prop
noncomputable def suzukiEin (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, suzukiEinKernel t
noncomputable def suzukiStandardUpperAdjoint (s : ℝ) : ℝ :=
  ∫ x : ℝ in Ioi 0, Real.exp (-s * x - suzukiEin x)
theorem mul_suzukiEinKernel {x : ℝ} (hx : x ≠ 0) :
    x * suzukiEinKernel x = 1 - Real.exp (-x) := by
  rw [suzukiEinKernel_of_ne hx]
  field_simp
theorem mul_suzukiEinKernel_all (x : ℝ) :
    x * suzukiEinKernel x = 1 - Real.exp (-x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact mul_suzukiEinKernel hx
theorem suzukiEinKernel_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ suzukiEinKernel x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  rw [suzukiEinKernel_of_ne hx0]
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) hx
theorem suzukiEin_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ suzukiEin x := by
  unfold suzukiEin
  apply intervalIntegral.integral_nonneg hx
  intro t ht
  exact suzukiEinKernel_nonneg ht.1
theorem hasDerivAt_suzukiEin
    {x : ℝ} :
    HasDerivAt suzukiEin (suzukiEinKernel x) x := by
  unfold suzukiEin
  exact intervalIntegral.integral_hasDerivAt_right
    (continuous_suzukiEinKernel.intervalIntegrable 0 x)
    (continuous_suzukiEinKernel.stronglyMeasurableAtFilter
      (μ := volume) (l := 𝓝 x)) continuous_suzukiEinKernel.continuousAt
theorem continuous_suzukiEin : Continuous suzukiEin := by
  rw [continuous_iff_continuousAt]
  exact fun x => (hasDerivAt_suzukiEin (x := x)).continuousAt
theorem integrableOn_standardUpperAdjoint_integrand {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => Real.exp (-s * x - suzukiEin x)) (Ioi 0) := by
  have hbase : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ioi 0) :=
    integrableOn_exp_neg_Ioi 0
  have hscale : IntegrableOn (fun x : ℝ => Real.exp (-(s * x))) (Ioi 0) := by
    exact (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ => Real.exp (-u)) 0 hs).mpr (by simpa using hbase)
  apply MeasureTheory.Integrable.mono hscale
  · have hlinear : Continuous (fun x : ℝ => -s * x) :=
      continuous_const.mul continuous_id
    have hcont : Continuous (fun x : ℝ =>
        Real.exp (-s * x - suzukiEin x)) :=
      Real.continuous_exp.comp (hlinear.sub continuous_suzukiEin)
    exact hcont.aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hEin := suzukiEin_nonneg (le_of_lt hx)
    linarith
theorem hasDerivAt_mul_exp_neg_suzukiEin
    (x : ℝ) :
    HasDerivAt (fun y : ℝ => y * Real.exp (-suzukiEin y))
      (Real.exp (-x - suzukiEin x)) x := by
  have hEin := hasDerivAt_suzukiEin (x := x)
  have hneg : HasDerivAt (fun y : ℝ => Real.exp (-suzukiEin y))
      (Real.exp (-suzukiEin x) * -suzukiEinKernel x) x := by
    simpa only [Pi.neg_apply] using hEin.neg.exp
  have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
  have hprod := hid.mul hneg
  have heq :
      1 * Real.exp (-suzukiEin x) +
          x * (Real.exp (-suzukiEin x) * -suzukiEinKernel x) =
        Real.exp (-x - suzukiEin x) := by
    rw [show x * (Real.exp (-suzukiEin x) * -suzukiEinKernel x) =
      Real.exp (-suzukiEin x) * -(x * suzukiEinKernel x) by ring,
      mul_suzukiEinKernel_all x]
    rw [show 1 * Real.exp (-suzukiEin x) +
        Real.exp (-suzukiEin x) * -(1 - Real.exp (-x)) =
      Real.exp (-suzukiEin x) * Real.exp (-x) by ring,
      ← Real.exp_add]
    congr 1; ring
  exact hprod.congr_deriv heq
theorem integral_exp_neg_sub_suzukiEin_zero_to (R : ℝ) :
    (∫ x in (0 : ℝ)..R, Real.exp (-x - suzukiEin x)) =
      R * Real.exp (-suzukiEin R) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_mul_exp_neg_suzukiEin x)]
  · simp [suzukiEin]
  · exact (Real.continuous_exp.comp
      ((continuous_neg.sub continuous_suzukiEin))).intervalIntegrable 0 R
def SuzukiEinEulerTailAsymptotic : Prop :=
  Tendsto (fun x : ℝ => x * Real.exp (-suzukiEin x)) atTop
    (nhds (Real.exp (-Real.eulerMascheroniConstant)))
theorem suzukiStandardUpperAdjoint_one_eq_exp_neg_eulerMascheroni
    (htail : SuzukiEinEulerTailAsymptotic) :
    suzukiStandardUpperAdjoint 1 =
      Real.exp (-Real.eulerMascheroniConstant) := by
  let f : ℝ → ℝ := fun x => Real.exp (-x - suzukiEin x)
  have hunion : (⋃ n : ℕ, Ioc (0 : ℝ) (n : ℝ)) = Ioi 0 := by
    ext x
    constructor
    · simp only [mem_iUnion, mem_Ioc, mem_Ioi]
      rintro ⟨n, hx, _⟩
      exact hx
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt x
      simp only [mem_iUnion, mem_Ioc]
      exact ⟨n, hx, hn.le⟩
  have hmono : Monotone (fun n : ℕ => Ioc (0 : ℝ) (n : ℝ)) := by
    intro m n hmn x hx
    exact ⟨hx.1, hx.2.trans (by exact_mod_cast hmn)⟩
  have hint : IntegrableOn f (Ioi 0) := by
    simpa [f] using
      (integrableOn_standardUpperAdjoint_integrand (s := (1 : ℝ)) zero_lt_one)
  have hlimIntegral : Tendsto
      (fun n : ℕ => ∫ x in Ioc (0 : ℝ) (n : ℝ), f x)
      atTop (nhds (∫ x in Ioi (0 : ℝ), f x)) := by
    have h := MeasureTheory.tendsto_setIntegral_of_monotone
      (f := f) (s := fun n : ℕ => Ioc (0 : ℝ) (n : ℝ))
      (fun _ => measurableSet_Ioc) hmono
      (by rwa [hunion])
    simpa only [hunion] using h
  have hfinite (n : ℕ) :
      (∫ x in Ioc (0 : ℝ) (n : ℝ), f x) =
        (n : ℝ) * Real.exp (-suzukiEin n) := by
    rw [← intervalIntegral.integral_of_le (Nat.cast_nonneg n)]
    simpa only [f] using integral_exp_neg_sub_suzukiEin_zero_to (n : ℝ)
  have hlimBoundary : Tendsto
      (fun n : ℕ => (n : ℝ) * Real.exp (-suzukiEin n)) atTop
      (nhds (Real.exp (-Real.eulerMascheroniConstant))) :=
    htail.comp tendsto_natCast_atTop_atTop
  have heqIntegral :
      (∫ x in Ioi (0 : ℝ), f x) =
        Real.exp (-Real.eulerMascheroniConstant) := by
    apply tendsto_nhds_unique hlimIntegral
    exact hlimBoundary.congr' (Filter.Eventually.of_forall fun n => (hfinite n).symm)
  simpa [suzukiStandardUpperAdjoint, f] using heqIntegral
end
end MathlibNt.SieveTheory
end
section
namespace MathlibNt.SieveTheory
open Filter Topology MeasureTheory Set
noncomputable section
def SuzukiStandardUpperAdjointScaledTail : Prop :=
  Tendsto (fun s : ℝ => s * suzukiStandardUpperAdjoint s) atTop (nhds 1)
theorem suzukiStandardUpperAdjoint_scaledTail :
    SuzukiStandardUpperAdjointScaledTail := by
  change Tendsto (fun s : ℝ => s * suzukiStandardUpperAdjoint s) atTop (nhds 1)
  let F : ℝ → ℝ → ℝ := fun s u => Real.exp (-u - suzukiEin (u / s))
  let bound : ℝ → ℝ := fun u => Real.exp (-u)
  have hbound : Integrable bound (volume.restrict (Ioi (0 : ℝ))) := by
    change IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi 0)
    exact integrableOn_exp_neg_Ioi 0
  have hmeas : ∀ᶠ s : ℝ in atTop,
      AEStronglyMeasurable (F s) (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards with s
    apply AEStronglyMeasurable.restrict
    dsimp only [F]
    exact (Real.continuous_exp.comp
      (continuous_neg.sub (continuous_suzukiEin.comp
        (continuous_id.div_const s)))).aestronglyMeasurable
  have hdom : ∀ᶠ s : ℝ in atTop, ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      ‖F s u‖ ≤ bound u := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    dsimp only [F, bound]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hEin : 0 ≤ suzukiEin (u / s) :=
      suzukiEin_nonneg (div_nonneg (le_of_lt hu) hs.le)
    linarith
  have hpoint : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      Tendsto (fun s : ℝ => F s u) atTop (nhds (bound u)) := by
    filter_upwards with u
    have hdiv : Tendsto (fun s : ℝ => u / s) atTop (nhds 0) :=
      tendsto_id.const_div_atTop u
    have hEin : Tendsto (fun s : ℝ => suzukiEin (u / s)) atTop
        (nhds (suzukiEin 0)) :=
      continuous_suzukiEin.continuousAt.tendsto.comp hdiv
    have hneg_u : Tendsto (fun _ : ℝ => -u) atTop (nhds (-u)) :=
      tendsto_const_nhds
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp (hneg_u.sub hEin)
    change Tendsto (fun s : ℝ => Real.exp (-u - suzukiEin (u / s))) atTop
      (nhds (Real.exp (-u - suzukiEin 0))) at hexp
    simpa only [F, bound, suzukiEin, intervalIntegral.integral_same, sub_zero] using hexp
  have hint : Tendsto (fun s : ℝ => ∫ u : ℝ in Ioi 0, F s u)
      atTop (nhds (∫ u : ℝ in Ioi 0, bound u)) :=
    tendsto_integral_filter_of_dominated_convergence bound hmeas hdom hbound hpoint
  have hchange : ∀ᶠ s : ℝ in atTop,
      s * suzukiStandardUpperAdjoint s = ∫ u : ℝ in Ioi 0, F s u := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hcomp := integral_comp_mul_left_Ioi (F s) 0 hs
    have hfun : (fun x : ℝ => F s (s * x)) =
        (fun x : ℝ => Real.exp (-s * x - suzukiEin x)) := by
      funext x
      dsimp only [F]
      congr 2
      · ring
      · rw [mul_div_cancel_left₀ x hs.ne']
    rw [hfun] at hcomp
    rw [suzukiStandardUpperAdjoint, hcomp]
    simp only [mul_zero, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  have htail := hint.congr' (Filter.EventuallyEq.symm hchange)
  simpa only [bound, integral_exp_neg_Ioi_zero] using htail
end
end MathlibNt.SieveTheory
end
section
namespace MathlibNt.SieveTheory
open Filter Topology MeasureTheory intervalIntegral Set
open scoped Interval
noncomputable section
noncomputable def upperSourcePairingFor (P p : ℝ → ℝ) (s : ℝ) : ℝ :=
  s * p s * P s + ∫ t in (s - 1)..s, p (t + 1) * P t
theorem upperSourcePairing_eq_of_integralDDE
    {P p : ℝ → ℝ}
    (hP : ContinuousOn P (Ici (1 : ℝ)))
    (hDDE : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      b * P b - a * P a = ∫ t in a..b, P (t - 1))
    (hp : ∀ s : ℝ, 2 ≤ s → HasDerivAt p (-p (s + 1) / s) s)
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    upperSourcePairingFor P p y = upperSourcePairingFor P p x := by
  let F : ℝ → ℝ := fun s => s * P s
  let g : ℝ → ℝ := fun t => p (t + 1) * P t
  let G : ℝ → ℝ := fun u => ∫ t in (1 : ℝ)..u, g t
  have hP_Icc (a b : ℝ) (ha : 1 ≤ a) : ContinuousOn P (Icc a b) :=
    hP.mono (fun t ht => ha.trans ht.1)
  have hpOn : ContinuousOn p (Ici (2 : ℝ)) := by
    intro s hs
    exact (hp s hs).continuousAt.continuousWithinAt
  have hgOn : ContinuousOn g (Ici (1 : ℝ)) := by
    apply ContinuousOn.mul
    · exact hpOn.comp (continuousOn_id.add continuousOn_const) (by
        intro t ht
        simp only [mem_Ici] at ht ⊢
        linarith)
    · exact hP
  have hF_right (z : ℝ) (hz : 2 ≤ z) :
      HasDerivWithinAt F (P (z - 1)) (Ici z) z := by
    have hshift : ContinuousWithinAt (fun t => P (t - 1)) (Ioi z) z := by
      have hc : ContinuousOn (fun t => P (t - 1)) (Ici z) :=
        hP.comp (continuousOn_id.sub continuousOn_const) (by
          intro t ht
          simp only [mem_Ici] at ht ⊢
          linarith)
      exact (hc z (by simp)).mono Ioi_subset_Ici_self
    have hint : IntervalIntegrable (fun t => P (t - 1)) volume z z := by
      have hc : ContinuousOn (fun t => P (t - 1)) (uIcc z z) := by
        apply hP.comp (continuousOn_id.sub continuousOn_const)
        intro t ht
        simp only [uIcc_self, mem_singleton_iff] at ht
        subst t
        simp only [Pi.sub_apply, id_eq, mem_Ici]
        linarith
      exact hc.intervalIntegrable
    have hInt : HasDerivWithinAt
        (fun u => ∫ t in z..u, P (t - 1)) (P (z - 1)) (Ici z) z :=
      intervalIntegral.integral_hasDerivWithinAt_right hint
        ((hP.comp (continuousOn_id.sub continuousOn_const) (by
          intro t ht
          simp only [mem_Ioi] at ht
          simp only [Pi.sub_apply, id_eq, mem_Ici]
          linarith)).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi z)
        hshift
    have hmodel := (hasDerivWithinAt_const (x := z) (c := F z) (s := Ici z)).add hInt
    rw [zero_add] at hmodel
    apply hmodel.congr
    · intro u hu
      have hd := hDDE z u hz hu
      dsimp only [F]
      change u * P u = z * P z + ∫ t in z..u, P (t - 1)
      rw [← hd]
      ring
    · simp
  have hG_right (z : ℝ) (hz : 1 ≤ z) :
      HasDerivWithinAt G (g z) (Ici z) z := by
    have hgz : ContinuousOn g (Ici z) := hgOn.mono (by
      intro t ht
      simp only [mem_Ici] at ht ⊢
      linarith)
    have hint : IntervalIntegrable g volume 1 z :=
      (hgOn.mono (by
        intro t ht
        rw [uIcc_of_le hz] at ht
        exact ht.1)).intervalIntegrable
    exact intervalIntegral.integral_hasDerivWithinAt_right hint
      ((hgz.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
        measurableSet_Ioi z)
      ((hgz z (by simp)).mono Ioi_subset_Ici_self)
  have hwindow_eq (s : ℝ) (hs2 : 2 ≤ s) :
      G s - G (s - 1) = ∫ t in (s - 1)..s, g t := by
    dsimp only [G]
    have h1 : IntervalIntegrable g volume 1 (s - 1) :=
      (hgOn.mono (by
        intro t ht
        rw [uIcc_of_le (by linarith [hs2] : (1 : ℝ) ≤ s - 1)] at ht
        exact ht.1)).intervalIntegrable
    have h2 : IntervalIntegrable g volume (s - 1) s :=
      (hgOn.mono (by
        intro t ht
        rw [uIcc_of_le (by linarith : s - 1 ≤ s)] at ht
        exact (show (1 : ℝ) ≤ t by linarith [hs2, ht.1]))).intervalIntegrable
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    linarith
  have hpair_right (z : ℝ) (hz : 2 ≤ z) :
      HasDerivWithinAt (upperSourcePairingFor P p) 0 (Ici z) z := by
    have hpz : HasDerivWithinAt p (-p (z + 1) / z) (Ici z) z :=
      (hp z hz).hasDerivWithinAt
    have hfirst := hpz.mul (hF_right z hz)
    have hGz := hG_right z (by linarith)
    have hshift : HasDerivWithinAt (fun s : ℝ => s - 1) 1 (Ici z) z :=
      (hasDerivAt_id z).sub_const 1 |>.hasDerivWithinAt
    have hGshift0 := (hG_right (z - 1) (by linarith)).comp z hshift (by
      intro s hs
      simp only [mem_Ici] at hs ⊢
      linarith)
    rw [mul_one] at hGshift0
    change HasDerivWithinAt (fun s => G (s - 1)) (g (z - 1)) (Ici z) z at hGshift0
    have hwindow := hGz.sub hGshift0
    have hwindow' := hwindow.congr
      (fun s hs => (hwindow_eq s (hz.trans hs)).symm) (hwindow_eq z hz).symm
    have hraw := hfirst.add hwindow'
    have hz0 : z ≠ 0 := by linarith
    have hzero :
        (-p (z + 1) / z) * F z + p z * P (z - 1) +
          (g z - g (z - 1)) = 0 := by
      dsimp only [F, g]
      field_simp
      ring
    have hout := hraw.congr_deriv hzero
    apply hout.congr
    · intro s hs
      unfold upperSourcePairingFor
      dsimp only [F, g]
      simp only [Pi.add_apply, Pi.mul_apply]
      ring
    · unfold upperSourcePairingFor
      dsimp only [F, g]
      simp only [Pi.add_apply, Pi.mul_apply]
      ring
  have hpair_cont : ContinuousOn (upperSourcePairingFor P p) (Icc x y) := by
    have hpI : ContinuousOn p (Icc x y) := hpOn.mono (by
      intro s hs
      exact hx.trans hs.1)
    have hPI : ContinuousOn P (Icc x y) := hP_Icc x y (by linarith)
    have hfirst : ContinuousOn (fun s => p s * (s * P s)) (Icc x y) :=
      hpI.mul (continuousOn_id.mul hPI)
    have hGI : ContinuousOn G (Icc (1 : ℝ) y) := by
      have hint : IntervalIntegrable g volume 1 y :=
        (hgOn.mono (by
          intro t ht
          rw [uIcc_of_le (by linarith : (1 : ℝ) ≤ y)] at ht
          exact ht.1)).intervalIntegrable
      simpa only [G, uIcc_of_le (show (1 : ℝ) ≤ y by linarith)] using
        (intervalIntegral.continuousOn_primitive_interval'
          (a := (1 : ℝ)) (b₁ := (1 : ℝ)) (b₂ := y) hint left_mem_uIcc)
    have hGs : ContinuousOn G (Icc x y) := hGI.mono (by
      intro s hs
      exact ⟨by linarith [hx, hs.1], hs.2⟩)
    have hGshift : ContinuousOn (fun s => G (s - 1)) (Icc x y) :=
      hGI.comp (continuousOn_id.sub continuousOn_const) (by
        intro s hs
        exact ⟨by linarith [hx, hs.1], by linarith [hs.2]⟩)
    have hsum := hfirst.add (hGs.sub hGshift)
    apply hsum.congr
    intro s hs
    have hs2 : 2 ≤ s := hx.trans hs.1
    unfold upperSourcePairingFor
    rw [show s * p s * P s = p s * (s * P s) by ring]
    change p s * (s * P s) + (∫ t in (s - 1)..s, g t) =
      p s * (s * P s) + (G s - G (s - 1))
    rw [hwindow_eq s hs2]
  have hconst := constant_of_has_deriv_right_zero hpair_cont (fun z hz =>
    hpair_right z (hx.trans hz.1))
  exact hconst y ⟨hxy, le_rfl⟩
end
end MathlibNt.SieveTheory
end
section
namespace MathlibNt.SieveTheory
open Filter Topology MeasureTheory Set
noncomputable section
theorem integrableOn_standardUpperAdjoint_moment {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => x * Real.exp (-s * x - suzukiEin x)) (Ioi 0) := by
  apply MeasureTheory.Integrable.mono (h2Sieve_integrableOn_mul_exp_neg hs)
  · apply AEStronglyMeasurable.restrict
    have hc : Continuous (fun x : ℝ => x * Real.exp (-s * x - suzukiEin x)) :=
      continuous_id.mul (Real.continuous_exp.comp
        ((continuous_const.neg.mul continuous_id).sub continuous_suzukiEin))
    exact hc.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change |x * Real.exp (-s * x - suzukiEin x)| ≤ |x * Real.exp (-(s * x))|
    rw [abs_mul, abs_mul, abs_of_pos hx, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hx.le
    exact (by
      have hEin := suzukiEin_nonneg (le_of_lt hx)
      linarith)
theorem hasDerivAt_suzukiStandardUpperAdjoint_integral {s : ℝ} (hs : 0 < s) :
    HasDerivAt suzukiStandardUpperAdjoint
      (∫ x : ℝ in Ioi 0, -x * Real.exp (-s * x - suzukiEin x)) s := by
  let F : ℝ → ℝ → ℝ := fun u x => Real.exp (-u * x - suzukiEin x)
  let F' : ℝ → ℝ → ℝ := fun u x => -x * Real.exp (-u * x - suzukiEin x)
  let bound : ℝ → ℝ := fun x => x * Real.exp (-(s / 2) * x)
  have hs2 : 0 < s / 2 := by positivity
  have hbound : IntegrableOn bound (Ioi 0) := by
    dsimp only [bound]
    convert h2Sieve_integrableOn_mul_exp_neg hs2 using 1
    ext x
    congr 2
    ring
  have hnhds : Ici (s / 2) ∈ 𝓝 s := by
    exact mem_of_superset (Ioi_mem_nhds (by linarith : s / 2 < s)) Ioi_subset_Ici_self
  have hmeas : ∀ᶠ u in 𝓝 s,
      AEStronglyMeasurable (F u) (volume.restrict (Ioi 0)) := by
    filter_upwards with u
    dsimp only [F]
    apply AEStronglyMeasurable.restrict
    have hc : Continuous (fun x : ℝ => Real.exp (-u * x - suzukiEin x)) :=
      Real.continuous_exp.comp
        ((continuous_const.neg.mul continuous_id).sub continuous_suzukiEin)
    exact hc.aestronglyMeasurable
  have hint : Integrable (F s) (volume.restrict (Ioi 0)) := by
    exact integrableOn_standardUpperAdjoint_integrand hs
  have hF'meas : AEStronglyMeasurable (F' s) (volume.restrict (Ioi 0)) := by
    dsimp only [F']
    apply AEStronglyMeasurable.restrict
    have hc : Continuous (fun x : ℝ => -x * Real.exp (-s * x - suzukiEin x)) :=
      continuous_neg.mul (Real.continuous_exp.comp
        ((continuous_const.neg.mul continuous_id).sub continuous_suzukiEin))
    exact hc.aestronglyMeasurable
  have hderiv : ∀ᵐ x ∂volume.restrict (Ioi 0), ∀ u ∈ Ici (s / 2),
      HasDerivAt (F · x) (F' u x) u := by
    filter_upwards with x
    intro u hu
    dsimp only [F, F']
    have hd := (((hasDerivAt_id u).mul_const x).neg.sub_const (suzukiEin x)).exp
    have hd' : HasDerivAt (fun v : ℝ => Real.exp (-v * x - suzukiEin x))
        (Real.exp (-u * x - suzukiEin x) * (-x)) u := by
      simpa only [Pi.neg_apply, id_eq, one_mul, neg_mul] using hd
    exact hd'.congr_deriv (by ring)
  have hmajor : ∀ᵐ x ∂volume.restrict (Ioi 0), ∀ u ∈ Ici (s / 2),
      ‖F' u x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    intro u hu
    change |-x * Real.exp (-u * x - suzukiEin x)| ≤
      x * Real.exp (-(s / 2) * x)
    rw [abs_mul, abs_neg, abs_of_pos hx, abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hx.le
    have hEin := suzukiEin_nonneg (le_of_lt hx)
    calc
      -u * x - suzukiEin x ≤ -u * x := by linarith
      _ ≤ -(s / 2) * x := mul_le_mul_of_nonneg_right (neg_le_neg hu) hx.le
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (F := F) (F' := F') (bound := bound) hnhds hmeas hint hF'meas hmajor hbound hderiv).2
  change HasDerivAt (fun u : ℝ =>
    ∫ x : ℝ in Ioi 0, Real.exp (-u * x - suzukiEin x))
      (∫ x : ℝ in Ioi 0, -x * Real.exp (-s * x - suzukiEin x)) s
  simpa only [F, F'] using h
theorem hasDerivAt_suzukiStandardUpperAdjoint_moment {s : ℝ} (hs : 0 < s) :
    HasDerivAt suzukiStandardUpperAdjoint
      (-(∫ x : ℝ in Ioi 0, x * Real.exp (-s * x - suzukiEin x))) s := by
  convert hasDerivAt_suzukiStandardUpperAdjoint_integral hs using 1
  rw [← MeasureTheory.integral_neg]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  ring
theorem hasDerivAt_mul_standardUpperAdjoint_integrand (s x : ℝ) :
    HasDerivAt (fun y : ℝ => y * Real.exp (-s * y - suzukiEin y))
      (Real.exp (-(s + 1) * x - suzukiEin x) -
        s * (x * Real.exp (-s * x - suzukiEin x))) x := by
  have hEin := hasDerivAt_suzukiEin (x := x)
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (-s * y - suzukiEin y))
      (Real.exp (-s * x - suzukiEin x) * (-s - suzukiEinKernel x)) x := by
    simpa using ((((hasDerivAt_const x s).mul (hasDerivAt_id x)).neg.sub hEin).exp)
  have hprod := (hasDerivAt_id x).mul hexp
  apply hprod.congr_deriv
  change 1 * Real.exp (-s * x - suzukiEin x) +
      x * (Real.exp (-s * x - suzukiEin x) * (-s - suzukiEinKernel x)) = _
  rw [show 1 * Real.exp (-s * x - suzukiEin x) +
      x * (Real.exp (-s * x - suzukiEin x) * (-s - suzukiEinKernel x)) =
      -s * (x * Real.exp (-s * x - suzukiEin x)) +
        Real.exp (-s * x - suzukiEin x) * (1 - x * suzukiEinKernel x) by ring,
    mul_suzukiEinKernel_all]
  rw [show Real.exp (-s * x - suzukiEin x) * (1 - (1 - Real.exp (-x))) =
      Real.exp (-s * x - suzukiEin x) * Real.exp (-x) by ring,
    ← Real.exp_add]
  have hexponents : -s * x - suzukiEin x + -x = -(s + 1) * x - suzukiEin x := by ring
  rw [hexponents]
  ring
theorem standardUpperAdjoint_moment_identity {s : ℝ} (hs : 0 < s) :
    s * (∫ x : ℝ in Ioi 0, x * Real.exp (-s * x - suzukiEin x)) =
      suzukiStandardUpperAdjoint (s + 1) := by
  let m : ℝ → ℝ := fun x => x * Real.exp (-s * x - suzukiEin x)
  let q : ℝ → ℝ := fun x => Real.exp (-(s + 1) * x - suzukiEin x)
  have hmint : IntegrableOn m (Ioi 0) := by
    simpa only [m] using integrableOn_standardUpperAdjoint_moment hs
  have hqint : IntegrableOn q (Ioi 0) := by
    have hs1 : 0 < s + 1 := by linarith
    simpa only [q] using integrableOn_standardUpperAdjoint_integrand hs1
  have hfinite (R : ℝ) (hR : 0 ≤ R) :
      s * (∫ x in Ioc (0 : ℝ) R, m x) =
        (∫ x in Ioc (0 : ℝ) R, q x) -
          R * Real.exp (-s * R - suzukiEin R) := by
    have hderiv (x : ℝ) : HasDerivAt (fun y : ℝ =>
        y * Real.exp (-s * y - suzukiEin y)) (q x - s * m x) x := by
      simpa only [q, m] using hasDerivAt_mul_standardUpperAdjoint_integrand s x
    have hcontq : Continuous q := by
      dsimp only [q]
      exact Real.continuous_exp.comp
        ((continuous_const.neg.mul continuous_id).sub continuous_suzukiEin)
    have hcontm : Continuous m := by
      dsimp only [m]
      exact continuous_id.mul (Real.continuous_exp.comp
        ((continuous_const.neg.mul continuous_id).sub continuous_suzukiEin))
    have hftc : (∫ x in (0 : ℝ)..R, (q x - s * m x)) =
        R * Real.exp (-s * R - suzukiEin R) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)]
      · simp [suzukiEin]
      · exact (hcontq.sub (continuous_const.mul hcontm)).intervalIntegrable 0 R
    rw [intervalIntegral.integral_sub (hcontq.intervalIntegrable 0 R)
        ((hcontm.const_mul s).intervalIntegrable 0 R),
      intervalIntegral.integral_const_mul] at hftc
    rw [← intervalIntegral.integral_of_le hR, ← intervalIntegral.integral_of_le hR]
    linarith
  have hunion : (⋃ n : ℕ, Ioc (0 : ℝ) (n : ℝ)) = Ioi 0 := by
    ext x
    constructor
    · simp only [mem_iUnion, mem_Ioc, mem_Ioi]
      rintro ⟨n, hx, _⟩
      exact hx
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt x
      exact mem_iUnion.mpr ⟨n, hx, hn.le⟩
  have hmono : Monotone (fun n : ℕ => Ioc (0 : ℝ) (n : ℝ)) := by
    intro a b hab x hx
    exact ⟨hx.1, hx.2.trans (by exact_mod_cast hab)⟩
  have hm_lim : Tendsto (fun n : ℕ => ∫ x in Ioc (0 : ℝ) (n : ℝ), m x)
      atTop (𝓝 (∫ x in Ioi (0 : ℝ), m x)) := by
    have h := MeasureTheory.tendsto_setIntegral_of_monotone
      (μ := volume) (f := m) (s := fun n : ℕ => Ioc (0 : ℝ) (n : ℝ))
      (fun _ => measurableSet_Ioc) hmono (by simpa only [hunion] using hmint)
    simpa only [hunion] using h
  have hq_lim : Tendsto (fun n : ℕ => ∫ x in Ioc (0 : ℝ) (n : ℝ), q x)
      atTop (𝓝 (∫ x in Ioi (0 : ℝ), q x)) := by
    have h := MeasureTheory.tendsto_setIntegral_of_monotone
      (μ := volume) (f := q) (s := fun n : ℕ => Ioc (0 : ℝ) (n : ℝ))
      (fun _ => measurableSet_Ioc) hmono (by simpa only [hunion] using hqint)
    simpa only [hunion] using h
  have hexp_lim : Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-(s * (n : ℝ))))
      atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hs)
    have h' := h.const_mul s⁻¹
    convert h' using 1
    · funext n
      simp only [Function.comp_apply, pow_one]
      field_simp [hs.ne']
    · simp
  have hboundary : Tendsto
      (fun n : ℕ => (n : ℝ) * Real.exp (-s * (n : ℝ) - suzukiEin (n : ℝ))) atTop (𝓝 0) := by
    apply squeeze_zero
    · intro n
      positivity
    · intro n
      have hEin : 0 ≤ suzukiEin (n : ℝ) := suzukiEin_nonneg (Nat.cast_nonneg n)
      have hle : -s * (n : ℝ) - suzukiEin (n : ℝ) ≤ -(s * (n : ℝ)) := by
        linarith
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (Nat.cast_nonneg n)
    · simpa only [neg_mul] using hexp_lim
  have hl := hm_lim.const_mul s
  have hr := hq_lim.sub hboundary
  change s * (∫ x in Ioi (0 : ℝ), m x) = ∫ x in Ioi (0 : ℝ), q x
  apply tendsto_nhds_unique hl
  have hr' := hr.congr' (by
    filter_upwards with n
    exact (hfinite n (Nat.cast_nonneg n)).symm)
  simpa only [sub_zero] using hr'
theorem suzukiStandardUpperAdjoint_hasDerivAt_dde {s : ℝ} (hs : 0 < s) :
    HasDerivAt suzukiStandardUpperAdjoint
      (-suzukiStandardUpperAdjoint (s + 1) / s) s := by
  have h := hasDerivAt_suzukiStandardUpperAdjoint_moment hs
  apply h.congr_deriv
  have hm := standardUpperAdjoint_moment_identity hs
  rw [neg_div]
  congr 1
  exact (eq_div_iff hs.ne').2 (by simpa [mul_comm] using hm)
end
end MathlibNt.SieveTheory
end
section
namespace MathlibNt.SieveTheory
open Filter Topology MeasureTheory intervalIntegral Set
open scoped Interval
noncomputable section
private noncomputable def einNatKernel (n : ℕ) : ℝ → ℝ :=
  Function.update (fun u : ℝ => (1 - Real.exp (-(n : ℝ) * u)) / u) 0 n
private noncomputable def harmonicKernel (n : ℕ) : ℝ → ℝ :=
  Function.update (fun u : ℝ => (1 - (1 - u) ^ n) / u) 0 n
private noncomputable def gapKernel (n : ℕ) : ℝ → ℝ :=
  fun u => harmonicKernel n u - einNatKernel n u
private theorem continuous_einNatKernel (n : ℕ) : Continuous (einNatKernel n) := by
  rw [continuous_iff_continuousAt]
  intro u
  rcases eq_or_ne u 0 with rfl | hu
  · have hderiv :
        HasDerivAt (fun y : ℝ => 1 - Real.exp (-(n : ℝ) * y)) n 0 := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        ((((hasDerivAt_id (0 : ℝ)).const_mul (-(n : ℝ))).exp).const_sub 1)
    simpa [einNatKernel] using hderiv.continuousAt_div
  · rw [einNatKernel, continuousAt_update_of_ne hu]
    fun_prop
private theorem continuous_harmonicKernel (n : ℕ) : Continuous (harmonicKernel n) := by
  rw [continuous_iff_continuousAt]
  intro u
  rcases eq_or_ne u 0 with rfl | hu
  · have hderiv :
        HasDerivAt (fun y : ℝ => 1 - (1 - y) ^ n) n 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).const_sub 1).pow n).const_sub 1)
    simpa [harmonicKernel] using hderiv.continuousAt_div
  · rw [harmonicKernel, continuousAt_update_of_ne hu]
    fun_prop
private theorem continuous_gapKernel (n : ℕ) : Continuous (gapKernel n) :=
  (continuous_harmonicKernel n).sub (continuous_einNatKernel n)
private theorem suzukiEin_nat_eq_integral_einNatKernel (n : ℕ) :
    suzukiEin n = ∫ u in (0 : ℝ)..1, einNatKernel n u := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [suzukiEin, einNatKernel]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  calc
    suzukiEin (n : ℝ) = (n : ℝ) * ∫ u in (0 : ℝ)..1, suzukiEinKernel (u * (n : ℝ)) := by
      simp [suzukiEin]
    _ = ∫ u in (0 : ℝ)..1, (n : ℝ) * suzukiEinKernel (u * (n : ℝ)) := by
      rw [intervalIntegral.integral_const_mul]
    _ = ∫ u in (0 : ℝ)..1, einNatKernel n u := by
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro u hu
      have hu0 : u ≠ 0 := ne_of_gt hu.1
      have hun0 : u * (n : ℝ) ≠ 0 := mul_ne_zero hu0 hn0
      change (n : ℝ) * suzukiEinKernel (u * (n : ℝ)) = einNatKernel n u
      rw [suzukiEinKernel_of_ne hun0]
      simp [einNatKernel, hu0]
      field_simp [hu0, hn0]
private theorem integral_harmonicKernel (n : ℕ) :
    ∫ u in (0 : ℝ)..1, harmonicKernel n u = (harmonic n : ℝ) := by
  calc
    ∫ u in (0 : ℝ)..1, harmonicKernel n u
        = ∫ u in (0 : ℝ)..1, ∑ i ∈ Finset.range n, (1 - u) ^ i := by
            apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
            intro u hu
            have hu0 : u ≠ 0 := ne_of_gt hu.1
            have hneq : 1 - u ≠ (1 : ℝ) := by
              intro h
              apply hu0
              linarith
            simp [harmonicKernel, hu0]
            rw [geom_sum_eq hneq n]
            field_simp [hu0]
            ring
    _ = ∑ i ∈ Finset.range n, ∫ u in (0 : ℝ)..1, (1 - u) ^ i := by
          rw [intervalIntegral.integral_finsetSum]
          intro i hi
          exact ((continuous_const.sub continuous_id).pow i).intervalIntegrable 0 1
    _ = ∑ i ∈ Finset.range n, ((((i + 1 : ℕ) : ℝ)))⁻¹ := by
          apply Finset.sum_congr rfl
          intro i hi
          have hsub :
              ∫ u in (0 : ℝ)..1, (1 - u) ^ i = ∫ u in (0 : ℝ)..1, u ^ i := by
            simpa using
              (intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => x ^ i)
                (a := (0 : ℝ)) (b := 1) (d := 1))
          rw [hsub]
          simp [div_eq_mul_inv]
    _ = (harmonic n : ℝ) := by
          simp [harmonic]
private theorem harmonic_sub_suzukiEin_eq_integral_gapKernel (n : ℕ) :
    (harmonic n : ℝ) - suzukiEin n = ∫ u in (0 : ℝ)..1, gapKernel n u := by
  have hh : IntervalIntegrable (harmonicKernel n) volume 0 1 :=
    (continuous_harmonicKernel n).intervalIntegrable 0 1
  have he : IntervalIntegrable (einNatKernel n) volume 0 1 :=
    (continuous_einNatKernel n).intervalIntegrable 0 1
  calc
    (harmonic n : ℝ) - suzukiEin n
        = (∫ u in (0 : ℝ)..1, harmonicKernel n u) -
            (∫ u in (0 : ℝ)..1, einNatKernel n u) := by
              rw [integral_harmonicKernel n, suzukiEin_nat_eq_integral_einNatKernel n]
    _ = ∫ u in (0 : ℝ)..1, gapKernel n u := by
          rw [← intervalIntegral.integral_sub hh he]
          rfl
private theorem harmonicKernel_eq_quotient {n : ℕ} {u : ℝ} (hu : u ≠ 0) :
    harmonicKernel n u = (1 - (1 - u) ^ n) / u := by
  simp [harmonicKernel, hu]
private theorem einNatKernel_eq_quotient {n : ℕ} {u : ℝ} (hu : u ≠ 0) :
    einNatKernel n u = (1 - Real.exp (-(n : ℝ) * u)) / u := by
  simp [einNatKernel, hu]
private theorem gapKernel_eq_quotient {n : ℕ} {u : ℝ} (hu : u ≠ 0) :
    gapKernel n u = (Real.exp (-(n : ℝ) * u) - (1 - u) ^ n) / u := by
  rw [gapKernel, harmonicKernel_eq_quotient hu, einNatKernel_eq_quotient hu]
  ring
private theorem gapKernel_nonneg {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    0 ≤ gapKernel n u := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp [gapKernel, harmonicKernel, einNatKernel]
  have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn_pos)
  have hpow :=
    Real.one_sub_div_pow_le_exp_neg (n := n) (t := (n : ℝ) * u)
      (by nlinarith [hu.2])
  have hmain : (1 - u) ^ n ≤ Real.exp (-(n : ℝ) * u) := by
    convert hpow using 1
    field_simp [hn0]
    ring
  rw [gapKernel_eq_quotient hu0]
  exact div_nonneg (sub_nonneg.mpr hmain) hu.1
private theorem gapKernel_le_aux {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    gapKernel n u ≤ (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u) := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp [gapKernel, harmonicKernel, einNatKernel, hn]
  have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
  have hy_nonneg : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  have hxy : 1 - u ≤ Real.exp (-u) := by
    simpa using Real.one_sub_le_exp_neg u
  have hxy_nonneg : 0 ≤ Real.exp (-u) - (1 - u) := by linarith
  have hdiff_sq : Real.exp (-u) - (1 - u) ≤ u ^ 2 := by
    have h :=
      Real.abs_exp_sub_one_sub_id_le (x := -u) (by simpa [abs_of_nonneg hu.1] using hu.2)
    have hnonneg : 0 ≤ Real.exp (-u) - 1 - (-u) := by
      linarith [Real.one_sub_le_exp_neg u]
    rw [abs_of_nonneg hnonneg] at h
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm, pow_two] using h
  let x : ℝ := Real.exp (-u)
  let y : ℝ := 1 - u
  let S : ℝ := ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)
  have hfactor : x ^ n - y ^ n = (x - y) * S := by
    dsimp [S]
    simpa [x, y, mul_comm] using (geom_sum₂_mul x y n).symm
  have hratio_nonneg : 0 ≤ (x - y) / u := by
    exact div_nonneg (by simpa [x, y] using hxy_nonneg) hu.1
  have hratio_le : (x - y) / u ≤ u := by
    rw [div_le_iff₀ hu_pos]
    simpa [x, y, pow_two] using hdiff_sq
  have hS_nonneg : 0 ≤ S := by
    apply Finset.sum_nonneg
    intro i hi
    apply mul_nonneg
    · exact pow_nonneg (by positivity : 0 ≤ x) _
    · exact pow_nonneg (by simpa [y] using hy_nonneg) _
  have hS_le : S ≤ (n : ℝ) * x ^ (n - 1) := by
    calc
      S ≤ ∑ i ∈ Finset.range n, x ^ i * x ^ (n - 1 - i) := by
            apply Finset.sum_le_sum
            intro i hi
            have hyxpow : y ^ (n - 1 - i) ≤ x ^ (n - 1 - i) := by
              exact pow_le_pow_left₀ (by simpa [y] using hy_nonneg)
                (by simpa [x, y] using hxy) _
            exact mul_le_mul_of_nonneg_left hyxpow (pow_nonneg (by positivity : 0 ≤ x) _)
      _ = (n : ℝ) * x ^ (n - 1) := by
            simpa [S, x, mul_comm, mul_left_comm, mul_assoc] using (geom_sum₂_self x n)
  have hxpow : x ^ n = Real.exp (-(n : ℝ) * u) := by
    simp [x, ← Real.exp_nat_mul, mul_comm]
  rw [gapKernel_eq_quotient hu0, ← hxpow]
  change (x ^ n - y ^ n) / u ≤
    (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u)
  have hquot :
      (x ^ n - y ^ n) / u = ((x - y) / u) * S := by
    rw [hfactor]
    field_simp [hu0]
  rw [hquot]
  calc
    ((x - y) / u) * S ≤ u * S := by
      exact mul_le_mul_of_nonneg_right hratio_le hS_nonneg
    _ ≤ u * ((n : ℝ) * x ^ (n - 1)) := by
      exact mul_le_mul_of_nonneg_left hS_le hu.1
    _ = (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u) := by
      simp [x, ← Real.exp_nat_mul, mul_comm, mul_assoc]
private theorem harmonic_sub_suzukiEin_nonneg (n : ℕ) :
    0 ≤ (harmonic n : ℝ) - suzukiEin n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [suzukiEin]
  rw [harmonic_sub_suzukiEin_eq_integral_gapKernel n]
  apply intervalIntegral.integral_nonneg zero_le_one
  intro u hu
  exact gapKernel_nonneg hn hu
private theorem harmonic_sub_suzukiEin_le (n : ℕ) (hn : 2 ≤ n) :
    (harmonic n : ℝ) - suzukiEin n ≤ (n : ℝ) / (n - 1 : ℝ) ^ 2 := by
  rw [harmonic_sub_suzukiEin_eq_integral_gapKernel n]
  have hupperInt :
      IntervalIntegrable (fun u : ℝ => (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u))
        volume 0 1 := by
    have hcont : Continuous (fun u : ℝ => (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u)) := by
      have hlin : Continuous (fun u : ℝ => -((n - 1 : ℕ) : ℝ) * u) :=
        continuous_const.mul continuous_id
      exact (continuous_const.mul continuous_id).mul
        (Real.continuous_exp.comp hlin)
    exact hcont.intervalIntegrable 0 1
  have hmono := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1)
    (f := gapKernel n)
    (g := fun u : ℝ => (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u))
    zero_le_one
    ((continuous_gapKernel n).intervalIntegrable 0 1)
    hupperInt
    (fun u hu => gapKernel_le_aux (Nat.one_le_of_lt hn) hu)
  refine hmono.trans ?_
  have hpos_nat : 0 < n - 1 := Nat.sub_pos_of_lt hn
  have hpos : 0 < (((n - 1 : ℕ) : ℝ)) := by exact_mod_cast hpos_nat
  have h_int :
      ∫ u in (0 : ℝ)..1, (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u)
        ≤ ∫ u : ℝ in Ioi 0, (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact MeasureTheory.integral_mono_measure (volume.restrict_mono_set Ioc_subset_Ioi_self)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hn_nonneg : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
        exact mul_nonneg (mul_nonneg hn_nonneg hu.le) (by positivity))
      (by
        have hbase : IntegrableOn
            (fun x : ℝ => x * Real.exp (-((((n - 1 : ℕ) : ℝ)) * x))) (Ioi 0) := by
          simpa [one_mul, Real.rpow_one, sub_eq_add_neg, add_comm, add_left_comm, add_assoc,
            mul_assoc, mul_left_comm, mul_comm] using
            (integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := (1 : ℝ))
              (b := (((n - 1 : ℕ) : ℝ))) (by norm_num) (by norm_num) hpos)
        simpa [mul_assoc, mul_left_comm, mul_comm] using hbase.const_mul (n : ℝ))
  refine h_int.trans ?_
  have h_eq :
      ∫ u : ℝ in Ioi 0, (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u)
        = (n : ℝ) * ∫ u : ℝ in Ioi 0, u ^ ((2 : ℝ) - 1) * Real.exp (-((n - 1 : ℕ) : ℝ) * u) := by
    have hfun :
        (fun u : ℝ => (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u)) =
          fun u : ℝ => (n : ℝ) * (u * Real.exp (-((n - 1 : ℕ) : ℝ) * u)) := by
      funext u
      ring
    rw [hfun, MeasureTheory.integral_const_mul]
    congr 1
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    norm_num
  rw [h_eq]
  have hgamma :
      ∫ u : ℝ in Ioi 0, u ^ ((2 : ℝ) - 1) * Real.exp (-((n - 1 : ℕ) : ℝ) * u) =
        (1 / (((n - 1 : ℕ) : ℝ))) ^ (2 : ℝ) * Real.Gamma 2 :=
    by
      simpa using
        (Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (2 : ℝ)) (r := (((n - 1 : ℕ) : ℝ)))
          (by positivity) hpos)
  have hgamma' :
      (n : ℝ) * ∫ u : ℝ in Ioi 0, u ^ ((2 : ℝ) - 1) * Real.exp (-((n - 1 : ℕ) : ℝ) * u) =
        (n : ℝ) * ((1 / (((n - 1 : ℕ) : ℝ))) ^ (2 : ℝ) * Real.Gamma 2) := by
    exact congrArg (fun z : ℝ => (n : ℝ) * z) hgamma
  rw [hgamma']
  have hpow : (1 / (((n - 1 : ℕ) : ℝ))) ^ (2 : ℝ) = 1 / (((n - 1 : ℕ) : ℝ)) ^ 2 := by
    have hne : (((n - 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    field_simp [hne]
  have hG : Real.Gamma 2 = 1 := by simp
  rw [hpow, hG]
  have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 2) hn
  have hcast : (((n - 1 : ℕ) : ℝ)) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn1]
    ring
  have hfinal : (n : ℝ) * (1 / (((n - 1 : ℕ) : ℝ)) ^ 2 * 1) = (n : ℝ) / ((n : ℝ) - 1) ^ 2 := by
    rw [hcast]
    ring
  simpa [Nat.cast_sub hn1] using hfinal.le
private theorem tendsto_harmonic_sub_suzukiEin : Tendsto
    (fun n : ℕ => (harmonic n : ℝ) - suzukiEin n) atTop (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact harmonic_sub_suzukiEin_nonneg n
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have hle := harmonic_sub_suzukiEin_le n (by exact_mod_cast hn)
    have hnreal : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hn)
    have hle' : (harmonic n : ℝ) - suzukiEin n ≤ (n : ℝ) / (((n : ℝ) - 1) ^ 2) := by
      simpa [Nat.cast_sub hn.le] using hle
    have hbound : (n : ℝ) / (((n : ℝ) - 1) ^ 2) ≤ (4 : ℝ) / n := by
      have hgt1 : (1 : ℝ) < n := by exact_mod_cast hn
      have hpos1 : 0 < (n : ℝ) - 1 := by linarith
      have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnreal
      have hsub0 : (n : ℝ) - 1 ≠ 0 := by linarith
      have hineq : (n : ℝ) ^ 2 ≤ 4 * (((n : ℝ) - 1) ^ 2) := by
        have hge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
        have hfac : 0 ≤ ((n : ℝ) - 2) * (3 * (n : ℝ) - 2) := by
          apply mul_nonneg
          · linarith
          · linarith
        nlinarith
      calc
        (n : ℝ) / (((n : ℝ) - 1) ^ 2)
            = (n : ℝ) ^ 2 / ((n : ℝ) * (((n : ℝ) - 1) ^ 2)) := by
                field_simp [hn0]
        _ ≤ (4 * (((n : ℝ) - 1) ^ 2)) / ((n : ℝ) * (((n : ℝ) - 1) ^ 2)) := by
              gcongr
        _ = (4 : ℝ) / n := by
              field_simp [hn0, hsub0]
    calc
      (harmonic n : ℝ) - suzukiEin n ≤ (n : ℝ) / (((n : ℝ) - 1) ^ 2) := hle'
      _ ≤ (4 : ℝ) / n := hbound
  · simpa [div_eq_mul_inv] using
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (4 : ℝ))
private theorem tendsto_suzukiEin_sub_log_nat :
    Tendsto (fun n : ℕ => suzukiEin n - Real.log n) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
  have hharm : Tendsto (fun n : ℕ => (harmonic n : ℝ) - Real.log n) atTop
      (𝓝 Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log
  have hgap : Tendsto (fun n : ℕ => -((harmonic n : ℝ) - suzukiEin n)) atTop (𝓝 0) :=
    by simpa using tendsto_harmonic_sub_suzukiEin.neg
  have hadd : Tendsto
      (fun n : ℕ => ((harmonic n : ℝ) - Real.log n) + -((harmonic n : ℝ) - suzukiEin n))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
    simpa using hharm.add hgap
  refine hadd.congr' ?_
  filter_upwards with n
  ring
private theorem tendsto_suzukiEin_sub_log :
    Tendsto (fun x : ℝ => suzukiEin x - Real.log x) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
  let g : ℝ → ℝ := suzukiEin - Real.log
  have hinterior : interior (Ici (1 : ℝ)) = Ioi 1 := interior_Ici
  have hg_cont : ContinuousOn g (Ici 1) := by
    exact continuous_suzukiEin.continuousOn.sub
      (Real.continuousOn_log.mono fun x hx => (zero_lt_one.trans_le hx).ne')
  have hg_diff : DifferentiableOn ℝ g (interior (Ici (1 : ℝ))) := by
    intro x hx
    rw [hinterior] at hx
    have hx0 : x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx)
    exact ((hasDerivAt_suzukiEin (x := x)).sub
      (Real.hasDerivAt_log hx0)).differentiableAt.differentiableWithinAt
  have hg_deriv_nonpos : ∀ x ∈ interior (Ici (1 : ℝ)), deriv g x ≤ 0 := by
    intro x hx
    rw [hinterior] at hx
    have hx0 : x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx)
    have hxpos : 0 < x := zero_lt_one.trans hx
    have hderiv := (hasDerivAt_suzukiEin (x := x)).sub (Real.hasDerivAt_log hx0)
    have hvalue : suzukiEinKernel x - x⁻¹ = -(Real.exp (-x) / x) := by
      rw [suzukiEinKernel_of_ne hx0]
      field_simp [hx0]
      ring
    have hderiv' : HasDerivAt g (suzukiEinKernel x - x⁻¹) x := by
      simpa [g] using hderiv
    have hderiv_eq : deriv g x = suzukiEinKernel x - x⁻¹ := hderiv'.deriv
    rw [hderiv_eq, hvalue]
    exact neg_nonpos.mpr (div_nonneg (by positivity) hxpos.le)
  have hg_anti : AntitoneOn g (Ici 1) :=
    antitoneOn_of_deriv_nonpos (convex_Ici (1 : ℝ)) hg_cont hg_diff hg_deriv_nonpos
  have hupper : Tendsto (fun x : ℝ => g (⌊x⌋₊ : ℝ)) atTop (𝓝 Real.eulerMascheroniConstant) := by
    refine (tendsto_suzukiEin_sub_log_nat.comp tendsto_nat_floor_atTop).congr' ?_
    filter_upwards with x
    simp [g]
  have hlower : Tendsto (fun x : ℝ => g ((⌊x⌋₊ : ℝ) + 1)) atTop (𝓝 Real.eulerMascheroniConstant) := by
    have hshift : Tendsto (fun x : ℝ => ⌊x⌋₊ + 1) atTop atTop :=
      (tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop
    refine (tendsto_suzukiEin_sub_log_nat.comp hshift).congr' ?_
    filter_upwards with x
    simp [g, Nat.cast_add]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (f := fun x : ℝ => g x)
    (g := fun x : ℝ => g ((⌊x⌋₊ : ℝ) + 1))
    (h := fun x : ℝ => g (⌊x⌋₊ : ℝ))
    hlower hupper ?_ ?_
  · filter_upwards [Ioi_mem_atTop (1 : ℝ)] with x hx
    have hx1 : (1 : ℝ) < x := hx
    have hx_mem : x ∈ Ici (1 : ℝ) := by exact hx1.le
    have hceil_mem : ((⌊x⌋₊ : ℝ) + 1) ∈ Ici (1 : ℝ) := by
      show (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) + 1
      have hfloor_nonneg : 0 ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast (Nat.zero_le ⌊x⌋₊)
      linarith
    have hx_le : x ≤ (⌊x⌋₊ : ℝ) + 1 := by
      exact (Nat.lt_floor_add_one x).le
    exact hg_anti hx_mem hceil_mem hx_le
  · filter_upwards [Ioi_mem_atTop (1 : ℝ)] with x hx
    have hx1 : (1 : ℝ) < x := hx
    have hfloor_mem : (⌊x⌋₊ : ℝ) ∈ Ici (1 : ℝ) := by
      show (1 : ℝ) ≤ (⌊x⌋₊ : ℝ)
      exact_mod_cast (Nat.one_le_floor_iff x).2 hx1.le
    have hx_mem : x ∈ Ici (1 : ℝ) := by exact hx1.le
    have hfloor_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (show 0 ≤ x by linarith)
    exact hg_anti hfloor_mem hx_mem hfloor_le
theorem suzukiEinEulerTailAsymptotic_proof : SuzukiEinEulerTailAsymptotic := by
  let g : ℝ → ℝ := suzukiEin - Real.log
  have hg : Tendsto g atTop (𝓝 Real.eulerMascheroniConstant) := tendsto_suzukiEin_sub_log
  have hexp : Tendsto (fun x : ℝ => Real.exp (-g x)) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) :=
    Real.continuous_exp.continuousAt.tendsto.comp hg.neg
  refine hexp.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx
  simp [g, sub_eq_add_neg, add_comm]
  calc
    Real.exp (Real.log x + -suzukiEin x)
        = Real.exp (Real.log x) * Real.exp (-suzukiEin x) := by rw [Real.exp_add]
    _ = x * Real.exp (-suzukiEin x) := by simp [Real.exp_log hx]
theorem suzukiStandardUpperAdjoint_one_eq_exp_neg_eulerMascheroni_unconditional :
    suzukiStandardUpperAdjoint 1 =
      Real.exp (-Real.eulerMascheroniConstant) :=
  suzukiStandardUpperAdjoint_one_eq_exp_neg_eulerMascheroni
    suzukiEinEulerTailAsymptotic_proof
end
end MathlibNt.SieveTheory
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
def jr1965DelaySum (u : ℝ) : ℝ := jr1965F u + jr1965f u
theorem continuousOn_jr1965DelaySum :
    ContinuousOn jr1965DelaySum (Ici 1) :=
  (continuousOn_jr1965F.add continuousOn_jr1965f).mono
    (fun u hu => by
      change 0 < u
      have hu' : 1 ≤ u := hu
      linarith)
theorem jr1965DelaySum_initial {u : ℝ} (hu : u ≤ 2) :
    jr1965DelaySum u = jr1965DelayConstant / u := by
  simp only [jr1965DelaySum, jr1965F_initial hu, jr1965f_initial hu,
    add_zero, jr1965DelayConstant]
theorem jr1965DelaySum_integral_recurrence (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) :
    b * jr1965DelaySum b - a * jr1965DelaySum a =
      ∫ t in a..b, jr1965DelaySum (t - 1) := by
  have hshift : MapsTo (fun t : ℝ => t - 1) (uIcc a b) (Ioi 0) := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    change 0 < t - 1
    linarith only [ha, ht.1]
  have hiF : IntervalIntegrable (fun t => jr1965F (t - 1)) volume a b :=
    (continuousOn_jr1965F.comp
      (continuousOn_id.sub continuousOn_const) hshift).intervalIntegrable
  have hif : IntervalIntegrable (fun t => jr1965f (t - 1)) volume a b :=
    (continuousOn_jr1965f.comp
      (continuousOn_id.sub continuousOn_const) hshift).intervalIntegrable
  simp only [jr1965DelaySum, intervalIntegral.integral_add hiF hif]
  linarith [jr1965F_integral_recurrence ha hab, jr1965f_integral_recurrence ha hab]
theorem norm_jr1965DelaySum_le {u : ℝ} (hu : 1 ≤ u) :
    ‖jr1965DelaySum u‖ ≤ 2 * jr1965DelayConstant := by
  unfold jr1965DelaySum
  rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg
    (jr1965F_pos (by linarith : 0 < u)).le (jr1965f_nonneg (by linarith : 0 < u)))]
  linarith [jr1965F_le_delayConstant hu, jr1965f_le_delayConstant hu]
theorem jr1965DelaySum_adjoint_pairing_two :
    upperSourcePairingFor jr1965DelaySum suzukiStandardUpperAdjoint 2 = 2 := by
  have hpos : ∀ t ∈ uIcc (1 : ℝ) 2, 0 < t := by
    intro t ht
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
    linarith only [ht.1]
  have hpcont : ContinuousOn suzukiStandardUpperAdjoint (Ioi 0) :=
    fun _ hs => (suzukiStandardUpperAdjoint_hasDerivAt_dde hs).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable
      (fun t => suzukiStandardUpperAdjoint (t + 1) / t) volume 1 2 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div
    · apply hpcont.comp (continuousOn_id.add continuousOn_const)
      intro t ht
      exact add_pos (hpos t ht) zero_lt_one
    · exact continuousOn_id
    · intro t ht
      exact (hpos t ht).ne'
  have heval := integral_upperAdjoint_shift_div_eq_sub
    (p := suzukiStandardUpperAdjoint)
    (fun t ht => suzukiStandardUpperAdjoint_hasDerivAt_dde (hpos t ht)) hint
  have hi :
      (∫ t in (1 : ℝ)..2, suzukiStandardUpperAdjoint (t + 1) * jr1965DelaySum t) =
        jr1965DelayConstant * (suzukiStandardUpperAdjoint 1 -
          suzukiStandardUpperAdjoint 2) := by
    rw [← heval, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
    dsimp only
    rw [jr1965DelaySum_initial ht.2]
    ring
  unfold upperSourcePairingFor
  rw [show (2 : ℝ) - 1 = 1 by norm_num, hi, jr1965DelaySum_initial le_rfl]
  calc
    _ = jr1965DelayConstant * suzukiStandardUpperAdjoint 1 := by ring
    _ = 2 := by
      rw [suzukiStandardUpperAdjoint_one_eq_exp_neg_eulerMascheroni_unconditional,
        jr1965DelayConstant, mul_assoc, ← Real.exp_add]
      simp
theorem jr1965DelaySum_adjoint_pairing_eq_two {u : ℝ} (hu : 2 ≤ u) :
    upperSourcePairingFor jr1965DelaySum suzukiStandardUpperAdjoint u = 2 := by
  rw [upperSourcePairing_eq_of_integralDDE continuousOn_jr1965DelaySum
    jr1965DelaySum_integral_recurrence
    (fun s hs => suzukiStandardUpperAdjoint_hasDerivAt_dde (by linarith))
    (x := 2) le_rfl hu]
  exact jr1965DelaySum_adjoint_pairing_two
theorem tendsto_jr1965DelaySum_adjoint_window :
    Tendsto (fun s : ℝ => ∫ t in (s - 1)..s,
      suzukiStandardUpperAdjoint (t + 1) * jr1965DelaySum t) atTop (𝓝 0) := by
  have hp := suzukiStandardUpperAdjoint_scaledTail
  unfold SuzukiStandardUpperAdjointScaledTail at hp
  rw [Metric.tendsto_atTop] at hp ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hp 1 zero_lt_one
  let A := jr1965DelayConstant
  have hA : 0 < A := by dsimp [A, jr1965DelayConstant]; positivity
  refine ⟨max N (max 2 ((4 * A + 1) / ε)), ?_⟩
  intro s hs
  have hsN : N ≤ s := (le_max_left _ _).trans hs
  have hs2 : 2 ≤ s := (le_max_left _ _).trans ((le_max_right _ _).trans hs)
  have hse : (4 * A + 1) / ε ≤ s :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hs)
  have hspos : 0 < s := by linarith
  rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
  apply lt_of_le_of_lt
    (intervalIntegral.norm_integral_le_of_norm_le_const (C := 4 * A / s) ?_)
  · rw [show |s - (s - 1)| = 1 by
      rw [show s - (s - 1) = 1 by ring]
      norm_num, mul_one]
    apply (div_lt_iff₀ hspos).2
    have h := (div_le_iff₀ hε).1 hse
    nlinarith
  · intro t ht
    rw [uIoc_of_le (by linarith : s - 1 ≤ s)] at ht
    have htS : s ≤ t + 1 := by linarith [ht.1]
    have htpos : 0 < t + 1 := hspos.trans_le htS
    have hpb := hN (t + 1) (hsN.trans htS)
    have hqnorm : ‖(t + 1) * suzukiStandardUpperAdjoint (t + 1)‖ ≤ 2 := by
      rw [Real.dist_eq, abs_sub_lt_iff] at hpb
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hpb.1, hpb.2]
    have hPnorm := norm_jr1965DelaySum_le (u := t) (by linarith [ht.1])
    rw [show suzukiStandardUpperAdjoint (t + 1) =
        ((t + 1) * suzukiStandardUpperAdjoint (t + 1)) / (t + 1) by field_simp]
    rw [norm_mul, norm_div, Real.norm_eq_abs (t + 1), abs_of_pos htpos]
    calc
      _ ≤ 2 / (t + 1) * (2 * A) := by gcongr
      _ ≤ 2 / s * (2 * A) := by gcongr
      _ = 4 * A / s := by ring
theorem jr1965CommonLimit_eq_one : jr1965CommonLimit = 1 := by
  have hP : Tendsto jr1965DelaySum atTop (𝓝 (2 * jr1965CommonLimit)) := by
    unfold jr1965DelaySum
    simpa only [two_mul] using
      tendsto_jr1965F_commonLimit.add tendsto_jr1965f_commonLimit
  have hp := suzukiStandardUpperAdjoint_scaledTail
  unfold SuzukiStandardUpperAdjointScaledTail at hp
  have hpair : Tendsto
      (upperSourcePairingFor jr1965DelaySum suzukiStandardUpperAdjoint)
      atTop (𝓝 (2 * jr1965CommonLimit)) := by
    unfold upperSourcePairingFor
    simpa only [one_mul, add_zero] using
      (hp.mul hP).add tendsto_jr1965DelaySum_adjoint_window
  have hconst : Tendsto
      (upperSourcePairingFor jr1965DelaySum suzukiStandardUpperAdjoint)
      atTop (𝓝 2) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with u hu
    exact (jr1965DelaySum_adjoint_pairing_eq_two hu).symm
  have := tendsto_nhds_unique hpair hconst
  linarith
theorem abs_jr1965F_sub_one_le_exp {u : ℝ} (hu : 1 ≤ u) :
    |jr1965F u - 1| ≤ jr1965DelayConstant * Real.exp 2 * Real.exp (-u) := by
  simpa only [jr1965CommonLimit_eq_one] using abs_jr1965F_sub_commonLimit_le_exp hu
theorem abs_jr1965f_sub_one_le_exp {u : ℝ} (hu : 1 ≤ u) :
    |jr1965f u - 1| ≤ jr1965DelayConstant * Real.exp 2 * Real.exp (-u) := by
  simpa only [jr1965CommonLimit_eq_one] using abs_jr1965f_sub_commonLimit_le_exp hu
end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
end
end
section
noncomputable section
open Set Filter
open scoped Topology
namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open SwitchingPrinciple.SuzukiLemma144KappaOne
private theorem delayConstant_pos : 0 < jr1965DelayConstant := by
  unfold jr1965DelayConstant
  positivity
def jr1965HatPlus (s : ℝ) : ℝ :=
  if s ≤ 3 then 1 / s ^ 2
  else (jr1965F s - jr1965f (s - 1)) / (jr1965DelayConstant * s)
def jr1965HatMinus (s : ℝ) : ℝ :=
  if s ≤ 2 then 2 / s ^ 2
  else (jr1965F (s - 1) - jr1965f s) / (jr1965DelayConstant * s)
def jr1965Section13HatLayers : Section13HatLayers where
  betaHat := 2
  Tplus := jr1965HatPlus
  Tminus := jr1965HatMinus
theorem jr1965HatPlus_eq {s : ℝ} (hs : 1 < s) :
    jr1965HatPlus s =
      (jr1965F s - jr1965f (s - 1)) / (jr1965DelayConstant * s) := by
  unfold jr1965HatPlus
  split_ifs with h
  · rw [jr1965F_eq_of_le_three h, jr1965f_initial (by linarith)]
    change 1 / s ^ 2 =
      (jr1965DelayConstant / s - 0) / (jr1965DelayConstant * s)
    field_simp [ne_of_gt delayConstant_pos, ne_of_gt (show 0 < s by linarith)]
    ring
  · rfl
theorem jr1965HatMinus_eq {s : ℝ} (hs : 2 ≤ s) :
    jr1965HatMinus s =
      (jr1965F (s - 1) - jr1965f s) / (jr1965DelayConstant * s) := by
  unfold jr1965HatMinus
  split_ifs with h
  · have he : s = 2 := le_antisymm h hs
    subst s
    rw [jr1965f_initial (by norm_num), jr1965F_eq_of_le_three (by norm_num)]
    change 2 / (2 : ℝ) ^ 2 =
      (jr1965DelayConstant / (2 - 1) - 0) / (jr1965DelayConstant * 2)
    field_simp [ne_of_gt delayConstant_pos]
    ring
  · rfl
theorem jr1965HatPlus_pos {s : ℝ} (hs : 0 < s) : 0 < jr1965HatPlus s := by
  unfold jr1965HatPlus
  split_ifs with h
  · positivity
  · exact div_pos (sub_pos.mpr (jr1965f_sub_one_lt_jr1965F (by linarith)))
      (mul_pos delayConstant_pos hs)
theorem jr1965HatMinus_pos {s : ℝ} (hs : 0 < s) : 0 < jr1965HatMinus s := by
  unfold jr1965HatMinus
  split_ifs with h
  · positivity
  · apply div_pos _ (mul_pos delayConstant_pos hs)
    exact sub_pos.mpr ((jr1965f_lt_jr1965F hs).trans_le
      (antitoneOn_jr1965F (by change 0 < s - 1; linarith) hs (by linarith)))
theorem continuousOn_jr1965HatPlus : ContinuousOn jr1965HatPlus (Ioi 0) := by
  apply h2Sieve_continuousOn_hat_piecewise
  · apply ContinuousOn.div
    · apply (continuousOn_jr1965F.mono (fun x hx => by
        change 0 < x; change 3 ≤ x at hx; linarith)).sub
      exact continuousOn_jr1965f.comp (continuousOn_id.sub continuousOn_const)
        (fun x hx => by change 0 < x - 1; change 3 ≤ x at hx; linarith)
    · exact continuousOn_const.mul continuousOn_id
    · intro x hx
      exact mul_ne_zero (ne_of_gt delayConstant_pos) (by
        change 3 ≤ x at hx; linarith)
  · simpa [jr1965HatPlus] using (jr1965HatPlus_eq (s := 3) (by norm_num))
theorem continuousOn_jr1965HatMinus : ContinuousOn jr1965HatMinus (Ioi 0) := by
  apply h2Sieve_continuousOn_hat_piecewise
  · apply ContinuousOn.div
    · apply ContinuousOn.sub
      · exact continuousOn_jr1965F.comp (continuousOn_id.sub continuousOn_const)
          (fun x hx => by change 0 < x - 1; change 2 ≤ x at hx; linarith)
      · exact continuousOn_jr1965f.mono (fun x hx => by
          change 0 < x; change 2 ≤ x at hx; linarith)
    · exact continuousOn_const.mul continuousOn_id
    · intro x hx
      exact mul_ne_zero (ne_of_gt delayConstant_pos) (by
        change 2 ≤ x at hx; linarith)
  · simpa [jr1965HatMinus] using (jr1965HatMinus_eq (s := 2) (by norm_num))
theorem hasDerivAt_jr1965F_hat {s : ℝ} (hs : 0 < s) :
    HasDerivAt jr1965F (-jr1965DelayConstant * jr1965HatPlus s) s := by
  by_cases h : 2 < s
  · rw [jr1965HatPlus_eq (by linarith)]
    apply (hasDerivAt_jr1965F h).congr_deriv
    field_simp [ne_of_gt delayConstant_pos, ne_of_gt hs]
    ring
  · have hd := (hasDerivAt_const s jr1965DelayConstant).div
      (hasDerivAt_id s) (ne_of_gt hs)
    have he : jr1965F =ᶠ[𝓝 s] (fun x : ℝ => jr1965DelayConstant / x) := by
      filter_upwards [eventually_lt_nhds (show s < 3 by linarith)] with x hx
      exact jr1965F_eq_of_le_three hx.le
    apply (hd.congr_of_eventuallyEq he).congr_deriv
    simp only [jr1965HatPlus, if_pos (show s ≤ 3 by linarith), id_eq]
    ring
theorem hasDerivAt_jr1965f_hat {s : ℝ} (hs : 2 < s) :
    HasDerivAt jr1965f (jr1965DelayConstant * jr1965HatMinus s) s := by
  rw [jr1965HatMinus_eq hs.le]
  apply (hasDerivAt_jr1965f hs).congr_deriv
  field_simp [ne_of_gt delayConstant_pos, ne_of_gt (show 0 < s by linarith)]
theorem hasDerivAt_weighted_jr1965HatPlus {s : ℝ} (hs : 3 < s) :
    HasDerivAt (fun x => x ^ 2 * jr1965HatPlus x)
      (-s * jr1965HatMinus (s - 1)) s := by
  have hdF := hasDerivAt_mul_jr1965F (show 2 < s by linarith)
  have hdf := (hasDerivAt_jr1965f_hat (show 2 < s - 1 by linarith)).comp s
    ((hasDerivAt_id s).sub_const 1)
  have hd := (hdF.sub ((hasDerivAt_id s).mul hdf)).div_const jr1965DelayConstant
  have he : (fun x => x ^ 2 * jr1965HatPlus x) =ᶠ[𝓝 s]
      (fun x => (x * jr1965F x - x * jr1965f (x - 1)) / jr1965DelayConstant) := by
    filter_upwards [eventually_gt_nhds (show 1 < s by linarith)] with x hx
    rw [jr1965HatPlus_eq hx]
    field_simp [ne_of_gt delayConstant_pos, ne_of_gt (show 0 < x by linarith)]
  apply (hd.congr_of_eventuallyEq he).congr_deriv
  dsimp
  field_simp [ne_of_gt delayConstant_pos]
  ring
theorem hasDerivAt_weighted_jr1965HatMinus {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun x => x ^ 2 * jr1965HatMinus x)
      (-s * jr1965HatPlus (s - 1)) s := by
  have hdF := (hasDerivAt_jr1965F_hat (show 0 < s - 1 by linarith)).comp s
    ((hasDerivAt_id s).sub_const 1)
  have hdf := hasDerivAt_mul_jr1965f hs
  have hd := (((hasDerivAt_id s).mul hdF).sub hdf).div_const jr1965DelayConstant
  have he : (fun x => x ^ 2 * jr1965HatMinus x) =ᶠ[𝓝 s]
      (fun x => (x * jr1965F (x - 1) - x * jr1965f x) / jr1965DelayConstant) := by
    filter_upwards [eventually_gt_nhds hs] with x hx
    rw [jr1965HatMinus_eq hx.le]
    field_simp [ne_of_gt delayConstant_pos, ne_of_gt (show 0 < x by linarith)]
  apply (hd.congr_of_eventuallyEq he).congr_deriv
  dsimp
  field_simp [ne_of_gt delayConstant_pos]
  ring
private theorem abs_delay_sub_shift_le {g h : ℝ → ℝ}
    (hg : ∀ u, 1 ≤ u →
      |g u - 1| ≤ jr1965DelayConstant * Real.exp 2 * Real.exp (-u))
    (hh : ∀ u, 1 ≤ u →
      |h u - 1| ≤ jr1965DelayConstant * Real.exp 2 * Real.exp (-u))
    {s : ℝ} (hs : 2 ≤ s) :
    |g s - h (s - 1)| ≤
      jr1965DelayConstant * (Real.exp 2 * (1 + Real.exp 1)) * Real.exp (-s) := by
  calc
    |g s - h (s - 1)| = |(g s - 1) - (h (s - 1) - 1)| := by congr 1; ring
    _ ≤ |g s - 1| + |h (s - 1) - 1| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        (abs_sub_le (g s - 1) 0 (h (s - 1) - 1))
    _ ≤ jr1965DelayConstant * Real.exp 2 * Real.exp (-s) +
        jr1965DelayConstant * Real.exp 2 * Real.exp (-(s - 1)) :=
      add_le_add (hg s (by linarith)) (hh (s - 1) (by linarith))
    _ = _ := by
      rw [show -(s - 1) = -s + 1 by ring, Real.exp_add]
      ring
private theorem div_delay_exp_bound {n s : ℝ} (hs : 2 ≤ s)
    (hn : |n| ≤ jr1965DelayConstant *
      (Real.exp 2 * (1 + Real.exp 1)) * Real.exp (-s)) :
    |n / (jr1965DelayConstant * s)| ≤
      (Real.exp 2 * (1 + Real.exp 1)) * Real.exp (-s) := by
  have hC : 0 ≤ (Real.exp 2 * (1 + Real.exp 1)) * Real.exp (-s) := by positivity
  rw [abs_div, abs_of_pos (mul_pos delayConstant_pos (by linarith))]
  apply (div_le_iff₀ (mul_pos delayConstant_pos (by linarith))).2
  calc
    |n| ≤ jr1965DelayConstant * ((Real.exp 2 * (1 + Real.exp 1)) * Real.exp (-s)) :=
      hn.trans_eq (by ring)
    _ ≤ (jr1965DelayConstant * ((Real.exp 2 * (1 + Real.exp 1)) * Real.exp (-s))) *
        s := le_mul_of_one_le_right (mul_nonneg delayConstant_pos.le hC) (by linarith)
    _ = _ := by ring
theorem abs_jr1965HatPlus_le_exp {s : ℝ} (hs : 2 ≤ s) :
    |jr1965HatPlus s| ≤ (Real.exp 2 * (1 + Real.exp 1)) * Real.exp (-s) := by
  rw [jr1965HatPlus_eq (by linarith)]
  exact div_delay_exp_bound hs (abs_delay_sub_shift_le
    (fun _ hu => abs_jr1965F_sub_one_le_exp hu)
    (fun _ hu => abs_jr1965f_sub_one_le_exp hu) hs)
theorem abs_jr1965HatMinus_le_exp {s : ℝ} (hs : 2 ≤ s) :
    |jr1965HatMinus s| ≤ (Real.exp 2 * (1 + Real.exp 1)) * Real.exp (-s) := by
  rw [jr1965HatMinus_eq hs]
  apply div_delay_exp_bound hs
  rw [abs_sub_comm]
  exact abs_delay_sub_shift_le
    (fun _ hu => abs_jr1965f_sub_one_le_exp hu)
    (fun _ hu => abs_jr1965F_sub_one_le_exp hu) hs
theorem jr1965Section13HatLayers_exponentialDecay :
    Section13HatExponentialDecay jr1965Section13HatLayers := by
  intro sign
  refine ⟨Real.exp 2 * (1 + Real.exp 1), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs
  cases sign
  · exact abs_jr1965HatPlus_le_exp hs
  · exact abs_jr1965HatMinus_le_exp hs
theorem tendsto_weighted_jr1965Section13HatLayers (sign : ErrorSign) :
    Tendsto (weightedHat jr1965Section13HatLayers sign) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := jr1965Section13HatLayers_exponentialDecay sign
  have hlim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul C
  simp only [mul_zero] at hlim
  apply squeeze_zero_norm' _ hlim
  filter_upwards [hC] with s hs
  rw [Real.norm_eq_abs, weightedHat, abs_mul, abs_of_nonneg (sq_nonneg s)]
  calc
    s ^ 2 * |jr1965Section13HatLayers.T sign s| ≤
        s ^ 2 * (C * Real.exp (-s)) := mul_le_mul_of_nonneg_left hs (sq_nonneg s)
    _ = C * (s ^ 2 * Real.exp (-s)) := by ring
theorem jr1965Section13HatSourceContract :
    Section13HatSourceContract jr1965Section13HatLayers where
  betaHat_eq := rfl
  beta_gt_one := by norm_num
  continuous := by
    intro sign
    cases sign
    · exact continuousOn_jr1965HatPlus
    · exact continuousOn_jr1965HatMinus
  positive := by
    intro sign s hs
    cases sign
    · exact jr1965HatPlus_pos hs
    · exact jr1965HatMinus_pos hs
  initial_plus := by
    intro s hs hs3
    change s ^ 2 * jr1965HatPlus s = 2 - 1
    rw [jr1965HatPlus, if_pos (show s ≤ 3 by linarith)]
    field_simp
    norm_num
  initial_minus := by
    intro s hs hs2
    change s ^ 2 * jr1965HatMinus s = 2
    rw [jr1965HatMinus, if_pos hs2]
    field_simp
  dde := by
    intro sign s hs
    cases sign
    · exact hasDerivAt_weighted_jr1965HatPlus (by norm_num [ErrorSign.epsilon] at hs ⊢; exact hs)
    · exact hasDerivAt_weighted_jr1965HatMinus (by simpa [ErrorSign.epsilon] using hs)
  weighted_tendsto_zero := tendsto_weighted_jr1965Section13HatLayers
  t5 := jr1965Section13HatLayers_exponentialDecay
end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
end
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne
open scoped Classical
namespace JR
export JurkatRichert1965ChenGammaOneQOne
  (jr1965DelayConstant jr1965F jr1965f jr1965HatPlus jr1965HatMinus
    jr1965Section13HatLayers jr1965Section13HatSourceContract
    jr1965HatPlus_eq jr1965HatMinus_eq
    abs_jr1965F_sub_one_le_exp abs_jr1965f_sub_one_le_exp)
end JR
noncomputable def jrHatDecayConstant : ℝ := Real.exp 2 * (1 + Real.exp 1)
theorem jrHatDecayConstant_pos : 0 < jrHatDecayConstant := by
  unfold jrHatDecayConstant
  positivity
private theorem shift_difference_bound (g h : ℝ → ℝ)
    (hg : ∀ t : ℝ, 1 ≤ t →
      |g t - 1| ≤ JR.jr1965DelayConstant * Real.exp 2 * Real.exp (-t))
    (hh : ∀ t : ℝ, 1 ≤ t →
      |h t - 1| ≤ JR.jr1965DelayConstant * Real.exp 2 * Real.exp (-t))
    {s : ℝ} (hs : 2 ≤ s) :
    g s - h (s - 1) ≤
      JR.jr1965DelayConstant * (jrHatDecayConstant * Real.exp (-s)) := by
  have hg' := (abs_le.mp (hg s (by linarith))).2
  have hh' := (abs_le.mp (hh (s - 1) (by linarith))).1
  have he : JR.jr1965DelayConstant * Real.exp 2 * Real.exp (-s) +
      JR.jr1965DelayConstant * Real.exp 2 * Real.exp (-(s - 1)) =
        JR.jr1965DelayConstant * (jrHatDecayConstant * Real.exp (-s)) := by
    rw [show -(s - 1) = -s + 1 by ring, Real.exp_add]
    unfold jrHatDecayConstant
    ring
  linarith
theorem jr_hat_mul_coordinate_le_exp (sign : ErrorSign) {s : ℝ} (hs : 2 ≤ s) :
    s * JR.jr1965Section13HatLayers.T sign s ≤
      jrHatDecayConstant * Real.exp (-s) := by
  have hc : 0 < JR.jr1965DelayConstant := by
    unfold JR.jr1965DelayConstant
    positivity
  have hs0 : 0 < s := by linarith
  have hplus := shift_difference_bound JR.jr1965F JR.jr1965f
    (fun _ ht => JR.abs_jr1965F_sub_one_le_exp ht)
    (fun _ ht => JR.abs_jr1965f_sub_one_le_exp ht) hs
  cases sign with
  | plus =>
      change s * JR.jr1965HatPlus s ≤ _
      rw [JR.jr1965HatPlus_eq (by linarith)]
      have heq : s * ((JR.jr1965F s - JR.jr1965f (s - 1)) /
          (JR.jr1965DelayConstant * s)) =
          (JR.jr1965F s - JR.jr1965f (s - 1)) / JR.jr1965DelayConstant := by
        field_simp
      rw [heq]
      exact (div_le_iff₀ hc).mpr (hplus.trans_eq (mul_comm _ _))
  | minus =>
      change s * JR.jr1965HatMinus s ≤ _
      rw [JR.jr1965HatMinus_eq hs]
      have hF := (abs_le.mp (JR.abs_jr1965F_sub_one_le_exp
        (show 1 ≤ s - 1 by linarith))).2
      have hf := (abs_le.mp (JR.abs_jr1965f_sub_one_le_exp
        (show 1 ≤ s by linarith))).1
      have hn : JR.jr1965F (s - 1) - JR.jr1965f s ≤
          JR.jr1965DelayConstant * (jrHatDecayConstant * Real.exp (-s)) := by
        have he : JR.jr1965DelayConstant * Real.exp 2 * Real.exp (-(s - 1)) +
            JR.jr1965DelayConstant * Real.exp 2 * Real.exp (-s) =
              JR.jr1965DelayConstant * (jrHatDecayConstant * Real.exp (-s)) := by
          rw [show -(s - 1) = -s + 1 by ring, Real.exp_add]
          unfold jrHatDecayConstant
          ring
        linarith
      have heq : s * ((JR.jr1965F (s - 1) - JR.jr1965f s) /
          (JR.jr1965DelayConstant * s)) =
          (JR.jr1965F (s - 1) - JR.jr1965f s) / JR.jr1965DelayConstant := by
        field_simp
      rw [heq]
      exact (div_le_iff₀ hc).mpr (hn.trans_eq (mul_comm _ _))
theorem exists_jr_finiteSourceLayer_exp_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ (N : ℕ) (s : ℝ), 1 ≤ N → 2 ≤ s →
      s ∈ KappaOneModel.parityDomain 2 N →
      finiteSourceLayer 1 2 N s ≤ A * Real.exp (-s) := by
  obtain ⟨C, hC, h⟩ := finiteSourceLayer_le_uniform_mul_hat
    (lemma132_finiteLayerHatUniform_slack JR.jr1965Section13HatSourceContract)
  refine ⟨C * jrHatDecayConstant, mul_pos (by linarith) jrHatDecayConstant_pos, ?_⟩
  intro N s hN hs hdom
  exact (h N s hN (by linarith) hdom).trans
    ((mul_le_mul_of_nonneg_left (jr_hat_mul_coordinate_le_exp _ hs)
      (by linarith : 0 ≤ C)).trans_eq (by ring))
end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
end
section
namespace AnalyticNumberTheory.Sieve
open Real BoundingSieve
open scoped Classical
noncomputable def sieveProductPrimeFactors (S : BoundingSieve) : ℝ :=
  ∏ p ∈ S.prodPrimes.primeFactors, (1 - S.nu p)
end AnalyticNumberTheory.Sieve
end
section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
noncomputable def upperSuzukiUnnormalizedLayer
    (S : BoundingSieve) (D z k : ℕ) : ℝ :=
  ∑ q ∈ suzukiSupportedBelow S z,
    S.nu q * sourceDiscreteEuler S q *
      upperRosserBoundaryChainsFixedDepthDensity S.nu D q
        ((suzukiSupportedBelow S z).filter (fun p => q < p)) k
private theorem upperSuzukiUnnormalizedLayer_succ
    (S : BoundingSieve) (D z k : ℕ) :
    upperSuzukiUnnormalizedLayer S D z (k + 1) =
      ∑ p₀ ∈ (suzukiSupportedBelow S z).filter (fun p => p ^ 3 < D),
        S.nu p₀ * ∑ p₁ ∈ suzukiSupportedBelow S p₀,
          S.nu p₁ * upperSuzukiUnnormalizedLayer S
            (D ⌈/⌉ (p₀ * p₁)) p₁ k := by
  classical
  let Z := suzukiSupportedBelow S z
  unfold upperSuzukiUnnormalizedLayer
  change (∑ q ∈ Z,
      S.nu q * sourceDiscreteEuler S q *
        upperRosserBoundaryChainsFixedDepthDensity S.nu D q
          (Z.filter (fun p => q < p)) (k + 1)) = _
  have hexpand (q : ℕ) (hq : q ∈ Z) :
      upperRosserBoundaryChainsFixedDepthDensity S.nu D q
          (Z.filter (fun p => q < p)) (k + 1) =
        ∑ p₀ ∈ Z.filter (fun p => q < p),
          ∑ p₁ ∈ (Z.filter (fun p => q < p)).filter
              (fun p₁ => p₁ < p₀ ∧ p₀ ^ 3 < D),
            S.nu p₀ * S.nu p₁ *
              upperRosserBoundaryChainsFixedDepthDensity S.nu
                (D ⌈/⌉ (p₀ * p₁)) q
                ((Z.filter (fun p => q < p)).filter (fun p => p < p₁)) k := by
    apply upperRosserBoundaryChainsFixedDepthDensity_succ S.nu
    · simp
    · exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    · intro p hp
      exact Nat.prime_of_mem_primeFactors
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    · intro p hp
      exact (Finset.mem_filter.mp hp).2.le
  have hrewrite :
      (∑ q ∈ Z,
        S.nu q * sourceDiscreteEuler S q *
          upperRosserBoundaryChainsFixedDepthDensity S.nu D q
            (Z.filter (fun p => q < p)) (k + 1)) =
      ∑ q ∈ Z,
        S.nu q * sourceDiscreteEuler S q *
          (∑ p₀ ∈ Z.filter (fun p => q < p),
            ∑ p₁ ∈ (Z.filter (fun p => q < p)).filter
                (fun p₁ => p₁ < p₀ ∧ p₀ ^ 3 < D),
              S.nu p₀ * S.nu p₁ *
                upperRosserBoundaryChainsFixedDepthDensity S.nu
                  (D ⌈/⌉ (p₀ * p₁)) q
                  ((Z.filter (fun p => q < p)).filter (fun p => p < p₁)) k) := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [hexpand q hq]
  rw [hrewrite]
  change (∑ q ∈ Z,
      S.nu q * sourceDiscreteEuler S q *
        (∑ p₀ ∈ Z.filter (fun p => q < p),
          ∑ p₁ ∈ (Z.filter (fun p => q < p)).filter
              (fun p₁ => p₁ < p₀ ∧ p₀ ^ 3 < D),
            S.nu p₀ * S.nu p₁ *
              upperRosserBoundaryChainsFixedDepthDensity S.nu
                (D ⌈/⌉ (p₀ * p₁)) q
                ((Z.filter (fun p => q < p)).filter (fun p => p < p₁)) k)) = _
  simp_rw [Finset.mul_sum]
  calc
    _ = ∑ p₀ ∈ Z,
          ∑ q ∈ Z.filter (fun q => q < p₀),
            ∑ p₁ ∈ (Z.filter (fun p => q < p)).filter
                (fun p₁ => p₁ < p₀ ∧ p₀ ^ 3 < D),
              S.nu q * sourceDiscreteEuler S q *
                (S.nu p₀ * S.nu p₁ *
                  upperRosserBoundaryChainsFixedDepthDensity S.nu
                    (D ⌈/⌉ (p₀ * p₁)) q
                    ((Z.filter (fun p => q < p)).filter (fun p => p < p₁)) k) := by
          apply Finset.sum_comm'
          intro q p₀
          simp only [Finset.mem_filter]
          tauto
    _ = ∑ p₀ ∈ Z,
          ∑ p₁ ∈ Z.filter (fun p₁ => p₁ < p₀ ∧ p₀ ^ 3 < D),
            ∑ q ∈ Z.filter (fun q => q < p₁),
              S.nu q * sourceDiscreteEuler S q *
                (S.nu p₀ * S.nu p₁ *
                  upperRosserBoundaryChainsFixedDepthDensity S.nu
                    (D ⌈/⌉ (p₀ * p₁)) q
                    ((Z.filter (fun p => q < p)).filter (fun p => p < p₁)) k) := by
          apply Finset.sum_congr rfl
          intro p₀ hp₀
          apply Finset.sum_comm'
          intro q p₁
          constructor
          · intro h
            rcases h with ⟨hq, hp₁⟩
            have hq' := Finset.mem_filter.mp hq
            have hp₁' := Finset.mem_filter.mp hp₁
            have hp₁base := Finset.mem_filter.mp hp₁'.1
            exact ⟨Finset.mem_filter.mpr ⟨hq'.1, hp₁base.2⟩,
              Finset.mem_filter.mpr ⟨hp₁base.1, hp₁'.2⟩⟩
          · intro h
            rcases h with ⟨hq, hp₁⟩
            have hq' := Finset.mem_filter.mp hq
            have hp₁' := Finset.mem_filter.mp hp₁
            exact ⟨Finset.mem_filter.mpr ⟨hq'.1, hq'.2.trans hp₁'.2.1⟩,
              Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨hp₁'.1, hq'.2⟩, hp₁'.2⟩⟩
    _ = ∑ p₀ ∈ Z.filter (fun p => p ^ 3 < D),
          S.nu p₀ * ∑ p₁ ∈ suzukiSupportedBelow S p₀,
            S.nu p₁ *
              (∑ q ∈ suzukiSupportedBelow S p₁,
                S.nu q * sourceDiscreteEuler S q *
                  upperRosserBoundaryChainsFixedDepthDensity S.nu
                    (D ⌈/⌉ (p₀ * p₁)) q
                    ((suzukiSupportedBelow S p₁).filter (fun p => q < p)) k) := by
          rw [Finset.sum_filter]
          simp_rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p₀ hp₀
          have hp₀z : p₀ < z := (Finset.mem_filter.mp hp₀).2
          by_cases hcut : p₀ ^ 3 < D
          · rw [if_pos hcut]
            apply Finset.sum_congr
            · ext p₁
              simp only [Z, suzukiSupportedBelow, Finset.mem_filter]
              constructor
              · rintro ⟨⟨hp₁S, hp₁z⟩, hp₁p₀, _⟩
                exact ⟨hp₁S, hp₁p₀⟩
              · rintro ⟨hp₁S, hp₁p₀⟩
                exact ⟨⟨hp₁S, hp₁p₀.trans hp₀z⟩,
                  hp₁p₀, hcut⟩
            · intro p₁ hp₁
              have hp₁p₀ : p₁ < p₀ := (Finset.mem_filter.mp hp₁).2
              have hp₁z : p₁ < z := hp₁p₀.trans hp₀z
              apply Finset.sum_congr
              · ext q
                simp only [Z, suzukiSupportedBelow, Finset.mem_filter]
                constructor
                · rintro ⟨⟨hqS, hqz⟩, hqp₁⟩
                  exact ⟨hqS, hqp₁⟩
                · rintro ⟨hqS, hqp₁⟩
                  exact ⟨⟨hqS, hqp₁.trans hp₁z⟩,
                    hqp₁⟩
              · intro q hq
                have hcarrier :
                    (Z.filter (fun p => q < p)).filter (fun p => p < p₁) =
                      (suzukiSupportedBelow S p₁).filter (fun p => q < p) := by
                  ext p
                  simp only [Z, suzukiSupportedBelow, Finset.mem_filter]
                  constructor
                  · rintro ⟨⟨⟨hpS, hpz⟩, hqp⟩, hpp₁⟩
                    exact ⟨⟨hpS, hpp₁⟩, hqp⟩
                  · rintro ⟨⟨hpS, hpp₁⟩, hqp⟩
                    exact ⟨⟨⟨hpS, hpp₁.trans hp₁z⟩, hqp⟩, hpp₁⟩
                rw [hcarrier]
                ring
          · rw [if_neg hcut]
            apply Finset.sum_eq_zero
            intro p₁ hp₁
            exact False.elim (hcut (Finset.mem_filter.mp hp₁).2.2)
    _ = _ := by
          simp_rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p₀ hp₀
          apply Finset.sum_congr rfl
          intro p₁ hp₁
          rfl
theorem suzukiSourceV_odd_eq_upperSuzukiUnnormalizedLayer
    (S : BoundingSieve) (D z k : ℕ) (hD : 1 < D) :
    suzukiSourceV S (2 * k + 1) D z =
      upperSuzukiUnnormalizedLayer S D z k := by
  induction k generalizing D z with
  | zero =>
      classical
      rw [show 2 * 0 + 1 = 1 by omega, suzukiSourceV_one]
      change (∑ q ∈ (suzukiSupportedBelow S z).filter (fun q => D ≤ q ^ 3),
          S.nu q * sourceDiscreteEuler S q) =
        ∑ q ∈ suzukiSupportedBelow S z,
          S.nu q * sourceDiscreteEuler S q *
            upperRosserBoundaryChainsFixedDepthDensity S.nu D q
              ((suzukiSupportedBelow S z).filter (fun p => q < p)) 0
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro q hq
      have hqprime : q.Prime :=
        Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      rw [upperRosserBoundaryChainsFixedDepthDensity_zero S.nu hD
        (by simp) hqprime]
      · by_cases hcube : D ≤ q ^ 3 <;> simp [hcube]
      · intro p hp
        exact (Finset.mem_filter.mp hp).2.le
  | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega,
        suzukiSourceV_odd_succ_eq_upper_only S (by omega)
          (show Odd (2 * k + 3) from ⟨k + 1, by omega⟩)]
      rw [upperSuzukiUnnormalizedLayer_succ]
      apply Finset.sum_congr rfl
      intro p₀ hp₀
      apply congrArg (fun x : ℝ => S.nu p₀ * x)
      rw [suzukiSourceV_succ_eq_unrestricted S (by omega)
        (by
          intro hodd
          exact (Nat.not_odd_iff_even.mpr
            (show Even (2 * k + 2) from ⟨k + 1, by omega⟩) hodd).elim)]
      apply Finset.sum_congr rfl
      intro p₁ hp₁
      have hp₀pos : 0 < p₀ := (Nat.prime_of_mem_primeFactors
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp₀).1).1).pos
      have hp₁prime : p₁.Prime := Nat.prime_of_mem_primeFactors
        (Finset.mem_filter.mp hp₁).1
      have hDres : 1 < (D ⌈/⌉ p₀) ⌈/⌉ p₁ := by
        have hcut : p₀ ^ 3 < D := (Finset.mem_filter.mp hp₀).2
        have hp₁p₀ : p₁ < p₀ := (Finset.mem_filter.mp hp₁).2
        have hle : p₀ ≤ (D ⌈/⌉ p₀) ⌈/⌉ p₁ := by
          by_contra hn
          have hc : (D ⌈/⌉ p₀) ⌈/⌉ p₁ < p₀ := Nat.lt_of_not_ge hn
          have hmul₁ := (ceilDiv_le_iff_le_mul hp₁prime.pos).1 hc.le
          have hmul₀ := (ceilDiv_le_iff_le_mul hp₀pos).1 hmul₁
          have hp₁le : p₁ ≤ p₀ := hp₁p₀.le
          nlinarith [hp₁prime.two_le]
        exact hp₁prime.one_lt.trans_le (hp₁p₀.le.trans hle)
      rw [ih ((D ⌈/⌉ p₀) ⌈/⌉ p₁) p₁ hDres,
        h2Sieve_upper_ceilDiv_ceilDiv_eq hp₀pos hp₁prime.pos]
theorem suzukiActualT_odd_eq_sum_upperSuzukiUnnormalizedLayers
    (S : BoundingSieve) (D z m : ℕ) (hD : 1 < D) :
    suzukiActualT S (2 * m + 1) D z =
      ∑ k ∈ Finset.range (m + 1), upperSuzukiUnnormalizedLayer S D z k := by
  induction m with
  | zero =>
      rw [show 2 * 0 + 1 = 1 by omega, suzukiActualT_one,
        suzukiSourceV_odd_eq_upperSuzukiUnnormalizedLayer S D z 0 hD]
      simp
  | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega,
        suzukiActualT_add_two]
      have hlayer : suzukiSourceV S (2 * m + 1 + 2) D z =
          upperSuzukiUnnormalizedLayer S D z (m + 1) := by
        simpa only [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega] using
          suzukiSourceV_odd_eq_upperSuzukiUnnormalizedLayer S D z (m + 1) hD
      rw [hlayer, ih]
      simpa only [add_comm] using (Finset.sum_range_succ
        (fun k => upperSuzukiUnnormalizedLayer S D z k) (m + 1)).symm
end MathlibNt.SieveTheory
end
section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
private theorem upper_euler_product_split_at
    (S : BoundingSieve) {q : ℕ} (hq : q ∈ S.prodPrimes.primeFactors) :
    (∏ p ∈ S.prodPrimes.primeFactors, (1 - S.nu p)) =
      sourceDiscreteEuler S q * (1 - S.nu q) *
        ∏ p ∈ S.prodPrimes.primeFactors.filter (fun p => q < p),
          (1 - S.nu p) := by
  classical
  let P := S.prodPrimes.primeFactors
  let L := P.filter (fun p => p < q)
  let U := P.filter (fun p => q < p)
  have hrest : P.filter (fun p => ¬p < q) = insert q U := by
    ext p
    simp only [P, U, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hpP, hpq⟩
      by_cases hpqeq : p = q
      · exact Or.inl hpqeq
      · exact Or.inr ⟨hpP,
          Nat.lt_of_le_of_ne (Nat.le_of_not_gt hpq) (fun h => hpqeq h.symm)⟩
    · rintro (rfl | ⟨hpP, hqp⟩)
      · exact ⟨hq, by omega⟩
      · exact ⟨hpP, by omega⟩
  have hqU : q ∉ U := by simp [U]
  calc
    (∏ p ∈ P, (1 - S.nu p)) =
        (∏ p ∈ L, (1 - S.nu p)) *
          ∏ p ∈ P.filter (fun p => ¬p < q), (1 - S.nu p) :=
      (Finset.prod_filter_mul_prod_filter_not P (fun p => p < q)
        (fun p => 1 - S.nu p)).symm
    _ = (∏ p ∈ L, (1 - S.nu p)) *
          ((1 - S.nu q) * ∏ p ∈ U, (1 - S.nu p)) := by
      rw [hrest, Finset.prod_insert hqU]
    _ = sourceDiscreteEuler S q * (1 - S.nu q) *
          ∏ p ∈ P.filter (fun p => q < p), (1 - S.nu p) := by
      unfold sourceDiscreteEuler suzukiSupportedBelow
      ring
private theorem upper_relative_depth_mul_fullEuler
    (S : BoundingSieve) {D q k : ℕ}
    (hq : q ∈ S.prodPrimes.primeFactors) :
    (S.nu q / (1 - S.nu q)) *
        upperRosserBoundaryChainsFixedDepthRelativeDensity S.nu D q
          (S.prodPrimes.primeFactors.filter (fun p => q < p)) k *
        (∏ p ∈ S.prodPrimes.primeFactors, (1 - S.nu p)) =
      S.nu q * sourceDiscreteEuler S q *
        upperRosserBoundaryChainsFixedDepthDensity S.nu D q
          (S.prodPrimes.primeFactors.filter (fun p => q < p)) k := by
  have hqfactor : 1 - S.nu q ≠ 0 := h2Sieve_upper_euler_factor_ne_zero S hq
  have htailfactor :
      (∏ p ∈ S.prodPrimes.primeFactors.filter (fun p => q < p),
        (1 - S.nu p)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact h2Sieve_upper_euler_factor_ne_zero S (Finset.mem_filter.mp hp).1
  unfold upperRosserBoundaryChainsFixedDepthRelativeDensity
  rw [upper_euler_product_split_at S hq]
  field_simp [hqfactor, htailfactor]
private theorem upper_boundary_depth_sum_extend_to_support
    (S : BoundingSieve) (D q : ℕ) :
    (∑ k ∈ Finset.range
        ((S.prodPrimes.primeFactors.filter (fun p => q < p)).card + 1),
      upperRosserBoundaryChainsFixedDepthDensity S.nu D q
        (S.prodPrimes.primeFactors.filter (fun p => q < p)) k) =
      ∑ k ∈ Finset.range (S.prodPrimes.primeFactors.card + 1),
        upperRosserBoundaryChainsFixedDepthDensity S.nu D q
          (S.prodPrimes.primeFactors.filter (fun p => q < p)) k := by
  apply Finset.sum_subset
  · apply Finset.range_mono
    exact Nat.add_le_add_right
      (Finset.card_le_card (Finset.filter_subset (fun p => q < p)
        S.prodPrimes.primeFactors)) 1
  · intro k hkBig hkSmall
    apply upperRosserBoundaryChainsFixedDepthDensity_eq_zero_of_card_lt
    simp only [Finset.mem_range] at hkBig hkSmall
    omega
theorem mainSum_upperRosserWeight_eq_sieveProduct_add_suzukiActualT
    (S : BoundingSieve) (D z : ℕ) (hD : 1 < D)
    (hlevel : ∀ p ∈ S.prodPrimes.primeFactors, p < D)
    (hz : ∀ p ∈ S.prodPrimes.primeFactors, p < z) :
    S.mainSum (LinearSieve.upperRosserWeight S.prodPrimes D) =
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S +
        suzukiActualT S (2 * S.prodPrimes.primeFactors.card + 1) D z := by
  classical
  let P := S.prodPrimes.primeFactors
  let V := ∏ p ∈ P, (1 - S.nu p)
  have hprime : ∀ p ∈ P, p.Prime :=
    fun p hp => Nat.prime_of_mem_primeFactors hp
  have hfactor : ∀ p ∈ P, 1 - S.nu p ≠ 0 :=
    fun _ hp => h2Sieve_upper_euler_factor_ne_zero S hp
  have hV : V ≠ 0 := Finset.prod_ne_zero_iff.mpr hfactor
  have hratio :=
    LinearSieve.upperRosserSetDensityRatio_eq_one_add_sum_relativeBoundaryDepths
      S.nu P hD hprime hlevel hfactor
  have hterm (q : ℕ) (hq : q ∈ P) :
      (S.nu q / (1 - S.nu q) *
          ∑ k ∈ Finset.range ((P.filter (fun p => q < p)).card + 1),
            upperRosserBoundaryChainsFixedDepthRelativeDensity S.nu D q
              (P.filter (fun p => q < p)) k) * V =
        S.nu q * sourceDiscreteEuler S q *
          ∑ k ∈ Finset.range (P.card + 1),
            upperRosserBoundaryChainsFixedDepthDensity S.nu D q
              (P.filter (fun p => q < p)) k := by
    calc
      (S.nu q / (1 - S.nu q) *
          ∑ k ∈ Finset.range ((P.filter (fun p => q < p)).card + 1),
            upperRosserBoundaryChainsFixedDepthRelativeDensity S.nu D q
              (P.filter (fun p => q < p)) k) * V =
          ∑ k ∈ Finset.range ((P.filter (fun p => q < p)).card + 1),
            (S.nu q / (1 - S.nu q)) *
              upperRosserBoundaryChainsFixedDepthRelativeDensity S.nu D q
                (P.filter (fun p => q < p)) k * V := by
            rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ k ∈ Finset.range ((P.filter (fun p => q < p)).card + 1),
            S.nu q * sourceDiscreteEuler S q *
              upperRosserBoundaryChainsFixedDepthDensity S.nu D q
                (P.filter (fun p => q < p)) k := by
            apply Finset.sum_congr rfl
            intro k hk
            exact upper_relative_depth_mul_fullEuler S hq
      _ = S.nu q * sourceDiscreteEuler S q *
          ∑ k ∈ Finset.range (P.card + 1),
            upperRosserBoundaryChainsFixedDepthDensity S.nu D q
              (P.filter (fun p => q < p)) k := by
            rw [← Finset.mul_sum,
              upper_boundary_depth_sum_extend_to_support S D q]
  have hdensity :
      LinearSieve.upperRosserSetDensitySum S.nu D P =
        V + ∑ q ∈ P,
          S.nu q * sourceDiscreteEuler S q *
            ∑ k ∈ Finset.range (P.card + 1),
              upperRosserBoundaryChainsFixedDepthDensity S.nu D q
                (P.filter (fun p => q < p)) k := by
    calc
      LinearSieve.upperRosserSetDensitySum S.nu D P =
          (LinearSieve.upperRosserSetDensitySum S.nu D P / V) * V :=
        (div_mul_cancel₀ _ hV).symm
      _ = (1 + ∑ q ∈ P,
          (S.nu q / (1 - S.nu q)) *
            ∑ k ∈ Finset.range ((P.filter (fun p => q < p)).card + 1),
              upperRosserBoundaryChainsFixedDepthRelativeDensity S.nu D q
                (P.filter (fun p => q < p)) k) * V := by rw [hratio]
      _ = V + ∑ q ∈ P,
          S.nu q * sourceDiscreteEuler S q *
            ∑ k ∈ Finset.range (P.card + 1),
              upperRosserBoundaryChainsFixedDepthDensity S.nu D q
                (P.filter (fun p => q < p)) k := by
        rw [add_mul, one_mul, Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro q hq
        exact hterm q hq
  have hsupport : suzukiSupportedBelow S z = P := by
    ext p
    simp only [suzukiSupportedBelow, P, Finset.mem_filter]
    constructor
    · exact fun hp => hp.1
    · exact fun hp => ⟨hp, hz p hp⟩
  have hboundary :
      (∑ q ∈ P,
        S.nu q * sourceDiscreteEuler S q *
          ∑ k ∈ Finset.range (P.card + 1),
            upperRosserBoundaryChainsFixedDepthDensity S.nu D q
              (P.filter (fun p => q < p)) k) =
        ∑ k ∈ Finset.range (P.card + 1),
          upperSuzukiUnnormalizedLayer S D z k := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    unfold upperSuzukiUnnormalizedLayer
    rw [hsupport]
  rw [LinearSieve.mainSum_upperRosserWeight_eq_setDensitySum]
  change LinearSieve.upperRosserSetDensitySum S.nu D P = _
  rw [hdensity, hboundary,
    ← suzukiActualT_odd_eq_sum_upperSuzukiUnnormalizedLayers
      S D z P.card hD]
  simp [P, V, AnalyticNumberTheory.Sieve.sieveProductPrimeFactors]
end MathlibNt.SieveTheory
end

/-! Pass from the rounded all-depth comparison to the finite Rosser densities. -/
-- Credit: @ZJU-LAPUTA

open Filter Finset Real Set
open MathlibNt.SieveTheory MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open scoped BigOperators Classical Interval Topology

namespace H2SuzukiComparison

private noncomputable def ε (b : Bool) : ℝ := if b then 1 else 0
private noncomputable def W (F : Bool→ℝ→ℝ) (b : Bool) (s : ℝ) := s^2*F b s
private noncomputable def regular (F : Bool → ℝ → ℝ) : Prop :=
  (∀ b, ContinuousOn (F b) (Ioi 0)) ∧ (∀ b s, 0<s → 0<F b s) ∧
  (∀ s, 0<s → s≤3 → W F true s=1) ∧ (∀ s, 0<s → s≤2 → W F false s=2) ∧
  (∀ b s, 2+ε b<s → HasDerivAt (W F b) (-s*F (!b) (s-1)) s) ∧
  (∀ b, Tendsto (W F b) atTop (𝓝 0)) ∧
  (∀ b, ∃ C≥(0:ℝ), ∀ᶠ s in atTop, |F b s|≤C*exp (-s))
private noncomputable def P (S : BoundingSieve) := S.prodPrimes.primeFactors
private noncomputable def V (S : BoundingSieve) (s : ℝ) := ∏ p ∈ (P S).filter (fun p : ℕ => (p:ℝ)<s), (1-S.nu p)
private noncomputable def v (S : BoundingSieve) : ℕ → ℕ → ℕ → ℝ := Nat.rec (fun _ _ => 0) (fun n f D z =>
  ∑ p ∈ ((P S).filter (·<z)).filter (fun p => if n=0 then D≤p^3 else
    D≤p^(n+3) ∧ (Odd (n+1) → p^3<D)), S.nu p*(if n=0 then V S p else f (D ⌈/⌉ p) p))
private noncomputable def T (S : BoundingSieve) (N D z : ℕ) :=
  ∑ n∈(range (N+1)).filter (fun n => 1≤n ∧ n%2=N%2), v S n D z
private noncomputable def dim (S : BoundingSieve) (K : ℝ) : Prop := ∀ x y : ℝ, 2≤x → x≤y →
  (∏ p ∈ (P S).filter (fun p : ℕ => x≤(p:ℝ) ∧ (p:ℝ)<y), (1-S.nu p)⁻¹)≤log y/log x*(1+K/log x)
private noncomputable def L : ℕ → ℝ → ℝ := Nat.rec (fun _ => 0) (fun n f s =>
  if n=0 then s⁻¹*(3-min s 3) else s⁻¹*∫ t in
  min (max s (2+(((n+1)%2:ℕ):ℝ))) (2+((n+1:ℕ):ℝ))..(2+((n+1:ℕ):ℝ)), f (t-1))
private noncomputable def J (N : ℕ) (s : ℝ) : ℝ := ∑ n∈Icc 1 N, if n%2=N%2 then L n s else 0
private noncomputable def a (b : Bool) : ℝ := if b then 1 else 0
private noncomputable def Wpack (F : Bool → ℝ → ℝ) (b : Bool) (s : ℝ) := s^2*F b s
private noncomputable def reg (F : Bool → ℝ → ℝ) : Prop := ∀ b, ContinuousOn (F b) (Ioi 0) ∧ (∀ s>0,0<F b s) ∧
  (∀ s∈Ioc 0 (2+a b), Wpack F b s=2-a b) ∧
  (∀ s>2+a b, HasDerivAt (Wpack F b) (-s*F (!b) (s-1)) s) ∧
  Tendsto (Wpack F b) atTop (𝓝 0) ∧ (∃ C≥0, ∀ᶠ s in atTop, |F b s|≤C*exp (-s))
private noncomputable def R (b : Bool) (S : BoundingSieve) (D : ℝ) := ∑ t∈(P S).powerset,
  (if ((t.prod id:ℕ):ℝ)<D ∧ (∀ p∈t, let U:=t.filter (p≤·);
    U.card%2=(if b then 1 else 0) → ((U.prod id:ℕ):ℝ)*(p:ℝ)^2<D)
    then (-1:ℝ)^t.card else 0)*∏ p∈t,S.nu p

private theorem v_eq (S : BoundingSieve) (n : ℕ) : ∀ D z, v S n D z = suzukiSourceV S n D z := by
  have hV (z : ℕ) : V S z = sourceDiscreteEuler S z := by
    unfold V P sourceDiscreteEuler suzukiSupportedBelow
    simp only [Nat.cast_lt]
  induction n with
  | zero => intro D z; rfl
  | succ n ih =>
    intro D z
    cases n with
    | zero => simp [v,suzukiSourceV_one,hV,P,suzukiSupportedBelow]
    | succ n =>
      simp only [v,Nat.succ_ne_zero,if_false,suzukiSourceV,suzukiSourceOuterCarrier,P]
      apply Finset.sum_congr rfl
      intro p hp
      exact congrArg (S.nu p * ·) (ih (D ⌈/⌉ p) p)

private theorem actual_eq (S : BoundingSieve) (N D z : ℕ) : T S N D z = suzukiActualT S N D z := by
  rw [suzukiActualT_eq_parity_sum]
  unfold T suzukiActualParityCarrier
  exact Finset.sum_congr rfl (fun n _ => v_eq S n D z)

private theorem L_eq (n : ℕ) : ∀ s : ℝ, L n s = suzukiLayer 1 2 n s := by
  induction n with
  | zero => intro s; rfl
  | succ k ih =>
    cases k with
    | zero =>
      intro s
      rw [suzukiLayer_one]
      norm_num [L,baseLower,dPowDensity,intervalIntegral.integral_const]
    | succ n =>
      intro s
      change s⁻¹*(∫ t in min (max s (2+(((n+2)%2:ℕ):ℝ))) (2+((n+2:ℕ):ℝ))..(2+((n+2:ℕ):ℝ)),
          L (n+1) (t-1)) = _
      rw [suzukiLayer_succ_succ]
      simp only [recursionLower,sourceEpsilon,dPowDensity,sub_self,Real.rpow_zero,Real.rpow_one,
        one_mul,mul_one,Nat.cast_add,Nat.cast_ofNat]
      apply congrArg (s⁻¹ * ·)
      exact intervalIntegral.integral_congr (fun t _ => ih (t-1))

private theorem J_eq (N : ℕ) (s : ℝ) : J N s = finiteSourceLayer 1 2 N s := by
  unfold J finiteSourceLayer
  exact Finset.sum_congr rfl (fun n _ => by rw [L_eq])

private theorem nu_bounds (S : BoundingSieve) {p : ℕ} (hp : p ∈ P S) :
    0 ≤ S.nu p ∧ S.nu p < 1 := by
  have h := Nat.mem_primeFactors.mp hp
  exact ⟨(S.nu_pos_of_prime p h.1 h.2.1).le, S.nu_lt_one_of_prime p h.1 h.2.1⟩

private theorem V_nonneg (S : BoundingSieve) (z : ℝ) : 0 ≤ V S z :=
  prod_nonneg fun p hp => sub_nonneg.mpr (nu_bounds S (mem_filter.mp hp).1).2.le

private theorem v_nonneg (S : BoundingSieve) (n : ℕ) : ∀ D z, 0 ≤ v S n D z := by
  induction n with
  | zero => intro D z; exact le_rfl
  | succ n ih =>
    intro D z
    change 0 ≤ ∑ p ∈ ((P S).filter (·<z)).filter (fun p => if n=0 then D≤p^3 else
      D≤p^(n+3) ∧ (Odd (n+1) → p^3<D)), S.nu p*(if n=0 then V S p else v S n (D ⌈/⌉ p) p)
    apply sum_nonneg
    intro p hp
    apply mul_nonneg (nu_bounds S (mem_filter.mp (mem_filter.mp hp).1).1).1
    split
    · exact V_nonneg S _
    · exact ih _ _

private theorem T_nonneg (S : BoundingSieve) (N D z : ℕ) : 0 ≤ T S N D z :=
  sum_nonneg fun n _ => v_nonneg S n D z

private theorem V_eq_of_cutoff (S : BoundingSieve) {z : ℝ} (hcut : ∀ p ∈ P S, (p:ℝ)<z) :
    V S z = ∏ p ∈ P S, (1-S.nu p) :=
  congrArg (fun B : Finset ℕ => ∏ p ∈ B, (1-S.nu p)) (filter_eq_self.mpr hcut)

private theorem rosser_upper_identity (S : BoundingSieve) {D z : ℝ}
    (hD : 1 < D) (hzD : z ≤ D) (hcut : ∀ p ∈ P S, (p:ℝ)<z) :
    R true S D = V S z + T S (2*(P S).card+1) ⌈D⌉₊ ⌈z⌉₊ := by
  have hD2 : 1 < ⌈D⌉₊ := Nat.lt_ceil.mpr (by simpa using hD)
  have he := mainSum_upperRosserWeight_eq_sieveProduct_add_suzukiActualT S ⌈D⌉₊ ⌈z⌉₊ hD2
    (fun p hp => Nat.lt_ceil.mpr ((hcut p hp).trans_le hzD)) (fun p hp => Nat.lt_ceil.mpr (hcut p hp))
  rw [LinearSieve.mainSum_upperRosserWeight_eq_setDensitySum] at he
  rw [V_eq_of_cutoff S hcut,actual_eq]
  change _ = AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S +
    suzukiActualT S (2*S.prodPrimes.primeFactors.card+1) ⌈D⌉₊ ⌈z⌉₊
  rw [←he]
  unfold R P LinearSieve.upperRosserSetDensitySum
  apply sum_congr rfl
  intro t _
  have hp (n : ℕ) : n%2=1 ↔ ¬Even n := by rw [Nat.even_iff]; omega
  simp only [if_true, hp, LinearSieve.upperRosserSetWeight, LinearSieve.UpperRosserAdmissibleSet,
    Nat.lt_ceil, Nat.cast_mul, Nat.cast_pow, neg_one_pow_eq_ite]

private theorem rosser_lower_identity (S : BoundingSieve) {D z : ℝ}
    (hD : 1 < D) (hzD : z ≤ D) (hcut : ∀ p ∈ P S, (p:ℝ)<z) :
    R false S D = V S z - T S (2*(P S).card+2) ⌈D⌉₊ ⌈z⌉₊ := by
  have hD2 : 1 < ⌈D⌉₊ := Nat.lt_ceil.mpr (by simpa using hD)
  have hcarrier : suzukiSupportedBelow S ⌈z⌉₊ = P S :=
    filter_eq_self.mpr (fun p hp => Nat.lt_ceil.mpr (hcut p hp))
  have he := lowerRosserSetDensitySum_eq_euler_sub_suzukiActualT_all_supported S hD2 (Nat.ceil_mono hzD)
  unfold sourceDiscreteEuler at he
  rw [hcarrier, mul_add, mul_one] at he
  rw [V_eq_of_cutoff S hcut,actual_eq,←he]
  unfold R P LinearSieve.lowerRosserSetDensitySum
  apply sum_congr rfl
  intro t _
  simp only [Bool.false_eq_true, if_false, ← Nat.even_iff, LinearSieve.lowerRosserSetWeight,
    LinearSieve.LowerRosserAdmissibleSet, Nat.lt_ceil, Nat.cast_mul, Nat.cast_pow, neg_one_pow_eq_ite]

private noncomputable def Fjr (b : Bool) : ℝ → ℝ :=
  JR.jr1965Section13HatLayers.T (if b then .plus else .minus)

private theorem Fjr_regular : reg Fjr := by
  have h := JR.jr1965Section13HatSourceContract
  intro b
  cases b
  · refine ⟨h.continuous .minus,h.positive .minus,?_,h.dde .minus, h.weighted_tendsto_zero .minus,h.t5 .minus⟩
    intro s hs
    simpa [Wpack,a,Fjr,weightedHat] using
      h.initial_minus s hs.1 (by simpa [a] using hs.2)
  · refine ⟨h.continuous .plus,h.positive .plus,?_,h.dde .plus,h.weighted_tendsto_zero .plus,h.t5 .plus⟩
    intro s hs
    norm_num [Wpack,a,Fjr] at hs ⊢
    have hval := h.initial_plus s hs.1 (by linarith [hs.2])
    norm_num [weightedHat] at hval
    exact hval

private theorem Fjr_decay (N : ℕ) {s : ℝ} (hs : 2 ≤ s) :
    s * Fjr (decide (Odd N)) s ≤ jrHatDecayConstant * exp (-s) := by
  have h := jr_hat_mul_coordinate_le_exp (ErrorSign.ofDepth N) hs
  rcases Nat.even_or_odd N with hEven | hOdd
  · have hNot : ¬Odd N := by
      rw [Nat.odd_iff, Nat.even_iff.mp hEven]
      decide
    simpa only [Fjr,decide_eq_false hNot,Bool.false_eq_true,if_false,ErrorSign.ofDepth_of_even hEven] using h
  · simpa only [Fjr,decide_eq_true hOdd,if_true,ErrorSign.ofDepth_of_odd hOdd] using h

set_option maxHeartbeats 3000000 in
theorem packedRosserTransfer :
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
    |R b S D-V S z|≤V S z*min (J N s+C*exp (-s)*E) (C*exp (-s)*(1+E)) := by
  dsimp only
  intro hMoving
  obtain ⟨B,hB,hBound⟩ := hMoving Fjr Fjr_regular
  obtain ⟨A,hA,hLayers⟩ := exists_jr_finiteSourceLayer_exp_bound
  let C := max A (B*jrHatDecayConstant)
  have hC : 0<C := hA.trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro S K hK hdim D z hD hz hzD hcut
  intro hs hbudget hlog b
  let r := ⌈D⌉₊
  let s := log (r:ℝ)/log z
  let N := 2*(P S).card+(if b then 1 else 2)
  let E := exp (sqrt K)*(log (r:ℝ))^(-(1/3:ℝ))
  have hr : 2≤r := Nat.lt_ceil.mpr (by simpa using hD)
  have hN : 1≤N := by dsimp only [N]; split <;> omega
  have hroot : (r:ℝ)^(1/s)=z := roundedSieveCoordinate_cutoff hD hz
  have hz2 : 2≤⌈(r:ℝ)^(1/s)⌉₊ := hroot ▸ Nat.lt_ceil.mpr (by simpa using hz)
  have hlog0 : 0 ≤ log (r:ℝ) := (exp_pos 1).le.trans hlog
  have hE0 : 0≤E := mul_nonneg (exp_pos _).le (rpow_nonneg hlog0 _)
  have hV : V S ⌈z⌉₊ = V S z := by
    rw [V_eq_of_cutoff S hcut,V_eq_of_cutoff S (fun p hp => (hcut p hp).trans_le (Nat.le_ceil z))]
  have hb : T S N r ⌈(r:ℝ)^(1/s)⌉₊ ≤ V S ⌈(r:ℝ)^(1/s)⌉₊*
      (J N s+B*exp (sqrt K)*s*Fjr (decide (Odd N)) s*(log (r:ℝ))^(-(1/3:ℝ))) :=
    hBound S K hK hdim N r hN hr s hs hbudget hlog hz2
  rw [hroot,hV] at hb
  have habs : |R b S D-V S z| = T S N r ⌈z⌉₊ := by
    cases b with
    | false =>
      rw [rosser_lower_identity S hD hzD hcut]
      rw [show V S z-T S (2*(P S).card+2) r ⌈z⌉₊-V S z= -T S (2*(P S).card+2) r ⌈z⌉₊ by ring]
      exact (abs_neg _).trans (abs_of_nonneg (T_nonneg _ _ _ _))
    | true =>
      rw [rosser_upper_identity S hD hzD hcut,add_sub_cancel_left]
      exact abs_of_nonneg (T_nonneg _ _ _ _)
  change |R b S D-V S z| ≤ V S z*min (J N s+C*exp (-s)*E) (C*exp (-s)*(1+E))
  rw [habs]
  have hcoef : B*(s*Fjr (decide (Odd N)) s) ≤ C*exp (-s) := by
    calc
      _ ≤ B*(jrHatDecayConstant*exp (-s)) := mul_le_mul_of_nonneg_left (Fjr_decay N hs) hB.le
      _ = (B*jrHatDecayConstant)*exp (-s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le
  have hfirst : T S N r ⌈z⌉₊ ≤ V S z*(J N s+C*exp (-s)*E) := by
    refine hb.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (V_nonneg S _))
    calc
      _ = (B*(s*Fjr (decide (Odd N)) s))*E := by dsimp [E]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hE0
  have hdom : s ∈ KappaOneModel.parityDomain 2 N := by
    unfold KappaOneModel.parityDomain
    split_ifs <;> simp only [Set.mem_Ioi,Set.mem_Ici] <;> linarith
  have hJ : J N s ≤ C*exp (-s) := by
    rw [J_eq]
    exact (hLayers N s hN hs hdom).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
  have hsecond : T S N r ⌈z⌉₊ ≤ V S z*(C*exp (-s)*(1+E)) :=
    hfirst.trans (mul_le_mul_of_nonneg_left (by linarith only [hJ]) (V_nonneg S _))
  by_cases hmin : J N s+C*exp (-s)*E ≤ C*exp (-s)*(1+E)
  · simpa only [min_eq_left hmin] using hfirst
  · simpa only [min_eq_right (le_of_not_ge hmin)] using hsecond

end H2SuzukiComparison

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1_H2_R1.H4 := H2SuzukiComparison.packedRosserTransfer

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
