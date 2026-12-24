import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1
import Mathlib

/-! A sliding-box cover of the weighted shell of primes. -/
-- Credit: @ZJU-LAPUTA
-- The factor-list characterization follows @Oceanswave, OMA PR 175564.
section
open Filter Finset Real
open scoped BigOperators
namespace TwinH2
def SitePredicate (p : ℕ) : Prop :=
  p.Prime ∧ (∀ q ∈ (p + 2).primeFactorsList, p < q ^ 10) ∧
  (p + 2).primeFactorsList.length = 3 ∧
  ((p + 2).primeFactorsList.filter (fun q => decide (q ^ 5 ≤ p ^ 2))).length = 1
def OrderedShift (p : ℕ) : Prop :=
  p.Prime ∧ ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧
    a < b ∧ b ≤ c ∧ p + 2 = a * b * c ∧ p < a ^ 10 ∧ a ^ 5 ≤ p ^ 2 ∧ p ^ 2 < b ^ 5
theorem site_iff_ordered (p : ℕ) : SitePredicate p ↔ OrderedShift p := by
  constructor
  · rintro ⟨hp, hr, hlen, hfilter⟩
    refine ⟨hp, ?_⟩
    rcases hL : (p + 2).primeFactorsList with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | tl⟩⟩⟩
    · simp [hL] at hlen
    · simp [hL] at hlen
    · simp [hL] at hlen
    · have ha : a.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hL]; simp)
      have hb : b.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hL]; simp)
      have hc : c.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hL]; simp)
      have hsort : ([a,b,c] : List ℕ).SortedLE := hL ▸ Nat.primeFactorsList_sorted (p+2)
      have hab : a ≤ b := hsort (show (⟨0, by decide⟩ : Fin 3) ≤ ⟨1, by decide⟩ by decide)
      have hbc : b ≤ c := hsort (show (⟨1, by decide⟩ : Fin 3) ≤ ⟨2, by decide⟩ by decide)
      have hprod := Nat.prod_primeFactorsList (n := p+2) (by omega)
      rw [hL] at hprod hfilter
      have h1 : a ^ 5 ≤ p ^ 2 := by
        by_contra hn
        have hn' : ¬ b ^ 5 ≤ p ^ 2 := fun h => hn ((Nat.pow_le_pow_left hab 5).trans h)
        have hn'' : ¬ c ^ 5 ≤ p ^ 2 := fun h => hn' ((Nat.pow_le_pow_left hbc 5).trans h)
        simp [hn, hn', hn''] at hfilter
      have h2 : p ^ 2 < b ^ 5 := by
        by_contra! hn
        by_cases h3 : c ^ 5 ≤ p ^ 2 <;> simp [h1, hn, h3] at hfilter
      have hlt : a < b := by
        rcases hab.eq_or_lt with he | hl
        · rw [he] at h1
          omega
        · exact hl
      refine ⟨a,b,c,ha,hb,hc,hlt,hbc,?_,hr a (by rw [hL]; simp),h1,h2⟩
      simpa [mul_assoc] using hprod.symm
    · simp [hL] at hlen
  · rintro ⟨hp, a,b,c,ha,hb,hc,hab,hbc,hprod,hr,h1,h2⟩
    have perm : ([a,b,c] : List ℕ).Perm (p+2).primeFactorsList :=
      Nat.primeFactorsList_unique (by simpa [mul_assoc] using hprod.symm)
        (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl <;> assumption)
    have h3 : p ^ 2 < c ^ 5 := h2.trans_le (Nat.pow_le_pow_left hbc 5)
    refine ⟨hp, ?_, ?_, ?_⟩
    · intro q hq
      have hq' := perm.mem_iff.mpr hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl
      · exact hr
      · exact hr.trans_le (Nat.pow_le_pow_left hab.le 10)
      · exact hr.trans_le (Nat.pow_le_pow_left (hab.le.trans hbc) 10)
    · simpa using perm.length_eq.symm
    · have h := (perm.filter (fun q => decide (q ^ 5 ≤ p ^ 2))).length_eq
      simpa [h1, not_le.mpr h2, not_le.mpr h3] using h.symm
noncomputable def mass (X : ℕ) : ℝ := by
  classical
  exact ∑ p ∈ (Icc 32 X).filter OrderedShift, log (p : ℝ) / (p : ℝ) * (1/2 : ℝ)
noncomputable def boxPrimes (u : ℝ) : Finset ℕ :=
  (Icc 1 ⌊2*u⌋₊).filter (fun p => u < (p:ℝ) ∧ p.Prime)
def tripleProduct (t : ℕ × ℕ × ℕ) : ℕ := t.1*t.2.1*t.2.2
end TwinH2
end
section
open Real MeasureTheory Set Filter
open scoped BigOperators
namespace TwinH2.BoxSum
abbrev Triple := ℕ × ℕ × ℕ
abbrev Parameters := ℝ × ℝ × ℝ
noncomputable def boxMeasure : Measure Parameters :=
  (volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))
noncomputable def dyadicKernel (q : ℝ) : ℝ → ℝ :=
  (Set.Ico (q/2) q).indicator (fun u => (u^2)⁻¹)
theorem reciprocal_as_dyadic_integral {q : ℝ} (hq : 0 < q) :
    (∫ u in q/2..q, (u^2)⁻¹) = q⁻¹ := by
  have h0 : (0 : ℝ) ∉ Set.uIcc (q/2) q := by
    rw [Set.uIcc_of_le (by linarith : q/2 ≤ q)]
    intro h
    linarith [h.1]
  calc
    _ = ∫ u in q/2..q, u^(-2 : ℤ) := by
      apply intervalIntegral.integral_congr
      intro u _
      norm_num [zpow_neg, inv_pow]
    _ = q⁻¹ := by
      rw [integral_zpow (n := (-2 : ℤ)) (Or.inr ⟨by norm_num, h0⟩)]
      norm_num
      <;> field_simp [hq.ne']
      <;> ring
theorem dyadicKernel_integrable {q : ℝ} (hq : 0 < q) :
    Integrable (dyadicKernel q) := by
  have hcont : ContinuousOn (fun u : ℝ => (u^2)⁻¹) (Set.uIcc (q/2) q) := by
    rw [Set.uIcc_of_le (by linarith : q/2 ≤ q)]
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  apply (integrable_indicator_iff measurableSet_Ico).2
  exact (intervalIntegrable_iff_integrableOn_Ico_of_le (by linarith : q/2 ≤ q)).1
    hcont.intervalIntegrable
theorem integral_dyadicKernel {q : ℝ} (hq : 0 < q) :
    (∫ u, dyadicKernel q u) = q⁻¹ := by
  rw [dyadicKernel, integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : q/2 ≤ q)]
  exact reciprocal_as_dyadic_integral hq
noncomputable def tupleKernel (t : Triple) (u : Parameters) : ℝ :=
  dyadicKernel t.1 u.1 * (dyadicKernel t.2.1 u.2.1 * dyadicKernel t.2.2 u.2.2)
theorem tupleKernel_integrable {t : Triple}
    (ha : 0 < t.1) (hb : 0 < t.2.1) (hc : 0 < t.2.2) :
    Integrable (tupleKernel t) boxMeasure :=
  (dyadicKernel_integrable (q := (t.1 : ℝ)) (by exact_mod_cast ha)).mul_prod
    ((dyadicKernel_integrable (q := (t.2.1 : ℝ)) (by exact_mod_cast hb)).mul_prod
      (dyadicKernel_integrable (q := (t.2.2 : ℝ)) (by exact_mod_cast hc)))
theorem integral_tupleKernel {t : Triple}
    (ha : 0 < t.1) (hb : 0 < t.2.1) (hc : 0 < t.2.2) :
    (∫ u, tupleKernel t u ∂boxMeasure) = ((t.1 : ℝ)*t.2.1*t.2.2)⁻¹ := by
  unfold tupleKernel boxMeasure
  rw [integral_prod_mul (dyadicKernel (t.1 : ℝ))
    (fun v : ℝ × ℝ => dyadicKernel t.2.1 v.1 * dyadicKernel t.2.2 v.2),
    integral_prod_mul (dyadicKernel (t.2.1 : ℝ)) (dyadicKernel (t.2.2 : ℝ)),
    integral_dyadicKernel (by exact_mod_cast ha : 0 < (t.1 : ℝ)),
    integral_dyadicKernel (by exact_mod_cast hb : 0 < (t.2.1 : ℝ)),
    integral_dyadicKernel (by exact_mod_cast hc : 0 < (t.2.2 : ℝ))]
  simp [mul_comm,mul_assoc]
end TwinH2.BoxSum
end
section
open Finset Real MeasureTheory Set Filter
open scoped BigOperators
open scoped Classical
namespace TwinH2.BoxSum
def Witness (p : ℕ) (t : Triple) : Prop :=
  t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧ t.1 < t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
  p+2 = tripleProduct t ∧ p < t.1^10 ∧ t.1^5 ≤ p^2 ∧ p^2 < t.2.1^5
theorem orderedShift_has_witness {p : ℕ} (hp : OrderedShift p) : ∃ t, Witness p t := by
  obtain ⟨_, a,b,c, ha,hb,hc,hab,hbc,hprod,hr,ha5,hb5⟩ := hp
  exact ⟨(a,b,c),ha,hb,hc,hab,hbc,hprod,hr,ha5,hb5⟩
noncomputable def chosenTriple (p : ℕ) : Triple := by
  classical
  exact if h : ∃ t, Witness p t then h.choose else (1,1,1)
theorem chosenTriple_spec {p : ℕ} (hp : OrderedShift p) : Witness p (chosenTriple p) := by
  classical
  have h := orderedShift_has_witness hp
  simpa [chosenTriple, h] using h.choose_spec
noncomputable def shellPrimes (E X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc E X).filter (fun p => 32 ≤ p ∧ OrderedShift p)
noncomputable def halfWeight (p : ℕ) : ℝ := log (p : ℝ)/(p : ℝ) * (1/2)
theorem mass_sub_eq_sum {E X : ℕ} (hEX : E ≤ X) :
    mass X - mass E = ∑ p ∈ shellPrimes E X, halfWeight p := by
  classical
  let S := fun N => (Finset.Icc 32 N).filter OrderedShift
  have hsub : S E ⊆ S X := by
    intro p hp
    obtain ⟨⟨h32,hE⟩,ho⟩ := (Finset.mem_filter.mp hp).imp_left Finset.mem_Icc.mp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h32,hE.trans hEX⟩,ho⟩
  have hdiff : S X \ S E = shellPrimes E X := by
    ext p
    simp only [S,shellPrimes,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ioc]
    by_cases ho : OrderedShift p <;> simp [ho] <;> omega
  have hs := Finset.sum_sdiff (f := halfWeight) hsub
  rw [hdiff] at hs
  change (∑ p ∈ S X, halfWeight p) - (∑ p ∈ S E, halfWeight p) = _
  linarith only [hs]
def InBox (t : Triple) (u : Parameters) : Prop :=
  u.1 ∈ Set.Ico ((t.1 : ℝ)/2) t.1 ∧
  u.2.1 ∈ Set.Ico ((t.2.1 : ℝ)/2) t.2.1 ∧
  u.2.2 ∈ Set.Ico ((t.2.2 : ℝ)/2) t.2.2
noncomputable def boxDensity (u : Parameters) : ℝ :=
  (u.1^2)⁻¹ * ((u.2.1^2)⁻¹ * (u.2.2^2)⁻¹)
theorem tupleKernel_eq_indicator (t : Triple) (u : Parameters) :
    tupleKernel t u = if InBox t u then boxDensity u else 0 := by
  classical
  by_cases ha : u.1 ∈ Set.Ico ((t.1 : ℝ)/2) t.1 <;>
    by_cases hb : u.2.1 ∈ Set.Ico ((t.2.1 : ℝ)/2) t.2.1 <;>
    by_cases hc : u.2.2 ∈ Set.Ico ((t.2.2 : ℝ)/2) t.2.2 <;>
    simp [tupleKernel, dyadicKernel, InBox, boxDensity, ha,hb,hc]
noncomputable def adjustedWeight (p : ℕ) : ℝ := halfWeight p * ((p+2 : ℕ) : ℝ)
noncomputable def localProfile (E X : ℕ) (u : Parameters) : ℝ :=
  ∑ p ∈ shellPrimes E X, adjustedWeight p * tupleKernel (chosenTriple p) u
private theorem shellPrime_ordered {E X p : ℕ} (hp : p ∈ shellPrimes E X) : OrderedShift p :=
  (Finset.mem_filter.mp hp).2.2
theorem localProfile_integrable (E X : ℕ) : Integrable (localProfile E X) boxMeasure := by
  apply integrable_finsetSum
  intro p hp
  obtain ⟨ha,hb,hc,_⟩ := chosenTriple_spec (shellPrime_ordered hp)
  exact (tupleKernel_integrable ha.pos hb.pos hc.pos).const_mul _
theorem mass_sub_eq_box_integral {E X : ℕ} (hEX : E ≤ X) :
    mass X - mass E = ∫ u, localProfile E X u ∂boxMeasure := by
  classical
  rw [mass_sub_eq_sum hEX]
  unfold localProfile
  rw [MeasureTheory.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨ha,hb,hc,_,_,hprod,_⟩ := chosenTriple_spec (shellPrime_ordered hp)
    have he : (((chosenTriple p).1 : ℝ)*(chosenTriple p).2.1*(chosenTriple p).2.2) =
        ((p+2 : ℕ) : ℝ) := by exact_mod_cast hprod.symm
    rw [integral_const_mul, integral_tupleKernel ha.pos hb.pos hc.pos, he]
    unfold adjustedWeight
    rw [mul_assoc, mul_inv_cancel₀ (by positivity : ((p+2 : ℕ) : ℝ) ≠ 0), mul_one]
  · intro p hp
    obtain ⟨ha,hb,hc,_⟩ := chosenTriple_spec (shellPrime_ordered hp)
    exact (tupleKernel_integrable ha.pos hb.pos hc.pos).const_mul _
noncomputable def shiftedPrimeBox (u : Parameters) : Finset Triple := by
  classical
  exact ((boxPrimes u.1).product ((boxPrimes u.2.1).product (boxPrimes u.2.2))).filter
    (fun t => Nat.Prime (tripleProduct t-2))
theorem boxPrimes_of_mem_interval {q : ℕ} {u : ℝ} (hq : q.Prime)
    (hu : u ∈ Set.Ico ((q : ℝ)/2) q) : q ∈ boxPrimes u := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨hq.one_le,?_⟩, hu.2, hq⟩
  apply (Nat.le_floor_iff (by linarith [hu.1, (Nat.cast_nonneg q : (0 : ℝ) ≤ q)] : 0 ≤ 2*u)).2
  linarith [hu.1]
noncomputable def activePrimes (E X : ℕ) (u : Parameters) : Finset ℕ := by
  classical
  exact (shellPrimes E X).filter (fun p => InBox (chosenTriple p) u)
theorem active_card_le (E X : ℕ) (u : Parameters) :
    (activePrimes E X u).card ≤ (shiftedPrimeBox u).card := by
  classical
  apply Finset.card_le_card_of_injOn chosenTriple
  · intro p hp
    obtain ⟨hsh,hb⟩ := Finset.mem_filter.mp hp
    have hOrdered := shellPrime_ordered hsh
    obtain ⟨ha,hb',hc,_,_,hprod,_⟩ := chosenTriple_spec hOrdered
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨boxPrimes_of_mem_interval ha hb.1,
      Finset.mem_product.mpr ⟨boxPrimes_of_mem_interval hb' hb.2.1,
        boxPrimes_of_mem_interval hc hb.2.2⟩⟩, ?_⟩
    simpa [← hprod] using hOrdered.1
  · intro p hp r hr he
    have hp' := (chosenTriple_spec (shellPrime_ordered (Finset.mem_filter.mp hp).1)).2.2.2.2.2.1
    have hr' := (chosenTriple_spec (shellPrime_ordered (Finset.mem_filter.mp hr).1)).2.2.2.2.2.1
    rw [he] at hp'
    omega
noncomputable def boxScale (u : Parameters) : ℝ := u.1*u.2.1*u.2.2
def InShellWindow (E X : ℕ) (u : Parameters) : Prop :=
  1 ≤ u.1 ∧ 1 ≤ u.2.1 ∧ 1 ≤ u.2.2 ∧
  (E : ℝ) < 8*boxScale u ∧ boxScale u ≤ (X : ℝ)+2 ∧
  boxScale u/2 < (2*u.1)^10 ∧ (boxScale u/2)^2 < (2*u.2.1)^5 ∧ u.2.1 ≤ 2*u.2.2
private theorem active_bounds {E X p : ℕ} {u : Parameters} (hp : p ∈ activePrimes E X u) :
    InShellWindow E X u ∧ ((p+2 : ℕ) : ℝ) ≤ 8*boxScale u := by
  obtain ⟨hsh,hbox⟩ := Finset.mem_filter.mp hp
  have ⟨hEX, h32, hord⟩ := Finset.mem_filter.mp hsh
  obtain ⟨hE,hX⟩ := Finset.mem_Ioc.mp hEX
  let t := chosenTriple p
  obtain ⟨ha,hb,hc,_,hbc,hprod,hr,_,h5⟩ := chosenTriple_spec hord
  obtain ⟨⟨haL,haU⟩,⟨hbL,hbU⟩,⟨hcL,hcU⟩⟩ := hbox
  change (t.1 : ℝ)/2 ≤ u.1 at haL
  change (t.2.1 : ℝ)/2 ≤ u.2.1 at hbL
  change (t.2.2 : ℝ)/2 ≤ u.2.2 at hcL
  change u.1 < (t.1 : ℝ) at haU
  change u.2.1 < (t.2.1 : ℝ) at hbU
  change u.2.2 < (t.2.2 : ℝ) at hcU
  have ha2 : 2 ≤ (t.1 : ℝ) := by exact_mod_cast ha.two_le
  have hb2 : 2 ≤ (t.2.1 : ℝ) := by exact_mod_cast hb.two_le
  have hc2 : 2 ≤ (t.2.2 : ℝ) := by exact_mod_cast hc.two_le
  have hu1 : 1 ≤ u.1 := by linarith
  have hu2 : 1 ≤ u.2.1 := by linarith
  have hu3 : 1 ≤ u.2.2 := by linarith
  have hu10 : 0 ≤ u.1 := by linarith
  have hu20 : 0 ≤ u.2.1 := by linarith
  have hu30 : 0 ≤ u.2.2 := by linarith
  have hpr : (p : ℝ)+2 = (t.1 : ℝ)*t.2.1*t.2.2 := by exact_mod_cast hprod
  have hlow : boxScale u ≤ (p : ℝ)+2 := by
    rw [hpr]
    unfold boxScale
    gcongr
  have hab : (t.1 : ℝ) ≤ 2*u.1 := by linarith
  have hbb : (t.2.1 : ℝ) ≤ 2*u.2.1 := by linarith
  have hcb : (t.2.2 : ℝ) ≤ 2*u.2.2 := by linarith
  have hupp : (p : ℝ)+2 ≤ 8*boxScale u := by
    rw [hpr, show 8*boxScale u = (2*u.1)*(2*u.2.1)*(2*u.2.2) by unfold boxScale; ring]
    gcongr
  have hp32 : 32 ≤ (p : ℝ) := by exact_mod_cast h32
  have he' : (E : ℝ) < p := by exact_mod_cast hE
  have hx' : (p : ℝ) ≤ X := by exact_mod_cast hX
  have hr' : (p : ℝ) < (t.1 : ℝ)^10 := by exact_mod_cast hr
  have h5' : (p : ℝ)^2 < (t.2.1 : ℝ)^5 := by exact_mod_cast h5
  have hbc' : (t.2.1 : ℝ) ≤ (t.2.2 : ℝ) := by exact_mod_cast hbc
  have hy : 0 ≤ boxScale u := by unfold boxScale; positivity
  have hy2 : boxScale u/2 ≤ (p : ℝ) := by linarith
  refine ⟨⟨hu1,hu2,hu3,by linarith,by linarith,?_,?_,by linarith⟩, ?_⟩
  · exact hy2.trans_lt (hr'.trans_le (by gcongr))
  · calc
      (boxScale u/2)^2 ≤ (p : ℝ)^2 := by gcongr
      _ < (t.2.1 : ℝ)^5 := h5'
      _ ≤ (2*u.2.1)^5 := by gcongr
  · simpa using hupp
noncomputable def weightCap (E : ℕ) (u : Parameters) : ℝ :=
  max 0 ((1+2/(E : ℝ)) * log (8*boxScale u) / 2)
private theorem adjustedWeight_le_cap {E X p : ℕ} {u : Parameters} (hE0 : 0 < E)
    (hp : p ∈ activePrimes E X u) : adjustedWeight p ≤ weightCap E u := by
  have hsh := (Finset.mem_filter.mp hp).1
  obtain ⟨hEX,h32,_⟩ := Finset.mem_filter.mp hsh
  have hE : (E : ℝ) < p := by exact_mod_cast (Finset.mem_Ioc.mp hEX).1
  have hEr : 0 < (E : ℝ) := by exact_mod_cast hE0
  have hpr : 0 < (p : ℝ) := hEr.trans hE
  have h32' : 32 ≤ (p : ℝ) := by exact_mod_cast h32
  have hS := (active_bounds hp).2
  push_cast at hS
  have hlog := Real.log_le_log hpr (by linarith : (p : ℝ) ≤ 8*boxScale u)
  have hdiv : (2:ℝ)/p ≤ 2/E := by gcongr
  calc
    adjustedWeight p = (1+2/(p : ℝ))*log (p : ℝ)/2 := by
      unfold adjustedWeight halfWeight
      push_cast
      field_simp [hpr.ne']
    _ ≤ (1+2/(E : ℝ))*log (8*boxScale u)/2 := by
      have hpLog := Real.log_nonneg (by linarith : 1 ≤ (p : ℝ))
      gcongr
    _ ≤ weightCap E u := le_max_right _ _
noncomputable def windowMajorant (E X : ℕ) (M : Parameters → ℝ) (u : Parameters) : ℝ :=
  if InShellWindow E X u then (weightCap E u * boxDensity u) * M u else 0
private theorem localProfile_active (E X : ℕ) (u : Parameters) :
    localProfile E X u = ∑ p ∈ activePrimes E X u, adjustedWeight p * boxDensity u := by
  classical
  unfold localProfile activePrimes
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  rw [tupleKernel_eq_indicator]
  by_cases h : InBox (chosenTriple p) u <;> simp [h]
theorem localProfile_le_box_majorant {E X : ℕ} (hE : 0 < E) (u : Parameters)
    (M : Parameters → ℝ)
    (hM : InShellWindow E X u → ((shiftedPrimeBox u).card : ℝ) ≤ M u) :
    localProfile E X u ≤ windowMajorant E X M u := by
  classical
  rw [localProfile_active]
  unfold windowMajorant
  split_ifs with hw
  · have hd : 0 ≤ boxDensity u := by unfold boxDensity; positivity
    have hc : 0 ≤ weightCap E u := le_max_left _ _
    calc
      _ ≤ ∑ _p ∈ activePrimes E X u, weightCap E u * boxDensity u := by
        exact Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_right (adjustedWeight_le_cap hE hp) hd)
      _ = (weightCap E u * boxDensity u) * ((activePrimes E X u).card : ℝ) := by
        simp [mul_comm, nsmul_eq_mul]
      _ ≤ (weightCap E u * boxDensity u) * M u := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hc hd)
        exact (show ((activePrimes E X u).card : ℝ) ≤ (shiftedPrimeBox u).card by
          exact_mod_cast active_card_le E X u).trans (hM hw)
  · have hempty : activePrimes E X u = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun p hp => hw (active_bounds hp).1)
    simp [hempty]
theorem mass_sub_le_box_integral {E X : ℕ} (hE : 0 < E) (hEX : E ≤ X)
    (M : Parameters → ℝ)
    (hM : ∀ u, InShellWindow E X u → ((shiftedPrimeBox u).card : ℝ) ≤ M u)
    (hint : Integrable (windowMajorant E X M) boxMeasure) :
    mass X - mass E ≤ ∫ u, windowMajorant E X M u ∂boxMeasure := by
  rw [mass_sub_eq_box_integral hEX]
  exact integral_mono (localProfile_integrable E X) hint
    (fun u => localProfile_le_box_majorant hE u M (hM u))
end TwinH2.BoxSum
end

open Finset Real MeasureTheory
open scoped Classical BigOperators

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1.H2 := by
  intro E X hE hEX M hMajor hInt
  let massSite (k : ℕ) := ∑ p ∈ (Icc 32 k).filter (fun p =>
    p.Prime ∧ (∀ q ∈ (p+2).primeFactorsList, p<q^10) ∧
    (p+2).primeFactorsList.length=3 ∧
    ((p+2).primeFactorsList.filter (fun q => decide (q^5≤p^2))).length=1),
    (log (p:ℝ)/(p:ℝ))*(1/2:ℝ)
  let scale (u : ℝ × ℝ × ℝ) := u.1*u.2.1*u.2.2
  let win (u : ℝ × ℝ × ℝ) :=
    1≤u.1 ∧ 1≤u.2.1 ∧ 1≤u.2.2 ∧ (E:ℝ)<8*scale u ∧ scale u≤(X:ℝ)+2 ∧
    scale u/2<(2*u.1)^10 ∧ (scale u/2)^2<(2*u.2.1)^5 ∧ u.2.1≤2*u.2.2
  let W (u : ℝ × ℝ × ℝ) :=
    if win u then (max 0 ((1+2/(E:ℝ))*log (8*scale u)/2)*
      ((u.1^2)⁻¹*((u.2.1^2)⁻¹*(u.2.2^2)⁻¹)))*M u else 0
  have hmass (k : ℕ) : massSite k = TwinH2.mass k := by
    unfold massSite TwinH2.mass
    apply sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [mem_filter]
    exact and_congr_right (fun _ => TwinH2.site_iff_ordered p)
  have hwindow : TwinH2.BoxSum.windowMajorant E X M = W := by
    funext u
    dsimp only [TwinH2.BoxSum.windowMajorant,TwinH2.BoxSum.InShellWindow,
      TwinH2.BoxSum.weightCap,TwinH2.BoxSum.boxScale,TwinH2.BoxSum.boxDensity,W,win,scale]
    have sameCut (P : Prop) (x y : ℝ) (d e : Decidable P) :
        @ite ℝ P d x y = @ite ℝ P e x y := by rw [Subsingleton.elim d e]
    exact sameCut _ _ _ _ _
  have hi : Integrable (TwinH2.BoxSum.windowMajorant E X M) TwinH2.BoxSum.boxMeasure := by
    rw [hwindow]; exact hInt
  have h := TwinH2.BoxSum.mass_sub_le_box_integral hE hEX M hMajor hi
  rw [←hmass X,←hmass E,hwindow] at h
  exact h
