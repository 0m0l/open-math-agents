import OMAStatements.S_oeis_a162174
import Mathlib

open Finset Filter ArithmeticFunction
open scoped BigOperators Topology ArithmeticFunction.Moebius

noncomputable section

namespace OMA.LevelPrimeDensity

/- For a gap h, sift the product (p - h)p(p + h) by primes q with G < q ≤ Y,
where h ≤ G. The three roots are distinct modulo each such q. A level-classified
prime with p - h ≥ Y² survives this sieve. The sum of the gaps bounds the number
of gaps greater than G. -/

/- The Selberg weights and the squarefree harmonic sum estimate are from
Erdos1094.erdos_1094.R1.H2. -/

noncomputable section SieveWeightsSection
open Finset Nat ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius
namespace SieveWeights
def sieveG (s:BoundingSieve) (z:ℕ):ℝ:=
  ∑ d∈s.prodPrimes.divisors, if d ≤ z then s.selbergTerms d else 0
lemma sieveG_pos (s:BoundingSieve) {z:ℕ} (hz:1 ≤ z):0 < sieveG s z:=by
  classical
  unfold sieveG
  apply Finset.sum_pos'
  · intro d hd
    split_ifs
    · exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hd)).le
    · rfl
  · refine ⟨1, Nat.one_mem_divisors.mpr s.prodPrimes_ne_zero, ?_⟩
    rw [if_pos hz]
    exact s.selbergTerms_pos (one_dvd _)
def sieveTail (s:BoundingSieve) (z d:ℕ):ℝ:=
  ∑ e∈s.prodPrimes.divisors, if d ∣ e∧e ≤ z then s.selbergTerms e else 0
def sieveLambda (s:BoundingSieve) (z d:ℕ):ℝ:=
  (s.nu d)⁻¹*(μ d:ℝ)*(sieveG s z)⁻¹*sieveTail s z d
lemma sieveTail_nonneg (s:BoundingSieve) (z d:ℕ):0 ≤ sieveTail s z d:=by
  classical
  apply Finset.sum_nonneg
  intro e he
  split_ifs
  · exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors he)).le
  · rfl
lemma sieveTail_le (s:BoundingSieve) (z d:ℕ):sieveTail s z d ≤ sieveG s z:=by
  classical
  apply Finset.sum_le_sum
  intro e he
  split_ifs with h h'
  · rfl
  · exact False.elim (h' h.2)
  · exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors he)).le
  · rfl
lemma sieveLambda_one (s:BoundingSieve) {z:ℕ} (hz:1 ≤ z):
    sieveLambda s z 1=1:=by
  classical
  have he:sieveTail s z 1=sieveG s z:=by simp [sieveTail, sieveG]
  simp [sieveLambda, s.nu_mult.1, he,
    (sieveG_pos s hz).ne']
lemma sieveLambda_eq_zero_of_not_dvd (s:BoundingSieve) (z d:ℕ)
    (hd: ¬ d ∣ s.prodPrimes):sieveLambda s z d=0:=by
  classical
  have he:sieveTail s z d=0:=by
    apply Finset.sum_eq_zero
    intro e he
    exact if_neg (fun h=> hd (h.1.trans (Nat.dvd_of_mem_divisors he)))
  simp [sieveLambda, he]
lemma sieveLambda_eq_zero_of_lt (s:BoundingSieve) {z d:ℕ}
    (hd:z < d):sieveLambda s z d=0:=by
  classical
  have he:sieveTail s z d=0:=by
    apply Finset.sum_eq_zero
    intro e he
    apply if_neg
    intro h
    have:=Nat.le_of_dvd (Nat.pos_of_mem_divisors he) h.1
    omega
  simp [sieveLambda, he]
lemma nu_mul_sieveLambda (s:BoundingSieve) (z:ℕ) {d:ℕ}
    (hd:d ∣ s.prodPrimes):
    s.nu d*sieveLambda s z d=(μ d:ℝ)*(sieveG s z)⁻¹*sieveTail s z d:=by
  unfold sieveLambda
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (s.nu_ne_zero hd), one_mul]
lemma moebius_upper_divisor_sum (l m:ℕ) (hm:Squarefree m):
    (∑ d∈m.divisors, if l ∣ d then (μ d:ℤ) else 0)=
      if l=m then (μ l:ℤ) else 0:=by
  have hm_pos:0 < m:=Nat.pos_of_ne_zero hm.ne_zero
  revert hm
  revert m
  apply (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on
    {n | Squarefree n} (fun _ _=> Squarefree.squarefree_of_dvd)).mpr
  intro m hm_pos hm
  rw [sum_divisorsAntidiagonal' (f:=fun x y=> μ x • if l=y then μ l else 0)]
  by_cases hl:l ∣ m
  · rw [if_pos hl, sum_eq_single l]
    · have hmul:m/l*l=m:=Nat.div_mul_cancel hl
      rw [if_pos rfl, smul_eq_mul,
        ← isMultiplicative_moebius.map_mul_of_coprime, hmul]
      apply coprime_of_squarefree_mul
      rw [hmul]
      exact hm
    · intro d _ hdl
      rw [if_neg hdl.symm, smul_zero]
    · intro h
      exact False.elim (h (Nat.mem_divisors.mpr ⟨hl, hm_pos.ne'⟩))
  · rw [if_neg hl, sum_eq_zero]
    intro d hd
    rw [if_neg, smul_zero]
    intro h
    subst d
    exact hl (Nat.dvd_of_mem_divisors hd)
lemma moebius_interval_sum {P:ℕ} (hP:Squarefree P) (l m:ℕ)
    (hm:m ∣ P):
    (∑ d∈P.divisors, if l ∣ d∧d ∣ m then (μ d:ℝ) else 0)=
      if l=m then (μ l:ℝ) else 0:=by
  have h:(∑ d∈P.divisors, if l ∣ d∧d ∣ m then (μ d:ℤ) else 0)=
      if l=m then (μ l:ℤ) else 0:=by
    rw [← moebius_upper_divisor_sum l m (Squarefree.squarefree_of_dvd hm hP)]
    rw [← Nat.divisors_filter_dvd_of_dvd hP.ne_zero hm, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d hd
    split_ifs <;> aesop
  exact_mod_cast h
lemma sieveLambda_diagonal (s:BoundingSieve) (z:ℕ) {l:ℕ}
    (hl:l∈s.prodPrimes.divisors):
    (∑ d∈s.prodPrimes.divisors, if l ∣ d then s.nu d*sieveLambda s z d else 0)=
      if l ≤ z then s.selbergTerms l*(μ l:ℝ)*(sieveG s z)⁻¹ else 0:=by
  classical
  calc
    _= ∑ d∈s.prodPrimes.divisors, ∑ k∈s.prodPrimes.divisors,
        if l ∣ d∧d ∣ k∧k ≤ z then
          s.selbergTerms k*(sieveG s z)⁻¹*(μ d:ℝ) else 0:=by
      apply Finset.sum_congr rfl
      intro d hd
      rw [nu_mul_sieveLambda s z (Nat.dvd_of_mem_divisors hd)]
      unfold sieveTail
      rw [Finset.mul_sum, Finset.ite_sum_zero]
      apply Finset.sum_congr rfl
      intro k hk
      split_ifs <;> ring_nf <;> aesop
    _= ∑ k∈s.prodPrimes.divisors, if k ≤ z then
        (∑ d∈s.prodPrimes.divisors, if l ∣ d∧d ∣ k then (μ d:ℝ) else 0)*
          s.selbergTerms k*(sieveG s z)⁻¹ else 0:=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.sum_mul, Finset.sum_mul, Finset.ite_sum_zero]
      apply Finset.sum_congr rfl
      intro d hd
      split_ifs <;> ring_nf <;> aesop
    _=_:=by
      rw [Finset.sum_eq_single l]
      · rw [moebius_interval_sum s.prodPrimes_squarefree l l
          (Nat.dvd_of_mem_divisors hl)]
        simp [mul_comm]
      · intro k hk hkl
        rw [moebius_interval_sum s.prodPrimes_squarefree l k
          (Nat.dvd_of_mem_divisors hk)]
        simp [Ne.symm hkl]
      · exact fun h=> False.elim (h hl)
lemma sieveLambda_main (s:BoundingSieve) {z:ℕ} (hz:1 ≤ z):
    s.mainSum (BoundingSieve.lambdaSquared (sieveLambda s z))=(sieveG s z)⁻¹:=by
  classical
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  calc
    _= ∑ l∈s.prodPrimes.divisors,
        (if l ≤ z then s.selbergTerms l else 0)*(sieveG s z)⁻¹^2:=by
      apply Finset.sum_congr rfl
      intro l hl
      rw [sieveLambda_diagonal s z hl]
      have hg:=(s.selbergTerms_pos (Nat.dvd_of_mem_divisors hl)).ne'
      have hm:(μ l:ℝ)^2=1:=by
        exact_mod_cast moebius_sq_eq_one_of_squarefree
          (s.squarefree_of_mem_divisors_prodPrimes hl)
      split_ifs
      · rw [mul_pow, mul_pow, hm, mul_one]
        field_simp
      · simp
    _=sieveG s z*(sieveG s z)⁻¹^2:=by rw [← Finset.sum_mul]; rfl
    _=_:=by field_simp [(sieveG_pos s hz).ne']
lemma abs_sieveLambda_le_nu_inv (s:BoundingSieve) {z d:ℕ} (hz:1 ≤ z)
    (hd:d ∣ s.prodPrimes): |sieveLambda s z d| ≤ (s.nu d)⁻¹:=by
  have hnu:=s.nu_pos_of_dvd_prodPrimes hd
  have hg:=sieveG_pos s hz
  have hm: |(μ d:ℝ)| =1:=by
    exact_mod_cast abs_moebius_eq_one_of_squarefree (s.squarefree_of_dvd_prodPrimes hd)
  unfold sieveLambda
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hnu), hm, mul_one,
    abs_of_pos (inv_pos.mpr hg), abs_of_nonneg (sieveTail_nonneg s z d)]
  calc
    _ ≤ (s.nu d)⁻¹*(sieveG s z)⁻¹*sieveG s z:=
      mul_le_mul_of_nonneg_left (sieveTail_le s z d)
        (mul_nonneg (inv_nonneg.mpr hnu.le) (inv_nonneg.mpr hg.le))
    _=_:=by rw [mul_assoc, inv_mul_cancel₀ hg.ne', mul_one]
lemma abs_sieveLambda_le_self (s:BoundingSieve) {z d:ℕ} (hz:1 ≤ z)
    (hnu: ∀ d, d ∣ s.prodPrimes→(1:ℝ)/(d:ℝ) ≤ s.nu d)
    (hd:d ∣ s.prodPrimes): |sieveLambda s z d| ≤ (d:ℝ):=by
  have hdpos:0 < (d:ℝ):=by
    exact_mod_cast Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero s.prodPrimes_ne_zero)
  refine (abs_sieveLambda_le_nu_inv s hz hd).trans ?_
  rw [inv_le_iff_one_le_mul₀ (s.nu_pos_of_dvd_prodPrimes hd)]
  have h:=(div_le_iff₀ hdpos).mp (hnu d hd)
  nlinarith
lemma divisor_triple_sum (f:ℕ→ℕ→ℕ→ℝ) (n:ℕ):
    (∑ d∈n.divisors, ∑ d1∈d.divisors, ∑ d2∈d.divisors,
      if d=Nat.lcm d1 d2 then f d1 d2 d else 0)=
    (∑ d∈n.divisors, ∑ d1∈n.divisors, ∑ d2∈n.divisors,
      if d=Nat.lcm d1 d2 then f d1 d2 d else 0):=by
  congr! 1 with d hd
  rw [mem_divisors] at hd
  suffices ∀ d1 d2, (d1 ∣ d∧d2 ∣ d∧d=d1.lcm d2)=(d=d1.lcm d2) by
    simp_rw [← Nat.divisors_filter_dvd_of_dvd hd.2 hd.1,
      sum_filter, ite_sum_zero, ← ite_and, this]
  simp+contextual [← and_assoc, Nat.dvd_lcm_left, Nat.dvd_lcm_right]
lemma errSum_lambdaSquared_le (s:BoundingSieve) (w:ℕ→ℝ):
    s.errSum (BoundingSieve.lambdaSquared w) ≤
      ∑ d1∈s.prodPrimes.divisors, ∑ d2∈s.prodPrimes.divisors,
        |w d1| * |w d2| * |s.rem (Nat.lcm d1 d2)| :=by
  classical
  calc
    _ ≤ ∑ d∈s.prodPrimes.divisors, ∑ d1∈d.divisors, ∑ d2∈d.divisors,
        if d=Nat.lcm d1 d2 then |w d1| * |w d2| * |s.rem d| else 0:=by
      unfold BoundingSieve.errSum BoundingSieve.lambdaSquared
      apply Finset.sum_le_sum
      intro d hd
      have habs:
          |∑ d1∈d.divisors, ∑ d2∈d.divisors,
              if d=Nat.lcm d1 d2 then w d1*w d2 else 0| ≤
          ∑ d1∈d.divisors, ∑ d2∈d.divisors,
              |if d=Nat.lcm d1 d2 then w d1*w d2 else 0| :=by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        apply Finset.sum_le_sum
        intro d1 hd1
        exact Finset.abs_sum_le_sum_abs _ _
      calc
        _ ≤ _:=mul_le_mul_of_nonneg_right habs (abs_nonneg (s.rem d))
        _=_:=by
          simp_rw [Finset.sum_mul, abs_ite, abs_mul, abs_zero, ite_mul, zero_mul]
    _= ∑ d∈s.prodPrimes.divisors, ∑ d1∈s.prodPrimes.divisors,
        ∑ d2∈s.prodPrimes.divisors,
          if d=Nat.lcm d1 d2 then |w d1| * |w d2| * |s.rem d| else 0:=
      divisor_triple_sum _ _
    _=_:=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d1 hd1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d2 hd2
      have h:Nat.lcm d1 d2 ∣ s.prodPrimes:=
        Nat.lcm_dvd_iff.mpr ⟨Nat.dvd_of_mem_divisors hd1, Nat.dvd_of_mem_divisors hd2⟩
      rw [Finset.sum_ite_eq_of_mem' _ _ _ (Nat.mem_divisors.mpr ⟨h, s.prodPrimes_ne_zero⟩)]
lemma sieveLambda_error (s:BoundingSieve) {z:ℕ} (hz:1 ≤ z)
    (hnu: ∀ d, d ∣ s.prodPrimes→(1:ℝ)/(d:ℝ) ≤ s.nu d)
    (hrem: ∀ d, d ∣ s.prodPrimes→ |s.rem d| ≤ (d:ℝ)):
    s.errSum (BoundingSieve.lambdaSquared (sieveLambda s z)) ≤ (z:ℝ)^6:=by
  classical
  let D:=s.prodPrimes.divisors.filter (fun d=> d ≤ z)
  have hD:D.card ≤ z:=by
    calc
      D.card ≤ (Finset.Icc 1 z).card:=by
        apply Finset.card_le_card
        intro d hd
        obtain ⟨hd, hdz⟩:=Finset.mem_filter.mp hd
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, hdz⟩
      _=z:=by simp
  have hDc:(D.card:ℝ) ≤ (z:ℝ):=by exact_mod_cast hD
  calc
    _ ≤ ∑ d1∈s.prodPrimes.divisors, ∑ d2∈s.prodPrimes.divisors,
        |sieveLambda s z d1| * |sieveLambda s z d2| * |s.rem (Nat.lcm d1 d2)| :=
      errSum_lambdaSquared_le s _
    _ ≤ ∑ d1∈s.prodPrimes.divisors, ∑ d2∈s.prodPrimes.divisors,
        if d1 ≤ z∧d2 ≤ z then (z:ℝ)^4 else 0:=by
      apply Finset.sum_le_sum
      intro d1 hd1
      apply Finset.sum_le_sum
      intro d2 hd2
      by_cases h1:d1 ≤ z
      · by_cases h2:d2 ≤ z
        · rw [if_pos ⟨h1, h2⟩]
          have hc1:(d1:ℝ) ≤ (z:ℝ):=by exact_mod_cast h1
          have hc2:(d2:ℝ) ≤ (z:ℝ):=by exact_mod_cast h2
          have hl1:=(abs_sieveLambda_le_self s hz hnu
            (Nat.dvd_of_mem_divisors hd1)).trans hc1
          have hl2:=(abs_sieveLambda_le_self s hz hnu
            (Nat.dvd_of_mem_divisors hd2)).trans hc2
          have hprod: |sieveLambda s z d1| * |sieveLambda s z d2| ≤ (z:ℝ)^2:=by
            simpa only [pow_two] using mul_le_mul hl1 hl2
              (abs_nonneg (sieveLambda s z d2)) (Nat.cast_nonneg z)
          have hlcm:Nat.lcm d1 d2 ≤ d1*d2:=by
            apply Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_mem_divisors hd1)
              (Nat.pos_of_mem_divisors hd2))
            exact Nat.lcm_dvd_iff.mpr ⟨⟨d2, rfl⟩, ⟨d1, Nat.mul_comm _ _⟩⟩
          have hlcmc:(Nat.lcm d1 d2:ℝ) ≤ (d1:ℝ)*(d2:ℝ):=by
            exact_mod_cast hlcm
          have hr: |s.rem (Nat.lcm d1 d2)| ≤ (z:ℝ)^2:=by
            calc
              _ ≤ (Nat.lcm d1 d2:ℝ):=hrem _
                (Nat.lcm_dvd_iff.mpr ⟨Nat.dvd_of_mem_divisors hd1,
                  Nat.dvd_of_mem_divisors hd2⟩)
              _ ≤ (d1:ℝ)*(d2:ℝ):=hlcmc
              _ ≤ (z:ℝ)^2:=by
                simpa only [pow_two] using mul_le_mul hc1 hc2
                  (Nat.cast_nonneg d2) (Nat.cast_nonneg z)
          calc
            _ ≤ (z:ℝ)^2*(z:ℝ)^2:=mul_le_mul hprod hr
              (abs_nonneg _) (sq_nonneg _)
            _=_:=by ring
        · rw [sieveLambda_eq_zero_of_lt s (Nat.lt_of_not_ge h2)]
          simp [h2]
      · rw [sieveLambda_eq_zero_of_lt s (Nat.lt_of_not_ge h1)]
        simp [h1]
    _=(D.card:ℝ)^2*(z:ℝ)^4:=by
      simp only [ite_and, ← Finset.ite_sum_zero, ← Finset.sum_filter]
      simp [D, pow_two, mul_assoc]
    _ ≤ (z:ℝ)^6:=by
      have hsq:(D.card:ℝ)^2 ≤ (z:ℝ)^2:=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hDc 2
      calc
        _ ≤ (z:ℝ)^2*(z:ℝ)^4:=
          mul_le_mul_of_nonneg_right hsq (pow_nonneg (Nat.cast_nonneg z) _)
        _=_:=by ring
theorem weak_selberg_bound (s:BoundingSieve) (z:ℕ) (hz:1 ≤ z)
    (hnu: ∀ d, d ∣ s.prodPrimes→(1:ℝ)/(d:ℝ) ≤ s.nu d)
    (hrem: ∀ d, d ∣ s.prodPrimes→ |s.rem d| ≤ (d:ℝ)):
    s.siftedSum ≤ s.totalMass/sieveG s z+(z:ℝ)^6:=by
  have hs:=s.siftedSum_le_mainSum_errSum_of_upperMoebius
    (BoundingSieve.lambdaSquared (sieveLambda s z))
    (BoundingSieve.upperMoebius_lambdaSquared _ (sieveLambda_one s hz))
  rw [sieveLambda_main s hz] at hs
  exact hs.trans (by
    simpa only [div_eq_mul_inv] using
      add_le_add (le_refl (s.totalMass*(sieveG s z)⁻¹)) (sieveLambda_error s hz hnu hrem))
end SieveWeights
end SieveWeightsSection

open Finset
open scoped BigOperators
namespace Harmonic
def squarefreeHarmonic (M:ℕ):ℝ:=
  ∑ n∈(Icc 1 M).filter Squarefree, (n:ℝ)⁻¹
def intervalHarmonic (M:ℕ):ℝ:= ∑ n∈Icc 1 M, (n:ℝ)⁻¹
lemma intervalHarmonic_nonneg (M:ℕ):0 ≤ intervalHarmonic M:=
  Finset.sum_nonneg fun _ _=> inv_nonneg.mpr (Nat.cast_nonneg _)
lemma intervalHarmonic_log_lower (M:ℕ):
    Real.log ((M:ℝ)+1) ≤ intervalHarmonic M:=by
  induction M with
  | zero=> simp [intervalHarmonic]
  | succ M ih=>
    have hH:intervalHarmonic (M+1)=intervalHarmonic M+((M:ℝ)+1)⁻¹:=by
      unfold intervalHarmonic
      rw [Finset.sum_Icc_succ_top (by omega:1 ≤ M+1)]
      simp only [Nat.cast_add, Nat.cast_one]
    have hpos:(0:ℝ) < (M:ℝ)+1:=by positivity
    have hnext:(0:ℝ) < (M:ℝ)+1+1:=by positivity
    have hstep:=Real.log_le_sub_one_of_pos (div_pos hnext hpos)
    rw [Real.log_div hnext.ne' hpos.ne'] at hstep
    have he:((M:ℝ)+1+1)/((M:ℝ)+1) - 1=((M:ℝ)+1)⁻¹:=by
      field_simp [hpos.ne']
      ring
    rw [he] at hstep
    rw [hH]
    norm_num only [Nat.cast_succ]
    linarith
lemma intervalHarmonic_multiples (M r:ℕ) (hr:1 ≤ r):
    (∑ n∈(Icc 1 M).filter (fun n=> r ∣ n), (n:ℝ)⁻¹) ≤
      (r:ℝ)⁻¹*intervalHarmonic M:=by
  classical
  let t:=(Icc 1 M).filter (fun n=> r ∣ n)
  have hinj:Set.InjOn (fun n:ℕ=> n/r) t:=by
    intro x hx y hy hxy
    have hx':=(Finset.mem_filter.mp hx).2
    have hy':=(Finset.mem_filter.mp hy).2
    calc
      x=r*(x/r):=(Nat.mul_div_cancel' hx').symm
      _=r*(y/r):=congrArg (fun k=> r*k) hxy
      _=y:=Nat.mul_div_cancel' hy'
  have hsub:t.image (fun n=> n/r) ⊆ Icc 1 M:=by
    intro x hx
    obtain ⟨n, hn, rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨hn, hrn⟩:=Finset.mem_filter.mp hn
    obtain ⟨hn1, hnM⟩:=Finset.mem_Icc.mp hn
    apply Finset.mem_Icc.mpr
    refine ⟨?_, (Nat.div_le_self _ _).trans hnM⟩
    exact Nat.div_pos (Nat.le_of_dvd (by omega) hrn) (by omega)
  calc
    (∑ n∈t, (n:ℝ)⁻¹)=
        (r:ℝ)⁻¹* ∑ n∈t, ((n/r:ℕ):ℝ)⁻¹:=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      have heq:=Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
      have heq':(r:ℝ)*((n/r:ℕ):ℝ)=(n:ℝ):=by exact_mod_cast heq
      rw [← mul_inv, heq']
    _=(r:ℝ)⁻¹* ∑ n∈t.image (fun n=> n/r), (n:ℝ)⁻¹:=by
      rw [Finset.sum_image hinj]
    _ ≤ (r:ℝ)⁻¹*intervalHarmonic M:=by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=> by positivity)
lemma sum_filter_cover_le {α β:Type*} (s:Finset α) (t:Finset β)
    (P:α→Prop) (Q:β→α→Prop) [DecidablePred P]
    [∀ i, DecidablePred (Q i)] (f:α→ℝ) (hf: ∀ x∈s, 0 ≤ f x)
    (hc: ∀ x∈s, P x→ ∃ i∈t, Q i x):
    (∑ x∈s.filter P, f x) ≤ ∑ i∈t, ∑ x∈s.filter (Q i), f x:=by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x hx
  by_cases hPx:P x
  · rw [if_pos hPx]
    obtain ⟨i, hi, hQi⟩:=hc x hx hPx
    calc
      f x=if Q i x then f x else 0:=(if_pos hQi).symm
      _ ≤ ∑ j∈t, if Q j x then f x else 0:=by
        apply Finset.single_le_sum (f:=fun j=> if Q j x then f x else 0) _ hi
        intro j hj
        split_ifs <;> first | exact hf x hx | exact le_rfl
  · rw [if_neg hPx]
    exact Finset.sum_nonneg fun j _=> by
      split_ifs <;> first | exact hf x hx | exact le_rfl
lemma inverse_square_step (x:ℝ) (hx:1 ≤ x):
    ((x+1)⁻¹)^2 ≤ x⁻¹ - (x+1)⁻¹:=by
  have hx0:0 < x:=by linarith
  have hx1:0 < x+1:=by linarith
  have heq:x⁻¹ - (x+1)⁻¹=(x*(x+1))⁻¹:=by
    field_simp
    ring
  rw [heq, inv_pow]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  nlinarith
lemma inverse_square_tail_two (M:ℕ):
    (∑ p∈Finset.Icc 2 M, ((p:ℝ)⁻¹)^2) ≤ 3/4:=by
  by_cases hM:2 ≤ M
  · have hstrong:(∑ p∈Finset.Icc 3 M, ((p:ℝ)⁻¹)^2) ≤
        1/2 - (M:ℝ)⁻¹:=by
      induction M, hM using Nat.le_induction with
      | base=> norm_num
      | succ n hn ih=>
        rw [Finset.sum_Icc_succ_top (by omega:3 ≤ n+1)]
        have hn':(1:ℝ) ≤ n:=by exact_mod_cast (show 1 ≤ n by omega)
        have hstep:=inverse_square_step n hn'
        norm_num only [Nat.cast_add, Nat.cast_one] at*
        linarith
    have he:Icc 2 M=insert 2 (Icc 3 M):=by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [he, Finset.sum_insert (by simp)]
    norm_num
    simp only [inv_pow] at hstrong
    linarith [inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) M)]
  · have he:Finset.Icc 2 M= ∅ :=Finset.Icc_eq_empty (by omega)
    rw [he, Finset.sum_empty]
    norm_num
lemma squarefreeHarmonic_lower (M:ℕ):
    intervalHarmonic M/4 ≤ squarefreeHarmonic M:=by
  classical
  have hcover:(∑ n∈(Icc 1 M).filter (fun n=> ¬ Squarefree n), (n:ℝ)⁻¹) ≤
      ∑ p∈Icc 2 M, ∑ n∈(Icc 1 M).filter (fun n=> p*p ∣ n), (n:ℝ)⁻¹:=by
    apply sum_filter_cover_le (Icc 1 M) (Icc 2 M) (fun n=> ¬ Squarefree n)
      (fun p n=> p*p ∣ n) (fun n=> (n:ℝ)⁻¹) (fun _ _=> by positivity)
    intro n hn hbad
    rw [Nat.squarefree_iff_prime_squarefree] at hbad
    push Not at hbad
    obtain ⟨p, hp, hpn⟩:=hbad
    obtain ⟨hn1, hnM⟩:=Finset.mem_Icc.mp hn
    refine ⟨p, Finset.mem_Icc.mpr ⟨hp.two_le, ?_⟩, hpn⟩
    exact (Nat.le_of_dvd (by omega) ((dvd_mul_right p p).trans hpn)).trans hnM
  have hsum:(∑ p∈Icc 2 M, ∑ n∈(Icc 1 M).filter (fun n=> p*p ∣ n),
      (n:ℝ)⁻¹) ≤ 3/4*intervalHarmonic M:=by
    calc
      _ ≤ ∑ p∈Icc 2 M, ((p:ℝ)⁻¹)^2*intervalHarmonic M:=by
        apply Finset.sum_le_sum
        intro p hp
        have hp1:1 ≤ p:=by have:=(Finset.mem_Icc.mp hp).1; omega
        simpa [Nat.cast_mul, mul_inv, pow_two] using
          intervalHarmonic_multiples M (p*p) (by nlinarith)
      _=(∑ p∈Icc 2 M, ((p:ℝ)⁻¹)^2)*intervalHarmonic M:=by
        rw [Finset.sum_mul]
      _ ≤ 3/4*intervalHarmonic M:=
        mul_le_mul_of_nonneg_right (inverse_square_tail_two M) (intervalHarmonic_nonneg M)
  have hpart:=Finset.sum_filter_add_sum_filter_not (Icc 1 M) Squarefree
    (fun n=> (n:ℝ)⁻¹)
  change squarefreeHarmonic M+_=intervalHarmonic M at hpart
  linarith
lemma squarefreeHarmonic_log_lower (M:ℕ):
    Real.log ((M:ℝ)+1)/4 ≤ squarefreeHarmonic M:=
  (div_le_div_of_nonneg_right (intervalHarmonic_log_lower M) (by norm_num)).trans
    (squarefreeHarmonic_lower M)
end Harmonic

open OMA.S_oeis_a162174

private theorem p_strictMono : StrictMono p :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private theorem p_add_gap (n : ℕ) : p n + gap n = p (n + 1) :=
  Nat.add_sub_of_le (p_strictMono.monotone (Nat.le_succ n))

private theorem gap_pos (n : ℕ) : 0 < gap n :=
  Nat.sub_pos_of_lt (p_strictMono (Nat.lt_succ_self n))

private theorem sum_gap (N : ℕ) : (∑ n ∈ range N, gap n) + p 0 = p N := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, add_right_comm, ih, p_add_gap]

/-- At a level-classified prime, every divisor of the jump up to its square root
is at most the gap. -/
private theorem not_dvd_jump {n d : ℕ} (hn : level n < weight n)
    (hd : gap n < d) (hs : d ^ 2 ≤ p n - gap n) : ¬ d ∣ p n - gap n := by
  intro hdvd
  have hdpos : 0 < d := by omega
  have hdsq : d ≤ d ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul_right d (show 1 ≤ d by omega)
  have hj : jmp n = p n - gap n := if_pos (hd.trans_le (hdsq.trans hs))
  rw [← hj] at hs hdvd
  let S := (Icc 1 (jmp n)).filter (fun t => t ∣ jmp n ∧ gap n < t)
  have hm : d ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨hdpos, hdsq.trans hs⟩, hdvd, hd⟩
  have hS : S.Nonempty := ⟨d, hm⟩
  have hw : weight n = S.min' hS := dif_pos hS
  have hwd : weight n ≤ d := hw ▸ Finset.min'_le S d hm
  have hwpos : 0 < weight n := by
    rw [hw]
    exact (mem_Icc.mp (mem_filter.mp (Finset.min'_mem S hS)).1).1
  have hmul : weight n * weight n ≤ jmp n := by
    exact (Nat.mul_le_mul hwd hwd).trans (by simpa [pow_two] using hs)
  rw [level, if_neg hwpos.ne'] at hn
  exact (not_lt_of_ge ((Nat.le_div_iff_mul_le hwpos).mpr hmul)) hn

private def primeProduct (P : Finset ℕ) : ℕ := ∏ q ∈ P, q

private theorem primeProduct_squarefree {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) :
    Squarefree (primeProduct P) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro a ha b hb hab
    exact Nat.coprime_iff_isRelPrime.mp ((hP a ha).coprime_iff_not_dvd.mpr
      (fun h => hab ((Nat.prime_dvd_prime_iff_eq (hP a ha) (hP b hb)).mp h)))
  · intro a ha
    exact (hP a ha).squarefree

private theorem primeFactors_primeProduct {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) :
    (primeProduct P).primeFactors = P := Nat.primeFactors_prod hP

private theorem prime_dvd_primeProduct {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime)
    {q : ℕ} (hq : q.Prime) : q ∣ primeProduct P ↔ q ∈ P := by
  have hm : q ∈ (primeProduct P).primeFactors ↔ q ∈ P := by
    rw [primeFactors_primeProduct hP]
  simpa only [Nat.mem_primeFactors_of_ne_zero (primeProduct_squarefree hP).ne_zero,
    hq, true_and] using hm

private theorem sum_subsets_insert {P : Finset ℕ} {a : ℕ} (ha : a ∉ P)
    (f : Finset ℕ → ℝ) :
    ∑ S ∈ (insert a P).powerset, f S =
      (∑ S ∈ P.powerset, f S) + ∑ S ∈ P.powerset, f (insert a S) := by
  have hs : ∀ S ∈ P.powerset, a ∉ S :=
    fun S hS h => ha (mem_powerset.mp hS h)
  rw [powerset_insert, sum_union, sum_image]
  · intro S hS T hT h
    exact (erase_insert (hs S hS)).symm.trans ((congrArg (fun U : Finset ℕ => U.erase a)
      h).trans (erase_insert (hs T hT)))
  · refine disjoint_left.mpr fun S hS h => ?_
    obtain ⟨T, _, rfl⟩ := mem_image.mp h
    exact hs _ hS (mem_insert_self _ _)

/-- The weighted first moment of the sum of the elements chosen from a finite set. -/
private theorem subset_moment (P : Finset ℕ) (w b : ℕ → ℝ) (hw : ∀ q ∈ P, 0 ≤ w q) :
    (∑ S ∈ P.powerset, (∏ q ∈ S, w q) * ∑ q ∈ S, b q) =
      (∏ q ∈ P, (1 + w q)) * ∑ q ∈ P, w q / (1 + w q) * b q := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a P ha ih =>
    rw [sum_subsets_insert ha, prod_insert ha, sum_insert ha, ih (fun q hq =>
      hw q (mem_insert_of_mem hq))]
    have hsecond :
        (∑ S ∈ P.powerset, (∏ q ∈ insert a S, w q) * ∑ q ∈ insert a S, b q) =
          w a * ((∏ q ∈ P, (1 + w q)) * b a +
            ∑ S ∈ P.powerset, (∏ q ∈ S, w q) * ∑ q ∈ S, b q) := by
      rw [mul_add, prod_one_add P, sum_mul, mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro S hS
      have h : a ∉ S := fun hn => ha (mem_powerset.mp hS hn)
      rw [prod_insert h, sum_insert h]
      ring
    rw [hsecond, ih (fun q hq => hw q (mem_insert_of_mem hq))]
    have hn : 1 + w a ≠ 0 := by linarith [hw a (mem_insert_self a P)]
    field_simp [hn]
    ring

/-- At least half the product mass lies on subsets whose product is at most `Z`. -/
private theorem truncated_subset_mass {P : Finset ℕ} {Z : ℕ} (hZ : 1 < Z)
    (hP : ∀ q ∈ P, q.Prime) (w : ℕ → ℝ) (hw : ∀ q ∈ P, 0 ≤ w q)
    (hmean : (∑ q ∈ P, w q / (1 + w q) * Real.log q) ≤ Real.log Z / 2) :
    (∏ q ∈ P, (1 + w q)) / 2 ≤
      ∑ S ∈ P.powerset, if primeProduct S ≤ Z then ∏ q ∈ S, w q else 0 := by
  let mass : ℝ := ∏ q ∈ P, (1 + w q)
  have hmass : 0 ≤ mass := prod_nonneg (fun q hq => by linarith [hw q hq])
  have hlog : 0 < Real.log Z := Real.log_pos (by exact_mod_cast hZ)
  have hbound :
      Real.log Z * (∑ S ∈ P.powerset, if primeProduct S ≤ Z then 0 else ∏ q ∈ S, w q) ≤
        mass * (Real.log Z / 2) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ S ∈ P.powerset, (∏ q ∈ S, w q) * ∑ q ∈ S, Real.log q := by
        apply sum_le_sum
        intro S hS
        have hSP := mem_powerset.mp hS
        have hnon := prod_nonneg (fun q hq => hw q (hSP hq))
        have hlogs : Real.log (primeProduct S) = ∑ q ∈ S, Real.log q := by
          unfold primeProduct
          rw [Nat.cast_prod, Real.log_prod]
          exact fun q hq => by exact_mod_cast (hP q (hSP hq)).ne_zero
        by_cases h : primeProduct S ≤ Z
        · rw [if_pos h, mul_zero, ← hlogs]
          exact mul_nonneg hnon (Real.log_natCast_nonneg _)
        · rw [if_neg h, mul_comm (Real.log (Z : ℝ)), ← hlogs]
          exact mul_le_mul_of_nonneg_left
            (Real.log_le_log (by positivity) (by exact_mod_cast (le_of_not_ge h))) hnon
      _ ≤ _ := by
        rw [subset_moment P w (fun q => Real.log q) hw]
        exact mul_le_mul_of_nonneg_left hmean hmass
  have htail : (∑ S ∈ P.powerset,
      if primeProduct S ≤ Z then 0 else ∏ q ∈ S, w q) ≤ mass / 2 := by
    apply le_of_mul_le_mul_left _ hlog
    calc
      _ ≤ mass * (Real.log Z / 2) := hbound
      _ = Real.log Z * (mass / 2) := by ring
  have hsplit : (∑ S ∈ P.powerset, if primeProduct S ≤ Z then ∏ q ∈ S, w q else 0) +
      (∑ S ∈ P.powerset, if primeProduct S ≤ Z then 0 else ∏ q ∈ S, w q) = mass := by
    rw [← sum_add_distrib, show mass = ∑ S ∈ P.powerset, ∏ q ∈ S, w q from prod_one_add P]
    exact sum_congr rfl (fun S _ => by split_ifs <;> simp)
  linarith

/-- Divisors of a squarefree product correspond to subsets of its prime factors. -/
private theorem sum_subsets_eq_sum_divisors {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime)
    (f : ℕ → ℝ) :
    ∑ S ∈ P.powerset, f (primeProduct S) = ∑ d ∈ (primeProduct P).divisors, f d := by
  apply sum_bij (fun S _ => primeProduct S)
  · intro S hS
    exact Nat.mem_divisors.mpr ⟨Finset.prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hS),
      (primeProduct_squarefree hP).ne_zero⟩
  · intro S hS T hT h
    rw [← primeFactors_primeProduct (fun q hq => hP q (mem_powerset.mp hS hq)),
      ← primeFactors_primeProduct (fun q hq => hP q (mem_powerset.mp hT hq)), h]
  · intro d hd
    have hdiv := Nat.dvd_of_mem_divisors hd
    have hsq := (primeProduct_squarefree hP).squarefree_of_dvd hdiv
    refine ⟨d.primeFactors, mem_powerset.mpr ?_, Nat.prod_primeFactors_of_squarefree hsq⟩
    rw [← primeFactors_primeProduct hP]
    exact Nat.primeFactors_mono hdiv (primeProduct_squarefree hP).ne_zero
  · intros
    rfl

/- The factorial estimate is the first Mertens bound used in
Erdos1141.erdos_1141.variants.mertens_third. -/
private theorem sum_div_log_le (t : ℕ) :
    ∑ q ∈ Nat.primesLE t, ((t / q : ℕ) : ℝ) * Real.log q
      ≤ Real.log (t.factorial) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := Nat.primesLE t) ?_ ?_)
  · apply sum_le_sum
    intro q hq
    have hpp := Nat.prime_of_mem_primesLE hq
    apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg q)
    rw [Nat.factorization_factorial hpp (Nat.lt_succ_of_le (Nat.log_le_self q t))]
    have h1 : 1 ∈ Ico 1 (t + 1) := by
      have := hpp.two_le
      have := (Nat.mem_primesLE.mp hq).1
      simp only [mem_Ico]
      omega
    have := Finset.single_le_sum (f := fun i => t / q ^ i) (fun _ _ => Nat.zero_le _) h1
    simp only [pow_one] at this
    exact_mod_cast this
  · intro q hq
    obtain ⟨hqt, hpp⟩ := Nat.mem_primesLE.mp hq
    rw [Nat.support_factorization, Nat.mem_primeFactors]
    exact ⟨hpp, Nat.dvd_factorial hpp.pos hqt, Nat.factorial_ne_zero t⟩
  · intro q _ _
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)

private theorem prime_log_sum_le {y : ℕ} (hy : 4 ≤ y) :
    ∑ q ∈ Nat.primesLE y, Real.log q / q ≤ 2 * Real.log y := by
  have hy0 : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  have hc : (y : ℝ) * (∑ q ∈ Nat.primesLE y, Real.log q / q) ≤
      (∑ q ∈ Nat.primesLE y, ((y / q : ℕ) : ℝ) * Real.log q) +
        ∑ q ∈ Nat.primesLE y, Real.log q := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro q hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (Nat.prime_of_mem_primesLE hq).pos
    have hdiv : (y : ℝ) / q ≤ (↑(y / q) : ℝ) + 1 := by
      rw [div_le_iff₀ hq0]
      have h := (Nat.lt_mul_div_succ y (show 0 < q by exact_mod_cast hq0)).le
      rw [mul_comm]
      exact_mod_cast h
    calc
      _ = ((y : ℝ) / q) * Real.log q := by ring
      _ ≤ ((↑(y / q) : ℝ) + 1) * Real.log q :=
        mul_le_mul_of_nonneg_right hdiv (Real.log_natCast_nonneg q)
      _ = _ := by ring
  have hf : Real.log (y.factorial : ℝ) ≤ y * Real.log y := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.factorial_le_pow y
  have ht := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg y)
  rw [Chebyshev.theta_eq_sum_primesLE_log] at ht
  have hl : Real.log 4 ≤ Real.log (y : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hy)
  have htotal : (y : ℝ) * (∑ q ∈ Nat.primesLE y, Real.log q / q) ≤
      (y : ℝ) * (2 * Real.log y) := by
    linarith [sum_div_log_le y, mul_le_mul_of_nonneg_right hl hy0.le]
  exact le_of_mul_le_mul_left htotal hy0

private def harmonicProduct (y : ℕ) : ℝ := ∏ q ∈ Nat.primesLE y, (1 + (q : ℝ)⁻¹)

private theorem subset_inv_prod (S : Finset ℕ) :
    (∏ q ∈ S, (q : ℝ)⁻¹) = (primeProduct S : ℝ)⁻¹ := by
  rw [primeProduct, Nat.cast_prod, Finset.prod_inv_distrib]

private theorem harmonicProduct_lower (y : ℕ) :
    Real.log (y : ℝ) / 4 ≤ harmonicProduct y := by
  have hl : Real.log (y : ℝ) ≤ Real.log ((y : ℝ) + 1) := by
    obtain rfl | hy := Nat.eq_zero_or_pos y
    · simp
    · exact Real.log_le_log (by positivity) (by linarith)
  refine (div_le_div_of_nonneg_right hl (by norm_num)).trans
    ((Harmonic.squarefreeHarmonic_log_lower y).trans ?_)
  unfold harmonicProduct Harmonic.squarefreeHarmonic
  rw [prod_one_add]
  simp_rw [subset_inv_prod]
  rw [sum_subsets_eq_sum_divisors (P := Nat.primesLE y)
    (fun q hq => Nat.prime_of_mem_primesLE hq) (fun d => (d : ℝ)⁻¹)]
  apply sum_le_sum_of_subset_of_nonneg
  · intro d hd
    obtain ⟨hdy, hsq⟩ := mem_filter.mp hd
    have hSub : d.primeFactors ⊆ Nat.primesLE y := fun q hq =>
      Nat.mem_primesLE.mpr ⟨
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) (Nat.dvd_of_mem_primeFactors hq)).trans
          (mem_Icc.mp hdy).2, Nat.prime_of_mem_primeFactors hq⟩
    refine Nat.mem_divisors.mpr ⟨?_,
      (primeProduct_squarefree (fun q hq => Nat.prime_of_mem_primesLE hq)).ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hSub
  · exact fun _ _ _ => by positivity

private theorem harmonicProduct_upper {y : ℕ} (hy : 4 ≤ y) :
    harmonicProduct y ≤ 12 * Real.log y := by
  have ht : 1 < y ^ 4 := lt_of_lt_of_le (by omega : 1 < y)
    (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  have hprime := fun q (hq : q ∈ Nat.primesLE y) => Nat.prime_of_mem_primesLE hq
  have hmean : (∑ q ∈ Nat.primesLE y, (q : ℝ)⁻¹ / (1 + (q : ℝ)⁻¹) * Real.log q)
      ≤ Real.log (↑(y ^ 4 : ℕ) : ℝ) / 2 := by
    push_cast
    rw [Real.log_pow]; norm_num only [Nat.cast_ofNat]; rw [show (4 : ℝ) * Real.log y / 2 = 2 * Real.log y by ring]
    refine le_trans (sum_le_sum (fun q hq => ?_)) (prime_log_sum_le hy)
    rw [div_eq_mul_inv (Real.log (q : ℝ)) (q : ℝ), mul_comm (Real.log (q : ℝ))]
    apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg q)
    apply div_le_self (by positivity)
    linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) q)]
  have htr := truncated_subset_mass ht hprime (fun q => (q : ℝ)⁻¹)
    (fun q _ => by positivity) hmean
  simp_rw [subset_inv_prod] at htr
  rw [sum_subsets_eq_sum_divisors hprime (fun d => if d ≤ y ^ 4 then (d : ℝ)⁻¹ else 0),
    ← sum_filter] at htr
  have hH : (∑ d ∈ (primeProduct (Nat.primesLE y)).divisors.filter (fun d => d ≤ y ^ 4),
      (d : ℝ)⁻¹) ≤ Harmonic.intervalHarmonic (y ^ 4) := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro d hd
      exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1, (mem_filter.mp hd).2⟩
    · intro d _ _
      positivity
  have hHar : Harmonic.intervalHarmonic (y ^ 4) ≤ 1 + 4 * Real.log y := by
    have hs := harmonic_le_one_add_log (y ^ 4)
    rw [harmonic_eq_sum_Icc] at hs
    push_cast at hs
    simpa [Harmonic.intervalHarmonic, Real.log_pow] using hs
  have hlog : 1 ≤ Real.log (y : ℝ) := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 4)
      (show (4 : ℝ) ≤ y by exact_mod_cast hy)
    rw [h4] at this
    linarith [Real.log_two_gt_d9]
  change harmonicProduct y / 2 ≤ _ at htr
  linarith

/- The residue-counting argument follows the pair sieve in
Erdos912.erdos_912.R1.H1, with three distinct roots at each sifted prime. -/
private def triple {R : Type*} [Semiring R] (h : ℕ) (a : R) : R :=
  a * (a + h) * (a + 2 * h)

private def roots (h d : ℕ) : Finset ℕ :=
  (range d).filter (fun a => d ∣ triple h a)

private theorem dvd_triple_iff_mod (d h a : ℕ) :
    d ∣ triple h a ↔ d ∣ triple h (a % d) := by
  have hm := Nat.mod_modEq a d
  have hcong : triple h (a % d) ≡ triple h a [MOD d] :=
    (hm.mul (hm.add_right h)).mul (hm.add_right (2 * h))
  rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h => hcong.trans h, fun h => hcong.symm.trans h⟩

private theorem roots_eq_card_zmod (h d : ℕ) [NeZero d] :
    (roots h d).card = (univ.filter (fun x : ZMod d => triple h x = 0)).card := by
  apply Finset.card_bij (fun (r : ℕ) _ => (r : ZMod d))
  · intro r hr
    simp only [roots, mem_filter, mem_range] at hr
    simp only [mem_filter, mem_univ, true_and]
    have hc := (ZMod.natCast_eq_zero_iff (triple h r) d).mpr hr.2
    simpa [triple, Nat.cast_mul, Nat.cast_add] using hc
  · intro r hr s hs he
    simp only [roots, mem_filter, mem_range] at hr hs
    have hh := congrArg ZMod.val he
    rwa [ZMod.val_cast_of_lt hr.1, ZMod.val_cast_of_lt hs.1] at hh
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    refine ⟨x.val, mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt x), ?_⟩,
      ZMod.natCast_rightInverse x⟩
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa [triple, Nat.cast_mul, Nat.cast_add, ZMod.natCast_rightInverse] using hx

private theorem roots_one (h : ℕ) : (roots h 1).card = 1 := by simp [roots]

private theorem roots_mul (h : ℕ) {m n : ℕ} (hcop : Nat.Coprime m n) :
    (roots h (m * n)).card = (roots h m).card * (roots h n).card := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [roots]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [roots]
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (m * n) := ⟨by positivity⟩
  rw [roots_eq_card_zmod, roots_eq_card_zmod, roots_eq_card_zmod,
    ← card_product, ← filter_product, univ_product_univ]
  let crt := ZMod.chineseRemainder hcop
  have hiff (x : ZMod (m * n)) :
      triple h x = 0 ↔ triple h (crt x).1 = 0 ∧ triple h (crt x).2 = 0 := by
    rw [← EmbeddingLike.map_eq_zero_iff (f := crt)]
    simp [triple, map_ofNat, Prod.ext_iff, Prod.fst_mul, Prod.fst_add, Prod.snd_mul, Prod.snd_add]
  apply Finset.card_bij (fun x _ => crt x)
  · intro x hx
    simpa using (hiff x).mp (by simpa using hx)
  · intro x y _ _ hxy
    exact crt.injective hxy
  · intro y hy
    refine ⟨crt.symm y, ?_, crt.apply_symm_apply y⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [hiff, crt.apply_symm_apply]
    simpa using hy

private theorem roots_prime {q h : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hh : 0 < h) (hhq : h < q) : (roots h q).card = 3 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have : Fact q.Prime := ⟨hq⟩
  have hh0 : (h : ZMod q) ≠ 0 := by
    intro he
    exact (not_le_of_gt hhq) (Nat.le_of_dvd hh ((ZMod.natCast_eq_zero_iff _ _).mp he))
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro he
    have hh2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using he)
    have := Nat.le_of_dvd (by decide : 0 < 2) hh2
    omega
  have h20 : (2 : ZMod q) * h ≠ 0 := mul_ne_zero h2 hh0
  have h12 : -(h : ZMod q) ≠ -(2 * (h : ZMod q)) := by
    intro he
    apply hh0
    linear_combination he
  rw [roots_eq_card_zmod]
  have heq : (univ.filter (fun x : ZMod q => triple h x = 0)) =
      {0, -(h : ZMod q), -(2 * (h : ZMod q))} := by
    ext x
    simp [triple, mul_eq_zero, add_eq_zero_iff_eq_neg, or_assoc]
  rw [heq, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simpa using h12
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun he => hh0 (neg_eq_zero.mp he.symm), fun he => h20 (neg_eq_zero.mp he.symm)⟩

private def rootArithmetic (h : ℕ) : ArithmeticFunction ℕ :=
  ⟨fun d => (roots h d).card, by simp [roots]⟩

private theorem rootArithmetic_mult (h : ℕ) : (rootArithmetic h).IsMultiplicative :=
  ⟨roots_one h, fun {_ _} hcop => roots_mul h hcop⟩

private def tripleNu : ArithmeticFunction ℝ :=
  (ArithmeticFunction.prodPrimeFactors (fun _ => (3 : ℝ))).pdiv .id

private theorem tripleNu_apply {d : ℕ} (hd : d ≠ 0) :
    tripleNu d = (3 : ℝ) ^ d.primeFactors.card / d := by
  simp [tripleNu, ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.id_apply, ArithmeticFunction.prodPrimeFactors_apply hd, Finset.prod_const]

private theorem tripleNu_prime {q : ℕ} (hq : q.Prime) :
    tripleNu q = 3 / q := by rw [tripleNu_apply hq.ne_zero, hq.primeFactors]; simp

private def sievePrimes (G Y : ℕ) : Finset ℕ :=
  (Nat.primesLE Y).filter (fun q => G < q)

private theorem mem_sievePrimes {G Y q : ℕ} :
    q ∈ sievePrimes G Y ↔ q.Prime ∧ q ≤ Y ∧ G < q := by
  simp [sievePrimes, Nat.mem_primesLE, and_assoc, and_left_comm]

private theorem sievePrimes_prime {G Y : ℕ} :
    ∀ q ∈ sievePrimes G Y, q.Prime := fun _ hq => (mem_sievePrimes.mp hq).1

private def tripleSieve (X h G Y : ℕ) (hG : 3 ≤ G) : BoundingSieve where
  support := (range X).image (triple h)
  prodPrimes := primeProduct (sievePrimes G Y)
  prodPrimes_squarefree := primeProduct_squarefree sievePrimes_prime
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := X
  nu := tripleNu
  nu_mult := by unfold tripleNu; arith_mult
  nu_pos_of_prime := fun q hq _ => by
    rw [tripleNu_prime hq]
    have : (0 : ℝ) < q := by exact_mod_cast hq.pos
    positivity
  nu_lt_one_of_prime := fun q hq hqd => by
    have hqG := (mem_sievePrimes.mp
      ((prime_dvd_primeProduct sievePrimes_prime hq).mp hqd)).2.2
    have hl : (3 : ℝ) < q := by exact_mod_cast (show 3 < q by omega)
    rw [tripleNu_prime hq, div_lt_one (by linarith)]
    exact hl

private theorem triple_injective {h : ℕ} (hh : 0 < h) :
    Function.Injective (triple h : ℕ → ℕ) := by
  apply StrictMono.injective
  intro a b hab
  unfold triple
  change a * (a + h) * (a + 2 * h) < b * (b + h) * (b + 2 * h)
  have h₁ := Nat.mul_lt_mul_of_pos_right hab (show 0 < a + h by omega)
  have h₂ : a * (a + h) < b * (b + h) :=
    h₁.trans_le (Nat.mul_le_mul_left b (by omega))
  exact (Nat.mul_lt_mul_of_pos_right h₂ (show 0 < a + 2 * h by omega)).trans_le
    (Nat.mul_le_mul_left _ (by omega))

private theorem tripleNu_eq_roots {G Y h d : ℕ} (hG : 3 ≤ G) (hh : 0 < h)
    (hhG : h ≤ G) (hd : d ∣ primeProduct (sievePrimes G Y)) :
    tripleNu d = (roots h d).card / (d : ℝ) := by
  have hs := (primeProduct_squarefree sievePrimes_prime).squarefree_of_dvd hd
  rw [tripleNu_apply hs.ne_zero]
  congr 1
  have hr := (rootArithmetic_mult h).prod_primeFactors hs
  change (∏ q ∈ d.primeFactors, (roots h q).card) = (roots h d).card at hr
  rw [← hr, Nat.cast_prod, ← Finset.prod_const]
  apply prod_congr rfl
  intro q hq
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqG := (mem_sievePrimes.mp ((prime_dvd_primeProduct sievePrimes_prime hqp).mp
    ((Nat.dvd_of_mem_primeFactors hq).trans hd))).2.2
  rw [roots_prime hqp (by omega) hh (by omega)]
  norm_num

private theorem tripleNu_lower {G Y d : ℕ} (hd : d ∣ primeProduct (sievePrimes G Y)) :
    (1 : ℝ) / d ≤ tripleNu d := by
  have hd0 := (primeProduct_squarefree sievePrimes_prime).squarefree_of_dvd hd
  rw [tripleNu_apply hd0.ne_zero]
  exact div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (Nat.cast_nonneg _)

private theorem residue_card (X : ℕ) {d r : ℕ} (hd : 0 < d) (hr : r < d) :
    |(((range X).filter (fun n => n % d = r)).card : ℝ) - X / d| ≤ 1 := by
  have hc : ((range X).filter (fun n => n % d = r)).card =
      X / d + if r < X % d then 1 else 0 := by
    have he : (range X).filter (fun n => n % d = r) =
        (range X).filter (fun n => n ≡ r [MOD d]) := by
      simp only [Nat.ModEq, Nat.mod_eq_of_lt hr]
    rw [he, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hd r, Nat.mod_eq_of_lt hr]
  have hX : (X : ℝ) / d = (↑(X / d) : ℝ) + (↑(X % d) : ℝ) / d := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    apply (div_eq_iff hd0.ne').2
    rw [add_mul, div_mul_cancel₀ _ hd0.ne', mul_comm (↑(X / d) : ℝ)]
    exact_mod_cast (Nat.div_add_mod X d).symm
  have he0 : (0 : ℝ) ≤ (↑(X % d) : ℝ) / d := by positivity
  have he1 : (↑(X % d) : ℝ) / d ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hd)]
    exact_mod_cast (Nat.mod_lt X hd).le
  rw [hc, Nat.cast_add, hX, abs_le]
  split_ifs <;> push_cast <;> constructor <;> linarith

private theorem tripleSieve_rem {X h G Y : ℕ} (hG : 3 ≤ G) (hh : 0 < h)
    (hhG : h ≤ G) {d : ℕ} (hd : d ∣ (tripleSieve X h G Y hG).prodPrimes) :
    |(tripleSieve X h G Y hG).rem d| ≤ (d : ℝ) := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero
    ((tripleSieve X h G Y hG).squarefree_of_dvd_prodPrimes hd).ne_zero
  have hsum : (tripleSieve X h G Y hG).multSum d =
      ∑ r ∈ roots h d, (((range X).filter (fun a => a % d = r)).card : ℝ) := by
    unfold BoundingSieve.multSum
    change (∑ a ∈ (range X).image (triple h), if d ∣ a then (1 : ℝ) else 0) = _
    rw [sum_image (triple_injective hh).injOn, sum_boole]
    have hmaps : Set.MapsTo (fun a => a % d)
        (↑((range X).filter (fun a => d ∣ triple h a)) : Set ℕ) (↑(roots h d) : Set ℕ) := by
      intro a ha
      rw [mem_coe, mem_filter] at ha
      rw [mem_coe, roots, mem_filter, mem_range]
      exact ⟨Nat.mod_lt a hd0, (dvd_triple_iff_mod d h a).mp ha.2⟩
    rw [card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
    apply sum_congr rfl
    intro r hr
    simp only [roots, mem_filter, mem_range] at hr
    apply congrArg (fun S : Finset ℕ => (S.card : ℝ))
    rw [filter_filter]
    apply filter_congr
    intro a _
    exact ⟨And.right, fun ha => ⟨(dvd_triple_iff_mod d h a).mpr (ha.symm ▸ hr.2), ha⟩⟩
  have hmean : tripleNu d * (X : ℝ) = ∑ _r ∈ roots h d, (X : ℝ) / d := by
    rw [tripleNu_eq_roots hG hh hhG hd, sum_const, nsmul_eq_mul]
    ring
  unfold BoundingSieve.rem
  rw [hsum]
  change |(∑ r ∈ roots h d, (((range X).filter (fun a => a % d = r)).card : ℝ)) -
    tripleNu d * (X : ℝ)| ≤ _
  rw [hmean, ← sum_sub_distrib]
  calc
    _ ≤ ∑ r ∈ roots h d, |(((range X).filter (fun a => a % d = r)).card : ℝ) - X / d| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ roots h d, (1 : ℝ) := by
      apply sum_le_sum
      intro r hr
      exact residue_card X hd0 (mem_range.mp (mem_filter.mp hr).1)
    _ = ((roots h d).card : ℝ) := by simp
    _ ≤ (d : ℝ) := by
      unfold roots
      exact_mod_cast (card_filter_le (range d) (fun a => d ∣ triple h a)).trans_eq (card_range d)

private def tripleWeight (q : ℕ) : ℝ := 3 / ((q : ℝ) - 3)

private theorem tripleWeight_nonneg {q : ℕ} (hq : 3 < q) : 0 ≤ tripleWeight q := by
  have h : (3 : ℝ) < q := by exact_mod_cast hq
  exact div_nonneg (by norm_num) (sub_nonneg.mpr h.le)

private theorem tripleWeight_product {G Y : ℕ} (hG : 4 ≤ G) (hGY : G ≤ Y) :
    (Real.log Y / (48 * Real.log G)) ^ 3 ≤
      ∏ q ∈ sievePrimes G Y, (1 + tripleWeight q) := by
  let A : ℝ := ∏ q ∈ sievePrimes G Y, (1 + (q : ℝ)⁻¹)
  have hA : 0 ≤ A := prod_nonneg (fun _ _ => by positivity)
  have hsplit : A * harmonicProduct G = harmonicProduct Y := by
    unfold A harmonicProduct sievePrimes
    have heq : (Nat.primesLE Y).filter (fun q => ¬ G < q) = Nat.primesLE G := by
      ext q
      simp only [mem_filter, Nat.mem_primesLE, not_lt]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hGY, h.2⟩, h.1⟩⟩
    rw [← heq, prod_filter_mul_prod_filter_not]
  have hlogG : 0 < Real.log (G : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < G by omega))
  have hlower : Real.log Y / (48 * Real.log G) ≤ A := by
    rw [div_le_iff₀ (by positivity)]
    have hb := mul_le_mul_of_nonneg_left (harmonicProduct_upper hG) hA
    rw [hsplit] at hb
    linarith [harmonicProduct_lower Y]
  calc
    _ ≤ A ^ 3 := pow_le_pow_left₀ (by positivity) hlower 3
    _ = ∏ q ∈ sievePrimes G Y, (1 + (q : ℝ)⁻¹) ^ 3 := by rw [← Finset.prod_pow]
    _ ≤ _ := by
      apply Finset.prod_le_prod
      · intro q _
        positivity
      · intro q hq
        have hq3 : (3 : ℝ) < q := by
          exact_mod_cast (show 3 < q from (show 3 ≤ G by omega).trans_lt (mem_sievePrimes.mp hq).2.2)
        have hq0 : (0 : ℝ) < q := by linarith
        have hq' : 0 < (q : ℝ) - 3 := sub_pos.mpr hq3
        have h : 1 + tripleWeight q - (1 + (q : ℝ)⁻¹) ^ 3 =
            (6 * (q : ℝ) ^ 2 + 8 * q + 3) / (((q : ℝ) - 3) * q ^ 3) := by
          unfold tripleWeight
          field_simp
          ring
        linarith [show 0 ≤ (6 * (q : ℝ) ^ 2 + 8 * q + 3) / (((q : ℝ) - 3) * q ^ 3) by
          positivity]

private theorem tripleSelberg_lower (X h : ℕ) {G Y : ℕ} (hG : 4 ≤ G) (hGY : G ≤ Y) :
    (Real.log Y / (48 * Real.log G)) ^ 3 / 2 ≤
      SieveWeights.sieveG (tripleSieve X h G Y (by omega)) (Y ^ 12) := by
  let s := tripleSieve X h G Y (by omega)
  let P := sievePrimes G Y
  have hY : 4 ≤ Y := hG.trans hGY
  have hZ : 1 < Y ^ 12 := lt_of_lt_of_le (by omega : 1 < Y)
    (Nat.le_self_pow (by decide : 12 ≠ 0) _)
  have hw (q : ℕ) (hq : q ∈ P) : 0 ≤ tripleWeight q :=
    tripleWeight_nonneg ((show 3 ≤ G by omega).trans_lt (mem_sievePrimes.mp hq).2.2)
  have hmean : (∑ q ∈ P, tripleWeight q / (1 + tripleWeight q) * Real.log q) ≤
      Real.log (↑(Y ^ 12 : ℕ) : ℝ) / 2 := by
    have hterm (q : ℕ) (hq : q ∈ P) :
        tripleWeight q / (1 + tripleWeight q) * Real.log q = 3 * (Real.log q / q) := by
      have hq3 : (3 : ℝ) < q := by
        exact_mod_cast (show 3 < q from (show 3 ≤ G by omega).trans_lt (mem_sievePrimes.mp hq).2.2)
      have hq0 : (0 : ℝ) < q := by linarith
      have hq' : 0 < (q : ℝ) - 3 := sub_pos.mpr hq3
      unfold tripleWeight
      field_simp
      ring
    rw [sum_congr rfl hterm, ← mul_sum]
    have hsum : (∑ q ∈ P, Real.log q / q) ≤ ∑ q ∈ Nat.primesLE Y, Real.log q / q := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro q hq _
      exact div_nonneg (Real.log_natCast_nonneg q) (Nat.cast_nonneg _)
    push_cast
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [prime_log_sum_le hY]
  have ht := truncated_subset_mass hZ sievePrimes_prime tripleWeight hw hmean
  have hsum :
      (∑ S ∈ P.powerset, if primeProduct S ≤ Y ^ 12 then ∏ q ∈ S, tripleWeight q else 0)
        = SieveWeights.sieveG s (Y ^ 12) := by
    unfold SieveWeights.sieveG
    change _ = ∑ d ∈ (primeProduct P).divisors, if d ≤ Y ^ 12 then s.selbergTerms d else 0
    rw [← sum_subsets_eq_sum_divisors (P := P) sievePrimes_prime
      (fun d => if d ≤ Y ^ 12 then s.selbergTerms d else 0)]
    apply sum_congr rfl
    intro S hS
    have hSP := mem_powerset.mp hS
    apply ite_congr rfl (fun _ => ?_) (fun _ => rfl)
    have hSq := primeProduct_squarefree (fun q hq => sievePrimes_prime q (hSP hq))
    rw [← s.selbergTerms_isMultiplicative.prod_primeFactors hSq,
      primeFactors_primeProduct (fun q hq => sievePrimes_prime q (hSP hq))]
    apply prod_congr rfl
    intro q hq
    have hqp := sievePrimes_prime q (hSP hq)
    have hq3 : (3 : ℝ) < q := by
      exact_mod_cast (show 3 < q from
        (show 3 ≤ G by omega).trans_lt (mem_sievePrimes.mp (hSP hq)).2.2)
    have hq0 : (0 : ℝ) < q := by linarith
    have hq' : 0 < (q : ℝ) - 3 := sub_pos.mpr hq3
    rw [BoundingSieve.selbergTerms_apply, hqp.primeFactors, prod_singleton]
    change tripleWeight q = tripleNu q * (1 - tripleNu q)⁻¹
    rw [tripleNu_prime hqp, tripleWeight]
    field_simp
  change _ ≤ SieveWeights.sieveG s (Y ^ 12)
  rw [← hsum]
  exact (div_le_div_of_nonneg_right (tripleWeight_product hG hGY) (by norm_num)).trans ht

private def tripleSurvivors (X h G Y : ℕ) : Finset ℕ :=
  (range X).filter (fun a => (primeProduct (sievePrimes G Y)).Coprime (triple h a))

private theorem tripleSurvivors_bound {X h G Y : ℕ} (hh : 0 < h) (hhG : h ≤ G)
    (hG : 4 ≤ G) (hGY : G ≤ Y) :
    ((tripleSurvivors X h G Y).card : ℝ) ≤
      2 * (X : ℝ) * (48 * Real.log G / Real.log Y) ^ 3 + (Y : ℝ) ^ 72 := by
  let s := tripleSieve X h G Y (by omega)
  have hz : 1 ≤ Y ^ 12 := one_le_pow₀ (show 1 ≤ Y by omega)
  have hsieve := SieveWeights.weak_selberg_bound s (Y ^ 12) hz
    (fun _ hd => tripleNu_lower hd) (fun _ hd => tripleSieve_rem (by omega) hh hhG hd)
  have heq : s.siftedSum = ((tripleSurvivors X h G Y).card : ℝ) := by
    unfold BoundingSieve.siftedSum tripleSurvivors
    change (∑ a ∈ (range X).image (triple h), if
      (primeProduct (sievePrimes G Y)).Coprime a then (1 : ℝ) else 0) = _
    rw [sum_image (triple_injective hh).injOn, sum_boole]
  have hL : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hGlog : 0 < Real.log (G : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < G by omega))
  rw [heq] at hsieve
  refine hsieve.trans (add_le_add ?_ ?_)
  · change (X : ℝ) / _ ≤ _
    calc
      _ ≤ (X : ℝ) / ((Real.log Y / (48 * Real.log G)) ^ 3 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (tripleSelberg_lower X h hG hGY)
      _ = _ := by
        rw [div_div_eq_mul_div, div_pow]
        field_simp
  · push_cast
    rw [← pow_mul]

private theorem jump_survives {n G Y : ℕ} (hGY : G ≤ Y) (hG : 4 ≤ G)
    (hl : level n < weight n) (hg : gap n ≤ G) (hp : G + Y ^ 2 ≤ p n) :
    (primeProduct (sievePrimes G Y)).Coprime (triple (gap n) (p n - gap n)) := by
  by_contra h
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd
    (show (primeProduct (sievePrimes G Y)).gcd (triple (gap n) (p n - gap n)) ≠ 1 from h)
  have hqP := hqd.trans (Nat.gcd_dvd_left _ _)
  have hqT := hqd.trans (Nat.gcd_dvd_right _ _)
  obtain ⟨_, hqY, hqG⟩ := mem_sievePrimes.mp
    ((prime_dvd_primeProduct sievePrimes_prime hq).mp hqP)
  have hY : 1 ≤ Y := by omega
  have hYsq : Y ≤ Y ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
  have hpY : Y < p n := by omega
  have hadd : p n - gap n + gap n = p n := by omega
  have hnext : p n - gap n + 2 * gap n = p (n + 1) := by
    have := p_add_gap n
    omega
  change q ∣ (p n - gap n) * (p n - gap n + gap n) *
    (p n - gap n + 2 * gap n) at hqT
  rw [hadd, hnext] at hqT
  rcases hq.dvd_mul.mp hqT with h₁ | h₂
  · rcases hq.dvd_mul.mp h₁ with ha | hb
    · exact not_dvd_jump hl (hg.trans_lt hqG)
        (le_trans (Nat.pow_le_pow_left hqY 2) (by omega)) ha
    · have hqp := (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_nth_prime n)).mp hb
      exact (ne_of_lt (hqY.trans_lt hpY)) hqp
  · have hqp := (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_nth_prime (n + 1))).mp h₂
    exact (ne_of_lt ((hqY.trans_lt hpY).trans (p_strictMono (Nat.lt_succ_self n)))) hqp

private theorem counting_bound (N G Y : ℕ) (hG : 4 ≤ G) (hGY : G ≤ Y) :
    (cnt N : ℝ) ≤
      (p N : ℝ) / G + (G : ℝ) + (Y : ℝ) ^ 2 +
      (G : ℝ) * (2 * (p N : ℝ) * (48 * Real.log G / Real.log Y) ^ 3 + (Y : ℝ) ^ 72) := by
  let large := (range N).filter (fun n => G < gap n)
  let early := (range N).filter (fun n => p n < G + Y ^ 2)
  let good := (range N).filter
    (fun n => level n < weight n ∧ gap n ≤ G ∧ G + Y ^ 2 ≤ p n)
  have hcover : (range N).filter (fun n => level n < weight n) ⊆ large ∪ early ∪ good := by
    intro n hn
    obtain ⟨hnN, hnl⟩ := mem_filter.mp hn
    by_cases hng : gap n ≤ G
    · by_cases hnp : G + Y ^ 2 ≤ p n
      · exact mem_union_right _ (mem_filter.mpr ⟨hnN, hnl, hng, hnp⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hnN, lt_of_not_ge hnp⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hnN, lt_of_not_ge hng⟩))
  have hcount : cnt N ≤ large.card + early.card + good.card :=
    (card_le_card hcover).trans ((card_union_le _ _).trans (Nat.add_le_add_right
      (card_union_le large early) good.card))
  have hlarge : (large.card : ℝ) ≤ (p N : ℝ) / G := by
    rw [le_div_iff₀ (by exact_mod_cast (show 0 < G by omega))]
    exact_mod_cast (show large.card * G ≤ p N from calc
      _ = ∑ _n ∈ large, G := by simp [Nat.mul_comm]
      _ ≤ ∑ n ∈ large, gap n := sum_le_sum (fun _ hn => (mem_filter.mp hn).2.le)
      _ ≤ ∑ n ∈ range N, gap n :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ _ := by
        have := sum_gap N
        omega)
  have hearly : (early.card : ℝ) ≤ (G : ℝ) + (Y : ℝ) ^ 2 := by
    exact_mod_cast (show early.card ≤ G + Y ^ 2 from calc
      _ ≤ (range (G + Y ^ 2)).card := card_le_card_of_injOn p
        (fun n hn => mem_range.mpr (mem_filter.mp hn).2) p_strictMono.injective.injOn
      _ = _ := card_range _)
  have hgood : (good.card : ℝ) ≤ (G : ℝ) *
      (2 * (p N : ℝ) * (48 * Real.log G / Real.log Y) ^ 3 + (Y : ℝ) ^ 72) := by
    have hmaps : Set.MapsTo gap (↑good : Set ℕ) (↑(Icc 1 G) : Set ℕ) := by
      intro n hn
      rw [mem_coe, mem_Icc]
      exact ⟨gap_pos n, (mem_filter.mp (mem_coe.mp hn)).2.2.1⟩
    rw [card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
    calc
      _ ≤ ∑ h ∈ Icc 1 G,
            (2 * (p N : ℝ) * (48 * Real.log G / Real.log Y) ^ 3 + (Y : ℝ) ^ 72) := by
        apply sum_le_sum
        intro h hh
        obtain ⟨hh0, hhG⟩ := mem_Icc.mp hh
        refine le_trans ?_ (tripleSurvivors_bound hh0 hhG hG hGY)
        apply Nat.cast_le.mpr
        apply card_le_card_of_injOn (fun n => p n - h)
        · intro n hn
          obtain ⟨hng, hnh⟩ := mem_filter.mp hn
          obtain ⟨hnN, hnl, hngG, hp⟩ := mem_filter.mp hng
          change gap n = h at hnh
          have hpn := p_strictMono (mem_range.mp hnN)
          have hsurv := jump_survives hGY hG hnl hngG hp
          rw [hnh] at hsurv
          exact mem_filter.mpr ⟨mem_range.mpr ((Nat.sub_le _ _).trans_lt hpn), hsurv⟩
        · intro n hn m hm he
          have hnp := (mem_filter.mp (mem_filter.mp (mem_coe.mp hn)).1).2.2.2
          have hmp := (mem_filter.mp (mem_filter.mp (mem_coe.mp hm)).1).2.2.2
          change p n - h = p m - h at he
          exact p_strictMono.injective (by omega)
      _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul, mul_add]
  have hcountR : (cnt N : ℝ) ≤ (large.card : ℝ) + (early.card : ℝ) + (good.card : ℝ) := by
    exact_mod_cast hcount
  linarith

open Real Asymptotics

private def gapCutoff (x : ℝ) : ℕ := ⌊Real.log x * Real.log (Real.log x)⌋₊

private def sieveCutoff (x : ℝ) : ℕ := ⌊x ^ (1 / 100 : ℝ)⌋₊

private theorem log_pow_isLittleO_rpow (k : ℕ) {a : ℝ} (ha : 0 < a) :
    (fun x : ℝ => Real.log x ^ k) =o[atTop] (fun x : ℝ => x ^ a) := by
  simpa only [Real.rpow_natCast] using isLittleO_log_rpow_rpow_atTop (k : ℝ) ha

private theorem cutoff_bounds : ∀ᶠ x : ℝ in atTop,
    4 ≤ gapCutoff x ∧ gapCutoff x ≤ sieveCutoff x ∧
    Real.log x * Real.log (Real.log x) / 2 ≤ (gapCutoff x : ℝ) ∧
    (gapCutoff x : ℝ) ≤ Real.log x * Real.log (Real.log x) ∧
    Real.log (gapCutoff x : ℝ) ≤ 2 * Real.log (Real.log x) ∧
    Real.log x / 200 ≤ Real.log (sieveCutoff x : ℝ) ∧
    (sieveCutoff x : ℝ) ^ 72 ≤ x ^ (18 / 25 : ℝ) := by
  have hroot := (tendsto_rpow_atTop (show 0 < (1 / 100 : ℝ) by norm_num)).eventually_ge_atTop 4
  have hsmall := (log_pow_isLittleO_rpow 2 (show (0 : ℝ) < 1 / 100 by norm_num)).def
    (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 8,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1, hroot, hsmall]
    with x hx hL hLL hR hsmall
  let L : ℝ := Real.log x
  let l : ℝ := Real.log L
  let R : ℝ := x ^ (1 / 100 : ℝ)
  let G := gapCutoff x
  let Y := sieveCutoff x
  have hL₀ : 0 < L := by linarith
  change 1 ≤ l at hLL
  change 4 ≤ R at hR
  change ‖L ^ 2‖ ≤ (1 / 2 : ℝ) * ‖R‖ at hsmall
  rw [Real.norm_of_nonneg (sq_nonneg L), Real.norm_of_nonneg (by linarith : 0 ≤ R)] at hsmall
  have hprod : 8 ≤ L * l := by nlinarith [mul_nonneg hL₀.le (sub_nonneg.mpr hLL)]
  have hGhi : (G : ℝ) ≤ L * l := Nat.floor_le (by linarith)
  have hGlo : L * l / 2 ≤ (G : ℝ) := by
    have := Nat.lt_floor_add_one (L * l)
    change L * l < (G : ℝ) + 1 at this
    linarith
  have hG4 : 4 ≤ G := by exact_mod_cast (show (4 : ℝ) ≤ G by linarith)
  have hYhi : (Y : ℝ) ≤ R := Nat.floor_le (by linarith)
  have hYlo : R / 2 ≤ (Y : ℝ) := by
    have := Nat.lt_floor_add_one R
    change R < (Y : ℝ) + 1 at this
    linarith
  have hGsq : (G : ℝ) ≤ L ^ 2 :=
    hGhi.trans (by nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hL₀) hL₀.le])
  have hGY : G ≤ Y := by exact_mod_cast (show (G : ℝ) ≤ Y by linarith)
  have hlogG : Real.log (G : ℝ) ≤ 2 * l := by
    have hGpos : (0 : ℝ) < G := by exact_mod_cast (show 0 < G by omega)
    exact (Real.log_le_log hGpos hGsq).trans_eq (Real.log_pow L 2)
  have hlogY : L / 200 ≤ Real.log (Y : ℝ) := by
    have hY2 : (2 : ℝ) ≤ Y := by linarith
    have hRY : R ≤ (Y : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ Y by positivity) (sub_nonneg.mpr hY2)]
    have hb := Real.log_le_log (show 0 < R by linarith) hRY
    change Real.log (x ^ (1 / 100 : ℝ)) ≤ Real.log ((Y : ℝ) ^ 2) at hb
    rw [Real.log_rpow (by linarith : 0 < x), Real.log_pow] at hb
    linarith
  have hYpow : (Y : ℝ) ^ 72 ≤ x ^ (18 / 25 : ℝ) := by
    calc
      _ ≤ R ^ 72 := pow_le_pow_left₀ (by positivity) hYhi 72
      _ = _ := by
        unfold R
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ x)]
        norm_num
  exact ⟨hG4, hGY, hGlo, hGhi, hlogG, hlogY, hYpow⟩

private theorem p_tendsto : Tendsto (fun N : ℕ => (p N : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
  intro N
  exact_mod_cast (Nat.le_add_right N 2).trans (Nat.add_two_le_nth_prime N)

private theorem p_le_index_mul_log :
    ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ 8 * N * Real.log (p N : ℝ) := by
  have hshift : Tendsto (fun x : ℝ => x + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have hl := Real.isLittleO_log_id_atTop.def (show (0 : ℝ) < 1 / 8 by norm_num)
  have hsmall : ∀ᶠ x : ℝ in atTop, Real.log (x + 1) ≤ x / 4 := by
    filter_upwards [hshift.eventually hl, eventually_ge_atTop (1 : ℝ)] with x he hx
    change ‖Real.log (x + 1)‖ ≤ (1 / 8 : ℝ) * ‖x + 1‖ at he
    rw [Real.norm_of_nonneg (by linarith : 0 ≤ x + 1)] at he
    rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith))] at he
    linarith
  filter_upwards [p_tendsto.eventually hsmall, eventually_ge_atTop (1 : ℕ)]
    with N hb hN
  let x : ℝ := p N
  have hx : 1 < x := by
    change (1 : ℝ) < (p N : ℝ)
    exact_mod_cast (show 1 < p N from (Nat.prime_nth_prime N).one_lt)
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 < Real.log x := Real.log_pos hx
  have hpi : Nat.primeCounting (p N) = N + 1 := by
    rw [Nat.primeCounting_eq_primeCounting'_succ]
    change Nat.count Nat.Prime (p N + 1) = _
    rw [Nat.count_succ, if_pos (show (p N).Prime from Nat.prime_nth_prime N)]
    exact congrArg (· + 1) (Nat.primeCounting'_nth_eq N)
  have hCheb := Chebyshev.pi_ge (p N)
  rw [hpi, Nat.cast_add, Nat.cast_one, div_le_iff₀ hL] at hCheb
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hhalf := mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ x by linarith)
  change Real.log (x + 1) ≤ x / 4 at hb
  change x * Real.log 2 - Real.log (x + 1) ≤ ((N : ℝ) + 1) * Real.log x at hCheb
  change x ≤ 8 * (N : ℝ) * Real.log x
  nlinarith [mul_le_mul_of_nonneg_right (show (N : ℝ) + 1 ≤ 2 * N by linarith) hL.le]

private def densityBound (x : ℝ) : ℝ :=
  2 / Real.log (Real.log x) +
  3 * (Real.log x ^ 3 / x ^ (7 / 25 : ℝ)) +
  2 * (19200 : ℝ) ^ 3 * (Real.log (Real.log x) ^ 4 / Real.log x)

private theorem densityBound_tendsto : Tendsto densityBound atTop (𝓝 0) := by
  have h₁ : Tendsto (fun x : ℝ => 2 / Real.log (Real.log x)) atTop (𝓝 0) := by
    simp_rw [div_eq_mul_inv]
    simpa using (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).inv_tendsto_atTop.const_mul (2 : ℝ)
  have h₂ : Tendsto (fun x : ℝ => 3 * (Real.log x ^ 3 / x ^ (7 / 25 : ℝ))) atTop (𝓝 0) := by
    have ho := log_pow_isLittleO_rpow 3 (show (0 : ℝ) < 7 / 25 by norm_num)
    simpa using ho.tendsto_div_nhds_zero.const_mul (3 : ℝ)
  have h₃ : Tendsto (fun x : ℝ =>
      2 * (19200 : ℝ) ^ 3 * (Real.log (Real.log x) ^ 4 / Real.log x)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (((Real.isLittleO_pow_log_id_atTop (n := 4)).tendsto_div_nhds_zero.comp
        Real.tendsto_log_atTop).const_mul (2 * (19200 : ℝ) ^ 3))
  unfold densityBound
  simpa only [add_zero] using (h₁.add h₂).add h₃

private theorem scaled_count_bound : ∀ᶠ N : ℕ in atTop,
    (cnt N : ℝ) * (Real.log (p N : ℝ) / p N) ≤ densityBound (p N : ℝ) := by
  filter_upwards [p_tendsto.eventually cutoff_bounds, p_tendsto.eventually (eventually_ge_atTop (1 : ℝ)),
    (Real.tendsto_log_atTop.comp p_tendsto).eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp p_tendsto)).eventually_ge_atTop 1]
    with N hcuts hx hL hl
  let x : ℝ := p N
  let L : ℝ := Real.log x
  let l : ℝ := Real.log L
  let G := gapCutoff x
  let Y := sieveCutoff x
  change 1 ≤ x at hx
  change 1 ≤ L at hL
  change 1 ≤ l at hl
  have hx₀ : 0 < x := by linarith
  have hL₀ : 0 < L := by linarith
  have hl₀ : 0 < l := by linarith
  obtain ⟨hG4, hGY, hGlo, hGhi, hGlog, hYlog, hYpow⟩ := hcuts
  change 4 ≤ G at hG4
  change G ≤ Y at hGY
  change L * l / 2 ≤ (G : ℝ) at hGlo
  change (G : ℝ) ≤ L * l at hGhi
  change Real.log (G : ℝ) ≤ 2 * l at hGlog
  change L / 200 ≤ Real.log (Y : ℝ) at hYlog
  change (Y : ℝ) ^ 72 ≤ x ^ (18 / 25 : ℝ) at hYpow
  have hGpos : (0 : ℝ) < G := by exact_mod_cast (show 0 < G by omega)
  have hYpos : (1 : ℝ) ≤ Y := by exact_mod_cast (show 1 ≤ Y by omega)
  have hYlogpos : 0 < Real.log (Y : ℝ) := by linarith
  have hratio : 48 * Real.log (G : ℝ) / Real.log (Y : ℝ) ≤ 19200 * l / L := by
    have hlogGnon : 0 ≤ Real.log (G : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ G by omega))
    calc
      _ ≤ (48 * (2 * l)) / Real.log (Y : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hYlogpos.le
      _ ≤ (48 * (2 * l)) / (L / 200) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hYlog
      _ = _ := by ring
  have hlarge : (x / G) * (L / x) ≤ 2 / l := by
    calc
      _ = L / G := by field_simp
      _ ≤ L / (L * l / 2) :=
        div_le_div_of_nonneg_left hL₀.le (by positivity) hGlo
      _ = _ := by field_simp
  have hmain : ((G : ℝ) * (2 * x * (48 * Real.log G / Real.log Y) ^ 3)) * (L / x) ≤
      2 * (19200 : ℝ) ^ 3 * (l ^ 4 / L) := by
    have hpow := pow_le_pow_left₀
      (show 0 ≤ 48 * Real.log (G : ℝ) / Real.log (Y : ℝ) by
        exact div_nonneg (mul_nonneg (by norm_num) (Real.log_natCast_nonneg G)) hYlogpos.le)
      hratio 3
    calc
      _ = (G : ℝ) * 2 * L * (48 * Real.log G / Real.log Y) ^ 3 := by
        field_simp
      _ ≤ (L * l) * 2 * L * (19200 * l / L) ^ 3 := by gcongr
      _ = _ := by
        field_simp
  have herror : ((G : ℝ) + (Y : ℝ) ^ 2 + (G : ℝ) * (Y : ℝ) ^ 72) * (L / x) ≤
      3 * (L ^ 3 / x ^ (7 / 25 : ℝ)) := by
    have hGsq : (G : ℝ) ≤ L ^ 2 :=
      hGhi.trans (by nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hL₀) hL₀.le])
    have hYsq : (Y : ℝ) ^ 2 ≤ x ^ (18 / 25 : ℝ) :=
      (pow_le_pow_right₀ hYpos (by decide : 2 ≤ 72)).trans hYpow
    have hpow₁ : (1 : ℝ) ≤ x ^ (18 / 25 : ℝ) :=
      Real.one_le_rpow hx (by norm_num)
    have hLsq : (1 : ℝ) ≤ L ^ 2 := by nlinarith
    have hmul :
        x ^ (18 / 25 : ℝ) * x ^ (7 / 25 : ℝ) = x := by
      rw [← Real.rpow_add hx₀, show ((18 / 25 : ℝ) + 7 / 25) = 1 by norm_num, Real.rpow_one]
    have hdiv : x ^ (18 / 25 : ℝ) * (L / x) = L / x ^ (7 / 25 : ℝ) := by
      have hb : 0 < x ^ (7 / 25 : ℝ) := Real.rpow_pos_of_pos hx₀ _
      apply (eq_div_iff hb.ne').2
      rw [mul_comm (x ^ (18 / 25 : ℝ)) (L / x), mul_assoc, hmul, div_mul_cancel₀ _ hx₀.ne']
    have hbound :
        (G : ℝ) + (Y : ℝ) ^ 2 + (G : ℝ) * (Y : ℝ) ^ 72 ≤
          3 * L ^ 2 * x ^ (18 / 25 : ℝ) := by
      have h₁ : (G : ℝ) ≤ L ^ 2 * x ^ (18 / 25 : ℝ) :=
        hGsq.trans (le_mul_of_one_le_right (sq_nonneg L) hpow₁)
      have h₂ : (Y : ℝ) ^ 2 ≤ L ^ 2 * x ^ (18 / 25 : ℝ) :=
        hYsq.trans (le_mul_of_one_le_left (by positivity) hLsq)
      have h₃ : (G : ℝ) * (Y : ℝ) ^ 72 ≤ L ^ 2 * x ^ (18 / 25 : ℝ) := by gcongr
      linarith
    calc
      _ ≤ (3 * L ^ 2 * x ^ (18 / 25 : ℝ)) * (L / x) :=
        mul_le_mul_of_nonneg_right hbound (by positivity)
      _ = _ := by
        rw [mul_assoc, hdiv]
        ring
  have hcount := mul_le_mul_of_nonneg_right (counting_bound N G Y hG4 hGY)
    (show 0 ≤ L / x by positivity)
  change (cnt N : ℝ) * (L / x) ≤ densityBound x
  change (cnt N : ℝ) * (L / x) ≤ _ at hcount
  change _ ≤ 2 / l + 3 * (L ^ 3 / x ^ (7 / 25 : ℝ)) + 2 * (19200 : ℝ) ^ 3 * (l ^ 4 / L)
  linarith only [hcount, hlarge, hmain, herror]

end OMA.LevelPrimeDensity

open OMA.S_oeis_a162174 OMA.LevelPrimeDensity in
theorem OMA.solution : type_of% @OMA.S_oeis_a162174.main := by
  have ht := (densityBound_tendsto.comp p_tendsto).const_mul (8 : ℝ)
  simp only [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall (fun _ => by positivity)
  · filter_upwards [scaled_count_bound, p_le_index_mul_log, eventually_ge_atTop (1 : ℕ)]
      with N hc hp hN
    change (cnt N : ℝ) / N ≤ 8 * densityBound (p N : ℝ)
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hx : (0 : ℝ) < p N := by exact_mod_cast (Nat.prime_nth_prime N).pos
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by norm_num))
    rw [div_le_iff₀ hNpos]
    calc
      (cnt N : ℝ) = ((cnt N : ℝ) / p N) * p N := by field_simp
      _ ≤ ((cnt N : ℝ) / p N) * (8 * N * Real.log (p N : ℝ)) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by ring
