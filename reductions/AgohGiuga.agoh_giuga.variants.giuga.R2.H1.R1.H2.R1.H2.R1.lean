import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H1_R1_H2_R1

/-! A reciprocal-sum wheel bound for the 3-divisible and 5-free regime. -/

open Finset

namespace GiugaMixedFive

section FiniteCertificates

variable
  (prefix_certificate : (∑ p ∈ (Finset.range 30030).filter (fun p =>
      p.Prime ∧ (p = 3 ∨ p % 30 = 11 ∨ p % 30 = 17 ∨ p % 30 = 23 ∨ p % 30 = 29)),
      (1000000000 / p + 1)) ≤ (1085000000 : ℕ))
  (residue_count : ((Finset.range 30030).filter (fun r => Nat.Coprime r 30030 ∧ r % 3 = 2)).card ≤ 2880)
  (harmonic_certificate : (∑ i ∈ Finset.range 2800, (1000000000 / (i+1)+1)) ≤ (8515000000 : ℕ))

private theorem reciprocal_of_weight {p : ℕ} (hp : 0 < p) :
    1 / (p : ℝ) ≤ ((1000000000 / p + 1 : ℕ) : ℝ) / 1000000000 := by
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hd := Nat.div_add_mod 1000000000 p
  have hr := Nat.mod_lt 1000000000 hp
  have he : 1000000000 ≤ p * (1000000000 / p + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have heR : (1000000000 : ℝ) ≤ (p:ℝ) * ↑(1000000000 / p + 1) := by exact_mod_cast he
  apply (div_le_div_iff₀ hpR (by norm_num)).mpr
  simpa [mul_comm] using heR

private theorem sum_le_weight (s : Finset ℕ) (hpos : ∀ p ∈ s, 0 < p) :
    (∑ p ∈ s, 1 / (p : ℝ)) ≤
      (↑(∑ p ∈ s, (1000000000 / p + 1 : ℕ)) : ℝ) / 1000000000 := by
  rw [Nat.cast_sum,sum_div]
  exact sum_le_sum (fun p hp => reciprocal_of_weight (hpos p hp))

private theorem weighted_le_of_cert (s : Finset ℕ) (L : ℕ) (hpos : ∀ p ∈ s, 0 < p)
    (hc : (∑ p ∈ s, (1000000000/p+1:ℕ)) ≤ L) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ (L:ℝ)/1000000000 :=
  (sum_le_weight s hpos).trans <| div_le_div_of_nonneg_right
    (Nat.cast_le.mpr hc) (by norm_num)

set_option maxRecDepth 30000 in
include prefix_certificate in
private theorem prime_prefix_bound :
    (∑ p ∈ (range 30030).filter (fun p =>
      p.Prime ∧ (p = 3 ∨ p % 30 = 11 ∨ p % 30 = 17 ∨ p % 30 = 23 ∨ p % 30 = 29)),
      1 / (p : ℝ)) ≤ 1085 / 1000 := by
  let P := (range 30030).filter (fun p =>
    p.Prime ∧ (p = 3 ∨ p % 30 = 11 ∨ p % 30 = 17 ∨ p % 30 = 23 ∨ p % 30 = 29))
  have hp (p) (hm : p ∈ P) : 0 < p := ((mem_filter.mp hm).2.1).pos
  change (∑ p ∈ P, 1/(p:ℝ)) ≤ _
  calc
    _ ≤ (↑(1085000000:ℕ):ℝ)/1000000000 := weighted_le_of_cert P 1085000000 hp prefix_certificate
    _ = _ := by norm_num

private theorem harmonic_weight_bound (N L : ℕ)
    (hc : (∑ i ∈ range N, (1000000000/(i+1)+1:ℕ)) ≤ L) :
    (harmonic N : ℝ) ≤ (L:ℝ)/1000000000 := by
  have h : (harmonic N : ℝ) ≤ (↑(∑ i ∈ range N, (1000000000/(i+1)+1 : ℕ)):ℝ)/1000000000 := by
    simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Nat.cast_add,Nat.cast_one]
    rw [Nat.cast_sum,sum_div]
    apply sum_le_sum
    intro i hi
    simpa only [one_div,Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one,Rat.cast_natCast,Rat.cast_add,Rat.cast_one] using
      reciprocal_of_weight (Nat.succ_pos i)
  exact h.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (by norm_num))

set_option maxRecDepth 30000 in
include harmonic_certificate in
private theorem harmonic_2800_bound : (harmonic 2800 : ℝ) ≤ 8515 / 1000 := by
  calc
    _ ≤ (↑(8515000000:ℕ):ℝ)/1000000000 := harmonic_weight_bound 2800 8515000000 harmonic_certificate
    _ = _ := by norm_num

private theorem residue_of_large_prime {p : ℕ} (hp : p.Prime) (hm : 30030 ≤ p)
    (hr : p % 3 = 2) :
    p % 30030 ∈ (range 30030).filter (fun r => Nat.Coprime r 30030 ∧ r % 3 = 2) := by
  have hpgt : 30030 < p := by
    apply lt_of_le_of_ne hm
    intro he
    have hnp : ¬ Nat.Prime 30030 := by
      rw [show 30030 = 2*15015 by decide, Nat.prime_mul_iff]
      norm_num
    exact hnp (he.symm ▸ hp)
  have hc : Nat.Coprime p 30030 := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) hpgt)
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)), ?_, ?_⟩
  · rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hc
  · rwa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 30030)]

include residue_count in
private theorem wheel_block_sum (s : Finset ℕ) (j : ℕ) (hj : 0 < j)
    (hp : ∀ p ∈ s, p.Prime ∧ p % 3 = 2 ∧ p/30030=j) :
    (∑ p ∈ s, 1 / (p : ℝ)) ≤ (2880 / 30030 : ℝ) * (1 / j) := by
  have hle (p) (hm : p ∈ s) : 30030*j ≤ p := by
    rw [← (hp p hm).2.2]
    exact Nat.mul_div_le _ _
  have hcard : s.card ≤ 2880 := by
    refine le_trans ?_ residue_count
    apply card_le_card_of_injOn (fun p : ℕ => p%30030)
    · intro p hm
      have hc := hp p hm
      exact residue_of_large_prime hc.1 (by have h := hle p hm; omega) hc.2.1
    · intro p hp' q hq' he
      change p%30030=q%30030 at he
      have hpq := (hp p hp').2.2
      have hqq := (hp q hq').2.2
      have hpd := Nat.div_add_mod p 30030
      have hqd := Nat.div_add_mod q 30030
      omega
  have hjs : (0:ℝ) < j := by exact_mod_cast hj
  calc
    _ ≤ ∑ _p ∈ s, 1 / (30030 * (j : ℝ)) := by
      refine sum_le_sum (fun p hm => ?_)
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast hle p hm
    _ = (s.card:ℝ) * (1/(30030 * (j:ℝ))) := by simp
    _ ≤ _ := by
      have hc : (s.card:ℝ) ≤ 2880 := by exact_mod_cast hcard
      rw [show (2880 / 30030 : ℝ) * (1/j) = 2880*(1/(30030*(j:ℝ))) by ring]
      exact mul_le_mul_of_nonneg_right hc (by positivity)

include prefix_certificate residue_count in
/-- Bound the reciprocal sum by the prime prefix, wheel blocks, and tail. -/
theorem wheel_sum_bound (s : Finset ℕ) (J : ℕ)
    (hp : ∀ p ∈ s, p.Prime ∧
      (p = 3 ∨ p % 30 = 11 ∨ p % 30 = 17 ∨ p % 30 = 23 ∨ p % 30 = 29)) :
    (∑ p ∈ s, 1 / (p : ℝ)) ≤
      1085/1000 + (2880 / 30030 : ℝ) * (harmonic J : ℝ) +
      (s.card : ℝ) / (30030 * (J+1)) := by
  let block (p : ℕ) := min (p/30030) (J+1)
  have hblock (p) : block p ∈ range (J+2) := by
    simp only [mem_range,block]
    exact (lt_of_le_of_lt (min_le_right (p/30030) (J+1)) (Nat.lt_succ_self _))
  have hsum := sum_fiberwise_of_maps_to (s:=s) (g:=block) (fun p _ => hblock p)
    (fun p => 1/(p:ℝ))
  rw [sum_range_succ, sum_range_succ'] at hsum
  have hhead : (∑ p ∈ s with block p = 0, (1/(p:ℝ))) ≤ 1085/1000 := by
    refine le_trans ?_ (prime_prefix_bound prefix_certificate)
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hm
      obtain ⟨hps,hpb⟩ := mem_filter.mp hm
      have hpl : p < 30030 := by
        dsimp [block] at hpb
        omega
      exact mem_filter.mpr ⟨mem_range.mpr hpl,hp p hps⟩
    · intro p _ _
      positivity
  have hmid : (∑ i ∈ range J, ∑ p ∈ s with block p = i+1, (1/(p:ℝ))) ≤
      (2880 / 30030 : ℝ) * (harmonic J : ℝ) := by
    have he : (harmonic J : ℝ) = ∑ i ∈ range J, 1/(i+1:ℝ) := by simp [harmonic,one_div]
    rw [he,mul_sum]
    refine sum_le_sum (fun i hi => ?_)
    have hi' := mem_range.mp hi
    have hb := wheel_block_sum residue_count (s.filter (fun p => block p=i+1)) (i+1) (by omega)
      (fun p hm => by
        obtain ⟨hps,hpb⟩ := mem_filter.mp hm
        have hdiv : p/30030 = i+1 := by
          dsimp [block] at hpb
          omega
        have hlarge : 30030 ≤ p := by omega
        obtain ⟨hprime,hres⟩ := hp p hps
        refine ⟨hprime, ?_,hdiv⟩
        rcases hres with h | h | h | h | h <;> omega)
    simpa [Nat.cast_add] using hb
  have htail : (∑ p ∈ s with block p=J+1, (1/(p:ℝ))) ≤ (s.card:ℝ)/(30030*(J+1)) := by
    let t := s.filter (fun p => block p=J+1)
    have hle (p) (hm : p ∈ t) : 30030*(J+1) ≤ p := by
      have hb := (mem_filter.mp hm).2
      dsimp [block] at hb
      omega
    calc
      (∑ p ∈ t, 1/(p:ℝ)) ≤ ∑ _p ∈ t, 1/(30030*(J+1:ℝ)) := by
        refine sum_le_sum (fun p hm => ?_)
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast hle p hm
      _ = (t.card:ℝ)/(30030*(J+1)) := by simp [div_eq_mul_inv]
      _ ≤ _ := by
        have hc : (t.card:ℝ) ≤ s.card := by exact_mod_cast card_filter_le s _
        exact div_le_div_of_nonneg_right hc (by positivity)
  linarith only [hsum,hhead,hmid,htail]

private theorem reciprocal_sum_gt {n k : ℕ} (hn : n ≠ 0)
    (hs : ∑ p ∈ n.primeFactors, (1/(p:ℚ)) - 1/(n:ℚ) = (k:ℚ)) :
    (k:ℝ) < ∑ p ∈ n.primeFactors, (1/(p:ℝ)) := by
  have hq : (k:ℚ) < ∑ p ∈ n.primeFactors, (1/(p:ℚ)) := by
    have hp : 0 < (1/(n:ℚ)) := by positivity
    linarith only [hs,hp]
  have hR := Rat.cast_lt (K:=ℝ).mpr hq
  simpa only [Rat.cast_sum,Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using hR

include prefix_certificate residue_count harmonic_certificate in
theorem card_bound_two {n k : ℕ} (hn : n ≠ 0) (hk : 2 ≤ k)
    (hres : ∀ p ∈ n.primeFactors,
      p=3 ∨ p%30=11 ∨ p%30=17 ∨ p%30=23 ∨ p%30=29)
    (hs : ∑ p ∈ n.primeFactors, (1/(p:ℚ)) - 1/(n:ℚ) = (k:ℚ)) :
    8000000 ≤ n.primeFactors.card := by
  by_contra! hc
  have h := wheel_sum_bound prefix_certificate residue_count n.primeFactors 2800
    (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp,hres p hp⟩)
  simp only [Nat.cast_ofNat] at h
  have hcast : (n.primeFactors.card:ℝ) ≤ 8000000 := by exact_mod_cast hc.le
  have hkcast : (2:ℝ) ≤ k := by exact_mod_cast hk
  linarith only [h,hcast,hkcast,harmonic_2800_bound harmonic_certificate,reciprocal_sum_gt hn hs]

private theorem log_large_cut_bound : Real.log (1000000000000:ℝ) < 28 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  calc
    _ < (27/10:ℝ)^28 := by norm_num
    _ < (Real.exp 1)^28 := pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9])
      (by norm_num) (by decide)
    _ = Real.exp 28 := by simpa only [Nat.cast_ofNat,mul_one] using (Real.exp_nat_mul 1 28).symm

include prefix_certificate residue_count in
theorem card_bound_four {n k : ℕ} (hn : n ≠ 0) (hk : 4 ≤ k)
    (hres : ∀ p ∈ n.primeFactors,
      p=3 ∨ p%30=11 ∨ p%30=17 ∨ p%30=23 ∨ p%30=29)
    (hs : ∑ p ∈ n.primeFactors, (1/(p:ℚ)) - 1/(n:ℚ) = (k:ℚ)) :
    4000000000000000 ≤ n.primeFactors.card := by
  by_contra! hc
  have h := wheel_sum_bound prefix_certificate residue_count n.primeFactors 1000000000000
    (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp,hres p hp⟩)
  have hcut := harmonic_le_one_add_log 1000000000000
  simp only [Nat.cast_ofNat] at h hcut
  have hcast : (n.primeFactors.card:ℝ) ≤ 4000000000000000 := by exact_mod_cast hc.le
  have hkcast : (4:ℝ) ≤ k := by exact_mod_cast hk
  linarith only [h,hcast,hkcast,hcut,log_large_cut_bound,reciprocal_sum_gt hn hs]


end FiniteCertificates

end GiugaMixedFive

open Finset

namespace GiugaMixedFive

/-- Clear the rational denominators using exact division by prime factors. -/
theorem quotient_sum_eq {n k : ℕ} (hn : n ≠ 0)
    (hs : ∑ p ∈ n.primeFactors, (1/(p:ℚ)) - 1/(n:ℚ) = (k:ℚ)) :
    (∑ p ∈ n.primeFactors, n/p) = k*n+1 := by
  have hq (p) (hp : p ∈ n.primeFactors) : ((n/p:ℕ):ℚ) = (1/(p:ℚ)) * n := by
    have hd := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)
    have hdQ : ((n/p:ℕ):ℚ)*(p:ℚ) = (n:ℚ) := by exact_mod_cast hd
    have hpQ : (p:ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    apply (mul_right_cancel₀ hpQ)
    rw [hdQ, one_div, mul_right_comm, inv_mul_cancel₀ hpQ, one_mul]
  have hsum : (∑ p ∈ n.primeFactors, ((n/p:ℕ):ℚ)) =
      (∑ p ∈ n.primeFactors, 1/(p:ℚ)) * n := by
    rw [sum_mul]
    exact sum_congr rfl hq
  have he : (∑ p ∈ n.primeFactors, 1/(p:ℚ))*n = (k:ℚ)*n+1 := by
    have hh : (∑ p ∈ n.primeFactors, 1/(p:ℚ)) = (k:ℚ)+1/(n:ℚ) := by linarith
    rw [hh,add_mul,div_mul_cancel₀]
    exact_mod_cast hn
  have hz := hsum.trans he
  exact_mod_cast hz

private theorem cast_of_mod_five (n : ℕ) : ((n%5:ℕ):ZMod 5) = n := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
  simp [Nat.ModEq]

/-- The reciprocal index modulo 5 is fixed by the four prime-residue counts. -/
theorem index_mod_five {n k : ℕ} (hn : n ≠ 0) (hn5 : n%5=1)
    (hs : ∑ p ∈ n.primeFactors, (1/(p:ℚ)) - 1/(n:ℚ) = (k:ℚ)) :
    let c (r : ℕ) := (n.primeFactors.filter (fun p => p%5=r)).card
    (c 1+3*c 2+2*c 3+4*c 4)%5 = (k+1)%5 := by
  let c (r : ℕ) := (n.primeFactors.filter (fun p => p%5=r)).card
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hnZ : (n:ZMod 5)=1 := by simpa [hn5] using (cast_of_mod_five n).symm
  have hZ := congrArg (fun x : ℕ => (x:ZMod 5)) (quotient_sum_eq hn hs)
  simp only [Nat.cast_sum,Nat.cast_add,Nat.cast_mul,Nat.cast_one,hnZ,mul_one] at hZ
  have hdiv (p : ℕ) (hp : p ∈ n.primeFactors) : ((n/p:ℕ):ZMod 5) = ((p:ZMod 5))⁻¹ := by
    have hnd := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)
    have hmul : ((n/p:ℕ):ZMod 5)*(p:ZMod 5)=1 := by
      have hz : ((n/p:ℕ):ZMod 5)*(p:ZMod 5)=(n:ZMod 5) := by
        simpa only [Nat.cast_mul] using congrArg (fun x : ℕ => (x:ZMod 5)) hnd
      exact hz.trans hnZ
    have hpn : (p:ZMod 5) ≠ 0 := by intro he; rw [he,mul_zero] at hmul; exact zero_ne_one hmul
    apply mul_right_cancel₀ hpn
    rw [hmul, inv_mul_cancel₀ hpn]
  have hmap : ∀ p ∈ n.primeFactors, p%5 ∈ range 5 := fun p _ =>
    mem_range.mpr (Nat.mod_lt _ (by decide))
  have hFiber := sum_fiberwise_of_maps_to hmap (fun p => ((n/p:ℕ):ZMod 5))
  rw [← hFiber] at hZ
  have hblock (r : ℕ) : (∑ p ∈ n.primeFactors with p%5=r, ((n/p:ℕ):ZMod 5)) =
      (c r : ZMod 5)*(r:ZMod 5)⁻¹ := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl (fun p hp => ?_)
    obtain ⟨hp,hp5⟩ := mem_filter.mp hp
    rw [hdiv p hp,← cast_of_mod_five p,hp5]
  simp_rw [hblock] at hZ
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
    sum_range_zero] at hZ
  have hi2 : (2:ZMod 5)⁻¹=3 := by
    have h0 : (2:ZMod 5) ≠ 0 := by decide
    apply mul_right_cancel₀ h0
    rw [inv_mul_cancel₀ h0]
    decide
  have hi3 : (3:ZMod 5)⁻¹=2 := by
    have h0 : (3:ZMod 5) ≠ 0 := by decide
    apply mul_right_cancel₀ h0
    rw [inv_mul_cancel₀ h0]
    decide
  have hi4 : (4:ZMod 5)⁻¹=4 := by
    have h0 : (4:ZMod 5) ≠ 0 := by decide
    apply mul_right_cancel₀ h0
    rw [inv_mul_cancel₀ h0]
    decide
  simp only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,zero_add,inv_zero,inv_one,mul_zero,
    mul_one,hi2,hi3,hi4] at hZ
  have h : ((c 1+3*c 2+2*c 3+4*c 4 : ℕ):ZMod 5) = ((k+1:ℕ):ZMod 5) := by
    push_cast
    linear_combination hZ
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h


end GiugaMixedFive

namespace OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H1_R1_H2_R1_H2_R1

open Finset AgohGiuga

/-- Exact integer checks for the first wheel block, the wheel residues,
and a rounded upper bound on the finite harmonic sum. -/
def H1 : Prop :=
  ((∑ p ∈ (Finset.range 30030).filter (fun p =>
      p.Prime ∧ (p = 3 ∨ p % 30 = 11 ∨ p % 30 = 17 ∨ p % 30 = 23 ∨ p % 30 = 29)),
      (1000000000 / p + 1)) ≤ (1085000000 : ℕ)) ∧
  (((Finset.range 30030).filter (fun r => Nat.Coprime r 30030 ∧ r % 3 = 2)).card ≤ 2880) ∧
  ((∑ i ∈ Finset.range 2800, (1000000000 / (i+1)+1)) ≤ (8515000000 : ℕ))

/-- At reciprocal index two, the wheel bound raises the prime-factor
threshold and the quotient sum constrains the residue counts modulo five. -/
def H2 : Prop :=
  ∀ n : ℕ, n.Composite → Squarefree n → Odd n → 3 ∣ n → ¬ (5 ∣ n) →
    n % 180 = 21 → 8000000 ≤ n.primeFactors.card →
    (∃ p ∈ n.primeFactors, p % 30 = 11) →
    (∃ p ∈ n.primeFactors, p % 4 = 1) →
    4 ∣ (n.primeFactors.filter (fun p => p % 4 = 3)).card →
    4 ≤ (n.primeFactors.filter (fun p => p % 4 = 3)).card →
    (∀ p ∈ n.primeFactors, p = 3 ∨ p % 30 = 11 ∨ p % 30 = 17 ∨ p % 30 = 23 ∨ p % 30 = 29) →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    n.primeFactors.card % 8 = 3 →
    (n.primeFactors.filter (fun p => p % 4 = 1)).card % 4 = 3 →
    n % 27 = (9 * (2 + n.primeFactors.card - 1) + 3) % 27 →
    (let c (r : ℕ) := (n.primeFactors.filter (fun p => p % 5 = r)).card
     (c 1 + 3*c 2 + 2*c 3 + 4*c 4) % 5 = 3) →
    (∑ p ∈ n.primeFactors, (1 / (p : ℚ))) - 1 / (n : ℚ) = 2 →
    False

/-- At every larger even reciprocal index, the prime-factor threshold
increases to four quadrillion. -/
def H3 : Prop :=
  ∀ n : ℕ, n.Composite → Squarefree n → Odd n → 3 ∣ n → ¬ (5 ∣ n) →
    n % 180 = 21 → 4000000000000000 ≤ n.primeFactors.card →
    (∃ p ∈ n.primeFactors, p % 30 = 11) →
    (∃ p ∈ n.primeFactors, p % 4 = 1) →
    4 ∣ (n.primeFactors.filter (fun p => p % 4 = 3)).card →
    4 ≤ (n.primeFactors.filter (fun p => p % 4 = 3)).card →
    (∀ p ∈ n.primeFactors, p = 3 ∨ p % 30 = 11 ∨ p % 30 = 17 ∨ p % 30 = 23 ∨ p % 30 = 29) →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    (∃ k : ℕ, 4 ≤ k ∧ 2 ∣ k ∧
      n.primeFactors.card % 8 = (k + 1) % 8 ∧
      (n.primeFactors.filter (fun p => p % 4 = 1)).card % 4 = (k + 1) % 4 ∧
      n % 27 = (9 * (k + n.primeFactors.card - 1) + 3) % 27 ∧
      (let c (r : ℕ) := (n.primeFactors.filter (fun p => p % 5 = r)).card
       (c 1 + 3*c 2 + 2*c 3 + 4*c 4) % 5 = (k+1) % 5) ∧
      (∑ p ∈ n.primeFactors, (1 / (p : ℚ))) - 1 / (n : ℚ) = (k : ℚ)) →
    False

theorem main : H1 → H2 → H3 →
    OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H1_R1_H2_R1.H2 := by
  intro hc h1 h2 n hcomp hsq hodd hthree hfive h180 _ h11 h4 hcard4 hmin4 hres hdiv hnormal hk
  obtain ⟨hprefix,hresidue,hharm⟩ := hc
  obtain ⟨k,hk2,he,h8,h4count,h27,hsum⟩ := hk
  have hn5 : n%5=1 := by omega
  have h5count := GiugaMixedFive.index_mod_five hsq.ne_zero hn5 hsum
  by_cases htwo : k = 2
  · subst k
    exact h1 n hcomp hsq hodd hthree hfive h180
      (GiugaMixedFive.card_bound_two hprefix hresidue hharm hsq.ne_zero hk2 hres hsum)
      h11 h4 hcard4 hmin4 hres hdiv hnormal h8 h4count h27 h5count hsum
  · have hk4 : 4 ≤ k := by omega
    exact h2 n hcomp hsq hodd hthree hfive h180
      (GiugaMixedFive.card_bound_four hprefix hresidue hsq.ne_zero hk4 hres hsum)
      h11 h4 hcard4 hmin4 hres hdiv hnormal
      ⟨k,hk4,he,h8,h4count,h27,h5count,hsum⟩

end OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H1_R1_H2_R1_H2_R1
