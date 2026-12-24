import OMAReductions.R_oeis_a000928_R1
import Mathlib

-- Credit: @i-qedaudit
/-!
# Even irregular-index moments via ordinary power sums

The parent Bonferroni reduction asks for factorial moments of the number of
irregular indices for each prime. Faulhaber's formula first detects an irregular
index k by the divisibility of the integer power sum by p². Additive character
orthogonality then evaluates each tuple of divisibility indicators exactly.

At order two, completing the square gives the mean-square question H1. At
higher even orders, the zero frequency already gives the desired limit. H2 asks
for cancellation of the remaining frequencies. The theorem equivalence proves
that these two analytic estimates together are equivalent to the parent step.

For computations of irregular indices and frequency data, see Hart, Harvey
and Ong, Irregular primes to two billion, Math. Comp. 86 (2017), Table 2,
doi:10.1090/mcom/3211.
-/

/-! Integer multiples of Bernoulli numbers and denominators below a prime. -/
namespace OMA.A000928.PowerSums
open Finset

theorem scaled_integral (k : ℕ) :
    ((k+1).factorial:ℚ)*bernoulli k ∈ (Int.castRingHom ℚ).range := by
  let A := (Int.castRingHom ℚ).range
  have natIn (m : ℕ) : (m:ℚ)∈A := ⟨(m:ℤ),by simp⟩
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases z : k=0
    · subst k; simp
    have hrec := sum_bernoulli (k+1)
    rw [Finset.sum_range_succ,Nat.choose_succ_self_right,if_neg (by omega)] at hrec
    have old : (∑ i ∈ range k, (k.factorial:ℚ)*(((k+1).choose i:ℚ)*bernoulli i)) ∈ A := by
      apply A.sum_mem
      intro i hi
      have hi' := Finset.mem_range.mp hi
      obtain ⟨s,hs⟩ := Nat.factorial_dvd_factorial (show i+1≤k by omega)
      have ci := A.mul_mem (natIn ((k+1).choose i)) (natIn s)
      have m := A.mul_mem ci (ih i hi')
      rw [hs,Nat.cast_mul]
      convert m using 1; ring
    have eq : ((k+1).factorial:ℚ)*bernoulli k =
        -(∑ i ∈ range k, (k.factorial:ℚ)*(((k+1).choose i:ℚ)*bernoulli i)) := by
      rw [← Finset.mul_sum,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      push_cast at hrec
      linear_combination (k.factorial:ℚ)*hrec
    rw [eq]
    exact A.neg_mem old

theorem uniform_scale {i k : ℕ} (hi : i≤k) :
    ∃ z : ℤ, (z:ℚ)=((k+1).factorial:ℚ)*bernoulli i := by
  obtain ⟨v,hv⟩ := scaled_integral i
  change (v:ℚ)=_ at hv
  obtain ⟨s,hs⟩ := Nat.factorial_dvd_factorial (Nat.succ_le_succ hi)
  refine ⟨s*v,?_⟩
  push_cast
  rw [hv,hs,Nat.cast_mul]
  ring

end OMA.A000928.PowerSums

/-! Faulhaber's formula yields a power-sum congruence for each irregular index. -/
namespace OMA.A000928.PowerSums
open Finset

theorem prime_dvd_scaled {p d : ℕ} (pr : p.Prime) (cop : IsCoprime (p:ℤ) (d:ℤ))
    {q : ℚ} {z : ℤ} (hz : (z:ℚ)=d*q) : (p:ℤ)∣z ↔ (p:ℤ)∣q.num := by
  have relation : z*q.den=(d:ℤ)*q.num := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [hz,mul_assoc,Rat.mul_den_eq_num]
  have reduced : IsCoprime q.num (q.den:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using q.reduced)
  have denDiv : (q.den:ℤ)∣(d:ℤ) := by
    apply reduced.symm.dvd_of_dvd_mul_right
    rw [←relation]
    exact dvd_mul_left _ _
  have primeZ := Nat.prime_iff_prime_int.mp pr
  constructor
  · intro h
    apply cop.dvd_of_dvd_mul_left
    rw [←relation]; exact dvd_mul_of_dvd_left h _
  · intro h
    have v : (p:ℤ)∣z*q.den := by rw [relation]; exact dvd_mul_of_dvd_right h _
    rcases primeZ.dvd_mul.mp v with good|bad
    · exact good
    · exact (primeZ.not_isUnit (cop.isUnit_of_dvd (bad.trans denDiv))).elim

/-- For k + 1 < p, only the Bernoulli term with index k survives modulo p² after clearing denominators. -/
theorem bernoulli_power_iff {p k : ℕ} (pr : p.Prime) (small : k+1<p) :
    (p:ℤ)∣(bernoulli k).num ↔ (p:ℤ)^2 ∣ ∑ a ∈ range p, (a:ℤ)^k := by
  classical
  let f := (k+1).factorial
  let c := k+1
  let z (i : ℕ) : ℤ := if h : i≤k then (uniform_scale h).choose else 0
  have val (i : ℕ) (hi : i≤k) : (z i : ℚ)=(f:ℚ)*bernoulli i := by
    dsimp only [z]; rw [dif_pos hi]; exact (uniform_scale hi).choose_spec
  have cp : IsCoprime (p:ℤ) (c:ℤ) := (pr.coprime_iff_not_dvd.mpr (fun h =>
    (Nat.not_le_of_gt small) (Nat.le_of_dvd (Nat.succ_pos k) h))).isCoprime
  have fp : IsCoprime (p:ℤ) (f:ℤ) := (pr.coprime_factorial_of_lt small).isCoprime
  have identity : (c:ℤ)*(f:ℤ)*(∑ a ∈ range p, (a:ℤ)^k) =
      ∑ i ∈ range (k+1), z i * ((k+1).choose i:ℤ) * (p:ℤ)^(k+1-i) := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [sum_range_pow,Finset.mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [val i (by have := mem_range.mp hi; omega)]
    dsimp [c]
    push_cast
    field_simp
  have rest : (p:ℤ)^2 ∣ ∑ i ∈ range k, z i*((k+1).choose i:ℤ)*(p:ℤ)^(k+1-i) := by
    apply Finset.dvd_sum
    intro i hi
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by have := mem_range.mp hi; omega)) _
  rw [sum_range_succ,Nat.choose_succ_self_right,show k+1-k=1 by omega,pow_one] at identity
  have link : (p:ℤ)^2∣(c:ℤ)*(f:ℤ)*(∑ a ∈ range p, (a:ℤ)^k) ↔ (p:ℤ)∣z k := by
    rw [identity,dvd_add_right rest,show z k * (↑(k+1):ℤ) * p = p*((c:ℤ)*z k) by ring,
      pow_two,mul_dvd_mul_iff_left (show (p:ℤ)≠0 by exact_mod_cast pr.ne_zero)]
    exact ⟨cp.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩
  have fin := prime_dvd_scaled pr fp (val k le_rfl)
  constructor
  · intro h
    exact (cp.mul_right fp).pow_left.dvd_of_dvd_mul_left (link.mpr (fin.mpr h))
  · intro h
    exact fin.mp (link.mp (dvd_mul_of_dvd_right h _))

end OMA.A000928.PowerSums

namespace OMA.A000928.PowerSums
open Finset

theorem power_divisible {p k : ℕ} (hp : p.Prime) (small : k+1<p) :
    (p:ℤ)∣∑ a ∈ range p, (a:ℤ)^k := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  have enumerate : (∑ a ∈ range p, (a:ZMod p)^k) = ∑ a : ZMod p, a^k := by
    exact sum_bij' (fun v _ => (v:ZMod p)) (fun u _ => u.val)
      (fun _ _ => mem_univ _) (fun u _ => mem_range.mpr (ZMod.val_lt u))
      (fun v hv => ZMod.val_cast_of_lt (mem_range.mp hv)) (fun u _ => ZMod.natCast_zmod_val u)
      (fun _ _ => rfl)
  rw [enumerate]
  exact FiniteField.sum_pow_lt_card_sub_one (ZMod p) k (by rw [ZMod.card]; omega)

/-- The power sum is a multiple of p. Its integer quotient vanishes modulo p exactly at an irregular index. -/
theorem quotient_test {p k : ℕ} (hp : p.Prime) (small : k+1<p) :
    (p:ℤ)∣(bernoulli k).num ↔
      ((((∑ a ∈ range p, (a:ℤ)^k)/(p:ℤ)):ℤ) : ZMod p)=0 := by
  have pne : (p:ℤ)≠0 := by exact_mod_cast hp.ne_zero
  obtain ⟨s,hs⟩ := power_divisible hp small
  rw [bernoulli_power_iff hp small,ZMod.intCast_zmod_eq_zero_iff_dvd,hs,pow_two,
    mul_dvd_mul_iff_left pne,Int.mul_ediv_cancel_left _ pne]

theorem even_indices_count (n : ℕ) : ((Icc 2 n).filter Even).card=n/2 := by
  have eq : (Icc 2 n).filter Even = (range (n/2)).image (fun j => 2*(j+1)) := by
    ext k
    simp only [mem_filter,mem_Icc,mem_image,mem_range]
    constructor
    · rintro ⟨⟨lo,hi⟩,j,rfl⟩
      exact ⟨j-1,by omega,by omega⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨⟨by omega,by omega⟩,⟨j+1,by omega⟩⟩
  rw [eq,card_image_of_injective _ (fun i j eq => by omega),card_range]

theorem subsets_satisfying {α : Type*} [DecidableEq α] (S : Finset α) (P : α → Prop)
    [DecidablePred P] (r : ℕ) :
    (S.powersetCard r).filter (fun T => ∀ i∈T, P i) = (S.filter P).powersetCard r := by
  ext T
  simp only [mem_filter,mem_powersetCard,subset_iff]
  aesop

theorem indicator_tuples {α : Type*} [DecidableEq α] (S : Finset α) (P : α → Prop)
    [DecidablePred P] (r : ℕ) :
    (∑ T ∈ S.powersetCard r, if ∀ i∈T, P i then (1:ℝ) else 0) =
      (((S.filter P).card.choose r:ℕ):ℝ) := by
  rw [← Finset.sum_filter,subsets_satisfying]
  simp

end OMA.A000928.PowerSums

/-! The nonconstant discrete Fourier modes of a tuple of congruences. -/
namespace OMA.A000928.PowerSums
open Finset

/-- The real part of finite additive character orthogonality detects a single congruence. -/
theorem cosine_sum (p : ℕ) (a : ℤ) (hp : 0<p) :
    (∑ t ∈ range p, Real.cos (2*Real.pi*(a:ℝ)*(t:ℝ)/(p:ℝ))) =
      if (p:ℤ)∣a then (p:ℝ) else 0 := by
  let _ : NeZero p := ⟨hp.ne'⟩
  let F := fun t : ZMod p => ZMod.stdAddChar ((a:ZMod p)*t)
  have each (t : ℕ) : (F t).re = Real.cos (2*Real.pi*(a:ℝ)*(t:ℝ)/(p:ℝ)) := by
    have co : (a:ZMod p)*(t:ZMod p)=((a*(t:ℤ):ℤ):ZMod p) := by push_cast; rfl
    change (ZMod.stdAddChar ((a:ZMod p)*(t:ZMod p))).re=_
    rw [co,ZMod.stdAddChar_coe]
    have arg : (2*(Real.pi:ℂ)*Complex.I*((a*(t:ℤ):ℤ):ℂ)/p) =
        ((2*Real.pi*(a:ℝ)*(t:ℝ)/(p:ℝ):ℝ):ℂ)*Complex.I := by push_cast; ring
    rw [arg,Complex.exp_ofReal_mul_I_re]
  have enum : (∑ t ∈ range p, F t)=∑ u : ZMod p, F u :=
    sum_bij' (fun v _ => (v:ZMod p)) (fun u _ => u.val)
      (fun _ _ => mem_univ _) (fun u _ => mem_range.mpr (ZMod.val_lt u))
      (fun v hv => ZMod.val_cast_of_lt (mem_range.mp hv)) (fun u _ => ZMod.natCast_zmod_val u)
      (fun _ _ => rfl)
  have total : (∑ t : ZMod p, F t) = if (p:ℤ)∣a then (p:ℂ) else 0 := by
    by_cases div : (p:ℤ)∣a
    · have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr div
      simp [F,hz,div,ZMod.card]
    · rw [if_neg div]
      exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p
        (fun h => div ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)))
  calc
    _ = (∑ t ∈ range p, F t).re := by rw [Complex.re_sum]; exact sum_congr rfl (fun t _ => (each t).symm)
    _ = _ := by rw [enum,total]; split <;> simp

/-- The zero frequency contributes one to the unnormalized product for every tuple. -/
theorem cosine_tuple {α : Type*} (p : ℕ) (hp : 0<p) (T : Finset α) (a : α → ℤ) :
    ((∏ k ∈ T, ∑ t ∈ range p, Real.cos (2*Real.pi*(a k:ℝ)*(t:ℝ)/(p:ℝ))) - 1)/(p:ℝ)^T.card =
      (if ∀ k∈T, (p:ℤ)∣a k then (1:ℝ) else 0) - 1/(p:ℝ)^T.card := by
  classical
  simp_rw [cosine_sum p _ hp]
  have pos : (p:ℝ)≠0 := by exact_mod_cast hp.ne'
  by_cases yes : ∀ k∈T, (p:ℤ)∣a k
  · rw [if_pos yes]
    have prod : (∏ k ∈ T, if (p:ℤ)∣a k then (p:ℝ) else 0) = ∏ _k ∈ T, (p:ℝ) :=
      prod_congr rfl (fun k hk => if_pos (yes k hk))
    rw [prod,prod_const]
    field_simp
  · rw [if_neg yes]
    push Not at yes
    obtain ⟨k,hk,no⟩ := yes
    rw [prod_eq_zero hk (if_neg no)]
    ring

end OMA.A000928.PowerSums

/-! Passing from a scalar limit to its average over primes only uses infinitude of primes. -/
namespace OMA.A000928.PowerSums
open Filter Finset
open scoped Topology

theorem prime_sum (f : ℕ → ℝ) (x : ℕ) :
    (∑ p ∈ (range (x+1)).filter Nat.Prime, f p) =
      ∑ i ∈ range (Nat.primeCounting x), f (Nat.nth Nat.Prime i) := by
  have inf := Nat.infinite_setOfPred_prime
  have same : (range (x+1)).filter Nat.Prime =
      (range (Nat.primeCounting x)).image (Nat.nth Nat.Prime) := by
    ext p
    simp only [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨lt,hp⟩
      refine ⟨Nat.count Nat.Prime p,?_,Nat.nth_count hp⟩
      change Nat.count Nat.Prime p < Nat.count Nat.Prime (x+1)
      apply (Nat.lt_nth_iff_count_lt inf).mpr
      simpa only [Nat.nth_count hp] using lt
    · rintro ⟨i,lt,rfl⟩
      exact ⟨(Nat.lt_nth_iff_count_lt inf).mp lt,Nat.prime_nth_prime _⟩
  rw [same,Finset.sum_image]
  exact fun i _ j _ hij => (Nat.nth_strictMono inf).injective hij

theorem prime_mean {f : ℕ → ℝ} {L : ℝ} (hf : Tendsto f atTop (𝓝 L)) :
    Tendsto (fun x : ℕ => (∑ p ∈ (range (x+1)).filter Nat.Prime, f p) / (Nat.primeCounting x:ℝ))
      atTop (𝓝 L) := by
  have hn : Tendsto (Nat.nth Nat.Prime) atTop atTop :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have source := (hf.comp hn).cesaro.comp Nat.tendsto_primeCounting
  refine source.congr (fun x => ?_)
  change ((Nat.primeCounting x:ℝ)⁻¹ * ∑ i ∈ range (Nat.primeCounting x), f (Nat.nth Nat.Prime i)) = _
  rw [prime_sum,div_eq_inv_mul]

end OMA.A000928.PowerSums

/-! The uniform independent benchmark for a fixed factorial moment. -/
namespace OMA.A000928.PowerSums
open Filter Finset
open scoped Topology

theorem index_ratio (i : ℕ) :
    Tendsto (fun n : ℕ => (((n-3)/2-i : ℕ):ℝ)/(n:ℝ)) atTop (𝓝 (1/2:ℝ)) := by
  have small := tendsto_const_div_atTop_nhds_zero_nat ((i:ℝ)+2)
  have lower : Tendsto (fun n : ℕ => (1/2:ℝ)-((i:ℝ)+2)/n) atTop (𝓝 (1/2:ℝ)) := by
    simpa using (tendsto_const_nhds (x:=(1/2:ℝ))).sub small
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have pos : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
    have H : (n:ℝ) ≤ 2*(((n-3)/2-i : ℕ):ℝ)+2*(i:ℝ)+4 := by
      exact_mod_cast (by omega : n≤2*((n-3)/2-i)+2*i+4)
    apply (le_div_iff₀ pos).mpr
    field_simp [pos.ne']
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have pos : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
    have H : 2*(((n-3)/2-i : ℕ):ℝ) ≤ n := by
      exact_mod_cast (by omega : 2*((n-3)/2-i)≤n)
    apply (div_le_iff₀ pos).mpr
    linarith

/-- The normalized count of all eligible r-subsets has the required limit for each fixed r. -/
theorem binomial_benchmark (r : ℕ) :
    Tendsto (fun n : ℕ => ((((n-3)/2).choose r:ℕ):ℝ)/(n:ℝ)^r)
      atTop (𝓝 ((1/2:ℝ)^r/(r.factorial:ℝ))) := by
  have prodlim := tendsto_finsetProd (range r) (fun i _ => index_ratio i)
  have divided := prodlim.div_const (r.factorial:ℝ)
  simp only [prod_const,card_range] at divided
  refine divided.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  change (∏ i ∈ range r, (((n-3)/2-i : ℕ):ℝ)/(n:ℝ))/(r.factorial:ℝ) = _
  rw [prod_div_distrib,prod_const,card_range,← Nat.cast_prod,← Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  have hr : (r.factorial:ℝ)≠0 := by exact_mod_cast r.factorial_ne_zero
  have hpos : (n:ℝ)≠0 := by exact_mod_cast (by omega : n≠0)
  field_simp

end OMA.A000928.PowerSums

namespace OMA.A000928.PowerSums
open Finset

theorem set_of_events {p : ℕ} (hp : p.Prime) :
    let q := fun k : ℕ => (∑ a ∈ Finset.range p, (a:ℤ)^k)/(p:ℤ)
    ((Finset.Icc 2 (p-3)).filter Even).filter (fun k => (p:ℤ)∣q k) = ((Finset.Icc 2 (p-3)).filter fun k => Even k ∧ (p:ℤ)∣(bernoulli k).num) := by
  dsimp only
  ext k
  simp only [mem_filter,mem_Icc]
  by_cases h : 2≤k ∧ k≤p-3
  · have eq := (quotient_test hp (by omega : k+1<p)).trans (ZMod.intCast_zmod_eq_zero_iff_dvd _ _)
    tauto
  · tauto

theorem single_score {p : ℕ} (hp : p.Prime) :
    let E := (Finset.Icc 2 (p-3)).filter Even
    let q := fun k : ℕ => (∑ a ∈ Finset.range p, (a:ℤ)^k)/(p:ℤ)
    let c := fun k : ℕ => ∑ t ∈ Finset.range p, Real.cos (2*Real.pi*(q k:ℝ)*(t:ℝ)/(p:ℝ))
    (∑ k ∈ E, c k)/(p:ℝ) = (((Finset.Icc 2 (p-3)).filter fun k => Even k ∧ (p:ℤ)∣(bernoulli k).num).card:ℝ) := by
  let E := (Finset.Icc 2 (p-3)).filter Even
  let q := fun k : ℕ => (∑ a ∈ Finset.range p, (a:ℤ)^k)/(p:ℤ)
  change (∑ k ∈ E, ∑ t ∈ range p, Real.cos (2*Real.pi*(q k:ℝ)*(t:ℝ)/(p:ℝ)))/(p:ℝ) = _
  simp_rw [cosine_sum p _ hp.pos]
  rw [← Finset.sum_filter]
  have eq : E.filter (fun k => (p:ℤ)∣q k) = ((Finset.Icc 2 (p-3)).filter fun k => Even k ∧ (p:ℤ)∣(bernoulli k).num) := set_of_events hp
  rw [eq,sum_const,nsmul_eq_mul]
  field_simp [show (p:ℝ)≠0 by exact_mod_cast hp.ne_zero]

/-- An exact identity for each prime and each order, before averaging or taking limits. -/
theorem nonzero_modes {p : ℕ} (hp : p.Prime) (r : ℕ) :
    let E := (Finset.Icc 2 (p-3)).filter Even
    let q := fun k : ℕ => (∑ a ∈ Finset.range p, (a:ℤ)^k)/(p:ℤ)
    let c := fun k : ℕ => ∑ t ∈ Finset.range p, Real.cos (2*Real.pi*(q k:ℝ)*(t:ℝ)/(p:ℝ))
    (∑ T ∈ E.powersetCard r, ((∏ k ∈ T, c k)-1)/(p:ℝ)^r) =
      ((((Finset.Icc 2 (p-3)).filter fun k => Even k ∧ (p:ℤ)∣(bernoulli k).num).card.choose r:ℕ):ℝ) - ((((p-3)/2).choose r:ℕ):ℝ)/(p:ℝ)^r := by
  let E := (Finset.Icc 2 (p-3)).filter Even
  let q := fun k : ℕ => (∑ a ∈ Finset.range p, (a:ℤ)^k)/(p:ℤ)
  let c := fun k : ℕ => ∑ t ∈ Finset.range p, Real.cos (2*Real.pi*(q k:ℝ)*(t:ℝ)/(p:ℝ))
  change (∑ T ∈ E.powersetCard r, ((∏ k ∈ T, c k)-1)/(p:ℝ)^r) = _
  have part (T : Finset ℕ) (hT : T∈E.powersetCard r) :
      ((∏ k ∈ T, c k)-1)/(p:ℝ)^r =
        (if ∀ k∈T, (p:ℤ)∣q k then (1:ℝ) else 0) - 1/(p:ℝ)^r := by
    have ht := (mem_powersetCard.mp hT).2
    exact ht ▸ cosine_tuple p hp.pos T q
  rw [sum_congr rfl part,sum_sub_distrib,indicator_tuples,sum_const,nsmul_eq_mul,card_powersetCard]
  have eq : E.filter (fun k => (p:ℤ)∣q k) = ((Finset.Icc 2 (p-3)).filter fun k => Even k ∧ (p:ℤ)∣(bernoulli k).num) := set_of_events hp
  have size : E.card=(p-3)/2 := even_indices_count _
  rw [eq,size]
  ring

end OMA.A000928.PowerSums

namespace OMA.A000928.PowerSums
open Finset Filter
open scoped Topology

/-- The identity (2i − 1)² = 8 times the number of unordered pairs plus one transfers the limit in both directions. -/
theorem pair_transfer (I : ℕ → ℕ) (s : ℕ → ℝ)
    (eq : ∀ p, p.Prime → s p = (2*(I p:ℝ)-1)^2) :
    let mean := fun (g : ℕ → ℝ) (x : ℕ) =>
      (∑ p ∈ (range (x+1)).filter Nat.Prime, g p)/(Nat.primeCounting x:ℝ)
    Tendsto (mean s) atTop (𝓝 2) ↔
      Tendsto (mean (fun p => ((I p).choose 2:ℝ))) atTop (𝓝 (1/8:ℝ)) := by
  let mean := fun (g : ℕ → ℝ) (x : ℕ) =>
    (∑ p ∈ (range (x+1)).filter Nat.Prime, g p)/(Nat.primeCounting x:ℝ)
  let pairs := fun p => ((I p).choose 2:ℝ)
  change Tendsto (mean s) atTop (𝓝 2) ↔ Tendsto (mean pairs) atTop (𝓝 (1/8:ℝ))
  have ones : Tendsto (mean fun _ => 1) atTop (𝓝 1) := prime_mean tendsto_const_nhds
  have id (x : ℕ) : mean s x = 8*mean pairs x + mean (fun _ => 1) x := by
    have term (p : ℕ) (hp : p∈(range (x+1)).filter Nat.Prime) : s p=8*pairs p+1 := by
      rw [eq p (mem_filter.mp hp).2]
      dsimp only [pairs]
      rw [Nat.cast_choose_two]
      ring
    dsimp only [mean]
    rw [sum_congr rfl term,sum_add_distrib,← Finset.mul_sum]
    ring
  constructor
  · intro h
    have t := (h.sub ones).div_const 8
    norm_num at t
    refine t.congr (fun x => ?_)
    change (mean s x - mean (fun _ => 1) x)/8 = mean pairs x
    rw [id]; ring
  · intro h
    have t := (h.const_mul (8:ℝ)).add ones
    norm_num at t
    exact t.congr (fun x => (id x).symm)

theorem residual_transfer (r : ℕ) (I : ℕ → ℕ) (D : ℕ → ℝ)
    (eq : ∀ p, p.Prime → D p = ((I p).choose r:ℝ) -
      ((((p-3)/2).choose r:ℕ):ℝ)/(p:ℝ)^r) :
    let mean := fun (g : ℕ → ℝ) (x : ℕ) =>
      (∑ p ∈ (range (x+1)).filter Nat.Prime, g p)/(Nat.primeCounting x:ℝ)
    Tendsto (mean D) atTop (𝓝 0) ↔
      Tendsto (mean (fun p => ((I p).choose r:ℝ))) atTop (𝓝 ((1/2:ℝ)^r/(r.factorial:ℝ))) := by
  let mean := fun (g : ℕ → ℝ) (x : ℕ) =>
    (∑ p ∈ (range (x+1)).filter Nat.Prime, g p)/(Nat.primeCounting x:ℝ)
  let m := fun p => ((I p).choose r:ℝ)
  let b := fun p : ℕ => ((((p-3)/2).choose r:ℕ):ℝ)/(p:ℝ)^r
  let L := (1/2:ℝ)^r/(r.factorial:ℝ)
  change Tendsto (mean D) atTop (𝓝 0) ↔ Tendsto (mean m) atTop (𝓝 L)
  have good : Tendsto (mean b) atTop (𝓝 L) := prime_mean (binomial_benchmark r)
  have id (x : ℕ) : mean D x = mean m x - mean b x := by
    have term (p : ℕ) (hp : p∈(range (x+1)).filter Nat.Prime) : D p=m p-b p :=
      eq p (mem_filter.mp hp).2
    dsimp only [mean]
    rw [sum_congr rfl term,sum_sub_distrib,sub_div]
  constructor
  · intro h
    have t := h.add good
    rw [zero_add] at t
    refine t.congr (fun x => ?_)
    rw [id]; ring
  · intro h
    have t := h.sub good
    rw [sub_self] at t
    exact t.congr (fun x => (id x).symm)

end OMA.A000928.PowerSums

namespace OMA.R_oeis_a000928_R1_H1_R2

open Filter Finset OMA.A000928.PowerSums
open scoped Topology

/-- The centered, normalized cosine score has prime mean square two. -/
def H1 : Prop :=
  let E (p : ℕ) := (Finset.Icc 2 (p - 3)).filter Even
  let q (p k : ℕ) := (∑ a ∈ Finset.range p, (a : ℤ) ^ k) / (p : ℤ)
  let c (p k : ℕ) := ∑ t ∈ Finset.range p,
    Real.cos (2 * Real.pi * (q p k : ℝ) * (t : ℝ) / (p : ℝ))
  Tendsto (fun x : ℕ =>
    (∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
      (2 * ((∑ k ∈ E p, c p k) / (p : ℝ)) - 1) ^ 2) / (Nat.primeCounting x : ℝ))
    atTop (𝓝 2)

/-- For each higher even order, the total contribution after removing the zero
frequency from every tuple vanishes in prime mean. -/
def H2 : Prop :=
  let E (p : ℕ) := (Finset.Icc 2 (p - 3)).filter Even
  let q (p k : ℕ) := (∑ a ∈ Finset.range p, (a : ℤ) ^ k) / (p : ℤ)
  let c (p k : ℕ) := ∑ t ∈ Finset.range p,
    Real.cos (2 * Real.pi * (q p k : ℝ) * (t : ℝ) / (p : ℝ))
  ∀ r : ℕ, 4 ≤ r → Even r →
    Tendsto (fun x : ℕ =>
      (∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
        ∑ T ∈ (E p).powersetCard r, ((∏ k ∈ T, c p k) - 1) / (p : ℝ) ^ r) /
        (Nat.primeCounting x : ℝ)) atTop (𝓝 0)

theorem equivalence : H1 ∧ H2 ↔ OMA.R_oeis_a000928_R1.H1 := by
  let E (p : ℕ) := (Finset.Icc 2 (p - 3)).filter Even
  let q (p k : ℕ) := (∑ a ∈ Finset.range p, (a : ℤ) ^ k) / (p : ℤ)
  let c (p k : ℕ) := ∑ t ∈ Finset.range p,
    Real.cos (2 * Real.pi * (q p k : ℝ) * (t : ℝ) / (p : ℝ))
  let I (p : ℕ) := ((Finset.Icc 2 (p - 3)).filter fun k =>
    Even k ∧ (p : ℤ) ∣ (bernoulli k).num).card
  let mean (g : ℕ → ℝ) (x : ℕ) :=
    (∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime, g p) / (Nat.primeCounting x : ℝ)
  let s (p : ℕ) := (2 * ((∑ k ∈ E p, c p k) / (p : ℝ)) - 1) ^ 2
  let D (r p : ℕ) := ∑ T ∈ (E p).powersetCard r, ((∏ k ∈ T, c p k) - 1) / (p : ℝ) ^ r
  have pairs : Tendsto (mean s) atTop (𝓝 2) ↔
      Tendsto (mean fun p => ((I p).choose 2 : ℝ)) atTop
        (𝓝 ((1 / 2 : ℝ) ^ 2 / ((2 : ℕ).factorial : ℝ))) := by
    have value : (1 / 2 : ℝ) ^ 2 / ((2 : ℕ).factorial : ℝ) = 1 / 8 := by norm_num
    rw [value]
    apply pair_transfer I s
    intro p hp
    have score : (∑ k ∈ E p, c p k) / (p : ℝ) = (I p : ℝ) := single_score hp
    dsimp only [s]
    rw [score]
  have higher (r : ℕ) : Tendsto (mean (D r)) atTop (𝓝 0) ↔
      Tendsto (mean fun p => ((I p).choose r : ℝ)) atTop
        (𝓝 ((1 / 2 : ℝ) ^ r / (r.factorial : ℝ))) :=
    residual_transfer r I (D r) (fun _ hp => nonzero_modes hp r)
  constructor
  · rintro ⟨hs, hd⟩ r pos even
    by_cases hr : r = 2
    · subst r
      exact pairs.mp hs
    · have four : 4 ≤ r := by obtain ⟨t, ht⟩ := even; omega
      exact (higher r).mp (hd r four even)
  · intro h
    exact ⟨pairs.mpr (h 2 (by decide) (by decide)),
      fun r hr even => (higher r).mpr (h r (by omega) even)⟩

theorem main : H1 → H2 → OMA.R_oeis_a000928_R1.H1 :=
  fun h₁ h₂ => equivalence.mp ⟨h₁, h₂⟩

end OMA.R_oeis_a000928_R1_H1_R2
